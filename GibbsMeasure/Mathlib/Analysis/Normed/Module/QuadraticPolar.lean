/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.QuadraticMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The polar form of a quadratic map bounded by a seminorm

A quadratic map `Q` with `‖Q z‖ ≤ C p(z)²` for a seminorm `p` has its polar form, which is its
line derivative (`QuadraticMap.lineDeriv`), bounded by `‖polar Q z w‖ ≤ 4 C p(z) p(w)`
(`QuadraticMap.norm_polar_le_of_norm_le`): `Q(z + t w) - Q(z - t w) = 2 t polar Q z w` for real
`t > 0`, and `t = p(z)/p(w)`. No continuity or analyticity of `Q` is used.

**Complexification** (`QuadraticMap.norm_polar_le_of_complexification`): if a complex quadratic
map `Q_ℂ` extends a real one `Q` along an additive `ι`, `‖Q x‖ ≤ C p(x)²`, and every `z` is
`ι x + i ι y` with `p(x), p(y) ≤ q(z)`, then `Q_ℂ(ι x + i ι y) = Q x - Q y + i polar Q x y` has
norm `≤ 6 C q(z)²`, so `‖D Q_ℂ(a) u‖ = ‖polar Q_ℂ a u‖ ≤ 24 C q(a) q(u)`
(`QuadraticMap.norm_lineDeriv_le_of_complexification`). This is research note rs103 (5.5), the
differentiation step of the local flat-cubic Hessian estimate (auxiliary toward T. Bałaban,
CMP 102 (1985), 277, (189), NOT the source statement); its physical instance, the complexified
flat-cubic force, is owed (Divergences row CMP102b-P4-C4). `Complex.exists_ofReal_add_I_smul`
witnesses the decomposition hypothesis.

**Homogeneous maps** (`QuadraticMap.toQuadraticMap_apply_of_homogeneous`): a `C²` map `f` of real
normed spaces with `f (c • x) = c² f x` is the quadratic map of half its Hessian at `0`
(`QuadraticMap.eq_inv_two_smul_fderiv_fderiv_zero_of_homogeneous`), so `‖f z‖ ≤ C p(z)²` implies
`‖Df(a) u‖ ≤ 4 C p(a) p(u)` (`QuadraticMap.norm_fderiv_apply_le_of_homogeneous`), and
`Df(a) u = D²f(0) a u` (`QuadraticMap.fderiv_apply_eq_fderiv_fderiv_zero_of_homogeneous`: the
Hessian is symmetric), so the derivative is bilinear in `(a, u)`. The derivative
of a map homogeneous of degree `k + 2` is homogeneous of degree `k + 1`,
`Df(c x) = c^{k+1} Df(x)`, with no regularity (`fderiv_smul_of_homogeneous`): the gradient of a
cubic form is a quadratic force.
-/

@[expose] public section

open Filter Topology

namespace QuadraticMap

/-- The elementary optimisation behind the polarization bound: if `2 t s ≤ 2 C (a + t b)²` for
every `t > 0`, `0 ≤ C` and `a, b ≥ 0`, then `s ≤ 4 C a b`. -/
theorem le_four_mul_of_forall_pos {s a b C : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → 2 * t * s ≤ 2 * C * (a + t * b) ^ 2) : s ≤ 4 * C * a * b := by
  have hpos (ε : ℝ) (hε : 0 < ε) : s ≤ 4 * C * (a + ε) * (b + ε) := by
    have ha' : 0 < a + ε := by linarith
    have hb' : 0 < b + ε := by linarith
    have ht := h ((a + ε) / (b + ε)) (div_pos ha' hb')
    have hle : 2 * C * (a + (a + ε) / (b + ε) * b) ^ 2 ≤
        2 * C * ((a + ε) + (a + ε) / (b + ε) * (b + ε)) ^ 2 := by
      have : (a + ε) / (b + ε) * b ≤ (a + ε) / (b + ε) * (b + ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_pos ha' hb').le
      have h0 : 0 ≤ a + (a + ε) / (b + ε) * b := add_nonneg ha
        (mul_nonneg (div_pos ha' hb').le hb)
      gcongr
      linarith
    rw [div_mul_cancel₀ _ hb'.ne'] at hle
    have key : 2 * ((a + ε) / (b + ε)) * s ≤
        2 * ((a + ε) / (b + ε)) * (4 * C * (a + ε) * (b + ε)) := by
      refine (ht.trans hle).trans_eq ?_
      field_simp
      ring
    exact le_of_mul_le_mul_left key (by positivity)
  have hc : Tendsto (fun ε : ℝ ↦ 4 * C * (a + ε) * (b + ε)) (𝓝[>] 0) (𝓝 (4 * C * a * b)) := by
    have : Continuous fun ε : ℝ ↦ 4 * C * (a + ε) * (b + ε) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hc (eventually_nhdsWithin_of_forall fun ε hε ↦ hpos ε hε)

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F]

/-- `Q(z + t w) - Q(z - t w) = 2 t polar Q z w`. -/
theorem map_add_smul_sub_map_sub_smul (Q : QuadraticMap 𝕜 E F) (z w : E) (t : 𝕜) :
    Q (z + t • w) - Q (z - t • w) = (2 * t) • polar Q z w := by
  rw [QuadraticMap.map_add Q, sub_eq_add_neg z, ← neg_smul, QuadraticMap.map_add Q, Q.map_smul,
    Q.map_smul, polar_smul_right, polar_smul_right, neg_mul_neg]
  rw [show (2 * t) • polar Q z w = t • polar Q z w - (-t) • polar Q z w by
    rw [neg_smul, sub_neg_eq_add, ← add_smul, two_mul]]
  abel

/-- **The polar form of a seminorm-bounded quadratic map**: `‖Q z‖ ≤ C p(z)²` for every `z`
implies `‖polar Q z w‖ ≤ 4 C p(z) p(w)`. -/
theorem norm_polar_le_of_norm_le (Q : QuadraticMap 𝕜 E F) (p : Seminorm 𝕜 E) {C : ℝ}
    (hQ : ∀ z, ‖Q z‖ ≤ C * p z ^ 2) (z w : E) : ‖polar Q z w‖ ≤ 4 * C * p z * p w := by
  rcases lt_or_ge C 0 with hC | hC
  · have hzero (x : E) : Q x = 0 ∧ p x = 0 := by
      have h1 := hQ x
      have h2 : C * p x ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC.le (sq_nonneg _)
      have h3 : p x ^ 2 = 0 := by nlinarith [norm_nonneg (Q x), sq_nonneg (p x)]
      exact ⟨norm_le_zero_iff.1 (h1.trans h2), pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h3⟩
    rw [polar, (hzero _).1, (hzero _).1, (hzero _).1, (hzero z).2]
    simp
  refine le_four_mul_of_forall_pos hC (apply_nonneg p z) (apply_nonneg p w) fun t ht ↦ ?_
  have hpt (s : 𝕜) (hs : ‖s‖ = t) (x y : E) : p (x + s • y) ≤ p x + t * p y := by
    refine (map_add_le_add p _ _).trans ?_
    rw [map_smul_eq_mul, hs]
  have hb (x : E) (hx : p x ≤ p z + t * p w) : ‖Q x‖ ≤ C * (p z + t * p w) ^ 2 :=
    (hQ x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg p x) hx 2) hC)
  have e := map_add_smul_sub_map_sub_smul Q z w (t : 𝕜)
  have hn : ‖((2 * t : ℝ) : 𝕜)‖ = 2 * t := by
    rw [RCLike.norm_ofReal, abs_of_pos (by positivity)]
  have hp : p (z - (t : 𝕜) • w) ≤ p z + t * p w := by
    rw [sub_eq_add_neg, ← neg_smul]
    exact hpt _ (by rw [norm_neg, RCLike.norm_ofReal, abs_of_pos ht]) _ _
  have hm := hb _ (hpt (t : 𝕜) (by rw [RCLike.norm_ofReal, abs_of_pos ht]) z w)
  calc 2 * t * ‖polar Q z w‖ = ‖(2 * (t : 𝕜)) • polar Q z w‖ := by
        rw [norm_smul, ← hn, RCLike.ofReal_mul, RCLike.ofReal_ofNat]
    _ = ‖Q (z + (t : 𝕜) • w) - Q (z - (t : 𝕜) • w)‖ := by rw [e]
    _ ≤ ‖Q (z + (t : 𝕜) • w)‖ + ‖Q (z - (t : 𝕜) • w)‖ := norm_sub_le _ _
    _ ≤ C * (p z + t * p w) ^ 2 + C * (p z + t * p w) ^ 2 := add_le_add hm (hb _ hp)
    _ = 2 * C * (p z + t * p w) ^ 2 := by ring

/-- **The line derivative of a seminorm-bounded quadratic map** (`QuadraticMap.lineDeriv`):
`‖∂_w Q(z)‖ ≤ 4 C p(z) p(w)`. -/
theorem norm_lineDeriv_le_of_norm_le (Q : QuadraticMap 𝕜 E F) (p : Seminorm 𝕜 E) {C : ℝ}
    (hQ : ∀ z, ‖Q z‖ ≤ C * p z ^ 2) (z w : E) : ‖lineDeriv 𝕜 Q z w‖ ≤ 4 * C * p z * p w := by
  rw [QuadraticMap.lineDeriv]
  exact norm_polar_le_of_norm_le Q p hQ z w

section Homogeneous

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F}

/-- **A `C²` map homogeneous of degree two is half its Hessian at `0`**: if `f (c • x) = c² f x`
for every real `c`, then `f x = ½ D²f(0) x x` (differentiate `t ↦ f (t x) = t² f x` twice at
`0`). -/
theorem eq_inv_two_smul_fderiv_fderiv_zero_of_homogeneous (hf : ContDiff ℝ 2 f)
    (hhom : ∀ (c : ℝ) (x : E), f (c • x) = c ^ 2 • f x) (x : E) :
    f x = (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) 0 x x := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ f (s • x)) (fderiv ℝ f (t • x) x) t := by
    have h := (hd (t • x)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).smul_const x)
    rw [one_smul] at h
    exact h
  have h2 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2 • f x) ((2 * t) • f x) t := by
    have h := (hasDerivAt_pow 2 t).smul_const (f x)
    rw [Nat.cast_ofNat, pow_one] at h
    exact h
  have hfun : (fun s : ℝ ↦ f (s • x)) = fun s ↦ s ^ 2 • f x := funext fun s ↦ hhom s x
  have heq : (fun t : ℝ ↦ fderiv ℝ f (t • x) x) = fun t ↦ (2 * t) • f x :=
    funext fun t ↦ (h1 t).unique (hfun ▸ h2 t)
  have h3' : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (t • x)) (fderiv ℝ (fderiv ℝ f) 0 x) 0 := by
    have h := (hd2 ((0 : ℝ) • x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).smul_const x)
    rw [one_smul, zero_smul] at h
    exact h
  have h3 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (t • x) x) (fderiv ℝ (fderiv ℝ f) 0 x x) 0 :=
    (ContinuousLinearMap.apply ℝ F x).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3'
  have h4 : HasDerivAt (fun t : ℝ ↦ (2 * t) • f x) ((2 : ℝ) • f x) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).smul_const (f x)
    rw [mul_one] at h
    exact h
  rw [heq] at h3
  rw [h3.unique h4, smul_smul]
  norm_num

/-- **A `C²` map homogeneous of degree two is a quadratic map**: the quadratic map of half its
Hessian at `0` takes its values. -/
theorem toQuadraticMap_apply_of_homogeneous (hf : ContDiff ℝ 2 f)
    (hhom : ∀ (c : ℝ) (x : E), f (c • x) = c ^ 2 • f x) (x : E) :
    LinearMap.BilinMap.toQuadraticMap (ContinuousLinearMap.toLinearMap₁₂
      ((2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) 0)) x = f x := by
  rw [LinearMap.BilinMap.toQuadraticMap_apply,
    eq_inv_two_smul_fderiv_fderiv_zero_of_homogeneous hf hhom x]
  rfl

/-- **The derivative of a seminorm-bounded `C²` map homogeneous of degree two**: if
`f (c • x) = c² f x` and `‖f z‖ ≤ C p(z)²`, then `‖Df(a) u‖ ≤ 4 C p(a) p(u)`
(`norm_lineDeriv_le_of_norm_le` for the quadratic map of `toQuadraticMap_apply_of_homogeneous`):
the real form of research note rs103 (5.5) for a homogeneous force, such as the flat-trace cubic
force of the Wilson action. -/
theorem norm_fderiv_apply_le_of_homogeneous (hf : ContDiff ℝ 2 f)
    (hhom : ∀ (c : ℝ) (x : E), f (c • x) = c ^ 2 • f x) (p : Seminorm ℝ E) {C : ℝ}
    (hfp : ∀ z, ‖f z‖ ≤ C * p z ^ 2) (a u : E) : ‖fderiv ℝ f a u‖ ≤ 4 * C * p a * p u := by
  have hQ : ⇑(LinearMap.BilinMap.toQuadraticMap (ContinuousLinearMap.toLinearMap₁₂
      ((2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) 0))) = f :=
    funext (toQuadraticMap_apply_of_homogeneous hf hhom)
  rw [← (hf.differentiable (by norm_num) a).lineDeriv_eq_fderiv, ← hQ]
  exact norm_lineDeriv_le_of_norm_le _ p (fun z ↦ by rw [hQ]; exact hfp z) a u

/-- **The derivative of a `C²` map homogeneous of degree two is its Hessian at `0`**:
`Df(a) u = D²f(0) a u`. `Df(a) u` is the polar form `½ (D²f(0) a u + D²f(0) u a)` of the quadratic
map of `toQuadraticMap_apply_of_homogeneous`, and the Hessian is symmetric
(`ContDiffAt.isSymmSndFDerivAt`). -/
theorem fderiv_apply_eq_fderiv_fderiv_zero_of_homogeneous (hf : ContDiff ℝ 2 f)
    (hhom : ∀ (c : ℝ) (x : E), f (c • x) = c ^ 2 • f x) (a u : E) :
    fderiv ℝ f a u = fderiv ℝ (fderiv ℝ f) 0 a u := by
  have hs := (hf.contDiffAt (x := 0)).isSymmSndFDerivAt (by simp) u a
  have hl : lineDeriv ℝ f a u = polar (LinearMap.BilinMap.toQuadraticMap
      (ContinuousLinearMap.toLinearMap₁₂ ((2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) 0))) a u := by
    conv_lhs => rw [← funext (toQuadraticMap_apply_of_homogeneous hf hhom)]
    rw [QuadraticMap.lineDeriv]
  rw [← (hf.differentiable (by norm_num) a).lineDeriv_eq_fderiv, hl,
    LinearMap.BilinMap.polar_toQuadraticMap]
  have e (v w : E) : ((2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) 0) v w =
      (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) 0 v w := rfl
  change ((2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) 0) a u + ((2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) 0) u a = _
  rw [e, e, hs, ← add_smul]
  norm_num

end Homogeneous

section Complexification

variable {E Ec F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup Ec] [Module ℂ Ec]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The complexified quadratic map is bounded** (research note rs103 §5.3): if `Q_ℂ` extends
`Q` along `ι`, `‖Q x‖ ≤ C p(x)²`, and every `z` is `ι x + i ι y` with `p(x), p(y) ≤ q(z)`, then
`‖Q_ℂ z‖ ≤ 6 C q(z)²`. -/
theorem norm_le_of_complexification (Q : QuadraticMap ℝ E F) (Qc : QuadraticMap ℂ Ec F)
    (ι : E →+ Ec) (hι : ∀ x, Qc (ι x) = Q x) (p : Seminorm ℝ E) (q : Seminorm ℂ Ec) {C : ℝ}
    (hC : 0 ≤ C) (hQ : ∀ x, ‖Q x‖ ≤ C * p x ^ 2)
    (hspan : ∀ z, ∃ x y, z = ι x + Complex.I • ι y ∧ p x ≤ q z ∧ p y ≤ q z) (z : Ec) :
    ‖Qc z‖ ≤ 6 * C * q z ^ 2 := by
  obtain ⟨x, y, rfl, hx, hy⟩ := hspan z
  have hpol : polar Qc (ι x) (ι y) = polar Q x y := by
    rw [polar, polar, ← map_add, hι, hι, hι]
  have e : Qc (ι x + Complex.I • ι y) = Q x - Q y + Complex.I • polar Q x y := by
    rw [QuadraticMap.map_add Qc, Qc.map_smul, polar_smul_right, hpol, hι, hι, Complex.I_mul_I,
      neg_smul, one_smul, sub_eq_add_neg]
  have h1 : p x ^ 2 ≤ q _ ^ 2 := pow_le_pow_left₀ (apply_nonneg p x) hx 2
  have h2 : p y ^ 2 ≤ q _ ^ 2 := pow_le_pow_left₀ (apply_nonneg p y) hy 2
  have h3 : p x * p y ≤ q _ * q _ :=
    mul_le_mul hx hy (apply_nonneg p y) ((apply_nonneg p x).trans hx)
  calc ‖Qc (ι x + Complex.I • ι y)‖ = ‖Q x - Q y + Complex.I • polar Q x y‖ := by rw [e]
    _ ≤ ‖Q x‖ + ‖Q y‖ + ‖polar Q x y‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Complex.norm_I, one_mul]
        gcongr
        exact norm_sub_le _ _
    _ ≤ C * p x ^ 2 + C * p y ^ 2 + 4 * C * p x * p y :=
        add_le_add (add_le_add (hQ x) (hQ y)) (norm_polar_le_of_norm_le Q p hQ x y)
    _ ≤ 6 * C * q (ι x + Complex.I • ι y) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left h1 hC, mul_le_mul_of_nonneg_left h2 hC,
          mul_le_mul_of_nonneg_left h3 hC]

/-- **The derivative of a complexified quadratic force** (research note rs103 (5.5); auxiliary
toward T. Bałaban, CMP 102 (1985), 277, (189), NOT the source statement): in the setting of
`QuadraticMap.norm_le_of_complexification`, `‖polar Q_ℂ a u‖ ≤ 24 C q(a) q(u)`. -/
theorem norm_polar_le_of_complexification (Q : QuadraticMap ℝ E F) (Qc : QuadraticMap ℂ Ec F)
    (ι : E →+ Ec) (hι : ∀ x, Qc (ι x) = Q x) (p : Seminorm ℝ E) (q : Seminorm ℂ Ec) {C : ℝ}
    (hC : 0 ≤ C) (hQ : ∀ x, ‖Q x‖ ≤ C * p x ^ 2)
    (hspan : ∀ z, ∃ x y, z = ι x + Complex.I • ι y ∧ p x ≤ q z ∧ p y ≤ q z) (a u : Ec) :
    ‖polar Qc a u‖ ≤ 24 * C * q a * q u :=
  (norm_polar_le_of_norm_le Qc q (norm_le_of_complexification Q Qc ι hι p q hC hQ hspan) a
    u).trans_eq (by ring)

/-- **rs103 (5.5) as a line derivative**: `‖∂_u Q_ℂ(a)‖ ≤ 24 C q(a) q(u)`. -/
theorem norm_lineDeriv_le_of_complexification (Q : QuadraticMap ℝ E F)
    (Qc : QuadraticMap ℂ Ec F) (ι : E →+ Ec) (hι : ∀ x, Qc (ι x) = Q x) (p : Seminorm ℝ E)
    (q : Seminorm ℂ Ec) {C : ℝ} (hC : 0 ≤ C) (hQ : ∀ x, ‖Q x‖ ≤ C * p x ^ 2)
    (hspan : ∀ z, ∃ x y, z = ι x + Complex.I • ι y ∧ p x ≤ q z ∧ p y ≤ q z) (a u : Ec) :
    ‖lineDeriv ℂ Qc a u‖ ≤ 24 * C * q a * q u := by
  rw [QuadraticMap.lineDeriv]
  exact norm_polar_le_of_complexification Q Qc ι hι p q hC hQ hspan a u

end Complexification

end QuadraticMap

/-- **The decomposition hypothesis is satisfiable**: every complex number is `x + i y` with real
`x`, `y` of norm at most its norm. -/
theorem Complex.exists_ofReal_add_I_smul (z : ℂ) :
    ∃ x y : ℝ, z = (x : ℂ) + Complex.I • (y : ℂ) ∧ ‖x‖ ≤ ‖z‖ ∧ ‖y‖ ≤ ‖z‖ := by
  refine ⟨z.re, z.im, ?_, ?_, ?_⟩
  · rw [smul_eq_mul, mul_comm]
    exact (Complex.re_add_im z).symm
  · rw [Real.norm_eq_abs]
    exact Complex.abs_re_le_norm z
  · rw [Real.norm_eq_abs]
    exact Complex.abs_im_le_norm z

/-- **The derivative of a homogeneous map is homogeneous of one degree less**: if
`f (c • x) = c ^ (k + 2) • f x` for every scalar `c`, then `Df(c x) = c ^ (k + 1) Df(x)`, with no
regularity hypothesis (`fderiv_comp_smul`; at `c = 0`, `Df(0) = 0`: the derivative of
`t ↦ t ^ (k + 2) f v` vanishes at `0`). -/
theorem fderiv_smul_of_homogeneous {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {k : ℕ} (hhom : ∀ (c : 𝕜) (x : E), f (c • x) = c ^ (k + 2) • f x) (c : 𝕜)
    (x : E) : fderiv 𝕜 f (c • x) = c ^ (k + 1) • fderiv 𝕜 f x := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, zero_pow (Nat.succ_ne_zero _), zero_smul]
    by_cases hd : DifferentiableAt 𝕜 f 0
    · ext v
      have hd' : DifferentiableAt 𝕜 f ((0 : 𝕜) • v) := by rwa [zero_smul]
      have h1 : HasDerivAt (fun t : 𝕜 ↦ f (t • v)) (fderiv 𝕜 f 0 v) 0 := by
        have h := hd'.hasFDerivAt.comp_hasDerivAt (0 : 𝕜)
          ((hasDerivAt_id' (0 : 𝕜)).smul_const v)
        rw [one_smul, zero_smul] at h
        exact h
      have h2 : HasDerivAt (fun t : 𝕜 ↦ t ^ (k + 2) • f v) (0 : F) 0 := by
        have h := (hasDerivAt_pow (k + 2) (0 : 𝕜)).smul_const (f v)
        simpa using h
      have hfun : (fun t : 𝕜 ↦ f (t • v)) = fun t ↦ t ^ (k + 2) • f v :=
        funext fun t ↦ hhom t v
      rw [hfun] at h1
      simpa using h1.unique h2
    · exact fderiv_zero_of_not_differentiableAt hd
  · have h := fderiv_comp_smul (f := f) (x := x) c
    have hfun : (fun y ↦ f (c • y)) = c ^ (k + 2) • f := funext fun y ↦ hhom c y
    rw [hfun, fderiv_const_smul_field, Pi.smul_apply, pow_succ', mul_smul] at h
    exact smul_right_injective _ hc h.symm

/-- **A map homogeneous of degree one and differentiable at `0` is its derivative there**: if
`g (c • x) = c • g x` for every scalar `c`, then `g x = Dg(0) x` (the derivatives at `0` of
`t ↦ g (t x)` and `t ↦ t g x`). -/
theorem eq_fderiv_zero_apply_of_homogeneous {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {g : E → F} (hg : DifferentiableAt 𝕜 g 0) (hhom : ∀ (c : 𝕜) (x : E), g (c • x) = c • g x)
    (x : E) : g x = fderiv 𝕜 g 0 x := by
  have hd : DifferentiableAt 𝕜 g ((0 : 𝕜) • x) := by rwa [zero_smul]
  have h1 : HasDerivAt (fun t : 𝕜 ↦ g (t • x)) (fderiv 𝕜 g 0 x) 0 := by
    have h := hd.hasFDerivAt.comp_hasDerivAt (0 : 𝕜) ((hasDerivAt_id' (0 : 𝕜)).smul_const x)
    rw [one_smul, zero_smul] at h
    exact h
  have h2 : HasDerivAt (fun t : 𝕜 ↦ t • g x) (g x) 0 := by
    have h := (hasDerivAt_id' (0 : 𝕜)).smul_const (g x)
    rwa [one_smul] at h
  have hfun : (fun t : 𝕜 ↦ g (t • x)) = fun t ↦ t • g x := funext fun t ↦ hhom t x
  rw [hfun] at h1
  exact h2.unique h1

/-- **The Hessian of a map homogeneous of degree three is linear in the point**: if
`f (c • x) = c³ • f x` for every scalar `c` and `D²f` is differentiable at `0`, then
`D²f(x) = D³f(0) x` (`fderiv_smul_of_homogeneous` twice, then
`eq_fderiv_zero_apply_of_homogeneous`): the Hessian of a cubic form is a trilinear map. -/
theorem fderiv_fderiv_eq_fderiv_fderiv_fderiv_zero_apply_of_homogeneous {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : E → F} (hf : DifferentiableAt 𝕜 (fderiv 𝕜 (fderiv 𝕜 f)) 0)
    (hhom : ∀ (c : 𝕜) (x : E), f (c • x) = c ^ 3 • f x) (x : E) :
    fderiv 𝕜 (fderiv 𝕜 f) x = fderiv 𝕜 (fderiv 𝕜 (fderiv 𝕜 f)) 0 x := by
  have h1 (c : 𝕜) (y : E) : fderiv 𝕜 f (c • y) = c ^ (0 + 2) • fderiv 𝕜 f y :=
    fderiv_smul_of_homogeneous (k := 1) hhom c y
  refine eq_fderiv_zero_apply_of_homogeneous (𝕜 := 𝕜) (F := E →L[𝕜] E →L[𝕜] F)
    (g := fderiv 𝕜 (fderiv 𝕜 f)) hf (fun c y ↦ ?_) x
  rw [fderiv_smul_of_homogeneous h1 c y, zero_add, pow_one]
