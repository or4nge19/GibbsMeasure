/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.SecondInvariant
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Second derivatives of composites along a sequence of maps

Let `E : ℕ → Type*` be a family of normed spaces, `f t : E t → E (t + 1)` and `Z t : E 0 → E t`
the composites (`Z 0 = id`, `Z (t + 1) = f t ∘ Z t`). Two families of seminorms are carried along:
a "count" seminorm `p t` and a "sup" seminorm `q t`. If at the base points `Z t x` the first
derivative of `f t` multiplies `q` by at most `cq t` and `p` by at most `cp t`, and its second
derivative is bounded by `κ · p t u · q t v` in `p`, then the second derivative of the composite
obeys the recurrence `H (t + 1) = cp t · H t + κ (∏ cp)(∏ cq)`, whose solution is
`C (∏ cp)(∏ cq)` as soon as `κ ≤ C · cp t · (cq t - 1)`.

* `contDiffAt_composite`, `differentiableAt_composite`: regularity of the composites;
* `seminorm_fderiv_composite_le`: `p t (Z t′ h) ≤ (∏ c) · p 0 h`;
* `seminorm_fderiv_fderiv_composite_le`: the recurrence, by the second-order chain rule
  `fderiv_fderiv_comp_apply_of_contDiffAt`;
* `seminorm_secondFDeriv_composite_le_of_row_column`: the closed form;
* `seminorm_secondFDeriv_composite_le_of_row_column_of_scale`: the closed form when
  `cp t = L^{-d} cq t` and `cq t ≥ L > 1`, with `C = κ L^d / (L (L - 1))`;
* `seminorm_secondFDeriv_composite_le_of_row_column_witness`: every hypothesis at once on `ℝ`,
  with a nonzero second derivative.
-/

@[expose] public section

open Finset

section Composite

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : ℕ → Type*}
  [∀ t, NormedAddCommGroup (E t)] [∀ t, NormedSpace 𝕜 (E t)]

/-- **Composites along a sequence of `Cⁿ` maps are `Cⁿ`**: if `Z 0 = id`,
`Z (t + 1) = f t ∘ Z t` and every `f t` is `Cⁿ` at `Z t x`, then every `Z t` is `Cⁿ` at `x`. -/
theorem contDiffAt_composite {f : ∀ t, E t → E (t + 1)} {Z : ∀ t, E 0 → E t}
    (hZ0 : Z 0 = id) (hZ : ∀ t, Z (t + 1) = f t ∘ Z t) {x : E 0} {n : WithTop ℕ∞}
    (hf : ∀ t, ContDiffAt 𝕜 n (f t) (Z t x)) (t : ℕ) : ContDiffAt 𝕜 n (Z t) x := by
  induction t with
  | zero =>
    rw [hZ0]
    exact contDiffAt_id
  | succ t ih =>
    rw [hZ t]
    exact (hf t).comp x ih

/-- **Composites along a sequence of differentiable maps are differentiable**: if `Z 0 = id`,
`Z (t + 1) = f t ∘ Z t` and every `f t` is differentiable at `Z t x`, so is every `Z t` at `x`. -/
theorem differentiableAt_composite {f : ∀ t, E t → E (t + 1)} {Z : ∀ t, E 0 → E t}
    (hZ0 : Z 0 = id) (hZ : ∀ t, Z (t + 1) = f t ∘ Z t) {x : E 0}
    (hf : ∀ t, DifferentiableAt 𝕜 (f t) (Z t x)) (t : ℕ) : DifferentiableAt 𝕜 (Z t) x := by
  induction t with
  | zero =>
    rw [hZ0]
    exact differentiableAt_id
  | succ t ih =>
    rw [hZ t]
    exact (hf t).comp x ih

/-- **The first derivative of a composite along a sequence**: for seminorms `p t` on the
spaces and factors `c t ≥ 0` with `p (t + 1) (f t′(Z t x) h) ≤ c t · p t h`, the composite has
`p t (Z t′(x) h) ≤ (∏_{r < t} c r) · p 0 h`. -/
theorem seminorm_fderiv_composite_le {f : ∀ t, E t → E (t + 1)} {Z : ∀ t, E 0 → E t}
    (hZ0 : Z 0 = id) (hZ : ∀ t, Z (t + 1) = f t ∘ Z t) {x : E 0}
    (hf : ∀ t, DifferentiableAt 𝕜 (f t) (Z t x)) (p : ∀ t, Seminorm 𝕜 (E t)) {c : ℕ → ℝ}
    (hc : ∀ t, 0 ≤ c t) (hp : ∀ t h, p (t + 1) (fderiv 𝕜 (f t) (Z t x) h) ≤ c t * p t h)
    (t : ℕ) (h : E 0) : p t (fderiv 𝕜 (Z t) x h) ≤ (∏ r ∈ range t, c r) * p 0 h := by
  induction t generalizing h with
  | zero => simp [hZ0]
  | succ t ih =>
    rw [hZ t, fderiv_comp x (hf t) (differentiableAt_composite hZ0 hZ hf t),
      ContinuousLinearMap.comp_apply, prod_range_succ]
    calc p (t + 1) (fderiv 𝕜 (f t) (Z t x) (fderiv 𝕜 (Z t) x h)) ≤
        c t * p t (fderiv 𝕜 (Z t) x h) := hp t _
      _ ≤ c t * ((∏ r ∈ range t, c r) * p 0 h) := mul_le_mul_of_nonneg_left (ih h) (hc t)
      _ = (∏ r ∈ range t, c r) * c t * p 0 h := by ring

/-- **The second derivative of a composite along a sequence, by a recurrence**: let `p t` (a
"count" seminorm) and `q t` (a "sup" seminorm) be seminorms on the spaces, and assume at the base
points `Z t x` that the first derivative of `f t` has factor `cq t` for `q` and `cp t` for `p`, and
that the second derivative is mixed-bounded, `p (t + 1) (f t″(u, v)) ≤ κ · p t u · q t v`. Then
`p t (Z t″(x)(u, v)) ≤ H t · p 0 u · q 0 v` for every `H` with `H 0 ≥ 0` and
`cp t · H t + κ (∏_{r < t} cp r)(∏_{r < t} cq r) ≤ H (t + 1)`. Proof: the second-order chain rule
`(f ∘ g)″ = f″(g′ ·, g′ ·) + f′(g″)` (`fderiv_fderiv_comp_apply_of_contDiffAt`) and the
first-derivative bounds of the composites (`seminorm_fderiv_composite_le`). -/
theorem seminorm_fderiv_fderiv_composite_le {f : ∀ t, E t → E (t + 1)} {Z : ∀ t, E 0 → E t}
    (hZ0 : Z 0 = id) (hZ : ∀ t, Z (t + 1) = f t ∘ Z t) {x : E 0}
    (hf : ∀ t, ContDiffAt 𝕜 2 (f t) (Z t x)) (p q : ∀ t, Seminorm 𝕜 (E t))
    {cq cp : ℕ → ℝ} {κ : ℝ} {H : ℕ → ℝ} (hcq : ∀ t, 0 ≤ cq t) (hcp : ∀ t, 0 ≤ cp t)
    (hκ : 0 ≤ κ)
    (hq : ∀ t h, q (t + 1) (fderiv 𝕜 (f t) (Z t x) h) ≤ cq t * q t h)
    (hp : ∀ t h, p (t + 1) (fderiv 𝕜 (f t) (Z t x) h) ≤ cp t * p t h)
    (h2 : ∀ t u v, p (t + 1) (fderiv 𝕜 (fderiv 𝕜 (f t)) (Z t x) u v) ≤ κ * (p t u * q t v))
    (hH0 : 0 ≤ H 0)
    (hH : ∀ t, cp t * H t + κ * ((∏ r ∈ range t, cp r) * ∏ r ∈ range t, cq r) ≤ H (t + 1))
    (t : ℕ) (u v : E 0) :
    p t (fderiv 𝕜 (fderiv 𝕜 (Z t)) x u v) ≤ H t * (p 0 u * q 0 v) := by
  have hd : ∀ s, DifferentiableAt 𝕜 (f s) (Z s x) := fun s ↦ (hf s).differentiableAt (by simp)
  induction t generalizing u v with
  | zero =>
    have hid : fderiv 𝕜 (id : E 0 → E 0) = fun _ ↦ ContinuousLinearMap.id 𝕜 (E 0) :=
      funext fun _ ↦ fderiv_id
    have h0 : fderiv 𝕜 (fderiv 𝕜 (Z 0)) x = 0 := by
      rw [hZ0, hid]
      exact fderiv_const_apply _
    rw [h0, _root_.zero_apply, _root_.zero_apply, map_zero]
    exact mul_nonneg hH0 (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
  | succ t ih =>
    have hZt := contDiffAt_composite hZ0 hZ hf t
    rw [hZ t, fderiv_fderiv_comp_apply_of_contDiffAt (hf t) hZt u v]
    have hd1 := seminorm_fderiv_composite_le hZ0 hZ hd p hcp hp t u
    have hd2 := seminorm_fderiv_composite_le hZ0 hZ hd q hcq hq t v
    have hP : 0 ≤ ∏ r ∈ range t, cp r := prod_nonneg fun r _ ↦ hcp r
    have hQ : 0 ≤ ∏ r ∈ range t, cq r := prod_nonneg fun r _ ↦ hcq r
    have hu := apply_nonneg (p 0) u
    have hv := apply_nonneg (q 0) v
    refine (map_add_le_add _ _ _).trans ?_
    calc p (t + 1) (fderiv 𝕜 (fderiv 𝕜 (f t)) (Z t x) (fderiv 𝕜 (Z t) x u)
          (fderiv 𝕜 (Z t) x v)) + p (t + 1) (fderiv 𝕜 (f t) (Z t x)
            (fderiv 𝕜 (fderiv 𝕜 (Z t)) x u v)) ≤
        κ * (p t (fderiv 𝕜 (Z t) x u) * q t (fderiv 𝕜 (Z t) x v)) +
          cp t * p t (fderiv 𝕜 (fderiv 𝕜 (Z t)) x u v) :=
        add_le_add (h2 t _ _) (hp t _)
      _ ≤ κ * (((∏ r ∈ range t, cp r) * p 0 u) * ((∏ r ∈ range t, cq r) * q 0 v)) +
          cp t * (H t * (p 0 u * q 0 v)) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul hd1 hd2 (apply_nonneg _ _)
          (mul_nonneg hP hu)) hκ) (mul_le_mul_of_nonneg_left (ih u v) (hcp t))
      _ = (cp t * H t + κ * ((∏ r ∈ range t, cp r) * ∏ r ∈ range t, cq r)) *
          (p 0 u * q 0 v) := by ring
      _ ≤ H (t + 1) * (p 0 u * q 0 v) := mul_le_mul_of_nonneg_right (hH t) (mul_nonneg hu hv)

/-- **The second derivative of a composite along a sequence, closed form**: under the hypotheses of
`seminorm_fderiv_fderiv_composite_le`, if `κ ≤ C · cp t · (cq t - 1)` for every `t` (`C ≥ 0`),
then `p t (Z t″(x)(u, v)) ≤ C (∏_{r < t} cp r)(∏_{r < t} cq r) · p 0 u · q 0 v`: the sequence
`C (∏ cp)(∏ cq)` solves the recurrence. -/
theorem seminorm_secondFDeriv_composite_le_of_row_column {f : ∀ t, E t → E (t + 1)}
    {Z : ∀ t, E 0 → E t} (hZ0 : Z 0 = id) (hZ : ∀ t, Z (t + 1) = f t ∘ Z t) {x : E 0}
    (hf : ∀ t, ContDiffAt 𝕜 2 (f t) (Z t x)) (p q : ∀ t, Seminorm 𝕜 (E t))
    {cq cp : ℕ → ℝ} {κ C : ℝ} (hcq : ∀ t, 0 ≤ cq t) (hcp : ∀ t, 0 ≤ cp t) (hκ : 0 ≤ κ)
    (hC : 0 ≤ C)
    (hq : ∀ t h, q (t + 1) (fderiv 𝕜 (f t) (Z t x) h) ≤ cq t * q t h)
    (hp : ∀ t h, p (t + 1) (fderiv 𝕜 (f t) (Z t x) h) ≤ cp t * p t h)
    (h2 : ∀ t u v, p (t + 1) (fderiv 𝕜 (fderiv 𝕜 (f t)) (Z t x) u v) ≤ κ * (p t u * q t v))
    (hrate : ∀ t, κ ≤ C * (cp t * (cq t - 1))) (t : ℕ) (u v : E 0) :
    p t (fderiv 𝕜 (fderiv 𝕜 (Z t)) x u v) ≤
      C * ((∏ r ∈ range t, cp r) * ∏ r ∈ range t, cq r) * (p 0 u * q 0 v) := by
  refine seminorm_fderiv_fderiv_composite_le hZ0 hZ hf p q hcq hcp hκ hq hp h2
    (H := fun t ↦ C * ((∏ r ∈ range t, cp r) * ∏ r ∈ range t, cq r)) (by simpa using hC)
    (fun s ↦ ?_) t u v
  have hP : 0 ≤ (∏ r ∈ range s, cp r) * ∏ r ∈ range s, cq r :=
    mul_nonneg (prod_nonneg fun r _ ↦ hcp r) (prod_nonneg fun r _ ↦ hcq r)
  simp only [prod_range_succ]
  calc cp s * (C * ((∏ r ∈ range s, cp r) * ∏ r ∈ range s, cq r)) +
        κ * ((∏ r ∈ range s, cp r) * ∏ r ∈ range s, cq r) ≤
      cp s * (C * ((∏ r ∈ range s, cp r) * ∏ r ∈ range s, cq r)) +
        C * (cp s * (cq s - 1)) * ((∏ r ∈ range s, cp r) * ∏ r ∈ range s, cq r) :=
      add_le_add_right (mul_le_mul_of_nonneg_right (hrate s) hP) _
    _ = C * ((∏ r ∈ range s, cp r) * cp s * ((∏ r ∈ range s, cq r) * cq s)) := by ring

/-- **The second derivative of a composite along a sequence, at a scale**: if the count factor is
the sup factor divided by `L^d`, `cp t = L^{-d} cq t`, and `cq t ≥ L > 1`, then
`p t (Z t″(x)(u, v)) ≤ κ L^d / (L (L - 1)) · (∏_{r < t} L^{-d} cq r)(∏_{r < t} cq r) ·
p 0 u · q 0 v` (`seminorm_secondFDeriv_composite_le_of_row_column` at
`C = κ L^d / (L (L - 1))`, since `cq (cq - 1) ≥ L (L - 1)`). -/
theorem seminorm_secondFDeriv_composite_le_of_row_column_of_scale {f : ∀ t, E t → E (t + 1)}
    {Z : ∀ t, E 0 → E t} (hZ0 : Z 0 = id) (hZ : ∀ t, Z (t + 1) = f t ∘ Z t) {x : E 0}
    (hf : ∀ t, ContDiffAt 𝕜 2 (f t) (Z t x)) (p q : ∀ t, Seminorm 𝕜 (E t))
    {cq : ℕ → ℝ} {κ L : ℝ} (d : ℕ) (hL : 1 < L) (hcq : ∀ t, L ≤ cq t) (hκ : 0 ≤ κ)
    (hq : ∀ t h, q (t + 1) (fderiv 𝕜 (f t) (Z t x) h) ≤ cq t * q t h)
    (hp : ∀ t h, p (t + 1) (fderiv 𝕜 (f t) (Z t x) h) ≤ (L ^ d)⁻¹ * cq t * p t h)
    (h2 : ∀ t u v, p (t + 1) (fderiv 𝕜 (fderiv 𝕜 (f t)) (Z t x) u v) ≤ κ * (p t u * q t v))
    (t : ℕ) (u v : E 0) :
    p t (fderiv 𝕜 (fderiv 𝕜 (Z t)) x u v) ≤
      κ * L ^ d / (L * (L - 1)) * ((∏ r ∈ range t, (L ^ d)⁻¹ * cq r) * ∏ r ∈ range t, cq r) *
        (p 0 u * q 0 v) := by
  have hL0 : 0 < L := by linarith
  have hLd : 0 < L ^ d := pow_pos hL0 d
  have hcq0 : ∀ t, 0 ≤ cq t := fun t ↦ by linarith [hcq t]
  refine seminorm_secondFDeriv_composite_le_of_row_column hZ0 hZ hf p q hcq0
    (fun t ↦ mul_nonneg (inv_nonneg.2 hLd.le) (hcq0 t)) hκ
    (div_nonneg (mul_nonneg hκ hLd.le) (mul_nonneg hL0.le (by linarith))) hq hp h2 (fun s ↦ ?_)
    t u v
  have h1 : L * (L - 1) ≤ cq s * (cq s - 1) :=
    mul_le_mul (hcq s) (by linarith [hcq s]) (by linarith) (hcq0 s)
  have hpos : 0 < L * (L - 1) := mul_pos hL0 (by linarith)
  have hLm : L - 1 ≠ 0 := (show (0 : ℝ) < L - 1 by linarith).ne'
  calc κ = κ * L ^ d / (L * (L - 1)) * ((L ^ d)⁻¹ * (L * (L - 1))) := by
        field_simp [hLd.ne', hL0.ne', hLm]
    _ ≤ κ * L ^ d / (L * (L - 1)) * ((L ^ d)⁻¹ * (cq s * (cq s - 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hLd.le))
          (div_nonneg (mul_nonneg hκ hLd.le) hpos.le)
    _ = κ * L ^ d / (L * (L - 1)) * ((L ^ d)⁻¹ * cq s * (cq s - 1)) := by ring

end Composite

/-- The derivative of `y ↦ 2 y + y²` at `x` is multiplication by `2 + 2 x`. -/
theorem hasFDerivAt_two_mul_add_sq (x : ℝ) :
    HasFDerivAt (fun y : ℝ ↦ 2 * y + y ^ 2)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 + 2 * x)) x := by
  have h1 := ((hasDerivAt_id' x).const_mul 2).add (hasDerivAt_pow 2 x)
  have h : HasDerivAt (fun y : ℝ ↦ 2 * y + y ^ 2) (2 + 2 * x) x := by
    convert h1 using 1
    norm_num
  exact h.hasFDerivAt

/-- The derivative of `y ↦ 2 y + y²` as a function of the point. -/
theorem fderiv_two_mul_add_sq :
    fderiv ℝ (fun y : ℝ ↦ 2 * y + y ^ 2) =
      fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 + 2 * x) :=
  funext fun x ↦ (hasFDerivAt_two_mul_add_sq x).fderiv

/-- The second derivative of `y ↦ 2 y + y²` at `0`: `(u, v) ↦ 2 u v`. -/
theorem fderiv_fderiv_two_mul_add_sq_apply (u v : ℝ) :
    fderiv ℝ (fderiv ℝ (fun y : ℝ ↦ 2 * y + y ^ 2)) 0 u v = 2 * u * v := by
  have hfun : (fun x : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 + 2 * x)) =
      fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) 2 +
        x • ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) 2 := by
    funext x
    ext
    simp
    ring
  have h2 : HasFDerivAt (fun x : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 + 2 * x))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) 2))
        0 := by
    rw [hfun]
    have h0 := (hasFDerivAt_const (𝕜 := ℝ) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (2 : ℝ)) (0 : ℝ)).add ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 : ℝ)))
    rw [zero_add] at h0
    exact h0
  rw [fderiv_two_mul_add_sq, h2.fderiv]
  simp
  ring

/-- **Joint witness of the hypotheses of `seminorm_secondFDeriv_composite_le_of_row_column`** at
`E t = ℝ`, `f t = g`, `g y = 2 y + y²`, `Z t = g^[t]`, `x = 0`, `p t = q t = ‖·‖`, `cq = cp = 2`,
`κ = C = 2`: the composite equations, `C²` at the base points (all equal to `0`), the first
derivative factor `2` for both seminorms, the mixed bound of the second derivative with `κ = 2`,
and `κ ≤ C · cp · (cq - 1)`. The last conjunct is the theorem's conclusion at these data (an
instantiation check of the dependent family `E`).

Exercises: (i) premise satisfiability of the theorem (all its hypotheses jointly); (iii) the
second derivative of `g` at the base point is not `0` (`g″(0)(1, 1) = 2`), so the mixed
second-derivative hypothesis is not met vacuously. Not (ii). -/
theorem seminorm_secondFDeriv_composite_le_of_row_column_witness :
    let g : ℝ → ℝ := fun y ↦ 2 * y + y ^ 2
    g^[0] = id ∧ (∀ t, g^[t + 1] = g ∘ g^[t]) ∧ (∀ t, ContDiffAt ℝ 2 g (g^[t] 0)) ∧
      (∀ (t : ℕ) (h : ℝ), normSeminorm ℝ ℝ (fderiv ℝ g (g^[t] 0) h) ≤
        2 * normSeminorm ℝ ℝ h) ∧
      (∀ (t : ℕ) (u v : ℝ), normSeminorm ℝ ℝ (fderiv ℝ (fderiv ℝ g) (g^[t] 0) u v) ≤
        2 * (normSeminorm ℝ ℝ u * normSeminorm ℝ ℝ v)) ∧
      (2 : ℝ) ≤ 2 * (2 * (2 - 1)) ∧ fderiv ℝ (fderiv ℝ g) 0 1 1 ≠ 0 ∧
      ∀ (t : ℕ) (u v : ℝ), ‖fderiv ℝ (fderiv ℝ (g^[t])) 0 u v‖ ≤
        2 * ((∏ _r ∈ Finset.range t, (2 : ℝ)) * ∏ _r ∈ Finset.range t, (2 : ℝ)) * (‖u‖ * ‖v‖) := by
  intro g
  have hg0 : g 0 = 0 := by
    change (2 : ℝ) * 0 + 0 ^ 2 = 0
    norm_num
  have hfix : ∀ t, g^[t] 0 = 0 := fun t ↦ Function.iterate_fixed hg0 t
  have hcd : ContDiff ℝ 2 g := by
    change ContDiff ℝ 2 (fun y : ℝ ↦ 2 * y + y ^ 2)
    fun_prop
  have hD1 : ∀ h : ℝ, fderiv ℝ g 0 h = 2 * h := fun h ↦ by
    change fderiv ℝ (fun y : ℝ ↦ 2 * y + y ^ 2) 0 h = 2 * h
    rw [fderiv_two_mul_add_sq]
    simp
    ring
  have hD2 : ∀ u v : ℝ, fderiv ℝ (fderiv ℝ g) 0 u v = 2 * u * v :=
    fderiv_fderiv_two_mul_add_sq_apply
  have hq : ∀ (t : ℕ) (h : ℝ), normSeminorm ℝ ℝ (fderiv ℝ g (g^[t] 0) h) ≤
      2 * normSeminorm ℝ ℝ h := fun t h ↦ by
    simp only [coe_normSeminorm]
    rw [hfix t, hD1, norm_mul, Real.norm_two]
  have h2 : ∀ (t : ℕ) (u v : ℝ), normSeminorm ℝ ℝ (fderiv ℝ (fderiv ℝ g) (g^[t] 0) u v) ≤
      2 * (normSeminorm ℝ ℝ u * normSeminorm ℝ ℝ v) := fun t u v ↦ by
    simp only [coe_normSeminorm]
    rw [hfix t, hD2, norm_mul, norm_mul, Real.norm_two, mul_assoc]
  refine ⟨Function.iterate_zero g, fun t ↦ Function.iterate_succ' g t,
    fun t ↦ hcd.contDiffAt, hq, h2, by norm_num, by rw [hD2]; norm_num, fun t u v ↦ ?_⟩
  have key := seminorm_secondFDeriv_composite_le_of_row_column (E := fun _ ↦ ℝ) (f := fun _ ↦ g)
    (Z := fun t ↦ g^[t]) (Function.iterate_zero g) (fun t ↦ Function.iterate_succ' g t)
    (x := 0) (fun t ↦ hcd.contDiffAt) (fun _ ↦ normSeminorm ℝ ℝ) (fun _ ↦ normSeminorm ℝ ℝ)
    (cq := fun _ ↦ 2) (cp := fun _ ↦ 2) (κ := 2) (C := 2) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (by norm_num) (by norm_num) hq hq h2 (fun _ ↦ by norm_num) t u v
  simpa only [coe_normSeminorm] using key

/-! ### Axiom guards -/

/-- info:
'contDiffAt_composite'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiffAt_composite

/-- info:
'differentiableAt_composite'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms differentiableAt_composite

/-- info:
'seminorm_fderiv_composite_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms seminorm_fderiv_composite_le

/-- info:
'seminorm_fderiv_fderiv_composite_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms seminorm_fderiv_fderiv_composite_le

/-- info:
'seminorm_secondFDeriv_composite_le_of_row_column'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms seminorm_secondFDeriv_composite_le_of_row_column

/-- info:
'seminorm_secondFDeriv_composite_le_of_row_column_of_scale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms seminorm_secondFDeriv_composite_le_of_row_column_of_scale

/-- info:
'hasFDerivAt_two_mul_add_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasFDerivAt_two_mul_add_sq

/-- info:
'fderiv_two_mul_add_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_two_mul_add_sq

/-- info:
'fderiv_fderiv_two_mul_add_sq_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_fderiv_two_mul_add_sq_apply

/-- info:
'seminorm_secondFDeriv_composite_le_of_row_column_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms seminorm_secondFDeriv_composite_le_of_row_column_witness
