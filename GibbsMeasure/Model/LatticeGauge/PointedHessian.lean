/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SecondMomentDecay
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticWord
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Translation

/-!
# Pointed Hessian kernels of the heat trace of a local family in a link field

A **local family** (`LinkFamily`) is a finite family of monomials `m` with displacement `v_m`,
matrix `M_m` and chain of links `γ_m`; at the link field `B` it is the operator
`(H_B c)(y) = ∑_m e^{i⟨γ_m(· - y), B⟩} M_m c(y - v_m)` (`LinkFamily.siteOp`). It is
**covariant with charge `q`** (`LinkFamily.IsCovariant`) if every chain runs from `0` to `-v_m`:
`⟨γ_m, dλ⟩ = q (λ(-v_m) - λ(0))`, so that `H_{B + dλ}` is `H_B` conjugated by `e^{-iqλ}`.

* `LinkFamily.siteOp_iterate`, `LinkFamily.sum_siteOp_iterate_apply_single`: the powers of `H_B`
  are sums over words, and the trace of the diagonal block at `0` of `H_B^N` is the sum over the
  closed words of `e^{i⟨γ_w, B⟩} tr M_w` (`LinkFamily.pointedTrace`).
* `LinkFamily.pointedTrace_smul_affine`: **the magnetic restriction**: in an affine field `a`,
  `a(x + y, μ) = a(x, μ) + (dλ_y)(x, μ)`, `λ_y = θ(y, ·)`, the pointed trace of a covariant family
  at the field `s a` is the trace per cell of the twisted power, for the phase `s q θ`, of the
  affine family `∑_m δ_{v_m} e^{is⟨γ_m, a⟩} M_m` (`LinkFamily.affineFamily`).
* `LinkFamily.hessN`, `LinkFamily.hasDerivAt_deriv_pointedTrace`: **the pointed Hessian kernel**
  `-∑_{w closed} γ_w(b) γ_w(b') tr M_w` is the second derivative at `B = 0` of `tr (H_B^N)(0, 0)`
  in the directions `δ_b`, `δ_{b'}`.
* `LinkFamily.cellTrace_pow_comp_two`: for any kernel jet `J` of the affine family,
  `τ((J^N)₂) = ½ ∑_{b,b'} a(b) a(b') hessN(b, b')` (the jets of the twisted powers and of the
  closed-word exponential polynomial agree to second order).
* `hessHeat`, `heatCoeff_two_eq`: **the heat Hessian kernel**
  `∑_N (-σ)^N/N! hessN N` (the Hessian at `B = 0` of `τ₀(e^{-σH_B})`, term by term) and
  `a₂(σ) = ½ ∑_{b,b'} a(b) a(b') hessHeat σ (b, b')`, under bounds on the displacements and
  chains (`sum_abs_mul_norm_hessN_le`, `summable_heat_hessN`).
* `tsum_ite_hessHeat`: **the zeroth moments vanish by gauge covariance**:
  `∑_{b' ∥ ν} hessHeat σ (b, b') = 0`; `momentSummable_re_hessHeat`: the real part is moment
  summable.
* `re_heatCoeff_two_eq_cfCoeffD`, `re_heatCoeff_two_eq_quarter_incrementCoeffD`: in the
  symmetric gauge `a_f` of a constant curvature `f`, **`Re a₂(σ)` is the coefficient along the
  constant curvature field of `K_σ = Re hessHeat σ`**, and if the second moments of `K_σ` are
  isotropic with constant `β`, then the coupling-increment coefficient of `K_σ` is `β` and
  `Re a₂(σ) = ¼ β ∑_{κ,λ} f_{κλ}²` (`cfCoeffD_eq_quarter_incrementCoeffD_mul`).

The isotropy of the second moments (hypercubic symmetry of the family) is a hypothesis here.
-/

@[expose] public section

open Complex Finset MagneticKernel
open scoped Matrix Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Chains of links and link fields -/

omit [Fintype ι] [DecidableEq ι] in
/-- The translate of a link by `linkTranslate` (`BackgroundField.Translation`) is
`⟨x + y, μ⟩`. -/
@[simp]
theorem linkTranslate_eq_mk (y : ι → ℤ) (l : LatticeLink (ι → ℤ) ι) :
    linkTranslate y l = ⟨l.site + y, l.dir⟩ :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem linkTranslate_zero (l : LatticeLink (ι → ℤ) ι) : linkTranslate (0 : ι → ℤ) l = l := by
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem linkTranslate_linkTranslate (y z : ι → ℤ) (l : LatticeLink (ι → ℤ) ι) :
    linkTranslate y (linkTranslate z l) = linkTranslate (z + y) l := by
  simp [add_assoc]

/-- The pairing `⟨γ, B⟩ = ∑_l γ(l) B(l)` of a finitely supported chain of links with a link
field. -/
noncomputable def chainPair (γ : LatticeLink (ι → ℤ) ι →₀ ℝ) (B : LatticeLink (ι → ℤ) ι → ℝ) :
    ℝ :=
  γ.sum fun l t ↦ t * B l

omit [Fintype ι] [DecidableEq ι] in
theorem chainPair_add_left (γ γ' : LatticeLink (ι → ℤ) ι →₀ ℝ)
    (B : LatticeLink (ι → ℤ) ι → ℝ) : chainPair (γ + γ') B = chainPair γ B + chainPair γ' B :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem chainPair_zero_left (B : LatticeLink (ι → ℤ) ι → ℝ) : chainPair 0 B = 0 := by
  simp [chainPair]

omit [Fintype ι] [DecidableEq ι] in
theorem chainPair_add_right (γ : LatticeLink (ι → ℤ) ι →₀ ℝ)
    (B B' : LatticeLink (ι → ℤ) ι → ℝ) :
    chainPair γ (B + B') = chainPair γ B + chainPair γ B' := by
  simp only [chainPair, Pi.add_apply, mul_add, Finsupp.sum_add]

omit [Fintype ι] [DecidableEq ι] in
theorem chainPair_smul_right (γ : LatticeLink (ι → ℤ) ι →₀ ℝ) (s : ℝ)
    (B : LatticeLink (ι → ℤ) ι → ℝ) : chainPair γ (s • B) = s * chainPair γ B := by
  simp only [chainPair, Pi.smul_apply, smul_eq_mul, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ ↦ by ring

omit [Fintype ι] [DecidableEq ι] in
theorem chainPair_mapDomain_linkTranslate (γ : LatticeLink (ι → ℤ) ι →₀ ℝ) (y : ι → ℤ)
    (B : LatticeLink (ι → ℤ) ι → ℝ) :
    chainPair (γ.mapDomain (linkTranslate y)) B = chainPair γ (fun l ↦ B (linkTranslate y l)) := by
  unfold chainPair
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _]

/-- **The discrete gradient** `(dλ)(x, μ) = λ(x + e_μ) - λ(x)` of a function on the sites. -/
def linkGrad (lam : (ι → ℤ) → ℝ) (l : LatticeLink (ι → ℤ) ι) : ℝ :=
  fwdDiff (Pi.single l.dir 1) lam l.site

omit [Fintype ι] in
theorem linkGrad_apply (lam : (ι → ℤ) → ℝ) (l : LatticeLink (ι → ℤ) ι) :
    linkGrad lam l = lam (l.site + Pi.single l.dir 1) - lam l.site := rfl

/-! ### Local families of reduced kernels in a link field -/

/-- **A local exponential family of reduced kernels in a link field**: monomials `m ∈ K` with a
displacement `v m`, a matrix `M m` and a chain `γ m`. At the link field `B` the monomial `m` at
the site `y` is `e^{i⟨γ_m(· - y), B⟩} M_m` (`siteOp`). -/
structure LinkFamily (K ι n : Type*) where
  /-- The displacements of the monomials. -/
  v : K → ι → ℤ
  /-- The matrices of the monomials. -/
  M : K → Matrix n n ℂ
  /-- The chains of the phases of the monomials. -/
  γ : K → LatticeLink (ι → ℤ) ι →₀ ℝ

namespace LinkFamily

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] (F : LinkFamily K ι n)

/-- **The operator of a local family at the link field `B`**:
`(H_B c)(y) = ∑_m e^{i⟨γ_m(· - y), B⟩} M_m c(y - v_m)`. -/
noncomputable def siteOp (B : LatticeLink (ι → ℤ) ι → ℝ) (c : (ι → ℤ) → n → ℂ) :
    (ι → ℤ) → n → ℂ :=
  fun y ↦ ∑ m, exp (I * chainPair ((F.γ m).mapDomain (linkTranslate y)) B) •
    (F.M m *ᵥ c (y - F.v m))

/-- **Gauge covariance with charge `q`**: the chain of each monomial runs from `0` to `-v_m`,
`⟨γ_m, dλ⟩ = q (λ(-v_m) - λ(0))`; then `H_{B + dλ} = e^{-iqλ} H_B e^{iqλ}`. -/
def IsCovariant (q : ℝ) : Prop :=
  ∀ m (lam : (ι → ℤ) → ℝ), chainPair (F.γ m) (linkGrad lam) = q * (lam (-F.v m) - lam 0)

/-- The chain of a word started at the site `y`: `∑_k γ_{w_k}(· - y_k)`,
`y_k = y - v_{w_0} - ⋯ - v_{w_{k-1}}`. -/
noncomputable def wordChain : (y : ι → ℤ) → {N : ℕ} → (Fin N → K) → LatticeLink (ι → ℤ) ι →₀ ℝ
  | _, 0, _ => 0
  | y, _ + 1, w => (F.γ (w 0)).mapDomain (linkTranslate y) + wordChain (y - F.v (w 0)) (Fin.tail w)

omit [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem wordChain_cons (y : ι → ℤ) {N : ℕ} (m : K) (w : Fin N → K) :
    F.wordChain y (Fin.cons m w : Fin (N + 1) → K) =
      (F.γ m).mapDomain (linkTranslate y) + F.wordChain (y - F.v m) w := by
  simp only [wordChain, Fin.cons_zero, Fin.tail_cons]

omit [Fintype ι] [DecidableEq ι] in
/-- **The powers of the operator as sums over words**:
`(H_B^N c)(y) = ∑_w e^{i⟨γ_w(y), B⟩} M_w c(y - v_w)`. -/
theorem siteOp_iterate (B : LatticeLink (ι → ℤ) ι → ℝ) (N : ℕ) (c : (ι → ℤ) → n → ℂ)
    (y : ι → ℤ) :
    ((F.siteOp B)^[N] c) y = ∑ w : Fin N → K, exp (I * chainPair (F.wordChain y w) B) •
      (wordProd F.M w *ᵥ c (y - wordSum F.v w)) := by
  induction N generalizing y with
  | zero =>
    rw [Fintype.sum_eq_single (fun i ↦ i.elim0) (fun w hw ↦ absurd (funext fun i ↦ i.elim0) hw)]
    simp [wordChain, wordProd, wordSum]
  | succ N ih =>
    rw [Function.iterate_succ_apply', siteOp]
    simp_rw [ih, Matrix.mulVec_sum, Finset.smul_sum]
    rw [← (Fin.consEquiv fun _ : Fin (N + 1) ↦ K).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    change _ = exp (I * chainPair (F.wordChain y (Fin.cons m w : Fin (N + 1) → K)) B) •
      (wordProd F.M (Fin.cons m w : Fin (N + 1) → K) *ᵥ
        c (y - wordSum F.v (Fin.cons m w : Fin (N + 1) → K)))
    rw [wordChain_cons, wordSum_cons, chainPair_add_left]
    simp only [wordProd, Fin.cons_zero, Fin.tail_cons, Matrix.mulVec_smul, smul_smul,
      Matrix.mulVec_mulVec, sub_sub]
    congr 1
    rw [← Complex.exp_add]
    push_cast
    ring_nf

/-- **The pointed trace** `tr (H_B^N)(0, 0)`: the sum over the closed words of
`e^{i⟨γ_w, B⟩} tr M_w` (`sum_siteOp_iterate_apply_single`). -/
noncomputable def pointedTrace (B : LatticeLink (ι → ℤ) ι → ℝ) (N : ℕ) : ℂ :=
  ∑ w : Fin N → K, if wordSum F.v w = 0 then
    exp (I * chainPair (F.wordChain 0 w) B) * (wordProd F.M w).trace else 0

omit [DecidableEq ι] in
/-- **The pointed trace is the trace of the diagonal block at `0` of `H_B^N`.** -/
theorem sum_siteOp_iterate_apply_single (B : LatticeLink (ι → ℤ) ι → ℝ) (N : ℕ) :
    ∑ j, ((F.siteOp B)^[N] (fun y ↦ if y = 0 then Pi.single j 1 else 0)) 0 j =
      F.pointedTrace B N := by
  simp_rw [siteOp_iterate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zero_sub, neg_eq_zero]
  rw [Finset.sum_comm, pointedTrace]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs with hw
  · rw [← Finset.mul_sum, Matrix.trace]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  · simp

/-! ### Gauge covariance and the magnetic restriction -/

variable {F}

omit [Fintype ι] [Fintype K] [Fintype n] [DecidableEq n] in
/-- **The chain of a word is covariant**: `⟨γ_w(y), dλ⟩ = q (λ(y - v_w) - λ(y))`. -/
theorem chainPair_wordChain_linkGrad {q : ℝ} (hF : F.IsCovariant q) (lam : (ι → ℤ) → ℝ)
    (y : ι → ℤ) {N : ℕ} (w : Fin N → K) :
    chainPair (F.wordChain y w) (linkGrad lam) = q * (lam (y - wordSum F.v w) - lam y) := by
  induction N generalizing y with
  | zero => simp [wordChain, wordSum]
  | succ N ih =>
    rw [← Fin.cons_self_tail w, wordChain_cons, wordSum_cons, chainPair_add_left,
      chainPair_mapDomain_linkTranslate, ih]
    have h := hF (w 0) fun x ↦ lam (x + y)
    have hg : (fun l ↦ linkGrad lam (linkTranslate y l)) = linkGrad fun x ↦ lam (x + y) := by
      funext l
      simp only [linkGrad_apply, linkTranslate_eq_mk]
      congr 2
      abel
    rw [hg, h]
    simp only [zero_add]
    have e : y - (F.v (w 0) + wordSum F.v (Fin.tail w)) =
        y - F.v (w 0) - wordSum F.v (Fin.tail w) := by abel
    rw [e, show -F.v (w 0) + y = y - F.v (w 0) by abel]
    ring

/-- The sum `∑_k α_{w_k}` of a word. -/
def wordAlpha (α : K → ℝ) : {N : ℕ} → (Fin N → K) → ℝ
  | 0, _ => 0
  | _ + 1, w => α (w 0) + wordAlpha α (Fin.tail w)

omit [Fintype ι] [Fintype K] [Fintype n] [DecidableEq n] in
/-- **The phase of a word in an affine field**: if `a(x + y, μ) = a(x, μ) + (dλ_y)(x, μ)` with
`λ_y = θ(y, ·)`, then
`⟨γ_w(y), a⟩ = ∑_k ⟨γ_{w_k}, a⟩ - q (θ(y, v_w) - ∑_{k<l} θ(v_{w_k}, v_{w_l}))`. -/
theorem chainPair_wordChain_affine {q : ℝ} (hF : F.IsCovariant q)
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    {a : LatticeLink (ι → ℤ) ι → ℝ}
    (ha : ∀ y l, a (linkTranslate y l) = a l + linkGrad (fun x ↦ θ y x) l) (y : ι → ℤ) {N : ℕ}
    (w : Fin N → K) :
    chainPair (F.wordChain y w) a = wordAlpha (fun m ↦ chainPair (F.γ m) a) w -
      q * (θ y (wordSum F.v w) - wordArea θ F.v w) := by
  induction N generalizing y with
  | zero => simp [wordChain, wordAlpha, wordSum, wordArea]
  | succ N ih =>
    rw [← Fin.cons_self_tail w, wordChain_cons, wordSum_cons, chainPair_add_left,
      chainPair_mapDomain_linkTranslate, ih]
    have hshift : (fun l ↦ a (linkTranslate y l)) = a + linkGrad (fun x ↦ θ y x) := by
      funext l
      exact ha y l
    rw [hshift, chainPair_add_right, hF]
    simp only [wordAlpha, wordArea, Fin.cons_zero, Fin.tail_cons, map_neg, map_zero, map_sub,
      map_add, AddMonoidHom.sub_apply]
    ring

omit [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem wordArea_congr_mul {G : Type*} [AddCommGroup G] (θ θ' : G →+ G →+ ℝ) (c : ℝ)
    (h : ∀ x y, θ' x y = c * θ x y) (v : K → G) {N : ℕ} (w : Fin N → K) :
    wordArea θ' v w = c * wordArea θ v w := by
  induction N with
  | zero => simp [wordArea]
  | succ N ih => rw [wordArea, wordArea, ih, h]; ring

omit [Fintype ι] [DecidableEq ι] [Fintype K] in
theorem wordProd_exp_smul (α : K → ℝ) (s : ℝ) (A : K → Matrix n n ℂ) {N : ℕ} (w : Fin N → K) :
    wordProd (fun m ↦ exp (I * (s * α m)) • A m) w =
      exp (I * (s * wordAlpha α w)) • wordProd A w := by
  induction N with
  | zero => simp [wordProd, wordAlpha]
  | succ N ih =>
    simp only [wordProd, wordAlpha, ih, smul_mul_smul_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- **The affine family**: the magnetic monomials `∑_m δ_{v_m} e^{is⟨γ_m, a⟩} M_m` of a local
family at the field `s a`. -/
noncomputable def affineFamily (F : LinkFamily K ι n) (a : LatticeLink (ι → ℤ) ι → ℝ) (s : ℝ) :
    (ι → ℤ) →₀ Matrix n n ℂ :=
  ∑ m, Finsupp.single (F.v m) (exp (I * (s * chainPair (F.γ m) a)) • F.M m)

/-- **The magnetic restriction**: in an affine field `a`, `a(x + y, μ) = a(x, μ) + (dλ_y)(x, μ)`,
`λ_y = θ(y, ·)`, `θ = intPhase Θ`, the pointed trace of a covariant family at the
field `s a` is the trace per cell of the twisted power of the affine family for the phase
`s q θ`. -/
theorem pointedTrace_smul_affine {q : ℝ} (hF : F.IsCovariant q) (Θ : ι → ι → ℝ)
    {a : LatticeLink (ι → ℤ) ι → ℝ}
    (ha : ∀ y l, a (linkTranslate y l) = a l + linkGrad (fun x ↦ intPhase Θ y x) l) (s : ℝ)
    (N : ℕ) :
    F.pointedTrace (s • a) N = cellTrace (twistPow (s • intPhase fun a b ↦ q * Θ a b)
      (affineFamily F a s) N) := by
  classical
  rw [affineFamily, cellTrace_twistPow_sum_single, pointedTrace]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs with hw
  · rw [chainPair_smul_right, chainPair_wordChain_affine hF _ ha, hw, wordPhase_eq_exp,
      wordArea_congr_mul (intPhase Θ) (s • intPhase fun a b ↦ q * Θ a b) (s * q) (fun x y ↦ by
        simp only [AddMonoidHom.smul_apply, smul_eq_mul, intPhase_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring),
      wordProd_exp_smul, Matrix.trace_smul, smul_eq_mul, map_zero, ← mul_assoc,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · rfl

/-! ### The pointed Hessian kernel -/

variable (F)

/-- **The pointed Hessian kernel of `tr (H_B^N)(0, 0)` at `B = 0`**:
`-∑_{w closed} γ_w(b) γ_w(b') tr M_w` (`hasDerivAt_deriv_pointedTrace`: it is the second
derivative in the directions `δ_b`, `δ_{b'}`). -/
noncomputable def hessN (N : ℕ) (b b' : LatticeLink (ι → ℤ) ι) : ℂ :=
  ∑ w : Fin N → K, if wordSum F.v w = 0 then
    -((wordProd F.M w).trace * (F.wordChain 0 w b : ℂ) * (F.wordChain 0 w b' : ℂ)) else 0

omit [Fintype K] [Fintype n] [DecidableEq n] in
theorem chainPair_single (γ : LatticeLink (ι → ℤ) ι →₀ ℝ) (b : LatticeLink (ι → ℤ) ι) (t : ℝ) :
    chainPair γ (Pi.single b t) = γ b * t := by
  classical
  unfold chainPair Finsupp.sum
  simp only [Pi.single_apply, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_mul]

theorem pointedTrace_single_add_single (N : ℕ) (b b' : LatticeLink (ι → ℤ) ι) (t t' : ℝ) :
    F.pointedTrace (Pi.single b t + Pi.single b' t') N = ∑ w : Fin N → K,
      if wordSum F.v w = 0 then exp (I * ((F.wordChain 0 w b * t + F.wordChain 0 w b' * t' : ℝ)
        : ℂ)) * (wordProd F.M w).trace else 0 := by
  rw [pointedTrace]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [chainPair_add_right, chainPair_single, chainPair_single]

/-- **The pointed Hessian kernel is the second derivative of the pointed trace**:
`∂_{t'} ∂_t tr (H_{t δ_b + t' δ_{b'}}^N)(0, 0) |_{0} = hessN F N b b'`. -/
theorem hasDerivAt_deriv_pointedTrace (N : ℕ) (b b' : LatticeLink (ι → ℤ) ι) :
    HasDerivAt (fun t' : ℝ ↦ deriv (fun t : ℝ ↦
      F.pointedTrace (Pi.single b t + Pi.single b' t') N) 0) (F.hessN N b b') 0 := by
  set c : (Fin N → K) → LatticeLink (ι → ℤ) ι → ℝ := fun w l ↦ F.wordChain 0 w l
  have hexp (x y t : ℝ) : HasDerivAt (fun t : ℝ ↦ exp (I * ((x * t + y : ℝ) : ℂ)))
      (exp (I * ((x * t + y : ℝ) : ℂ)) * (I * x)) t := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x * t + y) x t := by
      simpa using ((hasDerivAt_id t).const_mul x).add_const y
    exact (h1.ofReal_comp.const_mul I).cexp
  have hin (t' : ℝ) : deriv (fun t : ℝ ↦ F.pointedTrace (Pi.single b t + Pi.single b' t') N) 0 =
      ∑ w : Fin N → K, if wordSum F.v w = 0 then
        exp (I * ((c w b' * t' : ℝ) : ℂ)) * (I * c w b) * (wordProd F.M w).trace else 0 := by
    simp_rw [pointedTrace_single_add_single]
    refine HasDerivAt.deriv (HasDerivAt.fun_sum fun w _ ↦ ?_)
    split_ifs
    · have := (hexp (c w b) (c w b' * t') 0).mul_const (wordProd F.M w).trace
      simpa [c, mul_zero, zero_add] using this
    · exact hasDerivAt_const _ _
  simp_rw [hin]
  rw [hessN]
  refine HasDerivAt.fun_sum fun w _ ↦ ?_
  split_ifs
  · have := ((hexp (c w b') 0 0).mul_const (I * c w b)).mul_const (wordProd F.M w).trace
    simp only [mul_zero, add_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul] at this
    convert this using 1
    simp only [c]
    linear_combination (-(wordProd F.M w).trace * (F.wordChain 0 w b : ℂ) *
      (F.wordChain 0 w b' : ℂ)) * Complex.I_sq
  · exact hasDerivAt_const _ _

omit [DecidableEq ι] in
/-- **The Hessian kernel contracted with a field**:
`∑_{b,b'} a(b) a(b') hessN(b, b') = -∑_{w closed} ⟨γ_w, a⟩² tr M_w`. -/
theorem tsum_mul_hessN (N : ℕ) (a : LatticeLink (ι → ℤ) ι → ℝ) :
    ∑' p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι,
      ((a p.1 * a p.2 : ℝ) : ℂ) * F.hessN N p.1 p.2 =
      ∑ w : Fin N → K, if wordSum F.v w = 0 then
        -((chainPair (F.wordChain 0 w) a : ℂ) ^ 2 * (wordProd F.M w).trace) else 0 := by
  classical
  set S : Finset (LatticeLink (ι → ℤ) ι) := Finset.univ.biUnion fun w : Fin N → K ↦
    (F.wordChain 0 w).support
  have hmem (w : Fin N → K) {l : LatticeLink (ι → ℤ) ι} (hl : l ∉ S) : F.wordChain 0 w l = 0 := by
    by_contra h
    exact hl (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩)
  have hzero (p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) (hp : p ∉ S ×ˢ S) :
      ((a p.1 * a p.2 : ℝ) : ℂ) * F.hessN N p.1 p.2 = 0 := by
    rw [Finset.mem_product, not_and_or] at hp
    rw [hessN, Finset.mul_sum]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    split_ifs
    · rcases hp with hp | hp <;> simp [hmem w hp]
    · rw [mul_zero]
  rw [tsum_eq_sum (s := S ×ˢ S) fun p hp ↦ hzero p hp]
  have hpair (w : Fin N → K) :
      ∑ l ∈ S, (F.wordChain 0 w l : ℂ) * (a l : ℂ) = (chainPair (F.wordChain 0 w) a : ℂ) := by
    rw [chainPair, Finsupp.sum, Complex.ofReal_sum]
    push_cast
    refine (Finset.sum_subset (fun l hl ↦ Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, hl⟩)
      fun l _ hl ↦ ?_).symm
    rw [Finsupp.notMem_support_iff.1 hl]
    simp
  simp only [hessN, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs
  · rw [← hpair, Finset.sum_product, sq, Finset.sum_mul_sum, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    push_cast
    ring
  · simp

variable {F}

open scoped Matrix.Norms.L2Operator in
omit [Fintype ι] [DecidableEq ι] in
theorem l1_affineFamily_le (a : LatticeLink (ι → ℤ) ι → ℝ) (s : ℝ) :
    l1 (affineFamily F a s) ≤ ∑ m, ‖F.M m‖ := by
  refine (l1_finset_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  refine (l1_single_le _ _).trans ?_
  refine (norm_smul_le _ _).trans (le_of_eq ?_)
  rw [show I * ((s : ℂ) * (chainPair (F.γ m) a : ℂ)) = ((s * chainPair (F.γ m) a : ℝ) : ℂ) * I by
    push_cast; ring, norm_exp_ofReal_mul_I, one_mul]

open scoped Matrix.Norms.L2Operator in
/-- **The coefficients of the twisted powers of the jet of the affine family are read off the
closed words**: for a kernel jet `J` of the affine family (cubic remainder in `ℓ¹`, supports in a
ball), `τ((J^N)₂) = ½ ∑_{b,b'} a(b) a(b') hessN F N b b'`. -/
theorem cellTrace_pow_comp_two {q : ℝ} (hF : F.IsCovariant q) (Θ : ι → ι → ℝ)
    {a : LatticeLink (ι → ℤ) ι → ℝ}
    (ha : ∀ y l, a (linkTranslate y l) = a l + linkGrad (fun x ↦ intPhase Θ y x) l)
    (J : KJet ι n) {r : ℕ} (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r)
    (hsupp : ∀ s, |s| ≤ 1 → ∀ v ∈ (affineFamily F a s).support, rad v ≤ r) {B : ℝ}
    (hB : ∀ s, |s| ≤ 1 → l1 (affineFamily F a s - J.eval s) ≤ B * |s| ^ 3) (N : ℕ) :
    cellTrace ((KJet.pow (intPhase fun a b ↦ q * Θ a b) J N).comp 2) =
      1 / 2 * ∑' p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι,
        ((a p.1 * a p.2 : ℝ) : ℂ) * F.hessN N p.1 p.2 := by
  classical
  obtain ⟨D, L, hD, hL, hrem⟩ := exists_l1_twistPow_sub_eval_le (fun a b ↦ q * Θ a b)
    (affineFamily F a) J hJ hsupp (fun s _ ↦ l1_affineFamily_le a s) hB
  set α : (Fin N → K) → ℝ := fun w ↦ chainPair (F.wordChain 0 w) a with hα
  set β : (Fin N → K) → ℂ := fun w ↦ if wordSum F.v w = 0 then (wordProd F.M w).trace else 0
    with hβ
  set E : Fin 3 → ℂ := ![∑ w, β w, ∑ w, β w * (I * α w), ∑ w, β w * ((I * α w) ^ 2 / 2)]
    with hE
  set d : Fin 3 → ℂ := fun j ↦ cellTrace ((KJet.pow (intPhase fun a b ↦ q * Θ a b) J N).comp j)
    - E j with hd
  have hP (s : ℝ) : F.pointedTrace (s • a) N = ∑ w, β w * exp (I * (s * α w)) := by
    rw [pointedTrace]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [hβ, hα, chainPair_smul_right]
    split_ifs
    · push_cast
      ring
    · simp
  have hbound : ∀ s : ℝ, |s| ≤ 1 → ‖∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * d j‖ ≤
      (Fintype.card n * (D * L ^ N) + ∑ w, ‖β w‖ * (4 * |α w| ^ 3)) * |s| ^ 3 := by
    intro s hs
    have e1 : ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * d j =
        -(cellTrace (twistPow (s • intPhase fun a b ↦ q * Θ a b) (affineFamily F a s) N -
          (KJet.pow (intPhase fun a b ↦ q * Θ a b) J N).eval s)) +
        (F.pointedTrace (s • a) N - ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * E j) := by
      rw [pointedTrace_smul_affine hF Θ ha, cellTrace_sub, cellTrace_eval]
      simp only [hd, mul_sub, Finset.sum_sub_distrib]
      ring
    have e2 : F.pointedTrace (s • a) N - ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * E j =
        ∑ w, β w * (exp (I * (s * α w)) - 1 - I * (s * α w) - (I * (s * α w)) ^ 2 / 2) := by
      have hsE : ∑ j : Fin 3, (s : ℂ) ^ (j : ℕ) * E j =
          ∑ w, β w * (1 + I * (s * α w) + (I * (s * α w)) ^ 2 / 2) := by
        simp only [hE, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.val_zero, Fin.val_one,
          Fin.val_two, pow_zero, one_mul, pow_one, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        ring
      rw [hP, hsE, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      ring
    rw [e1, e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, add_mul]
    refine add_le_add ?_ ?_
    · refine (norm_cellTrace_le _).trans ?_
      have := hrem N s hs
      have hn : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left this hn]
    · refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      rw [norm_mul]
      have h := norm_exp_I_mul_sub_taylor_le (s * α w)
      push_cast at h
      calc ‖β w‖ * ‖exp (I * (s * α w)) - 1 - I * (s * α w) - (I * (s * α w)) ^ 2 / 2‖
          ≤ ‖β w‖ * (4 * |s * α w| ^ 3) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ = ‖β w‖ * (4 * |α w| ^ 3) * |s| ^ 3 := by rw [abs_mul, mul_pow]; ring
  have hd0 := eq_zero_of_norm_jet_le one_pos hbound
  have h2 := congrFun hd0 2
  simp only [hd, Pi.zero_apply, sub_eq_zero] at h2
  rw [h2, tsum_mul_hessN]
  simp only [hE, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [hβ, hα]
  split_ifs
  · rw [mul_pow, Complex.I_sq]
    ring
  · simp

end LinkFamily

/-! ### Bounds -/

omit [DecidableEq ι] in
theorem oneNorm_add_le (x y : ι → ℤ) : oneNorm (x + y) ≤ oneNorm x + oneNorm y := by
  rw [oneNorm, oneNorm, oneNorm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Pi.add_apply, Int.cast_add]
  exact abs_add_le _ _

omit [DecidableEq ι] in
theorem oneNorm_sub_le' (x y : ι → ℤ) : oneNorm (x - y) ≤ oneNorm x + oneNorm y := by
  rw [oneNorm, oneNorm, oneNorm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Pi.sub_apply, Int.cast_sub]
  exact abs_sub _ _

/-- The `ℓ¹` norm `∑_l |γ(l)|` of a chain. -/
noncomputable def chainL1 (γ : LatticeLink (ι → ℤ) ι →₀ ℝ) : ℝ :=
  γ.sum fun _ t ↦ |t|

omit [Fintype ι] [DecidableEq ι] in
theorem chainL1_nonneg (γ : LatticeLink (ι → ℤ) ι →₀ ℝ) : 0 ≤ chainL1 γ :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

omit [Fintype ι] [DecidableEq ι] in
theorem chainL1_eq_sum_of_subset {γ : LatticeLink (ι → ℤ) ι →₀ ℝ}
    {S : Finset (LatticeLink (ι → ℤ) ι)} (h : γ.support ⊆ S) : chainL1 γ = ∑ l ∈ S, |γ l| := by
  refine Finset.sum_subset h fun l _ hl ↦ ?_
  simp [Finsupp.notMem_support_iff.1 hl]

omit [Fintype ι] [DecidableEq ι] in
theorem chainL1_add_le (γ γ' : LatticeLink (ι → ℤ) ι →₀ ℝ) :
    chainL1 (γ + γ') ≤ chainL1 γ + chainL1 γ' := by
  classical
  rw [chainL1_eq_sum_of_subset (Finsupp.support_add (g₁ := γ) (g₂ := γ')),
    chainL1_eq_sum_of_subset (Finset.subset_union_left (s₂ := γ'.support)),
    chainL1_eq_sum_of_subset (Finset.subset_union_right (s₁ := γ.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun l _ ↦ by rw [Finsupp.add_apply]; exact abs_add_le _ _

omit [Fintype ι] [DecidableEq ι] in
theorem chainL1_mapDomain_linkTranslate (γ : LatticeLink (ι → ℤ) ι →₀ ℝ) (y : ι → ℤ) :
    chainL1 (γ.mapDomain (linkTranslate y)) = chainL1 γ := by
  unfold chainL1
  exact Finsupp.sum_mapDomain_index_inj ((linkTranslate y).injective)

omit [Fintype ι] [DecidableEq ι] in
theorem abs_apply_le_chainL1 (γ : LatticeLink (ι → ℤ) ι →₀ ℝ) (l : LatticeLink (ι → ℤ) ι) :
    |γ l| ≤ chainL1 γ := by
  by_cases hl : l ∈ γ.support
  · exact Finset.single_le_sum (f := fun l ↦ |γ l|) (fun _ _ ↦ abs_nonneg _) hl
  · rw [Finsupp.notMem_support_iff.1 hl, abs_zero]
    exact chainL1_nonneg γ

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] {F : LinkFamily K ι n}

omit [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem chainL1_wordChain_le {Γ : ℝ} (hΓ : ∀ m, chainL1 (F.γ m) ≤ Γ) (y : ι → ℤ) {N : ℕ}
    (w : Fin N → K) : chainL1 (F.wordChain y w) ≤ N * Γ := by
  induction N generalizing y with
  | zero => simp [LinkFamily.wordChain, chainL1]
  | succ N ih =>
    rw [LinkFamily.wordChain]
    refine (chainL1_add_le _ _).trans ?_
    rw [chainL1_mapDomain_linkTranslate]
    have := ih (y - F.v (w 0)) (Fin.tail w)
    push_cast
    linarith [hΓ (w 0)]

omit [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem oneNorm_site_le_of_mem_wordChain {R : ℝ} (hR : 0 ≤ R) (hv : ∀ m, oneNorm (F.v m) ≤ R)
    (hγ : ∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R) (y : ι → ℤ) {N : ℕ}
    (w : Fin N → K) : ∀ l ∈ (F.wordChain y w).support, oneNorm l.site ≤ oneNorm y + N * R + R := by
  classical
  induction N generalizing y with
  | zero => simp [LinkFamily.wordChain]
  | succ N ih =>
    intro l hl
    rw [LinkFamily.wordChain] at hl
    rcases Finset.mem_union.1 (Finsupp.support_add hl) with h | h
    · obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
      have := oneNorm_add_le l₀.site y
      have := hγ (w 0) l₀ hl₀
      simp only [linkTranslate_eq_mk]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    · have := ih (y - F.v (w 0)) (Fin.tail w) l h
      have := oneNorm_sub_le' y (F.v (w 0))
      have := hv (w 0)
      push_cast
      linarith

open scoped Matrix.Norms.L2Operator in
omit [Fintype ι] [DecidableEq ι] [Fintype K] in
theorem norm_wordProd_le (A : K → Matrix n n ℂ) {N : ℕ} (w : Fin N → K) :
    ‖wordProd A w‖ ≤ ∏ i, ‖A (w i)‖ := by
  induction N with
  | zero => simpa [wordProd] using norm_one_le (n := n)
  | succ N ih =>
    rw [wordProd, Fin.prod_univ_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _))

omit [Fintype ι] [DecidableEq ι] in
theorem sum_prod_word (f : K → ℝ) (N : ℕ) :
    ∑ w : Fin N → K, ∏ i, f (w i) = (∑ m, f m) ^ N := by
  rw [← Fintype.prod_sum (fun _ : Fin N ↦ f), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

open scoped Matrix.Norms.L2Operator in
omit [Fintype ι] [DecidableEq ι] in
theorem sum_norm_trace_wordProd_le (N : ℕ) :
    ∑ w : Fin N → K, ‖(wordProd F.M w).trace‖ ≤ Fintype.card n * (∑ m, ‖F.M m‖) ^ N := by
  rw [← sum_prod_word, Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ ↦ (norm_trace_le _).trans
    (mul_le_mul_of_nonneg_left (norm_wordProd_le _ _) (Nat.cast_nonneg _))

omit [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem sum_abs_le_chainL1 (γ : LatticeLink (ι → ℤ) ι →₀ ℝ) (u : Finset (LatticeLink (ι → ℤ) ι))
    (g : LatticeLink (ι → ℤ) ι → ℝ) {W : ℝ} (hg : ∀ l ∈ γ.support, |g l| ≤ W) :
    ∑ l ∈ u, |g l| * |γ l| ≤ W * chainL1 γ := by
  classical
  have hW : ∀ l ∈ u.filter (· ∈ γ.support), |g l| * |γ l| ≤ W * |γ l| := fun l hl ↦
    mul_le_mul_of_nonneg_right (hg l (Finset.mem_filter.1 hl).2) (abs_nonneg _)
  calc ∑ l ∈ u, |g l| * |γ l| = ∑ l ∈ u.filter (· ∈ γ.support), |g l| * |γ l| := by
        refine (Finset.sum_filter_of_ne fun l _ h ↦ ?_).symm
        by_contra hl
        exact h (by rw [Finsupp.notMem_support_iff.1 hl, abs_zero, mul_zero])
    _ ≤ ∑ l ∈ u.filter (· ∈ γ.support), W * |γ l| := Finset.sum_le_sum hW
    _ ≤ ∑ l ∈ γ.support, W * |γ l| := by
        have hW0 : ∀ l ∈ γ.support, 0 ≤ W * |γ l| := fun l hl ↦
          mul_nonneg ((abs_nonneg _).trans (hg l hl)) (abs_nonneg _)
        exact Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ (Finset.mem_filter.1 hl).2)
          fun l hl _ ↦ hW0 l hl
    _ = W * chainL1 γ := by rw [← Finset.mul_sum]; rfl

omit [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem one_add_le_mul (N : ℕ) (R : ℝ) :
    1 + N * R + R ≤ (1 + R) * (1 + N) := by
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

omit [DecidableEq ι] in
/-- **Weighted bound of the pointed Hessian kernel**: for a weight `|ω(l)| ≤ A (1 + |x_l|₁)^k`,
`∑_{(b,b') ∈ u} |ω(b)| |ω(b')| ‖hessN F N b b'‖ ≤ n Λ^N (A (1 + NR + R)^k N Γ)²`,
`Λ = ∑_m ‖M_m‖`. -/
theorem sum_abs_mul_norm_hessN_le {R Γ A : ℝ} (hR : 0 ≤ R) (hv : ∀ m, oneNorm (F.v m) ≤ R)
    (hγ : ∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R) (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ m, chainL1 (F.γ m) ≤ Γ) (hA : 0 ≤ A) {k : ℕ} (ω : LatticeLink (ι → ℤ) ι → ℝ)
    (hω : ∀ l, |ω l| ≤ A * (1 + oneNorm l.site) ^ k) (N : ℕ)
    (u : Finset (LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι)) :
    ∑ p ∈ u, |ω p.1| * |ω p.2| * ‖F.hessN N p.1 p.2‖ ≤
      Fintype.card n * (∑ m, ‖F.M m‖) ^ N * (A * (1 + N * R + R) ^ k * (N * Γ)) ^ 2 := by
  classical
  set W : ℝ := A * (1 + N * R + R) ^ k * (N * Γ) with hW
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  set g : (Fin N → K) → LatticeLink (ι → ℤ) ι → ℝ := fun w l ↦ |ω l| * |F.wordChain 0 w l|
  have hg (w : Fin N → K) : ∑ l ∈ (F.wordChain 0 w).support, g w l ≤ W := by
    have h := sum_abs_le_chainL1 (F.wordChain 0 w) (F.wordChain 0 w).support ω
      (W := A * (1 + N * R + R) ^ k) fun l hl ↦ (hω l).trans (by
        have := oneNorm_site_le_of_mem_wordChain hR hv hγ 0 w l hl
        rw [show oneNorm (0 : ι → ℤ) = 0 by simp [oneNorm]] at this
        have h1 : 1 + oneNorm l.site ≤ 1 + N * R + R := by linarith
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [oneNorm_nonneg l.site])
          h1 k) hA)
    refine h.trans ?_
    rw [hW]
    exact mul_le_mul_of_nonneg_left (chainL1_wordChain_le hΓ 0 w) (by positivity)
  have hterm (p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) :
      |ω p.1| * |ω p.2| * ‖F.hessN N p.1 p.2‖ ≤
        ∑ w : Fin N → K, ‖(wordProd F.M w).trace‖ * (g w p.1 * g w p.2) := by
    rw [LinkFamily.hessN]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    split_ifs
    · rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [g]
      apply le_of_eq
      ring
    · simp only [norm_zero, mul_zero, g]
      positivity
  have hsq (w : Fin N → K) : ∑ p ∈ u, g w p.1 * g w p.2 ≤ W ^ 2 := by
    have h0 (l : LatticeLink (ι → ℤ) ι) : 0 ≤ g w l := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    set S := (F.wordChain 0 w).support
    calc ∑ p ∈ u, g w p.1 * g w p.2 = ∑ p ∈ u.filter (· ∈ S ×ˢ S), g w p.1 * g w p.2 := by
          refine (Finset.sum_filter_of_ne fun p _ h ↦ ?_).symm
          rw [Finset.mem_product]
          by_contra hp
          rw [not_and_or] at hp
          refine h ?_
          rcases hp with hp | hp
          · simp [g, Finsupp.notMem_support_iff.1 hp]
          · simp [g, Finsupp.notMem_support_iff.1 hp]
      _ ≤ ∑ p ∈ S ×ˢ S, g w p.1 * g w p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ (Finset.mem_filter.1 hp).2)
            fun p _ _ ↦ mul_nonneg (h0 _) (h0 _)
      _ = (∑ l ∈ S, g w l) ^ 2 := by rw [Finset.sum_product, sq, Finset.sum_mul_sum]
      _ ≤ W ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun l _ ↦ h0 l) (hg w) 2
  calc ∑ p ∈ u, |ω p.1| * |ω p.2| * ‖F.hessN N p.1 p.2‖
      ≤ ∑ p ∈ u, ∑ w : Fin N → K, ‖(wordProd F.M w).trace‖ * (g w p.1 * g w p.2) :=
        Finset.sum_le_sum fun p _ ↦ hterm p
    _ = ∑ w : Fin N → K, ‖(wordProd F.M w).trace‖ * ∑ p ∈ u, g w p.1 * g w p.2 := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ∑ w : Fin N → K, ‖(wordProd F.M w).trace‖ * W ^ 2 :=
        Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hsq w) (norm_nonneg _)
    _ = (∑ w : Fin N → K, ‖(wordProd F.M w).trace‖) * W ^ 2 := by rw [Finset.sum_mul]
    _ ≤ Fintype.card n * (∑ m, ‖F.M m‖) ^ N * W ^ 2 :=
        mul_le_mul_of_nonneg_right (sum_norm_trace_wordProd_le N) (sq_nonneg _)

/-! ### The heat Hessian kernel -/

open Nat in
theorem summable_heat_poly (σ Λ : ℝ) (hΛ : 0 ≤ Λ) (q : ℕ) :
    Summable fun N : ℕ ↦ |(-σ) ^ N / N !| * ((1 + N) ^ q * Λ ^ N) := by
  set C : ℝ := q ! / Real.log 2 ^ q * 2
  have hC : 0 ≤ C := by have := Real.log_pos one_lt_two; positivity
  refine Summable.of_nonneg_of_le (fun N ↦ by positivity) (fun N ↦ ?_)
    ((Real.summable_pow_div_factorial (|σ| * (2 * Λ))).mul_left C)
  have h := one_add_pow_le q one_lt_two N
  rw [abs_div, abs_pow, abs_neg, Nat.abs_cast]
  calc |σ| ^ N / N ! * ((1 + N) ^ q * Λ ^ N)
      ≤ |σ| ^ N / N ! * (q ! / Real.log 2 ^ q * 2 ^ (N + 1) * Λ ^ N) := by gcongr
    _ = C * ((|σ| * (2 * Λ)) ^ N / N !) := by
        simp only [C, mul_pow, pow_succ]
        ring

variable (F) in
open Nat in
/-- **The pointed Hessian kernel of the heat trace**
`∑_N (-σ)^N/N! hessN F N b b'`: the Hessian at `B = 0` of `τ₀(e^{-σ H_B})`, term by term. -/
noncomputable def hessHeat (σ : ℝ) (b b' : LatticeLink (ι → ℤ) ι) : ℂ :=
  ∑' N, (((-σ) ^ N / N ! : ℝ) : ℂ) * F.hessN N b b'

omit [DecidableEq ι] in
open Nat in
/-- **Summability of the weighted heat Hessian kernel** over the orders and the pairs of links. -/
theorem summable_heat_hessN {R Γ A : ℝ} (hR : 0 ≤ R) (hv : ∀ m, oneNorm (F.v m) ≤ R)
    (hγ : ∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R) (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ m, chainL1 (F.γ m) ≤ Γ) (hA : 0 ≤ A) {k : ℕ} (ω : LatticeLink (ι → ℤ) ι → ℝ)
    (hω : ∀ l, |ω l| ≤ A * (1 + oneNorm l.site) ^ k) (σ : ℝ) :
    Summable fun x : ℕ × (LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) ↦
      |(-σ) ^ x.1 / x.1 !| * (|ω x.2.1| * |ω x.2.2| * ‖F.hessN x.1 x.2.1 x.2.2‖) := by
  set Λ : ℝ := ∑ m, ‖F.M m‖
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun m _ ↦ norm_nonneg _
  set C₀ : ℝ := Fintype.card n * (A ^ 2 * Γ ^ 2 * (1 + R) ^ (2 * k))
  have hC₀ : 0 ≤ C₀ := by positivity
  have hbd (N : ℕ) : Fintype.card n * Λ ^ N * (A * (1 + N * R + R) ^ k * (N * Γ)) ^ 2 ≤
      C₀ * ((1 + N) ^ (2 * k + 2) * Λ ^ N) := by
    have h1 : (1 + N * R + R) ^ k ≤ ((1 + R) * (1 + N)) ^ k :=
      pow_le_pow_left₀ (by positivity) (one_add_le_mul N R) k
    have h2 : (N : ℝ) * Γ ≤ (1 + N) * Γ := mul_le_mul_of_nonneg_right (by linarith) hΓ0
    have h3 : A * (1 + N * R + R) ^ k * (N * Γ) ≤ A * ((1 + R) * (1 + N)) ^ k * ((1 + N) * Γ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 hA) h2 (by positivity) (by positivity)
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    have e : (A * ((1 + R) * (1 + N)) ^ k * ((1 + N) * Γ)) ^ 2 =
        A ^ 2 * Γ ^ 2 * (1 + R) ^ (2 * k) * (1 + N) ^ (2 * k + 2) := by
      rw [mul_pow (1 + R), pow_add, pow_mul', pow_mul']
      ring
    rw [e] at h4
    have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ Fintype.card n * Λ ^ N)
    linarith [this, show Fintype.card n * Λ ^ N *
      (A ^ 2 * Γ ^ 2 * (1 + R) ^ (2 * k) * (1 + N) ^ (2 * k + 2)) =
      C₀ * ((1 + N) ^ (2 * k + 2) * Λ ^ N) by ring]
  have hfib (N : ℕ) (u : Finset (LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι)) :
      ∑ p ∈ u, |(-σ) ^ N / N !| * (|ω p.1| * |ω p.2| * ‖F.hessN N p.1 p.2‖) ≤
        |(-σ) ^ N / N !| * (C₀ * ((1 + N) ^ (2 * k + 2) * Λ ^ N)) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((sum_abs_mul_norm_hessN_le hR hv hγ hΓ0 hΓ hA ω hω N u).trans
      (hbd N)) (abs_nonneg _)
  refine (summable_prod_of_nonneg fun x ↦ by positivity).2 ⟨fun N ↦ ?_, ?_⟩
  · exact summable_of_sum_le (fun p ↦ by positivity) (hfib N)
  · refine Summable.of_nonneg_of_le (fun N ↦ tsum_nonneg fun p ↦ by positivity)
      (fun N ↦ Real.tsum_le_of_sum_le (fun p ↦ by positivity) (hfib N)) ?_
    have := (summable_heat_poly σ Λ hΛ (2 * k + 2)).mul_left C₀
    refine this.congr fun N ↦ ?_
    ring

open Nat in
/-- **The heat coefficient of order two of the affine family is the second moment of the heat
Hessian kernel along the field**: `a₂(σ) = ½ ∑_{b,b'} a(b) a(b') hessHeat F σ b b'`. -/
theorem heatCoeff_two_eq {q : ℝ} (hF : F.IsCovariant q) (Θ : ι → ι → ℝ)
    {a : LatticeLink (ι → ℤ) ι → ℝ}
    (ha : ∀ y l, a (linkTranslate y l) = a l + linkGrad (fun x ↦ intPhase Θ y x) l)
    (J : KJet ι n) {r : ℕ} (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r)
    (hsupp : ∀ s, |s| ≤ 1 → ∀ v ∈ (LinkFamily.affineFamily F a s).support, rad v ≤ r) {B : ℝ}
    (hB : ∀ s, |s| ≤ 1 →
      l1 (LinkFamily.affineFamily F a s - J.eval s) ≤ B * |s| ^ 3)
    {R Γ A : ℝ} (hR : 0 ≤ R) (hv : ∀ m, oneNorm (F.v m) ≤ R)
    (hγ : ∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R) (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ m, chainL1 (F.γ m) ≤ Γ) (hA : 0 ≤ A) (haA : ∀ l, |a l| ≤ A * (1 + oneNorm l.site) ^ 1)
    (σ : ℝ) :
    heatCoeff (fun a b ↦ q * Θ a b) J σ 2 =
      1 / 2 * ∑' p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι,
        ((a p.1 * a p.2 : ℝ) : ℂ) * hessHeat F σ p.1 p.2 := by
  set f : ℕ → LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι → ℂ := fun N p ↦
    (((-σ) ^ N / N ! : ℝ) : ℂ) * (((a p.1 * a p.2 : ℝ) : ℂ) * F.hessN N p.1 p.2)
  have hnorm (x : ℕ × (LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι)) :
      ‖Function.uncurry f x‖ = |(-σ) ^ x.1 / x.1 !| * (|a x.2.1| * |a x.2.2| *
        ‖F.hessN x.1 x.2.1 x.2.2‖) := by
    simp only [Function.uncurry, f, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsum : Summable (Function.uncurry f) := by
    refine Summable.of_norm ?_
    simp_rw [hnorm]
    exact summable_heat_hessN hR hv hγ hΓ0 hΓ hA a haA σ
  have h1 : heatCoeff (fun a b ↦ q * Θ a b) J σ 2 = ∑' N, 1 / 2 * ∑' p, f N p := by
    unfold heatCoeff
    refine tsum_congr fun N ↦ ?_
    rw [LinkFamily.cellTrace_pow_comp_two hF Θ ha J hJ hsupp hB N, ← tsum_mul_left,
      ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    simp only [f]
    ring
  rw [h1, tsum_mul_left, ← hsum.tsum_comm]
  congr 1
  refine tsum_congr fun p ↦ ?_
  rw [hessHeat, ← tsum_mul_left]
  refine tsum_congr fun N ↦ ?_
  simp only [f]
  ring

/-! ### Zeroth moments and moment summability -/

omit [Fintype ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem linkGrad_coord (ν : ι) (l : LatticeLink (ι → ℤ) ι) :
    linkGrad (fun x : ι → ℤ ↦ (x ν : ℝ)) l = if l.dir = ν then 1 else 0 := by
  simp only [linkGrad_apply, Pi.add_apply, Int.cast_add, add_sub_cancel_left, Pi.single_apply]
  split_ifs with h h' h'
  · simp
  · exact absurd h.symm h'
  · exact absurd h'.symm h
  · simp

omit [DecidableEq ι] in
theorem hessN_comm (N : ℕ) (b b' : LatticeLink (ι → ℤ) ι) : F.hessN N b b' = F.hessN N b' b := by
  unfold LinkFamily.hessN
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs <;> ring

/-- **The zeroth moments of the Hessian kernel of a covariant family vanish**:
`∑_{b' ∥ ν} hessN F N b b' = 0` (the Hessian annihilates the gradient of `x ↦ x_ν`). -/
theorem tsum_ite_hessN {q : ℝ} (hF : F.IsCovariant q) (N : ℕ) (b : LatticeLink (ι → ℤ) ι)
    (ν : ι) : ∑' b', (if b'.dir = ν then F.hessN N b b' else 0) = 0 := by
  classical
  set S : Finset (LatticeLink (ι → ℤ) ι) := Finset.univ.biUnion fun w : Fin N → K ↦
    (F.wordChain 0 w).support
  have hmem (w : Fin N → K) {l : LatticeLink (ι → ℤ) ι} (hl : l ∉ S) : F.wordChain 0 w l = 0 := by
    by_contra h
    exact hl (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩)
  rw [tsum_eq_sum (s := S) fun b' hb' ↦ by
    split_ifs
    · unfold LinkFamily.hessN
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      simp [hmem w hb']
    · rfl]
  have hw (w : Fin N → K) (hw : wordSum F.v w = 0) :
      ∑ b' ∈ S, (if b'.dir = ν then (F.wordChain 0 w b' : ℂ) else 0) = 0 := by
    have h := LinkFamily.chainPair_wordChain_linkGrad hF (fun x ↦ (x ν : ℝ)) 0 w
    rw [hw, sub_zero, sub_self, mul_zero] at h
    have hsub : (F.wordChain 0 w).support ⊆ S :=
      fun l hl ↦ Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, hl⟩
    have h' : chainPair (F.wordChain 0 w) (linkGrad fun x ↦ (x ν : ℝ)) =
        ∑ b' ∈ S, F.wordChain 0 w b' * (if b'.dir = ν then 1 else 0) := by
      rw [chainPair, Finsupp.sum]
      rw [Finset.sum_subset (f := fun l ↦ F.wordChain 0 w l * linkGrad (fun x ↦ (x ν : ℝ)) l)
        hsub (fun l _ hl ↦ by simp [Finsupp.notMem_support_iff.1 hl])]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [linkGrad_coord]
    have h2 : ∑ b' ∈ S, F.wordChain 0 w b' * (if b'.dir = ν then 1 else 0) = 0 := h' ▸ h
    have h3 : ∑ b' ∈ S, (if b'.dir = ν then (F.wordChain 0 w b' : ℂ) else 0) =
        ((∑ b' ∈ S, F.wordChain 0 w b' * (if b'.dir = ν then 1 else 0) : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs <;> simp
    rw [h3, h2, Complex.ofReal_zero]
  have key (b' : LatticeLink (ι → ℤ) ι) : (if b'.dir = ν then F.hessN N b b' else 0) =
      ∑ w : Fin N → K, if wordSum F.v w = 0 then
        -((wordProd F.M w).trace * (F.wordChain 0 w b : ℂ)) *
          (if b'.dir = ν then (F.wordChain 0 w b' : ℂ) else 0) else 0 := by
    by_cases h : b'.dir = ν
    · simp only [h, ite_true, LinkFamily.hessN]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs <;> ring
    · simp only [h, ite_false, mul_zero]
      simp
  rw [Finset.sum_congr rfl fun b' _ ↦ key b', Finset.sum_comm]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  by_cases hc : wordSum F.v w = 0
  · simp only [hc, ite_true]
    rw [← Finset.mul_sum, hw w hc, mul_zero]
  · simp [hc]

/-- **The Hessian kernel of the heat trace of a covariant family has vanishing zeroth moments**:
`∑_{b' ∥ ν} hessHeat F σ b b' = 0`. -/
theorem tsum_ite_hessHeat {q : ℝ} (hF : F.IsCovariant q) {R Γ : ℝ} (hR : 0 ≤ R)
    (hv : ∀ m, oneNorm (F.v m) ≤ R) (hγ : ∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R)
    (hΓ0 : 0 ≤ Γ) (hΓ : ∀ m, chainL1 (F.γ m) ≤ Γ) (σ : ℝ) (b : LatticeLink (ι → ℤ) ι) (ν : ι) :
    ∑' b', (if b'.dir = ν then hessHeat F σ b b' else 0) = 0 := by
  classical
  have hS := summable_heat_hessN hR hv hγ hΓ0 hΓ zero_le_one (k := 0) (fun _ ↦ 1)
    (fun _ ↦ by simp) σ
  set g : LatticeLink (ι → ℤ) ι → ℕ → ℂ := fun b' N ↦
    (((-σ) ^ N / N.factorial : ℝ) : ℂ) * (if b'.dir = ν then F.hessN N b b' else 0)
  have hg : Summable (Function.uncurry g) := by
    refine Summable.of_norm ?_
    have hinj : Function.Injective fun x : LatticeLink (ι → ℤ) ι × ℕ ↦ (x.2, (b, x.1)) := by
      intro x y h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.2 h.1
    refine (hS.comp_injective hinj).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun x ↦ ?_
    simp only [Function.uncurry, g, Function.comp_apply, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_one, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    split_ifs <;> simp
  have h1 : ∑' b', (if b'.dir = ν then hessHeat F σ b b' else 0) = ∑' b', ∑' N, g b' N := by
    refine tsum_congr fun b' ↦ ?_
    simp only [g, hessHeat]
    split_ifs <;> simp
  rw [h1, ← hg.tsum_comm]
  refine (tsum_congr fun N ↦ ?_).trans tsum_zero
  simp only [g]
  rw [tsum_mul_left, tsum_ite_hessN hF N b ν, mul_zero]

omit [DecidableEq ι] in
/-- **The Hessian kernel of the heat trace is moment summable**:
`∑_{b,b'} |Re hessHeat F σ b b'| (1 + |x_b|₁ + |x_{b'}|₁)² < ∞`. -/
theorem momentSummable_re_hessHeat {R Γ : ℝ} (hR : 0 ≤ R) (hv : ∀ m, oneNorm (F.v m) ≤ R)
    (hγ : ∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R) (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ m, chainL1 (F.γ m) ≤ Γ) (σ : ℝ) :
    MomentSummable fun b b' ↦ (hessHeat F σ b b').re := by
  set ω : LatticeLink (ι → ℤ) ι → ℝ := fun l ↦ (1 + oneNorm l.site) ^ 2
  have hω (l : LatticeLink (ι → ℤ) ι) : |ω l| ≤ 1 * (1 + oneNorm l.site) ^ 2 := by
    rw [one_mul, abs_of_nonneg (by positivity)]
  have hS := summable_heat_hessN hR hv hγ hΓ0 hΓ zero_le_one ω hω σ
  have hS1 := summable_heat_hessN hR hv hγ hΓ0 hΓ zero_le_one (k := 0) (fun _ ↦ 1)
    (fun _ ↦ by simp) σ
  have hsw := (summable_prod_of_nonneg (f := fun x : (LatticeLink (ι → ℤ) ι ×
    LatticeLink (ι → ℤ) ι) × ℕ ↦ |(-σ) ^ x.2 / x.2.factorial| *
      (|ω x.1.1| * |ω x.1.2| * ‖F.hessN x.2 x.1.1 x.1.2‖)) fun x ↦ by positivity).1
    (hS.prod_symm)
  refine hsw.2.of_nonneg_of_le (fun p ↦ by positivity) fun p ↦ ?_
  have hN : Summable fun N ↦ ‖(((-σ) ^ N / N.factorial : ℝ) : ℂ) * F.hessN N p.1 p.2‖ := by
    refine ((hS1.prod_symm).prod_factor p).congr fun N ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simp only [Prod.swap_prod_mk, abs_one, one_mul]
  have hre : |(hessHeat F σ p.1 p.2).re| ≤
      ∑' N, |(-σ) ^ N / N.factorial| * ‖F.hessN N p.1 p.2‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_tsum_le_tsum_norm hN).trans (le_of_eq (tsum_congr fun N ↦ ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hw : (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2 ≤ |ω p.1| * |ω p.2| := by
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ω p.1),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ω p.2)]
    simp only [ω]
    rw [← mul_pow]
    have h1 := oneNorm_nonneg p.1.site
    have h2 := oneNorm_nonneg p.2.site
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  calc |(hessHeat F σ p.1 p.2).re| * (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2
      ≤ (∑' N, |(-σ) ^ N / N.factorial| * ‖F.hessN N p.1 p.2‖) * (|ω p.1| * |ω p.2|) :=
        mul_le_mul hre hw (by positivity) (tsum_nonneg fun N ↦ by positivity)
    _ = ∑' N, |(-σ) ^ N / N.factorial| * (|ω p.1| * |ω p.2| * ‖F.hessN N p.1 p.2‖) := by
        rw [← tsum_mul_right]
        exact tsum_congr fun N ↦ by ring

/-! ### The second moments of the heat Hessian kernel and the heat coefficient -/

omit [DecidableEq ι] in
theorem affineField_linkTranslate [DecidableEq ι] (f : ι → ι → ℝ) (y : ι → ℤ)
    (l : LatticeLink (ι → ℤ) ι) :
    affineField f (linkTranslate y l) =
      affineField f l + linkGrad (fun x ↦ intPhase (fun a b ↦ f a b / 2) y x) l := by
  have e : linkGrad (fun x ↦ intPhase (fun a b ↦ f a b / 2) y x) l =
      ∑ a, f a l.dir / 2 * (y a : ℝ) := by
    rw [linkGrad_apply]
    simp only [map_add, add_sub_cancel_left, intPhase_apply, Pi.single_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single l.dir (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp only [↓reduceIte, Int.cast_one, mul_one]
  rw [e, affineField, affineField, linkTranslate_eq_mk]
  simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by ring

omit [DecidableEq ι] in
theorem abs_affineField_le (f : ι → ι → ℝ) (l : LatticeLink (ι → ℤ) ι) :
    |affineField f l| ≤ (∑ a, ∑ b, |f a b|) * (1 + oneNorm l.site) ^ 1 := by
  set Φ : ℝ := ∑ a, ∑ b, |f a b|
  have hΦ : 0 ≤ Φ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hf (κ : ι) : |f κ l.dir| ≤ Φ :=
    (Finset.single_le_sum (f := fun b ↦ |f κ b|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ l.dir)).trans (Finset.single_le_sum (f := fun a ↦ ∑ b, |f a b|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ κ))
  have h1 : |∑ κ, f κ l.dir * (l.site κ : ℝ)| ≤ Φ * oneNorm l.site := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [oneNorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun κ _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf κ) (abs_nonneg _)
  rw [pow_one, affineField, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h0 := oneNorm_nonneg l.site
  nlinarith

omit [DecidableEq ι] in
open Nat in
theorem summable_tsum_heat_hessN {R Γ A : ℝ} (hR : 0 ≤ R) (hv : ∀ m, oneNorm (F.v m) ≤ R)
    (hγ : ∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R) (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ m, chainL1 (F.γ m) ≤ Γ) (hA : 0 ≤ A) {k : ℕ} (ω : LatticeLink (ι → ℤ) ι → ℝ)
    (hω : ∀ l, |ω l| ≤ A * (1 + oneNorm l.site) ^ k) (σ : ℝ) :
    Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦
      ∑' N, |(-σ) ^ N / N !| * (|ω p.1| * |ω p.2| * ‖F.hessN N p.1 p.2‖) :=
  ((summable_prod_of_nonneg (f := fun x : (LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) × ℕ ↦
    |(-σ) ^ x.2 / x.2 !| * (|ω x.1.1| * |ω x.1.2| * ‖F.hessN x.2 x.1.1 x.1.2‖))
      fun x ↦ by positivity).1 (summable_heat_hessN hR hv hγ hΓ0 hΓ hA ω hω σ).prod_symm).2

open Nat in
/-- **The coefficient of `s²` of the heat trace per cell on the constant curvature `f` is the
coefficient along the constant curvature field of the heat Hessian kernel**:
`Re a₂(σ) = ½ ∑_{b,b'} Re hessHeat F σ (b, b') a_f(b) a_f(b')`, `a_f` the symmetric gauge
(`affineField`), for the jet `J` of the affine family of a covariant family of charge `q`. -/
theorem re_heatCoeff_two_eq_cfCoeffD {q : ℝ} (hF : F.IsCovariant q) (f : ι → ι → ℝ)
    (J : KJet ι n) {r : ℕ}
    (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r)
    (hsupp : ∀ s, |s| ≤ 1 → ∀ v ∈ (LinkFamily.affineFamily F (affineField f) s).support,
      rad v ≤ r) {B : ℝ}
    (hB : ∀ s, |s| ≤ 1 →
      l1 (LinkFamily.affineFamily F (affineField f) s - J.eval s) ≤ B * |s| ^ 3)
    {R Γ : ℝ} (hR : 0 ≤ R) (hv : ∀ m, oneNorm (F.v m) ≤ R)
    (hγ : ∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R) (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ m, chainL1 (F.γ m) ≤ Γ) (σ : ℝ) :
    (heatCoeff (fun a b ↦ q * (f a b / 2)) J σ 2).re =
      cfCoeffD (fun b b' ↦ (hessHeat F σ b b').re) f := by
  have hΦ : 0 ≤ ∑ a, ∑ b, |f a b| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [heatCoeff_two_eq hF (fun a b ↦ f a b / 2) (affineField_linkTranslate f) J hJ hsupp hB hR hv
    hγ hΓ0 hΓ hΦ (abs_affineField_le f) σ]
  have hsum : Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦
      ((affineField f p.1 * affineField f p.2 : ℝ) : ℂ) * hessHeat F σ p.1 p.2 := by
    refine Summable.of_norm ((summable_tsum_heat_hessN hR hv hγ hΓ0 hΓ hΦ (affineField f)
      (abs_affineField_le f) σ).of_nonneg_of_le (fun p ↦ norm_nonneg _) fun p ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hessHeat]
    have hN : Summable fun N ↦ ‖(((-σ) ^ N / N ! : ℝ) : ℂ) * F.hessN N p.1 p.2‖ := by
      have := summable_heat_hessN hR hv hγ hΓ0 hΓ zero_le_one (k := 0) (fun _ ↦ 1)
        (fun _ ↦ by simp) σ
      refine (this.prod_symm.prod_factor p).congr fun N ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simp only [Prod.swap_prod_mk, abs_one, one_mul]
    calc |affineField f p.1| * |affineField f p.2| *
          ‖∑' N, (((-σ) ^ N / N ! : ℝ) : ℂ) * F.hessN N p.1 p.2‖
        ≤ |affineField f p.1| * |affineField f p.2| *
          ∑' N, ‖(((-σ) ^ N / N ! : ℝ) : ℂ) * F.hessN N p.1 p.2‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hN) (by positivity)
      _ = ∑' N, |(-σ) ^ N / N !| * (|affineField f p.1| * |affineField f p.2| *
          ‖F.hessN N p.1 p.2‖) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun N ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          ring
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
    Complex.re_tsum hsum, cfCoeffD]
  congr 1
  refine tsum_congr fun p ↦ ?_
  rw [Complex.re_ofReal_mul]
  ring

/-- **The coupling-increment coefficient of the heat Hessian kernel is the coefficient of `s²`
of the heat trace per cell on constant curvature**: for a covariant family of charge `q`, if the
second moments of `K_σ = Re hessHeat F σ` are isotropic,
`m_{μκ,νλ} = β (δ_{μν} δ_{κλ} - δ_{μλ} δ_{κν})`, then for `μ ≠ ν`
`∑_u Π_{μν}(u) u_μ u_ν = β` for the translation-invariant kernel of `K_σ`, and
`Re a₂(σ) = ¼ β ∑_{κ,λ} f_{κλ}²`. The zeroth moments vanish by gauge covariance
(`tsum_ite_hessHeat`). -/
theorem re_heatCoeff_two_eq_quarter_incrementCoeffD {q : ℝ} (hF : F.IsCovariant q)
    {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (J : KJet ι n) {r : ℕ}
    (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r)
    (hsupp : ∀ s, |s| ≤ 1 → ∀ v ∈ (LinkFamily.affineFamily F (affineField f) s).support,
      rad v ≤ r) {B : ℝ}
    (hB : ∀ s, |s| ≤ 1 →
      l1 (LinkFamily.affineFamily F (affineField f) s - J.eval s) ≤ B * |s| ^ 3)
    {R Γ : ℝ} (hR : 0 ≤ R) (hv : ∀ m, oneNorm (F.v m) ≤ R)
    (hγ : ∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R) (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ m, chainL1 (F.γ m) ≤ Γ) (σ β : ℝ)
    (hm : ∀ μ κ ν l, secondMomentD (fun b b' ↦ (hessHeat F σ b b').re) μ κ ν l =
      β * ((if μ = ν ∧ κ = l then 1 else 0) - (if μ = l ∧ κ = ν then 1 else 0)))
    {μ ν : ι} (hμν : μ ≠ ν) :
    incrementCoeffD (fun b b' ↦ (hessHeat F σ b b').re) μ ν = β ∧
      (heatCoeff (fun a b ↦ q * (f a b / 2)) J σ 2).re =
        1 / 4 * incrementCoeffD (fun b b' ↦ (hessHeat F σ b b').re) μ ν *
          ∑ κ, ∑ l, f κ l ^ 2 := by
  have hK := momentSummable_re_hessHeat hR hv hγ hΓ0 hΓ σ
  have hfib (b : LatticeLink (ι → ℤ) ι) : Summable fun b' ↦ hessHeat F σ b b' := by
    have hS := summable_tsum_heat_hessN hR hv hγ hΓ0 hΓ zero_le_one (k := 0) (fun _ ↦ 1)
      (fun _ ↦ by simp) σ
    have hinj : Function.Injective fun b' : LatticeLink (ι → ℤ) ι ↦ (b, b') :=
      fun x y h ↦ (Prod.ext_iff.1 h).2
    refine Summable.of_norm ((hS.comp_injective hinj).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun b' ↦ ?_)
    simp only [Function.comp_apply, abs_one, one_mul]
    rw [hessHeat]
    have hN : Summable fun N ↦ ‖(((-σ) ^ N / N.factorial : ℝ) : ℂ) * F.hessN N b b'‖ := by
      have := summable_heat_hessN hR hv hγ hΓ0 hΓ zero_le_one (k := 0) (fun _ ↦ 1)
        (fun _ ↦ by simp) σ
      refine (this.prod_symm.prod_factor (b, b')).congr fun N ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simp only [Prod.swap_prod_mk, abs_one, one_mul]
    refine (norm_tsum_le_tsum_norm hN).trans (le_of_eq (tsum_congr fun N ↦ ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h₁ (b : LatticeLink (ι → ℤ) ι) (ν' : ι) :
      ∑' b', (if b'.dir = ν' then (hessHeat F σ b b').re else 0) = 0 := by
    have hs : Summable fun b' ↦ if b'.dir = ν' then hessHeat F σ b b' else 0 :=
      (hfib b).indicator {b' | b'.dir = ν'} |>.congr fun b' ↦ by
        simp [Set.indicator_apply]
    have := congrArg Complex.re (tsum_ite_hessHeat hF hR hv hγ hΓ0 hΓ σ b ν')
    rw [Complex.re_tsum hs, Complex.zero_re] at this
    refine (tsum_congr fun b' ↦ ?_).trans this
    split_ifs <;> simp
  have hcomm (b b' : LatticeLink (ι → ℤ) ι) : hessHeat F σ b b' = hessHeat F σ b' b := by
    rw [hessHeat, hessHeat]
    exact tsum_congr fun N ↦ by rw [hessN_comm]
  have h₂ (b' : LatticeLink (ι → ℤ) ι) (μ' : ι) :
      ∑' b, (if b.dir = μ' then (hessHeat F σ b b').re else 0) = 0 := by
    simp_rw [hcomm _ b']
    exact h₁ b' μ'
  rw [re_heatCoeff_two_eq_cfCoeffD hF f J hJ hsupp hB hR hv hγ hΓ0 hΓ σ]
  exact cfCoeffD_eq_quarter_incrementCoeffD_mul hK hf h₁ h₂ β hm hμν

end LatticeGauge
