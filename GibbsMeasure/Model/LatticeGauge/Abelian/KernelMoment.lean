/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.MomentForm

/-!
# The kernel moments of the coefficient are the quadratic form on the lifted potential

The coefficient `β^r` of [CA] Lemma 10.4 is read from the second moments of the Hessian kernel of
a family `F` about a point `y`, `∑_{x, x′} D²F[h_x, h_{x′}] (x - y)_κ (x′ - y)_λ`, `h_x` the
unit field on the link `x`. This file identifies them, contracted with a constant curvature
`f ⊗ f`, with `D²F` evaluated on the lifted linear potential `a` of `f` (`curvaturePotential`):
the moment form of `MomentForm.lean`.

**The kernel moments of a bilinear form** (`kernelMoment`):
`M_{κμ, κ′ν}(B) = ∑_{x, x′} B(δ_{(x, μ)}, δ_{(x′, ν)}) (x - p₀)_κ (x′ - p₀)_{κ′}`, the
coordinates of `x - p₀` read in `(-n/2, n/2]` (`torusOffset`). By bilinearity it is `B` on the
moment fields (`kernelMoment_eq`, `momentField`), and the linear potential is
`a = ∑_{κ < μ} f_{κμ} m_{κμ}` (`curvaturePotential_eq_sum`), so
`B(a, a) = ∑_{κ < μ, κ′ < ν} f_{κμ} f_{κ′ν} M_{κμ, κ′ν}(B)`
(`apply_curvaturePotential_eq_sum_kernelMoment`).

**The Hessian of a weighted sum of squares of linear forms** is
`(u, v) ↦ 2 ∑_p c_p ℓ_p(u) ℓ_p(v)` (`fderiv_fderiv_sum_mul_mul_self_apply`). For the Abelian
quadratic form `A ↦ ∑_p c(p) (curl H_k Q_k A)(p)²` the contracted kernel moments of its Hessian
are twice its value on the lifted potential (`sum_kernelMoment_fderiv_fderiv_eq`); with the moment
form (`exists_abs_sum_mul_curl_sq_lineLandauMinimizer_curvaturePotential_sub_le`) they are
`2 ∑_p c(p) f(p)²` up to `2 (∑ |c|) ε′ (2F + ε′)`
(`exists_abs_sum_kernelMoment_fderiv_fderiv_sub_le`).
-/

@[expose] public section

noncomputable section

open Finset

/-! ### The Hessian of a weighted sum of squares of linear forms -/

section Hessian

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype P]

/-- **The Hessian of `y ↦ ∑_p c_p ℓ_p(y)²`** is `(u, v) ↦ 2 ∑_p c_p ℓ_p(u) ℓ_p(v)`, at every
point. -/
theorem fderiv_fderiv_sum_mul_mul_self_apply (c : P → ℝ) (ℓ : P → E →L[ℝ] ℝ) (x u v : E) :
    fderiv ℝ (fderiv ℝ fun y ↦ ∑ p, c p * (ℓ p y * ℓ p y)) x u v =
      2 * ∑ p, c p * (ℓ p u * ℓ p v) := by
  have h1 (y : E) : HasFDerivAt (fun y ↦ ∑ p, c p * (ℓ p y * ℓ p y))
      (∑ p, c p • (ℓ p y • ℓ p + ℓ p y • ℓ p)) y :=
    HasFDerivAt.fun_sum fun p _ ↦ ((ℓ p).hasFDerivAt.mul (ℓ p).hasFDerivAt).const_mul (c p)
  have hfd : fderiv ℝ (fun y ↦ ∑ p, c p * (ℓ p y * ℓ p y)) =
      fun y ↦ ∑ p, c p • (ℓ p y • ℓ p + ℓ p y • ℓ p) :=
    funext fun y ↦ (h1 y).fderiv
  have h2 : HasFDerivAt (fun y ↦ ∑ p, c p • (ℓ p y • ℓ p + ℓ p y • ℓ p))
      (∑ p, c p • ((ℓ p).smulRight (ℓ p) + (ℓ p).smulRight (ℓ p))) x :=
    HasFDerivAt.fun_sum fun p _ ↦ (((ℓ p).hasFDerivAt.smul_const (ℓ p)).add
      ((ℓ p).hasFDerivAt.smul_const (ℓ p))).const_smul (c p)
  rw [hfd, h2.fderiv]
  simp only [_root_.sum_apply, _root_.smul_apply,
    _root_.add_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- A continuous bilinear form on two finite sums is the double sum. -/
theorem ContinuousLinearMap.apply_sum_sum (B : E →L[ℝ] E →L[ℝ] ℝ) {α β : Type*} (s : Finset α)
    (t : Finset β) (u : α → E) (v : β → E) :
    B (∑ i ∈ s, u i) (∑ j ∈ t, v j) = ∑ i ∈ s, ∑ j ∈ t, B (u i) (v j) := by
  rw [map_sum B u s, _root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ map_sum (B (u i)) v t

end Hessian

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Kernel moments -/

section Moment

variable {m : ℕ} [NeZero m] (p₀ : ι → ZMod m)

/-- **The moment field** `m_{κμ}`: `(x - p₀)_κ` on the links of direction `μ`, `0` on the
others, the coordinates of `x - p₀` read in `(-m/2, m/2]`. -/
def momentField (κ μ : ι) (l : LatticeLink (ι → ZMod m) ι) : ℝ :=
  if l.dir = μ then (torusOffset p₀ l.site κ : ℝ) else 0

/-- **The kernel moments of a bilinear form on the link fields** about `p₀`:
`M_{κμ, κ′ν}(B) = ∑_{x, x′} B(δ_{(x, μ)}, δ_{(x′, ν)}) (x - p₀)_κ (x′ - p₀)_{κ′}`. -/
def kernelMoment (B : (LatticeLink (ι → ZMod m) ι → ℝ) →L[ℝ]
    (LatticeLink (ι → ZMod m) ι → ℝ) →L[ℝ] ℝ) (κ μ κ' ν : ι) : ℝ :=
  ∑ x, ∑ x', B (Pi.single ⟨x, μ⟩ 1) (Pi.single ⟨x', ν⟩ 1) * (torusOffset p₀ x κ : ℝ) *
    (torusOffset p₀ x' κ' : ℝ)

/-- The moment field is the sum of the unit fields of the links of direction `μ`, weighted by
`(x - p₀)_κ`. -/
theorem momentField_eq_sum (κ μ : ι) :
    momentField p₀ κ μ =
      ∑ x, (torusOffset p₀ x κ : ℝ) • (Pi.single ⟨x, μ⟩ 1 : LatticeLink (ι → ZMod m) ι → ℝ) := by
  funext l
  obtain ⟨y, ν⟩ := l
  simp only [momentField, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, LatticeLink.mk.injEq,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : ν = μ
  · subst h
    simp
  · simp [h]

/-- **The kernel moments are the form on the moment fields.** -/
theorem kernelMoment_eq (B : (LatticeLink (ι → ZMod m) ι → ℝ) →L[ℝ]
    (LatticeLink (ι → ZMod m) ι → ℝ) →L[ℝ] ℝ) (κ μ κ' ν : ι) :
    kernelMoment p₀ B κ μ κ' ν = B (momentField p₀ κ μ) (momentField p₀ κ' ν) := by
  rw [kernelMoment, momentField_eq_sum, momentField_eq_sum, ContinuousLinearMap.apply_sum_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  ring

omit [NeZero m] in
/-- **The linear potential is a combination of moment fields**: `a = ∑_{κ < μ} f_{κμ} m_{κμ}`. -/
theorem curvaturePotential_eq_sum (f : ι → ι → ℝ) :
    curvaturePotential p₀ f = ∑ μ, ∑ κ with κ < μ, f κ μ • momentField p₀ κ μ := by
  funext l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_eq_single l.dir fun μ hμ ↦ Finset.sum_eq_zero fun κ _ ↦ by
    simp [momentField, Ne.symm hμ]]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  simp [momentField]

/-- **A bilinear form on the lifted potential is the contraction of its kernel moments**:
`B(a, a) = ∑_{κ < μ, κ′ < ν} f_{κμ} f_{κ′ν} M_{κμ, κ′ν}(B)`. -/
theorem apply_curvaturePotential_eq_sum_kernelMoment (B : (LatticeLink (ι → ZMod m) ι → ℝ) →L[ℝ]
    (LatticeLink (ι → ZMod m) ι → ℝ) →L[ℝ] ℝ) (f : ι → ι → ℝ) :
    B (curvaturePotential p₀ f) (curvaturePotential p₀ f) =
      ∑ μ, ∑ κ with κ < μ, ∑ ν, ∑ κ' with κ' < ν,
        f κ μ * f κ' ν * kernelMoment p₀ B κ μ κ' ν := by
  rw [curvaturePotential_eq_sum, ContinuousLinearMap.apply_sum_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [ContinuousLinearMap.apply_sum_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun ν _ ↦
    Finset.sum_congr rfl fun κ' _ ↦ ?_
  simp only [map_smul, _root_.smul_apply, smul_eq_mul, kernelMoment_eq]
  ring

end Moment

/-! ### The Abelian quadratic form of the coefficient -/

section Quadratic

variable {L : ℕ} [NeZero L]

/-- **The contracted kernel moments of the Hessian of the Abelian quadratic form are twice its
value on the lifted potential**: for `Q(A) = ∑_p c(p) (curl H_k Q_k A)(p)²`,
`∑_{κ < μ, κ′ < ν} f_{κμ} f_{κ′ν} M_{κμ, κ′ν}(D²Q(0)) = 2 Q(a)`. -/
theorem sum_kernelMoment_fderiv_fderiv_eq (k N : ℕ) [NeZero N] (f : ι → ι → ℝ)
    (p₀ : ι → ZMod (towerSize L N k))
    (c : LatticePlaquette (ι → ZMod (towerSize L N k)) ι → ℝ) :
    ∑ μ, ∑ κ with κ < μ, ∑ ν, ∑ κ' with κ' < ν, f κ μ * f κ' ν *
        kernelMoment p₀ (fderiv ℝ (fderiv ℝ fun A ↦ ∑ p, c p * curl (Pi.single · 1)
          (lineLandauMinimizer L N k (iterLineAverage L N k A)) p ^ 2) 0) κ μ κ' ν =
      2 * ∑ p, c p * curl (Pi.single · 1)
        (lineLandauMinimizer L N k (iterLineAverage L N k (curvaturePotential p₀ f))) p ^ 2 := by
  set ℓ : LatticePlaquette (ι → ZMod (towerSize L N k)) ι →
      (LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) →L[ℝ] ℝ := fun p ↦
    (LinearMap.proj p ∘ₗ curl (Pi.single · 1) ∘ₗ lineLandauMinimizer L N k ∘ₗ
      iterLineAverage L N k).toContinuousLinearMap with hℓ
  have hQ : (fun A ↦ ∑ p, c p * curl (Pi.single · 1)
      (lineLandauMinimizer L N k (iterLineAverage L N k A)) p ^ 2) =
      fun A ↦ ∑ p, c p * (ℓ p A * ℓ p A) := by
    funext A
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [hℓ, sq]
  rw [← apply_curvaturePotential_eq_sum_kernelMoment, hQ, fderiv_fderiv_sum_mul_mul_self_apply]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [hℓ, sq]

/-- **The kernel moments of the coefficient are its constant-curvature value** (the kernel side of
the coefficient step of [CA] Lemma 10.4 on the torus, Abelian quadratic part): for odd `L` there
are `K, β > 0` such that for a weight `c` supported within `D / 2` of `p₀`, the contracted kernel
moments of the Hessian of `Q(A) = ∑_p c(p) (curl H_k Q_k A)(p)²` are `2 ∑_p c(p) f(p)²` up to
`2 (∑ |c|) ε′ (2F + ε′)`, `ε′ = (2 d n + 12 d + 7) F ∑_{m < k} K e^{-β (D/2) / L^m}`. -/
theorem exists_abs_sum_kernelMoment_fderiv_fderiv_sub_le (hL : Odd L) :
    ∃ K β : ℝ, 0 ≤ K ∧ 0 < β ∧ ∀ (k N : ℕ) [NeZero N] (f : ι → ι → ℝ) (F : ℝ) (D : ℕ)
      (p₀ : ι → ZMod (towerSize L N k))
      (c : LatticePlaquette (ι → ZMod (towerSize L N k)) ι → ℝ),
      (∀ μ ν, |f μ ν| ≤ F) → 1 ≤ D → 2 * (Fintype.card ι * (3 * D) + 2) ≤ towerSize L N k →
      (∀ p, c p ≠ 0 → torusDist p.site p₀ ≤ D / 2) →
      |∑ μ, ∑ κ with κ < μ, ∑ ν, ∑ κ' with κ' < ν, f κ μ * f κ' ν *
          kernelMoment p₀ (fderiv ℝ (fderiv ℝ fun A ↦ ∑ p, c p * curl (Pi.single · 1)
            (lineLandauMinimizer L N k (iterLineAverage L N k A)) p ^ 2) 0) κ μ κ' ν -
        2 * ∑ p, c p * f p.dir1 p.dir2 ^ 2| ≤
      2 * ((∑ p, |c p|) * (((2 * Fintype.card ι * towerSize L N k + 12 * Fintype.card ι + 7) *
          F * ∑ m ∈ range k, K * Real.exp (-(β * (D / 2 : ℝ) / (L : ℝ) ^ m))) *
        (2 * F + (2 * Fintype.card ι * towerSize L N k + 12 * Fintype.card ι + 7) * F *
          ∑ m ∈ range k, K * Real.exp (-(β * (D / 2 : ℝ) / (L : ℝ) ^ m))))) := by
  obtain ⟨K, β, hK, hβ, h⟩ :=
    exists_abs_sum_mul_curl_sq_lineLandauMinimizer_curvaturePotential_sub_le (ι := ι) hL
  refine ⟨K, β, hK, hβ, fun k N _ f F D p₀ c hF hD hn hc ↦ ?_⟩
  rw [sum_kernelMoment_fderiv_fderiv_eq, ← mul_sub, abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (h k N f F D p₀ c hF hD hn hc) zero_le_two

end Quadratic

end LatticeGauge.Abelian
