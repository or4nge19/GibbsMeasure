/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsGreenNorm
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledFormGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementReal
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedGreenWard

/-!
# The constrained Green operator of the pulled form inverts the form `β₀` of CMP 102 (99)

T. Bałaban, CMP 102 (1985), 277, (99)–(111); CMP 99 (1985), 389, (3.148)–(3.153): the doubly
constrained Green matrix `𝔊₀ = (1 - H_π Qb) G - P Pᴴ` of the pulled form `G⁻¹ = Δ_π + D R Dᴴ +
Qbᴴ Wb Qb`, lifted to the link fields, is the operator of (110)–(111) for the form
`β₀(δ, x) = ½ (⟨x, Δ_π δ⟩ + ⟨δ, Δ_π x⟩)` (the form `β` of (99) without the current part):

* `repr_toLin_submatrix_linkCoord_eq`: the coordinates of a lift are the matrix on the coordinates;
* `sum_trace_mul_eq_dotProduct_repr`: the trace pairing is the dot product of the coordinates;
* `exists_pullbackGauge_constrainedGreen_spec_of_plaquette`: in coordinates, `Qb 𝔊₀ = 0`,
  `R Dᴴ 𝔊₀ = 0`, `y ⬝ Δ_π 𝔊₀ f = y ⬝ f` on `ker Qb ∩ ker (R Dᴴ)`, and `Δ_π` is definite there;
* `exists_constrainedGreen_lift_spec_of_plaquette`: (G1), (G2) for `β₀` and the nondegeneracy of
  `β₀` on the kernel of the rows `G x = (Qb v(x), R Dᴴ v(x))`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Lift

variable {A : Type*} [CStarAlgebra A] {L : ℕ} [NeZero L]

/-- **The coordinates of a lift**: the coordinate `(l, a)` of `toLin M w` in the bases
`levelComplexBasis b K` is `(M c(w))(l, a)`. -/
theorem repr_toLin_levelComplexBasis_apply (b : Module.Basis κ ℝ (selfAdjoint A)) {N K : ℕ}
    [NeZero N] (M : Matrix (levelCoordIndex ι κ L N K) (levelCoordIndex ι κ L N K) ℂ)
    (w : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (a : κ) :
    b.ofSelfAdjoint.repr (Matrix.toLin (levelComplexBasis b K) (levelComplexBasis b K) M w l) a =
      (M *ᵥ fun q : levelCoordIndex ι κ L N K ↦ b.ofSelfAdjoint.repr (w q.1) q.2) (l, a) := by
  have h := LinearMap.toMatrix_mulVec_repr (levelComplexBasis b K) (levelComplexBasis b K)
    (Matrix.toLin (levelComplexBasis b K) (levelComplexBasis b K) M) w
  rw [LinearMap.toMatrix_toLin] at h
  have hw : ⇑((levelComplexBasis b K).repr w) =
      fun q : levelCoordIndex ι κ L N K ↦ b.ofSelfAdjoint.repr (w q.1) q.2 :=
    funext fun q ↦ levelComplexBasis_repr_apply b K w q
  rw [hw] at h
  rw [h]
  exact (levelComplexBasis_repr_apply b K _ (l, a)).symm

/-- **The coordinates of the lift of a matrix on the bond coordinates**: for
`f c = ((c.1.site, c.1.dir), c.2)`, the coordinates of `toLin (G.submatrix f f) w` on the bond
coordinates are `G c(w)`. -/
theorem repr_toLin_submatrix_linkCoord_eq (b : Module.Basis κ ℝ (selfAdjoint A)) {N K : ℕ}
    [NeZero N]
    (G : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ)
      ℂ) (w : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
      (Matrix.toLin (levelComplexBasis b K) (levelComplexBasis b K)
        (G.submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))) w ⟨r.1.1, r.1.2⟩)
        r.2) =
      G *ᵥ fun r ↦ b.ofSelfAdjoint.repr (w ⟨r.1.1, r.1.2⟩) r.2 := by
  funext r
  rw [repr_toLin_levelComplexBasis_apply]
  exact submatrix_linkCoord_mulVec_apply G _ (⟨r.1.1, r.1.2⟩, r.2)

end Lift

section Trace

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

omit [Fintype ι] [LinearOrder ι] in
include htr hb in
/-- **The trace pairing in the coordinates of an orthonormal real basis**: for a positive tracial
`τ` and `b` orthonormal for its real part, `τ (x y) = ∑_a c_a(x) c_a(y)` (`c` the coordinates in
`b.ofSelfAdjoint`): `τ (b_a b_a′)` is real, hence `δ_{a a′}`. -/
theorem trace_mul_eq_sum_repr_mul_repr (x y : A) :
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (x * y) =
      ∑ a, b.ofSelfAdjoint.repr x a * b.ofSelfAdjoint.repr y a := by
  have hst : ∀ z : A, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star z) =
      starRingEnd ℂ ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) z) := fun z ↦
    map_star_of_forall_mul_star_nonneg (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) z
  have hβ : ∀ c c', (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (b.ofSelfAdjoint c * b.ofSelfAdjoint c') = if c = c' then 1 else 0 := fun c c' ↦ by
    rw [Module.Basis.ofSelfAdjoint_apply, Module.Basis.ofSelfAdjoint_apply]
    have hre := hb c c'
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      Complex.reCLM_apply] at hre
    have him : ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        ((b c : A) * (b c' : A))).im = 0 := by
      have h1 := hst ((b c : A) * (b c' : A))
      rw [star_mul, selfAdjoint.star_val_eq, selfAdjoint.star_val_eq] at h1
      have h2 : (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) ((b c' : A) * (b c : A)) =
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) ((b c : A) * (b c' : A)) :=
        htr _ _
      rw [h2] at h1
      exact Complex.conj_eq_iff_im.1 h1.symm
    apply Complex.ext
    · rw [hre]
      split_ifs <;> simp
    · rw [him]
      split_ifs <;> simp
  conv_lhs => rw [← b.ofSelfAdjoint.sum_repr x, ← b.ofSelfAdjoint.sum_repr y]
  rw [Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [map_sum, smul_mul_smul_comm, map_smul, smul_eq_mul, hβ, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

omit [LinearOrder ι] in
include htr hb in
/-- **The trace pairing of link fields is the dot product of their coordinates**:
`∑_l τ (δ(l) w(l)) = c(δ) ⬝ c(w)` on the bond coordinates. -/
theorem sum_trace_mul_eq_dotProduct_repr {X : Type*} [Fintype X] (δ w : LatticeLink X ι → A) :
    ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (δ l * w l) =
      (fun r : (X × ι) × κ ↦ b.ofSelfAdjoint.repr (δ ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        fun r ↦ b.ofSelfAdjoint.repr (w ⟨r.1.1, r.1.2⟩) r.2 := by
  simp only [trace_mul_eq_sum_repr_mul_repr b τ htr hb, dotProduct]
  rw [Fintype.sum_prod_type]
  exact Fintype.sum_equiv LatticeLink.equivProd
    (fun l ↦ ∑ a, b.ofSelfAdjoint.repr (δ l) a * b.ofSelfAdjoint.repr (w l) a)
    (fun p ↦ ∑ a, b.ofSelfAdjoint.repr (δ ⟨p.1, p.2⟩) a * b.ofSelfAdjoint.repr (w ⟨p.1, p.2⟩) a)
    fun _ ↦ rfl

include htr hb in
/-- **(G1), (G2) and nondegeneracy for the lift of a constrained Green matrix**: for real rows `Q`,
`B` on the bond coordinates, a symmetric `Δ` definite on `ker Q ∩ ker B` and `M` with `Q M = 0`,
`B M = 0` and `y ⬝ Δ (M f) = y ⬝ f` on `ker Q ∩ ker B`, the lift `𝔊₀` of `M` has `G (𝔊₀ w) = 0`
and `β₀(δ, 𝔊₀ w) = ∑_l τ (δ(l) w(l))` for `G δ = 0`, and `β₀` is nondegenerate on `ker G`; here
`G x = (Q c(x), B c(x))` and `β₀(δ, x) = ½ (P(x, δ) + P(δ, x))`, `P(Z, Z′) = c(Z) ⬝ Δ c(Z′)`. -/
theorem constrainedGreen_lift_spec {L N K : ℕ} [NeZero L] [NeZero N] {ρ₁ ρ₂ : Type*}
    {Δ M : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ)
      ℂ} {Q : Matrix ρ₁ (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ}
    {B : Matrix ρ₂ (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ} (hΔ : Δ.IsSymm)
    (hQr : Q.map (starRingEnd ℂ) = Q) (hBr : B.map (starRingEnd ℂ) = B) (hQM : Q * M = 0)
    (hBM : B * M = 0)
    (hinv : ∀ y, Q *ᵥ y = 0 → B *ᵥ y = 0 → ∀ f, y ⬝ᵥ (Δ *ᵥ (M *ᵥ f)) = y ⬝ᵥ f)
    (hpos : ∀ v, Q *ᵥ v = 0 → B *ᵥ v = 0 → v ≠ 0 → 0 < star v ⬝ᵥ (Δ *ᵥ v))
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A)
    (Y : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A)
    (Pf : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ)
    (hPf : ∀ Z Z', Pf Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (Δ *ᵥ fun r ↦ b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2))
    (G : ScaledSup S →L[ℂ] (ρ₁ → ℂ) × (ρ₂ → ℂ))
    (hG : ∀ x, G x = (Q *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2,
        B *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2))
    (𝔊₀ : ScaledSup Y →L[ℂ] ScaledSup S)
    (h𝔊₀ : ∀ w, ScaledSup.toFun (𝔊₀ w) = Matrix.toLin (levelComplexBasis b K)
      (levelComplexBasis b K) (M.submatrix
        (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
        (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))) (ScaledSup.toFun w)) :
    (∀ w, G (𝔊₀ w) = 0) ∧
    (∀ δ, G δ = 0 → ∀ w, (1 / 2 : ℂ) * (Pf (ScaledSup.toFun (𝔊₀ w)) (ScaledSup.toFun δ) +
        Pf (ScaledSup.toFun δ) (ScaledSup.toFun (𝔊₀ w))) =
      ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (ScaledSup.toFun δ l * ScaledSup.toFun w l)) ∧
    ∀ x, G x = 0 → (∀ δ, G δ = 0 → (1 / 2 : ℂ) * (Pf (ScaledSup.toFun x) (ScaledSup.toFun δ) +
        Pf (ScaledSup.toFun δ) (ScaledSup.toFun x)) = 0) → x = 0 := by
  have hc : ∀ w, (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (ScaledSup.toFun (𝔊₀ w) ⟨r.1.1, r.1.2⟩) r.2) =
      M *ᵥ fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun w ⟨r.1.1, r.1.2⟩) r.2 := fun w ↦ by
    rw [h𝔊₀ w]
    exact repr_toLin_submatrix_linkCoord_eq b M _
  have hsw : ∀ u v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
      u ⬝ᵥ (Δ *ᵥ v) = v ⬝ᵥ (Δ *ᵥ u) := fun u v ↦ by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hΔ.eq]
  refine ⟨fun w ↦ ?_, fun δ hδ w ↦ ?_, fun x hx hβ ↦ ?_⟩
  · rw [hG, hc, mulVec_mulVec, mulVec_mulVec, hQM, hBM, zero_mulVec, zero_mulVec]
    rfl
  · have hδ' := hδ
    rw [hG, Prod.mk_eq_zero] at hδ'
    rw [hPf, hPf, hsw (fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun (𝔊₀ w) ⟨r.1.1, r.1.2⟩) r.2),
      hc, hinv _ hδ'.1 hδ'.2,
      sum_trace_mul_eq_dotProduct_repr b τ htr hb (ScaledSup.toFun δ) (ScaledSup.toFun w)]
    ring
  · have hx' := hx
    rw [hG, Prod.mk_eq_zero] at hx'
    have hcs : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
        (ScaledSup.toFun (ScaledSup.ofFun S (star (ScaledSup.toFun x))) ⟨r.1.1, r.1.2⟩) r.2) =
        star fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2 := funext fun r ↦ by
      rw [ScaledSup.toFun_ofFun]
      exact Module.Basis.ofSelfAdjoint_repr_star b _ _
    have hGs : G (ScaledSup.ofFun S (star (ScaledSup.toFun x))) = 0 := by
      rw [hG, hcs, mulVec_star_of_map_starRingEnd_eq hQr, mulVec_star_of_map_starRingEnd_eq hBr,
        hx'.1, hx'.2, star_zero, star_zero]
      rfl
    have h0 := hβ _ hGs
    rw [hPf, hPf, hsw (fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2),
      hcs] at h0
    have h1 : star (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (Δ *ᵥ fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2) = 0 := by
      linear_combination h0
    by_contra hne
    have hc0 : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2) ≠ 0 := by
      intro h
      apply hne
      have hx0 : ScaledSup.toFun x = ScaledSup.toFun (0 : ScaledSup S) := by
        rw [ScaledSup.toFun_zero]
        funext l
        have hl : b.ofSelfAdjoint.repr (ScaledSup.toFun x l) = 0 :=
          Finsupp.ext fun a ↦ congrFun h ((l.site, l.dir), a)
        exact (LinearEquiv.map_eq_zero_iff _).1 hl
      exact hx0
    exact (hpos _ hx'.1 hx'.2 hc0).ne' h1

end Trace

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

include htr hb in
/-- **The doubly constrained Green matrix of the pulled form inverts `Δ_π` on the tangent space, in
coordinates** (T. Bałaban, CMP 99 (1985), 389, (3.148)–(3.153); CMP 102 (1985), 277, (108)–(111)):
with the constants of `exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette`, at every
background with plaquettes at most `ε₁ ℓ⁻²`, for `G⁻¹ = Δ_π + D R Dᴴ + Qbᴴ Wb Qb`,
`H_π = constrainedMinimizer G Qb`, `P = D G' R` and `𝔊₀ = (1 - H_π Qb) G - P Pᴴ`: `Qb 𝔊₀ = 0`,
`R Dᴴ 𝔊₀ = 0`, `y ⬝ (Δ_π 𝔊₀ f) = y ⬝ f` for `Qb y = 0 = R Dᴴ y`, and
`0 < star v ⬝ Δ_π v` for `v ≠ 0` with `Qb v = 0 = R Dᴴ v`. Proof: the Ward split
`Matrix.mul_constrainedGreen_pullbackGaugeForm_eq` at the Landau data of `Q'`, the reality of `Qb`
and `R Dᴴ`, and the positivity of the pulled form (`Matrix.PosDef.pullbackGaugeForm_of_landau`). -/
theorem exists_pullbackGauge_constrainedGreen_spec_of_plaquette [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      Qb * ((1 - Matrix.constrainedMinimizer
          (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
            Qb) *
          (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ -
            P * Pᴴ) = 0 ∧
      Rℓ * Dᴴ * ((1 - Matrix.constrainedMinimizer
          (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
            Qb) *
          (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ -
            P * Pᴴ) = 0 ∧
      (∀ y : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ, Qb *ᵥ y = 0 → (Rℓ * Dᴴ) *ᵥ y = 0 →
        ∀ f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          y ⬝ᵥ (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ ((1 - Matrix.constrainedMinimizer
            (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
              Qb) *
            (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ -
              P * Pᴴ) *ᵥ f) = y ⬝ᵥ f) ∧
      ∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ, Qb *ᵥ v = 0 → (Rℓ * Dᴴ) *ᵥ v = 0 →
        v ≠ 0 → 0 < star v ⬝ᵥ (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ v) := by
  obtain ⟨ϱ₀, ε₁, ν₀, hε₁, H⟩ := exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette
    b τ htr hb (ι := ι) (κ := κ) hL ha
  refine ⟨ϱ₀, ε₁, ν₀, hε₁, fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb Wb hWb Q' hQ' D hD
    Rℓ hRℓ P hP ↦ ?_⟩
  obtain ⟨hB, hK, hQD, HT⟩ := H N K hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb
  have hU' : ∀ l i j, starRingEnd ℂ (((𝒜 (W l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
      (EuclideanSpace.single j 1)) i) =
        ((𝒜 (W l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i :=
    fun l i j ↦ starRingEnd_adjointColour_apply_single_eq b τᵣ
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l) i j
  have hQ'r : Q'.map (starRingEnd ℂ) = Q' := by
    subst hQ'
    exact map_starRingEnd_cellKernelMatrix_gaugeAverageKernel b τᵣ
      (fun x y ↦ congrArg Complex.re (htr x y)) hb contourFamily k Ω W
  have hQbr : Qb.map (starRingEnd ℂ) = Qb := by
    subst hQb
    ext r p
    simp only [Matrix.map_apply, Matrix.of_apply, Complex.conj_ofReal]
  have hRDr : (Rℓ * Dᴴ).map (starRingEnd ℂ) = Rℓ * Dᴴ := by
    have hDr : D.map (starRingEnd ℂ) = D := by
      subst hD
      rw [← submatrix_map, map_starRingEnd_torusDiffMatrix hU']
    have hRr : Rℓ.map (starRingEnd ℂ) = Rℓ := by
      subst hRℓ
      exact map_starRingEnd_multiscaleLandauProjection univ hU' hQ'r a
    rw [Matrix.map_mul, hRr, conjTranspose_map (starRingEnd ℂ) fun _ ↦ rfl, hDr]
  subst hWb hQ' hD hRℓ hP
  obtain ⟨hTd, hS⟩ := HT _ rfl
  have hsupp : ∀ c y, cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) c y ≠ 0 →
        layerCorner L k Ω y.1 = c.1 := fun c y h ↦ cellKernelMatrix_apply_ne_zero h
  have hPr := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ
    (fun l ↦ 𝒜 (W l))
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a
  have hg := conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one hgeom hsupp univ
    (fun _ _ ↦ mem_univ _) hB
  have hQ'gR := averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ
    (fun l ↦ 𝒜 (W l))
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a hK
  have hinj : Function.Injective Qb.vecMul :=
    Matrix.injective_vecMul_of_mul_eq_one (Matrix.mul_constrainedMinimizer hS)
  rw [gaugeComplementHessian_eq_pullback]
  have hT₀ := Matrix.PosDef.pullbackGaugeForm_of_landau hg hQ'gR hPr.isIdempotentElem.eq
    hPr.isSelfAdjoint hQD hTd
  have hS₀ := hT₀.isUnit_det_mul_inv_mul_conjTranspose hinj
  have h3 := Matrix.mul_constrainedGreen_pullbackGaugeForm_eq hg hQ'gR hPr.isIdempotentElem.eq
    hPr.isSelfAdjoint hQD rfl hT₀.isHermitian.eq (hT₀.isUnit.map detMonoidHom) hS₀
  refine ⟨h3.1, h3.2.1, fun y hy1 hy2 f ↦ ?_, fun v hv1 hv2 hv0 ↦ ?_⟩
  · exact Matrix.dotProduct_mulVec_mulVec_eq_of_ward_add h3.2.2 h3.1 h3.2.1 hQbr hRDr hy1 hy2 f
  · have h := hT₀.dotProduct_mulVec_pos hv0
    rwa [Matrix.add_mul_mul_conjTranspose_add_mulVec_eq hv1 hv2] at h

include htr hb in
/-- **(G1), (G2) for `β₀` and the nondegeneracy of `β₀` at the rows, for the lift of the doubly
constrained Green matrix of the pulled form** (T. Bałaban, CMP 102 (1985), 277, (99)–(111) without
the current part of (99); CMP 99 (1985), 389, (3.148)): in the regime of
`exists_pullbackGauge_constrainedGreen_spec_of_plaquette`, for the rows
`G x = (Qb c(x), R Dᴴ c(x))` and the form `β₀(δ, x) = ½ (P(x, δ) + P(δ, x))` of
`P(Z, Z′) = c(Z) ⬝ Δ_π c(Z′)`, the lift `𝔊₀` of `(1 - H_π Qb) G - P Pᴴ` (`toLin` in the bases
`levelComplexBasis b K`) has `G (𝔊₀ w) = 0`, `β₀(δ, 𝔊₀ w) = ∑_l τ (δ(l) w(l))` for `G δ = 0`, and
`β₀` is nondegenerate on `ker G`. Proof: `constrainedGreen_lift_spec` with the matrix facts of
`exists_pullbackGauge_constrainedGreen_spec_of_plaquette`, `isSymm_gaugeComplementHessian` and the
reality of `Qb` and `R Dᴴ`. -/
theorem exists_constrainedGreen_lift_spec_of_plaquette [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A)
        (Y : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A)
        (Pf : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
          (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ),
        (∀ Z Z', Pf Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
          (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ
            fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
      ∀ G : ScaledSup S →L[ℂ]
          (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) ×
            ({x : (ι → ZMod (towerSize L N K)) × κ //
              x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ),
        (∀ x, G x = (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2,
          (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2)) →
      ∀ 𝔊₀ : ScaledSup Y →L[ℂ] ScaledSup S,
        (∀ w, ScaledSup.toFun (𝔊₀ w) = Matrix.toLin (levelComplexBasis b K) (levelComplexBasis b K)
          (((1 - Matrix.constrainedMinimizer
            (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
              Qb) *
            (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ -
              P * Pᴴ).submatrix
            (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
            (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)))
          (ScaledSup.toFun w)) →
      (∀ w, G (𝔊₀ w) = 0) ∧
      (∀ δ, G δ = 0 → ∀ w, (1 / 2 : ℂ) * (Pf (ScaledSup.toFun (𝔊₀ w)) (ScaledSup.toFun δ) +
          Pf (ScaledSup.toFun δ) (ScaledSup.toFun (𝔊₀ w))) =
        ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
          (ScaledSup.toFun δ l * ScaledSup.toFun w l)) ∧
      ∀ x, G x = 0 → (∀ δ, G δ = 0 → (1 / 2 : ℂ) * (Pf (ScaledSup.toFun x) (ScaledSup.toFun δ) +
          Pf (ScaledSup.toFun δ) (ScaledSup.toFun x)) = 0) → x = 0 := by
  refine (exists_pullbackGauge_constrainedGreen_spec_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL
    ha).elim fun ϱ₀ h ↦ h.elim fun ε₁ h ↦ h.elim fun ν₀ h ↦ ⟨ϱ₀, ε₁, ν₀, h.1, fun N K _ hN k Ω hkK
      hgeom ϱ hϱ hsep W hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP S Y Pf hPf G hG 𝔊₀ h𝔊₀ ↦ ?_⟩
  have hM := h.2 N K hN k Ω hkK hgeom ϱ hϱ hsep W hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP
  have hU' : ∀ l i j, starRingEnd ℂ (((𝒜 (W l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
      (EuclideanSpace.single j 1)) i) =
        ((𝒜 (W l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i :=
    fun l i j ↦ starRingEnd_adjointColour_apply_single_eq b τᵣ
      (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l) i j
  have hQ'r : Q'.map (starRingEnd ℂ) = Q' := by
    subst hQ'
    exact map_starRingEnd_cellKernelMatrix_gaugeAverageKernel b τᵣ
      (fun x y ↦ congrArg Complex.re (htr x y)) hb contourFamily k Ω W
  have hQbr : Qb.map (starRingEnd ℂ) = Qb := by
    subst hQb
    ext r p
    simp only [Matrix.map_apply, Matrix.of_apply, Complex.conj_ofReal]
  have hRDr : (Rℓ * Dᴴ).map (starRingEnd ℂ) = Rℓ * Dᴴ := by
    have hDr : D.map (starRingEnd ℂ) = D := by
      subst hD
      rw [← submatrix_map, map_starRingEnd_torusDiffMatrix hU']
    have hRr : Rℓ.map (starRingEnd ℂ) = Rℓ := by
      subst hRℓ
      exact map_starRingEnd_multiscaleLandauProjection univ hU' hQ'r a
    rw [Matrix.map_mul, hRr, conjTranspose_map (starRingEnd ℂ) fun _ ↦ rfl, hDr]
  exact constrainedGreen_lift_spec b τ htr hb
    (isSymm_gaugeComplementHessian L k Ω b τ htr hb W hQ'r a) hQbr hRDr hM.1 hM.2.1 hM.2.2.1
    hM.2.2.2 S Y Pf hPf G hG 𝔊₀ h𝔊₀

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.repr_toLin_levelComplexBasis_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.repr_toLin_levelComplexBasis_apply

/-- info:
'LatticeGauge.Multiscale.repr_toLin_submatrix_linkCoord_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.repr_toLin_submatrix_linkCoord_eq

/-- info:
'LatticeGauge.Multiscale.trace_mul_eq_sum_repr_mul_repr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.trace_mul_eq_sum_repr_mul_repr

/-- info:
'LatticeGauge.Multiscale.sum_trace_mul_eq_dotProduct_repr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_trace_mul_eq_dotProduct_repr

/-- info:
'LatticeGauge.Multiscale.constrainedGreen_lift_spec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.constrainedGreen_lift_spec

/-- info:
'LatticeGauge.Multiscale.exists_pullbackGauge_constrainedGreen_spec_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_pullbackGauge_constrainedGreen_spec_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_constrainedGreen_lift_spec_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_constrainedGreen_lift_spec_of_plaquette
