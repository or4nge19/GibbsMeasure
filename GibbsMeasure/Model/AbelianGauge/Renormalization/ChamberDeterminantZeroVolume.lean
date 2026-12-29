/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantZeroFlat
public import GibbsMeasure.Model.ChamberDirac.LevelZeroCoverDeterminant

/-!
# The level-zero determinant entry of the step comparison on flat polymers

The determinant entry of QED3.tex 31a47c5, proof of thm:rgcov-step-comparison at `k = 0`
(l.13212–13215: the full chamber `F_0` with its `L`-block penalty is an identical finite formula
on the lift; l.13233–13244: the traces use only `X`, "the determinant integrals agree, as do their
four-term symmetrization and subtractions"), at the step data of the chamber
(`chamberLocalDeterminant`, `chamberDeterminantTerm` at level `0`).

* `chamberLocalDeterminant_zero_eq_of_cover`: the seam-free volume comparison - for a covering
  polymer `X` of spread at most `L K_i - 2` on the level-zero tori with `L K'_i` cubes of side `M`
  per side, the seam-free terms `Ẽ₀(pr_i X, C_i)` agree at any two connections agreeing on the
  links based in the cube neighbourhood of `X` (`localDeterminantZero_levelZero_eq_of_cover` at the
  chamber data: FBM1's doubled Pauli matrices, the weights `(6, 6√2, 6√2, 6)`, `b_L = 1/L`, the
  level-zero `L`-blocks `isTorusBlocks_levelZero`).
* `agreeOnFlat_determinantShift_chamberDeterminantTerm_zero`: hence the scalar determinant shifts
  `δE^det_0` of two level-zero tori agree on flat polymers, at every boundary character, mass and
  charge and every margin `r ≥ 2` (`Extraction.agreeOnFlat_algebraMap_determinantShift`,
  `chamberDeterminantTerm_zero_eq_of_chamberLocalDeterminant_eq`: the injectivity of the
  reductions on the cube neighbourhood and the agreement of the links come from the set `B` of
  `AgreeOnFlat`).
* `agreeOnFlat_determinantShift_chamberDeterminantTerm_zero_pow`: the same at the cube side
  `M = L^m`, `m ≥ 2`, odd `L ≥ 5`, any two sides - premise (i) of
  `exists_chargeCeiling_chamberFlowPairAgree_one_projected_of_agreeOnFlat`
  (`Renormalization/ChamberFlowPairAgreeOne`) as a theorem.

NARROWER THAN THE PRINT: the level-zero step only. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell LatticeGauge LatticeGauge.Abelian AffineSignedPerm
  EuclideanSpace
open scoped Kronecker

namespace AbelianGauge

open Extraction OddCover

section Volume

variable {ρ : ℝ} {L M : ℕ} [NeZero L] [NeZero M]

/-- **The seam-free level-zero term does not depend on the volume at a covering polymer**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13212–13215, l.13233–13243 at zero): for
odd `L ∣ M` with `M / L` odd, `4 L < M` and `3 M + L ≤ L M K_i`, a covering polymer `X` of cubes
of side `M` of spread at most `L K_i - 2`, and two complex connections agreeing on the links based
in its cube neighbourhood (the sites over the cubes within one of `X`), the terms
`Ẽ₀(pr_i X, C_i)` (`chamberLocalDeterminant` at level `0`) of the two tori agree
(`localDeterminantZero_levelZero_eq_of_cover`). No injectivity of the reductions is assumed. -/
theorem chamberLocalDeterminant_zero_eq_of_cover (hL : Odd L) (hLM : L ∣ M)
    (hoddM : Odd (M / L)) (h4 : 4 * L < M) {K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂]
    (h3₁ : 3 * M + L ≤ L * (M * K₁)) (h3₂ : 3 * M + L ≤ L * (M * K₂)) (m q : ℝ)
    {X : Finset (Fin 3 → ℤ)} (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ ((L * K₁ : ℕ) : ℤ))
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ ((L * K₂ : ℕ) : ℤ))
    {C₁ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K₁)))) (Fin 3) 1 → ℂ}
    {C₂ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K₂)))) (Fin 3) 1 → ℂ}
    (hC : ∀ z ∈ {z : Fin 3 → ℤ | ∃ y ∈ X, ∀ μ, |latticeCoarse (L ^ 0 * M) z μ - y μ| ≤ 1}, ∀ μ,
      C₁ (linkEquiv (latticeProj (L ^ 0 * (L * (M * K₁))) z, μ)) =
        C₂ (linkEquiv (latticeProj (L ^ 0 * (L * (M * K₂))) z, μ))) :
    chamberLocalDeterminant ρ L M K₁ 0 m q (X.image (latticeProj (L * K₁))) C₁ =
      chamberLocalDeterminant ρ L M K₂ 0 m q (X.image (latticeProj (L * K₂))) C₂ :=
  localDeterminantZero_levelZero_eq_of_cover (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
    ![6, 6 * √2, 6 * √2, 6] ρ (sc := M) (K₁ := L * K₁) (K₂ := L * K₂)
    (β₁ := fun x ↦ torusCoarse L (M * K₁) (torusCoarse (L ^ 0) (L * (M * K₁)) x))
    (β₂ := fun x ↦ torusCoarse L (M * K₂) (torusCoarse (L ^ 0) (L * (M * K₂)) x))
    (by ring) (by ring) hL hLM hoddM h4 (by simpa using h3₁) (by simpa using h3₂)
    isTorusBlocks_levelZero isTorusBlocks_levelZero _ (fromBlocks 0 1 1 0) _ q hX₁ hX₂
    fun z hz μ ↦ hC z (by simpa [latticeCoarse] using hz) μ

/-- **The level-zero determinant shifts of two tori agree on flat polymers** (QED3.tex 31a47c5,
proof of thm:rgcov-step-comparison l.13233–13244 at `k = 0`: "the determinant integrals agree, as
do their four-term symmetrization and subtractions at `𝒞` or zero"): for odd `L ∣ M` with `M / L`
odd, `4 L < M` and `3 M + L ≤ L M K_i`, every boundary character `α`, mass `m`, charge `q`,
margin `r ≥ 2` and connection domains, the scalar activities
`δE^det_0(X; 𝒜, 𝒞) = E^d_0(X, 𝒜 + 𝒞) - E^d_0(X, 𝒞)` of the level-zero tori with `L K₁` and
`L K₂` cubes per side agree on flat polymers. The set `B` of `AgreeOnFlat` contains the cube
neighbourhood, so it gives the injectivity of the reductions there and the agreement of the links
(`chamberDeterminantTerm_zero_eq_of_chamberLocalDeterminant_eq`, the seam removed); the seam-free
terms agree by `chamberLocalDeterminant_zero_eq_of_cover`; the spreads come from flatness. -/
theorem agreeOnFlat_determinantShift_chamberDeterminantTerm_zero (hL : Odd L) (hLM : L ∣ M)
    (hoddM : Odd (M / L)) (h4 : 4 * L < M) {K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂]
    (h3₁ : 3 * M + L ≤ L * (M * K₁)) (h3₂ : 3 * M + L ≤ L * (M * K₂)) (m q : ℝ)
    (α : Set.powersetCard (Fin 3) 1 → ℝ) {r : ℕ} (hr : 2 ≤ r) {s : Type*}
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K₁)))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K₁)))) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K₂)))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K₂)))) (Fin 3) → ℂ))} :
    AgreeOnFlat (L ^ 0 * M) r
      (fun X (ζ : dom₁) ↦ algebraMap ℂ (ExteriorAlgebra ℂ
        (ActivityLeg (L ^ 0 * (L * (M * K₁))) (L ^ 0 * M) s ×ₗ Fin 2 → ℂ))
        (determinantShift (chamberDeterminantTerm ρ L M K₁ 0 m q α) X ζ.1))
      (fun X (ζ : dom₂) ↦ algebraMap ℂ (ExteriorAlgebra ℂ
        (ActivityLeg (L ^ 0 * (L * (M * K₂))) (L ^ 0 * M) s ×ₗ Fin 2 → ℂ))
        (determinantShift (chamberDeterminantTerm ρ L M K₂ 0 m q α) X ζ.1)) := by
  refine agreeOnFlat_algebraMap_determinantShift (L ^ 0 * M) r
    fun X _ hfl B hB₁ hB₂ hBX A₁ A₂ hA ↦ ?_
  have hR : {z : Fin 3 → ℤ | ∃ y ∈ X, ∀ μ, |latticeCoarse (L ^ 0 * M) z μ - y μ| ≤ 1} ⊆
      (B : Set (Fin 3 → ℤ)) := fun z ⟨y, hy, hzy⟩ ↦ hBX z y hy hzy
  have hr' : (2 : ℤ) ≤ r := by exact_mod_cast hr
  exact chamberDeterminantTerm_zero_eq_of_chamberLocalDeterminant_eq hL hLM hoddM h4 h3₁ h3₂ m q α
    X (hB₁.mono hR) (hB₂.mono hR)
    (fun _ _ hC ↦ chamberLocalDeterminant_zero_eq_of_cover hL hLM hoddM h4 h3₁ h3₂ m q
      (fun c hc c' hc' ν ↦ by have := (hfl c hc c' hc' ν).1; linarith)
      (fun c hc c' hc' ν ↦ by have := (hfl c hc c' hc' ν).2; linarith) hC)
    fun z hz μ ↦ hA ⟨z, μ⟩ (Or.inl (hR hz))

/-- **Premise (i) of the level-one agreement as a theorem** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13233–13244 at `k = 0`, at the cube side `M = L^m` of the flow): for
odd `L ≥ 5`, `m ≥ 2`, any two sides `K₁, K₂`, every boundary character, mass, charge, margin
`r ≥ 2` and connection domains, the scalar level-zero determinant shifts of the two tori agree
on flat polymers (`agreeOnFlat_determinantShift_chamberDeterminantTerm_zero`: `L ∣ L^m`,
`L^m / L = L^(m-1)` odd, `4 L < L^2 ≤ L^m`, `3 L^m + L ≤ 5 L^m ≤ L L^m K`). At the sides
`chamberFlowSide L m (T + 1) K 0` and `chamberFlowSide L m T K 0`, the margin `14 (2L + 1)` and the
scaled connection domains this is premise (i) of
`exists_chargeCeiling_chamberFlowPairAgree_one_projected_of_agreeOnFlat`. -/
theorem agreeOnFlat_determinantShift_chamberDeterminantTerm_zero_pow (hL : Odd L) (h5 : 5 ≤ L)
    {m : ℕ} (hm : 2 ≤ m) {K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂] (mass q : ℝ)
    (α : Set.powersetCard (Fin 3) 1 → ℝ) {r : ℕ} (hr : 2 ≤ r) {s : Type*}
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * K₁)))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * K₁)))) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * K₂)))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * K₂)))) (Fin 3) → ℂ))} :
    AgreeOnFlat (L ^ 0 * L ^ m) r
      (fun X (ζ : dom₁) ↦ algebraMap ℂ (ExteriorAlgebra ℂ
        (ActivityLeg (L ^ 0 * (L * (L ^ m * K₁))) (L ^ 0 * L ^ m) s ×ₗ Fin 2 → ℂ))
        (determinantShift (chamberDeterminantTerm ρ L (L ^ m) K₁ 0 mass q α) X ζ.1))
      (fun X (ζ : dom₂) ↦ algebraMap ℂ (ExteriorAlgebra ℂ
        (ActivityLeg (L ^ 0 * (L * (L ^ m * K₂))) (L ^ 0 * L ^ m) s ×ₗ Fin 2 → ℂ))
        (determinantShift (chamberDeterminantTerm ρ L (L ^ m) K₂ 0 mass q α) X ζ.1)) := by
  have hL0 : 0 < L := NeZero.pos L
  have hdiv : L ^ m / L = L ^ (m - 1) := by
    have h := Nat.pow_div (show 1 ≤ m by omega) hL0
    rwa [pow_one] at h
  have hLm : L ≤ L ^ m := Nat.le_self_pow (by omega) L
  have hsq : L * L ≤ L ^ m := by
    rw [← sq]
    exact Nat.pow_le_pow_right hL0 hm
  have h4 : 4 * L < L ^ m := lt_of_lt_of_le (by nlinarith) hsq
  have h3 : ∀ K : ℕ, 0 < K → 3 * L ^ m + L ≤ L * (L ^ m * K) := fun K hK ↦ by
    have e1 : 5 * L ^ m ≤ L * L ^ m := Nat.mul_le_mul_right _ h5
    have e2 : L * L ^ m ≤ L * (L ^ m * K) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hK)
    omega
  exact agreeOnFlat_determinantShift_chamberDeterminantTerm_zero hL (dvd_pow_self L (by omega))
    (by rw [hdiv]; exact hL.pow) h4 (h3 K₁ (NeZero.pos K₁)) (h3 K₂ (NeZero.pos K₂)) mass q α hr

end Volume

end AbelianGauge
