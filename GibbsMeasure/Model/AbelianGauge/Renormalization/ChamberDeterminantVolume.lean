/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverDeterminantLevel

/-!
# The determinant entry of the step comparison on flat polymers at every level

The determinant entry of QED3.tex 31a47c5, proof of thm:rgcov-step-comparison (l.13195: "first
compare a connection pair with its global pullback"; l.13225–13233 at `k ≥ 1`, l.13233–13236 at
zero; l.13242–13243: "the determinant integrals agree, as do their four-term symmetrization and
subtractions at `𝒞` or zero"), at the step data of the chamber (`chamberLocalDeterminant`,
`chamberDeterminantTerm`) at EVERY level `k` (the level-zero statements of
`Renormalization/ChamberDeterminantZeroFlat` and `Renormalization/ChamberDeterminantZeroVolume` are
their instances at `k = 0`).

* `chamberLocalDeterminant_eq_of_cover`: the seam-free volume comparison at level `k` - for a
  covering polymer `X` of spread at most `L K_i - 2` on the level-`k` tori, the terms
  `Ẽ_k(pr_i X, C_i)` agree at any two connections agreeing on the links based in the cube
  neighbourhood of `X` (at `k = 0` `chamberLocalDeterminant_zero_eq_of_cover`; at `k ≥ 1` the term
  one level up with the untransported coarse mean, `localDeterminantC_succ_torusLift_eq`, and
  `localDeterminantC_blockMean_one_eq_of_cover`).
* `chamberLocalDeterminant_add_seam_of_injOn`, `chamberDeterminantTerm_eq_symmetrizedTerm_of_injOn`,
  `chamberDeterminantTerm_eq_of_chamberLocalDeterminant_eq`: the seam at a polymer whose sites lift
  injectively is a real gauge (`chamberLocalDeterminant_gauge_of_cubeIndex`, every level), so
  `E^d_k` is the four-term symmetrisation of the seam-free `Ẽ_k` there, and the terms `E^d_k` of
  two tori agree at link fields agreeing over the cube neighbourhood when the seam-free terms do.
* **`agreeOnFlat_determinantShift_chamberDeterminantTerm`**: the scalar determinant shifts
  `δE^det_k` of two level-`k` tori agree on flat polymers, at every boundary character, mass and
  charge and every margin `r ≥ 2`; `agreeOnFlat_determinantShift_chamberDeterminantTerm_pow`: the
  same at the cube side `M = L^m`, `m ≥ 2`, odd `L ≥ 5`, any two sides - entry (D) of
  `chamberFlowPairAgree_stepSuccOf_of_agreeOnFlat` (`Renormalization/ChamberFlowPairAgreeSucc`) at
  `k = j + 1`, the margin `14 (2L + 1)` and the scaled connection domains, as a theorem.

NARROWER THAN THE PRINT: the scalar determinant shifts of the photon step only (the print's
statement is the whole step comparison). Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell CubicalCochain LatticeGauge LatticeGauge.Abelian
  AffineSignedPerm EuclideanSpace SimpleGraph
open scoped Kronecker

namespace AbelianGauge

open Extraction OddCover

section Volume

variable {ρ : ℝ} {L M : ℕ} [NeZero L] [NeZero M]

/-- **The seam-free term `Ẽ_k` of a covering polymer does not depend on the volume, at every
level** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13225–13243): for odd `L ∣ M`
with `M / L` odd, `4 L < M` and `3 M + L ≤ L M K_i`, a covering polymer `X` of cubes of side
`L^k M` sites of spread at most `L K_i - 2`, and two complex connections agreeing on the links
based in its cube neighbourhood, the terms `Ẽ_k(pr_i X, C_i)` (`chamberLocalDeterminant`) of the
two level-`k` tori agree. At `k = 0` this is `chamberLocalDeterminant_zero_eq_of_cover`; at
`k ≥ 1` the term is FBM1's with the transported coarse mean, equal to the term one level up with
the untransported mean (`localDeterminantC_succ_torusLift_eq`), and
`localDeterminantC_blockMean_one_eq_of_cover` applies (unit blocks `torusCoarse (L^k)`, `L`-blocks
`torusCoarse L`, depth `k + 1`). No injectivity of the reductions is assumed. -/
theorem chamberLocalDeterminant_eq_of_cover (hL : Odd L) (hLM : L ∣ M) (hoddM : Odd (M / L))
    (h4 : 4 * L < M) {K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂] (h3₁ : 3 * M + L ≤ L * (M * K₁))
    (h3₂ : 3 * M + L ≤ L * (M * K₂)) (k : ℕ) (m q : ℝ) {X : Finset (Fin 3 → ℤ)}
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ ((L * K₁ : ℕ) : ℤ))
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ ((L * K₂ : ℕ) : ℤ))
    {C₁ : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K₁)))) (Fin 3) 1 → ℂ}
    {C₂ : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K₂)))) (Fin 3) 1 → ℂ}
    (hC : ∀ z ∈ {z : Fin 3 → ℤ | ∃ y ∈ X, ∀ μ, |latticeCoarse (L ^ k * M) z μ - y μ| ≤ 1}, ∀ μ,
      C₁ (linkEquiv (latticeProj (L ^ k * (L * (M * K₁))) z, μ)) =
        C₂ (linkEquiv (latticeProj (L ^ k * (L * (M * K₂))) z, μ))) :
    chamberLocalDeterminant ρ L M K₁ k m q (X.image (latticeProj (L * K₁))) C₁ =
      chamberLocalDeterminant ρ L M K₂ k m q (X.image (latticeProj (L * K₂))) C₂ := by
  cases k with
  | zero => exact chamberLocalDeterminant_zero_eq_of_cover hL hLM hoddM h4 h3₁ h3₂ m q hX₁ hX₂ hC
  | succ k₀ =>
    have hpos : 0 < L ^ (k₀ + 1) := pow_pos (NeZero.pos L) _
    have hdvd : L * L ^ (k₀ + 1) ∣ L ^ (k₀ + 1) * M := by
      rw [mul_comm L]
      exact mul_dvd_mul_left _ hLM
    have hodd : Odd (L ^ (k₀ + 1) * M / (L * L ^ (k₀ + 1))) := by
      rw [mul_comm L, Nat.mul_div_mul_left M L hpos]
      exact hoddM
    have hsc : 4 * (L * L ^ (k₀ + 1)) < L ^ (k₀ + 1) * M := by
      rw [show 4 * (L * L ^ (k₀ + 1)) = L ^ (k₀ + 1) * (4 * L) by ring]
      exact (Nat.mul_lt_mul_left hpos).2 h4
    have hN3 : ∀ {K : ℕ}, 3 * M + L ≤ L * (M * K) →
        3 * (L ^ (k₀ + 1) * M) + L * L ^ (k₀ + 1) ≤ L ^ (k₀ + 1) * (L * (M * K)) :=
      fun h3 ↦ by
        rw [show 3 * (L ^ (k₀ + 1) * M) + L * L ^ (k₀ + 1) = L ^ (k₀ + 1) * (3 * M + L) by ring]
        exact Nat.mul_le_mul_left _ h3
    have hd : L ^ (k₀ + 1 + 1) ∣ L ^ (k₀ + 1) * M := by
      rw [pow_succ]
      exact mul_dvd_mul_left _ hLM
    have hsurj : ∀ (K : ℕ) [NeZero K],
        Surjective (torusCoarse (ι := Fin 3) (L ^ (k₀ + 1)) (L * (M * K))) := fun K _ y ↦ by
      have hpos' : 0 < #{x : Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (M * K))) |
          torusCoarse (L ^ (k₀ + 1)) (L * (M * K)) x = y} := by
        rw [card_filter_torusCoarse_eq]
        exact pow_pos hpos _
      obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos'
      exact ⟨x, (Finset.mem_filter.1 hx).2⟩
    have hcard : ∀ (K : ℕ) [NeZero K] (e : Fin 3 → ZMod (M * K)),
        #{b : Fin 3 → ZMod (L * (M * K)) | torusCoarse L (M * K) b = e} = L ^ (2 + 1) :=
      fun K _ e ↦ by rw [card_filter_torusCoarse_eq, Fintype.card_fin]
    simp only [chamberLocalDeterminant]
    rw [← localDeterminantC_succ_torusLift_eq, ← localDeterminantC_succ_torusLift_eq]
    exact localDeterminantC_blockMean_one_eq_of_cover _ _ ρ (sc := L ^ (k₀ + 1) * M)
      (K₁ := L * K₁) (K₂ := L * K₂) (by ring) (by ring) hL hdvd hodd hsc (hN3 h3₁) (hN3 h3₂) hd
      (β₁ := torusCoarse (L ^ (k₀ + 1)) (L * (M * K₁)))
      (β₂ := torusCoarse (L ^ (k₀ + 1)) (L * (M * K₂))) (isTorusBlocks_torusCoarse _ _)
      (isTorusBlocks_torusCoarse _ _) (hsurj K₁) (hsurj K₂) (βL₁ := torusCoarse L (M * K₁))
      (βL₂ := torusCoarse L (M * K₂)) (isTorusBlocks_torusCoarse_torusCoarse _ _ _)
      (isTorusBlocks_torusCoarse_torusCoarse _ _ _) (hcard K₁) (hcard K₂) _ _ _ _ _ _ hX₁ hX₂
      fun z hz μ ↦ hC z (by simpa [latticeCoarse] using hz) μ

end Volume

section Seam

variable {ρ : ℝ} {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **At a polymer whose sites lift injectively, `Ẽ_k` does not see the seam, at every level**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13195; `prop:local-determinant-expansion`,
locality and gauge invariance, l.8283, l.8294): if the reduction to the level-`k` torus is
injective on a set `R` of covering sites containing a lift `y` of every site of a cube of `X`
together with its forward neighbours `y + e_μ`, then `Ẽ_k(X, C + A_χ) = Ẽ_k(X, C)` for every
complex connection `C` and every seam connection `A_χ = seam α`: on the links read the seam is the
gradient of `∑_ν α_ν ⌊y_ν / N⌋` along the section of the reduction on `R`
(`seam_linkEquiv_latticeProj_eq_sub`), a real gauge (`chamberLocalDeterminant_gauge_of_cubeIndex`).
Hypotheses: odd `L` and the window conditions. At `k = 0` this is
`chamberLocalDeterminant_zero_add_seam_of_injOn`. -/
theorem chamberLocalDeterminant_add_seam_of_injOn (hL : Odd L) (hLM : L ∣ M)
    (hoddM : Odd (M / L)) (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K')) (k : ℕ)
    (m q : ℝ) (X : Finset (Fin 3 → ZMod (L * K'))) (α : Set.powersetCard (Fin 3) 1 → ℝ)
    {R : Set (Fin 3 → ℤ)} (hR : Set.InjOn (latticeProj (L ^ k * (L * (M * K')))) R)
    (hXR : ∀ x : Fin 3 → ZMod (L ^ k * (L * (M * K'))), cubeIndex (L ^ k * M) (L * K') x ∈ X →
      ∃ y ∈ R, latticeProj (L ^ k * (L * (M * K'))) y = x ∧ ∀ μ, y + Pi.single μ 1 ∈ R)
    (C : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) :
    chamberLocalDeterminant ρ L M K' k m q X
        (C + fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * (M * K'))) α b : ℝ) : ℂ)) =
      chamberLocalDeterminant ρ L M K' k m q X C := by
  classical
  have hlam : ∀ y ∈ R, Function.invFunOn (latticeProj (L ^ k * (L * (M * K')))) R
      (latticeProj (L ^ k * (L * (M * K'))) y) = y := fun y hy ↦ hR.leftInvOn_invFunOn hy
  symm
  refine chamberLocalDeterminant_gauge_of_cubeIndex (B := C + fun b ↦
      ((seam (n := fun _ ↦ L ^ k * (L * (M * K'))) α b : ℝ) : ℂ)) (B' := C)
    hL hLM hoddM h4 h3 k m q X
    (fun x ↦ ∑ ν, α (Set.powersetCard.ofSingleton ν) *
      ((Function.invFunOn (latticeProj (L ^ k * (L * (M * K')))) R x ν /
        ((L ^ k * (L * (M * K')) : ℕ) : ℤ) : ℤ) : ℝ)) fun x μ hx ↦ ?_
  obtain ⟨y, hy, rfl, hy1⟩ := hXR x hx
  have he : latticeProj (L ^ k * (L * (M * K'))) y + Pi.single μ 1 =
      latticeProj (L ^ k * (L * (M * K'))) (y + Pi.single μ 1) := by
    rw [latticeProj_add, latticeProj_single]
  simp only [Pi.add_apply]
  rw [he, hlam _ (hy1 μ), hlam y hy, seam_linkEquiv_latticeProj_eq_sub]
  push_cast
  ring

/-- **At such a polymer `E^d_k` is the symmetrisation of the seam-free `Ẽ_k`** (QED3.tex 31a47c5
eq:local-determinant-definition l.8268–8271 at the character), at every level: under the
hypotheses of `chamberLocalDeterminant_add_seam_of_injOn`,
`E^d_k(X, A) = ¼ (Ẽ_k(X, A) + Ẽ_k(X, -A) + conj Ẽ_k(X, Ā) + conj Ẽ_k(X, -Ā))` with no seam. -/
theorem chamberDeterminantTerm_eq_symmetrizedTerm_of_injOn (hL : Odd L) (hLM : L ∣ M)
    (hoddM : Odd (M / L)) (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K')) (k : ℕ)
    (m q : ℝ) (X : Finset (Fin 3 → ZMod (L * K'))) (α : Set.powersetCard (Fin 3) 1 → ℝ)
    {R : Set (Fin 3 → ℤ)} (hR : Set.InjOn (latticeProj (L ^ k * (L * (M * K')))) R)
    (hXR : ∀ x : Fin 3 → ZMod (L ^ k * (L * (M * K'))), cubeIndex (L ^ k * M) (L * K') x ∈ X →
      ∃ y ∈ R, latticeProj (L ^ k * (L * (M * K'))) y = x ∧ ∀ μ, y + Pi.single μ 1 ∈ R)
    (A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) :
    chamberDeterminantTerm ρ L M K' k m q α X A =
      symmetrizedTerm (chamberLocalDeterminant ρ L M K' k m q X)
        fun b ↦ A (LatticeLink.equivCubicalCell.symm b) := by
  unfold chamberDeterminantTerm
  exact congrArg (fun e ↦ symmetrizedTerm e fun b ↦ A (LatticeLink.equivCubicalCell.symm b))
    (funext fun B ↦ chamberLocalDeterminant_add_seam_of_injOn hL hLM hoddM h4 h3 k m q X α hR
      hXR B)

/-- **`E^d_k` agrees on flat polymers when `Ẽ_k` does, at every level** (QED3.tex 31a47c5, proof
of thm:rgcov-step-comparison l.13242–13244: "the determinant integrals agree, as do their
four-term symmetrization"): for a covering polymer `X` of cubes of side `L^k M` sites whose cube
neighbourhood `R` (the sites over the cubes within one of `X`) reduces injectively to the level-`k`
tori with `L K₁` and `L K₂` cubes per side, if the seam-free terms `Ẽ_k` at the reductions of `X`
agree at any two complex connections agreeing on the reductions of the links based in `R`, then
the terms `E^d_k` at the seam connection `A_χ = seam α` agree at any two link fields agreeing there
(`chamberDeterminantTerm_eq_symmetrizedTerm_of_injOn`; the agreement passes to `-A`, `Ā`, `-Ā`). -/
theorem chamberDeterminantTerm_eq_of_chamberLocalDeterminant_eq (hL : Odd L) (hLM : L ∣ M)
    (hoddM : Odd (M / L)) (h4 : 4 * L < M) {K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂]
    (h3₁ : 3 * M + L ≤ L * (M * K₁)) (h3₂ : 3 * M + L ≤ L * (M * K₂)) (k : ℕ)
    (m q : ℝ) (α : Set.powersetCard (Fin 3) 1 → ℝ) (X : Finset (Fin 3 → ℤ))
    (hR₁ : Set.InjOn (latticeProj (L ^ k * (L * (M * K₁))))
      {z | ∃ y ∈ X, ∀ μ, |latticeCoarse (L ^ k * M) z μ - y μ| ≤ 1})
    (hR₂ : Set.InjOn (latticeProj (L ^ k * (L * (M * K₂))))
      {z | ∃ y ∈ X, ∀ μ, |latticeCoarse (L ^ k * M) z μ - y μ| ≤ 1})
    (hE : ∀ (C₁ : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K₁)))) (Fin 3) 1 → ℂ)
        (C₂ : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K₂)))) (Fin 3) 1 → ℂ),
        (∀ z ∈ {z | ∃ y ∈ X, ∀ μ, |latticeCoarse (L ^ k * M) z μ - y μ| ≤ 1}, ∀ μ,
          C₁ (linkEquiv (latticeProj (L ^ k * (L * (M * K₁))) z, μ)) =
            C₂ (linkEquiv (latticeProj (L ^ k * (L * (M * K₂))) z, μ))) →
        chamberLocalDeterminant ρ L M K₁ k m q (X.image (latticeProj (L * K₁))) C₁ =
          chamberLocalDeterminant ρ L M K₂ k m q (X.image (latticeProj (L * K₂))) C₂)
    {A₁ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K₁)))) (Fin 3) → ℂ}
    {A₂ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K₂)))) (Fin 3) → ℂ}
    (hA : ∀ z ∈ {z | ∃ y ∈ X, ∀ μ, |latticeCoarse (L ^ k * M) z μ - y μ| ≤ 1}, ∀ μ,
      A₁ ⟨latticeProj (L ^ k * (L * (M * K₁))) z, μ⟩ =
        A₂ ⟨latticeProj (L ^ k * (L * (M * K₂))) z, μ⟩) :
    chamberDeterminantTerm ρ L M K₁ k m q α (X.image (latticeProj (L * K₁))) A₁ =
      chamberDeterminantTerm ρ L M K₂ k m q α (X.image (latticeProj (L * K₂))) A₂ := by
  have hNK : ∀ K : ℕ, L ^ k * M * (L * K) = L ^ k * (L * (M * K)) := fun K ↦ by ring
  have hcell : ∀ {N : ℕ} (x : Fin 3 → ZMod N) (μ : Fin 3),
      LatticeLink.equivCubicalCell.symm (linkEquiv (x, μ)) =
        (⟨x, μ⟩ : LatticeLink (Fin 3 → ZMod N) (Fin 3)) :=
    fun x μ ↦ (Equiv.symm_apply_eq _).2 rfl
  rw [chamberDeterminantTerm_eq_symmetrizedTerm_of_injOn hL hLM hoddM h4 h3₁ k m q _ α hR₁
      (fun x hx ↦ exists_latticeProj_eq_of_cubeIndex_mem_image (hNK K₁) hx),
    chamberDeterminantTerm_eq_symmetrizedTerm_of_injOn hL hLM hoddM h4 h3₂ k m q _ α hR₂
      (fun x hx ↦ exists_latticeProj_eq_of_cubeIndex_mem_image (hNK K₂) hx)]
  simp only [symmetrizedTerm]
  congr 1 <;> refine hE _ _ fun z hz μ ↦ ?_ <;>
    simp only [Pi.neg_apply, Pi.star_apply, hcell, hA z hz μ]

end Seam

section Flat

variable {ρ : ℝ} {L M : ℕ} [NeZero L] [NeZero M]

/-- **The determinant shifts of two level-`k` tori agree on flat polymers** (QED3.tex 31a47c5,
proof of thm:rgcov-step-comparison l.13225–13244: "the determinant integrals agree, as do their
four-term symmetrization and subtractions at `𝒞` or zero"), at every level `k`: for odd `L ∣ M`
with `M / L` odd, `4 L < M` and `3 M + L ≤ L M K_i`, every boundary character `α`, mass `m`,
charge `q`, margin `r ≥ 2` and connection domains, the scalar activities
`δE^det_k(X; 𝒜, 𝒞) = E^d_k(X, 𝒜 + 𝒞) - E^d_k(X, 𝒞)` of the level-`k` tori with `L K₁` and `L K₂`
cubes per side agree on flat polymers. The set `B` of `AgreeOnFlat` contains the cube
neighbourhood, so it gives the injectivity of the reductions there and the agreement of the links
(`chamberDeterminantTerm_eq_of_chamberLocalDeterminant_eq`, the seam removed); the seam-free terms
agree by `chamberLocalDeterminant_eq_of_cover`; the spreads come from flatness. At `k = 0` this is
`agreeOnFlat_determinantShift_chamberDeterminantTerm_zero`. -/
theorem agreeOnFlat_determinantShift_chamberDeterminantTerm (hL : Odd L) (hLM : L ∣ M)
    (hoddM : Odd (M / L)) (h4 : 4 * L < M) {K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂]
    (h3₁ : 3 * M + L ≤ L * (M * K₁)) (h3₂ : 3 * M + L ≤ L * (M * K₂)) (k : ℕ) (m q : ℝ)
    (α : Set.powersetCard (Fin 3) 1 → ℝ) {r : ℕ} (hr : 2 ≤ r) {s : Type*}
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K₁)))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K₁)))) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K₂)))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K₂)))) (Fin 3) → ℂ))} :
    AgreeOnFlat (L ^ k * M) r
      (fun X (ζ : dom₁) ↦ algebraMap ℂ (ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K₁))) (L ^ k * M) s ×ₗ Fin 2 → ℂ))
        (determinantShift (chamberDeterminantTerm ρ L M K₁ k m q α) X ζ.1))
      (fun X (ζ : dom₂) ↦ algebraMap ℂ (ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K₂))) (L ^ k * M) s ×ₗ Fin 2 → ℂ))
        (determinantShift (chamberDeterminantTerm ρ L M K₂ k m q α) X ζ.1)) := by
  refine agreeOnFlat_algebraMap_determinantShift (L ^ k * M) r
    fun X _ hfl B hB₁ hB₂ hBX A₁ A₂ hA ↦ ?_
  have hR : {z : Fin 3 → ℤ | ∃ y ∈ X, ∀ μ, |latticeCoarse (L ^ k * M) z μ - y μ| ≤ 1} ⊆
      (B : Set (Fin 3 → ℤ)) := fun z ⟨y, hy, hzy⟩ ↦ hBX z y hy hzy
  have hr' : (2 : ℤ) ≤ r := by exact_mod_cast hr
  exact chamberDeterminantTerm_eq_of_chamberLocalDeterminant_eq hL hLM hoddM h4 h3₁ h3₂ k m q α
    X (hB₁.mono hR) (hB₂.mono hR)
    (fun _ _ hC ↦ chamberLocalDeterminant_eq_of_cover hL hLM hoddM h4 h3₁ h3₂ k m q
      (fun c hc c' hc' ν ↦ by have := (hfl c hc c' hc' ν).1; linarith)
      (fun c hc c' hc' ν ↦ by have := (hfl c hc c' hc' ν).2; linarith) hC)
    fun z hz μ ↦ hA ⟨z, μ⟩ (Or.inl (hR hz))

/-- **Entry (D) of the step comparison at every level as a theorem** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13225–13244, at the cube side `M = L^m` of the flow): for odd `L ≥ 5`,
`m ≥ 2`, any two sides `K₁, K₂`, every level `k`, boundary character, mass, charge, margin `r ≥ 2`
and connection domains, the scalar level-`k` determinant shifts of the two tori agree on flat
polymers (`agreeOnFlat_determinantShift_chamberDeterminantTerm`: `L ∣ L^m`, `L^m / L = L^(m-1)`
odd, `4 L < L^2 ≤ L^m`, `3 L^m + L ≤ 5 L^m ≤ L L^m K`). At `k = j + 1`, the sides
`chamberFlowSide L m T K (j + 1)`, `chamberFlowSide L m S K (j + 1)`, the margin `14 (2L + 1)` and
the scaled connection domains this is the premise (D) of
`chamberFlowPairAgree_stepSuccOf_of_agreeOnFlat`. -/
theorem agreeOnFlat_determinantShift_chamberDeterminantTerm_pow (hL : Odd L) (h5 : 5 ≤ L)
    {m : ℕ} (hm : 2 ≤ m) {K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂] (k : ℕ) (mass q : ℝ)
    (α : Set.powersetCard (Fin 3) 1 → ℝ) {r : ℕ} (hr : 2 ≤ r) {s : Type*}
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * K₁)))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * K₁)))) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * K₂)))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * K₂)))) (Fin 3) → ℂ))} :
    AgreeOnFlat (L ^ k * L ^ m) r
      (fun X (ζ : dom₁) ↦ algebraMap ℂ (ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (L ^ m * K₁))) (L ^ k * L ^ m) s ×ₗ Fin 2 → ℂ))
        (determinantShift (chamberDeterminantTerm ρ L (L ^ m) K₁ k mass q α) X ζ.1))
      (fun X (ζ : dom₂) ↦ algebraMap ℂ (ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (L ^ m * K₂))) (L ^ k * L ^ m) s ×ₗ Fin 2 → ℂ))
        (determinantShift (chamberDeterminantTerm ρ L (L ^ m) K₂ k mass q α) X ζ.1)) := by
  have hL0 : 0 < L := NeZero.pos L
  have hdiv : L ^ m / L = L ^ (m - 1) := by
    have h := Nat.pow_div (show 1 ≤ m by omega) hL0
    rwa [pow_one] at h
  have hsq : L * L ≤ L ^ m := by
    rw [← sq]
    exact Nat.pow_le_pow_right hL0 hm
  have h4 : 4 * L < L ^ m := lt_of_lt_of_le (by nlinarith) hsq
  have h3 : ∀ K : ℕ, 0 < K → 3 * L ^ m + L ≤ L * (L ^ m * K) := fun K hK ↦ by
    have e1 : 5 * L ^ m ≤ L * L ^ m := Nat.mul_le_mul_right _ h5
    have e2 : L * L ^ m ≤ L * (L ^ m * K) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hK)
    have hLm : L ≤ L ^ m := Nat.le_self_pow (by omega) L
    omega
  exact agreeOnFlat_determinantShift_chamberDeterminantTerm hL (dvd_pow_self L (by omega))
    (by rw [hdiv]; exact hL.pow) h4 (h3 K₁ (NeZero.pos K₁)) (h3 K₂ (NeZero.pos K₂)) k mass q α hr

end Flat

end AbelianGauge
