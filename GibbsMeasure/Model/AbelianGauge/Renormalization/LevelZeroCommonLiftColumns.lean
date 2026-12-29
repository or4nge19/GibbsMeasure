/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCommonLiftSeamFree
public import GibbsMeasure.Model.AbelianGauge.PairMapSingle

/-!
# The column identity of `W_0^#` along the common lift

The column identity `hcol` of `levelZeroShift_copyLift_of_columns`
(`Renormalization/LevelZeroCommonLiftShift`), PROVED at the chamber data (QED3.tex 31a47c5, proof
of thm:rgcov-step-comparison l.13245–13288 at `k = 0`: "the same rows at `B_i(0)` identify
`W_k^#`"; l.13195: "first compare a connection pair with its global pullback"): the `L`-blocks,
the phases `e^{iqτ₁B}` of `P_L`, the antiperiodic seam `A_χ = seam (π / q)` and two connection
pairs whose lifts agree on the links meeting `B`.

* `levelZeroFluctuationField_apply_coverPairProj`,
  `barLevelZeroFluctuationField_apply_coverPairProj`: the Hölder column at a reduced covering pair
  (`holderQuotient_mul_apply`).
* `abs_latticeCoarse_site_sub_le_one_of_mem_pathLinks`: the six-path links of a short covering pair
  stay within one cube of its end point.
* `levelZeroFluctuationField_coverPairProj_eq`, `barLevelZeroFluctuationField_coverPairProj_eq`:
  the seam-free Hölder columns agree on two tori (`pairTransport_latticeProj_eq`,
  `torusSupDist_latticeProj`, `levelZeroDiagonal_mul_levelZeroCovariance_latticeProj_eq`).
* `injOn_latticeProj_twoNbhd`, `add_seam_add_sub_gradient_apply`: the seam is the gradient of
  `seamPotential` on the sites within two cubes of `Ỹ`.
* `mul_eq_mul_of_eq_mul_mul`: the sign algebra of the two gauges.
* `Extraction.copyLegMap_single_coverLegProj`, `Extraction.exists_coverLegProj_eq_of_isActivityLeg`:
  the signed generator map on the reduced covering legs; every admissible leg is one.
* `copySign_mul_levelZeroFluctuationField_coverLegProj`,
  `copySign_mul_barLevelZeroFluctuationField_coverLegProj`: the entries of the two columns.
* **`copySpinorMap_pairMap_levelZeroFluctuationField_chamber`**: `hcol` at the chamber data.

NARROWER THAN THE PRINT: the photon family only, at level zero. Nothing here is a claim about a
mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction OddCover Localization

/-! ### The Hölder columns at a reduced covering pair -/

/-- **The Hölder column of `W_0^#` at a reduced covering pair** (QED3.tex 31a47c5 l.11389–11393 at
`k = 0`): `(U_B(x, x') (H_0 Γ_0)(x', ·) - (H_0 Γ_0)(x, ·)) / d^α` at the reductions `x, x'` of the
two covering sites (`holderQuotient_mul_apply`). -/
theorem levelZeroFluctuationField_apply_coverPairProj {N K sc : ℕ} [NeZero N] [NeZero K]
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) {B₀ : Type*} [DecidableEq B₀]
    (β : (Fin 3 → ZMod N) → B₀) (ℓ : ℕ) [NeZero ℓ] (m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ)) (q α : ℝ) (L : ℕ)
    {B : Finset (Fin 3 → ℤ)} (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ)))
    (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (t : (Fin 3 → ZMod K) → ℂ)
    (e : ChamberSite N × s) (r : CoverPair B sc) (β' : s) :
    levelZeroFluctuationField (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L Bl t e
        (Sum.inr (coverPairProj hB r, β')) =
      (pairTransport q Bl (latticeProj N (r.1.1.1 : Fin 3 → ℤ))
          (latticeProj N (r.1.2.1 : Fin 3 → ℤ)) *
          levelZeroFluctuationField (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L Bl t e
            (Sum.inl ((latticeProj N (r.1.2.1 : Fin 3 → ℤ), r.1.2.2), β')) -
        levelZeroFluctuationField (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L Bl t e
          (Sum.inl ((latticeProj N (r.1.1.1 : Fin 3 → ℤ), r.1.1.2), β'))) /
        (((max (ZMod.torusSupDist (latticeProj N (r.1.1.1 : Fin 3 → ℤ))
          (latticeProj N (r.1.2.1 : Fin 3 → ℤ)) : ℝ) 1) ^ α : ℝ) : ℂ) :=
  holderQuotient_mul_apply (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
    (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
    (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1)
    (levelZeroDiagonal (n := 2) (N := N) (s := s) sc K L t *
      levelZeroCovariance γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc
        (expLinkC q fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q τ fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours t)
    (coverPairProj hB r, β') e

/-- **The Hölder column of `W̄_0^#` at a reduced covering pair**: `H_0` and the transport of
`-B`. -/
theorem barLevelZeroFluctuationField_apply_coverPairProj {N K sc : ℕ} [NeZero N] [NeZero K]
    {s : Type*} [DecidableEq s] [Fintype s] (q α : ℝ) (L : ℕ) {B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ)))
    (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (t : (Fin 3 → ZMod K) → ℂ)
    (e : ChamberSite N × s) (r : CoverPair B sc) (β' : s) :
    barLevelZeroFluctuationField (s := s) (sc := sc) q α L Bl t e
        (Sum.inr (coverPairProj hB r, β')) =
      (pairTransport q (-Bl) (latticeProj N (r.1.1.1 : Fin 3 → ℤ))
          (latticeProj N (r.1.2.1 : Fin 3 → ℤ)) *
          barLevelZeroFluctuationField (s := s) (sc := sc) q α L Bl t e
            (Sum.inl ((latticeProj N (r.1.2.1 : Fin 3 → ℤ), r.1.2.2), β')) -
        barLevelZeroFluctuationField (s := s) (sc := sc) q α L Bl t e
          (Sum.inl ((latticeProj N (r.1.1.1 : Fin 3 → ℤ), r.1.1.2), β'))) /
        (((max (ZMod.torusSupDist (latticeProj N (r.1.1.1 : Fin 3 → ℤ))
          (latticeProj N (r.1.2.1 : Fin 3 → ℤ)) : ℝ) 1) ^ α : ℝ) : ℂ) :=
  holderQuotient_mul_apply (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2)
    (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1) ^ α)
    (fun x ↦ pairTransport q (-Bl) x.1.1.1 x.1.2.1)
    (levelZeroDiagonal (n := 2) (N := N) (s := s) sc K L t) (coverPairProj hB r, β') e

/-- **An ordinary column of `W_0^#` at a site over an inactive cube vanishes** (`H_0` is
diagonal, `levelZeroDiagonal_apply_eq_zero`). -/
theorem levelZeroFluctuationField_apply_inl_eq_zero {N K sc : ℕ} [NeZero N] [NeZero K]
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) {B₀ : Type*} [DecidableEq B₀]
    (β : (Fin 3 → ZMod N) → B₀) (ℓ : ℕ) [NeZero ℓ] (m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ)) (q α : ℝ) (L : ℕ)
    (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) {t : (Fin 3 → ZMod K) → ℂ}
    {x : ChamberSite N × s} (hx : t (cubeIndex sc K x.1.1) = 0) (e : ChamberSite N × s) :
    levelZeroFluctuationField (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L Bl t e (Sum.inl x) = 0 := by
  simp only [levelZeroFluctuationField, evalMatrix_apply_inl, levelZeroDiagonal, diagonal_mul]
  rw [prod_eq_zero (cubeIndex_mem_levelZeroCubes sc K L _) hx, zero_mul]

/-- **An ordinary column of `W̄_0^#` at a site over an inactive cube vanishes.** -/
theorem barLevelZeroFluctuationField_apply_inl_eq_zero {N K sc : ℕ} [NeZero N] [NeZero K]
    {s : Type*} [DecidableEq s] [Fintype s] (q α : ℝ) (L : ℕ)
    (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) {t : (Fin 3 → ZMod K) → ℂ}
    {x : ChamberSite N × s} (hx : t (cubeIndex sc K x.1.1) = 0) (e : ChamberSite N × s) :
    barLevelZeroFluctuationField (s := s) (sc := sc) q α L Bl t e (Sum.inl x) = 0 :=
  levelZeroDiagonal_apply_eq_zero (cubeIndex_mem_levelZeroCubes sc K L _) hx e

/-- **The six-path links of a short covering pair stay within one cube of its end point**
(`exists_eq_of_mem_pathLinks_of_mem_contourFamily`: the links lie in the box of the offset). -/
theorem abs_latticeCoarse_site_sub_le_one_of_mem_pathLinks {M : ℕ} [NeZero M]
    {z₁ z₂ : Fin 3 → ℤ} (hd : ∀ μ, |z₁ μ - z₂ μ| ≤ M) {w : List (Fin 3 × Bool)}
    (hw : w ∈ contourFamily (z₂ - z₁)) {l : LatticeLink (Fin 3 → ℤ) (Fin 3)}
    (hl : l ∈ pathLinks (fun ν ↦ (Pi.single ν 1 : Fin 3 → ℤ)) z₁ w) (μ : Fin 3) :
    |latticeCoarse M l.site μ - latticeCoarse M z₂ μ| ≤ 1 := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  obtain ⟨c, hc, -, hsite⟩ := exists_eq_of_mem_pathLinks_of_mem_contourFamily hw hl
  have hsμ : l.site μ = z₁ μ + c μ := by
    rw [hsite]
    simp [Finset.sum_apply, Pi.single_apply]
  obtain ⟨hc1, hc2⟩ := hc μ
  simp only [Pi.sub_apply] at hc1 hc2
  obtain ⟨hd1, hd2⟩ := abs_le.1 (hd μ)
  have hdiff : |l.site μ - z₂ μ| ≤ ((M : ℕ) : ℤ) := by
    rw [hsμ, abs_le]
    rcases le_total 0 (z₂ μ - z₁ μ) with h0 | h0
    · rw [min_eq_left h0] at hc1
      rw [max_eq_right h0] at hc2
      constructor <;> linarith
    · rw [min_eq_right h0] at hc1
      rw [max_eq_left h0] at hc2
      constructor <;> linarith
  have h1 := LatticeGauge.LargeField.abs_ediv_sub_ediv_le hM hdiff
  have h2 : (M + M - 1) / M = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [h2, Nat.cast_one] at h1
  exact h1

/-! ### The seam-free columns on two tori -/

/-- **The seam-free Hölder columns of `W_0^#` agree on two tori** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13258–13266, "the finite pair rows give the same pair fields", at
`k = 0`): on two tori `N_i = M K_i` with the hypotheses of
`OddCover.levelZeroDiagonal_mul_levelZeroCovariance_latticeProj_eq`, for connections `F_i` whose
lifts agree on the links based within one cube of `Ỹ`, at a row `z ∈ B` and a covering pair over
`B`, the columns agree: the two rows of `H_0 Γ_0` agree, the sup distances agree
(`torusSupDist_latticeProj`), and when the second row is not zero the second site is over `P` and
the transports agree on the six-path links (`pairTransport_latticeProj_eq`). -/
theorem levelZeroFluctuationField_coverPairProj_eq {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {ℓ M K₁ K₂ N₁ N₂ L : ℕ} [NeZero ℓ]
    [NeZero M] [NeZero K₁] [NeZero K₂] [NeZero N₁] [NeZero N₂] (hN₁ : M * K₁ = N₁)
    (hN₂ : M * K₂ = N₂) (hN : N₁ ∣ N₂) (hK : K₁ ∣ K₂) (hLM : 4 * L + 1 ≤ M) (hK₁ : K₁ ≠ 1)
    (hℓ : Odd ℓ) (hdvd : ℓ ∣ M) (hodd : Odd (M / ℓ)) (hsc : 4 * ℓ < M) (hN3₁ : 3 * M + ℓ ≤ N₁)
    (hN3₂ : 3 * M + ℓ ≤ N₂) {B₁ B₂ : Type*} [DecidableEq B₁] [DecidableEq B₂]
    {β₁ : (Fin 3 → ZMod N₁) → B₁} {β₂ : (Fin 3 → ZMod N₂) → B₂} (hβ₁ : IsTorusBlocks ℓ β₁)
    (hβ₂ : IsTorusBlocks ℓ β₂) (m : ℝ) (Γ : Matrix s s ℂ) (bL q α : ℝ)
    {Yt B P : Finset (Fin 3 → ℤ)} (hPY : P ⊆ Yt)
    (hP₁ : ∀ c ∈ P, ∀ c' ∈ P, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hP₂ : ∀ c ∈ P, ∀ c' ∈ P, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    (hP : ∀ p ∈ P, ∀ p' ∈ P, ∀ y : Fin 3 → ℤ, (∀ μ, |y μ - p μ| ≤ 1) →
      latticeProj K₁ y = latticeProj K₁ p' → y = p')
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B)
    {F₁ : LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ}
    {F₂ : LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ}
    (hF : ∀ z : Fin 3 → ℤ, (∃ y ∈ Yt, ∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → ∀ μ,
      F₁ ⟨latticeProj N₁ z, μ⟩ = F₂ ⟨latticeProj N₂ z, μ⟩)
    {t₁ : (Fin 3 → ZMod K₁) → ℂ} {t₂ : (Fin 3 → ZMod K₂) → ℂ}
    (ht₁ : ∀ a, a ∉ P.image (latticeProj K₁) → t₁ a = 0)
    (ht₂ : ∀ a, a ∉ P.image (latticeProj K₂) → t₂ a = 0)
    (ht : ∀ p ∈ P, t₁ (latticeProj K₁ p) = t₂ (latticeProj K₂ p)) {z : Fin 3 → ℤ} (hz : z ∈ B)
    (g' : SignedPerm (Fin 3)) (b' : s) (r : CoverPair B M) (β' : s) :
    levelZeroFluctuationField (sc := M) γ w ρ (ZMod.torusCast N₂) β₂ ℓ m Γ bL
        (nestedPhaseMap (ZMod.torusCast N₂) ℓ 1 ZMod.torusLift) q α L F₂ t₂
        ((latticeProj N₂ z, g'), b')
        (Sum.inr (coverPairProj (injOn_latticeProj_of_dvd hN hB) r, β')) =
      levelZeroFluctuationField (sc := M) γ w ρ (ZMod.torusCast N₁) β₁ ℓ m Γ bL
        (nestedPhaseMap (ZMod.torusCast N₁) ℓ 1 ZMod.torusLift) q α L F₁ t₁
        ((latticeProj N₁ z, g'), b') (Sum.inr (coverPairProj hB r, β')) := by
  have hC : ∀ z : Fin 3 → ℤ, (∃ c ∈ P, ∀ μ, |latticeCoarse M z μ - c μ| ≤ 1) → ∀ μ,
      (fun c ↦ F₁ (LatticeLink.equivCubicalCell.symm c)) (linkEquiv (latticeProj N₁ z, μ)) =
        (fun c ↦ F₂ (LatticeLink.equivCubicalCell.symm c)) (linkEquiv (latticeProj N₂ z, μ)) := by
    rintro z ⟨c, hc, hzc⟩ μ
    simp only [LatticeLink.equivCubicalCell_symm_linkEquiv]
    exact hF z ⟨c, hPY hc, hzc⟩ μ
  have hHG : ∀ a ∈ B, ∀ (g : SignedPerm (Fin 3)) (b : s),
      levelZeroFluctuationField (sc := M) γ w ρ (ZMod.torusCast N₂) β₂ ℓ m Γ bL
        (nestedPhaseMap (ZMod.torusCast N₂) ℓ 1 ZMod.torusLift) q α L F₂ t₂
        ((latticeProj N₂ z, g'), b') (Sum.inl ((latticeProj N₂ a, g), b)) =
      levelZeroFluctuationField (sc := M) γ w ρ (ZMod.torusCast N₁) β₁ ℓ m Γ bL
        (nestedPhaseMap (ZMod.torusCast N₁) ℓ 1 ZMod.torusLift) q α L F₁ t₁
        ((latticeProj N₁ z, g'), b') (Sum.inl ((latticeProj N₁ a, g), b)) :=
    fun a ha g b ↦ levelZeroDiagonal_mul_levelZeroCovariance_latticeProj_eq γ w ρ hN₁ hN₂ hN hK
      hLM hK₁ hℓ hdvd hodd hsc hN3₁ hN3₂ hβ₁ hβ₂ (m + ρ / 2 * ∑ i, w i) Γ bL q hPY hP₁ hP₂ hP hB
      hBY hC ht₁ ht₂ ht ha hz g g' b b'
  have hM : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hlt : ∀ {Nᵢ : ℕ}, 3 * M + ℓ ≤ Nᵢ → ∀ μ,
      2 * |(r.1.1.1 : Fin 3 → ℤ) μ - (r.1.2.1 : Fin 3 → ℤ) μ| < Nᵢ := fun hN3 μ ↦ by
    have h1 := r.2.2 μ
    have h2 : ((3 * M + ℓ : ℕ) : ℤ) ≤ _ := Int.ofNat_le.2 hN3
    push_cast at h2
    have h3 : (0 : ℤ) ≤ ℓ := Int.natCast_nonneg ℓ
    linarith
  have hlt' : ∀ {Nᵢ : ℕ}, 3 * M + ℓ ≤ Nᵢ → ∀ μ,
      2 * |(r.1.2.1 : Fin 3 → ℤ) μ - (r.1.1.1 : Fin 3 → ℤ) μ| < Nᵢ := fun hN3 μ ↦ by
    rw [abs_sub_comm]
    exact hlt hN3 μ
  have hD : (ZMod.torusSupDist (latticeProj N₂ (r.1.1.1 : Fin 3 → ℤ))
      (latticeProj N₂ (r.1.2.1 : Fin 3 → ℤ)) : ℝ) =
      ZMod.torusSupDist (latticeProj N₁ (r.1.1.1 : Fin 3 → ℤ))
        (latticeProj N₁ (r.1.2.1 : Fin 3 → ℤ)) :=
    (torusSupDist_latticeProj (hlt hN3₂)).trans (torusSupDist_latticeProj (hlt hN3₁)).symm
  rw [levelZeroFluctuationField_apply_coverPairProj, levelZeroFluctuationField_apply_coverPairProj,
    hHG _ r.1.1.1.2 r.1.1.2 β', hHG _ r.1.2.1.2 r.1.2.2 β', hD]
  by_cases h2P : latticeCoarse M (r.1.2.1 : Fin 3 → ℤ) ∈ P
  · rw [pairTransport_latticeProj_eq q (hlt' hN3₂) (hlt' hN3₁) fun w hw l hl ↦
      (hF l.site ⟨_, hPY h2P, abs_latticeCoarse_site_sub_le_one_of_mem_pathLinks (r.2.2) hw hl⟩
        l.dir).symm]
  · have h0 := cubeIndex_latticeProj_notMem_image hN₁ hN₂ hK hPY hB hBY r.1.2.1.2 h2P
    rw [levelZeroFluctuationField_apply_inl_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (x := ((latticeProj N₁ (r.1.2.1 : Fin 3 → ℤ), r.1.2.2), β')) (ht₁ _ h0.1)]
    simp only [mul_zero]

/-- **The seam-free Hölder columns of `W̄_0^#` agree on two tori**: the rows of `H_0`
(`OddCover.levelZeroDiagonal_latticeProj_eq`), the sup distances and the transports of `-F_i`. -/
theorem barLevelZeroFluctuationField_coverPairProj_eq {s : Type*} [DecidableEq s] [Fintype s]
    {M K₁ K₂ N₁ N₂ L : ℕ} [NeZero M] [NeZero K₁] [NeZero K₂] [NeZero N₁] [NeZero N₂]
    (hN₁ : M * K₁ = N₁) (hN₂ : M * K₂ = N₂) (hN : N₁ ∣ N₂) (hK : K₁ ∣ K₂) (hLM : 4 * L + 1 ≤ M)
    (hK₁ : K₁ ≠ 1) (h2₁ : 2 * M < N₁) (h2₂ : 2 * M < N₂) (q α : ℝ)
    {Yt B P : Finset (Fin 3 → ℤ)} (hPY : P ⊆ Yt)
    (hP : ∀ p ∈ P, ∀ p' ∈ P, ∀ y : Fin 3 → ℤ, (∀ μ, |y μ - p μ| ≤ 1) →
      latticeProj K₁ y = latticeProj K₁ p' → y = p')
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B)
    {F₁ : LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ}
    {F₂ : LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ}
    (hF : ∀ z : Fin 3 → ℤ, (∃ y ∈ Yt, ∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → ∀ μ,
      F₁ ⟨latticeProj N₁ z, μ⟩ = F₂ ⟨latticeProj N₂ z, μ⟩)
    {t₁ : (Fin 3 → ZMod K₁) → ℂ} {t₂ : (Fin 3 → ZMod K₂) → ℂ}
    (ht₁ : ∀ a, a ∉ P.image (latticeProj K₁) → t₁ a = 0)
    (ht₂ : ∀ a, a ∉ P.image (latticeProj K₂) → t₂ a = 0)
    (ht : ∀ p ∈ P, t₁ (latticeProj K₁ p) = t₂ (latticeProj K₂ p)) {z : Fin 3 → ℤ} (hz : z ∈ B)
    (g' : SignedPerm (Fin 3)) (b' : s) (r : CoverPair B M) (β' : s) :
    barLevelZeroFluctuationField (s := s) (sc := M) q α L F₂ t₂ ((latticeProj N₂ z, g'), b')
        (Sum.inr (coverPairProj (injOn_latticeProj_of_dvd hN hB) r, β')) =
      barLevelZeroFluctuationField (s := s) (sc := M) q α L F₁ t₁ ((latticeProj N₁ z, g'), b')
        (Sum.inr (coverPairProj hB r, β')) := by
  have hH : ∀ a ∈ B, ∀ (g : SignedPerm (Fin 3)) (b : s),
      barLevelZeroFluctuationField (s := s) (sc := M) q α L F₂ t₂ ((latticeProj N₂ z, g'), b')
        (Sum.inl ((latticeProj N₂ a, g), b)) =
      barLevelZeroFluctuationField (s := s) (sc := M) q α L F₁ t₁ ((latticeProj N₁ z, g'), b')
        (Sum.inl ((latticeProj N₁ a, g), b)) :=
    fun a ha g b ↦ levelZeroDiagonal_latticeProj_eq hN₁ hN₂ hN hK hLM hK₁ hPY hP hB hBY ht₁ ht₂
      ht ha hz g g' b b'
  have hlt : ∀ {Nᵢ : ℕ}, 2 * M < Nᵢ → ∀ μ,
      2 * |(r.1.1.1 : Fin 3 → ℤ) μ - (r.1.2.1 : Fin 3 → ℤ) μ| < Nᵢ := fun h2 μ ↦ by
    have h1 := r.2.2 μ
    have h2' : ((2 * M : ℕ) : ℤ) < _ := Int.ofNat_lt.2 h2
    push_cast at h2'
    linarith
  have hlt' : ∀ {Nᵢ : ℕ}, 2 * M < Nᵢ → ∀ μ,
      2 * |(r.1.2.1 : Fin 3 → ℤ) μ - (r.1.1.1 : Fin 3 → ℤ) μ| < Nᵢ := fun h2 μ ↦ by
    rw [abs_sub_comm]
    exact hlt h2 μ
  have hD : (ZMod.torusSupDist (latticeProj N₂ (r.1.1.1 : Fin 3 → ℤ))
      (latticeProj N₂ (r.1.2.1 : Fin 3 → ℤ)) : ℝ) =
      ZMod.torusSupDist (latticeProj N₁ (r.1.1.1 : Fin 3 → ℤ))
        (latticeProj N₁ (r.1.2.1 : Fin 3 → ℤ)) :=
    (torusSupDist_latticeProj (hlt h2₂)).trans (torusSupDist_latticeProj (hlt h2₁)).symm
  rw [barLevelZeroFluctuationField_apply_coverPairProj,
    barLevelZeroFluctuationField_apply_coverPairProj, hH _ r.1.1.1.2 r.1.1.2 β',
    hH _ r.1.2.1.2 r.1.2.2 β', hD]
  by_cases h2P : latticeCoarse M (r.1.2.1 : Fin 3 → ℤ) ∈ P
  · rw [pairTransport_latticeProj_eq q (B₁ := -F₂) (B₂ := -F₁) (hlt' h2₂) (hlt' h2₁)
      fun w hw l hl ↦ congrArg (fun x ↦ -x) (hF l.site ⟨_, hPY h2P,
        abs_latticeCoarse_site_sub_le_one_of_mem_pathLinks (r.2.2) hw hl⟩ l.dir).symm]
  · have h0 := cubeIndex_latticeProj_notMem_image hN₁ hN₂ hK hPY hB hBY r.1.2.1.2 h2P
    rw [barLevelZeroFluctuationField_apply_inl_eq_zero _ _ _ _
      (x := ((latticeProj N₁ (r.1.2.1 : Fin 3 → ℤ), r.1.2.2), β')) (ht₁ _ h0.1)]
    simp only [mul_zero]

/-- **The seam-free ordinary columns of `W_0^#` agree on two tori**: the rows of `H_0 Γ_0` at the
reductions of a site of `B`
(`OddCover.levelZeroDiagonal_mul_levelZeroCovariance_latticeProj_eq`). -/
theorem levelZeroFluctuationField_inl_latticeProj_eq {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {ℓ M K₁ K₂ N₁ N₂ L : ℕ} [NeZero ℓ]
    [NeZero M] [NeZero K₁] [NeZero K₂] [NeZero N₁] [NeZero N₂] (hN₁ : M * K₁ = N₁)
    (hN₂ : M * K₂ = N₂) (hN : N₁ ∣ N₂) (hK : K₁ ∣ K₂) (hLM : 4 * L + 1 ≤ M) (hK₁ : K₁ ≠ 1)
    (hℓ : Odd ℓ) (hdvd : ℓ ∣ M) (hodd : Odd (M / ℓ)) (hsc : 4 * ℓ < M) (hN3₁ : 3 * M + ℓ ≤ N₁)
    (hN3₂ : 3 * M + ℓ ≤ N₂) {B₁ B₂ : Type*} [DecidableEq B₁] [DecidableEq B₂]
    {β₁ : (Fin 3 → ZMod N₁) → B₁} {β₂ : (Fin 3 → ZMod N₂) → B₂} (hβ₁ : IsTorusBlocks ℓ β₁)
    (hβ₂ : IsTorusBlocks ℓ β₂) (m : ℝ) (Γ : Matrix s s ℂ) (bL q α : ℝ)
    {Yt B P : Finset (Fin 3 → ℤ)} (hPY : P ⊆ Yt)
    (hP₁ : ∀ c ∈ P, ∀ c' ∈ P, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hP₂ : ∀ c ∈ P, ∀ c' ∈ P, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    (hP : ∀ p ∈ P, ∀ p' ∈ P, ∀ y : Fin 3 → ℤ, (∀ μ, |y μ - p μ| ≤ 1) →
      latticeProj K₁ y = latticeProj K₁ p' → y = p')
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B)
    {F₁ : LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ}
    {F₂ : LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ}
    (hF : ∀ z : Fin 3 → ℤ, (∃ y ∈ Yt, ∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → ∀ μ,
      F₁ ⟨latticeProj N₁ z, μ⟩ = F₂ ⟨latticeProj N₂ z, μ⟩)
    {t₁ : (Fin 3 → ZMod K₁) → ℂ} {t₂ : (Fin 3 → ZMod K₂) → ℂ}
    (ht₁ : ∀ a, a ∉ P.image (latticeProj K₁) → t₁ a = 0)
    (ht₂ : ∀ a, a ∉ P.image (latticeProj K₂) → t₂ a = 0)
    (ht : ∀ p ∈ P, t₁ (latticeProj K₁ p) = t₂ (latticeProj K₂ p)) {z a : Fin 3 → ℤ}
    (hz : z ∈ B) (ha : a ∈ B) (g g' : SignedPerm (Fin 3)) (b b' : s) :
    levelZeroFluctuationField (sc := M) γ w ρ (ZMod.torusCast N₂) β₂ ℓ m Γ bL
        (nestedPhaseMap (ZMod.torusCast N₂) ℓ 1 ZMod.torusLift) q α L F₂ t₂
        ((latticeProj N₂ z, g'), b') (Sum.inl ((latticeProj N₂ a, g), b)) =
      levelZeroFluctuationField (sc := M) γ w ρ (ZMod.torusCast N₁) β₁ ℓ m Γ bL
        (nestedPhaseMap (ZMod.torusCast N₁) ℓ 1 ZMod.torusLift) q α L F₁ t₁
        ((latticeProj N₁ z, g'), b') (Sum.inl ((latticeProj N₁ a, g), b)) := by
  have hC : ∀ z : Fin 3 → ℤ, (∃ c ∈ P, ∀ μ, |latticeCoarse M z μ - c μ| ≤ 1) → ∀ μ,
      (fun c ↦ F₁ (LatticeLink.equivCubicalCell.symm c)) (linkEquiv (latticeProj N₁ z, μ)) =
        (fun c ↦ F₂ (LatticeLink.equivCubicalCell.symm c)) (linkEquiv (latticeProj N₂ z, μ)) := by
    rintro z ⟨c, hc, hzc⟩ μ
    simp only [LatticeLink.equivCubicalCell_symm_linkEquiv]
    exact hF z ⟨c, hPY hc, hzc⟩ μ
  exact levelZeroDiagonal_mul_levelZeroCovariance_latticeProj_eq γ w ρ hN₁ hN₂ hN hK hLM hK₁ hℓ
    hdvd hodd hsc hN3₁ hN3₂ hβ₁ hβ₂ (m + ρ / 2 * ∑ i, w i) Γ bL q hPY hP₁ hP₂ hP hB hBY hC ht₁ ht₂
    ht ha hz g g' b b'

/-! ### The seam as a gradient on the sites within two cubes of `Ỹ` -/

/-- **The sites within two cubes of an admissible covering set reduce injectively** (QED3.tex
31a47c5 l.13060–13068, the margin `2L + 1` of a flat polymer): if the spans of `Ỹ` leave the margin
`2L + 1` below `L K` cubes of side `M` and `2 ≤ L`, the reduction to `(ℤ/L^0 L M K)³` is injective
on the sites over the cubes within two of `Ỹ`. -/
theorem injOn_latticeProj_twoNbhd {L M K : ℕ} [NeZero M] (hL : 2 ≤ L) {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K : ℕ) : ℤ)) :
    Set.InjOn (latticeProj (L ^ 0 * (L * (M * K))))
      {z : Fin 3 → ℤ | ∃ y ∈ Yt, ∀ μ, |latticeCoarse M z μ - y μ| ≤ 2} := by
  refine injOn_latticeProj_of_abs_sub_lt fun z hz z' hz' μ ↦ ?_
  obtain ⟨y, hy, hzy⟩ := hz
  obtain ⟨y', hy', hzy'⟩ := hz'
  have h1 := abs_sub_add_one_le_of_latticeCoarse (L := M) (z := z) (z' := z') μ
  have h2 := hadm y hy y' hy' μ
  have h3 := hadm y' hy' y hy μ
  push_cast at h2 h3
  obtain ⟨ha1, ha2⟩ := abs_le.1 (hzy μ)
  obtain ⟨hb1, hb2⟩ := abs_le.1 (hzy' μ)
  have hM : (0 : ℤ) ≤ M := Int.natCast_nonneg M
  have hL' : (2 : ℤ) ≤ L := by exact_mod_cast hL
  have hc : |latticeCoarse M z μ - latticeCoarse M z' μ| ≤ (L : ℤ) * K - 2 * L + 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hprod := mul_le_mul_of_nonneg_left hc hM
  have e2 : (M : ℤ) ≤ M * (2 * L - 3) := le_mul_of_one_le_right hM (by linarith)
  have hgoal : ((L ^ 0 * (L * (M * K)) : ℕ) : ℤ) = (M : ℤ) * (L * K) := by push_cast; ring
  rw [hgoal]
  have e1 : (M : ℤ) * (L * K - 2 * L + 2) + M = M * (L * K) - M * (2 * L - 3) := by ring
  linarith

/-- **On a link with both end points in `R` the seam cancels against the gradient of the seam
potential**: `(𝒜 + A_χ + 𝒞 - ∇Λ)(pr z, μ) = 𝒜(pr z, μ) + 𝒞(pr z, μ)`
(`seam_equivCubicalCell_eq_gradient_seamPotential`). -/
theorem add_seam_add_sub_gradient_apply {N : ℕ} [NeZero N] {R : Set (Fin 3 → ℤ)}
    (hR : Set.InjOn (latticeProj N) R) (α : Set.powersetCard (Fin 3) 1 → ℝ)
    (𝒜 𝒞 : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) {z : Fin 3 → ℤ} (hz : z ∈ R) (μ : Fin 3)
    (hzμ : z + Pi.single μ 1 ∈ R) :
    (𝒜 + (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ N) α (LatticeLink.equivCubicalCell l) :
        ℝ) : ℂ)) + 𝒞 - fun l ↦ (gradient (Pi.single · 1) (seamPotential N R α) l : ℂ))
        ⟨latticeProj N z, μ⟩ = 𝒜 ⟨latticeProj N z, μ⟩ + 𝒞 ⟨latticeProj N z, μ⟩ := by
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [seam_equivCubicalCell_eq_gradient_seamPotential hR α hz μ hzμ]
  ring

/-- **The flat-polymer spreads of a subset of an admissible covering set**: the spread bounds of
`levelZeroCovariance_latticeProj_eq_of_cover` on both tori and the separation of the cubes within
one of `P` from the other cubes of `P` (`OddCover.eq_of_latticeProj_eq_of_abs_sub_lt`). -/
theorem spread_of_admissible {L K' K'' : ℕ} [NeZero K''] (h : K' ∣ K'') [NeZero L]
    {Yt P : Finset (Fin 3 → ℤ)} (hPY : P ⊆ Yt)
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ)) :
    (∀ c ∈ P, ∀ c' ∈ P, ∀ ν, |c ν - c' ν| + 2 ≤ ((L * K' : ℕ) : ℤ)) ∧
      (∀ c ∈ P, ∀ c' ∈ P, ∀ ν, |c ν - c' ν| + 2 ≤ ((L * K'' : ℕ) : ℤ)) ∧
      ∀ p ∈ P, ∀ p' ∈ P, ∀ y : Fin 3 → ℤ, (∀ μ, |y μ - p μ| ≤ 1) →
        latticeProj (L * K') y = latticeProj (L * K') p' → y = p' := by
  have hsp : ∀ c ∈ P, ∀ c' ∈ P, ∀ ν, |c ν - c' ν| + 2 ≤ ((L * K' : ℕ) : ℤ) :=
    fun c hc c' hc' ν ↦ by
      have h2 := hadm c (hPY hc) c' (hPY hc') ν
      have h3 := hadm c' (hPY hc') c (hPY hc) ν
      push_cast at h2 h3 ⊢
      have hL : (0 : ℤ) ≤ L := Int.natCast_nonneg L
      rw [← le_sub_iff_add_le, abs_le]
      constructor <;> linarith
  have hKK : ((L * K' : ℕ) : ℤ) ≤ ((L * K'' : ℕ) : ℤ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (mul_dvd_mul_left L h)
  refine ⟨hsp, fun c hc c' hc' ν ↦ (hsp c hc c' hc' ν).trans hKK, fun p hp p' hp' y hy he ↦ ?_⟩
  refine eq_of_latticeProj_eq_of_abs_sub_lt (fun μ ↦ ?_) he
  have h1 := abs_sub_le (y μ) (p μ) (p' μ)
  have h2 := hsp p hp p' hp' μ
  have h3 := hy μ
  push_cast at h2 ⊢
  linarith

/-- **The sign algebra of the two gauges**: if `E₂ = E₁`, `E_i = c_i a_i d_i` with nonzero
`c_i, d_i`, and, when `E₁ ≠ 0`, `c_i = x_i`, `d_i = y_i` with `x₂² = y₁² = 1`, then
`x₁ x₂ a₁ = y₁ y₂ a₂`. -/
theorem mul_eq_mul_of_eq_mul_mul {E₁ E₂ a b c₁ c₂ d₁ d₂ x₁ x₂ y₁ y₂ : ℂ} (hE : E₂ = E₁)
    (h₁ : E₁ = c₁ * a * d₁) (h₂ : E₂ = c₂ * b * d₂) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hσ : E₁ ≠ 0 → c₁ = x₁ ∧ c₂ = x₂ ∧ d₁ = y₁ ∧ d₂ = y₂)
    (hx₂ : x₂ * x₂ = 1) (hy₁ : y₁ * y₁ = 1) : x₁ * x₂ * a = y₁ * y₂ * b := by
  by_cases h0 : E₁ = 0
  · have ha : a = 0 := by
      have h := h₁.symm.trans h0
      rcases mul_eq_zero.1 h with h | h
      · exact (mul_eq_zero.1 h).resolve_left hc₁
      · exact absurd h hd₁
    have hb : b = 0 := by
      have h := h₂.symm.trans (hE.trans h0)
      rcases mul_eq_zero.1 h with h | h
      · exact (mul_eq_zero.1 h).resolve_left hc₂
      · exact absurd h hd₂
    rw [ha, hb, mul_zero, mul_zero]
  · obtain ⟨e1, e2, e3, e4⟩ := hσ h0
    rw [e1, e3] at h₁
    rw [e2, e4] at h₂
    linear_combination (-(x₂ * y₁)) * h₁ + x₂ * y₁ * (hE.symm.trans h₂) - x₁ * x₂ * a * hy₁ +
      y₁ * y₂ * b * hx₂

namespace Extraction

/-! ### The signed generator map on the reduced covering legs -/

/-- **The reduction of a reduced covering leg of the top torus is the reduced covering leg of the
smaller torus** (the pullback of `copyLegMap`). -/
theorem reduce_coverLegProj {N₁ N₂ sc : ℕ} [NeZero N₁] [NeZero N₂] (hN : N₁ ∣ N₂)
    {B : Finset (Fin 3 → ℤ)} (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ))) {s : Type*}
    (lg : CoverLeg B sc s) :
    Sum.map (fun a : ChamberSite N₂ × s ↦ ((torusReduce (Fin 3) hN a.1.1, a.1.2), a.2))
        (fun p : HolderPair N₂ sc × s ↦
          (HolderPair.ofSites (sc := sc) (torusReduce (Fin 3) hN p.1.1.1.1, p.1.1.1.2)
            (torusReduce (Fin 3) hN p.1.1.2.1, p.1.1.2.2), p.2))
        (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg) = coverLegProj hB lg := by
  rcases lg with ⟨v, β'⟩ | ⟨r, β'⟩
  · change Sum.inl ((torusReduce (Fin 3) hN (latticeProj N₂ (v.1 : Fin 3 → ℤ)), v.2), β') =
      Sum.inl ((latticeProj N₁ (v.1 : Fin 3 → ℤ), v.2), β')
    rw [torusReduce_latticeProj hN]
  · change Sum.inr (HolderPair.ofSites (sc := sc)
        (torusReduce (Fin 3) hN (latticeProj N₂ (r.1.1.1 : Fin 3 → ℤ)), r.1.1.2)
        (torusReduce (Fin 3) hN (latticeProj N₂ (r.1.2.1 : Fin 3 → ℤ)), r.1.2.2), β') =
      Sum.inr (coverPairProj hB r, β')
    rw [torusReduce_latticeProj hN, torusReduce_latticeProj hN]
    exact congrArg (fun x ↦ Sum.inr (x, β')) (Subtype.ext (HolderPair.ofSites_of_ne
      ((coverSiteProj_injective hB).ne r.2.1) (torusSupDist_latticeProj_le r.2.2)))

/-- **The signed generator map on a reduced covering leg** ([CV1, Proposition 5.1]): the generator
of the reduction to the smaller torus of a covering leg over `B` goes to the antiperiodic sign
`copySign` of its first site times the generator of its reduction to the top torus (the lift with
nonzero sign is unique: the first site by the injectivity on `B`, the second of a pair by the sup
distance, `2 s_c < N₁`). -/
theorem copyLegMap_single_coverLegProj {N₁ N₂ sc : ℕ} [NeZero N₁] [NeZero N₂] (hN : N₁ ∣ N₂)
    {B : Finset (Fin 3 → ℤ)} (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ))) {s : Type*}
    [LinearOrder (ActivityLeg N₁ sc s)] [LinearOrder (ActivityLeg N₂ sc s)] (h2 : 2 * sc < N₁)
    (lg : CoverLeg B sc s) (b : Fin 2) :
    copyLegMap hN B sc s (Pi.single (toLex (coverLegProj hB lg, b)) 1) =
      copySign N₁ N₂ B (legSite (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg)) •
        Pi.single (toLex (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg, b)) 1 := by
  refine LinearMap.mulLeft_comp_funLeft_single _ _ ?_ ?_ fun j' hj' hρ ↦ ?_
  · simpa only [ofLex_toLex] using congrArg (fun x ↦ toLex (x, b)) (reduce_coverLegProj hN hB lg)
  · rcases lg with ⟨v, β'⟩ | ⟨r, β'⟩ <;> rfl
  · obtain ⟨⟨x', b''⟩, rfl⟩ := toLex.surjective j'
    simp only [ofLex_toLex, toLex_inj, Prod.mk.injEq] at hj' hρ ⊢
    obtain ⟨hx', rfl⟩ := hρ
    refine ⟨?_, rfl⟩
    rw [← reduce_coverLegProj hN hB lg] at hx'
    rcases lg with ⟨v, β'⟩ | ⟨r, β'⟩ <;> rcases x' with ⟨⟨y, l⟩, β''⟩ | ⟨p, β''⟩
    · change Sum.inl ((torusReduce (Fin 3) hN y, l), β'') =
        Sum.inl ((torusReduce (Fin 3) hN (latticeProj N₂ (v.1 : Fin 3 → ℤ)), v.2), β') at hx'
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hx'
      obtain ⟨⟨hy, rfl⟩, rfl⟩ := hx'
      have hmem : y ∈ B.image (latticeProj N₂) := mem_of_copySign_ne_zero hj'
      have hy' : y = latticeProj N₂ (v.1 : Fin 3 → ℤ) := by
        rw [eq_copyLift_of_mem hN hB hmem, hy, torusReduce_latticeProj hN,
          copyLift_latticeProj hN hB v.1.2]
      rw [hy']
      rfl
    · exact absurd hx' (by simp [coverLegProj])
    · exact absurd hx' (by simp [coverLegProj])
    · change Sum.inr (HolderPair.ofSites (sc := sc) (torusReduce (Fin 3) hN p.1.1.1, p.1.1.2)
          (torusReduce (Fin 3) hN p.1.2.1, p.1.2.2), β'') =
        Sum.inr (HolderPair.ofSites (sc := sc)
          (torusReduce (Fin 3) hN (latticeProj N₂ (r.1.1.1 : Fin 3 → ℤ)), r.1.1.2)
          (torusReduce (Fin 3) hN (latticeProj N₂ (r.1.2.1 : Fin 3 → ℤ)), r.1.2.2), β') at hx'
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hx'
      obtain ⟨hq, rfl⟩ := hx'
      rw [torusReduce_latticeProj hN, torusReduce_latticeProj hN] at hq
      have hmem : p.1.1.1 ∈ B.image (latticeProj N₂) := mem_of_copySign_ne_zero hj'
      have hd : ZMod.torusSupDist p.1.1.1 p.1.2.1 ≤ sc := p.2.2
      have hd₁ : ZMod.torusSupDist (torusReduce (Fin 3) hN p.1.1.1)
          (torusReduce (Fin 3) hN p.1.2.1) ≤ sc :=
        (ZMod.torusSupDist_castHom_le hN p.1.1.1 p.1.2.1).trans hd
      have hne : ((torusReduce (Fin 3) hN p.1.1.1, p.1.1.2) : ChamberSite N₁) ≠
          (torusReduce (Fin 3) hN p.1.2.1, p.1.2.2) := by
        intro he
        have hf := congrArg Prod.fst he
        have hs := congrArg Prod.snd he
        have he1 : p.1.1.1 = p.1.2.1 :=
          ZMod.eq_of_torusSupDist_lt_of_castHom_eq hN (hd.trans_lt (by omega))
            fun μ ↦ congrFun hf μ
        exact p.2.1 (Prod.ext he1 hs)
      have hne' : ((latticeProj N₁ (r.1.1.1 : Fin 3 → ℤ), r.1.1.2) : ChamberSite N₁) ≠
          (latticeProj N₁ (r.1.2.1 : Fin 3 → ℤ), r.1.2.2) := (coverSiteProj_injective hB).ne r.2.1
      have hq1 := congrArg Subtype.val hq
      rw [HolderPair.ofSites_of_ne hne hd₁,
        HolderPair.ofSites_of_ne hne' (torusSupDist_latticeProj_le r.2.2)] at hq1
      simp only [Prod.mk.injEq] at hq1
      obtain ⟨⟨hf1, hf2⟩, hs1, hs2⟩ := hq1
      have hfst : p.1.1.1 = latticeProj N₂ (r.1.1.1 : Fin 3 → ℤ) := by
        rw [eq_copyLift_of_mem hN hB hmem, hf1, copyLift_latticeProj hN hB r.1.1.1.2]
      have hdr : ZMod.torusSupDist (latticeProj N₂ (r.1.1.1 : Fin 3 → ℤ))
          (latticeProj N₂ (r.1.2.1 : Fin 3 → ℤ)) ≤ sc := torusSupDist_latticeProj_le r.2.2
      have hsnd : p.1.2.1 = latticeProj N₂ (r.1.2.1 : Fin 3 → ℤ) := by
        refine ZMod.eq_of_torusSupDist_lt_of_castHom_eq hN ?_ fun μ ↦ ?_
        · calc ZMod.torusSupDist p.1.2.1 (latticeProj N₂ (r.1.2.1 : Fin 3 → ℤ))
              ≤ ZMod.torusSupDist p.1.2.1 p.1.1.1 + ZMod.torusSupDist p.1.1.1
                (latticeProj N₂ (r.1.2.1 : Fin 3 → ℤ)) := ZMod.torusSupDist_triangle _ _ _
            _ ≤ sc + sc := by
                refine add_le_add (by rw [ZMod.torusSupDist_comm]; exact hd) ?_
                rw [hfst]
                exact hdr
            _ < N₁ := by omega
        · have := congrFun hs1 μ
          rw [← torusReduce_latticeProj hN (r.1.2.1 : Fin 3 → ℤ)] at this
          exact this
      have hpe : p = coverPairProj (injOn_latticeProj_of_dvd hN hB) r :=
        Subtype.ext (Prod.ext (Prod.ext hfst hf2) (Prod.ext hsnd hs2))
      rw [hpe]
      rfl

/-- **A covering site over the reduction of `Ỹ` lies in `B`** ([CV1, Proposition 5.1]): a torus
site whose cube is the reduction of a cube of `Ỹ` is the reduction of a site of `B` over that
cube. -/
theorem exists_mem_latticeProj_eq_of_cubeIndex {M K N : ℕ} [NeZero M] [NeZero N]
    (hMK : M * K = N) {Yt B : Finset (Fin 3 → ℤ)}
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B)
    {x : Fin 3 → ZMod N} (hx : cubeIndex M K x ∈ Yt.image (latticeProj K)) :
    ∃ z ∈ B, latticeCoarse M z ∈ Yt ∧ latticeProj N z = x := by
  obtain ⟨y, hy, hyx⟩ := mem_image.1 hx
  obtain ⟨z, hz, hzx⟩ := exists_latticeCoarse_eq_of_cubeIndex hMK hyx.symm
  exact ⟨z, hBY z y hy fun μ ↦ by rw [hz, sub_self, abs_zero]; exact zero_le_one, hz ▸ hy, hzx⟩

/-- **A torus site within `M` of the reduction of a site over `Ỹ` is the reduction of a site of
`B` within `M` of it** (add the minimal representatives of the difference). -/
theorem exists_mem_latticeProj_eq_of_torusSupDist_le {M N : ℕ} [NeZero M] [NeZero N]
    {Yt B : Finset (Fin 3 → ℤ)}
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B) {z : Fin 3 → ℤ}
    (hz : latticeCoarse M z ∈ Yt) {x : Fin 3 → ZMod N}
    (hx : ZMod.torusSupDist (latticeProj N z) x ≤ M) :
    ∃ z' ∈ B, (∀ μ, |z μ - z' μ| ≤ M) ∧ latticeProj N z' = x := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hd : ∀ μ, |(x μ - latticeProj N z μ).valMinAbs| ≤ M := fun μ ↦ by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (ZMod.natAbs_valMinAbs_le_torusSupDist x (latticeProj N z) μ).trans
      (by rw [ZMod.torusSupDist_comm]; exact hx)
  refine ⟨z + fun μ ↦ (x μ - latticeProj N z μ).valMinAbs, hBY _ _ hz fun μ ↦ ?_,
    fun μ ↦ ?_, funext fun μ ↦ ?_⟩
  · have h1 : |(z + fun μ ↦ (x μ - latticeProj N z μ).valMinAbs) μ - z μ| ≤ ((M : ℕ) : ℤ) := by
      simp only [Pi.add_apply, add_sub_cancel_left]
      exact hd μ
    have h2 := LatticeGauge.LargeField.abs_ediv_sub_ediv_le hM h1
    have h3 : (M + M - 1) / M = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [h3, Nat.cast_one] at h2
    exact h2
  · simp only [Pi.add_apply, sub_add_cancel_left, abs_neg]
    exact hd μ
  · simp only [latticeProj, Pi.add_apply, Int.cast_add, ZMod.coe_valMinAbs, add_sub_cancel]

/-- **Every leg admissible for a polymer in the reduction of `Ỹ` is a reduced covering leg over
`B`** ([CV1, Proposition 5.1]; NLM1 §2.2: an ordinary leg over `X`, a pair with a site over `X`).
-/
theorem exists_coverLegProj_eq_of_isActivityLeg {M K N : ℕ} [NeZero M] [NeZero K] [NeZero N]
    (hMK : M * K = N) {Yt B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B)
    {X : Finset (Fin 3 → ZMod K)} (hX : X ⊆ Yt.image (latticeProj K)) {s : Type*}
    {ξ : ActivityLeg N M s} (hξ : IsActivityLeg (ZMod.torusCast N) M K X ξ) :
    ∃ lg : CoverLeg B M s, coverLegProj hB lg = ξ := by
  rcases ξ with ⟨⟨x, l⟩, β'⟩ | ⟨p, β'⟩
  · obtain ⟨z, hzB, -, rfl⟩ := exists_mem_latticeProj_eq_of_cubeIndex hMK hBY (hX hξ)
    exact ⟨Sum.inl ((⟨z, hzB⟩, l), β'), rfl⟩
  · have hpair : ∀ (z₁ z₂ : Fin 3 → ℤ) (h₁ : z₁ ∈ B) (h₂ : z₂ ∈ B),
        (∀ μ, |z₁ μ - z₂ μ| ≤ M) → latticeProj N z₁ = p.1.1.1 → latticeProj N z₂ = p.1.2.1 →
        ∃ lg : CoverLeg B M s, coverLegProj hB lg = Sum.inr (p, β') := by
      intro z₁ z₂ h₁ h₂ hd e₁ e₂
      have hne : ((⟨z₁, h₁⟩, p.1.1.2) : CoverSite B) ≠ (⟨z₂, h₂⟩, p.1.2.2) := fun he ↦ by
        have h1 := congrArg (coverSiteProj N) he
        simp only [coverSiteProj, e₁, e₂] at h1
        exact p.2.1 h1
      refine ⟨Sum.inr (⟨((⟨z₁, h₁⟩, p.1.1.2), (⟨z₂, h₂⟩, p.1.2.2)), hne, hd⟩, β'), ?_⟩
      exact congrArg (fun x ↦ Sum.inr (x, β')) (Subtype.ext (Prod.ext (Prod.ext e₁ rfl)
        (Prod.ext e₂ rfl)))
    have hside : cubeIndex M K p.1.1.1 ∈ X ∨ cubeIndex M K p.1.2.1 ∈ X := by
      rcases hξ with ⟨h1, -, -⟩ | ⟨-, h1 | h2⟩
      · exact Or.inl h1
      · exact Or.inl h1
      · exact Or.inr h2
    rcases hside with h1 | h2
    · obtain ⟨z₁, hz₁B, hz₁Y, e₁⟩ := exists_mem_latticeProj_eq_of_cubeIndex hMK hBY (hX h1)
      obtain ⟨z₂, hz₂B, hd, e₂⟩ := exists_mem_latticeProj_eq_of_torusSupDist_le (N := N) hBY
        hz₁Y (x := p.1.2.1) (by rw [e₁]; exact p.2.2)
      exact hpair z₁ z₂ hz₁B hz₂B hd e₁ e₂
    · obtain ⟨z₂, hz₂B, hz₂Y, e₂⟩ := exists_mem_latticeProj_eq_of_cubeIndex hMK hBY (hX h2)
      obtain ⟨z₁, hz₁B, hd, e₁⟩ := exists_mem_latticeProj_eq_of_torusSupDist_le (N := N) hBY
        hz₂Y (x := p.1.1.1) (by rw [e₂, ZMod.torusSupDist_comm]; exact p.2.2)
      exact hpair z₁ z₂ hz₁B hz₂B (fun μ ↦ by rw [abs_sub_comm]; exact hd μ) e₁ e₂

end Extraction

/-! ### The seam gauge on the two tori -/

/-- **The two seam gauges carry the antiperiodic signs** (QED3.tex 31a47c5 l.12329–12347 at
`k = 0` and l.947–948): with the seam potentials `Λ_i` along a set `R` on which both reductions
are injective, at a row `z ∈ R` and a leg of first site `z₁`, if the seam-free entries of `W_0^#` at
`B_i - ∇Λ_i` agree, and are zero unless `z₁ ∈ R`, then
`σ₁(z) σ₂(z) W_0^#₁(B₁) = σ₁(z₁) σ₂(z₁) W_0^#₂(B₂)` (`levelZeroFluctuationField_sub_gradient`,
`circleExp_mul_seamPotential`, `mul_eq_mul_of_eq_mul_mul`). -/
theorem latticeFermionSign_mul_levelZeroFluctuationField_eq {L M K' K'' : ℕ} [NeZero L]
    [NeZero M] [NeZero K'] [NeZero K''] (hLM : L ∣ M) (hoddM : Odd (M / L))
    (h3₁ : 3 * M + L ≤ L ^ 0 * (L * (M * K'))) (h3₂ : 3 * M + L ≤ L ^ 0 * (L * (M * K'')))
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
    (ρ m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ) {q : ℝ} (hq : q ≠ 0) (α : ℝ) {R : Set (Fin 3 → ℤ)}
    (hR₁ : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) R)
    (hR₂ : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K'')))) R)
    (Bl₁ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (Bl₂ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) → ℂ)
    (t₁ : (Fin 3 → ZMod (L * K')) → ℂ) (t₂ : (Fin 3 → ZMod (L * K'')) → ℂ) {z z₁ : Fin 3 → ℤ}
    (hz : z ∈ R) (g' : SignedPerm (Fin 3)) (b' : s) {ξ₁ : ActivityLeg (L ^ 0 * (L * (M * K'))) M s}
    {ξ₂ : ActivityLeg (L ^ 0 * (L * (M * K''))) M s}
    (hξ₁ : legSite ξ₁ = latticeProj _ z₁) (hξ₂ : legSite ξ₂ = latticeProj _ z₁)
    (hE : levelZeroFluctuationField (sc := M) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K''))))
        (fun x ↦ torusCoarse L (M * K'') (torusCoarse (L ^ 0) (L * (M * K'')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) L 1 ZMod.torusLift) q α L
        (Bl₂ - fun l ↦ (gradient (Pi.single · 1)
          (seamPotential (L ^ 0 * (L * (M * K''))) R (fun _ ↦ Real.pi / q)) l : ℂ))
        t₂ ((latticeProj _ z, g'), b') ξ₂ =
      levelZeroFluctuationField (sc := M) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α L
        (Bl₁ - fun l ↦ (gradient (Pi.single · 1)
          (seamPotential (L ^ 0 * (L * (M * K'))) R (fun _ ↦ Real.pi / q)) l : ℂ))
        t₁ ((latticeProj _ z, g'), b') ξ₁)
    (hsupp : levelZeroFluctuationField (sc := M) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α L
        (Bl₁ - fun l ↦ (gradient (Pi.single · 1)
          (seamPotential (L ^ 0 * (L * (M * K'))) R (fun _ ↦ Real.pi / q)) l : ℂ))
        t₁ ((latticeProj _ z, g'), b') ξ₁ ≠ 0 → z₁ ∈ R) :
    latticeFermionSign (L ^ 0 * (L * (M * K'))) z *
        latticeFermionSign (L ^ 0 * (L * (M * K''))) z *
        levelZeroFluctuationField (sc := M) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α L
          Bl₁ t₁ ((latticeProj _ z, g'), b') ξ₁ =
      latticeFermionSign (L ^ 0 * (L * (M * K'))) z₁ *
        latticeFermionSign (L ^ 0 * (L * (M * K''))) z₁ *
        levelZeroFluctuationField (sc := M) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K''))))
          (fun x ↦ torusCoarse L (M * K'') (torusCoarse (L ^ 0) (L * (M * K'')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) L 1 ZMod.torusLift) q α L
          Bl₂ t₂ ((latticeProj _ z, g'), b') ξ₂ := by
  have hneg : ∀ {N : ℕ} {R' : Set (Fin 3 → ℤ)}, Set.InjOn (latticeProj N) R' →
      ∀ v : Fin 3 → ℤ, v ∈ R' →
      (Circle.exp (-(q * seamPotential N R' (fun _ ↦ Real.pi / q) (latticeProj N v))) : ℂ) =
        latticeFermionSign N v := fun hR' v hv ↦ by
    rw [Circle.exp_neg, Circle.coe_inv, circleExp_mul_seamPotential hR' hq hv]
    exact inv_eq_of_mul_eq_one_right (latticeFermionSign_mul_self _ _)
  have g₁ := levelZeroFluctuationField_sub_gradient γ w ρ m Γ bL q α hLM hoddM h3₁ Bl₁
    (seamPotential _ R (fun _ ↦ Real.pi / q)) t₁ ((latticeProj _ z, g'), b') ξ₁
  have g₂ := levelZeroFluctuationField_sub_gradient γ w ρ m Γ bL q α hLM hoddM h3₂ Bl₂
    (seamPotential _ R (fun _ ↦ Real.pi / q)) t₂ ((latticeProj _ z, g'), b') ξ₂
  rw [hξ₁] at g₁
  rw [hξ₂] at g₂
  exact mul_eq_mul_of_eq_mul_mul hE g₁ g₂ (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)
    (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)
    (fun h0 ↦ ⟨hneg hR₁ _ hz, hneg hR₂ _ hz, circleExp_mul_seamPotential hR₁ hq (hsupp h0),
      circleExp_mul_seamPotential hR₂ hq (hsupp h0)⟩)
    (latticeFermionSign_mul_self _ _) (latticeFermionSign_mul_self _ _)

/-- **The barred form of `latticeFermionSign_mul_levelZeroFluctuationField_eq`**
(`barLevelZeroFluctuationField_sub_gradient`: the inverse phases). -/
theorem latticeFermionSign_mul_barLevelZeroFluctuationField_eq {L M K' K'' : ℕ} [NeZero L]
    [NeZero M] [NeZero K'] [NeZero K''] {s : Type*} [DecidableEq s] [Fintype s] {q : ℝ}
    (hq : q ≠ 0) (α : ℝ) {R : Set (Fin 3 → ℤ)}
    (hR₁ : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) R)
    (hR₂ : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K'')))) R)
    (Bl₁ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (Bl₂ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) → ℂ)
    (t₁ : (Fin 3 → ZMod (L * K')) → ℂ) (t₂ : (Fin 3 → ZMod (L * K'')) → ℂ) {z z₁ : Fin 3 → ℤ}
    (hz : z ∈ R) (g' : SignedPerm (Fin 3)) (b' : s) {ξ₁ : ActivityLeg (L ^ 0 * (L * (M * K'))) M s}
    {ξ₂ : ActivityLeg (L ^ 0 * (L * (M * K''))) M s}
    (hξ₁ : legSite ξ₁ = latticeProj _ z₁) (hξ₂ : legSite ξ₂ = latticeProj _ z₁)
    (hE : barLevelZeroFluctuationField (s := s) (sc := M) q α L
        (Bl₂ - fun l ↦ (gradient (Pi.single · 1)
          (seamPotential (L ^ 0 * (L * (M * K''))) R (fun _ ↦ Real.pi / q)) l : ℂ))
        t₂ ((latticeProj _ z, g'), b') ξ₂ =
      barLevelZeroFluctuationField (s := s) (sc := M) q α L
        (Bl₁ - fun l ↦ (gradient (Pi.single · 1)
          (seamPotential (L ^ 0 * (L * (M * K'))) R (fun _ ↦ Real.pi / q)) l : ℂ))
        t₁ ((latticeProj _ z, g'), b') ξ₁)
    (hsupp : barLevelZeroFluctuationField (s := s) (sc := M) q α L
        (Bl₁ - fun l ↦ (gradient (Pi.single · 1)
          (seamPotential (L ^ 0 * (L * (M * K'))) R (fun _ ↦ Real.pi / q)) l : ℂ))
        t₁ ((latticeProj _ z, g'), b') ξ₁ ≠ 0 → z₁ ∈ R) :
    latticeFermionSign (L ^ 0 * (L * (M * K'))) z *
        latticeFermionSign (L ^ 0 * (L * (M * K''))) z *
        barLevelZeroFluctuationField (s := s) (sc := M) q α L Bl₁ t₁ ((latticeProj _ z, g'), b')
          ξ₁ =
      latticeFermionSign (L ^ 0 * (L * (M * K'))) z₁ *
        latticeFermionSign (L ^ 0 * (L * (M * K''))) z₁ *
        barLevelZeroFluctuationField (s := s) (sc := M) q α L Bl₂ t₂ ((latticeProj _ z, g'), b')
          ξ₂ := by
  have hneg : ∀ {N : ℕ} {R' : Set (Fin 3 → ℤ)}, Set.InjOn (latticeProj N) R' →
      ∀ v : Fin 3 → ℤ, v ∈ R' →
      (Circle.exp (-(q * seamPotential N R' (fun _ ↦ Real.pi / q) (latticeProj N v))) : ℂ) =
        latticeFermionSign N v := fun hR' v hv ↦ by
    rw [Circle.exp_neg, Circle.coe_inv, circleExp_mul_seamPotential hR' hq hv]
    exact inv_eq_of_mul_eq_one_right (latticeFermionSign_mul_self _ _)
  have g₁ := barLevelZeroFluctuationField_sub_gradient q α Bl₁
    (seamPotential _ R (fun _ ↦ Real.pi / q)) t₁ ((latticeProj _ z, g'), b') ξ₁
  have g₂ := barLevelZeroFluctuationField_sub_gradient q α Bl₂
    (seamPotential _ R (fun _ ↦ Real.pi / q)) t₂ ((latticeProj _ z, g'), b') ξ₂
  rw [hξ₁] at g₁
  rw [hξ₂] at g₂
  exact mul_eq_mul_of_eq_mul_mul hE g₁ g₂ (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)
    (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)
    (fun h0 ↦ ⟨circleExp_mul_seamPotential hR₁ hq hz, circleExp_mul_seamPotential hR₂ hq hz,
      hneg hR₁ _ (hsupp h0), hneg hR₂ _ (hsupp h0)⟩)
    (latticeFermionSign_mul_self _ _) (latticeFermionSign_mul_self _ _)

/-! ### The entries of the two columns along the common lift -/

/-- **The entries of the column of `W_0^#` along the common lift** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13258–13288 at `k = 0`): at the chamber data, with the seam gauges of
a set `R` containing the sites within two cubes of `Ỹ` and seam-free connections whose lifts agree
within one cube of `Ỹ`, for every row `e` of the top torus and every covering leg over `B`,
`σ(e) W_0^#₁(red e, λ₁ g) = σ(λ₂ g) W_0^#₂(e, λ₂ g)` with `σ = copySign`: off the copy of `B` both
sides vanish (the row is not over the support of `t₂`), over a cube of `B` outside `P` both rows
vanish, and otherwise the two seam gauges carry the antiperiodic signs
(`latticeFermionSign_mul_levelZeroFluctuationField_eq`) of the seam-free entries, which agree
(`levelZeroFluctuationField_inl_latticeProj_eq`, `levelZeroFluctuationField_coverPairProj_eq`). -/
theorem copySign_mul_levelZeroFluctuationField_coverLegProj {L M K' K'' : ℕ} [NeZero L]
    [NeZero M] [NeZero K'] [NeZero K''] (hL : Odd L) (hL2 : 2 ≤ L) (hLM : L ∣ M)
    (hoddM : Odd (M / L)) (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K')) (h : K' ∣ K'')
    {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
    (ρ m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ) {q : ℝ} (hq : q ≠ 0) (α : ℝ)
    {Yt B P : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    (hB : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B) (hPY : P ⊆ Yt)
    {R : Set (Fin 3 → ℤ)} (hR₁ : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) R)
    (hR₂ : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K'')))) R)
    (hRY : ∀ z, (∃ y ∈ Yt, ∀ μ, |latticeCoarse M z μ - y μ| ≤ 2) → z ∈ R)
    (Bl₁ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (Bl₂ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) → ℂ)
    (hF : ∀ z : Fin 3 → ℤ, (∃ y ∈ Yt, ∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → ∀ μ,
      (Bl₁ - fun l ↦ (gradient (Pi.single · 1)
          (seamPotential (L ^ 0 * (L * (M * K'))) R (fun _ ↦ Real.pi / q)) l : ℂ) :
            LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
          ⟨latticeProj _ z, μ⟩ =
        (Bl₂ - fun l ↦ (gradient (Pi.single · 1)
          (seamPotential (L ^ 0 * (L * (M * K''))) R (fun _ ↦ Real.pi / q)) l : ℂ) :
            LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) → ℂ)
          ⟨latticeProj _ z, μ⟩)
    {t₁ : (Fin 3 → ZMod (L * K')) → ℂ} {t₂ : (Fin 3 → ZMod (L * K'')) → ℂ}
    (ht₁ : ∀ a, a ∉ P.image (latticeProj (L * K')) → t₁ a = 0)
    (ht₂ : ∀ a, a ∉ P.image (latticeProj (L * K'')) → t₂ a = 0)
    (ht : ∀ p ∈ P, t₁ (latticeProj (L * K') p) = t₂ (latticeProj (L * K'') p))
    (e : ChamberSite (L ^ 0 * (L * (M * K''))) × s) (lg : CoverLeg B M s) :
    copySign (L ^ 0 * (L * (M * K'))) (L ^ 0 * (L * (M * K''))) B e.1.1 *
        levelZeroFluctuationField (sc := M) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α L
          Bl₁ t₁ ((torusReduce (Fin 3) (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L
            (mul_dvd_mul_left M h))) e.1.1, e.1.2), e.2) (coverLegProj hB lg) =
      copySign (L ^ 0 * (L * (M * K'))) (L ^ 0 * (L * (M * K''))) B
          (legSite (coverLegProj (injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ 0)
            (mul_dvd_mul_left L (mul_dvd_mul_left M h))) hB) lg)) *
        levelZeroFluctuationField (sc := M) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K''))))
          (fun x ↦ torusCoarse L (M * K'') (torusCoarse (L ^ 0) (L * (M * K'')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) L 1 ZMod.torusLift) q α L
          Bl₂ t₂ e (coverLegProj (injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ 0)
            (mul_dvd_mul_left L (mul_dvd_mul_left M h))) hB) lg) := by
  have hN : L ^ 0 * (L * (M * K')) ∣ L ^ 0 * (L * (M * K'')) :=
    mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))
  have hB₂ := injOn_latticeProj_of_dvd hN hB
  have hN₁ : M * (L * K') = L ^ 0 * (L * (M * K')) := by ring
  have hN₂ : M * (L * K'') = L ^ 0 * (L * (M * K'')) := by ring
  have hK : L * K' ∣ L * K'' := mul_dvd_mul_left L h
  have hK₁ : L * K' ≠ 1 := ((by omega : 1 < L).trans_le
    (Nat.le_mul_of_pos_right L (Nat.pos_of_ne_zero (NeZero.ne K')))).ne'
  have h3₁ : 3 * M + L ≤ L ^ 0 * (L * (M * K')) := by rw [pow_zero, one_mul]; exact h3
  have h3₂ : 3 * M + L ≤ L ^ 0 * (L * (M * K'')) :=
    h3₁.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) hN)
  have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have h4' : 4 * L + 1 ≤ M := h4
  have h2₁ : 2 * M < L ^ 0 * (L * (M * K')) := (by omega : 2 * M < 3 * M + L).trans_le h3₁
  have h2₂ : 2 * M < L ^ 0 * (L * (M * K'')) := (by omega : 2 * M < 3 * M + L).trans_le h3₂
  obtain ⟨hP₁, hP₂, hP⟩ := spread_of_admissible h hPY hadm
  have hβ₁ := isTorusBlocks_levelZero (ι := Fin 3) (L := L) (N' := M * K')
  have hβ₂ := isTorusBlocks_levelZero (ι := Fin 3) (L := L) (N' := M * K'')
  have hnear : ∀ z₁ z₂ : Fin 3 → ℤ, (∀ μ, |z₁ μ - z₂ μ| ≤ M) → latticeCoarse M z₂ ∈ P →
      z₁ ∈ R := fun z₁ z₂ hd h2 ↦ hRY z₁ ⟨_, hPY h2, fun μ ↦ by
        have h1 := LatticeGauge.LargeField.abs_ediv_sub_ediv_le hM0 (hd μ)
        have h3 : (M + M - 1) / M = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [h3, Nat.cast_one] at h1
        exact h1.trans one_le_two⟩
  obtain ⟨⟨y, g'⟩, b'⟩ := e
  dsimp only
  by_cases hy : y ∈ B.image (latticeProj (L ^ 0 * (L * (M * K''))))
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    rw [torusReduce_latticeProj hN, copySign_latticeProj hB₂ hz]
    by_cases hzP : latticeCoarse M z ∈ P
    · have hzR : z ∈ R := hRY z ⟨_, hPY hzP, fun μ ↦ by rw [sub_self, abs_zero]; norm_num⟩
      rcases lg with ⟨v, β'⟩ | ⟨r, β'⟩
      · rw [show legSite (coverLegProj hB₂ (Sum.inl (v, β'))) =
          latticeProj _ (v.1 : Fin 3 → ℤ) from rfl, copySign_latticeProj hB₂ v.1.2]
        refine latticeFermionSign_mul_levelZeroFluctuationField_eq hLM hoddM h3₁ h3₂ γ w ρ m Γ
          bL hq α hR₁ hR₂ Bl₁ Bl₂ t₁ t₂ hzR g' b' rfl rfl ?_ fun hne ↦ ?_
        · exact levelZeroFluctuationField_inl_latticeProj_eq γ w ρ hN₁ hN₂ hN hK h4' hK₁ hL hLM
            hoddM h4 h3₁ h3₂ hβ₁ hβ₂ m Γ bL q α hPY hP₁ hP₂ hP hB hBY hF ht₁ ht₂ ht hz v.1.2 v.2
            g' β' b'
        · by_contra hvR
          have hvP : latticeCoarse M (v.1 : Fin 3 → ℤ) ∉ P := fun hvP ↦
            hvR (hRY _ ⟨_, hPY hvP, fun μ ↦ by rw [sub_self, abs_zero]; norm_num⟩)
          have h0 := cubeIndex_latticeProj_notMem_image hN₁ hN₂ hK hPY hB hBY v.1.2 hvP
          exact hne (levelZeroFluctuationField_apply_inl_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _
            (x := ((latticeProj _ (v.1 : Fin 3 → ℤ), v.2), β')) (ht₁ _ h0.1) _)
      · rw [show legSite (coverLegProj hB₂ (Sum.inr (r, β'))) =
          latticeProj _ (r.1.1.1 : Fin 3 → ℤ) from rfl, copySign_latticeProj hB₂ r.1.1.1.2]
        refine latticeFermionSign_mul_levelZeroFluctuationField_eq hLM hoddM h3₁ h3₂ γ w ρ m Γ
          bL hq α hR₁ hR₂ Bl₁ Bl₂ t₁ t₂ hzR g' b' rfl rfl ?_ fun hne ↦ ?_
        · exact levelZeroFluctuationField_coverPairProj_eq γ w ρ hN₁ hN₂ hN hK h4' hK₁ hL hLM
            hoddM h4 h3₁ h3₂ hβ₁ hβ₂ m Γ bL q α hPY hP₁ hP₂ hP hB hBY hF ht₁ ht₂ ht hz g' b' r β'
        · by_contra hvR
          have h1P : latticeCoarse M (r.1.1.1 : Fin 3 → ℤ) ∉ P := fun h1P ↦
            hvR (hRY _ ⟨_, hPY h1P, fun μ ↦ by rw [sub_self, abs_zero]; norm_num⟩)
          have h2P : latticeCoarse M (r.1.2.1 : Fin 3 → ℤ) ∉ P := fun h2P ↦
            hvR (hnear _ _ r.2.2 h2P)
          have h01 := cubeIndex_latticeProj_notMem_image hN₁ hN₂ hK hPY hB hBY r.1.1.1.2 h1P
          have h02 := cubeIndex_latticeProj_notMem_image hN₁ hN₂ hK hPY hB hBY r.1.2.1.2 h2P
          refine hne ?_
          rw [show coverLegProj hB (Sum.inr (r, β')) = Sum.inr (coverPairProj hB r, β') from rfl,
            levelZeroFluctuationField_apply_coverPairProj,
            levelZeroFluctuationField_apply_inl_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (x := ((latticeProj _ (r.1.2.1 : Fin 3 → ℤ), r.1.2.2), β')) (ht₁ _ h02.1),
            levelZeroFluctuationField_apply_inl_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (x := ((latticeProj _ (r.1.1.1 : Fin 3 → ℤ), r.1.1.2), β')) (ht₁ _ h01.1)]
          simp
    · have h0 := cubeIndex_latticeProj_notMem_image hN₁ hN₂ hK hPY hB hBY hz hzP
      rw [levelZeroFluctuationField_apply_eq_zero γ w ρ _ _ L m Γ bL _ q α L hN₁ hM0 Bl₁
          (P.image (latticeProj (L * K'))) t₁ ht₁ ((latticeProj _ z, g'), b') h0.1,
        levelZeroFluctuationField_apply_eq_zero γ w ρ _ _ L m Γ bL _ q α L hN₂ hM0 Bl₂
          (P.image (latticeProj (L * K''))) t₂ ht₂ ((latticeProj _ z, g'), b') h0.2]
      simp only [mul_zero]
  · have hv : cubeIndex M (L * K'') y ∉ P.image (latticeProj (L * K'')) := fun hmem ↦ by
      obtain ⟨p, hp, hpe⟩ := mem_image.1 hmem
      obtain ⟨z₀, hz₀, hz₀y⟩ := exists_latticeCoarse_eq_of_cubeIndex hN₂ hpe.symm
      exact hy (mem_image.2 ⟨z₀, hBY z₀ p (hPY hp) fun μ ↦ by
        rw [hz₀, sub_self, abs_zero]; exact zero_le_one, hz₀y⟩)
    have hc0 : copySign (L ^ 0 * (L * (M * K'))) (L ^ 0 * (L * (M * K''))) B y = 0 := by
      rw [copySign, ite_eq_right hy]
    rw [hc0, zero_mul,
      levelZeroFluctuationField_apply_eq_zero γ w ρ _ _ L m Γ bL _ q α L hN₂ hM0 Bl₂
        (P.image (latticeProj (L * K''))) t₂ ht₂ ((y, g'), b') hv, mul_zero]

/-- **The entries of the column of `W̄_0^#` along the common lift**: the barred form of
`copySign_mul_levelZeroFluctuationField_coverLegProj` (`H_0` and the transports of `-F_i`). -/
theorem copySign_mul_barLevelZeroFluctuationField_coverLegProj {L M K' K'' : ℕ} [NeZero L]
    [NeZero M] [NeZero K'] [NeZero K''] (hL2 : 2 ≤ L) (h4 : 4 * L < M)
    (h3 : 3 * M + L ≤ L * (M * K')) (h : K' ∣ K'') {s : Type*} [DecidableEq s] [Fintype s]
    {q : ℝ} (hq : q ≠ 0) (α : ℝ)
    {Yt B P : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    (hB : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B) (hPY : P ⊆ Yt)
    {R : Set (Fin 3 → ℤ)} (hR₁ : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) R)
    (hR₂ : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K'')))) R)
    (hRY : ∀ z, (∃ y ∈ Yt, ∀ μ, |latticeCoarse M z μ - y μ| ≤ 2) → z ∈ R)
    (Bl₁ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (Bl₂ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) → ℂ)
    (hF : ∀ z : Fin 3 → ℤ, (∃ y ∈ Yt, ∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → ∀ μ,
      (Bl₁ - fun l ↦ (gradient (Pi.single · 1)
          (seamPotential (L ^ 0 * (L * (M * K'))) R (fun _ ↦ Real.pi / q)) l : ℂ) :
            LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
          ⟨latticeProj _ z, μ⟩ =
        (Bl₂ - fun l ↦ (gradient (Pi.single · 1)
          (seamPotential (L ^ 0 * (L * (M * K''))) R (fun _ ↦ Real.pi / q)) l : ℂ) :
            LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) → ℂ)
          ⟨latticeProj _ z, μ⟩)
    {t₁ : (Fin 3 → ZMod (L * K')) → ℂ} {t₂ : (Fin 3 → ZMod (L * K'')) → ℂ}
    (ht₁ : ∀ a, a ∉ P.image (latticeProj (L * K')) → t₁ a = 0)
    (ht₂ : ∀ a, a ∉ P.image (latticeProj (L * K'')) → t₂ a = 0)
    (ht : ∀ p ∈ P, t₁ (latticeProj (L * K') p) = t₂ (latticeProj (L * K'') p))
    (e : ChamberSite (L ^ 0 * (L * (M * K''))) × s) (lg : CoverLeg B M s) :
    copySign (L ^ 0 * (L * (M * K'))) (L ^ 0 * (L * (M * K''))) B e.1.1 *
        barLevelZeroFluctuationField (s := s) (sc := M) q α L Bl₁ t₁
          ((torusReduce (Fin 3) (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L
            (mul_dvd_mul_left M h))) e.1.1, e.1.2), e.2) (coverLegProj hB lg) =
      copySign (L ^ 0 * (L * (M * K'))) (L ^ 0 * (L * (M * K''))) B
          (legSite (coverLegProj (injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ 0)
            (mul_dvd_mul_left L (mul_dvd_mul_left M h))) hB) lg)) *
        barLevelZeroFluctuationField (s := s) (sc := M) q α L Bl₂ t₂ e
          (coverLegProj (injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ 0)
            (mul_dvd_mul_left L (mul_dvd_mul_left M h))) hB) lg) := by
  have hN : L ^ 0 * (L * (M * K')) ∣ L ^ 0 * (L * (M * K'')) :=
    mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))
  have hB₂ := injOn_latticeProj_of_dvd hN hB
  have hN₁ : M * (L * K') = L ^ 0 * (L * (M * K')) := by ring
  have hN₂ : M * (L * K'') = L ^ 0 * (L * (M * K'')) := by ring
  have hK : L * K' ∣ L * K'' := mul_dvd_mul_left L h
  have hK₁ : L * K' ≠ 1 := ((by omega : 1 < L).trans_le
    (Nat.le_mul_of_pos_right L (Nat.pos_of_ne_zero (NeZero.ne K')))).ne'
  have h3₁ : 3 * M + L ≤ L ^ 0 * (L * (M * K')) := by rw [pow_zero, one_mul]; exact h3
  have h3₂ : 3 * M + L ≤ L ^ 0 * (L * (M * K'')) :=
    h3₁.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) hN)
  have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have h4' : 4 * L + 1 ≤ M := h4
  have h2₁ : 2 * M < L ^ 0 * (L * (M * K')) := (by omega : 2 * M < 3 * M + L).trans_le h3₁
  have h2₂ : 2 * M < L ^ 0 * (L * (M * K'')) := (by omega : 2 * M < 3 * M + L).trans_le h3₂
  obtain ⟨hP₁, hP₂, hP⟩ := spread_of_admissible h hPY hadm
  have hβ₁ := isTorusBlocks_levelZero (ι := Fin 3) (L := L) (N' := M * K')
  have hβ₂ := isTorusBlocks_levelZero (ι := Fin 3) (L := L) (N' := M * K'')
  have hnear : ∀ z₁ z₂ : Fin 3 → ℤ, (∀ μ, |z₁ μ - z₂ μ| ≤ M) → latticeCoarse M z₂ ∈ P →
      z₁ ∈ R := fun z₁ z₂ hd h2 ↦ hRY z₁ ⟨_, hPY h2, fun μ ↦ by
        have h1 := LatticeGauge.LargeField.abs_ediv_sub_ediv_le hM0 (hd μ)
        have h3 : (M + M - 1) / M = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [h3, Nat.cast_one] at h1
        exact h1.trans one_le_two⟩
  obtain ⟨⟨y, g'⟩, b'⟩ := e
  dsimp only
  by_cases hy : y ∈ B.image (latticeProj (L ^ 0 * (L * (M * K''))))
  · obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    rw [torusReduce_latticeProj hN, copySign_latticeProj hB₂ hz]
    by_cases hzP : latticeCoarse M z ∈ P
    · have hzR : z ∈ R := hRY z ⟨_, hPY hzP, fun μ ↦ by rw [sub_self, abs_zero]; norm_num⟩
      rcases lg with ⟨v, β'⟩ | ⟨r, β'⟩
      · rw [show legSite (coverLegProj hB₂ (Sum.inl (v, β'))) =
          latticeProj _ (v.1 : Fin 3 → ℤ) from rfl, copySign_latticeProj hB₂ v.1.2]
        refine latticeFermionSign_mul_barLevelZeroFluctuationField_eq hq α hR₁ hR₂ Bl₁ Bl₂ t₁ t₂
          hzR g' b' rfl rfl ?_ fun hne ↦ ?_
        · exact levelZeroDiagonal_latticeProj_eq hN₁ hN₂ hN hK h4' hK₁ hPY hP hB hBY ht₁ ht₂ ht
            v.1.2 hz v.2 g' β' b'
        · by_contra hvR
          have hvP : latticeCoarse M (v.1 : Fin 3 → ℤ) ∉ P := fun hvP ↦
            hvR (hRY _ ⟨_, hPY hvP, fun μ ↦ by rw [sub_self, abs_zero]; norm_num⟩)
          have h0 := cubeIndex_latticeProj_notMem_image hN₁ hN₂ hK hPY hB hBY v.1.2 hvP
          exact hne (barLevelZeroFluctuationField_apply_inl_eq_zero _ _ _ _
            (x := ((latticeProj _ (v.1 : Fin 3 → ℤ), v.2), β')) (ht₁ _ h0.1) _)
      · rw [show legSite (coverLegProj hB₂ (Sum.inr (r, β'))) =
          latticeProj _ (r.1.1.1 : Fin 3 → ℤ) from rfl, copySign_latticeProj hB₂ r.1.1.1.2]
        refine latticeFermionSign_mul_barLevelZeroFluctuationField_eq hq α hR₁ hR₂ Bl₁ Bl₂ t₁ t₂
          hzR g' b' rfl rfl ?_ fun hne ↦ ?_
        · exact barLevelZeroFluctuationField_coverPairProj_eq hN₁ hN₂ hN hK h4' hK₁ h2₁ h2₂ q α
            hPY hP hB hBY hF ht₁ ht₂ ht hz g' b' r β'
        · by_contra hvR
          have h1P : latticeCoarse M (r.1.1.1 : Fin 3 → ℤ) ∉ P := fun h1P ↦
            hvR (hRY _ ⟨_, hPY h1P, fun μ ↦ by rw [sub_self, abs_zero]; norm_num⟩)
          have h2P : latticeCoarse M (r.1.2.1 : Fin 3 → ℤ) ∉ P := fun h2P ↦
            hvR (hnear _ _ r.2.2 h2P)
          have h01 := cubeIndex_latticeProj_notMem_image hN₁ hN₂ hK hPY hB hBY r.1.1.1.2 h1P
          have h02 := cubeIndex_latticeProj_notMem_image hN₁ hN₂ hK hPY hB hBY r.1.2.1.2 h2P
          refine hne ?_
          rw [show coverLegProj hB (Sum.inr (r, β')) = Sum.inr (coverPairProj hB r, β') from rfl,
            barLevelZeroFluctuationField_apply_coverPairProj,
            barLevelZeroFluctuationField_apply_inl_eq_zero _ _ _ _
              (x := ((latticeProj _ (r.1.2.1 : Fin 3 → ℤ), r.1.2.2), β')) (ht₁ _ h02.1),
            barLevelZeroFluctuationField_apply_inl_eq_zero _ _ _ _
              (x := ((latticeProj _ (r.1.1.1 : Fin 3 → ℤ), r.1.1.2), β')) (ht₁ _ h01.1)]
          simp
    · have h0 := cubeIndex_latticeProj_notMem_image hN₁ hN₂ hK hPY hB hBY hz hzP
      rw [barLevelZeroFluctuationField_apply_eq_zero q α L Bl₁ (P.image (latticeProj (L * K')))
          t₁ ht₁ ((latticeProj _ z, g'), b') h0.1, barLevelZeroFluctuationField_apply_eq_zero q α L
          Bl₂ (P.image (latticeProj (L * K''))) t₂ ht₂ ((latticeProj _ z, g'), b') h0.2]
      simp only [mul_zero]
  · have hv : cubeIndex M (L * K'') y ∉ P.image (latticeProj (L * K'')) := fun hmem ↦ by
      obtain ⟨p, hp, hpe⟩ := mem_image.1 hmem
      obtain ⟨z₀, hz₀, hz₀y⟩ := exists_latticeCoarse_eq_of_cubeIndex hN₂ hpe.symm
      exact hy (mem_image.2 ⟨z₀, hBY z₀ p (hPY hp) fun μ ↦ by
        rw [hz₀, sub_self, abs_zero]; exact zero_le_one, hz₀y⟩)
    have hc0 : copySign (L ^ 0 * (L * (M * K'))) (L ^ 0 * (L * (M * K''))) B y = 0 := by
      rw [copySign, ite_eq_right hy]
    rw [hc0, zero_mul, barLevelZeroFluctuationField_apply_eq_zero q α L
      Bl₂ (P.image (latticeProj (L * K''))) t₂ ht₂ ((y, g'), b') hv, mul_zero]

/-! ### The column identity -/

/-- **A vertex plus a sum of basis vectors vanishes off its two sets.** -/
theorem vertex_add_sum_single_apply_eq_zero {ι : Type*} [DecidableEq ι] {X Q : Finset ι} {a : ι}
    (ha : a ∉ X ∪ Q) : (vertex X + ∑ j ∈ Q, Pi.single j (1 : ℂ)) a = 0 := by
  have hX : a ∉ X := fun h' ↦ ha (mem_union_left _ h')
  have hQ : a ∉ Q := fun h' ↦ ha (mem_union_right _ h')
  rw [Pi.add_apply, Finset.sum_apply]
  simp only [vertex, hX, ↓reduceIte, zero_add]
  exact sum_eq_zero fun j hj ↦ Pi.single_eq_of_ne (fun h' ↦ hQ (by rw [h']; exact hj)) _

/-- **A vertex plus a sum of basis vectors along an injection**: the parameters at the images of
the sets, read at the image of a point. -/
theorem vertex_image_add_sum_single_image_apply {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    {f : ι → ι'} (hf : Function.Injective f) (X Q : Finset ι) (c : ι) :
    (vertex (X.image f) + ∑ j ∈ Q.image f, Pi.single j (1 : ℂ)) (f c) =
      (vertex X + ∑ j ∈ Q, Pi.single j (1 : ℂ)) c := by
  rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_image fun x _ y _ hxy ↦ hf hxy]
  simp only [vertex, hf.mem_finset_image, Pi.single_apply, hf.eq_iff]

/-- **The column identity from the entries of the columns along the reduced covering legs**: if
the signed generator maps relate the entries of two pairs of matrices at every row and every
reduced covering leg over `B`, they relate the two pair substitutions on the span of the legs
admissible for a polymer `X` in the reduction of `Ỹ` (every such leg is a reduced covering leg,
`exists_coverLegProj_eq_of_isActivityLeg`; `copyLegMap_single_coverLegProj`). -/
theorem copySpinorMap_pairMap_eq_of_coverLegProj {N₁ N₂ sc K : ℕ} [NeZero N₁] [NeZero N₂]
    [NeZero sc] [NeZero K] (hN : N₁ ∣ N₂) (hMK : sc * K = N₁) {Yt B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B) (h2 : 2 * sc < N₁)
    {s : Type*} [Fintype s] [LinearOrder (ActivityLeg N₁ sc s)]
    [LinearOrder (ActivityLeg N₂ sc s)] {X : Finset (Fin 3 → ZMod K)}
    (hX : X ⊆ Yt.image (latticeProj K))
    (P₁ Q₁ : Matrix (ChamberSite N₁ × s) (ActivityLeg N₁ sc s) ℂ)
    (P₂ Q₂ : Matrix (ChamberSite N₂ × s) (ActivityLeg N₂ sc s) ℂ)
    (hP : ∀ (e : ChamberSite N₂ × s) (lg : CoverLeg B sc s),
      copySign N₁ N₂ B e.1.1 * P₁ ((torusReduce (Fin 3) hN e.1.1, e.1.2), e.2)
          (coverLegProj hB lg) =
        copySign N₁ N₂ B (legSite (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg)) *
          P₂ e (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg))
    (hQ : ∀ (e : ChamberSite N₂ × s) (lg : CoverLeg B sc s),
      copySign N₁ N₂ B e.1.1 * Q₁ ((torusReduce (Fin 3) hN e.1.1, e.1.2), e.2)
          (coverLegProj hB lg) =
        copySign N₁ N₂ B (legSite (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg)) *
          Q₂ e (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg))
    {v : ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ}
    (hv : v ∈ supportSpan ℂ
      {ξ : ActivityLeg N₁ sc s | IsActivityLeg (ZMod.torusCast N₁) sc K X ξ}) :
    copySpinorMap hN B s (pairMap P₁ Q₁ v) = pairMap P₂ Q₂ (copyLegMap hN B sc s v) := by
  have hsingle : ∀ g : ActivityLeg N₁ sc s ×ₗ Fin 2,
      (ofLex g).1 ∈ {ξ : ActivityLeg N₁ sc s | IsActivityLeg (ZMod.torusCast N₁) sc K X ξ} →
      ((copySpinorMap hN B s).comp (pairMap P₁ Q₁) - (pairMap P₂ Q₂).comp (copyLegMap hN B sc s))
        (Pi.single g 1) ∈ (⊥ : Submodule ℂ ((ChamberSite N₂ × s) ×ₗ Fin 2 → ℂ)) := by
    intro g hg
    rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply,
      LinearMap.comp_apply]
    obtain ⟨⟨ξ, b⟩, rfl⟩ := toLex.surjective g
    simp only [ofLex_toLex] at hg
    obtain ⟨lg, rfl⟩ := exists_coverLegProj_eq_of_isActivityLeg hMK hB hBY hX hg
    rw [copyLegMap_single_coverLegProj hN hB h2 lg b, map_smul]
    funext g₂
    obtain ⟨⟨e, c⟩, rfl⟩ := toLex.surjective g₂
    rw [Pi.smul_apply, smul_eq_mul]
    change copySign N₁ N₂ B e.1.1 * pairMap P₁ Q₁ (Pi.single (toLex (coverLegProj hB lg, b)) 1)
      (toLex (((torusReduce (Fin 3) hN e.1.1, e.1.2), e.2), c)) = _
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · rw [pairMap_single_zero_toLex_apply, pairMap_single_zero_toLex_apply]
      split_ifs
      · exact hP e lg
      · simp
    · rw [pairMap_single_one_toLex_apply, pairMap_single_one_toLex_apply]
      split_ifs
      · exact hQ e lg
      · simp
  have key := apply_mem_supportSpan _ hsingle hv
  rwa [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at key

/-- **The column identity `hcol` at the chamber data** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13245–13288 at `k = 0`: "the same rows at `B_i(0)` identify `W_k^#`",
with l.13195, "first compare a connection pair with its global pullback"): at the `L`-blocks, the
phases `e^{iqτ₁B}` of `P_L` and the antiperiodic seam `A_χ = seam (π / q)` of both tori, for a
covering set `Ỹ` of admissible span, a set `B` of covering sites on which the reduction is
injective containing the sites over the cubes within one of `Ỹ`, and connection pairs
`(𝒜_i, 𝒞_i)` whose lifts agree on the links meeting `B` (the hypotheses of `AgreeOnFlat`), at
`ζ_i = (𝒜_i + A_χ, 𝒞_i)`: for every polymer `X ⊆ Y ⊆ pr Ỹ`, `Q ⊆ Y \ X` and every vector `v` of
the legs admissible for `X`, the signed spinor map carries `(W_0^#, W̄_0^#)` of the smaller torus
at `vertex X + ∑_Q e_j` and `v` to those of the top torus at the lifted parameters and
`copyLegMap v`. This is the premise `hcol` of `levelZeroShift_copyLift_of_columns` and of
`map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_of_columns` at these data. The
seam is the gradient of the seam potentials on the sites within two cubes of `Ỹ`
(`injOn_latticeProj_twoNbhd`, `add_seam_add_sub_gradient_apply`). -/
theorem copySpinorMap_pairMap_levelZeroFluctuationField_chamber {L M K' K'' : ℕ} [NeZero L]
    [NeZero M] [NeZero K'] [NeZero K''] (hL : Odd L) (hL2 : 2 ≤ L) (hLM : L ∣ M)
    (hoddM : Odd (M / L)) (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K')) (h : K' ∣ K'')
    {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) M s)]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K''))) M s)] (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ)
    (ρ m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ) {q : ℝ} (hq : q ≠ 0) (α : ℝ)
    {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    {B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B)
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) → ℂ)
    (hζ : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
      𝒜₁ (linkLatticeProj _ l) = 𝒜₂ (linkLatticeProj _ l) ∧
        𝒞₁ (linkLatticeProj _ l) = 𝒞₂ (linkLatticeProj _ l))
    {Y : Finset (Fin 3 → ZMod (L * K'))} (hY : Y ⊆ Yt.image (latticeProj (L * K'))) :
    ∀ X ∈ connectedPolymers (L * K'), X ⊆ Y → ∀ Q ⊆ Y \ X,
      ∀ v ∈ supportSpan ℂ {ξ : ActivityLeg (L ^ 0 * (L * (M * K'))) M s |
          IsActivityLeg (ZMod.torusCast (L ^ 0 * (L * (M * K')))) M (L * K') X ξ},
        copySpinorMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) B s
            (pairMap
              (levelZeroFluctuationField (sc := M) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α L
                (𝒜₁ + (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K')))
                  (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + 𝒞₁)
                (vertex X + ∑ j ∈ Q, Pi.single j 1))
              (barLevelZeroFluctuationField (s := s) (sc := M) q α L
                (𝒜₁ + (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K')))
                  (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + 𝒞₁)
                (vertex X + ∑ j ∈ Q, Pi.single j 1)) v) =
          pairMap
              (levelZeroFluctuationField (sc := M) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K''))))
                (fun x ↦ torusCoarse L (M * K'') (torusCoarse (L ^ 0) (L * (M * K'')) x)) L m Γ bL
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) L 1 ZMod.torusLift) q α L
                (𝒜₂ + (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'')))
                  (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + 𝒞₂)
                (vertex (X.image (copyLift (mul_dvd_mul_left L h) Yt)) +
                  ∑ j ∈ Q.image (copyLift (mul_dvd_mul_left L h) Yt), Pi.single j 1))
              (barLevelZeroFluctuationField (s := s) (sc := M) q α L
                (𝒜₂ + (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'')))
                  (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + 𝒞₂)
                (vertex (X.image (copyLift (mul_dvd_mul_left L h) Yt)) +
                  ∑ j ∈ Q.image (copyLift (mul_dvd_mul_left L h) Yt), Pi.single j 1))
            (copyLegMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h)))
              B M s v) := by
  intro X _ hXY Q hQ v hv
  have hN : L ^ 0 * (L * (M * K')) ∣ L ^ 0 * (L * (M * K'')) :=
    mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))
  have hK : L * K' ∣ L * K'' := mul_dvd_mul_left L h
  have hN₁ : M * (L * K') = L ^ 0 * (L * (M * K')) := by ring
  have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have h3₁ : 3 * M + L ≤ L ^ 0 * (L * (M * K')) := by rw [pow_zero, one_mul]; exact h3
  have h2₁ : 2 * M < L ^ 0 * (L * (M * K')) := (by omega : 2 * M < 3 * M + L).trans_le h3₁
  have hinj : Set.InjOn (latticeProj (L * K')) (Yt : Set (Fin 3 → ℤ)) :=
    injOn_latticeProj_of_admissible hadm
  have hR₁ := injOn_latticeProj_twoNbhd (M := M) hL2 hadm
  have hR₂ : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K''))))
      {z : Fin 3 → ℤ | ∃ y ∈ Yt, ∀ μ, |latticeCoarse M z μ - y μ| ≤ 2} := fun z hz z' hz' he ↦
    hR₁ hz hz' (by rw [← torusReduce_latticeProj hN, he, torusReduce_latticeProj hN])
  have hXQ : X ∪ Q ⊆ Yt.image (latticeProj (L * K')) :=
    (union_subset hXY (hQ.trans sdiff_subset)).trans hY
  obtain ⟨P, hPY, hPmem⟩ : ∃ P : Finset (Fin 3 → ℤ), P ⊆ Yt ∧
      ∀ y ∈ Yt, (y ∈ P ↔ latticeProj (L * K') y ∈ X ∪ Q) :=
    ⟨Yt.filter fun y ↦ latticeProj (L * K') y ∈ X ∪ Q, filter_subset _ _,
      fun y hy ↦ by simp [hy]⟩
  have hcl : ∀ c ∈ X ∪ Q, ∃ y ∈ P, latticeProj (L * K') y = c := fun c hc ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 (hXQ hc)
    exact ⟨y, (hPmem y hy).2 hc, rfl⟩
  have ht₁ : ∀ a, a ∉ P.image (latticeProj (L * K')) →
      (vertex X + ∑ j ∈ Q, Pi.single j (1 : ℂ)) a = 0 := fun a ha ↦
    vertex_add_sum_single_apply_eq_zero fun hmem ↦ ha (by
      obtain ⟨y, hy, rfl⟩ := hcl a hmem
      exact mem_image_of_mem _ hy)
  have hcopy : ∀ y ∈ Yt, copyLift (mul_dvd_mul_left L h) Yt (latticeProj (L * K') y) =
      latticeProj (L * K'') y := fun y hy ↦ copyLift_latticeProj hK hinj hy
  have ht₂ : ∀ a, a ∉ P.image (latticeProj (L * K'')) →
      (vertex (X.image (copyLift (mul_dvd_mul_left L h) Yt)) +
        ∑ j ∈ Q.image (copyLift (mul_dvd_mul_left L h) Yt), Pi.single j (1 : ℂ)) a = 0 :=
    fun a ha ↦ vertex_add_sum_single_apply_eq_zero fun hmem ↦ ha (by
      rw [← image_union] at hmem
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hmem
      obtain ⟨y, hy, rfl⟩ := hcl c hc
      rw [hcopy y (hPY hy)]
      exact mem_image_of_mem _ hy)
  have ht : ∀ p ∈ P, (vertex X + ∑ j ∈ Q, Pi.single j (1 : ℂ)) (latticeProj (L * K') p) =
      (vertex (X.image (copyLift (mul_dvd_mul_left L h) Yt)) +
        ∑ j ∈ Q.image (copyLift (mul_dvd_mul_left L h) Yt), Pi.single j (1 : ℂ))
        (latticeProj (L * K'') p) := fun p hp ↦ by
    rw [← hcopy p (hPY hp), vertex_image_add_sum_single_image_apply (copyLift_injective hK Yt)]
  have hF : ∀ z : Fin 3 → ℤ, (∃ y ∈ Yt, ∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → ∀ μ,
      ((𝒜₁ + (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K')))
          (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + 𝒞₁) -
        fun l ↦ (gradient (Pi.single · 1) (seamPotential (L ^ 0 * (L * (M * K')))
          {z : Fin 3 → ℤ | ∃ y ∈ Yt, ∀ μ, |latticeCoarse M z μ - y μ| ≤ 2}
          (fun _ ↦ Real.pi / q)) l : ℂ) :
          LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ⟨latticeProj _ z, μ⟩ =
        ((𝒜₂ + (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'')))
          (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) + 𝒞₂) -
        fun l ↦ (gradient (Pi.single · 1) (seamPotential (L ^ 0 * (L * (M * K'')))
          {z : Fin 3 → ℤ | ∃ y ∈ Yt, ∀ μ, |latticeCoarse M z μ - y μ| ≤ 2}
          (fun _ ↦ Real.pi / q)) l : ℂ) :
          LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) → ℂ)
          ⟨latticeProj _ z, μ⟩ := by
    rintro z ⟨y₀, hy₀, hzy⟩ μ
    have hzR : z ∈ {z : Fin 3 → ℤ | ∃ y ∈ Yt, ∀ μ, |latticeCoarse M z μ - y μ| ≤ 2} :=
      ⟨y₀, hy₀, fun ν ↦ (hzy ν).trans one_le_two⟩
    have hzμR : z + Pi.single μ 1 ∈
        {z : Fin 3 → ℤ | ∃ y ∈ Yt, ∀ μ, |latticeCoarse M z μ - y μ| ≤ 2} := by
      refine ⟨y₀, hy₀, fun ν ↦ ?_⟩
      have hd : |(z + Pi.single μ 1 : Fin 3 → ℤ) ν - z ν| ≤ ((1 : ℕ) : ℤ) := by
        by_cases hν : ν = μ
        · subst hν
          simp
        · simp [hν]
      have h1 := LatticeGauge.LargeField.abs_ediv_sub_ediv_le hM0 hd
      have h2 : (1 + M - 1) / M = 1 := by rw [Nat.add_sub_cancel_left]; exact Nat.div_self hM0
      rw [h2, Nat.cast_one] at h1
      have h3 := abs_sub_le (latticeCoarse M (z + Pi.single μ 1) ν) (latticeCoarse M z ν) (y₀ ν)
      have h4' := hzy ν
      have h5 : |latticeCoarse M (z + Pi.single μ 1) ν - latticeCoarse M z ν| ≤ 1 := h1
      linarith
    rw [add_seam_add_sub_gradient_apply hR₁ _ 𝒜₁ 𝒞₁ hzR μ hzμR,
      add_seam_add_sub_gradient_apply hR₂ _ 𝒜₂ 𝒞₂ hzR μ hzμR]
    obtain ⟨h1, h2⟩ := hζ ⟨z, μ⟩ (Or.inl (hBY z y₀ hy₀ hzy))
    exact congrArg₂ (· + ·) h1 h2
  exact copySpinorMap_pairMap_eq_of_coverLegProj hN hN₁ hB hBY h2₁ (hXY.trans hY) _ _ _ _
    (fun e lg ↦ copySign_mul_levelZeroFluctuationField_coverLegProj hL hL2 hLM hoddM h4 h3 h γ w
      ρ m Γ bL hq α hadm hB hBY hPY hR₁ hR₂ (fun z hz ↦ hz) _ _ hF ht₁ ht₂ ht e lg)
    (fun e lg ↦ copySign_mul_barLevelZeroFluctuationField_coverLegProj hL2 h4 h3 h hq α hadm hB
      hBY hPY hR₁ hR₂ (fun z hz ↦ hz) _ _ hF ht₁ ht₂ ht e lg) hv

/-- **The level-zero finite activity at the chamber along the common lift, with no premise but
the print's** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13288 at `k = 0`; the
input (b) of premise (ii)): at the chamber data (the `L`-blocks, `ℓ = L`, the phases `e^{iqτ₁B}`
of `P_L`, the antiperiodic seam `A_χ = seam (π / q)`, `q ≠ 0`), for a covering set `Ỹ` of
admissible span, a set `B` of covering sites on which the reduction is injective containing the
sites over the cubes within one of `Ỹ`, photon coordinates agreeing over the copy (the common
photon field, l.13271–13274), connection pairs `(𝒜_i, 𝒞_i)` whose lifts agree on the links meeting
`B` and a polymer set `Y` in the reduction of `Ỹ`, the signed generator map carries the level-zero
finite activity of the smaller torus at the projected photon family and `ζ₁ = (𝒜₁ + A_χ, 𝒞₁)` to
that of the top torus at its own family and `ζ₂ = (𝒜₂ + A_χ, 𝒞₂)` at the cube lift of `Y`.
`map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_of_columns` with its column
identity proved (`copySpinorMap_pairMap_levelZeroFluctuationField_chamber`). The window
conditions `2 ≤ L`, `M / L` odd, `4 L < M`, `3 M + L ≤ L M K'` are those of the level-zero walk
expansion (`levelZeroWindow_of_eq_pow` at `M = L^j`). NARROWER THAN THE PRINT: the photon family
only. -/
theorem map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_chamber
    {L M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] (hL : Odd L) (hL2 : 2 ≤ L)
    (hM : Odd M) (hK'' : Odd K'') (h : K' ∣ K'') (hLM : L ∣ M) (hoddM : Odd (M / L))
    (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K')) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {sc : ℕ} (hsc : sc = M)
    {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K''))) sc s)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ) {q : ℝ}
    (hq : q ≠ 0) (α : ℝ) (m' : ℂ)
    (z₁ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (z₂ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') → ℝ)
    {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    {B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B)
    (hz : ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ,
        cubeIndex M (L * K'') x ∈ Yt.image (latticeProj (L * K''))) →
      z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) = z₂ Υ)
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) → ℂ)
    (hζ : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
      𝒜₁ (linkLatticeProj _ l) = 𝒜₂ (linkLatticeProj _ l) ∧
        𝒞₁ (linkLatticeProj _ l) = 𝒞₂ (linkLatticeProj _ l))
    {Y : Finset (Fin 3 → ZMod (L * K'))} (hY : Y ⊆ Yt.image (latticeProj (L * K'))) :
    copyAlgMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) B sc s
        (levelZeroFiniteActivity γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α L m'
          (projectedFluctuationFamily hL h
            (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) z₁)
          (connectedPolymers (L * K'))
          (𝒜₁ + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K')))
          (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), 𝒞₁) Y) =
      levelZeroFiniteActivity γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K''))))
          (fun x ↦ torusCoarse L (M * K'') (torusCoarse (L ^ 0) (L * (M * K'')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) L 1 ZMod.torusLift) q α L m'
          (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE z₂)
          (connectedPolymers (L * K''))
          (𝒜₂ + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'')))
          (fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), 𝒞₂)
          (Y.image (copyLift (mul_dvd_mul_left L h) Yt)) := by
  subst hsc
  exact map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_of_columns hL hM hK'' h
    hLM bE rfl γ w ρ _ _ m Γ bL _ _ q α m' z₁ z₂ hadm hB hBY hz _ _ hY
    (copySpinorMap_pairMap_levelZeroFluctuationField_chamber hL hL2 hLM hoddM h4 h3 h γ w ρ m Γ
      bL hq α hadm hB hBY 𝒜₁ 𝒞₁ 𝒜₂ 𝒞₂ hζ hY)

end AbelianGauge
