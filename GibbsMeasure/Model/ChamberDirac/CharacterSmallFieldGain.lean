/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CharacterDeterminant

/-!
# FBM1 Proposition 6.2 at a boundary character

QED3 runs FBM1's chamber analysis with any unitary boundary character (`QED3/QED3.tex` 31a47c5
l.6428–6431); on the torus the character is the flat seam connection `A_χ = seam α`
(`ChamberDirac/BoundaryCharacter`), and FBM1's terms at the character are the carrier's
total-connection terms at `A + A_χ` (`ChamberDirac/CharacterDeterminant`, the corrected quotient
after the counterexample QED3-CHAR-EVENNESS). This file proves the small-field gain
(`prop:determinant-small-field-gain` l.8444–8502) for these terms on the carrier's cornered
convention, at level zero and at every depth `k₀ ≥ 1`, with one tuple of constants.

The proof follows the source's two cases. For a large polymer (`d_M(X) > v_k / 4`) both terms are
bounded by Proposition 6.1 at the character
(`exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level`). For a small polymer the
source's nonwrapping box `W` (l.8455–8463) carries the seam as a real gradient
(`exists_seam_eq_gradient_of_cubeIndex`), so local gauge invariance removes the character
(`symmetrizedTerm_localDeterminantZero_add_seam_eq_of_corner`,
`symmetrizedTerm_localDeterminantC_add_seam_eq_of_corner`) and the periodic gain applies
(`exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_forall_level`).

## Main results

* `LatticeGauge.Abelian.exists_seam_eq_gradient_of_cubeIndex`: the seam connection is a real
  gradient on the links based in the cubes of a set lifting into a box that does not wrap.
* `AffineSignedPerm.ceil_add_three_le_of_le_div_four`: eq:determinant-gain-conditions give the
  box room `⌈d_M(X)⌉ + 3 ≤ ℓ / M` for `d_M(X) ≤ v / 4`.
* `AffineSignedPerm.symmetrizedTerm_localDeterminantZero_add_seam_eq_of_corner`,
  `AffineSignedPerm.symmetrizedTerm_localDeterminantC_add_seam_eq_of_corner`: on such a set the
  symmetrized terms do not see the character, `E^d(X, A + A_χ) = E^d(X, A)`.
* `AffineSignedPerm.exists_chargeCeiling_norm_symmetrizedTerm_add_seam_sub_le_forall_level`:
  reduction of FBM1 Proposition 6.2 at every level and every boundary character, cornered.

Home (later): `exists_seam_eq_gradient_of_cubeIndex` next to `exists_gradient_eq_seam`
(`ChamberDirac/BoundaryCharacter`); `ceil_add_three_le_of_le_div_four` next to
`mul_rpow_add_rpow_le_of_mul_le_one` (`ChamberDirac/DeterminantSmallFieldGain`); the two
`_add_seam_eq_of_corner` lemmas next to `symmetrizedTerm_localDeterminantZero_add_seam_translate`
and `symmetrizedTerm_localDeterminantC_add_seam_translate` (`ChamberDirac/CharacterDeterminant`).

## References

* FBM1: *Chamber fermion locality and local integration* (QED3/OLD/Submanuscripts), §6.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell CubicalCochain EuclideanSpace LatticeGauge
open LatticeGauge.Abelian ZMod Complex SimpleGraph AbelianGauge.Extraction
open scoped Kronecker

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The seam is a gradient on the box of a set of cubes** (QED3.tex 31a47c5 l.8455–8463, the
nonwrapping box `W`): on `(ℤ/m)^ι`, `m = s K`, if the cubes of side `s` of `X` lift into
`∏ [qᵢ, qᵢ + D]` and `s (D + 1) + 2 ≤ m`, the seam connection of real coefficients `α` is the
gradient of a real potential on every link based in a cube of `X`: these links lie in the box with
corner `s q` and `s (D + 1) + 1` sites per side (`exists_eq_cornerBoxSite_of_cubeIndex_eq`), which
misses the value `s qᵢ - 1` of each coordinate (`exists_gradient_eq_seam`). -/
theorem exists_seam_eq_gradient_of_cubeIndex {m s K : ℕ} [NeZero m] (hm : s * K = m)
    (α : Set.powersetCard ι 1 → ℝ) {X : Set (ι → ZMod K)} {q : ι → ℤ} {D : ℕ}
    (hℓ : s * (D + 1) + 2 ≤ m)
    (hX : ∀ x ∈ X, ∃ z : ι → ℤ, (fun i ↦ (z i : ZMod K)) = x ∧
      ∀ i, q i ≤ z i ∧ z i - q i ≤ D) :
    ∃ ω : (ι → ZMod m) → ℝ, ∀ x, cubeIndex s K x ∈ X → ∀ μ,
      seam (n := fun _ ↦ m) α (linkEquiv (x, μ)) = gradient (Pi.single · 1) ω ⟨x, μ⟩ := by
  set c : ι → ZMod m := fun i ↦ ((s * q i : ℤ) : ZMod m) with hc
  obtain ⟨ω, hω⟩ := exists_gradient_eq_seam α
    (W := {y | ∀ i, ∃ j : ℕ, j ≤ s * (D + 1) ∧ y i = c i + (j : ZMod m)}) fun μ ↦
      ⟨c μ - 1, fun y hy h ↦ by
        obtain ⟨j, hj, hyj⟩ := hy μ
        have h0 : ((j + 1 : ℕ) : ZMod m) = 0 := by
          push_cast
          linear_combination h - hyj
        have hd := (ZMod.natCast_eq_zero_iff _ _).1 h0
        have := Nat.le_of_dvd (Nat.succ_pos j) hd
        omega⟩
  refine ⟨ω, fun x hx μ ↦ ?_⟩
  obtain ⟨z, hz, hq⟩ := hX _ hx
  obtain ⟨j, rfl, hj⟩ := exists_eq_cornerBoxSite_of_cubeIndex_eq hm hq hz.symm
  refine hω _ (fun i ↦ ⟨j i, by have := hj i; omega, rfl⟩) μ fun i ↦ ?_
  by_cases hi : i = μ
  · subst hi
    refine ⟨j i + 1, by have := hj i; omega, ?_⟩
    simp only [Pi.add_apply, Pi.single_eq_same]
    push_cast
    ring
  · exact ⟨j i, by have := hj i; omega, by
      simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]⟩

end LatticeGauge.Abelian

namespace AffineSignedPerm

/-- **The room of the small-polymer box** (QED3.tex 31a47c5 l.8455–8463 under
eq:determinant-gain-conditions l.8436–8441): if `M K = ℓ`, `v ≥ 9`, `M v² ≤ ℓ` and
`0 ≤ d ≤ v / 4`, then `⌈d⌉ + 3 ≤ K`. -/
theorem ceil_add_three_le_of_le_div_four {M K ℓ : ℕ} (hMK : M * K = ℓ) (hM : 0 < M) {d v : ℝ}
    (hd0 : 0 ≤ d) (hd : d ≤ v / 4) (hv : 9 ≤ v) (hℓ : (M : ℝ) * v ^ 2 ≤ ℓ) : ⌈d⌉₊ + 3 ≤ K := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hvK : v ^ 2 ≤ K := le_of_mul_le_mul_left
    (hℓ.trans_eq (by rw [← hMK]; push_cast; ring)) hMr
  have hD := Nat.ceil_lt_add_one hd0
  have : ((⌈d⌉₊ + 3 : ℕ) : ℝ) ≤ K := by
    push_cast
    nlinarith
  exact_mod_cast this

section SeamBox

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (Γ : Matrix s s ℂ)

/-- **`E^d₀` does not see the character on a small polymer** (QED3.tex 31a47c5 l.8455–8463, the
small-polymer step of `prop:determinant-small-field-gain` at a boundary character): if the cubes
of `X` lift into a box `∏ [cᵢ, cᵢ + D]` with `D + 2 ≤ K`, then
`E^d₀(X, A + A_χ) = E^d₀(X, A)` for every connection `A` and every real seam connection
`A_χ = seam α`. Proof: on the links based in the cubes of `X` the seam is a real gradient
(`exists_seam_eq_gradient_of_cubeIndex`), and `E^d₀(X, ·)` is locally gauge invariant
(`symmetrizedTerm_localDeterminantZero_levelZero_gauge_of_near`). -/
theorem symmetrizedTerm_localDeterminantZero_add_seam_eq_of_corner {L N' : ℕ} [NeZero L]
    [NeZero N'] (hL : Odd L) (bL e : ℝ) {sc K : ℕ} [NeZero K]
    (hNK : sc * K = L ^ 0 * (L * N')) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) (hsc : 4 * L < sc)
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ) {X : Finset (Fin (n + 1) → ZMod K)}
    {c : Fin (n + 1) → ℤ} {D : ℕ} (hDK : D + 2 ≤ K)
    (hX : ∀ x ∈ X, ∃ z : Fin (n + 1) → ℤ, (fun i ↦ (z i : ZMod K)) = x ∧
      ∀ i, c i ≤ z i ∧ z i - c i ≤ D)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    symmetrizedTerm (fun B ↦ localDeterminantZero
        (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ w ρ M (expLinkC e B) +
          (bL : ℂ) • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
          (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M Γ bL sc (expLinkC e B)
          (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours k)
          X))
      (A + fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)) =
    symmetrizedTerm (fun B ↦ localDeterminantZero
        (chamberDiracC (torusCast (L ^ 0 * (L * N'))) γ w ρ M (expLinkC e B) +
          (bL : ℂ) • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
          (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)) (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L M Γ bL sc (expLinkC e B)
          (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B) (fun k ↦ cubeNeighbours k)
          X)) A := by
  have hℓ : sc * (D + 1) + 2 ≤ L ^ 0 * (L * N') := by
    have h2 : 2 ≤ sc := by have := NeZero.pos L; omega
    rw [← hNK]
    calc sc * (D + 1) + 2 ≤ sc * (D + 1) + sc := by omega
      _ = sc * (D + 2) := by ring
      _ ≤ sc * K := Nat.mul_le_mul_left _ hDK
  obtain ⟨ω, hω⟩ := exists_seam_eq_gradient_of_cubeIndex hNK α (X := (X : Set _)) hℓ hX
  have hβt := isTorusBlocks_levelZero (ι := Fin (n + 1)) (L := L) (N' := N')
  have hnear : ∀ k, cubeNeighbours k ⊆ X → ∀ x μ,
      (∃ x', torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x') =
        torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) ∧
          x' ∈ cubeSites sc K (cubeNeighbours k)) →
      linkEquiv (x, μ) ∈ {l : CubicalCell (Fin (n + 1) → ZMod (L ^ 0 * (L * N'))) (Fin (n + 1)) 1 |
        cubeIndex sc K (linkEquiv.symm l).1 ∈ X} := by
    rintro k hk x μ ⟨x', hb, hx'⟩
    rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply, ← cubeIndex_eq_of_block_eq hdvd hβt hb]
    exact hk hx'
  refine (symmetrizedTerm_localDeterminantZero_levelZero_gauge_of_near γ w ρ M Γ bL hNK hdvd hodd
    hN3 hsc hβt hL (torusCast_torusLift _) (fun x x' h ↦ blockIndex_torusLift_eq_of_levelZero h)
    (fun z x h ↦ levelZero_torusCast_eq_of_blockIndex_eq h) e (fun k ↦ cubeNeighbours k) X _
    hnear ω fun l hl ↦ ?_).symm
  obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective l
  rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at hl
  rw [Pi.add_apply, Equiv.symm_apply_apply, torusCast_single, hω x hl μ,
    show gradient (Pi.single · 1) ω ⟨x, μ⟩ = ω (x + Pi.single μ 1) - ω x from rfl]
  push_cast
  ring

/-- **`E^d_{k₀}` does not see the character on a small polymer** (QED3.tex 31a47c5 l.8455–8463,
the small-polymer step of `prop:determinant-small-field-gain` at depth `k₀` and a boundary
character): if the cubes of `X` lift into a box `∏ [cᵢ, cᵢ + D]` with `D + 2 ≤ K`, then
`E^d_{k₀}(X, A + A_χ) = E^d_{k₀}(X, A)` with FBM1's transported coarse mean, for every connection
`A` and every real seam connection `A_χ = seam α` (`exists_seam_eq_gradient_of_cubeIndex`,
`symmetrizedTerm_localDeterminantC_coarseTransportMap_gauge_of_near`). -/
theorem symmetrizedTerm_localDeterminantC_add_seam_eq_of_corner {L N' k₀ : ℕ} [NeZero L]
    [NeZero N'] (hL : Odd L) {sc K : ℕ} [NeZero K]
    (hNK : sc * K = L ^ k₀ * (L * N')) (hdvd : L * L ^ k₀ ∣ sc) (hodd : Odd (sc / (L * L ^ k₀)))
    (hN3 : 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N')) (hsc : 4 * (L * L ^ k₀) < sc)
    (b bL e : ℝ) (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ) {X : Finset (Fin (n + 1) → ZMod K)}
    {c : Fin (n + 1) → ℤ} {D : ℕ} (hDK : D + 2 ≤ K)
    (hX : ∀ x ∈ X, ∃ z : Fin (n + 1) → ℤ, (fun i ↦ (z i : ZMod K)) = x ∧
      ∀ i, c i ≤ z i ∧ z i - c i ≤ D)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℂ) :
    symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
        (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) M sc Γ b bL e k₀ torusLift (1 ⊗ₖ Γ)
        (blockMeanUnits (torusCoarse L N')
          (expPhaseC e (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
        (fun k ↦ cubeNeighbours k) X B)
      (A + fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ)) =
    symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
        (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) M sc Γ b bL e k₀ torusLift (1 ⊗ₖ Γ)
        (blockMeanUnits (torusCoarse L N')
          (expPhaseC e (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
        (fun k ↦ cubeNeighbours k) X B) A := by
  have hℓ : sc * (D + 1) + 2 ≤ L ^ k₀ * (L * N') := by
    have h2 : 2 ≤ sc := by
      have := Nat.mul_pos (NeZero.pos L) (pow_pos (NeZero.pos L) k₀)
      omega
    rw [← hNK]
    calc sc * (D + 1) + 2 ≤ sc * (D + 1) + sc := by omega
      _ = sc * (D + 2) := by ring
      _ ≤ sc * K := Nat.mul_le_mul_left _ hDK
  obtain ⟨ω, hω⟩ := exists_seam_eq_gradient_of_cubeIndex hNK α (X := (X : Set _)) hℓ hX
  have hβt := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin (n + 1)) (L ^ k₀) L N'
  have hnear : ∀ k, cubeNeighbours k ⊆ X → ∀ x μ,
      (∃ x', torusCoarse L N' (torusCoarse (L ^ k₀) (L * N') x') =
        torusCoarse L N' (torusCoarse (L ^ k₀) (L * N') x) ∧
          x' ∈ cubeSites sc K (cubeNeighbours k)) →
      linkEquiv (x, μ) ∈
        {l : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 |
          cubeIndex sc K (linkEquiv.symm l).1 ∈ X} := by
    rintro k hk x μ ⟨x', hb, hx'⟩
    rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply, ← cubeIndex_eq_of_block_eq hdvd hβt hb]
    exact hk hx'
  refine (symmetrizedTerm_localDeterminantC_coarseTransportMap_gauge_of_near γ w ρ hL hNK hdvd
    hodd hN3 hsc M Γ b bL e (fun k ↦ cubeNeighbours k) X _ hnear ω fun l hl ↦ ?_).symm
  obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective l
  rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at hl
  rw [Pi.add_apply, Equiv.symm_apply_apply, torusCast_single, hω x hl μ,
    show gradient (Pi.single · 1) ω ⟨x, μ⟩ = ω (x + Pi.single μ 1) - ω x from rfl]
  push_cast
  ring

end SeamBox

/-! ### FBM1 Proposition 6.2 at a boundary character -/

section AllLevels

variable (ρ : ℝ)

/-- **Reduction of FBM1 Proposition 6.2 at every level and every boundary character, on the
carrier's cornered convention** (QED3.tex 31a47c5 `prop:determinant-small-field-gain`,
eq:determinant-small-field-gain l.8444–8450, at the characters of l.6428–6431, FBM1's data: doubled
Pauli matrices, `γ₅ = fromBlocks 0 1 1 0`, odd `L ≥ 5`, `0 < ρ ≤ 1`, `b = 1`, `b_L = b / L`, running
`b_{k₀}`; NOT the source statement: the carrier's cornered blocks, `M`-cubes and phases in place
of FBM1's centred ones (the centred statement:
`exists_chargeCeiling_centred_norm_symmetrizedTerm_add_sub_le_forall_level`), and a CORRECTED
theorem after a counterexample: at a non-real character `E^d` is the total-connection term of
`exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level`, with parity in the total
connection, not the source's fixed-character term, Divergences QED3-CHAR-EVENNESS).
For every real `α` (the character `χ_ν = e^{i e α {ν}}`) and the seam
connection `A_χ = seam α`, at QED3's torus size (l.7208–7209), under eq:determinant-gain-conditions
(l.8436–8441) at `M = sc` (level zero) and `M = sc / L^{k₀}` (depth `k₀ ≥ 1`), for `𝒜 ∈ R̃_k`
(`gaugeDomain`, `□† = □^{∼L}`, `R = L M`, bounds `e^{-3/4+iε}`, any Hölder exponent `θ`), `𝒞 ∈ 𝔛_k`
(`differenceDomain`) and `X ∈ 𝒫_k` (face-connected),
`|E^d(X, 𝒜 + 𝒞 + A_χ) - E^d(X, 𝒞 + A_χ)| ≤ 8 C_d M³ e^{1/4} e^{-κ d_M(X)}` with FBM1's
`C_d = 16 c_X C_w max{π/2 b e (1 + 2e), 2 + 58 e + b e}` at `b = 1`, `c_X = 54`, and the calibrated
`C_w = 64 K_pol max{C^F, 116 C_P^ph M^{402 α₀}, 4 e^{2γ_w} M^{27 α₀}}`, for every
`C^F ≥ 32 a' e^{27 (κ + 2)}`, `C_P^ph` and `γ_w ≥ 0`, for every Hölder exponent `0 < α_h < 1`
(l.6944), with one tuple `(γd, a', ē₀)` for all levels and characters: `a'` satisfies FBM1's
eq:zero-row-bounds (l.7146–7161, both bounds, at `k = 0` also in `N_γ^ker` of the kernel
`48 F⁻¹` of the chamber measure, l.6450–6452) at the rate `γd` in
the Euclidean spinor norm of l.7783 over every translate of the blocks and at every unitary
character (`IsZeroRowConstant`, `exists_isZeroRowConstant`; at `t = 0` and the character `e • α`
its zero-field operators are this statement's operators at `𝒜 = 𝒞 = 0`, the total connection
`A_χ`: `levelZeroDiracAt_seam_connection`, `blockedChamberDiracC_seam_connection`), and the
threshold is FBM1's `M ≥ M_F(a', C_V, κ + 2)` (`fermionThreshold`, eq:constants-M l.20907–20918,
printed `C_V = 2 e (42 + 6 b)` at `b = 1`, l.7167; FBM1's `κ' = κ + 2 κ₀ + 3 ≥ κ + 2`, l.8242 and
l.7515). At the real characters `χ_ν = ±1` the left side is the printed fixed-character difference
(`symmetrizedTerm_localDeterminantZero_add_seam`, `symmetrizedTerm_localDeterminantC_add_seam`).
Proof: the source's two cases. If `d_M(X) > v / 4`, `𝒜 + 𝒞, 𝒞 ∈ G̃_k`
(`isLocallyGaugeBounded_add_of_mem_gaugeDomain`, `isLocallyGaugeBounded_of_mem_differenceDomain`)
and the bound of Proposition 6.1 at the character at both total connections
(`norm_sub_le_eight_mul_rpow_quarter_mul_exp_of_lt`). If `d_M(X) ≤ v / 4`, the box of `X`
(`exists_corner_of_torusFreeTreeLength_le`, `ceil_add_three_le_of_le_div_four`) carries `A_χ` as a
real gradient, so `E^d(X, · + A_χ) = E^d(X, ·)` there
(`symmetrizedTerm_localDeterminantZero_add_seam_eq_of_corner`,
`symmetrizedTerm_localDeterminantC_add_seam_eq_of_corner`) and the periodic gain applies
(`exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_forall_level`). -/
theorem exists_chargeCeiling_norm_symmetrizedTerm_add_seam_sub_le_forall_level (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε) {αh : ℝ}
    (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧
      (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
      ∀ κ : ℝ, 0 ≤ κ → ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ CF CPph γw : ℝ,
      0 ≤ γw → 32 * a' * Real.exp (27 * (κ + 2)) ≤ CF →
      (∀ (N' : ℕ) [NeZero N'], ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
        ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
        3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc →
        fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κ + 2) ≤ (sc : ℝ) →
        L * sc ∣ L * N' → Odd ((L * N') / (L * sc)) → 13 ≤ (L * N') / (L * sc) →
        ∀ e : ℝ, 0 < e → e ≤ ē₀ → 9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
        8 * (sc : ℝ) * (-Real.log e / 4 + 4) * e ^ ε ≤ 1 →
        (sc : ℝ) * (-Real.log e) ^ 2 ≤ ((L * N' : ℕ) : ℝ) →
        ∀ (θ : ℝ) (𝒜 𝒞 : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
        (fun l ↦ 𝒜 (LatticeLink.equivCubicalCell l)) ∈ gaugeDomain (L ^ 0) (L * N') sc
          ((L * sc : ℕ) : ℝ) θ (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) →
        (fun l ↦ 𝒞 (LatticeLink.equivCubicalCell l)) ∈ differenceDomain (L ^ 0)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ α : Set.powersetCard (Fin 3) 1 → ℝ,
        let Aχ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ :=
          fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)
        let Et : Finset (Fin 3 → ZMod K) →
            (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun Z B ↦
          localDeterminantZero (chamberDiracC (torusCast (L ^ 0 * (L * N')))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (expLinkC e B) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1))
            (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B))
            (1 ⊗ₖ fromBlocks 0 1 1 0)
            (levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ (torusCast _)
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
              (L : ℝ)⁻¹ sc (expLinkC e B)
              (expPhaseC e (nestedPhaseMap (torusCast _) L 1 torusLift) B)
              (fun k ↦ cubeNeighbours k) Z)
        ∀ X : Finset (Fin 3 → ZMod K),
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
        ‖symmetrizedTerm (Et X) (𝒜 + 𝒞 + Aχ) - symmetrizedTerm (Et X) (𝒞 + Aχ)‖ ≤
          8 * (16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * (sc : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * (sc : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1)) * (sc : ℝ) ^ 3 *
            e ^ (1 / 4 : ℝ) * Real.exp (-(κ * AbelianGauge.Polymer.size K X))) ∧
      (∀ (N' k₀ : ℕ) [NeZero N'], 1 ≤ k₀ → ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
        ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
        Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
        4 * (L * L ^ k₀) < sc →
        fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κ + 2) ≤ ((sc / L ^ k₀ : ℕ) : ℝ) →
        L * (sc / L ^ k₀) ∣ L * N' → Odd ((L * N') / (L * (sc / L ^ k₀))) →
        13 ≤ (L * N') / (L * (sc / L ^ k₀)) →
        ∀ e : ℝ, 0 < e → e ≤ ē₀ → 9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
        8 * ((sc / L ^ k₀ : ℕ) : ℝ) * (-Real.log e / 4 + 4) * e ^ ε ≤ 1 →
        ((sc / L ^ k₀ : ℕ) : ℝ) * (-Real.log e) ^ 2 ≤ ((L * N' : ℕ) : ℝ) →
        ∀ (θ : ℝ) (𝒜 𝒞 : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
        (fun l ↦ 𝒜 (LatticeLink.equivCubicalCell l)) ∈ gaugeDomain (L ^ k₀) (L * N') (sc / L ^ k₀)
          ((L * (sc / L ^ k₀) : ℕ) : ℝ) θ (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
          (e ^ (-3 / 4 + 3 * ε)) →
        (fun l ↦ 𝒞 (LatticeLink.equivCubicalCell l)) ∈ differenceDomain (L ^ k₀)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ α : Set.powersetCard (Fin 3) 1 → ℝ,
        let Aχ : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ :=
          fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ)
        let Et : Finset (Fin 3 → ZMod K) →
            (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun Z B ↦
          localDeterminantC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
            (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
            (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc (fromBlocks 0 1 1 0)
            (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ e k₀ torusLift (1 ⊗ₖ fromBlocks 0 1 1 0)
            (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
            (fun k ↦ cubeNeighbours k) Z B
        ∀ X : Finset (Fin 3 → ZMod K),
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
        ‖symmetrizedTerm (Et X) (𝒜 + 𝒞 + Aχ) - symmetrizedTerm (Et X) (𝒞 + Aχ)‖ ≤
          8 * (16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1)) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
            e ^ (1 / 4 : ℝ) * Real.exp (-(κ * AbelianGauge.Polymer.size K X))) := by
  have hL1 : 1 < L := by omega
  have hγ : ∀ μ, (fromBlocks (pauli μ) 0 0 (-pauli μ)).IsHermitian := fun μ ↦
    (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg
  have hγγ := fromBlocks_neg_anticomm pauli_mul_add_pauli_mul
  have hs : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by simp
  have hΓ : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).IsHermitian :=
    IsHermitian.fromBlocks isHermitian_zero (by simp) isHermitian_zero
  have hΓΓ : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      fromBlocks 0 1 1 0 = 1 := by
    simp [fromBlocks_multiply, fromBlocks_one]
  have hanti : ∀ μ, (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      fromBlocks (pauli μ) 0 0 (-pauli μ) * fromBlocks 0 1 1 0 =
        -fromBlocks (pauli μ) 0 0 (-pauli μ) := fun μ ↦ by
    simp [fromBlocks_multiply, fromBlocks_neg]
  obtain ⟨a₁, ha₁, M₁, H₁⟩ := exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_forall_level
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ρ hs hγ hγγ hρ hρ1 L hL hL5 hε
  obtain ⟨_, _, _, _, _, _, _, _, _, γd, _, a₂, _, hγd, ha₂, Z, H₂⟩ :=
    exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level ρ hρ hρ1 L hL hL1 hε
      hαh0 hαh1
  have hCV : (0 : ℝ) < 2 * Real.exp 1 * (42 + 6 * 1) := by positivity
  set a'' := max a₂ (max a₁ (M₁ / (108 * Real.pi * (2 * Real.exp 1 * (42 + 6 * 1))))) with ha''
  have h2 : a₂ ≤ a'' := le_max_left _ _
  have h1 : a₁ ≤ a'' := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : M₁ / (108 * Real.pi * (2 * Real.exp 1 * (42 + 6 * 1))) ≤ a'' :=
    (le_max_right _ _).trans (le_max_right _ _)
  have ha'' : 0 ≤ a'' := ha₂.trans h2
  refine ⟨γd, hγd, a'', ha'', fun t ↦ (Z t).mono_right ρ h2, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₁, hē₁, H₁⟩ := H₁ κ hκ
  obtain ⟨ē₂, hē₂, H₂⟩ := H₂ κ hκ (κ + 2) le_rfl
  have hA₁ : 32 * a₁ * Real.exp (27 * (κ + 2)) ≤ 32 * a'' * Real.exp (27 * (κ + 2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (Real.exp_pos _).le
  have hA₂ : 32 * a₂ * Real.exp (27 * (κ + 2)) ≤ 32 * a'' * Real.exp (27 * (κ + 2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (Real.exp_pos _).le
  have hP : 0 ≤ max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
      (2 + 58 * Real.exp 1 + Real.exp 1) := le_max_of_le_left (by positivity)
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun CF CPph γw hγw hCF ↦ ⟨fun N' _ m hm0 hm1 sc K
    _ hNK hdvd hodd hN3 hsc hM hLM hoddM h13 e he he₀ hv heε hgain hℓ θ 𝒜 𝒞 h𝒜 h𝒞 α ↦ ?_,
    fun N' k₀ _ hk₀ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM hLM hoddM h13 e he he₀ hv heε hgain
      hℓ θ 𝒜 𝒞 h𝒜 h𝒞 α ↦ ?_⟩⟩
  · intro Aχ Et X hX
    have hCF0 : 0 ≤ CF := (by positivity : (0 : ℝ) ≤ 32 * a'' *
      Real.exp (27 * (κ + 2))).trans hCF
    by_cases hd : -Real.log e / 4 < AbelianGauge.Polymer.size K X
    · have hθ := rpow_add_rpow_le_rpow_of_le_neg_log he hv heε
      have ht₁ : 0 ≤ e ^ (-1 + 2 * ε) := Real.rpow_nonneg he.le _
      have hR : ((5 * sc : ℕ) : ℝ) ≤ ((L * sc : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right _ hL5
      have hG₁ := isLocallyGaugeBounded_add_of_mem_gaugeDomain h𝒜 h𝒞 hR ht₁ hθ
      have hG₀ := isLocallyGaugeBounded_of_mem_differenceDomain (N := L * N') (M := sc)
        (R := ((5 * sc : ℕ) : ℝ)) h𝒞 ht₁ (by linarith [Real.rpow_nonneg he.le (-3 / 4 + ε)])
      have h₁ := (((H₂ CF CPph γw hγw (hA₂.trans hCF)).1 N' m hm0 hm1 sc K hNK hdvd hodd hN3
        hsc ((fermionThreshold_mono hCV.le ha₂ h2).trans hM) hLM hoddM h13
        e he (he₀.trans (min_le_right _ _))
        (𝒜 + 𝒞) hG₁ α).2.2.2.1 X hX).2.1
      have h₀ := (((H₂ CF CPph γw hγw (hA₂.trans hCF)).1 N' m hm0 hm1 sc K hNK hdvd hodd hN3
        hsc ((fermionThreshold_mono hCV.le ha₂ h2).trans hM) hLM hoddM h13
        e he (he₀.trans (min_le_right _ _))
        𝒞 hG₀ α).2.2.2.1 X hX).2.1
      have hK : 0 ≤ 16 * 54 * (64 * (72 ^ 54 / 36) * max CF
          (max (116 * CPph * (sc : ℝ) ^ (402 * (1 / 54 : ℝ)))
            (4 * Real.exp (2 * γw) * (sc : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
          max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
            (2 + 58 * Real.exp 1 + Real.exp 1) * (sc : ℝ) ^ 3 := by positivity
      exact (norm_sub_le_eight_mul_rpow_quarter_mul_exp_of_lt he hK hd h₁ h₀).trans_eq (by ring)
    · have hK3 := ceil_add_three_le_of_le_div_four (M := sc) (ℓ := L * N')
        (by rw [hNK, pow_zero, one_mul]) (by omega) (AbelianGauge.Polymer.size_nonneg X)
        (not_lt.1 hd) hv hℓ
      obtain ⟨c, hc⟩ := EuclideanSpace.exists_corner_of_torusFreeTreeLength_le
        (torusFreeTreeLength_le_ofReal_of_size_le hX (Nat.le_ceil _))
      have hc' : ∀ x ∈ X, ∃ z : Fin 3 → ℤ, (fun i ↦ (z i : ZMod K)) = x ∧
          ∀ i, c i ≤ z i ∧ z i - c i ≤ ((⌈AbelianGauge.Polymer.size K X⌉₊ + 1 : ℕ) : ℤ) :=
        fun x hx ↦ (hc x hx).imp fun z hz ↦ ⟨hz.1, fun i ↦ ⟨(hz.2 i).1, by
          push_cast
          exact (hz.2 i).2⟩⟩
      have hDK : ⌈AbelianGauge.Polymer.size K X⌉₊ + 1 + 2 ≤ K := by omega
      have e₁ : symmetrizedTerm (Et X) (𝒜 + 𝒞 + Aχ) = symmetrizedTerm (Et X) (𝒜 + 𝒞) :=
        symmetrizedTerm_localDeterminantZero_add_seam_eq_of_corner _ _ ρ _ _ hL _ e hNK hdvd hodd
          hN3 hsc α hDK hc' (𝒜 + 𝒞)
      have e₀ : symmetrizedTerm (Et X) (𝒞 + Aχ) = symmetrizedTerm (Et X) 𝒞 :=
        symmetrizedTerm_localDeterminantZero_add_seam_eq_of_corner _ _ ρ _ _ hL _ e hNK hdvd hodd
          hN3 hsc α hDK hc' 𝒞
      rw [e₁, e₀]
      exact (H₁ CF CPph γw (hA₁.trans hCF)).1 N' _ hΓ hΓΓ hanti m hm0 hm1 sc K hNK hdvd hodd hN3
        hsc (mul_exp_le_of_fermionThreshold_le hCV ha'' h3 le_rfl hM)
        e he (he₀.trans (min_le_left _ _)) hv heε hgain hℓ θ 𝒜 𝒞
        h𝒜 h𝒞 X hX
  · intro Aχ Et X hX
    have hCF0 : 0 ≤ CF := (by positivity : (0 : ℝ) ≤ 32 * a'' *
      Real.exp (27 * (κ + 2))).trans hCF
    have hLk : 0 < L ^ k₀ := pow_pos (NeZero.pos L) k₀
    have hsc' : sc = L ^ k₀ * (sc / L ^ k₀) :=
      (Nat.mul_div_cancel' ((Dvd.intro_left L rfl).trans hdvd)).symm
    by_cases hd : -Real.log e / 4 < AbelianGauge.Polymer.size K X
    · have hθ := rpow_add_rpow_le_rpow_of_le_neg_log he hv heε
      have ht₁ : 0 ≤ e ^ (-1 + 2 * ε) := Real.rpow_nonneg he.le _
      have hR : ((5 * (sc / L ^ k₀) : ℕ) : ℝ) ≤ ((L * (sc / L ^ k₀) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right _ hL5
      have hG₁ := isLocallyGaugeBounded_add_of_mem_gaugeDomain h𝒜 h𝒞 hR ht₁ hθ
      have hG₀ := isLocallyGaugeBounded_of_mem_differenceDomain (N := L * N')
        (M := sc / L ^ k₀) (R := ((5 * (sc / L ^ k₀) : ℕ) : ℝ)) h𝒞 ht₁
        (by linarith [Real.rpow_nonneg he.le (-3 / 4 + ε)])
      have h₁ := (((H₂ CF CPph γw hγw (hA₂.trans hCF)).2 N' k₀ hk₀ m hm0 hm1 sc K hNK hdvd hodd
        hN3 hsc ((fermionThreshold_mono hCV.le ha₂ h2).trans hM) hLM hoddM h13
        e he (he₀.trans (min_le_right _ _))
        (𝒜 + 𝒞) hG₁ α).2.2.2.2.1 X hX).2.1
      have h₀ := (((H₂ CF CPph γw hγw (hA₂.trans hCF)).2 N' k₀ hk₀ m hm0 hm1 sc K hNK hdvd hodd
        hN3 hsc ((fermionThreshold_mono hCV.le ha₂ h2).trans hM) hLM hoddM h13
        e he (he₀.trans (min_le_right _ _))
        𝒞 hG₀ α).2.2.2.2.1 X hX).2.1
      have hK : 0 ≤ 16 * 54 * (64 * (72 ^ 54 / 36) * max CF
          (max (116 * CPph * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (402 * (1 / 54 : ℝ)))
            (4 * Real.exp (2 * γw) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
          max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
            (2 + 58 * Real.exp 1 + Real.exp 1) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 := by positivity
      exact (norm_sub_le_eight_mul_rpow_quarter_mul_exp_of_lt he hK hd h₁ h₀).trans_eq (by ring)
    · have hMpos : 0 < sc / L ^ k₀ := Nat.div_pos (by nlinarith) hLk
      have hMK : (sc / L ^ k₀) * K = L * N' := by
        refine Nat.eq_of_mul_eq_mul_left hLk ?_
        rw [← mul_assoc, ← hsc', hNK]
      have hK3 := ceil_add_three_le_of_le_div_four hMK hMpos (AbelianGauge.Polymer.size_nonneg X)
        (not_lt.1 hd) hv hℓ
      obtain ⟨c, hc⟩ := EuclideanSpace.exists_corner_of_torusFreeTreeLength_le
        (torusFreeTreeLength_le_ofReal_of_size_le hX (Nat.le_ceil _))
      have hc' : ∀ x ∈ X, ∃ z : Fin 3 → ℤ, (fun i ↦ (z i : ZMod K)) = x ∧
          ∀ i, c i ≤ z i ∧ z i - c i ≤ ((⌈AbelianGauge.Polymer.size K X⌉₊ + 1 : ℕ) : ℤ) :=
        fun x hx ↦ (hc x hx).imp fun z hz ↦ ⟨hz.1, fun i ↦ ⟨(hz.2 i).1, by
          push_cast
          exact (hz.2 i).2⟩⟩
      have hDK : ⌈AbelianGauge.Polymer.size K X⌉₊ + 1 + 2 ≤ K := by omega
      have e₁ : symmetrizedTerm (Et X) (𝒜 + 𝒞 + Aχ) = symmetrizedTerm (Et X) (𝒜 + 𝒞) :=
        symmetrizedTerm_localDeterminantC_add_seam_eq_of_corner _ _ ρ _ _ hL hNK hdvd hodd hN3 hsc
          _ _ e α hDK hc' (𝒜 + 𝒞)
      have e₀ : symmetrizedTerm (Et X) (𝒞 + Aχ) = symmetrizedTerm (Et X) 𝒞 :=
        symmetrizedTerm_localDeterminantC_add_seam_eq_of_corner _ _ ρ _ _ hL hNK hdvd hodd hN3 hsc
          _ _ e α hDK hc' 𝒞
      rw [e₁, e₀]
      exact (H₁ CF CPph γw (hA₁.trans hCF)).2 N' k₀ hk₀ _ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3
        hsc (mul_exp_le_of_fermionThreshold_le hCV ha'' h3 le_rfl hM)
        e he (he₀.trans (min_le_left _ _)) hv heε hgain hℓ θ 𝒜 𝒞
        h𝒜 h𝒞 X hX

end AllLevels

end AffineSignedPerm
