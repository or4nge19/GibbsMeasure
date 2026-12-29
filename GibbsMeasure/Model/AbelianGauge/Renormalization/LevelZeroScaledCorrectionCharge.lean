/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationLogarithmCharge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionReality

/-!
# The charge clause of the level-zero scaled correction `E_0^*`

The charge part of prop:rgnl-scaled-correction at `k = 0` (QED3.tex 31a47c5 l.12525–12528, proof
l.12583–12584: "Charge and reality commute with the real scaling"): `E_0^*` is charge symmetric,
`Cg E_0^*(Y; -𝒜, -𝒞) = E_0^*(Y; 𝒜, 𝒞)` for RN1's `Cg ψ = 𝖢 ψ̄`, `Cg ψ̄ = -𝖢 ψ`, `𝖢 = iγ₂`
(l.8652–8653), the clause `C` of `E_0^* ∈ K_1^{x,ℂ}`. `E_0^*` is the reblocking of `E_0^#` along
the real leg scaling `S_L` at the scaled connections, `E_0^#` read at `(𝒜_L + A_χ, 𝒞_L)` (the
fermion boundary character, l.948–949); `E_0^#` is charge symmetric on every domain
(`isChargeConjugate_levelZeroFluctuationLogarithm`).

* At the periodic character `α_χ = 0` the reblocking pattern (`IsChargeConjugate.reblockFamily`,
  `connectionScale_neg`, `chamberLegScaling_comp_chamberChargeConj`) applies directly.
* At a REAL character (`e^{2iqα_χ(I)} = 1` for every direction `I`, i.e. `χ = ±1`; the source's
  antiperiodic character `e^{iqα_χ} = -1` is the instance) on the odd torus: at `-ζ` the fermions
  read `-𝒜 + A_χ = -(𝒜 + A_χ) + 2 A_χ`, and `2 A_χ` is a period of the link field
  (`expLinkC_add_seam_add_seam`), of the phases (`nestedPhaseMap_seam_eq_zero`) and of the
  transports (`pairTransport_add_seam_add_seam_of_sq`), hence of `E_0^#`
  (`levelZeroFluctuationLogarithm_add_fst_of_period`). At a non-real character the identity would
  pair the character with its conjugate; it is not claimed.

## Main results

* `sq_pairTransport_seam_latticeProj`, `pairTransport_seam_mul_self_of_sq`,
  `pairTransport_add_seam_add_seam_of_sq`: the seam transports at a real character on the odd
  torus square to one, so `U_{B + 2 A_χ} = U_B` (the antiperiodic forms are
  `pairTransport_seam_mul_self`, `pairTransport_add_seam_add_seam`).
* `exp_sq_eq_one_of_antiperiodic`: the antiperiodic character is real.
* `chamberLegScaling_comp_chamberChargeConj`: `S_L` intertwines the charge conjugations.
* `isChargeConjugate_levelZeroScaledCorrection_of_isChargeConjugate`: the reblocking step
  (reduction to the charge symmetry of the seam-read `E_0^#`).
* `isTorusBlocks_torusCoarse_torusCoarse_pow_zero`: the step's `L`-blocks are aligned blocks.
* `isChargeConjugate_levelZeroScaledCorrection_zero_char`: `E_0^*` at `α_χ = 0` on every domain.
* `isChargeConjugate_levelZeroScaledCorrection_seam` (real character),
  `isChargeConjugate_levelZeroScaledCorrection_antiperiodic` (the printed character),
  `isChargeConjugate_extendFamily_restrictFamily_levelZeroScaledCorrection_seam` (the `K_1^{x,ℂ}`
  form on every level-`1` connection domain),
  `isChargeConjugate_levelZeroScaledCorrection_of_eq_pow` (printed data `M = L^j`),
  `exists_levelZeroScaledCorrection_chargeData` (witness).

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), prop:rgnl-symmetries
  (l.12255–12276, charge proof l.12388–12494), prop:rgnl-scaled-correction (l.12525–12545), proof
  l.12575–12585.
* [RN1] *Renormalization step*, §2.2 (QED3.tex l.8526–8669).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix ChamberDirac AffineSignedPerm

namespace AbelianGauge.Extraction

section RealCharacterTransport

open OddCover CubicalCochain ZMod

/-- **The seam transport on the cover at a real character squares to one** (the real-character
form of `pairTransport_seam_latticeProj`): if `e^{2iqα(I)} = 1` for every direction `I`, then for
a covering pair with `2 |z'_μ - z_μ| < K`, `U_{A_χ}(z mod K, z' mod K)² = 1`. On the cover the seam
is the gradient of `Ω(y) = ∑_μ α {μ} ⌊y_μ / K⌋` (`seam_torusCast_eq_gradient`), so each of the six
coordinate-order paths sums to `Ω(z') - Ω(z)` and the transport is `∏_μ (e^{iqα{μ}})^{d_μ}`. -/
theorem sq_pairTransport_seam_latticeProj {n K : ℕ} [NeZero K] {q : ℝ}
    {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ I, Complex.exp (Complex.I * q * α I) ^ 2 = 1)
    {z z' : Fin (n + 1) → ℤ} (h : ∀ μ, 2 * |z' μ - z μ| < K) :
    pairTransport q (fun l ↦ ((seam (n := fun _ ↦ K) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
        (latticeProj K z) (latticeProj K z') ^ 2 = 1 := by
  rw [pairTransport_latticeProj q _ h, LinearMap.complexExtend_apply]
  have hre : (fun l : LatticeLink (Fin (n + 1) → ℤ) (Fin (n + 1)) ↦
      (((seam (n := fun _ ↦ K) α (LatticeLink.equivCubicalCell (linkLatticeProj K l)) : ℝ) :
        ℂ)).re) = gradient (fun ν ↦ (Pi.single ν 1 : Fin (n + 1) → ℤ))
        (fun y ↦ ∑ μ, α (Set.powersetCard.ofSingleton μ) * ((y μ / (K : ℤ) : ℤ) : ℝ)) := by
    funext l
    rw [Complex.ofReal_re]
    exact seam_torusCast_eq_gradient α l
  have him : (fun l : LatticeLink (Fin (n + 1) → ℤ) (Fin (n + 1)) ↦
      (((seam (n := fun _ ↦ K) α (LatticeLink.equivCubicalCell (linkLatticeProj K l)) : ℝ) :
        ℂ)).im) = 0 := by
    funext l
    simp
  have hend : z + ∑ ν, (z' - z) ν • (Pi.single ν 1 : Fin (n + 1) → ℤ) = z' := by
    funext μ
    simp [Finset.sum_apply, Pi.single_apply]
  have key : ∀ (x : ℂ) (d : ℤ), Complex.exp x ^ 2 = 1 → Complex.exp (x * d) ^ 2 = 1 := by
    intro x d hx
    have h2 : Complex.exp (x + x) = 1 := by rw [Complex.exp_add, ← sq, hx]
    rw [sq, ← Complex.exp_add, show x * d + x * d = d * (x + x) by ring, Complex.exp_int_mul, h2,
      _root_.one_zpow]
  rw [hre, him, map_zero, contourSumₗ_gradient, hend, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum, Complex.exp_sum]
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun μ _ ↦ Eq.trans ?_
    (key (Complex.I * q * α (Set.powersetCard.ofSingleton μ)) (z' μ / (K : ℤ) - z μ / (K : ℤ))
      (hχ _))
  congr 2
  push_cast
  ring

/-- **The seam transport at a real character is a sign** (torus of odd side `K`): every pair has
`2 |(c' - c)_μ| < K` in the periodic offset, so `U_{A_χ}(c, c')² = 1`
(`sq_pairTransport_seam_latticeProj`; the antiperiodic form is `pairTransport_seam_mul_self`). -/
theorem pairTransport_seam_mul_self_of_sq {n K : ℕ} [NeZero K] (hK : Odd K) {q : ℝ}
    {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ I, Complex.exp (Complex.I * q * α I) ^ 2 = 1) (c c' : Fin (n + 1) → ZMod K) :
    pairTransport q (fun l ↦ ((seam (n := fun _ ↦ K) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
        c c' *
      pairTransport q
        (fun l ↦ ((seam (n := fun _ ↦ K) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) c c' =
      1 := by
  have h : ∀ μ, 2 * (c' μ - c μ).valMinAbs.natAbs < K := fun μ ↦ by
    have h1 := ZMod.natAbs_valMinAbs_le (c' μ - c μ)
    obtain ⟨j, hj⟩ := hK
    omega
  obtain ⟨z, rfl⟩ : ∃ z, latticeProj K z = c := ⟨torusLift c, torusCast_torusLift K c⟩
  obtain ⟨d, hd, rfl⟩ : ∃ d : Fin (n + 1) → ℤ, (∀ μ, 2 * |d μ| < K) ∧
      latticeProj K (z + d) = c' := by
    refine ⟨torusOffset (latticeProj K z) c', fun μ ↦ ?_, ?_⟩
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast h μ
    · funext μ
      simp [latticeProj, torusOffset, ZMod.coe_valMinAbs]
  have hd' : ∀ μ, 2 * |(z + d) μ - z μ| < K := fun μ ↦ by
    simpa only [Pi.add_apply, add_sub_cancel_left] using hd μ
  rw [← sq]
  exact sq_pairTransport_seam_latticeProj hχ hd'

/-- **The transports do not see `2 A_χ` at a real character** (odd torus side):
`U_{B + 2 A_χ}(c, c') = U_B(c, c') U_{A_χ}(c, c')² = U_B(c, c')` (`pairTransport_add`,
`pairTransport_seam_mul_self_of_sq`; the antiperiodic form is `pairTransport_add_seam_add_seam`). -/
theorem pairTransport_add_seam_add_seam_of_sq {n K : ℕ} [NeZero K] (hK : Odd K) {q : ℝ}
    {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ I, Complex.exp (Complex.I * q * α I) ^ 2 = 1)
    (B : LatticeLink (Fin (n + 1) → ZMod K) (Fin (n + 1)) → ℂ) (c c' : Fin (n + 1) → ZMod K) :
    pairTransport q (B + ((fun l ↦
        ((seam (n := fun _ ↦ K) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
        fun l ↦ ((seam (n := fun _ ↦ K) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) c c' =
      pairTransport q B c c' := by
  rw [pairTransport_add, pairTransport_add, pairTransport_seam_mul_self_of_sq hK hχ, mul_one]

end RealCharacterTransport

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction ExteriorAlgebra.WeightedEven EuclideanSpace

/-- **The antiperiodic character is real**: `e^{iqα{ν}} = -1` for every `ν` gives
`e^{2iqα(I)} = 1` for every direction `I` (every `I` is a singleton `{ν}`). -/
theorem exp_sq_eq_one_of_antiperiodic {n : ℕ} {q : ℝ} {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1) (I) :
    Complex.exp (Complex.I * q * α I) ^ 2 = 1 := by
  obtain ⟨μ, rfl⟩ := Set.powersetCard.ofSingleton.surjective I
  rw [hχ μ]
  norm_num

/-- **The step's `L`-blocks are aligned blocks of side `L`** (the hypothesis `hβ` of
`isChargeConjugate_levelZeroFluctuationLogarithm` at the step data): on `(ℤ/L^0 L N')^ι`,
`torusCoarse L N' ∘ torusCoarse (L^0) (L N')` has the blocks of side `L` as fibres
(`isTorusBlocks_torusCoarse_torusCoarse`, `L · L^0 = L`). -/
theorem isTorusBlocks_torusCoarse_torusCoarse_pow_zero {ι : Type*} (L N' : ℕ) [NeZero L]
    [NeZero N'] :
    IsTorusBlocks L fun x : ι → ZMod (L ^ 0 * (L * N')) ↦
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) := by
  have h := isTorusBlocks_torusCoarse_torusCoarse (ι := ι) (L ^ 0) L N'
  rwa [show L * L ^ 0 = L by rw [pow_zero, mul_one]] at h

section Reblock

/-- **The leg scaling intertwines the charge conjugations of two levels** ([RN1, proof of
prop:rg-activity-contraction]: scaling keeps the spin and the bar): `S_L ∘ Cg = Cg ∘ S_L` for
`Cg = chamberChargeConj C` (`chamberLegScaling_comp_legSpinSubst` at the bar swap), the premise
`hf` of `IsChargeConjugate.reblockFamily` at `k = 0`, where the old generators are the activity
legs (no restriction `funLeft`). -/
theorem chamberLegScaling_comp_chamberChargeConj {T T' sc sc' : ℕ} {s : Type*} [Fintype s]
    (hT : T = T') (hsc : sc ≤ sc') (L α : ℝ) (C : Matrix s s ℂ) :
    chamberLegScaling hT hsc L α ∘ₗ chamberChargeConj C =
      chamberChargeConj C ∘ₗ chamberLegScaling hT hsc L α :=
  chamberLegScaling_comp_legSpinSubst hT hsc L α (Equiv.swap 0 1) ![C, -C]

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The charge clause of `E_0^*` from that of the seam-read `E_0^#`** (REDUCTION; the reblocking
step of the charge part of prop:rgnl-scaled-correction at `k = 0`, QED3.tex 31a47c5 l.12528 and
l.12583–12584, "Charge and reality commute with the real scaling"): for any charge matrix `C`, any
datum and any character `α_χ`, if `(𝒜, 𝒞) ↦ E_0^#(X; 𝒜 + A_χ, 𝒞)` is charge symmetric for
`Cg = chamberChargeConj C` on `domF` and the connection scaling maps `dom'` into `domF`, then
`E_0^*` is charge symmetric on `dom'` (`IsChargeConjugate.reblockFamily`: `connectionScale_neg`,
`chamberLegScaling_comp_chamberChargeConj`). The missing fact is the premise `hE`; it is proved at
the step data by `isChargeConjugate_levelZeroScaledCorrection_zero_char` (`α_χ = 0`) and
`isChargeConjugate_levelZeroScaledCorrection_seam` (real character). -/
theorem isChargeConjugate_levelZeroScaledCorrection_of_isChargeConjugate
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ)
    [NeZero ℓ] (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (C : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    {domF : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L (L ^ 0) (M * K') ζ ∈ domF)
    (hE : IsChargeConjugate (chamberChargeConj C) domF fun X ζ ↦
      levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ X
        (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)) :
    IsChargeConjugate (chamberChargeConj C) dom'
      (levelZeroScaledCorrection γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 b p₀ wl 𝒴 Λ 𝒳') := by
  unfold levelZeroScaledCorrection
  exact hE.reblockFamily 𝒳' _ _ (connectionScale_neg L (L ^ 0) (M * K')) hdom
    (chamberLegScaling_comp_chamberChargeConj _ _ _ _ _)

end Reblock

section ZeroCharacter

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **[NL1, prop:rgnl-scaled-correction], the charge clause of `E_0^*` at the periodic
character** (QED3.tex 31a47c5 l.12525–12528 and l.12583–12584 at `k = 0`, `α_χ = 0`; the charge
requirement l.8652–8653 of `K_1^{x,ℂ}`): at the chamber spin matrices (any `Γ` in the slot of
`γ₅`), RN1's `Cg = chamberChargeConj (iγ₂)` and the step data (`p = torusCast`, the `L`-blocks
`torusCoarse L (MK') ∘ torusCoarse (L^0) (L MK')`, `ℓ = L`), with `2L ≤ L^0 M` and the source's
polymer families (all connected polymers, l.12012–12024), `Cg E_0^*(Y; -ζ) = E_0^*(Y; ζ)` on every
domain, for every linear phase map `τ`, mass, `b_L`, `q`, `α`, `m'`, basis, box half-width, leg
weights and reblock family (`isChargeConjugate_levelZeroFluctuationLogarithm` on all pairs,
`levelZeroScaledCorrection_zero_char`, `IsChargeConjugate.reblockFamily`). -/
theorem isChargeConjugate_levelZeroScaledCorrection_zero_char (w : Fin 4 → ℝ) (ρ : ℝ)
    (h2L : 2 * L ≤ L ^ 0 * M) (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ)) (q α : ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    {𝒳 𝒴 Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λ ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))) :
    IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1)) dom'
      (levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL τ q α 0
        m' 𝒳 b p₀ wl 𝒴 Λ 𝒳') := by
  rw [levelZeroScaledCorrection_zero_char]
  exact (isChargeConjugate_levelZeroFluctuationLogarithm (sc := L ^ 0 * M) (K := L * K') w ρ
    (ZMod.torusCast _) (fun μ ↦ ZMod.torusCast_single _ μ) _ L
    (isTorusBlocks_torusCoarse_torusCoarse_pow_zero L (M * K')) (by ring) h2L m Γ bL τ q α m'
    h𝒳c h𝒴c hΛc b p₀ wl Set.univ).reblockFamily 𝒳' _ _
    (connectionScale_neg L (L ^ 0) (M * K')) (fun _ _ ↦ Set.mem_univ _)
    (chamberLegScaling_comp_chamberChargeConj _ _ _ _ _)

end ZeroCharacter

section Seam

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **[NL1, prop:rgnl-scaled-correction], the charge clause of `E_0^*` at a real character**
(QED3.tex 31a47c5 l.12525–12528 and l.12583–12584 at `k = 0`; the charge requirement l.8652–8653
of `K_1^{x,ℂ}`; the source's fermions are antiperiodic, l.948–949, `e^{iqα_χ{ν}} = -1`, an
instance: `isChargeConjugate_levelZeroScaledCorrection_antiperiodic`): for a real character,
`e^{2iqα_χ(I)} = 1` for every direction `I`, odd `L`, `M`, `K'`, `2L ≤ L^0 M`, the chamber spin
matrices (any `Γ`), RN1's `Cg = chamberChargeConj (iγ₂)`, the step data (`p = torusCast`, the
`L`-blocks, `ℓ = L`, the phases `τ₁ = nestedPhaseMap torusCast L 1 torusLift` of `P_L`) and the
source's polymer families (all connected polymers), `Cg E_0^*(Y; -ζ) = E_0^*(Y; ζ)` on every
domain, for every mass, `b_L`, `q`, `α`, `m'`, basis, box half-width, leg weights and reblock
family. `2 A_χ` is a period of the link field (`expLinkC_add_seam_add_seam`), the phases
(`nestedPhaseMap_seam_eq_zero`) and the transports (`pairTransport_add_seam_add_seam_of_sq`, odd
torus side), hence of `E_0^#` (`levelZeroFluctuationLogarithm_add_fst_of_period`), and
`-𝒜 + A_χ = -(𝒜 + A_χ) + 2 A_χ` reduces the identity to the charge symmetry of `E_0^#`
(`isChargeConjugate_levelZeroFluctuationLogarithm`). -/
theorem isChargeConjugate_levelZeroScaledCorrection_seam (w : Fin 4 → ℝ) (ρ : ℝ)
    (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL q α : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1)
    (hL : Odd L) (hMo : Odd M) (hK'o : Odd K') (h2L : 2 * L ≤ L ^ 0 * M)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    {𝒳 𝒴 Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λ ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))) :
    IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1)) dom'
      (levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α αχ m'
        𝒳 b p₀ wl 𝒴 Λ 𝒳') := by
  set A : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ := fun l ↦
    ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) with hAdef
  have hSS : (fun c ↦ (A + A) (LatticeLink.equivCubicalCell.symm c)) =
      (fun b ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ b : ℝ) : ℂ)) +
        fun b ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ b : ℝ) : ℂ) := by
    funext c
    simp only [hAdef, Pi.add_apply, Equiv.apply_symm_apply]
  have hτf : nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift
      (fun c ↦ (A + A) (LatticeLink.equivCubicalCell.symm c)) = 0 := by
    rw [hSS, map_add, nestedPhaseMap_seam_eq_zero (NeZero.pos L) ⟨M * K', by ring⟩ αχ, add_zero]
  have hlink : ∀ C, expLinkC q (C + fun c ↦ (A + A) (LatticeLink.equivCubicalCell.symm c)) =
      expLinkC q C := fun C ↦ by
    rw [hSS, ← add_assoc]
    exact expLinkC_add_seam_add_seam q αχ hχ C
  have hK : Odd (L ^ 0 * (L * (M * K'))) := hL.pow.mul (hL.mul (hMo.mul hK'o))
  refine isChargeConjugate_levelZeroScaledCorrection_of_isChargeConjugate chamberGamma w ρ _ _ L m
    Γ bL _ q α αχ m' 𝒳 b p₀ wl 𝒴 Λ 𝒳' _ (domF := Set.univ) (fun _ _ ↦ Set.mem_univ _)
    fun X ζ _ ↦ ?_
  have hpt : (((-ζ).1 + A, (-ζ).2) :
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) =
      ((-(ζ.1 + A, ζ.2)).1 + (A + A), (-(ζ.1 + A, ζ.2)).2) := by
    refine Prod.ext ?_ rfl
    change -ζ.1 + A = -(ζ.1 + A) + (A + A)
    abel
  beta_reduce
  rw [hpt, levelZeroFluctuationLogarithm_add_fst_of_period chamberGamma w ρ (ZMod.torusCast _)
    (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
    (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α
    hlink hτf (fun Bl c c' ↦ pairTransport_add_seam_add_seam_of_sq hK hχ Bl c c')]
  exact isChargeConjugate_levelZeroFluctuationLogarithm (sc := L ^ 0 * M) (K := L * K') w ρ
    (ZMod.torusCast _) (fun μ ↦ ZMod.torusCast_single _ μ) _ L
    (isTorusBlocks_torusCoarse_torusCoarse_pow_zero L (M * K')) (by ring) h2L m Γ bL
    (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α m'
    h𝒳c h𝒴c hΛc b p₀ wl Set.univ X (ζ.1 + A, ζ.2) (Set.mem_univ _)

/-- **The charge clause of `E_0^*` at the source's antiperiodic character** (the printed instance
of `isChargeConjugate_levelZeroScaledCorrection_seam`, QED3.tex 31a47c5 l.948–949:
`e^{iqα_χ{ν}} = -1`, a real character by `exp_sq_eq_one_of_antiperiodic`). -/
theorem isChargeConjugate_levelZeroScaledCorrection_antiperiodic (w : Fin 4 → ℝ) (ρ : ℝ)
    (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL q α : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (hL : Odd L) (hMo : Odd M) (hK'o : Odd K') (h2L : 2 * L ≤ L ^ 0 * M)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    {𝒳 𝒴 Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λ ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))) :
    IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1)) dom'
      (levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α αχ m'
        𝒳 b p₀ wl 𝒴 Λ 𝒳') :=
  isChargeConjugate_levelZeroScaledCorrection_seam w ρ m Γ bL q α
    (exp_sq_eq_one_of_antiperiodic hχ) hL hMo hK'o h2L m' h𝒳c h𝒴c hΛc b p₀ wl 𝒳' dom'

/-- **The clause `C` of `E_0^* ∈ K_1^{x,ℂ}` on every level-`1` connection domain** (QED3.tex
31a47c5 l.8652–8653 with l.12525–12528 at `k = 0`; the charge conjunct of `chamberActivitySpace`):
under the data of `isChargeConjugate_levelZeroScaledCorrection_seam`, the extension by zero of the
restriction of `E_0^*` to any level-`1` connection domain is charge symmetric there (the domain
is symmetric, `neg_mem_connectionDomain`). The premise `hcharge` of
`restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn` is
`isChargeConjugate_levelZeroScaledCorrection_seam` at that domain. -/
theorem isChargeConjugate_extendFamily_restrictFamily_levelZeroScaledCorrection_seam
    (w : Fin 4 → ℝ) (ρ : ℝ) (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL q α : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1)
    (hL : Odd L) (hMo : Odd M) (hK'o : Odd K') (h2L : 2 * L ≤ L ^ 0 * M)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    {𝒳 𝒴 Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λ ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (R θ θ₁ θ₂ θ₃ t₁ t₂ : ℝ) :
    IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1))
      (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M R θ θ₁ θ₂ θ₃ t₁ t₂)
      (extendFamily _ (restrictFamily
        (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M R θ θ₁ θ₂ θ₃ t₁ t₂)
        (levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast _)
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α αχ
          m' 𝒳 b p₀ wl 𝒴 Λ 𝒳'))) :=
  (isChargeConjugate_levelZeroScaledCorrection_seam w ρ m Γ bL q α hχ hL hMo hK'o h2L m' h𝒳c
    h𝒴c hΛc b p₀ wl 𝒳' _).extendFamily_restrictFamily fun _ hζ ↦ neg_mem_connectionDomain hζ

/-- **The step data of the charge clause at the printed data**: for odd `L ≥ 5` and `M = L^j`
with `j ≥ 2` (RNM1's `M = L^m`), `M` is odd and `2L ≤ L^0 M`; with an odd `K'` these are the
side conditions of `isChargeConjugate_levelZeroScaledCorrection_seam`. -/
theorem odd_and_two_mul_le_of_eq_pow {L M j : ℕ} (hL : Odd L) (hL5 : 5 ≤ L) (hj : 2 ≤ j)
    (hM : M = L ^ j) : Odd M ∧ 2 * L ≤ L ^ 0 * M := by
  subst hM
  refine ⟨hL.pow, ?_⟩
  rw [pow_zero, one_mul]
  calc 2 * L ≤ L * L := Nat.mul_le_mul_right _ (by omega)
    _ = L ^ 2 := by ring
    _ ≤ L ^ j := Nat.pow_le_pow_right (by omega) hj

/-- **The charge clause of `E_0^*` at the printed data**
(`isChargeConjugate_levelZeroScaledCorrection_seam` with `odd_and_two_mul_le_of_eq_pow`): odd
`L ≥ 5`, `M = L^j` with `j ≥ 2`, odd `K'`, a real character (the source's antiperiodic one by
`exp_sq_eq_one_of_antiperiodic`). -/
theorem isChargeConjugate_levelZeroScaledCorrection_of_eq_pow {j : ℕ} (hL : Odd L) (hL5 : 5 ≤ L)
    (hj : 2 ≤ j) (hM : M = L ^ j) (hK'o : Odd K') (w : Fin 4 → ℝ) (ρ : ℝ) (m : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL q α : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    {𝒳 𝒴 Λ : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λ ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))) :
    IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1)) dom'
      (levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α αχ m'
        𝒳 b p₀ wl 𝒴 Λ 𝒳') :=
  have hw := odd_and_two_mul_le_of_eq_pow hL hL5 hj hM
  isChargeConjugate_levelZeroScaledCorrection_seam w ρ m Γ bL q α hχ hL hw.1 hK'o hw.2 m' h𝒳c
    h𝒴c hΛc b p₀ wl 𝒳' dom'

/-- **Witness of the hypothesis set of the charge clause of `E_0^*`** (together, with a nonzero
charge): for every `q ≠ 0` the constant character `α_χ = π/q` is the source's antiperiodic one
(l.948–949) and real, `L = 5`, `M = 25 = 5²`, `K' = 13` are odd with `2 · 5 ≤ 5^0 · 25`, and the
connected polymers of `(ℤ/5·13)³` form a family as required
(`exists_levelZeroScaledCorrection_seamData`, `levelZeroSubvolumeData_five`). -/
theorem exists_levelZeroScaledCorrection_chargeData {q : ℝ} (hq : q ≠ 0) :
    ∃ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1) ∧
        (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) ∧ Odd 5 ∧ Odd 25 ∧ Odd 13 ∧
        2 * 5 ≤ 5 ^ 0 * 25 ∧
        ∃ 𝒳 : Finset (Finset (Fin 3 → ZMod (5 * 13))), ∀ X, X ∈ 𝒳 ↔
          ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (5 * 13))).induce
            (X : Set (Fin 3 → ZMod (5 * 13)))).Connected := by
  obtain ⟨αχ, hχ, h5, h25, h13, -, -⟩ := exists_levelZeroScaledCorrection_seamData hq
  exact ⟨αχ, hχ, exp_sq_eq_one_of_antiperiodic hχ, h5, h25, h13, by norm_num,
    levelZeroSubvolumeData_five.2.2.2.2.2⟩

end Seam

end AbelianGauge
