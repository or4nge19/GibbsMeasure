/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationLogarithmReality

/-!
# The reality clause of the level-zero scaled correction `E_0^*`

The reality part of prop:rgnl-scaled-correction at `k = 0` (QED3.tex 31a47c5 l.12528–12532,
"For real data its value belongs to `K_{k+1}^x`", proof l.12583–12585: "Charge and reality commute
with the real scaling"): `E_0^*` is real for the reality map `𝐊 = conj ∘ map (chamberReality ϰ)`
of RN1's `ϰ = γ₅ 𝖢` on all connection pairs, the clause `Re` of `E_0^* ∈ K_1^{x,ℂ}` (the real
subspace `K_1^x`, l.8665–8669). `E_0^*` is the reblocking of `E_0^#` along the real leg scaling
`S_L` at the scaled connections, `E_0^#` read at `(𝒜_L + A_χ, 𝒞_L)` (the fermion boundary
character, l.948–949):

* at the periodic character `α_χ = 0` the reblocking pattern of `k ≥ 1`
  (`IsRealFamily.reblockFamily`) applies directly to the reality of `E_0^#`
  (`isRealFamily_levelZeroFluctuationLogarithm`);
* at the source's antiperiodic character (`e^{iqα_χ{ν}} = -1`, odd torus) the level-zero `F` reads
  the connection pair only through `B = 𝒜 + 𝒞` in the link field, the phases `τ B` and the pair
  transports, none of which sees `2 A_χ` (`expLinkC_add_seam_add_seam`,
  `nestedPhaseMap_seam_eq_zero`, `pairTransport_add_seam_add_seam`); since `A_χ` is real,
  `-𝒜̄ + A_χ = -(𝒜 + A_χ)‾ + 2 A_χ`, and the reality of `E_0^#` closes the identity. At `k = 0`
  there is no incoming activity, so the period stays in the connection (no two-family identity).

## Main results

* `chamberLegScaling_comp_chamberReality`: `S_L` intertwines the reality maps of two levels.
* `isRealFamily_levelZeroScaledCorrection_of_isRealFamily`: the reblocking step (reduction to the
  reality of the seam-read `E_0^#`).
* `levelZeroScaledCorrection_zero_char`, `isRealFamily_levelZeroScaledCorrection_zero_char`:
  `E_0^*` at `α_χ = 0` is real on every domain (chamber data, the source's phase map, a real mass;
  no other hypothesis).
* `levelZeroFluctuationField_add_of_period`, `barLevelZeroFluctuationField_add_of_period`,
  `levelZeroFiniteActivity_add_fst_of_period`, `levelZeroFluctuationLogarithm_add_fst_of_period`:
  a period of the link field, the phases and the transports is a period of `W_0^#`, `W̄_0^#`, `F`
  and `E_0^#` in the first connection.
* `isRealFamily_levelZeroScaledCorrection_seam`: `E_0^*` at the source's antiperiodic character is
  real on every domain at the step's phase map (odd `L`, `M`, `K'`, a real mass);
  `isRealFamily_extendFamily_restrictFamily_levelZeroScaledCorrection_seam`: the same in the form
  of the real subspace `K_1^x` on every level-`1` connection domain (the premise `hr` of
  `mk_mem_chamberRealActivitySpace`); `exists_levelZeroScaledCorrection_seamData`: witness of its
  hypotheses together (`α_χ = π/q`, `L = 5`, `M = 25`, `K' = 13`, `m' = 1`).

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), prop:rgnl-symmetries
  (l.12255–12276), eq:rgnl-scaled-correction (l.12509–12515), prop:rgnl-scaled-correction
  (l.12525–12545), proof l.12575–12585.
* [RN1] *Renormalization step*, §2.2 (QED3.tex l.8526–8669).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix ChamberDirac AffineSignedPerm

namespace AbelianGauge

open Extraction ExteriorAlgebra ExteriorAlgebra.WeightedEven EuclideanSpace

section Reblock

/-- **The leg scaling intertwines the reality maps of two levels** ([RN1, proof of
prop:rg-activity-contraction]: scaling keeps the spin and the bar): `S_L ∘ chamberReality κ =
chamberReality κ ∘ S_L` (`chamberLegScaling_comp_legSpinSubst`), the premise `hf` of
`IsRealFamily.reblockFamily` at `k = 0`, where the old generators are already the activity legs
(no restriction `funLeft`, unlike `chamberLegScaling_funLeft_comp_legSpinSubst_firstLegChart`). -/
theorem chamberLegScaling_comp_chamberReality {T T' sc sc' : ℕ} {s : Type*} [Fintype s]
    (hT : T = T') (hsc : sc ≤ sc') (L α : ℝ) (κ : Matrix s s ℂ) :
    chamberLegScaling hT hsc L α ∘ₗ chamberReality κ =
      chamberReality κ ∘ₗ chamberLegScaling hT hsc L α :=
  chamberLegScaling_comp_legSpinSubst hT hsc L α 1 _

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The reality clause of `E_0^*` from that of the seam-read `E_0^#`** (reduction; the reblocking
step of the reality part of prop:rgnl-scaled-correction at `k = 0`, QED3.tex 31a47c5 l.12528 and
l.12583–12585, "Charge and reality commute with the real scaling"): for any reality matrix `κ`,
any datum and any character `α_χ`, if `(𝒜, 𝒞) ↦ E_0^#(X; 𝒜 + A_χ, 𝒞)` is real for
`conj ∘ map (chamberReality κ)` on `domF` and the connection scaling maps `dom'` into `domF`, then
`E_0^*` is real on `dom'` (`IsRealFamily.reblockFamily`: `connectionScale_neg_star`,
`star_chamberLegScaling`, `chamberLegScaling_comp_chamberReality`). -/
theorem isRealFamily_levelZeroScaledCorrection_of_isRealFamily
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
    (κr : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    {domF : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L (L ^ 0) (M * K') ζ ∈ domF)
    (hE : IsRealFamily (chamberReality κr) domF fun X ζ ↦
      levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ X
        (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)) :
    IsRealFamily (chamberReality κr) dom'
      (levelZeroScaledCorrection γ w ρ p β ℓ m Γ bL τ q α αχ m' 𝒳 b p₀ wl 𝒴 Λ 𝒳') := by
  unfold levelZeroScaledCorrection
  exact hE.reblockFamily 𝒳' _ _ (connectionScale_neg_star L (L ^ 0) (M * K')) hdom
    (fun v ↦ star_chamberLegScaling _ _ _ _ v) (chamberLegScaling_comp_chamberReality _ _ _ _ _)

/-- **`E_0^*` at the periodic character** (`α_χ = 0`): the seam translation vanishes and `E_0^*`
is the reblocking of `E_0^#` itself (the `k = 0` form of `chamberScaledCorrection_zero_char`). -/
theorem levelZeroScaledCorrection_zero_char
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))))
    {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ)
    [NeZero ℓ] (m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) :
    levelZeroScaledCorrection γ w ρ p β ℓ m Γ bL τ q α 0 m' 𝒳 b p₀ wl 𝒴 Λ 𝒳' =
      reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
        (chamberLegScaling (show L ^ 0 * (L * (M * K')) = L * L ^ 0 * (M * K') by ring)
          (show L ^ 0 * M ≤ L * L ^ 0 * M by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
        (connectionScale L (L ^ 0) (M * K'))
        (levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ) := by
  have h0 : (fun l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) ↦
      ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K')))
        (0 : Set.powersetCard (Fin 3) 1 → ℝ) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) = 0 := by
    funext l
    simp only [map_zero, Pi.zero_apply, Complex.ofReal_zero]
  unfold levelZeroScaledCorrection
  simp only [h0, add_zero, Prod.mk.eta]

end Reblock

section ZeroCharacter

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **[NL1, prop:rgnl-scaled-correction], the reality clause of `E_0^*` at the periodic
character** (QED3.tex 31a47c5 l.12528–12532 and l.12583–12585 at `k = 0`, `α_χ = 0`): at the
chamber spin matrices, `Γ = γ₅`, RN1's `ϰ = γ₅ (i γ₂)`, the source's phase map
`τ = nestedPhaseMap p' L' k lift` and a real mass `m̄' = m'`, `E_0^*` is real for
`𝐊 = conj ∘ map (chamberReality ϰ)` on every domain — `𝐊 E_0^*(Y; -𝒜̄, -𝒞̄) = E_0^*(Y; 𝒜, 𝒞)` —
for every lattice embedding, block map, block side, mass, `b_L`, `q`, `α`, polymer families, basis,
box half-width and leg weights. No other hypothesis
(`isRealFamily_levelZeroFluctuationLogarithm` on all pairs, `levelZeroScaledCorrection_zero_char`,
`IsRealFamily.reblockFamily`). -/
theorem isRealFamily_levelZeroScaledCorrection_zero_char (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B : Type*} [DecidableEq B]
    (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ] (m bL : ℝ)
    (p' : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) (L' k : ℕ)
    (lift : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → Fin 3 → ℤ) (q α : ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] {m' : ℂ}
    (hm' : starRingEnd ℂ m' = m') (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*}
    [Fintype κb] (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))) :
    IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1))) dom'
      (levelZeroScaledCorrection chamberGamma w ρ p β ℓ m chamberGammaFive bL
        (nestedPhaseMap p' L' k lift) q α 0 m' 𝒳 b p₀ wl 𝒴 Λ 𝒳') := by
  rw [levelZeroScaledCorrection_zero_char]
  exact (isRealFamily_levelZeroFluctuationLogarithm w ρ p β ℓ m bL p' L' k lift q α hm' 𝒳 b p₀ wl
    𝒴 Λ Set.univ).reblockFamily 𝒳' _ _ (connectionScale_neg_star L (L ^ 0) (M * K'))
    (fun _ _ ↦ Set.mem_univ _) (fun v ↦ star_chamberLegScaling _ _ _ _ v)
    (chamberLegScaling_comp_chamberReality _ _ _ _ _)

end ZeroCharacter

section Period

variable {N K sc : ℕ} [NeZero N] [NeZero K] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
  {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
  (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ) (L : ℕ) {D : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ}

/-- **A period of the readings is a period of `W_0^#`** (the `k = 0` form of
`weakenedFluctuationField_add_of_period`): if `D` is a period of the link field and of the pair
transports and `τ D = 0`, then `W_0^#(s'', B + D) = W_0^#(s'', B)` (`Γ_0` reads `B` through
`e^{iqB}` and the phases `e^{iqτB}`; the Hölder rows through `U_B`). -/
theorem levelZeroFluctuationField_add_of_period
    (hl : ∀ C, expLinkC q (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = expLinkC q C)
    (hτ : τ (fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = 0)
    (hU : ∀ Bl c c', pairTransport q (Bl + D) c c' = pairTransport q Bl c c')
    (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    levelZeroFluctuationField (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L (Bl + D) s'' =
      levelZeroFluctuationField (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L Bl s'' := by
  have hB : (fun c ↦ (Bl + D) (LatticeLink.equivCubicalCell.symm c)) =
      (fun c ↦ Bl (LatticeLink.equivCubicalCell.symm c)) +
        fun c ↦ D (LatticeLink.equivCubicalCell.symm c) := rfl
  unfold levelZeroFluctuationField
  rw [hB, hl, expPhaseC_add_of_map_eq_zero q hτ]
  simp only [hU]

omit [NeZero K] in
/-- **A period of the transports is a period of `W̄_0^#`**: `W̄_0^#(s'', B + D) = W̄_0^#(s'', B)`
(`W̄_0^#` reads `B` only through `U_{-B}`). -/
theorem barLevelZeroFluctuationField_add_of_period
    (hU : ∀ Bl c c', pairTransport q (Bl + D) c c' = pairTransport q Bl c c')
    (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (s'' : (Fin 3 → ZMod K) → ℂ) :
    barLevelZeroFluctuationField (s := s) (sc := sc) q α L (Bl + D) s'' =
      barLevelZeroFluctuationField (s := s) (sc := sc) q α L Bl s'' := by
  have hUn : ∀ c c', pairTransport q (-(Bl + D)) c c' = pairTransport q (-Bl) c c' :=
    fun c c' ↦ by rw [← hU (-(Bl + D)) c c', neg_add, neg_add_cancel_right]
  unfold barLevelZeroFluctuationField
  simp only [hUn]

/-- **A period of the readings is a period of the level-zero `F` in the first connection** (the
`k = 0` form of `chamberFiniteActivity_add_fst_of_period`; at `k = 0` there is no incoming
activity, so the period does not move into an activity argument): under the hypotheses of
`levelZeroFluctuationField_add_of_period`, `F(Y; 𝒜 + D, 𝒞) = F(Y; 𝒜, 𝒞)` (the first vertex reads
the photon field only). -/
theorem levelZeroFiniteActivity_add_fst_of_period {K' : ℕ} [NeZero K']
    [LinearOrder (ActivityLeg N sc s)]
    (hl : ∀ C, expLinkC q (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = expLinkC q C)
    (hτ : τ (fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = 0)
    (hU : ∀ Bl c c', pairTransport q (Bl + D) c c' = pairTransport q Bl c c') (m' : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L m' Zf 𝒳 (ζ.1 + D, ζ.2) Y =
      levelZeroFiniteActivity (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ Y := by
  have hB : (ζ.1 + D, ζ.2).1 + (ζ.1 + D, ζ.2).2 = ζ.1 + ζ.2 + D := add_right_comm _ _ _
  unfold levelZeroFiniteActivity
  rw [hB]
  simp only [levelZeroFluctuationField_add_of_period (sc := sc) γ w ρ p β ℓ m Γ bL τ q α L hl hτ
    hU, barLevelZeroFluctuationField_add_of_period (s := s) (sc := sc) q α L hU]

end Period

section PeriodLogarithm

variable {L M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B : Type*} [DecidableEq B]
  (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
  (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ) {D : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ}

/-- **A period of the readings is a period of `E_0^#` in the first connection**
(`levelZeroFiniteActivity_add_fst_of_period` under the fluctuation integral):
`E_0^#(X; 𝒜 + D, 𝒞) = E_0^#(X; 𝒜, 𝒞)`. -/
theorem levelZeroFluctuationLogarithm_add_fst_of_period
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)]
    (hl : ∀ C, expLinkC q (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = expLinkC q C)
    (hτ : τ (fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = 0)
    (hU : ∀ Bl c c', pairTransport q (Bl + D) c c' = pairTransport q Bl c c') (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) :
    levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ X (ζ.1 + D, ζ.2) =
      levelZeroFluctuationLogarithm γ w ρ p β ℓ m Γ bL τ q α m' 𝒳 b p₀ wl 𝒴 Λ X ζ := by
  unfold levelZeroFluctuationLogarithm fluctuationActivity
  refine congrArg _ (fluctuationLogarithm_congr _ _ _ _ _ Λ X fun Y _ ↦ ?_)
  exact congrArg _ (funext fun z ↦ levelZeroFiniteActivity_add_fst_of_period γ w ρ p β ℓ m Γ bL
    τ q α L hl hτ hU m' _ 𝒳 ζ Y)

end PeriodLogarithm

section Seam

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **[NL1, prop:rgnl-scaled-correction], the reality clause of `E_0^*` at the antiperiodic
character** (QED3.tex 31a47c5 l.12528–12532 and l.12583–12585 at `k = 0`, at the source's
antiperiodic fermions, l.948–949, `e^{iqα_χ{ν}} = -1`, and the step's phase map
`τ = nestedPhaseMap torusCast L 1 torusLift`): for odd `L`, `M`, `K'`, RN1's `ϰ = γ₅ (i γ₂)` and a
real mass `m̄' = m'`, `E_0^*` is real for `𝐊 = conj ∘ map (chamberReality ϰ)` on every domain,
for every lattice embedding, block map, block side, mass, `b_L`, `q`, `α`, polymer families,
basis, box half-width and leg weights. `A_χ` is real and `2 A_χ` is a period of the link field
(`expLinkC_add_seam_add_seam`), the phases (`nestedPhaseMap_seam_eq_zero`) and the transports
(`pairTransport_add_seam_add_seam`, odd torus side), hence of `E_0^#`
(`levelZeroFluctuationLogarithm_add_fst_of_period`), and
`-𝒜̄ + A_χ = -(𝒜 + A_χ)‾ + 2 A_χ` reduces the identity to the reality of `E_0^#`
(`mapRingHom_map_chamberReality_levelZeroFluctuationLogarithm_neg_star`). -/
theorem isRealFamily_levelZeroScaledCorrection_seam (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B : Type*} [DecidableEq B]
    (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ] (m bL q α : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (hL : Odd L) (hMo : Odd M) (hK'o : Odd K')
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] {m' : ℂ}
    (hm' : starRingEnd ℂ m' = m') (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*}
    [Fintype κb] (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))) :
    IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1))) dom'
      (levelZeroScaledCorrection chamberGamma w ρ p β ℓ m chamberGammaFive bL
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α αχ m'
        𝒳 b p₀ wl 𝒴 Λ 𝒳') := by
  set A : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ := fun l ↦
    ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) with hAdef
  have hAstar : star A = A :=
    funext fun l ↦ by rw [Pi.star_apply, Complex.star_def, hAdef, Complex.conj_ofReal]
  have hSS : (fun c ↦ (A + A) (LatticeLink.equivCubicalCell.symm c)) =
      (fun b ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ b : ℝ) : ℂ)) +
        fun b ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ b : ℝ) : ℂ) := by
    funext c
    simp only [hAdef, Pi.add_apply, Equiv.apply_symm_apply]
  have hχ2 : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1 := fun I ↦ by
    obtain ⟨μ, rfl⟩ := Set.powersetCard.ofSingleton.surjective I
    rw [hχ μ]
    norm_num
  have hτf : nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift
      (fun c ↦ (A + A) (LatticeLink.equivCubicalCell.symm c)) = 0 := by
    rw [hSS, map_add, nestedPhaseMap_seam_eq_zero hL.pos ⟨M * K', by ring⟩ αχ, add_zero]
  have hlink : ∀ C, expLinkC q (C + fun c ↦ (A + A) (LatticeLink.equivCubicalCell.symm c)) =
      expLinkC q C := fun C ↦ by
    rw [hSS, ← add_assoc]
    exact expLinkC_add_seam_add_seam q αχ hχ2 C
  have hK : Odd (L ^ 0 * (L * (M * K'))) := hL.pow.mul (hL.mul (hMo.mul hK'o))
  refine isRealFamily_levelZeroScaledCorrection_of_isRealFamily chamberGamma w ρ p β ℓ m
    chamberGammaFive bL _ q α αχ m' 𝒳 b p₀ wl 𝒴 Λ 𝒳' _ (domF := Set.univ)
    (fun _ _ ↦ Set.mem_univ _) fun X ζ _ ↦ ?_
  have hpt : (((-star ζ).1 + A, (-star ζ).2) :
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)) =
      ((-star (ζ.1 + A, ζ.2)).1 + (A + A), (-star (ζ.1 + A, ζ.2)).2) := by
    refine Prod.ext ?_ rfl
    change -star ζ.1 + A = -(star (ζ.1 + A)) + (A + A)
    rw [star_add, hAstar]
    abel
  beta_reduce
  rw [hpt, levelZeroFluctuationLogarithm_add_fst_of_period chamberGamma w ρ p β ℓ m
    chamberGammaFive bL _ q α hlink hτf
    (fun Bl c c' ↦ pairTransport_add_seam_add_seam hK hχ Bl c c')]
  exact mapRingHom_map_chamberReality_levelZeroFluctuationLogarithm_neg_star w ρ p β ℓ m bL
    (ZMod.torusCast _) L 1 ZMod.torusLift q α hm' 𝒳 b p₀ wl 𝒴 Λ X (ζ.1 + A, ζ.2)

/-- **The clause `Re` of `E_0^* ∈ K_1^{x,ℂ}` in the form of the real subspace `K_1^x`** (the premise
`hr` of `mk_mem_chamberRealActivitySpace`, QED3.tex 31a47c5 l.8665–8669 with l.12532 at `k = 0`):
under the data of `isRealFamily_levelZeroScaledCorrection_seam`, the extension by zero of the
restriction of `E_0^*` to any level-`1` connection domain is real for
`𝐊 = conj ∘ map (chamberReality ϰ)` there (the domain is invariant under `ζ ↦ -ζ̄`,
`neg_star_mem_connectionDomain`). -/
theorem isRealFamily_extendFamily_restrictFamily_levelZeroScaledCorrection_seam (w : Fin 4 → ℝ)
    (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ 0 * (L * (M * K'))))) {B : Type*}
    [DecidableEq B] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B) (ℓ : ℕ) [NeZero ℓ]
    (m bL q α : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (hL : Odd L) (hMo : Odd M) (hK'o : Odd K')
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] {m' : ℂ}
    (hm' : starRingEnd ℂ m' = m') (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*}
    [Fintype κb] (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (R θ θ₁ θ₂ θ₃ t₁ t₂ : ℝ) :
    IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
      (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M R θ θ₁ θ₂ θ₃ t₁ t₂)
      (extendFamily _ (restrictFamily
        (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M R θ θ₁ θ₂ θ₃ t₁ t₂)
        (levelZeroScaledCorrection chamberGamma w ρ p β ℓ m chamberGammaFive bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α αχ
          m' 𝒳 b p₀ wl 𝒴 Λ 𝒳'))) := fun X ζ hζ ↦ by
  rw [extendFamily_apply_of_mem _ hζ,
    extendFamily_apply_of_mem _ (neg_star_mem_connectionDomain hζ)]
  exact isRealFamily_levelZeroScaledCorrection_seam w ρ p β ℓ m bL q α hχ hL hMo hK'o hm' 𝒳 b p₀
    wl 𝒴 Λ 𝒳' Set.univ X ζ trivial

/-- **Witness of the hypothesis set of `isRealFamily_levelZeroScaledCorrection_seam`** (together,
with a nonzero charge): for every `q ≠ 0` the constant character `α_χ = π/q` is antiperiodic,
`e^{iqα_χ{ν}} = e^{iπ} = -1` (the source's fermions, l.948–949), the sides `L = 5`, `M = 25`,
`K' = 13` of the level-zero window witness `levelZeroWindow_five` are odd, and `m' = 1` is a
nonzero real mass. -/
theorem exists_levelZeroScaledCorrection_seamData {q : ℝ} (hq : q ≠ 0) :
    ∃ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1) ∧
        Odd 5 ∧ Odd 25 ∧ Odd 13 ∧ (1 : ℂ) ≠ 0 ∧ starRingEnd ℂ 1 = 1 := by
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  refine ⟨fun _ ↦ Real.pi / q, fun ν ↦ ?_, ⟨2, by norm_num⟩, ⟨12, by norm_num⟩, ⟨6, by norm_num⟩,
    one_ne_zero, map_one _⟩
  have h : Complex.I * (q : ℂ) * ((Real.pi / q : ℝ) : ℂ) = Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [h, Complex.exp_pi_mul_I]

end Seam

end AbelianGauge
