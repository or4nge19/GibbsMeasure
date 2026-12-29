/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroLogarithmCoverAgreement
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFlatDeterminant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowProjectedFamily

/-!
# The level-zero scaled corrections of two tori agree on flat polymers

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13313 at `k = 0`: the agreement on
flat polymers of the incoming logarithms
(`agreeOnFlat_levelZeroFluctuationLogarithmOf_chamber`) passed through the reblocking
(`agreeOnFlat_reblockFamily_chamberLegScaling`, of which
`agreeOnFlat_levelZeroScaledCorrectionOf_of_logarithm` is the instance at families indexed by
`Fin 2`).

* `Extraction.activityLegWeight_ofLex_coverGenProj`: the weight `activityLegWeight` of the
  reduction of a covering leg depends on the kind of the leg only; so the weights of the two tori
  agree on the reductions of every covering leg.
* `agreeOnFlat_levelZeroScaledCorrection_projectedFluctuationFamily`: at the chamber data on tori
  of sides `L M K'`, `L M K''` under the window conditions of the local-term comparison, the
  top torus's own level-zero scaled correction and the level-zero scaled correction of the
  smaller torus at the projected family agree on flat polymers at every margin `r ≥ 2L + 2`, on
  arbitrary outgoing connection domains.
* `agreeOnFlat_levelZeroScaledCorrection_chamberFlowProjectedFamily`: the same at the data of the
  flow (`M = L^m`, `m ≥ 2`, the sides `K'_0(T + 1)` and `K'_0(T)`, the projected family
  `chamberFlowProjectedFamily … 0`, the weights `activityLegWeight`), for odd `L ≥ 5`: the window
  conditions are checked. This is premise (ii) of
  `exists_chargeCeiling_chamberFlowPairAgree_one_projected_of_agreeOnFlat_scaledCorrection`.

NARROWER THAN THE PRINT: the photon family only; level zero only. Nothing here is a claim about a
mass gap.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer OddCover

/-- **The weight of the reduction of a covering leg depends on the kind of the leg only**: an
ordinary covering leg reduces to an ordinary leg (weight `h₁`), a covering Hölder leg to a Hölder
leg (weight `h₂`), on every torus. -/
theorem Extraction.activityLegWeight_ofLex_coverGenProj {N sc : ℕ} [NeZero N] {s : Type*}
    {B : Finset (Fin 3 → ℤ)} (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ)))
    (h₁ h₂ : ℝ) (g : CoverLeg B sc s ×ₗ Fin 2) :
    activityLegWeight h₁ h₂ (ofLex (coverGenProj hB g)).1 =
      Sum.elim (fun _ ↦ h₁) (fun _ ↦ h₂) (ofLex g).1 := by
  obtain ⟨⟨a | b, c⟩, rfl⟩ := toLex.surjective g <;> rfl

/-- **The level-zero scaled corrections agree on flat polymers** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13245–13313 at `k = 0`; the logarithm entry of the step comparison at
zero): at the chamber data on the tori of sides `L M K'` and `L M K''`, `K' ∣ K''`, under the
window conditions of `agreeOnFlat_levelZeroFluctuationLogarithmOf_chamber` and for leg weights
that agree on the reductions of every covering leg, the top torus's own level-zero scaled
correction and the level-zero scaled correction of the smaller torus at the projected photon
family agree on flat polymers at every margin `r ≥ 2L + 2`, on arbitrary outgoing connection
domains (the reblocking `agreeOnFlat_reblockFamily_chamberLegScaling` of the agreement of the
incoming logarithms on all connection pairs). NARROWER THAN THE PRINT: the photon family
only. -/
theorem agreeOnFlat_levelZeroScaledCorrection_projectedFluctuationFamily
    {L M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] (hL : Odd L) (hL2 : 2 ≤ L)
    (hM : Odd M) (hK'' : Odd K'') (h : K' ∣ K'') (hLM : L ∣ M) (hoddM : Odd (M / L))
    (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K')) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K''))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K'')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K''))) × (Fin 2 ⊕ Fin 2))]
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ) {q : ℝ} (hq : q ≠ 0) (α : ℝ)
    (m' : ℂ) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl₁ : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl₁ j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl₁
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (wl₂ : ActivityLeg (L ^ 0 * (L * (M * K''))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl₂ j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl₂
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K''))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (hw : ∀ (B : Finset (Fin 3 → ℤ))
      (hB₁ : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
      (hB₂ : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K'')))) (B : Set (Fin 3 → ℤ)))
      (g : CoverLeg B (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2),
      wl₂ (coverGenProj hB₂ g) = wl₁ (coverGenProj hB₁ g))
    {r : ℕ} (hr : 2 * L + 2 ≤ r)
    (dom'₂ : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K''))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K''))) (Fin 3) → ℂ)))
    (dom'₁ : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))) :
    AgreeOnFlat (L * L ^ 0 * M) r
      (fun Y (ζ : dom'₂) ↦ levelZeroScaledCorrection γ w ρ
        (ZMod.torusCast (L ^ 0 * (L * (M * K''))))
        (fun x ↦ torusCoarse L (M * K'') (torusCoarse (L ^ 0) (L * (M * K'')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) L 1 ZMod.torusLift) q α
        (fun _ ↦ Real.pi / q) m' (connectedPolymers (L * K'')) bE p₀ wl₂
        (connectedPolymers (L * K'')) (connectedPolymers (L * K''))
        (connectedPolymers (L * K'')) Y ζ.1)
      (fun Y (ζ : dom'₁) ↦ levelZeroScaledCorrectionOf γ w ρ
        (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α
        (fun _ ↦ Real.pi / q) m' (connectedPolymers (L * K'))
        (projectedFluctuationFamily hL h
          (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE)) p₀ wl₁
        (connectedPolymers (L * K')) (connectedPolymers (L * K'))
        (connectedPolymers (L * K')) Y ζ.1) := by
  have hlog := agreeOnFlat_levelZeroFluctuationLogarithmOf_chamber hL hL2 hM hK'' h hLM hoddM
    h4 h3 bE (sc := L ^ 0 * M) (by rw [pow_zero, one_mul]) γ w ρ m Γ bL hq α m' p₀ wl₁ wl₂ hw
    hr Set.univ Set.univ
  exact agreeOnFlat_reblockFamily_chamberLegScaling (n := L ^ 0) (L := L) (M := M)
    (Nc₁ := K'') (Nc₂ := K') (Nu₁ := M * K'') (Nu₂ := M * K') (by omega : 2 ≤ r) α
    (dom₁ := Set.univ) (dom₂ := Set.univ) (fun _ _ ↦ Set.mem_univ _)
    (fun _ _ ↦ Set.mem_univ _) hlog

/-- **Premise (ii) of the agreement at level one, at the data of the flow** (QED3.tex 31a47c5,
proof of thm:rgfl-common-pair l.13779–13789 at its first step, with thm:rgcov-step-comparison
l.13179–13193 and its proof l.13245–13313 at `k = 0`): for odd `L ≥ 5`, `m ≥ 2`, every `T`, `K`,
every level-zero datum, nonzero charge `q`, box radius `p₀ > 0` and leg weights
`activityLegWeight h₁ h₂`, the top torus's own level-zero scaled correction on the side
`K'_0(T + 1)` and the level-zero scaled correction on the side `K'_0(T)` at the projected family
`chamberFlowProjectedFamily L hL m T K bE 0` agree on flat polymers at every margin
`r ≥ 2L + 2` (the print's margin is `14 (2L + 1)`), on arbitrary outgoing connection domains. The
window conditions of `agreeOnFlat_levelZeroScaledCorrection_projectedFluctuationFamily` are
checked at `M = L^m`: `L^m` and the sides are odd powers of `L`, the sides divide, `L ∣ L^m`,
`L^m / L = L^{m-1}` is odd, `4 L < L² ≤ L^m`, `3 L^m + L ≤ L L^m K'_0(T)`; the weights agree on
the reductions of the covering legs (`Extraction.activityLegWeight_ofLex_coverGenProj`).
NARROWER THAN THE PRINT: the photon family only. -/
theorem agreeOnFlat_levelZeroScaledCorrection_chamberFlowProjectedFamily
    (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {m : ℕ} (hm2 : 2 ≤ m) (T K : ℕ)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ mass : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ) {q : ℝ} (hq : q ≠ 0) (α : ℝ)
    (m' : ℂ) (p₀ : ℝ) [Fact (0 < p₀)] (h₁ h₂ : ℝ)
    [Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2, 0 < activityLegWeight h₁ h₂ (ofLex g).1)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
      (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight h₁ h₂ (ofLex g).1)
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    [Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m (T + 1) K 0)))
      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2, 0 < activityLegWeight h₁ h₂ (ofLex g).1)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
      (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m (T + 1) K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight h₁ h₂ (ofLex g).1)
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m (T + 1) K 0))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    {r : ℕ} (hr : 2 * L + 2 ≤ r)
    (dom'₂ : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 *
        (L ^ m * chamberFlowSide L m (T + 1) K 0))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 *
        (L ^ m * chamberFlowSide L m (T + 1) K 0))) (Fin 3) → ℂ)))
    (dom'₁ : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 *
        (L ^ m * chamberFlowSide L m T K 0))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 *
        (L ^ m * chamberFlowSide L m T K 0))) (Fin 3) → ℂ))) :
    AgreeOnFlat (L * L ^ 0 * L ^ m) r
      (fun Y (ζ : dom'₂) ↦ levelZeroScaledCorrection γ w ρ
        (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m (T + 1) K 0))))
        (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m (T + 1) K 0)
          (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m (T + 1) K 0)) x)) L mass Γ bL
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
          chamberFlowSide L m (T + 1) K 0)))) L 1 ZMod.torusLift) q α
        (fun _ ↦ Real.pi / q) m' (connectedPolymers (L * chamberFlowSide L m (T + 1) K 0)) bE p₀
        (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m (T + 1) K 0)))
          (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight h₁ h₂ (ofLex g).1)
        (connectedPolymers (L * chamberFlowSide L m (T + 1) K 0))
        (connectedPolymers (L * chamberFlowSide L m (T + 1) K 0))
        (connectedPolymers (L * chamberFlowSide L m (T + 1) K 0)) Y ζ.1)
      (fun Y (ζ : dom'₁) ↦ levelZeroScaledCorrectionOf γ w ρ
        (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
        (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
          (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L mass Γ bL
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
          chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift) q α
        (fun _ ↦ Real.pi / q) m' (connectedPolymers (L * chamberFlowSide L m T K 0))
        (chamberFlowProjectedFamily L hL m T K bE 0) p₀
        (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
          (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight h₁ h₂ (ofLex g).1)
        (connectedPolymers (L * chamberFlowSide L m T K 0))
        (connectedPolymers (L * chamberFlowSide L m T K 0))
        (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ.1) := by
  have hLpos : 0 < L := by omega
  have hK'' : Odd (chamberFlowSide L m (T + 1) K 0) := by
    unfold chamberFlowSide
    exact hL.pow
  have hLM : L ∣ L ^ m := dvd_pow_self L (by omega)
  have hoddM : Odd (L ^ m / L) := by
    have e : L ^ m = L ^ (m - 1) * L := by
      rw [← pow_succ]
      congr 1
      omega
    rw [e, Nat.mul_div_cancel _ hLpos]
    exact hL.pow
  have h5L : 5 * L ≤ L * L := Nat.mul_le_mul_right L hL5
  have hsq : L * L ≤ L ^ m := by
    rw [← sq]
    exact Nat.pow_le_pow_right hLpos hm2
  have h4 : 4 * L < L ^ m := by linarith
  have hM1 : L ^ m ≤ L ^ m * chamberFlowSide L m T K 0 :=
    Nat.le_mul_of_pos_right _ (NeZero.pos _)
  have hLM1 : L * L ^ m ≤ L * (L ^ m * chamberFlowSide L m T K 0) := Nat.mul_le_mul_left L hM1
  have h5M : 5 * L ^ m ≤ L * L ^ m := Nat.mul_le_mul_right _ hL5
  have h3 : 3 * L ^ m + L ≤ L * (L ^ m * chamberFlowSide L m T K 0) := by linarith
  exact agreeOnFlat_levelZeroScaledCorrection_projectedFluctuationFamily (M := L ^ m)
    (K' := chamberFlowSide L m T K 0) (K'' := chamberFlowSide L m (T + 1) K 0) hL (by omega)
    hL.pow hK'' (chamberFlowSide_dvd_chamberFlowSide L m K 0 (Nat.le_succ T)) hLM hoddM h4 h3
    bE γ w ρ mass Γ bL hq α m' p₀
    (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight h₁ h₂ (ofLex g).1)
    (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m (T + 1) K 0)))
      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight h₁ h₂ (ofLex g).1)
    (fun B hB₁ hB₂ g ↦ (activityLegWeight_ofLex_coverGenProj hB₂ h₁ h₂ g).trans
      (activityLegWeight_ofLex_coverGenProj hB₁ h₁ h₂ g).symm) hr dom'₂ dom'₁

end AbelianGauge
