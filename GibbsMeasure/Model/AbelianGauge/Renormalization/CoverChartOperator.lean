/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverParametrixImage
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverIntertwining
public import GibbsMeasure.Model.ChamberDirac.WeakenedFamiliesGauge

/-!
# Theorem F at the local operators of the chain: the link field and the sign gauge

ROUTE NOTE: theorem F (the fermion expansion on the odd cover is the `σ`-weighted image of the
expansion on the smaller torus) is NOT in the print; it is the lane's route to the fermion half of
prop:rgcov-projected-system (QED3.tex 31a47c5 l.12941–13054, the exact intertwining
l.12941–12952). Its image level `isWeightedImage_sum_perturbedParametrixPiece`
(CoverParametrixImage) takes the premises `hR`, `hF` at every lift of a corner. This file proves
the link-field and sign-gauge half of `hR` at the chain's local operators
`chartPenalizedOperatorC`:

* `chartFoldLinkField_pullback_siteProj`: the fold, at a corner `k` of the cover, of the plain
  pullback `u ∘ p` of a link field is the fold of `u` at the projected corner `p k`
  (`siteProj_chartSite`: the chart of `k` projects onto the chart of `p k`);
* `chartPenalizedOperatorC_signedPullback_eq`: at the signed pullback link field
  `(z ∘ p) · dσ` and the signed phases `ψ₂ σ`, the local operator of the cover at `k` is
  `D_kᴴ F_{p k} D_k`, `D_k` the diagonal of the antiperiodic sign along the folded chart of `k` —
  the shape of `hR`. REDUCTION on the identity of the two folded means (premises `hP₁`, `hPL`,
  named first; not proved here: they need the block structure of the cover against that of the
  smaller torus).

The sign gauge on the folded chart is exactly the one of `chartPenalizedOperatorC_gauge` at
`h = σ`: the open point of the previous round on `DeterminantGauge` is settled in that direction.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge CubicalCell Parametrix AffineSignedPerm

namespace AbelianGauge.OddCover

variable {n : ℕ} {J N K : ℕ} [NeZero J] [NeZero N] [NeZero K]

omit [NeZero N] in
/-- **The fold of a plain pullback is the fold at the projected corner**: for `sc K = N` and a
block side `a ∣ N`, at a corner `k` of the cover `(ℤ/J K)^{n+1}` the fold of the link field
`u ∘ p` of the cover is the fold of `u` at the corner `p k` of `(ℤ/K)^{n+1}`; every read of the
fold is at a link of the chart of `k`, which projects onto the chart of `p k`
(`siteProj_chartSite`). -/
theorem chartFoldLinkField_pullback_siteProj {G : Type*} [One G] [Inv G] {a : ℕ}
    (Jc sc : ℕ) (hN : sc * K = N) (ha : a ∣ N) (k : Fin (n + 1) → ZMod (J * K))
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → G) :
    chartFoldLinkField (ZMod.torusCast (J * N)) a Jc sc k
        (fun c ↦ u (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) =
      chartFoldLinkField (ZMod.torusCast N) a Jc sc (siteProj J K k) u := by
  funext b
  simp only [chartFoldLinkField, Equiv.symm_apply_apply, siteProj_chartSite Jc sc hN ha k]

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B₁ Bc B₂ Bc₂ : Type*} [DecidableEq B₁] [Fintype B₁]
  [DecidableEq Bc] [DecidableEq B₂] [Fintype B₂] [DecidableEq Bc₂] (L ℓ₁ : ℕ) [NeZero L]
  [NeZero ℓ₁] (M : ℝ) (Jc sc : ℕ) (Γ : Matrix s s ℂ)

/-- **`hR` of theorem F at the chain's local operators, up to the folded means** (ROUTE NOTE: the
coincidence theorem F is not in the print; REDUCTION on `hP₁`, `hPL`, named first). PREMISES: the
block pullbacks along the folded chart of `k` of the fine and coarse means of the cover (blocks
`β₂`, coarse map `π₂`, phases `ψ₂`, `ψL₂`) equal those along the folded chart of `p k` of the means
of the smaller torus (`β₁`, `π₁`, `ψ₁`, `ψL₁`) — not proved here. For `sc K = N` and `L ℓ₁ ∣ N`, at
the signed pullback link field `(z ∘ p) · dσ` and the signed phases `ψ₂ σ` of the cover, the local
operator at the corner `k` is the local operator of the smaller torus at `p k` conjugated by the
diagonal of the antiperiodic sign `σ = fermionSignCircle` along the folded chart of `k`: the premise
`hR` of `isWeightedImage_sum_perturbedParametrixPiece` at `R₂ = chartPenalizedOperatorC (cover)`,
`R₁ = chartPenalizedOperatorC`. From `chartPenalizedOperatorC_gauge` at `h = σ` and
`chartFoldLinkField_pullback_siteProj`. -/
theorem chartPenalizedOperatorC_signedPullback_eq (β₁ : (Fin (n + 1) → ZMod N) → B₁)
    (π₁ : B₁ → Bc) (ψL₁ : B₁ → ℂˣ) (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂) (π₂ : B₂ → Bc₂) (ψL₂ : B₂ → ℂˣ)
    (ψ₂ : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (cf : Bool × Bool → ℂ) (k : Fin (n + 1) → ZMod (J * K))
    (hP₁ : blockPullback (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘
        chartFold (L * ℓ₁) Jc) (fun y ν ↦ (y ν).val / (L * ℓ₁))
        (blockLiftUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1) ψ₂ *
          blockAverageUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1) ψ₂) =
      blockPullback (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc (siteProj J K k) ∘
        chartFold (L * ℓ₁) Jc) (fun y ν ↦ (y ν).val / (L * ℓ₁))
        (blockLiftUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ *
          blockAverageUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁))
    (hPL : blockPullback (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘
        chartFold (L * ℓ₁) Jc) (fun y ν ↦ (y ν).val / (L * ℓ₁))
        (blockLiftUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1) ψ₂ *
          blockMeanUnits (s := s) π₂ ψL₂ *
          blockAverageUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1) ψ₂) =
      blockPullback (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc (siteProj J K k) ∘
        chartFold (L * ℓ₁) Jc) (fun y ν ↦ (y ν).val / (L * ℓ₁))
        (blockLiftUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ *
          blockMeanUnits (s := s) π₁ ψL₁ *
          blockAverageUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁))
    (hN : sc * K = N) (ha : L * ℓ₁ ∣ N) :
    chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
        ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₂ v * Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf k =
      (gaugeDiag (n := n) (s := s) (fermionSignCircle (J := J) (N := N) ∘
          (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘ chartFold (L * ℓ₁) Jc)))ᴴ *
        chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf (siteProj J K k) *
        gaugeDiag (n := n) (s := s) (fermionSignCircle (J := J) (N := N) ∘
          (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘ chartFold (L * ℓ₁) Jc)) := by
  have hp : ∀ μ : Fin (n + 1), ZMod.torusCast (J * N) (Pi.single μ 1) = Pi.single μ 1 :=
    fun μ ↦ ZMod.torusCast_single (J * N) μ
  have hg := chartPenalizedOperatorC_gauge γ w ρ (ZMod.torusCast (J * N)) L ℓ₁ β₂ M Jc sc Γ π₂
    ψL₂ (fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) ψ₂
    (fermionSignCircle (J := J) (N := N)) 1 1 hp cf k
  simp only [Pi.one_apply, mul_one, inv_one] at hg
  refine hg.trans (congrArg (fun X : Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) ×
      SignedPerm (Fin (n + 1))) × s) (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) ×
      SignedPerm (Fin (n + 1))) × s) ℂ ↦
    (gaugeDiag (n := n) (s := s) (fermionSignCircle (J := J) (N := N) ∘
      (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘ chartFold (L * ℓ₁) Jc)))ᴴ * X *
    gaugeDiag (n := n) (s := s) (fermionSignCircle (J := J) (N := N) ∘
      (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘ chartFold (L * ℓ₁) Jc))) ?_)
  unfold chartPenalizedOperatorC chartBlockedChamberDiracC
  rw [chartFoldLinkField_pullback_siteProj Jc sc hN ha k z₁, hP₁, hPL]

end AbelianGauge.OddCover
