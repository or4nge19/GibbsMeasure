/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCommonLiftActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionLocality
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.FluctuationShiftIntertwine

/-!
# The shift input of the level-zero comparison, reduced to the columns of `W_0^#`

The shift `ψ^# ↦ ψ^# + W_0^#(s'', B)` of the second localization (QED3.tex 31a47c5 l.11389–11393
and eq:rgnl-finite-activity l.11563–11579 at `k = 0`) acts on the first activity and on the local
term of a polymer `X` only through the old generators of the activity legs admissible for `X`
(prop:rgnl-finite-locality, l.11584–11586). So the shift input `hW` of
`map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift` follows from the correspondence
of the columns of `W_0^#` and `W̄_0^#` of the two tori at those legs under the signed generator
maps.

* `map_inr_firstActivity_levelZeroFirstFamily_mem_adjoin`: the level-zero first activity of `X`
  lies in the subalgebra of the fluctuation generators and of the old generators admissible for
  `X`.
* `levelZeroShift_copyLift_of_columns`: the shift input `hW` from the column identity
  `copySpinorMap (W_0^#₁ v) = W_0^#₂ (copyLegMap v)` at the admissible legs.
* `map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_of_columns`: the level-zero
  finite activity at the chamber along the common lift, REDUCED to that column identity.

The column identity `hcol` is a HYPOTHESIS of the two reductions of this file. In the free form
stated here (free block maps `β_i`, phase maps `τ_i` and connection pairs `ζ_i`) it cannot hold in
general: two unrelated connections give unrelated columns. The theorem is its instance at the
chamber data (the `L`-blocks, the phases of `P_L`, the antiperiodic seam, connection pairs whose
lifts agree on the links meeting `B`):
`copySpinorMap_pairMap_levelZeroFluctuationField_chamber` (LevelZeroCommonLiftColumns.lean:1102:
the seam gauge `exp(iq(λ_T - λ_{T+1}))` on the rows read, the comparison of the seam-free rows of
`H_0 Γ_0` and of the Hölder columns of the two tori), and with it the finite activity at the
chamber, `map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_chamber` in the same
file. NARROWER THAN THE PRINT: the photon family only.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction OddCover Polymer Localization

/-- **The level-zero first activity has only the old generators admissible for its polymer**
(QED3.tex 31a47c5 l.11559–11561 and l.11584–11585): it is a sum of localizations of
`map inr G₁` at subpolymers of `X` (`levelZeroFirstFamily_mem_supportAlg_isActivityLeg`). -/
theorem map_inr_firstActivity_levelZeroFirstFamily_mem_adjoin {N K K' sc : ℕ} [NeZero N]
    [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder (ActivityLeg N sc s)] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (q : ℝ) (L : ℕ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K)) :
    firstActivity 𝒳 (fun X ↦ ({c | weakeningCells L c ⊆ X} : Finset
        (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K))))
      (fun X P ↦ X ∪ P.biUnion (weakeningCells L)) (fun _ ↦ LinearMap.id)
      (fun i X t ↦ map (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) _)
        (levelZeroFirstFamily (sc := sc) γ w ρ p q Zf i X t)) X ∈
      Algebra.adjoin ℂ
        (Set.range (fun u ↦ ι ℂ (LinearMap.inl ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)
            (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) u)) ∪
          (fun v ↦ ι ℂ (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)
            (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) v)) ''
            (supportSpan ℂ {ξ : ActivityLeg N sc s | IsActivityLeg p sc K X ξ} :
              Set (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))) := by
  unfold firstActivity
  refine Subalgebra.sum_mem _ fun i _ ↦ ?_
  rw [LinearMap.id_apply]
  refine localize_mem _ _ _ _ X (S := (Algebra.adjoin ℂ
      (Set.range (fun u ↦ ι ℂ (LinearMap.inl ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)
          (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) u)) ∪
        (fun v ↦ ι ℂ (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ)
          (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) v)) ''
          (supportSpan ℂ {ξ : ActivityLeg N sc s | IsActivityLeg p sc K X ξ} :
            Set (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)))).toSubmodule.toAddSubgroup)
    fun X'' _ P' _ hXP' t' _ ↦ ?_
  have hX''X : X'' ⊆ X := by
    rw [← hXP']
    exact subset_union_left
  exact map_inr_mem_adjoin (supportAlg_mono (fun _ hξ ↦ IsActivityLeg.mono hX''X hξ)
    (levelZeroFirstFamily_mem_supportAlg_isActivityLeg γ w ρ p q Zf i X'' t'))

/-- **The shift input of the level-zero comparison from the columns of `W_0^#`** (QED3.tex
31a47c5, proof of thm:rgcov-step-comparison l.13245–13288 at `k = 0`): if, for every connected
`X ⊆ Y` and `Q ⊆ Y \ X`, the signed spinor map `copySpinorMap` carries the columns of
`(W_0^#, W̄_0^#)` of the smaller torus at the indicator parameters `vertex X + ∑_{j ∈ Q} e_j` and
at every vector `v` of the old generators admissible for `X` to the columns of the top torus at
the lifted parameters and at `copyLegMap v`, then the shift input `hW` of
`map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift` holds: both shifts fix the
fluctuation generators (`ExteriorAlgebra.map_prodMap_fluctuationShift_of_mem_adjoin`), and the
first activity and the local term of `X` lie in the subalgebra of the admissible old generators
(`map_inr_firstActivity_levelZeroFirstFamily_mem_adjoin`, `localInteraction_mem_supportAlg_of_mem`).
-/
theorem levelZeroShift_copyLift_of_columns {L M K' K'' ℓ : ℕ} [NeZero L] [NeZero M] [NeZero K']
    [NeZero K''] [NeZero ℓ] (hL : Odd L) (h : K' ∣ K'') {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {sc : ℕ}
    {s B₁ B₂ : Type*} [DecidableEq s] [Fintype s] [DecidableEq B₁] [DecidableEq B₂]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K''))) sc s)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (β₁ : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B₁)
    (β₂ : (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) → B₂) (m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ₁ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τ₂ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (m' : ℂ)
    (z₁ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (Yt B : Finset (Fin 3 → ℤ))
    (ζ₁ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (ζ₂ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod (L * K')))
    (hcol : ∀ X ∈ connectedPolymers (L * K'), X ⊆ Y → ∀ Q ⊆ Y \ X,
      ∀ v ∈ supportSpan ℂ {ξ : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s |
          IsActivityLeg (ZMod.torusCast (L ^ 0 * (L * (M * K')))) sc (L * K') X ξ},
        copySpinorMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) B s
            (pairMap
              (levelZeroFluctuationField (sc := sc) γ w ρ
                (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β₁ ℓ m Γ bL τ₁ q α L (ζ₁.1 + ζ₁.2)
                (vertex X + ∑ j ∈ Q, Pi.single j 1))
              (barLevelZeroFluctuationField (s := s) (sc := sc) q α L (ζ₁.1 + ζ₁.2)
                (vertex X + ∑ j ∈ Q, Pi.single j 1)) v) =
          pairMap
            (levelZeroFluctuationField (sc := sc) γ w ρ
              (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) β₂ ℓ m Γ bL τ₂ q α L (ζ₂.1 + ζ₂.2)
              (vertex (X.image (copyLift (mul_dvd_mul_left L h) Yt)) +
                ∑ j ∈ Q.image (copyLift (mul_dvd_mul_left L h) Yt), Pi.single j 1))
            (barLevelZeroFluctuationField (s := s) (sc := sc) q α L (ζ₂.1 + ζ₂.2)
              (vertex (X.image (copyLift (mul_dvd_mul_left L h) Yt)) +
                ∑ j ∈ Q.image (copyLift (mul_dvd_mul_left L h) Yt), Pi.single j 1))
            (copyLegMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h)))
              B sc s v)) :
    let V₁ := fun i X t ↦ map (LinearMap.inr ℂ
        ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) _)
      (levelZeroFirstFamily (sc := sc) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K')))) q
        (projectedFluctuationFamily hL h
          (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) z₁) i X t)
    let I₁ := fun X ↦ map (LinearMap.inr ℂ
        ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) _)
      (localInteraction (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦
          cubeIndex sc (L * K') x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X)
    let W₁ := fun t ↦ (fluctuationShift (pairMap
      (levelZeroFluctuationField (sc := sc) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
        β₁ ℓ m Γ bL τ₁ q α L (ζ₁.1 + ζ₁.2) t)
      (barLevelZeroFluctuationField (s := s) (sc := sc) q α L (ζ₁.1 + ζ₁.2) t))).toLinearMap
    let W₂ := fun t ↦ (fluctuationShift (pairMap
      (levelZeroFluctuationField (sc := sc) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K''))))
        β₂ ℓ m Γ bL τ₂ q α L (ζ₂.1 + ζ₂.2) t)
      (barLevelZeroFluctuationField (s := s) (sc := sc) q α L (ζ₂.1 + ζ₂.2) t))).toLinearMap
    ∀ X ∈ connectedPolymers (L * K'), X ⊆ Y → ∀ Q ⊆ Y \ X,
      ∀ x ∈ ({firstActivity (connectedPolymers (L * K'))
                (fun X ↦ ({c | weakeningCells L c ⊆ X} : Finset
                  (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')))))
                (fun X P ↦ X ∪ P.biUnion (weakeningCells L)) (fun _ ↦ LinearMap.id) V₁ X, I₁ X} :
            Set _),
        copyAlgMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) B
            sc s (W₁ (vertex X + ∑ j ∈ Q, Pi.single j 1) x) =
          W₂ (vertex (X.image (copyLift (mul_dvd_mul_left L h) Yt)) +
              ∑ j ∈ Q.image (copyLift (mul_dvd_mul_left L h) Yt), Pi.single j 1)
            (copyAlgMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L
              (mul_dvd_mul_left M h))) B sc s x) := by
  dsimp only [AlgHom.toLinearMap_apply]
  intro X hX hXY Q hQ x hx
  have hmem : x ∈ Algebra.adjoin ℂ
      (Set.range (fun u ↦ ι ℂ (LinearMap.inl ℂ
          ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ)
          (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℂ) u)) ∪
        (fun v ↦ ι ℂ (LinearMap.inr ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ)
          (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℂ) v)) ''
          (supportSpan ℂ {ξ : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s |
            IsActivityLeg (ZMod.torusCast (L ^ 0 * (L * (M * K')))) sc (L * K') X ξ} :
              Set (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℂ))) := by
    rcases hx with rfl | rfl
    · exact map_inr_firstActivity_levelZeroFirstFamily_mem_adjoin γ w ρ _ q L _ _ X
    · exact map_inr_mem_adjoin (localInteraction_mem_supportAlg_of_mem _ _ m' (zero_mem _)
        (fun _ ha ↦ ha) (fun _ ha ↦ ha))
  exact map_prodMap_fluctuationShift_of_mem_adjoin _ _ _ _
    (fun v hv ↦ hcol X hX hXY Q hQ v hv) hmem

/-- **The level-zero finite activity at the chamber along the common lift, REDUCED to the columns
of `W_0^#`** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13288 at `k = 0`):
`map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift` with its shift input supplied by
`levelZeroShift_copyLift_of_columns`. The column identity `hcol` is a hypothesis:
at every connected `X ⊆ Y`, `Q ⊆ Y \ X` and old generator `v` admissible for `X`, the signed
spinor map carries the columns of `(W_0^#, W̄_0^#)` of the smaller torus (connection pair `ζ₁`,
parameters `vertex X + ∑_{j ∈ Q} e_j`) to the columns of the top torus (connection pair `ζ₂`,
lifted parameters) at `copyLegMap v`. With free `β_i`, `τ_i` and `ζ_i`, as here, this hypothesis
cannot hold in general (two unrelated connections give unrelated columns). Its instance at the
chamber data is the theorem `copySpinorMap_pairMap_levelZeroFluctuationField_chamber`
(LevelZeroCommonLiftColumns.lean:1102), and this statement with `hcol` discharged there is
`map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_chamber`. -/
theorem map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_of_columns
    {L M K' K'' ℓ : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] [NeZero ℓ] (hL : Odd L)
    (hM : Odd M) (hK'' : Odd K'') (h : K' ∣ K'') (hLM : L ∣ M) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {sc : ℕ} (hsc : sc = M)
    {s B₁ B₂ : Type*} [DecidableEq s] [Fintype s] [DecidableEq B₁] [DecidableEq B₂]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K''))) sc s)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (β₁ : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → B₁)
    (β₂ : (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) → B₂) (m : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
    (τ₁ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τ₂ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (m' : ℂ)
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
    (ζ₁ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (ζ₂ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K'')))) (Fin 3) → ℂ))
    {Y : Finset (Fin 3 → ZMod (L * K'))} (hY : Y ⊆ Yt.image (latticeProj (L * K')))
    (hcol : ∀ X ∈ connectedPolymers (L * K'), X ⊆ Y → ∀ Q ⊆ Y \ X,
      ∀ v ∈ supportSpan ℂ {ξ : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s |
          IsActivityLeg (ZMod.torusCast (L ^ 0 * (L * (M * K')))) sc (L * K') X ξ},
        copySpinorMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) B s
            (pairMap
              (levelZeroFluctuationField (sc := sc) γ w ρ
                (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β₁ ℓ m Γ bL τ₁ q α L (ζ₁.1 + ζ₁.2)
                (vertex X + ∑ j ∈ Q, Pi.single j 1))
              (barLevelZeroFluctuationField (s := s) (sc := sc) q α L (ζ₁.1 + ζ₁.2)
                (vertex X + ∑ j ∈ Q, Pi.single j 1)) v) =
          pairMap
            (levelZeroFluctuationField (sc := sc) γ w ρ
              (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) β₂ ℓ m Γ bL τ₂ q α L (ζ₂.1 + ζ₂.2)
              (vertex (X.image (copyLift (mul_dvd_mul_left L h) Yt)) +
                ∑ j ∈ Q.image (copyLift (mul_dvd_mul_left L h) Yt), Pi.single j 1))
            (barLevelZeroFluctuationField (s := s) (sc := sc) q α L (ζ₂.1 + ζ₂.2)
              (vertex (X.image (copyLift (mul_dvd_mul_left L h) Yt)) +
                ∑ j ∈ Q.image (copyLift (mul_dvd_mul_left L h) Yt), Pi.single j 1))
            (copyLegMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h)))
              B sc s v)) :
    copyAlgMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) B sc s
        (levelZeroFiniteActivity γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β₁ ℓ m Γ bL τ₁
          q α L m' (projectedFluctuationFamily hL h
            (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) z₁)
          (connectedPolymers (L * K')) ζ₁ Y) =
      levelZeroFiniteActivity γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) β₂ ℓ m Γ bL τ₂
        q α L m' (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE z₂)
        (connectedPolymers (L * K'')) ζ₂ (Y.image (copyLift (mul_dvd_mul_left L h) Yt)) :=
  map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift hL hM hK'' h hLM bE hsc γ w ρ
    β₁ β₂ m Γ bL τ₁ τ₂ q α m' z₁ z₂ hadm hB hBY hz ζ₁ ζ₂ hY
    (levelZeroShift_copyLift_of_columns hL h bE γ w ρ β₁ β₂ m Γ bL τ₁ τ₂ q α m' z₁ Yt B ζ₁ ζ₂ Y
      hcol)

end AbelianGauge
