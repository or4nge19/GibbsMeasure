/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauPerturbedFrame
public import GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormBlockSpinReal
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsJet
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeLogBound
public import GibbsMeasure.Model.LatticeGauge.DomainSequence
public import GibbsMeasure.Model.LatticeGauge.NewAverageNormaliser

/-!
# Real solutions of the perturbed Landau system

The complex uniqueness theorem gives reality by conjugating both equations, including the
derivative part of the scaled ball. Exponentiating the normaliser equation uses the same
local branch at the two unitaries.
-/

@[expose] public section

open Matrix Metric Finset ScaledSup

namespace LatticeGauge

namespace Multiscale

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
  {S : Finset (ι → ZMod n)}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
  {κE κY κZ : Type*} [Fintype κE] [Fintype κY]
  {SE : ScaledSupData ℂ {x : (ι → ZMod n) × κ // x.1 ∈ S} κE ℂ}
  {SY : ScaledSupData ℂ {x : (ι → ZMod n) × κ // x.1 ∈ S} κY ℂ}
  {SZ : ScaledSupData ℂ (CornerIndex L k Ω S κ) κZ ℂ}

/-- For real transport and averaging, a conjugation-equivariant perturbation on the ball
has a real solution whenever the complex system has exactly one solution there. -/
theorem star_eq_of_existsUnique_multiscaleLandauSystem_perturbed
    (hU : ∀ l i j, starRingEnd ℂ (((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (EuclideanSpace.single j 1)) i) =
      ((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i)
    (hQ : Q.map (starRingEnd ℂ) = Q) (hE : ∀ u, SE.der (star u) = star (SE.der u))
    {𝒞 : ScaledSup SE → ScaledSup SZ} {aE : ScaledSup SE → ScaledSup SY}
    {V : ScaledSup SE → ScaledSup SY →L[ℂ] ScaledSup SY}
    {f : ScaledSup SY} {r : ScaledSup SZ} {α : ℝ}
    (hf : star (toFun f) = toFun f) (hr : star (toFun r) = toFun r)
    (hreal : ∀ l ∈ closedBall (0 : ScaledSup SE) α,
      toFun (𝒞 (ofFun SE (star (toFun l)))) = star (toFun (𝒞 l)) ∧
      toFun (aE (ofFun SE (star (toFun l)))) = star (toFun (aE l)) ∧
      ∀ y, toFun (V (ofFun SE (star (toFun l))) (ofFun SY (star y))) =
        star (toFun (V l (ofFun SY y)))) :
    let P := fun l : ScaledSup SE ↦ l ∈ closedBall (0 : ScaledSup SE) α ∧
      multiscaleLandauProjection S L k Ω U Q a *ᵥ (laplacianOn S U *ᵥ toFun l +
        toFun (V l (ofFun SY (laplacianOn S U *ᵥ toFun l))) + toFun (aE l)) = toFun f ∧
      averageOn S L k Ω Q *ᵥ toFun l + toFun (𝒞 l) = toFun r
    (∃! l, P l) → ∀ l, P l → star (toFun l) = toFun l := by
  intro P hu l hl
  obtain ⟨hb, h₁, h₂⟩ := hl
  obtain ⟨hC, hA, hV⟩ := hreal l hb
  have hD : (laplacianOn S U).map (starRingEnd ℂ) = laplacianOn S U := by
    simp only [laplacianOn, ← submatrix_map, Matrix.map_mul,
      conjTranspose_map (starRingEnd ℂ) fun _ ↦ rfl, map_starRingEnd_torusDiffMatrix hU]
  have hB : (averageOn S L k Ω Q).map (starRingEnd ℂ) = averageOn S L k Ω Q := by
    rw [averageOn, ← submatrix_map, hQ]
  have hR := map_starRingEnd_multiscaleLandauProjection
    (L := L) (k := k) (Ω := Ω) S hU hQ a
  have hh : P (ofFun SE (star (toFun l))) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff] at hb ⊢
      refine (ScaledSup.norm_le_iff ((norm_nonneg _).trans hb)).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [toFun_ofFun, Pi.star_apply, norm_star]
        exact (weight_mul_norm_le l i).trans hb
      · rw [toFun_ofFun, hE, Pi.star_apply, norm_star]
        exact (derWeight_mul_norm_le l j).trans hb
    · rw [toFun_ofFun, mulVec_star_of_map_starRingEnd_eq hD, hV, hA, ← star_add,
        ← star_add, mulVec_star_of_map_starRingEnd_eq hR, h₁, hf]
    · rw [toFun_ofFun, mulVec_star_of_map_starRingEnd_eq hB, hC, ← star_add, h₂, hr]
  exact congrArg ScaledSup.toFun (hu.unique hh ⟨hb, h₁, h₂⟩)

end Multiscale

open Multiscale NormedSpace Complex

/-- Reading a family at the corners is equivalent to reading it on the retained sites,
including the finest layer. Each retained block is represented by its own corner. -/
theorem forall_levelSites_iff_forall_layerCorner {ι : Type*} [Fintype ι] [LinearOrder ι]
    {L N K : ℕ} [NeZero L] [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom : IsMultiscaleGeometry L K Ω) (hΩ : Ω 0 = univ)
    (P : (i : ℕ) → (ι → ZMod (towerSize L N i)) → Prop) :
    (∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i, P i y) ↔
      ∀ x, layerCorner L K Ω x = x →
        P (K - layer K Ω x) (towerIndex L N K (K - layer K Ω x) x) := by
  constructor
  · intro h x _
    refine h _ (Nat.sub_le _ _) _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨?_, ?_⟩, rfl⟩)
    · rw [hΩ]
      exact mem_univ _
    · exact (Nat.sub_sub_self (layer_le K Ω x)).symm
  · intro h i hi y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hl := (mem_filter.mp hx).2
    have hc := layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block x
    have hh := h _ hc
    rw [layer_layerCorner hgeom.one_le hgeom.nested hgeom.block, hl, Nat.sub_sub_self hi] at hh
    have he : towerIndex L N K i (layerCorner L K Ω x) = towerIndex L N K i x := by
      apply (towerIndex_eq_iff hi).2
      rw [layerCorner, hl, blockCorner_blockCorner hgeom.one_le]
    rwa [he] at hh

/-- The logarithmic normaliser equation on corner coordinates is equivalent to the
unitary equation on all retained sites. Only the difference of the logarithms needs to
be in the real colour space. -/
theorem exists_towerNormalizerQuotient_eq_iff_corner_localLog {A κ : Type*} [CStarAlgebra A]
    {𝔤 : Submodule ℝ A} (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ y ∈ 𝔤, (∀ a, p a y = 0) → y = 0) :
    ∃ δ > 0, ∀ {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsMultiscaleGeometry L K Ω → Ω 0 = univ →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool)))
        (U W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (u : (ι → ZMod (towerSize L N K)) → unitary A)
        (R : (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary A),
      let Q := towerNormalizerQuotient F U u W
      let r := fun v : unitary A ↦ I • localLog ℂ A (v : A)
      (∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i,
        ‖(Q i y : A) - 1‖ < δ ∧ ‖(R i y : A) - 1‖ < δ ∧ r (Q i y) - r (R i y) ∈ 𝔤) →
      ((∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i, Q i y = R i y) ↔
        ∀ q : CornerIndex L K Ω univ κ, let i := K - layer K Ω q.1.1
          let y := towerIndex L N K i q.1.1
          p q.1.2 (r (Q i y)) = p q.1.2 (r (R i y))) := by
  obtain ⟨δ, hδ, he⟩ := exists_exp_localLog_eq_of_norm_sub_one_lt A
  refine ⟨δ, hδ, ?_⟩
  intro ι _ _ L N K _ _ Ω hg hΩ F U W u R Q r hs
  have hc := (forall_levelSites_iff_forall_layerCorner hg hΩ
    (fun i y ↦ ‖(Q i y : A) - 1‖ < δ ∧ ‖(R i y : A) - 1‖ < δ ∧
      r (Q i y) - r (R i y) ∈ 𝔤)).mp hs
  rw [forall_levelSites_iff_forall_layerCorner hg hΩ (fun i y ↦ Q i y = R i y)]
  constructor
  · intro h q
    dsimp only
    rw [h _ q.2.1]
  · intro h x hx
    let i := K - layer K Ω x
    let y := towerIndex L N K i x
    obtain ⟨hQ, hR, hmem⟩ := hc x hx
    have hdiff : r (Q i y) - r (R i y) = 0 := by
      refine hp _ hmem fun a ↦ ?_
      rw [map_sub]
      exact sub_eq_zero.mpr (h ⟨(x, a), hx, mem_univ x⟩)
    have hlog := smul_right_injective A I_ne_zero (sub_eq_zero.mp hdiff :
      I • localLog ℂ A (Q i y : A) = I • localLog ℂ A (R i y : A))
    apply Subtype.ext
    exact (he _ hQ).1.symm.trans ((congrArg NormedSpace.exp hlog).trans (he _ hR).1)

end LatticeGauge
