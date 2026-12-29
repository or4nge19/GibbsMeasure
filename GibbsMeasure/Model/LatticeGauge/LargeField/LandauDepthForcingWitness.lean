/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthBall
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthFlat
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthNormaliserTrace
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthSliceTrace
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthTraceCoordinates
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionExpansion
public import GibbsMeasure.Model.LatticeGauge.PlaquetteDivergenceColourWitness

/-!
# Nonzero forcing on multiscale cells

One non-corner site makes the real range of the projection nontrivial. On the flat
background the relative gauge step therefore moves the zero field, with unique
site parameter and nonzero traceless link logarithm. The radii here can depend
on the finite system.
-/

@[expose] public section

open Finset Filter Topology Matrix Complex NormedSpace Metric ScaledSup
open scoped Matrix.Norms.L2Operator

/-- A nonzero real idempotent has a real fixed vector at every positive
scaled norm, obtained by normalising any nonzero column. -/
theorem Matrix.exists_star_mulVec_eq_self_of_isIdempotentElem
    {J I : Type*} [Fintype J] [Fintype I] {R : Matrix J J ℂ}
    (hR : IsIdempotentElem R) (hne : R ≠ 0) (hr : R.map (starRingEnd ℂ) = R)
    (Y : ScaledSupData ℂ J I ℂ) {t : ℝ} (ht : 0 < t) :
    ∃ f : J → ℂ, R *ᵥ f = f ∧ star f = f ∧ ‖ofFun Y f‖ = t := by
  obtain ⟨j, hj⟩ : ∃ j, R.col j ≠ 0 := by
    by_contra! h
    exact hne (Matrix.ext fun i j ↦ congrFun (h j) i)
  have hc : star (R.col j) = R.col j :=
    funext fun i ↦ congrArg (fun M : Matrix J J ℂ ↦ M i j) hr
  have he : R *ᵥ R.col j = R.col j := by rw [← col_mul_eq_mulVec_col, hR.eq]
  have hp : 0 < ‖ofFun Y (R.col j)‖ := norm_pos_iff.mpr fun h ↦ hj (congrArg toFun h)
  let a := t / ‖ofFun Y (R.col j)‖
  refine ⟨(a : ℂ) • R.col j, by rw [mulVec_smul, he], by rw [star_smul, hc, Complex.star_def,
    conj_ofReal], ?_⟩
  change ‖(a : ℂ) • ofFun Y (R.col j)‖ = t
  rw [norm_smul, norm_real, Real.norm_eq_abs, abs_of_pos (div_pos ht hp), div_mul_cancel₀ _ hp.ne']

/-- info:
'Matrix.exists_star_mulVec_eq_self_of_isIdempotentElem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_star_mulVec_eq_self_of_isIdempotentElem

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype n] [DecidableEq n]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {L : ℕ} [NeZero L]

local notation "A" => Matrix n n ℂ
local notation "𝔼" => EuclideanSpace ℂ κ

/-- Every tower with a non-corner site admits arbitrarily small nonzero
forcings at which the relative retraction moves the zero field. -/
theorem exists_relativeLandauRetraction_nonzero_of_layerCorner_ne
    (b : Module.Basis κ ℝ (tracelessSelfAdjoint n))
    {c : ℂ} (hb : ∀ i j, ((b i : A) * b j).trace = if i = j then c else 0)
    (hc : c ≠ 0) (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let p := fun i ↦ c⁻¹ •
      ((traceLinearMap n ℂ ℂ) ∘ₗ LinearMap.mulLeft ℂ (b i : A)).toContinuousLinearMap
    let σ := tracelessAdjointColour b hb hc
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ x : X, layerCorner L K Ω x ≠ x →
    ∀ F, IsContourChoice (ι := ι) F →
    let W := (1 : LatticeLink X ι → unitary A)
    let w := layerScale L K Ω
    let U := fun l ↦ σ (W l)
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z σ)
    let J := {x : X × κ // x.1 ∈ (univ : Finset X)}
    let R := multiscaleLandauProjection univ L K Ω U Q a
    let D := (torusDiffMatrix U).submatrix id (Subtype.val : J → X × κ)
    let hw := fun x ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
    let E := ScaledSupData.ofScale (fun q : J ↦ w q.1.1) (fun _ ↦ hw _) 0
      (fun j ↦ w j.1.1) (fun _ ↦ (hw _).le) 1 D.mulVecLin
    let Y : ScaledSupData ℂ J Empty ℂ := ScaledSupData.ofScale
      (fun q ↦ w q.1.1) (fun _ ↦ hw _) 2 0 (fun _ ↦ le_rfl) 0 0
    let u := fun (l : J → ℂ) (z : X) ↦
      let g := b.equivFun.symm (fun i ↦ (l ⟨(z, i), mem_univ z⟩).re)
      selfAdjoint.expUnitary (-(⟨g, g.2.1⟩ : selfAdjoint A))
    let div := fun y ↦ R *ᵥ fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W y q.1.1)
    let data := fun y (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)) ↦
      towerNewCoord F W i y l.1
    ∀ O ∈ 𝓝 (0 : FineField ι A L N K),
    ∃ α > 0, ∃ τ > 0, ∀ t : ℝ, 0 < t → t ≤ τ →
    ∃ (f l : J → ℂ) (y : FineField ι A L N K),
      R *ᵥ f = f ∧ star f = f ∧ ‖ofFun Y f‖ = t ∧ l ≠ 0 ∧ y ≠ 0 ∧ y ∈ O ∧
      (∀ j, (y j : A) ∈ tracelessSelfAdjoint n) ∧ data y = data 0 ∧
      let sol := fun m z ↦ ‖ofFun E m‖ ≤ α ∧ star m = m ∧
        twistField W z = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u m) W ∧ div z = f ∧ ∀ i ≤ K, ∀ a ∈ levelSites L N K Ω i,
            towerNormalizerQuotient F W (u m) W i a = 1
      sol l y ∧ ∀ m z, sol m z → (∀ j, ‖(z j : A)‖ < Real.pi) → m = l ∧ z = y := by
  intro p σ
  obtain ⟨hCσ, hp, hpb, hσ, hU⟩ := tracelessAdjointColour_trace_coordinates b hb hc
  have hreal (u i j) :
      starRingEnd ℂ ((σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i) =
        (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i := by
    have hj : star (b j : A) = (b j : A) := (b j).2.1
    rw [hU, starRingEnd_apply, ← hp, ← unitaryConj_star, hj]
  obtain ⟨η, hη, δ, hδ, ε, hε, α₀, hα₀, ϱ₀, ν, step⟩ :=
    exists_relativeLandauRetraction (ι := ι) b (fun _ hx ↦ hx.1) p hp hpb σ hCσ hσ
      hreal hL ha
  refine ⟨ν, ϱ₀, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hΩ X x hx F hF W w U Q J R D hw E Y u div data O hO
  let Z : ScaledSupData ℂ (CornerIndex L K Ω univ κ) Empty ℂ := ScaledSupData.ofScale
    (fun q ↦ (w q.1.1)⁻¹) (fun _ ↦ inv_pos.mpr (hw _)) (Fintype.card ι)
    0 (fun _ ↦ le_rfl) 0 0
  have hnear := eventually_all.mpr fun i : Fin (K + 1) ↦
    eventually_towerNormalizerQuotient_mem_tracelessSelfAdjoint F W (Nat.le_of_lt_succ i.2) hδ
  obtain ⟨a₁, ha₁, hbr, hlip, -⟩ :=
    exists_normalizerResidual_lipschitz_of_flat b (fun _ hy ↦ hy.1) p hpb σ
      hg.isMultiscaleGeometry hF hη E Z (fun _ ↦ pow_zero _) (fun _ ↦ rfl) _ hnear
  let B := ∑ i, ‖(b i : A)‖
  let d := (Fintype.card ι : ℝ)
  let m := (Fintype.card n : ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  have hm : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨r₀, hr₀, hO'⟩ := Metric.mem_nhds_iff.mp hO
  let α := min (min a₁ α₀) (min (1 / ((m + 1) * (η + B))) (r₀ / (4 * (η + B))))
  have hα : 0 < α := by unfold α; positivity
  have hsmall : m * (2 * ((η + B) * α)) < 2 * Real.pi := by
    have hh : α ≤ 1 / ((m + 1) * (η + B)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at hh
    linarith only [hh, mul_pos (add_pos_of_pos_of_nonneg hη hB) hα, Real.pi_gt_three]
  have sub : closedBall (0 : ScaledSup E) α ⊆ closedBall 0 a₁ :=
    closedBall_subset_closedBall ((min_le_left _ _).trans (min_le_left _ _))
  have hpl (pl : LatticePlaquette X ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤ ε / w pl.site ^ 2 := by
    simp only [plaquetteHolonomy, squareHolonomy, Pi.one_apply, mul_one, inv_one,
      OneMemClass.coe_one, sub_self, norm_zero, W]
    positivity
  let G := FineField ι A L N K
  let v := fun l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω l
  let S := covariantGradScaling (Pi.single · 1) W v
    (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (fun z ↦ v z.1 ^ 2)
    (fun _ ↦ sq_nonneg _)
  have run := step hN hϱ hg hΩ F W hF
    (fun l _ hy ↦ Matrix.unitary_mul_mul_star_mem_tracelessSelfAdjoint (W l) hy)
    (fun l ↦ hU (W l)) hpl α hα ((min_le_left _ _).trans (min_le_right _ _)) {0}
  let τ := η * α / (4 * d)
  have hτ : 0 < τ := by unfold τ d; positivity
  obtain ⟨-, l, r, realStep, -⟩ := run (by
    intro y hy
    have hy' : y = 0 := hy.1
    subst y
    simp only [twistField_zero]
    refine ⟨?_, fun l hl m hm ↦ hlip l (sub hl) m (sub hm)⟩
    intro l hl i hi z _
    refine hbr l (sub hl) ⟨i, Nat.lt_succ_of_le hi⟩ ?_ z
    intro q
    let g := b.equivFun.symm fun j ↦ (toFun l ⟨(q, j), mem_univ q⟩).re
    change (-(g : A)).trace = 0
    rw [trace_neg, g.2.2, neg_zero])
  have hR : R ≠ 0 := multiscaleLandauProjection_ne_zero_of_layerCorner_ne univ (mem_univ x) hx
  have hR₂ : IsIdempotentElem R :=
    (isStarProjection_multiscaleLandauProjection' univ U Q a).isIdempotentElem
  have hQ : Q.map (starRingEnd ℂ) = Q := map_starRingEnd_cellKernelMatrix L K Ω fun c z ↦
    starRingEnd_gaugeAverageKernel_apply_single_eq F K Ω W c z hreal
  have hr : R.map (starRingEnd ℂ) = R :=
    map_starRingEnd_multiscaleLandauProjection univ (fun j ↦ hreal (W j)) hQ a
  refine ⟨α, hα, τ, hτ, ?_⟩
  intro t ht htτ
  obtain ⟨f, hf, hfs, hn⟩ := Matrix.exists_star_mulVec_eq_self_of_isIdempotentElem
    hR₂ hR hr Y ht
  have hf₀ : f ≠ 0 := by
    intro he
    rw [he, show ofFun Y 0 = 0 from rfl, norm_zero] at hn
    exact ht.ne hn
  obtain ⟨⟨hl, hs, ho, hv, hd, hq, -⟩, hu, -, -, -, hdata, -⟩ :=
    realStep (0, f) ⟨⟨rfl, by
      change ‖(0 : ScaledSup S)‖ ≤ 2 * τ
      rw [norm_zero]
      positivity⟩, hf, hfs, hn.le.trans htτ⟩
  let l₀ := l (0, f)
  let y := r (0, f)
  change twistField W y = gaugeTransform _ _ (u l₀) (twistField W 0) at hv
  change div y = f at hd
  have hy : y ≠ 0 := by
    intro he
    apply hf₀
    rw [← hd, he]
    simp only [backgroundDivergence_apply, sum_sub_distrib, map_sub, map_sum, Pi.zero_apply,
      ZeroMemClass.coe_zero, map_zero, sum_const_zero, sub_self, div]
    exact Matrix.mulVec_zero R
  have htr : ∀ j, (y j : A) ∈ tracelessSelfAdjoint n := by
    let g := fun z : X ↦ b.equivFun.symm (fun i ↦ (l₀ ⟨(z, i), mem_univ z⟩).re)
    apply (mem_iff_of_twistField_eq_gaugeTransform (𝔤 := tracelessSelfAdjoint n) le_rfl le_rfl
      (Pi.single · 1) W (fun z ↦ ⟨g z, (g z).2.1⟩) (fun z ↦ (g z).2) 0 y hv ?_).mpr
    · simp
    · intro j
      simp only [Pi.zero_apply, ZeroMemClass.coe_zero, sub_zero]
      exact (mul_le_mul_of_nonneg_left (ho j) hm).trans_lt hsmall
  have hl₀ : l₀ ≠ 0 := by
    intro he
    have hu₀ : u l₀ = 1 := by
      rw [he]
      funext z
      simp only [Module.Basis.equivFun_symm_apply, AddSubmonoidClass.coe_finsetSum,
        SetLike.val_smul, Pi.zero_apply, zero_re, zero_smul, sum_const_zero, Pi.one_apply, u]
      change selfAdjoint.expUnitary (-(0 : selfAdjoint A)) = 1
      rw [neg_zero, selfAdjoint.expUnitary_zero]
    rw [hu₀, gaugeTransform_one] at hv
    apply hy
    funext j
    have he' : selfAdjoint.expUnitary (y j) = selfAdjoint.expUnitary (0 : selfAdjoint A) :=
      mul_right_cancel (show selfAdjoint.expUnitary (y j) * W j =
        selfAdjoint.expUnitary (0 : selfAdjoint A) * W j from congrFun hv j)
    have hπ : ‖(y j : A)‖ < Real.pi := by
      have hh : α ≤ 1 / ((m + 1) * (η + B)) := (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at hh
      refine (ho j).trans_lt ?_
      linarith only [hh, mul_nonneg hm (mul_nonneg (add_nonneg hη.le hB) hα.le),
        Real.pi_gt_three]
    rw [← argSelfAdjoint_expUnitary (x := y j) hπ, he']
    exact argSelfAdjoint_expUnitary (x := (0 : selfAdjoint A)) (by simp [Real.pi_pos])
  have hyo : y ∈ O := by
    apply hO'
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr₀]
    intro j
    have hh : α ≤ r₀ / (4 * (η + B)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at hh
    refine (ho j).trans_lt ?_
    linarith only [hh, hr₀]
  refine ⟨f, l₀, y, hf, hfs, hn, hl₀, hy, hyo, htr, hdata, ?_⟩
  intro sol
  refine ⟨⟨mem_closedBall_zero_iff.mp hl, hs, ?_, hd, ?_⟩, ?_⟩
  · rwa [twistField_zero] at hv
  · simpa only [twistField_zero] using hq
  · rintro m z ⟨hm, hs', hv', hd', hq'⟩ hz
    exact hu m z ⟨mem_closedBall_zero_iff.mpr hm, hs', hz, by rwa [twistField_zero],
      hd', by simpa only [twistField_zero] using hq', fun j hj ↦ (hj (by simp [hΩ])).elim⟩

/-- info:
'LatticeGauge.LargeField.exists_relativeLandauRetraction_nonzero_of_layerCorner_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_relativeLandauRetraction_nonzero_of_layerCorner_ne

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- On every positive-depth full tower, the Pauli retraction produces
a nonzero projected divergence on the zero-data, zero-action fibre. -/
theorem exists_ne_zero_projectedDivergence_pauli (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∀ N K : ℕ, ∀ [NeZero N], ν ≤ N →
    let X := Fin 2 → ZMod (towerSize L N (K + 1))
    let Ω := fun _ : ℕ ↦ (univ : Finset X)
    let W := (1 : LatticeLink X (Fin 2) → unitary M₂)
    let b := Matrix.pauliTracelessBasis
    let p := fun i ↦ (2 : ℂ)⁻¹ •
      ((traceLinearMap (Fin 2) ℂ ℂ) ∘ₗ LinearMap.mulLeft ℂ (b i : M₂)).toContinuousLinearMap
    let σ := tracelessAdjointColour b trace_coe_pauliTracelessBasis_mul two_ne_zero
    let Q := cellKernelMatrix L (K + 1) Ω
      (fun c z ↦ gaugeAverageKernel L N (K + 1) contourFamily (K + 1) Ω W c z σ)
    let R := multiscaleLandauProjection univ L (K + 1) Ω (fun l ↦ σ (W l)) Q 1
    let data := fun y (i : Fin (K + 2)) (c : ↥(retainedBonds L N (K + 1) Ω i)) ↦
      towerNewCoord contourFamily W i y c.1
    ∀ O ∈ 𝓝 (0 : FineField (Fin 2) M₂ L N (K + 1)),
    ∃ y ∈ O, y ≠ 0 ∧
      (∀ j, (y j : M₂) ∈ tracelessSelfAdjoint (Fin 2)) ∧ data y = data 0 ∧
      R *ᵥ (fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W y q.1.1)) ≠ 0 ∧
      ∀ τ : M₂ →L[ℝ] ℝ, (∀ a b, τ (a * b) = τ (b * a)) →
      ∀ P, plaquetteAction (Pi.single · 1) τ P (twistField W y) =
        plaquetteAction (Pi.single · 1) τ P W := by
  obtain ⟨ν, ϱ, h⟩ := exists_relativeLandauRetraction_nonzero_of_layerCorner_ne (ι := Fin 2)
    Matrix.pauliTracelessBasis trace_coe_pauliTracelessBasis_mul two_ne_zero hL (a := 1) one_pos
  refine ⟨ν, ?_⟩
  intro N K _ hN X Ω W b p σ Q R data O hO
  have hg : IsDomainSequence L N (K + 1) 1 ϱ Ω := isDomainSequence_univ _ _ _
  have hx : layerCorner L (K + 1) Ω (1 : X) ≠ 1 := by
    intro he
    have hsize : 1 < towerSize L N (K + 1) :=
      lt_of_lt_of_le (show 1 < L from hL) (Nat.le_mul_of_pos_right _ (NeZero.pos (towerSize L N K)))
    have hh := congrArg ZMod.val (congrFun he 0)
    have hpow : 1 < L ^ (K + 1) := one_lt_pow₀ (show 1 < L from hL) (Nat.succ_ne_zero K)
    rw [layerCorner, layer_univ_eq, val_blockCorner, Pi.one_apply, ZMod.val_one'' hsize.ne',
      Nat.div_eq_of_lt hpow, zero_mul] at hh
    exact Nat.zero_ne_one hh
  obtain ⟨α, _, t, ht, run⟩ := h hN le_rfl hg rfl 1 hx contourFamily
    isContourChoice_contourFamily O hO
  obtain ⟨f, l, y, -, -, hn, -, hy, hyo, htr, hd, ⟨-, -, hv, he, -⟩, -⟩ := run t ht le_rfl
  refine ⟨y, hyo, hy, htr, hd, ?_, ?_⟩
  · intro hzero
    have hf : f = 0 := he.symm.trans hzero
    rw [hf] at hn
    exact ht.ne (hn.symm.trans (norm_eq_zero.mpr rfl)).symm
  · intro τ hτ P
    rw [hv, plaquetteAction_gaugeTransform_of_trace _ τ hτ]

/-- info:
'LatticeGauge.LargeField.exists_ne_zero_projectedDivergence_pauli'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_ne_zero_projectedDivergence_pauli

end LatticeGauge.LargeField
