/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeContour
public import GibbsMeasure.Model.LatticeGauge.NewAverageSecondJetFlat
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeAverageDirichlet
public import GibbsMeasure.Model.LatticeGauge.BlockInterpolation
public import GibbsMeasure.Model.LatticeGauge.PlaquetteDivergenceColourWitness

/-!
# A joint witness for the normalised Landau step

At depth zero a target supported at the origin gives a nonconstant gauge and a
nonzero transformed field. The average is the identity on this layer, so the
normaliser remainder is constant on a positive radius ball. The Pauli basis gives
a special unitary displacement in every nonzero lattice dimension.
-/

@[expose] public section

open Finset Matrix Metric Complex NormedSpace ScaledSup Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open Multiscale

variable {ι : Type*} [Finite ι] [LinearOrder ι]

/-- At the finest level on a flat torus there are arbitrarily small nonzero
displacements in every nontrivial colour space satisfying the frame assumptions. -/
theorem exists_normalisedLandauStep_displacement {A κ : Type*} [CStarAlgebra A]
    [Fintype κ] [DecidableEq κ] {𝔤 : Submodule ℝ A} [Nontrivial 𝔤]
    (b : Module.Basis κ ℝ 𝔤) (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (p : κ → A →L[ℂ] ℂ) (hp : ∀ i y, p i (star y) = star (p i y))
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cσ * ‖(u : A) - 1‖)
    (hreal : ∀ u i j, starRingEnd ℂ ((σ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
      (EuclideanSpace.single j 1) i) =
      (σ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1) i)
    (μ : ι) (N₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 < N ∧ N₀ ≤ N ∧
      ∃ (v : 𝔤) (u : (ι → ZMod N) → unitary A) (Y : LatticeLink (ι → ZMod N) ι → selfAdjoint A),
        let z := selfAdjoint.expUnitary (-(⟨v, h𝔤 v.2⟩ : selfAdjoint A))
        z ≠ 1 ∧ ‖(z : A) - 1‖ < ε ∧ u 0 = z ∧ (∀ x ≠ 0, u x = 1) ∧
        twistField 1 Y = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          u 1 ∧ Y ≠ 0 := by
  let := Fintype.ofFinite ι
  let : Nonempty ι := ⟨μ⟩
  obtain ⟨η, hη, δ, hδ, ε₀, hε₀, ϱ, ν, step⟩ :=
    existsUnique_normalisedLandauStep (ι := ι) (L := 2) b h𝔤 p hp hpb σ hCσ hσ hreal
      le_rfl (a := 1) one_pos
  let N := ν + N₀ + 2
  have hN : 1 < N := by unfold N; omega
  let : NeZero N := ⟨by omega⟩
  let : Fact (1 < N) := ⟨hN⟩
  let X := ι → ZMod (towerSize 2 N 0)
  let Ω := fun _ : ℕ ↦ (univ : Finset X)
  let W : LatticeLink X ι → unitary A := 1
  let U := fun l ↦ σ (W l)
  have hg : IsMultiscaleGeometry 2 0 Ω :=
    isMultiscaleGeometry_const_univ (by norm_num) (by simp)
  have run := step N 0 (by unfold N; omega) Ω contourFamily W hg rfl
    isContourChoice_contourFamily (fun j hj hj' ↦ by omega)
    (fun l x hx ↦ by
      change unitaryConj (W l) x ∈ 𝔤
      simpa [unitaryConj_apply, W] using hx)
    (fun l i j ↦ by
      simp [W, unitaryConj_apply, hpb, EuclideanSpace.single])
    (fun pl ↦ by
      simp only [W, plaquetteHolonomy, squareHolonomy, Pi.one_apply, inv_one, mul_one]
      simpa using div_nonneg hε₀.le (sq_nonneg (layerScale 2 0 Ω pl.site)))
  let g (v : selfAdjoint A) := selfAdjoint.expUnitary (-v)
  let r (z : unitary A) := I • localLog ℂ A (z : A)
  have small (d : ℝ) (hd : 0 < d) :
      ∃ a > 0, ∀ v : selfAdjoint A, ‖v‖ < a → ‖(g v : A) - 1‖ < d ∧ r (g v) = (v : A) := by
    have hc : Continuous fun v : selfAdjoint A ↦ ‖(g v : A) - 1‖ :=
      ((continuous_subtype_val.comp (selfAdjoint.continuous_expUnitary.comp
        continuous_id.neg)).sub continuous_const).norm
    have hn := (hc.continuousAt (x := 0)).eventually
      (gt_mem_nhds (show ‖(g 0 : A) - 1‖ < d by simpa [g] using hd))
    obtain ⟨a, ha, he⟩ := Metric.eventually_nhds_iff_ball.mp
      (hn.and (eventually_localLog_expUnitary_inv (A := A)))
    refine ⟨a, ha, fun v hv ↦ ?_⟩
    obtain ⟨h₁, h₂⟩ := he v (mem_ball_zero_iff.mpr hv)
    refine ⟨h₁, ?_⟩
    rw [expUnitary_inv] at h₂
    unfold r g
    rw [h₂, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  obtain ⟨a, ha, hlog⟩ := small δ hδ
  let B := ∑ i, ‖(b i : A)‖
  let P := ∑ i, ‖p i‖
  have hB : 0 ≤ B := by unfold B; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  let α := min η (a / (B + 1))
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨d, hd, hg'⟩ := small (min ε (min δ (η * α / (2 * P + 1)))) (by positivity)
  obtain ⟨v, hv⟩ := exists_norm_eq 𝔤 (half_pos hd).le
  let v' : selfAdjoint A := ⟨v, h𝔤 v.2⟩
  let z := g v'
  obtain ⟨hclose, hz⟩ := hg' v' (show ‖v‖ < d by rw [hv]; exact half_lt_self hd)
  obtain ⟨hzε, hzδ, hzt⟩ := (show ‖(z : A) - 1‖ < ε ∧ ‖(z : A) - 1‖ < δ ∧
      ‖(z : A) - 1‖ < η * α / (2 * P + 1) by simpa only [lt_min_iff] using hclose)
  have hz1 : z ≠ 1 := by
    intro he
    change r z = (v : A) at hz
    rw [he] at hz
    have hv0 : v = 0 := Subtype.ext (by simpa [r, (localLog_spec ℂ A).2.1] using hz.symm)
    rw [hv0, norm_zero] at hv
    linarith
  let R₀ := fun (i : ℕ) (y : ι → ZMod (towerSize 2 N i)) ↦ if y = 0 then z else 1
  let J := {x : X × κ // x.1 ∈ (univ : Finset X)}
  let Q := cellKernelMatrix 2 0 Ω
    (fun c y ↦ gaugeAverageKernel 2 N 0 contourFamily 0 Ω W c y σ)
  let D := (torusDiffMatrix U).submatrix id (Subtype.val : J → X × κ)
  let w := layerScale 2 0 Ω
  have hw (x : X) : 0 < w x := layerScale_pos (by decide : 0 < 2) x
  let E := ScaledSupData.ofScale (fun q : J ↦ w q.1.1) (fun _ ↦ hw _) 0
    (fun j ↦ w j.1.1) (fun _ ↦ (hw _).le) 1 D.mulVecLin
  let Z : ScaledSupData ℂ (CornerIndex 2 0 Ω univ κ) Empty ℂ := ScaledSupData.ofScale
    (fun q ↦ (w q.1.1)⁻¹) (fun _ ↦ inv_pos.mpr (hw _)) (Fintype.card ι)
    0 (fun _ ↦ le_rfl) 0 0
  let s := fun (l : ScaledSup E) (x : X) ↦
    let y := b.equivFun.symm (fun i ↦ (toFun l ⟨(x, i), mem_univ x⟩).re)
    (⟨y, h𝔤 y.2⟩ : selfAdjoint A)
  let u := fun l x ↦ g (s l x)
  let TN := fun l ↦ towerNormalizerQuotient contourFamily W (u l) (twistField W 0)
  let re := fun (l : ScaledSup E) (q : J) ↦ ((toFun l q).re : ℂ)
  let 𝒞 := fun l ↦ ofFun Z fun q ↦
    let i := 0 - layer 0 Ω q.1.1
    let y := towerIndex 2 N 0 i q.1.1
    (Z.weight q)⁻¹ • p q.1.2 (r (TN l i y) - r (R₀ i y)) -
      (averageOn univ 2 0 Ω Q *ᵥ re l) q
  let ball := closedBall (0 : ScaledSup E) α
  have hs (l) (x : X) :
      ∑ i, re l ⟨(x, i), mem_univ x⟩ • (b i : A) = (s l x : A) := by
    simp only [s, re, Module.Basis.equivFun_symm_apply, AddSubmonoidClass.coe_finsetSum,
      Submodule.coe_smul, Complex.coe_smul]
  have hsmall (l) (hl : l ∈ ball) (x : X) :
      ‖(TN l 0 x : A) - 1‖ < δ ∧ r (TN l 0 x) = (s l x : A) := by
    unfold TN
    rw [towerNormalizerQuotient_self]
    apply hlog
    change ‖(s l x : A)‖ < a
    have ha' := (le_div_iff₀ (by positivity : 0 < B + 1)).mp
      (show α ≤ a / (B + 1) from min_le_right _ _)
    rw [← hs]
    refine lt_of_le_of_lt (b := B * α) ((norm_sum_le _ _).trans ?_) (by nlinarith)
    unfold B
    rw [sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    have hi := weight_mul_norm_le l ⟨(x, i), mem_univ x⟩
    rw [show E.weight ⟨(x, i), mem_univ x⟩ = 1 from pow_zero _, one_mul] at hi
    unfold re
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      (hi.trans (mem_closedBall_zero_iff.mp hl))) (norm_nonneg _)
  have hQ : Q = 1 := by
    apply Matrix.ext
    rintro ⟨x, i⟩ y
    have hx : layer 0 Ω x = 0 := Nat.eq_zero_of_le_zero (layer_le _ _ _)
    simpa only [Matrix.one_apply, @eq_comm _ (x, i) y] using
      cellKernelMatrix_gaugeAverageKernel_apply_of_layer_zero hg contourFamily W σ hx i y
  have hc (l) (hl : l ∈ ball) (q : CornerIndex 2 0 Ω univ κ) :
      toFun (𝒞 l) q = -p q.1.2 (r (R₀ 0 q.1.1)) := by
    have he (i : ℕ) (hi : i = 0) :
        p q.1.2 (r (TN l i (towerIndex 2 N 0 i q.1.1)) - r (R₀ i (towerIndex 2 N 0 i q.1.1))) =
          re l ⟨q.1, mem_univ _⟩ - p q.1.2 (r (R₀ 0 q.1.1)) := by
      subst i
      rw [towerIndex_self, (hsmall l hl q.1.1).2, map_sub, ← hs]
      simp [map_sum, hpb]
    dsimp only [𝒞, toFun_ofFun]
    have hz : Z.weight q = 1 := by
      change ((2 : ℝ) ^ layer 0 Ω q.1.1)⁻¹ ^ Fintype.card ι = 1
      rw [Nat.eq_zero_of_le_zero (layer_le _ _ _), pow_zero, inv_one, one_pow]
    rw [hz, inv_one, one_smul, he _ (Nat.zero_sub _), hQ, averageOn_univ_mulVec, one_mulVec]
    abel
  have hrem (l) (hl : l ∈ ball) (m) (hm : m ∈ ball) :
      ‖𝒞 l - 𝒞 m‖ ≤ η * ‖l - m‖ := by
    have he : 𝒞 l = 𝒞 m := congrArg (ofFun Z) (funext fun q ↦ (hc l hl q).trans (hc m hm q).symm)
    rw [he, sub_self, norm_zero]
    positivity
  have hbranch (l) (hl : l ∈ ball) (i : ℕ) (hi : i ≤ 0) (y) (_ : y ∈ levelSites 2 N 0 Ω i) :
      ‖(TN l i y : A) - 1‖ < δ ∧ r (TN l i y) - r (R₀ i y) ∈ 𝔤 := by
    obtain rfl := Nat.eq_zero_of_le_zero hi
    refine ⟨(hsmall l hl y).1, ?_⟩
    rw [(hsmall l hl y).2]
    apply 𝔤.sub_mem (show (s l y : A) ∈ 𝔤 from
      (b.equivFun.symm fun i ↦ (toFun l ⟨(y, i), mem_univ y⟩).re).2)
    unfold R₀
    split
    · change r (g v') ∈ 𝔤
      rw [hz]
      exact v.2
    · simp [r, (localLog_spec ℂ A).2.1]
  have hzero (x : X) : backgroundDivergence (Pi.single · 1) W 0 x = 0 := by
    refine (backgroundDivergence_apply (Pi.single · 1) W 0 x).trans ?_
    exact Finset.sum_eq_zero fun μ _ ↦ by simp
  have result := run 0 R₀ 0 α 0 ‖(z : A) - 1‖ hα.le (min_le_left _ _) le_rfl
    (norm_nonneg _) hzδ (by
      rw [norm_zero, add_zero, zero_add]
      change 2 * P * ‖(z : A) - 1‖ ≤ η * α
      have := (lt_div_iff₀ (by positivity : 0 < 2 * P + 1)).mp hzt
      nlinarith [norm_nonneg ((z : A) - 1)]) (fun _ ↦ by simp)
    (fun x ↦ le_of_eq ((congrArg (fun y : A ↦ w x ^ 2 * ‖y‖) (hzero x)).trans (by simp)))
    (by exact Matrix.mulVec_zero _) (by exact star_zero _) (fun i _ y _ ↦ by
      unfold R₀
      split
      · exact le_rfl
      · simp) hbranch hrem
  obtain ⟨l, ⟨-, -, -, hq, Y, ht, -, -⟩, -⟩ := result
  have hu (x : X) : u l x = if x = 0 then z else 1 := by
    have hx : x ∈ levelSites 2 N 0 Ω 0 := by
      refine mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, towerIndex_self x⟩
      exact Nat.eq_zero_of_le_zero (layer_le _ _ _)
    have h : TN l 0 x = R₀ 0 x := hq 0 le_rfl x hx
    unfold TN at h
    rw [towerNormalizerQuotient_self] at h
    exact h
  have hx : (Pi.single μ 1 : ι → ZMod N) ≠ 0 := by
    intro he
    have hh := congrFun he μ
    rw [Pi.single_eq_same, Pi.zero_apply] at hh
    exact one_ne_zero hh
  have hu₀ : u l 0 = z := (hu 0).trans (ite_eq_left rfl)
  have hu₁ : u l (Pi.single μ 1) = 1 := (hu _).trans (ite_eq_right hx)
  have he : twistField W Y = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (u l) W := by simpa only [twistField_zero] using ht
  refine ⟨N, hN, by unfold N; omega, v, u l, Y, hz1, hzε, hu₀,
    fun x hx ↦ (hu x).trans (ite_eq_right hx), he, ?_⟩
  intro hy
  change Y = (0 : LatticeLink X ι → selfAdjoint A) at hy
  rw [hy, twistField_zero] at he
  have hh := congrFun he ⟨0, μ⟩
  simp only [gaugeTransform_apply, LatticeLink.target, zero_add, hu₀, hu₁, W, Pi.one_apply,
    inv_one, mul_one] at hh
  exact hz1 hh.symm

/-- info:
'LatticeGauge.exists_normalisedLandauStep_displacement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_normalisedLandauStep_displacement

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

/-- Exercises the contour theorem with the proper traceless colour space, the Pauli
basis and the trace pairing divided by two. The gauge is special unitary at every
site. The endpoints of the first bond have different gauge values. -/
theorem existsUnique_normalisedLandauStep_witness (μ : ι) (N₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 < N ∧ N₀ ≤ N ∧
      ∃ (u : (ι → ZMod N) → unitary M) (Y : LatticeLink (ι → ZMod N) ι → selfAdjoint M),
        (∀ x, (u x : M) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        u 0 ≠ 1 ∧ ‖(u 0 : M) - 1‖ < ε ∧ u (Pi.single μ 1) = 1 ∧
        twistField 1 Y = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          u 1 ∧ Y ≠ 0 := by
  let b := Matrix.pauliTracelessBasis
  let : Nontrivial (Matrix.tracelessSelfAdjoint (Fin 2)) := ⟨⟨b 0, 0, b.ne_zero 0⟩⟩
  let p (i : Fin 3) : M →L[ℂ] ℂ := (2 : ℂ)⁻¹ •
    ((Matrix.traceLinearMap (Fin 2) ℂ ℂ) ∘ₗ LinearMap.mulLeft ℂ (b i : M)).toContinuousLinearMap
  have he (i) (y : M) : p i y = (2 : ℂ)⁻¹ * ((b i : M) * y).trace := rfl
  have hp (i y) : p i (star y) = star (p i y) := by
    have hs : star (b i : M) = (b i : M) := (b i).2.1
    rw [he, he, star_mul, ← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose,
      star_mul, hs, Matrix.trace_mul_comm]
    simp [mul_comm]
  have hpb (i j) : p i (b j : M) = if i = j then 1 else 0 := by
    rw [he, show ((b i : M) * b j).trace = _ from trace_coe_pauliTracelessBasis_mul i j]
    split <;> norm_num
  have hβ : ∀ i j, ((b i : M) * b j).trace = if i = j then 2 else 0 :=
    trace_coe_pauliTracelessBasis_mul
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  let σ := Matrix.tracelessAdjointColour b hβ h2
  have hσ := Matrix.norm_tracelessAdjointColour_sub_one_le_mul_norm hβ h2
  have h𝔤 : Matrix.tracelessSelfAdjoint (Fin 2) ≤ selfAdjoint.submodule ℝ M :=
    fun _ hx ↦ hx.1
  obtain ⟨N, hN, hN₀, v, u, Y, hz, hzε, hu, hu1, ht, hy⟩ :=
    exists_normalisedLandauStep_displacement b h𝔤 p hp hpb σ (by positivity) hσ
      (fun a i j ↦ by
        unfold σ
        rw [Matrix.tracelessAdjointColour_apply_single, Complex.conj_ofReal]) μ N₀ hε
  refine ⟨N, hN, hN₀, u, Y, fun x ↦ ?_, ?_, ?_, ?_, ht, hy⟩
  · by_cases hx : x = 0
    · rw [hx, hu]
      exact Matrix.exp_I_smul_mem_specialUnitaryGroup (-v).2.1 (-v).2.2
    · rw [hu1 x hx]
      exact one_mem _
  · rw [hu]; exact hz
  · rw [hu]; exact hzε
  · let : Fact (1 < N) := ⟨hN⟩
    apply hu1
    intro heq
    have hh := congrFun heq μ
    rw [Pi.single_eq_same, Pi.zero_apply] at hh
    exact one_ne_zero hh

/-- info:
'LatticeGauge.existsUnique_normalisedLandauStep_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.existsUnique_normalisedLandauStep_witness

end LatticeGauge
