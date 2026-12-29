/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeMeasure
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeResidual
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementReal

/-!
# Normaliser estimates in the corner norm

The target drops out of every difference. The volume factor converts the
physical logarithm to the units of the matrix and cancels the corner weight.
-/

@[expose] public section

open Finset Matrix Metric Complex NormedSpace ScaledSup

namespace LatticeGauge

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [CStarAlgebra A] [FiniteDimensional ℂ A] [Nontrivial A]
  [Fintype κ] [DecidableEq κ] {𝔤 : Submodule ℝ A} {L : ℕ} [NeZero L]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- Uniform branch and Lipschitz bounds for the normaliser in the cell-sum convention.
No smallness or reality of the target is needed for either bound. -/
theorem exists_normalisedLandauStep_corner_bounds (b : Module.Basis κ ℝ 𝔤)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (p : κ → A →L[ℂ] ℂ)
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A → unitary (𝔼 →L[ℂ] 𝔼))
    (hσ : ∀ u (y : selfAdjoint A), WithLp.toLp 2 (fun i ↦ p i (unitaryConj u y)) =
      (σ u : 𝔼 →L[ℂ] 𝔼) (WithLp.toLp 2 fun i ↦ p i y))
    (hreal : ∀ u i j, starRingEnd ℂ ((σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i) =
      (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i)
    (hL : 2 ≤ L) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ τ > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (W : LatticeLink X ι → unitary A) (Y : FineField ι A L N K)
      (R₀ : (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary A) (α : ℝ),
    (∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l))) →
    let w := layerScale L K Ω
    (∀ pl : LatticePlaquette X ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤ ε / w pl.site ^ 2) →
    (∀ l, w l.site * ‖(Y l : A)‖ ≤ τ) → α ≤ τ →
    let J := {x : X × κ // x.1 ∈ (univ : Finset X)}
    let U := fun l ↦ σ (W l)
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z σ)
    let Q' := averageOn univ L K Ω Q
    let D := (torusDiffMatrix U).submatrix id (Subtype.val : J → X × κ)
    let hw := fun x ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
    let E := ScaledSupData.ofScale (fun q : J ↦ w q.1.1) (fun _ ↦ hw _) 0
      (fun j ↦ w j.1.1) (fun _ ↦ (hw _).le) 1 D.mulVecLin
    let Z : ScaledSupData ℂ (CornerIndex L K Ω univ κ) Empty ℂ := ScaledSupData.ofScale
      (fun q ↦ (w q.1.1)⁻¹) (fun _ ↦ inv_pos.mpr (hw _)) (Fintype.card ι)
      0 (fun _ ↦ le_rfl) 0 0
    let s := fun (l : ScaledSup E) (x : X) ↦
      let y := b.equivFun.symm (fun i ↦ (toFun l ⟨(x, i), mem_univ x⟩).re)
      (⟨y, h𝔤 y.2⟩ : selfAdjoint A)
    let TN := fun l ↦ towerNormalizerQuotient contourFamily W
      (fun x ↦ selfAdjoint.expUnitary (-s l x)) (twistField W Y)
    let r := fun v : unitary A ↦ I • localLog ℂ A (v : A)
    let err := fun l i y ↦ r (TN l i y) - r (R₀ i y)
    let re := fun (l : ScaledSup E) (q : J) ↦ ((toFun l q).re : ℂ)
    let 𝒞 := fun l ↦ ofFun Z fun q ↦
      let i := K - layer K Ω q.1.1
      (Z.weight q)⁻¹ • p q.1.2 (err l i (towerIndex L N K i q.1.1)) -
        (Q' *ᵥ re l) q
    let ball := closedBall (0 : ScaledSup E) α
    (∀ l ∈ ball, ∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i, ‖(TN l i y : A) - 1‖ < δ) ∧
    (∀ l ∈ ball, ∀ m ∈ ball, ‖𝒞 l - 𝒞 m‖ ≤ η * ‖l - m‖) ∧
    ∀ l ∈ ball, let t := (∑ i, ‖(b i : A)‖) * α
      (∀ x, ‖(s l x : A)‖ ≤ t) ∧ ∀ e : LatticeLink X ι,
        w e.site * ‖(gaugeDirection (Pi.single · 1) W (s l) e : A)‖ ≤ t := by
  let B := ∑ i, ‖(b i : A)‖
  let P := ∑ i, ‖p i‖
  have hB : 0 ≤ B := by unfold B; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hP' : 0 < P + 1 := by positivity
  obtain ⟨ν, ϱ₀, ε, hε, τ, hτ, H⟩ :=
    exists_norm_localLog_towerNormalizerQuotient_sub_le_of_levelSites (ι := ι)
      A hL hδ (div_pos hη hP') hB
  refine ⟨ν, ϱ₀, ε, hε, τ, hτ, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hΩ X W Y R₀ α hW w hpl hY hα J U Q Q' D hw E Z s TN r err re 𝒞 ball
  have hσW (l i j) : (U l : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj (W l) (b j : A)) := by
    have hh := hσ (W l) ⟨b j, h𝔤 (b j).2⟩
    have hb : (WithLp.toLp 2 fun a ↦ p a (b j : A) : 𝔼) = EuclideanSpace.single j 1 := by
      ext a
      simp [hpb, EuclideanSpace.single]
    rw [← hb]
    exact congrArg (fun z : 𝔼 ↦ z i) hh.symm
  have hu (l) := sum_smul_unitaryConj_of_apply_single b (W l) (hW l) p hpb _ (hσW l)
  have hr := map_starRingEnd_torusDiffMatrix (U := U) (fun l ↦ hreal (W l))
  obtain ⟨s', hdef, hs₀, _, hs, hd, _⟩ := exists_scaledSup_gaugeDirection_synthesis
    b h𝔤 W U hu hr E w (fun x ↦ (hw x).le) (fun _ ↦ pow_zero _) (fun _ ↦ pow_one _)
    (fun _ ↦ rfl)
  have es : s' = s := funext fun l ↦ funext fun x ↦ Subtype.ext (hdef l x)
  subst s'
  have phys := H hN hϱ hg W Y s hpl hY hs₀ hs hd
  have sub : ball ⊆ closedBall (0 : ScaledSup E) τ := closedBall_subset_closedBall hα
  refine ⟨fun l hl i hi y hy ↦ (phys l (sub hl) i hi y hy).1, ?_, ?_⟩
  case refine_2 =>
    intro l hl t
    have H₀ := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hl) hB
    constructor
    · intro x
      simpa [hs₀] using (hs l 0 x).trans (by rw [sub_zero]; exact H₀)
    · intro e
      simpa [hs₀] using (hd l 0 e).trans (by rw [sub_zero]; exact H₀)
  have mean (l) (q : CornerIndex L K Ω univ κ) :
      let i := K - layer K Ω q.1.1
      (Q' *ᵥ re l) q = (w q.1.1 ^ Fintype.card ι) •
        p q.1.2 (towerGaugeAverage contourFamily W i (s l) (towerIndex L N K i q.1.1)) := by
    have he (x : X) (i) : p i (s l x : A) = re l ⟨(x, i), mem_univ x⟩ := by
      have hsum : ∑ j, re l ⟨(x, j), mem_univ x⟩ • (b j : A) = (s l x : A) := by
        simp only [s, re, Module.Basis.equivFun_symm_apply, AddSubmonoidClass.coe_finsetSum,
          Submodule.coe_smul, Complex.coe_smul]
      rw [← hsum]
      simp [map_sum, map_smul, hpb]
    have eq : (fun x : J ↦ p x.1.2 (s l x.1.1)) = re l := funext fun x ↦ he _ _
    exact (congrArg (fun z ↦ (Q' *ᵥ z) q) eq.symm).trans
      (averageOn_mulVec_eq_smul_towerGaugeAverage p σ hσ isContourChoice_contourFamily
        hg.isMultiscaleGeometry le_rfl W (s l) q)
  intro l hl m hm
  have ht := (forall_levelSites_iff_forall_layerCorner hg.isMultiscaleGeometry hΩ
    (fun i y ↦ ‖r (TN l i y) - r (TN m i y) -
      (towerGaugeAverage contourFamily W i (s l - s m) y : A)‖ ≤ η / (P + 1) * ‖l - m‖)).mp
    (fun i hi y hy ↦ (phys m (sub hm) i hi y hy).2 l (sub hl))
  refine (ScaledSup.norm_le_iff (by positivity)).mpr ⟨fun q ↦ ?_, fun j ↦ isEmptyElim j⟩
  let i := K - layer K Ω q.1.1
  let y := towerIndex L N K i q.1.1
  let e := r (TN l i y) - r (TN m i y) - (towerGaugeAverage contourFamily W i (s l - s m) y : A)
  let v := w q.1.1 ^ Fintype.card ι
  have hv : 0 < v := pow_pos (hw _) _
  have hvol : (Z.weight q)⁻¹ = v := by rw [show Z.weight q = v⁻¹ from inv_pow _ _, inv_inv]
  have he : toFun (𝒞 l - 𝒞 m) q = v • p q.1.2 e := by
    simp only [𝒞, hvol, toFun_sub, Pi.sub_apply, toFun_ofFun, mean, e, err, map_sub,
      AddSubgroupClass.coe_sub, smul_sub, v, y, i]
    abel
  have hp : ‖p q.1.2‖ ≤ P := single_le_sum (f := fun i ↦ ‖p i‖)
    (fun _ _ ↦ norm_nonneg _) (mem_univ _)
  rw [he, show Z.weight q = v⁻¹ from inv_pow _ _, norm_smul, Real.norm_of_nonneg hv.le,
    inv_mul_cancel_left₀ hv.ne']
  refine ((p q.1.2).le_opNorm _).trans ?_
  exact (mul_le_mul (hp.trans (by linarith : P ≤ P + 1)) (ht _ q.2.1)
    (norm_nonneg _) hP'.le).trans_eq (by rw [← mul_assoc, mul_div_cancel₀ _ hP'.ne'])

end LatticeGauge
