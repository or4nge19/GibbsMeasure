/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeContour
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthRetraction

/-!
# The relative Landau step on a fibre of the new averages

The normaliser target is the identity. The principal logarithm gives a
canonical transformed field on the entire parameter ball. Uniqueness on
that ball follows by spending the unused part of the smallness bound on
the input field. Returning to the original bound recovers the sharper
estimate and the fixed point on the slice.
-/

@[expose] public section

open Finset Matrix Metric Complex NormedSpace ScaledSup

namespace LatticeGauge.LargeField

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [CStarAlgebra A] [Fintype κ] [DecidableEq κ] {𝔤 : Submodule ℝ A} {L : ℕ} [NeZero L]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- The real relative step preserves the retained coordinates and every trace
plaquette action. Uniqueness only requires the relative normaliser condition
and the projected equation for a real parameter in the prescribed ball. -/
theorem existsUnique_relativeLandauStep (b : Module.Basis κ ℝ 𝔤)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ i y, p i (star y) = star (p i y))
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (𝔼 →L[ℂ] 𝔼)) {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cσ * ‖(u : A) - 1‖)
    (hreal : ∀ u i j, starRingEnd ℂ ((σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i) =
      (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i)
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ η > 0, ∃ δ > 0, ∃ ε > 0, ∃ α₀ > 0, ∃ ϱ₀ : ℝ, ∃ ν : ℕ,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) (W : LatticeLink X ι → unitary A),
    IsContourChoice F →
    (∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l))) →
    (∀ l i j, (σ (W l) : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj (W l) (b j : A))) →
    let w := layerScale L K Ω
    (∀ pl : LatticePlaquette X ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤ ε / w pl.site ^ 2) →
    let U := fun l ↦ σ (W l)
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z σ)
    let J := {x : X × κ // x.1 ∈ (univ : Finset X)}
    let R := multiscaleLandauProjection univ L K Ω U Q a
    let D := (torusDiffMatrix U).submatrix id (Subtype.val : J → X × κ)
    let Q' := averageOn univ L K Ω Q
    let hw := fun x ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
    let E := ScaledSupData.ofScale (fun q : J ↦ w q.1.1) (fun _ ↦ hw _) 0
      (fun j ↦ w j.1.1) (fun _ ↦ (hw _).le) 1 D.mulVecLin
    let Y : ScaledSupData ℂ J Empty ℂ := ScaledSupData.ofScale
      (fun q ↦ w q.1.1) (fun _ ↦ hw _) 2 0 (fun _ ↦ le_rfl) 0 0
    let Z : ScaledSupData ℂ (CornerIndex L K Ω univ κ) Empty ℂ := ScaledSupData.ofScale
      (fun q ↦ (w q.1.1)⁻¹) (fun _ ↦ inv_pos.mpr (hw _)) (Fintype.card ι)
      0 (fun _ ↦ le_rfl) 0 0
    ∀ (A₁ : FineField ι A L N K) (f : ScaledSup Y) (α x₁ : ℝ),
    let B := ∑ i, ‖(b i : A)‖
    let s := fun (l : ScaledSup E) (x : X) ↦
      let y := b.equivFun.symm (fun i ↦ (toFun l ⟨(x, i), mem_univ x⟩).re)
      (⟨y, h𝔤 y.2⟩ : selfAdjoint A)
    let u := fun l x ↦ selfAdjoint.expUnitary (-s l x)
    let V₁ := twistField W A₁
    let TN := fun l ↦ towerNormalizerQuotient F W (u l) V₁
    let r := fun v : unitary A ↦ I • localLog ℂ A (v : A)
    let re := fun (l : ScaledSup E) (q : J) ↦ ((toFun l q).re : ℂ)
    let 𝒞 := fun l ↦ ofFun Z fun q ↦
      let i := K - layer K Ω q.1.1
      (Z.weight q)⁻¹ • p q.1.2 (r (TN l i (towerIndex L N K i q.1.1))) -
        (Q' *ᵥ re l) q
    let ball := closedBall (0 : ScaledSup E) α
    0 ≤ α → α ≤ α₀ → 0 ≤ x₁ → x₁ + ‖f‖ ≤ η * α →
    (∀ l : LatticeLink X ι, w l.site * ‖(A₁ l : A)‖ ≤ x₁) →
    (∀ x, w x ^ 2 * ‖backgroundDivergence (Pi.single · 1) W A₁ x‖ ≤ x₁) →
    R *ᵥ toFun f = toFun f → star (toFun f) = toFun f →
    (∀ l ∈ ball, ∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i,
      ‖(TN l i y : A) - 1‖ < δ ∧ r (TN l i y) ∈ 𝔤) →
    (∀ l ∈ ball, ∀ m ∈ ball, ‖𝒞 l - 𝒞 m‖ ≤ η * ‖l - m‖) →
    let V := fun l ↦ gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (u l) V₁
    let Y' := fun l j ↦ Unitary.argSelfAdjoint (V l j * (W j)⁻¹)
    let div := fun Z ↦ R *ᵥ (fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W Z q.1.1))
    let sol := fun l ↦ l ∈ ball ∧ star (toFun l) = toFun l ∧
      (∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i, TN l i y = 1) ∧ div (Y' l) = toFun f
    ∃ l, sol l ∧ (∀ m, sol m → m = l) ∧ ‖l‖ ≤ (x₁ + ‖f‖) / η ∧
      twistField W (Y' l) = V l ∧
      (∀ j, w j.site * ‖(Y' l j : A)‖ ≤ 2 * (x₁ + B * ‖l‖)) ∧
      (div A₁ = toFun f → l = 0 ∧ Y' l = A₁) ∧
      (∀ (i : Fin (K + 1)) (c : ↥(retainedBonds L N K Ω i)),
        towerNewCoord F W i (Y' l) c.1 = towerNewCoord F W i A₁ c.1) ∧
      ∀ (τ : A →L[ℝ] ℝ), (∀ a b, τ (a * b) = τ (b * a)) →
      ∀ P, plaquetteAction (Pi.single · 1) τ P (twistField W (Y' l)) =
        plaquetteAction (Pi.single · 1) τ P V₁ := by
  obtain ⟨η, hη, δ, hδ, ε, hε, ϱ₀, ν, step⟩ :=
    existsUnique_normalisedLandauStep (ι := ι) b h𝔤 p hp hpb σ hCσ hσ hreal hL ha
  obtain ⟨ρ, hρ, twist⟩ := exists_twistField_eq_gaugeTransform_and_norm_le A
  let B₀ := ∑ i, ‖(b i : A)‖
  have hB : 0 ≤ B₀ := by unfold B₀; positivity
  refine ⟨η, hη, δ, hδ, ε, hε, min η (min ρ 1 / (η + B₀)), by positivity,
    max ϱ₀ (2 * Fintype.card ι * L), ν, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hΩ X F W hF hW hσW w hpl U Q J R D Q' hw E Y Z
    A₁ f α x₁ B s u V₁ TN r re 𝒞 ball hα hα₀ hx ht hA hdA hf hfr hbr h𝒞 V Y' div sol
  have hbudget : x₁ + B * α ≤ min ρ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < η + B₀)).mp (le_of_le_min_right hα₀)
    change x₁ + B₀ * α ≤ _
    linarith only [hh, ht, norm_nonneg f]
  have hw₁ (x : X) : 1 ≤ w x := one_le_pow₀ (Nat.one_le_cast.mpr (NeZero.pos L))
  have hsize (j) : ‖(A₁ j : A)‖ ≤ x₁ :=
    (le_mul_of_one_le_left (norm_nonneg _) (hw₁ j.site)).trans (hA j)
  have hsmall : x₁ ≤ min ρ 1 := (le_add_of_nonneg_right (mul_nonneg hB hα)).trans hbudget
  have hπ : (2 : ℝ) < Real.pi := by linarith only [Real.pi_gt_three]
  have hU (l) := sum_smul_unitaryConj_of_apply_single b (W l) (hW l) p hpb _ (hσW l)
  obtain ⟨s', hdef, hs₀, -, hs, hd, -⟩ := exists_scaledSup_gaugeDirection_synthesis
    b h𝔤 W U hU (map_starRingEnd_torusDiffMatrix (fun l ↦ hreal (W l))) E w
    (fun x ↦ (hw x).le) (fun _ ↦ pow_zero _) (fun _ ↦ pow_one _) (fun _ ↦ rfl)
  have es : s' = s := funext fun l ↦ funext fun x ↦ Subtype.ext (hdef l x)
  subst s'
  have harg (l) (Z' : FineField ι A L N K) (he : twistField W Z' = V l)
      (hz : ∀ j, ‖(Z' j : A)‖ < Real.pi) : Y' l = Z' := by
    funext j
    unfold Y'
    rw [← he, twistField, mul_inv_cancel_right]
    exact argSelfAdjoint_expUnitary (x := Z' j) (hz j)
  have hfield (l) (hl : l ∈ ball) : twistField W (Y' l) = V l ∧
      ∀ j, w j.site * ‖(Y' l j : A)‖ ≤ 2 * (x₁ + B * ‖l‖) := by
    have hb := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hl) hB
    have hlim := (add_le_add (le_refl x₁) hb).trans hbudget
    obtain ⟨Z', he, hz⟩ := twist (Pi.single · 1) W A₁ (s l) (fun x ↦ by
      have hh : ‖(s l x : A)‖ ≤ B * ‖l‖ := by simpa [hs₀] using hs l 0 x
      exact hh.trans ((le_add_of_nonneg_left hx).trans (le_of_le_min_left hlim)))
      (fun j ↦ (hsize j).trans (le_of_le_min_left hsmall))
    have hn (j) : w j.site * ‖(Z' j : A)‖ ≤ 2 * (x₁ + B * ‖l‖) := by
      refine (mul_le_mul_of_nonneg_left (hz j) (hw _).le).trans ?_
      rw [mul_left_comm, mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add (hA j) (by simpa [hs₀] using hd l 0 j))
        zero_le_two
    rw [harg l Z' he (fun j ↦ (le_mul_of_one_le_left (norm_nonneg _) (hw₁ j.site)).trans_lt
      ((hn j).trans_lt ((mul_le_mul_of_nonneg_left (le_of_le_min_right hlim)
        zero_le_two).trans_lt (by rwa [mul_one]))))]
    exact ⟨he, hn⟩
  have run (t : ℝ) (hxt : x₁ ≤ t) (htα : t + ‖f‖ ≤ η * α) :
      ∃! l, l ∈ ball ∧ star (toFun l) = toFun l ∧ ‖l‖ ≤ (t + ‖f‖) / η ∧
        (∀ i ≤ K, ∀ y ∈ levelSites L N K Ω i, TN l i y = 1) ∧
        ∃ Z' : FineField ι A L N K, twistField W Z' = V l ∧
          (∀ j, w j.site * ‖(Z' j : A)‖ ≤ 2 * (t + B * ‖l‖)) ∧ div Z' = toFun f := by
    have H := step N K hN Ω F W hg.isMultiscaleGeometry hΩ hF
      (fun i _ hi x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (le_of_max_le_left hϱ) (by positivity)) (hg.separated i hi x hx y hy))
      hW hσW hpl A₁ (fun _ _ ↦ 1) f α t 0 hα (le_of_le_min_left hα₀)
      (hx.trans hxt) le_rfl hδ (by simpa only [mul_zero, add_zero] using htα)
      (fun j ↦ (hA j).trans hxt) (fun x ↦ (hdA x).trans hxt) hf hfr
      (fun _ _ _ _ ↦ by simp) (fun l hl i hi y hy ↦ by
        simpa only [OneMemClass.coe_one, (localLog_spec ℂ A).2.1, smul_zero, sub_zero]
          using hbr l hl i hi y hy) (fun l hl m hm ↦ by
        simpa only [OneMemClass.coe_one, (localLog_spec ℂ A).2.1, smul_zero, sub_zero]
          using h𝒞 l hl m hm)
    simpa only [mul_zero, add_zero] using H
  obtain ⟨l, ⟨hl, hlr, hlη, hq, Z', he, hz, hdiv⟩, -⟩ := run x₁ le_rfl ht
  have he' : Y' l = Z' := harg l Z' he fun j ↦ by
    have hlim := (add_le_add (le_refl x₁)
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hl) hB)).trans hbudget
    refine (le_mul_of_one_le_left (norm_nonneg _) (hw₁ j.site)).trans_lt ((hz j).trans_lt ?_)
    exact (mul_le_mul_of_nonneg_left (le_of_le_min_right hlim) zero_le_two).trans_lt
      (by rwa [mul_one])
  have hl' : sol l := ⟨hl, hlr, hq, by rw [he']; exact hdiv⟩
  have hu (m) (hm : sol m) : m = l := by
    let t := η * α - ‖f‖
    have hxt : x₁ ≤ t := le_sub_iff_add_le.mpr ht
    have hte : t + ‖f‖ = η * α := sub_add_cancel _ _
    apply (run t hxt hte.le).unique
    · exact ⟨hm.1, hm.2.1, (le_div_iff₀ hη).mpr (by
        rw [hte, mul_comm η]
        exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hm.1) hη.le),
        hm.2.2.1, Y' m, (hfield m hm.1).1, fun j ↦ ((hfield m hm.1).2 j).trans
          (mul_le_mul_of_nonneg_left (add_le_add hxt le_rfl) zero_le_two), hm.2.2.2⟩
    · exact ⟨hl, hlr, hlη.trans (div_le_div_of_nonneg_right (add_le_add hxt le_rfl) hη.le),
        hq, Z', he, fun j ↦ (hz j).trans
          (mul_le_mul_of_nonneg_left (add_le_add hxt le_rfl) zero_le_two), hdiv⟩
  refine ⟨l, hl', hu, hlη, (hfield l hl).1, (hfield l hl).2, ?_, ?_, ?_⟩
  · intro h
    have hu₀ : u 0 = 1 := by funext x; simp [u, hs₀]
    have hv₀ : V 0 = V₁ := by
      unfold V
      rw [hu₀, gaugeTransform_one]
    have h₀ : Y' 0 = A₁ := harg 0 A₁ hv₀.symm fun j ↦
      ((hsize j).trans (le_of_le_min_right hsmall)).trans_lt (one_lt_two.trans hπ)
    have hq₀ (i : ℕ) (hi : i ≤ K) (y) : TN 0 i y = 1 := by
      unfold TN towerNormalizerQuotient
      rw [hu₀, gaugeTransform_one, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply,
        levelGaugeN_eq _ hi, Pi.one_apply, mul_one, inv_mul_cancel]
    have hzero := hu 0 ⟨mem_closedBall_self hα, by simp, fun i hi y _ ↦ hq₀ i hi y,
      by rw [h₀]; exact h⟩
    exact ⟨hzero.symm, hzero ▸ h₀⟩
  · intro i c
    have ha := towerNewAverage_gaugeTransform_eq_of_relative_normalizer F W hg
      (le_of_max_le_right hϱ) hF (u l) V₁ hq (fun j b z hz hj h ↦
        (h (mem_levelSites_of_mem_retainedBonds_last hg hΩ j b z hz hj)).elim) i c
    change towerNewAverage F W (V l) i c.1 = _ at ha
    rw [← (hfield l hl).1] at ha
    exact congrArg (fun v ↦ Unitary.argSelfAdjoint (v * (levelFieldN A L N K W i c.1)⁻¹)) ha
  · intro τ hτ P
    rw [(hfield l hl).1]
    exact plaquetteAction_gaugeTransform_of_trace (Pi.single · 1) τ hτ P (u l) V₁

end LatticeGauge.LargeField
