/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NormalizerReturnLiftClass
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeLipschitz
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerLiftGradient
public import GibbsMeasure.Model.LatticeGauge.TowerGaugeFixing
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryLog

/-!
# Special unitarity on the normaliser branch

Apply the return theorem twice, to the incoming field and its gauge transform.
The two normalisers and the retained target then lie in the same subgroup.
The logarithms are traceless on a common ball about the identity. Even on
arbitrarily small balls, their differences span the whole traceless space.
-/

@[expose] public section

open Finset Matrix Complex NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Matrix

open Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "A" => Matrix n n ℂ

/-- A real subspace contains all small special unitary logarithm differences
exactly when it contains every traceless self-adjoint matrix. -/
theorem tracelessSelfAdjoint_le_iff_localLog (𝔤 : Submodule ℝ A) :
    tracelessSelfAdjoint n ≤ 𝔤 ↔
      ∃ δ > 0, ∀ U V : A, U ∈ specialUnitaryGroup n ℂ → V ∈ specialUnitaryGroup n ℂ →
        ‖U - 1‖ < δ → ‖V - 1‖ < δ → I • localLog ℂ A U - I • localLog ℂ A V ∈ 𝔤 := by
  constructor
  · intro h
    obtain ⟨δ, hδ, hlog⟩ := exists_localLog_star_eq_neg_of_mem_specialUnitaryGroup (n := n)
    have mem (U : A) (hU : U ∈ specialUnitaryGroup n ℂ) (hu : ‖U - 1‖ < δ) :
        I • localLog ℂ A U ∈ 𝔤 := by
      obtain ⟨hstar, htrace, _⟩ := hlog U hU hu
      apply h
      constructor
      · change star (I • localLog ℂ A U) = I • localLog ℂ A U
        rw [star_smul, hstar, Complex.star_def, conj_I, neg_smul, smul_neg, neg_neg]
      · rw [trace_smul, htrace, smul_zero]
    exact ⟨δ, hδ, fun U V hU hV hu hv ↦ 𝔤.sub_mem (mem U hU hu) (mem V hV hv)⟩
  · rintro ⟨δ, hδ, h⟩ X hX
    let f := fun t : ℝ ↦ I • (t • X)
    have hf : Tendsto f (𝓝 0) (𝓝 0) := by
      simpa [f] using (show Continuous f by unfold f; fun_prop).tendsto 0
    have he := (exp_analytic (𝕂 := ℂ) (0 : A)).continuousAt.tendsto.comp hf
    rw [NormedSpace.exp_zero] at he
    have hs := (he.eventually (Metric.ball_mem_nhds _ hδ)).and
      (hf.eventually (localLog_spec ℂ A).2.2.2.1)
    obtain ⟨t, ht, hu, hl⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and
      (hs.filter_mono nhdsWithin_le_nhds)).exists
    have ht' : 0 < t := ht
    have hm := (tracelessSelfAdjoint n).smul_mem t hX
    have h' := h (NormedSpace.exp (f t)) 1 (exp_I_smul_mem_specialUnitaryGroup hm.1 hm.2)
      (one_mem _) (by simpa only [Metric.mem_ball, dist_eq_norm, Function.comp_apply] using hu)
      (by simpa using hδ)
    rw [hl, (localLog_spec ℂ A).2.1, smul_zero, sub_zero] at h'
    unfold f at h'
    rw [smul_smul, I_mul_I, neg_one_smul, 𝔤.neg_mem_iff, 𝔤.smul_mem_iff ht'.ne'] at h'
    exact h'

end Matrix

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L : ℕ} [NeZero L]

local notation "A" => Matrix n n ℂ
local notation "SU" => Matrix.specialUnitaryGroup n ℂ

/-- At retained sites the quotient and the displaced target are special unitary
for every small traceless gauge. The input field is specified by the gauge
equation, so there is no separate trace assumption on its link logarithm. -/
theorem exists_towerNormalizerQuotient_mem_range_toUnitary (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ a > 0, ∃ δ > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (H : (LatticeLink X ι → unitary A) → LatticeLink X ι → A)
      (α : ℝ) (U V : LevelField ι n L N K) (W : LatticeLink X ι → unitary A)
      (Y : FineField ι A L N K) (v : X → SU) (s : X → selfAdjoint A),
    0 ≤ α → α ≤ ε → toUnitaryLevelField U = W →
    W ∈ domainRegularSet (Pi.single · 1) H L (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    toUnitaryLevelField V = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Matrix.specialUnitaryGroup.toUnitary ∘ v) (twistField W Y) →
    (∀ l, layerScale L K Ω l.site * ‖(Y l : A)‖ ≤ a) →
    (∀ x, (s x : A) ∈ tracelessSelfAdjoint n) → (∀ x, ‖(s x : A)‖ ≤ a) →
    (∀ l, layerScale L K Ω l.site * ‖(gaugeDirection (Pi.single · 1) W s l : A)‖ ≤ a) →
    let T := towerNormalizerQuotient contourFamily W (fun x ↦ selfAdjoint.expUnitary (-s x))
      (twistField W Y)
    let R := fun i z ↦ Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
      towerNewNormalizer contourFamily W (twistField W Y) i z
    let logU := fun z : unitary A ↦ I • localLog ℂ A (z : A)
    ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      T i z ∈ (Matrix.specialUnitaryGroup.toUnitary (n := n)).range ∧
      R i z ∈ (Matrix.specialUnitaryGroup.toUnitary (n := n)).range ∧
      ∀ Z ∈ (Matrix.specialUnitaryGroup.toUnitary (n := n)).range,
        ‖(T i z : A) - 1‖ < δ → ‖(Z : A) - 1‖ < δ →
        logU (T i z) - logU Z ∈ tracelessSelfAdjoint n := by
  obtain ⟨ν, ε, hε, θ, hθ, ret⟩ :=
    exists_specialUnitary_normalizerReturnGauge_of_mem_domainRegularSet (ι := ι) (n := n) hL
  obtain ⟨ρ, hρ, twist⟩ := exists_twistField_eq_gaugeTransform_and_norm_le A
  obtain ⟨δ, hδ, hlog⟩ :=
    (Matrix.tracelessSelfAdjoint_le_iff_localLog (tracelessSelfAdjoint n)).mp le_rfl
  have hl : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  let a := min ρ (θ / (4 * L))
  have ha : 0 < a := by unfold a; positivity
  have haρ : a ≤ ρ := min_le_left _ _
  have hat : a * (4 * L) ≤ θ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let d := (Fintype.card ι : ℝ)
  refine ⟨ν, max 1 (2 * ((d + 1) * (3 * (d + 1) + 5 * L + 2)) * L),
    ε, hε, a, ha, δ, hδ, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hroot X H α U V W Y v s hα hαε hU hW hV hY htr hs hd T R logU
  let S := (Matrix.specialUnitaryGroup.toUnitary (n := n)).range
  let u := fun x ↦ selfAdjoint.expUnitary (-s x)
  have hu (x) : u x ∈ Set.range (Matrix.specialUnitaryGroup.toUnitary (n := n)) :=
    Matrix.specialUnitaryGroup.expUnitary_mem_range_toUnitary
      (-(⟨s x, htr x⟩ : tracelessSelfAdjoint n))
  choose u' hu' using hu
  let V₁ := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v⁻¹ V
  have he : toUnitaryLevelField V₁ = twistField W Y := by
    unfold V₁
    rw [toUnitaryLevelField_gaugeTransform, hV,
      show Matrix.specialUnitaryGroup.toUnitary ∘ v⁻¹ =
        (Matrix.specialUnitaryGroup.toUnitary ∘ v)⁻¹ from
          funext fun x ↦ map_inv Matrix.specialUnitaryGroup.toUnitary (v x),
      gaugeTransform_inv_gaugeTransform]
  have hw (x : X) : 1 ≤ layerScale L K Ω x :=
    one_le_pow₀ (Nat.one_le_cast.mpr (NeZero.pos L))
  obtain ⟨Z, hZ, hn⟩ := twist (Pi.single · 1) W Y s (fun x ↦ (hs x).trans haρ)
    (fun l ↦ (le_mul_of_one_le_left (norm_nonneg _) (hw l.site)).trans ((hY l).trans haρ))
  have he' : toUnitaryLevelField (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) u' V₁) = twistField W Z := by
    rw [toUnitaryLevelField_gaugeTransform, he, hZ, show
      Matrix.specialUnitaryGroup.toUnitary ∘ u' = u from funext hu']
  intro i hi z hz
  have normSU (V' : LevelField ι n L N K) (B : FineField ι A L N K)
      (heq : toUnitaryLevelField V' = twistField W B)
      (hB : ∀ l, layerScale L K Ω l.site * ‖(B l : A)‖ ≤ 4 * a) :
      towerNewNormalizer contourFamily W (twistField W B) i z ∈ S := by
    have hbound (l) : ‖(B l : A)‖ ≤ θ * levelSpacing L (linkLayer (Pi.single · 1) K Ω l) := by
      rw [levelSpacing, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      refine (mul_le_mul_of_nonneg_right (pow_linkLayer_le_mul_layerScale
        hg.isMultiscaleGeometry hg.separated_of_one_le ((le_max_left _ _).trans hϱ) l)
        (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hB l) hl.le).trans (by linarith)
    obtain ⟨v', _, hv', _⟩ := ret N K hN hg hroot ((le_max_right _ _).trans hϱ)
      hα hαε (Set.subset_univ _) U V' hU heq hW θ hθ.le le_rfl B rfl hbound
    have hh := hv' i hi z hz
    rw [levelGaugeN_eq _ hi] at hh
    rw [show towerNewNormalizer contourFamily W (twistField W B) i z = _ from
      eq_inv_of_mul_eq_one_right hh]
    exact S.inv_mem (MonoidHom.mem_range.mpr ⟨_, rfl⟩)
  have h₁ := normSU V₁ Y he fun l ↦ (hY l).trans (by linarith)
  have h₂ := normSU _ Z he' fun l ↦ by
    refine (mul_le_mul_of_nonneg_left (hn l) (zero_le_one.trans (hw l.site))).trans ?_
    rw [mul_left_comm, mul_add]
    linarith [hY l, hd l]
  have ht : T i z ∈ S := by
    unfold T towerNormalizerQuotient
    rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, levelGaugeN_eq _ hi, ← hZ]
    exact S.mul_mem (S.mul_mem (S.inv_mem h₂)
      (MonoidHom.mem_range.mpr ⟨_, hu' _⟩)) h₁
  have hr : R i z ∈ S := S.mul_mem (MonoidHom.mem_range.mpr ⟨_, rfl⟩) h₁
  refine ⟨ht, hr, ?_⟩
  intro Z₀ hZ₀ h₃ h₄
  obtain ⟨t, ht'⟩ := MonoidHom.mem_range.mp ht
  obtain ⟨v', hv'⟩ := MonoidHom.mem_range.mp hZ₀
  rw [← ht'] at h₃ ⊢
  rw [← hv'] at h₄ ⊢
  exact hlog _ _ t.2 v'.2 h₃ h₄

end LatticeGauge.LargeField
