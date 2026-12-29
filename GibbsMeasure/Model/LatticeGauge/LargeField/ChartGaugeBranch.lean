/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ConeAnalytic
public import GibbsMeasure.Model.LatticeGauge.MultiscaleConeSpacing
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAverageRegion
public import GibbsMeasure.Model.LatticeGauge.LargeField.NormalizerReturnClass
public import GibbsMeasure.Model.LatticeGauge.TowerFaceInverse
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ArgAnalytic

/-!
# Analyticity of the normaliser at a displaced field

Use the ordinary tower on the cone of a retained site. At each level its gauge
transform by the finer normaliser supplies the relative path logarithms.
The resulting neighbourhood in the weighted link norm precedes the tower.
-/

@[expose] public section

open Finset Complex NormedSpace

namespace LatticeGauge

open Multiscale

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- Analytic dependence on a family of incoming fields, assuming only the
ordinary loops and relative contours read by this normaliser are on branch. -/
theorem analyticAt_coe_towerNewNormalizer_of_cone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {V : E → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {x : E}
    (hV : ∀ l, AnalyticAt ℝ (fun t ↦ (V t l : A)) x)
    {r ρ : ℝ} (harg : ∀ {f : E → unitary A} {p : E}, AnalyticAt ℝ (fun t ↦ (f t : A)) p →
      ‖(f p : A) - 1‖ < r → AnalyticAt ℝ (fun t ↦ (Unitary.argSelfAdjoint (f t) : A)) p)
    (hlog : AnalyticOnNhd ℂ (localLog ℂ A) (Metric.ball 1 ρ))
    {i : ℕ} (hi : i ≤ K) (z : ι → ZMod (towerSize L N i))
    (hloop : ∀ j, i < j → j < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      towerIndex L N j i c.site = z →
      towerIndex L N j i (c.target (Pi.single · 1)) = z → ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K (V x) (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r)
    (hrel : ∀ j, i ≤ j → j < K → ∀ y, towerIndex L N j i y = z →
      ∀ q ∈ blockOffsets L, ∀ γ ∈ F q,
      ‖((pathHolonomy (Pi.single · 1) (towerNewAverage F U (V x) (j + 1))
          (torusBlockCenter L (towerSize L N j) y) γ *
        (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (j + 1))
          (torusBlockCenter L (towerSize L N j) y) γ)⁻¹ : unitary A) : A) - 1‖ < ρ) :
    AnalyticAt ℝ (fun t ↦ (towerNewNormalizer F U (V t) i z : A)) x := by
  let S := fun j ↦ {c : LatticeLink (ι → ZMod (towerSize L N j)) ι |
    i < j ∧ towerIndex L N j i c.site = z ∧ towerIndex L N j i (c.target (Pi.single · 1)) = z}
  have hs : ∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c,
      l ∈ S (j + 1) := by
    rintro j _ c ⟨hj, h₁, h₂⟩ l hl
    exact ⟨by omega, towerIndex_mem_set_of_mem_blockAverageReadLinks
      (S := {z}) hj.le h₁ h₂ hl⟩
  have key : ∀ j, i ≤ j → j ≤ K → ∀ y, towerIndex L N j i y = z →
      AnalyticAt ℝ (fun t ↦ (towerNewNormalizer F U (V t) j y : A)) x := by
    intro j hij hj
    revert hij
    induction hj using Nat.decreasingInduction with
    | self =>
      intro _ y _
      simp only [towerNewNormalizer_of_le F U _ le_rfl, Pi.one_apply, OneMemClass.coe_one]
      exact analyticAt_const
    | of_succ j hj ih =>
      intro hij y hy
      let c := torusBlockCenter L (towerSize L N j) y
      let W := fun t ↦ towerNewAverage F U (V t) (j + 1)
      let B := levelFieldN A L N K U (j + 1)
      have hd (v : ι → ZMod (towerSize L N (j + 1)))
          (hv : torusBlockIndex L (towerSize L N j) v = y) :
          towerIndex L N (j + 1) i v = z := by
        rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hij, hv, hy]
      have hW (l) (hl : l ∈ S (j + 1)) : AnalyticAt ℝ (fun t ↦ (W t l : A)) x := by
        have ha := analyticAt_coe_levelFieldN_apply_of_cone harg hV hs
          (fun k hk d h ↦ hloop k h.1 hk d h.2.1 h.2.2) hj l hl
        simp only [W, towerNewAverage_eq_gaugeTransform, gaugeTransform_apply, Pi.inv_apply,
          star_star, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
        exact ((((starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt _).comp
          (ih (by omega) _ hl.2.1)).mul ha).mul (ih (by omega) _ hl.2.2)
      have ha : AnalyticAt ℝ (fun t ↦ relativeLogAverage F L (Pi.single · 1) B (W t) c) x := by
        simp only [relativeLogAverage, contourAverage]
        refine Finset.analyticAt_fun_sum _ fun q hq ↦ AnalyticAt.fun_const_smul
          (Finset.analyticAt_fun_sum _ fun γ hγ ↦ AnalyticAt.fun_const_smul ?_)
        have hb := hrel j hij hj y hy q hq γ hγ
        rw [← dist_eq_norm, ← Metric.mem_ball] at hb
        refine (hlog _ hb).restrictScalars.comp_of_eq ?_ rfl
        simp only [Submonoid.coe_mul]
        refine (analyticAt_coe_pathHolonomy_of_mem_pathLinks _ c γ (F := W)
          (p₀ := x) ?_).mul analyticAt_const
        intro l hl
        obtain ⟨o, ho, _, rfl⟩ := mem_contourFamily.1 ((hF q).2 hγ)
        have h := torusBlockIndex_of_mem_pathLinks_axialWord ho y (mem_blockOffsets.1 hq) hl
        exact hW l ⟨by omega, hd _ h.1, hd _ h.2⟩
      have hθ : AnalyticAt ℝ (fun t ↦
          (stepNewGauge F L (towerSize L N j) B (W t) y : A)) x :=
        (((selfAdjoint.submodule ℝ A).subtypeL.comp (selfAdjointPartL ℝ A)).analyticAt _).comp
          (ha.const_smul (c := I)).neg
      simp only [towerNewNormalizer_of_lt F U _ hj, Submonoid.coe_mul, selfAdjoint.expUnitary_coe]
      exact (ih (by omega) c (hd _ (torusBlockIndex_torusBlockCenter y))).mul
        ((exp_analytic (𝕂 := ℝ) _).comp (hθ.const_smul (c := I)))
  exact key i le_rfl hi z (towerIndex_self z)

/-- Uniform weighted neighbourhood for the normaliser at every retained site.
No bound on the derivative of the incoming field is used. -/
theorem exists_analyticAt_coe_towerNewNormalizer_of_regular (A : Type*) [CStarAlgebra A]
    [FiniteDimensional ℂ A] [Nontrivial A] (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ τ > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (U : LatticeLink X ι → unitary A)
      {D : (LatticeLink X ι → unitary A) → LatticeLink X ι → A} {α : ℝ} {e : ℕ → ℝ},
    0 ≤ α → α ≤ ε → U ∈ domainRegularSet (Pi.single · 1) D L (fun _ ↦ α) e Ω K Set.univ →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {V : E → LatticeLink X ι → unitary A} {x : E},
    (∀ l, AnalyticAt ℝ (fun t ↦ (V t l : A)) x) → ∀ Y : FineField ι A L N K,
    V x = twistField U Y → (∀ l, layerScale L K Ω l.site * ‖(Y l : A)‖ ≤ τ) →
    ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      AnalyticAt ℝ (fun t ↦ (towerNewNormalizer contourFamily U (V t) i z : A)) x := by
  obtain ⟨ν, a, ha, b, hb, C, hC, near⟩ :=
    exists_norm_coe_towerNewAverage_twistField_sub_le_of_mem_domainRegularSet (ι := ι) A hL
  obtain ⟨r, hr, harg⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  obtain ⟨ρ, hρ, hlog, _⟩ := exists_ball_localLog_unitary A
  let d := (Fintype.card ι : ℝ)
  let c := 432 * (Real.pi * (d + 1) * (2 * d + 3)) ^ 2
  let c' := 8 * (d + 1) ^ 2
  let R := 2 * ((d + 1) * (3 * (d + 1) + 5 * L + 2)) * L
  let R' := 2 * (d + 1) * L
  let m := min ((1 / 3) / c) ((r / 2) / c')
  let u := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)
  let v := ((Fintype.card ι * L : ℕ) : ℝ)
  let s := min b (min ((r / 2) / (u * C + 1)) (ρ / (v * C + 1)))
  have hs : 0 < s := by unfold s u v; positivity
  have hc : 0 < c := by unfold c d; positivity
  have hc' : 0 < c' := by unfold c' d; positivity
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have h1 : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr (NeZero.pos L)
  refine ⟨max ν (2 * ((2 * Fintype.card ι + 3) * L + 1)), max R R',
    min a (m / (L : ℝ) ^ 2), by unfold m; positivity, s / L, by positivity, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hΩ X U D α e hα hsmall hreg E _ _ V x hV Y he hY i hi z hz
  have hm : (L : ℝ) ^ 2 * α ≤ m := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (le_of_le_min_right hsmall)
  have hc₀ : c * ((L : ℝ) ^ 2 * α) ≤ 1 / 3 := by
    rw [mul_comm]
    exact (le_div_iff₀ hc).mp (le_of_le_min_left hm)
  have hc₁ : c' * ((L : ℝ) ^ 2 * α) ≤ r / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hc').mp (le_of_le_min_right hm)
  have hu : u * (C * s) < r / 2 := by
    have := (le_div_iff₀ (by unfold u; positivity : 0 < u * C + 1)).mp
      (show s ≤ _ from (min_le_right _ _).trans (min_le_left _ _))
    linarith only [this, hs]
  have hv : v * (C * s) < ρ := by
    have := (le_div_iff₀ (by unfold v; positivity : 0 < v * C + 1)).mp
      (show s ≤ _ from (min_le_right _ _).trans (min_le_right _ _))
    linarith only [this, hs]
  have hcorner : layer K Ω (towerCorner L N K i z) = K - i :=
    ((mem_levelSites_towerIndex_iff hg hi _).mp (by
      rw [towerIndex_towerCorner hi]
      exact hz)).2
  have hidx : K - layer K Ω (towerCorner L N K i z) ≤ i := by rw [hcorner]; omega
  have hCs : 0 ≤ C * s := by positivity
  have close (j) (hj : i ≤ j) (hK : j ≤ K)
      (l : LatticeLink (ι → ZMod (towerSize L N j)) ι)
      (h₁ : towerIndex L N j i l.site = z)
      (h₂ : towerIndex L N j i (l.site + Pi.single l.dir 1) = z) :
      ‖((towerNewAverage contourFamily U (V x) j l : unitary A) : A) -
        levelFieldN A L N K U j l‖ ≤ C * s := by
    rw [he]
    let q : LatticeLink (ι → ZMod (towerSize L N i)) ι := ⟨z, l.dir⟩
    refine (near N K (le_of_max_le_left hN) hg hΩ (le_of_max_le_left hϱ) hα
      (le_of_le_min_left hsmall) (Set.subset_univ _) hreg i q hidx s hs.le (min_le_left _ _) Y
      ?_ j hj hK l ⟨Or.inl h₁, Or.inl h₂⟩).trans
        (mul_le_of_le_one_right hCs (inv_le_one_of_one_le₀ (one_le_pow₀ h1)))
    intro l' h _
    have hh := layer_towerCorner_sub_one_le_layer_of_towerIndex_mem hg
      (le_of_max_le_right hϱ) hi q hidx h
    change layer K Ω (towerCorner L N K i z) - 1 ≤ layer K Ω l'.site at hh
    rw [hcorner] at hh
    have hpow : (L : ℝ) ^ (K - i) ≤ L * layerScale L K Ω l'.site :=
      (pow_le_mul_pow_sub_one h1 _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hh) hl.le)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    refine (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans ?_
    rw [mul_assoc, mul_comm]
    exact (le_div_iff₀ hl).mp (hY l')
  have desc (j) (hj : i ≤ j) (y) (hy : towerIndex L N j i y = z)
      (w : ι → ZMod (towerSize L N (j + 1)))
      (hw : torusBlockIndex L (towerSize L N j) w = y) : towerIndex L N (j + 1) i w = z := by
    rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hj, hw, hy]
  refine analyticAt_coe_towerNewNormalizer_of_cone isContourChoice_contourFamily U hV
    (fun hf hr' ↦ harg hf hr') hlog hi z ?_ ?_
  · intro j hij hj l h₁ h₂ t ht
    refine (norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le contourFamily U (V x)
      l ht hCs ?_).trans_lt ?_
    · intro l' hl'
      have h := LargeField.mem_doubleBlockLinks.mp hl'
      exact close (j + 1) (by omega) hj l'
        (h.1.elim (desc j hij.le _ h₁ _) (desc j hij.le _ h₂ _))
        (h.2.elim (desc j hij.le _ h₁ _) (desc j hij.le _ h₂ _))
    · have hN' := (le_of_max_le_right hN).trans (Nat.le_mul_of_pos_left N (NeZero.pos L))
      have hh := norm_pathHolonomy_blockLoopWord_sub_one_le_of_mem_domainRegularSet hL
        hN' hg hΩ (le_of_max_le_left hϱ) hα hc₀ (Set.subset_univ _) hreg
        ⟨z, l.dir⟩ hidx hij.le hj l ⟨Or.inl h₁, Or.inl h₂⟩ ht
      exact (add_lt_add_of_le_of_lt (hh.trans hc₁) hu).trans_eq (add_halves r)
  · intro j hij hj y hy q hq γ hγ
    exact (norm_pathHolonomy_towerNewAverage_mul_inv_sub_one_le isContourChoice_contourFamily
      U (V x) y hCs (fun l h₁ h₂ ↦ close _ (by omega) hj l (desc _ hij _ hy _ h₁)
        (desc _ hij _ hy _ h₂)) hq hγ).trans_lt hv

end LatticeGauge
