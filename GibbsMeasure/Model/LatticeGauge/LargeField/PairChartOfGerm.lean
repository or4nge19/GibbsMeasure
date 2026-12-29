/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartNormaliser
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassNormalisedChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.NewAverageComplexPair

/-!
# The normalised chart of a germ at a complex background, on one torus

T. Bałaban, CMP 98 (1985) 17, (63), (89), (105), (121)–(125), on complexified configurations
`(e^{iY}, e^{iz} e^{iY})` near the flat pair. The average enters through a germ `g` at the flat
field with linear part `linearAverageC`, applied to the logarithm of the field cut to the double
block of one coarse link.

* `analyticAt_relativeLogAverageUnits_pair`: the relative contour average (105) is analytic in the
  background and the field;
* `exists_pairChart_of_germ`: the chart is analytic and bounded in `(Y, z)` near `0`, and its
  derivative in `z` at the flat background is the line sums (125).
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The relative contour average is analytic in the background and the field** (CMP 98 (105) on
complexified configurations), where `log` is analytic at the relative contour variables. -/
theorem analyticAt_relativeLogAverageUnits_pair {P X : Type*} [NormedAddCommGroup P]
    [NormedSpace ℂ P] [AddCommGroup X] (e : ι → X) (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (L : ℕ) {G₀ G : P → LatticeLink X ι → Aˣ} {p₀ : P}
    (hG₀ : ∀ l, AnalyticAt ℂ (fun p ↦ (G₀ p l : A)) p₀)
    (hG : ∀ l, AnalyticAt ℂ (fun p ↦ (G p l : A)) p₀) (y : X)
    (hrel : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n, AnalyticAt ℂ (localLog ℂ A)
      ((pathHolonomy e (G p₀) y Γ * (pathHolonomy e (G₀ p₀) y Γ)⁻¹ : Aˣ) : A)) :
    AnalyticAt ℂ (fun p ↦ relativeLogAverageUnits e F L (G₀ p) (G p) y) p₀ := by
  simp only [relativeLogAverageUnits, contourAverage]
  refine Finset.analyticAt_fun_sum _ fun n hn ↦ AnalyticAt.fun_const_smul
    (Finset.analyticAt_fun_sum _ fun Γ hΓ ↦ AnalyticAt.fun_const_smul ?_)
  refine (hrel n hn Γ hΓ).comp_of_eq ?_ rfl
  simp only [Units.val_mul]
  refine (analyticAt_coe_pathHolonomy_units _ hG _ _).mul ?_
  simp only [← Ring.inverse_unit]
  exact (analyticAt_inverse (𝕜 := ℂ) (pathHolonomy e (G₀ p₀) y Γ)).comp_of_eq
    (analyticAt_coe_pathHolonomy_units _ hG₀ _ _) rfl

variable {L : ℕ} [NeZero L]

local notation "𝓔[" N "]" => LatticeLink (ι → ZMod (L * N)) ι → A

/-- **The normalised chart of a germ at a complex background** (CMP 98 (63), (89), (121)–(125)).
Let `g` be analytic at `0` on the fine fields of one torus, `g 0 = 0`, with linear part
`linearAverageC`, and let `S(V₀, V) = exp (-ν(c₋)) exp (i g(X) c) exp (ν(c₊))`, `X = -i log V` on
the double block of `c` and `0` off it, `ν` the relative contour average (105) of `V` at `V₀`. The
chart `T(Y, z) = -i log (S(e^{iY}, e^{iz} e^{iY}) S(e^{iY}, e^{iY})⁻¹)` is analytic and bounded by
`1` on a ball of pairs, its argument is near `1` there, and its derivative at `(0, 0)` in a
direction `(0, w)`, `w` supported on the double block, is the line sum of `w`. -/
theorem exists_pairChart_of_germ {N : ℕ} [NeZero N]
    {g : 𝓔[N] → LatticeLink (ι → ZMod N) ι → A}
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) (hlin : ∀ w, fderiv ℂ g 0 w = linearAverageC L N w)
    (c : LatticeLink (ι → ZMod N) ι)
    {S : (LatticeLink (ι → ZMod (L * N)) ι → Aˣ) → (LatticeLink (ι → ZMod (L * N)) ι → Aˣ) → Aˣ}
    (hS : ∀ V₀ V, S V₀ V =
      expUnit (-relativeLogAverageUnits (Pi.single · 1) contourFamily L V₀ V
          (torusBlockCenter L N c.site)) *
        expUnit (I • g (fun l ↦ if l ∈ LargeField.doubleBlockLinks L N c then
          -(I • localLog ℂ A (V l : A)) else 0) c) *
        expUnit (relativeLogAverageUnits (Pi.single · 1) contourFamily L V₀ V
          (torusBlockCenter L N (c.target (Pi.single · 1)))))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (T : 𝓔[N] × 𝓔[N] → A)
      (r : ℝ), 0 < r ∧
      (∀ p : 𝓔[N] × 𝓔[N], T p = -(I • localLog ℂ A
        ((S (expField p.1) (expField p.2 * expField p.1) *
          (S (expField p.1) (expField p.1))⁻¹ : Aˣ) : A))) ∧
      AnalyticOnNhd ℂ T (ball 0 r) ∧ (∀ p ∈ ball 0 r, ‖T p‖ ≤ 1) ∧
      (∀ p ∈ ball (0 : 𝓔[N] × 𝓔[N]) r, ‖((S (expField p.1) (expField p.2 * expField p.1) *
        (S (expField p.1) (expField p.1))⁻¹ : Aˣ) : A) - 1‖ < ρ) ∧
      ∀ w : 𝓔[N],
        (∀ l ∉ LargeField.doubleBlockLinks L N c, w l = 0) →
        fderiv ℂ T 0 (0, w) = ((L : ℂ) ^ Fintype.card ι)⁻¹ •
          ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L N x = c.site),
            ∑ t ∈ range L, w ⟨x + t • Pi.single c.dir 1, c.dir⟩ := by
  classical
  set D := LargeField.doubleBlockLinks L N c with hD
  have hlog1 : AnalyticAt ℂ (localLog ℂ A) 1 := (localLog_spec ℂ A).1
  have hlog0 : localLog ℂ A 1 = 0 := (localLog_spec ℂ A).2.1
  have h1 : ∀ l, AnalyticAt ℂ (fun p : 𝓔[N] × 𝓔[N] ↦ (expField p.1 l : A)) 0 := fun l ↦ by
    simp only [coe_expField]
    exact (exp_analytic (𝕂 := ℂ) _).comp
      ((analyticAt_apply_link l _).comp analyticAt_fst).fun_const_smul
  have h2 : ∀ l, AnalyticAt ℂ (fun p : 𝓔[N] × 𝓔[N] ↦ ((expField p.2 * expField p.1) l : A)) 0 :=
    fun l ↦ by
      simp only [Pi.mul_apply, Units.val_mul, coe_expField]
      exact ((exp_analytic (𝕂 := ℂ) _).comp
        ((analyticAt_apply_link l _).comp analyticAt_snd).fun_const_smul).mul
        ((exp_analytic (𝕂 := ℂ) _).comp
          ((analyticAt_apply_link l _).comp analyticAt_fst).fun_const_smul)
  have hz₁ : expField (0 : 𝓔[N] × 𝓔[N]).1 = 1 := by rw [Prod.fst_zero, expField_zero]
  have hz₂ : expField (0 : 𝓔[N] × 𝓔[N]).2 * expField (0 : 𝓔[N] × 𝓔[N]).1 = 1 := by
    rw [Prod.fst_zero, Prod.snd_zero, expField_zero, mul_one]
  have hν : ∀ y : ι → ZMod (L * N), AnalyticAt ℂ (fun p : 𝓔[N] × 𝓔[N] ↦
      relativeLogAverageUnits (Pi.single · 1) contourFamily L (expField p.1)
        (expField p.2 * expField p.1) y) 0 ∧
      relativeLogAverageUnits (Pi.single · 1) contourFamily L (expField (0 : 𝓔[N] × 𝓔[N]).1)
        (expField (0 : 𝓔[N] × 𝓔[N]).2 * expField (0 : 𝓔[N] × 𝓔[N]).1) y = 0 := fun y ↦ by
    refine ⟨analyticAt_relativeLogAverageUnits_pair _ _ L h1 h2 y fun n _ Γ _ ↦ ?_, by
      rw [hz₂, hz₁, relativeLogAverageUnits_self]⟩
    rw [hz₂, hz₁]
    simpa only [pathHolonomy_one, inv_one, mul_one, Units.val_one] using hlog1
  -- the logarithm of the field, cut to the double block
  obtain ⟨X, hX⟩ : ∃ X : 𝓔[N] × 𝓔[N] → 𝓔[N], ∀ p l, X p l = if l ∈ D then
      -(I • localLog ℂ A ((expField p.2 * expField p.1) l : A)) else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hXa : AnalyticAt ℂ X 0 := analyticAt_pi_iff.2 fun l ↦ by
    simp only [hX]
    split_ifs
    · exact ((hlog1.comp_of_eq (h2 l) (by rw [hz₂]; rfl)).fun_const_smul (c := I)).fun_neg
    · exact analyticAt_const
  have hX0 : X 0 = 0 := funext fun l ↦ by
    rw [hX, hz₂, Pi.one_apply, Units.val_one, hlog0, smul_zero, neg_zero, ite_self, Pi.zero_apply]
  have hgX : AnalyticAt ℂ (fun p ↦ g (X p) c) 0 :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦ A)
      c).analyticAt _).comp_of_eq (hg.comp_of_eq hXa hX0) rfl
  have hgX0 : g (X 0) c = 0 := by rw [hX0, hg0, Pi.zero_apply]
  obtain ⟨hNa, hN1⟩ := analyticAt_exp_neg_mul_exp_mul_exp (hν (torusBlockCenter L N c.site)).1 hgX
    (hν (torusBlockCenter L N (c.target (Pi.single · 1)))).1 (hν _).2 hgX0 (hν _).2
  have hSe : ∀ p : 𝓔[N] × 𝓔[N], ((S (expField p.1) (expField p.2 * expField p.1) : Aˣ) : A) =
      NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L (expField p.1)
          (expField p.2 * expField p.1) (torusBlockCenter L N c.site)) *
        NormedSpace.exp (I • g (X p) c) *
        NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L (expField p.1)
          (expField p.2 * expField p.1) (torusBlockCenter L N (c.target (Pi.single · 1)))) :=
    fun p ↦ by
      rw [hS, Units.val_mul, Units.val_mul, coe_expUnit, coe_expUnit, coe_expUnit,
        show X p = fun l ↦ if l ∈ D then
          -(I • localLog ℂ A ((expField p.2 * expField p.1) l : A)) else 0 from funext (hX p)]
  have hNa' : AnalyticAt ℂ (fun p : 𝓔[N] × 𝓔[N] ↦
      ((S (expField p.1) (expField p.2 * expField p.1) : Aˣ) : A)) 0 := by
    simpa only [hSe] using hNa
  have hN1' : ((S (expField (0 : 𝓔[N] × 𝓔[N]).1)
      (expField (0 : 𝓔[N] × 𝓔[N]).2 * expField (0 : 𝓔[N] × 𝓔[N]).1) : Aˣ) : A) = 1 :=
    (hSe 0).trans hN1
  have hS1 : S 1 1 = 1 := Units.ext (by rw [hz₂, hz₁] at hN1'; exact hN1')
  have hMa : AnalyticAt ℂ
      (fun p : 𝓔[N] × 𝓔[N] ↦ ((S (expField p.1) (expField p.1) : Aˣ) : A)) 0 := by
    have hj : AnalyticAt ℂ (fun p : 𝓔[N] × 𝓔[N] ↦ (p.1, (0 : 𝓔[N]))) 0 :=
      analyticAt_fst.prod analyticAt_const
    have h := hNa'.comp_of_eq hj rfl
    simpa only [Function.comp_def, expField_zero, one_mul] using h
  have hFa : AnalyticAt ℂ (fun p : 𝓔[N] × 𝓔[N] ↦ ((S (expField p.1) (expField p.2 * expField p.1) *
      (S (expField p.1) (expField p.1))⁻¹ : Aˣ) : A)) 0 := by
    simp only [Units.val_mul, ← Ring.inverse_unit]
    exact hNa'.mul ((analyticAt_inverse (𝕜 := ℂ) _).comp_of_eq hMa rfl)
  have hF1 : ((S (expField (0 : 𝓔[N] × 𝓔[N]).1)
      (expField (0 : 𝓔[N] × 𝓔[N]).2 * expField (0 : 𝓔[N] × 𝓔[N]).1) *
      (S (expField (0 : 𝓔[N] × 𝓔[N]).1) (expField (0 : 𝓔[N] × 𝓔[N]).1))⁻¹ : Aˣ) : A) = 1 := by
    rw [hz₂, hz₁, hS1, inv_one, mul_one, Units.val_one]
  obtain ⟨T, hT⟩ : ∃ T : 𝓔[N] × 𝓔[N] → A, ∀ p, T p = -(I • localLog ℂ A
      ((S (expField p.1) (expField p.2 * expField p.1) *
        (S (expField p.1) (expField p.1))⁻¹ : Aˣ) : A)) := ⟨_, fun _ ↦ rfl⟩
  have hTa : AnalyticAt ℂ T 0 := by
    rw [show T = _ from funext hT]
    exact ((hlog1.comp_of_eq hFa hF1).fun_const_smul (c := I)).fun_neg
  have hT0 : T 0 = 0 := by rw [hT, hF1, hlog0, smul_zero, neg_zero]
  obtain ⟨r₁, hr₁, han⟩ := hTa.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hbd⟩ := Metric.continuousAt_iff.1 hTa.continuousAt 1 one_pos
  obtain ⟨r₃, hr₃, hcl⟩ := Metric.continuousAt_iff.1 hFa.continuousAt ρ hρ
  refine ⟨T, min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), hT,
    han.mono (ball_subset_ball (min_le_left _ _)), fun p hp ↦ ?_, fun p hp ↦ ?_, fun w hw ↦ ?_⟩
  · have h := hbd ((mem_ball.1 hp).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rw [hT0, dist_zero_right] at h
    exact h.le
  · have h := hcl ((mem_ball.1 hp).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [hF1, dist_eq_norm] at h
  -- the derivative at the flat background
  obtain ⟨κ, hκ⟩ : ∃ κ : 𝓔[N] →L[ℂ] 𝓔[N], ∀ z l, κ z l = if l ∈ D then z l else 0 :=
    ⟨ContinuousLinearMap.pi fun l ↦ if l ∈ D then ContinuousLinearMap.proj l else 0, fun z l ↦ by
      by_cases hl : l ∈ D <;> simp [hl]⟩
  have hκw : κ w = w := funext fun l ↦ by
    rw [hκ]
    split_ifs with hl
    · rfl
    · exact (hw l hl).symm
  obtain ⟨g', hg'⟩ : ∃ g' : 𝓔[N] → LatticeLink (ι → ZMod N) ι → A, ∀ z, g' z =
      g (fun l ↦ if l ∈ D then -(I • localLog ℂ A (expField z l : A)) else 0) := ⟨_, fun _ ↦ rfl⟩
  have hev : ∀ᶠ z in 𝓝 (0 : 𝓔[N]), ∀ l, localLog ℂ A (NormedSpace.exp (I • z l)) = I • z l :=
    Filter.eventually_all.2 fun l ↦ by
      have ht : Continuous fun z : 𝓔[N] ↦ I • z l := (continuous_apply l).const_smul I
      exact (ht.tendsto' 0 0 (by simp)).eventually (localLog_spec ℂ A).2.2.2.1
  have hgg' : g' =ᶠ[𝓝 0] fun z ↦ g (κ z) := by
    filter_upwards [hev] with z hz
    rw [hg']
    congr 1
    funext l
    rw [hκ, coe_expField, hz l, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  have hgκ : HasFDerivAt (fun z ↦ g (κ z)) ((fderiv ℂ g 0).comp κ) 0 := by
    have h : HasFDerivAt g (fderiv ℂ g 0) (κ 0) := by
      rw [map_zero]
      exact hg.differentiableAt.hasFDerivAt
    exact h.comp 0 κ.hasFDerivAt
  have hg'd : HasFDerivAt g' ((fderiv ℂ g 0).comp κ) 0 := hgκ.congr_of_eventuallyEq hgg'
  have hg'0 : g' 0 = 0 := by rw [hgg'.eq_of_nhds, map_zero, hg0]
  have hg'w : fderiv ℂ g' 0 w = linearAverageC L N w := by
    rw [hg'd.fderiv, ContinuousLinearMap.comp_apply, hκw, hlin]
  have hg'a : AnalyticAt ℂ g' 0 :=
    (hg.comp_of_eq (κ.analyticAt 0) (map_zero κ)).congr hgg'.symm
  have hline := fderiv_normalised_apply_eq_lineSum hg'd.differentiableAt hg'0 hg'w c
  obtain ⟨V, hV⟩ : ∃ V : 𝓔[N] → LatticeLink (ι → ZMod N) ι → A, V = fun z c' ↦ -(I • localLog ℂ A
      (NormedSpace.exp (-relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
          (expField z) (torusBlockCenter L N c'.site)) *
        NormedSpace.exp (I • g' z c') *
        NormedSpace.exp (relativeLogAverageUnits (Pi.single · 1) contourFamily L 1
          (expField z) (torusBlockCenter L N (c'.target (Pi.single · 1)))))) := ⟨_, rfl⟩
  rw [← hV] at hline
  have hVd : DifferentiableAt ℂ V 0 := by
    rw [hV]
    refine (analyticAt_pi_iff.2 fun c' ↦ ?_).differentiableAt
    have hm : AnalyticAt ℂ (fun z ↦ g' z c') 0 :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦ A)
        c').analyticAt _).comp_of_eq hg'a rfl
    have hνf := fun y ↦ analyticAt_relativeLogAverageUnits_one_expField (A := A) (ι := ι) (L := L)
      (M := N) contourFamily y
    exact (analyticAt_localLog_exp_neg_mul_exp_mul_exp (hνf _).1 hm (hνf _).1 (hνf _).2
      (by rw [hg'0, Pi.zero_apply]) (hνf _).2).1
  have hTV : (fun z : 𝓔[N] ↦ T (0, z)) = fun z ↦ V z c := funext fun z ↦ by
    rw [hT, hV]
    simp only [expField_zero, mul_one, hS1, inv_one]
    rw [hS, Units.val_mul, Units.val_mul, coe_expUnit, coe_expUnit, coe_expUnit, hg']
  have hTj : HasFDerivAt (fun z : 𝓔[N] ↦ T (0, z))
      ((fderiv ℂ T 0).comp (ContinuousLinearMap.inr ℂ 𝓔[N] 𝓔[N])) 0 := by
    have h : HasFDerivAt T (fderiv ℂ T 0) (ContinuousLinearMap.inr ℂ 𝓔[N] 𝓔[N] 0) := by
      rw [map_zero]
      exact hTa.differentiableAt.hasFDerivAt
    exact h.comp 0 (ContinuousLinearMap.inr ℂ 𝓔[N] 𝓔[N]).hasFDerivAt
  have hVc : HasFDerivAt (fun z ↦ V z c) ((ContinuousLinearMap.proj c).comp (fderiv ℂ V 0)) 0 :=
    hasFDerivAt_pi'.1 hVd.hasFDerivAt c
  rw [hTV] at hTj
  have h := congrArg (fun Λ : 𝓔[N] →L[ℂ] A ↦ Λ w) (hTj.unique hVc)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.proj_apply] at h
  exact h.trans hline

end LatticeGauge
