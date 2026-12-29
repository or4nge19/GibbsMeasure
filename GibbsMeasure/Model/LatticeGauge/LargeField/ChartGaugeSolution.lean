/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeAnalytic
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeImplicit
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeLandau
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeLipschitz
public import GibbsMeasure.Model.LatticeGauge.LandauGaugeFixing
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeMeasure

/-!
# Analytic dependence of the normalised Landau step

Use the real part of the site parameters inside both nonlinear maps. Subtract
the corresponding linear parts there, keeping the full complex site variable
on the linear side. The two remainders then have zero derivative in every
direction. The graph theorem identifies any small real solution, without
differentiating a choice of solutions.
-/

@[expose] public section

open Finset Filter Topology

namespace LatticeGauge

variable {ι X A : Type*} [Fintype ι] [Fintype X] [AddCommGroup X] [CStarAlgebra A]

local notation "L" => LatticeLink X ι
local notation "E" => LatticeLink X ι → selfAdjoint A
local notation "Y" => X → selfAdjoint A

/-- Joint analytic chart for the transformed link and its divergence, and the
partial derivative of the latter at the origin. -/
theorem exists_analyticAt_backgroundDivergence_gaugeTransform (e : ι → X)
    (W : LatticeLink X ι → unitary A) :
    ∃ (r : ℝ) (F : E × Y → LatticeLink X ι → A) (G : E × Y → X → A)
      (D : Y →L[ℝ] X → A), 0 < r ∧ AnalyticAt ℝ F 0 ∧ AnalyticAt ℝ G 0 ∧ G 0 = 0 ∧
      HasFDerivAt (fun s ↦ G (0, s)) D 0 ∧
      (∀ s x, D s x = -backgroundDivergence e W (gaugeDirection e W s) x) ∧
      ∀ (Z : E) (s : Y) (V : E), (∀ l, ‖(V l : A)‖ < r) →
        twistField W V = gaugeTransform LatticeLink.site (LatticeLink.target e)
          (fun x ↦ selfAdjoint.expUnitary (-s x)) (twistField W Z) →
        (∀ l, F (Z, s) l = (V l : A)) ∧ G (Z, s) = backgroundDivergence e W V := by
  let T (l : L) : E × Y →L[ℝ] A × A × A :=
    (-((coordL A l.site).comp (.snd ℝ E Y))).prod
      (((coordL A l).comp (.fst ℝ E Y)).prod
        (-((unitaryConj (W l)).comp ((coordL A (l.target e)).comp (.snd ℝ E Y)))))
  let f := fun z : A × A × A ↦ linkChart z.1 z.2.1 z.2.2
  let F := fun z l ↦ f (T l z)
  let π := fun l : L ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L ↦ A) l
  let δ : (L → A) →L[ℝ] X → A := ContinuousLinearMap.pi fun x ↦
    ∑ μ, ((unitaryConj (W ⟨x - e μ, μ⟩)⁻¹).comp (π ⟨x - e μ, μ⟩) - π ⟨x, μ⟩)
  have he (V : E) : δ (fun l ↦ (V l : A)) = backgroundDivergence e W V := by
    funext x
    simp only [δ, π, ContinuousLinearMap.pi_apply, _root_.sum_apply,
      _root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      backgroundDivergence_apply]
  have hf : AnalyticAt ℝ f 0 := (analyticAt_linkChart (A := A)).restrictScalars
  have ha : AnalyticAt ℝ F 0 := by
    refine analyticAt_pi_iff.mpr fun l ↦ ?_
    have ht := @ContinuousLinearMap.analyticAt ℝ _ (E × Y) _ _ (A × A × A) _ _ (T l) 0
    exact hf.comp_of_eq ht (map_zero (T l))
  let R : Y →L[ℝ] L → A :=
    ContinuousLinearMap.pi fun l ↦ -((coordL A l).comp (gaugeDirection e W))
  have hd : HasFDerivAt (fun s ↦ F (0, s)) R 0 := by
    refine hasFDerivAt_pi'' (𝕜 := ℝ) (Φ := fun s : Y ↦ F (0, s)) (Φ' := R) ?_
    intro l
    let P := (T l).comp (ContinuousLinearMap.inr ℝ E Y)
    have h := (hasFDerivAt_linkChart_zero (A := A)).restrictScalars ℝ
    rw [← map_zero P] at h
    refine (h.comp (0 : Y) P.hasFDerivAt).congr_fderiv ?_
    ext s
    change -(s l.site : A) + (0 : A) - -unitaryConj (W l) (s (l.target e) : A) =
      -(gaugeDirection e W s l : A)
    rw [coe_gaugeDirection_apply, unitaryConj_apply]
    abel
  obtain ⟨r, hr, hlink⟩ := exists_eq_linkChart_of_link A
  have hd' := δ.hasFDerivAt.comp (0 : Y) hd
  refine ⟨r, F, δ ∘ F, δ.comp R, hr, ha, (δ.analyticAt _).comp ha, ?_, hd', ?_, ?_⟩
  · have h₀ : F 0 = 0 := by
      funext l
      simp only [F, f, map_zero, Prod.fst_zero, Prod.snd_zero, linkChart_self_zero,
        Pi.zero_apply]
    rw [Function.comp_apply, h₀, map_zero]
  · intro s x
    exact congrFun ((map_neg δ (fun l ↦ (gaugeDirection e W s l : A))).trans
      (congrArg Neg.neg (he _))) x
  · intro Z s V hV hv
    have eq (l : L) : F (Z, s) l = (V l : A) := by
      have h := (hlink _ _ _ _ _
        (exp_I_smul_mul_eq_of_twistField_eq_gaugeTransform e W hv l) (hV l)).1
      rw [add_sub_cancel] at h
      exact h.symm
    exact ⟨eq, (congrArg δ (funext eq)).trans (he V)⟩

end LatticeGauge

open Matrix Complex NormedSpace

namespace LatticeGauge

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  [Fintype κ] [DecidableEq κ] {𝔤 : Submodule ℝ A} {L N K : ℕ} [NeZero L] [NeZero N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- At fixed volume the gauge parameter and the transformed links are real analytic
in the incoming links, forcing and retained target. A common neighbourhood works
for every choice of small solutions, on any subset at each point near zero.
The divergence and normaliser may use different extensions of the dual basis.
No continuity of the choice is required. -/
theorem analyticWithinAt_normalisedLandauStep (b : Module.Basis κ ℝ 𝔤)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (p : κ → A →L[ℂ] ℂ)
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A → unitary (𝔼 →L[ℂ] 𝔼))
    (hcoord : ∃ p' : κ → A →L[ℂ] ℂ, (∀ i j, p' i (b j : A) = if i = j then 1 else 0) ∧
      ∀ u (y : selfAdjoint A), WithLp.toLp 2 (fun i ↦ p' i (unitaryConj u y)) =
        (σ u : 𝔼 →L[ℂ] 𝔼) (WithLp.toLp 2 fun i ↦ p' i y))
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) :
    ∃ r > 0, ∀ {L N K : ℕ} [NeZero L] [NeZero N],
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    let X := ι → ZMod (towerSize L N K)
    let J := {x : X × κ // Prod.fst x ∈ (univ : Finset X)}
    let Y := J → ℂ
    ∀ {Ω : ℕ → Finset X}, IsMultiscaleGeometry L K Ω → Ω 0 = univ →
    ∀ (W : LatticeLink X ι → unitary A),
    (∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l))) → ∀ a : ℝ,
    let U := fun l ↦ σ (W l)
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z σ)
    let P := multiscaleLandauProjection univ L K Ω U Q a
    IsUnit (multiscaleOperatorOn univ L K Ω U Q a) → IsUnit (cornerGreenSq univ L K Ω U Q a) →
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, ∀ j, i + 1 ≤ j → j < K →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι, towerIndex L N j i c.site = z →
      towerIndex L N j i (c.target (Pi.single · 1)) = z → ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K W (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r) →
    ∀ (Z : E → FineField ι A L N K) (f : E → Y)
      (R₀ : E → (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary A),
    let s := fun (y : Y) x ↦
      let v := b.equivFun.symm (fun i ↦ (y ⟨(x, i), mem_univ x⟩).re)
      (⟨v, h𝔤 v.2⟩ : selfAdjoint A)
    let u := fun y x ↦ selfAdjoint.expUnitary (-s y x)
    AnalyticAt ℝ Z 0 → Z 0 = 0 → AnalyticAt ℝ f 0 → f 0 = 0 →
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      AnalyticAt ℝ (fun x ↦ (R₀ x i z : A)) 0 ∧ R₀ 0 i z = 1) →
    ∃ ε > 0, ∀ᶠ x₀ in 𝓝 (0 : E), ∀ S : Set E, x₀ ∈ S →
    ∀ (l : E → Y) (V : E → FineField ι A L N K),
    (∀ᶠ x in 𝓝[S] x₀, ‖l x‖ < ε ∧ (∀ e, ‖(V x e : A)‖ < ε) ∧ star (l x) = l x ∧
      twistField W (V x) = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u (l x)) (twistField W (Z x)) ∧
      P *ᵥ (fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W (V x) q.1.1)) = f x ∧
      ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
        towerNormalizerQuotient F W (u (l x)) (twistField W (Z x)) i z = R₀ x i z) →
    AnalyticWithinAt ℝ l S x₀ ∧ AnalyticWithinAt ℝ V S x₀ := by
  obtain ⟨r, hr, hT⟩ := exists_analyticAt_localLog_towerNormalizerQuotient A ι
  refine ⟨r, hr, ?_⟩
  intro L N K _ _ E _ _ _ X J Y Ω hg hΩ W hW a U Q P hB hK hloop Z f R₀ s u hZ hZ₀ hf hf₀ hR
  let S : Y →ₗ[ℝ] X → selfAdjoint A :=
    { toFun := s
      map_add' := by
        intro y z
        funext x
        apply Subtype.ext
        let v := fun (t : Y) i ↦ (t ⟨(x, i), mem_univ x⟩).re
        change (b.equivFun.symm (v (y + z)) : A) = (b.equivFun.symm (v y) : A) +
          (b.equivFun.symm (v z) : A)
        rw [show v (y + z) = v y + v z from rfl, map_add, Submodule.coe_add]
      map_smul' := by
        intro t y
        funext x
        apply Subtype.ext
        let v := fun (z : Y) i ↦ (z ⟨(x, i), mem_univ x⟩).re
        change (b.equivFun.symm (v (t • y)) : A) = t • (b.equivFun.symm (v y) : A)
        have h : v (t • y) = t • v y := funext fun _ ↦ map_smul reCLM t _
        rw [h, map_smul, Submodule.coe_smul] }
  let S' := S.toContinuousLinearMap
  let re : Y →L[ℝ] Y := ContinuousLinearMap.pi fun q ↦
    (ofRealCLM.comp reCLM).comp (.proj q)
  let C := averageOn univ L K Ω Q
  let Δ := laplacianOn univ U
  let D := Δ.mulVecLin.toContinuousLinearMap.restrictScalars ℝ
  let M := C.mulVecLin.toContinuousLinearMap.restrictScalars ℝ
  have hs (y : Y) (x : X) :
      ∑ i, re y ⟨(x, i), mem_univ x⟩ • (b i : A) = (S' y x : A) := by
    change ∑ i, ((y ⟨(x, i), mem_univ x⟩).re : ℂ) • (b i : A) = (s y x : A)
    simp only [s, Module.Basis.equivFun_symm_apply, AddSubmonoidClass.coe_finsetSum,
      Submodule.coe_smul, Complex.coe_smul]
  obtain ⟨p', hpb', hσ⟩ := hcoord
  have hσW (e i j) : (U e : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p' i (unitaryConj (W e) (b j : A)) := by
    have hh := hσ (W e) ⟨b j, h𝔤 (b j).2⟩
    have hb : (WithLp.toLp 2 fun a ↦ p' a (b j : A) : 𝔼) = EuclideanSpace.single j 1 := by
      ext a
      simp [hpb', EuclideanSpace.single]
    rw [← hb]
    exact congrArg (fun z : 𝔼 ↦ z i) hh.symm
  have hu (e) := sum_smul_unitaryConj_of_apply_single b (W e) (hW e) p' hpb' _ (hσW e)
  obtain ⟨d, A', G, G', hd, hA, hG, hG₀, hG', hdir, hlink⟩ :=
    exists_analyticAt_backgroundDivergence_gaugeTransform (Pi.single · 1) W
  let read : (X → A) →L[ℝ] Y := ContinuousLinearMap.pi fun q ↦
    ((p q.1.2).restrictScalars ℝ).comp (.proj q.1.1)
  have he : read.comp (G'.comp S') = D.comp re := by
    apply ContinuousLinearMap.ext
    intro y
    funext q
    have h := (sum_smul_covariantDiffMatrix_mulVec_and_laplacian b (Pi.single · 1)
      W U hu (fun x ↦ re y ⟨x, mem_univ x.1⟩) (S' y) (hs y)).2 q.1.1
    have h' : ∑ i, D (re y) ⟨(q.1.1, i), mem_univ _⟩ • (b i : A) = G' (S' y) q.1.1 := by
      rw [hdir]
      refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) h
      exact congrArg (fun z : ℂ ↦ z • (b i : A)) (congrFun
        (submatrix_mulVec_univ ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (re y)) (q.1.1, i))
    change p q.1.2 (G' (S' y) q.1.1) = D (re y) q
    rw [← h']
    simp [map_sum, map_smul, hpb]
  let g := fun z : E × Y ↦ (Z z.1, S' z.2)
  have hg₀ : g 0 = 0 := by simp [g, hZ₀]
  have hfst : AnalyticAt ℝ (fun x : E × Y ↦ x.1) 0 := analyticAt_fst
  have hsnd : AnalyticAt ℝ (fun x : E × Y ↦ x.2) 0 := analyticAt_snd
  have hZ' := hZ.comp_of_eq hfst rfl
  have hS := (@ContinuousLinearMap.analyticAt ℝ _ Y _ _ (X → selfAdjoint A) _ _ S' _).comp hsnd
  have hga : AnalyticAt ℝ g 0 := hZ'.prod hS
  let B₁ := fun z : E × Y ↦ D (re z.2) - read (G (g z)) + f z.1
  have ha₁ : AnalyticAt ℝ B₁ 0 :=
    (((@ContinuousLinearMap.analyticAt ℝ _ Y _ _ Y _ _ (D.comp re) _).comp hsnd).sub
      ((@ContinuousLinearMap.analyticAt ℝ _ (X → A) _ _ Y _ _ read _).comp
        (hG.comp_of_eq hga hg₀))).add (hf.comp_of_eq hfst rfl)
  have hS' : HasFDerivAt S' S' (0 : Y) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Y) (F := X → selfAdjoint A) S'
  have hd₁ : HasFDerivAt (fun y ↦ B₁ (0, y)) (0 : Y →L[ℝ] Y) 0 := by
    have H := hG'
    rw [← map_zero S'] at H
    have H' := HasFDerivAt.comp (𝕜 := ℝ) (E := Y) (F := X → selfAdjoint A)
      (G := X → A) (f := S') (f' := S') 0 H hS'
    have hh := read.hasFDerivAt.comp (0 : Y) H'
    rw [he] at hh
    simpa only [B₁, g, hZ₀, hf₀, add_zero, sub_self] using!
      ((D.comp re).hasFDerivAt (x := 0)).sub hh
  let I₀ := CornerIndex L K Ω univ κ
  let j := fun q : I₀ ↦ K - layer K Ω q.1.1
  let z := fun q : I₀ ↦ towerIndex L N K (j q) q.1.1
  let v := fun q : I₀ ↦ layerScale L K Ω q.1.1 ^ Fintype.card ι
  let T := fun (x : E × Y) ↦ towerNormalizerQuotient F W (u x.2) (twistField W (Z x.1))
  let R := fun t : unitary A ↦ I • localLog ℂ A (t : A)
  let B₂ := fun (x : E × Y) (q : I₀) ↦ M (re x.2) q -
    v q • p' q.1.2 (R (T x (j q) (z q)) - R (R₀ x.1 (j q) (z q)))
  have hz (q : I₀) : z q ∈ levelSites L N K Ω (j q) :=
    (forall_levelSites_iff_forall_layerCorner hg hΩ
      (fun i y ↦ y ∈ levelSites L N K Ω i)).mp (fun _ _ _ hy ↦ hy) _ q.2.1
  have hj (q : I₀) : j q ≤ K := Nat.sub_le _ _
  have hu₀ : u 0 = 1 := by
    change (fun x ↦ selfAdjoint.expUnitary (-S' 0 x)) = 1
    simp [selfAdjoint.expUnitary_zero, Pi.one_def]
  have hw₀ : twistField W (Z 0) = W := by rw [hZ₀, twistField_zero]
  have ha₂ : AnalyticAt ℝ B₂ 0 := by
    have H (e) : AnalyticAt ℝ (fun x : E × Y ↦ (twistField W (Z x.1) e : A)) 0 :=
      (analyticAt_coe_twistField W e _).comp hZ'
    have H' (a) : AnalyticAt ℝ (fun x : E × Y ↦ (u x.2 a : A)) 0 := by
      have hc : AnalyticAt ℝ (fun y : X → selfAdjoint A ↦ coordL A a y) (S' 0) :=
        ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := X → selfAdjoint A) (F := A)
          (coordL A a) _
      have h := hc.comp_of_eq hS rfl
      exact (exp_analytic (𝕂 := ℝ) _).comp (h.fun_neg.fun_const_smul (c := I))
    refine analyticAt_pi_iff.mpr fun q ↦ ?_
    have ht := (hT L N K hF W (hj q) (z q) (hloop _ (hj q) _ (hz q))
      (fun x : E × Y ↦ twistField W (Z x.1)) (fun x ↦ u x.2) 0 hw₀ hu₀ H H').2
    obtain ⟨h₁, h₂⟩ := hR _ (hj q) _ (hz q)
    have hlog : AnalyticAt ℝ (localLog ℂ A) 1 := (localLog_spec ℂ A).1.restrictScalars
    have hr' := hlog.comp_of_eq h₁ (by rw [h₂]; rfl)
    have he : AnalyticAt ℝ (fun x : E × Y ↦ R (T x (j q) (z q)) -
        R (R₀ x.1 (j q) (z q))) 0 :=
      (ht.fun_const_smul (c := I)).sub
        ((hr'.fun_const_smul (c := I)).comp_of_eq hfst rfl)
    have hM : AnalyticAt ℝ (fun x : E × Y ↦ M (re x.2)) 0 :=
      (@ContinuousLinearMap.analyticAt ℝ _ Y _ _ (I₀ → ℂ) _ _ (M.comp re) _).comp hsnd
    exact (analyticAt_pi_iff.mp hM q).sub
      (((((p' q.1.2).restrictScalars ℝ).analyticAt _).comp he).fun_const_smul (c := v q))
  have hd₂ : HasFDerivAt (fun y ↦ B₂ (0, y)) (0 : Y →L[ℝ] I₀ → ℂ) 0 := by
    apply hasFDerivAt_pi''
    intro q
    obtain ⟨D', hD', hstrict⟩ :=
      hasStrictFDerivAt_localLog_towerNormalizerQuotient hF W (hj q) (z q)
    have hT' := hstrict.hasFDerivAt
    rw [← map_zero S'] at hT'
    let π : (I₀ → ℂ) →L[ℝ] ℂ := .proj q
    let P' := (p' q.1.2).restrictScalars ℝ
    have hT'' := HasFDerivAt.comp (𝕜 := ℝ) (E := Y) (F := X → selfAdjoint A)
      (G := A) (f := S') (f' := S') 0 hT' hS'
    have ht := (P'.hasFDerivAt.comp (0 : Y) (hT''.sub_const
      (R (R₀ 0 (j q) (z q))))).fun_const_smul (v q)
    have eq : v q • P'.comp (D'.comp S') = π.comp (M.comp re) := by
      apply ContinuousLinearMap.ext
      intro y
      change v q • p' q.1.2 (D' (S' y)) = (C *ᵥ re y) q
      rw [hD']
      have hread : (fun x : J ↦ p' x.1.2 (S' y x.1.1)) = re y := by
        funext x
        rw [← hs]
        simp [map_sum, map_smul, hpb']
      exact (averageOn_mulVec_eq_smul_towerGaugeAverage p' σ hσ hF hg le_rfl W (S' y) q).symm.trans
        (congrArg (fun t ↦ (C *ᵥ t) q) hread)
    rw [eq] at ht
    have h := (π.comp (M.comp re)).hasFDerivAt.sub ht
    simp only [B₂, T, hw₀]
    simpa only [sub_self, ContinuousLinearMap.comp_zero] using! h
  let B := fun x ↦ (B₁ x, B₂ x)
  have hb : B 0 = 0 := by
    have h₀ (q : I₀) := (hR _ (hj q) _ (hz q)).2
    apply Prod.ext
    · simp [B, B₁, hg₀, hG₀, hf₀]
    · funext q
      simp [B, B₂, T, hw₀, hu₀, h₀, towerNormalizerQuotient, levelGaugeN_eq _ (hj q)]
  have hD₀ : HasFDerivAt (fun y ↦ B (0, y)) (0 : Y →L[ℝ] Y × (I₀ → ℂ)) 0 :=
    (hd₁.prodMk hd₂).congr_fderiv (by ext <;> simp)
  obtain ⟨ψ, hψ₀, hψ, _, graph⟩ := exists_analyticAt_multiscaleLandauSystem univ hg
    (fun _ _ ↦ cellKernelMatrix_apply_ne_zero) (fun _ _ ↦ mem_univ _) hB hK B
    (ha₁.prod ha₂) hb hD₀
  obtain ⟨ρ, hρ, hgraph⟩ := Metric.eventually_nhds_iff.mp graph
  have hfull := (hA.comp_of_eq hga hg₀).comp_of_eq (analyticAt_id.prod hψ)
    (show (id (0 : E), ψ 0) = 0 by simp [hψ₀])
  refine ⟨min ρ d, lt_min hρ hd, ?_⟩
  have hball₀ : ∀ᶠ x in 𝓝 (0 : E), x ∈ Metric.ball (0 : E) ρ := Metric.ball_mem_nhds _ hρ
  filter_upwards [hψ.eventually_analyticAt, hfull.eventually_analyticAt, hball₀.eventually_nhds]
    with x₀ hψ' hfull' hball
  intro T₀ h₀ l V hsol
  have hAV : ∀ᶠ x in 𝓝[T₀] x₀, ψ x = l x ∧ ∀ e, A' (g (x, l x)) e = (V x e : A) := by
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds, hsol] with x hdist h
    obtain ⟨hl, hV, hl', hw, hp, hn⟩ := h
    have hx := hgraph (y := (x, l x)) (by
      rw [dist_zero_right, Prod.norm_def, max_lt_iff]
      exact ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hdist,
        hl.trans_le (min_le_left _ _)⟩)
    obtain ⟨h₁, h₂⟩ := hlink (Z x) (S' (l x)) (V x)
      (fun e ↦ (hV e).trans_le (min_le_right _ _)) hw
    refine ⟨hx.mp ?_, h₁⟩
    have er : re (l x) = l x := funext fun q ↦ Complex.conj_eq_iff_re.mp (congrFun hl' q)
    have hP : P *ᵥ f x = f x := by
      rw [← hp, mulVec_mulVec,
        (isStarProjection_multiscaleLandauProjection univ hK).isIdempotentElem.eq]
    constructor
    · change P *ᵥ (Δ *ᵥ l x) = P *ᵥ (D (re (l x)) - read (G (Z x, S' (l x))) + f x)
      rw [er, h₂, mulVec_add, mulVec_sub, hP]
      change _ = _ - P *ᵥ
        (fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W (V x) q.1.1)) + f x
      rw [hp, sub_add_cancel]
      rfl
    · funext q
      have eq : T (x, l x) (j q) (z q) = R₀ x (j q) (z q) := hn _ (hj q) _ (hz q)
      change (C *ᵥ l x) q = B₂ (x, l x) q
      simp only [B₂, eq, er, sub_self, map_zero, smul_zero, sub_zero]
      rfl
  have hl : l =ᶠ[𝓝[T₀] x₀] ψ := hAV.mono fun _ hx ↦ hx.1.symm
  refine ⟨hψ'.analyticWithinAt.congr_of_eventuallyEq hl (hl.self_of_nhdsWithin h₀),
    analyticWithinAt_pi_iff.mpr fun e ↦ ?_⟩
  have ha : AnalyticAt ℝ (fun x ↦ selfAdjointPartL ℝ A (A' (g (x, ψ x)) e)) x₀ :=
    (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (selfAdjointPartL ℝ A) _).comp
      (analyticAt_pi_iff.mp hfull' e)
  have he : (fun x ↦ V x e) =ᶠ[𝓝[T₀] x₀]
      (fun x ↦ selfAdjointPartL ℝ A (A' (g (x, ψ x)) e)) := by
    filter_upwards [hAV] with x hx
    rw [hx.1, hx.2 e, selfAdjointPartL_coe]
  exact ha.analyticWithinAt.congr_of_eventuallyEq he (he.self_of_nhdsWithin h₀)

local notation "X" => ι → ZMod (towerSize L N K)
local notation "J" => {x : X × κ // Prod.fst x ∈ (univ : Finset X)}
local notation "Y" => J → ℂ

/-- Analytic dependence when the equations hold in a full neighbourhood of zero. -/
theorem analyticAt_normalisedLandauStep (b : Module.Basis κ ℝ 𝔤)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (p : κ → A →L[ℂ] ℂ)
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A → unitary (𝔼 →L[ℂ] 𝔼))
    (hσ : ∀ u (y : selfAdjoint A), WithLp.toLp 2 (fun i ↦ p i (unitaryConj u y)) =
      (σ u : 𝔼 →L[ℂ] 𝔼) (WithLp.toLp 2 fun i ↦ p i y))
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) :
    ∃ r > 0, ∀ {Ω : ℕ → Finset X}, IsMultiscaleGeometry L K Ω → Ω 0 = univ →
    ∀ (W : LatticeLink X ι → unitary A),
    (∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l))) → ∀ a : ℝ,
    let U := fun l ↦ σ (W l)
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z σ)
    let P := multiscaleLandauProjection univ L K Ω U Q a
    IsUnit (multiscaleOperatorOn univ L K Ω U Q a) → IsUnit (cornerGreenSq univ L K Ω U Q a) →
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, ∀ j, i + 1 ≤ j → j < K →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι, towerIndex L N j i c.site = z →
      towerIndex L N j i (c.target (Pi.single · 1)) = z → ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K W (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r) →
    ∀ (Z : E → FineField ι A L N K) (f : E → Y)
      (R₀ : E → (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary A),
    let s := fun (y : Y) x ↦
      let v := b.equivFun.symm (fun i ↦ (y ⟨(x, i), mem_univ x⟩).re)
      (⟨v, h𝔤 v.2⟩ : selfAdjoint A)
    let u := fun y x ↦ selfAdjoint.expUnitary (-s y x)
    AnalyticAt ℝ Z 0 → Z 0 = 0 → AnalyticAt ℝ f 0 → f 0 = 0 →
    (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      AnalyticAt ℝ (fun x ↦ (R₀ x i z : A)) 0 ∧ R₀ 0 i z = 1) →
    ∃ ε > 0, ∀ (l : E → Y) (V : E → FineField ι A L N K),
    (∀ᶠ x in 𝓝 0, ‖l x‖ < ε ∧ (∀ e, ‖(V x e : A)‖ < ε) ∧ star (l x) = l x ∧
      twistField W (V x) = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u (l x)) (twistField W (Z x)) ∧
      P *ᵥ (fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W (V x) q.1.1)) = f x ∧
      ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
        towerNormalizerQuotient F W (u (l x)) (twistField W (Z x)) i z = R₀ x i z) →
    AnalyticAt ℝ l 0 ∧ AnalyticAt ℝ V 0 := by
  obtain ⟨r, hr, run⟩ := analyticWithinAt_normalisedLandauStep
    b h𝔤 p hpb σ ⟨p, hpb, hσ⟩ hF
  refine ⟨r, hr, ?_⟩
  intro Ω hg hΩ W hW a U Q P hB hK hloop Z f R₀ s u hZ hZ₀ hf hf₀ hR
  obtain ⟨ε, hε, step⟩ :=
    run (L := L) (N := N) (K := K) (E := E) hg hΩ W hW a hB hK hloop Z f R₀ hZ hZ₀ hf hf₀ hR
  exact ⟨ε, hε, by simpa only [nhdsWithin_univ, analyticWithinAt_univ] using
    step.self_of_nhds Set.univ (Set.mem_univ _)⟩

end LatticeGauge
