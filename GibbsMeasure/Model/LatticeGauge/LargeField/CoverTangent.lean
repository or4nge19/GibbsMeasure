/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.DerivConvex
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverVariational
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalFibreUnitary
public import GibbsMeasure.Model.LatticeGauge.LargeField.RootedFrame

/-!
# First variations on closed plaquette profiles

A vector annihilating the derivative of the retained matrices lifts to a curve
with exactly constant data. At the boundary it suffices to point strictly
inward at each active constraint. The step sizes may be chosen independently.
-/

@[expose] public section

open Filter Topology Finset Matrix.specialUnitaryGroup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section

variable {ι X A Y : Type*} [Fintype ι] [LinearOrder ι] [AddCommGroup X] [Fintype X]
  [CStarAlgebra A] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F : Y → LatticeLink X ι → unitary A} {x : Y} {r : WithTop ℕ∞}

/-- Smoothness of the regularity observables along a family of unitary links. -/
theorem contDiffAt_plaquetteDivergence (e : ι → X)
    (h : ContDiffAt ℝ r (fun y l ↦ (F y l : A)) x) (η : ℝ) :
    (∀ p, ContDiffAt ℝ r (fun y ↦ ((plaquetteHolonomy e (F y) p : unitary A) : A) - 1) x) ∧
    ∀ l, ContDiffAt ℝ r (fun y ↦ plaquetteDivergence e η (F y) l) x := by
  have hp (z : X) (w : List (ι × Bool)) :
      ContDiffAt ℝ r (fun y ↦ ((pathHolonomy e (F y) z w : unitary A) : A)) x := by
    obtain ⟨P, hP, he⟩ := exists_contDiff_pathHolonomy e (MonoidHom.id (unitary A)) z w
    have eq (y) : P (fun l ↦ (F y l : A)) = ((pathHolonomy e (F y) z w : unitary A) : A) :=
      he (F y)
    simp only [← eq]
    exact (hP.of_le le_top).contDiffAt.comp x h
  constructor
  · intro p
    simp only [plaquetteHolonomy_eq_pathHolonomy]
    exact (hp _ _).sub contDiffAt_const
  intro l
  rcases eq_or_ne η 0 with rfl | hη
  · simp only [plaquetteDivergence, inv_zero, zero_smul]
    exact contDiffAt_const
  have hi (z : X) (w : List (ι × Bool)) : ContDiffAt ℝ r (fun y ↦
      (((pathHolonomy e (F y) z w)⁻¹ : unitary A) : A)) x := by
    simp only [← Unitary.star_eq_inv, Unitary.coe_star]
    exact (starL' ℝ : A ≃L[ℝ] A).contDiff.contDiffAt.comp _ (hp z w)
  have he (y) : plaquetteDivergence e η (F y) l =
      η⁻¹ • η • plaquetteDivergence e η (F y) l := (inv_smul_smul₀ hη _).symm
  rw [funext he]
  simp only [smul_plaquetteDivergence e hη]
  refine contDiffAt_const.smul (ContDiffAt.sum fun ν _ ↦ ?_)
  split_ifs
  · exact (hp _ _).sub (hi _ _)
  · exact (hp _ _).sub (hi _ _)
  · exact contDiffAt_const

end

end LatticeGauge

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L : ℕ} [NeZero L]

local notation "𝔸" => Matrix n n ℂ

/-- The tangent space to the exact mixed fibre in exponential coordinates is the
kernel of the derivative in the original matrix coordinates. -/
theorem exists_hasDerivAt_mixedData (hL : 2 ≤ L) :
    ∃ c > 0, ∀ {N : ℕ} [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ → ∀ U : LevelField ι n L N K,
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p :
          unitary 𝔸) : 𝔸) - 1‖ ≤ c * levelSpacing L (plaquetteLayer (Pi.single · 1) K Ω p) ^ 2) →
      let ψ := fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        Matrix.tracelessSelfAdjoint n) l ↦
          expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U l
      let F := fun x i b ↦ (mixedData Ω (ψ x) i b : 𝔸)
      DifferentiableAt ℝ F 0 ∧ ∀ v, fderiv ℝ F 0 v = 0 ↔
        ∃ γ : ℝ → LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.tracelessSelfAdjoint n,
          γ 0 = 0 ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, mixedData Ω (ψ (γ t)) = mixedData Ω U := by
  obtain ⟨c, hc, H⟩ :=
    exists_hasStrictFDerivAt_mixedData_expTracelessPart_mul_surjective (ι := ι) (n := n) hL
  refine ⟨c, hc, ?_⟩
  intro N _ K M ϱ Ω hΩ hϱ U hu ψ F
  have h0 : ψ 0 = U := by funext l; simp [ψ, expTracelessPart_zero]
  obtain ⟨D, hd, hs⟩ := H N K M ϱ Ω hΩ hϱ U c hc.le le_rfl fun p ↦ by
    simpa only [plaquetteHolonomy_toUnitaryLevelField, coe_toUnitary] using hu p
  change HasStrictFDerivAt F D 0 at hd
  refine ⟨hd.hasFDerivAt.differentiableAt, fun v ↦ ?_⟩
  rw [hd.hasFDerivAt.fderiv]
  constructor
  · intro hv
    obtain ⟨G, hG, hg⟩ := hd.exists_tracelessPart_selfAdjointPartL_seriesLog_star_mul_pi
      (V := fun i b ↦ mixedData Ω U i b) (by intro i b; simp only [F, h0])
    have hsur : G.range = ⊤ := by
      refine LinearMap.range_eq_top.mpr fun w ↦ ?_
      obtain ⟨x, hx⟩ := hs w
      exact ⟨x, (funext fun i ↦ funext fun b ↦ hG x i b).trans hx⟩
    have hz : G v = 0 := by
      funext i b
      rw [hG, hv]
      simp
    obtain ⟨γ, hγ, ht, he⟩ := hg.exists_hasDerivAt_eventually_eq_of_apply_eq_zero hsur hz
    have hcψ : ContinuousAt ψ 0 := continuousAt_pi.mpr fun l ↦
      IsInducing.subtypeVal.continuousAt_iff.mpr
        (continuousAt_pi.mp (hasStrictFDerivAt_coe_expTracelessPart_mul_zero U).continuousAt l)
    have hnear := eventually_mem_and_eq_of_tracelessPart_seriesLog_eq hcψ h0
      (R := Set.univ) Filter.univ_mem (M := mixedData Ω) rfl
      (fun i b ↦ continuousAt_pi.mp (continuousAt_pi.mp hd.continuousAt i) b)
      (G := fun x i b ↦ Matrix.tracelessPart n (selfAdjointPartL ℝ 𝔸
        ((-Complex.I) • NormedSpace.seriesLog ℂ (star (mixedData Ω U i b : 𝔸) * F x i b))))
      (fun _ _ _ ↦ rfl)
    have ht' : Tendsto γ (𝓝 0) (𝓝 0) := by simpa only [hγ] using ht.continuousAt.tendsto
    refine ⟨γ, hγ, ht, ?_⟩
    filter_upwards [ht'.eventually hnear, he] with t hn heq
    exact (hn heq).2
  · rintro ⟨γ, hγ, ht, he⟩
    refine (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht hγ.symm).unique
      ((hasDerivAt_const (0 : ℝ) (F 0)).congr_of_eventuallyEq ?_)
    filter_upwards [he] with t ht'
    funext i b
    simp only [Function.comp_apply, F, h0]
    exact congrArg (fun g : Matrix.specialUnitaryGroup n ℂ ↦ (g : 𝔸))
      (congrFun (congrFun ht' i) b)

/-- Uniformly in the sequence and the torus, stationarity on the exact mixed
fibre is equivalent to annihilating the kernel of the retained matrix derivative.
The action only needs to be differentiable at the field in exponential coordinates. -/
theorem exists_isCriticalConfiguration_iff_fderiv_mixedData (hL : 2 ≤ L) :
    ∃ c > 0, ∀ {N : ℕ} [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ → ∀ U : LevelField ι n L N K,
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p :
          unitary 𝔸) : 𝔸) - 1‖ ≤ c * levelSpacing L (plaquetteLayer (Pi.single · 1) K Ω p) ^ 2) →
      let ψ := fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        Matrix.tracelessSelfAdjoint n) l ↦
          expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U l
      let F := fun x i b ↦ (mixedData Ω (ψ x) i b : 𝔸)
      let J := fun (W : LevelField ι n L N K) l ↦ (W l : 𝔸)
      ∀ R ∈ 𝓝 U, ∀ S : LevelField ι n L N K → ℝ, DifferentiableAt ℝ (S ∘ ψ) 0 →
        (IsCriticalConfiguration J S (mixedData Ω) R (mixedData Ω U) U ↔
          (fderiv ℝ F 0).ker ≤ (fderiv ℝ (S ∘ ψ) 0).ker) := by
  obtain ⟨c, hc, H⟩ := exists_hasDerivAt_mixedData (ι := ι) (n := n) hL
  refine ⟨c, hc, ?_⟩
  intro N _ K M ϱ Ω hΩ hϱ U hu ψ F J R hr S hs
  obtain ⟨hF, hker⟩ := H hΩ hϱ U hu
  have hψ : ψ 0 = U := by funext l; simp [ψ, expTracelessPart_zero]
  constructor
  · intro h v hv
    obtain ⟨γ, h0, hγ, he⟩ := (hker v).mp hv
    have hj : DifferentiableAt ℝ (J ∘ ψ) 0 :=
      differentiableAt_coe_expTracelessPart_mul_zero U
    have hc : ContinuousAt ψ 0 := continuousAt_pi.mpr fun l ↦
      IsInducing.subtypeVal.continuousAt_iff.mpr (continuousAt_pi.mp hj.continuousAt l)
    have ht : Tendsto (ψ ∘ γ) (𝓝 0) (𝓝 U) := by
      simpa only [Function.comp_apply, h0, hψ] using (hc.comp_of_eq hγ.continuousAt h0).tendsto
    have hz := h.2.2 (ψ ∘ γ) (by simp only [Function.comp_apply, h0, hψ])
      ((ht.eventually hr).and he)
      (hj.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0.symm).differentiableAt
    exact (hs.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0.symm).unique hz
  · intro h
    obtain ⟨ch, O, hd, h0, ho, hinv⟩ := exists_localInverse_expTracelessPart_mul U
    change ch (J U) = 0 at h0
    have hG : HasFDerivAt F (fderiv ℝ F 0) (ch (J U)) := by rw [h0]; exact hF.hasFDerivAt
    have hf : HasFDerivAt (S ∘ ψ) (fderiv ℝ (S ∘ ψ) 0) (ch (J U)) := by
      rw [h0]
      exact hs.hasFDerivAt
    have hi (W) (hw : J W ∈ O) : ψ (ch (J W)) = W := hinv W hw
    refine isCriticalConfiguration_of_apply_eq_zero (mem_of_mem_nhds hr) rfl hd hG hf ho
      (fun W hw ↦ by rw [Function.comp_apply, hi W hw]) ?_ (fun _ hv ↦ h hv)
    intro W hw _ hw'
    funext i b
    simp only [F, hi W hw, h0, hψ]
    exact congrArg (fun g : Matrix.specialUnitaryGroup n ℂ ↦ (g : 𝔸))
      (congrFun (congrFun hw' i) b)

/-- The linearised mixed constraint suffices for both variations. The curve has the
specified action derivative. At an interior field it stays admissible on both sides.
At a boundary field a negative derivative and a strictly inward step give a better
competitor. The link bounds can vary independently of the plaquette profile. -/
theorem exists_descent_of_linear (hL : 2 ≤ L) :
    ∃ c > 0, ∀ {N : ℕ} [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ → ∀ {k : ℕ}, k ≤ K →
      ∀ ε εl : ℕ → ℝ, (∀ p, ε (plaquetteLayer (Pi.single · 1) k Ω p) ≤ c) →
      let E := LatticeLink (ι → ZMod (towerSize L N K)) ι
      let S := domainWilsonAction (L := L) (N := N) (m := K) (ι := ι) (n := n) Set.univ
      let R := (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L ε εl Ω k Set.univ).preimage
          (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))
      let F := fun (W : LevelField ι n L N K) i b ↦ mixedData (truncatedDomains Ω k) W i b
      ∀ Φ, ∀ U ∈ closure {W ∈ R | F W = Φ},
      let ψ := fun (x : E → Matrix.tracelessSelfAdjoint n) (l : E) ↦
        expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U l
      let P := fun p x ↦ ((plaquetteHolonomy (Pi.single · 1)
        (toUnitaryLevelField (ψ x)) p : unitary 𝔸) : 𝔸) - 1
      let Q := fun l x ↦ plaquetteDivergence (Pi.single · 1) 1 (toUnitaryLevelField (ψ x)) l
      F U = Φ ∧ ∀ v, fderiv ℝ (fun x i b ↦ (F (ψ x) i b : 𝔸)) 0 v = 0 →
      let d := fderiv ℝ (S ∘ ψ) 0 v
      (∃ γ : ℝ → LevelField ι n L N K, γ 0 = U ∧
        (∀ᶠ t in 𝓝 0, F (γ t) = Φ ∧ (U ∈ R → γ t ∈ R)) ∧
        DifferentiableAt ℝ (fun t l ↦ (γ t l : 𝔸)) 0 ∧ HasDerivAt (fun t ↦ S (γ t)) d 0) ∧
      (d < 0 →
        (∀ p, let j := plaquetteLayer (Pi.single · 1) k Ω p
          ‖P p 0‖ = ε j * levelSpacing L j ^ 2 →
          ∃ t > (0 : ℝ), ‖P p 0 + t • fderiv ℝ (P p) 0 v‖ < ε j * levelSpacing L j ^ 2) →
        (∀ l, let j := linkLayer (Pi.single · 1) k Ω l
          ‖Q l 0‖ = εl j * levelSpacing L j ^ 3 →
          ∃ t > (0 : ℝ), ‖Q l 0 + t • fderiv ℝ (Q l) 0 v‖ < εl j * levelSpacing L j ^ 3) →
        ∃ W ∈ R, F W = Φ ∧ S W < S U) := by
  obtain ⟨a, ha, H⟩ := exists_hasDerivAt_mixedData (ι := ι) (n := n) hL
  obtain ⟨b, hb, H'⟩ := exists_mixedData_eq_of_mem_closure (ι := ι) (n := n) hL
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro N _ K M ϱ Ω hΩ hϱ k hk ε εl hε E S R F Φ U hu ψ P Q
  have he := H' hΩ hϱ hk (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1)
    ε εl (fun p ↦ (hε p).trans (min_le_right _ _)) Φ U hu
  have hψ : ψ 0 = U := by funext l; simp [ψ, expTracelessPart_zero]
  have hp (p) : ‖P p 0‖ ≤ ε (plaquetteLayer (Pi.single · 1) k Ω p) *
      levelSpacing L (plaquetteLayer (Pi.single · 1) k Ω p) ^ 2 := by
    unfold P
    rw [hψ]
    exact closure_minimal (by exact fun W h ↦ (h.1.1 p (LatticePlaquette.meets_univ _ _)).le)
      (isClosed_le (continuous_norm_plaquetteHolonomy_sub_one p) continuous_const) hu
  have ht := H (isDomainSequence_truncatedDomains hΩ k) hϱ U fun p ↦ by
    simp only [plaquetteLayer, layer_truncatedDomains hk, layer_truncatedDomains_self]
    have h := hp p
    simp only [P, hψ] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((hε p).trans (min_le_left _ _)) (sq_nonneg _))
  refine ⟨he, ?_⟩
  intro v hv d
  obtain ⟨γ, h0, hγ, hf⟩ := (ht.2 v).mp hv
  have hJ : ContDiffAt ℝ 1 (fun x l ↦ (ψ x l : 𝔸)) 0 :=
    contDiffAt_pi.mpr fun l ↦ (analyticAt_coe_expTracelessPart_mul_apply U l 0).contDiffAt
  have hc : ContinuousAt ψ 0 := continuousAt_pi.mpr fun l ↦
    IsInducing.subtypeVal.continuousAt_iff.mpr (contDiffAt_pi.mp hJ l).continuousAt
  have hT : Continuous (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K)) :=
    continuous_pi fun l ↦ isEmbedding_toUnitary.continuous.comp (continuous_apply l)
  have heq : ∀ᶠ t in 𝓝 0, F (ψ (γ t)) = Φ := hf.mono fun _ h ↦ h.trans he
  have hd : HasDerivAt (fun t ↦ S (ψ (γ t))) d 0 :=
    ((contDiffAt_domainWilsonAction_comp (F := ψ) hJ Set.univ).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0.symm
  constructor
  · refine ⟨ψ ∘ γ, by simp only [Function.comp_apply, h0, hψ], heq.and ?_, ?_, hd⟩
    · by_cases hm : U ∈ R
      · have ho : IsOpen R :=
          (isOpen_domainRegularSet _ (continuous_plaquetteDivergence (Pi.single · 1) 1)
            L ε εl Ω k Set.univ).preimage hT
        have hlim : Tendsto (ψ ∘ γ) (𝓝 0) (𝓝 U) := by
          have h := (hc.comp_of_eq hγ.continuousAt h0).tendsto
          simpa only [Function.comp_apply, h0, hψ] using h
        exact (hlim.eventually (ho.eventually_mem hm)).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ (hm h).elim
    · exact ((hJ.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
        0 hγ h0.symm).differentiableAt
  intro hn hP hQ
  have hI : ContDiffAt ℝ 1 (fun x l ↦ (toUnitaryLevelField (ψ x) l : 𝔸)) 0 := hJ
  obtain ⟨hp', hq'⟩ := contDiffAt_plaquetteDivergence (F := fun x ↦ toUnitaryLevelField (ψ x))
    (Pi.single · 1) hI 1
  have hsmall {f : (E → Matrix.tracelessSelfAdjoint n) → 𝔸} {r : ℝ}
      (h : ContDiffAt ℝ 1 f 0) (hw : ‖f 0‖ ≤ r)
      (hv : ‖f 0‖ = r → ∃ t > (0 : ℝ), ‖f 0 + t • fderiv ℝ f 0 v‖ < r) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖f (γ t)‖ < r := by
    have H := (h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hγ h0.symm
    rcases hw.lt_or_eq with hlt | heq'
    · exact (H.continuousAt.norm.eventually
        (gt_mem_nhds (by simpa only [Function.comp_apply, h0] using hlt))).filter_mono
          nhdsWithin_le_nhds
    obtain ⟨t, ht, ht'⟩ := hv heq'
    simpa only [zero_add, Function.comp_apply] using
      H.hasDerivWithinAt.eventually_norm_lt_of_norm_add_lt
        (by simpa only [Function.comp_apply, h0] using hw) ht
        (by simpa only [Function.comp_apply, h0] using ht')
  have h₁ := Filter.eventually_all.mpr fun p ↦ hsmall (f := P p) (hp' p) (hp p) (hP p)
  have hq (l) : ‖Q l 0‖ ≤ εl (linkLayer (Pi.single · 1) k Ω l) *
      levelSpacing L (linkLayer (Pi.single · 1) k Ω l) ^ 3 := by
    unfold Q
    rw [hψ]
    exact closure_minimal (by exact fun W h ↦ (h.1.2 l (Or.inl trivial)).le)
      (isClosed_le ((continuous_plaquetteDivergence (Pi.single · 1) 1 l).comp hT).norm
        continuous_const) hu
  have h₂ := Filter.eventually_all.mpr fun l ↦ hsmall (f := Q l) (hq' l) (hq l) (hQ l)
  have hlt := hd.hasDerivWithinAt.eventually_mem_interior_of_add_mem (convex_Iio (S U))
    (by simp [closure_Iio, h0, hψ]) zero_lt_one (by simp [isOpen_Iio.interior_eq, h0, hψ, hn])
  obtain ⟨t, h₁, h₂, ht, he⟩ := (h₁.and (h₂.and (hlt.and
    (heq.filter_mono nhdsWithin_le_nhds)))).exists
  exact ⟨ψ (γ t), ⟨fun p _ ↦ h₁ p, fun l _ ↦ h₂ l⟩, he, by
    simpa only [isOpen_Iio.interior_eq, Set.mem_Iio, zero_add] using ht⟩

/-- Off the stationary set any prescribed real first variation can be attained
both in the retained kernel and on a two-sided admissible curve. The threshold
depends only on the plaquette profile, even for nonconstant link bounds. -/
theorem exists_mem_ker_fderiv_of_not_isCriticalConfiguration (hL : 2 ≤ L) :
    ∃ c > 0, ∀ {N : ℕ} [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ → ∀ {k : ℕ}, k ≤ K →
      ∀ ε εl : ℕ → ℝ, (∀ p, ε (plaquetteLayer (Pi.single · 1) k Ω p) ≤ c) →
      let E := LatticeLink (ι → ZMod (towerSize L N K)) ι
      let S := domainWilsonAction (L := L) (N := N) (m := K) (ι := ι) (n := n) Set.univ
      let R := (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L ε εl Ω k Set.univ).preimage
          (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))
      let F := fun (W : LevelField ι n L N K) i b ↦ mixedData (truncatedDomains Ω k) W i b
      ∀ U ∈ R,
      let ψ := fun (x : E → Matrix.tracelessSelfAdjoint n) (l : E) ↦
        expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U l
      let J := fun (W : LevelField ι n L N K) l ↦ (W l : 𝔸)
      ¬ IsCriticalConfiguration J S F Set.univ (F U) U →
      ∀ d : ℝ, (∃ v, fderiv ℝ (fun x i b ↦ (F (ψ x) i b : 𝔸)) 0 v = 0 ∧
        fderiv ℝ (S ∘ ψ) 0 v = d) ∧
        ∃ γ : ℝ → LevelField ι n L N K, γ 0 = U ∧
          (∀ᶠ t in 𝓝 0, γ t ∈ R ∧ F (γ t) = F U) ∧
          DifferentiableAt ℝ (fun t ↦ J (γ t)) 0 ∧ HasDerivAt (fun t ↦ S (γ t)) d 0 := by
  obtain ⟨c, hc, G⟩ := exists_descent_of_linear (ι := ι) (n := n) hL
  obtain ⟨q, hq, Hq⟩ :=
    exists_isCriticalConfiguration_iff_fderiv_mixedData (ι := ι) (n := n) hL
  refine ⟨min c q, lt_min hc hq, ?_⟩
  intro N _ K M ϱ Ω hΩ hs k hk ε εl hε E S R F U hu ψ J hn d
  have hstat := Hq (isDomainSequence_truncatedDomains hΩ k) hs U fun p ↦ by
    simp only [plaquetteLayer, layer_truncatedDomains hk, layer_truncatedDomains_self]
    exact (hu.1 p (LatticePlaquette.meets_univ _ _)).le.trans
      (mul_le_mul_of_nonneg_right ((hε p).trans (min_le_right _ _)) (sq_nonneg _))
  have hJ : ContDiffAt ℝ 1 (fun x l ↦ (ψ x l : 𝔸)) 0 :=
    contDiffAt_pi.mpr fun l ↦ (analyticAt_coe_expTracelessPart_mul_apply U l 0).contDiffAt
  have hne := mt (hstat Set.univ Filter.univ_mem S
    ((contDiffAt_domainWilsonAction_comp (F := ψ) hJ Set.univ).differentiableAt one_ne_zero)).2 hn
  have hex : ∃ w, fderiv ℝ (fun x i b ↦ (F (ψ x) i b : 𝔸)) 0 w = 0 ∧
      fderiv ℝ (S ∘ ψ) 0 w ≠ 0 := by
    by_contra! h
    exact hne fun w hw ↦ h w hw
  obtain ⟨w, hw₀, hw₁⟩ := hex
  let v := (d / fderiv ℝ (S ∘ ψ) 0 w) • w
  have hv : fderiv ℝ (fun x i b ↦ (F (ψ x) i b : 𝔸)) 0 v = 0 := by
    unfold v
    rw [map_smul, hw₀, smul_zero]
  have hv' : fderiv ℝ (S ∘ ψ) 0 v = d := by
    unfold v
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw₁]
  have hlin := G hΩ hs hk ε εl (fun p ↦ (hε p).trans (min_le_left _ _))
  obtain ⟨γ, h0, hγ, hj, hder⟩ := ((hlin (F U) U (subset_closure ⟨hu, rfl⟩)).2 v hv).1
  exact ⟨⟨v, hv, hv'⟩, γ, h0, hγ.mono (fun _ h ↦ ⟨h.2 hu, h.1⟩), hj, hv' ▸ hder⟩

end LatticeGauge.LargeField
