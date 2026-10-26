/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeAverageKernel
public import GibbsMeasure.Model.LatticeGauge.GaugeFixing
public import GibbsMeasure.Model.LatticeGauge.Renormalization

/-!
# The composed contour gauge fixing of the tower

The contour variables `averageFrame o U m x` of depth `m ≤ K` of the tower of averaged fields
(T. Bałaban, CMP 98 (1985), (52)–(53); CMP 99 (1985), (3.19)) transform under a gauge
transformation `u` of the finest torus by the restriction of `u` to the level `K - m` on the left
and by `u(x)⁻¹` on the right (`averageFrame_gaugeTransform`). The restriction of `u` to the level
`i` is `u` at the sites of level `i` embedded in the finest torus by the iterated block centres
(`levelEmbed`, `levelEmbedN`, `levelGauge_eq_comp`, `levelGaugeN_eq`), so for the gauge
transformations equal to `1` on the roots `R_m` (`towerRoots`: the embedded sites of level
`K - m`) the contour variables move by the frame at `x` alone, and the Faddeev–Popov insertion of
`LatticeGauge.integral_prod_smul_eq_integral` applies, composed over the levels
(CMP 109 (1987), (0.13)–(0.16)).

**Measurability.** The block average takes the principal logarithm `cfc Complex.log` of the loops
of the double-contour average; it is continuous on the open gauge-invariant domain of fields
whose loops have spectrum in the slit plane (`continuousOn_torusBlockAverageMap`), with a junk
value off it, and is not known to be measurable on all fields. The averaged fields of the levels
`≥ j` are therefore continuous on the **tower domain** `towerDomain A L N K j`, the fields whose
averaged field of every level `i + 1 > j` is on the domain of the block average; it is open
and gauge invariant (`isOpen_towerDomain_and_continuousOn_levelFieldN`,
`gaugeTransform_mem_towerDomain_iff`), and the contour variables of depth `m` are continuous on
`towerDomain A L N K (K - m)` (`continuousOn_averageFrame`). The gauge fixing is proved on a
domain (`setIntegral_prod_smul_eq_setIntegral`): the contour variables need only agree on the
domain with measurable functions, and the weight is `1` off the domain.

## Main results

* `setIntegral_prod_smul_eq_setIntegral`: **gauge fixing on a gauge-invariant measurable domain**
  `D`: `∫_D (∏_{x ∉ R} f (W x U) / z) • F(U) dν^L = ∫_D F dν^L`, for `W x` covariant on `D` and
  measurable on `D`, `f ≥ 0`, `z = ∫ f dν ≠ 0`, `F` invariant on `D`.
* `levelGaugeN_eq`, `levelGaugeN_eq_one_of_forall_towerRoots`: the restricted gauge
  transformations are `u` at the embedded sites, hence `1` on a level whose sites are roots.
* `setIntegral_prod_averageFrame_smul_eq_setIntegral`: **the composed axial gauge fixing of the
  tower**: for every `m ≤ K`, on the domain of the levels `≥ K - m`,
  `∫ (∏_{x ∉ R_m} f (averageFrame o U m x) / z) • F(U) = ∫ F(U)`, the Faddeev–Popov determinant
  being `1` at every background `U`.

Searched: Mathlib at the pin (`ContinuousOn.measurable_piecewise`, `Nat.decreasingInduction`,
`ContinuousOn.isOpen_inter_preimage`); carrier: `integral_prod_smul_eq_integral`,
`integral_smul_eq_of_integral_comp_eq_one` (`GaugeFixing`, `Integral/Prod`), `averageFrame`,
`averageFrame_gaugeTransform` (`GaugeAverageKernel`), `levelGaugeN_succ`, `levelFieldN_succ`,
`levelFieldN_gaugeTransform` (`TowerLevelBound`), `levelGauge` (`TowerLevelField`),
`torusBlockAverageDomain`, `continuousOn_torusBlockAverageMap`,
`aemeasurable_torusBlockAverageMap` (`Renormalization`).
-/

@[expose] public section

open MeasureTheory Function Set
open scoped ENNReal

namespace LatticeGauge

/-! ### Gauge fixing on a gauge-invariant domain -/

section Domain

variable {Λ S G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [Fintype Λ] [Fintype S] [DecidableEq S] (src tgt : Λ → S)
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Gauge fixing by a normalised function of covariant contour variables on a domain.** Let
`D` be a measurable set of fields invariant under the gauge transformations equal to `1` on the
roots `R`, and let `W x`, for `x ∉ R`, agree on `D` with a measurable function and transform on
`D` by `W x (u • U) = W x U * (u x)⁻¹`. For `f ≥ 0` with `z = ∫ f dν ≠ 0`, inserting
`∏_{x ∉ R} f (W x U) / z` under the integral over `D` of an `F` invariant on `D` does not change
it. No measurability of `W x` off `D` is needed. -/
theorem setIntegral_prod_smul_eq_setIntegral (R : Finset S) {D : Set (Λ → G)}
    (hD : MeasurableSet D)
    (hDu : ∀ u : S → G, (∀ r ∈ R, u r = 1) → ∀ U, gaugeTransform src tgt u U ∈ D ↔ U ∈ D)
    (W : S → (Λ → G) → G) (hWm : ∀ x, ∃ W' : (Λ → G) → G, Measurable W' ∧ EqOn W' (W x) D)
    (hW : ∀ u : S → G, (∀ r ∈ R, u r = 1) → ∀ x ∉ R, ∀ U ∈ D,
      W x (gaugeTransform src tgt u U) = W x U * (u x)⁻¹)
    {f : G → ℝ} (hf : Measurable f) (hf₀ : ∀ g, 0 ≤ f g) (hz : ∫ g, f g ∂ν ≠ 0)
    {F : (Λ → G) → E} (hF : AEStronglyMeasurable F (Measure.pi fun _ : Λ ↦ ν))
    (hFu : ∀ u : S → G, (∀ r ∈ R, u r = 1) → ∀ U ∈ D, F (gaugeTransform src tgt u U) = F U) :
    ∫ U in D, (∏ x ∈ Rᶜ, f (W x U) / ∫ g, f g ∂ν) • F U ∂(Measure.pi fun _ : Λ ↦ ν) =
      ∫ U in D, F U ∂(Measure.pi fun _ : Λ ↦ ν) := by
  classical
  set z := ∫ g, f g ∂ν
  choose W' hW'm hW'D using hWm
  let κ : (S → G) → S → G := fun k s ↦ if s ∈ R then 1 else (k s)⁻¹
  have hκR (k : S → G) : ∀ r ∈ R, κ k r = 1 := fun r hr ↦ ite_eq_left hr
  have hκ (s : S) : Measurable fun k : S → G ↦ κ k s := by
    by_cases hs : s ∈ R
    · simp only [κ, hs, ite_true]; exact measurable_const
    · simp only [κ, hs, ite_false]; exact (measurable_pi_apply s).inv
  have hT : Measurable (uncurry fun (k : S → G) (U : Λ → G) ↦ gaugeTransform src tgt (κ k) U) :=
    measurable_pi_iff.2 fun l ↦ (((hκ _).comp measurable_fst).mul
      ((measurable_pi_apply l).comp measurable_snd)).mul ((hκ _).comp measurable_fst).inv
  -- the weight: the gauge-fixing product on `D`, `1` off `D`
  set g : (Λ → G) → ℝ := D.piecewise (fun U ↦ ∏ x ∈ Rᶜ, f (W' x U) / z) fun _ ↦ 1 with hg
  have hgm : Measurable g :=
    Measurable.piecewise hD (Finset.measurable_prod _ fun x _ ↦ (hf.comp (hW'm x)).div_const z)
      measurable_const
  have hg₀ (U : Λ → G) : 0 ≤ g U := by
    by_cases hU : U ∈ D
    · rw [hg, piecewise_eq_of_mem _ _ _ hU]
      exact Finset.prod_nonneg fun x _ ↦ div_nonneg (hf₀ _) (integral_nonneg hf₀)
    · rw [hg, piecewise_eq_of_notMem _ _ _ hU]
      exact zero_le_one
  have hz₁ (x : S) (U : Λ → G) : ∫ h, f (W x U * h) / z ∂ν = 1 := by
    rw [integral_div, integral_mul_left_eq_self (fun h ↦ f h) (W x U), div_self hz]
  have key := integral_smul_eq_of_integral_comp_eq_one (ν := Measure.pi fun _ : S ↦ ν) hT
    (fun k ↦ measurePreserving_gaugeTransform src tgt ν (κ k)) (hF.indicator hD) hgm hg₀
    (fun k U ↦ by
      by_cases hU : U ∈ D
      · rw [indicator_of_mem ((hDu _ (hκR k) U).2 hU), indicator_of_mem hU,
          hFu _ (hκR k) U hU]
      · rw [indicator_of_notMem (mt (hDu _ (hκR k) U).1 hU), indicator_of_notMem hU])
    (fun U ↦ ?_)
  · rw [← integral_indicator hD, ← integral_indicator hD]
    refine Eq.trans ?_ key
    refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
    by_cases hU : U ∈ D
    · simp only [indicator_of_mem hU, hg, piecewise_eq_of_mem _ _ _ hU]
      congr 1
      exact Finset.prod_congr rfl fun x _ ↦ by rw [hW'D x hU]
    · simp only [indicator_of_notMem hU, smul_zero]
  · by_cases hU : U ∈ D
    · have hTD (k : S → G) : gaugeTransform src tgt (κ k) U ∈ D := (hDu _ (hκR k) U).2 hU
      calc ∫ k, g (gaugeTransform src tgt (κ k) U) ∂(Measure.pi fun _ ↦ ν)
          = ∫ k, ∏ x, (if x ∈ R then 1 else f (W x U * k x) / z) ∂(Measure.pi fun _ ↦ ν) := by
            congr 1; ext k
            rw [hg, piecewise_eq_of_mem _ _ _ (hTD k), ← Finset.prod_mul_prod_compl R,
              Finset.prod_congr rfl (fun x hx ↦ ite_eq_left hx), Finset.prod_const_one, one_mul]
            refine Finset.prod_congr rfl fun x hx ↦ ?_
            have hx' : x ∉ R := Finset.mem_compl.1 hx
            rw [ite_eq_right hx', hW'D x (hTD k), hW _ (hκR k) x hx' U hU,
              show κ k x = (k x)⁻¹ from ite_eq_right hx', inv_inv]
        _ = ∏ x, ∫ h, (if x ∈ R then 1 else f (W x U * h) / z) ∂ν :=
            integral_fintype_prod_eq_prod fun x h ↦ if x ∈ R then 1 else f (W x U * h) / z
        _ = 1 := Finset.prod_eq_one fun x _ ↦ by
            by_cases hx : x ∈ R
            · simp [hx]
            · simp only [hx, ite_false]; exact hz₁ x U
    · have hTD (k : S → G) : gaugeTransform src tgt (κ k) U ∉ D :=
        mt (hDu _ (hκR k) U).1 hU
      simp only [hg, piecewise_eq_of_notMem _ _ _ (hTD _), integral_const, probReal_univ,
        one_smul]

end Domain

/-! ### The sites of the levels in the finest torus -/

section Embed

variable {ι : Type*} {L N : ℕ}

variable (L N) in
/-- **The embedding of the sites of level `j` in the torus of level `k`**: the iterated block
centres `torusBlockCenter`. -/
def levelEmbed : (k : ℕ) → (j : Fin (k + 1)) → (ι → ZMod (towerSize L N j)) →
    ι → ZMod (towerSize L N k)
  | 0, j => Fin.lastCases (motive := fun j : Fin 1 ↦
      (ι → ZMod (towerSize L N j)) → ι → ZMod (towerSize L N 0)) id (fun i ↦ i.elim0) j
  | k + 1, j => Fin.lastCases (motive := fun j : Fin (k + 2) ↦
      (ι → ZMod (towerSize L N j)) → ι → ZMod (towerSize L N (k + 1))) id
      (fun i ↦ torusBlockCenter L (towerSize L N k) ∘ levelEmbed k i) j

/-- **The restricted gauge transformations are the gauge transformation at the embedded
sites.** -/
theorem levelGauge_eq_comp {A : Type*} [CStarAlgebra A] (k : ℕ)
    (u : (ι → ZMod (towerSize L N k)) → unitary A) (j : Fin (k + 1)) :
    levelGauge A L N k u j = u ∘ levelEmbed L N k j := by
  induction k with
  | zero =>
    refine Fin.lastCases ?_ (fun i ↦ i.elim0) j
    simp only [levelGauge, levelEmbed, Fin.lastCases_last]
    rfl
  | succ k ih =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [levelGauge, levelEmbed, Fin.lastCases_last]
      rfl
    · simp only [levelGauge, levelEmbed, Fin.lastCases_castSucc]
      rw [ih]
      rfl

variable (L N) in
/-- The embedding of the sites of level `i ≤ K` in the finest torus `(ℤ/L^K N)^ι` (`0` above
`K`). -/
def levelEmbedN (K i : ℕ) (z : ι → ZMod (towerSize L N i)) : ι → ZMod (towerSize L N K) :=
  if h : i < K + 1 then levelEmbed L N K ⟨i, h⟩ z else 0

/-- **The restricted gauge transformation of level `i ≤ K` is `u` at the embedded sites.** -/
theorem levelGaugeN_eq {A : Type*} [CStarAlgebra A] {K : ℕ}
    (u : (ι → ZMod (towerSize L N K)) → unitary A) {i : ℕ} (hi : i ≤ K)
    (z : ι → ZMod (towerSize L N i)) : levelGaugeN A L N K u i z = u (levelEmbedN L N K i z) := by
  rw [levelGaugeN, levelEmbedN, dite_eq_left (by omega), dite_eq_left (by omega),
    levelGauge_eq_comp]
  rfl

variable [Fintype ι] [DecidableEq ι] [NeZero L] [NeZero N]

variable (L N) in
/-- **The roots of depth `m`**: the sites of level `K - m` embedded in the finest torus. -/
noncomputable def towerRoots (K m : ℕ) : Finset (ι → ZMod (towerSize L N K)) :=
  Finset.univ.image (levelEmbedN L N K (K - m))

/-- A gauge transformation equal to `1` on the roots of depth `m` restricts to `1` on the
level `K - m`. -/
theorem levelGaugeN_eq_one_of_forall_towerRoots {A : Type*} [CStarAlgebra A] {K m : ℕ}
    {u : (ι → ZMod (towerSize L N K)) → unitary A} (hm : m ≤ K)
    (hu : ∀ r ∈ towerRoots L N K m, u r = 1) (z : ι → ZMod (towerSize L N (K - m))) :
    levelGaugeN A L N K u (K - m) z = 1 := by
  rw [levelGaugeN_eq u (by omega) z]
  exact hu _ (Finset.mem_image_of_mem _ (Finset.mem_univ z))

end Embed

/-! ### The domain of the averages of the tower -/

section TowerDomain

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K : ℕ}

variable (A L N K) in
/-- **The domain of the averages of the levels `≥ j`**: the fields of the finest torus for which
the field of every level `i + 1 > j` is on the domain of the block average
(`torusBlockAverageDomain`), so that the averaged fields of the levels `≥ j` are continuous. -/
def towerDomain (j : ℕ) : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) :=
  {U | ∀ i, j ≤ i → i < K →
    levelFieldN A L N K U (i + 1) ∈ torusBlockAverageDomain L (towerSize L N i)}

theorem towerDomain_mono {j j' : ℕ} (h : j ≤ j') :
    towerDomain (ι := ι) A L N K j ⊆ towerDomain A L N K j' :=
  fun _ hU i hi hiK ↦ hU i (h.trans hi) hiK

theorem towerDomain_eq_inter {j : ℕ} (hj : j < K) :
    towerDomain (ι := ι) A L N K j = towerDomain A L N K (j + 1) ∩
      {U | levelFieldN A L N K U (j + 1) ∈ torusBlockAverageDomain L (towerSize L N j)} := by
  ext U
  simp only [towerDomain, mem_inter_iff, mem_ofPred_eq]
  constructor
  · exact fun h ↦ ⟨fun i hi hiK ↦ h i (by omega) hiK, h j le_rfl hj⟩
  · rintro ⟨h, hj'⟩ i hi hiK
    rcases eq_or_lt_of_le hi with rfl | hi'
    · exact hj'
    · exact h i hi' hiK

variable [NeZero L] [NeZero N]

/-- **The tower domain is open and the averaged fields are continuous on it**: for `j ≤ K`, the
domain of the levels `≥ j` is open and the field of level `j` is a continuous function of the
finest field on it. -/
theorem isOpen_towerDomain_and_continuousOn_levelFieldN {j : ℕ} (hj : j ≤ K) :
    IsOpen (towerDomain (ι := ι) A L N K j) ∧
      ContinuousOn (fun U ↦ levelFieldN A L N K U j) (towerDomain (ι := ι) A L N K j) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    have hU : towerDomain (ι := ι) A L N K K = univ :=
      eq_univ_of_forall fun _ i hi hiK ↦ absurd hiK (by omega)
    refine ⟨hU ▸ isOpen_univ, ?_⟩
    simp only [levelFieldN_self]
    exact continuousOn_id
  | of_succ j hj ih =>
    obtain ⟨hO, hc⟩ := ih
    have hD := towerDomain_eq_inter (ι := ι) (A := A) (L := L) (N := N) hj
    refine ⟨hD ▸ hc.isOpen_inter_preimage hO isOpen_torusBlockAverageDomain, ?_⟩
    have e : (fun U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A ↦
        levelFieldN A L N K U j) = fun U ↦
          torusBlockAverageMap L (towerSize L N j) (levelFieldN A L N K U (j + 1)) :=
      funext fun U ↦ levelFieldN_succ U hj
    rw [e]
    refine continuousOn_torusBlockAverageMap.comp (hc.mono (towerDomain_mono (by omega)))
      fun U hU ↦ ?_
    rw [hD] at hU
    exact hU.2

theorem isOpen_towerDomain {j : ℕ} (hj : j ≤ K) : IsOpen (towerDomain (ι := ι) A L N K j) :=
  (isOpen_towerDomain_and_continuousOn_levelFieldN hj).1

/-- **The tower domain is gauge invariant.** -/
theorem gaugeTransform_mem_towerDomain_iff (j : ℕ) (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈
      towerDomain A L N K j ↔ U ∈ towerDomain A L N K j := by
  have h (i : ℕ) (hi : i < K) :
      levelFieldN A L N K (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          u U) (i + 1) ∈ torusBlockAverageDomain L (towerSize L N i) ↔
        levelFieldN A L N K U (i + 1) ∈ torusBlockAverageDomain L (towerSize L N i) := by
    rw [levelFieldN_gaugeTransform u U (by omega)]
    exact gaugeTransform_mem_torusBlockAverageDomain_iff _ _
  simp only [towerDomain, mem_ofPred_eq]
  exact forall_congr' fun i ↦ forall_congr' fun hi ↦ forall_congr' fun hiK ↦ h i hiK

/-- **The contour variable of depth `m` is continuous on the domain of the levels `≥ K - m`.** -/
theorem continuousOn_averageFrame (o : List ι) {m : ℕ} (hm : m ≤ K)
    (x : ι → ZMod (towerSize L N K)) :
    ContinuousOn (fun U ↦ averageFrame A L N K o U m x) (towerDomain A L N K (K - m)) := by
  induction m with
  | zero => exact continuousOn_const
  | succ m ih =>
    have hlev := (isOpen_towerDomain_and_continuousOn_levelFieldN
      (ι := ι) (A := A) (L := L) (N := N) (K := K) (j := K - (m + 1) + 1) (by omega)).2
    have hstep : ContinuousOn (fun U ↦ averageStep A L N K o U (K - (m + 1)) x)
        (towerDomain A L N K (K - (m + 1))) :=
      (continuous_pathHolonomy _ _).comp_continuousOn
        (hlev.mono (towerDomain_mono (by omega)))
    exact hstep.mul ((ih (by omega)).mono (towerDomain_mono (by omega)))

end TowerDomain

/-! ### The composed contour gauge fixing -/

section GaugeFixing

variable {ι A E : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K : ℕ}
  [NeZero L] [NeZero N] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The composed contour gauge fixing of the tower** (CMP 109 (0.13)–(0.16), composed over the
levels): on the domain of the block averages of the levels `≥ K - m`, for the contour variables
`averageFrame` of depth `m ≤ K`, the roots `R_m` the sites of level `K - m`, a gauge-fixing
function `f ≥ 0` with `z = ∫ f dν ≠ 0` and an `F` invariant under the gauge transformations equal
to `1` on `R_m`,
`∫_D (∏_{x ∉ R_m} f (W_m(U, x)) / z) F(U) dν^links = ∫_D F dν^links`: the Faddeev–Popov
determinant is `1` at every background. -/
theorem setIntegral_prod_averageFrame_smul_eq_setIntegral (o : List ι) (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {m : ℕ} (hm : m ≤ K) (ν : Measure (unitary A)) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] {f : unitary A → ℝ} (hf : Measurable f)
    (hf₀ : ∀ g, 0 ≤ f g) (hz : ∫ g, f g ∂ν ≠ 0)
    {F : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → E}
    (hF : AEStronglyMeasurable F (Measure.pi fun _ ↦ ν))
    (hFu : ∀ u : (ι → ZMod (towerSize L N K)) → unitary A, (∀ r ∈ towerRoots L N K m, u r = 1) →
      ∀ U ∈ towerDomain A L N K (K - m),
        F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = F U) :
    ∫ U in towerDomain A L N K (K - m), (∏ x ∈ (towerRoots L N K m)ᶜ,
        f (averageFrame A L N K o U m x) / ∫ g, f g ∂ν) • F U ∂(Measure.pi fun _ ↦ ν) =
      ∫ U in towerDomain A L N K (K - m), F U ∂(Measure.pi fun _ ↦ ν) := by
  classical
  have hD : MeasurableSet (towerDomain (ι := ι) A L N K (K - m)) :=
    (isOpen_towerDomain (by omega)).measurableSet
  refine setIntegral_prod_smul_eq_setIntegral LatticeLink.site
    (LatticeLink.target (Pi.single · 1)) ν (towerRoots L N K m) hD
    (fun u _ U ↦ gaugeTransform_mem_towerDomain_iff _ u U)
    (fun x U ↦ averageFrame A L N K o U m x) (fun x ↦ ?_) (fun u hu x _ U _ ↦ ?_) hf hf₀ hz hF
    hFu
  · exact ⟨(towerDomain A L N K (K - m)).piecewise (fun U ↦ averageFrame A L N K o U m x)
      fun _ ↦ 1, (continuousOn_averageFrame o hm x).measurable_piecewise continuousOn_const hD,
      fun U hU ↦ piecewise_eq_of_mem _ _ _ hU⟩
  · rw [averageFrame_gaugeTransform o ho ho' u U hm x,
      levelGaugeN_eq_one_of_forall_towerRoots hm hu, one_mul]

/-- **The composed contour gauge fixing of the tower for observables supported on the domain**
(for instance carrying the small-field cutoff of every level): if `F` vanishes off the domain of
the levels `≥ K - m`, then `∫ (∏_{x ∉ R_m} f (W_m(U, x)) / z) F(U) dν^links = ∫ F dν^links`. -/
theorem integral_prod_averageFrame_smul_eq_integral (o : List ι) (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {m : ℕ} (hm : m ≤ K) (ν : Measure (unitary A)) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] {f : unitary A → ℝ} (hf : Measurable f)
    (hf₀ : ∀ g, 0 ≤ f g) (hz : ∫ g, f g ∂ν ≠ 0)
    {F : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → E}
    (hF : AEStronglyMeasurable F (Measure.pi fun _ ↦ ν))
    (hFD : ∀ U ∉ towerDomain A L N K (K - m), F U = 0)
    (hFu : ∀ u : (ι → ZMod (towerSize L N K)) → unitary A, (∀ r ∈ towerRoots L N K m, u r = 1) →
      ∀ U ∈ towerDomain A L N K (K - m),
        F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = F U) :
    ∫ U, (∏ x ∈ (towerRoots L N K m)ᶜ, f (averageFrame A L N K o U m x) / ∫ g, f g ∂ν) • F U
        ∂(Measure.pi fun _ ↦ ν) = ∫ U, F U ∂(Measure.pi fun _ ↦ ν) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun U hU ↦ by rw [hFD U hU, smul_zero],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hFD]
  exact setIntegral_prod_averageFrame_smul_eq_setIntegral o ho ho' hm ν hf hf₀ hz hF hFu

end GaugeFixing

end LatticeGauge
