/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauAPriori
public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChartCovariant
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerLiftGradient
public import GibbsMeasure.Model.LatticeGauge.NewAverageNormaliser
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionAverage
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSupMono
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplex
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbitDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCritical
public import GibbsMeasure.Model.LatticeGauge.TowerGaugeFixing

/-!
# The steps of the induction on the depth

T. Bałaban, CMP 99 (1985), 75, Theorem 4, the induction (1.61)–(1.64): the pieces of one step
of the induction that are read off the carrier objects. The configuration norm of the tower of
depth `j` is the covariant jet norm at the weights `L^{j(l)}`, `L^{2 j(l)}` of the domains
truncated after `j` steps.

## Main results

* `exists_twistField_eq_and_normaliser_zero`,
  `exists_gaugeTransform_twistField_and_normaliser_zero`: the base case `k = 0`.
* `norm_ofFun_covariantGradScaling_truncatedDomains_succ_le`: the weight change
  `X^{(j+1)}(A) ≤ L² X^{(j)}(A)`.
* `exists_norm_stepNewGauge_le_of_relative_eq_exp`: the bound of `r₀ = -θ` from (5.4).
* `mul_towerNewNormalizer_eq_expUnitary_of_mul_eq_one`,
  `mul_inv_mul_towerNewNormalizer_gaugeTransform_eq_one_iff`: (NC) for `(v₁ u', W')` read through
  the normaliser quotient.
* `levelGaugeN_mul_towerNewNormalizer_eq_one_of_towerLift`: (F4) in the form read by (F5).
* `le_aPrioriBound_of_le_absorbed`: the absorbed a priori bound in the form read by the induction.
* `norm_curlAdjointCurl_le_of_norm_ofFun_covariantGradScaling_le`,
  `norm_ofFun_covariantGradScaling_linkLayer_le_of_layerScale`: (1.55) from the configuration
  norm, and the comparison of the site and link weights.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

/-- **One more step raises the layer by at most one**: if `Ω (j + 1) ⊆ Ω j`, the layer of a site
for the domains truncated after `j + 1` steps is at most one more than after `j` steps. -/
theorem layer_truncatedDomains_succ_le {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K j : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : Ω (j + 1) ⊆ Ω j)
    (x : ι → ZMod (towerSize L N K)) :
    Multiscale.layer (j + 1) (truncatedDomains Ω (j + 1)) x ≤
      Multiscale.layer j (truncatedDomains Ω j) x + 1 := by
  obtain ⟨m, hm⟩ : ∃ m, Multiscale.layer (j + 1) (truncatedDomains Ω (j + 1)) x = m := ⟨_, rfl⟩
  rw [hm]
  have hmj : m ≤ j + 1 := hm ▸ Nat.findGreatest_le _
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · omega
  have hx : x ∈ truncatedDomains Ω (j + 1) m := Nat.findGreatest_of_ne_zero hm hpos.ne'
  have hx' : x ∈ Ω m := by simpa [truncatedDomains, hmj] using hx
  by_cases hmj' : m ≤ j
  · have hy : x ∈ truncatedDomains Ω j m := by simpa [truncatedDomains, hmj'] using hx'
    have := Nat.le_findGreatest (P := fun i ↦ x ∈ truncatedDomains Ω j i) hmj' hy
    exact this.trans (Nat.le_succ _)
  · have hmeq : m = j + 1 := by omega
    have hx2 : x ∈ Ω (j + 1) := hmeq ▸ hx'
    have hy : x ∈ truncatedDomains Ω j j := by simpa [truncatedDomains] using hΩ hx2
    have := Nat.le_findGreatest (P := fun i ↦ x ∈ truncatedDomains Ω j i) le_rfl hy
    rw [hmeq]
    exact Nat.succ_le_succ this

/-- info:
'LatticeGauge.LargeField.layer_truncatedDomains_succ_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms layer_truncatedDomains_succ_le

/-- **One more step raises the layer of a link by at most one** (`layer_truncatedDomains_succ_le`
at both end points). -/
theorem linkLayer_truncatedDomains_succ_le {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K j : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : Ω (j + 1) ⊆ Ω j)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) (j + 1)
        (truncatedDomains Ω (j + 1)) l ≤
      linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) j
        (truncatedDomains Ω j) l + 1 := by
  have h1 := layer_truncatedDomains_succ_le hΩ l.site
  have h2 := layer_truncatedDomains_succ_le hΩ (l.site + Pi.single l.dir 1)
  simp only [linkLayer]
  omega

/-- info:
'LatticeGauge.LargeField.linkLayer_truncatedDomains_succ_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linkLayer_truncatedDomains_succ_le

/-- **The weight change of one step** (T. Bałaban, CMP 99 (1985), 75, p. 90:
`X^{(k)}(A₁) ≤ L² X^{(k-1)}(A₁)`), for the domains truncated after `j + 1` and `j` steps. -/
theorem norm_ofFun_covariantGradScaling_truncatedDomains_succ_le {ι : Type*} [Fintype ι]
    [LinearOrder ι] {A : Type*} [CStarAlgebra A] {L N K j : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : Ω (j + 1) ⊆ Ω j)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    ‖ScaledSup.ofFun (covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
        (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) (j + 1)
          (truncatedDomains Ω (j + 1)) l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
          (j + 1) (truncatedDomains Ω (j + 1)) d.1) ^ 2) (fun _ ↦ sq_nonneg _)) Y‖ ≤
      (L : ℝ) ^ 2 * ‖ScaledSup.ofFun (covariantGradScaling
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
        (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) j
          (truncatedDomains Ω j) l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) j
          (truncatedDomains Ω j) d.1) ^ 2) (fun _ ↦ sq_nonneg _)) Y‖ := by
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (NeZero.pos L)
  have hw : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) (j + 1)
          (truncatedDomains Ω (j + 1)) l ≤
        L * (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) j
          (truncatedDomains Ω j) l := fun l ↦ by
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ hL1 (linkLayer_truncatedDomains_succ_le hΩ l)
  refine ScaledSup.norm_ofFun_le_mul_of_weight_le (𝕜 := ℂ) (V := A)
    (ι := LatticeLink (ι → ZMod (towerSize L N K)) ι)
    (κ := LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) (c := (L : ℝ) ^ 2) ?_ (by positivity)
    (fun l ↦ ?_) (fun d ↦ ?_) Y
  · rfl
  · exact (hw l).trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
  · exact (pow_le_pow_left₀ (by positivity) (hw d.1) 2).trans_eq (mul_pow _ _ _)

/-- info:
'LatticeGauge.LargeField.norm_ofFun_covariantGradScaling_truncatedDomains_succ_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_ofFun_covariantGradScaling_truncatedDomains_succ_le

/-- **(1.55) from the configuration norm** (T. Bałaban, CMP 99 (1985), 75, (1.55), in the norm
(43) of CMP 102 (1985), 277): with `ℓ ‖Y‖ ≤ α₂` and jet norm `≤ X` at derivative weights `≥ ℓ²`,
`|D⋆D Y| ≤ (2 α₀ + d L³ (36 α₂ X + 50 α₂³ + 10 α₂ α₀)) ℓ⁻³`. -/
theorem norm_curlAdjointCurl_le_of_norm_ofFun_covariantGradScaling_le {ι : Type*} [Fintype ι]
    [LinearOrder ι] {n L k : ℕ} [NeZero n] (hL : 1 ≤ L) {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ) {A : Type*} [CStarAlgebra A]
    (U₀ : LatticeLink (ι → ZMod n) ι → unitary A) (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A)
    {w : LatticeLink (ι → ZMod n) ι → ℝ} (hw : ∀ l, 0 < w l)
    {w' : LatticeLink (ι → ZMod n) ι × ι → ℝ} (hw' : ∀ d, 0 ≤ w' d)
    (hwℓ' : ∀ d, layerScale L k Ω d.1.site ^ 2 ≤ w' d)
    {α₀ α₂ X : ℝ} (hα₀ : 0 ≤ α₀) (hα₂ : 0 ≤ α₂) (hX : 0 ≤ X)
    (hU₀ : U₀ ∈ domainRegularSet (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
      (plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) L (fun _ ↦ α₀)
        (fun _ ↦ α₀) Ω k Set.univ)
    (hW : twistField U₀ Y ∈ domainRegularSet (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
      (plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) L (fun _ ↦ α₀)
        (fun _ ↦ α₀) Ω k Set.univ)
    (hY : ∀ l, layerScale L k Ω l.site * ‖(Y l : A)‖ ≤ α₂)
    (hXY : ‖ScaledSup.ofFun (covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) U₀ w hw
      w' hw') (fun l ↦ (Y l : A))‖ ≤ X) (l : LatticeLink (ι → ZMod n) ι) :
    ‖curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) U₀ 1 (fun l ↦ (Y l : A)) l‖ ≤
      (2 * α₀ + Fintype.card ι * (L : ℝ) ^ 3 * (36 * α₂ * X + 50 * α₂ ^ 3 + 10 * α₂ * α₀)) *
        (layerScale L k Ω l.site ^ 3)⁻¹ := by
  have hL0 : 0 < L := hL
  refine Multiscale.norm_curlAdjointCurl_le_of_mem_domainRegularSet ι hL hΩ hsep hϱ A U₀ Y hα₀
    hα₂ hX hU₀ hW (fun l ↦ ?_) (fun ν l ↦ ?_) l
  · have hℓ := Multiscale.layerScale_pos (k := k) (Ω := Ω) hL0 l.site
    rw [le_mul_inv_iff₀ hℓ, mul_comm]
    exact hY l
  · have hℓ := pow_pos (Multiscale.layerScale_pos (k := k) (Ω := Ω) hL0 l.site) 2
    have hd := derWeight_mul_norm_le_covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
      U₀ hw hw' (fun l ↦ (Y l : A)) l ν
    have hg : covariantGrad (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 U₀
        (fun l ↦ (Y l : A)) ν l =
        unitaryConj (U₀ ⟨l.site, ν⟩) ((Y ⟨l.site + Pi.single ν 1, l.dir⟩ : A)) - (Y l : A) := by
      rw [covariantGrad_apply, inv_one, one_smul, unitaryConj_apply]
    rw [hg, le_mul_inv_iff₀ hℓ, mul_comm]
    exact ((mul_le_mul_of_nonneg_right (hwℓ' (l, ν)) (norm_nonneg _)).trans hd).trans hXY

/-- info:
'LatticeGauge.LargeField.norm_curlAdjointCurl_le_of_norm_ofFun_covariantGradScaling_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_curlAdjointCurl_le_of_norm_ofFun_covariantGradScaling_le

/-- **The configuration norm from the layer-scaled bounds** (CMP 102 (1985), 277, (43)): if
`ℓ ‖Y‖ ≤ X` and `ℓ² ‖∇_ν Y‖ ≤ X`, the jet norm at the weights `L^{j(l)}`, `L^{2 j(l)}` is at
most `L² X`. -/
theorem norm_ofFun_covariantGradScaling_linkLayer_le_of_layerScale {ι : Type*} [Fintype ι]
    [LinearOrder ι] {n L k : ℕ} [NeZero n] [NeZero L] {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hϱ : 1 ≤ ϱ) {A : Type*} [CStarAlgebra A] (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Y : LatticeLink (ι → ZMod n) ι → A) {X : ℝ} (hX : 0 ≤ X)
    (hY : ∀ l, layerScale L k Ω l.site * ‖Y l‖ ≤ X)
    (hg : ∀ (l : LatticeLink (ι → ZMod n) ι) (ν : ι), layerScale L k Ω l.site ^ 2 *
      ‖unitaryConj (W ⟨l.site, ν⟩) (Y ⟨l.site + Pi.single ν 1, l.dir⟩) - Y l‖ ≤ X) :
    ‖ScaledSup.ofFun (covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) W
        (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) k Ω l)
        (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) k Ω d.1) ^ 2)
        (fun _ ↦ sq_nonneg _)) Y‖ ≤ (L : ℝ) ^ 2 * X := by
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (NeZero.pos L)
  rw [ScaledSup.norm_le_iff (by positivity)]
  refine ⟨fun l ↦ ?_, fun d ↦ ?_⟩
  · have h := Multiscale.pow_linkLayer_le_mul_layerScale hgeom hsep hϱ l
    change (L : ℝ) ^ linkLayer _ k Ω l * ‖Y l‖ ≤ _
    calc _ ≤ L * layerScale L k Ω l.site * ‖Y l‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = L * (layerScale L k Ω l.site * ‖Y l‖) := mul_assoc _ _ _
      _ ≤ L * X := mul_le_mul_of_nonneg_left (hY l) (by positivity)
      _ ≤ L ^ 2 * X := mul_le_mul_of_nonneg_right (by nlinarith) hX
  · have h := pow_le_pow_left₀ (by positivity)
      (Multiscale.pow_linkLayer_le_mul_layerScale hgeom hsep hϱ d.1) 2
    change ((L : ℝ) ^ linkLayer _ k Ω d.1) ^ 2 * ‖unitaryConj (W ⟨d.1.site, d.2⟩)
      (Y ⟨d.1.site + Pi.single d.2 1, d.1.dir⟩) - Y d.1‖ ≤ _
    calc _ ≤ (L * layerScale L k Ω d.1.site) ^ 2 * ‖unitaryConj (W ⟨d.1.site, d.2⟩)
          (Y ⟨d.1.site + Pi.single d.2 1, d.1.dir⟩) - Y d.1‖ :=
          mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = L ^ 2 * (layerScale L k Ω d.1.site ^ 2 * ‖unitaryConj (W ⟨d.1.site, d.2⟩)
          (Y ⟨d.1.site + Pi.single d.2 1, d.1.dir⟩) - Y d.1‖) := by ring
      _ ≤ L ^ 2 * X := mul_le_mul_of_nonneg_left (hg d.1 d.2) (by positivity)

/-- info:
'LatticeGauge.LargeField.norm_ofFun_covariantGradScaling_linkLayer_le_of_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_ofFun_covariantGradScaling_linkLayer_le_of_layerScale

/-- **At depth `0` the sets `Λ_j` lie on the finest level**: a site of `levelSites` of the domains
truncated after `0` steps lies on the level `K`. -/
theorem eq_of_mem_levelSites_truncatedDomains_zero {ι : Type*} [Fintype ι] [LinearOrder ι]
    {L N K i : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hi : i ≤ K)
    {z : ι → ZMod (towerSize L N i)} (hz : z ∈ levelSites L N K (truncatedDomains Ω 0) i) :
    i = K := by
  obtain ⟨x, hx, -⟩ := Finset.mem_image.1 hz
  have hl := (Finset.mem_filter.1 hx).2
  have h0 : Multiscale.layer K (truncatedDomains Ω 0) x = 0 :=
    Nat.findGreatest_eq_zero_iff.2 fun m hm _ hxm ↦ by
      simp [truncatedDomains, Nat.pos_iff_ne_zero.1 hm] at hxm
  omega

/-- info:
'LatticeGauge.LargeField.eq_of_mem_levelSites_truncatedDomains_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eq_of_mem_levelSites_truncatedDomains_zero

/-- **At depth `0` the normaliser is `1` on the sets `Λ_j`** (T. Bałaban, CMP 99 (1985), 75,
p. 90, the case `k = 0`: `a⁰ = 1`): the condition (NC) of depth `0` holds with `v = 1` for every
field. -/
theorem towerNewNormalizer_eq_one_of_mem_levelSites_truncatedDomains_zero {ι A : Type*}
    [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K i : ℕ}
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U₀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hi : i ≤ K)
    {z : ι → ZMod (towerSize L N i)} (hz : z ∈ levelSites L N K (truncatedDomains Ω 0) i) :
    towerNewNormalizer F U₀ W i z = 1 := by
  obtain rfl := eq_of_mem_levelSites_truncatedDomains_zero hi hz
  exact congrFun (towerNewNormalizer_of_le F U₀ W le_rfl) z

/-- info:
'LatticeGauge.LargeField.towerNewNormalizer_eq_one_of_mem_levelSites_truncatedDomains_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms towerNewNormalizer_eq_one_of_mem_levelSites_truncatedDomains_zero

/-- **The chart of depth `0`** (T. Bałaban, CMP 99 (1985), 75, p. 90, the case `k = 0`:
`A := (1/i) log (U U₀⁻¹)`): a field within distance `2` of `U₀` on every link is `e^{iY} U₀` with
`Y(l) = arg (U(l) U₀(l)⋆)`, and `‖Y(l)‖ ≤ (π/2) ‖U(l) - U₀(l)‖`. -/
theorem twistField_argSelfAdjoint_mul_star_eq_and_norm_le {X ι A : Type*} [CStarAlgebra A]
    (U₀ U : LatticeLink X ι → unitary A) (hU : ∀ l, ‖(U l : A) - U₀ l‖ < 2) :
    twistField U₀ (fun l ↦ Unitary.argSelfAdjoint (U l * star (U₀ l))) = U ∧
      ∀ l, ‖(Unitary.argSelfAdjoint (U l * star (U₀ l)) : A)‖ ≤
        Real.pi / 2 * ‖(U l : A) - U₀ l‖ := by
  refine ⟨funext fun l ↦ ?_, fun l ↦ ?_⟩
  · change selfAdjoint.expUnitary (Unitary.argSelfAdjoint (U l * star (U₀ l))) * U₀ l = U l
    rw [Unitary.expUnitary_eq_mul_inv _ _ (hU l), mul_assoc, Unitary.star_mul_self, mul_one]
  · have h := Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one (U l * star (U₀ l))
    rw [← Unitary.norm_sub_eq] at h
    exact h

/-- info:
'LatticeGauge.LargeField.twistField_argSelfAdjoint_mul_star_eq_and_norm_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twistField_argSelfAdjoint_mul_star_eq_and_norm_le

/-- **The configuration norm of depth `0`** (CMP 99 (1985), 75, p. 90: `ℓ = 1`,
`|∇A| ≤ 2 sup |A|`): `‖Y(l)‖ ≤ b` on every link gives jet norm at most `2 b`. -/
theorem norm_ofFun_covariantGradScaling_truncatedDomains_zero_le {ι : Type*} [Fintype ι]
    [LinearOrder ι] {A : Type*} [CStarAlgebra A] {L N K : ℕ} [NeZero L] [NeZero N]
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ l, ‖Y l‖ ≤ b) :
    ‖ScaledSup.ofFun (covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
        (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 0
          (truncatedDomains Ω 0) l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 0
          (truncatedDomains Ω 0) d.1) ^ 2) (fun _ ↦ sq_nonneg _)) Y‖ ≤ 2 * b := by
  have h0 : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 0
        (truncatedDomains Ω 0) l = 0 := fun l ↦ by
    simp [linkLayer, Multiscale.layer]
  rw [ScaledSup.norm_le_iff (by positivity)]
  refine ⟨fun l ↦ ?_, fun d ↦ ?_⟩
  · change (L : ℝ) ^ linkLayer _ 0 (truncatedDomains Ω 0) l * ‖Y l‖ ≤ _
    rw [h0, pow_zero, one_mul]
    linarith only [hb l, hb0]
  · change ((L : ℝ) ^ linkLayer _ 0 (truncatedDomains Ω 0) d.1) ^ 2 *
      ‖unitaryConj (W ⟨d.1.site, d.2⟩) (Y ⟨d.1.site + Pi.single d.2 1, d.1.dir⟩) - Y d.1‖ ≤ _
    rw [h0, pow_zero, one_pow, one_mul]
    calc _ ≤ ‖unitaryConj (W ⟨d.1.site, d.2⟩) (Y ⟨d.1.site + Pi.single d.2 1, d.1.dir⟩)‖ +
          ‖Y d.1‖ := norm_sub_le _ _
      _ ≤ 2 * b := by
          rw [norm_unitaryConj_apply]
          linarith only [hb ⟨d.1.site + Pi.single d.2 1, d.1.dir⟩, hb d.1]

/-- info:
'LatticeGauge.LargeField.norm_ofFun_covariantGradScaling_truncatedDomains_zero_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_ofFun_covariantGradScaling_truncatedDomains_zero_le

/-- **The step correction from relative contour variables near `1`** (CMP 98 (1985), (105)):
if every `V(Γ) V₀(Γ)⁻¹` of the block of `z` is `exp t`, `‖t‖ ≤ s < ρ`, then `‖θ(z)‖ ≤ s`. -/
theorem exists_norm_stepNewGauge_le_of_relative_eq_exp {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Type*) [CStarAlgebra A] :
    ∃ ρ > (0 : ℝ), ∀ {F : (ι → ℤ) → Finset (List (ι × Bool))} {L M : ℕ} [NeZero L],
      IsContourChoice F → ∀ (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
      (z : ι → ZMod M) {s : ℝ}, s < ρ →
      (∀ q ∈ blockOffsets L, ∀ Γ ∈ F q, ∃ t : A,
        ((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
          (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) =
            NormedSpace.exp t ∧ ‖t‖ ≤ s) →
      ‖(stepNewGauge F L M V₀ V z : A)‖ ≤ s := by
  obtain ⟨ρ₁, hρ₁, -, hlog⟩ := exists_ball_localLog_unitary A
  have hc := (NormedSpace.hasStrictFDerivAt_exp_zero_refl ℂ A).continuousAt
  have h1 : ∀ᶠ x in nhds (0 : A), ‖NormedSpace.exp x - 1‖ < ρ₁ := by
    filter_upwards [hc.eventually (Metric.ball_mem_nhds (NormedSpace.exp (0 : A)) hρ₁)]
      with x hx
    rwa [dist_eq_norm, NormedSpace.exp_zero] at hx
  obtain ⟨ρ, hρ, hball⟩ :=
    Metric.eventually_nhds_iff.1 (((NormedSpace.localLog_spec ℂ A).2.2.2.1).and h1)
  refine ⟨ρ, hρ, ?_⟩
  intro F L M _ hF V₀ V z s hs hrel
  have key : ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) - 1‖ <
          ρ₁ ∧
      ‖NormedSpace.localLog ℂ A ((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A)‖ ≤ s :=
    fun q hq Γ hΓ ↦ by
      obtain ⟨t, ht, hts⟩ := hrel q hq Γ hΓ
      have hd : dist t 0 < ρ := by rw [dist_zero_right]; linarith only [hts, hs]
      obtain ⟨h1t, h2t⟩ := hball hd
      rw [ht, h1t]
      exact ⟨h2t, hts⟩
  have hθ := I_smul_stepNewGauge_eq_of_localLog F hlog V₀ V z fun q hq Γ hΓ ↦ (key q hq Γ hΓ).1
  have hn : ‖(stepNewGauge F L M V₀ V z : A)‖ = ‖Complex.I • (stepNewGauge F L M V₀ V z : A)‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  rw [hn, hθ]
  unfold relativeLogAverage
  exact norm_contourAverage_le hF fun q hq Γ hΓ ↦ (key q hq Γ hΓ).2

/-- info:
'LatticeGauge.LargeField.exists_norm_stepNewGauge_le_of_relative_eq_exp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_stepNewGauge_le_of_relative_eq_exp

/-- **(NC) at the block centre gives the step correction one level down** (T. Bałaban, CMP 99
(1985), 75, p. 90: `v₁(ŷ) = a^{k-1}(W₁)(c(y))⁻¹` gives `v₁(ŷ) a^k(W₁)(y) = e^{i θ^{k-1}(W₁)(y)}`):
if `v(ĉ) a_{i+1}(c) = 1` at the centre `c` of the block of `z`, then `v(ẑ) a_i(z) = exp (i θ_i(z))`,
`θ_i` the correction of the step (`stepNewGauge`). -/
theorem mul_towerNewNormalizer_eq_expUnitary_of_mul_eq_one {ι A : Type*} [Fintype ι]
    [LinearOrder ι] [CStarAlgebra A] {L N K i : ℕ} (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (v : (ι → ZMod (towerSize L N K)) → unitary A) (hi : i < K) (z : ι → ZMod (towerSize L N i))
    (hv : v (towerLift L N K (i + 1) (torusBlockCenter L (towerSize L N i) z)) *
      towerNewNormalizer F U W (i + 1) (torusBlockCenter L (towerSize L N i) z) = 1) :
    v (towerLift L N K i z) * towerNewNormalizer F U W i z =
      selfAdjoint.expUnitary (stepNewGauge F L (towerSize L N i) (levelFieldN A L N K U (i + 1))
        (towerNewAverage F U W (i + 1)) z) := by
  rw [towerNewNormalizer_of_lt F U W hi z, ← towerLift_succ_torusBlockCenter hi z, ← mul_assoc,
    hv, one_mul]

/-- info:
'LatticeGauge.LargeField.mul_towerNewNormalizer_eq_expUnitary_of_mul_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_towerNewNormalizer_eq_expUnitary_of_mul_eq_one

/-- **(NC) after a gauge transformation, through the normaliser quotient** (T. Bałaban, CMP 99
(1985), 75, p. 90, by (A.1): `a(w · W₁) = w a(W₁) Q⁻¹`, `Q` the quotient `towerNormalizerQuotient`):
for the gauge `v w⁻¹` and the field `w · W₁`, (NC) at a site `y` of level `i ≤ K` holds iff
`v(ŷ) a(W₁)(y) = Q(y)`. -/
theorem mul_inv_mul_towerNewNormalizer_gaugeTransform_eq_one_iff {ι A : Type*} [Fintype ι]
    [LinearOrder ι] [CStarAlgebra A] {L N K i : ℕ} [NeZero L] [NeZero N]
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U W₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (v w : (ι → ZMod (towerSize L N K)) → unitary A) (hi : i ≤ K)
    (y : ι → ZMod (towerSize L N i)) :
    v (towerLift L N K i y) * (w (towerLift L N K i y))⁻¹ *
        towerNewNormalizer F U (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) w W₁) i y = 1 ↔
      v (towerLift L N K i y) * towerNewNormalizer F U W₁ i y =
        towerNormalizerQuotient F U w W₁ i y := by
  have hg : levelGaugeN A L N K w i y = w (towerLift L N K i y) := by
    rw [levelGaugeN_eq w hi y, towerLift_eq_levelEmbed hi y, levelEmbedN,
      dite_eq_left (Nat.lt_succ_of_le hi)]
  have hQ : towerNormalizerQuotient F U w W₁ i y =
      (towerNewNormalizer F U (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) w W₁) i y)⁻¹ * w (towerLift L N K i y) *
          towerNewNormalizer F U W₁ i y := by
    rw [← hg]
    rfl
  rw [hQ]
  constructor
  · intro h
    rw [eq_inv_of_mul_eq_one_right h]
    group
  · intro h
    rw [mul_right_cancel h]
    group

/-- info:
'LatticeGauge.LargeField.mul_inv_mul_towerNewNormalizer_gaugeTransform_eq_one_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mul_inv_mul_towerNewNormalizer_gaugeTransform_eq_one_iff

/-- **The base of the induction on the depth, at any algebra** (T. Bałaban, CMP 99 (1985), 75,
Theorem 4, the case `k = 0`, p. 90: `A := (1/i) log (U U₀⁻¹)`, `X(A) ≤ π α₁`): a field `U` within
`δ < 2` of `U₀` on every link is `e^{iY} U₀`, `a(e^{iY} U₀) = 1` on the sets `Λ_j` of depth `0`,
and the configuration norm of depth `0` of `Y` is at most `π δ`. -/
theorem exists_twistField_eq_and_normaliser_zero {ι A : Type*} [Fintype ι] [LinearOrder ι]
    [CStarAlgebra A] {L N K : ℕ} [NeZero L] [NeZero N] (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U₀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ < 2) (hU : ∀ l, ‖(U l : A) - U₀ l‖ ≤ δ) :
    ∃ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      twistField U₀ Y = U ∧
      (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω 0) i,
        towerNewNormalizer F U₀ (twistField U₀ Y) i z = 1) ∧
      ‖ScaledSup.ofFun (covariantGradScaling
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) U₀
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 0
            (truncatedDomains Ω 0) l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            0 (truncatedDomains Ω 0) d.1) ^ 2) (fun _ ↦ sq_nonneg _))
        (fun l ↦ (Y l : A))‖ ≤ Real.pi * δ := by
  have key := twistField_argSelfAdjoint_mul_star_eq_and_norm_le U₀ U fun l ↦ (hU l).trans_lt hδ
  refine ⟨fun l ↦ Unitary.argSelfAdjoint (U l * star (U₀ l)), key.1,
    fun i hi z hz ↦ towerNewNormalizer_eq_one_of_mem_levelSites_truncatedDomains_zero F _ _ hi hz,
    ?_⟩
  have h := norm_ofFun_covariantGradScaling_truncatedDomains_zero_le Ω U₀
    (fun l ↦ (Unitary.argSelfAdjoint (U l * star (U₀ l)) : A)) (b := Real.pi / 2 * δ)
    (by positivity) fun l ↦ (key.2 l).trans (mul_le_mul_of_nonneg_left (hU l) (by positivity))
  exact h.trans_eq (by ring)

/-- info:
'LatticeGauge.LargeField.exists_twistField_eq_and_normaliser_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_twistField_eq_and_normaliser_zero

/-- **The base of the induction on the depth** (T. Bałaban, CMP 99 (1985), 75, Theorem 4, the case
`k = 0`, p. 90: `v := 1`, `A := (1/i) log (U' U⁻¹)`, `X(A) ≤ π α₁`): a field `U'` within `δ < 2` of
the background `U` on every link is `v · e^{iY} U` with `v = 1` ((F1)), satisfies (NC) of depth `0`
((F4)), and its configuration norm of depth `0` is at most `π δ` ((F2)). -/
theorem exists_gaugeTransform_twistField_and_normaliser_zero {ι n : Type*} [Fintype ι]
    [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ} [NeZero L] [NeZero N]
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U U' : LevelField ι n L N K) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 2)
    (hU : ∀ l, ‖((toUnitaryLevelField U' l : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
      toUnitaryLevelField U l‖ ≤ δ) :
    ∃ v : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
    ∃ Y : FineField ι (Matrix n n ℂ) L N K,
      toUnitaryLevelField U' = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ v)
          (twistField (toUnitaryLevelField U) Y) ∧
      (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω 0) i,
        Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
          towerNewNormalizer F (toUnitaryLevelField U) (twistField (toUnitaryLevelField U) Y) i z =
            1) ∧
      ‖ScaledSup.ofFun (covariantGradScaling
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) (toUnitaryLevelField U)
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 0
            (truncatedDomains Ω 0) l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            0 (truncatedDomains Ω 0) d.1) ^ 2) (fun _ ↦ sq_nonneg _))
        (fun l ↦ (Y l : Matrix n n ℂ))‖ ≤ Real.pi * δ := by
  obtain ⟨Y, hY, hYa, hYn⟩ := exists_twistField_eq_and_normaliser_zero (A := Matrix n n ℂ) F Ω
    (toUnitaryLevelField U) (toUnitaryLevelField U') hδ0 hδ hU
  refine ⟨1, Y, ?_, fun i hi z hz ↦ ?_, hYn⟩
  · have h1 : (Matrix.specialUnitaryGroup.toUnitary ∘
        (1 : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)) = 1 :=
      funext fun _ ↦ map_one _
    rw [h1, gaugeTransform_one]
    exact hY.symm
  · rw [hYa i hi z hz, mul_one]
    exact map_one _

/-- info:
'LatticeGauge.LargeField.exists_gaugeTransform_twistField_and_normaliser_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gaugeTransform_twistField_and_normaliser_zero

/-- **The restricted gauge transformation is `u` at the finest lift**: on a level `i ≤ K`,
`levelGaugeN u i z = u ẑ`, `ẑ = towerLift z` (`levelGaugeN_eq`, `towerLift_eq_levelEmbed`). -/
theorem levelGaugeN_eq_apply_towerLift {ι A : Type*} [Finite ι] [LinearOrder ι] [CStarAlgebra A]
    {L N K i : ℕ} [NeZero L] [NeZero N] (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (hi : i ≤ K) (z : ι → ZMod (towerSize L N i)) :
    levelGaugeN A L N K u i z = u (towerLift L N K i z) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [levelGaugeN_eq u hi z, towerLift_eq_levelEmbed hi z, levelEmbedN,
    dite_eq_left (Nat.lt_succ_of_le hi)]

/-- info:
'LatticeGauge.LargeField.levelGaugeN_eq_apply_towerLift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms levelGaugeN_eq_apply_towerLift

/-- **(F4) gives the normaliser premise of the data identification** (T. Bałaban, CMP 99 (1985),
75, Theorem 4, (F4) ⟹ (F5) through Theorem A.4; the premise `hNC` of
`mixedData_gaugeTransform_eq_iff_towerNewCoord_eq`): (NC) read at the finest lifts `ẑ` is (NC)
read through the restricted gauge transformations `levelGaugeN`. -/
theorem levelGaugeN_mul_towerNewNormalizer_eq_one_of_towerLift {ι A : Type*} [Fintype ι]
    [LinearOrder ι] [CStarAlgebra A] {L N K : ℕ} [NeZero L] [NeZero N]
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U₀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (v : (ι → ZMod (towerSize L N K)) → unitary A)
    {S : (i : ℕ) → Finset (ι → ZMod (towerSize L N i))}
    (h : ∀ i ≤ K, ∀ z ∈ S i, v (towerLift L N K i z) * towerNewNormalizer F U₀ W i z = 1) :
    ∀ i ≤ K, ∀ z ∈ S i, levelGaugeN A L N K v i z * towerNewNormalizer F U₀ W i z = 1 :=
  fun i hi z hz ↦ by
    rw [levelGaugeN_eq_apply_towerLift v hi z]
    exact h i hi z hz

/-- info:
'LatticeGauge.LargeField.levelGaugeN_mul_towerNewNormalizer_eq_one_of_towerLift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms levelGaugeN_mul_towerNewNormalizer_eq_one_of_towerLift

/-- **The absorbed a priori bound (1.62), `β₁ = 2 d L α₁`, gives the inequality of
`Multiscale.exists_le_of_aPrioriBound_of_step`** at the constants `2 B₀`, `1 + C₂`, every `C_E`. -/
theorem le_aPrioriBound_of_le_absorbed {d L B₀ C₂ C_E α₀ α₁ X S : ℝ} (hd : 0 ≤ d) (hL : 0 ≤ L)
    (hB₀ : 0 ≤ B₀) (hC_E : 0 ≤ C_E) (hα₀ : 0 ≤ α₀) (hX : 0 ≤ X) (hS : 0 ≤ S)
    (h : X ≤ B₀ * (4 * α₀ + 2 * (2 * d * L * α₁) + 2 * (1 + C₂) * S ^ 2 +
      20 * (d * L ^ 3) * α₀ * S)) :
    X ≤ 2 * B₀ * (2 * α₀ + d * L ^ 3 * (36 * S * X + 50 * S ^ 3 + 10 * S * α₀) +
      C_E * S * α₀ + 2 * d * L * α₁ + (1 + C₂) * S ^ 2) := by
  have h1 : 0 ≤ B₀ * (d * L ^ 3 * (36 * S * X + 50 * S ^ 3)) := by positivity
  have h2 : 0 ≤ B₀ * (C_E * S * α₀) := by positivity
  linarith only [h, h1, h2]

/-- info:
'LatticeGauge.LargeField.le_aPrioriBound_of_le_absorbed'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms le_aPrioriBound_of_le_absorbed

-- INSERT-ABOVE
end LatticeGauge.LargeField
