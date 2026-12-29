/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerBackgroundSystemLift
public import GibbsMeasure.Model.LatticeGauge.LargeField.InnerLocality
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowGauge
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexLocality
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexUniform
public import GibbsMeasure.Model.LatticeGauge.CorrectedDatumIdentification

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TracelessSelfAdjoint

/-!
# The physical average of the new-average system annihilates the gauge directions of `N(Q′)`

T. Bałaban, CMP 99 (1985), 389 (CMP 99b), (3.115) (PDF p. 418), `Q_j D λ = D̄^j Q′_j λ`, and the
sentence after it: "In particular they imply that the average QA are invariant with respect to
gauge transformations λ satisfying Q′λ = 0, i.e. λ ∈ N(Q′)". At the background system
`towerBackgroundSystem` of the new-average chart on the reduced rows: `Q D χ = 0` for every
scalar field `χ` with `Q′ χ = 0`, the hypothesis `hQ` of the gauge clause
(`BackgroundSystem.meanComplement_comp_gradientTranspose_comp_physicalLift`) at this system.

Said first: the kernel consequence of (3.115) only, not the identity itself; the rows are read
through their traceless part; the region sequence is a domain sequence separated by
`ϱ ≥ 2 d L` and a separated tower with `2 L ≤ R₁ 𝔐`; the background has its loops of every level
within `r` of `1`, `r` depending on the matrix algebra and `L` only.

* `LatticeGauge.fderiv_towerNewCoordC_apply_congr_direction`: the derivative at `0` of the
  continued chart reads its direction on the read region of the link only;
* `LatticeGauge.fderiv_scaledStructureNewCoordC_apply`: the derivative of the scaled rows is the
  scaled derivative of the chart, row by row;
* `LatticeGauge.gaugeAverageLinear_apply_eq_zero_of_block`: the average of gauge functions at a
  site reads the block of the site;
* `LatticeGauge.trace_gaugeAverageLinear_eq_zero`,
  `LatticeGauge.trace_finestGaugeAverageLinear_eq_zero`: the averages keep traceless fields
  traceless;
* `mem_levelSites_of_mem_reducedRows_of_eq`: the end points of a reduced row of the finest level
  are tops;
* `finestGaugeAverageLinear_eq_zero_of_mem_reducedRows`: an average vanishing at the tops vanishes
  at the end points of every reduced row;
* `finestGaugeAverageLinear_realPart_eq_zero_of_towerScalarMean_eq_zero`: `Q′ χ = 0` makes the
  averages of the Hermitian parts of the zero extension of `χ` vanish at the tops;
* `exists_towerBlockSumAverage_gaugeDirection_eq_zero_of_mem_reducedRows`: the row form of
  (3.115) on the kernel, for Hermitian gauge functions;
* `exists_towerBackgroundSystem_physicalMean_gradient_eq_zero`: `Q D χ = 0` on `N(Q′)`.
-/

@[expose] public section

open Filter Topology

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section Locality

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L]
  [NeZero N] {F : (ι → ℤ) → Finset (List (ι × Bool))}

/-- **The derivative of the continued chart reads its direction on the read region** (the remark
after CMP 99a (1.26), for the linear part `Q_{K-i}(U)` of CMP 99b (3.14), PDF p. 393): for a
contour choice, where the chart of level `i ≤ K` is differentiable at `0`, the entry at a link
`c` of level `i` of its derivative in a direction `Z` depends only on `Z` on the fine links whose
two end points lie in the blocks of level `i` of the end points of `c`: the chart is constant
along the directions that vanish there (`towerNewCoordC_apply_congr_of_towerIndex`). -/
theorem fderiv_towerNewCoordC_apply_congr_direction (hF : IsContourChoice F)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {i : ℕ} (hi : i ≤ K)
    (hd : DifferentiableAt ℂ (towerNewCoordC F U i) 0)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    {Z Z' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A}
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K i l.site = c.site ∨
        towerIndex L N K i l.site = c.target (Pi.single · 1)) →
      (towerIndex L N K i (l.target (Pi.single · 1)) = c.site ∨
        towerIndex L N K i (l.target (Pi.single · 1)) = c.target (Pi.single · 1)) →
      Z l = Z' l) :
    fderiv ℂ (towerNewCoordC F U i) 0 Z c = fderiv ℂ (towerNewCoordC F U i) 0 Z' c := by
  classical
  obtain ⟨R, hR⟩ : ∃ R : LatticeLink (ι → ZMod (towerSize L N K)) ι → Prop, ∀ l, R l ↔
      ((towerIndex L N K i l.site = c.site ∨
        towerIndex L N K i l.site = c.target (Pi.single · 1)) ∧
      (towerIndex L N K i (l.target (Pi.single · 1)) = c.site ∨
        towerIndex L N K i (l.target (Pi.single · 1)) = c.target (Pi.single · 1))) :=
    ⟨_, fun _ ↦ Iff.rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → A), ∀ W l, P W l = if R l then W l else 0 :=
    ⟨ContinuousLinearMap.pi fun l ↦ if R l then ContinuousLinearMap.proj l else 0,
      fun W l ↦ by rw [ContinuousLinearMap.pi_apply]; split_ifs <;> rfl⟩
  have hloc (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
      towerNewCoordC F U i W c = towerNewCoordC F U i (P W) c :=
    towerNewCoordC_apply_congr_of_towerIndex F hF hi c fun l h₁ h₂ ↦
      ⟨rfl, by rw [hP, ite_eq_left ((hR l).2 ⟨h₁, h₂⟩)]⟩
  have hf := hasFDerivAt_pi'.1 hd.hasFDerivAt c
  have hf0 : HasFDerivAt (fun W ↦ towerNewCoordC F U i W c)
      ((ContinuousLinearMap.proj c).comp (fderiv ℂ (towerNewCoordC F U i) 0)) (P 0) := by
    rw [map_zero]
    exact hf
  have hg : HasFDerivAt (fun W ↦ towerNewCoordC F U i W c)
      (((ContinuousLinearMap.proj c).comp (fderiv ℂ (towerNewCoordC F U i) 0)).comp P) 0 :=
    (hf0.comp (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      P.hasFDerivAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun W ↦ hloc W)
  have hu := hf.unique hg
  have hZ := congrArg (fun T ↦ T Z) hu
  have hZ' := congrArg (fun T ↦ T Z') hu
  have hPZ : P Z = P Z' := funext fun l ↦ by
    by_cases hl : R l
    · rw [hP, hP, ite_eq_left hl, ite_eq_left hl]
      exact h l ((hR l).1 hl).1 ((hR l).1 hl).2
    · rw [hP, hP, ite_eq_right hl, ite_eq_right hl]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at hZ hZ'
  rw [hZ, hZ', hPZ]

/-- **The derivative of the scaled rows is the scaled derivative of the chart, row by row**
(CMP 99b (3.14), PDF p. 393, the linear part of `(L^jη)⁻¹ Q_j(U, ηA)`): where the chart of every
level is differentiable at `0`, the entry at a row `b` of level `j` of the derivative at `0` of
`scaledStructureNewCoordC F U R η` in a direction `Z` is `(L^{K-j} η)⁻¹` times the entry at `b`
of the derivative of `towerNewCoordC F U j`. -/
theorem fderiv_scaledStructureNewCoordC_apply
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    {R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι)} {η : ℝ}
    (hd : ∀ j : Fin (K + 1), DifferentiableAt ℂ (towerNewCoordC F U j) 0)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (j : Fin (K + 1)) (b : R j) :
    fderiv ℂ (scaledStructureNewCoordC F U R η) 0 Z j b =
      ((((L : ℝ) ^ (K - (j : ℕ)) * η)⁻¹ : ℝ) : ℂ) • fderiv ℂ (towerNewCoordC F U j) 0 Z b := by
  have hΦ : DifferentiableAt ℂ (scaledStructureNewCoordC F U R η) 0 :=
    differentiableAt_pi.2 fun j ↦ differentiableAt_pi.2 fun b ↦
      ((differentiableAt_apply b.1 _).comp _ (hd j)).const_smul
        ((((L : ℝ) ^ (K - (j : ℕ)) * η)⁻¹ : ℝ) : ℂ)
  have h₁ := hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hΦ.hasFDerivAt j) b
  have h₂ : HasFDerivAt (fun Z ↦ scaledStructureNewCoordC F U R η Z j b)
      (((((L : ℝ) ^ (K - (j : ℕ)) * η)⁻¹ : ℝ) : ℂ) • (ContinuousLinearMap.proj b.1).comp
        (fderiv ℂ (towerNewCoordC F U j) 0)) 0 :=
    (hasFDerivAt_pi'.1 (hd j).hasFDerivAt b.1).const_smul
      ((((L : ℝ) ^ (K - (j : ℕ)) * η)⁻¹ : ℝ) : ℂ)
  have h₃ := congrArg (fun T ↦ T Z) (h₁.unique h₂)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    _root_.smul_apply] using h₃

/-- **The average of gauge functions at a site reads the block of the site** (CMP 98 (211)): for
a contour choice, `(Q′(V) μ)(z) = 0` when `μ` vanishes on the block of `z`, since the ends of the
chosen contours from the block centre lie in the block (`torusBlockIndex_pathEnd_of_mem`). -/
theorem gaugeAverageLinear_apply_eq_zero_of_block (hF : IsContourChoice F) {M : ℕ} [NeZero M]
    (V : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) {μ : (ι → ZMod (L * M)) → A} (z : ι → ZMod M)
    (hμ : ∀ x, torusBlockIndex L M x = z → μ x = 0) :
    gaugeAverageLinear F L M V μ z = 0 := by
  rw [gaugeAverageLinear_apply]
  refine (contourAverage_congr (g := fun _ _ ↦ (0 : A)) fun m hm Γ hΓ ↦ ?_).trans ?_
  · simp only [hμ _ (torusBlockIndex_pathEnd_of_mem hF z hm hΓ), mul_zero, zero_mul]
  · simp [contourAverage]

end Locality

section Trace

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N] {F : (ι → ℤ) → Finset (List (ι × Bool))}

/-- **The average of gauge functions keeps traceless fields traceless** (CMP 98 (211): a mean of
conjugates `V μ V⁻¹`). -/
theorem trace_gaugeAverageLinear_eq_zero {M : ℕ} [NeZero M]
    (V : LatticeLink (ι → ZMod (L * M)) ι → (Matrix n n ℂ)ˣ)
    {μ : (ι → ZMod (L * M)) → Matrix n n ℂ} (hμ : ∀ x, (μ x).trace = 0) (z : ι → ZMod M) :
    (gaugeAverageLinear F L M V μ z).trace = 0 := by
  have hc (w : (Matrix n n ℂ)ˣ) (x : Matrix n n ℂ) :
      ((w : Matrix n n ℂ) * x * ((w⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)).trace = x.trace := by
    rw [Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]
  rw [gaugeAverageLinear_apply]
  simp only [contourAverage, Matrix.trace_sum, Matrix.trace_smul, hc, hμ, smul_zero,
    Finset.sum_const_zero]

/-- **The averages from the finest level keep traceless fields traceless** (CMP 98 (211)–(212)),
at every level `i ≤ K`. -/
theorem trace_finestGaugeAverageLinear_eq_zero
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → (Matrix n n ℂ)ˣ)
    {g : (ι → ZMod (towerSize L N K)) → Matrix n n ℂ} (hg : ∀ x, (g x).trace = 0) {i : ℕ}
    (hi : i ≤ K) (z : ι → ZMod (towerSize L N i)) :
    (finestGaugeAverageLinear F L N K V i g z).trace = 0 := by
  induction hi using Nat.decreasingInduction with
  | self => rw [finestGaugeAverageLinear_self, ContinuousLinearMap.id_apply]; exact hg z
  | of_succ i hi ih =>
    rw [finestGaugeAverageLinear_succ V (by omega)]
    exact trace_gaugeAverageLinear_eq_zero (V (i + 1)) ih z

end Trace

namespace LargeField

section Tops

variable {ι n A : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [CStarAlgebra A]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The end points of a reduced row of the finest level are tops** (CMP 99a (1.4)–(1.5)): at
the level `i = K` a retained bond has no end point of positive layer, and the end points of a
reduced row are sites of `Ω₀`; both are sites of layer `0`. -/
theorem mem_levelSites_of_mem_reducedRows_of_eq {Ω : ℕ → Finset (BareSite ι L N K)}
    {i : Fin (K + 1)} (hi : (i : ℕ) = K) {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b ∈ reducedRows L N K Ω i) (z : ι → ZMod (towerSize L N i))
    (hz : z = b.site ∨ z = b.target (Pi.single · 1)) : z ∈ levelSites L N K Ω i := by
  obtain ⟨hret, hs, ht⟩ := mem_reducedRows.1 hb
  obtain ⟨-, hs', ht'⟩ := mem_retainedBonds.1 hret
  suffices key : ∀ w ∈ (Ω 0).image (towerIndex L N K i), w ∉ levelInnerSites L N K Ω i →
      w ∈ levelSites L N K Ω i by
    rcases hz with rfl | rfl
    exacts [key _ hs hs', key _ ht ht']
  intro w hw hw'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
  refine Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, ?_⟩, rfl⟩
  by_contra hne
  exact hw' (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, by omega⟩, rfl⟩)

/-- **An average of gauge functions that vanishes at the tops vanishes at the end points of every
reduced row** (CMP 99a (1.4), (1.12)–(1.13)): for a domain sequence separated by `ϱ ≥ 2 d L` and
a contour choice, an end point of a reduced row of level `i` is a top of level `i`, or `i < K`
and its block of level `i + 1` consists of tops of level `i + 1`
(`mem_levelSites_or_forall_of_mem_retainedBonds`), where the average of level `i` reads only that
block (`finestGaugeAverageLinear_succ`, `gaugeAverageLinear_apply_eq_zero_of_block`). -/
theorem finestGaugeAverageLinear_eq_zero_of_mem_reducedRows
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (BareSite ι L N K)} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ) {g : BareSite ι L N K → A}
    (hg : ∀ y : TopIndex ι L N K Ω, finestGaugeAverageLinear F L N K V y.1 g y.2.1 = 0)
    {i : Fin (K + 1)} {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b ∈ reducedRows L N K Ω i) (z : ι → ZMod (towerSize L N i))
    (hz : z = b.site ∨ z = b.target (Pi.single · 1)) :
    finestGaugeAverageLinear F L N K V i g z = 0 := by
  by_cases hiK : (i : ℕ) < K
  · obtain hz' | hz' :=
      mem_levelSites_or_forall_of_mem_retainedBonds hΩ hϱ hiK (mem_reducedRows.1 hb).1 z hz
    · exact hg ⟨i, ⟨z, hz'⟩⟩
    · rw [finestGaugeAverageLinear_succ V (Nat.succ_le_of_lt hiK)]
      change gaugeAverageLinear F L (towerSize L N i) (V ((i : ℕ) + 1))
        (finestGaugeAverageLinear F L N K V ((i : ℕ) + 1) g) z = 0
      refine gaugeAverageLinear_apply_eq_zero_of_block hF _ z fun x hx ↦ ?_
      exact hg ⟨⟨(i : ℕ) + 1, by omega⟩,
        ⟨x, hz' x ((towerIndex_succ_self_eq_torusBlockIndex _ x).trans hx)⟩⟩
  · exact hg ⟨i, ⟨z, mem_levelSites_of_mem_reducedRows_of_eq (by omega) hb z hz⟩⟩

/-- **`Q′ χ = 0` makes the averages of the Hermitian parts vanish at the tops** (CMP 99b
(3.18)–(3.19), PDF p. 393): the averages are means of conjugates by unitaries, so they keep
traceless fields traceless (`trace_finestGaugeAverageLinear_eq_zero`) and Hermitian fields
Hermitian (`coe_towerGaugeAverage`); at a top, `Q′ χ = 0` says that the traceless part of
`Q′ χ̃ = Q′ ℜ χ̃ + i Q′ ℑ χ̃` vanishes, `χ̃` the zero extension of `χ` from `Ω₀`, hence both
averages vanish there. -/
theorem finestGaugeAverageLinear_realPart_eq_zero_of_towerScalarMean_eq_zero
    {Ω : ℕ → Finset (BareSite ι L N K)}
    {U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ)}
    {χ : ↥(Ω 0) → tracelessSubmodule n} (h : towerScalarMean L N K Ω U₀ χ = 0)
    (y : TopIndex ι L N K Ω) :
    finestGaugeAverageLinear contourFamily L N K
        (fun j ↦ Unitary.toUnits ∘ levelFieldN (Matrix n n ℂ) L N K U₀ j) y.1
        (fun x ↦ (realPart (if hx : x ∈ Ω 0 then (χ ⟨x, hx⟩ : Matrix n n ℂ) else 0) :
          Matrix n n ℂ)) y.2.1 = 0 ∧
      finestGaugeAverageLinear contourFamily L N K
        (fun j ↦ Unitary.toUnits ∘ levelFieldN (Matrix n n ℂ) L N K U₀ j) y.1
        (fun x ↦ (imaginaryPart (if hx : x ∈ Ω 0 then (χ ⟨x, hx⟩ : Matrix n n ℂ) else 0) :
          Matrix n n ℂ)) y.2.1 = 0 := by
  have hy : (y.1 : ℕ) ≤ K := Nat.le_of_lt_succ y.1.2
  have htr (x : BareSite ι L N K) :
      (if hx : x ∈ Ω 0 then (χ ⟨x, hx⟩ : Matrix n n ℂ) else 0).trace = 0 := by
    by_cases hx : x ∈ Ω 0
    · rw [dite_eq_left hx]
      simpa only [Matrix.traceLinearMap_apply] using LinearMap.mem_ker.1 (χ ⟨x, hx⟩).2
    · rw [dite_eq_right hx, Matrix.trace_zero]
  have htr₁ (x : BareSite ι L N K) :
      ((realPart (if hx : x ∈ Ω 0 then (χ ⟨x, hx⟩ : Matrix n n ℂ) else 0) :
        Matrix n n ℂ)).trace = 0 := by
    change ((selfAdjointPartL ℝ (Matrix n n ℂ) _ : selfAdjoint (Matrix n n ℂ)) :
      Matrix n n ℂ).trace = 0
    rw [Matrix.trace_selfAdjointPartL, htr x, Complex.zero_re, Complex.ofReal_zero]
  have htr₂ (x : BareSite ι L N K) :
      ((imaginaryPart (if hx : x ∈ Ω 0 then (χ ⟨x, hx⟩ : Matrix n n ℂ) else 0) :
        Matrix n n ℂ)).trace = 0 := by
    rw [← neg_neg (imaginaryPart _), ← realPart_I_smul, AddSubgroup.coe_neg, Matrix.trace_neg]
    change -((selfAdjointPartL ℝ (Matrix n n ℂ) _ : selfAdjoint (Matrix n n ℂ)) :
      Matrix n n ℂ).trace = 0
    rw [Matrix.trace_selfAdjointPartL, Matrix.trace_smul, htr x, smul_zero,
      Complex.zero_re, Complex.ofReal_zero, neg_zero]
  have hsplit : (fun z ↦ (if hz : z ∈ Ω 0 then (tracelessSubmodule n).subtype ∘ₗ
        LinearMap.proj (φ := fun _ : ↥(Ω 0) ↦ tracelessSubmodule n) ⟨z, hz⟩ else 0) χ) =
      (fun x ↦ (realPart (if hx : x ∈ Ω 0 then (χ ⟨x, hx⟩ : Matrix n n ℂ) else 0) :
        Matrix n n ℂ)) + Complex.I • fun x ↦
          (imaginaryPart (if hx : x ∈ Ω 0 then (χ ⟨x, hx⟩ : Matrix n n ℂ) else 0) :
            Matrix n n ℂ) := by
    funext z
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [realPart_add_I_smul_imaginaryPart]
    by_cases hz : z ∈ Ω 0 <;> simp [hz]
  have e1 := congrFun h y
  change toTraceless n (finestGaugeAverageLinear contourFamily L N K
      (fun j ↦ Unitary.toUnits ∘ levelFieldN (Matrix n n ℂ) L N K U₀ j) y.1
      (fun z ↦ (if hz : z ∈ Ω 0 then (tracelessSubmodule n).subtype ∘ₗ
        LinearMap.proj (φ := fun _ : ↥(Ω 0) ↦ tracelessSubmodule n) ⟨z, hz⟩ else 0) χ)
      y.2.1) = 0 at e1
  rw [hsplit, map_add, map_smul, Pi.add_apply, Pi.smul_apply] at e1
  obtain ⟨T₁, hT₁⟩ : ∃ T : selfAdjoint (Matrix n n ℂ), (T : Matrix n n ℂ) =
      finestGaugeAverageLinear contourFamily L N K
        (fun j ↦ Unitary.toUnits ∘ levelFieldN (Matrix n n ℂ) L N K U₀ j) y.1
        (fun x ↦ (realPart (if hx : x ∈ Ω 0 then (χ ⟨x, hx⟩ : Matrix n n ℂ) else 0) :
          Matrix n n ℂ)) y.2.1 :=
    ⟨_, coe_towerGaugeAverage U₀ hy _ y.2.1⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T : selfAdjoint (Matrix n n ℂ), (T : Matrix n n ℂ) =
      finestGaugeAverageLinear contourFamily L N K
        (fun j ↦ Unitary.toUnits ∘ levelFieldN (Matrix n n ℂ) L N K U₀ j) y.1
        (fun x ↦ (imaginaryPart (if hx : x ∈ Ω 0 then (χ ⟨x, hx⟩ : Matrix n n ℂ) else 0) :
          Matrix n n ℂ)) y.2.1 :=
    ⟨_, coe_towerGaugeAverage U₀ hy _ y.2.1⟩
  have hT₁tr : (T₁ : Matrix n n ℂ).trace = 0 := by
    rw [hT₁]
    exact trace_finestGaugeAverageLinear_eq_zero _ htr₁ hy y.2.1
  have hT₂tr : (T₂ : Matrix n n ℂ).trace = 0 := by
    rw [hT₂]
    exact trace_finestGaugeAverageLinear_eq_zero _ htr₂ hy y.2.1
  rw [← hT₁, ← hT₂] at e1
  have hsum : (T₁ : Matrix n n ℂ) + Complex.I • (T₂ : Matrix n n ℂ) = 0 := by
    have e2 := congrArg Subtype.val e1
    rwa [coe_toTraceless, Matrix.tracelessPartCLM_apply, Matrix.trace_add, Matrix.trace_smul,
      hT₁tr, hT₂tr, smul_zero, add_zero, zero_div, zero_smul, sub_zero,
      Submodule.coe_zero] at e2
  have h₁ : T₁ = 0 := by
    have e3 : realPart ((T₁ : Matrix n n ℂ) + Complex.I • (T₂ : Matrix n n ℂ)) =
        realPart (0 : Matrix n n ℂ) := by rw [hsum]
    rwa [map_add, realPart_I_smul, selfAdjoint.realPart_coe, selfAdjoint.imaginaryPart_coe,
      neg_zero, add_zero, map_zero] at e3
  have h₂ : T₂ = 0 := by
    have e3 : imaginaryPart ((T₁ : Matrix n n ℂ) + Complex.I • (T₂ : Matrix n n ℂ)) =
        imaginaryPart (0 : Matrix n n ℂ) := by rw [hsum]
    rwa [map_add, imaginaryPart_I_smul, selfAdjoint.imaginaryPart_coe, selfAdjoint.realPart_coe,
      zero_add, map_zero] at e3
  exact ⟨by rw [← hT₁, h₁, ZeroMemClass.coe_zero], by rw [← hT₂, h₂, ZeroMemClass.coe_zero]⟩

end Tops

section Rows

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

/-- Said first: Hermitian gauge functions; the domain sequence is separated by `ϱ ≥ 2 d L`; `r`
depends on the matrix algebra and `L` only.

**The row form of CMP 99b (3.115) on the kernel** (PDF p. 418, `Q_j D λ = D̄^j Q′_j λ` and "the
average QA are invariant with respect to gauge transformations λ satisfying Q′λ = 0"): there is
`r > 0` such that at every background whose loops of every level are within `r` of `1`, a
Hermitian gauge function `ω` whose averages vanish at the tops has
`Q^B_i(U₀) D(U₀) ω (b) = 0` at every reduced row `b` of every level `i`
(`exists_towerBlockSumAverage_gaugeDirection_apply_of_cone`: the row is `D(Ū^i) Q′_i ω (b)`,
which reads `Q′_i ω` at the two end points of `b` only,
`finestGaugeAverageLinear_eq_zero_of_mem_reducedRows`). -/
theorem exists_towerBlockSumAverage_gaugeDirection_eq_zero_of_mem_reducedRows : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N] {M : ℕ} {ϱ : ℝ} (Ω : ℕ → Finset (BareSite ι L N K)),
    IsDomainSequence L N K M ϱ Ω → 2 * Fintype.card ι * L ≤ ϱ →
    ∀ U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ),
    TowerLoopsNear (Matrix n n ℂ) L N K r U₀ →
    ∀ ω : BareSite ι L N K → selfAdjoint (Matrix n n ℂ),
    (∀ y : TopIndex ι L N K Ω, finestGaugeAverageLinear contourFamily L N K
      (fun j ↦ Unitary.toUnits ∘ levelFieldN (Matrix n n ℂ) L N K U₀ j) y.1
      (fun x ↦ (ω x : Matrix n n ℂ)) y.2.1 = 0) →
    ∀ (i : Fin (K + 1)) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι),
      b ∈ reducedRows L N K Ω i →
      towerBlockSumAverage contourFamily U₀ i (gaugeDirection (Pi.single · 1) U₀ ω) b = 0 := by
  obtain ⟨r, hr, H⟩ := exists_towerBlockSumAverage_gaugeDirection_apply_of_cone (ι := ι)
    (A := Matrix n n ℂ) (L := L)
  refine ⟨r, hr, fun N K _ M ϱ Ω hΩ hϱ U₀ hU ω hω i b hb ↦ ?_⟩
  have hi : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  rw [H N K U₀ isContourChoice_contourFamily hi b
    (fun t _ htK c' _ _ τ hτ ↦ hU t htK c' τ hτ) ω]
  have hend (z : ι → ZMod (towerSize L N i)) (hz : z = b.site ∨ z = b.target (Pi.single · 1)) :
      (towerGaugeAverage contourFamily U₀ i ω z : Matrix n n ℂ) = 0 :=
    (coe_towerGaugeAverage U₀ hi ω z).trans
      (finestGaugeAverageLinear_eq_zero_of_mem_reducedRows isContourChoice_contourFamily hΩ hϱ
        _ hω hb z hz)
  refine Subtype.ext ?_
  rw [coe_gaugeDirection_apply, hend _ (Or.inl rfl), hend _ (Or.inr rfl)]
  simp

/-- Said first: the kernel consequence of (3.115), not the identity; the rows are read through
their traceless part; the region sequence is a domain sequence separated by `ϱ ≥ 2 d L` and a
separated tower with `2 L ≤ R₁ 𝔐`; `r` depends on the matrix algebra and `L` only.

**CMP 99b (3.115) on the kernel of `Q′` for the new-average system** (PDF p. 418: "they imply
that the average QA are invariant with respect to gauge transformations λ satisfying Q′λ = 0,
i.e. λ ∈ N(Q′)"): there is `r > 0` such that at every background `U₀` whose loops of every level
are within `r` of `1`, for every current `J`, every scalar field `χ` on `Ω₀` with `Q′ χ = 0` has
`Q D χ = 0` in the system `towerBackgroundSystem L N K Ω U₀ J`. The row `c` of `Q D χ` is the
traceless part of `(L^{K-i}ξ)⁻¹ Φ′_i(0)(ξ E D χ)(c)`
(`exists_towerBackgroundSystem_physicalMean_apply`, `fderiv_scaledStructureNewCoordC_apply`);
on the read region of `c` all links are inner bonds of `Ω₀` (`mem_of_towerIndex_mem_reducedRows`),
where `ξ E D χ = -(D(U₀) ℜ χ̃ + i D(U₀) ℑ χ̃)`
(`fderiv_towerNewCoordC_apply_congr_direction`); `Φ′_i(0)` maps the Hermitian gauge directions to
`Q^B_i(U₀) D(U₀) ω` (`exists_fderiv_towerNewCoordC`), which vanish at the row
(`exists_towerBlockSumAverage_gaugeDirection_eq_zero_of_mem_reducedRows`,
`finestGaugeAverageLinear_realPart_eq_zero_of_towerScalarMean_eq_zero`). It is the hypothesis
`hQ` of `BackgroundSystem.meanComplement_comp_gradientTranspose_comp_physicalLift` at this
system. -/
theorem exists_towerBackgroundSystem_physicalMean_gradient_eq_zero : ∃ r > 0, ∀ (N K : ℕ)
    [NeZero N] {𝔐 R₁ M : ℕ} {ϱ : ℝ} (Ω : ℕ → Finset (BareSite ι L N K)),
    IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω → 2 * L ≤ R₁ * 𝔐 →
    IsDomainSequence L N K M ϱ Ω → 2 * Fintype.card ι * L ≤ ϱ →
    ∀ (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ))
      (J : LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ),
      TowerLoopsNear (Matrix n n ℂ) L N K r U₀ → ∀ χ : ↥(Ω 0) → tracelessSubmodule n,
        (towerBackgroundSystem L N K Ω U₀ J).scalarMean χ = 0 →
        (towerBackgroundSystem L N K Ω U₀ J).physicalMean
          ((towerBackgroundSystem L N K Ω U₀ J).gradient χ) = 0 := by
  obtain ⟨r₁, hr₁, H₁⟩ := exists_towerBackgroundSystem_physicalMean_apply (ι := ι) (n := n)
    (L := L)
  obtain ⟨r₂, hr₂, H₂⟩ := exists_fderiv_towerNewCoordC (ι := ι) (A := Matrix n n ℂ) (L := L)
  obtain ⟨r₃, hr₃, H₃⟩ :=
    exists_towerBlockSumAverage_gaugeDirection_eq_zero_of_mem_reducedRows (ι := ι) (n := n)
      (L := L)
  obtain ⟨r₄, hr₄, H₄⟩ := exists_towerNewCoordC (ι := ι) (A := Matrix n n ℂ) (L := L)
  refine ⟨min (min r₁ r₂) (min r₃ r₄), lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄),
    fun N K _ 𝔐 R₁ M ϱ Ω hsep hR hΩ hϱ U₀ J hU χ hχ ↦ ?_⟩
  have hmono {s : ℝ} (hs : min (min r₁ r₂) (min r₃ r₄) ≤ s) :
      TowerLoopsNear (Matrix n n ℂ) L N K s U₀ :=
    fun j hj c t ht ↦ (hU j hj c t ht).trans_le hs
  have hU₁ := hmono ((min_le_left _ _).trans (min_le_left _ _))
  have hU₂ := hmono ((min_le_left _ _).trans (min_le_right _ _))
  have hU₃ := hmono ((min_le_right _ _).trans (min_le_left _ _))
  have hU₄ := hmono ((min_le_right _ _).trans (min_le_right _ _))
  have hd (j : Fin (K + 1)) : DifferentiableAt ℂ (towerNewCoordC contourFamily U₀ j) 0 :=
    (H₄ N K U₀ hU₄ contourFamily (Nat.le_of_lt_succ j.2)).2.1.differentiableAt
  have hξ : levelSpacing L K ≠ 0 := (levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) K).ne'
  have htop := finestGaugeAverageLinear_realPart_eq_zero_of_towerScalarMean_eq_zero hχ
  have hQ₁ := H₃ N K Ω hΩ hϱ U₀ hU₃
    (fun x ↦ realPart (if hx : x ∈ Ω 0 then (χ ⟨x, hx⟩ : Matrix n n ℂ) else 0))
    (fun y ↦ (htop y).1)
  have hQ₂ := H₃ N K Ω hΩ hϱ U₀ hU₃
    (fun x ↦ imaginaryPart (if hx : x ∈ Ω 0 then (χ ⟨x, hx⟩ : Matrix n n ℂ) else 0))
    (fun y ↦ (htop y).2)
  have key (u : unitary (Matrix n n ℂ)) (a b : Matrix n n ℂ) :
      (u : Matrix n n ℂ) * b * star (u : Matrix n n ℂ) - a =
        -(((realPart a : Matrix n n ℂ) -
            (u : Matrix n n ℂ) * (realPart b : Matrix n n ℂ) * star (u : Matrix n n ℂ)) +
          Complex.I • ((imaginaryPart a : Matrix n n ℂ) -
            (u : Matrix n n ℂ) * (imaginaryPart b : Matrix n n ℂ) * star (u : Matrix n n ℂ))) := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart a, ← realPart_add_I_smul_imaginaryPart b]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  funext c
  have hi : (c.1 : ℕ) ≤ K := Nat.le_of_lt_succ c.1.2
  rw [Pi.zero_apply, (H₁ N K Ω U₀ hU₁).2.2 J _ c, fderiv_scaledStructureNewCoordC_apply hd]
  suffices hZ : fderiv ℂ (towerNewCoordC contourFamily U₀ c.1) 0 (fun l ↦
      ((levelSpacing L K : ℝ) : ℂ) • (innerExtend n (Pi.single · 1) (Ω 0)
        ((towerBackgroundSystem L N K Ω U₀ J).gradient χ) l : Matrix n n ℂ)) c.2 = 0 by
    rw [hZ, smul_zero, map_zero]
  refine (fderiv_towerNewCoordC_apply_congr_direction isContourChoice_contourFamily hi (hd c.1)
    c.2 (Z' := -((fun l ↦ (gaugeDirection (Pi.single · 1) U₀
        (fun x ↦ realPart (if hx : x ∈ Ω 0 then (χ ⟨x, hx⟩ : Matrix n n ℂ) else 0)) l :
          Matrix n n ℂ)) +
      Complex.I • fun l ↦ (gaugeDirection (Pi.single · 1) U₀
        (fun x ↦ imaginaryPart (if hx : x ∈ Ω 0 then (χ ⟨x, hx⟩ : Matrix n n ℂ) else 0)) l :
          Matrix n n ℂ))) fun l h₁ h₂ ↦ ?_).trans ?_
  · have hin : IsInnerLink (Pi.single · 1) (↑(Ω 0) : Set (BareSite ι L N K)) l :=
      ⟨Finset.mem_coe.2 (mem_of_towerIndex_mem_reducedRows hsep hR c.2.2 h₁),
        Finset.mem_coe.2 (mem_of_towerIndex_mem_reducedRows hsep hR c.2.2 h₂)⟩
    change ((levelSpacing L K : ℝ) : ℂ) • (innerExtend n (Pi.single · 1) (Ω 0)
      (regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) (Unitary.toUnits ∘ U₀) χ) l :
        Matrix n n ℂ) = _
    rw [coe_innerExtend_regionGradientOp, regionGradient, ite_eq_left hin, Complex.coe_smul,
      smul_smul, mul_inv_cancel₀ hξ, one_smul]
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, coe_gaugeDirection_apply,
      Function.comp_apply, Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply]
    exact key (U₀ l) _ _
  · rw [map_neg, map_add, map_smul, H₂ N K U₀ hU₂ contourFamily hi,
      H₂ N K U₀ hU₂ contourFamily hi]
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, hQ₁ c.1 c.2 c.2.2, hQ₂ c.1 c.2 c.2.2]
    simp

end Rows

end LargeField

end LatticeGauge
