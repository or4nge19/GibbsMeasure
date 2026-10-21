/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LayerMirror
public import GibbsMeasure.Model.LatticeGauge.LatticeIsometry
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.ScalarMultiplication

/-!
# The transfer representation on the Wilson torus

The rectangular torus `∏_ν ℤ/𝔫_ν` (`LatticeGauge.RectTorus 𝔫`, unit steps `rectUnit 𝔫`; the
carrier's cubic torus `Fin (d + 1) → ZMod M` is `RectTorus fun _ ↦ M`) is, for each direction `μ`,
the layered lattice with time `μ`: `timeSplit 𝔫 μ m h₀ hm` is the lattice isometry
`x ↦ (x_μ, (x_{μ.succAbove j})_j)` onto `Fin (n + 2) × ∏_j ℤ/m_j` (`𝔫 μ = n + 2`,
`𝔫 (μ.succAbove j) = m j`), all of whose signs are `+1`, carrying the direction `μ` to time and
`μ.succAbove j` to the spatial direction `j`.

* `integral_prod_plaquette_rectTorus_eq_layer`: by `CubicalCochain.LatticeIsometry`
  (`integral_prod_plaquette_comp_plaquetteEquiv`), the Wilson partition function of the torus is
  that of the layered lattice, for plaquette weights invariant under inversion.
* `layerTransferOp`, `layerWeightOp`: the transfer operators `K_t`, the integral operators
  (`MeasureTheory.integralOperator`) of the transfer kernels, and the multiplication operators
  `M_t` (`MeasureTheory.Lp.mulOfMemLpTop`) by the layer weights.
* `integral_prod_plaquette_rectTorus_eq_tsum_inner` (**[Y] (6.4) on the Wilson torus**): the
  partition function of the torus is `Tr (M₀ K₀ ⋯ M_{n+1} K_{n+1})` in the direction `μ`.
* `layerWeightOp_congr`, `layerTransferOp_congr`: the operators of a layer depend only on the
  weights of its plaquettes, whatever the time extent.

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §6.2, (6.3), (6.4).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace LatticeGauge

variable {d : ℕ}

/-- **The rectangular torus** `∏_ν ℤ/𝔫_ν`. -/
abbrev RectTorus (𝔫 : Fin (d + 1) → ℕ) : Type := ∀ ν : Fin (d + 1), ZMod (𝔫 ν)

/-- The unit steps of the rectangular torus. -/
def rectUnit (𝔫 : Fin (d + 1) → ℕ) : Fin (d + 1) → RectTorus 𝔫 := fun ν ↦ Pi.single ν 1

/-- The unit steps of a cross-section `∏_j ℤ/m_j`. -/
def crossUnit (m : Fin d → ℕ) : Fin d → ∀ j : Fin d, ZMod (m j) := fun j ↦ Pi.single j 1

/-- The directions of the time-split torus: `μ ↦ 0` (time), `μ.succAbove j ↦ j.succ`. -/
def timeSplitDirs (μ : Fin (d + 1)) : Fin (d + 1) ≃ Fin (d + 1) :=
  (finSuccEquiv' μ).trans (finSuccEquiv d).symm

@[simp] theorem timeSplitDirs_self (μ : Fin (d + 1)) : timeSplitDirs μ μ = 0 := by
  simp [timeSplitDirs, finSuccEquiv'_at]

@[simp] theorem timeSplitDirs_succAbove (μ : Fin (d + 1)) (j : Fin d) :
    timeSplitDirs μ (μ.succAbove j) = j.succ := by
  simp [timeSplitDirs, finSuccEquiv'_succAbove]

variable (𝔫 : Fin (d + 1) → ℕ) (μ : Fin (d + 1)) {n : ℕ} (m : Fin d → ℕ)
  (h₀ : 𝔫 μ = n + 2) (hm : ∀ j, 𝔫 (μ.succAbove j) = m j)

/-- **The sites of the torus split into time and space**:
`x ↦ (x_μ, (x_{μ.succAbove j})_j)`. -/
def timeSplitSites : RectTorus 𝔫 ≃ Fin (n + 2) × ∀ j : Fin d, ZMod (m j) where
  toFun x := ((ZMod.finEquiv (n + 2)).symm (ZMod.ringEquivCongr h₀ (x μ)),
    fun j ↦ ZMod.ringEquivCongr (hm j) (x (μ.succAbove j)))
  invFun y := Fin.insertNth μ ((ZMod.ringEquivCongr h₀).symm (ZMod.finEquiv (n + 2) y.1))
    fun j ↦ (ZMod.ringEquivCongr (hm j)).symm (y.2 j)
  left_inv x := by
    refine Fin.insertNth_eq_iff.2 ⟨?_, ?_⟩
    · simp
    · funext j
      simp [Fin.removeNth]
  right_inv y := by
    ext
    · simp
    · simp

theorem timeSplitSites_add (x x' : RectTorus 𝔫) :
    timeSplitSites 𝔫 μ m h₀ hm (x + x') =
      timeSplitSites 𝔫 μ m h₀ hm x + timeSplitSites 𝔫 μ m h₀ hm x' := by
  ext
  · simp [timeSplitSites]
  · simp [timeSplitSites]

theorem timeSplitSites_rectUnit (ν : Fin (d + 1)) :
    timeSplitSites 𝔫 μ m h₀ hm (rectUnit 𝔫 ν) =
      layerUnit (n := n) (crossUnit m) (timeSplitDirs μ ν) := by
  rcases Fin.eq_self_or_eq_succAbove μ ν with rfl | ⟨j, rfl⟩
  · rw [timeSplitDirs_self, layerUnit_zero]
    ext
    · simp [timeSplitSites, rectUnit]
    · simp [timeSplitSites, rectUnit, Fin.succAbove_ne]
  · rw [timeSplitDirs_succAbove, layerUnit_succ]
    ext k
    · simp [timeSplitSites, rectUnit, (Fin.succAbove_ne μ j).symm]
    · simp only [timeSplitSites, rectUnit, crossUnit, Equiv.coe_fn_mk]
      by_cases hk : k = j
      · subst hk
        simp
      · simp [hk]

/-- **The time split as a lattice isometry**, with all signs `+1`. -/
def timeSplit : CubicalCochain.LatticeIsometry (rectUnit 𝔫) (layerUnit (n := n) (crossUnit m)) :=
  { timeSplitSites 𝔫 μ m h₀ hm with
    dirs := timeSplitDirs μ
    sign := fun _ ↦ 1
    map_add_step := fun x ν ↦ by
      change timeSplitSites 𝔫 μ m h₀ hm (x + rectUnit 𝔫 ν) = _
      rw [timeSplitSites_add, timeSplitSites_rectUnit, Units.val_one, one_zsmul]
      rfl }

/-! ### The concrete transfer operators -/

section Operators

variable {S : Type*} [AddCommGroup S] [Fintype S] {k : ℕ} (es : Fin k → S)
  {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (ν : Measure G) [IsProbabilityMeasure ν]
  {f : LatticePlaquette (Fin (n + 2) × S) (Fin (k + 1)) → G → ℂ} (hf : ∀ P, Measurable (f P))
  {C : ℝ} (hC : ∀ P g, ‖f P g‖ ≤ C)

include hf hC in
theorem memLp_layerKernel (t : Fin (n + 2)) :
    MemLp (layerKernel es ν f t) 2 ((Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν).prod
      (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν)) :=
  MemLp.of_bound (stronglyMeasurable_layerKernel es ν hf t).aestronglyMeasurable _
    (ae_of_all _ fun q ↦ norm_layerKernel_le es ν hC t q)

omit [IsProbabilityMeasure ν] in
include hf hC in
theorem memLp_top_layerWeight (t : Fin (n + 2)) :
    MemLp (layerWeight es f t) ∞ (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν) :=
  Lp.memLp_top_of_norm_le (measurable_layerWeight es hf t).aestronglyMeasurable
    (norm_layerWeight_le es hC t)

/-- **The transfer operator** `K_t` between the layers `t` and `t + 1`: the integral operator of
the transfer kernel ([Y] (6.3)). -/
def layerTransferOp (t : Fin (n + 2)) :
    Lp ℂ 2 (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν) →L[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν) :=
  integralOperator (layerKernel es ν f t) (memLp_layerKernel es ν hf hC t)

/-- **The layer operator** `M_t`: the multiplication by the weight of the spatial plaquettes of
the layer `t`. -/
def layerWeightOp (t : Fin (n + 2)) :
    Lp ℂ 2 (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν) →L[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν) :=
  Lp.mulOfMemLpTop 2 _ (layerWeight es f t) (memLp_top_layerWeight es ν hf hC t)

theorem hasL2Kernel_layerTransferOp (t : Fin (n + 2)) :
    HasL2Kernel (layerTransferOp es ν hf hC t) (layerKernel es ν f t) :=
  hasL2Kernel_integralOperator _ _

omit [IsProbabilityMeasure ν] in
theorem coeFn_layerWeightOp (t : Fin (n + 2))
    (g : Lp ℂ 2 (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν)) :
    (layerWeightOp es ν hf hC t g : (LatticeLink S (Fin k) → G) → ℂ) =ᵐ[Measure.pi fun _ ↦ ν]
      fun x ↦ layerWeight es f t x * g x :=
  Lp.coeFn_mulOfMemLpTop _ _ g

/-- **[Y] (6.4) on the layered lattice with the concrete operators**:
`Z = Tr (M₀ K₀ ⋯ M_{n+1} K_{n+1})`. -/
theorem integral_prod_plaquette_eq_tsum_inner_layerOp {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (Measure.pi fun _ : LatticeLink S (Fin k) ↦ ν))) :
    ∫ U, ∏ P, f P (plaquetteHolonomy (layerUnit es) U P) ∂(Measure.pi fun _ ↦ ν) =
      ∑' j, ⟪b j, (List.ofFn fun t ↦
        layerWeightOp es ν hf hC t ∘L layerTransferOp es ν hf hC t).prod (b j)⟫_ℂ :=
  integral_prod_plaquette_eq_tsum_inner es ν hf hC _ _ (hasL2Kernel_layerTransferOp es ν hf hC)
    (coeFn_layerWeightOp es ν hf hC) b

omit [IsProbabilityMeasure ν] in
/-- The layer operator depends only on the weights of the spatial plaquettes of the layer, on
layered lattices of any two time extents. -/
theorem layerWeightOp_congr {n' : ℕ}
    {f' : LatticePlaquette (Fin (n' + 2) × S) (Fin (k + 1)) → G → ℂ}
    (hf' : ∀ P, Measurable (f' P)) {C' : ℝ} (hC' : ∀ P g, ‖f' P g‖ ≤ C') {t : Fin (n + 2)}
    {t' : Fin (n' + 2)} (h : ∀ q, f (spatialPlaquette t q) = f' (spatialPlaquette t' q)) :
    layerWeightOp es ν hf hC t = layerWeightOp es ν hf' hC' t' := by
  unfold layerWeightOp
  congr 1
  funext u
  simp only [layerWeight, h]

/-- The transfer operator depends only on the weights of the time-like plaquettes between the two
layers, on layered lattices of any two time extents. -/
theorem layerTransferOp_congr {n' : ℕ}
    {f' : LatticePlaquette (Fin (n' + 2) × S) (Fin (k + 1)) → G → ℂ}
    (hf' : ∀ P, Measurable (f' P)) {C' : ℝ} (hC' : ∀ P g, ‖f' P g‖ ≤ C') {t : Fin (n + 2)}
    {t' : Fin (n' + 2)} (h : ∀ b, f (timePlaquette t b) = f' (timePlaquette t' b)) :
    layerTransferOp es ν hf hC t = layerTransferOp es ν hf' hC' t' := by
  unfold layerTransferOp
  congr 1
  funext q
  simp only [layerKernel, layerTimeWeight, h]

end Operators

/-! ### The Wilson torus -/

section Torus

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (ν : Measure G) [IsProbabilityMeasure ν] [∀ ν, NeZero (𝔫 ν)] [∀ j, NeZero (m j)]

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- **The Wilson partition function of the torus in layers**: for plaquette weights invariant
under inversion, the partition function of the torus is that of the layered lattice with time
`μ`, the weights read through the time split. -/
theorem integral_prod_plaquette_rectTorus_eq_layer
    {f : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)) → G → ℂ} (hinv : ∀ p g, f p g⁻¹ = f p g) :
    ∫ U, ∏ p, f p (plaquetteHolonomy (rectUnit 𝔫) U p) ∂(Measure.pi fun _ ↦ ν) =
      ∫ V, ∏ q, f ((timeSplit 𝔫 μ m h₀ hm).plaquetteEquiv.symm q)
        (plaquetteHolonomy (layerUnit (crossUnit m)) V q) ∂(Measure.pi fun _ ↦ ν) := by
  have h := (timeSplit 𝔫 μ m h₀ hm).integral_prod_plaquette_comp_plaquetteEquiv
    (fun _ ↦ rfl) ν (f := fun q ↦ f ((timeSplit 𝔫 μ m h₀ hm).plaquetteEquiv.symm q))
    fun q g ↦ hinv _ g
  simp only [Equiv.symm_apply_apply] at h
  exact h

/-- **[Y] (6.4) on the Wilson torus**: for measurable, bounded plaquette weights invariant under
inversion, the partition function of the rectangular torus is, in the direction `μ`, the trace
`Tr (M₀ K₀ ⋯ M_{n+1} K_{n+1})` of the layer and transfer operators of the layered lattice. -/
theorem integral_prod_plaquette_rectTorus_eq_tsum_inner
    {f : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)) → G → ℂ} (hf : ∀ p, Measurable (f p))
    {C : ℝ} (hC : ∀ p g, ‖f p g‖ ≤ C) (hinv : ∀ p g, f p g⁻¹ = f p g) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ
      (Lp ℂ 2 (Measure.pi fun _ : LatticeLink (∀ j : Fin d, ZMod (m j)) (Fin d) ↦ ν))) :
    ∫ U, ∏ p, f p (plaquetteHolonomy (rectUnit 𝔫) U p) ∂(Measure.pi fun _ ↦ ν) =
      ∑' j, ⟪b j, (List.ofFn fun t ↦
        layerWeightOp (crossUnit m) ν (fun q ↦ hf ((timeSplit 𝔫 μ m h₀ hm).plaquetteEquiv.symm q))
          (fun _ ↦ hC _) t ∘L
        layerTransferOp (crossUnit m) ν
          (fun q ↦ hf ((timeSplit 𝔫 μ m h₀ hm).plaquetteEquiv.symm q)) (fun _ ↦ hC _) t).prod
        (b j)⟫_ℂ := by
  rw [integral_prod_plaquette_rectTorus_eq_layer 𝔫 μ m h₀ hm ν hinv]
  exact integral_prod_plaquette_eq_tsum_inner_layerOp (crossUnit m) ν _ _ b

end Torus

end LatticeGauge
