/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Symmetry
public import GibbsMeasure.Mathlib.Data.ENNReal.TsumPi
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.MeasureTheory.Function.Floor
public import GibbsMeasure.Mathlib.Analysis.Complex.NonnegParts

/-!
# Real translations of the configurations and the densities of their images

The configurations `Configuration e r k` (`AbelianGauge.Configuration`) form an abelian group,
the quotient of `C^k(ℝ) × Z^{k+1}(ℤ)` by the integer shifts `(A, z) ↦ (A + r n, z - d n)`, with
the translation-invariant measure `∑_z ∫_{[0, r)^{k-cells}} dA`. The real cochains act on it by
the **real translations** `realShift x = [x, 0]`, which change the field strength by `d x`.

The image of a measure `h(x) dx` on the real cochains under `realShift` has a density with
respect to the configuration measure, the **fibre density**
`h^♯[A, z] = ∑_{n : d n = z} h(A + r n)` (`fibreDensity`, Mathlib's automorphization of
`h ⊗ δ₀`): for measurable `φ, h ≥ 0`,

`∫ φ h^♯ = ∫ φ(realShift x) h(x) dx` (`lintegral_mul_fibreDensity`).

This is the unfolding of the configuration integral along the real translations. For a time
slice of a lattice gauge field it turns the electric Gaussian `∏_b g(A'_b - A_b)` between two
consecutive slices, summed over the electric integers compatible with the two magnetic fluxes,
into the translation kernel `g^♯(c' - c)` on the slice configurations; the transfer operators of
the slice are then convolutions on the group of slice configurations.

## Main results

* `realShift`, `fieldStrength_realShift`, `measurable_realShift`.
* `fibreDensity`, `fibreDensity_mk` (the fibre sum), `measurable_fibreDensity`.
* `lintegral_mul_fibreDensity` (the unfolding identity) and `lintegral_fibreDensity`
  (`∫ h^♯ = ∫ h`).
* `fibreDensity_le_tsum`: `h^♯[A, z] ≤ ∑_n h(A + r n)`, the bound by the full lattice
  periodization, and `fibreDensity_le_prod` for product functions.
* `lintegral_fibreDensity_sub_sq_le`: `∫ (h^♯(c - c'))² dc ≤ (sup h^♯) ∫ h` for every `c'`:
  translation kernels with a bounded integrable fibre density are uniformly square integrable
  in each variable.
* **Complex fibre densities** (`cfibreDensity`, `cfibreDensity_mk`): `h^♯[A, z] = ∑_{n : d n = z}
  h(A + r n)` for complex `h`; bounded by the fibre density of `‖h‖` (`enorm_cfibreDensity_le`),
  the combination of the fibre densities of the nonnegative parts of `h` where that is finite
  (`cfibreDensity_eq_sum_nnPart`), and the density of the image of `h(x) dx`: the unfolding
  identity `∫ φ h^♯ = ∫ φ(realShift x) h(x) dx` (`integral_mul_cfibreDensity`, from the identity
  of measures `withDensity_fibreDensity`).

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §5.1: the periodized Gaussian `g̃_{1/2}` on the slice quotient and its majorant `ĝ`
  in the proof of `eq:slab-shifted-hs`.
-/

@[expose] public section

open MeasureTheory CubicalCochain Set
open scoped ENNReal

namespace AbelianGauge

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {r : ℝ} {k : ℕ}

/-! ### The representative in the box and the measurable group operations -/

variable (r) in
/-- The integer shift of a real cochain into the box `[0, r)^{k-cells}`: `-⌊A(b) / r⌋`. -/
noncomputable def boxShift (A : CubicalCell X ι k → ℝ) : CubicalCell X ι k → ℤ :=
  fun b ↦ -⌊A b / r⌋

omit [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] in
theorem measurable_boxShift : Measurable (boxShift (X := X) (ι := ι) (k := k) r) :=
  measurable_pi_iff.2 fun b ↦ (Measurable.floor (R := ℝ)
    (f := fun A : CubicalCell X ι k → ℝ ↦ A b / r)
    ((measurable_pi_apply (X := fun _ : CubicalCell X ι k ↦ ℝ) b).div_const r)).neg

omit [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] in
theorem boxShift_add_mul (hr : r ≠ 0) (A : CubicalCell X ι k → ℝ) (m : CubicalCell X ι k → ℤ) :
    boxShift r (fun b ↦ A b + r * m b) = boxShift r A - m := by
  funext b
  simp only [boxShift, Pi.sub_apply]
  rw [show (A b + r * m b) / r = A b / r + (m b : ℤ) by field_simp, Int.floor_add_intCast]
  ring

variable (e r k) in
/-- **The representative in the box** `[0, r)^{k-cells}` of a configuration. -/
noncomputable def boxRep (c : Configuration e r k) :
    (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) :=
  c.out + integerShift e r k (boxShift r c.out.1)

omit [Fintype X] in
theorem boxRep_mk (hr : r ≠ 0) (p : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) :
    boxRep e r k (p : Configuration e r k) = p + integerShift e r k (boxShift r p.1) := by
  have h : ((Quotient.out (p : Configuration e r k) :
      (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) : Configuration e r k) = p :=
    Quotient.out_eq _
  obtain ⟨m, hm⟩ : ∃ m, Quotient.out (p : Configuration e r k) = p + integerShift e r k m := by
    rw [QuotientAddGroup.eq] at h
    obtain ⟨m, hm⟩ := AddMonoidHom.mem_range.1 (neg_mem h)
    refine ⟨m, ?_⟩
    rw [hm, neg_add_rev, neg_neg]
    abel
  rw [boxRep, hm]
  have h1 : (p + integerShift e r k m).1 = fun b ↦ p.1 b + r * m b := by
    funext b
    simp
  rw [h1, boxShift_add_mul hr, map_sub]
  abel

omit [Fintype X] in
@[simp]
theorem mk_boxRep (c : Configuration e r k) : (boxRep e r k c : Configuration e r k) = c := by
  have h0 : ((integerShift e r k (boxShift r c.out.1) :
      (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) : Configuration e r k) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 ⟨_, rfl⟩
  rw [boxRep, QuotientAddGroup.mk_add, h0, add_zero]
  exact Quotient.out_eq c

omit [Fintype X] in
/-- Addition of representatives is measurable. -/
theorem measurable_add_rep [Finite X] {β : Type*} [MeasurableSpace β]
    {f g : β → (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x ↦ f x + g x :=
  ((measurable_fst.comp hf).add (measurable_fst.comp hg)).prodMk
    ((measurable_of_countable fun q : cocycles ℤ e (k + 1) × cocycles ℤ e (k + 1) ↦
      q.1 + q.2).comp ((measurable_snd.comp hf).prodMk (measurable_snd.comp hg)))

omit [Fintype X] in
/-- Subtraction of representatives is measurable. -/
theorem measurable_sub_rep [Finite X] {β : Type*} [MeasurableSpace β]
    {f g : β → (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x ↦ f x - g x :=
  ((measurable_fst.comp hf).sub (measurable_fst.comp hg)).prodMk
    ((measurable_of_countable fun q : cocycles ℤ e (k + 1) × cocycles ℤ e (k + 1) ↦
      q.1 - q.2).comp ((measurable_snd.comp hf).prodMk (measurable_snd.comp hg)))

omit [Fintype X] in
theorem measurable_boxRep [Finite X] (hr : r ≠ 0) : Measurable (boxRep e r k) := by
  have hm : Measurable fun p : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦
      p + integerShift e r k (boxShift r p.1) := by
    refine measurable_add_rep measurable_id (Measurable.prodMk ?_ ?_)
    · exact measurable_pi_iff.2 fun b ↦ measurable_const.mul (measurable_from_top.comp
        ((measurable_pi_apply b).comp (measurable_boxShift.comp measurable_fst)))
    · exact (measurable_of_countable (fun n : CubicalCell X ι k → ℤ ↦
        -(⟨coboundary e k n, mem_cocycles_iff.2 (coboundary_coboundary n)⟩ :
          cocycles ℤ e (k + 1)))).comp (measurable_boxShift.comp measurable_fst)
  refine measurable_from_quotient.2 ?_
  convert hm using 1
  funext p
  exact boxRep_mk hr p

omit [Fintype X] in
/-- **Subtraction of configurations is measurable.** -/
theorem measurable_sub_configuration [Finite X] (hr : r ≠ 0) :
    Measurable fun p : Configuration e r k × Configuration e r k ↦ p.1 - p.2 := by
  have h : (fun p : Configuration e r k × Configuration e r k ↦ p.1 - p.2) =
      fun p ↦ ((boxRep e r k p.1 - boxRep e r k p.2 :
        (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) : Configuration e r k) := by
    funext p
    rw [QuotientAddGroup.mk_sub, mk_boxRep, mk_boxRep]
  rw [h]
  exact measurable_mk.comp (measurable_sub_rep ((measurable_boxRep hr).comp measurable_fst)
    ((measurable_boxRep hr).comp measurable_snd))

/-! ### Real translations -/

variable (e r k) in
/-- **The real translations** of the configurations, `x ↦ [x, 0]`. -/
def realShift : (CubicalCell X ι k → ℝ) →+ Configuration e r k :=
  (QuotientAddGroup.mk' (integerShift e r k).range).comp (AddMonoidHom.inl _ _)

omit [Fintype X] in
theorem realShift_apply (x : CubicalCell X ι k → ℝ) :
    realShift e r k x = ((x, (0 : cocycles ℤ e (k + 1))) : Configuration e r k) :=
  rfl

omit [Fintype X] in
/-- A real translation changes the field strength by `d x`. -/
@[simp]
theorem fieldStrength_realShift (x : CubicalCell X ι k → ℝ) :
    fieldStrength e r k (realShift e r k x) = coboundary e k x := by
  ext σ
  simp [realShift_apply]

omit [Fintype X] in
theorem measurable_realShift : Measurable (realShift e r k) :=
  measurable_mk.comp (measurable_id.prodMk measurable_const)

/-! ### The fibre density -/

variable (e r k) in
/-- **The fibre density** of `h ≥ 0` on the real cochains: the automorphization of `h ⊗ δ₀`,
`h^♯[A, z] = ∑_{n : d n = z} h(A + r n)` (`fibreDensity_mk`). It is the density of the image of
`h(x) dx` under `realShift` (`lintegral_mul_fibreDensity`). -/
noncomputable def fibreDensity (h : (CubicalCell X ι k → ℝ) → ℝ≥0∞) :
    Configuration e r k → ℝ≥0∞ :=
  QuotientAddGroup.automorphize fun p : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦
    if p.2 = 0 then h p.1 else 0

omit [Fintype X] in
/-- The integer shifts are injective for `r ≠ 0`. -/
theorem integerShift_injective (hr : r ≠ 0) : Function.Injective (integerShift e r k) := by
  intro n m h
  funext b
  have h1 := congrFun (congrArg Prod.fst h) b
  simp only [integerShift_apply] at h1
  exact_mod_cast mul_left_cancel₀ hr h1

omit [Fintype X] in
/-- The integer cochains parametrize the integer shifts. -/
noncomputable def integerShiftEquiv (hr : r ≠ 0) :
    (CubicalCell X ι k → ℤ) ≃ (integerShift e r k).range.op :=
  Equiv.ofBijective (fun n ↦ ⟨AddOpposite.op (integerShift e r k n), op_integerShift_mem n⟩)
    ⟨fun n m h ↦ integerShift_injective hr (AddOpposite.op_injective (congrArg Subtype.val h)),
      fun g ↦ by
        obtain ⟨m, hm⟩ := AddMonoidHom.mem_range.1 (AddSubgroup.mem_op.1 g.2)
        exact ⟨m, Subtype.ext (by simp [hm])⟩⟩

/-- **The fibre sum**: `h^♯[A, z] = ∑_{n : d n = z} h(A + r n)`. -/
theorem fibreDensity_mk (hr : r ≠ 0) (h : (CubicalCell X ι k → ℝ) → ℝ≥0∞)
    (A : CubicalCell X ι k → ℝ) (z : cocycles ℤ e (k + 1)) :
    fibreDensity e r k h ((A, z) : Configuration e r k) =
      ∑' n : CubicalCell X ι k → ℤ,
        if (z : CubicalCell X ι (k + 1) → ℤ) = coboundary e k n then
          h (fun b ↦ A b + r * n b) else 0 := by
  change ∑' g : (integerShift e r k).range.op, _ = _
  rw [← (integerShiftEquiv hr).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  change (if z + -(⟨coboundary e k n, _⟩ : cocycles ℤ e (k + 1)) = 0 then
    h ((A, z) + integerShift e r k n).1 else 0) = _
  have hz : z + -(⟨coboundary e k n, mem_cocycles_iff.2 (coboundary_coboundary n)⟩ :
      cocycles ℤ e (k + 1)) = 0 ↔ (z : CubicalCell X ι (k + 1) → ℤ) = coboundary e k n := by
    rw [← sub_eq_add_neg, sub_eq_zero, Subtype.ext_iff]
  simp only [hz]
  rfl

theorem measurable_fibreDensity {h : (CubicalCell X ι k → ℝ) → ℝ≥0∞}
    (hh : Measurable h) : Measurable (fibreDensity e r k h) := by
  have := countable_range_integerShift_op e r k (ι := ι) (X := X)
  refine measurable_from_quotient.2 ?_
  change Measurable fun p : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦
    ∑' g : (integerShift e r k).range.op, (fun q : (CubicalCell X ι k → ℝ) ×
      cocycles ℤ e (k + 1) ↦ if q.2 = 0 then h q.1 else 0) (g +ᵥ p)
  refine Measurable.tsum fun g ↦ ?_
  have hf : Measurable fun q : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦
      if q.2 = 0 then h q.1 else 0 :=
    Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) (hh.comp measurable_fst)
      measurable_const
  exact hf.comp (measurable_id.add_const _)

/-- **The unfolding identity**: the fibre density is the density of the image of `h(x) dx`
under the real translations, `∫ φ h^♯ = ∫ φ(realShift x) h(x) dx`. -/
theorem lintegral_mul_fibreDensity (hr : 0 < r) {φ : Configuration e r k → ℝ≥0∞}
    (hφ : Measurable φ) {h : (CubicalCell X ι k → ℝ) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ c, φ c * fibreDensity e r k h c = ∫⁻ x, φ (realShift e r k x) * h x := by
  set ν := (volume : Measure (CubicalCell X ι k → ℝ)).prod
    (Measure.count : Measure (cocycles ℤ e (k + 1)))
  have := countable_range_integerShift_op e r k (ι := ι) (X := X)
  have : ν.IsAddRightInvariant := Measure.prod.instIsAddRightInvariant
  set f : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) → ℝ≥0∞ :=
    fun q ↦ if q.2 = 0 then h q.1 else 0 with hfdef
  have hf : Measurable f :=
    Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) (hh.comp measurable_fst)
      measurable_const
  set F : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) → ℝ≥0∞ :=
    fun q ↦ φ (q : Configuration e r k) * f q with hFdef
  have hF : Measurable F := (hφ.comp measurable_mk).mul hf
  have hfd := isAddFundamentalDomain (e := e) (k := k) hr
  -- the left side is an integral over the fundamental box
  have h1 : ∫⁻ c, φ c * fibreDensity e r k h c =
      ∫⁻ q in (univ.pi fun _ ↦ Ico 0 r) ×ˢ univ, ∑' g : (integerShift e r k).range.op,
        F (g +ᵥ q) ∂ν := by
    rw [lintegral_eq_setLIntegral hr hfd (Φ := fun c ↦ φ c * fibreDensity e r k h c)
      (hφ.mul (measurable_fibreDensity hh))]
    refine setLIntegral_congr_fun ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).prod
      MeasurableSet.univ) fun q _ ↦ ?_
    simp only [hFdef]
    have hmk : ∀ g : (integerShift e r k).range.op,
        ((g +ᵥ q : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) : Configuration e r k) =
          (q : Configuration e r k) := fun g ↦ by
      rw [QuotientAddGroup.eq]
      change -(q + AddOpposite.unop (g : _)) + q ∈ (integerShift e r k).range
      rw [neg_add_rev, neg_add_cancel_right]
      exact neg_mem (AddSubgroup.mem_op.1 g.2)
    simp only [hmk, ENNReal.tsum_mul_left]
    rfl
  -- unfold over the translates of the box
  have h2 : ∫⁻ q in (univ.pi fun _ ↦ Ico 0 r) ×ˢ univ, ∑' g : (integerShift e r k).range.op,
      F (g +ᵥ q) ∂ν = ∫⁻ q, F q ∂ν := by
    rw [lintegral_tsum (μ := ν.restrict ((univ.pi fun _ ↦ Ico 0 r) ×ˢ univ))
      (f := fun g q ↦ F (g +ᵥ q)) fun g ↦ (hF.comp (measurable_const_vadd g)).aemeasurable]
    exact (hfd.lintegral_eq_tsum'' F).symm
  -- the counting measure keeps the zero flux
  have h3 : ∫⁻ q, F q ∂ν = ∫⁻ x, φ (realShift e r k x) * h x := by
    rw [lintegral_prod _ hF.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    rw [lintegral_count]
    simp only [hFdef, hfdef, mul_ite, mul_zero]
    rw [tsum_ite_eq (0 : cocycles ℤ e (k + 1))]
    rfl
  rw [h1, h2, h3]

/-- **`∫ h^♯ = ∫ h`**. -/
theorem lintegral_fibreDensity (hr : 0 < r) {h : (CubicalCell X ι k → ℝ) → ℝ≥0∞}
    (hh : Measurable h) : ∫⁻ c, fibreDensity e r k h c = ∫⁻ x, h x := by
  simpa using lintegral_mul_fibreDensity hr (φ := fun _ ↦ 1) measurable_const hh

/-- **Translating the argument by a real translation translates the function**:
`h^♯(d - [x, 0]) = (h(· - x))^♯(d)`. -/
theorem fibreDensity_sub_realShift (hr : r ≠ 0) (h : (CubicalCell X ι k → ℝ) → ℝ≥0∞)
    (d : Configuration e r k) (x : CubicalCell X ι k → ℝ) :
    fibreDensity e r k h (d - realShift e r k x) = fibreDensity e r k (fun y ↦ h (y - x)) d := by
  induction d using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    rw [realShift_apply, ← QuotientAddGroup.mk_sub, Prod.mk_sub_mk, sub_zero, fibreDensity_mk hr,
      fibreDensity_mk hr]
    refine tsum_congr fun n ↦ ?_
    congr 2
    funext b
    simp only [Pi.sub_apply]
    ring

/-- The fibre density is linear: `(a h)^♯ = a h^♯`. -/
theorem fibreDensity_const_mul (hr : r ≠ 0) (a : ℝ≥0∞) (h : (CubicalCell X ι k → ℝ) → ℝ≥0∞)
    (d : Configuration e r k) :
    fibreDensity e r k (fun y ↦ a * h y) d = a * fibreDensity e r k h d := by
  induction d using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    rw [fibreDensity_mk hr, fibreDensity_mk hr, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    split_ifs <;> simp

/-- **The fibre density is monotone.** -/
theorem fibreDensity_mono (hr : r ≠ 0) {h g : (CubicalCell X ι k → ℝ) → ℝ≥0∞}
    (hle : ∀ x, h x ≤ g x) (c : Configuration e r k) :
    fibreDensity e r k h c ≤ fibreDensity e r k g c := by
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    rw [fibreDensity_mk hr, fibreDensity_mk hr]
    exact ENNReal.tsum_le_tsum fun n ↦ by
      split_ifs
      · exact hle _
      · exact le_rfl

/-- **Tonelli for the fibre density**: `∫ (H x)^♯ dμ(x) = (∫ H x dμ(x))^♯`. -/
theorem lintegral_fibreDensity_comm (hr : r ≠ 0) {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {H : Y → (CubicalCell X ι k → ℝ) → ℝ≥0∞} (hH : Measurable (Function.uncurry H))
    (d : Configuration e r k) :
    ∫⁻ x, fibreDensity e r k (H x) d ∂μ = fibreDensity e r k (fun y ↦ ∫⁻ x, H x y ∂μ) d := by
  induction d using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    simp only [fibreDensity_mk hr]
    rw [lintegral_tsum fun n ↦ ?_]
    · refine tsum_congr fun n ↦ ?_
      split_ifs <;> simp
    · split_ifs
      · exact (hH.comp (measurable_id.prodMk measurable_const)).aemeasurable
      · exact aemeasurable_const

/-- **The bound by the full lattice periodization**: `h^♯[A, z] ≤ ∑_n h(A + r n)`. -/
theorem fibreDensity_le_tsum (hr : r ≠ 0) (h : (CubicalCell X ι k → ℝ) → ℝ≥0∞)
    (A : CubicalCell X ι k → ℝ) (z : cocycles ℤ e (k + 1)) :
    fibreDensity e r k h ((A, z) : Configuration e r k) ≤
      ∑' n : CubicalCell X ι k → ℤ, h (fun b ↦ A b + r * n b) := by
  rw [fibreDensity_mk hr]
  exact ENNReal.tsum_le_tsum fun n ↦ by split_ifs <;> simp

/-- **The fibre density of a product function** is bounded by the product of the
one-dimensional periodizations: `h^♯ ≤ ∏_b sup_y ∑_{j ∈ ℤ} g_b(y + r j)` for
`h(x) = ∏_b g_b(x_b)`. -/
theorem fibreDensity_le_prod (hr : r ≠ 0) (g : CubicalCell X ι k → ℝ → ℝ≥0∞) {C : ℝ≥0∞}
    (hg : ∀ b y, ∑' j : ℤ, g b (y + r * j) ≤ C) (c : Configuration e r k) :
    fibreDensity e r k (fun x ↦ ∏ b, g b (x b)) c ≤ C ^ Fintype.card (CubicalCell X ι k) := by
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    refine (fibreDensity_le_tsum hr _ A z).trans ?_
    refine (ENNReal.tsum_pi_prod_le_prod_tsum fun b (j : ℤ) ↦ g b (A b + r * j)).trans ?_
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod fun b _ ↦ hg b (A b)

/-- **Translation kernels are uniformly square integrable**: for every `c'`,
`∫ (h^♯(c - c'))² dc ≤ M ∫ h` when `h^♯ ≤ M`. -/
theorem lintegral_fibreDensity_sub_sq_le (hr : 0 < r) {h : (CubicalCell X ι k → ℝ) → ℝ≥0∞}
    (hh : Measurable h) {M : ℝ≥0∞} (hM : ∀ c, fibreDensity e r k h c ≤ M)
    (c' : Configuration e r k) :
    ∫⁻ c, fibreDensity e r k h (c - c') ^ 2 ≤ M * ∫⁻ x, h x := by
  have hmp := measurePreserving_add_right (e := e) (k := k) hr (-c')
  have hmeas : Measurable (fibreDensity e r k h) := measurable_fibreDensity hh
  calc ∫⁻ c, fibreDensity e r k h (c - c') ^ 2
      = ∫⁻ c, fibreDensity e r k h c ^ 2 := by
        simp only [sub_eq_add_neg]
        exact hmp.lintegral_comp (f := fun c ↦ fibreDensity e r k h c ^ 2) (hmeas.pow_const 2)
    _ ≤ ∫⁻ c, M * fibreDensity e r k h c := lintegral_mono fun c ↦ by
        rw [sq]
        exact mul_le_mul_left (hM c) _
    _ = M * ∫⁻ x, h x := by rw [lintegral_const_mul _ hmeas, lintegral_fibreDensity hr hh]

/-! ### Complex fibre densities -/

section Complex

variable (e r k) in
/-- **The fibre density of a complex function** `h` on the real cochains: the automorphization of
`h ⊗ δ₀` in `ℂ`, `h^♯[A, z] = ∑_{n : d n = z} h(A + r n)` (`cfibreDensity_mk`). When `‖h‖^♯` is
finite it is the combination of the fibre densities of the four nonnegative parts of `h`
(`cfibreDensity_eq_sum_nnPart`). -/
noncomputable def cfibreDensity (h : (CubicalCell X ι k → ℝ) → ℂ) : Configuration e r k → ℂ :=
  QuotientAddGroup.automorphize fun p : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦
    if p.2 = 0 then h p.1 else 0

/-- **The fibre sum**: `h^♯[A, z] = ∑_{n : d n = z} h(A + r n)`. -/
theorem cfibreDensity_mk (hr : r ≠ 0) (h : (CubicalCell X ι k → ℝ) → ℂ)
    (A : CubicalCell X ι k → ℝ) (z : cocycles ℤ e (k + 1)) :
    cfibreDensity e r k h ((A, z) : Configuration e r k) =
      ∑' n : CubicalCell X ι k → ℤ,
        if (z : CubicalCell X ι (k + 1) → ℤ) = coboundary e k n then
          h (fun b ↦ A b + r * n b) else 0 := by
  change ∑' g : (integerShift e r k).range.op, _ = _
  rw [← (integerShiftEquiv hr).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  change (if z + -(⟨coboundary e k n, _⟩ : cocycles ℤ e (k + 1)) = 0 then
    h ((A, z) + integerShift e r k n).1 else 0) = _
  have hz : z + -(⟨coboundary e k n, mem_cocycles_iff.2 (coboundary_coboundary n)⟩ :
      cocycles ℤ e (k + 1)) = 0 ↔ (z : CubicalCell X ι (k + 1) → ℤ) = coboundary e k n := by
    rw [← sub_eq_add_neg, sub_eq_zero, Subtype.ext_iff]
  simp only [hz]
  rfl

/-- **The complex fibre density is bounded by the fibre density of the norm.** -/
theorem enorm_cfibreDensity_le (hr : r ≠ 0) (h : (CubicalCell X ι k → ℝ) → ℂ)
    (c : Configuration e r k) :
    ‖cfibreDensity e r k h c‖ₑ ≤ fibreDensity e r k (fun x ↦ ‖h x‖ₑ) c := by
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    rw [cfibreDensity_mk hr, fibreDensity_mk hr]
    refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun n ↦ ?_)
    split_ifs <;> simp

/-- **The complex fibre density is the combination of the fibre densities of the nonnegative
parts**: `h^♯ = ∑ⱼ cⱼ (pⱼ ∘ h)^♯` (`Complex.nnPart`), where `‖h‖^♯ < ∞`. -/
theorem cfibreDensity_eq_sum_nnPart (hr : r ≠ 0) (h : (CubicalCell X ι k → ℝ) → ℂ)
    {c : Configuration e r k} (hc : fibreDensity e r k (fun x ↦ ‖h x‖ₑ) c ≠ ∞) :
    cfibreDensity e r k h c = ∑ j, Complex.nnPartCoeff j *
      ((fibreDensity e r k (fun x ↦ Complex.nnPart (h x) j) c).toReal : ℂ) := by
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    rw [fibreDensity_mk hr] at hc
    simp only [cfibreDensity_mk hr, fibreDensity_mk hr]
    set f : (CubicalCell X ι k → ℤ) → ℂ := fun n ↦
      if (z : CubicalCell X ι (k + 1) → ℤ) = coboundary e k n then
        h (fun b ↦ A b + r * n b) else 0 with hfdef
    have hpart : ∀ j n, (if (z : CubicalCell X ι (k + 1) → ℤ) = coboundary e k n then
        Complex.nnPart (h (fun b ↦ A b + r * n b)) j else 0) = Complex.nnPart (f n) j :=
      fun j n ↦ by
        simp only [hfdef]
        split_ifs <;> simp
    have hnorm : ∀ n, (if (z : CubicalCell X ι (k + 1) → ℤ) = coboundary e k n then
        ‖h (fun b ↦ A b + r * n b)‖ₑ else 0) = ‖f n‖ₑ := fun n ↦ by
      simp only [hfdef]
      split_ifs <;> simp
    simp only [hpart]
    simp only [hnorm] at hc
    have hfin : ∀ j, ∑' n, Complex.nnPart (f n) j ≠ ∞ := fun j ↦
      ne_top_of_le_ne_top hc (ENNReal.tsum_le_tsum fun n ↦ Complex.nnPart_le_enorm _ _)
    have hs : ∀ j, Summable fun n ↦ Complex.nnPartCoeff j *
        ((Complex.nnPart (f n) j).toReal : ℂ) := fun j ↦
      (Complex.summable_ofReal.2 (ENNReal.summable_toReal (hfin j))).mul_left _
    change ∑' n, f n = _
    rw [tsum_congr fun n ↦ (Complex.sum_nnPartCoeff_mul_nnPart (f n)).symm,
      Summable.tsum_finsetSum fun j _ ↦ hs j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsum_mul_left, ENNReal.tsum_toReal_eq fun n ↦ Complex.nnPart_ne_top _ _,
      Complex.ofReal_tsum]

theorem measurable_cfibreDensity (hr : r ≠ 0) {h : (CubicalCell X ι k → ℝ) → ℂ}
    (hh : Measurable h) (hfin : ∀ c, fibreDensity e r k (fun x ↦ ‖h x‖ₑ) c ≠ ∞) :
    Measurable (cfibreDensity e r k h) := by
  have heq : cfibreDensity e r k h = fun c ↦ ∑ j, Complex.nnPartCoeff j *
      ((fibreDensity e r k (fun x ↦ Complex.nnPart (h x) j) c).toReal : ℂ) :=
    funext fun c ↦ cfibreDensity_eq_sum_nnPart hr h (hfin c)
  rw [heq]
  exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (Complex.measurable_ofReal.comp
    (measurable_fibreDensity ((Complex.measurable_nnPart j).comp hh)).ennreal_toReal)

/-- **The complex fibre density of a nonnegative function** is its fibre density. -/
theorem cfibreDensity_ofReal_toReal (hr : r ≠ 0) {g : (CubicalCell X ι k → ℝ) → ℝ≥0∞}
    (hg : ∀ x, g x ≠ ∞) (c : Configuration e r k) (hc : fibreDensity e r k g c ≠ ∞) :
    cfibreDensity e r k (fun x ↦ ((g x).toReal : ℂ)) c = ((fibreDensity e r k g c).toReal : ℂ) := by
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    rw [cfibreDensity_mk hr, fibreDensity_mk hr, ENNReal.tsum_toReal_eq fun n ↦ by
      split_ifs
      · exact hg _
      · exact ENNReal.zero_ne_top, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    split_ifs <;> simp

/-- Translating the argument by a real translation translates the function:
`h^♯(d - [x, 0]) = (h(· - x))^♯(d)`. -/
theorem cfibreDensity_sub_realShift (hr : r ≠ 0) (h : (CubicalCell X ι k → ℝ) → ℂ)
    (d : Configuration e r k) (x : CubicalCell X ι k → ℝ) :
    cfibreDensity e r k h (d - realShift e r k x) =
      cfibreDensity e r k (fun y ↦ h (y - x)) d := by
  induction d using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    rw [realShift_apply, ← QuotientAddGroup.mk_sub, Prod.mk_sub_mk, sub_zero, cfibreDensity_mk hr,
      cfibreDensity_mk hr]
    refine tsum_congr fun n ↦ ?_
    congr 2
    funext b
    simp only [Pi.sub_apply]
    ring

/-- **The fibre density of a reflected function**: `h^♯(-c) = (h ∘ neg)^♯(c)`. -/
theorem cfibreDensity_neg (hr : r ≠ 0) (h : (CubicalCell X ι k → ℝ) → ℂ)
    (c : Configuration e r k) :
    cfibreDensity e r k h (-c) = cfibreDensity e r k (fun y ↦ h (-y)) c := by
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    rw [← QuotientAddGroup.mk_neg, Prod.neg_mk, cfibreDensity_mk hr, cfibreDensity_mk hr,
      ← (Equiv.neg (CubicalCell X ι k → ℤ)).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hz : ((-z : cocycles ℤ e (k + 1)) : CubicalCell X ι (k + 1) → ℤ) =
        coboundary e k (Equiv.neg _ n) ↔ (z : CubicalCell X ι (k + 1) → ℤ) = coboundary e k n := by
      rw [Equiv.neg_apply, map_neg, NegMemClass.coe_neg, neg_inj]
    rw [if_congr hz rfl rfl]
    congr 2
    funext b
    simp only [Pi.neg_apply, Equiv.neg_apply, Int.cast_neg, mul_neg]
    ring

/-- The complex fibre density is linear: `(a h)^♯ = a h^♯`. -/
theorem cfibreDensity_const_mul (hr : r ≠ 0) (a : ℂ) (h : (CubicalCell X ι k → ℝ) → ℂ)
    (c : Configuration e r k) :
    cfibreDensity e r k (fun y ↦ a * h y) c = a * cfibreDensity e r k h c := by
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    rw [cfibreDensity_mk hr, cfibreDensity_mk hr, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    split_ifs <;> simp

/-- **Conjugation**: `conj h^♯ = (conj ∘ h)^♯`. -/
theorem conj_cfibreDensity (hr : r ≠ 0) (h : (CubicalCell X ι k → ℝ) → ℂ)
    (c : Configuration e r k) :
    (starRingEnd ℂ) (cfibreDensity e r k h c) =
      cfibreDensity e r k (fun y ↦ (starRingEnd ℂ) (h y)) c := by
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    rw [cfibreDensity_mk hr, cfibreDensity_mk hr, Complex.conj_tsum]
    refine tsum_congr fun n ↦ ?_
    split_ifs <;> simp

/-- **The image of `h(x) dx` under the real translations has the density `h^♯`.** -/
theorem withDensity_fibreDensity (hr : 0 < r) {h : (CubicalCell X ι k → ℝ) → ℝ≥0∞}
    (hh : Measurable h) :
    (volume : Measure (Configuration e r k)).withDensity (fibreDensity e r k h) =
      ((volume : Measure (CubicalCell X ι k → ℝ)).withDensity h).map (realShift e r k) := by
  ext S hS
  rw [withDensity_apply _ hS, Measure.map_apply measurable_realShift hS,
    withDensity_apply _ (measurable_realShift hS), ← lintegral_indicator hS,
    ← lintegral_indicator (measurable_realShift hS)]
  have h1 := lintegral_mul_fibreDensity hr (φ := S.indicator 1) (measurable_one.indicator hS) hh
  have hL : ∀ c, S.indicator (fibreDensity e r k h) c =
      S.indicator 1 c * fibreDensity e r k h c := fun c ↦ by
    by_cases hc : c ∈ S <;> simp [hc]
  have hR : ∀ x, (realShift e r k ⁻¹' S).indicator h x =
      S.indicator 1 (realShift e r k x) * h x := fun x ↦ by
    by_cases hx : realShift e r k x ∈ S <;> simp [hx]
  simp only [hL, hR]
  exact h1

/-- **The unfolding identity for complex observables**:
`∫ φ (h^♯).toReal = ∫ φ(realShift x) h(x).toReal dx` for finite `h ≥ 0` with finite `h^♯`. -/
theorem integral_mul_toReal_fibreDensity (hr : 0 < r) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : Configuration e r k → E} (hφ : StronglyMeasurable φ)
    {h : (CubicalCell X ι k → ℝ) → ℝ≥0∞} (hh : Measurable h) (hfin : ∀ x, h x ≠ ∞)
    (hfd : ∀ c, fibreDensity e r k h c ≠ ∞) :
    ∫ c, (fibreDensity e r k h c).toReal • φ c = ∫ x, (h x).toReal • φ (realShift e r k x) := by
  have hmap : AEStronglyMeasurable φ
      (((volume : Measure (CubicalCell X ι k → ℝ)).withDensity h).map (realShift e r k)) :=
    hφ.aestronglyMeasurable
  rw [← integral_withDensity_eq_integral_toReal_smul (measurable_fibreDensity hh)
      (ae_of_all _ fun c ↦ (hfd c).lt_top), withDensity_fibreDensity hr hh,
    integral_map measurable_realShift.aemeasurable hmap,
    integral_withDensity_eq_integral_toReal_smul hh (ae_of_all _ fun x ↦ (hfin x).lt_top)]

/-- **The unfolding identity for complex fibre densities**:
`∫ φ h^♯ = ∫ φ(realShift x) h(x) dx` for bounded measurable `φ` and measurable `h` with
`∫ ‖h‖ < ∞` and `‖h‖^♯ < ∞`. -/
theorem integral_mul_cfibreDensity (hr : 0 < r) {φ : Configuration e r k → ℂ}
    (hφ : Measurable φ) {C : ℝ} (hφC : ∀ c, ‖φ c‖ ≤ C) {h : (CubicalCell X ι k → ℝ) → ℂ}
    (hh : Measurable h) (hint : ∫⁻ x, ‖h x‖ₑ ≠ ∞)
    (hfd : ∀ c, fibreDensity e r k (fun x ↦ ‖h x‖ₑ) c ≠ ∞) :
    ∫ c, φ c * cfibreDensity e r k h c = ∫ x, φ (realShift e r k x) * h x := by
  set P : Fin 4 → (CubicalCell X ι k → ℝ) → ℝ≥0∞ := fun j x ↦ Complex.nnPart (h x) j with hP
  have hPm : ∀ j, Measurable (P j) := fun j ↦ (Complex.measurable_nnPart j).comp hh
  have hPfd : ∀ j c, fibreDensity e r k (P j) c ≠ ∞ := fun j c ↦
    ne_top_of_le_ne_top (hfd c)
      (fibreDensity_mono hr.ne' (fun x ↦ Complex.nnPart_le_enorm _ _) c)
  have hPint : ∀ j, ∫⁻ x, P j x ≠ ∞ := fun j ↦
    ne_top_of_le_ne_top hint (lintegral_mono fun x ↦ Complex.nnPart_le_enorm _ _)
  have hφm : AEStronglyMeasurable φ volume := hφ.aestronglyMeasurable
  have hφm' : AEStronglyMeasurable (fun x ↦ φ (realShift e r k x)) volume :=
    (hφ.comp measurable_realShift).aestronglyMeasurable
  -- the integrable terms on both sides
  have hL : ∀ j, Integrable (fun c ↦ Complex.nnPartCoeff j *
      (φ c * ((fibreDensity e r k (P j) c).toReal : ℂ))) := fun j ↦ by
    refine Integrable.const_mul ?_ _
    refine Integrable.bdd_mul (c := C) ?_ hφm (ae_of_all _ hφC)
    refine Integrable.ofReal ?_
    refine integrable_toReal_of_lintegral_ne_top
      (measurable_fibreDensity (hPm j)).aemeasurable ?_
    rw [lintegral_fibreDensity hr (hPm j)]
    exact hPint j
  have hR : ∀ j, Integrable (fun x ↦ Complex.nnPartCoeff j *
      (φ (realShift e r k x) * ((P j x).toReal : ℂ))) := fun j ↦ by
    refine Integrable.const_mul ?_ _
    refine Integrable.bdd_mul (c := C) ?_ hφm' (ae_of_all _ fun x ↦ hφC _)
    exact (integrable_toReal_of_lintegral_ne_top (hPm j).aemeasurable (hPint j)).ofReal
  have hLeq : ∀ c, φ c * cfibreDensity e r k h c = ∑ j, Complex.nnPartCoeff j *
      (φ c * ((fibreDensity e r k (P j) c).toReal : ℂ)) := fun c ↦ by
    rw [cfibreDensity_eq_sum_nnPart hr.ne' h (hfd c), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hReq : ∀ x, φ (realShift e r k x) * h x = ∑ j, Complex.nnPartCoeff j *
      (φ (realShift e r k x) * ((P j x).toReal : ℂ)) := fun x ↦ by
    conv_lhs => rw [← Complex.sum_nnPartCoeff_mul_nnPart (h x)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp only [hLeq, hReq]
  rw [integral_finsetSum _ fun j _ ↦ hL j, integral_finsetSum _ fun j _ ↦ hR j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_const_mul]
  congr 1
  have h1 := integral_mul_toReal_fibreDensity hr hφ.stronglyMeasurable (hPm j)
    (fun x ↦ Complex.nnPart_ne_top _ _) (hPfd j)
  simp only [Complex.real_smul] at h1
  simpa only [mul_comm] using h1

end Complex

end AbelianGauge
