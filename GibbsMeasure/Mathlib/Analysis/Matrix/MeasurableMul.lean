/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Measurability of matrix products, traces and series

With the measurable structure of `Mathlib/Analysis/Matrix/MeasurableSpace.lean` (that of
`m → n → R`), products, traces and pointwise convergent series of measurable matrix-valued
functions are measurable: `Measurable.matrix_mul`, `Measurable.matrix_trace`,
`Measurable.matrix_smul`, `Measurable.matrix_tsum` (a countable family summable at every point,
entries in a pseudo-metrizable Borel space), `Measurable.matrix_list_prod_ofFn` (finite ordered
products).

Searched (pin `d13f23b7`): `Measurable.eval_matrix`, `Measurable.of_eval_matrix`
(`Mathlib/Analysis/Matrix/MeasurableSpace.lean`), `measurable_of_tendsto_metrizable'` and
`Pi.hasSum` are consumed. There is no measurability of a matrix product or of a matrix series in
Mathlib (`matrix_mul`, `matrix_trace`, `tsum` under `Mathlib/MeasureTheory` and
`Mathlib/Analysis/Matrix`: none); the carrier's model-level
`AffineSignedPerm.measurable_matrix_mul_apply` (`Model/AbelianGauge/SlabChamber.lean`) is the
entrywise form of `Measurable.matrix_mul` over `ℂ`.
-/

@[expose] public section

open Filter Topology

variable {α ι l m n R : Type*} [MeasurableSpace α] [MeasurableSpace R]

/-- **The product of measurable matrix-valued functions is measurable.** -/
theorem Measurable.matrix_mul [Fintype m] [NonUnitalNonAssocSemiring R] [MeasurableMul₂ R]
    [MeasurableAdd₂ R] {A : α → Matrix l m R} {B : α → Matrix m n R} (hA : Measurable A)
    (hB : Measurable B) : Measurable fun x ↦ A x * B x := by
  refine Measurable.of_eval_matrix _ fun i k ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun j _ ↦ hA.eval_matrix.mul hB.eval_matrix

/-- **The trace of a measurable matrix-valued function is measurable.** -/
theorem Measurable.matrix_trace [Fintype n] [AddCommMonoid R] [MeasurableAdd₂ R]
    {A : α → Matrix n n R} (hA : Measurable A) : Measurable fun x ↦ (A x).trace :=
  Finset.measurable_sum _ fun _ _ ↦ hA.eval_matrix

/-- **A scalar multiple of a measurable matrix-valued function is measurable.** -/
theorem Measurable.matrix_smul [Mul R] [MeasurableMul₂ R] {c : α → R} {A : α → Matrix m n R}
    (hc : Measurable c) (hA : Measurable A) : Measurable fun x ↦ c x • A x :=
  Measurable.of_eval_matrix _ fun _ _ ↦ hc.mul hA.eval_matrix

/-- **A pointwise convergent countable series of measurable matrix-valued functions is
measurable.** -/
theorem Measurable.matrix_tsum [Countable ι] [TopologicalSpace R] [AddCommMonoid R]
    [ContinuousAdd R] [T2Space R] [TopologicalSpace.PseudoMetrizableSpace R] [BorelSpace R]
    [MeasurableAdd₂ R] {f : ι → α → Matrix m n R} (hf : ∀ i, Measurable (f i))
    (hs : ∀ x, Summable fun i ↦ f i x) : Measurable fun x ↦ ∑' i, f i x := by
  refine Measurable.of_eval_matrix _ fun a b ↦ ?_
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset ι))
    (f := fun s x ↦ ∑ i ∈ s, f i x a b) (fun s ↦ Finset.measurable_sum s fun i _ ↦
      (hf i).eval_matrix) (tendsto_pi_nhds.2 fun x ↦ ?_)
  exact Pi.hasSum.1 (Pi.hasSum.1 (hs x).hasSum a) b

/-- **A finite ordered product of measurable square-matrix-valued functions is measurable.** -/
theorem Measurable.matrix_list_prod_ofFn {X : Type*} [Fintype X] [DecidableEq X] [Semiring R]
    [MeasurableMul₂ R] [MeasurableAdd₂ R] {N : ℕ} {A : Fin N → α → Matrix X X R}
    (hA : ∀ k, Measurable (A k)) : Measurable fun a ↦ (List.ofFn fun k ↦ A k a).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact (hA 0).matrix_mul (ih fun k ↦ hA k.succ)
