/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Volume loss of a set whose neighbourhood stays in its components

If a set `A` is covered by finitely many sets `C i` and a homothety of ratio `λ` maps `A ∩ C i`
into `C i`, then `|λ|^d μ(A) ≤ ∑ μ(C i)` for an additive Haar measure `μ` on a `d`-dimensional
space. When `A ∩ C i` lies in the closed ball of radius `ρ` about `c i` and its closed
`r`-thickening stays in `C i`, the homothety of ratio `1 + r/ρ` about `c i` does this; in the
sup norm the balls are cubes. This is the volume-loss lemma of the research note RS18 r3 §3.1
(3.1)–(3.2), which repairs T. Bałaban, CMP 122 (1989) 355, p. 364, (1.31) (Divergences D-i):
an arbitrary number of ancestors inside a component costs nothing.

* `MeasureTheory.Measure.ofReal_pow_mul_le_sum_of_mapsTo_homothety`: the homothety form;
* `Metric.mapsTo_homothety_cthickening`: a set in `closedBall c ρ` is mapped into its closed
  `r`-thickening by the homothety of ratio `1 + r/ρ` about `c`;
* `MeasureTheory.Measure.ofReal_pow_mul_le_sum_of_cthickening_subset`: (3.2),
  `(1 + r/ρ)^d μ(A) ≤ ∑ μ(C i)`;
* `Finset.card_mul_le_card_of_forall_add_mem`: the lattice instance on `ℤ^ι` (cells realised as
  the half-open unit cubes, research note §3.1): if every cell within sup distance `r` of a cell
  of `A` lies in `C`, and `C` lies in a box of side `a`, then `(1 + 2r/a)^{|ι|} |A| ≤ |C|`;
  `Finset.card_mul_le_card_biUnion_of_forall_add_mem`: the same over disjoint components;
* `pow_mul_le_of_forall_mul_le_succ`: iterating a loss factor along a chain (3.3); in `d = 4`,
  with boxes of side `100 a_j` and `10 a_j`-neighbourhoods the factor is `(6/5)^4 = e^{c_*}`,
  `c_* = 4 log (6/5)` (`Real.exp_four_mul_log_six_div_five`, research note (3.4)).
-/

@[expose] public section

open Set Metric Module
open scoped ENNReal

section Homothety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A homothety about the centre of a ball moves its points by at most `r`**: the homothety of
ratio `1 + r/ρ` about `c` maps a set in `closedBall c ρ` into its closed `r`-thickening. -/
theorem Metric.mapsTo_homothety_cthickening {S : Set E} {c : E} {ρ r : ℝ} (hρ : 0 < ρ)
    (hr : 0 ≤ r) (hS : S ⊆ closedBall c ρ) :
    MapsTo (AffineMap.homothety c (1 + r / ρ)) S (cthickening r S) := fun x hx ↦ by
  refine mem_cthickening_of_dist_le _ x r S hx ?_
  rw [dist_homothety_self, show (1 : ℝ) - (1 + r / ρ) = -(r / ρ) by ring, norm_neg,
    Real.norm_of_nonneg (div_nonneg hr hρ.le)]
  calc r / ρ * dist c x ≤ r / ρ * ρ := by
        gcongr
        rw [dist_comm]
        exact hS hx
    _ = r := div_mul_cancel₀ r hρ.ne'

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : MeasureTheory.Measure E)
  [μ.IsAddHaarMeasure]

namespace MeasureTheory.Measure

/-- **Volume loss, homothety form**: if `A ⊆ ⋃_{i ∈ s} C i` and the homothety of ratio `λ` about
`c i` maps `A ∩ C i` into `C i`, then `|λ|^d μ(A) ≤ ∑_{i ∈ s} μ(C i)`. -/
theorem ofReal_pow_mul_le_sum_of_mapsTo_homothety {ι : Type*} (s : Finset ι) (C : ι → Set E)
    (c : ι → E) {lam : ℝ} {A : Set E} (hA : A ⊆ ⋃ i ∈ s, C i)
    (hT : ∀ i ∈ s, MapsTo (AffineMap.homothety (c i) lam) (A ∩ C i) (C i)) :
    ENNReal.ofReal (|lam| ^ finrank ℝ E) * μ A ≤ ∑ i ∈ s, μ (C i) := by
  calc ENNReal.ofReal (|lam| ^ finrank ℝ E) * μ A
      ≤ ENNReal.ofReal (|lam| ^ finrank ℝ E) * ∑ i ∈ s, μ (A ∩ C i) := by
        gcongr
        calc μ A ≤ μ (⋃ i ∈ s, A ∩ C i) := by
              refine measure_mono ?_
              rw [← inter_iUnion₂]
              exact subset_inter subset_rfl hA
          _ ≤ ∑ i ∈ s, μ (A ∩ C i) := measure_biUnion_finset_le s _
    _ = ∑ i ∈ s, μ (AffineMap.homothety (c i) lam '' (A ∩ C i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [addHaar_image_homothety, abs_pow]
    _ ≤ ∑ i ∈ s, μ (C i) := Finset.sum_le_sum fun i hi ↦ measure_mono (hT i hi).image_subset

/-- **Volume loss** (research note RS18 r3 (3.2)): if `A ⊆ ⋃_{i ∈ s} C i`, each `A ∩ C i` lies in
`closedBall (c i) ρ`, and its closed `r`-thickening stays in `C i`, then
`(1 + r/ρ)^d μ(A) ≤ ∑_{i ∈ s} μ(C i)`. In the sup norm on `ℝ^d`, with the components in cubes of
side `C_box a` and `r a`-neighbourhoods, the factor is `(1 + 2r/C_box)^d`. -/
theorem ofReal_pow_mul_le_sum_of_cthickening_subset {ι : Type*} (s : Finset ι) (C : ι → Set E)
    (c : ι → E) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r) {A : Set E} (hA : A ⊆ ⋃ i ∈ s, C i)
    (hball : ∀ i ∈ s, A ∩ C i ⊆ closedBall (c i) ρ)
    (hN : ∀ i ∈ s, cthickening r (A ∩ C i) ⊆ C i) :
    ENNReal.ofReal ((1 + r / ρ) ^ finrank ℝ E) * μ A ≤ ∑ i ∈ s, μ (C i) := by
  have h := ofReal_pow_mul_le_sum_of_mapsTo_homothety μ s C c hA fun i hi ↦
    (mapsTo_homothety_cthickening hρ hr (hball i hi)).mono_right (hN i hi)
  rwa [abs_of_nonneg (by positivity)] at h

end MeasureTheory.Measure

end Homothety

section Lattice

variable {ι : Type*} [Fintype ι]

/-- **The half-open unit cells of `ℤ^ι` realise counting by volume**: the points of `ℝ^ι` whose
coordinatewise floor lies in a finite set `S` of cells have volume `|S|`. -/
theorem volume_preimage_floor_pi (S : Finset (ι → ℤ)) :
    MeasureTheory.volume ((fun x : ι → ℝ ↦ fun ν ↦ ⌊x ν⌋) ⁻¹' (S : Set (ι → ℤ))) = S.card := by
  have hF : Measurable fun x : ι → ℝ ↦ fun ν ↦ ⌊x ν⌋ :=
    Measurable.of_eval fun ν ↦ Int.measurable_floor.comp (measurable_pi_apply ν)
  have hcell : ∀ z : ι → ℤ, (fun x : ι → ℝ ↦ fun ν ↦ ⌊x ν⌋) ⁻¹' {z} =
      univ.pi fun ν ↦ Ico (z ν : ℝ) (z ν + 1) := fun z ↦ by
    ext x
    simp [funext_iff, Int.floor_eq_iff]
  have hS : (fun x : ι → ℝ ↦ fun ν ↦ ⌊x ν⌋) ⁻¹' (S : Set (ι → ℤ)) =
      ⋃ z ∈ S, (fun x : ι → ℝ ↦ fun ν ↦ ⌊x ν⌋) ⁻¹' {z} := by
    ext x
    simp
  rw [hS, MeasureTheory.measure_biUnion_finset]
  · simp [hcell, Real.volume_pi_Ico]
  · exact fun z _ w _ hzw ↦ disjoint_left.2 fun x hz hw ↦ hzw (hz.symm.trans hw)
  · exact fun z _ ↦ hF (measurableSet_singleton z)

/-- **Volume loss on the cells of `ℤ^ι`** (research note RS18 r3 (3.2), lattice instance): if
every cell within sup distance `r` of a cell of `A` lies in `C`, and `C` lies in the box
`y + [0, a)^ι`, then `(1 + 2r/a)^{|ι|} |A| ≤ |C|`. -/
theorem Finset.card_mul_le_card_of_forall_add_mem {A C : Finset (ι → ℤ)} {y : ι → ℤ} {a r : ℕ}
    (ha : 0 < a) (hC : ∀ x ∈ C, ∀ ν, y ν ≤ x ν ∧ x ν < y ν + a)
    (hA : ∀ x ∈ A, ∀ t : ι → ℤ, (∀ ν, |t ν| ≤ r) → x + t ∈ C) :
    (1 + 2 * r / a : ℝ) ^ Fintype.card ι * A.card ≤ C.card := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  set c : ι → ℝ := fun ν ↦ y ν + a / 2 with hc
  set lam : ℝ := 1 + 2 * r / a with hlam
  have hmaps : MapsTo (AffineMap.homothety c lam)
      ((fun x : ι → ℝ ↦ fun ν ↦ ⌊x ν⌋) ⁻¹' (A : Set (ι → ℤ)))
      ((fun x : ι → ℝ ↦ fun ν ↦ ⌊x ν⌋) ⁻¹' (C : Set (ι → ℤ))) := by
    intro x hx
    change (fun ν ↦ ⌊x ν⌋) ∈ A at hx
    change (fun ν ↦ ⌊AffineMap.homothety c lam x ν⌋) ∈ C
    set z : ι → ℤ := fun ν ↦ ⌊x ν⌋ with hz
    set w : ι → ℤ := fun ν ↦ ⌊AffineMap.homothety c lam x ν⌋ with hw
    have hzC : z ∈ C := by simpa using hA z hx 0 (by simp)
    have hwz : w = z + (w - z) := by abel
    rw [hwz]
    refine hA z hx _ fun ν ↦ ?_
    obtain ⟨hy₁, hy₂⟩ := hC z hzC ν
    have h₁ : (z ν : ℝ) ≤ x ν := Int.floor_le _
    have h₂ : x ν < z ν + 1 := Int.lt_floor_add_one _
    have h₃ : (y ν : ℝ) ≤ z ν := by exact_mod_cast hy₁
    have h₄ : (z ν : ℝ) + 1 ≤ y ν + a := by exact_mod_cast hy₂
    have hT : AffineMap.homothety c lam x ν = x ν + 2 * r / a * (x ν - (y ν + a / 2)) := by
      simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, Pi.add_apply,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hc, hlam]
      ring
    have hlo : -(r : ℝ) ≤ 2 * r / a * (x ν - (y ν + a / 2)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha']
      nlinarith
    have hhi : 2 * r / a * (x ν - (y ν + a / 2)) ≤ r := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ha']
      nlinarith
    have hw₁ : z ν - r ≤ w ν := Int.le_floor.2 (by push_cast; linarith)
    have hw₂ : w ν < z ν + r + 1 := Int.floor_lt.2 (by push_cast; linarith)
    simp only [Pi.sub_apply]
    rw [abs_le]
    constructor <;> omega
  have h := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hmaps.image_subset
  rw [MeasureTheory.Measure.addHaar_image_homothety, volume_preimage_floor_pi,
    volume_preimage_floor_pi, finrank_fintype_fun_eq_card,
    ← ENNReal.ofReal_natCast A.card, ← ENNReal.ofReal_natCast C.card,
    ← ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity),
    abs_of_nonneg (by positivity)] at h
  exact h

/-- **Volume loss on the cells of `ℤ^ι`, over components** (research note RS18 r3 (3.2)): if `A`
is covered by pairwise disjoint sets `C i`, `i ∈ s`, each in a box `y i + [0, a)^ι`, and every
cell within sup distance `r` of a cell of `A ∩ C i` lies in `C i`, then
`(1 + 2r/a)^{|ι|} |A| ≤ |⋃_{i ∈ s} C i|`. The number of cells of `A` in a component is free. -/
theorem Finset.card_mul_le_card_biUnion_of_forall_add_mem {κ : Type*} [DecidableEq (ι → ℤ)]
    (s : Finset κ) (C : κ → Finset (ι → ℤ)) (y : κ → ι → ℤ) {A : Finset (ι → ℤ)} {a r : ℕ}
    (ha : 0 < a) (hd : (s : Set κ).PairwiseDisjoint C)
    (hC : ∀ i ∈ s, ∀ x ∈ C i, ∀ ν, y i ν ≤ x ν ∧ x ν < y i ν + a)
    (hA : ∀ x ∈ A, ∃ i ∈ s, x ∈ C i)
    (hN : ∀ i ∈ s, ∀ x ∈ A, x ∈ C i → ∀ t : ι → ℤ, (∀ ν, |t ν| ≤ r) → x + t ∈ C i) :
    (1 + 2 * r / a : ℝ) ^ Fintype.card ι * A.card ≤ (s.biUnion C).card := by
  have hcard : (A.card : ℝ) ≤ ∑ i ∈ s, ((A.filter (· ∈ C i)).card : ℝ) := by
    have hsub : A ⊆ s.biUnion fun i ↦ A.filter (· ∈ C i) := fun x hx ↦ by
      obtain ⟨i, hi, hxi⟩ := hA x hx
      exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_filter.2 ⟨hx, hxi⟩⟩
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Finset.card_biUnion hd]
  push_cast
  calc (1 + 2 * r / a : ℝ) ^ Fintype.card ι * A.card
      ≤ (1 + 2 * r / a : ℝ) ^ Fintype.card ι * ∑ i ∈ s, ((A.filter (· ∈ C i)).card : ℝ) := by
        gcongr
    _ = ∑ i ∈ s, (1 + 2 * r / a : ℝ) ^ Fintype.card ι * (A.filter (· ∈ C i)).card :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ s, ((C i).card : ℝ) := Finset.sum_le_sum fun i hi ↦
        card_mul_le_card_of_forall_add_mem ha (hC i hi) fun x hx t ht ↦
          hN i hi x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2 t ht

end Lattice

/-- **Iterating a loss factor along a chain** (research note RS18 r3 (3.3)): if
`a m_j ≤ m_{j+1}` for `j < n` and `0 ≤ a`, then `a^n m_0 ≤ m_n`. -/
theorem pow_mul_le_of_forall_mul_le_succ {α : Type*} [Semiring α] [PartialOrder α] [PosMulMono α]
    {a : α} (ha : 0 ≤ a) {m : ℕ → α} {n : ℕ} (h : ∀ j < n, a * m j ≤ m (j + 1)) :
    a ^ n * m 0 ≤ m n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc a ^ (n + 1) * m 0 = a * (a ^ n * m 0) := by rw [pow_succ', mul_assoc]
      _ ≤ a * m n := mul_le_mul_of_nonneg_left (ih fun j hj ↦ h j (by omega)) ha
      _ ≤ m (n + 1) := h n (by omega)

/-- **The rate `c_* = 4 log (6/5)`** (research note RS18 r3 (3.4)): the loss factor
`(1 + 2·10/100)^4` of one transition in `d = 4` is `e^{c_*}`. -/
theorem Real.exp_four_mul_log_six_div_five :
    Real.exp (4 * Real.log (6 / 5)) = (1 + 2 * 10 / 100 : ℝ) ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  norm_num
