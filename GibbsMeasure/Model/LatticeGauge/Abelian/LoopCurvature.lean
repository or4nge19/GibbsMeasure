/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.ContourSum
public import GibbsMeasure.Model.LatticeGauge.Abelian.BoxPoincare
public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.ExtendFunctional

/-!
# Curvature bounds for loops and nested contour sums of abelian link fields

Quantitative counterparts of the flatness statements of `LatticeGauge.Abelian.BlockAverage`
(`pathSum_eq_zero_of_curl_eq_zero`): a link field whose curl is at most `κ` on every plaquette
has small sums around loops in small boxes, and the nested contour sums of FBM1's averaging phases
have a small loop defect between neighbouring sites.

* **The axial gauge of a box** of `ℤ^ι` (`axialSum`): the sums along the coordinate-order
  contours from a centre `c` form a potential whose increment along the link from `c + m` in the
  direction `μ` differs from `A` by at most `(∑_{ν ≠ μ} |m ν|) κ`
  (`abs_pathSum_singleton_sub_axialSum_le`). Along a word whose sites stay within `R` of `c` the
  sum of `A` is the increment of the potential up to `|w| (d - 1) R κ`, `d = |ι|`
  (`abs_pathSum_sub_axialSum_le`).
* **The axial path estimate** (`abs_pathSum_le_of_pathEnd_eq`, and at complex connections
  `norm_complexExtend_pathSumₗ_le_of_pathEnd_eq`): a word of `n` steps closing in `ℤ^ι` inside a
  box of side `2R` has sum at most `n (d - 1) R κ`.
* Coordinate-order contours stay in the box of their ends (`abs_pathEnd_take_axialWord_le`), so a
  contour average is an increment of the potential up to `|m|₁ (d - 1) R κ`
  (`abs_contourSumₗ_sub_axialSum_le`), and so is the nested contour sum below a scale `j`
  (`abs_sum_range_contourSumₗ_sub_axialSum_le`).
* **The phase defect of the nested contour sums** (`abs_nestedContourSumₗ_add_single_sub_le`,
  `abs_nestedContourSumₗ_add_single_sub_le_pow`): if `x` and `x + e_μ` lie in one block of odd side
  `L^j`, `j ≤ k`, the loop sum `τ_k(x + e_μ) - A(x, x + e_μ) - τ_k(x)` through their nested centres
  is at most `d (d - 1) / 2 · L^{2j} κ`; the contributions above the scale `j` cancel.
* **Complex fields**: a bound of a real functional by real functionals passes to their
  complex-linear extensions (`LinearMap.norm_complexExtend_le_of_abs_le`);
  `norm_complexExtend_nestedContourSumₗ_add_single_sub_le` is the complex phase defect.

The bounds rest on moving one step past a word, one plaquette per letter
(`abs_pathSum_cons_sub_append_le` of `LatticeGauge.Abelian.BoxPoincare`); the axial gauge makes
the loop bound linear in the length, where the rearrangement bound
`abs_pathSum_le_of_mem_integerBox` there is quadratic.

Fields on a quotient `X` of `ℤ^ι` are pulled back along the quotient map `p` (`pathSum_comp`,
`contourSumₗ_comp`, `nestedContourSumₗ_apply_eq`, `curl_comp`); the hypotheses are on words and
blocks of `ℤ^ι`, so no condition on the topology of `X` enters.

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §7, proof of Proposition 7.1 (`prop:rg-reconstruction-estimate`): the axial path
  estimate and eq:rg-reconstruction-phase-defect.
* FBM1: *Chamber fermion locality and local integration*, §1 (the averaging phases).
-/

@[expose] public section

noncomputable section

open Finset Function

namespace LatticeGauge.Abelian

variable {X ι : Type*}

/-- **Path sums pull back along additive maps**: the sum of `A` along a path of the steps `f ∘ e`
from `f y` is the sum of the pulled-back field along the same word from `y`. -/
theorem pathSum_comp {Y : Type*} [AddGroup X] [AddGroup Y] (f : Y →+ X) (e : ι → Y)
    (A : LatticeLink X ι → ℝ) (y : Y) (w : List (ι × Bool)) :
    pathSum (f ∘ e) A (f y) w = pathSum e (fun l ↦ A ⟨f l.site, l.dir⟩) y w := by
  induction w generalizing y with
  | nil => rfl
  | cons s w ih =>
    have ht : stepTarget (f ∘ e) (f y) s = f (stepTarget e y s) := by
      obtain ⟨μ, _ | _⟩ := s <;> simp [stepTarget]
    rw [pathSum_cons, pathSum_cons, ht, ih]
    obtain ⟨μ, _ | _⟩ := s <;> simp


/-! ### The axial gauge of a box of `ℤ^ι` -/

section Axial

variable [LinearOrder ι] [Fintype ι] [DecidableEq ι] {A : LatticeLink (ι → ℤ) ι → ℝ} {κ : ℝ}

omit [LinearOrder ι] [Fintype ι] [DecidableEq ι] in
theorem axialWord_cons (ν : ι) (o : List ι) (m : ι → ℤ) :
    axialWord (ν :: o) m = List.replicate (m ν).natAbs (ν, decide (0 ≤ m ν)) ++ axialWord o m := by
  simp [axialWord]

/-- **The axial sum** of `A` from `c` to `c + m`: the sum along the axial word of offset `m` in
the order `o`. In the order `o` it is a potential whose gradient is `A` up to curvature. -/
def axialSum (o : List ι) (c : ι → ℤ) (A : LatticeLink (ι → ℤ) ι → ℝ) (m : ι → ℤ) : ℝ :=
  pathSum (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) A c (axialWord o m)

omit [LinearOrder ι] [Fintype ι] in
@[simp]
theorem axialSum_zero (o : List ι) (c : ι → ℤ) (A : LatticeLink (ι → ℤ) ι → ℝ) :
    axialSum o c A 0 = 0 := by
  simp [axialSum]

omit [LinearOrder ι] [Fintype ι] in
theorem pathEnd_replicate_single (z : ι → ℤ) (μ : ι) (a : ℤ) :
    pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) z
      (List.replicate a.natAbs (μ, decide (0 ≤ a))) = z + a • Pi.single μ 1 := by
  rw [pathEnd_eq_add_sum, List.map_replicate, List.sum_replicate, natAbs_smul_ite]

omit [LinearOrder ι] [Fintype ι] in
/-- A straight segment of signed length `a` followed by a forward step has the sum of the segment
of signed length `a + 1`. -/
theorem pathSum_replicate_append_true (z : ι → ℤ) (μ : ι) (a : ℤ) :
    pathSum (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) A z
        (List.replicate a.natAbs (μ, decide (0 ≤ a)) ++ [(μ, true)]) =
      pathSum (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) A z
        (List.replicate (a + 1).natAbs (μ, decide (0 ≤ a + 1))) := by
  rcases le_or_gt 0 a with ha | ha
  · have h1 : (a + 1).natAbs = a.natAbs + 1 := by omega
    rw [h1, List.replicate_succ', decide_eq_true ha, decide_eq_true (by omega : (0 : ℤ) ≤ a + 1)]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = -((k : ℤ) + 1) := ⟨(-a - 1).toNat, by omega⟩
    have h1 : (-((k : ℤ) + 1)).natAbs = k + 1 := by omega
    have h2 : (-((k : ℤ) + 1) + 1).natAbs = k := by omega
    rw [h1, h2, decide_eq_false (by omega : ¬ (0 : ℤ) ≤ -((k : ℤ) + 1)), List.replicate_succ',
      List.append_assoc, pathSum_append]
    have h0 : pathSum (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) A
        (pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) z (List.replicate k (μ, false)))
        ([(μ, false)] ++ [(μ, true)]) = 0 := by
      simp [pathSum_cons, stepTarget]
    rw [h0, add_zero]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp
    · rw [decide_eq_false (by omega : ¬ (0 : ℤ) ≤ -((k : ℤ) + 1) + 1)]

/-- **The defect of the axial gauge along a forward step**: the sum of `A` along the link from
`c + m` along `μ` differs from the increment of the axial sums by at most
`(∑_{ν ≠ μ} |m ν|) κ`, if `|curl A| ≤ κ`. -/
theorem abs_pathSum_true_sub_axialSum_le (hκ : 0 ≤ κ)
    (hA : ∀ P, |curl (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) A P| ≤ κ) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (c m : ι → ℤ) (μ : ι) :
    |pathSum (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) A (c + m) [(μ, true)] -
        (axialSum o c A (m + Pi.single μ 1) - axialSum o c A m)| ≤
      ((∑ ν ∈ univ.erase μ, (m ν).natAbs : ℕ) : ℝ) * κ := by
  set E : ι → ι → ℤ := fun ν ↦ Pi.single ν 1
  obtain ⟨o₁, o₂, rfl⟩ := List.append_of_mem (ho' μ)
  have hnd : (μ :: (o₁ ++ o₂)).Nodup := List.nodup_middle.1 ho
  have hμ : μ ∉ o₁ ++ o₂ := (List.nodup_cons.1 hnd).1
  have hμ₁ : μ ∉ o₁ := fun h ↦ hμ (List.mem_append_left _ h)
  have hμ₂ : μ ∉ o₂ := fun h ↦ hμ (List.mem_append_right _ h)
  have hnd₂ : o₂.Nodup := ((List.nodup_cons.1 hnd).2.sublist (List.sublist_append_right _ _))
  set m' := m + Pi.single μ 1
  have hm' : ∀ ν, ν ≠ μ → m' ν = m ν := fun ν hν ↦ by simp [m', Pi.single_eq_of_ne hν]
  have hW₁ : axialWord o₁ m' = axialWord o₁ m :=
    axialWord_congr fun ν hν ↦ hm' ν fun h ↦ hμ₁ (h ▸ hν)
  have hW₂ : axialWord o₂ m' = axialWord o₂ m :=
    axialWord_congr fun ν hν ↦ hm' ν fun h ↦ hμ₂ (h ▸ hν)
  have hm'μ : m' μ = m μ + 1 := by simp [m']
  set W₁ := axialWord o₁ m
  set W₂ := axialWord o₂ m
  set S := List.replicate (m μ).natAbs (μ, decide (0 ≤ m μ))
  set S' := List.replicate (m μ + 1).natAbs (μ, decide (0 ≤ m μ + 1))
  have hW : axialWord (o₁ ++ μ :: o₂) m = W₁ ++ (S ++ W₂) := by
    rw [axialWord_append, axialWord_cons]
  have hW' : axialWord (o₁ ++ μ :: o₂) m' = W₁ ++ (S' ++ W₂) := by
    rw [axialWord_append, axialWord_cons, hW₁, hW₂, hm'μ]
  have hend : pathEnd E c (axialWord (o₁ ++ μ :: o₂) m) = c + m := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
    rfl
  set z₁ := pathEnd E c W₁
  have hz₂ : pathEnd E z₁ (S ++ [(μ, true)]) = pathEnd E z₁ S' := by
    rw [pathEnd_append, pathEnd_replicate_single, pathEnd_replicate_single]
    simp [E, stepTarget, add_smul, add_assoc]
  have hstep : pathSum E A (c + m) [(μ, true)] =
      pathSum E A c (axialWord (o₁ ++ μ :: o₂) m ++ [(μ, true)]) -
        pathSum E A c (axialWord (o₁ ++ μ :: o₂) m) := by
    rw [pathSum_append, hend]
    ring
  have hL : pathSum E A c (W₁ ++ (S ++ W₂) ++ [(μ, true)]) =
      pathSum E A c W₁ + pathSum E A z₁ S +
        pathSum E A (pathEnd E z₁ S) (W₂ ++ [(μ, true)]) := by
    rw [List.append_assoc, List.append_assoc, pathSum_append, pathSum_append]
    ring
  have hR : pathSum E A c (W₁ ++ (S' ++ W₂)) =
      pathSum E A c W₁ + pathSum E A z₁ (S ++ [(μ, true)]) +
        pathSum E A (pathEnd E z₁ (S ++ [(μ, true)])) W₂ := by
    rw [pathSum_append, pathSum_append, ← hz₂, pathSum_replicate_append_true]
    ring
  have hcons : pathSum E A (pathEnd E z₁ S) ((μ, true) :: W₂) =
      pathSum E A z₁ (S ++ [(μ, true)]) - pathSum E A z₁ S +
        pathSum E A (pathEnd E z₁ (S ++ [(μ, true)])) W₂ := by
    rw [pathSum_cons, pathSum_append, pathEnd_append]
    simp only [pathSum_cons, pathSum_nil, pathEnd_cons, pathEnd_nil]
    ring
  have hmove := abs_pathSum_cons_sub_append_le hA hκ (μ, true) W₂ (pathEnd E z₁ S)
  rw [abs_sub_comm] at hmove
  have hlen : (W₂.length : ℝ) ≤ ((∑ ν ∈ univ.erase μ, (m ν).natAbs : ℕ) : ℝ) := by
    have h₁ : W₂.length = ∑ ν ∈ o₂.toFinset, (m ν).natAbs := by
      rw [length_axialWord, List.sum_toFinset _ hnd₂]
    have h₂ : o₂.toFinset ⊆ univ.erase μ := fun ν hν ↦
      mem_erase.2 ⟨fun h ↦ hμ₂ (h ▸ List.mem_toFinset.1 hν), mem_univ _⟩
    exact_mod_cast h₁.trans_le (sum_le_sum_of_subset h₂)
  change |pathSum E A (c + m) [(μ, true)] -
      (pathSum E A c (axialWord (o₁ ++ μ :: o₂) m') -
        pathSum E A c (axialWord (o₁ ++ μ :: o₂) m))| ≤ _
  rw [hstep, hW, hW', hL, hR]
  calc _ = |pathSum E A (pathEnd E z₁ S) (W₂ ++ [(μ, true)]) -
        pathSum E A (pathEnd E z₁ S) ((μ, true) :: W₂)| := by
        rw [hcons]
        ring_nf
    _ ≤ W₂.length * κ := hmove
    _ ≤ _ := mul_le_mul_of_nonneg_right hlen hκ

/-- **The defect of the axial gauge along a step**, forward or backward: at most
`(∑_{ν ≠ μ} |m ν|) κ` for a step along `μ` from `c + m`. -/
theorem abs_pathSum_singleton_sub_axialSum_le (hκ : 0 ≤ κ)
    (hA : ∀ P, |curl (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) A P| ≤ κ) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (c m : ι → ℤ) (s : ι × Bool) :
    |pathSum (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) A (c + m) [s] -
        (axialSum o c A (stepTarget (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) m s) - axialSum o c A m)| ≤
      ((∑ ν ∈ univ.erase s.1, (m ν).natAbs : ℕ) : ℝ) * κ := by
  obtain ⟨μ, _ | _⟩ := s
  · set m₀ := m - Pi.single μ 1
    have h := abs_pathSum_true_sub_axialSum_le hκ hA ho ho' c m₀ μ
    have hm : m₀ + Pi.single μ 1 = m := by simp [m₀]
    have hsum : (∑ ν ∈ univ.erase μ, (m₀ ν).natAbs) = ∑ ν ∈ univ.erase μ, (m ν).natAbs :=
      sum_congr rfl fun ν hν ↦ by simp [m₀, Pi.single_eq_of_ne (ne_of_mem_erase hν)]
    rw [hm, hsum] at h
    have hl : pathSum (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) A (c + m) [(μ, false)] =
        -pathSum (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) A (c + m₀) [(μ, true)] := by
      simp [pathSum_cons, m₀, add_sub_assoc]
    have ht : stepTarget (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) m (μ, false) = m₀ := by
      simp [stepTarget, m₀]
    rw [hl, ht, ← abs_neg]
    convert h using 2
    ring
  · have ht : stepTarget (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) m (μ, true) = m + Pi.single μ 1 := by
      simp [stepTarget]
    rw [ht]
    exact abs_pathSum_true_sub_axialSum_le hκ hA ho ho' c m μ

/-- **Words in a box**: along a word from `c + m` whose sites `c + m'` before each step have
`|m' ν| ≤ R`, the sum of `A` differs from the increment of the axial sums by at most
`|w| (d - 1) R κ`. -/
theorem abs_pathSum_sub_axialSum_le (hκ : 0 ≤ κ)
    (hA : ∀ P, |curl (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) A P| ≤ κ) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (c : ι → ℤ) {R : ℕ} :
    ∀ (w : List (ι × Bool)) (m : ι → ℤ),
      (∀ k < w.length, ∀ ν, |pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) m (w.take k) ν| ≤ R) →
      |pathSum (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) A (c + m) w -
          (axialSum o c A (pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) m w) - axialSum o c A m)| ≤
        w.length * (((Fintype.card ι - 1 : ℕ) : ℝ) * R) * κ := by
  intro w
  induction w with
  | nil => intro m _; simp
  | cons s w ih =>
    intro m hm
    set E : ι → ι → ℤ := fun ν ↦ Pi.single ν 1
    set m₁ := stepTarget E m s
    have ht : stepTarget E (c + m) s = c + m₁ := by
      obtain ⟨μ, _ | _⟩ := s <;> simp [m₁, stepTarget, add_assoc, add_sub_assoc]
    have hstep := abs_pathSum_singleton_sub_axialSum_le hκ hA ho ho' c m s
    have hR0 : ((∑ ν ∈ univ.erase s.1, (m ν).natAbs : ℕ) : ℝ) ≤
        ((Fintype.card ι - 1 : ℕ) : ℝ) * R := by
      have h0 := hm 0 (by simp)
      simp only [List.take_zero, pathEnd_nil] at h0
      have hle : ∑ ν ∈ univ.erase s.1, (m ν).natAbs ≤ (univ.erase s.1).card * R := by
        refine (sum_le_card_nsmul _ _ R fun ν _ ↦ ?_).trans (by rw [smul_eq_mul])
        have := h0 ν
        rw [abs_le] at this
        omega
      rw [card_erase_of_mem (mem_univ _), card_univ] at hle
      exact_mod_cast hle
    have hih := ih m₁ fun k hk ν ↦ by
      have := hm (k + 1) (by simp only [List.length_cons]; omega) ν
      simpa [List.take_succ_cons, pathEnd_cons] using this
    have hsplit : pathSum E A (c + m) (s :: w) = pathSum E A (c + m) [s] +
        pathSum E A (c + m₁) w := by
      rw [pathSum_cons, ht, pathSum_cons, pathSum_nil, add_zero]
    have hend : pathEnd E m (s :: w) = pathEnd E m₁ w := rfl
    rw [hsplit, hend, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc _ = |(pathSum E A (c + m) [s] - (axialSum o c A m₁ - axialSum o c A m)) +
          (pathSum E A (c + m₁) w - (axialSum o c A (pathEnd E m₁ w) - axialSum o c A m₁))| := by
          ring_nf
      _ ≤ ((∑ ν ∈ univ.erase s.1, (m ν).natAbs : ℕ) : ℝ) * κ +
          w.length * (((Fintype.card ι - 1 : ℕ) : ℝ) * R) * κ :=
        (abs_add_le _ _).trans (add_le_add hstep hih)
      _ ≤ (((Fintype.card ι - 1 : ℕ) : ℝ) * R) * κ +
          w.length * (((Fintype.card ι - 1 : ℕ) : ℝ) * R) * κ := by
        gcongr
      _ = _ := by ring

omit [LinearOrder ι] [Fintype ι] in
/-- **Coordinate-order contours stay in the box of their ends**: every site of the axial word of
offset `m` from `a` lies within `R` of the origin in every coordinate when both ends do. -/
theorem abs_pathEnd_take_axialWord_le [Finite ι] {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (a m : ι → ℤ) {R : ℤ} (ha : ∀ ν, |a ν| ≤ R) (hb : ∀ ν, |a ν + m ν| ≤ R)
    (k : ℕ) (ν : ι) :
    |pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) a ((axialWord o m).take k) ν| ≤ R := by
  have := Fintype.ofFinite ι
  set g : ι × Bool → ℤ := fun s ↦ if s.1 = ν then (if s.2 then (1 : ℤ) else -1) else 0
  set l := (axialWord o m).map g
  have htot : l.sum = m ν := by
    have h := pathEnd_single_apply a (axialWord o m) ν
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one] at h
    simp only [Pi.add_apply, Int.cast_id] at h
    change a ν + m ν = a ν + l.sum at h
    omega
  have hsign : ∀ t ∈ l, (0 ≤ m ν → 0 ≤ t) ∧ (m ν < 0 → t ≤ 0) := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    obtain ⟨μ, hμ, hs'⟩ := List.mem_flatMap.1 hs
    rw [List.eq_of_mem_replicate hs']
    simp only [g]
    by_cases h : μ = ν
    · subst h
      by_cases hm : 0 ≤ m μ <;> simp [hm]
    · simp [h]
  have hpre : pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) a ((axialWord o m).take k) ν =
      a ν + (l.take k).sum := by
    rw [pathEnd_single_apply, List.map_take]
  have hsplit := List.sum_take_add_sum_drop l k
  have ha' := abs_le.1 (ha ν)
  have hb' := abs_le.1 (hb ν)
  rw [hpre, abs_le]
  rcases le_or_gt 0 (m ν) with hm | hm
  · have h1 : 0 ≤ (l.take k).sum :=
      List.sum_nonneg fun t ht ↦ (hsign t (List.mem_of_mem_take ht)).1 hm
    have h2 : 0 ≤ (l.drop k).sum :=
      List.sum_nonneg fun t ht ↦ (hsign t (List.mem_of_mem_drop ht)).1 hm
    constructor <;> omega
  · have hnp : ∀ l' : List ℤ, (∀ t ∈ l', t ≤ 0) → l'.sum ≤ 0 := by
      intro l' hl'
      induction l' with
      | nil => simp
      | cons t l' ih =>
        rw [List.sum_cons]
        have := hl' t List.mem_cons_self
        have := ih fun t' ht' ↦ hl' t' (List.mem_cons_of_mem _ ht')
        omega
    have h1 : (l.take k).sum ≤ 0 :=
      hnp _ fun t ht ↦ (hsign t (List.mem_of_mem_take ht)).2 hm
    have h2 : (l.drop k).sum ≤ 0 :=
      hnp _ fun t ht ↦ (hsign t (List.mem_of_mem_drop ht)).2 hm
    constructor <;> omega

/-- **A coordinate-order average in a box**: the contour average from `c + a` with offset `m`
differs from the increment of the axial sums by at most `|m|₁ (d - 1) R κ` when both ends lie
within `R` of `c` in every coordinate. -/
theorem abs_contourSumₗ_sub_axialSum_le (hκ : 0 ≤ κ)
    (hA : ∀ P, |curl (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) A P| ≤ κ) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (c a m : ι → ℤ) {R : ℕ} (ha : ∀ ν, |a ν| ≤ R)
    (hb : ∀ ν, |a ν + m ν| ≤ R) :
    |contourSumₗ (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) (c + a) m A -
        (axialSum o c A (a + m) - axialSum o c A a)| ≤
      ((∑ ν, (m ν).natAbs : ℕ) : ℝ) * (((Fintype.card ι - 1 : ℕ) : ℝ) * R) * κ := by
  set E : ι → ι → ℤ := fun ν ↦ Pi.single ν 1
  set F := contourFamily m
  set D := axialSum o c A (a + m) - axialSum o c A a
  set B := ((∑ ν, (m ν).natAbs : ℕ) : ℝ) * (((Fintype.card ι - 1 : ℕ) : ℝ) * R) * κ
  have hF : (0 : ℝ) < #F := by exact_mod_cast card_contourFamily_pos m
  have hw : ∀ w ∈ F, |pathSum E A (c + a) w - D| ≤ B := by
    intro w hwF
    obtain ⟨o', ho₁, ho₂, rfl⟩ := mem_contourFamily.1 hwF
    have hend : pathEnd E a (axialWord o' m) = a + m := by
      rw [pathEnd_axialWord_of_nodup ho₁ ho₂, sum_zsmul_single_one]
      rfl
    have h := abs_pathSum_sub_axialSum_le hκ hA ho ho' c (axialWord o' m) a
      fun k _ ν ↦ abs_pathEnd_take_axialWord_le ho₁ ho₂ a m ha hb k ν
    rw [hend, length_of_mem_contourFamily hwF] at h
    exact h
  rw [contourSumₗ_apply]
  have hsplit : (#F : ℝ)⁻¹ * ∑ w ∈ F, pathSum E A (c + a) w - D =
      (#F : ℝ)⁻¹ * ∑ w ∈ F, (pathSum E A (c + a) w - D) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    field_simp
  rw [hsplit, abs_mul, abs_inv, Nat.abs_cast]
  calc (#F : ℝ)⁻¹ * |∑ w ∈ F, (pathSum E A (c + a) w - D)|
      ≤ (#F : ℝ)⁻¹ * ∑ w ∈ F, |pathSum E A (c + a) w - D| := by
        gcongr
        exact abs_sum_le_sum_abs _ _
    _ ≤ (#F : ℝ)⁻¹ * ∑ _w ∈ F, B := by
        gcongr with w hwF
        exact hw w hwF
    _ = B := by
        rw [sum_const, nsmul_eq_mul]
        field_simp

end Axial

/-! ### Nested block centres -/

section Nested

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- Equal block indices at side `L^i` stay equal at every larger side `L^j`. -/
theorem blockIndex_pow_eq_of_le {L i j : ℕ} (hij : i ≤ j) {x y : ι → ℤ}
    (h : blockIndex (L ^ i) x = blockIndex (L ^ i) y) :
    blockIndex (L ^ j) x = blockIndex (L ^ j) y := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add, blockIndex_mul, blockIndex_mul, h]

omit [Fintype ι] [DecidableEq ι] in
/-- The centre of the block of side `L^i` of `x` lies in the block of side `L^j ≥ L^i` of `x`. -/
theorem blockIndex_pow_blockCenter {L : ℕ} (hL : 0 < L) {i j : ℕ} (hij : i ≤ j) (x : ι → ℤ) :
    blockIndex (L ^ j) (blockCenter (L ^ i) (blockIndex (L ^ i) x)) = blockIndex (L ^ j) x :=
  blockIndex_pow_eq_of_le hij (blockIndex_blockCenter (pow_pos hL i) _)

omit [Fintype ι] [DecidableEq ι] in
/-- A site of a block of odd side `L^j` lies within `⌊L^j / 2⌋` of its centre. -/
theorem abs_sub_blockCenter_le {L : ℕ} (hL : Odd L) (j : ℕ) {x y : ι → ℤ}
    (h : blockIndex (L ^ j) y = blockIndex (L ^ j) x) (ν : ι) :
    |y ν - blockCenter (L ^ j) (blockIndex (L ^ j) x) ν| ≤ ((L ^ j / 2 : ℕ) : ℤ) := by
  have hy := congrFun (blockCenter_blockIndex_add_blockOffset (L ^ j) y) ν
  simp only [Pi.add_apply] at hy
  rw [← h, show y ν - blockCenter (L ^ j) (blockIndex (L ^ j) y) ν = blockOffset (L ^ j) y ν by
    omega]
  exact abs_blockOffset_le hL.pow y ν

/-- **The contour averages pull back along the quotient map.** -/
theorem contourSumₗ_comp {X : Type*} [AddCommGroup X] (p : (ι → ℤ) →+ X) (z m : ι → ℤ)
    (A : LatticeLink X ι → ℝ) :
    contourSumₗ (fun ν ↦ p (Pi.single ν 1)) (p z) m A =
      contourSumₗ (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) z m (fun l ↦ A ⟨p l.site, l.dir⟩) := by
  rw [contourSumₗ_apply, contourSumₗ_apply]
  congr 1
  exact sum_congr rfl fun w _ ↦ pathSum_comp p (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) A z w

variable [LinearOrder ι] {A : LatticeLink (ι → ℤ) ι → ℝ} {κ : ℝ}

/-- **The nested contour sum below the scale `j` is an axial sum up to curvature**: for `y` in the
block of side `L^j` of `x`, with centre `c`, the sum of the contour averages along the centres of
the nested blocks of `y` of sides `1, L, …, L^j` differs from the axial sum from `c` to `y` by at
most `d R (d - 1) R κ`, `R = ⌊L^j / 2⌋`. -/
theorem abs_sum_range_contourSumₗ_sub_axialSum_le (hκ : 0 ≤ κ)
    (hA : ∀ P, |curl (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) A P| ≤ κ) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {L : ℕ} (hL : Odd L) (j : ℕ) {x y : ι → ℤ}
    (hy : blockIndex (L ^ j) y = blockIndex (L ^ j) x) :
    |∑ i ∈ range j, contourSumₗ (fun ν ↦ (Pi.single ν 1 : ι → ℤ))
        (blockCenter (L ^ (i + 1)) (blockIndex (L ^ (i + 1)) y))
        (blockCenter (L ^ i) (blockIndex (L ^ i) y) -
          blockCenter (L ^ (i + 1)) (blockIndex (L ^ (i + 1)) y)) A -
        axialSum o (blockCenter (L ^ j) (blockIndex (L ^ j) x)) A
          (y - blockCenter (L ^ j) (blockIndex (L ^ j) x))| ≤
      (Fintype.card ι * (L ^ j / 2 : ℕ)) *
        (((Fintype.card ι - 1 : ℕ) : ℝ) * (L ^ j / 2 : ℕ)) * κ := by
  set R := L ^ j / 2
  set c := blockCenter (L ^ j) (blockIndex (L ^ j) x)
  set cen : ℕ → ι → ℤ := fun i ↦ blockCenter (L ^ i) (blockIndex (L ^ i) y)
  have hL0 : 0 < L := hL.pos
  have hcen (i : ℕ) (hi : i ≤ j) (ν : ι) : |(cen i - c) ν| ≤ R := by
    have h := blockIndex_pow_blockCenter hL0 hi y
    exact abs_sub_blockCenter_le hL j (h.trans hy) ν
  have h0 : cen 0 = y := by
    funext ν
    simp [cen, LatticeGauge.blockCenter, LatticeGauge.blockIndex]
  have hj : cen j = c := by simp only [cen, c, hy]
  have hterm (i : ℕ) (hi : i < j) :
      |contourSumₗ (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) (cen (i + 1)) (cen i - cen (i + 1)) A -
          (axialSum o c A (cen i - c) - axialSum o c A (cen (i + 1) - c))| ≤
        ((∑ ν, ((cen i - cen (i + 1)) ν).natAbs : ℕ) : ℝ) *
          (((Fintype.card ι - 1 : ℕ) : ℝ) * R) * κ := by
    have h := abs_contourSumₗ_sub_axialSum_le hκ hA ho ho' c (cen (i + 1) - c)
      (cen i - cen (i + 1)) (R := R) (hcen (i + 1) hi) fun ν ↦ by
        have := hcen i hi.le ν
        simp only [Pi.sub_apply] at this ⊢
        rwa [show cen (i + 1) ν - c ν + (cen i ν - cen (i + 1) ν) = cen i ν - c ν by ring]
    rwa [add_sub_cancel, sub_add_sub_cancel'] at h
  have htel : ∑ i ∈ range j, (axialSum o c A (cen i - c) - axialSum o c A (cen (i + 1) - c)) =
      axialSum o c A (y - c) := by
    rw [sum_range_sub', h0, hj, sub_self, axialSum_zero, sub_zero]
  have hlen : ∑ i ∈ range j, ((∑ ν, ((cen i - cen (i + 1)) ν).natAbs : ℕ) : ℝ) ≤
      Fintype.card ι * R := by
    have hν (ν : ι) : ∑ i ∈ range j, (((cen i - cen (i + 1)) ν).natAbs : ℝ) ≤ R := by
      have h := two_mul_sum_abs_blockCenter_sub_le hL j y ν
      have hodd : (2 : ℤ) * (R : ℕ) + 1 = ((L ^ j : ℕ) : ℤ) := by
        exact_mod_cast Nat.two_mul_div_two_add_one_of_odd hL.pow
      have h' : (2 : ℝ) * ∑ i ∈ range j, (((cen i - cen (i + 1)) ν).natAbs : ℝ) ≤ 2 * R := by
        have : (2 : ℤ) * ∑ i ∈ range j, |(cen i - cen (i + 1)) ν| ≤ 2 * (R : ℤ) := by
          push_cast at hodd
          simp only [Pi.sub_apply, cen]
          linarith
        have hcast : (∑ i ∈ range j, (((cen i - cen (i + 1)) ν).natAbs : ℝ)) =
            ((∑ i ∈ range j, |(cen i - cen (i + 1)) ν| : ℤ) : ℝ) := by
          push_cast
          exact sum_congr rfl fun i _ ↦ by rw [Nat.cast_natAbs, Int.cast_abs]
        rw [hcast]
        exact_mod_cast this
      linarith
    calc ∑ i ∈ range j, ((∑ ν, ((cen i - cen (i + 1)) ν).natAbs : ℕ) : ℝ)
        = ∑ ν, ∑ i ∈ range j, (((cen i - cen (i + 1)) ν).natAbs : ℝ) := by
          push_cast
          exact sum_comm
      _ ≤ ∑ _ν : ι, (R : ℝ) := sum_le_sum fun ν _ ↦ hν ν
      _ = _ := by simp
  rw [← htel, ← sum_sub_distrib]
  calc _ ≤ ∑ i ∈ range j, |contourSumₗ (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) (cen (i + 1))
          (cen i - cen (i + 1)) A -
          (axialSum o c A (cen i - c) - axialSum o c A (cen (i + 1) - c))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range j, ((∑ ν, ((cen i - cen (i + 1)) ν).natAbs : ℕ) : ℝ) *
          (((Fintype.card ι - 1 : ℕ) : ℝ) * R) * κ :=
        sum_le_sum fun i hi ↦ hterm i (mem_range.1 hi)
    _ = (∑ i ∈ range j, ((∑ ν, ((cen i - cen (i + 1)) ν).natAbs : ℕ) : ℝ)) *
          ((((Fintype.card ι - 1 : ℕ) : ℝ) * R) * κ) := by
        rw [sum_mul]
        exact sum_congr rfl fun i _ ↦ by ring
    _ ≤ (Fintype.card ι * R) * ((((Fintype.card ι - 1 : ℕ) : ℝ) * R) * κ) := by
        exact mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = _ := by ring

end Nested

/-! ### The phase defect of the nested contour sums -/

section Defect

variable [Fintype ι] [DecidableEq ι] [LinearOrder ι] [AddCommGroup X]

omit [LinearOrder ι] in
/-- **The nested contour sum through the quotient map** is the nested contour sum of the
pulled-back field on `ℤ^ι`. -/
theorem nestedContourSumₗ_apply_eq (p : (ι → ℤ) →+ X) (L k : ℕ) (x : ι → ℤ)
    (A : LatticeLink X ι → ℝ) :
    nestedContourSumₗ p L k x A = ∑ i ∈ range k, contourSumₗ (fun ν ↦ (Pi.single ν 1 : ι → ℤ))
      (blockCenter (L ^ (i + 1)) (blockIndex (L ^ (i + 1)) x))
      (blockCenter (L ^ i) (blockIndex (L ^ i) x) -
        blockCenter (L ^ (i + 1)) (blockIndex (L ^ (i + 1)) x))
      (fun l ↦ A ⟨p l.site, l.dir⟩) := by
  simp only [nestedContourSumₗ, LinearMap.sum_apply]
  exact sum_congr rfl fun i _ ↦ contourSumₗ_comp p _ _ A

omit [Fintype ι] in
/-- The curl of the pulled-back field is the curl of the field at the image plaquette. -/
theorem curl_comp (p : (ι → ℤ) →+ X) (A : LatticeLink X ι → ℝ)
    (P : LatticePlaquette (ι → ℤ) ι) :
    curl (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) (fun l ↦ A ⟨p l.site, l.dir⟩) P =
      curl (fun ν ↦ p (Pi.single ν 1)) A ⟨p P.site, P.dir1, P.dir2, P.dir1_lt_dir2⟩ := by
  simp only [curl_apply, map_add]

omit [DecidableEq ι] [LinearOrder ι] [AddCommGroup X] in
theorem natCast_sum_erase_natAbs_le [DecidableEq ι] (μ : ι) {m : ι → ℤ} {R : ℕ}
    (hm : ∀ ν, |m ν| ≤ R) :
    ((∑ ν ∈ univ.erase μ, (m ν).natAbs : ℕ) : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * R := by
  have hle : ∑ ν ∈ univ.erase μ, (m ν).natAbs ≤ (univ.erase μ).card * R := by
    refine (sum_le_card_nsmul _ _ R fun ν _ ↦ ?_).trans (by rw [smul_eq_mul])
    have := hm ν
    rw [abs_le] at this
    omega
  rw [card_erase_of_mem (mem_univ _), card_univ] at hle
  exact_mod_cast hle

/-- **The phase defect of the nested contour sums** ([RN1, eq:rg-reconstruction-phase-defect],
real fields): if the neighbours `x` and `x + e μ` of `ℤ^ι` lie in the same block of odd side
`L^j`, `j ≤ k`, and `|curl A| ≤ κ`, then the loop sum
`τ_k(x + e μ) - A(x, x + e μ) - τ_k(x)` through their nested centres is at most
`(2 d R + 1) (d - 1) R κ`, `R = ⌊L^j / 2⌋`, `d = |ι|`. The contributions above the scale `j`
cancel; below it, every path lies in the block of side `L^j`, where the axial gauge from its
centre has defect at most `(d - 1) R κ` per bond (`abs_pathSum_singleton_sub_axialSum_le`). -/
theorem abs_nestedContourSumₗ_add_single_sub_le (p : (ι → ℤ) →+ X) {L : ℕ} (hL : Odd L)
    {j k : ℕ} (hjk : j ≤ k) (x : ι → ℤ) (μ : ι)
    (hx : blockIndex (L ^ j) (x + Pi.single μ 1) = blockIndex (L ^ j) x)
    {A : LatticeLink X ι → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hA : ∀ P, |curl (fun ν ↦ p (Pi.single ν 1)) A P| ≤ κ) :
    |nestedContourSumₗ p L k (x + Pi.single μ 1) A - nestedContourSumₗ p L k x A -
        A ⟨p x, μ⟩| ≤
      (2 * Fintype.card ι * (L ^ j / 2 : ℕ) + 1) *
        (((Fintype.card ι - 1 : ℕ) : ℝ) * (L ^ j / 2 : ℕ)) * κ := by
  set E : ι → ι → ℤ := fun ν ↦ Pi.single ν 1
  set A' : LatticeLink (ι → ℤ) ι → ℝ := fun l ↦ A ⟨p l.site, l.dir⟩
  have hA' : ∀ P, |curl E A' P| ≤ κ := fun P ↦ by
    rw [curl_comp]
    exact hA _
  set o := (univ : Finset ι).toList
  have ho : o.Nodup := nodup_toList _
  have ho' : ∀ μ, μ ∈ o := fun μ ↦ mem_toList.2 (mem_univ μ)
  set x' := x + Pi.single μ 1
  set R := L ^ j / 2
  set c := blockCenter (L ^ j) (blockIndex (L ^ j) x)
  set f : (ι → ℤ) → ℕ → ℝ := fun y i ↦ contourSumₗ E
    (blockCenter (L ^ (i + 1)) (blockIndex (L ^ (i + 1)) y))
    (blockCenter (L ^ i) (blockIndex (L ^ i) y) -
      blockCenter (L ^ (i + 1)) (blockIndex (L ^ (i + 1)) y)) A'
  have hτ (y : ι → ℤ) : nestedContourSumₗ p L k y A =
      ∑ i ∈ range j, f y i + ∑ i ∈ Ico j k, f y i := by
    rw [nestedContourSumₗ_apply_eq, sum_range_add_sum_Ico _ hjk]
  have hIco : ∑ i ∈ Ico j k, f x' i = ∑ i ∈ Ico j k, f x i := sum_congr rfl fun i hi ↦ by
    have hi' := (mem_Ico.1 hi).1
    have h1 := blockIndex_pow_eq_of_le hi' hx
    have h2 := blockIndex_pow_eq_of_le (hi'.trans (Nat.le_succ i)) hx
    simp only [f, h1, h2]
  have hS' := abs_sum_range_contourSumₗ_sub_axialSum_le hκ hA' ho ho' hL j (x := x) (y := x') hx
  have hS := abs_sum_range_contourSumₗ_sub_axialSum_le hκ hA' ho ho' hL j (x := x) (y := x) rfl
  have hb := abs_pathSum_singleton_sub_axialSum_le hκ hA' ho ho' c (x - c) (μ, true)
  have hbond : pathSum E A' (c + (x - c)) [(μ, true)] = A ⟨p x, μ⟩ := by
    simp [pathSum_cons, A']
  have hst : stepTarget E (x - c) (μ, true) = x' - c := by
    simp only [stepTarget, ite_true, x', E]
    abel
  have hbR := natCast_sum_erase_natAbs_le μ (m := x - c) (R := R) fun ν ↦
    abs_sub_blockCenter_le hL j rfl ν
  rw [hbond, hst] at hb
  change |∑ i ∈ range j, f x' i - axialSum o c A' (x' - c)| ≤ _ at hS'
  change |∑ i ∈ range j, f x i - axialSum o c A' (x - c)| ≤ _ at hS
  rw [hτ, hτ, hIco]
  have hb' : |A ⟨p x, μ⟩ - (axialSum o c A' (x' - c) - axialSum o c A' (x - c))| ≤
      (((Fintype.card ι - 1 : ℕ) : ℝ) * R) * κ :=
    hb.trans (mul_le_mul_of_nonneg_right hbR hκ)
  calc _ = |(∑ i ∈ range j, f x' i - axialSum o c A' (x' - c)) -
        (∑ i ∈ range j, f x i - axialSum o c A' (x - c)) -
        (A ⟨p x, μ⟩ - (axialSum o c A' (x' - c) - axialSum o c A' (x - c)))| := by
        ring_nf
    _ ≤ |∑ i ∈ range j, f x' i - axialSum o c A' (x' - c)| +
        |∑ i ∈ range j, f x i - axialSum o c A' (x - c)| +
        |A ⟨p x, μ⟩ - (axialSum o c A' (x' - c) - axialSum o c A' (x - c))| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hS' hS) hb'
    _ = _ := by ring

/-- **The phase defect of the nested contour sums**, in the block side: at most
`d (d - 1) / 2 · L^{2j} κ` ([RN1, eq:rg-reconstruction-phase-defect]: `6 L^{2j}` for `d = 3`,
here `3 L^{2j}`). -/
theorem abs_nestedContourSumₗ_add_single_sub_le_pow (p : (ι → ℤ) →+ X) {L : ℕ} (hL : Odd L)
    {j k : ℕ} (hjk : j ≤ k) (x : ι → ℤ) (μ : ι)
    (hx : blockIndex (L ^ j) (x + Pi.single μ 1) = blockIndex (L ^ j) x)
    {A : LatticeLink X ι → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hA : ∀ P, |curl (fun ν ↦ p (Pi.single ν 1)) A P| ≤ κ) :
    |nestedContourSumₗ p L k (x + Pi.single μ 1) A - nestedContourSumₗ p L k x A -
        A ⟨p x, μ⟩| ≤
      Fintype.card ι * ((Fintype.card ι - 1 : ℕ) : ℝ) / 2 * (L : ℝ) ^ (2 * j) * κ := by
  refine (abs_nestedContourSumₗ_add_single_sub_le p hL hjk x μ hx hκ hA).trans ?_
  have : Nonempty ι := ⟨μ⟩
  have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hodd : (2 : ℝ) * (L ^ j / 2 : ℕ) + 1 = (L : ℝ) ^ j := by
    exact_mod_cast Nat.two_mul_div_two_add_one_of_odd hL.pow
  set r : ℝ := ((L ^ j / 2 : ℕ) : ℝ)
  set d : ℝ := ((Fintype.card ι : ℕ) : ℝ)
  set d' : ℝ := ((Fintype.card ι - 1 : ℕ) : ℝ)
  have hr : 0 ≤ r := by positivity
  have hd' : 0 ≤ d' := by positivity
  rw [pow_mul', ← hodd]
  have key : (2 * d * r + 1) * r ≤ d / 2 * (2 * r + 1) ^ 2 := by nlinarith
  calc (2 * d * r + 1) * (d' * r) * κ = d' * κ * ((2 * d * r + 1) * r) := by ring
    _ ≤ d' * κ * (d / 2 * (2 * r + 1) ^ 2) := by gcongr
    _ = _ := by ring

/-- **The axial path estimate** ([RN1, proof of prop:rg-reconstruction-estimate]): if
`|curl A| ≤ κ` on every plaquette, a word that closes in `ℤ^ι` and whose sites before each step
lie within `R` of `c` in every coordinate (a box of side `2R`) has sum at most `n (d - 1) R κ`,
`n` its number of steps. For `d = 3` this is `n s κ` in the side `s = 2R`, within [RN1]'s
`2 n s ‖dA‖_∞`. -/
theorem abs_pathSum_le_of_pathEnd_eq (p : (ι → ℤ) →+ X) {A : LatticeLink X ι → ℝ} {κ : ℝ}
    (hκ : 0 ≤ κ) (hA : ∀ P, |curl (fun ν ↦ p (Pi.single ν 1)) A P| ≤ κ) (c m : ι → ℤ) {R : ℕ}
    (w : List (ι × Bool)) (hw : pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) m w = m)
    (hR : ∀ k < w.length, ∀ ν, |pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) m (w.take k) ν| ≤ R) :
    |pathSum (fun ν ↦ p (Pi.single ν 1)) A (p (c + m)) w| ≤
      w.length * (((Fintype.card ι - 1 : ℕ) : ℝ) * R) * κ := by
  have hA' : ∀ P, |curl (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) (fun l ↦ A ⟨p l.site, l.dir⟩) P| ≤ κ :=
    fun P ↦ by
      rw [curl_comp]
      exact hA _
  have h := abs_pathSum_sub_axialSum_le hκ hA' (nodup_toList (univ : Finset ι))
    (fun μ ↦ mem_toList.2 (mem_univ μ)) c w m hR
  rw [hw, sub_self, sub_zero] at h
  rwa [← pathSum_comp p (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) A (c + m) w] at h

/-- **The axial path estimate at a complex connection**: the bound of
`abs_pathSum_le_of_pathEnd_eq` for the complex path sum when the complex curl of `A` is at most
`κ` on every plaquette. -/
theorem norm_complexExtend_pathSumₗ_le_of_pathEnd_eq (p : (ι → ℤ) →+ X)
    {A : LatticeLink X ι → ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hA : ∀ P : LatticePlaquette X ι, ‖A ⟨P.site, P.dir1⟩ +
      A ⟨P.site + p (Pi.single P.dir1 1), P.dir2⟩ - A ⟨P.site + p (Pi.single P.dir2 1), P.dir1⟩ -
        A ⟨P.site, P.dir2⟩‖ ≤ κ) (c m : ι → ℤ) {R : ℕ}
    (w : List (ι × Bool)) (hw : pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) m w = m)
    (hR : ∀ k < w.length, ∀ ν, |pathEnd (fun ν ↦ (Pi.single ν 1 : ι → ℤ)) m (w.take k) ν| ≤ R) :
    ‖(pathSumₗ ℝ (fun ν ↦ p (Pi.single ν 1)) (p (c + m)) w).complexExtend A‖ ≤
      w.length * (((Fintype.card ι - 1 : ℕ) : ℝ) * R) * κ := by
  set S : LatticePlaquette X ι → (LatticeLink X ι → ℝ) →ₗ[ℝ] ℝ := fun P ↦
    (LinearMap.proj P).comp (curl fun ν ↦ p (Pi.single ν 1))
  have hS (P : LatticePlaquette X ι) : (S P).complexExtend A = A ⟨P.site, P.dir1⟩ +
      A ⟨P.site + p (Pi.single P.dir1 1), P.dir2⟩ - A ⟨P.site + p (Pi.single P.dir2 1), P.dir1⟩ -
        A ⟨P.site, P.dir2⟩ := by
    apply Complex.ext <;>
      simp [S, LinearMap.complexExtend_apply, curl_apply]
  refine LinearMap.norm_complexExtend_le_of_abs_le _ S (fun B hB ↦ ?_) A fun P ↦ by
    rw [hS]
    exact hA P
  exact abs_pathSum_le_of_pathEnd_eq p hκ hB c m w hw hR

/-- **The phase defect of the nested contour sums at a complex connection**
([RN1, eq:rg-reconstruction-phase-defect]): if `x` and `x + e μ` lie in the same block of odd
side `L^j`, `j ≤ k`, and the complex curl of `A` is at most `κ` on every plaquette, the complex
loop sum `τ_k A (x + e μ) - A(x, x + e μ) - τ_k A (x)` is at most `d (d - 1) / 2 · L^{2j} κ`.
The real estimate passes to complex fields by rotating the phase of the loop sum
(`LinearMap.norm_complexExtend_le_of_abs_le`). -/
theorem norm_complexExtend_nestedContourSumₗ_add_single_sub_le (p : (ι → ℤ) →+ X) {L : ℕ}
    (hL : Odd L) {j k : ℕ} (hjk : j ≤ k) (x : ι → ℤ) (μ : ι)
    (hx : blockIndex (L ^ j) (x + Pi.single μ 1) = blockIndex (L ^ j) x)
    {A : LatticeLink X ι → ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hA : ∀ P : LatticePlaquette X ι, ‖A ⟨P.site, P.dir1⟩ +
      A ⟨P.site + p (Pi.single P.dir1 1), P.dir2⟩ - A ⟨P.site + p (Pi.single P.dir2 1), P.dir1⟩ -
        A ⟨P.site, P.dir2⟩‖ ≤ κ) :
    ‖(nestedContourSumₗ p L k (x + Pi.single μ 1)).complexExtend A -
        (nestedContourSumₗ p L k x).complexExtend A - A ⟨p x, μ⟩‖ ≤
      Fintype.card ι * ((Fintype.card ι - 1 : ℕ) : ℝ) / 2 * (L : ℝ) ^ (2 * j) * κ := by
  set T : (LatticeLink X ι → ℝ) →ₗ[ℝ] ℝ := nestedContourSumₗ p L k (x + Pi.single μ 1) -
    nestedContourSumₗ p L k x - LinearMap.proj ⟨p x, μ⟩
  set S : LatticePlaquette X ι → (LatticeLink X ι → ℝ) →ₗ[ℝ] ℝ := fun P ↦
    (LinearMap.proj P).comp (curl fun ν ↦ p (Pi.single ν 1))
  have hT : T.complexExtend A = (nestedContourSumₗ p L k (x + Pi.single μ 1)).complexExtend A -
      (nestedContourSumₗ p L k x).complexExtend A - A ⟨p x, μ⟩ := by
    simp only [T, LinearMap.complexExtend_apply, LinearMap.sub_apply, LinearMap.proj_apply]
    conv_rhs => rw [← Complex.re_add_im (A ⟨p x, μ⟩)]
    push_cast
    ring
  have hS (P : LatticePlaquette X ι) : (S P).complexExtend A = A ⟨P.site, P.dir1⟩ +
      A ⟨P.site + p (Pi.single P.dir1 1), P.dir2⟩ - A ⟨P.site + p (Pi.single P.dir2 1), P.dir1⟩ -
        A ⟨P.site, P.dir2⟩ := by
    apply Complex.ext <;>
      simp [S, LinearMap.complexExtend_apply, curl_apply]
  rw [← hT]
  refine LinearMap.norm_complexExtend_le_of_abs_le T S (fun B hB ↦ ?_) A fun P ↦ by
    rw [hS]
    exact hA P
  exact abs_nestedContourSumₗ_add_single_sub_le_pow p hL hjk x μ hx hκ hB

end Defect

end LatticeGauge.Abelian
