/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauCoercive
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceCoordinates
public import GibbsMeasure.Model.LatticeGauge.LandauFormula
public import GibbsMeasure.Model.LatticeGauge.TowerLevelBound

/-!
# The Hessian on the constraint space of `k` double-contour averages, uniformly in `k`

On the tower `(ℤ/L^k N)^ι → ⋯ → (ℤ/N)^ι` (`towerSize`), the linearised `k`-step double-contour
average `iterBlockAverage L N k` is the linearisation at the flat field of the non-abelian
averages of the carrier (`coarseLogC`, `map_linearAverageC`). Its constraint space is
`ker iterBlockAverage`, and the gauge transformations that keep it are those vanishing at the
iterated block centres (`iterCentre`, `iterBlockAverage_gradient`). The Hessian of the Wilson
action at the flat field is the curl form `‖curl X‖²`.

**Theorem** (`exists_sum_sq_sub_gradient_le_of_iterBlockAverage_eq_zero`). For `L ≥ 2` and
`d ≥ 3` there is `C` depending on `d` and `L` only such that every `X` with
`iterBlockAverage L N k X = 0` has a gauge transformation `λ`, `λ = 0` at the iterated block
centres, with

  `∑_l (X - ∇λ)_l² ≤ C L^{2k} ∑_p (curl X)_p²`,

uniformly in `k` and `N`: on the fine lattice of spacing `L^{-k}` this is
`‖X‖² ≤ C ‖curl X‖²` in the physical norms. In `TowerLinear` the corresponding constant came
from an induction on the levels and grew geometrically in `k`; here there is no induction on
the coercivity.

**Proof.**
* The `k` double-contour averages are the `k` straight-line averages up to a coarse gradient
  (`iterBlockAverage_eq_iterLineAverage_sub_gradient`): one step is
  `torusBlockAverage_eq_torusLineAverage_sub_gradient`, the contour sums from the block centre
  being a coarse gradient, and gradients pass through the coarser steps as gradients of their
  values at the centres. The coarse potential is `iterContourPotential`, the contour sums of the
  straight-line averages read at the iterated centres.
* The straight-line problem is coercive in the Landau gauge, uniformly in `k`
  (`landauCoercivityConst_mul_le_landauFormOf_iter`, CMP 95 (1.90));
  `exists_iterSiteAverage_eq_zero_landau` gives a gauge `χ`, `Q'_k χ = 0`, with
  `γ L^{-2k} ‖x - ∇χ‖² ≤ ‖curl x‖²` on `ker Q_k`.
* The gauge found there need not vanish at the centres; its values there differ from a constant
  by the contour potential of the Landau representative `y` (the constraint), and replacing them
  by `0` costs `∇` of a function supported on the centres, of norm
  `4 d ‖iterContourPotential y‖²`. The contour potential is bounded uniformly in `k`
  (`sum_sq_iterContourPotential_le`): one step reads the field in the blocks of the centres
  only, at most `(d L)² ‖X‖²`
  (`sum_sq_contourPotential_iterCentre_le`), and the straight-line average contracts,
  `‖Q X‖² ≤ L^{2-d} ‖X‖² ≤ ‖X‖² / 2` for `L ≥ 2`, `d ≥ 3` (`sum_sq_torusLineAverage_le`), so the
  potentials of the levels add up geometrically.

`d ≥ 3` is used only in the last step: for `d = 2` the line average does not contract and the
bound on `iterContourPotential` grows linearly in `k`.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Iterated block centres -/

section Centre

variable {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- **The iterated block centre** in `(ℤ/L^k N)^ι` of a site of `(ℤ/N)^ι`. -/
def iterCentre : (k : ℕ) → (ι → ZMod N) → ι → ZMod (towerSize L N k)
  | 0 => id
  | k + 1 => fun z ↦ torusBlockCenter L (towerSize L N k) (iterCentre k z)

omit [Fintype ι] [LinearOrder ι] in
theorem iterCentre_injective (k : ℕ) : Injective (iterCentre (ι := ι) L N k) := by
  induction k with
  | zero => exact injective_id
  | succ k ih =>
    intro z z' h
    apply ih
    have h' := congrArg (torusBlockIndex L (towerSize L N k)) h
    change torusBlockIndex L (towerSize L N k)
        (torusBlockCenter L (towerSize L N k) (iterCentre L N k z)) =
      torusBlockIndex L (towerSize L N k)
        (torusBlockCenter L (towerSize L N k) (iterCentre L N k z')) at h'
    rwa [torusBlockIndex_torusBlockCenter, torusBlockIndex_torusBlockCenter] at h'

/-- **`k` double-contour averages of a gradient** are the gradient of its values at the iterated
centres. -/
theorem iterBlockAverage_gradient (k : ℕ) (χ : (ι → ZMod (towerSize L N k)) → ℝ) :
    iterBlockAverage L N k (gradient (Pi.single · 1) χ) =
      gradient (Pi.single · 1) (χ ∘ iterCentre L N k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := torusBlockAverage_gradient (ι := ι) (L := L) (N := towerSize L N k) χ
    exact (congrArg (iterBlockAverage L N k) h).trans (ih _)

end Centre

/-! ### The double-contour averages are the straight-line averages up to a coarse gradient -/

section Decomposition

variable {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- **The coarse potential of the contours** of `k` double-contour averages: the contour
potential of the finest step at the iterated centres, plus that of the coarser steps applied to
the straight-line average. -/
noncomputable def iterContourPotential : (k : ℕ) →
    (LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) → (ι → ZMod N) → ℝ
  | 0 => fun _ ↦ 0
  | k + 1 => fun X ↦ iterContourPotential k (torusLineAverage L (towerSize L N k) X) +
      contourPotential L (towerSize L N k) X ∘ iterCentre L N k

/-- **`k` double-contour averages are `k` straight-line averages up to a coarse gradient.** -/
theorem iterBlockAverage_eq_iterLineAverage_sub_gradient (k : ℕ)
    (X : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) :
    iterBlockAverage L N k X =
      iterLineAverage L N k X - gradient (Pi.single · 1) (iterContourPotential L N k X) := by
  induction k with
  | zero =>
    have h0 : iterContourPotential L N 0 X = 0 := rfl
    rw [h0, map_zero, sub_zero]
    rfl
  | succ k ih =>
    have e₁ := torusBlockAverage_eq_torusLineAverage_sub_gradient (ι := ι) (L := L)
      (N := towerSize L N k) X
    change iterBlockAverage L N k (torusBlockAverage L (towerSize L N k) X) =
      iterLineAverage L N k (torusLineAverage L (towerSize L N k) X) -
        gradient (Pi.single · 1)
          (iterContourPotential L N k (torusLineAverage L (towerSize L N k) X) +
            contourPotential L (towerSize L N k) X ∘ iterCentre L N k)
    rw [e₁, map_sub, ih, iterBlockAverage_gradient, map_add]
    abel

end Decomposition

/-! ### The contour potential is bounded uniformly in `k` -/

section Bound

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **One step of contour potentials at distinct centres**: the potentials at the iterated
centres read the field in disjoint blocks, along contours of at most `d L` links, so
`∑_z (contourPotential X)(c_z)² ≤ (d L)² ‖X‖²`. -/
theorem sum_sq_contourPotential_iterCentre_le (k : ℕ)
    (X : LatticeLink (ι → ZMod (L * towerSize L N k)) ι → ℝ) :
    ∑ z, contourPotential L (towerSize L N k) X (iterCentre L N k z) ^ 2 ≤
      ((Fintype.card ι : ℝ) * L) ^ 2 * ∑ l, X l ^ 2 := by
  classical
  set S : (ι → ZMod (towerSize L N k)) → ℝ := fun y ↦
    ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (L * towerSize L N k)) ι ↦
      torusBlockIndex L (towerSize L N k) l.site = y), X l ^ 2 with hS
  have hS0 (y) : 0 ≤ S y := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdL : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * L := by positivity
  -- one potential
  have hpt (y : ι → ZMod (towerSize L N k)) :
      |contourPotential L (towerSize L N k) X y| ≤ (Fintype.card ι : ℝ) * L * Real.sqrt (S y) := by
    have hpath (n : ι → ℤ) (hn : n ∈ blockOffsets L) (Γ : List (ι × Bool))
        (hΓ : Γ ∈ contourFamily n) :
        |pathSum (Pi.single · 1) X (torusBlockCenter L (towerSize L N k) y) Γ| ≤
          (Fintype.card ι : ℝ) * L * Real.sqrt (S y) := by
      obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 hΓ
      have hbox := mem_blockOffsets.1 hn
      have h := norm_pathSum_le (e := (Pi.single · (1 : ZMod (L * towerSize L N k)))) (A := X)
        (x := torusBlockCenter L (towerSize L N k) y) (w := axialWord o n) (ε := Real.sqrt (S y))
        fun l hl ↦ by
          have hy := (torusBlockIndex_of_mem_pathLinks_axialWord ho y hbox hl).1
          rw [Real.norm_eq_abs]
          refine Real.abs_le_sqrt ?_
          exact single_le_sum (f := fun l ↦ X l ^ 2) (fun _ _ ↦ sq_nonneg _)
            (mem_filter.2 ⟨mem_univ _, hy⟩)
      rw [Real.norm_eq_abs] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      rw [length_axialWord]
      have hlen : ((o.map fun μ ↦ (n μ).natAbs).sum : ℝ) ≤
          ∑ _μ : ι, (L : ℝ) := by
        have h₁ : (o.map fun μ ↦ (n μ).natAbs).sum = ∑ μ, (n μ).natAbs := by
          rw [← List.sum_toFinset _ ho]
          congr 1
          ext μ
          simp [ho' μ]
        rw [h₁]
        push_cast
        refine sum_le_sum fun μ _ ↦ ?_
        have := hbox μ
        have hL2 : ((L / 2 : ℕ) : ℤ) ≤ L := by exact_mod_cast Nat.div_le_self L 2
        have : ((n μ).natAbs : ℤ) ≤ L := by omega
        exact_mod_cast this
      rw [sum_const, card_univ, nsmul_eq_mul] at hlen
      exact hlen
    rw [contourPotential]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hw : ∑ n ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ = 1 := by
      rw [sum_const, card_blockOffsets, nsmul_eq_mul]
      push_cast
      exact mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L)))
    calc ∑ n ∈ blockOffsets L, |((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ∑ Γ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
            pathSum (Pi.single · 1) X (torusBlockCenter L (towerSize L N k) y) Γ|
        ≤ ∑ n ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ *
            ((Fintype.card ι : ℝ) * L * Real.sqrt (S y)) := by
          refine sum_le_sum fun n hn ↦ ?_
          have hLd : (0 : ℝ) < ((L : ℝ) ^ Fintype.card ι)⁻¹ :=
            inv_pos.2 (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          rw [abs_mul, abs_of_pos hLd]
          refine mul_le_mul_of_nonneg_left ?_ hLd.le
          refine (abs_sum_le_sum_abs _ _).trans ?_
          have hc : (0 : ℝ) < #(contourFamily n) := by
            exact_mod_cast card_contourFamily_pos n
          calc ∑ Γ ∈ contourFamily n, |((#(contourFamily n) : ℝ))⁻¹ *
                pathSum (Pi.single · 1) X (torusBlockCenter L (towerSize L N k) y) Γ|
              ≤ ∑ _Γ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
                  ((Fintype.card ι : ℝ) * L * Real.sqrt (S y)) := by
                refine sum_le_sum fun Γ hΓ ↦ ?_
                rw [abs_mul, abs_of_pos (inv_pos.2 hc)]
                exact mul_le_mul_of_nonneg_left (hpath n hn Γ hΓ) (inv_pos.2 hc).le
            _ = (Fintype.card ι : ℝ) * L * Real.sqrt (S y) := by
                rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      _ = (Fintype.card ι : ℝ) * L * Real.sqrt (S y) := by
          rw [← sum_mul, hw, one_mul]
  have hsq (y : ι → ZMod (towerSize L N k)) :
      contourPotential L (towerSize L N k) X y ^ 2 ≤ ((Fintype.card ι : ℝ) * L) ^ 2 * S y := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hpt y) 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (hS0 y)] at h
    exact h
  -- the blocks of distinct centres are disjoint
  have hdisj : ∑ z, S (iterCentre L N k z) ≤ ∑ l, X l ^ 2 := by
    simp only [hS, sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun l _ ↦ ?_
    rw [← sum_filter]
    set F := univ.filter fun z ↦
      torusBlockIndex L (towerSize L N k) l.site = iterCentre L N k z with hF
    have hcard : #F ≤ 1 :=
      card_le_one.2 fun a ha b hb ↦ by
        rw [hF, mem_filter] at ha hb
        exact iterCentre_injective k (ha.2.symm.trans hb.2)
    rw [sum_const, nsmul_eq_mul]
    have h0 := sq_nonneg (X l)
    have : ((#F : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hcard
    nlinarith
  calc ∑ z, contourPotential L (towerSize L N k) X (iterCentre L N k z) ^ 2
      ≤ ∑ z, ((Fintype.card ι : ℝ) * L) ^ 2 * S (iterCentre L N k z) :=
        sum_le_sum fun z _ ↦ hsq _
    _ ≤ ((Fintype.card ι : ℝ) * L) ^ 2 * ∑ l, X l ^ 2 := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hdisj (sq_nonneg _)

/-- **The coarse potential of the contours is bounded uniformly in `k`** when the straight-line
average contracts, `L² L^{-d} ≤ 1/2`: `‖iterContourPotential X‖² ≤ 12 (d L)² ‖X‖²`. -/
theorem sum_sq_iterContourPotential_le (hq : (L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ ≤ 1 / 2)
    (k : ℕ) (X : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) :
    ∑ z, iterContourPotential L N k X z ^ 2 ≤
      12 * ((Fintype.card ι : ℝ) * L) ^ 2 * ∑ l, X l ^ 2 := by
  induction k with
  | zero =>
    have h0 : ∑ z, iterContourPotential L N 0 X z ^ 2 = 0 := by simp [iterContourPotential]
    rw [h0]
    positivity
  | succ k ih =>
    set Y := torusLineAverage L (towerSize L N k) X
    have hY := sum_sq_torusLineAverage_le (ι := ι) (L := L) (N := towerSize L N k) X
    have hA := ih Y
    have hB := sum_sq_contourPotential_iterCentre_le (L := L) (N := N) k X
    have hpt (z : ι → ZMod N) : iterContourPotential L N (k + 1) X z ^ 2 ≤
        (1 / 2 + 1) * iterContourPotential L N k Y z ^ 2 +
          (1 / 2 + 1) / (1 / 2) * contourPotential L (towerSize L N k) X (iterCentre L N k z) ^ 2 :=
      add_sq_le_succ_mul_sq_add_div (by norm_num) (Or.inl (by norm_num))
    have hXX : 0 ≤ ∑ l, X l ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hdL : 0 ≤ ((Fintype.card ι : ℝ) * L) ^ 2 := sq_nonneg _
    calc ∑ z, iterContourPotential L N (k + 1) X z ^ 2
        ≤ ∑ z, ((1 / 2 + 1) * iterContourPotential L N k Y z ^ 2 +
            (1 / 2 + 1) / (1 / 2) *
              contourPotential L (towerSize L N k) X (iterCentre L N k z) ^ 2) :=
          sum_le_sum fun z _ ↦ hpt z
      _ = (3 / 2) * ∑ z, iterContourPotential L N k Y z ^ 2 +
            3 * ∑ z, contourPotential L (towerSize L N k) X (iterCentre L N k z) ^ 2 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          norm_num
      _ ≤ (3 / 2) * (12 * ((Fintype.card ι : ℝ) * L) ^ 2 * ∑ c, Y c ^ 2) +
            3 * (((Fintype.card ι : ℝ) * L) ^ 2 * ∑ l, X l ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num))
            (mul_le_mul_of_nonneg_left hB (by norm_num))
      _ ≤ 12 * ((Fintype.card ι : ℝ) * L) ^ 2 * ∑ l, X l ^ 2 := by
          have hY' : ∑ c, Y c ^ 2 ≤ 1 / 2 * ∑ l, X l ^ 2 :=
            hY.trans (mul_le_mul_of_nonneg_right hq hXX)
          nlinarith [mul_le_mul_of_nonneg_left hY' hdL]

omit [LinearOrder ι] [NeZero L] in
/-- `L² L^{-d} ≤ 1/2` for `L ≥ 2` and `d ≥ 3`. -/
theorem sq_mul_inv_pow_le_half (hL : 2 ≤ L) (hd : 3 ≤ Fintype.card ι) :
    (L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ ≤ 1 / 2 := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hpos : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hd
  rw [hm, pow_add]
  have h3 : (L : ℝ) ^ 2 * 2 ≤ (L : ℝ) ^ 3 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hL' (by positivity)
  have hm1 : (1 : ℝ) ≤ (L : ℝ) ^ m := one_le_pow₀ (by linarith)
  nlinarith [pow_pos (show (0 : ℝ) < L by linarith) 3]

end Bound

/-! ### The straight-line problem in the Landau gauge -/

section Landau

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The Landau representative of the straight-line problem** (CMP 95 (1.90) at `a = 1`): a field
`x` with `Q_k x = 0` has a gauge `χ`, `Q'_k χ = 0`, with `γ L^{-2k} ‖x - ∇χ‖² ≤ ‖curl x‖²`,
`γ = landauCoercivityConst ι 1`. -/
theorem exists_iterSiteAverage_eq_zero_landau (k : ℕ)
    (x : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) (hx : iterLineAverage L N k x = 0) :
    ∃ χ, iterSiteAverage L N k χ = 0 ∧
      landauCoercivityConst ι 1 * ((((L ^ k : ℕ) : ℝ) ^ 2)⁻¹ *
        ∑ l, (x l - gradient (Pi.single · 1) χ l) ^ 2) ≤
        ∑ p, curl (Pi.single · 1) x p ^ 2 := by
  set D := curlMatrix ι (towerSize L N k)
  set G := LinearMap.toMatrix' (gradient (X := ι → ZMod (towerSize L N k)) (ι := ι)
    (Pi.single · 1))
  set Q := LinearMap.toMatrix' (iterLineAverage (ι := ι) L N k)
  set Q' := LinearMap.toMatrix' (iterSiteAverage (ι := ι) L N k)
  have h := isAveragedComplex_iterLineAverage (ι := ι) (L := L) (N := N) k
  obtain ⟨v, hDv, hQv, hRv⟩ := h.exists_gauge_landauGaugeOf x
  obtain ⟨χ, hχ, hGχ⟩ := h.exists_eq v hDv hQv
  rw [LinearMap.toMatrix'_mulVec] at hχ hGχ
  refine ⟨χ, hχ, ?_⟩
  set y := x - v with hy
  have hQx : Q *ᵥ x = 0 := by rw [LinearMap.toMatrix'_mulVec, hx]
  have hQy : Q *ᵥ y = 0 := by rw [hy, mulVec_sub, hQx, hQv, sub_zero]
  have hRy : landauGaugeOf G Q' *ᵥ y = 0 := by rw [hy, mulVec_sub, hRv, sub_self]
  have hDy : D *ᵥ y = D *ᵥ x := by rw [hy, mulVec_sub, hDv, sub_zero]
  have hc := landauCoercivityConst_mul_le_landauFormOf_iter (ι := ι) (L := L) (N := N) k
    one_pos y
  have hform : y ⬝ᵥ (landauFormOf D G Q Q' (1 * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι /
      ((L ^ k : ℕ) : ℝ) ^ 4) *ᵥ y) = (D *ᵥ x) ⬝ᵥ (D *ᵥ x) := by
    have hquad := dotProduct_gaugeFixed_mulVec (D := D) (F := landauGaugeOf G Q')
      (Q := Q) (a := 1 * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ k : ℕ) : ℝ) ^ 4) y y
    simpa only [landauFormOf, conjTranspose_eq_transpose_of_trivial, star_trivial,
      hRy, hQy, hDy, zero_dotProduct, mul_zero, add_zero] using hquad
  have hlap : 0 ≤ y ⬝ᵥ (laplacianFormOf D G Q 0 *ᵥ y) := by
    have hpos := (Matrix.posSemidef_conjTranspose_mul_self D).add
      (Matrix.posSemidef_self_mul_conjTranspose G)
    simpa only [laplacianFormOf, zero_smul, add_zero,
      conjTranspose_eq_transpose_of_trivial, star_trivial] using
      hpos.dotProduct_mulVec_nonneg y
  rw [hform] at hc
  have hγ := landauCoercivityConst_pos ι 1
  have hyy : y ⬝ᵥ y = ∑ l, (x l - gradient (Pi.single · 1) χ l) ^ 2 := by
    rw [dotProduct]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [hy, ← hGχ, sq]
    rfl
  have hxx : (D *ᵥ x) ⬝ᵥ (D *ᵥ x) = ∑ p, curl (Pi.single · 1) x p ^ 2 := by
    rw [curlMatrix_mulVec, dotProduct]
    exact sum_congr rfl fun p _ ↦ (sq _).symm
  rw [← hyy, ← hxx]
  nlinarith [mul_nonneg hγ.le hlap]

end Landau

/-! ### The Hessian on the constraint space -/

section Coercive

variable {L : ℕ} [NeZero L]

variable (L) in
/-- **The Hessian of the `k`-step constraint is coercive, uniformly in `k`**: see the module
documentation. -/
theorem exists_sum_sq_sub_gradient_le_of_iterBlockAverage_eq_zero (hL : 2 ≤ L)
    (hd : 3 ≤ Fintype.card ι) :
    ∃ C > 0, ∀ (N : ℕ) [NeZero N] (k : ℕ) (X : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ),
      iterBlockAverage L N k X = 0 →
      ∃ ϑ : (ι → ZMod (towerSize L N k)) → ℝ, (∀ z, ϑ (iterCentre L N k z) = 0) ∧
        ∑ l, (X l - gradient (Pi.single · 1) ϑ l) ^ 2 ≤
          C * ((L ^ k : ℕ) : ℝ) ^ 2 * ∑ p, curl (Pi.single · 1) X p ^ 2 := by
  classical
  set γ := landauCoercivityConst ι 1 with hγdef
  have hγ : 0 < γ := landauCoercivityConst_pos ι 1
  set d : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hd'
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set CΨ : ℝ := 12 * (d * L) ^ 2 with hCΨ
  have hCΨ0 : 0 ≤ CΨ := by rw [hCΨ]; positivity
  have h8 : 0 ≤ 8 * d * CΨ := mul_nonneg (mul_nonneg (by norm_num) hd0) hCΨ0
  have hq := sq_mul_inv_pow_le_half (ι := ι) hL hd
  refine ⟨(2 + 8 * d * CΨ) / γ, div_pos (by linarith) hγ, fun N _ k X hX ↦ ?_⟩
  -- the coarse gradient of the straight-line averages
  have hline : iterLineAverage L N k X =
      gradient (Pi.single · 1) (iterContourPotential L N k X) := by
    have h := iterBlockAverage_eq_iterLineAverage_sub_gradient k X
    rw [hX] at h
    exact (sub_eq_zero.1 h.symm)
  obtain ⟨θa, hθa⟩ := iterSiteAverage_surjective (ι := ι) (L := L) (N := N) k
    (iterContourPotential L N k X)
  set x := X - gradient (Pi.single · 1) θa with hxdef
  have hx : iterLineAverage L N k x = 0 := by
    rw [hxdef, map_sub, iterLineAverage_gradient, hθa, hline, sub_self]
  obtain ⟨χ, hχ, hcoer⟩ := exists_iterSiteAverage_eq_zero_landau k x hx
  set y := x - gradient (Pi.single · 1) χ with hydef
  have hyy : ∑ l, y l ^ 2 ≤ γ⁻¹ * ((L ^ k : ℕ) : ℝ) ^ 2 * ∑ p, curl (Pi.single · 1) X p ^ 2 := by
    have hcurl : curl (Pi.single · 1) x = curl (Pi.single · 1) X := by
      rw [hxdef, map_sub, curl_gradient, sub_zero]
    rw [hcurl] at hcoer
    set S := ∑ l, (x l - gradient (Pi.single · 1) χ l) ^ 2 with hSdef
    set ℓ2 : ℝ := ((L ^ k : ℕ) : ℝ) ^ 2 with hℓ2
    have hℓ0 : 0 < ℓ2 := by
      have : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
      rw [hℓ2]
      positivity
    have e : ∑ l, y l ^ 2 = S := rfl
    have e2 : S = γ⁻¹ * ℓ2 * (γ * (ℓ2⁻¹ * S)) := by
      rw [show γ⁻¹ * ℓ2 * (γ * (ℓ2⁻¹ * S)) = (γ⁻¹ * γ) * (ℓ2 * ℓ2⁻¹) * S by ring,
        inv_mul_cancel₀ hγ.ne', mul_inv_cancel₀ hℓ0.ne', one_mul, one_mul]
    rw [e, e2]
    exact mul_le_mul_of_nonneg_left hcoer (mul_nonneg (inv_nonneg.2 hγ.le) hℓ0.le)
  -- the values of the gauge at the centres
  set θ := θa + χ with hθ
  have hXy : X = y + gradient (Pi.single · 1) θ := by
    rw [hydef, hxdef, hθ, map_add]
    abel
  have hyline : iterLineAverage L N k y = 0 := by
    rw [hydef, map_sub, hx, iterLineAverage_gradient, hχ, map_zero, sub_zero]
  have hgrad : gradient (Pi.single · 1)
      (θ ∘ iterCentre L N k - iterContourPotential L N k y) = 0 := by
    have h₁ := iterBlockAverage_eq_iterLineAverage_sub_gradient k y
    rw [hyline, zero_sub] at h₁
    have h₂ : iterBlockAverage L N k y + gradient (Pi.single · 1) (θ ∘ iterCentre L N k) = 0 := by
      rw [← iterBlockAverage_gradient, ← map_add, ← hXy, hX]
    rw [h₁, neg_add_eq_sub, sub_eq_zero] at h₂
    rw [map_sub, h₂, sub_self]
  set κ := (θ ∘ iterCentre L N k - iterContourPotential L N k y) 0
  have hκ (z : ι → ZMod N) : θ (iterCentre L N k z) - iterContourPotential L N k y z = κ :=
    eq_of_gradient_eq_zero hgrad z
  -- the gauge vanishing at the centres
  set s : (ι → ZMod (towerSize L N k)) → ℝ :=
    Function.extend (iterCentre L N k) (iterContourPotential L N k y) 0 with hs
  have hsc (z : ι → ZMod N) : s (iterCentre L N k z) = iterContourPotential L N k y z :=
    (iterCentre_injective k).extend_apply _ _ z
  refine ⟨θ - s - fun _ ↦ κ, fun z ↦ ?_, ?_⟩
  · simp only [Pi.sub_apply, hsc]
    have := hκ z
    linarith
  -- the estimate
  have hgc : gradient (Pi.single · 1) (fun _ : ι → ZMod (towerSize L N k) ↦ κ) = 0 := by
    ext l
    simp [gradient_apply]
  have hdiff : X - gradient (Pi.single · 1) (θ - s - fun _ ↦ κ) =
      y + gradient (Pi.single · 1) s := by
    rw [map_sub, map_sub, hgc, sub_zero, hXy]
    abel
  have hss : ∑ x', s x' ^ 2 ≤ ∑ z, iterContourPotential L N k y z ^ 2 := by
    have hsupp : ∀ x' ∉ univ.image (iterCentre L N k), s x' = 0 := fun x' hx' ↦ by
      rw [hs, Function.extend_apply']
      · rfl
      · rintro ⟨z, rfl⟩
        exact hx' (mem_image_of_mem _ (mem_univ z))
    rw [← sum_subset (subset_univ _) fun x' _ hx' ↦ by rw [hsupp x' hx', sq, mul_zero],
      sum_image fun a _ b _ h ↦ iterCentre_injective k h]
    exact le_of_eq (sum_congr rfl fun z _ ↦ by rw [hsc])
  have hgs := sum_sq_gradient_le (ι := ι) s
  have hΨ := sum_sq_iterContourPotential_le (N := N) hq k y
  have hsum : ∑ l, (X l - gradient (Pi.single · 1) (θ - s - fun _ ↦ κ) l) ^ 2 ≤
      2 * ∑ l, y l ^ 2 + 2 * ∑ l, gradient (Pi.single · 1) s l ^ 2 := by
    have e : ∀ l, X l - gradient (Pi.single · 1) (θ - s - fun _ ↦ κ) l =
        y l + gradient (Pi.single · 1) s l := fun l ↦ by
      have := congrFun hdiff l
      simpa only [Pi.sub_apply, Pi.add_apply] using this
    simp only [e]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun l _ ↦ by nlinarith [sq_nonneg (y l - gradient (Pi.single · 1) s l)]
  have hy0 : 0 ≤ ∑ l, y l ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  calc ∑ l, (X l - gradient (Pi.single · 1) (θ - s - fun _ ↦ κ) l) ^ 2
      ≤ 2 * ∑ l, y l ^ 2 + 2 * (4 * d * (CΨ * ∑ l, y l ^ 2)) := by
        refine hsum.trans ?_
        gcongr
        exact hgs.trans (mul_le_mul_of_nonneg_left (hss.trans hΨ) (by linarith))
    _ = (2 + 8 * d * CΨ) * ∑ l, y l ^ 2 := by ring
    _ ≤ (2 + 8 * d * CΨ) *
          (γ⁻¹ * ((L ^ k : ℕ) : ℝ) ^ 2 * ∑ p, curl (Pi.single · 1) X p ^ 2) :=
        mul_le_mul_of_nonneg_left hyy (by linarith)
    _ = (2 + 8 * d * CΨ) / γ * ((L ^ k : ℕ) : ℝ) ^ 2 *
          ∑ p, curl (Pi.single · 1) X p ^ 2 := by ring

end Coercive

end LatticeGauge.Abelian
