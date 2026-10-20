/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.CellStructure

/-!
# Compatible coarse cells

The geometry of [M] Lemma 10.3. A box `B` of cells about `y` lies deep inside an open cell of a
coarse diagonal cell structure of `ℤ³`; the coarse wall group carries `B` into open cells of a
coordinate cell structure of width `L` (doubled width `2 L`), different wall elements into
different coordinate cells, and the coordinate walls avoid every image of the support box of the
source under the fine diagonal wall group. Positions are doubled throughout.

## Main results

* `coordBox`: the cells in an open coordinate box; `le_cellMin_of_mem_coordBox`,
  `cellMax_le_of_mem_coordBox`: the range of a linear form on it; `coordBox_subset_innerCell`;
  `mapsTo_coordBox`: lattice isometries carry boxes about `y` to boxes about the image of `y`.
* `abs_sub_le_of_mem_frameCell`, `lt_sub_of_mem_innerCell`: the spread of heights in one
  coordinate cell and the separation of heights in two different inner cells;
  `IsWallElement.ne_of_mem_coordCell`: **different images lie in different coordinate cells**,
  for any frame separating points whose margins dominate the coordinate width.
* `IsWallElement.diag_displacement`, `IsWallElement.exists_diag_apply_eq`: **the image centre** of a
  diagonal wall element, `g y = y + L m + s(a)` with the remainder `diagRemainder t a` of the
  reflection exponents `a`.
* `IsWallElement.exists_mapsTo_coordCell`: every coarse image of `B` lies in a coordinate cell;
  `IsWallElement.exists_mapsTo_coordCell_of_avoid`: **coordinate avoidance**, every fine image of
  the source box lies in a coordinate cell when the coordinate origins avoid the residue classes
  `diagRemSet`; `exists_odd_forall_not_dvd`: the pigeonhole choice of such origins.
* `exists_coarseOrigin`: aligned coarse origins with prescribed offsets of `y`;
  `compatibleCells`: **[M] Lemma 10.3** (geometry).

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host: §10.1 and
  Lemma 10.3.
-/

@[expose] public section

open Finset Set

namespace CubicalCochain

open CubicalCell

/-! ### Coordinate boxes -/

section Box

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {k : ℕ}

/-- The `ℓ¹` norm `∑ᵢ |w i|` of an integer vector. -/
def l1Int (w : ι → ℤ) : ℤ := ∑ i, |w i|

omit [LinearOrder ι] in
theorem l1Int_neg (w : ι → ℤ) : l1Int (-w) = l1Int w := by
  simp [l1Int]

/-- **The coordinate box** of doubled radius `R` about `y`: the cells whose cube lies in the open
box `y + (-R/2, R/2)ⁱ`. -/
def coordBox (y : ι → ℤ) (R : ℤ) (k : ℕ) : Set (CubicalCell (ι → ℤ) ι k) :=
  boxCells coordFrame (fun μ ↦ 2 * y μ - R) (fun μ ↦ 2 * y μ + R) k

theorem cellMin_coordFrame (μ : ι) (c : CubicalCell (ι → ℤ) ι k) :
    cellMin (coordFrame μ) c = c.site μ := by
  simp [cellMin, coordFrame, Pi.single_apply, apply_ite (min (0 : ℤ))]

theorem cellMax_coordFrame (μ : ι) (c : CubicalCell (ι → ℤ) ι k) :
    cellMax (coordFrame μ) c = c.site μ + if μ ∈ (c.dirs : Finset ι) then 1 else 0 := by
  simp [cellMax, coordFrame, Pi.single_apply, apply_ite (max (0 : ℤ))]

theorem cellMin_eq_sum (w : ι → ℤ) (c : CubicalCell (ι → ℤ) ι k) :
    cellMin w c = ∑ i, (w i * c.site i + if i ∈ (c.dirs : Finset ι) then min 0 (w i) else 0) := by
  rw [cellMin, sum_add_distrib, sum_ite_mem, Finset.univ_inter]

theorem site_bounds_of_mem_coordBox {y : ι → ℤ} {R : ℤ} {c : CubicalCell (ι → ℤ) ι k}
    (hc : c ∈ coordBox y R k) (i : ι) :
    2 * y i - R < 2 * c.site i ∧
      2 * (c.site i + if i ∈ (c.dirs : Finset ι) then 1 else 0) < 2 * y i + R := by
  have h1 := (hc i).1
  have h2 := (hc i).2
  rw [cellMin_coordFrame] at h1
  rw [cellMax_coordFrame] at h2
  exact ⟨h1, h2⟩

/-- The least value of a linear form on a cell of a coordinate box. -/
theorem le_cellMin_of_mem_coordBox {y : ι → ℤ} {R : ℤ} {c : CubicalCell (ι → ℤ) ι k}
    (hc : c ∈ coordBox y R k) (w : ι → ℤ) :
    2 * dotInt w y - l1Int w * R ≤ 2 * cellMin w c := by
  rw [cellMin_eq_sum, dotInt, l1Int, mul_sum, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  obtain ⟨h1, h2⟩ := site_bounds_of_mem_coordBox hc i
  split_ifs at h2 ⊢ with hi
  · rcases le_or_gt 0 (w i) with hw | hw
    · rw [min_eq_left hw, abs_of_nonneg hw]; nlinarith
    · rw [min_eq_right hw.le, abs_of_neg hw]; nlinarith
  · rcases le_or_gt 0 (w i) with hw | hw
    · rw [abs_of_nonneg hw]; nlinarith
    · rw [abs_of_neg hw]; nlinarith

/-- The greatest value of a linear form on a cell of a coordinate box. -/
theorem cellMax_le_of_mem_coordBox {y : ι → ℤ} {R : ℤ} {c : CubicalCell (ι → ℤ) ι k}
    (hc : c ∈ coordBox y R k) (w : ι → ℤ) :
    2 * cellMax w c ≤ 2 * dotInt w y + l1Int w * R := by
  have h := le_cellMin_of_mem_coordBox hc (-w)
  rw [cellMin_neg, l1Int_neg] at h
  simp only [dotInt, Pi.neg_apply, neg_mul, sum_neg_distrib] at h
  simp only [dotInt]
  linarith

/-- **A box lies in an inner cell** when its heights, widened by the `ℓ¹` norms, lie inside. -/
theorem coordBox_subset_innerCell {α : Type*} {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ} {D κ : α → ℤ}
    {y : ι → ℤ} {R : ℤ}
    (hlo : ∀ a, A a + W * κ a + D a < 2 * dotInt (n a) y - l1Int (n a) * R)
    (hhi : ∀ a, 2 * dotInt (n a) y + l1Int (n a) * R < A a + W * (κ a + 1) - D a) :
    coordBox y R k ⊆ innerCell n A W D κ k := fun _ hc a ↦
  ⟨(hlo a).trans_le (le_cellMin_of_mem_coordBox hc (n a)),
    (cellMax_le_of_mem_coordBox hc (n a)).trans_lt (hhi a)⟩

/-- **Lattice isometries carry boxes to boxes**: the image of the box about `y` lies in the box of
the same radius about the image of `y`. -/
theorem mapsTo_coordBox (σ : ι ≃ ι) (s : ι → ℤˣ) (v y : ι → ℤ) (R : ℤ) (k : ℕ) :
    MapsTo (cubicalCellEquiv (isometry σ s v) σ s (unitStep ι) k) (coordBox y R k)
      (coordBox (isometry σ s v y) R k) := by
  intro c hc μ
  refine mapsTo_slabCells (σ := σ) (s := s) (v := v) (w := coordFrame μ)
    (w' := fun i ↦ coordFrame μ (σ i) * s i) (fun i ↦ rfl) _ _ k ?_
  have hw' : (fun i ↦ coordFrame μ (σ i) * s i) = (s (σ.symm μ) : ℤ) • coordFrame (σ.symm μ) := by
    funext i
    simp only [coordFrame, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = σ.symm μ
    · subst hi; simp
    · have : σ i ≠ μ := fun h ↦ hi (by rw [← h]; simp)
      simp [hi, this]
  have hgy : isometry σ s v y μ = s (σ.symm μ) * y (σ.symm μ) + v μ := by
    simp [isometry_apply, signedPerm_apply]
  have hcν := hc (σ.symm μ)
  dsimp only at hcν ⊢
  rw [hw', dotInt_coordFrame, hgy]
  rcases Int.units_eq_one_or (s (σ.symm μ)) with h | h
  · rw [h, Units.val_one, one_smul]
    convert hcν using 2 <;> ring
  · rw [h, Units.val_neg, Units.val_one, neg_one_smul, slabCells_neg]
    convert hcν using 2 <;> ring

/-- A box lies in the coordinate cell whose walls bound its doubled coordinates. -/
theorem coordBox_subset_frameCell {x o κ : ι → ℤ} {R P : ℤ}
    (h : ∀ μ, o μ + P * κ μ ≤ 2 * x μ - R ∧ 2 * x μ + R ≤ o μ + P * (κ μ + 1)) :
    coordBox x R k ⊆ frameCell coordFrame o P κ k :=
  boxCells_mono (fun μ ↦ (h μ).1) (fun μ ↦ (h μ).2)

/-! ### Spread and separation of heights -/

/-- **The spread of heights in one coordinate cell**: for two cells of one open coordinate cell of
doubled width `P`, the doubled heights of their sites differ by at most `‖w‖₁ P`. -/
theorem abs_sub_le_of_mem_frameCell {o κ : ι → ℤ} {P : ℤ} {c c' : CubicalCell (ι → ℤ) ι k}
    (hc : c ∈ frameCell coordFrame o P κ k) (hc' : c' ∈ frameCell coordFrame o P κ k)
    (w : ι → ℤ) : |2 * dotInt w c.site - 2 * dotInt w c'.site| ≤ l1Int w * P := by
  have hμ : ∀ μ, |2 * c.site μ - 2 * c'.site μ| ≤ P := by
    intro μ
    have h1 := (hc μ).1
    have h2 := (hc μ).2
    have h3 := (hc' μ).1
    have h4 := (hc' μ).2
    rw [cellMin_coordFrame] at h1 h3
    rw [cellMax_coordFrame] at h2 h4
    dsimp only at h1 h2 h3 h4
    rw [abs_le]
    constructor <;> split_ifs at h2 h4 <;> linarith
  rw [dotInt, dotInt, mul_sum, mul_sum, ← sum_sub_distrib, l1Int, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun μ _ ↦ ?_)
  rw [show 2 * (w μ * c.site μ) - 2 * (w μ * c'.site μ) =
    w μ * (2 * c.site μ - 2 * c'.site μ) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (hμ μ) (abs_nonneg _)

omit [LinearOrder ι] in
/-- **Separation of heights in two inner cells**: cells of inner cells with margins `D` in layers
`K a < K' a` have doubled heights more than `2 D a` apart. -/
theorem lt_sub_of_mem_innerCell {α : Type*} {n : α → ι → ℤ} {A D : α → ℤ} {W : ℤ} (hW : 0 ≤ W)
    {K K' : α → ℤ} {c c' : CubicalCell (ι → ℤ) ι k} (hc : c ∈ innerCell n A W D K k)
    (hc' : c' ∈ innerCell n A W D K' k) {a : α} (hK : K a < K' a) :
    2 * D a < 2 * dotInt (n a) c'.site - 2 * dotInt (n a) c.site := by
  have h1 := (hc a).2
  have h2 := (hc' a).1
  have h3 := cellMin_le_dotInt_site (n a) c'
  have h4 := dotInt_site_le_cellMax (n a) c
  have h5 : W * (K a + 1) ≤ W * K' a := mul_le_mul_of_nonneg_left (by omega) hW
  dsimp only at h1 h2
  linarith

/-- **Different images lie in different coordinate cells** ([M] Lemma 10.3): for a frame
separating points, two different wall elements carry a cell deep inside an open cell (margins
`D a ≥ ‖n a‖₁ P / 2`) into different open coordinate cells of doubled width `P`. -/
theorem IsWallElement.ne_of_mem_coordCell {α : Type*} {n : α → ι → ℤ} {A : α → ℤ} {W : ℤ}
    (hsep : ∀ x y : ι → ℤ, (∀ a, dotInt (n a) x = dotInt (n a) y) → x = y) (hW : 0 ≤ W)
    {σ σ' : ι ≃ ι} {s s' : ι → ℤˣ} {v v' : ι → ℤ} {ε ε' : α → ℤˣ} {lam lam' : α → ℤ}
    (h : IsWallElement n A W σ s v ε lam) (h' : IsWallElement n A W σ' s' v' ε' lam')
    (hne : ¬(σ = σ' ∧ s = s' ∧ v = v')) {D κ₀ : α → ℤ} {o : ι → ℤ} {P : ℤ}
    (hD : ∀ a, l1Int (n a) * P ≤ 2 * D a) {c : CubicalCell (ι → ℤ) ι k}
    (hc : c ∈ innerCell n A W D κ₀ k) {κ₁ κ₂ : ι → ℤ}
    (h₁ : cubicalCellEquiv (isometry σ s v) σ s (unitStep ι) k c ∈ frameCell coordFrame o P κ₁ k)
    (h₂ : cubicalCellEquiv (isometry σ' s' v') σ' s' (unitStep ι) k c ∈
      frameCell coordFrame o P κ₂ k) : κ₁ ≠ κ₂ := by
  rintro rfl
  obtain ⟨a, ha⟩ : ∃ a, layerImage (ε a) (lam a) (κ₀ a) ≠ layerImage (ε' a) (lam' a) (κ₀ a) := by
    by_contra hall
    push Not at hall
    exact hne (h.eq_of_layerImage_eq hsep h' κ₀ hall)
  have i₁ := h.mapsTo_innerCell D κ₀ k hc
  have i₂ := h'.mapsTo_innerCell D κ₀ k hc
  have hspread := abs_sub_le_of_mem_frameCell h₁ h₂ (n a)
  rw [abs_le] at hspread
  rcases lt_or_gt_of_ne ha with hlt | hlt
  · have := lt_sub_of_mem_innerCell hW i₁ i₂ (a := a) hlt
    linarith [hD a]
  · have := lt_sub_of_mem_innerCell hW i₂ i₁ (a := a) hlt
    linarith [hD a]

end Box

/-! ### Image centres of diagonal wall elements -/

/-- The exponent `a ∈ {0, 1}` of the reflection in the normal form: `0` for the sign `1`, `1` for
the sign `-1`. -/
def reflExponent (e : ℤˣ) : ℤ := if e = 1 then 0 else 1

theorem one_sub_eq_two_mul_reflExponent (e : ℤˣ) : (1 : ℤ) - e = 2 * reflExponent e := by
  unfold reflExponent
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp
  · split_ifs with h
    · exact absurd h (by decide)
    · norm_num

theorem reflExponent_eq_zero_or_one (e : ℤˣ) : reflExponent e = 0 ∨ reflExponent e = 1 := by
  unfold reflExponent
  split_ifs <;> simp

/-- The remainder `s(a)` of the image centre of a diagonal wall element with reflection exponents
`a`, for the offsets `t` of the centre from the origins. -/
def diagRemainder (t a : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![-(a 0 * t 0 + a 1 * t 1), a 0 * t 0 - a 1 * t 1, -(a 2 * t 2)]

/-- The possible remainders in each coordinate: four in the first two, two in the third. -/
def diagRemSet (t : Fin 3 → ℤ) : Fin 3 → Finset ℤ :=
  ![{0, -t 0, -t 1, -(t 0 + t 1)}, {0, t 0, -t 1, t 0 - t 1}, {0, -t 2}]

theorem diagRemainder_mem_diagRemSet (t : Fin 3 → ℤ) {a : Fin 3 → ℤ}
    (ha : ∀ i, a i = 0 ∨ a i = 1) (μ : Fin 3) : diagRemainder t a μ ∈ diagRemSet t μ := by
  rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> rcases ha 2 with h2 | h2 <;>
    fin_cases μ <;> simp [diagRemainder, diagRemSet, h0, h1, h2]

theorem card_diagRemSet_le (t : Fin 3 → ℤ) (μ : Fin 3) : (diagRemSet t μ).card ≤ 4 := by
  fin_cases μ
  · exact card_le_four
  · exact card_le_four
  · exact card_le_two.trans (by norm_num)

variable {A : Fin 3 → ℤ} {W : ℤ} {σ : Fin 3 ≃ Fin 3} {s : Fin 3 → ℤˣ} {v : Fin 3 → ℤ}
  {ε : Fin 3 → ℤˣ} {lam : Fin 3 → ℤ}

/-- **The displacement of a diagonal wall element** in coordinates, through the offsets
`2 ℓ_a(y) - A_a` of `y` from the origins. -/
theorem IsWallElement.diag_displacement (h : IsWallElement diagFrame A W σ s v ε lam)
    (y : Fin 3 → ℤ) :
    4 * (isometry σ s v y 0 - y 0) = W * (lam 0 + lam 1) -
        2 * reflExponent (ε 0) * (2 * (y 0 - y 1) - A 0) -
        2 * reflExponent (ε 1) * (2 * (y 0 + y 1) - A 1) ∧
      4 * (isometry σ s v y 1 - y 1) = W * (lam 1 - lam 0) -
        2 * reflExponent (ε 1) * (2 * (y 0 + y 1) - A 1) +
        2 * reflExponent (ε 0) * (2 * (y 0 - y 1) - A 0) ∧
      2 * (isometry σ s v y 2 - y 2) = W * lam 2 - 2 * reflExponent (ε 2) * (2 * y 2 - A 2) := by
  have hg0 := h.isFrameIsometry.dotInt_isometry 0 v y
  have hg1 := h.isFrameIsometry.dotInt_isometry 1 v y
  have hg2 := h.isFrameIsometry.dotInt_isometry 2 v y
  have e0 := h.height 0
  have e1 := h.height 1
  have e2 := h.height 2
  rw [dotInt_diagFrame_zero, dotInt_diagFrame_zero, dotInt_diagFrame_zero] at hg0
  rw [dotInt_diagFrame_one, dotInt_diagFrame_one, dotInt_diagFrame_one] at hg1
  rw [dotInt_diagFrame_two, dotInt_diagFrame_two, dotInt_diagFrame_two] at hg2
  rw [dotInt_diagFrame_zero] at e0
  rw [dotInt_diagFrame_one] at e1
  rw [dotInt_diagFrame_two] at e2
  have f0 := one_sub_eq_two_mul_reflExponent (ε 0)
  have f1 := one_sub_eq_two_mul_reflExponent (ε 1)
  have f2 := one_sub_eq_two_mul_reflExponent (ε 2)
  refine ⟨?_, ?_, ?_⟩
  · linear_combination 2 * hg0 + 2 * hg1 + e0 + e1 + (A 0 - 2 * (y 0 - y 1)) * f0 +
      (A 1 - 2 * (y 0 + y 1)) * f1
  · linear_combination 2 * hg1 - 2 * hg0 + e1 - e0 + (A 1 - 2 * (y 0 + y 1)) * f1 -
      (A 0 - 2 * (y 0 - y 1)) * f0
  · linear_combination 2 * hg2 + e2 + (A 2 - 2 * y 2) * f2

/-- **The image centre of a diagonal wall element** ([M] Lemma 10.3): if the doubled width is
`2 q L` and the offsets of `y` decompose as `L p_a + t_a`, then `g y = y + L m + s(a)` with the
remainder `diagRemainder t a` of the reflection exponents `a`. -/
theorem IsWallElement.exists_diag_apply_eq (h : IsWallElement diagFrame A W σ s v ε lam)
    {q L : ℤ} (hW : W = 2 * q * L) {y p t : Fin 3 → ℤ}
    (h0 : 2 * (y 0 - y 1) - A 0 = 2 * (p 0 * L + t 0))
    (h1 : 2 * (y 0 + y 1) - A 1 = 2 * (p 1 * L + t 1)) (h2 : 2 * y 2 - A 2 = p 2 * L + t 2) :
    ∃ m : Fin 3 → ℤ, ∀ μ, isometry σ s v y μ =
      y μ + L * m μ + diagRemainder t (fun i ↦ reflExponent (ε i)) μ := by
  obtain ⟨d0, d1, d2⟩ := h.diag_displacement y
  obtain ⟨z0, hz0⟩ := h.even 0
  obtain ⟨z1, hz1⟩ := h.even 1
  obtain ⟨z2, hz2⟩ := h.even 2
  rw [hW, hz0, hz1] at d0 d1
  rw [hW, hz2] at d2
  set a0 := reflExponent (ε 0)
  set a1 := reflExponent (ε 1)
  set a2 := reflExponent (ε 2)
  refine ⟨![q * (z0 + z1) - a0 * p 0 - a1 * p 1, q * (z1 - z0) - a1 * p 1 + a0 * p 0,
    2 * q * z2 - a2 * p 2], fun μ ↦ ?_⟩
  fin_cases μ
  · change isometry σ s v y 0 =
      y 0 + L * (q * (z0 + z1) - a0 * p 0 - a1 * p 1) + -(a0 * t 0 + a1 * t 1)
    refine mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num) ?_
    linear_combination d0 - 2 * a0 * h0 - 2 * a1 * h1
  · change isometry σ s v y 1 =
      y 1 + L * (q * (z1 - z0) - a1 * p 1 + a0 * p 0) + (a0 * t 0 - a1 * t 1)
    refine mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num) ?_
    linear_combination d1 - 2 * a1 * h1 + 2 * a0 * h0
  · change isometry σ s v y 2 = y 2 + L * (2 * q * z2 - a2 * p 2) + -(a2 * t 2)
    refine mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) ?_
    linear_combination d2 - 2 * a2 * h2

theorem reflExponent_mem (ε : Fin 3 → ℤˣ) (i : Fin 3) :
    (fun i ↦ reflExponent (ε i)) i = 0 ∨ (fun i ↦ reflExponent (ε i)) i = 1 :=
  reflExponent_eq_zero_or_one (ε i)

/-- The remainders are bounded by `2 h - 1` for offsets in `[0, h)`, `[0, h)` and `[0, 2h)`. -/
theorem diagRemainder_bounds {t a : Fin 3 → ℤ} {h : ℤ} (ha : ∀ i, a i = 0 ∨ a i = 1)
    (ht0 : 0 ≤ t 0 ∧ t 0 < h) (ht1 : 0 ≤ t 1 ∧ t 1 < h) (ht2 : 0 ≤ t 2 ∧ t 2 < 2 * h)
    (μ : Fin 3) : -(2 * h - 1) ≤ diagRemainder t a μ ∧ diagRemainder t a μ ≤ 2 * h - 1 := by
  rcases ha 0 with h0 | h0 <;> rcases ha 1 with h1 | h1 <;> rcases ha 2 with h2 | h2 <;>
    fin_cases μ <;> simp [diagRemainder, h0, h1, h2] <;> omega

/-- **Every coarse image of the box lies in a coordinate cell** ([M] Lemma 10.3): with the
offsets of `y` from the coarse origins decomposed as `L p_a + t_a`, `t ∈ [0,h) × [0,h) × [0,2h)`,
and coordinate origins `o` keeping the doubled distance `R + 2 (2h - 1)` from `2 y`, the image of
the box of doubled radius `R` lies in the coordinate cell of doubled width `2 L` indexed by `m`. -/
theorem IsWallElement.exists_mapsTo_coordCell (h : IsWallElement diagFrame A W σ s v ε lam)
    {q L hw : ℤ} (hW : W = 2 * q * L) {y p t o : Fin 3 → ℤ}
    (h0 : 2 * (y 0 - y 1) - A 0 = 2 * (p 0 * L + t 0))
    (h1 : 2 * (y 0 + y 1) - A 1 = 2 * (p 1 * L + t 1)) (h2 : 2 * y 2 - A 2 = p 2 * L + t 2)
    (ht0 : 0 ≤ t 0 ∧ t 0 < hw) (ht1 : 0 ≤ t 1 ∧ t 1 < hw) (ht2 : 0 ≤ t 2 ∧ t 2 < 2 * hw)
    {R : ℤ} (ho : ∀ μ, o μ ≤ 2 * y μ - R - 2 * (2 * hw - 1) ∧
      2 * y μ + R + 2 * (2 * hw - 1) ≤ o μ + 2 * L) (k : ℕ) :
    ∃ κ : Fin 3 → ℤ, MapsTo (cubicalCellEquiv (isometry σ s v) σ s (unitStep (Fin 3)) k)
      (coordBox y R k) (frameCell coordFrame o (2 * L) κ k) := by
  obtain ⟨m, hm⟩ := h.exists_diag_apply_eq hW h0 h1 h2
  refine ⟨m, (mapsTo_coordBox σ s v y R k).mono_right (coordBox_subset_frameCell fun μ ↦ ?_)⟩
  have hb := diagRemainder_bounds (reflExponent_mem ε) ht0 ht1 ht2 μ
  rw [hm μ]
  constructor <;> linarith [ho μ]

/-! ### Coordinate avoidance -/

/-- **Pigeonhole choice of an origin**: fewer than `h` forbidden values leave an odd number in
`(a, a + 2h]` outside all their classes modulo `2h`. -/
theorem exists_odd_forall_not_dvd (h : ℕ) (F : Finset ℤ) (hF : F.card < h) (a : ℤ) :
    ∃ o, a < o ∧ o ≤ a + 2 * h ∧ Odd o ∧ ∀ f ∈ F, ¬ (2 * (h : ℤ) ∣ o - f) := by
  classical
  obtain ⟨o₀, ho₀a, ho₀b, r, hr⟩ : ∃ o₀, a < o₀ ∧ o₀ ≤ a + 2 ∧ Odd o₀ := by
    rcases Int.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨a + 1, by omega, by omega, ⟨r, by omega⟩⟩
    · exact ⟨a + 2, by omega, by omega, ⟨r + 1, by omega⟩⟩
  by_contra hcon
  push Not at hcon
  have hbad : ∀ j ∈ Finset.range h, ∃ f ∈ F, 2 * (h : ℤ) ∣ o₀ + 2 * (j : ℤ) - f := fun j hj ↦ by
    have hj' := Finset.mem_range.1 hj
    exact hcon (o₀ + 2 * j) (by omega) (by omega) ⟨r + j, by omega⟩
  choose! φ hφF hφ using hbad
  have hinj : Set.InjOn φ (Finset.range h : Set ℕ) := by
    intro j hj j' hj' hjj
    have h1 := hφ j hj
    have h2 := hφ j' hj'
    rw [hjj] at h1
    have h3 : 2 * (h : ℤ) ∣ 2 * ((j : ℤ) - j') := by
      convert dvd_sub h1 h2 using 1
      ring
    have h4 : (h : ℤ) ∣ (j : ℤ) - j' := (mul_dvd_mul_iff_left two_ne_zero).1 h3
    have hj1 := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    have hj2 := Finset.mem_range.1 (Finset.mem_coe.1 hj')
    have := Int.eq_zero_of_abs_lt_dvd h4 (by rw [abs_lt]; constructor <;> omega)
    omega
  have := card_le_card_of_injOn φ (fun j hj ↦ hφF j (Finset.mem_coe.1 hj)) hinj
  simp only [card_range] at this
  omega

/-- **The walls avoid a box about an admissible residue**: if the odd origin `o` avoids the
classes of `2 Y + 2u + 1`, `-r ≤ u < r`, modulo `2h`, and `X ≡ Y` modulo `h`, then no wall
`o + P j` (`2h ∣ P`) lies strictly within `2r + 1` of `2 X`. -/
theorem not_mem_Ioo_of_forall_not_dvd {h P o X Y r : ℤ} (hP : 2 * h ∣ P) (ho : Odd o)
    (hXY : h ∣ X - Y) (hav : ∀ u, -r ≤ u → u < r → ¬ (2 * h ∣ o - (2 * Y + 2 * u + 1)))
    (j : ℤ) : ¬ (2 * X - (2 * r + 1) < o + P * j ∧ o + P * j < 2 * X + (2 * r + 1)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨w, hw⟩ := ho
  obtain ⟨p, hp⟩ := hP
  obtain ⟨z, hz⟩ := hXY
  have e : P * j = 2 * (h * p * j) := by rw [hp]; ring
  rw [e] at h1 h2
  refine hav (w + h * p * j - X) ?_ ?_ ⟨z - p * j, ?_⟩
  · generalize h * p * j = M at h1 h2
    omega
  · generalize h * p * j = M at h1 h2
    omega
  · linear_combination hw + 2 * hz

/-- The first wall below a box: if no wall `o + P j` lies strictly within `R` of `x`, the box of
doubled radius `R` about `x` lies between two consecutive walls. -/
theorem exists_le_of_forall_not_mem_Ioo {o P x R : ℤ} (hP : 0 < P)
    (h : ∀ j : ℤ, ¬ (x - R < o + P * j ∧ o + P * j < x + R)) :
    ∃ j : ℤ, o + P * j ≤ x - R ∧ x + R ≤ o + P * (j + 1) := by
  refine ⟨(x - R - o) / P, ?_, ?_⟩
  · have := Int.mul_ediv_self_le (x := x - R - o) hP.ne'
    linarith
  · have h1 := Int.lt_mul_ediv_self_add (x := x - R - o) hP
    by_contra hcon
    push Not at hcon
    exact h ((x - R - o) / P + 1) ⟨by linarith, by linarith⟩

/-- **Coordinate avoidance** ([M] Lemma 10.3): if the odd coordinate origins avoid the classes of
the doubled remainders `2 (y μ + ρ) + 2u + 1`, `ρ ∈ diagRemSet t μ`, `-r ≤ u < r`, modulo `2h`,
then every image of the box of doubled radius `2 r + 1` about `y` under the fine diagonal wall
group of doubled width `2 h` lies in an open coordinate cell of doubled width `P`, `2h ∣ P`. -/
theorem IsWallElement.exists_mapsTo_coordCell_of_avoid
    (hg : IsWallElement diagFrame A W σ s v ε lam) {h : ℤ} (hW : W = 2 * h)
    {y t o : Fin 3 → ℤ} (h0 : 2 * (y 0 - y 1) - A 0 = 2 * t 0)
    (h1 : 2 * (y 0 + y 1) - A 1 = 2 * t 1) (h2 : 2 * y 2 - A 2 = t 2)
    {P r : ℤ} (hP0 : 0 < P) (hP : 2 * h ∣ P) (hodd : ∀ μ, Odd (o μ))
    (hav : ∀ μ, ∀ ρ ∈ diagRemSet t μ, ∀ u, -r ≤ u → u < r →
      ¬ (2 * h ∣ o μ - (2 * (y μ + ρ) + 2 * u + 1))) (k : ℕ) :
    ∃ κ : Fin 3 → ℤ, MapsTo (cubicalCellEquiv (isometry σ s v) σ s (unitStep (Fin 3)) k)
      (coordBox y (2 * r + 1) k) (frameCell coordFrame o P κ k) := by
  obtain ⟨m, hm⟩ := hg.exists_diag_apply_eq (q := 1) (p := 0) (by rw [hW]; ring)
    (by simpa using h0) (by simpa using h1) (by simpa using h2)
  have hwall : ∀ μ, ∃ j : ℤ, o μ + P * j ≤ 2 * isometry σ s v y μ - (2 * r + 1) ∧
      2 * isometry σ s v y μ + (2 * r + 1) ≤ o μ + P * (j + 1) := fun μ ↦
    exists_le_of_forall_not_mem_Ioo hP0 (not_mem_Ioo_of_forall_not_dvd hP (hodd μ)
      (Y := y μ + diagRemainder t (fun i ↦ reflExponent (ε i)) μ) ⟨m μ, by rw [hm μ]; ring⟩
      (hav μ _ (diagRemainder_mem_diagRemSet t (reflExponent_mem ε) μ)))
  choose κ hκ using hwall
  exact ⟨κ, (mapsTo_coordBox σ s v y _ k).mono_right
    (coordBox_subset_frameCell fun μ ↦ ⟨(hκ μ).1, (hκ μ).2⟩)⟩

/-- The forbidden values of the coordinate origin in the coordinate `μ`. -/
def forbiddenOrigins (y t : Fin 3 → ℤ) (r : ℤ) (μ : Fin 3) : Finset ℤ :=
  (diagRemSet t μ ×ˢ Finset.Ico (-r) r).image fun x ↦ 2 * (y μ + x.1) + 2 * x.2 + 1

theorem card_forbiddenOrigins_le (y t : Fin 3 → ℤ) {r : ℤ} (hr : 0 ≤ r) (μ : Fin 3) :
    ((forbiddenOrigins y t r μ).card : ℤ) ≤ 8 * r := by
  have h1 := card_image_le (s := diagRemSet t μ ×ˢ Finset.Ico (-r) r)
    (f := fun x ↦ 2 * (y μ + x.1) + 2 * x.2 + 1)
  rw [card_product, Int.card_Ico] at h1
  have h2 := card_diagRemSet_le t μ
  have h3 : ((r - -r).toNat : ℤ) = 2 * r := by omega
  have h4 : ((forbiddenOrigins y t r μ).card : ℤ) ≤
      ((diagRemSet t μ).card : ℤ) * ((r - -r).toNat : ℤ) := by exact_mod_cast h1
  rw [h3] at h4
  nlinarith

/-- **The coordinate origins exist** ([M] Lemma 10.3): when `8 r < h`, every interval
`(a μ, a μ + 2h]` contains an odd origin avoiding all forbidden classes modulo `2h`. -/
theorem exists_coordOrigin (y t : Fin 3 → ℤ) {r : ℤ} (hr : 0 ≤ r) (h : ℕ) (hrh : 8 * r < h)
    (a : Fin 3 → ℤ) :
    ∃ o : Fin 3 → ℤ, ∀ μ, a μ < o μ ∧ o μ ≤ a μ + 2 * h ∧ Odd (o μ) ∧
      ∀ ρ ∈ diagRemSet t μ, ∀ u, -r ≤ u → u < r →
        ¬ (2 * (h : ℤ) ∣ o μ - (2 * (y μ + ρ) + 2 * u + 1)) := by
  have hex : ∀ μ, ∃ o, a μ < o ∧ o ≤ a μ + 2 * h ∧ Odd o ∧
      ∀ f ∈ forbiddenOrigins y t r μ, ¬ (2 * (h : ℤ) ∣ o - f) := fun μ ↦
    exists_odd_forall_not_dvd h _ (by have := card_forbiddenOrigins_le y t hr μ; omega) (a μ)
  choose o ho using hex
  refine ⟨o, fun μ ↦ ⟨(ho μ).1, (ho μ).2.1, (ho μ).2.2.1, fun ρ hρ u hu1 hu2 ↦ ?_⟩⟩
  exact (ho μ).2.2.2 _ (mem_image.2 ⟨(ρ, u),
    Finset.mem_product.2 ⟨hρ, Finset.mem_Ico.2 ⟨hu1, hu2⟩⟩, rfl⟩)

/-! ### Coarse origins and the lemma -/

/-- **Aligned coarse origins with prescribed offsets** ([M] Lemma 10.3): for fine origins `A` with
`A 0, A 1` even and a fine doubled width `2 h`, there are coarse origins `A' ≡ A` modulo `2h`, with
`A' 0, A' 1` even, at which the offsets of `y` are `L p_a + t_a` with `t ∈ [0,h) × [0,h) × [0,2h)`
(the third one doubled). -/
theorem exists_coarseOrigin {A : Fin 3 → ℤ} (hA0 : 2 ∣ A 0) (hA1 : 2 ∣ A 1) {h : ℤ} (hh : 0 < h)
    (y p : Fin 3 → ℤ) (L : ℤ) :
    ∃ A' t : Fin 3 → ℤ, (∀ a, 2 * h ∣ A' a - A a) ∧ 2 ∣ A' 0 ∧ 2 ∣ A' 1 ∧
      2 * (y 0 - y 1) - A' 0 = 2 * (p 0 * L + t 0) ∧
      2 * (y 0 + y 1) - A' 1 = 2 * (p 1 * L + t 1) ∧ 2 * y 2 - A' 2 = 2 * p 2 * L + t 2 ∧
      (0 ≤ t 0 ∧ t 0 < h) ∧ (0 ≤ t 1 ∧ t 1 < h) ∧ (0 ≤ t 2 ∧ t 2 < 2 * h) := by
  obtain ⟨b0, hb0⟩ := hA0
  obtain ⟨b1, hb1⟩ := hA1
  set t0 := ((y 0 - y 1) - b0 - p 0 * L) % h
  set t1 := ((y 0 + y 1) - b1 - p 1 * L) % h
  set t2 := (2 * y 2 - A 2 - 2 * p 2 * L) % (2 * h)
  refine ⟨![2 * (y 0 - y 1) - 2 * (p 0 * L + t0), 2 * (y 0 + y 1) - 2 * (p 1 * L + t1),
    2 * y 2 - 2 * p 2 * L - t2], ![t0, t1, t2], fun a ↦ ?_, ⟨(y 0 - y 1) - (p 0 * L + t0), by
      simp; ring⟩, ⟨(y 0 + y 1) - (p 1 * L + t1), by simp; ring⟩, by simp, by simp,
      by simp; ring, ⟨Int.emod_nonneg _ hh.ne', Int.emod_lt_of_pos _ hh⟩,
      ⟨Int.emod_nonneg _ hh.ne', Int.emod_lt_of_pos _ hh⟩,
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩⟩
  fin_cases a
  · have := Int.mul_ediv_add_emod ((y 0 - y 1) - b0 - p 0 * L) h
    exact ⟨((y 0 - y 1) - b0 - p 0 * L) / h, by
      simp only [Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]; rw [hb0]; linarith⟩
  · have := Int.mul_ediv_add_emod ((y 0 + y 1) - b1 - p 1 * L) h
    exact ⟨((y 0 + y 1) - b1 - p 1 * L) / h, by
      simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hb1]; linarith⟩
  · have := Int.mul_ediv_add_emod (2 * y 2 - A 2 - 2 * p 2 * L) (2 * h)
    exact ⟨(2 * y 2 - A 2 - 2 * p 2 * L) / (2 * h), by simp; linarith⟩

theorem l1Int_diagFrame_zero : l1Int (diagFrame 0) = 2 := by
  simp [l1Int, diagFrame, diagonalNormal, Fin.sum_univ_three]

theorem l1Int_diagFrame_one : l1Int (diagFrame 1) = 2 := by
  simp [l1Int, diagFrame, antidiagonalNormal, Fin.sum_univ_three]

theorem l1Int_diagFrame_two : l1Int (diagFrame 2) = 1 := by
  simp [l1Int, diagFrame, Fin.sum_univ_three]

/-- **[M] Lemma 10.3 (compatible coarse cells), geometry.** Let the fine diagonal cell structure
of `ℤ³` have doubled origins `A` (the first two even) and doubled width `2h`; let `L` be a
multiple of `h` with `L ≥ 2r + 6h`, `q ≥ 16`, and `8 r_O < h`. For a box `B` of doubled radius
`2r + 1` about `y` and the source box of doubled radius `2 r_O + 1` about `y_O`, there are coarse
doubled origins `A' ≡ A` modulo `2h` (coarse doubled width `2 q L`) and odd coordinate doubled
origins `o` (coordinate doubled width `2 L`) such that

* every coarse wall element is a fine wall element (the coarse structure is coarser);
* `B` lies in the coarse open cell `0`, with margins `2L, 2L, L`;
* every coarse wall element carries `B` into an open coordinate cell, and different ones carry it
  into different coordinate cells;
* every fine wall element carries the source box into an open coordinate cell: no coordinate wall
  meets a wall-group image of the source. -/
theorem compatibleCells {A : Fin 3 → ℤ} (hA0 : 2 ∣ A 0) (hA1 : 2 ∣ A 1) {h : ℕ} (hh : 0 < h)
    {L q r rO : ℤ} (hhL : (h : ℤ) ∣ L) (hr : 0 ≤ r) (hL : 2 * r + 6 * h ≤ L) (hq : 16 ≤ q)
    (hrO : 0 ≤ rO) (hrOh : 8 * rO < h) (y yO : Fin 3 → ℤ) (k : ℕ) :
    ∃ A' o : Fin 3 → ℤ, (∀ a, 2 * (h : ℤ) ∣ A' a - A a) ∧ (∀ μ, Odd (o μ)) ∧
      (∀ {σ s v ε lam}, IsWallElement diagFrame A' (2 * q * L) σ s v ε lam →
        ∃ lam', IsWallElement diagFrame A (2 * h) σ s v ε lam') ∧
      coordBox y (2 * r + 1) k ⊆ innerCell diagFrame A' (2 * q * L) ![2 * L, 2 * L, L] 0 k ∧
      (∀ {σ s v ε lam}, IsWallElement diagFrame A' (2 * q * L) σ s v ε lam →
        ∃ κ, MapsTo (cubicalCellEquiv (isometry σ s v) σ s (unitStep (Fin 3)) k)
          (coordBox y (2 * r + 1) k) (frameCell coordFrame o (2 * L) κ k)) ∧
      (∀ {σ σ' s s' v v' ε ε' lam lam'},
        IsWallElement diagFrame A' (2 * q * L) σ s v ε lam →
        IsWallElement diagFrame A' (2 * q * L) σ' s' v' ε' lam' → ¬(σ = σ' ∧ s = s' ∧ v = v') →
        ∀ c ∈ coordBox y (2 * r + 1) k, ∀ κ₁ κ₂,
          cubicalCellEquiv (isometry σ s v) σ s (unitStep (Fin 3)) k c ∈
            frameCell coordFrame o (2 * L) κ₁ k →
          cubicalCellEquiv (isometry σ' s' v') σ' s' (unitStep (Fin 3)) k c ∈
            frameCell coordFrame o (2 * L) κ₂ k → κ₁ ≠ κ₂) ∧
      (∀ {σ s v ε lam}, IsWallElement diagFrame A (2 * h) σ s v ε lam →
        ∃ κ, MapsTo (cubicalCellEquiv (isometry σ s v) σ s (unitStep (Fin 3)) k)
          (coordBox yO (2 * rO + 1) k) (frameCell coordFrame o (2 * L) κ k)) := by
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  have hL0 : 0 < L := by linarith
  have hqL : 16 * L ≤ q * L := mul_le_mul_of_nonneg_right hq hL0.le
  obtain ⟨A', t, hal, -, -, e0, e1, e2, ht0, ht1, ht2⟩ :=
    exists_coarseOrigin hA0 hA1 hh' y ![2, 4, 1] L
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, mul_one] at e0 e1 e2
  obtain ⟨b0, hb0⟩ := hA0
  obtain ⟨b1, hb1⟩ := hA1
  set tO : Fin 3 → ℤ := ![yO 0 - yO 1 - b0, yO 0 + yO 1 - b1, 2 * yO 2 - A 2]
  obtain ⟨o, ho⟩ := exists_coordOrigin yO tO hrO h hrOh
    fun μ ↦ 2 * y μ + (2 * r + 1) + 2 * (2 * h - 1) - 2 * L - 1
  obtain ⟨j, hj⟩ := hhL
  have hbox : coordBox y (2 * r + 1) k ⊆
      innerCell diagFrame A' (2 * q * L) ![2 * L, 2 * L, L] 0 k := by
    refine coordBox_subset_innerCell (fun a ↦ ?_) (fun a ↦ ?_) <;> fin_cases a <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dotInt_diagFrame_zero,
        dotInt_diagFrame_one, dotInt_diagFrame_two, l1Int_diagFrame_zero, l1Int_diagFrame_one,
        l1Int_diagFrame_two, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.isValue] <;>
      linarith [ht0.1, ht0.2, ht1.1, ht1.2, ht2.1, ht2.2]
  refine ⟨A', o, hal, fun μ ↦ (ho μ).2.2.1, fun {σ s v ε lam} hg ↦ ?_, hbox,
    fun {σ s v ε lam} hg ↦ ?_, fun {σ σ' s s' v v' ε ε' lam lam'} hg hg' hne c hc κ₁ κ₂ h₁ h₂ ↦ ?_,
    fun {σ s v ε lam} hg ↦ ?_⟩
  · have hg' : IsWallElement diagFrame A' (q * j * (2 * (h : ℤ))) σ s v ε lam := by
      rwa [show q * j * (2 * (h : ℤ)) = 2 * q * L by rw [hj]; ring]
    exact ⟨_, hg'.of_coarse hal⟩
  · refine hg.exists_mapsTo_coordCell (q := q) (L := L) (hw := h) rfl (p := ![2, 4, 2]) ?_ ?_ ?_
      ht0 ht1 ht2 (fun μ ↦ ⟨?_, ?_⟩) k
    · simpa using e0
    · simpa using e1
    · simpa using e2
    · linarith [(ho μ).2.1]
    · linarith [(ho μ).1]
  · refine hg.ne_of_mem_coordCell diagFrame_separates (by positivity) hg' hne (fun a ↦ ?_)
      (hbox hc) h₁ h₂
    fin_cases a <;> simp [l1Int_diagFrame_zero, l1Int_diagFrame_one, l1Int_diagFrame_two]
  · refine hg.exists_mapsTo_coordCell_of_avoid (h := h) rfl (t := tO) ?_ ?_ ?_ (by positivity)
      ⟨j, by rw [hj]; ring⟩ (fun μ ↦ (ho μ).2.2.1) (fun μ ↦ (ho μ).2.2.2) k
    · simp [tO, hb0]; ring
    · simp [tO, hb1]; ring
    · simp [tO]

end CubicalCochain
