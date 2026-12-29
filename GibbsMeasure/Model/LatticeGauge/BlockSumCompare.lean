/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumBound

/-!
# The block-sum averages near the flat field: the difference from the flat average

T. Bałaban, CMP 98 (1985), 17, (139)–(147), and the research note rs17 §49 (the averaging
defect on a frame patch, (49.10)–(49.13)). The bounds (143)–(147) (`BlockSumBound`) dominate
`|Q_j(U) A|` by majorants of `|A|`; they do not bound `Q_j(U) - Q_j(1)` (a domination cannot tell
`I` from `-I`). This file bounds the **difference** in the supremum norm of the rows read by a
final row, with no factor `2` per level (the flat normalised one-step average has norm `≤ 1`):

* `Abelian.torusLineAverage_const`: the line average of a constant `a` is `L a`;
* `norm_inv_smul_stepBlockSumAverage_one_le_of_le`: one flat step, `‖L⁻¹ Q^B(1) B (c)‖ ≤ η` if
  `‖B‖ ≤ η` on the links with both ends in the two blocks of `c` (locality,
  `stepBlockSumAverage_congr`);
* `norm_stepBlockSumAverage_sub_one_le_of_le`: one step near the flat field with the same local
  hypothesis (`norm_stepBlockSumAverage_sub_one_le`);
* `norm_towerBlockSumAverageNormalized_sub_one_le_of_step`: the composition (rs17 (49.13) in the
  supremum norm): if every one-step difference read by a family `D` of rows is at most `d_t`,
  then `‖P_i(U) Y (c) - P_i(1) Y (c)‖ ≤ (∏_{i ≤ t < K} (1 + d_t) - 1) η` and
  `‖P_i(U) Y (c)‖ ≤ ∏ (1 + d_t) η` for `‖Y‖ ≤ η` on the fine rows of `D`,
  `P_i = towerBlockSumAverageNormalized contourFamily · i`; level by level
  (`norm_towerBlockSumAverageNormalized_sub_one_le`) with `d_t = L⁻¹ C_B (δ_t + b_t)`.
* `norm_levelFieldN_sub_one_le_of_torusDist`: the links of the levels in a ball, from the fine
  links in a ball and the plaquettes (Proposition 1 with the straight transports);
  `torusDist_towerIndex_succ_le_of_mem`, `torusDist_towerIndex_succ_le_of_torusDist_le`: the rows
  read by a row stay in a ball growing as `r ↦ L r + (3 d + 2) L`; `prod_Ico_one_add_sub_one_le`:
  the arithmetic of the product.
* `norm_towerBlockSumAverageNormalized_sub_one_le_of_near_of_torusDist`: **near the flat field**,
  with fine plaquettes within `α₀ η²` of `1` (52) and the fine links within `β η` of `1` on the
  ball of radius `(3 d + 2) L (L^{K-i} - 1) / (L - 1)` around the corner of the row `c` (as in a
  local axial frame), `‖P_i(U) Y (c) - P_i(1) Y (c)‖ ≤ Θ L^{-i} e^Θ sup ‖Y‖`,
  `Θ = blockSumCompareConst`, uniformly in `N` and `K`; the global form
  `norm_towerBlockSumAverageNormalized_sub_one_le_of_near`.

* `exists_norm_towerBlockSumAverageNormalized_sub_frame_le`: **in a local frame** `u` (rs17 (49.5)
  in the supremum norm), through the covariance `exists_coe_towerBlockSumAverage_gaugeTransform`:
  `‖Q_j(U) Y (c) - Ad(ū(c))⁻¹ Q_j(1) (Ad(u) Y) (c)‖ ≤ Θ L^{-i} e^Θ sup ‖Y‖` for every gauge `u` in
  which the links of the ball are within `β η` of `1`.
* `exists_cornerBoxSite_of_torusDist_le`: a ball of radius `R` lies in the corner box of side
  `2 R + 2`; `exists_gaugeTransform_norm_sub_one_le_of_torusDist_le`: in the axial gauge of that box
  (`exists_cornerBoxAxialGauge`) the links of the ball are within `d (2 R + 2) δ` of `1`;
  `exists_norm_towerBlockSumAverageNormalized_sub_axialFrame_le`: **the frame form with the frame
  built**, one frame for all the rows within `s L^{K-i}` of a row (a column), with
  `β = d (4 (3 d + 2) + 2 s) α₀`, under the torus size `4 (3 d + 2) + 2 s ≤ N`
  (`two_mul_ceil_rowRadius_add_two_le`; witness `two_mul_add_one_le_and_le_axialFrameSize`).
  The comparisons read `Y` only on the ball of the row; `exists_towerBlockSumAverage_congr`: the
  row reads only that ball (locality, at every field with `TowerLoopsNear`);
  `towerBlockSumAverage_apply_congr_of_towerIndex`: at every field, the row `c` reads only the
  fine links with both end points in the two blocks of `c`.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Step

variable {L M : ℕ} [NeZero L] [NeZero M]

omit [NeZero M] in
/-- The straight-line average of a constant: `L` links of value `a`. -/
theorem Abelian.torusLineAverage_const (a : ℝ) (c : LatticeLink (ι → ZMod M) ι) :
    Abelian.torusLineAverage L M (fun _ ↦ a) c = L * a := by
  have hL : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  rw [Abelian.torusLineAverage_eq_sum]
  simp only [sum_const, card_range, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  field_simp

omit [Fintype ι] in
/-- The plaquettes of the trivial field are `1`. -/
theorem norm_plaquetteHolonomy_one_sub_one_le {X : Type*} [AddGroup X] (e : ι → X)
    (p : LatticePlaquette X ι) :
    ‖((plaquetteHolonomy e (1 : LatticeLink X ι → unitary A) p : unitary A) : A) - 1‖ ≤ 0 := by
  simp [plaquetteHolonomy, squareHolonomy]

/-- **One flat step reads only the two blocks**: if `‖B‖ ≤ η` on the links with both ends in the
two blocks of `c`, then `‖L⁻¹ Q^B(1) B (c)‖ ≤ η` (locality, `stepBlockSumAverage_congr`, and the
main term `norm_stepBlockSumAverage_one_le`). -/
theorem norm_inv_smul_stepBlockSumAverage_one_le_of_le
    {B : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A} {c : LatticeLink (ι → ZMod M) ι}
    {η : ℝ} (hη : 0 ≤ η)
    (hB : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → ‖B l‖ ≤ η) :
    ‖(L : ℝ)⁻¹ • (stepBlockSumAverage contourFamily
      (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) B c : A)‖ ≤ η := by
  classical
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  set S : Finset (ι → ZMod M) := {c.site, c.site + Pi.single c.dir 1} with hS
  set B' : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A := fun l ↦
    if torusBlockIndex L M l.site ∈ S ∧ torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈ S
    then B l else 0 with hB'
  have hc : stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
      B c = stepBlockSumAverage contourFamily 1 B' c :=
    stepBlockSumAverage_congr isContourChoice_contourFamily fun l h1 h2 ↦
      (ite_eq_left (And.intro h1 h2)).symm
  have hB'η : ∀ l, ‖B' l‖ ≤ η := fun l ↦ by
    by_cases h : torusBlockIndex L M l.site ∈ S ∧
        torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈ S
    · simp only [hB', ite_eq_left h]
      exact hB l h.1 h.2
    · simp only [hB', ite_eq_right h, norm_zero]
      exact hη
  rw [hc, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le)]
  calc (L : ℝ)⁻¹ * ‖(stepBlockSumAverage contourFamily 1 B' c : A)‖ ≤
        (L : ℝ)⁻¹ * Abelian.torusLineAverage L M (fun _ ↦ η) c :=
        mul_le_mul_of_nonneg_left ((norm_stepBlockSumAverage_one_le B' c).trans
          (Abelian.torusLineAverage_mono (fun l ↦ (hB'η l : ‖(B' l : A)‖ ≤ η)) c))
          (inv_nonneg.2 hL.le)
    _ = η := by rw [Abelian.torusLineAverage_const]; field_simp

/-- **One step near the flat field, reading only the two blocks**: under the hypotheses of
`norm_stepBlockSumAverage_sub_one_le` (plaquettes within `δ < stepCompareRadius`, the links within
`R = 2 (d + 1) L` of the centre of the block of `c` within `ε` of `1`), if `‖B‖ ≤ η` on the links
with both ends in the two blocks of `c`, then
`‖Q^B(W) B (c) - Q^B(1) B (c)‖ ≤ stepBlockSumConst (δ + ε) η`. -/
theorem norm_stepBlockSumAverage_sub_one_le_of_le
    {W : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {δ ε η : ℝ} (hδ : 0 ≤ δ)
    (hδρ : δ < stepCompareRadius ι A L) (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * M)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ δ)
    (c : LatticeLink (ι → ZMod M) ι)
    (hε : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusDist l.site (torusBlockCenter L M c.site) ≤
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) → ‖((W l : unitary A) : A) - 1‖ ≤ ε)
    {B : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A} (hη : 0 ≤ η)
    (hB : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → ‖B l‖ ≤ η) :
    ‖(stepBlockSumAverage contourFamily W B c : A) -
        (stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) B c :
          A)‖ ≤ stepBlockSumConst ι A L * (δ + ε) * η := by
  classical
  set S : Finset (ι → ZMod M) := {c.site, c.site + Pi.single c.dir 1} with hS
  set B' : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A := fun l ↦
    if torusBlockIndex L M l.site ∈ S ∧ torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈ S
    then B l else 0 with hB'
  have hBB' : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site ∈ S →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈ S → B l = B' l := fun l h1 h2 ↦ by
    simp only [hB', ite_eq_left (And.intro h1 h2)]
  have hB'η : ∀ l, ‖B' l‖ ≤ η := fun l ↦ by
    by_cases h : torusBlockIndex L M l.site ∈ S ∧
        torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈ S
    · simp only [hB', ite_eq_left h]
      exact hB l h.1 h.2
    · simp only [hB', ite_eq_right h, norm_zero]
      exact hη
  rw [stepBlockSumAverage_congr isContourChoice_contourFamily hBB',
    stepBlockSumAverage_congr isContourChoice_contourFamily (W := 1) hBB']
  exact norm_stepBlockSumAverage_sub_one_le hδ hδρ hRM hW c hε B' hB'η

end Step

/-! ### The axial gauge of the corner box of a ball -/

section BallBox

variable {n : ℕ}

omit [LinearOrder ι] in
/-- **A ball lies in a corner box**: a site within `R` of `z₀` is a site `cornerBoxSite c i` of the
box of side `ℓ ≥ 2 R + 2` with corner `c = z₀ - R` (along every direction), with `i ν + 1 < ℓ`
along every direction `ν`. -/
theorem exists_cornerBoxSite_of_torusDist_le [NeZero n] {z₀ x : ι → ZMod n} {R ℓ : ℕ}
    (hℓ : 2 * R + 2 ≤ ℓ) (hx : torusDist x z₀ ≤ R) :
    ∃ i : ι → Fin ℓ, cornerBoxSite (fun ν ↦ z₀ ν - (R : ZMod n)) i = x ∧
      ∀ ν, (i ν : ℕ) + 1 < ℓ := by
  have hν (ν : ι) : (x ν - z₀ ν).valMinAbs.natAbs ≤ R := by
    have h := single_le_sum (f := fun ν ↦ (((x ν - z₀ ν).valMinAbs.natAbs : ℕ) : ℝ))
      (fun _ _ ↦ by positivity) (mem_univ ν)
    exact_mod_cast h.trans hx
  refine ⟨fun ν ↦ ⟨((x ν - z₀ ν).valMinAbs + R).toNat, by have := hν ν; omega⟩, ?_,
    fun ν ↦ by have := hν ν; simp only; omega⟩
  funext ν
  have h0 : 0 ≤ (x ν - z₀ ν).valMinAbs + R := by have := hν ν; omega
  have e : ((((x ν - z₀ ν).valMinAbs + R).toNat : ℕ) : ZMod n) =
      (((x ν - z₀ ν).valMinAbs + R : ℤ) : ZMod n) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  simp only [cornerBoxSite, e, Int.cast_add, ZMod.coe_valMinAbs, Int.cast_natCast]
  ring

/-- **The axial gauge of the corner box of a ball** (`exists_cornerBoxAxialGauge`,
`norm_sub_one_le_of_cornerBoxTransport_eq_one`): on the torus `(ℤ/n)^ι` with `2 R + 2 ≤ n`, if
the plaquettes of the box of side `2 R + 2` with corner `z₀ - R` are within `δ` of `1`, there is a
gauge transformation in which every link starting within `R` of `z₀` is within `d (2 R + 2) δ` of
`1`. -/
theorem exists_gaugeTransform_norm_sub_one_le_of_torusDist_le [NeZero n] {z₀ : ι → ZMod n}
    {R : ℕ} (hR : 2 * R + 2 ≤ n) {U : LatticeLink (ι → ZMod n) ι → unitary A} {δ : ℝ}
    (hδ : 0 ≤ δ) (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox (fun ν ↦ z₀ ν - (R : ZMod n)) (2 * R + 2) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ) :
    ∃ u : (ι → ZMod n) → unitary A, ∀ l : LatticeLink (ι → ZMod n) ι, torusDist l.site z₀ ≤ R →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
        unitary A) : A) - 1‖ ≤ Fintype.card ι * (2 * R + 2) * δ := by
  have hnd : (univ : Finset ι).toList.Nodup := nodup_toList _
  have hmem (μ : ι) : μ ∈ (univ : Finset ι).toList := mem_toList.2 (mem_univ μ)
  obtain ⟨u, -, hu⟩ := exists_cornerBoxAxialGauge hnd hmem hR (fun ν ↦ z₀ ν - (R : ZMod n)) U
  refine ⟨u, fun l hl ↦ ?_⟩
  obtain ⟨i, hi, hiμ⟩ := exists_cornerBoxSite_of_torusDist_le le_rfl hl
  have h := norm_sub_one_le_of_cornerBoxTransport_eq_one hnd hmem
    (fun p hp ↦ by rw [norm_plaquetteHolonomy_gaugeTransform_sub_one]; exact hU p hp) hδ hu i
    (hiμ l.dir)
  rw [hi] at h
  exact h.trans (le_of_eq (by push_cast; ring))

end BallBox

/-! ### The composition along the tower -/

section Tower

variable {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The difference from the flat average along the tower** (rs17 (49.13) in the supremum norm):
let `D t` be a family of rows of the levels `t` (the rows read by a final row), and suppose that
for every row `c` of `D t`, `i₀ ≤ t < K`, and every `B` with `‖B‖ ≤ η` on the rows of
`D (t + 1)`, the flat normalised step has `‖L⁻¹ Q^B(1) B (c)‖ ≤ η` and the step at the averaged
field `Ū^{t+1}(U)` differs from it by at most `d_t η`. Then for `‖Y‖ ≤ η` on the fine rows of `D K`
and every row `c` of `D i`, `i₀ ≤ i ≤ K`, `‖P_i(U) Y (c)‖ ≤ ∏_{i ≤ t < K} (1 + d_t) η` and
`‖P_i(U) Y (c) - P_i(1) Y (c)‖ ≤ (∏_{i ≤ t < K} (1 + d_t) - 1) η`,
`P_i = towerBlockSumAverageNormalized contourFamily · i`. No factor `2` per level. -/
theorem norm_towerBlockSumAverageNormalized_sub_one_le_of_step
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (D : (t : ℕ) → LatticeLink (ι → ZMod (towerSize L N t)) ι → Prop) {d : ℕ → ℝ} {i₀ : ℕ}
    (hd : ∀ t, i₀ ≤ t → t < K → 0 ≤ d t)
    (hflat : ∀ t, i₀ ≤ t → t < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N t)) ι, D t c →
      ∀ (B : LatticeLink (ι → ZMod (L * towerSize L N t)) ι → selfAdjoint A) (η : ℝ), 0 ≤ η →
        (∀ l, D (t + 1) l → ‖B l‖ ≤ η) →
        ‖(L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N t) contourFamily 1 B c :
          A)‖ ≤ η)
    (hstep : ∀ t, i₀ ≤ t → t < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N t)) ι, D t c →
      ∀ (B : LatticeLink (ι → ZMod (L * towerSize L N t)) ι → selfAdjoint A) (η : ℝ), 0 ≤ η →
        (∀ l, D (t + 1) l → ‖B l‖ ≤ η) →
        ‖(L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N t) contourFamily
            (levelFieldN A L N K U (t + 1)) B c : A) -
          (L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N t) contourFamily 1 B c :
            A)‖ ≤ d t * η)
    {i : ℕ} (hi₀ : i₀ ≤ i) (hi : i ≤ K) (Y : FineField ι A L N K) {η : ℝ} (hη : 0 ≤ η)
    (hY : ∀ l, D K l → ‖Y l‖ ≤ η) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (hc : D i c) :
    ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A)‖ ≤
        (∏ t ∈ Ico i K, (1 + d t)) * η ∧
      ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A) -
          (towerBlockSumAverageNormalized contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y c : A)‖ ≤
        (∏ t ∈ Ico i K, (1 + d t) - 1) * η := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  suffices H : i₀ ≤ i → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι, D i c →
      ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A)‖ ≤
          (∏ t ∈ Ico i K, (1 + d t)) * η ∧
        ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A) -
            (towerBlockSumAverageNormalized contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y c : A)‖ ≤
          (∏ t ∈ Ico i K, (1 + d t) - 1) * η from H hi₀ c hc
  clear hc c hi₀
  induction hi using Nat.decreasingInduction with
  | self =>
    intro _ c hc
    simp only [towerBlockSumAverageNormalized_eq_smul, towerBlockSumAverage_self, Nat.sub_self,
      pow_zero, inv_one, one_smul, LinearMap.id_apply, Ico_self, prod_empty, one_mul, sub_self,
      norm_zero, zero_mul, le_refl, and_true]
    exact hY c hc
  | of_succ i hi ih =>
    intro hi₀ c hc
    have ih := ih (hi₀.trans (Nat.le_succ i))
    set P : ℝ := ∏ t ∈ Ico (i + 1) K, (1 + d t) with hP
    have hP1 : 1 ≤ P := one_le_prod₀ fun t ht ↦
      le_add_of_nonneg_right (hd t (by have := (mem_Ico.1 ht).1; omega) (mem_Ico.1 ht).2)
    have hprod : ∏ t ∈ Ico i K, (1 + d t) = (1 + d i) * P := prod_eq_prod_Ico_succ_bot hi _
    have hK1 : K - i = K - (i + 1) + 1 := by omega
    set B := towerBlockSumAverageNormalized contourFamily U (i + 1) Y with hBdef
    set B₀ := towerBlockSumAverageNormalized contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i + 1) Y with hB₀def
    have hstepU : ∀ (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A),
        (towerBlockSumAverageNormalized contourFamily V i Y c : A) =
          (L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N i) contourFamily
            (levelFieldN A L N K V (i + 1))
              (towerBlockSumAverageNormalized contourFamily V (i + 1) Y) c : A) := by
      intro V
      have hBZ : stepBlockSumAverage (L := L) (M := towerSize L N i) contourFamily
          (levelFieldN A L N K V (i + 1))
            (towerBlockSumAverageNormalized contourFamily V (i + 1) Y) =
          ((L : ℝ) ^ (K - (i + 1)))⁻¹ • stepBlockSumAverage (L := L) (M := towerSize L N i)
            contourFamily (levelFieldN A L N K V (i + 1))
              (towerBlockSumAverage contourFamily V (i + 1) Y) := by
        rw [towerBlockSumAverageNormalized_eq_smul, LinearMap.smul_apply]
        exact map_smul _ _ _
      rw [hBZ, towerBlockSumAverageNormalized_eq_smul, LinearMap.smul_apply,
        towerBlockSumAverage_apply_of_lt _ _ hi, Pi.smul_apply, Pi.smul_apply,
        selfAdjoint.val_smul, selfAdjoint.val_smul, smul_smul, hK1, pow_succ, mul_inv, mul_comm]
    have h1 : (towerBlockSumAverageNormalized contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y c : A) =
          (L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N i) contourFamily 1 B₀ c :
            A) := by
      rw [hstepU, levelFieldN_one]
      rfl
    have hB : ∀ l, D (i + 1) l → ‖B l‖ ≤ P * η := fun l hl ↦ (ih l hl).1
    set Bd : LatticeLink (ι → ZMod (L * towerSize L N i)) ι → selfAdjoint A :=
      fun l ↦ B l - B₀ l with hBd
    have hBB₀ : ∀ l, D (i + 1) l → ‖Bd l‖ ≤ (P - 1) * η := fun l hl ↦ (ih l hl).2
    have hPη : 0 ≤ P * η := mul_nonneg (zero_le_one.trans hP1) hη
    have hP1η : 0 ≤ (P - 1) * η := mul_nonneg (sub_nonneg.2 hP1) hη
    have e1 := hstep i hi₀ hi c hc B (P * η) hPη hB
    have e2 := hflat i hi₀ hi c hc B (P * η) hPη hB
    have e3 := hflat i hi₀ hi c hc Bd ((P - 1) * η) hP1η hBB₀
    have hsub : (L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N i) contourFamily 1
        Bd c : A) = (L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N i)
          contourFamily 1 B c : A) - (L : ℝ)⁻¹ • (stepBlockSumAverage (L := L)
            (M := towerSize L N i) contourFamily 1 B₀ c : A) := by
      have hm : stepBlockSumAverage (L := L) (M := towerSize L N i) contourFamily 1 Bd =
          stepBlockSumAverage (L := L) (M := towerSize L N i) contourFamily 1 B -
            stepBlockSumAverage (L := L) (M := towerSize L N i) contourFamily 1 B₀ :=
        map_sub _ B B₀
      rw [hm, Pi.sub_apply, AddSubgroup.coe_sub, smul_sub]
    rw [hsub] at e3
    rw [hprod, hstepU U, h1]
    set X := (L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N i) contourFamily
      (levelFieldN A L N K U (i + 1)) B c : A)
    set X₁ := (L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N i) contourFamily 1 B c :
      A)
    set X₀ := (L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N i) contourFamily 1 B₀
      c : A)
    have hdi := hd i hi₀ hi
    constructor
    · calc ‖X‖ ≤ ‖X - X₁‖ + ‖X₁‖ := norm_le_norm_sub_add X X₁
        _ ≤ d i * (P * η) + P * η := add_le_add e1 e2
        _ = (1 + d i) * P * η := by ring
    · calc ‖X - X₀‖ ≤ ‖X - X₁‖ + ‖X₁ - X₀‖ := norm_sub_le_norm_sub_add_norm_sub X X₁ X₀
        _ ≤ d i * (P * η) + (P - 1) * η := add_le_add e1 e3
        _ = ((1 + d i) * P - 1) * η := by ring

/-- **The block-sum averages near the flat field, level by level** (rs17 (49.13) in the supremum
norm, global form): on the tower of tori, `L N ≥ 2 (2 (d + 1) L + 1)`, if for every `t < K` the
plaquettes of the averaged field `Ū^{t+1}(U)` (`levelFieldN`) are within
`δ_t < stepCompareRadius` of `1` and its links within `b_t` of `1`, then for `‖Y‖ ≤ η`,
`‖P_i(U) Y (c) - P_i(1) Y (c)‖ ≤ (∏_{i ≤ t < K} (1 + L⁻¹ C_B (δ_t + b_t)) - 1) η`, with
`C_B = stepBlockSumConst`, which depends on `d`, `L` and `A` only. -/
theorem norm_towerBlockSumAverageNormalized_sub_one_le
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {δ b : ℕ → ℝ}
    (hδ : ∀ t < K, 0 ≤ δ t) (hb : ∀ t < K, 0 ≤ b t) (hδρ : ∀ t < K, δ t < stepCompareRadius ι A L)
    (hp : ∀ t < K, ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (t + 1)) p :
      unitary A) : A) - 1‖ ≤ δ t)
    (hl : ∀ t < K, ∀ l, ‖((levelFieldN A L N K U (t + 1) l : unitary A) : A) - 1‖ ≤ b t)
    {i : ℕ} (hi : i ≤ K) (Y : FineField ι A L N K) {η : ℝ} (hη : 0 ≤ η) (hY : ∀ l, ‖Y l‖ ≤ η)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A) -
        (towerBlockSumAverageNormalized contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y c : A)‖ ≤
      (∏ t ∈ Ico i K, (1 + (L : ℝ)⁻¹ * stepBlockSumConst ι A L * (δ t + b t)) - 1) * η := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hCB := stepBlockSumConst_nonneg (ι := ι) (A := A) L
  refine (norm_towerBlockSumAverageNormalized_sub_one_le_of_step (fun _ _ ↦ True) (i₀ := i)
    (fun t _ ht ↦ by have := hδ t ht; have := hb t ht; positivity)
    (fun t _ _ c _ B η' hη' hB ↦ ?_) (fun t _ ht c _ B η' hη' hB ↦ ?_) le_rfl hi Y hη
    (fun l _ ↦ hY l) c trivial).2
  · exact norm_inv_smul_stepBlockSumAverage_one_le_of_le hη' fun l _ _ ↦ hB l trivial
  · have hRMt : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * towerSize L N t :=
      hRM.trans (Nat.mul_le_mul_left L (le_towerSize t))
    have h := norm_stepBlockSumAverage_sub_one_le_of_le (W := levelFieldN A L N K U (t + 1))
      (hδ t ht) (hδρ t ht) hRMt (hp t ht) c (fun l _ ↦ hl t ht l) hη' (fun l _ _ ↦ hB l trivial)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL0.le)]
    calc (L : ℝ)⁻¹ * ‖_‖ ≤ (L : ℝ)⁻¹ * (stepBlockSumConst ι A L * (δ t + b t) * η') :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 hL0.le)
      _ = (L : ℝ)⁻¹ * stepBlockSumConst ι A L * (δ t + b t) * η' := by ring

/-- **The links of the levels near the flat field, in a ball** (T. Bałaban, CMP 98 (1985), 17,
Proposition 1 with the straight transports; the ball form of
`norm_levelFieldN_sub_one_le_of_towerIndex_eq`): if the fine links within `ρ K` of the fine site
`z₀` are within `b K` of `1`, the plaquettes of the levels `j + 1` within `δ (j + 1)` of `1`,
`L ρ j + (d + 1) L ≤ ρ (j + 1)` and `π / 2 (2 (d + 1) L)² δ (j + 1) + L b (j + 1) ≤ b j` for
`i₀ ≤ j < K`, then every link of level `i`, `i₀ ≤ i ≤ K`, within `ρ i` of the site of `z₀` is
within `b i` of `1` (`norm_torusBlockAverageMap_sub_one_le_of_near` at every step). -/
theorem norm_levelFieldN_sub_one_le_of_torusDist
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N)
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (z₀ : ι → ZMod (towerSize L N K))
    {b δ ρ : ℕ → ℝ} {i₀ : ℕ} (hδ : ∀ j, i₀ ≤ j → j < K → 0 ≤ δ (j + 1))
    (hV : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, torusDist l.site z₀ ≤ ρ K →
      ‖((V l : unitary A) : A) - 1‖ ≤ b K)
    (hp : ∀ j, i₀ ≤ j → j < K → ∀ p, ‖((plaquetteHolonomy (Pi.single · 1)
      (levelFieldN A L N K V (j + 1)) p : unitary A) : A) - 1‖ ≤ δ (j + 1))
    (hρ : ∀ j, i₀ ≤ j → j < K → (L : ℝ) * ρ j + ((Fintype.card ι : ℝ) + 1) * L ≤ ρ (j + 1))
    (hb : ∀ j, i₀ ≤ j → j < K →
      π / 2 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ (j + 1)) + L * b (j + 1) ≤ b j)
    {i : ℕ} (hi₀ : i₀ ≤ i) (hiK : i ≤ K) (l : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hl : torusDist l.site (towerIndex L N K i z₀) ≤ ρ i) :
    ‖((levelFieldN A L N K V i l : unitary A) : A) - 1‖ ≤ b i := by
  suffices H : i₀ ≤ i → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      torusDist l.site (towerIndex L N K i z₀) ≤ ρ i →
      ‖((levelFieldN A L N K V i l : unitary A) : A) - 1‖ ≤ b i from H hi₀ l hl
  clear hl l hi₀
  induction hiK using Nat.decreasingInduction with
  | self =>
    intro _ l hl
    rw [towerIndex_self] at hl
    rw [levelFieldN_self]
    exact hV l hl
  | of_succ i hi ih =>
    intro hi₀ l hl
    have ih := ih (hi₀.trans (Nat.le_succ i))
    have hRM' : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * towerSize L N i :=
      hRM.trans (Nat.mul_le_mul_left L (le_towerSize i))
    rw [levelFieldN_succ V hi]
    refine (norm_torusBlockAverageMap_sub_one_le_of_near l (hδ i hi₀ hi) hRM'
      (fun p _ ↦ hp i hi₀ hi p) (fun l' hl' ↦ ih l' ?_)).trans (hb i hi₀ hi)
    obtain ⟨k, hk, rfl⟩ := mem_pathLinks_replicate_true.1 hl'
    have h1 := Abelian.torusDist_torusBlockCenter_le_mul (n := L) (N := towerSize L N i)
      (towerIndex L N K (i + 1) z₀) l.site
    rw [torusBlockIndex_towerIndex_succ (by omega), torusDist_comm _ l.site] at h1
    have h1' : torusDist (torusBlockCenter L (towerSize L N i) l.site)
        (towerIndex L N K (i + 1) z₀) ≤ _ := (torusDist_comm _ _).trans_le h1
    have h2 := Abelian.torusDist_add_nsmul_single_le
      (torusBlockCenter L (towerSize L N i) l.site) k l.dir
    have h3 := torusDist_triangle (torusBlockCenter L (towerSize L N i) l.site +
      k • (Pi.single l.dir 1 : ι → ZMod (L * towerSize L N i)))
      (torusBlockCenter L (towerSize L N i) l.site) (towerIndex L N K (i + 1) z₀)
    have h4 := hρ i hi₀ hi
    have h5 : (L : ℝ) * torusDist l.site (towerIndex L N K i z₀) ≤ L * ρ i :=
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg L)
    have hk' : (k : ℝ) ≤ L := by exact_mod_cast hk.le
    change torusDist (torusBlockCenter L (towerSize L N i) l.site +
      k • (Pi.single l.dir 1 : ι → ZMod (L * towerSize L N i))) (towerIndex L N K (i + 1) z₀) ≤ _
    linarith

/-- **The product of the one-step factors** (the arithmetic of rs17 (49.13)): if
`0 ≤ d_t ≤ Θ (x_t - x_{t+1})` for `i ≤ t < K`, `Θ ≥ 0`, `x_K ≥ 0` and `0 ≤ x_i ≤ 1`, then
`∏_{i ≤ t < K} (1 + d_t) - 1 ≤ Θ x_i e^Θ` (`1 + d ≤ e^d`, telescoping, `e^y - 1 ≤ y e^y`). -/
theorem prod_Ico_one_add_sub_one_le {d x : ℕ → ℝ} {Θ : ℝ} {i K : ℕ} (hi : i ≤ K) (hΘ : 0 ≤ Θ)
    (hd0 : ∀ t, i ≤ t → t < K → 0 ≤ d t) (hd : ∀ t, i ≤ t → t < K → d t ≤ Θ * (x t - x (t + 1)))
    (hxK : 0 ≤ x K) (hxi0 : 0 ≤ x i) (hxi : x i ≤ 1) :
    ∏ t ∈ Ico i K, (1 + d t) - 1 ≤ Θ * x i * Real.exp Θ := by
  have hprod : ∀ j, i ≤ j → j ≤ K →
      ∏ t ∈ Ico j K, (1 + d t) ≤ Real.exp (Θ * (x j - x K)) := by
    intro j hij hj
    induction hj using Nat.decreasingInduction with
    | self => simp
    | of_succ j hj ih =>
      rw [prod_eq_prod_Ico_succ_bot hj]
      have h1 := (add_comm _ _).trans_le (Real.add_one_le_exp (d j))
      have h2 := Real.exp_le_exp.2 (hd j hij hj)
      have h0 : 0 ≤ 1 + d j := by have := hd0 j hij hj; linarith
      calc _ ≤ Real.exp (Θ * (x j - x (j + 1))) * Real.exp (Θ * (x (j + 1) - x K)) :=
            mul_le_mul (h1.trans h2) (ih (hij.trans (Nat.le_succ j))) (prod_nonneg fun t ht ↦ by
              have := hd0 t (by have := (mem_Ico.1 ht).1; omega) (mem_Ico.1 ht).2
              linarith) (Real.exp_pos _).le
        _ = Real.exp (Θ * (x j - x K)) := by rw [← Real.exp_add]; ring_nf
  have hy : Real.exp (Θ * x i) - 1 ≤ Θ * x i * Real.exp (Θ * x i) := by
    have h1 := Real.add_one_le_exp (-(Θ * x i))
    have h2 : Real.exp (-(Θ * x i)) * Real.exp (Θ * x i) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (Θ * x i)]
  have h3 : Real.exp (Θ * (x i - x K)) ≤ Real.exp (Θ * x i) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hΘ)
  have h4 : Real.exp (Θ * x i) ≤ Real.exp Θ := Real.exp_le_exp.2 (by nlinarith)
  have h6 : Θ * x i * Real.exp (Θ * x i) ≤ Θ * x i * Real.exp Θ :=
    mul_le_mul_of_nonneg_left h4 (mul_nonneg hΘ hxi0)
  linarith [hprod i le_rfl hi]

/-- **A link read by a row is near the next site of a fine point**: if a link `l` of level `t + 1`
starts in one of the two blocks of the link `c'` of level `t`, its distance from the site of level
`t + 1` of the fine site `z₀` is at most `L dist(c', z₀) + (d + 1) L`. -/
theorem torusDist_towerIndex_succ_le_of_mem (z₀ : ι → ZMod (towerSize L N K)) {t : ℕ}
    (htK : t < K) (c' : LatticeLink (ι → ZMod (towerSize L N t)) ι)
    (l : LatticeLink (ι → ZMod (L * towerSize L N t)) ι)
    (hl : torusBlockIndex L (towerSize L N t) l.site ∈
      ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)) :
    torusDist l.site (towerIndex L N K (t + 1) z₀) ≤
      L * torusDist c'.site (towerIndex L N K t z₀) + ((Fintype.card ι : ℝ) + 1) * L := by
  have hw : torusDist (torusBlockIndex L (towerSize L N t) l.site) (towerIndex L N K t z₀) ≤
      torusDist c'.site (towerIndex L N K t z₀) + 1 := by
    rcases mem_insert.1 hl with h | h
    · rw [h]
      linarith
    · rw [mem_singleton.1 h]
      have e1 := torusDist_triangle (c'.site + Pi.single c'.dir 1) c'.site
        (towerIndex L N K t z₀)
      have e3 : torusDist (c'.site + Pi.single c'.dir 1) c'.site ≤ 1 :=
        (torusDist_comm _ _).trans_le (torusDist_add_single_le c'.site c'.dir)
      linarith
  have h1 := Abelian.torusDist_le_mul_torusDist_torusBlockIndex (n := L)
    (N := towerSize L N t) l.site (towerIndex L N K (t + 1) z₀)
  rw [torusBlockIndex_towerIndex_succ (by omega)] at h1
  have h4 := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  nlinarith

omit [LinearOrder ι] in
/-- **A link near a block centre is near the next site of a fine point**: if a link `l` of level
`t + 1` starts within `R` of the centre of the block of `c'`, its distance from the site of level
`t + 1` of the fine site `z₀` is at most `R + d L + L dist(c', z₀)`. -/
theorem torusDist_towerIndex_succ_le_of_torusDist_le (z₀ : ι → ZMod (towerSize L N K)) {t : ℕ}
    (htK : t < K) (c' : LatticeLink (ι → ZMod (towerSize L N t)) ι)
    (l : LatticeLink (ι → ZMod (L * towerSize L N t)) ι) {R : ℝ}
    (hl : torusDist l.site (torusBlockCenter L (towerSize L N t) c'.site) ≤ R) :
    torusDist l.site (towerIndex L N K (t + 1) z₀) ≤
      R + (Fintype.card ι : ℝ) * L + L * torusDist c'.site (towerIndex L N K t z₀) := by
  have h1 := Abelian.torusDist_torusBlockCenter_le_mul (n := L) (N := towerSize L N t)
    (towerIndex L N K (t + 1) z₀) c'.site
  rw [torusBlockIndex_towerIndex_succ (by omega), torusDist_comm _ c'.site] at h1
  have h1' : torusDist (torusBlockCenter L (towerSize L N t) c'.site)
      (towerIndex L N K (t + 1) z₀) ≤ _ := (torusDist_comm _ _).trans_le h1
  have h3 := torusDist_triangle l.site (torusBlockCenter L (towerSize L N t) c'.site)
    (towerIndex L N K (t + 1) z₀)
  linarith

variable (ι A) in
/-- The constant of `norm_towerBlockSumAverageNormalized_sub_one_le_of_near`:
`Θ = C_B (2 α₀ + β + π R² α₀ / (L (L - 1))) / (L (L - 1))`, `R = 2 (d + 1) L`,
`C_B = stepBlockSumConst`; it depends on `d`, `L`, `A`, `α₀` and `β` only. -/
noncomputable def blockSumCompareConst (L : ℕ) [NeZero L] (α₀ β : ℝ) : ℝ :=
  stepBlockSumConst ι A L * (2 * α₀ + β +
    π * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * α₀ / (L * (L - 1))) / (L * (L - 1))

/-- **The block-sum averages near the flat field, reading the links of a ball** (T. Bałaban,
CMP 98 (1985), 17, the averages (139)–(147) at a background near `1`; rs17 (49.13)–(49.14) in the
supremum norm): on the tower of tori, `L ≥ 2`, `2 ((2 d + 3) L + 1) ≤ L N`, if the plaquettes of
the fine field `U` are within `α₀ η²` of `1` (52), `η = L^{-K}`, with `2 α₀ < stepCompareRadius`
and `432 κ² α₀ ≤ 1/3` (`κ = π (d + 1) (2 d + 3)`, Proposition 2), and the fine links within
`(3 d + 2) L (L^{K-i} - 1) / (L - 1)` of the fine corner of the link `c` of level `i ≤ K` are
within `β η` of `1` (as in a local axial frame), then for `‖Y‖ ≤ ρ` on the links of the same ball,
`‖Q_j(U) Y (c) - Q_j(1) Y (c)‖ ≤ Θ L^{-i} e^Θ ρ`, `j = K - i`, `L^{-i} = L^j η` the scale of the
level, `Θ = blockSumCompareConst`, uniformly in `N` and `K`. The rows read by `c` at the level
`t ≥ i` lie within `r_t = (3 d + 2) L (L^{t-i} - 1) / (L - 1)` of the site of the corner. -/
theorem norm_towerBlockSumAverageNormalized_sub_one_le_of_near_of_torusDist (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {α₀ β : ℝ} (hα₀ : 0 ≤ α₀)
    (hβ : 0 ≤ β) (hρ : 2 * α₀ < stepCompareRadius ι A L)
    (hκ : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3)
    (hU : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2)
    {i : ℕ} (hi : i ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hV : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      torusDist l.site (towerCorner L N K i c.site) ≤
        (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) →
      ‖((U l : unitary A) : A) - 1‖ ≤ β * ((L : ℝ) ^ K)⁻¹)
    (Y : FineField ι A L N K) {η : ℝ} (hη : 0 ≤ η)
    (hY : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      torusDist l.site (towerCorner L N K i c.site) ≤
        (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) → ‖Y l‖ ≤ η) :
    ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A) -
        (towerBlockSumAverageNormalized contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y c : A)‖ ≤
      blockSumCompareConst ι A L α₀ β * ((L : ℝ) ^ i)⁻¹ *
        Real.exp (blockSumCompareConst ι A L α₀ β) * η := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : (0 : ℝ) < L - 1 := by linarith
  have hCB := stepBlockSumConst_nonneg (ι := ι) (A := A) L
  set x : ℕ → ℝ := fun j ↦ ((L : ℝ) ^ j)⁻¹ with hx
  have hx0 : ∀ j, 0 < x j := fun j ↦ inv_pos.2 (pow_pos hL0 j)
  have hx1 : ∀ j, x j ≤ 1 := fun j ↦ inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hxs : ∀ j, x j = L * x (j + 1) := fun j ↦ by
    simp only [hx, pow_succ, mul_inv]
    field_simp
  have hxK : ∀ j ≤ K, (L : ℝ) ^ (K - j) * ((L : ℝ) ^ K)⁻¹ = x j := fun j hj ↦ by
    have e : (L : ℝ) ^ K = (L : ℝ) ^ (K - j) * (L : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    rw [e, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hL0.ne'), one_mul]
  have hxle : ∀ j ≤ K, x K ≤ x j := fun j hj ↦
    inv_anti₀ (pow_pos hL0 j) (pow_le_pow_right₀ (by linarith) hj)
  set R : ℝ := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) with hR
  set A' : ℝ := π * R ^ 2 * α₀ / (L * (L - 1)) with hA'
  have hA'0 : 0 ≤ A' := by positivity
  set b : ℕ → ℝ := fun j ↦ β * x j + A' * (x j ^ 2 - x j * x K) with hb
  have hb0 : ∀ j ≤ K, 0 ≤ b j := fun j hj ↦ by
    have h1 : 0 ≤ x j ^ 2 - x j * x K := by nlinarith [hx0 j, hxle j hj]
    exact add_nonneg (mul_nonneg hβ (hx0 j).le) (mul_nonneg hA'0 h1)
  have hbx : ∀ j, b j ≤ (β + A') * x j := fun j ↦ by
    have h1 : x j ^ 2 - x j * x K ≤ x j := by nlinarith [hx0 j, hx0 K, hx1 j]
    have := mul_le_mul_of_nonneg_left h1 hA'0
    simp only [hb]
    linarith
  have hδlev : ∀ j ≤ K, ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p :
      unitary A) : A) - 1‖ ≤ 2 * α₀ * x j ^ 2 := fun j hj p ↦ by
    have h := norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul hL hN hα₀ hκ hU hj p
    rwa [hxK j hj] at h
  have hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N := by
    have : 2 * (Fintype.card ι + 1) * L ≤ (2 * Fintype.card ι + 3) * L :=
      Nat.mul_le_mul_right L (by omega)
    omega
  set z₀ := towerCorner L N K i c.site with hz₀
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  set r : ℕ → ℝ := fun t ↦
    (3 * (Fintype.card ι : ℝ) + 2) * L * (((L : ℝ) ^ (t - i) - 1) / (L - 1)) with hr
  have hr0 : ∀ t, 0 ≤ r t := fun t ↦ by
    have : (1 : ℝ) ≤ (L : ℝ) ^ (t - i) := one_le_pow₀ (by linarith)
    have : 0 ≤ ((L : ℝ) ^ (t - i) - 1) / (L - 1) := div_nonneg (by linarith) hL1.le
    positivity
  have hrs : ∀ t, i ≤ t →
      r (t + 1) = L * r t + (3 * (Fintype.card ι : ℝ) + 2) * L := fun t ht ↦ by
    simp only [hr]
    rw [show t + 1 - i = t - i + 1 by omega, pow_succ]
    field_simp
    ring
  have hRc : ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) = 2 * ((Fintype.card ι : ℝ) + 1) * L := by
    push_cast
    ring
  have hlinks : ∀ j, i ≤ j → j ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      torusDist l.site (towerIndex L N K j z₀) ≤ r j →
      ‖((levelFieldN A L N K U j l : unitary A) : A) - 1‖ ≤ b j :=
    fun j hij hj l hl ↦ norm_levelFieldN_sub_one_le_of_torusDist hRM U z₀
      (δ := fun j ↦ 2 * α₀ * x j ^ 2) (ρ := r) (i₀ := i) (fun _ _ _ ↦ by positivity)
      (fun l hl ↦ by
        have h := hV l hl
        simp only [hb, sub_self, mul_zero, add_zero, ← sq]
        simpa [hx] using h) (fun j _ hj p ↦ hδlev (j + 1) hj p) (fun j hij _ ↦ by
        rw [hrs j hij]
        nlinarith) (fun i _ _ ↦ by
        refine le_of_eq ?_
        simp only [hb, hA']
        rw [hxs i]
        field_simp
        ring) hij hj l hl
  -- the rows read by a row of level `t` lie in the ball of level `t + 1`
  have hS : ∀ t, i ≤ t → t < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      torusDist c'.site (towerIndex L N K t z₀) ≤ r t →
      ∀ l : LatticeLink (ι → ZMod (L * towerSize L N t)) ι,
      torusBlockIndex L (towerSize L N t) l.site ∈
        ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
      torusDist l.site (towerIndex L N K (t + 1) z₀) ≤ r (t + 1) := by
    intro t hit htK c' hc' l hl
    have h := torusDist_towerIndex_succ_le_of_mem z₀ htK c' l hl
    have h4 := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg L)
    rw [hrs t hit]
    nlinarith
  have hstep : ∀ t, i ≤ t → t < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      torusDist c'.site (towerIndex L N K t z₀) ≤ r t →
      ∀ (B : LatticeLink (ι → ZMod (L * towerSize L N t)) ι → selfAdjoint A) (η' : ℝ), 0 ≤ η' →
        (∀ l : LatticeLink (ι → ZMod (towerSize L N (t + 1))) ι,
          torusDist l.site (towerIndex L N K (t + 1) z₀) ≤ r (t + 1) → ‖B l‖ ≤ η') →
        ‖(L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N t) contourFamily
            (levelFieldN A L N K U (t + 1)) B c' : A) -
          (L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N t) contourFamily 1 B c' :
            A)‖ ≤
          (L : ℝ)⁻¹ * stepBlockSumConst ι A L * (2 * α₀ * x (t + 1) ^ 2 + b (t + 1)) * η' := by
    intro t hit htK c' hc' B η' hη' hB
    have hRMt : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * towerSize L N t :=
      hRM.trans (Nat.mul_le_mul_left L (le_towerSize t))
    have hε : ∀ l : LatticeLink (ι → ZMod (L * towerSize L N t)) ι,
        torusDist l.site (torusBlockCenter L (towerSize L N t) c'.site) ≤
          ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) →
        ‖((levelFieldN A L N K U (t + 1) l : unitary A) : A) - 1‖ ≤ b (t + 1) := by
      intro l hl
      refine hlinks (t + 1) (by omega) htK l ?_
      have h := torusDist_towerIndex_succ_le_of_torusDist_le z₀ htK c' l hl
      have h4 := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg L)
      rw [hRc] at h
      change torusDist l.site (towerIndex L N K (t + 1) z₀) ≤ r (t + 1)
      rw [hrs t hit]
      nlinarith
    have hδt : 2 * α₀ * x (t + 1) ^ 2 < stepCompareRadius ι A L := by
      have : x (t + 1) ^ 2 ≤ 1 := pow_le_one₀ (hx0 _).le (hx1 _)
      nlinarith
    have h := norm_stepBlockSumAverage_sub_one_le_of_le (W := levelFieldN A L N K U (t + 1))
      (by positivity) hδt hRMt (hδlev (t + 1) htK) c' hε hη'
      (fun l h1 _ ↦ hB l (hS t hit htK c' hc' l h1))
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL0.le)]
    calc (L : ℝ)⁻¹ * ‖_‖ ≤ (L : ℝ)⁻¹ * (stepBlockSumConst ι A L *
          (2 * α₀ * x (t + 1) ^ 2 + b (t + 1)) * η') :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 hL0.le)
      _ = (L : ℝ)⁻¹ * stepBlockSumConst ι A L * (2 * α₀ * x (t + 1) ^ 2 + b (t + 1)) * η' := by
        ring
  have hc : torusDist c.site (towerIndex L N K i z₀) ≤ r i := by
    rw [hz₀, towerIndex_towerCorner hi, torusDist_self]
    exact hr0 i
  have h := (norm_towerBlockSumAverageNormalized_sub_one_le_of_step
    (D := fun t l ↦ torusDist l.site (towerIndex L N K t z₀) ≤ r t)
    (d := fun t ↦ (L : ℝ)⁻¹ * stepBlockSumConst ι A L * (2 * α₀ * x (t + 1) ^ 2 + b (t + 1)))
    (i₀ := i) (fun t _ ht ↦ by have := hb0 (t + 1) ht; positivity)
    (fun t hit htK c' hc' B η' hη' hB ↦ norm_inv_smul_stepBlockSumAverage_one_le_of_le hη'
      fun l h1 _ ↦ hB l (hS t hit htK c' hc' l h1))
    hstep le_rfl hi Y hη (fun l hl ↦ hY l (by rw [towerIndex_self] at hl; exact hl)) c hc).2
  refine h.trans ?_
  set Θ := blockSumCompareConst ι A L α₀ β with hΘ
  have hΘ0 : 0 ≤ Θ := by
    simp only [hΘ, blockSumCompareConst]
    positivity
  -- the one-step coefficients telescope
  have hd : ∀ t < K, (L : ℝ)⁻¹ * stepBlockSumConst ι A L * (2 * α₀ * x (t + 1) ^ 2 + b (t + 1)) ≤
      Θ * (x t - x (t + 1)) := fun t _ ↦ by
    have h1 : 2 * α₀ * x (t + 1) ^ 2 ≤ 2 * α₀ * x (t + 1) := by
      have := hx1 (t + 1)
      have := hx0 (t + 1)
      have hsq : x (t + 1) ^ 2 ≤ x (t + 1) := by nlinarith
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have h2 : 2 * α₀ * x (t + 1) ^ 2 + b (t + 1) ≤ (2 * α₀ + β + A') * x (t + 1) := by
      have := hbx (t + 1)
      nlinarith
    have e : Θ * (x t - x (t + 1)) =
        (L : ℝ)⁻¹ * stepBlockSumConst ι A L * ((2 * α₀ + β + A') * x (t + 1)) := by
      rw [hxs t, hΘ, blockSumCompareConst, hA', hR]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hxi : x i = ((L : ℝ) ^ i)⁻¹ := rfl
  rw [← hxi]
  exact mul_le_mul_of_nonneg_right (prod_Ico_one_add_sub_one_le hi hΘ0
    (fun t _ ht ↦ by have := hb0 (t + 1) ht; positivity) (fun t _ ht ↦ hd t ht) (hx0 K).le
    (hx0 i).le (hx1 i)) hη

/-- **The block-sum averages near the flat field** (the global form of
`norm_towerBlockSumAverageNormalized_sub_one_le_of_near_of_torusDist`): if the plaquettes of the
fine field are within `α₀ η²` of `1` (52) and all its links within `β η` of `1`, `η = L^{-K}`, then
`‖Q_j(U) Y (c) - Q_j(1) Y (c)‖ ≤ Θ L^{-i} e^Θ ρ` for every level `i ≤ K`, `‖Y‖ ≤ ρ` and link `c`,
uniformly in `N` and `K`. -/
theorem norm_towerBlockSumAverageNormalized_sub_one_le_of_near (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {α₀ β : ℝ} (hα₀ : 0 ≤ α₀)
    (hβ : 0 ≤ β) (hρ : 2 * α₀ < stepCompareRadius ι A L)
    (hκ : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3)
    (hU : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2)
    (hV : ∀ l, ‖((U l : unitary A) : A) - 1‖ ≤ β * ((L : ℝ) ^ K)⁻¹)
    {i : ℕ} (hi : i ≤ K) (Y : FineField ι A L N K) {η : ℝ} (hη : 0 ≤ η) (hY : ∀ l, ‖Y l‖ ≤ η)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A) -
        (towerBlockSumAverageNormalized contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y c : A)‖ ≤
      blockSumCompareConst ι A L α₀ β * ((L : ℝ) ^ i)⁻¹ *
        Real.exp (blockSumCompareConst ι A L α₀ β) * η :=
  norm_towerBlockSumAverageNormalized_sub_one_le_of_near_of_torusDist hL hN hα₀ hβ hρ hκ hU hi c
    (fun l _ ↦ hV l) Y hη (fun l _ ↦ hY l)

omit [Fintype ι] [LinearOrder ι] in
/-- `Ad(u⁻¹)` undoes `Ad(u)` on the links: `frameConjInv u (frameConjInv u⁻¹ Y) = Y`. -/
theorem frameConjInv_frameConjInv_inv {X : Type*} (u : X → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) :
    frameConjInv u (frameConjInv (fun x ↦ (u x)⁻¹) Y) = Y := by
  funext l
  ext
  rw [coe_frameConjInv_apply, coe_frameConjInv_apply, inv_inv, ← unitaryConj_apply,
    ← unitaryConj_apply, unitaryConj_inv_unitaryConj]

/-- **The block-sum averages in a local frame** (rs17 (49.5) in the supremum norm; T. Bałaban,
CMP 98 (1985), 17, (139)–(147) in the axial frame of the row; reduction to the existence of the
frame): there is `r > 0` such that on the tower of tori, `L ≥ 2`, `2 ((2 d + 3) L + 1) ≤ L N`, for
every field with `TowerLoopsNear r U` (the domain of the covariance
`exists_coe_towerBlockSumAverage_gaugeTransform`) whose plaquettes are within `α₀ η²` of `1`
(52), `η = L^{-K}`, `2 α₀ < stepCompareRadius`, `432 κ² α₀ ≤ 1/3`, and every gauge `u` in which
the fine links within `(3 d + 2) L (L^{K-i} - 1) / (L - 1)` of the fine corner of the row `c` of
level `i` are within `β η` of `1`,
`‖Q_j(U) Y (c) - Ad(ū(c))⁻¹ Q_j(1) (Ad(u) Y) (c)‖ ≤ Θ L^{-i} e^Θ sup ‖Y‖`, `j = K - i`, the
supremum over the links of the same ball, `Θ = blockSumCompareConst`, uniformly in `N` and `K`.
Such a frame is the axial gauge of the
corner box of the ball: `exists_norm_towerBlockSumAverageNormalized_sub_axialFrame_le`. -/
theorem exists_norm_towerBlockSumAverageNormalized_sub_frame_le (hL : 2 ≤ L) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, TowerLoopsNear A L N K r U →
      ∀ α₀ β : ℝ, 0 ≤ α₀ → 0 ≤ β → 2 * α₀ < stepCompareRadius ι A L →
      432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3 →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ i, i ≤ K → ∀ (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
        (u : (ι → ZMod (towerSize L N K)) → unitary A),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c.site) ≤
          (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
          unitary A) : A) - 1‖ ≤ β * ((L : ℝ) ^ K)⁻¹) →
      ∀ (Y : FineField ι A L N K) (η : ℝ), 0 ≤ η →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c.site) ≤
          (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) → ‖Y l‖ ≤ η) →
      ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A) -
          unitaryConj (levelGaugeN A L N K u i c.site)⁻¹
            (towerBlockSumAverageNormalized contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i
                (frameConjInv (fun x ↦ (u x)⁻¹) Y) c : A)‖ ≤
        blockSumCompareConst ι A L α₀ β * ((L : ℝ) ^ i)⁻¹ *
          Real.exp (blockSumCompareConst ι A L α₀ β) * η := by
  obtain ⟨r, hr, H⟩ := exists_coe_towerBlockSumAverage_gaugeTransform (ι := ι) (A := A) (L := L)
  refine ⟨r, hr, fun N K _ hN U hU α₀ β hα₀ hβ hρ hκ hUp i hi c u hu Y η hη hY ↦ ?_⟩
  set V := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U with hV
  set Y' := frameConjInv (fun x ↦ (u x)⁻¹) Y with hY'
  have hcov := H N K U hU u contourFamily hi Y' c
  rw [hY', frameConjInv_frameConjInv_inv] at hcov
  have hP : (towerBlockSumAverageNormalized contourFamily U i Y c : A) =
      unitaryConj (levelGaugeN A L N K u i c.site)⁻¹
        (towerBlockSumAverageNormalized contourFamily V i Y' c : A) := by
    rw [towerBlockSumAverageNormalized_eq_smul, towerBlockSumAverageNormalized_eq_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply,
      selfAdjoint.val_smul, selfAdjoint.val_smul, hcov, map_smul, unitaryConj_inv_unitaryConj]
  rw [hP, ← map_sub, norm_unitaryConj_apply]
  exact norm_towerBlockSumAverageNormalized_sub_one_le_of_near_of_torusDist hL hN hα₀ hβ hρ hκ
    (fun p ↦ by rw [hV, norm_plaquetteHolonomy_gaugeTransform_sub_one]; exact hUp p) hi c hu Y' hη
    (fun l hl ↦ by
      change ‖((frameConjInv (fun x ↦ (u x)⁻¹) Y l : selfAdjoint A) : A)‖ ≤ η
      rw [coe_frameConjInv_apply, inv_inv, ← unitaryConj_apply, norm_unitaryConj_apply]
      exact hY l hl)

/-- **Locality of the block-sum averages along the tower** (the dependency collar of rs17
(49.3); T. Bałaban, CMP 98 (1985), 17, the support of (124) iterated): for `L ≥ 2`, at every
field (every `r > 0` serves: the rows of `q` are derivatives of single coordinates, so the
locality `stepBlockSumAverage_congr` needs no differentiability) the row `c` of level `i ≤ K` of
`Q^B(U)` reads only the fine links within `(3 d + 2) L (L^{K-i} - 1) / (L - 1)` of the corner of
`c` (`stepBlockSumAverage_congr` level by level). -/
theorem exists_towerBlockSumAverage_congr (hL : 2 ≤ L) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N] (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A),
      TowerLoopsNear A L N K r U → ∀ {i : ℕ}, i ≤ K →
      ∀ (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (Y Y' : FineField ι A L N K),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c.site) ≤
          (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) → Y l = Y' l) →
      towerBlockSumAverage contourFamily U i Y c = towerBlockSumAverage contourFamily U i Y' c := by
  refine ⟨1, one_pos, fun N K _ U _ i hi c Y Y' hYY ↦ ?_⟩
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (0 : ℝ) < L - 1 := by linarith
  set z₀ := towerCorner L N K i c.site with hz₀
  set ρ : ℕ → ℝ := fun t ↦
    (3 * (Fintype.card ι : ℝ) + 2) * L * (((L : ℝ) ^ (t - i) - 1) / (L - 1)) with hρ
  have hρ0 : ∀ t, 0 ≤ ρ t := fun t ↦ by
    have : (1 : ℝ) ≤ (L : ℝ) ^ (t - i) := one_le_pow₀ (by linarith)
    have : 0 ≤ ((L : ℝ) ^ (t - i) - 1) / (L - 1) := div_nonneg (by linarith) hL1.le
    positivity
  have hrs : ∀ t, i ≤ t → ρ (t + 1) = L * ρ t + (3 * (Fintype.card ι : ℝ) + 2) * L :=
    fun t ht ↦ by
      simp only [hρ]
      rw [show t + 1 - i = t - i + 1 by omega, pow_succ]
      field_simp
      ring
  have key : ∀ t, t ≤ K → i ≤ t → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      torusDist c'.site (towerIndex L N K t z₀) ≤ ρ t →
      towerBlockSumAverage contourFamily U t Y c' =
        towerBlockSumAverage contourFamily U t Y' c' := by
    intro t htK
    induction htK using Nat.decreasingInduction with
    | self =>
      intro _ c' hc'
      rw [towerBlockSumAverage_self]
      exact hYY c' (by rw [towerIndex_self] at hc'; exact hc')
    | of_succ t htK ih =>
      intro hit c' hc'
      rw [towerBlockSumAverage_apply_of_lt _ _ htK, towerBlockSumAverage_apply_of_lt _ _ htK]
      refine stepBlockSumAverage_congr isContourChoice_contourFamily fun l h1 _ ↦
        ih (by omega) l ?_
      have h := torusDist_towerIndex_succ_le_of_mem z₀ htK c' l h1
      have h4 := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg L)
      change torusDist l.site (towerIndex L N K (t + 1) z₀) ≤ ρ (t + 1)
      rw [hrs t hit]
      have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      nlinarith
  exact key i hi le_rfl c (by rw [hz₀, towerIndex_towerCorner hi, torusDist_self]; exact hρ0 i)

/-- **The row `c` of the block-sum average of level `i` reads only the fine links with both end
points in the two blocks of `c`** (T. Bałaban, CMP 98 (1985), 17, the support of (124) iterated:
`stepBlockSumAverage_congr` level by level, the contour potentials of both end points included),
at every background `U` and for every contour choice: the fine links `l` both end points of which
have their site of level `i` (`towerIndex`) among the end points of `c`. -/
theorem towerBlockSumAverage_apply_congr_of_towerIndex {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {i : ℕ} (hi : i ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    {Y Y' : FineField ι A L N K}
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → Y l = Y' l) :
    towerBlockSumAverage F U i Y c = towerBlockSumAverage F U i Y' c := by
  set S : Finset (ι → ZMod (towerSize L N i)) := {c.site, c.site + Pi.single c.dir 1}
  have key : ∀ t, t ≤ K → i ≤ t → ∀ c' : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i c'.site ∈ S → towerIndex L N t i (c'.site + Pi.single c'.dir 1) ∈ S →
      towerBlockSumAverage F U t Y c' = towerBlockSumAverage F U t Y' c' := by
    intro t htK
    induction htK using Nat.decreasingInduction with
    | self =>
      intro _ c' h1 h2
      rw [towerBlockSumAverage_self]
      exact h c' h1 h2
    | of_succ t htK ih =>
      intro hit c' h1 h2
      have step (y : ι → ZMod (towerSize L N (t + 1)))
          (hy : torusBlockIndex L (towerSize L N t) y ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)) :
          towerIndex L N (t + 1) i y ∈ S := by
        rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hit y]
        rcases Finset.mem_insert.1 hy with hy | hy
        · rw [hy]
          exact h1
        · rw [Finset.mem_singleton.1 hy]
          exact h2
      rw [towerBlockSumAverage_apply_of_lt _ _ htK, towerBlockSumAverage_apply_of_lt _ _ htK]
      exact stepBlockSumAverage_congr hF fun l hl1 hl2 ↦
        ih (by omega) l (step _ hl1) (step _ hl2)
  refine key i hi le_rfl c ?_ ?_ <;> rw [towerIndex_self] <;> simp [S]

omit [NeZero L] [LinearOrder ι] in
/-- **The side of the corner box of the ball of a row**, enlarged by `D ≥ 0`:
`2 ⌈r + D⌉₊ + 2 ≤ 4 (3 d + 2) L^m + 2 D` for the radius `r = (3 d + 2) L (L^m - 1) / (L - 1)` of
`norm_towerBlockSumAverageNormalized_sub_one_le_of_near_of_torusDist`, `L ≥ 2`. -/
theorem two_mul_ceil_rowRadius_add_two_le (hL : 2 ≤ L) (m : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ((2 * ⌈(3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ m - 1) / (L - 1)) + D⌉₊ + 2 : ℕ) : ℝ) ≤
      4 * (3 * Fintype.card ι + 2) * (L : ℝ) ^ m + 2 * D := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (0 : ℝ) < L - 1 := by linarith
  have hm : (1 : ℝ) ≤ (L : ℝ) ^ m := one_le_pow₀ (by linarith)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hq0 : 0 ≤ ((L : ℝ) ^ m - 1) / (L - 1) := div_nonneg (by linarith) hL1.le
  have hq : L * (((L : ℝ) ^ m - 1) / (L - 1)) ≤ 2 * ((L : ℝ) ^ m - 1) := by
    rw [mul_div_assoc', div_le_iff₀ hL1]
    nlinarith
  have hr0 : 0 ≤ (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ m - 1) / (L - 1)) + D := by
    positivity
  have hr : (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ m - 1) / (L - 1)) ≤
      (3 * Fintype.card ι + 2) * (2 * ((L : ℝ) ^ m - 1)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  have hc := Nat.ceil_lt_add_one hr0
  push_cast
  nlinarith

omit [NeZero L] [LinearOrder ι] in
/-- The torus-size hypotheses of `exists_norm_towerBlockSumAverageNormalized_sub_axialFrame_le`
hold at `N = 4 (3 d + 2) + 2 s` for every `L ≥ 1` (witness). -/
theorem two_mul_add_one_le_and_le_axialFrameSize (hL : 1 ≤ L) (s : ℕ) :
    2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * (4 * (3 * Fintype.card ι + 2) + 2 * s) ∧
      4 * (3 * Fintype.card ι + 2) + 2 * s ≤ 4 * (3 * Fintype.card ι + 2) + 2 * s :=
  ⟨by nlinarith, le_rfl⟩

/-- **The block-sum averages in the axial frame of a column** (rs17 (49.5) in the supremum norm;
T. Bałaban, CMP 98 (1985), 17, (139)–(147) in the axial frame of the row): there is `r > 0` such
that on the tower of tori, `L ≥ 2`, `2 ((2 d + 3) L + 1) ≤ L N` and `4 (3 d + 2) + 2 s ≤ N` (the
corner box of the balls read by the rows within `s L^{K-i}` of a row does not wrap around the
torus; witness `two_mul_add_one_le_and_le_axialFrameSize`), for every field with
`TowerLoopsNear r U` whose plaquettes are within `α₀ η²` of `1` (52), `η = L^{-K}`,
`2 α₀ < stepCompareRadius`, `432 κ² α₀ ≤ 1/3`, and every row `c` of level `i ≤ K`, there is one
gauge `u` (the axial gauge of the corner box of the ball of radius `r_K + s L^{K-i}` around `c`,
`exists_gaugeTransform_norm_sub_one_le_of_torusDist_le`), whose links within `s L^{K-i}` of `c` are
within `β L^{-K}` of `1` in that gauge, such that for every row `c'` of level `i`
whose corner is within `s L^{K-i}` of the corner of `c` and every `Y`,
`‖Q_j(U) Y (c') - Ad(ū(c'))⁻¹ Q_j(1) (Ad(u) Y) (c')‖ ≤ Θ L^{-i} e^Θ sup ‖Y‖`, the supremum over
the ball `r_K` of `c'`, `j = K - i`, `Θ = blockSumCompareConst ι A L α₀ β`,
`β = d (4 (3 d + 2) + 2 s) α₀`, uniformly in `N` and `K`. -/
theorem exists_norm_towerBlockSumAverageNormalized_sub_axialFrame_le (hL : 2 ≤ L) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ s : ℕ, 4 * (3 * Fintype.card ι + 2) + 2 * s ≤ N →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, TowerLoopsNear A L N K r U →
      ∀ α₀ : ℝ, 0 ≤ α₀ → 2 * α₀ < stepCompareRadius ι A L →
      432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3 →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ i, i ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ∃ u : (ι → ZMod (towerSize L N K)) → unitary A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c.site) ≤ s * (L : ℝ) ^ (K - i) →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
          unitary A) : A) - 1‖ ≤
          Fintype.card ι * (4 * (3 * Fintype.card ι + 2) + 2 * s) * α₀ * ((L : ℝ) ^ K)⁻¹) ∧
      ∀ c' : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      torusDist (towerCorner L N K i c'.site) (towerCorner L N K i c.site) ≤
        s * (L : ℝ) ^ (K - i) →
      ∀ (Y : FineField ι A L N K) (η : ℝ), 0 ≤ η →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c'.site) ≤
          (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) → ‖Y l‖ ≤ η) →
      ‖(towerBlockSumAverageNormalized contourFamily U i Y c' : A) -
          unitaryConj (levelGaugeN A L N K u i c'.site)⁻¹
            (towerBlockSumAverageNormalized contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i
                (frameConjInv (fun x ↦ (u x)⁻¹) Y) c' : A)‖ ≤
        blockSumCompareConst ι A L α₀
            (Fintype.card ι * (4 * (3 * Fintype.card ι + 2) + 2 * s) * α₀) *
          ((L : ℝ) ^ i)⁻¹ * Real.exp (blockSumCompareConst ι A L α₀
            (Fintype.card ι * (4 * (3 * Fintype.card ι + 2) + 2 * s) * α₀)) * η := by
  obtain ⟨r, hr, H⟩ := exists_norm_towerBlockSumAverageNormalized_sub_frame_le (ι := ι) (A := A) hL
  refine ⟨r, hr, fun N K _ hN s hNb U hU α₀ hα₀ hρ hκ hUp i hi c ↦ ?_⟩
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hmK : (L : ℝ) ^ (K - i) ≤ (L : ℝ) ^ K := pow_le_pow_right₀ (by linarith) (Nat.sub_le K i)
  set ρ : ℝ := (3 * Fintype.card ι + 2) * L * (((L : ℝ) ^ (K - i) - 1) / (L - 1)) with hρ'
  set R := ⌈ρ + s * (L : ℝ) ^ (K - i)⌉₊ with hRdef
  have hside : (2 * (R : ℝ) + 2) ≤
      (4 * (3 * Fintype.card ι + 2) + 2 * s) * (L : ℝ) ^ K := by
    have h := two_mul_ceil_rowRadius_add_two_le (ι := ι) hL (K - i)
      (D := s * (L : ℝ) ^ (K - i)) (by positivity)
    push_cast at h
    refine h.trans ?_
    nlinarith
  have hRn : 2 * R + 2 ≤ towerSize L N K := by
    rw [towerSize_eq]
    have hNb' : 4 * (3 * (Fintype.card ι : ℝ) + 2) + 2 * s ≤ N := by exact_mod_cast hNb
    have : ((2 * R + 2 : ℕ) : ℝ) ≤ ((L ^ K * N : ℕ) : ℝ) := by
      push_cast
      nlinarith [pow_pos (show (0 : ℝ) < L by linarith) K]
    exact_mod_cast this
  have hx0 : 0 ≤ ((L : ℝ) ^ K)⁻¹ := by positivity
  obtain ⟨u, hu⟩ := exists_gaugeTransform_norm_sub_one_le_of_torusDist_le
    (z₀ := towerCorner L N K i c.site) hRn (U := U) (by positivity) (fun p _ ↦ hUp p)
  suffices hlink : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      torusDist l.site (towerCorner L N K i c.site) ≤ R →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
        unitary A) : A) - 1‖ ≤
        Fintype.card ι * (4 * (3 * Fintype.card ι + 2) + 2 * s) * α₀ * ((L : ℝ) ^ K)⁻¹ by
    have hρ0 : 0 ≤ ρ := by
      have hL1 : (0 : ℝ) < L - 1 := by linarith
      have : (0 : ℝ) ≤ ((L : ℝ) ^ (K - i) - 1) / (L - 1) :=
        div_nonneg (by linarith [one_le_pow₀ (show (1 : ℝ) ≤ L by linarith) (n := K - i)])
          hL1.le
      rw [hρ']
      positivity
    refine ⟨u, fun l hl ↦ hlink l (hl.trans ((le_add_of_nonneg_left hρ0).trans (Nat.le_ceil _))),
      fun c' hc' Y η hη hY ↦ H N K hN U hU α₀ _ hα₀ (by positivity) hρ hκ hUp i hi c' u
        (fun l hl ↦ hlink l ?_) Y η hη hY⟩
    exact ((torusDist_triangle _ _ _).trans (add_le_add hl hc')).trans (Nat.le_ceil _)
  intro l hl'
  refine (hu l hl').trans ?_
  have hsx : (2 * (R : ℝ) + 2) * ((L : ℝ) ^ K)⁻¹ ≤ 4 * (3 * Fintype.card ι + 2) + 2 * s := by
    calc (2 * (R : ℝ) + 2) * ((L : ℝ) ^ K)⁻¹
        ≤ (4 * (3 * Fintype.card ι + 2) + 2 * s) * (L : ℝ) ^ K * ((L : ℝ) ^ K)⁻¹ :=
          mul_le_mul_of_nonneg_right hside hx0
      _ = 4 * (3 * Fintype.card ι + 2) + 2 * s := by
          rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by positivity)), mul_one]
  calc (Fintype.card ι : ℝ) * (2 * R + 2) * (α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2)
      = Fintype.card ι * α₀ * ((L : ℝ) ^ K)⁻¹ * ((2 * R + 2) * ((L : ℝ) ^ K)⁻¹) := by ring
    _ ≤ Fintype.card ι * α₀ * ((L : ℝ) ^ K)⁻¹ * (4 * (3 * Fintype.card ι + 2) + 2 * s) := by
        gcongr
    _ = Fintype.card ι * (4 * (3 * Fintype.card ι + 2) + 2 * s) * α₀ * ((L : ℝ) ^ K)⁻¹ := by
        ring

end Tower

end LatticeGauge
