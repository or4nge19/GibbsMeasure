/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelFamily

/-!
# The level sum and the sum over the levels of the probe gain

Two steps of the proof of eq:interacting-P-probe-gain (QED3.tex 31a47c5 l.18318–18339).

* **S11, the level-`j` sum** (l.18318–18325): "Since `(d+3)² e^{-(κ+1)d} ≤ 9 e^{-κ₀ d}`, summing
  eq:interacting-local-constant-removal over cubes and polymers gives at level `j` the bound
  `648 C_d K_pol C_β² |t|² e_j^{-2ε} a_*^{-3} (M² (D_β^buf)³ a_j + 8 M⁵ a_j⁴)`". The generic count
  `sum_filter_not_disjoint_le_nine_mul_count₀_mul_card` (the polymers meeting a set `Q` of cubes,
  each at most `c (d+3)² e^{-(κ+1)d}`, sum to at most `9 c K_pol |Q|`, from
  `sq_add_three_mul_exp_neg_le` and the carrier's polymer count `Polymer.sum_exp_neg_mul_size_le`)
  and, at the chamber determinant term,
  `exists_fermionThreshold_sum_norm_externalDeterminant_chamberDeterminantTerm_le`, a REDUCTION on
  the premises of `exists_fermionThreshold_norm_chamberDeterminantTerm_sub_le_localConstantRemoval`
  (eq:interacting-determinant-input on the ball and eq:interacting-probe-derivative) and on the box
  containment of the cube count `card_probeCubes_le` (l.17214–17216, l.17230–17231,
  l.18252–18258), named first in its docstring.
* **S13, the sum over the levels** (l.18332–18339), arithmetic theorems: with `a_j = L^{-i} a_*`,
  `e_j = L^{-i/2} e_*` (`i = k - j`), `a_* ∈ {h/L, h/L²}`, `ε ≤ 1/2` and `L ≥ 4`, the level
  bounds of S11 sum over `j < k` to at most `A e_*^{-2ε} (M² D³ L⁴ h^{-2} + 8 M⁵ h)`
  (`sum_range_levelBound_le`; the print's `∑_i L^{-i(1-ε)} ≤ 1`, `a_*^{-2} ≤ L⁴ h^{-2}`,
  `a_* ≤ h`); for `r > 31 L + 16` and `L ≥ 2` the far bounds
  `2 e⁶ C L^{3i} e^{-r L^i}` sum to at most `16 e⁶ C e^{-r}`, the printed `B_wr` at
  `C = C_d M³ K_pol p_β` (`sum_range_pow_mul_exp_neg_le`; `2e⁶` is the print's own per-level
  constant, l.18330, and the printed `B_wr` carries `16 = 8·2`; likewise 648 is the per-level
  constant of l.18323 and the printed `C_fr` carries `2592 = 4·648`).
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section PolymerSum

/-- **The polymers meeting a set of cubes** (QED3.tex 31a47c5 l.18318–18322, "summing over cubes
and polymers"): for a nonnegative function on a finite family of sets,
`∑_{X meets Q} f X ≤ ∑_{q ∈ Q} ∑_{X ∋ q} f X`. -/
theorem sum_filter_not_disjoint_le_sum_sum {α : Type*} [DecidableEq α] (𝒮 : Finset (Finset α))
    (Q : Finset α) (f : Finset α → ℝ) (hf : ∀ X ∈ 𝒮, 0 ≤ f X) :
    ∑ X ∈ 𝒮 with ¬Disjoint X Q, f X ≤ ∑ q ∈ Q, ∑ X ∈ 𝒮 with q ∈ X, f X := by
  calc ∑ X ∈ 𝒮 with ¬Disjoint X Q, f X
      ≤ ∑ X ∈ 𝒮 with ¬Disjoint X Q, ∑ q ∈ Q with q ∈ X, f X := by
        refine sum_le_sum fun X hX ↦ ?_
        obtain ⟨q, hqX, hqQ⟩ := Finset.not_disjoint_iff.1 (mem_filter.1 hX).2
        exact single_le_sum (f := fun _ ↦ f X) (fun _ _ ↦ hf X (mem_filter.1 hX).1)
          (mem_filter.2 ⟨hqQ, hqX⟩)
    _ ≤ ∑ X ∈ 𝒮, ∑ q ∈ Q with q ∈ X, f X :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun X hX _ ↦
          sum_nonneg fun _ _ ↦ hf X hX
    _ = ∑ q ∈ Q, ∑ X ∈ 𝒮 with q ∈ X, f X := by
        simp only [sum_filter]
        exact sum_comm

variable {N : ℕ}

/-- **The level sum over cubes and polymers** (QED3.tex 31a47c5 l.18318–18322): for a finite family
`𝒮` of wall-connected polymers of `(ℤ/N)³`, a set `Q` of cubes, `κ₀ ≤ κ + 1/3`, `c ≥ 0` and `f`
with `f X ≤ c (d_M(X) + 3)² e^{-(κ+1) d_M(X)}` on the members meeting `Q`:
`∑_{X meets Q} f X ≤ 9 c K_pol |Q|` (`(d+3)² e^{-(κ+1)d} ≤ 9 e^{-κ₀ d}` and the polymer count
`∑_{X ∋ q} e^{-κ₀ d_M(X)} ≤ K_pol` of eq:polymer-counting). -/
theorem sum_filter_not_disjoint_le_nine_mul_count₀_mul_card
    (𝒮 : Finset (Finset (Fin 3 → ZMod N)))
    (h𝒮 : ∀ X ∈ 𝒮,
      ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected)
    (Q : Finset (Fin 3 → ZMod N)) {κ c : ℝ} (hκ : decay₀ ≤ κ + 1 / 3) (hc : 0 ≤ c)
    (f : Finset (Fin 3 → ZMod N) → ℝ)
    (hf : ∀ X ∈ 𝒮, ¬Disjoint X Q →
      f X ≤ c * ((size N X + 3) ^ 2 * Real.exp (-(κ + 1) * size N X))) :
    ∑ X ∈ 𝒮 with ¬Disjoint X Q, f X ≤ 9 * c * count₀ * Q.card := by
  have h9c : 0 ≤ 9 * c := mul_nonneg (by norm_num) hc
  calc ∑ X ∈ 𝒮 with ¬Disjoint X Q, f X
      ≤ ∑ X ∈ 𝒮 with ¬Disjoint X Q, 9 * c * Real.exp (-decay₀ * size N X) := by
        refine sum_le_sum fun X hX ↦ (hf X (mem_filter.1 hX).1 (mem_filter.1 hX).2).trans ?_
        have h := sq_add_three_mul_exp_neg_le (size_nonneg X) hκ
        calc c * ((size N X + 3) ^ 2 * Real.exp (-(κ + 1) * size N X))
            ≤ c * (9 * Real.exp (-decay₀ * size N X)) := mul_le_mul_of_nonneg_left h hc
          _ = 9 * c * Real.exp (-decay₀ * size N X) := by ring
    _ ≤ ∑ q ∈ Q, ∑ X ∈ 𝒮 with q ∈ X, 9 * c * Real.exp (-decay₀ * size N X) :=
        sum_filter_not_disjoint_le_sum_sum 𝒮 Q _ fun _ _ ↦
          mul_nonneg h9c (Real.exp_pos _).le
    _ ≤ ∑ _q ∈ Q, 9 * c * count₀ := by
        refine sum_le_sum fun q _ ↦ ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_exp_neg_mul_size_le q _
          (fun X hX ↦ ⟨(mem_filter.1 hX).2, h𝒮 X (mem_filter.1 hX).1⟩) le_rfl) h9c
    _ = 9 * c * count₀ * Q.card := by
        rw [sum_const, nsmul_eq_mul]
        ring

end PolymerSum

section ChamberLevelSum

/-- **S11, the level-`j` sum at the chamber determinant term** (QED3.tex 31a47c5 l.18318–18325),
REDUCTION. PREMISES, named first: eq:interacting-determinant-input on the ball for every polymer
of the family (`‖E_k^d(X, A)‖ ≤ C_d M³ e^{-(κ+1) d_M(X)}` whenever `L^k |A|_∞ < e^{-1+ε}`,
l.17951–17955; at real characters `exists_chargeCeiling_norm_chamberDeterminantTerm_le_of_ball`);
eq:interacting-probe-derivative in the form
`e (L^{2k} G) ≤ a_j² a_*^{-3/2} C_β`; the box containment of the supporting endpoints of `B` in a
forward box of `w` sites with `w / (L^k M) ≤ D / (M a_j)` (l.17214–17216, l.17230–17231,
l.18252–18258 at level `j`, the premise of
`card_probeCubes_le`). With the one fermion threshold and the charge ceiling of
`exists_fermionThreshold_norm_chamberDeterminantTerm_sub_le_localConstantRemoval`, at every level
`k` of the step data, for a finite family `𝒳` of wall-connected polymers, `κ₀ ≤ κ + 1/3`, a real
probe `B` with lattice first differences at most `G > 0` and `t` with `L^k |t B|_∞ < e^{-1+ε}`:
the polymers of `𝒳` with the lift condition `2 s_X < ℓ_k` that meet the probe cubes `𝒬_j` obey
`∑ |E_k^det(X, t B)| ≤ 648 C_d K_pol C_β² |t|² e^{-2ε} a_*^{-3} (M² D³ a_j + 8 M⁵ a_j⁴)`. Label
RV124-e: "S11: REDUCTION on P-a, P-b, P-c; S12: REDUCTION on P-a (and P-b for the sum). ROUTE
NOTE confirmed: κ ≥ κ₀+1 from L(κ−κ₀−1) ≥ κ (l.17977)." -/
theorem exists_fermionThreshold_sum_norm_externalDeterminant_chamberDeterminantTerm_le {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a 2 ≤ (M : ℝ) → Odd K' → 13 ≤ K' →
      ∀ (k : ℕ) (m : ℝ), 0 ≤ m → m ≤ 1 / (L ^ k : ℕ) → ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * e * αχ I) ^ 2 = 1) →
      ∀ 𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))),
      (∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ Cd κ : ℝ,
      (∀ X ∈ 𝒳, ∀ A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
        (∀ l, ((L ^ k : ℕ) : ℝ) * ‖A l‖ < e ^ (-1 + ε)) →
        ‖chamberDeterminantTerm ρ L M K' k m e αχ X A‖ ≤
          Cd * (M : ℝ) ^ 3 * Real.exp (-(κ + 1) * Polymer.size (L * K') X)) →
      0 ≤ Cd → decay₀ ≤ κ + 1 / 3 →
      ∀ (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℝ) (G : ℝ),
      (∀ (μ ν : Fin 3) (x : Fin 3 → ZMod (L ^ k * (L * (M * K')))),
        |B ⟨x + Pi.single ν 1, μ⟩ - B ⟨x, μ⟩| ≤ G) → 0 < G →
      ∀ (z : Fin 3 → ZMod (L ^ k * (L * (M * K')))) (w : ℕ),
      (∀ (x : Fin 3 → ZMod (L ^ k * (L * (M * K')))) (μ : Fin 3),
        (B ⟨x, μ⟩ ≠ 0 ∨ B ⟨x - Pi.single μ 1, μ⟩ ≠ 0) → ∀ ν, (x ν - z ν).val ≤ w) →
      ∀ aj as Cβ D : ℝ, e * (((L ^ k : ℕ) : ℝ) ^ 2 * G) ≤ aj ^ 2 * as ^ (-(3 / 2 : ℝ)) * Cβ →
      0 ≤ as → 0 < aj → 0 ≤ D → (w : ℝ) / ((L ^ k * M : ℕ) : ℝ) ≤ D / ((M : ℝ) * aj) →
      ∀ t : ℂ, (∀ l, ((L ^ k : ℕ) : ℝ) * ‖t * (B l : ℂ)‖ < e ^ (-1 + ε)) →
      ∑ X ∈ 𝒳.filter (fun X ↦ 2 * (((L ^ k * M : ℕ) : ℝ) * (Polymer.size (L * K') X + 3)) <
          ((L ^ k * (L * (M * K')) : ℕ) : ℝ)) with
          ¬Disjoint X (((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (M * K'))))).filter fun x ↦
            ∃ μ, B ⟨x, μ⟩ ≠ 0 ∨ B ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
              (cubeIndex (L ^ k * M) (L * K'))),
        ‖externalDeterminant (chamberDeterminantTerm ρ L M K' k m e αχ) X
          (t • fun l ↦ (B l : ℂ))‖ ≤
        648 * Cd * count₀ * Cβ ^ 2 * ‖t‖ ^ 2 * e ^ (-2 * ε) * as ^ (-3 : ℝ) *
          ((M : ℝ) ^ 2 * D ^ 3 * aj + 8 * (M : ℝ) ^ 5 * aj ^ 4) := by
  obtain ⟨a, ha, ē₀, hē₀, H⟩ :=
    exists_fermionThreshold_norm_chamberDeterminantTerm_sub_le_localConstantRemoval hρ hρ1 L hL
      hL5 hε hαh0 hαh1
  refine ⟨a, ha, ē₀, hē₀, fun M K' _ _ hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he he₀ αχ hχ
    𝒳 h𝒳 Cd κ hdet hCd hκ B G hB hG0 z w hbox aj as Cβ D hder has haj hD hw t ht ↦ ?_⟩
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 NeZero.one_le
  have hn : L ^ k * M * (L * K') = L ^ k * (L * (M * K')) := by ring
  have hQ := (card_probeCubes_le hn B z hbox hD hM1 haj le_rfl (mul_one aj) hw).1
  have hc0 : 0 ≤ 18 * Cd * (M : ℝ) ^ 5 * Cβ ^ 2 * ‖t‖ ^ 2 * e ^ (-2 * ε) * aj ^ 4 *
      as ^ (-3 : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) hCd) (pow_nonneg hM0.le 5)) (sq_nonneg _)) (sq_nonneg _))
      (Real.rpow_nonneg he.le _)) (pow_nonneg haj.le 4)) (Real.rpow_nonneg has _)
  have key := sum_filter_not_disjoint_le_nine_mul_count₀_mul_card
    (𝒳.filter fun X ↦ 2 * (((L ^ k * M : ℕ) : ℝ) * (Polymer.size (L * K') X + 3)) <
      ((L ^ k * (L * (M * K')) : ℕ) : ℝ))
    (fun X hX ↦ h𝒳 X (mem_filter.1 hX).1)
    (((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (M * K'))))).filter fun x ↦
      ∃ μ, B ⟨x, μ⟩ ≠ 0 ∨ B ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image (cubeIndex (L ^ k * M) (L * K')))
    hκ hc0
    (fun X ↦ ‖externalDeterminant (chamberDeterminantTerm ρ L M K' k m e αχ) X
      (t • fun l ↦ (B l : ℂ))‖)
    (fun X hX _ ↦ (H M K' hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he he₀ αχ hχ X
      (h𝒳 X (mem_filter.1 hX).1) Cd κ (hdet X (mem_filter.1 hX).1) hCd (mem_filter.1 hX).2 B G
      hB hG0 aj as Cβ hder has t ht).trans_eq (by ring))
  have hcount : 0 ≤ count₀ := by
    unfold count₀
    positivity
  have hM0' : (M : ℝ) ≠ 0 := hM0.ne'
  have haj' : aj ≠ 0 := haj.ne'
  have hD3 : (M : ℝ) ^ 5 * aj ^ 4 * (D / ((M : ℝ) * aj)) ^ 3 = (M : ℝ) ^ 2 * D ^ 3 * aj := by
    field_simp
  refine key.trans ((mul_le_mul_of_nonneg_left hQ
    (mul_nonneg (mul_nonneg (by norm_num) hc0) hcount)).trans_eq ?_)
  linear_combination (648 : ℝ) * Cd * count₀ * Cβ ^ 2 * ‖t‖ ^ 2 * e ^ (-2 * ε) *
    as ^ (-3 : ℝ) * hD3

end ChamberLevelSum

section LevelArithmetic

/-- **A geometric sum over the levels below `k`**: for `0 ≤ y ≤ 1/2`, `∑_{j < k} y^{k - j} ≤ 1`
(QED3.tex 31a47c5 l.18334, `∑_i L^{-i(1-ε)} ≤ 1` at `y = L^{ε - 1}`). -/
theorem sum_range_pow_sub_le_one {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) (k : ℕ) :
    ∑ j ∈ range k, y ^ (k - j) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ∑ j ∈ range k, y ^ (k + 1 - j) = y * ∑ j ∈ range k, y ^ (k - j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjk : k + 1 - j = (k - j) + 1 := by
        have := mem_range.1 hj
        omega
      rw [hjk, pow_succ']
    rw [sum_range_succ, h1, show k + 1 - k = 1 by omega, pow_one]
    nlinarith [mul_nonneg hy0 (sub_nonneg.2 ih)]

/-- **The charge factor at level `j`** (QED3.tex 31a47c5 l.18333,
`e_j^{-2ε} = e_*^{-2ε} L^{iε}`): if `e L^{i/2} = e_*`, then `e^{-2ε} = e_*^{-2ε} (L^ε)^i`. -/
theorem rpow_neg_two_mul_eq_mul_pow_of_mul_rpow_eq {L e es ε : ℝ} (hL : 0 < L) (he : 0 < e)
    (i : ℕ) (h : e * L ^ ((i : ℝ) / 2) = es) : e ^ (-2 * ε) = es ^ (-2 * ε) * (L ^ ε) ^ i := by
  rw [← h, Real.mul_rpow he.le (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le,
    ← Real.rpow_natCast (L ^ ε), ← Real.rpow_mul hL.le, mul_assoc, ← Real.rpow_add hL]
  have h0 : (i : ℝ) / 2 * (-2 * ε) + ε * i = 0 := by ring
  rw [h0, Real.rpow_zero, mul_one]

/-- **S13, the sum of the level bounds over the levels** (QED3.tex 31a47c5 l.18332–18335 with
eq:interacting-free-log-constants l.18176–18177): for levels `j < k` with `i = k - j`,
`a_j L^i = a_*`, `e_j L^{i/2} = e_*`, `a_* ∈ {h/L, h/L²}`, `ε ≤ 1/2` and `L ≥ 4`, the level
bounds `A e_j^{-2ε} a_*^{-3} (P a_j + Q a_j⁴)` of S11 (`P = M² D³`, `Q = 8 M⁵`) sum to at most
`A e_*^{-2ε} (P L⁴ h^{-2} + Q h)`: `∑_i L^{-i(1-ε)} ≤ 1`, `a_*^{-2} ≤ L⁴ h^{-2}`, `a_* ≤ h`. -/
theorem sum_range_levelBound_le {L es as h ε A P Q : ℝ} (hL : 4 ≤ L) (hes : 0 < es)
    (has : 0 < as) (hh : 0 < h) (hε : ε ≤ 1 / 2) (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) (hash : as = h / L ∨ as = h / L ^ 2) (k : ℕ) (ej aj : ℕ → ℝ)
    (hej0 : ∀ j < k, 0 < ej j) (hej : ∀ j < k, ej j * L ^ (((k - j : ℕ) : ℝ) / 2) = es)
    (haj : ∀ j < k, aj j * L ^ (k - j) = as) :
    ∑ j ∈ range k, A * ej j ^ (-2 * ε) * as ^ (-3 : ℝ) * (P * aj j + Q * aj j ^ 4) ≤
      A * es ^ (-2 * ε) * (P * (L ^ 4 / h ^ 2) + Q * h) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hE : 0 ≤ es ^ (-2 * ε) := Real.rpow_nonneg hes.le _
  have hy0 : 0 ≤ L ^ ε / L := div_nonneg (Real.rpow_nonneg hL0.le _) hL0.le
  have hy : L ^ ε / L ≤ 1 / 2 := by
    have h1 : L ^ ε ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hε
    have h2 : L ^ (1 / 2 : ℝ) = √L := (Real.sqrt_eq_rpow L).symm
    have h4 : √L * √L = L := Real.mul_self_sqrt hL0.le
    have h5 := Real.sqrt_nonneg L
    have h3 : 2 ≤ √L := by nlinarith
    rw [div_le_iff₀ hL0]
    nlinarith
  have h3 : as ^ (-3 : ℝ) = (as ^ 3)⁻¹ := by rw [Real.rpow_neg has.le, Real.rpow_ofNat]
  have hterm : ∀ j ∈ range k, A * ej j ^ (-2 * ε) * as ^ (-3 : ℝ) * (P * aj j + Q * aj j ^ 4) ≤
      A * es ^ (-2 * ε) * (P * (as ^ 2)⁻¹ + Q * as) * (L ^ ε / L) ^ (k - j) := by
    intro j hj
    have hjk := mem_range.1 hj
    have he := rpow_neg_two_mul_eq_mul_pow_of_mul_rpow_eq (ε := ε) hL0 (hej0 j hjk) (k - j)
      (hej j hjk)
    have hLi : 0 < L ^ (k - j) := pow_pos hL0 _
    have hu0 : L ^ (k - j) ≠ 0 := hLi.ne'
    have has0 : as ≠ 0 := has.ne'
    have ha : aj j = as / L ^ (k - j) := by
      rw [eq_div_iff hu0]
      exact haj j hjk
    have hu4 : ((L ^ (k - j)) ^ 4)⁻¹ ≤ (L ^ (k - j))⁻¹ :=
      inv_anti₀ hLi (le_self_pow₀ (one_le_pow₀ hL1) (by norm_num))
    have hv : 0 ≤ (L ^ ε) ^ (k - j) := pow_nonneg (Real.rpow_nonneg hL0.le _) _
    have key : A * (es ^ (-2 * ε) * (L ^ ε) ^ (k - j)) * (as ^ 3)⁻¹ *
        (P * (as / L ^ (k - j)) + Q * (as / L ^ (k - j)) ^ 4) =
        A * es ^ (-2 * ε) * (P * (as ^ 2)⁻¹ + Q * as) * ((L ^ ε) ^ (k - j) / L ^ (k - j)) -
          A * es ^ (-2 * ε) * (L ^ ε) ^ (k - j) * Q * as *
            ((L ^ (k - j))⁻¹ - ((L ^ (k - j)) ^ 4)⁻¹) := by
      field_simp
      ring
    have hnn : 0 ≤ A * es ^ (-2 * ε) * (L ^ ε) ^ (k - j) * Q * as *
        ((L ^ (k - j))⁻¹ - ((L ^ (k - j)) ^ 4)⁻¹) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA hE) hv) hQ) has.le)
        (sub_nonneg.2 hu4)
    rw [he, ha, h3, key, div_pow]
    linarith
  have hC0 : 0 ≤ A * es ^ (-2 * ε) * (P * (as ^ 2)⁻¹ + Q * as) :=
    mul_nonneg (mul_nonneg hA hE) (add_nonneg (mul_nonneg hP (by positivity))
      (mul_nonneg hQ has.le))
  have hinv : (as ^ 2)⁻¹ ≤ L ^ 4 / h ^ 2 := by
    rcases hash with rfl | rfl
    · have e1 : ((h / L) ^ 2)⁻¹ = L ^ 2 / h ^ 2 := by
        field_simp
      rw [e1, div_le_div_iff_of_pos_right (by positivity)]
      exact pow_le_pow_right₀ hL1 (by norm_num)
    · refine le_of_eq ?_
      field_simp
  have hash' : as ≤ h := by
    rcases hash with rfl | rfl
    · exact div_le_self hh.le hL1
    · exact div_le_self hh.le (one_le_pow₀ hL1)
  calc ∑ j ∈ range k, A * ej j ^ (-2 * ε) * as ^ (-3 : ℝ) * (P * aj j + Q * aj j ^ 4)
      ≤ ∑ j ∈ range k, A * es ^ (-2 * ε) * (P * (as ^ 2)⁻¹ + Q * as) * (L ^ ε / L) ^ (k - j) :=
        sum_le_sum hterm
    _ = A * es ^ (-2 * ε) * (P * (as ^ 2)⁻¹ + Q * as) * ∑ j ∈ range k, (L ^ ε / L) ^ (k - j) := by
        rw [mul_sum]
    _ ≤ A * es ^ (-2 * ε) * (P * (as ^ 2)⁻¹ + Q * as) * 1 :=
        mul_le_mul_of_nonneg_left (sum_range_pow_sub_le_one hy0 hy k) hC0
    _ ≤ A * es ^ (-2 * ε) * (P * (L ^ 4 / h ^ 2) + Q * h) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hinv hP)
          (mul_le_mul_of_nonneg_left hash' hQ)) (mul_nonneg hA hE)

/-- **The base of the far bound** (QED3.tex 31a47c5 l.18336–18337, `r_* > 31 L + 16`): for
`L ≥ 2` and `r > 31 L + 16`, `2 L³ ≤ e^{r (L - 1)}`. -/
theorem two_mul_pow_three_le_exp_mul_sub_one {L r : ℝ} (hL : 2 ≤ L) (hr : 31 * L + 16 < r) :
    2 * L ^ 3 ≤ Real.exp (r * (L - 1)) := by
  have hL0 : 0 < L := by linarith
  have hr0 : 0 < r := by linarith
  have hx : 31 * L ≤ r * (L - 1) := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ L - 1 by linarith) hr0.le]
  have hx0 : 0 ≤ r * (L - 1) / 3 := by linarith
  have h1 : r * (L - 1) / 3 ≤ Real.exp (r * (L - 1) / 3) := by
    linarith [Real.add_one_le_exp (r * (L - 1) / 3)]
  have h2 : Real.exp (r * (L - 1)) = Real.exp (r * (L - 1) / 3) ^ 3 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h3 : (r * (L - 1) / 3) ^ 3 ≤ Real.exp (r * (L - 1) / 3) ^ 3 :=
    pow_le_pow_left₀ hx0 h1 3
  have h4 : 2 * L ^ 3 ≤ (r * (L - 1) / 3) ^ 3 := by
    have h5 : 10 * L ≤ r * (L - 1) / 3 := by linarith
    calc 2 * L ^ 3 ≤ (10 * L) ^ 3 := by nlinarith [pow_pos hL0 3]
      _ ≤ (r * (L - 1) / 3) ^ 3 := pow_le_pow_left₀ (by linarith) h5 3
  rw [h2]
  linarith

/-- **S13, the sum of the far bounds over the levels** (QED3.tex 31a47c5 l.18326–18337 with
eq:interacting-free-log-constants l.18179, `B_wr = 16 e⁶ C_d M³ K_pol p_β e^{-r_*}`): for `L ≥ 2`,
`r > 31 L + 16` and `C ≥ 0`, `∑_{j < k} 2 e⁶ C (L^{k-j})³ e^{-r L^{k-j}} ≤ 16 e⁶ C e^{-r}`; each
term is at most `2 e⁶ C e^{-r} 2^{-(k-j)}` (`L^i - 1 ≥ i (L - 1)` and
`two_mul_pow_three_le_exp_mul_sub_one`). `2e⁶` is the print's own per-level constant (l.18330);
the printed `B_wr` carries `16 = 8·2`. -/
theorem sum_range_pow_mul_exp_neg_le {L r C : ℝ} (hL : 2 ≤ L) (hr : 31 * L + 16 < r)
    (hC : 0 ≤ C) (k : ℕ) :
    ∑ j ∈ range k, 2 * Real.exp 6 * C * (L ^ (k - j)) ^ 3 * Real.exp (-(r * L ^ (k - j))) ≤
      16 * Real.exp 6 * C * Real.exp (-r) := by
  have hL0 : 0 < L := by linarith
  have hr0 : 0 < r := by linarith
  have hbase := two_mul_pow_three_le_exp_mul_sub_one hL hr
  have hK : 0 ≤ 2 * Real.exp 6 * C * Real.exp (-r) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hC) (Real.exp_pos _).le
  have hterm : ∀ j ∈ range k,
      2 * Real.exp 6 * C * (L ^ (k - j)) ^ 3 * Real.exp (-(r * L ^ (k - j))) ≤
        2 * Real.exp 6 * C * Real.exp (-r) * (1 / 2) ^ (k - j) := by
    intro j _
    have hbern : 1 + ((k - j : ℕ) : ℝ) * (L - 1) ≤ L ^ (k - j) := by
      have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ L - 1 by linarith) (k - j)
      rwa [show (1 : ℝ) + (L - 1) = L by ring] at hb
    have h1 : (2 * L ^ 3) ^ (k - j) ≤ Real.exp (r * (L - 1)) ^ (k - j) :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hL0.le 3)) hbase _
    have h2 : Real.exp (r * (L - 1)) ^ (k - j) = Real.exp (r * (L - 1) * ((k - j : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h3 : Real.exp (r * (L - 1) * ((k - j : ℕ) : ℝ)) ≤ Real.exp (r * (L ^ (k - j) - 1)) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hbern hr0.le])
    have hB : (2 * L ^ 3) ^ (k - j) ≤ Real.exp (r * (L ^ (k - j) - 1)) := (h1.trans_eq h2).trans h3
    have hA : (L ^ (k - j)) ^ 3 = (2 * L ^ 3) ^ (k - j) * (1 / 2) ^ (k - j) := by
      rw [← mul_pow, show 2 * L ^ 3 * (1 / 2) = L ^ 3 by ring, pow_right_comm]
    have hkey : (L ^ (k - j)) ^ 3 * Real.exp (-(r * L ^ (k - j))) ≤
        Real.exp (-r) * (1 / 2) ^ (k - j) := by
      calc (L ^ (k - j)) ^ 3 * Real.exp (-(r * L ^ (k - j)))
          = (2 * L ^ 3) ^ (k - j) * ((1 / 2) ^ (k - j) * Real.exp (-(r * L ^ (k - j)))) := by
            rw [hA]
            ring
        _ ≤ Real.exp (r * (L ^ (k - j) - 1)) *
            ((1 / 2) ^ (k - j) * Real.exp (-(r * L ^ (k - j)))) :=
            mul_le_mul_of_nonneg_right hB (by positivity)
        _ = (1 / 2) ^ (k - j) * Real.exp (r * (L ^ (k - j) - 1) + -(r * L ^ (k - j))) := by
            rw [Real.exp_add]
            ring
        _ = Real.exp (-r) * (1 / 2) ^ (k - j) := by
            rw [show r * (L ^ (k - j) - 1) + -(r * L ^ (k - j)) = -r by ring]
            ring
    have hc : 0 ≤ 2 * Real.exp 6 * C :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hC
    calc 2 * Real.exp 6 * C * (L ^ (k - j)) ^ 3 * Real.exp (-(r * L ^ (k - j)))
        = 2 * Real.exp 6 * C * ((L ^ (k - j)) ^ 3 * Real.exp (-(r * L ^ (k - j)))) := by ring
      _ ≤ 2 * Real.exp 6 * C * (Real.exp (-r) * (1 / 2) ^ (k - j)) :=
          mul_le_mul_of_nonneg_left hkey hc
      _ = 2 * Real.exp 6 * C * Real.exp (-r) * (1 / 2) ^ (k - j) := by ring
  calc ∑ j ∈ range k, 2 * Real.exp 6 * C * (L ^ (k - j)) ^ 3 * Real.exp (-(r * L ^ (k - j)))
      ≤ ∑ j ∈ range k, 2 * Real.exp 6 * C * Real.exp (-r) * (1 / 2) ^ (k - j) := sum_le_sum hterm
    _ = 2 * Real.exp 6 * C * Real.exp (-r) * ∑ j ∈ range k, (1 / 2 : ℝ) ^ (k - j) := by
        rw [mul_sum]
    _ ≤ 2 * Real.exp 6 * C * Real.exp (-r) * 1 :=
        mul_le_mul_of_nonneg_left (sum_range_pow_sub_le_one (by norm_num) (by norm_num) k) hK
    _ ≤ 16 * Real.exp 6 * C * Real.exp (-r) := by
        have hK' : 0 ≤ Real.exp 6 * C * Real.exp (-r) :=
          mul_nonneg (mul_nonneg (Real.exp_pos _).le hC) (Real.exp_pos _).le
        nlinarith

end LevelArithmetic

end AbelianGauge
