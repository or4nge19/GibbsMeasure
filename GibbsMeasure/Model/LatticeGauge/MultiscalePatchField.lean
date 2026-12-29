/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePatch

/-!
# The local fields of the admissible patches

On the torus `(ℤ/n)^ι` with a separated multiscale geometry, an admissible patch `(j, c)`
(`IsAdmissiblePatch`: its cube has layers `j` and `j - 1`) carries a **local field**
(`exists_patchField`) with vanishing sums on every cell of its near blocks and near error

  `nearError j c λ ≤ K (L^{2j} nearCurl j c + L^{-j(d+2)} nearLine j c + patchFine j c)`,

`K = patchConst d L`: the local slice of level `j` (`exists_sum_block_eq_zero_and_nearError_le`),
refined on the near blocks outside `Ω j`, made of cells of layer `j - 1`
(`exists_sum_subBlock_eq_zero`), at the cost of the line sums of level `j - 1` between their
sub-blocks (`patchFineLine`, `patchFine`). Its weighted near error is at most
`L² L^{-2j} nearError` (`sum_ite_div_le_nearError`): the near blocks have scale at least
`L^{j-1}`. The layers jump by at most one along a bond (`layer_add_single_le`) for a separation
`ϱ ≥ 1`.
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [NeZero n] in
/-- **The layers jump by at most one along a bond** for a separation `ϱ ≥ 1`. -/
theorem layer_add_single_le (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : 1 ≤ ϱ) (x : ι → ZMod n) (μ : ι) :
    layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1 := by
  by_contra h
  push Not at h
  set m := layer k Ω (x + Pi.single μ 1) with hm
  have hmk : m ≤ k := layer_le k Ω _
  have hy : x + Pi.single μ 1 ∈ Ω (m - 1 + 1) := by
    rw [Nat.sub_add_cancel (by omega)]
    exact mem_of_le_layer hgeom.nested (by omega) le_rfl
  have hx : x ∉ Ω (m - 1) := not_mem_of_layer_lt (k := k) (by omega) (by omega)
  have h1 := hsep (m - 1) (by omega) (by omega) x hx _ hy
  have h2 : ((𝕋 : SimpleGraph (ι → ZMod n)).dist x (x + Pi.single μ 1) : ℝ) ≤ 1 := by
    exact_mod_cast dist_add_single_le_one x μ
  have h3 : (1 : ℝ) ≤ (L : ℝ) ^ (m - 1) := one_le_pow₀ (by exact_mod_cast hgeom.one_le)
  nlinarith

/-! ### The fine line sums -/

section Fine

variable (L Ω) in
/-- **The fine line sums of a patch of level `i + 1`**: the line sums of level `i` between the
sub-blocks of its near blocks outside `Ω (i + 1)`. -/
noncomputable def patchFineLine (A : ι → (ι → ZMod n) → E) (i : ℕ) (c : ι → ZMod n) : ℝ :=
  ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀ ∧
      (IsNearBlock L (i + 1) c c₀ ∧ c₀ ∉ Ω (i + 1))),
    ∑ μ, ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦
        blockCorner L i c' = c' ∧ blockCorner L (i + 1) c' = c₀),
      (if blockCorner L (i + 1) (c' + (L ^ i) • (Pi.single μ 1 : ι → ZMod n)) = c₀ then
        ‖blockLineSum L i A μ c'‖ ^ 2 else 0)

variable (L Ω) in
/-- **The fine term of a patch**: `0` at level `0`, `L^{-i(d+2)} patchFineLine i c` at level
`i + 1`. -/
noncomputable def patchFine (A : ι → (ι → ZMod n) → E) : ℕ → (ι → ZMod n) → ℝ
  | 0, _ => 0
  | i + 1, c => (((L ^ i : ℕ) : ℝ) ^ (Fintype.card ι + 2))⁻¹ * patchFineLine L Ω A i c

omit [InnerProductSpace ℝ E] in
theorem patchFineLine_nonneg (A : ι → (ι → ZMod n) → E) (i : ℕ) (c : ι → ZMod n) :
    0 ≤ patchFineLine L Ω A i c :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

omit [InnerProductSpace ℝ E] in
theorem patchFine_nonneg (A : ι → (ι → ZMod n) → E) (j : ℕ) (c : ι → ZMod n) :
    0 ≤ patchFine L Ω A j c := by
  rcases j with _ | i
  · exact le_rfl
  · exact mul_nonneg (by positivity) (patchFineLine_nonneg A i c)

end Fine

/-! ### The local field of a patch -/

section Field

/-- The constant of the local field of a patch:
`(2 + 8 d² L² 36^d) (2 + localConst d) + 8 d² L² 36^d`. -/
noncomputable def patchConst (d L : ℕ) : ℝ :=
  (2 + 8 * d ^ 2 * L ^ 2 * 36 ^ d) * (2 + localConst d) + 8 * d ^ 2 * L ^ 2 * 36 ^ d

theorem patchConst_nonneg (d L : ℕ) : 0 ≤ patchConst d L := by
  have := localConst_nonneg d
  unfold patchConst; positivity

omit [InnerProductSpace ℝ E] in
theorem nearCurl_nonneg (A : ι → (ι → ZMod n) → E) (j : ℕ) (c : ι → ZMod n) :
    0 ≤ nearCurl L j A c :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

omit [InnerProductSpace ℝ E] in
theorem nearLine_nonneg (A : ι → (ι → ZMod n) → E) (j : ℕ) (c : ι → ZMod n) :
    0 ≤ nearLine L j A c :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- The arithmetic of the local field of a patch. -/
theorem patchConst_arith {e e₀ X F a K : ℝ} (hX : 0 ≤ X) (hF : 0 ≤ F) (ha : 0 ≤ a)
    (hK : 0 ≤ K) (he : e ≤ 2 * e₀ + 2 * (a / 2 * (F + e₀))) (h₀ : e₀ ≤ (2 + K) * X) :
    e ≤ ((2 + a) * (2 + K) + a) * (X + F) := by
  have h1 := mul_le_mul_of_nonneg_left h₀ (by linarith : (0 : ℝ) ≤ 2 + a)
  nlinarith [mul_nonneg ha hX, mul_nonneg ha hF, mul_nonneg hK hF, mul_nonneg (mul_nonneg ha hK) hF]

/-- **The local field of an admissible patch** `(j, c)`: vanishing sums on every cell of the
near blocks, and `nearError j c λ ≤ K (L^{2j} nearCurl + L^{-j(d+2)} nearLine + patchFine)`,
`K = patchConst d L`. -/
theorem exists_patchField [FiniteDimensional ℝ E] (hgeom : IsMultiscaleGeometry L k Ω)
    (h3 : 3 * L ^ k < n) (A : ι → (ι → ZMod n) → E) {j : ℕ} (hj : j ≤ k) {c : ι → ZMod n}
    (hc : blockCorner L j c = c) (hadm : IsAdmissiblePatch L k Ω j c) :
    ∃ lam : (ι → ZMod n) → E,
      (∀ c₁, layerCorner L k Ω c₁ = c₁ → IsNearBlock L j c (blockCorner L j c₁) →
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c₁), lam x = 0) ∧
      nearError L j A c lam ≤ patchConst (Fintype.card ι) L *
        ((((L ^ j : ℕ) : ℝ) ^ 2 * nearCurl L j A c +
          (((L ^ j : ℕ) : ℝ) ^ (Fintype.card ι + 2))⁻¹ * nearLine L j A c) +
          patchFine L Ω A j c) := by
  classical
  have hL : 0 < L := hgeom.one_le
  have hLn : L ^ j ∣ n := (pow_dvd_pow L hj).trans hgeom.pow_dvd
  have hpow : L ^ j ≤ L ^ k := Nat.pow_le_pow_right hL hj
  have h3j : 3 * L ^ j < n := lt_of_le_of_lt (by omega) h3
  set d := Fintype.card ι with hd
  have hK0 : 0 ≤ localConst d := localConst_nonneg d
  set b : ℝ := ((L ^ j : ℕ) : ℝ) with hbdef
  have hb : 0 < b := by rw [hbdef]; exact_mod_cast pow_pos hL j
  have hnc := nearCurl_nonneg (L := L) A j c
  have hnl := nearLine_nonneg (L := L) A j c
  obtain ⟨lam0, hlam0, herr0⟩ := exists_sum_block_eq_zero_and_nearError_le hL hLn h3j hc A
  rw [← hd] at herr0
  have h9 : ((3 * L ^ j : ℕ) : ℝ) ^ 2 / 16 ≤ b ^ 2 := by
    rw [hbdef]; push_cast; nlinarith [sq_nonneg ((L : ℝ) ^ j)]
  set X := b ^ 2 * nearCurl L j A c + (b ^ (d + 2))⁻¹ * nearLine L j A c with hX
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact add_nonneg (mul_nonneg (sq_nonneg _) hnc)
      (mul_nonneg (inv_nonneg.2 (pow_nonneg hb.le _)) hnl)
  have herr0' : nearError L j A c lam0 ≤ (2 + localConst d) * X := by
    refine herr0.trans ?_
    rw [hX, mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h9 hnc)
      (by positivity)) ?_
    rw [div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) hnl)
  have hoff : ∀ x, IsNearBlock L j c (blockCorner L j x) →
      ∀ μ, (x μ - nearBase L j c μ).val < 4 * L ^ j := fun x hn μ ↦
    (val_sub_nearBase_lt_of_isNearBlock hgeom h3 hj hc hn μ).trans_le
      (by have := pow_pos hL j; omega)
  have hPC : (2 + localConst d) ≤ patchConst d L := by
    unfold patchConst
    have : (0 : ℝ) ≤ 8 * d ^ 2 * L ^ 2 * 36 ^ d := by positivity
    nlinarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ 2 + localConst d)]
  rcases j with _ | i
  · -- level `0`: the cells near `c` are single sites
    refine ⟨lam0, fun c₁ hc₁ hn ↦ ?_, ?_⟩
    · have hlay : layer k Ω c₁ = 0 := by
        have := (hadm c₁ (hoff c₁ hn)).1
        omega
      have hc1 : blockCorner L 0 c₁ = c₁ := by
        have : layerCorner L k Ω c₁ = blockCorner L 0 c₁ := by rw [layerCorner, hlay]
        rw [← this]; exact hc₁
      rw [filter_layerCorner_eq hgeom hc₁, hlay]
      exact hlam0 c₁ hc1 (by rwa [hc1] at hn)
    · simp only [patchFine, add_zero]
      exact herr0'.trans (mul_le_mul_of_nonneg_right hPC hX0)
  · -- level `i + 1`: the refinement on the near blocks outside `Ω (i + 1)`
    set R : (ι → ZMod n) → Prop := fun c₀ ↦ IsNearBlock L (i + 1) c c₀ ∧ c₀ ∉ Ω (i + 1)
      with hR
    obtain ⟨P, hP1, -, hP3, hPgrad⟩ := exists_sum_subBlock_eq_zero hL hLn A R lam0
      (fun c₀ hc₀ hRc ↦ hlam0 c₀ hc₀ hRc.1)
    rw [← hd] at hPgrad
    refine ⟨lam0 - P, fun c₁ hc₁ hn ↦ ?_, ?_⟩
    · have hl := hadm c₁ (hoff c₁ hn)
      set c₀ := blockCorner L (i + 1) c₁ with hc₀def
      have hc₀ : blockCorner L (i + 1) c₀ = c₀ := blockCorner_blockCorner hL _ c₁
      by_cases hin : c₀ ∈ Ω (i + 1)
      · have hc1in : c₁ ∈ Ω (i + 1) :=
          hgeom.block (i + 1) (by omega) hj c₀ c₁ (hc₀.trans hc₀def) hin
        have hlay : layer k Ω c₁ = i + 1 :=
          le_antisymm hl.1 ((mem_iff_le_layer hgeom.nested (by omega) hj).1 hc1in)
        have hcc : c₀ = c₁ := by
          have : layerCorner L k Ω c₁ = blockCorner L (i + 1) c₁ := by rw [layerCorner, hlay]
          rw [hc₀def, ← this, hc₁]
        rw [filter_layerCorner_eq hgeom hc₁, hlay]
        simp only [Pi.sub_apply, sum_sub_distrib]
        rw [← hcc, hlam0 c₀ hc₀ hn, hP3 c₀ hc₀, sub_zero]
      · have hc1out : c₁ ∉ Ω (i + 1) := fun h ↦
          hin (hgeom.block (i + 1) (by omega) hj c₁ c₀ (hc₀.trans hc₀def).symm h)
        have hlay : layer k Ω c₁ = i := by
          have : layer k Ω c₁ < i + 1 := by
            by_contra h
            push Not at h
            exact hc1out (mem_of_le_layer hgeom.nested (by omega) h)
          have := hl.2
          omega
        have hci : blockCorner L i c₁ = c₁ := by
          have : layerCorner L k Ω c₁ = blockCorner L i c₁ := by rw [layerCorner, hlay]
          rw [← this]; exact hc₁
        rw [filter_layerCorner_eq hgeom hc₁, hlay]
        exact hP1 c₁ hci ⟨hn, hin⟩
    · have hsplit : nearError L (i + 1) A c (lam0 - P) ≤ 2 * nearError L (i + 1) A c lam0 +
          2 * ∑ μ, ∑ x, ‖P (x + Pi.single μ 1) - P x‖ ^ 2 := by
        simp only [nearError, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ ?_
        have e : A μ x - ((lam0 - P) (x + Pi.single μ 1) - (lam0 - P) x) =
            (A μ x - (lam0 (x + Pi.single μ 1) - lam0 x)) + (P (x + Pi.single μ 1) - P x) := by
          simp only [Pi.sub_apply]; abel
        split_ifs
        · rw [e]; exact norm_add_sq_le_two_mul _ _
        · positivity
      have hblock : ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀ ∧
          R c₀), blockError L (i + 1) A c₀ lam0 ≤ nearError L (i + 1) A c lam0 := by
        refine le_trans ?_ (sum_blockError_le_nearError A c lam0)
        exact sum_le_sum_of_subset_of_nonneg (fun c₀ hc₀ ↦
          mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc₀).2.2.1⟩) fun _ _ _ ↦ blockError_nonneg ..
      set b' : ℝ := ((L ^ i : ℕ) : ℝ) with hb'def
      have hb' : 0 < b' := by rw [hb'def]; exact_mod_cast pow_pos hL i
      set a : ℝ := 8 * (d : ℝ) ^ 2 * (L : ℝ) ^ 2 * 36 ^ d with ha
      have ha0 : 0 ≤ a := by rw [ha]; positivity
      have hFL := patchFineLine_nonneg (L := L) (Ω := Ω) A i c
      have hBne : b' ^ (d + 2) ≠ 0 := pow_ne_zero _ hb'.ne'
      have hgrad : ∑ μ, ∑ x, ‖P (x + Pi.single μ 1) - P x‖ ^ 2 ≤
          a / 2 * ((b' ^ (d + 2))⁻¹ * patchFineLine L Ω A i c +
            nearError L (i + 1) A c lam0) := by
        calc ∑ μ, ∑ x, ‖P (x + Pi.single μ 1) - P x‖ ^ 2
            ≤ 4 * (d : ℝ) ^ 2 * (L : ℝ) ^ 2 * 36 ^ d / b' ^ (d + 2) *
              ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀ ∧ R c₀),
                (∑ μ, ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦
                    blockCorner L i c' = c' ∧ blockCorner L (i + 1) c' = c₀),
                    (if blockCorner L (i + 1) (c' + (L ^ i) • (Pi.single μ 1 : ι → ZMod n)) = c₀
                      then ‖blockLineSum L i A μ c'‖ ^ 2 else 0) +
                  b' ^ (d + 2) * blockError L (i + 1) A c₀ lam0) := hPgrad
          _ = a / 2 * ((b' ^ (d + 2))⁻¹ * patchFineLine L Ω A i c +
              ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀ ∧ R c₀),
                blockError L (i + 1) A c₀ lam0) := by
              rw [sum_add_distrib, ← mul_sum]
              simp only [patchFineLine, ha, hR]
              field_simp
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hblock) (by linarith)
      have hpf : patchFine L Ω A (i + 1) c = (b' ^ (d + 2))⁻¹ * patchFineLine L Ω A i c :=
        rfl
      rw [hpf]
      have hF0 : 0 ≤ (b' ^ (d + 2))⁻¹ * patchFineLine L Ω A i c :=
        mul_nonneg (inv_nonneg.2 (pow_nonneg hb'.le _)) hFL
      have herr := hsplit.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgrad
        (by norm_num : (0 : ℝ) ≤ 2)))
      have hpc : patchConst d L = (2 + a) * (2 + localConst d) + a := by
        simp only [patchConst, ha]
      rw [hpc]
      exact patchConst_arith hX0 hF0 ha0 hK0 herr herr0'

end Field

/-! ### The weighted error of a patch -/

omit [InnerProductSpace ℝ E] in
/-- **The weighted near error of an admissible patch**: the near blocks have scale at least
`L^{j-1}`, so `∑_{near bonds} ℓ(x)^{-2} ‖A - ∇ f‖² ≤ L² L^{-2j} nearError j c f`. -/
theorem sum_ite_div_le_nearError (hgeom : IsMultiscaleGeometry L k Ω) (h3 : 3 * L ^ k < n)
    {j : ℕ} (hj : j ≤ k) {c : ι → ZMod n} (hc : blockCorner L j c = c)
    (hadm : IsAdmissiblePatch L k Ω j c) (A : ι → (ι → ZMod n) → E) (f : (ι → ZMod n) → E) :
    ∑ μ, ∑ x, (if IsNearBlock L j c (blockCorner L j x) ∧
        IsNearBlock L j c (blockCorner L j (x + Pi.single μ 1)) then
          (layerScale L k Ω x ^ 2)⁻¹ * ‖A μ x - (f (x + Pi.single μ 1) - f x)‖ ^ 2 else 0) ≤
      (L : ℝ) ^ 2 * (((L ^ j : ℕ) : ℝ) ^ 2)⁻¹ * nearError L j A c f := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  rw [nearError, mul_sum]
  refine sum_le_sum fun μ _ ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  split_ifs with h
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hl := (hadm x fun ν ↦ (val_sub_nearBase_lt_of_isNearBlock hgeom h3 hj hc h.1 ν).trans_le
      (by have := pow_pos hL j; omega)).2
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hL x
    have hle : ((L ^ j : ℕ) : ℝ) ≤ L * layerScale L k Ω x := by
      rw [layerScale, Nat.cast_pow, ← pow_succ']
      exact pow_le_pow_right₀ hL1 hl
    have hb : (0 : ℝ) < ((L ^ j : ℕ) : ℝ) := by exact_mod_cast pow_pos hL j
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [mul_zero]

end LatticeGauge.Multiscale
