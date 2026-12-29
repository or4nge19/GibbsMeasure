/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.OneFormSliceDescent

/-!
# The refinement of a block sum to the sub-block sums

On the torus `(ℤ/n)^ι` with `L ^ (i + 1) ∣ n`, a block of side `b = L ^ (i + 1)` is the union of
the `L^d` sub-blocks of side `b' = L ^ i` with corners `subCorner L i c₀ j = c₀ + j b'`,
`j ∈ {0, …, L - 1}^d`. For a field `φ` with vanishing sum on the block of `c₀`:

* **the sub-block Poincaré inequality** (`sum_norm_sum_subBlock_sq_le`): the sub-block sums of `φ`
  are controlled by the line sums of level `i` between the sub-blocks and by the error of `φ` as a
  potential of the `1`-form `A` inside the block,
  `∑_{c' ⊆ c₀} ‖∑_{B_i(c')} φ‖² ≤ d L² (∑_{μ, c', c' + b' e μ ⊆ c₀} ‖Q_i A (c', μ)‖² +
  b'^{d+2} ∑_{bonds of B_{i+1}(c₀)} ‖A - ∇ φ‖²)`: the coarse box Poincaré inequality on the
  grid `{0, …, L - 1}^d` of sub-blocks, the coarse differences of the sub-block sums being the line
  sums of the gradient (`sum_block_add_sub_sum_block_eq`);
* **the refinement** (`exists_sum_subBlock_eq_zero`): on a family `R` of blocks of side `b` with
  vanishing sums, a corrector `P` (the profiles of the sub-blocks, `profileCorrector`) gives
  `φ - P` vanishing sums on all their sub-blocks, does not change any other sub-block sum nor any
  block sum, and has gradient energy at most `4 d² L² 36^d b'^{-d-2}` times the right side above.

This is the step from a local potential of level `i + 1` to one with vanishing sums on the cells of
level `i`, at the interface of two layers in the slice of the multiscale `1`-form coercivity of
T. Bałaban, CMP 99 (1985), 389, Thm 3.3 (flat).
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Multiscale

variable {n : ℕ} [NeZero n]

/-! ### The sub-blocks of a block -/

section SubCorner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The corner of the sub-block** of side `L ^ i` with offsets `j L^i` from `c₀`. -/
def subCorner (L i : ℕ) (c₀ : ι → ZMod n) (j : ι → Fin L) : ι → ZMod n :=
  fun μ ↦ c₀ μ + (((j μ : ℕ) * L ^ i : ℕ) : ZMod n)

omit [Fintype ι] [DecidableEq ι] in
theorem mul_pow_lt_of_dvd {L i : ℕ} (hL : 0 < L) (hLn : L ^ (i + 1) ∣ n) (t : Fin L) :
    (t : ℕ) * L ^ i < L ^ (i + 1) ∧ (t : ℕ) * L ^ i < n := by
  have hb := pow_pos hL i
  have h1 : (t : ℕ) * L ^ i < L ^ (i + 1) := by
    rw [pow_succ']
    have := t.2
    nlinarith
  exact ⟨h1, h1.trans_le (Nat.le_of_dvd (NeZero.pos n) hLn)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem blockCorner_subCorner {L i : ℕ} (hLn : L ^ (i + 1) ∣ n) {c₀ : ι → ZMod n}
    (hc₀ : blockCorner L (i + 1) c₀ = c₀) (j : ι → Fin L) :
    blockCorner L i (subCorner L i c₀ j) = subCorner L i c₀ j := by
  have hLn' : L ^ i ∣ n := (pow_dvd_pow L (Nat.le_succ i)).trans hLn
  funext μ
  rw [blockCorner_apply_eq_lineCorner]
  have h1 : L ^ (i + 1) ∣ (c₀ μ).val := dvd_val_of_lineCorner_eq (congrFun hc₀ μ)
  have h2 : L ^ i ∣ (c₀ μ).val := (pow_dvd_pow L (Nat.le_succ i)).trans h1
  exact lineCorner_eq_self_of_dvd (dvd_val_add hLn' h2 (dvd_val_natCast hLn' (dvd_mul_left _ _)))

omit [Fintype ι] [DecidableEq ι] in
theorem blockCorner_succ_subCorner {L i : ℕ} (hL : 0 < L) (hLn : L ^ (i + 1) ∣ n)
    {c₀ : ι → ZMod n} (hc₀ : blockCorner L (i + 1) c₀ = c₀) (j : ι → Fin L) :
    blockCorner L (i + 1) (subCorner L i c₀ j) = c₀ := by
  funext μ
  rw [blockCorner_apply_eq_lineCorner]
  change lineCorner (L ^ (i + 1)) (c₀ μ + (((j μ : ℕ) * L ^ i : ℕ) : ZMod n)) = c₀ μ
  rw [add_comm (c₀ μ), lineCorner_add_of_dvd hLn (dvd_val_of_lineCorner_eq (congrFun hc₀ μ))]
  obtain ⟨hlt, hltn⟩ := mul_pow_lt_of_dvd hL hLn (j μ)
  have h0 : lineCorner (L ^ (i + 1)) ((((j μ : ℕ) * L ^ i : ℕ) : ZMod n)) = 0 := by
    simp only [lineCorner]
    rw [ZMod.val_natCast_of_lt hltn, Nat.div_eq_of_lt hlt, zero_mul, Nat.cast_zero]
  rw [h0, zero_add]

omit [Fintype ι] [DecidableEq ι] in
theorem subCorner_injective {L i : ℕ} (hL : 0 < L) (hLn : L ^ (i + 1) ∣ n) (c₀ : ι → ZMod n) :
    Injective (subCorner L i c₀) := by
  intro j j' h
  funext μ
  have h1 := congrFun h μ
  simp only [subCorner, add_right_inj] at h1
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_natCast_of_lt (mul_pow_lt_of_dvd hL hLn _).2,
    ZMod.val_natCast_of_lt (mul_pow_lt_of_dvd hL hLn _).2] at h2
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hL i) h2)

omit [Fintype ι] [NeZero n] in
theorem subCorner_update {L i : ℕ} (c₀ : ι → ZMod n) (j : ι → Fin L) {μ : ι}
    (h : (j μ : ℕ) + 1 < L) :
    subCorner L i c₀ (update j μ ⟨j μ + 1, h⟩) =
      subCorner L i c₀ j + (L ^ i) • (Pi.single μ 1 : ι → ZMod n) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    have e : ((L ^ i) • (Pi.single ν 1 : ι → ZMod n)) ν = ((L ^ i : ℕ) : ZMod n) := by
      rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one]
    rw [Pi.add_apply, e]
    simp only [subCorner, update_self]
    push_cast
    ring
  · simp [subCorner, hν]

omit [Fintype ι] [DecidableEq ι] in
/-- **Every sub-corner is a `subCorner`.** -/
theorem exists_subCorner_eq {L i : ℕ} (hL : 0 < L) (hLn : L ^ (i + 1) ∣ n)
    {c₀ c' : ι → ZMod n} (hc₀ : blockCorner L (i + 1) c₀ = c₀) (hc' : blockCorner L i c' = c')
    (h : blockCorner L (i + 1) c' = c₀) : ∃ j, subCorner L i c₀ j = c' := by
  have hb := pow_pos hL i
  have hLn' : L ^ i ∣ n := (pow_dvd_pow L (Nat.le_succ i)).trans hLn
  have hval : ∀ μ, (c' μ - c₀ μ).val = (c' μ).val % L ^ (i + 1) := by
    intro μ
    have hc0v : (c₀ μ).val = (c' μ).val / L ^ (i + 1) * L ^ (i + 1) := by
      rw [← h]; exact val_blockCorner L (i + 1) c' μ
    rw [ZMod.val_sub (by rw [hc0v]; exact Nat.div_mul_le_self _ _), hc0v]
    exact Nat.sub_eq_of_eq_add (Nat.mod_add_div' (c' μ).val (L ^ (i + 1))).symm
  have hdvd : ∀ μ, L ^ i ∣ (c' μ - c₀ μ).val := fun μ ↦ by
    have h1 : L ^ (i + 1) ∣ (c₀ μ).val := dvd_val_of_lineCorner_eq (congrFun hc₀ μ)
    rw [sub_eq_add_neg]
    exact dvd_val_add hLn' (dvd_val_of_lineCorner_eq (congrFun hc' μ))
      (dvd_val_neg hLn' ((pow_dvd_pow L (Nat.le_succ i)).trans h1))
  have hlt : ∀ μ, (c' μ - c₀ μ).val / L ^ i < L := fun μ ↦ by
    rw [Nat.div_lt_iff_lt_mul hb, hval, ← pow_succ']
    exact Nat.mod_lt _ (pow_pos hL _)
  refine ⟨fun μ ↦ ⟨(c' μ - c₀ μ).val / L ^ i, hlt μ⟩, funext fun μ ↦ ?_⟩
  simp only [subCorner]
  rw [Nat.div_mul_cancel (hdvd μ), ZMod.natCast_zmod_val, add_sub_cancel]

/-- **Sums over the sub-corners of a block are sums over the grid** `{0, …, L - 1}^d`. -/
theorem sum_subCorner_eq {M : Type*} [AddCommMonoid M] {L i : ℕ} (hL : 0 < L)
    (hLn : L ^ (i + 1) ∣ n) {c₀ : ι → ZMod n} (hc₀ : blockCorner L (i + 1) c₀ = c₀)
    (F : (ι → ZMod n) → M) :
    ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦
        blockCorner L i c' = c' ∧ blockCorner L (i + 1) c' = c₀), F c' =
      ∑ j : ι → Fin L, F (subCorner L i c₀ j) := by
  refine (sum_nbij (subCorner L i c₀) (fun j _ ↦ ?_)
    (fun j _ j' _ h ↦ subCorner_injective hL hLn c₀ h) (fun c' hc' ↦ ?_) (fun j _ ↦ rfl)).symm
  · exact mem_filter.2 ⟨mem_univ _, blockCorner_subCorner hLn hc₀ j,
      blockCorner_succ_subCorner hL hLn hc₀ j⟩
  · have hc'' := mem_filter.1 (mem_coe.1 hc')
    obtain ⟨j, hj⟩ := exists_subCorner_eq hL hLn hc₀ hc''.2.1 hc''.2.2
    exact ⟨j, mem_coe.2 (mem_univ _), hj⟩

end SubCorner

/-! ### The sub-block Poincaré inequality -/

section SubBlock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- **The sub-block Poincaré inequality**: if `∑_{B_{i+1}(c₀)} φ = 0`, the sub-block sums of `φ`
satisfy `∑_{c' ⊆ c₀} ‖∑_{B_i(c')} φ‖² ≤ d L² (∑_{μ, c', c' + b' e μ ⊆ c₀} ‖Q_i A (c', μ)‖² +
b'^{d+2} blockError L (i + 1) A c₀ φ)`, `b' = L ^ i`. -/
theorem sum_norm_sum_subBlock_sq_le {L i : ℕ} (hL : 0 < L) (hLn : L ^ (i + 1) ∣ n)
    (A : ι → (ι → ZMod n) → E) (φ : (ι → ZMod n) → E) {c₀ : ι → ZMod n}
    (hc₀ : blockCorner L (i + 1) c₀ = c₀)
    (hφ : ∑ x ∈ univ.filter (fun x ↦ blockCorner L (i + 1) x = c₀), φ x = 0) :
    ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦
        blockCorner L i c' = c' ∧ blockCorner L (i + 1) c' = c₀),
        ‖∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = c'), φ x‖ ^ 2 ≤
      Fintype.card ι * (L : ℝ) ^ 2 * (∑ μ, ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦
          blockCorner L i c' = c' ∧ blockCorner L (i + 1) c' = c₀),
          (if blockCorner L (i + 1) (c' + (L ^ i) • (Pi.single μ 1 : ι → ZMod n)) = c₀ then
            ‖blockLineSum L i A μ c'‖ ^ 2 else 0) +
        ((L ^ i : ℕ) : ℝ) ^ (Fintype.card ι + 2) * blockError L (i + 1) A c₀ φ) := by
  have : NeZero L := ⟨hL.ne'⟩
  have hb0 := pow_pos hL i
  set b : ℝ := ((L ^ i : ℕ) : ℝ) with hbdef
  have hb : 0 < b := by rw [hbdef]; exact_mod_cast hb0
  set d := Fintype.card ι with hd
  have hLn' : L ^ i ∣ n := (pow_dvd_pow L (Nat.le_succ i)).trans hLn
  set sc := subCorner L i c₀ with hsc
  have hinj := subCorner_injective (ι := ι) hL hLn c₀
  have hscc : ∀ j, blockCorner L i (sc j) = sc j := blockCorner_subCorner hLn hc₀
  have hscs : ∀ j, blockCorner L (i + 1) (sc j) = c₀ := blockCorner_succ_subCorner hL hLn hc₀
  set G : (ι → Fin L) → E := fun j ↦
    ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = sc j), φ x with hG
  have hGsum : ∑ j, G j = 0 := by
    rw [← hφ, sum_filter_blockCorner_succ_eq hL i c₀, sum_subCorner_eq hL hLn hc₀]
  rw [sum_subCorner_eq hL hLn hc₀ (fun c' ↦
    ‖∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = c'), φ x‖ ^ 2)]
  -- the error of `φ` along `μ` inside the block
  set D : ι → (ι → ZMod n) → E := fun μ z ↦ A μ z - (φ (z + Pi.single μ 1) - φ z) with hD
  set H : ι → (ι → ZMod n) → ℝ := fun μ z ↦ if blockCorner L (i + 1) z = c₀ ∧
    blockCorner L (i + 1) (z + Pi.single μ 1) = c₀ then ‖D μ z‖ ^ 2 else 0 with hH
  have hH0 : ∀ μ z, 0 ≤ H μ z := fun μ z ↦ by simp only [hH]; split_ifs <;> positivity
  have hEφ : blockError L (i + 1) A c₀ φ = ∑ μ, ∑ z, H μ z := rfl
  have hcard : ∀ j, ((univ.filter fun x ↦ blockCorner L i x = sc j).card : ℝ) = b ^ d := by
    intro j
    have h := card_filter_blockCorner_eq (ι := ι) hL hLn' (sc j)
    rw [hscc j] at h
    rw [h, hbdef]; push_cast; rfl
  have hdisj : ∀ (K : (ι → ZMod n) → ℝ), (∀ x, 0 ≤ K x) →
      ∑ j, ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = sc j), K x ≤ ∑ x, K x := by
    intro K hK
    rw [← sum_biUnion (s := univ) (t := fun j ↦ univ.filter fun x ↦ blockCorner L i x = sc j)]
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ hK x
    · intro j _ j' _ hjj'
      simp only [Function.onFun]
      rw [disjoint_left]
      intro x hx hx'
      exact hjj' (hinj ((mem_filter.1 hx).2.symm.trans (mem_filter.1 hx').2))
  have henergy : ∀ μ, boxEnergy μ G ≤ 2 * ∑ j : ι → Fin L,
      (if blockCorner L (i + 1) (sc j + (L ^ i) • (Pi.single μ 1 : ι → ZMod n)) = c₀ then
        ‖blockLineSum L i A μ (sc j)‖ ^ 2 else 0) + 2 * b ^ (d + 2) * ∑ z, H μ z := by
    intro μ
    have hcs : ∀ j, ‖∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = sc j),
        ∑ t ∈ range (L ^ i), D μ (x + t • Pi.single μ 1)‖ ^ 2 ≤ b ^ (d + 1) *
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = sc j),
          ∑ t ∈ range (L ^ i), ‖D μ (x + t • Pi.single μ 1)‖ ^ 2 := fun j ↦ by
      calc _ ≤ (∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = sc j),
            ‖∑ t ∈ range (L ^ i), D μ (x + t • Pi.single μ 1)‖) ^ 2 := by
            gcongr; exact norm_sum_le _ _
        _ ≤ b ^ d * ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = sc j),
            ‖∑ t ∈ range (L ^ i), D μ (x + t • Pi.single μ 1)‖ ^ 2 := by
            rw [← hcard j]; exact sq_sum_le_card_mul_sum_sq
        _ ≤ b ^ d * ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = sc j),
            b * ∑ t ∈ range (L ^ i), ‖D μ (x + t • Pi.single μ 1)‖ ^ 2 := by
            gcongr with x
            calc _ ≤ (∑ t ∈ range (L ^ i), ‖D μ (x + t • Pi.single μ 1)‖) ^ 2 := by
                  gcongr; exact norm_sum_le _ _
              _ ≤ _ := by
                  have := sq_sum_le_card_mul_sum_sq (s := range (L ^ i))
                    (f := fun t ↦ ‖D μ (x + t • Pi.single μ 1)‖)
                  rwa [card_range] at this
        _ = _ := by rw [← mul_sum, ← mul_assoc, ← pow_succ]
    have hbond : ∀ j, (j μ : ℕ) + 1 < L →
        ∀ x ∈ univ.filter (fun x ↦ blockCorner L i x = sc j),
        ∀ t ∈ range (L ^ i), ‖D μ (x + t • Pi.single μ 1)‖ ^ 2 =
          H μ (x + t • Pi.single μ 1) := by
      intro j hj x hx t ht
      have hxj := (mem_filter.1 hx).2
      have hupd := subCorner_update (L := L) (i := i) c₀ j hj
      have hside : ∀ s ≤ L ^ i, blockCorner L (i + 1) (x + s • Pi.single μ 1) = c₀ :=
        fun s hs ↦ by
          rw [← blockCorner_succ_blockCorner hL]
          rcases blockCorner_add_nsmul_single hL hLn' x μ hs with h | h
          · rw [h, hxj]; exact hscs j
          · rw [h, hxj, ← hupd]; exact hscs _
      have he : x + t • Pi.single μ 1 + Pi.single μ 1 = x + (t + 1) • Pi.single μ 1 := by
        rw [succ_nsmul, add_assoc]
      have h2 : blockCorner L (i + 1) (x + t • Pi.single μ 1 + Pi.single μ 1) = c₀ := by
        rw [he]; exact hside (t + 1) (mem_range.1 ht)
      simp only [hH]
      rw [ite_eq_left ⟨hside t (mem_range.1 ht).le, h2⟩]
    have hmult : ∑ j, (if (j μ : ℕ) + 1 < L then ∑ x ∈ univ.filter
        (fun x ↦ blockCorner L i x = sc j), ∑ t ∈ range (L ^ i),
          ‖D μ (x + t • Pi.single μ 1)‖ ^ 2 else 0) ≤ b * ∑ z, H μ z := by
      calc _ ≤ ∑ j, ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = sc j),
            ∑ t ∈ range (L ^ i), H μ (x + t • Pi.single μ 1) := by
            refine sum_le_sum fun j _ ↦ ?_
            split_ifs with hj
            · exact le_of_eq (sum_congr rfl fun x hx ↦ sum_congr rfl fun t ht ↦
                hbond j hj x hx t ht)
            · exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hH0 _ _
        _ = ∑ t ∈ range (L ^ i), ∑ j, ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = sc j),
            H μ (x + t • Pi.single μ 1) := by
            rw [sum_comm]; refine sum_congr rfl fun j _ ↦ ?_; rw [sum_comm]
        _ ≤ ∑ t ∈ range (L ^ i), ∑ x, H μ (x + t • Pi.single μ 1) :=
            sum_le_sum fun t _ ↦ hdisj _ fun x ↦ hH0 _ _
        _ = ∑ _t ∈ range (L ^ i), ∑ z, H μ z := sum_congr rfl fun t _ ↦
            Fintype.sum_equiv (Equiv.addRight _) _ _ fun x ↦ rfl
        _ = b * ∑ z, H μ z := by rw [sum_const, card_range, nsmul_eq_mul]
    have hline : ∑ j, (if (j μ : ℕ) + 1 < L then ‖blockLineSum L i A μ (sc j)‖ ^ 2 else 0) ≤
        ∑ j : ι → Fin L,
          (if blockCorner L (i + 1) (sc j + (L ^ i) • (Pi.single μ 1 : ι → ZMod n)) = c₀ then
            ‖blockLineSum L i A μ (sc j)‖ ^ 2 else 0) := by
      refine sum_le_sum fun j _ ↦ ?_
      by_cases hj : (j μ : ℕ) + 1 < L
      · rw [ite_eq_left hj, ite_eq_left (by rw [← subCorner_update c₀ j hj]; exact hscs _)]
      · rw [ite_eq_right hj]; split_ifs <;> positivity
    have hstep : ∀ j, (if h : (j μ : ℕ) + 1 < L then
        ‖G (update j μ ⟨j μ + 1, h⟩) - G j‖ ^ 2 else 0) ≤
        2 * (if (j μ : ℕ) + 1 < L then ‖blockLineSum L i A μ (sc j)‖ ^ 2 else 0) +
        2 * (b ^ (d + 1) * (if (j μ : ℕ) + 1 < L then ∑ x ∈ univ.filter
          (fun x ↦ blockCorner L i x = sc j), ∑ t ∈ range (L ^ i),
            ‖D μ (x + t • Pi.single μ 1)‖ ^ 2 else 0)) := fun j ↦ by
      by_cases hj : (j μ : ℕ) + 1 < L
      · rw [dite_eq_left_of_eq_true (eq_true hj), ite_eq_left hj, ite_eq_left hj]
        have hdiff := sum_block_add_sub_sum_block_eq hL hLn' A φ μ (sc j)
        have hG' : G (update j μ ⟨j μ + 1, hj⟩) - G j = blockLineSum L i A μ (sc j) -
            ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = sc j),
              ∑ t ∈ range (L ^ i), D μ (x + t • Pi.single μ 1) := by
          simp only [G, hD]
          rw [show sc (update j μ ⟨j μ + 1, hj⟩) = sc j + (L ^ i) • (Pi.single μ 1 : ι → ZMod n)
            from subCorner_update c₀ j hj]
          exact hdiff
        rw [hG', sub_eq_add_neg]
        refine (norm_add_sq_le_two_mul _ _).trans ?_
        rw [norm_neg]
        gcongr
        exact hcs j
      · rw [dite_eq_right_of_eq_false (eq_false hj), ite_eq_right hj, ite_eq_right hj]
        simp
    rw [boxEnergy]
    calc ∑ j, (if h : (j μ : ℕ) + 1 < L then
          ‖G (update j μ ⟨j μ + 1, h⟩) - G j‖ ^ 2 else 0)
        ≤ ∑ j, (2 * (if (j μ : ℕ) + 1 < L then ‖blockLineSum L i A μ (sc j)‖ ^ 2 else 0) +
          2 * (b ^ (d + 1) * (if (j μ : ℕ) + 1 < L then ∑ x ∈ univ.filter
            (fun x ↦ blockCorner L i x = sc j), ∑ t ∈ range (L ^ i),
              ‖D μ (x + t • Pi.single μ 1)‖ ^ 2 else 0))) := sum_le_sum fun j _ ↦ hstep j
      _ = 2 * ∑ j, (if (j μ : ℕ) + 1 < L then ‖blockLineSum L i A μ (sc j)‖ ^ 2 else 0) +
          2 * b ^ (d + 1) * ∑ j, (if (j μ : ℕ) + 1 < L then ∑ x ∈ univ.filter
            (fun x ↦ blockCorner L i x = sc j), ∑ t ∈ range (L ^ i),
              ‖D μ (x + t • Pi.single μ 1)‖ ^ 2 else 0) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, mul_assoc]
      _ ≤ _ := by
          have hbd : 0 ≤ 2 * b ^ (d + 1) := by positivity
          calc _ ≤ 2 * ∑ j : ι → Fin L, (if blockCorner L (i + 1)
                  (sc j + (L ^ i) • (Pi.single μ 1 : ι → ZMod n)) = c₀ then
                    ‖blockLineSum L i A μ (sc j)‖ ^ 2 else 0) +
                2 * b ^ (d + 1) * (b * ∑ z, H μ z) := by gcongr
            _ = _ := by ring
  have hbox := sum_norm_sub_mean_sq_le_boxEnergy G
  rw [hGsum, smul_zero] at hbox
  simp only [sub_zero] at hbox
  have hQ : ∀ μ, ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦
      blockCorner L i c' = c' ∧ blockCorner L (i + 1) c' = c₀),
      (if blockCorner L (i + 1) (c' + (L ^ i) • (Pi.single μ 1 : ι → ZMod n)) = c₀ then
        ‖blockLineSum L i A μ c'‖ ^ 2 else 0) = ∑ j : ι → Fin L,
      (if blockCorner L (i + 1) (sc j + (L ^ i) • (Pi.single μ 1 : ι → ZMod n)) = c₀ then
        ‖blockLineSum L i A μ (sc j)‖ ^ 2 else 0) := fun μ ↦
    sum_subCorner_eq hL hLn hc₀ (fun c' ↦
      if blockCorner L (i + 1) (c' + (L ^ i) • (Pi.single μ 1 : ι → ZMod n)) = c₀ then
        ‖blockLineSum L i A μ c'‖ ^ 2 else 0)
  simp only [hQ, hEφ]
  refine hbox.trans ?_
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  calc (Fintype.card ι : ℝ) / 2 * (L : ℝ) ^ 2 * ∑ μ, boxEnergy μ G
      ≤ (d : ℝ) / 2 * (L : ℝ) ^ 2 * ∑ μ, (2 * ∑ j : ι → Fin L,
          (if blockCorner L (i + 1) (sc j + (L ^ i) • (Pi.single μ 1 : ι → ZMod n)) = c₀ then
            ‖blockLineSum L i A μ (sc j)‖ ^ 2 else 0) + 2 * b ^ (d + 2) * ∑ z, H μ z) := by
        rw [hd]; gcongr with μ; exact henergy μ
    _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        ring

end SubBlock

/-! ### The refinement -/

section Refine

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- **The gradient energy of the profile corrector**:
`∑_{μ, x} ‖∇_μ P‖² ≤ d · 4 · 36^d b^{-d-2} ∑ ‖r‖²`, `b = L ^ k`, for `r` vanishing off the
corners. -/
theorem sum_sum_norm_profileCorrector_add_single_sub_sq_le {L k : ℕ} (hL : 0 < L)
    (hLn : L ^ k ∣ n) {r : (ι → ZMod n) → E} (hr : ∀ c, blockCorner L k c ≠ c → r c = 0) :
    ∑ μ, ∑ x, ‖profileCorrector L k r (x + Pi.single μ 1) - profileCorrector L k r x‖ ^ 2 ≤
      Fintype.card ι * (4 * 36 ^ Fintype.card ι / ((L ^ k : ℕ) : ℝ) ^ (Fintype.card ι + 2)) *
        ∑ x, ‖r x‖ ^ 2 := by
  set b : ℝ := ((L ^ k : ℕ) : ℝ) with hbdef
  set d := Fintype.card ι with hd
  have hβ1 : 1 ≤ b := by rw [hbdef]; exact_mod_cast Nat.one_le_pow _ _ hL
  have hμ : ∀ μ : ι, ∑ x, ‖profileCorrector L k r (x + Pi.single μ 1) -
      profileCorrector L k r x‖ ^ 2 ≤ 4 * 36 ^ d / b ^ (d + 2) * ∑ x, ‖r x‖ ^ 2 := by
    intro μ
    obtain ⟨d', hd'⟩ : ∃ d', Fintype.card ι = d' + 1 :=
      ⟨Fintype.card ι - 1, by have := Fintype.card_pos_iff.2 ⟨μ⟩; omega⟩
    have hdd : d = d' + 1 := hd.trans hd'
    have hC := sum_norm_profileCorrector_add_single_sub_sq_le hL hLn hr μ
    rw [hd', show d' + 1 - 1 = d' from rfl, ← hbdef] at hC
    have hK := profileConstant_le hβ1 d'
    refine hC.trans ?_
    rw [hdd]
    calc 2 * (((b * (b + 1) * (b + 2) / 6) ^ (d' + 1))⁻¹) ^ 2 *
          (b ^ 2 * (b + 1) * (b ^ 5) ^ d') * ∑ x, ‖r x‖ ^ 2
        = 2 * ((((b * (b + 1) * (b + 2) / 6) ^ (d' + 1))⁻¹) ^ 2 *
          (b ^ 2 * (b + 1) * (b ^ 5) ^ d')) * ∑ x, ‖r x‖ ^ 2 := by ring
      _ ≤ 2 * (2 * 36 ^ (d' + 1) / b ^ (d' + 3)) * ∑ x, ‖r x‖ ^ 2 := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ _μ : ι, 4 * 36 ^ d / b ^ (d + 2) * ∑ x, ‖r x‖ ^ 2 := sum_le_sum fun μ _ ↦ hμ μ
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- **The refinement of the block sums to the sub-block sums**: on a family `R` of blocks of side
`L ^ (i + 1)` on which `φ` has vanishing sums, there is a corrector `P` (`profileCorrector` of the
sub-block sums) such that `φ - P` has vanishing sums on all their sub-blocks of side `b' = L ^ i`,
`P` has vanishing sums on every other sub-block and on every block of side `L ^ (i + 1)`, and
`∑ ‖∇ P‖² ≤ 4 d² L² 36^d b'^{-d-2} ∑_{c₀ ∈ R} (∑_{μ, c' ⊆ c₀} ‖Q_i A (c', μ)‖² +
b'^{d+2} blockError L (i + 1) A c₀ φ)` (`sum_norm_sum_subBlock_sq_le`). -/
theorem exists_sum_subBlock_eq_zero {L i : ℕ} (hL : 0 < L) (hLn : L ^ (i + 1) ∣ n)
    (A : ι → (ι → ZMod n) → E) (R : (ι → ZMod n) → Prop) [DecidablePred R]
    (φ : (ι → ZMod n) → E)
    (hφ : ∀ c₀, blockCorner L (i + 1) c₀ = c₀ → R c₀ →
      ∑ x ∈ univ.filter (fun x ↦ blockCorner L (i + 1) x = c₀), φ x = 0) :
    ∃ P : (ι → ZMod n) → E,
      (∀ c', blockCorner L i c' = c' → R (blockCorner L (i + 1) c') →
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = c'), (φ x - P x) = 0) ∧
      (∀ c', blockCorner L i c' = c' → ¬ R (blockCorner L (i + 1) c') →
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = c'), P x = 0) ∧
      (∀ c₀, blockCorner L (i + 1) c₀ = c₀ →
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L (i + 1) x = c₀), P x = 0) ∧
      ∑ μ, ∑ x, ‖P (x + Pi.single μ 1) - P x‖ ^ 2 ≤
        4 * (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 2 * 36 ^ Fintype.card ι /
            ((L ^ i : ℕ) : ℝ) ^ (Fintype.card ι + 2) *
          ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀ ∧ R c₀),
            (∑ μ, ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦
                blockCorner L i c' = c' ∧ blockCorner L (i + 1) c' = c₀),
                (if blockCorner L (i + 1) (c' + (L ^ i) • (Pi.single μ 1 : ι → ZMod n)) = c₀
                  then ‖blockLineSum L i A μ c'‖ ^ 2 else 0) +
              ((L ^ i : ℕ) : ℝ) ^ (Fintype.card ι + 2) * blockError L (i + 1) A c₀ φ) := by
  have hLn' : L ^ i ∣ n := (pow_dvd_pow L (Nat.le_succ i)).trans hLn
  set g : (ι → ZMod n) → E := fun c' ↦
    ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = c'), φ x with hg
  set r : (ι → ZMod n) → E := fun c' ↦
    if blockCorner L i c' = c' ∧ R (blockCorner L (i + 1) c') then g c' else 0 with hr
  have hr0 : ∀ c, blockCorner L i c ≠ c → r c = 0 := fun c hc ↦
    ite_eq_right fun h ↦ hc h.1
  have hPsum : ∀ c', blockCorner L i c' = c' →
      ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = c'), profileCorrector L i r x = r c' :=
    fun c' hc' ↦ sum_blockCorner_profileCorrector hL hLn' hr0 hc'
  refine ⟨profileCorrector L i r, fun c' hc' hR ↦ ?_, fun c' hc' hR ↦ ?_, fun c₀ hc₀ ↦ ?_, ?_⟩
  · rw [sum_sub_distrib, hPsum c' hc']
    have : r c' = g c' := ite_eq_left ⟨hc', hR⟩
    rw [this, sub_self]
  · rw [hPsum c' hc']
    exact ite_eq_right fun h ↦ hR h.2
  · rw [sum_filter_blockCorner_succ_eq hL i c₀]
    rw [sum_congr rfl fun c' hc' ↦ hPsum c' (mem_filter.1 hc').2.1]
    by_cases hRc : R c₀
    · have e : ∀ c' ∈ univ.filter (fun c' : ι → ZMod n ↦
          blockCorner L i c' = c' ∧ blockCorner L (i + 1) c' = c₀), r c' = g c' := by
        intro c' hc'
        have h' := (mem_filter.1 hc').2
        exact ite_eq_left ⟨h'.1, by rw [h'.2]; exact hRc⟩
      rw [sum_congr rfl e]
      have := hφ c₀ hc₀ hRc
      rwa [sum_filter_blockCorner_succ_eq hL i c₀] at this
    · refine sum_eq_zero fun c' hc' ↦ ite_eq_right fun h ↦ hRc ?_
      rw [← (mem_filter.1 hc').2.2]
      exact h.2
  have hrsum : ∑ x, ‖r x‖ ^ 2 = ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦
      blockCorner L (i + 1) c₀ = c₀ ∧ R c₀), ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦
        blockCorner L i c' = c' ∧ blockCorner L (i + 1) c' = c₀), ‖g c'‖ ^ 2 := by
    have h1 : ∑ x, ‖r x‖ ^ 2 = ∑ x ∈ univ.filter (fun x : ι → ZMod n ↦
        blockCorner L i x = x ∧ R (blockCorner L (i + 1) x)), ‖g x‖ ^ 2 := by
      rw [sum_filter]
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hx : blockCorner L i x = x ∧ R (blockCorner L (i + 1) x)
      · rw [ite_eq_left hx]
        exact congrArg (‖·‖ ^ 2) (ite_eq_left hx)
      · rw [ite_eq_right hx]
        have : r x = 0 := ite_eq_right hx
        rw [this, norm_zero, zero_pow two_ne_zero]
    rw [h1, ← sum_fiberwise_of_maps_to (g := blockCorner L (i + 1))
      (t := univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀ ∧ R c₀))
      (fun x hx ↦ by
        rw [mem_filter] at hx ⊢
        exact ⟨mem_univ _, blockCorner_blockCorner hL _ x, hx.2.2⟩)]
    refine sum_congr rfl fun c₀ hc₀ ↦ sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      rw [h2]
      exact (mem_filter.1 hc₀).2.2
  refine (sum_sum_norm_profileCorrector_add_single_sub_sq_le hL hLn' hr0).trans ?_
  rw [hrsum, mul_sum, mul_sum]
  refine sum_le_sum fun c₀ hc₀ ↦ ?_
  have hc₀' := (mem_filter.1 hc₀).2
  have hS := sum_norm_sum_subBlock_sq_le hL hLn A φ hc₀'.1 (hφ c₀ hc₀'.1 hc₀'.2)
  have hpos : (0 : ℝ) ≤ Fintype.card ι * (4 * 36 ^ Fintype.card ι /
      ((L ^ i : ℕ) : ℝ) ^ (Fintype.card ι + 2)) := by positivity
  refine (mul_le_mul_of_nonneg_left hS hpos).trans (le_of_eq ?_)
  ring

end Refine

end LatticeGauge.Multiscale
