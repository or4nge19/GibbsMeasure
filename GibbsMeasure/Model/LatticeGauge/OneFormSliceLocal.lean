/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.OneFormSlice
public import GibbsMeasure.Model.LatticeGauge.CornerBox
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.BoxPoincareOneForm

/-!
# The cube of the blocks near a block

On the torus `(ℤ/n)^ι` with the blocks of side `b = L ^ k`, `b ∣ n`, `3 b < n`, the `3^d` blocks
near the block of a corner `c` (`IsNearBlock`) form the cube of side `3 b` with corner
`p = c - b 𝟙` (`nearBase`): a site is in a near block iff its offsets from `p` are `< 3 b`
(`isNearBlock_blockCorner_iff`), the sites of the cube are `p + i`, `i : ι → Fin (3 b)`
(`cornerBoxSite`), and sums over the near region are sums over the box
(`sum_ite_isNearBlock_eq_sum_box`). A bond `p + i → p + i + e μ` stays in the near region iff
`i μ + 1 < 3 b` (`isNearBlock_blockCorner_cornerBoxSite_add_single_iff`). This is the geometry
of the local potentials of the flat slice (`GibbsMeasure.Model.LatticeGauge.OneFormSlice`): the
box Poincaré inequality for `1`-forms on the cube of side `3 b`.
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Multiscale

variable {n : ℕ} [NeZero n]

/-! ### Corners on the circle -/

section Line

/-- **Block corners are translation covariant under corners**: if `b ∣ n` and `b ∣ a.val`, then
`c(s + a) = c(s) + a`. -/
theorem lineCorner_add_of_dvd {b : ℕ} (hbn : b ∣ n) {a : ZMod n} (ha : b ∣ a.val) (s : ZMod n) :
    lineCorner b (s + a) = lineCorner b s + a := by
  have key : ∀ z : ZMod n, ((z.val / b * b : ℕ) : ZMod n) = z - ((z.val % b : ℕ) : ZMod n) := by
    intro z
    have h := Nat.mod_add_div z.val b
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, mul_comm, add_comm, h, ZMod.natCast_zmod_val]
  have hmod : (s + a).val % b = s.val % b := by
    obtain ⟨q, hq⟩ := ha
    rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hbn, hq, Nat.add_mul_mod_self_left]
  simp only [lineCorner]
  rw [key, key, hmod]
  ring

/-- The values of the corners of the circle are the multiples of `b`. -/
theorem dvd_val_of_lineCorner_eq {b : ℕ} {a : ZMod n} (ha : lineCorner b a = a) : b ∣ a.val := by
  have h := congrArg ZMod.val ha
  simp only [lineCorner] at h
  rw [ZMod.val_natCast_of_lt ((Nat.div_mul_le_self _ _).trans_lt (ZMod.val_lt a))] at h
  exact ⟨a.val / b, by rw [mul_comm]; exact h.symm⟩

theorem dvd_val_add {b : ℕ} (hbn : b ∣ n) {a a' : ZMod n} (ha : b ∣ a.val) (ha' : b ∣ a'.val) :
    b ∣ (a + a').val := by
  rw [ZMod.val_add]
  exact (Nat.dvd_mod_iff hbn).2 (dvd_add ha ha')

theorem dvd_val_neg {b : ℕ} (hbn : b ∣ n) {a : ZMod n} (ha : b ∣ a.val) : b ∣ (-a).val := by
  rw [ZMod.neg_val]
  split_ifs
  · exact dvd_zero b
  · exact Nat.dvd_sub hbn ha

omit [NeZero n] in
theorem dvd_val_natCast {b : ℕ} (hbn : b ∣ n) {m : ℕ} (hm : b ∣ m) : b ∣ ((m : ZMod n)).val := by
  rw [ZMod.val_natCast]
  exact (Nat.dvd_mod_iff hbn).2 hm

/-- **The corners at offsets `0, b, 2 b`**: for `3 b ≤ n`, `c(z) ∈ {0, b, 2 b}` iff
`z.val < 3 b`. -/
theorem lineCorner_mem_iff {b : ℕ} (hb : 0 < b) (h3 : 3 * b ≤ n) (z : ZMod n) :
    (lineCorner b z = 0 ∨ lineCorner b z = (b : ZMod n) ∨ lineCorner b z = ((2 * b : ℕ) : ZMod n))
      ↔ z.val < 3 * b := by
  have hlt : z.val / b * b < n := (Nat.div_mul_le_self _ _).trans_lt (ZMod.val_lt z)
  have hcast : ∀ m, m < n → (lineCorner b z = (m : ZMod n) ↔ z.val / b * b = m) := by
    intro m hm
    simp only [lineCorner]
    constructor
    · intro h
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt hm] at this
    · intro h; rw [h]
  have h0 : lineCorner b z = 0 ↔ z.val / b * b = 0 := by
    have := hcast 0 (NeZero.pos n); simpa using this
  rw [h0, hcast b (by omega), hcast (2 * b) (by omega)]
  constructor
  · rintro (h | h | h)
    · have : z.val / b = 0 := by
        rcases Nat.eq_zero_or_pos (z.val / b) with h' | h'
        · exact h'
        · exact absurd h (Nat.mul_ne_zero h'.ne' hb.ne')
      have := Nat.lt_div_mul_add (a := z.val) hb
      omega
    · have hq1 : z.val / b = 1 := Nat.eq_of_mul_eq_mul_right hb (by rw [h, one_mul])
      have hlt' := Nat.lt_div_mul_add (a := z.val) hb
      rw [hq1] at hlt'
      omega
    · have hq2 : z.val / b = 2 := Nat.eq_of_mul_eq_mul_right hb h
      have hlt' := Nat.lt_div_mul_add (a := z.val) hb
      rw [hq2] at hlt'
      omega
  · intro h
    have hq : z.val / b < 3 := (Nat.div_lt_iff_lt_mul hb).2 h
    interval_cases hz : z.val / b
    · left; simp
    · right; left; simp
    · right; right; rfl

end Line

/-! ### The cube of the near blocks -/

section Cube

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The corner `c - b 𝟙` of the cube of the blocks near the block of `c`. -/
def nearBase (L k : ℕ) (c : ι → ZMod n) : ι → ZMod n :=
  fun μ ↦ c μ - ((L ^ k : ℕ) : ZMod n)

omit [Fintype ι] [DecidableEq ι] in
theorem dvd_val_nearBase {L k : ℕ} (hLn : L ^ k ∣ n) {c : ι → ZMod n}
    (hc : blockCorner L k c = c) (μ : ι) : L ^ k ∣ (nearBase L k c μ).val := by
  have hcμ : L ^ k ∣ (c μ).val := dvd_val_of_lineCorner_eq (congrFun hc μ)
  simp only [nearBase, sub_eq_add_neg]
  exact dvd_val_add hLn hcμ (dvd_val_neg hLn (dvd_val_natCast hLn dvd_rfl))

omit [Fintype ι] [DecidableEq ι] in
/-- **The near region is the cube**: the block of `x` is near the block of `c` iff every offset of
`x` from `p = c - b 𝟙` is `< 3 b`. -/
theorem isNearBlock_blockCorner_iff {L k : ℕ} (hL : 0 < L) (hLn : L ^ k ∣ n)
    (h3 : 3 * L ^ k ≤ n) {c : ι → ZMod n} (hc : blockCorner L k c = c) (x : ι → ZMod n) :
    IsNearBlock L k c (blockCorner L k x) ↔ ∀ μ, (x μ - nearBase L k c μ).val < 3 * L ^ k := by
  have hb := pow_pos hL k
  refine forall_congr' fun μ ↦ ?_
  have hp := dvd_val_nearBase hLn hc μ
  have hx : blockCorner L k x μ = lineCorner (L ^ k) (x μ - nearBase L k c μ) +
      nearBase L k c μ := by
    rw [blockCorner_apply_eq_lineCorner, ← lineCorner_add_of_dvd hLn hp, sub_add_cancel]
  have hcp : c μ = nearBase L k c μ + ((L ^ k : ℕ) : ZMod n) := by
    simp only [nearBase, sub_add_cancel]
  rw [hx, hcp, ← lineCorner_mem_iff hb h3]
  set y := lineCorner (L ^ k) (x μ - nearBase L k c μ)
  set q := nearBase L k c μ
  set B := ((L ^ k : ℕ) : ZMod n)
  have h2 : ((2 * L ^ k : ℕ) : ZMod n) = B + B := by simp only [B]; push_cast; ring
  rw [h2]
  constructor
  · rintro (h | h | h)
    · right; left; linear_combination h
    · left; linear_combination h
    · right; right; linear_combination h
  · rintro (h | h | h)
    · right; left; linear_combination h
    · left; linear_combination h
    · right; right; linear_combination h

omit [Fintype ι] [DecidableEq ι] in
/-- The sites of the cube are near. -/
theorem isNearBlock_blockCorner_cornerBoxSite {L k : ℕ} (hL : 0 < L) (hLn : L ^ k ∣ n)
    (h3 : 3 * L ^ k ≤ n) {c : ι → ZMod n} (hc : blockCorner L k c = c)
    (i : ι → Fin (3 * L ^ k)) :
    IsNearBlock L k c (blockCorner L k (cornerBoxSite (nearBase L k c) i)) := by
  rw [isNearBlock_blockCorner_iff hL hLn h3 hc]
  intro μ
  simp only [cornerBoxSite, add_sub_cancel_left]
  rw [ZMod.val_natCast_of_lt ((i μ).2.trans_le h3)]
  exact (i μ).2

/-- The offsets of a site from the corner of the cube, reduced modulo `3 b`. -/
def nearOffset (L k : ℕ) (hb : 0 < L ^ k) (c x : ι → ZMod n) : ι → Fin (3 * L ^ k) :=
  fun μ ↦ ⟨(x μ - nearBase L k c μ).val % (3 * L ^ k), Nat.mod_lt _ (by omega)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem cornerBoxSite_nearOffset {L k : ℕ} (hL : 0 < L) (hLn : L ^ k ∣ n)
    (h3 : 3 * L ^ k ≤ n) {c x : ι → ZMod n} (hc : blockCorner L k c = c)
    (hx : IsNearBlock L k c (blockCorner L k x)) :
    cornerBoxSite (nearBase L k c) (nearOffset L k (pow_pos hL k) c x) = x := by
  rw [isNearBlock_blockCorner_iff hL hLn h3 hc] at hx
  funext μ
  simp only [cornerBoxSite, nearOffset, Nat.mod_eq_of_lt (hx μ), ZMod.natCast_zmod_val,
    add_sub_cancel]

omit [Fintype ι] [DecidableEq ι] [NeZero n] in
theorem nearOffset_cornerBoxSite {L k : ℕ} (hL : 0 < L) (h3 : 3 * L ^ k ≤ n)
    (c : ι → ZMod n) (i : ι → Fin (3 * L ^ k)) :
    nearOffset L k (pow_pos hL k) c (cornerBoxSite (nearBase L k c) i) = i := by
  funext μ
  ext
  simp only [nearOffset, cornerBoxSite, add_sub_cancel_left]
  rw [ZMod.val_natCast_of_lt ((i μ).2.trans_le h3), Nat.mod_eq_of_lt (i μ).2]

/-- **Sums over the near region are sums over the cube.** -/
theorem sum_ite_isNearBlock_eq_sum_box {M : Type*} [AddCommMonoid M] {L k : ℕ} (hL : 0 < L)
    (hLn : L ^ k ∣ n) (h3 : 3 * L ^ k ≤ n) {c : ι → ZMod n} (hc : blockCorner L k c = c)
    (G : (ι → ZMod n) → M) :
    ∑ x, (if IsNearBlock L k c (blockCorner L k x) then G x else 0) =
      ∑ i : ι → Fin (3 * L ^ k), G (cornerBoxSite (nearBase L k c) i) := by
  rw [← sum_filter]
  refine sum_nbij' (nearOffset L k (pow_pos hL k) c) (cornerBoxSite (nearBase L k c))
    (fun _ _ ↦ mem_univ _) (fun i _ ↦ ?_) (fun x hx ↦ ?_) (fun i _ ↦ ?_) (fun x hx ↦ ?_)
  · rw [mem_filter]
    exact ⟨mem_univ _, isNearBlock_blockCorner_cornerBoxSite hL hLn h3 hc i⟩
  · exact cornerBoxSite_nearOffset hL hLn h3 hc (mem_filter.1 hx).2
  · exact nearOffset_cornerBoxSite hL h3 c i
  · rw [cornerBoxSite_nearOffset hL hLn h3 hc (mem_filter.1 hx).2]

omit [Fintype ι] in
/-- **A bond of the cube stays near iff it stays in the cube**: for `3 b < n`,
`p + i + e μ` is near iff `i μ + 1 < 3 b`. -/
theorem isNearBlock_blockCorner_cornerBoxSite_add_single_iff {L k : ℕ} (hL : 0 < L)
    (hLn : L ^ k ∣ n) (h3 : 3 * L ^ k < n) {c : ι → ZMod n} (hc : blockCorner L k c = c)
    (i : ι → Fin (3 * L ^ k)) (μ : ι) :
    IsNearBlock L k c (blockCorner L k (cornerBoxSite (nearBase L k c) i + Pi.single μ 1)) ↔
      (i μ : ℕ) + 1 < 3 * L ^ k := by
  rw [isNearBlock_blockCorner_iff hL hLn h3.le hc]
  constructor
  · intro h
    have hμ := h μ
    have e : cornerBoxSite (nearBase L k c) i μ + (Pi.single μ 1 : ι → ZMod n) μ -
        nearBase L k c μ = (((i μ : ℕ) + 1 : ℕ) : ZMod n) := by
      simp only [cornerBoxSite, Pi.single_eq_same]; push_cast; ring
    rw [Pi.add_apply, e, ZMod.val_natCast_of_lt (by have := (i μ).2; omega)] at hμ
    exact hμ
  · intro h ν
    simp only [cornerBoxSite, Pi.add_apply]
    by_cases hν : ν = μ
    · subst hν
      have e : nearBase L k c ν + ((i ν : ℕ) : ZMod n) + (Pi.single ν 1 : ι → ZMod n) ν -
          nearBase L k c ν = (((i ν : ℕ) + 1 : ℕ) : ZMod n) := by
        rw [Pi.single_eq_same]; push_cast; ring
      rw [e, ZMod.val_natCast_of_lt (by omega)]
      exact h
    · rw [Pi.single_eq_of_ne hν, add_zero, add_sub_cancel_left,
        ZMod.val_natCast_of_lt ((i ν).2.trans h3)]
      exact (i ν).2

end Cube

/-! ### The local potential on the cube -/

section Potential

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The **curl** of a `1`-form on the torus on the plaquette at `x` spanned by `μ` then `ν`. -/
def torusCurl (A : ι → (ι → ZMod n) → E) (μ ν : ι) (x : ι → ZMod n) : E :=
  (A ν (x + Pi.single μ 1) - A ν x) - (A μ (x + Pi.single ν 1) - A μ x)

/-- **The curl energy near the block of `c`**: the plaquettes with their three corners
`x, x + e μ, x + e ν` in near blocks, both orientations. -/
noncomputable def nearCurl (L k : ℕ) (A : ι → (ι → ZMod n) → E) (c : ι → ZMod n) : ℝ :=
  ∑ μ, ∑ ν, ∑ x, if IsNearBlock L k c (blockCorner L k x) ∧
      (IsNearBlock L k c (blockCorner L k (x + Pi.single μ 1)) ∧
        IsNearBlock L k c (blockCorner L k (x + Pi.single ν 1))) then
    ‖torusCurl A μ ν x‖ ^ 2 else 0

/-- **The local potential on the cube of the near blocks** (flat, `3 b < n`): there is a field `φ`
with `nearError c φ ≤ (3 b)² / 16 · nearCurl c`, the box Poincaré inequality for `1`-forms
(`exists_sum_norm_sub_boxGradient_sq_le`) on the cube of side `3 b`. -/
theorem exists_nearError_le_nearCurl [FiniteDimensional ℝ E] {L k : ℕ} (hL : 0 < L)
    (hLn : L ^ k ∣ n) (h3 : 3 * L ^ k < n) {c : ι → ZMod n} (hc : blockCorner L k c = c)
    (A : ι → (ι → ZMod n) → E) :
    ∃ φ : (ι → ZMod n) → E,
      nearError L k A c φ ≤ ((3 * L ^ k : ℕ) : ℝ) ^ 2 / 16 * nearCurl L k A c := by
  have hb := pow_pos hL k
  have : NeZero (3 * L ^ k) := ⟨by omega⟩
  set s : (ι → Fin (3 * L ^ k)) → ι → ZMod n := cornerBoxSite (nearBase L k c) with hs
  obtain ⟨f, hf⟩ := exists_sum_norm_sub_boxGradient_sq_le (fun μ i ↦ A μ (s i))
  refine ⟨fun x ↦ f (nearOffset L k hb c x), ?_⟩
  have hoff : ∀ i, nearOffset L k hb c (s i) = i := fun i ↦ nearOffset_cornerBoxSite hL h3.le c i
  have hupd : ∀ i μ (h : (i μ : ℕ) + 1 < 3 * L ^ k),
      s (update i μ ⟨i μ + 1, h⟩) = s i + Pi.single μ 1 := fun i μ h ↦ cornerBoxSite_update _ i h
  have hnear := isNearBlock_blockCorner_cornerBoxSite_add_single_iff hL hLn h3 hc
  -- the error is the box error
  have hE : nearError L k A c (fun x ↦ f (nearOffset L k hb c x)) =
      ∑ μ, ∑ i, ‖boxLinkPart (fun μ i ↦ A μ (s i)) μ i - boxGradient f μ i‖ ^ 2 := by
    simp only [nearError]
    refine sum_congr rfl fun μ _ ↦ ?_
    simp only [ite_and]
    rw [sum_ite_isNearBlock_eq_sum_box hL hLn h3.le hc]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases h : (i μ : ℕ) + 1 < 3 * L ^ k
    · rw [ite_eq_left ((hnear i μ).2 h), boxLinkPart, boxGradient,
        dite_eq_left_of_eq_true (eq_true h), ite_eq_left h,
        ← hupd i μ h, hoff, hoff]
    · rw [ite_eq_right (fun h' ↦ h ((hnear i μ).1 h')), boxLinkPart, boxGradient,
        dite_eq_right_of_eq_false (eq_false h), ite_eq_right h, sub_zero, norm_zero]
      norm_num
  -- the curl energy of the box is the near curl energy
  have hC : boxCurlEnergy univ (fun μ i ↦ A μ (s i)) = nearCurl L k A c := by
    simp only [boxCurlEnergy, nearCurl]
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
    simp only [ite_and]
    rw [sum_ite_isNearBlock_eq_sum_box hL hLn h3.le hc]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases h : (i μ : ℕ) + 1 < 3 * L ^ k ∧ (i ν : ℕ) + 1 < 3 * L ^ k
    · rw [ite_eq_left ((hnear i μ).2 h.1), ite_eq_left ((hnear i ν).2 h.2), boxCurl,
        dite_eq_left_of_eq_true (eq_true h),
        hupd i μ h.1, hupd i ν h.2]
      rfl
    · rw [boxCurl, dite_eq_right_of_eq_false (eq_false h)]
      by_cases h1 : (i μ : ℕ) + 1 < 3 * L ^ k
      · rw [ite_eq_left ((hnear i μ).2 h1),
          ite_eq_right (fun h' ↦ h ⟨h1, (hnear i ν).1 h'⟩)]
        simp
      · rw [ite_eq_right (fun h' ↦ h1 ((hnear i μ).1 h'))]
        simp
  rw [hE, ← hC]
  simpa using hf

end Potential

/-! ### The near corners -/

section NearCorner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lineCorner_eq_self_of_dvd {b : ℕ} {a : ZMod n} (ha : b ∣ a.val) : lineCorner b a = a := by
  obtain ⟨q, hq⟩ := ha
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [zero_mul] at hq
    simp only [lineCorner, Nat.div_zero, zero_mul, Nat.cast_zero]
    rw [← ZMod.natCast_zmod_val a, hq, Nat.cast_zero]
  · simp only [lineCorner, hq, Nat.mul_div_cancel_left _ hb]
    rw [mul_comm, ← hq, ZMod.natCast_zmod_val]

/-- The corner of the near block with coarse offsets `j ∈ {0, 1, 2}^d` from `c - b 𝟙`. -/
def nearCorner (L k : ℕ) (c : ι → ZMod n) (j : ι → Fin 3) : ι → ZMod n :=
  fun μ ↦ nearBase L k c μ + ((j μ * L ^ k : ℕ) : ZMod n)

omit [Fintype ι] [DecidableEq ι] in
theorem blockCorner_nearCorner {L k : ℕ} (hLn : L ^ k ∣ n) {c : ι → ZMod n}
    (hc : blockCorner L k c = c) (j : ι → Fin 3) :
    blockCorner L k (nearCorner L k c j) = nearCorner L k c j := by
  funext μ
  rw [blockCorner_apply_eq_lineCorner]
  exact lineCorner_eq_self_of_dvd (dvd_val_add hLn (dvd_val_nearBase hLn hc μ)
    (dvd_val_natCast hLn (dvd_mul_left _ _)))

omit [Fintype ι] [DecidableEq ι] in
theorem isNearBlock_nearCorner {L k : ℕ} (hL : 0 < L) (hLn : L ^ k ∣ n) (h3 : 3 * L ^ k ≤ n)
    {c : ι → ZMod n} (hc : blockCorner L k c = c) (j : ι → Fin 3) :
    IsNearBlock L k c (nearCorner L k c j) := by
  have hb := pow_pos hL k
  have h := (isNearBlock_blockCorner_iff hL hLn h3 hc (nearCorner L k c j)).2 fun μ ↦ by
    have hj : (j μ : ℕ) * L ^ k < 3 * L ^ k := by have := (j μ).2; nlinarith
    simp only [nearCorner, add_sub_cancel_left]
    rw [ZMod.val_natCast_of_lt (hj.trans_le h3)]
    exact hj
  rwa [blockCorner_nearCorner hLn hc] at h

omit [Fintype ι] [DecidableEq ι] [NeZero n] in
theorem nearCorner_injective {L k : ℕ} (hL : 0 < L) (h3 : 3 * L ^ k ≤ n) (c : ι → ZMod n) :
    Injective (nearCorner L k c) := by
  have hb := pow_pos hL k
  intro j j' h
  funext μ
  have h1 := congrFun h μ
  simp only [nearCorner, add_right_inj] at h1
  have hj : ∀ i : Fin 3, (i : ℕ) * L ^ k < n := fun i ↦ by have := i.2; nlinarith
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_natCast_of_lt (hj _), ZMod.val_natCast_of_lt (hj _)] at h2
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hb h2)

omit [Fintype ι] [NeZero n] in
theorem nearCorner_update {L k : ℕ} (c : ι → ZMod n) (j : ι → Fin 3) {μ : ι}
    (h : (j μ : ℕ) + 1 < 3) :
    nearCorner L k c (update j μ ⟨j μ + 1, h⟩) =
      nearCorner L k c j + (L ^ k) • (Pi.single μ 1 : ι → ZMod n) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    have e : ((L ^ k) • (Pi.single ν 1 : ι → ZMod n)) ν = ((L ^ k : ℕ) : ZMod n) := by
      rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one]
    rw [Pi.add_apply, e]
    simp only [nearCorner, update_self]
    push_cast
    ring
  · simp [nearCorner, hν]

omit [Fintype ι] [DecidableEq ι] in
/-- **Every near corner is a `nearCorner`.** -/
theorem exists_nearCorner_eq {L k : ℕ} (hL : 0 < L) (hLn : L ^ k ∣ n) (h3 : 3 * L ^ k ≤ n)
    {c c₀ : ι → ZMod n} (hc : blockCorner L k c = c) (hc₀ : blockCorner L k c₀ = c₀)
    (hn : IsNearBlock L k c c₀) : ∃ j, nearCorner L k c j = c₀ := by
  have hb := pow_pos hL k
  have hn' := (isNearBlock_blockCorner_iff hL hLn h3 hc c₀).1 (by rwa [hc₀])
  have hdvd : ∀ μ, L ^ k ∣ (c₀ μ - nearBase L k c μ).val := fun μ ↦ by
    rw [sub_eq_add_neg]
    exact dvd_val_add hLn (dvd_val_of_lineCorner_eq (congrFun hc₀ μ))
      (dvd_val_neg hLn (dvd_val_nearBase hLn hc μ))
  refine ⟨fun μ ↦ ⟨(c₀ μ - nearBase L k c μ).val / L ^ k,
    (Nat.div_lt_iff_lt_mul hb).2 (hn' μ)⟩, funext fun μ ↦ ?_⟩
  simp only [nearCorner]
  rw [Nat.div_mul_cancel (hdvd μ), ZMod.natCast_zmod_val, add_sub_cancel]

end NearCorner

/-! ### The block-sum correction -/

section Correction

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- **The line sums of a `1`-form over a block**: `∑_{x ∈ B(c₀)} ∑_{t < b} A μ (x + t e μ)`, the
flat averaging `Q_k` of CMP 99 (3.15)–(3.16) before normalisation. -/
noncomputable def blockLineSum (L k : ℕ) (A : ι → (ι → ZMod n) → E) (μ : ι)
    (c₀ : ι → ZMod n) : E :=
  ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀),
    ∑ t ∈ range (L ^ k), A μ (x + t • Pi.single μ 1)

/-- **The line-sum energy of the blocks near `c`**. -/
noncomputable def nearLine (L k : ℕ) (A : ι → (ι → ZMod n) → E) (c : ι → ZMod n) : ℝ :=
  ∑ μ, ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L k c₀ = c₀),
    if IsNearBlock L k c c₀ then ‖blockLineSum L k A μ c₀‖ ^ 2 else 0

omit [InnerProductSpace ℝ E] in
/-- **The coarse difference of the block sums is the line sum of the gradient**:
`∑_{B(c₀ + b e μ)} φ - ∑_{B(c₀)} φ =
blockLineSum A μ c₀ - ∑_{x ∈ B(c₀), t < b} (A - ∇φ) μ (x + t e μ)`. -/
theorem sum_block_add_sub_sum_block_eq {L k : ℕ} (hL : 0 < L) (hLn : L ^ k ∣ n)
    (A : ι → (ι → ZMod n) → E) (φ : (ι → ZMod n) → E) (μ : ι) (c₀ : ι → ZMod n) :
    ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀ + (L ^ k) • (Pi.single μ 1 : ι → ZMod n)),
        φ x - ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀), φ x =
      blockLineSum L k A μ c₀ - ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀),
        ∑ t ∈ range (L ^ k), (A μ (x + t • Pi.single μ 1) -
          (φ (x + t • Pi.single μ 1 + Pi.single μ 1) - φ (x + t • Pi.single μ 1))) := by
  set v : ι → ZMod n := (L ^ k) • (Pi.single μ 1 : ι → ZMod n)
  have htr : ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀ + v), φ x =
      ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀), φ (x + v) := by
    refine (sum_nbij' (fun x ↦ x - v) (fun x ↦ x + v) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      (fun x _ ↦ by simp) (fun x _ ↦ by simp) (fun x _ ↦ by simp)).symm |>.symm
    · rw [mem_filter] at hx ⊢
      refine ⟨mem_univ _, ?_⟩
      have := blockCorner_add_pow_smul_single hL hLn (x - v) μ
      rw [sub_add_cancel, hx.2] at this
      exact add_right_cancel this.symm
    · rw [mem_filter] at hx ⊢
      exact ⟨mem_univ _, by rw [blockCorner_add_pow_smul_single hL hLn, hx.2]⟩
  rw [htr, ← sum_sub_distrib, blockLineSum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← sum_sub_distrib]
  simp only [sub_sub_cancel]
  have e : ∀ t : ℕ, x + t • Pi.single μ 1 + Pi.single μ 1 = x + (t + 1) • Pi.single μ 1 :=
    fun t ↦ by rw [succ_nsmul, add_assoc]
  simp only [e]
  have h := sum_range_sub (fun t ↦ φ (x + t • Pi.single μ 1)) (L ^ k)
  simp only [zero_smul, add_zero] at h
  rw [h]

/-- The constant of the local correction: `72 d² 36^d`. -/
noncomputable def localConst (d : ℕ) : ℝ := 72 * d ^ 2 * 36 ^ d

/-- **The local slice on the cube of the near blocks** (flat, one level, `3 b < n`): there is a
field `λ` with vanishing sums on every block near `c` and
`nearError c λ ≤ (2 + K) (3 b)² / 16 · nearCurl c + K b^{-d-2} nearLine c`, `K = 72 d² 36^d`: the
box Poincaré potential `φ` corrected by the mean of its near block sums and by the profiles of the
blocks carrying the deviations (`profileCorrector`), bounded by the coarse box Poincaré inequality
on `{0, 1, 2}^d` and the line sums of the gradient (`sum_block_add_sub_sum_block_eq`). -/
theorem exists_sum_block_eq_zero_and_nearError_le [FiniteDimensional ℝ E] {L k : ℕ} (hL : 0 < L)
    (hLn : L ^ k ∣ n) (h3 : 3 * L ^ k < n) {c : ι → ZMod n} (hc : blockCorner L k c = c)
    (A : ι → (ι → ZMod n) → E) :
    ∃ lam : (ι → ZMod n) → E,
      (∀ c₀, blockCorner L k c₀ = c₀ → IsNearBlock L k c c₀ →
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = c₀), lam x = 0) ∧
      nearError L k A c lam ≤
        (2 + localConst (Fintype.card ι)) * (((3 * L ^ k : ℕ) : ℝ) ^ 2 / 16 * nearCurl L k A c) +
          localConst (Fintype.card ι) / ((L ^ k : ℕ) : ℝ) ^ (Fintype.card ι + 2) *
            nearLine L k A c := by
  have hb0 := pow_pos hL k
  set b : ℝ := ((L ^ k : ℕ) : ℝ) with hbdef
  have hb : 0 < b := by rw [hbdef]; exact_mod_cast hb0
  set d := Fintype.card ι with hd
  obtain ⟨φ, hφ⟩ := exists_nearError_le_nearCurl hL hLn h3 hc A
  set nc := nearCorner L k c with hnc
  have hinj := nearCorner_injective (ι := ι) hL h3.le c
  have hncc : ∀ j, blockCorner L k (nc j) = nc j := blockCorner_nearCorner hLn hc
  set G : (ι → Fin 3) → E := fun j ↦ ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = nc j), φ x
  set m : E := ((Fintype.card (ι → Fin 3) : ℕ) : ℝ)⁻¹ • ∑ j, G j with hm
  set r : (ι → ZMod n) → E := fun x ↦ ∑ j, if nc j = x then G j - m else 0 with hr
  have hrnc : ∀ j, r (nc j) = G j - m := fun j ↦ by
    simp only [hr]
    rw [sum_eq_single j (fun j' _ hj' ↦ ite_eq_right fun h ↦ hj' (hinj h)) (by simp),
      ite_eq_left rfl]
  have hr0 : ∀ x, blockCorner L k x ≠ x → r x = 0 := fun x hx ↦ by
    simp only [hr]
    exact sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hx (by rw [← h]; exact hncc j)
  have hrsum : ∑ x, ‖r x‖ ^ 2 = ∑ j, ‖G j - m‖ ^ 2 := by
    have hsub : ∑ x, ‖r x‖ ^ 2 = ∑ x ∈ univ.image nc, ‖r x‖ ^ 2 := by
      refine (sum_subset (subset_univ _) fun x _ hx ↦ ?_).symm
      have : r x = 0 := by
        simp only [hr]
        exact sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hx (mem_image.2 ⟨j, mem_univ _, h⟩)
      rw [this, norm_zero, zero_pow two_ne_zero]
    rw [hsub, sum_image fun j _ j' _ h ↦ hinj h]
    exact sum_congr rfl fun j _ ↦ by rw [hrnc]
  have hcard : ∀ c₀, blockCorner L k c₀ = c₀ →
      ((univ.filter fun x ↦ blockCorner L k x = c₀).card : ℝ) = b ^ d := fun c₀ hc₀ ↦ by
    have h := card_filter_blockCorner_eq (ι := ι) hL hLn c₀
    rw [hc₀] at h
    rw [h, hbdef]; push_cast; rfl
  set P := profileCorrector L k r with hP
  refine ⟨φ - (fun _ ↦ (b ^ d)⁻¹ • m) - P, fun c₀ hc₀ hn ↦ ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := exists_nearCorner_eq hL hLn h3.le hc hc₀ hn
    simp only [Pi.sub_apply, sum_sub_distrib, sum_const, hP]
    rw [sum_blockCorner_profileCorrector hL hLn hr0 hc₀, hrnc, ← Nat.cast_smul_eq_nsmul ℝ,
      hcard _ hc₀, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    simp only [G]
    abel
  -- the error of `φ` along `μ` on the near bonds
  set D : ι → (ι → ZMod n) → E := fun μ z ↦ A μ z - (φ (z + Pi.single μ 1) - φ z) with hD
  set H : ι → (ι → ZMod n) → ℝ := fun μ z ↦ if IsNearBlock L k c (blockCorner L k z) ∧
    IsNearBlock L k c (blockCorner L k (z + Pi.single μ 1)) then ‖D μ z‖ ^ 2 else 0 with hH
  have hH0 : ∀ μ z, 0 ≤ H μ z := fun μ z ↦ by simp only [hH]; split_ifs <;> positivity
  have hNφ : nearError L k A c φ = ∑ μ, ∑ z, H μ z := rfl
  have hnear_nc : ∀ j, IsNearBlock L k c (nc j) := isNearBlock_nearCorner hL hLn h3.le hc
  -- (iv) the coarse energies
  have hdisj : ∀ (K : (ι → ZMod n) → ℝ), (∀ x, 0 ≤ K x) →
      ∑ j, ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = nc j), K x ≤ ∑ x, K x := by
    intro K hK
    rw [← sum_biUnion (s := univ) (t := fun j ↦ univ.filter fun x ↦ blockCorner L k x = nc j)]
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ hK x
    · intro j _ j' _ hjj'
      simp only [Function.onFun]
      rw [disjoint_left]
      intro x hx hx'
      exact hjj' (hinj ((mem_filter.1 hx).2.symm.trans (mem_filter.1 hx').2))
  have henergy : ∀ μ, boxEnergy μ G ≤ 2 * ∑ c₀ ∈ univ.filter
      (fun c₀ : ι → ZMod n ↦ blockCorner L k c₀ = c₀), (if IsNearBlock L k c c₀ then
        ‖blockLineSum L k A μ c₀‖ ^ 2 else 0) + 2 * b ^ (d + 2) * ∑ z, H μ z := by
    intro μ
    have hcs : ∀ j, ‖∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = nc j),
        ∑ t ∈ range (L ^ k), D μ (x + t • Pi.single μ 1)‖ ^ 2 ≤ b ^ (d + 1) *
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = nc j),
          ∑ t ∈ range (L ^ k), ‖D μ (x + t • Pi.single μ 1)‖ ^ 2 := fun j ↦ by
      calc _ ≤ (∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = nc j),
            ‖∑ t ∈ range (L ^ k), D μ (x + t • Pi.single μ 1)‖) ^ 2 := by
            gcongr; exact norm_sum_le _ _
        _ ≤ b ^ d * ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = nc j),
            ‖∑ t ∈ range (L ^ k), D μ (x + t • Pi.single μ 1)‖ ^ 2 := by
            rw [← hcard _ (hncc j)]; exact sq_sum_le_card_mul_sum_sq
        _ ≤ b ^ d * ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = nc j),
            b * ∑ t ∈ range (L ^ k), ‖D μ (x + t • Pi.single μ 1)‖ ^ 2 := by
            gcongr with x
            calc _ ≤ (∑ t ∈ range (L ^ k), ‖D μ (x + t • Pi.single μ 1)‖) ^ 2 := by
                  gcongr; exact norm_sum_le _ _
              _ ≤ _ := by
                  have := sq_sum_le_card_mul_sum_sq (s := range (L ^ k))
                    (f := fun t ↦ ‖D μ (x + t • Pi.single μ 1)‖)
                  rwa [card_range] at this
        _ = _ := by rw [← mul_sum, ← mul_assoc, ← pow_succ]
    have hbond : ∀ j, (j μ : ℕ) + 1 < 3 → ∀ x ∈ univ.filter (fun x ↦ blockCorner L k x = nc j),
        ∀ t ∈ range (L ^ k), ‖D μ (x + t • Pi.single μ 1)‖ ^ 2 =
          H μ (x + t • Pi.single μ 1) := by
      intro j hj x hx t ht
      have hxj := (mem_filter.1 hx).2
      have hupd := nearCorner_update (L := L) (k := k) c j hj
      have hn2 := hnear_nc (update j μ ⟨j μ + 1, hj⟩)
      rw [show nc (update j μ ⟨j μ + 1, hj⟩) = nc j + (L ^ k) • (Pi.single μ 1 : ι → ZMod n)
        from hupd] at hn2
      have hside : ∀ s ≤ L ^ k, IsNearBlock L k c (blockCorner L k (x + s • Pi.single μ 1)) :=
        fun s hs ↦ by
          rcases blockCorner_add_nsmul_single hL hLn x μ hs with h | h
          · rw [h, hxj]; exact hnear_nc j
          · rw [h, hxj]; exact hn2
      have he : x + t • Pi.single μ 1 + Pi.single μ 1 = x + (t + 1) • Pi.single μ 1 := by
        rw [succ_nsmul, add_assoc]
      have h2 : IsNearBlock L k c (blockCorner L k (x + t • Pi.single μ 1 + Pi.single μ 1)) := by
        rw [he]; exact hside (t + 1) (mem_range.1 ht)
      simp only [hH]
      rw [ite_eq_left ⟨hside t (mem_range.1 ht).le, h2⟩]
    have hmult : ∑ j, (if (j μ : ℕ) + 1 < 3 then ∑ x ∈ univ.filter
        (fun x ↦ blockCorner L k x = nc j), ∑ t ∈ range (L ^ k),
          ‖D μ (x + t • Pi.single μ 1)‖ ^ 2 else 0) ≤ b * ∑ z, H μ z := by
      calc _ ≤ ∑ j, ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = nc j),
            ∑ t ∈ range (L ^ k), H μ (x + t • Pi.single μ 1) := by
            refine sum_le_sum fun j _ ↦ ?_
            split_ifs with hj
            · exact le_of_eq (sum_congr rfl fun x hx ↦ sum_congr rfl fun t ht ↦
                hbond j hj x hx t ht)
            · exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hH0 _ _
        _ = ∑ t ∈ range (L ^ k), ∑ j, ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = nc j),
            H μ (x + t • Pi.single μ 1) := by
            rw [sum_comm]; refine sum_congr rfl fun j _ ↦ ?_; rw [sum_comm]
        _ ≤ ∑ t ∈ range (L ^ k), ∑ x, H μ (x + t • Pi.single μ 1) :=
            sum_le_sum fun t _ ↦ hdisj _ fun x ↦ hH0 _ _
        _ = ∑ _t ∈ range (L ^ k), ∑ z, H μ z := sum_congr rfl fun t _ ↦
            Fintype.sum_equiv (Equiv.addRight _) _ _ fun x ↦ rfl
        _ = b * ∑ z, H μ z := by rw [sum_const, card_range, nsmul_eq_mul]
    have hline : ∑ j, (if (j μ : ℕ) + 1 < 3 then ‖blockLineSum L k A μ (nc j)‖ ^ 2 else 0) ≤
        ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L k c₀ = c₀),
          (if IsNearBlock L k c c₀ then ‖blockLineSum L k A μ c₀‖ ^ 2 else 0) := by
      calc _ ≤ ∑ j, (if IsNearBlock L k c (nc j) then ‖blockLineSum L k A μ (nc j)‖ ^ 2
            else 0) := sum_le_sum fun j _ ↦ by
              rw [ite_eq_left (hnear_nc j)]
              split_ifs
              exacts [le_rfl, by positivity]
        _ = ∑ c₀ ∈ univ.image nc, (if IsNearBlock L k c c₀ then
            ‖blockLineSum L k A μ c₀‖ ^ 2 else 0) :=
            (sum_image (s := univ) (g := nc) (f := fun c₀ ↦ if IsNearBlock L k c c₀ then
              ‖blockLineSum L k A μ c₀‖ ^ 2 else 0) fun j _ j' _ h ↦ hinj h).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun c₀ hc₀ ↦ by
              obtain ⟨j, -, rfl⟩ := mem_image.1 hc₀
              exact mem_filter.2 ⟨mem_univ _, hncc j⟩) fun _ _ _ ↦ by split_ifs <;> positivity
    have hstep : ∀ j, (if h : (j μ : ℕ) + 1 < 3 then
        ‖G (update j μ ⟨j μ + 1, h⟩) - G j‖ ^ 2 else 0) ≤
        2 * (if (j μ : ℕ) + 1 < 3 then ‖blockLineSum L k A μ (nc j)‖ ^ 2 else 0) +
        2 * (b ^ (d + 1) * (if (j μ : ℕ) + 1 < 3 then ∑ x ∈ univ.filter
          (fun x ↦ blockCorner L k x = nc j), ∑ t ∈ range (L ^ k),
            ‖D μ (x + t • Pi.single μ 1)‖ ^ 2 else 0)) := fun j ↦ by
      by_cases hj : (j μ : ℕ) + 1 < 3
      · rw [dite_eq_left_of_eq_true (eq_true hj), ite_eq_left hj, ite_eq_left hj]
        have hdiff := sum_block_add_sub_sum_block_eq hL hLn A φ μ (nc j)
        have hG : G (update j μ ⟨j μ + 1, hj⟩) - G j = blockLineSum L k A μ (nc j) -
            ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = nc j),
              ∑ t ∈ range (L ^ k), D μ (x + t • Pi.single μ 1) := by
          simp only [G, hD]
          rw [show nc (update j μ ⟨j μ + 1, hj⟩) = nc j + (L ^ k) • (Pi.single μ 1 : ι → ZMod n)
            from nearCorner_update c j hj]
          exact hdiff
        rw [hG, sub_eq_add_neg]
        refine (norm_add_sq_le_two_mul _ _).trans ?_
        rw [norm_neg]
        gcongr
        exact hcs j
      · rw [dite_eq_right_of_eq_false (eq_false hj), ite_eq_right hj, ite_eq_right hj]
        simp
    rw [boxEnergy]
    calc ∑ j, (if h : (j μ : ℕ) + 1 < 3 then
          ‖G (update j μ ⟨j μ + 1, h⟩) - G j‖ ^ 2 else 0)
        ≤ ∑ j, (2 * (if (j μ : ℕ) + 1 < 3 then ‖blockLineSum L k A μ (nc j)‖ ^ 2 else 0) +
          2 * (b ^ (d + 1) * (if (j μ : ℕ) + 1 < 3 then ∑ x ∈ univ.filter
            (fun x ↦ blockCorner L k x = nc j), ∑ t ∈ range (L ^ k),
              ‖D μ (x + t • Pi.single μ 1)‖ ^ 2 else 0))) := sum_le_sum fun j _ ↦ hstep j
      _ = 2 * ∑ j, (if (j μ : ℕ) + 1 < 3 then ‖blockLineSum L k A μ (nc j)‖ ^ 2 else 0) +
          2 * b ^ (d + 1) * ∑ j, (if (j μ : ℕ) + 1 < 3 then ∑ x ∈ univ.filter
            (fun x ↦ blockCorner L k x = nc j), ∑ t ∈ range (L ^ k),
              ‖D μ (x + t • Pi.single μ 1)‖ ^ 2 else 0) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, mul_assoc]
      _ ≤ _ := by
          have h1 := hline
          have h2 := hmult
          have hbd : 0 ≤ 2 * b ^ (d + 1) := by positivity
          calc _ ≤ 2 * ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L k c₀ = c₀),
                (if IsNearBlock L k c c₀ then ‖blockLineSum L k A μ c₀‖ ^ 2 else 0) +
                2 * b ^ (d + 1) * (b * ∑ z, H μ z) := by gcongr
            _ = _ := by ring
  have hβ1 : 1 ≤ b := by rw [hbdef]; exact_mod_cast hb0
  have hr2 : 0 ≤ ∑ x, ‖r x‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  -- (i) splitting off the correction
  have hsplit : nearError L k A c (φ - (fun _ ↦ (b ^ d)⁻¹ • m) - P) ≤
      2 * nearError L k A c φ + 2 * ∑ μ, ∑ x, ‖P (x + Pi.single μ 1) - P x‖ ^ 2 := by
    simp only [nearError, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ ?_
    have e : A μ x - ((φ - (fun _ ↦ (b ^ d)⁻¹ • m) - P : (ι → ZMod n) → E) (x + Pi.single μ 1) -
        (φ - (fun _ ↦ (b ^ d)⁻¹ • m) - P : (ι → ZMod n) → E) x) =
          (A μ x - (φ (x + Pi.single μ 1) - φ x)) +
          (P (x + Pi.single μ 1) - P x) := by
      simp only [Pi.sub_apply]; abel
    split_ifs with h
    · rw [e]; exact norm_add_sq_le_two_mul _ _
    · positivity
  -- (ii) the gradient of the profile corrector
  have hPgrad : ∑ μ, ∑ x, ‖P (x + Pi.single μ 1) - P x‖ ^ 2 ≤
      d * (4 * 36 ^ d / b ^ (d + 2) * ∑ x, ‖r x‖ ^ 2) := by
    have hμ : ∀ μ : ι, ∑ x, ‖P (x + Pi.single μ 1) - P x‖ ^ 2 ≤
        4 * 36 ^ d / b ^ (d + 2) * ∑ x, ‖r x‖ ^ 2 := by
      intro μ
      obtain ⟨d', hd'⟩ : ∃ d', Fintype.card ι = d' + 1 :=
        ⟨Fintype.card ι - 1, by have := Fintype.card_pos_iff.2 ⟨μ⟩; omega⟩
      have hdd : d = d' + 1 := hd.trans hd'
      have hC := sum_norm_profileCorrector_add_single_sub_sq_le hL hLn hr0 μ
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
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, hd]
  -- (iii) the coarse Poincaré inequality and (iv)
  have hbox := sum_norm_sub_mean_sq_le_boxEnergy G
  have hsum_energy : ∑ μ, boxEnergy μ G ≤
      2 * nearLine L k A c + 2 * b ^ (d + 2) * nearError L k A c φ := by
    calc ∑ μ, boxEnergy μ G ≤ ∑ μ, (2 * ∑ c₀ ∈ univ.filter
          (fun c₀ : ι → ZMod n ↦ blockCorner L k c₀ = c₀), (if IsNearBlock L k c c₀ then
            ‖blockLineSum L k A μ c₀‖ ^ 2 else 0) + 2 * b ^ (d + 2) * ∑ z, H μ z) :=
          sum_le_sum fun μ _ ↦ henergy μ
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hNφ]; rfl
  have hrbound : ∑ x, ‖r x‖ ^ 2 ≤
      9 * d * (nearLine L k A c + b ^ (d + 2) * nearError L k A c φ) := by
    rw [hrsum]
    refine hbox.trans ?_
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    calc (Fintype.card ι : ℝ) / 2 * ((3 : ℕ) : ℝ) ^ 2 * ∑ μ, boxEnergy μ G
        ≤ (d : ℝ) / 2 * ((3 : ℕ) : ℝ) ^ 2 *
          (2 * nearLine L k A c + 2 * b ^ (d + 2) * nearError L k A c φ) := by
          rw [hd]; gcongr
      _ = _ := by push_cast; ring
  have hN0 : 0 ≤ nearError L k A c φ := nearError_nonneg _ _ _ _ _
  calc nearError L k A c (φ - (fun _ ↦ (b ^ d)⁻¹ • m) - P)
      ≤ 2 * nearError L k A c φ + 2 * (d * (4 * 36 ^ d / b ^ (d + 2) * ∑ x, ‖r x‖ ^ 2)) := by
        refine hsplit.trans ?_
        gcongr
    _ ≤ 2 * nearError L k A c φ + 2 * (d * (4 * 36 ^ d / b ^ (d + 2) *
          (9 * d * (nearLine L k A c + b ^ (d + 2) * nearError L k A c φ)))) := by
        gcongr
    _ = (2 + localConst d) * nearError L k A c φ +
          localConst d / b ^ (d + 2) * nearLine L k A c := by
        simp only [localConst]
        field_simp
        ring
    _ ≤ _ := by
        have : 0 ≤ 2 + localConst d := by simp only [localConst]; positivity
        gcongr

end Correction

end LatticeGauge.Multiscale
