/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartAnalytic
public import GibbsMeasure.Model.LatticeGauge.BlockAverageNull

/-!
# The pivot coefficient at the identity

YM3_main.tex (upstream `5d883a6`), L38548: "The pivot coefficient of the one-step derivative is
holomorphic in `ã` and equals `L⁻³` at zero", in `d = 3` directions. On the torus `(ℤ/LN)^ι`
(odd `L`), at the constant field `V = 1`:

* `pivotLink_notMem_pathLinks_of_mem_contourFamily`: the contours from the two block centres
  `c₋`, `c₊ = c₋ + L e_μ` never traverse the pivot `b₀(c)` (they stay in their blocks);
* `pivotLink_mem_pathLinks_replicate_iff`: the straight path of `L` steps along `μ` from
  `c₋ + m` traverses `b₀(c)` exactly when `m` has no transverse component;
* `oneStepConstraint_one_single_pivotLink`: for `‖X‖ < log 2`,
  `f_1(δ_{b₀(c)} X)(c) = L^{1-d} X` exactly: every contour mean is `1`, the `L^d - L` loops `W_m`
  with a transverse offset are `e^{-iX}` and the `L` axial ones are `1`;
* `pivotCoefficient_one`: **`m_c(1) = L^{-d}`** (`L⁻³` at `d = 3`), hence `H_1 = L^{d-1}` and the
  coefficient hypotheses of `pivotCorrection_contraction` hold at `V = 1` for `d ≤ 3`
  (`isUnit_smul_pivotCoefficient_one`, `norm_pivotInverse_one_le`).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open NormedSpace Filter Topology

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ}

/-- An integer of absolute value less than `M` vanishing in `ZMod M` is zero. -/
theorem eq_zero_of_intCast_eq_zero {M : ℕ} {k : ℤ} (hk : |k| < M) (h : (k : ZMod M) = 0) :
    k = 0 :=
  Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd k M).1 h) hk

/-- **The contours from the block centres avoid the pivot** (odd `L`): for an offset `m` of the
block, no contour of `contourFamily m` from `c₋` or from `c₊ = c₋ + L e_μ` traverses `b₀(c)`:
its links stay at offsets in `[-h, h - 1]` along `μ` from the start, while `b₀(c)` sits at `h`
from `c₋` and at `-(h + 1)` from `c₊`. -/
theorem pivotLink_notMem_pathLinks_of_mem_contourFamily (hL : Odd L) [NeZero N]
    (c : LatticeLink (ι → ZMod N) ι) {m : ι → ℤ} (hm : m ∈ blockOffsets L)
    {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily m) {z : ι → ZMod (L * N)}
    (hz : z = torusBlockCenter L N c.site ∨
      z = torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) :
    pivotLink L N c ∉ pathLinks (Pi.single · 1) z Γ := by
  intro hl
  obtain ⟨q, hq, hqd, hsite⟩ := exists_eq_of_mem_pathLinks_of_mem_contourFamily hΓ hl
  rw [pivotLink_dir] at hqd
  have hmμ := (mem_blockOffsets.1 hm) c.dir
  obtain ⟨h, hh⟩ := hL
  have hL2 : L / 2 = h := by omega
  have hq1 := (hq c.dir).1
  have hc := congrFun hsite c.dir
  rw [pivotLink_site] at hc
  simp only [Pi.add_apply] at hc
  rw [sum_zsmul_single_one] at hc
  simp only [pivotOffset_apply, ↓reduceIte, hL2] at hc
  rw [hL2] at hmμ
  have hLN : (L : ℤ) ≤ (L * N : ℕ) := by
    have : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast Nat.le_mul_of_pos_right L this
  rcases hz with rfl | rfl
  · have e1 : (((h : ℤ) : ZMod (L * N))) = (q c.dir : ZMod (L * N)) := add_left_cancel hc
    have h0 : (((h : ℤ) - q c.dir : ℤ) : ZMod (L * N)) = 0 := by
      rw [Int.cast_sub, e1, sub_self]
    have := eq_zero_of_intCast_eq_zero (by rw [abs_lt]; constructor <;> omega) h0
    omega
  · have e : (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) c.dir =
        torusBlockCenter L N c.site c.dir + ((L : ℤ) : ZMod (L * N)) := by simp
    rw [e, add_assoc] at hc
    have e1 : (((h : ℤ) : ZMod (L * N))) = ((L : ℤ) : ZMod (L * N)) + (q c.dir : ZMod (L * N)) :=
      add_left_cancel hc
    have h0 : (((h : ℤ) - L - q c.dir : ℤ) : ZMod (L * N)) = 0 := by
      rw [Int.cast_sub, Int.cast_sub, e1]
      ring
    have := eq_zero_of_intCast_eq_zero (by rw [abs_lt]; constructor <;> omega) h0
    omega

/-- A product of a list without repetition, of a function that is `1` off `b`, is `F b` or `1`. -/
theorem _root_.List.prod_map_eq_ite_of_nodup {α M : Type*} [Monoid M] [DecidableEq α]
    {F : α → M} {b : α} (hF : ∀ a, a ≠ b → F a = 1) :
    ∀ {ls : List α}, ls.Nodup → (ls.map F).prod = if b ∈ ls then F b else 1
  | [], _ => by simp
  | a :: ls, hn => by
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.prod_cons, List.prod_map_eq_ite_of_nodup hF hn.2]
    by_cases ha : a = b
    · subst ha
      simp [hn.1]
    · simp [hF a ha, Ne.symm ha]

variable {X G : Type*} [AddCommGroup X] [Group G]

omit [Fintype ι] [LinearOrder ι] in
/-- **Forward straight transports are products along the links**. -/
theorem pathHolonomy_replicate_true (e : ι → X) (U : LatticeLink X ι → G) (μ : ι) :
    ∀ (k : ℕ) (x : X), pathHolonomy e U x (List.replicate k (μ, true)) =
      ((pathLinks e x (List.replicate k (μ, true))).map U).prod
  | 0, x => by simp
  | k + 1, x => by
    rw [List.replicate_succ, pathHolonomy_cons, pathLinks_cons, List.map_cons, List.prod_cons,
      pathHolonomy_replicate_true e U μ k]
    simp [stepTransport, stepLink]

omit [Fintype ι] [LinearOrder ι] in
theorem le_mul_of_neZero (L N : ℕ) [NeZero N] : (L : ℤ) ≤ (L * N : ℕ) := by
  have : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  exact_mod_cast Nat.le_mul_of_pos_right L this

/-- **The straight path from `c₋ + m` traverses the pivot exactly for axial `m`** (odd `L`): the
straight path of `L` steps along `μ = c.dir` from `c₋ + m`, `m` an offset of the block, traverses
`b₀(c)` iff `m ν = 0` for every `ν ≠ μ`. -/
theorem pivotLink_mem_pathLinks_replicate_iff (hL : Odd L) [NeZero N]
    (c : LatticeLink (ι → ZMod N) ι) {m : ι → ℤ} (hm : m ∈ blockOffsets L) :
    pivotLink L N c ∈ pathLinks (Pi.single · 1)
        (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)))
        (List.replicate L (c.dir, true)) ↔ ∀ ν, ν ≠ c.dir → m ν = 0 := by
  obtain ⟨h, hh⟩ := hL
  have hL2 : L / 2 = h := by omega
  have hLN := le_mul_of_neZero L N
  have hmb := mem_blockOffsets.1 hm
  rw [mem_pathLinks_replicate_true]
  constructor
  · rintro ⟨i, -, he⟩ ν hν
    have hs := congrFun (congrArg LatticeLink.site he) ν
    rw [pivotLink_site] at hs
    simp only [Pi.add_apply] at hs
    rw [sum_zsmul_single_one] at hs
    simp only [pivotOffset_apply, hν, ↓reduceIte, Int.cast_zero, add_zero, Pi.smul_apply,
      Pi.single_eq_of_ne hν, smul_zero] at hs
    have h0 : ((m ν : ℤ) : ZMod (L * N)) = 0 := (add_eq_left.1 hs.symm)
    have hmν := hmb ν
    rw [hL2] at hmν
    exact eq_zero_of_intCast_eq_zero (by rw [abs_lt]; constructor <;> omega) h0
  · intro hax
    have hmμ := hmb c.dir
    rw [hL2] at hmμ
    refine ⟨((h : ℤ) - m c.dir).toNat, by omega, LatticeLink.ext (funext fun ν ↦ ?_) rfl⟩
    rw [pivotLink_site]
    simp only [Pi.add_apply]
    rw [sum_zsmul_single_one]
    by_cases hν : ν = c.dir
    · subst hν
      simp only [pivotOffset_apply, ↓reduceIte, hL2, Pi.smul_apply, Pi.single_eq_same,
        nsmul_one]
      have ht : ((((h : ℤ) - m c.dir).toNat : ℕ) : ℤ) = (h : ℤ) - m c.dir :=
        Int.toNat_of_nonneg (by omega)
      rw [add_assoc, add_right_inj]
      have ht' := congrArg (fun z : ℤ ↦ (z : ZMod (L * N))) ht
      push_cast at ht' ⊢
      linear_combination (-1 : ZMod (L * N)) * ht'
    · simp only [pivotOffset_apply, hν, ↓reduceIte, Int.cast_zero, hax ν hν, Pi.smul_apply,
        Pi.single_eq_of_ne hν, smul_zero, add_zero]

omit [LinearOrder ι] in
/-- **The block has `L` axial offsets along `μ`** (odd `L`). -/
theorem card_filter_blockOffsets_axial [DecidableEq ι] (hL : Odd L) (μ : ι) :
    ((blockOffsets L : Finset (ι → ℤ)).filter fun m ↦ ∀ ν, ν ≠ μ → m ν = 0).card = L := by
  obtain ⟨h, hh⟩ := hL
  have hL2 : L / 2 = h := by omega
  have he : ((blockOffsets L : Finset (ι → ℤ)).filter fun m ↦ ∀ ν, ν ≠ μ → m ν = 0) =
      (Finset.Ico (-(h : ℤ)) (h + 1)).image fun t ↦ (Pi.single μ t : ι → ℤ) := by
    ext m
    simp only [Finset.mem_filter, mem_blockOffsets, Finset.mem_image, Finset.mem_Ico, hL2]
    constructor
    · rintro ⟨hb, hax⟩
      refine ⟨m μ, by have := hb μ; omega, funext fun ν ↦ ?_⟩
      by_cases hν : ν = μ
      · subst hν; simp
      · simp [Pi.single_eq_of_ne hν, hax ν hν]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun ν ↦ ?_, fun ν hν ↦ Pi.single_eq_of_ne hν _⟩
      by_cases hν : ν = μ
      · subst hν; simp; omega
      · simp only [Pi.single_eq_of_ne hν]; omega
  rw [he, Finset.card_image_of_injective _ (Pi.single_injective μ), Int.card_Ico]
  omega

section SinglePivot

variable {n : Type*} [Fintype n] [DecidableEq n] [NeZero N]

/-- **The contour means of a field supported on the pivot are `1`** (odd `L`): if `G = 1` off
`b₀(c)`, the averaged contour variables from `c₋` and from `c₊` are `1`. -/
theorem complexContourMean_eq_one_of_pivot (hL : Odd L) (c : LatticeLink (ι → ZMod N) ι)
    {G : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (hG : ∀ l, l ≠ pivotLink L N c → G l = 1) {m : ι → ℤ} (hm : m ∈ blockOffsets L)
    {z : ι → ZMod (L * N)}
    (hz : z = torusBlockCenter L N c.site ∨
      z = torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) :
    complexContourMean (Pi.single · 1) G z m = 1 := by
  refine (complexContourMean_congr (U' := 1) fun Γ hΓ l hl ↦ hG l ?_).trans
    (complexContourMean_one _ _ _)
  rintro rfl
  exact pivotLink_notMem_pathLinks_of_mem_contourFamily hL c hm hΓ hz hl

/-- **The straight transports of a field supported on the pivot** (odd `L`): from `c₋ + m` it is
`G(b₀(c))` for axial `m` and `1` otherwise. -/
theorem pathHolonomy_replicate_of_pivot (hL : Odd L) (c : LatticeLink (ι → ZMod N) ι)
    {G : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (hG : ∀ l, l ≠ pivotLink L N c → G l = 1) {m : ι → ℤ} (hm : m ∈ blockOffsets L) :
    pathHolonomy (Pi.single · 1) G
        (torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)))
        (List.replicate L (c.dir, true)) =
      if ∀ ν, ν ≠ c.dir → m ν = 0 then G (pivotLink L N c) else 1 := by
  have hLN : L ≤ L * N := by exact_mod_cast le_mul_of_neZero L N
  have hnd := nodup_pathLinks_replicate_true (e := (Pi.single · (1 : ZMod (L * N))))
    (x := torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)))
    (μ := c.dir) (k := L) fun i hi hi₀ he ↦ by
      have h1 := congrFun he c.dir
      simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_one, Pi.zero_apply] at h1
      have := Nat.le_of_dvd hi₀ ((ZMod.natCast_eq_zero_iff i (L * N)).1 h1)
      omega
  rw [pathHolonomy_replicate_true, List.prod_map_eq_ite_of_nodup hG hnd]
  exact if_congr (pivotLink_mem_pathLinks_replicate_iff hL c hm) rfl rfl

/-- **The loops of a field supported on the pivot** (odd `L`): `W_m = 1` for axial `m` and
`W_m = G(b₀(c))⁻¹` otherwise (both contour means are `1`, `U[c] = G(b₀(c))`). -/
theorem complexBlockLoop_of_pivot (hL : Odd L) [NeZero L] (c : LatticeLink (ι → ZMod N) ι)
    {G : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (hG : ∀ l, l ≠ pivotLink L N c → G l = 1) {m : ι → ℤ} (hm : m ∈ blockOffsets L) :
    complexBlockLoop (Pi.single · 1) L G (torusBlockCenter L N c.site) c.dir m =
      if ∀ ν, ν ≠ c.dir → m ν = 0 then 1 else
        (((G (pivotLink L N c))⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
  have hc : pathHolonomy (Pi.single · 1) G (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true)) = G (pivotLink L N c) := by
    have h := pathHolonomy_replicate_of_pivot hL c hG zero_mem_blockOffsets
    simpa using h
  have h1 := complexContourMean_eq_one_of_pivot hL c hG hm (Or.inl rfl)
  have h2 := complexContourMean_eq_one_of_pivot hL c hG hm (Or.inr rfl)
  have hm' := pathHolonomy_replicate_of_pivot hL c hG hm
  simp only [complexBlockLoop] at h2 ⊢
  rw [h1, h2, Ring.inverse_one, hc, one_mul, mul_one]
  split_ifs with hax
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hax)] at hm'
    rw [hm', ← Units.val_mul, mul_inv_cancel, Units.val_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hax)] at hm'
    rw [hm', Units.val_one, one_mul]

/-- **The complex block average of a field supported on the pivot** (odd `L`): if `G = 1` off
`b₀(c)` and `G(b₀(c)) = e^{Z}` with `‖Z‖ < log 2`, then `𝓜(G)(c) = e^{(L/L^d) Z}`: the `L^d - L`
loops with a transverse offset are `e^{-Z}`, the `L` axial ones are `1`, and `U[c] = e^Z`. -/
theorem coe_complexBlockAverage_of_pivot (hL : Odd L) [NeZero L] [Nonempty n]
    (c : LatticeLink (ι → ZMod N) ι)
    {G : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (hG : ∀ l, l ≠ pivotLink L N c → G l = 1) {Z : Matrix n n ℂ}
    (hZ : ((G (pivotLink L N c) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = exp Z)
    (hZn : ‖Z‖ < Real.log 2) :
    ((complexBlockAverage L N G c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
      exp ((((L : ℝ) / (L : ℝ) ^ Fintype.card ι : ℝ) : ℂ) • Z) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hZi : (((G (pivotLink L N c))⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = exp (-Z) :=
    Units.inv_eq_of_mul_eq_one_left (by
      rw [hZ, ← exp_add_of_commute (Commute.refl Z).neg_left, neg_add_cancel, exp_zero])
  have hlog (m : ι → ℤ) (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
      seriesLog ℂ (complexBlockLoop (Pi.single · 1) L G (torusBlockCenter L N c.site) c.dir m) =
        if ∀ ν, ν ≠ c.dir → m ν = 0 then 0 else -Z := by
    rw [complexBlockLoop_of_pivot hL c hG hm]
    split_ifs
    · exact seriesLog_one ℂ
    · rw [hZi, seriesLog_exp (by rwa [norm_neg])]
  have hcard := card_filter_blockOffsets_axial (ι := ι) hL c.dir
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨c.dir⟩
  have hLd : L ≤ L ^ Fintype.card ι := Nat.le_self_pow (by omega) L
  have hsum : ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      seriesLog ℂ (complexBlockLoop (Pi.single · 1) L G (torusBlockCenter L N c.site) c.dir m) =
        ((L ^ Fintype.card ι - L : ℕ) : ℂ) • (-Z) := by
    rw [Finset.sum_congr rfl hlog, Finset.sum_ite, Finset.sum_const_zero, zero_add,
      Finset.sum_const]
    have hc2 := Finset.card_filter_add_card_filter_not (s := (blockOffsets L :
      Finset (ι → ℤ))) (fun m ↦ ∀ ν, ν ≠ c.dir → m ν = 0)
    rw [hcard, card_blockOffsets] at hc2
    rw [show ((blockOffsets L : Finset (ι → ℤ)).filter
        fun m ↦ ¬∀ ν, ν ≠ c.dir → m ν = 0).card = L ^ Fintype.card ι - L by omega,
      ← Nat.cast_smul_eq_nsmul ℂ]
  have hc : pathHolonomy (Pi.single · 1) G (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true)) = G (pivotLink L N c) := by
    have h := pathHolonomy_replicate_of_pivot hL c hG zero_mem_blockOffsets
    simpa using h
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hLd0 : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := by positivity
  simp only [complexBlockAverage, Units.val_mul, coe_expUnit, hsum, hc, hZ]
  rw [← Complex.coe_smul, smul_smul, ← exp_add_of_commute ((Commute.refl Z).neg_left.smul_left _)]
  congr 1
  have he : ((((L : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * ((L ^ Fintype.card ι - L : ℕ) : ℂ) =
      1 - (((L : ℝ) / (L : ℝ) ^ Fintype.card ι : ℝ) : ℂ) := by
    push_cast [Nat.cast_sub hLd]
    have : ((L : ℂ) ^ Fintype.card ι) ≠ 0 := by exact_mod_cast hLd0.ne'
    field_simp
  rw [he, sub_smul, one_smul, smul_neg]
  abel

/-- **The one-step chart at the identity along the pivot** (odd `L`, `‖X‖ < log 2`):
`f_1(δ_{b₀(c)} X)(c) = (L/L^d) X` exactly. -/
theorem oneStepConstraint_one_single_pivotLink (hL : Odd L) [NeZero L] [Nonempty n]
    (c : LatticeLink (ι → ZMod N) ι) {X : tracelessSubmodule n}
    (hX : ‖(X : Matrix n n ℂ)‖ < Real.log 2) :
    oneStepConstraint L N (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
        (Pi.single (pivotLink L N c) X) c =
      ((((L : ℝ) / (L : ℝ) ^ Fintype.card ι : ℝ) : ℂ)) • X := by
  set b := pivotLink L N c
  set G : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ := fun l ↦
    expUnit (Complex.I • (((Pi.single b X : Form ι n (ι → ZMod (L * N))) l :
      tracelessSubmodule n) : Matrix n n ℂ)) *
      (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) l with hGdef
  have hG : ∀ l, l ≠ b → G l = 1 := fun l hl ↦ by simp [hGdef, Pi.single_eq_of_ne hl]
  have hGb : ((G b : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = exp (Complex.I • (X : Matrix n n ℂ)) := by
    simp [hGdef]
  have hZn : ‖Complex.I • (X : Matrix n n ℂ)‖ < Real.log 2 := by
    rwa [norm_smul, Complex.norm_I, one_mul]
  have hM := coe_complexBlockAverage_of_pivot hL c hG hGb hZn
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨c.dir⟩
  have hs0 : 0 ≤ (L : ℝ) / (L : ℝ) ^ Fintype.card ι := by positivity
  have hs1 : (L : ℝ) / (L : ℝ) ^ Fintype.card ι ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact le_self_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)) (by omega)
  have hsn : ‖((((L : ℝ) / (L : ℝ) ^ Fintype.card ι : ℝ) : ℂ)) •
      (Complex.I • (X : Matrix n n ℂ))‖ < Real.log 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs1) hZn
  apply Subtype.ext
  rw [oneStepConstraint_apply, oneStepRatio, complexBlockAverage_one, inv_one, mul_one]
  change (toTraceless n ((-Complex.I) • seriesLog ℂ
    ((complexBlockAverage L N G c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) : Matrix n n ℂ) = _
  have hc : (-Complex.I) * (((L : ℝ) / (L : ℝ) ^ Fintype.card ι : ℝ) : ℂ) * Complex.I =
      (((L : ℝ) / (L : ℝ) ^ Fintype.card ι : ℝ) : ℂ) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hM, seriesLog_exp hsn, smul_smul, smul_smul, hc, coe_toTraceless, map_smul,
    Matrix.tracelessPartCLM_of_trace_eq_zero X.2, Submodule.coe_smul]

/-- **`m_c(1) = L^{-d}`** (L38548: "equals `L⁻³` at zero", `d = 3`; odd `L`): at the constant field
`1` the pivot coefficient of the one-step derivative is `L^{-d}` times the identity of `𝔰𝔩(n, ℂ)`.
Along the pivot the chart is `X ↦ L^{1-d} X` near `0` (`oneStepConstraint_one_single_pivotLink`),
and `L m_c(1) = ℓ_1(δ_{b₀(c)} ·)(c)`. -/
theorem pivotCoefficient_one (hL : Odd L) [NeZero L] (c : LatticeLink (ι → ZMod N) ι) :
    pivotCoefficient L N (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) c =
      ((L : ℂ) ^ Fintype.card ι)⁻¹ • (1 : tracelessSubmodule n →L[ℂ] tracelessSubmodule n) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  set b := pivotLink L N c
  set ι₁ := ContinuousLinearMap.single ℂ (fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦
    tracelessSubmodule n) b with hι₁
  set π₁ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦
    tracelessSubmodule n) c with hπ₁
  set s : ℂ := (((L : ℝ) / (L : ℝ) ^ Fintype.card ι : ℝ) : ℂ) with hsdef
  have hV1 : ∀ c', (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) ∈
      complexBlockAverageDomain (Matrix n n ℂ) L N c' := fun c' ↦
    one_mem_complexBlockAverageDomain c'
  have hd := (hasStrictFDerivAt_oneStepConstraint_zero _ hV1).hasFDerivAt
  have h1 : HasFDerivAt (fun X : tracelessSubmodule n ↦
      oneStepConstraint L N (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
        (Pi.single b X) c)
      (π₁.comp ((oneStepDerivative L N 1).comp ι₁)) 0 := by
    have hd' : HasFDerivAt (oneStepConstraint L N
        (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)) (oneStepDerivative L N 1)
        (ι₁ 0) := by rw [map_zero]; exact hd
    exact π₁.hasFDerivAt.comp 0 (hd'.comp 0 ι₁.hasFDerivAt)
  have h2 : HasFDerivAt (fun X : tracelessSubmodule n ↦
      oneStepConstraint L N (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
        (Pi.single b X) c) (s • (1 : tracelessSubmodule n →L[ℂ] tracelessSubmodule n)) 0 := by
    refine (s • (1 : tracelessSubmodule n →L[ℂ] tracelessSubmodule n)).hasFDerivAt
      |>.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : tracelessSubmodule n) (Real.log_pos one_lt_two)]
      with X hX
    rw [mem_ball_zero_iff] at hX
    rw [oneStepConstraint_one_single_pivotLink hL c hX]
    rfl
  have heq := h1.unique h2
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hLm : (L : ℂ) • pivotCoefficient L N
      (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) c = s • 1 := by
    rw [← heq]
    exact ContinuousLinearMap.ext fun X ↦ smul_pivotCoefficient_apply _ c X
  calc pivotCoefficient L N (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) c
      = (L : ℂ)⁻¹ • ((L : ℂ) • pivotCoefficient L N
          (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) c) := by
        rw [smul_smul, inv_mul_cancel₀ hL0, one_smul]
    _ = ((L : ℂ) ^ Fintype.card ι)⁻¹ • (1 : tracelessSubmodule n →L[ℂ] tracelessSubmodule n) := by
        rw [hLm, smul_smul, hsdef]
        congr 1
        push_cast
        have : ((L : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ hL0
        field_simp

/-- Scalar multiples of the identity multiply as scalars. -/
theorem smul_one_mul_smul_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (a b : ℂ) :
    (a • (1 : E →L[ℂ] E)) * (b • 1) = (a * b) • 1 :=
  ContinuousLinearMap.ext fun x ↦ by
    change a • (b • x) = (a * b) • x
    rw [smul_smul]

/-- **`L m_c(1)` is a unit** (odd `L`): it is `L^{1-d} ≠ 0` times the identity. -/
theorem isUnit_smul_pivotCoefficient_one (hL : Odd L) [NeZero L]
    (c : LatticeLink (ι → ZMod N) ι) :
    IsUnit ((L : ℂ) • pivotCoefficient L N
      (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) c) := by
  rw [pivotCoefficient_one hL c, smul_smul]
  have ha : (L : ℂ) * ((L : ℂ) ^ Fintype.card ι)⁻¹ ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne L)) (inv_ne_zero (pow_ne_zero _
      (Nat.cast_ne_zero.2 (NeZero.ne L))))
  exact ⟨⟨_, ((L : ℂ) * ((L : ℂ) ^ Fintype.card ι)⁻¹)⁻¹ • 1,
    by rw [smul_one_mul_smul_one, mul_inv_cancel₀ ha, one_smul],
    by rw [smul_one_mul_smul_one, inv_mul_cancel₀ ha, one_smul]⟩, rfl⟩

/-- **The pivot inverse at the identity** `H_1 = (L m_c(1))⁻¹ = L^{d-1}` (odd `L`):
`‖H_1‖ ≤ L^d / L`; at `d ≤ 3` this is the bound `|H_V| ≤ 2L²` of II-41-50 at `V = 1`. -/
theorem norm_pivotInverse_one_le (hL : Odd L) [NeZero L] (c : LatticeLink (ι → ZMod N) ι) :
    ‖pivotInverse L N (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) c‖ ≤
      (L : ℝ) ^ Fintype.card ι / L := by
  obtain ⟨u, hu⟩ := isUnit_smul_pivotCoefficient_one (n := n) (N := N) hL c
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have ha : (L : ℂ) * ((L : ℂ) ^ Fintype.card ι)⁻¹ ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne L)) (inv_ne_zero (pow_ne_zero _
      (Nat.cast_ne_zero.2 (NeZero.ne L))))
  have hinv : pivotInverse L N (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) c =
      ((L : ℂ) * ((L : ℂ) ^ Fintype.card ι)⁻¹)⁻¹ • 1 := by
    rw [pivotInverse, ← hu, Ring.inverse_unit]
    refine Units.inv_eq_of_mul_eq_one_left ?_
    rw [hu, pivotCoefficient_one hL c, smul_smul, smul_one_mul_smul_one, inv_mul_cancel₀ ha,
      one_smul]
  rw [hinv]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  have h1 : ‖(1 : tracelessSubmodule n →L[ℂ] tracelessSubmodule n)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans (le_of_eq ?_)
  rw [mul_one, norm_inv, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  field_simp

/-- **Witness of the chart hypotheses of II-41-50 at `V = 1`**: the one-step chart of the
constant field is holomorphic and bounded by `1` on a ball `sup |B| < r₁` (`r₁ > 0`). With
`isUnit_smul_pivotCoefficient_one` and `norm_pivotInverse_one_le` (`d ≤ 3`) every hypothesis of
`pivotCorrection_contraction` holds at `V = 1`. -/
theorem exists_radius_oneStepConstraint_one [NeZero L] :
    ∃ r₁ > 0, AnalyticOnNhd ℂ (oneStepConstraint L N
        (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)) (Metric.ball 0 r₁) ∧
      ∀ B ∈ Metric.ball (0 : Form ι n (ι → ZMod (L * N))) r₁,
        ‖oneStepConstraint L N (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) B‖ ≤
          1 := by
  have h0 : (fun l ↦ expUnit (Complex.I • (((0 : Form ι n (ι → ZMod (L * N))) l :
      tracelessSubmodule n) : Matrix n n ℂ)) *
        (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) l) = 1 := by
    funext l; simp
  have hA : AnalyticAt ℂ (oneStepConstraint L N
      (1 : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)) 0 := by
    refine analyticAt_oneStepConstraint _ (fun c ↦ ?_) (fun c ↦ ?_)
    · rw [h0]; exact one_mem_complexBlockAverageDomain c
    · rw [oneStepRatio, h0, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
      exact one_pos
  obtain ⟨r, hr, han⟩ := hA.exists_ball_analyticOnNhd
  have hc := hA.continuousAt
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨ε, hε, hεb⟩ := hc 1 one_pos
  refine ⟨min r ε, lt_min hr hε, han.mono (Metric.ball_subset_ball (min_le_left _ _)),
    fun B hB ↦ ?_⟩
  have hB' : dist B 0 < ε := lt_of_lt_of_le (Metric.mem_ball.1 hB) (min_le_right _ _)
  have h := hεb hB'
  rw [dist_eq_norm, oneStepConstraint_zero, sub_zero] at h
  exact h.le

end SinglePivot

end LatticeGauge.LargeField
