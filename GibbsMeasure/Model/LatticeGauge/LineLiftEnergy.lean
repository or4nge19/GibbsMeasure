/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Algebra.BigOperators.Ring.SumProdSq
public import Mathlib.Algebra.Order.Field.GeomSum
public import GibbsMeasure.Mathlib.Analysis.Normed.Group.Basic
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.FiniteOverlap
public import GibbsMeasure.Model.LatticeGauge.OneFormSliceFlat

/-!
# The energy of a lift of coarse data by columns

A **lift by columns** of coarse data `b : R → E` (one datum per coarse row `c`) is the `1`-form
`J₀ b = ∑_c Ψ_c b_c` on the torus `(ℤ/n)^ι`, `Ψ_c` real `1`-forms (the columns). This is the shape
of the local right inverse of the multiscale line averages of T. Bałaban, CMP 99 (1985), 389,
(3.15)–(3.16), built from the profiles `f_m`, `g_m` and the selected bonds as in RS17 (14.3):
there `R` is the set of the bonds of the levels (`LevelBond`), `m_c = L^{j(c)}`, and
`Ψ_c μ x = m f_m(r_μ) ∏_{ν ≠ μ} g_m(r_ν)` in the direction `μ(c)`.

With the three counts of RS17 §14.2 as hypotheses on the columns (each column has one direction;
at every fine link at most two columns are nonzero; the column norms and the transverse
differences are bounded by `36·16^{d-1} m^{d+2}` and `1152·16^{d-2} m^d`):

* **the size of the lift** (`sum_norm_sum_smul_sq_le_of_column`, colour form
  `sum_norm_sq_le_of_euclideanField_eq_sum_smul`, RS17 (14.7)):
  `‖J₀ b‖² ≤ 72·16^{d-1} ∑_c m_c^{d+2} ‖b_c‖²`, i.e. `‖J_{0,j} b‖² ≤ B_d² m_j² ‖b_j‖²_F` on the
  level `j`, `B_d² = 72·16^{d-1}`;
* **the curl energy of the lift** (`sum_norm_torusCurl_sum_smul_sq_le`, colour form
  `sum_norm_covariantCurlMatrix_one_mulVec_sq_le_of_euclideanField_eq_sum_smul`, RS17 (14.9)):
  `½ ∑ ‖curl J₀ b‖² ≤ K_d ∑_c m_c^d ‖b_c‖² = K_d ‖b‖²_F`, `K_d = 16 d + 9216 d 16^{d-1}`
  (`oneFormLiftConst`, RS17 (14.6)); `½` because the curl matrix lists both orientations of each
  plaquette;
* **the curl energy of the Neumann-corrected lift** `J₀ ∑_{r < N} (-E)^r` (RS17 (14.13);
  `sum_norm_covariantCurlMatrix_one_mulVec_sq_le_of_sum_neg_pow_of_two_le`): if `E` is linear with
  `‖E x‖²_F ≤ L⁻² ‖x‖²_F` (RS17 (14.12)) and `L ≥ 2`, then `½ ‖C v‖² ≤ K_d (L/(L-1))² ‖b‖²_F` for
  every `N`; the weighted Neumann bound is `sum_mul_norm_sum_neg_pow_apply_sq_le`.

The constants depend only on the dimension: not on the volume, the depth or the domains.
A column of product form `m ∏_ν φ_ν(x_ν - B_ν)` (RS17 (14.3)) has the column bounds as soon as
its torus profiles have the one-dimensional bounds of RS17 (14.1)–(14.2)
(`sum_sq_le_and_sum_add_single_sub_sq_le_of_prod`).
The unit columns (the single links, the level-zero columns of RS17 (14.3)) satisfy all the
hypotheses with `m = 1` (`exists_column_hyps_unit`).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {R : Type*} [Fintype R]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The constant of the curl energy of the lift** (RS17 (14.6)): `K_d = 16 d + 9216 d 16^{d-1}`,
a dimensional constant. -/
noncomputable def oneFormLiftConst (d : ℕ) : ℝ :=
  16 * d + 9216 * d * 16 ^ (d - 1)

theorem oneFormLiftConst_nonneg (d : ℕ) : 0 ≤ oneFormLiftConst d := by
  unfold oneFormLiftConst
  positivity

/-! ### The size of the lift -/

/-- **The size of a lift by columns** (RS17 (14.7)): if at every link at most two columns are
nonzero and `∑ Ψ_c² ≤ 36·16^{d-1} m_c^{d+2}`, then
`∑_{μ,x} ‖∑_c Ψ_c(μ, x) b_c‖² ≤ 72·16^{d-1} ∑_c m_c^{d+2} ‖b_c‖²`. -/
theorem sum_norm_sum_smul_sq_le_of_column (Ψ : R → ι → (ι → ZMod n) → ℝ) (m : R → ℝ)
    (hover : ∀ μ x, #{c | Ψ c μ x ≠ 0} ≤ 2)
    (hcol : ∀ c, ∑ μ, ∑ x, Ψ c μ x ^ 2 ≤
      36 * 16 ^ (Fintype.card ι - 1) * m c ^ (Fintype.card ι + 2))
    (b : R → E) :
    ∑ μ, ∑ x, ‖∑ c, Ψ c μ x • b c‖ ^ 2 ≤
      72 * 16 ^ (Fintype.card ι - 1) * ∑ c, m c ^ (Fintype.card ι + 2) * ‖b c‖ ^ 2 := by
  have h := sum_norm_sum_smul_sq_le (univ : Finset (ι × (ι → ZMod n)))
    (fun c p ↦ Ψ c p.1 p.2) b (N := 2) fun p _ ↦ hover p.1 p.2
  rw [← Fintype.sum_prod_type']
  refine h.trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun c _ ↦ ?_
  have hc := hcol c
  rw [← Fintype.sum_prod_type'] at hc
  calc ((2 : ℕ) : ℝ) * (‖b c‖ ^ 2 * ∑ p : ι × (ι → ZMod n), Ψ c p.1 p.2 ^ 2)
      ≤ 2 * (‖b c‖ ^ 2 * (36 * 16 ^ (Fintype.card ι - 1) * m c ^ (Fintype.card ι + 2))) := by
        push_cast
        gcongr
    _ = 72 * 16 ^ (Fintype.card ι - 1) * (m c ^ (Fintype.card ι + 2) * ‖b c‖ ^ 2) := by ring

/-! ### The curl energy of the lift -/

/-- The transverse differences of a lift by columns: `Δ_ν (∑_c Ψ_c b_c)_μ = ∑_c (Δ_ν Ψ_c)_μ b_c`,
`‖·‖²` summed over `x` is at most `4 K' ∑_{c, μ(c) = μ} m_c^d ‖b_c‖²` if `ν ≠ μ`. -/
theorem sum_norm_sum_smul_add_single_sub_sq_le (Ψ : R → ι → (ι → ZMod n) → ℝ) (dir : R → ι)
    (m : R → ℝ) {K' : ℝ} (hdir : ∀ c μ x, μ ≠ dir c → Ψ c μ x = 0)
    (hover : ∀ μ x, #{c | Ψ c μ x ≠ 0} ≤ 2)
    (hdiff : ∀ c ν, ν ≠ dir c →
      ∑ x, (Ψ c (dir c) (x + Pi.single ν 1) - Ψ c (dir c) x) ^ 2 ≤ K' * m c ^ Fintype.card ι)
    (b : R → E) {μ ν : ι} (hνμ : ν ≠ μ) :
    ∑ x, ‖∑ c, Ψ c μ (x + Pi.single ν 1) • b c - ∑ c, Ψ c μ x • b c‖ ^ 2 ≤
      4 * K' * ∑ c, if dir c = μ then m c ^ Fintype.card ι * ‖b c‖ ^ 2 else 0 := by
  set Φ : R → (ι → ZMod n) → ℝ := fun c x ↦ Ψ c μ (x + Pi.single ν 1) - Ψ c μ x with hΦ
  have hsplit : ∀ x, ∑ c, Ψ c μ (x + Pi.single ν 1) • b c - ∑ c, Ψ c μ x • b c =
      ∑ c, Φ c x • b c := fun x ↦ by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun c _ ↦ (sub_smul _ _ _).symm
  have hover' : ∀ x ∈ (univ : Finset (ι → ZMod n)), #{c | Φ c x ≠ 0} ≤ 4 := by
    intro x _
    classical
    have hsub : (univ.filter fun c ↦ Φ c x ≠ 0) ⊆
        (univ.filter fun c ↦ Ψ c μ (x + Pi.single ν 1) ≠ 0) ∪
          (univ.filter fun c ↦ Ψ c μ x ≠ 0) := by
      intro c hc
      rw [mem_union, mem_filter, mem_filter]
      rw [mem_filter] at hc
      by_contra h
      simp only [mem_univ, true_and, not_or, not_not] at h
      exact hc.2 (by rw [hΦ]; simp only [h.1, h.2, sub_zero])
    have h1 := hover μ (x + Pi.single ν 1)
    have h2 := hover μ x
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  have key : ∀ c, ‖b c‖ ^ 2 * ∑ x, Φ c x ^ 2 ≤
      K' * (if dir c = μ then m c ^ Fintype.card ι * ‖b c‖ ^ 2 else 0) := by
    intro c
    split_ifs with hc
    · have h := hdiff c ν (hc ▸ hνμ)
      rw [hc] at h
      calc ‖b c‖ ^ 2 * ∑ x, Φ c x ^ 2 ≤ ‖b c‖ ^ 2 * (K' * m c ^ Fintype.card ι) :=
            mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = K' * (m c ^ Fintype.card ι * ‖b c‖ ^ 2) := by ring
    · have h0 : ∀ x, Φ c x = 0 := fun x ↦ by
        simp only [hΦ, hdir c μ _ (Ne.symm hc), sub_self]
      simp [h0]
  simp only [hsplit]
  refine (sum_norm_sum_smul_sq_le univ Φ b hover').trans ?_
  calc ((4 : ℕ) : ℝ) * ∑ c, ‖b c‖ ^ 2 * ∑ x, Φ c x ^ 2
      ≤ 4 * ∑ c, K' * (if dir c = μ then m c ^ Fintype.card ι * ‖b c‖ ^ 2 else 0) := by
        push_cast
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun c _ ↦ key c) (by norm_num)
    _ = 4 * K' * ∑ c, if dir c = μ then m c ^ Fintype.card ι * ‖b c‖ ^ 2 else 0 := by
        rw [← mul_sum, mul_assoc]

/-- **The curl energy of a lift by columns** (RS17 (14.8)–(14.9)): if every column has the single
direction `dir c`, at every link at most two columns are nonzero, and every transverse difference
of a column has `∑ₓ (Δ_ν Ψ_c)² ≤ 1152·16^{d-2} m_c^d`, then
`½ ∑_{μ,ν,x} ‖curl (∑_c Ψ_c b_c)‖² ≤ K_d ∑_c m_c^d ‖b_c‖²`. -/
theorem sum_norm_torusCurl_sum_smul_sq_le (Ψ : R → ι → (ι → ZMod n) → ℝ) (dir : R → ι)
    (m : R → ℝ) (hm : ∀ c, 0 ≤ m c) (hdir : ∀ c μ x, μ ≠ dir c → Ψ c μ x = 0)
    (hover : ∀ μ x, #{c | Ψ c μ x ≠ 0} ≤ 2)
    (hdiff : ∀ c ν, ν ≠ dir c → ∑ x, (Ψ c (dir c) (x + Pi.single ν 1) - Ψ c (dir c) x) ^ 2 ≤
      1152 * 16 ^ (Fintype.card ι - 2) * m c ^ Fintype.card ι)
    (b : R → E) :
    (1 / 2) * ∑ μ, ∑ ν, ∑ x, ‖torusCurl (fun μ x ↦ ∑ c, Ψ c μ x • b c) μ ν x‖ ^ 2 ≤
      oneFormLiftConst (Fintype.card ι) * ∑ c, m c ^ Fintype.card ι * ‖b c‖ ^ 2 := by
  set K' : ℝ := 1152 * 16 ^ (Fintype.card ι - 2)
  set A : ι → (ι → ZMod n) → E := fun μ x ↦ ∑ c, Ψ c μ x • b c with hA
  set F : ι → ℝ := fun μ ↦ ∑ c, if dir c = μ then m c ^ Fintype.card ι * ‖b c‖ ^ 2 else 0 with hF
  set W : ℝ := ∑ c, m c ^ Fintype.card ι * ‖b c‖ ^ 2 with hW
  have hF0 : ∀ μ, 0 ≤ F μ := fun μ ↦ sum_nonneg fun c _ ↦ by
    split_ifs
    · exact mul_nonneg (pow_nonneg (hm c) _) (sq_nonneg _)
    · exact le_rfl
  have hK' : 0 ≤ K' := by positivity
  -- the differences of the components, zero on the diagonal
  set D : ι → ι → ℝ := fun σ τ ↦
    if σ = τ then 0 else ∑ x, ‖A τ (x + Pi.single σ 1) - A τ x‖ ^ 2 with hD
  have hDle : ∀ σ τ, D σ τ ≤ 4 * K' * F τ := fun σ τ ↦ by
    simp only [hD]
    split_ifs with h
    · exact mul_nonneg (by positivity) (hF0 τ)
    · exact sum_norm_sum_smul_add_single_sub_sq_le Ψ dir m hdir hover hdiff b h
  have hcurl : ∀ μ ν, ∑ x, ‖torusCurl A μ ν x‖ ^ 2 ≤ 2 * D μ ν + 2 * D ν μ := fun μ ν ↦ by
    by_cases h : μ = ν
    · subst h
      have h0 : D μ μ = 0 := by simp [hD]
      simp [torusCurl, h0]
    · simp only [hD, h, Ne.symm h, ite_false]
      exact sum_norm_sub_sq_le_two_mul_add univ _ _
  have hsumF : ∑ μ, F μ = W := by
    simp only [hF]
    rw [sum_comm]
    exact sum_congr rfl fun c _ ↦ by rw [sum_ite_eq]; simp
  have hW0 : 0 ≤ W := hsumF ▸ sum_nonneg fun μ _ ↦ hF0 μ
  have htot : ∑ μ, ∑ ν, ∑ x, ‖torusCurl A μ ν x‖ ^ 2 ≤ 16 * K' * Fintype.card ι * W := by
    calc ∑ μ, ∑ ν, ∑ x, ‖torusCurl A μ ν x‖ ^ 2
        ≤ ∑ μ, ∑ ν, (8 * K' * F ν + 8 * K' * F μ) := sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦
          (hcurl μ ν).trans (by linarith [hDle μ ν, hDle ν μ])
      _ = 16 * K' * Fintype.card ι * W := by
          simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, hsumF]
          ring
  have hpow : (16 : ℝ) ^ (Fintype.card ι - 2) ≤ 16 ^ (Fintype.card ι - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hconst : 8 * K' * Fintype.card ι ≤ oneFormLiftConst (Fintype.card ι) := by
    unfold oneFormLiftConst
    have := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 9216 * Fintype.card ι)
    simp only [K']
    nlinarith
  calc (1 / 2) * ∑ μ, ∑ ν, ∑ x, ‖torusCurl A μ ν x‖ ^ 2
      ≤ (1 / 2) * (16 * K' * Fintype.card ι * W) := by gcongr
    _ = 8 * K' * Fintype.card ι * W := by ring
    _ ≤ oneFormLiftConst (Fintype.card ι) * W := mul_le_mul_of_nonneg_right hconst hW0

/-! ### The colour form -/

section Colour

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

omit [DecidableEq κ] in
/-- **The size of a lift by columns, colour form** (RS17 (14.7)): for a colour `1`-form `v` with
`v(x, μ) = ∑_c Ψ_c(μ, x) b_c`, `‖v‖² ≤ 72·16^{d-1} ∑_c m_c^{d+2} ‖b_c‖²`. -/
theorem sum_norm_sq_le_of_euclideanField_eq_sum_smul (Ψ : R → ι → (ι → ZMod n) → ℝ)
    (m : R → ℝ) (hover : ∀ μ x, #{c | Ψ c μ x ≠ 0} ≤ 2)
    (hcol : ∀ c, ∑ μ, ∑ x, Ψ c μ x ^ 2 ≤
      36 * 16 ^ (Fintype.card ι - 1) * m c ^ (Fintype.card ι + 2))
    (b : R → 𝔼) (v : ((ι → ZMod n) × ι) × κ → ℂ)
    (hv : ∀ x μ, euclideanField v (x, μ) = ∑ c, Ψ c μ x • b c) :
    ∑ p, ‖v p‖ ^ 2 ≤
      72 * 16 ^ (Fintype.card ι - 1) * ∑ c, m c ^ (Fintype.card ι + 2) * ‖b c‖ ^ 2 := by
  rw [sum_norm_sq_eq_sum_norm_link_sq]
  simp only [hv]
  exact sum_norm_sum_smul_sq_le_of_column Ψ m hover hcol b

/-- **The curl energy of a lift by columns, colour form** (RS17 (14.9)): for a colour `1`-form `v`
with `v(x, μ) = ∑_c Ψ_c(μ, x) b_c`, `½ ‖C v‖² ≤ K_d ∑_c m_c^d ‖b_c‖²`, `C` the flat curl. -/
theorem sum_norm_covariantCurlMatrix_one_mulVec_sq_le_of_euclideanField_eq_sum_smul
    (Ψ : R → ι → (ι → ZMod n) → ℝ) (dir : R → ι) (m : R → ℝ) (hm : ∀ c, 0 ≤ m c)
    (hdir : ∀ c μ x, μ ≠ dir c → Ψ c μ x = 0) (hover : ∀ μ x, #{c | Ψ c μ x ≠ 0} ≤ 2)
    (hdiff : ∀ c ν, ν ≠ dir c → ∑ x, (Ψ c (dir c) (x + Pi.single ν 1) - Ψ c (dir c) x) ^ 2 ≤
      1152 * 16 ^ (Fintype.card ι - 2) * m c ^ Fintype.card ι)
    (b : R → 𝔼) (v : ((ι → ZMod n) × ι) × κ → ℂ)
    (hv : ∀ x μ, euclideanField v (x, μ) = ∑ c, Ψ c μ x • b c) :
    (1 / 2) * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ v) p‖ ^ 2 ≤
      oneFormLiftConst (Fintype.card ι) * ∑ c, m c ^ Fintype.card ι * ‖b c‖ ^ 2 := by
  rw [sum_norm_sq_eq_sum_norm_plaquette_sq]
  simp only [euclideanField_covariantCurlMatrix_one_mulVec]
  have hA : (fun μ x ↦ euclideanField v (x, μ)) = fun μ x ↦ ∑ c, Ψ c μ x • b c :=
    funext fun μ ↦ funext fun x ↦ hv x μ
  rw [hA]
  exact sum_norm_torusCurl_sum_smul_sq_le Ψ dir m hm hdir hover hdiff b

end Colour

/-! ### The unit columns -/

/-- **The unit columns satisfy the hypotheses** (witness; the level-zero columns of RS17 (14.3)):
the columns `Ψ_{(μ₀, x₀)} = 1_{(μ₀, x₀)}` of the single links, with `m = 1`. -/
theorem exists_column_hyps_unit :
    ∃ Ψ : ι × (ι → ZMod n) → ι → (ι → ZMod n) → ℝ, ∃ dir : ι × (ι → ZMod n) → ι,
      (∀ c, Ψ c c.1 c.2 = 1) ∧ (∀ c μ x, μ ≠ dir c → Ψ c μ x = 0) ∧
      (∀ μ x, #{c | Ψ c μ x ≠ 0} ≤ 2) ∧
      (∀ c, ∑ μ, ∑ x, Ψ c μ x ^ 2 ≤ 36 * 16 ^ (Fintype.card ι - 1) * 1 ^ (Fintype.card ι + 2)) ∧
      (∀ c ν, ν ≠ dir c → ∑ x, (Ψ c (dir c) (x + Pi.single ν 1) - Ψ c (dir c) x) ^ 2 ≤
        1152 * 16 ^ (Fintype.card ι - 2) * 1 ^ Fintype.card ι) := by
  refine ⟨fun c μ x ↦ if μ = c.1 ∧ x = c.2 then 1 else 0, Prod.fst, fun c ↦ by simp,
    fun c μ x h ↦ by simp [h], fun μ x ↦ ?_, fun c ↦ ?_, fun c ν _ ↦ ?_⟩
  · refine (card_le_card fun c hc ↦ ?_).trans (card_singleton (μ, x)).le |>.trans (by norm_num)
    simp only [mem_filter, mem_univ, true_and, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at hc
    rw [mem_singleton, Prod.ext_iff]
    exact ⟨hc.1.symm, hc.2.symm⟩
  · have h1 : ∑ μ, ∑ x, (if μ = c.1 ∧ x = c.2 then (1 : ℝ) else 0) ^ 2 = 1 := by
      simp only [ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rw [sum_eq_single c.1 (fun μ _ h ↦ by simp [h]) (by simp)]
      simp
    rw [h1, one_pow, mul_one]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  · set f : (ι → ZMod n) → ℝ := fun x ↦ if x = c.2 then 1 else 0 with hf
    have hs : ∀ y : ι → ZMod n, ∑ x, (if x + y = c.2 then (1 : ℝ) else 0) ^ 2 = 1 := by
      intro y
      rw [sum_eq_single (c.2 - y) (fun x _ h ↦ by
        rw [ite_eq_right_iff.2 fun h' ↦ absurd (eq_sub_of_add_eq h') h]; norm_num) (by simp)]
      simp
    have h2 := sum_norm_sub_sq_le_two_mul_add (E := ℝ) univ
      (fun x ↦ if x + Pi.single ν 1 = c.2 then (1 : ℝ) else 0)
      (fun x ↦ if x + 0 = c.2 then 1 else 0)
    simp only [Real.norm_eq_abs, sq_abs, hs] at h2
    simp only [true_and, add_zero] at h2 ⊢
    refine h2.trans ?_
    rw [one_pow, mul_one]
    have : (1 : ℝ) ≤ 16 ^ (Fintype.card ι - 2) := one_le_pow₀ (by norm_num)
    linarith

/-! ### Columns of product form -/

/-- **The bounds of a column of product form** (RS17 (14.3); the column norm in the proof of
(14.7), and (14.8)): for `m > 0` and torus profiles `φ ν : ℤ/n → ℝ` with `∑ φ_{μ₀}² ≤ 36 m` (the
normal profile) and, for `ν ≠ μ₀`, `∑ φ_ν² ≤ 16 m`, `∑ (φ_ν(s + 1) - φ_ν(s))² ≤ 32 / m` (the
transverse profiles), the column `Ψ x = m ∏_ν φ_ν(x_ν - B_ν)` has `∑ Ψ² ≤ 36·16^{d-1} m^{d+2}`
and, for `ν ≠ μ₀`, `∑ (Ψ(x + e_ν) - Ψ(x))² ≤ 1152·16^{d-2} m^d`. -/
theorem sum_sq_le_and_sum_add_single_sub_sq_le_of_prod {m : ℝ} (hm : 0 < m) (μ₀ : ι)
    (B : ι → ZMod n) (φ : ι → ZMod n → ℝ) (h0 : ∑ s, φ μ₀ s ^ 2 ≤ 36 * m)
    (h1 : ∀ ν, ν ≠ μ₀ → ∑ s, φ ν s ^ 2 ≤ 16 * m)
    (h2 : ∀ ν, ν ≠ μ₀ → ∑ s, (φ ν (s + 1) - φ ν s) ^ 2 ≤ 32 / m) :
    ∑ x : ι → ZMod n, (m * ∏ i, φ i (x i - B i)) ^ 2 ≤
        36 * 16 ^ (Fintype.card ι - 1) * m ^ (Fintype.card ι + 2) ∧
      ∀ ν, ν ≠ μ₀ → ∑ x : ι → ZMod n, (m * ∏ i, φ i ((x + Pi.single ν 1 : ι → ZMod n) i - B i) -
        m * ∏ i, φ i (x i - B i)) ^ 2 ≤ 1152 * 16 ^ (Fintype.card ι - 2) * m ^ Fintype.card ι := by
  set ψ : ι → ZMod n → ℝ := fun i s ↦ φ i (s - B i) with hψ
  have hsq : ∀ i, ∑ s, ψ i s ^ 2 = ∑ s, φ i s ^ 2 := fun i ↦
    Fintype.sum_equiv (Equiv.subRight (B i)) _ _ fun s ↦ rfl
  have hdq : ∀ i, ∑ s, (ψ i (s + 1) - ψ i s) ^ 2 = ∑ s, (φ i (s + 1) - φ i s) ^ 2 := fun i ↦
    Fintype.sum_equiv (Equiv.subRight (B i)) _ _ fun s ↦ by
      simp only [hψ, Equiv.subRight_apply, add_sub_right_comm]
  have hnn : ∀ i, 0 ≤ ∑ s, φ i s ^ 2 := fun i ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨μ₀⟩
  have hprod : ∀ t : Finset ι, μ₀ ∉ t → ∏ i ∈ t, ∑ s, φ i s ^ 2 ≤ (16 * m) ^ t.card := by
    intro t ht
    rw [← prod_const]
    exact prod_le_prod₀ (fun i _ ↦ hnn i) fun i hi ↦ h1 i fun h ↦ ht (h ▸ hi)
  constructor
  · have e : ∑ x : ι → ZMod n, (m * ∏ i, φ i (x i - B i)) ^ 2 =
        m ^ 2 * ((∑ s, φ μ₀ s ^ 2) * ∏ i ∈ univ.erase μ₀, ∑ s, φ i s ^ 2) := by
      simp only [mul_pow, ← mul_sum]
      rw [Fintype.sum_prod_sq ψ, mul_prod_erase univ (fun i ↦ ∑ s, φ i s ^ 2) (mem_univ μ₀)]
      simp only [hsq]
    rw [e]
    have hb := hprod (univ.erase μ₀) (notMem_erase μ₀ univ)
    rw [card_erase_of_mem (mem_univ μ₀), card_univ] at hb
    calc m ^ 2 * ((∑ s, φ μ₀ s ^ 2) * ∏ i ∈ univ.erase μ₀, ∑ s, φ i s ^ 2)
        ≤ m ^ 2 * (36 * m * (16 * m) ^ (Fintype.card ι - 1)) := by
          gcongr
      _ = 36 * 16 ^ (Fintype.card ι - 1) * m ^ (Fintype.card ι + 2) := by
          rw [show Fintype.card ι + 2 = (Fintype.card ι - 1) + 3 by omega, pow_add, mul_pow]
          ring
  · intro ν hν
    have hmem : μ₀ ∈ univ.erase ν := mem_erase.2 ⟨Ne.symm hν, mem_univ _⟩
    have e : ∑ x : ι → ZMod n, (m * ∏ i, φ i ((x + Pi.single ν 1 : ι → ZMod n) i - B i) -
        m * ∏ i, φ i (x i - B i)) ^ 2 = m ^ 2 * ((∑ s, (φ ν (s + 1) - φ ν s) ^ 2) *
          ((∑ s, φ μ₀ s ^ 2) * ∏ i ∈ (univ.erase ν).erase μ₀, ∑ s, φ i s ^ 2)) := by
      simp only [← mul_sub, mul_pow, ← mul_sum]
      rw [Fintype.sum_prod_add_single_sub_prod_sq ψ ν 1, hdq,
        mul_prod_erase (univ.erase ν) (fun i ↦ ∑ s, φ i s ^ 2) hmem]
      simp only [hsq]
    rw [e]
    have hb := hprod ((univ.erase ν).erase μ₀) (notMem_erase μ₀ _)
    rw [card_erase_of_mem hmem, card_erase_of_mem (mem_univ ν), card_univ] at hb
    have hd2 : 2 ≤ Fintype.card ι := by
      have := card_le_univ (univ.erase ν)
      rw [card_erase_of_mem (mem_univ ν)] at this
      have h' := card_pos.2 ⟨μ₀, hmem⟩
      rw [card_erase_of_mem (mem_univ ν), card_univ] at h'
      omega
    calc m ^ 2 * ((∑ s, (φ ν (s + 1) - φ ν s) ^ 2) *
          ((∑ s, φ μ₀ s ^ 2) * ∏ i ∈ (univ.erase ν).erase μ₀, ∑ s, φ i s ^ 2))
        ≤ m ^ 2 * (32 / m * (36 * m * (16 * m) ^ (Fintype.card ι - 1 - 1))) := by
          gcongr
          exact h2 ν hν
      _ = 1152 * 16 ^ (Fintype.card ι - 2) * m ^ Fintype.card ι := by
          rw [show Fintype.card ι - 1 - 1 = Fintype.card ι - 2 by omega]
          rw [show m ^ Fintype.card ι = m ^ 2 * m ^ (Fintype.card ι - 2) by
            rw [← pow_add]; congr 1; omega, mul_pow]
          field_simp
          ring

/-! ### The Neumann-corrected lift -/

section Neumann

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

omit [DecidableEq ι] [NeZero n] [DecidableEq κ] in
/-- **The partial Neumann sums in the weighted norm**: if `‖E x‖_F ≤ q ‖x‖_F` with `0 ≤ q < 1`,
`‖x‖²_F = ∑_c m_c^d ‖x_c‖²`, then `‖∑_{r < N} (-E)^r b‖²_F ≤ (1 - q)⁻² ‖b‖²_F` for every `N`
(the triangle inequality in `ℓ²` and Mathlib's `geom_sum_Ico_le_of_lt_one`). -/
theorem sum_mul_norm_sum_neg_pow_apply_sq_le (m : R → ℝ) (hm : ∀ c, 0 ≤ m c) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (E : Module.End ℂ (R → 𝔼))
    (hE : ∀ x, ∑ c, m c ^ Fintype.card ι * ‖E x c‖ ^ 2 ≤
      q ^ 2 * ∑ c, m c ^ Fintype.card ι * ‖x c‖ ^ 2) (N : ℕ) (b : R → 𝔼) :
    ∑ c, m c ^ Fintype.card ι * ‖(∑ r ∈ range N, ((-E) ^ r) b) c‖ ^ 2 ≤
      ((1 - q)⁻¹) ^ 2 * ∑ c, m c ^ Fintype.card ι * ‖b c‖ ^ 2 := by
  set ω : (R → 𝔼) → PiLp 2 (fun _ : R ↦ 𝔼) := fun x ↦
    WithLp.toLp 2 fun c ↦ Real.sqrt (m c ^ Fintype.card ι) • x c with hωdef
  have hω : ∀ x, ‖ω x‖ ^ 2 = ∑ c, m c ^ Fintype.card ι * ‖x c‖ ^ 2 := fun x ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [hωdef, PiLp.toLp_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (pow_nonneg (hm c) _)]
  have hωsum : ∀ (s : Finset ℕ) (f : ℕ → R → 𝔼), ω (∑ r ∈ s, f r) = ∑ r ∈ s, ω (f r) :=
    fun s f ↦ by
      simp only [hωdef, ← WithLp.toLp_sum]
      congr 1
      funext c
      rw [Finset.sum_apply, Finset.sum_apply, smul_sum]
  have hωneg : ∀ x, ‖ω (-x)‖ = ‖ω x‖ := fun x ↦ by
    have : ω (-x) = -ω x := by
      simp only [hωdef, ← WithLp.toLp_neg]
      congr 1
      funext c
      simp
    rw [this, norm_neg]
  have hωE : ∀ x, ‖ω (E x)‖ ≤ q * ‖ω x‖ := fun x ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hq0 (norm_nonneg _))).1 ?_
    rw [mul_pow, hω, hω]
    exact hE x
  have hpow : ∀ r : ℕ, ‖ω (((-E) ^ r) b)‖ ≤ q ^ r * ‖ω b‖ := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', Module.End.mul_apply, LinearMap.neg_apply, hωneg, pow_succ, mul_assoc]
      exact (hωE _).trans (mul_le_mul_of_nonneg_left ih hq0) |>.trans_eq (by ring)
  have hgeom : ∑ r ∈ range N, q ^ r ≤ (1 - q)⁻¹ := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hq0 hq1
    rwa [← range_eq_Ico, pow_zero, one_div] at h
  have hnorm : ‖ω (∑ r ∈ range N, ((-E) ^ r) b)‖ ≤ (1 - q)⁻¹ * ‖ω b‖ := by
    rw [hωsum]
    calc ‖∑ r ∈ range N, ω (((-E) ^ r) b)‖ ≤ ∑ r ∈ range N, ‖ω (((-E) ^ r) b)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ r ∈ range N, q ^ r * ‖ω b‖ := sum_le_sum fun r _ ↦ hpow r
      _ = (∑ r ∈ range N, q ^ r) * ‖ω b‖ := by rw [sum_mul]
      _ ≤ (1 - q)⁻¹ * ‖ω b‖ := mul_le_mul_of_nonneg_right hgeom (norm_nonneg _)
  rw [← hω, ← hω, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- **The curl energy of the Neumann-corrected lift** (RS17 (14.13), abstract form): for a lift by
columns `J₀` as in (14.9) and a linear `E` with `‖E x‖_F ≤ q ‖x‖_F`, `0 ≤ q < 1`, the `1`-form
`v = J₀ ∑_{r < N} (-E)^r b` has `½ ‖C v‖² ≤ K_d (1 - q)⁻² ‖b‖²_F` for every `N`. -/
theorem sum_norm_covariantCurlMatrix_one_mulVec_sq_le_of_sum_neg_pow
    (Ψ : R → ι → (ι → ZMod n) → ℝ) (dir : R → ι) (m : R → ℝ) (hm : ∀ c, 0 ≤ m c)
    (hdir : ∀ c μ x, μ ≠ dir c → Ψ c μ x = 0) (hover : ∀ μ x, #{c | Ψ c μ x ≠ 0} ≤ 2)
    (hdiff : ∀ c ν, ν ≠ dir c → ∑ x, (Ψ c (dir c) (x + Pi.single ν 1) - Ψ c (dir c) x) ^ 2 ≤
      1152 * 16 ^ (Fintype.card ι - 2) * m c ^ Fintype.card ι)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (E : Module.End ℂ (R → 𝔼))
    (hE : ∀ x, ∑ c, m c ^ Fintype.card ι * ‖E x c‖ ^ 2 ≤
      q ^ 2 * ∑ c, m c ^ Fintype.card ι * ‖x c‖ ^ 2) (N : ℕ) (b : R → 𝔼)
    (v : ((ι → ZMod n) × ι) × κ → ℂ)
    (hv : ∀ x μ, euclideanField v (x, μ) = ∑ c, Ψ c μ x • (∑ r ∈ range N, ((-E) ^ r) b) c) :
    (1 / 2) * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ v) p‖ ^ 2 ≤
      oneFormLiftConst (Fintype.card ι) * ((1 - q)⁻¹) ^ 2 *
        ∑ c, m c ^ Fintype.card ι * ‖b c‖ ^ 2 := by
  refine (sum_norm_covariantCurlMatrix_one_mulVec_sq_le_of_euclideanField_eq_sum_smul Ψ dir m hm
    hdir hover hdiff _ v hv).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_mul_norm_sum_neg_pow_apply_sq_le m hm hq0 hq1 E hE N b)
    (oneFormLiftConst_nonneg _)

/-- **The curl energy of the Neumann-corrected lift** (RS17 (14.13)): with the error bound
`‖E x‖²_F ≤ L⁻² ‖x‖²_F` of RS17 (14.12) and `L ≥ 2`, `v = J₀ ∑_{r < N} (-E)^r b` has
`½ ‖C v‖² ≤ K_d (L / (L - 1))² ‖b‖²_F` for every `N` (in particular `N = k + 1`, where
`∑_{r ≤ k} (-E)^r = (1 + E)⁻¹` for the nilpotent `E` of RS17 (14.5)). -/
theorem sum_norm_covariantCurlMatrix_one_mulVec_sq_le_of_sum_neg_pow_of_two_le
    (Ψ : R → ι → (ι → ZMod n) → ℝ) (dir : R → ι) (m : R → ℝ) (hm : ∀ c, 0 ≤ m c)
    (hdir : ∀ c μ x, μ ≠ dir c → Ψ c μ x = 0) (hover : ∀ μ x, #{c | Ψ c μ x ≠ 0} ≤ 2)
    (hdiff : ∀ c ν, ν ≠ dir c → ∑ x, (Ψ c (dir c) (x + Pi.single ν 1) - Ψ c (dir c) x) ^ 2 ≤
      1152 * 16 ^ (Fintype.card ι - 2) * m c ^ Fintype.card ι)
    {L : ℕ} (hL : 2 ≤ L) (E : Module.End ℂ (R → 𝔼))
    (hE : ∀ x, ∑ c, m c ^ Fintype.card ι * ‖E x c‖ ^ 2 ≤
      ((L : ℝ) ^ 2)⁻¹ * ∑ c, m c ^ Fintype.card ι * ‖x c‖ ^ 2) (N : ℕ) (b : R → 𝔼)
    (v : ((ι → ZMod n) × ι) × κ → ℂ)
    (hv : ∀ x μ, euclideanField v (x, μ) = ∑ c, Ψ c μ x • (∑ r ∈ range N, ((-E) ^ r) b) c) :
    (1 / 2) * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ v) p‖ ^ 2 ≤
      oneFormLiftConst (Fintype.card ι) * ((L : ℝ) / (L - 1)) ^ 2 *
        ∑ c, m c ^ Fintype.card ι * ‖b c‖ ^ 2 := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hq : (1 - (L : ℝ)⁻¹)⁻¹ = (L : ℝ) / (L - 1) := by
    field_simp
  have h := sum_norm_covariantCurlMatrix_one_mulVec_sq_le_of_sum_neg_pow Ψ dir m hm hdir hover
    hdiff (q := (L : ℝ)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) E
    (fun x ↦ by rw [inv_pow]; exact hE x) N b v hv
  rwa [hq] at h

end Neumann

end LatticeGauge.Multiscale
