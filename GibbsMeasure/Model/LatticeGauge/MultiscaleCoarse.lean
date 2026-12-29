/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreen
public import GibbsMeasure.Model.LatticeGauge.CellPathAverage
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.AccretiveInverse

/-!
# The coarse operators `Q' G' Q'*` and `Q' G'² Q'*`: Theorem 3.2

On the torus with nested domains of blocks, `G' = (Ω₀ (Δ_U + Q'* a Q') Ω₀)⁻¹` is the multiscale
Green function with Dirichlet conditions outside `S = Ω₀` (`multiscaleOperatorOn`) and `Q'` an
averaging of the cells (`IsCellAverage`; the transported block sum, block-mean form). The coarse
operators live on the corners of the cells in `S`, with a colour (`CornerIndex`): `Q' G' Q'*`
(`cornerGreen`) and `Q' G'² Q'*` (`cornerGreenSq`), the operators of T. Bałaban, CMP 99 (1985),
389, (3.25) and Theorem 3.2 (CMP 96 (1984), Proposition 2.3, at `U = 1`). All bounds are in `L²`
and uniform in `n`, `k`, the domains, `S` and the field.

* **Scales** (`layerScale_le_mul_exp_layerDist`, `sqrt_layerScale_pow_le`): under the separation
  of the domains, `ℓ(y) ≤ L ℓ(x) e^{θ d(x, y)}`, `θ = log L / (ϱ - 1)`; sums over the coarse indices
  obey the summation lemma (`sum_cornerIndex_exp_le`, constant `layerSumConst`).
* **Entries.** `‖(Q' G' Q'*)_{ij}‖ ≤ C ℓ_i^{(d+2)/2} ℓ_j^{(d+2)/2} e^{-ε d(i,j)}`
  (`norm_cornerGreen_apply_le`), and
  `‖(Q' G'² Q'*)_{ij}‖ ≤ C' ℓ_i^{(d+4)/2} ℓ_j^{(d+4)/2} e^{-((ε - θ)/2) d(i,j)}` by the local
  sizes of `G' Q'* e_i` on the cells (`sqrt_sum_cell_norm_inv_mulVec_col_sq_le`,
  `norm_cornerGreenSq_apply_le`), for every averaging of the cells.
* **Lower bound of `Q' G' Q'*`**, stated once for every averaging kernel `M` within `δ` of the
  axial transports up to one unitary per cell (`IsAveragingKernel`, `Q' = cellKernelMatrix M`;
  `sum_div_mul_norm_sq_le_re_cornerGreen_of_isAveragingKernel`):
  `Q' G' Q'* ≥ (1 - 4 δ - δ²) c₀ ℓ^{d+2}`, `c₀ = (36^d (4 d (6 + d² ε₀²) + a))⁻¹`, by the
  variational principle for `G'` (`Matrix.two_mul_re_sub_le_re_star_dotProduct_inv_mulVec`) with
  test fields `λ_c χ_c T⁻¹ W_c⁻¹ f_c` built on the quadratic profiles `χ_c = ∏ (t + 1)(ℓ - t)` of
  the cells (`cellProfile`, `cellTest`, `covariantEnergy_cellTest_le`,
  `covariantEnergy_testVector_le`) and the defect of the cell coefficient (`coeff_sub_defect_ge`).
  The axial cell sum is the case `δ = 0` (`sum_div_mul_norm_sq_le_re_cornerGreen`); Bałaban's
  averaging `Q'_j(U)` of CMP 99 (3.19) is the case of `gaugeAverageKernel` (GaugeAverageCorner).
* **Decay of `(Q' G' Q'*)⁻¹`** for every averaging of the cells with a lower bound `c₀ ℓ^{d+2}`
  (`norm_star_dotProduct_inv_cornerGreen_mulVec_le_of_lower`,
  `norm_inv_cornerGreen_apply_le_of_lower`), by the Combes–Thomas estimate for matrices with
  decaying entries (`Matrix.norm_star_dotProduct_inv_mulVec_le_of_decay`); the axial cell sum
  (`norm_star_dotProduct_inv_cornerGreen_mulVec_le`, `norm_inv_cornerGreen_apply_le`) is an
  instance.
* **Lower bound of `Q' G'² Q'*`** (`sum_mul_norm_sq_le_re_cornerGreenSq`):
  `∑ ℓ^{-d} ‖(Q' G' Q'* f)_i‖² ≤ m² ⟨f, Q' G'² Q'* f⟩`
  (`Matrix.sum_inv_mul_norm_sq_le_re_mul_mul_mul_conjTranspose`) and the Schur test for
  `ℓ^{(d+4)/2} (Q' G' Q'*)⁻¹ ℓ^{d/2}` (`Matrix.sum_mul_norm_sq_le_of_inv_apply_le`).
* **Theorem 3.2** (`norm_star_dotProduct_inv_cornerGreenSq_mulVec_le_of_lower`, for every
  averaging of the cells with a lower bound; `norm_star_dotProduct_inv_cornerGreenSq_mulVec_le`,
  the axial cell sum): `(Q' G'² Q'*)⁻¹` decays exponentially between the weighted norms
  `∑ ‖·‖² / (c₂ ℓ^{d+4})`, the analogue of (3.48) with the scale factors redistributed. The
  constants take the lower bound `c₀` as a parameter (`cornerInvErrorOf`, `cornerSqLowerInvOf`,
  `cornerSqInvErrorOf`); the axial ones are their cases `c₀ = cornerLowerConst`.

The pointwise form follows by testing the general bound against point sources
(`norm_inv_cornerGreenSq_apply_le_of_lower`). The projection `R(U)` and Theorem 3.3
are developed in their respective modules.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### Scales of nearby sites -/

section Scales

variable {L : ℕ}

omit [NeZero n] in
/-- **Scales of sites at layer distance `d`**: under the separation of the domains with `ϱ > 1`,
`ℓ(y) ≤ L ℓ(x) exp (log L d(x, y) / (ϱ - 1))`. -/
theorem layerScale_le_mul_exp_layerDist (hL : 1 ≤ L) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (x y : ι → ZMod n) :
    layerScale L k Ω y ≤ L * layerScale L k Ω x *
      Real.exp (Real.log L / (ϱ - 1) * layerDist 𝕋 (L : ℝ) k Ω x y) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hcross := mul_sub_one_le_layerDist (G := 𝕋) (torus_connected) hL' hϱ.le hΩ hsep x y
  set m := Nat.dist (layer k Ω x) (layer k Ω y)
  have hjy : layer k Ω y ≤ layer k Ω x + 1 + (m - 1) := by
    simp only [m, Nat.dist]
    omega
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL'
  have hm : ((m - 1 : ℕ) : ℝ) * Real.log L ≤
      Real.log L / (ϱ - 1) * layerDist 𝕋 (L : ℝ) k Ω x y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  calc layerScale L k Ω y = (L : ℝ) ^ layer k Ω y := rfl
    _ ≤ (L : ℝ) ^ (layer k Ω x + 1 + (m - 1)) := pow_le_pow_right₀ hL' hjy
    _ = L * layerScale L k Ω x * (L : ℝ) ^ (m - 1) := by
        rw [pow_add, pow_add, pow_one, layerScale]
        ring
    _ ≤ L * layerScale L k Ω x *
          Real.exp (Real.log L / (ϱ - 1) * layerDist 𝕋 (L : ℝ) k Ω x y) := by
        refine mul_le_mul_of_nonneg_left ?_ (by
          have := layerScale_pos (k := k) (Ω := Ω) (Nat.cast_pos.1 hL0) x
          positivity)
        rw [← Real.exp_log hL0, ← Real.exp_nat_mul, Real.exp_log hL0]
        exact Real.exp_le_exp.2 hm

end Scales

/-! ### Profiles of boxes -/

section Profiles

/-- Sums over `ℤ/n` of a function of the value are sums over `range n`. -/
theorem sum_zmod_val_eq_sum_range (F : ℕ → ℝ) :
    ∑ t : ZMod n, F t.val = ∑ j ∈ range n, F j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos n)).symm⟩
  exact Fin.sum_univ_eq_sum_range (fun j ↦ F j) (m + 1)

theorem val_add_one_eq_mod (t : ZMod n) : (t + 1).val = (t.val + 1) % n := by
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]

/-- The quadratic profile `(t + 1)(ℓ - t)` of a box of side `ℓ`. -/
def boxProfile (ℓ t : ℕ) : ℝ := ((t : ℝ) + 1) * ((ℓ : ℝ) - t)

theorem sum_range_boxProfile (ℓ : ℕ) :
    ∑ t ∈ range ℓ, boxProfile ℓ t = ℓ * (ℓ + 1) * (ℓ + 2) / 6 := by
  have hid : ∀ m : ℕ, ∑ t ∈ range m, ((t : ℝ) + 1) = m * (m + 1) / 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  induction ℓ with
  | zero => simp
  | succ m ih =>
    have e : ∀ t ∈ range m, boxProfile (m + 1) t = boxProfile m t + ((t : ℝ) + 1) :=
      fun t _ ↦ by simp only [boxProfile]; push_cast; ring
    rw [sum_range_succ, sum_congr rfl e, sum_add_distrib, ih, hid]
    simp only [boxProfile]
    push_cast
    ring

theorem boxProfile_nonneg {ℓ t : ℕ} (h : t ≤ ℓ) : 0 ≤ boxProfile ℓ t := by
  unfold boxProfile
  have : (t : ℝ) ≤ ℓ := by exact_mod_cast h
  have : (0 : ℝ) ≤ t := t.cast_nonneg
  nlinarith

theorem boxProfile_le {ℓ t : ℕ} (h : t < ℓ) : boxProfile ℓ t ≤ (ℓ : ℝ) ^ 2 := by
  unfold boxProfile
  have h1 : (t : ℝ) + 1 ≤ ℓ := by exact_mod_cast h
  have h2 : (0 : ℝ) ≤ t := t.cast_nonneg
  nlinarith

theorem abs_boxProfile_succ_sub_le {ℓ t : ℕ} (h : t < ℓ) :
    |boxProfile ℓ (t + 1) - boxProfile ℓ t| ≤ ℓ := by
  have e : boxProfile ℓ (t + 1) - boxProfile ℓ t = ℓ - 2 * t - 2 := by
    simp only [boxProfile]; push_cast; ring
  rw [e, abs_le]
  have h1 : (t : ℝ) + 1 ≤ ℓ := by exact_mod_cast h
  have h2 : (0 : ℝ) ≤ t := t.cast_nonneg
  constructor <;> linarith

/-- The profile of width `ℓ` from `a` on `ℤ/n`. -/
noncomputable def lineProfile (ℓ : ℕ) (a t : ZMod n) : ℝ :=
  if (t - a).val < ℓ then boxProfile ℓ (t - a).val else 0

/-- The profile on `ℕ` of width `ℓ`, extended by `0`. -/
noncomputable def natProfile (ℓ j : ℕ) : ℝ := if j < ℓ then boxProfile ℓ j else 0

theorem sum_lineProfile_comp (ℓ : ℕ) (a : ZMod n) (G : ℝ → ℝ → ℝ) :
    ∑ t : ZMod n, G (lineProfile ℓ a t) (lineProfile ℓ a (t + 1)) =
      ∑ j ∈ range n, G (natProfile ℓ j) (natProfile ℓ ((j + 1) % n)) := by
  rw [← sum_zmod_val_eq_sum_range (fun j ↦ G (natProfile ℓ j) (natProfile ℓ ((j + 1) % n)))]
  refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun s ↦ ?_
  simp only [Equiv.subRight_apply, lineProfile, natProfile]
  rw [show s + 1 - a = (s - a) + 1 by ring, val_add_one_eq_mod]

theorem sum_range_natProfile {ℓ m : ℕ} (h : ℓ ≤ m) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ j ∈ range m, f (natProfile ℓ j) = ∑ j ∈ range ℓ, f (boxProfile ℓ j) := by
  rw [← sum_range_add_sum_Ico _ h]
  have h2 : ∑ j ∈ Ico ℓ m, f (natProfile ℓ j) = 0 :=
    sum_eq_zero fun j hj ↦ by
      rw [mem_Ico] at hj
      simp [natProfile, not_lt.2 hj.1, hf]
  rw [h2, add_zero]
  exact sum_congr rfl fun j hj ↦ by simp [natProfile, mem_range.1 hj]

theorem sum_lineProfile {ℓ : ℕ} (h : ℓ ≤ n) (a : ZMod n) :
    ∑ t : ZMod n, lineProfile ℓ a t = ℓ * (ℓ + 1) * (ℓ + 2) / 6 := by
  have := sum_lineProfile_comp ℓ a (fun x _ ↦ x)
  rw [this, sum_range_natProfile h (fun x ↦ x) rfl]
  exact sum_range_boxProfile ℓ

theorem sum_lineProfile_sq_le {ℓ : ℕ} (h : ℓ ≤ n) (a : ZMod n) :
    ∑ t : ZMod n, lineProfile ℓ a t ^ 2 ≤ (ℓ : ℝ) ^ 5 := by
  have := sum_lineProfile_comp ℓ a (fun x _ ↦ x ^ 2)
  rw [this, sum_range_natProfile h (· ^ 2) (by simp)]
  calc ∑ j ∈ range ℓ, boxProfile ℓ j ^ 2 ≤ ∑ _j ∈ range ℓ, ((ℓ : ℝ) ^ 2) ^ 2 :=
        sum_le_sum fun j hj ↦ pow_le_pow_left₀ (boxProfile_nonneg (mem_range.1 hj).le)
          (boxProfile_le (mem_range.1 hj)) 2
    _ = (ℓ : ℝ) ^ 5 := by simp; ring

theorem sum_lineProfile_succ_sub_sq_le {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h : ℓ ≤ n)
    (a : ZMod n) :
    ∑ t : ZMod n, (lineProfile ℓ a (t + 1) - lineProfile ℓ a t) ^ 2 ≤
      (ℓ : ℝ) ^ 2 * (ℓ + 1) := by
  have := sum_lineProfile_comp ℓ a (fun x y ↦ (y - x) ^ 2)
  rw [this]
  have hP0 : boxProfile ℓ 0 = ℓ := by simp [boxProfile]
  have hPl : boxProfile ℓ (ℓ - 1) = ℓ := by
    simp only [boxProfile]; rw [Nat.cast_sub h1]; push_cast; ring
  have hterm : ∀ j ∈ range n, (natProfile ℓ ((j + 1) % n) - natProfile ℓ j) ^ 2 ≤
      if j < ℓ ∨ j = n - 1 then (ℓ : ℝ) ^ 2 else 0 := fun j hj ↦ by
    rw [mem_range] at hj
    have hℓ : (0 : ℝ) ≤ ℓ := ℓ.cast_nonneg
    rcases Nat.lt_or_ge (j + 1) ℓ with hj1 | hj1
    · -- inside
      have hjl : j < ℓ := by omega
      rw [Nat.mod_eq_of_lt (by omega)]
      simp only [natProfile, hj1, hjl, true_or, ↓reduceIte]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_boxProfile_succ_sub_le (by omega)) 2
    · rcases Nat.lt_or_ge (j + 1) n with hjn | hjn
      · rw [Nat.mod_eq_of_lt hjn]
        have e1 : natProfile ℓ (j + 1) = 0 := by
          simp [natProfile, show ¬ j + 1 < ℓ by omega]
        rw [e1]
        by_cases hjl : j < ℓ
        · have e2 : natProfile ℓ j = ℓ := by
            simp only [natProfile, hjl, ↓reduceIte]
            rw [show j = ℓ - 1 by omega, hPl]
          simp [e2, hjl]
        · simp only [natProfile, hjl, ↓reduceIte, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, false_or]
          split_ifs <;> positivity
      · have hjeq : j + 1 = n := by omega
        rw [hjeq, Nat.mod_self]
        have e0 : natProfile ℓ 0 = ℓ := by
          simp only [natProfile, show 0 < ℓ by omega, ↓reduceIte, hP0]
        rw [e0, show (if j < ℓ ∨ j = n - 1 then (ℓ : ℝ) ^ 2 else 0) = (ℓ : ℝ) ^ 2 by
          simp only [show j < ℓ ∨ j = n - 1 from Or.inr (by omega), ↓reduceIte]]
        by_cases hjl : j < ℓ
        · have e2 : natProfile ℓ j = ℓ := by
            simp only [natProfile, hjl, ↓reduceIte]
            rw [show j = ℓ - 1 by omega, hPl]
          simp [e2]
        · simp [natProfile, hjl]
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter]
  rw [sum_const, nsmul_eq_mul]
  have hcard : ((range n).filter fun j ↦ j < ℓ ∨ j = n - 1).card ≤ ℓ + 1 := by
    calc ((range n).filter fun j ↦ j < ℓ ∨ j = n - 1).card ≤ (range ℓ ∪ {n - 1}).card := by
          refine card_le_card fun j hj ↦ ?_
          simp only [mem_filter, mem_range] at hj
          simp only [mem_union, mem_range, mem_singleton]
          exact hj.2
      _ ≤ ℓ + 1 := (card_union_le _ _).trans (by simp)
  have : (((range n).filter fun j ↦ j < ℓ ∨ j = n - 1).card : ℝ) ≤ ℓ + 1 := by
    exact_mod_cast hcard
  nlinarith [sq_nonneg (ℓ : ℝ)]

end Profiles

/-! ### Profiles of cells -/

section CellProfile

variable {L : ℕ}

/-- **The profile of the cell of corner `c`**: `∏_μ P_ℓ((x μ - c μ).val)` on the cell,
`ℓ = L ^ j(c)`, `P_ℓ(t) = (t + 1)(ℓ - t)`, and `0` off the cell (`cellProfile_ne_zero`). -/
noncomputable def cellProfile (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (c x : ι → ZMod n) : ℝ :=
  ∏ μ, lineProfile (L ^ layer k Ω c) (c μ) (x μ)

omit [DecidableEq ι] in
/-- The sites at offsets less than `ℓ(c)` from a corner `c` are its cell. -/
theorem layerCorner_eq_of_val_sub_lt (hgeom : IsMultiscaleGeometry L k Ω) {c x : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) (h : ∀ μ, (x μ - c μ).val < L ^ layer k Ω c) :
    layerCorner L k Ω x = c := by
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  have hx : cornerBoxSite c (fun μ ↦ (⟨(x μ - c μ).val, h μ⟩ : Fin (L ^ layer k Ω c))) = x := by
    funext μ
    simp [cornerBoxSite]
  rw [← hx]
  exact layerCorner_cornerBoxSite hL hLn hΩ hblock hc _

omit [DecidableEq ι] in
/-- The offsets of the sites of the cell of `c` from `c` are less than `ℓ(c)`. -/
theorem val_sub_lt_of_layerCorner_eq (hgeom : IsMultiscaleGeometry L k Ω) {c x : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) (hx : layerCorner L k Ω x = c) (μ : ι) :
    (x μ - c μ).val < L ^ layer k Ω c := by
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  have hL0 : 0 < L := hL
  have hdvd : L ^ layer k Ω c ∣ n := (pow_dvd_pow L (layer_le k Ω c)).trans hLn
  set i := cellOffset hL0 k Ω c x
  have hxi := congrFun (cornerBoxSite_cellOffset hL0 hΩ hblock hc hx) μ
  have hin : ((i μ : ℕ)) < n := (i μ).2.trans_le (Nat.le_of_dvd (NeZero.pos n) hdvd)
  have hsub : x μ - c μ = ((i μ : ℕ) : ZMod n) := by
    rw [← hxi]
    simp [cornerBoxSite, i]
  rw [hsub, ZMod.val_natCast_of_lt hin]
  exact (i μ).2

omit [DecidableEq ι] in
/-- The profile of a cell vanishes off the cell. -/
theorem layerCorner_eq_of_cellProfile_ne_zero (hgeom : IsMultiscaleGeometry L k Ω)
    {c x : ι → ZMod n} (hc : layerCorner L k Ω c = c) (h : cellProfile L k Ω c x ≠ 0) :
    layerCorner L k Ω x = c := by
  refine layerCorner_eq_of_val_sub_lt hgeom hc fun μ ↦ ?_
  by_contra hμ
  exact h (Finset.prod_eq_zero (Finset.mem_univ μ) (by simp [lineProfile, hμ]))

/-- A product over the coordinates with one factor changed, bounded by the others. -/
theorem prod_update_le {G : ι → ℝ} (hG : ∀ ν, 0 ≤ G ν) {B : ℝ} (hB : ∀ ν, G ν ≤ B) (μ : ι)
    {b : ℝ} (hb : 0 ≤ b) : ∏ ν, Function.update G μ b ν ≤ b * B ^ (Fintype.card ι - 1) := by
  rw [Finset.prod_update_of_mem (Finset.mem_univ μ)]
  refine mul_le_mul_of_nonneg_left ?_ hb
  calc ∏ ν ∈ univ \ {μ}, G ν ≤ ∏ _ν ∈ univ \ {μ}, B :=
        Finset.prod_le_prod₀ (fun ν _ ↦ hG ν) fun ν _ ↦ hB ν
    _ = B ^ (Fintype.card ι - 1) := by
        rw [Finset.prod_const, Finset.card_sdiff_of_subset (by simp), Finset.card_singleton,
          Finset.card_univ]

/-- Sums over the torus of products of functions of the coordinates. -/
theorem sum_prod_apply (F : ι → ZMod n → ℝ) :
    ∑ x : ι → ZMod n, ∏ ν, F ν (x ν) = ∏ ν, ∑ t, F ν t :=
  (Fintype.prod_sum F).symm

/-- **The mass of a cell profile**: `∑ χ_c = (ℓ (ℓ + 1)(ℓ + 2) / 6)^d`. -/
theorem sum_cellProfile (hgeom : IsMultiscaleGeometry L k Ω) (c : ι → ZMod n) :
    ∑ x, cellProfile L k Ω c x =
      ((L ^ layer k Ω c : ℕ) * ((L ^ layer k Ω c : ℕ) + 1) * ((L ^ layer k Ω c : ℕ) + 2) / 6 :
        ℝ) ^ Fintype.card ι := by
  have hℓn : L ^ layer k Ω c ≤ n :=
    Nat.le_of_dvd (NeZero.pos n) ((pow_dvd_pow L (layer_le k Ω c)).trans hgeom.pow_dvd)
  simp only [cellProfile]
  rw [sum_prod_apply (fun ν t ↦ lineProfile (L ^ layer k Ω c) (c ν) t)]
  simp only [sum_lineProfile hℓn, Finset.prod_const, Finset.card_univ]

/-- `∑ χ_c² ≤ (ℓ⁵)^d`. -/
theorem sum_cellProfile_sq_le (hgeom : IsMultiscaleGeometry L k Ω) (c : ι → ZMod n) :
    ∑ x, cellProfile L k Ω c x ^ 2 ≤ (((L ^ layer k Ω c : ℕ) : ℝ) ^ 5) ^ Fintype.card ι := by
  have hℓn : L ^ layer k Ω c ≤ n :=
    Nat.le_of_dvd (NeZero.pos n) ((pow_dvd_pow L (layer_le k Ω c)).trans hgeom.pow_dvd)
  simp only [cellProfile, ← Finset.prod_pow]
  rw [sum_prod_apply (fun ν t ↦ lineProfile (L ^ layer k Ω c) (c ν) t ^ 2)]
  calc ∏ ν, ∑ t, lineProfile (L ^ layer k Ω c) (c ν) t ^ 2
      ≤ ∏ _ν : ι, (((L ^ layer k Ω c : ℕ) : ℝ) ^ 5) :=
        Finset.prod_le_prod₀ (fun ν _ ↦ Finset.sum_nonneg fun t _ ↦ sq_nonneg _)
          fun ν _ ↦ sum_lineProfile_sq_le hℓn (c ν)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ]

omit [NeZero n] in
/-- The cell profile at `x` is the profile along `μ` times the product of the others. -/
theorem cellProfile_eq_mul (c x : ι → ZMod n) (μ : ι) :
    cellProfile L k Ω c x = lineProfile (L ^ layer k Ω c) (c μ) (x μ) *
      ∏ ν ∈ univ \ {μ}, lineProfile (L ^ layer k Ω c) (c ν) (x ν) :=
  Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ μ) _

omit [NeZero n] in
/-- The cell profile at `x + e μ`: only the profile along `μ` moves. -/
theorem cellProfile_add_single (c x : ι → ZMod n) (μ : ι) :
    cellProfile L k Ω c (x + Pi.single μ 1) = lineProfile (L ^ layer k Ω c) (c μ) (x μ + 1) *
      ∏ ν ∈ univ \ {μ}, lineProfile (L ^ layer k Ω c) (c ν) (x ν) := by
  rw [cellProfile_eq_mul c _ μ]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun ν hν ↦ ?_
    have hνμ : ν ≠ μ := by simpa using hν
    simp [Pi.single_eq_of_ne hνμ]

/-- **The gradient of a cell profile along `μ`**:
`∑_x (χ_c(x + e μ) - χ_c(x))² ≤ ℓ² (ℓ + 1) (ℓ⁵)^{d-1}`. -/
theorem sum_cellProfile_add_single_sub_sq_le (hgeom : IsMultiscaleGeometry L k Ω)
    (c : ι → ZMod n) (μ : ι) :
    ∑ x, (cellProfile L k Ω c (x + Pi.single μ 1) - cellProfile L k Ω c x) ^ 2 ≤
      ((L ^ layer k Ω c : ℕ) : ℝ) ^ 2 * ((L ^ layer k Ω c : ℕ) + 1) *
        (((L ^ layer k Ω c : ℕ) : ℝ) ^ 5) ^ (Fintype.card ι - 1) := by
  set ℓ := L ^ layer k Ω c
  have hℓn : ℓ ≤ n :=
    Nat.le_of_dvd (NeZero.pos n) ((pow_dvd_pow L (layer_le k Ω c)).trans hgeom.pow_dvd)
  have hℓ1 : 1 ≤ ℓ := Nat.one_le_pow _ _ hgeom.one_le
  set F : ι → ZMod n → ℝ := Function.update (fun ν t ↦ lineProfile ℓ (c ν) t ^ 2) μ
    (fun t ↦ (lineProfile ℓ (c μ) (t + 1) - lineProfile ℓ (c μ) t) ^ 2)
  have hpt : ∀ x : ι → ZMod n,
      (cellProfile L k Ω c (x + Pi.single μ 1) - cellProfile L k Ω c x) ^ 2 =
        ∏ ν, F ν (x ν) := fun x ↦ by
    rw [cellProfile_add_single, cellProfile_eq_mul c x μ, ← sub_mul, mul_pow, ← Finset.prod_pow]
    have : ∏ ν, F ν (x ν) = ∏ ν, Function.update (fun ν ↦ lineProfile ℓ (c ν) (x ν) ^ 2) μ
        ((lineProfile ℓ (c μ) (x μ + 1) - lineProfile ℓ (c μ) (x μ)) ^ 2) ν := by
      refine Finset.prod_congr rfl fun ν _ ↦ ?_
      by_cases hν : ν = μ
      · subst hν; simp [F]
      · simp [F, Function.update_of_ne hν]
    rw [this, Finset.prod_update_of_mem (Finset.mem_univ μ)]
  rw [Finset.sum_congr rfl fun x _ ↦ hpt x, sum_prod_apply]
  have hupd : ∏ ν, ∑ t, F ν t = ∏ ν, Function.update (fun ν ↦ ∑ t, lineProfile ℓ (c ν) t ^ 2)
      μ (∑ t, (lineProfile ℓ (c μ) (t + 1) - lineProfile ℓ (c μ) t) ^ 2) ν := by
    refine Finset.prod_congr rfl fun ν _ ↦ ?_
    by_cases hν : ν = μ
    · subst hν; simp [F]
    · simp [F, Function.update_of_ne hν]
  rw [hupd]
  refine (prod_update_le (fun ν ↦ Finset.sum_nonneg fun t _ ↦ sq_nonneg _)
    (fun ν ↦ sum_lineProfile_sq_le hℓn (c ν)) μ
    (Finset.sum_nonneg fun t _ ↦ sq_nonneg _)).trans ?_
  gcongr
  exact sum_lineProfile_succ_sub_sq_le hℓ1 hℓn (c μ)

/-- **The face of a cell profile**: `∑_{x μ = c μ} χ_c(x)² ≤ ℓ² (ℓ⁵)^{d-1}`. -/
theorem sum_cellProfile_sq_face_le (hgeom : IsMultiscaleGeometry L k Ω) (c : ι → ZMod n)
    (μ : ι) :
    ∑ x, (if x μ = c μ then cellProfile L k Ω c x ^ 2 else 0) ≤
      ((L ^ layer k Ω c : ℕ) : ℝ) ^ 2 *
        (((L ^ layer k Ω c : ℕ) : ℝ) ^ 5) ^ (Fintype.card ι - 1) := by
  set ℓ := L ^ layer k Ω c
  have hℓn : ℓ ≤ n :=
    Nat.le_of_dvd (NeZero.pos n) ((pow_dvd_pow L (layer_le k Ω c)).trans hgeom.pow_dvd)
  have hℓ1 : 1 ≤ ℓ := Nat.one_le_pow _ _ hgeom.one_le
  set F : ι → ZMod n → ℝ := Function.update (fun ν t ↦ lineProfile ℓ (c ν) t ^ 2) μ
    (fun t ↦ if t = c μ then lineProfile ℓ (c μ) t ^ 2 else 0)
  have hpt : ∀ x : ι → ZMod n,
      (if x μ = c μ then cellProfile L k Ω c x ^ 2 else 0) = ∏ ν, F ν (x ν) := fun x ↦ by
    have : ∏ ν, F ν (x ν) = ∏ ν, Function.update (fun ν ↦ lineProfile ℓ (c ν) (x ν) ^ 2) μ
        (if x μ = c μ then lineProfile ℓ (c μ) (x μ) ^ 2 else 0) ν := by
      refine Finset.prod_congr rfl fun ν _ ↦ ?_
      by_cases hν : ν = μ
      · subst hν; simp [F]
      · simp [F, Function.update_of_ne hν]
    rw [this, Finset.prod_update_of_mem (Finset.mem_univ μ), cellProfile_eq_mul c x μ, mul_pow,
      ← Finset.prod_pow]
    by_cases h : x μ = c μ
    · simp only [h, ↓reduceIte]
      rfl
    · simp [h]
  rw [Finset.sum_congr rfl fun x _ ↦ hpt x, sum_prod_apply]
  have hupd : ∏ ν, ∑ t, F ν t = ∏ ν, Function.update (fun ν ↦ ∑ t, lineProfile ℓ (c ν) t ^ 2)
      μ ((ℓ : ℝ) ^ 2) ν := by
    refine Finset.prod_congr rfl fun ν _ ↦ ?_
    by_cases hν : ν = μ
    · subst hν
      simp only [F, Function.update_self, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp [lineProfile, show 0 < ℓ by omega, boxProfile]
    · simp [F, Function.update_of_ne hν]
  rw [hupd]
  exact prod_update_le (fun ν ↦ Finset.sum_nonneg fun t _ ↦ sq_nonneg _)
    (fun ν ↦ sum_lineProfile_sq_le hℓn (c ν)) μ (sq_nonneg _)

/-- Sums over the torus are invariant under translation. -/
theorem sum_comp_add_right (a : ι → ZMod n) (f : (ι → ZMod n) → ℝ) :
    ∑ x, f (x + a) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ ↦ rfl

end CellProfile

/-! ### Test fields of cells -/

section CellTest

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ} {o : List ι}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}

/-- **The test field of a cell**: `χ_c(x) T(x)⁻¹ h`, `χ_c` the profile of the cell of `c` and `T`
its axial transport; it vanishes off the cell. -/
noncomputable def cellTest (o : List ι) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (c : ι → ZMod n) (h : EuclideanSpace ℂ κ) : (ι → ZMod n) → EuclideanSpace ℂ κ :=
  fun x ↦ (cellProfile L k Ω c x : ℂ) •
    (((layerTransport o L k Ω U x)⁻¹ : unitary _) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) h

omit [DecidableEq κ] in
/-- A site of the cell of `c` off its face `x μ = c μ` has its backward neighbour in the cell. -/
theorem exists_cornerBoxSite_sub_single (hgeom : IsMultiscaleGeometry L k Ω)
    {c z : ι → ZMod n} (hc : layerCorner L k Ω c = c) (hz : layerCorner L k Ω z = c) {μ : ι}
    (hμ : z μ ≠ c μ) :
    ∃ j : ι → Fin (L ^ layer k Ω c), cornerBoxSite c j = z - Pi.single μ 1 ∧
      (j μ : ℕ) + 1 < L ^ layer k Ω c := by
  set y := z - Pi.single μ 1
  have hn1 : n ≠ 1 := by
    rintro rfl
    exact hμ (Subsingleton.elim _ _)
  have hone : (1 : ZMod n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by have := NeZero.pos n; omega)]
  have hzc : 1 ≤ (z μ - c μ).val := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, ZMod.val_eq_zero, sub_eq_zero]
    exact hμ
  have hyμ : (y μ - c μ).val = (z μ - c μ).val - 1 := by
    rw [show y μ - c μ = (z μ - c μ) - 1 by simp [y]; ring, ZMod.val_sub (by rw [hone]; exact hzc),
      hone]
  have hlt : ∀ ν, (y ν - c ν).val < L ^ layer k Ω c := fun ν ↦ by
    by_cases hν : ν = μ
    · subst hν
      have := val_sub_lt_of_layerCorner_eq hgeom hc hz ν
      omega
    · have : y ν = z ν := by simp [y, Pi.single_eq_of_ne hν]
      rw [this]
      exact val_sub_lt_of_layerCorner_eq hgeom hc hz ν
  refine ⟨fun ν ↦ ⟨(y ν - c ν).val, hlt ν⟩, ?_, ?_⟩
  · funext ν
    simp [cornerBoxSite]
  · change (y μ - c μ).val + 1 < L ^ layer k Ω c
    have := val_sub_lt_of_layerCorner_eq hgeom hc hz μ
    omega

variable [LinearOrder ι]

omit [DecidableEq κ] [LinearOrder ι] in
/-- **The axial cell sum of a sum of test fields**: on the cell of a corner `c` it is
`λ_c (∑ χ_c) h_c`, if `h` vanishes at the sites that are not corners. -/
theorem sum_layerTransport_sum_cellTest (hgeom : IsMultiscaleGeometry L k Ω) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) (lam : (ι → ZMod n) → ℝ)
    (h : (ι → ZMod n) → EuclideanSpace ℂ κ) (hh : ∀ c', layerCorner L k Ω c' ≠ c' → h c' = 0) :
    ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (∑ c', (lam c' : ℂ) • cellTest o L k Ω U c' (h c') x) =
      ((lam c * ∑ x, cellProfile L k Ω c x : ℝ) : ℂ) • h c := by
  have hone : ∀ x c', x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c) →
      (lam c' : ℂ) • cellTest o L k Ω U c' (h c') x =
        if c' = c then ((lam c * cellProfile L k Ω c x : ℝ) : ℂ) •
          (((layerTransport o L k Ω U x)⁻¹ : unitary _) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (h c) else 0 := fun x c' hx ↦ by
    rw [Finset.mem_filter] at hx
    split_ifs with hcc
    · subst hcc
      simp only [cellTest, smul_smul]
      push_cast
      rfl
    · by_cases hc' : layerCorner L k Ω c' = c'
      · have : cellProfile L k Ω c' x = 0 := by
          by_contra hne
          exact hcc ((layerCorner_eq_of_cellProfile_ne_zero hgeom hc' hne).symm.trans hx.2)
        simp [cellTest, this]
      · simp [cellTest, hh c' hc']
  calc ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (∑ c', (lam c' : ℂ) • cellTest o L k Ω U c' (h c') x)
      = ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
          ((lam c * cellProfile L k Ω c x : ℝ) : ℂ) • h c := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.sum_congr rfl fun c' _ ↦ hone x c' hx, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [map_smul, coe_unitary_apply_inv_apply]
    _ = ∑ x, ((lam c * cellProfile L k Ω c x : ℝ) : ℂ) • h c := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_
        have : cellProfile L k Ω c x = 0 := by
          by_contra hne
          exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ _,
            layerCorner_eq_of_cellProfile_ne_zero hgeom hc hne⟩)
        simp [this]
    _ = _ := by
        rw [← Finset.sum_smul, Finset.mul_sum]
        push_cast
        rfl

omit [DecidableEq κ] [LinearOrder ι] in
/-- **The energy of a sum of fields supported on cells**: if `ψ c` vanishes off the cell of `c`,
the covariant energy of `∑_{c ∈ C} ψ c` is at most twice the sum of the energies: a bond meets
at most two cells. -/
theorem covariantEnergy_sum_le (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (C : Finset (ι → ZMod n)) (ψ : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ)
    (hψ : ∀ c x, ψ c x ≠ 0 → layerCorner L k Ω x = c) :
    covariantEnergy (Pi.single · 1) (fun _ _ ↦ True) U (fun x ↦ ∑ c ∈ C, ψ c x) ≤
      2 * ∑ c ∈ C, covariantEnergy (Pi.single · 1) (fun _ _ ↦ True) U (ψ c) := by
  simp only [covariantEnergy, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm (s := C)]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [Finset.sum_comm (s := C)]
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  set a : (ι → ZMod n) → EuclideanSpace ℂ κ := fun c ↦
    ((U ⟨x, μ⟩ : unitary _) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
      (ψ c (x + Pi.single μ 1)) - ψ c x
  have hsum : ((U ⟨x, μ⟩ : unitary _) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
      (∑ c ∈ C, ψ c (x + Pi.single μ 1)) - ∑ c ∈ C, ψ c x = ∑ c ∈ C, a c := by
    simp only [a, map_sum, Finset.sum_sub_distrib]
  rw [hsum]
  set T : Finset (ι → ZMod n) := {layerCorner L k Ω x, layerCorner L k Ω (x + Pi.single μ 1)}
  have ha : ∀ c ∈ C, c ∉ T → a c = 0 := fun c _ hc ↦ by
    have h1 : ψ c x = 0 := by
      by_contra h
      exact hc (by simp [T, hψ c x h])
    have h2 : ψ c (x + Pi.single μ 1) = 0 := by
      by_contra h
      exact hc (by simp [T, hψ c _ h])
    simp [a, h1, h2]
  have hfilt : ∑ c ∈ C, ‖a c‖ = ∑ c ∈ C.filter (· ∈ T), ‖a c‖ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    split_ifs with h
    · rfl
    · rw [ha c hc h, norm_zero]
  have hcard : (#(C.filter (· ∈ T)) : ℝ) ≤ 2 := by
    have : #(C.filter (· ∈ T)) ≤ #T := Finset.card_le_card fun c hc ↦ (Finset.mem_filter.1 hc).2
    have hT : #T ≤ 2 := Finset.card_le_two
    exact_mod_cast this.trans hT
  calc ‖∑ c ∈ C, a c‖ ^ 2 ≤ (∑ c ∈ C, ‖a c‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ c ∈ C.filter (· ∈ T), ‖a c‖) ^ 2 := by rw [hfilt]
    _ ≤ #(C.filter (· ∈ T)) * ∑ c ∈ C.filter (· ∈ T), ‖a c‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ 2 * ∑ c ∈ C.filter (· ∈ T), ‖a c‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ ≤ 2 * ∑ c ∈ C, ‖a c‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _) (by norm_num)
    _ = ∑ c ∈ C, 2 * ‖a c‖ ^ 2 := by rw [Finset.mul_sum]

omit [DecidableEq κ] [LinearOrder ι] in
/-- **The energy of a profile along one direction**, for a field whose links entering the cell are
within `η` of `1` off its face `x μ = c μ`:
`∑_x ‖V(x, μ) (χ(x + e μ) h) - χ(x) h‖² ≤ 2 (η² ℓ⁵ + 4 ℓ² + ℓ² (ℓ + 1)) (ℓ⁵)^{d-1} ‖h‖²`. -/
theorem sum_norm_profile_link_sq_le (hgeom : IsMultiscaleGeometry L k Ω) {c : ι → ZMod n}
    (V : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {η : ℝ} (μ : ι) (h : EuclideanSpace ℂ κ)
    (hw : ∀ z, cellProfile L k Ω c z ≠ 0 →
      ‖((V ⟨z - Pi.single μ 1, μ⟩ : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) h - h‖ ^ 2 ≤
        (η ^ 2 + 4 * (if z μ = c μ then 1 else 0)) * ‖h‖ ^ 2) :
    ∑ x, ‖((V ⟨x, μ⟩ : unitary _) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        ((cellProfile L k Ω c (x + Pi.single μ 1) : ℂ) • h) -
          (cellProfile L k Ω c x : ℂ) • h‖ ^ 2 ≤
      2 * (η ^ 2 * ((L ^ layer k Ω c : ℕ) : ℝ) ^ 5 + 4 * ((L ^ layer k Ω c : ℕ) : ℝ) ^ 2 +
        ((L ^ layer k Ω c : ℕ) : ℝ) ^ 2 * ((L ^ layer k Ω c : ℕ) + 1)) *
        (((L ^ layer k Ω c : ℕ) : ℝ) ^ 5) ^ (Fintype.card ι - 1) * ‖h‖ ^ 2 := by
  set ℓ : ℝ := ((L ^ layer k Ω c : ℕ) : ℝ)
  set B := (ℓ ^ 5) ^ (Fintype.card ι - 1)
  have hB : 0 ≤ B := by positivity
  set χ := cellProfile L k Ω c
  have hd1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨μ⟩
  set w : (ι → ZMod n) → ℝ := fun z ↦ η ^ 2 + 4 * (if z μ = c μ then 1 else 0)
  have hpt : ∀ x, ‖((V ⟨x, μ⟩ : unitary _) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) ((χ (x + Pi.single μ 1) : ℂ) • h) -
        (χ x : ℂ) • h‖ ^ 2 ≤ 2 * (χ (x + Pi.single μ 1) ^ 2 * w (x + Pi.single μ 1) * ‖h‖ ^ 2) +
          2 * ((χ (x + Pi.single μ 1) - χ x) ^ 2 * ‖h‖ ^ 2) := fun x ↦ by
    set W := ((V ⟨x, μ⟩ : unitary _) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    set a := χ (x + Pi.single μ 1)
    have e : W ((a : ℂ) • h) - (χ x : ℂ) • h = (a : ℂ) • (W h - h) + ((a - χ x : ℝ) : ℂ) • h := by
      rw [map_smul]
      push_cast
      rw [smul_sub, sub_smul]
      abel
    have hV : a ^ 2 * ‖W h - h‖ ^ 2 ≤ a ^ 2 * w (x + Pi.single μ 1) * ‖h‖ ^ 2 := by
      by_cases ha : a = 0
      · simp [ha]
      · have := hw (x + Pi.single μ 1) ha
        rw [show x + Pi.single μ 1 - Pi.single μ 1 = x by abel] at this
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left this (sq_nonneg a)
    rw [e]
    have hn : ‖(a : ℂ) • (W h - h) + ((a - χ x : ℝ) : ℂ) • h‖ ≤
        |a| * ‖W h - h‖ + |a - χ x| * ‖h‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have h3 : (|a| * ‖W h - h‖ + |a - χ x| * ‖h‖) ^ 2 ≤
        2 * (a ^ 2 * ‖W h - h‖ ^ 2) + 2 * ((a - χ x) ^ 2 * ‖h‖ ^ 2) := by
      have := sq_nonneg (|a| * ‖W h - h‖ - |a - χ x| * ‖h‖)
      nlinarith [sq_abs a, sq_abs (a - χ x)]
    linarith
  -- reindex the entering links by their end
  have hre : ∑ x, χ (x + Pi.single μ 1) ^ 2 * w (x + Pi.single μ 1) = ∑ z, χ z ^ 2 * w z :=
    sum_comp_add_right (Pi.single μ 1) (fun z ↦ χ z ^ 2 * w z)
  have h5 : ∑ z, χ z ^ 2 ≤ ℓ ^ 5 * B := by
    refine (sum_cellProfile_sq_le hgeom c).trans (le_of_eq ?_)
    rw [show Fintype.card ι = (Fintype.card ι - 1) + 1 by omega, pow_succ]
    simp only [B]
    ring
  have hw' : ∑ z, χ z ^ 2 * w z ≤ η ^ 2 * (ℓ ^ 5 * B) + 4 * (ℓ ^ 2 * B) := by
    have hsplit : ∑ z, χ z ^ 2 * w z = η ^ 2 * ∑ z, χ z ^ 2 +
        4 * ∑ z, (if z μ = c μ then χ z ^ 2 else 0) := by
      simp only [w, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun z _ ↦ by ring
      · exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> ring
    rw [hsplit]
    have h6 := sum_cellProfile_sq_face_le hgeom c μ
    have : 0 ≤ η ^ 2 := sq_nonneg η
    nlinarith [mul_le_mul_of_nonneg_left h5 this]
  have hgrad := sum_cellProfile_add_single_sub_sq_le hgeom c μ
  have hsum : ∑ x : ι → ZMod n, (2 * (χ (x + Pi.single μ 1) ^ 2 * w (x + Pi.single μ 1) *
      ‖h‖ ^ 2) + 2 * ((χ (x + Pi.single μ 1) - χ x) ^ 2 * ‖h‖ ^ 2)) =
      2 * ‖h‖ ^ 2 * (∑ x : ι → ZMod n, χ (x + Pi.single μ 1) ^ 2 * w (x + Pi.single μ 1) +
        ∑ x : ι → ZMod n, (χ (x + Pi.single μ 1) - χ x) ^ 2) := by
    rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun x _ ↦ by ring
  refine (Finset.sum_le_sum fun x _ ↦ hpt x).trans ?_
  rw [hsum, hre]
  have : 0 ≤ ‖h‖ ^ 2 := sq_nonneg _
  have hfin : ∑ z, χ z ^ 2 * w z + ∑ x : ι → ZMod n, (χ (x + Pi.single μ 1) - χ x) ^ 2 ≤
      (η ^ 2 * ℓ ^ 5 + 4 * ℓ ^ 2 + ℓ ^ 2 * (ℓ + 1)) * B := by
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hfin (by positivity : (0 : ℝ) ≤ 2 * ‖h‖ ^ 2)]

omit [DecidableEq κ] in
/-- **The energy of the test field of a cell**: if the plaquettes of the cell of `c` are within
`ε₀ ℓ^{-2}` of `1`, the covariant energy of `χ_c T⁻¹ h` over all bonds is at most
`2 d (6 + d² ε₀²) ℓ³ (ℓ⁵)^{d-1} ‖h‖²`, `ℓ = ℓ(c)`. -/
theorem covariantEnergy_cellTest_le (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    (h : EuclideanSpace ℂ κ) :
    covariantEnergy (Pi.single · 1) (fun _ _ ↦ True) U (cellTest o L k Ω U c h) ≤
      2 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) *
        ((L ^ layer k Ω c : ℕ) : ℝ) ^ 3 *
        (((L ^ layer k Ω c : ℕ) : ℝ) ^ 5) ^ (Fintype.card ι - 1) * ‖h‖ ^ 2 := by
  have hgeom' := hgeom
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom'
  have hL0 : 0 < L := hL
  set ℓ := L ^ layer k Ω c
  have hℓ0 : 0 < ℓ := pow_pos hL0 _
  have : NeZero ℓ := ⟨hℓ0.ne'⟩
  have hℓn : ℓ ≤ n :=
    Nat.le_of_dvd (NeZero.pos n) ((pow_dvd_pow L (layer_le k Ω c)).trans hLn)
  have hscale : layerScale L k Ω c = (ℓ : ℝ) := by simp [layerScale, ℓ]
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ0
  set d : ℝ := (Fintype.card ι : ℝ)
  set δ := ε₀ / layerScale L k Ω c ^ 2
  have hδ : 0 ≤ δ := by simp only [δ, hscale]; positivity
  set B := ((ℓ : ℝ) ^ 5) ^ (Fintype.card ι - 1)
  have hB : 0 ≤ B := by positivity
  obtain ⟨u, hu₁, hu⟩ := exists_cornerBoxAxialGauge ho ho' hℓn c U
  set U' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U
  have hTu : ∀ i : ι → Fin ℓ, cornerBoxTransport o U c i = u (cornerBoxSite c i) := fun i ↦ by
    have h' := hu i
    rw [cornerBoxTransport_gaugeTransform ho ho', hu₁, one_mul, mul_inv_eq_one] at h'
    exact h'
  have hT : ∀ x, layerCorner L k Ω x = c → layerTransport o L k Ω U x = u x := fun x hx ↦ by
    have hx' := cornerBoxSite_cellOffset hL0 hΩ hblock hc hx
    rw [← hx', layerTransport_cornerBoxSite U hL0 hLn hΩ hblock hc, hTu]
  -- in the axial gauge the test field is `χ h`
  have hψ : (fun x ↦ ((u x : unitary _) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
      (cellTest o L k Ω U c h x)) = fun x ↦ (cellProfile L k Ω c x : ℂ) • h := by
    funext x
    by_cases hχ : cellProfile L k Ω c x = 0
    · simp [cellTest, hχ]
    · have hx := layerCorner_eq_of_cellProfile_ne_zero hgeom hc hχ
      simp only [cellTest, map_smul, hT x hx]
      rw [coe_unitary_apply_inv_apply]
  rw [← covariantEnergy_gaugeTransform _ _ u U, hψ]
  -- the links of the box in the axial gauge
  have hU' : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.InCornerBox c ℓ →
      ‖((plaquetteHolonomy (Pi.single · 1) U' p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ δ := fun p hp ↦ by
    have h' := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one (u p.site)⁻¹
      (plaquetteHolonomy (Pi.single · 1) U p)
    rw [inv_inv] at h'
    rw [plaquetteHolonomy_gaugeTransform, h']
    exact hU p hp
  have hlink : ∀ (i : ι → Fin ℓ) (μ : ι), (i μ : ℕ) + 1 < ℓ →
      ‖((U' ⟨cornerBoxSite c i, μ⟩ : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ d * ℓ * δ :=
    fun i μ hi ↦ norm_sub_one_le_of_cornerBoxTransport_eq_one ho ho' hU' hδ hu i hi
  set χ := cellProfile L k Ω c
  -- the weight of a link entering a site of the cell
  have hw : ∀ (μ : ι) (z : ι → ZMod n), χ z ≠ 0 →
      ‖((U' ⟨z - Pi.single μ 1, μ⟩ : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) h - h‖ ^ 2 ≤
        ((d * ℓ * δ) ^ 2 + 4 * (if z μ = c μ then 1 else 0)) * ‖h‖ ^ 2 := fun μ z hz ↦ by
    have hzc := layerCorner_eq_of_cellProfile_ne_zero hgeom hc hz
    by_cases hμ : z μ = c μ
    · simp only [hμ, ↓reduceIte]
      have h2 : ‖((U' ⟨z - Pi.single μ 1, μ⟩ : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) h - h‖ ≤ 2 * ‖h‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [Unitary.norm_map]
        linarith
      have : 0 ≤ (d * ℓ * δ) ^ 2 * ‖h‖ ^ 2 := by positivity
      nlinarith [norm_nonneg (((U' ⟨z - Pi.single μ 1, μ⟩ : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) h - h)]
    · obtain ⟨j, hj, hjμ⟩ := exists_cornerBoxSite_sub_single hgeom hc hzc hμ
      simp only [hμ, ↓reduceIte, mul_zero, add_zero]
      have h1 : ‖((U' ⟨z - Pi.single μ 1, μ⟩ : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) h - h‖ ≤ d * ℓ * δ * ‖h‖ := by
        have e : ((U' ⟨z - Pi.single μ 1, μ⟩ : unitary _) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) h - h =
            (((U' ⟨z - Pi.single μ 1, μ⟩ : unitary _) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1) h := by simp
        rw [e, ← hj]
        exact ((_ : EuclideanSpace ℂ κ →L[ℂ] _).le_opNorm h).trans
          (mul_le_mul_of_nonneg_right (hlink j μ hjμ) (norm_nonneg h))
      calc _ ≤ (d * ℓ * δ * ‖h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (d * ℓ * δ) ^ 2 * ‖h‖ ^ 2 := by ring
  -- the sums along one direction
  have hδℓ : (d * ℓ * δ) ^ 2 * (ℓ : ℝ) ^ 5 = d ^ 2 * ε₀ ^ 2 * ℓ ^ 3 := by
    simp only [δ, hscale]
    field_simp
  have hper : ∀ μ : ι, ∑ x, ‖((U' ⟨x, μ⟩ : unitary _) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) ((χ (x + Pi.single μ 1) : ℂ) • h) -
        (χ x : ℂ) • h‖ ^ 2 ≤ 2 * (6 + d ^ 2 * ε₀ ^ 2) * ℓ ^ 3 * B * ‖h‖ ^ 2 := fun μ ↦ by
    refine (sum_norm_profile_link_sq_le hgeom U' μ h (hw μ)).trans ?_
    rw [hδℓ]
    have h1 : (ℓ : ℝ) ^ 2 ≤ ℓ ^ 3 := by nlinarith
    have : 0 ≤ ‖h‖ ^ 2 := sq_nonneg _
    have h2 : (d ^ 2 * ε₀ ^ 2 * ℓ ^ 3 + 4 * ℓ ^ 2 + ℓ ^ 2 * (ℓ + 1)) ≤
        (6 + d ^ 2 * ε₀ ^ 2) * ℓ ^ 3 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hB this)
    nlinarith
  simp only [covariantEnergy, ite_true]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun μ _ ↦ hper μ).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end CellTest

/-! ### The coarse operators -/

section Coarse

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

/-- The corners of the cells in `S`, with a colour: the index set of the coarse fields. -/
abbrev CornerIndex (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (S : Finset (ι → ZMod n))
    (κ : Type*) : Type _ :=
  {b : (ι → ZMod n) × κ // layerCorner L k Ω b.1 = b.1 ∧ b.1 ∈ S}

/-- The averaging `Q'` restricted to `S`: the rows of the corners in `S` and the columns of the
sites of `S`. -/
noncomputable def averageOn (S : Finset (ι → ZMod n)) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) :
    Matrix (CornerIndex L k Ω S κ) {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ :=
  Q.submatrix Subtype.val Subtype.val

/-- **The coarse operator `Q' G' Q'*`** with Dirichlet conditions outside `S`. -/
noncomputable def cornerGreen (S : Finset (ι → ZMod n)) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) :
    Matrix (CornerIndex L k Ω S κ) (CornerIndex L k Ω S κ) ℂ :=
  averageOn S L k Ω Q * (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ

/-- **The coarse operator `Q' G'² Q'*`** with Dirichlet conditions outside `S` (T. Bałaban,
CMP 99 (1985), 389, (3.25)). -/
noncomputable def cornerGreenSq (S : Finset (ι → ZMod n)) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) :
    Matrix (CornerIndex L k Ω S κ) (CornerIndex L k Ω S κ) ℂ :=
  averageOn S L k Ω Q * (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
    (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ

/-- An entry of `A G Aᴴ` is the pairing of two columns of `Aᴴ` through `G`. -/
theorem mul_mul_conjTranspose_apply {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (A : Matrix α β ℂ) (G : Matrix β β ℂ) (i j : α) :
    (A * G * Aᴴ) i j =
      star (Aᴴ *ᵥ Pi.single i 1) ⬝ᵥ (G *ᵥ (Aᴴ *ᵥ Pi.single j 1)) := by
  rw [mulVec_single_one, mulVec_single_one]
  simp only [Matrix.mul_apply, dotProduct, mulVec, col_apply, Pi.star_apply, conjTranspose_apply,
    star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- The column of a corner is supported on its cell, with entries at most `1`. -/
theorem sum_norm_averageOn_col_sq_div_le (hgeom : IsMultiscaleGeometry L k Ω) {γ : ℝ}
    (hγ : 0 < γ) (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hent : ∀ b y, ‖Q b y‖ ≤ 1) (S : Finset (ι → ZMod n)) (i : CornerIndex L k Ω S κ) :
    ∑ x, ‖((averageOn S L k Ω Q)ᴴ *ᵥ Pi.single i 1) x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2) ≤
      Fintype.card κ * layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2) / γ := by
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  have hL0 : 0 < L := hL
  set c := i.1.1
  have hc : layerCorner L k Ω c = c := i.2.1
  set ℓ := layerScale L k Ω c
  have hℓ : 0 < ℓ := layerScale_pos hL0 c
  set h : (ι → ZMod n) × κ → ℝ := fun y ↦ if layerCorner L k Ω y.1 = c then ℓ ^ 2 / γ else 0
  have hterm : ∀ x : {x : (ι → ZMod n) × κ // x.1 ∈ S},
      ‖((averageOn S L k Ω Q)ᴴ *ᵥ Pi.single i 1) x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2) ≤
        h x.1 := fun x ↦ by
    rw [mulVec_single_one, col_apply, conjTranspose_apply, norm_star]
    simp only [averageOn, submatrix_apply]
    by_cases hx : Q i.1 x.1 = 0
    · rw [hx, norm_zero]
      simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      split_ifs
      · positivity
      · exact le_rfl
    · have hxc : layerCorner L k Ω x.1.1 = c := hsupp _ _ hx
      have hlay : layerScale L k Ω x.1.1 = ℓ := by
        simp only [layerScale, ℓ, ← hxc, layer_layerCorner hL0 hΩ hblock]
      simp only [h, hxc, ite_true, hlay]
      rw [div_div_eq_mul_div]
      have h1 : ‖Q i.1 x.1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hent _ _)
      have : 0 < ℓ ^ 2 := by positivity
      rw [div_le_div_iff_of_pos_right hγ]
      nlinarith
  calc ∑ x, ‖((averageOn S L k Ω Q)ᴴ *ᵥ Pi.single i 1) x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2)
      ≤ ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, h x.1 := Finset.sum_le_sum fun x _ ↦ hterm x
    _ ≤ ∑ y, h y := by
        rw [← Finset.sum_subtype (univ.filter fun x : (ι → ZMod n) × κ ↦ x.1 ∈ S)
          (p := fun x : (ι → ZMod n) × κ ↦ x.1 ∈ S) (fun x ↦ by simp) h]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun y _ _ ↦ by simp only [h]; split_ifs <;> positivity
    _ = Fintype.card κ * ℓ ^ (Fintype.card ι + 2) / γ := by
        have hcell : (∑ x : ι → ZMod n, if layerCorner L k Ω x = c then ℓ ^ 2 / γ else 0) =
            ℓ ^ Fintype.card ι * (ℓ ^ 2 / γ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            card_filter_layerCorner_eq hL0 hLn hΩ hblock hc]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp only [h, hcell, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [pow_add]
        ring

/-- From a site of the cell of `c`, the cell of `c'` is at layer distance at least
`d(c, c') - 4 d`. -/
theorem sub_le_infLayerDist (hgeom : IsMultiscaleGeometry L k Ω) {c c' x : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) (hc' : layerCorner L k Ω c' = c')
    (hx : layerCorner L k Ω x = c) (hF : (univ.filter fun z ↦ layerCorner L k Ω z = c').Nonempty) :
    layerDist 𝕋 (L : ℝ) k Ω c c' - 4 * Fintype.card ι ≤
      infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c') hF x := by
  obtain ⟨hL, -, hΩ, hblock⟩ := hgeom
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  refine le_inf' hF _ fun z hz ↦ ?_
  rw [mem_filter] at hz
  have h1 := layerDist_le_of_layerCorner_eq hL hΩ hblock (hc.trans hx.symm)
  have h2 := layerDist_le_of_layerCorner_eq hL hΩ hblock (hz.2.trans hc'.symm)
  have h3 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 c x c'
  have h4 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 x z c'
  have h5 := layerDist_comm (G := 𝕋) (k := k) (Ω := Ω) hL0 x z
  linarith

/-- **The entries of `Q' G'_W Q'*` decay at every cell weight between two couplings**
(`G'_W = (Ω₀ (Δ_U + Q'* W Q') Ω₀)⁻¹`; the constant coupling is `norm_cornerGreen_apply_le`): for
`a₀ ℓ^{-2-d} ≤ W ≤ a₁ ℓ^{-2-d}`, an averaging of the cells with lower bound `γ > 0` at the
coupling `a₀ ≥ 0` and `s = multiscaleError` at `a₁` below `1`, the entry between the corners
`c`, `c'` is at most `(1 - s)⁻¹ e^{4 d ε} (#κ / γ) ℓ(c)^{1 + d/2} ℓ(c')^{1 + d/2} e^{-ε d(c, c')}`
(from the weighted bound `norm_star_dotProduct_inv_submatrix_multiscaleOperatorW_mulVec_le`). -/
theorem norm_averageOn_mul_inv_multiscaleOperatorW_mul_conjTranspose_apply_le
    (hgeom : IsMultiscaleGeometry L k Ω) {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a₀ γ) {W : (ι → ZMod n) → ℝ}
    (hW₀ : ∀ c, cellWeight L k Ω a₀ c ≤ W c) (hW₁ : ∀ c, W c ≤ cellWeight L k Ω a₁ c)
    (S : Finset (ι → ZMod n)) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε < 1)
    (i j : CornerIndex L k Ω S κ) :
    ‖(averageOn S L k Ω Q * ((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val)⁻¹ *
        (averageOn S L k Ω Q)ᴴ : Matrix (CornerIndex L k Ω S κ) (CornerIndex L k Ω S κ) ℂ)
          i j‖ ≤
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * (Fintype.card κ / γ) *
        Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2)) *
        Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 2)) *
        Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)) := by
  set A := averageOn S L k Ω Q
  set g := Aᴴ *ᵥ Pi.single i 1
  set f := Aᴴ *ᵥ Pi.single j 1
  set F := univ.filter fun z ↦ layerCorner L k Ω z = j.1.1
  have hF : F.Nonempty := ⟨j.1.1, mem_filter.2 ⟨mem_univ _, j.2.1⟩⟩
  have hcol : ∀ (b : CornerIndex L k Ω S κ) (x : {x : (ι → ZMod n) × κ // x.1 ∈ S}),
      (Aᴴ *ᵥ Pi.single b 1) x ≠ 0 → layerCorner L k Ω x.1.1 = b.1.1 := fun b x hx ↦ by
    rw [mulVec_single_one, col_apply, conjTranspose_apply] at hx
    simp only [A, averageOn, submatrix_apply, ne_eq, star_eq_zero] at hx
    exact hQ.supp _ _ hx
  have hf : ∀ x, f x ≠ 0 → x.1.1 ∈ F := fun x hx ↦ mem_filter.2 ⟨mem_univ _, hcol j x hx⟩
  have hg : ∀ x, g x ≠ 0 → ε * (layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1 - 4 * Fintype.card ι) ≤
      ε * infLayerDist L k Ω F hF x.1.1 := fun x hx ↦
    mul_le_mul_of_nonneg_left (sub_le_infLayerDist hgeom i.2.1 j.2.1 (hcol i x hx) hF) hε
  rw [mul_mul_conjTranspose_apply]
  refine (norm_star_dotProduct_inv_submatrix_multiscaleOperatorW_mulVec_le hgeom ha₀ hγ hQ hW₀
    hW₁ S hF hε hs hf hg).trans ?_
  have hsq : ∀ b : CornerIndex L k Ω S κ,
      Real.sqrt (∑ x, ‖(Aᴴ *ᵥ Pi.single b 1) x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2)) ≤
        Real.sqrt (Fintype.card κ / γ) *
          Real.sqrt (layerScale L k Ω b.1.1 ^ (Fintype.card ι + 2)) := fun b ↦ by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ((sum_norm_averageOn_col_sq_div_le hgeom hγ hQ.supp
      hQ.norm_apply_le S b).trans (le_of_eq ?_))
    ring
  have hs1 : 0 ≤ (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ :=
    inv_nonneg.2 (by linarith)
  have hm : Real.sqrt (Fintype.card κ / γ) * Real.sqrt (Fintype.card κ / γ) =
      Fintype.card κ / γ := Real.mul_self_sqrt (by positivity)
  calc (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ *
        Real.exp (-(ε * (layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1 - 4 * Fintype.card ι))) *
        (Real.sqrt (∑ x, ‖g x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2)) *
          Real.sqrt (∑ x, ‖f x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2)))
      ≤ (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ *
        Real.exp (-(ε * (layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1 - 4 * Fintype.card ι))) *
        ((Real.sqrt (Fintype.card κ / γ) *
            Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2))) *
          (Real.sqrt (Fintype.card κ / γ) *
            Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 2)))) := by
        gcongr
        · exact hsq i
        · exact hsq j
    _ = _ := by
        rw [show -(ε * (layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1 - 4 * Fintype.card ι)) =
          4 * Fintype.card ι * ε + -(ε * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1) by ring,
          Real.exp_add, show ∀ p q r : ℝ, (p * q) * (p * r) = (p * p) * (q * r) from
            fun _ _ _ ↦ by ring, hm]
        ring

/-- **The entries of `Q' G' Q'*` decay**: between the corners `c`, `c'` they are at most
`(1 - s)⁻¹ e^{4 d ε} m γ⁻¹ ℓ(c)^{1 + d/2} ℓ(c')^{1 + d/2} e^{-ε d(c, c')}`, for every averaging of
the cells with lower bound `γ`, `s = multiscaleError < 1`. -/
theorem norm_cornerGreen_apply_le (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a) {γ : ℝ}
    (hγ : 0 < γ) (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n)) {ε : ℝ}
    (hε : 0 ≤ ε) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    (i j : CornerIndex L k Ω S κ) :
    ‖cornerGreen S L k Ω U Q a i j‖ ≤
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * (Fintype.card κ / γ) *
        Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2)) *
        Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 2)) *
        Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)) :=
  norm_averageOn_mul_inv_multiscaleOperatorW_mul_conjTranspose_apply_le hgeom ha hγ hQ
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) S hε hs i j

end Coarse

/-! ### The lower bound of `Q' G' Q'*` -/

section CornerLower

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ} {o : List ι}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}

/-- The extension by zero of a coarse field to all sites with a colour. -/
noncomputable def cornerExtend (S : Finset (ι → ZMod n)) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (f : CornerIndex L k Ω S κ → ℂ) : (ι → ZMod n) × κ → ℂ :=
  fun b ↦ if hb : layerCorner L k Ω b.1 = b.1 ∧ b.1 ∈ S then f ⟨b, hb⟩ else 0

omit [DecidableEq κ] in
/-- Sums over the coarse indices are sums over all indices of the extension by zero. -/
theorem sum_cornerExtend (S : Finset (ι → ZMod n)) (f : CornerIndex L k Ω S κ → ℂ)
    (G : (ι → ZMod n) × κ → ℂ → ℝ) (hG : ∀ b, G b 0 = 0) :
    ∑ i, G i.1 (f i) = ∑ b, G b (cornerExtend S L k Ω f b) := by
  calc ∑ i, G i.1 (f i) = ∑ i : CornerIndex L k Ω S κ, G i.1 (cornerExtend S L k Ω f i.1) :=
        Finset.sum_congr rfl fun i _ ↦ by simp [cornerExtend, i.2]
    _ = ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × κ ↦ layerCorner L k Ω b.1 = b.1 ∧ b.1 ∈ S),
          G b (cornerExtend S L k Ω f b) :=
        (Finset.sum_subtype _ (fun b ↦ by simp) (fun b ↦ G b (cornerExtend S L k Ω f b))).symm
    _ = _ := Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb ↦ by
        have : ¬ (layerCorner L k Ω b.1 = b.1 ∧ b.1 ∈ S) := by simpa using hb
        simp [cornerExtend, this, hG]

omit [DecidableEq κ] [NeZero n] in
theorem cellTest_smul (c : ι → ZMod n) (r : ℂ) (h : EuclideanSpace ℂ κ) :
    cellTest o L k Ω U c (r • h) = r • cellTest o L k Ω U c h := by
  funext x
  simp only [cellTest, map_smul, Pi.smul_apply, smul_comm r]

/-- The field of the test fields of the cells, as a vector of components. -/
noncomputable def testVector (o : List ι) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (lam : (ι → ZMod n) → ℝ) (F : (ι → ZMod n) × κ → ℂ) : (ι → ZMod n) × κ → ℂ :=
  fun b ↦ (∑ c, (lam c : ℂ) • cellTest o L k Ω U c (WithLp.toLp 2 fun i ↦ F (c, i)) b.1) b.2

omit [DecidableEq κ] in
theorem euclideanField_testVector (lam : (ι → ZMod n) → ℝ) (F : (ι → ZMod n) × κ → ℂ) :
    euclideanField (testVector o L k Ω U lam F) =
      fun x ↦ ∑ c, (lam c : ℂ) • cellTest o L k Ω U c (WithLp.toLp 2 fun i ↦ F (c, i)) x := by
  funext x
  rfl

/-- **The axial cell sum of the test vector**: `(Q v)(b) = λ_c (∑ χ_c) F(b)`, `c = b.1`, if `F`
vanishes at the sites that are not corners. -/
theorem layerCellSumMatrix_mulVec_testVector (hgeom : IsMultiscaleGeometry L k Ω)
    (lam : (ι → ZMod n) → ℝ) {F : (ι → ZMod n) × κ → ℂ}
    (hF : ∀ b, layerCorner L k Ω b.1 ≠ b.1 → F b = 0) (b : (ι → ZMod n) × κ) :
    (layerCellSumMatrix o L k Ω U *ᵥ testVector o L k Ω U lam F) b =
      ((lam b.1 * ∑ x, cellProfile L k Ω b.1 x : ℝ) : ℂ) * F b := by
  obtain ⟨c, i⟩ := b
  rw [layerCellSumMatrix_mulVec, euclideanField_testVector]
  by_cases hc : layerCorner L k Ω c = c
  · rw [sum_layerTransport_sum_cellTest hgeom hc lam _ fun c' hc' ↦ by
      ext j; simp [hF (c', j) hc']]
    simp
  · have hempty : univ.filter (fun x ↦ layerCorner L k Ω x = c) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hx
      exact hc (hx ▸ layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block x)
    rw [hempty, Finset.sum_empty, hF (c, i) hc]
    simp

/-- The coefficient of the lower bound of `Q' G' Q'*` on a cell of side `ℓ`: with
`S = (ℓ (ℓ + 1)(ℓ + 2) / 6)^d`, `E = e ℓ³ (ℓ⁵)^{d-1}`, `W = a ℓ^{-2-d}` and
`λ = S / (2 E + W S²)`, `2 λ S - 2 λ² E - W λ² S² ≥ ℓ^{d+2} / (36^d (2 e + a))`, `d = m + 1`. -/
theorem cornerCoeff_ge {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (m : ℕ) {e a : ℝ} (he : 0 ≤ e) (ha : 0 < a) :
    ℓ ^ (m + 3) / (36 ^ (m + 1) * (2 * e + a)) ≤
      2 * ((ℓ * (ℓ + 1) * (ℓ + 2) / 6) ^ (m + 1) /
          (2 * (e * ℓ ^ 3 * (ℓ ^ 5) ^ m) + a / ℓ ^ (2 + (m + 1)) *
            ((ℓ * (ℓ + 1) * (ℓ + 2) / 6) ^ (m + 1)) ^ 2)) *
        (ℓ * (ℓ + 1) * (ℓ + 2) / 6) ^ (m + 1) -
      2 * ((ℓ * (ℓ + 1) * (ℓ + 2) / 6) ^ (m + 1) /
          (2 * (e * ℓ ^ 3 * (ℓ ^ 5) ^ m) + a / ℓ ^ (2 + (m + 1)) *
            ((ℓ * (ℓ + 1) * (ℓ + 2) / 6) ^ (m + 1)) ^ 2)) ^ 2 * (e * ℓ ^ 3 * (ℓ ^ 5) ^ m) -
      a / ℓ ^ (2 + (m + 1)) *
        ((ℓ * (ℓ + 1) * (ℓ + 2) / 6) ^ (m + 1) /
          (2 * (e * ℓ ^ 3 * (ℓ ^ 5) ^ m) + a / ℓ ^ (2 + (m + 1)) *
            ((ℓ * (ℓ + 1) * (ℓ + 2) / 6) ^ (m + 1)) ^ 2)) ^ 2 *
        ((ℓ * (ℓ + 1) * (ℓ + 2) / 6) ^ (m + 1)) ^ 2 := by
  have hℓ0 : 0 < ℓ := by linarith
  set S := (ℓ * (ℓ + 1) * (ℓ + 2) / 6) ^ (m + 1)
  set E := e * ℓ ^ 3 * (ℓ ^ 5) ^ m
  set W := a / ℓ ^ (2 + (m + 1))
  have hS0 : 0 < S := by positivity
  have hE0 : 0 ≤ E := by positivity
  have hW0 : 0 < W := by positivity
  set D := 2 * E + W * S ^ 2
  have hD : 0 < D := by positivity
  have hq : 2 * (S / D) * S - 2 * (S / D) ^ 2 * E - W * (S / D) ^ 2 * S ^ 2 = S ^ 2 / D := by
    field_simp
    ring
  rw [hq]
  -- bounds on `S`
  have hSlo : (ℓ ^ 3 / 6) ^ (m + 1) ≤ S := by
    apply pow_le_pow_left₀ (by positivity)
    have : ℓ ^ 3 ≤ ℓ * (ℓ + 1) * (ℓ + 2) := by nlinarith
    linarith
  have hShi : S ≤ (ℓ ^ 3) ^ (m + 1) := by
    apply pow_le_pow_left₀ (by positivity)
    have h1 : ℓ ^ 2 ≤ ℓ ^ 3 := by nlinarith
    have h2 : ℓ ≤ ℓ ^ 2 := by nlinarith
    have : ℓ * (ℓ + 1) * (ℓ + 2) ≤ 6 * ℓ ^ 3 := by nlinarith
    linarith
  have hpow : ∀ j : ℕ, 0 < ℓ ^ j := fun j ↦ pow_pos hℓ0 j
  -- `D ≤ (2 e + a) ℓ^{5m + 3}`
  have hWS : W * S ^ 2 ≤ a * ℓ ^ (5 * m + 3) := by
    have h1 : S ^ 2 ≤ ((ℓ ^ 3) ^ (m + 1)) ^ 2 := pow_le_pow_left₀ hS0.le hShi 2
    have h2 : ((ℓ ^ 3) ^ (m + 1)) ^ 2 = ℓ ^ (5 * m + 3) * ℓ ^ (2 + (m + 1)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
    calc W * S ^ 2 ≤ W * (((ℓ ^ 3) ^ (m + 1)) ^ 2) := mul_le_mul_of_nonneg_left h1 hW0.le
      _ = a * ℓ ^ (5 * m + 3) := by
          rw [h2]; simp only [W]; field_simp
  have hE : E = e * ℓ ^ (5 * m + 3) := by
    simp only [E]; rw [← pow_mul, mul_assoc, ← pow_add]; ring_nf
  have hDle : D ≤ (2 * e + a) * ℓ ^ (5 * m + 3) := by
    simp only [D]; rw [hE]; nlinarith
  have hS2 : ℓ ^ (6 * m + 6) / 36 ^ (m + 1) ≤ S ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hSlo 2
    calc ℓ ^ (6 * m + 6) / 36 ^ (m + 1) = ((ℓ ^ 3 / 6) ^ (m + 1)) ^ 2 := by
          rw [div_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul,
            show (36 : ℝ) = 6 ^ 2 by norm_num, ← pow_mul]
          ring_nf
      _ ≤ S ^ 2 := this
  have h2ea : 0 < 2 * e + a := by linarith
  rw [div_le_div_iff₀ (by positivity) hD]
  calc ℓ ^ (m + 3) * D ≤ ℓ ^ (m + 3) * ((2 * e + a) * ℓ ^ (5 * m + 3)) :=
        mul_le_mul_of_nonneg_left hDle (hpow _).le
    _ = (ℓ ^ (6 * m + 6) / 36 ^ (m + 1)) * (36 ^ (m + 1) * (2 * e + a)) := by
        field_simp
        rw [← pow_add]
        ring_nf
    _ ≤ S ^ 2 * (36 ^ (m + 1) * (2 * e + a)) :=
        mul_le_mul_of_nonneg_right hS2 (by positivity)

/-- **The cell coefficient with a defect**: for `λ = S / (2 E + W S²)` and `0 ≤ δ`,
`2 λ S (1 - δ) - 2 λ² E - W λ² S² (1 + δ)² ≥ (1 - 4 δ - δ²) (2 λ S - 2 λ² E - W λ² S²)`. -/
theorem coeff_sub_defect_ge {S E W δ : ℝ} (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (hD : 0 < 2 * E + W * S ^ 2) :
    (1 - 4 * δ - δ ^ 2) * (2 * (S / (2 * E + W * S ^ 2)) * S -
        2 * (S / (2 * E + W * S ^ 2)) ^ 2 * E - W * (S / (2 * E + W * S ^ 2) * S) ^ 2) ≤
      2 * (S / (2 * E + W * S ^ 2)) * S * (1 - δ) - 2 * (S / (2 * E + W * S ^ 2)) ^ 2 * E -
        W * (S / (2 * E + W * S ^ 2) * S) ^ 2 * (1 + δ) ^ 2 := by
  set D := 2 * E + W * S ^ 2 with hDdef
  rw [← sub_nonneg]
  have key : 2 * (S / D) * S * (1 - δ) - 2 * (S / D) ^ 2 * E - W * (S / D * S) ^ 2 * (1 + δ) ^ 2 -
      (1 - 4 * δ - δ ^ 2) * (2 * (S / D) * S - 2 * (S / D) ^ 2 * E - W * (S / D * S) ^ 2) =
      S ^ 2 / D ^ 2 * (2 * E * (2 * δ + δ ^ 2)) := by
    field_simp
    ring
  rw [key]
  positivity

omit [DecidableEq κ] in
/-- **A cell kernel reads a sum of test fields on one cell**: on the cell of `c`,
`∑_x M c x (∑_{c'} λ_{c'} χ_{c'}(x) T(x)⁻¹ h_{c'}) = ∑_x λ_c χ_c(x) M c x (T(x)⁻¹ h_c)`. -/
theorem sum_cellKernel_sum_cellTest (hgeom : IsMultiscaleGeometry L k Ω) {c : ι → ZMod n}
    (M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (lam : (ι → ZMod n) → ℝ) (h : (ι → ZMod n) → EuclideanSpace ℂ κ)
    (hh : ∀ c', layerCorner L k Ω c' ≠ c' → h c' = 0) :
    ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        M c x (∑ c', (lam c' : ℂ) • cellTest o L k Ω U c' (h c') x) =
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((lam c * cellProfile L k Ω c x : ℝ) : ℂ) •
          M c x ((((layerTransport o L k Ω U x)⁻¹ : unitary _) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (h c)) := by
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_filter] at hx
  have hone : ∀ c', (lam c' : ℂ) • cellTest o L k Ω U c' (h c') x =
      if c' = c then ((lam c * cellProfile L k Ω c x : ℝ) : ℂ) •
        (((layerTransport o L k Ω U x)⁻¹ : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (h c) else 0 := fun c' ↦ by
    split_ifs with hcc
    · subst hcc
      simp only [cellTest, smul_smul]
      push_cast
      rfl
    · by_cases hc' : layerCorner L k Ω c' = c'
      · have : cellProfile L k Ω c' x = 0 := by
          by_contra hne
          exact hcc ((layerCorner_eq_of_cellProfile_ne_zero hgeom hc' hne).symm.trans hx.2)
        simp [cellTest, this]
      · simp [cellTest, hh c' hc']
  rw [Finset.sum_congr rfl fun c' _ ↦ hone c', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, map_smul]

omit [DecidableEq ι] [NeZero n] in
theorem cellProfile_nonneg (c x : ι → ZMod n) : 0 ≤ cellProfile L k Ω c x :=
  Finset.prod_nonneg fun μ _ ↦ by
    unfold lineProfile
    split_ifs with h
    · exact boxProfile_nonneg h.le
    · exact le_rfl

omit [DecidableEq κ] in
/-- **A cell kernel within `δ` of `W T` on the transported test field**:
`‖∑_x λ χ_c(x) M c x (T(x)⁻¹ h) - λ (∑ χ_c) W h‖ ≤ λ (∑ χ_c) δ ‖h‖`. -/
theorem norm_sum_cellKernel_sub_le (hgeom : IsMultiscaleGeometry L k Ω) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c)
    (M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    {W : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)} {δ : ℝ}
    (hW : ∀ x, layerCorner L k Ω x = c →
      ‖M c x - (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) *
        ((layerTransport o L k Ω U x : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)‖ ≤ δ)
    {lam : ℝ} (hlam : 0 ≤ lam) (h : EuclideanSpace ℂ κ) :
    ‖∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((lam * cellProfile L k Ω c x : ℝ) : ℂ) •
          M c x ((((layerTransport o L k Ω U x)⁻¹ : unitary _) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) h) -
        ((lam * ∑ x, cellProfile L k Ω c x : ℝ) : ℂ) •
          (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) h‖ ≤
      lam * (∑ x, cellProfile L k Ω c x) * δ * ‖h‖ := by
  have hS : ∑ x, cellProfile L k Ω c x =
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), cellProfile L k Ω c x := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_).symm
    by_contra hne
    exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      layerCorner_eq_of_cellProfile_ne_zero hgeom hc hne⟩)
  set T : (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ := fun x ↦
    ((layerTransport o L k Ω U x : unitary _) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
  set Ti : (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ := fun x ↦
    (((layerTransport o L k Ω U x)⁻¹ : unitary _) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
  have hTT : ∀ x, ((W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) * T x) (Ti x h) =
      (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) h := fun x ↦ by
    change (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (T x (Ti x h)) = _
    rw [coe_unitary_apply_inv_apply]
  have hWh : ((lam * ∑ x, cellProfile L k Ω c x : ℝ) : ℂ) •
      (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) h =
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((lam * cellProfile L k Ω c x : ℝ) : ℂ) •
          ((W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) * T x) (Ti x h) := by
    simp only [hTT]
    rw [← Finset.sum_smul, hS, Finset.mul_sum]
    push_cast
    rfl
  rw [hWh, ← Finset.sum_sub_distrib]
  have hS0 : ∀ x, 0 ≤ lam * cellProfile L k Ω c x := fun x ↦
    mul_nonneg hlam (cellProfile_nonneg c x)
  calc ‖∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        (((lam * cellProfile L k Ω c x : ℝ) : ℂ) • M c x (Ti x h) -
          ((lam * cellProfile L k Ω c x : ℝ) : ℂ) •
            ((W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) * T x) (Ti x h))‖
      ≤ ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
          (lam * cellProfile L k Ω c x) * (δ * ‖h‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
        rw [← smul_sub, ← _root_.sub_apply, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (hS0 x)]
        refine mul_le_mul_of_nonneg_left ?_ (hS0 x)
        have hu : ‖Ti x h‖ = ‖h‖ := Unitary.norm_map _ h
        calc ‖(M c x - (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) * T x) (Ti x h)‖
            ≤ ‖M c x - (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) * T x‖ * ‖Ti x h‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ δ * ‖h‖ := by
              rw [hu]
              exact mul_le_mul_of_nonneg_right (hW x (Finset.mem_filter.1 hx).2) (norm_nonneg _)
    _ = lam * (∑ x, cellProfile L k Ω c x) * δ * ‖h‖ := by
        rw [hS, ← Finset.sum_mul, ← Finset.mul_sum]
        ring

omit [DecidableEq κ] in
/-- Sums of weighted squares over the components are sums over the sites. -/
theorem sum_mul_norm_sq_eq_sum_euclideanField {X : Type*} [Fintype X] (g : X → ℝ)
    (F : X × κ → ℂ) : ∑ b, g b.1 * ‖F b‖ ^ 2 = ∑ x, g x * ‖euclideanField F x‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  rfl

variable [LinearOrder ι]

omit [DecidableEq κ] in
/-- **The energy of the test vector**: `≤ 2 ∑_b λ_c² Ē_c ‖F b‖²`, `c = b.1`,
`Ē_c = 2 d (6 + d² ε₀²) ℓ³ (ℓ⁵)^{d-1}`, if the plaquettes of every cell are within
`ε₀ ℓ^{-2}` of `1` and `F` vanishes at the sites that are not corners. -/
theorem covariantEnergy_testVector_le (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    (lam : (ι → ZMod n) → ℝ) {F : (ι → ZMod n) × κ → ℂ}
    (hF : ∀ b, layerCorner L k Ω b.1 ≠ b.1 → F b = 0) :
    covariantEnergy (Pi.single · 1) (fun _ _ ↦ True) U
        (euclideanField (testVector o L k Ω U lam F)) ≤
      2 * ∑ b : (ι → ZMod n) × κ, lam b.1 ^ 2 * (2 * Fintype.card ι *
        (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) * ((L ^ layer k Ω b.1 : ℕ) : ℝ) ^ 3 *
        (((L ^ layer k Ω b.1 : ℕ) : ℝ) ^ 5) ^ (Fintype.card ι - 1)) * ‖F b‖ ^ 2 := by
  set h : (ι → ZMod n) → EuclideanSpace ℂ κ := fun c ↦ WithLp.toLp 2 fun i ↦ F (c, i)
  have hh : ∀ c, layerCorner L k Ω c ≠ c → h c = 0 := fun c hc ↦ by
    ext i; simp [h, hF (c, i) hc]
  set Ebar : (ι → ZMod n) → ℝ := fun c ↦ 2 * Fintype.card ι *
    (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) * ((L ^ layer k Ω c : ℕ) : ℝ) ^ 3 *
    (((L ^ layer k Ω c : ℕ) : ℝ) ^ 5) ^ (Fintype.card ι - 1)
  rw [euclideanField_testVector]
  refine (covariantEnergy_sum_le (L := L) (k := k) (Ω := Ω) U univ
    (fun c x ↦ (lam c : ℂ) • cellTest o L k Ω U c (h c) x) fun c x hx ↦ ?_).trans ?_
  · have hc : layerCorner L k Ω c = c := by
      by_contra hc
      exact hx (by simp [hh c hc, cellTest])
    refine layerCorner_eq_of_cellProfile_ne_zero hgeom hc fun h0 ↦ hx ?_
    simp [cellTest, h0]
  · have hterm : ∀ c, covariantEnergy (Pi.single · 1) (fun _ _ ↦ True) U
        (fun x ↦ (lam c : ℂ) • cellTest o L k Ω U c (h c) x) ≤
          lam c ^ 2 * Ebar c * ‖h c‖ ^ 2 := fun c ↦ by
      have e : (fun x ↦ (lam c : ℂ) • cellTest o L k Ω U c (h c) x) =
          cellTest o L k Ω U c ((lam c : ℂ) • h c) := by
        rw [cellTest_smul]; rfl
      rw [e]
      by_cases hc : layerCorner L k Ω c = c
      · refine (covariantEnergy_cellTest_le hgeom ho ho' hε₀ hc (hU c hc) _).trans
          (le_of_eq ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      · have h0 : cellTest o L k Ω U c ((lam c : ℂ) • h c) = fun _ ↦ 0 := by
          funext x; simp [cellTest, hh c hc]
        rw [h0]
        simp only [covariantEnergy, map_zero, sub_self, norm_zero]
        simp only [ite_true, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero]
        have : 0 ≤ Ebar c := by simp only [Ebar]; positivity
        positivity
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hterm c)
      (by norm_num)).trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]

/-- **The lower bound of `Q' G' Q'*` for every averaging kernel** (an ingredient of the carrier's
`L²` form of Theorem 3.2; the print's Theorem 3.2 is (3.48) for `(Q′G′²Q′*)⁻¹` (T. Bałaban, CMP 99
(1985), 389); with `Q'` the linear part of the average of gauge transformations, CMP 98 (78)): for
`Q' = cellKernelMatrix M`, `M` an averaging kernel within `δ` of the transports with `4 δ + δ² ≤ 1`,
an averaging of the cells with lower bound `γ > 0`, Dirichlet conditions outside a union `S` of
cells, plaquettes of every cell within `ε₀ ℓ^{-2}` of `1` and `a > 0`,
`(1 - 4 δ - δ²) ∑_i ℓ_i^{d+2} ‖f i‖² / (36^d (4 d (6 + d² ε₀²) + a)) ≤ Re ⟨f, Q' G' Q'* f⟩`. -/
theorem sum_div_mul_norm_sq_le_re_cornerGreen_of_isAveragingKernel [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    {M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ} {δ : ℝ}
    (hM : IsAveragingKernel o L k Ω U M δ) (hδ : 0 ≤ δ) (hδ1 : 4 * δ + δ ^ 2 ≤ 1)
    {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ)
    (S : Finset (ι → ZMod n)) (hS : ∀ x, layerCorner L k Ω x ∈ S → x ∈ S)
    (f : CornerIndex L k Ω S κ → ℂ) :
    ∑ i, (1 - 4 * δ - δ ^ 2) * (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2) /
        (36 ^ Fintype.card ι * (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a))) *
        ‖f i‖ ^ 2 ≤
      RCLike.re (star f ⬝ᵥ (cornerGreen S L k Ω U (cellKernelMatrix L k Ω M) a *ᵥ f)) := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 :=
    ⟨Fintype.card ι - 1, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  have hgeom' := hgeom
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  have hL0 : 0 < L := hL
  set Q := cellKernelMatrix L k Ω M
  set A := averageOn S L k Ω Q
  set B := multiscaleOperatorOn S L k Ω U Q a
  set F := cornerExtend S L k Ω f
  have hF : ∀ b, layerCorner L k Ω b.1 ≠ b.1 → F b = 0 := fun b hb ↦ by
    simp [F, cornerExtend, hb]
  have hFc : ∀ c, layerCorner L k Ω c ≠ c → euclideanField F c = 0 := fun c hc ↦ by
    ext i; simp [euclideanField, hF (c, i) hc]
  -- the rotations of the cells
  classical
  set Wc : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) := fun c ↦
    if hc : layerCorner L k Ω c = c then (hM.near c hc).choose else 1 with hWcdef
  have hWc : ∀ c, layerCorner L k Ω c = c → ∀ x, layerCorner L k Ω x = c →
      ‖M c x - (Wc c : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) *
        ((layerTransport o L k Ω U x : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)‖ ≤ δ := fun c hc x hx ↦ by
    simp only [hWcdef, dite_eq_left hc]
    exact (hM.near c hc).choose_spec x hx
  set F' : (ι → ZMod n) × κ → ℂ := fun b ↦
    ((((Wc b.1)⁻¹ : unitary _) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
      (euclideanField F b.1)) b.2 with hF'def
  have hF'e : ∀ c, euclideanField F' c =
      (((Wc c)⁻¹ : unitary _) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (euclideanField F c) := fun c ↦ by ext i; rfl
  have hF'norm : ∀ c, ‖euclideanField F' c‖ = ‖euclideanField F c‖ := fun c ↦ by
    rw [hF'e]; exact Unitary.norm_map _ _
  have hF' : ∀ b, layerCorner L k Ω b.1 ≠ b.1 → F' b = 0 := fun b hb ↦ by
    simp [hF'def, hFc b.1 hb]
  -- the scales and the test vector
  set ℓ : (ι → ZMod n) → ℝ := fun c ↦ ((L ^ layer k Ω c : ℕ) : ℝ)
  set e : ℝ := 2 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2)
  set Sc : (ι → ZMod n) → ℝ := fun c ↦ (ℓ c * (ℓ c + 1) * (ℓ c + 2) / 6) ^ Fintype.card ι
  set Eb : (ι → ZMod n) → ℝ := fun c ↦ e * ℓ c ^ 3 * (ℓ c ^ 5) ^ (Fintype.card ι - 1)
  set Wt : (ι → ZMod n) → ℝ := fun c ↦ cellWeight L k Ω a c
  set lam : (ι → ZMod n) → ℝ := fun c ↦ Sc c / (2 * Eb c + Wt c * Sc c ^ 2)
  set v := testVector o L k Ω U lam F'
  have hℓ1 : ∀ c, 1 ≤ ℓ c := fun c ↦ by simp only [ℓ]; exact_mod_cast Nat.one_le_pow _ _ hL0
  have hSc0 : ∀ c, 0 ≤ Sc c := fun c ↦ by have := hℓ1 c; positivity
  have he : 0 ≤ e := by positivity
  have hEb0 : ∀ c, 0 ≤ Eb c := fun c ↦ by have := hℓ1 c; positivity
  have hWt0 : ∀ c, 0 ≤ Wt c := fun c ↦ by
    simp only [Wt, cellWeight]; have := layerScale_pos (k := k) (Ω := Ω) hL0 c; positivity
  have hD0 : ∀ c, 0 < 2 * Eb c + Wt c * Sc c ^ 2 := fun c ↦ by
    have h1 : 0 < Sc c := by have := hℓ1 c; simp only [Sc]; positivity
    have h2 : 0 < Wt c := by
      simp only [Wt, cellWeight]; have := layerScale_pos (k := k) (Ω := Ω) hL0 c; positivity
    have := hEb0 c
    positivity
  have hlam0 : ∀ c, 0 ≤ lam c := fun c ↦ div_nonneg (hSc0 c) (hD0 c).le
  have hSsum : ∀ c, ∑ x, cellProfile L k Ω c x = Sc c := fun c ↦ by
    rw [sum_cellProfile hgeom']
  -- the kernel on the test vector, cell by cell
  have hQv : ∀ c, layerCorner L k Ω c = c →
      ‖euclideanField (Q *ᵥ v) c - ((lam c * Sc c : ℝ) : ℂ) • euclideanField F c‖ ≤
        lam c * Sc c * δ * ‖euclideanField F c‖ := fun c hc ↦ by
    have h1 : euclideanField (Q *ᵥ v) c = ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        M c x (euclideanField v x) := by
      ext i
      simp only [euclideanField, PiLp.toLp_apply, Q, cellKernelMatrix_mulVec]
    rw [h1, euclideanField_testVector]
    rw [sum_cellKernel_sum_cellTest hgeom' M lam (fun c' ↦ WithLp.toLp 2 fun i ↦ F' (c', i))
      (fun c' hc' ↦ by ext i; simp [hF' (c', i) hc'])]
    have h2 := norm_sum_cellKernel_sub_le hgeom' hc M (hWc c hc) (hlam0 c)
      (WithLp.toLp 2 fun i ↦ F' (c, i))
    have h3 : (WithLp.toLp 2 fun i ↦ F' (c, i) : EuclideanSpace ℂ κ) = euclideanField F' c := rfl
    rw [h3, hF'e, coe_unitary_apply_inv_apply, hSsum] at h2
    rw [h3, hF'e]
    refine h2.trans (le_of_eq ?_)
    rw [← hF'e, hF'norm]
  have hQv0 : ∀ c, layerCorner L k Ω c ≠ c → euclideanField (Q *ᵥ v) c = 0 := fun c hc ↦ by
    ext i
    simp only [euclideanField, PiLp.toLp_apply, Q, cellKernelMatrix_mulVec]
    have hempty : univ.filter (fun x ↦ layerCorner L k Ω x = c) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hx
      exact hc (hx ▸ layerCorner_layerCorner hL0 hΩ hblock x)
    rw [hempty, Finset.sum_empty]
  -- the test vector lives on `S`
  have hvS : ∀ b : (ι → ZMod n) × κ, b.1 ∉ S → v b = 0 := fun b hb ↦ by
    have h0 : (∑ c, (lam c : ℂ) • cellTest o L k Ω U c (WithLp.toLp 2 fun i ↦ F' (c, i)) b.1) =
        0 := Finset.sum_eq_zero fun c _ ↦ ?_
    · simp only [v, testVector, h0]
      rfl
    by_cases hc : layerCorner L k Ω c = c ∧ c ∈ S
    · have : cellProfile L k Ω c b.1 = 0 := by
        by_contra hne
        exact hb (hS _ ((layerCorner_eq_of_cellProfile_ne_zero hgeom' hc.1 hne) ▸ hc.2))
      simp [cellTest, this]
    · have hFz : euclideanField F c = 0 := by
        ext i
        simp [euclideanField, F, cornerExtend, hc]
      have : (WithLp.toLp 2 fun i ↦ F' (c, i) : EuclideanSpace ℂ κ) = 0 := by
        change euclideanField F' c = 0
        rw [hF'e, hFz, map_zero]
      simp [this, cellTest]
  set φ : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ := fun x ↦ v x.1
  have hext : Function.extend Subtype.val φ 0 = v := by
    funext b
    by_cases hb : b.1 ∈ S
    · exact (Subtype.val_injective.extend_apply φ 0 ⟨b, hb⟩)
    · rw [Function.extend_apply' _ _ _ fun ⟨x, hx⟩ ↦ hb (hx ▸ x.2), Pi.zero_apply, hvS b hb]
  -- the operator on `S`
  have hH : B.IsHermitian := (isHermitian_multiscaleOperator (U := U) (Q := Q) (a := a) (L := L)
    (k := k) (Ω := Ω)).submatrix Subtype.val
  have hΓ : ∀ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, 0 < γ / layerScale L k Ω x.1.1 ^ 2 :=
    fun x ↦ by have := layerScale_pos (k := k) (Ω := Ω) hL0 x.1.1; positivity
  have hlow : ∀ w, ∑ x, γ / layerScale L k Ω x.1.1 ^ 2 * ‖w x‖ ^ 2 ≤
      RCLike.re (star w ⬝ᵥ (B *ᵥ w)) :=
    Matrix.sum_mul_norm_sq_le_re_submatrix Subtype.val_injective
      (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperator_mulVec hL0 hΩ hblock ha.le hQ.cell)
  have hUnit : IsUnit B := Matrix.isUnit_of_sum_mul_norm_sq_le hΓ hlow
  have hpos : ∀ w, 0 ≤ RCLike.re (star w ⬝ᵥ (B *ᵥ w)) := fun w ↦
    (Finset.sum_nonneg fun x _ ↦ by have := hΓ x; positivity).trans (hlow w)
  rw [cornerGreen, star_dotProduct_mul_mul_conjTranspose_mulVec]
  refine le_trans ?_
    (Matrix.two_mul_re_sub_le_re_star_dotProduct_inv_mulVec hH hUnit hpos (Aᴴ *ᵥ f) φ)
  -- the pairing with the averages
  have hAφ : A *ᵥ φ = fun i ↦ (Q *ᵥ v) i.1 := by
    rw [show A = Q.submatrix Subtype.val Subtype.val from rfl,
      Matrix.submatrix_mulVec_eq_mulVec_extend Subtype.val_injective, hext]
  have hFi : ∀ i : CornerIndex L k Ω S κ, F i.1 = f i := fun i ↦ by
    simp [F, cornerExtend, i.2]
  have h1 : ∑ c, lam c * Sc c * (1 - δ) * ‖euclideanField F c‖ ^ 2 ≤
      RCLike.re (star (Aᴴ *ᵥ f) ⬝ᵥ φ) := by
    have he1 : RCLike.re (star (Aᴴ *ᵥ f) ⬝ᵥ φ) = RCLike.re (star F ⬝ᵥ (Q *ᵥ v)) := by
      rw [← star_dotProduct_conjTranspose_mulVec, conjTranspose_conjTranspose, hAφ]
      simp only [dotProduct, Pi.star_apply, map_sum]
      exact sum_cornerExtend S f (fun b z ↦ RCLike.re (star z * (Q *ᵥ v) b)) (fun b ↦ by simp)
    have hgroup : star F ⬝ᵥ (Q *ᵥ v) =
        ∑ z, inner ℂ (euclideanField F z) (euclideanField (Q *ᵥ v) z) := by
      simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, PiLp.inner_apply,
        euclideanField, RCLike.inner_apply, RCLike.star_def]
      refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [he1, hgroup, map_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    by_cases hc : layerCorner L k Ω c = c
    · have hsplit : euclideanField (Q *ᵥ v) c = ((lam c * Sc c : ℝ) : ℂ) • euclideanField F c +
          (euclideanField (Q *ᵥ v) c - ((lam c * Sc c : ℝ) : ℂ) • euclideanField F c) := by
        abel
      rw [hsplit, inner_add_right, map_add, inner_smul_right]
      have hb := hQv c hc
      have hcs := RCLike.abs_re_le_norm (inner ℂ (euclideanField F c)
        (euclideanField (Q *ᵥ v) c - ((lam c * Sc c : ℝ) : ℂ) • euclideanField F c))
      have hcs2 := norm_inner_le_norm (𝕜 := ℂ) (euclideanField F c)
        (euclideanField (Q *ᵥ v) c - ((lam c * Sc c : ℝ) : ℂ) • euclideanField F c)
      have hre : RCLike.re (((lam c * Sc c : ℝ) : ℂ) *
          inner ℂ (euclideanField F c) (euclideanField F c)) =
          lam c * Sc c * ‖euclideanField F c‖ ^ 2 := by
        rw [RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
          inner_self_eq_norm_sq]
      rw [hre]
      have hN : 0 ≤ ‖euclideanField F c‖ := norm_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hb hN, abs_le.1 hcs]
    · rw [hFc c hc, norm_zero]
      simp
  have h2 : RCLike.re (star φ ⬝ᵥ (B *ᵥ φ)) ≤
      2 * ∑ c, lam c ^ 2 * Eb c * ‖euclideanField F c‖ ^ 2 +
        ∑ c, Wt c * (lam c * Sc c) ^ 2 * (1 + δ) ^ 2 * ‖euclideanField F c‖ ^ 2 := by
    rw [show B = (multiscaleOperator L k Ω U Q a).submatrix Subtype.val Subtype.val from rfl,
      Matrix.star_dotProduct_submatrix_mulVec Subtype.val_injective, hext,
      re_star_dotProduct_multiscaleOperator_mulVec]
    refine add_le_add ?_ ?_
    · refine (covariantEnergy_testVector_le hgeom' ho ho' hε₀ hU lam hF').trans (le_of_eq ?_)
      congr 1
      rw [sum_mul_norm_sq_eq_sum_euclideanField (fun c ↦ lam c ^ 2 * (2 * Fintype.card ι *
        (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) * ((L ^ layer k Ω c : ℕ) : ℝ) ^ 3 *
        (((L ^ layer k Ω c : ℕ) : ℝ) ^ 5) ^ (Fintype.card ι - 1))) F']
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hF'norm]
    · rw [sum_mul_norm_sq_eq_sum_euclideanField (fun c ↦ cellWeight L k Ω a c) (Q *ᵥ v)]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      by_cases hc : layerCorner L k Ω c = c
      · have hb := hQv c hc
        have htri : ‖euclideanField (Q *ᵥ v) c‖ ≤
            lam c * Sc c * (1 + δ) * ‖euclideanField F c‖ := by
          calc ‖euclideanField (Q *ᵥ v) c‖
              ≤ ‖((lam c * Sc c : ℝ) : ℂ) • euclideanField F c‖ +
                ‖euclideanField (Q *ᵥ v) c - ((lam c * Sc c : ℝ) : ℂ) • euclideanField F c‖ :=
                norm_le_insert' _ _
            _ ≤ lam c * Sc c * ‖euclideanField F c‖ +
                lam c * Sc c * δ * ‖euclideanField F c‖ := by
                rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (mul_nonneg (hlam0 c) (hSc0 c))]
                exact add_le_add le_rfl hb
            _ = _ := by ring
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        calc cellWeight L k Ω a c * ‖euclideanField (Q *ᵥ v) c‖ ^ 2
            ≤ Wt c * (lam c * Sc c * (1 + δ) * ‖euclideanField F c‖) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (hWt0 c)
          _ = _ := by ring
      · rw [hQv0 c hc, hFc c hc]
        simp
  -- the coefficient on each cell
  have hcoef : ∀ c, layerCorner L k Ω c = c →
      (1 - 4 * δ - δ ^ 2) * (layerScale L k Ω c ^ (Fintype.card ι + 2) / (36 ^ Fintype.card ι *
        (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a))) ≤
      2 * lam c * Sc c * (1 - δ) - 2 * lam c ^ 2 * Eb c -
        Wt c * (lam c * Sc c) ^ 2 * (1 + δ) ^ 2 := fun c _ ↦ by
    have hlay : layerScale L k Ω c = ℓ c := by simp [layerScale, ℓ]
    have key := cornerCoeff_ge (hℓ1 c) m he ha
    have hold : layerScale L k Ω c ^ (Fintype.card ι + 2) / (36 ^ Fintype.card ι *
        (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a)) ≤
        2 * lam c * Sc c - 2 * lam c ^ 2 * Eb c - Wt c * (lam c * Sc c) ^ 2 := by
      simp only [lam, Sc, Eb, Wt, cellWeight, hlay, hm, Nat.add_sub_cancel] at key ⊢
      rw [show (4 : ℝ) * ((m + 1 : ℕ) : ℝ) * (6 + ((m + 1 : ℕ) : ℝ) ^ 2 * ε₀ ^ 2) = 2 * e by
        simp only [e, hm]; ring]
      convert key using 1
      ring_nf
    have hc1 : 0 ≤ 1 - 4 * δ - δ ^ 2 := by linarith
    have hdef := coeff_sub_defect_ge (hEb0 c) hδ (hD0 c)
    calc (1 - 4 * δ - δ ^ 2) * (layerScale L k Ω c ^ (Fintype.card ι + 2) /
          (36 ^ Fintype.card ι * (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a)))
        ≤ (1 - 4 * δ - δ ^ 2) * (2 * lam c * Sc c - 2 * lam c ^ 2 * Eb c -
            Wt c * (lam c * Sc c) ^ 2) := mul_le_mul_of_nonneg_left hold hc1
      _ ≤ _ := by
          simp only [lam] at hdef ⊢
          convert hdef using 1
  -- combining
  have hLHS := sum_cornerExtend S f (fun b z ↦ (1 - 4 * δ - δ ^ 2) * (layerScale L k Ω b.1 ^
    (Fintype.card ι + 2) / (36 ^ Fintype.card ι * (4 * Fintype.card ι *
      (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a))) * ‖z‖ ^ 2) (fun b ↦ by simp)
  rw [hLHS, sum_mul_norm_sq_eq_sum_euclideanField (fun c ↦ (1 - 4 * δ - δ ^ 2) *
    (layerScale L k Ω c ^ (Fintype.card ι + 2) / (36 ^ Fintype.card ι * (4 * Fintype.card ι *
      (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a)))) F]
  have hterm : ∀ c, (1 - 4 * δ - δ ^ 2) * (layerScale L k Ω c ^ (Fintype.card ι + 2) /
      (36 ^ Fintype.card ι * (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a))) *
        ‖euclideanField F c‖ ^ 2 ≤
      (2 * lam c * Sc c * (1 - δ) - 2 * lam c ^ 2 * Eb c -
        Wt c * (lam c * Sc c) ^ 2 * (1 + δ) ^ 2) * ‖euclideanField F c‖ ^ 2 := fun c ↦ by
    by_cases hc : layerCorner L k Ω c = c
    · exact mul_le_mul_of_nonneg_right (hcoef c hc) (sq_nonneg _)
    · simp [hFc c hc]
  have hsplit : ∑ c, (2 * lam c * Sc c * (1 - δ) - 2 * lam c ^ 2 * Eb c -
      Wt c * (lam c * Sc c) ^ 2 * (1 + δ) ^ 2) * ‖euclideanField F c‖ ^ 2 =
      2 * ∑ c, lam c * Sc c * (1 - δ) * ‖euclideanField F c‖ ^ 2 -
        (2 * ∑ c, lam c ^ 2 * Eb c * ‖euclideanField F c‖ ^ 2 +
          ∑ c, Wt c * (lam c * Sc c) ^ 2 * (1 + δ) ^ 2 * ‖euclideanField F c‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  calc _ ≤ ∑ c, (2 * lam c * Sc c * (1 - δ) - 2 * lam c ^ 2 * Eb c -
          Wt c * (lam c * Sc c) ^ 2 * (1 + δ) ^ 2) * ‖euclideanField F c‖ ^ 2 :=
        Finset.sum_le_sum fun c _ ↦ hterm c
    _ ≤ _ := by rw [hsplit]; linarith [h2, h1]

/-- **The lower bound of `Q' G' Q'*`** (the coarse half of T. Bałaban, CMP 96 (1984),
Proposition 2.3, and of CMP 99 (1985), 389, Theorem 3.2, in `L²`): for the covariant axial cell
sum with lower bound `γ > 0`, Dirichlet conditions outside a union `S` of cells, and plaquettes
of every cell within `ε₀ ℓ^{-2}` of `1`, `a > 0`,
`∑_i ℓ_i^{d+2} ‖f i‖² / (36^d (4 d (6 + d² ε₀²) + a)) ≤ Re ⟨f, Q' G' Q'* f⟩`. Proof: the variational
principle for `G'` with the test vector `∑_c λ_c χ_c T⁻¹ f_c` of quadratic profiles. -/
theorem sum_div_mul_norm_sq_le_re_cornerGreen [Nonempty ι] (hgeom : IsMultiscaleGeometry L k Ω)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U (layerCellSumMatrix o L k Ω U) a γ)
    (S : Finset (ι → ZMod n)) (hS : ∀ x, layerCorner L k Ω x ∈ S → x ∈ S)
    (f : CornerIndex L k Ω S κ → ℂ) :
    ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2) / (36 ^ Fintype.card ι *
        (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a)) * ‖f i‖ ^ 2 ≤
      RCLike.re (star f ⬝ᵥ
        (cornerGreen S L k Ω U (layerCellSumMatrix o L k Ω U) a *ᵥ f)) := by
  have h := sum_div_mul_norm_sq_le_re_cornerGreen_of_isAveragingKernel hgeom ho ho' hε₀ hU
    (isAveragingKernel_layerTransport (o := o) (L := L) (k := k) (Ω := Ω) (U := U)) le_rfl
    (by norm_num) ha hγ hQ S hS f
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) h
  ring

end CornerLower

/-! ### Decay of `(Q' G' Q'*)⁻¹` -/

section CornerDecay

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ} {o : List ι}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}

/-- The constant of the summation lemma over block labels (CMP 96 Lemma 2.1, (2.61)), as in
`sum_exp_neg_layerDist_layerCorner_le`. -/
noncomputable def layerSumConst (d L : ℕ) (a : ℝ) : ℝ :=
  Real.exp (a * d) * (3 ^ d * (L : ℝ) ^ (2 * d) * Real.exp a *
    ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-(a / 2) * m))

omit [DecidableEq κ] in
/-- Sums over the coarse indices of a nonnegative function of the corner. -/
theorem sum_cornerIndex_le (S : Finset (ι → ZMod n)) (g : (ι → ZMod n) → ℝ)
    (hg : ∀ y, 0 ≤ g y) :
    ∑ j : CornerIndex L k Ω S κ, g j.1.1 ≤
      Fintype.card κ * ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = y), g y := by
  calc ∑ j : CornerIndex L k Ω S κ, g j.1.1
      = ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × κ ↦ layerCorner L k Ω b.1 = b.1 ∧ b.1 ∈ S),
          g b.1 := (Finset.sum_subtype _ (fun b : (ι → ZMod n) × κ ↦ by simp)
            (fun b : (ι → ZMod n) × κ ↦ g b.1)).symm
    _ ≤ ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × κ ↦ layerCorner L k Ω b.1 = b.1), g b.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun b hb ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb.1)
          fun b _ _ ↦ hg b.1
    _ = Fintype.card κ * ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = y), g y := by
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs <;> simp

omit [DecidableEq κ] in
/-- **Sums over the coarse indices** of `exp (-a d(x, ·))` are at most `m` times the constant of
the summation lemma, uniformly in `n`, `k`, the domains and `S`. -/
theorem sum_cornerIndex_exp_le (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 2 * (ϱ - 1))
    (S : Finset (ι → ZMod n)) (x : ι → ZMod n) :
    ∑ j : CornerIndex L k Ω S κ, Real.exp (-(a * layerDist 𝕋 (L : ℝ) k Ω x j.1.1)) ≤
      Fintype.card κ * layerSumConst (Fintype.card ι) L a := by
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  refine (sum_cornerIndex_le S (fun y ↦ Real.exp (-(a * layerDist 𝕋 (L : ℝ) k Ω x y)))
    fun _ ↦ (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact sum_exp_neg_layerDist_layerCorner_le hL hLn hϱ hΩ hblock hsep ha hcond x

omit [DecidableEq κ] in
/-- **A corner carries at most `m` coarse indices**, one for each colour. -/
theorem card_filter_cornerIndex_val_fst_eq_le (S : Finset (ι → ZMod n)) (c : ι → ZMod n) :
    #(univ.filter fun i : CornerIndex L k Ω S κ ↦ i.1.1 = c) ≤ Fintype.card κ := by
  calc #(univ.filter fun i : CornerIndex L k Ω S κ ↦ i.1.1 = c) ≤ #(univ : Finset κ) :=
        card_le_card_of_injOn (fun i ↦ i.1.2) (fun _ _ ↦ mem_univ _) fun i hi j hj hij ↦ by
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
          exact Subtype.ext (Prod.ext (hi.trans hj.symm) hij)
    _ = Fintype.card κ := card_univ

omit [DecidableEq κ] in
/-- **A cell carries at most `m ℓ(c)^d` coloured sites of `S`**: the sites of `S` with a colour
in the cell of corner `c` number at most `m ℓ(c)^d` (`card_filter_layerCorner_eq`). -/
theorem card_filter_layerCorner_val_fst_eq_le (hgeom : IsMultiscaleGeometry L k Ω)
    (S : Finset (ι → ZMod n)) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) :
    (#(univ.filter fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
      layerCorner L k Ω x.1.1 = c) : ℝ) ≤ Fintype.card κ * layerScale L k Ω c ^ Fintype.card ι := by
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  have h1 : #(univ.filter fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
      layerCorner L k Ω x.1.1 = c) ≤
      #(univ.filter fun b : (ι → ZMod n) × κ ↦ layerCorner L k Ω b.1 = c) :=
    card_le_card_of_injOn Subtype.val (fun x hx ↦ by simpa using hx) Subtype.val_injective.injOn
  have h2 : (#(univ.filter fun b : (ι → ZMod n) × κ ↦ layerCorner L k Ω b.1 = c) : ℝ) =
      Fintype.card κ * layerScale L k Ω c ^ Fintype.card ι := by
    have e : (univ.filter fun b : (ι → ZMod n) × κ ↦ layerCorner L k Ω b.1 = c) =
        (univ.filter fun z ↦ layerCorner L k Ω z = c) ×ˢ (univ : Finset κ) := by
      ext b
      simp
    rw [e, card_product, Nat.cast_mul, card_filter_layerCorner_eq hL hLn hΩ hblock hc, card_univ]
    ring
  exact (Nat.cast_le.2 h1).trans h2.le

omit [DecidableEq κ] in
/-- **The columns of the averaging**: `‖Q'* y‖² ≤ m² ∑_i ℓ_i^d ‖y_i‖²` for an averaging reading
each cell only on its sites, with entries at most `1` (the counts
`card_filter_cornerIndex_val_fst_eq_le`, `card_filter_layerCorner_val_fst_eq_le`). -/
theorem sum_norm_averageOn_conjTranspose_mulVec_sq_le (hgeom : IsMultiscaleGeometry L k Ω)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    (S : Finset (ι → ZMod n)) (y : CornerIndex L k Ω S κ → ℂ) :
    ∑ x, ‖((averageOn S L k Ω Q)ᴴ *ᵥ y) x‖ ^ 2 ≤
      (Fintype.card κ : ℝ) ^ 2 * ∑ i, layerScale L k Ω i.1.1 ^ Fintype.card ι * ‖y i‖ ^ 2 := by
  set m := Fintype.card κ
  -- the coarse indices at a corner
  set T : (ι → ZMod n) → Finset (CornerIndex L k Ω S κ) := fun c ↦ univ.filter (·.1.1 = c)
  have hT : ∀ c, (#(T c) : ℝ) ≤ m := fun c ↦ by
    exact_mod_cast card_filter_cornerIndex_val_fst_eq_le S c
  have hpt : ∀ x : {x : (ι → ZMod n) × κ // x.1 ∈ S},
      ‖((averageOn S L k Ω Q)ᴴ *ᵥ y) x‖ ^ 2 ≤
        m * ∑ i ∈ T (layerCorner L k Ω x.1.1), ‖y i‖ ^ 2 := fun x ↦ by
    have h1 : ‖((averageOn S L k Ω Q)ᴴ *ᵥ y) x‖ ≤ ∑ i ∈ T (layerCorner L k Ω x.1.1), ‖y i‖ := by
      simp only [mulVec, dotProduct, conjTranspose_apply, averageOn, submatrix_apply]
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : CornerIndex L k Ω S κ ↦
        i.1.1 = layerCorner L k Ω x.1.1)]
      have h0 : ∑ i ∈ univ.filter (fun i : CornerIndex L k Ω S κ ↦
          ¬ i.1.1 = layerCorner L k Ω x.1.1), star (Q i.1 x.1) * y i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [Finset.mem_filter] at hi
          have : Q i.1 x.1 = 0 := by
            by_contra hne
            exact hi.2 (hsupp _ _ hne).symm
          simp [this]
      rw [h0, add_zero]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul, norm_star]
      exact mul_le_of_le_one_left (norm_nonneg _) (hent _ _)
    calc ‖((averageOn S L k Ω Q)ᴴ *ᵥ y) x‖ ^ 2
        ≤ (∑ i ∈ T (layerCorner L k Ω x.1.1), ‖y i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ #(T (layerCorner L k Ω x.1.1)) * ∑ i ∈ T (layerCorner L k Ω x.1.1), ‖y i‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ m * ∑ i ∈ T (layerCorner L k Ω x.1.1), ‖y i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hT _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc ∑ x, ‖((averageOn S L k Ω Q)ᴴ *ᵥ y) x‖ ^ 2
      ≤ ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S},
          m * ∑ i ∈ T (layerCorner L k Ω x.1.1), ‖y i‖ ^ 2 := Finset.sum_le_sum fun x _ ↦ hpt x
    _ = m * ∑ i : CornerIndex L k Ω S κ, (#(univ.filter fun x : {x : (ι → ZMod n) × κ //
          x.1 ∈ S} ↦ layerCorner L k Ω x.1.1 = i.1.1) : ℝ) * ‖y i‖ ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [T, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          Finset.filter_congr (fun x _ ↦ eq_comm)]
    _ ≤ m * ∑ i : CornerIndex L k Ω S κ, (m * layerScale L k Ω i.1.1 ^ Fintype.card ι) *
          ‖y i‖ ^ 2 := by
        gcongr with i
        exact card_filter_layerCorner_val_fst_eq_le hgeom S i.2.1
    _ = (m : ℝ) ^ 2 * ∑ i, layerScale L k Ω i.1.1 ^ Fintype.card ι * ‖y i‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

variable [LinearOrder ι]

omit [LinearOrder ι] in
/-- **The decay of `(Q' G' Q'*)⁻¹` for every averaging with a lower bound** (an ingredient of the
carrier's `L²` form of Theorem 3.2; the print's Theorem 3.2 is (3.48) for `(Q′G′²Q′*)⁻¹` (T.
Bałaban, CMP 99 (1985), 389); for the averaging `Q'` of (3.19)): for an averaging of the cells `Q`
(`IsCellAverage`) with `Q' G' Q'* ≥ c₀ μ²`, `μ_c = ℓ_c^{(d+2)/2}`, the entry constant `C` of
`norm_cornerGreen_apply_le`, `A = L^{d+2}`, `κ = (d + 2) log L / (ϱ - 1)` and
`S₀ = m layerSumConst d L (ε - κ - ε' - η)`: if `s = (ε' / η)² C A S₀ / c₀ < 1`, `f` is supported on
the corners in `F` and `ε' ρ_F ≥ D₀` on the support of `g`, then
`‖⟨g, (Q' G' Q'*)⁻¹ f⟩‖ ≤ (1 - s)⁻¹ e^{-D₀} ‖g‖_{(c₀ μ²)⁻¹} ‖f‖_{(c₀ μ²)⁻¹}`, uniformly in `n`, `k`,
the domains, `S` and the field. -/
theorem norm_star_dotProduct_inv_cornerGreen_mulVec_le_of_lower [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hQ : IsCellAverage L k Ω U Q a γ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (S : Finset (ι → ZMod n))
    (hlow : ∀ v : CornerIndex L k Ω S κ → ℂ,
      ∑ i, c₀ * layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2) * ‖v i‖ ^ 2 ≤
        RCLike.re (star v ⬝ᵥ (cornerGreen S L k Ω U Q a *ᵥ v)))
    {ε : ℝ} (hε : 0 ≤ ε) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ε' η : ℝ} (hε' : 0 ≤ ε') (hη : 0 < η)
    (ha' : 0 < ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η)
    (hcond : 2 * Fintype.card ι * Real.log L ≤
      (ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η) / 2 * (ϱ - 1))
    (hs' : (ε' / η) ^ 2 * ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * (Fintype.card κ / γ)) *
        (L : ℝ) ^ (Fintype.card ι + 2) * (Fintype.card κ * layerSumConst (Fintype.card ι) L
          (ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η)) /
        c₀ <
      1)
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {f g : CornerIndex L k Ω S κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → i.1.1 ∈ F) {D₀ : ℝ}
    (hg : ∀ i, g i ≠ 0 → D₀ ≤ ε' * infLayerDist L k Ω F hF i.1.1) :
    ‖star g ⬝ᵥ ((cornerGreen S L k Ω U Q a)⁻¹ *ᵥ f)‖ ≤
      (1 - (ε' / η) ^ 2 * ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * (Fintype.card κ / γ)) *
        (L : ℝ) ^ (Fintype.card ι + 2) * (Fintype.card κ * layerSumConst (Fintype.card ι) L
          (ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η)) /
        c₀)⁻¹ *
        Real.exp (-D₀) *
        (Real.sqrt (∑ i, ‖g i‖ ^ 2 / (c₀ *
              Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2)) ^ 2)) *
          Real.sqrt (∑ i, ‖f i‖ ^ 2 / (c₀ *
              Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2)) ^ 2))) := by
  have hL0 : 0 < L := hgeom.one_le
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  set K := cornerGreen S L k Ω U Q a
  set p := Fintype.card ι + 2
  set μ : CornerIndex L k Ω S κ → ℝ := fun i ↦ Real.sqrt (layerScale L k Ω i.1.1 ^ p)
  have hμ0 : ∀ i, 0 < μ i := fun i ↦ Real.sqrt_pos.2 (by
    have := layerScale_pos (k := k) (Ω := Ω) hL0 i.1.1; positivity)
  have hμsq : ∀ i, μ i ^ 2 = layerScale L k Ω i.1.1 ^ p := fun i ↦
    Real.sq_sqrt (by have := layerScale_pos (k := k) (Ω := Ω) hL0 i.1.1; positivity)
  -- Hermitian
  have hB : (multiscaleOperatorOn S L k Ω U Q a).IsHermitian :=
    (isHermitian_multiscaleOperator (U := U) (Q := Q) (a := a) (L := L) (k := k)
      (Ω := Ω)).submatrix Subtype.val
  have hH : K.IsHermitian := isHermitian_mul_mul_conjTranspose _ hB.inv
  -- the lower bound
  have hK : ∀ v, ∑ i, c₀ * μ i ^ 2 * ‖v i‖ ^ 2 ≤ RCLike.re (star v ⬝ᵥ (K *ᵥ v)) := fun v ↦ by
    refine le_trans (le_of_eq ?_) (hlow v)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hμsq]
  -- the entries
  set C := (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
    Real.exp (4 * Fintype.card ι * ε) * (Fintype.card κ / γ)
  have hC : 0 ≤ C := by
    have : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε := by linarith
    positivity
  have hent : ∀ i j, ‖K i j‖ ≤
      C * μ i * μ j * Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)) := fun i j ↦
    norm_cornerGreen_apply_le hgeom ha.le hγ hQ S hε hs i j
  -- the scales
  set θ := Real.log L / (ϱ - 1)
  have hθ : 0 ≤ θ := div_nonneg (Real.log_nonneg hLR) (by linarith)
  have hδ : ∀ i j : CornerIndex L k Ω S κ, 0 ≤ layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1 :=
    fun i j ↦ layerDist_nonneg (Nat.cast_nonneg L) _ _
  have hμ : ∀ i j, μ j ≤ (L : ℝ) ^ p * μ i *
      Real.exp (((Fintype.card ι : ℝ) + 2) * θ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1) :=
    fun i j ↦ by
      set t := layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1
      have ht := hδ i j
      have hsc := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep i.1.1 j.1.1
      have hℓi := layerScale_pos (k := k) (Ω := Ω) hL0 i.1.1
      have hℓj := layerScale_pos (k := k) (Ω := Ω) hL0 j.1.1
      have hpe : ((p : ℕ) : ℝ) = (Fintype.card ι : ℝ) + 2 := by simp [p]
      have h1 : layerScale L k Ω j.1.1 ^ p ≤
          ((L : ℝ) ^ p * μ i * Real.exp (((Fintype.card ι : ℝ) + 2) * θ * t)) ^ 2 := by
        have e1 : ((L : ℝ) ^ p * μ i * Real.exp (((Fintype.card ι : ℝ) + 2) * θ * t)) ^ 2 =
            (L : ℝ) ^ p * (L : ℝ) ^ p * layerScale L k Ω i.1.1 ^ p *
              (Real.exp (θ * t) ^ p * Real.exp (θ * t) ^ p) := by
          rw [mul_pow, mul_pow, hμsq, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
            hpe]
          push_cast
          ring_nf
        rw [e1]
        calc layerScale L k Ω j.1.1 ^ p
            ≤ ((L : ℝ) * layerScale L k Ω i.1.1 * Real.exp (θ * t)) ^ p :=
              pow_le_pow_left₀ hℓj.le hsc p
          _ = (L : ℝ) ^ p * layerScale L k Ω i.1.1 ^ p * Real.exp (θ * t) ^ p := by
              rw [mul_pow, mul_pow]
          _ ≤ (L : ℝ) ^ p * (L : ℝ) ^ p * layerScale L k Ω i.1.1 ^ p *
                (Real.exp (θ * t) ^ p * Real.exp (θ * t) ^ p) := by
              have hLp : 1 ≤ (L : ℝ) ^ p := one_le_pow₀ hLR
              have hEp : 1 ≤ Real.exp (θ * t) ^ p :=
                one_le_pow₀ (Real.one_le_exp (mul_nonneg hθ ht))
              have : 0 ≤ (L : ℝ) ^ p * layerScale L k Ω i.1.1 ^ p * Real.exp (θ * t) ^ p := by
                positivity
              nlinarith [mul_le_mul_of_nonneg_left hLp this, mul_le_mul_of_nonneg_left hEp this]
      calc μ j = Real.sqrt (layerScale L k Ω j.1.1 ^ p) := rfl
        _ ≤ Real.sqrt (((L : ℝ) ^ p * μ i * Real.exp (((Fintype.card ι : ℝ) + 2) * θ * t)) ^ 2) :=
            Real.sqrt_le_sqrt h1
        _ = _ := Real.sqrt_sq (by have := hμ0 i; positivity)
  -- the weights
  set w : CornerIndex L k Ω S κ → ℝ := fun i ↦ ε' * infLayerDist L k Ω F hF i.1.1
  have hw : ∀ i j, |w i - w j| ≤ ε' * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1 := fun i j ↦ by
    simp only [w]
    rw [← mul_sub, abs_mul, abs_of_nonneg hε']
    exact mul_le_mul_of_nonneg_left (abs_infLayerDist_sub_infLayerDist_le hF _ _) hε'
  have hsum : ∀ i : CornerIndex L k Ω S κ, ∑ j : CornerIndex L k Ω S κ, Real.exp (-((ε -
      ((Fintype.card ι : ℝ) + 2) * θ - ε' - η) * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)) ≤
      Fintype.card κ * layerSumConst (Fintype.card ι) L
        (ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η) := fun i ↦
    sum_cornerIndex_exp_le hgeom hϱ hsep ha' hcond S i.1.1
  exact Matrix.norm_star_dotProduct_inv_mulVec_le_of_decay hH hμ0 hc₀ hK hδ hC hη
    hent hμ hw hsum hs' (fun z hz ↦ by simp only [w, infLayerDist_eq_zero hF (hf z hz), mul_zero])
    hg

/-- `X E ((√c s)⁻¹ (√c t)⁻¹) = X E / (c s t)`. -/
theorem real_mul_inv_sqrt_mul (X E : ℝ) {c s t : ℝ} (hc : 0 < c) (hs : 0 < s) (ht : 0 < t) :
    X * E * ((Real.sqrt c * s)⁻¹ * (Real.sqrt c * t)⁻¹) = X * E / (c * s * t) := by
  have hsc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  field_simp
  rw [hsc]

omit [LinearOrder ι] in
/-- **The entries of `(Q' G' Q'*)⁻¹`**: under the hypotheses of
`norm_star_dotProduct_inv_cornerGreen_mulVec_le_of_lower`,
`‖(Q' G' Q'*)⁻¹_{ij}‖ ≤ (1 - s)⁻¹ e^{-ε' d(i, j)} / (c₀ μ_i μ_j)`. -/
theorem norm_inv_cornerGreen_apply_le_of_lower [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hQ : IsCellAverage L k Ω U Q a γ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (S : Finset (ι → ZMod n))
    (hlow : ∀ v : CornerIndex L k Ω S κ → ℂ,
      ∑ i, c₀ * layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2) * ‖v i‖ ^ 2 ≤
        RCLike.re (star v ⬝ᵥ (cornerGreen S L k Ω U Q a *ᵥ v)))
    {ε : ℝ} (hε : 0 ≤ ε) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ε' η : ℝ} (hε' : 0 ≤ ε') (hη : 0 < η)
    (ha' : 0 < ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η)
    (hcond : 2 * Fintype.card ι * Real.log L ≤
      (ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η) / 2 * (ϱ - 1))
    (hs' : (ε' / η) ^ 2 * ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * (Fintype.card κ / γ)) *
        (L : ℝ) ^ (Fintype.card ι + 2) * (Fintype.card κ * layerSumConst (Fintype.card ι) L
          (ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η)) /
        c₀ <
      1)
    (i j : CornerIndex L k Ω S κ) :
    ‖(cornerGreen S L k Ω U Q a)⁻¹ i j‖ ≤
      (1 - (ε' / η) ^ 2 * ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * (Fintype.card κ / γ)) *
        (L : ℝ) ^ (Fintype.card ι + 2) * (Fintype.card κ * layerSumConst (Fintype.card ι) L
          (ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η)) /
        c₀)⁻¹ *
        Real.exp (-(ε' * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)) /
        (c₀ *
          Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2)) *
          Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 2))) := by
  have hL0 : 0 < L := hgeom.one_le
  have hF : ({j.1.1} : Finset (ι → ZMod n)).Nonempty := Finset.singleton_nonempty _
  have hD : infLayerDist L k Ω {j.1.1} hF i.1.1 = layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1 := by
    simp only [infLayerDist, Finset.inf'_singleton]
    exact layerDist_comm (Nat.cast_nonneg L) _ _
  have h := norm_star_dotProduct_inv_cornerGreen_mulVec_le_of_lower hgeom ha hγ hQ hc₀ S hlow
    hε hs
    hϱ hsep hε' hη ha' hcond hs' hF (f := Pi.single j 1) (g := Pi.single i 1)
    (D₀ := ε' * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)
    (fun z hz ↦ by
      have : z = j := by by_contra h; exact hz (by simp [h])
      simp [this])
    (fun z hz ↦ by
      have : z = i := by by_contra h; exact hz (by simp [h])
      rw [this, hD])
  have hl : star (Pi.single i (1 : ℂ)) ⬝ᵥ
      ((cornerGreen S L k Ω U Q a)⁻¹ *ᵥ Pi.single j 1) =
      (cornerGreen S L k Ω U Q a)⁻¹ i j := by
    simp [dotProduct, Pi.single_apply]
  have hsum : ∀ b : CornerIndex L k Ω S κ, ∑ z, ‖(Pi.single b (1 : ℂ) : _ → ℂ) z‖ ^ 2 /
      (c₀ * Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 2)) ^ 2) =
      (c₀ * Real.sqrt (layerScale L k Ω b.1.1 ^ (Fintype.card ι + 2)) ^ 2)⁻¹ := fun b ↦ by
    rw [Finset.sum_eq_single b (fun z _ hz ↦ by simp [hz]) (by simp)]
    simp
  rw [hl, hsum, hsum] at h
  refine h.trans (le_of_eq ?_)
  have hi : 0 < Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2)) :=
    Real.sqrt_pos.2 (by have := layerScale_pos (k := k) (Ω := Ω) hL0 i.1.1; positivity)
  have hj : 0 < Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 2)) :=
    Real.sqrt_pos.2 (by have := layerScale_pos (k := k) (Ω := Ω) hL0 j.1.1; positivity)
  rw [Real.sqrt_inv, Real.sqrt_inv, Real.sqrt_mul hc₀.le, Real.sqrt_mul hc₀.le,
    Real.sqrt_sq hi.le, Real.sqrt_sq hj.le]
  exact real_mul_inv_sqrt_mul _ _ hc₀ hi hj

/-- **The decay of `(Q' G' Q'*)⁻¹`** (the `Q' G' Q'*` form of T. Bałaban, CMP 96 (1984),
Proposition 2.3, and CMP 99 (1985), 389, Theorem 3.2, in `L²`, for the covariant axial cell sum
with Dirichlet conditions outside a union `S` of cells). With `μ_c = ℓ_c^{(d+2)/2}`,
`c₀ = (36^d (4 d (6 + d² ε₀²) + a))⁻¹` (the lower bound `Q' G' Q'* ≥ c₀ μ²`), the entry constant
`C` of `norm_cornerGreen_apply_le`, `A = L^{d+2}`, `κ = (d + 2) log L / (ϱ - 1)` and the summation
constant `S₀ = m layerSumConst d L (ε - κ - ε' - η)`: if `s = (ε' / η)² C A S₀ / c₀ < 1`, `f` is
supported on the corners in `F` and `ε' ρ_F ≥ D₀` on the support of `g`, then
`‖⟨g, (Q' G' Q'*)⁻¹ f⟩‖ ≤ (1 - s)⁻¹ e^{-D₀} ‖g‖_{(c₀ μ²)⁻¹} ‖f‖_{(c₀ μ²)⁻¹}`, uniformly in `n`,
`k`, the domains, `S` and the field. -/
theorem norm_star_dotProduct_inv_cornerGreen_mulVec_le [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U (layerCellSumMatrix o L k Ω U) a γ)
    (S : Finset (ι → ZMod n)) (hS : ∀ x, layerCorner L k Ω x ∈ S → x ∈ S)
    {ε : ℝ} (hε : 0 ≤ ε) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ε' η : ℝ} (hε' : 0 ≤ ε') (hη : 0 < η)
    (ha' : 0 < ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η)
    (hcond : 2 * Fintype.card ι * Real.log L ≤
      (ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η) / 2 * (ϱ - 1))
    (hs' : (ε' / η) ^ 2 * ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * (Fintype.card κ / γ)) *
        (L : ℝ) ^ (Fintype.card ι + 2) * (Fintype.card κ * layerSumConst (Fintype.card ι) L
          (ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η)) /
        (36 ^ Fintype.card ι * (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a))⁻¹ <
      1)
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {f g : CornerIndex L k Ω S κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → i.1.1 ∈ F) {D₀ : ℝ}
    (hg : ∀ i, g i ≠ 0 → D₀ ≤ ε' * infLayerDist L k Ω F hF i.1.1) :
    ‖star g ⬝ᵥ ((cornerGreen S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *ᵥ f)‖ ≤
      (1 - (ε' / η) ^ 2 * ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * (Fintype.card κ / γ)) *
        (L : ℝ) ^ (Fintype.card ι + 2) * (Fintype.card κ * layerSumConst (Fintype.card ι) L
          (ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η)) /
        (36 ^ Fintype.card ι * (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a))⁻¹)⁻¹ *
        Real.exp (-D₀) *
        (Real.sqrt (∑ i, ‖g i‖ ^ 2 / ((36 ^ Fintype.card ι *
            (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a))⁻¹ *
              Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2)) ^ 2)) *
          Real.sqrt (∑ i, ‖f i‖ ^ 2 / ((36 ^ Fintype.card ι *
            (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a))⁻¹ *
              Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2)) ^ 2))) := by
  exact norm_star_dotProduct_inv_cornerGreen_mulVec_le_of_lower hgeom ha hγ hQ
    (c₀ := (36 ^ Fintype.card ι * (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a))⁻¹)
    (by positivity) S
    (fun v ↦ le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by ring))
      (sum_div_mul_norm_sq_le_re_cornerGreen hgeom ho ho' hε₀ hU ha hγ hQ S hS v))
    hε hs hϱ hsep hε' hη ha' hcond hs' hF hf hg

/-- **The entries of `(Q' G' Q'*)⁻¹`**: under the hypotheses of
`norm_star_dotProduct_inv_cornerGreen_mulVec_le`,
`‖(Q' G' Q'*)⁻¹_{ij}‖ ≤ (1 - s)⁻¹ e^{-ε' d(i, j)} / (c₀ μ_i μ_j)`. -/
theorem norm_inv_cornerGreen_apply_le [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U (layerCellSumMatrix o L k Ω U) a γ)
    (S : Finset (ι → ZMod n)) (hS : ∀ x, layerCorner L k Ω x ∈ S → x ∈ S)
    {ε : ℝ} (hε : 0 ≤ ε) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ε' η : ℝ} (hε' : 0 ≤ ε') (hη : 0 < η)
    (ha' : 0 < ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η)
    (hcond : 2 * Fintype.card ι * Real.log L ≤
      (ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η) / 2 * (ϱ - 1))
    (hs' : (ε' / η) ^ 2 * ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * (Fintype.card κ / γ)) *
        (L : ℝ) ^ (Fintype.card ι + 2) * (Fintype.card κ * layerSumConst (Fintype.card ι) L
          (ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η)) /
        (36 ^ Fintype.card ι * (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a))⁻¹ <
      1)
    (i j : CornerIndex L k Ω S κ) :
    ‖(cornerGreen S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ i j‖ ≤
      (1 - (ε' / η) ^ 2 * ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * (Fintype.card κ / γ)) *
        (L : ℝ) ^ (Fintype.card ι + 2) * (Fintype.card κ * layerSumConst (Fintype.card ι) L
          (ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η)) /
        (36 ^ Fintype.card ι * (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a))⁻¹)⁻¹ *
        Real.exp (-(ε' * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)) /
        ((36 ^ Fintype.card ι * (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a))⁻¹ *
          Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2)) *
          Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 2))) := by
  exact norm_inv_cornerGreen_apply_le_of_lower hgeom ha hγ hQ
    (c₀ := (36 ^ Fintype.card ι * (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a))⁻¹)
    (by positivity) S
    (fun v ↦ le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by ring))
      (sum_div_mul_norm_sq_le_re_cornerGreen hgeom ho ho' hε₀ hU ha hγ hQ S hS v))
    hε hs hϱ hsep hε' hη ha' hcond hs' i j

omit [LinearOrder ι] in
/-- **The lower bound of `Q' G'² Q'*` from the decay of `(Q' G' Q'*)⁻¹`**: if the entries of
`(Q' G' Q'*)⁻¹` are at most `M e^{-ε' d} / (c₀ μ_i μ_j)`, `μ = ℓ^{(d+2)/2}`, then
`∑ ℓ_i^{d+4} ‖f_i‖² ≤ (R m)² Re ⟨f, Q' G'² Q'* f⟩`, `R = M L c₀⁻¹ m layerSumConst d L (ε' - θ)`,
`θ = log L / (ϱ - 1)`. Proof: `‖Q'* y‖² ≤ m² ∑ ℓ^d ‖y‖²` gives
`∑ ℓ^{-d} ‖(Q' G' Q'* f)_i‖² ≤ m² Re ⟨f, Q' G'² Q'* f⟩`, and the Schur test for
`ℓ^{(d+4)/2} (Q' G' Q'*)⁻¹ ℓ^{d/2}`, whose entries are at most `M L c₀⁻¹ e^{-(ε' - θ) d}`. -/
theorem sum_mul_norm_sq_le_re_cornerGreenSq (hgeom : IsMultiscaleGeometry L k Ω)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    {a : ℝ} (S : Finset (ι → ZMod n)) (hK1 : IsUnit (cornerGreen S L k Ω U Q a))
    {M c₀ ε' : ℝ} (hM : 0 ≤ M) (hc₀ : 0 < c₀)
    (hinv : ∀ i j, ‖(cornerGreen S L k Ω U Q a)⁻¹ i j‖ ≤
      M * Real.exp (-(ε' * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)) /
        (c₀ * Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2)) *
          Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 2))))
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (hrate : 0 < ε' - Real.log L / (ϱ - 1))
    (hcond : 2 * Fintype.card ι * Real.log L ≤ (ε' - Real.log L / (ϱ - 1)) / 2 * (ϱ - 1))
    (f : CornerIndex L k Ω S κ → ℂ) :
    ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) * ‖f i‖ ^ 2 ≤
      (M * L / c₀ * (Fintype.card κ * layerSumConst (Fintype.card ι) L
        (ε' - Real.log L / (ϱ - 1)))) ^ 2 * ((Fintype.card κ : ℝ) ^ 2 *
          RCLike.re (star f ⬝ᵥ (cornerGreenSq S L k Ω U Q a *ᵥ f))) := by
  have hL0 : 0 < L := hgeom.one_le
  set θ := Real.log L / (ϱ - 1)
  set ℓ : CornerIndex L k Ω S κ → ℝ := fun i ↦ layerScale L k Ω i.1.1
  have hℓ : ∀ i, 0 < ℓ i := fun i ↦ layerScale_pos hL0 _
  set dist : CornerIndex L k Ω S κ → CornerIndex L k Ω S κ → ℝ :=
    fun i j ↦ layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1
  have hdist : ∀ i j, dist i j = dist j i := fun i j ↦
    layerDist_comm (Nat.cast_nonneg L) _ _
  set R := M * L / c₀ * (Fintype.card κ * layerSumConst (Fintype.card ι) L (ε' - θ))
  set Z : CornerIndex L k Ω S κ → CornerIndex L k Ω S κ → ℝ :=
    fun i j ↦ M * L / c₀ * Real.exp (-((ε' - θ) * dist i j))
  -- the entries of the weighted inverse
  have hZ : ∀ i j, Real.sqrt (ℓ i ^ (Fintype.card ι + 4)) * ‖(cornerGreen S L k Ω U Q a)⁻¹ i j‖ *
      Real.sqrt (ℓ j ^ Fintype.card ι) ≤ Z i j := fun i j ↦ by
    have hi := hℓ i
    have hj := hℓ j
    have hsq4 : Real.sqrt (ℓ i ^ (Fintype.card ι + 4)) =
        ℓ i * Real.sqrt (ℓ i ^ (Fintype.card ι + 2)) := by
      rw [show ℓ i ^ (Fintype.card ι + 4) = ℓ i ^ 2 * ℓ i ^ (Fintype.card ι + 2) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hi.le]
    have hsq2 : Real.sqrt (ℓ j ^ (Fintype.card ι + 2)) =
        ℓ j * Real.sqrt (ℓ j ^ Fintype.card ι) := by
      rw [show ℓ j ^ (Fintype.card ι + 2) = ℓ j ^ 2 * ℓ j ^ Fintype.card ι by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hj.le]
    have hsi : 0 < Real.sqrt (ℓ i ^ (Fintype.card ι + 2)) := Real.sqrt_pos.2 (by positivity)
    have hsj : 0 < Real.sqrt (ℓ j ^ Fintype.card ι) := Real.sqrt_pos.2 (by positivity)
    have hratio : ℓ i ≤ L * ℓ j * Real.exp (θ * dist i j) := by
      have := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep j.1.1 i.1.1
      rw [hdist i j]
      exact this
    have hinvij := hinv i j
    rw [hsq2] at hinvij
    calc Real.sqrt (ℓ i ^ (Fintype.card ι + 4)) * ‖(cornerGreen S L k Ω U Q a)⁻¹ i j‖ *
          Real.sqrt (ℓ j ^ Fintype.card ι)
        ≤ ℓ i * Real.sqrt (ℓ i ^ (Fintype.card ι + 2)) *
            (M * Real.exp (-(ε' * dist i j)) / (c₀ * Real.sqrt (ℓ i ^ (Fintype.card ι + 2)) *
              (ℓ j * Real.sqrt (ℓ j ^ Fintype.card ι)))) * Real.sqrt (ℓ j ^ Fintype.card ι) := by
          rw [hsq4]
          gcongr
      _ = M / c₀ * Real.exp (-(ε' * dist i j)) * (ℓ i / ℓ j) := by
          field_simp
      _ ≤ M / c₀ * Real.exp (-(ε' * dist i j)) * (L * Real.exp (θ * dist i j)) := by
          gcongr
          rw [div_le_iff₀ hj]
          linarith
      _ = Z i j := by
          simp only [Z]
          rw [show -((ε' - θ) * dist i j) = -(ε' * dist i j) + θ * dist i j by ring, Real.exp_add]
          ring
  have hR0 : 0 ≤ R := by
    have : 0 ≤ layerSumConst (Fintype.card ι) L (ε' - θ) := by
      unfold layerSumConst
      have : 0 ≤ ∑' m : ℕ, (m : ℝ) ^ Fintype.card ι * Real.exp (-((ε' - θ) / 2) * m) :=
        tsum_nonneg fun m ↦ by positivity
      positivity
    positivity
  have hrow : ∀ i, ∑ j, Z i j ≤ R := fun i ↦ by
    simp only [Z, R]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_cornerIndex_exp_le hgeom hϱ hsep hrate hcond S i.1.1)
      (by positivity)
  have hcol : ∀ j, ∑ i, Z i j ≤ R := fun j ↦ by
    simp only [Z, R]
    rw [← Finset.mul_sum]
    simp only [hdist _ j]
    exact mul_le_mul_of_nonneg_left (sum_cornerIndex_exp_le hgeom hϱ hsep hrate hcond S j.1.1)
      (by positivity)
  have hS := Matrix.sum_mul_norm_sq_le_of_inv_apply_le hK1
    (fun i ↦ Real.sqrt_pos.2 (by have := hℓ i; positivity))
    (fun j ↦ Real.sqrt_pos.2 (by have := hℓ j; positivity)) hZ hR0 hrow hcol f
  -- `Q' G'² Q'*` dominates
  have hB : (multiscaleOperatorOn S L k Ω U Q a).IsHermitian :=
    (isHermitian_multiscaleOperator (U := U) (Q := Q) (a := a) (L := L) (k := k)
      (Ω := Ω)).submatrix Subtype.val
  have hdom := Matrix.sum_inv_mul_norm_sq_le_re_mul_mul_mul_conjTranspose (A := averageOn S L k Ω Q)
    hB.inv (ν := fun i ↦ ℓ i ^ Fintype.card ι) (fun i ↦ by have := hℓ i; positivity)
    (sq_nonneg (Fintype.card κ : ℝ))
    (fun y ↦ sum_norm_averageOn_conjTranspose_mulVec_sq_le hgeom hsupp hent S y) f
  have e1 : ∀ i, Real.sqrt (ℓ i ^ (Fintype.card ι + 4)) ^ 2 = ℓ i ^ (Fintype.card ι + 4) :=
    fun i ↦ Real.sq_sqrt (by have := hℓ i; positivity)
  have e2 : ∀ j, (Real.sqrt (ℓ j ^ Fintype.card ι) ^ 2)⁻¹ = (ℓ j ^ Fintype.card ι)⁻¹ :=
    fun j ↦ by rw [Real.sq_sqrt (by have := hℓ j; positivity)]
  simp only [e1, e2] at hS
  calc ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) * ‖f i‖ ^ 2
      ≤ R ^ 2 * ∑ j, (ℓ j ^ Fintype.card ι)⁻¹ *
          ‖(cornerGreen S L k Ω U Q a *ᵥ f) j‖ ^ 2 := hS
    _ ≤ R ^ 2 * ((Fintype.card κ : ℝ) ^ 2 *
          RCLike.re (star f ⬝ᵥ (cornerGreenSq S L k Ω U Q a *ᵥ f))) :=
        mul_le_mul_of_nonneg_left hdom (sq_nonneg R)

end CornerDecay

/-! ### The entries of `Q' G'² Q'*` -/

section SquareEntries

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

/-- An entry of `A G² Aᴴ`, `G` Hermitian, is the pairing of `G Aᴴ e_i` and `G Aᴴ e_j`. -/
theorem mul_mul_mul_conjTranspose_apply {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (A : Matrix α β ℂ) {G : Matrix β β ℂ} (hG : G.IsHermitian) (i j : α) :
    (A * G * G * Aᴴ) i j =
      star (G *ᵥ (Aᴴ *ᵥ Pi.single i 1)) ⬝ᵥ (G *ᵥ (Aᴴ *ᵥ Pi.single j 1)) := by
  rw [show A * G * G * Aᴴ = A * (G * G) * Aᴴ by simp only [Matrix.mul_assoc],
    mul_mul_conjTranspose_apply, ← mulVec_mulVec]
  have := star_dotProduct_conjTranspose_mulVec G (Aᴴ *ᵥ Pi.single i 1)
    (G *ᵥ (Aᴴ *ᵥ Pi.single j 1))
  rwa [hG.eq] at this

/-- The column of a corner is supported on its cell. -/
theorem layerCorner_eq_of_averageOn_col_ne_zero
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) {S : Finset (ι → ZMod n)}
    (b : CornerIndex L k Ω S κ) (x : {x : (ι → ZMod n) × κ // x.1 ∈ S})
    (hx : ((averageOn S L k Ω Q)ᴴ *ᵥ Pi.single b 1) x ≠ 0) : layerCorner L k Ω x.1.1 = b.1.1 := by
  rw [mulVec_single_one, col_apply, conjTranspose_apply] at hx
  simp only [averageOn, submatrix_apply, ne_eq, star_eq_zero] at hx
  exact hsupp _ _ hx

/-- **The local size of `G' Q'* e_i` on a cell**: on the cell of a corner `c`,
`(∑_{cell c} ‖G' Q'* e_i‖²)^{1/2} ≤ M e^{4 d ε} √m γ⁻¹ ℓ_c ℓ_i^{(d+2)/2} e^{-ε d(c, i)}`,
`M = (1 - s)⁻¹`, for every averaging of the cells with lower bound `γ`. -/
theorem sqrt_sum_cell_norm_inv_mulVec_col_sq_le (hgeom : IsMultiscaleGeometry L k Ω)
    (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ) (hQ : IsCellAverage L k Ω U Q a γ)
    (S : Finset (ι → ZMod n)) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    (i : CornerIndex L k Ω S κ) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) :
    Real.sqrt (∑ x ∈ univ.filter (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
        layerCorner L k Ω x.1.1 = c),
        ‖((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          ((averageOn S L k Ω Q)ᴴ *ᵥ Pi.single i 1)) x‖ ^ 2) ≤
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * Real.sqrt (Fintype.card κ) / γ *
        layerScale L k Ω c * Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2)) *
        Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω c i.1.1)) := by
  have hL0 : 0 < L := hgeom.one_le
  set u := (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ ((averageOn S L k Ω Q)ᴴ *ᵥ Pi.single i 1)
  set cell := univ.filter (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
    layerCorner L k Ω x.1.1 = c)
  set N2 := ∑ x ∈ cell, ‖u x‖ ^ 2
  have hN0 : 0 ≤ N2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set g : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ := fun x ↦ if x ∈ cell then u x else 0
  set F := univ.filter fun z ↦ layerCorner L k Ω z = i.1.1
  have hF : F.Nonempty := ⟨i.1.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2.1⟩⟩
  have hf : ∀ x, ((averageOn S L k Ω Q)ᴴ *ᵥ Pi.single i 1) x ≠ 0 → x.1.1 ∈ F := fun x hx ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ _, layerCorner_eq_of_averageOn_col_ne_zero hQ.supp i x hx⟩
  have hg : ∀ x, g x ≠ 0 → ε * (layerDist 𝕋 (L : ℝ) k Ω c i.1.1 - 4 * Fintype.card ι) ≤
      ε * infLayerDist L k Ω F hF x.1.1 := fun x hx ↦ by
    have hxc : x ∈ cell := by
      by_contra h
      exact hx (by simp [g, h])
    exact mul_le_mul_of_nonneg_left (sub_le_infLayerDist hgeom hc i.2.1
      (Finset.mem_filter.1 hxc).2 hF) hε
  have hdec := norm_star_dotProduct_inv_multiscaleOperatorOn_mulVec_le hgeom ha hγ hQ S hF hε hs
    hf hg
  -- the pairing is the local norm
  have hpair : star g ⬝ᵥ u = (N2 : ℂ) := by
    simp only [g, dotProduct, Pi.star_apply, apply_ite star, star_zero, ite_mul, zero_mul, N2]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [RCLike.star_def, RCLike.conj_mul]
    rfl
  have hgnorm : ∑ x, ‖g x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2) =
      layerScale L k Ω c ^ 2 / γ * N2 := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ cell)]
    have h0 : ∑ x ∈ univ.filter (· ∉ cell), ‖g x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [Finset.mem_filter] at hx
        simp [g, hx.2]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxc := (Finset.mem_filter.1 hx).2
    have hlay : layerScale L k Ω x.1.1 = layerScale L k Ω c := by
      simp only [layerScale, ← hxc, layer_layerCorner hL0 hgeom.nested hgeom.block]
    simp only [g, hx, ↓reduceIte, hlay]
    field_simp
  rw [hpair, hgnorm, Complex.norm_real, Real.norm_of_nonneg hN0] at hdec
  have hcol := sum_norm_averageOn_col_sq_div_le hgeom hγ hQ.supp hQ.norm_apply_le S i
  have hℓc := layerScale_pos (k := k) (Ω := Ω) hL0 c
  set Ms := (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹
  have hMs : 0 ≤ Ms := inv_nonneg.2 (by linarith)
  set E := Real.exp (-(ε * (layerDist 𝕋 (L : ℝ) k Ω c i.1.1 - 4 * Fintype.card ι)))
  have hE : E = Real.exp (4 * Fintype.card ι * ε) *
      Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω c i.1.1)) := by
    simp only [E]
    rw [← Real.exp_add]
    ring_nf
  set Y := Real.sqrt (Fintype.card κ) / Real.sqrt γ *
    Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2))
  have hY : Real.sqrt (∑ x, ‖((averageOn S L k Ω Q)ᴴ *ᵥ Pi.single i 1) x‖ ^ 2 /
      (γ / layerScale L k Ω x.1.1 ^ 2)) ≤ Y := by
    refine (Real.sqrt_le_sqrt hcol).trans (le_of_eq ?_)
    rw [show (Fintype.card κ : ℝ) * layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2) / γ =
        Fintype.card κ / γ * layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_div' _ hγ.le]
  have hsq : Real.sqrt (layerScale L k Ω c ^ 2 / γ * N2) =
      layerScale L k Ω c / Real.sqrt γ * Real.sqrt N2 := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div' _ hγ.le, Real.sqrt_sq hℓc.le]
  rw [hsq] at hdec
  -- solve `N2 ≤ Ms E (ℓ_c / √γ) √N2 Y`
  have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  have key : N2 ≤ Ms * E * (layerScale L k Ω c / Real.sqrt γ * Real.sqrt N2) * Y :=
    hdec.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hY (by positivity))
  rcases eq_or_lt_of_le (Real.sqrt_nonneg N2) with h0 | h0
  · rw [← h0]
    positivity
  · have h1 : Real.sqrt N2 ≤ Ms * E * (layerScale L k Ω c / Real.sqrt γ) * Y := by
      have : Real.sqrt N2 * Real.sqrt N2 ≤
          (Ms * E * (layerScale L k Ω c / Real.sqrt γ) * Y) * Real.sqrt N2 := by
        rw [Real.mul_self_sqrt hN0]
        calc N2 ≤ Ms * E * (layerScale L k Ω c / Real.sqrt γ * Real.sqrt N2) * Y := key
          _ = _ := by ring
      exact le_of_mul_le_mul_right this h0
    refine h1.trans (le_of_eq ?_)
    simp only [Y, hE]
    field_simp
    rw [Real.sq_sqrt hγ.le]
    ring

/-- **The entries of `Q' G'² Q'*` decay** (by the sum over cells of the local sizes): with
`K = (1 - s)⁻¹ e^{4 d ε} √m γ⁻¹` and `θ = log L / (ϱ - 1) < ε`,
`‖(Q' G'² Q'*)_{ij}‖ ≤ K² L² S₀ ℓ_i^{(d+4)/2} ℓ_j^{(d+4)/2} e^{-((ε - θ) / 2) d(i, j)}`,
`S₀ = layerSumConst d L ((ε - θ) / 2)`. -/
theorem norm_cornerGreenSq_apply_le (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a) {γ : ℝ}
    (hγ : 0 < γ) (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n)) {ε : ℝ}
    (hε : 0 ≤ ε) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (hrate : 0 < ε - Real.log L / (ϱ - 1))
    (hcond : 2 * Fintype.card ι * Real.log L ≤ (ε - Real.log L / (ϱ - 1)) / 2 / 2 * (ϱ - 1))
    (i j : CornerIndex L k Ω S κ) :
    ‖cornerGreenSq S L k Ω U Q a i j‖ ≤
      ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * Real.sqrt (Fintype.card κ) / γ) ^ 2 * (L : ℝ) ^ 2 *
        layerSumConst (Fintype.card ι) L ((ε - Real.log L / (ϱ - 1)) / 2) *
        Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4)) *
        Real.exp (-((ε - Real.log L / (ϱ - 1)) / 2 *
          layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)) := by
  have hL0 : 0 < L := hgeom.one_le
  have hLR : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set θ := Real.log L / (ϱ - 1)
  set A := averageOn S L k Ω Q
  set G := (multiscaleOperatorOn S L k Ω U Q a)⁻¹
  have hB : (multiscaleOperatorOn S L k Ω U Q a).IsHermitian :=
    (isHermitian_multiscaleOperator (U := U) (Q := Q) (a := a) (L := L) (k := k)
      (Ω := Ω)).submatrix Subtype.val
  have hG : G.IsHermitian := hB.inv
  rw [show cornerGreenSq S L k Ω U Q a = A * G * G * Aᴴ from rfl,
    mul_mul_mul_conjTranspose_apply A hG]
  set u : CornerIndex L k Ω S κ → {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ :=
    fun b ↦ G *ᵥ (Aᴴ *ᵥ Pi.single b 1)
  set K := (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
    Real.exp (4 * Fintype.card ι * ε) * Real.sqrt (Fintype.card κ) / γ
  have hK : 0 ≤ K := by
    have : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε := by linarith
    positivity
  set cell : (ι → ZMod n) → Finset {x : (ι → ZMod n) × κ // x.1 ∈ S} :=
    fun c ↦ univ.filter fun x ↦ layerCorner L k Ω x.1.1 = c
  set N : CornerIndex L k Ω S κ → (ι → ZMod n) → ℝ :=
    fun b c ↦ Real.sqrt (∑ x ∈ cell c, ‖u b x‖ ^ 2)
  have hN : ∀ b c, layerCorner L k Ω c = c → N b c ≤ K * layerScale L k Ω c *
      Real.sqrt (layerScale L k Ω b.1.1 ^ (Fintype.card ι + 2)) *
      Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω c b.1.1)) := fun b c hc ↦ by
    refine (sqrt_sum_cell_norm_inv_mulVec_col_sq_le hgeom ha hγ hQ S hε hs b hc).trans
      (le_of_eq ?_)
    simp only [K]
  set C := univ.filter fun c : ι → ZMod n ↦ layerCorner L k Ω c = c
  -- the sum over the cells
  have hfib : ∑ x, ‖u i x‖ * ‖u j x‖ = ∑ c ∈ C, ∑ x ∈ cell c, ‖u i x‖ * ‖u j x‖ :=
    (Finset.sum_fiberwise_of_maps_to (g := fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
      layerCorner L k Ω x.1.1) (fun x _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
        layerCorner_layerCorner hL0 hgeom.nested hgeom.block _⟩) _).symm
  set a2 := (ε - θ) / 2
  have ha2 : 0 < a2 := by simp only [a2]; linarith
  have hcell : ∀ c ∈ C, ∑ x ∈ cell c, ‖u i x‖ * ‖u j x‖ ≤
      K ^ 2 * (L : ℝ) ^ 2 * Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4)) *
        Real.exp (-(a2 * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)) *
        Real.exp (-(a2 * layerDist 𝕋 (L : ℝ) k Ω i.1.1 c)) := fun c hcC ↦ by
    have hc : layerCorner L k Ω c = c := (Finset.mem_filter.1 hcC).2
    have hCS : ∑ x ∈ cell c, ‖u i x‖ * ‖u j x‖ ≤ N i c * N j c :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    have hℓc := layerScale_pos (k := k) (Ω := Ω) hL0 c
    have hℓi := layerScale_pos (k := k) (Ω := Ω) hL0 i.1.1
    have hℓj := layerScale_pos (k := k) (Ω := Ω) hL0 j.1.1
    have hci := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep i.1.1 c
    have hcj := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep j.1.1 c
    set di := layerDist 𝕋 (L : ℝ) k Ω i.1.1 c
    set dj := layerDist 𝕋 (L : ℝ) k Ω j.1.1 c
    set dij := layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1
    have hdi : layerDist 𝕋 (L : ℝ) k Ω c i.1.1 = di := layerDist_comm hLR _ _
    have hdj : layerDist 𝕋 (L : ℝ) k Ω c j.1.1 = dj := layerDist_comm hLR _ _
    have htri : dij ≤ di + dj := by
      have := layerDist_triangle (k := k) (Ω := Ω) torus_connected hLR i.1.1 c j.1.1
      rw [hdj] at this
      exact this
    have hdi0 : 0 ≤ di := layerDist_nonneg hLR _ _
    have hdj0 : 0 ≤ dj := layerDist_nonneg hLR _ _
    have hsq : ∀ b : CornerIndex L k Ω S κ, layerScale L k Ω b.1.1 *
        Real.sqrt (layerScale L k Ω b.1.1 ^ (Fintype.card ι + 2)) =
        Real.sqrt (layerScale L k Ω b.1.1 ^ (Fintype.card ι + 4)) := fun b ↦ by
      have := layerScale_pos (k := k) (Ω := Ω) hL0 b.1.1
      rw [show layerScale L k Ω b.1.1 ^ (Fintype.card ι + 4) = layerScale L k Ω b.1.1 ^ 2 *
        layerScale L k Ω b.1.1 ^ (Fintype.card ι + 2) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq this.le]
    have hNi := hN i c hc
    have hNj := hN j c hc
    rw [hdi] at hNi
    rw [hdj] at hNj
    have hNi0 : 0 ≤ N i c := Real.sqrt_nonneg _
    have hNj0 : 0 ≤ N j c := Real.sqrt_nonneg _
    set si := Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2))
    set sj := Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 2))
    have hsi : 0 ≤ si := Real.sqrt_nonneg _
    have hsj : 0 ≤ sj := Real.sqrt_nonneg _
    calc ∑ x ∈ cell c, ‖u i x‖ * ‖u j x‖ ≤ N i c * N j c := hCS
      _ ≤ (K * layerScale L k Ω c * si * Real.exp (-(ε * di))) *
            (K * layerScale L k Ω c * sj * Real.exp (-(ε * dj))) :=
          mul_le_mul hNi hNj hNj0 (by positivity)
      _ = K ^ 2 * (layerScale L k Ω c * layerScale L k Ω c) * si * sj *
            Real.exp (-(ε * (di + dj))) := by
          rw [mul_add, neg_add, Real.exp_add]; ring
      _ ≤ K ^ 2 * ((L * layerScale L k Ω i.1.1 * Real.exp (θ * di)) *
            (L * layerScale L k Ω j.1.1 * Real.exp (θ * dj))) * si * sj *
            Real.exp (-(ε * (di + dj))) := by
          gcongr
      _ = K ^ 2 * (L : ℝ) ^ 2 * (layerScale L k Ω i.1.1 * si) *
            (layerScale L k Ω j.1.1 * sj) * Real.exp (-((ε - θ) * (di + dj))) := by
          rw [show -((ε - θ) * (di + dj)) = θ * di + θ * dj + -(ε * (di + dj)) by ring,
            Real.exp_add, Real.exp_add]
          ring
      _ ≤ K ^ 2 * (L : ℝ) ^ 2 * (layerScale L k Ω i.1.1 * si) *
            (layerScale L k Ω j.1.1 * sj) * (Real.exp (-(a2 * dij)) * Real.exp (-(a2 * di))) := by
          rw [← Real.exp_add]
          gcongr
          simp only [a2]
          nlinarith
      _ = _ := by
          rw [hsq i, hsq j]
          ring
  have hsum := sum_exp_neg_layerDist_layerCorner_le hgeom.one_le hgeom.pow_dvd hϱ hgeom.nested
    hgeom.block hsep ha2 hcond i.1.1
  calc ‖star (u i) ⬝ᵥ u j‖ ≤ ∑ x, ‖u i x‖ * ‖u j x‖ := Matrix.norm_star_dotProduct_le_sum _ _
    _ = ∑ c ∈ C, ∑ x ∈ cell c, ‖u i x‖ * ‖u j x‖ := hfib
    _ ≤ ∑ c ∈ C, K ^ 2 * (L : ℝ) ^ 2 * Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (-(a2 * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)) *
          Real.exp (-(a2 * layerDist 𝕋 (L : ℝ) k Ω i.1.1 c)) := Finset.sum_le_sum hcell
    _ = K ^ 2 * (L : ℝ) ^ 2 * Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (-(a2 * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)) *
          ∑ c ∈ C, Real.exp (-(a2 * layerDist 𝕋 (L : ℝ) k Ω i.1.1 c)) := by
        rw [Finset.mul_sum]
    _ ≤ K ^ 2 * (L : ℝ) ^ 2 * Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (-(a2 * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)) *
          layerSumConst (Fintype.card ι) L a2 := by
        gcongr
        exact hsum
    _ = _ := by simp only [a2]; ring

end SquareEntries

/-! ### Theorem 3.2: the decay of `(Q' G'² Q'*)⁻¹` -/

section Theorem32

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ} {o : List ι}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}

/-- The lower bound constant of `Q' G' Q'*`: `(36^d (4 d (6 + d² ε₀²) + a))⁻¹`. -/
noncomputable def cornerLowerConst (d : ℕ) (ε₀ a : ℝ) : ℝ :=
  (36 ^ d * (4 * d * (6 + d ^ 2 * ε₀ ^ 2) + a))⁻¹

/-- The second-order error of the Combes–Thomas estimate for `(Q' G' Q'*)⁻¹`, for a lower bound
`c₀` of `Q' G' Q'*`. -/
noncomputable def cornerInvErrorOf (d m L : ℕ) (c₀ a γ ε ϱ ε' η : ℝ) : ℝ :=
  (ε' / η) ^ 2 * ((1 - multiscaleError d m a γ ε)⁻¹ * Real.exp (4 * d * ε) * (m / γ)) *
    (L : ℝ) ^ (d + 2) * (m * layerSumConst d L (ε - (d + 2) * (Real.log L / (ϱ - 1)) - ε' - η)) /
      c₀

/-- A fixed smaller lower-bound constant absorbs a half of the cell comparison estimate. -/
theorem cornerLowerConst_add_le_half {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 ≤ a) :
    cornerLowerConst d (4 + a) a ≤ cornerLowerConst d 1 a / 2 := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd3 : (d : ℝ) ≤ (d : ℝ) ^ 3 := by
    calc
      _ = (d : ℝ) * 1 := (mul_one _).symm
      _ ≤ (d : ℝ) * (d : ℝ) ^ 2 := by gcongr; nlinarith only [hdR]
      _ = _ := by ring
  have hA : 8 + a ≤ (4 + a) ^ 2 := by nlinarith only [sq_nonneg a, ha]
  have hbig : 2 * (4 * (d : ℝ) * (6 + d ^ 2) + a) ≤
      4 * (d : ℝ) * (6 + d ^ 2 * (4 + a) ^ 2) + a := by
    have h₁ := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 4 * (d : ℝ) ^ 3)
    have h₂ := mul_le_mul_of_nonneg_right hd3 ha
    have h₃ := mul_le_mul_of_nonneg_right hdR ha
    nlinarith only [h₁, h₂, h₃, hd3, ha, hdR]
  have hden : 2 * (36 ^ d * (4 * (d : ℝ) * (6 + d ^ 2) + a)) ≤
      36 ^ d * (4 * (d : ℝ) * (6 + d ^ 2 * (4 + a) ^ 2) + a) := by
    nlinarith only [mul_le_mul_of_nonneg_left hbig (by positivity : (0 : ℝ) ≤ 36 ^ d)]
  have hD : 0 < 36 ^ d * (4 * (d : ℝ) * (6 + d ^ 2) + a) := by positivity
  calc
    _ ≤ (2 * (36 ^ d * (4 * (d : ℝ) * (6 + d ^ 2) + a)))⁻¹ :=
      inv_anti₀ (by positivity) hden
    _ = _ := by simp only [cornerLowerConst, one_pow, mul_one]; field_simp

/-- The second-order error of the Combes–Thomas estimate for `(Q' G' Q'*)⁻¹`. -/
noncomputable def cornerInvError (d m L : ℕ) (ε₀ a γ ε ϱ ε' η : ℝ) : ℝ :=
  cornerInvErrorOf d m L (cornerLowerConst d ε₀ a) a γ ε ϱ ε' η

/-- The inverse of the lower bound constant of `Q' G'² Q'*`, for a lower bound `c₀` of
`Q' G' Q'*`: `(R m)²`. -/
noncomputable def cornerSqLowerInvOf (d m L : ℕ) (c₀ a γ ε ϱ ε' η : ℝ) : ℝ :=
  ((1 - cornerInvErrorOf d m L c₀ a γ ε ϱ ε' η)⁻¹ * L / c₀ *
    (m * layerSumConst d L (ε' - Real.log L / (ϱ - 1)))) ^ 2 * (m : ℝ) ^ 2

/-- The inverse of the lower bound constant of `Q' G'² Q'*`: `(R m)²`. -/
noncomputable def cornerSqLowerInv (d m L : ℕ) (ε₀ a γ ε ϱ ε' η : ℝ) : ℝ :=
  cornerSqLowerInvOf d m L (cornerLowerConst d ε₀ a) a γ ε ϱ ε' η

/-- The entry constant of `Q' G'² Q'*`. -/
noncomputable def cornerSqEntryConst (d m L : ℕ) (a γ ε ϱ : ℝ) : ℝ :=
  ((1 - multiscaleError d m a γ ε)⁻¹ * Real.exp (4 * d * ε) * Real.sqrt m / γ) ^ 2 *
    (L : ℝ) ^ 2 * layerSumConst d L ((ε - Real.log L / (ϱ - 1)) / 2)

/-- The second-order error of the Combes–Thomas estimate for `(Q' G'² Q'*)⁻¹`, for a lower bound
`c₀` of `Q' G' Q'*`. -/
noncomputable def cornerSqInvErrorOf (d m L : ℕ) (c₀ a γ ε ϱ ε' η ε'' η'' : ℝ) : ℝ :=
  (ε'' / η'') ^ 2 * cornerSqEntryConst d m L a γ ε ϱ * (L : ℝ) ^ (d + 4) *
    (m * layerSumConst d L ((ε - Real.log L / (ϱ - 1)) / 2 -
      (d + 4) * (Real.log L / (ϱ - 1)) - ε'' - η'')) /
    (cornerSqLowerInvOf d m L c₀ a γ ε ϱ ε' η)⁻¹

/-- The second-order error of the Combes–Thomas estimate for `(Q' G'² Q'*)⁻¹`. -/
noncomputable def cornerSqInvError (d m L : ℕ) (ε₀ a γ ε ϱ ε' η ε'' η'' : ℝ) : ℝ :=
  cornerSqInvErrorOf d m L (cornerLowerConst d ε₀ a) a γ ε ϱ ε' η ε'' η''

omit [Fintype ι] [DecidableEq ι] [NeZero n] in
/-- `cornerInvError` unfolded. -/
theorem cornerInvError_eq (d m L : ℕ) (ε₀ a γ ε ϱ ε' η : ℝ) :
    cornerInvError d m L ε₀ a γ ε ϱ ε' η =
      (ε' / η) ^ 2 * ((1 - multiscaleError d m a γ ε)⁻¹ * Real.exp (4 * d * ε) * (m / γ)) *
        (L : ℝ) ^ (d + 2) *
          (m * layerSumConst d L (ε - (d + 2) * (Real.log L / (ϱ - 1)) - ε' - η)) /
        cornerLowerConst d ε₀ a :=
  rfl

omit [Fintype ι] [DecidableEq ι] [NeZero n] in
/-- `cornerSqLowerInv` unfolded. -/
theorem cornerSqLowerInv_eq (d m L : ℕ) (ε₀ a γ ε ϱ ε' η : ℝ) :
    cornerSqLowerInv d m L ε₀ a γ ε ϱ ε' η =
      ((1 - cornerInvError d m L ε₀ a γ ε ϱ ε' η)⁻¹ * L / cornerLowerConst d ε₀ a *
        (m * layerSumConst d L (ε' - Real.log L / (ϱ - 1)))) ^ 2 * (m : ℝ) ^ 2 :=
  rfl

omit [Fintype ι] [DecidableEq ι] [NeZero n] in
/-- `cornerSqInvError` unfolded. -/
theorem cornerSqInvError_eq (d m L : ℕ) (ε₀ a γ ε ϱ ε' η ε'' η'' : ℝ) :
    cornerSqInvError d m L ε₀ a γ ε ϱ ε' η ε'' η'' =
      (ε'' / η'') ^ 2 * cornerSqEntryConst d m L a γ ε ϱ * (L : ℝ) ^ (d + 4) *
        (m * layerSumConst d L ((ε - Real.log L / (ϱ - 1)) / 2 -
          (d + 4) * (Real.log L / (ϱ - 1)) - ε'' - η'')) /
        (cornerSqLowerInv d m L ε₀ a γ ε ϱ ε' η)⁻¹ :=
  rfl

omit [Fintype ι] [DecidableEq ι] [NeZero n] in
/-- The summation constant is positive. -/
theorem layerSumConst_pos (d L : ℕ) (hL : 1 ≤ L) {a : ℝ} (ha : 0 < a) :
    0 < layerSumConst d L a := by
  have hs : Summable fun m : ℕ ↦ (m : ℝ) ^ d * Real.exp (-(a / 2) * m) :=
    Real.summable_pow_mul_exp_neg_nat_mul d (by linarith)
  have h1 : 0 < (fun m : ℕ ↦ (m : ℝ) ^ d * Real.exp (-(a / 2) * m)) 1 := by
    simp only [Nat.cast_one, one_pow, mul_one, one_mul]; positivity
  have ht : 0 < ∑' m : ℕ, (m : ℝ) ^ d * Real.exp (-(a / 2) * m) :=
    hs.tsum_pos (fun m ↦ by positivity) 1 h1
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  unfold layerSumConst
  positivity

omit [DecidableEq κ] [NeZero n] in
/-- **Ratios of powers of scales**: `ℓ_j^{p/2} ≤ L^p ℓ_i^{p/2} e^{p θ d(i, j)}`,
`θ = log L / (ϱ - 1)`. -/
theorem sqrt_layerScale_pow_le (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (p : ℕ) (x y : ι → ZMod n) :
    Real.sqrt (layerScale L k Ω y ^ p) ≤ (L : ℝ) ^ p * Real.sqrt (layerScale L k Ω x ^ p) *
      Real.exp (p * (Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω x y) := by
  have hL0 : 0 < L := hgeom.one_le
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  set θ := Real.log L / (ϱ - 1)
  have hθ : 0 ≤ θ := div_nonneg (Real.log_nonneg hLR) (by linarith)
  set t := layerDist 𝕋 (L : ℝ) k Ω x y
  have ht : 0 ≤ t := layerDist_nonneg (Nat.cast_nonneg L) _ _
  have hsc := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep x y
  have hℓx := layerScale_pos (k := k) (Ω := Ω) hL0 x
  have hℓy := layerScale_pos (k := k) (Ω := Ω) hL0 y
  have hsx : Real.sqrt (layerScale L k Ω x ^ p) ^ 2 = layerScale L k Ω x ^ p :=
    Real.sq_sqrt (by positivity)
  have h1 : layerScale L k Ω y ^ p ≤
      ((L : ℝ) ^ p * Real.sqrt (layerScale L k Ω x ^ p) * Real.exp (p * θ * t)) ^ 2 := by
    have e1 : ((L : ℝ) ^ p * Real.sqrt (layerScale L k Ω x ^ p) * Real.exp (p * θ * t)) ^ 2 =
        (L : ℝ) ^ p * (L : ℝ) ^ p * layerScale L k Ω x ^ p *
          (Real.exp (θ * t) ^ p * Real.exp (θ * t) ^ p) := by
      simp only [mul_pow, hsx, ← Real.exp_nat_mul, ← Real.exp_add]
      ring_nf
    rw [e1]
    calc layerScale L k Ω y ^ p ≤ ((L : ℝ) * layerScale L k Ω x * Real.exp (θ * t)) ^ p :=
          pow_le_pow_left₀ hℓy.le hsc p
      _ = (L : ℝ) ^ p * layerScale L k Ω x ^ p * Real.exp (θ * t) ^ p := by
          rw [mul_pow, mul_pow]
      _ ≤ (L : ℝ) ^ p * (L : ℝ) ^ p * layerScale L k Ω x ^ p *
            (Real.exp (θ * t) ^ p * Real.exp (θ * t) ^ p) := by
          have hLp : 1 ≤ (L : ℝ) ^ p := one_le_pow₀ hLR
          have hEp : 1 ≤ Real.exp (θ * t) ^ p :=
            one_le_pow₀ (Real.one_le_exp (mul_nonneg hθ ht))
          have : 0 ≤ (L : ℝ) ^ p * layerScale L k Ω x ^ p * Real.exp (θ * t) ^ p := by
            positivity
          nlinarith [mul_le_mul_of_nonneg_left hLp this, mul_le_mul_of_nonneg_left hEp this]
  calc Real.sqrt (layerScale L k Ω y ^ p)
      ≤ Real.sqrt (((L : ℝ) ^ p * Real.sqrt (layerScale L k Ω x ^ p) *
          Real.exp (p * θ * t)) ^ 2) := Real.sqrt_le_sqrt h1
    _ = _ := Real.sqrt_sq (by positivity)

variable [LinearOrder ι]

omit [LinearOrder ι] in
/-- **Theorem 3.2 of T. Bałaban, CMP 99 (1985), 389, in `L²`, for every averaging with a lower
bound**: for an averaging of the cells `Q` (`IsCellAverage`) with `Q' G' Q'* ≥ c₀ ℓ^{d+2}`,
`(Q' G'² Q'*)⁻¹` decays exponentially in the layer distance between the weighted norms
`∑ ‖·‖² / (c₂ ℓ^{d+4})`, `c₂ = (cornerSqLowerInvOf … c₀ …)⁻¹`, under the rate conditions of
`norm_star_dotProduct_inv_cornerGreenSq_mulVec_le`; the bound is uniform in `n`, `k`, the
domains, `S` and the field. -/
theorem norm_star_dotProduct_inv_cornerGreenSq_mulVec_le_of_lower [Nonempty ι] [Nonempty κ]
    (hgeom : IsMultiscaleGeometry L k Ω) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hQ : IsCellAverage L k Ω U Q a γ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (S : Finset (ι → ZMod n))
    (hlow : ∀ v : CornerIndex L k Ω S κ → ℂ,
      ∑ i, c₀ * layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2) * ‖v i‖ ^ 2 ≤
        RCLike.re (star v ⬝ᵥ (cornerGreen S L k Ω U Q a *ᵥ v)))
    {ε : ℝ} (hε : 0 ≤ ε) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ε' η : ℝ} (hε' : 0 ≤ ε') (hη : 0 < η)
    (ha' : 0 < ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η)
    (hcond : 2 * Fintype.card ι * Real.log L ≤
      (ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η) / 2 * (ϱ - 1))
    (hs' : cornerInvErrorOf (Fintype.card ι) (Fintype.card κ) L c₀ a γ ε ϱ ε' η < 1)
    (hrate₂ : 0 < ε' - Real.log L / (ϱ - 1))
    (hcond₂ : 2 * Fintype.card ι * Real.log L ≤ (ε' - Real.log L / (ϱ - 1)) / 2 * (ϱ - 1))
    (hrate₃ : 0 < ε - Real.log L / (ϱ - 1))
    (hcond₃ : 2 * Fintype.card ι * Real.log L ≤
      (ε - Real.log L / (ϱ - 1)) / 2 / 2 * (ϱ - 1))
    {ε'' η'' : ℝ} (hε'' : 0 ≤ ε'') (hη'' : 0 < η'')
    (ha'' : 0 < (ε - Real.log L / (ϱ - 1)) / 2 - (Fintype.card ι + 4) * (Real.log L / (ϱ - 1)) -
      ε'' - η'')
    (hcond'' : 2 * Fintype.card ι * Real.log L ≤ ((ε - Real.log L / (ϱ - 1)) / 2 -
      (Fintype.card ι + 4) * (Real.log L / (ϱ - 1)) - ε'' - η'') / 2 * (ϱ - 1))
    (hs'' : cornerSqInvErrorOf (Fintype.card ι) (Fintype.card κ) L c₀ a γ ε ϱ ε' η ε'' η'' < 1)
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {f g : CornerIndex L k Ω S κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → i.1.1 ∈ F) {D₀ : ℝ}
    (hg : ∀ i, g i ≠ 0 → D₀ ≤ ε'' * infLayerDist L k Ω F hF i.1.1) :
    ‖star g ⬝ᵥ ((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ f)‖ ≤
      (1 - cornerSqInvErrorOf (Fintype.card ι) (Fintype.card κ) L c₀ a γ ε ϱ ε' η ε'' η'')⁻¹ *
        Real.exp (-D₀) *
        (Real.sqrt (∑ i, ‖g i‖ ^ 2 /
            ((cornerSqLowerInvOf (Fintype.card ι) (Fintype.card κ) L c₀ a γ ε ϱ ε' η)⁻¹ *
              Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) ^ 2)) *
          Real.sqrt (∑ i, ‖f i‖ ^ 2 /
            ((cornerSqLowerInvOf (Fintype.card ι) (Fintype.card κ) L c₀ a γ ε ϱ ε' η)⁻¹ *
              Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) ^ 2))) := by
  have hL0 : 0 < L := hgeom.one_le
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  set K1 := cornerGreen S L k Ω U Q a
  set K2 := cornerGreenSq S L k Ω U Q a
  -- `Q' G' Q'*` is invertible
  have hK1 : IsUnit K1 := by
    exact Matrix.isUnit_of_sum_mul_norm_sq_le
      (Γ := fun i : CornerIndex L k Ω S κ ↦ c₀ * layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2))
      (fun i ↦ by have := layerScale_pos (k := k) (Ω := Ω) hL0 i.1.1; positivity) hlow
  have hinv := norm_inv_cornerGreen_apply_le_of_lower hgeom ha hγ hQ hc₀ S hlow hε hs hϱ hsep
    hε' hη ha' hcond hs'
  have hs1 : cornerInvErrorOf (Fintype.card ι) (Fintype.card κ) L c₀ a γ ε ϱ ε' η < 1 := hs'
  have hM : 0 ≤ (1 - cornerInvErrorOf (Fintype.card ι) (Fintype.card κ) L c₀ a γ ε ϱ ε' η)⁻¹ :=
    inv_nonneg.2 (by linarith)
  have hlow := fun v ↦ sum_mul_norm_sq_le_re_cornerGreenSq hgeom hQ.supp hQ.norm_apply_le S hK1
    hM hc₀ hinv hϱ hsep hrate₂ hcond₂ v
  -- the lower bound of `Q' G'² Q'*`
  set Y := cornerSqLowerInvOf (Fintype.card ι) (Fintype.card κ) L c₀ a γ ε ϱ ε' η
  have hMpos : 0 < (1 - cornerInvErrorOf (Fintype.card ι) (Fintype.card κ) L c₀ a γ ε ϱ ε' η)⁻¹ :=
    inv_pos.2 (by linarith)
  have hS₂ := layerSumConst_pos (Fintype.card ι) L hgeom.one_le hrate₂
  have hm : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hY : 0 < Y := by
    simp only [Y, cornerSqLowerInvOf]
    have : (0 : ℝ) < L := by linarith
    positivity
  have hK2 : ∀ v : CornerIndex L k Ω S κ → ℂ, ∑ i, Y⁻¹ *
      Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) ^ 2 * ‖v i‖ ^ 2 ≤
      RCLike.re (star v ⬝ᵥ (K2 *ᵥ v)) := fun v ↦ by
    have h := hlow v
    have hYeq : ((1 - cornerInvErrorOf (Fintype.card ι) (Fintype.card κ) L c₀ a γ ε ϱ ε' η)⁻¹ *
        L / c₀ * (Fintype.card κ * layerSumConst (Fintype.card ι) L
          (ε' - Real.log L / (ϱ - 1)))) ^ 2 * ((Fintype.card κ : ℝ) ^ 2 *
            RCLike.re (star v ⬝ᵥ (K2 *ᵥ v))) = Y * RCLike.re (star v ⬝ᵥ (K2 *ᵥ v)) := by
      simp only [Y, cornerSqLowerInvOf]
      ring
    rw [hYeq] at h
    have e : ∀ i : CornerIndex L k Ω S κ, Y⁻¹ *
        Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) ^ 2 * ‖v i‖ ^ 2 =
        Y⁻¹ * (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) * ‖v i‖ ^ 2) := fun i ↦ by
      rw [Real.sq_sqrt (by have := layerScale_pos (k := k) (Ω := Ω) hL0 i.1.1; positivity)]
      ring
    simp only [e, ← Finset.mul_sum]
    calc Y⁻¹ * ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) * ‖v i‖ ^ 2
        ≤ Y⁻¹ * (Y * RCLike.re (star v ⬝ᵥ (K2 *ᵥ v))) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 hY.le)
      _ = RCLike.re (star v ⬝ᵥ (K2 *ᵥ v)) := by field_simp
  -- Hermitian
  have hB : (multiscaleOperatorOn S L k Ω U Q a).IsHermitian :=
    (isHermitian_multiscaleOperator (U := U) (Q := Q) (a := a) (L := L) (k := k)
      (Ω := Ω)).submatrix Subtype.val
  have hGG : ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
      (multiscaleOperatorOn S L k Ω U Q a)⁻¹).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, hB.inv.eq]
  have hH : K2.IsHermitian := by
    have := isHermitian_mul_mul_conjTranspose (averageOn S L k Ω Q) hGG
    simpa only [K2, cornerGreenSq, Matrix.mul_assoc] using this
  -- the entries and the scales
  set θ := Real.log L / (ϱ - 1)
  set μ : CornerIndex L k Ω S κ → ℝ :=
    fun i ↦ Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4))
  have hμ0 : ∀ i, 0 < μ i := fun i ↦ Real.sqrt_pos.2 (by
    have := layerScale_pos (k := k) (Ω := Ω) hL0 i.1.1; positivity)
  have hent := norm_cornerGreenSq_apply_le hgeom ha.le hγ hQ S hε hs hϱ hsep hrate₃ hcond₃
  have hC : 0 ≤ cornerSqEntryConst (Fintype.card ι) (Fintype.card κ) L a γ ε ϱ := by
    unfold cornerSqEntryConst
    have := layerSumConst_pos (Fintype.card ι) L hgeom.one_le (a := (ε - θ) / 2) (by linarith)
    positivity
  have hμ : ∀ i j : CornerIndex L k Ω S κ, μ j ≤ (L : ℝ) ^ (Fintype.card ι + 4) * μ i *
      Real.exp (((Fintype.card ι : ℝ) + 4) * θ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1) :=
    fun i j ↦ by
      have h := sqrt_layerScale_pow_le hgeom hϱ hsep (Fintype.card ι + 4) i.1.1 j.1.1
      push_cast at h
      exact h
  set w : CornerIndex L k Ω S κ → ℝ := fun i ↦ ε'' * infLayerDist L k Ω F hF i.1.1
  have hw : ∀ i j, |w i - w j| ≤ ε'' * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1 := fun i j ↦ by
    simp only [w]
    rw [← mul_sub, abs_mul, abs_of_nonneg hε'']
    exact mul_le_mul_of_nonneg_left (abs_infLayerDist_sub_infLayerDist_le hF _ _) hε''
  have hsum : ∀ i : CornerIndex L k Ω S κ, ∑ j : CornerIndex L k Ω S κ, Real.exp
      (-(((ε - θ) / 2 - ((Fintype.card ι : ℝ) + 4) * θ - ε'' - η'') *
        layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)) ≤
      Fintype.card κ * layerSumConst (Fintype.card ι) L
        ((ε - θ) / 2 - ((Fintype.card ι : ℝ) + 4) * θ - ε'' - η'') := fun i ↦
    sum_cornerIndex_exp_le hgeom hϱ hsep ha'' hcond'' S i.1.1
  have hδ : ∀ i j : CornerIndex L k Ω S κ, 0 ≤ layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1 :=
    fun i j ↦ layerDist_nonneg (Nat.cast_nonneg L) _ _
  exact Matrix.norm_star_dotProduct_inv_mulVec_le_of_decay hH hμ0 (inv_pos.2 hY) hK2 hδ hC hη''
    hent hμ hw hsum hs'' (fun z hz ↦ by simp only [w, infLayerDist_eq_zero hF (hf z hz), mul_zero])
    hg

omit [LinearOrder ι] in
/-- Point-source testing of the coarse inverse with an arbitrary averaging kernel.
This is the sum-normalized entry estimate; mean normalization multiplies the two
coarse indices by their cell volumes. -/
theorem norm_inv_cornerGreenSq_apply_le_of_lower [Nonempty ι] [Nonempty κ]
    (hgeom : IsMultiscaleGeometry L k Ω) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hQ : IsCellAverage L k Ω U Q a γ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (S : Finset (ι → ZMod n))
    (hlow : ∀ v : CornerIndex L k Ω S κ → ℂ,
      ∑ i, c₀ * layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2) * ‖v i‖ ^ 2 ≤
        RCLike.re (star v ⬝ᵥ (cornerGreen S L k Ω U Q a *ᵥ v)))
    {ε : ℝ} (hε : 0 ≤ ε) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ε' η : ℝ} (hε' : 0 ≤ ε') (hη : 0 < η)
    (ha' : 0 < ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η)
    (hcond : 2 * Fintype.card ι * Real.log L ≤
      (ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η) / 2 * (ϱ - 1))
    (hs' : cornerInvErrorOf (Fintype.card ι) (Fintype.card κ) L c₀ a γ ε ϱ ε' η < 1)
    (hrate₂ : 0 < ε' - Real.log L / (ϱ - 1))
    (hcond₂ : 2 * Fintype.card ι * Real.log L ≤ (ε' - Real.log L / (ϱ - 1)) / 2 * (ϱ - 1))
    (hrate₃ : 0 < ε - Real.log L / (ϱ - 1))
    (hcond₃ : 2 * Fintype.card ι * Real.log L ≤
      (ε - Real.log L / (ϱ - 1)) / 2 / 2 * (ϱ - 1))
    {ε'' η'' : ℝ} (hε'' : 0 ≤ ε'') (hη'' : 0 < η'')
    (ha'' : 0 < (ε - Real.log L / (ϱ - 1)) / 2 - (Fintype.card ι + 4) * (Real.log L / (ϱ - 1)) -
      ε'' - η'')
    (hcond'' : 2 * Fintype.card ι * Real.log L ≤ ((ε - Real.log L / (ϱ - 1)) / 2 -
      (Fintype.card ι + 4) * (Real.log L / (ϱ - 1)) - ε'' - η'') / 2 * (ϱ - 1))
    (hs'' : cornerSqInvErrorOf (Fintype.card ι) (Fintype.card κ) L c₀ a γ ε ϱ ε' η ε'' η'' < 1)
    (i j : CornerIndex L k Ω S κ) :
    ‖(cornerGreenSq S L k Ω U Q a)⁻¹ i j‖ *
        (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
      (1 - cornerSqInvErrorOf (Fintype.card ι) (Fintype.card κ) L c₀ a γ ε ϱ ε' η ε'' η'')⁻¹ *
        cornerSqLowerInvOf (Fintype.card ι) (Fintype.card κ) L c₀ a γ ε ϱ ε' η *
          Real.exp (-(ε'' * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)) := by
  classical
  set c := cornerSqLowerInvOf (Fintype.card ι) (Fintype.card κ) L c₀ a γ ε ϱ ε' η
  have hM : 0 < (1 - cornerInvErrorOf (Fintype.card ι) (Fintype.card κ) L
      c₀ a γ ε ϱ ε' η)⁻¹ := inv_pos.2 (by linarith only [hs'])
  have hS := layerSumConst_pos (Fintype.card ι) L hgeom.one_le hrate₂
  have hm : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hc : 0 < c := by
    simp only [c, cornerSqLowerInvOf]
    have : (0 : ℝ) < L := by exact_mod_cast hgeom.one_le
    positivity
  set w : CornerIndex L k Ω S κ → ℝ := fun i ↦
    Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4))
  have hw : ∀ i, 0 < w i := fun i ↦
    Real.sqrt_pos.2 (pow_pos (layerScale_pos hgeom.one_le _) _)
  have hF : ({j.1.1} : Finset (ι → ZMod n)).Nonempty := singleton_nonempty _
  have hh := norm_star_dotProduct_inv_cornerGreenSq_mulVec_le_of_lower hgeom ha hγ hQ hc₀
    S hlow hε hs hϱ hsep hε' hη ha' hcond hs' hrate₂ hcond₂ hrate₃ hcond₃
    hε'' hη'' ha'' hcond'' hs'' hF (f := Pi.single j 1) (g := Pi.single i 1)
    (D₀ := ε'' * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)
    (fun z hz ↦ by
      have he : z = j := by by_contra hn; exact hz (by simp [hn])
      simp [he])
    (fun z hz ↦ by
      have he : z = i := by by_contra hn; exact hz (by simp [hn])
      rw [he, infLayerDist, inf'_singleton, layerDist_comm (Nat.cast_nonneg L)])
  have hdot : star (Pi.single i (1 : ℂ)) ⬝ᵥ
      ((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ Pi.single j 1) =
      (cornerGreenSq S L k Ω U Q a)⁻¹ i j := by
    rw [mulVec_single_one, dotProduct, sum_eq_single i (fun y _ hy ↦ by simp [hy]) (by simp)]
    simp
  have hsum : ∀ b : CornerIndex L k Ω S κ,
      ∑ y, ‖(Pi.single b (1 : ℂ) : _ → ℂ) y‖ ^ 2 / (c⁻¹ * w y ^ 2) = c / w b ^ 2 := by
    intro b
    rw [sum_eq_single b (fun y _ hy ↦ by simp [hy]) (by simp)]
    simp only [Pi.single_eq_same, norm_one, one_pow]
    field_simp [(hw b).ne', hc.ne']
  rw [hdot, hsum, hsum, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq (hw i).le, Real.sqrt_sq (hw j).le] at hh
  calc
    _ ≤ _ * Real.exp _ * (Real.sqrt c / w i * (Real.sqrt c / w j)) * (w i * w j) :=
      mul_le_mul_of_nonneg_right hh (mul_pos (hw i) (hw j)).le
    _ = _ := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hc.le]
      field_simp [(hw i).ne', (hw j).ne']

/-- **Theorem 3.2 of T. Bałaban, CMP 99 (1985), 389, in `L²`, for the covariant axial cell sum**
(and CMP 96 (1984), Proposition 2.3, its case `U = 1`): `(Q' G'² Q'*)⁻¹` decays exponentially in the
layer distance, between the weighted norms `∑ ‖·‖² / (c₂ ℓ^{d+4})`,
`c₂ = (cornerSqLowerInv)⁻¹` — the analogue of (3.48) `(L^jη)^{-4}(L^{j'}η)^{-d} e^{-δ₀ d(y,y')}`
with the scale factors redistributed. Hypotheses: Dirichlet conditions outside a union `S` of cells,
plaquettes of every cell within `ε₀ ℓ^{-2}` of `1`, the averaging with lower bound `γ > 0`
(`isCellAverage_layerCellSumMatrix`), separated domains, and rates and errors as stated, all
depending only on `d`, the number of colours, `L`, `a`, `γ`, `ε₀` and the rates; the bound is
uniform in `n`, `k`, the domains, `S` and the field. Proof: the lower bound of `Q' G' Q'*`
by test fields and the Combes–Thomas estimate for it, the lower bound of `Q' G'² Q'*` by the Schur
test, the decay of its entries by summing over the cells, and the Combes–Thomas estimate for
matrices with decaying entries (`Matrix.norm_star_dotProduct_inv_mulVec_le_of_decay`). -/
theorem norm_star_dotProduct_inv_cornerGreenSq_mulVec_le [Nonempty ι] [Nonempty κ]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U (layerCellSumMatrix o L k Ω U) a γ)
    (S : Finset (ι → ZMod n)) (hS : ∀ x, layerCorner L k Ω x ∈ S → x ∈ S)
    {ε : ℝ} (hε : 0 ≤ ε) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ε' η : ℝ} (hε' : 0 ≤ ε') (hη : 0 < η)
    (ha' : 0 < ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η)
    (hcond : 2 * Fintype.card ι * Real.log L ≤
      (ε - (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) - ε' - η) / 2 * (ϱ - 1))
    (hs' : cornerInvError (Fintype.card ι) (Fintype.card κ) L ε₀ a γ ε ϱ ε' η < 1)
    (hrate₂ : 0 < ε' - Real.log L / (ϱ - 1))
    (hcond₂ : 2 * Fintype.card ι * Real.log L ≤ (ε' - Real.log L / (ϱ - 1)) / 2 * (ϱ - 1))
    (hrate₃ : 0 < ε - Real.log L / (ϱ - 1))
    (hcond₃ : 2 * Fintype.card ι * Real.log L ≤
      (ε - Real.log L / (ϱ - 1)) / 2 / 2 * (ϱ - 1))
    {ε'' η'' : ℝ} (hε'' : 0 ≤ ε'') (hη'' : 0 < η'')
    (ha'' : 0 < (ε - Real.log L / (ϱ - 1)) / 2 - (Fintype.card ι + 4) * (Real.log L / (ϱ - 1)) -
      ε'' - η'')
    (hcond'' : 2 * Fintype.card ι * Real.log L ≤ ((ε - Real.log L / (ϱ - 1)) / 2 -
      (Fintype.card ι + 4) * (Real.log L / (ϱ - 1)) - ε'' - η'') / 2 * (ϱ - 1))
    (hs'' : cornerSqInvError (Fintype.card ι) (Fintype.card κ) L ε₀ a γ ε ϱ ε' η ε'' η'' < 1)
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {f g : CornerIndex L k Ω S κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → i.1.1 ∈ F) {D₀ : ℝ}
    (hg : ∀ i, g i ≠ 0 → D₀ ≤ ε'' * infLayerDist L k Ω F hF i.1.1) :
    ‖star g ⬝ᵥ ((cornerGreenSq S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *ᵥ f)‖ ≤
      (1 - cornerSqInvError (Fintype.card ι) (Fintype.card κ) L ε₀ a γ ε ϱ ε' η ε'' η'')⁻¹ *
        Real.exp (-D₀) *
        (Real.sqrt (∑ i, ‖g i‖ ^ 2 /
            ((cornerSqLowerInv (Fintype.card ι) (Fintype.card κ) L ε₀ a γ ε ϱ ε' η)⁻¹ *
              Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) ^ 2)) *
          Real.sqrt (∑ i, ‖f i‖ ^ 2 /
            ((cornerSqLowerInv (Fintype.card ι) (Fintype.card κ) L ε₀ a γ ε ϱ ε' η)⁻¹ *
              Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) ^ 2))) := by
  exact norm_star_dotProduct_inv_cornerGreenSq_mulVec_le_of_lower hgeom ha hγ hQ
    (c₀ := cornerLowerConst (Fintype.card ι) ε₀ a) (by unfold cornerLowerConst; positivity) S
    (fun v ↦ le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by unfold cornerLowerConst; ring))
      (sum_div_mul_norm_sq_le_re_cornerGreen hgeom ho ho' hε₀ hU ha hγ hQ S hS v))
    hε hs hϱ hsep hε' hη ha' hcond hs' hrate₂ hcond₂ hrate₃ hcond₃ hε'' hη'' ha'' hcond'' hs''
    hF hf hg

end Theorem32

end LatticeGauge.Multiscale
