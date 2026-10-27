/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauGreen
public import GibbsMeasure.Model.LatticeGauge.LandauKernelCoercive

/-!
# The Landau propagator of block means decays at the block scale, uniformly in the level

On the fine torus `(ℤ/L^k N)^ι` (`d = #ι`, `L` odd, `L ≥ 3`) with blocks of side `ℓ = L^k`, the
Landau form `𝒜 = curlᵀ curl + ∇ R ∇ᵀ + a ℓ^{d-4} QᵀQ` of the straight-line average and the block
mean (`lineLandauForm`, T. Bałaban, CMP 95 (1984), 17, (1.69), in the units of the fine lattice)
has the weighted `L²` decay of its inverse at the scale `ℓ`
(`exists_abs_dotProduct_inv_lineLandauForm_mulVec_le`): there are `γ, ε > 0` depending on `d`,
`L` and `a` only such that for every weight `w` on the links with
`|w l - w l'| ≤ (ε / ℓ) d(l, l')`,

  `|⟨g, 𝒜⁻¹ f⟩| ≤ 2 (∑ (e^{-w} |g|)² ℓ² / γ)^{1/2} (∑ (e^{w} |f|)² ℓ² / γ)^{1/2}`.

This is the `L²` part of CMP 95 Proposition 1.2 ((1.124)–(1.126)) at `U = 1`, uniformly in `k`.

**Proof** (Combes–Thomas, `Matrix.norm_star_dotProduct_inv_mulVec_le_of_weighted_exp`). The lower
bound `γ ℓ⁻² ‖x‖² ≤ ⟨x, 𝒜 x⟩` is (1.90) (`landauCoercivityConst_mul_le_landauFormOf`). The
conjugation cost splits along `𝒜 = linkDiag (∇ᵀ∇) + (𝒜 - linkDiag (∇ᵀ∇))`: the componentwise
Laplacian is a Gram matrix of nearest-neighbour rows (`sum_abs_toMatrix'_gradient_apply_le`,
`sum_abs_toMatrix'_gradient_apply_le_col`; `Matrix.sum_cosh_sub_one_mul_abs_transpose_mul_le`),
and the rest has entries `C ℓ^{-2-d} e^{-δ d / ℓ}`
(`exists_abs_lineLandauForm_sub_linkDiag_apply_le`), whose cost is
`Matrix.sum_cosh_sub_one_mul_norm_le_of_decay` with the exponential sums at the range `ℓ`
(`sum_exp_neg_div_mul_torusDist_le`). Both are `O(ε² ℓ⁻²)`.
-/

@[expose] public section

open Finset Matrix Function

namespace LatticeGauge.Abelian

/-! ### The entries of the gradient -/

section Gradient

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]

/-- The entries of the gradient: `∇(l, x) = [x = l.site + e_μ] - [x = l.site]`. -/
theorem toMatrix'_gradient_apply (l : LatticeLink (ι → ZMod M) ι) (x : ι → ZMod M) :
    LinearMap.toMatrix' (gradient (X := ι → ZMod M) (ι := ι) (Pi.single · 1)) l x =
      (if l.site + Pi.single l.dir 1 = x then 1 else 0) - (if l.site = x then 1 else 0) := by
  rw [LinearMap.toMatrix'_apply, gradient_apply]
  simp only [LatticeLink.target, Pi.single_apply]

theorem abs_toMatrix'_gradient_apply_le (l : LatticeLink (ι → ZMod M) ι) (x : ι → ZMod M) :
    |LinearMap.toMatrix' (gradient (X := ι → ZMod M) (ι := ι) (Pi.single · 1)) l x| ≤
      (if l.site + Pi.single l.dir 1 = x then 1 else 0) + (if l.site = x then 1 else 0) := by
  rw [toMatrix'_gradient_apply]
  refine (abs_sub _ _).trans ?_
  gcongr <;> split_ifs <;> norm_num

/-- A row of the gradient has absolute sum at most `2`. -/
theorem sum_abs_toMatrix'_gradient_apply_le (l : LatticeLink (ι → ZMod M) ι) :
    ∑ x, |LinearMap.toMatrix' (gradient (X := ι → ZMod M) (ι := ι) (Pi.single · 1)) l x| ≤ 2 := by
  refine (sum_le_sum fun x _ ↦ abs_toMatrix'_gradient_apply_le l x).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_ite_eq, sum_ite_eq]
  simp only [mem_univ, ↓reduceIte]
  norm_num

/-- A column of the gradient has absolute sum at most `2 d`. -/
theorem sum_abs_toMatrix'_gradient_apply_le_col (x : ι → ZMod M) :
    ∑ l, |LinearMap.toMatrix' (gradient (X := ι → ZMod M) (ι := ι) (Pi.single · 1)) l x| ≤
      2 * Fintype.card ι := by
  refine (sum_le_sum fun l _ ↦ abs_toMatrix'_gradient_apply_le l x).trans (le_of_eq ?_)
  rw [sum_latticeLink_eq]
  have h : ∀ μ : ι, ∑ y : ι → ZMod M,
      ((if y + Pi.single μ 1 = x then (1 : ℝ) else 0) + (if y = x then 1 else 0)) = 2 := fun μ ↦ by
    rw [sum_add_distrib, sum_ite_eq']
    simp only [mem_univ, ↓reduceIte]
    rw [sum_eq_single (x - Pi.single μ 1)
      (fun y _ hy ↦ ite_eq_right_iff.2 fun h ↦ absurd (eq_sub_of_add_eq h) hy) (by simp)]
    simp only [sub_add_cancel, ↓reduceIte]
    norm_num
  simp only [h, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- A row of the gradient meets only the two ends of its link. -/
theorem eq_or_eq_of_toMatrix'_gradient_apply_ne_zero {l : LatticeLink (ι → ZMod M) ι}
    {x : ι → ZMod M}
    (h : LinearMap.toMatrix' (gradient (X := ι → ZMod M) (ι := ι) (Pi.single · 1)) l x ≠ 0) :
    x = l.site + Pi.single l.dir 1 ∨ x = l.site := by
  rw [toMatrix'_gradient_apply] at h
  by_contra hx
  rw [not_or] at hx
  rw [ite_eq_right_iff.2 fun h ↦ absurd h.symm hx.1,
    ite_eq_right_iff.2 fun h ↦ absurd h.symm hx.2, sub_zero] at h
  exact h rfl

/-- Two sites met by one row of the gradient are at torus distance at most `1`. -/
theorem torusDist_le_one_of_toMatrix'_gradient_apply_ne_zero {l : LatticeLink (ι → ZMod M) ι}
    {x x' : ι → ZMod M}
    (h : LinearMap.toMatrix' (gradient (X := ι → ZMod M) (ι := ι) (Pi.single · 1)) l x ≠ 0)
    (h' : LinearMap.toMatrix' (gradient (X := ι → ZMod M) (ι := ι) (Pi.single · 1)) l x' ≠ 0) :
    torusDist x x' ≤ 1 := by
  have h1 := torusDist_add_single_le l.site l.dir
  rcases eq_or_eq_of_toMatrix'_gradient_apply_ne_zero h with rfl | rfl <;>
    rcases eq_or_eq_of_toMatrix'_gradient_apply_ne_zero h' with rfl | rfl
  · rw [torusDist_self]; norm_num
  · rw [torusDist_comm]; exact h1
  · exact h1
  · rw [torusDist_self]; norm_num

end Gradient

/-! ### The weighted `L²` decay -/

section Decay

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (ι) in
/-- **The Landau propagator of block means decays at the block scale** (CMP 95 (1984),
Proposition 1.2, `L²` part, at `U = 1`, uniformly in the level): for odd `L ≥ 3` and `a > 0` there
are `γ, ε > 0` such that for every `k`, `N`, every weight `w` on the links with
`|w l - w l'| ≤ (ε / ℓ) d(l, l')`, `ℓ = L^k`, and all `f`, `g`,
`|⟨g, 𝒜⁻¹ f⟩| ≤ 2 (∑ (e^{-w} |g|)² / (γ ℓ⁻²))^{1/2} (∑ (e^{w} |f|)² / (γ ℓ⁻²))^{1/2}`. -/
theorem exists_abs_dotProduct_inv_lineLandauForm_mulVec_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) :
    ∃ γ ε : ℝ, 0 < γ ∧ 0 < ε ∧ ∀ (k N : ℕ) [NeZero N]
      (w : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ),
      (∀ l l', |w l - w l'| ≤ ε / (L : ℝ) ^ k * torusDist l.site l'.site) →
      ∀ f g : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ,
        |g ⬝ᵥ ((lineLandauForm ι (L ^ k) N a)⁻¹ *ᵥ f)| ≤
          2 * (Real.sqrt (∑ l, (Real.exp (-w l) * |g l|) ^ 2 / (γ / ((L : ℝ) ^ k) ^ 2)) *
            Real.sqrt (∑ l, (Real.exp (w l) * |f l|) ^ 2 / (γ / ((L : ℝ) ^ k) ^ 2))) := by
  classical
  obtain ⟨CZ, δZ, hCZ, hδZ, hZ⟩ := exists_abs_lineLandauForm_sub_linkDiag_apply_le ι hL hLo ha
  set γ := landauCoercivityConst ι a
  have hγ : 0 < γ := landauCoercivityConst_pos ι a
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  set η := δZ / 4
  have hη : 0 < η := by positivity
  set c := δZ / 2
  have hc : 0 < c := by positivity
  set T := (2 * (1 + c) / c) ^ Fintype.card ι
  have hT : 0 ≤ T := by positivity
  set K₀ := 2 * d * Real.exp 1 + CZ * d * T / η ^ 2
  have hK₀ : 0 ≤ K₀ := by positivity
  set ε := min (min 1 η) (γ / (2 * (K₀ + γ)))
  have hε : 0 < ε := lt_min (lt_min one_pos hη) (by positivity)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hεη : ε ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hεγ : ε ≤ γ / (2 * (K₀ + γ)) := min_le_right _ _
  have hεK : ε ^ 2 * K₀ ≤ γ / 2 := by
    have h1 : ε ^ 2 ≤ ε := by nlinarith
    calc ε ^ 2 * K₀ ≤ γ / (2 * (K₀ + γ)) * K₀ := by
          gcongr
          exact h1.trans hεγ
      _ ≤ γ / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  refine ⟨γ, ε, hγ, hε, fun k N _ w hw f g ↦ ?_⟩
  set ℓ : ℝ := (L : ℝ) ^ k
  have hℓ : 0 < ℓ := by positivity
  have hℓ1 : 1 ≤ ℓ := one_le_pow₀ (by exact_mod_cast NeZero.pos L)
  have hcast : ((L ^ k : ℕ) : ℝ) = ℓ := by push_cast; rfl
  set 𝒜 := lineLandauForm ι (L ^ k) N a
  set D := LinearMap.toMatrix' (gradient (X := ι → ZMod (L ^ k * N)) (ι := ι) (Pi.single · 1))
  set Γ : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ := fun _ ↦ γ / ℓ ^ 2
  have hΓ : ∀ l, 0 < Γ l := fun _ ↦ by positivity
  -- the lower bound
  have ha' : 0 < a * ((L ^ k : ℕ) : ℝ) ^ Fintype.card ι / ((L ^ k : ℕ) : ℝ) ^ 4 := by
    rw [hcast]
    positivity
  have hH : 𝒜.IsHermitian :=
    ((isAveragedComplex_torusLineAverage (ι := ι) (L := L ^ k) (N := N)).posDef_landauFormOf
      ha').isHermitian
  have hlow : ∀ v : LatticeLink (ι → ZMod (L ^ k * N)) ι → ℝ,
      ∑ l, Γ l * ‖v l‖ ^ 2 ≤ RCLike.re (star v ⬝ᵥ (𝒜 *ᵥ v)) := fun v ↦ by
    have h := landauCoercivityConst_mul_le_landauFormOf (ℓ := L ^ k) (N := N) (ι := ι) ha v
    have h0 := Matrix.dotProduct_laplacianFormOf_zero_mulVec_nonneg (curlMatrix ι (L ^ k * N)) D
      (LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)) v
    rw [hcast] at h
    simp only [Γ, Real.norm_eq_abs, sq_abs, star_trivial, RCLike.re_to_real]
    have hvv : v ⬝ᵥ v = ∑ l, v l ^ 2 := by simp [dotProduct, sq]
    rw [← mul_sum, div_mul_eq_mul_div, ← hvv]
    calc γ * (v ⬝ᵥ v) / ℓ ^ 2 = γ * ((ℓ ^ 2)⁻¹ * (v ⬝ᵥ v)) := by ring
      _ ≤ γ * ((ℓ ^ 2)⁻¹ * (v ⬝ᵥ v) + v ⬝ᵥ (laplacianFormOf (curlMatrix ι (L ^ k * N)) D
            (LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N)) 0 *ᵥ v)) := by
          gcongr
          linarith
      _ ≤ v ⬝ᵥ (𝒜 *ᵥ v) := by
          have h𝒜 : 𝒜 = landauFormOf (curlMatrix ι (L ^ k * N)) D
              (LinearMap.toMatrix' (torusLineAverage (ι := ι) (L ^ k) N))
              (LinearMap.toMatrix' (torusSiteAverage (ι := ι) (L ^ k) N))
              (a * ℓ ^ Fintype.card ι / ℓ ^ 4) := by
            simp only [𝒜, lineLandauForm, hcast, D]
          rw [h𝒜]
          exact h
  -- the cost of the componentwise Laplacian
  have hlap : ∀ l, ∑ l', (Real.cosh (w l - w l') - 1) * |linkDiag ι (Dᵀ * D) l l'| ≤
      2 * d * Real.exp 1 * ε ^ 2 / ℓ ^ 2 := fun l ↦ by
    have hsum : ∑ l', (Real.cosh (w l - w l') - 1) * |linkDiag ι (Dᵀ * D) l l'| =
        ∑ x', (Real.cosh (w l - w ⟨x', l.dir⟩) - 1) * |(Dᵀ * D) l.site x'| := by
      rw [sum_latticeLink_eq, sum_eq_single l.dir]
      · refine sum_congr rfl fun x' _ ↦ ?_
        rw [linkDiag_apply, ite_eq_left_iff.2 fun h ↦ absurd rfl h]
      · intro μ _ hμ
        refine sum_eq_zero fun x' _ ↦ ?_
        rw [linkDiag_apply, ite_eq_right_iff.2 fun h ↦ absurd h.symm hμ, abs_zero, mul_zero]
      · simp
    have hb : ∀ l₀ x x', D l₀ x ≠ 0 → D l₀ x' ≠ 0 →
        |w ⟨x, l.dir⟩ - w ⟨x', l.dir⟩| ≤ ε / ℓ := fun l₀ x x' h h' ↦ by
      refine (hw _ _).trans ?_
      have := torusDist_le_one_of_toMatrix'_gradient_apply_ne_zero h h'
      calc ε / ℓ * torusDist x x' ≤ ε / ℓ * 1 := by gcongr
        _ = ε / ℓ := mul_one _
    have hcost := Matrix.sum_cosh_sub_one_mul_abs_transpose_mul_le D
      (fun x ↦ w ⟨x, l.dir⟩) (c := ε / ℓ) (R := 2) (C := 2 * Fintype.card ι) (by norm_num)
      sum_abs_toMatrix'_gradient_apply_le sum_abs_toMatrix'_gradient_apply_le_col hb l.site
    rw [hsum]
    refine hcost.trans ?_
    have hcosh := Real.cosh_sub_one_le_mul_exp (ε / ℓ)
    have hεℓ : |ε / ℓ| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one hℓ]
      linarith
    have he : Real.exp |ε / ℓ| ≤ Real.exp 1 := Real.exp_le_exp.2 hεℓ
    calc (Real.cosh (ε / ℓ) - 1) * 2 * (2 * (Fintype.card ι : ℝ))
        ≤ (ε / ℓ) ^ 2 / 2 * Real.exp 1 * 2 * (2 * d) := by
          gcongr
          exact hcosh.trans (by gcongr)
      _ = 2 * d * Real.exp 1 * ε ^ 2 / ℓ ^ 2 := by field_simp
  -- the cost of the rest
  set Z := 𝒜 - linkDiag ι (Dᵀ * D)
  have hrest : ∀ l, ∑ l', (Real.cosh (w l - w l') - 1) * ‖Z l l'‖ ≤
      CZ * d * T / η ^ 2 * ε ^ 2 / ℓ ^ 2 := fun l ↦ by
    have h := Matrix.sum_cosh_sub_one_mul_norm_le_of_decay (𝕜 := ℝ) (K := Z) (μ := fun _ ↦ 1)
      (δ := fun l l' ↦ torusDist l.site l'.site / ℓ) (w := w)
      (C := CZ / (ℓ ^ 2 * ℓ ^ Fintype.card ι)) (A := 1) (ε := δZ) (κ := 0) (ε' := ε) (η := η)
      (S₀ := d * T * ℓ ^ Fintype.card ι)
      (fun _ _ ↦ div_nonneg (torusDist_nonneg' _ _) hℓ.le) (fun _ ↦ zero_le_one) (by positivity)
      hη
      (fun l l' ↦ by
        rw [Real.norm_eq_abs, mul_one, mul_one]
        refine (hZ k N l l').trans (le_of_eq ?_)
        congr 2
        ring)
      (fun _ _ ↦ by simp)
      (fun l l' ↦ by
        refine (hw l l').trans (le_of_eq ?_)
        ring)
      (fun l ↦ by
        rw [sum_latticeLink_eq]
        have hx : ∀ μ : ι, ∑ y : ι → ZMod (L ^ k * N),
            Real.exp (-((δZ - 0 - ε - η) * (torusDist l.site y / ℓ))) ≤
              T * ℓ ^ Fintype.card ι := fun μ ↦ by
          refine le_trans (sum_le_sum fun y _ ↦ Real.exp_le_exp.2 ?_)
            (sum_exp_neg_div_mul_torusDist_le l.site hc hℓ1)
          have h0 : 0 ≤ torusDist l.site y := torusDist_nonneg' _ _
          have hcδ : c ≤ δZ - 0 - ε - η := by simp only [c, η] at hεη ⊢; linarith
          rw [neg_le_neg_iff, div_mul_eq_mul_div, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right hcδ (div_nonneg h0 hℓ.le)
        calc ∑ μ : ι, ∑ y, Real.exp (-((δZ - 0 - ε - η) * (torusDist l.site y / ℓ)))
            ≤ ∑ _μ : ι, T * ℓ ^ Fintype.card ι := sum_le_sum fun μ _ ↦ hx μ
          _ = d * T * ℓ ^ Fintype.card ι := by
              rw [sum_const, card_univ, nsmul_eq_mul]
              ring)
      l
    refine h.trans (le_of_eq ?_)
    field_simp
  -- the conjugation
  have hconj :=
    Matrix.re_dotProduct_mulVec_sub_le_re_dotProduct_exp_conj_mulVec_of_isHermitian_weighted
    (𝕜 := ℝ) hH (Γ := Γ) (s := 1 / 2) (a := w) (fun l ↦ by
      have hsplit : ∀ l', ‖𝒜 l l'‖ ≤ |linkDiag ι (Dᵀ * D) l l'| + ‖Z l l'‖ := fun l' ↦ by
        have : 𝒜 l l' = linkDiag ι (Dᵀ * D) l l' + Z l l' := by
          simp only [Z, Matrix.sub_apply]
          ring
        rw [this, Real.norm_eq_abs, Real.norm_eq_abs]
        exact abs_add_le _ _
      calc ∑ l', (Real.cosh (w l - w l') - 1) * ‖𝒜 l l'‖
          ≤ ∑ l', ((Real.cosh (w l - w l') - 1) * |linkDiag ι (Dᵀ * D) l l'| +
              (Real.cosh (w l - w l') - 1) * ‖Z l l'‖) := by
            refine sum_le_sum fun l' _ ↦ ?_
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (hsplit l')
              (by linarith [Real.one_le_cosh (w l - w l')])
        _ ≤ 2 * d * Real.exp 1 * ε ^ 2 / ℓ ^ 2 + CZ * d * T / η ^ 2 * ε ^ 2 / ℓ ^ 2 := by
            rw [sum_add_distrib]
            exact add_le_add (hlap l) (hrest l)
        _ = ε ^ 2 * K₀ / ℓ ^ 2 := by simp only [K₀]; ring
        _ ≤ γ / 2 / ℓ ^ 2 := by gcongr
        _ = 1 / 2 * Γ l := by simp only [Γ]; ring)
  have hmain := Matrix.norm_star_dotProduct_inv_mulVec_le_of_weighted_exp hΓ hlow
    (by norm_num : (1 / 2 : ℝ) < 1) hconj f g
  simp only [star_trivial, Real.norm_eq_abs, Γ] at hmain
  refine hmain.trans (le_of_eq ?_)
  norm_num

end Decay

end LatticeGauge.Abelian
