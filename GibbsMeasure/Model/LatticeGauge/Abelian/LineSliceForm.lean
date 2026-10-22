/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineUniformDecay
public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauDecay
public import GibbsMeasure.Mathlib.Analysis.Matrix.InvSqrt.Compression

/-!
# The normalised coarse form of the straight-line minimiser on the unit lattice

For odd `L`, the `k`-step coarse form `Δ_k` (`lineCoarseForm`) normalised by `L^{(4-d)k}` is,
uniformly in `k` and the torus:

* bounded, `⟨B, L^{(4-d)k} Δ_k B⟩ ≤ 16 d (π/2)^{2d+4} ‖B‖²`
  (`dotProduct_smul_lineCoarseForm_mulVec_le`);
* coercive on the fluctuation slice `{Q Z = 0, τ Z = 0}` of one block step,
  `‖Z‖² ≤ c ⟨Z, L^{(4-d)k} Δ_k Z⟩` (`sum_sq_le_dotProduct_smul_lineCoarseForm_mulVec`, from
  `pow_mul_sum_sq_le_of_slice`);
* exponentially local in the torus distance of the sites (`exists_isExpLocal_lineCoarseForm`,
  from `exists_abs_lineCoarseForm_mulVec_single_le`), and symmetric
  (`transpose_lineCoarseForm`).

On the links of a torus, the inverse square root of an exponentially local matrix `T ≥ t₀ > 0`
decays exponentially, uniformly in the torus size (`abs_cfc_inv_sqrt_apply_le_of_isExpLocal`,
MBM1 Lemma 3.1 with the link sums `sum_torusDist_mul_exp_neg_link_le`); so does the inverse
square root `T^{-1/2} P` of a local form `A ≥ t₀` on the range of a local orthogonal projection
`P` (`exists_isExpLocal_compressionInvSqrt_mul`, `T = P A P + (1 - P)`), with constants depending
only on the bounds.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Form

omit [LinearOrder ι] in
/-- The `ℓ¹` torus distance is at most `d` times the sup distance. -/
theorem torusDist_le_card_mul_norm {M : ℕ} (x y : ι → ZMod M) :
    torusDist x y ≤ Fintype.card ι * ‖fun σ ↦ (x σ - y σ).valMinAbs‖ := by
  rw [torusDist, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun σ _ ↦ ?_
  have h := norm_le_pi_norm (fun σ ↦ (x σ - y σ).valMinAbs) σ
  rw [Int.norm_eq_abs] at h
  rw [Nat.cast_natAbs]
  exact_mod_cast h

/-- `t e^{-δ t} ≤ (2 / δ) e^{-δ t / 2}` summed over the links: uniformly in the torus size. -/
theorem sum_torusDist_mul_exp_neg_link_le {M : ℕ} [NeZero M] (x : ι → ZMod M) {δ : ℝ}
    (hδ : 0 < δ) :
    ∑ l : LatticeLink (ι → ZMod M) ι, torusDist x l.site * Real.exp (-(δ * torusDist x l.site)) ≤
      2 / δ * (Fintype.card ι * (2 / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι) := by
  have hpt : ∀ t : ℝ, 0 ≤ t → t * Real.exp (-(δ * t)) ≤ 2 / δ * Real.exp (-(δ / 2 * t)) := by
    intro t ht
    have h1 : δ / 2 * t ≤ Real.exp (δ / 2 * t) := by
      have := Real.add_one_le_exp (δ / 2 * t)
      linarith
    have h2 : Real.exp (-(δ * t)) = Real.exp (-(δ / 2 * t)) * Real.exp (-(δ / 2 * t)) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (-(δ / 2 * t)) * Real.exp (δ / 2 * t) = 1 := by
      rw [← Real.exp_add]; simp
    rw [h2]
    have he := Real.exp_pos (-(δ / 2 * t))
    calc t * (Real.exp (-(δ / 2 * t)) * Real.exp (-(δ / 2 * t)))
        = (2 / δ) * (δ / 2 * t * Real.exp (-(δ / 2 * t))) * Real.exp (-(δ / 2 * t)) := by
          field_simp
      _ ≤ (2 / δ) * (Real.exp (δ / 2 * t) * Real.exp (-(δ / 2 * t))) *
            Real.exp (-(δ / 2 * t)) := by gcongr
      _ = 2 / δ * Real.exp (-(δ / 2 * t)) := by rw [mul_comm (Real.exp (δ / 2 * t)), h3]; ring
  calc ∑ l : LatticeLink (ι → ZMod M) ι, torusDist x l.site * Real.exp (-(δ * torusDist x l.site))
      ≤ ∑ l : LatticeLink (ι → ZMod M) ι, 2 / δ * Real.exp (-(δ / 2 * torusDist x l.site)) :=
        sum_le_sum fun l _ ↦ hpt _ (torusDist_nonneg' _ _)
    _ = 2 / δ * ∑ l : LatticeLink (ι → ZMod M) ι, Real.exp (-(δ / 2 * torusDist x l.site)) := by
        rw [mul_sum]
    _ ≤ _ := by
        gcongr
        exact sum_exp_neg_mul_torusDist_link_le x (by positivity)

/-- **The normalised coarse form is exponentially local, uniformly in odd `L`, `k` and the
torus**: `L^{(4-d)k} |Δ_k (l, l')| ≤ C e^{-γ d(l, l')}` in the torus distance of the sites. -/
theorem exists_isExpLocal_lineCoarseForm :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (L : ℕ) [NeZero L], Odd L → ∀ (k M : ℕ) [NeZero M],
      IsExpLocal (M := M) (fun l : LatticeLink (ι → ZMod M) ι ↦ l.site) (fun l ↦ l.site)
        ((((L : ℝ) ^ k) ^ 4 / ((L : ℝ) ^ k) ^ Fintype.card ι) • lineCoarseForm L M k) C γ := by
  obtain ⟨C, γ, hγ, h⟩ := exists_abs_lineCoarseForm_mulVec_single_le (ι := ι)
  refine ⟨max C 0, γ / (Fintype.card ι + 1), le_max_right _ _, by positivity,
    fun L _ hL k M _ l l' ↦ ?_⟩
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k
  have hentry : lineCoarseForm L M k l l' = (lineCoarseForm L M k *ᵥ Pi.single l' 1) l := by
    simp [mulVec, dotProduct, Pi.single_apply]
  have hb := h L hL k M l'.site l'.dir l.site l.dir
  have hl : (⟨l.site, l.dir⟩ : LatticeLink (ι → ZMod M) ι) = l := rfl
  have hl' : (⟨l'.site, l'.dir⟩ : LatticeLink (ι → ZMod M) ι) = l' := rfl
  rw [hl, hl', ← hentry] at hb
  have hdist : (γ / (Fintype.card ι + 1)) * torusDist l.site l'.site ≤
      γ * ‖fun σ ↦ (l.site σ - l'.site σ).valMinAbs‖ := by
    have h1 := torusDist_le_card_mul_norm l.site l'.site
    have h2 : 0 ≤ ‖fun σ ↦ (l.site σ - l'.site σ).valMinAbs‖ := norm_nonneg _
    have hd : (0 : ℝ) < Fintype.card ι + 1 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    nlinarith [torusDist_nonneg' l.site l'.site]
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity)]
  calc ((L : ℝ) ^ k) ^ 4 / ((L : ℝ) ^ k) ^ Fintype.card ι * |lineCoarseForm L M k l l'|
      ≤ ((L : ℝ) ^ k) ^ 4 / ((L : ℝ) ^ k) ^ Fintype.card ι *
          (C * (((L : ℝ) ^ k) ^ Fintype.card ι / ((L : ℝ) ^ k) ^ 4) *
            Real.exp (-(γ * ‖fun σ ↦ (l.site σ - l'.site σ).valMinAbs‖))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C * Real.exp (-(γ * ‖fun σ ↦ (l.site σ - l'.site σ).valMinAbs‖)) := by
        field_simp
    _ ≤ max C 0 * Real.exp (-(γ / (Fintype.card ι + 1) * torusDist l.site l'.site)) := by
        gcongr
        · exact le_max_left _ _

/-- **The inverse square root of an exponentially local positive matrix on the links decays**,
uniformly in the torus size: if `T ≥ t₀ > 0` and `|T (l, l')| ≤ C e^{-g d(l, l')}`, then
`|T^{-1/2} (l, l')| ≤ √(2 / t₀) e^{-θ d(l, l')}`, `θ = min (g/2) (t₀ / (2 C S))`, for every
`S ≥ (4/g) d (2 / (1 - e^{-g/4}))^d`. -/
theorem abs_cfc_inv_sqrt_apply_le_of_isExpLocal {M : ℕ} [NeZero M]
    {T : Matrix (LatticeLink (ι → ZMod M) ι) (LatticeLink (ι → ZMod M) ι) ℝ} {t₀ C g S : ℝ}
    (ht₀ : 0 < t₀) (hT : (T - t₀ • 1).PosSemidef) (hC : 0 ≤ C) (hg : 0 < g)
    (hloc : IsExpLocal (M := M) (fun l : LatticeLink (ι → ZMod M) ι ↦ l.site) (fun l ↦ l.site)
      T C g)
    (hS : 4 / g * (Fintype.card ι * (2 / (1 - Real.exp (-(g / 4)))) ^ Fintype.card ι) ≤ S)
    (l l' : LatticeLink (ι → ZMod M) ι) :
    |cfc (fun t : ℝ ↦ (√t)⁻¹) T l l'| ≤
      √(2 / t₀) * Real.exp (-(min (g / 2) (t₀ / (2 * C * S)) * torusDist l.site l'.site)) := by
  have hS0 : 0 ≤ S := by
    have := two_div_one_sub_exp_neg_pos (show 0 < g / 4 by positivity)
    exact le_trans (by positivity) hS
  have hsum : ∀ a : LatticeLink (ι → ZMod M) ι, Real.exp (g * 0 / 2) *
      ∑ b : LatticeLink (ι → ZMod M) ι,
        (torusDist a.site b.site + 0) * Real.exp (-(g * torusDist a.site b.site / 2)) ≤ S := by
    intro a
    have h := sum_torusDist_mul_exp_neg_link_le (ι := ι) a.site (show 0 < g / 2 by positivity)
    have e1 : g / 2 / 2 = g / 4 := by ring
    have e2 : 2 / (g / 2) = 4 / g := by field_simp; ring
    rw [e1, e2] at h
    simp only [mul_zero, zero_div, Real.exp_zero, one_mul, add_zero]
    refine le_trans (le_of_eq ?_) (h.trans hS)
    refine sum_congr rfl fun b _ ↦ ?_
    ring_nf
  have key := abs_inv_smul_one_add_apply_le_and_abs_cfc_inv_sqrt_apply_le
    (d := fun a b : LatticeLink (ι → ZMod M) ι ↦ torusDist a.site b.site) (φ := 0)
    ht₀ hT (fun a ↦ torusDist_self _) (fun a b ↦ torusDist_comm _ _)
    (fun a b c ↦ by simpa using torusDist_triangle a.site b.site c.site) hg (fun a b ↦ hloc a b)
    hsum (mul_nonneg hC hS0) l l'
  exact key.2

theorem transpose_lineCoarseForm {L N : ℕ} [NeZero L] [NeZero N] (k : ℕ) :
    (lineCoarseForm (ι := ι) L N k)ᵀ = lineCoarseForm L N k := by
  simp only [lineCoarseForm, coarseForm, transpose_mul, transpose_transpose, Matrix.mul_assoc]

omit [LinearOrder ι] in
/-- The identity is exponentially local at every rate. -/
theorem isExpLocal_one {M : ℕ} {I : Type*} [DecidableEq I] (p : I → ι → ZMod M) (α : ℝ) :
    IsExpLocal p p (1 : Matrix I I ℝ) 1 α := fun i j ↦ by
  by_cases h : i = j
  · subst h; simp [torusDist_self]
  · rw [one_apply_ne h, abs_zero]; positivity

/-- **The normalised coarse form is bounded**, uniformly in `k` and the torus:
`⟨B, L^{(4-d)k} Δ_k B⟩ ≤ 16 d (π/2)^{2d+4} ‖B‖²`. -/
theorem dotProduct_smul_lineCoarseForm_mulVec_le {L N : ℕ} [NeZero L] [NeZero N] (k : ℕ)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    B ⬝ᵥ (((((L : ℝ) ^ k) ^ 4 / ((L : ℝ) ^ k) ^ Fintype.card ι) • lineCoarseForm L N k) *ᵥ B) ≤
      16 * Fintype.card ι * (Real.pi / 2) ^ (2 * Fintype.card ι + 4) * (B ⬝ᵥ B) := by
  have h := pow_mul_sum_sq_curl_lineLandauMinimizer_le_sum_sq (L := L) (N := N) k B
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_lineCoarseForm_mulVec]
  have e1 : (L : ℝ) ^ (4 * k) = ((L : ℝ) ^ k) ^ 4 := by rw [← pow_mul, mul_comm]
  have e2 : (L : ℝ) ^ (Fintype.card ι * k) = ((L : ℝ) ^ k) ^ Fintype.card ι := by
    rw [← pow_mul, mul_comm]
  rw [e1, e2] at h
  simp only [← sq] at h ⊢
  have hBB : B ⬝ᵥ B = ∑ c, B c ^ 2 := by simp [dotProduct, sq]
  rw [hBB]
  have hpos : (0 : ℝ) < ((L : ℝ) ^ k) ^ Fintype.card ι := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  linarith

/-- **The normalised coarse form is coercive on the slice**, uniformly in `k` and the torus:
for `Q Z = 0`, `τ Z = 0`, `‖Z‖² ≤ c ⟨Z, L^{(4-d)k} Δ_k Z⟩`, `c = sliceCurlConstant L d`. -/
theorem sum_sq_le_dotProduct_smul_lineCoarseForm_mulVec {L N : ℕ} [NeZero L] [NeZero N] (k : ℕ)
    {Z : LatticeLink (ι → ZMod (L * N)) ι → ℝ} (hQ : torusLineAverage L N Z = 0)
    (hτ : torusAxialAverage L N Z = 0) :
    Z ⬝ᵥ Z ≤ sliceCurlConstant L (Fintype.card ι) * (Z ⬝ᵥ
      (((((L : ℝ) ^ k) ^ 4 / ((L : ℝ) ^ k) ^ Fintype.card ι) • lineCoarseForm L (L * N) k) *ᵥ
        Z)) := by
  have h := pow_mul_sum_sq_le_of_slice (L := L) (N := N) k hQ hτ
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_lineCoarseForm_mulVec]
  have e1 : (L : ℝ) ^ (4 * k) = ((L : ℝ) ^ k) ^ 4 := by rw [← pow_mul, mul_comm]
  have e2 : (L : ℝ) ^ (Fintype.card ι * k) = ((L : ℝ) ^ k) ^ Fintype.card ι := by
    rw [← pow_mul, mul_comm]
  rw [e1, e2] at h
  simp only [← sq] at h ⊢
  have hZZ : Z ⬝ᵥ Z = ∑ l, Z l ^ 2 := by simp [dotProduct, sq]
  rw [hZZ]
  have hpos : (0 : ℝ) < ((L : ℝ) ^ k) ^ Fintype.card ι := by positivity
  rw [div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hpos]
  linarith

end Form

section LinkLocal

variable {M : ℕ} [NeZero M]

/-- Products of exponentially local matrices on the links of a torus. -/
theorem IsExpLocal.mul_link
    {F G : Matrix (LatticeLink (ι → ZMod M) ι) (LatticeLink (ι → ZMod M) ι) ℝ} {a b α β : ℝ}
    (hF : IsExpLocal (M := M) (fun l : LatticeLink (ι → ZMod M) ι ↦ l.site) (fun l ↦ l.site) F a α)
    (hG : IsExpLocal (M := M) (fun l : LatticeLink (ι → ZMod M) ι ↦ l.site) (fun l ↦ l.site) G b β)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 < α) (hβ : 0 < β) :
    IsExpLocal (M := M) (fun l : LatticeLink (ι → ZMod M) ι ↦ l.site) (fun l ↦ l.site) (F * G)
      (a * b * (Fintype.card ι * (2 / (1 - Real.exp (-(min α β / 2)))) ^ Fintype.card ι))
      (min α β / 2) :=
  hF.mul hG ha hb hα.le hβ.le fun l ↦
    sum_exp_neg_mul_torusDist_link_le l.site (by positivity)

/-- **The inverse square root of a local form on the range of a local projection is local**,
with constants depending only on the bounds: for an orthogonal projection `P` and a symmetric `A`
with `A ≥ t₀` on `ran P`, both exponentially local on the links, `T^{-1/2} P`
(`T = P A P + (1 - P)`, `Matrix.compressionInvSqrt`) is exponentially local, uniformly in the
torus size. -/
theorem exists_isExpLocal_compressionInvSqrt_mul {t₀ a α c γ : ℝ} (ht₀ : 0 < t₀) (ha : 0 ≤ a)
    (hα : 0 < α) (hc : 0 ≤ c) (hγ : 0 < γ) :
    ∃ C' γ' : ℝ, 0 ≤ C' ∧ 0 < γ' ∧ ∀ (M : ℕ) [NeZero M]
      (P A : Matrix (LatticeLink (ι → ZMod M) ι) (LatticeLink (ι → ZMod M) ι) ℝ),
      Pᵀ = P → P * P = P → Aᵀ = A → (∀ v, P *ᵥ v = v → t₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) →
      IsExpLocal (M := M) (fun l : LatticeLink (ι → ZMod M) ι ↦ l.site) (fun l ↦ l.site) P c γ →
      IsExpLocal (M := M) (fun l : LatticeLink (ι → ZMod M) ι ↦ l.site) (fun l ↦ l.site) A a α →
      IsExpLocal (M := M) (fun l : LatticeLink (ι → ZMod M) ι ↦ l.site) (fun l ↦ l.site)
        (compressionInvSqrt P A * P) C' γ' := by
  set d := Fintype.card ι
  set κ : ℝ → ℝ := fun r ↦ d * (2 / (1 - Real.exp (-r))) ^ d with hκ
  have hκ0 : ∀ r, 0 < r → 0 ≤ κ r := fun r hr ↦ by
    have := two_div_one_sub_exp_neg_pos hr
    simp only [hκ]; positivity
  set r1 := min γ α / 2
  have hr1 : 0 < r1 := by positivity
  set c1 := c * a * κ r1
  set r2 := min r1 γ / 2
  have hr2 : 0 < r2 := by positivity
  set c2 := c1 * c * κ r2
  set r3 := min r2 γ
  have hr3 : 0 < r3 := lt_min hr2 hγ
  set cT := c2 + (1 + c)
  have hc1 : 0 ≤ c1 := by have := hκ0 r1 hr1; positivity
  have hc2 : 0 ≤ c2 := by have := hκ0 r2 hr2; positivity
  have hcT : 0 < cT := by positivity
  set tt := min t₀ 1
  have htt : 0 < tt := lt_min ht₀ one_pos
  set S0 : ℝ := 4 / r3 * (d * (2 / (1 - Real.exp (-(r3 / 4)))) ^ d) + 1
  have hS0 : 0 < S0 := by
    have := two_div_one_sub_exp_neg_pos (show 0 < r3 / 4 by positivity)
    positivity
  set θ := min (r3 / 2) (tt / (2 * cT * S0))
  have hθ : 0 < θ := lt_min (by positivity) (by positivity)
  set cS := √(2 / tt)
  refine ⟨cS * c * κ (min θ γ / 2), min θ γ / 2, ?_, by positivity,
    fun M _ P A hPt hP hAt hA hPl hAl ↦ ?_⟩
  · have := hκ0 (min θ γ / 2) (by positivity); positivity
  have hPA := hPl.mul_link hAl hc ha hγ hα
  have hPAP := hPA.mul_link hPl hc1 hc hr1 hγ
  have h1P := (isExpLocal_one (M := M) (fun l : LatticeLink (ι → ZMod M) ι ↦ l.site) γ).sub hPl
    zero_le_one hc
  have hT := hPAP.add h1P hc2 (by positivity)
  rw [min_self] at hT
  have hTpos := posSemidef_compression_sub hPt hP hAt hA
  have hSl : IsExpLocal (M := M) (fun l : LatticeLink (ι → ZMod M) ι ↦ l.site) (fun l ↦ l.site)
      (compressionInvSqrt P A) cS θ := fun l l' ↦
    abs_cfc_inv_sqrt_apply_le_of_isExpLocal htt hTpos hcT.le hr3 hT (le_add_of_nonneg_right
      zero_le_one) l l'
  exact hSl.mul_link hPl (Real.sqrt_nonneg _) hc hθ hγ

end LinkLocal

end LatticeGauge.Abelian
