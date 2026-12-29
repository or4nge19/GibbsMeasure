/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.SaddlePoint
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.EquivariantSplit
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.DotProductReal

/-!
# The Landau projection and the Landau slice, with uniform bounds

Let `D : Λ → n` be the gauge directions, `Δ = DᵀD`, and `T : Λ → B` an average of gauge functions
with a right inverse `J` (`T J = 1`). The **Landau projection** is the orthogonal projection `R`
onto `Δ (ker T)`; the **Landau slice projection** is `P_L x = x - D λ`, `λ ∈ ker T`,
`Δ λ = R Dᵀ x`. On the scale `m`, with the scalar data

  `‖T‖ ≤ 1`, `‖J‖ ≤ J₀`, `‖D J‖ ≤ J₁ / m`, `‖Δ J‖ ≤ J₂ / m²`, `‖f‖ ≤ P m ‖D f‖` on `ker T`,

both are bounded uniformly in `m` (T. Bałaban, CMP 99 (1985), 389, (3.26); rs21 §8):

* `Matrix.exists_projection_laplacian_landau`: `R = 1 - G Tᵀ K⁻¹ T G`, `G = (Δ + m⁻² TᵀT)⁻¹`,
  `K = T G² Tᵀ`, fixes `Δ (ker T)`, has range in it and kills its orthogonal; and for every `x`
  the Landau representative `x - D λ` is within `C_L` of every gauge representative `x - D ν`,
  `ν ∈ ker T`, with `‖D λ‖ ≤ P m ‖R Dᵀ x‖`. Here `G ≥ (C_G m²)⁻¹`, `K ≥ m⁴ / C_J`,
  `C_G = 4 P² (1 + J₁²) + 2 J₀² + 1`, `C_J = 2 (J₂² + 1)`, `C_L = 6 + 4 C_G⁴ C_J²`;
* `Matrix.exists_projection_laplacian_forall_le_gaugeFixed`: **the gauge-fixed form is coercive as
  soon as the gauge-invariant energy `S` is coercive on the orthogonal of the gauge directions**:
  if `m⁻² ‖z‖² ≤ C_s S z` for `z ⊥ D (ker T)` and `S (x - D ν) = S x` for `ν ∈ ker T` (then
  `S ≥ 0`), then `m⁻² ‖x‖² ≤ (2 C_L C_s + 2 P²) (S x + ‖R Dᵀ x‖²)` (rs21 §9);
* `Matrix.inv_sq_mul_dotProduct_le_of_forall_exists_dist`: **the slice coercivity from the
  distance to the gauge directions** (rs21 (7.4)): the distance estimate (6.5) and the curl form
  of the Hessian (7.1) give `m⁻² ‖z‖² ≤ 4 C_d (zᵀ H z + m⁻² W z)` on the orthogonal of `D (ker T)`.

Norms are the Euclidean ones, written as squares `v ⬝ᵥ v`.
-/

@[expose] public section

open Matrix

namespace Matrix

variable {n Λ B : Type*} [Fintype n] [Fintype Λ] [Fintype B]

/-! ### Squared-norm inequalities -/

section Square

/-- If `‖u‖² ≤ a ⟪u, h⟫` then `‖u‖² ≤ a² ‖h‖²`. -/
theorem dotProduct_self_le_of_le_mul {u h : n → ℝ} {a : ℝ}
    (H : u ⬝ᵥ u ≤ a * (u ⬝ᵥ h)) : u ⬝ᵥ u ≤ a ^ 2 * (h ⬝ᵥ h) := by
  have hp := dotProduct_self_nonneg u
  have h1 : (u ⬝ᵥ u) * (u ⬝ᵥ u) ≤ (u ⬝ᵥ u) * (a ^ 2 * (h ⬝ᵥ h)) := by
    calc (u ⬝ᵥ u) * (u ⬝ᵥ u) ≤ (a * (u ⬝ᵥ h)) * (a * (u ⬝ᵥ h)) := mul_self_le_mul_self hp H
      _ = a ^ 2 * (u ⬝ᵥ h) ^ 2 := by ring
      _ ≤ a ^ 2 * ((u ⬝ᵥ u) * (h ⬝ᵥ h)) :=
          mul_le_mul_of_nonneg_left (sq_dotProduct_le u h) (sq_nonneg a)
      _ = (u ⬝ᵥ u) * (a ^ 2 * (h ⬝ᵥ h)) := by ring
  rcases hp.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (sq_nonneg a) (dotProduct_self_nonneg h)
  · exact le_of_mul_le_mul_left h1 h0

/-- `‖Mᵀ g‖² ≤ c ‖g‖²` from `‖M f‖² ≤ c ‖f‖²`. -/
theorem transpose_mulVec_dotProduct_le {M : Matrix B Λ ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ f, (M *ᵥ f) ⬝ᵥ (M *ᵥ f) ≤ c * (f ⬝ᵥ f)) (g : B → ℝ) :
    (Mᵀ *ᵥ g) ⬝ᵥ (Mᵀ *ᵥ g) ≤ c * (g ⬝ᵥ g) := by
  set w := Mᵀ *ᵥ g
  have hw : w ⬝ᵥ w = (M *ᵥ w) ⬝ᵥ g := by
    rw [dotProduct_comm (M *ᵥ w), ← dotProduct_transpose_mulVec, transpose_transpose]
  have h1 : (w ⬝ᵥ w) ^ 2 ≤ c * (w ⬝ᵥ w) * (g ⬝ᵥ g) := by
    calc (w ⬝ᵥ w) ^ 2 = ((M *ᵥ w) ⬝ᵥ g) ^ 2 := by rw [hw]
      _ ≤ ((M *ᵥ w) ⬝ᵥ (M *ᵥ w)) * (g ⬝ᵥ g) := sq_dotProduct_le _ _
      _ ≤ c * (w ⬝ᵥ w) * (g ⬝ᵥ g) :=
          mul_le_mul_of_nonneg_right (hM w) (dotProduct_self_nonneg g)
  have hp := dotProduct_self_nonneg w
  rcases hp.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hc (dotProduct_self_nonneg g)
  · nlinarith

end Square


/-! ### The Landau projection -/

section Landau

variable [DecidableEq B]

/-- **The Landau projection and the Landau slice are bounded uniformly in the scale** (rs21 §8;
T. Bałaban, CMP 99 (1985), 389, (3.26)): for gauge directions `D`, an average `T` of gauge
functions with right inverse `J`, and the scalar data `‖T‖ ≤ 1`, `‖J‖ ≤ J₀`, `‖D J‖ ≤ J₁ / m`,
`‖DᵀD J‖ ≤ J₂ / m²` and the Poincaré inequality `‖f‖ ≤ P m ‖D f‖` on `ker T`, there is a
projection `R` fixing the Laplacians `DᵀD μ`, `T μ = 0`, with range among them and killing their
orthogonal (the orthogonal projection onto `DᵀD (ker T)`), such that for every `x` the Landau
representative `x - D w`, `T w = 0`, `DᵀD w = R Dᵀ x`, is within `C_L` of every gauge
representative `x - D ν`, `T ν = 0`, and `‖D w‖ ≤ P m ‖R Dᵀ x‖`. -/
theorem exists_projection_laplacian_landau (D : Matrix n Λ ℝ) (T : Matrix B Λ ℝ)
    (J : Matrix Λ B ℝ) {m P J₀ J₁ J₂ : ℝ} (hm : 0 < m) (hTJ : T * J = 1)
    (hT : ∀ f, (T *ᵥ f) ⬝ᵥ (T *ᵥ f) ≤ f ⬝ᵥ f)
    (hJ : ∀ g, (J *ᵥ g) ⬝ᵥ (J *ᵥ g) ≤ J₀ ^ 2 * (g ⬝ᵥ g))
    (hDJ : ∀ g, (D *ᵥ (J *ᵥ g)) ⬝ᵥ (D *ᵥ (J *ᵥ g)) ≤ (J₁ / m) ^ 2 * (g ⬝ᵥ g))
    (hΔJ : ∀ g, (Dᵀ *ᵥ (D *ᵥ (J *ᵥ g))) ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ (J *ᵥ g))) ≤
      (J₂ / m ^ 2) ^ 2 * (g ⬝ᵥ g))
    (hP : ∀ f, T *ᵥ f = 0 → f ⬝ᵥ f ≤ (P * m) ^ 2 * ((D *ᵥ f) ⬝ᵥ (D *ᵥ f))) :
    ∃ R : Matrix Λ Λ ℝ,
      (∀ μ, T *ᵥ μ = 0 → R *ᵥ (Dᵀ *ᵥ (D *ᵥ μ)) = Dᵀ *ᵥ (D *ᵥ μ)) ∧
      (∀ f, ∃ μ, T *ᵥ μ = 0 ∧ Dᵀ *ᵥ (D *ᵥ μ) = R *ᵥ f) ∧
      (∀ v, (∀ μ, T *ᵥ μ = 0 → v ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ μ)) = 0) → R *ᵥ v = 0) ∧
      ∀ x, ∃ w, T *ᵥ w = 0 ∧ Dᵀ *ᵥ (D *ᵥ w) = R *ᵥ (Dᵀ *ᵥ x) ∧
        (∀ ν, T *ᵥ ν = 0 → (x - D *ᵥ w) ⬝ᵥ (x - D *ᵥ w) ≤
          (6 + 4 * (4 * P ^ 2 * (1 + J₁ ^ 2) + 2 * J₀ ^ 2 + 1) ^ 4 * (2 * (J₂ ^ 2 + 1)) ^ 2) *
            ((x - D *ᵥ ν) ⬝ᵥ (x - D *ᵥ ν))) ∧
        (D *ᵥ w) ⬝ᵥ (D *ᵥ w) ≤ (P * m) ^ 2 * ((R *ᵥ (Dᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Dᵀ *ᵥ x))) := by
  classical
  set CG := 4 * P ^ 2 * (1 + J₁ ^ 2) + 2 * J₀ ^ 2 + 1 with hCG
  set CJ := 2 * (J₂ ^ 2 + 1) with hCJ
  have hCG0 : 0 < CG := by positivity
  have hCJ0 : 0 < CJ := by positivity
  have hm2 : 0 < m ^ 2 := by positivity
  have hm0 : m ≠ 0 := hm.ne'
  set c := (m ^ 2)⁻¹ with hc
  set Bs := Dᵀ * D + c • (Tᵀ * T) with hBs
  have hquad (f : Λ → ℝ) : f ⬝ᵥ (Bs *ᵥ f) =
      (D *ᵥ f) ⬝ᵥ (D *ᵥ f) + c * ((T *ᵥ f) ⬝ᵥ (T *ᵥ f)) := by
    rw [hBs, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_transpose_mulVec]
  have hDle (f : Λ → ℝ) : (D *ᵥ f) ⬝ᵥ (D *ᵥ f) ≤ f ⬝ᵥ (Bs *ᵥ f) := by
    rw [hquad]
    have := dotProduct_self_nonneg (T *ᵥ f)
    have : 0 ≤ c := by positivity
    nlinarith
  -- (8.3): `B_s ≥ (C_G m²)⁻¹`
  have hcoer (f : Λ → ℝ) : f ⬝ᵥ f ≤ CG * m ^ 2 * (f ⬝ᵥ (Bs *ᵥ f)) := by
    rw [hquad]
    set g := T *ᵥ f
    have hk : T *ᵥ (f - J *ᵥ g) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, hTJ, one_mulVec, sub_self]
    have h1 : f ⬝ᵥ f ≤ 2 * ((f - J *ᵥ g) ⬝ᵥ (f - J *ᵥ g)) + 2 * ((J *ᵥ g) ⬝ᵥ (J *ᵥ g)) := by
      have e : f = (f - J *ᵥ g) + J *ᵥ g := by abel
      conv_lhs => rw [e]
      exact add_dotProduct_add_le _ _
    have h3 : (D *ᵥ (f - J *ᵥ g)) ⬝ᵥ (D *ᵥ (f - J *ᵥ g)) ≤
        2 * ((D *ᵥ f) ⬝ᵥ (D *ᵥ f)) + 2 * ((J₁ / m) ^ 2 * (g ⬝ᵥ g)) := by
      rw [mulVec_sub]
      exact (sub_dotProduct_sub_le _ _).trans (by linarith [hDJ g])
    have h5 : f ⬝ᵥ f ≤ 2 * ((P * m) ^ 2 * (2 * ((D *ᵥ f) ⬝ᵥ (D *ᵥ f)) +
        2 * ((J₁ / m) ^ 2 * (g ⬝ᵥ g)))) + 2 * (J₀ ^ 2 * (g ⬝ᵥ g)) :=
      h1.trans (add_le_add (mul_le_mul_of_nonneg_left ((hP _ hk).trans
        (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))) two_pos.le)
        (mul_le_mul_of_nonneg_left (hJ g) two_pos.le))
    have hDf := dotProduct_self_nonneg (D *ᵥ f)
    have hg := dotProduct_self_nonneg g
    calc f ⬝ᵥ f ≤ _ := h5
      _ = 4 * P ^ 2 * m ^ 2 * ((D *ᵥ f) ⬝ᵥ (D *ᵥ f)) +
          (4 * P ^ 2 * J₁ ^ 2 + 2 * J₀ ^ 2) * (g ⬝ᵥ g) := by
        field_simp
        ring
      _ ≤ CG * m ^ 2 * ((D *ᵥ f) ⬝ᵥ (D *ᵥ f)) + CG * (g ⬝ᵥ g) := by
        refine add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ?_ hm2.le) hDf) (mul_le_mul_of_nonneg_right ?_ hg)
        · nlinarith [sq_nonneg P, sq_nonneg J₁, sq_nonneg J₀]
        · nlinarith [sq_nonneg P, sq_nonneg J₁, sq_nonneg J₀]
      _ = CG * m ^ 2 * ((D *ᵥ f) ⬝ᵥ (D *ᵥ f) + c * (g ⬝ᵥ g)) := by
        rw [hc]
        field_simp
  -- `G = B_s⁻¹` and (8.4)
  have hBu : IsUnit Bs.det := isUnit_det_of_mul_dotProduct_le (γ := (CG * m ^ 2)⁻¹)
    (by positivity) fun v ↦ by
      rw [inv_mul_le_iff₀ (by positivity)]
      exact hcoer v
  set G := Bs⁻¹ with hGdef
  have hBG : Bs * G = 1 := Matrix.mul_nonsing_inv _ hBu
  have hGB : G * Bs = 1 := Matrix.nonsing_inv_mul _ hBu
  have hBt : Bsᵀ = Bs := by
    rw [hBs, transpose_add, transpose_smul, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose]
  have hGt : Gᵀ = G := by rw [hGdef, transpose_nonsing_inv, hBt]
  have hBGv (h : Λ → ℝ) : Bs *ᵥ (G *ᵥ h) = h := by rw [mulVec_mulVec, hBG, one_mulVec]
  have hGBv (f : Λ → ℝ) : G *ᵥ (Bs *ᵥ f) = f := by rw [mulVec_mulVec, hGB, one_mulVec]
  have hGsymm (a b : Λ → ℝ) : (G *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (G *ᵥ b) := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, hGt, dotProduct_comm]
  have hGn (h : Λ → ℝ) : (G *ᵥ h) ⬝ᵥ (G *ᵥ h) ≤ (CG * m ^ 2) ^ 2 * (h ⬝ᵥ h) := by
    refine dotProduct_self_le_of_le_mul ?_
    have := hcoer (G *ᵥ h)
    rwa [hBGv] at this
  have hDG (h : Λ → ℝ) : (D *ᵥ (G *ᵥ h)) ⬝ᵥ (D *ᵥ (G *ᵥ h)) ≤ CG * m ^ 2 * (h ⬝ᵥ h) := by
    have h1 := hDle (G *ᵥ h)
    rw [hBGv] at h1
    have h2 := (sq_dotProduct_le (G *ᵥ h) h).trans
      (mul_le_mul_of_nonneg_right (hGn h) (dotProduct_self_nonneg h))
    have h3 := dotProduct_self_nonneg h
    have h4 := dotProduct_self_nonneg (D *ᵥ (G *ᵥ h))
    have h5 : 0 ≤ CG * m ^ 2 * (h ⬝ᵥ h) := by positivity
    nlinarith
  have hGDt (h : n → ℝ) : (G *ᵥ (Dᵀ *ᵥ h)) ⬝ᵥ (G *ᵥ (Dᵀ *ᵥ h)) ≤ CG * m ^ 2 * (h ⬝ᵥ h) := by
    have := transpose_mulVec_dotProduct_le (M := D * G) (c := CG * m ^ 2) (by positivity)
      (fun f ↦ by simpa only [← mulVec_mulVec] using hDG f) h
    rwa [transpose_mul, hGt, ← mulVec_mulVec] at this
  have hDGDt (h : n → ℝ) :
      (D *ᵥ (G *ᵥ (Dᵀ *ᵥ h))) ⬝ᵥ (D *ᵥ (G *ᵥ (Dᵀ *ᵥ h))) ≤ h ⬝ᵥ h := by
    have h1 := hDle (G *ᵥ (Dᵀ *ᵥ h))
    rw [hBGv, dotProduct_transpose_mulVec, dotProduct_comm] at h1
    have := dotProduct_self_le_of_le_mul (u := D *ᵥ (G *ᵥ (Dᵀ *ᵥ h))) (h := h) (a := 1)
      (h1.trans_eq (by rw [one_mul, dotProduct_comm]))
    rwa [one_pow, one_mul] at this
  have hTt (g : B → ℝ) : (Tᵀ *ᵥ g) ⬝ᵥ (Tᵀ *ᵥ g) ≤ g ⬝ᵥ g := by
    have := transpose_mulVec_dotProduct_le (M := T) (c := 1) zero_le_one
      (fun f ↦ by rw [one_mul]; exact hT f) g
    rwa [one_mul] at this
  -- (8.5): `K = T G² Tᵀ ≥ m⁴ / C_J`
  have hm4 : 0 < m ^ 4 := by positivity
  set a := CJ * (m ^ 4)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  set K := T * G * G * Tᵀ with hKdef
  have hKv (g : B → ℝ) : K *ᵥ g = T *ᵥ (G *ᵥ (G *ᵥ (Tᵀ *ᵥ g))) := by
    rw [hKdef]
    simp only [← mulVec_mulVec]
  have hKq (g : B → ℝ) :
      g ⬝ᵥ (K *ᵥ g) = (G *ᵥ (Tᵀ *ᵥ g)) ⬝ᵥ (G *ᵥ (Tᵀ *ᵥ g)) := by
    rw [hKv, ← dotProduct_transpose_mulVec, hGsymm]
  have hBJ (g : B → ℝ) : (Bs *ᵥ (J *ᵥ g)) ⬝ᵥ (Bs *ᵥ (J *ᵥ g)) ≤ a * (g ⬝ᵥ g) := by
    have e : Bs *ᵥ (J *ᵥ g) = Dᵀ *ᵥ (D *ᵥ (J *ᵥ g)) + c • (Tᵀ *ᵥ g) := by
      rw [hBs, add_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec g T J,
        hTJ, one_mulVec]
    rw [e]
    refine (add_dotProduct_add_le _ _).trans ?_
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h1 := hΔJ g
    have h2 := hTt g
    have hg := dotProduct_self_nonneg g
    have hc0 : 0 ≤ c := by positivity
    calc 2 * ((Dᵀ *ᵥ (D *ᵥ (J *ᵥ g))) ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ (J *ᵥ g)))) +
          2 * (c * (c * ((Tᵀ *ᵥ g) ⬝ᵥ (Tᵀ *ᵥ g)))) ≤
        2 * ((J₂ / m ^ 2) ^ 2 * (g ⬝ᵥ g)) + 2 * (c * (c * (g ⬝ᵥ g))) := by gcongr
      _ = a * (g ⬝ᵥ g) := by
        rw [ha, hc, hCJ]
        field_simp
  have hKcoer (g : B → ℝ) : g ⬝ᵥ g ≤ a * (g ⬝ᵥ (K *ᵥ g)) := by
    have e : g ⬝ᵥ g = (Bs *ᵥ (J *ᵥ g)) ⬝ᵥ (G *ᵥ (Tᵀ *ᵥ g)) := by
      calc g ⬝ᵥ g = g ⬝ᵥ (T *ᵥ (J *ᵥ g)) := by rw [mulVec_mulVec, hTJ, one_mulVec]
        _ = (J *ᵥ g) ⬝ᵥ (Tᵀ *ᵥ g) := by rw [dotProduct_transpose_mulVec]
        _ = _ := by rw [← hGsymm, hGBv]
    have h1 : (g ⬝ᵥ g) ^ 2 ≤ (g ⬝ᵥ g) * (a * (g ⬝ᵥ (K *ᵥ g))) := by
      calc (g ⬝ᵥ g) ^ 2 = ((Bs *ᵥ (J *ᵥ g)) ⬝ᵥ (G *ᵥ (Tᵀ *ᵥ g))) ^ 2 := by rw [← e]
        _ ≤ ((Bs *ᵥ (J *ᵥ g)) ⬝ᵥ (Bs *ᵥ (J *ᵥ g))) *
            ((G *ᵥ (Tᵀ *ᵥ g)) ⬝ᵥ (G *ᵥ (Tᵀ *ᵥ g))) := sq_dotProduct_le _ _
        _ ≤ a * (g ⬝ᵥ g) * ((G *ᵥ (Tᵀ *ᵥ g)) ⬝ᵥ (G *ᵥ (Tᵀ *ᵥ g))) :=
            mul_le_mul_of_nonneg_right (hBJ g) (dotProduct_self_nonneg _)
        _ = (g ⬝ᵥ g) * (a * (g ⬝ᵥ (K *ᵥ g))) := by rw [hKq]; ring
    have hg := dotProduct_self_nonneg g
    have hK0 : 0 ≤ a * (g ⬝ᵥ (K *ᵥ g)) := by
      rw [hKq]
      exact mul_nonneg ha0.le (dotProduct_self_nonneg _)
    nlinarith
  have hKu : IsUnit K.det := isUnit_det_of_mul_dotProduct_le (γ := a⁻¹) (by positivity)
    fun v ↦ by
      rw [inv_mul_le_iff₀ ha0]
      exact hKcoer v
  have hKKi (h : B → ℝ) : K *ᵥ (K⁻¹ *ᵥ h) = h := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hKu, one_mulVec]
  have hKin (h : B → ℝ) : (K⁻¹ *ᵥ h) ⬝ᵥ (K⁻¹ *ᵥ h) ≤ a ^ 2 * (h ⬝ᵥ h) := by
    refine dotProduct_self_le_of_le_mul ?_
    have := hKcoer (K⁻¹ *ᵥ h)
    rwa [hKKi] at this
  -- (8.6): `R = 1 - G Tᵀ K⁻¹ T G`
  set R := 1 - G * Tᵀ * K⁻¹ * T * G with hRdef
  have hRv (f : Λ → ℝ) : R *ᵥ f = f - G *ᵥ (Tᵀ *ᵥ (K⁻¹ *ᵥ (T *ᵥ (G *ᵥ f)))) := by
    rw [hRdef, sub_mulVec, one_mulVec]
    simp only [← mulVec_mulVec]
  have hTGR (f : Λ → ℝ) : T *ᵥ (G *ᵥ (R *ᵥ f)) = 0 := by
    rw [hRv, mulVec_sub, mulVec_sub, ← hKv, hKKi, sub_self]
  have hBsμ (μ : Λ → ℝ) (hμ : T *ᵥ μ = 0) : Bs *ᵥ μ = Dᵀ *ᵥ (D *ᵥ μ) := by
    rw [hBs, add_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hμ, mulVec_zero,
      smul_zero, add_zero]
  have hGΔ (μ : Λ → ℝ) (hμ : T *ᵥ μ = 0) : G *ᵥ (Dᵀ *ᵥ (D *ᵥ μ)) = μ := by
    rw [← hBsμ μ hμ, hGBv]
  have hRN (μ : Λ → ℝ) (hμ : T *ᵥ μ = 0) : R *ᵥ (Dᵀ *ᵥ (D *ᵥ μ)) = Dᵀ *ᵥ (D *ᵥ μ) := by
    rw [hRv, hGΔ μ hμ, hμ, mulVec_zero, mulVec_zero, mulVec_zero, sub_zero]
  have hsolv (f : Λ → ℝ) : Dᵀ *ᵥ (D *ᵥ (G *ᵥ (R *ᵥ f))) = R *ᵥ f := by
    rw [← hBsμ _ (hTGR f), hBGv]
  refine ⟨R, hRN, fun f ↦ ⟨G *ᵥ (R *ᵥ f), hTGR f, hsolv f⟩, fun v hv ↦ ?_, fun x ↦ ?_⟩
  · -- `R` kills the orthogonal of `DᵀD (ker T)`
    obtain ⟨v₁, hv₁, hperp⟩ :=
      exists_mem_forall_sub_dotProduct_eq_zero (LinearMap.range (Matrix.toLin' (G * Tᵀ))) v
    have hy : T *ᵥ (G *ᵥ (v - v₁)) = 0 := by
      refine dotProduct_self_eq_zero.1 ?_
      calc (T *ᵥ (G *ᵥ (v - v₁))) ⬝ᵥ (T *ᵥ (G *ᵥ (v - v₁))) =
          (v - v₁) ⬝ᵥ (G *ᵥ (Tᵀ *ᵥ (T *ᵥ (G *ᵥ (v - v₁))))) := by
            rw [← hGsymm, dotProduct_comm, ← dotProduct_transpose_mulVec, dotProduct_comm]
        _ = 0 := hperp _ ⟨T *ᵥ (G *ᵥ (v - v₁)), by
            rw [Matrix.toLin'_apply, ← mulVec_mulVec]⟩
    have hw : Dᵀ *ᵥ (D *ᵥ (G *ᵥ (v - v₁))) = v - v₁ := by rw [← hBsμ _ hy, hBGv]
    have h0 : (v - v₁) ⬝ᵥ (v - v₁) = 0 := by
      have h1 := hv _ hy
      rw [hw] at h1
      have h2 := hperp v₁ hv₁
      rw [sub_dotProduct, h1, dotProduct_comm, h2, sub_zero]
    obtain ⟨g, rfl⟩ := hv₁
    rw [sub_eq_zero.1 (dotProduct_self_eq_zero.1 h0), Matrix.toLin'_apply, hRv,
      ← mulVec_mulVec, ← hKv, Matrix.mulVec_mulVec g K⁻¹ K, Matrix.nonsing_inv_mul _ hKu,
      one_mulVec, sub_self]
  -- the Landau slice, (8.7)
  have hDGR (y : n → ℝ) : (D *ᵥ (G *ᵥ (R *ᵥ (Dᵀ *ᵥ y)))) ⬝ᵥ (D *ᵥ (G *ᵥ (R *ᵥ (Dᵀ *ᵥ y)))) ≤
      (2 + 2 * (CG ^ 4 * CJ ^ 2)) * (y ⬝ᵥ y) := by
    rw [hRv, mulVec_sub, mulVec_sub]
    refine (sub_dotProduct_sub_le _ _).trans ?_
    set e₁ := G *ᵥ (Dᵀ *ᵥ y)
    set e₃ := K⁻¹ *ᵥ (T *ᵥ e₁)
    set e₅ := G *ᵥ (Tᵀ *ᵥ e₃)
    have h₁ := hGDt y
    have h₂ := hT e₁
    have h₃ := hKin (T *ᵥ e₁)
    have h₄ := hTt e₃
    have h₅ := hGn (Tᵀ *ᵥ e₃)
    have h₆ := hDG e₅
    have hy := dotProduct_self_nonneg y
    have hchain : (D *ᵥ (G *ᵥ e₅)) ⬝ᵥ (D *ᵥ (G *ᵥ e₅)) ≤
        CG * m ^ 2 * ((CG * m ^ 2) ^ 2 * (a ^ 2 * (CG * m ^ 2 * (y ⬝ᵥ y)))) := by
      refine h₆.trans (mul_le_mul_of_nonneg_left (h₅.trans (mul_le_mul_of_nonneg_left
        (h₄.trans (h₃.trans (mul_le_mul_of_nonneg_left (h₂.trans h₁) (sq_nonneg a))))
        (sq_nonneg _))) (by positivity))
    have hprod : CG * m ^ 2 * ((CG * m ^ 2) ^ 2 * (a ^ 2 * (CG * m ^ 2 * (y ⬝ᵥ y)))) =
        CG ^ 4 * CJ ^ 2 * (y ⬝ᵥ y) := by
      rw [ha]
      field_simp
    have := hDGDt y
    linarith
  set w := G *ᵥ (R *ᵥ (Dᵀ *ᵥ x)) with hw
  refine ⟨w, hTGR _, hsolv _, fun ν hν ↦ ?_, ?_⟩
  · set y := x - D *ᵥ ν
    have hwy : w = G *ᵥ (R *ᵥ (Dᵀ *ᵥ y)) + ν := by
      rw [hw, mulVec_sub, mulVec_sub, hRN ν hν, mulVec_sub, hGΔ ν hν, sub_add_cancel]
    have hxy : x - D *ᵥ w = y - D *ᵥ (G *ᵥ (R *ᵥ (Dᵀ *ᵥ y))) := by
      rw [hwy, mulVec_add, sub_add_eq_sub_sub, sub_right_comm]
    rw [hxy]
    refine (sub_dotProduct_sub_le _ _).trans ?_
    have := hDGR y
    have hy := dotProduct_self_nonneg y
    nlinarith
  · have hPw := hP w (hTGR _)
    have hDw : (D *ᵥ w) ⬝ᵥ (D *ᵥ w) = w ⬝ᵥ (R *ᵥ (Dᵀ *ᵥ x)) := by
      rw [← hsolv, hw, dotProduct_transpose_mulVec]
    set r := R *ᵥ (Dᵀ *ᵥ x)
    have h1 : ((D *ᵥ w) ⬝ᵥ (D *ᵥ w)) ^ 2 ≤
        ((D *ᵥ w) ⬝ᵥ (D *ᵥ w)) * ((P * m) ^ 2 * (r ⬝ᵥ r)) := by
      calc ((D *ᵥ w) ⬝ᵥ (D *ᵥ w)) ^ 2 = (w ⬝ᵥ r) ^ 2 := by rw [hDw]
        _ ≤ (w ⬝ᵥ w) * (r ⬝ᵥ r) := sq_dotProduct_le _ _
        _ ≤ (P * m) ^ 2 * ((D *ᵥ w) ⬝ᵥ (D *ᵥ w)) * (r ⬝ᵥ r) :=
            mul_le_mul_of_nonneg_right hPw (dotProduct_self_nonneg r)
        _ = _ := by ring
    have h2 := dotProduct_self_nonneg (D *ᵥ w)
    have h3 : 0 ≤ (P * m) ^ 2 * (r ⬝ᵥ r) := by
      have := dotProduct_self_nonneg r
      positivity
    nlinarith


/-- **The gauge-fixed form is coercive once the gauge-invariant energy is coercive on the orthogonal
of the gauge directions** (rs21 §9): with the data of `Matrix.exists_projection_laplacian_landau`,
if `S` is invariant along the gauge directions `D ν`, `T ν = 0`, and `m⁻² ‖z‖² ≤ C_s S z`,
`C_s > 0`, for every `z` orthogonal to them, then the Landau projection `R` satisfies
`m⁻² ‖x‖² ≤ (2 C_L C_s + 2 P²) (S x + ‖R Dᵀ x‖²)` for every `x`. Write `x = D ν + z`,
`z ⊥ D (ker T)`: then `S x = S z ≥ 0`, the Landau representative `x - D w` is within `C_L` of
`z`, and `‖D w‖ ≤ P m ‖R Dᵀ x‖`. -/
theorem exists_projection_laplacian_forall_le_gaugeFixed (D : Matrix n Λ ℝ) (T : Matrix B Λ ℝ)
    (J : Matrix Λ B ℝ) {m P J₀ J₁ J₂ Cs : ℝ} (hm : 0 < m) (hCs : 0 < Cs) (hTJ : T * J = 1)
    (hT : ∀ f, (T *ᵥ f) ⬝ᵥ (T *ᵥ f) ≤ f ⬝ᵥ f)
    (hJ : ∀ g, (J *ᵥ g) ⬝ᵥ (J *ᵥ g) ≤ J₀ ^ 2 * (g ⬝ᵥ g))
    (hDJ : ∀ g, (D *ᵥ (J *ᵥ g)) ⬝ᵥ (D *ᵥ (J *ᵥ g)) ≤ (J₁ / m) ^ 2 * (g ⬝ᵥ g))
    (hΔJ : ∀ g, (Dᵀ *ᵥ (D *ᵥ (J *ᵥ g))) ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ (J *ᵥ g))) ≤
      (J₂ / m ^ 2) ^ 2 * (g ⬝ᵥ g))
    (hP : ∀ f, T *ᵥ f = 0 → f ⬝ᵥ f ≤ (P * m) ^ 2 * ((D *ᵥ f) ⬝ᵥ (D *ᵥ f)))
    (S : (n → ℝ) → ℝ) (hSD : ∀ x ν, T *ᵥ ν = 0 → S (x - D *ᵥ ν) = S x)
    (hslice : ∀ z, (∀ ν, T *ᵥ ν = 0 → z ⬝ᵥ (D *ᵥ ν) = 0) → (m ^ 2)⁻¹ * (z ⬝ᵥ z) ≤ Cs * S z) :
    ∃ R : Matrix Λ Λ ℝ,
      (∀ μ, T *ᵥ μ = 0 → R *ᵥ (Dᵀ *ᵥ (D *ᵥ μ)) = Dᵀ *ᵥ (D *ᵥ μ)) ∧
      (∀ f, ∃ μ, T *ᵥ μ = 0 ∧ Dᵀ *ᵥ (D *ᵥ μ) = R *ᵥ f) ∧
      (∀ v, (∀ μ, T *ᵥ μ = 0 → v ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ μ)) = 0) → R *ᵥ v = 0) ∧
      ∀ x, (m ^ 2)⁻¹ * (x ⬝ᵥ x) ≤
        (2 * (6 + 4 * (4 * P ^ 2 * (1 + J₁ ^ 2) + 2 * J₀ ^ 2 + 1) ^ 4 *
          (2 * (J₂ ^ 2 + 1)) ^ 2) * Cs + 2 * P ^ 2) *
          (S x + (R *ᵥ (Dᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Dᵀ *ᵥ x))) := by
  classical
  obtain ⟨R, hRN, hsol, hkill, hL⟩ :=
    exists_projection_laplacian_landau D T J hm hTJ hT hJ hDJ hΔJ hP
  refine ⟨R, hRN, hsol, hkill, fun x ↦ ?_⟩
  set CL := 6 + 4 * (4 * P ^ 2 * (1 + J₁ ^ 2) + 2 * J₀ ^ 2 + 1) ^ 4 * (2 * (J₂ ^ 2 + 1)) ^ 2
  have hCL : 0 ≤ CL := by positivity
  obtain ⟨v, hv, hperp⟩ := exists_mem_forall_sub_dotProduct_eq_zero
    ((LinearMap.ker (Matrix.toLin' T)).map (Matrix.toLin' D)) x
  obtain ⟨ν, hν, rfl⟩ := Submodule.mem_map.1 hv
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hν
  rw [Matrix.toLin'_apply] at hperp
  set z := x - D *ᵥ ν
  have hz := hslice z fun ν' hν' ↦ hperp _ (Submodule.mem_map.2 ⟨ν', by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]; exact hν', rfl⟩)
  rw [hSD x ν hν] at hz
  obtain ⟨w, -, -, hw, hDw⟩ := hL x
  have hxw := hw ν hν
  have hm2 : 0 < m ^ 2 := by positivity
  have hsplit : x ⬝ᵥ x ≤ 2 * ((x - D *ᵥ w) ⬝ᵥ (x - D *ᵥ w)) + 2 * ((D *ᵥ w) ⬝ᵥ (D *ᵥ w)) := by
    have e : x = (x - D *ᵥ w) + D *ᵥ w := by abel
    conv_lhs => rw [e]
    exact add_dotProduct_add_le _ _
  have hr := dotProduct_self_nonneg (R *ᵥ (Dᵀ *ᵥ x))
  have hSx : 0 ≤ S x := by
    have h0 : 0 ≤ (m ^ 2)⁻¹ * (z ⬝ᵥ z) := mul_nonneg (by positivity) (dotProduct_self_nonneg z)
    exact (mul_nonneg_iff_of_pos_left hCs).1 (h0.trans hz)
  have h1 : (m ^ 2)⁻¹ * ((x - D *ᵥ w) ⬝ᵥ (x - D *ᵥ w)) ≤ CL * (Cs * S x) := by
    calc (m ^ 2)⁻¹ * ((x - D *ᵥ w) ⬝ᵥ (x - D *ᵥ w)) ≤ (m ^ 2)⁻¹ * (CL * (z ⬝ᵥ z)) :=
          mul_le_mul_of_nonneg_left hxw (by positivity)
      _ = CL * ((m ^ 2)⁻¹ * (z ⬝ᵥ z)) := by ring
      _ ≤ CL * (Cs * S x) := mul_le_mul_of_nonneg_left hz hCL
  have h2 : (m ^ 2)⁻¹ * ((D *ᵥ w) ⬝ᵥ (D *ᵥ w)) ≤
      P ^ 2 * ((R *ᵥ (Dᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Dᵀ *ᵥ x))) := by
    calc (m ^ 2)⁻¹ * ((D *ᵥ w) ⬝ᵥ (D *ᵥ w)) ≤
        (m ^ 2)⁻¹ * ((P * m) ^ 2 * ((R *ᵥ (Dᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Dᵀ *ᵥ x)))) :=
          mul_le_mul_of_nonneg_left hDw (by positivity)
      _ = _ := by
        field_simp
  have h3 : (m ^ 2)⁻¹ * (x ⬝ᵥ x) ≤ 2 * (CL * (Cs * S x)) +
      2 * (P ^ 2 * ((R *ᵥ (Dᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Dᵀ *ᵥ x)))) := by
    have := mul_le_mul_of_nonneg_left hsplit (inv_nonneg.2 hm2.le)
    linarith
  have e : (2 * CL * Cs + 2 * P ^ 2) * (S x + (R *ᵥ (Dᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Dᵀ *ᵥ x))) =
      2 * (CL * (Cs * S x)) + 2 * (P ^ 2 * ((R *ᵥ (Dᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Dᵀ *ᵥ x)))) +
        (2 * (CL * Cs) * ((R *ᵥ (Dᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Dᵀ *ᵥ x))) + 2 * P ^ 2 * S x) := by ring
  have h4 : 0 ≤ 2 * (CL * Cs) * ((R *ᵥ (Dᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Dᵀ *ᵥ x))) + 2 * P ^ 2 * S x := by
    positivity
  rw [e]
  linarith

omit [Fintype B] [DecidableEq B] in
/-- **The slice coercivity from the distance to the gauge directions** (rs21 (7.4)): if every `a`
is within `C_d (m² c a + W a + ε² ‖a‖²)` of a gauge direction `D ν`, `T ν = 0` (the distance
estimate (6.5), `c` the curl energy and `W` the average penalty), and the quadratic form of `H`
is `c` up to `h ‖a‖²` ((7.1)), with `2 C_d ε² ≤ 1` and `4 C_d h m² ≤ 1`, then on the orthogonal of
the gauge directions `m⁻² ‖z‖² ≤ 4 C_d (zᵀ H z + m⁻² W z)`: `‖z‖ ≤ ‖z - D ν‖` there, absorb the
`ε²` term, then replace `c` by `H` and absorb `h`. No sign of `H`, `c` or `W` is used. -/
theorem inv_sq_mul_dotProduct_le_of_forall_exists_dist (D : Matrix n Λ ℝ) (T : Matrix B Λ ℝ)
    (H : Matrix n n ℝ) (c W : (n → ℝ) → ℝ) {m Cd ε h : ℝ} (hm : 0 < m) (hCd : 0 < Cd)
    (hε : 2 * Cd * ε ^ 2 ≤ 1) (hh : 4 * Cd * h * m ^ 2 ≤ 1)
    (hdist : ∀ a, ∃ ν, T *ᵥ ν = 0 ∧ (a - D *ᵥ ν) ⬝ᵥ (a - D *ᵥ ν) ≤
      Cd * (m ^ 2 * c a + W a + ε ^ 2 * (a ⬝ᵥ a)))
    (hH : ∀ a, |a ⬝ᵥ (H *ᵥ a) - c a| ≤ h * (a ⬝ᵥ a))
    (z : n → ℝ) (hz : ∀ ν, T *ᵥ ν = 0 → z ⬝ᵥ (D *ᵥ ν) = 0) :
    (m ^ 2)⁻¹ * (z ⬝ᵥ z) ≤ 4 * Cd * (z ⬝ᵥ (H *ᵥ z) + (m ^ 2)⁻¹ * W z) := by
  obtain ⟨ν, hν, hd⟩ := hdist z
  have horth : z ⬝ᵥ z ≤ (z - D *ᵥ ν) ⬝ᵥ (z - D *ᵥ ν) := by
    have e : (z - D *ᵥ ν) ⬝ᵥ (z - D *ᵥ ν) =
        z ⬝ᵥ z - 2 * (z ⬝ᵥ (D *ᵥ ν)) + (D *ᵥ ν) ⬝ᵥ (D *ᵥ ν) := by
      simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (D *ᵥ ν) z]
      ring
    rw [e, hz ν hν]
    linarith [dotProduct_self_nonneg (D *ᵥ ν)]
  have hc := (abs_le.1 (hH z)).1
  have hz0 := dotProduct_self_nonneg z
  have hm2 : 0 < m ^ 2 := by positivity
  have h1 : z ⬝ᵥ z ≤ 4 * Cd * (m ^ 2 * (z ⬝ᵥ (H *ᵥ z)) + W z) := by
    have hεz : Cd * (ε ^ 2 * (z ⬝ᵥ z)) ≤ (z ⬝ᵥ z) / 2 := by
      have := mul_le_mul_of_nonneg_right hε hz0
      linarith
    have hhz : Cd * (m ^ 2 * (h * (z ⬝ᵥ z))) ≤ (z ⬝ᵥ z) / 4 := by
      have := mul_le_mul_of_nonneg_right hh hz0
      linarith
    have hcz : Cd * (m ^ 2 * c z) ≤ Cd * (m ^ 2 * (z ⬝ᵥ (H *ᵥ z))) +
        Cd * (m ^ 2 * (h * (z ⬝ᵥ z))) := by
      have := mul_le_mul_of_nonneg_left (show c z ≤ z ⬝ᵥ (H *ᵥ z) + h * (z ⬝ᵥ z) by linarith)
        (mul_nonneg hCd.le hm2.le)
      linarith
    nlinarith
  have e : 4 * Cd * (z ⬝ᵥ (H *ᵥ z) + (m ^ 2)⁻¹ * W z) =
      (m ^ 2)⁻¹ * (4 * Cd * (m ^ 2 * (z ⬝ᵥ (H *ᵥ z)) + W z)) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

end Landau

end Matrix
