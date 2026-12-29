/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.LandauSlice

/-!
# The gauge-fixed coercivity with a curvature defect

The Landau assembly of the gauge-fixed form (rs21 §9; T. Bałaban, CMP 99 (1985), 389,
(3.26)–(3.30)) at a background with curvature, where the energy is not invariant along the gauge
directions: the curl of a gauge direction is the commutator with the curvature, a defect
`c (D ν) ≤ e ‖ν‖²`. The proof uses the orthogonal decomposition `x = D ν₀ + z`,
`z ⊥ D (ker T)`, and the right inverse `J` of `T` only through `‖D J‖ ≤ J₁ / m`: no bound on
`DᵀD J` (which needs a Landau frame) enters.

* `Matrix.defect_arith`: the arithmetic of the assembly;
* `Matrix.dotProduct_self_le_of_perp_kernel`: **`‖R Dᵀ z‖ ≤ J₁ / m ‖z‖`** for `z` orthogonal to
  the gauge directions of `ker T`, `R` the orthogonal projection onto `DᵀD (ker T)`;
* `Matrix.inv_sq_mul_dotProduct_le_of_defect`: **the gauge-fixed coercivity with a defect**:
  `m⁻² ‖x‖² ≤ K' (c x + ‖R Dᵀ x‖² + m⁻² q x)` from the distance estimate (6.5), the Poincaré
  inequality on `ker T`, `‖T‖ ≤ 1`, `T J = 1`, `‖D J‖ ≤ J₁ / m` and the defect, for
  `8 C_d e P⁴ (1 + J₁²) m⁴ ≤ 1/2`.
-/

@[expose] public section

open Matrix

namespace Matrix

variable {n Λ B : Type*} [Fintype n] [Fintype Λ] [Fintype B]

/-- The arithmetic of the assembly with a defect: from
`Z ≤ 2 C_d (M (2 c + 2 e P² M Y) + q)`, `Y ≤ 2 P² M ρ + 2 P² J₁² Z`, `X = Y + Z` and
`8 C_d e P⁴ (1 + J₁²) M² ≤ 1/2`, `M⁻¹ X ≤ K' (c + ρ + M⁻¹ q)`,
`K' = 2 P² + (1 + 2 P² J₁²) (8 C_d + 1)`. -/
theorem defect_arith {X Y Z ρ c q M Cd e P J₁ : ℝ} (hM : 0 < M) (hZ0 : 0 ≤ Z)
    (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (hq : 0 ≤ q) (hCd : 0 ≤ Cd) (he : 0 ≤ e)
    (hX : X = Y + Z) (hZ : Z ≤ 2 * Cd * (M * (2 * c + 2 * e * P ^ 2 * M * Y) + q))
    (hY : Y ≤ 2 * P ^ 2 * M * ρ + 2 * P ^ 2 * J₁ ^ 2 * Z)
    (hsmall : 8 * Cd * e * P ^ 4 * (1 + J₁ ^ 2) * M ^ 2 ≤ 1 / 2) :
    M⁻¹ * X ≤ (2 * P ^ 2 + (1 + 2 * P ^ 2 * J₁ ^ 2) * (8 * Cd + 1)) * (c + ρ + M⁻¹ * q) := by
  set s := 8 * Cd * e * P ^ 4 * M ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hsJ : s * J₁ ^ 2 ≤ 1 / 2 := by
    have : s * J₁ ^ 2 ≤ s * (1 + J₁ ^ 2) := by nlinarith [sq_nonneg J₁]
    linarith [show s * (1 + J₁ ^ 2) = 8 * Cd * e * P ^ 4 * (1 + J₁ ^ 2) * M ^ 2 by ring]
  have hs1 : s ≤ 1 / 2 := by
    have : s ≤ s * (1 + J₁ ^ 2) := by nlinarith [sq_nonneg J₁]
    linarith [show s * (1 + J₁ ^ 2) = 8 * Cd * e * P ^ 4 * (1 + J₁ ^ 2) * M ^ 2 by ring]
  -- the defect term
  have hA : 0 ≤ 4 * Cd * e * P ^ 2 * M ^ 2 := by positivity
  have h1 : 4 * Cd * e * P ^ 2 * M ^ 2 * Y ≤ s * M * ρ + s * J₁ ^ 2 * Z := by
    have := mul_le_mul_of_nonneg_left hY hA
    calc 4 * Cd * e * P ^ 2 * M ^ 2 * Y ≤ 4 * Cd * e * P ^ 2 * M ^ 2 *
          (2 * P ^ 2 * M * ρ + 2 * P ^ 2 * J₁ ^ 2 * Z) := this
      _ = s * M * ρ + s * J₁ ^ 2 * Z := by rw [hs]; ring
  have h2 : Z ≤ 4 * Cd * M * c + 2 * Cd * q + s * M * ρ + s * J₁ ^ 2 * Z := by
    have e2 : 2 * Cd * (M * (2 * c + 2 * e * P ^ 2 * M * Y) + q) =
        4 * Cd * M * c + 2 * Cd * q + 4 * Cd * e * P ^ 2 * M ^ 2 * Y := by ring
    linarith
  have hMρ : 0 ≤ M * ρ := by positivity
  have h3 : Z ≤ 8 * Cd * M * c + 4 * Cd * q + M * ρ := by
    have : s * J₁ ^ 2 * Z ≤ Z / 2 := by nlinarith
    have : s * M * ρ ≤ M * ρ / 2 := by nlinarith
    linarith
  have h4 : X ≤ 2 * P ^ 2 * M * ρ + (1 + 2 * P ^ 2 * J₁ ^ 2) * Z := by linarith
  have hK : 0 ≤ 1 + 2 * P ^ 2 * J₁ ^ 2 := by positivity
  have h5 : X ≤ 2 * P ^ 2 * M * ρ +
      (1 + 2 * P ^ 2 * J₁ ^ 2) * (8 * Cd * M * c + 4 * Cd * q + M * ρ) :=
    h4.trans (by have := mul_le_mul_of_nonneg_left h3 hK; linarith)
  rw [inv_mul_le_iff₀ hM]
  have hq' : M * (M⁻¹ * q) = q := by rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
  have e3 : M * ((2 * P ^ 2 + (1 + 2 * P ^ 2 * J₁ ^ 2) * (8 * Cd + 1)) * (c + ρ + M⁻¹ * q)) =
      (2 * P ^ 2 + (1 + 2 * P ^ 2 * J₁ ^ 2) * (8 * Cd + 1)) *
        (M * c + M * ρ + M * (M⁻¹ * q)) := by
    ring
  rw [e3, hq']
  have : 0 ≤ 2 * P ^ 2 * M * c + 2 * P ^ 2 * q +
      (1 + 2 * P ^ 2 * J₁ ^ 2) * (M * c + 8 * Cd * M * ρ + (4 * Cd + 1) * q) := by positivity
  linarith

/-- **The Landau component of a vector orthogonal to the gauge directions is small**: if `z` is
orthogonal to `D ν` for every `ν ∈ ker T`, `R` fixes the Laplacians `DᵀD μ`, `μ ∈ ker T`, and kills
their orthogonal, `T J = 1`, `‖T‖ ≤ 1` and `‖D J‖ ≤ J₁ / m`, then `‖R Dᵀ z‖ ≤ J₁ / m ‖z‖`:
`R Dᵀ z` is the orthogonal projection `p` of `Dᵀ z` onto `DᵀD (ker T)`, `‖p‖² = ⟪Dᵀ z, p⟫`, and
`Dᵀ z ⊥ ker T` gives `⟪Dᵀ z, p⟫ = ⟪z, D J T p⟫`. -/
theorem dotProduct_self_le_of_perp_kernel (D : Matrix n Λ ℝ) (T : Matrix B Λ ℝ)
    (J : Matrix Λ B ℝ) (R : Matrix Λ Λ ℝ) {m J₁ : ℝ} [DecidableEq B] (hTJ : T * J = 1)
    (hT : ∀ f, (T *ᵥ f) ⬝ᵥ (T *ᵥ f) ≤ f ⬝ᵥ f)
    (hDJ : ∀ g, (D *ᵥ (J *ᵥ g)) ⬝ᵥ (D *ᵥ (J *ᵥ g)) ≤ (J₁ / m) ^ 2 * (g ⬝ᵥ g))
    (hRN : ∀ μ, T *ᵥ μ = 0 → R *ᵥ (Dᵀ *ᵥ (D *ᵥ μ)) = Dᵀ *ᵥ (D *ᵥ μ))
    (hkill : ∀ v, (∀ μ, T *ᵥ μ = 0 → v ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ μ)) = 0) → R *ᵥ v = 0)
    (z : n → ℝ) (hz : ∀ ν, T *ᵥ ν = 0 → z ⬝ᵥ (D *ᵥ ν) = 0) :
    (R *ᵥ (Dᵀ *ᵥ z)) ⬝ᵥ (R *ᵥ (Dᵀ *ᵥ z)) ≤ (J₁ / m) ^ 2 * (z ⬝ᵥ z) := by
  classical
  have hDt (u : n → ℝ) (w : Λ → ℝ) : (Dᵀ *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (D *ᵥ w) := by
    rw [mulVec_transpose, ← dotProduct_mulVec]
  set N : Submodule ℝ (Λ → ℝ) := LinearMap.ker (Matrix.toLin' T) with hN
  have hNm (μ : Λ → ℝ) : μ ∈ N ↔ T *ᵥ μ = 0 := by
    rw [hN, LinearMap.mem_ker, Matrix.toLin'_apply]
  obtain ⟨p, hp, hperp⟩ :=
    exists_mem_forall_sub_dotProduct_eq_zero (N.map (Matrix.toLin' (Dᵀ * D))) (Dᵀ *ᵥ z)
  obtain ⟨μ', hμ', rfl⟩ := Submodule.mem_map.1 hp
  rw [hNm] at hμ'
  have hpD : Matrix.toLin' (Dᵀ * D) μ' = Dᵀ *ᵥ (D *ᵥ μ') := by
    rw [Matrix.toLin'_apply, mulVec_mulVec]
  rw [hpD] at hperp
  obtain ⟨p, hpdef⟩ : ∃ p, p = Dᵀ *ᵥ (D *ᵥ μ') := ⟨_, rfl⟩
  rw [← hpdef] at hperp
  -- `R Dᵀ z = p`
  have hRz : R *ᵥ (Dᵀ *ᵥ z) = p := by
    have e : Dᵀ *ᵥ z = p + (Dᵀ *ᵥ z - p) := by abel
    rw [e, mulVec_add, hpdef, hRN μ' hμ', ← hpdef, hkill _ (fun μ hμ ↦ ?_), add_zero]
    refine hperp _ (Submodule.mem_map.2 ⟨μ, (hNm μ).2 hμ, ?_⟩)
    rw [Matrix.toLin'_apply, mulVec_mulVec]
  rw [hRz]
  -- `‖p‖² = ⟪Dᵀ z, p⟫`
  have h1 : p ⬝ᵥ p = (Dᵀ *ᵥ z) ⬝ᵥ p := by
    have := hperp p (Submodule.mem_map.2 ⟨μ', (hNm μ').2 hμ', by
      rw [Matrix.toLin'_apply, hpdef, mulVec_mulVec]⟩)
    rw [sub_dotProduct] at this
    linarith
  -- `⟪Dᵀ z, p⟫ = ⟪z, D J T p⟫`
  have h2 : (Dᵀ *ᵥ z) ⬝ᵥ p = z ⬝ᵥ (D *ᵥ (J *ᵥ (T *ᵥ p))) := by
    have hk : T *ᵥ (p - J *ᵥ (T *ᵥ p)) = 0 := by
      rw [mulVec_sub, mulVec_mulVec (T *ᵥ p) T J, hTJ, one_mulVec, sub_self]
    have h0 : (Dᵀ *ᵥ z) ⬝ᵥ (p - J *ᵥ (T *ᵥ p)) = 0 := by rw [hDt]; exact hz _ hk
    rw [dotProduct_sub, sub_eq_zero] at h0
    rw [h0, hDt]
  have h3 : (p ⬝ᵥ p) ^ 2 ≤ (z ⬝ᵥ z) * ((J₁ / m) ^ 2 * (p ⬝ᵥ p)) := by
    calc (p ⬝ᵥ p) ^ 2 = (z ⬝ᵥ (D *ᵥ (J *ᵥ (T *ᵥ p)))) ^ 2 := by rw [h1, h2]
      _ ≤ (z ⬝ᵥ z) * ((D *ᵥ (J *ᵥ (T *ᵥ p))) ⬝ᵥ (D *ᵥ (J *ᵥ (T *ᵥ p)))) := sq_dotProduct_le _ _
      _ ≤ (z ⬝ᵥ z) * ((J₁ / m) ^ 2 * ((T *ᵥ p) ⬝ᵥ (T *ᵥ p))) :=
          mul_le_mul_of_nonneg_left (hDJ _) (dotProduct_self_nonneg z)
      _ ≤ (z ⬝ᵥ z) * ((J₁ / m) ^ 2 * (p ⬝ᵥ p)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hT p) (sq_nonneg _))
            (dotProduct_self_nonneg z)
  have hp0 := dotProduct_self_nonneg p
  rcases hp0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (sq_nonneg _) (dotProduct_self_nonneg z)
  · have h4 : (p ⬝ᵥ p) * (p ⬝ᵥ p) ≤ (p ⬝ᵥ p) * ((J₁ / m) ^ 2 * (z ⬝ᵥ z)) := by
      nlinarith [h3]
    exact le_of_mul_le_mul_left h4 h0

/-- **The gauge-fixed coercivity with a curvature defect** (rs21 §9 at a background with
curvature; T. Bałaban, CMP 99 (1985), 389, (3.26)–(3.30)): let `R` fix the Laplacians `DᵀD μ`,
`T μ = 0`, and kill their orthogonal (the orthogonal projection onto them,
`Matrix.exists_projection_laplacian`), `T J = 1`, `‖T‖ ≤ 1`, `‖D J‖ ≤ J₁ / m`, and
`‖f‖ ≤ P m ‖D f‖` on `ker T`. Let `c ≥ 0` be an energy with `c (a - a') ≤ 2 c a + 2 c a'` and the
defect `c (D ν) ≤ e ‖ν‖²` (the curl of a gauge direction is the commutator with the curvature),
and `q ≥ 0` an energy invariant along the gauge directions of `ker T`. If every `a` is within
`C_d (m² c a + q a) + ‖a‖² / 2` of a gauge direction `D ν`, `T ν = 0` (the distance estimate
(6.5), its `ε` term absorbed), and `8 C_d e P⁴ (1 + J₁²) m⁴ ≤ 1/2`, then
`m⁻² ‖x‖² ≤ K' (c x + ‖R Dᵀ x‖² + m⁻² q x)`, `K' = 2 P² + (1 + 2 P² J₁²) (8 C_d + 1)`.
Write `x = D ν₀ + z`, `z ⊥ D (ker T)`: the distance estimate at `z` (`‖z‖ ≤ ‖z - D ν‖`) and
the defect give `‖z‖² ≤ 2 C_d (m² (2 c x + 2 e P² m² ‖D ν₀‖²) + q x)`;
`R Dᵀ x = DᵀD ν₀ + R Dᵀ z` with `‖R Dᵀ z‖ ≤ J₁ / m ‖z‖`
(`dotProduct_self_le_of_perp_kernel`) and `‖D ν₀‖ ≤ P m ‖DᵀD ν₀‖`. -/
theorem inv_sq_mul_dotProduct_le_of_defect (D : Matrix n Λ ℝ) (T : Matrix B Λ ℝ)
    (J : Matrix Λ B ℝ) (R : Matrix Λ Λ ℝ) (c q : (n → ℝ) → ℝ) {m P J₁ Cd e : ℝ}
    [DecidableEq B] (hm : 0 < m) (hCd : 0 ≤ Cd) (he : 0 ≤ e) (hTJ : T * J = 1)
    (hT : ∀ f, (T *ᵥ f) ⬝ᵥ (T *ᵥ f) ≤ f ⬝ᵥ f)
    (hDJ : ∀ g, (D *ᵥ (J *ᵥ g)) ⬝ᵥ (D *ᵥ (J *ᵥ g)) ≤ (J₁ / m) ^ 2 * (g ⬝ᵥ g))
    (hP : ∀ f, T *ᵥ f = 0 → f ⬝ᵥ f ≤ (P * m) ^ 2 * ((D *ᵥ f) ⬝ᵥ (D *ᵥ f)))
    (hRN : ∀ μ, T *ᵥ μ = 0 → R *ᵥ (Dᵀ *ᵥ (D *ᵥ μ)) = Dᵀ *ᵥ (D *ᵥ μ))
    (hkill : ∀ v, (∀ μ, T *ᵥ μ = 0 → v ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ μ)) = 0) → R *ᵥ v = 0)
    (hc0 : ∀ a, 0 ≤ c a) (hcsub : ∀ a a', c (a - a') ≤ 2 * c a + 2 * c a')
    (hcD : ∀ ν, c (D *ᵥ ν) ≤ e * (ν ⬝ᵥ ν)) (hq0 : ∀ a, 0 ≤ q a)
    (hqD : ∀ a ν, T *ᵥ ν = 0 → q (a - D *ᵥ ν) = q a)
    (hdist : ∀ a, ∃ ν, T *ᵥ ν = 0 ∧ (a - D *ᵥ ν) ⬝ᵥ (a - D *ᵥ ν) ≤
      Cd * (m ^ 2 * c a + q a) + (a ⬝ᵥ a) / 2)
    (hsmall : 8 * Cd * e * P ^ 4 * (1 + J₁ ^ 2) * m ^ 4 ≤ 1 / 2) (x : n → ℝ) :
    (m ^ 2)⁻¹ * (x ⬝ᵥ x) ≤ (2 * P ^ 2 + (1 + 2 * P ^ 2 * J₁ ^ 2) * (8 * Cd + 1)) *
      (c x + (R *ᵥ (Dᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Dᵀ *ᵥ x)) + (m ^ 2)⁻¹ * q x) := by
  classical
  set N : Submodule ℝ (Λ → ℝ) := LinearMap.ker (Matrix.toLin' T) with hN
  have hNm (μ : Λ → ℝ) : μ ∈ N ↔ T *ᵥ μ = 0 := by
    rw [hN, LinearMap.mem_ker, Matrix.toLin'_apply]
  obtain ⟨v, hv, hperp⟩ := exists_mem_forall_sub_dotProduct_eq_zero (N.map (Matrix.toLin' D)) x
  obtain ⟨ν₀, hν₀, rfl⟩ := Submodule.mem_map.1 hv
  rw [hNm] at hν₀
  rw [Matrix.toLin'_apply] at hperp
  obtain ⟨z, hz⟩ : ∃ z, z = x - D *ᵥ ν₀ := ⟨_, rfl⟩
  rw [← hz] at hperp
  have hzD (ν : Λ → ℝ) (hν : T *ᵥ ν = 0) : z ⬝ᵥ (D *ᵥ ν) = 0 :=
    hperp _ (Submodule.mem_map.2 ⟨ν, (hNm ν).2 hν, by rw [Matrix.toLin'_apply]⟩)
  have hxz : x = D *ᵥ ν₀ + z := by rw [hz]; abel
  -- Pythagoras
  have hX : x ⬝ᵥ x = (D *ᵥ ν₀) ⬝ᵥ (D *ᵥ ν₀) + z ⬝ᵥ z := by
    rw [hxz, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (D *ᵥ ν₀) z,
      hzD ν₀ hν₀]
    ring
  -- the distance estimate at `z`
  have hZ : z ⬝ᵥ z ≤ 2 * Cd * (m ^ 2 * (2 * c x + 2 * e * P ^ 2 * m ^ 2 *
      ((D *ᵥ ν₀) ⬝ᵥ (D *ᵥ ν₀))) + q x) := by
    obtain ⟨ν, hν, hd⟩ := hdist z
    have hzz : z ⬝ᵥ z ≤ (z - D *ᵥ ν) ⬝ᵥ (z - D *ᵥ ν) := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (D *ᵥ ν) z, hzD ν hν]
      linarith [dotProduct_self_nonneg (D *ᵥ ν)]
    have hcz : c z ≤ 2 * c x + 2 * e * P ^ 2 * m ^ 2 * ((D *ᵥ ν₀) ⬝ᵥ (D *ᵥ ν₀)) := by
      have h1 := hcsub x (D *ᵥ ν₀)
      rw [← hz] at h1
      have h2 := (hcD ν₀).trans (mul_le_mul_of_nonneg_left (hP ν₀ hν₀) he)
      have e2 : e * ((P * m) ^ 2 * ((D *ᵥ ν₀) ⬝ᵥ (D *ᵥ ν₀))) =
          e * P ^ 2 * m ^ 2 * ((D *ᵥ ν₀) ⬝ᵥ (D *ᵥ ν₀)) := by ring
      linarith
    have hqz : q z = q x := by rw [hz]; exact hqD x ν₀ hν₀
    rw [hqz] at hd
    have hm2 : 0 ≤ m ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hcz hm2
    have := mul_le_mul_of_nonneg_left this hCd
    nlinarith
  -- the Landau component
  have hp := dotProduct_self_le_of_perp_kernel D T J R hTJ hT hDJ hRN hkill z hzD
  have hRx : R *ᵥ (Dᵀ *ᵥ x) = Dᵀ *ᵥ (D *ᵥ ν₀) + R *ᵥ (Dᵀ *ᵥ z) := by
    rw [hxz, mulVec_add, mulVec_add, hRN ν₀ hν₀]
  have hΔ : (Dᵀ *ᵥ (D *ᵥ ν₀)) ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ ν₀)) ≤
      2 * ((R *ᵥ (Dᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Dᵀ *ᵥ x))) +
        2 * ((R *ᵥ (Dᵀ *ᵥ z)) ⬝ᵥ (R *ᵥ (Dᵀ *ᵥ z))) := by
    have e : Dᵀ *ᵥ (D *ᵥ ν₀) = R *ᵥ (Dᵀ *ᵥ x) - R *ᵥ (Dᵀ *ᵥ z) := by rw [hRx]; abel
    rw [e]
    have := add_dotProduct_add_le (R *ᵥ (Dᵀ *ᵥ x)) (-(R *ᵥ (Dᵀ *ᵥ z)))
    simpa [sub_eq_add_neg] using this
  have hY : (D *ᵥ ν₀) ⬝ᵥ (D *ᵥ ν₀) ≤ (P * m) ^ 2 *
      ((Dᵀ *ᵥ (D *ᵥ ν₀)) ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ ν₀))) := by
    have h1 : ((D *ᵥ ν₀) ⬝ᵥ (D *ᵥ ν₀)) ^ 2 ≤ ((D *ᵥ ν₀) ⬝ᵥ (D *ᵥ ν₀)) *
        ((P * m) ^ 2 * ((Dᵀ *ᵥ (D *ᵥ ν₀)) ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ ν₀)))) := by
      calc ((D *ᵥ ν₀) ⬝ᵥ (D *ᵥ ν₀)) ^ 2 = (ν₀ ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ ν₀))) ^ 2 := by
            rw [dotProduct_comm ν₀, mulVec_transpose, ← dotProduct_mulVec]
        _ ≤ (ν₀ ⬝ᵥ ν₀) * ((Dᵀ *ᵥ (D *ᵥ ν₀)) ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ ν₀))) := sq_dotProduct_le _ _
        _ ≤ ((P * m) ^ 2 * ((D *ᵥ ν₀) ⬝ᵥ (D *ᵥ ν₀))) *
            ((Dᵀ *ᵥ (D *ᵥ ν₀)) ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ ν₀))) :=
            mul_le_mul_of_nonneg_right (hP ν₀ hν₀) (dotProduct_self_nonneg _)
        _ = _ := by ring
    have hY0 := dotProduct_self_nonneg (D *ᵥ ν₀)
    rcases hY0.eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg (sq_nonneg _) (dotProduct_self_nonneg _)
    · have h2 : ((D *ᵥ ν₀) ⬝ᵥ (D *ᵥ ν₀)) * ((D *ᵥ ν₀) ⬝ᵥ (D *ᵥ ν₀)) ≤
          ((D *ᵥ ν₀) ⬝ᵥ (D *ᵥ ν₀)) *
            ((P * m) ^ 2 * ((Dᵀ *ᵥ (D *ᵥ ν₀)) ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ ν₀)))) := by nlinarith [h1]
      exact le_of_mul_le_mul_left h2 h0
  have hY' : (D *ᵥ ν₀) ⬝ᵥ (D *ᵥ ν₀) ≤ 2 * P ^ 2 * m ^ 2 *
      ((R *ᵥ (Dᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Dᵀ *ᵥ x))) + 2 * P ^ 2 * J₁ ^ 2 * (z ⬝ᵥ z) := by
    have hPm : 0 ≤ (P * m) ^ 2 := sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hΔ hPm
    have h2 := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 2 * (P * m) ^ 2)
    have e2 : 2 * (P * m) ^ 2 * ((J₁ / m) ^ 2 * (z ⬝ᵥ z)) = 2 * P ^ 2 * J₁ ^ 2 * (z ⬝ᵥ z) := by
      field_simp
    have e1 : (P * m) ^ 2 * (2 * ((R *ᵥ (Dᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Dᵀ *ᵥ x))) +
        2 * ((R *ᵥ (Dᵀ *ᵥ z)) ⬝ᵥ (R *ᵥ (Dᵀ *ᵥ z)))) =
        2 * P ^ 2 * m ^ 2 * ((R *ᵥ (Dᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Dᵀ *ᵥ x))) +
          2 * (P * m) ^ 2 * ((R *ᵥ (Dᵀ *ᵥ z)) ⬝ᵥ (R *ᵥ (Dᵀ *ᵥ z))) := by ring
    linarith
  have hsmall' : 8 * Cd * e * P ^ 4 * (1 + J₁ ^ 2) * (m ^ 2) ^ 2 ≤ 1 / 2 := by
    rw [← pow_mul]; exact hsmall
  exact defect_arith (by positivity) (dotProduct_self_nonneg _) (dotProduct_self_nonneg _)
    (hc0 x) (hq0 x) hCd he hX hZ hY' hsmall'

end Matrix
