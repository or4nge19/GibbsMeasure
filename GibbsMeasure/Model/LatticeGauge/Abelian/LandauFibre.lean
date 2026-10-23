/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The fibre inequality of the Landau form

T. Bałaban, CMP 95 (1984), 17, (1.69)–(1.90): in the Bloch decomposition over the coarse
momenta, the Landau form `𝒜_a = ∂*∂ + ∂ R ∂* + a Q*Q` of the block-mean averaged complex acts, on
the fibre of a coarse momentum `p′`, on the fields `A_l ∈ ℂ^d` labelled by the fine momenta
`p′ + l` of the class of `p′`. In units where the coarse lattice is the unit lattice, with the
gradient symbols `σ_l` (`|σ_l|² = Δ(p′ + l)`), the averaging symbols `u_l` (block mean) and
`v_l` (line sums), the coarse gradient symbol `b`, and the Landau vector `x` (the direction of
`Δ⁻¹ Q'*`), the fibre form is

  `∑_l (|σ_l|² |A_l|² - |⟨σ_l, A_l⟩|²) + (∑_l |g_l|² - |∑_l x̄_l g_l|² / ∑_l |x_l|²)
    + a ∑_μ |∑_l u_l v_{l μ} A_{l μ}|²`,

`g_l = ⟨σ_l, A_l⟩` the divergence: the curl, the Landau gauge-fixing term `‖R ∂* A‖²` and the
averaging term. **The fibre inequality** (`landauFibre_lower_bound`) bounds it below by
`γ ∑_l (1 + |σ_l|²) |A_l|²`, with `γ = landauFibreConst` depending only on five numbers: the
bound `C₀` of `|σ_{l₀}|²` at the low momentum `l₀`, lower bounds `c_u ≤ |u_{l₀}|` and
`c_v ≤ |v_{l₀ μ}| ≤ 1`, and bounds `K₁`, `K₂` of `∑_{l ≠ l₀} |u_l|² / |σ_l|⁴` and
`∑_{l ≠ l₀} |u_l|² |v_l|² / |σ_l|²`, under the gap `|σ_l|² ≥ 4` at the high momenta and the
averaged-complex relation `u_l v_{l μ} σ_{l μ} = u_l b_μ` (`Q ∂ = ∂₁ Q'`).

The proof follows Bałaban's analysis of the symbol (1.83)–(1.88) in a lower-bound form. Each
`A_l` splits into its longitudinal part `λ_l σ_l` and a transverse part `T_l ⊥ σ_l`
(`landauFibre_hodge`), so the curl term is `∑ |σ_l|² |T_l|²`. The divergences are
`g_l = |σ_l|² λ_l`, and the Landau term removes at most `|σ_{l₀}|⁴ |Λ|² / c_u²` from
`∑ |g_l|²`, `Λ = ∑ u_l λ_l = Q' λ`; then `λ_{l₀}` is controlled by `Λ` and the high momenta.
The averaging of `A` is `Λ b + u_{l₀} v_{l₀} ⊙ T_{l₀}` plus high momenta, and `Λ b` and
`u_{l₀} v_{l₀} ⊙ T_{l₀}` are uniformly transversal (`landauFibre_angle`): the vector
`n_μ = σ_μ / v̄_μ` is orthogonal to the second and has a uniform component along the first.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι]

/-! ### The longitudinal and transverse parts -/

section Hodge

/-- **The longitudinal and transverse parts of a vector** along `σ`: with `λ = ⟨σ, A⟩ / |σ|²` and
`T = A - λ σ`, `⟨σ, T⟩ = 0`, `|A|² = |T|² + |σ|² |λ|²`, `|σ|² |A|² - |⟨σ, A⟩|² = |σ|² |T|²` and
`⟨σ, A⟩ = |σ|² λ`. For `σ = 0`, `λ = 0` and `T = A`. -/
theorem landauFibre_hodge (σ A : EuclideanSpace ℂ ι) :
    ⟪σ, A - (⟪σ, A⟫_ℂ / ((‖σ‖ ^ 2 : ℝ) : ℂ)) • σ⟫_ℂ = 0 ∧
      ‖A‖ ^ 2 = ‖A - (⟪σ, A⟫_ℂ / ((‖σ‖ ^ 2 : ℝ) : ℂ)) • σ‖ ^ 2 +
        ‖σ‖ ^ 2 * ‖⟪σ, A⟫_ℂ / ((‖σ‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 ∧
      ‖σ‖ ^ 2 * ‖A‖ ^ 2 - ‖⟪σ, A⟫_ℂ‖ ^ 2 =
        ‖σ‖ ^ 2 * ‖A - (⟪σ, A⟫_ℂ / ((‖σ‖ ^ 2 : ℝ) : ℂ)) • σ‖ ^ 2 ∧
      ⟪σ, A⟫_ℂ = ((‖σ‖ ^ 2 : ℝ) : ℂ) * (⟪σ, A⟫_ℂ / ((‖σ‖ ^ 2 : ℝ) : ℂ)) := by
  by_cases hσ : σ = 0
  · subst hσ
    simp
  have hn : (‖σ‖ ^ 2 : ℝ) ≠ 0 := by positivity
  have hnc : ((‖σ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
  set t₀ := ⟪σ, A⟫_ℂ / ((‖σ‖ ^ 2 : ℝ) : ℂ)
  have hσσ : ⟪σ, σ⟫_ℂ = ((‖σ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hg : ⟪σ, A⟫_ℂ = ((‖σ‖ ^ 2 : ℝ) : ℂ) * t₀ := by
    simp only [t₀]
    field_simp
  have horth : ⟪σ, A - t₀ • σ⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, hσσ, hg]
    ring
  have hsplit : A = (A - t₀ • σ) + t₀ • σ := by abel
  have hnorm : ‖A‖ ^ 2 = ‖A - t₀ • σ‖ ^ 2 + ‖σ‖ ^ 2 * ‖t₀‖ ^ 2 := by
    conv_lhs => rw [hsplit]
    rw [@norm_add_sq ℂ, inner_smul_right, ← inner_conj_symm, horth, map_zero, mul_zero,
      map_zero, mul_zero, add_zero, norm_smul, mul_pow, mul_comm (‖t₀‖ ^ 2)]
  refine ⟨horth, hnorm, ?_, hg⟩
  rw [hnorm, hg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  ring

end Hodge

/-! ### Transversality -/

section Angle

/-- **The averaged longitudinal and transverse parts are uniformly transversal.** If
`⟨σ, T⟩ = 0`, `c_v ≤ |v_μ| ≤ 1` and `c_u ≤ |u|`, then for every `Λ`,
`κ (∑ |v_μ σ_μ Λ|² + |T|²) ≤ ∑ |v_μ σ_μ Λ + u v_μ T_μ|²`,
`κ = (c_v⁻² + ((1 + c_v⁻¹) / (c_u c_v))²)⁻¹`. -/
theorem landauFibre_angle (σ T : EuclideanSpace ℂ ι) (hT : ⟪σ, T⟫_ℂ = 0) {v : ι → ℂ} {cv cu : ℝ}
    (hcv : 0 < cv) (hv : ∀ μ, cv ≤ ‖v μ‖ ∧ ‖v μ‖ ≤ 1) (hcu : 0 < cu) {u : ℂ} (hu : cu ≤ ‖u‖)
    (Λ : ℂ) :
    (cv⁻¹ ^ 2 + ((1 + cv⁻¹) / (cu * cv)) ^ 2)⁻¹ *
        (∑ μ, ‖v μ * σ μ * Λ‖ ^ 2 + ‖T‖ ^ 2) ≤
      ∑ μ, ‖v μ * σ μ * Λ + u * v μ * T μ‖ ^ 2 := by
  set W := ∑ μ, ‖v μ * σ μ * Λ + u * v μ * T μ‖ ^ 2
  set Z := ∑ μ, ‖v μ * σ μ * Λ‖ ^ 2
  have hv0 : ∀ μ, v μ ≠ 0 := fun μ h ↦ by
    have := (hv μ).1
    rw [h, norm_zero] at this
    linarith
  -- the normal vector `n_μ = σ_μ / v̄_μ`
  have hT' : ∑ μ, star (σ μ) * T μ = 0 := by
    rw [← hT, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact sum_congr rfl fun μ _ ↦ mul_comm _ _
  have hnY : ∑ μ, star (σ μ / star (v μ)) * (v μ * σ μ * Λ + u * v μ * T μ) =
      ((‖σ‖ ^ 2 : ℝ) : ℂ) * Λ := by
    have e : ∀ μ, star (σ μ / star (v μ)) * (v μ * σ μ * Λ + u * v μ * T μ) =
        ((‖σ μ‖ ^ 2 : ℝ) : ℂ) * Λ + u * (star (σ μ) * T μ) := fun μ ↦ by
      rw [star_div₀, star_star]
      have h1 : star (σ μ) * σ μ = ((‖σ μ‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      field_simp [hv0 μ]
      rw [← h1]
      ring
    rw [sum_congr rfl fun μ _ ↦ e μ, sum_add_distrib, ← mul_sum, hT', mul_zero, add_zero,
      ← sum_mul, EuclideanSpace.norm_sq_eq]
    push_cast
    rfl
  -- Cauchy–Schwarz
  have hnn : ∑ μ, ‖σ μ / star (v μ)‖ ^ 2 ≤ cv⁻¹ ^ 2 * ‖σ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_sum]
    refine sum_le_sum fun μ _ ↦ ?_
    rw [norm_div, norm_star, div_pow]
    have h1 : cv ^ 2 ≤ ‖v μ‖ ^ 2 := pow_le_pow_left₀ hcv.le (hv μ).1 2
    rw [div_le_iff₀ (pow_pos (hcv.trans_le (hv μ).1) 2)]
    calc ‖σ μ‖ ^ 2 = cv⁻¹ ^ 2 * ‖σ μ‖ ^ 2 * cv ^ 2 := by field_simp
      _ ≤ cv⁻¹ ^ 2 * ‖σ μ‖ ^ 2 * ‖v μ‖ ^ 2 := by gcongr
  have hCS : ‖∑ μ, star (σ μ / star (v μ)) * (v μ * σ μ * Λ + u * v μ * T μ)‖ ^ 2 ≤
      (∑ μ, ‖σ μ / star (v μ)‖ ^ 2) * W := by
    have := norm_inner_le_norm (𝕜 := ℂ)
      (EuclideanSpace.equiv ι ℂ |>.symm fun μ ↦ σ μ / star (v μ))
      (EuclideanSpace.equiv ι ℂ |>.symm fun μ ↦ v μ * σ μ * Λ + u * v μ * T μ)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    have e1 : ‖(EuclideanSpace.equiv ι ℂ).symm fun μ ↦ σ μ / star (v μ)‖ ^ 2 =
        ∑ μ, ‖σ μ / star (v μ)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    have e2 : ‖(EuclideanSpace.equiv ι ℂ).symm fun μ ↦ v μ * σ μ * Λ + u * v μ * T μ‖ ^ 2 = W := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    have e3 : WithLp.ofLp ((EuclideanSpace.equiv ι ℂ).symm
          fun μ ↦ v μ * σ μ * Λ + u * v μ * T μ) ⬝ᵥ
        star (WithLp.ofLp ((EuclideanSpace.equiv ι ℂ).symm fun μ ↦ σ μ / star (v μ))) =
        ∑ μ, star (σ μ / star (v μ)) * (v μ * σ μ * Λ + u * v μ * T μ) := by
      simp only [dotProduct, Pi.star_apply]
      exact sum_congr rfl fun μ _ ↦ mul_comm _ _
    rw [e3] at this
    calc ‖∑ μ, star (σ μ / star (v μ)) * (v μ * σ μ * Λ + u * v μ * T μ)‖ ^ 2
        ≤ (‖(EuclideanSpace.equiv ι ℂ).symm fun μ ↦ σ μ / star (v μ)‖ *
            ‖(EuclideanSpace.equiv ι ℂ).symm fun μ ↦ v μ * σ μ * Λ + u * v μ * T μ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = _ := by rw [mul_pow, e1, e2]
  have hW0 : 0 ≤ W := sum_nonneg fun _ _ ↦ by positivity
  -- the longitudinal part: `Z ≤ cv⁻² W`
  have hZ : Z ≤ cv⁻¹ ^ 2 * W := by
    have hZΛ : Z ≤ ‖σ‖ ^ 2 * ‖Λ‖ ^ 2 := by
      simp only [Z, EuclideanSpace.norm_sq_eq, sum_mul]
      refine sum_le_sum fun μ _ ↦ ?_
      rw [norm_mul, norm_mul, mul_pow, mul_pow]
      have : ‖v μ‖ ^ 2 ≤ 1 := by
        have := (hv μ).2
        nlinarith [norm_nonneg (v μ)]
      nlinarith [sq_nonneg ‖σ μ‖, sq_nonneg ‖Λ‖, mul_nonneg (sq_nonneg ‖σ μ‖) (sq_nonneg ‖Λ‖)]
    rcases (sq_nonneg ‖σ‖).lt_or_eq with hσ | hσ
    · have h1 := hCS
      rw [hnY, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow] at h1
      have h2 : (‖σ‖ ^ 2) ^ 2 * ‖Λ‖ ^ 2 ≤ cv⁻¹ ^ 2 * ‖σ‖ ^ 2 * W :=
        h1.trans (mul_le_mul_of_nonneg_right hnn hW0)
      have h3 : ‖σ‖ ^ 2 * ‖Λ‖ ^ 2 ≤ cv⁻¹ ^ 2 * W := by
        refine le_of_mul_le_mul_left ?_ hσ
        calc ‖σ‖ ^ 2 * (‖σ‖ ^ 2 * ‖Λ‖ ^ 2) = (‖σ‖ ^ 2) ^ 2 * ‖Λ‖ ^ 2 := by ring
          _ ≤ cv⁻¹ ^ 2 * ‖σ‖ ^ 2 * W := h2
          _ = ‖σ‖ ^ 2 * (cv⁻¹ ^ 2 * W) := by ring
      exact hZΛ.trans h3
    · rw [← hσ, zero_mul] at hZΛ
      exact hZΛ.trans (by positivity)
  -- the transverse part: `|T| ≤ (1 + cv⁻¹) / (cu cv) √W`
  have hT2 : ‖T‖ ^ 2 ≤ ((1 + cv⁻¹) / (cu * cv)) ^ 2 * W := by
    set Y : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm fun μ ↦ u * v μ * T μ
    set Zv : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm fun μ ↦ v μ * σ μ * Λ
    have hYZ : ‖Zv + Y‖ ^ 2 = W := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    have hZv : ‖Zv‖ ^ 2 = Z := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    have hY : cu * cv * ‖T‖ ≤ ‖Y‖ := by
      have h1 : (cu * cv) ^ 2 * ‖T‖ ^ 2 ≤ ‖Y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, mul_sum]
        refine sum_le_sum fun μ _ ↦ ?_
        change (cu * cv) ^ 2 * ‖T μ‖ ^ 2 ≤ ‖u * v μ * T μ‖ ^ 2
        rw [norm_mul, norm_mul, mul_pow, mul_pow, mul_pow]
        have h2 : cu ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ hcu.le hu 2
        have h3 : cv ^ 2 ≤ ‖v μ‖ ^ 2 := pow_le_pow_left₀ hcv.le (hv μ).1 2
        have := mul_le_mul h2 h3 (by positivity) (by positivity)
        nlinarith [sq_nonneg ‖T μ‖]
      have h1' : (cu * cv * ‖T‖) ^ 2 ≤ ‖Y‖ ^ 2 := by rw [mul_pow]; exact h1
      exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h1'
    have htri : ‖Y‖ ≤ ‖Zv + Y‖ + ‖Zv‖ := by
      calc ‖Y‖ = ‖(Zv + Y) - Zv‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖Zv + Y‖ + ‖Zv‖ := norm_sub_le _ _
    have hZv' : ‖Zv‖ ≤ cv⁻¹ * ‖Zv + Y‖ := by
      have h1 : ‖Zv‖ ^ 2 ≤ (cv⁻¹ * ‖Zv + Y‖) ^ 2 := by
        rw [hZv, mul_pow, hYZ]; exact hZ
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
    have hT1 : ‖T‖ ≤ (1 + cv⁻¹) / (cu * cv) * ‖Zv + Y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hcu hcv)]
      nlinarith [norm_nonneg (Zv + Y)]
    calc ‖T‖ ^ 2 ≤ ((1 + cv⁻¹) / (cu * cv) * ‖Zv + Y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hT1 2
      _ = ((1 + cv⁻¹) / (cu * cv)) ^ 2 * W := by rw [mul_pow, hYZ]
  have hpos : 0 < cv⁻¹ ^ 2 + ((1 + cv⁻¹) / (cu * cv)) ^ 2 := by positivity
  rw [inv_mul_le_iff₀ hpos]
  nlinarith [hZ, hT2]

end Angle

/-! ### Auxiliary estimates -/

section Aux

variable {J : Type*}

/-- Cauchy–Schwarz for finite sums of products of complex numbers. -/
theorem norm_sum_mul_sq_le (s : Finset J) (p q : J → ℂ) :
    ‖∑ j ∈ s, p j * q j‖ ^ 2 ≤ (∑ j ∈ s, ‖p j‖ ^ 2) * ∑ j ∈ s, ‖q j‖ ^ 2 := by
  have h1 : ‖∑ j ∈ s, p j * q j‖ ≤ ∑ j ∈ s, ‖p j‖ * ‖q j‖ :=
    (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ ↦ norm_mul _ _))
  calc ‖∑ j ∈ s, p j * q j‖ ^ 2 ≤ (∑ j ∈ s, ‖p j‖ * ‖q j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq s _ _

/-- `|p + e|² ≥ |p|² / 2 - |e|²`. -/
theorem half_norm_sq_sub_norm_sq_le (p e : ℂ) : ‖p‖ ^ 2 / 2 - ‖e‖ ^ 2 ≤ ‖p + e‖ ^ 2 := by
  have h : ‖p‖ ≤ ‖p + e‖ + ‖e‖ := by
    calc ‖p‖ = ‖(p + e) - e‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖p + e‖ + ‖e‖ := norm_sub_le _ _
  nlinarith [norm_nonneg p, norm_nonneg e, norm_nonneg (p + e), sq_nonneg (‖p + e‖ - ‖e‖)]

end Aux

/-! ### The fibre inequality -/

section Fibre

/-- **The constant of the fibre inequality** in terms of the bound `C₀` of `|σ_{l₀}|²`, the
lower bounds `c_u`, `c_v` of the averaging symbols at `l₀`, the sums `K₁`, `K₂` over the high
momenta and the coupling `a`. -/
noncomputable def landauFibreConst (C₀ cu cv K₁ K₂ a : ℝ) : ℝ :=
  (max (max (5 / 2) (5 / 4 + (1 + C₀) * (2 / cu ^ 2) * C₀ * K₁))
    (max ((1 + C₀) / ((1 + 2 * a * K₂)⁻¹ * a *
        (cv⁻¹ ^ 2 + ((1 + cv⁻¹) / (cu * cv)) ^ 2)⁻¹ / 2))
      (((5 / 4 + (1 + C₀) * (2 / cu ^ 2) * C₀ * K₁) * C₀ / cu ^ 2 + (1 + C₀) * (2 / cu ^ 2)) /
        ((1 + 2 * a * K₂)⁻¹ * a * (cv⁻¹ ^ 2 + ((1 + cv⁻¹) / (cu * cv)) ^ 2)⁻¹ / 2 *
          cv ^ 2))))⁻¹

/-- **The assembly of the fibre inequality** from scalar bounds: with the curl `Cu ≥ Ch` (`Ch`
its high momenta), the Landau term `D ≥ 0`, the averaging `X`, the longitudinal low-momentum
quantity `Z ≥ 0` and the transverse low-momentum quantity `τ ≥ 0`, if
`X ≥ κ/2 (c_v² Z + τ) - K₂ Ch`, the transverse target is at most `5/4 Ch + (1 + C₀) τ` and the
longitudinal one at most `α₁ D + α₂ Z`, then the target is at most `γ⁻¹ (Cu + D + a X)`. -/
theorem landauFibre_assemble {C₀ cu cv K₁ K₂ a Cu Ch D X Z τ TT TL : ℝ}
    (hcu : 0 < cu) (hcv : 0 < cv) (hK₂ : 0 ≤ K₂) (ha : 0 < a) (hCh : 0 ≤ Ch)
    (hChCu : Ch ≤ Cu) (hD : 0 ≤ D) (hZ : 0 ≤ Z) (hτ : 0 ≤ τ) (hX0 : 0 ≤ X)
    (hX : (cv⁻¹ ^ 2 + ((1 + cv⁻¹) / (cu * cv)) ^ 2)⁻¹ / 2 * (cv ^ 2 * Z + τ) - K₂ * Ch ≤ X)
    (hTT : TT ≤ 5 / 4 * Ch + (1 + C₀) * τ)
    (hTL : TL ≤ (5 / 4 + (1 + C₀) * (2 / cu ^ 2) * C₀ * K₁) * D +
      ((5 / 4 + (1 + C₀) * (2 / cu ^ 2) * C₀ * K₁) * C₀ / cu ^ 2 + (1 + C₀) * (2 / cu ^ 2)) * Z) :
    landauFibreConst C₀ cu cv K₁ K₂ a * (TT + TL) ≤ Cu + D + a * X := by
  set κ := (cv⁻¹ ^ 2 + ((1 + cv⁻¹) / (cu * cv)) ^ 2)⁻¹ with hκ
  set α₁ := 5 / 4 + (1 + C₀) * (2 / cu ^ 2) * C₀ * K₁ with hα₁
  set α₂ := α₁ * C₀ / cu ^ 2 + (1 + C₀) * (2 / cu ^ 2) with hα₂
  set θ := (1 + 2 * a * K₂)⁻¹ with hθ
  set m := θ * a * κ / 2 with hm
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by rw [hθ]; exact inv_le_one_of_one_le₀ (by nlinarith)
  have hθK : θ * a * K₂ ≤ 1 / 2 := by
    rw [hθ, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hm0 : 0 < m := by rw [hm]; positivity
  -- `Ch / 2 + D + m (c_v² Z + τ) ≤ Cu + D + a X`
  have hF : Ch / 2 + D + m * (cv ^ 2 * Z) + m * τ ≤ Cu + D + a * X := by
    have hm' : m * (cv ^ 2 * Z) + m * τ =
        θ * a * (κ / 2 * (cv ^ 2 * Z + τ) - K₂ * Ch) + θ * a * (K₂ * Ch) := by rw [hm]; ring
    have hX' : θ * a * (κ / 2 * (cv ^ 2 * Z + τ) - K₂ * Ch) ≤ θ * a * X :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    have h1 : θ * a * X ≤ a * X := by
      have := mul_le_mul_of_nonneg_right hθ1 (mul_nonneg ha.le hX0)
      linarith [mul_assoc θ a X]
    have h4 : θ * a * (K₂ * Ch) ≤ Ch / 2 := by
      have := mul_le_mul_of_nonneg_right hθK hCh
      linarith [show θ * a * K₂ * Ch = θ * a * (K₂ * Ch) by ring]
    linarith
  set Ctot := max (max (5 / 2) α₁) (max ((1 + C₀) / m) (α₂ / (m * cv ^ 2))) with hCtot
  have hCpos : 0 < Ctot :=
    lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans (le_max_left _ _))
  have hconst : landauFibreConst C₀ cu cv K₁ K₂ a = Ctot⁻¹ := by
    rw [landauFibreConst, hCtot, hα₂, hα₁, hm, hθ, hκ]
  have c1 : 5 / 2 ≤ Ctot := (le_max_left _ _).trans (le_max_left _ _)
  have c2 : α₁ ≤ Ctot := (le_max_right _ _).trans (le_max_left _ _)
  have c3 : (1 + C₀) / m ≤ Ctot := (le_max_left _ _).trans (le_max_right _ _)
  have c4 : α₂ / (m * cv ^ 2) ≤ Ctot := (le_max_right _ _).trans (le_max_right _ _)
  have c3' : 1 + C₀ ≤ Ctot * m := by rwa [div_le_iff₀ hm0] at c3
  have c4' : α₂ ≤ Ctot * (m * cv ^ 2) := by rwa [div_le_iff₀ (by positivity)] at c4
  have hbound : TT + TL ≤ Ctot * (Ch / 2 + D + m * (cv ^ 2 * Z) + m * τ) := by
    have e1 : 5 / 4 * Ch ≤ Ctot * (Ch / 2) := by nlinarith
    have e2 : α₁ * D ≤ Ctot * D := mul_le_mul_of_nonneg_right c2 hD
    have e3 : (1 + C₀) * τ ≤ Ctot * (m * τ) := by
      have := mul_le_mul_of_nonneg_right c3' hτ
      linarith [mul_assoc Ctot m τ]
    have e4 : α₂ * Z ≤ Ctot * (m * (cv ^ 2 * Z)) := by
      have := mul_le_mul_of_nonneg_right c4' hZ
      linarith [show Ctot * (m * cv ^ 2) * Z = Ctot * (m * (cv ^ 2 * Z)) by ring]
    linarith
  rw [hconst]
  calc Ctot⁻¹ * (TT + TL) ≤ Ctot⁻¹ * (Ctot * (Ch / 2 + D + m * (cv ^ 2 * Z) + m * τ)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hCpos.le)
    _ = Ch / 2 + D + m * (cv ^ 2 * Z) + m * τ := by field_simp
    _ ≤ Cu + D + a * X := hF

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- **The Landau term removes at most `(C₀ / c_u²) |σ_{l₀}|² |Λ|²`** and at most the whole
divergence: with `x_l = c ū_l / |σ_l|²` where `σ_l ≠ 0`, `g_l = |σ_l|² t_l` and `Λ = ∑ u_l t_l`,
`|∑ x̄_l g_l|² / ∑ |x_l|² ≤ (C₀ / c_u²) |σ_{l₀}|² |Λ|²` and `≤ ∑ |g_l|²`. -/
theorem landauFibre_landauTerm_le (σ : J → EuclideanSpace ℂ ι) (u x t g : J → ℂ) (j₀ : J)
    {C₀ cu : ℝ} (hC₀ : ‖σ j₀‖ ^ 2 ≤ C₀) (hcu : 0 < cu) (hu₀ : cu ≤ ‖u j₀‖)
    (hgt : ∀ j, g j = ((‖σ j‖ ^ 2 : ℝ) : ℂ) * t j) (ht0 : ∀ j, σ j = 0 → t j = 0)
    (hx : ∃ c : ℂ, ∀ j, σ j ≠ 0 → x j = c * star (u j) / ((‖σ j‖ ^ 2 : ℝ) : ℂ))
    (hzero : σ j₀ = 0 → ∀ j, j ≠ j₀ → u j = 0) :
    ‖∑ j, star (x j) * g j‖ ^ 2 / ∑ j, ‖x j‖ ^ 2 ≤
        C₀ / cu ^ 2 * (‖σ j₀‖ ^ 2 * ‖∑ j, u j * t j‖ ^ 2) ∧
      ‖∑ j, star (x j) * g j‖ ^ 2 / ∑ j, ‖x j‖ ^ 2 ≤ ∑ j, ‖g j‖ ^ 2 := by
  obtain ⟨c, hc⟩ := hx
  set Λ := ∑ j, u j * t j with hΛ
  have hxgΛ : ∑ j, star (x j) * g j = star c * Λ := by
    rw [hΛ, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hσj : σ j = 0
    · rw [hgt j, ht0 j hσj, mul_zero, mul_zero, mul_zero, mul_zero]
    · have hn : ((‖σ j‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        have : 0 < ‖σ j‖ := norm_pos_iff.2 hσj
        exact_mod_cast (by positivity : (‖σ j‖ ^ 2 : ℝ) ≠ 0)
      rw [hc j hσj, hgt j, star_div₀, star_mul', star_star, Complex.star_def,
        Complex.conj_ofReal]
      field_simp
  have hR0 : 0 ≤ C₀ / cu ^ 2 * (‖σ j₀‖ ^ 2 * ‖Λ‖ ^ 2) := by
    have : 0 ≤ C₀ := (sq_nonneg _).trans hC₀
    positivity
  constructor
  · by_cases hc0 : c = 0
    · rw [hxgΛ, hc0, star_zero, zero_mul, norm_zero]; simpa using hR0
    by_cases hσ0 : σ j₀ = 0
    · have hΛ0 : Λ = 0 := by
        rw [hΛ]
        refine sum_eq_zero fun j _ ↦ ?_
        by_cases hj : j = j₀
        · rw [hj, ht0 j₀ hσ0, mul_zero]
        · rw [hzero hσ0 j hj, zero_mul]
      rw [hxgΛ, hΛ0, mul_zero, norm_zero]; simp
    have hσpos : 0 < ‖σ j₀‖ := norm_pos_iff.2 hσ0
    have hxj₀ : ‖x j₀‖ ^ 2 = ‖c‖ ^ 2 * ‖u j₀‖ ^ 2 / (‖σ j₀‖ ^ 2) ^ 2 := by
      rw [hc j₀ hσ0, norm_div, norm_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      ring
    have hxsum : ‖c‖ ^ 2 * cu ^ 2 / (‖σ j₀‖ ^ 2) ^ 2 ≤ ∑ j, ‖x j‖ ^ 2 := by
      calc ‖c‖ ^ 2 * cu ^ 2 / (‖σ j₀‖ ^ 2) ^ 2 ≤ ‖x j₀‖ ^ 2 := by
            rw [hxj₀]
            have := pow_le_pow_left₀ hcu.le hu₀ 2
            gcongr
        _ ≤ ∑ j, ‖x j‖ ^ 2 :=
            single_le_sum (f := fun j ↦ ‖x j‖ ^ 2) (fun j _ ↦ by positivity) (mem_univ j₀)
    have hcpos : 0 < ‖c‖ ^ 2 * cu ^ 2 / (‖σ j₀‖ ^ 2) ^ 2 := by
      have : 0 < ‖c‖ := norm_pos_iff.2 hc0
      positivity
    rw [hxgΛ, norm_mul, norm_star, mul_pow]
    calc ‖c‖ ^ 2 * ‖Λ‖ ^ 2 / ∑ j, ‖x j‖ ^ 2
        ≤ ‖c‖ ^ 2 * ‖Λ‖ ^ 2 / (‖c‖ ^ 2 * cu ^ 2 / (‖σ j₀‖ ^ 2) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hcpos hxsum
      _ = ‖σ j₀‖ ^ 2 / cu ^ 2 * (‖σ j₀‖ ^ 2 * ‖Λ‖ ^ 2) := by
          have : 0 < ‖c‖ := norm_pos_iff.2 hc0
          field_simp
      _ ≤ C₀ / cu ^ 2 * (‖σ j₀‖ ^ 2 * ‖Λ‖ ^ 2) := by gcongr
  · rcases (sum_nonneg fun j (_ : j ∈ univ) ↦ by positivity : 0 ≤ ∑ j, ‖x j‖ ^ 2).lt_or_eq
      with hpos | hzero'
    · rw [div_le_iff₀ hpos]
      have := norm_sum_mul_sq_le univ (fun j ↦ star (x j)) g
      simp only [norm_star] at this
      linarith [mul_comm (∑ j, ‖x j‖ ^ 2) (∑ j, ‖g j‖ ^ 2)]
    · rw [← hzero', div_zero]
      exact sum_nonneg fun j _ ↦ by positivity

/-- **The longitudinal target**: with `Δ_l ≥ 4` off `l₀`, `Δ_{l₀} ≤ C₀`, `c_u ≤ |u_{l₀}|`,
`∑_{l ≠ l₀} |u_l|² / Δ_l² ≤ K₁` and `∑ Δ_l² |t_l|² ≤ D + (C₀ / c_u²) Δ_{l₀} |Λ|²`,
`Λ = ∑ u_l t_l`, the longitudinal target `∑ (1 + Δ_l) Δ_l |t_l|²` is at most
`α₁ D + α₂ Δ_{l₀} |Λ|²`. -/
theorem landauFibre_longitudinal (Δ : J → ℝ) (u t : J → ℂ) (j₀ : J) {C₀ cu K₁ D : ℝ}
    (hΔ0 : ∀ j, 0 ≤ Δ j) (hgap : ∀ j, j ≠ j₀ → 4 ≤ Δ j) (hC₀ : Δ j₀ ≤ C₀) (hcu : 0 < cu)
    (hu₀ : cu ≤ ‖u j₀‖) (hK₁ : ∑ j ∈ univ.erase j₀, ‖u j‖ ^ 2 / Δ j ^ 2 ≤ K₁)
    (hG2 : ∑ j, Δ j ^ 2 * ‖t j‖ ^ 2 ≤ D + C₀ / cu ^ 2 * (Δ j₀ * ‖∑ j, u j * t j‖ ^ 2)) :
    ∑ j, (1 + Δ j) * (Δ j * ‖t j‖ ^ 2) ≤
      (5 / 4 + (1 + C₀) * (2 / cu ^ 2) * C₀ * K₁) * D +
        ((5 / 4 + (1 + C₀) * (2 / cu ^ 2) * C₀ * K₁) * C₀ / cu ^ 2 + (1 + C₀) * (2 / cu ^ 2)) *
          (Δ j₀ * ‖∑ j, u j * t j‖ ^ 2) := by
  set Λ := ∑ j, u j * t j with hΛ
  set G2 := ∑ j, Δ j ^ 2 * ‖t j‖ ^ 2 with hG2def
  set G2h := ∑ j ∈ univ.erase j₀, Δ j ^ 2 * ‖t j‖ ^ 2 with hG2h
  have hC₀0 : 0 ≤ C₀ := (hΔ0 j₀).trans hC₀
  have hK₁0 : 0 ≤ K₁ := (sum_nonneg fun j _ ↦ by positivity).trans hK₁
  have hG20 : 0 ≤ G2 := sum_nonneg fun j _ ↦ by positivity
  have hG2split : G2 = G2h + Δ j₀ ^ 2 * ‖t j₀‖ ^ 2 := by
    rw [hG2def, hG2h, ← add_sum_erase _ _ (mem_univ j₀), add_comm]
  have hG2h_le : G2h ≤ G2 := by
    have : 0 ≤ Δ j₀ ^ 2 * ‖t j₀‖ ^ 2 := by positivity
    linarith
  have hhigh : ‖∑ j ∈ univ.erase j₀, u j * t j‖ ^ 2 ≤ K₁ * G2 := by
    have e : ∑ j ∈ univ.erase j₀, u j * t j = ∑ j ∈ univ.erase j₀,
        (u j / ((Δ j : ℝ) : ℂ)) * (((Δ j : ℝ) : ℂ) * t j) := sum_congr rfl fun j hj ↦ by
      have h4 := hgap j (ne_of_mem_erase hj)
      have : ((Δ j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Δ j ≠ 0)
      field_simp
    rw [e]
    refine (norm_sum_mul_sq_le _ _ _).trans ?_
    have e1 : ∑ j ∈ univ.erase j₀, ‖u j / ((Δ j : ℝ) : ℂ)‖ ^ 2 =
        ∑ j ∈ univ.erase j₀, ‖u j‖ ^ 2 / Δ j ^ 2 := sum_congr rfl fun j _ ↦ by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hΔ0 j), div_pow]
    have e2 : ∑ j ∈ univ.erase j₀, ‖((Δ j : ℝ) : ℂ) * t j‖ ^ 2 = G2h :=
      sum_congr rfl fun j _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hΔ0 j), mul_pow]
    rw [e1, e2]
    exact mul_le_mul hK₁ hG2h_le (sum_nonneg fun j _ ↦ by positivity) hK₁0
  have hlow : Δ j₀ * ‖t j₀‖ ^ 2 ≤ 2 / cu ^ 2 * (Δ j₀ * ‖Λ‖ ^ 2 + C₀ * K₁ * G2) := by
    have hsplit : u j₀ * t j₀ = Λ - ∑ j ∈ univ.erase j₀, u j * t j := by
      rw [hΛ, ← add_sum_erase _ _ (mem_univ j₀), add_sub_cancel_right]
    have h1 : ‖u j₀‖ ^ 2 * ‖t j₀‖ ^ 2 ≤ 2 * ‖Λ‖ ^ 2 + 2 * (K₁ * G2) := by
      have := norm_sub_le Λ (∑ j ∈ univ.erase j₀, u j * t j)
      rw [← hsplit, norm_mul] at this
      have h2 : (‖u j₀‖ * ‖t j₀‖) ^ 2 ≤
          2 * ‖Λ‖ ^ 2 + 2 * ‖∑ j ∈ univ.erase j₀, u j * t j‖ ^ 2 := by
        nlinarith [sq_nonneg (‖Λ‖ - ‖∑ j ∈ univ.erase j₀, u j * t j‖),
          mul_nonneg (norm_nonneg (u j₀)) (norm_nonneg (t j₀))]
      rw [mul_pow] at h2
      linarith [hhigh]
    have h2 : cu ^ 2 * ‖t j₀‖ ^ 2 ≤ 2 * ‖Λ‖ ^ 2 + 2 * (K₁ * G2) :=
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcu.le hu₀ 2) (by positivity)) h1
    have h3 : ‖t j₀‖ ^ 2 ≤ 2 / cu ^ 2 * (‖Λ‖ ^ 2 + K₁ * G2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    calc Δ j₀ * ‖t j₀‖ ^ 2 ≤ Δ j₀ * (2 / cu ^ 2 * (‖Λ‖ ^ 2 + K₁ * G2)) :=
          mul_le_mul_of_nonneg_left h3 (hΔ0 j₀)
      _ = 2 / cu ^ 2 * (Δ j₀ * ‖Λ‖ ^ 2 + Δ j₀ * K₁ * G2) := by ring
      _ ≤ 2 / cu ^ 2 * (Δ j₀ * ‖Λ‖ ^ 2 + C₀ * K₁ * G2) := by gcongr
  have hhi : ∑ j ∈ univ.erase j₀, (1 + Δ j) * (Δ j * ‖t j‖ ^ 2) ≤ 5 / 4 * G2h := by
    rw [hG2h, mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    have h4 := hgap j (ne_of_mem_erase hj)
    have h5 : (1 + Δ j) * Δ j ≤ 5 / 4 * Δ j ^ 2 := by nlinarith
    have h6 : 0 ≤ ‖t j‖ ^ 2 := sq_nonneg _
    calc (1 + Δ j) * (Δ j * ‖t j‖ ^ 2) = ((1 + Δ j) * Δ j) * ‖t j‖ ^ 2 := by ring
      _ ≤ (5 / 4 * Δ j ^ 2) * ‖t j‖ ^ 2 := mul_le_mul_of_nonneg_right h5 h6
      _ = 5 / 4 * (Δ j ^ 2 * ‖t j‖ ^ 2) := by ring
  have hlo : (1 + Δ j₀) * (Δ j₀ * ‖t j₀‖ ^ 2) ≤
      (1 + C₀) * (2 / cu ^ 2 * (Δ j₀ * ‖Λ‖ ^ 2 + C₀ * K₁ * G2)) :=
    mul_le_mul (by linarith) hlow (by have := hΔ0 j₀; positivity) (by linarith)
  rw [← add_sum_erase _ _ (mem_univ j₀)]
  set α₁ := 5 / 4 + (1 + C₀) * (2 / cu ^ 2) * C₀ * K₁ with hα₁
  have hα₁0 : 0 ≤ α₁ := by rw [hα₁]; positivity
  have hΛ0 : 0 ≤ Δ j₀ * ‖Λ‖ ^ 2 := by have := hΔ0 j₀; positivity
  have step1 : (1 + Δ j₀) * (Δ j₀ * ‖t j₀‖ ^ 2) +
      ∑ j ∈ univ.erase j₀, (1 + Δ j) * (Δ j * ‖t j‖ ^ 2) ≤
      α₁ * G2 + (1 + C₀) * (2 / cu ^ 2) * (Δ j₀ * ‖Λ‖ ^ 2) := by
    have e : (1 + C₀) * (2 / cu ^ 2 * (Δ j₀ * ‖Λ‖ ^ 2 + C₀ * K₁ * G2)) + 5 / 4 * G2 =
        α₁ * G2 + (1 + C₀) * (2 / cu ^ 2) * (Δ j₀ * ‖Λ‖ ^ 2) := by rw [hα₁]; ring
    linarith
  have step2 : α₁ * G2 ≤ α₁ * (D + C₀ / cu ^ 2 * (Δ j₀ * ‖Λ‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hG2 hα₁0
  have e2 : α₁ * (D + C₀ / cu ^ 2 * (Δ j₀ * ‖Λ‖ ^ 2)) +
      (1 + C₀) * (2 / cu ^ 2) * (Δ j₀ * ‖Λ‖ ^ 2) =
      α₁ * D + (α₁ * C₀ / cu ^ 2 + (1 + C₀) * (2 / cu ^ 2)) * (Δ j₀ * ‖Λ‖ ^ 2) := by ring
  linarith

/-- **The high-momentum part of the averaging**: if `Δ_l > 0` off `l₀` and
`∑_{l ≠ l₀} |u_l|² |v_l|² / Δ_l ≤ K₂`, then
`∑_μ |∑_{l ≠ l₀} u_l v_{l μ} T_{l μ}|² ≤ K₂ ∑_{l ≠ l₀} Δ_l |T_l|²`. -/
theorem landauFibre_high (Δ : J → ℝ) (u : J → ℂ) (v : J → ι → ℂ) (T : J → EuclideanSpace ℂ ι)
    (j₀ : J) {K₂ : ℝ} (hΔ : ∀ j, j ≠ j₀ → 0 < Δ j)
    (hK₂ : ∑ j ∈ univ.erase j₀, ‖u j‖ ^ 2 * (∑ μ, ‖v j μ‖ ^ 2) / Δ j ≤ K₂) :
    ∑ μ, ‖∑ j ∈ univ.erase j₀, u j * v j μ * T j μ‖ ^ 2 ≤
      K₂ * ∑ j ∈ univ.erase j₀, Δ j * ‖T j‖ ^ 2 := by
  have hCh0 : 0 ≤ ∑ j ∈ univ.erase j₀, Δ j * ‖T j‖ ^ 2 :=
    sum_nonneg fun j hj ↦ mul_nonneg (hΔ j (ne_of_mem_erase hj)).le (sq_nonneg _)
  have hμ : ∀ μ, ‖∑ j ∈ univ.erase j₀, u j * v j μ * T j μ‖ ^ 2 ≤
      (∑ j ∈ univ.erase j₀, ‖u j‖ ^ 2 * ‖v j μ‖ ^ 2 / Δ j) *
        ∑ j ∈ univ.erase j₀, Δ j * ‖T j μ‖ ^ 2 := fun μ ↦ by
    have e : ∑ j ∈ univ.erase j₀, u j * v j μ * T j μ = ∑ j ∈ univ.erase j₀,
        (u j * v j μ / ((Real.sqrt (Δ j) : ℝ) : ℂ)) *
          (((Real.sqrt (Δ j) : ℝ) : ℂ) * T j μ) := sum_congr rfl fun j hj ↦ by
      have : ((Real.sqrt (Δ j) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 (hΔ j (ne_of_mem_erase hj))).ne'
      field_simp
    rw [e]
    refine (norm_sum_mul_sq_le _ _ _).trans (le_of_eq ?_)
    congr 1
    · refine sum_congr rfl fun j hj ↦ ?_
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        div_pow, mul_pow, Real.sq_sqrt (hΔ j (ne_of_mem_erase hj)).le]
    · refine sum_congr rfl fun j hj ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (hΔ j (ne_of_mem_erase hj)).le]
  refine (sum_le_sum fun μ _ ↦ hμ μ).trans ?_
  have hp : ∀ μ, 0 ≤ ∑ j ∈ univ.erase j₀, ‖u j‖ ^ 2 * ‖v j μ‖ ^ 2 / Δ j := fun μ ↦
    sum_nonneg fun j hj ↦ div_nonneg (by positivity) (hΔ j (ne_of_mem_erase hj)).le
  have hq : ∀ μ, 0 ≤ ∑ j ∈ univ.erase j₀, Δ j * ‖T j μ‖ ^ 2 := fun μ ↦
    sum_nonneg fun j hj ↦ mul_nonneg (hΔ j (ne_of_mem_erase hj)).le (sq_nonneg _)
  have hpq : ∑ μ, (∑ j ∈ univ.erase j₀, ‖u j‖ ^ 2 * ‖v j μ‖ ^ 2 / Δ j) *
      ∑ j ∈ univ.erase j₀, Δ j * ‖T j μ‖ ^ 2 ≤
      (∑ μ, ∑ j ∈ univ.erase j₀, ‖u j‖ ^ 2 * ‖v j μ‖ ^ 2 / Δ j) *
        ∑ μ, ∑ j ∈ univ.erase j₀, Δ j * ‖T j μ‖ ^ 2 := by
    rw [sum_mul]
    refine sum_le_sum fun μ _ ↦ mul_le_mul_of_nonneg_left ?_ (hp μ)
    exact single_le_sum (f := fun μ ↦ ∑ j ∈ univ.erase j₀, Δ j * ‖T j μ‖ ^ 2)
      (fun μ _ ↦ hq μ) (mem_univ μ)
  refine hpq.trans ?_
  have e1 : ∑ μ, ∑ j ∈ univ.erase j₀, ‖u j‖ ^ 2 * ‖v j μ‖ ^ 2 / Δ j =
      ∑ j ∈ univ.erase j₀, ‖u j‖ ^ 2 * (∑ μ, ‖v j μ‖ ^ 2) / Δ j := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum, sum_div]
  have e2 : ∑ μ, ∑ j ∈ univ.erase j₀, Δ j * ‖T j μ‖ ^ 2 =
      ∑ j ∈ univ.erase j₀, Δ j * ‖T j‖ ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sum, EuclideanSpace.norm_sq_eq]
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right hK₂ hCh0

/-- **The fibre inequality of the Landau form** (T. Bałaban, CMP 95 (1984), 17, (1.90), on one
fibre of the Bloch decomposition, in units of the coarse lattice). With the gradient symbols `σ`,
the coarse gradient symbol `b`, the averaging symbols `u`, `v` (`u_l v_{l μ} σ_{l μ} = u_l b_μ`)
and a Landau vector `x` along `ū_l / |σ_l|²`, under the gap `|σ_l|² ≥ 4` off the low momentum
`l₀` and the bounds `C₀`, `c_u`, `c_v`, `K₁`, `K₂`,
`γ ∑_l (1 + |σ_l|²) |A_l|² ≤ curl + Landau + a · averaging`, `γ = landauFibreConst`. -/
theorem landauFibre_lower_bound (σ : J → EuclideanSpace ℂ ι) (b : ι → ℂ) (u : J → ℂ)
    (v : J → ι → ℂ) (x : J → ℂ) (j₀ : J) {C₀ cu cv K₁ K₂ a : ℝ}
    (hσv : ∀ j μ, u j * v j μ * σ j μ = u j * b μ)
    (hgap : ∀ j, j ≠ j₀ → 4 ≤ ‖σ j‖ ^ 2) (hC₀ : ‖σ j₀‖ ^ 2 ≤ C₀) (hcu : 0 < cu)
    (hu₀ : cu ≤ ‖u j₀‖) (hcv : 0 < cv) (hv₀ : ∀ μ, cv ≤ ‖v j₀ μ‖ ∧ ‖v j₀ μ‖ ≤ 1)
    (hK₁ : ∑ j ∈ univ.erase j₀, ‖u j‖ ^ 2 / (‖σ j‖ ^ 2) ^ 2 ≤ K₁)
    (hK₂ : ∑ j ∈ univ.erase j₀, ‖u j‖ ^ 2 * (∑ μ, ‖v j μ‖ ^ 2) / ‖σ j‖ ^ 2 ≤ K₂)
    (hx : ∃ c : ℂ, ∀ j, σ j ≠ 0 → x j = c * star (u j) / ((‖σ j‖ ^ 2 : ℝ) : ℂ))
    (hzero : σ j₀ = 0 → ∀ j, j ≠ j₀ → u j = 0) (ha : 0 < a) (A : J → EuclideanSpace ℂ ι) :
    landauFibreConst C₀ cu cv K₁ K₂ a * ∑ j, (1 + ‖σ j‖ ^ 2) * ‖A j‖ ^ 2 ≤
      ∑ j, (‖σ j‖ ^ 2 * ‖A j‖ ^ 2 - ‖⟪σ j, A j⟫_ℂ‖ ^ 2) +
        (∑ j, ‖⟪σ j, A j⟫_ℂ‖ ^ 2 -
          ‖∑ j, star (x j) * ⟪σ j, A j⟫_ℂ‖ ^ 2 / ∑ j, ‖x j‖ ^ 2) +
        a * ∑ μ, ‖∑ j, u j * v j μ * A j μ‖ ^ 2 := by
  have hK₁0 : 0 ≤ K₁ := (sum_nonneg fun j _ ↦ by positivity).trans hK₁
  have hK₂0 : 0 ≤ K₂ := (sum_nonneg fun j _ ↦ div_nonneg (mul_nonneg (sq_nonneg _)
    (sum_nonneg fun μ _ ↦ sq_nonneg _)) (sq_nonneg _)).trans hK₂
  have hC₀0 : 0 ≤ C₀ := (sq_nonneg _).trans hC₀
  have hu0 : u j₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu₀; linarith
  -- the decomposition
  set t : J → ℂ := fun j ↦ ⟪σ j, A j⟫_ℂ / ((‖σ j‖ ^ 2 : ℝ) : ℂ) with ht
  set T : J → EuclideanSpace ℂ ι := fun j ↦ A j - t j • σ j with hT
  have hH := fun j ↦ landauFibre_hodge (σ j) (A j)
  have hT1 : ∀ j, ⟪σ j, T j⟫_ℂ = 0 := fun j ↦ (hH j).1
  have hT2 : ∀ j, ‖A j‖ ^ 2 = ‖T j‖ ^ 2 + ‖σ j‖ ^ 2 * ‖t j‖ ^ 2 := fun j ↦ (hH j).2.1
  have hT3 : ∀ j, ‖σ j‖ ^ 2 * ‖A j‖ ^ 2 - ‖⟪σ j, A j⟫_ℂ‖ ^ 2 = ‖σ j‖ ^ 2 * ‖T j‖ ^ 2 :=
    fun j ↦ (hH j).2.2.1
  have hT4 : ∀ j, ⟪σ j, A j⟫_ℂ = ((‖σ j‖ ^ 2 : ℝ) : ℂ) * t j := fun j ↦ (hH j).2.2.2
  have ht0 : ∀ j, σ j = 0 → t j = 0 := fun j h ↦ by simp [ht, h]
  -- the Landau term
  obtain ⟨hP1, hP2⟩ := landauFibre_landauTerm_le σ u x t (fun j ↦ ⟪σ j, A j⟫_ℂ) j₀ hC₀ hcu hu₀
    hT4 ht0 hx hzero
  set Λ := ∑ j, u j * t j with hΛ
  set G2 := ∑ j, ‖⟪σ j, A j⟫_ℂ‖ ^ 2 with hG2
  set P := ‖∑ j, star (x j) * ⟪σ j, A j⟫_ℂ‖ ^ 2 / ∑ j, ‖x j‖ ^ 2 with hP
  have hG2t : G2 = ∑ j, (‖σ j‖ ^ 2) ^ 2 * ‖t j‖ ^ 2 := sum_congr rfl fun j _ ↦ by
    rw [hT4, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_pow]
  have hTL := landauFibre_longitudinal (fun j ↦ ‖σ j‖ ^ 2) u t j₀ (D := G2 - P)
    (fun j ↦ sq_nonneg _) hgap hC₀ hcu hu₀ hK₁ (by rw [← hG2t]; linarith)
  -- the averaging
  have hb : ∀ μ, b μ = v j₀ μ * σ j₀ μ := fun μ ↦ by
    have := hσv j₀ μ
    rw [mul_assoc] at this
    exact (mul_left_cancel₀ hu0 this).symm
  have hXdec : ∀ μ, ∑ j, u j * v j μ * A j μ = (v j₀ μ * σ j₀ μ * Λ +
      u j₀ * v j₀ μ * T j₀ μ) + ∑ j ∈ univ.erase j₀, u j * v j μ * T j μ := fun μ ↦ by
    have hA : ∀ j, A j μ = T j μ + t j * σ j μ := fun j ↦ by
      simp only [hT, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have e : ∀ j, u j * v j μ * A j μ = u j * v j μ * T j μ + t j * u j * b μ := fun j ↦ by
      rw [hA]
      linear_combination t j * hσv j μ
    rw [sum_congr rfl fun j _ ↦ e j, sum_add_distrib, ← add_sum_erase _ _ (mem_univ j₀),
      ← hb, ← sum_mul, hΛ]
    rw [show ∑ j, t j * u j = ∑ j, u j * t j from sum_congr rfl fun j _ ↦ mul_comm _ _]
    ring
  have hE := landauFibre_high (fun j ↦ ‖σ j‖ ^ 2) u v T j₀ (fun j hj ↦ by
    have := hgap j hj; linarith) hK₂
  have hangle := landauFibre_angle (σ j₀) (T j₀) (hT1 j₀) hcv hv₀ hcu hu₀ Λ
  set κ := (cv⁻¹ ^ 2 + ((1 + cv⁻¹) / (cu * cv)) ^ 2)⁻¹ with hκ
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hZ : cv ^ 2 * (‖σ j₀‖ ^ 2 * ‖Λ‖ ^ 2) ≤ ∑ μ, ‖v j₀ μ * σ j₀ μ * Λ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_mul, mul_sum]
    refine sum_le_sum fun μ _ ↦ ?_
    rw [norm_mul, norm_mul, mul_pow, mul_pow]
    have := pow_le_pow_left₀ hcv.le (hv₀ μ).1 2
    have h0 : 0 ≤ ‖σ j₀ μ‖ ^ 2 * ‖Λ‖ ^ 2 := by positivity
    nlinarith
  set Ch := ∑ j ∈ univ.erase j₀, ‖σ j‖ ^ 2 * ‖T j‖ ^ 2 with hCh
  have hXlow : κ / 2 * (cv ^ 2 * (‖σ j₀‖ ^ 2 * ‖Λ‖ ^ 2) + ‖T j₀‖ ^ 2) - K₂ * Ch ≤
      ∑ μ, ‖∑ j, u j * v j μ * A j μ‖ ^ 2 := by
    have h1 : ∀ μ, ‖v j₀ μ * σ j₀ μ * Λ + u j₀ * v j₀ μ * T j₀ μ‖ ^ 2 / 2 -
        ‖∑ j ∈ univ.erase j₀, u j * v j μ * T j μ‖ ^ 2 ≤
          ‖∑ j, u j * v j μ * A j μ‖ ^ 2 := fun μ ↦ by
      rw [hXdec μ]
      exact half_norm_sq_sub_norm_sq_le _ _
    have h2 := sum_le_sum fun μ (_ : μ ∈ univ) ↦ h1 μ
    rw [sum_sub_distrib, ← sum_div] at h2
    have h3 : κ * (cv ^ 2 * (‖σ j₀‖ ^ 2 * ‖Λ‖ ^ 2) + ‖T j₀‖ ^ 2) ≤
        ∑ μ, ‖v j₀ μ * σ j₀ μ * Λ + u j₀ * v j₀ μ * T j₀ μ‖ ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) hκ0.le) hangle
    linarith
  -- the curl
  have hcurl : ∑ j, (‖σ j‖ ^ 2 * ‖A j‖ ^ 2 - ‖⟪σ j, A j⟫_ℂ‖ ^ 2) =
      Ch + ‖σ j₀‖ ^ 2 * ‖T j₀‖ ^ 2 := by
    rw [sum_congr rfl fun j _ ↦ hT3 j, ← add_sum_erase _ _ (mem_univ j₀), add_comm]
  have hTT : ∑ j, (1 + ‖σ j‖ ^ 2) * ‖T j‖ ^ 2 ≤ 5 / 4 * Ch + (1 + C₀) * ‖T j₀‖ ^ 2 := by
    rw [← add_sum_erase _ _ (mem_univ j₀), hCh, mul_sum]
    have hhi : ∑ j ∈ univ.erase j₀, (1 + ‖σ j‖ ^ 2) * ‖T j‖ ^ 2 ≤
        ∑ j ∈ univ.erase j₀, 5 / 4 * (‖σ j‖ ^ 2 * ‖T j‖ ^ 2) := sum_le_sum fun j hj ↦ by
      have h4 := hgap j (ne_of_mem_erase hj)
      have h6 : 0 ≤ ‖T j‖ ^ 2 := sq_nonneg _
      nlinarith
    have hlo : (1 + ‖σ j₀‖ ^ 2) * ‖T j₀‖ ^ 2 ≤ (1 + C₀) * ‖T j₀‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have htarget : ∑ j, (1 + ‖σ j‖ ^ 2) * ‖A j‖ ^ 2 =
      ∑ j, (1 + ‖σ j‖ ^ 2) * ‖T j‖ ^ 2 + ∑ j, (1 + ‖σ j‖ ^ 2) * (‖σ j‖ ^ 2 * ‖t j‖ ^ 2) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [hT2 j]; ring
  have hCh0 : 0 ≤ Ch := sum_nonneg fun j _ ↦ by positivity
  have hfinal := landauFibre_assemble (a := a) (C₀ := C₀) (K₁ := K₁) hcu hcv hK₂0 ha hCh0
    (le_add_of_nonneg_right (by positivity : 0 ≤ ‖σ j₀‖ ^ 2 * ‖T j₀‖ ^ 2))
    (sub_nonneg.2 hP2) (by positivity : 0 ≤ ‖σ j₀‖ ^ 2 * ‖Λ‖ ^ 2) (sq_nonneg ‖T j₀‖)
    (sum_nonneg fun μ _ ↦ sq_nonneg _) hXlow hTT hTL
  rw [htarget, hcurl]
  exact hfinal

/-- **The fibre inequality in coordinates**: `landauFibre_lower_bound` for fields `σ_l, A_l ∈ ℂ^ι`,
with `|σ|² = ∑_μ |σ_μ|²` and `⟨σ, A⟩ = ∑_μ σ̄_μ A_μ`. -/
theorem landauFibre_lower_bound_coord (σ : J → ι → ℂ) (b : ι → ℂ) (u : J → ℂ)
    (v : J → ι → ℂ) (x : J → ℂ) (j₀ : J) {C₀ cu cv K₁ K₂ a : ℝ}
    (hσv : ∀ j μ, u j * v j μ * σ j μ = u j * b μ)
    (hgap : ∀ j, j ≠ j₀ → 4 ≤ ∑ μ, ‖σ j μ‖ ^ 2) (hC₀ : ∑ μ, ‖σ j₀ μ‖ ^ 2 ≤ C₀) (hcu : 0 < cu)
    (hu₀ : cu ≤ ‖u j₀‖) (hcv : 0 < cv) (hv₀ : ∀ μ, cv ≤ ‖v j₀ μ‖ ∧ ‖v j₀ μ‖ ≤ 1)
    (hK₁ : ∑ j ∈ univ.erase j₀, ‖u j‖ ^ 2 / (∑ μ, ‖σ j μ‖ ^ 2) ^ 2 ≤ K₁)
    (hK₂ : ∑ j ∈ univ.erase j₀, ‖u j‖ ^ 2 * (∑ μ, ‖v j μ‖ ^ 2) / ∑ μ, ‖σ j μ‖ ^ 2 ≤ K₂)
    (hx : ∃ c : ℂ, ∀ j, σ j ≠ 0 → x j = c * star (u j) / ((∑ μ, ‖σ j μ‖ ^ 2 : ℝ) : ℂ))
    (hzero : σ j₀ = 0 → ∀ j, j ≠ j₀ → u j = 0) (ha : 0 < a) (A : J → ι → ℂ) :
    landauFibreConst C₀ cu cv K₁ K₂ a * ∑ j, (1 + ∑ μ, ‖σ j μ‖ ^ 2) * ∑ μ, ‖A j μ‖ ^ 2 ≤
      ∑ j, ((∑ μ, ‖σ j μ‖ ^ 2) * (∑ μ, ‖A j μ‖ ^ 2) - ‖∑ μ, star (σ j μ) * A j μ‖ ^ 2) +
        (∑ j, ‖∑ μ, star (σ j μ) * A j μ‖ ^ 2 -
          ‖∑ j, star (x j) * ∑ μ, star (σ j μ) * A j μ‖ ^ 2 / ∑ j, ‖x j‖ ^ 2) +
        a * ∑ μ, ‖∑ j, u j * v j μ * A j μ‖ ^ 2 := by
  have hn (f : ι → ℂ) : ‖(EuclideanSpace.equiv ι ℂ).symm f‖ ^ 2 = ∑ μ, ‖f μ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hi (f g : ι → ℂ) : ⟪(EuclideanSpace.equiv ι ℂ).symm f, (EuclideanSpace.equiv ι ℂ).symm g⟫_ℂ =
      ∑ μ, star (f μ) * g μ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply]
    exact sum_congr rfl fun μ _ ↦ mul_comm _ _
  have hap (f : ι → ℂ) (μ : ι) : (EuclideanSpace.equiv ι ℂ).symm f μ = f μ := rfl
  have h0 (f : ι → ℂ) : (EuclideanSpace.equiv ι ℂ).symm f = 0 → f = 0 := fun h ↦ by
    simpa using congrArg (EuclideanSpace.equiv ι ℂ) h
  obtain ⟨c, hc⟩ := hx
  have h := landauFibre_lower_bound (fun j ↦ (EuclideanSpace.equiv ι ℂ).symm (σ j)) b u v x j₀
    (C₀ := C₀) (cu := cu) (cv := cv) (K₁ := K₁) (K₂ := K₂) (a := a) hσv
    (fun j hj ↦ by rw [hn]; exact hgap j hj) (by rw [hn]; exact hC₀) hcu hu₀ hcv hv₀
    (by simpa only [hn] using hK₁) (by simpa only [hn] using hK₂)
    ⟨c, fun j hj ↦ by
      rw [hn]
      exact hc j fun h' ↦ hj (by rw [h']; exact map_zero _)⟩
    (fun h' ↦ hzero (h0 _ h')) ha (fun j ↦ (EuclideanSpace.equiv ι ℂ).symm (A j))
  simpa only [hn, hi, hap] using h

end Fibre

/-! ### Lagrange's identity for the curl symbol -/

section Lagrange

/-- **A symmetric double sum with zero diagonal** is twice the sum over `μ < ν`. -/
theorem sum_sum_eq_two_mul_sum_lt [LinearOrder ι] (G : ι → ι → ℝ)
    (hsymm : ∀ μ ν, G μ ν = G ν μ) (hdiag : ∀ μ, G μ μ = 0) :
    ∑ μ, ∑ ν, G μ ν = 2 * ∑ q : {q : ι × ι // q.1 < q.2}, G q.1.1 q.1.2 := by
  have h3 : ∑ q : {q : ι × ι // q.1 < q.2}, G q.1.1 q.1.2 =
      ∑ μ, ∑ ν, if μ < ν then G μ ν else 0 := by
    rw [← Finset.sum_subtype (univ.filter fun q : ι × ι ↦ q.1 < q.2) (by simp)
      (fun q ↦ G q.1 q.2), Finset.sum_filter, Fintype.sum_prod_type]
  have h4 : ∑ μ, ∑ ν, (if ν < μ then G μ ν else 0) = ∑ μ, ∑ ν, if μ < ν then G μ ν else 0 := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ by rw [hsymm]
  have h1 : ∑ μ, ∑ ν, G μ ν =
      ∑ μ, ∑ ν, ((if μ < ν then G μ ν else 0) + if ν < μ then G μ ν else 0) := by
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
    rcases lt_trichotomy μ ν with h | rfl | h
    · simp [h, h.not_gt]
    · simp [hdiag]
    · simp [h, h.not_gt]
  rw [h1]
  simp only [sum_add_distrib]
  rw [h4, h3]
  ring

/-- `∑_{μ, ν} |σ_μ a_ν - σ_ν a_μ|² = 2 (|σ|² |a|² - |⟨σ, a⟩|²)`. -/
theorem sum_sum_norm_sq_mul_sub_mul (σ a : ι → ℂ) :
    ∑ μ, ∑ ν, ‖σ μ * a ν - σ ν * a μ‖ ^ 2 =
      2 * ((∑ μ, ‖σ μ‖ ^ 2) * (∑ μ, ‖a μ‖ ^ 2) - ‖∑ μ, star (σ μ) * a μ‖ ^ 2) := by
  have e (μ ν : ι) : ‖σ μ * a ν - σ ν * a μ‖ ^ 2 =
      ‖σ μ‖ ^ 2 * ‖a ν‖ ^ 2 + ‖σ ν‖ ^ 2 * ‖a μ‖ ^ 2 -
        2 * (star (σ μ) * a μ * star (star (σ ν) * a ν)).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, star_mul', RCLike.star_def,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hA : ∑ μ, ∑ ν, ‖σ ν‖ ^ 2 * ‖a μ‖ ^ 2 = (∑ μ, ‖σ μ‖ ^ 2) * ∑ μ, ‖a μ‖ ^ 2 := by
    rw [Finset.sum_comm, sum_mul_sum]
  have hA' : ∑ μ, ∑ ν, ‖σ μ‖ ^ 2 * ‖a ν‖ ^ 2 = (∑ μ, ‖σ μ‖ ^ 2) * ∑ μ, ‖a μ‖ ^ 2 := by
    rw [sum_mul_sum]
  have hR : ∑ μ, ∑ ν, (star (σ μ) * a μ * star (star (σ ν) * a ν)).re =
      ‖∑ μ, star (σ μ) * a μ‖ ^ 2 := by
    simp only [← Complex.re_sum, ← mul_sum, ← sum_mul, ← star_sum]
    rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsum : ∑ μ, ∑ ν, ‖σ μ * a ν - σ ν * a μ‖ ^ 2 =
      (∑ μ, ∑ ν, ‖σ μ‖ ^ 2 * ‖a ν‖ ^ 2) + (∑ μ, ∑ ν, ‖σ ν‖ ^ 2 * ‖a μ‖ ^ 2) -
        2 * ∑ μ, ∑ ν, (star (σ μ) * a μ * star (star (σ ν) * a ν)).re := by
    simp only [e, sum_sub_distrib, sum_add_distrib, mul_sum]
  rw [hsum, hA, hA', hR]
  ring

/-- **Lagrange's identity for the curl symbol**:
`∑_{μ < ν} |σ_μ a_ν - σ_ν a_μ|² = |σ|² |a|² - |⟨σ, a⟩|²`. -/
theorem sum_lt_norm_sq_mul_sub_mul [LinearOrder ι] (σ a : ι → ℂ) :
    ∑ q : {q : ι × ι // q.1 < q.2}, ‖σ q.1.1 * a q.1.2 - σ q.1.2 * a q.1.1‖ ^ 2 =
      (∑ μ, ‖σ μ‖ ^ 2) * (∑ μ, ‖a μ‖ ^ 2) - ‖∑ μ, star (σ μ) * a μ‖ ^ 2 := by
  have h := sum_sum_eq_two_mul_sum_lt (fun μ ν ↦ ‖σ μ * a ν - σ ν * a μ‖ ^ 2)
    (fun μ ν ↦ by rw [← norm_neg, neg_sub])
    (fun μ ↦ by simp)
  beta_reduce at h
  rw [sum_sum_norm_sq_mul_sub_mul] at h
  linarith

end Lagrange

end LatticeGauge.Abelian
