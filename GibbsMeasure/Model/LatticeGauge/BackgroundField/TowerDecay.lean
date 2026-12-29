/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.TowerUniform
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.LocalConstraintDecay

/-!
# Decay of the `k`-step background field

T. Bałaban, CMP 102 (1985), Theorem 1 for the `(K + 1)`-fold block average `M^{K+1}` at the flat
field, with the decay part of the first bound of (190) (Proposition 9, p. 308) at constants
depending on `K`: the derivative of the volume-uniform `(K + 1)`-step
background field (`exists_uniform_towerBackgroundField`, `BackgroundField/TowerUniform.lean`)
decays exponentially at every data `B` in the ball, uniformly in the volume; the tower analogue of
`exists_uniform_backgroundField_decay`, by the generic weighted argument for local constraints
(`BackgroundField/LocalConstraintDecay.lean`).

**Constants.** The weighted inverse (`exists_norm_towerWeightIn_saddleInv_le`): `δ = ε / 2` and
`C_W = 2 K_c (κ_X + κ_Y)`, with `K_c`, `ε` the constants of the kernels of
`exists_abs_towerSaddle_apply_le` and `κ_X = d (2 / (1 - e^{-ε/2}))^d`,
`κ_Y = (K + 1) d (2 / (1 - e^{-ε/2}))^d` the exponential sums over the axial links and the rows
(`sum_towerRowPos_le`). The remainder (`exists_towerConstraintRemainder_lipschitz`): the radius `R`
of `exists_ball_towerConstraintC` and the Lipschitz constant `C_N` of
`norm_constraintRemainder_sub_le` with the row count of `card_filter_towerRowPos_le` at the range
`towerRadius L d K`.

**Theorem** (`exists_uniform_towerBackgroundField_decay`). The conclusion of
`exists_uniform_towerBackgroundField` on a smaller ball, and for every site `y` of the finest torus
and data `β`, `‖w (ξ′(B) β)‖ ≤ C ‖w' β‖` with the weights `e^{δ d(·, y)}` at the sites of the axial
links and at the positions of the rows (`towerRowPos`); kernel form:
`norm_apply_single_le_of_constraintWeightIn`. The ball is shrunk so that the solutions stay in the
ball of radius `R / 8` and `C_W C_N ‖ξ B‖ e^{δ (2 ρ_K + 5)} ≤ 1 / 2`
(`norm_constraintWeightIn_sub_le_of_forall`), `ρ_K = towerRadius L d K` the range of the constraint.

**Dependence on `K`.** All constants depend on `K`. It is inherited from
`exists_abs_towerSaddle_apply_le` (the kernel constant `K_c` and the rate `ε`, hence `δ = ε / 2`),
from `towerRadius` (the range `ρ_K = 2 d L + 2 L + L ρ_{K-1}` in the distance of the finest torus,
entering through the weight `e^{δ (2 ρ_K + 5)}` and the row count `e^{ρ_K}` in `C_N`), from the
ball of `exists_ball_towerConstraintC`, and from the factor `K + 1` in `κ_Y` and in the row count.
In units of the coarsest lattice the range is uniform in `K` (`towerRadius_le`:
`ρ_K ≤ (2 d + 2) L / (L - 1) · L^{K+1}`, `L ≥ 2`). Constants uniform in `K`, (190) in Bałaban's
scaled sup norms, are owed (Divergences REG-X, TowerDecay in scaled weights): they need the
pointwise flat endpoints of rs17 (27.12)–(27.13) and the second differences of (190).
-/

@[expose] public section

open Finset Filter Topology Metric Matrix

universe u

namespace LatticeGauge

variable {ι : Type u} [Fintype ι] [LinearOrder ι]

/-! ### The weighted inverse and the remainder of the tower, uniformly in the volume -/

section Constants

variable {A : Type*} [CStarAlgebra A] {L : ℕ} [NeZero L] {o : List ι}

variable (A L o) in
/-- **The inverse of the linearised `(K + 1)`-step equations in weighted norms, uniformly in the
volume**: there are `C_W ≥ 0` and `δ > 0`, depending on `d`, `L` and `K` only, such that on every
tower and for every site `y` of the finest torus `‖w (K⁻¹ z)‖ ≤ C_W ‖w' z‖`, `w`, `w'` the
weights `e^{δ d(·, y)}` at the sites of the axial links and the positions of the rows. The rate
`δ` is half the decay rate of the kernels of `exists_abs_towerSaddle_apply_le`. -/
theorem exists_norm_towerWeightIn_saddleInv_le (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (K : ℕ) :
    ∃ CW δ : ℝ, 0 ≤ CW ∧ 0 < δ ∧ ∀ (N : ℕ) [NeZero N] (y : ι → ZMod (towerSize L N (K + 1)))
      (z : (towerRows L N o K → A) × (Abelian.AxialLink L (towerSize L N K) o → A)),
      ‖constraintWeightIn A L (towerSize L N K) o (towerRowPos L N o K) δ y
          (constraintSaddleInv A L (towerSize L N K) o (towerConstraintMatrix L N o K) z)‖ ≤
        CW * ‖constraintWeightOut A L (towerSize L N K) o (towerRowPos L N o K) δ y z‖ := by
  obtain ⟨Kc, ε, hKc, hε, h⟩ := exists_abs_towerSaddle_apply_le L o ho ho' K
  set d := Fintype.card ι
  have hεδ : 0 < ε - ε / 2 := by linarith
  set κX : ℝ := d * (2 / (1 - Real.exp (-(ε - ε / 2)))) ^ d
  set κY : ℝ := ((K + 1) * d) * (2 / (1 - Real.exp (-(ε - ε / 2)))) ^ d
  have hp : 0 < 2 / (1 - Real.exp (-(ε - ε / 2))) := two_div_one_sub_exp_pos hεδ
  have hκX : 0 ≤ κX := by positivity
  have hκY : 0 ≤ κY := by positivity
  refine ⟨2 * (Kc * (κX + κY)), ε / 2, by positivity, by positivity, fun N _ y z ↦ ?_⟩
  obtain ⟨hH, hG, hΛ, hG'⟩ := h N
  exact norm_constraintWeightIn_saddleInv_le (A := A) (towerConstraintMatrix L N o K)
    (towerRowPos L N o K) hKc (by positivity) hκX hκY hH hG hΛ hG'
    (fun s ↦ Abelian.sum_exp_neg_mul_torusDist_axialLink_le s hεδ)
    (fun s ↦ (sum_towerRowPos_le K (fun y ↦ Real.exp (-((ε - ε / 2) * torusDist s y)))
      fun _ ↦ (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left (sum_exp_neg_mul_torusDist_le s hεδ) (by positivity)))
    y z

variable [FiniteDimensional ℂ A]

variable (A L o) in
/-- **The remainder of the tower is quadratically Lipschitz on a ball independent of the
volume**: there are `R > 0` and `C_N ≥ 0`, depending on `d`, `L`, `K`, `A` and `τ` only, such
that on every tower every component of the constraint is analytic on the ball of radius `R` and
`‖N x - N x'‖ ≤ C_N max (‖x‖, ‖x'‖) ‖x - x'‖` on the ball of radius `R / 8`
(`norm_constraintRemainder_sub_le` with the constants of `exists_uniform_towerBackgroundField`). -/
theorem exists_towerConstraintRemainder_lipschitz (K : ℕ) (τ : A →L[ℂ] ℂ) :
    ∃ R CN : ℝ, 0 < R ∧ 0 ≤ CN ∧ ∀ (N : ℕ) [NeZero N],
      (∀ r, AnalyticOnNhd ℂ (fun Z : LatticeLink (ι → ZMod (L * towerSize L N K)) ι → A ↦
        towerConstraintC A L N o K Z r) (ball 0 R)) ∧
      ∀ x x' : (Abelian.AxialLink L (towerSize L N K) o → A) × (towerRows L N o K → A),
        ‖x‖ ≤ R / 8 → ‖x'‖ ≤ R / 8 →
        ‖constraintRemainder A L (towerSize L N K) o (towerConstraintC A L N o K)
            (towerConstraintMatrix L N o K) τ x -
          constraintRemainder A L (towerSize L N K) o (towerConstraintC A L N o K)
            (towerConstraintMatrix L N o K) τ x'‖ ≤ CN * max ‖x‖ ‖x'‖ * ‖x - x'‖ := by
  set d := Fintype.card ι
  obtain ⟨R, hR, hball⟩ := exists_ball_towerConstraintC A L o K
  set MW : ℝ := (d * d * (d + 1) : ℝ) * (‖τ‖ * (1 + Real.exp (4 * R)))
  set Cnt : ℝ := ((K + 1) * d) * (Real.exp (towerRadius L d K) * (2 / (1 - Real.exp (-1))) ^ d)
  refine ⟨R, max (8 / R ^ 2) (‖traceRiesz τ‖ * (8 * (2 * MW / R) / (R / 2) ^ 2 +
    Cnt * ‖τ‖ * (16 / R ^ 2))), hR, le_max_of_le_left (by positivity),
    fun N _ ↦ ⟨fun r ↦ (hball N r).1, fun x x' hx hx' ↦ ?_⟩⟩
  exact norm_constraintRemainder_sub_le (pos := towerRowPos L N o K)
    (rG := towerRadius L d K) hR (fderiv_towerConstraintC_zero_axialEmbed K)
    (fun Z c l a h ↦ towerConstraintC_add_single_of_lt K Z c l a h)
    (fun c ↦ (hball N c).1) (fun c ↦ (hball N c).2) (by positivity)
    (fun l Z hZ ↦ by
      have hr : ∀ l', ‖Z l'‖ ≤ R := fun l' ↦
        (norm_le_pi_norm Z l').trans (mem_ball_zero_iff.1 hZ).le
      refine (norm_localWilson_le _ τ l Z hr).trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact_mod_cast card_plaquettesAt_le l)
    (fun y ↦ card_filter_towerRowPos_le K y _) hx hx'

end Constants

/-! ### The `k`-step background field with decay -/

section Main

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] {o : List ι}

variable (L) in
/-- **The volume-uniform `(K + 1)`-step background field with decay** (T. Bałaban, CMP 102 (1985),
Theorem 1 for `M^{K+1}` with the decay part of the first bound of (190), on the tower of tori, at
constants depending on `K`; Divergences REG-X). For a faithful trace
`τ` on a finite-dimensional C⋆-algebra `A`, an ordering `o` of all directions and `K` there are
`ε, r, δ > 0` and `C ≥ 0`, depending on `d`, `L`, `K`, `A` and `τ` only, such that on every tower
there is `ξ = (Y, μ)`, analytic on the ball of radius `ε` of the data `B` on the rows, with: `ξ B`
solves the equations (`IsConstraintCriticalEq`), `‖ξ B‖ ≤ C ‖B‖`,
`‖ξ B - K⁻¹ (B, 0)‖ ≤ C ‖B‖²`, `ξ B` is the only solution in the closed ball of radius `r`, and at
every such `B` the derivative decays exponentially: for every site `y` of the finest torus and
data `β`, `sup_j e^{δ d(j, y)} ‖(ξ′(B) β)(j)‖ ≤ C sup_c e^{δ d(pos c, y)} ‖β(c)‖`, `j` running
over the axial links at their sites and the rows at their positions (`constraintWeightIn`,
`rowWeight`; kernel form: `norm_apply_single_le_of_constraintWeightIn`). -/
theorem exists_uniform_towerBackgroundField_decay (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (K : ℕ)
    (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) :
    ∃ ε r C δ : ℝ, 0 < ε ∧ 0 < r ∧ 0 ≤ C ∧ 0 < δ ∧ ∀ (N : ℕ) [NeZero N],
      ∃ ξ : (towerRows L N o K → A) →
          (Abelian.AxialLink L (towerSize L N K) o → A) × (towerRows L N o K → A),
        AnalyticOnNhd ℂ ξ (ball 0 ε) ∧ ∀ B ∈ ball (0 : towerRows L N o K → A) ε,
          IsConstraintCriticalEq A L (towerSize L N K) o (towerConstraintC A L N o K) τ B (ξ B) ∧
          ‖ξ B‖ ≤ C * ‖B‖ ∧
          ‖ξ B - constraintSaddleInv A L (towerSize L N K) o (towerConstraintMatrix L N o K)
            (B, 0)‖ ≤ C * ‖B‖ ^ 2 ∧
          (∀ x ∈ closedBall (0 : (Abelian.AxialLink L (towerSize L N K) o → A) ×
              (towerRows L N o K → A)) r,
            IsConstraintCriticalEq A L (towerSize L N K) o (towerConstraintC A L N o K) τ B x →
              x = ξ B) ∧
          ∀ (y : ι → ZMod (towerSize L N (K + 1))) (β : towerRows L N o K → A),
            ‖constraintWeightIn A L (towerSize L N K) o (towerRowPos L N o K) δ y
                (fderiv ℂ ξ B β)‖ ≤
              C * ‖weighted (rowWeight (towerRowPos L N o K) δ y) β‖ := by
  set d := Fintype.card ι
  obtain ⟨ε₀, r, C₀, hε₀, hr, hC₀, hmain⟩ :=
    exists_uniform_towerBackgroundField L ho ho' K τ hτ hfaith
  obtain ⟨CW, δ, hCW, hδ, hWK⟩ := exists_norm_towerWeightIn_saddleInv_le A L o ho ho' K
  obtain ⟨R, CN, hR, hCN, hN⟩ := exists_towerConstraintRemainder_lipschitz A L o K τ
  set E := Real.exp (δ * (2 * towerRadius L d K + 5))
  set C₁ := |C₀| + 1
  have hC₁ : 0 < C₁ := by positivity
  set ε := min ε₀ (min (R / 8 / C₁) (1 / (4 * (CW + 1) * (CN + 1) * E * C₁)))
  have hε : 0 < ε := lt_min hε₀ (lt_min (by positivity) (by positivity))
  have hεε : ε ≤ ε₀ := min_le_left _ _
  have hρ : C₁ * ε ≤ R / 8 := by
    have h₁ : ε ≤ R / 8 / C₁ := (min_le_right _ _).trans (min_le_left _ _)
    calc C₁ * ε ≤ C₁ * (R / 8 / C₁) := by gcongr
      _ = R / 8 := by field_simp
  have hsmall : CW * (CN * (C₁ * ε) * E) ≤ 1 / 2 := by
    have h₁ : ε ≤ 1 / (4 * (CW + 1) * (CN + 1) * E * C₁) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hE : 0 < E := Real.exp_pos _
    calc CW * (CN * (C₁ * ε) * E)
        ≤ (CW + 1) * ((CN + 1) * (C₁ * ε) * E) := by
          gcongr
          · linarith
          · linarith
      _ ≤ (CW + 1) * ((CN + 1) * (C₁ * (1 / (4 * (CW + 1) * (CN + 1) * E * C₁))) * E) := by
          gcongr
      _ = 1 / 4 := by field_simp
      _ ≤ 1 / 2 := by norm_num
  refine ⟨ε, r, max C₀ (2 * CW), δ, hε, hr, le_max_of_le_left hC₀, hδ, fun N _ ↦ ?_⟩
  obtain ⟨ξ, hξan, hξ⟩ := hmain N
  obtain ⟨hball, hlip⟩ := hN N
  obtain ⟨hM, hS⟩ := isUnit_det_towerSaddle L o ho ho' K N
  have hsub : ball (0 : towerRows L N o K → A) ε ⊆ ball 0 ε₀ := ball_subset_ball hεε
  have hbound (B : towerRows L N o K → A) (hB : B ∈ ball 0 ε) : ‖ξ B‖ ≤ C₁ * ε := by
    have hB₁ : ‖B‖ ≤ ε := (mem_ball_zero_iff.1 hB).le
    calc ‖ξ B‖ ≤ C₀ * ‖B‖ := (hξ B (hsub hB)).2.1
      _ ≤ |C₀| * ‖B‖ := by gcongr; exact le_abs_self _
      _ ≤ C₁ * ε := by gcongr; linarith
  have hw := norm_constraintWeightIn_sub_le_of_forall (pos := towerRowPos L N o K)
    (rG := towerRadius L d K) (ρ := C₁ * ε) (ρ₀ := R / 8) (ε := ε) hτ hfaith
    (fderiv_towerConstraintC_zero_axialEmbed K) hM hS hR hball
    (fun Z c l a h ↦ towerConstraintC_add_single_of_lt K Z c l a h)
    (towerRadius_nonneg d K) hδ.le hCN hCW (by linarith) hlip (fun y z ↦ hWK N y z) hρ hsmall
    (fun B hB ↦ ⟨(hξ B (hsub hB)).1, hbound B hB⟩)
  refine ⟨ξ, hξan.mono hsub, fun B hB ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hξ B (hsub hB)
  refine ⟨h₁, h₂.trans (by gcongr; exact le_max_left _ _),
    h₃.trans (by gcongr; exact le_max_left _ _), h₄, fun y β ↦ ?_⟩
  exact (norm_constraintWeightIn_fderiv_le y (by positivity) (hξan.mono hsub)
    (fun B hB B' hB' ↦ hw B hB B' hB' y) hB β).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Main

end LatticeGauge
