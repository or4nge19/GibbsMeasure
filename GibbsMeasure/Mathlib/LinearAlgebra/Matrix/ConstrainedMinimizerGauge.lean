/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizer
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pullback

/-!
# The minimiser of a form under a constraint and a gauge condition

Let `Δ` be a (possibly degenerate) form, `Q` a constraint with independent rows, `E` and `R`
matrices defining a *gauge condition* `R Eᴴ x = 0`, and `W` a weight on the constraint values.
If the *gauge-fixed form* `M = Δ + E R Eᴴ + Qᴴ W Q` is positive definite and its propagator stays
in the gauge, `R Eᴴ M⁻¹ Qᴴ = 0`, then the constrained minimiser `H = M⁻¹ Qᴴ (Q M⁻¹ Qᴴ)⁻¹` of `M`
(`Matrix.constrainedMinimizer`) is **the minimiser of `xᴴ Δ x` under both restrictions**
`Q x = b` and `R Eᴴ x = 0`, and the only one
(`Matrix.isLeast_dotProduct_mulVec_constrainedMinimizer_of_gauge`): on the restrictions
`xᴴ M x = xᴴ Δ x + bᴴ W b` (`Matrix.dotProduct_mulVec_gaugeForm_of_mem`), `H b` satisfies the
restrictions, and `H b` is the unique minimiser of `xᴴ M x` on the larger set `{Q x = b}`
(`Matrix.PosDef.isLeast_dotProduct_mulVec_image`, `Matrix.PosDef.dotProduct_mulVec_eq_iff`).
No structure of `R` (projection) or `W` (sign) is used.

**The propagator stays in the gauge**
(`Matrix.mul_conjTranspose_mul_inv_gaugeForm_mul_conjTranspose_eq_zero`): if `Δ` is Hermitian, `R`
is a star projection and every value of `R Eᴴ` is attained by a *gauge direction* (`Δ v = 0`,
`Q v = 0`), then `R Eᴴ M⁻¹ Qᴴ = 0` for every weight `W`, since
`0 = (Q v)ᴴ c = vᴴ M M⁻¹ Qᴴ c = ‖R Eᴴ M⁻¹ Qᴴ c‖²`
(`Matrix.star_dotProduct_gaugeForm_mulVec_of_gauge`).
So the minimiser statement holds with the gauge directions in place of the propagator hypothesis
(`Matrix.isLeast_dotProduct_mulVec_constrainedMinimizer_of_gaugeDirections`).

**The constrained minimiser commutes with pullback** (`Matrix.constrainedMinimizer_mulVec_comp`):
if `G`, `Q` and `Qᴴ` intertwine two pullbacks (`G′ (v ∘ π) = (G v) ∘ π`, `Q′ (v ∘ π) = (Q v) ∘ ρ`,
`Q′ᴴ (w ∘ ρ) = (Qᴴ w) ∘ π`) and both coarse covariances are invertible, then
`H′ (b ∘ ρ) = (H b) ∘ π` (the inverse of the coarse covariance intertwines,
`Matrix.inv_mulVec_comp`). This is the form in which the variational `H` lifts to finite torus
covers.

This is the definition of the operator `H` of T. Bałaban, CMP 102 (1985) 277, §C (C.md:7–11:
"an operator defined on configurations `B` and giving a minimum of the quadratic form
`½ ⟨A, Δ A⟩` under the restrictions `L^j η Q_j A = B` on `Λ_j`, `j = 0, 1, …, k`, `R D* A = 0`.
Thus it has the following properties `L^j η Q_j H B = B` on `Λ_j`, `R D* H B = 0`"), and of the
gauge-fixed operator `Δ + D R D* + Q* W Q` of CMP 99 (1985) 389, (3.26)–(3.27): the identification
of the variational `H` with the formula `G Q* (Q G Q*)⁻¹`, `G = (Δ + D R D* + Q* W Q)⁻¹`, with the
gauge property of the propagator (CMP 95 (1984), (1.95), `R ∂* G Q* = 0`; for the single-scale
Landau form `Matrix.IsAveragedComplex.landauGaugeOf_mul_inv_landauFormOf_mul_transpose`) derived
from the gauge directions. This generalises `Matrix.mul_inv_mul_conjTranspose_eq_zero` (the form
`Dᴴ D + Fᴴ F + a Qᴴ Q`) to a Hermitian `Δ`, a star projection `R` and any weight `W`. The flat
multiscale instance (`U = 1`) is
`LatticeGauge.Multiscale.landau_mul_torusDiff_conjTranspose_mul_inv_mul_levelLineSum_conjTranspose`
(rs17 (7.7), proved through the Green function of the scalar averaging).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Matrix

variable {ι κ σ K : Type*} [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq κ]
  [RCLike K] {Δ : Matrix ι ι K} {E : Matrix ι σ K} {R : Matrix σ σ K} {Q : Matrix κ ι K}
  {W : Matrix κ κ K}

omit [DecidableEq ι] [DecidableEq κ] in
/-- **The gauge-fixed form on the restrictions**: if `Q x = b` and `R Eᴴ x = 0`, then
`xᴴ (Δ + E R Eᴴ + Qᴴ W Q) x = xᴴ Δ x + bᴴ W b`. -/
theorem dotProduct_mulVec_gaugeForm_of_mem {b : κ → K} {x : ι → K} (hx : Q *ᵥ x = b)
    (hRx : R *ᵥ (Eᴴ *ᵥ x) = 0) :
    star x ⬝ᵥ (Δ + E * R * Eᴴ + Qᴴ * W * Q) *ᵥ x = star x ⬝ᵥ Δ *ᵥ x + star b ⬝ᵥ W *ᵥ b := by
  have hE : star x ⬝ᵥ (E * R * Eᴴ) *ᵥ x = 0 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      show star x ᵥ* E = star (Eᴴ *ᵥ x) by rw [star_mulVec, conjTranspose_conjTranspose], hRx,
      dotProduct_zero]
  have hW : star x ⬝ᵥ (Qᴴ * W * Q) *ᵥ x = star b ⬝ᵥ W *ᵥ b := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star x) Qᴴ, vecMul_conjTranspose,
      star_star, hx]
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hE, hW, add_zero]

/-- **The minimiser of a form under a constraint and a gauge condition** (T. Bałaban, CMP 102
(1985) 277, C.md:7–11, the operator `H`; CMP 99 (1985) 389, (3.26)–(3.27)): let
`M = Δ + E R Eᴴ + Qᴴ W Q` be positive definite, `Q` have independent rows, and the propagator
stay in the gauge, `R Eᴴ M⁻¹ Qᴴ = 0`. Then `H = constrainedMinimizer M⁻¹ Q` satisfies the
restrictions, `Q H b = b` and `R Eᴴ H b = 0`, `H b` minimises `xᴴ Δ x` on
`{x | Q x = b, R Eᴴ x = 0}`, and it is the only minimiser there. -/
theorem isLeast_dotProduct_mulVec_constrainedMinimizer_of_gauge
    (hM : (Δ + E * R * Eᴴ + Qᴴ * W * Q).PosDef) (hQ : Function.Injective Q.vecMul)
    (hgauge : R * Eᴴ * (Δ + E * R * Eᴴ + Qᴴ * W * Q)⁻¹ * Qᴴ = 0) (b : κ → K) :
    (Q *ᵥ (constrainedMinimizer (Δ + E * R * Eᴴ + Qᴴ * W * Q)⁻¹ Q *ᵥ b) = b ∧
      R *ᵥ (Eᴴ *ᵥ (constrainedMinimizer (Δ + E * R * Eᴴ + Qᴴ * W * Q)⁻¹ Q *ᵥ b)) = 0) ∧
    IsLeast ((fun x ↦ star x ⬝ᵥ Δ *ᵥ x) '' {x | Q *ᵥ x = b ∧ R *ᵥ (Eᴴ *ᵥ x) = 0})
      (star (constrainedMinimizer (Δ + E * R * Eᴴ + Qᴴ * W * Q)⁻¹ Q *ᵥ b) ⬝ᵥ
        Δ *ᵥ (constrainedMinimizer (Δ + E * R * Eᴴ + Qᴴ * W * Q)⁻¹ Q *ᵥ b)) ∧
    ∀ x, Q *ᵥ x = b → R *ᵥ (Eᴴ *ᵥ x) = 0 →
      star x ⬝ᵥ Δ *ᵥ x = star (constrainedMinimizer (Δ + E * R * Eᴴ + Qᴴ * W * Q)⁻¹ Q *ᵥ b) ⬝ᵥ
        Δ *ᵥ (constrainedMinimizer (Δ + E * R * Eᴴ + Qᴴ * W * Q)⁻¹ Q *ᵥ b) →
      x = constrainedMinimizer (Δ + E * R * Eᴴ + Qᴴ * W * Q)⁻¹ Q *ᵥ b := by
  set M := Δ + E * R * Eᴴ + Qᴴ * W * Q with hMdef
  set h := constrainedMinimizer M⁻¹ Q *ᵥ b with hh
  have hb : Q *ᵥ h = b :=
    mulVec_constrainedMinimizer_mulVec (hM.isUnit_det_mul_inv_mul_conjTranspose hQ) b
  have hRh : R *ᵥ (Eᴴ *ᵥ h) = 0 := by
    rw [hh, constrainedMinimizer, mulVec_mulVec, mulVec_mulVec]
    simp only [← Matrix.mul_assoc]
    rw [hgauge, Matrix.zero_mul, zero_mulVec]
  have hval : star h ⬝ᵥ M *ᵥ h = star b ⬝ᵥ (Q * M⁻¹ * Qᴴ)⁻¹ *ᵥ b :=
    (hM.dotProduct_mulVec_eq_iff hQ hb).2 rfl
  have hle : ∀ x, Q *ᵥ x = b → star b ⬝ᵥ (Q * M⁻¹ * Qᴴ)⁻¹ *ᵥ b ≤ star x ⬝ᵥ M *ᵥ x :=
    fun x hx ↦ (hM.isLeast_dotProduct_mulVec_image hQ b).2 ⟨x, hx, rfl⟩
  have hhM := dotProduct_mulVec_gaugeForm_of_mem (Δ := Δ) (W := W) hb hRh
  refine ⟨⟨hb, hRh⟩, ⟨⟨h, ⟨hb, hRh⟩, rfl⟩, ?_⟩, fun x hx hRx hxv ↦ ?_⟩
  · rintro _ ⟨x, ⟨hx, hRx⟩, rfl⟩
    have hxM := dotProduct_mulVec_gaugeForm_of_mem (Δ := Δ) (W := W) hx hRx
    have h1 := hle x hx
    rw [← hval, hhM, hxM] at h1
    exact le_of_add_le_add_right h1
  · have hxM := dotProduct_mulVec_gaugeForm_of_mem (Δ := Δ) (W := W) hx hRx
    refine (hM.dotProduct_mulVec_eq_iff hQ hx).1 ?_
    rw [← hval, hxM, hhM, hxv]

omit [DecidableEq ι] in
/-- **Rescaling the constraint rescales the data** (the normalisation of CMP 102b (154)–(155):
Bałaban's average is the carrier's line sum times a diagonal of scales): for an invertible `S`,
the constrained minimiser for the constraint `S Q` is that for `Q` composed with `S⁻¹`,
`constrainedMinimizer G (S Q) = constrainedMinimizer G Q S⁻¹`, so that `H_{S Q} (S b) = H_Q b`. -/
theorem constrainedMinimizer_mul_left {G : Matrix ι ι K} {S : Matrix κ κ K} (hS : IsUnit S.det) :
    constrainedMinimizer G (S * Q) = constrainedMinimizer G Q * S⁻¹ := by
  have hSh : IsUnit Sᴴ.det := by
    rw [det_conjTranspose]
    exact hS.star
  rw [constrainedMinimizer, constrainedMinimizer, conjTranspose_mul]
  have e : S * Q * G * (Qᴴ * Sᴴ) = S * (Q * G * Qᴴ) * Sᴴ := by simp only [Matrix.mul_assoc]
  rw [e, mul_inv_rev, mul_inv_rev]
  calc G * (Qᴴ * Sᴴ) * (Sᴴ⁻¹ * ((Q * G * Qᴴ)⁻¹ * S⁻¹)) =
        G * Qᴴ * (Sᴴ * Sᴴ⁻¹) * (Q * G * Qᴴ)⁻¹ * S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = G * Qᴴ * (Q * G * Qᴴ)⁻¹ * S⁻¹ := by rw [mul_nonsing_inv _ hSh, Matrix.mul_one]

omit [DecidableEq κ] in
/-- **Witness of the hypotheses of `isLeast_dotProduct_mulVec_constrainedMinimizer_of_gauge`**:
`Δ = 1`, no gauge condition (`E = 0`, `R = 0`), `W = 0` and `Q = 1` give `M = 1`, positive
definite, with the propagator trivially in the gauge. -/
theorem gaugeForm_hypotheses_one :
    ((1 : Matrix ι ι K) + (0 : Matrix ι σ K) * (0 : Matrix σ σ K) * (0 : Matrix ι σ K)ᴴ +
        (1 : Matrix ι ι K)ᴴ * (0 : Matrix ι ι K) * 1).PosDef ∧
      Function.Injective (1 : Matrix ι ι K).vecMul ∧
      (0 : Matrix σ σ K) * (0 : Matrix ι σ K)ᴴ * ((1 : Matrix ι ι K) +
        (0 : Matrix ι σ K) * (0 : Matrix σ σ K) * (0 : Matrix ι σ K)ᴴ +
        (1 : Matrix ι ι K)ᴴ * (0 : Matrix ι ι K) * 1)⁻¹ * (1 : Matrix ι ι K)ᴴ = 0 := by
  refine ⟨?_, fun x y h ↦ by simpa using h, by simp⟩
  simpa using PosDef.one

omit [DecidableEq ι] [DecidableEq κ] in
/-- On a gauge direction `v` (`Δ v = 0`, `Q v = 0`, `Δ` Hermitian) the gauge-fixed form reads only
the gauge condition: `vᴴ (Δ + E R Eᴴ + Qᴴ W Q) x = (R Eᴴ v)ᴴ (R Eᴴ x)` for a star projection `R`. -/
theorem star_dotProduct_gaugeForm_mulVec_of_gauge (hΔ : Δᴴ = Δ) (hRh : Rᴴ = R) (hRR : R * R = R)
    {v : ι → K} (hΔv : Δ *ᵥ v = 0) (hQv : Q *ᵥ v = 0) (x : ι → K) :
    star v ⬝ᵥ (Δ + E * R * Eᴴ + Qᴴ * W * Q) *ᵥ x =
      star (R *ᵥ (Eᴴ *ᵥ v)) ⬝ᵥ (R *ᵥ (Eᴴ *ᵥ x)) := by
  have h₁ : star v ⬝ᵥ Δ *ᵥ x = 0 := by
    rw [dotProduct_mulVec, ← hΔ, ← star_mulVec, hΔv, star_zero, zero_dotProduct]
  have h₃ : star v ⬝ᵥ (Qᴴ * W * Q) *ᵥ x = 0 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star,
      hQv, star_zero, zero_dotProduct]
  have e₁ : star v ⬝ᵥ (E * R * Eᴴ) *ᵥ x = star (Eᴴ *ᵥ v) ⬝ᵥ (R *ᵥ (Eᴴ *ᵥ x)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec,
      conjTranspose_conjTranspose]
  have h₂ : star v ⬝ᵥ (E * R * Eᴴ) *ᵥ x = star (R *ᵥ (Eᴴ *ᵥ v)) ⬝ᵥ (R *ᵥ (Eᴴ *ᵥ x)) := by
    rw [e₁]
    conv_lhs => rw [← hRR, ← mulVec_mulVec]
    rw [dotProduct_mulVec, star_mulVec R, hRh]
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, h₁, h₂, h₃, zero_add, add_zero]

omit [DecidableEq κ] in
/-- **The propagator of a gauge-fixed form stays in the gauge** (the gauge property `R ∂* G Q* = 0`
of T. Bałaban, CMP 95 (1984), (1.95), for the operator `Δ + D R D* + Q* a Q` of CMP 99 (1985) 389,
(3.26)–(3.27)): let `Δ` be Hermitian, `R` a star projection and every value of the gauge condition
`R Eᴴ` be attained by a *gauge direction*, `v` with `Δ v = 0` and `Q v = 0`. Then
`R Eᴴ (Δ + E R Eᴴ + Qᴴ W Q)⁻¹ Qᴴ = 0`, for every weight `W` (no sign, no invertibility: a singular
form has inverse `0`). Proof: for `x = M⁻¹ Qᴴ c` and its gauge direction `v`,
`0 = (Q v)ᴴ c = vᴴ M x = ‖R Eᴴ x‖²` (`star_dotProduct_gaugeForm_mulVec_of_gauge`). -/
theorem mul_conjTranspose_mul_inv_gaugeForm_mul_conjTranspose_eq_zero (hΔ : Δᴴ = Δ)
    (hRh : Rᴴ = R) (hRR : R * R = R)
    (hdir : ∀ x, ∃ v, Δ *ᵥ v = 0 ∧ Q *ᵥ v = 0 ∧ R *ᵥ (Eᴴ *ᵥ v) = R *ᵥ (Eᴴ *ᵥ x)) :
    R * Eᴴ * (Δ + E * R * Eᴴ + Qᴴ * W * Q)⁻¹ * Qᴴ = 0 := by
  classical
  set M := Δ + E * R * Eᴴ + Qᴴ * W * Q with hMdef
  by_cases hMu : IsUnit M.det
  · have key : ∀ c, R *ᵥ (Eᴴ *ᵥ (M⁻¹ *ᵥ (Qᴴ *ᵥ c))) = 0 := fun c ↦ by
      set x := M⁻¹ *ᵥ (Qᴴ *ᵥ c)
      obtain ⟨v, hΔv, hQv, hRv⟩ := hdir x
      have hMx : M *ᵥ x = Qᴴ *ᵥ c := by
        rw [mulVec_mulVec, mul_nonsing_inv _ hMu, one_mulVec]
      have h := star_dotProduct_gaugeForm_mulVec_of_gauge (E := E) (W := W) hΔ hRh hRR hΔv hQv x
      rw [← hMdef, hMx, dotProduct_mulVec, vecMul_conjTranspose, star_star, hQv, star_zero,
        zero_dotProduct, hRv] at h
      exact dotProduct_star_self_eq_zero.1 h.symm
    ext i j
    have := congrFun (key (Pi.single j 1)) i
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_single_one] at this
    simpa [← Matrix.mul_assoc] using this
  · rw [nonsing_inv_apply_not_isUnit _ hMu, Matrix.mul_zero, Matrix.zero_mul]

/-- **The variational `H` from gauge directions** (T. Bałaban, CMP 102 (1985) 277, C.md:7–11, with
the gauge property CMP 95 (1.95) derived, not assumed): for `M = Δ + E R Eᴴ + Qᴴ W Q` positive
definite, `Δ` Hermitian, `R` a star projection, `Q` with independent rows and every value of
`R Eᴴ` attained by a gauge direction (`Δ v = 0`, `Q v = 0`), `H = constrainedMinimizer M⁻¹ Q`
satisfies `Q H b = b`, `R Eᴴ H b = 0`, and `H b` is the unique minimiser of `xᴴ Δ x` on
`{Q x = b, R Eᴴ x = 0}`. -/
theorem isLeast_dotProduct_mulVec_constrainedMinimizer_of_gaugeDirections
    (hM : (Δ + E * R * Eᴴ + Qᴴ * W * Q).PosDef) (hQ : Function.Injective Q.vecMul)
    (hΔ : Δᴴ = Δ) (hRh : Rᴴ = R) (hRR : R * R = R)
    (hdir : ∀ x, ∃ v, Δ *ᵥ v = 0 ∧ Q *ᵥ v = 0 ∧ R *ᵥ (Eᴴ *ᵥ v) = R *ᵥ (Eᴴ *ᵥ x)) (b : κ → K) :
    (Q *ᵥ (constrainedMinimizer (Δ + E * R * Eᴴ + Qᴴ * W * Q)⁻¹ Q *ᵥ b) = b ∧
      R *ᵥ (Eᴴ *ᵥ (constrainedMinimizer (Δ + E * R * Eᴴ + Qᴴ * W * Q)⁻¹ Q *ᵥ b)) = 0) ∧
    IsLeast ((fun x ↦ star x ⬝ᵥ Δ *ᵥ x) '' {x | Q *ᵥ x = b ∧ R *ᵥ (Eᴴ *ᵥ x) = 0})
      (star (constrainedMinimizer (Δ + E * R * Eᴴ + Qᴴ * W * Q)⁻¹ Q *ᵥ b) ⬝ᵥ
        Δ *ᵥ (constrainedMinimizer (Δ + E * R * Eᴴ + Qᴴ * W * Q)⁻¹ Q *ᵥ b)) ∧
    ∀ x, Q *ᵥ x = b → R *ᵥ (Eᴴ *ᵥ x) = 0 →
      star x ⬝ᵥ Δ *ᵥ x = star (constrainedMinimizer (Δ + E * R * Eᴴ + Qᴴ * W * Q)⁻¹ Q *ᵥ b) ⬝ᵥ
        Δ *ᵥ (constrainedMinimizer (Δ + E * R * Eᴴ + Qᴴ * W * Q)⁻¹ Q *ᵥ b) →
      x = constrainedMinimizer (Δ + E * R * Eᴴ + Qᴴ * W * Q)⁻¹ Q *ᵥ b :=
  isLeast_dotProduct_mulVec_constrainedMinimizer_of_gauge hM hQ
    (mul_conjTranspose_mul_inv_gaugeForm_mul_conjTranspose_eq_zero hΔ hRh hRR hdir) b

omit [Fintype κ] [DecidableEq κ] in
/-- **Witness of the gauge-direction hypotheses** of
`mul_conjTranspose_mul_inv_gaugeForm_mul_conjTranspose_eq_zero` with a nonzero gauge condition:
`Δ = 0`, `Q = 0`, `E = 1`, `R = 1` (every `x` is its own gauge direction). -/
theorem gaugeDirections_hypotheses_one :
    (0 : Matrix ι ι K)ᴴ = 0 ∧ (1 : Matrix ι ι K)ᴴ = 1 ∧ (1 : Matrix ι ι K) * 1 = 1 ∧
      ∀ x : ι → K, ∃ v, (0 : Matrix ι ι K) *ᵥ v = 0 ∧ (0 : Matrix κ ι K) *ᵥ v = 0 ∧
        (1 : Matrix ι ι K) *ᵥ ((1 : Matrix ι ι K)ᴴ *ᵥ v) =
          (1 : Matrix ι ι K) *ᵥ ((1 : Matrix ι ι K)ᴴ *ᵥ x) :=
  ⟨conjTranspose_zero, conjTranspose_one, Matrix.one_mul 1, fun x ↦ ⟨x, zero_mulVec x,
    zero_mulVec x, rfl⟩⟩

section Pullback

variable {X X' R R' F : Type*} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [DecidableEq R]
  [DecidableEq R'] [Field F] [StarRing F]

/-- **The constrained minimiser commutes with pullback**: if `G′ (v ∘ π) = (G v) ∘ π`,
`Q′ (v ∘ π) = (Q v) ∘ ρ` and `Q′ᴴ (w ∘ ρ) = (Qᴴ w) ∘ π` for all fields, and the coarse covariances
`Q G Qᴴ`, `Q′ G′ Q′ᴴ` are invertible, then `H′ (b ∘ ρ) = (H b) ∘ π` for
`H = constrainedMinimizer G Q = G Qᴴ (Q G Qᴴ)⁻¹` and `H′ = constrainedMinimizer G′ Q′`. -/
theorem constrainedMinimizer_mulVec_comp {G : Matrix X X F} {G' : Matrix X' X' F}
    {Q : Matrix R X F} {Q' : Matrix R' X' F} {π : X' → X} {ρ : R' → R}
    (hG : ∀ v, (G' *ᵥ fun x ↦ v (π x)) = fun x ↦ (G *ᵥ v) (π x))
    (hQ : ∀ v, (Q' *ᵥ fun x ↦ v (π x)) = fun r ↦ (Q *ᵥ v) (ρ r))
    (hQH : ∀ w, (Q'ᴴ *ᵥ fun r ↦ w (ρ r)) = fun x ↦ (Qᴴ *ᵥ w) (π x))
    (hS : IsUnit (Q * G * Qᴴ)) (hS' : IsUnit (Q' * G' * Q'ᴴ)) (b : R → F) :
    (constrainedMinimizer G' Q' *ᵥ fun r ↦ b (ρ r)) =
      fun x ↦ (constrainedMinimizer G Q *ᵥ b) (π x) := by
  have hSc : ∀ w, ((Q' * G' * Q'ᴴ) *ᵥ fun r ↦ w (ρ r)) = fun r ↦ ((Q * G * Qᴴ) *ᵥ w) (ρ r) := by
    intro w
    simp only [← mulVec_mulVec]
    rw [hQH, hG, hQ]
  have hinv := inv_mulVec_comp hSc hS' hS b
  simp only [constrainedMinimizer, ← mulVec_mulVec]
  rw [hinv, hQH, hG]

end Pullback

end Matrix
