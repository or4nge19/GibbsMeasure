/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.FlatHessian

/-!
# The Hessian of a lattice gauge action at a background field

For gauge fields with values in the unitaries of a C⋆-algebra `A`, a background field `W` and a
Lie-algebra-valued field `Y` (self-adjoint elements), the carrier's exponential chart is
`t ↦ twistField W (t Y) = exp (i t Y) W`. Along it the transport of a path is a product of
exponentials times the transport of the background:

* `coe_pathHolonomy_twistField`: `U_w(exp (i t Y) W) = exp (t z₁) ⋯ exp (t zₘ) W_w`, with the
  generators `z_k = Ad(W_{w<k}) (± i Y(l_k))` (`backgroundGenerators`): the linearised transport
  of `LinearisedAverage.lean` (`pathHolonomyDeriv`) step by step.
* `backgroundHessian`: **the Hessian of the plaquette action at the background `W`**, the second
  derivative at `t = 0` of `t ↦ ∑_{p ∈ P} τ (1 - U_p (exp (i t Y) W))`.
* `backgroundHessian_eq`: `backgroundHessian = ∑_p -τ (f''_p(0) W_p)`, `f_p(t) = exp (t z₁) ⋯`
  for the plaquette word (`List.expProdDeriv₂`).
* `backgroundHessian_one`: at the trivial background it is the flat Hessian of
  `FlatHessian.lean`, `∑_p τ(F_p²)`; the quantity minimised in `isLeast_hessian_wilsonAction` is
  `backgroundHessian … 1 Y`.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### Conjugation of exponentials -/

/-- `exp (u z u⋆) = u exp (z) u⋆` for a unitary `u`. -/
theorem exp_unitaryConj (u : unitary A) (z : A) :
    exp (unitaryConj u z) = (u : A) * exp z * star (u : A) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [unitaryConj_apply]
  exact exp_units_conj (Unitary.toUnits u) z

/-- **Moving a unitary through a product of exponentials**:
`u exp (t z₁) ⋯ exp (t zₘ) = exp (t Ad(u) z₁) ⋯ exp (t Ad(u) zₘ) u`. -/
theorem unitary_mul_expProd (u : unitary A) (G : List A) (t : ℝ) :
    (u : A) * List.expProd G t = List.expProd (G.map (unitaryConj u)) t * u := by
  induction G with
  | nil => simp
  | cons z G ih =>
    have key : (u : A) * exp (t • z) = exp (t • unitaryConj u z) * u := by
      rw [← map_smul, exp_unitaryConj, mul_assoc, mul_assoc, Unitary.star_mul_self_of_mem u.2,
        mul_one]
    rw [List.expProd_cons, List.map_cons, List.expProd_cons, ← mul_assoc, key, mul_assoc, ih,
      mul_assoc]

/-! ### The generators of the transport of `exp (i t Y) W` -/

section Generators

variable [AddGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)

/-- **The generators of the transport of `exp (i t Y) W`** along a path: the generator `i k_s(Y)`
of each step (`stepTransportDeriv`: `i Y(l)` forward, `-i Ad(W(l)⁻¹) Y(l)` backward),
conjugated by the transport of `W` along the earlier steps. -/
noncomputable def backgroundGenerators (Y : LatticeLink X ι → selfAdjoint A) :
    X → List (ι × Bool) → List A
  | _, [] => []
  | x, s :: w => (I • stepTransportDeriv W e Y x s) ::
      (backgroundGenerators Y (stepTarget e x s) w).map
        (unitaryConj (stepTransport e W x s : unitary A))

/-- One step of the twisted field: `U_s(exp (i t Y) W) = exp (t i k_s(Y)) W_s`. -/
theorem coe_stepTransport_twistField (Y : LatticeLink X ι → selfAdjoint A) (t : ℝ) (x : X)
    (s : ι × Bool) :
    ((stepTransport e (twistField W (t • Y)) x s : unitary A) : A) =
      exp (t • (I • stepTransportDeriv W e Y x s)) *
        ((stepTransport e W x s : unitary A) : A) := by
  obtain ⟨μ, _ | _⟩ := s
  · -- backward: `(exp (i t Y) W)⁻¹ = W⁻¹ exp (-i t Y) = exp (t Ad(W⁻¹)(-i Y)) W⁻¹`
    set u : unitary A := (W ⟨x - e μ, μ⟩)⁻¹
    have h₁ : ((stepTransport e (twistField W (t • Y)) x (μ, false) : unitary A) : A) =
        (u : A) * exp (t • ((-I) • ((Y ⟨x - e μ, μ⟩ : selfAdjoint A) : A))) := by
      simp only [stepTransport, twistField, Bool.false_eq_true, ↓reduceIte, mul_inv_rev,
        expUnitary_inv, Submonoid.coe_mul, selfAdjoint.expUnitary_coe, Pi.smul_apply, u]
      congr 2
      simp only [selfAdjoint.val_smul, NegMemClass.coe_neg, smul_neg, neg_smul]
      rw [smul_comm t I]
    have h₂ : t • (I • stepTransportDeriv W e Y x (μ, false)) =
        unitaryConj u (t • ((-I) • ((Y ⟨x - e μ, μ⟩ : selfAdjoint A) : A))) := by
      simp only [stepTransportDeriv, Bool.false_eq_true, ↓reduceIte, unitaryConj_apply, u,
        smul_neg, neg_smul, smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul]
    have h₃ : ((stepTransport e W x (μ, false) : unitary A) : A) = u := by
      simp [stepTransport, u]
    rw [h₁, h₂, h₃, exp_unitaryConj, mul_assoc, Unitary.star_mul_self_of_mem u.2, mul_one]
  · -- forward: `exp (i t Y) W`
    simp only [stepTransport, twistField, ↓reduceIte, Submonoid.coe_mul,
      selfAdjoint.expUnitary_coe, Pi.smul_apply, selfAdjoint.val_smul, stepTransportDeriv]
    rw [smul_comm t I]

/-- **The transport of `exp (i t Y) W` is a product of exponentials times the transport of
`W`**: `U_w(exp (i t Y) W) = exp (t z₁) ⋯ exp (t zₘ) W_w`, `z_k` the background generators. -/
theorem coe_pathHolonomy_twistField (Y : LatticeLink X ι → selfAdjoint A) (t : ℝ) (x : X)
    (w : List (ι × Bool)) :
    ((pathHolonomy e (twistField W (t • Y)) x w : unitary A) : A) =
      List.expProd (backgroundGenerators e W Y x w) t *
        ((pathHolonomy e W x w : unitary A) : A) := by
  induction w generalizing x with
  | nil => simp [backgroundGenerators]
  | cons s w ih =>
    rw [pathHolonomy_cons, Submonoid.coe_mul, ih, coe_stepTransport_twistField,
      backgroundGenerators, List.expProd_cons, pathHolonomy_cons, Submonoid.coe_mul]
    rw [mul_assoc, ← mul_assoc ((stepTransport e W x s : unitary A) : A), unitary_mul_expProd]
    simp only [mul_assoc]

/-- At the trivial background the generators are those of `FlatHessian.lean`. -/
theorem backgroundGenerators_one (Y : LatticeLink X ι → selfAdjoint A) :
    backgroundGenerators e 1 Y = flatGenerators e Y := by
  funext x w
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    have hc (a : A) : unitaryConj (stepTransport e (1 : LatticeLink X ι → unitary A) x s) a =
        a := by
      obtain ⟨μ, _ | _⟩ := s <;> simp [stepTransport, unitaryConj_apply]
    rw [backgroundGenerators, flatGenerators, ih]
    rw [show (flatGenerators e Y (stepTarget e x s) w).map
        (unitaryConj (stepTransport e (1 : LatticeLink X ι → unitary A) x s)) =
        flatGenerators e Y (stepTarget e x s) w by
      conv_rhs => rw [← List.map_id (flatGenerators e Y (stepTarget e x s) w)]
      exact List.map_congr_left fun a _ ↦ hc a]
    congr 1
    obtain ⟨μ, _ | _⟩ := s <;> simp [stepTransportDeriv, unitaryConj_apply, smul_neg]

end Generators

/-! ### The Hessian at a background -/

section Hessian

variable [AddCommGroup X] [LinearOrder ι] (e : ι → X) (W : LatticeLink X ι → unitary A)

/-- **The Hessian of the plaquette action at the background `W`** in the direction `Y`, along
the carrier's exponential chart `t ↦ exp (i t Y) W`:
`d²/dt² ∑_{p ∈ P} τ (1 - U_p (exp (i t Y) W)) |_{t = 0}`. -/
noncomputable def backgroundHessian (τ : A →L[ℝ] ℝ) (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint A) : ℝ :=
  deriv (deriv fun t : ℝ ↦ plaquetteAction e τ P (twistField W (t • Y))) 0

/-- The word of the boundary of a plaquette. -/
def squareWord (p : LatticePlaquette X ι) : List (ι × Bool) :=
  [(p.dir1, true), (p.dir2, true), (p.dir1, false), (p.dir2, false)]

theorem coe_plaquetteHolonomy_twistField (Y : LatticeLink X ι → selfAdjoint A) (t : ℝ)
    (p : LatticePlaquette X ι) :
    ((plaquetteHolonomy e (twistField W (t • Y)) p : unitary A) : A) =
      List.expProd (backgroundGenerators e W Y p.site (squareWord p)) t *
        ((plaquetteHolonomy e W p : unitary A) : A) := by
  rw [plaquetteHolonomy, plaquetteHolonomy, squareHolonomy_eq_pathHolonomy,
    squareHolonomy_eq_pathHolonomy, coe_pathHolonomy_twistField]
  rfl

/-- **The Hessian at a background is a sum over plaquettes of second derivatives of products of
exponentials**: `backgroundHessian = ∑_p -τ (f''_p(0) W_p)`, with
`f_p(t) = exp (t z₁) ⋯ exp (t z₄)` for the background generators of the boundary of `p`. -/
theorem backgroundHessian_eq (τ : A →L[ℝ] ℝ) (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint A) :
    backgroundHessian e W τ P Y = ∑ p ∈ P,
      -τ (List.expProdDeriv₂ (backgroundGenerators e W Y p.site (squareWord p)) *
        ((plaquetteHolonomy e W p : unitary A) : A)) := by
  set G : LatticePlaquette X ι → List A :=
    fun p ↦ backgroundGenerators e W Y p.site (squareWord p)
  set Wp : LatticePlaquette X ι → A := fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A)
  have hf : (fun t : ℝ ↦ plaquetteAction e τ P (twistField W (t • Y))) =
      fun t ↦ ∑ p ∈ P, (τ 1 - τ (List.expProd (G p) t * Wp p)) := by
    funext t
    simp only [plaquetteAction, coe_plaquetteHolonomy_twistField, map_sub, G, Wp]
  have h₁ (t : ℝ) : HasDerivAt (fun t : ℝ ↦ ∑ p ∈ P, (τ 1 - τ (List.expProd (G p) t * Wp p)))
      (∑ p ∈ P, -τ (List.expProdDeriv (G p) t * Wp p)) t := by
    refine HasDerivAt.fun_sum fun p _ ↦ ?_
    have := (τ.hasFDerivAt.comp_hasDerivAt t
      ((List.hasDerivAt_expProd (G p) t).mul_const (Wp p))).const_sub (τ 1)
    simpa using this
  have hd : deriv (fun t : ℝ ↦ ∑ p ∈ P, (τ 1 - τ (List.expProd (G p) t * Wp p))) =
      fun t ↦ ∑ p ∈ P, -τ (List.expProdDeriv (G p) t * Wp p) :=
    funext fun t ↦ (h₁ t).deriv
  have h₂ : HasDerivAt (fun t : ℝ ↦ ∑ p ∈ P, -τ (List.expProdDeriv (G p) t * Wp p))
      (∑ p ∈ P, -τ (List.expProdDeriv₂ (G p) * Wp p)) 0 := by
    refine HasDerivAt.fun_sum fun p _ ↦ ?_
    exact (τ.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((List.hasDerivAt_expProdDeriv_zero (G p)).mul_const (Wp p))).neg
  rw [backgroundHessian, hf, hd, h₂.deriv]

/-- **At the trivial background the Hessian is the flat one**: `∑_p τ (F_p²)`
(`deriv_deriv_plaquetteAction`); `isLeast_hessian_wilsonAction` minimises
`backgroundHessian … 1 Y`. -/
theorem backgroundHessian_one (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette X ι)) (Y : LatticeLink X ι → selfAdjoint A) :
    backgroundHessian e 1 τ P Y = ∑ p ∈ P, τ ((flatCurl e Y p : A) * (flatCurl e Y p : A)) :=
  deriv_deriv_plaquetteAction e τ hτ P Y

end Hessian

end LatticeGauge
