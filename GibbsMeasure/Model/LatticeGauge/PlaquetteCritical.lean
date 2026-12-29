/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerFluctuation

/-!
# Constant curvature backgrounds are critical points of the plaquette action

* `hasDerivAt_plaquetteAction_twistField`: **the first variation of the plaquette action** in the
  twist chart, `d/dt S(exp (i t Y) U)|₀ = -∑_p τ (i h_p(Y) U_p)`, `h_p` the linearised transport
  around `p` (`pathHolonomyDeriv`);
* `trace_mul_pathHolonomyDeriv_of_commute`: for a background whose links commute, against an
  element `c` commuting with them, `τ (i h_w(Y) c)` is the path sum of `l ↦ τ (i Y(l) c)`;
* `fderiv_plaquetteAction_twistField_eq_zero_of_commute`: **a background whose links commute and
  whose plaquettes depend only on their directions is a critical point** of the plaquette action
  of a trace over all plaquettes of a finite lattice: the first variation is a sum of curls over
  every site, which telescopes.
-/

@[expose] public section

open Complex Finset

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### Commuting backgrounds -/

section Commute

/-- A unitary commuting with `c` has its inverse commuting with `c`. -/
theorem commute_coe_inv_of_commute {u : unitary A} {c : A} (h : Commute (u : A) c) :
    Commute ((u⁻¹ : unitary A) : A) c := by
  rw [← Unitary.star_eq_inv, Unitary.coe_star]
  have hu : star (u : A) * (u : A) = 1 := Unitary.coe_star_mul_self u
  have hu' : (u : A) * star (u : A) = 1 := Unitary.coe_mul_star_self u
  calc star (u : A) * c = star (u : A) * c * ((u : A) * star (u : A)) := by rw [hu', mul_one]
    _ = star (u : A) * ((u : A) * c) * star (u : A) := by rw [h.eq]; simp only [mul_assoc]
    _ = c * star (u : A) := by rw [← mul_assoc, hu, one_mul]

variable [AddGroup X] (e : ι → X) {U : LatticeLink X ι → unitary A}

/-- The step transports of a background commute with every element commuting with its links. -/
theorem commute_stepTransport {c : A} (hc : ∀ l, Commute (U l : A) c) (x : X) (s : ι × Bool) :
    Commute ((stepTransport e U x s : unitary A) : A) c := by
  obtain ⟨μ, _ | _⟩ := s
  · exact commute_coe_inv_of_commute (hc _)
  · exact hc _

/-- The transports of a background commute with every element commuting with its links. -/
theorem commute_pathHolonomy {c : A} (hc : ∀ l, Commute (U l : A) c) (x : X)
    (w : List (ι × Bool)) : Commute ((pathHolonomy e U x w : unitary A) : A) c := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathHolonomy_cons, Submonoid.coe_mul]
    exact (commute_stepTransport e hc x s).mul_left (ih _)

/-- `τ (i Ad(v) z c) = τ (i z c)` for a trace `τ` and a unitary `v` commuting with `c`. -/
theorem trace_smul_unitaryConj_mul {τ : A →L[ℝ] ℝ} (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {v : unitary A} {c : A} (hv : Commute (v : A) c) (z : A) :
    τ ((I • unitaryConj v z) * c) = τ ((I • z) * c) := by
  rw [unitaryConj_apply]
  have hvc : star (v : A) * c * (v : A) = c := by
    rw [mul_assoc, ← hv.eq, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  calc τ ((I • ((v : A) * z * star (v : A))) * c)
      = τ ((v : A) * ((I • z) * (star (v : A) * c))) := by
        simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
    _ = τ ((I • z) * (star (v : A) * c * (v : A))) := by rw [hτ]; simp only [mul_assoc]
    _ = τ ((I • z) * c) := by rw [hvc]

/-- **The linearised transport of a commuting background against a commuting element** is the
path sum of `l ↦ τ (i Y(l) c)`. -/
theorem trace_mul_pathHolonomyDeriv_of_commute {τ : A →L[ℝ] ℝ}
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) {c : A} (hc : ∀ l, Commute (U l : A) c)
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) (w : List (ι × Bool)) :
    τ ((I • pathHolonomyDeriv U e Y x w) * c) =
      Abelian.pathSum e (fun l ↦ τ ((I • ((Y l : selfAdjoint A) : A)) * c)) x w := by
  induction w generalizing x with
  | nil => simp [pathHolonomyDeriv]
  | cons s w ih =>
    change τ ((I • (stepTransportDeriv U e Y x s + unitaryConj (stepTransport e U x s)
      (pathHolonomyDeriv U e Y (stepTarget e x s) w))) * c) = _
    rw [Abelian.pathSum_cons, smul_add, add_mul, map_add,
      trace_smul_unitaryConj_mul hτ (commute_stepTransport e hc x s), ih]
    congr 1
    obtain ⟨μ, _ | _⟩ := s
    · simp only [stepTransportDeriv, Bool.false_eq_true, ↓reduceIte, smul_neg, neg_mul, map_neg]
      rw [trace_smul_unitaryConj_mul hτ (commute_coe_inv_of_commute (hc _))]
    · simp [stepTransportDeriv]

end Commute

/-! ### The first variation and the critical points -/

section Critical

variable [AddCommGroup X] [LinearOrder ι] (e : ι → X)

/-- **The first variation of the plaquette action in the twist chart**:
`d/dt S(exp (i t Y) U)|₀ = -∑_{p ∈ P} τ (i h_p(Y) U_p)`. -/
theorem hasDerivAt_plaquetteAction_twistField (τ : A →L[ℝ] ℝ)
    (P : Finset (LatticePlaquette X ι)) (U : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) :
    HasDerivAt (fun t : ℝ ↦ plaquetteAction e τ P (twistField U (t • Y)))
      (-∑ p ∈ P, τ ((I • pathHolonomyDeriv U e Y p.site (plaquetteWord p)) *
        ((plaquetteHolonomy e U p : unitary A) : A))) 0 := by
  unfold plaquetteAction
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun p _ ↦ ?_
  have hp := hasDerivAt_pathHolonomy_twistField U e Y p.site (plaquetteWord p)
  simp only [← plaquetteHolonomy_eq_pathHolonomy] at hp
  have h := τ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) (1 : A)).sub hp)
  simpa [Function.comp_def] using h

variable [Fintype X] [Fintype ι]

omit [Fintype ι] in
/-- **The sum of the curls of a field over the sites of a finite lattice vanishes.** -/
theorem sum_pathSum_plaquetteWord_eq_zero (g : LatticeLink X ι → ℝ) (μ ν : ι) (h : μ < ν) :
    ∑ x : X, Abelian.pathSum e g x (plaquetteWord (⟨x, μ, ν, h⟩ : LatticePlaquette X ι)) = 0 := by
  have hs (a : X) (ρ : ι) : ∑ x : X, g ⟨x + a, ρ⟩ = ∑ x : X, g ⟨x, ρ⟩ :=
    Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ ↦ rfl
  have hx (x : X) : Abelian.pathSum e g x (plaquetteWord (⟨x, μ, ν, h⟩ : LatticePlaquette X ι)) =
      g ⟨x, μ⟩ + g ⟨x + e μ, ν⟩ - g ⟨x + e ν, μ⟩ - g ⟨x, ν⟩ := by
    have h₁ : x + e μ + e ν - e μ = x + e ν := by abel
    have h₂ : x + e ν - e ν = x := by abel
    simp only [plaquetteWord, Abelian.pathSum_cons, Abelian.pathSum_nil, stepTarget,
      ↓reduceIte, Bool.false_eq_true, h₁, h₂]
    ring
  simp only [hx, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs]
  ring

/-- **A background whose links commute and whose plaquettes depend only on their directions is a
critical point of the plaquette action** of a trace over all plaquettes:
`d/dt S(exp (i t Y) U)|₀ = 0` for every `Y`. -/
theorem hasDerivAt_plaquetteAction_twistField_zero_of_commute (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) {U : LatticeLink X ι → unitary A}
    (hU : ∀ l l', Commute (U l : A) (U l' : A)) {W : ι → ι → unitary A}
    (hW : ∀ p, plaquetteHolonomy e U p = W p.dir1 p.dir2) (Y : LatticeLink X ι → selfAdjoint A) :
    HasDerivAt (fun t : ℝ ↦ plaquetteAction e τ univ (twistField U (t • Y))) 0 0 := by
  refine (hasDerivAt_plaquetteAction_twistField e τ univ U Y).congr_deriv ?_
  have hcom (p : LatticePlaquette X ι) (l : LatticeLink X ι) :
      Commute (U l : A) ((plaquetteHolonomy e U p : unitary A) : A) := by
    rw [plaquetteHolonomy_eq_pathHolonomy]
    exact (commute_pathHolonomy e (fun l' ↦ hU l' l) _ _).symm
  have hterm (p : LatticePlaquette X ι) :
      τ ((I • pathHolonomyDeriv U e Y p.site (plaquetteWord p)) *
        ((plaquetteHolonomy e U p : unitary A) : A)) =
      Abelian.pathSum e (fun l ↦ τ ((I • ((Y l : selfAdjoint A) : A)) *
        ((W p.dir1 p.dir2 : unitary A) : A))) p.site (plaquetteWord p) := by
    rw [trace_mul_pathHolonomyDeriv_of_commute e hτ (hcom p), hW]
  rw [Finset.sum_congr rfl fun p _ ↦ hterm p, neg_eq_zero,
    ← Fintype.sum_equiv LatticePlaquette.equivProd.symm _ _ fun _ ↦ rfl,
    Fintype.sum_prod_type_right]
  have hsymm (q : X × {d : ι × ι // d.1 < d.2}) :
      LatticePlaquette.equivProd.symm q = ⟨q.1, q.2.1.1, q.2.1.2, q.2.2⟩ := by
    rw [Equiv.symm_apply_eq, LatticePlaquette.equivProd_apply]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  simp only [hsymm]
  exact sum_pathSum_plaquetteWord_eq_zero e _ d.1.1 d.1.2 d.2

/-- **The critical point in the twist chart**: under the hypotheses of
`hasDerivAt_plaquetteAction_twistField_zero_of_commute`, `d S(exp (i Y) U)|_{Y = 0} = 0`. -/
theorem fderiv_plaquetteAction_twistField_eq_zero_of_commute (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) {U : LatticeLink X ι → unitary A}
    (hU : ∀ l l', Commute (U l : A) (U l' : A)) {W : ι → ι → unitary A}
    (hW : ∀ p, plaquetteHolonomy e U p = W p.dir1 p.dir2) :
    fderiv ℝ (fun Y ↦ plaquetteAction e τ univ (twistField U Y)) 0 = 0 := by
  have hd := (analyticAt_plaquetteAction_twistField e τ univ U 0).differentiableAt.hasFDerivAt
  refine ContinuousLinearMap.ext fun Y ↦ ?_
  have hline : HasDerivAt (fun t : ℝ ↦ t • Y) Y 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
  have hcomp := hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  exact hcomp.unique (hasDerivAt_plaquetteAction_twistField_zero_of_commute e τ hτ hU hW Y)

end Critical

end LatticeGauge
