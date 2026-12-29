/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitaryMinimum
public import GibbsMeasure.Model.LatticeGauge.VacuumPolarization
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The `U(2)` and `SU(2)` background fields agree on traceless data

The background field of the `U(n)` problem (`IsBackgroundFieldChart`, `τ = Tr`) and that of the
`SU(n)` problem (`IsSpecialUnitaryBackgroundFieldChart`) are charts of two different constrained
critical-point problems: the `U(n)` field may carry a trace part for traceless coarse data. For
`n = 2` it does not.

**The centre.** A scalar field `c` shifts the complexified configuration by the central field
`exp (i c)` (`expField_add_algebraMap`), every transport by a central factor
(`pathHolonomy_mul_of_commute`: the transport of a product of fields whose links commute is the
product of the transports), and near the flat field the constraint by the Abelian
constraint of `c` (`eventually_coarseLogC_add_algebraMap`):
`-i log M(exp (i (Z + c 1))) = -i log M(exp (i Z)) + (-i log M(exp (i c))) 1`, from
`log (a z) = log a + log z` for `a` near `1` and a scalar `z` near `1`
(`eventually_localLog_mul_algebraMap`). Hence the traceless part of the linearised constraint
vanishes in the scalar directions (`eventually_tracelessProj_fderiv_coarseLogC_algebraMap`).

**`n = 2`.** On `SL(2)` the inverse has the trace of the matrix
(`Matrix.trace_inv_of_card_eq_two`), so at a traceless field the holomorphic Wilson action along
a scalar direction is `∑_p (2 - ((s_p + s_p⁻¹) / 2) tr U(∂p))`, `s_p` the scalar plaquette
holonomy (`wilsonActionC_add_algebraMap`): even in the scalar field, so its derivative in the
scalar directions vanishes (`fderiv_wilsonActionC_algebraMap`).

**Theorem** (`IsSpecialUnitaryBackgroundFieldChart.eventually_isBackgroundFieldChart_eq`). For
`n = 2` and traceless coarse data `b` near `0`, the `U(2)` chart is the `SU(2)` chart:
`ψ b = (Z_SU b, λ_SU b ∘ P)`, `P` the traceless projection. The pair satisfies the `U(2)`
constraint (`IsSpecialUnitaryBackgroundFieldChart.eventually_coarseLogC_eq`) and the `U(2)`
Lagrange equation: in the traceless directions it is the `SU(2)` one, in the scalar directions
both sides vanish; the uniqueness clause of the `U(2)` chart concludes. Hence the vacuum
polarisation tensors read through the two charts agree on traceless colours
(`IsSpecialUnitaryBackgroundFieldChart.polarization_eq_of_card_eq_two`, by
`polarization_eq_of_eventually_eq`): on traceless colours the polarisation tensor of the `SU(2)`
chart is that of the `U(2)` chart, to which `BackgroundField/PolarizationKernel.lean` applies.

**`n ≥ 3`: not here.** On `SU(n)`, `n ≥ 3`, `tr V⁻¹ = conj (tr V)` need not be `tr V`, the
Wilson action need not be even in the scalar directions, and the argument does not apply. The
polarisation tensor of the `SU(N)` chart is the object of the minimal configurations of the tower
(`LargeField/MinimalBackground.lean`); its kernel identities are owed on the `SU(N)` chart itself.
-/

@[expose] public section

open Filter Topology Complex NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### Transports of commuting fields -/

section Centre

variable {X ι G : Type*} [AddGroup X] [Group G] (e : ι → X)

theorem stepTransport_mem_center {V : LatticeLink X ι → G} (hV : ∀ l, V l ∈ Subgroup.center G)
    (x : X) (s : ι × Bool) : stepTransport e V x s ∈ Subgroup.center G := by
  obtain ⟨μ, _ | _⟩ := s
  · exact Subgroup.inv_mem _ (hV ⟨x - e μ, μ⟩)
  · exact hV ⟨x, μ⟩

theorem pathHolonomy_mem_center {V : LatticeLink X ι → G} (hV : ∀ l, V l ∈ Subgroup.center G)
    (x : X) (w : List (ι × Bool)) : pathHolonomy e V x w ∈ Subgroup.center G := by
  induction w generalizing x with
  | nil => exact Subgroup.one_mem _
  | cons s w ih =>
    rw [pathHolonomy_cons]
    exact Subgroup.mul_mem _ (stepTransport_mem_center e hV x s) (ih _)

/-- The step transports of two fields whose links commute pairwise commute. -/
theorem commute_stepTransport_of_commute {U V : LatticeLink X ι → G}
    (h : ∀ l l', Commute (U l) (V l')) (x y : X) (s t : ι × Bool) :
    Commute (stepTransport e U x s) (stepTransport e V y t) := by
  obtain ⟨μ, _ | _⟩ := s <;> obtain ⟨ν, _ | _⟩ := t
  · exact (h _ _).inv_inv
  · exact (h _ _).inv_left
  · exact (h _ _).inv_right
  · exact h _ _

/-- The transports of two fields whose links commute pairwise commute. -/
theorem commute_pathHolonomy_of_commute {U V : LatticeLink X ι → G}
    (h : ∀ l l', Commute (U l) (V l')) (x y : X) (w w' : List (ι × Bool)) :
    Commute (pathHolonomy e U x w) (pathHolonomy e V y w') := by
  have hstep (x : X) (s : ι × Bool) (y : X) (w' : List (ι × Bool)) :
      Commute (stepTransport e U x s) (pathHolonomy e V y w') := by
    induction w' generalizing y with
    | nil => exact Commute.one_right _
    | cons t w' ih => exact (commute_stepTransport_of_commute e h x y s t).mul_right (ih _)
  induction w generalizing x with
  | nil => exact Commute.one_left _
  | cons s w ih => exact (hstep x s y w').mul_left (ih _)

theorem stepTransport_mul_of_commute {U V : LatticeLink X ι → G}
    (h : ∀ l l', Commute (U l) (V l')) (x : X) (s : ι × Bool) :
    stepTransport e (U * V) x s = stepTransport e U x s * stepTransport e V x s := by
  obtain ⟨μ, _ | _⟩ := s
  · change (U _ * V _)⁻¹ = (U _)⁻¹ * (V _)⁻¹
    rw [mul_inv_rev]
    exact (h _ _).inv_inv.eq.symm
  · rfl

/-- **The transport of a product of fields whose links commute** is the product of the
transports (e.g. a field times a central field). -/
theorem pathHolonomy_mul_of_commute {U V : LatticeLink X ι → G}
    (h : ∀ l l', Commute (U l) (V l')) (x : X) (w : List (ι × Bool)) :
    pathHolonomy e (U * V) x w = pathHolonomy e U x w * pathHolonomy e V x w := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    have hc := commute_pathHolonomy_of_commute e h (stepTarget e x s) x w [s]
    rw [pathHolonomy_singleton] at hc
    rw [pathHolonomy_cons, pathHolonomy_cons, pathHolonomy_cons, ih,
      stepTransport_mul_of_commute e h, mul_assoc, mul_assoc, ← mul_assoc (stepTransport e V x s),
      ← hc.eq, mul_assoc]

end Centre

/-! ### Scalar fields: the centre of the background-field problem -/

section Scalar

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] (e : ι → X)

/-- `exp (a + b) = exp a exp b` for commuting elements of a C⋆-algebra. -/
theorem exp_add_of_commute_cstar {a b : A} (h : Commute a b) :
    NormedSpace.exp (a + b) = NormedSpace.exp a * NormedSpace.exp b :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) h
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)

omit [AddCommGroup X] in
/-- **A scalar shift is a central factor**: `exp (i (Z + c 1)) = exp (i Z) exp (i c)`. -/
theorem expField_add_algebraMap (Z : LatticeLink X ι → A) (c : LatticeLink X ι → ℂ) :
    expField (Z + fun l ↦ algebraMap ℂ A (c l)) =
      expField Z * (Units.map (algebraMap ℂ A).toMonoidHom ∘ expField c) := by
  funext l
  apply Units.ext
  have h1 : I • algebraMap ℂ A (c l) = algebraMap ℂ A (I • c l) := by
    rw [smul_eq_mul, map_mul, ← Algebra.smul_def]
  have hc : Commute (I • Z l) (I • algebraMap ℂ A (c l)) :=
    ((Algebra.commute_algebraMap_right (c l) (Z l)).smul_left I).smul_right I
  simp only [coe_expField, Pi.add_apply, Pi.mul_apply, Units.val_mul, Function.comp_apply,
    Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [smul_add, exp_add_of_commute_cstar hc, h1, ← NormedSpace.algebraMap_exp_comm]

theorem mem_center_units_map_algebraMap (u : ℂˣ) :
    Units.map (algebraMap ℂ A).toMonoidHom u ∈ Subgroup.center Aˣ :=
  Subgroup.mem_center_iff.2 fun g ↦
    Units.ext (Algebra.commute_algebraMap_right (u : ℂ) (g : A)).eq

/-- **The transport of a scalar shift**: `U(Z + c 1) = U(Z) U(c)` along every path. -/
theorem pathHolonomy_expField_add_algebraMap (Z : LatticeLink X ι → A)
    (c : LatticeLink X ι → ℂ) (x : X) (w : List (ι × Bool)) :
    pathHolonomy e (expField (Z + fun l ↦ algebraMap ℂ A (c l))) x w =
      pathHolonomy e (expField Z) x w *
        Units.map (algebraMap ℂ A).toMonoidHom (pathHolonomy e (expField c) x w) := by
  rw [expField_add_algebraMap, pathHolonomy_mul_of_commute e (U := expField Z)
    (V := Units.map (algebraMap ℂ A).toMonoidHom ∘ expField c)
    (fun l l' ↦ Subgroup.mem_center_iff.1 (mem_center_units_map_algebraMap _) _),
    map_pathHolonomy]

theorem coe_pathHolonomy_expField_add_algebraMap (Z : LatticeLink X ι → A)
    (c : LatticeLink X ι → ℂ) (x : X) (w : List (ι × Bool)) :
    ((pathHolonomy e (expField (Z + fun l ↦ algebraMap ℂ A (c l))) x w : Aˣ) : A) =
      ((pathHolonomy e (expField Z) x w : Aˣ) : A) *
        algebraMap ℂ A ((pathHolonomy e (expField c) x w : ℂˣ) : ℂ) := by
  rw [pathHolonomy_expField_add_algebraMap, Units.val_mul, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]

theorem plaquetteHolonomy_expField_add_algebraMap [LinearOrder ι] (Z : LatticeLink X ι → A)
    (c : LatticeLink X ι → ℂ) (p : LatticePlaquette X ι) :
    plaquetteHolonomy e (expField (Z + fun l ↦ algebraMap ℂ A (c l))) p =
      plaquetteHolonomy e (expField Z) p *
        Units.map (algebraMap ℂ A).toMonoidHom (plaquetteHolonomy e (expField c) p) := by
  simp only [plaquetteHolonomy_eq_pathHolonomy]
  exact pathHolonomy_expField_add_algebraMap e Z c _ _

/-- **The local logarithm of a product with a scalar**: near `(1, 1)`,
`log (a z) = log a + log z`. -/
theorem eventually_localLog_mul_algebraMap :
    ∀ᶠ p : A × ℂ in 𝓝 (1, 1), localLog ℂ A (p.1 * algebraMap ℂ A p.2) =
      localLog ℂ A p.1 + algebraMap ℂ A (localLog ℂ ℂ p.2) := by
  obtain ⟨han, h0, -, hleft, hright⟩ := localLog_spec ℂ A
  obtain ⟨han', h0', -, -, hright'⟩ := localLog_spec ℂ ℂ
  have h1 : Tendsto (fun p : A × ℂ ↦ localLog ℂ A p.1) (𝓝 (1, 1)) (𝓝 0) := by
    simpa [Function.comp_def, h0] using
      han.continuousAt.tendsto.comp (continuousAt_fst (p := ((1 : A), (1 : ℂ)))).tendsto
  have h2 : Tendsto (fun p : A × ℂ ↦ algebraMap ℂ A (localLog ℂ ℂ p.2)) (𝓝 (1, 1)) (𝓝 0) := by
    simpa [Function.comp_def, h0'] using
      ((continuous_algebraMap (R := ℂ) (A := A)).tendsto _).comp
        (han'.continuousAt.tendsto.comp (continuousAt_snd (p := ((1 : A), (1 : ℂ)))).tendsto)
  have hT : Tendsto (fun p : A × ℂ ↦ localLog ℂ A p.1 + algebraMap ℂ A (localLog ℂ ℂ p.2))
      (𝓝 (1, 1)) (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  filter_upwards [(continuousAt_fst (p := ((1 : A), (1 : ℂ)))).tendsto.eventually hright,
    (continuousAt_snd (p := ((1 : A), (1 : ℂ)))).tendsto.eventually hright',
    hT.eventually hleft]
    with p hp1 hp2 hp3
  have hprod : p.1 * algebraMap ℂ A p.2 =
      NormedSpace.exp (localLog ℂ A p.1 + algebraMap ℂ A (localLog ℂ ℂ p.2)) := by
    rw [exp_add_of_commute_cstar (Algebra.commute_algebraMap_right _ _), hp1,
      ← NormedSpace.algebraMap_exp_comm, hp2]
  rw [hprod, hp3]

variable [Finite X] [Fintype ι] [DecidableEq ι]

/-- **The analytic generator of a scalar shift**: near `0`,
`∑ₜ wₜ log U(Z + c 1)(loopₜ) = ∑ₜ wₜ log U(Z)(loopₜ) + (∑ₜ wₜ log U(c)(loopₜ)) 1`. -/
theorem eventually_averageLogC_add_algebraMap (L : ℕ) (y : X) (μ : ι) :
    ∀ᶠ p : (LatticeLink X ι → A) × (LatticeLink X ι → ℂ) in 𝓝 0,
      averageLogC e L (p.1 + fun l ↦ algebraMap ℂ A (p.2 l)) y μ =
        averageLogC e L p.1 y μ + algebraMap ℂ A (averageLogC e L p.2 y μ) := by
  have ht (w : List (ι × Bool)) :
      ∀ᶠ p : (LatticeLink X ι → A) × (LatticeLink X ι → ℂ) in 𝓝 0,
        localLog ℂ A ((pathHolonomy e (expField (p.1 + fun l ↦ algebraMap ℂ A (p.2 l))) y w :
            Aˣ) : A) =
          localLog ℂ A ((pathHolonomy e (expField p.1) y w : Aˣ) : A) +
            algebraMap ℂ A (localLog ℂ ℂ ((pathHolonomy e (expField p.2) y w : ℂˣ) : ℂ)) := by
    have hT : Tendsto (fun p : (LatticeLink X ι → A) × (LatticeLink X ι → ℂ) ↦
        (((pathHolonomy e (expField p.1) y w : Aˣ) : A),
          ((pathHolonomy e (expField p.2) y w : ℂˣ) : ℂ))) (𝓝 0) (𝓝 (1, 1)) :=
      ((tendsto_pathHolonomy_expField_zero e y w).comp (continuousAt_fst
          (p := (0 : (LatticeLink X ι → A) × (LatticeLink X ι → ℂ)))).tendsto).prodMk_nhds
        ((tendsto_pathHolonomy_expField_zero e y w).comp (continuousAt_snd
          (p := (0 : (LatticeLink X ι → A) × (LatticeLink X ι → ℂ)))).tendsto)
    filter_upwards [hT.eventually eventually_localLog_mul_algebraMap] with p hp
    rw [coe_pathHolonomy_expField_add_algebraMap]
    exact hp
  filter_upwards [(loopIndex (ι := ι) L).eventually_all.2 fun t _ ↦
    ht (blockLoopWord L μ t.2.1 t.2.2)] with p hp
  simp only [averageLogC, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht' ↦ ?_
  rw [hp t ht', smul_add, smul_eq_mul, map_mul, ← Algebra.smul_def]

/-- **The double-contour average of a scalar shift**: near `0`, `M(Z + c 1) = M(Z) M(c)`. -/
theorem eventually_blockAverageC_add_algebraMap (L : ℕ) (y : X) (μ : ι) :
    ∀ᶠ p : (LatticeLink X ι → A) × (LatticeLink X ι → ℂ) in 𝓝 0,
      blockAverageC e L (p.1 + fun l ↦ algebraMap ℂ A (p.2 l)) y μ =
        blockAverageC e L p.1 y μ * algebraMap ℂ A (blockAverageC e L p.2 y μ) := by
  filter_upwards [eventually_averageLogC_add_algebraMap e L y μ] with p hp
  simp only [blockAverageC]
  rw [hp, coe_pathHolonomy_expField_add_algebraMap,
    exp_add_of_commute_cstar (Algebra.commute_algebraMap_right _ _),
    ← NormedSpace.algebraMap_exp_comm, map_mul]
  generalize NormedSpace.exp (averageLogC e L p.1 y μ) = E
  generalize ((pathHolonomy e (expField p.1) y (List.replicate L (μ, true)) : Aˣ) : A) = S
  generalize NormedSpace.exp (averageLogC e L p.2 y μ) = a
  rw [mul_assoc, mul_assoc, ← mul_assoc (algebraMap ℂ A a) S, Algebra.commutes a S, mul_assoc]

variable {L N : ℕ}

/-- **The constraint is covariant under the centre**: near `0`,
`-i log M(exp (i (Z + c 1))) = -i log M(exp (i Z)) + (-i log M(exp (i c))) 1`, the scalar part
the Abelian constraint of `c`. -/
theorem eventually_coarseLogC_add_algebraMap [NeZero L] [NeZero N] :
    ∀ᶠ p : (LatticeLink (ι → ZMod (L * N)) ι → A) × (LatticeLink (ι → ZMod (L * N)) ι → ℂ)
      in 𝓝 0, coarseLogC L N (p.1 + fun l ↦ algebraMap ℂ A (p.2 l)) =
        coarseLogC L N p.1 + fun c ↦ algebraMap ℂ A (coarseLogC L N p.2 c) := by
  have hc (c : LatticeLink (ι → ZMod N) ι) :
      ∀ᶠ p : (LatticeLink (ι → ZMod (L * N)) ι → A) × (LatticeLink (ι → ZMod (L * N)) ι → ℂ)
        in 𝓝 0, coarseLogC L N (p.1 + fun l ↦ algebraMap ℂ A (p.2 l)) c =
          coarseLogC L N p.1 c + algebraMap ℂ A (coarseLogC L N p.2 c) := by
    have hMA : Tendsto (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
        blockAverageC (Pi.single · 1) L Z (torusBlockCenter L N c.site) c.dir) (𝓝 0) (𝓝 1) := by
      simpa using (analyticAt_blockAverageC_zero (A := A) (Pi.single · 1) L
        (torusBlockCenter L N c.site) c.dir).continuousAt.tendsto
    have hMC : Tendsto (fun Z : LatticeLink (ι → ZMod (L * N)) ι → ℂ ↦
        blockAverageC (Pi.single · 1) L Z (torusBlockCenter L N c.site) c.dir) (𝓝 0) (𝓝 1) := by
      simpa using (analyticAt_blockAverageC_zero (A := ℂ) (Pi.single · 1) L
        (torusBlockCenter L N c.site) c.dir).continuousAt.tendsto
    have hT := (hMA.comp (continuousAt_fst (p := (0 : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
      (LatticeLink (ι → ZMod (L * N)) ι → ℂ)))).tendsto).prodMk_nhds
        (hMC.comp (continuousAt_snd (p := (0 : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
          (LatticeLink (ι → ZMod (L * N)) ι → ℂ)))).tendsto)
    filter_upwards [eventually_blockAverageC_add_algebraMap (Pi.single · 1) L
      (torusBlockCenter L N c.site) c.dir, hT.eventually eventually_localLog_mul_algebraMap]
      with p h₁ h₂
    simp only [coarseLogC, Function.comp_apply] at h₂ ⊢
    rw [h₁, h₂, smul_add, neg_add, map_neg, smul_eq_mul, map_mul, ← Algebra.smul_def]
  filter_upwards [Filter.eventually_all.2 hc] with p hp
  funext c
  exact hp c

end Scalar

/-! ### Matrices: the traceless part of the scalar directions -/

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem tracelessProj_algebraMap {Y : Type*} (σ : Y → ℂ) :
    tracelessProj n Y (fun l ↦ algebraMap ℂ (Matrix n n ℂ) (σ l)) = 0 := by
  ext1
  funext l
  simp only [Submodule.coe_zero, Pi.zero_apply]
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subsingleton.elim _ _
  · have hc : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [coe_tracelessProj_apply, Algebra.algebraMap_eq_smul_one, Matrix.trace_smul,
      Matrix.trace_one, smul_eq_mul, mul_div_assoc, div_self hc, mul_one, sub_self]

end Matrix

section ScalarConstraint

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι] [DecidableEq ι] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- **The traceless part of the linearised constraint vanishes in the scalar directions**, near
the flat field. -/
theorem eventually_tracelessProj_fderiv_coarseLogC_algebraMap :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      ∀ c : LatticeLink (ι → ZMod (L * N)) ι → ℂ,
        tracelessProj n _ (fderiv ℂ (coarseLogC L N) Z
          (fun l ↦ algebraMap ℂ (Matrix n n ℂ) (c l))) = 0 := by
  have h := eventually_coarseLogC_add_algebraMap (A := Matrix n n ℂ) (ι := ι) (L := L) (N := N)
  rw [← Prod.mk_zero_zero, nhds_prod_eq] at h
  filter_upwards [h.curry, analyticAt_coarseLogC_zero.eventually_analyticAt] with Z hZ han c
  have hline : HasDerivAt (fun t : ℂ ↦ tracelessProj n _ (coarseLogC L N
      (Z + t • fun l ↦ algebraMap ℂ (Matrix n n ℂ) (c l))))
      (tracelessProj n _ (fderiv ℂ (coarseLogC L N) Z
        (fun l ↦ algebraMap ℂ (Matrix n n ℂ) (c l)))) 0 := by
    have hl : HasDerivAt (fun t : ℂ ↦ Z + t • fun l ↦ algebraMap ℂ (Matrix n n ℂ) (c l))
        (fun l ↦ algebraMap ℂ (Matrix n n ℂ) (c l)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const
        (fun l ↦ algebraMap ℂ (Matrix n n ℂ) (c l))).const_add Z
    have hG := han.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    exact (tracelessProj n _).hasFDerivAt.comp_hasDerivAt 0 hG
  have hconst : (fun t : ℂ ↦ tracelessProj n _ (coarseLogC L N
      (Z + t • fun l ↦ algebraMap ℂ (Matrix n n ℂ) (c l)))) =ᶠ[𝓝 0]
      fun _ ↦ tracelessProj n _ (coarseLogC L N Z) := by
    have ht : Tendsto (fun t : ℂ ↦ t • c) (𝓝 0) (𝓝 0) := by
      have : Tendsto (fun t : ℂ ↦ t • c) (𝓝 0) (𝓝 ((0 : ℂ) • c)) :=
        (continuous_id.smul continuous_const : Continuous fun t : ℂ ↦ t • c).tendsto 0
      rwa [zero_smul] at this
    filter_upwards [ht.eventually hZ] with t ht'
    change tracelessProj n _ (coarseLogC L N
      (Z + t • fun l ↦ algebraMap ℂ (Matrix n n ℂ) (c l))) = tracelessProj n _ (coarseLogC L N Z)
    have hs : (Z + t • fun l ↦ algebraMap ℂ (Matrix n n ℂ) (c l)) =
        Z + fun l ↦ algebraMap ℂ (Matrix n n ℂ) ((t • c) l) := by
      congr 1
      funext l
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]
    rw [hs, ht', map_add, tracelessProj_algebraMap, add_zero]
  exact (hline.unique ((hasDerivAt_const (0 : ℂ) _).congr_of_eventuallyEq hconst))

end ScalarConstraint

section ScalarWilson

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι] [LinearOrder ι]
  {X : Type*} [AddCommGroup X] [Fintype X] (e : ι → X)

/-- **The holomorphic Wilson action along a scalar shift, for `n = 2`**: at a traceless field,
`∑_p (2 - ((s_p + s_p⁻¹) / 2) tr U(∂p))`, `s_p` the plaquette holonomy of the scalar field. -/
theorem wilsonActionC_add_algebraMap (hn : Fintype.card n = 2)
    {Z : LatticeLink X ι → Matrix n n ℂ} (hZ : Z ∈ tracelessFields n (LatticeLink X ι))
    (c : LatticeLink X ι → ℂ) :
    wilsonActionC e (traceCLM n) (1 : LatticeLink X ι → unitary (Matrix n n ℂ)) (Z + fun l ↦
        algebraMap ℂ (Matrix n n ℂ) (c l)) =
      ∑ p, (traceCLM n 1 - (((plaquetteHolonomy e (expField c) p : ℂˣ) : ℂ) +
        (((plaquetteHolonomy e (expField c) p)⁻¹ : ℂˣ) : ℂ)) / 2 *
          ((plaquetteHolonomy e (expField Z) p : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).trace) := by
  have hz (M : Matrix n n ℂ) (z : ℂ) : (algebraMap ℂ (Matrix n n ℂ) z * M).trace = z * M.trace :=
    by rw [← Algebra.smul_def, Matrix.trace_smul, smul_eq_mul]
  have hz' (M : Matrix n n ℂ) (z : ℂ) :
      (M * algebraMap ℂ (Matrix n n ℂ) z).trace = z * M.trace := by
    rw [← Algebra.commutes, hz]
  rw [wilsonActionC_one]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hdet : ((plaquetteHolonomy e (expField Z) p : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
    rw [plaquetteHolonomy_eq_pathHolonomy]
    exact det_pathHolonomy_expField e hZ _ _
  have htr : (((plaquetteHolonomy e (expField Z) p)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).trace =
      ((plaquetteHolonomy e (expField Z) p : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).trace := by
    rw [Matrix.coe_units_inv, Matrix.trace_inv_of_card_eq_two hn hdet]
  rw [plaquetteHolonomy_expField_add_algebraMap, mul_inv_rev, ← map_inv]
  simp only [Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    traceCLM_apply]
  rw [hz', hz, htr]
  ring

/-- **For `n = 2` the holomorphic Wilson action is stationary in the scalar directions** at a
traceless field: it is even in the scalar field (`wilsonActionC_add_algebraMap`). -/
theorem fderiv_wilsonActionC_algebraMap (hn : Fintype.card n = 2)
    {Z : LatticeLink X ι → Matrix n n ℂ} (hZ : Z ∈ tracelessFields n (LatticeLink X ι))
    (c : LatticeLink X ι → ℂ) :
    fderiv ℂ (wilsonActionC e (traceCLM n) (1 : LatticeLink X ι → unitary (Matrix n n ℂ))) Z
      (fun l ↦ algebraMap ℂ (Matrix n n ℂ) (c l)) = 0 := by
  obtain ⟨C, hC⟩ : ∃ C : LatticeLink X ι → Matrix n n ℂ,
      C = fun l ↦ algebraMap ℂ (Matrix n n ℂ) (c l) := ⟨_, rfl⟩
  rw [← hC]
  have hline (t : ℂ) : Z + t • C = Z + fun l ↦ algebraMap ℂ (Matrix n n ℂ) ((t • c) l) := by
    rw [hC]
    congr 1
    funext l
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]
  have hs (t : ℂ) (p : LatticePlaquette X ι) :
      plaquetteHolonomy e (expField ((-t) • c)) p =
        (plaquetteHolonomy e (expField (t • c)) p)⁻¹ := by
    have h : expField ((-t) • c) = invMonoidHom ∘ expField (t • c) := by
      funext l
      apply Units.ext
      simp only [Function.comp_apply, invMonoidHom_apply, coe_expField, coe_expField_inv,
        Pi.smul_apply, smul_eq_mul]
      congr 1
      ring
    rw [h, plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
    exact (map_pathHolonomy (expField (t • c)) (invMonoidHom : ℂˣ →* ℂˣ) _ _).symm
  have heven (t : ℂ) :
      wilsonActionC e (traceCLM n) (1 : LatticeLink X ι → unitary (Matrix n n ℂ)) (Z + (-t) • C) =
      wilsonActionC e (traceCLM n) (1 : LatticeLink X ι → unitary (Matrix n n ℂ)) (Z + t • C) := by
    rw [hline, hline, wilsonActionC_add_algebraMap e hn hZ, wilsonActionC_add_algebraMap e hn hZ]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hs, inv_inv]
    ring
  have hd : HasDerivAt (fun t : ℂ ↦ wilsonActionC e (traceCLM n)
      (1 : LatticeLink X ι → unitary (Matrix n n ℂ)) (Z + t • C))
      (fderiv ℂ
          (wilsonActionC e (traceCLM n) (1 : LatticeLink X ι → unitary (Matrix n n ℂ))) Z C) 0 := by
    have hl : HasDerivAt (fun t : ℂ ↦ Z + t • C) C 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const C).const_add Z
    exact (analyticAt_wilsonActionC e (traceCLM n)
        (1 : LatticeLink X ι → unitary (Matrix n n ℂ)) Z).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hd' : HasDerivAt (fun t : ℂ ↦ wilsonActionC e (traceCLM n)
      (1 : LatticeLink X ι → unitary (Matrix n n ℂ)) (Z + t • C))
      (fderiv ℂ
          (wilsonActionC e (traceCLM n)
              (1 : LatticeLink X ι → unitary (Matrix n n ℂ))) Z C) (-id (0 : ℂ)) := by
    simpa using hd
  have hev : (fun t : ℂ ↦ wilsonActionC e (traceCLM n)
      (1 : LatticeLink X ι → unitary (Matrix n n ℂ)) (Z + t • C)) =ᶠ[𝓝 0]
      ((fun t : ℂ ↦ wilsonActionC e (traceCLM n) (1 : LatticeLink X ι → unitary (Matrix n n ℂ))
          (Z + t • C)) ∘ fun x ↦ -id x) :=
    Filter.Eventually.of_forall fun t ↦ (heven t).symm
  have hneg := (hd'.comp (0 : ℂ) (hasDerivAt_id (0 : ℂ)).neg).congr_of_eventuallyEq hev
  have := hd.unique hneg
  linear_combination this / 2

end ScalarWilson

/-! ### The polarisation tensor on a subspace -/

section Polarization

variable {Y A : Type*} [Fintype Y] [DecidableEq Y] [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- **The polarisation tensor in the directions of a subspace depends only on the restriction**:
two functionals analytic at `0` that agree near `0` on a subspace `V` have the same polarisation
tensor at colours `a`, `b` with `δ_c a, δ_{c′} b ∈ V`. -/
theorem polarization_eq_of_eventually_eq {F₁ F₂ : (Y → A) → ℂ} (hF₁ : AnalyticAt ℂ F₁ 0)
    (hF₂ : AnalyticAt ℂ F₂ 0) (V : Submodule ℂ (Y → A))
    (h : ∀ᶠ v : V in 𝓝 0, F₁ (v : Y → A) = F₂ v) {c c' : Y} {a b : A} (ha : Pi.single c a ∈ V)
    (hb : Pi.single c' b ∈ V) : polarization F₁ c a c' b = polarization F₂ c a c' b := by
  have key (F : (Y → A) → ℂ) (hF : AnalyticAt ℂ F 0) (u w : V) :
      fderiv ℂ (fderiv ℂ (F ∘ V.subtypeL)) 0 u w = fderiv ℂ (fderiv ℂ F) 0 u w := by
    have h0 : V.subtypeL 0 = 0 := map_zero _
    have hd : ∀ᶠ y in 𝓝 (V.subtypeL 0), DifferentiableAt ℂ F y := by
      rw [h0]
      exact hF.eventually_analyticAt.mono fun y hy ↦ hy.differentiableAt
    have hd' : DifferentiableAt ℂ (fderiv ℂ F) (V.subtypeL 0) := by
      rw [h0]
      exact hF.fderiv.differentiableAt
    have h := fderiv_fderiv_comp_continuousLinearMap_apply V.subtypeL hd hd' u w
    rw [h0] at h
    exact h
  have heq : F₁ ∘ V.subtypeL =ᶠ[𝓝 0] F₂ ∘ V.subtypeL := h
  have h2 := congrArg (fun T ↦ T ⟨Pi.single c a, ha⟩ ⟨Pi.single c' b, hb⟩)
    ((heq.fderiv (𝕜 := ℂ)).fderiv_eq (𝕜 := ℂ))
  rw [key F₁ hF₁, key F₂ hF₂] at h2
  exact h2

end Polarization

/-! ### The comparison of the charts -/

section Comparison

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N] {o : List ι}
  {ψ : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) →
    axialFields (Matrix n n ℂ) L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)}
  {φ : tracelessFields n (LatticeLink (ι → ZMod N) ι) →
    tracelessAxialFields n L N o × StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι))}

theorem hasFDerivAt_tracelessAxialWilson (Z : tracelessAxialFields n L N o) :
    HasFDerivAt (tracelessAxialWilson n L N o)
      (fderiv ℂ (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1)
          (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ∘L
        (tracelessAxialFields n L N o).subtypeL) Z :=
  (analyticAt_wilsonActionC _ _ 1 _).differentiableAt.hasFDerivAt.comp Z
    (tracelessAxialFields n L N o).subtypeL.hasFDerivAt

theorem hasFDerivAt_axialWilson (Z : axialFields (Matrix n n ℂ) L N o) :
    HasFDerivAt (axialWilson (Matrix n n ℂ) L N o (traceCLM n))
      (fderiv ℂ (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1)
          (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ∘L
        (axialFields (Matrix n n ℂ) L N o).subtypeL) Z :=
  (analyticAt_wilsonActionC _ _ 1 _).differentiableAt.hasFDerivAt.comp Z
    (axialFields (Matrix n n ℂ) L N o).subtypeL.hasFDerivAt

theorem hasFDerivAt_tracelessAxialConstraint {Z : tracelessAxialFields n L N o}
    (hd : DifferentiableAt ℂ (coarseLogC L N)
      (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) :
    HasFDerivAt (tracelessAxialConstraint n L N o (coarseLogC L N))
      (tracelessProj n _ ∘L fderiv ℂ (coarseLogC L N)
          (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ∘L
        (tracelessAxialFields n L N o).subtypeL) Z :=
  (tracelessProj n _).hasFDerivAt.comp Z
    (hd.hasFDerivAt.comp Z (tracelessAxialFields n L N o).subtypeL.hasFDerivAt)

theorem hasFDerivAt_axialConstraint {Z : axialFields (Matrix n n ℂ) L N o}
    (hd : DifferentiableAt ℂ (coarseLogC L N)
      (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) :
    HasFDerivAt (axialConstraint (Matrix n n ℂ) L N o (coarseLogC L N))
      (fderiv ℂ (coarseLogC L N) (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ∘L
        (axialFields (Matrix n n ℂ) L N o).subtypeL) Z :=
  hd.hasFDerivAt.comp Z (axialFields (Matrix n n ℂ) L N o).subtypeL.hasFDerivAt

/-- **For `n = 2` the `U(2)` chart is the `SU(2)` chart on traceless data**: near `0`,
`ψ b = (Z_SU b, λ_SU b ∘ P)` for traceless coarse data `b`, `P` the traceless projection. -/
theorem IsSpecialUnitaryBackgroundFieldChart.eventually_isBackgroundFieldChart_eq
    (hn : Fintype.card n = 2) (hψ : IsBackgroundFieldChart (Matrix n n ℂ) L N o (traceCLM n) ψ)
    (hφ : IsSpecialUnitaryBackgroundFieldChart n L N o φ) :
    ∀ᶠ b : tracelessFields n (LatticeLink (ι → ZMod N) ι) in 𝓝 0,
      ψ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) =
      (tracelessAxialIncl n L N o (φ b).1,
        (φ b).2 ∘L tracelessProj n (LatticeLink (ι → ZMod N) ι)) := by
  have hΦ : Tendsto (fun b : tracelessFields n (LatticeLink (ι → ZMod N) ι) ↦
      ((b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ),
        (tracelessAxialIncl n L N o (φ b).1,
          (φ b).2 ∘L tracelessProj n (LatticeLink (ι → ZMod N) ι)))) (𝓝 0)
      (𝓝 (0, (0, 0))) := by
    have h1 := ((tracelessFields n (LatticeLink (ι → ZMod N) ι)).subtypeL.continuous.tendsto 0)
    have h2 := ((tracelessAxialIncl n L N o).continuous.tendsto 0).comp hφ.tendsto_fst
    have h3 := (((ContinuousLinearMap.compL ℂ (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)
      (tracelessFields n (LatticeLink (ι → ZMod N) ι)) ℂ).flip
        (tracelessProj n (LatticeLink (ι → ZMod N) ι))).continuous.tendsto 0).comp
          hφ.tendsto_snd
    simp only [map_zero] at h1 h2 h3
    exact h1.prodMk_nhds (h2.prodMk_nhds h3)
  have hZ : Tendsto (fun b ↦ ((φ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
      (𝓝 0) (𝓝 0) := hφ.tendsto_coe_fst
  filter_upwards [hΦ.eventually hψ.2.2.2, hφ.2.2.1, (hφ.eventually_coarseLogC_eq
      eventually_coarseLogC_mem_tracelessFields),
    hZ.eventually analyticAt_coarseLogC_zero.eventually_analyticAt,
    hZ.eventually eventually_tracelessProj_fderiv_coarseLogC_algebraMap]
    with b hb hcrit hcl han hsc
  refine hb.1 ⟨hcl, ?_⟩
  change fderiv ℂ (axialWilson (Matrix n n ℂ) L N o (traceCLM n))
      (tracelessAxialIncl n L N o (φ b).1) =
    ((φ b).2 ∘L tracelessProj n (LatticeLink (ι → ZMod N) ι)) ∘L
      fderiv ℂ (axialConstraint (Matrix n n ℂ) L N o (coarseLogC L N))
        (tracelessAxialIncl n L N o (φ b).1)
  have hd := han.differentiableAt
  rw [(hasFDerivAt_axialWilson _).fderiv,
    (hasFDerivAt_axialConstraint (Z := tracelessAxialIncl n L N o (φ b).1) hd).fderiv]
  have hSU := hcrit.2
  rw [(hasFDerivAt_tracelessAxialWilson (φ b).1).fderiv,
    (hasFDerivAt_tracelessAxialConstraint hd).fderiv] at hSU
  ext1 W
  -- the traceless and scalar parts of `W`
  have hW₀ : (tracelessProj n (LatticeLink (ι → ZMod (L * N)) ι)
      (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) :
        LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ∈ tracelessAxialFields n L N o := by
    refine (mem_tracelessAxialFields o).2 ⟨fun l hl ↦ ?_, (tracelessProj n _ _).2⟩
    rw [coe_tracelessProj_apply, W.2 l hl, Matrix.trace_zero, zero_div, zero_smul, sub_zero]
  obtain ⟨c, hc⟩ : ∃ c : LatticeLink (ι → ZMod (L * N)) ι → ℂ,
      c = fun l ↦ ((W : _ → Matrix n n ℂ) l).trace / Fintype.card n := ⟨_, rfl⟩
  have hsplit : (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) =
      (tracelessProj n (LatticeLink (ι → ZMod (L * N)) ι) (W : _ → Matrix n n ℂ) :
        _ → Matrix n n ℂ) + fun l ↦ algebraMap ℂ (Matrix n n ℂ) (c l) := by
    funext l
    simp only [hc, Pi.add_apply, coe_tracelessProj_apply, Algebra.algebraMap_eq_smul_one,
      sub_add_cancel]
  have hW := congrArg (fun T ↦ T ⟨_, hW₀⟩) hSU
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    coe_tracelessAxialIncl] at hW ⊢
  rw [hsplit]
  simp only [map_add]
  rw [fderiv_wilsonActionC_algebraMap _ hn (coe_mem_tracelessFields o (φ b).1) c, hsc c,
    map_zero, add_zero, add_zero]
  exact hW

/-- **For `n = 2` the vacuum polarisation tensors of the `U(2)` and `SU(2)` background fields
agree on traceless colours**: for `E` analytic at `0`, the polarisation tensor of `b ↦ E (Z_U b)`
at traceless `a`, `b` is that of `b ↦ E (Z_SU (P b))`. -/
theorem IsSpecialUnitaryBackgroundFieldChart.polarization_eq_of_card_eq_two
    (hn : Fintype.card n = 2) (hψ : IsBackgroundFieldChart (Matrix n n ℂ) L N o (traceCLM n) ψ)
    (hφ : IsSpecialUnitaryBackgroundFieldChart n L N o φ)
    {E : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) → ℂ} (hE : AnalyticAt ℂ E 0)
    (c c' : LatticeLink (ι → ZMod N) ι) {a b : Matrix n n ℂ} (ha : a.trace = 0)
    (hb : b.trace = 0) :
    polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) c a c' b =
      polarization (fun b ↦ E ((φ (tracelessProj n (LatticeLink (ι → ZMod N) ι) b)).1 :
        LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) c a c' b := by
  set P := tracelessProj n (LatticeLink (ι → ZMod N) ι) with hP
  have hF₂ : AnalyticAt ℂ (fun b ↦ E ((φ (P b)).1 :
      LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)) 0 := by
    set Φ : tracelessAxialFields n L N o ×
        StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι)) →L[ℂ]
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) :=
      (tracelessAxialFields n L N o).subtypeL.comp (ContinuousLinearMap.fst ℂ _ _)
    have hφ' : AnalyticAt ℂ φ (P 0) := by rw [map_zero]; exact hφ.2.1
    have h1 : AnalyticAt ℂ (Φ ∘ φ ∘ P) 0 :=
      (Φ.analyticAt _).comp (hφ'.comp (P.analyticAt 0))
    have h0 : (Φ ∘ φ ∘ P) 0 = 0 := by
      simp only [Function.comp_apply, map_zero]
      rw [hφ.1]
      rfl
    have hE' : AnalyticAt ℂ E ((Φ ∘ φ ∘ P) 0) := by rw [h0]; exact hE
    exact hE'.comp h1
  have hmem (c : LatticeLink (ι → ZMod N) ι) {a : Matrix n n ℂ} (ha : a.trace = 0) :
      Pi.single c a ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι) := by
    refine mem_tracelessFields.2 fun l ↦ ?_
    by_cases hl : l = c
    · subst hl
      simpa using ha
    · simp [hl]
  refine polarization_eq_of_eventually_eq (hψ.analyticAt_comp hE) hF₂ _ ?_ (hmem c ha)
    (hmem c' hb)
  filter_upwards [hφ.eventually_isBackgroundFieldChart_eq hn hψ] with v hv
  show E _ = E _
  simp only [hv, hP, tracelessProj_coe, coe_tracelessAxialIncl]

end Comparison

end LatticeGauge
