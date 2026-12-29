/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LinearisedAverage
public import GibbsMeasure.Model.LatticeGauge.Abelian.Gaussian
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exponential.ListProd
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.HermitianCoordinates
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The Hessian of a lattice gauge action at the trivial field

For gauge fields with values in the unitaries of a C⋆-algebra `A` and a *trace* `τ : A →L[ℝ] ℝ`
(`τ (a b) = τ (b a)`; `re tr` on `n × n` matrices), the plaquette action is
`plaquetteAction e τ P U = ∑_{p ∈ P} τ (1 - U_p)` (Wilson's action for `τ = re tr`). Along the
fields `exp (i t Y)`, `Y` a field of self-adjoint elements (the Lie algebra), at the trivial
field `U = 1`:

* `coe_pathHolonomy_twistField_one`: the transport along a path is the product of exponentials
  `exp (t z₁) ⋯ exp (t zₘ)` of the generators `zₖ = ± i Y(lₖ)` (`flatGenerators`), and around a
  plaquette the generators add up to `i F_p`, `F_p = flatCurl e Y p`
  (`sum_flatGenerators_plaquette`);
* `deriv_deriv_plaquetteAction`: **the Hessian of the action at the trivial field is the Maxwell
  form of `Y`**, `d²/dt² S(exp (i t Y)) |₀ = ∑_p τ (F_p²)`, from the second derivative of a product
  of exponentials under a trace (`List.trace_expProdDeriv₂`);
* `sum_trace_flatCurl_eq`: in real coordinates `φ a` orthonormal for the trace form,
  `τ (F²) = ∑_a (φ a F)²`, the Hessian is `∑_a ‖curl (φ a ∘ Y)‖²`: one copy of the abelian
  Maxwell form per coordinate ([CA] P1 counts `N² - 1` for `SU(N)`; for `U(n)` with
  `τ = re tr` the coordinates `Matrix.hermitianCoord` are `n²`);
* `map_linearisedBlockAverage_one`: at the trivial field the linearised double-contour average
  of `Y` has the coordinates `Abelian.blockAverage e L (φ a ∘ Y)`;
* `isLeast_hessian_plaquetteAction`: **the flat quadratic form of the renormalization step**
  (CMP 95 §1; [CA] 8.2): on the torus `(ℤ/LN)^ι` blocked to `(ℤ/N)^ι`, the least value of the
  Hessian over the fields whose linearised block average has the coordinates `B a` is
  `∑_a ⟨B a, 𝒜 (B a)⟩`, `𝒜` the abelian effective form of `Abelian.blockForm`; for Wilson's
  `U(n)` action (`reTrace`, `Matrix.hermitianCoord`) with no hypothesis left:
  `isLeast_hessian_wilsonAction`.

The Hessian of `V ↦ A(U_k(V))` at a flat `V` is this least value once the linearisation of the
background field `U_k` at the trivial field is known to be the abelian minimiser; that
linearisation is not proved here.
-/

@[expose] public section

open Complex Finset NormedSpace
open scoped Matrix

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### Transports of `exp (i t Y)` -/

section Generators

variable [AddGroup X] (e : ι → X)

/-- The generators `± i Y(l)` of the steps of a path for the field `exp (i t Y)`: `i Y(l)` for a
link traversed forward, `-i Y(l)` backward. -/
noncomputable def flatGenerators (Y : LatticeLink X ι → selfAdjoint A) :
    X → List (ι × Bool) → List A
  | _, [] => []
  | x, s :: w => (if s.2 then I • (Y ⟨x, s.1⟩ : A) else -(I • (Y ⟨x - e s.1, s.1⟩ : A))) ::
      flatGenerators Y (stepTarget e x s) w

/-- **The transport of `exp (i t Y)` is a product of exponentials**:
`U(w) = exp (t z₁) ⋯ exp (t zₘ)` with the generators `zₖ = ± i Y(lₖ)` of the steps. -/
theorem coe_pathHolonomy_twistField_one (Y : LatticeLink X ι → selfAdjoint A) (t : ℝ) (x : X)
    (w : List (ι × Bool)) :
    ((pathHolonomy e (twistField 1 (t • Y)) x w : unitary A) : A) =
      List.expProd (flatGenerators e Y x w) t := by
  induction w generalizing x with
  | nil => simp [flatGenerators]
  | cons s w ih =>
    rw [pathHolonomy_cons, Submonoid.coe_mul, ih, flatGenerators, List.expProd_cons]
    congr 1
    obtain ⟨μ, _ | _⟩ := s
    · simp only [stepTransport, twistField, Pi.one_apply, mul_one, Bool.false_eq_true,
        ite_false, expUnitary_inv, selfAdjoint.expUnitary_coe, Pi.smul_apply]
      congr 1
      simp only [NegMemClass.coe_neg, selfAdjoint.val_smul, smul_neg]
      rw [smul_comm]
    · simp only [stepTransport, twistField, Pi.one_apply, mul_one, ite_true,
        selfAdjoint.expUnitary_coe, Pi.smul_apply, selfAdjoint.val_smul]
      rw [smul_comm]

end Generators

/-! ### The Hessian of a plaquette -/

section Plaquette

variable [AddCommGroup X] [LinearOrder ι] (e : ι → X)

/-- **The plaquette action** `∑_{p ∈ P} τ (1 - U_p)` of a unitary gauge field over a finite set
`P` of plaquettes; for `τ = re tr` on `n × n` matrices it is Wilson's action
`∑_p (n - re tr U_p)` (`wilsonEnergy`). -/
noncomputable def plaquetteAction (τ : A →L[ℝ] ℝ) (P : Finset (LatticePlaquette X ι))
    (U : LatticeLink X ι → unitary A) : ℝ :=
  ∑ p ∈ P, τ (1 - ((plaquetteHolonomy e U p : unitary A) : A))

/-- The curl of a Lie-algebra-valued field on a plaquette:
`Y(x, μ) + Y(x + e μ, ν) - Y(x + e ν, μ) - Y(x, ν)`. -/
noncomputable def flatCurl (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) : selfAdjoint A :=
  LatticeGauge.curl e Y p

theorem flatCurl_apply (Y : LatticeLink X ι → selfAdjoint A) (p : LatticePlaquette X ι) :
    flatCurl e Y p = Y ⟨p.site, p.dir1⟩ + Y ⟨p.site + e p.dir1, p.dir2⟩ -
      Y ⟨p.site + e p.dir2, p.dir1⟩ - Y ⟨p.site, p.dir2⟩ :=
  LatticeGauge.curl_apply e Y p

/-- The real coordinates of the curl are the curls of the coordinates. -/
theorem map_flatCurl (φ : A →ₗ[ℝ] ℝ) (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) :
    φ (flatCurl e Y p : A) = Abelian.curl e (fun l ↦ φ (Y l : A)) p := by
  simp only [flatCurl_apply, AddSubgroupClass.coe_sub, AddMemClass.coe_add, map_sub, map_add,
    Abelian.curl_apply]

/-- The generators around a plaquette add up to `i` times the curl. -/
theorem sum_flatGenerators_plaquette (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) :
    (flatGenerators e Y p.site [(p.dir1, true), (p.dir2, true), (p.dir1, false),
      (p.dir2, false)]).sum = I • (flatCurl e Y p : A) := by
  have h₁ : p.site + e p.dir1 + e p.dir2 - e p.dir1 = p.site + e p.dir2 := by abel
  simp only [flatGenerators, stepTarget, ite_true, Bool.false_eq_true, ite_false,
    List.sum_cons, List.sum_nil, flatCurl_apply, AddSubgroupClass.coe_sub, AddMemClass.coe_add,
    smul_sub, smul_add, h₁, add_sub_cancel_right]
  abel

/-- **The Hessian of a plaquette energy at the trivial field.** For a trace `τ` (continuous,
`ℝ`-linear, `τ (a b) = τ (b a)`) and the energy `τ (1 - U_p)` of the plaquette `p`, along the
fields `exp (i t Y)`: `d²/dt² τ (1 - U_p) |₀ = τ (F_p²)`, `F_p = flatCurl e Y p`. -/
theorem hasDerivAt_trace_plaquette (τ : A →L[ℝ] ℝ) (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) :
    (∀ t, HasDerivAt
      (fun t : ℝ ↦ τ (1 - ((plaquetteHolonomy e (twistField 1 (t • Y)) p : unitary A) : A)))
      (-τ (List.expProdDeriv (flatGenerators e Y p.site
        [(p.dir1, true), (p.dir2, true), (p.dir1, false), (p.dir2, false)]) t)) t) ∧
    HasDerivAt (fun t : ℝ ↦ -τ (List.expProdDeriv (flatGenerators e Y p.site
        [(p.dir1, true), (p.dir2, true), (p.dir1, false), (p.dir2, false)]) t))
      (-τ (List.expProdDeriv₂ (flatGenerators e Y p.site
        [(p.dir1, true), (p.dir2, true), (p.dir1, false), (p.dir2, false)]))) 0 := by
  set G := flatGenerators e Y p.site
    [(p.dir1, true), (p.dir2, true), (p.dir1, false), (p.dir2, false)]
  have hf : (fun t : ℝ ↦
      τ (1 - ((plaquetteHolonomy e (twistField 1 (t • Y)) p : unitary A) : A))) =
      fun t ↦ τ 1 - τ (List.expProd G t) := by
    funext t
    rw [plaquetteHolonomy, squareHolonomy_eq_pathHolonomy, coe_pathHolonomy_twistField_one,
      map_sub]
  refine ⟨fun t ↦ ?_, ?_⟩
  · rw [hf]
    have h := (τ.hasFDerivAt.comp_hasDerivAt t (List.hasDerivAt_expProd G t)).const_sub (τ 1)
    simpa using h
  · exact (τ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (List.hasDerivAt_expProdDeriv_zero G)).neg

/-- The value `-τ (f''(0)) = τ (F_p²)`. -/
theorem neg_trace_expProdDeriv₂_plaquette (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) :
    -τ (List.expProdDeriv₂ (flatGenerators e Y p.site
      [(p.dir1, true), (p.dir2, true), (p.dir1, false), (p.dir2, false)])) =
      τ ((flatCurl e Y p : A) * (flatCurl e Y p : A)) := by
  have h := List.trace_expProdDeriv₂ (τ : A →ₗ[ℝ] ℝ) hτ (flatGenerators e Y p.site
    [(p.dir1, true), (p.dir2, true), (p.dir1, false), (p.dir2, false)])
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [h, sum_flatGenerators_plaquette, smul_mul_smul_comm, I_mul_I, neg_one_smul, map_neg,
    neg_neg]

end Plaquette

/-! ### The Hessian of the action -/

section Action

variable [AddCommGroup X] [LinearOrder ι] (e : ι → X)

/-- **The Hessian of the plaquette action at the trivial field** is the Maxwell form of the
Lie-algebra-valued field: for the action `∑_{p ∈ P} τ (1 - U_p)` over a finite set `P` of
plaquettes and a trace `τ`,
`d²/dt² ∑_p τ (1 - U_p(exp (i t Y))) |₀ = ∑_p τ (F_p²)`, `F_p = flatCurl e Y p`. -/
theorem deriv_deriv_plaquetteAction (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette X ι)) (Y : LatticeLink X ι → selfAdjoint A) :
    deriv (deriv fun t : ℝ ↦ plaquetteAction e τ P (twistField 1 (t • Y))) 0 =
      ∑ p ∈ P, τ ((flatCurl e Y p : A) * (flatCurl e Y p : A)) := by
  have h₁ : ∀ t, HasDerivAt (fun t : ℝ ↦ plaquetteAction e τ P (twistField 1 (t • Y)))
      (∑ p ∈ P, -τ (List.expProdDeriv (flatGenerators e Y p.site
        [(p.dir1, true), (p.dir2, true), (p.dir1, false), (p.dir2, false)]) t)) t := fun t ↦ by
    have := HasDerivAt.fun_sum (u := P)
      fun p _ ↦ (hasDerivAt_trace_plaquette e τ Y p).1 t
    simpa [plaquetteAction] using this
  have hd : deriv (fun t : ℝ ↦ plaquetteAction e τ P (twistField 1 (t • Y))) =
      fun t : ℝ ↦ ∑ p ∈ P, -τ (List.expProdDeriv (flatGenerators e Y p.site
        [(p.dir1, true), (p.dir2, true), (p.dir1, false), (p.dir2, false)]) t) :=
    funext fun t ↦ (h₁ t).deriv
  have h₂ := HasDerivAt.fun_sum (u := P) fun p _ ↦ (hasDerivAt_trace_plaquette e τ Y p).2
  rw [hd, h₂.deriv]
  exact Finset.sum_congr rfl fun p _ ↦ neg_trace_expProdDeriv₂_plaquette e τ hτ Y p

/-- **The Hessian is `N` copies of the abelian Maxwell form** ([CA] P1: `N² - 1` copies for
`SU(N)`). If the real coordinates `φ a` are orthonormal for the trace form on self-adjoint
elements, `τ (F²) = ∑_a (φ a F)²`, then
`∑_p τ (F_p²) = ∑_a ∑_p (curl (φ a ∘ Y))(p)²`. -/
theorem sum_trace_flatCurl_eq {κ : Type*} [Fintype κ] (τ : A →L[ℝ] ℝ) (φ : κ → A →ₗ[ℝ] ℝ)
    (hφ : ∀ F : selfAdjoint A, τ ((F : A) * (F : A)) = ∑ a, (φ a (F : A)) ^ 2)
    (P : Finset (LatticePlaquette X ι)) (Y : LatticeLink X ι → selfAdjoint A) :
    ∑ p ∈ P, τ ((flatCurl e Y p : A) * (flatCurl e Y p : A)) =
      ∑ a, ∑ p ∈ P, (Abelian.curl e (fun l ↦ φ a (Y l : A)) p) ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hφ]
  simp only [map_flatCurl]

end Action

/-! ### The linearised block average at the trivial field -/

section Linearised

variable [Fintype ι] [LinearOrder ι] [AddCommGroup X] (e : ι → X)

omit [Fintype ι] [LinearOrder ι] in
/-- At the trivial field the linearised transport is the path sum: `φ (h_w(Y)) = ∑_w ± φ (Y)`. -/
theorem map_pathHolonomyDeriv_one (φ : A →ₗ[ℝ] ℝ) (Y : LatticeLink X ι → selfAdjoint A) (x : X)
    (w : List (ι × Bool)) :
    φ (pathHolonomyDeriv 1 e Y x w) = Abelian.pathSum e (fun l ↦ φ (Y l : A)) x w := by
  induction w generalizing x with
  | nil => simp [pathHolonomyDeriv]
  | cons s w ih =>
    have h1 : stepTransport e (1 : LatticeLink X ι → unitary A) x s = 1 := by
      obtain ⟨μ, _ | _⟩ := s <;> simp [stepTransport]
    have hc (a : A) : unitaryConj (1 : unitary A) a = a := by simp [unitaryConj_apply]
    rw [pathHolonomyDeriv, h1, hc, map_add, ih, Abelian.pathSum_cons]
    congr 1
    obtain ⟨μ, _ | _⟩ := s <;> simp [stepTransportDeriv, hc]

/-- **At the trivial field the linearised block average is the abelian block average of the
coordinates**: `φ (linearisedBlockAverage e 1 L y μ Y) = Abelian.blockAverage e L (φ ∘ Y) y μ`. -/
theorem map_linearisedBlockAverage_one (φ : A →ₗ[ℝ] ℝ) (L : ℕ) (y : X) (μ : ι)
    (Y : LatticeLink X ι → selfAdjoint A) :
    φ (linearisedBlockAverage e 1 L y μ Y) =
      Abelian.blockAverage e L (fun l ↦ φ (Y l : A)) y μ := by
  rw [linearisedBlockAverage, map_add, map_sum, map_pathHolonomyDeriv_one, Abelian.blockAverage]
  congr 1
  rw [loopIndex, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Γ' _ ↦ ?_
  rw [map_smul, map_pathHolonomyDeriv_one, loopWeight, smul_eq_mul]
  ring

end Linearised

/-! ### The flat quadratic form of the renormalization step -/

section Flat

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {κ : Type*} [Fintype κ]

/-- **The flat quadratic form of the small-field step is `N` copies of the abelian one**
(CMP 95 §1; [CA] 8.2, P1). On the torus `(ℤ/LN)^ι` blocked to `(ℤ/N)^ι`, let `τ` be a trace,
`φ` real coordinates orthonormal for it with a section `ψ` (`φ a (ψ c) = c a`). Among the
Lie-algebra-valued fields `Y` whose linearised block average at the trivial field has the
coordinates `B a`, the least value of the Hessian of the plaquette action at the trivial field
is `∑_a ⟨B a, 𝒜 (B a)⟩`, `𝒜` the abelian effective form (`Abelian.blockForm` of the curl, for any
ordering `o` of the directions). -/
theorem isLeast_hessian_plaquetteAction {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (φ : κ → A →ₗ[ℝ] ℝ)
    (hφ : ∀ F : selfAdjoint A, τ ((F : A) * (F : A)) = ∑ a, (φ a (F : A)) ^ 2)
    (ψ : (κ → ℝ) → selfAdjoint A) (hψ : ∀ c a, φ a (ψ c : A) = c a)
    (B : κ → LatticeLink (ι → ZMod N) ι → ℝ) :
    IsLeast ((fun Y ↦ deriv (deriv fun t : ℝ ↦
        plaquetteAction (Pi.single · 1) τ univ (twistField 1 (t • Y))) 0) ''
      {Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A | ∀ a c, φ a
        (linearisedBlockAverage (Pi.single · 1) 1 L (torusBlockCenter L N c.site) c.dir Y) =
          B a c})
      (∑ a, (Abelian.blockForm L N o (Abelian.curlMatrix ι (L * N)) *ᵥ B a) ⬝ᵥ
        (Abelian.blockForm L N o (Abelian.curlMatrix ι (L * N)) *ᵥ B a)) := by
  have hD := Abelian.curl_eq_zero_of_curlMatrix_mulVec_eq_zero (ι := ι) (M := L * N)
  have hD₂ := Abelian.curlMatrix_mulVec_gradient (ι := ι) (M := L * N)
  have hstep (a : κ) := Abelian.isLeast_blockForm_of_gradient (L := L) (N := N) ho ho' hD hD₂
    (B a)
  -- the Hessian in coordinates
  have hH (Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) :
      deriv (deriv fun t : ℝ ↦
        plaquetteAction (Pi.single · 1) τ univ (twistField 1 (t • Y))) 0 =
        ∑ a, (Abelian.curlMatrix ι (L * N) *ᵥ fun l ↦ φ a (Y l : A)) ⬝ᵥ
          (Abelian.curlMatrix ι (L * N) *ᵥ fun l ↦ φ a (Y l : A)) := by
    rw [deriv_deriv_plaquetteAction _ τ hτ, sum_trace_flatCurl_eq _ τ φ hφ]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Abelian.curlMatrix_mulVec, dotProduct]
    exact Finset.sum_congr rfl fun p _ ↦ sq _
  -- the constraint in coordinates
  have hQ (Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) (a : κ) :
      (fun c ↦ φ a (linearisedBlockAverage (Pi.single · 1) 1 L
        (torusBlockCenter L N c.site) c.dir Y)) =
        Abelian.torusBlockAverage L N (fun l ↦ φ a (Y l : A)) := by
    funext c
    rw [map_linearisedBlockAverage_one, Abelian.torusBlockAverage_apply]
  constructor
  · -- attained at the coordinatewise minimisers
    choose Aa hAa hval using fun a ↦ (hstep a).1
    refine ⟨fun l ↦ ψ fun a ↦ Aa a l, fun a c ↦ ?_, ?_⟩
    · have := congrFun (hQ (fun l ↦ ψ fun a ↦ Aa a l) a) c
      simp only [hψ] at this
      rw [this]
      exact congrFun (hAa a) c
    · dsimp only
      rw [hH]
      simp only [hψ]
      exact Finset.sum_congr rfl fun a _ ↦ hval a
  · rintro _ ⟨Y, hY, rfl⟩
    dsimp only
    rw [hH]
    refine Finset.sum_le_sum fun a _ ↦ (hstep a).2 ⟨_, ?_, rfl⟩
    change Abelian.torusBlockAverage L N (fun l ↦ φ a (Y l : A)) = B a
    rw [← hQ Y a]
    exact funext (hY a)

end Flat

/-! ### Unitary matrices -/

section Unitary

open scoped Matrix.Norms.L2Operator

variable (n : Type*) [Fintype n]

/-- `re tr` on `n × n` complex matrices, a trace (`reTrace_mul_comm`). -/
noncomputable def reTrace : Matrix n n ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (Complex.reLm.comp ((Matrix.traceLinearMap n ℂ ℂ).restrictScalars ℝ))

variable {n}

theorem reTrace_apply (F : Matrix n n ℂ) : reTrace n F = F.trace.re :=
  rfl

theorem reTrace_mul_comm (F G : Matrix n n ℂ) : reTrace n (F * G) = reTrace n (G * F) := by
  rw [reTrace_apply, reTrace_apply, Matrix.trace_mul_comm]

variable [LinearOrder n] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The flat quadratic form of the small-field step for `U(n)`** (CMP 95 §1; [CA] 8.2, P1). For
Wilson's action `∑_p re tr (1 - U_p)` of `U(n)`-valued fields on the torus `(ℤ/LN)^ι` blocked to
`(ℤ/N)^ι`, among the Lie-algebra-valued fields `Y` (Hermitian matrices) whose linearised block
average at the trivial field has the coordinates `B a` (`Matrix.hermitianCoord`), the least
value of the Hessian of the action at the trivial field is `∑_a ⟨B a, 𝒜 (B a)⟩`: `n²` copies of
the abelian effective form `𝒜` of `Abelian.blockForm`. -/
theorem isLeast_hessian_wilsonAction {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (B : n × n → LatticeLink (ι → ZMod N) ι → ℝ) :
    IsLeast ((fun Y ↦ deriv (deriv fun t : ℝ ↦
        plaquetteAction (Pi.single · 1) (reTrace n) univ (twistField 1 (t • Y))) 0) ''
      {Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint (Matrix n n ℂ) | ∀ a c,
        Matrix.hermitianCoord a (linearisedBlockAverage (Pi.single · 1) 1 L
          (torusBlockCenter L N c.site) c.dir Y) = B a c})
      (∑ a, (Abelian.blockForm L N o (Abelian.curlMatrix ι (L * N)) *ᵥ B a) ⬝ᵥ
        (Abelian.blockForm L N o (Abelian.curlMatrix ι (L * N)) *ᵥ B a)) :=
  isLeast_hessian_plaquetteAction ho ho' (reTrace n) reTrace_mul_comm
    (fun a ↦ Matrix.hermitianCoord a)
    (fun F ↦ by rw [reTrace_apply, Matrix.re_trace_mul_self_eq_sum_sq F.2.isHermitian])
    (fun c ↦ ⟨Matrix.hermitianOfCoord c, (Matrix.isHermitian_hermitianOfCoord c).isSelfAdjoint⟩)
    (fun c a ↦ Matrix.hermitianCoord_hermitianOfCoord c a) B

end Unitary

end LatticeGauge
