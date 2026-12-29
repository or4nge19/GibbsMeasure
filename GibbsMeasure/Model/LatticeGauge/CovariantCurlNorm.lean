/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurlNorm
public import GibbsMeasure.Model.LatticeGauge.LinearisedAverage
public import GibbsMeasure.Model.LatticeGauge.Abelian.BlockAverage

/-!
# The covariant curl-aware norm at a background field

At a background `W` with values in a group acting on the C⋆-algebra `A` by left multiplication
(the unitary group, the units `Aˣ`; `Ad` is Mathlib's conjugation action `ConjAct.smulOneHom`),
the **covariant curl** of a field `h` with values in `A` at a plaquette `p` is the linearised
plaquette holonomy
`h^W_{∂p}(h) = ∑_k ± Ad(W(∂p|_k)) h(l_k)` around the boundary of `p` (`covariantCurlC`, through the
covariant linearised transport `covPathSum`; for a Lie-algebra field `Y` it is
`pathHolonomyDeriv`, the right-trivialised derivative of the plaquette holonomy of `exp (i t Y) W`,
`covPathSum_coe`). **The covariant curl-aware scaling** `covariantCurlScaling e W sc hsc` has the
weights of W94's `curlScaling` and the covariant curl as derivative:

  `‖Z‖_{X, W} = max (sup_l ‖Z(l)‖ / sc(l)) (sup_p ‖h^W_{∂p}(Z)‖ / sc(p)²)`.

* `covariantCurlScaling_one`: **at the flat field it is W94's `curlScaling`**
  (`covariantCurlC_one`: `h^1_{∂p} = curlC`), and `oneIsometryEquiv` is the identity of the fields
  as a linear isometry of the two normed spaces, so that W94's statements in the curl-aware norm
  are the case `W = 1` of this family; `CovariantCurlNorm.norm_le_iff`.
* `covariantCurlC_gaugeTransform`, `norm_ofFun_covariantCurlScaling_gaugeTransform`: **gauge
  covariance**: `h^{u·W}_{∂p}(Ad(u) Z) = Ad(u(x_p)) h^W_{∂p}(Z)`, `Ad(u) Z (l) = u(x) Z(l) u(x)⋆` at
  the initial site `x` of `l` (`frameConjC`), so the norm at `u · W` of `Ad(u) Z` is the norm at
  `W` of `Z`.

The flat curl is not gauge covariant: at a background whose links are far from `1` the flat
curl of `Ad(u) Z` differs from `Ad(u) curl Z` by the differences of the frames. On a torus with
nonzero constant flux every gauge has links far from `1`
(`Abelian.exists_link_not_near_of_constant_flux`, in `CurvatureTowerMajorant`), which is why the
majorants at such backgrounds are stated in the covariant norm.
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### The covariant linearised transport -/

section Transport

variable [AddCommGroup X] (e : ι → X) {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]
  (W : LatticeLink X ι → Γ)

/-- The covariant generator of a step of a word: `h(l)` forward, `-Ad(W(l)⁻¹) h(l)` backward, for a
background in a group `Γ` acting on `A` by left multiplication (the unitary group, the units `Aˣ`),
`Ad` Mathlib's conjugation action (`ConjAct.smulOneHom`). -/
noncomputable def covStepGen (h : LatticeLink X ι → A) (x : X) (s : ι × Bool) : A :=
  if s.2 then h ⟨x, s.1⟩ else -(ConjAct.smulOneHom A (W ⟨x - e s.1, s.1⟩)⁻¹ • h ⟨x - e s.1, s.1⟩)

theorem covStepGen_unitary (W : LatticeLink X ι → unitary A) (h : LatticeLink X ι → A) (x : X)
    (s : ι × Bool) : covStepGen e W h x s =
      if s.2 then h ⟨x, s.1⟩ else -unitaryConj (W ⟨x - e s.1, s.1⟩)⁻¹ (h ⟨x - e s.1, s.1⟩) := by
  rw [covStepGen, smulOneHom_smul_eq_unitaryConj]

/-- **The covariant linearised transport** of an `A`-valued field along a word from `x`:
`∑_k Ad(W(w|_k)) g_k`, `g_k` the covariant generators of the steps. -/
noncomputable def covPathSum (h : LatticeLink X ι → A) : X → List (ι × Bool) → A
  | _, [] => 0
  | x, s :: w => covStepGen e W h x s +
      ConjAct.smulOneHom A (stepTransport e W x s) • covPathSum h (stepTarget e x s) w

@[simp]
theorem covPathSum_nil (h : LatticeLink X ι → A) (x : X) : covPathSum e W h x [] = 0 :=
  rfl

theorem covPathSum_cons_smul (h : LatticeLink X ι → A) (x : X) (s : ι × Bool)
    (w : List (ι × Bool)) :
    covPathSum e W h x (s :: w) = covStepGen e W h x s +
      ConjAct.smulOneHom A (stepTransport e W x s) • covPathSum e W h (stepTarget e x s) w :=
  rfl

theorem covPathSum_cons (W : LatticeLink X ι → unitary A) (h : LatticeLink X ι → A) (x : X)
    (s : ι × Bool) (w : List (ι × Bool)) :
    covPathSum e W h x (s :: w) = covStepGen e W h x s +
      unitaryConj (stepTransport e W x s) (covPathSum e W h (stepTarget e x s) w) := by
  rw [covPathSum_cons_smul, smulOneHom_smul_eq_unitaryConj]

/-- Covariant differences telescope along every lattice word, for an arbitrary field
in the original algebra. This is the complex-linear form of the gauge-direction identity. -/
theorem covPathSum_unitaryConj_sub (W : LatticeLink X ι → unitary A) (ω : X → A)
    (x : X) (w : List (ι × Bool)) :
    covPathSum e W (fun l ↦ unitaryConj (W l) (ω (l.target e)) - ω l.site) x w =
      unitaryConj (pathHolonomy e W x w) (ω (pathEnd e x w)) - ω x := by
  have hstep (y : X) (s : ι × Bool) :
      covStepGen e W (fun l ↦ unitaryConj (W l) (ω (l.target e)) - ω l.site) y s =
        unitaryConj (stepTransport e W y s) (ω (stepTarget e y s)) - ω y := by
    obtain ⟨μ, _ | _⟩ := s
    · simp only [covStepGen_unitary, Bool.false_eq_true, ↓reduceIte, LatticeLink.target,
        sub_add_cancel, stepTransport, stepTarget, map_sub, unitaryConj_inv_unitaryConj]
      abel
    · rfl
  induction w generalizing x with
  | nil => simp [unitaryConj_apply]
  | cons s w ih =>
    rw [covPathSum_cons, hstep, ih, map_sub, pathHolonomy_cons, pathEnd_cons,
      unitaryConj_mul_apply]
    abel

/-- For a Lie-algebra field the covariant linearised transport is `pathHolonomyDeriv`. -/
theorem covPathSum_coe (W : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A)
    (x : X) (w : List (ι × Bool)) :
    covPathSum e W (fun l ↦ (Y l : A)) x w = pathHolonomyDeriv W e Y x w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [covPathSum_cons, ih, covStepGen_unitary]
    rfl

theorem covPathSum_add (h h' : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)) :
    covPathSum e W (h + h') x w = covPathSum e W h x w + covPathSum e W h' x w := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [covPathSum_cons_smul, covPathSum_cons_smul, covPathSum_cons_smul, ih, smul_add]
    obtain ⟨μ, _ | _⟩ := s
    · simp only [covStepGen, Bool.false_eq_true, ↓reduceIte, Pi.add_apply, smul_add, neg_add]
      abel
    · simp only [covStepGen, ↓reduceIte, Pi.add_apply]
      abel

theorem covPathSum_smul (c : ℂ) (h : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)) :
    covPathSum e W (c • h) x w = c • covPathSum e W h x w := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [covPathSum_cons_smul, covPathSum_cons_smul, ih, smul_comm _ c, smul_add]
    congr 1
    obtain ⟨μ, _ | _⟩ := s
    · simp only [covStepGen, Bool.false_eq_true, ↓reduceIte, Pi.smul_apply, smul_comm _ c,
        smul_neg]
    · simp only [covStepGen, ↓reduceIte, Pi.smul_apply]

/-- **At the flat field the covariant transport is the flat one**: `-i` times the sum of the
step generators (`pathGens`). -/
theorem covPathSum_one (h : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)) :
    covPathSum e (1 : LatticeLink X ι → Γ) h x w = -(I • (pathGens e h x w).sum) := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    have h1 : stepTransport e (1 : LatticeLink X ι → Γ) x s = 1 := by
      obtain ⟨μ, _ | _⟩ := s <;> simp [stepTransport]
    rw [covPathSum_cons_smul, h1, map_one, one_smul, ih, pathGens_cons, List.sum_cons, smul_add,
      neg_add]
    congr 1
    obtain ⟨μ, _ | _⟩ := s
    · simp only [covStepGen, Bool.false_eq_true, ↓reduceIte, Pi.one_apply, inv_one, map_one,
        one_smul, stepGen, smul_neg, neg_neg, smul_smul, I_mul_I, neg_smul, one_smul]
    · simp only [covStepGen, ↓reduceIte, stepGen, smul_smul, I_mul_I, neg_smul, one_smul,
        neg_neg]

/-- The frame conjugation `Z(l) ↦ u(x) Z(l) u(x)⋆` at the initial site `x` of the link. -/
noncomputable def frameConjC (u : X → unitary A) :
    (LatticeLink X ι → A) →ₗ[ℂ] (LatticeLink X ι → A) where
  toFun h := fun l ↦ unitaryConj (u l.site) (h l)
  map_add' h h' := funext fun l ↦ by simp
  map_smul' c h := funext fun l ↦ by simp [unitaryConj_smul_complex]

omit [AddCommGroup X] in
@[simp]
theorem frameConjC_apply (u : X → unitary A) (h : LatticeLink X ι → A) (l : LatticeLink X ι) :
    frameConjC u h l = unitaryConj (u l.site) (h l) :=
  rfl

/-- **Gauge covariance of the covariant transport**:
`h^{u·W}_w(Ad(u) h) = Ad(u(x)) h^W_w(h)` along every word from `x`. -/
theorem covPathSum_gaugeTransform (W : LatticeLink X ι → unitary A) (u : X → unitary A)
    (h : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)) :
    covPathSum e (gaugeTransform LatticeLink.site (LatticeLink.target e) u W)
        (frameConjC u h) x w = unitaryConj (u x) (covPathSum e W h x w) := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    have ht (r : A) : unitaryConj (u x * stepTransport e W x s * (u (stepTarget e x s))⁻¹)
        (unitaryConj (u (stepTarget e x s)) r) =
          unitaryConj (u x) (unitaryConj (stepTransport e W x s) r) := by
      rw [← unitaryConj_mul_apply, inv_mul_cancel_right, unitaryConj_mul_apply]
    rw [covPathSum_cons, covPathSum_cons, ih, map_add, stepTransport_gaugeTransform, ht]
    congr 1
    obtain ⟨μ, _ | _⟩ := s
    · simp only [covStepGen_unitary, Bool.false_eq_true, ↓reduceIte, frameConjC_apply, map_neg,
        gaugeTransform_apply, LatticeLink.target_mk, sub_add_cancel, mul_inv_rev, inv_inv,
        ← unitaryConj_mul_apply]
      congr 2
      group
    · simp only [covStepGen_unitary, ↓reduceIte, frameConjC_apply]

end Transport

/-! ### The covariant curl and the covariant curl-aware scaling -/

section Curl

variable [AddCommGroup X] [LinearOrder ι] (e : ι → X) {Γ : Type*} [Group Γ] [MulAction Γ A]
  [IsScalarTower Γ A A] (W : LatticeLink X ι → Γ)

/-- **The covariant curl** at the background `W` (in a group `Γ` acting by left multiplication):
the linearised plaquette holonomy `h^W_{∂p}(h)` around the boundary of `p`, from its initial site
(`C_p`). It is not the covariant
exterior derivative `T_p` of (J9) (`covariantSquareCurl`, `CurlAdjointCurl.lean`): the two differ by
`(Ad_P - 1)` applied to the last two terms, `P` the plaquette transport, and agree at flat
plaquettes (`covariantCurlC_sub_covariantExtCurl`,
`covariantCurlC_eq_covariantExtCurl_of_plaquetteHolonomy_eq_one`); the bridge from the staple
linearisation to `D⋆ T` is (J10) (`norm_sum_covPathSum_stapleWord_sub_curlAdjointCurl_le`). -/
noncomputable def covariantCurlC (h : LatticeLink X ι → A) (p : LatticePlaquette X ι) : A :=
  covPathSum e W h p.site (plaquetteWord p)

/-- **At the flat field the covariant curl is the curl.** -/
@[simp]
theorem covariantCurlC_one (h : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    covariantCurlC e (1 : LatticeLink X ι → Γ) h p = curlC e h p := by
  rw [covariantCurlC, covPathSum_one, curlC_eq_pathGens]

/-- For a Lie-algebra field the covariant curl is the linearised plaquette holonomy
`pathHolonomyDeriv` (the right-trivialised derivative of the plaquette holonomy of
`exp (i t Y) W`, up to the factor `i`, `hasDerivAt_pathHolonomy_twistField`). -/
theorem covariantCurlC_coe (W : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) :
    covariantCurlC e W (fun l ↦ (Y l : A)) p = pathHolonomyDeriv W e Y p.site (plaquetteWord p) :=
  covPathSum_coe e W Y _ _

/-- **Gauge covariance of the covariant curl.** -/
theorem covariantCurlC_gaugeTransform (W : LatticeLink X ι → unitary A) (u : X → unitary A)
    (h : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    covariantCurlC e (gaugeTransform LatticeLink.site (LatticeLink.target e) u W)
        (frameConjC u h) p = unitaryConj (u p.site) (covariantCurlC e W h p) :=
  covPathSum_gaugeTransform e W u h _ _

/-- **The covariant curl as a `ℂ`-linear map** of fields with values in `A`. -/
noncomputable def covariantCurlLinear :
    (LatticeLink X ι → A) →ₗ[ℂ] (LatticePlaquette X ι → A) where
  toFun h := covariantCurlC e W h
  map_add' h h' := funext fun _ ↦ covPathSum_add e W h h' _ _
  map_smul' c h := funext fun _ ↦ covPathSum_smul e W c h _ _

@[simp]
theorem covariantCurlLinear_apply (h : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    covariantCurlLinear e W h p = covariantCurlC e W h p :=
  rfl

theorem covariantCurlLinear_one : covariantCurlLinear e (1 : LatticeLink X ι → Γ) =
    curlLinear (A := A) e := by
  ext h p
  simp

/-- **The covariant curl-aware scaling** at the background `W`: the weights of `curlScaling`
(`sc⁻¹` on the links, `sc⁻²` on the plaquettes) with the covariant curl as derivative. -/
noncomputable def covariantCurlScaling (sc : X → ℝ) (hsc : ∀ x, 0 < sc x) :
    ScaledSupData ℂ (LatticeLink X ι) (LatticePlaquette X ι) A :=
  { curlScaling (A := A) e sc hsc with der := covariantCurlLinear e W }

/-- **At the flat field the covariant curl-aware scaling is W94's `curlScaling`.** -/
@[simp]
theorem covariantCurlScaling_one (sc : X → ℝ) (hsc : ∀ x, 0 < sc x) :
    covariantCurlScaling e (1 : LatticeLink X ι → Γ) sc hsc = curlScaling (A := A) e sc hsc := by
  rw [covariantCurlScaling, covariantCurlLinear_one]
  rfl

/-- **The covariant norm at the flat field is W94's curl-aware norm**: the identity of the fields
is a linear isometry `ScaledSup (covariantCurlScaling e 1 sc) ≃ₗᵢ ScaledSup (curlScaling e sc)`,
through which W94's statements in the curl-aware norm are the case `W = 1`. -/
noncomputable def oneIsometryEquiv [Fintype X] [Fintype ι] (sc : X → ℝ) (hsc : ∀ x, 0 < sc x) :
    ScaledSup (covariantCurlScaling (A := A) e (1 : LatticeLink X ι → unitary A) sc hsc) ≃ₗᵢ[ℂ]
      ScaledSup (curlScaling (A := A) e sc hsc) :=
  ScaledSup.isometryEquivOfEq (covariantCurlScaling_one e sc hsc)

@[simp] theorem toFun_oneIsometryEquiv [Fintype X] [Fintype ι] (sc : X → ℝ)
    (hsc : ∀ x, 0 < sc x)
    (Z : ScaledSup (covariantCurlScaling (A := A) e (1 : LatticeLink X ι → unitary A) sc hsc)) :
    ScaledSup.toFun (oneIsometryEquiv e sc hsc Z) = ScaledSup.toFun Z :=
  rfl

namespace CovariantCurlNorm

variable [Fintype X] [Fintype ι] {e} {W} {sc : X → ℝ} {hsc : ∀ x, 0 < sc x}

/-- **The covariant curl-aware norm is at most `r`** iff `‖Z(l)‖ ≤ r sc(l)` on the links and
`‖h^W_{∂p}(Z)‖ ≤ r sc(p)²` on the plaquettes. -/
theorem norm_le_iff {Z : ScaledSup (covariantCurlScaling (A := A) e W sc hsc)} {r : ℝ}
    (hr : 0 ≤ r) :
    ‖Z‖ ≤ r ↔ (∀ l, ‖ScaledSup.toFun Z l‖ ≤ r * sc l.site) ∧
      ∀ p, ‖covariantCurlC e W (ScaledSup.toFun Z) p‖ ≤ r * sc p.site ^ 2 := by
  rw [ScaledSup.norm_le_iff hr]
  refine and_congr (forall_congr' fun l ↦ ?_) (forall_congr' fun p ↦ ?_)
  · have h := hsc l.site
    change (sc l.site)⁻¹ * _ ≤ r ↔ _
    rw [inv_mul_le_iff₀ h, mul_comm]
  · have h : 0 < sc p.site ^ 2 := by have := hsc p.site; positivity
    change ((sc p.site) ^ 2)⁻¹ * ‖covariantCurlC e W _ p‖ ≤ r ↔ _
    rw [inv_mul_le_iff₀ h, mul_comm]

end CovariantCurlNorm

variable [Fintype X] [Fintype ι]

/-- **The covariant norm is gauge invariant**: the norm at `u · W` of `Ad(u) Z` is the norm at
`W` of `Z`. -/
theorem norm_ofFun_covariantCurlScaling_gaugeTransform (W : LatticeLink X ι → unitary A)
    (u : X → unitary A) (sc : X → ℝ) (hsc : ∀ x, 0 < sc x) (h : LatticeLink X ι → A) :
    ‖ScaledSup.ofFun (covariantCurlScaling e
        (gaugeTransform LatticeLink.site (LatticeLink.target e) u W) sc hsc) (frameConjC u h)‖ =
      ‖ScaledSup.ofFun (covariantCurlScaling e W sc hsc) h‖ := by
  have key : ∀ r, 0 ≤ r →
      (‖ScaledSup.ofFun (covariantCurlScaling e
        (gaugeTransform LatticeLink.site (LatticeLink.target e) u W) sc hsc)
          (frameConjC u h)‖ ≤ r ↔ ‖ScaledSup.ofFun (covariantCurlScaling e W sc hsc) h‖ ≤ r) := by
    intro r hr
    rw [CovariantCurlNorm.norm_le_iff hr, CovariantCurlNorm.norm_le_iff hr]
    simp only [ScaledSup.toFun_ofFun, frameConjC_apply, norm_unitaryConj_apply,
      covariantCurlC_gaugeTransform]
  exact le_antisymm ((key _ (norm_nonneg _)).2 le_rfl) ((key _ (norm_nonneg _)).1 le_rfl)

end Curl

end LatticeGauge
