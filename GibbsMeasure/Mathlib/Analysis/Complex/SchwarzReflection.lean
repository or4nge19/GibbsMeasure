/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Schwarz reflection: functions intertwining an involution with complex conjugation

A function `f : Z → ℂ` is **Schwarz-symmetric** on `S` for a map `Θ : Z → Z` (`IsSchwarzOn`) if
`f (Θ z) = conj (f z)` whenever `z, Θ z ∈ S`. At a fixed point of `Θ` in `S` its value is real
(`IsSchwarzOn.im_eq_zero`). This is the real structure the effective actions of the
renormalisation group must carry so that `exp` of the complete exponent is a positive real
number at the real configurations with zero current (research note RS4 §1.3, (1.6)).

The class is closed under every operation from which the renormalisation step is built:
* real constants, sums, finite sums, negation, products, inverses, quotients, powers
  (`IsSchwarzOn.add`, `isSchwarzOn_sum`, `IsSchwarzOn.mul`, `IsSchwarzOn.inv`, …);
* multiplication by real cutoffs invariant under `Θ` (`IsSchwarzOn.ofReal_mul`);
* integration against a measure of a family Schwarz-symmetric in the exterior variable
  (`IsSchwarzOn.integral`): the constrained integrations of the step;
* absolutely convergent series and pointwise limits (`IsSchwarzOn.tsum`,
  `IsSchwarzOn.of_tendsto`): localisation expansions and locally uniform limits;
* the exponential, and the principal logarithm of a function with values in the slit plane
  (`IsSchwarzOn.exp`, `IsSchwarzOn.clog`): effective actions of normalised densities;
* composition with an equivariant map (`IsSchwarzOn.comp`): changes of variables;
* a uniquely determined solution of an equivariant equation is equivariant
  (`apply_eq_of_unique_solution`): the critical fields of the step.

Along a recursion whose every step preserves the class, every exponent is Schwarz-symmetric
and real at the fixed points (`IsSchwarzOn.of_recursion`).

**The Schwarz completion** `(f z + conj (f (Θ z))) / 2` (`schwarzCompletion`; research note
RS12 `notes_schwarz.md` (0.2)) makes any function Schwarz-symmetric for an involution `Θ`, is
its real part at the fixed points, leaves Schwarz-symmetric functions unchanged and keeps their
bounds with the same constants. An input which is not Schwarz-symmetric (an arbitrary analytic
extension) is completed rather than assumed symmetric.
-/

@[expose] public section

open Complex Filter Topology
open scoped ComplexConjugate

variable {Z W : Type*}

/-- **Schwarz reflection on `S` for `Θ`**: `f (Θ z) = conj (f z)` whenever `z ∈ S` and
`Θ z ∈ S`. -/
def IsSchwarzOn (Θ : Z → Z) (S : Set Z) (f : Z → ℂ) : Prop :=
  ∀ z ∈ S, Θ z ∈ S → f (Θ z) = conj (f z)

namespace IsSchwarzOn

variable {Θ : Z → Z} {S : Set Z} {f g : Z → ℂ}

/-- **A Schwarz-symmetric function is real at the fixed points of `Θ`.** -/
theorem im_eq_zero (hf : IsSchwarzOn Θ S f) {z : Z} (hz : z ∈ S) (hΘ : Θ z = z) :
    (f z).im = 0 := by
  have h := hf z hz (hΘ.symm ▸ hz)
  rw [hΘ] at h
  exact conj_eq_iff_im.1 h.symm

theorem mono {S' : Set Z} (hf : IsSchwarzOn Θ S f) (h : S' ⊆ S) : IsSchwarzOn Θ S' f :=
  fun z hz hΘz ↦ hf z (h hz) (h hΘz)

theorem congr (hf : IsSchwarzOn Θ S f) (h : ∀ z ∈ S, f z = g z) : IsSchwarzOn Θ S g :=
  fun z hz hΘz ↦ by rw [← h z hz, ← h _ hΘz, hf z hz hΘz]

theorem add (hf : IsSchwarzOn Θ S f) (hg : IsSchwarzOn Θ S g) :
    IsSchwarzOn Θ S (fun z ↦ f z + g z) := fun z hz hΘz ↦ by
  simp [hf z hz hΘz, hg z hz hΘz]

theorem neg (hf : IsSchwarzOn Θ S f) : IsSchwarzOn Θ S (fun z ↦ -f z) := fun z hz hΘz ↦ by
  simp [hf z hz hΘz]

theorem sub (hf : IsSchwarzOn Θ S f) (hg : IsSchwarzOn Θ S g) :
    IsSchwarzOn Θ S (fun z ↦ f z - g z) := fun z hz hΘz ↦ by
  simp [hf z hz hΘz, hg z hz hΘz]

theorem mul (hf : IsSchwarzOn Θ S f) (hg : IsSchwarzOn Θ S g) :
    IsSchwarzOn Θ S (fun z ↦ f z * g z) := fun z hz hΘz ↦ by
  simp [hf z hz hΘz, hg z hz hΘz]

theorem inv (hf : IsSchwarzOn Θ S f) : IsSchwarzOn Θ S (fun z ↦ (f z)⁻¹) := fun z hz hΘz ↦ by
  simp [hf z hz hΘz]

theorem div (hf : IsSchwarzOn Θ S f) (hg : IsSchwarzOn Θ S g) :
    IsSchwarzOn Θ S (fun z ↦ f z / g z) := fun z hz hΘz ↦ by
  simp [hf z hz hΘz, hg z hz hΘz]

theorem pow (hf : IsSchwarzOn Θ S f) (n : ℕ) : IsSchwarzOn Θ S (fun z ↦ f z ^ n) :=
  fun z hz hΘz ↦ by simp [hf z hz hΘz]

/-- **Multiplication by a real cutoff invariant under `Θ`**: the characteristic functions of the
decompositions of unity. -/
theorem ofReal_mul (hf : IsSchwarzOn Θ S f) {χ : Z → ℝ}
    (hχ : ∀ z ∈ S, Θ z ∈ S → χ (Θ z) = χ z) : IsSchwarzOn Θ S (fun z ↦ (χ z : ℂ) * f z) :=
  fun z hz hΘz ↦ by simp [hf z hz hΘz, hχ z hz hΘz]

/-- **The exponential of a Schwarz-symmetric function.** -/
theorem exp (hf : IsSchwarzOn Θ S f) : IsSchwarzOn Θ S (fun z ↦ Complex.exp (f z)) :=
  fun z hz hΘz ↦ by simp only; rw [hf z hz hΘz, ← exp_conj]

/-- **The principal logarithm** of a Schwarz-symmetric function with values in the slit plane
`ℂ ∖ (-∞, 0]`. -/
theorem clog (hf : IsSchwarzOn Θ S f) (hslit : ∀ z ∈ S, f z ∈ slitPlane) :
    IsSchwarzOn Θ S (fun z ↦ Complex.log (f z)) := fun z hz hΘz ↦ by
  simp only
  rw [hf z hz hΘz, log_conj _ (slitPlane_arg_ne_pi (hslit z hz))]

/-- **Composition with an equivariant map**: if `φ` intertwines `Θ` with `Θ'` and maps `S` into
`S'`, a Schwarz-symmetric function on `S'` pulls back to one on `S`. -/
theorem comp {Θ' : W → W} {S' : Set W} {F : W → ℂ} (hF : IsSchwarzOn Θ' S' F) {φ : Z → W}
    (hφ : ∀ z ∈ S, Θ z ∈ S → φ (Θ z) = Θ' (φ z)) (hS : ∀ z ∈ S, φ z ∈ S') :
    IsSchwarzOn Θ S (fun z ↦ F (φ z)) := fun z hz hΘz ↦ by
  have h := hF (φ z) (hS z hz) (hφ z hz hΘz ▸ hS _ hΘz)
  simp only
  rw [hφ z hz hΘz, h]

/-- **Constrained integration** (the operation `𝐓` and the integrals of the operation `𝐑`): if
`f (·, x)` is Schwarz-symmetric for every integration variable `x`, so is `∫ f (·, x) dμ(x)`. -/
theorem integral {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {F : Z → X → ℂ} (hF : ∀ x, IsSchwarzOn Θ S (fun z ↦ F z x)) :
    IsSchwarzOn Θ S (fun z ↦ ∫ x, F z x ∂μ) := fun z hz hΘz ↦ by
  simp only
  rw [← integral_conj]
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ hF x z hz hΘz)

/-- **Series of Schwarz-symmetric functions** (localisation expansions). -/
theorem tsum {I : Type*} {F : I → Z → ℂ} (hF : ∀ i, IsSchwarzOn Θ S (F i)) :
    IsSchwarzOn Θ S (fun z ↦ ∑' i, F i z) := fun z hz hΘz ↦ by
  simp only [hF _ z hz hΘz]
  exact (tsum_star (f := fun i ↦ F i z)).symm

/-- **Pointwise limits of Schwarz-symmetric functions** (locally uniform limits of the
recursion). -/
theorem of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → Z → ℂ}
    (hF : ∀ i, IsSchwarzOn Θ S (F i)) (hlim : ∀ z ∈ S, Tendsto (fun i ↦ F i z) l (𝓝 (f z))) :
    IsSchwarzOn Θ S f := fun z hz hΘz ↦ by
  have h1 := hlim _ hΘz
  have h2 : Tendsto (fun i ↦ F i (Θ z)) l (𝓝 (conj (f z))) := by
    have := ((continuous_conj.tendsto (f z)).comp (hlim z hz))
    exact this.congr fun i ↦ (hF i z hz hΘz).symm
  exact tendsto_nhds_unique h1 h2

/-- **Along a recursion preserving the class, every exponent is Schwarz-symmetric**: if the base
is, and every step maps Schwarz-symmetric functions to Schwarz-symmetric functions. -/
theorem of_recursion {E : ℕ → Z → ℂ} (h₀ : IsSchwarzOn Θ S (E 0))
    (hstep : ∀ k, IsSchwarzOn Θ S (E k) → IsSchwarzOn Θ S (E (k + 1))) (k : ℕ) :
    IsSchwarzOn Θ S (E k) := by
  induction k with
  | zero => exact h₀
  | succ k ih => exact hstep k ih

end IsSchwarzOn

theorem isSchwarzOn_const {Θ : Z → Z} {S : Set Z} (c : ℝ) :
    IsSchwarzOn Θ S (fun _ ↦ (c : ℂ)) := fun _ _ _ ↦ (conj_ofReal c).symm

theorem isSchwarzOn_sum {Θ : Z → Z} {S : Set Z} {I : Type*} (s : Finset I) {F : I → Z → ℂ}
    (hF : ∀ i ∈ s, IsSchwarzOn Θ S (F i)) : IsSchwarzOn Θ S (fun z ↦ ∑ i ∈ s, F i z) :=
  fun z hz hΘz ↦ by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i hi ↦ hF i hi z hz hΘz

/-- **Finite sums in the sense of `finsum`** of Schwarz-symmetric functions (no finiteness is
needed: conjugation is an additive equivalence). -/
theorem isSchwarzOn_finsum {Θ : Z → Z} {S : Set Z} {I : Sort*} {F : I → Z → ℂ}
    (hF : ∀ i, IsSchwarzOn Θ S (F i)) : IsSchwarzOn Θ S (fun z ↦ ∑ᶠ i, F i z) :=
  fun z hz hΘz ↦ by
    have h := (starAddEquiv (R := ℂ)).map_finsum (fun i ↦ F i z)
    simp only [starAddEquiv_apply] at h
    simp only [hF _ z hz hΘz, ← Complex.star_def, h]

/-- **A uniquely determined solution of an equivariant equation is equivariant** (the critical
fields of the step): if `φ z` is the only solution of `P z w`, and `Θ'` maps solutions at `z` to
solutions at `Θ z`, then `φ (Θ z) = Θ' (φ z)`. -/
theorem apply_eq_of_unique_solution {Θ : Z → Z} {Θ' : W → W} {P : Z → W → Prop} {φ : Z → W}
    (huniq : ∀ z w, P z w → w = φ z) (hφ : ∀ z, P z (φ z))
    (hP : ∀ z w, P z w → P (Θ z) (Θ' w)) (z : Z) : φ (Θ z) = Θ' (φ z) :=
  (huniq _ _ (hP z _ (hφ z))).symm

namespace IsSchwarzOn

variable {Θ : Z → Z} {S : Set Z}

/-- **The effective exponent of a constrained integration** (the operation `𝐓`): if `F (·, x)` is
Schwarz-symmetric for every `x` and `h` is a real weight not depending on the exterior datum,
`z ↦ log ∫ h(x) e^{F(z, x)} dμ(x)` is Schwarz-symmetric where the integral lies in the slit
plane. -/
theorem log_integral_mul_exp {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {F : Z → X → ℂ} (hF : ∀ x, IsSchwarzOn Θ S (fun z ↦ F z x)) (h : X → ℝ)
    (hslit : ∀ z ∈ S, ∫ x, (h x : ℂ) * Complex.exp (F z x) ∂μ ∈ slitPlane) :
    IsSchwarzOn Θ S (fun z ↦ Complex.log (∫ x, (h x : ℂ) * Complex.exp (F z x) ∂μ)) :=
  (IsSchwarzOn.integral μ fun x ↦ ((hF x).exp).ofReal_mul (χ := fun _ ↦ h x)
    fun _ _ _ ↦ rfl).clog hslit

/-- **The effective exponent of a normalised resampling** (the operation `𝐑`): the logarithm of
`∫ h e^{F(z, ·)} dμ / Z`, `Z` a real normalisation, is Schwarz-symmetric where the quotient lies
in the slit plane. -/
theorem log_integral_mul_exp_div {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    {F : Z → X → ℂ} (hF : ∀ x, IsSchwarzOn Θ S (fun z ↦ F z x)) (h : X → ℝ) (c : ℝ)
    (hslit : ∀ z ∈ S, (∫ x, (h x : ℂ) * Complex.exp (F z x) ∂μ) / c ∈ slitPlane) :
    IsSchwarzOn Θ S (fun z ↦ Complex.log ((∫ x, (h x : ℂ) * Complex.exp (F z x) ∂μ) / c)) :=
  ((IsSchwarzOn.integral μ fun x ↦ ((hF x).exp).ofReal_mul (χ := fun _ ↦ h x)
    fun _ _ _ ↦ rfl).div (isSchwarzOn_const c)).clog hslit

end IsSchwarzOn

/-! ### The Schwarz completion -/

/-- **The Schwarz completion** `(f z + conj (f (Θ z))) / 2` of a function (research note RS12
`notes_schwarz.md` (0.2)): for an involution `Θ` it is Schwarz-symmetric on every set
(`isSchwarzOn_schwarzCompletion`), it is the real part of `f` at the fixed points of `Θ`
(`schwarzCompletion_apply_of_apply_eq`), it does not change a Schwarz-symmetric function
(`IsSchwarzOn.schwarzCompletion_apply`), and it keeps every bound of `f`
(`norm_schwarzCompletion_le`, `norm_schwarzCompletion_sub_le`). It replaces an arbitrary analytic
extension, which need not be real at the fixed points, by one which is. -/
noncomputable def schwarzCompletion (Θ : Z → Z) (f : Z → ℂ) (z : Z) : ℂ :=
  (f z + conj (f (Θ z))) / 2

section Completion

variable {Θ : Z → Z} {f g : Z → ℂ}

/-- **The Schwarz completion is Schwarz-symmetric**, on every set. -/
theorem isSchwarzOn_schwarzCompletion (hΘ : Function.Involutive Θ) (S : Set Z) (f : Z → ℂ) :
    IsSchwarzOn Θ S (schwarzCompletion Θ f) := fun z _ _ ↦ by
  simp only [schwarzCompletion, hΘ z, map_div₀, map_add, conj_conj, map_ofNat]
  ring

/-- **At a fixed point of `Θ` the Schwarz completion is the real part.** -/
theorem schwarzCompletion_apply_of_apply_eq {z : Z} (hz : Θ z = z) :
    schwarzCompletion Θ f z = ((f z).re : ℂ) := by
  rw [schwarzCompletion, hz, add_conj]
  push_cast
  ring

/-- **The Schwarz completion does not change a Schwarz-symmetric function.** -/
theorem IsSchwarzOn.schwarzCompletion_apply {S : Set Z} (hf : IsSchwarzOn Θ S f) {z : Z}
    (hz : z ∈ S) (hΘz : Θ z ∈ S) : schwarzCompletion Θ f z = f z := by
  rw [schwarzCompletion, hf z hz hΘz, conj_conj]
  ring

theorem schwarzCompletion_congr {z w : Z} (h : f z = g w) (h' : f (Θ z) = g (Θ w)) :
    schwarzCompletion Θ f z = schwarzCompletion Θ g w := by
  rw [schwarzCompletion, schwarzCompletion, h, h']

/-- **The Schwarz completion keeps a bound** of `f` at `z` and `Θ z`, with the same constant. -/
theorem norm_schwarzCompletion_le {z : Z} {B : ℝ} (h₁ : ‖f z‖ ≤ B) (h₂ : ‖f (Θ z)‖ ≤ B) :
    ‖schwarzCompletion Θ f z‖ ≤ B := by
  have h : ‖f z + conj (f (Θ z))‖ ≤ ‖f z‖ + ‖f (Θ z)‖ :=
    (norm_add_le _ _).trans_eq (by rw [Complex.norm_conj])
  rw [schwarzCompletion, norm_div, Complex.norm_two]
  linarith

/-- **The Schwarz completion keeps difference bounds** (RS12 `notes_schwarz.md` (4.2)). -/
theorem norm_schwarzCompletion_sub_le (z w : Z) :
    ‖schwarzCompletion Θ f z - schwarzCompletion Θ f w‖ ≤
      (‖f z - f w‖ + ‖f (Θ z) - f (Θ w)‖) / 2 := by
  have h : schwarzCompletion Θ f z - schwarzCompletion Θ f w =
      ((f z - f w) + conj (f (Θ z) - f (Θ w))) / 2 := by
    simp only [schwarzCompletion, map_sub]
    ring
  rw [h, norm_div, Complex.norm_two]
  gcongr
  exact (norm_add_le _ _).trans_eq (by rw [Complex.norm_conj])

/-- **The Schwarz completion commutes with finite sums.** -/
theorem schwarzCompletion_finsum {I : Type*} [Finite I] (F : I → Z → ℂ) (z : Z) :
    schwarzCompletion Θ (fun z ↦ ∑ᶠ i, F i z) z = ∑ᶠ i, schwarzCompletion Θ (F i) z := by
  have := Fintype.ofFinite I
  simp only [schwarzCompletion, finsum_eq_sum_of_fintype, map_sum, ← Finset.sum_add_distrib,
    Finset.sum_div]

/-- **The Schwarz completion commutes with a guard** `∑ᶠ (_ : p)`. -/
theorem schwarzCompletion_finsum_prop (p : Prop) (F : Z → ℂ) (z : Z) :
    schwarzCompletion Θ (fun z ↦ ∑ᶠ (_ : p), F z) z = ∑ᶠ (_ : p), schwarzCompletion Θ F z := by
  by_cases hp : p <;> simp [schwarzCompletion, hp]

end Completion

/-- **At a fixed point, a finite sum of Schwarz completions is the real part of the sum.** -/
theorem finsum_schwarzCompletion_of_apply_eq {Θ : Z → Z} {I : Type*} [Finite I]
    (F : I → Z → ℂ) {z : Z} (hz : Θ z = z) :
    ∑ᶠ i, schwarzCompletion Θ (F i) z = ((∑ᶠ i, F i z).re : ℂ) := by
  rw [← schwarzCompletion_finsum, schwarzCompletion_apply_of_apply_eq hz]
