/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticSymbol
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.LatticeHeat
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Operators covariant under magnetic translations

Let `G` be an abelian group and `θ : G →+ G →+ ℝ` an alternating bi-additive form (the phase of
a constant magnetic field: `θ(x, y) = (q/2) f(x, y)` on `ℤ^ι` for a charge `q` and a constant
curvature `f`). An operator covariant under the magnetic translations has a kernel
`K(x, y) = e^{iθ(x,y)} k(x - y)` with a translation invariant *reduced kernel* `k`. Every finite
range covariant operator is a finite sum of the **magnetic monomials**

  `(mono θ v A c)(x) = e^{iθ(x, x - v)} A c(x - v)`

(reduced kernel `A` at `v`, `A` a matrix between the fibres).

* `mono_mono`: **the reduced kernel of a product is the twisted product**,
  `mono v A ∘ mono w B = mono (v + w) (e^{iθ(v,w)} A B)`.
* `pairing_mono_mono`: **the adjoint** of `mono v A` is `mono (-v) Aᴴ`:
  `⟪mono v A c, mono w B c⟫ = ⟪c, mono (w - v) (e^{iθ(-v, w)} Aᴴ B) c⟫` for the pairing
  `⟪c, d⟫ = ∑' x, c(x)ᴴ d(x)`.
* `pairing_sum_mono`: the pairing of two sums of monomials is a sum of monomials.
* `mono_zero`: the diagonal of `mono v A` is `A` at `v = 0`, independent of the site (the trace
  per cell is `tr A₀`).

On `G = ℤ^ι` the **symbol** of `mono v A` is `e^{-iκ·v} A` (`monoSymbol`), a function on the
Brillouin zone `[-π, π]^ι`.

* `integral_brillouinZone_monoSymbol`: **the trace per cell is the Brillouin-zone average of the
  traced symbol**, `(2π)^{-d} ∫ e^{-iκ·v} dκ = δ_{v,0}`.
* `star_monoSymbol`, `hasDerivAt_monoSymbol_phase`: **the truncated product of symbols is the
  Taylor expansion of the twisted product**: for the phase `θ = intPhase Θ`,
  `θ(v, w) = ∑ Θ_{ab} v_a w_b`, the coefficients `c₀, c₁, c₂` of
  `monoSymbol v A ⋆ monoSymbol w B` (`MagneticSymbol.star`) are the value, the first derivative
  and half the second derivative at `s = 0` of the symbol `e^{isθ(v,w)} e^{-iκ·(v+w)} A B` of
  `mono v A ∘ mono w B` for the phase `sθ` (`mono_mono`).

Searched: Mathlib at the pin (`ZMod.torusChar` is the finite torus; no magnetic translations,
twisted convolution or Harper/Hofstadter operators), open Mathlib PRs ("magnetic", "twisted
convolution": none). The carrier's torus Fourier (`Mathlib/Analysis/Fourier/FiniteAbelian/
Torus.lean`) concerns finite tori; on `ℤ^ι` the symbol lives on the continuous Brillouin zone.
-/

@[expose] public section

open Complex Finset MeasureTheory Set
open scoped Matrix ComplexConjugate

namespace MagneticKernel

variable {G : Type*} [AddCommGroup G] (θ : G →+ G →+ ℝ)

/-! ### The phase -/

/-- The magnetic phase `e^{iθ(x, y)}`. -/
noncomputable def phase (x y : G) : ℂ :=
  exp ((θ x y : ℂ) * I)

theorem phase_mul_phase (x y z w : G) :
    phase θ x y * phase θ z w = exp (((θ x y + θ z w : ℝ) : ℂ) * I) := by
  rw [phase, phase, ← Complex.exp_add]
  push_cast
  ring_nf

theorem conj_phase (x y : G) : conj (phase θ x y) = phase θ x (-y) := by
  rw [phase, phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_neg]
  push_cast
  ring_nf

theorem norm_phase (x y : G) : ‖phase θ x y‖ = 1 := by
  rw [phase, Complex.norm_exp_ofReal_mul_I]

theorem phase_eq_of_eq {x y z w : G} (h : θ x y = θ z w) : phase θ x y = phase θ z w := by
  rw [phase, phase, h]

/-! ### Magnetic monomials -/

variable {m m' m'' : Type*} [Fintype m] [Fintype m'] [Fintype m'']

/-- **The magnetic monomial** with reduced kernel `A` at `v`:
`(mono θ v A c)(x) = e^{iθ(x, x - v)} A c(x - v)`. -/
noncomputable def mono (v : G) (A : Matrix m m' ℂ) (c : G → m' → ℂ) (x : G) : m → ℂ :=
  phase θ x (x - v) • (A *ᵥ c (x - v))

variable {θ}

omit [Fintype m] in
/-- **The reduced kernel of a product is the twisted product**:
`mono v A ∘ mono w B = mono (v + w) (e^{iθ(v,w)} A B)`, for alternating `θ`. -/
theorem mono_mono (hθ : ∀ x, θ x x = 0) (v w : G) (A : Matrix m m' ℂ) (B : Matrix m' m'' ℂ)
    (c : G → m'' → ℂ) :
    mono θ v A (mono θ w B c) = mono θ (v + w) (phase θ v w • (A * B)) c := by
  funext x
  simp only [mono, Matrix.mulVec_smul, smul_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  rw [show x - v - w = x - (v + w) by abel]
  congr 1
  rw [phase_mul_phase, phase_mul_phase]
  congr 3
  have h₁ := hθ x
  have h₂ := hθ v
  simp only [map_sub, map_add, AddMonoidHom.sub_apply, h₁, h₂]
  have hs : θ v x = -θ x v := by
    have := hθ (x + v)
    simp only [map_add, AddMonoidHom.add_apply, h₁, h₂] at this
    linarith
  rw [hs]
  ring

/-- The pairing `⟪c, d⟫ = ∑' x, c(x)ᴴ d(x)` of fields. -/
noncomputable def pairing (c d : G → m → ℂ) : ℂ :=
  ∑' x, star (c x) ⬝ᵥ d x

/-- **The adjoint of a monomial**: `⟪mono v A c, mono w B d⟫ = ⟪c, mono (w - v) (e^{iθ(-v,w)}
Aᴴ B) d⟫`, for alternating `θ`. -/
theorem pairing_mono_mono (hθ : ∀ x, θ x x = 0) (v w : G) (A : Matrix m m' ℂ)
    (B : Matrix m m'' ℂ) (c : G → m' → ℂ) (d : G → m'' → ℂ) :
    pairing (mono θ v A c) (mono θ w B d) =
      pairing c (mono θ (w - v) (phase θ (-v) w • (Aᴴ * B)) d) := by
  unfold pairing
  rw [← (Equiv.addRight v).tsum_eq]
  refine tsum_congr fun y ↦ ?_
  simp only [Equiv.coe_addRight, mono, add_sub_cancel_right]
  rw [show y + v - w = y - (w - v) by abel]
  simp only [Matrix.star_mulVec, star_smul, smul_dotProduct, dotProduct_smul, smul_smul,
    Matrix.smul_mulVec]
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  congr 1
  rw [show star (phase θ (y + v) y) = conj (phase θ (y + v) y) from rfl, conj_phase,
    phase_mul_phase, phase_mul_phase]
  congr 3
  have h₁ := hθ y
  have h₂ := hθ v
  have hs : θ v y = -θ y v := by
    have := hθ (y + v)
    simp only [map_add, AddMonoidHom.add_apply, h₁, h₂] at this
    linarith
  simp only [map_sub, map_add, map_neg, AddMonoidHom.add_apply, AddMonoidHom.neg_apply, h₁, h₂,
    hs]
  ring

omit [Fintype m] in
/-- **The diagonal of a monomial**: at `v = 0` the kernel is `A` on the diagonal, at every
site; `mono 0 A c x = A c(x)`. -/
theorem mono_zero (hθ : ∀ x, θ x x = 0) (A : Matrix m m' ℂ) (c : G → m' → ℂ) (x : G) :
    mono θ 0 A c x = A *ᵥ c x := by
  simp [mono, phase, hθ]


/-! ### Finitely supported fields -/

section Support

omit [Fintype m] in
/-- A monomial maps finitely supported fields to finitely supported fields. -/
theorem finite_support_mono {c : G → m' → ℂ} (hc : (Function.support c).Finite) (v : G)
    (A : Matrix m m' ℂ) : (Function.support (mono θ v A c)).Finite := by
  refine (hc.image (· + v)).subset fun x hx ↦ ?_
  refine ⟨x - v, ?_, by simp⟩
  intro h
  apply hx
  simp only [mono, h, Matrix.mulVec_zero, smul_zero]

omit [AddCommGroup G] in
/-- The terms of a pairing of finitely supported fields are summable. -/
theorem summable_dotProduct {c d : G → m → ℂ} (hc : (Function.support c).Finite) :
    Summable fun x ↦ star (c x) ⬝ᵥ d x := by
  refine summable_of_hasFiniteSupport (hc.subset fun x hx ↦ ?_)
  intro h
  apply hx
  simp [h]

omit [AddCommGroup G] in
/-- The pairing is additive in the second argument. -/
theorem pairing_add {c d d' : G → m → ℂ} (hc : (Function.support c).Finite) :
    pairing c (d + d') = pairing c d + pairing c d' := by
  unfold pairing
  rw [← (summable_dotProduct hc).tsum_add (summable_dotProduct hc)]
  exact tsum_congr fun x ↦ by simp [dotProduct_add]

omit [AddCommGroup G] in
theorem pairing_smul {c d : G → m → ℂ} (z : ℂ) :
    pairing c (z • d) = z * pairing c d := by
  unfold pairing
  rw [← tsum_mul_left]
  exact tsum_congr fun x ↦ by simp [dotProduct_smul]

omit [AddCommGroup G] in
theorem pairing_sum {c : G → m → ℂ} (hc : (Function.support c).Finite) {β : Type*}
    (s : Finset β) (d : β → G → m → ℂ) :
    pairing c (∑ i ∈ s, d i) = ∑ i ∈ s, pairing c (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [pairing]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, pairing_add hc, ih]

omit [Fintype m] in
/-- `mono` is additive in the matrix. -/
theorem mono_add (v : G) (A B : Matrix m m' ℂ) (c : G → m' → ℂ) :
    mono θ v (A + B) c = mono θ v A c + mono θ v B c := by
  funext x
  simp [mono, Matrix.add_mulVec, smul_add]

omit [Fintype m] in
theorem mono_smul (v : G) (z : ℂ) (A : Matrix m m' ℂ) (c : G → m' → ℂ) :
    mono θ v (z • A) c = z • mono θ v A c := by
  funext x
  simp only [mono, Matrix.smul_mulVec, Pi.smul_apply, smul_comm z]

omit [AddCommGroup G] in
/-- The pairing is additive in the first argument. -/
theorem pairing_sum_left {β : Type*} (s : Finset β) {d : β → G → m → ℂ}
    (hd : ∀ i ∈ s, (Function.support (d i)).Finite) (c : G → m → ℂ) :
    pairing (∑ i ∈ s, d i) c = ∑ i ∈ s, pairing (d i) c := by
  unfold pairing
  rw [← Summable.tsum_finsetSum fun i hi ↦ summable_dotProduct (hd i hi)]
  refine tsum_congr fun x ↦ ?_
  rw [Finset.sum_apply, star_sum, sum_dotProduct]

/-- **The pairing of two sums of monomials** of a finitely supported field:
`⟪∑_a mono v_a A_a c, ∑_b mono v_b A_b c⟫ = ∑_{a,b} ⟪c, mono (v_b - v_a)
(e^{iθ(-v_a, v_b)} A_aᴴ A_b) c⟫`, for alternating `θ`. -/
theorem pairing_sum_mono (hθ : ∀ x, θ x x = 0) {β : Type*} (s : Finset β) (v : β → G)
    (A : β → Matrix m m' ℂ) {c : G → m' → ℂ} (hc : (Function.support c).Finite) :
    pairing (∑ a ∈ s, mono θ (v a) (A a) c) (∑ b ∈ s, mono θ (v b) (A b) c) =
      ∑ a ∈ s, ∑ b ∈ s,
        pairing c (mono θ (v b - v a) (phase θ (-v a) (v b) • ((A a)ᴴ * A b)) c) := by
  rw [pairing_sum_left s fun a _ ↦ finite_support_mono hc (v a) (A a)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [pairing_sum (finite_support_mono hc (v a) (A a))]
  exact Finset.sum_congr rfl fun b _ ↦ pairing_mono_mono hθ _ _ _ _ _ _

end Support

/-! ### Symbols on `ℤ^ι` -/

section Symbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The pairing `κ·v` of a momentum with a lattice vector. -/
def dotInt (κ : ι → ℝ) (v : ι → ℤ) : ℝ :=
  ∑ μ, κ μ * v μ

/-- **The symbol of a magnetic monomial**: `e^{-iκ·v} A`. -/
noncomputable def monoSymbol (v : ι → ℤ) (A : Matrix m m' ℂ) (κ : ι → ℝ) : Matrix m m' ℂ :=
  exp (-(dotInt κ v : ℂ) * I) • A

/-- `∫_{-π}^{π} e^{-inx} dx = 2π δ_{n,0}`. -/
theorem integral_Icc_exp_neg_int_mul_I (n : ℤ) :
    ∫ x in Icc (-Real.pi) Real.pi, exp (-((x * n : ℝ) : ℂ) * I) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos])]
  split_ifs with hn
  · subst hn
    simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, neg_zero, zero_mul,
      Complex.exp_zero, intervalIntegral.integral_const]
    rw [Complex.real_smul]
    push_cast
    ring
  · have hc : (-(n : ℂ) * I) ≠ 0 := by
      simp [hn, Complex.I_ne_zero]
    have h := integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hc
    have heq : (fun x : ℝ ↦ exp (-((x * n : ℝ) : ℂ) * I)) =
        fun x : ℝ ↦ exp (-(n : ℂ) * I * x) := by
      funext x
      push_cast
      ring_nf
    rw [heq, h]
    have h₁ : exp (-(n : ℂ) * I * (Real.pi : ℂ)) = exp (-(n : ℂ) * I * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-n, ?_⟩
      push_cast
      ring
    rw [h₁, sub_self, zero_div]

omit [DecidableEq ι] in
/-- **The characters of `ℤ^ι` are orthogonal on the Brillouin zone**:
`∫_{[-π,π]^ι} e^{-iκ·v} dκ = (2π)^d δ_{v,0}`. -/
theorem integral_brillouinZone_exp_neg_dotInt (v : ι → ℤ) :
    ∫ κ in brillouinZone ι, exp (-(dotInt κ v : ℂ) * I) =
      if v = 0 then (2 * Real.pi : ℂ) ^ Fintype.card ι else 0 := by
  have hprod (κ : ι → ℝ) : exp (-(dotInt κ v : ℂ) * I) =
      ∏ μ, exp (-((κ μ * v μ : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_sum]
    congr 1
    simp only [dotInt]
    push_cast
    simp only [Finset.sum_mul, neg_mul, Finset.sum_neg_distrib]
  simp_rw [hprod]
  rw [brillouinZone, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun μ x ↦ exp (-((x * v μ : ℝ) : ℂ) * I))]
  simp only [integral_Icc_exp_neg_int_mul_I]
  split_ifs with hv
  · subst hv
    simp
  · obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hv
    have hμ' : v μ ≠ 0 := by simpa using hμ
    exact Finset.prod_eq_zero (Finset.mem_univ μ) (by simp [hμ'])

omit [DecidableEq ι] in
/-- **The trace per cell is the Brillouin-zone average of the symbol**:
`(2π)^{-d} ∫ tr (e^{-iκ·v} A) dκ = tr A` at `v = 0` and `0` otherwise, the diagonal value of the
monomial (`mono_zero`). -/
theorem integral_brillouinZone_monoSymbol (v : ι → ℤ) (A : Matrix m m ℂ) :
    ((2 * Real.pi : ℂ) ^ Fintype.card ι)⁻¹ * ∫ κ in brillouinZone ι, (monoSymbol v A κ).trace =
      if v = 0 then A.trace else 0 := by
  simp only [monoSymbol, Matrix.trace_smul, smul_eq_mul]
  rw [integral_mul_const, integral_brillouinZone_exp_neg_dotInt]
  split_ifs
  · have : (2 * Real.pi : ℂ) ^ Fintype.card ι ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
    field_simp
  · simp

omit [Fintype m] [Fintype m'] in
/-- The symbol of a monomial is `2π`-periodic in each coordinate. -/
theorem monoSymbol_add_single_two_pi (v : ι → ℤ) (A : Matrix m m' ℂ) (a : ι)
    (κ : ι → ℝ) :
    monoSymbol v A (κ + Pi.single a (2 * Real.pi)) = monoSymbol v A κ := by
  have hd : dotInt (κ + Pi.single a (2 * Real.pi)) v = dotInt κ v + 2 * Real.pi * v a := by
    simp only [dotInt, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [monoSymbol, monoSymbol, hd]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-v a, by push_cast; ring⟩

end Symbol

/-! ### The truncated product as the Taylor expansion of the twisted product -/

section IntPhase

variable {ι : Type*} [Fintype ι]

/-- The bi-additive phase `θ(v, w) = ∑_{ab} Θ_{ab} v_a w_b` on `ℤ^ι`. -/
def intPhase (Θ : ι → ι → ℝ) : (ι → ℤ) →+ (ι → ℤ) →+ ℝ :=
  AddMonoidHom.mk' (fun v ↦ AddMonoidHom.mk' (fun w ↦ ∑ a, ∑ b, Θ a b * v a * w b)
    (fun w w' ↦ by simp [mul_add, Finset.sum_add_distrib]))
    (fun v v' ↦ by ext w; simp [add_mul, mul_add, Finset.sum_add_distrib])

theorem intPhase_apply (Θ : ι → ι → ℝ) (v w : ι → ℤ) :
    intPhase Θ v w = ∑ a, ∑ b, Θ a b * v a * w b :=
  rfl

/-- For antisymmetric `Θ` the phase is alternating. -/
theorem intPhase_self (Θ : ι → ι → ℝ) (hΘ : ∀ a b, Θ b a = -Θ a b) (v : ι → ℤ) :
    intPhase Θ v v = 0 := by
  have := MagneticSymbol.sum_antisymm_mul_mul hΘ (fun a ↦ (v a : ℝ))
  rw [intPhase_apply, ← this]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

end IntPhase

section Star

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq m]
open scoped Matrix.Norms.L2Operator

theorem hasLineDerivAt_monoSymbol (v : ι → ℤ) (A : Matrix m m ℂ) (κ : ι → ℝ) (a : ι) :
    HasLineDerivAt ℝ (monoSymbol v A) ((-(v a : ℂ) * I) • monoSymbol v A κ) κ (Pi.single a 1) := by
  unfold HasLineDerivAt monoSymbol
  have hd (t : ℝ) : dotInt (κ + t • (Pi.single a 1 : ι → ℝ)) v = dotInt κ v + t * v a := by
    simp only [dotInt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  simp_rw [hd]
  have h₁ : HasDerivAt (fun t : ℝ ↦ -((dotInt κ v + t * v a : ℝ) : ℂ) * I) (-(v a : ℂ) * I) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).mul_const (v a : ℝ)).const_add
      (dotInt κ v)).ofReal_comp.neg.mul_const I)
    simpa using this
  have h₂ := (h₁.cexp).smul_const A
  refine h₂.congr_deriv ?_
  simp only [zero_mul, add_zero, smul_smul]
  ring_nf

theorem pderiv_monoSymbol (v : ι → ℤ) (A : Matrix m m ℂ) (a : ι) :
    MagneticSymbol.pderiv a (monoSymbol v A) = fun κ ↦ (-(v a : ℂ) * I) • monoSymbol v A κ := by
  funext κ
  exact MagneticSymbol.pderiv_eq (hasLineDerivAt_monoSymbol v A κ a)

theorem pderiv_pderiv_monoSymbol (v : ι → ℤ) (A : Matrix m m ℂ) (a c : ι) (κ : ι → ℝ) :
    MagneticSymbol.pderiv c (MagneticSymbol.pderiv a (monoSymbol v A)) κ =
      ((-(v a : ℂ) * I) * (-(v c : ℂ) * I)) • monoSymbol v A κ := by
  rw [pderiv_monoSymbol]
  refine MagneticSymbol.pderiv_eq ?_
  have := (hasLineDerivAt_monoSymbol v A κ c).const_smul (-(v a : ℂ) * I)
  rw [smul_smul] at this
  exact this

omit [DecidableEq ι] [DecidableEq m] in
theorem monoSymbol_mul (v w : ι → ℤ) (A B : Matrix m m ℂ) (κ : ι → ℝ) :
    monoSymbol v A κ * monoSymbol w B κ = monoSymbol (v + w) (A * B) κ := by
  simp only [monoSymbol, smul_mul_smul_comm, ← Complex.exp_add, dotInt, Pi.add_apply,
    Int.cast_add, mul_add, Finset.sum_add_distrib]
  push_cast
  ring_nf

/-- **The truncated product of two monomial symbols**:
`monoSymbol v A ⋆ monoSymbol w B = (1 + iθ(v,w) - θ(v,w)²/2) monoSymbol (v + w) (A B)`. -/
theorem star_monoSymbol (Θ : ι → ι → ℝ) (v w : ι → ℤ) (A B : Matrix m m ℂ) :
    MagneticSymbol.star Θ ⟨monoSymbol v A, fun _ ↦ 0, fun _ ↦ 0⟩
        ⟨monoSymbol w B, fun _ ↦ 0, fun _ ↦ 0⟩ =
      ⟨monoSymbol (v + w) (A * B),
        fun κ ↦ (I * (intPhase Θ v w : ℂ)) • monoSymbol (v + w) (A * B) κ,
        fun κ ↦ (-(intPhase Θ v w : ℂ) ^ 2 / 2) • monoSymbol (v + w) (A * B) κ⟩ := by
  have h0 (a : ι) : MagneticSymbol.pderiv a (fun _ : ι → ℝ ↦ (0 : Matrix m m ℂ)) = 0 := by
    funext κ
    exact MagneticSymbol.pderiv_eq (hasDerivAt_const _ _)
  refine MagneticSymbol.Jet.ext ?_ ?_ ?_ <;> funext κ
  · exact monoSymbol_mul v w A B κ
  · simp only [MagneticSymbol.star, mul_zero, zero_mul, add_zero, pderiv_monoSymbol,
      smul_mul_smul_comm, monoSymbol_mul, smul_smul, ← Finset.sum_smul, intPhase_apply]
    rw [zero_sub, ← neg_smul]
    congr 1
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    linear_combination (-(Θ a b : ℂ) * v a * w b * I) * I_sq
  · simp only [MagneticSymbol.star, mul_zero, zero_mul, add_zero, h0, Pi.zero_apply,
      pderiv_pderiv_monoSymbol, smul_mul_smul_comm, monoSymbol_mul, smul_smul,
      ← Finset.sum_smul, mul_zero, smul_zero, Finset.sum_const_zero, sub_zero, intPhase_apply]
    rw [zero_sub, ← neg_smul]
    congr 1
    push_cast
    have hsq : (∑ a, ∑ b, (Θ a b : ℂ) * (v a : ℂ) * (w b : ℂ)) ^ 2 =
        ∑ a, ∑ b, ∑ c, ∑ d, (Θ a b : ℂ) * (Θ c d : ℂ) * (v a * v c * (w b * w d)) := by
      rw [sq, Finset.sum_mul_sum]
      simp only [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
        Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hsq]
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl
      fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    ring_nf
    simp only [I_pow_four]
    ring

omit [DecidableEq ι] [DecidableEq m] in
/-- **The twisted product of two monomials for the phase `sθ`, at `s = 0`**: the symbol of
`mono v A ∘ mono w B = mono (v + w) (e^{isθ(v,w)} A B)` (`mono_mono`) has, as a function of `s`,
value `c₀`, first derivative `c₁` and second derivative `2 c₂` at `s = 0`, with `c₀, c₁, c₂` the
coefficients of the truncated product (`star_monoSymbol`). -/
theorem hasDerivAt_monoSymbol_phase (Θ : ι → ι → ℝ) (v w : ι → ℤ) (A B : Matrix m m ℂ)
    (κ : ι → ℝ) :
    HasDerivAt (fun s : ℝ ↦ monoSymbol (v + w) (phase (s • intPhase Θ) v w • (A * B)) κ)
        ((I * (intPhase Θ v w : ℂ)) • monoSymbol (v + w) (A * B) κ) 0 ∧
      HasDerivAt (fun s : ℝ ↦ (I * (intPhase Θ v w : ℂ)) •
          monoSymbol (v + w) (phase (s • intPhase Θ) v w • (A * B)) κ)
        ((2 * (-(intPhase Θ v w : ℂ) ^ 2 / 2)) • monoSymbol (v + w) (A * B) κ) 0 := by
  classical
  have hfun (s : ℝ) : monoSymbol (v + w) (phase (s • intPhase Θ) v w • (A * B)) κ =
      exp ((s : ℂ) * ((intPhase Θ v w : ℂ) * I)) • monoSymbol (v + w) (A * B) κ := by
    simp only [monoSymbol, phase, AddMonoidHom.smul_apply, smul_eq_mul, smul_smul]
    congr 1
    push_cast
    ring_nf
  have hexp (z : ℂ) : HasDerivAt (fun s : ℝ ↦ exp ((s : ℂ) * z)) z 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const z).cexp
    simpa using this
  simp_rw [hfun]
  refine ⟨((hexp ((intPhase Θ v w : ℂ) * I)).smul_const
    (monoSymbol (v + w) (A * B) κ)).congr_deriv (by rw [mul_comm]), ?_⟩
  have := (((hexp ((intPhase Θ v w : ℂ) * I)).smul_const
    (monoSymbol (v + w) (A * B) κ)).const_smul (I * (intPhase Θ v w : ℂ)))
  refine this.congr_deriv ?_
  rw [smul_smul]
  congr 1
  ring_nf
  simp only [I_sq]
  ring

end Star

end MagneticKernel
