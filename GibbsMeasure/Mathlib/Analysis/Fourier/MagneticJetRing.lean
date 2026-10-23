/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticRegulator
public import GibbsMeasure.Mathlib.Algebra.Star.ConditionalCovariance
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The truncated ring of magnetic symbols

The smooth `2π`-periodic jets of symbols (`MagneticSymbol.Jet`) form a ring under the truncated
magnetic product `⋆` of a phase `θ` (`MagneticSymbol.star`), `MagneticSymbol.TruncatedRing`. For
antisymmetric `θ` the pointwise involution makes it a `StarRing`, and for matrix symbols the trace
per cell of the coefficient of degree two is a cyclic additive map. This ring models the ring
`𝔄_f` of [CA] Definition (truncated product) in Fourier form, specialised along the line
`ε ↦ ε θ` (degree in `ε` for degree in `f`, `θ = (q/2) f`), and puts it under the abstract
conditional-covariance calculus of `GibbsMeasure/Mathlib/Algebra/Star/ConditionalCovariance.lean`
(trace uniqueness, the Gaussian tower, the regulated propagator, the bare-trace split).

* `Jet.instAddCommGroup`, `Jet.instStar`, `Jet.instStarAddMonoid`: jets are coefficientwise an
  additive group with involution; the addition is the one of `MagneticRegulator`.
* `star_add`, `add_star`, `star_zero`, `zero_star`, `star_neg`, `neg_star`: `⋆` is biadditive on
  smooth jets.
* `pderiv_star`, `Jet.star_star_rev`: **the involution reverses the truncated product**,
  `(t ⋆ s)† = s† ⋆ t†`, for antisymmetric `θ` and a normed `*`-algebra of values.
* `TruncatedRing`, with `Ring` and, for antisymmetric `θ`, `StarRing` instances; `coe_mul`:
  `↑(x * y) = ↑x ⋆ ↑y`.
* `TruncatedRing.cellTrace`, `cellTrace_mul`, `cellTrace_mul_comm`: the trace per cell
  `Tr_□ (·)₂ : 𝔄_f →+ ℂ`, with `Tr_□ (x ⋆ y)₂ = Tr_□ (x y)₂ = Tr_□ (y ⋆ x)₂`.
* `IsConditionalCovariance.cellTrace_mul_eq`: [CA] Lemma (trace-unique) in `𝔄_f`.

## Implementation notes

The phase stays an unbundled `θ : ι → ι → ℝ`, the argument of `MagneticSymbol.star` and of every
lemma about it. The ring axioms hold for every `θ`; only `star_mul` needs antisymmetry, which the
`StarRing` instance takes as `[Fact (∀ a b, θ b a = -θ a b)]`.

Not in this file: the passage between the tame operators of [CA] and smooth periodic symbols, and
the scaling of the Brillouin zone `[-π/η, π/η]^4` to `[-π, π]^ι`.

## References

* [CA] *Theorem 0: complete account*, §10.6, Definition (truncated product) and Lemma
  (trace-unique).
-/

@[expose] public section

open Complex Finset
open scoped ContDiff

namespace MagneticSymbol

/-! ### The additive group of jets and its involution -/

namespace Jet

section Instances

variable {ι A : Type*}

instance [Zero A] : Zero (Jet ι A) :=
  ⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩⟩

instance [Neg A] : Neg (Jet ι A) :=
  ⟨fun t ↦ ⟨fun κ ↦ -t.c₀ κ, fun κ ↦ -t.c₁ κ, fun κ ↦ -t.c₂ κ⟩⟩

instance {M : Type*} [SMul M A] : SMul M (Jet ι A) :=
  ⟨fun m t ↦ ⟨fun κ ↦ m • t.c₀ κ, fun κ ↦ m • t.c₁ κ, fun κ ↦ m • t.c₂ κ⟩⟩

/-- The involution of jets, coefficientwise: `t† = t₀† + t₁† + t₂†`. -/
instance [Star A] : Star (Jet ι A) :=
  ⟨fun t ↦ ⟨fun κ ↦ Star.star (t.c₀ κ), fun κ ↦ Star.star (t.c₁ κ), fun κ ↦ Star.star (t.c₂ κ)⟩⟩

@[simp] theorem zero_c₀ [Zero A] (κ : ι → ℝ) : (0 : Jet ι A).c₀ κ = 0 := rfl
@[simp] theorem zero_c₁ [Zero A] (κ : ι → ℝ) : (0 : Jet ι A).c₁ κ = 0 := rfl
@[simp] theorem zero_c₂ [Zero A] (κ : ι → ℝ) : (0 : Jet ι A).c₂ κ = 0 := rfl
@[simp] theorem neg_c₀ [Neg A] (t : Jet ι A) (κ : ι → ℝ) : (-t).c₀ κ = -t.c₀ κ := rfl
@[simp] theorem neg_c₁ [Neg A] (t : Jet ι A) (κ : ι → ℝ) : (-t).c₁ κ = -t.c₁ κ := rfl
@[simp] theorem neg_c₂ [Neg A] (t : Jet ι A) (κ : ι → ℝ) : (-t).c₂ κ = -t.c₂ κ := rfl

@[simp] theorem smul_c₀ {M : Type*} [SMul M A] (m : M) (t : Jet ι A) (κ : ι → ℝ) :
    (m • t).c₀ κ = m • t.c₀ κ := rfl
@[simp] theorem smul_c₁ {M : Type*} [SMul M A] (m : M) (t : Jet ι A) (κ : ι → ℝ) :
    (m • t).c₁ κ = m • t.c₁ κ := rfl
@[simp] theorem smul_c₂ {M : Type*} [SMul M A] (m : M) (t : Jet ι A) (κ : ι → ℝ) :
    (m • t).c₂ κ = m • t.c₂ κ := rfl

@[simp] theorem star_c₀ [Star A] (t : Jet ι A) (κ : ι → ℝ) :
    (Star.star t).c₀ κ = Star.star (t.c₀ κ) := rfl
@[simp] theorem star_c₁ [Star A] (t : Jet ι A) (κ : ι → ℝ) :
    (Star.star t).c₁ κ = Star.star (t.c₁ κ) := rfl
@[simp] theorem star_c₂ [Star A] (t : Jet ι A) (κ : ι → ℝ) :
    (Star.star t).c₂ κ = Star.star (t.c₂ κ) := rfl

/-- The coefficients of a jet determine it. -/
theorem coeffs_injective :
    Function.Injective fun t : Jet ι A ↦ (t.c₀, t.c₁, t.c₂) := fun t s h ↦ by
  simp only [Prod.mk.injEq] at h
  exact Jet.ext h.1 h.2.1 h.2.2

/-- Jets form an additive group, coefficientwise; the addition and subtraction are those of
`MagneticRegulator`. -/
instance [AddCommGroup A] : AddCommGroup (Jet ι A) :=
  coeffs_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance [InvolutiveStar A] : InvolutiveStar (Jet ι A) where
  star_involutive t := Jet.ext (funext fun κ ↦ star_star (t.c₀ κ))
    (funext fun κ ↦ star_star (t.c₁ κ)) (funext fun κ ↦ star_star (t.c₂ κ))

instance [AddCommGroup A] [StarAddMonoid A] : StarAddMonoid (Jet ι A) where
  star_add t s := Jet.ext (funext fun κ ↦ StarAddMonoid.star_add (t.c₀ κ) (s.c₀ κ))
    (funext fun κ ↦ StarAddMonoid.star_add (t.c₁ κ) (s.c₁ κ))
    (funext fun κ ↦ StarAddMonoid.star_add (t.c₂ κ) (s.c₂ κ))

end Instances

section Closure

variable {ι A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

section Smooth

variable [Fintype ι]

theorem smooth_zero : (0 : Jet ι A).Smooth :=
  ⟨contDiff_const, contDiff_const, contDiff_const⟩

theorem Smooth.neg {t : Jet ι A} (ht : t.Smooth) : (-t).Smooth :=
  ⟨ht.1.neg, ht.2.1.neg, ht.2.2.neg⟩

theorem Smooth.smul {R : Type*} [Semiring R] [Module R A] [SMulCommClass ℝ R A]
    [ContinuousConstSMul R A] (c : R) {t : Jet ι A} (ht : t.Smooth) : (c • t).Smooth :=
  ⟨ht.1.const_smul c, ht.2.1.const_smul c, ht.2.2.const_smul c⟩

/-- A jet is smooth if and only if its involution is. -/
theorem smooth_star_iff [StarRing A] [StarModule ℂ A] [ContinuousStar A] {t : Jet ι A} :
    (Star.star t).Smooth ↔ t.Smooth := by
  have h (f : (ι → ℝ) → A) : ContDiff ℝ ∞ (fun κ ↦ Star.star (f κ)) ↔ ContDiff ℝ ∞ f :=
    (starL' ℝ : A ≃L[ℝ] A).comp_contDiff_iff
  exact and_congr (h _) (and_congr (h _) (h _))

end Smooth

section Periodic

variable [DecidableEq ι]

theorem periodic_zero : (0 : Jet ι A).Periodic :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem periodic_one : (Jet.one : Jet ι A).Periodic :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem Periodic.neg {t : Jet ι A} (ht : t.Periodic) : (-t).Periodic :=
  ⟨fun a κ ↦ congrArg Neg.neg (ht.1 a κ), fun a κ ↦ congrArg Neg.neg (ht.2.1 a κ),
    fun a κ ↦ congrArg Neg.neg (ht.2.2 a κ)⟩

theorem Periodic.smul {R : Type*} [SMul R A] (c : R) {t : Jet ι A} (ht : t.Periodic) :
    (c • t).Periodic :=
  ⟨fun a κ ↦ congrArg (c • ·) (ht.1 a κ), fun a κ ↦ congrArg (c • ·) (ht.2.1 a κ),
    fun a κ ↦ congrArg (c • ·) (ht.2.2 a κ)⟩

/-- A jet is periodic if and only if its involution is. -/
theorem periodic_star_iff [StarRing A] {t : Jet ι A} : (Star.star t).Periodic ↔ t.Periodic := by
  simp only [Jet.Periodic, IsPeriodic, Jet.star_c₀, Jet.star_c₁, Jet.star_c₂, star_inj]

end Periodic

end Closure

end Jet

/-! ### Biadditivity of the truncated product -/

section Biadditive

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [NormedRing A] [NormedAlgebra ℂ A]
  {θ : ι → ι → ℝ}

/-- `t ⋆ 0 = 0`. -/
theorem star_zero (t : Jet ι A) : star θ t 0 = 0 := by
  simpa using star_sub (θ := θ) (t := t) Jet.smooth_zero Jet.smooth_zero

/-- `0 ⋆ s = 0`. -/
theorem zero_star (s : Jet ι A) : star θ 0 s = 0 := by
  simpa using sub_star (θ := θ) (s := s) Jet.smooth_zero Jet.smooth_zero

/-- `t ⋆ (-s) = -(t ⋆ s)` for smooth `s`. -/
theorem star_neg (t : Jet ι A) {s : Jet ι A} (hs : s.Smooth) : star θ t (-s) = -star θ t s := by
  rw [← zero_sub s, star_sub Jet.smooth_zero hs, star_zero, zero_sub]

/-- `(-t) ⋆ s = -(t ⋆ s)` for smooth `t`. -/
theorem neg_star {t : Jet ι A} (ht : t.Smooth) (s : Jet ι A) : star θ (-t) s = -star θ t s := by
  rw [← zero_sub t, sub_star Jet.smooth_zero ht, zero_star, zero_sub]

/-- `t ⋆ (s + s') = t ⋆ s + t ⋆ s'` for smooth `s, s'`. -/
theorem star_add (t : Jet ι A) {s s' : Jet ι A} (hs : s.Smooth) (hs' : s'.Smooth) :
    star θ t (s + s') = star θ t s + star θ t s' := by
  rw [← sub_neg_eq_add s s', star_sub hs hs'.neg, star_neg t hs', sub_neg_eq_add]

/-- `(t + t') ⋆ s = t ⋆ s + t' ⋆ s` for smooth `t, t'`. -/
theorem add_star {t t' : Jet ι A} (ht : t.Smooth) (ht' : t'.Smooth) (s : Jet ι A) :
    star θ (t + t') s = star θ t s + star θ t' s := by
  rw [← sub_neg_eq_add t t', sub_star ht ht'.neg, neg_star ht' s, sub_neg_eq_add]

end Biadditive

/-! ### The involution reverses the truncated product -/

section Involution

variable {ι : Type*} [DecidableEq ι]

/-- The partial derivatives commute with the involution: `∂_a (f†) = (∂_a f)†`. -/
theorem pderiv_star {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StarAddMonoid E]
    [StarModule ℝ E] [ContinuousStar E] (a : ι) (f : (ι → ℝ) → E) :
    pderiv a (fun κ ↦ Star.star (f κ)) = fun κ ↦ Star.star (pderiv a f κ) :=
  funext fun _ ↦ deriv.star

variable [Fintype ι] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
  [StarModule ℂ A] [ContinuousStar A] {θ : ι → ι → ℝ}

omit [DecidableEq ι] [ContinuousStar A] in
/-- The involution of a first-order term: `(i θ_{ab} Z_{ab})† = i θ_{ab} Z_{ba}†` for
antisymmetric `θ`. -/
theorem star_I_smul_sum_antisymm (hθ : ∀ a b, θ b a = -θ a b) (Z : ι → ι → A) :
    Star.star (I • ∑ a, ∑ b, (θ a b : ℂ) • Z a b) =
      I • ∑ a, ∑ b, (θ a b : ℂ) • Star.star (Z b a) := by
  have h : ∑ a, ∑ b, (θ a b : ℂ) • Star.star (Z a b) =
      -∑ a, ∑ b, (θ a b : ℂ) • Star.star (Z b a) := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hθ a b, ofReal_neg, neg_smul, neg_neg]
  simp only [star_smul, star_sum, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, h,
    smul_neg, neg_smul, neg_neg]

omit [DecidableEq ι] [ContinuousStar A] in
/-- The involution of a second-order term:
`(½ θ_{ab} θ_{cd} Z_{abcd})† = ½ θ_{ab} θ_{cd} Z_{badc}†` for antisymmetric `θ`. -/
theorem star_half_smul_sum_antisymm (hθ : ∀ a b, θ b a = -θ a b) (Z : ι → ι → ι → ι → A) :
    Star.star ((1 / 2 : ℂ) • ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • Z a b c d) =
      (1 / 2 : ℂ) • ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • Star.star (Z b a d c) := by
  have h : ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • Star.star (Z a b c d) =
      ∑ a, ∑ b, ∑ c, ∑ d, ((θ a b * θ c d : ℝ) : ℂ) • Star.star (Z b a d c) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hθ b a, hθ d c, neg_mul_neg]
  simp only [star_smul, star_sum, Complex.star_def, Complex.conj_ofReal, map_div₀, map_one,
    map_ofNat, h]

/-- **The involution reverses the truncated product**: `(t ⋆ s)† = s† ⋆ t†` for antisymmetric
`θ` ([CA] Definition (truncated product), *Adjoint*). -/
theorem Jet.star_star_rev (hθ : ∀ a b, θ b a = -θ a b) (t s : Jet ι A) :
    Star.star (star θ t s) = star θ (Star.star s) (Star.star t) := by
  have e₀ (u : Jet ι A) : (Star.star u).c₀ = fun κ ↦ Star.star (u.c₀ κ) := rfl
  have e₁ (u : Jet ι A) : (Star.star u).c₁ = fun κ ↦ Star.star (u.c₁ κ) := rfl
  have hsw (P Q : ι → ι → A) : ∑ a, ∑ b, (θ a b : ℂ) • (P a b + Q a b) =
      ∑ a, ∑ b, (θ a b : ℂ) • (Q a b + P a b) := by
    simp only [add_comm]
  ext κ
  · simp only [Jet.star_c₀, star, StarMul.star_mul]
  · simp only [Jet.star_c₁, star, e₀, pderiv_star, _root_.star_sub, StarAddMonoid.star_add,
      StarMul.star_mul, star_I_smul_sum_antisymm hθ, Jet.star_c₀]
    abel
  · simp only [Jet.star_c₂, star, e₀, e₁, pderiv_star, _root_.star_sub, StarAddMonoid.star_add,
      StarMul.star_mul, star_I_smul_sum_antisymm hθ, star_half_smul_sum_antisymm hθ, Jet.star_c₀,
      Jet.star_c₁]
    rw [hsw]
    abel

end Involution

/-! ### The truncated ring -/

section TruncatedRing

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [NormedRing A] [NormedAlgebra ℂ A]

variable (ι A) in
/-- **The truncated ring** `𝔄_f` in Fourier form ([CA] Definition (truncated product)): the
smooth `2π`-periodic jets of symbols on `ℝ^ι` with values in `A`, with the truncated product `⋆`
of the phase `θ` as multiplication (`TruncatedRing.instRing`). -/
@[ext]
structure TruncatedRing (θ : ι → ι → ℝ) where
  /-- The underlying jet. -/
  toJet : Jet ι A
  /-- The coefficients are smooth. -/
  smooth : toJet.Smooth
  /-- The coefficients are `2π`-periodic. -/
  periodic : toJet.Periodic

namespace TruncatedRing

variable {θ : ι → ι → ℝ}

attribute [coe] toJet

instance : CoeOut (TruncatedRing ι A θ) (Jet ι A) :=
  ⟨toJet⟩

theorem coe_injective : Function.Injective ((↑) : TruncatedRing ι A θ → Jet ι A) :=
  fun _ _ ↦ TruncatedRing.ext

@[simp] theorem coe_mk (t : Jet ι A) (h₁ : t.Smooth) (h₂ : t.Periodic) :
    ((⟨t, h₁, h₂⟩ : TruncatedRing ι A θ) : Jet ι A) = t := rfl

instance : Zero (TruncatedRing ι A θ) :=
  ⟨⟨0, Jet.smooth_zero, Jet.periodic_zero⟩⟩

instance : One (TruncatedRing ι A θ) :=
  ⟨⟨Jet.one, Jet.smooth_one, Jet.periodic_one⟩⟩

instance : Add (TruncatedRing ι A θ) :=
  ⟨fun x y ↦ ⟨x.toJet + y.toJet, x.smooth.add y.smooth, x.periodic.add y.periodic⟩⟩

instance : Neg (TruncatedRing ι A θ) :=
  ⟨fun x ↦ ⟨-x.toJet, x.smooth.neg, x.periodic.neg⟩⟩

instance : Sub (TruncatedRing ι A θ) :=
  ⟨fun x y ↦ ⟨x.toJet - y.toJet, x.smooth.sub y.smooth, x.periodic.sub y.periodic⟩⟩

instance : SMul ℕ (TruncatedRing ι A θ) :=
  ⟨fun m x ↦ ⟨m • x.toJet, x.smooth.smul m, x.periodic.smul m⟩⟩

instance : SMul ℤ (TruncatedRing ι A θ) :=
  ⟨fun m x ↦ ⟨m • x.toJet, x.smooth.smul m, x.periodic.smul m⟩⟩

/-- The multiplication of `𝔄_f` is the truncated product `⋆`. -/
noncomputable instance : Mul (TruncatedRing ι A θ) :=
  ⟨fun x y ↦ ⟨star θ x.toJet y.toJet, x.smooth.star y.smooth, x.periodic.star y.periodic⟩⟩

@[simp, norm_cast] theorem coe_zero : ((0 : TruncatedRing ι A θ) : Jet ι A) = 0 := rfl

@[simp] theorem coe_one : ((1 : TruncatedRing ι A θ) : Jet ι A) = Jet.one := rfl

@[simp, norm_cast] theorem coe_add (x y : TruncatedRing ι A θ) :
    ((x + y : TruncatedRing ι A θ) : Jet ι A) = x + y := rfl

@[simp, norm_cast] theorem coe_neg (x : TruncatedRing ι A θ) :
    ((-x : TruncatedRing ι A θ) : Jet ι A) = -x := rfl

@[simp, norm_cast] theorem coe_sub (x y : TruncatedRing ι A θ) :
    ((x - y : TruncatedRing ι A θ) : Jet ι A) = x - y := rfl

@[simp, norm_cast] theorem coe_nsmul (m : ℕ) (x : TruncatedRing ι A θ) :
    ((m • x : TruncatedRing ι A θ) : Jet ι A) = m • (x : Jet ι A) := rfl

@[simp, norm_cast] theorem coe_zsmul (m : ℤ) (x : TruncatedRing ι A θ) :
    ((m • x : TruncatedRing ι A θ) : Jet ι A) = m • (x : Jet ι A) := rfl

@[simp] theorem coe_mul (x y : TruncatedRing ι A θ) :
    ((x * y : TruncatedRing ι A θ) : Jet ι A) = star θ x y := rfl

instance : AddCommGroup (TruncatedRing ι A θ) :=
  coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- **`𝔄_f` is a ring**: `⋆` is associative ([CA] Definition (truncated product),
*Associativity*), biadditive, with unit `Jet.one`. -/
noncomputable instance instRing : Ring (TruncatedRing ι A θ) where
  __ := (inferInstance : AddCommGroup (TruncatedRing ι A θ))
  mul_assoc x y z := TruncatedRing.ext (star_assoc x.smooth y.smooth z.smooth)
  one_mul x := TruncatedRing.ext (one_star x.toJet)
  mul_one x := TruncatedRing.ext (star_one x.toJet)
  left_distrib x y z := TruncatedRing.ext (star_add x.toJet y.smooth z.smooth)
  right_distrib x y z := TruncatedRing.ext (add_star x.smooth y.smooth z.toJet)
  zero_mul x := TruncatedRing.ext (zero_star x.toJet)
  mul_zero x := TruncatedRing.ext (star_zero x.toJet)

/-! ### The involution -/

section Star

variable [StarRing A] [StarModule ℂ A] [ContinuousStar A]

/-- The involution of `𝔄_f`, coefficientwise. -/
instance : Star (TruncatedRing ι A θ) :=
  ⟨fun x ↦ ⟨Star.star x.toJet, Jet.smooth_star_iff.2 x.smooth, Jet.periodic_star_iff.2 x.periodic⟩⟩

@[simp, norm_cast] theorem coe_star (x : TruncatedRing ι A θ) :
    ((Star.star x : TruncatedRing ι A θ) : Jet ι A) = Star.star (x : Jet ι A) := rfl

instance : InvolutiveStar (TruncatedRing ι A θ) where
  star_involutive x := TruncatedRing.ext (star_star x.toJet)

instance : StarAddMonoid (TruncatedRing ι A θ) where
  star_add x y := TruncatedRing.ext (StarAddMonoid.star_add x.toJet y.toJet)

/-- **`𝔄_f` is a ring with involution** for antisymmetric `θ`: `(x ⋆ y)† = y† ⋆ x†`. -/
instance instStarRing [Fact (∀ a b, θ b a = -θ a b)] : StarRing (TruncatedRing ι A θ) where
  star_mul x y := TruncatedRing.ext (Jet.star_star_rev Fact.out x.toJet y.toJet)
  star_add x y := TruncatedRing.ext (StarAddMonoid.star_add x.toJet y.toJet)

end Star

/-! ### The trace per cell -/

section Trace

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The trace per cell** on `𝔄_f`: `x ↦ Tr_□ x₂`, the trace per cell of the coefficient of
degree two. -/
noncomputable def cellTrace : TruncatedRing ι (Matrix n n ℂ) θ →+ ℂ where
  toFun x := traceCell x.toJet.c₂
  map_zero' := by simp [traceCell]
  map_add' x y := traceCell_add x.smooth.2.2.continuous y.smooth.2.2.continuous

@[simp] theorem cellTrace_apply (x : TruncatedRing ι (Matrix n n ℂ) θ) :
    cellTrace x = traceCell (x : Jet ι (Matrix n n ℂ)).c₂ := rfl

/-- `Tr_□ (x ⋆ y)₂ = Tr_□ (x₀ y₂ + x₁ y₁ + x₂ y₀)` for antisymmetric `θ`: the first equality of
[CA] (truncated-product-b). -/
theorem cellTrace_mul (hθ : ∀ a b, θ b a = -θ a b) (x y : TruncatedRing ι (Matrix n n ℂ) θ) :
    cellTrace (x * y) = traceCell fun κ ↦ x.toJet.c₀ κ * y.toJet.c₂ κ +
      x.toJet.c₁ κ * y.toJet.c₁ κ + x.toJet.c₂ κ * y.toJet.c₀ κ :=
  traceCell_star_c₂ hθ x.smooth y.smooth x.periodic y.periodic

/-- **The trace per cell is cyclic** on `𝔄_f` for antisymmetric `θ`:
`Tr_□ (x ⋆ y)₂ = Tr_□ (y ⋆ x)₂` ([CA] (truncated-product-b)). -/
theorem cellTrace_mul_comm (hθ : ∀ a b, θ b a = -θ a b)
    (x y : TruncatedRing ι (Matrix n n ℂ) θ) : cellTrace (x * y) = cellTrace (y * x) :=
  traceCell_star_comm hθ x.smooth y.smooth x.periodic y.periodic

end Trace

end TruncatedRing

/-! ### Uniqueness of the trace in `𝔄_f` -/

open scoped Matrix.Norms.L2Operator in
/-- **[CA] Lemma (trace-unique) in `𝔄_f`**: two conditional covariances for the same data
`(p, H, D, Q, Ξ)` in the truncated ring, `H` self-adjoint, have the same trace per cell against
every `P` with `P ⋆ D = 0` and `D† ⋆ P = 0`. -/
theorem _root_.IsConditionalCovariance.cellTrace_mul_eq {n : Type*} [Fintype n] [DecidableEq n]
    {θ : ι → ι → ℝ} [Fact (∀ a b, θ b a = -θ a b)]
    {p H D Q Ξ G₁ G₂ P : TruncatedRing ι (Matrix n n ℂ) θ} (hH : IsSelfAdjoint H)
    (h₁ : IsConditionalCovariance p H D Q Ξ G₁) (h₂ : IsConditionalCovariance p H D Q Ξ G₂)
    (hPD : P * D = 0) (hDP : Star.star D * P = 0) :
    TruncatedRing.cellTrace (G₁ * P) = TruncatedRing.cellTrace (G₂ * P) :=
  h₁.trace_mul_eq _ (TruncatedRing.cellTrace_mul_comm Fact.out) hH h₂ hPD hDP

end TruncatedRing

end MagneticSymbol
