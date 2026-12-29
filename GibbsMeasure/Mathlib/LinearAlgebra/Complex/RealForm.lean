/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Pi
public import GibbsMeasure.Mathlib.Analysis.Analytic.RealSlice
public import Mathlib.Topology.Algebra.Star

/-!
# The self-adjoint real form of a star-closed complex subspace

For a complex star module `A` and a complex subspace `V` closed under `star`, the self-adjoint
elements of `V` form a real form of `V` (`Submodule.realForm`): every `x ∈ V` is `ℜ x + i ℑ x`
with `ℜ x, ℑ x` self-adjoint elements of `V` (`realPart_add_I_smul_imaginaryPart`). Hence a real
basis `b` of the real form is a complex basis of `V`:

* `Submodule.realFormEquivFun hV b : V ≃ₗ[ℂ] (ι → ℂ)`: the coordinates
  `x ↦ (b.repr (ℜ x) i + i b.repr (ℑ x) i)ᵢ`, sending the real form to the real vectors
  (`Submodule.realFormEquivFun_apply_of_mem`);
* `Submodule.realFormBasis hV b : Basis ι ℂ V`, with `realFormBasis hV b i = b i`;
* `Submodule.realFormPiEquiv hV b X : (X → V) ≃ₗ[ℂ] (Fin m → ℂ)` for fields on a finite type,
  sending the fields with values in the real form to `Complex.ofRealPi` of real vectors
  (`Submodule.realFormPiEquiv_apply_of_mem`), and the real vectors back to them
  (`Submodule.coe_realFormPiEquiv_symm_ofRealPi_mem`).

Conversely, **the complexification of a real subspace** `S`: `span ℂ S = S + i S`
(`Submodule.mem_span_complex_iff`). When `S` consists of skew elements (`star x = -x`, a real Lie
algebra of a unitary group), `z ∈ span ℂ S` iff `i ℑ z ∈ S` and `i ℜ z ∈ S`
(`Submodule.mem_span_complex_iff_of_skew`); hence `span ℂ S` is closed under `star`
(`Submodule.star_mem_span_complex_of_skew`) and closed when `S` is, in a normed star module
(`Submodule.isClosed_span_complex_of_skew`), with no finite-dimensionality.

The case of interest: `A` the complex `n × n` matrices, `V = 𝔰𝔩(n, ℂ)` (traceless), the real form
the traceless Hermitian matrices `i 𝔰𝔲(n)`; the twists `exp (i A′)` of the inductive class
(`pairTwist`) are unitary exactly at the real points. With
`AnalyticOnNhd.eqOn_of_preconnected_of_eventually_ofReal` this makes holomorphic continuations
from the real points unique.

Searched (pin `d13f23b7`): Mathlib has `realPart`, `imaginaryPart` and
`realPart_add_I_smul_imaginaryPart` (`Mathlib/LinearAlgebra/Complex/Module.lean`) and base change
of bases along `ℝ → ℂ` (`Basis.baseChange`), but no complexification object and no statement that
a real basis of the self-adjoint part is a complex basis.
-/

@[expose] public section

open Complex ComplexStarModule Module

namespace Submodule

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
  (V : Submodule ℂ A)

/-- **The real form** of a complex subspace: its self-adjoint elements. -/
noncomputable def realForm : Submodule ℝ A :=
  V.restrictScalars ℝ ⊓ selfAdjoint.submodule ℝ A

variable {V}

theorem mem_realForm {x : A} : x ∈ V.realForm ↔ x ∈ V ∧ IsSelfAdjoint x :=
  Iff.rfl

variable (hV : ∀ x ∈ V, star x ∈ V)
include hV

theorem coe_realPart_mem_realForm {x : A} (hx : x ∈ V) : (ℜ x : A) ∈ V.realForm := by
  refine ⟨?_, (ℜ x).2⟩
  rw [realPart_apply_coe]
  exact V.smul_of_tower_mem _ (V.add_mem hx (hV x hx))

theorem coe_imaginaryPart_mem_realForm {x : A} (hx : x ∈ V) : (ℑ x : A) ∈ V.realForm := by
  refine ⟨?_, (ℑ x).2⟩
  rw [imaginaryPart_apply_coe]
  exact V.smul_mem _ (V.smul_of_tower_mem _ (V.sub_mem hx (hV x hx)))

/-- The real part, as a real linear map into the real form. -/
noncomputable def realFormRe : V →ₗ[ℝ] V.realForm where
  toFun x := ⟨ℜ (x : A), coe_realPart_mem_realForm hV x.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)

/-- The imaginary part, as a real linear map into the real form. -/
noncomputable def realFormIm : V →ₗ[ℝ] V.realForm where
  toFun x := ⟨ℑ (x : A), coe_imaginaryPart_mem_realForm hV x.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)

omit hV in
theorem coe_realForm_sum {ι : Type*} [Fintype ι] (c : ι → ℝ) (b : ι → V.realForm) :
    ((∑ i, c i • b i : V.realForm) : A) = ∑ i, c i • (b i : A) := by
  simp

variable {ι : Type*} [Fintype ι] (b : Basis ι ℝ V.realForm)

omit hV in
theorem mem_of_sum_add_I_smul_sum (v : ι → ℂ) :
    (∑ i, (v i).re • (b i : A)) + I • ∑ i, (v i).im • (b i : A) ∈ V := by
  refine V.add_mem ?_ (V.smul_mem _ ?_) <;>
    exact V.sum_mem fun i _ ↦ V.smul_of_tower_mem _ (b i).2.1

/-- **The complex coordinates of a real basis of the real form**:
`x ↦ (b.repr (ℜ x) i + i b.repr (ℑ x) i)ᵢ`, a complex linear equivalence. -/
noncomputable def realFormEquivFun : V ≃ₗ[ℂ] (ι → ℂ) where
  toFun x i := (b.repr (realFormRe hV x) i : ℂ) + I * (b.repr (realFormIm hV x) i : ℂ)
  invFun v := ⟨(∑ i, (v i).re • (b i : A)) + I • ∑ i, (v i).im • (b i : A),
    mem_of_sum_add_I_smul_sum b v⟩
  map_add' x y := by
    funext i
    simp only [map_add, Finsupp.add_apply, Pi.add_apply]
    push_cast
    ring
  map_smul' c x := by
    funext i
    have hre : realFormRe hV (c • x) = c.re • realFormRe hV x - c.im • realFormIm hV x :=
      Subtype.ext (by simp [realFormRe, realFormIm, realPart_smul])
    have him : realFormIm hV (c • x) = c.re • realFormIm hV x + c.im • realFormRe hV x :=
      Subtype.ext (by simp [realFormRe, realFormIm, imaginaryPart_smul])
    simp only [hre, him, map_sub, map_add, map_smul, Finsupp.sub_apply, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply]
    apply Complex.ext <;> simp
  left_inv x := by
    apply Subtype.ext
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add]
    rw [← coe_realForm_sum, ← coe_realForm_sum, b.sum_repr, b.sum_repr]
    exact realPart_add_I_smul_imaginaryPart (x : A)
  right_inv v := by
    funext i
    set X : V.realForm := ∑ j, (v j).re • b j
    set Y : V.realForm := ∑ j, (v j).im • b j
    have hX : (∑ j, (v j).re • (b j : A)) = (X : A) := (coe_realForm_sum _ _).symm
    have hY : (∑ j, (v j).im • (b j : A)) = (Y : A) := (coe_realForm_sum _ _).symm
    have hre : realFormRe hV ⟨(∑ j, (v j).re • (b j : A)) + I • ∑ j, (v j).im • (b j : A),
        mem_of_sum_add_I_smul_sum b v⟩ = X := by
      apply Subtype.ext
      simp only [realFormRe, LinearMap.coe_mk, AddHom.coe_mk, hX, hY, map_add, realPart_I_smul,
        X.2.2.coe_realPart, Y.2.2.imaginaryPart, neg_zero, add_zero]
    have him : realFormIm hV ⟨(∑ j, (v j).re • (b j : A)) + I • ∑ j, (v j).im • (b j : A),
        mem_of_sum_add_I_smul_sum b v⟩ = Y := by
      apply Subtype.ext
      simp only [realFormIm, LinearMap.coe_mk, AddHom.coe_mk, hX, hY, map_add,
        imaginaryPart_I_smul, X.2.2.imaginaryPart, Y.2.2.coe_realPart, zero_add]
    simp only [hre, him, X, Y, b.repr_sum_self]
    rw [mul_comm]
    exact Complex.re_add_im (v i)

omit [Fintype ι] in
/-- **The real form goes to the real vectors.** -/
theorem realFormEquivFun_apply_of_mem [Fintype ι] (x : V) (hx : (x : A) ∈ V.realForm) :
    realFormEquivFun hV b x = fun i ↦ (b.repr ⟨x, hx⟩ i : ℂ) := by
  funext i
  have hre : realFormRe hV x = ⟨x, hx⟩ := Subtype.ext hx.2.coe_realPart
  have him : realFormIm hV x = 0 := Subtype.ext (by simp [realFormIm, hx.2.imaginaryPart])
  change (b.repr (realFormRe hV x) i : ℂ) + I * (b.repr (realFormIm hV x) i : ℂ) = _
  rw [hre, him, map_zero]
  simp

/-- **The real vectors come from the real form**: the inverse coordinates of a real vector lie
in the real form. -/
theorem coe_realFormEquivFun_symm_ofReal_mem (c : ι → ℝ) :
    (((realFormEquivFun hV b).symm fun i ↦ (c i : ℂ) : V) : A) ∈ V.realForm := by
  have h : (((realFormEquivFun hV b).symm fun i ↦ (c i : ℂ) : V) : A) =
      ((∑ i, c i • b i : V.realForm) : A) := by
    change (∑ i, ((c i : ℂ)).re • (b i : A)) + I • ∑ i, ((c i : ℂ)).im • (b i : A) = _
    simp
  rw [h]
  exact (∑ i, c i • b i).2

/-- **A real basis of the real form is a complex basis.** -/
noncomputable def realFormBasis : Basis ι ℂ V :=
  Basis.ofEquivFun (realFormEquivFun hV b)

theorem coe_realFormBasis_apply (i : ι) : (realFormBasis hV b i : A) = b i := by
  classical
  have h : (b i : A) ∈ V.realForm := (b i).2
  have e : realFormEquivFun hV b ⟨b i, h.1⟩ = Pi.single i 1 := by
    rw [realFormEquivFun_apply_of_mem hV b _ h]
    funext j
    have : (⟨(b i : A), h⟩ : V.realForm) = b i := rfl
    rw [this, b.repr_self]
    by_cases hij : j = i
    · subst hij
      simp
    · simp [hij]
  simp only [realFormBasis, Basis.coe_ofEquivFun]
  rw [← e, LinearEquiv.symm_apply_apply]

/-! ### Fields with values in the subspace -/

variable (X : Type*) [Fintype X]

/-- **The coordinates of the fields** `X → V` on a finite type: the real-form coordinates at
every point, enumerated. -/
noncomputable def realFormPiEquiv :
    (X → V) ≃ₗ[ℂ] (Fin (Fintype.card (X × ι)) → ℂ) :=
  LinearEquiv.piCongrRight (fun _ ↦ realFormEquivFun hV b) ≪≫ₗ
    (LinearEquiv.curry ℂ ℂ X ι).symm ≪≫ₗ
    LinearEquiv.funCongrLeft ℂ ℂ (Fintype.equivFin (X × ι)).symm

/-- **Fields with values in the real form go to the real vectors.** -/
theorem realFormPiEquiv_apply_of_mem (q : X → V) (hq : ∀ x, (q x : A) ∈ V.realForm) :
    realFormPiEquiv hV b X q = Complex.ofRealPi fun k ↦
      b.repr ⟨q ((Fintype.equivFin (X × ι)).symm k).1, hq _⟩
        ((Fintype.equivFin (X × ι)).symm k).2 := by
  funext k
  simp only [realFormPiEquiv, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, LinearEquiv.coe_curry_symm, Function.uncurry,
    LinearEquiv.piCongrRight_apply, realFormEquivFun_apply_of_mem hV b _ (hq _),
    Complex.ofRealPi]

/-- **Real vectors go to the fields with values in the real form.** -/
theorem coe_realFormPiEquiv_symm_ofRealPi_mem (y : Fin (Fintype.card (X × ι)) → ℝ) (x : X) :
    (((realFormPiEquiv hV b X).symm (Complex.ofRealPi y) x : V) : A) ∈ V.realForm := by
  have h : (realFormPiEquiv hV b X).symm (Complex.ofRealPi y) x =
      (realFormEquivFun hV b).symm fun i ↦ (y (Fintype.equivFin (X × ι) (x, i)) : ℂ) := rfl
  rw [h]
  exact coe_realFormEquivFun_symm_ofReal_mem hV b _

end Submodule

namespace Submodule

section Span

variable {A : Type*} [AddCommGroup A] [Module ℂ A]

/-- **The complex span of a real subspace** `S` is `S + i S`. -/
theorem mem_span_complex_iff (S : Submodule ℝ A) {z : A} :
    z ∈ span ℂ (S : Set A) ↔ ∃ a ∈ S, ∃ b ∈ S, a + I • b = z := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx => exact ⟨x, hx, 0, S.zero_mem, by simp⟩
    | zero => exact ⟨0, S.zero_mem, 0, S.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', rfl⟩ := hy
      exact ⟨a + a', S.add_mem ha ha', b + b', S.add_mem hb hb', by rw [smul_add]; abel⟩
    | smul c x _ hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨r, s, rfl⟩ : ∃ r s : ℝ, c = r + s * I := ⟨c.re, c.im, (re_add_im c).symm⟩
      refine ⟨r • a - s • b, S.sub_mem (S.smul_mem _ ha) (S.smul_mem _ hb),
        s • a + r • b, S.add_mem (S.smul_mem _ ha) (S.smul_mem _ hb), ?_⟩
      have hI : (s : ℂ) • (I • (I • b)) = -((s : ℂ) • b) := by
        rw [smul_smul I I, I_mul_I, neg_one_smul, smul_neg]
      simp only [← Complex.coe_smul, add_smul, smul_add, mul_smul, hI]
      module
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact add_mem (subset_span ha) (smul_mem _ I (subset_span hb))

end Span

section Skew

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]

/-- A skew element has zero real part. -/
theorem coe_realPart_of_star_eq_neg {x : A} (hx : star x = -x) : (ℜ x : A) = 0 := by
  simp [realPart_apply_coe, hx]

/-- A skew element `x` has imaginary part `-i x`. -/
theorem coe_imaginaryPart_of_star_eq_neg {x : A} (hx : star x = -x) : (ℑ x : A) = -I • x := by
  rw [imaginaryPart_apply_coe, hx, sub_neg_eq_add, ← two_smul ℝ x, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

/-- **The complexification of a real subspace of skew elements** `S`: `z = a + i b` with
`a = i ℑ z`, `b = -i ℜ z` in `S`. -/
theorem mem_span_complex_iff_of_skew {S : Submodule ℝ A} (hS : ∀ x ∈ S, star x = -x) {z : A} :
    z ∈ span ℂ (S : Set A) ↔ I • (ℑ z : A) ∈ S ∧ I • (ℜ z : A) ∈ S := by
  rw [mem_span_complex_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    have hIb : (ℜ (I • b) : A) = I • b := by
      rw [realPart_I_smul, NegMemClass.coe_neg, coe_imaginaryPart_of_star_eq_neg (hS b hb),
        neg_smul, neg_neg]
    have hIb' : (ℑ (I • b) : A) = 0 := by
      rw [imaginaryPart_I_smul, coe_realPart_of_star_eq_neg (hS b hb)]
    rw [map_add, map_add, AddMemClass.coe_add, AddMemClass.coe_add, hIb, hIb',
      coe_imaginaryPart_of_star_eq_neg (hS a ha), coe_realPart_of_star_eq_neg (hS a ha),
      add_zero, zero_add, smul_smul, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul,
      neg_one_smul]
    exact ⟨ha, S.neg_mem hb⟩
  · rintro ⟨h1, h2⟩
    refine ⟨I • (ℑ z : A), h1, -(I • (ℜ z : A)), S.neg_mem h2, ?_⟩
    rw [smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg, add_comm,
      realPart_add_I_smul_imaginaryPart]

/-- The complexification of a real subspace of skew elements is closed under `star`. -/
theorem star_mem_span_complex_of_skew {S : Submodule ℝ A} (hS : ∀ x ∈ S, star x = -x) {z : A}
    (hz : z ∈ span ℂ (S : Set A)) : star z ∈ span ℂ (S : Set A) := by
  rw [mem_span_complex_iff_of_skew hS] at hz ⊢
  have hre : (ℜ (star z) : A) = ℜ z := by
    rw [realPart_apply_coe, realPart_apply_coe, star_star, add_comm]
  have him : (ℑ (star z) : A) = -(ℑ z : A) := by
    rw [imaginaryPart_apply_coe, imaginaryPart_apply_coe, star_star, ← neg_sub, smul_neg,
      smul_neg]
  rw [hre, him, smul_neg]
  exact ⟨S.neg_mem hz.1, hz.2⟩

end Skew

section Closed

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [StarAddMonoid A] [StarModule ℂ A]
  [ContinuousStar A]

/-- **The complexification of a closed real subspace of skew elements is closed**: it is cut out
by the continuous conditions `i ℑ z ∈ S`, `i ℜ z ∈ S`. -/
theorem isClosed_span_complex_of_skew {S : Submodule ℝ A} (hS : ∀ x ∈ S, star x = -x)
    (hSc : IsClosed (S : Set A)) : IsClosed (span ℂ (S : Set A) : Set A) := by
  have h : (span ℂ (S : Set A) : Set A) =
      (fun z ↦ I • (ℑ z : A)) ⁻¹' S ∩ (fun z ↦ I • (ℜ z : A)) ⁻¹' S := by
    ext z
    exact mem_span_complex_iff_of_skew hS
  rw [h]
  refine (hSc.preimage ?_).inter (hSc.preimage ?_)
  · simp only [imaginaryPart_apply_coe]
    fun_prop
  · simp only [realPart_apply_coe]
    fun_prop

end Closed

end Submodule
