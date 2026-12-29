/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsJet
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationSubspace

/-!
# Operators on fields from matrices in the trace coordinates of a colour subspace

* `exists_clm_toFun_eq_sum_mulVec_smul`: a matrix as a continuous linear map between data and
  fields;
* `exists_clm_apply_eq_zero_iff_of_trace`: the constraint as a bounded operator;
* `constrainedGreen_lift_spec_of_trace`: a matrix which inverts a form on the constrained
  coordinates gives an operator on fields which inverts the form for the trace pairing.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] {𝔤 : Submodule ℝ A} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ 𝔤) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ i j, (τ ((b i : A) * b j)).re = if i = j then 1 else 0)

omit [PartialOrder A] [StarOrderedRing A] [DecidableEq κ] in
/-- **An operator on fields from a matrix in the trace coordinates**: for a finite-dimensional space
`V` of data with coordinates `c`, a matrix `M` and vectors `e_i` there is a continuous linear map
into a scaled space with values `∑_i (M c(v))(l, i) e_i`. -/
theorem exists_clm_toFun_eq_sum_mulVec_smul {V J P : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ A] [Fintype J] [Fintype P] {n : ℕ} [NeZero n]
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) P A) (e : κ → A)
    (M : Matrix (((ι → ZMod n) × ι) × κ) J ℂ) (c : V →ₗ[ℂ] J → ℂ) :
    ∃ g : V →L[ℂ] ScaledSup S, ∀ v l,
      ScaledSup.toFun (g v) l = ∑ i, (M *ᵥ c v) ((l.site, l.dir), i) • e i :=
  ⟨(ScaledSup.equiv S).symm.toContinuousLinearMap.comp (LinearMap.toContinuousLinearMap
    { toFun := fun v l ↦ ∑ i, (M *ᵥ c v) ((l.site, l.dir), i) • e i
      map_add' := fun v w ↦ funext fun l ↦ by
        simp only [map_add, mulVec_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ funext fun l ↦ by
        simp only [map_smul, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
          Finset.smul_sum, RingHom.id_apply] }), fun _ _ ↦ rfl⟩

include htr hb in
/-- **The Green operator on fields from a matrix in the trace coordinates**: let `Q`, `B` be real,
`Δ` positive on `ker Q ∩ ker B`, and `M` with columns in `ker Q ∩ ker B` and
`y ⬝ Δ (M f) = y ⬝ f` there. Let `c(x)(l, i) = τ(b_i x(l))` and call `x` constrained when
`Q c(x) = 0`, `B c(x) = 0` and the values of `x` are in the complex span of `𝔤`. The operator
`𝔊₀ w = ∑_i (M c(w))(·, i) b_i` has constrained values, `c(δ) ⬝ Δ c(𝔊₀ w) = ∑_l τ(δ(l) w(l))` for
the constrained `δ` and every `w`, and a constrained `x` with `c(δ) ⬝ Δ c(x) = 0` for the
constrained `δ` is zero. -/
theorem constrainedGreen_lift_spec_of_trace [FiniteDimensional ℂ A]
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) {n : ℕ} [NeZero n]
    {ρ₁ ρ₂ P₁ P₂ : Type*} [Fintype P₁] [Fintype P₂]
    {Δ M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    {Q : Matrix ρ₁ (((ι → ZMod n) × ι) × κ) ℂ} {B : Matrix ρ₂ (((ι → ZMod n) × ι) × κ) ℂ}
    (hQr : Q.map (starRingEnd ℂ) = Q) (hBr : B.map (starRingEnd ℂ) = B)
    (hQM : Q * M = 0) (hBM : B * M = 0)
    (hinv : ∀ y, Q *ᵥ y = 0 → B *ᵥ y = 0 → ∀ f, y ⬝ᵥ (Δ *ᵥ (M *ᵥ f)) = y ⬝ᵥ f)
    (hpos : ∀ v, Q *ᵥ v = 0 → B *ᵥ v = 0 → v ≠ 0 → 0 < star v ⬝ᵥ (Δ *ᵥ v))
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) P₁ A)
    (Y : ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) P₂ A) :
    let c := fun (x : LatticeLink (ι → ZMod n) ι → A) (p : ((ι → ZMod n) × ι) × κ) ↦
      τ ((b p.2 : A) * x ⟨p.1.1, p.1.2⟩)
    let con := fun x : ScaledSup S ↦ Q *ᵥ c (ScaledSup.toFun x) = 0 ∧
      B *ᵥ c (ScaledSup.toFun x) = 0 ∧
        ∀ l, ScaledSup.toFun x l ∈ Submodule.span ℂ (𝔤 : Set A)
    ∀ 𝔊₀ : ScaledSup Y →L[ℂ] ScaledSup S,
      (∀ w l, ScaledSup.toFun (𝔊₀ w) l =
        ∑ i, (M *ᵥ c (ScaledSup.toFun w)) ((l.site, l.dir), i) • (b i : A)) →
      (∀ w, con (𝔊₀ w)) ∧
      (∀ δ, con δ → ∀ w, c (ScaledSup.toFun δ) ⬝ᵥ (Δ *ᵥ c (ScaledSup.toFun (𝔊₀ w))) =
        ∑ l, τ (ScaledSup.toFun δ l * ScaledSup.toFun w l)) ∧
      ∀ x, con x → (∀ δ, con δ → c (ScaledSup.toFun δ) ⬝ᵥ (Δ *ᵥ c (ScaledSup.toFun x)) = 0) →
        x = 0 := by
  intro c con 𝔊₀ h𝔊₀
  -- the coordinates of a synthesis
  have hc : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : LatticeLink (ι → ZMod n) ι → A),
      (∀ l, x l = ∑ i, v ((l.site, l.dir), i) • (b i : A)) → c x = v := by
    intro v x hx
    funext p
    change τ ((b p.2 : A) * x ⟨p.1.1, p.1.2⟩) = _
    rw [hx]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul,
      PositiveLinearMap.map_mul_eq_ite_of_re (b := b) h𝔤 (fun i j ↦ htr (b i) (b j)) hb,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hspan : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (l : LatticeLink (ι → ZMod n) ι),
      ∑ i, v ((l.site, l.dir), i) • (b i : A) ∈ Submodule.span ℂ (𝔤 : Set A) := fun v l ↦
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (b i).2)
  have hG : ∀ w, c (ScaledSup.toFun (𝔊₀ w)) = M *ᵥ c (ScaledSup.toFun w) := fun w ↦
    hc _ _ (h𝔊₀ w)
  refine ⟨fun w ↦ ⟨?_, ?_, fun l ↦ ?_⟩, fun δ hδ w ↦ ?_, fun x hx hβ ↦ ?_⟩
  · rw [hG, mulVec_mulVec, hQM, zero_mulVec]
  · rw [hG, mulVec_mulVec, hBM, zero_mulVec]
  · rw [h𝔊₀]
    exact hspan _ l
  · rw [hG, hinv _ hδ.1 hδ.2.1, sum_trace_mul_eq_dotProduct_of_mem_span b h𝔤 τ htr hb _ _ hδ.2.2]
    exact (Fintype.sum_equiv (LatticeLink.equivProd.prodCongr (Equiv.refl κ)) _ _
      fun _ ↦ rfl).symm
  · -- the field with the conjugate coordinates
    let y : ScaledSup S := ScaledSup.ofFun S fun l ↦
      ∑ i, star (c (ScaledSup.toFun x)) ((l.site, l.dir), i) • (b i : A)
    have hy : c (ScaledSup.toFun y) = star (c (ScaledSup.toFun x)) := hc _ _ fun _ ↦ rfl
    have h0 := hβ y ⟨by rw [hy, mulVec_star_of_map_starRingEnd_eq hQr, hx.1, star_zero],
      by rw [hy, mulVec_star_of_map_starRingEnd_eq hBr, hx.2.1, star_zero], fun l ↦ hspan _ l⟩
    rw [hy] at h0
    have h1 : c (ScaledSup.toFun x) = 0 := by
      by_contra h
      exact (hpos _ hx.1 hx.2.1 h).ne' h0
    have h2 : ScaledSup.toFun x = ScaledSup.toFun (0 : ScaledSup S) := by
      rw [ScaledSup.toFun_zero]
      funext l
      rw [← PositiveLinearMap.sum_map_mul_smul_of_mem_span (b := b) h𝔤
        (fun i j ↦ htr (b i) (b j)) hb (hx.2.2 l), Pi.zero_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [show τ ((b i : A) * ScaledSup.toFun x l) = 0 from congrFun h1 ((l.site, l.dir), i),
          zero_smul]
    exact (ScaledSup.equiv S).injective h2

include htr hb in
/-- **The constraint of the constrained fields**: the averages `Q c(x)`, the gauge condition
`B c(x)` and the part of `x` off the complex span of `𝔤` are one bounded operator, whose kernel is
the space of the constrained fields. -/
theorem exists_clm_apply_eq_zero_iff_of_trace [FiniteDimensional ℂ A]
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) {n : ℕ} [NeZero n] {ρ₁ ρ₂ P : Type*} [Finite ρ₁]
    [Finite ρ₂] [Fintype P] (Q : Matrix ρ₁ (((ι → ZMod n) × ι) × κ) ℂ)
    (B : Matrix ρ₂ (((ι → ZMod n) × ι) × κ) ℂ)
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) P A) :
    let c := fun (x : LatticeLink (ι → ZMod n) ι → A) (p : ((ι → ZMod n) × ι) × κ) ↦
      τ ((b p.2 : A) * x ⟨p.1.1, p.1.2⟩)
    ∃ G : ScaledSup S →L[ℂ] (ρ₁ → ℂ) × (ρ₂ → ℂ) × (LatticeLink (ι → ZMod n) ι → A),
      ∀ x, G x = 0 ↔ Q *ᵥ c (ScaledSup.toFun x) = 0 ∧ B *ᵥ c (ScaledSup.toFun x) = 0 ∧
        ∀ l, ScaledSup.toFun x l ∈ Submodule.span ℂ (𝔤 : Set A) := by
  let := Fintype.ofFinite ρ₁
  let := Fintype.ofFinite ρ₂
  intro c
  let cl : (LatticeLink (ι → ZMod n) ι → A) →ₗ[ℂ] (((ι → ZMod n) × ι) × κ → ℂ) :=
    { toFun := c
      map_add' := fun x y ↦ funext fun p ↦ by simp only [c, Pi.add_apply, mul_add, map_add]
      map_smul' := fun t x ↦ funext fun p ↦ by
        simp only [c, Pi.smul_apply, mul_smul_comm, map_smul, RingHom.id_apply] }
  let e : (((ι → ZMod n) × ι) × κ → ℂ) →ₗ[ℂ] (LatticeLink (ι → ZMod n) ι → A) :=
    { toFun := fun v l ↦ ∑ i, v ((l.site, l.dir), i) • (b i : A)
      map_add' := fun v w ↦ funext fun l ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun t v ↦ funext fun l ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  refine ⟨(LinearMap.toContinuousLinearMap ((Q.mulVecLin ∘ₗ cl).prod ((B.mulVecLin ∘ₗ cl).prod
    (LinearMap.id - e ∘ₗ cl)))).comp (ScaledSup.equiv S).toContinuousLinearMap, fun x ↦ ?_⟩
  refine Prod.mk_eq_zero.trans (and_congr Iff.rfl (Prod.mk_eq_zero.trans (and_congr Iff.rfl ?_)))
  refine sub_eq_zero.trans (funext_iff.trans (forall_congr' fun l ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩))
  · exact Set.mem_of_eq_of_mem h (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (b i).2))
  · exact (PositiveLinearMap.sum_map_mul_smul_of_mem_span (b := b) h𝔤
      (fun i j ↦ htr (b i) (b j)) hb h).symm

end LatticeGauge.Multiscale
