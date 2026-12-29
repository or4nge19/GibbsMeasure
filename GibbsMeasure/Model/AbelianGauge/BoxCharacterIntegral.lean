/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxCharacterIsometry
public import GibbsMeasure.Model.AbelianGauge.ArrayTiltedLaw

/-!
# Character integrals of the extended tilted laws as tilted values of curvature characters

QED3.tex 31a47c5:4076–4081 ("a curvature character `P = φ_β`. Its polynomial representation is
`e^{i⟨d*β, Â⟩}`; on every sufficiently large torus this equals `e^{i⟨β, F̃⟩}` on the local lift")
and :4089–4090 ("Only the character expectations are passed to weak limits"): the expectation of a
character `φ_β` of the plaquette fields of `ℤ^{n+1}` in the periodic extension of a tilted
curvature law is the tilted functional of the torus reading `boxCurvatureChar r B p β`, on every
torus injective on a box `B` carrying the support of `β`.

* `tiltedValue_smul_one_eq_integral_tilted`, `tiltedValue_arrayTilt_smul_one_eq_integral_tilted`:
  the tilted functional of a complex bosonic integrand `g(F) • 1` is the integral of `g` against
  the tilted curvature law (the complex form of `tiltedValue_algebraMap_eq_integral_tilted`).
* `pairing_periodicExtension_eq_boxPush`, `char_periodicExtension_eq_boxPush`: on a torus
  injective on `B`, `⟨β, ũ⟩ = ⟨β_X, u⟩` and `φ_β(ũ) = φ_{β_X}(u)`, `β_X = boxPush B p β`.
* `integral_char_map_periodicExtension_tilted`: `∫ φ_β d(μ^s ∘ ext⁻¹) = μ^s(φ_{β_X})` on a
  rectangular torus with its array tilt; `eventually_integral_char_eq_tiltedValue_diagTorus`: the
  same on the diagonal tori `D_i` for all large `i`, every strength and every background;
  `eventually_integral_char_eq_tiltedValue_of_tilted_family`: the same for the comparison laws
  `μ i k` in the form of the hypothesis `hrefl` (antiperiodic background).
* `equivFunOnFinite_symm_boxPush_ne_zero`, `exists_integral_char_witness_diagTorus`: the torus
  reading of a nonzero exponent is nonzero (the identity is not about the trivial character).
-/

@[expose] public section

noncomputable section

open Finset CubicalCell CubicalCochain AffineSignedPerm MeasureTheory Matrix

namespace AbelianGauge

/-! ### The tilted functional on complex bosonic integrands -/

section Tilted

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {t : Type*}
  [DecidableEq t] [Fintype t] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × (t ⊕ t))]
  (p : (Fin (n + 1) → ℤ) →+ X) {σ : Fin (n + 1) → Matrix t t ℂ} (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-- **The tilted functional on complex bosonic integrands is the tilted curvature law**
([LP1, eq:slab-tilted-law] for complex observables): for a real character expression `V` and a
measurable `g`, `μ^s(g(F) • 1) = ∫ g d((𝒫 ∘ F⁻¹).tilted (s V))`. -/
theorem tiltedValue_smul_one_eq_integral_tilted (hσ : ∀ μ, (σ μ).IsHermitian) (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ))
    {V : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℝ}
    (hV : ∀ F, AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV F = V F) (s : ℝ)
    {g : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ} (hg : Measurable g) :
    tiltedValue p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r cV s
        (fun c ↦ g (fieldStrength _ r 1 c) • 1) =
      ∫ F, g F ∂(((chamberLaw p σ w ρ M τ r).map (fieldStrength _ r 1)).tilted
        fun F ↦ s * V F) := by
  set ν := (chamberLaw p σ w ρ M τ r).map (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1)
  have hVc : Continuous V := by
    have h : V = fun F ↦ (AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV F).re :=
      funext fun F ↦ by rw [hV, Complex.ofReal_re]
    rw [h]
    exact Complex.continuous_re.comp (BoundedContinuousFunction.continuous _)
  have hE : ∀ F, NormedSpace.exp ((s : ℂ) • AddMonoidAlgebra.lift ℂ _ _
      RandomField.charMonoidHom cV) F = (Real.exp (s * V F) : ℂ) := fun F ↦ by
    rw [BoundedContinuousFunction.exp_apply, BoundedContinuousFunction.smul_apply, hV,
      smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_exp]
  have hZ1 : chamberFunctional p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r 1 ≠ 0 := by
    have h : (1 : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
        ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2 → ℂ)) =
        fun _ ↦ algebraMap ℂ _ 1 := funext fun _ ↦ (map_one _).symm
    rw [h, chamberFunctional_algebraMap_fromBlocks p w ρ M τ r hσ]
    simp only [mul_one]
    exact_mod_cast (integral_photonFermionWeight_pos p σ w ρ M τ hr hσσ hw hρ).ne'
  have hint : ∀ h : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ, Measurable h →
      chamberFunctional p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r
        (fun c ↦ algebraMap ℂ _ (h (fieldStrength _ r 1 c))) =
      (∫ F, h F ∂ν) * chamberFunctional p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r 1 :=
    fun h hh ↦ by
      have e := integral_chamberLaw_eq_chamberFunctional_div p w ρ M τ r hσ
        (fun c ↦ h (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c))
      rw [← integral_map measurable_fieldStrength.aemeasurable hh.aestronglyMeasurable] at e
      rw [e, div_mul_cancel₀ _ hZ1]
  have hnum : (fun c ↦ NormedSpace.exp ((s : ℂ) • AddMonoidAlgebra.lift ℂ _ _
      RandomField.charMonoidHom cV) (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c) •
        (g (fieldStrength _ r 1 c) • (1 : ExteriorAlgebra ℂ
          (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2 → ℂ)))) = fun c ↦ algebraMap ℂ _
            ((Real.exp (s * V (fieldStrength _ r 1 c)) : ℂ) * g (fieldStrength _ r 1 c)) :=
    funext fun c ↦ by rw [hE, smul_smul, Algebra.algebraMap_eq_smul_one]
  have hden : (fun c ↦ NormedSpace.exp ((s : ℂ) • AddMonoidAlgebra.lift ℂ _ _
      RandomField.charMonoidHom cV) (fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c) •
        (1 : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × (t ⊕ t)) ×ₗ Fin 2 → ℂ))) =
      fun c ↦ algebraMap ℂ _ ((Real.exp (s * V (fieldStrength _ r 1 c)) : ℝ) : ℂ) :=
    funext fun c ↦ by rw [hE, Algebra.smul_def, mul_one]
  have hmE : Measurable fun F ↦ Real.exp (s * V F) :=
    Real.measurable_exp.comp (measurable_const.mul hVc.measurable)
  have h1 := hint (fun F ↦ (Real.exp (s * V F) : ℂ) * g F)
    ((Complex.measurable_ofReal.comp hmE).mul hg)
  have h2 := hint (fun F ↦ ((Real.exp (s * V F) : ℝ) : ℂ)) (Complex.measurable_ofReal.comp hmE)
  beta_reduce at h1 h2
  rw [tiltedValue, hnum, hden, h1, h2, mul_div_mul_right _ _ hZ1, integral_tilted,
    integral_complex_ofReal, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun F ↦ ?_)
  beta_reduce
  rw [Complex.real_smul, Complex.ofReal_div, div_mul_eq_mul_div]

/-- **The tilted law of the folded array on complex bosonic integrands**: on a rectangular torus
carrying a cell structure, `μ^s(g(F) • 1)` for the whole-torus array tilt of a real polynomial `O`
is the integral of `g` against the curvature law tilted by the folded array `torusFold O`. -/
theorem tiltedValue_arrayTilt_smul_one_eq_integral_tilted {α : Type*}
    {nf : α → Fin (n + 1) → ℤ} {A : α → ℤ} {W : ℤ} {per : α → ℤ}
    [Fintype (torusWallGroup nf A W per)] [Fintype ((Fin (n + 1) → ℤ) ⧸ frameLattice nf per)]
    [DecidableEq ((Fin (n + 1) → ℤ) ⧸ frameLattice nf per)]
    [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ frameLattice nf per) × SignedPerm (Fin (n + 1))) ×
      (t ⊕ t))]
    (τ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ frameLattice nf per) (Fin (n + 1)) 1 → Circle)
    (hσ : ∀ μ, (σ μ).IsHermitian) (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ))
    {O : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cO F = O F) (s : ℝ)
    {g : (CubicalCell ((Fin (n + 1) → ℤ) ⧸ frameLattice nf per) (Fin (n + 1)) 2 → ℝ) → ℂ}
    (hg : Measurable g) :
    tiltedValue (QuotientAddGroup.mk' (frameLattice nf per)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
        w ρ M τ r (arrayTilt nf A W per 2 cO) s (fun c ↦ g (fieldStrength _ r 1 c) • 1) =
      ∫ F, g F ∂(((chamberLaw (QuotientAddGroup.mk' (frameLattice nf per)) σ w ρ M τ r).map
        (fieldStrength _ r 1)).tilted fun F ↦ s * torusFold A W 2 O F) :=
  tiltedValue_smul_one_eq_integral_tilted _ w ρ M τ hσ hr hσσ hw hρ _
    (lift_arrayTilt_eq_torusFold 2 cO hO) s hg

end Tilted

/-! ### Characters of periodic extensions -/

section Push

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {X : Type*} [AddCommGroup X] [DecidableEq X]
  [Finite X] {p : (Fin (n + 1) → ℤ) →+ X}

/-- **The pairing with a periodic extension is the pairing of the torus reading**: on a torus
injective on `B`, for `β` supported on the cells based in `B`, `⟨β, ũ⟩ = ⟨β_X, u⟩`,
`β_X = boxPush B p β`. -/
theorem pairing_periodicExtension_eq_boxPush (hp : Set.InjOn p B) {k : ℕ}
    {β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k →₀ ℝ} (hβ : ∀ c ∈ β.support, c.site ∈ B)
    (u : CubicalCell X (Fin (n + 1)) k → ℝ) :
    RandomField.pairing β (RandomField.periodicExtension p k u) =
      RandomField.pairing (Finsupp.equivFunOnFinite.symm (boxPush B p β)) u := by
  classical
  have := Fintype.ofFinite X
  have hsub : β.support ⊆ (B ×ˢ (Finset.univ : Finset (Set.powersetCard (Fin (n + 1)) k))).map
      equivProd.symm.toEmbedding := fun c hc ↦
    Finset.mem_map.2 ⟨(c.site, c.dirs), Finset.mem_product.2 ⟨hβ c hc, Finset.mem_univ _⟩, rfl⟩
  rw [RandomField.pairing_apply, Finset.sum_subset hsub fun c _ hc ↦ by
      rw [Finsupp.notMem_support_iff.1 hc, zero_mul],
    Finset.sum_map, Finset.sum_product, RandomField.pairing_eq_sum]
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  exact (sum_boxPush hp β (fun σ a ↦ a * u σ) fun _ ↦ zero_mul _).symm

/-- **The character of a periodic extension is the character of the torus reading**
(QED3.tex 31a47c5:4079–4081, "on every sufficiently large torus this equals `e^{i⟨β, F̃⟩}` on the
local lift"): `φ_β(ũ) = φ_{β_X}(u)` on a torus injective on `B`. -/
theorem char_periodicExtension_eq_boxPush (hp : Set.InjOn p B) {k : ℕ}
    {β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k →₀ ℝ} (hβ : ∀ c ∈ β.support, c.site ∈ B)
    (u : CubicalCell X (Fin (n + 1)) k → ℝ) :
    RandomField.char β (RandomField.periodicExtension p k u) =
      RandomField.char (Finsupp.equivFunOnFinite.symm (boxPush B p β)) u := by
  rw [RandomField.char_apply, RandomField.char_apply, pairing_periodicExtension_eq_boxPush hp hβ]

/-- **The torus reading of a nonzero exponent is nonzero** on a torus injective on `B`. -/
theorem equivFunOnFinite_symm_boxPush_ne_zero (hp : Set.InjOn p B) {k : ℕ}
    {β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k →₀ ℝ} (hβ : ∀ c ∈ β.support, c.site ∈ B)
    (hβ0 : β ≠ 0) : Finsupp.equivFunOnFinite.symm (boxPush B p β) ≠ 0 := by
  obtain ⟨c, hc⟩ := Finsupp.ne_iff.1 hβ0
  intro h
  have e := congrArg (fun f ↦ f ⟨p c.site, c.dirs⟩) h
  simp only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_zero, Pi.zero_apply] at e
  rw [boxPush_apply_of_mem hp β (hβ c (Finsupp.mem_support_iff.2 hc)) _ rfl] at e
  exact hc e

end Push

/-! ### Character integrals of the extended tilted laws -/

section Integral

variable {n : ℕ} {t : Type*} [DecidableEq t] [Fintype t] {σ : Fin (n + 1) → Matrix t t ℂ}
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {r : ℝ}

/-- **The character integrals of the extended tilted law are tilted values of curvature
characters** (QED3.tex 31a47c5:4076–4081 and :4089–4090): on a rectangular torus injective on a
box `B` carrying the support of `β`,
`∫ φ_β d(((𝒫 ∘ F⁻¹).tilted (s torusFold O)) ∘ ext⁻¹) = μ^s(φ_{β_X})`, `φ_{β_X}` the reading
`boxCurvatureChar r B p β` and `μ^s` the tilted functional of the array tilt. -/
theorem integral_char_map_periodicExtension_tilted {α : Type*} {nf : α → Fin (n + 1) → ℤ}
    {A : α → ℤ} {W : ℤ} {per : α → ℤ} [Fintype (torusWallGroup nf A W per)]
    [Fintype ((Fin (n + 1) → ℤ) ⧸ frameLattice nf per)]
    [DecidableEq ((Fin (n + 1) → ℤ) ⧸ frameLattice nf per)]
    [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ frameLattice nf per) × SignedPerm (Fin (n + 1))) ×
      (t ⊕ t))]
    (τ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ frameLattice nf per) (Fin (n + 1)) 1 → Circle)
    (hσ : ∀ μ, (σ μ).IsHermitian) (hr : 0 < r)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ))
    {O : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cO F = O F) (s : ℝ)
    {B : Finset (Fin (n + 1) → ℤ)} (hp : Set.InjOn (QuotientAddGroup.mk' (frameLattice nf per)) B)
    {β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ} (hβ : ∀ c ∈ β.support, c.site ∈ B) :
    ∫ F, RandomField.char β F ∂((((chamberLaw (QuotientAddGroup.mk' (frameLattice nf per)) σ w ρ M
        τ r).map (fieldStrength _ r 1)).tilted fun F ↦ s * torusFold A W 2 O F).map
          (RandomField.periodicExtension (QuotientAddGroup.mk (s := frameLattice nf per)) 2)) =
      tiltedValue (QuotientAddGroup.mk' (frameLattice nf per))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r (arrayTilt nf A W per 2 cO) s
        (boxCurvatureChar r B (QuotientAddGroup.mk' (frameLattice nf per)) β) := by
  rw [integral_map (RandomField.measurable_periodicExtension _ 2).aemeasurable
    (RandomField.char β).continuous.aestronglyMeasurable]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun u ↦
    char_periodicExtension_eq_boxPush hp hβ u)).trans ?_
  exact (tiltedValue_arrayTilt_smul_one_eq_integral_tilted w ρ M τ hσ hr hσσ hw hρ cO hO s
    (RandomField.char _).continuous.measurable).symm

open Classical in
/-- **The character integrals of the extended tilted laws of `D_i`** (QED3.tex 31a47c5:4076–4081
on the diagonal tori `D_i = D(k'ᵢ, 2k'ᵢ, 2k'ᵢ)`): for every finitely supported plaquette exponent
`β` of `ℤ³` with support based in a box `B`, every background `τᵢ` and every strength `s`,
eventually in `i`, `∫ φ_β dμᵢˢ = μᵢˢ(φ_{β_X})`, `μᵢˢ` the periodic extension of the curvature law
of `D_i` tilted by `s` times the folded array of `O` (the laws of the comparison states, with
`τᵢ` their antiperiodic background) and `φ_{β_X} = boxCurvatureChar r B pᵢ β`. Witness:
`exists_integral_char_witness_diagTorus`. -/
theorem eventually_integral_char_eq_tiltedValue_diagTorus {n k' : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (hk' : ∀ᶠ i in Filter.atTop, n i = 2 * k' i)
    {h : ℕ} {A : Fin 3 → ℤ} {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ)
    {r : ℝ} (hr : 0 < r) (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cO F = O F)
    [∀ i, Fintype ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    [∀ i, LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2))]
    [∀ i, Fintype (torusWallGroup diagFrame A (2 * h)
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    (τ : ∀ i, CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) (Fin 3) 1 → Circle)
    {B : Finset (Fin 3 → ℤ)} {β : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ}
    (hβ : ∀ c ∈ β.support, c.site ∈ B) :
    ∀ᶠ i in Filter.atTop, ∀ s : ℝ,
      ∫ F, RandomField.char β F ∂((((chamberLaw (QuotientAddGroup.mk' (frameLattice diagFrame
          ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) pauli w ρ M (τ i)
            r).map (fieldStrength _ r 1)).tilted fun F ↦ s * torusFold A (2 * h) 2 O F).map
              (RandomField.periodicExtension (QuotientAddGroup.mk (s := frameLattice diagFrame
                ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) 2)) =
        tiltedValue (QuotientAddGroup.mk' (frameLattice diagFrame
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (τ i) r
          (arrayTilt diagFrame A (2 * h)
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) s
          (boxCurvatureChar r B (QuotientAddGroup.mk' (frameLattice diagFrame
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) β) := by
  filter_upwards [eventually_injOn_mk_diagTorus hn hk' (Finset.finite_toSet B)] with i hi s
  exact integral_char_map_periodicExtension_tilted w ρ M (τ i) isHermitian_pauli hr
    pauli_mul_add_pauli_mul (fun j ↦ (hw j).ne') ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne cO hO s
    hi hβ

/-- The half sides `nᵢ / 2` of the diagonal tori grow with `nᵢ`. -/
theorem tendsto_two_mul_div_two {n : ℕ → ℕ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun i ↦ 2 * (n i / 2)) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.2 fun b ↦ (Filter.tendsto_atTop_atTop.1 hn (b + 1)).imp
    fun _ hi a ha ↦ by have := hi a ha; omega

open Classical in
/-- **The character integrals of the comparison laws** (QED3.tex 31a47c5:4076–4090; the laws
`μ i k` of the hypothesis `hrefl` of `exists_mem_reflectionPositiveLaws_integral_le_of_fold`):
if, eventually in `i` and for every `k`, `μ i k` is the periodic extension of the curvature law of
`D(nᵢ/2, nᵢ, nᵢ)` with the antiperiodic background, tilted by `t k` times the folded array of
`O`, then for every finitely supported `β` based in a box `B`, eventually in `i`, for every `k`,
`∫ φ_β dμ i k = μᵢ^{t k}(φ_{β_X})`, `φ_{β_X} = boxCurvatureChar r B pᵢ β`. The torus is injective
on `B` for large `i` (`eventually_injOn_mk_diagTorus`); no evenness of `nᵢ` is used. -/
theorem eventually_integral_char_eq_tiltedValue_of_tilted_family {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) {h : ℕ} {A : Fin 3 → ℤ} {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cO F = O F) (t : ℕ → ℝ)
    (μ : ℕ → ℕ → ProbabilityMeasure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ))
    (hμ : ∀ᶠ i in Filter.atTop,
      ∃ (_ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
          ((2 * (n i / 2) : ℕ) : ℤ)))
        (_ : Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)])),
        ∀ k, (μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
          ((((chamberLaw (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) pauli w ρ M
              (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r).map
                (fieldStrength _ r 1)).tilted fun F ↦ t k * torusFold A (2 * h) 2 O F).map
            (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus
              ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) 2)))
    [iQ : ∀ i, Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
      ((2 * (n i / 2) : ℕ) : ℤ))]
    [iL : ∀ i, LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ)
      ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [iW : ∀ i, Fintype (torusWallGroup diagFrame A (2 * h)
      ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)])]
    {B : Finset (Fin 3 → ℤ)} {β : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ}
    (hβ : ∀ c ∈ β.support, c.site ∈ B) :
    ∀ᶠ i in Filter.atTop, ∀ k,
      ∫ F, RandomField.char β F ∂(μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
        tiltedValue (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r
          (arrayTilt diagFrame A (2 * h) ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ),
            ((2 * (n i / 2) : ℕ) : ℤ)] 2 cO) (t k)
          (boxCurvatureChar r B (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) β) := by
  filter_upwards [hμ, eventually_injOn_mk_diagTorus (tendsto_two_mul_div_two hn)
    (k' := fun i ↦ n i / 2) (Filter.Eventually.of_forall fun _ ↦ rfl) (Finset.finite_toSet B)]
    with i hμi hi k
  obtain ⟨jQ, jW, hk⟩ := hμi
  obtain rfl : jQ = iQ i := Subsingleton.elim _ _
  obtain rfl : jW = iW i := Subsingleton.elim _ _
  rw [hk k]
  let : Fintype ((Fin 3 → ℤ) ⧸ frameLattice diagFrame ![2 * ((n i / 2 : ℕ) : ℤ),
    2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)]) := iQ i
  let : LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice diagFrame ![2 * ((n i / 2 : ℕ) : ℤ),
    2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)]) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2)) := iL i
  exact integral_char_map_periodicExtension_tilted w ρ M _ isHermitian_pauli hr
    pauli_mul_add_pauli_mul (fun j ↦ (hw j).ne') ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne cO hO
    (t k) hi hβ

open Classical in
/-- **The character-integral identity on `D_i` is about a nontrivial character**: the unit
exponent of the plaquette `(0; 0, 1)` of `ℤ³` is nonzero, based in the box `{0}`, and its reading
on `D_i` is nonzero for every `i` (`D_i` is injective on a point). -/
theorem exists_integral_char_witness_diagTorus (k' : ℕ → ℕ)
    [∀ i, Finite ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])] :
    ∃ (B : Finset (Fin 3 → ℤ)) (β : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ), β ≠ 0 ∧
      (∀ c ∈ β.support, c.site ∈ B) ∧ ∀ i,
        Finsupp.equivFunOnFinite.symm (boxPush B (QuotientAddGroup.mk' (frameLattice diagFrame
          ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) β) ≠ 0 := by
  refine ⟨{0}, Finsupp.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) 1,
    Finsupp.single_ne_zero.2 one_ne_zero, fun c hc ↦ ?_, fun i ↦
      equivFunOnFinite_symm_boxPush_ne_zero
        (by rw [Finset.coe_singleton]; exact Set.injOn_singleton _ _) (fun c hc ↦ ?_)
        (Finsupp.single_ne_zero.2 one_ne_zero)⟩
  all_goals
    rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hc
    subst hc
    simp [plaquetteEquiv]

end Integral

end AbelianGauge
