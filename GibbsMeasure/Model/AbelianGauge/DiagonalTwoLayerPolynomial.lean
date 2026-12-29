/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalTwoLayerMatrix

/-!
# The two-layer principle on the gauge invariant polynomials

QED3.tex 31a47c5:3420–3448 (the classes `𝒫`, `𝒫₁(c)`, eq:diag-two-layer-gauss), :3554–3555
(the coordinate transport) and :3557–3608 (prop:diag-two-layer-principle), at every coordinate
link plane.

* `AbelianGauge.pairing_eq_twoLayer`: the pairing `⟨δ, F⟩` with an exponent supported on the links
  of the planes `t₀`, `t₀ + 1` and between them splits into the lower spatial, upper spatial and
  temporal parts `(δ₀, δ₁, δ_⊥)` of :3440–3443.
* `pairing_coboundary_twoLayer_lower`, `pairing_coboundary_twoLayer_const`: the gauge invariance
  `d*δ = q 𝔮(Ψ)` at the gauge `λ = a` at the time `t₀` (zero elsewhere) and at `λ = a` at every
  time; these give the lower equation of eq:diag-two-layer-gauss and the sum of its two equations.
* The transport by a signed permutation (`obsIsometry`): composition and inverse
  (`obsIsometry_obsIsometry`, `obsIsometry_one_one`, `obsIsometry_inr_obsIsometry_inr_inv`); for a
  permutation without signs, the links (`cellEquiv_inr_linkEquiv`, `fieldPull_inr_one_apply`), the
  exponents (`pairing_equivMapDomain_cellEquiv_inr`, `obsIsometry_inr_sum_char_smul`), and the
  sites and charges of the substituted monomials
  (`exists_mem_of_coverCoeff_map_coverIsometry_ne_zero`,
  `chargePairing_eq_of_coverCoeff_map_coverIsometry_ne_zero`).
* `exists_mem_diagTorus_smul_not_mem`: `D_i` has no lattice symmetry taking `e₀` to `± e₂`, so the
  coordinate transport moves the insertions, not the law.
* `obsReflect_mirror_obsIsometry_inr`, `twoLayer_support_inr_inv`, `twoLayer_sites_inr_inv`,
  `twoLayer_gauge_inr_inv`, `obsIsometry_inr_sigma_char_smul`: a polynomial of `𝒫₁` at the link
  plane `x_ν = t₀ + ½` is the transport `π Y'` of a polynomial `Y'` of `𝒫₁` at the time link plane,
  and `Θ_c (π Y') = π (Θ_{t₀ + ½} Y')`.
* `diag_two_layer_principle_time`: reduction at the time link planes for the transports `π Y`.
* `diag_two_layer_principle`: **[QED3, prop:diag-two-layer-principle]** at every coordinate link
  plane, for every `Y ∈ 𝒫₁(c)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge RandomField
open scoped ComplexConjugate

namespace AbelianGauge

open ExteriorAlgebra

/-- The temporal links `(t₀, y) → (t₀ + 1, y)` over distinct sites are distinct. -/
theorem injective_linkEquiv_cons_zero (t₀ : ℤ) :
    Function.Injective fun y : Fin 2 → ℤ ↦
      (linkEquiv ((Fin.cons t₀ y : Fin 3 → ℤ), (0 : Fin 3)) : CubicalCell (Fin 3 → ℤ) (Fin 3) 1) :=
  fun y y' h ↦ by
    have h' := linkEquiv.injective h
    simp only [Prod.mk.injEq, Fin.cons_inj, true_and, and_true] at h'
    exact h'

/-- The copies `(t, y) → (t, y + e_μ)` at one time of distinct spatial links are distinct. -/
theorem injective_linkEquiv_cons_succ (t : ℤ) :
    Function.Injective fun p : (Fin 2 → ℤ) × Fin 2 ↦
      (linkEquiv ((Fin.cons t p.1 : Fin 3 → ℤ), p.2.succ) : CubicalCell (Fin 3 → ℤ) (Fin 3) 1) :=
  fun p p' h ↦ by
    have h' := linkEquiv.injective h
    simp only [Prod.mk.injEq, Fin.cons_inj, Fin.succ_inj, true_and] at h'
    exact Prod.ext h'.1 h'.2

section Exponent

variable {S : Type*} [Fintype S]

/-- **The pairing with a two-layer exponent** (QED3.tex 31a47c5:3440–3443, the exponent
`(δ₀, δ₁, δ_⊥)` of `Y = e^{iδÂ}Ψ` on the lower spatial, upper spatial and temporal links): if every
link of the support of `δ` is a lower copy `(t₀, y) → (t₀, y + e_μ)` or an upper copy
`(t₀ + 1, y) → (t₀ + 1, y + e_μ)` of a link `L σ = (y, μ)`, or a temporal link
`(t₀, y) → (t₀ + 1, y)`, then for every `F`, `⟨δ, F⟩ = ⟨δ₁, F₁⟩ + ⟨δ₀, F₀⟩ + ⟨δ_⊥, F_⊥⟩`, with
`δ₀ σ`, `δ₁ σ` the values of `δ` at the lower and upper copies of `L σ` and `δ_⊥ y` its value at
the temporal link over `y`. -/
theorem pairing_eq_twoLayer (t₀ : ℤ) {L : S → (Fin 2 → ℤ) × Fin 2} (hL : Function.Injective L)
    {δ : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 →₀ ℝ}
    (hδ : ∀ b ∈ δ.support, (∃ σ, b = linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)) ∨
      (∃ σ, b = linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)) ∨
        ∃ y, b = linkEquiv (Fin.cons t₀ y, 0))
    (F : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) :
    pairing δ F =
      inner ℝ (WithLp.toLp 2 fun σ ↦ δ (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)))
          (WithLp.toLp 2 fun σ ↦ F (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ))) +
        inner ℝ (WithLp.toLp 2 fun σ ↦ δ (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)))
          (WithLp.toLp 2 fun σ ↦ F (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ))) +
        pairing (δ.comapDomain _ (injective_linkEquiv_cons_zero t₀).injOn)
          (fun y ↦ F (linkEquiv (Fin.cons t₀ y, 0))) := by
  classical
  have htm := injective_linkEquiv_cons_zero t₀
  have hup : Set.InjOn (fun σ ↦ (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ) :
      CubicalCell (Fin 3 → ℤ) (Fin 3) 1)) (Finset.univ : Finset S) :=
    fun x _ y _ h ↦ (injective_linkEquiv_cons_succ (t₀ + 1)).comp hL h
  have hlo : Set.InjOn (fun σ ↦ (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ) :
      CubicalCell (Fin 3 → ℤ) (Fin 3) 1)) (Finset.univ : Finset S) :=
    fun x _ y _ h ↦ (injective_linkEquiv_cons_succ t₀).comp hL h
  have hin : ∀ x y : S → ℝ, inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ S) (WithLp.toLp 2 y) =
      ∑ σ, x σ * y σ := fun x y ↦ by
    simp [PiLp.inner_apply, mul_comm]
  have hsub : δ.support ⊆ Finset.univ.image (fun σ ↦ (linkEquiv (Fin.cons (t₀ + 1) (L σ).1,
      (L σ).2.succ) : CubicalCell (Fin 3 → ℤ) (Fin 3) 1)) ∪
      Finset.univ.image (fun σ ↦ (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ) :
        CubicalCell (Fin 3 → ℤ) (Fin 3) 1)) ∪
      (δ.support.preimage _ htm.injOn).image (fun y : Fin 2 → ℤ ↦
        (linkEquiv ((Fin.cons t₀ y : Fin 3 → ℤ), (0 : Fin 3)) :
          CubicalCell (Fin 3 → ℤ) (Fin 3) 1)) := by
    intro b hb
    rcases hδ b hb with ⟨σ, rfl⟩ | ⟨σ, rfl⟩ | ⟨y, rfl⟩
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ)))
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ)))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_preimage.2 hb))
  have hd1 : Disjoint (Finset.univ.image (fun σ ↦ (linkEquiv (Fin.cons (t₀ + 1) (L σ).1,
      (L σ).2.succ) : CubicalCell (Fin 3 → ℤ) (Fin 3) 1)))
      (Finset.univ.image (fun σ ↦ (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ) :
        CubicalCell (Fin 3 → ℤ) (Fin 3) 1))) := by
    refine Finset.disjoint_left.2 fun b hb hb' ↦ ?_
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨σ', -, h⟩ := Finset.mem_image.1 hb'
    have h' := congrArg (fun p : (Fin 3 → ℤ) × Fin 3 ↦ p.1 0) (linkEquiv.injective h)
    simp at h'
  have hd2 : Disjoint (Finset.univ.image (fun σ ↦ (linkEquiv (Fin.cons (t₀ + 1) (L σ).1,
      (L σ).2.succ) : CubicalCell (Fin 3 → ℤ) (Fin 3) 1)) ∪
      Finset.univ.image (fun σ ↦ (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ) :
        CubicalCell (Fin 3 → ℤ) (Fin 3) 1)))
      ((δ.support.preimage _ htm.injOn).image (fun y : Fin 2 → ℤ ↦
        (linkEquiv ((Fin.cons t₀ y : Fin 3 → ℤ), (0 : Fin 3)) :
          CubicalCell (Fin 3 → ℤ) (Fin 3) 1))) := by
    refine Finset.disjoint_left.2 fun b hb hb' ↦ ?_
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hb'
    rcases Finset.mem_union.1 hb with hb | hb <;> obtain ⟨σ, -, h⟩ := Finset.mem_image.1 hb <;>
      exact Fin.succ_ne_zero _ (congrArg Prod.snd (linkEquiv.injective h))
  rw [pairing_apply, pairing_apply, Finsupp.comapDomain_support,
    Finset.sum_subset (f := fun b ↦ δ b * F b) hsub fun b _ hb ↦ by
      rw [Finsupp.notMem_support_iff.1 hb, zero_mul],
    Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_image hup, Finset.sum_image hlo,
    Finset.sum_image fun x _ y _ h ↦ htm h, hin, hin]
  simp only [Finsupp.comapDomain_apply]

/-- **The lower equation of eq:diag-two-layer-gauss from the gauge invariance** (QED3.tex
31a47c5:3444–3448): at the gauge `λ` equal to `a` at the time `t₀` and to `0` at the other times,
`⟨δ, dλ⟩ = ⟨δ₀, d_s a⟩ - ⟨δ_⊥, a⟩` for an exponent `δ` of the two layers
(`pairing_eq_twoLayer`). -/
theorem pairing_coboundary_twoLayer_lower (t₀ : ℤ) {L : S → (Fin 2 → ℤ) × Fin 2}
    (hL : Function.Injective L) {δ : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 →₀ ℝ}
    (hδ : ∀ b ∈ δ.support, (∃ σ, b = linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)) ∨
      (∃ σ, b = linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)) ∨
        ∃ y, b = linkEquiv (Fin.cons t₀ y, 0))
    (a : (Fin 2 → ℤ) → ℝ) :
    pairing δ (coboundary (fun i ↦ Pi.single i 1) 0 fun v ↦
        if (vertexEquiv.symm v) 0 = t₀ then a (Fin.tail (vertexEquiv.symm v)) else 0) =
      inner ℝ (WithLp.toLp 2 fun σ ↦ δ (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)))
          (WithLp.toLp 2 (linkGradient L a)) -
        pairing (δ.comapDomain _ (injective_linkEquiv_cons_zero t₀).injOn) a := by
  rw [pairing_eq_twoLayer t₀ hL hδ]
  have h1 : (WithLp.toLp 2 fun σ ↦
      coboundary (fun i : Fin 3 ↦ (Pi.single i 1 : Fin 3 → ℤ)) 0 (fun v ↦
      if (vertexEquiv.symm v) 0 = t₀ then a (Fin.tail (vertexEquiv.symm v)) else 0)
        (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)) : EuclideanSpace ℝ S) = 0 := by
    ext σ
    rw [PiLp.toLp_apply, coboundary_zero_apply, Fin.cons_add_single_succ]
    simp only [Equiv.symm_apply_apply, Fin.cons_zero, Fin.tail_cons]
    simp
  have h0 : (WithLp.toLp 2 fun σ ↦
      coboundary (fun i : Fin 3 ↦ (Pi.single i 1 : Fin 3 → ℤ)) 0 (fun v ↦
      if (vertexEquiv.symm v) 0 = t₀ then a (Fin.tail (vertexEquiv.symm v)) else 0)
        (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)) : EuclideanSpace ℝ S) =
      WithLp.toLp 2 (linkGradient L a) := by
    congr 1
    funext σ
    rw [coboundary_zero_apply, Fin.cons_add_single_succ]
    simp only [Equiv.symm_apply_apply, Fin.cons_zero, Fin.tail_cons]
    simp [linkGradient]
  have ht : (fun y ↦ coboundary (fun i : Fin 3 ↦ (Pi.single i 1 : Fin 3 → ℤ)) 0 (fun v ↦
      if (vertexEquiv.symm v) 0 = t₀ then a (Fin.tail (vertexEquiv.symm v)) else 0)
        (linkEquiv ((Fin.cons t₀ y : Fin 3 → ℤ), (0 : Fin 3)))) = -a := by
    funext y
    rw [coboundary_zero_apply, Fin.cons_add_single_zero]
    simp only [Equiv.symm_apply_apply, Fin.cons_zero, Fin.tail_cons]
    simp
  rw [h1, h0, ht, inner_zero_right, zero_add, sub_eq_add_neg]
  simp only [pairing_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- **The sum of the two equations of eq:diag-two-layer-gauss from the gauge invariance**
(QED3.tex 31a47c5:3444–3448): at the gauge `λ` equal to `a` at every time,
`⟨δ, dλ⟩ = ⟨δ₀ + δ₁, d_s a⟩` for an exponent `δ` of the two layers (`pairing_eq_twoLayer`; the
temporal links see `dλ = 0`). -/
theorem pairing_coboundary_twoLayer_const (t₀ : ℤ) {L : S → (Fin 2 → ℤ) × Fin 2}
    (hL : Function.Injective L) {δ : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 →₀ ℝ}
    (hδ : ∀ b ∈ δ.support, (∃ σ, b = linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)) ∨
      (∃ σ, b = linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)) ∨
        ∃ y, b = linkEquiv (Fin.cons t₀ y, 0))
    (a : CubicalCell (Fin 2 → ℤ) (Fin 2) 0 → ℝ) :
    pairing δ (coboundary (fun i ↦ Pi.single i 1) 0 fun v ↦
        a (vertexEquiv (Fin.tail (vertexEquiv.symm v)))) =
      inner ℝ ((WithLp.toLp 2 fun σ ↦ δ (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ))) +
          WithLp.toLp 2 fun σ ↦ δ (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)))
        (linkCoboundary 0 (fun σ ↦ linkEquiv (L σ)) a) := by
  rw [pairing_eq_twoLayer t₀ hL hδ]
  have hc : ∀ t : ℤ, (WithLp.toLp 2 fun σ ↦
      coboundary (fun i : Fin 3 ↦ (Pi.single i 1 : Fin 3 → ℤ)) 0 (fun v ↦
      a (vertexEquiv (Fin.tail (vertexEquiv.symm v))))
        (linkEquiv (Fin.cons t (L σ).1, (L σ).2.succ)) : EuclideanSpace ℝ S) =
      linkCoboundary 0 (fun σ ↦ linkEquiv (L σ)) a := fun t ↦ by
    ext σ
    rw [PiLp.toLp_apply]
    change _ = coboundary (fun i : Fin 2 ↦ Pi.single i 1) 0 a (linkEquiv (L σ))
    generalize L σ = p
    obtain ⟨y, μ⟩ := p
    rw [coboundary_zero_apply, coboundary_zero_apply, Fin.cons_add_single_succ]
    simp only [Equiv.symm_apply_apply, Fin.tail_cons]
  have ht : (fun y ↦ coboundary (fun i : Fin 3 ↦ (Pi.single i 1 : Fin 3 → ℤ)) 0 (fun v ↦
      a (vertexEquiv (Fin.tail (vertexEquiv.symm v))))
        (linkEquiv ((Fin.cons t₀ y : Fin 3 → ℤ), (0 : Fin 3)))) = 0 := by
    funext y
    rw [coboundary_zero_apply, Fin.cons_add_single_zero]
    simp only [Equiv.symm_apply_apply, Fin.tail_cons]
    simp
  rw [hc, hc, ht, inner_add_left]
  simp only [pairing_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  ring

end Exponent

/-! ### The transport of the observables by a signed permutation -/

section Transport

variable {n : ℕ} {s : Type*}

/-- **The isometries of the cover generators compose as the isometries**: `g (h q) = (g h) q`. -/
theorem coverGenIsometry_coverGenIsometry (g h : AffineSignedPerm (Fin (n + 1)))
    (q : CoverGen n s) :
    coverGenIsometry g (coverGenIsometry h q) = coverGenIsometry (g * h) q := by
  refine ofLex.injective ?_
  simp only [ofLex_coverGenIsometry, mul_smul, SemidirectProduct.mul_right, mul_assoc]

/-- **The identity isometry fixes the cover generators.** -/
theorem coverGenIsometry_one : coverGenIsometry (n := n) (s := s) 1 = Equiv.refl _ :=
  Equiv.ext fun q ↦ ofLex.injective (by simp)

variable [Fintype s]

/-- **The spin substitutions compose as the matrices**: `ℓ_{A, B} ∘ ℓ_{A', B'} = ℓ_{A A', B B'}`. -/
theorem coverSpin_comp_coverSpin (A B A' B' : Matrix s s ℂ) :
    (coverSpin (n := n) A B).comp (coverSpin A' B') = coverSpin (A * A') (B * B') := by
  refine Finsupp.lhom_ext fun q a ↦ ?_
  obtain ⟨⟨⟨x, α⟩, i⟩, rfl⟩ := toLex.surjective q
  rw [LinearMap.comp_apply, coverSpin_single, coverSpin_single, map_smul, map_sum]
  simp only [map_smul, coverSpin_single, ofLex_toLex, one_smul]
  rw [sum_smul_sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  congr 1
  fin_cases i <;> simp [Matrix.mul_apply]

/-- **The identity spin substitution.** -/
theorem coverSpin_one_one [DecidableEq s] :
    coverSpin (n := n) (1 : Matrix s s ℂ) 1 = LinearMap.id := by
  refine Finsupp.lhom_ext fun q a ↦ ?_
  rw [coverSpin_single, LinearMap.id_apply]
  have h : ∀ β, ((if (ofLex q).2 = 0 then (1 : Matrix s s ℂ) β (ofLex q).1.2
      else (1 : Matrix s s ℂ) β (ofLex q).1.2) •
        Finsupp.single (toLex (((ofLex q).1.1, β), (ofLex q).2)) (1 : ℂ)) =
      if β = (ofLex q).1.2 then Finsupp.single q 1 else 0 := fun β ↦ by
    rw [ite_self, Matrix.one_apply]
    split_ifs with hβ
    · subst hβ
      simp
    · rw [zero_smul]
  rw [Finset.sum_congr rfl fun β _ ↦ h β, Finset.sum_ite_eq' Finset.univ,
    ite_eq_left (Finset.mem_univ _), Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **The transports of the generators compose**:
`ℓ_{g, S, S'} ∘ ℓ_{h, T, T'} = ℓ_{g h, S T, T' S'}`. -/
theorem coverIsometry_comp_coverIsometry (g h : AffineSignedPerm (Fin (n + 1)))
    (S₁ S₁' T₁ T₁' : Matrix s s ℂ) :
    (coverIsometry g S₁ S₁').comp (coverIsometry h T₁ T₁') =
      coverIsometry (g * h) (S₁ * T₁) (T₁' * S₁') := by
  have hc := lmapDomain_comp_coverSpin (s := s) (coverGenIsometry g)
    (fun x ↦ (g • x.1, g.right * x.2)) (fun _ ↦ rfl) T₁'ᵀ T₁
  have hg : (coverGenIsometry (n := n) (s := s) g ∘ coverGenIsometry h) =
      coverGenIsometry (g * h) := funext fun q ↦ coverGenIsometry_coverGenIsometry g h q
  rw [coverIsometry, coverIsometry, coverIsometry, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc (Finsupp.lmapDomain ℂ ℂ (coverGenIsometry h)), hc,
    LinearMap.comp_assoc, ← Finsupp.lmapDomain_comp, hg, ← LinearMap.comp_assoc,
    coverSpin_comp_coverSpin, transpose_mul]

/-- **The transports of the observables compose**: `g (h F) = (g h) F` with the spin matrices
`(S T, T' S')`. -/
theorem obsIsometry_obsIsometry (g h : AffineSignedPerm (Fin (n + 1)))
    (S₁ S₁' T₁ T₁' : Matrix s s ℂ)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    obsIsometry g S₁ S₁' (obsIsometry h T₁ T₁' F) =
      obsIsometry (g * h) (S₁ * T₁) (T₁' * S₁') F := by
  funext Â
  rw [obsIsometry_apply, obsIsometry_apply, obsIsometry_apply, fieldPull_mul,
    ← coverIsometry_comp_coverIsometry, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]

/-- **The identity transport.** -/
theorem obsIsometry_one_one [DecidableEq s]
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    obsIsometry 1 (1 : Matrix s s ℂ) 1 F = F := by
  have hc : coverIsometry (n := n) (1 : AffineSignedPerm (Fin (n + 1))) (1 : Matrix s s ℂ) 1 =
      LinearMap.id := by
    rw [coverIsometry, transpose_one, coverSpin_one_one, LinearMap.id_comp, coverGenIsometry_one,
      Equiv.coe_refl, Finsupp.lmapDomain_id]
  funext Â
  rw [obsIsometry_apply, fieldPull_one, hc, ExteriorAlgebra.map_id, AlgHom.id_apply]

/-- **The transport by `π` undoes the transport by `π⁻¹`** for a unitary spin matrix `U`:
`π (π⁻¹ F) = F`, with the spin matrices `(U, Uᴴ)` and `(Uᴴ, U)`. -/
theorem obsIsometry_inr_obsIsometry_inr_inv [DecidableEq s] (π : SignedPerm (Fin (n + 1)))
    {U : Matrix s s ℂ} (hUU : U * Uᴴ = 1)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    obsIsometry (SemidirectProduct.inr π) U Uᴴ (obsIsometry (SemidirectProduct.inr π⁻¹) Uᴴ U F) =
      F := by
  rw [obsIsometry_obsIsometry, ← map_mul, mul_inv_cancel, map_one, hUU]
  exact obsIsometry_one_one F

/-- **The transport by the identity permutation with the identity spin matrices.** -/
theorem obsIsometry_inr_one_one [DecidableEq s]
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    obsIsometry (SemidirectProduct.inr (1 : SignedPerm (Fin (n + 1)))) (1 : Matrix s s ℂ)
      (1 : Matrix s s ℂ)ᴴ F = F := by
  rw [map_one, conjTranspose_one]
  exact obsIsometry_one_one F

end Transport

/-! ### Unsigned permutations on the links, the exponents and the monomials -/

section Unsigned

variable {n : ℕ}

/-- **An unsigned permutation moves the links without orientation signs**:
`π* F (c) = F (π c)` on the links, for `π` without signs (`π.left = 1`). -/
theorem fieldPull_inr_one_apply {R : Type*} [CommRing R] {π : SignedPerm (Fin (n + 1))}
    (hπ : π.left = 1) (F : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → R)
    (c : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1) :
    fieldPull (SemidirectProduct.inr π) 1 F c = F (cellEquiv (SemidirectProduct.inr π) 1 c) := by
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective c
  have hs : (signs (SemidirectProduct.inr π : AffineSignedPerm (Fin (n + 1))) ν : ℤˣ) = 1 := by
    simp [signs_inr, SignedPerm.signs, hπ]
  rw [fieldPull_apply, linkEquiv_apply]
  simp only [Set.powersetCard.val_ofCard, orientation, Finset.prod_singleton, lt_irrefl,
    false_and, ite_false, mul_one, hs, Units.val_one, Int.cast_one, one_mul]

/-- **The pairing with the pushed exponent is the pairing with the pulled field**:
`⟨π δ, F⟩ = ⟨δ, π* F⟩` on the links, for `π` without signs. -/
theorem pairing_equivMapDomain_cellEquiv_inr {π : SignedPerm (Fin (n + 1))} (hπ : π.left = 1)
    (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℝ)
    (F : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    pairing (Finsupp.equivMapDomain (cellEquiv (SemidirectProduct.inr π) 1) β) F =
      pairing β (fieldPull (SemidirectProduct.inr π) 1 F) := by
  simp only [pairing, Finsupp.sum_equivMapDomain, fieldPull_inr_one_apply hπ]

/-- **An unsigned permutation on a link**: `π (x; μ) = (π x; π μ)`. -/
theorem cellEquiv_inr_linkEquiv {π : SignedPerm (Fin (n + 1))} (hπ : π.left = 1)
    (x : Fin (n + 1) → ℤ) (μ : Fin (n + 1)) :
    cellEquiv (SemidirectProduct.inr π) 1 (linkEquiv (x, μ)) = linkEquiv (π • x, π.right μ) := by
  have hc : cornerShift (SemidirectProduct.inr π : AffineSignedPerm (Fin (n + 1))) {μ} = 0 := by
    rw [cornerShift_singleton, ite_eq_right]
    intro h
    simp [signs_inr, SignedPerm.signs, hπ] at h
  rw [cellEquiv_apply, linkEquiv_apply, linkEquiv_apply]
  refine CubicalCell.ext ?_ (Subtype.ext ?_)
  · simp only [Set.powersetCard.val_ofCard, hc, sub_zero, AffineSignedPerm.inr_smul]
  · simp [Set.powersetCard.val_map, Set.powersetCard.val_ofCard, dirs_inr, SignedPerm.dirs]

variable {s : Type*} [Fintype s]

/-- **The transport of a character polynomial** by an unsigned permutation `π`:
`π (∑_a b_a e^{i⟨β_a, Â⟩} x_a) = ∑_a b_a e^{i⟨π β_a, Â⟩} ℓ_π x_a`. -/
theorem obsIsometry_inr_sum_char_smul {π : SignedPerm (Fin (n + 1))} (hπ : π.left = 1)
    (S₁ S₁' : Matrix s s ℂ) {ι : Type*} (I : Finset ι) (b : ι → ℂ)
    (β : ι → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℝ)
    (x : ι → ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    obsIsometry (SemidirectProduct.inr π) S₁ S₁'
        (fun Â ↦ ∑ a ∈ I, b a • (RandomField.char (β a) Â • x a)) =
      fun Â ↦ ∑ a ∈ I, b a • (RandomField.char
        (Finsupp.equivMapDomain (cellEquiv (SemidirectProduct.inr π) 1) (β a)) Â •
          ExteriorAlgebra.map (coverIsometry (SemidirectProduct.inr π) S₁ S₁') (x a)) := by
  funext Â
  rw [obsIsometry_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, map_smul, RandomField.char_apply, RandomField.char_apply,
    pairing_equivMapDomain_cellEquiv_inr hπ]

variable [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]

omit [Fintype s] in
/-- The coefficient `a_Ψ(x)` is the coordinate of `x` in the basis of ordered monomials. -/
theorem coverCoeff_eq_repr (Ψ : Finset (CoverGen n s)) (x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    coverCoeff Ψ x =
      (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ _).ExteriorAlgebra.repr x Ψ :=
  rfl

/-- **The substituted monomial lives on the transported sites**: every generator of a monomial
`Φ` with a nonzero coefficient in `ℓ_g Ψ` sits at the image `(g x, R σ)` of the chamber site of a
generator of `Ψ` (the spin substitution changes only the spin labels). -/
theorem exists_mem_of_coverCoeff_map_coverIsometry_ne_zero (g : AffineSignedPerm (Fin (n + 1)))
    (S₁ S₁' : Matrix s s ℂ) {Ψ Φ : Finset (CoverGen n s)}
    (hΦ : coverCoeff Φ (ExteriorAlgebra.map (coverIsometry g S₁ S₁')
      ((Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ _).ExteriorAlgebra Ψ)) ≠ 0)
    {q' : CoverGen n s} (hq' : q' ∈ Φ) :
    ∃ q ∈ Ψ, (ofLex q').1.1 = (g • (ofLex q).1.1.1, g.right * (ofLex q).1.1.2) := by
  classical
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hfix : ExteriorAlgebra.map (coverScale fun q ↦
      if ∃ q₀ ∈ Ψ, (ofLex q).1.1 = (ofLex q₀).1.1 then (1 : ℂ) else 0)
      ((Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ _).ExteriorAlgebra Ψ) =
      (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ _).ExteriorAlgebra Ψ := by
    refine ext_coverCoeff fun T ↦ ?_
    rw [coverCoeff_map_coverScale_ite]
    split_ifs with hT
    · rfl
    · simp only [not_forall] at hT
      obtain ⟨q, hq, hq'⟩ := hT
      have hTΨ : T ≠ Ψ := fun h ↦ hq' ⟨q, h ▸ hq, rfl⟩
      simp [coverCoeff, Ne.symm hTΨ]
  have hw : ∀ (q : CoverGen n s) (β : s),
      (fun q ↦ if ∃ q₀ ∈ Ψ, (ofLex q).1.1 = (g • (ofLex q₀).1.1.1, g.right * (ofLex q₀).1.1.2)
        then (1 : ℂ) else 0) (coverGenIsometry g (toLex (((ofLex q).1.1, β), (ofLex q).2))) =
      (fun q ↦ if ∃ q₀ ∈ Ψ, (ofLex q).1.1 = (ofLex q₀).1.1 then (1 : ℂ) else 0) q :=
    fun q β ↦ by
      refine if_congr (exists_congr fun q₀ ↦ and_congr_right fun _ ↦ ?_) rfl rfl
      simp only [ofLex_coverGenIsometry, ofLex_toLex, Prod.mk.injEq, smul_left_cancel_iff,
        mul_right_inj]
      exact Prod.ext_iff.symm
  have key := congrArg (coverCoeff Φ) (map_coverScale_map_coverIsometry g S₁ S₁'
    (w := fun q ↦ if ∃ q₀ ∈ Ψ, (ofLex q).1.1 = (g • (ofLex q₀).1.1.1, g.right * (ofLex q₀).1.1.2)
      then (1 : ℂ) else 0)
    (w' := fun q ↦ if ∃ q₀ ∈ Ψ, (ofLex q).1.1 = (ofLex q₀).1.1 then (1 : ℂ) else 0) hw
    ((Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ _).ExteriorAlgebra Ψ))
  rw [hfix, coverCoeff_map_coverScale_ite, ite_eq_right (fun h ↦ ?_)] at key
  · exact hΦ key.symm
  · obtain ⟨q₀, hq₀, hq₀'⟩ := h q' hq'
    exact hno q₀ hq₀ hq₀'

/-- **The substituted monomial carries the transported charge**: a monomial `Φ` with a nonzero
coefficient in `ℓ_g Ψ` has `⟨λ, 𝔮(Φ)⟩ = ⟨g* λ, 𝔮(Ψ)⟩` for every real gauge `λ`
(`coverCoeff_map_coverIsometry_mul_toCircle` at every period `r`). -/
theorem chargePairing_eq_of_coverCoeff_map_coverIsometry_ne_zero
    (g : AffineSignedPerm (Fin (n + 1))) (S₁ S₁' : Matrix s s ℂ) {Ψ Φ : Finset (CoverGen n s)}
    (hΦ : coverCoeff Φ (ExteriorAlgebra.map (coverIsometry g S₁ S₁')
      ((Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ _).ExteriorAlgebra Ψ)) ≠ 0)
    (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ) :
    chargePairing l Φ = chargePairing (fieldPull g 0 l) Ψ := by
  classical
  by_contra hne
  have hD : chargePairing l Φ - chargePairing (fieldPull g 0 l) Ψ ≠ 0 := sub_ne_zero.2 hne
  set D := chargePairing l Φ - chargePairing (fieldPull g 0 l) Ψ with hDdef
  have hr : (2 * |D| : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (abs_ne_zero.2 hD)
  set B := (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ _).ExteriorAlgebra Ψ
  set c : ℂ := (AddCircle.toCircle (chargePairing (fieldPull g 0 l) Ψ : AddCircle (2 * |D|)) : ℂ)
  have hcoef : ∀ Ψ' : Finset (CoverGen n s), coverCoeff Ψ' B = if Ψ = Ψ' then 1 else 0 :=
    fun Ψ' ↦ by simp [B, coverCoeff, Finsupp.single_apply]
  have key := coverCoeff_map_coverIsometry_mul_toCircle g S₁ S₁' (r := 2 * |D|) l (x := B)
    (x' := c • B) (fun Ψ' ↦ by
      rw [map_smul, smul_eq_mul, hcoef]
      split_ifs with h
      · rw [← h, one_mul, mul_one]
      · rw [zero_mul, mul_zero]) Φ
  rw [map_smul, map_smul, smul_eq_mul, mul_comm c] at key
  have hcc := mul_left_cancel₀ hΦ key
  have hcirc := AddCircle.injective_toCircle hr (Circle.ext hcc)
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hcirc
  obtain ⟨k, hk⟩ := hcirc
  rw [← hDdef, zsmul_eq_mul] at hk
  have habs := congrArg abs hk
  rw [abs_mul, abs_mul, abs_two, abs_abs] at habs
  have hpos : 0 < |D| := abs_pos.2 hD
  have h1 : |(k : ℝ)| * 2 = 1 :=
    mul_right_cancel₀ hpos.ne' (by rw [one_mul, mul_assoc]; exact habs)
  have h2 : ((|k| * 2 : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h3 : |k| * 2 = 1 := by exact_mod_cast h2
  omega

end Unsigned

/-! ### The coordinate transport at `D_i` -/

/-- **`D(k', 2k', 2k')` has no lattice symmetry taking the first coordinate to the third**: for
every signed permutation `π` with `π e₀ = ± e₂` and `k' > 0`, the period `v = k' (e₀ - e₁)` of
`D_i` has `π v ∉ D_i` (`(π v)₂ = ± k'`). So the coordinate transport of
prop:diag-two-layer-principle (QED3.tex 31a47c5:3554–3555) is not a symmetry of the law `μ_i^t`:
it moves the insertions (`obsIsometry`, prop:diag-coordinate-insertions :3114–3115, :3213–3214),
and the amplification theorem, which needs only the coordinate bound, applies to them at `D_i`
(`diag_two_layer_principle`). -/
theorem exists_mem_diagTorus_smul_not_mem {k' : ℤ} (hk : 0 < k') (π : SignedPerm (Fin 3))
    (hπ : π.right 0 = 2) :
    ∃ v ∈ diagTorus k' (2 * k') (2 * k'), π • v ∉ diagTorus k' (2 * k') (2 * k') := by
  refine ⟨k' • (Pi.single 0 1 - Pi.single 1 1), mem_diagTorus.2 ⟨⟨1, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩⟩, ?_⟩
  · simp [two_mul]
  · simp
  · simp
  · intro hmem
    have h2 := (mem_diagTorus.1 hmem).2.2
    have hr : π.right⁻¹ 2 = 0 := Equiv.Perm.inv_eq_iff_eq.2 hπ.symm
    rw [SignedPerm.smul_apply, hr] at h2
    have hv : (k' • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ) 0 = k' := by
      simp
    rw [hv] at h2
    rcases Int.units_eq_one_or (π.left 2) with h' | h' <;> rw [h'] at h2 <;>
      simp only [one_smul, Units.neg_smul, dvd_neg] at h2 <;>
      have := Int.le_of_dvd hk h2 <;> omega

/-- **The Grassmann reflection in a coordinate link plane is the transport of the time
reflection**: for `π` without signs with `π e₀ = e_ν` and a unitary spin intertwiner `U`
(`U γ_v Uᴴ = γ_{π v}`), `Θ_{x_ν = c/2} (π F) = π (Θ_{x₀ = c/2} F)`
(`obsReflect_obsIsometry_unitary`, `coordMoveAff_coordMoveConj`,
`conjTranspose_mul_mul_of_spinIntertwiner`). -/
theorem obsReflect_mirror_obsIsometry_inr {π : SignedPerm (Fin 3)} (hπ : π.left = 1)
    {ν : Fin 3} (hν : π.right 0 = ν) {U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ}
    (hUU : U * Uᴴ = 1)
    (hU : ∀ v, U * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * Uᴴ =
      spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (π • v)) (c : ℤ)
    (F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) :
    obsReflect (mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) c)
        (fromBlocks (pauli ν) 0 0 (-pauli ν)) (obsIsometry (SemidirectProduct.inr π) U Uᴴ F) =
      obsIsometry (SemidirectProduct.inr π) U Uᴴ
        (obsReflect (mirrorReflection (Pi.single (0 : Fin 3) 1)
          (by simp [dotProduct, Pi.single_apply]) c) (fromBlocks (pauli 0) 0 0 (-pauli 0)) F) := by
  have hl : ((π.left ν : ℤˣ) : ℤ) = 1 := by rw [hπ]; rfl
  have hr : π.right⁻¹ ν = 0 := Equiv.Perm.inv_eq_iff_eq.2 hν.symm
  have hconj : coordMoveConj π (.inr (ν, c)) = .inr (0, c) := by
    simp only [coordMoveConj, hr, hl, one_mul]
  have hJ : Uᴴ * fromBlocks (pauli ν) 0 0 (-pauli ν) * U = fromBlocks (pauli 0) 0 0 (-pauli 0) := by
    have h := conjTranspose_mul_mul_of_spinIntertwiner hUU hU ν
    rw [hl, hr, Int.cast_one, one_smul] at h
    exact h
  have h1 := obsReflect_obsIsometry_unitary (SemidirectProduct.inr π)
    (coordMoveAff (.inr (ν, c))) hUU (fromBlocks (pauli ν) 0 0 (-pauli ν)) F
  rw [← coordMoveAff_coordMoveConj, hconj, hJ] at h1
  exact h1

section Data

variable [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]

omit [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] in
/-- The inverse of a permutation without signs has no signs. -/
theorem _root_.SignedPerm.inv_left_eq_one {ι : Type*} {π : SignedPerm ι} (hπ : π.left = 1) :
    π⁻¹.left = 1 := by
  funext i
  rw [SignedPerm.inv_left_apply, hπ]
  rfl

omit [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] in
/-- **The time-plane exponents of the transported polynomial**: if `supp β` lies on the links of
the planes `x_ν = t₀`, `x_ν = t₀ + 1` and between them, and `π e₀ = e_ν` without signs, then the
links of `supp (π⁻¹ β)` are the lower spatial, upper spatial and temporal links of the time link
plane `t₀ + ½` (`cellEquiv_inr_linkEquiv`). -/
theorem twoLayer_support_inr_inv {π : SignedPerm (Fin 3)} (hπ : π.left = 1) {ν : Fin 3}
    (hν : π.right 0 = ν) {t₀ : ℤ} {β : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 →₀ ℝ}
    (hβ : ∀ b ∈ β.support, ∃ (x : Fin 3 → ℤ) (μ : Fin 3), b = linkEquiv (x, μ) ∧
      ((x ν = t₀ ∨ x ν = t₀ + 1) ∧ μ ≠ ν ∨ x ν = t₀ ∧ μ = ν))
    {b : CubicalCell (Fin 3 → ℤ) (Fin 3) 1}
    (hb : b ∈ (Finsupp.equivMapDomain (cellEquiv (SemidirectProduct.inr π⁻¹) 1) β).support) :
    (∃ (y : Fin 2 → ℤ) (μ : Fin 2), b = linkEquiv (Fin.cons t₀ y, μ.succ)) ∨
      (∃ (y : Fin 2 → ℤ) (μ : Fin 2), b = linkEquiv (Fin.cons (t₀ + 1) y, μ.succ)) ∨
        ∃ y : Fin 2 → ℤ, b = linkEquiv (Fin.cons t₀ y, 0) := by
  have hπ' := SignedPerm.inv_left_eq_one hπ
  rw [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply, ← Finsupp.mem_support_iff] at hb
  obtain ⟨x, μ, hb0, hcase⟩ := hβ _ hb
  have hbe : b = linkEquiv (π⁻¹ • x, π.right⁻¹ μ) := by
    rw [← (cellEquiv (SemidirectProduct.inr π⁻¹) 1).apply_symm_apply b, hb0,
      cellEquiv_inr_linkEquiv hπ', SemidirectProduct.inv_right]
  have hx0 : (π⁻¹ • x) 0 = x ν := by
    rw [SignedPerm.smul_apply, hπ', SemidirectProduct.inv_right, inv_inv, hν, Pi.one_apply,
      one_smul]
  have hcons : ∀ t, x ν = t → π⁻¹ • x = Fin.cons t (Fin.tail (π⁻¹ • x)) := fun t h ↦ by
    rw [← h, ← hx0]
    exact (Fin.cons_self_tail _).symm
  rcases hcase with ⟨hxν, hμ⟩ | ⟨hxν, hμν⟩
  · have h0 : π.right⁻¹ μ ≠ 0 := fun h ↦ hμ ((Equiv.Perm.inv_eq_iff_eq.1 h).trans hν)
    obtain ⟨μ', hμ'⟩ := Fin.exists_succ_eq.2 h0
    rcases hxν with h | h
    · refine Or.inl ⟨Fin.tail (π⁻¹ • x), μ', ?_⟩
      rw [hbe, ← hμ']
      exact congrArg (fun z ↦ linkEquiv (z, μ'.succ)) (hcons t₀ h)
    · refine Or.inr (Or.inl ⟨Fin.tail (π⁻¹ • x), μ', ?_⟩)
      rw [hbe, ← hμ']
      exact congrArg (fun z ↦ linkEquiv (z, μ'.succ)) (hcons (t₀ + 1) h)
  · have h0 : π.right⁻¹ ν = 0 := Equiv.Perm.inv_eq_iff_eq.2 hν.symm
    refine Or.inr (Or.inr ⟨Fin.tail (π⁻¹ • x), ?_⟩)
    rw [hbe, hμν, h0]
    exact congrArg (fun z ↦ linkEquiv (z, (0 : Fin 3))) (hcons t₀ hxν)

/-- **The time-plane fields of the transported polynomial**: if every field of `Ψ` sits at an end
`x = (x; r)` (`x_ν = t₀`, `r e₀ = e_ν`) or `x'` of a bond crossing the plane `x_ν = t₀ + ½`, then
every monomial `Φ` with a nonzero coefficient in `ℓ_{π⁻¹} Ψ` has its fields at the ends of bonds
crossing the time link plane `t₀ + ½` (`exists_mem_of_coverCoeff_map_coverIsometry_ne_zero`,
`chamberNeighbor_chamberMap`). -/
theorem twoLayer_sites_inr_inv {π : SignedPerm (Fin 3)} (hπ : π.left = 1) {ν : Fin 3}
    (hν : π.right 0 = ν) {t₀ : ℤ} (S₁ S₁' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    {Ψ Φ : Finset (CoverGen 2 (Fin 2 ⊕ Fin 2))}
    (hΨ : ∀ g ∈ Ψ, ∃ (x : Fin 3 → ℤ) (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2) (e : Fin 2),
      x ν = t₀ ∧ r.left ν = 1 ∧ r.right 0 = ν ∧ (g = toLex (((x, r), α), e) ∨
        g = toLex ((chamberNeighbor (AddMonoidHom.id _) (x, r) (Fin.last 3), α), e)))
    (hΦ : coverCoeff Φ (ExteriorAlgebra.map (coverIsometry (SemidirectProduct.inr π⁻¹) S₁ S₁')
      ((Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
        (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra Ψ)) ≠ 0) :
    ∀ g ∈ Φ, ∃ (y : Fin 2 → ℤ) (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2) (e : Fin 2),
      r.left 0 = 1 ∧ r.right⁻¹ 0 = 0 ∧ (g = toLex ((((Fin.cons t₀ y : Fin 3 → ℤ), r), α), e) ∨
        g = toLex ((chamberNeighbor (AddMonoidHom.id _) ((Fin.cons t₀ y : Fin 3 → ℤ), r)
          (Fin.last 3), α), e)) := by
  intro g hg
  obtain ⟨q, hq, hgq⟩ := exists_mem_of_coverCoeff_map_coverIsometry_ne_zero _ S₁ S₁' hΦ hg
  obtain ⟨x, r, α, e, hx, hrl, hrr, hqe⟩ := hΨ q hq
  have hπ' := SignedPerm.inv_left_eq_one hπ
  have hx0 : (π⁻¹ • x) 0 = x ν := by
    rw [SignedPerm.smul_apply, hπ', SemidirectProduct.inv_right, inv_inv, hν, Pi.one_apply,
      one_smul]
  have hcons : π⁻¹ • x = Fin.cons t₀ (Fin.tail (π⁻¹ • x)) := by
    rw [← hx, ← hx0]
    exact (Fin.cons_self_tail _).symm
  have hl' : (π⁻¹ * r).left 0 = 1 := by
    rw [SignedPerm.mul_left_apply, hπ', Pi.one_apply, one_mul, SemidirectProduct.inv_right,
      inv_inv, hν, hrl]
  have hr' : (π⁻¹ * r).right⁻¹ 0 = 0 := by
    rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right, _root_.mul_inv_rev, inv_inv,
      Equiv.Perm.mul_apply, hν]
    exact Equiv.Perm.inv_eq_iff_eq.2 hrr.symm
  have hsite : (ofLex g).1.1 = (π⁻¹ • x, π⁻¹ * r) ∨
      (ofLex g).1.1 = chamberNeighbor (AddMonoidHom.id _) (π⁻¹ • x, π⁻¹ * r) (Fin.last 3) := by
    rw [AffineSignedPerm.inr_smul, SemidirectProduct.right_inr] at hgq
    rcases hqe with rfl | rfl
    · exact Or.inl (by simpa using hgq)
    · refine Or.inr (hgq.trans ?_)
      simp only [ofLex_toLex]
      exact (chamberNeighbor_chamberMap (φ := fun z : Fin 3 → ℤ ↦ π⁻¹ • z) (R := π⁻¹)
        (p := AddMonoidHom.id _) (p' := AddMonoidHom.id _)
        (fun z v ↦ by simp [smul_add]) (x, r) (Fin.last 3)).symm
  refine ⟨Fin.tail (π⁻¹ • x), π⁻¹ * r, (ofLex g).1.2, (ofLex g).2, hl', hr', ?_⟩
  rcases hsite with h | h
  · refine Or.inl (ofLex.injective ?_)
    rw [ofLex_toLex, ← hcons]
    exact Prod.ext (Prod.ext h rfl) rfl
  · refine Or.inr (ofLex.injective ?_)
    rw [ofLex_toLex, ← hcons]
    exact Prod.ext (Prod.ext h rfl) rfl

/-- **The gauge invariance of the transported polynomial**: if `d*β = q 𝔮(Ψ)` (in pairing form),
`π` has no signs and `Φ` has a nonzero coefficient in `ℓ_{π⁻¹} Ψ`, then
`d*(π⁻¹ β) = q 𝔮(Φ)` (`pairing_equivMapDomain_cellEquiv_inr`, `coboundary_fieldPull`,
`chargePairing_eq_of_coverCoeff_map_coverIsometry_ne_zero`). -/
theorem twoLayer_gauge_inr_inv {π : SignedPerm (Fin 3)} (hπ : π.left = 1)
    (S₁ S₁' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) {q : ℝ}
    {β : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 →₀ ℝ} {Ψ Φ : Finset (CoverGen 2 (Fin 2 ⊕ Fin 2))}
    (hβ : ∀ l : CubicalCell (Fin 3 → ℤ) (Fin 3) 0 → ℝ,
      pairing β (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l Ψ)
    (hΦ : coverCoeff Φ (ExteriorAlgebra.map (coverIsometry (SemidirectProduct.inr π⁻¹) S₁ S₁')
      ((Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
        (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra Ψ)) ≠ 0)
    (l : CubicalCell (Fin 3 → ℤ) (Fin 3) 0 → ℝ) :
    pairing (Finsupp.equivMapDomain (cellEquiv (SemidirectProduct.inr π⁻¹) 1) β)
      (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l Φ := by
  have hπ' := SignedPerm.inv_left_eq_one hπ
  have hd : fieldPull (SemidirectProduct.inr π⁻¹ : AffineSignedPerm (Fin 3)) 1
      (coboundary (fun i ↦ Pi.single i 1) 0 l) =
      coboundary (fun i ↦ Pi.single i 1) 0 (fieldPull (SemidirectProduct.inr π⁻¹) 0 l) :=
    (coboundary_fieldPull _ 0 l).symm
  rw [pairing_equivMapDomain_cellEquiv_inr hπ', hd, hβ,
    chargePairing_eq_of_coverCoeff_map_coverIsometry_ne_zero _ S₁ S₁' hΦ l]

/-- **The transported polynomial in ordered monomials** (QED3.tex 31a47c5:3420–3429, the
expansion of a gauge invariant polynomial in characters and ordered monomials): for `π` without
signs and a unitary spin matrix `U`, the polynomial
`Y = ∑_a b_a e^{i⟨δ_a, Â⟩} Ψ_a` is the transport by `π` of the polynomial with the exponents
`π⁻¹ δ_a` and the ordered monomials `Φ` of `ℓ_{π⁻¹} Ψ_a = ∑_Φ c_{a, Φ} Φ`, with the coefficients
`b_a c_{a, Φ}` (`obsIsometry_inr_sum_char_smul`, `obsIsometry_inr_obsIsometry_inr_inv`). -/
theorem obsIsometry_inr_sigma_char_smul {π : SignedPerm (Fin 3)} (hπ : π.left = 1)
    {U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hUU : U * Uᴴ = 1) {ι : Type*}
    (I : Finset ι) (bY : ι → ℂ) (δ : ι → CubicalCell (Fin 3 → ℤ) (Fin 3) 1 →₀ ℝ)
    (Ψs : ι → Finset (CoverGen 2 (Fin 2 ⊕ Fin 2))) :
    obsIsometry (SemidirectProduct.inr π) U Uᴴ (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦
      ∑ x ∈ I.sigma fun a ↦ ((Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
          (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra.repr (ExteriorAlgebra.map
            (coverIsometry (SemidirectProduct.inr π⁻¹) Uᴴ U)
            ((Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
              (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs a)))).support,
        (bY x.1 * (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
          (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra.repr (ExteriorAlgebra.map
            (coverIsometry (SemidirectProduct.inr π⁻¹) Uᴴ U)
            ((Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
              (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs x.1))) x.2) •
          (RandomField.char (Finsupp.equivMapDomain (cellEquiv (SemidirectProduct.inr π⁻¹) 1)
            (δ x.1)) Â • (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
              (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra x.2)) =
      fun Â ↦ ∑ a ∈ I, bY a • (RandomField.char (δ a) Â •
        (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
          (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs a)) := by
  set B := (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
    (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra with hB
  have hπ' := SignedPerm.inv_left_eq_one hπ
  have hflat : (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦
      ∑ x ∈ I.sigma fun a ↦ (B.repr (ExteriorAlgebra.map
        (coverIsometry (SemidirectProduct.inr π⁻¹) Uᴴ U) (B (Ψs a)))).support,
        (bY x.1 * B.repr (ExteriorAlgebra.map (coverIsometry (SemidirectProduct.inr π⁻¹) Uᴴ U)
          (B (Ψs x.1))) x.2) • (RandomField.char (Finsupp.equivMapDomain
            (cellEquiv (SemidirectProduct.inr π⁻¹) 1) (δ x.1)) Â • B x.2)) =
      fun Â ↦ ∑ a ∈ I, bY a • (RandomField.char (Finsupp.equivMapDomain
        (cellEquiv (SemidirectProduct.inr π⁻¹) 1) (δ a)) Â •
          ExteriorAlgebra.map (coverIsometry (SemidirectProduct.inr π⁻¹) Uᴴ U) (B (Ψs a))) := by
    funext Â
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    conv_rhs => rw [← B.linearCombination_repr (ExteriorAlgebra.map
      (coverIsometry (SemidirectProduct.inr π⁻¹) Uᴴ U) (B (Ψs a))),
      Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun Φ _ ↦ ?_
    rw [mul_smul, smul_comm (B.repr _ Φ)]
  rw [hflat, ← obsIsometry_inr_sum_char_smul hπ' Uᴴ U I bY δ (fun a ↦ B (Ψs a)),
    obsIsometry_inr_obsIsometry_inr_inv π hUU]

end Data

open Classical in
/-- **Reduction of [QED3, prop:diag-two-layer-principle] to the time link planes, for the
transported polynomials** (QED3.tex 31a47c5:3420–3443, 3557–3608; the source statement is
`diag_two_layer_principle`): with the standing data of `diag_near_hermitian` (side sequence
`nᵢ`, fine width `h`, offset `A`, tilt `O`, couplings `q`, `r q = 2π`, `w > 0`, `|ρ| < 1`, `M`),
let
`Y = ∑_{a ∈ I} b_a e^{i⟨δ_a, Â⟩} Ψ_a ∈ 𝒫₁(t₀ + ½)`: each `δ_a` a finitely supported real exponent
with `d*δ_a = q 𝔮(Ψ_a)` (in pairing form `⟨δ_a, dλ⟩ = q ⟨λ, 𝔮(Ψ_a)⟩` for every real gauge `λ`,
:3420–3424) supported on the photon links of the planes `t₀`, `t₀ + 1` and between them, and each
`Ψ_a` an ordered Grassmann monomial whose fields lie at the two ends of bonds crossing `t₀ + ½`
(`x = (t₀, y; r) → x'`, `r` a crossing label, :3433–3440). Then for every `η > 0` there is
`t₁ > 0` such that, for all large `i`, uniformly in `t ∈ [0, t₁)` and in the covering
presentation `(τ, b)` of `D_i`, `|μ_i^t(Θ_cY) - \overline{μ_i^t(Y)}| ≤ η`; for every choice of
presentations this gives the printed
`lim_{t↓0} limsup_{i→∞} |μ_i^t(Θ_cY) - \overline{μ_i^t(Y)}| = 0` (eq:diag-two-layer-principle).
Route = the print: `S` the spatial links of the supports, `Λ` the sites of `S`, of the fields and
`0`, the crossing bonds over `Λ`, the coarse widths
(`exists_diagCoarseWidths`), the exponents `(δ₀, δ₁, δ_⊥)` (`pairing_eq_twoLayer`), both
equations of eq:diag-two-layer-gauss from the gauge invariance
(`pairing_coboundary_twoLayer_lower`, `pairing_coboundary_twoLayer_const`), then
`diag_two_layer_principle_monomial_sum`. The source asks `0 < ρ < 1`; `|ρ| < 1` suffices. The
statement is made for the transports `π Y` of `Y` to the time direction `π e₀` (`obsIsometry`,
every signed permutation `π` with a unitary spin intertwiner `U`; `π = 1`, `U = 1` is `Y` at the
time link plane `t₀ + ½`); `diag_two_layer_principle` reads it at every coordinate link plane. -/
theorem diag_two_layer_principle_time {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i)
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] :
      ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) → Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ q : ℝ, 0 < q → ∀ r : ℝ, r * q = 2 * Real.pi → ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) →
      ∀ ρ : ℝ, |ρ| < 1 → ∀ M : ℝ,
      ∀ (π : SignedPerm (Fin 3)) (U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), U * Uᴴ = 1 →
      (∀ v, U * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * Uᴴ =
        spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (π • v)) →
      ∀ (t₀ : ℤ) {ι : Type} (I : Finset ι) (bY : ι → ℂ)
        (δ : ι → CubicalCell (Fin 3 → ℤ) (Fin 3) 1 →₀ ℝ)
        (Ψs : ι → Finset (CoverGen 2 (Fin 2 ⊕ Fin 2))),
        (∀ a ∈ I, ∀ l : CubicalCell (Fin 3 → ℤ) (Fin 3) 0 → ℝ,
          pairing (δ a) (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l (Ψs a)) →
        (∀ a ∈ I, ∀ b ∈ (δ a).support,
          (∃ (y : Fin 2 → ℤ) (μ : Fin 2), b = linkEquiv (Fin.cons t₀ y, μ.succ)) ∨
          (∃ (y : Fin 2 → ℤ) (μ : Fin 2), b = linkEquiv (Fin.cons (t₀ + 1) y, μ.succ)) ∨
          ∃ y : Fin 2 → ℤ, b = linkEquiv (Fin.cons t₀ y, 0)) →
        (∀ a ∈ I, ∀ g ∈ Ψs a, ∃ (y : Fin 2 → ℤ) (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2)
          (e : Fin 2), r.left 0 = 1 ∧ r.right⁻¹ 0 = 0 ∧
          (g = toLex (((Fin.cons t₀ y, r), α), e) ∨
            g = toLex ((chamberNeighbor (AddMonoidHom.id _) (Fin.cons t₀ y, r) (Fin.last 3), α),
              e))) →
        ∀ η : ℝ, 0 < η → ∃ t₁ : ℝ, 0 < t₁ ∧
        ∀ᶠ i in Filter.atTop, ∀ k' : ℕ, n i = 2 * k' →
        ∀ [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
          [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
          [Fintype (torusWallGroup diagFrame A (2 * h)
            ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])],
        ∀ t : ℝ, 0 ≤ t → t < t₁ →
        ∀ (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) (Fin 3) 1 → Circle) (bD : (Fin 3 → ℤ) → Circle),
        (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1)) →
        (∀ y, bD (y + (k' : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • Pi.single 2 1) = -bD y) →
        ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                      (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                        (obsReflect (mirrorReflection (Pi.single (0 : Fin 3) 1)
                        (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1))
                        (fromBlocks (pauli 0) 0 0 (-pauli 0))
                      (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ ∑ a ∈ I, bY a •
                        (RandomField.char (δ a) Â •
                          (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
                            (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs a))))) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1) -
          conj (chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                      (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                        (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ ∑ a ∈ I, bY a •
                        (RandomField.char (δ a) Â •
                          (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
                            (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs a)))) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1))‖ ≤ η := by
  intro A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ hρ M π U hUU hU t₀ κ I bY
    δ Ψs hgi hδS hΨ η hη
  obtain ⟨Sf, hSf⟩ : ∃ Sf : Finset ((Fin 2 → ℤ) × Fin 2), ∀ a ∈ I, ∀ b ∈ (δ a).support,
      (∀ (y : Fin 2 → ℤ) (μ : Fin 2), b = linkEquiv (Fin.cons t₀ y, μ.succ) → (y, μ) ∈ Sf) ∧
      ∀ (y : Fin 2 → ℤ) (μ : Fin 2), b = linkEquiv (Fin.cons (t₀ + 1) y, μ.succ) → (y, μ) ∈ Sf :=
    ⟨I.biUnion fun a ↦ (δ a).support.preimage _ (injective_linkEquiv_cons_succ t₀).injOn ∪
      (δ a).support.preimage _ (injective_linkEquiv_cons_succ (t₀ + 1)).injOn,
      fun a ha b hb ↦ ⟨fun y μ h ↦ Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_union_left _
        (Finset.mem_preimage.2 (by subst h; exact hb))⟩,
      fun y μ h ↦ Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_union_right _
        (Finset.mem_preimage.2 (by subst h; exact hb))⟩⟩⟩
  obtain ⟨Λ, hΛ0, hΛS, hΛΨ⟩ : ∃ Λ : Finset (Fin 2 → ℤ), (0 : Fin 2 → ℤ) ∈ Λ ∧
      (∀ σ ∈ Sf, σ.1 ∈ Λ ∧ σ.1 + Pi.single σ.2 1 ∈ Λ) ∧
      ∀ a ∈ I, ∀ g ∈ Ψs a, Fin.tail (ofLex g).1.1.1 ∈ Λ :=
    ⟨insert 0 (Sf.image Prod.fst ∪ Sf.image (fun σ ↦ σ.1 + Pi.single σ.2 1) ∪
      I.biUnion fun a ↦ (Ψs a).image fun g ↦ Fin.tail (ofLex g).1.1.1),
      Finset.mem_insert_self _ _,
      fun σ hσ ↦ ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hσ))),
        Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hσ)))⟩,
      fun a ha g hg ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_image_of_mem _ hg⟩))⟩
  obtain ⟨Jf, hJf⟩ : ∃ Jf : Finset ((Fin 2 → ℤ) × SignedPerm (Fin 3)),
      ∀ p, p ∈ Jf ↔ p.1 ∈ Λ ∧ p.2.left 0 = 1 ∧ p.2.right⁻¹ 0 = 0 :=
    ⟨Λ ×ˢ Finset.univ.filter fun r : SignedPerm (Fin 3) ↦ r.left 0 = 1 ∧ r.right⁻¹ 0 = 0,
      fun p ↦ by simp⟩
  let _ : LinearOrder (Jf × Fin 2 × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have : Nonempty Jf := ⟨⟨(0, 1), (hJf _).2 ⟨hΛ0, rfl, rfl⟩⟩⟩
  have hS : ∀ a ∈ I, ∀ b ∈ (δ a).support,
      (∃ σ : Sf, b = linkEquiv (Fin.cons t₀ (σ : (Fin 2 → ℤ) × Fin 2).1,
        (σ : (Fin 2 → ℤ) × Fin 2).2.succ)) ∨
      (∃ σ : Sf, b = linkEquiv (Fin.cons (t₀ + 1) (σ : (Fin 2 → ℤ) × Fin 2).1,
        (σ : (Fin 2 → ℤ) × Fin 2).2.succ)) ∨
      ∃ y : Fin 2 → ℤ, b = linkEquiv (Fin.cons t₀ y, 0) := fun a ha b hb ↦ by
    rcases hδS a ha b hb with ⟨y, μ, h⟩ | ⟨y, μ, h⟩ | ⟨y, h⟩
    · exact Or.inl ⟨⟨(y, μ), (hSf a ha b hb).1 y μ h⟩, h⟩
    · exact Or.inr (Or.inl ⟨⟨(y, μ), (hSf a ha b hb).2 y μ h⟩, h⟩)
    · exact Or.inr (Or.inr ⟨y, h⟩)
  obtain ⟨h'', k, hdiv, hL, h16, hdvd, h4'', h2k, -⟩ :=
    exists_diagCoarseWidths h𝒟 hh h4 (insBoxSharpRadius t₀ fun j : Jf ↦ j.1.1)
  have hY : (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ ∑ a ∈ I, bY a •
      (RandomField.char (δ a) Â • (Finsupp.basisSingleOne : Module.Basis
        (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs a))) =
      fun Â ↦ ∑ a ∈ I, bY a • (Complex.exp (((inner ℝ (WithLp.toLp 2 fun σ : Sf ↦
          δ a (linkEquiv (Fin.cons (t₀ + 1) (σ : (Fin 2 → ℤ) × Fin 2).1,
            (σ : (Fin 2 → ℤ) × Fin 2).2.succ)))
          (WithLp.toLp 2 fun σ : Sf ↦ Â (linkEquiv (Fin.cons (t₀ + 1) (σ : (Fin 2 → ℤ) × Fin 2).1,
            (σ : (Fin 2 → ℤ) × Fin 2).2.succ))) +
        inner ℝ (WithLp.toLp 2 fun σ : Sf ↦ δ a (linkEquiv (Fin.cons t₀ (σ : (Fin 2 → ℤ) × Fin 2).1,
            (σ : (Fin 2 → ℤ) × Fin 2).2.succ)))
          (WithLp.toLp 2 fun σ : Sf ↦ Â (linkEquiv (Fin.cons t₀ (σ : (Fin 2 → ℤ) × Fin 2).1,
            (σ : (Fin 2 → ℤ) × Fin 2).2.succ))) +
        pairing ((δ a).comapDomain _ (injective_linkEquiv_cons_zero t₀).injOn)
          (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) : ℝ) : ℂ) * Complex.I) •
        (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
          (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs a)) := by
    refine funext fun Â ↦ Finset.sum_congr rfl fun a ha ↦ ?_
    rw [RandomField.char_apply, pairing_eq_twoLayer t₀ Subtype.val_injective (hS a ha) Â]
  rw [hY]
  exact diag_two_layer_principle_monomial_sum hn h8 h𝒟 hh heven h4
    (insBoxSharpRadius t₀ fun j : Jf ↦ j.1.1) Jf Sf h'' k hdiv hL h16 hdvd h4'' h2k A hA0 hA1 hA2
    cO O hO hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ hρ M t₀ (fun j ↦ j.1.1) (fun j ↦ j.1.2)
    Subtype.val (fun j ↦ ((hJf _).1 j.2).2.1) (fun j ↦ ((hJf _).1 j.2).2.2) Subtype.val_injective
    (fun j j' h ↦ Subtype.ext h)
    (fun σ ↦ ⟨⟨⟨(σ.1.1, 1), (hJf _).2 ⟨(hΛS _ σ.2).1, rfl, rfl⟩⟩, rfl⟩,
      ⟨⟨(σ.1.1 + Pi.single σ.1.2 1, 1), (hJf _).2 ⟨(hΛS _ σ.2).2, rfl, rfl⟩⟩, rfl⟩⟩) rfl π U hUU hU
    I bY
    (fun a ↦ WithLp.toLp 2 fun σ : Sf ↦ δ a (linkEquiv (Fin.cons t₀ (σ : (Fin 2 → ℤ) × Fin 2).1,
      (σ : (Fin 2 → ℤ) × Fin 2).2.succ)))
    (fun a ↦ WithLp.toLp 2 fun σ : Sf ↦ δ a (linkEquiv (Fin.cons (t₀ + 1)
      (σ : (Fin 2 → ℤ) × Fin 2).1, (σ : (Fin 2 → ℤ) × Fin 2).2.succ)))
    (fun a ↦ (δ a).comapDomain _ (injective_linkEquiv_cons_zero t₀).injOn) Ψs
    (fun a ha g hg ↦ by
      obtain ⟨y, r', α, e, hl', hr'', hge⟩ := hΨ a ha g hg
      have hy : y ∈ Λ := by
        have hm := hΛΨ a ha g hg
        rcases hge with rfl | rfl
        · simpa using hm
        · simp only [ofLex_toLex] at hm
          rwa [chamberNeighbor_last_fst_cons t₀ y hl' hr'', Fin.tail_cons] at hm
      exact ⟨⟨(y, r'), (hJf _).2 ⟨hy, hl', hr''⟩⟩, α, e, hge⟩)
    (fun a ha l ↦ (pairing_coboundary_twoLayer_const t₀ Subtype.val_injective (hS a ha) l
      ).symm.trans (hgi a ha _))
    (fun a ha l ↦ (pairing_coboundary_twoLayer_lower t₀ Subtype.val_injective (hS a ha) l
      ).symm.trans (hgi a ha _)) η hη


open Classical in
/-- **[QED3, prop:diag-two-layer-principle]** (QED3.tex 31a47c5:3420–3443, 3554–3555, 3557–3608):
with the standing data of `diag_near_hermitian` (side sequence `nᵢ`, fine width `h`, offset `A`,
tilt `O`, couplings `q`, `r q = 2π`, `w > 0`, `|ρ| < 1`, `M`), let `c` be the coordinate link
plane `x_ν = t₀ + ½` of any coordinate direction `ν` and
`Y = ∑_{a ∈ I} b_a e^{i⟨δ_a, Â⟩} Ψ_a ∈ 𝒫₁(c)`: each `δ_a` a finitely supported real exponent with
`d*δ_a = q 𝔮(Ψ_a)` (in pairing form `⟨δ_a, dλ⟩ = q ⟨λ, 𝔮(Ψ_a)⟩` for every real gauge `λ`,
:3420–3424) supported on the photon links of the planes `x_ν = t₀`, `x_ν = t₀ + 1` and between
them (:3433–3434), and each `Ψ_a` an ordered Grassmann monomial whose fields lie at the two ends of
bonds crossing `c` (an end `(x; r)` with `x_ν = t₀` and `r e₀ = e_ν`, or its type-3 neighbour,
:3434–3440). Then for every `η > 0` there is `t₁ > 0` such that, for all large `i`, uniformly in
`t ∈ [0, t₁)` and in the covering presentation `(τ, b)` of `D_i`,
`|μ_i^t(Θ_cY) - \overline{μ_i^t(Y)}| ≤ η` (`Θ_c` the Grassmann reflection in `c`, `obsReflect`
with `γ_ν`); for every choice of presentations this gives the printed
`lim_{t↓0} limsup_{i→∞} |μ_i^t(Θ_cY) - \overline{μ_i^t(Y)}| = 0` (eq:diag-two-layer-principle).
Route = the print, "coordinate permutations give the same assertions at every coordinate link
plane" (:3554–3555) and "finite sums and coordinate transport give the stated result"
(:3607–3608): a permutation `π` without signs with `π e₀ = e_ν` and a unitary spin intertwiner
`U` (`exists_spinIntertwiner_unitary_pauli`) write `Y = π Y'` with `Y'` the polynomial of the
exponents `π⁻¹ δ_a` and of the ordered monomials of `ℓ_{π⁻¹} Ψ_a`
(`obsIsometry_inr_sigma_char_smul`), which lies in `𝒫₁` of the time link plane `t₀ + ½`
(`twoLayer_gauge_inr_inv`, `twoLayer_support_inr_inv`, `twoLayer_sites_inr_inv`); and
`Θ_c (π Y') = π (Θ_{t₀ + ½} Y')` (`obsReflect_mirror_obsIsometry_inr`). The transport moves the
insertions, not the law: `D_i` has no symmetry taking `e₀` to `e₂`
(`exists_mem_diagTorus_smul_not_mem`); the amplification theorem needs only the coordinate bound,
which the transported insertions keep (prop:diag-coordinate-insertions, :3114–3115, :3213–3214),
so `diag_two_layer_principle_time` at `π` applies at `D_i`. The source asks `0 < ρ < 1`;
`|ρ| < 1` suffices. -/
theorem diag_two_layer_principle {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i)
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] :
      ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) → Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ q : ℝ, 0 < q → ∀ r : ℝ, r * q = 2 * Real.pi → ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) →
      ∀ ρ : ℝ, |ρ| < 1 → ∀ M : ℝ,
      ∀ (ν : Fin 3) (t₀ : ℤ) {ι : Type} (I : Finset ι) (bY : ι → ℂ)
        (δ : ι → CubicalCell (Fin 3 → ℤ) (Fin 3) 1 →₀ ℝ)
        (Ψs : ι → Finset (CoverGen 2 (Fin 2 ⊕ Fin 2))),
        (∀ a ∈ I, ∀ l : CubicalCell (Fin 3 → ℤ) (Fin 3) 0 → ℝ,
          pairing (δ a) (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l (Ψs a)) →
        (∀ a ∈ I, ∀ b ∈ (δ a).support, ∃ (x : Fin 3 → ℤ) (μ : Fin 3), b = linkEquiv (x, μ) ∧
          ((x ν = t₀ ∨ x ν = t₀ + 1) ∧ μ ≠ ν ∨ x ν = t₀ ∧ μ = ν)) →
        (∀ a ∈ I, ∀ g ∈ Ψs a, ∃ (x : Fin 3 → ℤ) (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2)
          (e : Fin 2), x ν = t₀ ∧ r.left ν = 1 ∧ r.right 0 = ν ∧ (g = toLex (((x, r), α), e) ∨
            g = toLex ((chamberNeighbor (AddMonoidHom.id _) (x, r) (Fin.last 3), α), e))) →
        ∀ η : ℝ, 0 < η → ∃ t₁ : ℝ, 0 < t₁ ∧
        ∀ᶠ i in Filter.atTop, ∀ k' : ℕ, n i = 2 * k' →
        ∀ [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
          [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
          [Fintype (torusWallGroup diagFrame A (2 * h)
            ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])],
        ∀ t : ℝ, 0 ≤ t → t < t₁ →
        ∀ (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) (Fin 3) 1 → Circle) (bD : (Fin 3 → ℤ) → Circle),
        (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1)) →
        (∀ y, bD (y + (k' : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • Pi.single 2 1) = -bD y) →
        ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                      (obsReflect (mirrorReflection (Pi.single ν 1)
                        (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1))
                        (fromBlocks (pauli ν) 0 0 (-pauli ν))
                      (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ ∑ a ∈ I, bY a •
                        (RandomField.char (δ a) Â •
                          (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
                            (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs a)))) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1) -
          conj (chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                      (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ ∑ a ∈ I, bY a •
                        (RandomField.char (δ a) Â •
                          (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
                            (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs a))) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1))‖ ≤ η := by
  intro A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ hρ M ν t₀ κ I bY δ Ψs
    hgi hδS hΨ η hη
  obtain ⟨π, hπl, hπr⟩ : ∃ π : SignedPerm (Fin 3), π.left = 1 ∧ π.right 0 = ν :=
    ⟨SemidirectProduct.inr (Equiv.swap 0 ν), rfl, Equiv.swap_apply_left 0 ν⟩
  obtain ⟨U, hUU, hU⟩ := exists_spinIntertwiner_unitary_pauli π
  obtain ⟨t₁, ht₁, key⟩ := diag_two_layer_principle_time hn h8 h𝒟 hh heven h4 A hA0 hA1 hA2 cO O
    hO hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ hρ M π U hUU hU t₀
    (I.sigma fun a ↦ ((Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
      (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra.repr (ExteriorAlgebra.map
        (coverIsometry (SemidirectProduct.inr π⁻¹) Uᴴ U)
        ((Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
          (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs a)))).support)
    (fun x ↦ bY x.1 * (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
      (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra.repr (ExteriorAlgebra.map
        (coverIsometry (SemidirectProduct.inr π⁻¹) Uᴴ U)
        ((Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
          (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs x.1))) x.2)
    (fun x ↦ Finsupp.equivMapDomain (cellEquiv (SemidirectProduct.inr π⁻¹) 1) (δ x.1))
    (fun x ↦ x.2)
    (fun x hx l ↦ twoLayer_gauge_inr_inv hπl Uᴴ U (hgi x.1 (Finset.mem_sigma.1 hx).1)
      (by rw [coverCoeff_eq_repr]; exact Finsupp.mem_support_iff.1 (Finset.mem_sigma.1 hx).2) l)
    (fun x hx b hb ↦ twoLayer_support_inr_inv hπl hπr (hδS x.1 (Finset.mem_sigma.1 hx).1) hb)
    (fun x hx ↦ twoLayer_sites_inr_inv hπl hπr Uᴴ U (hΨ x.1 (Finset.mem_sigma.1 hx).1)
      (by rw [coverCoeff_eq_repr]; exact Finsupp.mem_support_iff.1 (Finset.mem_sigma.1 hx).2)) η hη
  have hY := obsIsometry_inr_sigma_char_smul hπl hUU I bY δ Ψs
  refine ⟨t₁, ht₁, ?_⟩
  filter_upwards [key] with i hi
  intro k' hk' _ _ _ t ht ht' τ bD hτ hbD
  have hb := hi k' hk' t ht ht' τ bD hτ hbD
  rw [← obsReflect_mirror_obsIsometry_inr hπl hπr hUU hU, hY] at hb
  exact hb
/-! ### The filling of the exponents (QED3.tex 31a47c5:3731–3754) -/

section Filling

variable {ι : Type*} [LinearOrder ι] [Finite ι]

omit [Finite ι] in
/-- **The boundary of a plaquette as a chain**: for every plaquette `σ` there is a finitely
supported chain `∂σ` with `⟨∂σ, A⟩ = (dA)(σ)` for every field `A` (`coboundary_one_apply`). -/
theorem exists_pairing_eq_coboundary_one (σ : CubicalCell (ι → ℤ) ι 2) :
    ∃ c : CubicalCell (ι → ℤ) ι 1 →₀ ℝ, ∀ A : CubicalCell (ι → ℤ) ι 1 → ℝ,
      pairing c A = coboundary (fun i ↦ Pi.single i 1) 1 A σ := by
  obtain ⟨⟨x, ⟨⟨μ, ν⟩, h⟩⟩, rfl⟩ := plaquetteEquiv.surjective σ
  refine ⟨Finsupp.single (linkEquiv (x, μ)) 1 +
    Finsupp.single (linkEquiv (x + Pi.single μ 1, ν)) 1 +
    (-Finsupp.single (linkEquiv (x + Pi.single ν 1, μ)) 1) + (-Finsupp.single (linkEquiv (x, ν)) 1),
    fun A ↦ ?_⟩
  rw [coboundary_one_apply _ x h]
  simp only [pairing_add_left, pairing_neg_left, pairing_single, one_mul]
  ring

/-- **The homological Poincaré lemma on a box** (the filling of QED3.tex 31a47c5:3740–3754): a
real chain `u` on the links of the box `∏ᵢ [aᵢ, bᵢ]` of `ℤ^ι` with `d*u = 0` (in pairing form,
`⟨u, dλ⟩ = 0` for every `λ`) is `d*β` for a chain `β` on the plaquettes of the box:
`⟨u, A⟩ = ⟨β, dA⟩` for every field `A`. Dual to the box Poincaré lemma
(`exists_coboundary_eq_on_box`): a functional vanishing on the boundaries of the plaquettes of the
box is a closed cochain there, hence a coboundary on the links of the box, which `u` annihilates
(`Submodule.exists_dual_map_eq_bot_of_notMem`). -/
theorem exists_pairing_eq_pairing_coboundary_of_box (a b : ι → ℤ)
    {u : CubicalCell (ι → ℤ) ι 1 →₀ ℝ}
    (hu : ∀ c ∈ u.support, ∀ i, a i ≤ c.site i ∧
      c.site i + (if i ∈ (c.dirs : Finset ι) then 1 else 0) ≤ b i)
    (hcyc : ∀ l : CubicalCell (ι → ℤ) ι 0 → ℝ,
      pairing u (coboundary (fun i ↦ Pi.single i 1) 0 l) = 0) :
    ∃ β : CubicalCell (ι → ℤ) ι 2 →₀ ℝ, (∀ σ ∈ β.support, ∀ i, a i ≤ σ.site i ∧
      σ.site i + (if i ∈ (σ.dirs : Finset ι) then 1 else 0) ≤ b i) ∧
      ∀ A : CubicalCell (ι → ℤ) ι 1 → ℝ,
        pairing u A = pairing β (coboundary (fun i ↦ Pi.single i 1) 1 A) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let W : Submodule ℝ (CubicalCell (ι → ℤ) ι 1 →₀ ℝ) :=
    { carrier := {c | ∃ β : CubicalCell (ι → ℤ) ι 2 →₀ ℝ, (∀ σ ∈ β.support, ∀ i,
        a i ≤ σ.site i ∧ σ.site i + (if i ∈ (σ.dirs : Finset ι) then 1 else 0) ≤ b i) ∧
        ∀ A, pairing c A = pairing β (coboundary (fun i ↦ Pi.single i 1) 1 A)}
      zero_mem' := ⟨0, by simp, fun A ↦ by simp⟩
      add_mem' := by
        rintro c c' ⟨β, hβ, hc⟩ ⟨β', hβ', hc'⟩
        refine ⟨β + β', fun σ hσ ↦ ?_, fun A ↦ by rw [pairing_add_left, pairing_add_left, hc, hc']⟩
        rcases Finset.mem_union.1 (Finsupp.support_add hσ) with h | h
        exacts [hβ σ h, hβ' σ h]
      smul_mem' := by
        rintro r c ⟨β, hβ, hc⟩
        exact ⟨r • β, fun σ hσ ↦ hβ σ (Finsupp.support_smul hσ),
          fun A ↦ by rw [pairing_smul_left, pairing_smul_left, hc]⟩ }
  by_contra hno
  have hu' : u ∉ W := fun h ↦ hno h
  obtain ⟨φ, hφu, hφW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu' inferInstance
  have hφ : ∀ c : CubicalCell (ι → ℤ) ι 1 →₀ ℝ,
      φ c = pairing c fun c' ↦ φ (Finsupp.single c' 1) := fun c ↦ by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [map_finsuppSum, pairing]
    refine Finsupp.sum_congr fun c' _ ↦ ?_
    rw [← smul_eq_mul, ← map_smul, Finsupp.smul_single_one]
  have hW0 : ∀ w ∈ W, φ w = 0 := fun w hw ↦ by
    have h := Submodule.mem_map_of_mem (f := φ) hw
    rw [hφW, Submodule.mem_bot] at h
    exact h
  have hclosed : ∀ σ : CubicalCell (ι → ℤ) ι 2, (∀ i, a i ≤ σ.site i ∧
      σ.site i + (if i ∈ (σ.dirs : Finset ι) then 1 else 0) ≤ b i) →
      coboundary (fun i ↦ Pi.single i 1) 1 (fun c' ↦ φ (Finsupp.single c' 1)) σ = 0 := by
    intro σ hσ
    obtain ⟨c, hc⟩ := exists_pairing_eq_coboundary_one σ
    have hcW : c ∈ W := ⟨Finsupp.single σ 1, fun τ hτ ↦ by
      rw [Finsupp.mem_support_single] at hτ
      exact hτ.1 ▸ hσ, fun A ↦ by rw [hc, pairing_single, one_mul]⟩
    rw [← hc, ← hφ]
    exact hW0 c hcW
  obtain ⟨g, hg⟩ := exists_coboundary_eq_on_box a b hclosed
  apply hφu
  rw [hφ, pairing_apply, ← hcyc g, pairing_apply]
  exact Finset.sum_congr rfl fun c hc ↦ by rw [hg c (hu c hc)]

/-- **The integer path chains of a box**: for a vertex `x` of the box `∏ᵢ [aᵢ, bᵢ]` there is an
integer chain `p` on the links of the box with `d*p = 1_x - 1_a` (in pairing form,
`⟨p, dλ⟩ = λ(x) - λ(a)`): a lattice path from the corner `a` to `x` inside the box. -/
theorem exists_int_pairing_coboundary_eq_sub_of_box (a b : ι → ℤ) (x : ι → ℤ)
    (hx : ∀ i, a i ≤ x i ∧ x i ≤ b i) :
    ∃ p : CubicalCell (ι → ℤ) ι 1 →₀ ℤ, (∀ c ∈ p.support, ∀ i, a i ≤ c.site i ∧
      c.site i + (if i ∈ (c.dirs : Finset ι) then 1 else 0) ≤ b i) ∧
      ∀ l : CubicalCell (ι → ℤ) ι 0 → ℝ,
        pairing (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) p)
          (coboundary (fun i ↦ Pi.single i 1) 0 l) = l (vertexEquiv x) - l (vertexEquiv a) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices key : ∀ m : ℕ, ∀ x : ι → ℤ, (∀ i, a i ≤ x i ∧ x i ≤ b i) →
      ∑ i, (x i - a i) = m → ∃ p : CubicalCell (ι → ℤ) ι 1 →₀ ℤ, (∀ c ∈ p.support, ∀ i,
        a i ≤ c.site i ∧ c.site i + (if i ∈ (c.dirs : Finset ι) then 1 else 0) ≤ b i) ∧
        ∀ l : CubicalCell (ι → ℤ) ι 0 → ℝ,
          pairing (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) p)
            (coboundary (fun i ↦ Pi.single i 1) 0 l) = l (vertexEquiv x) - l (vertexEquiv a) by
    have h0 : 0 ≤ ∑ i, (x i - a i) := Finset.sum_nonneg fun i _ ↦ by linarith [(hx i).1]
    exact key (∑ i, (x i - a i)).toNat x hx (Int.toNat_of_nonneg h0).symm
  intro m
  induction m with
  | zero =>
    intro x hx hm
    have hxa : x = a := funext fun i ↦ by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (f := fun j ↦ x j - a j)
        fun j _ ↦ by linarith [(hx j).1]).1 (by exact_mod_cast hm) i (Finset.mem_univ i)
      linarith
    exact ⟨0, by simp, fun l ↦ by simp [hxa]⟩
  | succ m ih =>
    intro x hx hm
    obtain ⟨μ, hμ⟩ : ∃ μ, a μ < x μ := by
      by_contra hno
      simp only [not_exists, not_lt] at hno
      have : ∑ i, (x i - a i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by linarith [hno i, (hx i).1]
      omega
    have hx' : ∀ i, a i ≤ (x - Pi.single μ 1 : ι → ℤ) i ∧ (x - Pi.single μ 1 : ι → ℤ) i ≤ b i :=
      fun i ↦ by
      by_cases hi : i = μ
      · subst hi
        simp only [Pi.sub_apply, Pi.single_eq_same]
        exact ⟨by linarith, by linarith [(hx i).2]⟩
      · simp only [Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero]
        exact hx i
    have hm' : ∑ i, ((x - Pi.single μ 1 : ι → ℤ) i - a i) = m := by
      have h : ∑ i, ((x - Pi.single μ 1 : ι → ℤ) i - a i) =
          ∑ i, (x i - a i) - ∑ i, (Pi.single μ (1 : ℤ) : ι → ℤ) i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; ring
      rw [h, hm, Finset.sum_pi_single', ite_eq_left (Finset.mem_univ μ)]
      push_cast
      ring
    obtain ⟨p, hp, hpl⟩ := ih (x - Pi.single μ 1) hx' hm'
    refine ⟨p + Finsupp.single (linkEquiv (x - Pi.single μ 1, μ)) 1, fun c hc ↦ ?_, fun l ↦ ?_⟩
    · rcases Finset.mem_union.1 (Finsupp.support_add hc) with h | h
      · exact hp c h
      · rw [Finsupp.mem_support_single] at h
        rw [h.1]
        intro i
        simp only [linkEquiv_apply, Set.powersetCard.val_ofCard, Finset.mem_singleton]
        by_cases hi : i = μ
        · subst hi
          simp only [ite_true, Pi.sub_apply, Pi.single_eq_same]
          exact ⟨by linarith, by linarith [(hx i).2]⟩
        · simp only [hi, ite_false, add_zero]
          exact hx' i
    · have hmr : Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ)
          (Finsupp.single (linkEquiv (x - Pi.single μ 1, μ)) (1 : ℤ)) =
          Finsupp.single (linkEquiv (x - Pi.single μ 1, μ)) (1 : ℝ) := by
        change Finsupp.mapRange (Int.castAddHom ℝ) (map_zero _) _ = _
        rw [Finsupp.mapRange_single]
        simp
      rw [map_add, pairing_add_left, hpl, hmr, pairing_single, coboundary_zero_apply,
        sub_add_cancel]
      ring

/-- **The integer filling of a charge** (QED3.tex 31a47c5:3731–3737): an integer charge `z` of
total zero on the vertices of the box `∏ᵢ [aᵢ, bᵢ]` is `d*j` for an integer chain `j` on the links
of the box (the charge-weighted sum of paths from the corner `a`). -/
theorem exists_int_pairing_coboundary_eq_of_box (a b : ι → ℤ) {z : (ι → ℤ) →₀ ℤ}
    (hz : ∀ x ∈ z.support, ∀ i, a i ≤ x i ∧ x i ≤ b i) (hz0 : z.sum (fun _ k ↦ k) = 0) :
    ∃ j : CubicalCell (ι → ℤ) ι 1 →₀ ℤ, (∀ c ∈ j.support, ∀ i, a i ≤ c.site i ∧
      c.site i + (if i ∈ (c.dirs : Finset ι) then 1 else 0) ≤ b i) ∧
      ∀ l : CubicalCell (ι → ℤ) ι 0 → ℝ,
        pairing (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j)
          (coboundary (fun i ↦ Pi.single i 1) 0 l) =
          z.sum fun x k ↦ (k : ℝ) * l (vertexEquiv x) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  choose! p hp hpl using fun x (hx : x ∈ z.support) ↦
    exists_int_pairing_coboundary_eq_sub_of_box a b x (hz x hx)
  refine ⟨z.sum fun x k ↦ k • p x, fun c hc ↦ ?_, fun l ↦ ?_⟩
  · obtain ⟨x, hx, hcx⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hc)
    exact hp x hx c (Finsupp.support_smul hcx)
  · have hz0' : (z.sum fun _ k ↦ (k : ℝ)) = 0 := by
      have := congrArg (Int.cast : ℤ → ℝ) hz0
      rw [Int.cast_zero] at this
      rw [← this, Finsupp.sum, Finsupp.sum, Int.cast_sum]
    rw [map_finsuppSum, Finsupp.sum, Finsupp.sum]
    rw [show ∀ s : Finset (ι → ℤ), ∀ f : (ι → ℤ) → (CubicalCell (ι → ℤ) ι 1 →₀ ℝ),
      pairing (∑ x ∈ s, f x) (coboundary (fun i ↦ Pi.single i 1) 0 l) =
        ∑ x ∈ s, pairing (f x) (coboundary (fun i ↦ Pi.single i 1) 0 l) from fun s f ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | insert y s hy ih => rw [Finset.sum_insert hy, pairing_add_left, ih,
              Finset.sum_insert hy]]
    have h1 : ∀ x ∈ z.support, pairing (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ)
        (z x • p x)) (coboundary (fun i ↦ Pi.single i 1) 0 l) =
        (z x : ℝ) * l (vertexEquiv x) - (z x : ℝ) * l (vertexEquiv a) := fun x hx ↦ by
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, pairing_smul_left, hpl x hx]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [Finsupp.sum] at hz0'
    rw [hz0', zero_mul, sub_zero]

/-- **The filling of an exponent with the charge paths in a sub-box** (QED3.tex
31a47c5:3731–3754, the splitting `δ_a = d*β_a + q j_a` of eq:diag-polynomial-normal-form): a real
chain `δ` on the links of the box `∏ᵢ [aᵢ, bᵢ]` with `d*δ = q z` for an integer charge `z` on the
vertices of a sub-box `∏ᵢ [a'ᵢ, b'ᵢ]` and `q ≠ 0` is `d*β + q j` with an integer chain `j` on the
links of the sub-box ("in their connected rectangular support graph choose paths", :3733–3736),
`d*j = z`, and a real chain `β` on the plaquettes of the box (the filling stays inside the support
box, :3740): `⟨δ, A⟩ = ⟨β, dA⟩ + q ⟨j, A⟩` for every field `A`
(`exists_int_pairing_coboundary_eq_of_box`, `exists_pairing_eq_pairing_coboundary_of_box`). The
charge has total zero (`d*δ` pairs to `0` with the constant gauge). -/
theorem exists_filling_of_subBox (a b a' b' : ι → ℤ) (ha : ∀ i, a i ≤ a' i)
    (hb : ∀ i, b' i ≤ b i) {q : ℝ} (hq : q ≠ 0) {δ : CubicalCell (ι → ℤ) ι 1 →₀ ℝ}
    (hδ : ∀ c ∈ δ.support, ∀ i, a i ≤ c.site i ∧
      c.site i + (if i ∈ (c.dirs : Finset ι) then 1 else 0) ≤ b i)
    {z : (ι → ℤ) →₀ ℤ} (hz : ∀ x ∈ z.support, ∀ i, a' i ≤ x i ∧ x i ≤ b' i)
    (hdiv : ∀ l : CubicalCell (ι → ℤ) ι 0 → ℝ,
      pairing δ (coboundary (fun i ↦ Pi.single i 1) 0 l) =
        q * z.sum fun x k ↦ (k : ℝ) * l (vertexEquiv x)) :
    ∃ (j : CubicalCell (ι → ℤ) ι 1 →₀ ℤ) (β : CubicalCell (ι → ℤ) ι 2 →₀ ℝ),
      (∀ c ∈ j.support, ∀ i, a' i ≤ c.site i ∧
        c.site i + (if i ∈ (c.dirs : Finset ι) then 1 else 0) ≤ b' i) ∧
      (∀ σ ∈ β.support, ∀ i, a i ≤ σ.site i ∧
        σ.site i + (if i ∈ (σ.dirs : Finset ι) then 1 else 0) ≤ b i) ∧
      (∀ l : CubicalCell (ι → ℤ) ι 0 → ℝ,
        pairing (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j)
          (coboundary (fun i ↦ Pi.single i 1) 0 l) =
          z.sum fun x k ↦ (k : ℝ) * l (vertexEquiv x)) ∧
      ∀ A : CubicalCell (ι → ℤ) ι 1 → ℝ, pairing δ A =
        pairing β (coboundary (fun i ↦ Pi.single i 1) 1 A) +
          q * pairing (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j) A := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hz0 : z.sum (fun _ k ↦ k) = 0 := by
    have h := hdiv fun _ ↦ 1
    have hd : coboundary (fun i : ι ↦ (Pi.single i 1 : ι → ℤ)) 0
        (fun _ : CubicalCell (ι → ℤ) ι 0 ↦ (1 : ℝ)) = 0 := by
      funext c
      obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective c
      rw [coboundary_zero_apply, sub_self, Pi.zero_apply]
    rw [hd, show pairing δ (0 : CubicalCell (ι → ℤ) ι 1 → ℝ) = 0 by simp [pairing]] at h
    simp only [mul_one] at h
    have h' : ((z.sum fun _ k ↦ k : ℤ) : ℝ) = 0 := by
      rw [Finsupp.sum, Int.cast_sum]
      exact (mul_eq_zero.1 h.symm).resolve_left hq
    exact_mod_cast h'
  obtain ⟨j, hj, hjl⟩ := exists_int_pairing_coboundary_eq_of_box a' b' hz hz0
  have hsupp : ∀ c ∈ (δ - q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j).support,
      ∀ i, a i ≤ c.site i ∧ c.site i + (if i ∈ (c.dirs : Finset ι) then 1 else 0) ≤ b i :=
    fun c hc i ↦ by
      rcases Finset.mem_union.1 (Finsupp.support_sub hc) with h | h
      · exact hδ c h i
      · have h' := hj c (Finsupp.support_mapRange (f := Int.castAddHom ℝ) (hf := map_zero _)
          (g := j) (Finsupp.support_smul h)) i
        exact ⟨(ha i).trans h'.1, h'.2.trans (hb i)⟩
  have hcyc : ∀ l : CubicalCell (ι → ℤ) ι 0 → ℝ,
      pairing (δ - q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j)
        (coboundary (fun i ↦ Pi.single i 1) 0 l) = 0 := fun l ↦ by
    rw [sub_eq_add_neg, pairing_add_left, pairing_neg_left, pairing_smul_left, hdiv, hjl]
    ring
  obtain ⟨β, hβ, hβA⟩ := exists_pairing_eq_pairing_coboundary_of_box a b hsupp hcyc
  refine ⟨j, β, hj, hβ, hjl, fun A ↦ ?_⟩
  rw [← hβA, sub_eq_add_neg, pairing_add_left, pairing_neg_left, pairing_smul_left]
  ring

/-- **The filling of an exponent** (QED3.tex 31a47c5:3731–3754, the splitting
`δ_a = d*β_a + q j_a` of eq:diag-polynomial-normal-form): a real chain `δ` on the links of the box
`∏ᵢ [aᵢ, bᵢ]` with `d*δ = q z` for an integer charge `z` on the vertices of the box and `q ≠ 0` is
`d*β + q j` with an integer chain `j` on the links of the box, `d*j = z`, and a real chain `β` on
the plaquettes of the box (the filling stays inside the support box):
`⟨δ, A⟩ = ⟨β, dA⟩ + q ⟨j, A⟩` for every field `A` (`exists_filling_of_subBox` at the box
itself). -/
theorem exists_filling_of_box (a b : ι → ℤ) {q : ℝ} (hq : q ≠ 0)
    {δ : CubicalCell (ι → ℤ) ι 1 →₀ ℝ}
    (hδ : ∀ c ∈ δ.support, ∀ i, a i ≤ c.site i ∧
      c.site i + (if i ∈ (c.dirs : Finset ι) then 1 else 0) ≤ b i)
    {z : (ι → ℤ) →₀ ℤ} (hz : ∀ x ∈ z.support, ∀ i, a i ≤ x i ∧ x i ≤ b i)
    (hdiv : ∀ l : CubicalCell (ι → ℤ) ι 0 → ℝ,
      pairing δ (coboundary (fun i ↦ Pi.single i 1) 0 l) =
        q * z.sum fun x k ↦ (k : ℝ) * l (vertexEquiv x)) :
    ∃ (j : CubicalCell (ι → ℤ) ι 1 →₀ ℤ) (β : CubicalCell (ι → ℤ) ι 2 →₀ ℝ),
      (∀ c ∈ j.support, ∀ i, a i ≤ c.site i ∧
        c.site i + (if i ∈ (c.dirs : Finset ι) then 1 else 0) ≤ b i) ∧
      (∀ σ ∈ β.support, ∀ i, a i ≤ σ.site i ∧
        σ.site i + (if i ∈ (σ.dirs : Finset ι) then 1 else 0) ≤ b i) ∧
      (∀ l : CubicalCell (ι → ℤ) ι 0 → ℝ,
        pairing (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j)
          (coboundary (fun i ↦ Pi.single i 1) 0 l) =
          z.sum fun x k ↦ (k : ℝ) * l (vertexEquiv x)) ∧
      ∀ A : CubicalCell (ι → ℤ) ι 1 → ℝ, pairing δ A =
        pairing β (coboundary (fun i ↦ Pi.single i 1) 1 A) +
          q * pairing (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j) A :=
  exists_filling_of_subBox a b a b (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hq hδ hz hdiv

/-- **The filling of the exponent of a gauge invariant monomial with the charge paths in a
sub-box** (QED3.tex 31a47c5:3731–3754, the splitting `δ_a = d*β_a + q j_a` of
eq:diag-polynomial-normal-form for a monomial `e^{i⟨δ, Â⟩} Ψ` with `d*δ = q 𝔮(Ψ)`, `q ≠ 0`): if
`supp δ` lies on the links of the box `∏ᵢ [aᵢ, bᵢ]` and the fields of `Ψ` lie over the vertices of
a sub-box `∏ᵢ [a'ᵢ, b'ᵢ]`, then `δ = d*β + q j` with an integer chain `j` on the links of the
sub-box carrying the charge, `d*j = 𝔮(Ψ)` (so `e^{iq⟨j, Â⟩} Ψ ∈ 𝒫` has the integer exponent `q j`,
:3731–3736), and a real chain `β` on the plaquettes of the box
(`e^{i⟨δ, Â⟩} = e^{i⟨β, dÂ⟩} e^{iq⟨j, Â⟩}`, the curvature character `φ_β` of the normal form;
`exists_filling_of_subBox` at the charge `z = ∑_{g ∈ Ψ} ±1_{π g}`). -/
theorem exists_chargePairing_filling_of_subBox {n : ℕ} {s : Type*}
    (a b a' b' : Fin (n + 1) → ℤ) (ha : ∀ i, a i ≤ a' i) (hb : ∀ i, b' i ≤ b i) {q : ℝ}
    (hq : q ≠ 0) {δ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℝ}
    {Ψ : Finset (CoverGen n s)}
    (hgi : ∀ l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ,
      pairing δ (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l Ψ)
    (hδ : ∀ c ∈ δ.support, ∀ i, a i ≤ c.site i ∧
      c.site i + (if i ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0) ≤ b i)
    (hΨ : ∀ g ∈ Ψ, ∀ i, a' i ≤ (ofLex g).1.1.1 i ∧ (ofLex g).1.1.1 i ≤ b' i) :
    ∃ (j : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℤ)
      (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ),
      (∀ c ∈ j.support, ∀ i, a' i ≤ c.site i ∧
        c.site i + (if i ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0) ≤ b' i) ∧
      (∀ σ ∈ β.support, ∀ i, a i ≤ σ.site i ∧
        σ.site i + (if i ∈ (σ.dirs : Finset (Fin (n + 1))) then 1 else 0) ≤ b i) ∧
      (∀ l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ,
        pairing (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j)
          (coboundary (fun i ↦ Pi.single i 1) 0 l) = chargePairing l Ψ) ∧
      ∀ A : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ, pairing δ A =
        pairing β (coboundary (fun i ↦ Pi.single i 1) 1 A) +
          q * pairing (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j) A := by
  classical
  set z : (Fin (n + 1) → ℤ) →₀ ℤ :=
    ∑ g ∈ Ψ, Finsupp.single (ofLex g).1.1.1 (![1, -1] (ofLex g).2 : ℤ) with hzdef
  have hcast : ∀ e : Fin 2, ((![1, -1] e : ℤ) : ℝ) = ![1, -1] e := fun e ↦ by
    fin_cases e <;> simp
  have hzl : ∀ l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ,
      (z.sum fun x k ↦ (k : ℝ) * l (vertexEquiv x)) = chargePairing l Ψ := fun l ↦ by
    rw [hzdef, ← Finsupp.sum_finsetSum_index (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
      chargePairing]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finsupp.sum_single_index (by simp), hcast]
  have hz : ∀ x ∈ z.support, ∀ i, a' i ≤ x i ∧ x i ≤ b' i := fun x hx ↦ by
    rw [Finsupp.mem_support_iff, hzdef, Finsupp.finsetSum_apply] at hx
    obtain ⟨g, hg, hgx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    rw [Finsupp.single_apply] at hgx
    split_ifs at hgx with hsite
    · rw [← hsite]
      exact hΨ g hg
    · exact absurd rfl hgx
  obtain ⟨j, β, hj, hβ, hjl, hA⟩ := exists_filling_of_subBox a b a' b' ha hb hq hδ hz fun l ↦ by
    rw [hgi, hzl]
  exact ⟨j, β, hj, hβ, fun l ↦ (hjl l).trans (hzl l), hA⟩

/-- **The filling of the exponent of a gauge invariant monomial** (QED3.tex 31a47c5:3731–3754,
the splitting `δ_a = d*β_a + q j_a` of eq:diag-polynomial-normal-form for a monomial
`e^{i⟨δ, Â⟩} Ψ` with `d*δ = q 𝔮(Ψ)`, `q ≠ 0`): if `supp δ` lies on the links of the box
`∏ᵢ [aᵢ, bᵢ]` and the fields of `Ψ` lie over its vertices, then `δ = d*β + q j` with an integer
chain `j` on the links of the box carrying the charge, `d*j = 𝔮(Ψ)`, and a real chain `β` on the
plaquettes of the box (`exists_chargePairing_filling_of_subBox` at the box itself). The normal form
itself is `exists_polynomial_normalForm` (DiagonalPolynomialNormalForm). -/
theorem exists_chargePairing_filling_of_box {n : ℕ} {s : Type*} (a b : Fin (n + 1) → ℤ) {q : ℝ}
    (hq : q ≠ 0) {δ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℝ}
    {Ψ : Finset (CoverGen n s)}
    (hgi : ∀ l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ,
      pairing δ (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l Ψ)
    (hδ : ∀ c ∈ δ.support, ∀ i, a i ≤ c.site i ∧
      c.site i + (if i ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0) ≤ b i)
    (hΨ : ∀ g ∈ Ψ, ∀ i, a i ≤ (ofLex g).1.1.1 i ∧ (ofLex g).1.1.1 i ≤ b i) :
    ∃ (j : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℤ)
      (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ),
      (∀ c ∈ j.support, ∀ i, a i ≤ c.site i ∧
        c.site i + (if i ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0) ≤ b i) ∧
      (∀ σ ∈ β.support, ∀ i, a i ≤ σ.site i ∧
        σ.site i + (if i ∈ (σ.dirs : Finset (Fin (n + 1))) then 1 else 0) ≤ b i) ∧
      (∀ l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ,
        pairing (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j)
          (coboundary (fun i ↦ Pi.single i 1) 0 l) = chargePairing l Ψ) ∧
      ∀ A : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ, pairing δ A =
        pairing β (coboundary (fun i ↦ Pi.single i 1) 1 A) +
          q * pairing (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j) A :=
  exists_chargePairing_filling_of_subBox a b a b (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hq hgi hδ hΨ

end Filling

end AbelianGauge
