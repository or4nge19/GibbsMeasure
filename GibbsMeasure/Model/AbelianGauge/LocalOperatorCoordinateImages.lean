/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CoordinateBound
public import GibbsMeasure.Model.AbelianGauge.LocalOperatorInsertionLocal
public import GibbsMeasure.Model.AbelianGauge.LocalOperatorInsertionBox

/-!
# The coordinate images of the local operator insertions

QED3.tex (31a47c5):3077–3081: "each translate or signed coordinate reflection of `G_X` is an
insertion `G_{X^g}` with `‖X^g‖ = ‖X‖`. The same holds for `G'_X`. The box `B^♯` transforms with
the insertion." This file states it for every image under a word of the coordinate group
(`coordWordObs`, the images of eq:diag-coordinate-bound).

* `IsWeylInsertion q w ρ t C z R G`: `G` is the covering insertion `G[k_X^{(t)}]` of an operator
  `X ∈ 𝔚(S, Λ)` with `‖X‖ = C`, at a source crossing placement (distinct lower chamber sites
  `(t₀, y_j; r_j)`, `r_j.left 0 = 1`, `r_j.right⁻¹ 0 = 0`, bonds of type `3`, the Hadamard
  crossing frame and the source crossing signs), an injective family of links whose endpoints are
  crossing sites, and the cube `B^♯(t₀, y) = cube z R`; the insertion is built from EVERY Gaussian
  presentation of `X` (they give one kernel, `Lp.sum_regularizedKernel_eq_of_sum_eq`).
  Witness: `isWeylInsertion_coverLatticeInsKernel` (the source insertion `G_X`, `t = 1/4`, or
  `G'_X`, `t = 1/8`).
* `IsWeylInsertion.obsTranslate` (translations, `X^g = X`), `IsWeylInsertion.obsReflect_spatial`
  (spatial mirrors, `X^g = J X J⁻¹`), `IsWeylInsertion.obsReflect_timePlane` (the mirror of the
  insertion's own link plane, `X^g = X*`, eq:diag-insertion-reflection) and
  `IsWeylInsertion.obsReflect_time` (every time mirror, through `obsReflect_translation_mul`).
* **`IsWeylInsertion.coordWordObs`**: the image under every word of the coordinate group is a
  Weyl insertion of the same norm whose cube is the image cube (QED3.tex 31a47c5:3077–3082).

These are the images entering eq:diag-coordinate-bound; the coordinate bound of `G_X` itself
(prop:diag-coordinate-insertions, the normalization of `Z_T[φ_β ∏_a G_{X_a}]` to the slice
estimate) is `IsWeylInsertion.coordinateBound` (CoordinateInsertionBound).
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Matrix ExteriorAlgebra AffineSignedPerm CubicalCell CubicalCochain
open scoped BoundedContinuousFunction

namespace AbelianGauge

variable {J S : Type*} [Fintype J] [Fintype S] [DecidableEq S]
  [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] [Nonempty J]

variable (J S) in
/-- **`G` is the covering insertion of a local operator of norm `C` with cube `B^♯ = cube z R`**
(QED3.tex 31a47c5:2954–2984, 3011–3021): there are a time `t₀`, crossing sites `y_j` with distinct
lower chamber sites `(t₀, y_j; r_j)` (the crossing bonds over `Λ`), `r_j.left 0 = 1`,
`r_j.right⁻¹ 0 = 0`, an injective family `L` of
links whose endpoints are crossing sites, and `X ∈ 𝔚(S, Λ)` with `‖X‖ = C`, such that
`B^♯(t₀, y) = cube z R` and, for every Gaussian presentation of `X`, `G` is the covering insertion
`G[k]` of its regularized kernel at heat parameter `t`, with bonds of type `3`, the Hadamard
crossing frame and the source crossing signs. -/
def IsWeylInsertion (q : ℝ) (w : Fin 4 → ℝ) (ρ t C : ℝ) (z : Fin 3 → ℝ) (R : ℝ)
    (G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) : Prop :=
  ∃ (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
    (L : S → (Fin 2 → ℤ) × Fin 2)
    (X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))),
    (∀ j, (rJ j).left 0 = 1) ∧ (∀ j, (rJ j).right⁻¹ 0 = 0) ∧ Function.Injective L ∧
    Function.Injective (fun j ↦ (yJ j, rJ j)) ∧
    (∀ σ, (∃ j, yJ j = (L σ).1) ∧ ∃ j, yJ j = (L σ).1 + Pi.single (L σ).2 1) ∧
    X ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge
      (fun σ ↦ linkEquiv (L σ)) ∧
    ‖X‖ = C ∧ insBoxSharpCenter t₀ yJ = z ∧ insBoxSharpRadius t₀ yJ = R ∧
    ∀ (κ : Type) [Fintype κ] (δ : κ → EuclideanSpace ℝ S) (Q : κ → Matrix S S ℝ)
      (lam : κ → S → ℂ) (cc : κ → ℂ)
      (Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
      (u : κ → EuclideanSpace ℝ S →ᵇ
        (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
          EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))),
      (∀ j, (Q j).PosSemidef) →
      (∀ j ξ, u j ξ = (cc j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Υ j) →
      X = ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j) →
      G = coverLatticeInsKernel (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3)
        hadamardUnitaryDouble
        (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
        w ρ q t₀ L yJ
        (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
          (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
          (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
            (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
          (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
            (WithLp.toLp 2 A) (WithLp.toLp 2 B)))

omit [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] [Nonempty J] in
/-- **The covering insertion of `X` does not depend on its Gaussian presentation**
(QED3.tex 31a47c5:3011–3016, `k_X^{(s)}` is a function of `X`): two presentations of one operator
give one covering insertion, at every placement and heat parameter `t > 0`. -/
theorem coverLatticeInsKernel_regularizedKernel_congr {spin : Type*} [Fintype spin]
    [LinearOrder (J × Fin 2 × spin)] {κ₀ κ : Type*} [Fintype κ₀] [Fintype κ]
    (x : J → (Fin 3 → ℤ) × SignedPerm (Fin 3)) (b : J → Fin 4) (V : Matrix spin spin ℂ)
    (ε : spin → ℤˣ) (w : Fin 4 → ℝ) (ρ q : ℝ) (t₀ : ℤ) (L : S → (Fin 2 → ℤ) × Fin 2)
    (yJ : J → Fin 2 → ℤ) {t : ℝ} (ht : 0 < t)
    {X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    {δ₀ : κ₀ → EuclideanSpace ℝ S} {Q₀ : κ₀ → Matrix S S ℝ} {lam₀ : κ₀ → S → ℂ}
    {cc₀ : κ₀ → ℂ}
    {Υ₀ : κ₀ → EuclideanSpace ℂ (Finset (J × Fin 2 × spin)) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × spin))}
    {u₀ : κ₀ → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × spin)) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × spin)))}
    (hQ₀ : ∀ j, (Q₀ j).PosSemidef)
    (hu₀ : ∀ j ξ, u₀ j ξ = (cc₀ j * EuclideanSpace.scaledGaussian (Q₀ j) (lam₀ j) ξ) • Υ₀ j)
    (hX₀ : X = ∑ j, Lp.weyl _ (δ₀ j) * Lp.fourierMultiplierStarAlgHom _ (u₀ j))
    {δ : κ → EuclideanSpace ℝ S} {Q : κ → Matrix S S ℝ} {lam : κ → S → ℂ} {cc : κ → ℂ}
    {Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × spin)) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × spin))}
    {u : κ → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × spin)) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × spin)))}
    (hQ : ∀ j, (Q j).PosSemidef)
    (hu : ∀ j ξ, u j ξ = (cc j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Υ j)
    (hX : X = ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j)) :
    coverLatticeInsKernel x b V ε w ρ q t₀ L yJ
        (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
          (Finset (J × Fin 2 × spin)) inferInstance inferInstance
          (@Finset.decidableEq (J × Fin 2 × spin)
            (@LinearOrder.toDecidableEq (J × Fin 2 × spin) inferInstance))).symm
          (Lp.regularizedKernel t (Q₀ j) (lam₀ j) (cc₀ j) (δ₀ j) (Υ₀ j)
            (WithLp.toLp 2 A) (WithLp.toLp 2 B))) =
      coverLatticeInsKernel x b V ε w ρ q t₀ L yJ
        (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
          (Finset (J × Fin 2 × spin)) inferInstance inferInstance
          (@Finset.decidableEq (J × Fin 2 × spin)
            (@LinearOrder.toDecidableEq (J × Fin 2 × spin) inferInstance))).symm
          (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
            (WithLp.toLp 2 A) (WithLp.toLp 2 B))) := by
  refine congrArg (coverLatticeInsKernel x b V ε w ρ q t₀ L yJ)
    (funext fun A ↦ funext fun B ↦ ?_)
  rw [← map_sum, ← map_sum, Lp.sum_regularizedKernel_eq_of_sum_eq ht hQ₀ lam₀ cc₀ δ₀ Υ₀ u₀ hu₀
    hQ lam cc δ Υ u hu (hX₀.symm.trans hX)]

/-- **Witness: the source insertion `G_X`** (QED3.tex 31a47c5:3018–3021): for `X ∈ 𝔚(S, Λ)` at
the source crossing placement (distinct crossing chamber sites), with an injective family of
links whose endpoints are crossing sites, the covering insertion of any Gaussian presentation of
`X` at heat parameter `t > 0`
(`t = 1/4`: `G_X`; `t = 1/8`: `G'_X`) is a Weyl insertion of norm `‖X‖` with cube `B^♯`. -/
theorem isWeylInsertion_coverLatticeInsKernel {κ₀ : Type*} [Fintype κ₀] {q : ℝ}
    (w : Fin 4 → ℝ) (ρ : ℝ) (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
    (hl : ∀ j, (rJ j).left 0 = 1) (hr : ∀ j, (rJ j).right⁻¹ 0 = 0)
    {L : S → (Fin 2 → ℤ) × Fin 2} (hL : Function.Injective L)
    (hJ : Function.Injective fun j ↦ (yJ j, rJ j))
    (hΛ : ∀ σ, (∃ j, yJ j = (L σ).1) ∧ ∃ j, yJ j = (L σ).1 + Pi.single (L σ).2 1)
    {t : ℝ} (ht : 0 < t)
    {X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hx : X ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge
      fun σ ↦ linkEquiv (L σ))
    {δ₀ : κ₀ → EuclideanSpace ℝ S} {Q₀ : κ₀ → Matrix S S ℝ} {lam₀ : κ₀ → S → ℂ}
    {cc₀ : κ₀ → ℂ}
    {Υ₀ : κ₀ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))}
    {u₀ : κ₀ → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))}
    (hQ₀ : ∀ j, (Q₀ j).PosSemidef)
    (hu₀ : ∀ j ξ, u₀ j ξ = (cc₀ j * EuclideanSpace.scaledGaussian (Q₀ j) (lam₀ j) ξ) • Υ₀ j)
    (hX₀ : X = ∑ j, Lp.weyl _ (δ₀ j) * Lp.fourierMultiplierStarAlgHom _ (u₀ j)) :
    IsWeylInsertion J S q w ρ t ‖X‖ (insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ)
      (coverLatticeInsKernel (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3)
        hadamardUnitaryDouble
        (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
        w ρ q t₀ L yJ
        (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
          (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
          (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
            (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
          (Lp.regularizedKernel t (Q₀ j) (lam₀ j) (cc₀ j) (δ₀ j) (Υ₀ j)
            (WithLp.toLp 2 A) (WithLp.toLp 2 B)))) := by
  refine ⟨t₀, yJ, rJ, L, X, hl, hr, hL, hJ, hΛ, hx, rfl, rfl, rfl, ?_⟩
  intro κ _ δ Q lam cc Υ u hQ hu hX
  exact coverLatticeInsKernel_regularizedKernel_congr _ _ _ _ w ρ q t₀ L yJ ht hQ₀ hu₀ hX₀ hQ
    hu hX

/-- A translate of a crossing site in time and space coordinates. -/
theorem cons_add_eq (t₀ : ℤ) (y : Fin 2 → ℤ) (v : Fin 3 → ℤ) :
    (Fin.cons t₀ y : Fin 3 → ℤ) + v = Fin.cons (t₀ + v 0) (y + Fin.tail v) := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [Fin.tail]

/-- **Translates of a Weyl insertion** (QED3.tex 31a47c5:3077–3082, "translations act by the
corresponding unitary relabeling"; the box transforms with the insertion): the translate by `v`
of a Weyl insertion of norm `C` with cube `cube z R` is a Weyl insertion of norm `C` with cube
`cube (z + v) R` (the same operator at the translated placement). -/
theorem IsWeylInsertion.obsTranslate {q : ℝ} {w : Fin 4 → ℝ} {ρ t C : ℝ} {z : Fin 3 → ℝ}
    {R : ℝ} {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)} (ht : 0 < t)
    (h : IsWeylInsertion J S q w ρ t C z R G) (v : Fin 3 → ℤ) :
    IsWeylInsertion J S q w ρ t C (z + intVec v) R (obsTranslate v G) := by
  obtain ⟨t₀, yJ, rJ, L, X, hl, hr, hL, hJ, hΛ, hx, hC, hz, hR, hG⟩ := h
  have hW := localWeylAlgebra_translate 0 q
    (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge
    (fun σ ↦ linkEquiv (L σ)) (Fin.tail v)
  refine ⟨t₀ + v 0, fun j ↦ yJ j + Fin.tail v, rJ, fun σ ↦ ((L σ).1 + Fin.tail v, (L σ).2), X,
    hl, hr, fun σ σ' hσ ↦ hL ?_, fun j j' h ↦ by
      simp only [Prod.mk.injEq] at h
      exact hJ (Prod.ext (add_right_cancel h.1) h.2), fun σ ↦ ?_,
    (Iff.of_eq (congrArg (X ∈ ·) hW)).2 hx, hC,
    ?_, (insBoxSharp_translate t₀ yJ v).2.trans hR, fun κ _ δ Q lam cc Υ u hQ hu hX ↦ ?_⟩
  · have h1 := congrArg Prod.fst hσ
    have h2 := congrArg Prod.snd hσ
    exact Prod.ext (add_right_cancel h1) h2
  · obtain ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩ := hΛ σ
    refine ⟨⟨j, ?_⟩, ⟨j', ?_⟩⟩
    · dsimp only
      rw [hj]
    · dsimp only
      rw [hj']
      abel
  · rw [(insBoxSharp_translate t₀ yJ v).1, hz]
  · rw [hG κ δ Q lam cc Υ u hQ hu hX, (obsTranslate_coverLatticeInsKernel_localWeyl v _ _ _ _ w
      ρ q t₀ L yJ ht hQ hu hX hQ hu hX).2]
    congr 1
    funext j
    exact Prod.ext (cons_add_eq _ _ _) rfl

/-- A spatial coordinate mirror of the cover acts on the spatial coordinates of a site. -/
theorem mirror_succ_smul_cons (ν : Fin 2) (c t₀ : ℤ) (y : Fin 2 → ℤ) :
    mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply]) c •
        (Fin.cons t₀ y : Fin 3 → ℤ) =
      Fin.cons t₀ (mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) c •
        y) := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp [mirrorReflection_single_smul_apply, (Fin.succ_ne_zero ν).symm]
  · simp [mirrorReflection_single_smul_apply, Fin.succ_inj]

/-- A coordinate mirror moves a unit step in its direction backwards and fixes the others. -/
theorem mirror_smul_add_single (ν ν' : Fin 2) (c : ℤ) (y : Fin 2 → ℤ) :
    mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) c •
        (y + Pi.single ν' 1) =
      mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) c • y +
        (if ν' = ν then -Pi.single ν 1 else Pi.single ν' 1) := by
  funext i
  simp only [mirrorReflection_single_smul_apply, Pi.add_apply, Int.cast_id]
  by_cases hi : i = ν <;> by_cases hν : ν' = ν
  · subst hi hν
    simp
    ring
  · subst hi
    simp [hν, Ne.symm hν]
  · subst hν
    simp [hi]
  · simp [hi, hν]

/-- **Spatial reflections of a Weyl insertion** (QED3.tex 31a47c5:3055–3082, "each … signed
coordinate reflection of `G_X` is an insertion `G_{X^g}` with `‖X^g‖ = ‖X‖`"; the box transforms
with the insertion): the Grassmann reflection (`obsReflect` with `J = γ_{ν+1}`) of a Weyl insertion
of norm `C` with cube `cube z R` in the mirror `x_{ν+1} ↦ c - x_{ν+1}` is a Weyl insertion of norm
`C` (the operator `J X J⁻¹`) with cube `cube (g z) R`. -/
theorem IsWeylInsertion.obsReflect_spatial {q : ℝ} (hq : 0 < q) {w : Fin 4 → ℝ}
    {ρ t C : ℝ} {z : Fin 3 → ℝ} {R : ℝ}
    {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)} (ht : 0 < t)
    (h : IsWeylInsertion J S q w ρ t C z R G) (ν : Fin 2) (c : ℤ) :
    IsWeylInsertion J S q w ρ t C
      (mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply]) c • z) R
      (obsReflect (mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply]) c)
        (fromBlocks (pauli ν.succ) 0 0 (-pauli ν.succ)) G) := by
  classical
  obtain ⟨t₀, yJ, rJ, L, X, hl, hr, hL, hJ, hΛ, hx, hC, hz, hR, hG⟩ := h
  have hg : (mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply])
      c).right = SemidirectProduct.inl (Pi.mulSingle ν.succ (-1)) :=
    right_mirrorReflection_single ν.succ c
  refine ⟨t₀, fun j ↦ mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) c •
      yJ j, fun j ↦ (mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply])
        c).right * rJ j,
    fun σ ↦ (mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) c •
      (L σ).1 - (if (L σ).2 = ν then Pi.single ν 1 else 0), (L σ).2),
    (pauliLocalReflection ν L).arrowCongrSL (pauliLocalReflection ν L) X,
    fun j ↦ ?_, fun j ↦ ?_, fun σ σ' hσ ↦ ?_, fun j j' h ↦ by
      simp only [Prod.mk.injEq] at h
      exact hJ (Prod.ext (MulAction.injective _ h.1) (mul_left_cancel h.2)),
    fun σ ↦ ?_, pauliLocalReflection_mem_localWeylAlgebra ν c yJ L hx,
    (norm_pauliLocalReflection_conj ν L X).trans hC, ?_,
    (insBoxSharp_mirror t₀ yJ ν c).2.trans hR, fun κ _ δ Q lam cc Υ u hQ hu hX ↦ ?_⟩
  · rw [hg, SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      map_one, MulAut.one_apply, Pi.mul_apply, hl j,
      Pi.mulSingle_eq_of_ne (Fin.succ_ne_zero ν).symm, one_mul]
  · rw [hg, SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul, hr j]
  · have h2 := congrArg Prod.snd hσ
    have h1 := congrArg Prod.fst hσ
    dsimp only at h1 h2
    rw [h2, sub_left_inj] at h1
    exact hL (Prod.ext (MulAction.injective _ h1) h2)
  · obtain ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩ := hΛ σ
    dsimp only
    by_cases hν : (L σ).2 = ν
    · refine ⟨⟨j', ?_⟩, ⟨j, ?_⟩⟩
      · rw [hj', mirror_smul_add_single]
        simp only [hν, ↓reduceIte, sub_eq_add_neg]
      · rw [hj]
        simp only [hν, ↓reduceIte, sub_add_cancel]
    · refine ⟨⟨j, ?_⟩, ⟨j', ?_⟩⟩
      · rw [hj]
        simp only [hν, ↓reduceIte, sub_zero]
      · rw [hj', mirror_smul_add_single]
        simp only [hν, ↓reduceIte, sub_zero]
  · rw [(insBoxSharp_mirror t₀ yJ ν c).1, hz]
  · obtain ⟨n, δ₀, Q₀, lam₀, a₀, M₀, u₀, hQ₀, -, -, hu₀, hX₀⟩ :=
      exists_sum_weyl_mul_gaussian_hasIntegerCharge hx
    rw [hG (Fin n) δ₀ Q₀ lam₀ a₀ _ u₀ hQ₀ hu₀ hX₀, obsReflect_coverLatticeInsKernel_localWeyl hq ν c
      _ _ w ρ t₀ yJ L ht hx hQ₀ hu₀ hX₀ hQ hu hX]
    congr 1
    funext j
    exact Prod.ext (mirror_succ_smul_cons ν c t₀ (yJ j)) rfl

/-- **The time reflection of a Weyl insertion at its link plane** (QED3.tex 31a47c5:3045–3053,
eq:diag-insertion-reflection, `Θ_c G_X = G_{X*}`): the Grassmann reflection (`J = γ₀`) of a Weyl
insertion at the plane `t₀ + ½` of its placement is the Weyl insertion of `X*` at the same
placement, with the same cube. -/
theorem IsWeylInsertion.obsReflect_timePlane {q : ℝ} {w : Fin 4 → ℝ} {ρ t C : ℝ}
    {z : Fin 3 → ℝ} {R : ℝ} {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)} (ht : 0 < t)
    {t₀ : ℤ} {yJ : J → Fin 2 → ℤ} {rJ : J → SignedPerm (Fin 3)} {L : S → (Fin 2 → ℤ) × Fin 2}
    {X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hl : ∀ j, (rJ j).left 0 = 1) (hr : ∀ j, (rJ j).right⁻¹ 0 = 0) (hL : Function.Injective L)
    (hJ : Function.Injective fun j ↦ (yJ j, rJ j))
    (hΛ : ∀ σ, (∃ j, yJ j = (L σ).1) ∧ ∃ j, yJ j = (L σ).1 + Pi.single (L σ).2 1)
    (hx : X ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge
      (fun σ ↦ linkEquiv (L σ)))
    (hC : ‖X‖ = C) (hz : insBoxSharpCenter t₀ yJ = z) (hR : insBoxSharpRadius t₀ yJ = R)
    (hG : ∀ (κ : Type) [Fintype κ] (δ : κ → EuclideanSpace ℝ S) (Q : κ → Matrix S S ℝ)
      (lam : κ → S → ℂ) (cc : κ → ℂ)
      (Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
      (u : κ → EuclideanSpace ℝ S →ᵇ
        (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
          EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))),
      (∀ j, (Q j).PosSemidef) →
      (∀ j ξ, u j ξ = (cc j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Υ j) →
      X = ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j) →
      G = coverLatticeInsKernel (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3)
        hadamardUnitaryDouble
        (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
        w ρ q t₀ L yJ
        (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
          (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
          (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
            (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
          (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
            (WithLp.toLp 2 A) (WithLp.toLp 2 B)))) :
    IsWeylInsertion J S q w ρ t C z R
      (obsReflect (mirrorReflection (Pi.single (0 : Fin 3) 1)
        (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1))
        (fromBlocks (pauli 0) 0 0 (-pauli 0)) G) := by
  refine ⟨t₀, yJ, rJ, L, star X, hl, hr, hL, hJ, hΛ, star_mem hx, (norm_star X).trans hC, hz, hR,
    fun κ _ δ Q lam cc Υ u hQ hu hX ↦ ?_⟩
  obtain ⟨n, δ₀, Q₀, lam₀, a₀, M₀, u₀, hQ₀, -, -, hu₀, hX₀⟩ :=
    exists_sum_weyl_mul_gaussian_hasIntegerCharge hx
  rw [hG (Fin n) δ₀ Q₀ lam₀ a₀ _ u₀ hQ₀ hu₀ hX₀]
  exact (obsReflect_timeMirror_coverLatticeInsKernel_localWeyl _ _ w ρ t₀ yJ L ht hx hQ₀ hu₀
    hX₀ hQ hu hX).2.2 fun j ↦ timeMirror_chamberSite_eq_chamberNeighbor_last t₀ (yJ j) (hl j) (hr j)

/-- **Time reflections of a Weyl insertion** (QED3.tex 31a47c5:3045–3053, 3077–3082): the
Grassmann reflection (`J = γ₀`) of a Weyl insertion of norm `C` with cube `cube z R` in every time
mirror `x₀ ↦ c - x₀` is a Weyl insertion of norm `C` (the operator `X*` at the plane
`(c - t₀ - 1) + ½`) with cube `cube (g z) R`: the mirror is the reflection at the insertion's own
plane followed by a translation (`mirrorReflection_single_eq_translation_mul`,
`obsReflect_translation_mul`). -/
theorem IsWeylInsertion.obsReflect_time {q : ℝ} {w : Fin 4 → ℝ} {ρ t C : ℝ} {z : Fin 3 → ℝ}
    {R : ℝ} {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)} (ht : 0 < t)
    (h : IsWeylInsertion J S q w ρ t C z R G) (c : ℤ) :
    IsWeylInsertion J S q w ρ t C
      (mirrorReflection (Pi.single (0 : Fin 3) 1) (by simp [dotProduct, Pi.single_apply]) c • z) R
      (obsReflect (mirrorReflection (Pi.single (0 : Fin 3) 1)
        (by simp [dotProduct, Pi.single_apply]) c) (fromBlocks (pauli 0) 0 0 (-pauli 0)) G) := by
  obtain ⟨t₀, yJ, rJ, L, X, hl, hr, hL, hJ, hΛ, hx, hC, hz, hR, hG⟩ := h
  have h2 := (IsWeylInsertion.obsReflect_timePlane ht hl hr hL hJ hΛ hx hC hz hR
    hG).obsTranslate ht
    ((c - (2 * t₀ + 1)) • Pi.single 0 1)
  have hobs : obsReflect (mirrorReflection (Pi.single (0 : Fin 3) 1)
      (by simp [dotProduct, Pi.single_apply]) c) (fromBlocks (pauli 0) 0 0 (-pauli 0)) G =
      AbelianGauge.obsTranslate ((c - (2 * t₀ + 1)) • Pi.single 0 1) (obsReflect (mirrorReflection
        (Pi.single (0 : Fin 3) 1) (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1))
        (fromBlocks (pauli 0) 0 0 (-pauli 0)) G) := by
    rw [mirrorReflection_single_eq_translation_mul 0 c (2 * t₀ + 1), obsReflect_translation_mul]
  have hz' : mirrorReflection (Pi.single (0 : Fin 3) 1) (by simp [dotProduct, Pi.single_apply])
      c • z = z + intVec ((c - (2 * t₀ + 1)) • Pi.single 0 1) := by
    rw [← hz, ← (insBoxSharp_timeMirror t₀ yJ c).1, ← (insBoxSharp_translate t₀ yJ _).1]
    have h0 : t₀ + ((c - (2 * t₀ + 1)) • Pi.single 0 1 : Fin 3 → ℤ) 0 = c - t₀ - 1 := by
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      ring
    have h1 : (fun j ↦ yJ j + Fin.tail ((c - (2 * t₀ + 1)) • Pi.single 0 1 : Fin 3 → ℤ)) = yJ :=
      funext fun j ↦ by
        have : Fin.tail ((c - (2 * t₀ + 1)) • Pi.single 0 1 : Fin 3 → ℤ) = 0 := by
          funext i
          simp [Fin.tail, Fin.succ_ne_zero]
        rw [this, add_zero]
    rw [h0, h1]
  rw [hobs, hz']
  exact h2

/-- **Every coordinate image of a Weyl insertion is a Weyl insertion of the same norm**
(QED3.tex 31a47c5:3077–3082: "each translate or signed coordinate reflection of `G_X` is an
insertion `G_{X^g}` with `‖X^g‖ = ‖X‖ … The box `B^♯` transforms with the insertion"): the image
under every word of the coordinate group (`coordWordObs` with the original Pauli family, the images
of eq:diag-coordinate-bound) of a Weyl insertion of norm `C` with cube `cube z R` is a Weyl
insertion of norm `C` with cube `cube (g z) R`, `g = coordWordAff W`. -/
theorem IsWeylInsertion.coordWordObs {q : ℝ} (hq : 0 < q) {w : Fin 4 → ℝ} {ρ t C : ℝ}
    {z : Fin 3 → ℝ} {R : ℝ} {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)} (ht : 0 < t)
    (h : IsWeylInsertion J S q w ρ t C z R G) (W : List ((Fin 3 → ℤ) ⊕ (Fin 3 × ℤ))) :
    IsWeylInsertion J S q w ρ t C (coordWordAff W • z) R
      (coordWordObs (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) W G) := by
  induction W with
  | nil => simpa using h
  | cons m W ih =>
    rw [coordWordObs_cons, coordWordAff_cons, mul_smul]
    rcases m with v | ⟨μ, c⟩
    · change IsWeylInsertion J S q w ρ t C (AffineSignedPerm.translation v • _) R
        (AbelianGauge.obsTranslate v _)
      rw [translation_smul_real]
      exact ih.obsTranslate ht v
    · rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨ν, rfl⟩
      · exact ih.obsReflect_time ht c
      · exact ih.obsReflect_spatial hq ht ν c

end AbelianGauge
