/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxCharacterIntegral

/-!
# Reflected character integrals of the extended tilted laws as transported readings

QED3.tex 31a47c5:4076–4084 ("Fix a coordinate link reflection `θ_c` and a curvature character
`P = φ_β` … Apply thm:diag-polynomial-reduction to `P` and its reflection"): the expectation of
the pulled-back character `φ_β ∘ g*` (`g` any lattice isometry of `ℤ^{n+1}`, in particular a
coordinate link reflection `θ_c`, `coordinateField`) in the periodic extension of a tilted
curvature law is the tilted functional of the transported reading
`isometryPull r p g S S' (boxCurvatureChar r B (reflectedTorus p g) β)`, the integrand estimated
for every `g` by `exists_charTwoLayer_forall_isometry_diagTorus`.

* `fieldPull_periodicExtension`: `g* ũ` is the periodic extension, along the reflected torus, of
  the pullback of `u` by the torus isometry of `g`.
* `char_fieldPull_periodicExtension`: `φ_β(g* ũ) = φ_{(φ_g*)⁻¹ β_X}(u)`, `β_X` the reading of `β`
  on the reflected torus (injective on `B`); `expPullback_symm_boxPush_ne_zero`: the transported
  exponent of a nonzero `β` is nonzero.
* `integral_char_fieldPull_map_periodicExtension_tilted`,
  `eventually_integral_char_fieldPull_eq_tiltedValue_diagTorus`,
  `eventually_integral_char_fieldPull_eq_tiltedValue_of_tilted_family`:
  `∫ φ_β ∘ g* dμ = μ(φ_β^g)` on a rectangular torus, on `D_i`, and for the comparison laws of
  `hrefl`.
* `coordinateField_eq_fieldPull_mirrorReflection`: the coordinate link reflection `x_μ ↦ a - x_μ`
  on fields is the field action of `mirrorReflection e_μ a`;
  `eventually_integral_char_coordinateField_eq_tiltedValue_of_tilted_family`: the reflected
  character integral of `IsIteratedLimit.measurePreserving_of_forall_char`.
* `exists_planeWindow_box`, `exists_planeWindow_integral_char_of_tilted_family`: the planes
  `lo, …, lo + d + N₂ + 2` with `lo + d + 1 = t₀` and the box `B` of a curvature character, chosen
  once, with the hypothesis on `β` of `exists_charTwoLayer_forall_isometry_diagTorus` and the
  character integrals for every `g`.

The transported reading is LINEAR (`isometryPull`, spin intertwiner `(S, S')`): at `g = θ_c` it is
the torus form of `obsIsometry`, not of the antilinear reflection `obsReflect` of the two-layer
principle (lanes/c10/r99/NOTES.md).
-/

@[expose] public section

noncomputable section

open Finset CubicalCell CubicalCochain AffineSignedPerm MeasureTheory Matrix

namespace AbelianGauge

/-! ### Pulled-back characters of periodic extensions -/

section Pull

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
  (g : AffineSignedPerm (Fin (n + 1)))

/-- **The field action of `g` on a periodic extension**: `g* ũ` is the periodic extension, along
the reflected torus `p ∘ R`, of the pullback of `u` by the torus isometry of `g`. -/
theorem fieldPull_periodicExtension {k : ℕ} (u : CubicalCell X (Fin (n + 1)) k → ℝ) :
    fieldPull g k (RandomField.periodicExtension p k u) =
      RandomField.periodicExtension (reflectedTorus p g) k
        (pullback (torusIsometry p g).toFun (torusIsometry p g).dirs (torusIsometry p g).sign
          (fun μ ↦ p (Pi.single μ 1)) k u) :=
  (pullback_torusIsometry_comp p g u).symm

variable [DecidableEq X] [Fintype X] {B : Finset (Fin (n + 1) → ℤ)}

/-- **The pulled-back character of a periodic extension**: on a reflected torus injective on `B`,
for `β` based in `B`, `φ_β(g* ũ) = φ_{(φ_g*)⁻¹ β_X}(u)`, `β_X = boxPush B (p ∘ R) β`. -/
theorem char_fieldPull_periodicExtension (hp : Set.InjOn (reflectedTorus p g) B) {k : ℕ}
    {β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k →₀ ℝ} (hβ : ∀ c ∈ β.support, c.site ∈ B)
    (u : CubicalCell X (Fin (n + 1)) k → ℝ) :
    RandomField.char β (fieldPull g k (RandomField.periodicExtension p k u)) =
      RandomField.char (((torusIsometry p g).expPullback k).symm
        (Finsupp.equivFunOnFinite.symm (boxPush B (reflectedTorus p g) β))) u := by
  rw [fieldPull_periodicExtension, char_periodicExtension_eq_boxPush hp hβ]
  have h := (torusIsometry p g).char_expPullback_pullback (((torusIsometry p g).expPullback k).symm
    (Finsupp.equivFunOnFinite.symm (boxPush B (reflectedTorus p g) β))) u
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

/-- **The transported exponent of a nonzero exponent is nonzero** (the reflected character
integrals are not about the trivial character; witness of a nonzero `β`:
`exists_integral_char_witness_diagTorus`). -/
theorem expPullback_symm_boxPush_ne_zero (hp : Set.InjOn (reflectedTorus p g) B) {k : ℕ}
    {β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k →₀ ℝ} (hβ : ∀ c ∈ β.support, c.site ∈ B)
    (hβ0 : β ≠ 0) : ((torusIsometry p g).expPullback k).symm
      (Finsupp.equivFunOnFinite.symm (boxPush B (reflectedTorus p g) β)) ≠ 0 :=
  (LinearEquiv.map_ne_zero_iff _).2 (equivFunOnFinite_symm_boxPush_ne_zero hp hβ hβ0)

end Pull

/-! ### The reflected character integrals -/

section Integral

variable {n : ℕ} {t : Type*} [DecidableEq t] [Fintype t] {σ : Fin (n + 1) → Matrix t t ℂ}
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {r : ℝ}

/-- **The pulled-back character integrals of the extended tilted law are tilted values of the
transported readings** (QED3.tex 31a47c5:4076–4084): on a rectangular torus whose reflected torus
by `g` is injective on a box `B` carrying the support of `β`, for every pair `(S, S')`,
`∫ φ_β ∘ g* d(((𝒫 ∘ F⁻¹).tilted (s torusFold O)) ∘ ext⁻¹) = μ^s(φ_β^g)`,
`φ_β^g = isometryPull r p g S S' (boxCurvatureChar r B (reflectedTorus p g) β)`. -/
theorem integral_char_fieldPull_map_periodicExtension_tilted {α : Type*}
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
    (g : AffineSignedPerm (Fin (n + 1))) (S S' : Matrix (t ⊕ t) (t ⊕ t) ℂ)
    {B : Finset (Fin (n + 1) → ℤ)}
    (hp : Set.InjOn (reflectedTorus (QuotientAddGroup.mk' (frameLattice nf per)) g) B)
    {β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ} (hβ : ∀ c ∈ β.support, c.site ∈ B) :
    ∫ F, RandomField.char β (fieldPull g 2 F) ∂((((chamberLaw
        (QuotientAddGroup.mk' (frameLattice nf per)) σ w ρ M τ r).map (fieldStrength _ r 1)).tilted
          fun F ↦ s * torusFold A W 2 O F).map
            (RandomField.periodicExtension (QuotientAddGroup.mk (s := frameLattice nf per)) 2)) =
      tiltedValue (QuotientAddGroup.mk' (frameLattice nf per))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r (arrayTilt nf A W per 2 cO) s
        (isometryPull r (QuotientAddGroup.mk' (frameLattice nf per)) g S S'
          (boxCurvatureChar r B (reflectedTorus (QuotientAddGroup.mk' (frameLattice nf per)) g)
            β)) := by
  rw [integral_map (RandomField.measurable_periodicExtension _ 2).aemeasurable
    (Continuous.aestronglyMeasurable (f := fun F ↦ RandomField.char β (fieldPull g 2 F))
      ((RandomField.char β).continuous.comp (continuous_fieldPull g 2)))]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun u ↦
    char_fieldPull_periodicExtension _ g hp hβ u)).trans ?_
  rw [isometryPull_boxCurvatureChar]
  exact (tiltedValue_arrayTilt_smul_one_eq_integral_tilted w ρ M τ hσ hr hσσ hw hρ cO hO s
    (RandomField.char _).continuous.measurable).symm

open Classical in
/-- **The pulled-back character integrals of the extended tilted laws of `D_i`**: for every
lattice isometry `g`, every pair `(S, S')`, every finitely supported `β` based in a box `B`, every
background `τᵢ` and every strength `s`, eventually in `i`, `∫ φ_β ∘ g* dμᵢˢ = μᵢˢ(φ_β^g)`. -/
theorem eventually_integral_char_fieldPull_eq_tiltedValue_diagTorus {n k' : ℕ → ℕ}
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
    (g : AffineSignedPerm (Fin 3)) (S S' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    {B : Finset (Fin 3 → ℤ)} {β : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ}
    (hβ : ∀ c ∈ β.support, c.site ∈ B) :
    ∀ᶠ i in Filter.atTop, ∀ s : ℝ,
      ∫ F, RandomField.char β (fieldPull g 2 F) ∂((((chamberLaw (QuotientAddGroup.mk'
          (frameLattice diagFrame ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ),
            ((2 * k' i : ℕ) : ℤ)])) pauli w ρ M (τ i) r).map (fieldStrength _ r 1)).tilted
              fun F ↦ s * torusFold A (2 * h) 2 O F).map
                (RandomField.periodicExtension (QuotientAddGroup.mk (s := frameLattice diagFrame
                  ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) 2)) =
        tiltedValue (QuotientAddGroup.mk' (frameLattice diagFrame
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (τ i) r
          (arrayTilt diagFrame A (2 * h)
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) s
          (isometryPull r (QuotientAddGroup.mk' (frameLattice diagFrame
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) g S S'
            (boxCurvatureChar r B (reflectedTorus (QuotientAddGroup.mk' (frameLattice diagFrame
              ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) g) β)) := by
  filter_upwards [eventually_injOn_mk_diagTorus hn hk' ((Finset.finite_toSet B).image (g • ·))]
    with i hi s
  exact integral_char_fieldPull_map_periodicExtension_tilted w ρ M (τ i) isHermitian_pauli hr
    pauli_mul_add_pauli_mul (fun j ↦ (hw j).ne') ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne cO hO s
    g S S' (injOn_reflectedTorus hi) hβ

open Classical in
/-- **The pulled-back character integrals of the comparison laws** (the laws `μ i k` of the
hypothesis `hrefl` of `exists_mem_reflectionPositiveLaws_integral_le_of_fold`, antiperiodic
background): for every lattice isometry `g`, every pair `(S, S')` and every finitely supported
`β` based in a box `B`, eventually in `i`, for every `k`,
`∫ φ_β ∘ g* dμ i k = μᵢ^{t k}(φ_β^g)`, `φ_β^g = isometryPull r pᵢ g S S'
(boxCurvatureChar r B (reflectedTorus pᵢ g) β)`. At `g = 1` the left side is `∫ φ_β dμ i k`
(`fieldPull_one`). -/
theorem eventually_integral_char_fieldPull_eq_tiltedValue_of_tilted_family {n : ℕ → ℕ}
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
    (g : AffineSignedPerm (Fin 3)) (S S' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    {B : Finset (Fin 3 → ℤ)} {β : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ}
    (hβ : ∀ c ∈ β.support, c.site ∈ B) :
    ∀ᶠ i in Filter.atTop, ∀ k,
      ∫ F, RandomField.char β (fieldPull g 2 F)
          ∂(μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
        tiltedValue (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r
          (arrayTilt diagFrame A (2 * h) ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ),
            ((2 * (n i / 2) : ℕ) : ℤ)] 2 cO) (t k)
          (isometryPull r (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) g S S'
            (boxCurvatureChar r B (reflectedTorus (QuotientAddGroup.mk' (diagTorus
              ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) g) β)) := by
  filter_upwards [hμ, eventually_injOn_mk_diagTorus (tendsto_two_mul_div_two hn)
    (k' := fun i ↦ n i / 2) (Filter.Eventually.of_forall fun _ ↦ rfl)
    ((Finset.finite_toSet B).image (g • ·))] with i hμi hi k
  obtain ⟨jQ, jW, hk⟩ := hμi
  obtain rfl : jQ = iQ i := Subsingleton.elim _ _
  obtain rfl : jW = iW i := Subsingleton.elim _ _
  rw [hk k]
  let : Fintype ((Fin 3 → ℤ) ⧸ frameLattice diagFrame ![2 * ((n i / 2 : ℕ) : ℤ),
    2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)]) := iQ i
  let : LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice diagFrame ![2 * ((n i / 2 : ℕ) : ℤ),
    2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)]) × SignedPerm (Fin 3)) ×
      (Fin 2 ⊕ Fin 2)) := iL i
  exact integral_char_fieldPull_map_periodicExtension_tilted w ρ M _ isHermitian_pauli hr
    pauli_mul_add_pauli_mul (fun j ↦ (hw j).ne') ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne cO hO
    (t k) g S S' (injOn_reflectedTorus hi) hβ

end Integral

/-! ### The coordinate link reflections -/

section Coordinate

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The coordinate reflection `x_μ ↦ a - x_μ` on fields is the field action of the mirror
reflection** `mirrorReflection e_μ a` (for `a` odd, the link plane `x_μ = a/2`). -/
theorem coordinateField_eq_fieldPull_mirrorReflection (μ : ι) (a : ℤ) (k : ℕ)
    (F : CubicalCell (ι → ℤ) ι k → ℝ) :
    coordinateField μ a k F = fieldPull
      (mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) a) k F := by
  rw [fieldPull_mirrorReflection_single]
  have h : (fun z ↦ mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) a •
      z) = (LatticeReflection.coordinatePlane μ a).toFun := by
    funext z j
    rw [mirrorReflection_smul, LatticeReflection.coordinatePlane_apply]
    by_cases hj : j = μ
    · subst hj
      simp [dotProduct, Pi.single_apply]
      ring
    · simp [dotProduct, Pi.single_apply, hj]
  rw [h]
  rfl

end Coordinate

/-! ### The reflected character integral of the comparison laws -/

section Reflection

open Classical in
/-- **The reflected character integrals of the comparison laws are tilted values of the
transported reading at the cut reflection** (QED3.tex 31a47c5:4076–4084; the integrand
`∫ φ_β (θ F) dμ i k` of `IsIteratedLimit.measurePreserving_of_forall_char` at
`θ = coordinateField j a 2`): eventually in `i`, for every `k`,
`∫ φ_β ∘ θ_c* dμ i k = μᵢ^{t k}(isometryPull r pᵢ θ_c S S' (boxCurvatureChar r B (pᵢ ∘ R) β))`,
`θ_c = mirrorReflection e_j a`, for every pair `(S, S')`. The transport is LINEAR; it is not the
antilinear reflection `Θ_c` of the two-layer principle (lanes/c10/r99/NOTES.md). -/
theorem eventually_integral_char_coordinateField_eq_tiltedValue_of_tilted_family {n : ℕ → ℕ}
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
    [∀ i, Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
      ((2 * (n i / 2) : ℕ) : ℤ))]
    [∀ i, LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ)
      ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ i, Fintype (torusWallGroup diagFrame A (2 * h)
      ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)])]
    (j : Fin 3) (a : ℤ) (S S' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    {B : Finset (Fin 3 → ℤ)} {β : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ}
    (hβ : ∀ c ∈ β.support, c.site ∈ B) :
    ∀ᶠ i in Filter.atTop, ∀ k,
      ∫ F, RandomField.char β (coordinateField j a 2 F)
          ∂(μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
        tiltedValue (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r
          (arrayTilt diagFrame A (2 * h) ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ),
            ((2 * (n i / 2) : ℕ) : ℤ)] 2 cO) (t k)
          (isometryPull r (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
            ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)))
            (mirrorReflection (Pi.single j 1) (by simp [dotProduct, Pi.single_apply]) a) S S'
            (boxCurvatureChar r B (reflectedTorus (QuotientAddGroup.mk' (diagTorus
              ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)))
              (mirrorReflection (Pi.single j 1) (by simp [dotProduct, Pi.single_apply]) a))
                β)) := by
  refine (eventually_integral_char_fieldPull_eq_tiltedValue_of_tilted_family hn hw hρ M hr cO hO t
    μ hμ (mirrorReflection (Pi.single j 1) (by simp [dotProduct, Pi.single_apply]) a) S S'
      hβ).mono fun i hi k ↦ ?_
  rw [← hi k]
  exact integral_congr_ae (Filter.Eventually.of_forall fun F ↦
    congrArg (RandomField.char β) (coordinateField_eq_fieldPull_mirrorReflection j a 2 F))

end Reflection

/-! ### The plane window and the box, chosen once -/

section Window

variable {n : ℕ}

/-- **The plane window and the box of a curvature character, chosen once**: for a finitely
supported plaquette exponent `β`, a direction `μ`, a lower plane `t₀` of the cut `t₀ + ½` and a
depth `m d N₂`, there are `lo`, `d`, `N₂` with `lo + d + 1 = t₀` and a box `B` such that `β` lives
on the planes `lo ≤ x_μ ≤ lo + d + N₂ + 2` at depth `m d N₂` inside `B` (the hypothesis on `β` of
`exists_charTwoLayer_forall_isometry_diagTorus` at `m d N₂ = D + 8·2 + 4 + (d + N₂)(4·2 + 7) +
2(d + 1 + N₂) + 4`): `lo = min (t₀ - 1) (-R)`, `N₂ = (R - t₀)⁺`, `B` the cube of radius
`R + m d N₂`, `R` a bound of the sites of `β`. -/
theorem exists_planeWindow_box (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ)
    (μ : Fin (n + 1)) (t₀ : ℤ) (m : ℕ → ℕ → ℕ) :
    ∃ (lo : ℤ) (d N₂ : ℕ) (B : Finset (Fin (n + 1) → ℤ)), lo + ((d + 1 : ℕ) : ℤ) = t₀ ∧
      ∀ σ, β σ ≠ 0 → lo ≤ σ.site μ ∧ σ.site μ ≤ lo + ((d + 1 : ℕ) : ℤ) + (N₂ : ℤ) + 1 ∧
        IsInnerIn B (m d N₂) σ.site := by
  classical
  obtain ⟨R, hR⟩ := exists_natAbs_le (β.support.image fun σ ↦ σ.site)
  set lo : ℤ := min (t₀ - 1) (-(R : ℤ)) with hlo
  have hlo1 : lo ≤ t₀ - 1 := min_le_left _ _
  have hloR : lo ≤ -(R : ℤ) := min_le_right _ _
  refine ⟨lo, (t₀ - 1 - lo).toNat, ((R : ℤ) - t₀).toNat,
    Fintype.piFinset fun _ ↦ Finset.Icc (-((R : ℤ) + (m (t₀ - 1 - lo).toNat
      ((R : ℤ) - t₀).toNat : ℤ))) ((R : ℤ) + (m (t₀ - 1 - lo).toNat ((R : ℤ) - t₀).toNat : ℤ)),
    ?_, fun σ hσ ↦ ?_⟩
  · push_cast
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  · have hb := hR σ.site (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hσ))
    have h1 := (hb μ).1
    have h2 := (hb μ).2
    have hN : (R : ℤ) - t₀ ≤ (((R : ℤ) - t₀).toNat : ℤ) := Int.self_le_toNat _
    refine ⟨by omega, ?_, fun v hv ↦ ?_⟩
    · push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    · simp only [Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply]
      intro i
      have hv' := abs_le.1 (hv i)
      have := hb i
      constructor <;> omega

open Classical in
/-- **The plane window, the box and the character integrals of a curvature character, chosen
once** (the data of item (c) for `IsIteratedLimit.measurePreserving_of_forall_char`): for the
comparison laws `μ i k` of `hrefl`, a finitely supported `β`, a direction `j`, the lower plane `t₀`
of the cut `x_j = t₀ + ½` (`θ_c = mirrorReflection e_j (2t₀ + 1)`) and a depth `D`, there are
`lo`, `d`, `N₂` with `lo + d + 1 = t₀` and a box `B` such that `β` satisfies the hypothesis on `β`
of `exists_charTwoLayer_forall_isometry_diagTorus` at `μ = j`, and for every lattice isometry `g`
and every `(S, S')`, eventually in `i`, `∫ φ_β ∘ g* dμ i k = μᵢ^{t k}(φ_β^g)` for every `k`. -/
theorem exists_planeWindow_integral_char_of_tilted_family {n : ℕ → ℕ}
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
    [∀ i, Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)
      ((2 * (n i / 2) : ℕ) : ℤ))]
    [∀ i, LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus ((n i / 2 : ℕ) : ℤ)
      ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ i, Fintype (torusWallGroup diagFrame A (2 * h)
      ![2 * ((n i / 2 : ℕ) : ℤ), 2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)])]
    (β : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ) (j : Fin 3) (t₀ : ℤ) (D : ℕ) :
    ∃ (lo : ℤ) (d N₂ : ℕ) (B : Finset (Fin 3 → ℤ)), lo + ((d + 1 : ℕ) : ℤ) = t₀ ∧
      (∀ σ, β σ ≠ 0 → lo ≤ σ.site j ∧ σ.site j ≤ lo + ((d + 1 : ℕ) : ℤ) + (N₂ : ℤ) + 1 ∧
        IsInnerIn B (D + 8 * 2 + 4 + (d + N₂) * (4 * 2 + 7) + 2 * (d + 1 + N₂) + 4) σ.site) ∧
      ∀ (g : AffineSignedPerm (Fin 3)) (S S' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ),
        ∀ᶠ i in Filter.atTop, ∀ k,
          ∫ F, RandomField.char β (fieldPull g 2 F)
              ∂(μ i k : Measure (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ)) =
            tiltedValue (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
                ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ)))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
              (diagTorusBackground (n i / 2) (2 * (n i / 2)) (2 * (n i / 2)) 1 1 1) r
              (arrayTilt diagFrame A (2 * h) ![2 * ((n i / 2 : ℕ) : ℤ),
                2 * ((2 * (n i / 2) : ℕ) : ℤ), ((2 * (n i / 2) : ℕ) : ℤ)] 2 cO) (t k)
              (isometryPull r (QuotientAddGroup.mk' (diagTorus ((n i / 2 : ℕ) : ℤ)
                ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) g S S'
                (boxCurvatureChar r B (reflectedTorus (QuotientAddGroup.mk' (diagTorus
                  ((n i / 2 : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ) ((2 * (n i / 2) : ℕ) : ℤ))) g)
                    β)) := by
  obtain ⟨lo, d, N₂, B, h1, h2⟩ := exists_planeWindow_box β j t₀
    fun d N₂ ↦ D + 8 * 2 + 4 + (d + N₂) * (4 * 2 + 7) + 2 * (d + 1 + N₂) + 4
  exact ⟨lo, d, N₂, B, h1, h2, fun g S S' ↦
    eventually_integral_char_fieldPull_eq_tiltedValue_of_tilted_family hn hw hρ M hr cO hO t μ hμ
      g S S' fun c hc ↦ (h2 c (Finsupp.mem_support_iff.1 hc)).2.2.mem⟩

end Window

end AbelianGauge
