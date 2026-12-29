/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Basic.Complex.Basic
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.RowSubstitution

/-!
# The evaluation homomorphisms of the second localization

The proof of thm:rgnl-current-step (QED3.tex 31a47c5 l.12761–12770): "Define three evaluation
homomorphisms. Let `ev` send old generators to `ψ^{0,#}` and fix `W`; let `ev_1` send them to
`H_k^#(B) Ψ^f`; for `k ≥ 1`, let `ev_f` additionally send `Ψ, Ψ̄` to `Ψ^f, Ψ̄^f`. […] These maps
exist since their images are odd and have the required antiperiodicity."

* `AbelianGauge.secondEvaluation Φ₀ Φ U Ub R Rb`: on the exterior algebra of the fluctuation
  generators `W` (labels `G`, first factor) and of the generators of the first localization
  (labels `F`), the algebra map that fixes `W` and sends a generator `g` of the first localization
  to `Φ₀ (pairMap U Ub g) + Φ (pairMap R Rb g)`. The three maps of the print are its instances at
  `(Φ₀, Φ) = (Ψ^c, Ψ^c)`, `(Ψ^c, Ψ^f)`, `(Ψ^f, Ψ^f)`, with `U = Ub = fromCols 1 0` reading the unit
  labels `Ψ, Ψ̄` and `R = fromCols 0 (evalMatrix H δ)` reading the rows of `H_k^#(B)` at the old
  (ordinary and Hölder) legs; `secondEvaluation_ι_fst`, `secondEvaluation_ι_snd` and
  `secondEvaluation_map_inr` are its values.
* `AbelianGauge.secondEvaluation_comp_fluctuationShift` (the shift identity, l.12795–12797:
  "Adding `W_k^#(1, B)` to `ψ^#` in a polynomial and then applying `ev` gives `ev_1` applied to
  that polynomial"): for the shift field `(A R, Ab Rb)`,
  `secondEvaluation Φ₀ Φ … ∘ fluctuationShift = secondEvaluation Φ₀ (inl ∘ pairMap A Ab + Φ) …`;
  `secondEvaluation_toLinearMap_comp_fluctuationShift` is the form of the premise `hshift` of
  `map_sum_finiteActivity_eq`.
* `AbelianGauge.secondEvaluation_comp_fluctuationShift_ne`: the shift is not absorbed (nonzero
  `A`, `R`): the shifted evaluation differs from the unshifted one.

**Readings.** (1) In the print `ev` and `ev_1` are applied only to elements without unit labels
(the localized activities, the local interaction terms and the substituted first expressions);
only `ev_f` meets `Ψ` ("additionally"). On the one algebra of the carrier a value on `Ψ` is
needed: the shift fixes the unit labels, so the shift identity forces only `ev Ψ = ev_1 Ψ`, and the
commutation of `ev` with the Berezin integral over `W` (l.12769–12770) needs a value free of `W`;
the instances take `Ψ ↦ Ψ^c`. (2) The existence remark is automatic here:
`ExteriorAlgebra.map` lifts every linear map of the generators. Oddness of the images gives
the evenness of the images of even elements (`ExteriorAlgebra.map_mem_even`); the antiperiodicity
is carried by the connection inside the matrices.
-/

@[expose] public section

noncomputable section

open ExteriorAlgebra

namespace AbelianGauge

section SecondEvaluation

variable {G F E : Type*} [Fintype F] [AddCommGroup E] [Module ℂ E]

/-- **The evaluation homomorphisms of the second localization** (QED3.tex 31a47c5 l.12761–12766):
on the exterior algebra of the fluctuation generators `W` (labels `G`) and the generators of the
first localization (labels `F`), the algebra map fixing `W` and sending a generator `g` of the
first localization to `Φ₀ (pairMap U Ub g) + Φ (pairMap R Rb g)`: `U, Ub` read the unit labels and
`Φ₀` inserts their image, `R, Rb` read the old legs and `Φ` inserts the field they evaluate.

**Label L5 (review RV106, coordinator ruling 17), verbatim:** READING. QED3.tex 31a47c5
l.12761–12770. The print defines ev on the old generators (the ordinary and Hölder generators ψ^#)
and W, ev_1 on the old generators, and ev_f on the old generators and the unit generators Ψ, Ψ̄
(l.10892–10897, l.11848–11849); it applies neither ev nor ev_1 to an element with unit generators.
The carrier types the three maps on the one algebra of W, the unit labels and the old legs, as the
instances of secondEvaluation at U = Ub = fromCols 1 0, R = fromCols 0 (evalMatrix H_k(B) δ_B), Rb =
fromCols 0 (evalMatrix H̄_k(B) δ_{−B}), B = 𝒯 + A_χ the background, and (Φ₀, Φ) = (Ψ^c, Ψ^c) for ev,
(Ψ^c, Ψ^f) for ev_1, (Ψ^f, Ψ^f) for ev_f; all three fix W. The values ev(Ψ) = ev_1(Ψ) = Ψ^c are a
choice of the carrier, not printed: the shift identity forces only ev(Ψ) = ev_1(Ψ), and the
commutation of ev with the Berezin integral over W needs a value free of W. No statement of the
route may depend on this value; the reconstruction identity ev_1 ∘ sub_{Y,B} = ev_f holds only on
the local first expressions of Y, as printed. Other parameter values — the combination (Ψ^f, Ψ^c),
readings U, R of other shapes, a connection other than the background — are not maps of the print.
The print's existence remark (odd images, antiperiodicity) has no counterpart: the carrier's
generators are free and the character is in the connection, so every linear map of the generators
lifts.

In short: the combination (Ψ^f, Ψ^c), readings U, R of other shapes and a connection other than the
background are not maps of the print; no statement of the route may depend on the value
ev(Ψ) = Ψ^c. -/
def secondEvaluation (Φ₀ Φ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (G ×ₗ Fin 2 → ℂ) × E)
    (U Ub R Rb : Matrix G F ℂ) :
    ExteriorAlgebra ℂ ((G ×ₗ Fin 2 → ℂ) × (F ×ₗ Fin 2 → ℂ)) →ₐ[ℂ]
      ExteriorAlgebra ℂ ((G ×ₗ Fin 2 → ℂ) × E) :=
  ExteriorAlgebra.map (LinearMap.coprod (LinearMap.inl ℂ _ E)
    (Φ₀ ∘ₗ pairMap U Ub + Φ ∘ₗ pairMap R Rb))

variable (Φ₀ Φ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (G ×ₗ Fin 2 → ℂ) × E) (U Ub R Rb : Matrix G F ℂ)

/-- **The evaluation fixes the fluctuation generators.** -/
theorem secondEvaluation_ι_fst (w : G ×ₗ Fin 2 → ℂ) :
    secondEvaluation Φ₀ Φ U Ub R Rb (ι ℂ (w, 0)) = ι ℂ (w, 0) := by
  simp [secondEvaluation, ExteriorAlgebra.map_apply_ι]

/-- **The evaluation of a generator of the first localization**: `g ↦ Φ₀ (U g) + Φ (R g)`. -/
theorem secondEvaluation_ι_snd (g : F ×ₗ Fin 2 → ℂ) :
    secondEvaluation Φ₀ Φ U Ub R Rb (ι ℂ (0, g)) =
      ι ℂ (Φ₀ (pairMap U Ub g) + Φ (pairMap R Rb g)) := by
  simp [secondEvaluation, ExteriorAlgebra.map_apply_ι]

/-- **The evaluation of an element of the first localization** (carried by `map inr`): the
exterior map of `Φ₀ ∘ U + Φ ∘ R`. -/
theorem secondEvaluation_map_inr (y : ExteriorAlgebra ℂ (F ×ₗ Fin 2 → ℂ)) :
    secondEvaluation Φ₀ Φ U Ub R Rb (ExteriorAlgebra.map (LinearMap.inr ℂ (G ×ₗ Fin 2 → ℂ) _) y) =
      ExteriorAlgebra.map (Φ₀ ∘ₗ pairMap U Ub + Φ ∘ₗ pairMap R Rb) y := by
  rw [secondEvaluation, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearMap.coprod_inr]

variable [Fintype G]

/-- **The shift identity** (QED3.tex 31a47c5 l.12755 and l.12795–12797: "Adding `W_k^#(1, B)` to
`ψ^#` in a polynomial and then applying `ev` gives `ev_1` applied to that polynomial"): if the
shift field is `(A R, Ab Rb)` (`W^#(1, B)` has the rows `A` of the evaluated old legs `R`), then the
evaluation after the shift `ψ^# ↦ ψ^# + W^#` is the evaluation with the insertion
`inl ∘ pairMap A Ab + Φ` (`H_k^# Ψ^f = ψ^{0,#} + W_k^#(1, B)`). -/
theorem secondEvaluation_comp_fluctuationShift (A Ab : Matrix G G ℂ) :
    (secondEvaluation Φ₀ Φ U Ub R Rb).comp (fluctuationShift (pairMap (A * R) (Ab * Rb))) =
      secondEvaluation Φ₀ (LinearMap.inl ℂ _ E ∘ₗ pairMap A Ab + Φ) U Ub R Rb := by
  classical
  let _ : LinearOrder G := LinearOrder.lift' _ (Fintype.equivFin G).injective
  let _ : LinearOrder F := LinearOrder.lift' _ (Fintype.equivFin F).injective
  have hAR : ∀ g, pairMap A Ab (pairMap R Rb g) = pairMap (A * R) (Ab * Rb) g := fun g ↦ by
    rw [← LinearMap.comp_apply (pairMap A Ab) (pairMap R Rb), pairMap_comp_pairMap]
  rw [secondEvaluation, secondEvaluation, fluctuationShift, ExteriorAlgebra.map_comp_map]
  congr 1
  refine LinearMap.prod_ext (LinearMap.ext fun w ↦ ?_) (LinearMap.ext fun g ↦ ?_)
  · simp
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, LinearMap.inr_apply,
      LinearMap.snd_apply, LinearMap.coprod_apply, LinearMap.inl_apply, Prod.fst_add,
      Prod.snd_add, hAR, map_zero, zero_add]
    abel_nf

/-- **The shift identity as an equation of linear maps**: the premise `hshift`
(`ev ∘ₗ shift 1 = ev₁`) of `AbelianGauge.map_sum_finiteActivity_eq`. -/
theorem secondEvaluation_toLinearMap_comp_fluctuationShift (A Ab : Matrix G G ℂ) :
    (secondEvaluation Φ₀ Φ U Ub R Rb).toLinearMap ∘ₗ
        (fluctuationShift (pairMap (A * R) (Ab * Rb))).toLinearMap =
      (secondEvaluation Φ₀ (LinearMap.inl ℂ _ E ∘ₗ pairMap A Ab + Φ) U Ub R Rb).toLinearMap := by
  rw [← AlgHom.comp_toLinearMap, secondEvaluation_comp_fluctuationShift]

end SecondEvaluation

/-- **The shift is not absorbed** (witness of `secondEvaluation_comp_fluctuationShift`): at the
matrices `A = 2`, `R = 3` on one label, `U = 1` and the insertions `inr`, the evaluation after
the shift differs from the evaluation without it (at the old generator `ψ(0)` the shift adds
`6 W(0)`). -/
theorem secondEvaluation_comp_fluctuationShift_ne :
    ∃ A R : Matrix (Fin 1) (Fin 1) ℂ, A ≠ 0 ∧ R ≠ 0 ∧
      (secondEvaluation (LinearMap.inr ℂ _ _) (LinearMap.inr ℂ _ _) 1 1 R R).comp
          (fluctuationShift (pairMap (A * R) (A * R))) ≠
        secondEvaluation (E := Fin 1 ×ₗ Fin 2 → ℂ) (LinearMap.inr ℂ _ _) (LinearMap.inr ℂ _ _)
          1 1 R R := by
  classical
  refine ⟨(2 : ℂ) • 1, (3 : ℂ) • 1, smul_ne_zero two_ne_zero one_ne_zero,
    smul_ne_zero (by norm_num : (3 : ℂ) ≠ 0) one_ne_zero, fun h ↦ ?_⟩
  have h1 := DFunLike.congr_fun h (ι ℂ ((0 : Fin 1 ×ₗ Fin 2 → ℂ),
    (Pi.single (toLex (0, 0)) 1 : Fin 1 ×ₗ Fin 2 → ℂ)))
  rw [AlgHom.comp_apply, fluctuationShift, ExteriorAlgebra.map_apply_ι, secondEvaluation,
    ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.ι_inj] at h1
  have h2 := congrArg (fun v ↦ v.1 (toLex (0, 0))) h1
  simp [pairMap_single_zero] at h2

end AbelianGauge
