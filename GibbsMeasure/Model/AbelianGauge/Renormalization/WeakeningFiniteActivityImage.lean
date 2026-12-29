/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FiniteActivityImage
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FirstLocalization

/-!
# The two localizations over the weakening cells under local identifications, at every level

The transport of `finiteActivity` in the shape of the step at every level (QED3.tex 31a47c5
eq:rgnl-finite-activity l.11563–11579, the local calculus l.11727–11768): the first localization
over the parameters whose weakening cells lie in a polymer, roots `X ∪ ⋃ weakeningCells`, an
intervening substitution `sub_Y`, and the second localization over the cubes with roots `X ∪ P`.
At level zero the substitution is the identity (`levelZeroFiniteActivity`); at the levels `k ≥ 1`
it is the reconstruction substitution of `Ψ` (`chamberFiniteActivity`). One statement serves
both: `map_levelZeroFiniteActivity_image` is the instance at the identity substitution.

* `map_finiteActivity_weakeningCells_image`: for an additive map `Φ`, injective maps `f` of the
  cubes and `g` of the parameters, if the polymers, the parameter sets and the root fibres
  correspond, `Φ` intertwines the substitutions, the first families at the indicator parameters,
  the local terms, and the shifts at the indicator parameters on the first activity and the
  local term, then `Φ` carries the finite activity at `Y` to the finite activity at `f(Y)`.

NOT HERE, said first: any instance of the hypotheses at the chamber data. Nothing here is a
claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Localization

namespace AbelianGauge

/-- **Both localizations over the weakening cells commute with a local identification** (QED3.tex
31a47c5, the finite algebraic part of the local calculus l.11727–11768, in the shape of
eq:rgnl-finite-activity l.11563–11579 at every level): let `Φ : E → E'` be additive, `f` an
injection of the cubes of `(ℤ/K₁)³` into those of `(ℤ/K₂)³` and `g` an injection of the weakening
parameters. Suppose that for every `U ⊆ Y` the polymers of the second torus inside `f(U)` are
the images of those of the first inside `U` (`h𝒳`); that the parameters of an image polymer whose
cells lie in it are the images (`hP₀`) and the root fibres correspond (`hP`); that `Φ` intertwines
the substitutions at `U ⊆ Y` (`hsub`), the first families at the indicator parameters of the root
fibres (`hV`), the local terms (`hI`), and the shifts at the indicator parameters on the first
activity and the local term of every polymer inside `Y` (`hW`). Then `Φ` carries
`finiteActivity` at `Y` to `finiteActivity` at `f(Y)`. -/
theorem map_finiteActivity_weakeningCells_image {K₁ K₂ K₁' K₂' L : ℕ} [NeZero K₁] [NeZero K₂]
    [NeZero K₁'] [NeZero K₂'] {T E E' : Type*} [Fintype T] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup E'] [Module ℂ E'] (Φ : E →+ E')
    {f : (Fin 3 → ZMod K₁) → (Fin 3 → ZMod K₂)} (hf : Function.Injective f)
    {g : (((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁')) ⊕ (Fin 3 → ZMod K₁)) →
      (((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂')) ⊕ (Fin 3 → ZMod K₂))}
    (hg : Function.Injective g)
    (𝒳₁ : Finset (Finset (Fin 3 → ZMod K₁))) (𝒳₂ : Finset (Finset (Fin 3 → ZMod K₂)))
    (sub₁ : Finset (Fin 3 → ZMod K₁) → E →ₗ[ℂ] E) (sub₂ : Finset (Fin 3 → ZMod K₂) → E' →ₗ[ℂ] E')
    (G₁ : T → Finset (Fin 3 → ZMod K₁) →
      ((((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁')) ⊕ (Fin 3 → ZMod K₁)) → ℂ) → E)
    (G₂ : T → Finset (Fin 3 → ZMod K₂) →
      ((((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂')) ⊕ (Fin 3 → ZMod K₂)) → ℂ) → E')
    (shift₁ : ((Fin 3 → ZMod K₁) → ℂ) → E →ₗ[ℂ] E)
    (shift₂ : ((Fin 3 → ZMod K₂) → ℂ) → E' →ₗ[ℂ] E')
    (I₁ : Finset (Fin 3 → ZMod K₁) → E) (I₂ : Finset (Fin 3 → ZMod K₂) → E')
    (Y : Finset (Fin 3 → ZMod K₁))
    (h𝒳 : ∀ U ⊆ Y,
      𝒳₂.filter (· ⊆ U.image f) = (𝒳₁.filter (· ⊆ U)).image (fun X ↦ X.image f))
    (hP₀ : ∀ X ∈ 𝒳₁, X ⊆ Y →
      ({c | Polymer.weakeningCells L c ⊆ X.image f} : Finset _) =
        ({c | Polymer.weakeningCells L c ⊆ X} : Finset _).image g)
    (hP : ∀ U ⊆ Y, ∀ X ∈ 𝒳₁, X ⊆ U →
      ((univ \ ({c | Polymer.weakeningCells L c ⊆ X.image f} : Finset _)).powerset.filter
          (fun P ↦ X.image f ∪ P.biUnion (Polymer.weakeningCells L) = U.image f)) =
        ((univ \ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _)).powerset.filter
          (fun P ↦ X ∪ P.biUnion (Polymer.weakeningCells L) = U)).image (fun P ↦ P.image g))
    (hsub : ∀ U ⊆ Y, ∀ x, Φ (sub₁ U x) = sub₂ (U.image f) (Φ x))
    (hV : ∀ U ⊆ Y, ∀ i, ∀ X ∈ 𝒳₁, X ⊆ U →
      ∀ P ⊆ univ \ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _),
      X ∪ P.biUnion (Polymer.weakeningCells L) = U → ∀ Q ⊆ P,
      Φ (G₁ i X (vertex ({c | Polymer.weakeningCells L c ⊆ X} : Finset _) +
          ∑ j ∈ Q, Pi.single j 1)) =
        G₂ i (X.image f) (vertex (({c | Polymer.weakeningCells L c ⊆ X} : Finset _).image g) +
          ∑ j ∈ Q.image g, Pi.single j 1))
    (hI : ∀ X ∈ 𝒳₁, X ⊆ Y → Φ (I₁ X) = I₂ (X.image f))
    (hW : ∀ X ∈ 𝒳₁, X ⊆ Y → ∀ Q ⊆ Y \ X,
      ∀ x ∈ ({(firstActivity 𝒳₁ (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
          (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) sub₁ G₁ X), I₁ X} : Set E),
        Φ (shift₁ (vertex X + ∑ j ∈ Q, Pi.single j 1) x) =
          shift₂ (vertex (X.image f) + ∑ j ∈ Q.image f, Pi.single j 1) (Φ x)) :
    Φ (finiteActivity 𝒳₁ (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
        (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) sub₁ G₁ 𝒳₁ (fun X ↦ X)
        (fun X P ↦ X ∪ P) shift₁ I₁ Y) =
      finiteActivity 𝒳₂ (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
        (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) sub₂ G₂ 𝒳₂ (fun X ↦ X)
        (fun X P ↦ X ∪ P) shift₂ I₂ (Y.image f) := by
  have hfirst : ∀ U ⊆ Y,
      Φ (firstActivity 𝒳₁ (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
        (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) sub₁ G₁ U) =
      firstActivity 𝒳₂ (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
        (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) sub₂ G₂ (U.image f) := by
    intro U hUY
    simp only [firstActivity, map_sum, hsub U hUY]
    refine sum_congr rfl fun i _ ↦ congrArg _ ?_
    exact map_localize_image Φ hg 𝒳₁ _ _ (G₁ i) 𝒳₂ _ _ (G₂ i) U
      (fun X _ P _ h ↦ h ▸ subset_union_left)
      (fun X _ P _ h ↦ h ▸ subset_union_left)
      (fun X _ X' _ h ↦ (image_inj hf).1 h) (h𝒳 U hUY)
      (fun X hX hXU ↦ hP₀ X hX (hXU.trans hUY))
      (hP U hUY) (hV U hUY i)
  unfold finiteActivity
  refine map_localize_union_image Φ hf 𝒳₁ 𝒳₂ _ _ Y (h𝒳 Y subset_rfl) ?_
  intro X hX hXY Q hQ
  simp only [secondFamily, map_add, map_sub,
    hW X hX hXY Q hQ _ (Set.mem_insert _ _),
    hW X hX hXY Q hQ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
    hfirst X hXY, hI X hX hXY]

end AbelianGauge
