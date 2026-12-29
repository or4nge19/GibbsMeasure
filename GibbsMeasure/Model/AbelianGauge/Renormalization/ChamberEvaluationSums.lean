/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationLegs
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationShift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSubvolume

/-!
# The evaluated localization sums at the chamber data

Route step B2 of thm:rgnl-current-step (QED3.tex 31a47c5 l.12789–12809 with
eq:rgnl-two-localization-sums l.11594–11597): "Apply these identities to
eq:rgnl-two-localization-sums. The evaluated `G_{≤3}^W` sum is eq:rgnl-first-contour-evaluation.
The evaluated polynomial contours `G_4, G_5` give `I(A, 𝒞; Ψ^f) - I(A, 𝒞; Ψ^c)`." In the carrier:
the conclusion of `map_sum_finiteActivity_eq` at the localized fluctuation activities
`chamberFiniteActivity` of the chain,
`ev ∑_Y F(Y) = ev_f ∑_X ∑ᵢ Gᵢ(1, X) + (ev₁ ∑_X I(X) - ev ∑_X I(X))`.

* `AbelianGauge.cubeIndex_eq_of_torusBlockIndex_eq`: the `L`-blocks of the unit sites lie in the
  `M`-cubes (`L ∣ M`): the premise `hblk` of the locality `hloc` at the chamber blocks.
* `AbelianGauge.connectionScale_add_chamberSeamField_add_connectionScale` (the meeting lemma M2 of
  review RV106): the connection `(𝒜 + A_χ) + 𝒞` of the chain is the background `𝒜 + 𝒞 + A_χ` of
  the step in lane C9-B's order.
* `AbelianGauge.map_sum_chamberFiniteActivity_eq`: the evaluated localization sums at the chamber
  blocks, a REDUCTION on the shift identity `hshift`, the reconstruction identity `hrec` and the
  component restriction `h𝒴` of the first localization; the component restriction of the second
  localization is not a premise: it is the chamber instance inside
  `sum_chamberFiniteActivity_filter_subset_torusBlocks` (the subvolume substitution at `U = univ`),
  and the locality `hloc` is `localize_map_inr_weakenedFirstFamily_mem_map_supportAlg`.

The evaluations enter only on elements without unit labels or on the local first expressions
(`hrec`), so the value of `ev`, `ev₁` on the unit labels (label L5 of `secondEvaluation`) does not
enter these statements.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Localization

section Blocks

/-- **The `L`-blocks of the unit sites lie in the `M`-cubes** (the premise `hblk` of
`localize_map_inr_weakenedFirstFamily_mem_map_supportAlg` at the chamber blocks, QED3.tex 31a47c5
l.11580–11586): for `L ∣ M`, a fine site `d` of `(ℤ/L^k L M K')³` whose unit block lies in the
`L`-block of the unit site `v` lies in the cube of side `L^k M` of `v`'s `M`-cube (`d' = d`). -/
theorem cubeIndex_eq_of_torusBlockIndex_eq (L k M K' : ℕ) [NeZero L] [NeZero M] [NeZero K']
    (hLM : L ∣ M) {s : Type*} (v : (Fin 3 → ZMod (L * (M * K'))) × s)
    (d : Fin 3 → ZMod (L ^ k * (L * (M * K'))))
    (h : torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) d) =
      torusBlockIndex L (M * K') v.1) :
    ∃ d', cubeIndex (L ^ k * M) (L * K') d' = cubeIndex M (L * K') v.1 ∧
      ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * (L ^ k * M) := by
  have hc : ∀ y : Fin 3 → ZMod (L * (M * K')),
      cubeIndex M (L * K') y = cubeIndex (M / L) (L * K') (torusBlockIndex L (M * K') y) :=
    fun y ↦ by rw [torusBlockIndex_eq_torusCoarse, cubeIndex_torusCoarse, Nat.mul_div_cancel' hLM]
  refine ⟨d, ?_, fun μ ↦ by simp [circleDist]⟩
  rw [← cubeIndex_torusCoarse (ℓ := L ^ k), ← torusBlockIndex_eq_torusCoarse, hc, hc, h]

end Blocks

section Connection

variable (L k N : ℕ) [NeZero L] [NeZero N]

/-- **M2: the connection of the chain is the background of the step** (review RV106, coordinator
ruling 17 item 4): the chain reads its activities at the pair `ζ' = (𝒜 + A_χ, 𝒞)` with the seam
added to the first connection (`chamberActivityLogarithm`), so its total connection is
`(𝒜 + A_χ) + 𝒞`; at `ζ = (𝒜, 𝒞) = connectionScale L (L^k) N (H_{k+1}^ph A', 𝒞')` this is the
background `𝒯 + A_χ = L^{1/2} H_{k+1}^ph A' + 𝒞'_L + A_χ` in lane C9-B's order. -/
theorem connectionScale_add_chamberSeamField_add_connectionScale
    (hT : L * L ^ k * N = L ^ (k + 1) * N) (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    (connectionScale L (L ^ k) N (chamberPhotonField L (k + 1) N hT A', C')).1 +
        chamberSeamField (L ^ k * (L * N)) αχ +
      (connectionScale L (L ^ k) N (chamberPhotonField L (k + 1) N hT A', C')).2 =
    (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
      (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ := by
  rw [connectionScale_chamberPhotonField_fst L k N hT h A' C']
  exact add_right_comm _ _ _

end Connection

section Generic

/-- **A vanishing interpolated term stays zero under an additive map.** -/
theorem interpolate_comp_eq_zero {ι E F F' : Type*} [DecidableEq ι] [AddCommGroup E]
    [AddCommGroup F] [FunLike F' E F] [AddMonoidHomClass F' E F] (f : F') (P₀ P : Finset ι)
    (G : (ι → ℂ) → E) (h : interpolate P₀ P G = 0) :
    interpolate P₀ P (fun t ↦ f (G t)) = 0 := by
  simpa [h] using (map_interpolate (f : E →+ F) P₀ P G).symm

variable {B ι T N M E' : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype T]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup M] [Module ℂ M] [AddCommGroup E'] [Module ℂ E']

/-- **The evaluated first activities** (QED3.tex 31a47c5 l.12789–12794 and the first half of
eq:rgnl-two-localization-sums, l.11594–11597: `∑_Y E_i^*(Y) = ∑_X G_i(1, X)`): if the localized
first families carried by `inr` lie in `loc Y`, `ev₁ ∘ sub_Y = ev_f` on `loc Y` (`sub_Y` the
exterior map of `id × g Y`) and the interpolated first families reaching a set outside `𝒴`
vanish, then `∑_{Y ∈ 𝒴} ev₁ (inr E_{≤3}(Y)) = ev_f ∑_{X ∈ 𝒳} ∑ᵢ inr Gᵢ(1, X)`. -/
theorem sum_map_inr_firstActivity_eq (ev₁ ev_f : ExteriorAlgebra ℂ (N × M) →ₗ[ℂ] E')
    (𝒳 : Finset (Finset B)) (P₀ : Finset B → Finset ι) (Y' : Finset B → Finset ι → Finset B)
    (g : Finset B → M →ₗ[ℂ] M) (G : T → Finset B → (ι → ℂ) → ExteriorAlgebra ℂ M)
    (𝒴 : Finset (Finset B)) (loc : Finset B → Submodule ℂ (ExteriorAlgebra ℂ (N × M)))
    (hloc : ∀ i Y, localize 𝒳 P₀ Y'
      (fun X t ↦ ExteriorAlgebra.map (LinearMap.inr ℂ N M) (G i X t)) Y ∈ loc Y)
    (hrec : ∀ Y ∈ 𝒴, ∀ x ∈ loc Y,
      ev₁ (ExteriorAlgebra.map (LinearMap.prodMap LinearMap.id (g Y)) x) = ev_f x)
    (h𝒴 : ∀ i, ∀ X ∈ 𝒳, ∀ P ⊆ univ \ P₀ X, Y' X P ∉ 𝒴 → interpolate (P₀ X) P (G i X) = 0) :
    ∑ X ∈ 𝒴, ev₁ (ExteriorAlgebra.map (LinearMap.inr ℂ N M)
        (firstActivity 𝒳 P₀ Y' (fun Y ↦ (ExteriorAlgebra.map (g Y)).toLinearMap) G X)) =
      ev_f (∑ X ∈ 𝒳, ∑ i, ExteriorAlgebra.map (LinearMap.inr ℂ N M) (G i X 1)) := by
  calc _ = ∑ X ∈ 𝒴, ∑ i, ev_f (localize 𝒳 P₀ Y'
          (fun X t ↦ ExteriorAlgebra.map (LinearMap.inr ℂ N M) (G i X t)) X) := by
        refine sum_congr rfl fun Y hY ↦ ?_
        simp only [firstActivity, map_sum, AlgHom.toLinearMap_apply]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← map_prodMap_id_map_inr, map_localize (ExteriorAlgebra.map (LinearMap.inr ℂ N M))]
        exact hrec Y hY _ (hloc i Y)
    _ = ∑ i, ev_f (∑ X ∈ 𝒴, localize 𝒳 P₀ Y'
          (fun X t ↦ ExteriorAlgebra.map (LinearMap.inr ℂ N M) (G i X t)) X) := by
        rw [sum_comm]
        simp only [map_sum]
    _ = ∑ i, ev_f (∑ X ∈ 𝒳, ExteriorAlgebra.map (LinearMap.inr ℂ N M) (G i X 1)) := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [sum_localize 𝒳 P₀ Y'
          (fun X t ↦ ExteriorAlgebra.map (LinearMap.inr ℂ N M) (G i X t)) 𝒴
          fun X hX P hP hXP ↦ interpolate_comp_eq_zero (ExteriorAlgebra.map
            (LinearMap.inr ℂ N M)) (P₀ X) P (G i X) (h𝒴 i X hX P hP hXP)]
    _ = _ := by rw [← map_sum, sum_comm]

/-- **The evaluated localization sums from the subvolume substitution** (QED3.tex 31a47c5
l.12795–12809): if the second localization sums to the shift `inl ∘ f + inr` of
`∑ (E_{≤3} + I)` minus `inr ∑ I` (the subvolume substitution at the whole torus), the shift
identity `ev ∘ shift = ev₁` holds and the evaluated first activities sum to `R`, then
`ev ∑ F = R + (ev₁ ∑ inr I - ev ∑ inr I)`. -/
theorem map_sum_eq_of_eq_map_inl_comp_add_inr {β : Type*}
    (ev ev₁ : ExteriorAlgebra ℂ (N × M) →ₗ[ℂ] E') (f : M →ₗ[ℂ] N)
    (hshift : ev ∘ₗ (fluctuationShift f).toLinearMap = ev₁) (s : Finset β)
    (F : β → ExteriorAlgebra ℂ (N × M)) (E₃ I : β → ExteriorAlgebra ℂ M) (R : E')
    (hsv : ∑ Y ∈ s, F Y = ExteriorAlgebra.map (LinearMap.inl ℂ N M ∘ₗ f + LinearMap.inr ℂ N M)
        (∑ X ∈ s, (E₃ X + I X)) - ExteriorAlgebra.map (LinearMap.inr ℂ N M) (∑ X ∈ s, I X))
    (h3 : ∑ X ∈ s, ev₁ (ExteriorAlgebra.map (LinearMap.inr ℂ N M) (E₃ X)) = R) :
    ev (∑ Y ∈ s, F Y) = R + (ev₁ (∑ X ∈ s, ExteriorAlgebra.map (LinearMap.inr ℂ N M) (I X)) -
      ev (∑ X ∈ s, ExteriorAlgebra.map (LinearMap.inr ℂ N M) (I X))) := by
  have hs : ev (ExteriorAlgebra.map (LinearMap.inl ℂ N M ∘ₗ f + LinearMap.inr ℂ N M)
      (∑ X ∈ s, (E₃ X + I X))) =
      ev₁ (ExteriorAlgebra.map (LinearMap.inr ℂ N M) (∑ X ∈ s, (E₃ X + I X))) := by
    rw [← hshift, LinearMap.comp_apply, AlgHom.toLinearMap_apply, fluctuationShift_map_inr,
      add_comm]
  rw [hsv, map_sub, hs]
  simp only [map_sum, map_add, sum_add_distrib, h3]
  rw [add_sub_assoc]

end Generic

section Sums

variable {L k M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s]

open Classical in
/-- **The evaluated localization sums at the chamber blocks** (QED3.tex 31a47c5 l.12789–12809 with
eq:rgnl-two-localization-sums l.11594–11597: the conclusion of `map_sum_finiteActivity_eq` at the
localized fluctuation activities `F = chamberFiniteActivity` of the chain; a REDUCTION on the
three identities of the print, which are premises here: the shift identity `hshift`
(`ev ∘ shift 1 = ev₁`, l.12795–12797), the reconstruction identity `hrec`
(`ev₁ ∘ sub_{Y,B} = ev_f` on the local first expressions, l.12789–12794) and the component
restriction `h𝒴` of the first localization ([NL1, prop:rgnl-finite-locality]: an interpolated
first family reaching a disconnected set vanishes)). On the fine torus `(ℤ/L^k L M K')³` with the
unit blocks `torusBlockIndex (L^k)`, their `L`-blocks `torusBlockIndex L`, cubes of side
`s_c ≥ 2 L^{k+1}` and activities `E`, `y` with their legs admissible for their polymers, at any
connection pair `ζ` with total connection `Bg = ζ.1 + ζ.2` (the shift and the substitution are
read at `Bg`), evaluations `ev`, `ev₁`, `ev_f` and cube map `cube` of the unit sites
(`cube ∘ torusBlockIndex (L^k) = cubeIndex s_c`, the `L`-blocks inside the cubes):
`ev ∑_{Y ∈ 𝒫} F(Y) = ev_f ∑_{X ∈ 𝒫} ∑ᵢ Gᵢ(1, X) + (ev₁ ∑_X I(X) - ev ∑_X I(X))`, `𝒫` the
connected polymers. The component restriction of the second localization is proved
(`sum_chamberFiniteActivity_filter_subset_torusBlocks` at `U = univ`), the locality of the
localized first families is `localize_map_inr_weakenedFirstFamily_mem_map_supportAlg`. -/
theorem map_sum_chamberFiniteActivity_eq
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →
      (Fin 3 → ZMod (L * (M * K'))) → ℂˣ)
    (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (hn : sc * K = L ^ k * (L * (M * K')))
    (hsc : 2 * (L * L ^ k) ≤ sc) (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ))
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))
    (Bg : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) (hBg : ζ.1 + ζ.2 = Bg)
    (hE : ∀ X ζ, E X ζ ∈ supportAlg ℂ
      (Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) sc K X ξ}))
    (hy : ∀ X, y X ∈ supportAlg ℂ
      (Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) sc K X ξ}))
    (cube : (Fin 3 → ZMod (L * (M * K'))) → Fin 3 → ZMod K)
    (hcube : ∀ x, cube (torusBlockIndex (L ^ k) (L * (M * K')) x) = cubeIndex sc K x)
    (hblk : ∀ (v : (Fin 3 → ZMod (L * (M * K'))) × s) d,
      torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) d) =
        torusBlockIndex L (M * K') v.1 →
      ∃ d', cubeIndex sc K d' = cube v.1 ∧ ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc)
    {A' : Type*} [Ring A'] [Algebra ℂ A']
    (ev ev₁ ev_f : ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)) →ₐ[ℂ]
        A')
    (hshift : ev.toLinearMap ∘ₗ (fluctuationShift (pairMap
        (weakenedFluctuationField (K := K) (sc := sc) γ w ρ (ZMod.torusCast _) L
          (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ τ (torusBlockIndex L (M * K')) ψc q a b' α
          ℓ₁ c' Bg 1)
        (barWeakenedFluctuationField (K := K) (sc := sc) γ w ρ (ZMod.torusCast _) L
          (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ τ (torusBlockIndex L (M * K')) ψc q a b' α
          ℓ₁ V V' Bg 1))).toLinearMap = ev₁.toLinearMap)
    (hrec : ∀ Y ∈ connectedPolymers K, ∀ x ∈ Submodule.map (ExteriorAlgebra.map (LinearMap.inr ℂ
        (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ)
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))).toLinearMap
        (supportAlg ℂ (Sum.inl '' {v : (Fin 3 → ZMod (L * (M * K'))) × s | cube v.1 ∈ Y} ∪
          Set.range Sum.inr)).toSubmodule,
      ev₁ (ExteriorAlgebra.map (LinearMap.prodMap LinearMap.id
        (reconstructionSubstitutionMap (ZMod.torusCast _) γ w ρ V V' {x | cubeIndex sc K x ∈ Y}
          bT μT hT q (fun c ↦ Bg (LatticeLink.equivCubicalCell.symm c)))) x) = ev_f x)
    (h𝒴 : ∀ i, ∀ X ∈ connectedPolymers K,
      ∀ P ⊆ univ \ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _),
      X ∪ P.biUnion (Polymer.weakeningCells L) ∉ connectedPolymers K →
      interpolate ({c | Polymer.weakeningCells L c ⊆ X} : Finset _) P
        (weakenedFirstFamily γ w ρ (ZMod.torusCast _) L (torusBlockIndex (L ^ k) (L * (M * K'))) m
          Γ τ (torusBlockIndex L (M * K')) ψc q a b' α ℓ₁ V V' Zf ζ.1 ζ.2 E y i X) = 0) :
    ev (∑ Y ∈ connectedPolymers K, chamberFiniteActivity γ w ρ (ZMod.torusCast _)
        (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ τ (torusBlockIndex L (M * K')) ψc q a b' α ℓ₁
        c' V V' bT μT hT ν' m' E y (connectedPolymers K) Zf ζ Y) =
      ev_f (∑ X ∈ connectedPolymers K, ∑ i, ExteriorAlgebra.map (LinearMap.inr ℂ
          (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) _)
        (weakenedFirstFamily γ w ρ (ZMod.torusCast _) L (torusBlockIndex (L ^ k) (L * (M * K'))) m
          Γ τ (torusBlockIndex L (M * K')) ψc q a b' α ℓ₁ V V' Zf ζ.1 ζ.2 E y i X 1)) +
        (ev₁ (∑ X ∈ connectedPolymers K, ExteriorAlgebra.map (LinearMap.inr ℂ
            (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) _)
          (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc K x.1)
            (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
            (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) ν' m'
            (fun X ↦ E X ζ) X)) -
          ev (∑ X ∈ connectedPolymers K, ExteriorAlgebra.map (LinearMap.inr ℂ
            (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) _)
          (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex sc K x.1)
            (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 0)
            (ordinaryGen (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) 1) ν' m'
            (fun X ↦ E X ζ) X))) := by
  subst hBg
  have hv : vertex (univ : Finset (Fin 3 → ZMod K)) = 1 := by
    funext c
    simp [vertex]
  have hsv := sum_chamberFiniteActivity_filter_subset_torusBlocks γ w ρ m Γ τ ψc q a b' α ℓ₁ hn hsc
    c' V V' bT μT hT ν' m' E y Zf ζ hE hy univ
  simp only [subset_univ, filter_true, hv] at hsv
  have hsc0 : 0 < sc := by
    have hL0 : 0 < L * L ^ k := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne L))
      (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) k)
    omega
  have hE' : ∀ X ζ, E X ζ ∈ supportAlg ℂ (Set.range Sum.inr) :=
    fun X ζ ↦ supportAlg_mono (Set.image_subset_range _ _) (hE X ζ)
  have hy' : ∀ X, y X ∈ supportAlg ℂ (Set.range Sum.inr) :=
    fun X ↦ supportAlg_mono (Set.image_subset_range _ _) (hy X)
  have hloc := fun i Y ↦ localize_map_inr_weakenedFirstFamily_mem_map_supportAlg γ w ρ
    (ZMod.torusCast _) (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ τ (torusBlockIndex L (M * K'))
    ψc q a b' α ℓ₁ hn hsc0 cube hcube hblk V V' Zf ζ.1 ζ.2 hE' hy' (connectedPolymers K) i Y
  exact map_sum_eq_of_eq_map_inl_comp_add_inr ev.toLinearMap ev₁.toLinearMap _ hshift _ _ _ _ _ hsv
    (sum_map_inr_firstActivity_eq ev₁.toLinearMap ev_f.toLinearMap _ _ _ _ _ _ _ hloc hrec h𝒴)

open Classical in
/-- **The evaluated localization sums at the step, in the frame of the step** (route step B2 of
thm:rgnl-current-step, QED3.tex 31a47c5 l.12789–12809 with eq:rgnl-two-localization-sums
l.11594–11597; a REDUCTION on the component restriction `h𝒴` of the first localization only,
[NL1, prop:rgnl-finite-locality]: an interpolated first family `Gᵢ(X)` reaching a disconnected
set vanishes). For `ρ > 0`, odd `L` with `L^{3/4} ≥ 8/3`, `0 < ε ≤ 1/200`, `0 ≤ α < 1` and the
block basis there are a charge ceiling `ē₀ > 0` and a cube threshold `M₀` such that for every
charge `0 < q ≤ ē₀`, level `k ≥ 1`, side `M ≥ 9` (`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`),
`K' ≥ 13`, `A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}` at the charge `L^{1/2} q`, printed mass
`μ = L^k m₀ ∈ [0, 1]`, character `α_χ`, at the background `B = 𝒯 + A_χ` (lane C9-B's order) and
the pair `ζ = (𝒜, 𝒞) = connectionScale L (L^k) (M K') (H_{k+1}^ph A', 𝒞')`, for the localized
fluctuation activities `F(Y) = chamberFiniteActivity` at the chain data of
`chamberActivityLogarithm` (the connection pair `(𝒜 + A_χ, 𝒞)`, any photon field `Zf`, mass `m'`
and site weight `ν'`, any activities `E`, `y` with their legs admissible for their polymers — at
the chain the remainder of the extraction and the mass term:
`remainderFamily_mem_supportAlg_isActivityLeg_of_mem_chamberActivitySpace`,
`localInteraction_zero_mem_supportAlg_isActivityLeg`) and every insertion `Φ` of the unit
labels: with `ev = secondEvaluation Φ Φ`, `ev₁ = secondEvaluation Φ Φ'`,
`ev_f = secondEvaluation Φ' Φ'`, `Φ' = inl ∘ pairMap (K_B⁻ᵀ 1) 1 + Φ`, the readings
`fromCols 1 0` and `R = fromCols 0 (evalMatrix H_k(B) δ_k(B))`, `R̄` at `-B`:
`ev ∑_{Y ∈ 𝒫_k} F(Y) = ev_f ∑_{X ∈ 𝒫_k} ∑ᵢ Gᵢ(1, X) + (ev₁ ∑_X I(X) - ev ∑_X I(X))`. At
`Φ = Ψ^c` (the `inr` summand of the substitution σ (ζ-free) of the ζ-assembly) these are the
print's `ev`, `ev_1`, `ev_f` (label L5 of `secondEvaluation`); the identity holds at every `Φ`,
so the value of `ev` on the unit labels does not enter. The shift identity and the
reconstruction identity are proved inside
(`exists_chargeCeiling_secondEvaluation_comp_fluctuationShift_chamberStep`,
`exists_chargeCeiling_secondEvaluation_reconstructionSubstitution_chamberStep`), the premise
`hblk` of the locality by `cubeIndex_eq_of_torusBlockIndex_eq`, the component restriction of the
second localization by the subvolume substitution. -/
theorem exists_chargeCeiling_secondEvaluation_sum_chamberFiniteActivity_chamberStep {ρ : ℝ}
    (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ))
    {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → 9 ≤ M → 13 ≤ K' → L ∣ M →
      Odd (M / L) → 4 * L < M → M₀ ≤ M →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
      ∀ μ m₀ : ℝ, μ = (L : ℝ) ^ k * m₀ → 0 ≤ μ → μ ≤ 1 →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 + chamberSeamField
              (L ^ k * (L * (M * K'))) αχ →
      ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ = connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
          (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C') →
      ∀ [LinearOrder
        (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))))] (ν' : ℝ) (m' : ℂ)
        (E : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ
            (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
        (y : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
        (Zf : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) → LatticeLink
          (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        (∀ X ζ, E X ζ ∈ supportAlg ℂ
          (Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K'))))
          (L ^ k * M) (L * K') X ξ})) →
        (∀ X, y X ∈ supportAlg ℂ
          (Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K'))))
          (L ^ k * M) (L * K') X ξ})) →
      ∀ (E' : Type*) [AddCommGroup E'] [Module ℂ E']
        (Φ : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
        (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) × E'),
        (∀ i, ∀ X ∈ connectedPolymers (L * K'),
          ∀ P ⊆ univ \ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _),
          X ∪ P.biUnion (Polymer.weakeningCells L) ∉ connectedPolymers (L * K') →
          interpolate ({c | Polymer.weakeningCells L c ⊆ X} : Finset _) P
            (weakenedFirstFamily chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ZMod.torusCast (L ^ k * (L * (M * K')))) L (torusBlockIndex (L ^ k) (L * (M * K')))
              m₀
              chamberGammaFive
                (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
              (torusBlockIndex L (M * K'))
              (expPhaseC q
                (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q
              (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k)
              (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) Zf
              (ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ) ζ.2 E y i X) = 0) →
      secondEvaluation Φ Φ (fromCols 1 0) (fromCols 1 0)
          (fromCols 0 (evalMatrix (meanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B)) (chamberPairQuotient L k (L ^ k * M) q α B)))
          (fromCols 0
            (evalMatrix (barMeanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B)) (chamberPairQuotient L k (L ^ k * M) q α (-B))))
        (∑ Y ∈ connectedPolymers (L * K'), chamberFiniteActivity chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (ZMod.torusCast (L ^ k * (L * (M * K'))))
          (torusBlockIndex (L ^ k) (L * (M * K'))) m₀
          chamberGammaFive
            (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
          (torusBlockIndex L (M * K'))
          (expPhaseC q
            (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q
          (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹
          (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k)
          (((L ^ k : ℕ) : ℝ) * m₀) ((1 / ((L ^ k : ℕ) : ℝ)) ^ α) ν' m' E y
          (connectedPolymers (L * K')) Zf (ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ.2)
            Y) =
      secondEvaluation (LinearMap.inl ℂ _ E' ∘ₗ pairMap ((ChamberDirac.terminalFineMaps
            (coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
              (chamberSitePhase L k q B))
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B)) (1 / (L : ℝ)))⁻¹ᵀ * 1) 1 + Φ)
                (LinearMap.inl ℂ _ E' ∘ₗ pairMap ((ChamberDirac.terminalFineMaps
            (coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
              (chamberSitePhase L k q B))
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B)) (1 / (L : ℝ)))⁻¹ᵀ * 1) 1 + Φ) (fromCols 1 0)
                (fromCols 1 0)
          (fromCols 0 (evalMatrix (meanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B)) (chamberPairQuotient L k (L ^ k * M) q α B)))
          (fromCols 0
            (evalMatrix (barMeanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B)) (chamberPairQuotient L k (L ^ k * M) q α (-B))))
        (∑ X ∈ connectedPolymers (L * K'), ∑ i, ExteriorAlgebra.map
          (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) _)
          (weakenedFirstFamily chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast (L ^ k * (L * (M * K')))) L (torusBlockIndex (L ^ k) (L * (M * K'))) m₀
              chamberGammaFive
                (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
              (torusBlockIndex L (M * K'))
              (expPhaseC q
                (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q
              (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k)
            (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) Zf
            (ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ) ζ.2 E y i X 1)) +
      (secondEvaluation Φ (LinearMap.inl ℂ _ E' ∘ₗ pairMap ((ChamberDirac.terminalFineMaps
            (coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
              (chamberSitePhase L k q B))
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B)) (1 / (L : ℝ)))⁻¹ᵀ * 1) 1 + Φ) (fromCols 1 0)
                (fromCols 1 0)
          (fromCols 0 (evalMatrix (meanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B)) (chamberPairQuotient L k (L ^ k * M) q α B)))
          (fromCols 0
            (evalMatrix (barMeanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B)) (chamberPairQuotient L k (L ^ k * M) q α (-B))))
        (∑ X ∈ connectedPolymers (L * K'), ExteriorAlgebra.map
          (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) _)
          (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex (L ^ k * M) (L * K') x.1)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 0)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 1) ν' m'
                (fun X ↦ E X (ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ.2)) X)) -
      secondEvaluation Φ Φ (fromCols 1 0) (fromCols 1 0)
          (fromCols 0 (evalMatrix (meanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B)) (chamberPairQuotient L k (L ^ k * M) q α B)))
          (fromCols 0
            (evalMatrix (barMeanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B)) (chamberPairQuotient L k (L ^ k * M) q α (-B))))
        (∑ X ∈ connectedPolymers (L * K'), ExteriorAlgebra.map
          (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) _)
          (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex (L ^ k * M) (L * K') x.1)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 0)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 1) ν' m'
                (fun X ↦ E X (ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ.2)) X))) := by
  obtain ⟨ē₁, hē₁, M₁, H₁⟩ :=
    exists_chargeCeiling_secondEvaluation_comp_fluctuationShift_chamberStep hρ L hL hL38 hε hε'
      hα0 hα1 bE
  obtain ⟨ē₂, hē₂, M₂, H₂⟩ :=
    exists_chargeCeiling_secondEvaluation_reconstructionSubstitution_chamberStep hρ L hL hL38 hε
      hε' hα0 hα1 bE
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, max M₁ M₂, fun q hq hqē M k K' _ _ hk hM hK' hLM hodd h4L
    hM₀ A' hA' C' hC' μ m₀ hμ hμ0 hμ1 αχ B hB ζ hζ _ ν' m' E y Zf hE hy E' _ _ Φ h𝒴 ↦ ?_⟩
  have hBg : ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ + ζ.2 = B := by
    rw [hζ, hB]
    exact connectionScale_add_chamberSeamField_add_connectionScale L k (M * K') _ _ A' C' αχ
  have hs0 := H₁ q hq (hqē.trans (min_le_left _ _)) M k K' hk hM hK' hLM hodd h4L
    ((le_max_left _ _).trans hM₀) A' hA' C' hC' μ m₀ hμ hμ0 hμ1 αχ B (Or.inr hB) E' Φ Φ
    (fromCols 1 0) (fromCols 1 0)
  have hr0 := fun (Y : Finset (Fin 3 → ZMod (L * K'))) (_ : Y ∈ connectedPolymers (L * K')) x hx ↦
    H₂ q hq (hqē.trans (min_le_right _ _)) M k K' hk hM hK' hLM hodd
      h4L ((le_max_right _ _).trans hM₀) A' hA' C' hC' μ m₀ hμ hμ0 hμ1 αχ
      (cubeIndex M (L * K')) (fun x ↦ cubeIndex_torusCoarse x) E' Φ
      (LinearMap.inl ℂ _ E' ∘ₗ pairMap ((ChamberDirac.terminalFineMaps
          (coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B))
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q B))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q B)) (1 / (L : ℝ)))⁻¹ᵀ * 1) 1 + Φ) Y x hx
  subst hB
  have hn : L ^ k * M * (L * K') = L ^ k * (L * (M * K')) := by ring
  have hsc : 2 * (L * L ^ k) ≤ L ^ k * M :=
    calc 2 * (L * L ^ k) = (2 * L) * L ^ k := by ring
      _ ≤ M * L ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = L ^ k * M := by ring
  exact map_sum_chamberFiniteActivity_eq (K' := K') chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ m₀
    chamberGammaFive
    (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
    (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K'))))
      q
    (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k) hn hsc (L : ℝ)⁻¹
    (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k)
    (((L ^ k : ℕ) : ℝ) * m₀) ((1 / ((L ^ k : ℕ) : ℝ)) ^ α) ν' m' E y Zf
    (ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ.2) _ hBg hE hy (cubeIndex M (L * K'))
    (fun x ↦ cubeIndex_torusCoarse x)
    (fun v d h ↦ cubeIndex_eq_of_torusBlockIndex_eq L k M K' hLM v d h)
    _ _ _ hs0 (by convert hr0) h𝒴

end Sums

end AbelianGauge
