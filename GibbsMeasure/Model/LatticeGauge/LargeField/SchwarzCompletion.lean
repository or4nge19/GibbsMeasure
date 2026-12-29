/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.ConjSemilinear
public import GibbsMeasure.Model.LatticeGauge.LargeField.SchwarzExponent
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainStep

/-!
# The Schwarz completion of effective-action data

The inductive class of T. Bałaban, CMP 109 (1987) 249, (1.1)–(1.22), does not make its local
terms Schwarz-symmetric: the analytic extensions off the physical pairs are arbitrary, and a
term may vanish on the physical graph and be imaginary at `(U, 0)` (research note RS4 §1.2;
RS12 `notes_schwarz.md` §0). So `EffectiveActionData.IsSchwarzAt` is not a consequence of
`inductiveClass`. This file replaces the terms by their **Schwarz completions**
`E^♯(P) = (E(P) + conj E(Θ P)) / 2` (`EffectiveActionData.schwarzCompletion`; RS12 (5.1)) and
proves that nothing is lost (RS12 Propositions 5.1, 5.2).

* `isSchwarzAt_schwarzCompletion`: the completed data are Schwarz-symmetric at every level, on
  every family of domains. Hence the complete exponent of the completed data is
  Schwarz-symmetric and real at `(U, 0)` with no hypothesis on the terms
  (`isSchwarzOn_pairAction_schwarzCompletion`, `im_pairAction_zeroCurrent_schwarzCompletion`).
* `schwarzCompletion_mem_inductiveClass`, `schwarzCompletion_mem_boundaryClass`: the completed
  data belong to the same class with the same constants `κ`, `E₀`, `γ`, on the `Θ`-cores
  `𝒰^♯_j(X) = {P ∈ 𝒰_j(X) | Θ P ∈ 𝒰_j(X)}` of the domains (`schwarzCoreDomains`; RS12 (5.2)),
  which contain every physical pair of `𝒰_j(X)`. Analyticity uses
  `AnalyticAt.conj_comp_of_norm_map` through the conjugate-linear isometry
  `(B, K) ↦ (B^⋆, K^⋆)` of the coordinates (`coordStar`, `configPairConj_pairTwist`), as
  `𝔤^c = Unitary.complexLieAlgebra G hG` is star-closed (`Unitary.star_mem_complexLieAlgebra`);
  gauge invariance uses `Θ(P^u) = (Θ P)^{θ u}` (`configPairConj_pairGaugeTransform`) and the
  stability of `G^c` under `θ u = (u^⋆)⁻¹` (`unitsConjHom_mem_complexification`).
* `action_schwarzCompletion`, `domainAction_add_boundaryAction_schwarzCompletion`: the physical
  actions of the completed data are the real parts of the old ones. The conclusion of
  `LargeField.SmallFieldStepOnDomains` reads the real part of
  `domainAction (D.mergeRemainder Rm) + boundaryAction B`; the completion of the merged family is
  the merged family of the completions (`schwarzCompletion_mergeRemainder`) and the completed
  `𝐑`-made terms keep their class (`schwarzCompletion_mem_remainderClass`), so the completed data
  represent the same small-field action, now with vanishing imaginary part.

The finite sums need the cubes of each level to be finitely many: `cubeCount n M L j ≠ 0`.
-/

@[expose] public section

open Complex Finset
open scoped ComplexConjugate

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### The involution on the coordinates of pairs -/

section Coordinates

variable [Fintype X] [Fintype ι] (𝔤c : Submodule ℂ A)

/-- **The involution `(B, K) ↦ (B^⋆, K^⋆)` of the coordinates of pairs**, for a star-closed
`𝔤^c`: additive, conjugate-homogeneous and norm-preserving. -/
def coordStar (h𝔤 : ∀ x ∈ 𝔤c, star x ∈ 𝔤c)
    (q : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c)) :
    (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c) :=
  (fun l ↦ ⟨star (q.1 l : A), h𝔤 _ (q.1 l).2⟩, fun l ↦ ⟨star (q.2 l : A), h𝔤 _ (q.2 l).2⟩)

omit [Fintype X] [Fintype ι] in
theorem coordStar_add (h𝔤 : ∀ x ∈ 𝔤c, star x ∈ 𝔤c)
    (q q' : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c)) :
    coordStar 𝔤c h𝔤 (q + q') = coordStar 𝔤c h𝔤 q + coordStar 𝔤c h𝔤 q' := by
  ext l <;> simp [coordStar, star_add]

omit [Fintype X] [Fintype ι] in
theorem coordStar_smul (h𝔤 : ∀ x ∈ 𝔤c, star x ∈ 𝔤c) (c : ℂ)
    (q : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c)) :
    coordStar 𝔤c h𝔤 (c • q) = conj c • coordStar 𝔤c h𝔤 q := by
  ext l <;> simp [coordStar, star_smul]

theorem norm_coordStar (h𝔤 : ∀ x ∈ 𝔤c, star x ∈ 𝔤c)
    (q : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c)) :
    ‖coordStar 𝔤c h𝔤 q‖ = ‖q‖ := by
  have key (a : 𝔤c) (h : star (a : A) ∈ 𝔤c) : ‖(⟨star (a : A), h⟩ : 𝔤c)‖₊ = ‖a‖₊ :=
    NNReal.eq (by simp [norm_star])
  simp only [coordStar, Prod.norm_def, Pi.norm_def, key]

omit [Fintype X] [Fintype ι] in
@[simp]
theorem coordStar_zero (h𝔤 : ∀ x ∈ 𝔤c, star x ∈ 𝔤c) :
    coordStar 𝔤c h𝔤 (0 : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c)) = 0 := by
  ext l <;> simp [coordStar]

omit [Fintype X] [Fintype ι] in
/-- **The involution of pairs in the coordinates** (RS12 `notes_schwarz.md` (3.3)):
`Θ (pairTwist q P) = pairTwist (q^⋆) (Θ P)`. -/
theorem configPairConj_pairTwist (h𝔤 : ∀ x ∈ 𝔤c, star x ∈ 𝔤c)
    (q : (LatticeLink X ι → 𝔤c) × (LatticeLink X ι → 𝔤c)) (P : ConfigPair X ι A) :
    configPairConj (pairTwist 𝔤c q P) = pairTwist 𝔤c (coordStar 𝔤c h𝔤 q) (configPairConj P) := by
  refine Prod.ext (funext fun l ↦ Units.ext ?_) (funext fun l ↦ ?_)
  · have hexp : star (NormedSpace.exp (-(I • (q.1 l : A)))) =
        NormedSpace.exp (I • star (q.1 l : A)) := by
      rw [NormedSpace.star_exp, star_neg, star_smul, Complex.star_def, conj_I, neg_smul,
        neg_neg]
    simp only [configPairConj, pairTwist, coordStar, star_mul, mul_inv_rev, Units.val_mul,
      Units.coe_star_inv, coe_expUnit_inv, hexp, coe_expUnit]
  · simp [configPairConj, pairTwist, coordStar, star_add]

end Coordinates

section Gauge

variable [AddCommGroup X] (e : ι → X)

/-- **The involution of pairs intertwines gauge transformations** (RS12 `notes_schwarz.md`
(3.4)): `Θ (P^u) = (Θ P)^{θ ∘ u}`, `θ u = (u^⋆)⁻¹`. -/
theorem configPairConj_pairGaugeTransform (u : X → Aˣ) (P : ConfigPair X ι A) :
    configPairConj (pairGaugeTransform e u P) =
      pairGaugeTransform e (unitsConjHom ∘ u) (configPairConj P) := by
  refine Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_)
  · change unitsConjHom _ = _
    simp only [pairGaugeTransform, gaugeTransform_apply, map_mul, map_inv, configPairConj_eq,
      Function.comp_apply]
  · simp only [configPairConj, pairGaugeTransform, Function.comp_apply, unitsConjHom_apply,
      star_mul, Units.coe_star_inv, inv_inv, Units.coe_star, mul_assoc]

end Gauge

/-! ### The completed data -/

namespace EffectiveActionData

variable [Fintype ι] [DecidableEq ι] {n M L : ℕ}

/-- **The Schwarz completion of effective-action data** (RS12 `notes_schwarz.md` (5.1)): the same
couplings and β-functions, the terms replaced by `(E(P) + conj E(Θ P)) / 2`. -/
noncomputable def schwarzCompletion (D : EffectiveActionData ι A n M L) :
    EffectiveActionData ι A n M L :=
  ⟨D.coupling, D.beta, fun j Xc g ↦ _root_.schwarzCompletion configPairConj (D.term j Xc g)⟩

variable (D : EffectiveActionData ι A n M L)

omit [DecidableEq ι] in
@[simp]
theorem schwarzCompletion_coupling : D.schwarzCompletion.coupling = D.coupling :=
  rfl

omit [DecidableEq ι] in
@[simp]
theorem schwarzCompletion_beta : D.schwarzCompletion.beta = D.beta :=
  rfl

omit [DecidableEq ι] in
theorem schwarzCompletion_term (j : ℕ) (Xc : Finset (ι → ZMod (cubeCount n M L j))) (g : ℝ)
    (P : ConfigPair (ι → ZMod n) ι A) :
    D.schwarzCompletion.term j Xc g P =
      (D.term j Xc g P + conj (D.term j Xc g (configPairConj P))) / 2 :=
  rfl

variable {D}

/-- **The `Θ`-cores of the domains** (RS12 `notes_schwarz.md` (5.2)). -/
def schwarzCoreDomains
    (𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount n M L j)) → Set (ConfigPair (ι → ZMod n) ι A)) :
    (j : ℕ) → Finset (ι → ZMod (cubeCount n M L j)) → Set (ConfigPair (ι → ZMod n) ι A) :=
  fun j Xc ↦ {P | P ∈ 𝒰 j Xc ∧ configPairConj P ∈ 𝒰 j Xc}

variable {𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount n M L j)) →
    Set (ConfigPair (ι → ZMod n) ι A)} {γ : ℝ} {G : Subgroup (unitary A)}
  {hG : IsClosed (G : Set (unitary A))}

omit [Fintype ι] [DecidableEq ι] in
theorem schwarzCoreDomains_subset (j : ℕ) (Xc : Finset (ι → ZMod (cubeCount n M L j))) :
    schwarzCoreDomains 𝒰 j Xc ⊆ 𝒰 j Xc :=
  fun _ hP ↦ hP.1

omit [Fintype ι] [DecidableEq ι] in
theorem mem_schwarzCoreDomains_of_fixed {j : ℕ} {Xc : Finset (ι → ZMod (cubeCount n M L j))}
    {P : ConfigPair (ι → ZMod n) ι A} (hP : P ∈ 𝒰 j Xc) (hΘ : configPairConj P = P) :
    P ∈ schwarzCoreDomains 𝒰 j Xc :=
  ⟨hP, hΘ.symm ▸ hP⟩

/-- **The completed data are Schwarz-symmetric** at every level, on every family of domains. -/
theorem isSchwarzAt_schwarzCompletion (𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount n M L j)) →
    Set (ConfigPair (ι → ZMod n) ι A)) (γ : ℝ) (j : ℕ) :
    D.schwarzCompletion.IsSchwarzAt 𝒰 γ j := fun Xc _ g _ P hP hΘP ↦
  isSchwarzOn_schwarzCompletion (Θ := configPairConj) configPairConj_configPairConj
    (𝒰 j Xc) (D.term j Xc g) P hP hΘP

/-! ### The clauses of the class -/

theorem IsLocalAt.schwarzCompletion {j : ℕ} (h : D.IsLocalAt j) :
    D.schwarzCompletion.IsLocalAt j := fun Xc g P P' hPP' ↦ by
  refine schwarzCompletion_congr (h Xc g P P' hPP') (h Xc g _ _ fun l hl ↦ ?_)
  obtain ⟨h1, h2⟩ := hPP' l hl
  exact ⟨by simp [configPairConj, h1], by simp [configPairConj, h2]⟩

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem IsAnalyticAt.schwarzCompletion [NeZero n] {j : ℕ}
    (h : D.IsAnalyticAt G hG 𝒰 γ j) :
    D.schwarzCompletion.IsAnalyticAt G hG (schwarzCoreDomains 𝒰) γ j :=
  fun Xc hX g hg P hP ↦ by
    have h𝔤 : ∀ x ∈ (Unitary.complexLieAlgebra G hG).toSubmodule,
        star x ∈ (Unitary.complexLieAlgebra G hG).toSubmodule :=
      fun _ hx ↦ Unitary.star_mem_complexLieAlgebra hx
    have h1 := h Xc hX g hg P hP.1
    have h2 : AnalyticAt ℂ (fun q ↦ D.term j Xc g (pairTwist _ q (configPairConj P)))
        (coordStar _ h𝔤 0) := by
      rw [coordStar_zero]
      exact h Xc hX g hg _ hP.2
    have h3 := (h1.add (AnalyticAt.conj_comp_of_norm_map (coordStar_add _ h𝔤)
      (coordStar_smul _ h𝔤) (norm_coordStar _ h𝔤) h2)).div_const (c := (2 : ℂ))
    refine h3.congr (Filter.Eventually.of_forall fun q ↦ ?_)
    simp only [schwarzCompletion_term, configPairConj_pairTwist _ h𝔤, Pi.add_apply]

theorem IsSmoothAt.schwarzCompletion {j : ℕ} (h : D.IsSmoothAt 𝒰 γ j) :
    D.schwarzCompletion.IsSmoothAt (schwarzCoreDomains 𝒰) γ j := fun Xc hX P hP ↦ by
  have h1 := h Xc hX P hP.1
  have h2 := conjCLE.contDiff.comp_contDiffOn (h Xc hX _ hP.2)
  exact (h1.add h2).div_const (2 : ℂ)

theorem IsBoundedAt.schwarzCompletion {κ E₀ : ℝ} {j : ℕ}
    (h : D.IsBoundedAt 𝒰 κ E₀ γ j) :
    D.schwarzCompletion.IsBoundedAt (schwarzCoreDomains 𝒰) κ E₀ γ j := fun Xc hX g hg P hP ↦
  norm_schwarzCompletion_le (h Xc hX g hg P hP.1) (h Xc hX g hg _ hP.2)

theorem IsGaugeInvariantAt.schwarzCompletion [NeZero n] {j : ℕ}
    (h : D.IsGaugeInvariantAt G hG 𝒰 γ j) :
    D.schwarzCompletion.IsGaugeInvariantAt G hG (schwarzCoreDomains 𝒰) γ j :=
  fun Xc hX g hg P hP u hu ↦ by
    refine schwarzCompletion_congr (h Xc hX g hg P hP.1 u hu) ?_
    rw [configPairConj_pairGaugeTransform]
    exact h Xc hX g hg _ hP.2 _ fun x ↦ unitsConjHom_mem_complexification (hu x)

/-! ### Finite sums at the physical pairs -/

theorem termSum_schwarzCompletion {j : ℕ} (hc : cubeCount n M L j ≠ 0) (g : ℝ)
    (P : ConfigPair (ι → ZMod n) ι A) :
    D.schwarzCompletion.termSum j g P =
      _root_.schwarzCompletion configPairConj (D.termSum j g) P := by
  have : NeZero (cubeCount n M L j) := ⟨hc⟩
  unfold termSum
  rw [_root_.schwarzCompletion_finsum]
  simp only [_root_.schwarzCompletion_finsum_prop]
  rfl

/-- **At a fixed pair the completed term sum is the real part of the old one.** -/
theorem termSum_schwarzCompletion_of_fixed {j : ℕ} (hc : cubeCount n M L j ≠ 0) (g : ℝ)
    {P : ConfigPair (ι → ZMod n) ι A} (hP : configPairConj P = P) :
    D.schwarzCompletion.termSum j g P = ((D.termSum j g P).re : ℂ) := by
  rw [termSum_schwarzCompletion hc, schwarzCompletion_apply_of_apply_eq hP]

theorem IsSymmetricAt.schwarzCompletion [NeZero n] {proj : A →L[ℂ] A}
    (hproj : ∀ a, IsSelfAdjoint a → IsSelfAdjoint (proj a)) {j : ℕ}
    (hc : cubeCount n M L j ≠ 0) (h : D.IsSymmetricAt proj 𝒰 γ j) :
    D.schwarzCompletion.IsSymmetricAt proj (schwarzCoreDomains 𝒰) γ j :=
  fun φ σ s hφ hblock g hg U hU hU' ↦ by
    rw [termSum_schwarzCompletion_of_fixed hc g (configPairConj_realPair hproj j _),
      termSum_schwarzCompletion_of_fixed hc g (configPairConj_realPair hproj j _),
      h φ σ s hφ hblock g hg U (fun Xc hX ↦ (hU Xc hX).1) fun Xc hX ↦ (hU' Xc hX).1]

/-! ### The class -/

/-- **No-loss class theorem** (RS12 `notes_schwarz.md` Proposition 5.1): the completed data of
data in the inductive class are in the inductive class with the same constants, on the `Θ`-cores
of the domains, for a projection preserving self-adjoint elements. -/
theorem schwarzCompletion_mem_inductiveClass [NeZero n]
    {proj : A →L[ℂ] A} {κ E₀ : ℝ} {k : ℕ}
    (hproj : ∀ a, IsSelfAdjoint a → IsSelfAdjoint (proj a))
    (hc : ∀ j, 1 ≤ j → j ≤ k → cubeCount n M L j ≠ 0)
    (hD : D ∈ inductiveClass G hG proj 𝒰 κ E₀ γ k) :
    D.schwarzCompletion ∈ inductiveClass G hG proj (schwarzCoreDomains 𝒰) κ E₀ γ k := by
  obtain ⟨hg, hD⟩ := hD
  refine ⟨hg, fun j hj hjk ↦ ?_⟩
  obtain ⟨hloc, han, hsm, hbd, hgauge, hsym, hβ⟩ := hD j hj hjk
  exact ⟨hloc.schwarzCompletion, han.schwarzCompletion, hsm.schwarzCompletion,
    hbd.schwarzCompletion, hgauge.schwarzCompletion,
    hsym.schwarzCompletion hproj (hc j hj hjk), hβ⟩

/-- **The completed boundary data are boundary data** with the same constants, on the `Θ`-cores
of the domains. -/
theorem schwarzCompletion_mem_boundaryClass [LinearOrder ι] [NeZero n]
    {κ B₀ : ℝ} {k : ℕ} {B : EffectiveActionData ι A n M L}
    (hB : B ∈ LargeField.boundaryClass G hG 𝒰 κ B₀ γ k) :
    B.schwarzCompletion ∈ LargeField.boundaryClass G hG (schwarzCoreDomains 𝒰) κ B₀ γ k :=
  fun j hj hjk ↦ by
    obtain ⟨hloc, han, hsm, hbd, hgauge⟩ := hB j hj hjk
    exact ⟨hloc.schwarzCompletion, han.schwarzCompletion, hsm.schwarzCompletion,
      hbd.schwarzCompletion, hgauge.schwarzCompletion⟩

omit [DecidableEq ι] in
/-- **The completion of the merged family** is the merged family of the completions: the
completion of `E + 𝐑` is the completion of `E` plus that of `𝐑`. -/
theorem schwarzCompletion_mergeRemainder (D : EffectiveActionData ι A n M L)
    (Rm : RemainderTerms ι A n M L) :
    (D.mergeRemainder Rm).schwarzCompletion =
      D.schwarzCompletion.mergeRemainder (D.withTerm Rm).schwarzCompletion.term := by
  simp only [schwarzCompletion, mergeRemainder, withTerm, mk.injEq, true_and]
  funext j Xc g P
  simp only [_root_.schwarzCompletion, map_add]
  ring

/-- **The completed `𝐑`-made terms are `𝐑`-made terms** with the same constants, on the `Θ`-cores
of the domains. -/
theorem schwarzCompletion_mem_remainderClass [LinearOrder ι] [NeZero n]
    {κR κ : ℝ} {k w : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {D : EffectiveActionData ι A n M L} {Rm : RemainderTerms ι A n M L}
    (hR : Rm ∈ LargeField.remainderClass G hG 𝒰 κR κ γ k w Ω D) :
    (D.withTerm Rm).schwarzCompletion.term ∈
      LargeField.remainderClass G hG (schwarzCoreDomains 𝒰) κR κ γ k w Ω D.schwarzCompletion :=
  fun j hj hjk ↦ by
    obtain ⟨hloc, han, hgauge, hbd, hsupp⟩ := hR j hj hjk
    refine ⟨hloc.schwarzCompletion, han.schwarzCompletion, hgauge.schwarzCompletion,
      fun Xc hX g hg P hP ↦ norm_schwarzCompletion_le (hbd Xc hX g hg P hP.1)
        (hbd Xc hX g hg _ hP.2), fun Xc hXc ↦ ?_⟩
    funext g P
    simp [schwarzCompletion_term, hsupp Xc hXc]

/-! ### The physical actions -/

variable [LinearOrder ι] [NeZero n] {proj : A →L[ℂ] A} (f : unitary A → ℝ)

/-- **The physical action is unchanged** (RS12 `notes_schwarz.md` (5.5)): the effective action of
the completed data is the real part of the old one. -/
theorem action_schwarzCompletion (hproj : ∀ a, IsSelfAdjoint a → IsSelfAdjoint (proj a))
    {k : ℕ} (hc : ∀ j, 1 ≤ j → j ≤ k → cubeCount n M L j ≠ 0)
    (U : LatticeLink (ι → ZMod n) ι → unitary A) :
    D.schwarzCompletion.action proj f k U = ((D.action proj f k U).re : ℂ) := by
  have hT (j : ℕ) (hj : j ∈ range k) (V : LatticeLink (ι → ZMod n) ι → unitary A) :
      D.schwarzCompletion.termSum (j + 1) (D.coupling j) (realPair n L proj (j + 1) V) =
        ((D.termSum (j + 1) (D.coupling j) (realPair n L proj (j + 1) V)).re : ℂ) :=
    termSum_schwarzCompletion_of_fixed (hc _ (by omega) (Finset.mem_range.1 hj)) _
      (configPairConj_realPair hproj _ V)
  rw [action, action]
  simp only [schwarzCompletion_coupling, schwarzCompletion_beta]
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hT j hj U, hT j hj 1]]
  simp only [add_re, ofReal_re, re_sum, sub_re]
  push_cast
  rfl

omit [LinearOrder ι] in
theorem interiorTermSum_schwarzCompletion_of_fixed {t : ℕ} [NeZero t]
    {D : EffectiveActionData ι A t M L} (w : ℕ) (Ω : ℕ → Finset (ι → ZMod t)) {j : ℕ}
    (hc : cubeCount t M L j ≠ 0) (g : ℝ) {P : ConfigPair (ι → ZMod t) ι A}
    (hP : configPairConj P = P) :
    LargeField.interiorTermSum D.schwarzCompletion w Ω j g P =
      ((LargeField.interiorTermSum D w Ω j g P).re : ℂ) := by
  have : NeZero (cubeCount t M L j) := ⟨hc⟩
  unfold LargeField.interiorTermSum
  rw [← finsum_schwarzCompletion_of_apply_eq (F := fun Xc P ↦ ∑ᶠ (_ : IsLocalizationDomain _ Xc)
    (_ : LargeField.IsDomainInterior w j Ω Xc), D.term j Xc g P) hP]
  simp only [_root_.schwarzCompletion_finsum_prop]
  rfl

/-- **The action on domains is unchanged** (RS12 `notes_schwarz.md` (5.6)): for completed data
and completed boundary data, `domainAction + boundaryAction` is the real part of the old sum. -/
theorem domainAction_add_boundaryAction_schwarzCompletion {t : ℕ} [NeZero t]
    (hproj : ∀ a, IsSelfAdjoint a → IsSelfAdjoint (proj a))
    {D B : EffectiveActionData ι A t M L} (w : ℕ) (Ω : ℕ → Finset (ι → ZMod t)) {k : ℕ}
    (hc : ∀ j, 1 ≤ j → j ≤ k → cubeCount t M L j ≠ 0)
    (U : LatticeLink (ι → ZMod t) ι → unitary A) :
    LargeField.domainAction proj f D.schwarzCompletion w Ω k U +
        LargeField.boundaryAction proj B.schwarzCompletion w Ω k U =
      ((LargeField.domainAction proj f D w Ω k U +
        LargeField.boundaryAction proj B w Ω k U).re : ℂ) := by
  have hI (j : ℕ) (hj : j ∈ range k) (V : LatticeLink (ι → ZMod t) ι → unitary A) :
      LargeField.interiorTermSum D.schwarzCompletion w Ω (j + 1) (D.coupling j)
          (realPair t L proj (j + 1) V) =
        ((LargeField.interiorTermSum D w Ω (j + 1) (D.coupling j)
          (realPair t L proj (j + 1) V)).re : ℂ) :=
    interiorTermSum_schwarzCompletion_of_fixed w Ω (hc _ (by omega) (Finset.mem_range.1 hj)) _
      (configPairConj_realPair hproj _ V)
  have hB (j : ℕ) (hj : j ∈ range k) :
      ∑ᶠ (Xc : Finset (ι → ZMod (cubeCount t M L (j + 1)))) (_ : IsLocalizationDomain _ Xc)
        (_ : ¬ LargeField.IsDomainInterior w (j + 1) Ω Xc)
        (_ : (domainSites t M L (j + 1) Xc ∩ (Ω (j + 1) : Set (ι → ZMod t))).Nonempty),
        B.schwarzCompletion.term (j + 1) Xc (B.coupling j) (realPair t L proj (j + 1) U) =
      ((∑ᶠ (Xc : Finset (ι → ZMod (cubeCount t M L (j + 1)))) (_ : IsLocalizationDomain _ Xc)
        (_ : ¬ LargeField.IsDomainInterior w (j + 1) Ω Xc)
        (_ : (domainSites t M L (j + 1) Xc ∩ (Ω (j + 1) : Set (ι → ZMod t))).Nonempty),
        B.term (j + 1) Xc (B.coupling j) (realPair t L proj (j + 1) U)).re : ℂ) := by
    have : NeZero (cubeCount t M L (j + 1)) := ⟨hc _ (by omega) (Finset.mem_range.1 hj)⟩
    rw [← finsum_schwarzCompletion_of_apply_eq (F := fun Xc P ↦ ∑ᶠ (_ : IsLocalizationDomain _ Xc)
      (_ : ¬ LargeField.IsDomainInterior w (j + 1) Ω Xc)
      (_ : (domainSites t M L (j + 1) Xc ∩ (Ω (j + 1) : Set (ι → ZMod t))).Nonempty),
      B.term (j + 1) Xc (B.coupling j) P) (configPairConj_realPair hproj _ U)]
    simp only [_root_.schwarzCompletion_finsum_prop]
    rfl
  have hW : LargeField.layerWilsonAction f D.schwarzCompletion Ω k U =
      LargeField.layerWilsonAction f D Ω k U := rfl
  rw [LargeField.domainAction, LargeField.domainAction, LargeField.boundaryAction_eq_sum,
    LargeField.boundaryAction_eq_sum, hW]
  simp only [schwarzCompletion_coupling]
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [hI j hj U, hI j hj 1], Finset.sum_congr rfl hB]
  simp only [add_re, ofReal_re, re_sum, sub_re]
  push_cast
  rfl

/-! ### The complete exponent of the completed data -/

variable {fC : Aˣ → ℂ}

/-- **The complete exponent of the completed data is Schwarz-symmetric**, with no hypothesis on
the terms (`isSchwarzOn_pairAction` with `isSchwarzAt_schwarzCompletion`). -/
theorem isSchwarzOn_pairAction_schwarzCompletion
    (hproj : ∀ a, IsSelfAdjoint a → IsSelfAdjoint (proj a))
    (hfC : ∀ u, fC (unitsConjHom u) = conj (fC u)) {k : ℕ}
    (hg : ∀ j < k, D.coupling j ∈ Set.Icc (0 : ℝ) γ)
    (h1 : ∀ j, 1 ≤ j → j ≤ k → IsAdmissibleAt proj 𝒰 j 1) :
    IsSchwarzOn multiPairConj (pairDomain 𝒰 k) (D.schwarzCompletion.pairAction proj fC k) :=
  isSchwarzOn_pairAction hproj hfC (fun j _ _ ↦ isSchwarzAt_schwarzCompletion 𝒰 γ j) hg h1

/-- **The complete exponent of the completed data is real at `(U, 0)`** (Y-B12, the
real-positivity invariant; RS12 `notes_schwarz.md` Theorem 1 (1.2)). -/
theorem im_pairAction_zeroCurrent_schwarzCompletion
    (hproj : ∀ a, IsSelfAdjoint a → IsSelfAdjoint (proj a))
    (hfC : ∀ u, fC (unitsConjHom u) = conj (fC u)) {k : ℕ}
    (hg : ∀ j < k, D.coupling j ∈ Set.Icc (0 : ℝ) γ)
    (h1 : ∀ j, 1 ≤ j → j ≤ k → IsAdmissibleAt proj 𝒰 j 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary A}
    (hU : ∀ j, 1 ≤ j → j ≤ k → ∀ Xc, IsLocalizationDomain _ Xc →
      ((Unitary.toUnits ∘ U, 0) : ConfigPair (ι → ZMod n) ι A) ∈ 𝒰 j Xc) :
    (D.schwarzCompletion.pairAction proj fC k (fun _ ↦ (Unitary.toUnits ∘ U, 0))).im = 0 :=
  im_pairAction_zeroCurrent hproj hfC (fun j _ _ ↦ isSchwarzAt_schwarzCompletion 𝒰 γ j) hg h1 hU

end EffectiveActionData

end LatticeGauge
