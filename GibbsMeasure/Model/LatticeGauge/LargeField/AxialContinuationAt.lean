/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BalabanRepresentationOfAt
public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialContinuationCollar
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.UnitaryTelescoping

/-!
# Axial continuations at the class constant of the order: W1 and W2

`LargeField.not_exists_isAxialContinuationOf_twistTube` (`AxialContinuationCollar`) rules out an
axial continuation along `twistTube … α₁ Ξ` in the class of constant `ε` when a real traceless
`X₀` with `‖X₀‖ < α₁` has `ε + ‖∂U(p) - 1‖ ≤ ‖exp (i ξ X₀) - 1‖`. At the class constant `εᵥ` of
`EventuallyChosenAt` (chosen before the radii, `BalabanRepresentationOfAt`) that antecedent fails
for every such `X₀`, at every level, every background and every plaquette, because
`‖exp (i ξ X₀) - 1‖ ≤ ξ ‖X₀‖ < α₁ < εᵥ`:

* `LargeField.norm_exp_ofReal_smul_I_smul_sub_one_le`: `‖exp (i ξ a) - 1‖ ≤ ξ ‖a‖` for a
  self-adjoint `a` of a C⋆-algebra and `ξ ≥ 0` (`Unitary.norm_expUnitary_smul_sub_one_le`);
* `EventuallyChosenAt.zero_lt_α₁_and_α₁_lt`: far enough along the order, `0 < α₁ < εᵥ`;
* `EventuallyChosenAt.not_le_norm_exp_sub_one`: the negation of the antecedent of
  `not_exists_isAxialContinuationOf_twistTube` at class constant `εᵥ`, spacing `L^{-j}`, radius
  `α₁`, for every `j`, every field `U`, every plaquette and every admitted `X₀`;
* `EventuallyChosenAt.sin_levelSpacing_mul_lt`: `sin (L^{-j} α₁ / 2) < εᵥ` at every level `j`,
  so the curvature hypotheses `‖∂U(q) - 1‖ ≤ sin (L^{-j} α₁ / 2) - ε` of the vacuity theorems of
  `AxialContinuationCollarLeaf`, read at `ε = εᵥ`, are unsatisfiable.

These are failures of the hypotheses of the non-existence theorems (W1), not existence. Existence on
a model domain sequence (W2):

* `LargeField.isAxialContinuationOf_twistedField_restrict`: on every domain sequence with
  `Ω k = ∅` for `k ≥ 1` (every plaquette meeting `Ω 0` is a collar plaquette of layer `0`), at an
  `SU(n)` field whose plaquettes meeting `Ω 0` are within `δ` of `1`, the twist cut to the links
  meeting `Ω 0` is an axial continuation along `twistTube … α₁ (Ω 0)` in the class of every
  constant `ε > (2 |ι| + 1)(δ + 4 ξ α₁)`, for every family of one-step maps (the four-link bound
  is the host's `Unitary.norm_coe_expUnitary_mul_mul_inv_mul_inv_sub_one_le`; the data are
  `LargeField.mixedData_congr_of_forall_eq_empty`);
* `LargeField.maximalDomainsUpTo_eq_empty_of_forall_dist_le`,
  `LargeField.isAxialContinuationOf_maximalDomainsUpTo_of_forall_dist_le`: the maximal
  subsequences of (iv) of a set `Ξ` every site of which lies within `ϱ` of the complement are such
  sequences;
* `EventuallyChosenAt.exists_isAxialContinuationOf_one_of_forall_eq_empty`: far enough along the
  order with the class constant, at every level, such a continuation through `U = 1` exists at
  class constant `εᵥ`; `EventuallyChosenAt.not_exists_isAxialContinuationOf_ε₀_and_exists`: on the
  same domains (with the four corners of a plaquette in `Ω 0`), background, tube and maps, at each
  fixed level, none exists at class constant `𝔭.ε₀` and one exists at `εᵥ`;
  `…_univ`: the hypotheses are met (`Ω 0` the whole torus).

Not proved here: existence at the domains of the continuation leaf (cubes of side `L^{m'+j}`, large
against `R₁ M₁`, so `Ω 1 ≠ ∅`), the owed existence leaf (CMP 102b Proposition 9, extract G.md:175:
the minimal configuration "has an extension to an analytic function of `G^c`-valued small
configurations `V'`").
-/

@[expose] public section

noncomputable section

open Filter Topology Complex
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

namespace LargeField

/-- **The exponential of a self-adjoint twist is within `ξ ‖a‖` of `1`**: for a self-adjoint `a`
of a C⋆-algebra and `ξ ≥ 0`, `‖exp (i ξ a) - 1‖ ≤ ξ ‖a‖` (`exp (i ξ a)` is the unitary
exponential of `ξ a`, `Unitary.norm_expUnitary_smul_sub_one_le`). -/
theorem norm_exp_ofReal_smul_I_smul_sub_one_le {A : Type*} [CStarAlgebra A] {a : A}
    (ha : IsSelfAdjoint a) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ‖NormedSpace.exp ((ξ : ℂ) • I • a) - 1‖ ≤ ξ * ‖a‖ := by
  have h := Unitary.norm_expUnitary_smul_sub_one_le ξ (⟨a, ha⟩ : selfAdjoint A)
  rw [abs_of_nonneg hξ] at h
  have he : ((selfAdjoint.expUnitary (ξ • (⟨a, ha⟩ : selfAdjoint A)) : unitary A) : A) =
      NormedSpace.exp ((ξ : ℂ) • I • a) := by
    rw [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, Complex.coe_smul, smul_comm ξ I]
  rw [he] at h
  exact h

end LargeField

namespace EventuallyChosenAt

/-- **The twist radius lies below the class constant**: far enough along the order with
the class constant, `0 < α₁ < εᵥ` (`radii_lt` at `c = 1`, `EventuallyChosen.domainConstants`).
-/
theorem zero_lt_α₁_and_α₁_lt : EventuallyChosenAt fun _ 𝔭 εᵥ _ ↦ 0 < 𝔭.α₁ ∧ 𝔭.α₁ < εᵥ :=
  ((radii_lt (fun _ ↦ 1) fun _ ↦ one_pos).and
    (of_eventuallyChosen EventuallyChosen.domainConstants)).mono fun _ _ _ _ h ↦
      ⟨h.2.2.1, by linarith [h.1.2, h.2.2.2]⟩

/-- **The antecedent of the collar non-existence fails at the class constant of the order** (W1):
far enough along the order with
the class constant, at every level `j`, on every torus `(ℤ/2L^p)⁴`, for every field `U`,
every plaquette `q` and every real traceless `X₀` with `‖X₀‖ < α₁`, the inequality
`εᵥ + ‖∂U(q) - 1‖ ≤ ‖exp (i L^{-j} X₀) - 1‖` of
`LargeField.not_exists_isAxialContinuationOf_twistTube` (class constant `εᵥ`, spacing `L^{-j}`,
radius `α₁`) is false, since `‖exp (i L^{-j} X₀) - 1‖ ≤ L^{-j} ‖X₀‖ < α₁ < εᵥ`. This is the
negation of that theorem's hypothesis, not the existence of a continuation. -/
theorem not_le_norm_exp_sub_one :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ (N p j : ℕ)
      (U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
        unitary (Matrix (Fin N) (Fin N) ℂ))
      (q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4))
      (X₀ : Matrix (Fin N) (Fin N) ℂ), X₀ ∈ (tracelessSubmodule (Fin N)).realForm →
        ‖X₀‖ < 𝔭.α₁ →
        ¬ εᵥ + ‖((plaquetteHolonomy (Pi.single · 1) U q : unitary (Matrix (Fin N) (Fin N) ℂ)) :
            Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
          ‖NormedSpace.exp ((levelSpacing L j : ℂ) • I • X₀) - 1‖ :=
  (zero_lt_α₁_and_α₁_lt.and (of_eventuallyChosen EventuallyChosen.basic)).mono
    fun L 𝔭 εᵥ _ h ↦ by
      intro N p j U q X₀ hX₀ hX₀α hle
      have hL : 1 ≤ L := by have := h.2.1; omega
      have hξ0 : 0 ≤ levelSpacing L j := levelSpacing_nonneg L j
      have hξ1 : levelSpacing L j ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hL))
      have hb := LargeField.norm_exp_ofReal_smul_I_smul_sub_one_le
        (Submodule.mem_realForm.1 hX₀).2 hξ0
      have h1 : levelSpacing L j * ‖X₀‖ ≤ ‖X₀‖ :=
        mul_le_of_le_one_left (norm_nonneg X₀) hξ1
      have h2 := norm_nonneg (((plaquetteHolonomy (Pi.single · 1) U q :
        unitary (Matrix (Fin N) (Fin N) ℂ)) : Matrix (Fin N) (Fin N) ℂ) - 1)
      linarith [h.1.2]

/-- **The curvature window of the collar vacuity is empty at the class constant of the order**:
far enough along the order with the class constant, `sin (L^{-j} α₁ / 2) < εᵥ` at every level
`j`, so no field has `‖∂U(q) - 1‖ ≤ sin (L^{-j} α₁ / 2) - εᵥ` (the hypothesis of
`EventuallyChosen.not_exists_isAxialContinuationOf_domainSites`, read at class constant `εᵥ`):
`sin x ≤ x`, `L^{-j} ≤ 1`, `α₁ < εᵥ`. -/
theorem sin_levelSpacing_mul_lt :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ j : ℕ, Real.sin (levelSpacing L j * (𝔭.α₁ / 2)) < εᵥ :=
  (zero_lt_α₁_and_α₁_lt.and (of_eventuallyChosen EventuallyChosen.basic)).mono
    fun L 𝔭 εᵥ _ h j ↦ by
      have hL : 1 ≤ L := by have := h.2.1; omega
      have hξ0 : 0 ≤ levelSpacing L j := levelSpacing_nonneg L j
      have hξ1 : levelSpacing L j ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hL))
      have hx : 0 ≤ levelSpacing L j * (𝔭.α₁ / 2) := mul_nonneg hξ0 (by linarith [h.1.1])
      calc Real.sin (levelSpacing L j * (𝔭.α₁ / 2)) ≤ levelSpacing L j * (𝔭.α₁ / 2) :=
            Real.sin_le hx
        _ ≤ 1 * (𝔭.α₁ / 2) := mul_le_mul_of_nonneg_right hξ1 (by linarith [h.1.1])
        _ < εᵥ := by linarith [h.1.1, h.1.2]

end EventuallyChosenAt

/-! ### W2: an axial continuation on a domain sequence whose deeper domains are empty -/

namespace LargeField

section Witness

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N K : ℕ}

omit [LinearOrder ι] in
/-- **On a domain sequence whose domains `Ω k`, `k ≥ 1`, are empty, every site has layer `0`.** -/
theorem layer_eq_zero_of_forall_eq_empty {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : ∀ k, 1 ≤ k → Ω k = ∅) (x : ι → ZMod (towerSize L N K)) :
    Multiscale.layer K Ω x = 0 := by
  unfold Multiscale.layer
  refine Nat.findGreatest_eq_zero_iff.2 fun j hj _ hx ↦ ?_
  rw [hΩ j hj] at hx
  exact Finset.notMem_empty x hx

variable [NeZero L] [NeZero N]

/-- **On a domain sequence whose domains `Ω k`, `k ≥ 1`, are empty, the data by any one-step maps
read the field on the links meeting `Ω 0` only**: every site has layer `0`, so the retained bonds
(`retainedBonds`) are the links of the finest level meeting `Ω 0`, on which the average by every
family `A` is the field (`finestAverage_self_apply_of_map`). -/
theorem mixedData_congr_of_forall_eq_empty {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : ∀ k, 1 ≤ k → Ω k = ∅)
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    {V V' : LevelField ι n L N K}
    (h : ∀ l, l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) → V l = V' l) :
    (fun i b ↦ mixedData Ω V i b A) = fun i b ↦ mixedData Ω V' i b A := by
  funext i b
  obtain ⟨b, hb⟩ := b
  have hb' := mem_retainedBonds.1 hb
  have hi : (i : ℕ) = K := by
    have hiK := i.isLt
    rcases hb'.1 with h1 | h1
    · obtain ⟨y, hy, -⟩ := Finset.mem_image.1 h1
      have hl := (Finset.mem_filter.1 hy).2
      rw [layer_eq_zero_of_forall_eq_empty hΩ] at hl
      omega
    · obtain ⟨y, hy, -⟩ := Finset.mem_image.1 h1
      have hl := (Finset.mem_filter.1 hy).2
      rw [layer_eq_zero_of_forall_eq_empty hΩ] at hl
      omega
  obtain rfl : i = Fin.last K := Fin.ext hi
  have hmeets : LatticeLink.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K)))
      (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) := by
    rcases hb'.1 with h1 | h1
    · obtain ⟨y, hy, hyb⟩ := Finset.mem_image.1 h1
      have hyb' : y = b.site := (towerIndex_self y).symm.trans hyb
      left
      rw [← hyb']
      exact Finset.mem_coe.2 (Finset.mem_filter.1 hy).1
    · obtain ⟨y, hy, hyb⟩ := Finset.mem_image.1 h1
      have hyb' : y = b.target (Pi.single · 1) := (towerIndex_self y).symm.trans hyb
      right
      change b.target (Pi.single · 1) ∈ _
      rw [← hyb']
      exact Finset.mem_coe.2 (Finset.mem_filter.1 hy).1
  change finestAverage L N K V b A = finestAverage L N K V' b A
  rw [finestAverage_self_apply_of_map, finestAverage_self_apply_of_map]
  exact h b hmeets

open Classical in
/-- **W2: an axial continuation exists on a domain sequence whose domains `Ω k`, `k ≥ 1`, are
empty** (every plaquette with a corner in `Ω 0` is then a collar
plaquette of layer `0`, exactly where the collar argument bites at a small class constant). For
`ξ, α₁, δ ≥ 0`, an `SU(n)` field `U` whose plaquettes meeting `Ω 0` are within `δ` of `1`, and
a class constant `ε` with `(2 |ι| + 1)(δ + 4 ξ α₁) < ε`, the twist `B ↦ exp (i ξ B') U`, `B'` the
twist `B` cut to the links meeting `Ω 0`, is an axial continuation along
`twistTube … α₁ (Ω 0)` in the class of constant `ε`, for every family `A` of one-step maps. At a
real point `B` the minimiser for the data of `V` is the cut twist `W`: the data are the field on
the links meeting `Ω 0` (`mixedData_congr_of_forall_eq_empty`), so `W` has the data of `V`; every
link of a plaquette contained in `Ω 0` is frozen (layer `0`), so the action on `Ω 0` is constant
on the fibre and `W` minimises; `W` is in the class (`‖∂W - 1‖ ≤ δ + 4 ξ α₁` on the plaquettes
meeting `Ω 0`, `‖D⋆ ∂W‖ ≤ 2 |ι| (δ + 4 ξ α₁)` on the links meeting it,
`norm_plaquetteDivergence_le_of_meets`); the axial clause is empty (`domainCoarseSites Ω m` is the
image of `Ω (K - m) = ∅`). The cut is needed because the class reads the plaquettes with one corner
in `Ω 0` and `B` is free off `Ω 0`. This is a witness of the predicate on such sequences, not
the existence leaf at the domains of the continuation leaf (owed, CMP 102b Proposition 9, extract
G.md:175: the minimal configuration "has an extension to an analytic function of `G^c`-valued small
configurations `V'`"). -/
theorem isAxialContinuationOf_twistedField_restrict {ε ξ α₁ δ : ℝ} (hξ : 0 ≤ ξ) (hα₁ : 0 ≤ α₁)
    (hδ : 0 ≤ δ) {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : ∀ k, 1 ≤ k → Ω k = ∅)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    (hU : ∀ l, U l ∈ specialUnitarySubgroup n)
    (hUδ : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      q.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
        ‖((plaquetteHolonomy (Pi.single · 1) U q : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ) - 1‖ ≤ δ)
    (hε : (2 * Fintype.card ι + 1) * (δ + 4 * (ξ * α₁)) < ε)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) :
    IsAxialContinuationOf ε ξ Ω U
      (twistTube (Pi.single · 1) (tracelessSubmodule n) α₁
        (Ω 0 : Set (ι → ZMod (towerSize L N K))))
      (fun B ↦ twistedField ξ (fun l ↦ if l.Meets (Pi.single · 1)
        (Ω 0 : Set (ι → ZMod (towerSize L N K))) then (B l : Matrix n n ℂ) else 0) U) A := by
  have hlayer := layer_eq_zero_of_forall_eq_empty hΩ
  have hδ'0 : 0 ≤ δ + 4 * (ξ * α₁) := by positivity
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  refine ⟨fun B₀ _ ↦ AnalyticAt.pi fun l ↦ ?_, fun B hB hBr V hV ↦ ?_⟩
  · simp only [twistedField, Units.val_mul, coe_expUnit, Unitary.val_toUnits_apply]
    by_cases hl : l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K)))
    · simp only [hl, ↓reduceIte]
      have h1 : AnalyticAt ℂ (fun B : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          tracelessSubmodule n ↦ ((B l : tracelessSubmodule n) : Matrix n n ℂ)) B₀ :=
        ((tracelessSubmodule n).subtypeL.comp (ContinuousLinearMap.proj l :
          (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n) →L[ℂ]
            tracelessSubmodule n)).analyticAt B₀
      exact ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp
        ((h1.fun_const_smul (c := I)).fun_const_smul (c := (ξ : ℂ)))).mul analyticAt_const
    · simp only [hl, ↓reduceIte, smul_zero, NormedSpace.exp_zero, one_mul]
      exact analyticAt_const
  · let B' : LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n := fun l ↦
      if l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) then B l else 0
    have hB'c (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : (B' l : Matrix n n ℂ) =
        if l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) then
          (B l : Matrix n n ℂ) else 0 := by
      by_cases h : l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) <;>
        simp [B', h]
    have hB'r (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
        (B' l : Matrix n n ℂ) ∈ (tracelessSubmodule n).realForm := by
      rw [hB'c]
      split_ifs
      exacts [hBr l, zero_mem _]
    obtain ⟨W, hW⟩ := exists_levelField_twistedField (L := L) (N := N) (ξ := ξ) hU hB'r
    have hfun : (fun l ↦ if l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K)))
        then (B l : Matrix n n ℂ) else 0) = fun l ↦ (B' l : Matrix n n ℂ) :=
      funext fun l ↦ (hB'c l).symm
    have hWV (l : LatticeLink (ι → ZMod (towerSize L N K)) ι)
        (hl : l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K)))) : W l = V l := by
      refine Subtype.ext ?_
      rw [hW l, hV l hl]
      simp only [twistedField, hB'c, hl, ↓reduceIte]
    have hdata : (fun i b ↦ mixedData Ω W i b A) = fun i b ↦ mixedData Ω V i b A :=
      mixedData_congr_of_forall_eq_empty hΩ hWV
    obtain ⟨x, hx⟩ : ∃ x : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        selfAdjoint (Matrix n n ℂ), ∀ l, ((x l : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) =
          ξ • (B' l : Matrix n n ℂ) :=
      ⟨fun l ↦ ξ • ⟨(B' l : Matrix n n ℂ), (Submodule.mem_realForm.1 (hB'r l)).2⟩, fun _ ↦ rfl⟩
    have hEW : toUnitaryLevelField W = fun l ↦ selfAdjoint.expUnitary (x l) * U l := by
      funext l
      refine Subtype.ext ?_
      change (W l : Matrix n n ℂ) = ((selfAdjoint.expUnitary (x l) : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) * (U l : Matrix n n ℂ)
      rw [hW l, selfAdjoint.expUnitary_coe, hx l]
      simp only [twistedField, Units.val_mul, coe_expUnit, Unitary.val_toUnits_apply]
      rw [Complex.coe_smul, smul_comm ξ I]
    have hxn (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : ‖x l‖ ≤ ξ * α₁ := by
      change ‖((x l : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤ ξ * α₁
      rw [hx l, norm_smul, Real.norm_of_nonneg hξ]
      refine mul_le_mul_of_nonneg_left ?_ hξ
      rw [hB'c]
      split_ifs with hl
      · exact (hB l hl).le
      · simpa using hα₁
    have hWp (q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
        (hq : q.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K)))) :
        ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) q :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ + 4 * (ξ * α₁) := by
      have h0 := hUδ q hq
      rw [hEW]
      simp only [plaquetteHolonomy, squareHolonomy] at h0 ⊢
      refine (Unitary.norm_coe_expUnitary_mul_mul_inv_mul_inv_sub_one_le _ _ _ _ _ _ _ _).trans ?_
      linarith [hxn ⟨q.site, q.dir1⟩, hxn ⟨q.site + Pi.single q.dir1 1, q.dir2⟩,
        hxn ⟨q.site + Pi.single q.dir2 1, q.dir1⟩, hxn ⟨q.site, q.dir2⟩]
    have hclass : toUnitaryLevelField W ∈ domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε) (fun _ ↦ ε) Ω K
        (Ω 0 : Set (ι → ZMod (towerSize L N K))) := by
      refine ⟨fun q hq ↦ ?_, fun l hl ↦ ?_⟩
      · have hlay : plaquetteLayer (Pi.single · 1) K Ω q = 0 := by
          simp only [plaquetteLayer, hlayer, max_self]
        rw [hlay]
        simp only [levelSpacing, pow_zero, inv_one, one_pow, mul_one]
        nlinarith [hWp q hq, mul_nonneg hc hδ'0]
      · have hlay : linkLayer (Pi.single · 1) K Ω l = 0 := by
          simp only [linkLayer, hlayer, max_self]
        rw [hlay]
        simp only [levelSpacing, pow_zero, inv_one, one_pow, mul_one]
        have hq (q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
            (hq1 : q.Meets (Pi.single · 1) {l.site})
            (hq2 : q.Meets (Pi.single · 1) {l.site + Pi.single l.dir 1}) :
            q.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) := by
          rcases hl with h | h
          · exact hq1.mono (Set.singleton_subset_iff.2 h)
          · exact hq2.mono (Set.singleton_subset_iff.2 h)
        have hb := norm_plaquetteDivergence_le_of_meets (Pi.single · 1) hδ'0
          (toUnitaryLevelField W) l fun q hq1 hq2 ↦ hWp q (hq q hq1 hq2)
        nlinarith [mul_nonneg hc hδ'0]
    refine ⟨W, ⟨⟨hclass, hdata, fun U' _ hU' ↦ le_of_eq (domainWilsonAction_congr _ fun l hl ↦ ?_)⟩,
      fun m hm x _ hx ↦ ?_⟩, fun l _ ↦ ?_⟩
    · obtain ⟨h1, -⟩ := endpoints_mem_of_mem_domainLinks hl
      exact apply_eq_of_mixedData_eq_of_meets_of_layer_eq_zero_of_map (hdata.trans hU'.symm)
        (Or.inl h1) (hlayer _) (hlayer _)
    · simp [domainCoarseSites, hΩ (K - m) (by omega)] at hx
    · exact (congrArg (fun f ↦ ((twistedField ξ f U l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))
        hfun).trans (hW l).symm

/-- **The maximal subsequences of an all-collar set are empty beyond `Ω 0`**: if every site of `Ξ`
lies within graph distance `ϱ ≥ 0` (of the nearest-neighbour torus) of a site outside `Ξ`, then
`maximalDomainsUpTo L N K M₁ ϱ Ξ m k = ∅` for every `k ≥ 1` (`maximalDomains`: `Ω_{j+1}` keeps
only the sites farther than `ϱ L^j` from the complement of `Ω_j ⊆ Ξ`). Such sequences are the
domain sequences of `isAxialContinuationOf_twistedField_restrict` with `Ω 0 = Ξ`. -/
theorem maximalDomainsUpTo_eq_empty_of_forall_dist_le {M₁ : ℕ} {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    {Ξ : Set (ι → ZMod (towerSize L N K))}
    (hΞ : ∀ x ∈ Ξ, ∃ z ∉ Ξ, ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist z x : ℝ) ≤ ϱ) (m k : ℕ) (hk : 1 ≤ k) :
    maximalDomainsUpTo L N K M₁ ϱ Ξ m k = ∅ := by
  classical
  have hsub : ∀ j y, y ∈ maximalDomains L N M₁ ϱ (Finset.univ.filter (· ∈ Ξ)) j → y ∈ Ξ := by
    intro j
    induction j with
    | zero => intro y hy; simpa [maximalDomains] using hy
    | succ j ih =>
      intro y hy
      refine ih y (by_contra fun hny ↦ ?_)
      have h := (mem_maximalDomains_succ.1 hy) y (fun _ ↦ rfl) y hny
      rw [SimpleGraph.dist_self] at h
      have : (0 : ℝ) ≤ ϱ * L ^ j := by positivity
      push_cast at h
      linarith
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_
  simp only [maximalDomainsUpTo, truncatedDomains] at hx
  split_ifs at hx
  · obtain ⟨z, hz, hd⟩ := hΞ x (hsub _ x hx)
    have h := (mem_maximalDomains_succ.1 hx) x (fun _ ↦ rfl) z fun hzj ↦ hz (hsub j z hzj)
    have hL : (1 : ℝ) ≤ (L : ℝ) ^ j :=
      one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
    nlinarith [mul_le_mul_of_nonneg_left hL hϱ]
  · simp at hx

open Classical in
/-- **W2 on the maximal subsequences of an all-collar set** (the domain sequences of the tower
condition (iv), `maximalDomainsUpTo`): `isAxialContinuationOf_twistedField_restrict` at
`Ω = maximalDomainsUpTo L N K M₁ ϱ Ξ m`, every site of `Ξ` within `ϱ` of a site outside `Ξ`
(`maximalDomainsUpTo_eq_empty_of_forall_dist_le`; `Ω 0 = Ξ`). The domains of the continuation
leaf are not all-collar (their cubes are large against `R₁ M₁`): there the existence is the owed
leaf (CMP 102b Proposition 9, extract G.md:175: the minimal configuration "has an extension to an
analytic function of `G^c`-valued small configurations `V'`"). -/
theorem isAxialContinuationOf_maximalDomainsUpTo_of_forall_dist_le {ε ξ α₁ δ ϱ : ℝ} {M₁ m : ℕ}
    (hξ : 0 ≤ ξ) (hα₁ : 0 ≤ α₁) (hδ : 0 ≤ δ) (hϱ : 0 ≤ ϱ)
    {Ξ : Set (ι → ZMod (towerSize L N K))}
    (hΞ : ∀ x ∈ Ξ, ∃ z ∉ Ξ, ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist z x : ℝ) ≤ ϱ)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    (hU : ∀ l, U l ∈ specialUnitarySubgroup n)
    (hUδ : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, q.Meets (Pi.single · 1) Ξ →
        ‖((plaquetteHolonomy (Pi.single · 1) U q : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ) - 1‖ ≤ δ)
    (hε : (2 * Fintype.card ι + 1) * (δ + 4 * (ξ * α₁)) < ε)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) :
    IsAxialContinuationOf ε ξ (maximalDomainsUpTo L N K M₁ ϱ Ξ m) U
      (twistTube (Pi.single · 1) (tracelessSubmodule n) α₁ Ξ)
      (fun B ↦ twistedField ξ (fun l ↦ if l.Meets (Pi.single · 1) Ξ then (B l : Matrix n n ℂ)
        else 0) U) A := by
  have hΩ := maximalDomainsUpTo_eq_empty_of_forall_dist_le (M₁ := M₁) hϱ hΞ m
  have h := isAxialContinuationOf_twistedField_restrict
    (Ω := maximalDomainsUpTo L N K M₁ ϱ Ξ m) hξ hα₁ hδ hΩ hU
    (fun q hq ↦ hUδ q (by rwa [coe_maximalDomainsUpTo_zero] at hq)) hε A
  rwa [coe_maximalDomainsUpTo_zero] at h

end Witness

end LargeField

namespace EventuallyChosenAt

/-- **W2 at the class constant of the order, at the flat background** (contrast with
`EventuallyChosen.not_exists_isAxialContinuationOf_one`, at the class constant `𝔭.ε₀`): far enough
along the order with the class constant, at EVERY level `j`, on every torus `(ℤ/2L^p)⁴`, for
every `N ≥ 1`, every domain sequence `Ω` whose domains `Ω k`, `k ≥ 1`, are empty and every family
`A` of one-step maps, an axial continuation along `twistTube … α₁ (Ω 0)` at spacing `L^{-j}`
through `U = 1` in the class of constant `εᵥ` exists
(`LargeField.isAxialContinuationOf_twistedField_restrict` at `δ = 0`, `36 α₁ < εᵥ`). Where `Ω 0`
contains the four corners of a plaquette, `EventuallyChosen.not_exists_isAxialContinuationOf_one`
says that at the class constant `𝔭.ε₀` none exists, at each fixed level far enough along the
order. The domains of the continuation leaf are not of this kind (the existence there is owed, CMP
102b Proposition 9, extract G.md:175: the minimal configuration "has an extension to an analytic
function of `G^c`-valued small configurations `V'`"). -/
theorem exists_isAxialContinuationOf_one_of_forall_eq_empty :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L] (N p j : ℕ) [NeZero N]
      (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))), (∀ k, 1 ≤ k → Ω k = ∅) →
      ∀ A : (k : ℕ) → LevelField (Fin 4) (Fin N) L 2 (k + 1) → LevelField (Fin 4) (Fin N) L 2 k,
        ∃ F, LargeField.IsAxialContinuationOf εᵥ (levelSpacing L j) Ω 1
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            (Ω 0 : Set (Fin 4 → ZMod (towerSize L 2 p)))) F A :=
  (((radii_lt (fun _ ↦ 36) fun _ ↦ by norm_num).and
    (of_eventuallyChosen EventuallyChosen.domainConstants)).and
      (of_eventuallyChosen EventuallyChosen.basic)).mono fun L 𝔭 εᵥ _ h ↦ by
    intro _ N p j _ Ω hΩ A
    have hL : 1 ≤ L := by have := h.2.1; omega
    have hξ0 : 0 ≤ levelSpacing L j := levelSpacing_nonneg L j
    have hξ1 : levelSpacing L j ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hL))
    have hα₁ : 0 < 𝔭.α₁ := h.1.2.2.1
    have hα₀ : 0 < 𝔭.α₀ := h.1.2.2.2
    have hlt :
        (2 * (Fintype.card (Fin 4) : ℝ) + 1) * (0 + 4 * (levelSpacing L j * 𝔭.α₁)) < εᵥ := by
      rw [Fintype.card_fin]
      have h36 := h.1.1.2
      have hξα : levelSpacing L j * 𝔭.α₁ ≤ 𝔭.α₁ := mul_le_of_le_one_left hα₁.le hξ1
      push_cast
      nlinarith
    refine ⟨_, LargeField.isAxialContinuationOf_twistedField_restrict hξ0 hα₁.le le_rfl hΩ
      (fun _ ↦ one_mem _) (fun q _ ↦ ?_) hlt A⟩
    simp [plaquetteHolonomy, squareHolonomy]

/-- **On the same domains, at the same background, tube and maps, the continuation predicate is
void at the class constant `𝔭.ε₀` and inhabited at the class constant `εᵥ`** (W1 and W2 against
`EventuallyChosen.not_exists_isAxialContinuationOf_one`): at each fixed level `j`, far enough along
the order with the class constant, on every torus `(ℤ/2L^p)⁴`, `N ≥ 2`, every domain sequence `Ω`
with `Ω k = ∅` for `k ≥ 1` and the four corners of a plaquette in `Ω 0`, and every family `A` of
one-step maps, no axial continuation along `twistTube … α₁ (Ω 0)` at spacing `L^{-j}` through
`U = 1` exists in the class of constant `𝔭.ε₀`, and one exists in the class of constant `εᵥ`. -/
theorem not_exists_isAxialContinuationOf_ε₀_and_exists (j : ℕ) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L] (N p : ℕ) [NeZero N], 2 ≤ N →
      ∀ (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p))), (∀ k, 1 ≤ k → Ω k = ∅) →
      ∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
        (∀ x ∈ [q.site, q.site + Pi.single q.dir1 1, q.site + Pi.single q.dir2 1,
          q.site + Pi.single q.dir1 1 + Pi.single q.dir2 1], x ∈ Ω 0) →
      ∀ A : (k : ℕ) → LevelField (Fin 4) (Fin N) L 2 (k + 1) → LevelField (Fin 4) (Fin N) L 2 k,
        (¬ ∃ F, LargeField.IsAxialContinuationOf 𝔭.ε₀ (levelSpacing L j) Ω 1
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            (Ω 0 : Set (Fin 4 → ZMod (towerSize L 2 p)))) F A) ∧
        ∃ F, LargeField.IsAxialContinuationOf εᵥ (levelSpacing L j) Ω 1
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            (Ω 0 : Set (Fin 4 → ZMod (towerSize L 2 p)))) F A :=
  ((of_eventuallyChosen (EventuallyChosen.not_exists_isAxialContinuationOf_one j)).and
    exists_isAxialContinuationOf_one_of_forall_eq_empty).mono fun L 𝔭 εᵥ _ h ↦ by
    intro _ N p _ hN Ω hΩ q hq A
    exact ⟨h.1 N p hN Ω _ A q fun x hx ↦
      ⟨hq x hx, LargeField.layer_eq_zero_of_forall_eq_empty hΩ x⟩, h.2 N p j Ω hΩ A⟩

/-- **Witness of the hypotheses of `not_exists_isAxialContinuationOf_ε₀_and_exists`**: the
sequence with `Ω 0` the whole torus and `Ω k = ∅` for `k ≥ 1`, with the plaquette at the origin
in the directions `0 < 1`. -/
theorem not_exists_isAxialContinuationOf_ε₀_and_exists_univ (j : ℕ) :
    EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ ∀ [NeZero L] (N p : ℕ) [NeZero N], 2 ≤ N →
      ∀ A : (k : ℕ) → LevelField (Fin 4) (Fin N) L 2 (k + 1) → LevelField (Fin 4) (Fin N) L 2 k,
        (¬ ∃ F, LargeField.IsAxialContinuationOf 𝔭.ε₀ (levelSpacing L j)
          (fun k ↦ if k = 0 then Finset.univ else ∅) 1
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            ((Finset.univ : Finset (Fin 4 → ZMod (towerSize L 2 p))) :
              Set (Fin 4 → ZMod (towerSize L 2 p)))) F A) ∧
        ∃ F, LargeField.IsAxialContinuationOf εᵥ (levelSpacing L j)
          (fun k ↦ if k = 0 then Finset.univ else ∅) 1
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            ((Finset.univ : Finset (Fin 4 → ZMod (towerSize L 2 p))) :
              Set (Fin 4 → ZMod (towerSize L 2 p)))) F A :=
  (not_exists_isAxialContinuationOf_ε₀_and_exists j).mono fun L 𝔭 εᵥ _ h ↦ by
    intro _ N p _ hN A
    exact h N p hN (fun k ↦ if k = 0 then Finset.univ else ∅)
      (fun k hk ↦ by simp [show k ≠ 0 by omega]) ⟨0, 0, 1, by decide⟩ (fun x _ ↦ by simp) A

end EventuallyChosenAt

end LatticeGauge
