/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.FoldDominationDiagonal

/-!
# Fold domination transported by the lattice isometries; every diagonal mirror

A lattice isometry `g` of `ℤ^{d+1}` (an affine signed permutation) maps Wilson DLR states to
Wilson DLR states, commutes with the translations up to its linear part, and conjugates the
reflection in `mirror n m` to the reflection in the image mirror `g (mirror n m)`. Hence YM4/LP
Lemma `lp:lem-fold-domination` (`YM4/LP/YM4_LP.tex` L982–990, upstream `58f1e2e`) at one mirror
gives it at every image mirror: pull the state and the observable back by `g`, dominate there, and
push the reflected state forward. With the diagonal mirrors `x_τ − x_σ = m`
(`exists_foldDomination_single_sub_single`) and the sign changes of coordinates this gives every
diagonal normal `±e_i ± e_j`.

* `RandomField.IsReflectionPositive.map`: reflection positivity of an image law under a
  transformation intertwining the reflections (`IsReflectionPositive.conj` without the invariance
  of the law);
* `AffineSignedPerm.mirrorFunctional_smul`: the mirror functional is equivariant;
  `AffineSignedPerm.mul_inl_ofAdd_neg`: the translations are normal;
* `LatticeGauge.toFun_latticeIsometry_inl_neg`, `LatticeGauge.toFun_latticeIsometry_linkShift`:
  the translations are lattice isometries, and `g τ_v = τ_{g v} g` on gauge fields;
* `LatticeGauge.sites_preimage_mirrorHalfLinks_subset`: a link that `g` maps into the closed
  positive half of the image mirror lies in the closed positive half of `mirror n m`;
* `LatticeGauge.map_latticeIsometry_mem_GP_inter`: the `2ℤ^{d+1}`-invariant Wilson DLR states are
  stable under the lattice isometries;
* `LatticeGauge.exists_foldDomination_of_conj`: fold domination at a mirror gives it at every
  image mirror;
* `LatticeGauge.exists_foldDomination_single_add_single`: **`lp:lem-fold-domination` at every
  diagonal mirror**, normal `u e_i + v e_j`, `u, v = ±1`.

The coordinate normals `±e_μ` (site and bond mirrors) are not done here (owed, Divergences
GIBBS-PERIODIC-LP).
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure Potential Matrix AffineSignedPerm
open scoped ComplexConjugate ComplexOrder BoundedContinuousFunction

/-! ### Reflection positivity of an image law -/

namespace RandomField

variable {S E : Type*} [MeasurableSpace E]

/-- **Reflection positivity of an image law**: if `τ` intertwines the reflections
(`θ' ∘ τ = τ ∘ θ`) and pulls the positive half `P'` back into `P`, reflection positivity of `μ` at
`(θ, P)` gives that of `μ.map τ` at `(θ', P')`. (`IsReflectionPositive.conj` is the case of a
`τ`-invariant `μ`.) -/
theorem IsReflectionPositive.map {μ : Measure (S → E)} {θ : (S → E) → S → E}
    {τ : Transformation S E} {P P' : Set S} (h : IsReflectionPositive μ θ P)
    {θ' : (S → E) → S → E} (hθ'm : Measurable θ') (hθ' : ∀ F, θ' (τ.toFun F) = τ.toFun (θ F))
    (hP : τ.sites ⁻¹' P' ⊆ P) : IsReflectionPositive (μ.map τ.toFun) θ' P' := by
  intro Λ' hΛ' G hG hb
  have hGτ := τ.measurable_comp_cylinderEvents hG
  rw [Transformation.sites_preimage_coe] at hGτ
  have hsub : ((Λ'.map τ.sites.symm.toEmbedding : Finset S) : Set S) ⊆ P := by
    rw [← Transformation.sites_preimage_coe]
    exact (Set.preimage_mono hΛ').trans hP
  obtain ⟨C, hC⟩ := hb
  have hpos := h _ hsub (G ∘ τ.toFun) hGτ ⟨C, fun F ↦ hC _⟩
  have hGm : Measurable G := hG.mono cylinderEvents_le_pi le_rfl
  have hmeas : AEStronglyMeasurable (fun F ↦ conj (G (θ' F)) * G F) (μ.map τ.toFun) :=
    ((Complex.continuous_conj.measurable.comp (hGm.comp hθ'm)).mul hGm).aestronglyMeasurable
  rw [integral_map τ.measurable_toFun.aemeasurable hmeas]
  simpa only [Function.comp_apply, hθ'] using hpos

end RandomField

/-! ### The mirror functional is equivariant -/

namespace AffineSignedPerm

variable {ι : Type*} [Fintype ι]

/-- **The mirror functional is equivariant**: the functional of the image mirror
`g (mirror n m)` (`smul_mirror`) at `g x` is the functional of `mirror n m` at `x`, so `x` is on
the closed positive side of `mirror n m` iff `g x` is on that of the image mirror. -/
theorem mirrorFunctional_smul (g : AffineSignedPerm ι) (n : ι → ℤ) (m : ℤ) (x : ι → ℝ) :
    mirrorFunctional (g.right • n) (m + 2 / (n ⬝ᵥ n) * ((g.right • n) ⬝ᵥ translationPart g))
      (g • x) = mirrorFunctional n m x := by
  unfold mirrorFunctional
  rw [SignedPerm.dotProduct_smul_smul, intCast_smul_dotProduct_smul]
  push_cast
  ring

omit [Fintype ι] in
/-- **The translations are normal**: `g τ_{-v} = τ_{-g v} g`, `g v` the image of `v` under the
linear part of `g`. -/
theorem mul_inl_ofAdd_neg (g : AffineSignedPerm ι) (v : ι → ℤ) :
    g * SemidirectProduct.inl (Multiplicative.ofAdd (-v)) =
      SemidirectProduct.inl (Multiplicative.ofAdd (-(g.right • v))) * g := by
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply,
      SignedPerm.toMulAutMultiplicative_apply, toAdd_ofAdd, smul_neg]
    exact mul_comm _ _
  · simp

end AffineSignedPerm

namespace LatticeGauge

/-! ### Translations and half spaces under the lattice isometries -/

section Isometry

variable {d : ℕ} {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]

/-- **A translation is a lattice isometry**: `linkShift v`, `(τ_v U)(x, μ) = U(x + v, μ)`, is the
action of the translation `x ↦ x − v`. -/
theorem toFun_latticeIsometry_inl_neg (v : Fin d → ℤ) :
    (latticeIsometry (R := ℤ) (G := G)
      (SemidirectProduct.inl (Multiplicative.ofAdd (-v)) : AffineSignedPerm (Fin d))).toFun =
      linkShift v := by
  funext ω l
  obtain ⟨x, μ⟩ := l
  set g : AffineSignedPerm (Fin d) := SemidirectProduct.inl (Multiplicative.ofAdd (-v)) with hg
  have hl : linkMap (fun i ↦ (Pi.single i 1 : Fin d → ℤ)) (MulAction.toPerm g) g.right.right
      (fun i ↦ g.right.left (g.right.right i)) ⟨x + v, μ⟩ = ⟨x, μ⟩ := by
    have hσ : g.right.right μ = μ := by simp [hg]
    have hs : g.right.left μ = 1 := by simp [hg]
    have hx : g • (x + v) = x := by
      rw [hg, AffineSignedPerm.inl_smul, toAdd_ofAdd]
      funext i
      simp
    rw [linkMap_apply]
    simp [edgeLink, hx, hσ, hs]
  have h := cubicalTransformation_toFun_linkMap (G := G) (fun i ↦ (Pi.single i 1 : Fin d → ℤ))
    (MulAction.toPerm g) g.right.right (fun i ↦ g.right.left (g.right.right i)) ω ⟨x + v, μ⟩
  rw [hl] at h
  rw [latticeIsometry_apply, h]
  simp [hg, linkShift]

/-- **A lattice isometry intertwines the translations**: `g τ_v = τ_{g v} g` on gauge fields, `g v`
the image of `v` under the linear part of `g`. -/
theorem toFun_latticeIsometry_linkShift (g : AffineSignedPerm (Fin d)) (v : Fin d → ℤ)
    (ω : LatticeLink (Fin d → ℤ) (Fin d) → G) :
    (latticeIsometry (R := ℤ) (G := G) g).toFun (linkShift v ω) =
      linkShift (g.right • v) ((latticeIsometry (R := ℤ) (G := G) g).toFun ω) := by
  have h := congrArg (fun x ↦ (latticeIsometry (R := ℤ) (G := G) x).toFun ω)
    (mul_inl_ofAdd_neg g v)
  simpa only [map_mul, Transformation.mul_def, Transformation.comp_toFun,
    toFun_latticeIsometry_inl_neg] using h

omit [Group G] [MeasurableSpace G] [MeasurableInv G] in
/-- The signed permutations preserve the periods `pℤᵈ` of a cube. -/
theorem smul_mem_piPeriods (r : SignedPerm (Fin d)) {p : ℤ} {v : Fin d → ℤ}
    (hv : v ∈ piPeriods fun _ : Fin d ↦ p) : r • v ∈ piPeriods fun _ : Fin d ↦ p :=
  mem_piPeriods.2 fun i ↦ by
    rw [SignedPerm.smul_apply, Units.smul_def]
    exact AddSubgroup.zsmul_mem _ (mem_piPeriods.1 hv _) _

/-- **A lattice isometry pulls the closed positive half of the image mirror back into that of the
mirror**: the endpoints of the image of a link are the images of its endpoints, and the mirror
functional is equivariant (`AffineSignedPerm.mirrorFunctional_smul`). -/
theorem sites_preimage_mirrorHalfLinks_subset (g : AffineSignedPerm (Fin d)) (n : Fin d → ℤ)
    (m : ℤ) :
    (latticeIsometry (R := ℤ) (G := G) g).sites ⁻¹'
        mirrorHalfLinks (g.right • n) (m + 2 / (n ⬝ᵥ n) * ((g.right • n) ⬝ᵥ translationPart g)) ⊆
      mirrorHalfLinks n m := by
  rintro ⟨x, μ⟩ hl
  have hadd := smul_add_single g x μ
  have hsites : (latticeIsometry (R := ℤ) (G := G) g).sites ⟨x, μ⟩ =
      edgeLink (fun i ↦ Pi.single i 1) (g • x) (g.right.right μ)
        (g.right.left (g.right.right μ)) := rfl
  have hφ : ∀ y : Fin d → ℤ, mirrorFunctional (g.right • n)
      (m + 2 / (n ⬝ᵥ n) * ((g.right • n) ⬝ᵥ translationPart g)) (fun i ↦ ((g • y) i : ℝ)) =
      mirrorFunctional n m (fun i ↦ (y i : ℝ)) := fun y ↦ by
    rw [← smul_intCast, mirrorFunctional_smul]
  rw [Set.mem_preimage, hsites] at hl
  simp only [mirrorHalfLinks, Set.mem_ofPred_eq] at hl ⊢
  obtain ⟨h1, h2⟩ := hl
  rcases Int.units_eq_one_or (g.right.left (g.right.right μ)) with hs | hs
  · simp only [edgeLink, hs, ite_true] at h1 h2
    rw [hs, Units.val_one, one_smul] at hadd
    refine ⟨?_, ?_⟩
    · rw [← hφ x]
      exact h1
    · rw [← hφ (x + Pi.single μ 1), hadd]
      exact h2
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [edgeLink, hs, hne, ite_false, sub_add_cancel] at h1 h2
    rw [hs, Units.val_neg, Units.val_one, neg_one_smul, ← sub_eq_add_neg] at hadd
    refine ⟨?_, ?_⟩
    · rw [← hφ x]
      exact h2
    · rw [← hφ (x + Pi.single μ 1), hadd]
      exact h1

end Isometry

/-! ### The periodic Wilson DLR states under the lattice isometries -/

section States

variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- **The `2ℤ^{d+1}`-invariant Wilson DLR states are stable under the lattice isometries**: the
image of such a state under `g` is a Wilson DLR state (`map_mem_GP_latticeIsometry`), invariant
under `τ_v = g τ_{g⁻¹ v} g⁻¹` (`toFun_latticeIsometry_linkShift`, `g⁻¹ v ∈ 2ℤ^{d+1}`). -/
theorem map_latticeIsometry_mem_GP_inter (ρ : G →ₜ* unitaryGroup κ ℂ) (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsInvInvariant] (β : ℝ) (g : AffineSignedPerm (Fin (d + 1)))
    {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
      {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
        ∀ v : piPeriods fun _ : Fin (d + 1) ↦ (2 : ℤ),
          MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
            (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ}) :
    μ.map (latticeIsometry (R := ℤ) (G := G) g).toFun ∈
      GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
      {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
        ∀ v : piPeriods fun _ : Fin (d + 1) ↦ (2 : ℤ),
          MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
            (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ} := by
  refine ⟨map_mem_GP_latticeIsometry ρ ν β hμ.1 g, fun v ↦ ?_⟩
  rw [ProbabilityMeasure.toMeasure_map]
  refine ((latticeIsometry (R := ℤ) (G := G) g).measurable_toFun.measurePreserving _).of_semiconj
    (hμ.2 ⟨g.right⁻¹ • (v : Fin (d + 1) → ℤ), smul_mem_piPeriods _ v.2⟩)
    (fun ω ↦ ?_) (measurable_linkShift _)
  rw [toFun_latticeIsometry_linkShift, smul_inv_smul]

end States

/-! ### Fold domination at the image mirrors -/

section FoldDomination

variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace.PseudoMetrizableSpace G]
  [PolishSpace G] {κ : Type} [Fintype κ] [DecidableEq κ]

omit [CompactSpace G] [T2Space G] [TopologicalSpace.PseudoMetrizableSpace G] in
/-- **Fold domination at a mirror gives it at every image mirror** (YM4/LP Lemma
`lp:lem-fold-domination`, L982–990, transported by a lattice isometry): if for every bounded local
`A` and every `2ℤ^{d+1}`-invariant Wilson DLR state `μ` there is a `2ℤ^{d+1}`-invariant Wilson DLR
state, invariant and reflection positive at `mirror n₀ m₀`, dominating `μ(A)`, then the same holds
at the image mirror `g (mirror n₀ m₀) = mirror n m` (`smul_mirror`). Proof: dominate `A ∘ g` under
`g⁻¹ μ` at `mirror n₀ m₀` and push the state forward by `g`, which conjugates the reflections
(`mul_mirrorReflection_mul_inv`) and pulls the positive half of `mirror n m` back into that of
`mirror n₀ m₀` (`sites_preimage_mirrorHalfLinks_subset`). Any Polish topological group `G`. -/
theorem exists_foldDomination_of_conj (ρ : G →ₜ* unitaryGroup κ ℂ) (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsInvInvariant] (β : ℝ) (g : AffineSignedPerm (Fin (d + 1)))
    {n₀ : Fin (d + 1) → ℤ} (hn₀ : n₀ ⬝ᵥ n₀ ∣ 2) (m₀ : ℤ)
    (h₀ : ∀ A : (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) → ℝ,
      (∃ Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))),
        Measurable[cylinderEvents (Λ : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))] A) →
      (∃ C, ∀ F, |A F| ≤ C) →
      ∀ μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G),
      μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
          (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
        {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
          ∀ v : piPeriods fun _ : Fin (d + 1) ↦ (2 : ℤ),
            MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
              (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ} →
      ∃ ρ' ∈ GP (gibbsSpecificationOfAbsolutelySummable
          (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
        {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
          ∀ v : piPeriods fun _ : Fin (d + 1) ↦ (2 : ℤ),
            MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
              (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ},
        MeasurePreserving (latticeIsometry (R := ℤ) (G := G) (mirrorReflection n₀ hn₀ m₀)).toFun
          (ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) ρ' ∧
        (∀ Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))),
          (Λ : Set _) ⊆ mirrorHalfLinks n₀ m₀ →
          ∀ f : (Λ → G) →ᵇ ℂ, 0 ≤ ∫ F, conj (f (Λ.restrict ((latticeIsometry (R := ℤ) (G := G)
            (mirrorReflection n₀ hn₀ m₀)).toFun F))) * f (Λ.restrict F)
            ∂(ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))) ∧
        ∫ F, A F ∂(μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) ≤
          ∫ F, A F ∂(ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)))
    {n : Fin (d + 1) → ℤ} (hn : n ⬝ᵥ n ∣ 2) {m : ℤ} (hgn : g.right • n₀ = n)
    (hm : m₀ + 2 / (n₀ ⬝ᵥ n₀) * (n ⬝ᵥ translationPart g) = m)
    (A : (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) → ℝ)
    (hA : ∃ Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))),
      Measurable[cylinderEvents (Λ : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))] A)
    (hAb : ∃ C, ∀ F, |A F| ≤ C)
    (μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
      {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
        ∀ v : piPeriods fun _ : Fin (d + 1) ↦ (2 : ℤ),
          MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
            (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ}) :
    ∃ ρ' ∈ GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
      {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
        ∀ v : piPeriods fun _ : Fin (d + 1) ↦ (2 : ℤ),
          MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
            (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ},
      MeasurePreserving (latticeIsometry (R := ℤ) (G := G) (mirrorReflection n hn m)).toFun
        (ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) ρ' ∧
      (∀ Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))),
        (Λ : Set _) ⊆ mirrorHalfLinks n m →
        ∀ f : (Λ → G) →ᵇ ℂ, 0 ≤ ∫ F, conj (f (Λ.restrict ((latticeIsometry (R := ℤ) (G := G)
          (mirrorReflection n hn m)).toFun F))) * f (Λ.restrict F)
          ∂(ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))) ∧
      ∫ F, A F ∂(μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) ≤
        ∫ F, A F ∂(ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) := by
  subst hgn
  subst hm
  set T := latticeIsometry (R := ℤ) (G := G) g with hTdef
  set Ti := latticeIsometry (R := ℤ) (G := G) g⁻¹ with hTidef
  have hTTi : ∀ ω, T.toFun (Ti.toFun ω) = ω := fun ω ↦ by
    rw [hTdef, hTidef, ← Transformation.comp_toFun, ← Transformation.mul_def, ← map_mul,
      mul_inv_cancel, map_one, Transformation.one_def, Transformation.id_toFun]
  obtain ⟨Λ, hΛ⟩ := hA
  obtain ⟨C, hC⟩ := hAb
  have hAm : Measurable A := hΛ.mono cylinderEvents_le_pi le_rfl
  have hA₀ : Measurable[cylinderEvents ((Λ.map T.sites.symm.toEmbedding : Finset _) :
      Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))] (A ∘ T.toFun) := by
    have h := T.measurable_comp_cylinderEvents hΛ
    rwa [Transformation.sites_preimage_coe] at h
  obtain ⟨ρ₀, hρ₀S, hρ₀θ, hρ₀RP, hρ₀A⟩ := h₀ (A ∘ T.toFun) ⟨_, hA₀⟩ ⟨C, fun F ↦ hC _⟩
    (μ.map Ti.toFun) (map_latticeIsometry_mem_GP_inter ρ ν β g⁻¹ hμ)
  have hθm := (latticeIsometry (R := ℤ) (G := G) (mirrorReflection (g.right • n₀) hn
    (m₀ + 2 / (n₀ ⬝ᵥ n₀) * ((g.right • n₀) ⬝ᵥ translationPart g)))).measurable_toFun
  have hθT : ∀ F, (latticeIsometry (R := ℤ) (G := G) (mirrorReflection (g.right • n₀) hn
      (m₀ + 2 / (n₀ ⬝ᵥ n₀) * ((g.right • n₀) ⬝ᵥ translationPart g)))).toFun (T.toFun F) =
      T.toFun ((latticeIsometry (R := ℤ) (G := G) (mirrorReflection n₀ hn₀ m₀)).toFun F) := by
    intro F
    have h := congrArg (fun x ↦ (latticeIsometry (R := ℤ) (G := G) x).toFun F)
      (inv_mul_cancel_right (g * mirrorReflection n₀ hn₀ m₀) g)
    rw [mul_mirrorReflection_mul_inv] at h
    simpa only [map_mul, Transformation.mul_def, Transformation.comp_toFun] using h
  refine ⟨ρ₀.map T.toFun, map_latticeIsometry_mem_GP_inter ρ ν β g hρ₀S, ?_, ?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map]
    exact (T.measurable_toFun.measurePreserving _).of_semiconj hρ₀θ (fun F ↦ (hθT F).symm) hθm
  · intro Λ' hΛ' f
    have hRP₀ : RandomField.IsReflectionPositive
        (ρ₀ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))
        (latticeIsometry (R := ℤ) (G := G) (mirrorReflection n₀ hn₀ m₀)).toFun
        (mirrorHalfLinks n₀ m₀) := fun Λ hΛ ↦
      RandomField.isReflectionPositiveOn_of_boundedContinuous hρ₀θ (hρ₀RP Λ hΛ)
    have hRP := hRP₀.map (τ := T) hθm hθT
      (sites_preimage_mirrorHalfLinks_subset g n₀ m₀)
    rw [ProbabilityMeasure.toMeasure_map]
    refine hRP Λ' hΛ' (fun F ↦ f (Λ'.restrict F)) ?_ ⟨‖f‖, fun F ↦ f.norm_coe_le_norm _⟩
    refine (f.continuous.measurable.comp
      (Finset.measurable_restrict Λ')).cylinderEvents_of_dependsOn fun F F' hFF' ↦ ?_
    simp only [Function.comp_apply]
    congr 1
    funext l
    exact hFF' l l.2
  · rw [ProbabilityMeasure.toMeasure_map]
    have hμeq : ((μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)).map
        Ti.toFun).map T.toFun = μ := by
      rw [Measure.map_map T.measurable_toFun Ti.measurable_toFun,
        show T.toFun ∘ Ti.toFun = id from funext hTTi, Measure.map_id]
    calc ∫ F, A F ∂(μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))
        = ∫ F, A F ∂(((μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)).map
            Ti.toFun).map T.toFun) := by rw [hμeq]
      _ = ∫ F, (A ∘ T.toFun) F ∂((μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) →
            G)).map Ti.toFun) :=
          integral_map T.measurable_toFun.aemeasurable hAm.aestronglyMeasurable
      _ ≤ ∫ F, (A ∘ T.toFun) F ∂(ρ₀ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) :=
          hρ₀A
      _ = ∫ F, A F ∂((ρ₀ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)).map
            T.toFun) :=
          (integral_map T.measurable_toFun.aemeasurable hAm.aestronglyMeasurable).symm

/-- The sign change `x ↦ (u x_i, −v x_j, x_k)` maps `e_i − e_j` to `u e_i + v e_j`. -/
theorem inl_smul_single_sub_single {i j : Fin (d + 1)} (hij : i ≠ j) (u v : ℤˣ) :
    (SemidirectProduct.inl (fun k ↦ if k = i then u else if k = j then -v else 1) :
        SignedPerm (Fin (d + 1))) • (Pi.single i 1 - Pi.single j 1 : Fin (d + 1) → ℤ) =
      Pi.single i (u : ℤ) + Pi.single j (v : ℤ) := by
  rw [SignedPerm.inl_smul]
  funext k
  rcases eq_or_ne k i with rfl | hki
  · simp [hij, Units.smul_def]
  rcases eq_or_ne k j with rfl | hkj
  · simp [hki, Units.smul_def]
  · simp [hki, hkj]

/-- **YM4/LP Lemma `lp:lem-fold-domination` at every diagonal mirror** (`YM4/LP/YM4_LP.tex`
L982–990; the diagonal mirrors `x_i ± x_j ∈ ℤ`, L1118–1120): for `β > 0`, a compact metrizable
group `G` with a faithful continuous unitary representation `ρ` and its Haar probability, the
normal `n = u e_i + v e_j` (`i ≠ j`, `u, v = ±1`) and every height `m`, every bounded real Borel
function `A` of finitely many bonds of `ℤ^{d+1}` and every Wilson DLR state `μ` invariant under
`P = 2ℤ^{d+1}`: there is a Wilson DLR state `ρ'` invariant under `P` with `μ(A) ≤ ρ'(A)`,
invariant under the reflection `θ` in `mirror n m` and reflection positive at `θ` on the
continuous local functions of the bonds of the closed positive half. Proof: the sign change
`x ↦ (u x_i, −v x_j, x_k)` maps the mirror `x_i − x_j = m` (`exists_foldDomination_single_sub_
single`) onto `mirror n m` (`inl_smul_single_sub_single`), and fold domination is transported
(`exists_foldDomination_of_conj`). -/
theorem exists_foldDomination_single_add_single (ρ : G →ₜ* unitaryGroup κ ℂ)
    (hρ : Function.Injective ρ) (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    {β : ℝ} (hβ : 0 < β) {i j : Fin (d + 1)} (hij : i ≠ j) (u v : ℤˣ)
    {n : Fin (d + 1) → ℤ} (hnuv : n = Pi.single i (u : ℤ) + Pi.single j (v : ℤ))
    (hn : n ⬝ᵥ n ∣ 2) (m : ℤ)
    (A : (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) → ℝ)
    (hA : ∃ Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))),
      Measurable[cylinderEvents (Λ : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))] A)
    (hAb : ∃ C, ∀ F, |A F| ≤ C)
    (μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
      {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
        ∀ v : piPeriods fun _ : Fin (d + 1) ↦ (2 : ℤ),
          MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
            (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ}) :
    ∃ ρ' ∈ GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
      {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
        ∀ v : piPeriods fun _ : Fin (d + 1) ↦ (2 : ℤ),
          MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
            (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ},
      MeasurePreserving (latticeIsometry (R := ℤ) (G := G)
          (mirrorReflection n hn m)).toFun
        (ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) ρ' ∧
      (∀ Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))),
        (Λ : Set _) ⊆ mirrorHalfLinks n m →
        ∀ g : (Λ → G) →ᵇ ℂ, 0 ≤ ∫ F, conj (g (Λ.restrict ((latticeIsometry (R := ℤ) (G := G)
          (mirrorReflection n hn m)).toFun F))) *
            g (Λ.restrict F)
          ∂(ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))) ∧
      ∫ F, A F ∂(μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) ≤
        ∫ F, A F ∂(ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) := by
  have hn₀ : (Pi.single i 1 - Pi.single j 1 : Fin (d + 1) → ℤ) ⬝ᵥ
      (Pi.single i 1 - Pi.single j 1) ∣ 2 := by
    have h := dotProduct_single_add_single_self hij 1 (-1)
    simp only [Units.val_one, Units.val_neg, Pi.single_neg, ← sub_eq_add_neg] at h
    exact dvd_of_eq h
  refine exists_foldDomination_of_conj ρ ν β
    (SemidirectProduct.inr (SemidirectProduct.inl fun k ↦ if k = i then u else
      if k = j then -v else 1)) hn₀ m (fun A' hA' hAb' μ' hμ' ↦
        exists_foldDomination_single_sub_single ρ hρ ν hβ hij hn₀ m A' hA' hAb' μ' hμ')
    hn ((inl_smul_single_sub_single hij u v).trans hnuv.symm) ?_ A hA hAb μ hμ
  simp

end FoldDomination

end LatticeGauge
