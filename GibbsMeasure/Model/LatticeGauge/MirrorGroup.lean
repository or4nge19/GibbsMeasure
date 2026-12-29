/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.PeriodicWilsonMirror
public import GibbsMeasure.Specification.RandomField.ProductReflection
public import GibbsMeasure.Potential.ZeroCoupling

/-!
# The lattice mirrors: half spaces, no glide, the generated symmetries, and `β = 0`

On `ℤ^ι` the mirror `mirror n m` (`n ⬝ᵥ n ∣ 2`: every coordinate site plane, coordinate bond plane
and diagonal plane, `AffineSignedPerm.mirrors`) has the reflection
`θ = AffineSignedPerm.mirrorReflection n hn m`, acting on the link fields by `latticeIsometry θ`.

* `mirrorHalfLinks n m`: the links of the **closed positive half**, both endpoints with
  `mirrorFunctional n m ≥ 0` (a link crossing a bond mirror lies in neither half, a link in a site
  mirror in both); the closed negative half is `mirrorHalfLinks (-n) (-m)`
  (`mem_mirrorHalfLinks_neg_iff`), with the same reflection
  (`AffineSignedPerm.mirrorReflection_neg`).
* `latticeIsometry_mirrorReflection_noGlide`: **no glide** on `ℤ^ι` — a link of the closed
  positive half whose image is again in the closed positive half is fixed, with the identity
  spin (both endpoints lie on the mirror).
* `measurePreserving_latticeIsometry_of_mirrorReflection`: **the mirror reflections generate the
  lattice symmetries** (YM4/LP `lp:thm-all-mirrors`, proof L1168–1173): a law invariant under the
  reflection in every mirror is invariant under every affine signed permutation, every
  translation and every signed coordinate permutation (`AffineSignedPerm.closure_mirrorReflection`).
* `wilsonGibbs_zero_mirror`: **the `β = 0` clause of `lp:thm-all-mirrors`** (L1130–1141): every
  Wilson DLR state at `β = 0` is the product of the prior (`Potential.mem_GP_zero_iff`); for a prior
  invariant under inversion (the Haar probability) it is invariant under every lattice isometry,
  and invariant and reflection positive at every mirror on the bounded Borel observables of the
  finite parts of either closed half (`RandomField.isReflectionPositive_infinitePi`).

`YM4/LP/YM4_LP.tex` upstream `58f1e2e`. The lgt spec copies `YM4Continuum.mirrorHalfLinks`,
`YM4Continuum.mirrorFunctional_mirrorReflection_smul` and
`YM4Continuum.latticeIsometry_mirrorReflection_sites_eq_self` (at `ℤ⁴`) are instances of the
declarations here.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure Potential Matrix AffineSignedPerm
open scoped ComplexConjugate ComplexOrder BoundedContinuousFunction

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G] [MeasurableSpace G]
  [MeasurableInv G]

/-! ### Half spaces and no glide -/

/-- **The mirror functional changes sign under the reflection**: `φ(θ x) = −φ(x)`. -/
theorem mirrorFunctional_mirrorReflection_smul {n : ι → ℤ} (hn : n ⬝ᵥ n ∣ 2) (m : ℤ)
    (x : ι → ℝ) :
    mirrorFunctional n m (mirrorReflection n hn m • x) = -mirrorFunctional n m x := by
  have hc := intCast_two_div_mul_dotProduct_self hn
  rw [mirrorReflection_smul_eq]
  simp only [mirrorFunctional, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linear_combination (-(((2 / (n ⬝ᵥ n) : ℤ) : ℝ) * ((fun i ↦ (n i : ℝ)) ⬝ᵥ x) - m)) * hc

omit [DecidableEq ι] in
/-- A point of `ℤ^ι` on the closed positive side whose reflection is on the closed positive side
lies on the mirror. -/
theorem mirrorFunctional_eq_zero_of_nonneg {n : ι → ℤ} [DecidableEq ι] (hn : n ⬝ᵥ n ∣ 2)
    {m : ℤ} {z : ι → ℤ} (h0 : 0 ≤ mirrorFunctional n m (fun i ↦ (z i : ℝ)))
    (h1 : 0 ≤ mirrorFunctional n m (fun i ↦ ((mirrorReflection n hn m • z) i : ℝ))) :
    mirrorReflection n hn m • z = z := by
  have hφ : mirrorFunctional n m (fun i ↦ ((mirrorReflection n hn m • z) i : ℝ)) =
      -mirrorFunctional n m (fun i ↦ (z i : ℝ)) := by
    rw [← smul_intCast, mirrorFunctional_mirrorReflection_smul]
  have hz : mirrorFunctional n m (fun i ↦ (z i : ℝ)) = 0 := by linarith
  have := mirrorReflection_smul_of_mem hn (mem_mirror_iff_mirrorFunctional.2 hz)
  rw [smul_intCast] at this
  funext i
  exact_mod_cast congrFun this i

/-- **The links of `ℤ^ι` in the closed positive half of `mirror n m`**: both endpoints `x`,
`x + e_μ` of the link `⟨x, μ⟩` have `mirrorFunctional n m ≥ 0`. -/
def mirrorHalfLinks (n : ι → ℤ) (m : ℤ) : Set (LatticeLink (ι → ℤ) ι) :=
  {l | 0 ≤ mirrorFunctional n m (fun i ↦ (l.site i : ℝ)) ∧
    0 ≤ mirrorFunctional n m (fun i ↦ ((l.site + Pi.single l.dir (1 : ℤ) : ι → ℤ) i : ℝ))}

omit [DecidableEq ι] in
/-- **The closed negative half** of `mirror n m` is the closed positive half of `mirror (-n) (-m)`,
whose reflection is the same (`AffineSignedPerm.mirrorReflection_neg`). -/
theorem mem_mirrorHalfLinks_neg_iff [DecidableEq ι] (n : ι → ℤ) (m : ℤ)
    (l : LatticeLink (ι → ℤ) ι) :
    l ∈ mirrorHalfLinks (-n) (-m) ↔ mirrorFunctional n m (fun i ↦ (l.site i : ℝ)) ≤ 0 ∧
      mirrorFunctional n m (fun i ↦ ((l.site + Pi.single l.dir (1 : ℤ) : ι → ℤ) i : ℝ)) ≤ 0 := by
  simp only [mirrorHalfLinks, Set.mem_ofPred_eq, mirrorFunctional_neg, neg_nonneg]

/-- **Witness**: the link `⟨0, μ⟩` lies in the closed positive half of the site mirror `x_μ = 0`. -/
theorem mem_mirrorHalfLinks_single (μ : ι) :
    (⟨0, μ⟩ : LatticeLink (ι → ℤ) ι) ∈ mirrorHalfLinks (Pi.single μ 1) 0 := by
  simp [mirrorHalfLinks, mirrorFunctional, dotProduct, Pi.single_apply]

/-- **No glide on `ℤ^ι`**: a link of the closed positive half of a mirror whose image under the
reflection is again in the closed positive half is fixed by it, with the identity spin. Both
endpoints then lie on the mirror (`φ ≥ 0` and `φ ∘ θ = −φ ≥ 0`), which the reflection fixes
pointwise, so the link is not reversed. -/
theorem latticeIsometry_mirrorReflection_noGlide {n : ι → ℤ} (hn : n ⬝ᵥ n ∣ 2) {m : ℤ}
    {l : LatticeLink (ι → ℤ) ι} (hl : l ∈ mirrorHalfLinks n m)
    (hl' : (latticeIsometry (R := ℤ) (G := G) (mirrorReflection n hn m)).sites l ∈
      mirrorHalfLinks n m) :
    (latticeIsometry (R := ℤ) (G := G) (mirrorReflection n hn m)).sites l = l ∧
      ∀ g, (latticeIsometry (R := ℤ) (G := G) (mirrorReflection n hn m)).spin l g = g := by
  set θ := mirrorReflection n hn m with hθ
  obtain ⟨x, μ⟩ := l
  have hadd := smul_add_single θ x μ
  set σμ := θ.right.right μ with hσμ
  set s := θ.right.left σμ with hs
  have hsites : (latticeIsometry (R := ℤ) (G := G) θ).sites ⟨x, μ⟩ =
      edgeLink (fun i ↦ Pi.single i 1) (θ • x) σμ s := rfl
  have hspin : ∀ g, (latticeIsometry (R := ℤ) (G := G) θ).spin ⟨x, μ⟩ g =
      (if θ.right.left (θ.right.right (θ.right.right.symm μ)) = 1 then MeasurableEquiv.refl G
        else MeasurableEquiv.inv G) g := fun _ ↦ rfl
  rw [hsites] at hl' ⊢
  obtain ⟨hx, hy⟩ := hl
  rcases Int.units_eq_one_or s with hs1 | hs1
  · simp only [edgeLink, hs1, ↓reduceIte, mirrorHalfLinks, Set.mem_ofPred_eq] at hl' ⊢
    rw [hs1, Units.val_one, one_smul] at hadd
    have hx' := mirrorFunctional_eq_zero_of_nonneg hn hx hl'.1
    have hy' := mirrorFunctional_eq_zero_of_nonneg hn hy (by rw [hadd]; exact hl'.2)
    have h1 : (Pi.single μ (1 : ℤ) : ι → ℤ) = Pi.single σμ 1 := by
      have h := hy'.symm.trans hadd
      rw [hx'] at h
      exact add_left_cancel h
    have hμ : σμ = μ := by
      by_contra hne
      have h := congrFun h1 μ
      simp [Ne.symm hne] at h
    refine ⟨by rw [hx', hμ], fun g ↦ ?_⟩
    have hsymm : θ.right.right.symm μ = μ := by
      rw [Equiv.symm_apply_eq]
      exact hμ.symm
    rw [hspin, hsymm, ← hσμ, ← hs, hs1]
    rfl
  · have hs1' : s ≠ 1 := by rw [hs1]; decide
    simp only [edgeLink, hs1', ↓reduceIte, mirrorHalfLinks, Set.mem_ofPred_eq] at hl'
    rw [hs1, Units.val_neg, Units.val_one, neg_smul, one_smul, ← sub_eq_add_neg] at hadd
    have h2 := hl'.2
    rw [sub_add_cancel] at h2
    have hx' := mirrorFunctional_eq_zero_of_nonneg hn hx h2
    have hy' := mirrorFunctional_eq_zero_of_nonneg hn hy (by rw [hadd]; exact hl'.1)
    have h1 : (Pi.single μ (1 : ℤ) : ι → ℤ) = -Pi.single σμ 1 := by
      have h := hy'.symm.trans hadd
      rw [hx', sub_eq_add_neg] at h
      exact add_left_cancel h
    have h := congrFun h1 μ
    by_cases hne : μ = σμ
    · simp [hne] at h
    · simp [hne] at h

/-- The reflection in a mirror is an involution on the links: `θ.sites⁻¹ = θ.sites`. -/
theorem latticeIsometry_mirrorReflection_sites_symm {n : ι → ℤ} (hn : n ⬝ᵥ n ∣ 2) (m : ℤ) :
    (latticeIsometry (R := ℤ) (G := G) (mirrorReflection n hn m)).sites.symm =
      (latticeIsometry (R := ℤ) (G := G) (mirrorReflection n hn m)).sites := by
  have hinv : (mirrorReflection n hn m)⁻¹ = mirrorReflection n hn m :=
    inv_eq_of_mul_eq_one_right (mirrorReflection_mul_self hn m)
  have h := congrArg Transformation.sites
    (map_inv (latticeIsometry (R := ℤ) (G := G)) (mirrorReflection n hn m))
  rw [hinv] at h
  exact h.symm

/-! ### The symmetries generated by the mirrors -/

/-- **The mirror reflections generate the lattice symmetries** (YM4/LP `lp:thm-all-mirrors`,
L1168–1173): a law of the link field invariant under the reflection in every mirror of `ℤ^ι` is
invariant under every affine signed permutation, in particular under every translation and every
signed permutation of the coordinates. -/
theorem measurePreserving_latticeIsometry_of_mirrorReflection
    {μ : Measure (LatticeLink (ι → ℤ) ι → G)}
    (h : ∀ (n : ι → ℤ) (hn : n ⬝ᵥ n ∣ 2) (m : ℤ),
      MeasurePreserving (latticeIsometry (R := ℤ) (G := G) (mirrorReflection n hn m)).toFun μ μ)
    (g : AffineSignedPerm ι) :
    MeasurePreserving (latticeIsometry (R := ℤ) (G := G) g).toFun μ μ := by
  have hg : g ∈ Subgroup.closure
      {g : AffineSignedPerm ι | ∃ n hn m, mirrorReflection n hn m = g} := by
    rw [closure_mirrorReflection]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨n, hn, m, rfl⟩ := hg
    exact h n hn m
  | one =>
    have e : (latticeIsometry (R := ℤ) (G := G) (1 : AffineSignedPerm ι)).toFun = id := by
      rw [map_one]
      funext ω
      exact Transformation.id_toFun ω
    rw [e]
    exact MeasurePreserving.id μ
  | mul g g' _ _ hg hg' =>
    have e : (latticeIsometry (R := ℤ) (G := G) (g * g')).toFun =
        (latticeIsometry (R := ℤ) (G := G) g).toFun ∘
          (latticeIsometry (R := ℤ) (G := G) g').toFun := by
      rw [map_mul]
      funext ω
      exact Transformation.comp_toFun _ _ ω
    rw [e]
    exact hg.comp hg'
  | inv g _ hg =>
    rw [map_inv]
    exact MeasurePreserving.symm (latticeIsometry (R := ℤ) (G := G) g).toMeasurableEquiv hg

/-! ### The `β = 0` clause -/

/-- **Reflection positivity of the product prior at every mirror** (YM4/LP L1133–1141): for a
probability prior invariant under inversion, `ν^{links}` is reflection positive at every mirror
of `ℤ^ι` on the bounded Borel observables of the finite parts of the closed positive half. -/
theorem isReflectionPositive_infinitePi_mirrorReflection (ν : Measure G) [IsProbabilityMeasure ν]
    [ν.IsInvInvariant] {n : ι → ℤ} (hn : n ⬝ᵥ n ∣ 2) (m : ℤ) :
    RandomField.IsReflectionPositive (Measure.infinitePi fun _ : LatticeLink (ι → ℤ) ι ↦ ν)
      (latticeIsometry (R := ℤ) (G := G) (mirrorReflection n hn m)).toFun
      (mirrorHalfLinks n m) := by
  refine RandomField.isReflectionPositive_infinitePi
    (latticeIsometry (R := ℤ) (G := G) (mirrorReflection n hn m))
    (fun i ↦ measurePreserving_cubicalTransformation_spin _ _ _ _ ν i) fun l hl hl' ↦ ?_
  rw [latticeIsometry_mirrorReflection_sites_symm] at hl' ⊢
  obtain ⟨h1, h2⟩ := latticeIsometry_mirrorReflection_noGlide hn hl hl'
  exact ⟨h1, h2⟩

/-- **YM4/LP Theorem `lp:thm-all-mirrors`, the `β = 0` clause** (L1114–1126 at `β = 0`, proof
L1130–1141): at `β = 0` every Wilson DLR state on `ℤ^{d+1}` is the product `ν^{links}` of the
prior; for a prior invariant under inversion (LP: the Haar probability of `SU(2)`) it is invariant
under every lattice isometry — all translations and signed coordinate permutations — and is
reflection positive at every mirror (`n ⬝ᵥ n ∣ 2`, any height `m`: the coordinate site and bond
mirrors and the diagonal mirrors) on the bounded Borel observables of the finite parts of the
closed positive half; the closed negative half is the case `(-n, -m)`
(`mem_mirrorHalfLinks_neg_iff`, `AffineSignedPerm.mirrorReflection_neg`). No period subgroup is
needed at `β = 0`. -/
theorem wilsonGibbs_zero_mirror {d : ℕ} {n' : Type*} [Fintype n'] [DecidableEq n']
    [TopologicalSpace G] [BorelSpace G] [MeasurableMul₂ G] (ρ : G →ₜ* unitaryGroup n' ℂ)
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant]
    {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν 0)) :
    (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) =
        Measure.infinitePi (fun _ ↦ ν) ∧
      (∀ g : AffineSignedPerm (Fin (d + 1)),
        MeasurePreserving (latticeIsometry (R := ℤ) (G := G) g).toFun
          (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ) ∧
      ∀ (n : Fin (d + 1) → ℤ) (hn : n ⬝ᵥ n ∣ 2) (m : ℤ),
        RandomField.IsReflectionPositive
          (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))
          (latticeIsometry (R := ℤ) (G := G) (mirrorReflection n hn m)).toFun
          (mirrorHalfLinks n m) := by
  have hprod := (mem_GP_zero_iff ν μ).1 hμ
  refine ⟨hprod, fun g ↦ ?_, fun n hn m ↦ ?_⟩
  · rw [hprod]
    exact (latticeIsometry (R := ℤ) (G := G) g).measurePreserving_infinitePi
      fun i ↦ measurePreserving_cubicalTransformation_spin _ _ _ _ ν i
  · rw [hprod]
    exact isReflectionPositive_infinitePi_mirrorReflection ν hn m

/-! ### All mirrors, `β ≥ 0` -/

/-- **Reduction of YM4/LP Theorem `lp:thm-all-mirrors` (L1114–1126, every mirror, `β ≥ 0`) to
Theorem `lp:thm-link-symmetry` and Lemma `lp:lem-fold-domination`.** At `β = 0` nothing is assumed
(`wilsonGibbs_zero_mirror`). For `β > 0` let every periodic Wilson DLR state be invariant under the
translations of `Q` (`hlink`: link symmetry, "in particular invariant under `2aℤ⁴`", `Q = 2ℤ⁴`) and
let fold domination hold at every mirror `θ = latticeIsometry (mirrorReflection n hn m)` with closed
positive half `mirrorHalfLinks n m` (`hfold`, verbatim as in
`measurePreserving_isReflectionPositive_of_linkSymmetry_of_foldDomination`). Then every periodic
Wilson DLR state is invariant under every lattice isometry (all translations and signed coordinate
permutations, L1168–1173) and is reflection positive at every mirror on the bounded Borel
observables of the finite parts of the closed positive half (the closed negative half is the case
`(-n, -m)`). `hlink` at `Q = 2ℤ^{d+1}` is
`LatticeGauge.measurePreserving_mirrorReflection_and_linkShift_of_mem_GP` (LinkSymmetry);
`hfold` is owed (Divergences GIBBS-PERIODIC-LP). -/
theorem periodicWilsonGibbs_allMirrors_of_linkSymmetry_of_foldDomination {d : ℕ} {n' : Type*}
    [Fintype n'] [DecidableEq n'] [TopologicalSpace G] [PolishSpace G] [BorelSpace G]
    [CompactSpace G] [IsTopologicalGroup G] [MeasurableMul₂ G] (ρ : G →ₜ* unitaryGroup n' ℂ)
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant] {β : ℝ} (hβ : 0 ≤ β)
    (Q : AddSubgroup (Fin (d + 1) → ℤ))
    (hlink : 0 < β → ∀ μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β),
      IsLatticePeriodic (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) →
      ∀ v : Q, MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
        (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ)
    (hfold : 0 < β → ∀ (n : Fin (d + 1) → ℤ) (hn : n ⬝ᵥ n ∣ 2) (m : ℤ),
      ∀ A : (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) → ℝ,
      (∃ Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))),
        Measurable[cylinderEvents (Λ : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))] A) →
      (∃ C, ∀ F, |A F| ≤ C) →
      ∀ μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
          (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
        {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
          ∀ v : Q, MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
            (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ},
      ∃ ρ' ∈ GP (gibbsSpecificationOfAbsolutelySummable
          (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) ∩
        {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) |
          ∀ v : Q, MeasurePreserving (linkShift (v : Fin (d + 1) → ℤ))
            (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ},
        MeasurePreserving (latticeIsometry (R := ℤ) (G := G) (mirrorReflection n hn m)).toFun
          (ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) ρ' ∧
        (∀ Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))),
          (Λ : Set _) ⊆ mirrorHalfLinks n m →
          ∀ g : (Λ → G) →ᵇ ℂ, 0 ≤ ∫ F, conj (g (Λ.restrict
            ((latticeIsometry (R := ℤ) (G := G) (mirrorReflection n hn m)).toFun F))) *
              g (Λ.restrict F)
            ∂(ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))) ∧
        ∫ F, A F ∂(μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) ≤
          ∫ F, A F ∂(ρ' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)))
    {μ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β))
    (hper : IsLatticePeriodic (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))) :
    (∀ g : AffineSignedPerm (Fin (d + 1)),
        MeasurePreserving (latticeIsometry (R := ℤ) (G := G) g).toFun
          (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ) ∧
      ∀ (n : Fin (d + 1) → ℤ) (hn : n ⬝ᵥ n ∣ 2) (m : ℤ),
        RandomField.IsReflectionPositive
          (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))
          (latticeIsometry (R := ℤ) (G := G) (mirrorReflection n hn m)).toFun
          (mirrorHalfLinks n m) := by
  rcases hβ.eq_or_lt with h0 | hpos
  · subst h0
    exact (wilsonGibbs_zero_mirror ρ ν hμ).2
  have hmir : ∀ (n : Fin (d + 1) → ℤ) (hn : n ⬝ᵥ n ∣ 2) (m : ℤ),
      MeasurePreserving (latticeIsometry (R := ℤ) (G := G) (mirrorReflection n hn m)).toFun
          (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) μ ∧
        RandomField.IsReflectionPositive
          (μ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G))
          (latticeIsometry (R := ℤ) (G := G) (mirrorReflection n hn m)).toFun
          (mirrorHalfLinks n m) := fun n hn m ↦
    measurePreserving_isReflectionPositive_of_linkSymmetry_of_foldDomination ρ ν β Q
      (hlink hpos) (continuous_toFun_latticeIsometry _) _ (hfold hpos n hn m) hμ hper
  exact ⟨measurePreserving_latticeIsometry_of_mirrorReflection fun n hn m ↦ (hmir n hn m).1,
    fun n hn m ↦ (hmir n hn m).2⟩

end LatticeGauge
