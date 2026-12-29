/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainStep
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvature
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepCritical
public import GibbsMeasure.Model.LatticeGauge.TowerGaugeFixing

/-!
# The critical configuration of the mixed data

`IsDomainStepCritical` (CMP 109 (2.2)–(2.3) on domains, with CMP 99 (1985) 75, (1.13); the one
predicate of the critical configurations, the torus being the domains `Ω_j = T`) asks, for every
mixed data with a minimal configuration of the region problem (CMP 102b (5)–(6): the action on
`Ω₀`, `domainWilsonAction`, among the fields small on `Ω₀`), such a minimal configuration with
these data in the axial gauge on the blocks of the domain of the step. The
object, `domainStepCritical` (the `V^{(k)}` of CMP 119 (3.10), defined with the window it centres
in `…LargeField.DomainStep`), is the average on level `m + 1` of a minimal configuration, put
into the axial gauge `domainContourGauge` of the step. This file proves it critical, for every
domain sequence and every step, uniformly in the depth `K` of the tower
(`isDomainStepCritical_domainStepCritical`); the averaged contour variables are the means (0.10) in
`sl(n, ℂ)`, no tolerance. Every statement of the axial gauge is proved for gauge-covariant
one-step maps `A` (`_of_covariant`: the mixed data, averages and critical configuration of `A`,
`isDomainStepCritical_of_covariant`); the
double-contour forms are their instances at `torusSpecialUnitaryBlockAverageMap_gaugeTransform`.

**The torus.** On `Ω_j = T`, at the finest level `m + 1 + k`, the mixed data after the step are
the coarse field of level `m` (`levelMixedField`, inverted by `mixedLevelField`), and `crit` is
critical iff for every coarse field `W` with a minimal configuration on the `k + 1` levels some
minimal configuration averages to `crit (levelMixedField W)` in the axial gauge
(`isDomainStepCritical_univ_iff`: `mixedData_truncatedDomains_univ_eq_levelMixedField_iff`; the
space (6) of CMP 102b on the torus after `k + 1` steps, link observable `D⋆ ∂U`, is the class,
`domainRegularSet_truncatedDomains_self`; the region `Ω₀` is the torus,
`coe_truncatedDomains_univ_zero`, and the action on it is the Wilson action,
`domainWilsonAction_univ`). This class is open, gauge invariant and contains the flat field
(`isOpen_domainRegularSet`, `norm_plaquetteDivergence_gaugeTransform`, `plaquetteDivergence_one`).
The characterisation holds for every family of one-step maps `A`. `domainStepCritical` on the
whole torus is critical (`isDomainStepCritical_univ`). At the first step (`k = 0`),
for every coarse constraint `G` and one-step maps `A` with the hypotheses of the minimum theorem,
every critical configuration is, on the coarse fields `exp (i X)` near `1`, the contour gauge of
the selected background of `G` (`isDomainStepCritical_univ_zero_eq`; at (0.4)
`isDomainStepCritical_univ_zero_eq_coarseLogC`, at [CA]'s extended map
`eventually_isDomainStepCritical_univ_zero_eq_extendedBlockAverageMap` in
`…LargeField.MinimalBackground`), so `domainStepCritical` is Borel there
(`exists_domainStepCritical_univ_zero`).

**Why it holds.** The axial gauge of the step creating level `m` is the gauge transformation
`w` (`domainContourGauge`) equal to the averaged contour variable at the sites of level `m + 1`
of the blocks in the domain `Ω_{K-m}` which are not block centres, and `1` elsewhere. Lifted to
the finest torus along the block indices (`towerIndex`), it keeps:

* the action on `Ω₀` and the small-field set on the region `Ω₀` (gauge invariance,
  `domainWilsonAction_gaugeTransform`, `gaugeTransform_mem_preimage_domainRegularSet_iff`);
* the mixed data of every domain sequence `Ω`
  (`mixedData_gaugeTransform_domainContourGauge`, an instance of `mixedData_gaugeTransform_eq`),
  in particular of `Ω` truncated after the step, whose axial gauge is that of `Ω`
  (`domainContourGauge_truncatedDomains`): the averages on level `i` transform by the lift at
  the finest lifts `towerLift` (`finestAverage_gaugeTransform`), which are the iterated block
  centres `levelEmbed` (`towerLift_eq_levelEmbed`), and the lift is `1` at those of the end
  points of the retained bonds (`domainContourGauge_towerIndex_levelEmbed_eq_one`). On the
  levels `i ≤ m` these are block centres of level `m + 1`; on the levels `i > m` a retained bond
  has no end point in `Ω_{K-i+1} ⊇ Ω_{K-m}` (`retainedBonds`: the largest layer of its end points
  is exactly `K - i`). With the convention "an end point in `Λ_{K-i}`" a bond of level `m + 1`
  from `Λ_{K-m-1}` into the domain would be data, its end point in the domain a non-centre site,
  and no data-preserving gauge would reach the axial gauge;
* the averages on the levels `i ≤ m` (`finestAverage_domainContourGauge_of_le`).

After the transformation the averaged contour variables at those sites are `1`
(`levelContourVariable_domainContourGauge`, by the gauge covariance of the mean on every field,
`specialUnitaryContourLieMean_gaugeTransform`).

**The iterated block centres.** `levelEmbed L N K j` (`levelEmbed_castSucc_apply`,
`levelEmbed_last_apply`) inverts `towerIndex` (`towerIndex_levelEmbed`), composes
(`levelEmbed_comp`) and is the carrier's `levelCenter` (`levelEmbed_eq_levelCenter`).
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} {L N : ℕ}

/-! ### The iterated block centres -/

section Embed

theorem levelEmbed_last_apply (K : ℕ) (z : ι → ZMod (towerSize L N K)) :
    levelEmbed L N K (Fin.last K) z = z := by
  cases K <;> simp only [levelEmbed, Fin.lastCases_last] <;> rfl

theorem levelEmbed_castSucc_apply (K : ℕ) (j : Fin (K + 1))
    (z : ι → ZMod (towerSize L N j)) :
    levelEmbed L N (K + 1) (Fin.castSucc j) z =
      torusBlockCenter L (towerSize L N K) (levelEmbed L N K j z) := by
  simp only [levelEmbed, Fin.lastCases_castSucc]
  rfl

variable [NeZero L] [NeZero N]

/-- **The iterated block centres invert the block indices.** -/
theorem towerIndex_levelEmbed (K : ℕ) :
    ∀ (j : Fin (K + 1)) (z : ι → ZMod (towerSize L N j)),
      towerIndex L N K j (levelEmbed L N K j z) = z := by
  induction K with
  | zero =>
    intro j z
    obtain rfl : j = Fin.last 0 := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
    rw [levelEmbed_last_apply]
    exact towerIndex_self z
  | succ K ih =>
    intro j
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro z
      rw [levelEmbed_last_apply]
      exact towerIndex_self z
    · intro z
      rw [levelEmbed_castSucc_apply]
      have h := towerIndex_succ_eq_towerIndex_torusBlockIndex (L := L) (N := N)
        (Nat.le_of_lt_succ j'.2) (torusBlockCenter L (towerSize L N K) (levelEmbed L N K j' z))
      rw [torusBlockIndex_torusBlockCenter, ih] at h
      exact h

omit [NeZero L] [NeZero N] in
/-- **The iterated block centres compose.** -/
theorem levelEmbed_comp (K : ℕ) :
    ∀ (i j : Fin (K + 1)) (hij : (i : ℕ) ≤ j) (z : ι → ZMod (towerSize L N i)),
      levelEmbed L N K i z =
        levelEmbed L N K j (levelEmbed L N j ⟨i, Nat.lt_succ_of_le hij⟩ z) := by
  induction K with
  | zero =>
    intro i j hij z
    obtain rfl : i = Fin.last 0 := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
    obtain rfl : j = Fin.last 0 := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
    rw [levelEmbed_last_apply, levelEmbed_last_apply]
    exact (levelEmbed_last_apply (L := L) (N := N) 0 z).symm
  | succ K ih =>
    intro i j
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro hij z
      rw [levelEmbed_last_apply]
      rfl
    · refine Fin.lastCases (fun hij ↦ ?_) (fun i' hij z ↦ ?_) i
      · exact absurd hij (by simp only [Fin.val_last, Fin.val_castSucc]; omega)
      · rw [levelEmbed_castSucc_apply, levelEmbed_castSucc_apply,
          ih i' j' (by simpa using hij) z]
        rfl

omit [NeZero L] [NeZero N] in
/-- **The iterated block centres are the carrier's `levelCenter`.** -/
theorem levelEmbed_eq_levelCenter (i : ℕ) :
    ∀ (k : ℕ) (z : ι → ZMod (towerSize L N i)),
      levelEmbed L N (i + k) ⟨i, by omega⟩ z = LargeField.levelCenter L N i k z := by
  intro k
  induction k with
  | zero =>
    intro z
    exact levelEmbed_last_apply (L := L) (N := N) i z
  | succ k ih =>
    intro z
    have h := levelEmbed_castSucc_apply (L := L) (N := N) (i + k) ⟨i, by omega⟩ z
    rw [ih] at h
    exact h

end Embed

/-! ### Bałaban's `D⋆ ∂U`: the flat field, gauge covariance, continuity -/

section Divergence

variable {X A : Type*} [AddCommGroup X] [CStarAlgebra A] [Fintype ι] [LinearOrder ι] (e : ι → X)

/-- **Bałaban's `D⋆ ∂U` vanishes at the flat field.** -/
@[simp]
theorem plaquetteDivergence_one (η : ℝ) (l : LatticeLink X ι) :
    plaquetteDivergence e η (1 : LatticeLink X ι → unitary A) l = 0 := by
  simp [plaquetteDivergence_apply, squareHolonomy]

/-- **Gauge covariance of Bałaban's `D⋆ ∂U`**: `D⋆ ∂(U^u)(⟨x, μ⟩) = u(x) D⋆ ∂U(⟨x, μ⟩) u(x)⋆`
(its staples are loops at `x`, `smul_plaquetteDivergence`; CMP 102b (2): the space is gauge
invariant). -/
theorem plaquetteDivergence_gaugeTransform (η : ℝ) (u : X → unitary A)
    (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) :
    plaquetteDivergence e η (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) l =
      (u l.site : A) * plaquetteDivergence e η U l * star (u l.site : A) := by
  rcases eq_or_ne η 0 with rfl | hη
  · simp [plaquetteDivergence]
  rw [← inv_smul_smul₀ hη (plaquetteDivergence e η _ l), smul_plaquetteDivergence e hη,
    ← inv_smul_smul₀ hη (plaquetteDivergence e η U l), smul_plaquetteDivergence e hη,
    mul_smul_comm, smul_mul_assoc]
  congr 1
  simp only [pathHolonomy_gaugeTransform, pathEnd_stapleWord, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs <;> simp [mul_sub, sub_mul, mul_assoc, ← Unitary.star_eq_inv, Unitary.coe_star,
    Submonoid.coe_mul]

/-- **The norm of `D⋆ ∂U` is gauge invariant.** -/
theorem norm_plaquetteDivergence_gaugeTransform (η : ℝ) (u : X → unitary A)
    (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) :
    ‖plaquetteDivergence e η (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) l‖ =
      ‖plaquetteDivergence e η U l‖ := by
  rw [plaquetteDivergence_gaugeTransform, mul_assoc, CStarRing.norm_coe_unitary_mul,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary]

/-- **`D⋆ ∂U` is a continuous function of the field.** -/
theorem continuous_plaquetteDivergence (η : ℝ) (l : LatticeLink X ι) :
    Continuous fun U : LatticeLink X ι → unitary A ↦ plaquetteDivergence e η U l := by
  rcases eq_or_ne η 0 with rfl | hη
  · simp only [plaquetteDivergence, inv_zero, zero_smul]
    exact continuous_const
  have h : (fun U : LatticeLink X ι → unitary A ↦ plaquetteDivergence e η U l) =
      fun U ↦ η⁻¹ • η • plaquetteDivergence e η U l :=
    funext fun U ↦ (inv_smul_smul₀ hη _).symm
  have hp (x : X) (w : List (ι × Bool)) :
      Continuous fun U : LatticeLink X ι → unitary A ↦ ((pathHolonomy e U x w : unitary A) : A) :=
    continuous_subtype_val.comp (continuous_pathHolonomy (e := e) (G := unitary A) x w)
  have hi (x : X) (w : List (ι × Bool)) : Continuous fun U : LatticeLink X ι → unitary A ↦
      (((pathHolonomy e U x w)⁻¹ : unitary A) : A) :=
    continuous_subtype_val.comp (continuous_pathHolonomy (e := e) (G := unitary A) x w).inv
  rw [h]
  simp only [smul_plaquetteDivergence e hη]
  refine continuous_const.smul (continuous_finsetSum _ fun ν _ ↦ ?_)
  by_cases h₁ : ν < l.dir
  · simp only [h₁, ↓reduceIte]
    exact (hp _ _).sub (hi _ _)
  · by_cases h₂ : l.dir < ν
    · simp only [h₁, h₂, ↓reduceIte]
      exact (hp _ _).sub (hi _ _)
    · simp only [h₁, h₂, ↓reduceIte]
      exact continuous_const

omit [Fintype ι] in
/-- **The regularity class is open** on a finite lattice, for a continuous link observable
(the current, `continuous_current`; `D⋆ ∂U`, `continuous_plaquetteDivergence`). -/
theorem isOpen_domainRegularSet [Finite ι] [Finite X] [DecidableEq X]
    {S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A}
    (hS : ∀ l, Continuous fun U ↦ S U l) (L : ℕ) (ε εl : ℕ → ℝ) (Ω : ℕ → Finset X) (k : ℕ)
    (Y : Set X) : IsOpen (domainRegularSet e S L ε εl Ω k Y) := by
  have hc (p : LatticePlaquette X ι) : Continuous fun U : LatticeLink X ι → unitary A ↦
      ((plaquetteHolonomy e U p : unitary A) : A) := by
    simp only [plaquetteHolonomy, squareHolonomy_eq_pathHolonomy]
    exact continuous_subtype_val.comp (continuous_pathHolonomy (e := e) (G := unitary A) _ _)
  have h₁ : IsOpen {U : LatticeLink X ι → unitary A | ∀ p : LatticePlaquette X ι, p.Meets e Y →
      ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ <
        ε (plaquetteLayer e k Ω p) * levelSpacing L (plaquetteLayer e k Ω p) ^ 2} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt ((hc p).sub continuous_const).norm continuous_const
  have h₂ : IsOpen {U : LatticeLink X ι → unitary A | ∀ l : LatticeLink X ι, l.Meets e Y →
      ‖S U l‖ < εl (linkLayer e k Ω l) * levelSpacing L (linkLayer e k Ω l) ^ 3} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun l ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (hS l).norm continuous_const
  exact h₁.inter h₂

omit [Fintype ι] in
/-- **The class of the torus after `p` steps has its plaquettes within `ε₀ L^{-2p}` of `1`**
(every plaquette has the layer `p`, `plaquetteLayer_univ`). -/
theorem domainRegularSet_univ_subset_smallPlaquetteSet [Fintype X] [DecidableEq X]
    (S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A) (L : ℕ) (ε₀ : ℝ) (p : ℕ) :
    domainRegularSet e S L (fun _ ↦ ε₀) (fun _ ↦ ε₀) (fun _ ↦ Finset.univ) p Set.univ ⊆
      smallPlaquetteSet e (ε₀ * levelSpacing L p ^ 2) := fun U hU q ↦ by
  have h := (mem_domainRegularSet_univ.1 hU).1 q
  rwa [plaquetteLayer_univ] at h

end Divergence

namespace LargeField

variable {n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {K : ℕ} [NeZero L] [NeZero N]

/-! ### Gauge covariance of the mixed data -/

section Covariance

omit [NeZero L] [NeZero N] [Fintype ι] [LinearOrder ι] in
/-- **The finest lift is the iterated block centre**: on the levels `i ≤ K`, the finest lift
`towerLift` (`levelCenter` cast to the finest torus) is `levelEmbed`. -/
theorem towerLift_eq_levelEmbed {i : ℕ} (hi : i ≤ K) (z : ι → ZMod (towerSize L N i)) :
    towerLift L N K i z = levelEmbed L N K ⟨i, Nat.lt_succ_of_le hi⟩ z := by
  obtain ⟨k, rfl⟩ : ∃ k, K = i + k := ⟨K - i, (Nat.add_sub_cancel' hi).symm⟩
  have key : ∀ (k' : ℕ) (hk : i + k' = i + k),
      cast (congrArg (fun a ↦ ι → ZMod (towerSize L N a)) hk) (levelCenter L N i k' z) =
        levelEmbed L N (i + k) ⟨i, Nat.lt_succ_of_le hi⟩ z := by
    intro k' hk
    obtain rfl : k' = k := Nat.add_left_cancel hk
    rw [cast_eq]
    exact (levelEmbed_eq_levelCenter i k' z).symm
  unfold towerLift
  simp only [hi, ↓reduceDIte]
  exact key _ (Nat.add_sub_cancel' hi)

omit [NeZero L] [NeZero N] in
/-- **The small-field set on a region is gauge invariant** (at all threshold sequences `ε`,
`εl`), for a link observable `S` of gauge invariant norm (Bałaban's `D⋆ ∂U`:
`norm_plaquetteDivergence_gaugeTransform`; the current: `norm_current_gaugeTransform`); on
`X = univ` this is the small-field set on the whole torus. -/
theorem gaugeTransform_mem_preimage_domainRegularSet_iff
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ}
    (hS : ∀ (u : (ι → ZMod (towerSize L N K)) → unitary (Matrix n n ℂ)) U l,
      ‖S (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) l‖ =
        ‖S U l‖)
    {ε εl : ℕ → ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {k : ℕ}
    {X : Set (ι → ZMod (towerSize L N K))}
    (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N K) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈
        ((domainRegularSet (Pi.single · 1) S L ε εl Ω k X).preimage toUnitaryLevelField) ↔
      U ∈ ((domainRegularSet (Pi.single · 1) S L ε εl Ω k X).preimage toUnitaryLevelField) := by
  rw [Set.mem_preimage, Set.mem_preimage, toUnitaryLevelField_gaugeTransform]
  exact gaugeTransform_mem_domainRegularSet_iff (Pi.single · 1) hS _ _

end Covariance

/-! ### The axial gauge on the domain -/

section Gauge

theorem domainContourGauge_torusBlockCenter
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (m : ℕ) (V : LevelField ι n L N (m + 1))
    (z : ι → ZMod (towerSize L N m)) :
    domainContourGauge L N Ω m V (torusBlockCenter L (towerSize L N m) z) = 1 := by
  unfold domainContourGauge
  split_ifs
  · exact contourGauge_torusBlockCenter V z
  · rfl

/-- **The lifted axial gauge of level `m + 1` is `1` at the iterated centres of the levels
`i ≤ m`**: their lift to level `m + 1` is a block centre. -/
theorem domainContourGauge_towerIndex_levelEmbed_of_le {m : ℕ} (hm : m < K)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (V : LevelField ι n L N (m + 1))
    {i : Fin (K + 1)} (hi : (i : ℕ) ≤ m) (c : ι → ZMod (towerSize L N i)) :
    domainContourGauge L N Ω m V (towerIndex L N K (m + 1) (levelEmbed L N K i c)) = 1 := by
  have hcomp := levelEmbed_comp (L := L) (N := N) K i ⟨m + 1, by omega⟩ (by simp; omega) c
  have hcs : levelEmbed L N (m + 1) ⟨i, by omega⟩ c =
      torusBlockCenter L (towerSize L N m) (levelEmbed L N m ⟨i, by omega⟩ c) :=
    levelEmbed_castSucc_apply m ⟨i, by omega⟩ c
  rw [hcomp, towerIndex_levelEmbed K ⟨m + 1, by omega⟩, hcs]
  exact domainContourGauge_torusBlockCenter Ω m V _

/-- **The lifted axial gauge of level `m + 1` is `1` at the lifted end points of the retained
bonds of `Ω`**: on the levels `i ≤ m` these are block centres; on the levels `i > m` a retained
bond has no end point in `Ω_{K-i+1} ⊇ Ω_{K-m}`. -/
theorem domainContourGauge_towerIndex_levelEmbed_eq_one {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    {m : ℕ} (hm : m < K) (V : LevelField ι n L N (m + 1)) {i : Fin (K + 1)}
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hb : b ∈ retainedBonds L N K Ω i)
    {c : ι → ZMod (towerSize L N i)} (hc : c = b.site ∨ c = b.target (Pi.single · 1)) :
    domainContourGauge L N Ω m V (towerIndex L N K (m + 1) (levelEmbed L N K i c)) = 1 := by
  have hL := NeZero.pos L
  have hiK : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  by_cases hi : (i : ℕ) ≤ m
  · exact domainContourGauge_towerIndex_levelEmbed_of_le hm Ω V hi c
  · push Not at hi
    set x := levelEmbed L N K i c with hx
    have hxc : towerIndex L N K i x = c := towerIndex_levelEmbed K i c
    have hy : towerIndex L N K (m + 1) x = towerIndex L N i (m + 1) c := by
      rw [← LargeField.towerIndex_towerIndex (by omega) hiK x, hxc]
    rw [hy]
    unfold domainContourGauge
    split_ifs with h
    · exfalso
      obtain ⟨x', hx', hx'eq⟩ := mem_image.1 h
      have h₁ : towerIndex L N K m x = towerIndex L N K m x' := by
        rw [← LargeField.towerIndex_towerIndex (by omega) hiK x, hxc, hx'eq,
          torusBlockIndex_towerIndex_succ (by omega)]
      have hxΩ : x ∈ Ω (K - m) :=
        hΩ.mem_of_blockCorner_eq hL (Nat.sub_le _ _) ((towerIndex_eq_iff (by omega)).1 h₁.symm) hx'
      have hx0 : x ∈ Ω 0 := hΩ.antitone_le (Nat.zero_le _) (Nat.sub_le _ _) hxΩ
      have hlay := (hΩ.mem_iff_le_layer (Nat.sub_le K m) hx0).1 hxΩ
      have hin := (mem_levelInnerSites_towerIndex_iff hΩ hiK x).2 ⟨hx0, by omega⟩
      rw [hxc] at hin
      obtain ⟨-, h₂, h₃⟩ := (mem_retainedBonds).1 hb
      rcases hc with rfl | rfl
      · exact h₂ hin
      · exact h₃ hin
    · rfl

/-- **The lifted axial gauge of a level keeps the mixed data** of the domain sequence, for
gauge-covariant one-step maps `A` (for the double-contour average,
`mixedData_gaugeTransform_domainContourGauge`). -/
theorem mixedData_gaugeTransform_domainContourGauge_of_covariant
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) {m : ℕ} (hm : m < K)
    (V : LevelField ι n L N (m + 1)) (U : LevelField ι n L N K) :
    (fun i b ↦ mixedData Ω (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (domainContourGauge L N Ω m V ∘ towerIndex L N K (m + 1)) U) i b A) =
      fun i b ↦ mixedData Ω U i b A :=
  mixedData_gaugeTransform_eq_of_covariant hA _ U fun i b hb ↦ by
    simp only [Function.comp_apply, towerLift_eq_levelEmbed (Nat.le_of_lt_succ i.2)]
    exact ⟨domainContourGauge_towerIndex_levelEmbed_eq_one hΩ hm V hb (Or.inl rfl),
      domainContourGauge_towerIndex_levelEmbed_eq_one hΩ hm V hb (Or.inr rfl)⟩

/-- **The lifted axial gauge of a level keeps the mixed data of the domain sequence** (the
double-contour average (0.4)). -/
theorem mixedData_gaugeTransform_domainContourGauge {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    {m : ℕ} (hm : m < K) (V : LevelField ι n L N (m + 1)) (U : LevelField ι n L N K) :
    mixedData Ω (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (domainContourGauge L N Ω m V ∘ towerIndex L N K (m + 1)) U) = mixedData Ω U :=
  mixedData_gaugeTransform_domainContourGauge_of_covariant
    (fun _ u U ↦ torusSpecialUnitaryBlockAverageMap_gaugeTransform u U) hΩ hm V U

/-- **The lifted axial gauge of level `m + 1` keeps the averages on the levels `i ≤ m`**, for
gauge-covariant one-step maps `A` (for the double-contour average,
`finestAverage_domainContourGauge_of_le`). -/
theorem finestAverage_domainContourGauge_of_le_of_covariant
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    {m i : ℕ} (hm : m < K) (hi : i ≤ m)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (V : LevelField ι n L N (m + 1))
    (U : LevelField ι n L N K) :
    (fun b ↦ finestAverage L N i (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1))
        (domainContourGauge L N Ω m V ∘ towerIndex L N K (m + 1)) U) b A) =
      fun b ↦ finestAverage L N i U b A := by
  have h1 : (domainContourGauge L N Ω m V ∘ towerIndex L N K (m + 1)) ∘
      towerLift L N K i = 1 := by
    funext z
    simp only [Function.comp_apply, Pi.one_apply]
    rw [towerLift_eq_levelEmbed (by omega)]
    exact domainContourGauge_towerIndex_levelEmbed_of_le hm Ω V (i := ⟨i, by omega⟩) hi z
  rw [finestAverage_gaugeTransform_of_covariant hA (by omega), h1, gaugeTransform_one]

/-- **The lifted axial gauge of level `m + 1` keeps the averages on the levels `i ≤ m`.** -/
theorem finestAverage_domainContourGauge_of_le {m i : ℕ} (hm : m < K) (hi : i ≤ m)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (V : LevelField ι n L N (m + 1))
    (U : LevelField ι n L N K) :
    finestAverage L N i (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (domainContourGauge L N Ω m V ∘ towerIndex L N K (m + 1)) U) =
      finestAverage L N i U :=
  finestAverage_domainContourGauge_of_le_of_covariant
    (fun _ u U ↦ torusSpecialUnitaryBlockAverageMap_gaugeTransform u U) hm hi Ω V U

/-- **The axial gauge of the step reads only `Ω_{K-m}`**: it is the same for the domains truncated
after the step. -/
theorem domainContourGauge_truncatedDomains
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (m : ℕ) :
    domainContourGauge L N (n := n) (truncatedDomains Ω (K - m)) m =
      domainContourGauge L N Ω m := by
  funext V x
  simp only [domainContourGauge, domainCoarseSites, truncatedDomains, le_refl, ↓reduceIte]
  congr

/-- **The average of the lifted axial gauge transform** on level `m + 1` is the axial gauge
transform of the average, for gauge-covariant one-step maps `A` (for the double-contour average,
`finestAverage_gaugeTransform_domainContourGauge`). -/
theorem finestAverage_gaugeTransform_domainContourGauge_of_covariant
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    {m : ℕ} (hm : m < K) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (V : LevelField ι n L N (m + 1)) (U : LevelField ι n L N K) :
    (fun b ↦ finestAverage L N (m + 1) (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1))
        (domainContourGauge L N Ω m V ∘ towerIndex L N K (m + 1)) U) b A) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (domainContourGauge L N Ω m V) (fun b ↦ finestAverage L N (m + 1) U b A) := by
  rw [finestAverage_gaugeTransform_of_covariant hA (by omega)]
  congr 1
  funext z
  simp only [Function.comp_apply]
  rw [towerLift_eq_levelEmbed (by omega)]
  exact congrArg _ (towerIndex_levelEmbed K ⟨m + 1, by omega⟩ z)

/-- **The average of the lifted axial gauge transform** on level `m + 1` is the axial gauge
transform of the average. -/
theorem finestAverage_gaugeTransform_domainContourGauge {m : ℕ} (hm : m < K)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (V : LevelField ι n L N (m + 1))
    (U : LevelField ι n L N K) :
    finestAverage L N (m + 1) (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (domainContourGauge L N Ω m V ∘ towerIndex L N K (m + 1)) U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (domainContourGauge L N Ω m V) (finestAverage L N (m + 1) U) :=
  finestAverage_gaugeTransform_domainContourGauge_of_covariant
    (fun _ u U ↦ torusSpecialUnitaryBlockAverageMap_gaugeTransform u U) hm Ω V U

/-- **The lifted axial gauge puts the averaged contour variables to `1`** at the non-centre sites
of the blocks of `Ω_{K-m}`, for gauge-covariant one-step maps `A`, uniformly in the depth, the
domain sequence, the map and the field (for the double-contour average,
`levelContourVariable_domainContourGauge`): `specialUnitaryContourLieMean_gaugeTransform`. -/
theorem levelContourVariable_domainContourGauge_of_covariant :
    ∀ (K : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (m : ℕ), m < K →
      ∀ (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j),
      (∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
        (U : LevelField ι n L N (j + 1)),
        A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (u ∘ torusBlockCenter L (towerSize L N j)) (A j U)) →
      ∀ (U : LevelField ι n L N K) (x : ι → ZMod (towerSize L N (m + 1))),
        x ∉ Set.range (torusBlockCenter L (towerSize L N m)) →
        torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
        levelContourVariable L N m (fun b ↦ finestAverage L N (m + 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (domainContourGauge L N Ω m (fun b' ↦ finestAverage L N (m + 1) U b' A) ∘
              towerIndex L N K (m + 1)) U) b A) x = 1 := by
  intro K Ω m hm A hA U x hx hxd
  rw [finestAverage_gaugeTransform_domainContourGauge_of_covariant hA hm]
  generalize (fun b' ↦ finestAverage L N (m + 1) U b' A) = V
  unfold levelContourVariable
  have hdom : domainContourGauge L N Ω m V x =
      contourGauge L (towerSize L N m) V x := by
    unfold domainContourGauge
    simp only [hxd, ↓reduceIte]
  have h := specialUnitaryContourLieMean_gaugeTransform (L := L) (N := towerSize L N m)
    (domainContourGauge L N Ω m V) V
    (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x))
    (torusBlockOffset L (towerSize L N m) x)
  have hx' : torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x) +
      ∑ μ, torusBlockOffset L (towerSize L N m) x μ •
        (Pi.single μ 1 : ι → ZMod (L * towerSize L N m)) = x :=
    torusBlockCenter_add_sum_zsmul x
  rw [hx', domainContourGauge_torusBlockCenter, hdom, contourGauge_of_not_mem V hx,
    one_mul, mul_inv_cancel] at h
  exact h

/-- **The lifted axial gauge of a level puts its averaged contour variables to `1`** at the
non-centre sites of the blocks of `Ω_{K-m}`, uniformly in the depth `K` of the tower, the
domain sequence and the field. -/
theorem levelContourVariable_domainContourGauge :
    ∀ (K : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (m : ℕ), m < K →
      ∀ (U : LevelField ι n L N K) (x : ι → ZMod (towerSize L N (m + 1))),
        x ∉ Set.range (torusBlockCenter L (towerSize L N m)) →
        torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
        levelContourVariable L N m (finestAverage L N (m + 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (domainContourGauge L N Ω m (finestAverage L N (m + 1) U) ∘
              towerIndex L N K (m + 1)) U)) x = 1 := by
  intro K Ω m hm U x hx hxd
  exact levelContourVariable_domainContourGauge_of_covariant (ι := ι) (n := n) (L := L) (N := N)
    K Ω m hm _ (fun _ u U ↦ torusSpecialUnitaryBlockAverageMap_gaugeTransform u U) U x hx hxd

end Gauge

/-! ### The critical configuration of the mixed data -/

section Critical

/-- **The critical configuration of a gauge-covariant one-step map is critical**
(`IsDomainStepCritical` read for the one-step maps `A`; CMP 109 (2.2)–(2.3) on domains, with CMP
99 (1985) 75, (1.13)): uniformly in the depth `K`, the domain sequence, the gauge-covariant maps
`A`, `ε₀` and the step `m < K`, the `A`-critical configuration `domainStepCritical … A` is
critical for `A` (for the double-contour average, `isDomainStepCritical_domainStepCritical`). -/
theorem isDomainStepCritical_of_covariant :
    ∀ (K M : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      ∀ (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j),
      (∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
        (U : LevelField ι n L N (j + 1)),
        A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (u ∘ torusBlockCenter L (towerSize L N j)) (A j U)) →
      ∀ (ε₀ : ℝ) (m : ℕ), m < K →
        IsDomainStepCritical ε₀ Ω m (fun Φ ↦ domainStepCritical L N ε₀ Ω m Φ A) A := by
  intro K M ϱ Ω hΩ A hA ε₀ m hm Φ hΦ
  obtain ⟨hUR, hUM, hUmin⟩ := hΦ.choose_spec
  set W := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
    (domainContourGauge L N Ω m (fun b ↦ finestAverage L N (m + 1) hΦ.choose b A) ∘
      towerIndex L N K (m + 1)) hΦ.choose with hW
  have hav : (fun b ↦ finestAverage L N (m + 1) W b A) =
      domainStepCritical L N ε₀ Ω m Φ A := by
    rw [hW, finestAverage_gaugeTransform_domainContourGauge_of_covariant hA hm]
    unfold domainStepCritical
    simp only [hΦ, ↓reduceDIte]
  refine ⟨W, ⟨(gaugeTransform_mem_preimage_domainRegularSet_iff
    (norm_plaquetteDivergence_gaugeTransform _ 1) _ _).2 hUR, ?_,
    fun U' hU' hM' ↦ ?_⟩, hav, fun x hx hxd ↦ ?_⟩
  · have h := mixedData_gaugeTransform_domainContourGauge_of_covariant hA
      (isDomainSequence_truncatedDomains hΩ (K - m)) hm
      (fun b ↦ finestAverage L N (m + 1) hΦ.choose b A) hΦ.choose
    rw [domainContourGauge_truncatedDomains] at h
    exact h.trans hUM
  · rw [hW, domainWilsonAction_gaugeTransform]
    exact hUmin U' hU' hM'
  · beta_reduce
    rw [← hav]
    exact levelContourVariable_domainContourGauge_of_covariant (ι := ι) (n := n) (L := L)
      (N := N) K Ω m hm A hA hΦ.choose x hx hxd

/-- **The critical configuration is critical** (`IsDomainStepCritical`), uniformly in the torus and
the depth `K` of the tower, for every domain sequence, every `ε₀` and every step `m < K`: the chosen
minimal configuration, transformed by the lifted axial gauge of its average, keeps the data, the
action and the small-field set, and averages to `domainStepCritical`, whose averaged contour
variables are `1` at the non-centre sites of the blocks of the domain. -/
theorem isDomainStepCritical_domainStepCritical :
    ∀ (K M : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      ∀ (ε₀ : ℝ) (m : ℕ), m < K →
        IsDomainStepCritical ε₀ Ω m (domainStepCritical L N (n := n) ε₀ Ω m) := by
  intro K M ϱ Ω hΩ ε₀ m hm
  exact isDomainStepCritical_of_covariant (ι := ι) (n := n) (L := L) (N := N) K M ϱ Ω hΩ _
    (fun _ u U ↦ torusSpecialUnitaryBlockAverageMap_gaugeTransform u U) ε₀ m hm

/-- **Critical configurations of the mixed data exist** (the witness of `IsDomainStepCritical`):
`domainStepCritical` is one (`isDomainStepCritical_domainStepCritical`). -/
theorem exists_isDomainStepCritical :
    ∀ (K M : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      ∀ (ε₀ : ℝ) (m : ℕ), m < K →
        ∃ crit : MixedField ι n L N K (truncatedDomains Ω (K - m)) → LevelField ι n L N (m + 1),
          IsDomainStepCritical ε₀ Ω m crit := by
  intro K M ϱ Ω hΩ ε₀ m hm
  exact ⟨_, isDomainStepCritical_domainStepCritical (ι := ι) (n := n) (L := L) (N := N) K M ϱ Ω hΩ
    ε₀ m hm⟩

/-- **Every site of level `m ≤ K` lies in a block of the whole torus.** -/
theorem mem_domainCoarseSites_univ {m : ℕ} (hm : m ≤ K) (z : ι → ZMod (towerSize L N m)) :
    z ∈ domainCoarseSites (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) m :=
  Finset.mem_image.2 ⟨_, Finset.mem_univ _, towerIndex_levelEmbed K ⟨m, by omega⟩ z⟩

/-- **The window of the torus is the window of the domains `Ω_j = univ`** (CMP 109 (2.9) in its
torus and domain forms, one critical configuration `domainStepCritical`): a finest field lies in
the domain window of the step creating level `m < K` iff its average on level `m + 1` lies in the
torus window. -/
theorem finestAverage_mem_smallFieldWindow_iff {ε₀ ε₁ : ℝ} {m : ℕ} (hm : m < K)
    (U : LevelField ι n L N K) :
    finestAverage L N (m + 1) U ∈ smallFieldWindow L N ε₀ ε₁ K m ↔
      U ∈ domainStepWindow ε₀ ε₁ (fun _ ↦ univ) m := by
  simp only [smallFieldWindow, domainStepWindow, Set.mem_ofPred_eq]
  rw [mixedData_truncatedDomains_univ hm.le, finestAverage_succ (i := m) (by omega) U]
  exact ⟨fun h b _ hb ↦ h b hb, fun h b hb ↦ h b (mem_domainCoarseSites_univ hm.le _) hb⟩

omit [NeZero L] [NeZero N] in
/-- **On the tower of finest level `i + k` the average on level `i` is the `k`-fold average**,
for every family of one-step maps `A` (by default the double-contour average). -/
theorem finestAverage_eq_levelAverage {i k : ℕ} (U : LevelField ι n L N (i + k))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) :
    (fun b ↦ finestAverage L N i U b A) = fun c ↦ levelAverage L N i k U c A := by
  simp only [finestAverage, Nat.le_add_right, ↓reduceDIte]
  exact eq_of_heq (heq_levelAverage rfl (Nat.add_sub_cancel_left i k) (cast_heq _ _) A)

/-- **After `k ≤ K` steps on the whole torus every site has the layer `k`** (at the count `k` of
the steps). -/
theorem layer_steps_truncatedDomains_univ {k : ℕ} (x : ι → ZMod (towerSize L N K)) :
    Multiscale.layer k (truncatedDomains (fun _ ↦ univ) k) x = k := by
  unfold Multiscale.layer
  rw [Nat.findGreatest_eq_iff]
  refine ⟨le_rfl, fun _ ↦ ?_, fun j hj _ ↦ ?_⟩
  · simp [truncatedDomains]
  · omega

/-- **Every bond of level `m ≤ K` is retained by the whole torus after `K - m` steps.** -/
theorem mem_retainedBonds_truncatedDomains_univ {m : ℕ} (hm : m ≤ K)
    (b : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    b ∈ retainedBonds L N K (truncatedDomains (fun _ ↦ univ) (K - m)) ⟨m, by omega⟩ := by
  have hs (z : ι → ZMod (towerSize L N m)) :
      z ∈ levelSites L N K (truncatedDomains (fun _ ↦ univ) (K - m)) m :=
    Finset.mem_image.2 ⟨levelEmbed L N K ⟨m, by omega⟩ z, Finset.mem_filter.2
      ⟨by simp [truncatedDomains], layer_truncatedDomains_univ (by omega) _⟩,
      towerIndex_levelEmbed K ⟨m, by omega⟩ z⟩
  have hi (z : ι → ZMod (towerSize L N m)) :
      z ∉ levelInnerSites L N K (truncatedDomains (fun _ ↦ univ) (K - m)) m := by
    intro hz
    obtain ⟨x, hx, -⟩ := Finset.mem_image.1 hz
    have := (Finset.mem_filter.1 hx).2
    rw [layer_truncatedDomains_univ (by omega)] at this
    omega
  exact mem_retainedBonds.2 ⟨Or.inl (hs _), hi _, hi _⟩

/-- **`levelMixedField` is injective**: the mixed data of the whole torus after `K - m` steps
read every bond of level `m`. -/
theorem levelMixedField_injective {m : ℕ} (hm : m ≤ K) :
    Function.Injective (levelMixedField (ι := ι) (n := n) (K := K) L N m) := by
  intro W W' h
  funext b
  have := congrFun (congrFun h ⟨m, by omega⟩) ⟨b, mem_retainedBonds_truncatedDomains_univ hm b⟩
  simpa [levelMixedField] using this

variable (L N) in
/-- **The field of level `m` of mixed data of the whole torus** after `K - m` steps: `Φ` on the
bonds of level `m`, all retained (`mem_retainedBonds_truncatedDomains_univ`). It inverts
`levelMixedField` (`mixedLevelField_levelMixedField`) and is measurable
(`measurable_mixedLevelField`). -/
def mixedLevelField {m : ℕ} (hm : m ≤ K)
    (Φ : MixedField ι n L N K (truncatedDomains (fun _ ↦ univ) (K - m))) :
    LevelField ι n L N m :=
  fun b ↦ Φ ⟨m, by omega⟩ ⟨b, mem_retainedBonds_truncatedDomains_univ hm b⟩

/-- **`mixedLevelField` is a left inverse of `levelMixedField`.** -/
theorem mixedLevelField_levelMixedField {m : ℕ} (hm : m ≤ K) (W : LevelField ι n L N m) :
    mixedLevelField L N hm (levelMixedField L N m W) = W := by
  funext b
  simp [mixedLevelField, levelMixedField]

/-- **`mixedLevelField` is measurable** (a coordinate projection). -/
theorem measurable_mixedLevelField {m : ℕ} (hm : m ≤ K) :
    Measurable (mixedLevelField (ι := ι) (n := n) L N hm) :=
  measurable_pi_iff.2 fun _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply _)

/-- **On the whole torus the region `Ω₀` of the step is the torus.** -/
theorem coe_truncatedDomains_univ_zero (k : ℕ) :
    (truncatedDomains (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) k 0 :
      Set (ι → ZMod (towerSize L N K))) = Set.univ := by
  simp [truncatedDomains]

/-- **The data of the whole torus after the step creating level `m`** (finest level
`m + 1 + k`): the mixed data of `U` are those of the coarse field `W` iff the one-step map `A m`
of the `k`-fold average of `U` is `W`, for every family of one-step maps `A` (by default the
double-contour average). -/
theorem mixedData_truncatedDomains_univ_eq_levelMixedField_iff {m k : ℕ}
    (U : LevelField ι n L N (m + 1 + k)) (W : LevelField ι n L N m)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) :
    (fun i b ↦ mixedData (truncatedDomains (fun _ ↦ univ) (m + 1 + k - m)) U i b A) =
        levelMixedField L N m W ↔
      A m (fun c ↦ levelAverage L N (m + 1) k U c A) = W := by
  rw [mixedData_truncatedDomains_univ (by omega) U A,
    (levelMixedField_injective (by omega)).eq_iff, finestAverage_succ (i := m) (by omega) U A,
    finestAverage_eq_levelAverage U A]

/-- **The critical configurations on the whole torus** (CMP 109 (2.2)–(2.3) at `Ω_j = T`): at
the finest level `m + 1 + k`, `crit` is critical for the mixed data of `Ω_j = T` iff, for every
coarse field `W` of level `m` with a minimal configuration (in the space (6) of CMP 102b on the
torus after `k + 1` steps, link observable `D⋆ ∂U`),
`crit (levelMixedField W)` is `M^k` of one of them with all its averaged contour variables `1`
(the axial gauge (2.3)). The averages are those of any family of one-step maps `A` (by default
the double-contour average; [CA]'s extended map in
`eventually_isDomainStepCritical_univ_zero_eq_extendedBlockAverageMap`). -/
theorem isDomainStepCritical_univ_iff {ε₀ : ℝ} {m k : ℕ}
    (crit : MixedField ι n L N (m + 1 + k) (truncatedDomains (fun _ ↦ univ) (m + 1 + k - m)) →
      LevelField ι n L N (m + 1))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j :=
      fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) :
    IsDomainStepCritical ε₀ (fun _ ↦ univ) m crit A ↔
      ∀ W : LevelField ι n L N m,
        (∃ U, IsMinimalConfiguration levelWilsonAction
          (fun U ↦ A m (fun c ↦ levelAverage L N (m + 1) k U c A)) ((domainRegularSet
            (Pi.single · 1) (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
            (fun _ ↦ ε₀) (fun _ ↦ ε₀) (fun _ ↦ univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField) W U) →
        ∃ U, IsMinimalConfiguration levelWilsonAction
          (fun U ↦ A m (fun c ↦ levelAverage L N (m + 1) k U c A)) ((domainRegularSet
            (Pi.single · 1) (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
            (fun _ ↦ ε₀) (fun _ ↦ ε₀) (fun _ ↦ univ) (k + 1) Set.univ).preimage
              toUnitaryLevelField) W U ∧
          (fun c ↦ levelAverage L N (m + 1) k U c A) = crit (levelMixedField L N m W) ∧
          ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
            levelContourVariable L N m (crit (levelMixedField L N m W)) x = 1 := by
  have hS : ((domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
      (truncatedDomains (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N (m + 1 + k)))))
        (m + 1 + k - m)) (m + 1 + k - m) Set.univ).preimage toUnitaryLevelField :
        Set (LevelField ι n L N (m + 1 + k))) = (domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
      (fun _ ↦ univ) (k + 1) Set.univ).preimage toUnitaryLevelField := by
    rw [domainRegularSet_truncatedDomains_self, show m + 1 + k - m = k + 1 by omega]
  have hmin (W : LevelField ι n L N m) (U : LevelField ι n L N (m + 1 + k)) :
      IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains (fun _ ↦ univ) (m + 1 + k - m))
          (m + 1 + k - m)
          (truncatedDomains (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N (m + 1 + k)))))
            (m + 1 + k - m) 0 : Set (ι → ZMod (towerSize L N (m + 1 + k))))
        (levelMixedField L N m W) U A ↔
      IsMinimalConfiguration levelWilsonAction
        (fun U ↦ A m (fun c ↦ levelAverage L N (m + 1) k U c A)) ((domainRegularSet
          (Pi.single · 1) (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ ε₀) (fun _ ↦ ε₀) (fun _ ↦ univ) (k + 1) Set.univ).preimage
            toUnitaryLevelField) W U := by
    simp only [IsDomainMinimiser, IsMinimalConfiguration, coe_truncatedDomains_univ_zero,
      domainWilsonAction_univ, hS, mixedData_truncatedDomains_univ_eq_levelMixedField_iff]
  have hc (x : ι → ZMod (towerSize L N (m + 1))) : torusBlockIndex L (towerSize L N m) x ∈
      domainCoarseSites (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N (m + 1 + k))))) m :=
    mem_domainCoarseSites_univ (by omega) _
  constructor
  · intro h W ⟨U₀, hU₀⟩
    obtain ⟨U, hU, hUa, hUc⟩ := h _ ⟨U₀, (hmin W U₀).2 hU₀⟩
    exact ⟨U, (hmin W U).1 hU, (finestAverage_eq_levelAverage U A).symm.trans hUa,
      fun x hx ↦ hUc x hx (hc x)⟩
  · rintro h Φ ⟨U₀, hU₀⟩
    obtain rfl : Φ = levelMixedField L N m (fun b ↦ finestAverage L N m U₀ b A) :=
      hU₀.2.1.symm.trans (mixedData_truncatedDomains_univ (by omega) U₀ A)
    obtain ⟨U, hU, hUa, hUc⟩ := h _ ⟨U₀, (hmin _ U₀).1 hU₀⟩
    exact ⟨U, (hmin _ U).2 hU, (finestAverage_eq_levelAverage U A).trans hUa,
      fun x hx _ ↦ hUc x hx⟩

/-- **The constructed critical configuration of the whole torus is critical** (CMP 109
(2.2)–(2.3) at `Ω_j = T`, the domains of the torus step): `domainStepCritical` on `Ω_j = T`,
uniformly in the torus, the depth `K`, `ε₀` and the step `m < K`
(`isDomainStepCritical_domainStepCritical` at the domain sequence `Ω_j = T`). -/
theorem isDomainStepCritical_univ :
    ∀ (K : ℕ) (ε₀ : ℝ) (m : ℕ), m < K →
      IsDomainStepCritical ε₀ (fun _ ↦ univ) m
        (domainStepCritical L N (ι := ι) (n := n) (K := K) ε₀ (fun _ ↦ univ) m) := by
  intro K ε₀ m hm
  exact isDomainStepCritical_domainStepCritical (ι := ι) (n := n) (L := L) (N := N) K 1 0
    (fun _ ↦ univ)
    ⟨fun _ _ ↦ subset_univ _, fun _ _ _ y _ _ ↦ mem_univ y, fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
    ε₀ m hm

end Critical

/-! ### The first step on the whole torus -/

section StepZero

variable {o : List ι}

open Matrix.specialUnitaryGroup

/-- **The critical configurations of the first step near the flat field, for every constraint and
averaging map** (J2 at `k = 0`, CMP 109 (2.2)–(2.3) at `Ω_j = T`, finest level `m + 1`): uniformly
in the class bound `ε₀ > 0`, the level `m`, the coarse constraint `G` and the one-step maps `A`
whose step `A m` from level `m + 1` satisfies, with `G`, the hypotheses of
`exists_isMinimalConfiguration_iff` on the fields with every plaquette within `ε₀ L⁻²` of `1`: every
critical configuration of the mixed data of `A` is, at the coarse fields `exp (i X)` near
`1`, the contour gauge of the selected background of `G`. Instances: the double-contour average
(0.4) with `coarseLogC` (`isDomainStepCritical_univ_zero_eq_coarseLogC`) and [CA]'s
extended map with the constraint (0.12)
(`eventually_isDomainStepCritical_univ_zero_eq_extendedBlockAverageMap`). -/
theorem isDomainStepCritical_univ_zero_eq [Nonempty n] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∀ (ε₀ : ℝ) (m : ℕ), 0 < ε₀ →
      ∀ (G : (LatticeLink (ι → ZMod (L * towerSize L N m)) ι → Matrix n n ℂ) →
          LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix n n ℂ)
        (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j),
      (G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
        ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L (towerSize L N m) h) 0) →
      (∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * towerSize L N m)) ι → Matrix n n ℂ),
        G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c)) →
      (∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * towerSize L N m)) ι → Matrix n n ℂ),
        Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * towerSize L N m)) ι) →
          G Z ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N m)) ι)) →
      (∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * towerSize L N m)) ι → Matrix n n ℂ),
        ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _) (b) (hb : fieldStar b = b)
          (hbtr : b ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N m)) ι)),
            G Z = b → A m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr) →
      (∃ s > 0, ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * towerSize L N m)) ι → Matrix n n ℂ),
        ∀ (hZ : fieldStar Z = Z) (htr : Z ∈ tracelessFields n _),
          (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) p :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ < s) →
          ∀ (b : LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix n n ℂ)
            (hb : fieldStar b = b) (hbtr : b ∈ tracelessFields n _), ‖b‖ < s →
            A m (specialUnitaryField Z hZ htr) = specialUnitaryField b hb hbtr → G Z = b) →
      (∃ C ≥ (0 : ℝ), ∃ s > 0, ∀ δ, 0 ≤ δ → δ < s →
        ∀ U : LatticeLink (ι → ZMod (L * towerSize L N m)) ι → Matrix.specialUnitaryGroup n ℂ,
          (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ δ) → ∀ c,
            ‖((torusBlockAverageMap L (towerSize L N m) (toUnitaryField U) c :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ) - (A m U c : Matrix n n ℂ)‖ ≤ C * δ) →
      (∀ u : (ι → ZMod (L * towerSize L N m)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ z, u (torusBlockCenter L (towerSize L N m) z) = 1) →
          ∀ U, A m (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
            A m U) →
      ContinuousOn (A m) {U : LatticeLink (ι → ZMod (L * towerSize L N m)) ι →
          Matrix.specialUnitaryGroup n ℂ | ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε₀ * levelSpacing L 1 ^ 2} →
      ∃ δ > 0,
        ∀ crit : MixedField ι n L N (m + 1 + 0) (truncatedDomains (fun _ ↦ univ) (m + 1 + 0 - m)) →
            LevelField ι n L N (m + 1),
          IsDomainStepCritical ε₀ (fun _ ↦ univ) m crit A →
          ∀ X : LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix.tracelessSelfAdjoint n,
            ‖X‖ < δ → crit (levelMixedField L N m fun c ↦ expI (X c)) =
              contourGaugeFix L (towerSize L N m)
                (selectedBackground n L (towerSize L N m) o G X) := by
  intro ε₀ m hε₀ G A hG hGs hGt hGM hMG ha hc hMc
  obtain ⟨δ, hδ, h⟩ := exists_isMinimalConfiguration_iff (ι := ι) (n := n) (L := L) ho ho' ε₀
    (towerSize L N m) (domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
      (fun _ ↦ univ) (0 + 1) Set.univ)
    hε₀ (isOpen_domainRegularSet _ (continuous_plaquetteDivergence _ 1) _ _ _ _ _ _)
    (one_mem_domainRegularSet _ (plaquetteDivergence_one _ 1) (NeZero.pos L) _ _ _
      (fun _ _ ↦ hε₀) fun _ _ ↦ hε₀)
    (fun u U ↦ gaugeTransform_mem_domainRegularSet_iff _
      (norm_plaquetteDivergence_gaugeTransform _ 1) u U)
    (domainRegularSet_univ_subset_smallPlaquetteSet _ _ L ε₀ (0 + 1)) G (A m) hG hGs hGt hGM hMG
    ha hc hMc
  refine ⟨δ, hδ, fun crit hcrit X hX ↦ ?_⟩
  have hB := (h X hX (contourGaugeFix L (towerSize L N m)
    (selectedBackground n L (towerSize L N m) o G X))).2 rfl
  obtain ⟨U, hU, hUc, hc⟩ := (isDomainStepCritical_univ_iff crit A).1 hcrit
    (fun c ↦ expI (X c)) ⟨_, (isMinimalConfiguration_levelAverage_zero_iff _ _).2 hB.1⟩
  have hUc' : U = crit (levelMixedField L N m fun c ↦ expI (X c)) := hUc
  subst hUc'
  exact (h X hX _).1 ⟨(isMinimalConfiguration_levelAverage_zero_iff _ _).1 hU, hc⟩

/-- **The critical configurations of the first step near the flat field** (J2 at `k = 0`, CMP 109
(2.2)–(2.3) at `Ω_j = T`, finest level `m + 1`, at the double-contour average (0.4)): for
`2 (d + 1)² ε₀ < 1`, every critical configuration of the mixed data is, at the coarse fields
`exp (i X)` near `1`, the contour gauge of the selected background of `coarseLogC` (the instance
of `isDomainStepCritical_univ_zero_eq`), for every class bound `ε₀` and every level `m`. -/
theorem isDomainStepCritical_univ_zero_eq_coarseLogC [Nonempty n] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∀ (ε₀ : ℝ) (m : ℕ), 0 < ε₀ →
      2 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1 → ∃ δ > 0,
      ∀ crit : MixedField ι n L N (m + 1 + 0) (truncatedDomains (fun _ ↦ univ) (m + 1 + 0 - m)) →
          LevelField ι n L N (m + 1),
        IsDomainStepCritical ε₀ (fun _ ↦ univ) m crit →
        ∀ X : LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix.tracelessSelfAdjoint n,
          ‖X‖ < δ → crit (levelMixedField L N m fun c ↦ expI (X c)) =
            contourGaugeFix L (towerSize L N m)
              (selectedBackground n L (towerSize L N m) o (coarseLogC L (towerSize L N m)) X) := by
  have hη : 0 < levelSpacing L 1 := by
    have := NeZero.pos L
    unfold levelSpacing
    positivity
  intro ε₀ m hε₀ hε₀'
  have hpos : 0 < ε₀ * levelSpacing L 1 ^ 2 := by positivity
  have hG₀ : coarseLogC (A := Matrix n n ℂ) (ι := ι) L (towerSize L N m) 0 = 0 ∧
      AnalyticAt ℂ (coarseLogC (A := Matrix n n ℂ) (ι := ι) L (towerSize L N m)) 0 ∧
      ∀ h : LatticeLink (ι → ZMod (L * towerSize L N m)) ι → Matrix n n ℂ,
        HasDerivAt (fun t : ℝ ↦ coarseLogC L (towerSize L N m) (t • h))
          (linearAverageC L (towerSize L N m) h) 0 :=
    ⟨coarseLogC_zero, analyticAt_coarseLogC_zero, hasDerivAt_coarseLogC_smul_zero⟩
  exact isDomainStepCritical_univ_zero_eq (ι := ι) (n := n) (L := L) (N := N) ho ho' ε₀ m hε₀
    (coarseLogC L (towerSize L N m))
    (fun j (U : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) hG₀
    (eventually_coarseLogC_star (A := Matrix n n ℂ) (ι := ι) (L := L) (N := towerSize L N m))
    (eventually_coarseLogC_mem_tracelessFields (n := n) (ι := ι) (L := L) (N := towerSize L N m))
    (eventually_torusSpecialUnitaryBlockAverageMap_specialUnitaryField (n := n) (ι := ι)
      (L := L) (N := towerSize L N m))
    exists_coarseLogC_eq_of_torusSpecialUnitaryBlockAverageMap_eq
    exists_norm_torusBlockAverageMap_sub_torusSpecialUnitaryBlockAverageMap_le
    (fun u hu U ↦ torusSpecialUnitaryBlockAverageMap_gaugeTransform_of_eq_one hu U)
    (continuousOn_torusSpecialUnitaryBlockAverageMap_of_le hpos (competitorBound_of_lt hε₀'))

/-- **The critical configuration of the first step is Borel near the flat field** (J2 at
`k = 0`, CMP 109 (2.2)–(2.3) at `Ω_j = T`, finest level `m + 1`), for `2 (d + 1)² ε₀ < 1`:
there are `δ > 0` and a measurable map `crit₀` equal to the contour gauge of
the selected background at the coarse fields `exp (i X)`, `‖X‖ < δ`, which form an open
measurable set `A`; `domainStepCritical` is critical, and every critical configuration, read on
the coarse fields through `levelMixedField`, equals `crit₀` on `A`. -/
theorem exists_domainStepCritical_univ_zero [Nonempty n] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hε₀' : 2 * ((Fintype.card ι : ℝ) + 1) ^ 2 * ε₀ < 1) (m : ℕ) :
    ∃ δ > 0,
      ∃ crit₀ : LevelField ι n L N m → LevelField ι n L N (m + 1), Measurable crit₀ ∧
        IsOpen ((fun X c ↦ expI (X c)) '' Set.pi Set.univ fun _ ↦
          Metric.ball (0 : Matrix.tracelessSelfAdjoint n) δ : Set (LevelField ι n L N m)) ∧
        MeasurableSet ((fun X c ↦ expI (X c)) '' Set.pi Set.univ fun _ ↦
          Metric.ball (0 : Matrix.tracelessSelfAdjoint n) δ : Set (LevelField ι n L N m)) ∧
        (∀ X : LatticeLink (ι → ZMod (towerSize L N m)) ι → Matrix.tracelessSelfAdjoint n,
          ‖X‖ < δ → crit₀ (fun c ↦ expI (X c)) = contourGaugeFix L (towerSize L N m)
            (selectedBackground n L (towerSize L N m) o (coarseLogC L (towerSize L N m)) X)) ∧
        IsDomainStepCritical ε₀ (fun _ ↦ univ) m
          (domainStepCritical L N (ι := ι) (n := n) (K := m + 1 + 0) ε₀ (fun _ ↦ univ) m) ∧
        ∀ crit : MixedField ι n L N (m + 1 + 0)
            (truncatedDomains (fun _ ↦ univ) (m + 1 + 0 - m)) → LevelField ι n L N (m + 1),
          IsDomainStepCritical ε₀ (fun _ ↦ univ) m crit →
          Set.EqOn (crit ∘ levelMixedField L N m) crit₀
            ((fun X c ↦ expI (X c)) '' Set.pi Set.univ fun _ ↦
              Metric.ball (0 : Matrix.tracelessSelfAdjoint n) δ : Set (LevelField ι n L N m)) := by
  have hex := isDomainStepCritical_univ (ι := ι) (n := n) (L := L) (N := N)
  have hm := eventually_exists_measurable_contourGaugeFix_selectedBackground (ι := ι) (n := n)
    (L := L) (N := towerSize L N m) ho ho'
  obtain ⟨δ₁, hδ₁, hu⟩ := isDomainStepCritical_univ_zero_eq_coarseLogC (n := n) (L := L) (N := N)
    ho ho' ε₀ m hε₀ hε₀'
  obtain ⟨δ, ⟨crit₀, hmeas, hopen, himg, heq⟩, hδ⟩ := (hm.and (Ioo_mem_nhdsGT hδ₁)).exists
  refine ⟨δ, hδ.1, crit₀, hmeas, hopen, himg, heq, hex (m + 1 + 0) ε₀ m (by omega),
    fun crit hcrit W hW ↦ ?_⟩
  obtain ⟨X, hX, rfl⟩ := hW
  have hXδ : ‖X‖ < δ := (pi_norm_lt_iff hδ.1).2 fun l ↦ mem_ball_zero_iff.1 (hX l trivial)
  rw [Function.comp_apply, hu crit hcrit X (hXδ.trans hδ.2), heq X hXδ]

end StepZero

end LargeField

end LatticeGauge
