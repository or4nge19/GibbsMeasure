/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BalabanDomains
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverLiftChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.FrozenExterior
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TracelessUnitaryConj
public import GibbsMeasure.Mathlib.Analysis.Matrix.Pauli

/-!
# Criticality on a cover at depths zero and one

At depth `K = 0` with first domain the torus, the mixed data read every link
(`LargeField.mem_retainedBonds_zero_of_eq_univ`), so they determine the field
(`LargeField.mixedData_injective_of_eq_univ`), every field of the class is critical in its fibre
(`isCriticalConfiguration_of_injective`), and the submersion premise of
`LargeField.isCriticalConfiguration_comp_torusReduce` holds: the data in the exponential chart
`x ↦ exp (i x l) U(l)` have the strict derivative `x ↦ i x l U(l)`, whose logarithmic part is
the adjoint action `x ↦ U(l)⋆ x U(l)`, onto
(`LargeField.exists_hasStrictFDerivAt_mixedData_zero`).

* `LargeField.isCriticalConfiguration_comp_torusReduce_zero`: the criticality lift at depth `0`.
* `LargeField.isCriticalConfiguration_comp_torusReduce_witness`,
  `LargeField.exists_minimal_critical_unique_of_torusReduce_of_hasStrictFDerivAt_witness`: the
  joint witnesses of the two reductions of `LargeField.CoverLiftChart` at `SU(2)`, at a
  non-constant pure gauge with a value outside the centraliser of `σ₁`, on the cover
  `(ℤ/4)² → (ℤ/2)²`.
* `LargeField.isCriticalConfiguration_comp_torusReduce_truncatedDomains_witness` uses that
  field on the same finest tori with a genuine averaging step and a retained coarse bond.
-/

@[expose] public section

open Filter Topology Finset Matrix.specialUnitaryGroup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- **A configuration determined by its data is critical**: for an injective data map `M` the
fibre of `M U` is `{U}`, so every curve in it is constant near `0`. -/
theorem isCriticalConfiguration_of_injective {C D E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (j : C → E) (S : C → ℝ) {M : C → D} {R : Set C} {U : C}
    (hM : Function.Injective M) (hU : U ∈ R) : IsCriticalConfiguration j S M R (M U) U := by
  refine ⟨hU, rfl, fun γ _ hev _ ↦ ?_⟩
  have h : (fun t ↦ S (γ t)) =ᶠ[𝓝 0] fun _ ↦ S U :=
    hev.mono fun t ht ↦ congrArg S (hM ht.2)
  exact (hasDerivAt_const (0 : ℝ) (S U)).congr_of_eventuallyEq h

/-- **A configuration determined by its data is minimal** in the fibre of its data. -/
theorem isMinimalConfiguration_of_injective {C D : Type*} (S : C → ℝ) {M : C → D} {R : Set C}
    {U : C} (hM : Function.Injective M) (hU : U ∈ R) : IsMinimalConfiguration S M R (M U) U :=
  ⟨hU, rfl, fun _ _ hU' ↦ (congrArg S (hM hU')).ge⟩

open Abelian

namespace LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- **At depth `0` every bond is retained** by domains whose first one is the torus: every site
has the layer `0`, so it lies in `Λ_0` and in no further domain. -/
theorem mem_retainedBonds_zero_of_eq_univ {Ω : ℕ → Finset (ι → ZMod (towerSize L N 0))}
    (h0 : Ω 0 = univ) (i : Fin (0 + 1)) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    b ∈ retainedBonds L N 0 Ω i := by
  obtain ⟨_ | _, hi⟩ := i
  · have hs (z : ι → ZMod (towerSize L N 0)) : z ∈ levelSites L N 0 Ω 0 :=
      Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨h0 ▸ Finset.mem_univ z,
        Nat.le_zero.1 (Multiscale.layer_le 0 Ω z)⟩, towerIndex_self z⟩
    have hn (z : ι → ZMod (towerSize L N 0)) : z ∉ levelInnerSites L N 0 Ω 0 := by
      rw [levelInnerSites_zero]
      exact Finset.notMem_empty z
    exact mem_retainedBonds.2 ⟨Or.inl (hs _), hn _, hn _⟩
  · exact absurd hi (by omega)

/-- **At depth `0` the mixed data determine the field**, for domains whose first one is the torus:
they read every link. -/
theorem mixedData_injective_of_eq_univ {Ω : ℕ → Finset (ι → ZMod (towerSize L N 0))}
    (h0 : Ω 0 = univ) :
    Function.Injective (mixedData Ω : LevelField ι n L N 0 → MixedField ι n L N 0 Ω) := by
  intro W W' h
  funext l
  have h' := congrFun (congrFun h 0) ⟨l, mem_retainedBonds_zero_of_eq_univ h0 0 l⟩
  change finestAverage L N 0 W l = finestAverage L N 0 W' l at h'
  rwa [finestAverage_self_apply, finestAverage_self_apply] at h'

omit [NeZero N] in
/-- **A pure gauge lies in the class of every positive threshold**: `gaugeTransform u 1` has flat
plaquettes and vanishing `D⋆ ∂U`. -/
theorem gaugeTransform_one_mem_preimage_domainRegularSet {m : ℕ}
    (u : (ι → ZMod (towerSize L N m)) → Matrix.specialUnitaryGroup n ℂ) {e : ℝ} (he : 0 < e)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N m))) (k : ℕ)
    (Y : Set (ι → ZMod (towerSize L N m))) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 ∈
      (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
        Ω k Y).preimage toUnitaryLevelField := by
  have h1 : toUnitaryLevelField (1 : LevelField ι n L N m) = 1 := funext fun _ ↦ map_one _
  have h2 := one_mem_domainRegularSet (Pi.single · 1)
    (S := plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
    (fun l ↦ plaquetteDivergence_one (Pi.single · 1) 1 l) (NeZero.pos L) Ω k Y
    (ε := fun _ ↦ e) (εl := fun _ ↦ e) (fun _ _ ↦ he) (fun _ _ ↦ he)
  have h3 := (gaugeTransform_mem_domainRegularSet_iff (Pi.single · 1)
    (fun v V l ↦ norm_plaquetteDivergence_gaugeTransform (Pi.single · 1) 1 v V l)
    (Matrix.specialUnitaryGroup.toUnitary ∘ u) 1).2 h2
  rw [Set.mem_preimage, toUnitaryLevelField_gaugeTransform, h1]
  exact h3

/-- **The submersion property of the data at depth `0`**: for domains whose first one is the
torus, the data of the exponential chart `x ↦ (exp (i x l) U(l))_l` have a strict derivative `D₀`
at `0` whose logarithmic part at the data `V` of `U` is onto. The proof takes
`D₀ x i b = i x(b) U(b)`, whose logarithmic part is the adjoint action `x ↦ U(b)⋆ x(b) U(b)`. -/
theorem exists_hasStrictFDerivAt_mixedData_zero {Ω : ℕ → Finset (ι → ZMod (towerSize L N 0))}
    (h0 : Ω 0 = univ) (U : LevelField ι n L N 0) {V : MixedField ι n L N 0 Ω}
    (hV : ∀ i b, V i b = mixedData Ω U i b) :
    ∃ D₀ : (LatticeLink (ι → ZMod (towerSize L N 0)) ι → Matrix.tracelessSelfAdjoint n) →L[ℝ]
        ((i : Fin (0 + 1)) → ↥(retainedBonds L N 0 Ω i) → Matrix n n ℂ),
      HasStrictFDerivAt (fun (x : LatticeLink (ι → ZMod (towerSize L N 0)) ι →
          Matrix.tracelessSelfAdjoint n) i b ↦
        (mixedData Ω (fun l ↦ expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U l) i b :
          Matrix n n ℂ)) D₀ 0 ∧
      Function.Surjective fun (x : LatticeLink (ι → ZMod (towerSize L N 0)) ι →
          Matrix.tracelessSelfAdjoint n) (i : Fin (0 + 1)) b ↦
        Matrix.tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ) ((-Complex.I) •
          (star (V i b : Matrix n n ℂ) * D₀ x i b))) := by
  let ℓ : (i : Fin (0 + 1)) → ↥(retainedBonds L N 0 Ω i) →
      LatticeLink (ι → ZMod (towerSize L N 0)) ι := fun i b ↦
    cast (congrArg (fun j ↦ LatticeLink (ι → ZMod (towerSize L N j)) ι) (Fin.val_eq_zero i)) b.1
  have hℓ (i : Fin (0 + 1)) (b : ↥(retainedBonds L N 0 Ω i)) (W : LevelField ι n L N 0) :
      mixedData Ω W i b = W (ℓ i b) := by
    obtain ⟨_ | _, hi⟩ := i
    · exact finestAverage_self_apply W b.1
    · exact absurd hi (by omega)
  let R : (LatticeLink (ι → ZMod (towerSize L N 0)) ι → Matrix n n ℂ) →L[ℝ]
      ((i : Fin (0 + 1)) → ↥(retainedBonds L N 0 Ω i) → Matrix n n ℂ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun b ↦ ContinuousLinearMap.proj (ℓ i b)
  let D : (LatticeLink (ι → ZMod (towerSize L N 0)) ι → Matrix.tracelessSelfAdjoint n) →L[ℝ]
      (LatticeLink (ι → ZMod (towerSize L N 0)) ι → Matrix n n ℂ) :=
    ContinuousLinearMap.pi fun l ↦ ((ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip
      (U l : Matrix n n ℂ)).comp ((Complex.I • (Matrix.tracelessSelfAdjoint n).subtypeL).comp
        (ContinuousLinearMap.proj l))
  have hD (x : LatticeLink (ι → ZMod (towerSize L N 0)) ι → Matrix.tracelessSelfAdjoint n)
      (i : Fin (0 + 1)) (b : ↥(retainedBonds L N 0 Ω i)) :
      R.comp D x i b = (Complex.I • (x (ℓ i b) : Matrix n n ℂ)) * (U (ℓ i b) : Matrix n n ℂ) :=
    rfl
  refine ⟨R.comp D, ?_, fun y ↦ ?_⟩
  · have hfun : (fun (x : LatticeLink (ι → ZMod (towerSize L N 0)) ι →
          Matrix.tracelessSelfAdjoint n) i b ↦
        (mixedData Ω (fun l ↦ expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U l) i b :
          Matrix n n ℂ)) = R ∘ fun x l ↦
        ((expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U l :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) := by
      funext x i b
      rw [hℓ]
      rfl
    rw [hfun]
    exact R.hasStrictFDerivAt.comp 0 (hasStrictFDerivAt_coe_expTracelessPart_mul_zero U)
  · refine ⟨fun l ↦ Matrix.tracelessUnitaryConj (toUnitary (U l))
      (y 0 ⟨l, mem_retainedBonds_zero_of_eq_univ h0 0 l⟩), ?_⟩
    funext i b
    dsimp only
    rw [hD, hV, hℓ]
    refine (Matrix.tracelessPart_selfAdjointPartL_neg_I_smul_star_mul_I_smul_mul
      (toUnitary (U (ℓ i b))) _).trans ?_
    rw [Matrix.tracelessUnitaryConj_star_apply]
    obtain ⟨_ | _, hi⟩ := i
    · rfl
    · exact absurd hi (by omega)

/-- **The criticality lift along a cover at depth `0`**: for domains whose first one is the torus,
a field `U` of the class is critical in the fibre of its data, and so is its pull-back to the
cover: `isCriticalConfiguration_comp_torusReduce` applies, with its submersion premise given by
`exists_hasStrictFDerivAt_mixedData_zero`. -/
theorem isCriticalConfiguration_comp_torusReduce_zero {M P : ℕ} [NeZero P] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N 0))} (hNP : N ∣ P)
    (hΩ : IsDomainSequence L N 0 M ϱ Ω) (h0 : Ω 0 = univ) (k : ℕ) (e : ℝ)
    {U : LevelField ι n L N 0}
    (hU : U ∈ (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
        Ω k Set.univ).preimage toUnitaryLevelField) :
    IsCriticalConfiguration (fun (W : LevelField ι n L N 0) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L N 0)))) (mixedData Ω)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
          Ω k Set.univ).preimage toUnitaryLevelField) (mixedData Ω U) U ∧
      IsCriticalConfiguration (fun (W : LevelField ι n L P 0) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L P 0))))
        (mixedData (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP 0) · ∈ Ω j)))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ e) (fun _ ↦ e)
          (fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP 0) · ∈ Ω j)) k
          Set.univ).preimage toUnitaryLevelField)
        (pullbackMixedField hNP hΩ (mixedData Ω U))
        (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize hNP 0) l.site, l.dir⟩) := by
  have hU' := isCriticalConfiguration_of_injective (fun (W : LevelField ι n L N 0) l ↦
    (W l : Matrix n n ℂ)) (domainWilsonAction (Set.univ : Set (ι → ZMod (towerSize L N 0))))
    (mixedData_injective_of_eq_univ (n := n) h0) hU
  have h0' : univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP 0) · ∈ Ω 0) = univ := by
    rw [h0]
    exact Finset.filter_true_of_mem fun x _ ↦ Finset.mem_univ _
  exact ⟨hU', isCriticalConfiguration_comp_torusReduce hNP hΩ k (mixedData Ω U) e hU'
    (exists_hasStrictFDerivAt_mixedData_zero
      (Ω := fun j ↦ univ.filter (torusReduce ι (towerSize_dvd_towerSize hNP 0) · ∈ Ω j)) h0'
      (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize hNP 0) l.site, l.dir⟩)
      fun i b ↦ (mixedData_comp_torusReduce hNP hΩ U i b).symm)⟩

/-- **A non-constant pure gauge of `SU(2)` with a value outside the centraliser of `σ₁`**, on the
torus `(ℤ/2)²` at depth `0`: the gauge `g x = 1` for `x₀ = 0` and `g x = iσ₃` otherwise. -/
theorem exists_gaugeTransform_one_not_commute :
    ∃ U : LevelField (Fin 2) (Fin 2) 2 2 0,
      (∃ g, U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g 1) ∧
      U ⟨0, 1⟩ = 1 ∧
      ¬ Commute (U ⟨Pi.single 0 1, 0⟩ : Matrix (Fin 2) (Fin 2) ℂ) (Matrix.pauli 0) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      (σ : Matrix (Fin 2) (Fin 2) ℂ) = Complex.I • Matrix.pauli 2 :=
    ⟨Matrix.pauliChar 2 (Real.pi / 2), by
      simp only [Matrix.coe_pauliChar, Real.cos_pi_div_two, Real.sin_pi_div_two,
        Complex.ofReal_zero, Complex.ofReal_one, zero_smul, zero_add, one_smul]⟩
  obtain ⟨g, hg⟩ : ∃ g : (Fin 2 → ZMod (towerSize 2 2 0)) → Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∀ x, g x = if x 0 = 0 then 1 else σ := ⟨_, fun _ ↦ rfl⟩
  have h₁ : (Pi.single (0 : Fin 2) (1 : ZMod (towerSize 2 2 0)) :
      Fin 2 → ZMod (towerSize 2 2 0)) 0 ≠ 0 := by
    rw [Pi.single_eq_same]
    change (1 : ZMod 2) ≠ 0
    decide
  have h₂ : (Pi.single (0 : Fin 2) (1 : ZMod (towerSize 2 2 0)) + Pi.single 0 1 :
      Fin 2 → ZMod (towerSize 2 2 0)) 0 = 0 := by
    rw [Pi.add_apply, Pi.single_eq_same]
    change (1 + 1 : ZMod 2) = 0
    decide
  have h₃ : ((0 : Fin 2 → ZMod (towerSize 2 2 0)) + Pi.single 1 1 :
      Fin 2 → ZMod (towerSize 2 2 0)) 0 = 0 := by
    rw [Pi.add_apply, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, Pi.zero_apply]
  have e₀ : g 0 = 1 := by rw [hg]; exact ite_eq_left rfl
  have e₁ : g (Pi.single 0 1) = σ := by rw [hg]; exact ite_eq_right h₁
  have e₂ : g (Pi.single 0 1 + Pi.single 0 1) = 1 := by rw [hg]; exact ite_eq_left h₂
  have e₃ : g (0 + Pi.single 1 1) = 1 := by rw [hg]; exact ite_eq_left h₃
  refine ⟨gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g 1, ⟨g, rfl⟩,
    ?_, ?_⟩
  · change g 0 * 1 * (g (0 + Pi.single 1 1))⁻¹ = 1
    rw [e₀, e₃, mul_one, inv_one, mul_one]
  · have hU : ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g 1
        ⟨Pi.single 0 1, 0⟩ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          Complex.I • Matrix.pauli 2 := by
      change ((g (Pi.single 0 1) * 1 * (g (Pi.single 0 1 + Pi.single 0 1))⁻¹ :
        Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = _
      rw [e₁, e₂, mul_one, inv_one, mul_one, hσ]
    rw [hU]
    intro hc
    have h01 : Complex.I = -Complex.I := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.pauli] using congrFun (congrFun hc.eq 0) 1
    have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination h01
    simp [Complex.I_ne_zero] at h2

/-! ### The joint witnesses at `SU(2)` -/

local notation "Ω₂" =>
  truncatedDomains (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 2 0)))) 0
local notation "h₂₄" => (by norm_num : (2 : ℕ) ∣ 4)
local notation "hΩ₂" =>
  isDomainSequence_truncatedDomains (isDomainSequence_univ (ι := Fin 2) (L := 2) (N := 2) 0 1 8) 0
local notation "π₂₄" => torusReduce (Fin 2) (towerSize_dvd_towerSize h₂₄ 0)

/-- **Joint witness of `isCriticalConfiguration_comp_torusReduce`** at `SU(2)`, depth `0`, on the
cover `(ℤ/4)² → (ℤ/2)²` (`L = 2`, the domains `truncatedDomains (fun _ ↦ univ) 0`, threshold `1`):
a pure gauge `U` with `U⟨0, e₁⟩ = 1` and `U⟨e₀, e₀⟩ = iσ₃` is critical with its data, and so is
its pull-back (`isCriticalConfiguration_comp_torusReduce_zero`).

The noncentral value of `U` makes the conjugation in the derivative nontrivial. At this
depth the data determine the field, so criticality on the cover also follows directly from
`isCriticalConfiguration_of_injective`. -/
theorem isCriticalConfiguration_comp_torusReduce_witness :
    ∃ U : LevelField (Fin 2) (Fin 2) 2 2 0,
      (∃ g, U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g 1) ∧
      U ⟨0, 1⟩ = 1 ∧
      ¬ Commute (U ⟨Pi.single 0 1, 0⟩ : Matrix (Fin 2) (Fin 2) ℂ) (Matrix.pauli 0) ∧
      IsCriticalConfiguration
        (fun (W : LevelField (Fin 2) (Fin 2) 2 2 0) l ↦ (W l : Matrix (Fin 2) (Fin 2) ℂ))
        (domainWilsonAction (Set.univ : Set (Fin 2 → ZMod (towerSize 2 2 0)))) (mixedData Ω₂)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) 1) 2 (fun _ ↦ 1)
          (fun _ ↦ 1) Ω₂ 0 Set.univ).preimage toUnitaryLevelField) (mixedData Ω₂ U) U ∧
      IsCriticalConfiguration
        (fun (W : LevelField (Fin 2) (Fin 2) 2 4 0) l ↦ (W l : Matrix (Fin 2) (Fin 2) ℂ))
        (domainWilsonAction (Set.univ : Set (Fin 2 → ZMod (towerSize 2 4 0))))
        (mixedData (fun j ↦ univ.filter (π₂₄ · ∈ Ω₂ j)))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) 1) 2 (fun _ ↦ 1)
          (fun _ ↦ 1) (fun j ↦ univ.filter (π₂₄ · ∈ Ω₂ j)) 0 Set.univ).preimage
          toUnitaryLevelField)
        (pullbackMixedField h₂₄ hΩ₂ (mixedData Ω₂ U)) (fun l ↦ U ⟨π₂₄ l.site, l.dir⟩) := by
  obtain ⟨U, ⟨g, rfl⟩, h1, h2⟩ := exists_gaugeTransform_one_not_commute
  exact ⟨_, ⟨g, rfl⟩, h1, h2, isCriticalConfiguration_comp_torusReduce_zero h₂₄ hΩ₂
    (by simp [truncatedDomains]) 0 1
    (gaugeTransform_one_mem_preimage_domainRegularSet g one_pos _ 0 _)⟩

/-- **Joint witness of `exists_minimal_critical_unique_of_torusReduce_of_hasStrictFDerivAt`** at
the objects of `isCriticalConfiguration_comp_torusReduce_witness`, the window `0 < e` and
`e₁ = e₀ = 1`: the cover conclusion `hcov` (the pull-back of `U` is minimal, critical at every
threshold of the window and the only critical configuration of its fibre) and the submersion
premise `hsurj` (`exists_hasStrictFDerivAt_mixedData_zero` at every critical `U'`) hold together,
and the theorem gives a minimal configuration with the data of `U`.

Here `ϱ = 8 = 2 |ι| L`. At positive depth, the small-threshold lift on truncated domains
supplies the criticality premise of descent. The variational conclusion on the cover
remains a separate hypothesis. -/
theorem exists_minimal_critical_unique_of_torusReduce_of_hasStrictFDerivAt_witness :
    ∃ U : LevelField (Fin 2) (Fin 2) 2 2 0,
      (∃ g, U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g 1) ∧
      U ⟨0, 1⟩ = 1 ∧
      ¬ Commute (U ⟨Pi.single 0 1, 0⟩ : Matrix (Fin 2) (Fin 2) ℂ) (Matrix.pauli 0) ∧
      ∃ U' : LevelField (Fin 2) (Fin 2) 2 2 0,
        IsMinimalConfiguration
          (domainWilsonAction (Set.univ : Set (Fin 2 → ZMod (towerSize 2 2 0)))) (mixedData Ω₂)
          ((domainRegularSet (Pi.single · 1)
            (plaquetteDivergence (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) 1) 2
            (fun _ ↦ 1) (fun _ ↦ 1) Ω₂ 0 Set.univ).preimage toUnitaryLevelField)
          (mixedData Ω₂ U) U' := by
  obtain ⟨U, ⟨g, hg⟩, h1, h2⟩ := exists_gaugeTransform_one_not_commute
  have hmem (e : ℝ) (he : 0 < e) : U ∈ (domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) 1) 2 (fun _ ↦ e)
      (fun _ ↦ e) Ω₂ 0 Set.univ).preimage toUnitaryLevelField := by
    rw [hg]
    exact gaugeTransform_one_mem_preimage_domainRegularSet g he _ 0 _
  have h0 : Ω₂ 0 = univ := by simp [truncatedDomains]
  have h0' : univ.filter (π₂₄ · ∈ Ω₂ 0) = univ := by
    rw [h0]
    exact Finset.filter_true_of_mem fun x _ ↦ Finset.mem_univ _
  have hinj := mixedData_injective_of_eq_univ (n := Fin 2)
    (Ω := fun j ↦ univ.filter (π₂₄ · ∈ Ω₂ j)) h0'
  have hP : pullbackMixedField h₂₄ hΩ₂ (mixedData Ω₂ U) =
      mixedData (fun j ↦ univ.filter (π₂₄ · ∈ Ω₂ j)) (fun l ↦ U ⟨π₂₄ l.site, l.dir⟩) :=
    funext fun i ↦ funext fun b ↦ (mixedData_comp_torusReduce h₂₄ hΩ₂ U i b).symm
  refine ⟨U, ⟨g, hg⟩, h1, h2, (exists_minimal_critical_unique_of_torusReduce_of_hasStrictFDerivAt
    h₂₄ hΩ₂ h0 (by norm_num) 0 (mixedData Ω₂ U) (Win := fun e ↦ 0 < e) (e₁ := 1) (e₀ := 1)
    one_pos ?_ ?_).imp fun _ h ↦ h.1⟩
  · refine ⟨fun l ↦ U ⟨π₂₄ l.site, l.dir⟩, ?_, fun e he ↦
      ⟨(isCriticalConfiguration_comp_torusReduce_zero h₂₄ hΩ₂ h0 0 e (hmem e he)).2,
        fun W' hW' ↦ ⟨1, fun _ _ _ _ ↦ rfl, ?_⟩⟩⟩
    · rw [hP]
      exact isMinimalConfiguration_of_injective _ hinj
        ((mem_preimage_domainRegularSet_comp_torusReduce_iff h₂₄ _ 0 1 U).2 (hmem 1 one_pos))
    · rw [gaugeTransform_one]
      exact hinj (hW'.2.1.trans hP)
  · exact fun e _ U' hU' ↦ exists_hasStrictFDerivAt_mixedData_zero
      (Ω := fun j ↦ univ.filter (π₂₄ · ∈ Ω₂ j)) h0' (fun l ↦ U' ⟨π₂₄ l.site, l.dir⟩)
      fun i b ↦ by
        rw [← hU'.2.1]
        exact (mixedData_comp_torusReduce h₂₄ hΩ₂ U' i b).symm

/-! ### A nonconstant pure gauge through one averaging step -/

local notation "Ω₁" =>
  truncatedDomains (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 1 1)))) 1
local notation "h₁₂" => (one_dvd (2 : ℕ))
local notation "hΩ₁" =>
  isDomainSequence_truncatedDomains (isDomainSequence_univ (ι := Fin 2) (L := 2) (N := 1) 1 1 8) 1
local notation "π₁₂" => torusReduce (Fin 2) (towerSize_dvd_towerSize (L := 2) h₁₂ 1)

/-- The lift on a proper cover at positive depth, with a retained coarse row. Here the base
has `L N = 2` and both ends of each coarse bond coincide. The same nonconstant pure gauge
as in the depth-zero witness minimises the action at every positive threshold. -/
theorem isCriticalConfiguration_comp_torusReduce_truncatedDomains_witness :
    (⟨0, 0⟩ : LatticeLink (Fin 2 → ZMod (towerSize 2 1 0)) (Fin 2)) ∈
      retainedBonds 2 1 1 Ω₁ 0 ∧
    ∃ U : LevelField (Fin 2) (Fin 2) 2 1 1,
      (∃ g, U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g 1) ∧
      U ⟨0, 1⟩ = 1 ∧
      ¬ Commute (U ⟨Pi.single 0 1, 0⟩ : Matrix (Fin 2) (Fin 2) ℂ) (Matrix.pauli 0) ∧
      ∃ e₀ > 0, ∀ e : ℝ, 0 < e → e ≤ e₀ →
      IsCriticalConfiguration
        (fun (W : LevelField (Fin 2) (Fin 2) 2 1 1) l ↦ (W l : Matrix (Fin 2) (Fin 2) ℂ))
        (domainWilsonAction (Set.univ : Set (Fin 2 → ZMod (towerSize 2 1 1)))) (mixedData Ω₁)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) 1) 2 (fun _ ↦ e)
          (fun _ ↦ e) Ω₁ 1 Set.univ).preimage toUnitaryLevelField) (mixedData Ω₁ U) U ∧
      IsCriticalConfiguration
        (fun (W : LevelField (Fin 2) (Fin 2) 2 2 1) l ↦ (W l : Matrix (Fin 2) (Fin 2) ℂ))
        (domainWilsonAction (Set.univ : Set (Fin 2 → ZMod (towerSize 2 2 1))))
        (mixedData (fun j ↦ univ.filter (π₁₂ · ∈ Ω₁ j)))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) 1) 2 (fun _ ↦ e)
          (fun _ ↦ e) (fun j ↦ univ.filter (π₁₂ · ∈ Ω₁ j)) 1 Set.univ).preimage
          toUnitaryLevelField)
        (pullbackMixedField h₁₂ hΩ₁ (mixedData Ω₁ U)) (fun l ↦ U ⟨π₁₂ l.site, l.dir⟩) := by
  refine ⟨mem_retainedBonds_truncatedDomains_univ (K := 1) (m := 0) (by omega) _, ?_⟩
  obtain ⟨U, ⟨g, hg⟩, h1, h2⟩ := exists_gaugeTransform_one_not_commute
  obtain ⟨e₀, he₀, H⟩ := exists_isCriticalConfiguration_comp_torusReduce_truncatedDomains
    (ι := Fin 2) (n := Fin 2) (L := 2) le_rfl
  refine ⟨U, ⟨g, hg⟩, h1, h2, e₀, he₀, fun e he he' ↦ ?_⟩
  suffices hc : IsCriticalConfiguration
      (fun (W : LevelField (Fin 2) (Fin 2) 2 1 1) l ↦ (W l : Matrix (Fin 2) (Fin 2) ℂ))
      (domainWilsonAction (Set.univ : Set (Fin 2 → ZMod (towerSize 2 1 1)))) (mixedData Ω₁)
      ((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix (Fin 2) (Fin 2) ℂ) (Pi.single · 1) 1) 2 (fun _ ↦ e)
        (fun _ ↦ e) Ω₁ 1 Set.univ).preimage toUnitaryLevelField) (mixedData Ω₁ U) U from
    ⟨hc, H h₁₂ (isDomainSequence_univ (ι := Fin 2) (L := 2) (N := 1) 1 1 8)
      (by norm_num) 1 le_rfl _ e he' U hc⟩
  obtain ⟨S, hS, hSU⟩ := exists_differentiable_domainWilsonAction (ι := Fin 2) (n := Fin 2)
    (L := 2) (N := 1) (m := 1) Set.univ
  rw [hg]
  refine IsMinimalConfiguration.isCriticalConfiguration hSU (hS _)
    ⟨gaugeTransform_one_mem_preimage_domainRegularSet (L := 2) (N := 1) (m := 1) g he Ω₁ 1 _,
      rfl, fun W _ _ ↦ ?_⟩
  have hflat := domainWilsonAction_gaugeTransform (ι := Fin 2) (n := Fin 2)
    (L := 2) (N := 1) (m := 1) Set.univ g 1
  exact (hflat.trans (domainWilsonAction_one _)).le.trans (domainWilsonAction_nonneg _ W)

end LargeField

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.isCriticalConfiguration_of_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isCriticalConfiguration_of_injective

/-- info:
'LatticeGauge.isMinimalConfiguration_of_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isMinimalConfiguration_of_injective

/-- info:
'LatticeGauge.LargeField.mem_retainedBonds_zero_of_eq_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.LargeField in
#print axioms mem_retainedBonds_zero_of_eq_univ

/-- info:
'LatticeGauge.LargeField.mixedData_injective_of_eq_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.LargeField in
#print axioms mixedData_injective_of_eq_univ

/-- info:
'LatticeGauge.LargeField.gaugeTransform_one_mem_preimage_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.LargeField in
#print axioms gaugeTransform_one_mem_preimage_domainRegularSet

/-- info:
'LatticeGauge.LargeField.exists_hasStrictFDerivAt_mixedData_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.LargeField in
#print axioms exists_hasStrictFDerivAt_mixedData_zero

/-- info:
'LatticeGauge.LargeField.isCriticalConfiguration_comp_torusReduce_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.LargeField in
#print axioms isCriticalConfiguration_comp_torusReduce_zero

/-- info:
'LatticeGauge.LargeField.exists_gaugeTransform_one_not_commute'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.LargeField in
#print axioms exists_gaugeTransform_one_not_commute

/-- info:
'LatticeGauge.LargeField.isCriticalConfiguration_comp_torusReduce_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.LargeField in
#print axioms isCriticalConfiguration_comp_torusReduce_witness

/-- info:
'LatticeGauge.LargeField.exists_minimal_critical_unique_of_torusReduce_of_hasStrictFDerivAt_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.LargeField in
#print axioms exists_minimal_critical_unique_of_torusReduce_of_hasStrictFDerivAt_witness

/-- info:
'LatticeGauge.LargeField.isCriticalConfiguration_comp_torusReduce_truncatedDomains_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.LargeField in
#print axioms isCriticalConfiguration_comp_torusReduce_truncatedDomains_witness
