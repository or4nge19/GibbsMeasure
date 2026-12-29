/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryTestCovariance

/-!
# Gauge covariance of the minimal orbits and of the density tests

`YM3/YM3_main.tex` (upstream `5d883a6`), §history-tests-proof, L33937–33950 ("We also need
covariance of the tests"): "Gauge transformation maps the defining critical orbit to that of the
transformed datum: it preserves the constraints, criticality and the curvature and current bounds,
and conjugates the residual groups. [...] plaquette norms are unchanged. The gauge transformations
are homeomorphisms, so they also preserve the stable domains."

The critical configurations of a region sequence `Ω` live on the inner bare bonds of `Ω₀`
(`criticalClass` requires `U b = 1` off them); a gauge transform does not preserve that
convention, so the transformed configuration is cut off again (`Set.mulIndicator` of the inner
bonds, written `cut` below; `InnerLocality`). With that convention:

* `IsStablyDefinedAt.of_homeomorph`, `isStablyDefinedAt_homeomorph_iff`, `gaugeHomeomorph`: a
  homeomorphism which maps a domain to itself and intertwines a partial map with a continuous map
  preserves stable definedness (L33588–33591), and gauge transformations are homeomorphisms.
* `datumGaugeTransform L N K u V`: the gauge transform of a datum on a row family, at the finest
  lifts of the end points of its rows; `datumGaugeTransform_finestAverage`: the datum map
  `U ↦ (M^{K-i} U)|_{rows}` is covariant for covariant one-step maps.
* `exists_mem_links_of_mem_pathLinks_stapleWord`, `current_congr_of_mem_links`: the current at a
  link reads only the links of the plaquettes through it.
* `gaugeTransform_mem_reducedCriticalSet` (the constraints and criticality),
  `mulIndicator_gaugeTransform_mem_localRegularSet_iff` (the curvature and current bounds),
  `mulIndicator_gaugeTransform_mem_criticalClass`: `U ∈ 𝒞(𝐁, V; r)` gives
  `cut(U^u) ∈ 𝒞(𝐁, u·V; r)`, for covariant two-block-local one-step maps and a region sequence
  whose reduced rows have their two-block links inner (`hblk`, which holds for separated towers,
  `mem_innerBonds_of_isSeparatedTower`); `criticalClass_datumGaugeTransform`: the critical class
  of the transformed datum is the image of the critical class.
* `residualOrbit_mulIndicator_gaugeTransform`: the residual orbits are mapped to residual orbits
  (the residual group is conjugated); `IsMinimalOrbit.datumGaugeTransform`,
  `isMinimalOrbit_datumGaugeTransform_iff`: the minimal orbit of the transformed datum exists iff
  that of the datum does.
* `ConstructionData.maxCurvature_mulIndicator_gaugeTransform`: the curvature on `S ⊆ Ω₀` is
  unchanged.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### Stably defined maps under homeomorphisms -/

namespace LargeField

section Stable

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **A homeomorphism transports stable definedness** (YM3_main.tex L33948–33949: "The gauge
transformations are homeomorphisms, so they also preserve the stable domains"): if `φ` maps no
point outside the domain into it and `f ∘ φ⁻¹ = T ∘ f` on the domain for a continuous `T`, then
`f` is stably defined at `x` once it is at `φ x`. -/
theorem IsStablyDefinedAt.of_homeomorph (φ : X ≃ₜ X) {dom : Set X} {f : X → Y} {x : X}
    (hdom : ∀ y, φ y ∈ dom → y ∈ dom) {T : Y → Y} (hT : Continuous T)
    (hf : ∀ z ∈ dom, f (φ.symm z) = T (f z)) (h : IsStablyDefinedAt dom f (φ x)) :
    IsStablyDefinedAt dom f x := by
  obtain ⟨O, hO, hxO, hOd, hfO⟩ := h
  refine ⟨φ ⁻¹' O, hO.preimage φ.continuous, hxO, fun y hy ↦ hdom y (hOd hy), ?_⟩
  refine (hT.comp_continuousOn (hfO.comp φ.continuous.continuousOn fun _ hy ↦ hy)).congr
    fun y hy ↦ ?_
  have h1 := hf (φ y) (hOd hy)
  rw [Homeomorph.symm_apply_apply] at h1
  exact h1

/-- **Stable definedness is invariant under a homeomorphism preserving the domain and
intertwining the map with continuous maps** (L33948–33949). -/
theorem isStablyDefinedAt_homeomorph_iff (φ : X ≃ₜ X) {dom : Set X} {f : X → Y} {x : X}
    (hdom : ∀ y, φ y ∈ dom ↔ y ∈ dom) {T T' : Y → Y} (hT : Continuous T) (hT' : Continuous T')
    (hf : ∀ z ∈ dom, f (φ z) = T (f z)) (hf' : ∀ z ∈ dom, f (φ.symm z) = T' (f z)) :
    IsStablyDefinedAt dom f (φ x) ↔ IsStablyDefinedAt dom f x := by
  refine ⟨IsStablyDefinedAt.of_homeomorph φ (fun y ↦ (hdom y).1) hT' hf', fun h ↦ ?_⟩
  refine IsStablyDefinedAt.of_homeomorph φ.symm (fun y hy ↦ ?_) hT (fun z hz ↦ ?_) ?_
  · have h1 := (hdom (φ.symm y)).2 hy
    rwa [Homeomorph.apply_symm_apply] at h1
  · rw [Homeomorph.symm_symm]
    exact hf z hz
  · rwa [Homeomorph.symm_apply_apply]

end Stable

end LargeField

/-! ### Gauge transformations are homeomorphisms -/

section GaugeHomeomorph

variable {Lk S G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]

/-- **A gauge transformation is a homeomorphism of the configuration space** (YM3_main.tex
L33948: "The gauge transformations are homeomorphisms"), with inverse the gauge transformation by
`u⁻¹`. -/
def gaugeHomeomorph (src tgt : Lk → S) (u : S → G) : (Lk → G) ≃ₜ (Lk → G) where
  toFun := gaugeTransform src tgt u
  invFun := gaugeTransform src tgt u⁻¹
  left_inv U := gaugeTransform_inv_gaugeTransform src tgt u U
  right_inv U := by rw [← gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one]
  continuous_toFun := continuous_pi fun l ↦
    (continuous_const.mul (continuous_apply l)).mul continuous_const
  continuous_invFun := continuous_pi fun l ↦
    (continuous_const.mul (continuous_apply l)).mul continuous_const

@[simp]
theorem gaugeHomeomorph_apply (src tgt : Lk → S) (u : S → G) (U : Lk → G) :
    gaugeHomeomorph src tgt u U = gaugeTransform src tgt u U :=
  rfl

@[simp]
theorem gaugeHomeomorph_symm_apply (src tgt : Lk → S) (u : S → G) (U : Lk → G) :
    (gaugeHomeomorph src tgt u).symm U = gaugeTransform src tgt u⁻¹ U :=
  rfl

end GaugeHomeomorph

/-! ### The current reads the plaquettes through its link -/

section Staple

variable {ι X A : Type*} [LinearOrder ι] [AddCommGroup X] [DecidableEq X] [CStarAlgebra A]
  {e : ι → X}

/-- **A staple of a link lies on a plaquette through the link**: for `ν ≠ μ`, every link of the
elementary loop from `x` along `μ` then `ν` (`stapleWord`) is a link of a plaquette which contains
`⟨x, μ⟩` (the square at `x` or at `x - e ν` spanned by `μ` and `ν`). -/
theorem exists_mem_links_of_mem_pathLinks_stapleWord {x : X} {μ ν : ι} (hμν : μ ≠ ν)
    (b : Bool) {m : LatticeLink X ι} (hm : m ∈ pathLinks e x (stapleWord μ ν b)) :
    ∃ p : LatticePlaquette X ι, (⟨x, μ⟩ : LatticeLink X ι) ∈ p.links e ∧ m ∈ p.links e := by
  cases b <;> rcases lt_or_gt_of_ne hμν with h | h <;>
    simp only [stapleWord, pathLinks, stepLink, stepTarget, List.mem_cons, List.not_mem_nil,
      or_false, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hm
  · refine ⟨⟨x - e ν, μ, ν, h⟩, ?_, ?_⟩
    · simp [LatticePlaquette.mem_links, LatticeLink.ext_iff]
    · rcases hm with rfl | rfl | rfl | rfl <;>
        simp [LatticePlaquette.mem_links, LatticeLink.ext_iff] <;> abel_nf <;> simp
  · refine ⟨⟨x - e ν, ν, μ, h⟩, ?_, ?_⟩
    · simp [LatticePlaquette.mem_links, LatticeLink.ext_iff]
    · rcases hm with rfl | rfl | rfl | rfl <;>
        simp [LatticePlaquette.mem_links, LatticeLink.ext_iff] <;> abel_nf <;> simp
  · refine ⟨⟨x, μ, ν, h⟩, ?_, ?_⟩
    · simp [LatticePlaquette.mem_links, LatticeLink.ext_iff]
    · rcases hm with rfl | rfl | rfl | rfl <;>
        simp [LatticePlaquette.mem_links, LatticeLink.ext_iff] <;> abel_nf <;> simp
  · refine ⟨⟨x, ν, μ, h⟩, ?_, ?_⟩
    · simp [LatticePlaquette.mem_links, LatticeLink.ext_iff]
    · rcases hm with rfl | rfl | rfl | rfl <;>
        simp [LatticePlaquette.mem_links, LatticeLink.ext_iff] <;> abel_nf <;> simp

variable [Fintype ι]

/-- **The current at a link reads only the links of the plaquettes through it** (YM3_main.tex
L30194: a bond is full when all incident plaquettes are inner; the current `J(U)(b)` is then
defined by the inner bonds): the staples along `ν ≠ μ` lie on such plaquettes
(`exists_mem_links_of_mem_pathLinks_stapleWord`), the degenerate staple along `μ` has holonomy
`1` (`pathHolonomy_stapleWord_self`). -/
theorem current_congr_of_mem_links (proj : A →L[ℂ] A) (ξ : ℝ)
    {U U' : LatticeLink X ι → unitary A} {l : LatticeLink X ι}
    (h : ∀ p : LatticePlaquette X ι, l ∈ p.links e → ∀ l' ∈ p.links e, U l' = U' l') :
    current e proj ξ U l = current e proj ξ U' l := by
  unfold current
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hν : l.dir = ν
  · subst hν
    rw [pathHolonomy_stapleWord_self e U, pathHolonomy_stapleWord_self e U']
  · rw [pathHolonomy_congr fun m hm ↦ by
      obtain ⟨p, hp, hmp⟩ := exists_mem_links_of_mem_pathLinks_stapleWord hν b hm
      exact h p hp m hmp]

end Staple

namespace LargeField

/-! ### The gauge transform of a datum -/

section Datum

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

variable (L N K) in
/-- **The gauge transform of a datum** on a row family (YM3_main.tex L33944–33945: "Gauge
transformation maps the defining critical orbit to that of the transformed datum"): the value on
the row `b` of level `i` is transformed by the bare gauge `u` at the finest lifts of the end points
of `b` (the points at which a gauge transformation of the finest field acts on its averages,
`finestAverage_gaugeTransform`). -/
noncomputable def datumGaugeTransform {R : RowFamily ι L N K}
    (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ)
    (V : (i : Fin (K + 1)) → ↥(R i) → Matrix.specialUnitaryGroup n ℂ) :
    (i : Fin (K + 1)) → ↥(R i) → Matrix.specialUnitaryGroup n ℂ :=
  fun i b ↦ u (towerLift L N K i b.1.site) * V i b *
    (u (towerLift L N K i (b.1.site + Pi.single b.1.dir 1)))⁻¹

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- **The inverse gauge undoes the gauge transform of a datum.** -/
theorem datumGaugeTransform_inv {R : RowFamily ι L N K}
    (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ)
    (V : (i : Fin (K + 1)) → ↥(R i) → Matrix.specialUnitaryGroup n ℂ) :
    datumGaugeTransform L N K u⁻¹ (datumGaugeTransform L N K u V) = V := by
  funext i b
  simp only [datumGaugeTransform, Pi.inv_apply]
  group

/-- **The datum map is gauge covariant** for covariant one-step maps `A` (YM3_main.tex
L33940–33941: `ℳ^j(U^ṽ) = (ℳ^j U)^{s_j}`; `finestAverage_gaugeTransform_of_covariant`): the
averages of `U^u` on the rows are the gauge transform of those of `U`. -/
theorem datumGaugeTransform_finestAverage
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    (R : RowFamily ι L N K) (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N K) :
    (fun (i : Fin (K + 1)) (b : ↥(R i)) ↦ finestAverage L N i
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) b.1 A) =
      datumGaugeTransform L N K u
        (fun (i : Fin (K + 1)) (b : ↥(R i)) ↦ finestAverage L N i U b.1 A) := by
  funext i b
  have h := congrFun
    (finestAverage_gaugeTransform_of_covariant hA (Nat.le_of_lt_succ i.2) u U) b.1
  simpa only [gaugeTransform_apply, Function.comp_apply, LatticeLink.target, datumGaugeTransform]
    using h

end Datum

/-! ### The critical class of a transformed datum -/

section Critical

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

/-- **The constraints and criticality are gauge covariant** (YM3_main.tex L33945–33946: gauge
transformation "preserves the constraints, criticality"): if `U` is critical over `V`, then `U^u`
is critical over `u·V` — the fibre is mapped to the fibre (`datumGaugeTransform_finestAverage`),
the curves through `U^u` are the transforms of the curves through `U` (a gauge transformation is
linear in the matrix coordinates of the links), and the action is invariant
(`domainWilsonAction_gaugeTransform`). -/
theorem gaugeTransform_mem_reducedCriticalSet {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    {V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ}
    (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ) {U : LevelField ι n L N K}
    (hU : U ∈ reducedCriticalSet L N K Ω A V) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈
      reducedCriticalSet L N K Ω A (datumGaugeTransform L N K u V) := by
  obtain ⟨-, hMV, hcrit⟩ := hU
  have hM := datumGaugeTransform_finestAverage hA (reducedRows L N K Ω)
  refine ⟨Set.mem_univ _, (hM u U).trans (congrArg _ hMV), fun γ hγ hev hd ↦ ?_⟩
  have hd' : DifferentiableAt ℝ (fun t l ↦ ((gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) u⁻¹ (γ t) l : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ)) 0 := by
    refine differentiableAt_pi.2 fun l ↦ ?_
    simp only [gaugeTransform_apply, Submonoid.coe_mul]
    exact ((differentiableAt_pi.1 hd l).const_mul _).mul_const _
  have key := hcrit (fun t ↦ gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) u⁻¹ (γ t))
    (by simp only [hγ, gaugeTransform_inv_gaugeTransform])
    (hev.mono fun t ht ↦ ⟨Set.mem_univ _, (hM u⁻¹ (γ t)).trans (by
      rw [show (fun (i : Fin (K + 1)) (b : ↥(reducedRows L N K Ω i)) ↦
          finestAverage L N i (γ t) b.1 A) = datumGaugeTransform L N K u V from ht.2,
        datumGaugeTransform_inv])⟩) hd'
  simpa only [domainWilsonAction_gaugeTransform] using key

/-- **The extension by the identity of a gauge transform keeps the curvature and current bounds
of `𝔘_k(𝐁, r)`** (YM3_main.tex L33946: gauge transformation preserves "the curvature and current
bounds"): the inner plaquettes and the full links read only inner bonds, and the plaquettes and
the current are conjugated (`plaquetteHolonomy_gaugeTransform`, `norm_current_gaugeTransform`). -/
theorem mulIndicator_gaugeTransform_mem_localRegularSet_iff (Ω : ℕ → Finset (BareSite ι L N K))
    {r : ℝ} (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n L N K) :
    (↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) ∈
        localRegularSet L N K Ω r ↔ U ∈ localRegularSet L N K Ω r := by
  set s := (↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι L N K) ι)) with hs
  set W := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U with hW
  have hU : ∀ l ∈ s, toUnitaryLevelField (s.mulIndicator W) l = toUnitaryLevelField W l :=
    fun l hl ↦ by simp only [toUnitaryLevelField, Set.mulIndicator_of_mem hl]
  have hlinks : ∀ p : LatticePlaquette (BareSite ι L N K) ι,
      p.corners (Pi.single · 1) ⊆ ↑(Ω 0) → ∀ l ∈ p.links (Pi.single · 1), l ∈ s :=
    fun p hp l hl ↦ Finset.mem_coe.2 ((mem_innerBonds _).2
      (endpoints_mem_of_mem_domainLinks ⟨p, hp, hl⟩))
  have hproj : ∀ (v : unitary (Matrix n n ℂ)) (a : Matrix n n ℂ),
      ContinuousLinearMap.id ℂ (Matrix n n ℂ) ((v : Matrix n n ℂ) * a * star (v : Matrix n n ℂ)) =
        v * ContinuousLinearMap.id ℂ (Matrix n n ℂ) a * star (v : Matrix n n ℂ) :=
    fun _ _ ↦ rfl
  simp only [localRegularSet, guardedRegularSet, Set.mem_ofPred_eq]
  refine and_congr (forall₂_congr fun p hp ↦ ?_) (forall₂_congr fun b hb ↦ ?_)
  · rw [plaquetteHolonomy_congr_of_links fun l hl ↦ hU l (hlinks p hp l hl), hW,
      toUnitaryLevelField_gaugeTransform, plaquetteHolonomy_gaugeTransform]
    have h1 := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one
      ((Matrix.specialUnitaryGroup.toUnitary ∘ u) p.site)⁻¹
      (plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p)
    rw [inv_inv] at h1
    rw [h1]
  · rw [current_congr_of_mem_links _ _ fun p hbp l hl ↦ hU l (hlinks p (hb p hbp) l hl), hW,
      toUnitaryLevelField_gaugeTransform, norm_current_gaugeTransform _ _ hproj]

/-- **A configuration of the critical class is its own extension by the identity.** -/
theorem mulIndicator_innerBonds_eq_of_mem_criticalClass {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    {V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ} {r : ℝ}
    {U : LevelField ι n L N K} (hU : U ∈ criticalClass L N K Ω A V r) :
    (↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator
      U = U := by
  funext b
  by_cases hb : b ∈ (↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι L N K) ι))
  · exact Set.mulIndicator_of_mem hb U
  · rw [Set.mulIndicator_of_notMem hb, hU.1 b fun h ↦ hb (by simpa [innerBonds] using h)]

/-- **Extending a gauge transform of an extension**: `cut((cut W)^a) = cut(W^a)`, so
`cut((cut(U^a))^b) = cut(U^{b a})` (`mulIndicator_gaugeTransform_mulIndicator`). -/
theorem mulIndicator_gaugeTransform_mulIndicator_gaugeTransform
    (Ω : ℕ → Finset (BareSite ι L N K)) (a b : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N K) :
    (↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) b
          ((↑(innerBonds (Pi.single · 1) (Ω 0)) :
            Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) a U))) =
      (↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (b * a) U) := by
  rw [mulIndicator_gaugeTransform_mulIndicator, gaugeTransform_mul]

/-- **Gauge transformation maps the critical class into the critical class of the transformed
datum** (YM3_main.tex L33944–33946), with the convention of the inner bonds: `U ∈ 𝒞(𝐁, V; r)`
gives `cut(U^u) ∈ 𝒞(𝐁, u·V; r)`, for covariant one-step maps `A` (`hA`) which read only the two
blocks of a bond (`hA₂`) and a region sequence whose reduced rows have their two-block links inner
(`hblk`; for a separated tower, `mem_innerBonds_of_isSeparatedTower`). -/
theorem mulIndicator_gaugeTransform_mem_criticalClass {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    (hA₂ : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι)
      (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    (hblk : ∀ (i : Fin (K + 1)) (c : ↥(reducedRows L N K Ω i))
      (l : LatticeLink (BareSite ι L N K) ι),
      (towerIndex L N K i l.site = c.1.site ∨
        towerIndex L N K i l.site = c.1.site + Pi.single c.1.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    {V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ} {r : ℝ}
    (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ) {U : LevelField ι n L N K}
    (hU : U ∈ criticalClass L N K Ω A V r) :
    (↑(innerBonds (Pi.single · 1) (Ω 0)) : Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) ∈
      criticalClass L N K Ω A (datumGaugeTransform L N K u V) r := by
  refine ⟨fun b hb ↦ Set.mulIndicator_of_notMem (fun h ↦ hb (by simpa [innerBonds] using h)) _,
    (mulIndicator_innerBonds_mem_reducedCriticalSet_iff_of_twoBlock hA₂ hblk).2
      (gaugeTransform_mem_reducedCriticalSet hA u hU.2.1),
    (mulIndicator_gaugeTransform_mem_localRegularSet_iff Ω u U).2 hU.2.2⟩

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- **The residual group is conjugated by a gauge transformation** (YM3_main.tex L33946:
gauge transformation "conjugates the residual groups"): `u w u⁻¹` is the identity off `Ω₀` and at
the nodes wherever `w` is. -/
theorem mul_mul_inv_mem_residualGaugeGroup {G : Type*} [Group G]
    {Ω : ℕ → Finset (BareSite ι L N K)}
    {R : (i : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N i)) ι)}
    {w : BareSite ι L N K → G} (hw : w ∈ residualGaugeGroup L N K G Ω R)
    (u : BareSite ι L N K → G) : u * w * u⁻¹ ∈ residualGaugeGroup L N K G Ω R := by
  rw [mem_residualGaugeGroup] at hw ⊢
  exact ⟨fun x hx ↦ by simp [hw.1 x hx], fun x hx ↦ by simp [hw.2 x hx]⟩

/-- **The residual orbits are mapped to residual orbits** (YM3_main.tex L33944–33946): the
residual orbit of `cut(U^u)` is the image under `W ↦ cut(W^u)` of the residual orbit of `U`, the
residual gauge `w` corresponding to `u⁻¹ w u`. -/
theorem residualOrbit_mulIndicator_gaugeTransform (Ω : ℕ → Finset (BareSite ι L N K))
    (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n L N K) :
    residualOrbit L N K Ω ((↑(innerBonds (Pi.single · 1) (Ω 0)) :
        Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)) =
      (fun W ↦ (↑(innerBonds (Pi.single · 1) (Ω 0)) :
        Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W)) ''
        residualOrbit L N K Ω U := by
  ext W
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨_, ⟨u⁻¹ * w * u, by simpa using mul_mul_inv_mem_residualGaugeGroup hw u⁻¹, rfl⟩, ?_⟩
    simp only
    rw [mulIndicator_gaugeTransform_mulIndicator_gaugeTransform,
      mulIndicator_gaugeTransform_mulIndicator_gaugeTransform,
      show u * (u⁻¹ * w * u) = w * u by group]
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨u * w * u⁻¹, mul_mul_inv_mem_residualGaugeGroup hw u, ?_⟩
    simp only
    rw [mulIndicator_gaugeTransform_mulIndicator_gaugeTransform,
      mulIndicator_gaugeTransform_mulIndicator_gaugeTransform,
      show u * w * u⁻¹ * u = u * w by group]

/-- **The critical class of the transformed datum is the image of the critical class**
(YM3_main.tex L33944–33946: "Gauge transformation maps the defining critical orbit to that of the
transformed datum"): `𝒞(𝐁, u·V; r) = {cut(U^u) : U ∈ 𝒞(𝐁, V; r)}`, under the premises of
`mulIndicator_gaugeTransform_mem_criticalClass` (the inverse gauge maps back,
`datumGaugeTransform_inv`, and a member of the class is its own extension). -/
theorem criticalClass_datumGaugeTransform {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    (hA₂ : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι)
      (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    (hblk : ∀ (i : Fin (K + 1)) (c : ↥(reducedRows L N K Ω i))
      (l : LatticeLink (BareSite ι L N K) ι),
      (towerIndex L N K i l.site = c.1.site ∨
        towerIndex L N K i l.site = c.1.site + Pi.single c.1.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    (V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ) (r : ℝ)
    (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ) :
    criticalClass L N K Ω A (datumGaugeTransform L N K u V) r =
      (fun W ↦ (↑(innerBonds (Pi.single · 1) (Ω 0)) :
        Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W)) ''
        criticalClass L N K Ω A V r := by
  ext W
  refine ⟨fun hW ↦ ⟨(↑(innerBonds (Pi.single · 1) (Ω 0)) :
      Set (LatticeLink (BareSite ι L N K) ι)).mulIndicator
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u⁻¹ W), ?_, ?_⟩, ?_⟩
  · have h := mulIndicator_gaugeTransform_mem_criticalClass hA hA₂ hblk u⁻¹ hW
    rwa [datumGaugeTransform_inv] at h
  · simp only
    rw [mulIndicator_gaugeTransform_mulIndicator_gaugeTransform, mul_inv_cancel,
      gaugeTransform_one, mulIndicator_innerBonds_eq_of_mem_criticalClass hW]
  · rintro ⟨U, hU, rfl⟩
    exact mulIndicator_gaugeTransform_mem_criticalClass hA hA₂ hblk u hU

/-- **The minimal orbit of the transformed datum exists when that of the datum does**
(YM3_main.tex L33944–33946): the critical class is mapped onto the critical class
(`criticalClass_datumGaugeTransform`) and residual orbits onto residual orbits
(`residualOrbit_mulIndicator_gaugeTransform`). -/
theorem isMinimalOrbit_datumGaugeTransform {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    (hA₂ : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι)
      (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    (hblk : ∀ (i : Fin (K + 1)) (c : ↥(reducedRows L N K Ω i))
      (l : LatticeLink (BareSite ι L N K) ι),
      (towerIndex L N K i l.site = c.1.site ∨
        towerIndex L N K i l.site = c.1.site + Pi.single c.1.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    {V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ} {r : ℝ}
    (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ)
    (h : IsMinimalOrbit L N K Ω A V r) :
    IsMinimalOrbit L N K Ω A (datumGaugeTransform L N K u V) r := by
  have hC := criticalClass_datumGaugeTransform hA hA₂ hblk V r u
  refine ⟨hC ▸ h.1.image _, fun W hW ↦ ?_⟩
  rw [hC] at hW ⊢
  obtain ⟨U, hU, rfl⟩ := hW
  rw [h.2 U hU, residualOrbit_mulIndicator_gaugeTransform]

/-- **The minimal orbit of the transformed datum exists iff that of the datum does**
(`isMinimalOrbit_datumGaugeTransform` with `u` and `u⁻¹`). -/
theorem isMinimalOrbit_datumGaugeTransform_iff {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    (hA₂ : ∀ j (c : LatticeLink (ι → ZMod (towerSize L N j)) ι)
      (V V' : LevelField ι n L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι,
        (torusBlockIndex L (towerSize L N j) l.site = c.site ∨
          torusBlockIndex L (towerSize L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    (hblk : ∀ (i : Fin (K + 1)) (c : ↥(reducedRows L N K Ω i))
      (l : LatticeLink (BareSite ι L N K) ι),
      (towerIndex L N K i l.site = c.1.site ∨
        towerIndex L N K i l.site = c.1.site + Pi.single c.1.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    (V : (i : Fin (K + 1)) → ↥(reducedRows L N K Ω i) → Matrix.specialUnitaryGroup n ℂ) (r : ℝ)
    (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ) :
    IsMinimalOrbit L N K Ω A (datumGaugeTransform L N K u V) r ↔ IsMinimalOrbit L N K Ω A V r :=
  ⟨fun h ↦ by
    simpa only [datumGaugeTransform_inv] using
      isMinimalOrbit_datumGaugeTransform hA hA₂ hblk u⁻¹ h,
    isMinimalOrbit_datumGaugeTransform hA hA₂ hblk u⟩

end Critical

/-! ### The curvature of a transformed orbit -/

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (N K : ℕ) [NeZero D.L] [NeZero N]

/-- **The curvature on `S ⊆ Ω₀` is unchanged by `U ↦ cut(U^u)`** (YM3_main.tex L33948:
"plaquette norms are unchanged"): the plaquettes with corners in `S` have inner links, and their
holonomies are conjugated (`plaquetteHolonomy_gaugeTransform`). -/
theorem maxCurvature_mulIndicator_gaugeTransform {Ω : ℕ → Finset (BareSite ι D.L N K)}
    {S : Finset (BareSite ι D.L N K)} (hS : S ⊆ Ω 0)
    (u : BareSite ι D.L N K → Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n D.L N K) :
    D.maxCurvature N K ((↑(innerBonds (Pi.single · 1) (Ω 0)) :
        Set (LatticeLink (BareSite ι D.L N K) ι)).mulIndicator
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)) S =
      D.maxCurvature N K U S := by
  classical
  have key (p : LatticePlaquette (BareSite ι D.L N K) ι) (hc : p.corners (Pi.single · 1) ⊆ ↑S) :
      ‖((plaquetteHolonomy (Pi.single · 1) ((↑(innerBonds (Pi.single · 1) (Ω 0)) :
          Set (LatticeLink (BareSite ι D.L N K) ι)).mulIndicator
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)) p :
              Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖₊ =
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖₊ := by
    have hin (l : LatticeLink (BareSite ι D.L N K) ι) (hl : l ∈ p.links (Pi.single · 1)) :
        l ∈ (↑(innerBonds (Pi.single · 1) (Ω 0)) :
          Set (LatticeLink (BareSite ι D.L N K) ι)) :=
      Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hS (hc ⟨l, hl, Or.inl rfl⟩), hS (hc ⟨l, hl, Or.inr rfl⟩)⟩)
    rw [plaquetteHolonomy_congr_of_links fun l hl ↦ Set.mulIndicator_of_mem (hin l hl) _,
      plaquetteHolonomy_gaugeTransform]
    exact NNReal.eq (norm_coe_specialUnitary_mul_mul_inv_sub_one _ _)
  unfold maxCurvature
  exact congrArg (fun t : NNReal ↦ (t : ℝ))
    (Finset.sup_congr rfl fun p hp ↦ key p (Finset.mem_filter.1 hp).2)

/-- **The curvature of the orbit representative of a transformed datum** (YM3_main.tex
L33944–33948): on `S ⊆ Ω₀` it is that of the datum — where the minimal orbit exists, the
representative of `u·V` is `cut(U^u)` for a member `U` of the orbit of `V`
(`criticalClass_datumGaugeTransform`), whose curvature is that of every member
(`maxCurvature_eq_of_mem_criticalClass`); elsewhere both representatives are flat
(`isMinimalOrbit_datumGaugeTransform_iff`). -/
theorem maxCurvature_orbitRep_datumGaugeTransform {Ω : ℕ → Finset (BareSite ι D.L N K)}
    {A : (j : ℕ) → LevelField ι n D.L N (j + 1) → LevelField ι n D.L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize D.L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n D.L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter D.L (towerSize D.L N j)) (A j U))
    (hA₂ : ∀ j (c : LatticeLink (ι → ZMod (towerSize D.L N j)) ι)
      (V V' : LevelField ι n D.L N (j + 1)),
      (∀ l : LatticeLink (ι → ZMod (towerSize D.L N (j + 1))) ι,
        (torusBlockIndex D.L (towerSize D.L N j) l.site = c.site ∨
          torusBlockIndex D.L (towerSize D.L N j) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex D.L (towerSize D.L N j) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex D.L (towerSize D.L N j) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) → V l = V' l) → A j V c = A j V' c)
    (hblk : ∀ (i : Fin (K + 1)) (c : ↥(reducedRows D.L N K Ω i))
      (l : LatticeLink (BareSite ι D.L N K) ι),
      (towerIndex D.L N K i l.site = c.1.site ∨
        towerIndex D.L N K i l.site = c.1.site + Pi.single c.1.dir 1) →
      (towerIndex D.L N K i (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex D.L N K i (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    (V : (i : Fin (K + 1)) → ↥(reducedRows D.L N K Ω i) → Matrix.specialUnitaryGroup n ℂ)
    (r : ℝ) (u : BareSite ι D.L N K → Matrix.specialUnitaryGroup n ℂ)
    {S : Finset (BareSite ι D.L N K)} (hS : S ⊆ Ω 0) :
    D.maxCurvature N K (orbitRep D.L N K Ω A (datumGaugeTransform D.L N K u V) r) S =
      D.maxCurvature N K (orbitRep D.L N K Ω A V r) S := by
  by_cases h : IsMinimalOrbit D.L N K Ω A V r
  · have h' := isMinimalOrbit_datumGaugeTransform hA hA₂ hblk u h
    have hmem := orbitRep_mem_criticalClass h'
    rw [criticalClass_datumGaugeTransform hA hA₂ hblk V r u] at hmem
    obtain ⟨U, hU, hUe⟩ := hmem
    rw [← hUe, D.maxCurvature_mulIndicator_gaugeTransform N K hS,
      D.maxCurvature_eq_of_mem_criticalClass N K h hS hU]
  · have h' : ¬ IsMinimalOrbit D.L N K Ω A (datumGaugeTransform D.L N K u V) r :=
      fun h' ↦ h ((isMinimalOrbit_datumGaugeTransform_iff hA hA₂ hblk V r u).1 h')
    simp only [orbitRep, h, h', ↓reduceDIte]

end ConstructionData

/-! ### The block lift, the truncated towers and the density tests -/

section BlockLift

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The block lift is gauge covariant** (CMP 119 (1.3); YM3_main.tex L33940–33941 applied to
`Q^{s*}`): lifting `V^s` is transforming the lift of `V` by `s` read at the blocks of level `m`
— inside a block the lift is `1` and the gauge is constant, across blocks the lift carries `V`
(`towerIndex_add_single_eq_or`). -/
theorem gaugeBlockLift_gaugeTransform {G : Type*} [Group G] {m : ℕ} (hm : m ≤ K)
    (s : (ι → ZMod (towerSize L N m)) → G) (V : LatticeLink (ι → ZMod (towerSize L N m)) ι → G) :
    gaugeBlockLift L N K m
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) s V) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (s ∘ towerIndex L N K m) (gaugeBlockLift L N K m V) := by
  funext b
  simp only [gaugeBlockLift, gaugeTransform_apply, Function.comp_apply, LatticeLink.target]
  split_ifs with h
  · rw [h]
    group
  · rw [(towerIndex_add_single_eq_or hm b.site b.dir).resolve_left h]

omit [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **Truncating a separated tower keeps it separated to the same depth** (YM3 L2253–2257; the
members beyond the truncation are empty). -/
theorem IsSeparatedTower.truncatedDomains {L' 𝔐 R₁ i n : ℕ} {Ω : ℕ → Finset (BareSite ι L N K)}
    (h : IsSeparatedTower ι (towerSize L N K) L' 𝔐 R₁ i n Ω) (m : ℕ) :
    IsSeparatedTower ι (towerSize L N K) L' 𝔐 R₁ i n (truncatedDomains Ω m) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht x hx z hz ↦ ?_⟩
  · simp only [LargeField.truncatedDomains]
    split_ifs
    all_goals first | exact h1 t ht | omega | exact Finset.empty_subset _
  · simp only [LargeField.truncatedDomains]
    split_ifs
    · exact h2 t ht
    · exact ⟨fun x hx ↦ absurd hx (Finset.notMem_empty x), fun _ ↦ rfl⟩
  · simp only [LargeField.truncatedDomains] at hx hz
    split_ifs at hx hz
    all_goals first | exact h3 t ht x hx z hz | omega | exact absurd hx (Finset.notMem_empty x)

end BlockLift

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (N K : ℕ) [NeZero D.L] [NeZero N]

/-- **The datum induced by a transformed level field is the transformed datum** (YM3_main.tex
L33940–33945): `M_𝐁(Q^{s*}(V^s)) = (s ∘ ⌊·⌋)·M_𝐁(Q^{s*}V)` (`gaugeBlockLift_gaugeTransform`,
`datumGaugeTransform_finestAverage`), under the I-3-37 instance at `ω_M` (`hT`). -/
theorem liftedDatum_gaugeTransform (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L))
    (Ω : ℕ → Finset (BareSite ι D.L N K)) (j : ℕ)
    (s : (ι → ZMod (towerSize D.L N (K - j))) → Matrix.specialUnitaryGroup n ℂ)
    (V : LevelField ι n D.L N (K - j)) :
    D.liftedDatum N K Ω j
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) s V) =
      datumGaugeTransform D.L N K (s ∘ towerIndex D.L N K (K - j)) (D.liftedDatum N K Ω j V) := by
  unfold liftedDatum
  rw [gaugeBlockLift_gaugeTransform (Nat.sub_le K j)]
  exact datumGaugeTransform_finestAverage (fun j' u' U' ↦ D.stepMean_gaugeTransform N hT j' u' U')
    (reducedRows D.L N K Ω) _ _

/-- **The one-step maps read only the two blocks of a bond** (the Lie mean,
`lieMeanExtendedBlockAverageMap_apply_congr`). -/
theorem stepMean_apply_congr (j : ℕ) (c : LatticeLink (ι → ZMod (towerSize D.L N j)) ι)
    (V V' : LevelField ι n D.L N (j + 1))
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize D.L N (j + 1))) ι,
      (torusBlockIndex D.L (towerSize D.L N j) l.site = c.site ∨
        torusBlockIndex D.L (towerSize D.L N j) l.site = c.site + Pi.single c.dir 1) →
      (torusBlockIndex D.L (towerSize D.L N j) (l.site + Pi.single l.dir 1) = c.site ∨
        torusBlockIndex D.L (towerSize D.L N j) (l.site + Pi.single l.dir 1) =
          c.site + Pi.single c.dir 1) → V l = V' l) :
    stepMean D N j V c = stepMean D N j V' c :=
  lieMeanExtendedBlockAverageMap_apply_congr h

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- `𝔐' ≤ m₁'` under the admission (`R₁ 𝔐 ≤ M₁`, `L ≥ 2`). -/
theorem 𝔐'_le_m₁' (hD : D.HistoryAdmission) : D.𝔐' ≤ D.m₁' := by
  have hL : 1 < D.L := by linarith [hD.thirteen_le_L]
  have h1 : D.L ^ D.𝔐' ≤ D.L ^ D.m₁' :=
    le_trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)) (D.𝔐_eq ▸ hD.R₁𝔐_le_M₁)
  exact (Nat.pow_le_pow_iff_right hL).1 h1

omit [Fintype n] [DecidableEq n] in
/-- **The `𝔯₂`-tower of a region made of `𝔐`-cubes reads only its inner bonds**: under the
admission (`2 L ≤ L² ≤ R₁ 𝔐 ≤ M₁`, `𝔐 ∣ M₁`), the tower `cubeTower j R` of a region `R` which is a
union of `𝔐`-cubes, on a torus divided by `𝔐`, is separated (`isSeparatedTower_ruleTower`,
`IsSeparatedTower.truncatedDomains`), so the links in the two blocks of every reduced row are inner
(`mem_innerBonds_of_isSeparatedTower`). -/
theorem mem_innerBonds_of_cubeTower (hD : D.HistoryAdmission) (j : ℕ)
    {R : Finset (BareSite ι D.L N K)}
    (hcube : ∀ x ∈ R, ∀ y : BareSite ι D.L N K,
      (∀ μ, (y μ).val / D.𝔐 = (x μ).val / D.𝔐) → y ∈ R)
    (h𝔐 : D.𝔐 ∣ towerSize D.L N K) (i : Fin (K + 1))
    (c : ↥(reducedRows D.L N K (D.cubeTower N K j R) i))
    (l : LatticeLink (BareSite ι D.L N K) ι) :
    (towerIndex D.L N K i l.site = c.1.site ∨
        towerIndex D.L N K i l.site = c.1.site + Pi.single c.1.dir 1) →
      (towerIndex D.L N K i (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex D.L N K i (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (D.cubeTower N K j R 0) := by
  have hL : 2 ≤ D.L := by linarith [hD.thirteen_le_L]
  have hdvd : D.𝔐 ∣ D.L ^ D.m₁' := D.𝔐_eq ▸ pow_dvd_pow D.L (D.𝔐'_le_m₁' hD)
  have hR : 2 * D.L ≤ D.L ^ D.r₁' * D.𝔐 := by
    have := hD.sq_le_R₁𝔐
    nlinarith
  have hsep := (isSeparatedTower_ruleTower TowerRule.two hL hdvd hD.R₁𝔐_le_M₁
    (pow_pos (by omega) _) (i := 0) (Ω₀ := R)
    (fun x hx y hy ↦ hcube x hx y fun μ ↦ by simpa using hy μ)
    (fun hd ↦ absurd (by simpa using h𝔐) hd) K).truncatedDomains j
  exact mem_innerBonds_of_isSeparatedTower hsep hR i c l

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [NeZero D.L] in
/-- **A layer cube is a union of cubes of every side dividing its side**: two sites in the same
cube of side `d ∣ M₂ Ř_j L^j` lie in the same layer cube of level `j`. -/
theorem densityLayer_eq_of_div_eq (x : ℕ → ℝ) (n' j : ℕ) {d : ℕ}
    (hd : d ∣ D.M₂ * D.cellLength x j * D.L ^ j) {y z : ι → ZMod n'}
    (h : ∀ μ, (y μ).val / d = (z μ).val / d) :
    D.densityLayer x n' j y = D.densityLayer x n' j z := by
  obtain ⟨t, ht⟩ := hd
  funext μ
  simp only [densityLayer, physicalCell, cubeIndex]
  rw [ht, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h μ]

omit [Fintype n] [DecidableEq n] in
/-- **The enlargements of a density cube are unions of `𝔐`-cubes** under the admission
(`𝔐 = L^{𝔐'}` divides the layer side `M₂ Ř_j L^j = L^{2 + m₁' + log_L Ř_j + j}`, `𝔐' ≤ m₁'`). -/
theorem mem_siteFinset_densityNbhd_of_div_eq (hD : D.HistoryAdmission) (x : ℕ → ℝ) (j a : ℕ)
    (q : D.HistoryCube x N K j) :
    ∀ z ∈ D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j a q),
      ∀ y : BareSite ι D.L N K, (∀ μ, (y μ).val / D.𝔐 = (z μ).val / D.𝔐) →
        y ∈ D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j a q) := by
  have hd : D.𝔐 ∣ D.M₂ * D.cellLength x j * D.L ^ j := by
    rw [layerSide_eq_pow, 𝔐_eq]
    exact pow_dvd_pow D.L (by have := D.𝔐'_le_m₁' hD; omega)
  intro z hz y hy
  simp only [siteFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  change D.densityLayer x (towerSize D.L N K) j y ∈ cubeNbhd a
    (D.densityLayer x (towerSize D.L N K) j '' D.densityCube x (towerSize D.L N K) j ⁻¹' {q})
  rw [D.densityLayer_eq_of_div_eq x _ j hd hy]
  exact hz

/-- **The minimal orbit of a density cube exists at `V^s` iff it does at `V`** (YM3_main.tex
L33944–33946, the density test of eq:history-density-test, L33591–33604): the induced datum is
transformed (`liftedDatum_gaugeTransform`) and the cube tower reads its inner bonds
(`mem_innerBonds_of_cubeTower`), under the admission, the I-3-37 instance at `ω_M` (`hT`) and
`𝔐 ∣ L^K N`. -/
theorem cubeOrbitDefined_gaugeTransform_iff (hD : D.HistoryAdmission)
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) (h𝔐 : D.𝔐 ∣ towerSize D.L N K)
    (x : ℕ → ℝ) (j a : ℕ) (q : D.HistoryCube x N K j)
    (s : (ι → ZMod (towerSize D.L N (K - j))) → Matrix.specialUnitaryGroup n ℂ)
    (V : LevelField ι n D.L N (K - j)) :
    D.cubeOrbitDefined N K j (D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j a q))
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) s V) ↔
      D.cubeOrbitDefined N K j (D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j a q))
        V := by
  unfold cubeOrbitDefined
  rw [D.liftedDatum_gaugeTransform N K hT]
  exact isMinimalOrbit_datumGaugeTransform_iff
    (fun j' u' U' ↦ D.stepMean_gaugeTransform N hT j' u' U') (D.stepMean_apply_congr N)
    (D.mem_innerBonds_of_cubeTower N K hD j (D.mem_siteFinset_densityNbhd_of_div_eq N K hD x j a q)
      h𝔐) _ _ _

/-- **The curvature of a density cube is gauge invariant** (YM3_main.tex L33944–33948:
`𝗆_{j,□}(V_j^s) = 𝗆_{j,□}(V_j)`): the orbit representative of the transformed datum has the
curvature of the orbit (`maxCurvature_orbitRep_datumGaugeTransform`); off the domain both
representatives are flat. -/
theorem cubeCurvature_gaugeTransform (hD : D.HistoryAdmission)
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) (h𝔐 : D.𝔐 ∣ towerSize D.L N K)
    (x : ℕ → ℝ) (j : ℕ) (q : D.HistoryCube x N K j)
    (s : (ι → ZMod (towerSize D.L N (K - j))) → Matrix.specialUnitaryGroup n ℂ)
    (V : LevelField ι n D.L N (K - j)) :
    D.cubeCurvature N K x j q
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) s V) =
      D.cubeCurvature N K x j q V := by
  have hS : D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j 1 q) ⊆
      D.cubeTower N K j (D.siteFinset N K (D.densityNbhd x (towerSize D.L N K) j 4 q)) 0 := by
    intro y hy
    simp only [cubeTower, truncatedDomains, Nat.zero_le, ↓reduceIte, ruleTower_zero]
    simp only [siteFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact D.densityNbhd_mono x _ j (by norm_num) q hy
  unfold cubeCurvature cubeOrbitRep
  rw [D.liftedDatum_gaugeTransform N K hT]
  exact D.maxCurvature_orbitRep_datumGaugeTransform N K
    (fun j' u' U' ↦ D.stepMean_gaugeTransform N hT j' u' U') (D.stepMean_apply_congr N)
    (D.mem_innerBonds_of_cubeTower N K hD j (D.mem_siteFinset_densityNbhd_of_div_eq N K hD x j 4 q)
      h𝔐) _ _ _ hS

/-- **The density tests of level `j ≥ 1` are gauge invariant** (YM3_main.tex
eq:history-density-test, L33604–33610, and L33944–33949: the stable domain of `𝗆_{j,□}` is
preserved, the gauge transformations being homeomorphisms, and `𝗆_{j,□}` is unchanged), for every
gauge `s` of level `j`, under the admission, the I-3-37 instance at `ω_M` (`hT`) and
`𝔐 ∣ L^K N`. -/
theorem gaugeTransform_mem_densityPass_iff (hD : D.HistoryAdmission)
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) (h𝔐 : D.𝔐 ∣ towerSize D.L N K)
    (x : ℕ → ℝ) {j : ℕ} (hj : j ≠ 0) (q : D.HistoryCube x N K j)
    (s : (ι → ZMod (towerSize D.L N (K - j))) → Matrix.specialUnitaryGroup n ℂ)
    (V : LevelField ι n D.L N (K - j)) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) s V ∈
        D.densityPass N K x j q ↔ V ∈ D.densityPass N K x j q := by
  unfold densityPass
  rw [ite_eq_right hj]
  simp only [Set.mem_ofPred_eq, D.cubeCurvature_gaugeTransform N K hD hT h𝔐 x j q s V]
  refine and_congr ?_ Iff.rfl
  exact isStablyDefinedAt_homeomorph_iff
    (gaugeHomeomorph LatticeLink.site (LatticeLink.target (Pi.single · 1)) s)
    (fun y ↦ D.cubeOrbitDefined_gaugeTransform_iff N K hD hT h𝔐 x j 4 q s y) continuous_id
    continuous_id (fun z _ ↦ D.cubeCurvature_gaugeTransform N K hD hT h𝔐 x j q s z)
    (fun z _ ↦ D.cubeCurvature_gaugeTransform N K hD hT h𝔐 x j q s⁻¹ z)

/-- **The `P`-tests are gauge invariant** (YM3_main.tex eq:history-PQ-tests, L33625–33627, and
L33937–33950): `χ^P_t(□′) = χ_t(□′)` reads `V_t = ℳ^t U`, which transforms by the restriction of
the gauge (`blockField_gaugeTransform`), and the density test is invariant
(`gaugeTransform_mem_densityPass_iff`); for every bare gauge `u`, under the admission, the
I-3-37 instance at `ω_M` (`hT`) and `𝔐 ∣ L^K N`. -/
theorem gaugeTransform_mem_testPPass_iff (hD : D.HistoryAdmission)
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) (h𝔐 : D.𝔐 ∣ towerSize D.L N K)
    (x : ℕ → ℝ) (k : ℕ) (q : D.HistoryCube x N K (k + 1))
    (u : BareSite ι D.L N K → Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n D.L N K) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈
        D.testPPass x N K k q ↔ U ∈ D.testPPass x N K k q := by
  simp only [testPPass, Set.mem_ofPred_eq, D.blockField_gaugeTransform N K hT]
  exact D.gaugeTransform_mem_densityPass_iff N K hD hT h𝔐 x (Nat.succ_ne_zero k) q _ _

end ConstructionData

end LargeField

end LatticeGauge
