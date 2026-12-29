/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ChessboardDiagonalSlab
public import GibbsMeasure.Model.LatticeGauge.LinkSymmetry
public import GibbsMeasure.Potential.LowerTangent
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Fold domination: the tori `ℤᵈ ⧸ Γ` as periodic-boundary laws

YM4/LP Lemma `lp:lem-fold-domination` (`YM4/LP/YM4_LP.tex` L982–990, proof L993–1110, upstream
`58f1e2e`) passes from the folded laws of the split tori `ℤ⁴ ⧸ Γ_{M,J}` to Wilson DLR states on
`ℤ⁴` through Lemma `lem:lp-compactness` (L249–266), stated for "torus period lattices whose
shortest nonzero periods tend to infinity". The carrier's local Gibbs limits are proved for the
periodic-boundary laws of a potential over the fundamental domains of a group of periods
(`Potential.mem_GP_of_mapClusterPt_periodicModification_weak`), and the Wilson law of the cubic
tori `(ℤ/2N)ᵈ` is identified with such a law (`gibbsSpecification_periodicModification_
wilsonPotential_apply`). This file makes the identification for every torus `ℤᵈ ⧸ Γ` with a
fundamental domain `D` of sites, which the split tori of LP's proof need:

* `linkQuotientPullback Γ U`: the periodic continuation `U(x, μ) = U([x], μ)` of a link field of
  the torus `ℤᵈ ⧸ Γ` to the bonds of `ℤᵈ` (LP's `D^Γ`, L1018–1019);
* `isTorusReduction_bondReduction`: a reduction `π` of the sites onto `D` (Georgii (4.20)(2) for
  the regular action) reduces the bonds based in `D` (`bondsOver D`);
* `periodicExtend_bondReduction`: the periodic continuation from the bonds of `D` is the periodic
  continuation of the torus field they carry;
* `hamiltonian_periodicModification_plaquettePotential_bondsOver`: the Hamiltonian in the bonds of
  `D` of the periodic modification of a plaquette potential is the plaquette action of the torus;
* `gibbsSpecification_periodicModification_plaquettePotential_bondsOver_apply`: on the events seen
  in the bonds of `D` the periodic-boundary Gibbs distribution is, for every boundary condition, the
  law of the periodic continuation of the Gibbs law of the torus `ℤᵈ ⧸ Γ` (`wilsonMeasure`);
* `isTorusReduction_diagSplitReduction`: LP's diagonal split tori (`Γ_{M,J}`, L1011–1013, at
  `J = Mh`: `diagSplitLattice τ σ (2L)`) have the centred box `diagSplitBox τ L` (`[−2L, 2L)` in
  the direction `τ`, `[−L, L)` in the others) as a fundamental domain, the hypothesis of the
  identification above; its bonds exhaust the bonds of `ℤᵈ` (`tendsto_bondsOver_diagSplitBox`),
  the hypothesis of the local Gibbs limits.

* `Potential.exists_mem_GP_of_periodicLaws`, `Potential.exists_mem_GP_of_add_smul`: the local
  limits at fixed `t` and as `t → 0` (L1089–1105) at the generality of a periodic potential;
* the lifts of the translations and of the mirror `x_τ − x_σ = k` to the periodic continuations
  (`linkShift_linkQuotientPullback`, `toFun_mirrorReflection_linkQuotientPullback`), the
  tangential source `diagTangentSum` in the slab `0`, the `Q_f`-symmetries of `S_f` and
  `diagFoldSum_diagTangentSum` (`S_f` as the sum over `Q_f/Γ` of translated and reflected copies);
* `diagFoldPotential`: the folded interaction `Ψ_f` of `ℤᵈ`, a potential in `ℬ`;
* `map_actionShift_diagFoldPotential`, `Potential.periodicModification_add_smul`,
  `hamiltonian_periodicModification_diagFoldPotential` and
  `gibbsSpecification_periodicModification_add_smul_diagFoldPotential_apply`: `Ψ_f` is invariant
  under `Q_f`, its periodic Hamiltonian over the bonds of a fundamental domain of a split torus
  `Γ ≤ Q_f` is `−S_f`, and the periodic-boundary Gibbs distributions of `Φ_W + tΨ_f` are the
  lifted folded laws, for every boundary condition (L1024–1027, L1089–1093);
* Van Hove counting on the split boxes (L602–604): `card_diagSplitBox_sdiff_inner_le`,
  `pow_le_card_diagTangentFinset`, `tail_plaquettePotential_bondsOver_diagSplitBox_le`;
* `integral_sub_le_integral_map_tilted_diagFoldSum`: the lower tangent on the split tori with an
  explicit error, `ν(B) − ε ≤ L(B)` for the lifted folded law `L` (L1065–1079).

NOT done here (owed, Divergences GIBBS-PERIODIC-LP): the instantiation of the two limits at the
split tori, the period upgrade, the shift `B = τ_b A` into the slab `0`, the other normals, and the
assembly of `lp:lem-fold-domination`.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure Potential Matrix
open scoped ENNReal

namespace LatticeGauge

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)}

/-! ### The periodic continuation of a torus field -/

section Lift

variable {G : Type*}

/-- **The periodic continuation of a link field of the torus `ℤᵈ ⧸ Γ`** to the bonds of `ℤᵈ`:
`U(x, μ) = U([x], μ)`, `[x]` the class of `x` modulo `Γ`. -/
def linkQuotientPullback (Γ : AddSubgroup (Fin d → ℤ))
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) : LatticeLink (Fin d → ℤ) (Fin d) → G :=
  fun l ↦ U ⟨(l.site : (Fin d → ℤ) ⧸ Γ), l.dir⟩

theorem measurable_linkQuotientPullback [MeasurableSpace G] :
    Measurable (linkQuotientPullback (G := G) Γ) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- **The holonomies of the periodic continuation are the torus holonomies.** -/
theorem plaquetteHolonomy_linkQuotientPullback [Group G]
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) (p : LatticePlaquette (Fin d → ℤ) (Fin d)) :
    plaquetteHolonomy (fun i ↦ Pi.single i (1 : ℤ)) (linkQuotientPullback Γ U) p =
      plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1)) U
        ⟨(p.site : (Fin d → ℤ) ⧸ Γ), p.dir1, p.dir2, p.dir1_lt_dir2⟩ := by
  simp only [plaquetteHolonomy, squareHolonomy, linkQuotientPullback, Function.comp_apply,
    QuotientAddGroup.mk_add]

end Lift

/-! ### A fundamental domain of sites -/

section Domain

variable {D : Finset (Fin d → ℤ)} {πs : (Fin d → ℤ) → Fin d → ℤ}

/-- **The bonds based in a set `D` of sites**, in every direction. -/
def bondsOver (D : Finset (Fin d → ℤ)) : Finset (LatticeLink (Fin d → ℤ) (Fin d)) :=
  (D ×ˢ Finset.univ).map LatticeLink.equivProd.symm.toEmbedding

@[simp]
theorem mem_bondsOver {l : LatticeLink (Fin d → ℤ) (Fin d)} : l ∈ bondsOver D ↔ l.site ∈ D := by
  simp [bondsOver, Finset.mem_map_equiv]

/-- **The reduction of the bonds**: the base site is reduced, the direction kept. -/
def bondReduction (πs : (Fin d → ℤ) → Fin d → ℤ) (l : LatticeLink (Fin d → ℤ) (Fin d)) :
    LatticeLink (Fin d → ℤ) (Fin d) :=
  ⟨πs l.site, l.dir⟩

/-- **A reduction of the sites onto a fundamental domain `D` of `Γ` reduces the bonds based in
`D`**: Georgii (4.20)(2) for the bonds of `ℤᵈ`, translated through their base sites. -/
theorem isTorusReduction_bondReduction (hπ : IsTorusReduction Γ D πs) :
    IsTorusReduction Γ (bondsOver D) (bondReduction πs) where
  mapsTo l := mem_bondsOver.2 (hπ.mapsTo l.site)
  eq_self l hl := by rw [bondReduction, hπ.eq_self _ (mem_bondsOver.1 hl)]
  exists_vadd_eq l := by
    obtain ⟨g, hg, h⟩ := hπ.exists_vadd_eq l.site
    exact ⟨g, hg, LatticeLink.ext (by simpa [bondReduction] using h) rfl⟩
  apply_vadd l g hg := LatticeLink.ext
    (by simpa [bondReduction] using hπ.apply_vadd l.site g hg) rfl
  eq_zero_of_vadd_eq g hg l h := hπ.eq_zero_of_vadd_eq g hg l.site
    (by simpa using congrArg LatticeLink.site h)

/-- The reduction of a site is congruent to it. -/
theorem mk_reduction (hπ : IsTorusReduction Γ D πs) (x : Fin d → ℤ) :
    ((πs x : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) = x := by
  obtain ⟨g, hg, h⟩ := hπ.exists_vadd_eq x
  rw [← h, vadd_eq_add, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff g).2 hg, zero_add]

/-- Congruent sites have the same reduction. -/
theorem reduction_eq_of_mk_eq (hπ : IsTorusReduction Γ D πs) {x y : Fin d → ℤ}
    (h : (x : (Fin d → ℤ) ⧸ Γ) = y) : πs x = πs y := by
  have hm : -x + y ∈ Γ := QuotientAddGroup.eq.1 h
  rw [← hπ.apply_vadd x (-x + y) hm, vadd_eq_add]
  congr 1
  abel

/-- **The site of `D` over a site of the torus**: the reduction of any representative. -/
def domainRep (πs : (Fin d → ℤ) → Fin d → ℤ) (q : (Fin d → ℤ) ⧸ Γ) : Fin d → ℤ :=
  πs q.out

theorem domainRep_mem (hπ : IsTorusReduction Γ D πs) (q : (Fin d → ℤ) ⧸ Γ) :
    domainRep πs q ∈ D :=
  hπ.mapsTo _

theorem mk_domainRep (hπ : IsTorusReduction Γ D πs) (q : (Fin d → ℤ) ⧸ Γ) :
    ((domainRep πs q : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) = q := by
  rw [domainRep, mk_reduction hπ, QuotientAddGroup.out_eq']

theorem domainRep_mk (hπ : IsTorusReduction Γ D πs) (x : Fin d → ℤ) :
    domainRep πs ((x : (Fin d → ℤ) ⧸ Γ)) = πs x :=
  reduction_eq_of_mk_eq hπ (QuotientAddGroup.out_eq' _)

/-- **The bond of `D` over a bond of the torus.** -/
def bondRep (πs : (Fin d → ℤ) → Fin d → ℤ) (t : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) :
    LatticeLink (Fin d → ℤ) (Fin d) :=
  ⟨domainRep πs t.site, t.dir⟩

theorem bondRep_injective (hπ : IsTorusReduction Γ D πs) :
    Function.Injective (bondRep (Γ := Γ) πs) := fun t t' h ↦ by
  have h1 := congrArg (fun l : LatticeLink (Fin d → ℤ) (Fin d) ↦
    ((l.site : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)) h
  simp only [bondRep, mk_domainRep hπ] at h1
  have h2 := congrArg LatticeLink.dir h
  exact LatticeLink.ext h1 h2

/-- **The periodic continuation from the bonds of `D` is the periodic continuation of the torus
field they carry**: `σ̃_D U = linkQuotientPullback Γ (U ∘ bondRep π)`. -/
theorem periodicExtend_bondReduction {E : Type*} (hπ : IsTorusReduction Γ D πs)
    (U : LatticeLink (Fin d → ℤ) (Fin d) → E) :
    periodicExtend (bondReduction πs) U = linkQuotientPullback Γ (U ∘ bondRep πs) := by
  funext l
  change U ⟨πs l.site, l.dir⟩ = U ⟨domainRep πs ((l.site : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ), l.dir⟩
  rw [domainRep_mk hπ]

/-- A plaquette's bond set is a representative for the bonds of `D` exactly when the plaquette
is based in `D`. -/
theorem isRep_bondsOver_links_iff [Inhabited (Fin d)] (p : LatticePlaquette (Fin d → ℤ) (Fin d)) :
    IsRep (bondsOver D) linkLexAnchor (p.links fun i ↦ Pi.single i (1 : ℤ)) ↔ p.site ∈ D := by
  rw [IsRep, linkLexAnchor_links, mem_bondsOver]
  exact and_iff_right (LatticePlaquette.links_nonempty _ p)

end Domain

/-! ### The Gibbs distribution with periodic boundary condition is the torus law -/

section TorusGibbs

variable {G : Type*} [Group G] [MeasurableSpace G] {D : Finset (Fin d → ℤ)}
  {πs : (Fin d → ℤ) → Fin d → ℤ} [Fintype ((Fin d → ℤ) ⧸ Γ)]

/-- **The periodic Hamiltonian of a fundamental domain is the action of the torus** (Georgii
(4.20)(2) for the plaquette potential on the bonds): for the periodic modification over the bonds
of `D`, the Hamiltonian in the bonds of `D` is the plaquette action `∑_q f(U_q)` of the torus
`ℤᵈ ⧸ Γ` over all its plaquettes, `U` read on the torus through `bondRep`. -/
theorem hamiltonian_periodicModification_plaquettePotential_bondsOver [Inhabited (Fin d)]
    (hπ : IsTorusReduction Γ D πs) (f : G → ℝ) (U : LatticeLink (Fin d → ℤ) (Fin d) → G) :
    (periodicModification (plaquettePotential (fun i ↦ Pi.single i (1 : ℤ)) f) (bondsOver D)
        (bondReduction πs) linkLexAnchor).hamiltonian (bondsOver D) U =
      ∑ q : LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d),
        f (plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1)) (U ∘ bondRep πs) q) := by
  rw [plaquettePotential, hamiltonian_periodicModification_ofLocal
    (isTorusReduction_bondReduction hπ) isEquivariantAnchor_linkLexAnchor
    (LatticeLink.finite_setOf_mem_links _) U]
  have hset : {p : LatticePlaquette (Fin d → ℤ) (Fin d) |
      IsRep (bondsOver D) linkLexAnchor (p.links fun i ↦ Pi.single i (1 : ℤ))} =
      {p | p.site ∈ D} := Set.ext fun p ↦ isRep_bondsOver_links_iff p
  rw [hset, periodicExtend_bondReduction hπ]
  calc ∑ᶠ p ∈ {p : LatticePlaquette (Fin d → ℤ) (Fin d) | p.site ∈ D},
        f (plaquetteHolonomy (fun i ↦ Pi.single i (1 : ℤ))
          (linkQuotientPullback Γ (U ∘ bondRep πs)) p)
      = ∑ᶠ q ∈ (Set.univ : Set (LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d))),
          f (plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1)) (U ∘ bondRep πs) q) := by
        refine finsum_mem_eq_of_bijOn (fun p ↦ ⟨(p.site : (Fin d → ℤ) ⧸ Γ), p.dir1, p.dir2,
          p.dir1_lt_dir2⟩) ⟨fun _ _ ↦ Set.mem_univ _, fun p hp p' hp' h ↦ ?_, fun q _ ↦ ?_⟩
          fun p _ ↦ ?_
        · have h1 := congrArg LatticePlaquette.site h
          have h2 := congrArg LatticePlaquette.dir1 h
          have h3 := congrArg LatticePlaquette.dir2 h
          refine LatticePlaquette.ext ?_ h2 h3
          rw [← hπ.eq_self _ hp, ← hπ.eq_self _ hp']
          exact reduction_eq_of_mk_eq hπ h1
        · exact ⟨⟨domainRep πs q.site, q.dir1, q.dir2, q.dir1_lt_dir2⟩, domainRep_mem hπ _,
            LatticePlaquette.ext (mk_domainRep hπ _) rfl rfl⟩
        · rw [plaquetteHolonomy_linkQuotientPullback]
    _ = _ := by rw [finsum_mem_univ, finsum_eq_sum_of_fintype]

variable [MeasurableMul₂ G] [MeasurableInv G]

/-- **The Gibbs distribution with periodic boundary condition on a fundamental domain is the
lifted torus law** (Georgii (4.20)(2)): for a bounded measurable plaquette energy `f`, on the events
seen in the bonds of `D` the periodic-boundary Gibbs distribution `γ^{Φ̃}_D(·|ω)` of the plaquette
potential is, for every boundary condition `ω`, the law of the periodic continuation of the Gibbs
measure `Z⁻¹ e^{-β ∑_q f(U_q)}` of the torus `ℤᵈ ⧸ Γ`. -/
theorem gibbsSpecification_periodicModification_plaquettePotential_bondsOver_apply
    [Inhabited (Fin d)] (hπ : IsTorusReduction Γ D πs) (ν : Measure G) [IsProbabilityMeasure ν]
    (β : ℝ) {f : G → ℝ} (hf : Measurable f) {c : ℝ} (hc : ∀ g, |f g| ≤ c)
    [IsPotential (periodicModification (plaquettePotential (fun i : Fin d ↦
      Pi.single i (1 : ℤ)) f) (bondsOver D) (bondReduction πs) linkLexAnchor)]
    [IsAbsolutelySummable (periodicModification (plaquettePotential (fun i : Fin d ↦
      Pi.single i (1 : ℤ)) f) (bondsOver D) (bondReduction πs) linkLexAnchor)]
    (ω : LatticeLink (Fin d → ℤ) (Fin d) → G)
    {A : Set (LatticeLink (Fin d → ℤ) (Fin d) → G)}
    (hA : MeasurableSet[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (bondsOver D : Set (LatticeLink (Fin d → ℤ) (Fin d)))] A) :
    gibbsSpecificationOfAbsolutelySummable (Φ := periodicModification (plaquettePotential
        (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f) (bondsOver D) (bondReduction πs)
        linkLexAnchor) ν β (bondsOver D) ω A =
      wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) : Fin d → (Fin d → ℤ) ⧸ Γ)
        (fun g ↦ β * f g) Finset.univ (linkQuotientPullback Γ ⁻¹' A) := by
  have hAm : MeasurableSet A :=
    cylinderEvents_le_pi (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G) _ hA
  have hR : Measurable fun U : LatticeLink (Fin d → ℤ) (Fin d) → G ↦ U ∘ bondRep (Γ := Γ) πs :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hmap := infinitePi_map_comp_of_injective ν (bondRep_injective hπ)
  have hφ : Measurable fun g ↦ β * f g := measurable_const.mul hf
  have hφc : ∀ g, |β * f g| ≤ |β| * c := fun g ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hc g) (abs_nonneg β)
  set W : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ≥0∞ := fun V ↦
    ENNReal.ofReal (wilsonWeight (QuotientAddGroup.mk ∘ (Pi.single · 1)) (fun g ↦ β * f g)
      Finset.univ V) with hWdef
  have hW : Measurable W :=
    ENNReal.measurable_ofReal.comp (measurable_wilsonWeight _ hφ _)
  have hbf : ∀ U, (periodicModification (plaquettePotential (fun i : Fin d ↦
      Pi.single i (1 : ℤ)) f) (bondsOver D) (bondReduction πs)
        linkLexAnchor).boltzmannFactor β (bondsOver D) U = W (U ∘ bondRep πs) := by
    intro U
    rw [boltzmannFactor, hamiltonian_periodicModification_plaquettePotential_bondsOver hπ]
    simp only [hWdef, wilsonWeight, neg_mul, Finset.mul_sum, Finset.sum_neg_distrib]
  have hV : MeasurableSet (linkQuotientPullback (G := G) Γ ⁻¹' A) :=
    measurable_linkQuotientPullback hAm
  have hmemA : ∀ U, U ∈ A ↔ U ∘ bondRep πs ∈ linkQuotientPullback Γ ⁻¹' A := fun U ↦ by
    rw [Set.mem_preimage, ← periodicExtend_bondReduction hπ]
    exact mem_congr_of_measurableSet_cylinderEvents hA fun l hl ↦
      (periodicExtend_of_mem (isTorusReduction_bondReduction hπ) hl U).symm
  have hnum : ∫⁻ U in A, (periodicModification (plaquettePotential (fun i : Fin d ↦
      Pi.single i (1 : ℤ)) f) (bondsOver D) (bondReduction πs)
        linkLexAnchor).boltzmannFactor β (bondsOver D) U ∂(Measure.infinitePi fun _ ↦ ν) =
      ∫⁻ V in linkQuotientPullback Γ ⁻¹' A, W V ∂(Measure.pi fun _ ↦ ν) := by
    rw [← lintegral_indicator hAm, ← lintegral_indicator hV, ← hmap,
      lintegral_map (hW.indicator hV) hR]
    refine lintegral_congr fun U ↦ ?_
    by_cases hU : U ∈ A
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem ((hmemA U).1 hU), hbf]
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem fun h ↦ hU ((hmemA U).2 h)]
  have hden : ∫⁻ U, (periodicModification (plaquettePotential (fun i : Fin d ↦
      Pi.single i (1 : ℤ)) f) (bondsOver D) (bondReduction πs)
        linkLexAnchor).boltzmannFactor β (bondsOver D) U ∂(Measure.infinitePi fun _ ↦ ν) =
      ∫⁻ V, W V ∂(Measure.pi fun _ ↦ ν) := by
    rw [← hmap, lintegral_map hW hR]
    exact lintegral_congr hbf
  rw [gibbsSpecificationOfAbsolutelySummable_apply_eq_lintegral_of_supported ν β
    (fun _ hB ↦ periodicModification_of_not_subset (isTorusReduction_bondReduction hπ) hB)
    ω hA, hnum, hden]
  have hZ : 0 < wilsonPartition ν (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) :
      Fin d → (Fin d → ℤ) ⧸ Γ) (fun g ↦ β * f g) Finset.univ := wilsonPartition_pos hφ hφc
  have hZeq : ENNReal.ofReal (wilsonPartition ν (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) :
      Fin d → (Fin d → ℤ) ⧸ Γ) (fun g ↦ β * f g) Finset.univ) =
      ∫⁻ V, W V ∂(Measure.pi fun _ ↦ ν) :=
    ofReal_integral_eq_lintegral_ofReal (integrable_wilsonWeight (ν := ν)
      (e := (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) : Fin d → (Fin d → ℤ) ⧸ Γ))
      (P := Finset.univ) hφ hφc)
      (Filter.Eventually.of_forall fun V ↦ (wilsonWeight_pos _ (fun g ↦ β * f g)
        Finset.univ V).le)
  rw [wilsonMeasure, withDensity_apply _ hV, ← hZeq]
  simp_rw [ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv]
  exact (lintegral_mul_const _ hW).symm

end TorusGibbs

/-! ### The fundamental domains of the diagonal split tori

The split torus `ℤᵈ ⧸ diagSplitLattice τ σ (2L)` (LP's `Γ_{M,J}` at `J = Mh`, `2L = MH`,
L1011–1013) has the centred box `[−2L, 2L)` in the direction `τ` and `[−L, L)` in the others as a
fundamental domain: reduce `x_σ` by multiples of `2L (e_τ + e_σ)`, the other coordinates
`x_ρ` by multiples of `2L e_ρ` and `x_τ` by multiples of `4L e_τ` (balanced residues `Int.bmod`).
The boxes exhaust `ℤᵈ`. -/

section DiagSplitBox

/-- Balanced residues agree for congruent integers. -/
theorem _root_.Int.bmod_eq_bmod_of_dvd_sub {a b : ℤ} {m : ℕ} (hm : 0 < m)
    (h : (m : ℤ) ∣ a - b) : Int.bmod a m = Int.bmod b m := by
  refine (Int.bmod_eq_iff hm).2 ⟨Int.le_bmod hm, Int.bmod_lt hm, ?_⟩
  rw [show Int.bmod b m - a = (Int.bmod b m - b) + -(a - b) by ring]
  exact dvd_add Int.dvd_bmod_sub_self (dvd_neg.2 h)

/-- **The centred box of the split torus** `ℤᵈ ⧸ diagSplitLattice τ σ (2L)`: `[−2L, 2L)` in the
direction `τ`, `[−L, L)` in the others. -/
def diagSplitBox (τ : Fin d) (L : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦
    if i = τ then Finset.Ico (-(2 * L : ℤ)) (2 * L) else Finset.Ico (-(L : ℤ)) L

/-- **The reduction onto the centred box** modulo `diagSplitLattice τ σ (2L)`. -/
def diagSplitReduction (τ σ : Fin d) (L : ℕ) (y : Fin d → ℤ) : Fin d → ℤ :=
  fun i ↦ if i = τ then Int.bmod (y τ - y σ + Int.bmod (y σ) (2 * L)) (4 * L)
    else Int.bmod (y i) (2 * L)

/-- **The centred box is a fundamental domain of the split torus**, with the reduction
`diagSplitReduction` (Georgii (4.20)(2) for the regular action): the hypothesis of
`gibbsSpecification_periodicModification_plaquettePotential_bondsOver_apply` at LP's split tori. -/
theorem isTorusReduction_diagSplitReduction {τ σ : Fin d} (hτσ : τ ≠ σ) {L : ℕ} (hL : 0 < L) :
    IsTorusReduction (diagSplitLattice τ σ (2 * L)) (diagSplitBox τ L)
      (diagSplitReduction τ σ L) := by
  have h2 : 0 < 2 * L := by omega
  have h4 : 0 < 4 * L := by omega
  have hr2 : ∀ a : ℤ, -(L : ℤ) ≤ Int.bmod a (2 * L) ∧ Int.bmod a (2 * L) < L := fun a ↦ by
    have h1 := Int.le_bmod (x := a) h2
    have h1' := Int.bmod_lt (x := a) h2
    push_cast at h1 h1'
    omega
  have hr4 : ∀ a : ℤ, -(2 * L : ℤ) ≤ Int.bmod a (4 * L) ∧ Int.bmod a (4 * L) < 2 * L := fun a ↦ by
    have h1 := Int.le_bmod (x := a) h4
    have h1' := Int.bmod_lt (x := a) h4
    push_cast at h1 h1'
    omega
  have hs2 : ∀ a : ℤ, -(L : ℤ) ≤ a → a < L → Int.bmod a (2 * L) = a := fun a ha ha' ↦
    Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)
  have hs4 : ∀ a : ℤ, -(2 * L : ℤ) ≤ a → a < 2 * L → Int.bmod a (4 * L) = a := fun a ha ha' ↦
    Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)
  have hd2 : ∀ a : ℤ, (2 * L : ℤ) ∣ a - Int.bmod a (2 * L) := fun a ↦ by
    have := Int.dvd_bmod_sub_self (x := a) (m := 2 * L)
    push_cast at this
    rw [← dvd_neg, neg_sub]
    exact this
  have hd4 : ∀ a : ℤ, (4 * L : ℤ) ∣ a - Int.bmod a (4 * L) := fun a ↦ by
    have := Int.dvd_bmod_sub_self (x := a) (m := 4 * L)
    push_cast at this
    rw [← dvd_neg, neg_sub]
    exact this
  refine IsTorusReduction.of_sub_mem (fun y ↦ ?_) (fun y hy ↦ ?_) (fun y ↦ ?_) fun y y' h ↦ ?_
  · refine Fintype.mem_piFinset.2 fun i ↦ ?_
    by_cases hi : i = τ
    · subst hi
      simp only [diagSplitReduction, ite_true, Finset.mem_Ico]
      exact hr4 _
    · simp only [diagSplitReduction, hi, ite_false, Finset.mem_Ico]
      exact hr2 _
  · have hy' := Fintype.mem_piFinset.1 hy
    have hσ := hy' σ
    simp only [Ne.symm hτσ, ite_false, Finset.mem_Ico] at hσ
    funext i
    by_cases hi : i = τ
    · subst hi
      have hτ := hy' i
      simp only [ite_true, Finset.mem_Ico] at hτ
      simp only [diagSplitReduction, ite_true, hs2 _ hσ.1 hσ.2, sub_add_cancel]
      exact hs4 _ hτ.1 hτ.2
    · have hi' := hy' i
      simp only [hi, ite_false, Finset.mem_Ico] at hi'
      simp only [diagSplitReduction, hi, ite_false]
      exact hs2 _ hi'.1 hi'.2
  · refine mem_diagSplitLattice.2 ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i = τ
      · subst hi
        simp only [Pi.sub_apply, diagSplitReduction, ite_true]
        have e : y i - Int.bmod (y i - y σ + Int.bmod (y σ) (2 * L)) (4 * L) =
            (y σ - Int.bmod (y σ) (2 * L)) + ((y i - y σ + Int.bmod (y σ) (2 * L)) -
              Int.bmod (y i - y σ + Int.bmod (y σ) (2 * L)) (4 * L)) := by ring
        rw [e]
        push_cast
        have h24 : (2 * L : ℤ) ∣ 4 * L := ⟨2, by ring⟩
        exact dvd_add (hd2 _) (h24.trans (hd4 _))
      · simp only [Pi.sub_apply, diagSplitReduction, hi, ite_false]
        push_cast
        exact hd2 _
    · simp only [Pi.sub_apply, diagSplitReduction, ite_true, Ne.symm hτσ, ite_false]
      have e : y τ - Int.bmod (y τ - y σ + Int.bmod (y σ) (2 * L)) (4 * L) -
          (y σ - Int.bmod (y σ) (2 * L)) = (y τ - y σ + Int.bmod (y σ) (2 * L)) -
            Int.bmod (y τ - y σ + Int.bmod (y σ) (2 * L)) (4 * L) := by ring
      rw [e]
      push_cast
      rw [show (2 * (2 * L : ℤ)) = 4 * L by ring]
      exact hd4 _
  · obtain ⟨h1, h2'⟩ := mem_diagSplitLattice.1 h
    have hσ : Int.bmod (y σ) (2 * L) = Int.bmod (y' σ) (2 * L) :=
      Int.bmod_eq_bmod_of_dvd_sub h2 (by push_cast; exact h1 σ)
    funext i
    by_cases hi : i = τ
    · subst hi
      simp only [diagSplitReduction, ite_true]
      refine Int.bmod_eq_bmod_of_dvd_sub h4 ?_
      rw [hσ, show y i - y σ + Int.bmod (y' σ) (2 * L) -
        (y' i - y' σ + Int.bmod (y' σ) (2 * L)) = (y - y') i - (y - y') σ by
          simp only [Pi.sub_apply]; ring]
      push_cast at h2' ⊢
      rw [show (4 * L : ℤ) = 2 * (2 * L) by ring]
      exact h2'
    · simp only [diagSplitReduction, hi, ite_false]
      exact Int.bmod_eq_bmod_of_dvd_sub h2 (by push_cast; exact h1 i)

/-- The cube `[−(n + 1), n + 1)ᵈ` lies in the centred box of half side `n + 1`. -/
theorem latticeBox_subset_diagSplitBox (τ : Fin d) (n : ℕ) :
    latticeBox d n ⊆ diagSplitBox τ (n + 1) := by
  intro x hx
  refine Fintype.mem_piFinset.2 fun i ↦ ?_
  have h := mem_latticeBox.1 hx i
  rw [Finset.mem_Ico, intBoxLeft, intBoxLen] at h
  by_cases hi : i = τ
  · subst hi
    simp only [ite_true, Finset.mem_Ico]
    push_cast
    omega
  · simp only [hi, ite_false, Finset.mem_Ico]
    push_cast
    omega

/-- **The bonds of the centred boxes exhaust the bonds of `ℤᵈ`.** -/
theorem tendsto_bondsOver_diagSplitBox (τ : Fin d) :
    Filter.Tendsto (fun n : ℕ ↦ bondsOver (diagSplitBox τ (n + 1))) Filter.atTop
      Filter.atTop := by
  classical
  refine Filter.tendsto_atTop_atTop.2 fun T ↦ ?_
  obtain ⟨n₀, hn₀⟩ := Filter.tendsto_atTop_atTop.1 tendsto_latticeBox_atTop
    (T.image LatticeLink.site)
  exact ⟨n₀, fun n hn l hl ↦ mem_bondsOver.2
    (latticeBox_subset_diagSplitBox τ n (hn₀ n hn (Finset.mem_image_of_mem _ hl)))⟩

end DiagSplitBox

end LatticeGauge

/-! ### The limits of perturbed periodic-boundary laws

YM4/LP L1089–1105 (with Lemma `lem:lp-compactness`, L258–266) at the generality of a potential.
Laws `L_k` that agree on the events of the boxes `Δ_k` with the periodic-boundary Gibbs
distributions of a periodic `Φ' ∈ ℬ` for every boundary condition (as the lifted tilted torus laws
do) have weak limit points that are Gibbs measures of `Φ'`, inherit every continuous symmetry and
the reflection positivity the laws have eventually, and the lower bounds of a bounded Borel local
test (`exists_mem_GP_of_periodicLaws`). Along `t → 0` the Gibbs measures of `Φ + tΨ` keep these
properties in the limit, a Gibbs measure of `Φ` (`exists_mem_GP_of_add_smul`). -/

namespace Potential

section FoldLimits

open Filter Topology

/-- A symmetry of `Φ` and of `Ψ` is a symmetry of `Φ + tΨ`. -/
theorem map_add_smul_eq {S E : Type*} [MeasurableSpace E] {τ : Transformation S E}
    {Φ Ψ : Potential S E}
    (hΦ : Potential.map τ Φ = Φ) (hΨ : Potential.map τ Ψ = Ψ) (t : ℝ) :
    Potential.map τ (Φ + t • Ψ) = Φ + t • Ψ := by
  funext A η
  have h1 := congrFun (congrFun hΦ A) η
  have h2 := congrFun (congrFun hΨ A) η
  simp only [map_apply, add_apply, smul_apply] at h1 h2 ⊢
  rw [h1, h2]

/-- A law equal on an event `A` to the Gibbs distribution `γ_Δ(A|η)` for every `η` has that value
under the Gibbs distribution `μ γ_Δ` of every boundary law `μ`. -/
theorem bindPM_apply_of_forall_eq {S E : Type*} [Countable S] [MeasurableSpace E] (ν₀ : Measure E)
    [IsProbabilityMeasure ν₀] (β : ℝ) {Φ : Potential S E} [IsPotential Φ]
    [IsAbsolutelySummable Φ]
    {Δ : Finset S} {A : Set (S → E)} (hA : MeasurableSet A) {c : ℝ≥0∞}
    (h : ∀ η, gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν₀ β Δ η A = c)
    (μ : ProbabilityMeasure (S → E)) :
    (((gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν₀ β).bindPM Δ μ :
      ProbabilityMeasure (S → E)) : Measure (S → E)) A = c := by
  rw [Specification.coe_bindPM, Measure.bind_apply hA
    ((gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν₀ β).measurable_kernel_toMeasure
      _).aemeasurable, lintegral_congr h, lintegral_const, measure_univ, mul_one]

variable {P S E : Type*} [Countable S] [AddGroup P] [AddAction P S] [DecidableEq S]
  [MeasurableSpace E] [TopologicalSpace E] [PolishSpace E] [BorelSpace E] [CompactSpace E]
  [TopologicalSpace.PseudoMetrizableSpace E] {anchor : Finset S → S} (ν₀ : Measure E)
  [IsProbabilityMeasure ν₀] (β : ℝ)

/-- **The limits of laws carried by the periodic-boundary Gibbs distributions** (YM4/LP L1089–1097,
with `lem:lp-compactness` L258–263): let `Φ' ∈ ℬ` be invariant under a group `P` of periods acting
on the sites, `(G_k, Δ_k, π_k)` torus reductions with boxes `Δ_k ↑ S`, and let the laws `L_k`
agree on the events of `Δ_k` with the periodic-boundary Gibbs distributions `γ^{Φ̃'}_{Δ_k}(·|η)`
for every `η`. If the `L_k` are invariant under continuous maps `T_j` and `θ`, eventually
reflection positive at `θ` on the observables of each finite part of `Half`, and
`b − ε_k ≤ L_k(B)` eventually with `ε_k → 0` for a bounded Borel local test `B`, then some Gibbs
measure `ρ` of `Φ'` (a weak limit point of the `L_k`) has all of these properties and
`b ≤ ρ(B)`. -/
theorem exists_mem_GP_of_periodicLaws {Φ : Potential S E} [IsPotential Φ]
    [IsAbsolutelySummable Φ] {Gs : ℕ → AddSubgroup P} {Δs : ℕ → Finset S} {πs : ℕ → S → S}
    (hπ : ∀ k, IsTorusReduction (Gs k) (Δs k) (πs k)) (ha : IsEquivariantAnchor P anchor)
    (hΦ : ∀ g : P, Potential.map (actionShift E g) Φ = Φ) (hΔ : Tendsto Δs atTop atTop)
    (L : ℕ → ProbabilityMeasure (S → E))
    (hL : ∀ k η A, MeasurableSet[cylinderEvents (X := fun _ : S ↦ E) (Δs k : Set S)] A →
      haveI := isPotential_periodicModification_of_map_actionShift (Φ := Φ) (hπ k) ha hΦ
      haveI := isAbsolutelySummable_periodicModification_of_map_actionShift (Φ := Φ) (hπ k) ha hΦ
      gibbsSpecificationOfAbsolutelySummable (Φ := periodicModification Φ (Δs k) (πs k) anchor)
        ν₀ β (Δs k) η A = (L k : Measure (S → E)) A)
    {κ : Type*} {T : κ → (S → E) → S → E} (hTc : ∀ j, Continuous (T j))
    (hT : ∀ k j, MeasurePreserving (T j) (L k : Measure (S → E)) (L k))
    {θ : (S → E) → S → E} (hθc : Continuous θ)
    (hθ : ∀ k, MeasurePreserving θ (L k : Measure (S → E)) (L k)) {Half : Set S}
    (hRP : ∀ Λ : Finset S, (Λ : Set S) ⊆ Half → ∀ᶠ k in atTop,
      RandomField.IsReflectionPositiveOn (L k : Measure (S → E)) θ Λ)
    {B : (S → E) → ℝ} {ΛB : Finset S}
    (hBm : Measurable[cylinderEvents (X := fun _ : S ↦ E) (ΛB : Set S)] B) {C : ℝ}
    (hBC : ∀ F, |B F| ≤ C) {b : ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hlow : ∀ᶠ k in atTop, b - ε k ≤ ∫ F, B F ∂(L k : Measure (S → E))) :
    ∃ ρ ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν₀ β),
      (∀ j, MeasurePreserving (T j) (ρ : Measure (S → E)) ρ) ∧
      MeasurePreserving θ (ρ : Measure (S → E)) ρ ∧
      RandomField.IsReflectionPositive (ρ : Measure (S → E)) θ Half ∧
      b ≤ ∫ F, B F ∂(ρ : Measure (S → E)) := by
  have := fun k ↦ isPotential_periodicModification_of_map_actionShift (Φ := Φ) (hπ k) ha hΦ
  have := fun k ↦
    isAbsolutelySummable_periodicModification_of_map_actionShift (Φ := Φ) (hπ k) ha hΦ
  have : BorelSpace (S → E) := inferInstance
  have : CompactSpace (ProbabilityMeasure (S → E)) := inferInstance
  obtain ⟨ρ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq L
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hbind : ∀ k (A : Set (S → E)),
      MeasurableSet[cylinderEvents (X := fun _ : S ↦ E) (Δs k : Set S)] A →
      (((gibbsSpecificationOfAbsolutelySummable
        (Φ := periodicModification Φ (Δs k) (πs k) anchor) ν₀ β).bindPM (Δs k) (L k) :
          ProbabilityMeasure (S → E)) : Measure (S → E)) A = (L k : Measure (S → E)) A :=
    fun k A hA ↦ bindPM_apply_of_forall_eq ν₀ β (cylinderEvents_le_pi _ hA)
      (fun η ↦ hL k η A hA) _
  have hdomL : ∀ Λ : Finset S, ∀ᶠ k in atTop, ∀ ⦃A : Set (S → E)⦄,
      MeasurableSet[cylinderEvents (X := fun _ : S ↦ E) (Λ : Set S)] A →
      (L k : Measure (S → E)) A ≤
        (Real.toNNReal (Real.exp (2 * |β| * Φ.hamiltonianBound Λ)) •
          Measure.infinitePi (fun _ : S ↦ ν₀)) A := fun Λ ↦ by
    filter_upwards [eventually_bindPM_periodicModification_le ν₀ β hπ ha hΦ hΔ L Λ,
      hΔ.eventually (eventually_ge_atTop Λ)] with k hk hkΛ A hA
    rw [← hbind k A (cylinderEvents_mono (Finset.coe_subset.2 hkΛ) A hA)]
    exact hk hA
  have hloc := tendsto_withLocalConvergence_of_tendsto_of_eventually_le hlim _
    fun Λ ↦ hφt.eventually (hdomL Λ)
  have hlocB : Tendsto (fun i ↦ (WithSetwiseTopology.ofMeasure
      ((gibbsSpecificationOfAbsolutelySummable
        (Φ := periodicModification Φ (Δs (φ i)) (πs (φ i)) anchor) ν₀ β).bindPM (Δs (φ i))
          (L (φ i))) : WithLocalConvergence S E)) atTop
      (𝓝 (WithSetwiseTopology.ofMeasure ρ)) := by
    rw [tendsto_withLocalConvergence_iff] at hloc ⊢
    intro A hA
    obtain ⟨Λ, hAΛ⟩ := mem_localEvents_iff_cylinderEvents.1 hA
    refine (hloc A hA).congr' ?_
    filter_upwards [hφt.eventually (hΔ.eventually (eventually_ge_atTop Λ))] with i hi
    exact (hbind (φ i) A (cylinderEvents_mono (Finset.coe_subset.2 hi) A hAΛ)).symm
  have hGP := mem_GP_of_mapClusterPt_periodicModification_of_map_actionShift ν₀ β
    (G := fun i ↦ Gs (φ i)) (Δ := fun i ↦ Δs (φ i)) (π := fun i ↦ πs (φ i))
    (fun i ↦ hπ (φ i)) ha hΦ (hΔ.comp hφt) (fun i ↦ L (φ i)) hlocB.mapClusterPt
  have hθρ : MeasurePreserving θ (ρ : Measure (S → E)) ρ :=
    RandomField.measurePreserving_of_tendsto hlim hθc (Eventually.of_forall fun i ↦ hθ (φ i))
  have hBint := tendsto_integral_of_tendsto_withLocalConvergence hloc ΛB
    (f := fun F ↦ ((B F : ℝ) : ℂ)) (Complex.measurable_ofReal.comp hBm) (C := C)
    (fun F ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hBC F)
  have hre := (Complex.continuous_re.tendsto _).comp hBint
  simp only [Function.comp_def, integral_complex_ofReal, Complex.ofReal_re] at hre
  refine ⟨ρ, hGP, fun j ↦ RandomField.measurePreserving_of_tendsto hlim (hTc j)
    (Eventually.of_forall fun i ↦ hT (φ i) j), hθρ,
    RandomField.IsReflectionPositive.of_tendsto hlim hθc hθρ fun Λ hΛ ↦
      hφt.eventually (hRP Λ hΛ), ?_⟩
  have hb : Tendsto (fun i ↦ b - ε (φ i)) atTop (𝓝 b) := by
    simpa using tendsto_const_nhds.sub (hε.comp hφt)
  exact le_of_tendsto_of_tendsto hb hre (hφt.eventually hlow)

omit [DecidableEq S] in
/-- **The `t → 0` limit** (YM4/LP L1099–1105, with `lem:lp-compactness` L264–266): if `tᵢ → 0`
and `ρᵢ` are Gibbs measures of `Φ + tᵢΨ` invariant under continuous maps `T_j` and `θ`, reflection
positive at `θ` on `Half`, with `b ≤ ρᵢ(B)` for a bounded Borel local test `B`, then a weak limit
point `ρ` is a Gibbs measure of `Φ` with all of these properties. -/
theorem exists_mem_GP_of_add_smul {Φ Ψ : Potential S E} [IsPotential Φ] [IsAbsolutelySummable Φ]
    [IsPotential Ψ] [IsAbsolutelySummable Ψ] {ts : ℕ → ℝ} (hts : Tendsto ts atTop (𝓝 0))
    (ρs : ℕ → ProbabilityMeasure (S → E))
    (hρs : ∀ i, ρs i ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ + ts i • Ψ) ν₀ β))
    {κ : Type*} {T : κ → (S → E) → S → E} (hTc : ∀ j, Continuous (T j))
    (hT : ∀ i j, MeasurePreserving (T j) (ρs i : Measure (S → E)) (ρs i))
    {θ : (S → E) → S → E} (hθc : Continuous θ)
    (hθ : ∀ i, MeasurePreserving θ (ρs i : Measure (S → E)) (ρs i)) {Half : Set S}
    (hRP : ∀ i, RandomField.IsReflectionPositive (ρs i : Measure (S → E)) θ Half)
    {B : (S → E) → ℝ} {ΛB : Finset S}
    (hBm : Measurable[cylinderEvents (X := fun _ : S ↦ E) (ΛB : Set S)] B) {C : ℝ}
    (hBC : ∀ F, |B F| ≤ C) {b : ℝ} (hb : ∀ i, b ≤ ∫ F, B F ∂(ρs i : Measure (S → E))) :
    ∃ ρ ∈ GP (gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν₀ β),
      (∀ j, MeasurePreserving (T j) (ρ : Measure (S → E)) ρ) ∧
      MeasurePreserving θ (ρ : Measure (S → E)) ρ ∧
      RandomField.IsReflectionPositive (ρ : Measure (S → E)) θ Half ∧
      b ≤ ∫ F, B F ∂(ρ : Measure (S → E)) := by
  have : BorelSpace (S → E) := inferInstance
  have : CompactSpace (ProbabilityMeasure (S → E)) := inferInstance
  obtain ⟨ρ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq ρs
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hts' : Tendsto (fun i ↦ ts (φ i)) atTop (𝓝 0) := hts.comp hφt
  have hGP := mem_GP_of_mapClusterPt_add_smul ν₀ β (Ψ := Ψ) hts' (νs := fun i ↦ ρs (φ i))
    (fun i ↦ hρs (φ i)) hlim.mapClusterPt
  have hloc := tendsto_withLocalConvergence_add_smul ν₀ β (Ψ := Ψ) hts' (νs := fun i ↦ ρs (φ i))
    (fun i ↦ hρs (φ i)) hlim
  have hθρ : MeasurePreserving θ (ρ : Measure (S → E)) ρ :=
    RandomField.measurePreserving_of_tendsto hlim hθc (Eventually.of_forall fun i ↦ hθ (φ i))
  have hBint := tendsto_integral_of_tendsto_withLocalConvergence hloc ΛB
    (f := fun F ↦ ((B F : ℝ) : ℂ)) (Complex.measurable_ofReal.comp hBm) (C := C)
    (fun F ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hBC F)
  have hre := (Complex.continuous_re.tendsto _).comp hBint
  simp only [Function.comp_def, integral_complex_ofReal, Complex.ofReal_re] at hre
  refine ⟨ρ, hGP, fun j ↦ RandomField.measurePreserving_of_tendsto hlim (hTc j)
    (Eventually.of_forall fun i ↦ hT (φ i) j), hθρ,
    RandomField.IsReflectionPositive.of_tendsto hlim hθc hθρ fun Λ hΛ ↦
      Eventually.of_forall fun i ↦ hRP (φ i) Λ hΛ, ?_⟩
  exact ge_of_tendsto' hre fun i ↦ hb (φ i)

end FoldLimits

end Potential

/-! ### The lattice symmetries of `ℤᵈ` on the periodic continuations

YM4/LP L1018–1019, L1081–1093: the translations and the mirror `x_τ − x_σ = k` of `ℤᵈ` act on the
periodic continuation of a torus field as the torus translations and the torus reflection in the
face `k` (`diagLinkRefl`). -/

namespace LatticeGauge

section LiftSymmetry

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {G : Type*}

/-- **A translation of `ℤᵈ` acts on the periodic continuation as the torus translation**:
`τ_v Ũ = (U ∘ T_{[v]})~`. -/
theorem linkShift_linkQuotientPullback (v : Fin d → ℤ)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    linkShift v (linkQuotientPullback Γ U) =
      linkQuotientPullback Γ (U ∘ LatticeLink.congr (Equiv.addLeft (v : (Fin d → ℤ) ⧸ Γ))
        (Equiv.refl (Fin d))) := by
  funext l
  change U ⟨((l.site + v : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ), l.dir⟩ =
    U ⟨(v : (Fin d → ℤ) ⧸ Γ) + (l.site : (Fin d → ℤ) ⧸ Γ), l.dir⟩
  rw [QuotientAddGroup.mk_add, add_comm]

/-- The diagonal normal `e_τ − e_σ` has norm `2`. -/
theorem dotProduct_single_sub_single_self {τ σ : Fin d} (hτσ : τ ≠ σ) :
    (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ⬝ᵥ (Pi.single τ 1 - Pi.single σ 1) = 2 := by
  simp only [sub_dotProduct, dotProduct_sub, single_dotProduct, Pi.single_eq_same,
    Pi.single_eq_of_ne hτσ, Pi.single_eq_of_ne hτσ.symm]
  norm_num

/-- **The reflection in the mirror `x_τ − x_σ = k` on the sites**: `x ↦ x ∘ (τ σ) + k (e_τ − e_σ)`,
the torus reflection `diagRefl` before the quotient. -/
theorem mirrorReflection_single_sub_single_smul {τ σ : Fin d} (hτσ : τ ≠ σ)
    (hn : (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ⬝ᵥ (Pi.single τ 1 - Pi.single σ 1) ∣ 2)
    (k : ℤ) (x : Fin d → ℤ) :
    AffineSignedPerm.mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k • x =
      x ∘ Equiv.swap τ σ + k • (Pi.single τ 1 - Pi.single σ 1) := by
  rw [AffineSignedPerm.mirrorReflection_smul (R := ℤ), dotProduct_single_sub_single_self hτσ]
  simp only [Int.cast_id]
  have hx : (fun i ↦ (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) i) ⬝ᵥ x = x τ - x σ := by
    change (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ⬝ᵥ x = _
    rw [sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul]
  rw [hx, show (2 : ℤ) / 2 = 1 by norm_num, one_mul]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  by_cases hτ : i = τ
  · subst hτ
    simp [hτσ]
    ring
  · by_cases hσ : i = σ
    · subst hσ
      simp [Ne.symm hτσ]
      ring
    · simp [hτ, hσ, Equiv.swap_apply_of_ne_of_ne hτ hσ]

variable [Group G] [MeasurableSpace G] [MeasurableInv G]

/-- **The mirror `x_τ − x_σ = k` acts on the periodic continuations as the torus reflection in
the face `k`**: `θ_k Ũ = (U ∘ R_k)~` (no link is reversed by a diagonal reflection with normal
`e_τ − e_σ`). -/
theorem toFun_mirrorReflection_linkQuotientPullback {τ σ : Fin d} (hτσ : τ ≠ σ)
    (hn : (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ⬝ᵥ (Pi.single τ 1 - Pi.single σ 1) ∣ 2)
    (k : ℤ) {hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ}
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    (latticeIsometry (R := ℤ) (G := G)
        (AffineSignedPerm.mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k)).toFun
        (linkQuotientPullback Γ U) = linkQuotientPullback Γ (U ∘ diagLinkRefl τ σ k hswap) := by
  set g := AffineSignedPerm.mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k with hg
  have hsmul : ∀ x : Fin d → ℤ,
      g • x = x ∘ Equiv.swap τ σ + k • (Pi.single τ 1 - Pi.single σ 1) :=
    mirrorReflection_single_sub_single_smul hτσ hn k
  have hdir : ∀ μ, g.right.right μ = Equiv.swap τ σ μ ∧ g.right.left (g.right.right μ) = 1 := by
    intro μ
    have h := AffineSignedPerm.smul_add_single g (0 : Fin d → ℤ) μ
    rw [zero_add, hsmul, hsmul] at h
    simp only [Pi.zero_comp, zero_add] at h
    rw [add_comm (Pi.single μ 1 ∘ Equiv.swap τ σ)] at h
    have h1 := add_left_cancel h
    have h2 := congrFun h1 (Equiv.swap τ σ μ)
    simp only [Function.comp_apply, Equiv.swap_apply_self, Pi.single_eq_same, Pi.smul_apply,
      smul_eq_mul] at h2
    by_cases hμ : g.right.right μ = Equiv.swap τ σ μ
    · refine ⟨hμ, ?_⟩
      rw [hμ, Pi.single_eq_same, mul_one] at h2
      rw [hμ]
      exact Units.val_eq_one.1 h2.symm
    · rw [Pi.single_eq_of_ne (Ne.symm hμ), mul_zero] at h2
      exact absurd h2 one_ne_zero
  funext l
  have hs := latticeIsometry_mirrorReflection_sites_symm (G := G) hn k
  change (latticeIsometry (R := ℤ) (G := G) g).spin l (linkQuotientPullback Γ U
    ((latticeIsometry (R := ℤ) (G := G) g).sites.symm l)) = _
  rw [← hg] at hs
  rw [hs]
  have hsites : (latticeIsometry (R := ℤ) (G := G) g).sites l =
      ⟨g • l.site, Equiv.swap τ σ l.dir⟩ := by
    rw [latticeIsometry_apply]
    change edgeLink (fun i ↦ (Pi.single i 1 : Fin d → ℤ)) (g • l.site) (g.right.right l.dir)
      (g.right.left (g.right.right l.dir)) = _
    rw [(hdir l.dir).2, (hdir l.dir).1]
    simp only [edgeLink, ↓reduceIte]
  have hspin : (latticeIsometry (R := ℤ) (G := G) g).spin l = MeasurableEquiv.refl G := by
    rw [latticeIsometry_apply]
    change (if g.right.left (g.right.right (g.right.right.symm l.dir)) = 1 then
      MeasurableEquiv.refl G else MeasurableEquiv.inv G) = _
    rw [(hdir _).2]
    simp only [↓reduceIte]
  rw [hspin, hsites]
  change U ⟨((g • l.site : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ), Equiv.swap τ σ l.dir⟩ =
    U ⟨diagRefl τ σ k hswap (l.site : (Fin d → ℤ) ⧸ Γ), Equiv.swap τ σ l.dir⟩
  rw [diagRefl_mk, hsmul]

end LiftSymmetry

end LatticeGauge

/-! ### The symmetries of the folded law on the split tori

YM4/LP L1029–1033 ("invariant under `Q_f` and all face reflections") and L1066–1068: two face
reflections compose to a translation along the normal, and a tangential translation commutes with
every face reflection; so the folded source sum `S_f` of a tangentially invariant slab source is
invariant under both, and so is the folded law. -/

namespace LatticeGauge

section FoldSymmetry

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {τ σ : Fin d} {G : Type*}
  {hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ}

/-- **Two face reflections compose to a translation along the normal**:
`R_a ∘ R_b = T_{(a − b)(e_τ − e_σ)}` on the links of the torus. -/
theorem diagLinkRefl_diagLinkRefl_eq_congr (hτσ : τ ≠ σ) (a b : ℤ)
    (l : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) :
    diagLinkRefl τ σ a hswap (diagLinkRefl τ σ b hswap l) =
      LatticeLink.congr (Equiv.addLeft ((((a - b) • (Pi.single τ 1 - Pi.single σ 1) :
        Fin d → ℤ)) : (Fin d → ℤ) ⧸ Γ)) (Equiv.refl (Fin d)) l := by
  obtain ⟨x, μ⟩ := l
  simp only [diagLinkRefl_apply, LatticeLink.congr_apply, Equiv.coe_addLeft, Equiv.refl_apply,
    Equiv.swap_apply_self]
  congr 1
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [diagRefl_mk, diagRefl_mk, ← QuotientAddGroup.mk_add]
    refine congrArg _ (funext fun i ↦ ?_)
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Equiv.swap_apply_self]
    by_cases hτ : i = τ
    · subst hτ
      simp [hτσ, Ne.symm hτσ]
      ring
    · by_cases hσ : i = σ
      · subst hσ
        simp [hτσ, Ne.symm hτσ]
        ring
      · simp [Equiv.swap_apply_of_ne_of_ne hτ hσ, hτ, hσ]

/-- **A tangential translation commutes with every face reflection**: for `p τ = p σ`,
`R_k ∘ T_{[p]} = T_{[p]} ∘ R_k` on the links of the torus. -/
theorem diagLinkRefl_congr_addLeft_of_eq {p : Fin d → ℤ} (hp : p τ = p σ) (k : ℤ)
    (l : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) :
    diagLinkRefl τ σ k hswap (LatticeLink.congr (Equiv.addLeft (p : (Fin d → ℤ) ⧸ Γ))
        (Equiv.refl (Fin d)) l) =
      LatticeLink.congr (Equiv.addLeft (p : (Fin d → ℤ) ⧸ Γ)) (Equiv.refl (Fin d))
        (diagLinkRefl τ σ k hswap l) := by
  obtain ⟨x, μ⟩ := l
  simp only [diagLinkRefl_apply, LatticeLink.congr_apply, Equiv.coe_addLeft, Equiv.refl_apply]
  congr 1
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [← QuotientAddGroup.mk_add, diagRefl_mk, diagRefl_mk, ← QuotientAddGroup.mk_add]
    refine congrArg _ (funext fun i ↦ ?_)
    have hpi : p (Equiv.swap τ σ i) = p i := by
      by_cases hτ : i = τ
      · subst hτ
        simp [hp]
      · by_cases hσ : i = σ
        · subst hσ
          simp [hp]
        · rw [Equiv.swap_apply_of_ne_of_ne hτ hσ]
    simp only [Function.comp_apply, Pi.add_apply, hpi]
    abel

/-- **A tangential translation commutes with every face reflection of the observables**. -/
theorem torusShiftAut_mul_diagReflAut_of_eq {p : Fin d → ℤ} (hp : p τ = p σ) (k : ℤ) :
    torusShiftAut (G := G) (p : (Fin d → ℤ) ⧸ Γ) * diagReflAut τ σ k hswap =
      diagReflAut τ σ k hswap * torusShiftAut (p : (Fin d → ℤ) ⧸ Γ) := by
  refine MulEquiv.ext fun F ↦ funext fun U ↦ ?_
  simp only [MulAut.mul_apply, torusShiftAut_apply, diagReflAut_apply]
  congr 2
  funext l
  simp only [Function.comp_apply, diagLinkRefl_congr_addLeft_of_eq hp]

/-- **The folded sum is invariant under a tangential translation leaving the source invariant**
(LP L1031: "invariant under `Q_f`", tangential part). -/
theorem diagFoldSum_comp_congr_addLeft_of_eq {p : Fin d → ℤ} (hp : p τ = p σ) (k₀ H : ℤ)
    (M : ℕ) [NeZero M] (s : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ)
    (hs : ∀ U, s (U ∘ LatticeLink.congr (Equiv.addLeft (p : (Fin d → ℤ) ⧸ Γ))
      (Equiv.refl (Fin d))) = s U) (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    diagFoldSum τ σ hswap k₀ H M s (U ∘ LatticeLink.congr (Equiv.addLeft
        (p : (Fin d → ℤ) ⧸ Γ)) (Equiv.refl (Fin d))) = diagFoldSum τ σ hswap k₀ H M s U := by
  set S := torusShiftAut (G := G) (p : (Fin d → ℤ) ⧸ Γ) with hS
  have hc : ∀ k, MulAut.conj S (diagReflAut τ σ k hswap) = diagReflAut τ σ k hswap := fun k ↦ by
    rw [MulAut.conj_apply, hS, torusShiftAut_mul_diagReflAut_of_eq hp, mul_assoc,
      mul_inv_cancel, mul_one]
  have hx : S (fun U ↦ (s U : ℂ)) = fun U ↦ (s U : ℂ) := funext fun U ↦ by
    simp only [hS, torusShiftAut_apply, hs]
  unfold diagFoldSum
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  set W := wallCopy (diagReflAut (G := G) τ σ k₀ hswap) (diagReflAut τ σ (k₀ + H) hswap) 0
    (z.val : ℤ) with hW
  have key := map_wallCopy (MulAut.conj S) (diagReflAut (G := G) τ σ k₀ hswap)
    (diagReflAut τ σ (k₀ + H) hswap) 0 (z.val : ℤ)
  rw [hc, hc, ← hW, MulAut.conj_apply] at key
  have hSW : S * W = W * S := by
    calc S * W = S * W * S⁻¹ * S := by group
      _ = W * S := by rw [key]
  have h := DFunLike.congr_fun hSW (fun U ↦ (s U : ℂ))
  rw [MulAut.mul_apply, MulAut.mul_apply, hx] at h
  have h' := congrFun h U
  rw [hS, torusShiftAut_apply] at h'
  rw [h']

/-- **The folded sum is invariant under the translations by `jH (e_τ − e_σ)`** (LP L1032–1033:
"translations by `2w` and reflection at height `c + H` generate the normal action"): such a
translation is the product of the reflections in the faces `k₀ + jH` and `k₀`. -/
theorem diagFoldSum_comp_congr_addLeft_smul (hτσ : τ ≠ σ) {m : ℕ}
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ) {M H : ℕ} [NeZero M]
    (hmMH : m = M * H) (k₀ : ℤ) (s : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ) (j : ℤ)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    diagFoldSum τ σ hswap k₀ H M s (U ∘ LatticeLink.congr (Equiv.addLeft
        ((((j * H) • (Pi.single τ 1 - Pi.single σ 1) : Fin d → ℤ)) : (Fin d → ℤ) ⧸ Γ))
        (Equiv.refl (Fin d))) = diagFoldSum τ σ hswap k₀ H M s U := by
  set v : ℤ := ((j : ZMod (2 * M)).val : ℤ) with hv
  have h2M : ((2 * M : ℕ) : ℤ) ∣ j - v := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
    rw [hv, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
  have hm' : (m : ℤ) = M * H := by rw [hmMH]; push_cast; ring
  have hcls : ((((j * H) • (Pi.single τ 1 - Pi.single σ 1) : Fin d → ℤ)) : (Fin d → ℤ) ⧸ Γ) =
      (((((k₀ + v * H) - (k₀ + ((0 : ZMod (2 * M)).val : ℤ) * H)) •
        (Pi.single τ 1 - Pi.single σ 1) : Fin d → ℤ)) : (Fin d → ℤ) ⧸ Γ) := by
    rw [QuotientAddGroup.eq]
    obtain ⟨c, hc⟩ := h2M
    have e : -((j * H) • (Pi.single τ 1 - Pi.single σ 1) : Fin d → ℤ) +
        ((k₀ + v * H) - (k₀ + ((0 : ZMod (2 * M)).val : ℤ) * H)) •
          (Pi.single τ 1 - Pi.single σ 1) =
        (-(2 * c)) • ((m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ)) := by
      funext i
      simp only [ZMod.val_zero, Nat.cast_zero, zero_mul, add_zero, Pi.add_apply, Pi.neg_apply,
        Pi.smul_apply, smul_eq_mul]
      push_cast at hc
      linear_combination (-((H : ℤ) * (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) i)) * hc +
        (2 * c * (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) i) * hm'
    rw [e]
    exact Γ.zsmul_mem hmem _
  have hcomp : U ∘ LatticeLink.congr (Equiv.addLeft
      ((((j * H) • (Pi.single τ 1 - Pi.single σ 1) : Fin d → ℤ)) : (Fin d → ℤ) ⧸ Γ))
        (Equiv.refl (Fin d)) =
      (U ∘ diagLinkRefl τ σ (k₀ + v * H) hswap) ∘
        diagLinkRefl τ σ (k₀ + ((0 : ZMod (2 * M)).val : ℤ) * H) hswap := by
    funext l
    simp only [Function.comp_apply, diagLinkRefl_diagLinkRefl_eq_congr hτσ, hcls]
  rw [hcomp, diagFoldSum_comp_diagLinkRefl hmem hmMH k₀ s 0,
    diagFoldSum_comp_diagLinkRefl hmem hmMH k₀ s (j : ZMod (2 * M))]

end FoldSymmetry

end LatticeGauge

/-! ### The tangential source of a local test on a split torus

YM4/LP L1000–1009, L1018–1019, L1040–1041: the tangential lattice `P_∥ = 2ℤᵈ ∩ n^⊥` of the normal
`n = e_τ − e_σ`, its image on the torus, and the slab source `s(U) = ∑_{a ∈ P_∥/Γ} B((U ∘ T_a)~)` of
a bounded Borel test `B` of the closed slab `k₀ ≤ x_τ − x_σ ≤ k₀ + H` of `ℤᵈ`. -/

namespace LatticeGauge

section TangentSource

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {τ σ : Fin d} {G : Type*}

variable (τ σ) in
/-- **The tangential lattice** `P_∥ = 2ℤᵈ ∩ (e_τ − e_σ)^⊥` (YM4/LP L1000, L1006–1009). -/
def diagTangent : AddSubgroup (Fin d → ℤ) :=
  piPeriods (fun _ : Fin d ↦ (2 : ℤ)) ⊓
    (Pi.evalAddMonoidHom (fun _ : Fin d ↦ ℤ) τ - Pi.evalAddMonoidHom (fun _ : Fin d ↦ ℤ) σ).ker

theorem mem_diagTangent {p : Fin d → ℤ} :
    p ∈ diagTangent τ σ ↔ (∀ i, (2 : ℤ) ∣ p i) ∧ p τ = p σ := by
  simp only [diagTangent, AddSubgroup.mem_inf, mem_piPeriods, Int.mem_zmultiples_iff,
    AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, Pi.evalAddMonoidHom_apply, sub_eq_zero]

open Classical in
variable (Γ τ σ) in
/-- **The tangential translations of the torus** `ℤᵈ ⧸ Γ`: the image of `P_∥`. -/
def diagTangentFinset [Fintype ((Fin d → ℤ) ⧸ Γ)] : Finset ((Fin d → ℤ) ⧸ Γ) :=
  Finset.univ.filter (· ∈ (diagTangent τ σ).map (QuotientAddGroup.mk' Γ))

theorem mem_diagTangentFinset [Fintype ((Fin d → ℤ) ⧸ Γ)] {a : (Fin d → ℤ) ⧸ Γ} :
    a ∈ diagTangentFinset Γ τ σ ↔ a ∈ (diagTangent τ σ).map (QuotientAddGroup.mk' Γ) := by
  classical
  simp [diagTangentFinset]

theorem mk_mem_diagTangentFinset [Fintype ((Fin d → ℤ) ⧸ Γ)] {p : Fin d → ℤ}
    (hp : p ∈ diagTangent τ σ) : ((p : (Fin d → ℤ) ⧸ Γ)) ∈ diagTangentFinset Γ τ σ :=
  mem_diagTangentFinset.2 (AddSubgroup.mem_map_of_mem _ hp)

/-- The translations of the torus compose: `(U ∘ T_a) ∘ T_b = U ∘ T_{a + b}`. -/
theorem comp_congr_addLeft_comp_congr_addLeft (a b : (Fin d → ℤ) ⧸ Γ)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    (U ∘ LatticeLink.congr (Equiv.addLeft a) (Equiv.refl (Fin d))) ∘
        LatticeLink.congr (Equiv.addLeft b) (Equiv.refl (Fin d)) =
      U ∘ LatticeLink.congr (Equiv.addLeft (a + b)) (Equiv.refl (Fin d)) := by
  funext l
  simp only [Function.comp_apply, LatticeLink.congr_apply, Equiv.coe_addLeft, Equiv.refl_apply,
    add_assoc]

variable (Γ τ σ) in
/-- **The tangential source** of a test `B` of the bonds of `ℤᵈ` on the torus `ℤᵈ ⧸ Γ`:
`s(U) = ∑_{a ∈ P_∥/Γ} B((U ∘ T_a)~)` (LP's slab-`0` exponent `∑_{v ∈ P_∥/JP_∥} (τ_v B)^Γ`,
L1040–1041). -/
def diagTangentSum [Fintype ((Fin d → ℤ) ⧸ Γ)]
    (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) : ℝ :=
  ∑ a ∈ diagTangentFinset Γ τ σ,
    B (linkQuotientPullback Γ (U ∘ LatticeLink.congr (Equiv.addLeft a) (Equiv.refl (Fin d))))

variable [Fintype ((Fin d → ℤ) ⧸ Γ)]

/-- **The tangential source is invariant under the tangential translations.** -/
theorem diagTangentSum_comp_congr_addLeft {p : Fin d → ℤ} (hp : p ∈ diagTangent τ σ)
    (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    diagTangentSum Γ τ σ B (U ∘ LatticeLink.congr (Equiv.addLeft (p : (Fin d → ℤ) ⧸ Γ))
      (Equiv.refl (Fin d))) = diagTangentSum Γ τ σ B U := by
  have hP : ((p : (Fin d → ℤ) ⧸ Γ)) ∈ (diagTangent τ σ).map (QuotientAddGroup.mk' Γ) :=
    AddSubgroup.mem_map_of_mem _ hp
  unfold diagTangentSum
  simp only [comp_congr_addLeft_comp_congr_addLeft]
  refine Finset.sum_nbij' (fun a ↦ (p : (Fin d → ℤ) ⧸ Γ) + a)
    (fun a ↦ -(p : (Fin d → ℤ) ⧸ Γ) + a) (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a _ ↦ ?_)
    (fun a _ ↦ ?_) (fun a _ ↦ rfl)
  · exact mem_diagTangentFinset.2 (AddSubgroup.add_mem _ hP (mem_diagTangentFinset.1 ha))
  · exact mem_diagTangentFinset.2 (AddSubgroup.add_mem _ (AddSubgroup.neg_mem _ hP)
      (mem_diagTangentFinset.1 ha))
  · simp only [neg_add_cancel_left]
  · simp only [add_neg_cancel_left]

variable [MeasurableSpace G]

/-- The tangential source of a bounded measurable test is measurable and bounded. -/
theorem measurable_diagTangentSum {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    (hB : Measurable B) : Measurable (diagTangentSum Γ τ σ B) :=
  Finset.measurable_sum _ fun _ _ ↦ hB.comp (measurable_linkQuotientPullback.comp
    (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _))

omit [MeasurableSpace G] in
theorem abs_diagTangentSum_le {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ} {C : ℝ}
    (hC : ∀ F, |B F| ≤ C) (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    |diagTangentSum Γ τ σ B U| ≤ (diagTangentFinset Γ τ σ).card * C := by
  unfold diagTangentSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ hC _

omit [Fintype ((Fin d → ℤ) ⧸ Γ)] [MeasurableSpace G] in
/-- **A bond of the closed slab `k₀ ≤ x_τ − x_σ ≤ k₀ + H` of `ℤᵈ` lies, after any tangential
translation, in the closed slab `0` of the torus** (when `H < 2m`). -/
theorem add_mk_mem_diagSlabLinks {m : ℕ} [NeZero m] {hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ}
    {k₀ : ℤ} {H : ℕ} (hH : H < 2 * m) {p : Fin d → ℤ} (hp : p τ = p σ)
    {l : LatticeLink (Fin d → ℤ) (Fin d)}
    (hl : ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      k₀ ≤ y τ - y σ ∧ y τ - y σ ≤ k₀ + H) :
    (⟨(p : (Fin d → ℤ) ⧸ Γ) + (l.site : (Fin d → ℤ) ⧸ Γ), l.dir⟩ :
      LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) ∈ diagSlabLinks τ σ k₀ H hdvd 0 := by
  have key : ∀ y : Fin d → ℤ, k₀ ≤ y τ - y σ → y τ - y σ ≤ k₀ + H →
      (diagCoord τ σ (k₀ + 0 * H) hdvd ((p + y : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)).val ≤ H := by
    intro y hy1 hy2
    rw [diagCoord_mk]
    have hval := ZMod.val_intCast (n := 2 * m) ((p + y) τ - (p + y) σ - (k₀ + 0 * H))
    have he : (p + y) τ - (p + y) σ - (k₀ + 0 * H) = y τ - y σ - k₀ := by
      simp only [Pi.add_apply, zero_mul, add_zero, hp]
      ring
    rw [he, Int.emod_eq_of_lt (by omega) (by push_cast; omega)] at hval
    rw [he]
    omega
  have h1 := hl l.site (Set.mem_insert _ _)
  have h2 := hl (l.site + Pi.single l.dir 1) (Set.mem_insert_of_mem _ rfl)
  refine ⟨?_, ?_⟩
  · rw [← QuotientAddGroup.mk_add]
    exact key _ h1.1 h1.2
  · rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, add_assoc]
    exact key _ h2.1 h2.2

/-- **The tangential source of a test of the closed slab depends on the slab `0` of the torus**
(the hypothesis `DependsOn s (diagSlabLinks … 0)` of the torus fold comparison). -/
theorem dependsOn_diagTangentSum {m : ℕ} [NeZero m] {hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ}
    {k₀ : ℤ} {H : ℕ} (hH : H < 2 * m) {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))}
    (hBm : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d)))] B)
    (hslab : ∀ l ∈ ΛB, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      k₀ ≤ y τ - y σ ∧ y τ - y σ ≤ k₀ + H) :
    DependsOn (diagTangentSum Γ τ σ B) (diagSlabLinks τ σ k₀ H hdvd 0) := by
  intro U U' hUU'
  unfold diagTangentSum
  refine Finset.sum_congr rfl fun a ha ↦ hBm.dependsOn_of_cylinderEvents fun l hl ↦ ?_
  obtain ⟨p, hp, rfl⟩ := AddSubgroup.mem_map.1 (mem_diagTangentFinset.1 ha)
  have hmem := add_mk_mem_diagSlabLinks (Γ := Γ) (hdvd := hdvd) hH (mem_diagTangent.1 hp).2
    (hslab l hl)
  exact hUU' _ hmem

end TangentSource

/-! ### Laws of periodic continuations -/

section LiftLaw

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {G : Type*} [MeasurableSpace G]

/-- **A symmetry of a torus law intertwined with a map of `ℤᵈ` preserves the law of the periodic
continuation**: if `g Ũ = (f U)~` and `f` preserves `μ`, then `g` preserves `lift_* μ`. -/
theorem measurePreserving_map_linkQuotientPullback
    {μ : Measure (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G)}
    {f : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G}
    (hf : MeasurePreserving f μ μ)
    {g : (LatticeLink (Fin d → ℤ) (Fin d) → G) → LatticeLink (Fin d → ℤ) (Fin d) → G}
    (hg : Measurable g) (hfg : ∀ U, g (linkQuotientPullback Γ U) = linkQuotientPullback Γ (f U)) :
    MeasurePreserving g (μ.map (linkQuotientPullback Γ)) (μ.map (linkQuotientPullback Γ)) := by
  refine ⟨hg, ?_⟩
  rw [Measure.map_map hg measurable_linkQuotientPullback,
    show g ∘ linkQuotientPullback Γ = linkQuotientPullback Γ ∘ f from funext hfg,
    ← Measure.map_map measurable_linkQuotientPullback hf.measurable, hf.map_eq]

/-- **Reflection positivity passes from a torus law to the law of the periodic continuation**: if
`θ Ũ = (U ∘ R)~` and the torus law is reflection positive for `R` on the bonds `Λ'`, the lifted
law is reflection positive for `θ` on every finite `Λ` whose projections lie in `Λ'`. -/
theorem isReflectionPositiveOn_map_linkQuotientPullback
    {μ : Measure (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G)}
    {R : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)}
    {θ : (LatticeLink (Fin d → ℤ) (Fin d) → G) → LatticeLink (Fin d → ℤ) (Fin d) → G}
    (hθm : Measurable θ) (hθ : ∀ U, θ (linkQuotientPullback Γ U) = linkQuotientPullback Γ (U ∘ R))
    {Λ' : Set (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d))}
    (hRP : RandomField.IsReflectionPositiveOn μ (fun U ↦ U ∘ R) Λ')
    {Λ : Set (LatticeLink (Fin d → ℤ) (Fin d))}
    (hΛ : ∀ l ∈ Λ, (⟨(l.site : (Fin d → ℤ) ⧸ Γ), l.dir⟩ :
      LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) ∈ Λ') :
    RandomField.IsReflectionPositiveOn (μ.map (linkQuotientPullback Γ)) θ Λ := by
  intro F hF hb
  have hFm : Measurable F := hF.mono (cylinderEvents_le_pi) le_rfl
  have hlift : Measurable[cylinderEvents (X := fun _ : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) ↦ G)
      Λ', cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G) Λ]
      (linkQuotientPullback (G := G) Γ) :=
    measurable_cylinderEvents_iff.2 fun l hl ↦ measurable_cylinderEvent_apply (hΛ l hl)
  rw [integral_map (φ := linkQuotientPullback Γ)
    (f := fun F' ↦ starRingEnd ℂ (F (θ F')) * F F') measurable_linkQuotientPullback.aemeasurable
    (by exact ((Complex.continuous_conj.measurable.comp (hFm.comp hθm)).mul
      hFm).aestronglyMeasurable)]
  simp only [hθ]
  obtain ⟨C, hC⟩ := hb
  exact hRP (fun U ↦ F (linkQuotientPullback Γ U)) (hF.comp hlift) ⟨C, fun U ↦ hC _⟩

end LiftLaw

end LatticeGauge

namespace LatticeGauge

section Half

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {τ σ : Fin d}

/-- The mirror functional of the diagonal mirror `x_τ − x_σ = k` at a site of `ℤᵈ`. -/
theorem mirrorFunctional_single_sub_single (hτσ : τ ≠ σ) (k : ℤ) (y : Fin d → ℤ) :
    AffineSignedPerm.mirrorFunctional (Pi.single τ 1 - Pi.single σ 1) k (fun i ↦ (y i : ℝ)) =
      ((y τ - y σ - k : ℤ) : ℝ) := by
  rw [AffineSignedPerm.mirrorFunctional, dotProduct_single_sub_single_self hτσ,
    AffineSignedPerm.intCast_dotProduct_intCast, sub_dotProduct, single_dotProduct,
    single_dotProduct]
  push_cast
  norm_num

/-- **A bond of the closed positive half of the mirror `x_τ − x_σ = k` of `ℤᵈ` lies in the closed
positive half of the torus reflection in the face `k`**, once its height above the mirror is at
most the half normal period `m`. -/
theorem mk_mem_diagPosLinks {m : ℕ} [NeZero m] {hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ}
    (hτσ : τ ≠ σ) {k : ℤ} {l : LatticeLink (Fin d → ℤ) (Fin d)}
    (hl : l ∈ mirrorHalfLinks (Pi.single τ 1 - Pi.single σ 1) k)
    (hle : ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)), y τ - y σ - k ≤ m) :
    (⟨(l.site : (Fin d → ℤ) ⧸ Γ), l.dir⟩ : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) ∈
      diagPosLinks τ σ k hdvd := by
  have key : ∀ y : Fin d → ℤ,
      0 ≤ AffineSignedPerm.mirrorFunctional (Pi.single τ 1 - Pi.single σ 1) k
        (fun i ↦ (y i : ℝ)) → y τ - y σ - k ≤ m →
      ((y : (Fin d → ℤ) ⧸ Γ)) ∈ diagPosHalf τ σ k hdvd := by
    intro y h0 h1
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    rw [mirrorFunctional_single_sub_single hτσ, Int.cast_nonneg_iff] at h0
    change (diagCoord τ σ k hdvd y).val ≤ m
    rw [diagCoord_mk]
    have hval := ZMod.val_intCast (n := 2 * m) (y τ - y σ - k)
    rw [Int.emod_eq_of_lt h0 (by push_cast; omega)] at hval
    omega
  obtain ⟨h0, h1⟩ := hl
  refine ⟨key _ h0 (hle _ (Set.mem_insert _ _)), ?_⟩
  rw [← QuotientAddGroup.mk_add]
  exact key _ h1 (hle _ (Set.mem_insert_of_mem _ rfl))

end Half

end LatticeGauge

/-! ### The copies of the folded sum as translations and reflections

YM4/LP L1024–1033: the product of the reflections in two faces is the translation by their
distance along the normal (`diagReflAut_mul_diagReflAut`), so the copy of the slab `0` into the slab
`2k` is the translation by `kH (e_τ − e_σ)` and the copy into the slab `2k + 1` its composition with
the reflection in the face `k₀ + H`: `S_f(U) = ∑_{k < M} (s(U ∘ T_{kH n}) + s(U ∘ T_{kH n} ∘ R₁))`
(`diagFoldSum_eq_sum_zmod`). -/

namespace LatticeGauge

section FoldWords

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {τ σ : Fin d} {G : Type*}
  {hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ}

/-- The translations of the observables compose: `S_a S_b = S_{a + b}`. -/
theorem torusShiftAut_add (a b : (Fin d → ℤ) ⧸ Γ) :
    torusShiftAut (G := G) (a + b) = torusShiftAut a * torusShiftAut b := by
  refine MulEquiv.ext fun F ↦ funext fun U ↦ ?_
  simp only [MulAut.mul_apply, torusShiftAut_apply, comp_congr_addLeft_comp_congr_addLeft]

theorem torusShiftAut_zero : torusShiftAut (G := G) (0 : (Fin d → ℤ) ⧸ Γ) = 1 := by
  refine MulEquiv.ext fun F ↦ funext fun U ↦ ?_
  simp only [torusShiftAut_apply, MulAut.one_apply]
  congr 1
  funext l
  simp [LatticeLink.congr_apply]

/-- `S_c^j = S_{j c}`. -/
theorem torusShiftAut_zpow (c : (Fin d → ℤ) ⧸ Γ) (j : ℤ) :
    torusShiftAut (G := G) c ^ j = torusShiftAut (j • c) := by
  induction j using Int.induction_on with
  | zero => rw [zpow_zero, zero_zsmul, torusShiftAut_zero]
  | succ j ih => rw [_root_.zpow_add_one, ih, add_zsmul, one_zsmul, torusShiftAut_add]
  | pred j ih =>
    have hinv : (torusShiftAut (G := G) c)⁻¹ = torusShiftAut (-c) := by
      rw [inv_eq_iff_mul_eq_one, ← torusShiftAut_add, add_neg_cancel, torusShiftAut_zero]
    rw [_root_.zpow_sub_one, ih, hinv, ← torusShiftAut_add, sub_zsmul, one_zsmul]

/-- **The product of two face reflections is a translation of the observables**:
`Θ_a Θ_b = S_{(a − b)(e_τ − e_σ)}`. -/
theorem diagReflAut_mul_diagReflAut (hτσ : τ ≠ σ) (a b : ℤ) :
    diagReflAut (G := G) τ σ a hswap * diagReflAut τ σ b hswap =
      torusShiftAut ((((a - b) • (Pi.single τ 1 - Pi.single σ 1) : Fin d → ℤ)) :
        (Fin d → ℤ) ⧸ Γ) := by
  refine MulEquiv.ext fun F ↦ funext fun U ↦ ?_
  simp only [MulAut.mul_apply, diagReflAut_apply, torusShiftAut_apply, Complex.conj_conj]
  congr 1
  funext l
  simp only [Function.comp_apply, diagLinkRefl_diagLinkRefl_eq_congr hτσ]

/-- **The copy into an even slab is a translation**: `copy(0 → 2k) = S_{kH n}`. -/
theorem wallCopy_diagReflAut_even (hτσ : τ ≠ σ) (k₀ H k : ℤ) :
    wallCopy (diagReflAut (G := G) τ σ k₀ hswap) (diagReflAut τ σ (k₀ + H) hswap) 0 (2 * k) =
      torusShiftAut ((((k * H) • (Pi.single τ 1 - Pi.single σ 1) : Fin d → ℤ)) :
        (Fin d → ℤ) ⧸ Γ) := by
  rw [wallCopy, ite_eq_left (by rw [zero_add]; exact even_two_mul k),
    diagReflAut_mul_diagReflAut hτσ, torusShiftAut_zpow, ← QuotientAddGroup.mk_zsmul]
  refine congrArg (fun x : Fin d → ℤ ↦ torusShiftAut (G := G) (x : (Fin d → ℤ) ⧸ Γ)) ?_
  rw [smul_smul, show ((0 : ℤ) - 2 * k) / 2 = -k by omega]
  congr 1
  ring

/-- **The copy into an odd slab is a translation after the reflection in the face `k₀`**:
`copy(0 → 2k + 1) = S_{(k + 1)H n} Θ₀`. -/
theorem wallCopy_diagReflAut_odd (hτσ : τ ≠ σ) (k₀ H k : ℤ) :
    wallCopy (diagReflAut (G := G) τ σ k₀ hswap) (diagReflAut τ σ (k₀ + H) hswap) 0
        (2 * k + 1) =
      torusShiftAut ((((((k + 1) * H) • (Pi.single τ 1 - Pi.single σ 1)) : Fin d → ℤ)) :
        (Fin d → ℤ) ⧸ Γ) * diagReflAut τ σ k₀ hswap := by
  have hodd : ¬ Even ((0 : ℤ) + (2 * k + 1)) := by
    rw [zero_add, Int.not_even_iff_odd]
    exact odd_two_mul_add_one k
  rw [wallCopy, ite_eq_right hodd, diagReflAut_mul_diagReflAut hτσ, torusShiftAut_zpow,
    ← QuotientAddGroup.mk_zsmul]
  refine congrArg (fun x : Fin d → ℤ ↦ torusShiftAut (G := G) (x : (Fin d → ℤ) ⧸ Γ) *
    diagReflAut τ σ k₀ hswap) ?_
  rw [smul_smul, show ((0 : ℤ) + (2 * k + 1) + 1) / 2 = k + 1 by omega]
  congr 1
  ring

end FoldWords

end LatticeGauge

namespace LatticeGauge

section FoldClasses

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {τ σ : Fin d} {G : Type*}

/-- **Even and odd slabs** in a range: `∑_{i < 2M} g i = ∑_{k < M} (g (2k) + g (2k + 1))`. -/
theorem sum_range_two_mul {R : Type*} [AddCommMonoid R] (g : ℕ → R) (M : ℕ) :
    ∑ i ∈ Finset.range (2 * M), g i = ∑ k ∈ Finset.range M, (g (2 * k) + g (2 * k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, add_assoc]

/-- **Even and odd slabs**: `∑_{z : ZMod 2M} g z = ∑_{k : ZMod M} (g (2k) + g (2k + 1))`. -/
theorem sum_zmod_two_mul {R : Type*} [AddCommMonoid R] (M : ℕ) [NeZero M] (g : ℕ → R) :
    ∑ z : ZMod (2 * M), g z.val = ∑ k : ZMod M, (g (2 * k.val) + g (2 * k.val + 1)) := by
  have key : ∀ (n : ℕ) [NeZero n] (f : ℕ → R),
      ∑ z : ZMod n, f z.val = ∑ i ∈ Finset.range n, f i := fun n _ f ↦
    Finset.sum_nbij' (fun z ↦ z.val) (fun i ↦ (i : ZMod n))
      (fun z _ ↦ Finset.mem_range.2 (ZMod.val_lt z)) (fun _ _ ↦ Finset.mem_univ _)
      (fun z _ ↦ ZMod.natCast_zmod_val z)
      (fun i hi ↦ ZMod.val_natCast_of_lt (Finset.mem_range.1 hi)) (fun _ _ ↦ rfl)
  rw [key, key M (fun k ↦ g (2 * k) + g (2 * k + 1)), sum_range_two_mul]

variable (τ σ) in
/-- **The folded period group** `Q_f = P_∥ ⊕ ℤ H (e_τ − e_σ)` (YM4/LP L1002, with `2w = H n`). -/
def diagFoldPeriods (H : ℕ) : AddSubgroup (Fin d → ℤ) :=
  diagTangent τ σ ⊔ AddSubgroup.zmultiples ((H : ℤ) • (Pi.single τ 1 - Pi.single σ 1))

open Classical in
variable (Γ τ σ) in
/-- **The folded translations of the torus** `ℤᵈ ⧸ Γ`: the image of `Q_f`. -/
def diagFoldFinset [Fintype ((Fin d → ℤ) ⧸ Γ)] (H : ℕ) : Finset ((Fin d → ℤ) ⧸ Γ) :=
  Finset.univ.filter (· ∈ (diagFoldPeriods τ σ H).map (QuotientAddGroup.mk' Γ))

variable [Fintype ((Fin d → ℤ) ⧸ Γ)]

theorem mem_diagFoldFinset {H : ℕ} {a : (Fin d → ℤ) ⧸ Γ} :
    a ∈ diagFoldFinset Γ τ σ H ↔ a ∈ (diagFoldPeriods τ σ H).map (QuotientAddGroup.mk' Γ) := by
  classical
  simp [diagFoldFinset]

/-- **The folded translations are the tangential ones shifted by `kH n`, `k < M`**:
`∑_{q ∈ Q_f/Γ} f q = ∑_{k : ZMod M} ∑_{a ∈ P_∥/Γ} f (kH n + a)` on a torus with half normal
period `m = MH` (`m n ∈ Γ`, `2m ∣ γ_τ − γ_σ`). -/
theorem sum_diagFoldFinset {R : Type*} [AddCommMonoid R] (hτσ : τ ≠ σ) {m : ℕ}
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) {M H : ℕ} [NeZero M] (hH : 0 < H)
    (hmMH : m = M * H) (f : (Fin d → ℤ) ⧸ Γ → R) :
    ∑ q ∈ diagFoldFinset Γ τ σ H, f q = ∑ k : ZMod M, ∑ a ∈ diagTangentFinset Γ τ σ,
      f (((((k.val : ℤ) * H) • (Pi.single τ 1 - Pi.single σ 1) : Fin d → ℤ) :
        (Fin d → ℤ) ⧸ Γ) + a) := by
  have hm : (m : ℤ) = M * H := by rw [hmMH]; push_cast; ring
  have hmpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  refine Eq.trans ?_ (Finset.sum_product' (s := Finset.univ) (t := diagTangentFinset Γ τ σ)
    (f := fun (k : ZMod M) a ↦ f (((((k.val : ℤ) * H) • (Pi.single τ 1 - Pi.single σ 1) :
      Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) + a)))
  symm
  refine Finset.sum_bij (fun x _ ↦ ((((x.1.val : ℤ) * H) • (Pi.single τ 1 - Pi.single σ 1) :
    Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) + x.2) (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
    (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨-, ha⟩ := Finset.mem_product.1 hx
    refine mem_diagFoldFinset.2 (AddSubgroup.add_mem _ (AddSubgroup.mem_map_of_mem _ ?_)
      (AddSubgroup.map_mono (f := QuotientAddGroup.mk' Γ) (le_sup_left (a := diagTangent τ σ)
        (b := AddSubgroup.zmultiples ((H : ℤ) • (Pi.single τ 1 - Pi.single σ 1))))
        (mem_diagTangentFinset.1 ha)))
    exact le_sup_right (a := diagTangent τ σ) (AddSubgroup.mem_zmultiples_iff.2
      ⟨(x.1.val : ℤ), by rw [smul_smul]⟩)
  · obtain ⟨-, hxa⟩ := Finset.mem_product.1 hx
    obtain ⟨-, hya⟩ := Finset.mem_product.1 hy
    obtain ⟨p, hp, hpx⟩ := AddSubgroup.mem_map.1 (mem_diagTangentFinset.1 hxa)
    obtain ⟨p', hp', hpy⟩ := AddSubgroup.mem_map.1 (mem_diagTangentFinset.1 hya)
    have hc := congrArg (diagCoord τ σ 0 hdvd) hxy
    rw [← hpx, ← hpy, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
      ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, diagCoord_mk, diagCoord_mk] at hc
    have e1 := (mem_diagTangent.1 hp).2
    have e2 := (mem_diagTangent.1 hp').2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hτσ, Pi.single_eq_of_ne hτσ.symm, smul_eq_mul, e1, e2] at hc
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hc
    have hdiv : (M : ℤ) ∣ (x.1.val : ℤ) - y.1.val := by
      obtain ⟨c, hc'⟩ := hd
      refine ⟨-c, ?_⟩
      have h2H : (0 : ℤ) < 2 * H := by positivity
      refine (mul_left_cancel₀ h2H.ne' ?_)
      push_cast at hc'
      rw [hm] at hc'
      linear_combination -hc'
    have hk : x.1 = y.1 := by
      refine ZMod.val_injective _ ?_
      have h1 : (x.1.val : ℤ) < M := by exact_mod_cast ZMod.val_lt x.1
      have h2 : (y.1.val : ℤ) < M := by exact_mod_cast ZMod.val_lt y.1
      have h1' : (0 : ℤ) ≤ x.1.val := Int.natCast_nonneg _
      have h2' : (0 : ℤ) ≤ y.1.val := Int.natCast_nonneg _
      obtain ⟨c, hc'⟩ := hdiv
      have : c = 0 := by
        by_contra hc0
        rcases lt_or_gt_of_ne hc0 with h | h <;> nlinarith
      rw [this, mul_zero, sub_eq_zero] at hc'
      exact_mod_cast hc'
    refine Prod.ext hk ?_
    rw [hk] at hxy
    exact add_left_cancel hxy
  · obtain ⟨v, hv, rfl⟩ := AddSubgroup.mem_map.1 (mem_diagFoldFinset.1 hb)
    obtain ⟨p, hp, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hv
    obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    refine ⟨((j : ZMod M), (p : (Fin d → ℤ) ⧸ Γ)), Finset.mem_product.2 ⟨Finset.mem_univ _,
      mk_mem_diagTangentFinset hp⟩, ?_⟩
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk_add, add_comm (p : (Fin d → ℤ) ⧸ Γ)]
    congr 1
    rw [QuotientAddGroup.eq]
    have hjM : ((M : ℕ) : ℤ) ∣ j - ((j : ZMod M).val : ℤ) := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
      rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨c, hc⟩ := hjM
    have e : -((((j : ZMod M).val : ℤ) * H) • (Pi.single τ 1 - Pi.single σ 1) : Fin d → ℤ) +
        j • ((H : ℤ) • (Pi.single τ 1 - Pi.single σ 1)) =
          c • ((m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ)) := by
      funext i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination ((H : ℤ) * (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) i) * hc -
        (c * (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) i) * hm
    rw [e]
    exact Γ.zsmul_mem hmem _

/-- The sum over the folded translations is invariant under a folded translation. -/
theorem sum_diagFoldFinset_add {R : Type*} [AddCommMonoid R] {H : ℕ} {c : (Fin d → ℤ) ⧸ Γ}
    (hc : c ∈ (diagFoldPeriods τ σ H).map (QuotientAddGroup.mk' Γ)) (f : (Fin d → ℤ) ⧸ Γ → R) :
    ∑ q ∈ diagFoldFinset Γ τ σ H, f (q + c) = ∑ q ∈ diagFoldFinset Γ τ σ H, f q := by
  refine Finset.sum_nbij' (· + c) (· - c) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    (fun q _ ↦ add_sub_cancel_right q c) (fun q _ ↦ sub_add_cancel q c) (fun _ _ ↦ rfl)
  · exact mem_diagFoldFinset.2 (AddSubgroup.add_mem _ (mem_diagFoldFinset.1 hq) hc)
  · exact mem_diagFoldFinset.2 (AddSubgroup.sub_mem _ (mem_diagFoldFinset.1 hq) hc)

/-- **The folded source sum is the sum over the folded translations of the translated and the
reflected copies** (YM4/LP's `S_f`, L1024–1027, with the reflection in the face `k₀`): on a torus
with half normal period `m = MH`, for the tangential source `s` of a test `B`,
`S_f(U) = ∑_{q ∈ Q_f/Γ} (B((U ∘ T_q)~) + B((U ∘ T_q ∘ R_{k₀})~))`. -/
theorem diagFoldSum_diagTangentSum (hτσ : τ ≠ σ) {m : ℕ}
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) {hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ}
    {M H : ℕ} [NeZero M] (hH : 0 < H) (hmMH : m = M * H) (k₀ : ℤ)
    (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    diagFoldSum τ σ hswap k₀ H M (diagTangentSum Γ τ σ B) U =
      ∑ q ∈ diagFoldFinset Γ τ σ H,
        (B (linkQuotientPullback Γ (U ∘ LatticeLink.congr (Equiv.addLeft q) (Equiv.refl _))) +
          B (linkQuotientPullback Γ ((U ∘ LatticeLink.congr (Equiv.addLeft q) (Equiv.refl _)) ∘
            diagLinkRefl τ σ k₀ hswap))) := by
  set c : (Fin d → ℤ) ⧸ Γ := ((((H : ℤ)) • (Pi.single τ 1 - Pi.single σ 1) : Fin d → ℤ) :
    (Fin d → ℤ) ⧸ Γ) with hc
  have hcmem : c ∈ (diagFoldPeriods τ σ H).map (QuotientAddGroup.mk' Γ) :=
    AddSubgroup.mem_map_of_mem _ (le_sup_right (a := diagTangent τ σ)
      (AddSubgroup.mem_zmultiples _))
  -- the tangential translations commute with the reflection in the face `k₀`
  have hR : ∀ (V : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G), ∀ a ∈ diagTangentFinset Γ τ σ,
      (V ∘ diagLinkRefl τ σ k₀ hswap) ∘ LatticeLink.congr (Equiv.addLeft a) (Equiv.refl _) =
        (V ∘ LatticeLink.congr (Equiv.addLeft a) (Equiv.refl _)) ∘
          diagLinkRefl τ σ k₀ hswap := by
    intro V a ha
    obtain ⟨p, hp, rfl⟩ := AddSubgroup.mem_map.1 (mem_diagTangentFinset.1 ha)
    funext l
    simp only [Function.comp_apply, QuotientAddGroup.mk'_apply,
      diagLinkRefl_congr_addLeft_of_eq (mem_diagTangent.1 hp).2]
  unfold diagFoldSum
  have h := sum_zmod_two_mul (R := ℝ) M (fun i : ℕ ↦ (wallCopy (diagReflAut (G := G) τ σ k₀ hswap)
    (diagReflAut τ σ (k₀ + H) hswap) 0 (i : ℤ) (fun U ↦ (diagTangentSum Γ τ σ B U : ℂ)) U).re)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
  rw [h]
  simp only [wallCopy_diagReflAut_even hτσ, wallCopy_diagReflAut_odd hτσ, MulAut.mul_apply,
    torusShiftAut_apply, diagReflAut_apply, Complex.conj_ofReal, Complex.ofReal_re]
  unfold diagTangentSum
  simp only [comp_congr_addLeft_comp_congr_addLeft]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · exact (sum_diagFoldFinset hτσ hmem hdvd hH hmMH (fun q ↦ B (linkQuotientPullback Γ
      (U ∘ LatticeLink.congr (Equiv.addLeft q) (Equiv.refl _))))).symm
  · have e : ∀ k : ZMod M, ((((((k.val : ℤ) + 1) * H) • (Pi.single τ 1 - Pi.single σ 1) :
        Fin d → ℤ)) : (Fin d → ℤ) ⧸ Γ) = ((((k.val : ℤ) * H) • (Pi.single τ 1 -
          Pi.single σ 1) : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) + c := fun k ↦ by
      rw [hc, ← QuotientAddGroup.mk_add, add_mul, one_mul, add_smul]
    rw [← sum_diagFoldFinset_add hcmem]
    rw [sum_diagFoldFinset hτσ hmem hdvd hH hmMH]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hR _ a ha, comp_congr_addLeft_comp_congr_addLeft, e, add_right_comm]

end FoldClasses

end LatticeGauge

/-! ### The folded interaction of `ℤᵈ`

YM4/LP L1024–1027, L1089–1091: the translated copies `τ_v B` and the reflected copies
`τ_v θ B`, `v ∈ Q_f`, of a bounded Borel test `B` as the local terms of a potential of `ℤᵈ`
(`Potential.ofLocal`), absolutely summable and invariant under the translations of `Q_f`. The sign
makes the Gibbs weight `e^{−βtΨ}` the tilt `e^{βt S_f}`. -/

namespace LatticeGauge

section FoldPotential

variable {d : ℕ} {τ σ : Fin d} {G : Type*} [MeasurableSpace G]

variable (τ σ) in
/-- **The supports of the folded interaction**: `v + ΛB` for the translated copy and
`v + θ⁻¹ ΛB` for the reflected copy, `v ∈ Q_f`. -/
def diagFoldSupp (θ : Transformation (LatticeLink (Fin d → ℤ) (Fin d)) G)
    (ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))) (H : ℕ) (b : diagFoldPeriods τ σ H × Bool) :
    Finset (LatticeLink (Fin d → ℤ) (Fin d)) :=
  (bif b.2 then ΛB.map θ.sites.symm.toEmbedding else ΛB).map
    (AddAction.toPerm (b.1 : Fin d → ℤ)).toEmbedding

variable (τ σ) in
/-- **The terms of the folded interaction**: `−B ∘ τ_v` and `−B ∘ θ ∘ τ_v`. -/
def diagFoldTerm (θ : Transformation (LatticeLink (Fin d → ℤ) (Fin d)) G)
    (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ) (H : ℕ) (b : diagFoldPeriods τ σ H × Bool)
    (ω : LatticeLink (Fin d → ℤ) (Fin d) → G) : ℝ :=
  -B (bif b.2 then θ.toFun (linkShift (b.1 : Fin d → ℤ) ω) else linkShift (b.1 : Fin d → ℤ) ω)

variable (τ σ) in
/-- **The folded interaction** `Ψ_f` of a test `B` of the bonds `ΛB` (YM4/LP L1024–1027 on `ℤᵈ`):
the potential of the local terms `diagFoldTerm` read on `diagFoldSupp`. -/
def diagFoldPotential (θ : Transformation (LatticeLink (Fin d → ℤ) (Fin d)) G)
    (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ)
    (ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))) (H : ℕ) :
    Potential (LatticeLink (Fin d → ℤ) (Fin d)) G :=
  ofLocal (diagFoldSupp τ σ θ ΛB H) (diagFoldTerm τ σ θ B H)

variable {θ : Transformation (LatticeLink (Fin d → ℤ) (Fin d)) G}
  {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))} {H : ℕ}

/-- The link `⟨x + v, μ⟩` read by `τ_v` is the translate `v +ᵥ ⟨x, μ⟩`. -/
theorem mk_add_eq_vadd (v : Fin d → ℤ) (l : LatticeLink (Fin d → ℤ) (Fin d)) :
    (⟨l.site + v, l.dir⟩ : LatticeLink (Fin d → ℤ) (Fin d)) = v +ᵥ l :=
  LatticeLink.ext (by rw [LatticeLink.vadd_site, add_comm]) rfl

/-- **A term reads only its support.** -/
theorem dependsOn_diagFoldTerm {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    (hB : DependsOn B (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d))))
    (b : diagFoldPeriods τ σ H × Bool) :
    DependsOn (diagFoldTerm τ σ θ B H b) (diagFoldSupp τ σ θ ΛB H b) := by
  intro ω ω' h
  obtain ⟨v, ε⟩ := b
  have hs : ∀ l ∈ (bif ε then ΛB.map θ.sites.symm.toEmbedding else ΛB),
      linkShift (v : Fin d → ℤ) ω l = linkShift (v : Fin d → ℤ) ω' l := fun l hl ↦ by
    change ω ⟨l.site + v, l.dir⟩ = ω' ⟨l.site + v, l.dir⟩
    rw [mk_add_eq_vadd]
    exact h _ (Finset.mem_map_of_mem _ hl)
  cases ε with
  | false => exact congrArg Neg.neg (hB fun l hl ↦ hs l hl)
  | true =>
    refine congrArg Neg.neg (hB fun l hl ↦ ?_)
    change θ.spin l (linkShift (v : Fin d → ℤ) ω (θ.sites.symm l)) =
      θ.spin l (linkShift (v : Fin d → ℤ) ω' (θ.sites.symm l))
    exact congrArg (θ.spin l) (hs _ (Finset.mem_map_of_mem θ.sites.symm.toEmbedding hl))

/-- **Every bond lies in finitely many supports.** -/
theorem finite_setOf_mem_diagFoldSupp (l : LatticeLink (Fin d → ℤ) (Fin d)) :
    {b : diagFoldPeriods τ σ H × Bool | l ∈ diagFoldSupp τ σ θ ΛB H b}.Finite := by
  classical
  set T : Finset ((Fin d → ℤ) × Bool) :=
    ((ΛB ∪ ΛB.map θ.sites.symm.toEmbedding).image fun a ↦ l.site - a.site) ×ˢ Finset.univ
  refine (T.finite_toSet.preimage (f := fun b : diagFoldPeriods τ σ H × Bool ↦
    ((b.1 : Fin d → ℤ), b.2)) fun b _ b' _ h ↦ ?_).subset fun b hb ↦ ?_
  · obtain ⟨⟨v, hv⟩, ε⟩ := b
    obtain ⟨⟨v', hv'⟩, ε'⟩ := b'
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · obtain ⟨a, ha, hal⟩ := Finset.mem_map.1 hb
    have hsite : l.site - a.site = (b.1 : Fin d → ℤ) := by
      rw [← hal]
      simp only [Equiv.toEmbedding_apply, AddAction.toPerm_apply, LatticeLink.vadd_site]
      abel
    refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨a, ?_, hsite⟩,
      Finset.mem_univ _⟩)
    cases hε : b.2 <;> simp only [hε, Bool.cond_false, Bool.cond_true] at ha
    · exact Finset.mem_union_left _ ha
    · exact Finset.mem_union_right _ ha

/-- The terms of the folded interaction are measurable. -/
theorem measurable_diagFoldTerm {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    (hBm : Measurable B) (b : diagFoldPeriods τ σ H × Bool) :
    Measurable (diagFoldTerm τ σ θ B H b) := by
  obtain ⟨v, ε⟩ := b
  cases ε
  · exact (hBm.comp (measurable_linkShift _)).neg
  · exact (hBm.comp (θ.measurable_toFun.comp (measurable_linkShift _))).neg

/-- **The folded interaction is a potential** (Georgii (2.2)(i)) for a test of a nonempty set of
bonds (enlarge `ΛB` otherwise). -/
theorem isPotential_diagFoldPotential {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    (hBm : Measurable B) (hB : DependsOn B (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d))))
    (hΛ : ΛB.Nonempty) : IsPotential (diagFoldPotential τ σ θ B ΛB H) := by
  refine isPotential_ofLocal (fun A ↦ ?_) fun b ↦
    (measurable_diagFoldTerm hBm b).cylinderEvents_of_dependsOn (dependsOn_diagFoldTerm hB b)
  rcases A.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · refine Set.finite_empty.subset fun b hb ↦ ?_
    have hb' : diagFoldSupp τ σ θ ΛB H b = ∅ := hb
    have hne : (diagFoldSupp τ σ θ ΛB H b).Nonempty := by
      refine Finset.Nonempty.map ?_
      cases hε : b.2
      · exact hΛ
      · exact hΛ.map
    rw [hb'] at hne
    exact Finset.not_nonempty_empty hne
  · exact (finite_setOf_mem_diagFoldSupp i).subset (preimage_singleton_subset_setOf_mem hi)

/-- **The folded interaction of a bounded test is absolutely summable** (Georgii (2.11)). -/
theorem isAbsolutelySummable_diagFoldPotential {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    {C : ℝ} (hC : ∀ F, |B F| ≤ C) : IsAbsolutelySummable (diagFoldPotential τ σ θ B ΛB H) :=
  isAbsolutelySummable_ofLocal (fun l ↦ finite_setOf_mem_diagFoldSupp l) fun b ↦
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (iSup_le fun η ↦ by
      rw [Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨v, ε⟩ := b
      cases ε
      · simpa only [diagFoldTerm, Bool.cond_false, abs_neg] using hC _
      · simpa only [diagFoldTerm, Bool.cond_true, abs_neg] using hC _)

end FoldPotential

end LatticeGauge

/-! ### The perturbed periodic-boundary laws of the split tori

YM4/LP L1089–1091: the folded interaction `Ψ_f` is invariant under `Q_f`
(`map_actionShift_diagFoldPotential`), its periodic Hamiltonian over the bonds of a fundamental
domain of a split torus `Γ ≤ Q_f` is `−S_f` (`hamiltonian_periodicModification_diagFoldPotential`),
and the periodic-boundary Gibbs distributions of `Φ_W + tΨ_f` are the lifted folded laws, the
torus Wilson law tilted by `β t S_f`
(`gibbsSpecification_periodicModification_add_smul_diagFoldPotential_apply`). -/

namespace Potential

section AddSmul

variable {S E : Type*} [MeasurableSpace E] [DecidableEq S]

/-- **The periodic modification is linear** (Georgii (4.20)(2)): for potentials with convergent
representative series, `(Φ + tΨ)~ = Φ̃ + tΨ̃`. -/
theorem periodicModification_add_smul {Φ Ψ : Potential S E} {Δ : Finset S} {π : S → S}
    {anchor : Finset S → S} (hΦ : HasSummableRepSeries Φ Δ π anchor)
    (hΨ : HasSummableRepSeries Ψ Δ π anchor) (t : ℝ) :
    periodicModification (Φ + t • Ψ) Δ π anchor =
      periodicModification Φ Δ π anchor + t • periodicModification Ψ Δ π anchor := by
  funext A η
  simp only [add_apply, smul_apply, periodicModification_apply]
  rw [← tsum_mul_left, ← (hΦ A η).tsum_add ((hΨ A η).mul_left t)]
  refine tsum_congr fun B ↦ ?_
  by_cases hB : B ∈ {C : Finset S | IsRep Δ anchor C ∧ starImage π C = A}
  · simp only [Set.indicator_of_mem hB]
  · simp only [Set.indicator_of_notMem hB, mul_zero, add_zero]

end AddSmul

end Potential

namespace LatticeGauge

section FoldInv

variable {d : ℕ} {τ σ : Fin d} {G : Type*} [MeasurableSpace G]
  {θ : Transformation (LatticeLink (Fin d → ℤ) (Fin d)) G}
  {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))} {H : ℕ}

/-- **The folded interaction is invariant under the folded translations** (YM4/LP L1031,
L1093: "the period `Q_f`"): `τ_u Ψ_f = Ψ_f` for the shift of every `u ∈ Q_f` acting on the
bonds; the terms of `v` are carried to those of `u + v`. -/
theorem map_actionShift_diagFoldPotential (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ)
    (u : diagFoldPeriods τ σ H) :
    Potential.map (actionShift G u) (diagFoldPotential τ σ θ B ΛB H) =
      diagFoldPotential τ σ θ B ΛB H := by
  refine map_ofLocal_eq _ (Equiv.prodCongr (Equiv.addLeft u) (Equiv.refl Bool))
    (fun b ↦ ?_) fun b η ↦ ?_
  · obtain ⟨v, ε⟩ := b
    change (bif ε then ΛB.map θ.sites.symm.toEmbedding else ΛB).map
        (AddAction.toPerm ((u + v : diagFoldPeriods τ σ H) : Fin d → ℤ)).toEmbedding =
      ((bif ε then ΛB.map θ.sites.symm.toEmbedding else ΛB).map
        (AddAction.toPerm (v : Fin d → ℤ)).toEmbedding).map (AddAction.toPerm u).toEmbedding
    rw [Finset.map_map]
    congr 1
    refine Function.Embedding.ext fun l ↦ ?_
    change ((u + v : diagFoldPeriods τ σ H) : Fin d → ℤ) +ᵥ l = u +ᵥ ((v : Fin d → ℤ) +ᵥ l)
    rw [AddSubgroup.vadd_def, AddSubgroup.coe_add, add_vadd]
  · obtain ⟨v, ε⟩ := b
    have hs : linkShift ((u + v : diagFoldPeriods τ σ H) : Fin d → ℤ)
        ((actionShift G u).toFun η) = linkShift (v : Fin d → ℤ) η := by
      funext l
      change η (-u +ᵥ ⟨l.site + ((u + v : diagFoldPeriods τ σ H) : Fin d → ℤ), l.dir⟩) =
        η ⟨l.site + (v : Fin d → ℤ), l.dir⟩
      congr 1
      refine LatticeLink.ext ?_ rfl
      rw [AddSubgroup.vadd_def, LatticeLink.vadd_site, AddSubgroup.coe_neg, AddSubgroup.coe_add]
      funext i
      simp only [Pi.add_apply, Pi.neg_apply]
      ring
    change -B (bif ε then θ.toFun (linkShift ((u + v : diagFoldPeriods τ σ H) : Fin d → ℤ)
        ((actionShift G u).toFun η)) else linkShift ((u + v : diagFoldPeriods τ σ H) : Fin d → ℤ)
          ((actionShift G u).toFun η)) =
      -B (bif ε then θ.toFun (linkShift (v : Fin d → ℤ) η) else linkShift (v : Fin d → ℤ) η)
    rw [hs]

end FoldInv

section FoldHamiltonian

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {τ σ : Fin d} {G : Type*} [MeasurableSpace G]
  {θ : Transformation (LatticeLink (Fin d → ℤ) (Fin d)) G}
  {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))} {H : ℕ}
  {D : Finset (Fin d → ℤ)} {πs : (Fin d → ℤ) → Fin d → ℤ} [Fintype ((Fin d → ℤ) ⧸ Γ)]

/-- **The representatives of the folded translations in a fundamental domain**: for a torus
`Γ ≤ Q_f` with fundamental domain `D` and a site `a`, `v ↦ [v]` is a bijection from the
`v ∈ Q_f` with `v + a ∈ D` onto `Q_f/Γ`. -/
theorem bijOn_mk_diagFoldPeriods (hπ : IsTorusReduction Γ D πs)
    (hΓQ : Γ ≤ diagFoldPeriods τ σ H) (a : Fin d → ℤ) :
    Set.BijOn (fun v : diagFoldPeriods τ σ H ↦ ((v : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ))
      {v | (v : Fin d → ℤ) + a ∈ D} (diagFoldFinset Γ τ σ H : Set ((Fin d → ℤ) ⧸ Γ)) := by
  refine ⟨fun v _ ↦ mem_diagFoldFinset.2 (AddSubgroup.mem_map_of_mem _ v.2),
    fun v hv v' hv' h ↦ ?_, fun c hc ↦ ?_⟩
  · have h1 : (((v : Fin d → ℤ) + a : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) =
        (((v' : Fin d → ℤ) + a : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) := by
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add]
      exact congrArg (· + _) h
    have h2 := reduction_eq_of_mk_eq hπ h1
    rw [hπ.eq_self _ hv, hπ.eq_self _ hv'] at h2
    exact Subtype.ext (add_right_cancel h2)
  · obtain ⟨q, hq, rfl⟩ := AddSubgroup.mem_map.1 (mem_diagFoldFinset.1 (Finset.mem_coe.1 hc))
    have hΓ : πs (q + a) - (q + a) ∈ Γ := hπ.sub_mem' (q + a)
    have hv : πs (q + a) - a ∈ diagFoldPeriods τ σ H := by
      have : πs (q + a) - a = q + (πs (q + a) - (q + a)) := by abel
      rw [this]
      exact AddSubgroup.add_mem _ hq (hΓQ hΓ)
    refine ⟨⟨πs (q + a) - a, hv⟩, ?_, ?_⟩
    · change πs (q + a) - a + a ∈ D
      rw [sub_add_cancel]
      exact hπ.mapsTo _
    · change ((πs (q + a) - a : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) = QuotientAddGroup.mk' Γ q
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
      have : -(πs (q + a) - a) + q = -(πs (q + a) - (q + a)) := by abel
      rw [this]
      exact Γ.neg_mem hΓ

/-- **The periodic Hamiltonian of the folded interaction is minus the folded source sum**
(YM4/LP L1024–1027, L1089–1091; Georgii (4.20)(2)): on a torus `Γ ≤ Q_f` split along
`e_τ − e_σ` with half normal period `m = MH` and a fundamental domain `D`, the Hamiltonian in
the bonds of `D` of the periodic modification of `Ψ_f` is `−S_f(ω ∘ bondRep)`, `S_f` the folded
sum of the tangential source of `B`, for every transformation `θ` lifting the torus reflection in
the face `k₀`. The terms whose support is a representative are the `v ∈ Q_f` with
`v + anchor ∈ D`, one for each class of `Q_f/Γ` (`bijOn_mk_diagFoldPeriods`). -/
theorem hamiltonian_periodicModification_diagFoldPotential [Inhabited (Fin d)] (hτσ : τ ≠ σ)
    {m : ℕ} (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) {hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ}
    {M : ℕ} [NeZero M] (hH : 0 < H) (hmMH : m = M * H) (k₀ : ℤ)
    (hπ : IsTorusReduction Γ D πs) (hΓQ : Γ ≤ diagFoldPeriods τ σ H)
    (hθ : ∀ V : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G,
      θ.toFun (linkQuotientPullback Γ V) = linkQuotientPullback Γ (V ∘ diagLinkRefl τ σ k₀ hswap))
    (hΛ : ΛB.Nonempty) (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ)
    (ω : LatticeLink (Fin d → ℤ) (Fin d) → G) :
    (periodicModification (diagFoldPotential τ σ θ B ΛB H) (bondsOver D) (bondReduction πs)
        linkLexAnchor).hamiltonian (bondsOver D) ω =
      -diagFoldSum τ σ hswap k₀ H M (diagTangentSum Γ τ σ B) (ω ∘ bondRep πs) := by
  classical
  rw [diagFoldPotential, hamiltonian_periodicModification_ofLocal
    (isTorusReduction_bondReduction hπ) isEquivariantAnchor_linkLexAnchor
    (fun l ↦ finite_setOf_mem_diagFoldSupp l) ω, periodicExtend_bondReduction hπ,
    diagFoldSum_diagTangentSum hτσ hmem hdvd hH hmMH k₀ B]
  set U := ω ∘ bondRep (Γ := Γ) πs
  set Y : Bool → Finset (LatticeLink (Fin d → ℤ) (Fin d)) :=
    fun ε ↦ bif ε then ΛB.map θ.sites.symm.toEmbedding else ΛB with hY
  have hYne : ∀ ε, (Y ε).Nonempty := fun ε ↦ by
    cases ε
    · exact hΛ
    · exact hΛ.map
  set a : Bool → Fin d → ℤ := fun ε ↦ (linkLexAnchor (Y ε)).site with ha
  have hrep : ∀ b : diagFoldPeriods τ σ H × Bool,
      IsRep (bondsOver D) linkLexAnchor (diagFoldSupp τ σ θ ΛB H b) ↔
        (b.1 : Fin d → ℤ) + a b.2 ∈ D := fun b ↦ by
    have hs : diagFoldSupp τ σ θ ΛB H b =
        (Y b.2).map (AddAction.toPerm (b.1 : Fin d → ℤ)).toEmbedding := rfl
    rw [IsRep, hs, isEquivariantAnchor_linkLexAnchor.map_vadd (hYne b.2), mem_bondsOver,
      LatticeLink.vadd_site]
    exact and_iff_right ((hYne b.2).map)
  set g : ((Fin d → ℤ) ⧸ Γ) × Bool → ℝ := fun c ↦ bif c.2 then
    -B (linkQuotientPullback Γ ((U ∘ LatticeLink.congr (Equiv.addLeft c.1) (Equiv.refl _)) ∘
      diagLinkRefl τ σ k₀ hswap))
    else -B (linkQuotientPullback Γ (U ∘ LatticeLink.congr (Equiv.addLeft c.1) (Equiv.refl _)))
    with hg
  have hbij : Set.BijOn (fun b : diagFoldPeriods τ σ H × Bool ↦
      (((b.1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ), b.2))
      {b | IsRep (bondsOver D) linkLexAnchor (diagFoldSupp τ σ θ ΛB H b)}
      ((diagFoldFinset Γ τ σ H ×ˢ (Finset.univ : Finset Bool) :
        Finset (((Fin d → ℤ) ⧸ Γ) × Bool)) : Set (((Fin d → ℤ) ⧸ Γ) × Bool)) := by
    refine ⟨fun b hb ↦ ?_, fun b hb b' hb' h ↦ ?_, fun c hc ↦ ?_⟩
    · exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨(bijOn_mk_diagFoldPeriods hπ hΓQ (a b.2)).1
        ((hrep b).1 hb), Finset.mem_univ _⟩)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      refine Prod.ext ((bijOn_mk_diagFoldPeriods hπ hΓQ (a b.2)).2.1 ((hrep b).1 hb) ?_ h1) h2
      have := (hrep b').1 hb'
      rw [← h2] at this
      exact this
    · obtain ⟨hc1, -⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hc)
      obtain ⟨v, hv, hvc⟩ := (bijOn_mk_diagFoldPeriods hπ hΓQ (a c.2)).2.2 (Finset.mem_coe.2 hc1)
      exact ⟨(v, c.2), (hrep _).2 hv, Prod.ext hvc rfl⟩
  have hterm : ∀ b ∈ {b : diagFoldPeriods τ σ H × Bool |
      IsRep (bondsOver D) linkLexAnchor (diagFoldSupp τ σ θ ΛB H b)},
      diagFoldTerm τ σ θ B H b (linkQuotientPullback Γ U) =
        g (((b.1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ), b.2) := fun b _ ↦ by
    obtain ⟨v, ε⟩ := b
    cases ε
    · change -B (linkShift (v : Fin d → ℤ) (linkQuotientPullback Γ U)) = _
      rw [linkShift_linkQuotientPullback]
      rfl
    · change -B (θ.toFun (linkShift (v : Fin d → ℤ) (linkQuotientPullback Γ U))) = _
      rw [linkShift_linkQuotientPullback, hθ]
      rfl
  rw [finsum_mem_eq_of_bijOn _ hbij hterm, finsum_mem_coe_finset, Finset.sum_product]
  simp only [Fintype.sum_bool, hg, Bool.cond_true, Bool.cond_false]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

end FoldHamiltonian

/-- **The Wilson measure is the product prior tilted by minus the plaquette action.** -/
theorem wilsonMeasure_eq_tilted {X ι G : Type*} [Add X] [LT ι] [Group G]
    [Fintype (LatticeLink X ι)] [MeasurableSpace G] (ν : Measure G) (e : ι → X) (φ : G → ℝ)
    (P : Finset (LatticePlaquette X ι)) :
    wilsonMeasure ν e φ P = (Measure.pi fun _ : LatticeLink X ι ↦ ν).tilted
      fun U ↦ -∑ p ∈ P, φ (plaquetteHolonomy e U p) := rfl

section TiltedGibbs

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {G : Type*} [MeasurableSpace G]
  {D : Finset (Fin d → ℤ)} {πs : (Fin d → ℤ) → Fin d → ℤ} [Fintype ((Fin d → ℤ) ⧸ Γ)]

/-- **A potential supported in the bonds of a fundamental domain whose Hamiltonian there is a
function of the torus field is the lifted torus law** (Georgii (4.20)(2)): if `Φ_A = 0` for
`A ⊄ bondsOver D` and `H^Φ_{bondsOver D}(ω) = V(ω ∘ bondRep)` for a bounded measurable `V` on the
torus fields, then on the events seen in the bonds of `D` the Gibbs distribution `γ^Φ(·|ω)` is, for
every boundary condition `ω`, the law of the periodic continuation of the torus law `ν^⊗` tilted by
`−βV`. -/
theorem gibbsSpecification_bondsOver_apply_eq_tilted (hπ : IsTorusReduction Γ D πs)
    (ν : Measure G) [IsProbabilityMeasure ν] (β : ℝ)
    {Φ : Potential (LatticeLink (Fin d → ℤ) (Fin d)) G} [IsPotential Φ] [IsAbsolutelySummable Φ]
    (hsupp : ∀ A : Finset (LatticeLink (Fin d → ℤ) (Fin d)), ¬ A ⊆ bondsOver D → Φ A = 0)
    {V : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ} (hVm : Measurable V) {c : ℝ}
    (hVc : ∀ U, |V U| ≤ c) (hH : ∀ ω, Φ.hamiltonian (bondsOver D) ω = V (ω ∘ bondRep πs))
    (ω : LatticeLink (Fin d → ℤ) (Fin d) → G) {A : Set (LatticeLink (Fin d → ℤ) (Fin d) → G)}
    (hA : MeasurableSet[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (bondsOver D : Set (LatticeLink (Fin d → ℤ) (Fin d)))] A) :
    gibbsSpecificationOfAbsolutelySummable (Φ := Φ) ν β (bondsOver D) ω A =
      (Measure.pi fun _ : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) ↦ ν).tilted
        (fun U ↦ -β * V U) (linkQuotientPullback Γ ⁻¹' A) := by
  have hAm : MeasurableSet A :=
    cylinderEvents_le_pi (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G) _ hA
  have hR : Measurable fun U : LatticeLink (Fin d → ℤ) (Fin d) → G ↦ U ∘ bondRep (Γ := Γ) πs :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hmap := infinitePi_map_comp_of_injective ν (bondRep_injective hπ)
  have hf : Measurable fun U ↦ -β * V U := hVm.const_mul (-β)
  set W : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ≥0∞ := fun U ↦
    ENNReal.ofReal (Real.exp (-β * V U)) with hWdef
  have hW : Measurable W := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hf)
  have hbf : ∀ U, Φ.boltzmannFactor β (bondsOver D) U = W (U ∘ bondRep πs) := fun U ↦ by
    rw [boltzmannFactor, hH]
  have hV : MeasurableSet (linkQuotientPullback (G := G) Γ ⁻¹' A) :=
    measurable_linkQuotientPullback hAm
  have hmemA : ∀ U, U ∈ A ↔ U ∘ bondRep πs ∈ linkQuotientPullback Γ ⁻¹' A := fun U ↦ by
    rw [Set.mem_preimage, ← periodicExtend_bondReduction hπ]
    exact mem_congr_of_measurableSet_cylinderEvents hA fun l hl ↦
      (periodicExtend_of_mem (isTorusReduction_bondReduction hπ) hl U).symm
  have hnum : ∫⁻ U in A, Φ.boltzmannFactor β (bondsOver D) U ∂(Measure.infinitePi fun _ ↦ ν) =
      ∫⁻ U in linkQuotientPullback Γ ⁻¹' A, W U ∂(Measure.pi fun _ ↦ ν) := by
    rw [← lintegral_indicator hAm, ← lintegral_indicator hV, ← hmap,
      lintegral_map (hW.indicator hV) hR]
    refine lintegral_congr fun U ↦ ?_
    by_cases hU : U ∈ A
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem ((hmemA U).1 hU), hbf]
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem fun h ↦ hU ((hmemA U).2 h)]
  have hden : ∫⁻ U, Φ.boltzmannFactor β (bondsOver D) U ∂(Measure.infinitePi fun _ ↦ ν) =
      ∫⁻ U, W U ∂(Measure.pi fun _ ↦ ν) := by
    rw [← hmap, lintegral_map hW hR]
    exact lintegral_congr hbf
  rw [gibbsSpecificationOfAbsolutelySummable_apply_eq_lintegral_of_supported ν β hsupp ω hA, hnum,
    hden]
  have hint : Integrable (fun U ↦ Real.exp (-β * V U))
      (Measure.pi fun _ : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) ↦ ν) :=
    Integrable.of_bound (Real.measurable_exp.comp hf).aestronglyMeasurable (Real.exp (|β| * c))
      (Filter.Eventually.of_forall fun U ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
        rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left (hVc U) (abs_nonneg β))
  have hZ : 0 < ∫ U, Real.exp (-β * V U) ∂(Measure.pi fun _ : LatticeLink ((Fin d → ℤ) ⧸ Γ)
      (Fin d) ↦ ν) := integral_exp_pos hint
  have hZeq : ENNReal.ofReal (∫ U, Real.exp (-β * V U) ∂(Measure.pi fun _ : LatticeLink
      ((Fin d → ℤ) ⧸ Γ) (Fin d) ↦ ν)) = ∫⁻ U, W U ∂(Measure.pi fun _ ↦ ν) :=
    ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun U ↦ (Real.exp_pos _).le)
  rw [tilted_apply' _ _ hV, ← hZeq]
  simp_rw [ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv]
  exact (lintegral_mul_const _ hW).symm

end TiltedGibbs

section FoldGibbs

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {τ σ : Fin d} {G : Type*} [MeasurableSpace G]
  {θ : Transformation (LatticeLink (Fin d → ℤ) (Fin d)) G}
  {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))} {H : ℕ}
  {D : Finset (Fin d → ℤ)} {πs : (Fin d → ℤ) → Fin d → ℤ} [Fintype ((Fin d → ℤ) ⧸ Γ)]

/-- The folded source sum of a tangential source is measurable. -/
theorem measurable_diagFoldSum_diagTangentSum (hτσ : τ ≠ σ) {m : ℕ}
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) {hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ}
    {M : ℕ} [NeZero M] (hH : 0 < H) (hmMH : m = M * H) (k₀ : ℤ)
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ} (hBm : Measurable B) :
    Measurable (diagFoldSum τ σ hswap k₀ H M (diagTangentSum Γ τ σ B)) := by
  rw [show diagFoldSum τ σ hswap k₀ H M (diagTangentSum Γ τ σ B) = _ from
    funext (diagFoldSum_diagTangentSum hτσ hmem hdvd hH hmMH k₀ B)]
  exact Finset.measurable_sum _ fun q _ ↦
    (hBm.comp (measurable_linkQuotientPullback.comp
      (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _))).add
    (hBm.comp (measurable_linkQuotientPullback.comp
      (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)))

omit [MeasurableSpace G] in
/-- The folded source sum of a tangential source of a test bounded by `C` is bounded by
`2C |Q_f/Γ|`. -/
theorem abs_diagFoldSum_diagTangentSum_le (hτσ : τ ≠ σ) {m : ℕ}
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) {hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ}
    {M : ℕ} [NeZero M] (hH : 0 < H) (hmMH : m = M * H) (k₀ : ℤ)
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ} {C : ℝ} (hBC : ∀ F, |B F| ≤ C)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    |diagFoldSum τ σ hswap k₀ H M (diagTangentSum Γ τ σ B) U| ≤
      (diagFoldFinset Γ τ σ H).card * (2 * C) := by
  rw [diagFoldSum_diagTangentSum hτσ hmem hdvd hH hmMH k₀ B]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun q _ ↦ (abs_add_le _ _).trans (by
    rw [two_mul]
    exact add_le_add (hBC _) (hBC _))

variable [Group G] [MeasurableMul₂ G] [MeasurableInv G]

/-- **The perturbed periodic-boundary distribution of a split torus is the lifted folded law**
(YM4/LP L1089–1091, Georgii (4.20)(2)): for the plaquette potential of a bounded measurable
energy `f` plus `t` times the folded interaction `Ψ_f` of a bounded test `B`, on the events seen
in the bonds of a fundamental domain `D` of a torus `Γ ≤ Q_f` split along `e_τ − e_σ`, the
periodic-boundary Gibbs distribution is, for every boundary condition, the law of the periodic
continuation of the torus Wilson law of `β f` tilted by `β t S_f` (`S_f = diagFoldSum` of the
tangential source of `B`). The reflection `θ` of `Ψ_f` is any transformation lifting the torus
reflection in the face `k₀` (the mirror `x_τ − x_σ = k₀`, `toFun_mirrorReflection_
linkQuotientPullback`). -/
theorem gibbsSpecification_periodicModification_add_smul_diagFoldPotential_apply
    [Inhabited (Fin d)] (hτσ : τ ≠ σ) {m : ℕ}
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) {M : ℕ} [NeZero M] (hH : 0 < H)
    (hmMH : m = M * H) (k₀ : ℤ) (hπ : IsTorusReduction Γ D πs)
    (hΓQ : Γ ≤ diagFoldPeriods τ σ H)
    (hθ : ∀ V : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G,
      θ.toFun (linkQuotientPullback Γ V) = linkQuotientPullback Γ
        (V ∘ diagLinkRefl τ σ k₀ fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ))
    (ν : Measure G) [IsProbabilityMeasure ν] (β t : ℝ) {f : G → ℝ} (hf : Measurable f)
    {cf : ℝ} (hcf : ∀ g, |f g| ≤ cf) {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    (hBm : Measurable B) {C : ℝ} (hBC : ∀ F, |B F| ≤ C) (hΛ : ΛB.Nonempty)
    [IsPotential (periodicModification (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f
      + t • diagFoldPotential τ σ θ B ΛB H) (bondsOver D) (bondReduction πs) linkLexAnchor)]
    [IsAbsolutelySummable (periodicModification (plaquettePotential (fun i : Fin d ↦
      Pi.single i (1 : ℤ)) f + t • diagFoldPotential τ σ θ B ΛB H) (bondsOver D)
        (bondReduction πs) linkLexAnchor)]
    (ω : LatticeLink (Fin d → ℤ) (Fin d) → G) {A : Set (LatticeLink (Fin d → ℤ) (Fin d) → G)}
    (hA : MeasurableSet[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (bondsOver D : Set (LatticeLink (Fin d → ℤ) (Fin d)))] A) :
    gibbsSpecificationOfAbsolutelySummable (Φ := periodicModification (plaquettePotential
        (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f + t • diagFoldPotential τ σ θ B ΛB H)
        (bondsOver D) (bondReduction πs) linkLexAnchor) ν β (bondsOver D) ω A =
      ((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) : Fin d → (Fin d → ℤ) ⧸ Γ)
        (fun g ↦ β * f g) Finset.univ).tilted fun U ↦ β * t * diagFoldSum τ σ
          (fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ) k₀ H M (diagTangentSum Γ τ σ B) U)
        (linkQuotientPullback Γ ⁻¹' A) := by
  have hπb := isTorusReduction_bondReduction hπ
  have : IsAbsolutelySummable (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f) :=
    isAbsolutelySummable_plaquettePotential _ hcf
  have : IsAbsolutelySummable (diagFoldPotential τ σ θ B ΛB H) :=
    isAbsolutelySummable_diagFoldPotential hBC
  have hΦW : ∀ v : Fin d → ℤ, Potential.map (actionShift G v)
      (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f) =
        plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f := fun v ↦
    map_actionShift_plaquettePotential _ _ v
  have hπQ := hπb.addSubgroupOf (diagFoldPeriods τ σ H) hΓQ
  have haQ := (isEquivariantAnchor_linkLexAnchor (d := d) (ι := Fin d)).addSubgroup
    (diagFoldPeriods τ σ H)
  have hΨ : ∀ u : diagFoldPeriods τ σ H, Potential.map (actionShift G u)
      (diagFoldPotential τ σ θ B ΛB H) = diagFoldPotential τ σ θ B ΛB H := fun u ↦
    map_actionShift_diagFoldPotential B u
  have hsW := hasSummableRepSeries_of_isAbsolutelySummable hπb isEquivariantAnchor_linkLexAnchor
    hΦW
  have hsΨ := hasSummableRepSeries_of_isAbsolutelySummable hπQ haQ hΨ
  have := isAbsolutelySummable_periodicModification_of_map_actionShift hπb
    isEquivariantAnchor_linkLexAnchor hΦW
  have := isAbsolutelySummable_periodicModification_of_map_actionShift hπQ haQ hΨ
  have hSm := measurable_diagFoldSum_diagTangentSum (Γ := Γ)
    (hswap := fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ) hτσ hmem hdvd hH hmMH k₀ hBm
  set S := diagFoldSum τ σ (fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ) k₀ H M
    (diagTangentSum Γ τ σ B) with hS
  set V : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ := fun U ↦
    ∑ q, f (plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1)) U q) - t * S U with hV
  have hHam : ∀ ω, (periodicModification (plaquettePotential (fun i : Fin d ↦
      Pi.single i (1 : ℤ)) f + t • diagFoldPotential τ σ θ B ΛB H) (bondsOver D)
        (bondReduction πs) linkLexAnchor).hamiltonian (bondsOver D) ω =
      V (ω ∘ bondRep πs) := fun ω ↦ by
    rw [periodicModification_add_smul hsW hsΨ t, hamiltonian_add, hamiltonian_smul,
      hamiltonian_periodicModification_plaquettePotential_bondsOver hπ,
      hamiltonian_periodicModification_diagFoldPotential hτσ hmem hdvd hH hmMH k₀ hπ hΓQ hθ hΛ B]
    simp only [hV]
    ring
  have hsupp : ∀ A' : Finset (LatticeLink (Fin d → ℤ) (Fin d)), ¬ A' ⊆ bondsOver D →
      periodicModification (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f
        + t • diagFoldPotential τ σ θ B ΛB H) (bondsOver D) (bondReduction πs)
          linkLexAnchor A' = 0 := fun A' hA' ↦ periodicModification_of_not_subset hπb hA'
  have hVm : Measurable V := (Finset.measurable_sum _ fun q _ ↦
    hf.comp (measurable_plaquetteHolonomy _ q)).sub (hSm.const_mul t)
  have hVc : ∀ U, |V U| ≤ Fintype.card (LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d)) * cf +
      |t| * ((diagFoldFinset Γ τ σ H).card * (2 * C)) := fun U ↦ by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← nsmul_eq_mul, ← Finset.card_univ]
      exact Finset.sum_le_card_nsmul _ _ _ fun q _ ↦ hcf _
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_diagFoldSum_diagTangentSum_le hτσ hmem hdvd hH hmMH
        k₀ hBC U) (abs_nonneg t)
  have hφc : ∀ g, |β * f g| ≤ |β| * cf := fun g ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hcf g) (abs_nonneg β)
  rw [gibbsSpecification_bondsOver_apply_eq_tilted hπ ν β hsupp hVm hVc hHam ω hA,
    wilsonMeasure_eq_tilted, tilted_tilted (integrable_wilsonWeight
      (e := (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) : Fin d → (Fin d → ℤ) ⧸ Γ))
      (P := Finset.univ) (hf.const_mul β) hφc)]
  refine congrArg (fun F ↦ ((Measure.pi fun _ ↦ ν).tilted F) (linkQuotientPullback Γ ⁻¹' A))
    (funext fun U ↦ ?_)
  simp only [hV, Pi.add_apply, ← Finset.mul_sum]
  ring

end FoldGibbs

end LatticeGauge

/-! ### Van Hove counting on the split boxes

YM4/LP L602–604 (the boxes of the lower tangent are Van Hove) for LP's split tori: the centred box
`diagSplitBox τ L` minus its inner box shrunk by `r` has at most `2 d r (4L)^{d−1}` sites
(`card_diagSplitBox_sdiff_inner_le`), the tangential translations of the torus are at least
`L^{d−1}` (`pow_le_card_diagTangentFinset`), and the boundary term of a plaquette potential is at
most a constant times the number of bonds whose plaquettes leave the box
(`tail_plaquettePotential_le`). -/

/-- **A product of finite sets minus a product of subsets** is covered by the slabs where one
coordinate leaves its subset: `|∏ sᵢ \ ∏ tᵢ| ≤ ∑ᵢ |sᵢ \ tᵢ| ∏_{j ≠ i} |sⱼ|`. -/
theorem _root_.Fintype.card_piFinset_sdiff_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (s t : ι → Finset α) :
    (Fintype.piFinset s \ Fintype.piFinset t).card ≤
      ∑ i, (s i \ t i).card * ∏ j ∈ Finset.univ \ {i}, (s j).card := by
  have hsub : Fintype.piFinset s \ Fintype.piFinset t ⊆ Finset.univ.biUnion fun i ↦
      Fintype.piFinset (Function.update s i (s i \ t i)) := by
    intro x hx
    rw [Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset, not_forall] at hx
    obtain ⟨hxs, i, hi⟩ := hx
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Fintype.mem_piFinset.2 fun j ↦ ?_⟩
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact Finset.mem_sdiff.2 ⟨hxs j, hi⟩
    · rw [Function.update_of_ne hj]
      exact hxs j
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_piFinset]
  have h : ∀ j, (Function.update s i (s i \ t i) j).card =
      Function.update (fun j ↦ (s j).card) i (s i \ t i).card j := fun j ↦ by
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
  simp_rw [h]
  rw [Finset.prod_update_of_mem (Finset.mem_univ i)]

namespace LatticeGauge

section VanHove

variable {d : ℕ}

/-- **The centred box of the split torus shrunk by `r`** on every side. -/
def diagSplitBoxInner (τ : Fin d) (L r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ if i = τ then Finset.Ico (-(2 * L : ℤ) + r) (2 * L - r)
    else Finset.Ico (-(L : ℤ) + r) (L - r)

/-- A site within distance `r` (in every coordinate) of the inner box lies in the box. -/
theorem add_mem_diagSplitBox_of_mem_inner {τ : Fin d} {L r : ℕ} {x y : Fin d → ℤ}
    (hx : x ∈ diagSplitBoxInner τ L r) (hy : ∀ i, |y i| ≤ r) : x + y ∈ diagSplitBox τ L := by
  refine Fintype.mem_piFinset.2 fun i ↦ ?_
  have hxi := Fintype.mem_piFinset.1 hx i
  have hyi := abs_le.1 (hy i)
  by_cases hi : i = τ
  · subst hi
    simp only [ite_true, Finset.mem_Ico, Pi.add_apply] at hxi ⊢
    omega
  · simp only [hi, ite_false, Finset.mem_Ico, Pi.add_apply] at hxi ⊢
    omega

/-- The inner box lies in the box. -/
theorem diagSplitBoxInner_subset {τ : Fin d} {L r : ℕ} :
    diagSplitBoxInner τ L r ⊆ diagSplitBox τ L := fun x hx ↦ by
  simpa using add_mem_diagSplitBox_of_mem_inner (y := 0) hx fun i ↦ by simp

/-- An interval minus its inner part shrunk by `r` has at most `2r` points. -/
theorem card_Ico_sdiff_Ico_le (a b : ℤ) (r : ℕ) :
    (Finset.Ico a b \ Finset.Ico (a + r) (b - r)).card ≤ 2 * r := by
  have hsub : Finset.Ico a b \ Finset.Ico (a + r) (b - r) ⊆
      Finset.Ico a (a + r) ∪ Finset.Ico (b - r) b := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_union, not_and_or, not_le,
      not_lt] at hx ⊢
    omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Int.card_Ico, Int.card_Ico]
  omega

/-- **The boundary layer of the centred box**: at most `2 d r (4L)^{d−1}` sites of
`diagSplitBox τ L` lie outside the box shrunk by `r`. -/
theorem card_diagSplitBox_sdiff_inner_le (τ : Fin d) (L r : ℕ) :
    (diagSplitBox τ L \ diagSplitBoxInner τ L r).card ≤ d * (2 * r) * (4 * L) ^ (d - 1) := by
  classical
  refine (Fintype.card_piFinset_sdiff_le _ _).trans ?_
  have hs : ∀ i, (if i = τ then Finset.Ico (-(2 * L : ℤ)) (2 * L)
      else Finset.Ico (-(L : ℤ)) L).card ≤ 4 * L := fun i ↦ by
    split_ifs <;> rw [Int.card_Ico] <;> omega
  have hst : ∀ i, ((if i = τ then Finset.Ico (-(2 * L : ℤ)) (2 * L)
      else Finset.Ico (-(L : ℤ)) L) \ (if i = τ then Finset.Ico (-(2 * L : ℤ) + r) (2 * L - r)
        else Finset.Ico (-(L : ℤ) + r) (L - r))).card ≤ 2 * r := fun i ↦ by
    split_ifs
    · exact card_Ico_sdiff_Ico_le _ _ r
    · exact card_Ico_sdiff_Ico_le _ _ r
  have hcard : ∀ i : Fin d, (Finset.univ \ {i}).card = d - 1 := fun i ↦ by
    rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin,
      Finset.card_singleton]
  calc ∑ i, _ ≤ ∑ _i : Fin d, 2 * r * (4 * L) ^ (d - 1) := Finset.sum_le_sum fun i _ ↦
        Nat.mul_le_mul (hst i) ((Finset.prod_le_pow_card _ _ _ fun j _ ↦ hs j).trans
          (le_of_eq (by rw [hcard])))
    _ = d * (2 * r) * (4 * L) ^ (d - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

end VanHove

end LatticeGauge

namespace LatticeGauge

section VanHoveTorus

variable {d : ℕ} {τ σ : Fin d}

/-- **The tangential translations of the split torus are at least `L^{d−1}`**: the classes of
`p` with `p_i ∈ {0, 2, …, 2L − 2}` for `i ≠ σ` and `p_σ = p_τ` are distinct in
`ℤᵈ ⧸ diagSplitLattice τ σ (2L)`. -/
theorem pow_le_card_diagTangentFinset (hτσ : τ ≠ σ) (L : ℕ)
    [Fintype ((Fin d → ℤ) ⧸ diagSplitLattice τ σ (2 * L))] :
    L ^ (d - 1) ≤ (diagTangentFinset (diagSplitLattice τ σ (2 * L)) τ σ).card := by
  classical
  set f : ({i // i ≠ σ} → Fin L) → Fin d → ℤ := fun x i ↦
    if h : i = σ then 2 * ((x ⟨τ, hτσ⟩ : ℕ) : ℤ) else 2 * ((x ⟨i, h⟩ : ℕ) : ℤ) with hfdef
  have hf : ∀ x, f x ∈ diagTangent τ σ := fun x ↦ by
    refine mem_diagTangent.2 ⟨fun i ↦ ?_, ?_⟩
    · simp only [hfdef]
      split_ifs <;> exact dvd_mul_right 2 _
    · simp only [hfdef, dite_eq_right hτσ, dite_true]
  have hcard : Fintype.card ({i // i ≠ σ} → Fin L) = L ^ (d - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype_eq]
  rw [← hcard, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun x ↦ ((f x : Fin d → ℤ) : (Fin d → ℤ) ⧸ _))
    (fun x _ ↦ mk_mem_diagTangentFinset (hf x)) fun x _ x' _ h ↦ ?_
  have hm := QuotientAddGroup.eq.1 h
  obtain ⟨hdiv, -⟩ := mem_diagSplitLattice.1 hm
  funext ⟨i, hi⟩
  have hi' := hdiv i
  simp only [hfdef, dite_eq_right hi, Pi.add_apply, Pi.neg_apply] at hi'
  apply Fin.ext
  have h1 := (x ⟨i, hi⟩).isLt
  have h2 := (x' ⟨i, hi⟩).isLt
  obtain ⟨c, hc⟩ := hi'
  push_cast at hc
  have hc0 : c = 0 := by
    by_contra hc0
    rcases lt_or_gt_of_ne hc0 with hlt | hlt <;> nlinarith
  rw [hc0, mul_zero] at hc
  omega

end VanHoveTorus

section Tail

variable {G : Type*} [Group G] [MeasurableSpace G] {d : ℕ}

/-- **No tail at a bond whose plaquettes stay in `Δ`.** -/
theorem tailWeight_plaquettePotential_singleton_eq_zero (f : G → ℝ)
    {Δ : Finset (LatticeLink (Fin d → ℤ) (Fin d))} {l : LatticeLink (Fin d → ℤ) (Fin d)}
    (hl : ∀ p : LatticePlaquette (Fin d → ℤ) (Fin d), l ∈ p.links (fun i ↦ Pi.single i (1 : ℤ)) →
      p.links (fun i ↦ Pi.single i (1 : ℤ)) ⊆ Δ) :
    (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f).tailWeight Δ {l} = 0 := by
  refine ENNReal.tsum_eq_zero.2 fun A ↦ ?_
  by_cases hA : A ∈ {A : Finset (LatticeLink (Fin d → ℤ) (Fin d)) |
      ¬ Disjoint A {l} ∧ ¬ A ⊆ Δ}
  · rw [Set.indicator_of_mem hA]
    refine ENNReal.iSup_eq_zero.2 fun η ↦ ?_
    by_contra hne
    have h0 : ofLocal (LatticePlaquette.links fun i : Fin d ↦ Pi.single i (1 : ℤ))
        (fun p U ↦ f (plaquetteHolonomy (fun i : Fin d ↦ Pi.single i (1 : ℤ)) U p)) A ≠ 0 :=
      fun h ↦ hne (by
        change ‖ofLocal (LatticePlaquette.links fun i : Fin d ↦ Pi.single i (1 : ℤ))
          (fun p U ↦ f (plaquetteHolonomy (fun i : Fin d ↦ Pi.single i (1 : ℤ)) U p)) A η‖ₑ = 0
        rw [h]
        simp)
    obtain ⟨p, rfl⟩ := exists_supp_eq_of_ofLocal_ne_zero h0
    have hlp : l ∈ p.links fun i ↦ Pi.single i (1 : ℤ) := by
      have := hA.1
      rwa [Finset.disjoint_singleton_right, not_not] at this
    exact hA.2 (hl p hlp)
  · exact Set.indicator_of_notMem hA _

/-- **The boundary term of a plaquette potential** (Van Hove for the plaquettes, any boxes): if
every plaquette through a bond of `Δ' ⊆ Δ` has its bonds in `Δ`, then
`tail(Δ, Δ) ≤ c (|Δ| − |Δ'|)`, `c` the sum of the norms of the potential at the bonds from the
origin. -/
theorem tail_plaquettePotential_le [MeasurableInv G] {f : G → ℝ} {cf : ℝ}
    (hcf : ∀ g, |f g| ≤ cf) {Δ Δ' : Finset (LatticeLink (Fin d → ℤ) (Fin d))} (hsub : Δ' ⊆ Δ)
    (hcl : ∀ l ∈ Δ', ∀ p : LatticePlaquette (Fin d → ℤ) (Fin d),
      l ∈ p.links (fun i ↦ Pi.single i (1 : ℤ)) → p.links (fun i ↦ Pi.single i (1 : ℤ)) ⊆ Δ) :
    (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f).tail Δ Δ ≤
      (∑ i : Fin d, ((plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f).normAt
        ⟨0, i⟩).toReal) * ((Δ.card : ℝ) - Δ'.card) := by
  classical
  have : IsAbsolutelySummable (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f) :=
    isAbsolutelySummable_plaquettePotential _ hcf
  set Φ := plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f with hΦ
  set c := ∑ i : Fin d, (Φ.normAt ⟨0, i⟩).toReal with hc
  have hinv : ∀ l : LatticeLink (Fin d → ℤ) (Fin d), Φ.normAt l = Φ.normAt ⟨0, l.dir⟩ := by
    intro l
    have h := normAt_map (actionShift G l.site) Φ ⟨0, l.dir⟩
    rw [hΦ, map_actionShift_plaquettePotential] at h
    rw [← h]
    congr 1
    change l = l.site +ᵥ (⟨0, l.dir⟩ : LatticeLink (Fin d → ℤ) (Fin d))
    exact LatticeLink.ext (by simp) rfl
  have hnorm : ∀ l : LatticeLink (Fin d → ℤ) (Fin d), (Φ.normAt l).toReal ≤ c := fun l ↦ by
    rw [hinv]
    exact Finset.single_le_sum (f := fun i ↦ (Φ.normAt ⟨0, i⟩).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ l.dir)
  have hne : ∀ l, Φ.tailWeight Δ {l} ≠ ⊤ := fun l ↦ tailWeight_ne_top _ _
  calc Φ.tail Δ Δ = (Φ.tailWeight Δ Δ).toReal := rfl
    _ ≤ (∑ l ∈ Δ, Φ.tailWeight Δ {l}).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun l _ ↦ hne l) (tailWeight_self_le_sum _)
    _ = ∑ l ∈ Δ, (Φ.tailWeight Δ {l}).toReal := ENNReal.toReal_sum fun l _ ↦ hne l
    _ = ∑ l ∈ Δ \ Δ', (Φ.tailWeight Δ {l}).toReal := by
        rw [← Finset.sum_sdiff hsub, Finset.sum_eq_zero (s := Δ') fun l hl ↦ by
          rw [tailWeight_plaquettePotential_singleton_eq_zero f (hcl l hl),
            ENNReal.toReal_zero], add_zero]
    _ ≤ ∑ _l ∈ Δ \ Δ', c := Finset.sum_le_sum fun l _ ↦
        (ENNReal.toReal_mono (IsAbsolutelySummable.normAt_ne_top _)
          (tailWeight_singleton_le_normAt _ l)).trans (hnorm l)
    _ = c * ((Δ.card : ℝ) - Δ'.card) := by
        rw [Finset.sum_const, Finset.card_sdiff_of_subset hsub, nsmul_eq_mul,
          Nat.cast_sub (Finset.card_le_card hsub)]
        ring

theorem card_bondsOver (D : Finset (Fin d → ℤ)) : (bondsOver D).card = D.card * d := by
  rw [bondsOver, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- **The boundary term of a plaquette potential on the split boxes**:
`tail(Δ, Δ) ≤ c · 2d² (4L)^{d−1}` for the bonds `Δ` of `diagSplitBox τ L`. -/
theorem tail_plaquettePotential_bondsOver_diagSplitBox_le [MeasurableInv G] {f : G → ℝ}
    {cf : ℝ} (hcf : ∀ g, |f g| ≤ cf) (τ : Fin d) (L : ℕ) :
    (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f).tail
        (bondsOver (diagSplitBox τ L)) (bondsOver (diagSplitBox τ L)) ≤
      (∑ i : Fin d, ((plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f).normAt
        ⟨0, i⟩).toReal) * ((d * (2 * 1) * (4 * L) ^ (d - 1) * d : ℕ) : ℝ) := by
  classical
  have hsubD : diagSplitBoxInner τ L 1 ⊆ diagSplitBox τ L := diagSplitBoxInner_subset
  have hsub : bondsOver (diagSplitBoxInner τ L 1) ⊆ bondsOver (diagSplitBox τ L) :=
    fun l hl ↦ mem_bondsOver.2 (hsubD (mem_bondsOver.1 hl))
  have hcl : ∀ l ∈ bondsOver (diagSplitBoxInner τ L 1), ∀ p : LatticePlaquette (Fin d → ℤ) (Fin d),
      l ∈ p.links (fun i ↦ Pi.single i (1 : ℤ)) →
        p.links (fun i ↦ Pi.single i (1 : ℤ)) ⊆ bondsOver (diagSplitBox τ L) := by
    intro l hl p hlp l' hl'
    refine mem_bondsOver.2 ?_
    have h := add_mem_diagSplitBox_of_mem_inner (mem_bondsOver.1 hl)
      (y := l'.site - l.site) fun k ↦ by
        have h1 := site_le_site_add_one_of_mem_links hlp hl' k
        have h2 := site_le_site_add_one_of_mem_links hl' hlp k
        rw [abs_le, Pi.sub_apply]
        push_cast
        omega
    rwa [add_sub_cancel] at h
  refine (tail_plaquettePotential_le hcf hsub hcl).trans
    (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
  rw [card_bondsOver, card_bondsOver, ← Nat.cast_sub
    (Nat.mul_le_mul_right _ (Finset.card_le_card hsubD)), ← Nat.sub_mul,
    ← Finset.card_sdiff_of_subset hsubD]
  exact_mod_cast Nat.mul_le_mul_right _ (card_diagSplitBox_sdiff_inner_le τ L 1)

end Tail

end LatticeGauge

/-! ### The unfolded sum against a periodic Gibbs measure

YM4/LP L1071–1075 (Lemma `lem:lp-lower-tangent` applied to the unfolded array): the unfolded sum
`S_u(U) = ∑_{z < 2M} s(U ∘ T_{z h n})` of the tangential source `s` of a test `B`, read on the
bonds of a fundamental domain `D`, has mean at least `2M |P_∥/Γ| ν(B) − 2C |D ∖ D_in|` under a
`2ℤᵈ`-invariant law `ν` (`integral_diagUnfoldSum_comp_bondRep_ge`): a copy whose representative in
`D` lies in the inner set `D_in` reads `ν` on a `2ℤᵈ`-translate of `B`, the others are bounded,
and distinct copies have distinct representatives. -/

namespace LatticeGauge

section UnfoldLower

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {τ σ : Fin d} {G : Type*} [MeasurableSpace G]
  {D : Finset (Fin d → ℤ)} {πs : (Fin d → ℤ) → Fin d → ℤ}

variable (Γ τ σ) in
/-- **The unfolded source sum** `S_u(U) = ∑_{z < 2M} s(U ∘ T_{z h n})` (YM4/LP L1022–1023,
`n = e_τ − e_σ`): the observable `s` of the slab `0` translated into the `2M` slabs. -/
def diagUnfoldSum (h : ℤ) (M : ℕ) [NeZero M]
    (s : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) : ℝ :=
  ∑ z : ZMod (2 * M), s (U ∘ LatticeLink.congr (Equiv.addLeft
    ((((z.val : ℤ) * h) • (Pi.single τ 1 - Pi.single σ 1) : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ))
    (Equiv.refl (Fin d)))

/-- **The copies of the unfolded sum are distinct**: `(z, a) ↦ [z h n] + a` is injective on
`ZMod 2M × P_∥/Γ` when the half normal period is `m = 2Mh`. -/
theorem injOn_diagUnfold [Fintype ((Fin d → ℤ) ⧸ Γ)] (hτσ : τ ≠ σ) {m : ℕ}
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) {M : ℕ} [NeZero M] {h : ℤ} (hh : 0 < h)
    (hmh : (m : ℤ) = 2 * M * h) :
    Set.InjOn (fun x : ZMod (2 * M) × ((Fin d → ℤ) ⧸ Γ) ↦
      ((((x.1.val : ℤ) * h) • (Pi.single τ 1 - Pi.single σ 1) : Fin d → ℤ) :
        (Fin d → ℤ) ⧸ Γ) + x.2)
      ((Finset.univ ×ˢ diagTangentFinset Γ τ σ :
        Finset (ZMod (2 * M) × ((Fin d → ℤ) ⧸ Γ))) : Set (ZMod (2 * M) × ((Fin d → ℤ) ⧸ Γ))) := by
  intro x hx y hy hxy
  obtain ⟨-, hxa⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hx)
  obtain ⟨-, hya⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hy)
  obtain ⟨p, hp, hpx⟩ := AddSubgroup.mem_map.1 (mem_diagTangentFinset.1 hxa)
  obtain ⟨p', hp', hpy⟩ := AddSubgroup.mem_map.1 (mem_diagTangentFinset.1 hya)
  have hc := congrArg (diagCoord τ σ 0 hdvd) hxy
  simp only at hc
  rw [← hpx, ← hpy, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
    ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, diagCoord_mk, diagCoord_mk] at hc
  have e1 := (mem_diagTangent.1 hp).2
  have e2 := (mem_diagTangent.1 hp').2
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne hτσ, Pi.single_eq_of_ne hτσ.symm, smul_eq_mul, e1, e2] at hc
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hc
  have hdiv : (2 * M : ℤ) ∣ (x.1.val : ℤ) - y.1.val := by
    obtain ⟨c, hc'⟩ := hd
    refine ⟨-c, ?_⟩
    have h2h : (0 : ℤ) < 2 * h := by positivity
    refine (mul_left_cancel₀ h2h.ne' ?_)
    push_cast at hc'
    rw [hmh] at hc'
    linear_combination -hc'
  have hk : x.1 = y.1 := by
    refine ZMod.val_injective _ ?_
    have h1 : (x.1.val : ℤ) < 2 * M := by exact_mod_cast ZMod.val_lt x.1
    have h2 : (y.1.val : ℤ) < 2 * M := by exact_mod_cast ZMod.val_lt y.1
    have h1' : (0 : ℤ) ≤ x.1.val := Int.natCast_nonneg _
    have h2' : (0 : ℤ) ≤ y.1.val := Int.natCast_nonneg _
    obtain ⟨c, hc'⟩ := hdiv
    have : c = 0 := by
      by_contra hc0
      rcases lt_or_gt_of_ne hc0 with h | h <;> nlinarith
    rw [this, mul_zero, sub_eq_zero] at hc'
    exact_mod_cast hc'
  refine Prod.ext hk ?_
  simp only at hxy
  rw [hk] at hxy
  exact add_left_cancel hxy

/-- The representative in `D` of the class of a site of `2ℤᵈ` lies in `2ℤᵈ` when `Γ ≤ 2ℤᵈ`. -/
theorem domainRep_mk_mem_piPeriods (hπ : IsTorusReduction Γ D πs)
    (hΓ2 : Γ ≤ piPeriods fun _ : Fin d ↦ (2 : ℤ)) {q : Fin d → ℤ}
    (hq : q ∈ piPeriods fun _ : Fin d ↦ (2 : ℤ)) :
    domainRep πs ((q : (Fin d → ℤ) ⧸ Γ)) ∈ piPeriods fun _ : Fin d ↦ (2 : ℤ) := by
  rw [domainRep_mk hπ, show πs q = q + (πs q - q) by abel]
  exact AddSubgroup.add_mem _ hq (hΓ2 (hπ.sub_mem' q))

/-- **A copy of a test read on the periodic continuation from `D`**: its mean under a law
invariant under the translation by the representative `v ∈ D` of the copy is the mean of the
test when the test's bonds translated by `v` stay in `D` (`v ∈ D_in`), and at least the mean
minus `2C` otherwise. -/
theorem integral_comp_bondRep_congr_ge (hπ : IsTorusReduction Γ D πs) {Din : Finset (Fin d → ℤ)}
    {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))} (hDin : ∀ x ∈ Din, ∀ l ∈ ΛB, l.site + x ∈ D)
    {μ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)} [IsProbabilityMeasure μ]
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ} (hBm : Measurable B)
    (hBd : DependsOn B (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d)))) {C : ℝ}
    (hBC : ∀ F, |B F| ≤ C) (c : (Fin d → ℤ) ⧸ Γ)
    (hc : MeasurePreserving (linkShift (domainRep πs c)) μ μ) :
    ∫ ω, B ω ∂μ - 2 * C * (if domainRep πs c ∈ Din then 0 else 1) ≤
      ∫ ω, B (linkQuotientPullback Γ ((ω ∘ bondRep πs) ∘
        LatticeLink.congr (Equiv.addLeft c) (Equiv.refl _))) ∂μ := by
  set v := domainRep πs c with hvdef
  have hv : ((v : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) = c := mk_domainRep hπ c
  have hlift : ∀ ω : LatticeLink (Fin d → ℤ) (Fin d) → G,
      linkQuotientPullback Γ ((ω ∘ bondRep πs) ∘ LatticeLink.congr (Equiv.addLeft c)
        (Equiv.refl _)) = linkShift v (periodicExtend (bondReduction πs) ω) := fun ω ↦ by
    rw [periodicExtend_bondReduction hπ, linkShift_linkQuotientPullback, hv]
  simp_rw [hlift]
  have hbd : ∀ g : (LatticeLink (Fin d → ℤ) (Fin d) → G) → LatticeLink (Fin d → ℤ) (Fin d) → G,
      (∀ F, |B (g F)| ≤ C) →
      |∫ ω, B (g ω) ∂μ| ≤ C := fun g hg ↦ by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω ↦ B (g ω)) (C := C)
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg ω)
    rwa [Real.norm_eq_abs, probReal_univ, mul_one] at h
  split_ifs with hvD
  · have hB' : ∀ ω, B (linkShift v (periodicExtend (bondReduction πs) ω)) = B (linkShift v ω) :=
      fun ω ↦ hBd fun l hl ↦ by
        change ω ⟨πs (l.site + v), l.dir⟩ = ω ⟨l.site + v, l.dir⟩
        rw [hπ.eq_self _ (hDin v hvD l hl)]
    simp_rw [hB']
    rw [mul_zero, sub_zero, ← integral_map (measurable_linkShift v).aemeasurable
      hBm.aestronglyMeasurable, hc.map_eq]
  · have h1 := abs_le.1 (hbd id hBC)
    have h2 := abs_le.1 (hbd (fun ω ↦ linkShift v (periodicExtend (bondReduction πs) ω))
      fun F ↦ hBC _)
    simp only [id] at h1
    linarith [h1.2, h2.1]

/-- **The mean of the unfolded sum under a `2ℤᵈ`-invariant law** (YM4/LP L1071–1075, the source
count of `lem:lp-lower-tangent` on the unfolded array): on a torus `Γ ≤ 2ℤᵈ` split along
`e_τ − e_σ` with half normal period `m = 2Mh` (`h` even) and a fundamental domain `D ⊇ D_in`,
for a test `B` of the bonds `ΛB` bounded by `C` whose bonds translated by any site of `D_in`
stay in `D`, `2M |P_∥/Γ| ν(B) − 2C |D ∖ D_in| ≤ ν(S_u(· ∘ bondRep))`. -/
theorem integral_diagUnfoldSum_comp_bondRep_ge [Fintype ((Fin d → ℤ) ⧸ Γ)] (hτσ : τ ≠ σ)
    {m : ℕ} (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) {M : ℕ} [NeZero M] {h : ℤ} (hh : 0 < h)
    (h2 : (2 : ℤ) ∣ h) (hmh : (m : ℤ) = 2 * M * h)
    (hΓ2 : Γ ≤ piPeriods fun _ : Fin d ↦ (2 : ℤ)) (hπ : IsTorusReduction Γ D πs)
    {Din : Finset (Fin d → ℤ)} {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))}
    (hDin : ∀ x ∈ Din, ∀ l ∈ ΛB, l.site + x ∈ D)
    {μ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)} [IsProbabilityMeasure μ]
    (hμ : ∀ v ∈ piPeriods fun _ : Fin d ↦ (2 : ℤ), MeasurePreserving (linkShift v) μ μ)
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ} (hBm : Measurable B)
    (hBd : DependsOn B (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d)))) {C : ℝ}
    (hBC : ∀ F, |B F| ≤ C) :
    (2 * M * (diagTangentFinset Γ τ σ).card : ℝ) * ∫ ω, B ω ∂μ - 2 * C * (D \ Din).card ≤
      ∫ ω, diagUnfoldSum Γ τ σ h M (diagTangentSum Γ τ σ B) (ω ∘ bondRep πs) ∂μ := by
  classical
  set c : ZMod (2 * M) × ((Fin d → ℤ) ⧸ Γ) → (Fin d → ℤ) ⧸ Γ := fun x ↦
    ((((x.1.val : ℤ) * h) • (Pi.single τ 1 - Pi.single σ 1) : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) +
      x.2 with hcdef
  set g : ZMod (2 * M) × ((Fin d → ℤ) ⧸ Γ) → (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ :=
    fun x ω ↦ B (linkQuotientPullback Γ ((ω ∘ bondRep πs) ∘
      LatticeLink.congr (Equiv.addLeft (c x)) (Equiv.refl _))) with hgdef
  have hsum : ∀ ω : LatticeLink (Fin d → ℤ) (Fin d) → G,
      diagUnfoldSum Γ τ σ h M (diagTangentSum Γ τ σ B) (ω ∘ bondRep πs) =
        ∑ x ∈ Finset.univ ×ˢ diagTangentFinset Γ τ σ, g x ω := fun ω ↦ by
    rw [Finset.sum_product]
    unfold diagUnfoldSum diagTangentSum
    simp only [comp_congr_addLeft_comp_congr_addLeft, hgdef, hcdef]
  have hR : Measurable fun ω : LatticeLink (Fin d → ℤ) (Fin d) → G ↦ ω ∘ bondRep (Γ := Γ) πs :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hgm : ∀ x, Measurable (g x) := fun x ↦ hBm.comp (measurable_linkQuotientPullback.comp
    ((measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _).comp hR))
  have hgi : ∀ x, Integrable (g x) μ := fun x ↦ Integrable.of_bound (hgm x).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hBC _)
  simp_rw [hsum]
  rw [integral_finsetSum _ fun x _ ↦ hgi x]
  have hterm : ∀ x ∈ Finset.univ ×ˢ diagTangentFinset Γ τ σ, ∫ ω, B ω ∂μ - 2 * C *
      (if domainRep πs (c x) ∈ Din then 0 else 1) ≤ ∫ ω, g x ω ∂μ := fun x hx ↦ by
    obtain ⟨-, hxa⟩ := Finset.mem_product.1 hx
    obtain ⟨p, hp, hpx⟩ := AddSubgroup.mem_map.1 (mem_diagTangentFinset.1 hxa)
    have hq : c x = ((((x.1.val : ℤ) * h) • (Pi.single τ 1 - Pi.single σ 1) + p : Fin d → ℤ) :
        (Fin d → ℤ) ⧸ Γ) := by
      rw [QuotientAddGroup.mk_add, ← QuotientAddGroup.mk'_apply Γ p, hpx]
    have hq2 : (((x.1.val : ℤ) * h) • (Pi.single τ 1 - Pi.single σ 1) + p : Fin d → ℤ) ∈
        piPeriods fun _ : Fin d ↦ (2 : ℤ) := by
      refine AddSubgroup.add_mem _ ?_ ((mem_diagTangent.1 hp).1 |> fun h ↦ mem_piPeriods.2 ?_)
      · refine mem_piPeriods.2 fun i ↦ Int.mem_zmultiples_iff.2 ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        exact (Dvd.dvd.mul_left h2 _).mul_right _
      · exact fun i ↦ Int.mem_zmultiples_iff.2 (h i)
    refine integral_comp_bondRep_congr_ge hπ hDin hBm hBd hBC (c x) (hμ _ ?_)
    rw [hq]
    exact domainRep_mk_mem_piPeriods hπ hΓ2 hq2
  refine le_trans ?_ (Finset.sum_le_sum hterm)
  have hC0 : 0 ≤ C := by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := B) (C := C)
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hBC ω)
    rw [probReal_univ, mul_one] at h
    exact (norm_nonneg _).trans h
  have hbad : ∑ x ∈ Finset.univ ×ˢ diagTangentFinset Γ τ σ,
      (if domainRep πs (c x) ∈ Din then (0 : ℝ) else 1) ≤ (D \ Din).card := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_one]
    refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun x ↦ domainRep πs (c x))
      (fun x hx ↦ ?_) fun x hx y hy hxy ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hx
      exact Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨domainRep_mem hπ _, hx.2⟩)
    · rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      have h' : c x = c y := by
        rw [← mk_domainRep hπ (c x), ← mk_domainRep hπ (c y)]
        exact congrArg _ hxy
      exact injOn_diagUnfold hτσ hdvd hh hmh (Finset.mem_coe.2 hx.1) (Finset.mem_coe.2 hy.1) h'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_product, Finset.card_univ, ZMod.card,
    ← Finset.mul_sum, nsmul_eq_mul]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hbad (by positivity : (0 : ℝ) ≤ 2 * C)]

end UnfoldLower

end LatticeGauge

/-! ### The lower tangent on the split tori

YM4/LP (lp:eq-fold-pressure), L1065–1079: for a `2ℤᵈ`-invariant Wilson Gibbs measure `ν`, the
lower tangent of the periodic-boundary law of the split torus at the unfolded sum
(`sub_le_log_integral_exp_wilsonMeasure_bondsOver`), the source count
(`integral_diagUnfoldSum_comp_bondRep_ge`) and the torus fold comparison
(`log_integral_exp_diagUnfoldSum_le`) give
`ν(B) − 2C|D ∖ D_in|/K − 4|β| tail/(tK) ≤ L(B)` for the lifted folded law `L`
(`integral_sub_le_integral_map_tilted_diagFoldSum`), `K = 2M|P_∥/Γ|`. -/

namespace LatticeGauge

section SplitLowerTangent

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {G : Type*} [Group G] [MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] {D : Finset (Fin d → ℤ)} {πs : (Fin d → ℤ) → Fin d → ℤ}
  [Fintype ((Fin d → ℤ) ⧸ Γ)]

omit [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [Fintype ((Fin d → ℤ) ⧸ Γ)] in
/-- The periodic continuation of a torus field read back on the bonds of `D` is the field. -/
theorem linkQuotientPullback_comp_bondRep (hπ : IsTorusReduction Γ D πs)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    linkQuotientPullback Γ U ∘ bondRep πs = U := by
  funext t
  change U ⟨((domainRep πs t.site : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ), t.dir⟩ = U t
  rw [mk_domainRep hπ]

/-- **The torus field read on the bonds of `D` under the periodic-boundary distribution is the
torus Wilson law**, for every boundary law (Georgii (4.20)(2)). -/
theorem map_comp_bondRep_bindPM_periodicModification [Inhabited (Fin d)]
    (hπ : IsTorusReduction Γ D πs) (ν : Measure G) [IsProbabilityMeasure ν] (β : ℝ)
    {f : G → ℝ} (hf : Measurable f) {cf : ℝ} (hcf : ∀ g, |f g| ≤ cf)
    [IsPotential (periodicModification (plaquettePotential (fun i : Fin d ↦
      Pi.single i (1 : ℤ)) f) (bondsOver D) (bondReduction πs) linkLexAnchor)]
    [IsAbsolutelySummable (periodicModification (plaquettePotential (fun i : Fin d ↦
      Pi.single i (1 : ℤ)) f) (bondsOver D) (bondReduction πs) linkLexAnchor)]
    (μ₀ : ProbabilityMeasure (LatticeLink (Fin d → ℤ) (Fin d) → G)) :
    (((gibbsSpecificationOfAbsolutelySummable (Φ := periodicModification (plaquettePotential
        (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f) (bondsOver D) (bondReduction πs)
          linkLexAnchor) ν β).bindPM (bondsOver D) μ₀ : ProbabilityMeasure _) :
        Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)).map (fun ω ↦ ω ∘ bondRep (Γ := Γ) πs) =
      wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) : Fin d → (Fin d → ℤ) ⧸ Γ)
        (fun g ↦ β * f g) Finset.univ := by
  have hRm : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (bondsOver D : Set (LatticeLink (Fin d → ℤ) (Fin d)))]
      (fun ω : LatticeLink (Fin d → ℤ) (Fin d) → G ↦ ω ∘ bondRep (Γ := Γ) πs) := by
    let _ : MeasurableSpace (LatticeLink (Fin d → ℤ) (Fin d) → G) :=
      cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
        (bondsOver D : Set (LatticeLink (Fin d → ℤ) (Fin d)))
    exact measurable_pi_iff.2 fun t ↦ measurable_cylinderEvent_apply
      (Finset.mem_coe.2 (mem_bondsOver.2 (domainRep_mem hπ _)))
  have hR : Measurable fun ω : LatticeLink (Fin d → ℤ) (Fin d) → G ↦ ω ∘ bondRep (Γ := Γ) πs :=
    hRm.mono cylinderEvents_le_pi le_rfl
  ext A hA
  rw [Measure.map_apply hR hA, bindPM_apply_of_forall_eq ν β (hR hA) (fun η ↦
    gibbsSpecification_periodicModification_plaquettePotential_bondsOver_apply hπ ν β hf hcf η
      (hRm hA))]
  congr 1
  ext U
  simp only [Set.mem_preimage, linkQuotientPullback_comp_bondRep hπ]

/-- **The Gibbs lower tangent on a torus with a fundamental domain** (YM4/LP
`lem:lp-lower-tangent`, L605–618, at the periodic-boundary law of `Γ`): for a Gibbs measure `μ`
of a bounded plaquette energy, a bounded measurable observable `V` of the torus fields and real
`t`, `t μ(V(· ∘ bondRep)) − 4|β| tail(D, D) ≤ log W_Γ(e^{tV})`, `W_Γ` the torus Wilson law. -/
theorem sub_le_log_integral_exp_wilsonMeasure_bondsOver [Inhabited (Fin d)]
    (hπ : IsTorusReduction Γ D πs) (ν : Measure G) [IsProbabilityMeasure ν] (β : ℝ)
    {f : G → ℝ} (hf : Measurable f) {cf : ℝ} (hcf : ∀ g, |f g| ≤ cf)
    [IsPotential (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f)]
    [IsAbsolutelySummable (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f)]
    {μ : ProbabilityMeasure (LatticeLink (Fin d → ℤ) (Fin d) → G)}
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f) ν β))
    {V : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ} (hV : Measurable V) {CV : ℝ}
    (hVC : ∀ U, |V U| ≤ CV) (t : ℝ) :
    t * ∫ ω, V (ω ∘ bondRep πs) ∂(μ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) -
        4 * |β| * (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f).tail
          (bondsOver D) (bondsOver D) ≤
      Real.log (∫ U, Real.exp (t * V U) ∂wilsonMeasure ν
        (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) : Fin d → (Fin d → ℤ) ⧸ Γ)
        (fun g ↦ β * f g) Finset.univ) := by
  have hπb := isTorusReduction_bondReduction hπ
  have ha := isEquivariantAnchor_linkLexAnchor (d := d) (ι := Fin d)
  have hΦ : ∀ v : Fin d → ℤ, Potential.map (actionShift G v)
      (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f) =
        plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f := fun v ↦
    map_actionShift_plaquettePotential _ _ v
  have := isPotential_periodicModification_of_map_actionShift hπb ha hΦ
  have := isAbsolutelySummable_periodicModification_of_map_actionShift hπb ha hΦ
  have hR : Measurable fun ω : LatticeLink (Fin d → ℤ) (Fin d) → G ↦ ω ∘ bondRep (Γ := Γ) πs :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have h := sub_le_log_integral_exp_periodicModification ν β hπb ha hΦ hμ
    (F := fun ω ↦ V (ω ∘ bondRep πs)) (hV.comp hR) (C := CV) (fun ω ↦ hVC _) t
  have key : ∫ ω, Real.exp (t * V (ω ∘ bondRep πs)) ∂(((gibbsSpecificationOfAbsolutelySummable
      (Φ := periodicModification (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f)
        (bondsOver D) (bondReduction πs) linkLexAnchor) ν β).bindPM (bondsOver D) μ :
          ProbabilityMeasure _) : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) =
      ∫ U, Real.exp (t * V U) ∂wilsonMeasure ν
        (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) : Fin d → (Fin d → ℤ) ⧸ Γ)
        (fun g ↦ β * f g) Finset.univ := by
    rw [← map_comp_bondRep_bindPM_periodicModification hπ ν β hf hcf μ,
      integral_map (φ := fun ω ↦ ω ∘ bondRep πs) (f := fun U ↦ Real.exp (t * V U))
        hR.aemeasurable (Real.measurable_exp.comp (hV.const_mul t)).aestronglyMeasurable]
  rw [key] at h
  exact h

end SplitLowerTangent

end LatticeGauge

namespace LatticeGauge

section SplitUpper

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {τ σ : Fin d} {G n : Type*} [Group G]
  [Fintype n] [DecidableEq n] [Fintype ((Fin d → ℤ) ⧸ Γ)] [MeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableInv G] {m : ℕ}

/-- **The fold comparison against the lifted folded law** (YM4/LP (lp:eq-fold-pressure), the
torus inequalities L1073–1078 with `μ_{Γ,t}(s) = |P_∥/Γ| μ_{Γ,t}(B^Γ)`): for a test `B` of the
closed slab `k₀ ≤ x_τ − x_σ ≤ k₀ + H`,
`log W_Γ(e^{t S_u}) ≤ 2M |P_∥/Γ| t L(B)`, `L` the law of the periodic continuation of the Wilson law
tilted by `t S_f`. The tangential translations preserve the folded law. -/
theorem log_integral_exp_diagUnfoldSum_le {ν : Measure G} [IsProbabilityMeasure ν]
    (hτσ : τ ≠ σ) (hm : 1 < m)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 ≤ β) (k₀ : ℤ)
    {M H : ℕ} [NeZero M] (hmMH : m = M * H) {h : ℤ} (hH : (H : ℤ) = 2 * h)
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))}
    (hBm : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d)))] B)
    (hslab : ∀ l ∈ ΛB, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      k₀ ≤ y τ - y σ ∧ y τ - y σ ≤ k₀ + H) {C : ℝ} (hBC : ∀ F, |B F| ≤ C) (t : ℝ) :
    Real.log (∫ U, Real.exp (t * diagUnfoldSum Γ τ σ h M (diagTangentSum Γ τ σ B) U)
      ∂wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ) ≤
      t * (2 * M * (diagTangentFinset Γ τ σ).card) * ∫ ω, B ω ∂(((wilsonMeasure ν
        (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ).tilted
          fun U ↦ t * diagFoldSum τ σ (fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ) k₀ H M
            (diagTangentSum Γ τ σ B) U).map (linkQuotientPullback Γ)) := by
  have : NeZero m := ⟨by omega⟩
  have hH0 : 0 < H := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · rw [hmMH, h0, mul_zero] at hm
      omega
    · exact h0
  have hH' : H < 2 * m := by
    have := Nat.pos_of_ne_zero (NeZero.ne M)
    rw [hmMH]
    nlinarith
  have hB : Measurable B := hBm.mono cylinderEvents_le_pi le_rfl
  have hs := measurable_diagTangentSum (Γ := Γ) (τ := τ) (σ := σ) hB
  have hsd := dependsOn_diagTangentSum (Γ := Γ) (hdvd := hdvd) (k₀ := k₀) hH' hBm hslab
  have hsC := abs_diagTangentSum_le (Γ := Γ) (τ := τ) (σ := σ) hBC
  have h1 := log_integral_exp_sum_torusShift_le (ν := ν) hτσ hm hmem hdvd ρ hρ hβ k₀ hmMH hH hs
    hsd hsC t
  have hφm : Measurable fun g : G ↦
      β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))) :=
    (measurable_const.sub (RCLike.continuous_re.measurable.comp (Finset.measurable_sum _
      fun i _ ↦ hρ i i))).const_mul β
  have hSm := measurable_diagFoldSum_diagTangentSum (Γ := Γ)
    (hswap := fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ) hτσ hmem hdvd hH0 hmMH k₀ hB
  set μt := (wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
    (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ).tilted
      fun U ↦ t * diagFoldSum τ σ (fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ) k₀ H M
        (diagTangentSum Γ τ σ B) U with hμt
  have hBl : Measurable fun U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G ↦
      B (linkQuotientPullback Γ U) := hB.comp measurable_linkQuotientPullback
  have hinv : ∀ a ∈ diagTangentFinset Γ τ σ, ∫ U, B (linkQuotientPullback Γ
      (U ∘ LatticeLink.congr (Equiv.addLeft a) (Equiv.refl _))) ∂μt =
        ∫ U, B (linkQuotientPullback Γ U) ∂μt := fun a ha ↦ by
    obtain ⟨p, hp, rfl⟩ := AddSubgroup.mem_map.1 (mem_diagTangentFinset.1 ha)
    have hpres := (measurePreserving_comp_congr_addLeft_wilsonMeasure ν hφm
      (QuotientAddGroup.mk' Γ p)).tilted (hSm.const_mul t) fun U ↦ by
        rw [QuotientAddGroup.mk'_apply, diagFoldSum_comp_congr_addLeft_of_eq
          (mem_diagTangent.1 hp).2 k₀ H M _ (fun U ↦ diagTangentSum_comp_congr_addLeft hp B U)]
    rw [← integral_map (φ := fun U ↦ U ∘ LatticeLink.congr (Equiv.addLeft
      (QuotientAddGroup.mk' Γ p)) (Equiv.refl _)) (f := fun U ↦ B (linkQuotientPullback Γ U))
      hpres.measurable.aemeasurable hBl.aestronglyMeasurable, hpres.map_eq]
  have hsi : ∀ a ∈ diagTangentFinset Γ τ σ, Integrable (fun U ↦ B (linkQuotientPullback Γ
      (U ∘ LatticeLink.congr (Equiv.addLeft a) (Equiv.refl _)))) μt := fun a _ ↦ by
    have : IsFiniteMeasure μt := by rw [hμt]; infer_instance
    exact Integrable.of_bound (hBl.comp (measurable_pi_iff.2 fun _ ↦
      measurable_pi_apply _)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun U ↦ by rw [Real.norm_eq_abs]; exact hBC _)
  have hmean : ∫ U, diagTangentSum Γ τ σ B U ∂μt =
      (diagTangentFinset Γ τ σ).card * ∫ U, B (linkQuotientPullback Γ U) ∂μt := by
    unfold diagTangentSum
    rw [integral_finsetSum _ hsi, Finset.sum_congr rfl hinv, Finset.sum_const, nsmul_eq_mul]
  rw [integral_map (φ := linkQuotientPullback Γ) (f := B)
    measurable_linkQuotientPullback.aemeasurable hB.aestronglyMeasurable]
  calc Real.log (∫ U, Real.exp (t * diagUnfoldSum Γ τ σ h M (diagTangentSum Γ τ σ B) U)
        ∂wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
          (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ)
      ≤ t * (2 * M) * ∫ U, diagTangentSum Γ τ σ B U ∂μt := h1
    _ = _ := by rw [hmean]; ring

end SplitUpper

section SplitLower

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {τ σ : Fin d} {G n : Type*} [Group G]
  [Fintype n] [DecidableEq n] [Fintype ((Fin d → ℤ) ⧸ Γ)] [MeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableInv G] {m : ℕ} {D : Finset (Fin d → ℤ)} {πs : (Fin d → ℤ) → Fin d → ℤ}

/-- **The lower bound of the lifted folded law on a split torus** (YM4/LP (lp:eq-fold-pressure),
L1065–1079, before the volume limit): for a `2ℤᵈ`-invariant Wilson Gibbs measure `μ` at `β ≥ 0`,
a test `B` of the closed slab `k₀ ≤ x_τ − x_σ ≤ k₀ + H` bounded by `C`, a torus `Γ ≤ 2ℤᵈ` split
along `e_τ − e_σ` with half normal period `m = MH`, `H = 2h`, `h` even, a fundamental domain `D`
and `D_in ⊆ D` whose translates of the bonds of `B` stay in `D`, and `t > 0`,
`μ(B) − (2C|D ∖ D_in|/K + 4β tail(D, D)/(tK)) ≤ L(B)`, `K = 2M|P_∥/Γ|`, `L` the law of the periodic
continuation of the Wilson law tilted by `t S_f`. -/
theorem integral_sub_le_integral_map_tilted_diagFoldSum [Inhabited (Fin d)]
    {ν : Measure G} [IsProbabilityMeasure ν] (hτσ : τ ≠ σ) (hm : 1 < m)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (ρ : G →* unitaryGroup n ℂ)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j) {β : ℝ} (hβ : 0 ≤ β) (k₀ : ℤ)
    {M H : ℕ} [NeZero M] (hmMH : m = M * H) {h : ℤ} (hH : (H : ℤ) = 2 * h) (h2 : (2 : ℤ) ∣ h)
    (hΓ2 : Γ ≤ piPeriods fun _ : Fin d ↦ (2 : ℤ)) (hπ : IsTorusReduction Γ D πs)
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))}
    (hBm : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d)))] B)
    (hslab : ∀ l ∈ ΛB, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      k₀ ≤ y τ - y σ ∧ y τ - y σ ≤ k₀ + H) {C : ℝ} (hBC : ∀ F, |B F| ≤ C)
    {Din : Finset (Fin d → ℤ)} (hDin : ∀ x ∈ Din, ∀ l ∈ ΛB, l.site + x ∈ D)
    [IsPotential (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))]
    [IsAbsolutelySummable (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
      fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))]
    {μ : ProbabilityMeasure (LatticeLink (Fin d → ℤ) (Fin d) → G)}
    (hμ : μ ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
        fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))) ν β))
    (hμP : ∀ v ∈ piPeriods fun _ : Fin d ↦ (2 : ℤ),
      MeasurePreserving (linkShift v) (μ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) μ)
    {t : ℝ} (ht : 0 < t) :
    ∫ ω, B ω ∂(μ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G)) -
        (2 * C * (D \ Din).card / (2 * M * (diagTangentFinset Γ τ σ).card) +
          4 * |β| * (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
            fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))).tail
              (bondsOver D) (bondsOver D) / (t * (2 * M * (diagTangentFinset Γ τ σ).card))) ≤
      ∫ ω, B ω ∂(((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ).tilted
          fun U ↦ t * diagFoldSum τ σ (fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ) k₀ H M
            (diagTangentSum Γ τ σ B) U).map (linkQuotientPullback Γ)) := by
  have hH0 : 0 < H := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · rw [hmMH, h0, mul_zero] at hm
      omega
    · exact h0
  have hh : 0 < h := by omega
  have hmh : (m : ℤ) = 2 * M * h := by rw [hmMH]; push_cast; rw [hH]; ring
  have hB : Measurable B := hBm.mono cylinderEvents_le_pi le_rfl
  have hf : Measurable fun g : G ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)) :=
    measurable_const.sub (RCLike.continuous_re.measurable.comp (Finset.measurable_sum _
      fun i _ ↦ hρ i i))
  have hcf : ∀ g : G, |Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))| ≤
      2 * Fintype.card n := fun g ↦ by
    have h := abs_le.1 (UnitaryGroup.abs_re_trace_le_card (ρ g))
    rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  have hs := measurable_diagTangentSum (Γ := Γ) (τ := τ) (σ := σ) hB
  have hsC := abs_diagTangentSum_le (Γ := Γ) (τ := τ) (σ := σ) hBC
  have hVm : Measurable (diagUnfoldSum Γ τ σ h M (diagTangentSum Γ τ σ B)) :=
    Finset.measurable_sum _ fun z _ ↦ hs.comp (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
  have hVC : ∀ U, |diagUnfoldSum Γ τ σ h M (diagTangentSum Γ τ σ B) U| ≤
      (2 * M) * ((diagTangentFinset Γ τ σ).card * C) := fun U ↦ by
    unfold diagUnfoldSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun z _ ↦ hsC _).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  have hlow := sub_le_log_integral_exp_wilsonMeasure_bondsOver hπ ν β hf hcf hμ hVm hVC t
  have hcount := integral_diagUnfoldSum_comp_bondRep_ge hτσ hdvd hh h2 hmh hΓ2 hπ hDin
    (μ := (μ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G))) hμP hB
    hBm.dependsOn_of_cylinderEvents hBC
  have hup := log_integral_exp_diagUnfoldSum_le hτσ hm hmem hdvd ρ hρ hβ k₀ hmMH hH hBm hslab
    hBC t (ν := ν)
  have hT : 0 < (diagTangentFinset Γ τ σ).card :=
    Finset.card_pos.2 ⟨0, mk_mem_diagTangentFinset (p := 0) (AddSubgroup.zero_mem _)⟩
  have hK : (0 : ℝ) < 2 * M * (diagTangentFinset Γ τ σ).card := by
    have := Nat.pos_of_ne_zero (NeZero.ne M)
    positivity
  have htK : 0 < t * (2 * M * (diagTangentFinset Γ τ σ).card) := mul_pos ht hK
  set K : ℝ := 2 * M * (diagTangentFinset Γ τ σ).card with hKdef
  set X := ∫ ω, B ω ∂(μ : Measure (LatticeLink (Fin d → ℤ) (Fin d) → G))
  set Y := ∫ ω, B ω ∂(((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
    (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ).tilted
      fun U ↦ t * diagFoldSum τ σ (fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ) k₀ H M
        (diagTangentSum Γ τ σ B) U).map (linkQuotientPullback Γ))
  have hβ' : |β| = β := abs_of_nonneg hβ
  have key : t * K * X - t * (2 * C * (D \ Din).card) -
      4 * |β| * (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ))
        fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))).tail
          (bondsOver D) (bondsOver D) ≤ t * K * Y := by
    have := mul_le_mul_of_nonneg_left hcount ht.le
    linarith
  have e : 2 * C * (D \ Din).card / K + 4 * |β| * (plaquettePotential
      (fun i : Fin d ↦ Pi.single i (1 : ℤ))
        fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))).tail
          (bondsOver D) (bondsOver D) / (t * K) =
      (t * (2 * C * (D \ Din).card) + 4 * |β| * (plaquettePotential
        (fun i : Fin d ↦ Pi.single i (1 : ℤ))
          fun g ↦ Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ))).tail
            (bondsOver D) (bondsOver D)) / (t * K) := by
    field_simp
  rw [e, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ htK]
  nlinarith [key]

end SplitLower

end LatticeGauge
