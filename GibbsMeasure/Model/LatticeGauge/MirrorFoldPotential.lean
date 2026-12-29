/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MirrorFoldClasses

/-!
# The folded interaction of a period group and its periodic Gibbs distributions

YM4/LP `lp:lem-fold-domination` (`YM4/LP/YM4_LP.tex` L1024–1027, L1089–1091, upstream
`58f1e2e`): the translated copies `τ_v B` and the reflected copies `τ_v θ B`, `v ∈ Q`, of a bounded
Borel test `B` as the local terms of a potential of `ℤᵈ`, stated once for an arbitrary period group
`Q` (LP's `Q_f`) and an arbitrary transformation `θ`; its periodic Hamiltonian on a torus `Γ ≤ Q`;
and, at a mirror normal `n` with `Q = Q_f = mirrorFoldPeriods n K`, the periodic-boundary Gibbs
distributions of `Φ_W + tΨ_f` as the lifted folded law. The sign makes the Gibbs weight `e^{−βtΨ}`
the tilt `e^{βt S_f}`.

* `foldPotential Q θ B ΛB`: the potential of the terms `−B ∘ τ_v` (support `v + ΛB`) and
  `−B ∘ θ ∘ τ_v` (support `v + θ⁻¹ ΛB`), `v ∈ Q` (`Potential.ofLocal`): a potential
  (`isPotential_foldPotential`), absolutely summable (`isAbsolutelySummable_foldPotential`) and
  `Q`-invariant (`map_actionShift_foldPotential`, L1031, L1093). The diagonal
  `diagFoldPotential τ σ θ B ΛB H` is `foldPotential (diagFoldPeriods τ σ H) θ B ΛB`
  (`diagFoldPotential_eq_foldPotential`).
* `hamiltonian_periodicModification_foldPotential`: on a torus `Γ ≤ Q` with fundamental domain `D`
  and `θ` lifting a torus map `f` (`θ Ũ = (f U)~`), the Hamiltonian in the bonds of `D` of the
  periodic modification is `−∑_{q ∈ Q/Γ} (B((U ∘ T_q)~) + B((f (U ∘ T_q))~))`, `U = ω ∘ bondRep`
  (Georgii (4.20)(2)).
* At a mirror normal: the Hamiltonian is `−S_f`
  (`hamiltonian_periodicModification_foldPotential_mirrorFoldPeriods`, `f` the face `Q g₀`) and the
  periodic-boundary Gibbs distribution of `Φ_W + tΨ_f` is the lifted torus Wilson law tilted by
  `β t S_f` (`gibbsSpecification_periodicModification_add_smul_foldPotential_apply`, L1089–1091).
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure AffineSignedPerm Matrix Potential

namespace LatticeGauge

/-! ### The folded interaction of a period group -/

section FoldPotential

variable {d : ℕ} {G : Type*} [MeasurableSpace G]

/-- **The supports of the folded interaction** of a period group `Q`: `v + ΛB` for the translated
copy and `v + θ⁻¹ ΛB` for the reflected copy, `v ∈ Q`. -/
def foldSupp (Q : AddSubgroup (Fin d → ℤ)) (θ : Transformation (LatticeLink (Fin d → ℤ) (Fin d)) G)
    (ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))) (b : Q × Bool) :
    Finset (LatticeLink (Fin d → ℤ) (Fin d)) :=
  (bif b.2 then ΛB.map θ.sites.symm.toEmbedding else ΛB).map
    (AddAction.toPerm (b.1 : Fin d → ℤ)).toEmbedding

/-- **The terms of the folded interaction**: `−B ∘ τ_v` and `−B ∘ θ ∘ τ_v`, `v ∈ Q`. -/
def foldTerm (Q : AddSubgroup (Fin d → ℤ)) (θ : Transformation (LatticeLink (Fin d → ℤ) (Fin d)) G)
    (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ) (b : Q × Bool)
    (ω : LatticeLink (Fin d → ℤ) (Fin d) → G) : ℝ :=
  -B (bif b.2 then θ.toFun (linkShift (b.1 : Fin d → ℤ) ω) else linkShift (b.1 : Fin d → ℤ) ω)

/-- **The folded interaction** `Ψ_f` of a test `B` of the bonds `ΛB` over the period group `Q`
(YM4/LP L1024–1027 on `ℤᵈ`): the potential of the local terms `foldTerm` read on `foldSupp`. -/
def foldPotential (Q : AddSubgroup (Fin d → ℤ))
    (θ : Transformation (LatticeLink (Fin d → ℤ) (Fin d)) G)
    (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ)
    (ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))) :
    Potential (LatticeLink (Fin d → ℤ) (Fin d)) G :=
  ofLocal (foldSupp Q θ ΛB) (foldTerm Q θ B)

/-- **The diagonal folded interaction is the folded interaction of the diagonal folded periods.** -/
theorem diagFoldPotential_eq_foldPotential (τ σ : Fin d)
    (θ : Transformation (LatticeLink (Fin d → ℤ) (Fin d)) G)
    (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ)
    (ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))) (H : ℕ) :
    diagFoldPotential τ σ θ B ΛB H = foldPotential (diagFoldPeriods τ σ H) θ B ΛB :=
  rfl

variable {Q : AddSubgroup (Fin d → ℤ)} {θ : Transformation (LatticeLink (Fin d → ℤ) (Fin d)) G}
  {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))}

/-- **A term reads only its support.** -/
theorem dependsOn_foldTerm {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    (hB : DependsOn B (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d)))) (b : Q × Bool) :
    DependsOn (foldTerm Q θ B b) (foldSupp Q θ ΛB b) := by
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
theorem finite_setOf_mem_foldSupp (l : LatticeLink (Fin d → ℤ) (Fin d)) :
    {b : Q × Bool | l ∈ foldSupp Q θ ΛB b}.Finite := by
  classical
  set T : Finset ((Fin d → ℤ) × Bool) :=
    ((ΛB ∪ ΛB.map θ.sites.symm.toEmbedding).image fun a ↦ l.site - a.site) ×ˢ Finset.univ
  refine (T.finite_toSet.preimage (f := fun b : Q × Bool ↦ ((b.1 : Fin d → ℤ), b.2))
    fun b _ b' _ h ↦ ?_).subset fun b hb ↦ ?_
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
theorem measurable_foldTerm {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    (hBm : Measurable B) (b : Q × Bool) : Measurable (foldTerm Q θ B b) := by
  obtain ⟨v, ε⟩ := b
  cases ε
  · exact (hBm.comp (measurable_linkShift _)).neg
  · exact (hBm.comp (θ.measurable_toFun.comp (measurable_linkShift _))).neg

/-- **The folded interaction is a potential** (Georgii (2.2)(i)) for a test of a nonempty set of
bonds (enlarge `ΛB` otherwise). -/
theorem isPotential_foldPotential {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    (hBm : Measurable B) (hB : DependsOn B (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d))))
    (hΛ : ΛB.Nonempty) : IsPotential (foldPotential Q θ B ΛB) := by
  refine isPotential_ofLocal (fun A ↦ ?_) fun b ↦
    (measurable_foldTerm hBm b).cylinderEvents_of_dependsOn (dependsOn_foldTerm hB b)
  rcases A.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · refine Set.finite_empty.subset fun b hb ↦ ?_
    have hb' : foldSupp Q θ ΛB b = ∅ := hb
    have hne : (foldSupp Q θ ΛB b).Nonempty := by
      refine Finset.Nonempty.map ?_
      cases hε : b.2
      · exact hΛ
      · exact hΛ.map
    rw [hb'] at hne
    exact Finset.not_nonempty_empty hne
  · exact (finite_setOf_mem_foldSupp i).subset (preimage_singleton_subset_setOf_mem hi)

/-- **The folded interaction of a bounded test is absolutely summable** (Georgii (2.11)). -/
theorem isAbsolutelySummable_foldPotential {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    {C : ℝ} (hC : ∀ F, |B F| ≤ C) : IsAbsolutelySummable (foldPotential Q θ B ΛB) :=
  isAbsolutelySummable_ofLocal (fun l ↦ finite_setOf_mem_foldSupp l) fun b ↦
    ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) (iSup_le fun η ↦ by
      rw [Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨v, ε⟩ := b
      cases ε
      · simpa only [foldTerm, Bool.cond_false, abs_neg] using hC _
      · simpa only [foldTerm, Bool.cond_true, abs_neg] using hC _)

/-- **The folded interaction is invariant under its period group** (YM4/LP L1031, L1093: "the
period `Q_f`"): `τ_u Ψ_f = Ψ_f` for the shift of every `u ∈ Q` acting on the bonds; the terms of
`v` are carried to those of `u + v`. -/
theorem map_actionShift_foldPotential (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ) (u : Q) :
    Potential.map (actionShift G u) (foldPotential Q θ B ΛB) = foldPotential Q θ B ΛB := by
  refine map_ofLocal_eq _ (Equiv.prodCongr (Equiv.addLeft u) (Equiv.refl Bool))
    (fun b ↦ ?_) fun b η ↦ ?_
  · obtain ⟨v, ε⟩ := b
    change (bif ε then ΛB.map θ.sites.symm.toEmbedding else ΛB).map
        (AddAction.toPerm ((u + v : Q) : Fin d → ℤ)).toEmbedding =
      ((bif ε then ΛB.map θ.sites.symm.toEmbedding else ΛB).map
        (AddAction.toPerm (v : Fin d → ℤ)).toEmbedding).map (AddAction.toPerm u).toEmbedding
    rw [Finset.map_map]
    congr 1
    refine Function.Embedding.ext fun l ↦ ?_
    change ((u + v : Q) : Fin d → ℤ) +ᵥ l = u +ᵥ ((v : Fin d → ℤ) +ᵥ l)
    rw [AddSubgroup.vadd_def, AddSubgroup.coe_add, add_vadd]
  · obtain ⟨v, ε⟩ := b
    have hs : linkShift ((u + v : Q) : Fin d → ℤ) ((actionShift G u).toFun η) =
        linkShift (v : Fin d → ℤ) η := by
      funext l
      change η (-u +ᵥ ⟨l.site + ((u + v : Q) : Fin d → ℤ), l.dir⟩) =
        η ⟨l.site + (v : Fin d → ℤ), l.dir⟩
      congr 1
      refine LatticeLink.ext ?_ rfl
      rw [AddSubgroup.vadd_def, LatticeLink.vadd_site, AddSubgroup.coe_neg, AddSubgroup.coe_add]
      funext i
      simp only [Pi.add_apply, Pi.neg_apply]
      ring
    change -B (bif ε then θ.toFun (linkShift ((u + v : Q) : Fin d → ℤ)
        ((actionShift G u).toFun η)) else linkShift ((u + v : Q) : Fin d → ℤ)
          ((actionShift G u).toFun η)) =
      -B (bif ε then θ.toFun (linkShift (v : Fin d → ℤ) η) else linkShift (v : Fin d → ℤ) η)
    rw [hs]

end FoldPotential

/-! ### The periodic Hamiltonian of the folded interaction -/

section FoldHamiltonian

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {G : Type*} [MeasurableSpace G]
  {Q : AddSubgroup (Fin d → ℤ)} {θ : Transformation (LatticeLink (Fin d → ℤ) (Fin d)) G}
  {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))}
  {D : Finset (Fin d → ℤ)} {πs : (Fin d → ℤ) → Fin d → ℤ}

/-- **The representatives of a period group in a fundamental domain**: for a torus `Γ ≤ Q` with
fundamental domain `D` and a site `a`, `v ↦ [v]` is a bijection from the `v ∈ Q` with `v + a ∈ D`
onto `Q/Γ`. -/
theorem bijOn_mk_of_le (hπ : IsTorusReduction Γ D πs) (hΓQ : Γ ≤ Q) (a : Fin d → ℤ) :
    Set.BijOn (fun v : Q ↦ ((v : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ))
      {v | (v : Fin d → ℤ) + a ∈ D} (Q.map (QuotientAddGroup.mk' Γ) : Set ((Fin d → ℤ) ⧸ Γ)) := by
  refine ⟨fun v _ ↦ AddSubgroup.mem_map_of_mem _ v.2, fun v hv v' hv' h ↦ ?_, fun c hc ↦ ?_⟩
  · have h1 : (((v : Fin d → ℤ) + a : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) =
        (((v' : Fin d → ℤ) + a : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) := by
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add]
      exact congrArg (· + _) h
    have h2 := reduction_eq_of_mk_eq hπ h1
    rw [hπ.eq_self _ hv, hπ.eq_self _ hv'] at h2
    exact Subtype.ext (add_right_cancel h2)
  · obtain ⟨q, hq, rfl⟩ := AddSubgroup.mem_map.1 hc
    have hΓ : πs (q + a) - (q + a) ∈ Γ := hπ.sub_mem' (q + a)
    have hv : πs (q + a) - a ∈ Q := by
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

/-- **The periodic Hamiltonian of the folded interaction** (YM4/LP L1024–1027, L1089–1091;
Georgii (4.20)(2)): on a torus `Γ ≤ Q` with fundamental domain `D`, for `θ` lifting a torus map `f`
(`θ Ũ = (f U)~`) and a finset `F` listing `Q/Γ`, the Hamiltonian in the bonds of `D` of the
periodic modification of `Ψ_f` is `−∑_{q ∈ F} (B((U ∘ T_q)~) + B((f (U ∘ T_q))~))`,
`U = ω ∘ bondRep`. The terms whose support is a representative are the `v ∈ Q` with
`v + anchor ∈ D`, one for each class of `Q/Γ` (`bijOn_mk_of_le`). -/
theorem hamiltonian_periodicModification_foldPotential [Inhabited (Fin d)]
    (hπ : IsTorusReduction Γ D πs) (hΓQ : Γ ≤ Q)
    {f : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G}
    (hθ : ∀ V, θ.toFun (linkQuotientPullback Γ V) = linkQuotientPullback Γ (f V))
    {F : Finset ((Fin d → ℤ) ⧸ Γ)} (hF : ∀ q, q ∈ F ↔ q ∈ Q.map (QuotientAddGroup.mk' Γ))
    (hΛ : ΛB.Nonempty) (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ)
    (ω : LatticeLink (Fin d → ℤ) (Fin d) → G) :
    (periodicModification (foldPotential Q θ B ΛB) (bondsOver D) (bondReduction πs)
        linkLexAnchor).hamiltonian (bondsOver D) ω =
      -∑ q ∈ F, (B (linkQuotientPullback Γ ((ω ∘ bondRep πs) ∘
          LatticeLink.congr (Equiv.addLeft q) (Equiv.refl _))) +
        B (linkQuotientPullback Γ (f ((ω ∘ bondRep πs) ∘
          LatticeLink.congr (Equiv.addLeft q) (Equiv.refl _))))) := by
  classical
  rw [foldPotential, hamiltonian_periodicModification_ofLocal
    (isTorusReduction_bondReduction hπ) isEquivariantAnchor_linkLexAnchor
    (fun l ↦ finite_setOf_mem_foldSupp l) ω, periodicExtend_bondReduction hπ]
  set U := ω ∘ bondRep (Γ := Γ) πs
  set Y : Bool → Finset (LatticeLink (Fin d → ℤ) (Fin d)) :=
    fun ε ↦ bif ε then ΛB.map θ.sites.symm.toEmbedding else ΛB with hY
  have hYne : ∀ ε, (Y ε).Nonempty := fun ε ↦ by
    cases ε
    · exact hΛ
    · exact hΛ.map
  set a : Bool → Fin d → ℤ := fun ε ↦ (linkLexAnchor (Y ε)).site with ha
  have hrep : ∀ b : Q × Bool, IsRep (bondsOver D) linkLexAnchor (foldSupp Q θ ΛB b) ↔
      (b.1 : Fin d → ℤ) + a b.2 ∈ D := fun b ↦ by
    have hs : foldSupp Q θ ΛB b = (Y b.2).map (AddAction.toPerm (b.1 : Fin d → ℤ)).toEmbedding :=
      rfl
    rw [IsRep, hs, isEquivariantAnchor_linkLexAnchor.map_vadd (hYne b.2), mem_bondsOver,
      LatticeLink.vadd_site]
    exact and_iff_right ((hYne b.2).map)
  set g : ((Fin d → ℤ) ⧸ Γ) × Bool → ℝ := fun c ↦ bif c.2 then
    -B (linkQuotientPullback Γ (f (U ∘ LatticeLink.congr (Equiv.addLeft c.1) (Equiv.refl _))))
    else -B (linkQuotientPullback Γ (U ∘ LatticeLink.congr (Equiv.addLeft c.1) (Equiv.refl _)))
    with hg
  have hbij : Set.BijOn (fun b : Q × Bool ↦ (((b.1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ), b.2))
      {b | IsRep (bondsOver D) linkLexAnchor (foldSupp Q θ ΛB b)}
      ((F ×ˢ (Finset.univ : Finset Bool) : Finset (((Fin d → ℤ) ⧸ Γ) × Bool)) :
        Set (((Fin d → ℤ) ⧸ Γ) × Bool)) := by
    refine ⟨fun b hb ↦ ?_, fun b hb b' hb' h ↦ ?_, fun c hc ↦ ?_⟩
    · exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨(hF _).2
        ((bijOn_mk_of_le hπ hΓQ (a b.2)).1 ((hrep b).1 hb)), Finset.mem_univ _⟩)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      refine Prod.ext ((bijOn_mk_of_le hπ hΓQ (a b.2)).2.1 ((hrep b).1 hb) ?_ h1) h2
      have := (hrep b').1 hb'
      rw [← h2] at this
      exact this
    · obtain ⟨hc1, -⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hc)
      obtain ⟨v, hv, hvc⟩ := (bijOn_mk_of_le hπ hΓQ (a c.2)).2.2 ((hF _).1 hc1)
      exact ⟨(v, c.2), (hrep _).2 hv, Prod.ext hvc rfl⟩
  have hterm : ∀ b ∈ {b : Q × Bool | IsRep (bondsOver D) linkLexAnchor (foldSupp Q θ ΛB b)},
      foldTerm Q θ B b (linkQuotientPullback Γ U) =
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

/-! ### The folded interaction at a mirror normal -/

section Normal

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {G : Type*} [Group G] [MeasurableSpace G]
  [MeasurableInv G] {n : Fin d → ℤ} {hn : n ⬝ᵥ n ∣ 2} {a K : ℤ} {g₀ g₁ : periodStabilizer Γ}
  {θ : Transformation (LatticeLink (Fin d → ℤ) (Fin d)) G}
  {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))}
  {D : Finset (Fin d → ℤ)} {πs : (Fin d → ℤ) → Fin d → ℤ} [Fintype ((Fin d → ℤ) ⧸ Γ)]

/-- **The periodic Hamiltonian of the folded interaction is minus the folded source sum**
(YM4/LP L1024–1027, L1089–1091; Georgii (4.20)(2)): on a torus `Γ ≤ Q_f` with the normal period
`MK n` and a fundamental domain `D`, for every transformation `θ` lifting the face `Q g₀`
(`θ Ũ = (Q g₀ U)~`, e.g. `latticeIsometry g₀`), the Hamiltonian in the bonds of `D` of the
periodic modification of `Ψ_f` is `−S_f(ω ∘ bondRep)`, `S_f` the folded sum of the tangential
source of `B` by the faces `g₀`, `g₁` of `mirror n a`, `mirror n (a + K)`. -/
theorem hamiltonian_periodicModification_foldPotential_mirrorFoldPeriods [Inhabited (Fin d)]
    (hg₀ : (g₀ : AffineSignedPerm (Fin d)) = mirrorReflection n hn a)
    (hg₁ : (g₁ : AffineSignedPerm (Fin d)) = mirrorReflection n hn (a + K)) {M : ℕ} [NeZero M]
    (hK : 0 < K) (hmem : ((M : ℤ) * K) • n ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, 2 * ((M : ℤ) * K) ∣ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ γ))
    (hπ : IsTorusReduction Γ D πs) (hΓQ : Γ ≤ mirrorFoldPeriods n K)
    (hθ : ∀ V, θ.toFun (linkQuotientPullback Γ V) =
      linkQuotientPullback Γ ((quotientIsometry Γ G g₀).toFun V))
    (hΛ : ΛB.Nonempty) (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ)
    (ω : LatticeLink (Fin d → ℤ) (Fin d) → G) :
    (periodicModification (foldPotential (mirrorFoldPeriods n K) θ B ΛB) (bondsOver D)
        (bondReduction πs) linkLexAnchor).hamiltonian (bondsOver D) ω =
      -RandomField.faceFoldSum (quotientIsometry Γ G g₀) (quotientIsometry Γ G g₁) M
        (mirrorTangentSum Γ n B) (ω ∘ bondRep πs) := by
  rw [hamiltonian_periodicModification_foldPotential hπ hΓQ hθ (fun _ ↦ mem_mirrorFoldFinset)
    hΛ B ω, faceFoldSum_mirrorTangentSum hg₀ hg₁ hK hmem hdvd B]

variable [MeasurableMul₂ G]

/-- **The perturbed periodic-boundary distribution of a torus is the lifted folded law**, at
every mirror normal (YM4/LP L1089–1091, Georgii (4.20)(2)): for the plaquette potential of a
bounded measurable energy `f` plus `t` times the folded interaction `Ψ_f` of a bounded test `B`,
on the events seen in the bonds of a fundamental domain `D` of a torus `Γ ≤ Q_f` with the normal
period `MK n`, the periodic-boundary Gibbs distribution is, for every boundary condition, the law
of the periodic continuation of the torus Wilson law of `β f` tilted by `β t S_f`
(`S_f = faceFoldSum` of the tangential source of `B` by the faces `g₀`, `g₁`). The reflection `θ`
of `Ψ_f` is any transformation lifting the face `Q g₀`. -/
theorem gibbsSpecification_periodicModification_add_smul_foldPotential_apply
    [Inhabited (Fin d)] (hg₀ : (g₀ : AffineSignedPerm (Fin d)) = mirrorReflection n hn a)
    (hg₁ : (g₁ : AffineSignedPerm (Fin d)) = mirrorReflection n hn (a + K)) {M : ℕ} [NeZero M]
    (hK : 0 < K) (hmem : ((M : ℤ) * K) • n ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, 2 * ((M : ℤ) * K) ∣ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ γ))
    (hπ : IsTorusReduction Γ D πs) (hΓQ : Γ ≤ mirrorFoldPeriods n K)
    (hθ : ∀ V, θ.toFun (linkQuotientPullback Γ V) =
      linkQuotientPullback Γ ((quotientIsometry Γ G g₀).toFun V))
    (ν : Measure G) [IsProbabilityMeasure ν] (β t : ℝ) {f : G → ℝ} (hf : Measurable f)
    {cf : ℝ} (hcf : ∀ g, |f g| ≤ cf) {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    (hBm : Measurable B) {C : ℝ} (hBC : ∀ F, |B F| ≤ C) (hΛ : ΛB.Nonempty)
    [IsPotential (periodicModification (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f
      + t • foldPotential (mirrorFoldPeriods n K) θ B ΛB) (bondsOver D) (bondReduction πs)
        linkLexAnchor)]
    [IsAbsolutelySummable (periodicModification (plaquettePotential (fun i : Fin d ↦
      Pi.single i (1 : ℤ)) f + t • foldPotential (mirrorFoldPeriods n K) θ B ΛB) (bondsOver D)
        (bondReduction πs) linkLexAnchor)]
    (ω : LatticeLink (Fin d → ℤ) (Fin d) → G) {A : Set (LatticeLink (Fin d → ℤ) (Fin d) → G)}
    (hA : MeasurableSet[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (bondsOver D : Set (LatticeLink (Fin d → ℤ) (Fin d)))] A) :
    gibbsSpecificationOfAbsolutelySummable (Φ := periodicModification (plaquettePotential
        (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f + t • foldPotential (mirrorFoldPeriods n K) θ B ΛB)
        (bondsOver D) (bondReduction πs) linkLexAnchor) ν β (bondsOver D) ω A =
      ((wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) : Fin d → (Fin d → ℤ) ⧸ Γ)
        (fun g ↦ β * f g) Finset.univ).tilted fun U ↦ β * t * RandomField.faceFoldSum
          (quotientIsometry Γ G g₀) (quotientIsometry Γ G g₁) M (mirrorTangentSum Γ n B) U)
        (linkQuotientPullback Γ ⁻¹' A) := by
  have hπb := isTorusReduction_bondReduction hπ
  have : IsAbsolutelySummable (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f) :=
    isAbsolutelySummable_plaquettePotential _ hcf
  have : IsAbsolutelySummable (foldPotential (mirrorFoldPeriods n K) θ B ΛB) :=
    isAbsolutelySummable_foldPotential hBC
  have hΦW : ∀ v : Fin d → ℤ, Potential.map (actionShift G v)
      (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f) =
        plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f := fun v ↦
    map_actionShift_plaquettePotential _ _ v
  have hπQ := hπb.addSubgroupOf (mirrorFoldPeriods n K) hΓQ
  have haQ := (isEquivariantAnchor_linkLexAnchor (d := d) (ι := Fin d)).addSubgroup
    (mirrorFoldPeriods n K)
  have hΨ : ∀ u : mirrorFoldPeriods n K, Potential.map (actionShift G u)
      (foldPotential (mirrorFoldPeriods n K) θ B ΛB) =
        foldPotential (mirrorFoldPeriods n K) θ B ΛB := fun u ↦
    map_actionShift_foldPotential B u
  have hsW := hasSummableRepSeries_of_isAbsolutelySummable hπb isEquivariantAnchor_linkLexAnchor
    hΦW
  have hsΨ := hasSummableRepSeries_of_isAbsolutelySummable hπQ haQ hΨ
  have := isAbsolutelySummable_periodicModification_of_map_actionShift hπb
    isEquivariantAnchor_linkLexAnchor hΦW
  have := isAbsolutelySummable_periodicModification_of_map_actionShift hπQ haQ hΨ
  have h₀ := quotientIsometry_mul_self_of_coe_eq (G := G) hg₀
  have h₁ := quotientIsometry_mul_self_of_coe_eq (G := G) hg₁
  have hSm := RandomField.measurable_faceFoldSum h₀ h₁ M (measurable_mirrorTangentSum (Γ := Γ)
    (n := n) hBm)
  set S := RandomField.faceFoldSum (quotientIsometry Γ G g₀) (quotientIsometry Γ G g₁) M
    (mirrorTangentSum Γ n B) with hS
  set V : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ := fun U ↦
    ∑ q, f (plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1)) U q) - t * S U with hV
  have hHam : ∀ ω, (periodicModification (plaquettePotential (fun i : Fin d ↦
      Pi.single i (1 : ℤ)) f + t • foldPotential (mirrorFoldPeriods n K) θ B ΛB) (bondsOver D)
        (bondReduction πs) linkLexAnchor).hamiltonian (bondsOver D) ω =
      V (ω ∘ bondRep πs) := fun ω ↦ by
    rw [periodicModification_add_smul hsW hsΨ t, hamiltonian_add, hamiltonian_smul,
      hamiltonian_periodicModification_plaquettePotential_bondsOver hπ,
      hamiltonian_periodicModification_foldPotential_mirrorFoldPeriods hg₀ hg₁ hK hmem hdvd hπ
        hΓQ hθ hΛ B]
    simp only [hV]
    ring
  have hsupp : ∀ A' : Finset (LatticeLink (Fin d → ℤ) (Fin d)), ¬ A' ⊆ bondsOver D →
      periodicModification (plaquettePotential (fun i : Fin d ↦ Pi.single i (1 : ℤ)) f
        + t • foldPotential (mirrorFoldPeriods n K) θ B ΛB) (bondsOver D) (bondReduction πs)
          linkLexAnchor A' = 0 := fun A' hA' ↦ periodicModification_of_not_subset hπb hA'
  have hVm : Measurable V := (Finset.measurable_sum _ fun q _ ↦
    hf.comp (measurable_plaquetteHolonomy _ q)).sub (hSm.const_mul t)
  have hVc : ∀ U, |V U| ≤ Fintype.card (LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d)) * cf +
      |t| * (2 * M * ((mirrorTangentFinset Γ n).card * C)) := fun U ↦ by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← nsmul_eq_mul, ← Finset.card_univ]
      exact Finset.sum_le_card_nsmul _ _ _ fun q _ ↦ hcf _
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (RandomField.abs_faceFoldSum_le h₀ h₁ M
        (abs_mirrorTangentSum_le hBC) U) (abs_nonneg t)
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

end Normal

end LatticeGauge
