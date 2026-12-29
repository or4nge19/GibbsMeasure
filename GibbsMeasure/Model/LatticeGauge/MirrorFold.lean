/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ChessboardCoordinateSlab
public import GibbsMeasure.Specification.ReflectionPositivity.FaceFoldSymmetry

/-!
# The folded law at a mirror normal on the tori `ℤᵈ ⧸ Γ`

YM4/LP Lemma `lp:lem-fold-domination` (`YM4/LP/YM4_LP.tex` L982–990, proof L993–1110, upstream
`58f1e2e`) at an admissible mirror with normal `n` (`n ⬝ᵥ n ∣ 2`: the coordinate normals `±e_μ` and
the diagonal normals `±e_τ ± e_σ`), stated once for every normal: the faces are the torus isometries
`quotientIsometry Γ G g` of `TorusIsometry` (the coordinate faces invert the `μ`-links, so a face is
a transformation of the torus fields, not a permutation of the links).

* **Lifts of torus laws** (L1018–1019, L1081–1097): reflection positivity of a torus law at a
  torus map `f` passes to the law of the periodic continuation at every map `θ` with
  `θ Ũ = (f U)~` (`isReflectionPositiveOn_map_linkQuotientPullback_of_semiconj`); for a lattice
  isometry `g` preserving `Γ` and its torus isometry `Q g`, reflection positivity and invariance
  lift (`isReflectionPositiveOn_map_linkQuotientPullback_quotientIsometry`,
  `measurePreserving_map_linkQuotientPullback_quotientIsometry`). The diagonal
  `isReflectionPositiveOn_map_linkQuotientPullback` (`FoldDomination`) is the case `f = (· ∘ R)`
  of a permutation of the links.
* **The tangential source** (L1000–1010, L1040–1041): the tangential lattice
  `mirrorTangent n = 2ℤᵈ ∩ n^⊥` (witness `two_smul_single_mem_mirrorTangent_single`), its image
  `mirrorTangentFinset Γ n` on the torus and the slab-`0` source
  `mirrorTangentSum Γ n B U = ∑_{a ∈ P_∥/Γ} B((U ∘ T_a)~)`: invariant under the tangential
  translations, bounded, and a function of the closed strip `mirrorStripLinks Γ n m H` when `B` is
  a test of the bonds of the strip `0 ≤ (2/|n|²) n·y − m ≤ H` (`dependsOn_mirrorTangentSum`). The
  diagonal `diagTangent`, `diagTangentFinset`, `diagTangentSum` are the normal `e_τ − e_σ`
  (`diagTangent_eq_mirrorTangent`, `diagTangentFinset_eq_mirrorTangentFinset`,
  `diagTangentSum_eq_mirrorTangentSum`).
* **The tangential translations commute with the faces** of the normal (`n ⬝ᵥ p = 0`:
  `inl_mul_mirrorReflection_of_dotProduct_eq_zero`, `commute_quotientIsometry_inl_of_coe_eq`), so
  the folded sum of the tangential source is invariant under them
  (`faceFoldSum_mirrorTangentSum_comp_congr_addLeft`, from
  `RandomField.faceFoldSum_toFun_of_commute`) and **`μ_{Γ,t}(s) = |P_∥/Γ| μ_{Γ,t}(B^Γ)`** under
  the folded law of every finite torus law invariant under the tangential translations
  (`integral_mirrorTangentSum_tilted_faceFoldSum`, L1066–1068, L1073–1078).
* `mirrorUnfoldSum Γ n h M s`: the unfolded sum `∑_{z < 2M} s(U ∘ T_{z h n})` (L1022–1023);
  `diagUnfoldSum` is the normal `e_τ − e_σ` (`diagUnfoldSum_eq_mirrorUnfoldSum`).

Instances: the coordinate faces of the cubic tori (`FoldCoordinateSource`).
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure AffineSignedPerm Matrix Potential

namespace LatticeGauge

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {G : Type*}

/-! ### Laws of periodic continuations -/

section LiftLaw

variable [MeasurableSpace G]

/-- **Reflection positivity passes from a torus law to the law of the periodic continuation, for
every torus map**: if `θ Ũ = (f U)~` and the torus law is reflection positive for `f` on the links
`Λ'`, the lifted law is reflection positive for `θ` on every `Λ` whose projections lie in `Λ'`. The
faces of a torus are the case `f = (Q g).toFun`
(`isReflectionPositiveOn_map_linkQuotientPullback_quotientIsometry`). -/
theorem isReflectionPositiveOn_map_linkQuotientPullback_of_semiconj
    {μ : Measure (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G)}
    {f : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G}
    {θ : (LatticeLink (Fin d → ℤ) (Fin d) → G) → LatticeLink (Fin d → ℤ) (Fin d) → G}
    (hθm : Measurable θ) (hθ : ∀ U, θ (linkQuotientPullback Γ U) = linkQuotientPullback Γ (f U))
    {Λ' : Set (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d))}
    (hRP : RandomField.IsReflectionPositiveOn μ f Λ')
    {Λ : Set (LatticeLink (Fin d → ℤ) (Fin d))}
    (hΛ : ∀ l ∈ Λ, (⟨(l.site : (Fin d → ℤ) ⧸ Γ), l.dir⟩ :
      LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) ∈ Λ') :
    RandomField.IsReflectionPositiveOn (μ.map (linkQuotientPullback Γ)) θ Λ := by
  refine RandomField.IsReflectionPositiveOn.of_map measurable_linkQuotientPullback hθm (θX := f)
    hθ fun F hF hb ↦ ?_
  have hlift : Measurable[cylinderEvents (X := fun _ : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) ↦ G)
      Λ', cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G) Λ]
      (linkQuotientPullback (G := G) Γ) :=
    measurable_cylinderEvents_iff.2 fun l hl ↦ measurable_cylinderEvent_apply (hΛ l hl)
  obtain ⟨C, hC⟩ := hb
  exact hRP (fun U ↦ F (linkQuotientPullback Γ U)) (hF.comp hlift) ⟨C, fun U ↦ hC _⟩

variable [Group G] [MeasurableInv G]

/-- **Reflection positivity at a torus isometry lifts to the lattice isometry**: for `g`
preserving `Γ` (a coordinate face `faceReflection μ hsplit m`, a diagonal mirror, …), if the torus
law is reflection positive for `Q g` on the links `Λ'`, its periodic continuation is reflection
positive for `g` on every `Λ` projecting into `Λ'` (YM4/LP L1094–1097: "every continuous local test
in the closed half-space eventually lies in the corresponding torus half"). -/
theorem isReflectionPositiveOn_map_linkQuotientPullback_quotientIsometry (g : periodStabilizer Γ)
    {μ : Measure (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G)}
    {Λ' : Set (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d))}
    (hRP : RandomField.IsReflectionPositiveOn μ (quotientIsometry Γ G g).toFun Λ')
    {Λ : Set (LatticeLink (Fin d → ℤ) (Fin d))}
    (hΛ : ∀ l ∈ Λ, (⟨(l.site : (Fin d → ℤ) ⧸ Γ), l.dir⟩ :
      LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) ∈ Λ') :
    RandomField.IsReflectionPositiveOn (μ.map (linkQuotientPullback Γ))
      (latticeIsometry (R := ℤ) (G := G) (g : AffineSignedPerm (Fin d))).toFun Λ :=
  isReflectionPositiveOn_map_linkQuotientPullback_of_semiconj
    (latticeIsometry (R := ℤ) (G := G) _).measurable_toFun
    (toFun_latticeIsometry_linkQuotientPullback g) hRP hΛ

/-- **Invariance under a torus isometry lifts to the lattice isometry**: for `g` preserving `Γ`,
if `Q g` preserves the torus law, `g` preserves the law of its periodic continuation (YM4/LP
L1086–1087, L1093: "the period `Q_f` and reflection invariance pass"). -/
theorem measurePreserving_map_linkQuotientPullback_quotientIsometry (g : periodStabilizer Γ)
    {μ : Measure (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G)}
    (h : MeasurePreserving (quotientIsometry Γ G g).toFun μ μ) :
    MeasurePreserving (latticeIsometry (R := ℤ) (G := G) (g : AffineSignedPerm (Fin d))).toFun
      (μ.map (linkQuotientPullback Γ)) (μ.map (linkQuotientPullback Γ)) :=
  measurePreserving_map_linkQuotientPullback h
    (latticeIsometry (R := ℤ) (G := G) _).measurable_toFun
    (toFun_latticeIsometry_linkQuotientPullback g)

end LiftLaw

/-! ### The tangential source at a mirror normal -/

section Tangent

variable {n : Fin d → ℤ}

variable (n) in
/-- **The tangential lattice of a mirror normal** `P_∥ = 2ℤᵈ ∩ n^⊥` (YM4/LP L1000, L1006–1010:
for a coordinate normal the doubled other coordinate vectors, for `n = e_μ ± e_λ` the vectors
`2(e_μ ∓ e_λ)` and the doubled others). -/
def mirrorTangent : AddSubgroup (Fin d → ℤ) :=
  piPeriods (fun _ : Fin d ↦ (2 : ℤ)) ⊓
    (AddMonoidHom.mk' (fun p : Fin d → ℤ ↦ n ⬝ᵥ p) fun p q ↦ dotProduct_add n p q).ker

theorem mem_mirrorTangent {p : Fin d → ℤ} :
    p ∈ mirrorTangent n ↔ (∀ i, (2 : ℤ) ∣ p i) ∧ n ⬝ᵥ p = 0 := by
  simp only [mirrorTangent, AddSubgroup.mem_inf, mem_piPeriods, Int.mem_zmultiples_iff,
    AddMonoidHom.mem_ker, AddMonoidHom.mk'_apply]

/-- **The diagonal tangential lattice is the tangential lattice of `e_τ − e_σ`.** -/
theorem diagTangent_eq_mirrorTangent (τ σ : Fin d) :
    diagTangent τ σ = mirrorTangent (Pi.single τ 1 - Pi.single σ 1) := by
  ext p
  rw [mem_diagTangent, mem_mirrorTangent, sub_dotProduct, single_dotProduct, single_dotProduct,
    one_mul, one_mul, sub_eq_zero]

/-- **Witness**: the doubled coordinate vectors `2 e_ν`, `ν ≠ μ`, are tangential to the coordinate
mirrors `x_μ = c` (YM4/LP L1009: "use the other three doubled coordinate vectors"). -/
theorem two_smul_single_mem_mirrorTangent_single {μ ν : Fin d} (h : ν ≠ μ) :
    (2 : ℤ) • (Pi.single ν 1 : Fin d → ℤ) ∈ mirrorTangent (Pi.single μ 1) := by
  refine mem_mirrorTangent.2 ⟨fun i ↦ ⟨(Pi.single ν 1 : Fin d → ℤ) i, by simp⟩, ?_⟩
  rw [dotProduct_smul, single_dotProduct, Pi.single_eq_of_ne h.symm, mul_zero, smul_zero]

open Classical in
variable (Γ n) in
/-- **The tangential translations of the torus** `ℤᵈ ⧸ Γ`: the image of `P_∥`. -/
def mirrorTangentFinset [Fintype ((Fin d → ℤ) ⧸ Γ)] : Finset ((Fin d → ℤ) ⧸ Γ) :=
  Finset.univ.filter (· ∈ (mirrorTangent n).map (QuotientAddGroup.mk' Γ))

variable [Fintype ((Fin d → ℤ) ⧸ Γ)]

theorem mem_mirrorTangentFinset {a : (Fin d → ℤ) ⧸ Γ} :
    a ∈ mirrorTangentFinset Γ n ↔ a ∈ (mirrorTangent n).map (QuotientAddGroup.mk' Γ) := by
  classical
  simp [mirrorTangentFinset]

theorem mk_mem_mirrorTangentFinset {p : Fin d → ℤ} (hp : p ∈ mirrorTangent n) :
    ((p : (Fin d → ℤ) ⧸ Γ)) ∈ mirrorTangentFinset Γ n :=
  mem_mirrorTangentFinset.2 (AddSubgroup.mem_map_of_mem _ hp)

theorem diagTangentFinset_eq_mirrorTangentFinset (τ σ : Fin d) :
    diagTangentFinset Γ τ σ = mirrorTangentFinset Γ (Pi.single τ 1 - Pi.single σ 1) := by
  ext a
  rw [mem_diagTangentFinset, mem_mirrorTangentFinset, diagTangent_eq_mirrorTangent]

variable (Γ n) in
/-- **The tangential source** of a test `B` of the bonds of `ℤᵈ` on the torus `ℤᵈ ⧸ Γ`:
`s(U) = ∑_{a ∈ P_∥/Γ} B((U ∘ T_a)~)` (LP's slab-`0` exponent `∑_{v ∈ P_∥/JP_∥} (τ_v B)^Γ`,
L1040–1041). -/
def mirrorTangentSum (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) : ℝ :=
  ∑ a ∈ mirrorTangentFinset Γ n,
    B (linkQuotientPullback Γ (U ∘ LatticeLink.congr (Equiv.addLeft a) (Equiv.refl (Fin d))))

/-- **The diagonal tangential source is the tangential source of `e_τ − e_σ`.** -/
theorem diagTangentSum_eq_mirrorTangentSum (τ σ : Fin d)
    (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ) :
    diagTangentSum Γ τ σ B = mirrorTangentSum Γ (Pi.single τ 1 - Pi.single σ 1) B := by
  funext U
  unfold diagTangentSum mirrorTangentSum
  rw [diagTangentFinset_eq_mirrorTangentFinset]

/-- **The tangential source is invariant under the tangential translations.** -/
theorem mirrorTangentSum_comp_congr_addLeft {p : Fin d → ℤ} (hp : p ∈ mirrorTangent n)
    (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    mirrorTangentSum Γ n B (U ∘ LatticeLink.congr (Equiv.addLeft (p : (Fin d → ℤ) ⧸ Γ))
      (Equiv.refl (Fin d))) = mirrorTangentSum Γ n B U := by
  have hP : ((p : (Fin d → ℤ) ⧸ Γ)) ∈ (mirrorTangent n).map (QuotientAddGroup.mk' Γ) :=
    AddSubgroup.mem_map_of_mem _ hp
  unfold mirrorTangentSum
  simp only [comp_congr_addLeft_comp_congr_addLeft]
  refine Finset.sum_nbij' (fun a ↦ (p : (Fin d → ℤ) ⧸ Γ) + a)
    (fun a ↦ -(p : (Fin d → ℤ) ⧸ Γ) + a) (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a _ ↦ ?_)
    (fun a _ ↦ ?_) (fun a _ ↦ rfl)
  · exact mem_mirrorTangentFinset.2 (AddSubgroup.add_mem _ hP (mem_mirrorTangentFinset.1 ha))
  · exact mem_mirrorTangentFinset.2 (AddSubgroup.add_mem _ (AddSubgroup.neg_mem _ hP)
      (mem_mirrorTangentFinset.1 ha))
  · simp only [neg_add_cancel_left]
  · simp only [add_neg_cancel_left]

/-- The tangential source of a measurable test is measurable. -/
theorem measurable_mirrorTangentSum [MeasurableSpace G]
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ} (hB : Measurable B) :
    Measurable (mirrorTangentSum Γ n B) :=
  Finset.measurable_sum _ fun _ _ ↦ hB.comp (measurable_linkQuotientPullback.comp
    (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _))

/-- The tangential source of a test bounded by `C` is bounded by `|P_∥/Γ| C`. -/
theorem abs_mirrorTangentSum_le {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ} {C : ℝ}
    (hC : ∀ F, |B F| ≤ C) (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    |mirrorTangentSum Γ n B U| ≤ (mirrorTangentFinset Γ n).card * C := by
  unfold mirrorTangentSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ hC _

omit [Fintype ((Fin d → ℤ) ⧸ Γ)] in
/-- **A bond of a closed strip of `ℤᵈ`, translated tangentially, has a lift in the strip**: a
translation by `p ⊥ n` does not change the mirror functional `(2/|n|²) n·y − m`. -/
theorem add_mk_mem_mirrorStripLinks {p : Fin d → ℤ} (hp : n ⬝ᵥ p = 0) {m H : ℤ}
    {l : LatticeLink (Fin d → ℤ) (Fin d)}
    (hl : ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      0 ≤ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ y) - m ∧ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ y) - m ≤ H) :
    (⟨(p : (Fin d → ℤ) ⧸ Γ) + (l.site : (Fin d → ℤ) ⧸ Γ), l.dir⟩ :
      LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) ∈ mirrorStripLinks Γ n m H := by
  have key (z : Fin d → ℤ) : n ⬝ᵥ (p + z) = n ⬝ᵥ z := by rw [dotProduct_add, hp, zero_add]
  refine ⟨⟨p + l.site, l.dir⟩, fun y hy ↦ ?_, ?_⟩
  · rcases hy with rfl | rfl
    · rw [key]
      exact hl _ (Set.mem_insert _ _)
    · rw [show p + l.site + Pi.single l.dir 1 = p + (l.site + Pi.single l.dir 1) by abel, key]
      exact hl _ (Set.mem_insert_of_mem _ rfl)
  · dsimp only
    rw [QuotientAddGroup.mk_add]

/-- **The tangential source of a test of a closed strip is a function of the torus strip**
(the hypothesis `DependsOn s (mirrorStripLinks Γ n m H)` of the torus fold comparison). -/
theorem dependsOn_mirrorTangentSum [MeasurableSpace G] {m H : ℤ}
    {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ}
    {ΛB : Finset (LatticeLink (Fin d → ℤ) (Fin d))}
    (hBm : Measurable[cylinderEvents (X := fun _ : LatticeLink (Fin d → ℤ) (Fin d) ↦ G)
      (ΛB : Set (LatticeLink (Fin d → ℤ) (Fin d)))] B)
    (hslab : ∀ l ∈ ΛB, ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      0 ≤ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ y) - m ∧ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ y) - m ≤ H) :
    DependsOn (mirrorTangentSum Γ n B) (mirrorStripLinks Γ n m H) := by
  intro U U' hUU'
  unfold mirrorTangentSum
  refine Finset.sum_congr rfl fun a ha ↦ hBm.dependsOn_of_cylinderEvents fun l hl ↦ ?_
  obtain ⟨p, hp, rfl⟩ := AddSubgroup.mem_map.1 (mem_mirrorTangentFinset.1 ha)
  exact hUU' _ (add_mk_mem_mirrorStripLinks (mem_mirrorTangent.1 hp).2 (hslab l hl))

end Tangent

/-! ### The tangential translations commute with the faces -/

section Commute

/-- **A translation along a mirror commutes with the reflection in it**: for `n ⬝ᵥ p = 0` the
translation by `p` commutes with the reflection in `mirror n m` (its linear part fixes `p`). -/
theorem inl_mul_mirrorReflection_of_dotProduct_eq_zero {n p : Fin d → ℤ} (hp : n ⬝ᵥ p = 0)
    (hn : n ⬝ᵥ n ∣ 2) (m : ℤ) :
    (SemidirectProduct.inl (Multiplicative.ofAdd p) : AffineSignedPerm (Fin d)) *
        mirrorReflection n hn m =
      mirrorReflection n hn m * SemidirectProduct.inl (Multiplicative.ofAdd p) := by
  refine ext_smul (R := ℤ) fun x ↦ ?_
  rw [mul_smul, mul_smul, AffineSignedPerm.inl_smul, AffineSignedPerm.inl_smul,
    mirrorReflection_smul_intCast, mirrorReflection_smul_intCast]
  simp only [toAdd_ofAdd, Int.cast_id, dotProduct_add, hp, zero_add]
  abel

variable [Group G] [MeasurableSpace G] [MeasurableInv G]

/-- **The tangential translations of the torus commute with the faces of the normal**: for
`n ⬝ᵥ p = 0` and `g` the reflection in `mirror n m`, `Q(T_p) Q(g) = Q(g) Q(T_p)`. -/
theorem commute_quotientIsometry_inl_of_coe_eq {n p : Fin d → ℤ} (hp : n ⬝ᵥ p = 0)
    {hn : n ⬝ᵥ n ∣ 2} {m : ℤ} {g : periodStabilizer Γ}
    (hg : (g : AffineSignedPerm (Fin d)) = mirrorReflection n hn m) :
    Commute (quotientIsometry Γ G ⟨SemidirectProduct.inl (Multiplicative.ofAdd p),
      inl_mem_periodStabilizer _⟩) (quotientIsometry Γ G g) := by
  have e : (⟨SemidirectProduct.inl (Multiplicative.ofAdd p), inl_mem_periodStabilizer _⟩ * g :
      periodStabilizer Γ) =
      g * ⟨SemidirectProduct.inl (Multiplicative.ofAdd p), inl_mem_periodStabilizer _⟩ := by
    refine Subtype.ext ?_
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hg]
    exact inl_mul_mirrorReflection_of_dotProduct_eq_zero hp hn m
  exact (map_mul _ _ _).symm.trans ((congrArg _ e).trans (map_mul _ _ _))

/-- **The faces of a normal are involutions of the torus fields.** -/
theorem quotientIsometry_mul_self_of_coe_eq {n : Fin d → ℤ} {hn : n ⬝ᵥ n ∣ 2} {m : ℤ}
    {g : periodStabilizer Γ} (hg : (g : AffineSignedPerm (Fin d)) = mirrorReflection n hn m) :
    quotientIsometry Γ G g * quotientIsometry Γ G g = 1 := by
  rw [← map_mul, ← map_one (quotientIsometry Γ G)]
  refine congrArg _ (Subtype.ext ?_)
  rw [Subgroup.coe_mul, hg, Subgroup.coe_one]
  exact mirrorReflection_mul_self hn m

end Commute

/-! ### The folded law of the tangential source -/

section Mean

variable [Group G] [MeasurableSpace G] [MeasurableInv G] [Fintype ((Fin d → ℤ) ⧸ Γ)]
  {n : Fin d → ℤ} {hn : n ⬝ᵥ n ∣ 2} {a b : ℤ} {g₀ g₁ : periodStabilizer Γ}

/-- **The folded sum of the tangential source is invariant under the tangential translations**
(YM4/LP L1031: "`S_f` is invariant under `Q_f`", the tangential part), for the faces `g₀`, `g₁` of
any mirror normal `n`. -/
theorem faceFoldSum_mirrorTangentSum_comp_congr_addLeft
    (hg₀ : (g₀ : AffineSignedPerm (Fin d)) = mirrorReflection n hn a)
    (hg₁ : (g₁ : AffineSignedPerm (Fin d)) = mirrorReflection n hn b) (M : ℕ) [NeZero M]
    (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ) {p : Fin d → ℤ} (hp : p ∈ mirrorTangent n)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    RandomField.faceFoldSum (quotientIsometry Γ G g₀) (quotientIsometry Γ G g₁) M
        (mirrorTangentSum Γ n B)
        (U ∘ LatticeLink.congr (Equiv.addLeft (p : (Fin d → ℤ) ⧸ Γ)) (Equiv.refl (Fin d))) =
      RandomField.faceFoldSum (quotientIsometry Γ G g₀) (quotientIsometry Γ G g₁) M
        (mirrorTangentSum Γ n B) U := by
  rw [← toFun_inv_quotientIsometry_inl]
  exact RandomField.faceFoldSum_toFun_of_commute
    (commute_quotientIsometry_inl_of_coe_eq (mem_mirrorTangent.1 hp).2 hg₀).inv_left
    (commute_quotientIsometry_inl_of_coe_eq (mem_mirrorTangent.1 hp).2 hg₁).inv_left M
    (fun V ↦ by
      rw [toFun_inv_quotientIsometry_inl]
      exact mirrorTangentSum_comp_congr_addLeft hp B V) U

/-- **The tangential source has `|P_∥/Γ|` times the mean of the test under the folded law**
(YM4/LP L1066–1068, L1073–1078: `μ_{Γ,t}(s) = |P_∥/Γ| μ_{Γ,t}(B^Γ)`, the tangential copies having
the same mean by `Q_f` periodicity): for a finite torus law invariant under the tangential
translations and the faces `g₀`, `g₁` of a mirror normal `n`, the folded law of the tangential
source `s` of a bounded Borel test `B` gives `μ_t(s) = |P_∥/Γ| μ_t(B^Γ)`. -/
theorem integral_mirrorTangentSum_tilted_faceFoldSum
    (hg₀ : (g₀ : AffineSignedPerm (Fin d)) = mirrorReflection n hn a)
    (hg₁ : (g₁ : AffineSignedPerm (Fin d)) = mirrorReflection n hn b)
    {μ : Measure (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G)} [IsFiniteMeasure μ]
    (hμ : ∀ p ∈ mirrorTangent n, MeasurePreserving
      (fun U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G ↦
        U ∘ LatticeLink.congr (Equiv.addLeft (p : (Fin d → ℤ) ⧸ Γ)) (Equiv.refl (Fin d))) μ μ)
    (M : ℕ) [NeZero M] {B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ} (hB : Measurable B)
    {C : ℝ} (hBC : ∀ F, |B F| ≤ C) (t : ℝ) :
    ∫ U, mirrorTangentSum Γ n B U ∂(μ.tilted fun U ↦ t * RandomField.faceFoldSum
        (quotientIsometry Γ G g₀) (quotientIsometry Γ G g₁) M (mirrorTangentSum Γ n B) U) =
      (mirrorTangentFinset Γ n).card * ∫ U, B (linkQuotientPullback Γ U) ∂(μ.tilted fun U ↦
        t * RandomField.faceFoldSum (quotientIsometry Γ G g₀) (quotientIsometry Γ G g₁) M
          (mirrorTangentSum Γ n B) U) := by
  set μt := μ.tilted fun U ↦ t * RandomField.faceFoldSum (quotientIsometry Γ G g₀)
    (quotientIsometry Γ G g₁) M (mirrorTangentSum Γ n B) U with hμt
  have : IsFiniteMeasure μt := by rw [hμt]; infer_instance
  have hBl : Measurable fun U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G ↦
      B (linkQuotientPullback Γ U) := hB.comp measurable_linkQuotientPullback
  have hsm := measurable_mirrorTangentSum (Γ := Γ) (n := n) hB
  have hterm : ∀ q ∈ mirrorTangentFinset Γ n, ∫ U, B (linkQuotientPullback Γ
      (U ∘ LatticeLink.congr (Equiv.addLeft q) (Equiv.refl _))) ∂μt =
        ∫ U, B (linkQuotientPullback Γ U) ∂μt := fun q hq ↦ by
    obtain ⟨p, hp, rfl⟩ := AddSubgroup.mem_map.1 (mem_mirrorTangentFinset.1 hq)
    have hτ : (quotientIsometry Γ G ⟨SemidirectProduct.inl (Multiplicative.ofAdd p),
        inl_mem_periodStabilizer _⟩)⁻¹.toFun = fun U ↦ U ∘ LatticeLink.congr
          (Equiv.addLeft (p : (Fin d → ℤ) ⧸ Γ)) (Equiv.refl (Fin d)) :=
      funext (toFun_inv_quotientIsometry_inl p)
    have key := RandomField.integral_comp_tilted_faceFoldSum_of_commute
      (quotientIsometry_mul_self_of_coe_eq hg₀) (quotientIsometry_mul_self_of_coe_eq hg₁)
      (commute_quotientIsometry_inl_of_coe_eq (mem_mirrorTangent.1 hp).2 hg₀).inv_left
      (commute_quotientIsometry_inl_of_coe_eq (mem_mirrorTangent.1 hp).2 hg₁).inv_left M
      (by rw [hτ]; exact hμ p hp) hsm
      (fun U ↦ by rw [hτ]; exact mirrorTangentSum_comp_congr_addLeft hp B U) t
      (fun U ↦ B (linkQuotientPullback Γ U))
    simp only [toFun_inv_quotientIsometry_inl] at key
    exact key
  have hsi : ∀ q ∈ mirrorTangentFinset Γ n, Integrable (fun U ↦ B (linkQuotientPullback Γ
      (U ∘ LatticeLink.congr (Equiv.addLeft q) (Equiv.refl _)))) μt := fun q _ ↦
    Integrable.of_bound (hBl.comp (measurable_pi_iff.2 fun _ ↦
      measurable_pi_apply _)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun U ↦ by rw [Real.norm_eq_abs]; exact hBC _)
  unfold mirrorTangentSum
  rw [integral_finsetSum _ hsi, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

end Mean

/-! ### The unfolded sum at a mirror normal -/

section Unfold

variable {n : Fin d → ℤ}

variable (Γ n) in
/-- **The unfolded source sum at the normal `n`** `S_u(U) = ∑_{z < 2M} s(U ∘ T_{z h n})` (YM4/LP
L1022–1023, `w = h n`): the observable `s` of the slab `0` translated into the `2M` slabs. -/
def mirrorUnfoldSum (h : ℤ) (M : ℕ) [NeZero M]
    (s : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) : ℝ :=
  ∑ z : ZMod (2 * M), s (U ∘ LatticeLink.congr (Equiv.addLeft
    ((((z.val : ℤ) * h) • n : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)) (Equiv.refl (Fin d)))

/-- **`diagUnfoldSum` is the unfolded sum of the normal `e_τ − e_σ`.** -/
theorem diagUnfoldSum_eq_mirrorUnfoldSum [MeasurableSpace G] (τ σ : Fin d) (h : ℤ) (M : ℕ)
    [NeZero M] :
    diagUnfoldSum (G := G) Γ τ σ h M = mirrorUnfoldSum Γ (Pi.single τ 1 - Pi.single σ 1) h M :=
  rfl

end Unfold

end LatticeGauge
