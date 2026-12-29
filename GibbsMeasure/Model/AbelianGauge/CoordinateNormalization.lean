/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CoordinateSource
public import GibbsMeasure.Model.AbelianGauge.SliceGaussianDomination
public import GibbsMeasure.Model.AbelianGauge.CoverInsertionFunctional

/-!
# The source's functional of placed insertions as a slab functional

QED3.tex (31a47c5):3121–3137 evaluates `Z_T[φ_β ∏_a G_a]` on a rectangular torus
`T = C(n₁, n₂, n₃)` (`cubicProjHom L`, fermion characters `-1`) in a slice trace whose time is the
first coordinate: "The unfolded path variables are genuine local lifts … Gauge invariance therefore
allows the insertion to be evaluated directly at the path variables." This file proves that
normalization for any family of even local observables in boxes that embed disjointly:

* **The presentation** (`chamberFunctional_smul_prod_coverTwist_eq_quotRead`): the source's
  functional in a covering presentation `(τ, b)` equals the carrier's functional of the unsigned
  readings `quotRead` in the presentation `b · (g ∘ p)` of `τ · dg`, when `b · (g ∘ p) = 1` on the
  boxes; such a gauge exists because `p` is injective on the lattice points of the boxes
  (`exists_gauge_mul_eq_one`).
* **Flat configurations** (`exists_fieldStrength_eq_zero_linkField_eq_gaugeLinkField`,
  `exists_fieldStrength_eq_zero_linkField_eq_cubicBackground`): a pure gauge and the antiperiodic
  background are link fields of configurations of zero curvature; a configuration is determined by
  its curvature and link field (`eq_of_fieldStrength_eq_of_linkField_eq`).
* **Moving a flat background into the configuration** (`chamberFunctional_mul_linkField`: the
  configuration measure is translation invariant) and **reading it on a box where it is trivial**
  (`quotRead_add_eq_of_mem_boxObs`: a local observable does not see a flat configuration whose
  phases vanish on its box).
* **The time direction** (`map_isometrySubst_one_quotRead_pullbackConfig`,
  `sliceDirs_zero_eq_refl`, `sliceIsometry_toFun_timeHom`): the slice isometry
  `ℤ/L₀ × ∏ⱼ ℤ/L_{j+1} ≅ C(L)` has trivial linear part and carries the readings of the cover on one
  torus to those on the other.
* **The normalization**: the source's `Z_{C(L)}[ζ(F) ∏_a G_a]` in any covering presentation is the
  carrier's functional in the antiperiodic background with the insertions read at `c + β₀`, `β₀` the
  flat configuration of that background (`chamberFunctional_coverTwist_eq_cubicBackground`), and
  that is the functional of the slab torus `ℤ/L₀ × ∏ⱼ ℤ/L_{j+1}` with the slab background (seam at
  the time `-1`) and the pulled-back curvature character
  (`chamberFunctional_cubicBackground_eq_slab`).

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), L547–552, L776–797,
  L3084–3101, L3118–3137.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge

/-! ### Changes of presentation adapted to placed boxes -/

section Presentation

variable {n : ℕ} {s X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] [Fintype s]
  [DecidableEq s] [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

/-- **The source's functional of a product of admissible insertions with a scalar multiplier is the
carrier's functional of their unsigned readings in an adapted presentation** ([QED3]
eq:reg-functional, QED3.tex 31a47c5 L776–797, L1506–1507): if `b · (g ∘ p) = 1` on the fermion
sites of every `U a`, then for `F a ∈ 𝒜(U a)` and every scalar `ζ`,
`Z_τ[ζ ∏_a coverTwist p b (F a)] = Z_{τ · dg}[ζ ∏_a quotRead p r (F a)]`
(`chamberFunctional_coverTwist_mul_gauge`, `coverTwist_liftRead_eq_quotRead`). -/
theorem chamberFunctional_smul_prod_coverTwist_eq_quotRead (p : (Fin (n + 1) → ℤ) →+ X)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {r : ℝ}
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (b : (Fin (n + 1) → ℤ) → Circle)
    (g : X → Circle) {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {k : ℕ}
    {U : Fin k → Set (Fin (n + 1) → ℝ)}
    {F : Fin k → (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : ∀ a, F a ∈ admissible s r Γ (U a))
    (hb : ∀ a v, cube (intVec v) (1 / 2) ⊆ U a → b v * g (p v) = 1)
    (ζ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ ζ c • (List.ofFn fun a ↦
        coverTwist p b (liftRead p (F a) c)).prod) =
      chamberFunctional p γ w ρ M (τ * gaugeLinkField p g) r (fun c ↦ ζ c •
        (List.ofFn fun a ↦ quotRead p r (F a) c).prod) := by
  have h := chamberFunctional_coverTwist_mul_gauge p γ w ρ M τ b g r
    (fun c ↦ ζ c • (List.ofFn fun a ↦ liftRead p (F a) c).prod)
  simp only [map_smul, map_list_prod, List.map_ofFn, Function.comp_def] at h
  rw [← h]
  refine congrArg _ (funext fun c ↦ congrArg (ζ c • ·) (congrArg List.prod
    (List.ofFn_inj.2 (funext fun a ↦ ?_))))
  exact coverTwist_liftRead_eq_quotRead p (fun v hv ↦ hb a v hv) (hF a) c

end Presentation

/-- **A gauge equal to a given trivialization's inverse on placed boxes** (QED3.tex 31a47c5
L3090–3093, "embeds disjointly in `Γ`"): if the sets `U a` embed disjointly in `ker p`, then `p`
is injective on their lattice points, and every `b` has a gauge `g` of the quotient with
`b v · g (p v) = 1` at every lattice point `v` of every `U a`. -/
theorem exists_gauge_mul_eq_one {n : ℕ} {X : Type*} [AddCommGroup X]
    {p : (Fin (n + 1) → ℤ) →+ X} {κ : Type*} {U : κ → Set (Fin (n + 1) → ℝ)}
    (hU : EmbedsDisjointly p.ker U) (b : (Fin (n + 1) → ℤ) → Circle) :
    ∃ g : X → Circle, ∀ a v, intVec v ∈ U a → b v * g (p v) = 1 := by
  have key : ∀ a a' v v', intVec v ∈ U a → intVec v' ∈ U a' → p v' = p v → v' = v := by
    intro a a' v v' hv hv' hp
    by_contra hne
    have hγ : v - v' ∈ p.ker := by rw [AddMonoidHom.mem_ker, map_sub, hp, sub_self]
    refine Set.disjoint_left.1 (hU.2 a' a (v - v') hγ (Or.inr (sub_ne_zero.2 (Ne.symm hne))))
      ⟨intVec v', hv', ?_⟩ hv
    change intVec v' + intVec (v - v') = intVec v
    rw [← intVec_add, add_sub_cancel]
  refine ⟨fun x ↦ (b (Classical.epsilon fun v' ↦ (∃ a', intVec v' ∈ U a') ∧ p v' = x))⁻¹,
    fun a v hv ↦ ?_⟩
  obtain ⟨⟨a', ha'⟩, hpv⟩ := Classical.epsilon_spec
    (p := fun v' ↦ (∃ a', intVec v' ∈ U a') ∧ p v' = p v) ⟨v, ⟨a, hv⟩, rfl⟩
  dsimp only
  rw [key a a' v _ hv ha' hpv, mul_inv_cancel]

/-! ### Flat configurations -/

section Flat

variable {n : ℕ} {X : Type*} [AddCommGroup X]

/-- **A pure gauge is the link field of a flat configuration**: for `g : X → U(1)` there is a
configuration `η = (dλ, 0)`, `e^{2πiλ/r} = g`, with `F(η) = 0` and link field `dg`. -/
theorem exists_fieldStrength_eq_zero_linkField_eq_gaugeLinkField (p : (Fin (n + 1) → ℤ) →+ X)
    {r : ℝ} (hr : r ≠ 0) (g : X → Circle) :
    ∃ η : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      fieldStrength _ r 1 η = 0 ∧ linkField η = gaugeLinkField p g := by
  have hlift : ∀ x, ∃ l : ℝ, AddCircle.toCircle (l : AddCircle r) = g x := fun x ↦ by
    obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle hr).surjective (g x)
    induction θ using QuotientAddGroup.induction_on with
    | H l => exact ⟨l, by rw [← hθ, AddCircle.homeomorphCircle_apply]⟩
  choose lam hlam using hlift
  have hdd : coboundary (fun μ ↦ p (Pi.single μ 1)) 1
      (coboundary (fun μ ↦ p (Pi.single μ 1)) 0 fun v ↦ lam v.site) = 0 :=
    coboundary_coboundary _
  refine ⟨((coboundary (fun μ ↦ p (Pi.single μ 1)) 0 (fun v ↦ lam v.site),
    (0 : cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1))) :
      Configuration (fun μ ↦ p (Pi.single μ 1)) r 1), ?_, ?_⟩
  · rw [fieldStrength_mk, hdd]
    funext σ
    simp
  · funext b
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
    rw [gaugeLinkField_linkEquiv]
    change Circle.exp (2 * Real.pi / r * coboundary (fun μ ↦ p (Pi.single μ 1)) 0
      (fun v ↦ lam v.site) (linkEquiv (x, ν))) = _
    rw [coboundary_zero_apply]
    change Circle.exp (2 * Real.pi / r * (lam (x + p (Pi.single ν 1)) - lam x)) = _
    rw [← hlam x, ← hlam (x + p (Pi.single ν 1)), AddCircle.toCircle_apply_mk,
      AddCircle.toCircle_apply_mk, mul_sub, Circle.exp_sub, div_eq_mul_inv, mul_comm]

/-- **The antiperiodic background is the link field of a flat configuration**:
`cubicBackground L c` is the link field of `((r/2) · seam c, 0)`, whose curvature vanishes
(`coboundary_seam`). -/
theorem exists_fieldStrength_eq_zero_linkField_eq_cubicBackground (L : Fin (n + 1) → ℕ)
    [∀ i, NeZero (L i)] {r : ℝ} (hr : r ≠ 0) (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) :
    ∃ β : Configuration (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1,
      fieldStrength _ r 1 β = 0 ∧ linkField β = cubicBackground L c := by
  have hA : coboundary (fun μ ↦ cubicProjHom L (Pi.single μ 1)) 1
      ((r / 2) • seam (n := L) (fun I ↦ (c I : ℝ))) = 0 := by
    rw [show (fun μ ↦ cubicProjHom L (Pi.single μ 1)) =
      fun i ↦ (Pi.single i 1 : ∀ i, ZMod (L i)) from funext (cubicProjHom_single L),
      coboundary_smul, coboundary_seam, smul_zero]
  refine ⟨(((r / 2) • seam (n := L) (fun I ↦ (c I : ℝ)),
    (0 : cocycles ℤ (fun μ ↦ cubicProjHom L (Pi.single μ 1)) (1 + 1))) :
      Configuration (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1), ?_, ?_⟩
  · rw [fieldStrength_mk, hA]
    funext σ
    simp
  · have hhalf : AddCircle.toCircle ((r / 2 : ℝ) : AddCircle r) = (-1 : Circle) := by
      apply Subtype.ext
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp,
        show 2 * Real.pi / r * (r / 2) = Real.pi by field_simp, Complex.exp_pi_mul_I]
      rfl
    funext b
    have hs : seam (n := L) (fun I ↦ (c I : ℝ)) b = (seam (R := ℤ) (n := L) c b : ℝ) := by
      simp only [seam_apply]
      split_ifs <;> simp
    change AddCircle.toCircle (((r / 2) * seam (n := L) (fun I ↦ (c I : ℝ)) b : ℝ) :
      AddCircle r) = _
    rw [hs, mul_comm (r / 2), ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.toCircle_zsmul,
      hhalf]
    rfl

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {e : ι → X} {r : ℝ}

/-- A configuration whose link field is `1` on a link has phase `0` there. -/
theorem phase_eq_zero_of_linkField_eq_one (hr : r ≠ 0) {c : Configuration e r 1}
    {b : CubicalCell X ι 1} (h : linkField c b = 1) : phase e r 1 c b = 0 :=
  AddCircle.injective_toCircle hr (h.trans AddCircle.toCircle_zero.symm)

/-- **A configuration is determined by its curvature and its link field** (QED3.tex 31a47c5
L547–552: the classes `(A, z) ∼ (A + r k, z - dk)`): if `F(c) = F(c')` and `u(c) = u(c')`, then
`c = c'`. -/
theorem eq_of_fieldStrength_eq_of_linkField_eq (hr : r ≠ 0) {c c' : Configuration e r 1}
    (hF : fieldStrength e r 1 c = fieldStrength e r 1 c') (hL : linkField c = linkField c') :
    c = c' := by
  rw [← sub_eq_zero]
  have hF0 : fieldStrength e r 1 (c - c') = 0 := by rw [map_sub, hF, sub_self]
  have hP : ∀ b, phase e r 1 (c - c') b = 0 := fun b ↦ by
    refine AddCircle.injective_toCircle hr ?_
    have h := congrFun hL b
    change AddCircle.toCircle (phase e r 1 c b) = AddCircle.toCircle (phase e r 1 c' b) at h
    rw [map_sub, Pi.sub_apply, sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg, h,
      mul_inv_cancel, AddCircle.toCircle_zero]
  generalize c - c' = d at hF0 hP
  induction d using QuotientAddGroup.induction_on with
  | H q =>
    obtain ⟨A, z⟩ := q
    choose m hm' using fun b ↦ (AddCircle.coe_eq_zero_iff r).1 (hP b)
    have hm : ∀ b, m b • r = A b := hm'
    have hA : A = fun b ↦ r * (m b : ℝ) := funext fun b ↦ by rw [← hm b, zsmul_eq_mul, mul_comm]
    refine (QuotientAddGroup.eq_zero_iff _).2
      ⟨m, Prod.ext hA.symm (Subtype.ext (funext fun σ ↦ ?_))⟩
    have hσ := congrFun hF0 σ
    rw [fieldStrength_mk, hA, coboundary_mul_intCast] at hσ
    simp only [Pi.add_apply, Pi.zero_apply, ← mul_add] at hσ
    have h0 : ((coboundary e 1 m σ + (z : CubicalCell X ι (1 + 1) → ℤ) σ : ℤ) : ℝ) = 0 := by
      push_cast
      exact (mul_eq_zero.1 hσ).resolve_left hr
    have h1 := Int.cast_eq_zero.1 h0
    simp only [integerShift_apply, NegMemClass.coe_neg, Pi.neg_apply]
    omega

end Flat

/-! ### Translating and reading flat configurations -/

section Translate

variable {n : ℕ} {s X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] [Fintype s]
  [DecidableEq s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

/-- **A flat link field moves from the background into the configuration** (translation
invariance of the configuration measure, `measurePreserving_add_right`): if `F(η) = 0`, then
`Z_{u · u(η)}[G] = Z_u[G(· - η)]`. -/
theorem chamberFunctional_mul_linkField (p : (Fin (n + 1) → ℤ) →+ X)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ} (hr : 0 < r)
    {η : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1} (hη : fieldStrength _ r 1 η = 0)
    (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    chamberFunctional p γ w ρ M (u * linkField η) r G =
      chamberFunctional p γ w ρ M u r fun c ↦ G (c - η) := by
  rw [chamberFunctional_eq_integral, chamberFunctional_eq_integral]
  let shift : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ≃ᵐ
      Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 :=
    { toEquiv := Equiv.addRight η
      measurable_toFun := (measurePreserving_add_right hr η).measurable
      measurable_invFun := (measurePreserving_add_right hr (-η)).measurable }
  refine Eq.trans ?_ ((measurePreserving_add_right hr η).integral_comp' (f := shift) _)
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  dsimp only
  rw [show shift c = c + η from rfl]
  simp only [map_add, hη, add_zero, linkField_add, add_sub_cancel_right, mul_assoc]
  rw [mul_comm (linkField c) (linkField η)]

end Translate

section Local

variable {n : ℕ} {s X : Type*} [AddCommGroup X] [Fintype X] [Fintype s]
  [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]

/-- **A local observable does not see a flat configuration whose phases vanish on its box**
(QED3.tex 31a47c5 L3129–3137, "two local lifts with these curvatures and phases differ by an
integer exact cochain"): for `F ∈ 𝒢(B)`, `F(δ) = 0` and `δ` of phase `0` on the links of `B`,
`ι_p F (c + δ) = ι_p F (c)` (`liftRead_add_eq_of_phase_eq_zero`). -/
theorem quotRead_add_eq_of_mem_boxObs {r : ℝ} (hr : r ≠ 0) {y : Fin (n + 1) → ℝ} {ρ : ℝ}
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ boxObs s r y ρ)
    (p : (Fin (n + 1) → ℤ) →+ X) {δ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1}
    (hδF : fieldStrength _ r 1 δ = 0)
    (hδ : ∀ b ∈ cellsIn (cube y ρ) 1, phase _ r 1 δ ⟨p b.site, b.dirs⟩ = 0)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    quotRead p r F (c + δ) = quotRead p r F c := by
  rw [quotRead_apply, quotRead_apply]
  refine congrArg (coverQuot p) (liftRead_add_eq_of_phase_eq_zero hr
    (fun x i ↦ map_add p x (Pi.single i 1)) (fun Â l ↦ add_mul_coboundary_of_mem_boxObs hF Â l)
    (lo := fun μ ↦ 2 * ⌈y μ - ρ⌉ - 1) (hi := fun μ ↦ 2 * ⌊y μ + ρ⌋ + 1)
    (fun Â Â' h ↦ hF.1 Â Â' fun b hb ↦ h b (by rwa [cellsIn_cube_eq_boxCells] at hb)) hδF
    (fun b hb ↦ hδ b (by rwa [cellsIn_cube_eq_boxCells])) c)

end Local

/-! ### The time direction of a rectangular torus -/

section Relabel

variable {n : ℕ} {s X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X]
  [DecidableEq Y] [Fintype X] [Fintype Y] [Fintype s] [DecidableEq s]
  {p : (Fin (n + 1) → ℤ) →+ X} {p' : (Fin (n + 1) → ℤ) →+ Y}
  (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1)))

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
/-- **An isometry with trivial linear part over the cover moves the cells read on one torus to
those read on the other**: if `φ ∘ p = p'`, the directions and signs are trivial, then
`φ (p c) = p' c` for every cell `c` of the cover. -/
theorem cellMap_mk_eq_of_refl (hφ : ∀ v, φ.toFun (p v) = p' v)
    (hdirs : φ.dirs = Equiv.refl _) (hsign : φ.sign = fun _ ↦ 1) {k : ℕ}
    (c : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k) :
    φ.cellMap ⟨p c.site, c.dirs⟩ = ⟨p' c.site, c.dirs⟩ := by
  refine CubicalCell.ext ?_ (Subtype.ext ?_)
  · rw [LatticeIsometry.cellMap_site, hφ, hsign]
    simp [show (1 : ℤˣ) ≠ -1 by decide]
  · rw [LatticeIsometry.coe_cellMap_dirs, hdirs]
    simp

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
/-- **The linear part of an isometry with trivial directions and signs is trivial.** -/
theorem signedPerm_eq_one_of_refl (hdirs : φ.dirs = Equiv.refl _)
    (hsign : φ.sign = fun _ ↦ 1) : φ.signedPerm = 1 := by
  unfold LatticeIsometry.signedPerm
  rw [hdirs, hsign]
  rfl

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] [Fintype s] [DecidableEq s] in
/-- **A lift through `p'` is a lift of the pulled-back configuration through `p`**, for an
isometry with trivial linear part and `φ ∘ p = p'`. -/
theorem IsLiftOn.pullbackConfig_of_refl (hφ : ∀ v, φ.toFun (p v) = p' v)
    (hdirs : φ.dirs = Equiv.refl _) (hsign : φ.sign = fun _ ↦ 1) {r : ℝ}
    {c : Configuration (fun μ ↦ p' (Pi.single μ 1)) r 1}
    {Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hÂ : IsLiftOn p' c Set.univ Set.univ Â) :
    IsLiftOn p (pullbackConfig φ r 1 c) Set.univ Set.univ Â := by
  refine ⟨fun b _ ↦ ?_, fun σ _ ↦ ?_⟩
  · rw [phase_pullbackConfig, cellMap_mk_eq_of_refl φ hφ hdirs hsign, hdirs, hsign,
      orientation_refl_one, one_smul]
    exact hÂ.1 b (Set.mem_univ _)
  · rw [fieldStrength_pullbackConfig, φ.pullback_eq, cellMap_mk_eq_of_refl φ hφ hdirs hsign,
      hdirs, hsign, orientation_refl_one, one_mul]
    exact hÂ.2 σ (Set.mem_univ _)

variable [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  [LinearOrder ((Y × SignedPerm (Fin (n + 1))) × s)]

omit [DecidableEq Y] in
/-- **The generator substitution of an isometry with trivial linear part intertwines the quotient
maps of the cover**: `ℓ_φ ∘ ι_p = ι_{p'}` when `φ ∘ p = p'`. -/
theorem map_isometrySubst_one_coverQuot (hφ : ∀ v, φ.toFun (p v) = p' v)
    (hR : φ.signedPerm = 1) (x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    ExteriorAlgebra.map (isometrySubst φ 1 1) (coverQuot p x) = coverQuot p' x := by
  classical
  have hsub : isometrySubst (s := s) φ 1 1 =
      (relabel ((chamberEquiv φ.toEquiv φ.signedPerm).prodCongr (Equiv.refl s))).toLinearMap := by
    rw [isometrySubst, Matrix.one_kronecker_one, Matrix.transpose_one, pairMap_one_one,
      LinearMap.comp_id]
  have hrel (q : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) (a : ℂ) :
      relabel ((chamberEquiv φ.toEquiv φ.signedPerm).prodCongr (Equiv.refl s)) (Pi.single q a) =
        Pi.single (toLex (((chamberEquiv φ.toEquiv φ.signedPerm).prodCongr (Equiv.refl s))
          (ofLex q).1, (ofLex q).2)) a := by
    convert relabel_single _ q a
    exact inferInstance
  rw [← AlgHom.comp_apply, coverQuot, coverQuot, ExteriorAlgebra.map_comp_map]
  congr 2
  refine Finsupp.lhom_ext fun g a ↦ ?_
  obtain ⟨⟨⟨⟨v, σ⟩, α⟩, i⟩, rfl⟩ := toLex.surjective g
  simp only [hsub, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.linearEquivFunOnFinite_single,
    ofLex_toLex]
  rw [hrel, ofLex_toLex]
  congr 3
  change ((φ.toFun (p v), φ.signedPerm * σ), α) = ((p' v, σ), α)
  rw [hφ, hR, one_mul]

omit [DecidableEq Y] in
/-- **The readings of the cover on two tori related by an isometry with trivial linear part**
(`φ ∘ p = p'`): for admissible `F`, `ℓ_φ (ι_p F (φ* c)) = ι_{p'} F (c)`. -/
theorem map_isometrySubst_one_quotRead_pullbackConfig
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
    (hφ : ∀ v, φ.toFun (p v) = p' v) (hdirs : φ.dirs = Equiv.refl _)
    (hsign : φ.sign = fun _ ↦ 1) {r : ℝ} (hr : r ≠ 0) {Γ : AddSubgroup (Fin (n + 1) → ℤ)}
    {U : Set (Fin (n + 1) → ℝ)} {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r Γ U)
    (c : Configuration (fun μ ↦ p' (Pi.single μ 1)) r 1) :
    ExteriorAlgebra.map (isometrySubst φ 1 1) (quotRead p r F (pullbackConfig φ r 1 c)) =
      quotRead p' r F c := by
  obtain ⟨Â, hÂ⟩ := exists_isLiftOn_univ (fun x i ↦ map_add p' x (Pi.single i 1)) c
  rw [quotRead_eq_of_isLiftOn hr hF p (hÂ.pullbackConfig_of_refl φ hφ hdirs hsign),
    quotRead_eq_of_isLiftOn hr hF p' hÂ,
    map_isometrySubst_one_coverQuot φ hφ (signedPerm_eq_one_of_refl φ hdirs hsign)]

/-- **The first coordinate as the time direction has trivial directions**: `sliceDirs 0 = id`. -/
theorem sliceDirs_zero_eq_refl (n : ℕ) : sliceDirs (n := n) 0 = Equiv.refl (Fin (n + 1)) := by
  ext i
  induction i using Fin.cases with
  | zero => rw [sliceDirs_zero, Equiv.refl_apply]
  | succ j => rw [sliceDirs_succ, Fin.succAbove_zero, Equiv.refl_apply]

/-- **The slice isometry of the first coordinate over the cover**: `φ ∘ timeHom = cubicProjHom`,
the identification `ℤ/L₀ × ∏ⱼ ℤ/L_{j+1} ≅ C(L)` of the two quotients of `ℤⁿ⁺¹`. -/
theorem sliceIsometry_toFun_timeHom {n : ℕ} (L : Fin (n + 1) → ℕ) (v : Fin (n + 1) → ℤ) :
    (sliceIsometry L 0).toFun (timeHom (1 : ZMod (L 0)) (sliceSteps L 0) v) =
      cubicProjHom L v := by
  have h0 : (sliceIsometry L 0).toFun 0 = 0 := by
    rw [sliceIsometry_toFun]
    funext i
    induction i using Fin.succAboveCases 0 with
    | x => simp
    | p j =>
      rw [Fin.insertNth_apply_succAbove]
      rfl
  have h := (sliceIsometry L 0).toFun_add 0 v
  rw [zero_add, h0, zero_add, signedPerm_eq_one_of_refl _ (sliceDirs_zero_eq_refl n) rfl,
    one_smul] at h
  exact h

/-- **The spatial background of the slices is the antiperiodic background of the spatial torus**:
`sliceBackground L μ = cubicBackground (L ∘ μ.succAbove) 1`. -/
theorem sliceBackground_eq_cubicBackground {n : ℕ} (L : Fin (n + 2) → ℕ) (μ : Fin (n + 2)) :
    sliceBackground L μ = cubicBackground (fun j ↦ L (μ.succAbove j)) 1 := by
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  rw [sliceBackground, Equiv.symm_apply_apply, cubicBackground_one_linkEquiv]

/-- The periods `L_μ e_μ` of `C(L)`. -/
theorem cubicProjHom_add_period {n : ℕ} (L : Fin (n + 1) → ℕ) (y : Fin (n + 1) → ℤ)
    (μ : Fin (n + 1)) : cubicProjHom L (y + (L μ : ℤ) • Pi.single μ 1) = cubicProjHom L y := by
  have h : cubicProjHom L ((L μ : ℤ) • Pi.single μ 1) = 0 := by
    funext i
    simp only [cubicProjHom_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Pi.zero_apply]
    split_ifs with h
    · subst h
      simp
    · simp
  rw [map_add, h, add_zero]

end Relabel

/-! ### The normalization on `C(L)` -/

section Slab

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]

/-- **The pairing of a curvature character with the pulled-back curvature** along the slice
isometry: `⟨φ* β, F(φ* c)⟩ = ⟨β, F(c)⟩` (`sum_pullback_mul_pullback`). -/
theorem sum_slicePullback_mul_fieldStrength_pullbackConfig (L : Fin (n + 1) → ℕ)
    [∀ i, NeZero (L i)] (μ : Fin (n + 1)) {r : ℝ}
    (β : CubicalCell (∀ i, ZMod (L i)) (Fin (n + 1)) 2 → ℝ)
    (c : Configuration (fun i ↦ cubicProjHom L (Pi.single i 1)) r 1) :
    ∑ σ, slicePullback L μ β σ * fieldStrength
        (fun i ↦ timeHom (1 : ZMod (L μ)) (sliceSteps L μ) (Pi.single i 1)) r 1
          (pullbackConfig (sliceIsometry L μ) r 1 c) σ =
      ∑ σ, β σ * fieldStrength (fun i ↦ cubicProjHom L (Pi.single i 1)) r 1 c σ := by
  rw [fieldStrength_pullbackConfig]
  exact (sliceIsometry L μ).sum_pullback_mul_pullback β _

/-- **The source's functional of placed insertions on `C(L)` in the antiperiodic background**
(QED3.tex 31a47c5 L3121–3137, "The unfolded path variables are genuine local lifts … Gauge
invariance therefore allows the insertion to be evaluated directly at the path variables"): for
even local observables `F a ∈ 𝒢^{ev}(B_a)` whose boxes embed disjointly in the periods of `C(L)`,
every covering presentation `(τ, b)` of the source's characters `-1`, every scalar `ζ` of the
curvature and every flat `β₀` with link field `cubicBackground L 1`,
`Z_τ[ζ(F) ∏_a coverTwist b (F a)] = Z_{cubicBackground L 1}[ζ(F) ∏_a ι(F a)(· + β₀)]`. A
presentation equal to `1` on the boxes exists (`exists_gauge_mul_eq_one`), reads the insertions by
`quotRead` (`chamberFunctional_smul_prod_coverTwist_eq_quotRead`); its background is
`cubicBackground L 1 · dg'`, the pure gauge moves into the configuration
(`chamberFunctional_mul_linkField`), and the flat difference with `β₀` is trivial on every box
(`quotRead_add_eq_of_mem_boxObs`). -/
theorem chamberFunctional_coverTwist_eq_cubicBackground (L : Fin (n + 1) → ℕ)
    [∀ i, NeZero (L i)] [LinearOrder (((∀ i, ZMod (L i)) × SignedPerm (Fin (n + 1))) × s)]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {r : ℝ} (hr : 0 < r)
    {τ : CubicalCell (∀ i, ZMod (L i)) (Fin (n + 1)) 1 → Circle}
    {b : (Fin (n + 1) → ℤ) → Circle}
    (hτ : ∀ v ν, τ (linkEquiv (cubicProjHom L v, ν)) = (b v)⁻¹ * b (v + Pi.single ν 1))
    (hb : ∀ v μ, b (v + (L μ : ℤ) • Pi.single μ 1) = -b v)
    {k : ℕ} {z : Fin k → Fin (n + 1) → ℝ} {R : Fin k → ℝ}
    {F : Fin k → (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : ∀ a, F a ∈ boxObsEven s r (z a) (R a))
    (hU : EmbedsDisjointly (cubicProjHom L).ker fun a ↦ cube (z a) (R a))
    (ζ : (CubicalCell (∀ i, ZMod (L i)) (Fin (n + 1)) (1 + 1) → ℝ) → ℂ)
    {β₀ : Configuration (fun i ↦ cubicProjHom L (Pi.single i 1)) r 1}
    (hβ₀F : fieldStrength _ r 1 β₀ = 0) (hβ₀ : linkField β₀ = cubicBackground L 1) :
    chamberFunctional (cubicProjHom L) γ w ρ M τ r (fun c ↦
        ζ (fieldStrength (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1 c) •
          (List.ofFn fun a ↦ coverTwist (cubicProjHom L) b
            (liftRead (cubicProjHom L) (F a) c)).prod) =
      chamberFunctional (cubicProjHom L) γ w ρ M (cubicBackground L 1) r (fun c ↦
        ζ (fieldStrength (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1 c) •
          (List.ofFn fun a ↦ quotRead (cubicProjHom L) r (F a) (c + β₀)).prod) := by
  classical
  obtain ⟨g', hg'⟩ := exists_gauge_mul_eq_one hU (coordTorusTrivialization L 0)
  have hb₀ : ∀ y μ, coordTorusTrivialization L 0 (y + (L μ : ℤ) • Pi.single μ 1) *
      g' (cubicProjHom L (y + (L μ : ℤ) • Pi.single μ 1)) =
        -(coordTorusTrivialization L 0 y * g' (cubicProjHom L y)) := fun y μ ↦ by
    rw [coordTorusTrivialization_add_smul_single, cubicProjHom_add_period, neg_mul]
  obtain ⟨g, hg⟩ := exists_eq_mul_comp_of_ker (cubicProjHom_surjective L) b
    (fun v ↦ coordTorusTrivialization L 0 v * g' (cubicProjHom L v))
    (fun v g hg ↦ inv_mul_add_cubicProjHom
      (b' := fun v ↦ coordTorusTrivialization L 0 v * g' (cubicProjHom L v)) hb hb₀ v g hg)
  have hτ₀ : τ * gaugeLinkField (cubicProjHom L) g =
      cubicBackground L 1 * gaugeLinkField (cubicProjHom L) g' := by
    funext l
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
    obtain ⟨y, rfl⟩ := cubicProjHom_surjective L x
    rw [Pi.mul_apply, Pi.mul_apply, hτ, gaugeLinkField_linkEquiv, gaugeLinkField_linkEquiv,
      cubicBackground_linkEquiv_trivialization, ← map_add, mul_mul_mul_comm,
      mul_mul_mul_comm (coordTorusTrivialization L 0 y)⁻¹, ← mul_inv, ← mul_inv, ← hg y,
      ← hg (y + Pi.single ν 1)]
  have hadm : ∀ a, F a ∈ admissible s r (cubicProjHom L).ker (cube (z a) (R a)) := fun a ↦
    mem_admissible_of_mem_boxObsEven (hF a) subset_rfl (hU.1 a)
  rw [chamberFunctional_smul_prod_coverTwist_eq_quotRead (cubicProjHom L) γ w ρ M τ b g hadm
    (fun a v hv ↦ (hg v).symm.trans (hg' a v (hv fun i ↦ by simp))), hτ₀]
  obtain ⟨η, hηF, hη⟩ :=
    exists_fieldStrength_eq_zero_linkField_eq_gaugeLinkField (cubicProjHom L) hr.ne' g'
  rw [← hη, chamberFunctional_mul_linkField _ γ w ρ M _ hr hηF]
  refine congrArg _ (funext fun c ↦ ?_)
  rw [map_sub, hηF, sub_zero]
  refine congrArg (_ • ·) (congrArg List.prod (List.ofFn_inj.2 (funext fun a ↦ ?_)))
  have hδF : fieldStrength _ r 1 (β₀ + η) = 0 := by rw [map_add, hβ₀F, hηF, add_zero]
  have key := quotRead_add_eq_of_mem_boxObs hr.ne' (hF a).1 (cubicProjHom L) hδF
    (fun bc hbc ↦ ?_) (c - η)
  · rw [← key]
    exact congrArg (quotRead (cubicProjHom L) r (F a)) (by abel)
  apply phase_eq_zero_of_linkField_eq_one hr.ne'
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective bc
  have hx0 : intVec x ∈ cube (z a) (R a) := hbc (intVec_site_mem_cellSet _)
  have hx1 : intVec (x + Pi.single ν 1) ∈ cube (z a) (R a) := by
    refine hbc ?_
    convert intVec_add_mem_cellSet (linkEquiv (x, ν)) using 2
    funext i
    simp [Pi.single_apply, linkEquiv_apply, Set.powersetCard.val_ofCard, eq_comm]
  change linkField (β₀ + η) (linkEquiv (cubicProjHom L x, ν)) = 1
  rw [linkField_add, Pi.mul_apply, hβ₀, hη, gaugeLinkField_linkEquiv,
    cubicBackground_linkEquiv_trivialization, ← map_add, mul_mul_mul_comm, ← mul_inv,
    hg' a x hx0, hg' a _ hx1, inv_one, one_mul]

/-- **The antiperiodic `C(L)` with the first coordinate as time is the slab torus**
(QED3.tex 31a47c5 L3120, "Choose the time direction to be the first coordinate"): along the
slice isometry `ℤ/L₀ × ∏ⱼ ℤ/L_{j+1} ≅ C(L)` (trivial linear part,
`pullbackLinkField_sliceIsometry_cubicBackground`: the antiperiodic background is the slab
background with the seam at `-1`), `Z_{cubicBackground L 1}[ζ(⟨β, F⟩) ∏_a ι(F a)(· + β₀)]` is the
slab functional of `ζ(⟨φ* β, F⟩) ∏_a ι(F a)(· + β₀')` for the flat `β₀'` of the slab background,
for admissible `F a`. -/
theorem chamberFunctional_cubicBackground_eq_slab (L : Fin (n + 1) → ℕ) [∀ i, NeZero (L i)]
    [LinearOrder (((∀ i, ZMod (L i)) × SignedPerm (Fin (n + 1))) × s)]
    [LinearOrder (((ZMod (L 0) × SliceSpace L 0) × SignedPerm (Fin (n + 1))) × s)]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {r : ℝ} (hr : 0 < r)
    {k : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {U : Fin k → Set (Fin (n + 1) → ℝ)}
    {F : Fin k → (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : ∀ a, F a ∈ admissible s r Γ (U a))
    (ζ : ℝ → ℂ) (β : CubicalCell (∀ i, ZMod (L i)) (Fin (n + 1)) 2 → ℝ)
    {β₀ : Configuration (fun i ↦ cubicProjHom L (Pi.single i 1)) r 1}
    (hβ₀F : fieldStrength _ r 1 β₀ = 0) (hβ₀ : linkField β₀ = cubicBackground L 1)
    {β₀' : Configuration (fun i ↦ timeHom (1 : ZMod (L 0)) (sliceSteps L 0) (Pi.single i 1)) r 1}
    (hβ₀'F : fieldStrength _ r 1 β₀' = 0)
    (hβ₀' : linkField β₀' = slabBackground (sliceBackground L 0) (-1)) :
    chamberFunctional (cubicProjHom L) γ w ρ M (cubicBackground L 1) r (fun c ↦
        ζ (∑ σ, β σ * fieldStrength (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1 c σ) •
          (List.ofFn fun a ↦ quotRead (cubicProjHom L) r (F a) (c + β₀)).prod) =
      chamberFunctional (timeHom (1 : ZMod (L 0)) (sliceSteps L 0)) γ w ρ M
        (slabBackground (sliceBackground L 0) (-1)) r (fun c ↦ ζ (∑ σ,
          slicePullback L 0 β σ * fieldStrength
            (fun i ↦ timeHom (1 : ZMod (L 0)) (sliceSteps L 0) (Pi.single i 1)) r 1 c σ) •
              (List.ofFn fun a ↦ quotRead (timeHom (1 : ZMod (L 0)) (sliceSteps L 0))
                r (F a) (c + β₀')).prod) := by
  have hR1 : (sliceIsometry L 0).signedPerm = 1 :=
    signedPerm_eq_one_of_refl _ (sliceDirs_zero_eq_refl n) rfl
  have hpb := chamberFunctional_pullbackConfig (sliceIsometry L 0) (γ := γ) w ρ M
    (cubicBackground L 1) hr (S := 1) (S' := 1) (Matrix.one_mul 1)
    (fun v ↦ by rw [hR1, one_smul, Matrix.one_mul, Matrix.mul_one])
    (fun c ↦ ζ (∑ σ, slicePullback L 0 β σ * fieldStrength
      (fun i ↦ timeHom (1 : ZMod (L 0)) (sliceSteps L 0) (Pi.single i 1)) r 1 c σ) •
        (List.ofFn fun a ↦ quotRead (timeHom (1 : ZMod (L 0)) (sliceSteps L 0))
          r (F a) (c + β₀')).prod)
  rw [pullbackLinkField_sliceIsometry_cubicBackground L 0] at hpb
  rw [hpb]
  have hβ0 : pullbackConfig (sliceIsometry L 0) r 1 β₀ = β₀' :=
    eq_of_fieldStrength_eq_of_linkField_eq hr.ne'
      (by rw [fieldStrength_pullbackConfig, hβ₀F, map_zero, hβ₀'F])
      (by rw [linkField_pullbackConfig, hβ₀, pullbackLinkField_sliceIsometry_cubicBackground L 0,
        hβ₀'])
  refine congrArg _ (funext fun c ↦ ?_)
  rw [map_smul, map_list_prod, List.map_ofFn, sum_slicePullback_mul_fieldStrength_pullbackConfig]
  refine congrArg (_ • ·) (congrArg List.prod (List.ofFn_inj.2 (funext fun a ↦ ?_)))
  rw [Function.comp_apply, ← hβ0, ← map_add, map_isometrySubst_one_quotRead_pullbackConfig
    (sliceIsometry L 0) (sliceIsometry_toFun_timeHom L) (sliceDirs_zero_eq_refl n) rfl hr.ne'
    (hF a)]

end Slab

end AbelianGauge
