/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.FoldDominationIsometry
public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.CoordinateReflection
public import Mathlib.Algebra.GroupWithZero.Subgroup

/-!
# The lattice isometries of the tori `ℤᵈ ⧸ Γ` and the coordinate face reflections

YM4/LP Lemma `lp:lem-fold-domination` (`YM4/LP/YM4_LP.tex` L982–990, proof L993–1110, upstream
`58f1e2e`) at a coordinate mirror works on tori split along `e_μ` (`Γ_{M,J}`, L1011–1013; at
`J = Mh` the cubic tori `2Mh ℤᵈ`), whose face reflections reverse the `μ`-links. They are not new
objects: an affine signed permutation of `ℤᵈ` whose linear part preserves `Γ` acts on `ℤᵈ ⧸ Γ` and
on its gauge fields exactly as `latticeIsometry` acts on `ℤᵈ`.

* `periodStabilizer Γ`: the lattice isometries whose linear part stabilises `Γ` (the pointwise
  stabilizer, pulled back along the linear part); `g.right Γ ⊆ Γ` suffices, the signed
  permutations being a finite group (`mem_periodStabilizer_of_forall_smul_mem`); it contains the
  translations (`inl_mem_periodStabilizer`).
* Its action `g [x] = [g x]` on `ℤᵈ ⧸ Γ`, and `quotientIsometry Γ G`, the group homomorphism into
  the transformations of the torus gauge fields (`cubicalTransformation`, as `latticeIsometry`); the
  translations by periods act trivially (`quotientIsometry_inl_of_mem`).
* `toFun_latticeIsometry_linkQuotientPullback`: **`g Ũ = (g U)~` for every `g`**, from the
  naturality of the cubical transformations in the sites (`toFun_cubicalTransformation_comp_site`).
  r10's `toFun_mirrorReflection_linkQuotientPullback` is its diagonal case, and `diagLinkRefl` is
  the torus isometry of the diagonal mirror
  (`toFun_quotientIsometry_mirrorReflection_single_sub_single`).
* **The coordinate faces.** On a torus split along `e_μ` (`γ_μ e_μ ∈ Γ` for every period; every
  rectangular torus, `forall_smul_single_mem_piPeriods`) the reflection in `2 x_μ = m` is
  `faceReflection μ hsplit m`, through sites for even `m`, through bonds for odd `m`. It reverses
  the `μ`-links (`toFun_quotientIsometry_faceReflection`; witnesses
  `toFun_quotientIsometry_faceReflection_two_mul`, a site face fixing its sites, and
  `toFun_quotientIsometry_faceReflection_two_mul_add_one`, a bond face reversing its crossing link
  in place). Two faces compose to the translation by the difference of their heights
  (`faceReflection_mul_faceReflection`), so faces `P` apart carry the same reflection when
  `P e_μ ∈ Γ` (`quotientIsometry_faceReflection_add`).
* `mirrorCoord n m hΓ`: the integer mirror functional `(2/|n|²) n·x − m` modulo `2P`, for every
  mirror normal (`diagCoord` is the diagonal case, `diagCoord_eq_mirrorCoord`), negated by the
  reflection (`mirrorCoord_smul`), whose fixed points are the two planes `0`, `P`
  (`smul_eq_self_iff_mirrorCoord`); the closed halves `mirrorPosHalf` cover the torus and meet in
  them (`mem_mirrorPosHalf_or_smul_mem`, `mem_mirrorPosHalf_and_smul_mem_iff`), and a bond of the
  closed positive half of `mirror n m` of height at most `P` lies in `mirrorPosLinks`
  (`mk_mem_mirrorPosLinks`). Witnesses for the cubic tori: `smul_single_mem_piPeriods`,
  `dvd_apply_of_mem_piPeriods`.

The reflection positivity of the Wilson law of the cubic tori at the coordinate faces is
`isReflectionPositive_wilsonMeasure_faceReflection` (`FaceReflectionLaw`). NOT done here (owed,
Divergences GIBBS-PERIODIC-LP, the coordinate torus half (iii)–(iv)): the slab chessboard at the
coordinate faces, and the limits.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure AffineSignedPerm Matrix
open scoped Pointwise

namespace LatticeGauge

/-! ### Cubical transformations are natural in the sites -/

section Naturality

variable {ι X Y G : Type*} [AddCommGroup X] [AddCommGroup Y] [Group G] [MeasurableSpace G]
  [MeasurableInv G]

/-- **Cubical transformations are natural in the sites**: an additive map `π : X → Y` carrying the
unit steps `e` to the unit steps `e'` and intertwining `φ⁻¹` with `φ'⁻¹` intertwines the two
actions on gauge fields pulled back along `π`, `U ↦ U(π ·)`. -/
theorem toFun_cubicalTransformation_comp_site {e : ι → X} {e' : ι → Y} (π : X →+ Y)
    (he : ∀ i, π (e i) = e' i) {φ : X ≃ X} {φ' : Y ≃ Y}
    (hφ : ∀ x, π (φ.symm x) = φ'.symm (π x)) (σ : Equiv.Perm ι) (s : ι → ℤˣ)
    (U : LatticeLink Y ι → G) :
    (cubicalTransformation (G := G) e φ σ s).toFun (fun l ↦ U ⟨π l.site, l.dir⟩) =
      fun l ↦ (cubicalTransformation (G := G) e' φ' σ s).toFun U ⟨π l.site, l.dir⟩ := by
  funext ⟨x, μ⟩
  by_cases h : s (σ.symm μ) = 1
  · simp [Transformation.toFun, cubicalTransformation, linkMap, h, hφ]
  · simp [Transformation.toFun, cubicalTransformation, linkMap, h, hφ, he]

end Naturality

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)}

/-! ### The lattice isometries preserving the periods -/

section Stabilizer

variable (Γ) in
/-- **The lattice isometries of `ℤᵈ` acting on the torus `ℤᵈ ⧸ Γ`**: the affine signed
permutations whose linear part preserves `Γ` (the pointwise stabilizer of `Γ` in the signed
permutations, pulled back along the linear part). -/
def periodStabilizer : Subgroup (AffineSignedPerm (Fin d)) :=
  (MulAction.stabilizer (SignedPerm (Fin d)) Γ).comap SemidirectProduct.rightHom

theorem mem_periodStabilizer {g : AffineSignedPerm (Fin d)} :
    g ∈ periodStabilizer Γ ↔ g.right • Γ = Γ := by
  rw [periodStabilizer, Subgroup.mem_comap, MulAction.mem_stabilizer_iff]
  rfl

theorem smul_mem_of_mem_periodStabilizer {g : AffineSignedPerm (Fin d)}
    (hg : g ∈ periodStabilizer Γ) {γ : Fin d → ℤ} (hγ : γ ∈ Γ) : g.right • γ ∈ Γ := by
  have h := AddSubgroup.smul_mem_pointwise_smul γ g.right Γ hγ
  rwa [mem_periodStabilizer.1 hg] at h

/-- **An isometry whose linear part maps `Γ` into itself preserves `Γ`**: the signed permutations
form a finite group, so the inverse of the linear part is one of its powers. -/
theorem mem_periodStabilizer_of_forall_smul_mem {g : AffineSignedPerm (Fin d)}
    (h : ∀ γ ∈ Γ, g.right • γ ∈ Γ) : g ∈ periodStabilizer Γ := by
  let S : Submonoid (SignedPerm (Fin d)) :=
    { carrier := {r | ∀ γ ∈ Γ, r • γ ∈ Γ}
      mul_mem' := fun {a b} ha hb γ hγ ↦ by rw [mul_smul]; exact ha _ (hb γ hγ)
      one_mem' := fun γ hγ ↦ by rwa [one_smul] }
  have hinv : g.right⁻¹ ∈ S :=
    Submonoid.powers_le.2 (show g.right ∈ S from h)
      (mem_powers_iff_mem_zpowers.2 (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)))
  refine mem_periodStabilizer.2 (le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_)
  · obtain ⟨γ, hγ, rfl⟩ := (AddSubgroup.mem_smul_pointwise_iff_exists x g.right Γ).1 hx
    exact h γ hγ
  · rw [AddSubgroup.mem_pointwise_smul_iff_inv_smul_mem]
    exact hinv x hx

/-- **The translations act on every torus.** -/
theorem inl_mem_periodStabilizer (v : Multiplicative (Fin d → ℤ)) :
    (SemidirectProduct.inl v : AffineSignedPerm (Fin d)) ∈ periodStabilizer Γ :=
  mem_periodStabilizer_of_forall_smul_mem fun γ hγ ↦ by simpa using hγ

/-- `g • x − g • y = g.right • (x − y)` on `ℤᵈ`, in the form of the quotient relation. -/
theorem neg_smul_add_smul (g : AffineSignedPerm (Fin d)) (x y : Fin d → ℤ) :
    -(g • x) + g • y = g.right • (-x + y) := by
  rw [smul_def, smul_def, smul_add, smul_neg]
  abel

/-- **The lattice isometries preserving `Γ` act on the torus** `ℤᵈ ⧸ Γ`: `g [x] = [g x]`. -/
instance : MulAction (periodStabilizer Γ) ((Fin d → ℤ) ⧸ Γ) where
  smul g q := Quotient.liftOn' q
    (fun x ↦ (((g : AffineSignedPerm (Fin d)) • x : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ))
    fun a b hab ↦ QuotientAddGroup.eq.2 (by
      rw [neg_smul_add_smul]
      exact smul_mem_of_mem_periodStabilizer g.2 (QuotientAddGroup.leftRel_apply.1 hab))
  one_smul q := by
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      change ((((1 : periodStabilizer Γ) : AffineSignedPerm (Fin d)) • y : Fin d → ℤ) :
        (Fin d → ℤ) ⧸ Γ) = y
      rw [Subgroup.coe_one, one_smul]
  mul_smul g h q := by
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      change ((((g * h : periodStabilizer Γ) : AffineSignedPerm (Fin d)) • y : Fin d → ℤ) :
        (Fin d → ℤ) ⧸ Γ) = (((g : AffineSignedPerm (Fin d)) • ((h : AffineSignedPerm (Fin d)) •
          y) : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)
      rw [Subgroup.coe_mul, mul_smul]

theorem periodStabilizer_smul_mk (g : periodStabilizer Γ) (x : Fin d → ℤ) :
    g • (x : (Fin d → ℤ) ⧸ Γ) =
      (((g : AffineSignedPerm (Fin d)) • x : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) :=
  rfl

/-- **The isometries of the torus are cubical**: `g` sends the step `e_i` of `ℤᵈ ⧸ Γ` to
`s_i e_{σ i}` (`AffineSignedPerm.smul_add_single` on the classes). -/
theorem periodStabilizer_smul_add_single (g : periodStabilizer Γ) (x : (Fin d → ℤ) ⧸ Γ)
    (i : Fin d) :
    g • (x + ((Pi.single i 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)) =
      g • x + (((g : AffineSignedPerm (Fin d)).right.left
        ((g : AffineSignedPerm (Fin d)).right.right i) : ℤˣ) : ℤ) •
        ((Pi.single ((g : AffineSignedPerm (Fin d)).right.right i) 1 : Fin d → ℤ) :
          (Fin d → ℤ) ⧸ Γ) := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [← QuotientAddGroup.mk_add, periodStabilizer_smul_mk, periodStabilizer_smul_mk,
      AffineSignedPerm.smul_add_single, QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul]

end Stabilizer

/-! ### The action on the gauge fields of the torus -/

section Isometry

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]

variable (Γ G) in
/-- **The lattice isometries preserving `Γ` act on the gauge fields of the torus `ℤᵈ ⧸ Γ`**, as
`latticeIsometry` on `ℤᵈ`: `g` moves the links by its cubical bijection of the sites and inverts
the transports on the links it reverses; `g ↦ ·` is a group homomorphism
(`cubicalTransformation_mul`). -/
def quotientIsometry :
    periodStabilizer Γ →* Transformation (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) G where
  toFun g := cubicalTransformation (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)))
    (MulAction.toPerm g) (g : AffineSignedPerm (Fin d)).right.right
      fun i ↦ (g : AffineSignedPerm (Fin d)).right.left
        ((g : AffineSignedPerm (Fin d)).right.right i)
  map_one' := by
    rw [show MulAction.toPerm (1 : periodStabilizer Γ) = Equiv.refl ((Fin d → ℤ) ⧸ Γ) from
      Equiv.ext fun x ↦ one_smul (periodStabilizer Γ) x]
    exact cubicalTransformation_one _
  map_mul' g h := by
    rw [cubicalTransformation_mul fun x i ↦ periodStabilizer_smul_add_single g x i]
    congr 1
    · exact Equiv.ext fun x ↦ mul_smul g h x
    · funext i
      simp [SignedPerm.mul_left_apply]

theorem quotientIsometry_apply (g : periodStabilizer Γ) :
    quotientIsometry Γ G g = cubicalTransformation (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)))
      (MulAction.toPerm g) (g : AffineSignedPerm (Fin d)).right.right
        fun i ↦ (g : AffineSignedPerm (Fin d)).right.left
          ((g : AffineSignedPerm (Fin d)).right.right i) :=
  rfl

/-- **The lattice isometries of `ℤᵈ` act on the periodic continuations as the torus isometries**:
`g Ũ = (g U)~` for every `g` preserving `Γ` (the translations, the mirror reflections of the
faces, …). -/
theorem toFun_latticeIsometry_linkQuotientPullback (g : periodStabilizer Γ)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    (latticeIsometry (R := ℤ) (G := G) (g : AffineSignedPerm (Fin d))).toFun
        (linkQuotientPullback Γ U) =
      linkQuotientPullback Γ ((quotientIsometry Γ G g).toFun U) :=
  toFun_cubicalTransformation_comp_site (QuotientAddGroup.mk' Γ) (fun _ ↦ rfl)
    (fun _ ↦ rfl) _ _ U

omit [Group G] [MeasurableSpace G] [MeasurableInv G] in
/-- The periodic continuation is injective: a torus field is read off its continuation. -/
theorem linkQuotientPullback_injective :
    Function.Injective (linkQuotientPullback (G := G) Γ) := fun U V h ↦ by
  funext ⟨x, μ⟩
  induction x using QuotientAddGroup.induction_on with
  | H y => exact congrFun h ⟨y, μ⟩

/-- **The translations by periods act trivially on the torus.** -/
theorem quotientIsometry_inl_of_mem {v : Fin d → ℤ} (hv : v ∈ Γ) :
    quotientIsometry Γ G ⟨SemidirectProduct.inl (Multiplicative.ofAdd v),
      inl_mem_periodStabilizer _⟩ = 1 := by
  have hφ : MulAction.toPerm (⟨SemidirectProduct.inl (Multiplicative.ofAdd v),
      inl_mem_periodStabilizer _⟩ : periodStabilizer Γ) = Equiv.refl ((Fin d → ℤ) ⧸ Γ) := by
    refine Equiv.ext fun x ↦ ?_
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      change ((SemidirectProduct.inl (Multiplicative.ofAdd v) • y : Fin d → ℤ) :
        (Fin d → ℤ) ⧸ Γ) = y
      rw [AffineSignedPerm.inl_smul, toAdd_ofAdd, QuotientAddGroup.eq]
      convert Γ.neg_mem hv using 1
      funext i
      simp
  rw [quotientIsometry_apply, hφ]
  exact cubicalTransformation_one _

end Isometry

/-! ### The coordinate face reflections -/

section Faces

variable {μ : Fin d}

/-- The linear part of a coordinate reflection negates the coordinate `μ`. -/
theorem mirrorReflection_single_right_smul (μ : Fin d) (m : ℤ) (x : Fin d → ℤ) :
    (mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m).right • x =
      x - (2 * x μ) • Pi.single μ 1 := by
  change SignedPerm.reflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) • x = _
  rw [SignedPerm.reflection_single, SignedPerm.inl_smul]
  funext i
  rcases eq_or_ne i μ with rfl | hi
  · simp [Units.smul_def]
    ring
  · simp [hi]

/-- **Two parallel coordinate reflections compose to a translation along the normal**: `R_a R_b`,
`R_c : x_μ ↦ c − x_μ`, is the translation by `(a − b) e_μ` (`mirrorReflection_single_one_mul_zero`
is the case `a = 1`, `b = 0`). -/
theorem mirrorReflection_single_mul_mirrorReflection_single (μ : Fin d) (a b : ℤ) :
    mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) a *
        mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) b =
      SemidirectProduct.inl (Multiplicative.ofAdd ((a - b) • Pi.single μ 1)) := by
  refine ext_smul (R := ℤ) fun x ↦ funext fun i ↦ ?_
  rw [mul_smul, mirrorReflection_single_smul_apply, mirrorReflection_single_smul_apply,
    AffineSignedPerm.inl_smul, toAdd_ofAdd]
  rcases eq_or_ne i μ with rfl | hi
  · simp
    ring
  · simp [hi]

/-- **A torus split along `e_μ` carries the reflections in its coordinate faces** `2 x_μ = m`:
if `γ_μ e_μ ∈ Γ` for every period `γ` (every rectangular torus,
`forall_smul_single_mem_piPeriods`), the reflections preserve `Γ`. -/
theorem mirrorReflection_single_mem_periodStabilizer
    (hsplit : ∀ γ ∈ Γ, γ μ • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ) (m : ℤ) :
    mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m ∈
      periodStabilizer Γ :=
  mem_periodStabilizer_of_forall_smul_mem fun γ hγ ↦ by
    rw [mirrorReflection_single_right_smul, mul_smul]
    exact Γ.sub_mem hγ (Γ.zsmul_mem (hsplit γ hγ) 2)

/-- **The rectangular tori are split along every coordinate axis.** -/
theorem forall_smul_single_mem_piPeriods (p : Fin d → ℤ) (μ : Fin d) :
    ∀ γ ∈ Potential.piPeriods p, γ μ • (Pi.single μ 1 : Fin d → ℤ) ∈ Potential.piPeriods p :=
  fun γ hγ ↦ Potential.mem_piPeriods.2 fun i ↦ by
    rcases eq_or_ne i μ with rfl | hi
    · simpa using Potential.mem_piPeriods.1 hγ i
    · simp [hi]

variable (μ) in
/-- **The reflection of a torus split along `e_μ` in its face `2 x_μ = m`**, as an isometry of
the torus: a site face for even `m`, a bond face for odd `m`. -/
def faceReflection (hsplit : ∀ γ ∈ Γ, γ μ • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ) (m : ℤ) :
    periodStabilizer Γ :=
  ⟨mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m,
    mirrorReflection_single_mem_periodStabilizer hsplit m⟩

variable {hsplit : ∀ γ ∈ Γ, γ μ • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ}

theorem coe_faceReflection (m : ℤ) :
    (faceReflection μ hsplit m : AffineSignedPerm (Fin d)) =
      mirrorReflection (Pi.single μ 1) (dotProduct_single_self_dvd_two μ) m :=
  rfl

/-- The face reflection on the sites: `x ↦ x + (m − 2 x_μ) e_μ`. -/
theorem faceReflection_smul_mk (m : ℤ) (y : Fin d → ℤ) :
    faceReflection μ hsplit m • (y : (Fin d → ℤ) ⧸ Γ) =
      ((y + (m - 2 * y μ) • Pi.single μ 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) := by
  rw [periodStabilizer_smul_mk, coe_faceReflection]
  congr 1
  funext i
  rw [mirrorReflection_single_smul_apply]
  rcases eq_or_ne i μ with rfl | hi
  · simp
    ring
  · simp [hi]

/-- **Two face reflections of the torus compose to the translation** by `(a − b) e_μ`. -/
theorem faceReflection_mul_faceReflection (a b : ℤ) :
    faceReflection μ hsplit a * faceReflection μ hsplit b =
      ⟨SemidirectProduct.inl (Multiplicative.ofAdd ((a - b) • Pi.single μ 1)),
        inl_mem_periodStabilizer _⟩ :=
  Subtype.ext (mirrorReflection_single_mul_mirrorReflection_single μ a b)

/-- The face reflections are involutions. -/
theorem faceReflection_mul_self (m : ℤ) :
    faceReflection μ hsplit m * faceReflection μ hsplit m = 1 :=
  Subtype.ext (mirrorReflection_mul_self _ m)

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]

/-- **The faces half a normal period apart carry the same reflection**: on a torus with
`P e_μ ∈ Γ`, the reflections of the gauge fields in the faces `2 x_μ = m` and `2 x_μ = m + P`
agree. -/
theorem quotientIsometry_faceReflection_add {P : ℤ} (hP : P • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ)
    (m : ℤ) :
    quotientIsometry Γ G (faceReflection μ hsplit (m + P)) =
      quotientIsometry Γ G (faceReflection μ hsplit m) := by
  have h : faceReflection μ hsplit (m + P) =
      ⟨SemidirectProduct.inl (Multiplicative.ofAdd (P • Pi.single μ 1)),
        inl_mem_periodStabilizer _⟩ * faceReflection μ hsplit m := by
    rw [← mul_one (faceReflection μ hsplit (m + P)),
      ← faceReflection_mul_self (hsplit := hsplit) m, ← mul_assoc,
      faceReflection_mul_faceReflection, add_sub_cancel_left]
  rw [h, map_mul, quotientIsometry_inl_of_mem hP, one_mul]

/-- **The face reflections reverse the `μ`-links**: the reflected field on `⟨x, ν⟩` is the field
on `⟨R x, ν⟩` for `ν ≠ μ`, and the inverse of the field on the reversed link `⟨R x − e_μ, μ⟩` for
`ν = μ`. -/
theorem toFun_quotientIsometry_faceReflection (m : ℤ)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) (l : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) :
    (quotientIsometry Γ G (faceReflection μ hsplit m)).toFun U l =
      if l.dir = μ then (U ⟨faceReflection μ hsplit m • l.site -
        ((Pi.single μ 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ), μ⟩)⁻¹
      else U ⟨faceReflection μ hsplit m • l.site, l.dir⟩ := by
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  have hr : (faceReflection μ hsplit m : AffineSignedPerm (Fin d)).right =
      SemidirectProduct.inl (Pi.mulSingle μ (-1)) :=
    SignedPerm.reflection_single μ (dotProduct_single_self_dvd_two μ)
  have hinv : (faceReflection μ hsplit m)⁻¹ = faceReflection μ hsplit m :=
    inv_eq_of_mul_eq_one_right (faceReflection_mul_self m)
  have hsites : (quotientIsometry Γ G (faceReflection μ hsplit m)).sites.symm =
      (quotientIsometry Γ G (faceReflection μ hsplit m)).sites := by
    have h := congrArg Transformation.sites
      (map_inv (quotientIsometry Γ G) (faceReflection μ hsplit m))
    rw [hinv] at h
    exact h.symm
  change (quotientIsometry Γ G _).spin l (U ((quotientIsometry Γ G _).sites.symm l)) = _
  rw [hsites]
  obtain ⟨x, ν⟩ := l
  rw [quotientIsometry_apply]
  by_cases hν : ν = μ
  · subst hν
    simp [cubicalTransformation, linkMap_apply, edgeLink, hr, h1]
  · simp [cubicalTransformation, linkMap_apply, edgeLink, hr, hν, Pi.mulSingle_apply]

/-- **Witness, site face**: the reflection in `x_μ = k` fixes the sites of the face and maps the
`μ`-link leaving a site of the face onto the `μ`-link arriving there, reversed. -/
theorem toFun_quotientIsometry_faceReflection_two_mul {k : ℤ} {y : Fin d → ℤ} (hy : y μ = k)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    faceReflection μ hsplit (2 * k) • (y : (Fin d → ℤ) ⧸ Γ) = y ∧
      (quotientIsometry Γ G (faceReflection μ hsplit (2 * k))).toFun U ⟨y, μ⟩ =
        (U ⟨((y - Pi.single μ 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ), μ⟩)⁻¹ := by
  have hfix : faceReflection μ hsplit (2 * k) • (y : (Fin d → ℤ) ⧸ Γ) = y := by
    rw [faceReflection_smul_mk, hy, sub_self, zero_smul, add_zero]
  refine ⟨hfix, ?_⟩
  rw [toFun_quotientIsometry_faceReflection, ite_eq_left rfl, hfix, QuotientAddGroup.mk_sub]

/-- **Witness, bond face**: the reflection in `2 x_μ = 2k + 1` reverses the `μ`-link crossing it
in place. -/
theorem toFun_quotientIsometry_faceReflection_two_mul_add_one {k : ℤ} {y : Fin d → ℤ}
    (hy : y μ = k) (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    (quotientIsometry Γ G (faceReflection μ hsplit (2 * k + 1))).toFun U ⟨y, μ⟩ =
      (U ⟨(y : (Fin d → ℤ) ⧸ Γ), μ⟩)⁻¹ := by
  rw [toFun_quotientIsometry_faceReflection, ite_eq_left rfl, faceReflection_smul_mk, hy,
    ← QuotientAddGroup.mk_sub, show (2 * k + 1 - 2 * k : ℤ) = 1 by ring, one_smul,
    add_sub_cancel_right]

end Faces

/-! ### The mirror coordinate of a torus and its closed halves -/

section Halves

variable {n : Fin d → ℤ} {m : ℤ} {P : ℕ}

/-- The mirror functional `(2 / |n|²) n·y − m` at a lattice point `y` is an integer. -/
theorem mirrorFunctional_intCast (n : Fin d → ℤ) (m : ℤ) (y : Fin d → ℤ) :
    mirrorFunctional n m (fun i ↦ (y i : ℝ)) = ((2 / (n ⬝ᵥ n) * (n ⬝ᵥ y) - m : ℤ) : ℝ) := by
  rw [mirrorFunctional, intCast_dotProduct_intCast]
  push_cast
  ring

/-- The reflection in `mirror n m` on the lattice: `y ↦ y − ((2 / |n|²) n·y − m) n`. -/
theorem mirrorReflection_smul_intCast (hn : n ⬝ᵥ n ∣ 2) (m : ℤ) (y : Fin d → ℤ) :
    mirrorReflection n hn m • y = y - (2 / (n ⬝ᵥ n) * (n ⬝ᵥ y) - m) • n := by
  rw [mirrorReflection_smul (R := ℤ)]
  simp

/-- **The reflection negates the integer mirror functional.** -/
theorem two_div_mul_dotProduct_mirrorReflection_smul (hn : n ⬝ᵥ n ∣ 2) (m : ℤ)
    (y : Fin d → ℤ) :
    2 / (n ⬝ᵥ n) * (n ⬝ᵥ (mirrorReflection n hn m • y)) - m =
      -(2 / (n ⬝ᵥ n) * (n ⬝ᵥ y) - m) := by
  have hc : 2 / (n ⬝ᵥ n) * (n ⬝ᵥ n) = 2 := Int.ediv_mul_cancel hn
  rw [mirrorReflection_smul_intCast, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linear_combination (m - 2 / (n ⬝ᵥ n) * (n ⬝ᵥ y)) * hc

variable (n m) in
/-- **The mirror coordinate of the torus** `ℤᵈ ⧸ Γ`: the integer mirror functional
`(2 / |n|²) n·x − m` of `AffineSignedPerm.mirrorFunctional` modulo `2P`, defined when `2P` divides
`(2 / |n|²) n·γ` for every period `γ`. For `n = e_μ` it is `2 x_μ − m` (`mirrorCoord_single_mk`);
for `n = e_τ − e_σ` it is `diagCoord` (`diagCoord_eq_mirrorCoord`). -/
def mirrorCoord (hΓ : ∀ γ ∈ Γ, (2 * P : ℤ) ∣ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ γ))
    (x : (Fin d → ℤ) ⧸ Γ) : ZMod (2 * P) :=
  QuotientAddGroup.lift Γ ((Int.castAddHom (ZMod (2 * P))).comp
    (AddMonoidHom.mk' (fun y : Fin d → ℤ ↦ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ y))
      fun y z ↦ by rw [dotProduct_add, mul_add])) (fun γ hγ ↦ by
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply,
      Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hΓ γ hγ) x - m

variable (n m) in
/-- **The closed positive half of the torus**: `mirrorCoord ∈ {0, …, P}`, bounded by the two
planes fixed by the reflection (`smul_eq_self_iff_mirrorCoord`). -/
def mirrorPosHalf (hΓ : ∀ γ ∈ Γ, (2 * P : ℤ) ∣ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ γ)) :
    Set ((Fin d → ℤ) ⧸ Γ) :=
  {x | (mirrorCoord n m hΓ x).val ≤ P}

variable (n m) in
/-- The links `⟨x, μ⟩ : x → x + e_μ` of the closed positive half: both ends in `mirrorPosHalf`. -/
def mirrorPosLinks (hΓ : ∀ γ ∈ Γ, (2 * P : ℤ) ∣ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ γ)) :
    Set (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) :=
  {l | l.site ∈ mirrorPosHalf n m hΓ ∧
    l.site + ((Pi.single l.dir 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) ∈ mirrorPosHalf n m hΓ}

variable {hΓ : ∀ γ ∈ Γ, (2 * P : ℤ) ∣ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ γ)}

theorem mirrorCoord_mk (y : Fin d → ℤ) :
    mirrorCoord n m hΓ (y : (Fin d → ℤ) ⧸ Γ) =
      ((2 / (n ⬝ᵥ n) * (n ⬝ᵥ y) - m : ℤ) : ZMod (2 * P)) := by
  simp [mirrorCoord]

/-- **The reflection negates the mirror coordinate.** -/
theorem mirrorCoord_smul (hn : n ⬝ᵥ n ∣ 2) (h : mirrorReflection n hn m ∈ periodStabilizer Γ)
    (x : (Fin d → ℤ) ⧸ Γ) :
    mirrorCoord n m hΓ ((⟨mirrorReflection n hn m, h⟩ : periodStabilizer Γ) • x) =
      -mirrorCoord n m hΓ x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [periodStabilizer_smul_mk, mirrorCoord_mk, mirrorCoord_mk]
    change (((2 / (n ⬝ᵥ n) * (n ⬝ᵥ (mirrorReflection n hn m • y)) - m : ℤ)) : ZMod (2 * P)) = _
    rw [two_div_mul_dotProduct_mirrorReflection_smul, Int.cast_neg]

/-- **The reflection fixes exactly the two planes** `mirrorCoord = 0` and `mirrorCoord = P` of a
torus with `P n ∈ Γ`. -/
theorem smul_eq_self_iff_mirrorCoord [NeZero P] (hn : n ⬝ᵥ n ∣ 2)
    (h : mirrorReflection n hn m ∈ periodStabilizer Γ) (hmem : (P : ℤ) • n ∈ Γ)
    {x : (Fin d → ℤ) ⧸ Γ} :
    (⟨mirrorReflection n hn m, h⟩ : periodStabilizer Γ) • x = x ↔
      mirrorCoord n m hΓ x = 0 ∨ mirrorCoord n m hΓ x = P := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← ZMod.neg_eq_self_iff_of_two_mul, ← mirrorCoord_smul hn h, hx]
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [mirrorCoord_mk] at hx
    have hc : (P : ℤ) ∣ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ y) - m := by
      have h2 : (P : ℤ) ∣ ((2 * P : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
      rcases hx with hx | hx
      · exact h2.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hx)
      · rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub] at hx
        simpa using dvd_sub (dvd_refl (P : ℤ)) (h2.trans hx)
    obtain ⟨j, hj⟩ := hc
    rw [periodStabilizer_smul_mk, QuotientAddGroup.eq]
    change -(mirrorReflection n hn m • y) + y ∈ Γ
    rw [mirrorReflection_smul_intCast, hj, neg_sub, sub_add_cancel, mul_comm, mul_smul]
    exact Γ.zsmul_mem hmem j

theorem smul_mem_mirrorPosHalf_iff (hn : n ⬝ᵥ n ∣ 2)
    (h : mirrorReflection n hn m ∈ periodStabilizer Γ) {x : (Fin d → ℤ) ⧸ Γ} :
    (⟨mirrorReflection n hn m, h⟩ : periodStabilizer Γ) • x ∈ mirrorPosHalf n m hΓ ↔
      (-mirrorCoord n m hΓ x).val ≤ P := by
  simp only [mirrorPosHalf, Set.mem_ofPred_eq, mirrorCoord_smul hn h]

/-- **The closed halves cover the torus.** -/
theorem mem_mirrorPosHalf_or_smul_mem [NeZero P] (hn : n ⬝ᵥ n ∣ 2)
    (h : mirrorReflection n hn m ∈ periodStabilizer Γ) (x : (Fin d → ℤ) ⧸ Γ) :
    x ∈ mirrorPosHalf n m hΓ ∨
      (⟨mirrorReflection n hn m, h⟩ : periodStabilizer Γ) • x ∈ mirrorPosHalf n m hΓ := by
  rw [smul_mem_mirrorPosHalf_iff hn h]
  exact ZMod.val_le_or_val_neg_le _

/-- **The closed halves meet in the two fixed planes.** -/
theorem mem_mirrorPosHalf_and_smul_mem_iff [NeZero P] (hn : n ⬝ᵥ n ∣ 2)
    (h : mirrorReflection n hn m ∈ periodStabilizer Γ) (hmem : (P : ℤ) • n ∈ Γ)
    {x : (Fin d → ℤ) ⧸ Γ} :
    x ∈ mirrorPosHalf n m hΓ ∧
        (⟨mirrorReflection n hn m, h⟩ : periodStabilizer Γ) • x ∈ mirrorPosHalf n m hΓ ↔
      (⟨mirrorReflection n hn m, h⟩ : periodStabilizer Γ) • x = x := by
  rw [smul_mem_mirrorPosHalf_iff hn h, smul_eq_self_iff_mirrorCoord hn h hmem]
  exact ZMod.val_le_and_val_neg_le_iff _

/-- **A bond of the closed positive half of `mirror n m` in `ℤᵈ` lies in the closed positive half
of the torus**, once the mirror functional at its ends is at most `P`. -/
theorem mk_mem_mirrorPosLinks [NeZero P] {l : LatticeLink (Fin d → ℤ) (Fin d)}
    (hl : l ∈ mirrorHalfLinks n m)
    (hle : ∀ y ∈ ({l.site, l.site + Pi.single l.dir 1} : Set (Fin d → ℤ)),
      2 / (n ⬝ᵥ n) * (n ⬝ᵥ y) - m ≤ P) :
    (⟨(l.site : (Fin d → ℤ) ⧸ Γ), l.dir⟩ : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) ∈
      mirrorPosLinks n m hΓ := by
  have key : ∀ y : Fin d → ℤ, 0 ≤ mirrorFunctional n m (fun i ↦ (y i : ℝ)) →
      2 / (n ⬝ᵥ n) * (n ⬝ᵥ y) - m ≤ P → ((y : (Fin d → ℤ) ⧸ Γ)) ∈ mirrorPosHalf n m hΓ := by
    intro y h0 h1
    have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
    rw [mirrorFunctional_intCast, Int.cast_nonneg_iff] at h0
    change (mirrorCoord n m hΓ y).val ≤ P
    rw [mirrorCoord_mk]
    generalize 2 / (n ⬝ᵥ n) * (n ⬝ᵥ y) - m = c at h0 h1 ⊢
    have hval := ZMod.val_intCast (n := 2 * P) c
    rw [Int.emod_eq_of_lt h0 (by push_cast; omega)] at hval
    omega
  obtain ⟨h0, h1⟩ := hl
  refine ⟨key _ h0 (hle _ (Set.mem_insert _ _)), ?_⟩
  rw [← QuotientAddGroup.mk_add]
  exact key _ h1 (hle _ (Set.mem_insert_of_mem _ rfl))

/-! #### The coordinate normals -/

/-- The integer mirror functional of the coordinate mirror `2 x_μ = m` is `2 y_μ − m`. -/
theorem two_div_mul_single_dotProduct (μ : Fin d) (y : Fin d → ℤ) :
    2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) * (Pi.single μ 1 ⬝ᵥ y) = 2 * y μ := by
  rw [dotProduct_single_one_self, single_dotProduct, one_mul, Int.ediv_one]

/-- **The mirror coordinate of the coordinate faces is defined on a torus** whose periods have
`μ`-coordinates divisible by `P`. -/
theorem dvd_two_div_mul_single_dotProduct {μ : Fin d} (hP : ∀ γ ∈ Γ, (P : ℤ) ∣ γ μ) :
    ∀ γ ∈ Γ, (2 * P : ℤ) ∣
      2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) * (Pi.single μ 1 ⬝ᵥ γ) := fun γ hγ ↦ by
  rw [two_div_mul_single_dotProduct]
  exact mul_dvd_mul_left 2 (hP γ hγ)

/-- The mirror coordinate of the face `2 x_μ = m` is `2 x_μ − m`. -/
theorem mirrorCoord_single_mk {μ : Fin d}
    {hΓ' : ∀ γ ∈ Γ, (2 * P : ℤ) ∣
      2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) * (Pi.single μ 1 ⬝ᵥ γ)}
    (y : Fin d → ℤ) :
    mirrorCoord (Pi.single μ 1) m hΓ' (y : (Fin d → ℤ) ⧸ Γ) =
      ((2 * y μ - m : ℤ) : ZMod (2 * P)) := by
  rw [mirrorCoord_mk, two_div_mul_single_dotProduct]

/-- **Witness**: the cubic torus `Pℤᵈ` has the coordinate period `P e_μ`. -/
theorem smul_single_mem_piPeriods (P : ℤ) (μ : Fin d) :
    P • (Pi.single μ 1 : Fin d → ℤ) ∈ Potential.piPeriods fun _ : Fin d ↦ P :=
  Potential.mem_piPeriods.2 fun i ↦ by
    rcases eq_or_ne i μ with rfl | hi
    · simp
    · simp [hi]

/-- **Witness**: the periods of the cubic torus `Pℤᵈ` have coordinates divisible by `P`. -/
theorem dvd_apply_of_mem_piPeriods {P : ℤ} {γ : Fin d → ℤ}
    (hγ : γ ∈ Potential.piPeriods fun _ : Fin d ↦ P) (μ : Fin d) : P ∣ γ μ := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (Potential.mem_piPeriods.1 hγ μ)
  exact ⟨k, by rw [← hk, smul_eq_mul, mul_comm]⟩

/-! #### The diagonal normals: `AdaptedTorus` as an instance -/

/-- **`diagCoord` is the mirror coordinate of the diagonal normal** `e_τ − e_σ`. -/
theorem diagCoord_eq_mirrorCoord {τ σ : Fin d} (hτσ : τ ≠ σ) (k : ℤ)
    {hdvd : ∀ γ ∈ Γ, (2 * P : ℤ) ∣ γ τ - γ σ}
    {hΓ' : ∀ γ ∈ Γ, (2 * P : ℤ) ∣ 2 / ((Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ⬝ᵥ
      (Pi.single τ 1 - Pi.single σ 1)) * ((Pi.single τ 1 - Pi.single σ 1) ⬝ᵥ γ)}
    (x : (Fin d → ℤ) ⧸ Γ) :
    diagCoord τ σ k hdvd x = mirrorCoord (Pi.single τ 1 - Pi.single σ 1) k hΓ' x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [diagCoord_mk, mirrorCoord_mk, dotProduct_single_sub_single_self hτσ, sub_dotProduct,
      single_dotProduct, single_dotProduct]
    norm_num

/-- The diagonal reflections preserve every lattice stable under the transposition. -/
theorem mirrorReflection_single_sub_single_mem_periodStabilizer {τ σ : Fin d} (hτσ : τ ≠ σ)
    (hn : (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ⬝ᵥ (Pi.single τ 1 - Pi.single σ 1) ∣ 2)
    (k : ℤ) (hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ) :
    mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k ∈ periodStabilizer Γ :=
  mem_periodStabilizer_of_forall_smul_mem fun γ hγ ↦ by
    have h := mirrorReflection_single_sub_single_smul hτσ hn k γ
    rw [smul_def] at h
    have ht : (fun i ↦ (Int.cast (translationPart
        (mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k) i) : ℤ)) =
        k • (Pi.single τ 1 - Pi.single σ 1) := by
      funext i
      simp [translationPart, mirrorReflection]
    rw [ht, add_comm (γ ∘ Equiv.swap τ σ)] at h
    rw [add_left_cancel h]
    exact hswap γ hγ

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]

/-- **`diagLinkRefl` is the torus isometry of the diagonal mirror**: the reflection in
`x_τ − x_σ = k` acts on the gauge fields of the torus as `U ↦ U ∘ diagLinkRefl`. -/
theorem toFun_quotientIsometry_mirrorReflection_single_sub_single {τ σ : Fin d} (hτσ : τ ≠ σ)
    (hn : (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ⬝ᵥ (Pi.single τ 1 - Pi.single σ 1) ∣ 2)
    (k : ℤ) {hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ}
    (h : mirrorReflection (Pi.single τ 1 - Pi.single σ 1) hn k ∈ periodStabilizer Γ)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    (quotientIsometry Γ G ⟨_, h⟩).toFun U = U ∘ diagLinkRefl τ σ k hswap :=
  linkQuotientPullback_injective ((toFun_latticeIsometry_linkQuotientPullback ⟨_, h⟩ U).symm.trans
    (toFun_mirrorReflection_linkQuotientPullback hτσ hn k U))

end Halves

end LatticeGauge
