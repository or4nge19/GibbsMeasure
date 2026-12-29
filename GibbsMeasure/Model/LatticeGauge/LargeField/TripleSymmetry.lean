/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AnalyticCore
public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundSystem

/-!
# The gauge action and the conjugation of triples; analyticity on the slices of a core

YM3_main.tex (upstream `5d883a6`) L37132–37136: for a triple `P = (U, A′, 𝐉)` and a real gauge
transformation `u` on the endpoints of its bonds,
`P^u = (U^u, Ad(u) A′, Ad(u) 𝐉)` and `P^𝔠 = (U, A′^*, 𝐉^*)`, adjoints bondwise. Definition
II-16-13 (L37263–37277): for fixed real `U` the slice of a core `S` is
`𝒪_U = {(A′, 𝐉) | (U, A′, 𝐉) ∈ S}`; a function on the core is analytic if near each point of every
slice it is the restriction of a holomorphic function on an open neighbourhood in the vector space
of the two forms; it is gauge invariant if `E(P^u) = E(P)` whenever both triples lie in the core,
and conjugation real if `E(P^𝔠) = conj E(P)` whenever both lie there.

* `tripleGaugeTransform e u P`: `P^u`, the real configuration gauge transformed
  (`gaugeTransform`), the forms conjugated by `u` at the base site of each bond (`tracelessConj`;
  the convention of `pairGaugeTransform`, which makes `𝐩(P^u)` the gauge transform of `𝐩(P)`,
  `triplePair_tripleGaugeTransform`).
* `tripleConj P`: `P^𝔠` (`star_mem_tracelessSubmodule`).
* `IsSliceAnalyticOn F S`: analyticity on the slices (II-16-13), the forms normed by the `L²`
  operator norm (any norm: the forms are finite dimensional). Witness:
  `isSliceAnalyticOn_const`.
* `tripleGaugeTransform_mem_simpleDomain`: **the simple domains are stable under unitary gauge
  transforms** (in the proof of Proposition II-56-86, L42934–42939: "all curvature, current and
  covariant difference bounds defining `𝒬_j(X; 3r, r, b₀)` are unchanged by unitary conjugation.
  A cube gauge `w` for the original real factor is replaced by `wu⁻¹`, with the same potential and
  bounds, for its transform by `u`. Thus the transformed triple still lies in this simple domain"),
  at every radius and region.

The definitions `tripleGaugeTransform`, `tripleConj`, `IsSliceAnalyticOn` and the witness are
ported from the lgt staging `EuclideanQFT/ToGibbsMeasure/Model/LatticeGauge/LargeField/
TripleSymmetry.lean` (SPEC-YM3) at the same names; the staged copy retires at the batch that lands
this file.

Not here: the second half of the source's argument, "(I-93-100) puts it in the same core" — the
core inclusion `𝒬_j(X; α₀, α₁, c₀) ⊂ 𝒰°_j(X; b₀, b₁, c₀)` (I-93-100, L40022–40026), a conclusion of
the core estimate I-93-98 (the tower quantities exist and satisfy (I-93-99)) — and the gauge
invariance of the step output on the core (Proposition II-147-20, L43803; its first ingredient,
the covariance of the bare configuration, is `bareField_tripleGaugeTransform` in `StepGauge`); owed,
lgt Divergences YM3-STEP-PROGRAMME.
-/

@[expose] public section

noncomputable section

open Complex Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- The native inverse of a special unitary matrix is its adjoint. -/
theorem ring_inverse_coe_specialUnitary (u : Matrix.specialUnitaryGroup n ℂ) :
    Ring.inverse (u : Matrix n n ℂ) = star (u : Matrix n n ℂ) := by
  have h := Ring.inverse_unit (Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary u))
  simpa using h

/-- `‖v a v⋆‖ = ‖a‖` for a unitary `v`. -/
theorem norm_unitary_mul_mul_star (v : unitary (Matrix n n ℂ)) (a : Matrix n n ℂ) :
    ‖(v : Matrix n n ℂ) * a * star (v : Matrix n n ℂ)‖ = ‖a‖ := by
  have h := CStarRing.norm_mul_coe_unitary ((v : Matrix n n ℂ) * a) (star v)
  rw [Unitary.coe_star] at h
  rw [h, CStarRing.norm_coe_unitary_mul]

/-- `‖v a v⋆‖ = ‖a‖` for a special unitary `v`. -/
theorem norm_specialUnitary_mul_mul_star (v : Matrix.specialUnitaryGroup n ℂ) (a : Matrix n n ℂ) :
    ‖(v : Matrix n n ℂ) * a * star (v : Matrix n n ℂ)‖ = ‖a‖ :=
  norm_unitary_mul_mul_star (Matrix.specialUnitaryGroup.toUnitary v) a

/-- The unit of a special unitary matrix reads the matrix. -/
theorem val_toUnits_toUnitary (v : Matrix.specialUnitaryGroup n ℂ) :
    ((Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary v) : (Matrix n n ℂ)ˣ) :
      Matrix n n ℂ) = v :=
  rfl

/-- The inverse unit of a special unitary matrix reads its adjoint. -/
theorem val_inv_toUnits_toUnitary (v : Matrix.specialUnitaryGroup n ℂ) :
    (((Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary v))⁻¹ : (Matrix n n ℂ)ˣ) :
      Matrix n n ℂ) = star (v : Matrix n n ℂ) :=
  rfl

/-- **The gauge action on triples** (YM3_main L37132–37135): `P^u = (U^u, Ad(u) A′, Ad(u) 𝐉)` for
a real gauge transformation `u`, `U^u(b) = u(x) U(b) u(y)⁻¹` on the bond `b` from `x` to `y`, and
`Ad(u) A′(b) = u(x) A′(b) u(x)⁻¹` (`tracelessConj`, the adjoint action on `𝔰𝔩(n, ℂ)`). -/
def tripleGaugeTransform {X : Type*} [Add X] (e : ι → X)
    (u : X → Matrix.specialUnitaryGroup n ℂ) (P : Triple ι n X) : Triple ι n X :=
  (gaugeTransform LatticeLink.site (LatticeLink.target e) u P.1,
    fun l ↦ tracelessConj n (u l.site : Matrix n n ℂ) (P.2.1 l),
    fun l ↦ tracelessConj n (u l.site : Matrix n n ℂ) (P.2.2 l))

/-- **The conjugate triple** (YM3_main L37136): `P^𝔠 = (U, A′^*, 𝐉^*)`, adjoints bondwise. -/
def tripleConj {X : Type*} (P : Triple ι n X) : Triple ι n X :=
  (P.1, fun l ↦ ⟨star (P.2.1 l : Matrix n n ℂ), star_mem_tracelessSubmodule (P.2.1 l).2⟩,
    fun l ↦ ⟨star (P.2.2 l : Matrix n n ℂ), star_mem_tracelessSubmodule (P.2.2 l).2⟩)

/-- **Analyticity on the slices of a set of triples** (YM3_main Definition II-16-13, L37263–37272):
near each point `(A′, 𝐉)` of every slice `{(A′, 𝐉) | (U, A′, 𝐉) ∈ S}`, `F` is the restriction of a
function holomorphic on an open neighbourhood in the space of the two forms. -/
def IsSliceAnalyticOn {X : Type*} [Fintype (LatticeLink X ι)] (F : Triple ι n X → ℂ)
    (S : Set (Triple ι n X)) : Prop :=
  ∀ P ∈ S, ∃ W : Set (Form ι n X × Form ι n X), IsOpen W ∧ P.2 ∈ W ∧
    ∃ G : Form ι n X × Form ι n X → ℂ, AnalyticOnNhd ℂ G W ∧
      ∀ q ∈ W, (P.1, q) ∈ S → G q = F (P.1, q)

/-- Witness: a constant function is analytic on the slices of every set. -/
theorem isSliceAnalyticOn_const {X : Type*} [Fintype (LatticeLink X ι)] (c : ℂ)
    (S : Set (Triple ι n X)) : IsSliceAnalyticOn (fun _ ↦ c) S :=
  fun _ _ ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ ↦ c, fun _ _ ↦ analyticAt_const,
    fun _ _ _ ↦ rfl⟩

/-- The adjoint action of a special unitary matrix on a traceless form: `u X u⋆`. -/
theorem coe_tracelessConj_specialUnitary (u : Matrix.specialUnitaryGroup n ℂ)
    (Z : tracelessSubmodule n) :
    (tracelessConj n (u : Matrix n n ℂ) Z : Matrix n n ℂ) =
      (u : Matrix n n ℂ) * (Z : Matrix n n ℂ) * star (u : Matrix n n ℂ) := by
  rw [coe_tracelessConj_apply, ring_inverse_coe_specialUnitary, Matrix.mul_assoc]

/-- **The pair of a gauge-transformed triple is the gauge transform of its pair** (YM3 II-16-9,
L37126–37129, Definition II-16-13): `e^{iη Ad(u₋)A′} u₋ U u₊⁻¹ = u₋ e^{iηA′} U u₊⁻¹`
(`exp` intertwines the unitary conjugation) and the current `Ad(u₋) 𝐉`. -/
theorem triplePair_tripleGaugeTransform {X : Type*} [AddCommGroup X] (e : ι → X) (η : ℝ)
    (u : X → Matrix.specialUnitaryGroup n ℂ) (P : Triple ι n X) :
    triplePair η (tripleGaugeTransform e u P) =
      pairGaugeTransform e (fun x ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (u x)))
        (triplePair η P) := by
  have hsu (x : X) : star (u x : Matrix n n ℂ) * (u x : Matrix n n ℂ) = 1 :=
    Unitary.star_mul_self_of_mem (u x).2.1
  refine Prod.ext (funext fun l ↦ Units.ext ?_) (funext fun l ↦ ?_)
  · let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
    have hexp : NormedSpace.exp ((η : ℂ) • I • ((u l.site : Matrix n n ℂ) *
        ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ) * star (u l.site : Matrix n n ℂ))) =
        (u l.site : Matrix n n ℂ) * NormedSpace.exp ((η : ℂ) • I •
          ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)) * star (u l.site : Matrix n n ℂ) := by
      rw [show (η : ℂ) • I • ((u l.site : Matrix n n ℂ) *
          ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ) * star (u l.site : Matrix n n ℂ)) =
          (u l.site : Matrix n n ℂ) * ((η : ℂ) • I •
            ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)) * star (u l.site : Matrix n n ℂ) by
        simp only [Matrix.mul_smul, Matrix.smul_mul]]
      exact NormedSpace.exp_units_conj
        (Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (u l.site))) _
    simp only [triplePair, tripleGaugeTransform, pairGaugeTransform, twistedField,
      gaugeTransform_apply, Units.val_mul, coe_expUnit, coe_tracelessConj_specialUnitary,
      Unitary.val_toUnits_apply, Matrix.specialUnitaryGroup.coe_toUnitary, map_mul, map_inv,
      val_inv_toUnits_toUnitary]
    rw [hexp]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (u l.site : Matrix n n ℂ)) (u l.site : Matrix n n ℂ), hsu,
      Matrix.one_mul]
  · simp only [triplePair, tripleGaugeTransform, pairGaugeTransform,
      coe_tracelessConj_specialUnitary, val_toUnits_toUnitary, val_inv_toUnits_toUnitary]

variable [Fintype ι] [LinearOrder ι]

/-- **The simple domains are stable under unitary gauge transforms** (YM3 L42934–42939, in the
proof of Proposition II-56-86: "all curvature, current and covariant difference bounds defining
`𝒬_j` are unchanged by unitary conjugation. A cube gauge `w` for the original real factor is
replaced by `wu⁻¹`, with the same potential and bounds, for its transform by `u`. Thus the
transformed triple still lies in this simple domain"): if `P ∈ 𝒬_j(X; b₀, b₁, c₀)` then
`P^u ∈ 𝒬_j(X; b₀, b₁, c₀)` for every `SU(n)`-valued gauge `u`, at every radius and region. -/
theorem tripleGaugeTransform_mem_simpleDomain {D : ConstructionData ι n} {o Bcg : ℝ}
    {N K j : ℕ} {Ξ : Set (BareSite ι D.L N K)} {b₀ b₁ c₀ : ℝ}
    {P : Triple ι n (BareSite ι D.L N K)} (hP : P ∈ simpleDomain D o Bcg N K j Ξ b₀ b₁ c₀)
    (u : BareSite ι D.L N K → Matrix.specialUnitaryGroup n ℂ) :
    tripleGaugeTransform (Pi.single · 1) u P ∈ simpleDomain D o Bcg N K j Ξ b₀ b₁ c₀ := by
  obtain ⟨⟨hi, hcg⟩, ⟨htw1, htw2⟩, h14, hJ⟩ := mem_simpleDomain_iff.1 hP
  set U : LatticeLink (BareSite ι D.L N K) ι → unitary (Matrix n n ℂ) :=
    fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l) with hUd
  set v : BareSite ι D.L N K → unitary (Matrix n n ℂ) :=
    fun x ↦ Matrix.specialUnitaryGroup.toUnitary (u x) with hvd
  have hU' : (fun l ↦ Matrix.specialUnitaryGroup.toUnitary
      ((tripleGaugeTransform (Pi.single · 1) u P).1 l)) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v U := by
    funext l
    simp only [tripleGaugeTransform, gaugeTransform_apply, map_mul, map_inv, hUd, hvd]
  have hsu (x : BareSite ι D.L N K) (M : Matrix n n ℂ) :
      star (u x : Matrix n n ℂ) * ((u x : Matrix n n ℂ) * M) = M := by
    rw [← Matrix.mul_assoc, Unitary.star_mul_self_of_mem (u x).2.1, Matrix.one_mul]
  refine mem_simpleDomain_iff.2 ⟨⟨fun p hp ↦ ?_, ?_⟩, ⟨fun l hl ↦ ?_, fun l ν hl ↦ ?_⟩,
    fun p hp ↦ ?_, fun l hl ↦ ?_⟩
  · -- the real plaquettes
    rw [hU', ← map_plaquetteHolonomy, Unitary.val_toUnits_apply,
      norm_plaquetteHolonomy_gaugeTransform_sub_one]
    have h := hi p hp
    rwa [← map_plaquetteHolonomy, Unitary.val_toUnits_apply] at h
  · -- the cube gauge `w u⁻¹`
    rw [hU']
    intro x₀ s hs hsub
    obtain ⟨w, Y, hw, hY, hgrad⟩ := hcg x₀ s hs hsub
    have hg : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun x ↦ w x * (v x)⁻¹)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U := by
      funext l
      simp only [gaugeTransform_apply]
      group
    refine ⟨fun x ↦ w x * (v x)⁻¹, Y, fun x ↦ Subgroup.mul_mem _ (hw x)
      (Subgroup.inv_mem _ ⟨u x, rfl⟩), fun l hl ↦ hg ▸ hY l hl, hgrad⟩
  · -- `|Ad(u) A′| = |A′|`
    change ‖(tracelessConj n (u l.site : Matrix n n ℂ) (P.2.1 l) : Matrix n n ℂ)‖ < b₁
    rw [coe_tracelessConj_specialUnitary, norm_specialUnitary_mul_mul_star]
    exact htw1 l hl
  · -- the covariant gradient transforms by conjugation
    have key : covariantGrad (Pi.single · 1) (levelSpacing D.L j)
        (fun l ↦ Matrix.specialUnitaryGroup.toUnitary
          ((tripleGaugeTransform (Pi.single · 1) u P).1 l))
        (fun l ↦ (((tripleGaugeTransform (Pi.single · 1) u P).2.1 l :
          tracelessSubmodule n) : Matrix n n ℂ)) ν l =
        (u l.site : Matrix n n ℂ) * covariantGrad (Pi.single · 1) (levelSpacing D.L j) U
          (fun l ↦ ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)) ν l *
            star (u l.site : Matrix n n ℂ) := by
      rw [covariantGrad_apply, covariantGrad_apply]
      simp only [tripleGaugeTransform, coe_tracelessConj_specialUnitary, gaugeTransform_apply,
        map_mul, map_inv, Submonoid.coe_mul, Unitary.coe_star, ← Unitary.star_eq_inv,
        Matrix.specialUnitaryGroup.coe_toUnitary, LatticeLink.target, star_mul, star_star,
        Matrix.mul_assoc, hsu, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
        hUd]
    rw [key, norm_specialUnitary_mul_mul_star]
    exact htw2 l ν hl
  · -- the complex plaquettes
    have h := h14 p hp
    rw [triplePair_tripleGaugeTransform]
    change ‖((plaquetteHolonomy (Pi.single · 1) (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1))
        (fun x ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (u x)))
        (triplePair (levelSpacing D.L j) P).1) p : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < _
    rw [plaquetteHolonomy_gaugeTransform, Units.val_mul, Units.val_mul, val_toUnits_toUnitary,
      val_inv_toUnits_toUnitary]
    rw [show (u p.site : Matrix n n ℂ) * ((plaquetteHolonomy (Pi.single · 1)
        (triplePair (levelSpacing D.L j) P).1 p : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
          star (u p.site : Matrix n n ℂ) - 1 = (u p.site : Matrix n n ℂ) *
            (((plaquetteHolonomy (Pi.single · 1) (triplePair (levelSpacing D.L j) P).1 p :
              (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1) * star (u p.site : Matrix n n ℂ) by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Unitary.mul_star_self_of_mem (u p.site).2.1], norm_specialUnitary_mul_mul_star]
    exact h
  · -- the current
    change ‖(tracelessConj n (u l.site : Matrix n n ℂ) (P.2.2 l) : Matrix n n ℂ)‖ < c₀
    rw [coe_tracelessConj_specialUnitary, norm_specialUnitary_mul_mul_star]
    exact hJ l hl

end LatticeGauge.LargeField
