/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone
public import GibbsMeasure.Model.LatticeGauge.FaceExtension
public import GibbsMeasure.Model.LatticeGauge.BlockAverageSupport
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitary
public import GibbsMeasure.Mathlib.Data.ZMod.TorusLift

/-!
# Centred block-averaging rules for `SU(n)` fields (`IsBlockAverage`)

T. Bałaban does not print the list of properties of his averaging operations: "It is possible to
axiomatize them also, listing all essential properties, but it is not interesting enough to do it
here" (CMP 109 (1987), p. 254); "we may take any averaging operation satisfying several general
properties, analogous to the properties (0.5)–(0.9) [I]" (CMP 119 (1988), p. 243). The predicate
`LatticeGauge.IsBlockAverage L M₀ 𝓐` below is a READING of that unprinted list, limited to what
CMP 98 Propositions 1–5 use: a family `𝓐 M` of one-step maps from the `SU(n)` fields of the torus
`(ℤ/LM)^ι` to those of `(ℤ/M)^ι` (blocks of side `L` centred at `torusBlockCenter`) with five
structural properties, none of which is a bound:

* `map_one`: the flat field is fixed (the normalisation in CMP 109 (0.8));
* `gaugeTransform`: covariance at the block centres (CMP 98 (11); the analogue of CMP 109 (0.6);
  YM3_main (I-3-56));
* `congr`: the average on a coarse link reads only the links of its double block
  (`LargeField.doubleBlockLinks`; CMP 98 after (43); YM3_main (I-3-55): "depend only on `U|P_c`");
* `pattern`: two fields with the same pull-back to `ℤ^ι` from the block centres have the same
  average on links of the same direction, on all tori of side at least `M₀` (translation by block
  vectors and invariance under periodic extension; printed nowhere);
* `analytic`: near the flat field the average of `exp (i Z)`, `Z` a traceless Hermitian field, is
  `exp (i G Z)`, with `G` defined on the traceless fields (the complexified Lie algebra), analytic
  at `0`, `G 0 = 0`, and linear part `linearAverageC`, the linearisation of (0.4): line sums plus
  the coarse difference of the mean contour potential (`sum_loopWeight_smul_sum_pathGens_
  blockLoopWord`); (0.12) has the same linear part. It is NOT the line sums alone and NOT the
  single-contour linearisation CMP 98 (14).

It omits lattice symmetry (CMP 109 (0.7), p. 252) and does not contain the corner-block average
CMP 98 (15)/(42) (covariant at the corners, other linear part). **Borel measurability is not in
the class**: theorems that need it take `∀ M, Measurable (𝓐 M)` as a hypothesis on the variable
map; for (0.4) it is a theorem (`measurable_torusSpecialUnitaryBlockAverageMap`). Redundancies
(not used here): `map_one` at `M ≥ M₀` follows from `analytic` at `Z = 0`; `analytic` at every
`M ≥ M₀` should follow from one `M ≥ max M₀ 3` with `pattern` and `congr` (not proved).

**Instances.** The double-contour average (0.4) of CMP 109 is a member at `M₀ = 1`
(`isBlockAverage_torusSpecialUnitaryBlockAverageMap`), for every `L ≥ 1`, `n` and `ι`; for even `L`
(centre off the middle) and `L = 1` (the identity map) this is the carrier's extension of the
printed odd `L > 11`, and far from the flat field the `SU(n)` map takes a traceless projection.
**Exclusions.** The constant map `1` is not a member: `gaugeTransform` excludes it
(`not_isBlockAverage_one`).

**Not proved here.** That the five fields suffice for CMP 98 Propositions 1–5 or CMP 102b
Theorem 1 for every member.
-/
@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### Transports along an affine image of a path -/

section Affine

variable {ι X Y G : Type*} [AddCommGroup X] [AddCommGroup Y] [Group G]

/-- **The transport along the image of a path under an affine map** `x ↦ y + φ x`, `φ` additive
with `φ (e μ) = e' μ`, is the transport of the pulled-back field along the path. -/
theorem pathHolonomy_add_map {e : ι → X} {e' : ι → Y} (φ : X →+ Y) (hφ : ∀ μ, φ (e μ) = e' μ)
    (y : Y) (U : LatticeLink Y ι → G) (x : X) (w : List (ι × Bool)) :
    pathHolonomy e' U (y + φ x) w = pathHolonomy e (fun l ↦ U ⟨y + φ l.site, l.dir⟩) x w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [pathHolonomy_cons, pathHolonomy_cons]
    have ht : stepTarget e' (y + φ x) s = y + φ (stepTarget e x s) := by
      unfold stepTarget
      split_ifs <;> simp [map_add, map_sub, hφ, add_assoc, add_sub_assoc]
    have hs : stepTransport e' U (y + φ x) s =
        stepTransport e (fun l ↦ U ⟨y + φ l.site, l.dir⟩) x s := by
      unfold stepTransport
      split_ifs <;> simp [map_sub, hφ, add_sub_assoc]
    rw [ht, hs, ih]

end Affine

/-! ### The predicate -/

section Class

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- `IsBlockAverage L M₀ 𝓐`: a centred block-averaging rule for SU(n) fields — one gauge-covariant,
two-block-local rule on all tori of side ≥ M₀ whose logarithm at the flat field is analytic with
the linear part of CMP 109 (0.4)/(0.12). A READING of the unprinted list (CMP 109 p. 254, CMP 119
p. 243), limited to what CMP 98 Props 1–5 use; it omits lattice symmetry and does not contain the
corner-block average CMP 98 (15). -/
structure IsBlockAverage (L M₀ : ℕ) [NeZero L]
    (𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) : Prop where
  /-- The flat field is fixed (the normalisation in CMP 109 (0.8)). -/
  map_one : ∀ (M : ℕ) [NeZero M], 𝓐 M 1 = 1
  /-- Gauge covariance at the block centres (CMP 98 (11); CMP 109 (0.6); YM3_main (I-3-56)). -/
  gaugeTransform : ∀ (M : ℕ) [NeZero M] (u : (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ),
    𝓐 M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u ∘ torusBlockCenter L M) (𝓐 M U)
  /-- Two-block locality (YM3_main (I-3-55): "depend only on `U|P_c`"). -/
  congr : ∀ (M : ℕ) [NeZero M]
    (U U' : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod M) ι),
    (∀ l ∈ LargeField.doubleBlockLinks L M c, U l = U' l) → 𝓐 M U c = 𝓐 M U' c
  /-- Fields with the same pull-back to `ℤ^ι` from the block centres have the same average on
  links of the same direction, on every torus of side at least `M₀` (translation covariance and
  independence of the volume). -/
  pattern : ∀ (M M' : ℕ) [NeZero M] [NeZero M'], M₀ ≤ M → M₀ ≤ M' →
    ∀ (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
      (U' : LatticeLink (ι → ZMod (L * M')) ι → Matrix.specialUnitaryGroup n ℂ)
      (c : LatticeLink (ι → ZMod M) ι) (c' : LatticeLink (ι → ZMod M') ι), c.dir = c'.dir →
    (∀ l : LatticeLink (ι → ℤ) ι,
      U ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) l.site, l.dir⟩ =
        U' ⟨torusBlockCenter L M' c'.site + ZMod.torusCast (L * M') l.site, l.dir⟩) →
    𝓐 M U c = 𝓐 M' U' c'
  /-- Analyticity at the flat field ("an analytic function", CMP 109 p. 253), on the traceless
  fields: near `0` the average of `exp (i Z)`, `Z` traceless Hermitian, is `exp (i G Z)`, with
  `G 0 = 0`, `G` analytic at `0` and linear part `linearAverageC`, the linearisation of (0.4)
  (line sums plus the coarse difference of the mean contour potential). -/
  analytic : ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
    ∃ G : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)) →
        LatticeLink (ι → ZMod M) ι → Matrix n n ℂ,
      G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      (∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h))
        (linearAverageC L M (h : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)) 0) ∧
      ∀ᶠ (Z : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι))) in 𝓝 0,
        ∀ (hZ : fieldStar (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) = Z)
          (c : LatticeLink (ι → ZMod M) ι),
          ((𝓐 M (specialUnitaryField Z hZ Z.2) c : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) = exp (Complex.I • G Z c)

end Class

/-! ### The double-contour average (0.4) is a member -/

section DoubleContour

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}

/-- The special unitary block average (0.4) on a coarse link depends on the field only through
its transports from the block centre (the generator and the straight transport). -/
theorem torusSpecialUnitaryBlockAverageMap_eq_of_pathHolonomy_eq {M M' : ℕ}
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (U' : LatticeLink (ι → ZMod (L * M')) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod M) ι) (c' : LatticeLink (ι → ZMod M') ι) (hdir : c.dir = c'.dir)
    (h : ∀ w, pathHolonomy (Pi.single · 1) U (torusBlockCenter L M c.site) w =
      pathHolonomy (Pi.single · 1) U' (torusBlockCenter L M' c'.site) w) :
    torusSpecialUnitaryBlockAverageMap L M U c = torusSpecialUnitaryBlockAverageMap L M' U' c' := by
  have hg : torusSpecialUnitaryBlockGenerator L M U c =
      torusSpecialUnitaryBlockGenerator L M' U' c' := by
    refine Subtype.ext ?_
    rw [coe_torusSpecialUnitaryBlockGenerator, coe_torusSpecialUnitaryBlockGenerator,
      blockAverageGenerator_eq_sum, blockAverageGenerator_eq_sum, hdir]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [pathHolonomy_toUnitaryField, pathHolonomy_toUnitaryField, h]
  change Matrix.specialUnitaryGroup.expTracelessPart (torusSpecialUnitaryBlockGenerator L M U c) *
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L M c.site)
        (List.replicate L (c.dir, true)) =
    Matrix.specialUnitaryGroup.expTracelessPart (torusSpecialUnitaryBlockGenerator L M' U' c') *
      pathHolonomy (Pi.single · 1) U' (torusBlockCenter L M' c'.site)
        (List.replicate L (c'.dir, true))
  rw [hg, h, hdir]

omit [Fintype ι] in
/-- The transports from a block centre are those of the pull-back of the field to `ℤ^ι`. -/
theorem pathHolonomy_torusBlockCenter_eq_pullback {M : ℕ}
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (z : ι → ZMod M) (w : List (ι × Bool)) :
    pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z) w =
      pathHolonomy (fun μ ↦ (Pi.single μ 1 : ι → ℤ))
        (fun l ↦ U ⟨torusBlockCenter L M z + ZMod.torusCast (L * M) l.site, l.dir⟩) 0 w := by
  have h := pathHolonomy_add_map (e := fun μ ↦ (Pi.single μ 1 : ι → ℤ))
    (e' := fun μ ↦ (Pi.single μ 1 : ι → ZMod (L * M))) (ZMod.torusCast (L * M))
    (fun μ ↦ ZMod.torusCast_single (L * M) μ) (torusBlockCenter L M z) U 0 w
  rwa [map_zero, add_zero] at h

variable [NeZero L]

/-- **The double-contour average (0.4) of CMP 109 is a member of `IsBlockAverage`**, at `M₀ = 1`:
it fixes the flat field (`torusSpecialUnitaryBlockAverageMap_one`), is covariant
(`torusSpecialUnitaryBlockAverageMap_gaugeTransform`), reads only links of the double block
(`torusSpecialUnitaryBlockAverageMap_apply_congr`,
`torusBlockIndex_mem_of_mem_blockAverageReadLinks`), depends only on its transports from the block
centre, which are those of the pull-back (`pathHolonomy_torusBlockCenter_eq_pullback`), and near the
flat field is `exp (i coarseLogC)` on the traceless fields (`coarseLogC_zero`,
`analyticAt_coarseLogC_zero`, `hasDerivAt_coarseLogC_smul_zero`, `eventually_coarseLogC_star`,
`eventually_torusSpecialUnitaryBlockAverageMap_specialUnitaryField`). For every `L ≥ 1`: even `L`
and `L = 1` are the carrier's extension of the printed odd `L > 11`. -/
theorem isBlockAverage_torusSpecialUnitaryBlockAverageMap :
    IsBlockAverage (ι := ι) (n := n) L 1 (torusSpecialUnitaryBlockAverageMap L) where
  map_one _ _ := torusSpecialUnitaryBlockAverageMap_one
  gaugeTransform _ _ u U := torusSpecialUnitaryBlockAverageMap_gaugeTransform u U
  congr M _ U U' c h := torusSpecialUnitaryBlockAverageMap_apply_congr fun l hl ↦ h l (by
    have := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl
    simpa [LargeField.doubleBlockLinks] using this)
  pattern M M' _ _ _ _ U U' c c' hdir h :=
    torusSpecialUnitaryBlockAverageMap_eq_of_pathHolonomy_eq U U' c c' hdir fun w ↦ by
      rw [pathHolonomy_torusBlockCenter_eq_pullback, pathHolonomy_torusBlockCenter_eq_pullback]
      exact congrArg (fun V ↦ pathHolonomy (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) V 0 w) (funext h)
  analytic M _ _ := by
    set p := tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)
    have hT : Tendsto (fun Z : p ↦ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ))
        (𝓝 0) (𝓝 0) := p.subtypeL.continuous.tendsto' 0 0 rfl
    refine ⟨fun Z ↦ coarseLogC L M Z, by simp,
      analyticAt_coarseLogC_zero.comp_of_eq (p.subtypeL.analyticAt 0) rfl, fun h ↦ ?_, ?_⟩
    · have e : (fun t : ℝ ↦ coarseLogC L M ((t • h : p) :
          LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)) =
          fun t : ℝ ↦ coarseLogC L M (t • (h : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)) :=
        funext fun t ↦ by rw [Submodule.coe_smul_of_tower]
      rw [e]
      exact hasDerivAt_coarseLogC_smul_zero _
    · filter_upwards [hT.eventually
          (eventually_torusSpecialUnitaryBlockAverageMap_specialUnitaryField
            (ι := ι) (n := n) (L := L) (N := M)),
        hT.eventually (eventually_coarseLogC_mem_tracelessFields (ι := ι) (n := n) (L := L)
          (N := M)),
        hT.eventually (eventually_coarseLogC_star (A := Matrix n n ℂ) (ι := ι) (L := L) (N := M))]
        with Z h₁ h₂ h₃ hZ c
      have h₃' : coarseLogC L M (fieldStar (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)) =
          fieldStar (coarseLogC L M Z) := h₃
      rw [hZ] at h₃'
      rw [h₁ hZ Z.2 _ h₃'.symm (h₂ Z.2) rfl]
      rfl

end DoubleContour

/-! ### Exclusion: the constant map `1` -/

section Exclusion

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

/-- **The constant map `1` is not a member of `IsBlockAverage`**, for every `M₀`, as soon as `ι`
is not empty and `SU(n)` is not trivial: it fixes the flat field (`map_one`), but on the torus of
two blocks per direction a gauge transformation that is `g ≠ 1` at one block centre only moves
the coarse link from that centre (`gaugeTransform`). -/
theorem not_isBlockAverage_one (M₀ : ℕ) (μ : ι) (g : Matrix.specialUnitaryGroup n ℂ)
    (hg : g ≠ 1) :
    ¬ IsBlockAverage L M₀ fun M (_ : LatticeLink (ι → ZMod (L * M)) ι →
        Matrix.specialUnitaryGroup n ℂ) (_ : LatticeLink (ι → ZMod M) ι) ↦
      (1 : Matrix.specialUnitaryGroup n ℂ) := by
  intro h
  have hne : torusBlockCenter L 2 (Pi.single μ 1 : ι → ZMod 2) ≠ torusBlockCenter L 2 0 := by
    intro he
    have h0 := congrArg (fun x ↦ (x μ).val) he
    simp only [val_torusBlockCenter, Pi.single_eq_same, Pi.zero_apply, ZMod.val_zero,
      mul_zero, zero_add] at h0
    have h1 : (1 : ZMod 2).val = 1 := rfl
    rw [h1, mul_one] at h0
    have hL := NeZero.pos L
    omega
  have h₁ := congrFun (h.gaugeTransform 2
    (fun x ↦ if x = torusBlockCenter L 2 0 then g else 1) 1) ⟨(0 : ι → ZMod 2), μ⟩
  have h₂ : g = 1 := by
    simpa [gaugeTransform_apply, LatticeLink.target, hne] using h₁.symm
  exact hg h₂

end Exclusion

end LatticeGauge
