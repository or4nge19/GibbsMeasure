/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeTransform
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepCritical
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepReality
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.ComplexGauge

/-!
# The two covariances of a block transport, at the axial word and at the mean (0.11)

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

The closed form CMP 98 (106) of the gauge of CMP 99a Theorem 4 is written with a transport `W`
from the centre `y` of a block to its sites `x`. Of `W` the derivation reads two properties: the
transport to the centre is `1`, `W(V)(y, y) = 1`, and the two-sided gauge covariance
`W(V^u)(y, x) = u(y) W(V)(y, x) u(x)⁻¹` (CMP 98 (52), (97)–(106), PDF pp. 32–33; CMP 109 (0.6) for
(0.11), PDF p. 253). This file proves both for the two transports of the carrier:

* (A) the transport along the axial word of the offset (`blockTransport`, CMP 98 (52), the
  average of CMP 98 at which CMP 99a Theorem 4 is stated): `blockTransport_torusBlockCenter`
  (`ChartGaugeTransform`) and `blockTransport_gaugeTransform` (here);
* (B) the averaged contour variable CMP 109 (0.11) on the mean (0.10) in `sl(n, ℂ)`
  (`specialUnitaryContourLieMean`): `specialUnitaryContourLieMean_zero`,
  `specialUnitaryContourLieMean_torusBlockCenter` and
  `specialUnitaryContourLieMean_torusBlockOffset_gaugeTransform`. For (B): CMP 109 writes no
  formula for the gauge built on (0.11) and cites (106) of CMP 98 as it stands (PDF p. 265); a
  gauge built on this transport is the form of CMP 98 (106) with the averaged contour variable in
  the place of the single contour, not CMP 99a Theorem 4.

**Weaker than the print, said first.** Nothing of (106) itself is here: only the two hypotheses
of a covariant block transport, at the two transports. The gauge transformations are unitary
(respectively special unitary), not the units of the algebra.
-/

@[expose] public section

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### (A) The axial word -/

section Axial

variable {A : Type*} [CStarAlgebra A] (L : ℕ) (o : List ι) {M : ℕ} [NeZero L] [NeZero M]

omit [Fintype ι] in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. A
THEOREM, certified on its statement and binders. One of the two hypotheses of a covariant block
transport (`W(V)(y, y) = 1`, `W(V^u)(y, x) = u(y) W(V)(y, x) u(x)⁻¹`) at the transport (A) along the
axial word [:56; the first hypothesis is `blockTransport_torusBlockCenter`] or (B)
`specialUnitaryContourLieMean`, the mean on its domain and the axial transport off it [:84, :107,
:120]. Nothing of CMP 98 (106) is here. (A) is typed on unitary fields and gauges, (B) on
SU(n)-valued ones. At the average of CMP 98 (one axial word per offset), at which CMP 99a Theorem 4
is stated. **The two-sided gauge covariance of the transport along the axial word** (CMP 98 (52);
the covariance (97) reads it): for a unitary gauge transformation `u`, `T(V^u)(x) = u(x₁) T(V)(x)
u(x)⁻¹`, `x₁` the centre of the block of `x`. -/
theorem blockTransport_gaugeTransform [Finite ι] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (u : (ι → ZMod (L * M)) → unitary A) (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (x : ι → ZMod (L * M)) :
    blockTransport L o
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) x =
      u (torusBlockCenter L M (torusBlockIndex L M x)) * blockTransport L o V x * (u x)⁻¹ := by
  have := Fintype.ofFinite ι
  unfold blockTransport
  rw [pathHolonomy_gaugeTransform, pathEnd_axialWord_of_nodup ho ho',
    LargeField.torusBlockCenter_add_sum_zsmul x]

end Axial

/-! ### (B) The averaged contour variable (0.11) -/

section Mean

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {L N : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. A
THEOREM, certified on its statement and binders. One of the two hypotheses of a covariant block
transport (`W(V)(y, y) = 1`, `W(V^u)(y, x) = u(y) W(V)(y, x) u(x)⁻¹`) at the transport (A) along the
axial word [:56; the first hypothesis is `blockTransport_torusBlockCenter`] or (B)
`specialUnitaryContourLieMean`, the mean on its domain and the axial transport off it [:84, :107,
:120]. Nothing of CMP 98 (106) is here. (A) is typed on unitary fields and gauges, (B) on
SU(n)-valued ones. Instance (B) of the transport: the averaged contour variable CMP 109 (0.11) on
the mean (0.10); not CMP 99a. **At the offset `0` the averaged contour variable is `1`**: the
contour family of the offset `0` is the empty word, whose transport is `1`, and the mean of the
constant family `1` is `1` (`NormedSpace.lieExpMean_const`). -/
theorem specialUnitaryContourLieMean_zero
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (y : ι → ZMod (L * N)) :
    specialUnitaryContourLieMean U y 0 = 1 := by
  have hfam : (fun Γ : contourFamily (0 : ι → ℤ) ↦ ((pathHolonomy (Pi.single · 1)
      (toUnitaryField U) y Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) = fun _ ↦ 1 := by
    funext Γ
    obtain ⟨o, -, -, h⟩ := mem_contourFamily.1 Γ.2
    rw [← h, axialWord_zero]
    simp
  have hD := NormedSpace.const_mem_lieExpMeanDomain ℂ (ι := contourFamily (0 : ι → ℤ))
    (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (isUnit_one (M := Matrix n n ℂ))
  rw [← hfam] at hD
  refine Subtype.ext ?_
  rw [coe_specialUnitaryContourLieMean_of_mem hD, contourLieMean, hfam,
    NormedSpace.lieExpMean_const ℂ _ isUnit_one, OneMemClass.coe_one]

variable [NeZero L] [NeZero N]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. A
THEOREM, certified on its statement and binders. One of the two hypotheses of a covariant block
transport (`W(V)(y, y) = 1`, `W(V^u)(y, x) = u(y) W(V)(y, x) u(x)⁻¹`) at the transport (A) along the
axial word [:56; the first hypothesis is `blockTransport_torusBlockCenter`] or (B)
`specialUnitaryContourLieMean`, the mean on its domain and the axial transport off it [:84, :107,
:120]. Nothing of CMP 98 (106) is here. (A) is typed on unitary fields and gauges, (B) on
SU(n)-valued ones. Instance (B) of the transport: the averaged contour variable CMP 109 (0.11) on
the mean (0.10); not CMP 99a. **The transport to the centre is `1`**: at a block centre `x` the
averaged contour variable from the centre of the block of `x` at the offset of `x` is `1` (`W(V)(y,
y) = 1`). -/
theorem specialUnitaryContourLieMean_torusBlockCenter
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) (z : ι → ZMod N) :
    specialUnitaryContourLieMean U
        (torusBlockCenter L N (torusBlockIndex L N (torusBlockCenter L N z)))
        (torusBlockOffset L N (torusBlockCenter L N z)) = 1 := by
  rw [torusBlockOffset_torusBlockCenter]
  exact specialUnitaryContourLieMean_zero U _

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. A
THEOREM, certified on its statement and binders. One of the two hypotheses of a covariant block
transport (`W(V)(y, y) = 1`, `W(V^u)(y, x) = u(y) W(V)(y, x) u(x)⁻¹`) at the transport (A) along the
axial word [:56; the first hypothesis is `blockTransport_torusBlockCenter`] or (B)
`specialUnitaryContourLieMean`, the mean on its domain and the axial transport off it [:84, :107,
:120]. Nothing of CMP 98 (106) is here. (A) is typed on unitary fields and gauges, (B) on
SU(n)-valued ones. Instance (B) of the transport: the averaged contour variable CMP 109 (0.11) on
the mean (0.10); not CMP 99a. **The two-sided gauge covariance of the transport** (CMP 109 (0.6) at
(0.11), as a transport from the centre `x₁` of the block of `x` to `x`): `𝐔(x₁, x)(u • U) = u(x₁)
𝐔(x₁, x)(U) u(x)⁻¹`, on every field. -/
theorem specialUnitaryContourLieMean_torusBlockOffset_gaugeTransform
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (x : ι → ZMod (L * N)) :
    specialUnitaryContourLieMean
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
        (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x) =
      u (torusBlockCenter L N (torusBlockIndex L N x)) *
        specialUnitaryContourLieMean U (torusBlockCenter L N (torusBlockIndex L N x))
          (torusBlockOffset L N x) * (u x)⁻¹ := by
  rw [specialUnitaryContourLieMean_gaugeTransform, LargeField.torusBlockCenter_add_sum_zsmul x]

end Mean

/-! ### The complex averaged contour variable as a transport -/

section ComplexMean

variable {A : Type*} [CStarAlgebra A] (L : ℕ) {N : ℕ}

/-- The existing complex contour mean, read in the group of units from the block centre
to a fine site. Its value is a unit even off the mean's domain, where it is `1`. -/
noncomputable def complexContourTransport
    (U : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) (x : ι → ZMod (L * N)) : Aˣ :=
  (isUnit_complexContourMean_of_units (Pi.single · 1) U
    (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x)).unit

/-- Reading the transport in the algebra recovers the existing averaged contour variable. -/
@[simp]
theorem coe_complexContourTransport
    (U : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) (x : ι → ZMod (L * N)) :
    (complexContourTransport L U x : A) = complexContourMean (Pi.single · 1) U
      (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x) :=
  (isUnit_complexContourMean_of_units _ _ _ _).unit_spec

/-- The flat field supplies a transport with value `1` at every site. -/
@[simp]
theorem complexContourTransport_one (x : ι → ZMod (L * N)) :
    complexContourTransport L (1 : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) x = 1 := by
  apply Units.ext
  simp

variable [NeZero L] [NeZero N]

/-- At an offset in its block, the transport is the contour mean from that block's centre. -/
theorem coe_complexContourTransport_torusBlockCenter_add
    (U : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) (z : ι → ZMod N)
    {q : ι → ℤ} (hq : q ∈ blockOffsets L) :
    (complexContourTransport L U
      (torusBlockCenter L N z + fun ν ↦ (q ν : ZMod (L * N))) : A) =
        complexContourMean (Pi.single · 1) U (torusBlockCenter L N z) q := by
  obtain ⟨hix, hox⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add z
    (mem_blockOffsets.1 hq)
  simp only [coe_complexContourTransport, hix, hox]

/-- The complex contour transport is covariant under unitary gauges on the mean's domain.
The diameter assumption is precisely the one used by the existing covariance theorem. -/
theorem complexContourTransport_gaugeTransform [Nontrivial A]
    (u : (ι → ZMod (L * N)) → unitary A)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) (x : ι → ZMod (L * N))
    (hd : ∀ Γ ∈ contourFamily (torusBlockOffset L N x),
      ∀ Γ' ∈ contourFamily (torusBlockOffset L N x),
        ‖((pathHolonomy (Pi.single · 1) U
            (torusBlockCenter L N (torusBlockIndex L N x)) Γ *
          (pathHolonomy (Pi.single · 1) U
            (torusBlockCenter L N (torusBlockIndex L N x)) Γ')⁻¹ : Aˣ) : A) - 1‖ ≤ 1 / 40) :
    complexContourTransport L (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ u) U) x =
      Unitary.toUnits (u (torusBlockCenter L N (torusBlockIndex L N x))) *
        complexContourTransport L U x * (Unitary.toUnits (u x))⁻¹ := by
  apply Units.ext
  simp only [coe_complexContourTransport, Units.val_mul]
  rw [complexContourMean_gaugeTransform_unitary _ u U _ _ hd,
    LargeField.torusBlockCenter_add_sum_zsmul x]
  rfl

/-- Complex gauge covariance of the same transport, on the existing mean's covariance
domain. The condition number and the two diameter bounds are those of
`complexContourMean_gaugeTransform_units`. -/
theorem complexContourTransport_gaugeTransform_units [Nontrivial A]
    (u : (ι → ZMod (L * N)) → Aˣ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) (x : ι → ZMod (L * N))
    {d : ℝ} (hd : d ≤ 1 / 40)
    (hU : ∀ Γ ∈ contourFamily (torusBlockOffset L N x),
      ∀ Γ' ∈ contourFamily (torusBlockOffset L N x),
        ‖((pathHolonomy (Pi.single · 1) U
            (torusBlockCenter L N (torusBlockIndex L N x)) Γ *
          (pathHolonomy (Pi.single · 1) U
            (torusBlockCenter L N (torusBlockIndex L N x)) Γ')⁻¹ : Aˣ) : A) - 1‖ ≤ d)
    (hU' : ∀ Γ ∈ contourFamily (torusBlockOffset L N x),
      ∀ Γ' ∈ contourFamily (torusBlockOffset L N x),
        ‖((pathHolonomy (Pi.single · 1)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
            (torusBlockCenter L N (torusBlockIndex L N x)) Γ *
          (pathHolonomy (Pi.single · 1)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
            (torusBlockCenter L N (torusBlockIndex L N x)) Γ')⁻¹ : Aˣ) : A) - 1‖ ≤ 1 / 40)
    (hu : ‖(u (torusBlockCenter L N (torusBlockIndex L N x)) : A)‖ *
      ‖(↑(u (torusBlockCenter L N (torusBlockIndex L N x)))⁻¹ : A)‖ * (4 * d) ≤ 1 / 10) :
    complexContourTransport L
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) x =
      u (torusBlockCenter L N (torusBlockIndex L N x)) *
        complexContourTransport L U x * (u x)⁻¹ := by
  apply Units.ext
  simp only [coe_complexContourTransport, Units.val_mul]
  rw [complexContourMean_gaugeTransform_units _ u U _ _ hd hU hU' hu,
    LargeField.torusBlockCenter_add_sum_zsmul x]

end ComplexMean

end LatticeGauge
