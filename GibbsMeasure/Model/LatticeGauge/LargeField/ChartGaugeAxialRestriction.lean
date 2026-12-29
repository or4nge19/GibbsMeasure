/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepCritical
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeTransportInstances
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.LieMeanGauge

/-!
# The axial gauge of the averaged fields of `U₁^u` as an equation for the restrictions of `u`

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 98 (1985), 17, §C, PDF pp. 29–30: the configuration `U′ = U₁^u` is in the axial
gauge on the level `j` when "`(R̄_{0,y}^j Ũ′^j)(Γ_{y,x}) = 1`, `x ∈ B(y)`, `x ≠ y`, `y ∈ Ω^{(j+1)}`"
(67); by the law (70)–(71) of the averages under gauge transformations this is (72)
"`(R̄_{0,y}^j Ũ′^j)(Γ_{y,x}) = u(y)(R̄_{0,y}^j Ũ₁^j)(Γ_{y,x})(R̄_{0,y}^j u)⁻¹(x) = 1`", an equation
for `u` on the coarse sites, solved in (73)–(76). This file proves (67) ⟺ (72) on a level, for the
averaged fields of `SU(n)` fields by any gauge-covariant one-step averaging maps
(`levelAverage`) and any transport with the two-sided gauge covariance, and the instance at the
averaged contour variable CMP 109 (0.11) with the one-step map (0.12)
(`lieMeanExtendedBlockAverageMap`).

**Weaker than the print, said first.** At `U₀ = 1` (the background transports `R̄` are `1`); the
averaged fields are those of the one-step maps of the statement (at (B) the (0.12) map, a reading of
CMP 109 §0 under `IsLieMeanThreshold`), in the place of the print's averages `Ũ^j` of (68)–(69); the
level is given as `m + 1` below a finest level `m + 1 + k`; the equivalence is site by site (every
site `x` of the level, the centres included); (73)–(77) and the step to (108) through (84) and
(97)–(100) are not here. Not witnessed here.

* `transport_levelAverage_gaugeTransform_eq_one_iff`: (67) ⟺ (72) on a level, generic.
* `specialUnitaryContourLieMean_levelAverage_gaugeTransform_eq_one_iff`: at (0.11) and (0.12).
-/

@[expose] public section

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

RV157-h. CMP 98 (67) and (72) (PDF p. 29) are written with the averages `Ũ′^j`, `Ũ₁^j` of (68)–(69)
(a tilde: the averages of order `j` of `U′U₀`, `U₁U₀` divided by those of `U₀`), not with the
averages of (90)–(91). COMPILED: for one-step maps `A` that are gauge covariant on ALL fields and a
transport with the two-sided covariance, at every site `x` of the level `m + 1`,
`T(Ā(U^u))(x) = 1 ↔ u(x₁′) T(Ā(U))(x) = u(x′)`, `x′` and `x₁′` the fine sites of `x` and of the
centre of its block: (67) for `U^u` if and only if (76) at `x`, at `U₀ = 1`. The first equality of
(72), `T(Ā(U^u))(x) = u(x₁′) T(Ā(U))(x) u(x′)⁻¹`, is proved inside the proof and is not a
statement. At a centre the two sides are the same condition `T(Ā(U))(x₁) = 1` up to a conjugation;
they hold there when `T(·)(y, y) = 1`, which is not a hypothesis here. The coarse sites are the
carrier's centres; the print's are the base points of the blocks (CMP 98 (2), PDF p. 17). Not
witnessed.

Weaker than the print, said first: at `U₀ = 1`; the averaged fields are those of the one-step maps
`A` (any gauge-covariant maps), in the place of the print's averages `Ũ^j` of (68)–(69); site by
site; (73)–(77) and the step to (108) are not here. **CMP 98 (67) ⟺ (72) on a level** (PDF pp.
29–30): if the one-step averaging maps `A` are gauge covariant (`A(U^u) = (A U)^{u ∘ centre}`, the
law (70)–(71)) and the transport `T` has the two-sided covariance `T(V^v)(x) = v(x₁) T(V)(x) v(x)⁻¹`
(`x₁` the centre of the block of `x`), then for every `SU(n)` field `U` and gauge transformation `u`
of the finest level `m + 1 + k` and every site `x` of the level `m + 1`, the transport of the
averaged field of `U^u` from the centre of the block of `x` to `x` is `1` if and only if
`u(x₁) T(Ū)(x) = u(x)` for the averaged field `Ū` of `U` and the restriction of `u` to the coarse
sites (`levelCenter`). -/
theorem transport_levelAverage_gaugeTransform_eq_one_iff
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    (hA : ∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
      (U : LevelField ι n L N (j + 1)),
      A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ torusBlockCenter L (towerSize L N j)) (A j U))
    (T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ)
    (hT : ∀ (M : ℕ) [NeZero M] (v : (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ)
      (V : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
      (x : ι → ZMod (L * M)),
      T M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v V) x =
        v (torusBlockCenter L M (torusBlockIndex L M x)) * T M V x * (v x)⁻¹)
    (m k : ℕ) (u : (ι → ZMod (towerSize L N (m + 1 + k))) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N (m + 1 + k)) (x : ι → ZMod (towerSize L N (m + 1))) :
    T (towerSize L N m)
        (fun (c : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι) ↦ levelAverage L N (m + 1) k
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c A) x = 1 ↔
      u (levelCenter L N (m + 1) k
          (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x))) *
          T (towerSize L N m)
            (fun (c : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι) ↦
              levelAverage L N (m + 1) k U c A) x =
        u (levelCenter L N (m + 1) k x) := by
  have key : T (towerSize L N m)
      (fun (c : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι) ↦ levelAverage L N (m + 1) k
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c A) x =
      u (levelCenter L N (m + 1) k
          (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x))) *
        T (towerSize L N m)
          (fun (c : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι) ↦
            levelAverage L N (m + 1) k U c A) x *
        (u (levelCenter L N (m + 1) k x))⁻¹ :=
    (congrArg (fun V ↦ T (towerSize L N m) V x)
      (levelAverage_gaugeTransform_of_covariant hA (m + 1) k u U)).trans
      (hT (towerSize L N m) _ _ x)
  rw [key, mul_inv_eq_one]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
Weaker than the print, said first: at `U₀ = 1`; the averaged fields are those of the one-step map
CMP 109 (0.12) as the carrier reads it (`lieMeanExtendedBlockAverageMap`, branch (a) on `S_c(ω)`
under `IsLieMeanThreshold`), in the place of the print's averages `Ũ^j` of (68)–(69); site by site;
(73)–(77) and the step to (108) are not here. An APPLICATION of
`transport_levelAverage_gaugeTransform_eq_one_iff`. **CMP 98 (67) ⟺ (72) at the averaged contour
variable CMP 109 (0.11)**: at a threshold `ω` of the Lie-mean predicate, for the averaged fields of
the one-step map (0.12) and the transport (0.11) from the centre `x₁` of the block of `x`, the
transport of the averaged field of `U^u` to `x` is `1` if and only if `u(x₁) 𝐔(Ū)(x₁, x) = u(x)` for
the restriction of `u` to the coarse sites. -/
theorem specialUnitaryContourLieMean_levelAverage_gaugeTransform_eq_one_iff {ω : ℝ}
    (hω : IsLieMeanThreshold ι n L ω) (m k : ℕ)
    (u : (ι → ZMod (towerSize L N (m + 1 + k))) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n L N (m + 1 + k)) (x : ι → ZMod (towerSize L N (m + 1))) :
    specialUnitaryContourLieMean
        (fun (c : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι) ↦ levelAverage L N (m + 1) k
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c
          (fun j ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N j)))
        (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x))
        (torusBlockOffset L (towerSize L N m) x) = 1 ↔
      u (levelCenter L N (m + 1) k
          (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x))) *
          specialUnitaryContourLieMean
            (fun (c : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι) ↦
              levelAverage L N (m + 1) k U c
                (fun j ↦ lieMeanExtendedBlockAverageMap ω L (towerSize L N j)))
            (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x))
            (torusBlockOffset L (towerSize L N m) x) =
        u (levelCenter L N (m + 1) k x) :=
  transport_levelAverage_gaugeTransform_eq_one_iff
    (fun j u U ↦ lieMeanExtendedBlockAverageMap_gaugeTransform hω (towerSize L N j) u U)
    (fun (M : ℕ) (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
        (x : ι → ZMod (L * M)) ↦
      specialUnitaryContourLieMean U (torusBlockCenter L M (torusBlockIndex L M x))
        (torusBlockOffset L M x))
    (fun _ _ v V x ↦ specialUnitaryContourLieMean_torusBlockOffset_gaugeTransform v V x)
    m k u U x

end LatticeGauge.LargeField
