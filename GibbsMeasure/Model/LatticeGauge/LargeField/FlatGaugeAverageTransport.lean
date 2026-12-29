/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatGaugeAverageContour
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeTransformOf
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeTransform
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLevel

/-!
# At the unit background the average over a transport is the carrier's average

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 98 (1985), (78)–(81), (107), (108), PDF pp. 30, 33 (pages read as images): the
one-step average `(R̄₀v)(y) = v(y) exp[i Σ_{x∈B(y)} L^{-d} (1/i) log v⁻¹(y) R(V₀(Γ_{y,x})) v(x)]`
(78), the averages (79)–(80) of a gauge transformation `u` over the averaged backgrounds, the
condition (81) `(R̄₀uᵏ)(y) = 1` and the relative transports (108). At the unit background every
transport of the unit field is `1`, so the average written out over a transport `T`, as in the
determination of the level gauges (`eq_chartGaugeLevelOf_of_relative`), is the carrier's average
of gauge transformations `gaugeTransformAverage F L M 1` for every contour choice `F`, and the
averages of a gauge transformation of the finest level are the carrier's
`finestGaugeTransformAverage` at the unit backgrounds.

* `gaugeTransformAverage_one_eq_of_forall_eq_one`: the written-out average over a unit-valued
  transport `t` that is `1` at every site is `gaugeTransformAverage F L M 1`; its instances at the
  axial word (`gaugeTransformAverage_one_eq_blockTransport_one`) and at the averaged contour
  variable CMP 109 (0.11) (`gaugeTransformAverage_one_eq_specialUnitaryContourLieMean_one`);
* `eq_chartGaugeLevelOf_one_of_finestGaugeTransformAverage`: a gauge transformation `u` of the
  finest level `K` whose average on level `0` is `1` (81) and whose averages have the relative
  transports (108) over `T` at the unit background is the formula (107) on level `K`, for every
  transport `T` with `T(V)(y, y) = 1` and `T(1) = 1`; its instance at (0.11)
  (`eq_chartGaugeLevelOf_one_contourLieMean_of_finestGaugeTransformAverage`).

**Weaker than the print, said first.** The unit background only. The print's `y` is the base point
of the block (CMP 98 (2), PDF p. 17); here it is the carrier's centre. The relative transports
(108) are a hypothesis (in the print a consequence of (84) and (97)–(100), PDF pp. 30–32, not
composed here); the fields `W` are arbitrary (the averages (89)–(91) are not composed). With the
hypothesis `t x = 1` at every site the transport `t` is the constant `1`: the general form says no
more than the form at `t = 1`; the content of the two instances is that the transport of the unit
field is `1`.
-/

@[expose] public section

open NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {F : (ι → ℤ) → Finset (List (ι × Bool))}

/-! ### One step -/

section OneStep

variable {L M : ℕ}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A THEOREM for every contour choice and every unit-valued `v`; the hypothesis `t x = 1` at every site
makes `t` the constant `1`. The print's `y` is the base point of the block (CMP 98 (2), PDF p. 17),
here the carrier's centre. **At the unit background the average over a transport is the carrier's
average** (CMP 98 (78), PDF p. 30, at `V₀ = 1`): the written-out average
`v(y) exp (Σ_q L^{-d} log (v(y)⁻¹ t(y + q) v(y + q) t(y + q)⁻¹))` over a unit-valued transport `t`
that is `1` at every site is `gaugeTransformAverage F L M 1 v z`
(`gaugeTransformAverageLog_one_eq_sum`). -/
theorem gaugeTransformAverage_one_eq_of_forall_eq_one (hF : IsContourChoice F)
    (t v : (ι → ZMod (L * M)) → Aˣ) (ht : ∀ x, t x = 1) (z : ι → ZMod M) :
    v (torusBlockCenter L M z) *
        expUnit (∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          localLog ℂ A (((v (torusBlockCenter L M z))⁻¹ *
            t (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) *
            v (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) *
            (t (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))))⁻¹ : Aˣ) : A)) =
      gaugeTransformAverage F L M 1 v z := by
  rw [gaugeTransformAverage, gaugeTransformAverageLog_one_eq_sum hF]
  simp only [ht, mul_one, inv_one]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A THEOREM for every contour choice, every order `o` of the directions and every unit-valued `v`.
**At the axial word, the average over the transport of the unit field is the carrier's average**
(CMP 98 (78), PDF p. 30, at `V₀ = 1`, one axial word per offset): the transport
`blockTransport L o 1` from the centre of the block is `1` (`pathHolonomy_one`). -/
theorem gaugeTransformAverage_one_eq_blockTransport_one (hF : IsContourChoice F) (o : List ι)
    (v : (ι → ZMod (L * M)) → Aˣ) (z : ι → ZMod M) :
    v (torusBlockCenter L M z) *
        expUnit (∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          localLog ℂ A (((v (torusBlockCenter L M z))⁻¹ *
            Unitary.toUnits (blockTransport L o 1
              (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M)))) *
            v (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) *
            (Unitary.toUnits (blockTransport L o 1
              (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M)))))⁻¹ : Aˣ) : A)) =
      gaugeTransformAverage F L M 1 v z :=
  gaugeTransformAverage_one_eq_of_forall_eq_one hF
    (fun x ↦ Unitary.toUnits (blockTransport L o 1 x)) v
    (fun x ↦ by simp only [blockTransport, pathHolonomy_one, map_one]) z

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A THEOREM for every contour choice and every unit-valued `v`. **At the averaged contour variable
(0.11), the average over the transport of the unit field is the carrier's average** (CMP 98 (78),
PDF p. 30, at `V₀ = 1`; CMP 109 (0.11), PDF p. 253): the averaged contour variable of the unit field
is `1` (`specialUnitaryContourLieMean_one`). -/
theorem gaugeTransformAverage_one_eq_specialUnitaryContourLieMean_one (hF : IsContourChoice F)
    (v : (ι → ZMod (L * M)) → (Matrix n n ℂ)ˣ) (z : ι → ZMod M) :
    v (torusBlockCenter L M z) *
        expUnit (∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          localLog ℂ (Matrix n n ℂ) (((v (torusBlockCenter L M z))⁻¹ *
            Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (specialUnitaryContourLieMean 1
              (torusBlockCenter L M (torusBlockIndex L M
                (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M)))))
              (torusBlockOffset L M (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M)))))) *
            v (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) *
            (Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (specialUnitaryContourLieMean 1
              (torusBlockCenter L M (torusBlockIndex L M
                (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M)))))
              (torusBlockOffset L M
                (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M)))))))⁻¹ :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) =
      gaugeTransformAverage F L M 1 v z := by
  rw [gaugeTransformAverage, gaugeTransformAverageLog_one_eq_sum hF]
  simp only [specialUnitaryContourLieMean_one, map_one, mul_one, inv_one]

end OneStep

/-! ### The determination of the gauge from its averages -/

section Tower

variable {L N : ℕ} [NeZero L] [NeZero N] {G : Type*} [Group G] (φ : G →* Aˣ)
  (T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A REDUCTION in the sense of `eq_chartGaugeLevelOf_of_relative`: the relative transports (108) of
the averages of `u` are a hypothesis (in the print a consequence of (84) and (97)–(100), CMP 98 PDF
pp. 30–32). Hypotheses on `T`, displayed: `T(V)(y, y) = 1` (the hypothesis of
`eq_chartGaugeLevelOf_of_relative`) and `T(1) = 1` (the transport of the unit field is `1`). The
fields `W` are arbitrary (the averages (89)–(91) are not composed); the whole torus. **The gauge of
the finest level is determined by its averages at the unit background** (CMP 98 (79)–(81), (107),
(108), PDF pp. 30, 33, at `U₀ = 1`): a unit-valued `u` on the finest level `K` whose average on
level `0` is `1` (81) and whose averages `finestGaugeTransformAverage` on the levels `i + 1 ≤ K`
have the relative transports (108) over `T` of the fields `W` is the formula (107) on level `K`,
`chartGaugeLevelOf L N φ T 1 W K`. -/
theorem eq_chartGaugeLevelOf_one_of_finestGaugeTransformAverage (hF : IsContourChoice F)
    (hT1 : ∀ (i : ℕ) (V : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → G)
      (z : ι → ZMod (towerSize L N i)), T (towerSize L N i) V (torusBlockCenter L _ z) = 1)
    (hT0 : ∀ (i : ℕ) (x : ι → ZMod (L * towerSize L N i)), T (towerSize L N i) 1 x = 1)
    (W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G) {K : ℕ}
    (u : (ι → ZMod (towerSize L N K)) → Aˣ)
    (h81 : finestGaugeTransformAverage F L N K
      (fun j ↦ (1 : LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)) 0 u = 1)
    (h108 : ∀ i < K, ∀ x : ι → ZMod (towerSize L N (i + 1)),
      (finestGaugeTransformAverage F L N K
          (fun j ↦ (1 : LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)) (i + 1) u
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x)))⁻¹ *
          φ (T (towerSize L N i) 1 x) *
          finestGaugeTransformAverage F L N K
            (fun j ↦ (1 : LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)) (i + 1) u x *
          (φ (T (towerSize L N i) 1 x))⁻¹ =
        φ (T (towerSize L N i) (W (i + 1)) x * (T (towerSize L N i) 1 x)⁻¹)) :
    u = chartGaugeLevelOf L N φ T 1 W K := by
  rw [← finestGaugeTransformAverage_self (F := F)
    (fun j ↦ (1 : LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)) u]
  refine eq_chartGaugeLevelOf_of_relative φ T (W₀ := 1) (W := W) hT1 (K := K)
    (fun i ↦ finestGaugeTransformAverage F L N K
      (fun j ↦ (1 : LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)) i u) h81
    (fun i hi z ↦ ?_) h108 K le_rfl
  refine (gaugeTransformAverage_one_eq_of_forall_eq_one (L := L) (M := towerSize L N i) hF
    (fun x ↦ φ (T (towerSize L N i) 1 x))
    (finestGaugeTransformAverage F L N K
      (fun j ↦ (1 : LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)) (i + 1) u)
    (fun x ↦ by simp only [hT0, map_one]) z).trans ?_
  exact congrFun (finestGaugeTransformAverage_succ (F := F)
    (fun j ↦ (1 : LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)) hi u).symm z

end Tower

section Mean

variable {L N : ℕ} [NeZero L] [NeZero N] {n : Type*} [Fintype n] [DecidableEq n]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A REDUCTION in the sense of `eq_chartGaugeLevelOf_of_relative`: the relative transports (108) of
the averages of `u` are a hypothesis (in the print a consequence of (84) and (97)–(100), CMP 98 PDF
pp. 30–32). The fields `W` are arbitrary `SU(n)`-valued level fields (the averages (89)–(91) are
not composed); the whole torus; `u` is unit-valued. **At the averaged contour variable (0.11) the
gauge of the finest level is determined by its averages at the unit background** (CMP 98 (79)–(81),
(107), (108), PDF pp. 30, 33, at `U₀ = 1`; CMP 109 (0.11), PDF p. 253):
`eq_chartGaugeLevelOf_one_of_finestGaugeTransformAverage` at `T = (0.11)`, whose transport to the
centre is `1` (`specialUnitaryContourLieMean_torusBlockCenter_tower`) and whose transport of the
unit field is `1` (`specialUnitaryContourLieMean_one`). -/
theorem eq_chartGaugeLevelOf_one_contourLieMean_of_finestGaugeTransformAverage
    (hF : IsContourChoice F)
    (W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → Matrix.specialUnitaryGroup n ℂ)
    {K : ℕ} (u : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ) :
    let φ : Matrix.specialUnitaryGroup n ℂ →* (Matrix n n ℂ)ˣ :=
      Unitary.toUnits.comp Matrix.specialUnitaryGroup.toUnitary
    let T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
        (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ :=
      fun M U x ↦ specialUnitaryContourLieMean U (torusBlockCenter L M (torusBlockIndex L M x))
        (torusBlockOffset L M x)
    finestGaugeTransformAverage F L N K
        (fun j ↦ (1 : LatticeLink (ι → ZMod (towerSize L N j)) ι → (Matrix n n ℂ)ˣ)) 0 u = 1 →
    (∀ i < K, ∀ x : ι → ZMod (towerSize L N (i + 1)),
      (finestGaugeTransformAverage F L N K
          (fun j ↦ (1 : LatticeLink (ι → ZMod (towerSize L N j)) ι → (Matrix n n ℂ)ˣ)) (i + 1) u
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x)))⁻¹ *
          φ (T (towerSize L N i) 1 x) *
          finestGaugeTransformAverage F L N K
            (fun j ↦ (1 : LatticeLink (ι → ZMod (towerSize L N j)) ι → (Matrix n n ℂ)ˣ)) (i + 1)
            u x *
          (φ (T (towerSize L N i) 1 x))⁻¹ =
        φ (T (towerSize L N i) (W (i + 1)) x * (T (towerSize L N i) 1 x)⁻¹)) →
    u = chartGaugeLevelOf L N φ T 1 W K := by
  intro φ T h81 h108
  exact eq_chartGaugeLevelOf_one_of_finestGaugeTransformAverage φ T hF
    (fun i V z ↦ specialUnitaryContourLieMean_torusBlockCenter_tower i V z)
    (fun i x ↦ specialUnitaryContourLieMean_one _ _) W u h81 h108

end Mean

end LatticeGauge
