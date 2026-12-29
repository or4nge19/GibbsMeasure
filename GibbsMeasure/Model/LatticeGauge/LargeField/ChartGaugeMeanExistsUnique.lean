/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeTransformOf
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeSpecialUnitary

/-!
# The determination of the gauge of CMP 98 (106) at the averaged contour variable (0.11)

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 99a (1985), PDF p. 88 ("`u₁` is determined uniquely in terms of `U₁` and is given by
(106)"), at the averaged contour variable of CMP 109 (0.11), PDF p. 253 (instance (B)): the
existence and uniqueness of the family of level gauges over a transport
(`existsUnique_chartGaugeLevelOf`) applied at the transport (0.11), its hypothesis `T(V)(y, y) = 1`
discharged (`specialUnitaryContourLieMean_torusBlockCenter_tower`), and the unique family shown to
be `SU(n)`-valued on the levels `i ≤ K`
(`mem_specialUnitaryGroup_and_norm_chartGaugeLevelOf_sub_one_le`).

**Weaker than the print, said first.** Both statements are APPLICATIONS (no witness of their own)
and REDUCTIONS in the sense of `existsUnique_chartGaugeLevelOf`: the relative transports (108), in
the print a consequence of the formula (106) (CMP 98 PDF p. 33), are one of the three conditions, in
the place of the axial gauge of `U₁^{u}` (CMP 98 (64)–(87), PDF pp. 29–31). The level fields `W₀`,
`W` are arbitrary families of `SU(n)`-valued fields (the (0.12) averages `Ū₀^j`, `Ū̄₁^j Ū₀^j` of CMP
98 (90)–(91), PDF p. 31, are not composed). The whole torus. In the membership statement the bound
`‖log r‖ ≤ λₘ` of the relative contour variables `r` is a hypothesis: it has the form of the left
side of CMP 99a (1.71) at (0.11), with a free bound (PDF p. 88), not proved here; the smallness
`n λₘ < 2π` and the radius `δ` of the local logarithm are carrier-side (the print has neither);
`exp (log r) = r` is a hypothesis (in the print the logarithms lie in `su(n)` by construction).

* `existsUnique_chartGaugeLevelOf_contourLieMean`: exactly one unit-valued family of level gauges
  is `1` on level `0` (CMP 98 (81)), has on every level the average over (0.11) of the next level
  (CMP 98 (78)–(80)) and has the relative transports (108) over (0.11).
* `existsUnique_chartGaugeLevelOf_contourLieMean_mem_specialUnitaryGroup`: the same, and every
  family with the three conditions lies in `SU(n)` and within `2 Σ_{m<i} λₘ` of `1` on the levels
  `i ≤ K`, under the hypotheses of the membership statement.
-/

@[expose] public section

open NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

RV157-c. `existsUnique_chartGaugeLevelOf` APPLIED at the transport `specialUnitaryContourLieMean`,
its hypothesis `T(V)(y, y) = 1` discharged; no other hypothesis. What is stated: among the families
`v` of unit-valued functions on ALL the levels `i : ℕ` of the tower, exactly one has `v 0 = 1`, has
every level equal to the written-out average of the next level, and has on every level the relative
transports (108) of the fields `W`. The unknown is the family of all the levels, not a gauge
transformation of one finest level; a family with the three conditions below a depth `K` only is
not covered here (that is `eq_chartGaugeLevelOf_of_relative`, not applied at this transport as a
statement of this file). The statement has no hypothesis that puts the arguments of the logarithms
where `localLog` is the logarithm. It is the sentence "`u₁` is determined uniquely in terms of `U₁`
and is given by (106)" (CMP 99a PDF p. 88) only in a reduced form: (108), in the print a
consequence of (106) (CMP 98 PDF p. 33), is a condition on the unknown in the place of the axial
gauge (64), (66), (67) of `U₁^u`, and `W₀`, `W` are arbitrary families (no average of a field
enters). It is not CMP 99a Theorem 4: no configuration `U′`, no `U₁ = U′^{u⁻¹}` and none of the
conditions (1.29), (1.37), (1.38), (1.62) is in the statement.

The statement holds at every family of `SU(n)`-valued level fields; the tier names its use. An
APPLICATION of `existsUnique_chartGaugeLevelOf` at the averaged contour variable CMP 109 (0.11) (no
witness of its own) and a REDUCTION in its sense: the relative transports (108), in the print a
consequence of the formula (106) (CMP 98 PDF p. 33), are a condition in the place of the axial
gauge of `U₁^{u}` (CMP 98 (64)–(87), PDF pp. 29–31). Weaker than the print: `W₀`, `W` are
arbitrary families of `SU(n)`-valued level fields (the (0.12) averages are not composed); the
whole torus; the unknown is unit-valued (the `SU(n)` membership is
`existsUnique_chartGaugeLevelOf_contourLieMean_mem_specialUnitaryGroup`). **At the averaged
contour variable (0.11) exactly one family of level gauges has the three conditions** (CMP 98
(81), (78)–(80), (108); CMP 99a PDF p. 88: "`u₁` is determined uniquely in terms of `U₁` and is
given by (106)"): at `G = SU(n)`, `φ = Unitary.toUnits ∘ toUnitary` and the transport
`T(U)(x) = specialUnitaryContourLieMean U x₁ (offset of x)` from the centre `x₁` of the block of
`x` (CMP 109 PDF p. 266), the hypothesis `T(V)(y, y) = 1` of `existsUnique_chartGaugeLevelOf`
holds (`specialUnitaryContourLieMean_torusBlockCenter_tower`), so exactly one unit-valued family
is `1` on level `0`, has on every level the average over `T` of the next level and has on every
level the relative transports (108) over `T` of the fields `W`; it is `chartGaugeLevelOf`. -/
theorem existsUnique_chartGaugeLevelOf_contourLieMean
    (W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι →
      Matrix.specialUnitaryGroup n ℂ) :
    let φ : Matrix.specialUnitaryGroup n ℂ →* (Matrix n n ℂ)ˣ :=
      Unitary.toUnits.comp Matrix.specialUnitaryGroup.toUnitary
    let T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
        (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ :=
      fun M U x ↦ specialUnitaryContourLieMean U (torusBlockCenter L M (torusBlockIndex L M x))
        (torusBlockOffset L M x)
    ∃! v : (i : ℕ) → (ι → ZMod (towerSize L N i)) → (Matrix n n ℂ)ˣ, v 0 = 1 ∧
      (∀ (i : ℕ) (z : ι → ZMod (towerSize L N i)),
        v (i + 1) (torusBlockCenter L (towerSize L N i) z) *
          expUnit (∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
            localLog ℂ (Matrix n n ℂ)
              (((v (i + 1) (torusBlockCenter L (towerSize L N i) z))⁻¹ *
                φ (T (towerSize L N i) (W₀ (i + 1))
                  (torusBlockCenter L (towerSize L N i) z +
                    fun ν ↦ (q ν : ZMod (L * towerSize L N i)))) *
                v (i + 1) (torusBlockCenter L (towerSize L N i) z +
                  fun ν ↦ (q ν : ZMod (L * towerSize L N i))) *
                (φ (T (towerSize L N i) (W₀ (i + 1))
                  (torusBlockCenter L (towerSize L N i) z +
                    fun ν ↦ (q ν : ZMod (L * towerSize L N i)))))⁻¹ : (Matrix n n ℂ)ˣ) :
                Matrix n n ℂ)) = v i z) ∧
      ∀ (i : ℕ) (x : ι → ZMod (towerSize L N (i + 1))),
        (v (i + 1)
            (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x)))⁻¹ *
            φ (T (towerSize L N i) (W₀ (i + 1)) x) * v (i + 1) x *
            (φ (T (towerSize L N i) (W₀ (i + 1)) x))⁻¹ =
          φ (T (towerSize L N i) (W (i + 1)) x * (T (towerSize L N i) (W₀ (i + 1)) x)⁻¹) := by
  intro φ T
  exact existsUnique_chartGaugeLevelOf φ T fun i V z ↦
    specialUnitaryContourLieMean_torusBlockCenter_tower i V z

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

RV157-d. Two conjuncts. (1) The statement of `existsUnique_chartGaugeLevelOf_contourLieMean`:
families on all the levels `i : ℕ`, the three conditions on all the levels. (2) Every such family
is `SU(n)`-valued and within `2 Σ_{m<i} λₘ` of `1` on the levels `i ≤ K`. In (2) the three
conditions are asked on ALL the levels although the conclusion is on the levels `i ≤ K`; the form
with the conditions below `K` only is not stated here. Hypotheses with no printed counterpart:
`n λₘ < 2π`; the radius `δ` with `localLog (exp y) = y`; `λₘ < δ`; `exp (log r) = r`. The
hypothesis `‖log r‖ ≤ λₘ` has the form of the left side of CMP 99a (1.71) (PDF p. 88) at the
transport `specialUnitaryContourLieMean`, for arbitrary fields `W₀`, `W` and a free bound `λₘ` over
every site of the level; (1.71) itself — its right side `4dB₁(α₀+α₁)L^{n+1−j}`, for the averages of
`U₁` under (1.69) — is not stated and not proved here. The bound `2 Σ_{m<i} λₘ` is the second line
of (1.70) with one bound per level in the place of the maximum over a block. A reduction of the
sentence "`u₁` is determined uniquely in terms of `U₁` and is given by (106)" (PDF p. 88), with
(108) a condition on the unknown; not CMP 99a Theorem 4, none of whose conditions (1.29), (1.37),
(1.38), (1.62) on `U₁ = U′^{u⁻¹}` is in the statement.

The statement holds at every family of `SU(n)`-valued level fields; the tier names its use.
Carrier-side hypotheses, said first: `n λₘ < 2π` on every level `m < K` (the print has none: its
logarithms lie in `su(n)` by construction), a radius `δ` on which the local logarithm inverts the
exponential (the print has none), and `exp (log r) = r` for the relative contour variables. The
bound `‖log r‖ ≤ λₘ` is a hypothesis: it has the form of the left side of CMP 99a (1.71) at (0.11),
with a free bound (PDF p. 88), not proved here. An APPLICATION of `existsUnique_chartGaugeLevelOf`,
`eq_chartGaugeLevelOf_of_relative` and
`mem_specialUnitaryGroup_and_norm_chartGaugeLevelOf_sub_one_le` at the averaged contour variable CMP
109 (0.11) (no witness of its own), and a REDUCTION in the sense of
`existsUnique_chartGaugeLevelOf`: (108) is a condition in the place of the axial gauge of `U₁^{u}`
(CMP 98 (64)–(87), PDF pp. 29–31). Weaker than the print: `W₀`, `W` are arbitrary families of
`SU(n)`-valued level fields (the (0.12) averages are not composed); the whole torus; one bound per
level. **At the averaged contour variable (0.11) there is exactly one family of level gauges with
the three conditions, and it is an `SU(n)` gauge on the levels `i ≤ K`** (the sentence "`u₁` is
determined uniquely in terms of `U₁` and is given by (106)" of CMP 99a PDF p. 88, in reduced form,
with the second line of (1.70)): at `G = SU(n)`, `φ = Unitary.toUnits ∘ toUnitary` and the transport
(0.11) from the centre of the block, if on every level `m + 1 ≤ K` the relative contour variables
`r = φ(T(W)(y) T(W₀)(y)⁻¹)` have `exp (log r) = r` and `‖log r‖ ≤ λₘ < δ` with `n λₘ < 2π`, then
exactly one unit-valued family is `1` on level `0`, has on every level the average over `T` of the
next level and the relative transports (108) over `T`, and every family with these three conditions
lies in `SU(n)` and within `2 Σ_{m<i} λₘ` of `1` on every level `i ≤ K` and at every site. -/
theorem existsUnique_chartGaugeLevelOf_contourLieMean_mem_specialUnitaryGroup
    (W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι →
      Matrix.specialUnitaryGroup n ℂ) :
    let φ : Matrix.specialUnitaryGroup n ℂ →* (Matrix n n ℂ)ˣ :=
      Unitary.toUnits.comp Matrix.specialUnitaryGroup.toUnitary
    let T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
        (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ :=
      fun M U x ↦ specialUnitaryContourLieMean U (torusBlockCenter L M (torusBlockIndex L M x))
        (torusBlockOffset L M x)
    ∀ (K : ℕ) (lam : ℕ → ℝ), (∀ m < K, (Fintype.card n : ℝ) * lam m < 2 * Real.pi) →
    ∀ δ : ℝ, (∀ y : Matrix n n ℂ, ‖y‖ < δ →
      localLog ℂ (Matrix n n ℂ) (NormedSpace.exp y) = y) → (∀ m < K, lam m < δ) →
    (∀ m < K, ∀ y : ι → ZMod (towerSize L N (m + 1)),
      NormedSpace.exp (localLog ℂ (Matrix n n ℂ) ((φ (T (towerSize L N m) (W (m + 1)) y *
            (T (towerSize L N m) (W₀ (m + 1)) y)⁻¹) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) =
        ((φ (T (towerSize L N m) (W (m + 1)) y *
            (T (towerSize L N m) (W₀ (m + 1)) y)⁻¹) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) →
    (∀ m < K, ∀ y : ι → ZMod (towerSize L N (m + 1)),
      ‖localLog ℂ (Matrix n n ℂ) ((φ (T (towerSize L N m) (W (m + 1)) y *
            (T (towerSize L N m) (W₀ (m + 1)) y)⁻¹) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤ lam m) →
    (∃! v : (i : ℕ) → (ι → ZMod (towerSize L N i)) → (Matrix n n ℂ)ˣ, v 0 = 1 ∧
      (∀ (i : ℕ) (z : ι → ZMod (towerSize L N i)),
        v (i + 1) (torusBlockCenter L (towerSize L N i) z) *
          expUnit (∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
            localLog ℂ (Matrix n n ℂ)
              (((v (i + 1) (torusBlockCenter L (towerSize L N i) z))⁻¹ *
                φ (T (towerSize L N i) (W₀ (i + 1))
                  (torusBlockCenter L (towerSize L N i) z +
                    fun ν ↦ (q ν : ZMod (L * towerSize L N i)))) *
                v (i + 1) (torusBlockCenter L (towerSize L N i) z +
                  fun ν ↦ (q ν : ZMod (L * towerSize L N i))) *
                (φ (T (towerSize L N i) (W₀ (i + 1))
                  (torusBlockCenter L (towerSize L N i) z +
                    fun ν ↦ (q ν : ZMod (L * towerSize L N i)))))⁻¹ : (Matrix n n ℂ)ˣ) :
                Matrix n n ℂ)) = v i z) ∧
      ∀ (i : ℕ) (x : ι → ZMod (towerSize L N (i + 1))),
        (v (i + 1)
            (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x)))⁻¹ *
            φ (T (towerSize L N i) (W₀ (i + 1)) x) * v (i + 1) x *
            (φ (T (towerSize L N i) (W₀ (i + 1)) x))⁻¹ =
          φ (T (towerSize L N i) (W (i + 1)) x * (T (towerSize L N i) (W₀ (i + 1)) x)⁻¹)) ∧
    ∀ v : (i : ℕ) → (ι → ZMod (towerSize L N i)) → (Matrix n n ℂ)ˣ, (v 0 = 1 ∧
      (∀ (i : ℕ) (z : ι → ZMod (towerSize L N i)),
        v (i + 1) (torusBlockCenter L (towerSize L N i) z) *
          expUnit (∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
            localLog ℂ (Matrix n n ℂ)
              (((v (i + 1) (torusBlockCenter L (towerSize L N i) z))⁻¹ *
                φ (T (towerSize L N i) (W₀ (i + 1))
                  (torusBlockCenter L (towerSize L N i) z +
                    fun ν ↦ (q ν : ZMod (L * towerSize L N i)))) *
                v (i + 1) (torusBlockCenter L (towerSize L N i) z +
                  fun ν ↦ (q ν : ZMod (L * towerSize L N i))) *
                (φ (T (towerSize L N i) (W₀ (i + 1))
                  (torusBlockCenter L (towerSize L N i) z +
                    fun ν ↦ (q ν : ZMod (L * towerSize L N i)))))⁻¹ : (Matrix n n ℂ)ˣ) :
                Matrix n n ℂ)) = v i z) ∧
      ∀ (i : ℕ) (x : ι → ZMod (towerSize L N (i + 1))),
        (v (i + 1)
            (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x)))⁻¹ *
            φ (T (towerSize L N i) (W₀ (i + 1)) x) * v (i + 1) x *
            (φ (T (towerSize L N i) (W₀ (i + 1)) x))⁻¹ =
          φ (T (towerSize L N i) (W (i + 1)) x * (T (towerSize L N i) (W₀ (i + 1)) x)⁻¹)) →
      ∀ i ≤ K, ∀ x : ι → ZMod (towerSize L N i),
        ((v i x : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ ∧
          ‖((v i x : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ 2 * ∑ m ∈ Finset.range i, lam m := by
  intro φ T K lam hs δ hδ hlamδ hexp hlam
  have hT1 : ∀ (i : ℕ)
      (V : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → Matrix.specialUnitaryGroup n ℂ)
      (z : ι → ZMod (towerSize L N i)), T (towerSize L N i) V (torusBlockCenter L _ z) = 1 :=
    fun i V z ↦ specialUnitaryContourLieMean_torusBlockCenter_tower i V z
  have hmem := mem_specialUnitaryGroup_and_norm_chartGaugeLevelOf_sub_one_le φ T K lam hs
    (fun g ↦ g.2) hδ hlamδ hexp hlam
  refine ⟨existsUnique_chartGaugeLevelOf φ T hT1, fun v hv i hi x ↦ ?_⟩
  obtain ⟨h81, havg, h108⟩ := hv
  rw [eq_chartGaugeLevelOf_of_relative φ T hT1 (K := i) v h81 (fun j _ z ↦ havg j z)
    (fun j _ y ↦ h108 j y) i le_rfl]
  exact hmem i hi x

end LatticeGauge
