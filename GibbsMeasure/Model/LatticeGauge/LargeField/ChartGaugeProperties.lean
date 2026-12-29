/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeLogBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeUniqueness

/-!
# The gauge of CMP 99a Theorem 4 over the properties its proof uses

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 99 (1985), 75 (CMP 99a), the proof of Theorem 4, PDF p. 88: "From (64)–(87) of
[3] it follows that `u₁` is determined uniquely in terms of `U₁` and is given by (106)", then
(1.70) and "Using (130) and (1.69) we obtain" (1.71), "hence" (1.72), and "The same argument can
be applied to the averages `R̄₀u₁ⁿ`" (1.73). The argument uses of the gauge three properties: (π1)
existence and uniqueness of the gauge with the conditions on its averages; (π2) the bound (1.70)
for the gauge and its averages; (π3) CMP 98 (130) at the chart, which with (1.69) gives the level
bounds (1.71). This file states the argument ONCE over these properties
(`existsUnique_and_norm_le_of_properties`), and its instance at the average of CMP 98 (one axial
word per offset), at which CMP 99a Theorem 4 is stated, with (π1) and (π2) proved.

**Weaker than the print, said first.** The whole torus only: the conditions (1.68) on the averages
are then the condition (81) on the coarsest level; the axial gauge of `U₁^{u}` enters through (108),
taken as a hypothesis on the averages (in the print (108) is a consequence of (106), CMP 98 PDF p.
33; the step from the axial gauge (64), (66), (67) to equations for the gauge — the covariance
(70)–(71) and (72)–(77), PDF pp. 29–30 — is not here. The passage from those equations to the
hypothesis (108) also uses (84) (PDF p. 30) and (97)–(100) (PDF p. 32).); a gauge transformation is
a unit-valued function, not shown unitary; (π3) is NOT proved: the instance is a REDUCTION on
(1.71), in the form `0 ≤ λₘ ≤ a ρᵐ`, `0 ≤ ρ < 1`, with the constant `exp (2 e^a a / (1 − ρ)) − 1` in
place of `16dB₁(α₀ + α₁)` and the bound (1.70) in exponential and product form
(`ChartGaugeLogBound`).

* `existsUnique_and_norm_le_of_properties`: the argument of (1.71)–(1.73) over (π1), (π2) and the
  level bounds, for any type of gauges, any conditions and any averages.
* `existsUnique_determination_chartGaugeLevel`: (π1) at the average of CMP 98 — exactly one
  gauge transformation of the finest level has (81) and (108) for its averages, the gauge of
  (106).
* `existsUnique_determination_and_norm_le_of_geometric`: the instance — the unique gauge and its
  averages on every level `i ≤ K` are within `exp (2 e^a a / (1 − ρ)) − 1` of `1`, a REDUCTION on
  (1.71).
* Witness: `existsUnique_determination_and_norm_le_of_geometric_self` — the instance at its own
  data `W = W₀`, `λ = 0`, `a = ρ = 0`: the constant is `0` and the unique gauge is `1`.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family `W₀` of unitary level fields; the tier names its use. A
REDUCTION, NOT counted as CMP 99a (1.72) or (1.73). Premise, named first: (1.71) (PDF p. 88) in the
form `0 ≤ λₘ ≤ a ρᵐ`, `0 ≤ ρ < 1`, for bounds `λₘ` of the local logarithms of the relative contour
variables of level `m + 1` (`m = 0` the coarsest blocks; the print: `m = j − 1 − n`, `ρ = L⁻¹`, `a =
4dB₁(α₀ + α₁)`, 'for α₀ + α₁ sufficiently small'), together with `exp (log r) = r`. The premise is a
hypothesis; it is not proved here. Conclusion: the constant `exp (2 e^a a / (1 − ρ)) − 1`, uniform
in the level and the depth (`a`, `ρ` are bound before the level); it is NOT the print's
`8dB₁(α₀+α₁)/(1 − L⁻¹) ≤ 16dB₁(α₀+α₁)` (equal to first order in `a`, not linear in `a`). The
hypotheses are over all levels `m` and all blocks; a tower of depth `K` satisfies them after
extension by the background above `K`. Otherwise as label RV142-a. A logical wrapper: the bound
(1.70), (π1) and the level bounds are hypotheses; no transport, average or gauge enters; it is not a
statement over a covariant block transport (`W(V)(y, y) = 1`, `W(V^u)(y, x) = u(y) W(V)(y, x)
u(x)⁻¹`). **The argument of CMP 99a (1.71)–(1.73) over the properties it uses**, at any average: let
`C` be the conditions on a gauge (at the print's average (1.68) and the axial gauge), `P v i x` the
averages of a gauge `v` on the levels `i` with `S i`. If (π1) exactly one gauge satisfies `C`, (π2)
every gauge satisfying `C` has the bound (1.70) in product form, `‖P v i x − 1‖ ≤ ∏_{m<i} (1 + 2
(e^{λₘ} − 1)) − 1`, and the level bounds (1.71) hold in the form `0 ≤ λₘ ≤ a ρᵐ`, `0 ≤ ρ < 1`, then
exactly one gauge satisfies `C`, and its averages are within `exp (2 e^a a / (1 − ρ)) − 1` of `1` on
every level with `S i`, uniformly in the depth. A REDUCTION: (π1), (π2) and (1.71) are hypotheses.
Weaker than the print: the constant (the print's `2 a / (1 − ρ)` to first order). -/
theorem existsUnique_and_norm_le_of_properties {G : Type*} {X : ℕ → Type*} (C : G → Prop)
    (S : ℕ → Prop) (P : G → (i : ℕ) → X i → Aˣ) {lam : ℕ → ℝ} {a ρ : ℝ}
    (hπ1 : ∃! v, C v)
    (hπ2 : ∀ v, C v → ∀ i, S i → ∀ x : X i,
      ‖(P v i x : A) - 1‖ ≤ ∏ m ∈ Finset.range i, (1 + 2 * (Real.exp (lam m) - 1)) - 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hlam0 : ∀ m, 0 ≤ lam m) (hlam171 : ∀ m, lam m ≤ a * ρ ^ m) :
    ∃! v, C v ∧ ∀ i, S i → ∀ x : X i,
      ‖(P v i x : A) - 1‖ ≤ Real.exp (2 * Real.exp a * a / (1 - ρ)) - 1 := by
  obtain ⟨v, hv, huniq⟩ := hπ1
  exact ⟨v, ⟨hv, fun i hi x ↦ (hπ2 v hv i hi x).trans
    (prod_one_add_two_mul_exp_sub_one_le_of_geometric hρ0 hρ1 hlam0 hlam171 i)⟩,
    fun w hw ↦ huniq w hw.1⟩

section Tower

variable {L N : ℕ} [NeZero L] [NeZero N] (o : List ι)
  {W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family `W₀` of unitary level fields; the tier names its use. A THEOREM,
certified on its statement and binders. NOT the print's 'u₁ is determined uniquely in terms of U₁
and is given by (106)' (CMP 99a PDF p. 88) in configuration form. Existence and uniqueness are for
the DERIVED system — (81) on the coarsest level and (108) on every level (CMP 98 PDF pp. 30, 33; in
the print (108) is a consequence of (106)) — among UNIT-valued functions `v` of the finest level;
the solution is the formula (106) (ChartGaugeUniqueness:113, :152, :175) and is not shown unitary.
Not here: the axial gauge (64), (66), (67) of the configuration `U₁^{v}` and the step from it to the
equations for `v` — the covariance (70)–(71) of the averages and (72)–(77), PDF pp. 29–30. The
passage from those equations to the hypothesis (108) also uses (84) (PDF p. 30) and (97)–(100) (PDF
p. 32). (88) is the law (70)–(71) at order `k`, written after the determination (PDF p. 31). The
whole torus, where the conditions (1.68) are READ as (81) on the coarsest level; no average of
fields; one axial word per offset; no smallness hypothesis. Here a gauge transformation is a
unit-valued function of the finest level (values in `Aˣ`); it is not shown unitary. At the average
of CMP 98 (one axial word per offset), at which CMP 99a Theorem 4 is stated. **(π1): existence and
uniqueness of the gauge of (106)** (CMP 98 (64)–(87), (106)–(108); CMP 99a, PDF p. 88: "`u₁` is
determined uniquely in terms of `U₁` and is given by (106)"): on the whole torus, exactly one gauge
transformation `v` of the finest level has average `1` on the coarsest level (81) and averages with
the relative transports (108) of the fields `W` on every level; it is
`chartGaugeLevel A L N o W₀ W K`. Weaker than the print: the whole torus; (108), in the print a
consequence of (106) (CMP 98 PDF p. 33), in the place of the axial gauge (64), (66), (67) of
`U₁^{v}`. -/
theorem existsUnique_determination_chartGaugeLevel (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (K : ℕ) :
    ∃! v : (ι → ZMod (towerSize L N K)) → Aˣ,
      finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
          (fun j ↦ Unitary.toUnits ∘ W₀ j) 0 v = 1 ∧
        ∀ i, i < K → ∀ z : ι → ZMod (towerSize L N i), ∀ q ∈ blockOffsets (ι := ι) L,
          relTransport (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1)
              (Unitary.toUnits ∘ W₀ (i + 1))
              (finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
                (fun j ↦ Unitary.toUnits ∘ W₀ j) (i + 1) v)
              (torusBlockCenter L (towerSize L N i) z) (axialWord o q) =
            Unitary.toUnits
              (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W (i + 1))
                  (torusBlockCenter L (towerSize L N i) z) (axialWord o q) *
                (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W₀ (i + 1))
                  (torusBlockCenter L (towerSize L N i) z) (axialWord o q))⁻¹) :=
  ⟨chartGaugeLevel A L N o W₀ W K, chartGaugeLevel_satisfies_determination_hypotheses o ho ho' K,
    fun v hv ↦ eq_chartGaugeLevel_of_relTransport o ho ho' v hv.1 hv.2⟩

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family `W₀` of unitary level fields; the tier names its use. A
REDUCTION, NOT counted as CMP 99a (1.72) or (1.73). Premise, named first: (1.71) (PDF p. 88) in the
form `0 ≤ λₘ ≤ a ρᵐ`, `0 ≤ ρ < 1`, for bounds `λₘ` of the local logarithms of the relative contour
variables of level `m + 1` (`m = 0` the coarsest blocks; the print: `m = j − 1 − n`, `ρ = L⁻¹`,
`a = 4dB₁(α₀ + α₁)`, 'for α₀ + α₁ sufficiently small'), together with `exp (log r) = r`. The premise
is a hypothesis; it is not proved here. Conclusion: the constant `exp (2 e^a a / (1 − ρ)) − 1`,
uniform in the level and the depth (`a`, `ρ` are bound before the level); it is NOT the print's
`8dB₁(α₀+α₁)/(1 − L⁻¹) ≤ 16dB₁(α₀+α₁)` (equal to first order in `a`, not linear in `a`). The
hypotheses are over all levels `m` and all blocks; a tower of depth `K` satisfies them after
extension by the background above `K`. Otherwise as label RV142-a. A THEOREM, certified on its
statement and binders. NOT the print's 'u₁ is determined uniquely in terms of U₁ and is given by
(106)' (CMP 99a PDF p. 88) in configuration form. Existence and uniqueness are for the DERIVED
system — (81) on the coarsest level and (108) on every level (CMP 98 PDF pp. 30, 33; in the print
(108) is a consequence of (106)) — among UNIT-valued functions `v` of the finest level; the solution
is the formula (106) (ChartGaugeUniqueness:113, :152, :175) and is not shown unitary. Not here: the
axial gauge (64), (66), (67) of the configuration `U₁^{v}` and the step from it to the equations for
`v` — the covariance (70)–(71) of the averages and (72)–(77), PDF pp. 29–30. The passage from those
equations to the hypothesis (108) also uses (84) (PDF p. 30) and (97)–(100) (PDF p. 32). (88) is the
law (70)–(71) at order `k`, written after the determination (PDF p. 31). The whole torus, where the
conditions (1.68) are READ as (81) on the coarsest level; no average of fields; one axial word per
offset; no smallness hypothesis. Here a gauge transformation is a unit-valued function of the finest
level (values in `Aˣ`); it is not shown unitary. At the average of CMP 98 (one axial word per
offset), at which CMP 99a Theorem 4 is stated. **CMP 99a (1.72)–(1.73) at the gauge of (106), with
(π1) and (π2) proved: a REDUCTION on (1.71)**. The instance of
`existsUnique_and_norm_le_of_properties` with (π1) `existsUnique_determination_chartGaugeLevel` and
(π2) the bound (1.70) for the averages
(`norm_finestGaugeTransformAverage_chartGaugeLevel_sub_one_le_of_localLog`). Premise: (1.71) in the
form `0 ≤ λₘ ≤ a ρᵐ`, `0 ≤ ρ < 1`, for bounds `λₘ` of the logarithms of the relative contour
variables of level `m + 1` with `exp (log r) = r`. Conclusion: exactly one gauge `v` of the finest
level has (81) and (108), and its averages on every level `i ≤ K` (on level `K`, `v` itself: (1.72);
below, (1.73)) are within `exp (2 e^a a / (1 − ρ)) − 1` of `1`. Weaker than the print: the whole
torus; (108) for the axial gauge; the constant; (1.71) is a premise. -/
theorem existsUnique_determination_and_norm_le_of_geometric (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (K : ℕ) {lam : ℕ → ℝ} {a ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hlam0 : ∀ m, 0 ≤ lam m)
    (hlam171 : ∀ m, lam m ≤ a * ρ ^ m)
    (r : (m : ℕ) → (ι → ZMod (towerSize L N m)) → (ι → ℤ) → unitary A)
    (hr : ∀ m z q, r m z q =
      pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q) *
        (pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W₀ (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q))⁻¹)
    (hexp : ∀ m z, ∀ q ∈ blockOffsets (ι := ι) L,
      NormedSpace.exp (localLog ℂ A (r m z q : A)) = r m z q)
    (hlam : ∀ m z, ∀ q ∈ blockOffsets (ι := ι) L, ‖localLog ℂ A (r m z q : A)‖ ≤ lam m) :
    ∃! v : (ι → ZMod (towerSize L N K)) → Aˣ,
      (finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
          (fun j ↦ Unitary.toUnits ∘ W₀ j) 0 v = 1 ∧
        ∀ i, i < K → ∀ z : ι → ZMod (towerSize L N i), ∀ q ∈ blockOffsets (ι := ι) L,
          relTransport (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1)
              (Unitary.toUnits ∘ W₀ (i + 1))
              (finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
                (fun j ↦ Unitary.toUnits ∘ W₀ j) (i + 1) v)
              (torusBlockCenter L (towerSize L N i) z) (axialWord o q) =
            Unitary.toUnits
              (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W (i + 1))
                  (torusBlockCenter L (towerSize L N i) z) (axialWord o q) *
                (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W₀ (i + 1))
                  (torusBlockCenter L (towerSize L N i) z) (axialWord o q))⁻¹)) ∧
        ∀ i, i ≤ K → ∀ x : ι → ZMod (towerSize L N i),
          ‖(finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
              (fun j ↦ Unitary.toUnits ∘ W₀ j) i v x : A) - 1‖ ≤
            Real.exp (2 * Real.exp a * a / (1 - ρ)) - 1 := by
  refine existsUnique_and_norm_le_of_properties (X := fun i ↦ ι → ZMod (towerSize L N i)) _
    (fun i ↦ i ≤ K)
    (fun v i x ↦ finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
      (fun j ↦ Unitary.toUnits ∘ W₀ j) i v x)
    (existsUnique_determination_chartGaugeLevel o ho ho' K) ?_ hρ0 hρ1 hlam0 hlam171
  intro v hv i hi x
  rw [eq_chartGaugeLevel_of_relTransport o ho ho' v hv.1 hv.2]
  exact norm_finestGaugeTransformAverage_chartGaugeLevel_sub_one_le_of_localLog o ho ho' lam r hr
    hexp hlam hi x

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family `W₀` of unitary level fields; the tier names its use. An
APPLICATION of :118 at the TRIVIAL datum only. It does not show a field with non-zero logarithms, a
level bound `a ≠ 0`, or any non-zero value of the bound: at `W = W₀`, `λ = 0`, `a = ρ = 0` the
conclusion is `0 ≤ 0` and the gauge is `1`. A witness at a non-trivial datum is owed. At the average
of CMP 98 (one axial word per offset), at which CMP 99a Theorem 4 is stated. **Witness: the instance
at its own data** — `existsUnique_determination_and_norm_le_of_geometric` applied at `W = W₀`, `λ =
0`, `a = ρ = 0`, the relative contour variables `1`: its premises hold, its constant `exp (2 e⁰ · 0
/ (1 − 0)) − 1` is `0`, and the unique gauge is `1`. It does not show a field with nontrivial
logarithms, nor a nonzero level bound `a`. -/
theorem existsUnique_determination_and_norm_le_of_geometric_self (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (K : ℕ) :
    (∃! v : (ι → ZMod (towerSize L N K)) → Aˣ,
      (finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
          (fun j ↦ Unitary.toUnits ∘ W₀ j) 0 v = 1 ∧
        ∀ i, i < K → ∀ z : ι → ZMod (towerSize L N i), ∀ q ∈ blockOffsets (ι := ι) L,
          relTransport (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1)
              (Unitary.toUnits ∘ W₀ (i + 1))
              (finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
                (fun j ↦ Unitary.toUnits ∘ W₀ j) (i + 1) v)
              (torusBlockCenter L (towerSize L N i) z) (axialWord o q) =
            Unitary.toUnits
              (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W₀ (i + 1))
                  (torusBlockCenter L (towerSize L N i) z) (axialWord o q) *
                (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W₀ (i + 1))
                  (torusBlockCenter L (towerSize L N i) z) (axialWord o q))⁻¹)) ∧
        ∀ i, i ≤ K → ∀ x : ι → ZMod (towerSize L N i),
          ‖(finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
              (fun j ↦ Unitary.toUnits ∘ W₀ j) i v x : A) - 1‖ ≤
            Real.exp (2 * Real.exp 0 * 0 / (1 - 0)) - 1) ∧
      Real.exp (2 * Real.exp 0 * 0 / (1 - 0)) - 1 = 0 ∧
      chartGaugeLevel A L N o W₀ W₀ K = 1 := by
  have hlog1 : localLog ℂ A (1 : A) = 0 := (localLog_spec ℂ A).2.1
  refine ⟨existsUnique_determination_and_norm_le_of_geometric (W₀ := W₀) (W := W₀) o ho ho' K
      (lam := 0) (a := 0) (ρ := 0) le_rfl zero_lt_one (fun _ ↦ by simp) (fun _ ↦ by simp)
      (fun m z q ↦
        pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W₀ (m + 1))
            (torusBlockCenter L (towerSize L N m) z) (axialWord o q) *
          (pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1) (W₀ (m + 1))
            (torusBlockCenter L (towerSize L N m) z) (axialWord o q))⁻¹)
      (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ by simp [hlog1]) (fun _ _ _ _ ↦ by simp [hlog1]),
    by simp, chartGaugeLevel_self o K⟩

end Tower

end LatticeGauge
