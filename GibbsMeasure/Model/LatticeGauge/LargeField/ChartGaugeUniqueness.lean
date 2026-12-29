/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeTransform

/-!
# The gauge transformation of CMP 98 (106) is determined by its averages

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The step proved here uses no regularity of the backgrounds: it holds at every family `W₀` of
unitary backgrounds of the levels.

T. Bałaban, CMP 99 (1985), 75 (CMP 99a), the proof of Theorem 4, PDF p. 88: "From (64)–(87) of
[3] it follows that `u₁` is determined uniquely in terms of `U₁` and is given by (106)"; [3] is
CMP 98 (1985), 17, §C, (78)–(81), (106)–(108) (extract). The formula (106) is on the carrier
(`chartGaugeLevel`, `chartGaugeLevel_eq_prod`), with its averages (107) and the relative
transports (108). This file proves the uniqueness half.

**Weaker than the print, said first.** The whole torus only: the constraints (1.29) are then the
condition (81) on the coarsest level (`Λ_j = ∅` for `j < k`). Single axial words (CMP 98 (52)), as
in the print; the chart of the new averages built on the contour families of (0.4) is not this
object, and with the logarithmic averages over the contour family as written the gauge has no closed
form of this kind (over a block transport with `W(V)(y, y) = 1` it has:
`existsUnique_chartGaugeLevelOf`). The axial gauge of `U₁^{u}` enters through (108), taken as a
hypothesis on the averages of the gauge transformation: in the print (108) is a consequence of the
formula (106) (CMP 98 PDF p. 33); the step from the axial gauge (64), (66), (67) of the
configuration to equations for the gauge — the covariance (70)–(71) and (72)–(77), PDF pp. 29–30 —
is not here. The passage from those equations to the hypothesis (108) also uses (84) (PDF p. 30) and
(97)–(100) (PDF p. 32).

* `eq_of_relTransport_eq_of_gaugeTransformAverage_eq`: on one level, two gauge transformations
  with the same relative transports from the block centres along the axial words and the same
  one-step averages (CMP 98 (78)) are equal.
* `finestGaugeTransformAverage_eq_chartGaugeLevel`: **the determination (CMP 98 (64)–(87))** — a
  gauge transformation `v` of the finest level whose average on the coarsest level is `1` (81) and
  whose averages satisfy (108) on every level has the averages of (106) on every level.
* `eq_chartGaugeLevel_of_relTransport`: so `v` is the gauge of (106).
* Witness: `chartGaugeLevel_satisfies_determination_hypotheses`: the gauge of (106) satisfies
  both hypotheses, at every family of fields and backgrounds (so they are not vacuous).
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-! ### One level -/

section Block

variable (L : ℕ) (o : List ι) {M : ℕ} [NeZero L] [NeZero M]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed
(this step uses no regularity of the backgrounds). **One level of the determination** (CMP 98
(78), (108)): at the background `V`, two gauge transformations with the same relative transports
from every block centre along the axial words of the offsets, and the same one-step averages
with one axial word per offset, are equal. -/
theorem eq_of_relTransport_eq_of_gaugeTransformAverage_eq (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (V : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) {v w : (ι → ZMod (L * M)) → Aˣ}
    (hrel : ∀ z : ι → ZMod M, ∀ q ∈ blockOffsets (ι := ι) L,
      relTransport (Pi.single · 1) V v (torusBlockCenter L M z) (axialWord o q) =
        relTransport (Pi.single · 1) V w (torusBlockCenter L M z) (axialWord o q))
    (havg : ∀ z : ι → ZMod M, gaugeTransformAverage (fun q ↦ {axialWord o q}) L M V v z =
      gaugeTransformAverage (fun q ↦ {axialWord o q}) L M V w z) :
    v = w := by
  have hlog : ∀ z : ι → ZMod M,
      gaugeTransformAverageLog (fun q ↦ {axialWord o q}) L M V v z =
        gaugeTransformAverageLog (fun q ↦ {axialWord o q}) L M V w z := by
    intro z
    unfold gaugeTransformAverageLog contourAverage
    refine Finset.sum_congr rfl fun q hq ↦ congrArg _ (Finset.sum_congr rfl fun Γ hΓ ↦ ?_)
    rw [Finset.mem_singleton.1 hΓ]
    beta_reduce
    rw [hrel z q hq]
  have hc : ∀ z : ι → ZMod M, v (torusBlockCenter L M z) = w (torusBlockCenter L M z) := by
    intro z
    have h := havg z
    rw [gaugeTransformAverage, gaugeTransformAverage, hlog z] at h
    exact mul_right_cancel h
  funext x
  have hq : torusBlockOffset L M x ∈ blockOffsets (ι := ι) L :=
    mem_blockOffsets.2 (torusBlockOffset_mem_box x)
  have hend : pathEnd (Pi.single · (1 : ZMod (L * M)))
      (torusBlockCenter L M (torusBlockIndex L M x)) (axialWord o (torusBlockOffset L M x)) =
        x := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
    exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset x
  have h := hrel (torusBlockIndex L M x) (torusBlockOffset L M x) hq
  unfold relTransport at h
  rw [hend, hc (torusBlockIndex L M x)] at h
  exact mul_left_cancel (mul_right_cancel h)

end Block

/-! ### The levels of the tower -/

section Tower

variable {L N : ℕ} [NeZero L] [NeZero N] (o : List ι)
  {W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A THEOREM, certified on its statement and binders (proofs not read). The uniqueness half of 'u₁ is
determined uniquely in terms of U₁ and is given by (106)' (CMP 99a PDF p. 88; CMP 98 (81),
(106)–(108), PDF pp. 30–33), as a REDUCTION: the hypothesis (108) on the averages of `v` is, in the
print, a consequence of the formula (106) (CMP 98 PDF p. 33); it is taken here in the place of the
axial gauge (64), (66), (67) of `U₁^{v}`, and the step from that gauge to equations for `v` — the
covariance (70)–(71) and (72)–(77), PDF pp. 29–30 — is not here. The passage from those equations to
the hypothesis (108) also uses (84) (PDF p. 30) and (97)–(100) (PDF p. 32). No average of fields
enters: `W₀`, `W` are arbitrary families of unitary fields of the levels. One axial word per offset
(the print's contours). The whole torus: (1.29) is (81) on the coarsest level. Witness of the
hypotheses: the gauge of (106) itself, at every `W₀`, `W`. At the flat background (U₀ = 1), the §F
use of CMP 102b; the regular-background form is owed (this step uses no regularity of the
backgrounds). **The determination of the gauge transformation by its averages** (CMP 98 (64)–(87),
as used in the proof of CMP 99a Theorem 4, PDF p. 88: "`u₁` is determined uniquely in terms of `U₁`
and is given by (106)"). On the whole torus, with one axial word per offset: if the average of `v`
on the coarsest level is `1` (CMP 98 (81), the constraints (1.29) of the whole torus) and the
averages of `v` have, on every level `i + 1 ≤ K`, the relative transports (108) of the fields `W`,
then the average of `v` on every level `i ≤ K` is `P_i` of (106) (`chartGaugeLevel`). Weaker than
the print: the whole torus; (108) is a hypothesis, in the print a consequence of (106) (CMP 98 PDF
p. 33). -/
theorem finestGaugeTransformAverage_eq_chartGaugeLevel (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {K : ℕ} (v : (ι → ZMod (towerSize L N K)) → Aˣ)
    (h81 : finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
      (fun j ↦ Unitary.toUnits ∘ W₀ j) 0 v = 1)
    (h108 : ∀ i, i < K → ∀ z : ι → ZMod (towerSize L N i), ∀ q ∈ blockOffsets (ι := ι) L,
      relTransport (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1)
          (Unitary.toUnits ∘ W₀ (i + 1))
          (finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
            (fun j ↦ Unitary.toUnits ∘ W₀ j) (i + 1) v)
          (torusBlockCenter L (towerSize L N i) z) (axialWord o q) =
        Unitary.toUnits
          (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W (i + 1))
              (torusBlockCenter L (towerSize L N i) z) (axialWord o q) *
            (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W₀ (i + 1))
              (torusBlockCenter L (towerSize L N i) z) (axialWord o q))⁻¹)) :
    ∀ i ≤ K, finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
      (fun j ↦ Unitary.toUnits ∘ W₀ j) i v = chartGaugeLevel A L N o W₀ W i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [h81]
    exact funext fun x ↦ (chartGaugeLevel_zero (W₀ := W₀) (W := W) o x).symm
  | succ i ih =>
    intro hi
    refine eq_of_relTransport_eq_of_gaugeTransformAverage_eq (M := towerSize L N i) L o ho ho'
      (Unitary.toUnits ∘ W₀ (i + 1)) (fun z q hq ↦ ?_) (fun z ↦ ?_)
    · rw [h108 i (by omega) z q hq, relTransport_chartGaugeLevel o ho ho' i z hq]
    · have h1 := congrFun (finestGaugeTransformAverage_succ (F := fun q ↦ {axialWord o q})
        (fun j ↦ Unitary.toUnits ∘ W₀ j) hi v) z
      rw [ih (by omega)] at h1
      rw [gaugeTransformAverage_chartGaugeLevel o ho ho' i z]
      exact h1.symm

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A THEOREM, certified on its statement and binders (proofs not read). The uniqueness half of 'u₁ is
determined uniquely in terms of U₁ and is given by (106)' (CMP 99a PDF p. 88; CMP 98 (81),
(106)–(108), PDF pp. 30–33), as a REDUCTION: the hypothesis (108) on the averages of `v` is, in the
print, a consequence of the formula (106) (CMP 98 PDF p. 33); it is taken here in the place of the
axial gauge (64), (66), (67) of `U₁^{v}`, and the step from that gauge to equations for `v` — the
covariance (70)–(71) and (72)–(77), PDF pp. 29–30 — is not here. The passage from those equations to
the hypothesis (108) also uses (84) (PDF p. 30) and (97)–(100) (PDF p. 32). No average of fields
enters: `W₀`, `W` are arbitrary families of unitary fields of the levels. One axial word per offset
(the print's contours). The whole torus: (1.29) is (81) on the coarsest level. Witness of the
hypotheses: the gauge of (106) itself, at every `W₀`, `W`. At the flat background (U₀ = 1), the §F
use of CMP 102b; the regular-background form is owed (this step uses no regularity of the
backgrounds). **The gauge transformation of the finest level is the gauge of (106)** (CMP 98
(64)–(87)): under the hypotheses of `finestGaugeTransformAverage_eq_chartGaugeLevel` (the whole
torus, (81), (108) for the averages of `v`), `v = P_K`. -/
theorem eq_chartGaugeLevel_of_relTransport (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {K : ℕ} (v : (ι → ZMod (towerSize L N K)) → Aˣ)
    (h81 : finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
      (fun j ↦ Unitary.toUnits ∘ W₀ j) 0 v = 1)
    (h108 : ∀ i, i < K → ∀ z : ι → ZMod (towerSize L N i), ∀ q ∈ blockOffsets (ι := ι) L,
      relTransport (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1)
          (Unitary.toUnits ∘ W₀ (i + 1))
          (finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
            (fun j ↦ Unitary.toUnits ∘ W₀ j) (i + 1) v)
          (torusBlockCenter L (towerSize L N i) z) (axialWord o q) =
        Unitary.toUnits
          (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W (i + 1))
              (torusBlockCenter L (towerSize L N i) z) (axialWord o q) *
            (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W₀ (i + 1))
              (torusBlockCenter L (towerSize L N i) z) (axialWord o q))⁻¹)) :
    v = chartGaugeLevel A L N o W₀ W K := by
  have h := finestGaugeTransformAverage_eq_chartGaugeLevel o ho ho' v h81 h108 K le_rfl
  rwa [finestGaugeTransformAverage_self] at h

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed
(this step uses no regularity of the backgrounds). **Witness: the hypotheses of the
determination are not vacuous** — the gauge of (106) itself satisfies (81) and (108), at every
family of fields `W` and unitary backgrounds `W₀` (CMP 98 (81), (107), (108)). -/
theorem chartGaugeLevel_satisfies_determination_hypotheses (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (K : ℕ) :
    finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
        (fun j ↦ Unitary.toUnits ∘ W₀ j) 0 (chartGaugeLevel A L N o W₀ W K) = 1 ∧
      ∀ i, i < K → ∀ z : ι → ZMod (towerSize L N i), ∀ q ∈ blockOffsets (ι := ι) L,
        relTransport (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1)
            (Unitary.toUnits ∘ W₀ (i + 1))
            (finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
              (fun j ↦ Unitary.toUnits ∘ W₀ j) (i + 1) (chartGaugeLevel A L N o W₀ W K))
            (torusBlockCenter L (towerSize L N i) z) (axialWord o q) =
          Unitary.toUnits
            (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W (i + 1))
                (torusBlockCenter L (towerSize L N i) z) (axialWord o q) *
              (pathHolonomy (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1) (W₀ (i + 1))
                (torusBlockCenter L (towerSize L N i) z) (axialWord o q))⁻¹) := by
  refine ⟨finestGaugeTransformAverage_chartGaugeLevel_zero o ho ho' K, fun i hi z q hq ↦ ?_⟩
  rw [finestGaugeTransformAverage_chartGaugeLevel o ho ho' (by omega : i + 1 ≤ K)]
  exact relTransport_chartGaugeLevel o ho ho' i z hq

end Tower

end LatticeGauge
