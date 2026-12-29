/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.RegularCoefficient
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalizedHessianBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.UsableNorm

/-!
# The amplitude bound of the regular coefficient

YM3_main.tex @5d883a6, Proposition II-147-20, eq:real-progression-coefficient (L43828–43832):
`|e_j| ≤ C_am r_α⁻² E₀ ≤ B♯`, the first inequality being II-56-86 (eq:coefficient-amplitude,
II-56-18, L42752–42792) at the regular companion with `𝒜 = E₀`, the usable radius `r_α` of
II-17-20 and decay rate `κ + 1`.

`abs_regularCoefficient_le` is the **reduction of the first inequality of (7.2)** at the actual
objects — the regular coefficient `regularCoefficient D j p` (the coupling increment of the
localised Hessian of `regularCompanion` at the Pauli basis and the infinite free response
`freeResponseInfinite`) — to two estimates on those same objects:

* the core estimate: on every wall-connected domain `X ∋ cubeOf M z`, the reading
  `v ↦ Ê^{(j+1)}(X, P[v], z - h_M)` is analytic and bounded by `𝒜 e^{-κ d_j(X)}` on the ball
  `p_X v < r` of a seminorm `p_X` of `𝔙(X)`, `d_j = latticeEdgeSize` the source's edge size (the
  source: eq:coefficient-common-size, II-144-27 on the usable ball of II-17-20, `p_X = ‖·‖_X`);
* the response decay `p_X(𝔥_X(t_a δ_c)) ≤ C_𝖧 e^{-δ cubeDist(c, X)}` (the source: II-56-6).

The rate hypothesis is the source's `κ ≥ κ_am = 4 log 9216 + 9` (II-56-86, L42717): the domain
sums run at the source's rate (II-18-27/29, `tsum_exp_neg_mul_latticeEdgeSize_le`). The two
estimates are owed (Divergences row YM3-STEP-PROGRAMME), together with the second inequality
`C_am r_α⁻² E₀ ≤ B♯` (the choice eq:real-progression-constants, L43747–43751, an admission
condition on `D.incrementBound`) and the identification `e_j = 𝖼𝖿(Ê^{(j)})` (II-129-75, which
needs the isometry covariance of the companion). The auxiliary rate `m` is any number with
`0 < m ≤ δ/M` and `3 m M ≤ κ/4`. Off the admitted prefixes the coefficient is `0` and the bound is
trivial.

`abs_regularCoefficient_le_usableNorm` is the instance at the source's usable norm
`p_X = ‖·‖_X` of L42678–42682 (`usableNorm`), with the response decay derived from the three
pointwise bounds II-56-6 on the actual kernel `freeResponseKernel` at level `j + 1`
(`usableNorm_responsePair_le`; rate `δ_𝖧 M / 3` in the cube distance).

`abs_regularCoefficient_le_incrementBound` is the whole of (7.2) at the construction data: with
`𝒜 = E₀` and the rate `κ + 1` of II-144-27 on the admitted prefixes, the source's choice
`B♯ ≥ C_am r_α⁻² E₀` (eq:real-progression-constants, L43747–43751: a condition on the chosen
`D.incrementBound`, not a field; `C_am` at the response constants `C_𝖧, δ_𝖧` of II-56-6, `r_α` the
usable radius of the core estimate) gives `|e_j| ≤ B♯` on every prefix — the premise `hcoef` of
the first-passage arithmetic. `incrementBound_admission_witness`: the choice is always possible.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- **Reduction of the first inequality of (7.2)** (eq:real-progression-coefficient,
L43828–43832; II-56-86 at the regular companion, L42705–42792): for `κ ≥ κ_am = 4 log 9216 + 9`,
under the core estimate of the regular companion on the `p_X`-balls of radius `r` with bound
`𝒜 e^{-κ d_j(X)}` (the source's edge size) and the cube-distance decay of the free-response
directions, `|e_j| ≤ C_am r⁻² 𝒜`, `C_am = coefficientAmplitudeConstant`. The two estimates are
owed at the actual objects (YM3-STEP-PROGRAMME). -/
theorem abs_regularCoefficient_le (D : ConstructionData (Fin 3) (Fin 2)) [NeZero D.L]
    (j : ℕ) (p : Prefix j)
    (pX : (X : Finset (Fin 3 → ℤ)) →
      Seminorm ℂ (IncidentPairSpace (ι := Fin 3) (Fin 2) D.L D.M (j + 1) X))
    {r 𝒜 κa CH δ m : ℝ} (hr : 0 < r) (h𝒜 : 0 ≤ 𝒜) (hm : 0 < m) (hmδ : m ≤ δ / D.M)
    (hmA : m * (D.M * 3) ≤ κa / 4) (hκ : 4 * Real.log 9216 + 9 ≤ κa)
    (hf : ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      ∀ v, pX X v < r →
        AnalyticAt ℂ (fun v : IncidentPairSpace (ι := Fin 3) (Fin 2) D.L D.M (j + 1) X ↦
          regularCompanion D Matrix.pauliTracelessBasis j p X
            (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ)) (trivialPairChart D.L D.M (j + 1) X v)) v)
    (hA : ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      ∀ v, pX X v < r →
        ‖regularCompanion D Matrix.pauliTracelessBasis j p X
            (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ)) (trivialPairChart D.L D.M (j + 1) X v)‖ ≤
          𝒜 * Real.exp (-κa * latticeEdgeSize X))
    (hH : ∀ (X : Finset (Fin 3 → ℤ)) (c : LatticeLink (Fin 3 → ℤ) (Fin 3)) (a : Fin 3),
      pX X (responsePair D.L D.M (j + 1) X (freeResponseInfinite D (j + 1))
        (Pi.single c (colourVector Matrix.pauliTracelessBasis a))) ≤
          CH * Real.exp (-δ * cubeDist D.M c X)) :
    |regularCoefficient D j p| ≤ coefficientAmplitudeConstant (Fin 3) D.M CH m / r ^ 2 * 𝒜 := by
  classical
  by_cases hp : AdmissiblePrefix (D.L : ℝ) D.incrementBound (D.γ⁻¹ ^ 2) j p
  · rw [regularCoefficient_of_admissible D hp]
    have hM : 0 < D.M := pow_pos (Nat.pos_of_ne_zero (NeZero.ne D.L)) _
    have hmA' : m * (D.M * (Fintype.card (Fin 3) : ℕ)) ≤ κa / 4 := by
      simpa only [Fintype.card_fin, Nat.cast_ofNat] using hmA
    have hκ' : Real.log (2 * ((2 * Fintype.card (Fin 3)) ^ 2 * 2 ^ 2 ^ Fintype.card (Fin 3))) ≤
        κa / 2 := by
      have h18 : Real.log 18432 = Real.log 2 + Real.log 9216 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have h2 : Real.log 2 ≤ Real.log 9216 := Real.log_le_log (by norm_num) (by norm_num)
      have h0 : 0 ≤ Real.log 9216 := Real.log_nonneg (by norm_num)
      norm_num only [Fintype.card_fin]
      linarith
    exact abs_couplingIncrement_localizedHessianOfPointed_le hM pX hr h𝒜 hm hmδ hmA' hκ' hf hA
      hH 0 1
  · rw [regularCoefficient_of_not D hp, abs_zero]
    have := coefficientAmplitudeConstant_nonneg (Fin 3) D.M CH m
    positivity

/-- **Reduction of the first inequality of (7.2) at the source's usable norm**
(eq:real-progression-coefficient, L43828–43832; II-56-86, L42705–42792; the usable norm
L42678–42682; II-56-6, L42660–42669): for `κ ≥ κ_am = 4 log 9216 + 9`, if the reading of the
regular companion is analytic and bounded by `𝒜 e^{-κ d_j(X)}` on the `‖·‖_X`-balls of radius
`r` of every wall-connected domain, and the actual kernel of the infinite free response at level
`j + 1` obeys the three pointwise bounds of II-56-6 with `C_𝖧 ≥ 0`, `δ_𝖧` (the third at the
source's `Dᵀ D = fineCurlTranspose ∘ fineCurl`), then `|e_j| ≤ C_am r⁻² 𝒜` with
`C_am = coefficientAmplitudeConstant (Fin 3) M (T C_𝖧 e^{δ_𝖧 (2M + 1)}) m`, `T = ∑_a |t_a|`,
for every `0 < m ≤ δ_𝖧 / 3` with `3 m M ≤ κ/4`. The core estimate and II-56-6 are owed at the
actual objects (YM3-STEP-PROGRAMME). -/
theorem abs_regularCoefficient_le_usableNorm (D : ConstructionData (Fin 3) (Fin 2)) [NeZero D.L]
    (j : ℕ) (p : Prefix j) {r 𝒜 κa CH δH m : ℝ} (hr : 0 < r) (h𝒜 : 0 ≤ 𝒜) (hCH : 0 ≤ CH)
    (hm : 0 < m) (hmδ : m ≤ δH / 3) (hmA : m * (D.M * 3) ≤ κa / 4)
    (hκ : 4 * Real.log 9216 + 9 ≤ κa)
    (hf : ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      ∀ v, usableNorm (Fin 2) D.L D.M (j + 1) X v < r →
        AnalyticAt ℂ (fun v : IncidentPairSpace (ι := Fin 3) (Fin 2) D.L D.M (j + 1) X ↦
          regularCompanion D Matrix.pauliTracelessBasis j p X
            (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ)) (trivialPairChart D.L D.M (j + 1) X v)) v)
    (hA : ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      ∀ v, usableNorm (Fin 2) D.L D.M (j + 1) X v < r →
        ‖regularCompanion D Matrix.pauliTracelessBasis j p X
            (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ)) (trivialPairChart D.L D.M (j + 1) X v)‖ ≤
          𝒜 * Real.exp (-κa * latticeEdgeSize X))
    (hk : ∀ c b : LatticeLink (Fin 3 → ℤ) (Fin 3), |freeResponseKernel D.L (j + 1) c b| ≤
      CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (D.L : ℝ) ^ (j + 1) - c.site i‖))
    (hg : ∀ (c b : LatticeLink (Fin 3 → ℤ) (Fin 3)) (ν : Fin 3), (D.L : ℝ) ^ (j + 1) *
      |freeResponseKernel D.L (j + 1) c ⟨b.site + Pi.single ν 1, b.dir⟩ -
        freeResponseKernel D.L (j + 1) c b| ≤
        CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (D.L : ℝ) ^ (j + 1) - c.site i‖))
    (hDD : ∀ c b : LatticeLink (Fin 3 → ℤ) (Fin 3), |fineCurlTranspose D.L (j + 1)
      (fineCurl D.L (j + 1) (freeResponseKernel D.L (j + 1) c)) b| ≤
        CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (D.L : ℝ) ^ (j + 1) - c.site i‖)) :
    |regularCoefficient D j p| ≤ coefficientAmplitudeConstant (Fin 3) D.M
      ((∑ a, ‖colourVector Matrix.pauliTracelessBasis a‖) * CH *
        Real.exp (δH * (2 * D.M + 1))) m / r ^ 2 * 𝒜 := by
  have hM : 0 < D.M := pow_pos (Nat.pos_of_ne_zero (NeZero.ne D.L)) _
  have hMr : (0 : ℝ) < D.M := by exact_mod_cast hM
  have hδ : 0 ≤ δH := by linarith
  have hmδ' : m ≤ δH * D.M / 3 / D.M := by
    have e : δH * D.M / 3 / D.M = δH / 3 := by field_simp
    rw [e]
    exact hmδ
  refine abs_regularCoefficient_le D j p (fun X ↦ usableNorm (Fin 2) D.L D.M (j + 1) X) hr h𝒜
    hm hmδ' hmA hκ hf hA fun X c a ↦ ?_
  refine (usableNorm_responsePair_le D hM hCH hδ hk hg hDD c _).trans ?_
  have hT : ‖colourVector Matrix.pauliTracelessBasis a‖ ≤
      ∑ a, ‖colourVector Matrix.pauliTracelessBasis a‖ :=
    Finset.single_le_sum (f := fun a ↦ ‖colourVector Matrix.pauliTracelessBasis a‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)
  rw [Fintype.card_fin]
  push_cast
  gcongr

/-- **The coefficient bound (7.2) at the construction data** (eq:real-progression-coefficient,
L43828–43832, both inequalities; II-144-27, L43807–43811; eq:real-progression-constants,
L43747–43751): for `κ + 1 ≥ κ_am`, if on every admitted prefix the regular companion's reading is
analytic and bounded by `E₀ e^{-(κ + 1) d_j(X)}` on the `‖·‖_X`-balls of radius `r` (II-144-27 on
the usable ball, `r = r_α`), the actual free-response kernel obeys II-56-6 at every level `≥ 1`
with `C_𝖧 ≥ 0`, `δ_𝖧`, and the increment bound is chosen with `B♯ ≥ C_am r⁻² E₀`
(`C_am = coefficientAmplitudeConstant (Fin 3) M (T C_𝖧 e^{δ_𝖧 (2M + 1)}) m`,
`0 < m ≤ δ_𝖧/3`, `3 m M ≤ (κ + 1)/4`), then `|e_j(p)| ≤ B♯` for every prefix `p` (the
coefficient vanishes off the admitted prefixes). The core estimate and II-56-6 are owed at the
actual objects (YM3-STEP-PROGRAMME). -/
theorem abs_regularCoefficient_le_incrementBound (D : ConstructionData (Fin 3) (Fin 2))
    [NeZero D.L] {r CH δH m : ℝ} (hr : 0 < r) (hE : 0 ≤ D.E₀) (hCH : 0 ≤ CH) (hm : 0 < m)
    (hmδ : m ≤ δH / 3) (hmA : m * (D.M * 3) ≤ (D.κ + 1) / 4)
    (hκ : 4 * Real.log 9216 + 9 ≤ D.κ + 1)
    (hB : coefficientAmplitudeConstant (Fin 3) D.M
      ((∑ a, ‖colourVector Matrix.pauliTracelessBasis a‖) * CH *
        Real.exp (δH * (2 * D.M + 1))) m / r ^ 2 * D.E₀ ≤ D.incrementBound)
    (hf : ∀ (j : ℕ) (p : Prefix j), AdmissiblePrefix (D.L : ℝ) D.incrementBound (D.γ⁻¹ ^ 2) j p →
      ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      ∀ v, usableNorm (Fin 2) D.L D.M (j + 1) X v < r →
        AnalyticAt ℂ (fun v : IncidentPairSpace (ι := Fin 3) (Fin 2) D.L D.M (j + 1) X ↦
          regularCompanion D Matrix.pauliTracelessBasis j p X
            (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ)) (trivialPairChart D.L D.M (j + 1) X v)) v)
    (hA : ∀ (j : ℕ) (p : Prefix j), AdmissiblePrefix (D.L : ℝ) D.incrementBound (D.γ⁻¹ ^ 2) j p →
      ∀ (X : Finset (Fin 3 → ℤ)) (z : Fin 3 → ℤ), cubeOf D.M z ∈ X →
      ((SimpleGraph.cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      ∀ v, usableNorm (Fin 2) D.L D.M (j + 1) X v < r →
        ‖regularCompanion D Matrix.pauliTracelessBasis j p X
            (z - fun _ ↦ ((D.M / 2 : ℕ) : ℤ)) (trivialPairChart D.L D.M (j + 1) X v)‖ ≤
          D.E₀ * Real.exp (-(D.κ + 1) * latticeEdgeSize X))
    (hk : ∀ (j : ℕ) (c b : LatticeLink (Fin 3 → ℤ) (Fin 3)),
      |freeResponseKernel D.L (j + 1) c b| ≤
        CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (D.L : ℝ) ^ (j + 1) - c.site i‖))
    (hg : ∀ (j : ℕ) (c b : LatticeLink (Fin 3 → ℤ) (Fin 3)) (ν : Fin 3), (D.L : ℝ) ^ (j + 1) *
      |freeResponseKernel D.L (j + 1) c ⟨b.site + Pi.single ν 1, b.dir⟩ -
        freeResponseKernel D.L (j + 1) c b| ≤
        CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (D.L : ℝ) ^ (j + 1) - c.site i‖))
    (hDD : ∀ (j : ℕ) (c b : LatticeLink (Fin 3 → ℤ) (Fin 3)), |fineCurlTranspose D.L (j + 1)
      (fineCurl D.L (j + 1) (freeResponseKernel D.L (j + 1) c)) b| ≤
        CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (D.L : ℝ) ^ (j + 1) - c.site i‖))
    (j : ℕ) (p : Prefix j) : |regularCoefficient D j p| ≤ D.incrementBound := by
  by_cases hp : AdmissiblePrefix (D.L : ℝ) D.incrementBound (D.γ⁻¹ ^ 2) j p
  · exact (abs_regularCoefficient_le_usableNorm D j p hr hE hCH hm hmδ hmA hκ (hf j p hp)
      (hA j p hp) (hk j) (hg j) (hDD j)).trans hB
  · rw [regularCoefficient_of_not D hp, abs_zero]
    refine le_trans ?_ hB
    have := coefficientAmplitudeConstant_nonneg (Fin 3) D.M
      ((∑ a, ‖colourVector Matrix.pauliTracelessBasis a‖) * CH *
        Real.exp (δH * (2 * D.M + 1))) m
    positivity

/-- **Witness of the increment-bound choice** (eq:real-progression-constants, L43747–43751): for
every construction data and every value `C ≥ 0` of `C_am r_α⁻² E₀`, the data with
`B♯ = C` satisfy `B♯ ≥ C`; no other field changes. -/
theorem incrementBound_admission_witness (D : ConstructionData (Fin 3) (Fin 2)) (C : ℝ) :
    ∃ D' : ConstructionData (Fin 3) (Fin 2), D'.incrementBound = C ∧ C ≤ D'.incrementBound ∧
      D'.E₀ = D.E₀ ∧ D'.κ = D.κ ∧ D'.L = D.L ∧ D'.M = D.M :=
  ⟨{ D with incrementBound := C }, rfl, le_rfl, rfl, rfl, rfl, rfl⟩

end LatticeGauge.LargeField
