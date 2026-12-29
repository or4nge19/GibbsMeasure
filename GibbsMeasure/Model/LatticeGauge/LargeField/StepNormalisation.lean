/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldStep
public import GibbsMeasure.Model.LatticeGauge.TowerLevelField
public import GibbsMeasure.Model.LatticeGauge.LargeField.MergedRemainder
public import GibbsMeasure.Model.LatticeGauge.LargeField.CellTower
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.TracelessVolume

/-!
# Bałaban's one-step normalisation numbers of a label

[CA] I Definition `4.36:def-step-normalisation` ((4.36:eq-step-normalisation-1)–(-2),
I:159059–159120), Lemma `4.36:lem-one-link-partition` and (4.36:eq-label-energy-1), which take
the one-step numbers of T. Bałaban, CMP 119 (1988) 243, (3.15) p. 267 and (3.33) p. 273, and the
localised vacuum terms of (2.26)–(2.27), (2.30) p. 259–260, as printed. The steps act on the tower
of tori `(ℤ/L^K N)^ι → ⋯ → (ℤ/N)^ι` (`towerSize`): the source level `j` (`j = 0` the finest) is
the tower level `K - j`, and the step `j` of the source creates the tower level `m = K - (j + 1)`
from the level `m + 1`.

**The one-link partition number** ([CA] (4.36:eq-one-link-partition-1); CMP 119 (1.5)).
* `degreeFunction A₀ p g = A₀ (log g⁻²)^p`, the degree function `p₀(g)` of [CA] Notation
  `4.36:not-flow-thresholds` (CMP 119 p. 246, `ε₀ = g₀ p₀(g₀)`), positive on `0 < g < 1`
  (`degreeFunction_pos`); `smallFieldThreshold A₀ p g = ε(g) = g p₀(g)` (CMP 119 (2.4),
  `ε_j = g_j p₀(g_j)`), the gauge-fixing cutoff of the step `j` (`smallFieldThreshold_pos`);
  `fluctuationThreshold A₀ A₁ p g = δ(g) = (A₁/A₀) ε(g)` (CMP 119 p. 265), the threshold of the
  fluctuation tests (`fluctuationThreshold_pos`).
* `oneLinkPartition n A₀ p g = z(g) = ∫_G χ(|u - 1| < g p₀(g)) e^{-g⁻²(1 - Re tr u)} du`, `du` the
  Haar probability of `SU(n)` (`specialUnitaryHaar`, a probability and a Haar measure), `tr` the
  normalised trace (`gaugeFixingNormalizer`): `0 < z(g) ≤ 1` (`oneLinkPartition_pos`,
  `oneLinkPartition_le_one`).

**The cell and bond counts** ([CA] Definition `4.36:def-step-normalisation`).
* `regionPoints Y i = Y^{(i)}`, the points of the level `i` in a region `Y` of the finest torus;
  `|Y|_j` is its number of elements at `i = K - j`.
* `meetingBonds Y i`, the bonds of level `i` with an end point in `Y`; `𝔟_j(Y)` is their number.
* `starredBonds Y m = Y^{(j)*}`, `j = K - (m + 1)`: the bonds of level `m + 1` meeting `Y` without
  the links `b₀(c)` (`constrainedLink`, CMP 109 p. 266, the association of CMP 119 (1.9)) of the
  bonds `c` of level `m` meeting `Y`. The link `b₀(c)` runs from the block of `c₋` to the block of
  `c₊` (`torusBlockIndex_constrainedLink_site`, `torusBlockIndex_constrainedLink_target`) and
  `c ↦ b₀(c)` is injective (`constrainedLink_injective`), so for a union of cells of the level
  `j + 1`, `|Y^{(j)*}| = 𝔟_j(Y) - 𝔟_{j+1}(Y)` (`ncard_starredBonds`), and
  `|𝕋^{(j)*}| = d (L^d - 1) |𝕋|_{j+1}` ((4.36:eq-label-energy-5), `ncard_starredBonds_univ`).
  These are not the retained bonds of CMP 99 (1.12) (`retainedBonds`).

**The localised vacuum terms** ([CA] (4.36:eq-label-energy-1); CMP 119 (2.26)–(2.27), (2.30)).
* `PointedTerms`: the terms `𝐄^{(j)}(X, g, (𝐔, 𝐉), z)` at the points `z ∈ X` of the level `j`;
  `pointedAt E z`, the family `X ↦ 𝐄^{(j)}(X, ·, z_j)`; `pointedTermSum`, the unrestricted sum
  `E^{(j)}(·, z) = ∑_{X ∋ z} 𝐄^{(j)}(X, ·, z)` of (2.27).
* `IsPointing G hG proj 𝒰 κ E₀ γ E D` (CMP 119 (2.26)–(2.29)): the sum over `z ∈ X` is the term
  `E^{(j)}(X)` of `D`; the pointed terms are local, analytic on `𝒰_j(X)`, gauge invariant and
  bounded by `E₀ e^{-κ d_j(X)}` (CMP 119 (i)–(iv), the conditions of the class on a term); the
  unrestricted sums are Euclidean covariant (2.29). Witness: `isPointing_zero_bare`.
* `cellInterior n M L R j Λ = Λ⁰`: `Λ` with one layer of the cells of side `M R_j L^j`
  (`physicalCell`) removed; `𝕋⁰ = 𝕋` (`cellInterior_univ`).
* `pointedVacuum E R j g P Λ = 𝐄^{(j)}(Λ, ·)`: `∑_{z ∈ Λ⁰} ∑_{X ∈ 𝒟_j, z ∈ X ⊂ Λ} 𝐄^{(j)}(X, ·, z)`;
  on the torus it is `E^{(j)}(·)` of `D` (`pointedVacuum_univ`).
* `remainderVacuum Rm R j g P Λ = 𝐑^{(j)}(Λ, ·)`: the sum of the merged remainder family
  (`RemainderTerms`, the `𝐑`-made terms of CMP 119 (2.23), (2.30)) over the domains `X ⊂ Λ⁰`.

**The one-step numbers** ([CA] (4.36:eq-step-normalisation-1)–(-2)).
* `stepNormalisation = 𝖭^{(j)}(Ω, Λ)
  = (D_G log g_j + log σ_n) |Ω^{(j)*}| - (L^d - 1) log z_j |Ω|_{j+1} + ν_𝔤 |Λ^{(j)*}|`, with
  `σ_n = haarExpDensity μ ν` and `ν_𝔤 = gaussianLogNormalizer ν`; on the torus
  `stepNormalisation_univ`.
* `stepEnergy = E^{(j)}(Ω, Λ) = 𝖭^{(j)}(Ω, Λ) + 𝐄^{(j+1)}(Λ, 1) + 𝐑^{(j+1)}(Λ, 1)` (real parts),
  at the couplings and terms of a datum `D`, a pointing `E` of its terms, an `𝐑`-made family `Rm`
  and a cell parameter `R`. At `Ω = Λ = 𝕋` with no `𝐑`-made terms the sum of the one-step energies
  with the gauge normalisations restored is the source's never-large constant
  (`LargeField.sourceConstant_eq_sum_stepEnergy`).

**Not here.** That the small-field action on domains is the domain action plus these numbers
(the printed constant of [CA] (4.36:eq-label-energy-a), CMP 119 (2.23)) is owed (rs20 F2, the
integration identity (R8.27), with the minimiser existence of rs20 §6.3). The pointing and the
`𝐑`-made terms are not constructed here: Bałaban builds his pointing in the step, from the
partition of unity (3.40)–(3.41) and the localised expansions (3.44)–(3.47) (CMP 119 p. 275–279).
The statement that consumes them (`SmallFieldStepOnDomains`) asserts that a pointing with
(2.26)–(2.29) exists, as CMP 119 does. The constant reads that pointing.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Matrix.Norms.L2Operator

namespace LatticeGauge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The Haar probability of `SU(n)` is a probability.** -/
instance isProbabilityMeasure_specialUnitaryHaar : IsProbabilityMeasure (specialUnitaryHaar n) :=
  ⟨by
    have h := Measure.haarMeasure_self
      (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Matrix.specialUnitaryGroup n ℂ)))
    rwa [TopologicalSpace.PositiveCompacts.coe_top] at h⟩

/-- **The Haar probability of `SU(n)` is a Haar measure** (so it is positive on open sets). -/
instance isHaarMeasure_specialUnitaryHaar : (specialUnitaryHaar n).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

/-! ### The link `b₀(c)` -/

section ConstrainedLink

variable {ι : Type*} [DecidableEq ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- The offsets `t e_μ` with `-⌊L/2⌋ ≤ t < L - ⌊L/2⌋` are in the block chart of the torus. -/
theorem single_mem_blockChart (L : ℕ) [NeZero L] (μ : ι) {t : ℤ} (ht₀ : -((L / 2 : ℕ) : ℤ) ≤ t)
    (ht₁ : t < L - (L / 2 : ℕ)) (ν : ι) :
    -((L / 2 : ℕ) : ℤ) ≤ (Pi.single μ t : ι → ℤ) ν ∧
      (Pi.single μ t : ι → ℤ) ν < L - (L / 2 : ℕ) := by
  have hL := NeZero.pos L
  by_cases hν : ν = μ
  · subst hν
    simp only [Pi.single_eq_same]
    exact ⟨ht₀, ht₁⟩
  · simp only [Pi.single_eq_of_ne hν]
    omega

/-- **The link `b₀(c)` starts in the block of `c₋`** (T. Bałaban, CMP 109 (1987) p. 266). -/
theorem torusBlockIndex_constrainedLink_site (m : ℕ)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    torusBlockIndex L (towerSize L N m) (constrainedLink L N m c).site = c.site := by
  have hL := NeZero.pos L
  have h := (torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L)
    (N := towerSize L N m) c.site (single_mem_blockChart L c.dir (t := topOffset L)
      (by simp only [topOffset]; omega) (by simp only [topOffset]; omega))).1
  rwa [show (fun ν ↦ ((Pi.single c.dir (topOffset L) : ι → ℤ) ν : ZMod (L * towerSize L N m))) =
    Pi.single c.dir ((topOffset L : ℤ) : ZMod (L * towerSize L N m)) from
      funext fun ν ↦ by by_cases hν : ν = c.dir <;> simp [hν]] at h

/-- **The link `b₀(c)` ends in the block of `c₊`** (T. Bałaban, CMP 109 (1987) p. 266): its end
point `L c₋ + L - ⌊L/2⌋ + ⌊L/2⌋` along `c` is the first site of the next block. -/
theorem torusBlockIndex_constrainedLink_target (m : ℕ)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    torusBlockIndex L (towerSize L N m) ((constrainedLink L N m c).site + Pi.single c.dir 1) =
      c.site + Pi.single c.dir 1 := by
  have hL := NeZero.pos L
  have hsite : (constrainedLink L N m c).site + Pi.single c.dir 1 =
      torusBlockCenter L (towerSize L N m) (c.site + Pi.single c.dir 1) +
        fun ν ↦ ((Pi.single c.dir (-((L / 2 : ℕ) : ℤ)) : ι → ℤ) ν :
          ZMod (L * towerSize L N m)) := by
    change torusBlockCenter L (towerSize L N m) c.site +
        Pi.single c.dir ((topOffset L : ℤ) : ZMod (L * towerSize L N m)) +
        Pi.single c.dir (1 : ZMod (L * towerSize L N m)) = _
    rw [torusBlockCenter_add_single]
    funext ν
    by_cases hν : ν = c.dir
    · subst hν
      simp only [topOffset, Pi.add_apply, Pi.single_eq_same, Pi.smul_apply]
      rw [nsmul_eq_mul, mul_one]
      push_cast
      ring
    · simp [Pi.single_eq_of_ne hν]
  rw [hsite]
  exact (torusBlockIndex_torusBlockOffset_torusBlockCenter_add _ (single_mem_blockChart L c.dir
    (by omega) (by omega))).1

/-- **Distinct coarse links have distinct links `b₀(c)`.** -/
theorem constrainedLink_injective (m : ℕ) :
    Function.Injective (constrainedLink (ι := ι) L N m) := by
  intro c c' h
  have hs := congrArg (fun b ↦ torusBlockIndex L (towerSize L N m) b.site) h
  have hd := congrArg LatticeLink.dir h
  simp only [torusBlockIndex_constrainedLink_site] at hs
  cases c
  cases c'
  simp only [constrainedLink] at hd
  simp only at hs
  rw [hs, hd]

end ConstrainedLink

end LatticeGauge

namespace LatticeGauge.LargeField

/-! ### The degree function and the one-link partition number -/

section OneLink

/-- **The degree function** `p₀(g) = A₀ (log g⁻²)^p` ([CA] Notation `4.36:not-flow-thresholds`;
T. Bałaban, CMP 119 (1988) p. 246, `p₀(g₀) = A₀ (log g₀⁻²)^{p₀}`). The small-field thresholds of
the steps are `ε_j = g_j p₀(g_j)` (`smallFieldThreshold`). -/
noncomputable def degreeFunction (A₀ : ℝ) (p : ℕ) (g : ℝ) : ℝ :=
  A₀ * Real.log (g ^ 2)⁻¹ ^ p

/-- **The degree function is positive** for `A₀ > 0` and `0 < g < 1`. -/
theorem degreeFunction_pos {A₀ : ℝ} (hA₀ : 0 < A₀) (p : ℕ) {g : ℝ} (hg : 0 < g) (hg1 : g < 1) :
    0 < degreeFunction A₀ p g := by
  have hlog : 0 < Real.log (g ^ 2)⁻¹ := by
    apply Real.log_pos
    rw [one_lt_inv₀ (by positivity)]
    nlinarith
  exact mul_pos hA₀ (pow_pos hlog p)

/-- **The small-field threshold of a coupling** `ε(g) = g p₀(g)` ([CA] Notation
`4.36:not-flow-thresholds`, `ε_j = g_j p₀(g_j)`; T. Bałaban, CMP 119 (1988), (2.4) p. 255): the
gauge-fixing cutoff `χ(|V_j(y, x) - 1| < ε_j)` of the step `j` (CMP 119 p. 268, "(1.5) with
`V_k, ε_k, g_k`"; CMP 122 (1989) 175, (1.5)) and the thresholds `ε_j (L^{k-j} η)² = ε_j L^{-2j}`
of the characteristic functions on the localised minimisers `U_{j,□}(V_j)` in CMP 119 (2.17),
CMP 122 (1.3)–(1.4). -/
noncomputable def smallFieldThreshold (A₀ : ℝ) (p : ℕ) (g : ℝ) : ℝ :=
  g * degreeFunction A₀ p g

/-- **The small-field threshold is positive** for `A₀ > 0` and `0 < g < 1`. -/
theorem smallFieldThreshold_pos {A₀ : ℝ} (hA₀ : 0 < A₀) (p : ℕ) {g : ℝ} (hg : 0 < g)
    (hg1 : g < 1) : 0 < smallFieldThreshold A₀ p g :=
  mul_pos hg (degreeFunction_pos hA₀ p hg hg1)

/-- **The fluctuation threshold of a coupling** `δ(g) = (A₁/A₀) ε(g) = g (A₁/A₀) p₀(g)` (T. Bałaban,
CMP 119 (1988) 243, p. 265 below (3.4), `δ_k = g_k A₁/A₀ p₀(g_k)`; YM4_sketch_draft L5068,
`δ_j = (A₁/A₀) ε_j`): the threshold of the approximate-fluctuation test (3.3)
(`approximateFluctuationSmallSet`) and of the fluctuation test (3.16) (`fluctuationSmallSet`). -/
noncomputable def fluctuationThreshold (A₀ A₁ : ℝ) (p : ℕ) (g : ℝ) : ℝ :=
  A₁ / A₀ * smallFieldThreshold A₀ p g

/-- **The fluctuation threshold is positive** for `A₀, A₁ > 0` and `0 < g < 1`. -/
theorem fluctuationThreshold_pos {A₀ A₁ : ℝ} (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (p : ℕ) {g : ℝ}
    (hg : 0 < g) (hg1 : g < 1) : 0 < fluctuationThreshold A₀ A₁ p g :=
  mul_pos (div_pos hA₁ hA₀) (smallFieldThreshold_pos hA₀ p hg hg1)

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- **The one-link partition number** `z(g)` ([CA] Lemma `4.36:lem-one-link-partition`,
(4.36:eq-one-link-partition-1); T. Bałaban, CMP 119 (1988), (1.5), with the coupling `g` in place of
`g₀` and `g p₀(g)` in place of `ε₀`):
`z(g) = ∫_G χ(|u - 1| < g p₀(g)) e^{-g⁻²(1 - Re tr u)} du`, `du` the Haar probability of `SU(n)`,
`tr` the normalised trace and `|·|` the operator norm (`gaugeFixingNormalizer`), at the cutoff
`ε(g) = g p₀(g)` (`smallFieldThreshold`). The number of the step `j` is `z_j = z(g_j)`. -/
noncomputable def oneLinkPartition (A₀ : ℝ) (p : ℕ) (g : ℝ) : ℝ :=
  gaugeFixingNormalizer (g ^ 2) (smallFieldThreshold A₀ p g) (specialUnitaryHaar n)

variable {n}

/-- **The one-link partition number is positive** for `A₀ > 0` and `0 < g < 1`. -/
theorem oneLinkPartition_pos {A₀ : ℝ} (hA₀ : 0 < A₀) (p : ℕ) {g : ℝ} (hg : 0 < g) (hg1 : g < 1) :
    0 < oneLinkPartition n A₀ p g :=
  gaugeFixingNormalizer_pos Matrix.specialUnitaryGroup_le_unitaryGroup _ (by positivity)
    (smallFieldThreshold_pos hA₀ p hg hg1)

/-- **The one-link partition number is at most `1`**: the integrand is at most `1` on `SU(n)` and
`du` is a probability. -/
theorem oneLinkPartition_le_one (A₀ : ℝ) (p : ℕ) {g : ℝ} (hg : g ≠ 0) :
    oneLinkPartition n A₀ p g ≤ 1 := by
  have hα : 0 < g ^ 2 := by positivity
  have hle (u : Matrix.specialUnitaryGroup n ℂ) :
      gaugeFixing (g ^ 2) (smallFieldThreshold A₀ p g) (u : Matrix n n ℂ) ≤ 1 := by
    unfold gaugeFixing Set.indicator
    split_ifs
    · exact gaugeFixingWeight_le_one hα
        ⟨(u : Matrix n n ℂ), Matrix.specialUnitaryGroup_le_unitaryGroup u.2⟩
    · exact zero_le_one
  calc oneLinkPartition n A₀ p g
      ≤ ∫ _u : Matrix.specialUnitaryGroup n ℂ, (1 : ℝ) ∂specialUnitaryHaar n := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u ↦
          gaugeFixing_nonneg _ _ _) (integrable_const 1) (Filter.Eventually.of_forall hle)
    _ = 1 := by simp

end OneLink

/-! ### The cell and bond counts -/

section Bonds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L N K : ℕ}

variable (L N K) in
/-- **The points of level `i` of a region** `Y^{(i)}` ([CA] Definition
`4.36:def-step-normalisation`, `Y^{(j)} = Y ∩ 𝕋^{(j)}` at the source level `j = K - i`): the sites
of the torus of level `i` whose blocks meet the region `Y` of the finest torus. For a union of
blocks of level `i` its number of elements is the cell count `|Y|_j`. -/
def regionPoints (Y : Set (ι → ZMod (towerSize L N K))) (i : ℕ) :
    Set (ι → ZMod (towerSize L N i)) :=
  towerIndex L N K i '' Y

variable (L N K) in
/-- **The bonds of level `i` meeting a region** ([CA] Definition `4.36:def-step-normalisation`):
the links of the torus of level `i` with an end point in `Y^{(i)}`; their number is the bond count
`𝔟_j(Y)`, `j = K - i`. -/
def meetingBonds (Y : Set (ι → ZMod (towerSize L N K))) (i : ℕ) :
    Set (LatticeLink (ι → ZMod (towerSize L N i)) ι) :=
  {l | l.Meets (Pi.single · 1) (regionPoints L N K Y i)}

variable (L N K) in
/-- **The starred bonds** `Y^{(j)*}` of the step creating the level `m` (the source step
`j = K - (m + 1)`; [CA] Definition `4.36:def-step-normalisation`; T. Bałaban, CMP 119 (1988),
(1.8)–(1.9), `X* = X ∖ {b₀(c) : c ∈ X^{(1)}}`): the bonds of level `m + 1` meeting `Y`, without
the links `b₀(c)` (`constrainedLink`) of the bonds `c` of level `m` meeting `Y`. These are not the
retained bonds of CMP 99 (1.12) (`retainedBonds`). -/
def starredBonds (Y : Set (ι → ZMod (towerSize L N K))) (m : ℕ) :
    Set (LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι) :=
  meetingBonds L N K Y (m + 1) \ constrainedLink L N m '' meetingBonds L N K Y m

variable [NeZero L] [NeZero N]

omit [Fintype ι] [DecidableEq ι] in
/-- **Every site of a level below the finest is a point of the whole torus.** -/
theorem regionPoints_univ {i : ℕ} (hi : i ≤ K) :
    regionPoints L N K (univ : Set (ι → ZMod (towerSize L N K))) i = univ :=
  eq_univ_of_forall fun z ↦
    let ⟨x, hx⟩ := exists_towerIndex_eq hi z
    ⟨x, mem_univ x, hx⟩

omit [Fintype ι] in
theorem meetingBonds_univ {i : ℕ} (hi : i ≤ K) :
    meetingBonds L N K (univ : Set (ι → ZMod (towerSize L N K))) i = univ := by
  ext l
  simp [meetingBonds, LatticeLink.Meets, regionPoints_univ hi]

omit [Fintype ι] [DecidableEq ι] in
/-- **The points of a union of blocks** of level `m`: a site of level `m + 1` is a point of the
region iff its block is. -/
theorem mem_regionPoints_succ_iff {m : ℕ} (hm : m + 1 ≤ K) {Y : Set (ι → ZMod (towerSize L N K))}
    (hY : ∀ x y, towerIndex L N K m x = towerIndex L N K m y → x ∈ Y → y ∈ Y)
    (z : ι → ZMod (towerSize L N (m + 1))) :
    z ∈ regionPoints L N K Y (m + 1) ↔
      torusBlockIndex L (towerSize L N m) z ∈ regionPoints L N K Y m := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (torusBlockIndex_towerIndex_succ hm x).symm⟩
  · rintro ⟨y, hy, hyz⟩
    obtain ⟨x, rfl⟩ := exists_towerIndex_eq hm z
    refine ⟨x, hY y x ?_ hy, rfl⟩
    rw [hyz, torusBlockIndex_towerIndex_succ hm]

omit [Fintype ι] in
/-- **The link `b₀(c)` of a bond meeting a union of blocks meets it.** -/
theorem constrainedLink_mem_meetingBonds {m : ℕ} (hm : m + 1 ≤ K)
    {Y : Set (ι → ZMod (towerSize L N K))}
    (hY : ∀ x y, towerIndex L N K m x = towerIndex L N K m y → x ∈ Y → y ∈ Y)
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι} (hc : c ∈ meetingBonds L N K Y m) :
    constrainedLink L N m c ∈ meetingBonds L N K Y (m + 1) := by
  rcases hc with hc | hc
  · left
    rw [mem_regionPoints_succ_iff hm hY, torusBlockIndex_constrainedLink_site]
    exact hc
  · right
    rw [mem_regionPoints_succ_iff hm hY]
    exact (torusBlockIndex_constrainedLink_target m c).symm ▸ hc

omit [Fintype ι] in
/-- **The starred bonds count** ([CA] Definition `4.36:def-step-normalisation`):
`|Y^{(j)*}| = 𝔟_j(Y) - 𝔟_{j+1}(Y)` for a union `Y` of cells of the source level `j + 1` (blocks
of the tower level `m`). -/
theorem ncard_starredBonds [Finite ι] {m : ℕ} (hm : m + 1 ≤ K)
    {Y : Set (ι → ZMod (towerSize L N K))}
    (hY : ∀ x y, towerIndex L N K m x = towerIndex L N K m y → x ∈ Y → y ∈ Y) :
    (starredBonds L N K Y m).ncard =
      (meetingBonds L N K Y (m + 1)).ncard - (meetingBonds L N K Y m).ncard := by
  have hsub : constrainedLink L N m '' meetingBonds L N K Y m ⊆ meetingBonds L N K Y (m + 1) :=
    image_subset_iff.2 fun _ hc ↦ constrainedLink_mem_meetingBonds hm hY hc
  rw [starredBonds, ncard_sdiff hsub, ncard_image_of_injective _ (constrainedLink_injective m)]

/-- **All the bonds of a level** number `d |𝕋|_j`. -/
theorem ncard_meetingBonds_univ {i : ℕ} (hi : i ≤ K) :
    (meetingBonds L N K (univ : Set (ι → ZMod (towerSize L N K))) i).ncard =
      Fintype.card ι * Fintype.card (ι → ZMod (towerSize L N i)) := by
  rw [meetingBonds_univ hi, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_congr LatticeLink.equivProd, Fintype.card_prod, mul_comm]

/-- **The starred bonds of the torus** ([CA] (4.36:eq-label-energy-5)):
`|𝕋^{(j)*}| = d (L^d - 1) |𝕋|_{j+1}`. -/
theorem ncard_starredBonds_univ {m : ℕ} (hm : m + 1 ≤ K) :
    (starredBonds L N K (univ : Set (ι → ZMod (towerSize L N K))) m).ncard =
      Fintype.card ι * (L ^ Fintype.card ι - 1) * Fintype.card (ι → ZMod (towerSize L N m)) := by
  have h : towerSize L N (m + 1) = L * towerSize L N m := rfl
  rw [ncard_starredBonds hm (fun _ _ _ _ ↦ mem_univ _), ncard_meetingBonds_univ hm,
    ncard_meetingBonds_univ (by omega), Fintype.card_fun, Fintype.card_fun, ZMod.card,
    ZMod.card, h, mul_pow, mul_assoc, Nat.sub_one_mul, mul_tsub]

end Bonds

/-! ### The pointed terms -/

section Pointed

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CStarAlgebra A] {L N K M : ℕ}

variable (ι A L N K M) in
/-- **The pointed terms** `𝐄^{(j)}(X, g, (𝐔, 𝐉), z)` of the localisation domains `X` of level `j`
(sets of cubes of side `M L^j`) at the points `z` of the lattice `𝕋^{(j)}` of level `j` (the torus
of level `K - j`) (T. Bałaban, CMP 119 (1988), (2.26)–(2.27); [CA] (4.36:eq-label-energy-1)). -/
abbrev PointedTerms : Type _ :=
  (j : ℕ) → Finset (ι → ZMod (cubeCount (towerSize L N K) M L j)) →
    (ι → ZMod (towerSize L N (K - j))) → ℝ → ConfigPair (ι → ZMod (towerSize L N K)) ι A → ℂ

variable (L N K M) in
/-- **The points of a set of cubes**: the points of `𝕋^{(j)}` in the cubes `X` of level `j`. -/
def domainPoints (j : ℕ) (Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))) :
    Set (ι → ZMod (towerSize L N (K - j))) :=
  regionPoints L N K (domainSites (towerSize L N K) M L j Xc) (K - j)

/-- **The pointed terms at a choice of points** `z_j` of the levels `j`: the family
`X ↦ 𝐄^{(j)}(X, ·, z_j)`, of the type of the terms of a datum, on which `IsPointing` reads the
conditions of the inductive class on a term. -/
def pointedAt (E : PointedTerms ι A L N K M) (z : (j : ℕ) → ι → ZMod (towerSize L N (K - j))) :
    RemainderTerms ι A (towerSize L N K) M L :=
  fun j Xc ↦ E j Xc (z j)

/-- **The pointed term of a point** `E^{(j)}(g, P, z) = ∑_{X ∈ 𝒟_j, z ∈ X} 𝐄^{(j)}(X, g, P, z)`
(T. Bałaban, CMP 119 (1988), (2.27) "with the unrestricted summation", p. 260): the function
whose Euclidean covariance is (2.29). -/
noncomputable def pointedTermSum (E : PointedTerms ι A L N K M) (j : ℕ)
    (z : ι → ZMod (towerSize L N (K - j))) (g : ℝ)
    (P : ConfigPair (ι → ZMod (towerSize L N K)) ι A) : ℂ :=
  ∑ᶠ (Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j)))
    (_ : IsLocalizationDomain _ Xc) (_ : z ∈ domainPoints L N K M j Xc), E j Xc z g P

variable [NeZero L] [NeZero N]

omit [Fintype ι] [DecidableEq ι] [NeZero L] [NeZero N] in
/-- **A nonempty set of cubes has points** when the level has cubes. -/
theorem domainPoints_nonempty {j : ℕ} (hc : cubeCount (towerSize L N K) M L j ≠ 0)
    {Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))} (hX : Xc.Nonempty) :
    (domainPoints L N K M j Xc).Nonempty := by
  obtain ⟨c, hcX⟩ := hX
  have : NeZero (cubeCount (towerSize L N K) M L j) := ⟨hc⟩
  have hs : 0 < M * L ^ j := Nat.pos_of_ne_zero fun h0 ↦ hc (by simp [cubeCount, h0])
  have hlt (μ : ι) : (c μ).val * (M * L ^ j) < towerSize L N K := by
    have h := (Nat.le_div_iff_mul_le hs).1 (ZMod.val_lt (c μ))
    rw [Nat.succ_mul] at h
    omega
  refine ⟨towerIndex L N K (K - j)
    (fun μ ↦ (((c μ).val * (M * L ^ j) : ℕ) : ZMod (towerSize L N K))), _, ?_, rfl⟩
  change (fun μ ↦ ((((((c μ).val * (M * L ^ j) : ℕ) : ZMod (towerSize L N K))).val /
    (M * L ^ j) : ℕ) : ZMod (cubeCount (towerSize L N K) M L j))) ∈ Xc
  convert hcX using 1
  funext μ
  rw [ZMod.val_natCast_of_lt (hlt μ), Nat.mul_div_cancel _ hs, ZMod.natCast_zmod_val]

/-- **A pointing of the terms** (T. Bałaban, CMP 119 (1988), (2.26)–(2.29), p. 259–260; [CA]
I:60660), with the gauge group `G`, the domains `𝒰_j(X)` and the constants `κ`, `E₀`, `γ` of the
inductive class: pointed terms `𝐄^{(j)}(X, ·, z)` such that
* at the levels `j ≤ K` the sum over the points `z ∈ X` is the term `E^{(j)}(X, ·)` of `D`
  ((2.27); [CA] I:60660);
* at the levels `1 ≤ j ≤ K` and every choice of points `z_j` (`pointedAt`), the terms
  `𝐄^{(j)}(X, ·, z_j)` have the properties (i)–(iv) of CMP 119 p. 259 for couplings in `[0, γ]`,
  which are the conditions of the class on a term on the same domains: (i) they read the pair on
  the links meeting `X` only (`IsLocalAt`), (ii) they are analytic on `𝒰_j(X)` (`IsAnalyticAt`),
  (iii) they are invariant under the `G^c`-valued gauge transformations (CMP 109 (1.10)),
  `IsGaugeInvariantAt`, (iv) they satisfy the bound `E₀ e^{-κ d_j(X)}` of CMP 109 (1.18)
  (`IsBoundedAt`);
* the functions `E^{(j)}(·, z)` of (2.27) with the unrestricted summation (`pointedTermSum`) are
  Euclidean covariant (2.29), `E^{(j)}(r U, r z) = E^{(j)}(U, z)`. Here `r` ranges over the
  cubical bijections of the fine torus preserving the blocks of side `L^j` (the Euclidean
  transformations of the lattice `T^{(j)}`, as in `IsSymmetricAt`), `r z` is the block of `r x`
  for `x` in the block `z`, and `U` ranges over the real configurations whose pairs, and those of
  `r U`, lie in the domains.

The sums read the pointed terms only at the points of `X`, where they are Bałaban's; the zero term
has (i)–(iv), so the values at the other points restrict nothing. The domains `𝒰` are a
parameter: CMP 119 (2.28) states (ii)–(iv) on Bałaban's spaces at the running radii
`α_{i,j} = g_j C_i (log g_j⁻²)^q`, and `SmallFieldStepOnDomains` reads the pointing there
(`runningBalabanDomains`), the class at the absolute radii `α₀, α₁` of CMP 109. Witness:
`isPointing_zero_bare`. -/
def IsPointing [LinearOrder ι] (G : Subgroup (unitary A)) (hG : IsClosed (G : Set (unitary A)))
    (proj : A →L[ℂ] A)
    (𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount (towerSize L N K) M L j)) →
      Set (ConfigPair (ι → ZMod (towerSize L N K)) ι A))
    (κ E₀ γ : ℝ) (E : PointedTerms ι A L N K M)
    (D : EffectiveActionData ι A (towerSize L N K) M L) : Prop :=
  (∀ j ≤ K, ∀ Xc, IsLocalizationDomain _ Xc → ∀ g P,
    ∑ᶠ z ∈ domainPoints L N K M j Xc, E j Xc z g P = D.term j Xc g P) ∧
  (∀ (z : (j : ℕ) → ι → ZMod (towerSize L N (K - j))) (j : ℕ), 1 ≤ j → j ≤ K →
    (D.withTerm (pointedAt E z)).IsLocalAt j ∧
    (D.withTerm (pointedAt E z)).IsAnalyticAt G hG 𝒰 γ j ∧
    (D.withTerm (pointedAt E z)).IsGaugeInvariantAt G hG 𝒰 γ j ∧
    (D.withTerm (pointedAt E z)).IsBoundedAt 𝒰 κ E₀ γ j) ∧
  ∀ j, 1 ≤ j → j ≤ K → ∀ (φ : (ι → ZMod (towerSize L N K)) ≃ (ι → ZMod (towerSize L N K)))
    (σ : Equiv.Perm ι) (s : ι → ℤˣ), IsCubical (Pi.single · 1) φ σ s →
    (∀ x y, towerIndex L N K (K - j) x = towerIndex L N K (K - j) y ↔
      towerIndex L N K (K - j) (φ x) = towerIndex L N K (K - j) (φ y)) →
    ∀ g ∈ Set.Icc (0 : ℝ) γ, ∀ U, IsAdmissibleAt proj 𝒰 j U →
      IsAdmissibleAt proj 𝒰 j (cubicalFieldMap (Pi.single · 1) φ σ s U) → ∀ x,
      pointedTermSum E j (towerIndex L N K (K - j) (φ x)) g
          (realPair _ L proj j (cubicalFieldMap (Pi.single · 1) φ σ s U)) =
        pointedTermSum E j (towerIndex L N K (K - j) x) g (realPair _ L proj j U)

/-- **The zero pointing of the bare data is a pointing** (the witness of `IsPointing`), for every
gauge group, domains and constants with `E₀ ≥ 0`. -/
theorem isPointing_zero_bare [LinearOrder ι] {G : Subgroup (unitary A)}
    {hG : IsClosed (G : Set (unitary A))} {proj : A →L[ℂ] A}
    {𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount (towerSize L N K) M L j)) →
      Set (ConfigPair (ι → ZMod (towerSize L N K)) ι A)}
    {κ E₀ γ : ℝ} (hE₀ : 0 ≤ E₀) (γ' : ℝ) :
    IsPointing G hG proj 𝒰 κ E₀ γ (0 : PointedTerms ι A L N K M)
      (EffectiveActionData.bare ι A (towerSize L N K) M L γ') := by
  refine ⟨fun _ _ _ _ _ _ ↦ ?_, fun _ _ _ _ ↦ ⟨fun _ _ _ _ _ ↦ rfl,
    fun _ _ _ _ ↦ isAnalyticOnPairs_const 0 _, fun _ _ _ _ _ _ _ _ ↦ rfl,
    fun _ _ _ _ _ _ ↦ ?_⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ ?_⟩
  · simp [EffectiveActionData.bare]
  · simp only [EffectiveActionData.withTerm_term, pointedAt, Pi.zero_apply, norm_zero]
    exact mul_nonneg hE₀ (Real.exp_pos _).le
  · simp [pointedTermSum]

end Pointed

/-! ### The localised vacuum terms of a region -/

section Vacuum

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CStarAlgebra A]

/-- **The region with one layer of cells removed** `Λ⁰` ([CA] Definition
`4.36:def-step-normalisation`; T. Bałaban, CMP 119 (1988), p. 259, `Λ_j^{(0)}`): the sites whose
cell of level `j` (side `M R_j L^j`, `physicalCell`) and its neighbour cells (sup distance `1`) lie
in `Λ`. For a union `Λ` of cells it is `Λ` with one layer of cells removed, and nothing is removed
from the whole torus (`cellInterior_univ`). -/
def cellInterior (n M L : ℕ) (R : ℕ → ℕ) (j : ℕ) (Λ : Set (ι → ZMod n)) : Set (ι → ZMod n) :=
  physicalCell n M L R j ⁻¹' cubeInterior 1 {c | physicalCell n M L R j ⁻¹' {c} ⊆ Λ}

omit [Fintype ι] [DecidableEq ι] in
theorem cellInterior_subset (n M L : ℕ) (R : ℕ → ℕ) (j : ℕ) (Λ : Set (ι → ZMod n)) :
    cellInterior n M L R j Λ ⊆ Λ :=
  fun _ hx ↦ cubeInterior_subset 1 _ hx (mem_preimage.2 rfl)

omit [Fintype ι] [DecidableEq ι] in
theorem cellInterior_univ (n M L : ℕ) (R : ℕ → ℕ) (j : ℕ) :
    cellInterior n M L R j (univ : Set (ι → ZMod n)) = univ := by
  ext x
  simp [cellInterior, cubeInterior]

/-- **The localised vacuum terms of a region** `𝐄^{(j)}(Λ, g, (𝐔, 𝐉))` ([CA]
(4.36:eq-label-energy-1); T. Bałaban, CMP 119 (1988), (2.26)–(2.27)):
`∑_{z ∈ Λ⁰} ∑_{X ∈ 𝒟_j, z ∈ X ⊂ Λ} 𝐄^{(j)}(X, g, (𝐔, 𝐉), z)`, the double sum written with the
domains outside. At `(𝐔, 𝐉) = (1, 0)` it is [CA]'s `𝐄^{(j)}(Λ, 1)`. -/
noncomputable def pointedVacuum {L N K M : ℕ} (E : PointedTerms ι A L N K M) (R : ℕ → ℕ) (j : ℕ)
    (g : ℝ) (P : ConfigPair (ι → ZMod (towerSize L N K)) ι A)
    (Λ : Set (ι → ZMod (towerSize L N K))) : ℂ :=
  ∑ᶠ (Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j)))
    (_ : IsLocalizationDomain _ Xc) (_ : domainSites (towerSize L N K) M L j Xc ⊆ Λ),
    ∑ᶠ z ∈ domainPoints L N K M j Xc ∩
      regionPoints L N K (cellInterior (towerSize L N K) M L R j Λ) (K - j), E j Xc z g P

/-- **The `𝐑`-made vacuum terms of a region** `𝐑^{(j)}(Λ, g, (𝐔, 𝐉))` ([CA]
(4.36:eq-label-energy-1); T. Bałaban, CMP 119 (1988), (2.30)): the sum of the terms
`𝐑^{(j)}(X, g, (𝐔, 𝐉))` of the merged remainder family (`RemainderTerms`) over the localisation
domains `X ∈ ℛ(Λ)`, those contained in `Λ` with one layer of cells removed (CMP 119 (2.30),
`X ⊂ Λ_j^{∼-1}` in the cells of side `M R_j`). -/
noncomputable def remainderVacuum {n M L : ℕ} (Rm : RemainderTerms ι A n M L) (R : ℕ → ℕ)
    (j : ℕ) (g : ℝ) (P : ConfigPair (ι → ZMod n) ι A) (Λ : Set (ι → ZMod n)) : ℂ :=
  ∑ᶠ (Xc : Finset (ι → ZMod (cubeCount n M L j))) (_ : IsLocalizationDomain _ Xc)
    (_ : domainSites n M L j Xc ⊆ cellInterior n M L R j Λ), Rm j Xc g P

omit [Fintype ι] in
@[simp]
theorem remainderVacuum_zero {n M L : ℕ} (R : ℕ → ℕ) (j : ℕ) (g : ℝ)
    (P : ConfigPair (ι → ZMod n) ι A) (Λ : Set (ι → ZMod n)) :
    remainderVacuum (0 : RemainderTerms ι A n M L) R j g P Λ = 0 := by
  simp [remainderVacuum]

/-- **On the whole torus the localised vacuum terms are the sum of the terms** (T. Bałaban,
CMP 119 (1988), (2.26)–(2.27) at `Λ_j = 𝕋`): for a pointing of `D`, `𝐄^{(j)}(𝕋, g, P)` is
`E^{(j)}(g, P) = ∑_{X ∈ 𝒟_j} E^{(j)}(X, g, P)`. -/
theorem pointedVacuum_univ [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N]
    {E : PointedTerms ι A L N K M} {D : EffectiveActionData ι A (towerSize L N K) M L}
    {G : Subgroup (unitary A)} {hG : IsClosed (G : Set (unitary A))} {proj : A →L[ℂ] A}
    {𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount (towerSize L N K) M L j)) →
      Set (ConfigPair (ι → ZMod (towerSize L N K)) ι A)} {κ E₀ γ : ℝ}
    (hE : IsPointing G hG proj 𝒰 κ E₀ γ E D) (R : ℕ → ℕ)
    {j : ℕ} (hj : j ≤ K) (g : ℝ) (P : ConfigPair (ι → ZMod (towerSize L N K)) ι A) :
    pointedVacuum E R j g P univ = D.termSum j g P := by
  classical
  simp only [pointedVacuum, cellInterior_univ, regionPoints_univ (Nat.sub_le K j), inter_univ]
  unfold EffectiveActionData.termSum
  refine finsum_congr fun Xc ↦ finsum_congr fun hX ↦ ?_
  rw [finsum_eq_if, ite_eq_left (subset_univ _), hE.1 j hj Xc hX g P]

end Vacuum

/-! ### The one-step normalisation numbers -/

section Normalisation

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- **The Gaussian constant `ν_𝔤`** of [CA] Lemma `4.36:lem-one-link-partition` (iii) in the
coordinates of `ν`: `log ∫ e^{-|X|²_𝔤 / 2} dν(X)` on the traceless Hermitian matrices, with
[CA]'s `|X|²_𝔤 = tr X²` for the normalised trace `tr = n⁻¹ Tr` (Notation `4.36:not-group-norms`),
the trace of `gaugeFixingWeight`. At [CA]'s `dX`, the Lebesgue measure of
`(𝔤, ⟨X, Y⟩ = tr XY)` (`Matrix.tracelessVolume`), it is `(D_G / 2) log 2π`
(`gaussianLogNormalizer_tracelessVolume`). For an additive Haar measure the Gaussian is
integrable with positive integral
(`Matrix.integral_exp_neg_re_trace_mul_self_div_card_div_two_pos`), `ν_𝔤(c ν) = log c + ν_𝔤(ν)`
(`gaussianLogNormalizer_smul`) and `log σ_n + ν_𝔤` does not depend on the normalisation
(`log_haarExpDensity_add_gaussianLogNormalizer_smul`). -/
noncomputable def gaussianLogNormalizer (ν : Measure (Matrix.tracelessSelfAdjoint n)) : ℝ :=
  Real.log (∫ X, Real.exp (-(((X : Matrix n n ℂ) * X).trace.re / Fintype.card n) / 2) ∂ν)

omit [DecidableEq n] in
/-- **`ν_𝔤` under a change of normalisation**: `ν_𝔤(c ν) = log c + ν_𝔤(ν)` for an additive Haar
measure `ν` and `0 < c < ∞`. -/
theorem gaussianLogNormalizer_smul [Nonempty n] (ν : Measure (Matrix.tracelessSelfAdjoint n))
    [ν.IsAddHaarMeasure] {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞) :
    gaussianLogNormalizer (c • ν) = Real.log c.toReal + gaussianLogNormalizer ν := by
  rw [gaussianLogNormalizer, gaussianLogNormalizer, integral_smul_measure, smul_eq_mul,
    Real.log_mul (ENNReal.toReal_pos hc0 hct).ne'
      (Matrix.integral_exp_neg_re_trace_mul_self_div_card_div_two_pos ν).ne']

omit [DecidableEq n] in
/-- **`ν_𝔤 = (D_G / 2) log 2π` at [CA]'s `dX`** ([CA] Lemma `4.36:lem-one-link-partition` (iii)):
the Gaussian constant of the Lebesgue measure of `(𝔤, ⟨X, Y⟩ = tr XY)`
(`Matrix.tracelessVolume`). -/
theorem gaussianLogNormalizer_tracelessVolume [Nonempty n] :
    gaussianLogNormalizer (Matrix.tracelessVolume n) =
      ((Fintype.card n ^ 2 - 1 : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi) := by
  rw [gaussianLogNormalizer,
    Matrix.integral_exp_neg_re_trace_mul_self_div_card_div_two_tracelessVolume,
    Real.log_rpow (by positivity)]

variable [Nonempty n] [MeasurableSpace (Matrix.specialUnitaryGroup n ℂ)] {L N K M : ℕ}

variable (L N K) in
/-- **The one-step normalisation number** `𝖭^{(j)}(Ω, Λ)` ([CA] (4.36:eq-step-normalisation-1);
T. Bałaban, CMP 119 (1988), (3.15) p. 267, the first exponential, and (3.33) p. 273), at the
coupling `g = g_j` of the step `j` (creating the tower level `K - (j + 1)`):
`(D_G log g + log σ_n) |Ω^{(j)*}| - (L^d - 1) log z(g) |Ω|_{j+1} + ν_𝔤 |Λ^{(j)*}|`,
`D_G = |n|² - 1`, `σ_n = haarExpDensity μ ν`, `z = oneLinkPartition` with the degree function
`p₀ = degreeFunction A₀ p`, `|Ω|_{j+1}` the number of points of level `j + 1` of `Ω`
(`regionPoints`) and `Ω^{(j)*}` the starred bonds (`starredBonds`). -/
noncomputable def stepNormalisation (μ : Measure (Matrix.specialUnitaryGroup n ℂ))
    (ν : Measure (Matrix.tracelessSelfAdjoint n)) (A₀ : ℝ) (p : ℕ) (g : ℝ) (j : ℕ)
    (Ω Λ : Set (ι → ZMod (towerSize L N K))) : ℝ :=
  ((((Fintype.card n ^ 2 - 1 : ℕ) : ℝ) * Real.log g +
      Real.log (Matrix.specialUnitaryGroup.haarExpDensity μ ν).toReal) *
        (starredBonds L N K Ω (K - (j + 1))).ncard -
    ((L ^ Fintype.card ι - 1 : ℕ) : ℝ) * Real.log (oneLinkPartition n A₀ p g) *
      (regionPoints L N K Ω (K - (j + 1))).ncard) +
    gaussianLogNormalizer ν * (starredBonds L N K Λ (K - (j + 1))).ncard

/-- **The one-step energy** `E^{(j)}(Ω, Λ)` ([CA] (4.36:eq-step-normalisation-2)):
`𝖭^{(j)}(Ω, Λ) + 𝐄^{(j+1)}(Λ, 1) + 𝐑^{(j+1)}(Λ, 1)`, the localised vacuum terms of the level
`j + 1` (`pointedVacuum` of a pointing `E` of the terms, `remainderVacuum` of the `𝐑`-made family
`Rm`, both with the cells of the parameter `R`) at the coupling `g_j = D.coupling j` and the pair
`(1, J(1)) = (1, 0)`, real parts. -/
noncomputable def stepEnergy (μ : Measure (Matrix.specialUnitaryGroup n ℂ))
    (ν : Measure (Matrix.tracelessSelfAdjoint n)) (A₀ : ℝ) (p : ℕ)
    (D : EffectiveActionData ι (Matrix n n ℂ) (towerSize L N K) M L)
    (E : PointedTerms ι (Matrix n n ℂ) L N K M)
    (Rm : RemainderTerms ι (Matrix n n ℂ) (towerSize L N K) M L) (R : ℕ → ℕ) (j : ℕ)
    (Ω Λ : Set (ι → ZMod (towerSize L N K))) : ℝ :=
  stepNormalisation L N K μ ν A₀ p (D.coupling j) j Ω Λ +
    (pointedVacuum E R (j + 1) (D.coupling j)
      (realPair (towerSize L N K) L (Matrix.tracelessPartCLM n) (j + 1) 1) Λ).re +
    (remainderVacuum Rm R (j + 1) (D.coupling j)
      (realPair (towerSize L N K) L (Matrix.tracelessPartCLM n) (j + 1) 1) Λ).re

/-- **The normalisation number of the whole torus** ([CA] Theorem
`4.36:thm-never-large-exponent`, Step 1, with (4.36:eq-label-energy-5)): at `Ω = Λ = 𝕋`,
`𝖭^{(j)}(𝕋, 𝕋) = d (L^d - 1) |𝕋|_{j+1} (D_G log g + log σ_n + ν_𝔤)
- (L^d - 1) |𝕋|_{j+1} log z(g)`. -/
theorem stepNormalisation_univ [NeZero L] [NeZero N] (μ : Measure (Matrix.specialUnitaryGroup n ℂ))
    (ν : Measure (Matrix.tracelessSelfAdjoint n)) (A₀ : ℝ) (p : ℕ) (g : ℝ) {j : ℕ}
    (hj : j < K) :
    stepNormalisation L N K μ ν A₀ p g j (univ : Set (ι → ZMod (towerSize L N K))) univ =
      ((Fintype.card ι * (L ^ Fintype.card ι - 1) *
          Fintype.card (ι → ZMod (towerSize L N (K - (j + 1)))) : ℕ) : ℝ) *
        (((Fintype.card n ^ 2 - 1 : ℕ) : ℝ) * Real.log g +
          Real.log (Matrix.specialUnitaryGroup.haarExpDensity μ ν).toReal +
          gaussianLogNormalizer ν) -
      ((L ^ Fintype.card ι - 1 : ℕ) : ℝ) * Real.log (oneLinkPartition n A₀ p g) *
        Fintype.card (ι → ZMod (towerSize L N (K - (j + 1)))) := by
  have hm : K - (j + 1) + 1 ≤ K := by omega
  rw [stepNormalisation, ncard_starredBonds_univ hm, regionPoints_univ (Nat.sub_le _ _),
    ncard_univ, Nat.card_eq_fintype_card]
  ring

/-- **The constant of a step with unnormalised gauge fixing**: the one-step energy
`E^{(j)}(Ω, Λ)` with the normalisations `(L^d - 1) |Ω|_{j+1} log z_j` of the gauge-fixing factors
restored (`domainStepFactor` keeps them unnormalised, so `z_j` and the degree function drop out),
`(D_G log g_j + log σ_n + ν_𝔤 - (D_G / 2) log 2π) |Ω^{(j)*}| + (D_G / 2) log 2π |Λ^{(j)*}|
+ 𝐄^{(j+1)}(Λ, 1) + 𝐑^{(j+1)}(Λ, 1)`. It reads `ν` only through `log σ_n + ν_𝔤`; at [CA]'s
`dX` (`Matrix.tracelessVolume`), where `ν_𝔤 = (D_G / 2) log 2π` (Lemma
`4.36:lem-one-link-partition` (iii), `gaussianLogNormalizer_tracelessVolume`), it is
`E^{(j)}(Ω, Λ) + (L^d - 1) |Ω|_{j+1} log z_j` (`stepConstant_tracelessVolume_eq_stepEnergy_add`).
`log σ_n + ν_𝔤` does not depend on the normalisation of an additive Haar measure `ν` ([CA], the
end of the proof of that lemma; `log_haarExpDensity_add_gaussianLogNormalizer_smul`), so neither
does the step constant (`stepConstant_smul`). -/
noncomputable def stepConstant (μ : Measure (Matrix.specialUnitaryGroup n ℂ))
    (ν : Measure (Matrix.tracelessSelfAdjoint n))
    (D : EffectiveActionData ι (Matrix n n ℂ) (towerSize L N K) M L)
    (E : PointedTerms ι (Matrix n n ℂ) L N K M)
    (Rm : RemainderTerms ι (Matrix n n ℂ) (towerSize L N K) M L) (R : ℕ → ℕ) (j : ℕ)
    (Ω Λ : Set (ι → ZMod (towerSize L N K))) : ℝ :=
  ((((Fintype.card n ^ 2 - 1 : ℕ) : ℝ) * Real.log (D.coupling j) +
        Real.log (Matrix.specialUnitaryGroup.haarExpDensity μ ν).toReal + gaussianLogNormalizer ν -
        ((Fintype.card n ^ 2 - 1 : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi)) *
      (starredBonds L N K Ω (K - (j + 1))).ncard +
    ((Fintype.card n ^ 2 - 1 : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi) *
      (starredBonds L N K Λ (K - (j + 1))).ncard) +
    (pointedVacuum E R (j + 1) (D.coupling j)
      (realPair (towerSize L N K) L (Matrix.tracelessPartCLM n) (j + 1) 1) Λ).re +
    (remainderVacuum Rm R (j + 1) (D.coupling j)
      (realPair (towerSize L N K) L (Matrix.tracelessPartCLM n) (j + 1) 1) Λ).re

/-- **The step constant is the printed one-step energy with the gauge normalisations restored**
([CA] (4.36:eq-step-normalisation-1)–(-2)), for `ν` with [CA]'s `ν_𝔤 = (D_G / 2) log 2π`
(witness `gaussianLogNormalizer_tracelessVolume`). -/
theorem stepConstant_eq_stepEnergy_add {μ : Measure (Matrix.specialUnitaryGroup n ℂ)}
    {ν : Measure (Matrix.tracelessSelfAdjoint n)}
    (hν : gaussianLogNormalizer ν = ((Fintype.card n ^ 2 - 1 : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi))
    (A₀ : ℝ) (p : ℕ) (D : EffectiveActionData ι (Matrix n n ℂ) (towerSize L N K) M L)
    (E : PointedTerms ι (Matrix n n ℂ) L N K M)
    (Rm : RemainderTerms ι (Matrix n n ℂ) (towerSize L N K) M L) (R : ℕ → ℕ) (j : ℕ)
    (Ω Λ : Set (ι → ZMod (towerSize L N K))) :
    stepConstant μ ν D E Rm R j Ω Λ = stepEnergy μ ν A₀ p D E Rm R j Ω Λ +
      ((L ^ Fintype.card ι - 1 : ℕ) : ℝ) * Real.log (oneLinkPartition n A₀ p (D.coupling j)) *
        (regionPoints L N K Ω (K - (j + 1))).ncard := by
  rw [stepConstant, stepEnergy, stepNormalisation, hν]
  ring

/-- **The step constant at [CA]'s `dX` is the printed one-step energy with the gauge
normalisations restored** ([CA] (4.36:eq-step-normalisation-1)–(-2), `ν = Matrix.tracelessVolume`,
Lemma `4.36:lem-one-link-partition` (iii)). -/
theorem stepConstant_tracelessVolume_eq_stepEnergy_add
    {μ : Measure (Matrix.specialUnitaryGroup n ℂ)} (A₀ : ℝ) (p : ℕ)
    (D : EffectiveActionData ι (Matrix n n ℂ) (towerSize L N K) M L)
    (E : PointedTerms ι (Matrix n n ℂ) L N K M)
    (Rm : RemainderTerms ι (Matrix n n ℂ) (towerSize L N K) M L) (R : ℕ → ℕ) (j : ℕ)
    (Ω Λ : Set (ι → ZMod (towerSize L N K))) :
    stepConstant μ (Matrix.tracelessVolume n) D E Rm R j Ω Λ =
      stepEnergy μ (Matrix.tracelessVolume n) A₀ p D E Rm R j Ω Λ +
        ((L ^ Fintype.card ι - 1 : ℕ) : ℝ) * Real.log (oneLinkPartition n A₀ p (D.coupling j)) *
          (regionPoints L N K Ω (K - (j + 1))).ncard :=
  stepConstant_eq_stepEnergy_add gaussianLogNormalizer_tracelessVolume A₀ p D E Rm R j Ω Λ

/-- **The step constant of the torus** ([CA] Theorem `4.36:thm-never-large-exponent`, Step 1):
for a pointing of the terms and no `𝐑`-made terms, at `Ω = Λ = 𝕋`,
`d (L^d - 1) |𝕋|_{j+1} (D_G log g_j + log σ_n + ν_𝔤) + Re E^{(j+1)}(g_j, 1)`, for every `ν`. -/
theorem stepConstant_univ [LinearOrder ι] [NeZero L] [NeZero N]
    (μ : Measure (Matrix.specialUnitaryGroup n ℂ)) (ν : Measure (Matrix.tracelessSelfAdjoint n))
    {D : EffectiveActionData ι (Matrix n n ℂ) (towerSize L N K) M L}
    {E : PointedTerms ι (Matrix n n ℂ) L N K M} {G : Subgroup (unitary (Matrix n n ℂ))}
    {hG : IsClosed (G : Set (unitary (Matrix n n ℂ)))} {proj : Matrix n n ℂ →L[ℂ] Matrix n n ℂ}
    {𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount (towerSize L N K) M L j)) →
      Set (ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ))} {κ E₀ γ : ℝ}
    (hE : IsPointing G hG proj 𝒰 κ E₀ γ E D) (R : ℕ → ℕ) {j : ℕ}
    (hj : j < K) :
    stepConstant μ ν D E 0 R j univ univ =
      ((Fintype.card ι * (L ^ Fintype.card ι - 1) *
          Fintype.card (ι → ZMod (towerSize L N (K - (j + 1)))) : ℕ) : ℝ) *
        (((Fintype.card n ^ 2 - 1 : ℕ) : ℝ) * Real.log (D.coupling j) +
          Real.log (Matrix.specialUnitaryGroup.haarExpDensity μ ν).toReal +
          gaussianLogNormalizer ν) +
      (D.termSum (j + 1) (D.coupling j)
        (realPair (towerSize L N K) L (Matrix.tracelessPartCLM n) (j + 1) 1)).re := by
  have hm : K - (j + 1) + 1 ≤ K := by omega
  rw [stepConstant, ncard_starredBonds_univ hm, pointedVacuum_univ hE R hj, remainderVacuum_zero,
    Complex.zero_re, add_zero]
  ring

/-- **`log σ_n + ν_𝔤` does not depend on the normalisation of `ν`** ([CA] Lemma
`4.36:lem-one-link-partition`, the end of its proof): for an additive Haar measure `ν` and
`0 < c < ∞` it is the same at `c ν` as at `ν`. -/
theorem log_haarExpDensity_add_gaussianLogNormalizer_smul
    [BorelSpace (Matrix.specialUnitaryGroup n ℂ)] (μ : Measure (Matrix.specialUnitaryGroup n ℂ))
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]
    (ν : Measure (Matrix.tracelessSelfAdjoint n)) [ν.IsAddHaarMeasure] {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hct : c ≠ ∞) :
    Real.log (Matrix.specialUnitaryGroup.haarExpDensity μ (c • ν)).toReal +
        gaussianLogNormalizer (c • ν) =
      Real.log (Matrix.specialUnitaryGroup.haarExpDensity μ ν).toReal +
        gaussianLogNormalizer ν := by
  rw [Matrix.specialUnitaryGroup.log_toReal_haarExpDensity_smul μ ν hc0 hct,
    gaussianLogNormalizer_smul ν hc0 hct]
  ring

/-- **The step constant does not depend on the normalisation of `ν`**: for an additive Haar
measure `ν` and `0 < c < ∞`, `stepConstant` is the same at `c ν` as at `ν`. -/
theorem stepConstant_smul [BorelSpace (Matrix.specialUnitaryGroup n ℂ)]
    (μ : Measure (Matrix.specialUnitaryGroup n ℂ))
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]
    (ν : Measure (Matrix.tracelessSelfAdjoint n)) [ν.IsAddHaarMeasure] {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hct : c ≠ ∞) (D : EffectiveActionData ι (Matrix n n ℂ) (towerSize L N K) M L)
    (E : PointedTerms ι (Matrix n n ℂ) L N K M)
    (Rm : RemainderTerms ι (Matrix n n ℂ) (towerSize L N K) M L) (R : ℕ → ℕ) (j : ℕ)
    (Ω Λ : Set (ι → ZMod (towerSize L N K))) :
    stepConstant μ (c • ν) D E Rm R j Ω Λ = stepConstant μ ν D E Rm R j Ω Λ := by
  have h := log_haarExpDensity_add_gaussianLogNormalizer_smul μ ν hc0 hct
  unfold stepConstant
  linear_combination ((starredBonds L N K Ω (K - (j + 1))).ncard : ℝ) * h

/-- **The one-step normalisation number depends on the normalisation of `ν`** unless the bond
counts agree: for an additive Haar measure `ν` and `0 < c < ∞`,
`𝖭^{(j)}_{c ν}(Ω, Λ) = 𝖭^{(j)}_ν(Ω, Λ) + (|Λ^{(j)*}| - |Ω^{(j)*}|) log c`. [CA] states the
normalisation-independence only of `log σ_N + ν_𝔤` (and of `σ_N ω_D`, `σ_N v₂`, `c_G(N)`, `ζ_j`;
proof of Lemma `4.36:lem-one-link-partition`, raw_I l. 159051–159055,
`log_haarExpDensity_add_gaussianLogNormalizer_smul`); `𝖭^{(j)}` inherits it at
`|Λ^{(j)*}| = |Ω^{(j)*}|`, e.g. `Ω = Λ`, and the step constant in general (`stepConstant_smul`).
-/
theorem stepNormalisation_smul [BorelSpace (Matrix.specialUnitaryGroup n ℂ)]
    (μ : Measure (Matrix.specialUnitaryGroup n ℂ))
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]
    (ν : Measure (Matrix.tracelessSelfAdjoint n)) [ν.IsAddHaarMeasure] {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hct : c ≠ ∞) (A₀ : ℝ) (p : ℕ) (g : ℝ) (j : ℕ) (Ω Λ : Set (ι → ZMod (towerSize L N K))) :
    stepNormalisation L N K μ (c • ν) A₀ p g j Ω Λ = stepNormalisation L N K μ ν A₀ p g j Ω Λ +
      (((starredBonds L N K Λ (K - (j + 1))).ncard : ℝ) -
        (starredBonds L N K Ω (K - (j + 1))).ncard) * Real.log c.toReal := by
  rw [stepNormalisation, stepNormalisation,
    Matrix.specialUnitaryGroup.log_toReal_haarExpDensity_smul μ ν hc0 hct,
    gaussianLogNormalizer_smul ν hc0 hct]
  ring

end Normalisation

end LatticeGauge.LargeField
