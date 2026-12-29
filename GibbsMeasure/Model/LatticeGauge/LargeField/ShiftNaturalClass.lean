/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ActualShiftGaugeDatum
public import GibbsMeasure.Model.LatticeGauge.LargeField.AnalyticCore
public import GibbsMeasure.Model.LatticeGauge.LargeField.OctetLocality
public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstructionConstants

/-!
# The shift's pair in the local natural class

`YM3/YM3_main.tex` @5d883a6, the first paragraph of the proof of II-51-52 (L39446–39470): "Read
the triple in level-`k` units with decomposition `(U, L^{-1}A')`. Its natural-class radii can be
taken to be `(α_0, α_1, γ_0) = (L^{-1}c_𝔰, L^{-1}a_𝔥, L^{-3}a_𝔥)`. … Every cube needed by the
local natural class has side at most `12𝔐` in level-`k` units, hence at most `12𝔐/L ≤ 𝗈LM` in
level-`(k+1)` units. The simple domain supplies its own gauge on that cube, with logarithm and
derivative bounded by `𝗈LMB^{(cg)} a_𝔥 ≤ c_𝔰`. Changing units multiplies this logarithm by
`L^{-1}` and its derivative by `L^{-2}`. The intermediate scale factors in the natural-class
inequalities are at most `1`. The same changes of units apply to `A'`, while the current is
multiplied by `L^{-3}`."

* `coe_covariantDifference_toUnits`: YM3's covariant difference (`covariantDifference`) at a unitary
  field is the carrier's covariant gradient (`covariantGrad`).
* `pow_mul_pow_dvd_towerSize_of_cubeCount_ne_zero`, `ConstructionData.HistoryAdmission.𝔐_le_M`,
  `ConstructionData.HistoryAdmission.𝔐_mul_pow_dvd_towerSize`: **the tiling from the standing
  data**: on the source's torus `N = 2L^m` (L457–466) an existing cube of a power side tiles it
  (L2223–2226, "such cubes exist exactly when `s ≤ L^{m+K-q}`"), and at the admitted constants
  (`𝔐 ≤ M`) one `M`-cube of level `k` gives `𝔐 L^k ∣ L^K N`.
* `mem_naturalRegularPairs_of_mem_simpleDomain`: **the reading of the simple domain in the local
  natural class**, on any tower and any region sequence `(Ω_n)`: a pair agreeing on the inner
  bonds of `W` with the level-`k` reading `p_k(P) = (e^{iη_{k+1}A'}U, L^{-d}𝐉)` of a triple
  `P ∈ 𝒬_{k+1}(W; a, a, a)` lies in `𝔓_k^♮((Ω_n); L⁻¹c, L⁻¹a, L^{-d}a)↾W`, given `a ≤ c`,
  `𝗈LMB^{(cg)} a ≤ c`, `12𝔐 ≤ 𝗈L²M` (L39370) and the `𝔐`-cubes of level `k` tiling the torus
  (a premise of this lemma on a general tower; derived on the source's torus).
* `castTriple`, `castTriple_mem_simpleDomain`: a triple read on an equal torus (`castLink`), and the
  simple domains are carried along.
* `castSite_mem_regionSites_iff`: the local region `W = ⋃ 𝖸` of the shift (`responseSites` of the
  constant frame on the regional tower) is the region of the cubes of `Y` read through `castSite`.
* `shiftPair_mem_naturalRegularPairs`: **the membership of the shift's pair** (II-51-52, proof):
  for `P ∈ 𝒬_{k+1}(Y; a, a, a)` at the construction's `𝗈` and `B^{(cg)}`, the pair of the shift
  (`shiftPair`) lies in the local natural class `𝔓_k^♮(constant frame; L⁻¹c, L⁻¹a, L^{-d}a)↾W`,
  `W = ⋃ 𝖸`: the premise `hP` of `actualShiftDefined_of_naturalRegularPair`.
* `actualShiftDefined_of_simpleDomain`: that reduction of I-88-110 at II-51-35 with `hP` discharged.

The source's `L^{-3}` is `L^{-d}` at `d = #ι = 3` (the current of `stepPair`). The tiling of the
torus by the `𝔐`-cubes of level `k` (`𝔐 L^k ∣ L^K N`) used by the reading is not a hypothesis of
the shift's statements: it follows from the source's standing data — the torus of `2L^{m+K}`
sites (L457–466), the admitted constants (L33537–33544, `HistoryAdmission`) and the existence of
the cubes of the shift's partition `π[M]` at level `k` (`NeZero` of their count) — by
`ConstructionData.HistoryAdmission.𝔐_mul_pow_dvd_towerSize`. The source's convention for a side
whose cubes do not exist (L2225–2226, L2238: "The union is empty when the required cubes do not
exist") is not needed here: the `𝔐`-cubes of the shift's level exist.
-/

@[expose] public section

open Complex NormedSpace Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

section Difference

variable {X : Type*} [AddCommGroup X] (e : ι → X)

omit [Fintype ι] [LinearOrder ι] in
/-- **YM3's covariant difference is the covariant gradient** at a unitary field:
`∇_ν f(x) = ξ⁻¹ (U(x, ν) f(x + e_ν) U(x, ν)⋆ - f(x))` (L19254–19262; `covariantGrad_apply`). -/
theorem coe_covariantDifference_toUnits (ξ : ℝ) (V : LatticeLink X ι → unitary (Matrix n n ℂ))
    (ν : ι) (b : LatticeLink X ι) (A : LatticeLink X ι → tracelessSubmodule n) :
    (covariantDifference n e ξ (fun l ↦ Unitary.toUnits (V l)) ν b A : Matrix n n ℂ) =
      covariantGrad e ξ V (fun l ↦ (A l : Matrix n n ℂ)) ν b := by
  have hinv : Ring.inverse ((Unitary.toUnits (V ⟨b.site, ν⟩) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
      star (V ⟨b.site, ν⟩ : Matrix n n ℂ) := by
    rw [Ring.inverse_unit]
    rfl
  rw [covariantGrad_apply]
  simp only [covariantDifference, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Complex.coe_smul, Submodule.coe_smul_of_tower, Submodule.coe_sub,
    coe_tracelessConj_apply, hinv, Matrix.mul_assoc]
  rfl

omit [Fintype ι] [LinearOrder ι] in
/-- **The covariant gradient under a change of units**: for `ξ = L η`, the gradient at spacing `ξ`
of `L⁻¹ A` is `L⁻²` times the gradient at spacing `η` of `A`. -/
theorem norm_covariantGrad_inv_smul {L : ℕ} (hL : 0 < L) {ξ η : ℝ} (hξ : ξ = L * η)
    (hη : 0 < η) (V : LatticeLink X ι → unitary (Matrix n n ℂ)) (A : LatticeLink X ι → Matrix n n ℂ)
    (ν : ι) (b : LatticeLink X ι) :
    ‖covariantGrad e ξ V (fun l ↦ (L : ℂ)⁻¹ • A l) ν b‖ =
      ((L : ℝ) ^ 2)⁻¹ * ‖covariantGrad e η V A ν b‖ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [covariantGrad_apply, covariantGrad_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    norm_smul, norm_smul, norm_smul, hξ, Real.norm_of_nonneg (inv_nonneg.2 (by positivity)),
    Real.norm_of_nonneg (inv_nonneg.2 hη.le), norm_inv, Complex.norm_natCast]
  field_simp

omit [Fintype ι] [LinearOrder ι] in
/-- **The lattice gradient under a change of units**: for `ξ = L η`, the gradient at spacing `ξ` of
`L⁻¹ A` is `L⁻²` times the gradient at spacing `η` of `A`. -/
theorem norm_latticeGrad_inv_smul {L : ℕ} (hL : 0 < L) {ξ η : ℝ} (hξ : ξ = L * η) (hη : 0 < η)
    (A : LatticeLink X ι → Matrix n n ℂ) (ν : ι) (b : LatticeLink X ι) :
    ‖latticeGrad e ξ (fun l ↦ (L : ℝ)⁻¹ • A l) ν b‖ =
      ((L : ℝ) ^ 2)⁻¹ * ‖latticeGrad e η A ν b‖ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  rw [latticeGrad_apply, latticeGrad_apply, ← smul_sub, norm_smul, norm_smul, norm_smul, hξ,
    Real.norm_of_nonneg (inv_nonneg.2 (by positivity)), Real.norm_of_nonneg (inv_nonneg.2 hη.le),
    Real.norm_of_nonneg (inv_nonneg.2 hL'.le)]
  field_simp

end Difference

section Tiling

/-- **On the source's torus an existing cube of a power side tiles it** (YM3 L2223–2226: "an
`s`-cube at level `q` has physical side `s a_{K-q}`; such cubes exist exactly when
`s ≤ L^{m+K-q}`", `s` a power of `L`, on the bare torus of `2L^{m+K}` sites, L457–466, the
carrier's `L^K N` at `N = 2L^m`): for `L ≥ 3`, one `L^a`-cube of level `k` per direction
(`cubeCount ≠ 0`) gives `L^a L^k ∣ L^K N`. -/
theorem pow_mul_pow_dvd_towerSize_of_cubeCount_ne_zero {L N K m a k : ℕ} (hL : 3 ≤ L)
    (hN : N = 2 * L ^ m) (hc : cubeCount (towerSize L N K) (L ^ a) L k ≠ 0) :
    L ^ a * L ^ k ∣ towerSize L N K := by
  have hT : towerSize L N K = 2 * L ^ (K + m) := by
    rw [towerSize_eq, hN, pow_add]
    ring
  have hle : L ^ (a + k) ≤ 2 * L ^ (K + m) := by
    have h := Nat.pos_of_ne_zero hc
    rw [cubeCount, Nat.div_pos_iff] at h
    rw [pow_add, ← hT]
    exact h.2
  have hexp : a + k ≤ K + m := by
    by_contra hlt
    have h1 : L ^ (K + m + 1) ≤ L ^ (a + k) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 0 < L ^ (K + m) := pow_pos (by omega) _
    rw [pow_succ] at h1
    nlinarith
  rw [← pow_add, hT]
  exact (pow_dvd_pow L hexp).mul_left 2

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- **The tower cube side is at most the localisation cube side** at the admitted constants
(YM3 L33537–33544: `R₁ ≥ L`, `M₁ ≥ R₁ 𝔐`, `M ≥ L⁴ M₁`): `𝔐 ≤ R₁ 𝔐 ≤ M₁ ≤ L⁴ M₁ ≤ M`. -/
theorem ConstructionData.HistoryAdmission.𝔐_le_M {D : ConstructionData ι n}
    (hD : D.HistoryAdmission) : D.𝔐 ≤ D.M := by
  have hL : 0 < D.L := by linarith [hD.thirteen_le_L]
  calc D.𝔐 ≤ D.L ^ D.r₁' * D.𝔐 := Nat.le_mul_of_pos_left _ (pow_pos hL _)
    _ ≤ D.L ^ D.m₁' := hD.R₁𝔐_le_M₁
    _ ≤ D.L ^ 4 * D.L ^ D.m₁' := Nat.le_mul_of_pos_left _ (pow_pos hL _)
    _ ≤ D.M := hD.M₁_le_M

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- **The `𝔐`-cubes of level `k` tile the torus at the standing data of the shift** (the tiling
premise of `mem_naturalRegularPairs_of_mem_simpleDomain`, derived): at the admitted constants
(`HistoryAdmission`: `L ≥ 13`, `𝔐 ≤ M` by `ConstructionData.HistoryAdmission.𝔐_le_M`), on the
source's torus `N = 2L^m` (L457–466) with one `M`-cube of level `k` per direction (the cubes of
the shift's partition `π[M]`, II-51-52 L39361–39363 with prop:decoupled-local-propagators
L32453–32456), the `𝔐`-cubes of level `k` exist (`𝔐 L^k ≤ M L^k`), hence tile the torus
(`pow_mul_pow_dvd_towerSize_of_cubeCount_ne_zero`). -/
theorem ConstructionData.HistoryAdmission.𝔐_mul_pow_dvd_towerSize {D : ConstructionData ι n}
    (hD : D.HistoryAdmission) {N K m k : ℕ} (hN : N = 2 * D.L ^ m)
    (hc : cubeCount (towerSize D.L N K) D.M D.L k ≠ 0) :
    D.𝔐 * D.L ^ k ∣ towerSize D.L N K := by
  have hL : 3 ≤ D.L := by linarith [hD.thirteen_le_L]
  have h𝔐 : 0 < D.𝔐 * D.L ^ k := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hc' : cubeCount (towerSize D.L N K) D.𝔐 D.L k ≠ 0 := by
    refine Nat.pos_iff_ne_zero.1 ((Nat.pos_of_ne_zero hc).trans_le ?_)
    exact Nat.div_le_div_left (Nat.mul_le_mul_right _ hD.𝔐_le_M) h𝔐
  rw [𝔐_eq] at hc' ⊢
  exact pow_mul_pow_dvd_towerSize_of_cubeCount_ne_zero hL hN hc'

end Tiling

section Reading

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **The reading of the simple domain in the local natural class** (the first paragraph of the
proof of II-51-52, YM3 L39446–39470, on any tower and any region sequence `(Ω_n)`): for a triple
`P ∈ 𝒬_{k+1}(W; a, a, a)` (`simpleDomain` at the box ratio `𝗈` and the cube-gauge constant
`B^{(cg)}`, in level-`(k + 1)` units) and a pair `Q` agreeing on the inner bonds of `W` with the
level-`k` reading `p_k(P) = (e^{iη_{k+1}A'}U, L^{-d}𝐉)` (`stepPair`), `Q` lies in the local
natural class `𝔓_k^♮((Ω_n); L⁻¹c, L⁻¹a, L^{-d}a)↾W` with the decomposition `(U, L⁻¹A')`
(`readAtPreviousLevel`), provided `0 ≤ a ≤ c`, `𝗈LMB^{(cg)}a ≤ c`, `12𝔐 ≤ 𝗈L²M` (L39370) and the
`𝔐`-cubes of level `k` tile the torus (`𝔐 L^k ∣ L^K N`, `𝔐 ≥ 1`; on the source's torus this is
derived, `ConstructionData.HistoryAdmission.𝔐_mul_pow_dvd_towerSize`): every natural cube `q ⊂ W` is
a lattice box of side `< 12𝔐L^k ≤ 𝗈LML^{k+1}` (`LevelBox.sites_eq_latticeBox`) whose gauge from
the simple domain changes units by `L⁻¹` (logarithm) and `L⁻²` (derivative), the twist by `L⁻¹`
and `L⁻²`, the current by `L^{-d}`, and the scale factors `ξ_m = L^{-(k-m)}` are at most `1`. -/
theorem mem_naturalRegularPairs_of_mem_simpleDomain (D : ConstructionData ι n) [NeZero D.L]
    {N K : ℕ} [NeZero N] (k : ℕ) (Ω : ℕ → Finset (BareSite ι D.L N K))
    (W : Finset (BareSite ι D.L N K)) {o Bcg a c : ℝ} {P : Triple ι n (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D o Bcg N K (k + 1) ↑W a a a) {Q : Pair ι n (BareSite ι D.L N K)}
    (hQ : ∀ b ∈ innerBonds (Pi.single · 1) W,
      Q.1 b = (stepPair D k P).1 b ∧ Q.2 b = (stepPair D k P).2 b)
    (h𝔐 : 0 < D.𝔐) (hdvd : D.𝔐 * D.L ^ k ∣ towerSize D.L N K) (ha : 0 ≤ a) (hac : a ≤ c)
    (hgc : o * D.L * D.M * Bcg * a ≤ c) (h12 : 12 * (D.𝔐 : ℝ) ≤ o * (D.L : ℝ) ^ 2 * D.M) :
    Q ∈ naturalRegularPairs n D.𝔐 Ω W k ((D.L : ℝ)⁻¹ * c) ((D.L : ℝ)⁻¹ * a)
      (((D.L : ℝ) ^ Fintype.card ι)⁻¹ * a) := by
  classical
  obtain ⟨⟨hUp, hbox⟩, htw, hUUp, hJ⟩ := mem_simpleDomain_iff.1 hP
  have hL0 : (0 : ℝ) < D.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D.L)
  have hL1 : (1 : ℝ) ≤ D.L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne D.L)
  have hc : 0 ≤ c := ha.trans hac
  have hξη : levelSpacing D.L k = D.L * levelSpacing D.L (k + 1) := levelSpacing_eq_mul_succ k
  have hη : 0 < levelSpacing D.L (k + 1) := levelSpacing_pos (NeZero.pos D.L) _
  have hξm : ∀ m ≤ k, 0 < levelSpacing D.L (k - m) ∧ levelSpacing D.L (k - m) ≤ 1 := fun m _ ↦
    ⟨levelSpacing_pos (NeZero.pos D.L) _, (levelSpacing_anti
      (Nat.one_le_iff_ne_zero.2 (NeZero.ne D.L)) (Nat.zero_le _)).trans_eq (levelSpacing_zero D.L)⟩
  have hLinv : (D.L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
  have hL2 : ((D.L : ℝ) ^ 2)⁻¹ ≤ (D.L : ℝ)⁻¹ :=
    inv_anti₀ hL0 (le_self_pow₀ hL1 (by norm_num))
  have hstep : stepPair D k P = triplePair (levelSpacing D.L k) (readAtPreviousLevel D.L P) :=
    (triplePair_readAtPreviousLevel D.L k P).symm
  have hmeets : ∀ b ∈ innerBonds (Pi.single · 1) W, b.Meets (Pi.single · 1) (↑W : Set _) :=
    fun b hb ↦ Or.inl ((mem_innerBonds _).1 hb).1
  have hon : ∀ p : LatticePlaquette (BareSite ι D.L N K) ι, p.corners (Pi.single · 1) ⊆ ↑W →
      p.IsOn (Pi.single · 1) ↑W := fun p hp ↦ by
    have h : ∀ l ∈ p.links (Pi.single · 1), l.Meets (Pi.single · 1) (↑W : Set _) :=
      fun l hl ↦ hmeets l (mem_innerBonds_of_corners_subset hp hl)
    exact ⟨h _ (by simp [LatticePlaquette.mem_links]), h _ (by simp [LatticePlaquette.mem_links]),
      h _ (by simp [LatticePlaquette.mem_links]), h _ (by simp [LatticePlaquette.mem_links])⟩
  refine ⟨P.1, (readAtPreviousLevel D.L P).2.1, fun b hb ↦ ?_, fun m hm ↦
    ⟨fun p hp _ _ ↦ ?_, fun q _ hqn hqW ↦ ?_, fun b hb _ _ ↦ ?_, fun x μ ν _ _ hcell ↦ ?_,
      fun b hb _ _ ↦ ?_⟩⟩
  · rw [(hQ b hb).1, hstep]
    rfl
  · -- (i): the curvature, `a η_{k+1}² = L⁻² a ξ² ≤ L⁻¹ c ξ² ≤ L⁻¹ c ξ² / ξ_m²`
    obtain ⟨hm0, hm1⟩ := hξm m hm
    have hbd : a * levelSpacing D.L (k + 1) ^ 2 ≤
        (D.L : ℝ)⁻¹ * c * levelSpacing D.L k ^ 2 / levelSpacing D.L (k - m) ^ 2 := by
      refine le_trans ?_ (le_div_self (by positivity) (by positivity) (pow_le_one₀ hm0.le hm1))
      have e : (D.L : ℝ)⁻¹ * c * levelSpacing D.L k ^ 2 =
          D.L * c * levelSpacing D.L (k + 1) ^ 2 := by
        rw [hξη]
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right (hac.trans (le_mul_of_one_le_left hc hL1)) (sq_nonneg _)
    have hU : ((plaquetteHolonomy (Pi.single · 1) P.1 p : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) = ((plaquetteHolonomy (Pi.single · 1)
          (Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)) p :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
      rw [show (Unitary.toUnits ∘ fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)) =
        (Unitary.toUnits.comp Matrix.specialUnitaryGroup.toUnitary) ∘ P.1 from rfl,
        ← map_plaquetteHolonomy]
      rfl
    have hQp : plaquetteHolonomy (Pi.single · 1) Q.1 p =
        plaquetteHolonomy (Pi.single · 1) (triplePair (levelSpacing D.L (k + 1)) P).1 p :=
      plaquetteHolonomy_congr_of_mem_links fun l hl ↦
        (hQ l (mem_innerBonds_of_corners_subset hp hl)).1
    exact ⟨hU ▸ (hUp p (hon p hp)).trans_le hbd, hQp ▸ (hUUp p (hon p hp)).trans_le hbd⟩
  · -- (ii): the gauge of the simple domain on the box `q`, in level-`k` units
    obtain ⟨hm0, hm1⟩ := hξm m hm
    obtain ⟨hlev, h1, h12q, hC, -⟩ := hqn
    have hdvd' : D.𝔐 * D.L ^ q.level ∣ towerSize D.L N K :=
      (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ hlev)).trans hdvd
    obtain ⟨hboxeq, hinj⟩ := q.sites_eq_latticeBox hdvd' h𝔐 h1 hC
    have hsS : q.side * (D.𝔐 * D.L ^ q.level) - 1 ≤ ⌊o * D.L * D.M * (D.L : ℝ) ^ (k + 1)⌋₊ := by
      refine Nat.le_floor ?_
      have h1' : ((q.side * (D.𝔐 * D.L ^ q.level) - 1 : ℕ) : ℝ) ≤
          (q.side : ℝ) * (D.𝔐 * (D.L : ℝ) ^ q.level) := by
        exact_mod_cast Nat.sub_le _ _
      have h2 : (q.side : ℝ) ≤ 12 := by exact_mod_cast h12q
      have h3 : (D.L : ℝ) ^ q.level ≤ (D.L : ℝ) ^ k := pow_le_pow_right₀ hL1 hlev
      refine h1'.trans ?_
      calc (q.side : ℝ) * (D.𝔐 * (D.L : ℝ) ^ q.level) ≤ 12 * (D.𝔐 * (D.L : ℝ) ^ k) := by
            gcongr
        _ = 12 * (D.𝔐 : ℝ) * (D.L : ℝ) ^ k := by ring
        _ ≤ o * (D.L : ℝ) ^ 2 * D.M * (D.L : ℝ) ^ k := by gcongr
        _ = o * D.L * D.M * (D.L : ℝ) ^ (k + 1) := by ring
    obtain ⟨u, Y, huG, hY, hgrad⟩ := hbox _ _ hsS (hboxeq.symm.subset.trans hqW)
    choose u' hu' using fun x ↦ MonoidHom.mem_range.1 (huG x)
    have htr : ∀ l, injectiveBoxInnerLinks (Pi.single · 1) (fun ν ↦ (((q.corner ν).val *
        (D.𝔐 * D.L ^ q.level) : ℕ) : ZMod (towerSize D.L N K)))
        (q.side * (D.𝔐 * D.L ^ q.level) - 1) l → (Y l : Matrix n n ℂ).trace = 0 := fun l hl ↦ by
      have h' : I • (Y l : Matrix n n ℂ) ∈ tracelessSubmodule n :=
        mem_complexLieAlgebra_specialUnitarySubgroup_iff.1
          (LieSubalgebra.subset_lieSpan (hY l hl).2.2)
      have h'' : (I • (Y l : Matrix n n ℂ)).trace = 0 := h'
      rwa [Matrix.trace_smul, smul_eq_mul, mul_eq_zero, or_iff_right I_ne_zero] at h''
    let A : LatticeLink (BareSite ι D.L N K) ι → Matrix.tracelessSelfAdjoint n := fun l ↦
      if h : injectiveBoxInnerLinks (Pi.single · 1) (fun ν ↦ (((q.corner ν).val *
          (D.𝔐 * D.L ^ q.level) : ℕ) : ZMod (towerSize D.L N K)))
          (q.side * (D.𝔐 * D.L ^ q.level) - 1) l then
        ⟨(D.L : ℝ)⁻¹ • (Y l : Matrix n n ℂ), (IsSelfAdjoint.all _).smul (Y l).2,
          by rw [Matrix.trace_smul, htr l h, smul_zero]⟩ else 0
    have hA : ∀ l, injectiveBoxInnerLinks (Pi.single · 1) (fun ν ↦ (((q.corner ν).val *
        (D.𝔐 * D.L ^ q.level) : ℕ) : ZMod (towerSize D.L N K)))
        (q.side * (D.𝔐 * D.L ^ q.level) - 1) l →
        (A l : Matrix n n ℂ) = (D.L : ℝ)⁻¹ • (Y l : Matrix n n ℂ) := fun l h ↦ by
      simp only [A, h, ↓reduceDIte]
    refine ⟨_, _, hboxeq.subset, hboxeq.symm.subset.trans hqW, u', A,
      fun l hl ↦ ⟨?_, ?_, fun ν hν ↦ ?_⟩⟩
    · have hmap : Matrix.specialUnitaryGroup.toUnitary
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u' P.1 l) =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
            (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)) l := by
        have := congrFun (map_gaugeTransform (src := LatticeLink.site)
          (tgt := LatticeLink.target (Pi.single · 1)) Matrix.specialUnitaryGroup.toUnitary u' P.1) l
        rw [Function.comp_apply] at this
        rw [this]
        congr 1
        exact funext hu'
      have hξ' : levelSpacing D.L k * (D.L : ℝ)⁻¹ = levelSpacing D.L (k + 1) := by
        rw [hξη]
        field_simp
      calc ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u' P.1 l :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)
          = ((Matrix.specialUnitaryGroup.toUnitary (gaugeTransform LatticeLink.site
              (LatticeLink.target (Pi.single · 1)) u' P.1 l) : unitary (Matrix n n ℂ)) :
                Matrix n n ℂ) := rfl
        _ = ((selfAdjoint.expUnitary (levelSpacing D.L (k + 1) • Y l) : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ) := by rw [hmap, (hY l ⟨hinj, hl⟩).1]
        _ = exp (I • ((levelSpacing D.L k : ℂ) • (A l : Matrix n n ℂ))) := by
            rw [selfAdjoint.expUnitary_coe, hA l ⟨hinj, hl⟩, Complex.coe_smul, smul_smul, hξ',
              selfAdjoint.val_smul]
    · rw [hA l ⟨hinj, hl⟩, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL0.le)]
      have hY' : ‖(Y l : Matrix n n ℂ)‖ < o * D.L * D.M * Bcg * a := (hY l ⟨hinj, hl⟩).2.1
      calc levelSpacing D.L (k - m) * ((D.L : ℝ)⁻¹ * ‖(Y l : Matrix n n ℂ)‖)
          ≤ (D.L : ℝ)⁻¹ * ‖(Y l : Matrix n n ℂ)‖ := mul_le_of_le_one_left (by positivity) hm1
        _ ≤ (D.L : ℝ)⁻¹ * c :=
            mul_le_mul_of_nonneg_left (hY'.le.trans hgc) (inv_nonneg.2 hL0.le)
    · have hcell : GradCellOnLinks (Pi.single · 1) (injectiveBoxInnerLinks (Pi.single · 1)
          (fun ν ↦ (((q.corner ν).val * (D.𝔐 * D.L ^ q.level) : ℕ) : ZMod (towerSize D.L N K)))
          (q.side * (D.𝔐 * D.L ^ q.level) - 1)) l ν :=
        ⟨⟨hinj, hl⟩, ⟨hinj, hν⟩, hinj, hl.1, hν.1⟩
      have hg := hgrad l ν hcell
      have e2 :
          latticeGrad (Pi.single · 1) (levelSpacing D.L k) (fun l ↦ (A l : Matrix n n ℂ)) ν l =
          latticeGrad (Pi.single · 1) (levelSpacing D.L k)
            (fun l ↦ (D.L : ℝ)⁻¹ • (Y l : Matrix n n ℂ)) ν l := by
        rw [latticeGrad_apply, latticeGrad_apply, hA l ⟨hinj, hl⟩, hA _ ⟨hinj, hν⟩]
      rw [e2, norm_latticeGrad_inv_smul (Pi.single · 1) (NeZero.pos D.L) hξη hη]
      calc levelSpacing D.L (k - m) ^ 2 * (((D.L : ℝ) ^ 2)⁻¹ * ‖latticeGrad (Pi.single · 1)
            (levelSpacing D.L (k + 1)) (fun l ↦ (Y l : Matrix n n ℂ)) ν l‖)
          ≤ ((D.L : ℝ) ^ 2)⁻¹ * ‖latticeGrad (Pi.single · 1) (levelSpacing D.L (k + 1))
            (fun l ↦ (Y l : Matrix n n ℂ)) ν l‖ :=
            mul_le_of_le_one_left (by positivity) (pow_le_one₀ hm0.le hm1)
        _ ≤ ((D.L : ℝ) ^ 2)⁻¹ * c :=
            mul_le_mul_of_nonneg_left (hg.le.trans hgc) (by positivity)
        _ ≤ (D.L : ℝ)⁻¹ * c := mul_le_mul_of_nonneg_right hL2 hc
  · -- (iii): the twist, `ξ_m |L⁻¹ A'| ≤ L⁻¹ |A'| < L⁻¹ a`
    obtain ⟨hm0, hm1⟩ := hξm m hm
    have h := htw.1 b (hmeets b hb)
    have e : ‖(((readAtPreviousLevel D.L P).2.1 b : tracelessSubmodule n) : Matrix n n ℂ)‖ =
        (D.L : ℝ)⁻¹ * ‖((P.2.1 b : tracelessSubmodule n) : Matrix n n ℂ)‖ := by
      simp only [readAtPreviousLevel, Pi.smul_apply, Submodule.coe_smul, norm_smul, norm_inv,
        Complex.norm_natCast]
    rw [e]
    calc levelSpacing D.L (k - m) * ((D.L : ℝ)⁻¹ * ‖((P.2.1 b : tracelessSubmodule n) :
          Matrix n n ℂ)‖) ≤ (D.L : ℝ)⁻¹ * ‖((P.2.1 b : tracelessSubmodule n) : Matrix n n ℂ)‖ :=
          mul_le_of_le_one_left (by positivity) hm1
      _ < (D.L : ℝ)⁻¹ * a := mul_lt_mul_of_pos_left h (inv_pos.2 hL0)
  · -- (iii): the covariant difference, `ξ_m² |∇_U^{ξ} L⁻¹A'| ≤ L⁻² |∇_U^{η} A'| < L⁻¹ a`
    obtain ⟨hm0, hm1⟩ := hξm m hm
    have hcell' : GradCellOn (Pi.single · 1) (↑W : Set (BareSite ι D.L N K)) ⟨x, ν⟩ μ :=
      hcell.mono fun l hl ↦ hmeets l hl
    have h := htw.2 ⟨x, ν⟩ μ hcell'
    rw [coe_covariantDifference_toUnits]
    have e : (fun l ↦ (((readAtPreviousLevel D.L P).2.1 l : tracelessSubmodule n) :
        Matrix n n ℂ)) = fun l ↦ (D.L : ℂ)⁻¹ • ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ) :=
      rfl
    rw [e, norm_covariantGrad_inv_smul (Pi.single · 1) (NeZero.pos D.L) hξη hη]
    calc levelSpacing D.L (k - m) ^ 2 * (((D.L : ℝ) ^ 2)⁻¹ * ‖covariantGrad (Pi.single · 1)
          (levelSpacing D.L (k + 1)) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l))
          (fun l ↦ ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)) μ ⟨x, ν⟩‖)
        ≤ ((D.L : ℝ) ^ 2)⁻¹ * ‖covariantGrad (Pi.single · 1)
          (levelSpacing D.L (k + 1)) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l))
          (fun l ↦ ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)) μ ⟨x, ν⟩‖ :=
          mul_le_of_le_one_left (by positivity) (pow_le_one₀ hm0.le hm1)
      _ < ((D.L : ℝ) ^ 2)⁻¹ * a := mul_lt_mul_of_pos_left h (by positivity)
      _ ≤ (D.L : ℝ)⁻¹ * a := mul_le_mul_of_nonneg_right hL2 ha
  · -- (iv): the current, `|L^{-d} 𝐉| < L^{-d} a ≤ L^{-d} a / ξ_m³`
    obtain ⟨hm0, hm1⟩ := hξm m hm
    have h := hJ b (hmeets b hb)
    rw [(hQ b hb).2]
    change ‖((D.L : ℂ) ^ Fintype.card ι)⁻¹ • ((P.2.2 b : tracelessSubmodule n) : Matrix n n ℂ)‖ < _
    rw [norm_smul, norm_inv, norm_pow, Complex.norm_natCast]
    calc ((D.L : ℝ) ^ Fintype.card ι)⁻¹ * ‖((P.2.2 b : tracelessSubmodule n) : Matrix n n ℂ)‖
        < ((D.L : ℝ) ^ Fintype.card ι)⁻¹ * a := mul_lt_mul_of_pos_left h (by positivity)
      _ ≤ ((D.L : ℝ) ^ Fintype.card ι)⁻¹ * a / levelSpacing D.L (k - m) ^ 3 :=
          le_div_self (by positivity) (by positivity) (pow_le_one₀ hm0.le hm1)

end Reading

section Cast

variable (ι n) in
/-- **A triple read on a torus of the same side** (data): `(U, A′, 𝐉) ∘ castLink`. -/
def castTriple (a b : ℕ) (P : Triple ι n (ι → ZMod a)) : Triple ι n (ι → ZMod b) :=
  (fun l ↦ P.1 (castLink b a l), fun l ↦ P.2.1 (castLink b a l), fun l ↦ P.2.2 (castLink b a l))

omit [Fintype ι] [LinearOrder ι] in
/-- **Witness**: reading a triple on the same torus is the identity. -/
@[simp]
theorem castTriple_self (a : ℕ) (P : Triple ι n (ι → ZMod a)) : castTriple ι n a a P = P := by
  simp [castTriple]

/-- **The simple domains are carried to a torus of the same side**: for
`towerSize L N K = towerSize L N' K'`, `P ∈ 𝒬_j(Ξ)` gives `castTriple P ∈ 𝒬_j(castSite⁻¹ Ξ)`. -/
theorem castTriple_mem_simpleDomain {D : ConstructionData ι n} {o Bcg : ℝ} {N K N' K' j : ℕ}
    (h : towerSize D.L N K = towerSize D.L N' K') {Ξ : Set (BareSite ι D.L N K)} {b₀ b₁ c₀ : ℝ}
    {P : Triple ι n (BareSite ι D.L N K)} (hP : P ∈ simpleDomain D o Bcg N K j Ξ b₀ b₁ c₀) :
    castTriple ι n _ _ P ∈
      simpleDomain D o Bcg N' K' j (castSite ι (towerSize D.L N' K') _ ⁻¹' Ξ) b₀ b₁ c₀ := by
  have key : ∀ (T₁ T₂ : ℕ), T₁ = T₂ → ∀ (Ξ : Set (ι → ZMod T₁)) (P : Triple ι n (ι → ZMod T₁)),
      IsRegularDecompositionOn (Pi.single · 1) (injectiveBoxInnerLinks (Pi.single · 1))
        (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n) Ξ (levelSpacing D.L j)
        b₀ b₁ c₀ ⌊o * D.L * D.M * (D.L : ℝ) ^ j⌋₊ (o * D.L * D.M * Bcg * b₀)
        (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l))
        (fun l ↦ ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ))
        (triplePair (levelSpacing D.L j) P) →
      IsRegularDecompositionOn (Pi.single · 1) (injectiveBoxInnerLinks (Pi.single · 1))
        (specialUnitarySubgroup n) (isClosed_specialUnitarySubgroup n) (castSite ι T₂ T₁ ⁻¹' Ξ)
        (levelSpacing D.L j) b₀ b₁ c₀ ⌊o * D.L * D.M * (D.L : ℝ) ^ j⌋₊ (o * D.L * D.M * Bcg * b₀)
        (fun l ↦ Matrix.specialUnitaryGroup.toUnitary ((castTriple ι n T₁ T₂ P).1 l))
        (fun l ↦ (((castTriple ι n T₁ T₂ P).2.1 l : tracelessSubmodule n) : Matrix n n ℂ))
        (triplePair (levelSpacing D.L j) (castTriple ι n T₁ T₂ P)) := by
    intro T₁ T₂ hT Ξ P hP
    subst hT
    have hs : castSite ι T₁ T₁ ⁻¹' Ξ = Ξ := by
      ext x
      simp
    rw [castTriple_self, hs]
    exact hP
  exact key _ _ h Ξ P hP

omit [Fintype n] [DecidableEq n] in
/-- **The local region of the shift** (L32457–32459 at the constant frame of height `k`, read on the
regional tower, `k ≤ K`): a site lies in `W = ⋃ 𝖸` (`responseSites` at `𝖸 = stepCubes Y`) iff its
cast to the bare torus lies in a cube of `Y`. -/
theorem mem_responseSites_stepCubes_iff (D : ConstructionData ι n) [NeZero D.L] {N K k : ℕ}
    [NeZero N] (hk : k ≤ K)
    [NeZero (cubeCount (towerSize D.L (towerSize D.L N (K - k)) k) D.M D.L k)]
    (Y : Region ι D.L N K D.M k) (x : BareSite ι D.L (towerSize D.L N (K - k)) k) :
    x ∈ responseSites (constantFrame ι D.L (towerSize D.L N (K - k)) k) D.M (stepCubes D N K k Y) ↔
      castSite ι _ (towerSize D.L N K) x ∈ domainSites (towerSize D.L N K) D.M D.L k Y := by
  have key : ∀ (T₁ T₂ : ℕ), T₁ = T₂ → ∀ (Yc : Set (ι → ZMod (cubeCount T₁ D.M D.L k)))
      (x : ι → ZMod T₂),
      cubeIndex (D.M * D.L ^ k) (cubeCount T₂ D.M D.L k) x ∈
          castSite ι (cubeCount T₁ D.M D.L k) (cubeCount T₂ D.M D.L k) '' Yc ↔
        cubeIndex (D.M * D.L ^ k) (cubeCount T₁ D.M D.L k) (castSite ι T₂ T₁ x) ∈ Yc := by
    intro T₁ T₂ hT Yc x
    subst hT
    simp
  have hT : towerSize D.L (towerSize D.L N (K - k)) k = towerSize D.L N K := by
    rw [← towerSize_add, Nat.sub_add_cancel hk]
  simp only [responseSites, Finset.mem_filter, constantFrame_zero, Finset.mem_univ, true_and]
  exact key _ _ hT.symm (Y : Set _) x

/-- **The pair of the shift lies in the local natural class** (II-51-52, proof, YM3 L39446–39470,
"These observations verify all the local natural-class inequalities on the inner bonds used by
the response"): for `P ∈ 𝒬_{k+1}(Y; a, a, a)` (the construction's `𝗈 = boxRatio`,
`B^{(cg)} = cubeGaugeBound`), `0 ≤ a ≤ c`, `𝗈LMB^{(cg)}a ≤ c` (the source's
`𝗈LMB^{(cg)}a_𝔥 ≤ c_𝔰`, II-51-27) and `12𝔐 ≤ 𝗈L²M` (L39370), at the standing data of the source
(the admitted constants `HistoryAdmission`, L33537–33544; the torus `N = 2L^m`, L457–466; the
`M`-cubes of level `k` of the partition `π[M]`), the shift's pair `(𝐔, L^{-d}𝐉)` on the inner bonds
of `Y` (`shiftPair`) lies in the local natural class `𝔓_k^♮(constant frame; L⁻¹c, L⁻¹a,
L^{-d}a)↾W` on `W = ⋃ 𝖸` (`responseSites`): the radii `(L⁻¹c_𝔰, L⁻¹a_𝔥, L⁻³a_𝔥)` at `d = 3`. The
tiling `𝔐L^k ∣ L^K N` of the reading is `ConstructionData.HistoryAdmission.𝔐_mul_pow_dvd_towerSize`.
-/
theorem shiftPair_mem_naturalRegularPairs (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ)
    [NeZero N] (hk : k ≤ K)
    [NeZero (cubeCount (towerSize D.L (towerSize D.L N (K - k)) k) D.M D.L k)]
    (Y : Region ι D.L N K D.M k) {P : Triple ι n (BareSite ι D.L N K)} {a c : ℝ}
    (hP : P ∈ simpleDomain D D.boxRatio D.cubeGaugeBound N K (k + 1)
      (domainSites (towerSize D.L N K) D.M D.L k Y) a a a)
    (ha : 0 ≤ a) (hac : a ≤ c) (hgc : D.boxRatio * D.L * D.M * D.cubeGaugeBound * a ≤ c)
    (h12 : 12 * (D.𝔐 : ℝ) ≤ D.boxRatio * (D.L : ℝ) ^ 2 * D.M) (hD : D.HistoryAdmission) {m : ℕ}
    (hN : N = 2 * D.L ^ m) :
    shiftPair D N K k Y P ∈ naturalRegularPairs n D.𝔐
      (constantFrame ι D.L (towerSize D.L N (K - k)) k)
      (responseSites (constantFrame ι D.L (towerSize D.L N (K - k)) k) D.M (stepCubes D N K k Y))
      k ((D.L : ℝ)⁻¹ * c) ((D.L : ℝ)⁻¹ * a) (((D.L : ℝ) ^ Fintype.card ι)⁻¹ * a) := by
  classical
  have hT : towerSize D.L (towerSize D.L N (K - k)) k = towerSize D.L N K := by
    rw [← towerSize_add, Nat.sub_add_cancel hk]
  have hW : castSite ι (towerSize D.L (towerSize D.L N (K - k)) k) (towerSize D.L N K) ⁻¹'
      domainSites (towerSize D.L N K) D.M D.L k Y =
      ↑(responseSites (constantFrame ι D.L (towerSize D.L N (K - k)) k) D.M
        (stepCubes D N K k Y)) :=
    Set.ext fun x ↦ (mem_responseSites_stepCubes_iff D hk Y x).symm
  have hP' := castTriple_mem_simpleDomain hT.symm hP
  rw [hW] at hP'
  have h𝔐 : 0 < D.𝔐 := pow_pos (NeZero.pos D.L) _
  have hc : cubeCount (towerSize D.L N K) D.M D.L k ≠ 0 := by
    rw [← hT]
    exact NeZero.ne _
  have hdvd : D.𝔐 * D.L ^ k ∣ towerSize D.L (towerSize D.L N (K - k)) k :=
    hT ▸ hD.𝔐_mul_pow_dvd_towerSize hN hc
  refine mem_naturalRegularPairs_of_mem_simpleDomain D k _ _ hP' (fun b hb ↦ ?_) h𝔐
    hdvd ha hac hgc h12
  have hmem : ∀ x, x ∈ responseSites (constantFrame ι D.L (towerSize D.L N (K - k)) k) D.M
      (stepCubes D N K k Y) →
      castSite ι _ (towerSize D.L N K) x ∈ regionSites D.L N K D.M k Y := fun x hx ↦ by
    rw [regionSites, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (mem_responseSites_stepCubes_iff D hk Y x).1 hx⟩
  obtain ⟨h1, h2⟩ := (mem_innerBonds _).1 hb
  have hb' : castLink _ (towerSize D.L N K) b ∈
      innerBonds (Pi.single · 1) (regionSites D.L N K D.M k Y) := by
    refine (mem_innerBonds _).2 ⟨hmem _ h1, ?_⟩
    change castSite ι _ (towerSize D.L N K) b.site + Pi.single b.dir 1 ∈ _
    rw [← castSite_add_single_of_eq hT]
    exact hmem _ h2
  simp only [shiftPair, hb', ite_true]
  exact ⟨rfl, rfl⟩

end Cast

section Shift

variable [Nonempty n] (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]

/-- **Reduction of the existence clause of I-88-110 at the actual shift to the simple domain**
(L33154–33181, II-51-35, with the first paragraph of the proof of II-51-52, L39446–39470): the
conclusions of `actualShiftDefined_of_naturalRegularPair` for `P ∈ 𝒬_{k+1}(Y; a, a, a)` (the
construction's `𝗈`, `B^{(cg)}`), with the membership of the shift's pair in the local
natural class discharged by `shiftPair_mem_naturalRegularPairs` at the radii `(L⁻¹c, L⁻¹a, L^{-d}a)`
(`0 < a ≤ c`, `𝗈LMB^{(cg)}a ≤ c`, `12𝔐 ≤ 𝗈L²M`, the standing data `HistoryAdmission` and
`N = 2L^m`, and the smallness `L⁻¹(c + a) ≤ 1/8`, `2(c + a) < c_av` of the radii, the source's
"They are at most `a_D`"). The remaining premises of `actualShiftDefined_of_unweighted` are owed
(YM3-STEP-PROGRAMME). -/
theorem actualShiftDefined_of_simpleDomain (hn : Fintype.card n < 4) (hd : Fintype.card ι ≤ 3)
    (hD : D.HistoryAdmission) {m : ℕ} (hN : N = 2 * D.L ^ m) [Nonempty ι] (hk : k ≤ K)
    [NeZero (cubeCount (towerSize D.L (towerSize D.L N (K - k)) k) D.M D.L k)]
    [NeZero (cubeCount (towerSize D.L (towerSize D.L N (K - k)) k) D.𝔐 D.L k)]
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K))
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1))))
    (s : Cubes ι D.L N K D.M k → ℂ)
    {M : ResponseMaps n
      ↥(innerBonds (Pi.single · 1) (constantFrame ι D.L (towerSize D.L N (K - k)) k 0))
      (RowIndex (reducedRows D.L (towerSize D.L N (K - k)) k
        (constantFrame ι D.L (towerSize D.L N (K - k)) k)))
      (TopIndex ι D.L (towerSize D.L N (K - k)) k
        (constantFrame ι D.L (towerSize D.L N (K - k)) k))}
    (hM : shiftResponseMaps D N K k Y P = M)
    {O : PropagatorOperators n
      ↥(innerBonds (Pi.single · 1) (constantFrame ι D.L (towerSize D.L N (K - k)) k 0))
      (RowIndex (reducedRows D.L (towerSize D.L N (K - k)) k
        (constantFrame ι D.L (towerSize D.L N (K - k)) k)))}
    (hO : shiftPropagators D N K k D.cutoffProfile D.𝔐dagger Y P s = O)
    {b : ℝ} (hb₀ : decoupledScale (decoupledBound D.L D.propagatorBound D.δreg) D.κbar = b)
    (hb : 1 ≤ b) {a c : ℝ}
    (hP : P ∈ simpleDomain D D.boxRatio D.cubeGaugeBound N K (k + 1)
      (domainSites (towerSize D.L N K) D.M D.L k Y) a a a)
    (ha : 0 < a) (hac : a ≤ c) (hgc : D.boxRatio * D.L * D.M * D.cubeGaugeBound * a ≤ c)
    (h12 : 12 * (D.𝔐 : ℝ) ≤ D.boxRatio * (D.L : ℝ) ^ 2 * D.M)
    (hα : (D.L : ℝ)⁻¹ * c + (D.L : ℝ)⁻¹ * a ≤ 1 / 8)
    (hρ : 2 * (D.L : ℝ) * ((D.L : ℝ)⁻¹ * c + (D.L : ℝ)⁻¹ * a) <
      flatAveragingRadius (Fintype.card ι) D.L)
    (hH : ∀ X, M.responseNorm (O.lift X) ≤ b * ‖X‖)
    (hHT : ∀ f, ‖pairingTranspose M.rowWeight M.bondWeight O.lift f‖ ≤ 8 * b * M.sharpNorm f)
    (hS : ∀ X, ‖(O.rowOperator - weightMul n (fun c ↦ (M.rowCoefficient c : ℂ))) X‖ ≤
      2 * b * ‖X‖)
    (hVbd : ∀ A, M.supNorm A ≤ D.responseActionRadius →
      M.sharpNorm (M.actionRemainder A) ≤
        D.responseActionBound * M.supNorm A * M.responseNorm A)
    (hVlip : ∀ r ≤ D.responseActionRadius / 4, ∀ A₁ A₂, M.responseNorm A₁ ≤ r →
      M.responseNorm A₂ ≤ r → M.sharpNorm (M.actionRemainder A₁ - M.actionRemainder A₂) ≤
        4 * D.responseActionBound * r * M.responseNorm (A₁ - A₂))
    (hK : ∀ X, M.responseNorm (O.datumLift X) ≤ b * ‖X‖)
    (hG : ∀ f, M.responseNorm (O.propagator f) ≤ b * M.sharpNorm f)
    (hJ : M.sharpNorm M.current ≤ 1)
    (hB : ‖shiftRowDatum D N K k Y P 𝒜‖ ≤
      decoupledSmallness D.cW D.CW D.εcrit (decoupledBound D.L D.propagatorBound D.δreg) *
        Real.exp (-(32 * D.κbar))) :
    actualShiftDefined D N K k Y P 𝒜 s ∧
      M.responseNorm (M.decoupledTriple O
          (decoupledRadiusX D.cW (decoupledBound D.L D.propagatorBound D.δreg) D.κbar)
          (decoupledRadiusA D.cW D.CW D.εcrit (decoupledBound D.L D.propagatorBound D.δreg)
            D.κbar) (shiftRowDatum D N K k Y P 𝒜)).2.1 ≤
        8 * D.CW * b ^ 5 * ‖shiftRowDatum D N K k Y P 𝒜‖ ^ 2 ∧
      8 * D.CW * b ^ 5 * ‖shiftRowDatum D N K k Y P 𝒜‖ ^ 2 ≤
        b * ‖shiftRowDatum D N K k Y P 𝒜‖ ∧
      M.responseNorm (M.decoupledResponse O
          (decoupledRadiusX D.cW (decoupledBound D.L D.propagatorBound D.δreg) D.κbar)
          (decoupledRadiusA D.cW D.CW D.εcrit (decoupledBound D.L D.propagatorBound D.δreg)
            D.κbar) (shiftRowDatum D N K k Y P 𝒜)) ≤
        4 * b * ‖shiftRowDatum D N K k Y P 𝒜‖ ∧
      ‖(M.decoupledTriple O
          (decoupledRadiusX D.cW (decoupledBound D.L D.propagatorBound D.δreg) D.κbar)
          (decoupledRadiusA D.cW D.CW D.εcrit (decoupledBound D.L D.propagatorBound D.δreg)
            D.κbar) (shiftRowDatum D N K k Y P 𝒜)).1‖ ≤
        16 * D.responseQuadraticBound * b ^ 2 * ‖shiftRowDatum D N K k Y P 𝒜‖ ^ 2 := by
  have hL0 : (0 : ℝ) < D.L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D.L)
  exact actualShiftDefined_of_naturalRegularPair D N K k hn hd (by linarith [hD.thirteen_le_L])
    Y P 𝒜 s hM hO hb₀ hb (shiftPair_mem_naturalRegularPairs D N K k hk Y hP ha.le hac hgc h12 hD hN)
    (mul_pos (inv_pos.2 hL0) (ha.trans_le hac)) (mul_pos (inv_pos.2 hL0) ha) hα hρ hH hHT hS
    hVbd hVlip hK hG hJ hB

end Shift

end LatticeGauge.LargeField
