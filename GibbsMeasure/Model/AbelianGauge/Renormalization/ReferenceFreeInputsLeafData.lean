/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceRootLeafConversion
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceFreeCoeffStopObjects
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceFreeJetStopObjects
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTransferStopData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevelData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelFamily
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeStopComposition
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalLeafChargeCondition
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairBareMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCommonPairDatum
public import GibbsMeasure.Model.AbelianGauge.ProbeSampledPotential

/-!
# The free coefficients, the free jet and the reference roots of the leaf at the leaf's data

QED3.tex 31a47c5: the reference coefficients `c_m = N_0^{(m)}(0)` (l.17911) of the free
logarithm (eq:interacting-one-cell-free-log l.18195–18200), its Cauchy jet eq:interacting-free-jet
(l.18413–18421) and eq:transfer-terminal-input (l.19808–19816), at the data of the leaf reduction:
the mesh `η = L^{-N}`, the cell period `p = ℓ L^N`, the torus `L p`, the bare mass `m̄`, the charge
`e` with `v_K = -log(e√h)`, `h = L^{⌊log_L m̄⁻¹⌋}` (eq:rgfl-physical-scales l.13338–13342), the
reference side `T_r + 1 = m + i_0` and the stop `k_*` (eq:rgfl-reference-stop l.13484–13491). The
probe's support ball `B(z, r)` and its derivative bound `B` are fixed before the charge ceiling,
as the print fixes the support cube `Q_β` with the probe (l.15869–15870, l.16140–16145).

* `exists_chargeCeiling_referenceFreeCoeff_eq_iteratedDeriv_chamberStopFreeLog_leafData`: the
  reference coefficients are the jets of the stop free logarithm, at the leaf's data (a THEOREM).
* `exists_chargeCeiling_norm_iteratedDeriv_cexp_chamberStopFreeLog_le_leafData`: the free jet at
  the leaf's data (a THEOREM).
* `referenceRoot_chamberTunedPair_le_probeBall_of_forall_order_referenceRoot_le`: the premise on
  the reference roots of the probe-ball leaf reduction, from the conclusion of the reference-root
  frame at the top tuned pair at the leaf's data alone (a REDUCTION).

## References

* QED3.tex 31a47c5: l.13338–13342, l.13484–13491, l.15869–15870, l.16140–16145, l.17911,
  l.18195–18200, l.18413–18421, l.19335–19354, l.19808–19816.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace CubicalCochain
open scoped Real ContDiff

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix

/-- WEAKER THAN THE PRINT, said first: everything said first in
`exists_chargeCeiling_ofReal_referenceFreeCoeff_eq_iteratedDeriv_chamberStopFreeLog`, whose closed
premises are discharged here at the leaf's data; the base cell only.
**The reference coefficients of the leaf are the jets of the stop free logarithm, at the leaf's
data** (QED3.tex 31a47c5 `c_m = N_0^{(m)}(0)` l.17911 with eq:interacting-one-cell-free-log
l.18195–18200, at the data of eq:rgfl-physical-scales l.13338–13342 and eq:rgfl-reference-stop
l.13484–13491), a THEOREM: no premise is another statement's conclusion. For `0 < ρ ≤ 1` and odd
`L ≥ 13`, eventually in the block exponent `m`, for every `0 < m̄ ≤ 1` there is a ceiling
`e₀ > 0` such that for every charge `0 < e ≤ e₀` and every leaf datum (`v_K = -log(e√h)`,
`h = L^{⌊log_L m̄⁻¹⌋}`, `T_r + 1 = m + i_0`, `L ℓ = L^{T_r + ⌊log_L m̄⁻¹⌋}`,
`K = N + ⌊log_L m̄⁻¹⌋ ≥ 3`), at the stop `k₀ + 1 = k_*`, the charges `q_i = e^{-v̂_{K-i}}`, the
seam `α_χ(i) = π/q_i`, every smooth probe `β` supported in `B(z, r)` with first and second
partial derivatives bounded by `B > 0`, every lattice point `x` whose ball `B(z + ηx, r + 2)` lies
in `[pη/16, 7pη/16]³` (`η = L^{-N}`, `p = ℓ L^N`) and the source `ĉ₀` of the base cell: for
every `d`, `referenceFreeCoeff (L p) p W ρ m̄ η (ηx) β d = (e^{ℓ₀})^{(d)}(0)`,
`ℓ₀ = chamberStopFreeLog` at the stop and the fine mass `μ̂_K`. The ceiling does not depend on
the probe. This is the premise `hid` of `referenceRoot_chamberTunedPair_le_of_forall_order_le`.
Proof: that statement at `ε = ε̄`, `α_h = 1/2`, `n = L p`, `m_ref = m̄` (`m̄ η = μ̂_K`,
`depthMass_eq_bareMass`); the conditions on `L^m` eventually
(`eventually_dvd_pow_and_odd_div_and_lt_pow_and_le`); the regime
(`exists_chargeCeiling_leafData_regime`), the level data (`chamberFlowSide_data_of_stopDepth_lt`,
`levelData_of_eq_exp_neg_depthLogCharge`) and the tori (`stopLevel_scales_of_three_le`,
`pow_mul_chamberFlowSide_eq`); the stop charge and the smallness condition
(`exists_chargeCeiling_stopSmallness_referenceStop`). -/
theorem exists_chargeCeiling_referenceFreeCoeff_eq_iteratedDeriv_chamberStopFreeLog_leafData
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {L : ℕ} [NeZero L] (hL : Odd L) (hL13 : 13 ≤ L) :
    ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
    ∀ (vK : ℝ) (Tr N K ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
    ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m 2 Tr K vK →
    ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
    ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
    ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (r B : ℝ), 0 ≤ r → 0 < B →
      (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
    ∀ x : ProbeLattice,
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
    ∀ ĉ₀ : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
        chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
      (∀ l, ĉ₀ l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
          (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
          (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
            (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β 0) (LatticeLink.equivCubicalCell l)) →
    ∀ dd : ℕ, (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
        ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β dd : ℂ) =
      iteratedDeriv dd (fun s ↦ Complex.exp
        (chamberStopFreeLog ρ L m Tr K (k₀ + 1) (depthMass L mbar K) q αχ ĉ₀ s)) 0 := by
  have hL5 : 5 ≤ L := by omega
  have hL1 : 1 < L := by omega
  have hL2 : 2 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1r : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1.le
  obtain ⟨a', -, ē₀, hē₀, 𝒮, -, M₀, H⟩ :=
    exists_chargeCeiling_ofReal_referenceFreeCoeff_eq_iteratedDeriv_chamberStopFreeLog hρ hρ1 L
      hL hL5 (ε := orderedEpsilon) (by norm_num [orderedEpsilon]) (by norm_num [orderedEpsilon])
      (αh := 1 / 2) (by norm_num) (by norm_num)
  filter_upwards [eventually_dvd_pow_and_odd_div_and_lt_pow_and_le hL hL5
    (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2) M₀] with m hm
  intro mbar hmbar hmbar1
  obtain ⟨eb, heb, R⟩ := exists_chargeCeiling_leafData_regime hL2 m
  have hh : (0 : ℝ) < ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    Nat.cast_pos.2 (pow_pos (by omega) _)
  have hsh : 0 < √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := Real.sqrt_pos.2 hh
  obtain ⟨es, hes, S⟩ := exists_chargeCeiling_stopSmallness_referenceStop hL1
    (by norm_num [orderedEpsilon] : (0 : ℝ) < orderedEpsilon) (by norm_num [orderedEpsilon])
    𝒮 0 0 0 0 le_rfl le_rfl le_rfl hh m (r := 2) (p₀ := 2) (by norm_num) le_rfl
  refine ⟨min (min (eb / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)) es)
    (ē₀ / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)),
    lt_min (lt_min (div_pos heb hsh) hes) (div_pos hē₀ hsh), ?_⟩
  intro e he he₀ vK Tr N K ℓ _ hvK hTr hℓ hKN hK3 k₀ hk₀ q hq αχ hαχ β z r B hr hB hβ hsupp hβ1
    hβ2 x hx ĉ₀ hĉ₀ dd
  have heb' : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤ eb :=
    (le_div_iff₀ hsh).1 ((he₀.trans (min_le_left _ _)).trans (min_le_left _ _))
  have hē' : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤ ē₀ :=
    (le_div_iff₀ hsh).1 (he₀.trans (min_le_right _ _))
  obtain ⟨hv15, hscale, h31, hT0, hsK, -, hexp⟩ := R mbar e vK Tr K hmbar he heb' hvK hTr hK3
  have hLN : (L : ℝ) ^ (-(N : ℤ)) * (L : ℝ) ^ N = 1 := by
    rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hL0.ne')]
  have hη : (L : ℝ) ^ (-(N : ℤ)) * ((L ^ K : ℕ) : ℝ) =
      ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    rw [hKN]
    simp only [Nat.cast_pow]
    rw [pow_add, ← mul_assoc, hLN, one_mul]
  obtain ⟨-, ha, hcharge, hcharge1, -, hf3, -, -⟩ :=
    S e he ((he₀.trans (min_le_left _ _)).trans (min_le_right _ _)) vK hvK Tr K hTr hK3 mbar _
      hmbar hη
  have hvK0 : 0 < vK := by linarith
  have hvK1 : 1 ≤ vK := by linarith
  obtain ⟨-, hkK, hlev, -⟩ :=
    chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK0 hscale h31 hT0 hsK
  obtain ⟨-, -, -, ⟨hKs, hN, -⟩, -⟩ :=
    stopLevel_scales_of_three_le hL1 hvK1 hscale h31 (Or.inr hTr) hK3 hmbar
  rw [← hk₀] at ha hcharge hcharge1 hf3 hkK hlev hKs hN
  have hd1 : L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) =
      L * (ℓ * L ^ N) := by
    rw [hN, ← pow_add, ← mul_assoc, hℓ, ← pow_add]
    congr 1
    omega
  have hn : L ^ 0 * (L * (L ^ m * chamberFlowSide L m Tr K 0)) = L * (ℓ * L ^ N) :=
    (pow_mul_chamberFlowSide_eq L m Tr K hlev (Nat.zero_le _)).trans hd1
  have hmref : mbar * (L : ℝ) ^ (-(N : ℤ)) = depthMass L mbar K := by
    rw [hKN]
    exact (depthMass_eq_bareMass L hmbar hmbar1 N).symm
  have hqk : q (k₀ + 1) ≤ ē₀ := by
    rw [hq]
    exact (hexp _).trans hē'
  obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := levelData_of_eq_exp_neg_depthLogCharge hq hαχ hkK hqk
  have hqk1 : q (k₀ + 1) ≤ 1 := by
    rw [hq]
    exact hcharge1
  have he4 : q (k₀ + 1) = e * √((L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ)) := by
    rw [hq]
    exact hcharge
  have hηk : (L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ) ≤
      ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    rcases ha with h5 | h5 <;> rw [h5]
    · exact div_le_self hh.le hL1r
    · exact div_le_self hh.le (one_le_pow₀ hL1r)
  have hf3' : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K)) *
      (1328 * 𝒮 ^ 2) * q (k₀ + 1) ^ (2 * orderedEpsilon) ≤ 1 / 2 := by
    rw [hq]
    exact hf3
  have hμ : 0 < (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K :=
    mul_pos (pow_pos hL0 _) (depthMass_pos hL1 hmbar K)
  exact H m Tr K (k₀ + 1) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2 (Nat.le_add_left 1 k₀) hlev
    mbar hmbar q αχ hq1 hq2 hq3 hq4 β z ((L : ℝ) ^ (-(N : ℤ))) r B (zpow_pos hL0 _)
    (zpow_le_one_of_nonpos₀ hL1r (by simp)) hr hB hβ hsupp hβ1 hβ2 (ℓ * L ^ N)
    (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) hd1 hx _ e he hqk1 he4 hηk ĉ₀ hĉ₀
    ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) hμ le_rfl hf3' hq5 (L * (ℓ * L ^ N)) hn mbar
    hmref dd

/-- WEAKER THAN THE PRINT, said first: everything said first in
`exists_norm_iteratedDeriv_cexp_chamberStopFreeLog_le_of_seam_flowStop`, whose premises are
discharged here at the leaf's data; the base cell only.
**eq:interacting-free-jet at the leaf's data, the probe's support ball fixed before the ceiling**
(QED3.tex 31a47c5 l.18413–18421 with eq:interacting-one-cell-free-log l.18195–18198, at the data
of eq:rgfl-physical-scales l.13338–13342 and eq:rgfl-reference-stop l.13484–13491; the support
cube `Q_β` fixed with the probe, l.15869–15870, l.16140–16145), a THEOREM: no premise is another
statement's conclusion. For `0 < ρ ≤ 1`, odd `L` with `61 c_X K_pol L^{-3/8+6/200} ≤ 1/16` and
every reflection eigenbasis `b_E`, eventually in `m`, for every `0 < m̄ ≤ 1`, every radius
`r ≥ 0` and every bound `B > 0` there is a ceiling `e₀ > 0` such that for every charge
`0 < e ≤ e₀`, every leaf datum (as in
`exists_chargeCeiling_referenceFreeCoeff_eq_iteratedDeriv_chamberStopFreeLog_leafData`), every
smooth probe `β` supported in `B(z, r)` with first and second partial derivatives bounded by `B`,
every lattice point `x` whose ball `B(z + ηx, r + 2)` lies in `[pη/16, 7pη/16]³` and the source
`ĉ₀` of the base cell: `|(e^{ℓ₀})^{(d)}(0)| ≤ d!·(1/2)/(4 r_t)^d` for `d ≠ 0`, with
`r_t = e_*^{3ε̄}/(1 + √h C_β)/4`, `C_β = 2√h (1 + h + 3h²) B`, `e_* = q_{k₀+1}`. This is the
premise `hjet` of `referenceRoot_chamberTunedPair_le_of_forall_order_le`. The ceiling depends on
`r` and `B` through `D_β = 2r + 4` and `C_β` (check 13 of the join design). Proof: that statement
at `ε = ε̄`, `α = 399/400`, `α_h = 1/2`, `κ = 2(decay₀ + 1)`, `C_F = 32 a e^{27(κ+2)}`,
`C_Pph = γ_w = 0`, `κ_d = 7 decay₀ + 7`, `p₀ = 9`, `r_f = 2`, `c_f = c_fl`, `D = 2r + 4` and the
mass `μ_* = L^{k_*} μ̂_K`: the regime (`exists_chargeCeiling_leafData_regime`), the stop condition
on `c_fl` (`stopConditions_stopLevel_of_mem_terminalCeilingSet`), the level data and the side
bounds (`chamberFlowSide_data_of_stopDepth_lt`, `stopLevel_scales_of_three_le`), `ℓ ≥ v_K`
(`le_natCast_of_mul_eq_pow_depthSizeExp`) for the cell fit, and the smallness conditions at
`(𝒮, C_d, K_pol, C_β, D_β)` (`exists_chargeCeiling_stopSmallness_referenceStop`). -/
theorem exists_chargeCeiling_norm_iteratedDeriv_cexp_chamberStopFreeLog_le_leafData
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {L : ℕ} [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ r B : ℝ, 0 ≤ r → 0 < B →
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
    ∀ (vK : ℝ) (Tr N K ℓ : ℕ),
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
    ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m 2 Tr K vK →
    ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
    ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
    ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace),
      (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
    ∀ x : ProbeLattice,
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
    ∀ ĉ₀ : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
        chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
      (∀ l, ĉ₀ l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
          (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
          (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
            (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β 0) (LatticeLink.equivCubicalCell l)) →
    ∀ h Cβ rt : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
      rt = q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ) / 4 →
    ∀ dd : ℕ, dd ≠ 0 →
      ‖iteratedDeriv dd (fun s ↦ Complex.exp
          (chamberStopFreeLog ρ L m Tr K (k₀ + 1) (depthMass L mbar K) q αχ ĉ₀ s)) 0‖ ≤
        (dd.factorial : ℝ) * (1 / 2) / (4 * rt) ^ dd := by
  obtain ⟨hL8, hL2400, hL2, hκd, hε0, hε200, hεα, hα0, hα1, -⟩ := leafData_flowParameters hLfl
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1r : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1.le
  have hL2r : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hd0 : (0 : ℝ) ≤ decay₀ := Polymer.decay₀_nonneg
  obtain ⟨𝒮, -, a, -, H0⟩ := exists_norm_iteratedDeriv_cexp_chamberStopFreeLog_le_of_seam_flowStop
    hρ hρ1 L hL hL8 hL2400 hα0 hα1 bE hbE hLfl hε0 hε200 hεα (αh := 1 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨-, -, H1⟩ := H0 (2 * (decay₀ + 1))
    (by nlinarith [mul_nonneg (sub_nonneg.2 hL2r) (by linarith : (0 : ℝ) ≤ decay₀ + 1)])
  filter_upwards [H1 (32 * a * Real.exp (27 * (2 * (decay₀ + 1) + 2))) 0 0 le_rfl le_rfl
    (7 * decay₀ + 7) le_rfl hκd, Filter.eventually_ge_atTop 2] with m hm hm2
  obtain ⟨ē, hē, H2⟩ := hm 9
  intro mbar hmbar hmbar1 r B hr hB
  have hh : (0 : ℝ) < ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    Nat.cast_pos.2 (pow_pos (by omega) _)
  have hsh : 0 < √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := Real.sqrt_pos.2 hh
  have hCd0 := determinantCalibConst_nonneg (32 * a * Real.exp (27 * (2 * (decay₀ + 1) + 2))) 0
    (γw := 0) (Nat.cast_nonneg (L ^ m))
  have hc₀ : (0 : ℝ) ≤ count₀ := by
    rw [Polymer.count₀_eq]
    positivity
  obtain ⟨eb, heb, R⟩ := exists_chargeCeiling_leafData_regime hL2 m
  obtain ⟨ec, hec, -, hecS, -⟩ := exists_chargeCeiling_stopConditions_reference_top hε0 le_rfl
    hL2 m (le_refl (1 : ℝ)) (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) one_pos
  obtain ⟨es, hes, S⟩ := exists_chargeCeiling_stopSmallness_referenceStop hL1 hε0
    (by norm_num [orderedEpsilon]) 𝒮
    (determinantCalibConst (32 * a * Real.exp (27 * (2 * (decay₀ + 1) + 2))) 0 0
      ((L ^ m : ℕ) : ℝ)) count₀
    (2 * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) * (1 + ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) +
      3 * ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ^ 2) * B) (2 * r + 4) hCd0 hc₀ (by linarith)
    hh m (r := 2) (p₀ := 2) (by norm_num) le_rfl
  refine ⟨min (min eb (min ec (min ē (Real.exp (-(2 * r + 6))))) /
    √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)) es, lt_min (div_pos (lt_min heb (lt_min hec
      (lt_min hē (Real.exp_pos _)))) hsh) hes, ?_⟩
  intro e he he₀ vK Tr N K ℓ hvK hTr hℓ hKN hK3 k₀ hk₀ q hq αχ hαχ β z hβ hsupp hβ1 hβ2 x hx ĉ₀
    hĉ₀ h Cβ rt hhd hCβ hrt dd hdd
  subst hhd hCβ hrt
  have hc : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤
      min eb (min ec (min ē (Real.exp (-(2 * r + 6))))) :=
    (le_div_iff₀ hsh).1 (he₀.trans (min_le_left _ _))
  have hceb := hc.trans (min_le_left _ _)
  have hcec := (hc.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcē := ((hc.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcr := ((hc.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨hv15, hscale, h31, hT0, hsK, -, hexp⟩ := R mbar e vK Tr K hmbar he hceb hvK hTr hK3
  have hexpv : Real.exp (-vK) = e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    rw [hvK, neg_neg, Real.exp_log (mul_pos he hsh)]
  have A1 := (stopConditions_stopLevel_of_mem_terminalCeilingSet hecS (hexpv.trans_le hcec) hT0
    hsK hmbar zero_le_one le_rfl le_rfl zero_le_one hk₀).2.2.2.2.2.2.2
  have A11 : Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 Tr K vK)) ≤ ē :=
    (hexp _).trans hcē
  have hLN : (L : ℝ) ^ (-(N : ℤ)) * (L : ℝ) ^ N = 1 := by
    rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hL0.ne')]
  have hη : (L : ℝ) ^ (-(N : ℤ)) * ((L ^ K : ℕ) : ℝ) =
      ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    rw [hKN]
    simp only [Nat.cast_pow]
    rw [pow_add, ← mul_assoc, hLN, one_mul]
  obtain ⟨-, ha, hcharge, hcharge1, hB0, hf3, hf4, -⟩ :=
    S e he (he₀.trans (min_le_right _ _)) vK hvK Tr K hTr hK3 mbar _ hmbar hη
  have hvK0 : 0 < vK := by linarith
  have hvK1 : 1 ≤ vK := by linarith
  obtain ⟨-, hkK, hlev, hside⟩ :=
    chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK0 hscale h31 hT0 hsK
  obtain ⟨-, -, -, ⟨hKs, hN, -, hsep, -⟩, -, hup⟩ :=
    stopLevel_scales_of_three_le hL1 hvK1 hscale h31 (Or.inr hTr) hK3 hmbar
  rw [← hk₀] at ha hcharge hcharge1 hB0 hf3 hf4 hkK hlev hside hKs hN hsep hup
  rw [← hq] at hB0 hf3 hf4
  have hd1 : L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) =
      L * (ℓ * L ^ N) := by
    rw [hN, ← pow_add, ← mul_assoc, hℓ, ← pow_add]
    congr 1
    omega
  have hb2 : 2 ≤ chamberFlowSide L m Tr K (k₀ + 1) := by
    have := (hside (k₀ + 1) le_rfl).2
    omega
  have hb3 : 31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m Tr K (k₀ + 1) : ℕ) : ℝ) := by
    have hcast : ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ) =
        (L : ℝ) ^ m * ((L * chamberFlowSide L m Tr K (k₀ + 1) : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hcast] at hsep
    have h1 := le_of_mul_le_mul_left hsep (pow_pos hL0 m)
    have h2 : vK ≤ depthLogCharge L vK (K - (k₀ + 1)) := le_depthLogCharge hL1.le _
    have h3 : vK ^ 2 ≤ depthLogCharge L vK (K - (k₀ + 1)) ^ 2 := pow_le_pow_left₀ hvK0.le h2 2
    linarith
  have hb4 : ∀ j ≤ k₀ + 1, (L : ℝ) ^ j * depthMass L mbar K ≤ 1 := fun j hj ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1r hj) (depthMass_pos hL1 hmbar K).le).trans
      hup
  have hη0 : 0 < (L : ℝ) ^ (-(N : ℤ)) := zpow_pos hL0 _
  have hη1 : (L : ℝ) ^ (-(N : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hL1r (by simp)
  have hℓv : vK ≤ ℓ := le_natCast_of_mul_eq_pow_depthSizeExp hL1 hm2 hvK1 hTr hℓ
  have hvr : 2 * r + 6 ≤ vK := by
    have h2 := Real.log_le_log (mul_pos he hsh) hcr
    rw [Real.log_exp] at h2
    rw [hvK]
    linarith
  have hc9 : 2 * (r + 3 * (L : ℝ) ^ (-(N : ℤ)) / 2 + (L : ℝ) ^ (-(N : ℤ))) <
      ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) : ℕ) : ℝ) *
        (L : ℝ) ^ (-(N : ℤ)) := by
    rw [hd1]
    have hp : ((L * (ℓ * L ^ N) : ℕ) : ℝ) * (L : ℝ) ^ (-(N : ℤ)) = (L : ℝ) * ℓ := by
      push_cast
      linear_combination ((L : ℝ) * ℓ) * hLN
    rw [hp]
    have hLℓ : (ℓ : ℝ) ≤ L * ℓ := le_mul_of_one_le_left (Nat.cast_nonneg _) hL1r
    linarith
  have hqk1 : q (k₀ + 1) ≤ 1 := by
    rw [hq]
    exact hcharge1
  have he4 : q (k₀ + 1) = e * √((L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ)) := by
    rw [hq]
    exact hcharge
  have hμ : 0 < (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K :=
    mul_pos (pow_pos hL0 _) (depthMass_pos hL1 hmbar K)
  have hc0 : ĉ₀ = fun l ↦ e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
        (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
        (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β 0) (LatticeLink.equivCubicalCell l) :=
    funext hĉ₀
  subst hc0
  exact H2 2 Tr K vK mbar orderedFluctuationConstant A1 hv15 le_rfl hscale h31 hT0 hsK
    orderedFluctuationConstant_eq_sizeConst_mul_count₀.ge (by norm_num) hmbar A11 k₀ hk₀ hlev hb2
    hb3 hb4 q hq αχ hαχ _ rfl β z ((L : ℝ) ^ (-(N : ℤ))) r B hη0 hη1 hr hB hβ hsupp hβ1 hβ2 hc9
    (ℓ * L ^ N) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) hd1 hx _ e _ (2 * r + 4) hh he hqk1 he4 ha
    rfl le_rfl (fun c l ↦ e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
        (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
        (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β c) (LatticeLink.equivCubicalCell l))
    (fun _ _ ↦ rfl) ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) hμ le_rfl hf3 hf4 hB0 0 dd hdd

/-- WEAKER THAN THE PRINT, said first: a REDUCTION, NOT the source statement; its one premise
`hΘ` is the conclusion of the reference-root frame at the top tuned pair
(`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement_freeLog`) at the leaf's
data; for `ρ < 1` it is proved from the four named premises of the join (owed) by
`forall_order_referenceRoot_le_leafData_of_stopPremises_compact`, and this statement's conclusion
from them by `referenceRoot_chamberTunedPair_le_probeBall_of_stopPremises`
(ReferenceStopFieldJoinTheta); the probe class is smooth with compact support.
**The premise on the reference roots of the probe-ball leaf reduction from the reference error at
the top tuned pair alone** (QED3.tex 31a47c5 eq:transfer-terminal-input l.19808–19816 from
eq:interacting-final-terminal-error l.19346–19354, proof l.19409–19420; the support cube fixed
with the probe, l.15869–15870, l.16140–16145). PREMISES, named first: `hβ`, every admitted probe
is smooth with compact support; `hΘ`, for every admitted probe supported in `B(z, r)` with first
and second partial derivatives bounded by `B > 0`, below a charge ceiling and beyond a cutoff,
at every admitted placement and at the frame's choices (the stop `k₀ + 1 = k_*`,
`q_i = e^{-v̂_{K-i}}`, `α_χ(i) = π/q_i`, the source `ĉ₀` of the base cell,
`C_β = 2√h (1 + h + 3h²) B`, `r_t = e_*^{3ε̄}/(1 + √h C_β)/4`, `κ̄_1 = 6 e_*^{1/4-9ε̄}`,
`s = 1/2`), some `ν` with the reference-root bound at every order `1 ≤ d ≤ 4` and every real
`c₀` equal to the `d`-th jet of `e^{ℓ₀}`: the conclusion of that frame at the torus `L ℓ L^N`,
the period `ℓ L^N`, the mesh `L^{-N}`, the root mass `μ̂_K + m_t` of the top tuned pair and the
root charge `q_0`. CONCLUSION: the premise `hroot` of
`exists_commonPair_referenceWick_le_of_referenceRemainder_probeBall`, token for token, at
`C_ref = 3·10⁵ (1 + √h C_β)⁴ h^{1/8}` (after the probe and the mass, before the charge). Proof:
`referenceRoot_chamberTunedPair_le_of_forall_order_le` with `hid`
(`exists_chargeCeiling_referenceFreeCoeff_eq_iteratedDeriv_chamberStopFreeLog_leafData`), `hjet`
(`exists_chargeCeiling_norm_iteratedDeriv_cexp_chamberStopFreeLog_le_leafData`), the stop scale
(`exists_chargeCeiling_leafData_stopScale`) and the bound `B` of the probe
(`exists_abs_partialDeriv_le`, `exists_abs_partialDeriv_partialDeriv_le`). No mass gap is
claimed. -/
theorem referenceRoot_chamberTunedPair_le_probeBall_of_forall_order_referenceRoot_le {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (hβ : ∀ p, adm p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν) ∧ HasCompactSupport (β p μ ν))
    (hΘ : ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
      ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
      ∀ B : ℝ, 0 < B → (∀ i μ ν y, |partialDeriv i (β p μ ν) y| ≤ B) →
        (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β p μ ν)) y| ≤ B) →
      ∃ eΘ : ℝ, 0 < eΘ ∧ ∀ e : ℝ, 0 < e → e ≤ eΘ →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ NΘ : ℕ, ∀ N, NΘ ≤ N → ∀ x : ProbeLattice,
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
      ∀ K k₀ : ℕ, K = N + (Int.log L mbar⁻¹).toNat → k₀ + 1 = stopLevel L m 2 Tr K vK →
      ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
      ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
      ∀ ĉ₀ : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
          chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
        (∀ l, ĉ₀ l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
            (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
            (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
              (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 0)
            (LatticeLink.equivCubicalCell l)) →
      ∀ h Cβ rt κ₁ sκ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
        Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
        rt = q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ) / 4 →
        κ₁ = 6 * q (k₀ + 1) ^ (1 / 4 - 9 * orderedEpsilon) → sκ = 1 / 2 →
      ∃ ν : ℝ, ∀ dd : ℕ, dd ≠ 0 → dd ≤ 4 → ∀ c₀ : ℝ,
        (c₀ : ℂ) = iteratedDeriv dd (fun s ↦ Complex.exp
          (chamberStopFreeLog ρ L m Tr K (k₀ + 1) (depthMass L mbar K) q αχ ĉ₀ s)) 0 →
        referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
            (depthMass L mbar K + (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon
              (399 / 400) (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1)
            (q 0) ((L : ℝ) ^ (-(N : ℤ))) e c₀ (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p)
            dd ≤
            (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ∧
          (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ≤
            8 * (dd.factorial : ℝ) / rt ^ dd * κ₁ ^ sκ) :
    ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
      ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
      ∃ Cref eθ : ℝ, 0 < eθ ∧ ∀ e : ℝ, 0 < e → e ≤ eθ →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ Nθ : ℕ, ∀ N, Nθ ≤ N → ∀ x : ProbeLattice,
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
      referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon) ∧
      (1 + |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2|) *
        referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon) := by
  intro L _ hLo hLfl κb _ bE hbE
  obtain ⟨hL8, -⟩ := leafData_flowParameters hLfl
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  filter_upwards [hΘ L hLo hLfl bE hbE,
    exists_chargeCeiling_referenceFreeCoeff_eq_iteratedDeriv_chamberStopFreeLog_leafData hρ hρ1
      hLo hL13,
    exists_chargeCeiling_norm_iteratedDeriv_cexp_chamberStopFreeLog_le_leafData hρ hρ1 hLo hLfl
      bE hbE] with m HΘ H3 H4
  intro mbar hmbar hmbar1 p hp z r hsupp hr
  obtain ⟨B₁, hB₁⟩ := exists_abs_partialDeriv_le (hβ p hp)
  obtain ⟨B₂, hB₂⟩ := exists_abs_partialDeriv_partialDeriv_le (hβ p hp)
  have hB : 0 < max (max B₁ B₂) 1 := lt_max_of_lt_right one_pos
  have hBd1 : ∀ i μ ν y, |partialDeriv i (β p μ ν) y| ≤ max (max B₁ B₂) 1 :=
    fun i μ ν y ↦ (hB₁ i μ ν y).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hBd2 : ∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β p μ ν)) y| ≤
      max (max B₁ B₂) 1 :=
    fun i i' μ ν y ↦ (hB₂ i i' μ ν y).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hβs : ∀ μ ν, ContDiff ℝ ∞ (β p μ ν) := fun μ ν ↦ (hβ p hp μ ν).1
  obtain ⟨eΘ, heΘ, HΘ'⟩ := HΘ mbar hmbar hmbar1 p hp z r hsupp hr _ hB hBd1 hBd2
  obtain ⟨e3, he3, H3'⟩ := H3 mbar hmbar hmbar1
  obtain ⟨e4, he4, H4'⟩ := H4 mbar hmbar hmbar1 r _ hr hB
  obtain ⟨e2, he2, H2⟩ := exists_chargeCeiling_leafData_stopScale hL1 m hmbar
  have hh1 : (1 : ℝ) ≤ ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))
  refine ⟨3 * 10 ^ 5 * (1 + √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) *
      (2 * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) *
        (1 + ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) +
          3 * ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ^ 2) * max (max B₁ B₂) 1)) ^ 4 *
      ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ^ ((1 : ℝ) / 8),
    min (min eΘ e3) (min e4 e2), lt_min (lt_min heΘ he3) (lt_min he4 he2), ?_⟩
  intro e he hle vK Tr ℓ _ hvK hTr hℓ
  obtain ⟨NΘ, HN⟩ := HΘ' e he (hle.trans ((min_le_left _ _).trans (min_le_left _ _))) vK Tr ℓ
    hvK hTr hℓ
  refine ⟨max NΘ 3, fun N hN x hx ↦ ?_⟩
  have hK3 : 3 ≤ N + (Int.log L mbar⁻¹).toNat :=
    ((le_max_right _ _).trans hN).trans (Nat.le_add_right _ _)
  obtain ⟨hk1, ha, hes, hes1⟩ := H2 e he (hle.trans ((min_le_right _ _).trans
    (min_le_right _ _))) vK Tr N (N + (Int.log L mbar⁻¹).toNat) hvK hTr rfl hK3
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, k₀ + 1 = stopLevel L m 2 Tr (N + (Int.log L mbar⁻¹).toNat) vK :=
    ⟨_, Nat.sub_add_cancel hk1⟩
  rw [← hk₀] at ha hes hes1
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℝ, ∀ i,
      q i = Real.exp (-depthLogCharge L vK (N + (Int.log L mbar⁻¹).toNat - i)) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨αχ, hαχ⟩ : ∃ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ,
      ∀ i, αχ i = fun _ ↦ Real.pi / q i := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨ĉ₀, hĉ₀⟩ : ∃ ĉ₀ : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
      chamberFlowSide L m Tr (N + (Int.log L mbar⁻¹).toNat) (k₀ + 1))))) (Fin 3) → ℝ,
      ∀ l, ĉ₀ l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr
          (N + (Int.log L mbar⁻¹).toNat) (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
          (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
            (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 0)
          (LatticeLink.equivCubicalCell l) := ⟨_, fun _ ↦ rfl⟩
  have hid := H3' e he (hle.trans ((min_le_left _ _).trans (min_le_right _ _))) vK Tr N
    (N + (Int.log L mbar⁻¹).toNat) ℓ hvK hTr hℓ rfl hK3 k₀ hk₀ q hq αχ hαχ (β p) z r _ hr hB
    hβs hsupp hBd1 hBd2 x hx ĉ₀ hĉ₀
  have hjet := H4' e he (hle.trans ((min_le_right _ _).trans (min_le_left _ _))) vK Tr N
    (N + (Int.log L mbar⁻¹).toNat) ℓ hvK hTr hℓ rfl hK3 k₀ hk₀ q hq αχ hαχ (β p) z hβs hsupp
    hBd1 hBd2 x hx ĉ₀ hĉ₀ _ _ _ rfl rfl rfl
  obtain ⟨ν, hν⟩ := HN N ((le_max_left _ _).trans hN) x hx (N + (Int.log L mbar⁻¹).toNat) k₀ rfl
    hk₀ q hq αχ hαχ ĉ₀ hĉ₀ _ _ _ _ _ rfl rfl rfl rfl rfl
  have hCβ0 : 0 ≤ 2 * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) *
      (1 + ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) +
        3 * ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ^ 2) * max (max B₁ B₂) 1 :=
    mul_nonneg (by positivity) hB.le
  exact referenceRoot_chamberTunedPair_le_of_forall_order_le bE x (β p) q αχ ĉ₀ hν hid hjet rfl
    hmbar hmbar1 he hvK hTr rfl hK3 hq ((hq _).trans_le hes1) ((hq _).trans hes) ha hh1 hCβ0 rfl
    rfl rfl

end AbelianGauge

/-- info:
'AbelianGauge.exists_chargeCeiling_referenceFreeCoeff_eq_iteratedDeriv_chamberStopFreeLog_leafData'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_referenceFreeCoeff_eq_iteratedDeriv_chamberStopFreeLog_leafData

/-- info:
'AbelianGauge.exists_chargeCeiling_norm_iteratedDeriv_cexp_chamberStopFreeLog_le_leafData'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_norm_iteratedDeriv_cexp_chamberStopFreeLog_le_leafData

/-- info:
'AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_forall_order_referenceRoot_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_forall_order_referenceRoot_le
