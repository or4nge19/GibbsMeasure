/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceTerminalInputJet
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceProjectedScalarBounds
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopObjects
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopSmallnessScales

/-!
# The reference roots of the leaf reduction from the reference error at the top tuned pair

QED3.tex 31a47c5 eq:transfer-terminal-input (l.19808–19816) read off thm:interacting-reference-error
(eq:interacting-Theta-bound l.19335–19345, eq:interacting-final-terminal-error l.19346–19354, proof
l.19409–19420) at the data of the leaf reduction: the torus `n = L ℓ L^N`, the cell period
`p = ℓ L^N`, the mesh `η = L^{-N}`, the mass `m̄ L^{-N} + m_t` of the named pair `P_N(e)`, the
charge `e √(L^{-N})` (eq:rgfl-physical-scales l.13338–13342, `P_N(e)` l.13738–13747).

* `referenceRoot_chamberTunedPair_le_of_forall_order_le`: the two bounds of the premise on the
  reference roots of the leaf reduction, in its own tokens, from three facts stated at the
  data of the reference error at the top tuned pair (a data-level REDUCTION).
* `exists_chargeCeiling_leafData_stopScale`: at the leaf's data below one ceiling on `e`, the stop
  level is at least one, the stop mesh is `h/L` or `h/L²` with `h = L^{⌊log_L m̄⁻¹⌋}`, the stop
  charge is `e √(a_*)` and at most `1` (eq:rgfl-reference-stop l.13484–13491).
* `exists_referenceRootLeafConversion_conditions`: the closed premises of the reduction together at
  the leaf's data, at every small charge, every mass and every probe bound.

## References

* QED3.tex 31a47c5: l.13338–13342, l.13484–13491, l.13738–13747, l.17911, l.18413–18421,
  l.19335–19354, l.19409–19420, l.19808–19816.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace CubicalCochain
open scoped Real

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix

/-- WEAKER THAN THE PRINT, said first: a REDUCTION at fixed data, NOT the source statement; the
constant is chosen by the caller in the order of the leaf (after the probe and the mass, before the
charge) only through `h` and `C_β`.
**eq:transfer-terminal-input at the data of the leaf reduction from the reference error at the top
tuned pair** (QED3.tex 31a47c5 l.19808–19816 from eq:interacting-final-terminal-error
l.19346–19354, proof l.19409–19420). PREMISES, named first, each the conclusion of a statement at
these data: `hΘ`, the reference-root bound at every order `1 ≤ d ≤ 4` and every real `c_0` equal to
the `d`-th jet of `e^{ℓ_0}` (the conclusion of
`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement_freeLog` at `n_R` the torus
of the leaf, `p = ℓ L^N`, `η = L^{-N}`, the base cell `c_1 = 0`, the root mass
`μ̂_K + m_t` with `m_t` the mass of the tuned flow pair of the top torus `T_r + 1`, the root charge
`q_0`, its free logarithm `ℓ_0 = chamberStopFreeLog` at the stop level `k_0 + 1`); `hid`, the free
coefficients are these jets (the conclusion of
`exists_chargeCeiling_ofReal_referenceFreeCoeff_eq_iteratedDeriv_chamberStopFreeLog` at
`m_ref = m̄`); `hjet`, the free jet `|(e^{ℓ_0})^{(d)}(0)| ≤ d!·(1/2)/(4r)^d` (the conclusion of
`exists_norm_iteratedDeriv_cexp_chamberStopFreeLog_le_of_seam_flowStop` at the cell `0`). Closed
conditions: the leaf's data (`0 < m̄ ≤ 1`, `e > 0`, `v_K = -log(e√h')`, `T_r + 1 = m + i_0`,
`K = N + ⌊log_L m̄⁻¹⌋ ≥ 3`), `q_i = e^{-v̂_{K-i}}`, `q_{k_0+1} ≤ 1`, the stop charge
`q_{k_0+1} = e √(a_*)` with `a_* = η L^{k_0+1} ∈ {h/L, h/L²}`, `h ≥ 1`, `C_β ≥ 0`, the radius
`r = q_{k_0+1}^{3ε̄}/(1 + √h C_β)/4`, `κ = 6 q_{k_0+1}^{1/4-9ε̄}`, `s = 1/2`
(`exists_referenceRootLeafConversion_conditions` meets them together).
CONCLUSION, in the tokens of the premise `hroot` of
`exists_commonPair_referenceWick_le_of_referenceRemainder_midCell`: at the torus `L ℓ L^N`, the mass
`m̄ L^{-N} + (P_N(e))_1`, the charge `e √(L^{-N})`, the mesh `L^{-N}` and the coefficients
`c_4`, `c_2` of the base cell, `Θ_4 ≤ C_ref e^𝔢` and `(1 + |c_2|) Θ_2 ≤ C_ref e^𝔢` with
`C_ref = 3·10⁵ (1 + √h C_β)⁴ h^{1/8}` and `𝔢 = (1/4 - 9ε̄)/2 - 12ε̄`.
Proof: `referenceRoot_le_mul_rpow_of_forall_le_of_eq_iteratedDeriv_cexp` at `e_* = q_{k_0+1}`,
`C_b = 1 + √h C_β`; the mass, the charge and the pair by
`depthMass_charge_chamberTunedPair_of_leafData`. -/
theorem referenceRoot_chamberTunedPair_le_of_forall_order_le {ρ : ℝ} {L : ℕ} [NeZero L]
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {m Tr N K k₀ ℓ nR : ℕ} [NeZero ℓ] [NeZero nR] {mbar e vK h Cβ rt κ₁ sκ ν : ℝ}
    (x : ProbeLattice) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (q : ℕ → ℝ)
    (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
    (ĉ₀ : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
      (k₀ + 1))))) (Fin 3) → ℝ)
    (hΘ : ∀ dd : ℕ, dd ≠ 0 → dd ≤ 4 → ∀ c₀ : ℝ,
      (c₀ : ℂ) = iteratedDeriv dd (fun s ↦ Complex.exp
        (chamberStopFreeLog ρ L m Tr K (k₀ + 1) (depthMass L mbar K) q αχ ĉ₀ s)) 0 →
      referenceRoot nR (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (depthMass L mbar K + (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1)
          (q 0) ((L : ℝ) ^ (-(N : ℤ))) e c₀ (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β dd ≤
          (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ∧
        (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ≤
          8 * (dd.factorial : ℝ) / rt ^ dd * κ₁ ^ sκ)
    (hid : ∀ dd : ℕ, (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ
        mbar ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β dd : ℂ) =
      iteratedDeriv dd (fun s ↦ Complex.exp
        (chamberStopFreeLog ρ L m Tr K (k₀ + 1) (depthMass L mbar K) q αχ ĉ₀ s)) 0)
    (hjet : ∀ dd : ℕ, dd ≠ 0 →
      ‖iteratedDeriv dd (fun s ↦ Complex.exp
          (chamberStopFreeLog ρ L m Tr K (k₀ + 1) (depthMass L mbar K) q αχ ĉ₀ s)) 0‖ ≤
        (dd.factorial : ℝ) * (1 / 2) / (4 * rt) ^ dd)
    (hnR : nR = L * (ℓ * L ^ N)) (hmbar : 0 < mbar) (hmbar1 : mbar ≤ 1) (he : 0 < e)
    (hvK : vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)))
    (hTr : Tr + 1 = m + depthSizeExp L 2 vK 0) (hKN : K = N + (Int.log L mbar⁻¹).toNat)
    (hK3 : 3 ≤ K) (hq : ∀ i, q i = Real.exp (-depthLogCharge L vK (K - i)))
    (hq1 : q (k₀ + 1) ≤ 1)
    (he4 : q (k₀ + 1) = e * √((L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ)))
    (he5 : (L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ∨
      (L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ^ 2)
    (hh : 1 ≤ h) (hCβ : 0 ≤ Cβ)
    (hrt : rt = q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ) / 4)
    (hκ : κ₁ = 6 * q (k₀ + 1) ^ (1 / 4 - 9 * orderedEpsilon)) (hs : sκ = 1 / 2) :
    referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
        (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
        (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
        (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β 4)
        (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β 4 ≤
      3 * 10 ^ 5 * (1 + √h * Cβ) ^ 4 * h ^ ((1 : ℝ) / 8) *
        e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon) ∧
    (1 + |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
        ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β 2|) *
      referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
        (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
        (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
        (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β 2)
        (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β 2 ≤
      3 * 10 ^ 5 * (1 + √h * Cβ) ^ 4 * h ^ ((1 : ℝ) / 8) *
        e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon) := by
  subst hnR
  obtain ⟨hdm, hq0', hpair⟩ := depthMass_charge_chamberTunedPair_of_leafData (ρ := ρ) (m := m)
    (ε := orderedEpsilon) (α := 399 / 400) (κ := 7 * decay₀ + 7) bE ((9 : ℕ) : ℝ) hmbar hmbar1
    he hvK hTr hKN hK3
  have hq0 : q 0 = e * √((L : ℝ) ^ (-(N : ℤ))) := by
    rw [hq 0, Nat.sub_zero]
    exact hq0'
  have hes0 : 0 < q (k₀ + 1) := by
    rw [hq]
    exact Real.exp_pos _
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  have hah : (L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ) ≤ h := by
    rcases he5 with h5 | h5 <;> rw [h5]
    · exact div_le_self hh0 hL1
    · exact div_le_self hh0 (one_le_pow₀ hL1)
  have hesh : q (k₀ + 1) ≤ e * √h := by
    rw [he4]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hah) he.le
  have hCb : (1 : ℝ) ≤ 1 + √h * Cβ :=
    le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) hCβ)
  have hrt' : rt = q (k₀ + 1) ^ (3 * orderedEpsilon) / (4 * (1 + √h * Cβ)) := by
    rw [hrt, div_div, mul_comm (1 + √h * Cβ) 4]
  have H := referenceRoot_le_mul_rpow_of_forall_le_of_eq_iteratedDeriv_cexp
    (n := L * (ℓ * L ^ N)) (p := ℓ * L ^ N) (L := L) ![6, 6 * √2, 6 * √2, 6] ρ
    (depthMass L mbar K + (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
      (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1) (q 0) ((L : ℝ) ^ (-(N : ℤ))) e
    (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β (nF := L * (ℓ * L ^ N)) (pF := ℓ * L ^ N)
    ![6, 6 * √2, 6 * √2, 6] ρ mbar ((L : ℝ) ^ (-(N : ℤ)))
    (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) β
    (ℓ := chamberStopFreeLog ρ L m Tr K (k₀ + 1) (depthMass L mbar K) q αχ ĉ₀)
    (es := q (k₀ + 1)) (Cb := 1 + √h * Cβ) (ε := orderedEpsilon) (h := h)
    hΘ hid hjet hes0 hq1 hCb hrt' hκ hs (by norm_num [orderedEpsilon])
    (by norm_num [orderedEpsilon]) hh he hesh
  rw [hdm, hq0, ← hpair] at H
  exact H

/-- **The stop scale at the leaf's data below one charge ceiling** (QED3.tex 31a47c5
eq:rgfl-reference-stop l.13484–13491 with eq:rgfl-physical-scales l.13338–13342, at `r = 2`): for
`L > 1`, every block exponent `m` and every `m̄ > 0` there is a ceiling `e_0 > 0` such that for
every charge `0 < e ≤ e_0`, `v_K = -log(e √h)` with `h = L^{⌊log_L m̄⁻¹⌋}`, every reference side
`T_r + 1 = m + i_0` and every cutoff `K = N + ⌊log_L m̄⁻¹⌋ ≥ 3`, at the mesh `η = L^{-N}`: the stop
level `k_* = stopLevel L m 2 T_r K v_K` is at least `1`; the stop mesh `a_* = η L^{k_*}` is `h/L`
or `h/L²`; the stop charge `e^{-v̂_{K-k_*}}` is `e √(a_*)` and at most `1`. Proof:
`exists_chargeCeiling_stopSmallness_referenceStop` at this `h` (its response conditions, at zero
constants, are not used) with `η L^K = h`. -/
theorem exists_chargeCeiling_leafData_stopScale {L : ℕ} [NeZero L] (hL : 1 < L) (m : ℕ)
    {mbar : ℝ} (hmbar : 0 < mbar) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∀ (vK : ℝ) (Tr N K : ℕ),
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
      1 ≤ stopLevel L m 2 Tr K vK ∧
      ((L : ℝ) ^ (-(N : ℤ)) * ((L ^ stopLevel L m 2 Tr K vK : ℕ) : ℝ) =
          ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) / L ∨
        (L : ℝ) ^ (-(N : ℤ)) * ((L ^ stopLevel L m 2 Tr K vK : ℕ) : ℝ) =
          ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) / L ^ 2) ∧
      Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 Tr K vK)) =
        e * √((L : ℝ) ^ (-(N : ℤ)) * ((L ^ stopLevel L m 2 Tr K vK : ℕ) : ℝ)) ∧
      Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 Tr K vK)) ≤ 1 := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hh : (0 : ℝ) < ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    Nat.cast_pos.2 (pow_pos (by omega) _)
  obtain ⟨e₀, he₀, H⟩ := exists_chargeCeiling_stopSmallness_referenceStop hL
    (by norm_num : (0 : ℝ) < 1 / 200) (by norm_num) 1 0 0 0 0 le_rfl le_rfl le_rfl hh m
    (r := 2) (p₀ := 2) (by norm_num) le_rfl
  refine ⟨e₀, he₀, fun e he he₀' vK Tr N K hvK hTr hKN hK3 ↦ ?_⟩
  have hLN : (L : ℝ) ^ (-(N : ℤ)) * (L : ℝ) ^ N = 1 := by
    rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hL0.ne')]
  have hη : (L : ℝ) ^ (-(N : ℤ)) * ((L ^ K : ℕ) : ℝ) =
      ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    rw [hKN]
    simp only [Nat.cast_pow]
    rw [pow_add, ← mul_assoc, hLN, one_mul]
  obtain ⟨hk, ha, hes, hes1, -⟩ := H e he he₀' vK hvK Tr K hTr hK3 mbar _ hmbar hη
  refine ⟨?_, ha, hes, hes1⟩
  rcases hk with hk | hk <;> omega

/-- **The closed premises of `referenceRoot_chamberTunedPair_le_of_forall_order_le` together at the
leaf's data** (a witness at non-constant data): for `L > 1`, every block exponent `m` and every
`0 < m̄ ≤ 1` there is a ceiling `e_0 > 0` such that for every charge `0 < e ≤ e_0`, every leaf
datum (`v_K = -log(e √h)`, `T_r + 1 = m + i_0`, `K = N + ⌊log_L m̄⁻¹⌋ ≥ 3`) and every probe bound
`B ≥ 0`, the choices `k_0 + 1 = k_*`, `q_i = e^{-v̂_{K-i}}`, `h = L^{⌊log_L m̄⁻¹⌋}`,
`C_β = 2 √h (1 + h + 3h²) B` (the probe constant of the reference frames), the radius
`r = q_{k_0+1}^{3ε̄}/(1 + √h C_β)/4`, `κ = 6 q_{k_0+1}^{1/4-9ε̄}` and `s = 1/2` meet the closed
premises of the reduction. The premises `hΘ`, `hid`, `hjet` are conclusions of the reference-root
frame, of the free coefficients and of the free jet; they are not witnessed here. Proof:
`exists_chargeCeiling_leafData_stopScale`. -/
theorem exists_referenceRootLeafConversion_conditions {L : ℕ} [NeZero L] (hL : 1 < L) (m : ℕ)
    {mbar : ℝ} (hmbar : 0 < mbar) (hmbar1 : mbar ≤ 1) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∀ (vK : ℝ) (Tr N K : ℕ),
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
      ∀ B : ℝ, 0 ≤ B →
      ∃ (k₀ : ℕ) (q : ℕ → ℝ) (h Cβ rt κ₁ sκ : ℝ),
        k₀ + 1 = stopLevel L m 2 Tr K vK ∧ 0 < mbar ∧ mbar ≤ 1 ∧ 0 < e ∧
        (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) ∧ q (k₀ + 1) ≤ 1 ∧
        q (k₀ + 1) = e * √((L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ)) ∧
        ((L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ∨
          (L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ^ 2) ∧
        1 ≤ h ∧ Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B ∧ 0 ≤ Cβ ∧
        rt = q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ) / 4 ∧
        κ₁ = 6 * q (k₀ + 1) ^ (1 / 4 - 9 * orderedEpsilon) ∧ sκ = 1 / 2 := by
  obtain ⟨e₀, he₀, H⟩ := exists_chargeCeiling_leafData_stopScale hL m hmbar
  refine ⟨e₀, he₀, fun e he he₀' vK Tr N K hvK hTr hKN hK3 B hB ↦ ?_⟩
  obtain ⟨hk1, ha, hes, hes1⟩ := H e he he₀' vK Tr N K hvK hTr hKN hK3
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, k₀ + 1 = stopLevel L m 2 Tr K vK :=
    ⟨_, Nat.sub_add_cancel hk1⟩
  rw [← hk₀] at ha hes hes1
  have hh : (1 : ℝ) ≤ ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))
  refine ⟨k₀, fun i ↦ Real.exp (-depthLogCharge L vK (K - i)),
    ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ),
    2 * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) *
      (1 + ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) +
        3 * ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ^ 2) * B, _, _, 1 / 2, hk₀, hmbar, hmbar1,
    he, fun _ ↦ rfl, hes1, hes, ha, hh, rfl, mul_nonneg (by positivity) hB, rfl, rfl, rfl⟩

end AbelianGauge

/-- info: 'AbelianGauge.referenceRoot_chamberTunedPair_le_of_forall_order_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceRoot_chamberTunedPair_le_of_forall_order_le

/-- info: 'AbelianGauge.exists_chargeCeiling_leafData_stopScale' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_leafData_stopScale

/-- info: 'AbelianGauge.exists_referenceRootLeafConversion_conditions' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_referenceRootLeafConversion_conditions
