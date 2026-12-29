/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedStopWilson
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedStopPartition
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCommonPartitionWilson
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPairBareMass

/-!
# thm:term-common-partition with the common pair on both tori

QED3.tex 31a47c5 thm:term-common-partition (l.15103–15149): "Use the common pair `P_N(e)` of
thm:rgfl-common-pair on the two reference tori" (l.15098–15099); "the two tori use the same real
mass" (l.15104–15105). The pair is tuned on the TOP torus `R_top`; on the reference torus
`R_* = R_top/L` its trajectory is the one PRODUCED from it, whose terminal mass is in general not
`0` (eq:rgfl-reference-terminal-input, l.13806–13811), and its terminal vacuum enters the remainder
as `e^{-ε_k^v ℓ_*³}` with `|ε_k^v| ℓ_*³ ≤ e_*^{1/4-9ε}` (l.15115–15121).

In `AbelianGauge`:

* `exists_towerFineDensity_constantLink_eq_mul_one_add_of_seam`: the remainder of the tower density
  at the seam connection in print units, read at the constant antiperiodic link in lattice units
  (the form of the per-stop comparison).
* `exists_constants_matterDefect_matterPartition_le_of_commonPair_wilson`: the comparison, a
  REDUCTION on the agreement of the scalars of `P_N(e)` on the reference torus with the top's
  (thm:rgfl-common-pair) and on the numerical stop premises and the zero-flux data.

## References

* QED3.tex 31a47c5: l.948–950, l.6428–6431, l.13603–13610, l.13749–13793, l.13806–13811,
  l.14961–14971, l.15098–15149.
-/

@[expose] public section

universe u

section CommonPair

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace CubicalCochain

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven
/-- **The remainder of the iterated box density at the seam connection, in print units, is the
remainder at the constant antiperiodic link in lattice units** (QED3.tex 31a47c5 l.948–949,
l.6428–6431; prop:term-remainder l.14961–14971 in the form used by thm:term-common-partition,
l.15103–15149): on the fine torus of side `n = L^{j+1} N`, with the level-zero charge `q =
e^{-v̂_K}`, the stop charge `e = e^{-v̂_{K-(j+1)}}` and `j + 1 ≤ K`: if for every `θ` and every
mean-zero real `A` with `|curl A| ≤ P` the tower density at the seam field `A_χ` with the radii
`v̂_{K-(j-i)}^{p₀}` and the mass `ρ/2 ∑ w + m̄_K`, at `(L^{j+1})^{1/2}(A + θ/(e N))`, is `c⁻¹ X(θ)
(1 + δ)` with `‖δ‖ ≤ b` (`c = det 𝒟_M[1] / det 𝒟_M[e^{i q A_χ}]`), and `X(θ) = e^{-V} R̃(θ)` with
`R̃` the antiperiodic coarse twist ratio at the coarse mass `L^{j+1} m̄_K`, then for every `θ` and
every mean-zero real `A` with `|curl A| ≤ c_{j+1} P` the tower density at the constant link `π/(q
n)` with the radii `(v + (i+1) log L/2)^{p₀}`, `v = v̂_{K-(j+1)}`, and the mass `m̄_K + ρ/2 ∑ w`, at
`A + θ/(q N)`, is `det 𝒟_M[constantLink π/n] / det 𝒟_M[1] · e^{-V} R(θ) (1 + r)` with `‖r‖ ≤ b`, `R`
the same ratio written with the coarse mass `m̄_K L^{j+1}`. Proof: as in
`exists_constants_towerFineDensity_constantLink_eq_mul_one_add_of_tunedFlowStop`, the field moved to
lattice units, the radii rewritten, the seam moved to the constant link in the density
(`towerFineDensity_chamberSeamField_eq_const`) and in the free determinant
(`det_chamberDiracC_linkPhaseC_chamberSeamField_eq_constantLink`). -/
theorem exists_towerFineDensity_constantLink_eq_mul_one_add_of_seam {ρ : ℝ} (L : ℕ) [NeZero L]
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (j N : ℕ) [NeZero N] {K : ℕ} (hjK : j + 1 ≤ K) (vK mbar εv mc P b : ℝ) (p₀ : ℕ) (V : ℝ)
    {X : (Fin 3 → ℝ) → ℝ}
    (H : ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N P, dirMean A = 0 → ∃ δ : ℂ,
      towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1) N
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ (p₀ : ℝ)) εv
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K) mc
          (chamberSeamField (towerSize L N (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦
              θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) * (N : ℝ)))) =
        ((((chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
            1).det.re /
          (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
            (linkPhaseC (Real.exp (-depthLogCharge L vK K))
              (chamberSeamField (towerSize L N (j + 1))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ *
          X θ : ℝ) : ℂ) * (1 + δ) ∧ ‖δ‖ ≤ b)
    (hX : ∀ θ : Fin 3 → ℝ, X θ = Real.exp (-V) *
      ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
          (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)) :
    ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) (j + 1) * P),
      dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ bE (j + 1) N
        (fun i : Fin (j + 1) ↦
          (depthLogCharge L vK (K - (j + 1)) + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv
        (Real.exp (-depthLogCharge L vK K))
        (depthMass L mbar K + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
        (fun _ ↦ ((Real.pi / (Real.exp (-depthLogCharge L vK K) *
          (towerSize L N (j + 1) : ℕ)) : ℝ) : ℂ))
        (A + fun l ↦ θ l.dir / (Real.exp (-depthLogCharge L vK K) * N)) =
        (((det (chamberDirac (ZMod.torusCast (towerSize L N (j + 1)))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
            ρ (depthMass L mbar K + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (constantLink fun _ ↦ Real.pi / ((towerSize L N (j + 1) : ℕ) : ℝ)))).re /
          (det (chamberDiracC (ZMod.torusCast (towerSize L N (j + 1)))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
            ρ (depthMass L mbar K + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            1)).re *
          (Real.exp (-V) *
            ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * N))
              (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
              ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ (j + 1)))
              (depthMass L mbar K * (L : ℝ) ^ (j + 1))
              (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * N))
              (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
              ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ (j + 1)))
              (depthMass L mbar K * (L : ℝ) ^ (j + 1))
              (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ b := by
  intro θ A hA hmean
  have hcpos : 0 < towerCurlScale L (Fin 3) (j + 1) := towerCurlScale_pos (L := L) (ι := Fin 3) _
  have hq : Real.exp (-depthLogCharge L vK K) * towerCurlScale L (Fin 3) (j + 1) =
      Real.exp (-depthLogCharge L vK (K - (j + 1))) := by
    have h := exp_neg_depthLogCharge_mul_towerCurlScale (L := L) (vK := vK)
      (Nat.sub_le K (j + 1))
    rwa [Nat.sub_sub_self hjK] at h
  have hsc : ((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) = towerCurlScale L (Fin 3) (j + 1) := by
    have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    rw [towerCurlScale_fin_three, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg (L : ℝ)) (j + 1)), ← pow_mul, mul_comm,
      pow_mul, Real.sq_sqrt hL0.le]
  have hA' := (inv_smul_mem_terminalSmall_iff hcpos P A).2 hA
  have hm' : dirMean ((towerCurlScale L (Fin 3) (j + 1))⁻¹ • A) = 0 := by
    rw [dirMean_smul, hmean, smul_zero]
  obtain ⟨δ, hδ, hδn⟩ := H θ _ hA' hm'
  have efield : ((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • ((towerCurlScale L (Fin 3) (j + 1))⁻¹ • A +
      fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦
        θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) * (N : ℝ))) =
      A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦
        θ l.dir / (Real.exp (-depthLogCharge L vK K) * (N : ℝ)) := by
    rw [hsc, smul_add, smul_inv_smul₀ hcpos.ne', ← hq]
    congr 1
    funext l
    rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc',
      show Real.exp (-depthLogCharge L vK K) * towerCurlScale L (Fin 3) (j + 1) * (N : ℝ) =
        towerCurlScale L (Fin 3) (j + 1) * (Real.exp (-depthLogCharge L vK K) * (N : ℝ)) by ring,
      mul_div_mul_left _ _ hcpos.ne']
  rw [efield, inv_div, hX θ] at hδ
  have hq0 : Real.exp (-depthLogCharge L vK K) ≠ 0 := (Real.exp_pos _).ne'
  have hqb : (fun i : Fin (j + 1) ↦ (depthLogCharge L vK (K - (j + 1)) +
      ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) =
      fun i : Fin (j + 1) ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ (p₀ : ℝ) := by
    funext i
    rw [Real.rpow_natCast]
    congr 1
    have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.mp i.2
    simp only [depthLogCharge]
    rw [show j + 1 - 1 - (i : ℕ) = j - i by omega, Nat.cast_sub (show j - (i : ℕ) ≤ K by omega),
      Nat.cast_sub hi, Nat.cast_sub hjK]
    push_cast
    ring
  have hM : depthMass L mbar K + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i =
      ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + depthMass L mbar K :=
    add_comm _ _
  have hmL : depthMass L mbar K * (L : ℝ) ^ (j + 1) = (L : ℝ) ^ (j + 1) * depthMass L mbar K :=
    mul_comm _ _
  refine ⟨δ, ?_, hδn⟩
  rw [hqb, hM, hmL, ← towerFineDensity_chamberSeamField_eq_const L _ _ _ bE (j + 1) N _ _ hq0,
    ← det_chamberDiracC_linkPhaseC_chamberSeamField_eq_constantLink (towerSize L N (j + 1)) _ _ _ _
      hq0]
  exact hδ

/-- PREMISE BETWEEN NATIVE FLOWS, said first: premise (i) compares the masses and vacua produced
from `P_N(e)` by the NATIVE flows of the two tori (the sides `T_r` and `T_r + 1`); by the review
RV215 (ruling 218) it is expected to have no instance when the reference stop is above level one;
the print's premise is the agreement of the top flow with the flow run at the PROJECTED photon
family (QED3.tex 31a47c5 l.13497–13500: on a smaller torus use the projection of the top system),
so this statement is not a step of the print's proof as it stands. The proof reads of (i) only the
mass bounds up to the reference stop, the vacuum bound at it and `k_*(R_*) ≤ k_top`, not the
equalities.
REDUCTION, NOT the source statement. PREMISES, named first, each with the print's sentence. (i)
THE COMMON PAIR ON THE REFERENCE TORUS: the reference stop is at most the top stop, and for every
level `j ≤ k_*(R_*)` the masses and vacua produced from `P_N(e)` on the reference side `T_r` equal
those produced on the top side `T_r + 1`, with `|m_j| ≤ ⅛ e_j^{3/4-8ε}` and `|ε_j^v| ≤ 5 c_fl
e_j^{1/4-6ε}`. The print: thm:rgfl-common-pair at `R = R^*` (l.13749–13760, "Up to its stop, its
mass and vacuum sequence agree with those on the top torus", eq:rgfl-common-bounds, `|m_j| ≤ ⅛
e_j^{3/4-8ε}`, `|ε_j^v| ≤ 5 c_fl e_j^{1/4-6ε}`) and its proof ("`k_*(R) ≤ k_top`", l.13776); the
premise is the same statement with the activity clauses left out, in the shape of the conclusion of
the common-pair reduction of the det lane (`TunedPairReference`, not on this branch), a HYPOTHESIS
here until that statement lands. NOT A PREMISE: the norm of the activity produced on the reference
torus ("the full activity norm on the reference torus is bounded by its own continuation estimate",
l.13791–13793); it is discharged by prop:rgfl-continuation on that torus (l.13603–13610,
`exists_chargeCeiling_activityNorm_chamberFlowPairActivity_le_of_rate` through
`exists_constants_forall_towerFineDensity_eq_mul_one_add_of_producedFlowStop`) from the mass bound
of (i) up to and including the stop. (ii) THE NUMERICAL STOP PREMISES at both stops (the calibration
premises, the cube relations of `K'_i`, the bounds on `M₀`, `𝒮`, `c_κ`, `c_fl` with `c_fl ≥ 61 c_X
K_pol` at the reference stop, the polymer sums, the weights, the stop charge conditions;
eq:term-stop-conditions l.14830–14843) and the scale data of the two tori (`𝔫_0 ≤ 0`, `K > s_*`, the
charge hypothesis and the ceiling at the top stop). (iii) THE ZERO-FLUX DATA and the remaining
premises of `exists_matterDefect_matterPartition_le_of_remainder_perStop_wilson` (the isometries
`f_i`, the directions `dl`, `28 ≤ p₀ v_i^{p₀-1}`, the two tails, the penalty tails at `C_Σ`, `γ_Σ`
with their equations, the bounds on `μ₋`, the side relation `n_2 = L n_1` and the mass relation at
`m̄'`). WEAKER THAN THE PRINT, said first: those premises; the items of the per-stop comparison and
of the two remainders (the external families `𝔓_i` parameters vanishing at the zero connection; `p₀
∈ ℕ` before the threshold on `m`; existential constants; the carrier's `ε_5`).

**thm:term-common-partition with the common pair `P_N(e)` on both tori, at every Wilson parameter `0
< ρ < 1`** (QED3.tex 31a47c5 l.15103–15149; "Use the common pair `P_N(e)` of thm:rgfl-common-pair on
the two reference tori", l.15098–15099): at the data of `P_N(e)` (`v_K = -log(e √h)`, the top side
`T_r + 1 = m + i_0`, `K = N + log_L h ≥ 3`, `0 < m̄ ≤ 1`, `e > 0`), with the reference torus `R_*`
of side `T_r` at stop 1 and the top torus of side `T_r + 1` at stop 2, the matter partitions at the
lattice mass `μ_N + (ρ/2) ∑ w`, `μ_N = m̄η + m_{0,N}(e)`, and the charge `e √η`, `η = L^{-N}`, obey
`|L³ log z_{n_1} - log z_{L n_1}| ≤ (L³ + 1)(C (-log(1 - e^{-κ/L})) + 1)` (eq:term-matter-comparison
with the carrier's `ε_5`), and the same without the absolute value. DISCHARGED: the remainder at the
top stop (`exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop_wilson`, the
tuned pair of the top torus, `V_2 = 0`); the remainder at the reference stop along the trajectory
produced there from the TOP pair
(`exists_constants_forall_towerFineDensity_eq_mul_one_add_of_producedFlowStop`, its mass window from
(i)), with `V_1 = ε^v_{k_*} ℓ_1³` and `|V_1| ≤ e_1^{1/4-9ε}` from the vacuum bound of (i) and the
second stop condition (`abs_vacuum_mul_pow_three_le`, l.15115–15121); the ceiling at the reference
stop from the ceiling at the top stop and `k_*(R_*) ≤ k_top`; the reading of both in the form of the
per-stop comparison (`exists_towerFineDensity_constantLink_eq_mul_one_add_of_seam`); the mass and
the charge (`depthMass_add_chamberTunedFlowPair_fst_eq_totalLatticeMass`). BINDER ORDER: `ρ`, `α`
and the linear orders; the comparison's `κ`, `C`, `κ'`, `C'`, `C^F`, `γ^F`; `𝒮`, `M₀`, `c_δ`; `L`
and its frame, `κ_d`, `ε`, `p₀ ∈ ℕ`, eventually in `m`, `p`, `∃ ē`; the photon constants; `r`, `m̄`,
`c`; `N`, `e`; `v_K`, `T_r`, `K` by their equations and the scale hypotheses; (i); the reference
torus and stop 1; the top torus and stop 2; the comparison's data. -/
theorem exists_constants_matterDefect_matterPartition_le_of_commonPair_wilson {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧ ∃ κ' > 0, ∃ C' ≥ 0, ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧
      1 ≤ responseScaleConst CF γF ∧
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p₀ : ℕ, ∀ᶠ m in atTop, ∀ p : ℝ,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ (r : ℕ) (mbar c : ℝ), 2 ≤ r → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p₀ → 0 < mbar →
      mbar ≤ 1 → ∀ (N : ℕ) (e : ℝ), 0 < e → 3 ≤ N + (Int.log L mbar⁻¹).toNat →
      ∀ (vK : ℝ) (Tr K : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L r vK 0 → K = N + (Int.log L mbar⁻¹).toNat →
      15 ≤ vK → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r →
      (stopLevel L m r Tr K vK ≤ stopLevel L m r (Tr + 1) K vK ∧
        ∀ j ≤ stopLevel L m r Tr K vK,
          (chamberFlowPairProduced ρ L m Tr K vK ε α κd bE mbar (p₀ : ℝ)
              (chamberTunedPair ρ L m r ε α κd bE mbar (p₀ : ℝ) N e).1 j).1 =
            (chamberFlowPairProduced ρ L m (Tr + 1) K vK ε α κd bE mbar (p₀ : ℝ)
                (chamberTunedPair ρ L m r ε α κd bE mbar (p₀ : ℝ) N e).1 j).1 ∧
          chamberFlowPairVacuum ρ L m Tr K vK ε α κd bE mbar (p₀ : ℝ)
              (chamberTunedPair ρ L m r ε α κd bE mbar (p₀ : ℝ) N e).1
              (chamberTunedPair ρ L m r ε α κd bE mbar (p₀ : ℝ) N e).2 j =
            chamberFlowPairVacuum ρ L m (Tr + 1) K vK ε α κd bE mbar (p₀ : ℝ)
                (chamberTunedPair ρ L m r ε α κd bE mbar (p₀ : ℝ) N e).1
                (chamberTunedPair ρ L m r ε α κd bE mbar (p₀ : ℝ) N e).2 j ∧
          |(chamberFlowPairProduced ρ L m Tr K vK ε α κd bE mbar (p₀ : ℝ)
              (chamberTunedPair ρ L m r ε α κd bE mbar (p₀ : ℝ) N e).1 j).1| ≤
            1 / 8 * Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * ε) ∧
          |chamberFlowPairVacuum ρ L m Tr K vK ε α κd bE mbar (p₀ : ℝ)
              (chamberTunedPair ρ L m r ε α κd bE mbar (p₀ : ℝ) N e).1
              (chamberTunedPair ρ L m r ε α κd bE mbar (p₀ : ℝ) N e).2 j| ≤
            5 * (61 * (sizeConst * count₀)) *
              Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * ε)) →
      depthSizeIndex L m r Tr vK 0 ≤ 0 → stopDepth L m r Tr vK < K →
      ∀ 𝔓₁ : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m Tr K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓₁ i X 0 = 0) →
      ∀ j₁ : ℕ, j₁ + 1 = stopLevel L m r Tr K vK →
      ∀ P₁ : ℝ, 0 ≤ P₁ → P₁ ≤ depthLogCharge L vK (K - (j₁ + 1)) ^ p →
      ∀ (K'₁ : ℕ) [NeZero K'₁] (cκ₁ cfl₁ : ℝ)
        (wt₁ : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt₁ g)],
      2 * Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) * terminalCalibConst CP γP CF γF *
          ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ) ^ 2 * P₁ ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * ((L * (L ^ m * chamberFlowSide L m Tr K
          (j₁ + 1)) : ℕ) : ℝ) ^ 2 * P₁ ≤ Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (-ε) →
      (L ^ (j₁ + 1) * L ^ m) * K'₁ =
        L ^ (j₁ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) →
      L ^ (j₁ + 1) ∣ L ^ (j₁ + 1) * L ^ m →
      Odd (L ^ (j₁ + 1) * L ^ m / L ^ (j₁ + 1)) →
      3 * (L ^ (j₁ + 1) * L ^ m) + L ^ (j₁ + 1) ≤ L ^ (j₁ + 1) *
          (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) →
      4 * L ^ (j₁ + 1) < L ^ (j₁ + 1) * L ^ m →
      M₀ * ((L ^ (j₁ + 1) : ℕ) : ℝ) ≤ ((L ^ (j₁ + 1) * L ^ m : ℕ) : ℝ) →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ₁ → 0 ≤ cfl₁ →
      8 * terminalCalibConst CP γP CF γF ^ 2 * ((L * (L ^ m * chamberFlowSide L m Tr K
          (j₁ + 1)) : ℕ) : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j₁ + 1))⁻¹ + ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)⁻¹) ≤
        Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ₁ + 5 * cfl₁ + 6) *
          ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ) ^ 3 ≤
        Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (-ε) →
      Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ y, ∑ Z ∈ connectedPolymers (L * chamberFlowSide L m Tr K (j₁ + 1)) with y ∈ Z,
        Real.exp (-κd * size (L * chamberFlowSide L m Tr K (j₁ + 1)) Z) ≤ cκ₁) →
      (∀ g, wt₁ g = (terminalCalibConst CP γP CF γF)⁻¹ *
        Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (-(1 / 4) + ε)) →
      61 * (sizeConst * count₀) ≤ cfl₁ →
      ∀ {N₁ : ℕ} [NeZero N₁], N₁ = L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) →
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r (Tr + 1) K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      depthSizeIndex L m r (Tr + 1) vK 0 ≤ 0 → stopDepth L m r (Tr + 1) vK < K →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r (Tr + 1) K vK)) ≤ ē →
      ∀ 𝔓₂ : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m (Tr + 1) K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m (Tr + 1) K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓₂ i X 0 = 0) →
      ∀ j₂ : ℕ, j₂ + 1 = stopLevel L m r (Tr + 1) K vK →
      ∀ P₂ : ℝ, 0 ≤ P₂ → P₂ ≤ depthLogCharge L vK (K - (j₂ + 1)) ^ p →
      ∀ (K'₂ : ℕ) [NeZero K'₂] (cκ₂ cfl₂ : ℝ)
        (wt₂ : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m (Tr + 1) K (j₂ + 1)))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt₂ g)],
      2 * Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) * terminalCalibConst CP γP CF γF *
          ((L * (L ^ m * chamberFlowSide L m (Tr + 1) K (j₂ + 1)) : ℕ) : ℝ) ^ 2 * P₂ ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * ((L * (L ^ m * chamberFlowSide L m (Tr + 1) K
          (j₂ + 1)) : ℕ) : ℝ) ^ 2 * P₂ ≤ Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ^ (-ε) →
      (L ^ (j₂ + 1) * L ^ m) * K'₂ =
        L ^ (j₂ + 1) * (L * (L ^ m * chamberFlowSide L m (Tr + 1) K (j₂ + 1))) →
      L ^ (j₂ + 1) ∣ L ^ (j₂ + 1) * L ^ m →
      Odd (L ^ (j₂ + 1) * L ^ m / L ^ (j₂ + 1)) →
      3 * (L ^ (j₂ + 1) * L ^ m) + L ^ (j₂ + 1) ≤ L ^ (j₂ + 1) *
          (L * (L ^ m * chamberFlowSide L m (Tr + 1) K (j₂ + 1))) →
      4 * L ^ (j₂ + 1) < L ^ (j₂ + 1) * L ^ m →
      M₀ * ((L ^ (j₂ + 1) : ℕ) : ℝ) ≤ ((L ^ (j₂ + 1) * L ^ m : ℕ) : ℝ) →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ₂ → 0 ≤ cfl₂ →
      8 * terminalCalibConst CP γP CF γF ^ 2 * ((L * (L ^ m * chamberFlowSide L m (Tr + 1) K
          (j₂ + 1)) : ℕ) : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j₂ + 1))⁻¹ + ((L : ℝ) ^ (j₂ + 1) * depthMass L mbar K)⁻¹) ≤
        Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ₂ + 5 * cfl₂ + 6) *
          ((L * (L ^ m * chamberFlowSide L m (Tr + 1) K (j₂ + 1)) : ℕ) : ℝ) ^ 3 ≤
        Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ^ (-ε) →
      Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ y, ∑ Z ∈ connectedPolymers (L * chamberFlowSide L m (Tr + 1) K (j₂ + 1)) with y ∈ Z,
        Real.exp (-κd * size (L * chamberFlowSide L m (Tr + 1) K (j₂ + 1)) Z) ≤ cκ₂) →
      (∀ g, wt₂ g = (terminalCalibConst CP γP CF γF)⁻¹ *
        Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ^ (-(1 / 4) + ε)) →
      ∀ {N₂ : ℕ} [NeZero N₂], N₂ = L * (L ^ m * chamberFlowSide L m (Tr + 1) K (j₂ + 1)) →
      ∀ {F₁ F₂ : Type u} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
        [FiniteDimensional ℝ F₁] [MeasurableSpace F₁] [BorelSpace F₁] [NormedAddCommGroup F₂]
        [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂] [MeasurableSpace F₂] [BorelSpace F₂]
        (f₁ : F₁ →ₗᵢ[ℝ] EuclideanSpace ℝ
          (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ (j₁ + 1)) i)) (Fin 3) 1))
        (f₂ : F₂ →ₗᵢ[ℝ] EuclideanSpace ℝ
          (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ (j₂ + 1)) i)) (Fin 3) 1))
        {dl : List (Fin 3)} {Cs γs mb μm : ℝ} {Tm d : ℕ},
      (∀ x, x ∈ Set.range f₁ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁
            (j₁ + 1)) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      (∀ x, x ∈ Set.range f₂ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂
            (j₂ + 1)) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      dl.Nodup → 2 + 1 < 2 + dl.length → (∀ μ ∈ dl, 2 ≤ towerSize L N₁ (j₁ + 1)) →
      (∀ μ ∈ dl, 2 ≤ towerSize L N₂ (j₂ + 1)) →
      28 ≤ p₀ * depthLogCharge L vK (K - (j₁ + 1)) ^ (p₀ - 1) →
      28 ≤ p₀ * depthLogCharge L vK (K - (j₂ + 1)) ^ (p₀ - 1) →
      12 * (N₁ : ℝ) ^ 3 * (Real.exp (-depthLogCharge L vK (K - (j₁ + 1)) ^ p₀ / 2) +
          Real.exp (-P₁ ^ 2 / (2 * terminalCalibConst CP γP CF γF ^ 2))) ≤
        Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) →
      12 * (N₂ : ℝ) ^ 3 * (Real.exp (-depthLogCharge L vK (K - (j₂ + 1)) ^ p₀ / 2) +
          Real.exp (-P₂ ^ 2 / (2 * terminalCalibConst CP γP CF γF ^ 2))) ≤
        Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) →
      Cs * (N₁ : ℝ) ^ 2 * Real.exp (-(γs * N₁)) ≤
        Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) →
      Cs * (N₂ : ℝ) ^ 2 * Real.exp (-(γs * N₂)) ≤
        Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) →
      0 < μm → μm ≤ depthMass L mbar K * (L : ℝ) ^ (j₁ + 1) →
      depthMass L mbar K * (L : ℝ) ^ (j₁ + 1) ≤ 1 →
      μm ≤ depthMass L mbar K * (L : ℝ) ^ (j₂ + 1) → depthMass L mbar K * (L : ℝ) ^ (j₂ + 1) ≤ 1 →
      Cs = twistPenaltyConst (2 * twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm)
          (enlargedDerivConst (responseScaleConst CF γF))
          (enlargedRadiusConst μm (responseScaleConst CF γF))) C' κ' μm →
      γs = twistPenaltyRate (enlargedRadiusConst μm (responseScaleConst CF γF)) κ' μm →
      towerSize L N₂ (j₂ + 1) = L * towerSize L N₁ (j₁ + 1) → 0 < mb →
      depthMass L mbar K * ((towerSize L N₁ (j₁ + 1) : ℕ) : ℝ) =
        depthMass L mb d * (L : ℝ) ^ (Tm + d) →
      |matterDefect L (matterPartition (towerSize L N₁ (j₁ + 1))
            (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m r ε α κd bE mbar (p₀ : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i))
          (matterPartition (L * towerSize L N₁ (j₁ + 1))
            (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m r ε α κd bE mbar (p₀ : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i))| ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) ∧
        matterDefect L (matterPartition (towerSize L N₁ (j₁ + 1))
            (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m r ε α κd bE mbar (p₀ : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i))
          (matterPartition (L * towerSize L N₁ (j₁ + 1))
            (e * √((L : ℝ) ^ (-(N : ℤ)))) pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mbar * (L : ℝ) ^ (-(N : ℤ)) +
                (chamberTunedPair ρ L m r ε α κd bE mbar (p₀ : ℝ) N e).1) +
              ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)) ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  obtain ⟨κ, hκ, C, hC, κ', hκ', C', hC', CF, hCF, γF, hγF, hγF1, h𝒮F, H586⟩ :=
    exists_matterDefect_matterPartition_le_of_remainder_perStop_wilson hρ hρ1
  obtain ⟨𝒮₁, h𝒮₁, M₁, c₁, hc₁, HO⟩ :=
    exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop_wilson hρ hρ1 hα0 hα1
  obtain ⟨𝒮₂, h𝒮₂, M₂, c₂, hc₂, HP⟩ :=
    exists_constants_forall_towerFineDensity_eq_mul_one_add_of_producedFlowStop hρ hρ1 hα0 hα1
  refine ⟨κ, hκ, C, hC, κ', hκ', C', hC', CF, hCF, γF, hγF, hγF1, h𝒮F, max 𝒮₁ 𝒮₂,
    le_max_of_le_left h𝒮₁, max M₁ M₂, min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro L _ hL κb _ bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p₀
  refine ((HO L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα (p₀ : ℝ)).and
    (HP L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα (p₀ : ℝ))).mono fun m hm ↦ ?_
  intro p
  obtain ⟨ē₁, hē₁, H1⟩ := hm.1 p
  obtain ⟨ē₂, hē₂, H2⟩ := hm.2 p
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, ?_⟩
  intro CP γP hCP hγP hLan r mbar c hr hcX hp0 hmbar hmbar1 N e he hN3 vK Tr K hvK hTr hK hvK15
    hscale h31 hI hTr0 hKr 𝔓₁ h𝔓₁ j₁ hj₁ P₁ hP0₁ hPle₁ K'₁ _ cκ₁ cfl₁ wt₁ _ hδ1₁ hδ2₁ hK'₁ hdvd₁
    hodd₁ h3₁ h4₁ hM0₁ h226₁ hcκ₁ hcfl₁ h8₁ h4b₁ he18₁ hpol₁ hwt₁ hfl₁ N₁ _ hN₁ hc₂' hT₂ hK₂ hstop₂
    𝔓₂ h𝔓₂ j₂ hj₂ P₂ hP0₂ hPle₂ K'₂ _ cκ₂ cfl₂ wt₂ _ hδ1₂ hδ2₂ hK'₂ hdvd₂ hodd₂ h3₂ h4₂ hM0₂ h226₂
    hcκ₂ hcfl₂ h8₂ h4b₂ he18₂ hpol₂ hwt₂ N₂ _ hN₂ F₁ F₂ _ _ _ _ _ _ _ _ _ _ f₁ f₂ dl Cs γs mb μm
    Tm d hf₁ hf₂ hdl hdl3 hdl₁ hdl₂ h28₁ h28₂ hgt₁ hgt₂ htt₁ htt₂ hμm hμm₁ hμu₁ hμm₂ hμu₂ hCs hγs
    h₁₂ hmb hmn
  subst hN₁ hN₂
  have hCF0 : 0 ≤ CF := zero_le_one.trans hCF
  have hL8 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL2 : 2 ≤ L := le_trans (by norm_num) hL8
  have hvK0 : (0 : ℝ) < vK := (by norm_num : (0 : ℝ) < 15).trans_le hvK15
  have hvK1 : (1 : ℝ) ≤ vK := (by norm_num : (1 : ℝ) ≤ 15).trans hvK15
  have hC0 : 0 ≤ terminalCalibConst CP γP CF γF :=
    zero_le_one.trans (one_le_terminalCalibConst CP γP hCF0 hγF)
  have hp0' : (1 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast hp0
  have hpair : chamberTunedPair ρ L m r ε α κd bE mbar (p₀ : ℝ) N e =
      chamberTunedFlowPair L m (Tr + 1) K vK ε α κd ρ bE mbar (p₀ : ℝ) r := by
    rw [hTr, hK, hvK]
    exact chamberTunedPair_of_three_le ρ L m r ε α κd bE mbar (p₀ : ℝ) N e hN3
  have hv : ∀ i : ℕ, 1 ≤ depthLogCharge L vK (K - i) := fun i ↦
    hvK1.trans (le_depthLogCharge hL1.le (K - i))
  have he1 : ∀ i : ℕ, Real.exp (-depthLogCharge L vK (K - i)) ≤ 1 := fun i ↦
    Real.exp_le_one_iff.2 (neg_nonpos.2 (zero_le_one.trans (hv i)))
  have hjK₁ : j₁ + 1 ≤ K := by
    rw [hj₁]
    exact (chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK0 hscale h31 hTr0 hKr).2.1
  have hjK₂ : j₂ + 1 ≤ K := by
    rw [hj₂]
    exact (chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK0 hscale h31 hT₂ hK₂).2.1
  have hstop₁ : Real.exp (-depthLogCharge L vK (K - stopLevel L m r Tr K vK)) ≤ min ē₁ ē₂ :=
    (exp_neg_depthLogCharge_le hL1.le (Nat.sub_le_sub_left hI.1 K)).trans hstop₂
  have hwin : ∀ i ≤ stopLevel L m r Tr K vK,
      |(chamberFlowPairProduced ρ L m Tr K vK ε α κd bE mbar (p₀ : ℝ)
        (chamberTunedFlowPair L m (Tr + 1) K vK ε α κd ρ bE mbar (p₀ : ℝ) r).1 i).1| ≤
        Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε) := by
    intro i hi
    rw [← hpair]
    have h := (hI.2 i hi).2.2.1
    exact h.trans (mul_le_of_le_one_left (Real.rpow_nonneg (Real.exp_pos _).le _) (by norm_num))
  have hvac₁ : |chamberFlowPairVacuum ρ L m Tr K vK ε α κd bE mbar (p₀ : ℝ)
      (chamberTunedFlowPair L m (Tr + 1) K vK ε α κd ρ bE mbar (p₀ : ℝ) r).1
      (chamberTunedFlowPair L m (Tr + 1) K vK ε α κd ρ bE mbar (p₀ : ℝ) r).2 (j₁ + 1)| ≤
      5 * (61 * (sizeConst * count₀)) *
        Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 6 * ε) := by
    rw [← hpair]
    exact (hI.2 (j₁ + 1) hj₁.le).2.2.2
  have hO := H1 hCP hγP hLan hCF0 hγF r (Tr + 1) K vK mbar c hc₂' hvK15 hr hscale h31 hT₂ hK₂ hcX
    hp0' hmbar (hstop₂.trans (min_le_left _ _)) 𝔓₂ h𝔓₂ j₂ hj₂ P₂ hP0₂ hPle₂ K'₂ cκ₂ cfl₂ wt₂
    (hδ1₂.trans (min_le_left _ _)) hδ2₂ hK'₂ hdvd₂ hodd₂ h3₂ h4₂
    ((mul_le_mul_of_nonneg_right (le_max_left M₁ M₂) (Nat.cast_nonneg _)).trans hM0₂)
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h𝒮₁) (le_max_left 𝒮₁ 𝒮₂) 2)
      (by norm_num)).trans h226₂) hcκ₂ hcfl₂ h8₂ h4b₂ he18₂ hpol₂ hwt₂
  have hP := H2 hCP hγP hLan hCF0 hγF r Tr K vK mbar hvK1 hr hscale h31 hTr0 hKr hmbar
    (hstop₁.trans (min_le_right _ _))
    (chamberTunedFlowPair L m (Tr + 1) K vK ε α κd ρ bE mbar (p₀ : ℝ) r).1
    (chamberTunedFlowPair L m (Tr + 1) K vK ε α κd ρ bE mbar (p₀ : ℝ) r).2 hwin 𝔓₁ h𝔓₁ j₁ hj₁ P₁
    hP0₁ hPle₁ K'₁ cκ₁ cfl₁ wt₁ (hδ1₁.trans (min_le_right _ _)) hδ2₁ hK'₁ hdvd₁ hodd₁ h3₁ h4₁
    ((mul_le_mul_of_nonneg_right (le_max_right M₁ M₂) (Nat.cast_nonneg _)).trans hM0₁)
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h𝒮₂) (le_max_right 𝒮₁ 𝒮₂) 2)
      (by norm_num)).trans h226₁) hcκ₁ hcfl₁ h8₁ h4b₁ he18₁ hpol₁ hwt₁
  have hrem₁ := exists_towerFineDensity_constantLink_eq_mul_one_add_of_seam L bE j₁
    (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) hjK₁ _ _ _ _ _ _ p₀ _ hP (fun _ ↦ rfl)
  have hrem₂ := exists_towerFineDensity_constantLink_eq_mul_one_add_of_seam L bE j₂
    (L * (L ^ m * chamberFlowSide L m (Tr + 1) K (j₂ + 1))) hjK₂ _ _ _ _ _ _ p₀ 0 hO
    (fun _ ↦ by rw [neg_zero, Real.exp_zero, one_mul])
  have hV₁ := abs_vacuum_mul_pow_three_le
    (Nat.cast_nonneg (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))) (Real.exp_pos _)
    (he1 (j₁ + 1)) hε.le hC0 hcκ₁ hfl₁ hvac₁ h4b₁
  have hfacts := depthMass_add_chamberTunedFlowPair_fst_eq_totalLatticeMass ρ L m r ε α κd bE mbar
    (p₀ : ℝ) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) hmbar hmbar1 N he hN3 hvK hTr hK rfl rfl rfl
  rw [← hfacts.2.2.1, ← hfacts.2.2.2]
  exact H586 bE (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)
    (L * (L ^ m * chamberFlowSide L m (Tr + 1) K (j₂ + 1))) (j₂ + 1) f₁ f₂ hL hL2
    (Real.exp_pos _) hf₁ hf₂ hdl hdl3 hdl₁ hdl₂ (hv (j₁ + 1)) (hv (j₂ + 1)) h28₁ h28₂
    (one_le_terminalCalibConst CP γP hCF0 hγF) hP0₁ hP0₂ hε.le hεbar (Real.exp_pos _)
    (Real.exp_pos _) he18₁ he18₂ hgt₁ hgt₂ htt₁ htt₂ hrem₁ hrem₂ (Nat.le_add_left 1 j₁)
    (Nat.le_add_left 1 j₂) hμm hμm₁
    hμu₁ hμm₂ hμu₂ rfl rfl hCs hγs hV₁ (by rw [abs_zero]; positivity) h₁₂
    (depthMass_pos hL1 hmbar K) (depthMass_le_one hL1 hmbar K) hmb hmn

end AbelianGauge

end CommonPair
