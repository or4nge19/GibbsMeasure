/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeRatio
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkAnalytic
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellLog
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFineInverse
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantTermLattice
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ConnectionDomainSymmetry
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FineWeight
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionScaling
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelOperators
public import GibbsMeasure.Model.ChamberDirac.WeakenedFamiliesLattice
public import GibbsMeasure.Model.ChamberDirac.LocalInverseCovariance
public import GibbsMeasure.Model.ChamberDirac.DeterminantSymmetry
public import GibbsMeasure.Model.ChamberDirac.LatticeCovariance
public import GibbsMeasure.Model.ChamberDirac.FreeCoercivity
public import GibbsMeasure.Mathlib.Analysis.Complex.BranchLogRoot
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli

/-!
# The one-cell free logarithm at the lattice images of a probe

QED3.tex 31a47c5 prop:interacting-one-cell (l.18195–18201): `ℓ₀(t) = ∑_X 𝔓_*(X, t ĉ_c) + g_D^0(t)`,
`N₀(t) = e^{ℓ₀(t)}`, "It is independent of `c` and of the admitted placement", with the proof
l.18235–18238: "Combine this with eq:interacting-determinant-telescope. The lattice symmetries
carrying one cell probe to another preserve the fine determinant, so the resulting fine ratio is
`N₀`." The fermions are antiperiodic (l.948–949), carried by the seam `A_χ`.

* `connectionAct_mul_comp_linkCongr`: a lattice symmetry commutes with reading a field through
  the identification of two tori of the same side.
* `det_chamberDiracC_linkPhaseC_connectionAct_add_chamberSeamField`: **the fine chamber
  determinant at the antiperiodic seam is invariant under every lattice symmetry of the torus**:
  the chamber covariance with the spin intertwiner of the doubled spinors, the pulled-back seam
  equal to the seam up to the real gauge `ε_g`, and the gauge invariance of the determinant.
* `det_sum_bondDifferenceC_linkPhaseC_connectionAct_add_chamberSeamField`: the same in the form
  `∑ᵢ Δᵢ + m` of the free ratio.
* `exists_chargeCeiling_oneCellFreeLog_eq_of_fineRatio_eq`: two real stop probes with the same
  fine ratio on the printed disc have the same `ℓ₀` there (`N₀ = e^{ℓ₀}` at each probe, `ℓ₀`
  continuous at each probe, the uniqueness of continuous logarithms on the disc).
* `exists_chargeCeiling_oneCellFreeLog_connectionAct_eq`: the fine ratio and `ℓ₀` at the image
  `g ĉ` of a real stop probe under a lattice symmetry `g` of the torus equal those at `ĉ` on the
  printed disc.

## References

* QED3.tex 31a47c5: l.948–949, l.15886–15890, l.17919–17941, l.18185–18238.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian
open scoped Matrix.Norms.L2Operator Kronecker

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace

/-- **A lattice symmetry commutes with reading a field through the identification of two tori of
the same side**, with a scalar factor: for `M = M'` and a field `F` on the links of `(ℤ/M')³`,
`g (c t F ∘ ι) = c t (g F) ∘ ι`, `ι` the identification of the links. -/
theorem connectionAct_mul_comp_linkCongr {M M' : ℕ} (hM : M = M') (g : AffineSignedPerm (Fin 3))
    (c t : ℂ) (F : LatticeLink (Fin 3 → ZMod M') (Fin 3) → ℂ) :
    connectionAct g
        (fun l ↦ c * (t * F (LatticeLink.congr (siteCast hM) (Equiv.refl (Fin 3)) l))) =
      fun l ↦ c * (t * connectionAct g F
        (LatticeLink.congr (siteCast hM) (Equiv.refl (Fin 3)) l)) := by
  subst hM
  simp only [linkCongr_siteCast_rfl]
  have hF : (fun l ↦ c * (t * F l)) = (c * t) • F :=
    funext fun x ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hF, map_smul]
  funext l
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- **The fine chamber determinant at the antiperiodic seam is invariant under the lattice
symmetries of the torus** (QED3.tex 31a47c5 l.18237–18238 "The lattice symmetries carrying one
cell probe to another preserve the fine determinant"; antiperiodic fermions, l.948–949). For the
chamber gammas `γ_μ = diag(σ_μ, -σ_μ)`, any weights, Wilson parameter, diagonal and charge, a
character with `e^{i q α_χ{ν}} = -1` in every direction, every affine signed permutation `g` of
`(ℤ/T)³` (translations and reflections included) and every complex connection `B`:
`det 𝒟_M[e^{i q (g B + A_χ)}] = det 𝒟_M[e^{i q (B + A_χ)}]`. Proof: the chamber covariance under
`g` with an even spin intertwiner of the doubled spinors
(`submatrix_prodCongr_chamberDiracC_expLinkC_pullback`,
`exists_bondHopping_intertwiner_fromBlocks`); the pullback undoes `g`
(`pullback_connectionAct_equivCubicalCell`); the pulled-back seam is the seam times the real gauge
`ε_g` (`expLinkC_add_pullback_seam`), which the determinant does not see
(`det_chamberDiracC_mul_gaugeLinkField`). -/
theorem det_chamberDiracC_linkPhaseC_connectionAct_add_chamberSeamField (T : ℕ) [NeZero T]
    (w : Fin 4 → ℝ) (ρ M q : ℝ) {α : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    (g : AffineSignedPerm (Fin 3)) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma w ρ M
        (linkPhaseC q (connectionAct g B + chamberSeamField T α))).det =
      (chamberDiracC (n := 2) (ZMod.torusCast T) chamberGamma w ρ M
        (linkPhaseC q (B + chamberSeamField T α))).det := by
  obtain ⟨S, S', hS, hB, -⟩ := exists_bondHopping_intertwiner_fromBlocks (σ := pauli)
    pauli_mul_add_pauli_mul w ρ (g.toLatticeIsometry (ZMod.torusCast_single T)).signedPerm
  have hcov := submatrix_prodCongr_chamberDiracC_expLinkC_pullback
    (g.toLatticeIsometry (ZMod.torusCast_single T)) q (γ := chamberGamma) M hS hB
    (fun b ↦ (connectionAct g B + chamberSeamField T α) (LatticeLink.equivCubicalCell.symm b))
  have key := congrArg Matrix.det hcov
  rw [det_submatrix_equiv_self, det_one_kronecker_mul_mul hS] at key
  have hY : (fun b ↦ (connectionAct g B + chamberSeamField T α)
      (LatticeLink.equivCubicalCell.symm b)) =
      (fun b ↦ connectionAct g B (LatticeLink.equivCubicalCell.symm b)) +
        fun b ↦ ((CubicalCochain.seam (n := fun _ ↦ T) α b : ℝ) : ℂ) := by
    funext b
    simp only [Pi.add_apply, chamberSeamField, Equiv.apply_symm_apply]
  have h1 : linkPhaseC q (connectionAct g B + chamberSeamField T α) =
      expLinkC q (fun b ↦ (connectionAct g B + chamberSeamField T α)
        (LatticeLink.equivCubicalCell.symm b)) := rfl
  have h2 : linkPhaseC q (B + chamberSeamField T α) =
      expLinkC q ((fun b ↦ B (LatticeLink.equivCubicalCell.symm b)) +
        fun b ↦ ((CubicalCochain.seam (n := fun _ ↦ T) α b : ℝ) : ℂ)) := by
    funext b
    simp only [linkPhaseC, expLinkC, Pi.add_apply, chamberSeamField, Equiv.apply_symm_apply]
  rw [h1, key, hY, map_add, pullback_connectionAct_equivCubicalCell,
    expLinkC_add_pullback_seam g hχ, det_chamberDiracC_mul_gaugeLinkField, h2]

/-- **The fine determinant of the free ratio at the antiperiodic seam is invariant under the
lattice symmetries of the torus**, in the form `∑ᵢ Δᵢ + m` of the free ratio
`exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball` (QED3.tex 31a47c5
l.18237–18238, at the printed weights `(6, 6√2, 6√2, 6)`): for `e^{i q α_χ{ν}} = -1`, every lattice
symmetry `g` and every complex connection `B`,
`det(∑ᵢ Δᵢ(e^{i q (g B + A_χ)}) + m) = det(∑ᵢ Δᵢ(e^{i q (B + A_χ)}) + m)`. -/
theorem det_sum_bondDifferenceC_linkPhaseC_connectionAct_add_chamberSeamField (T : ℕ)
    [NeZero T] (ρ m q : ℝ) {α : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * α (Set.powersetCard.ofSingleton ν)) = -1)
    (g : AffineSignedPerm (Fin 3)) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (linkPhaseC q (connectionAct g B + chamberSeamField T α)) i + (m : ℂ) • 1).det =
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (linkPhaseC q (B + chamberSeamField T α)) i + (m : ℂ) • 1).det := by
  rw [← chamberDiracC_eq_sum_bondDifferenceC_add_mass (n := 2) (ZMod.torusCast T) chamberGamma _ ρ
      m _ sum_smul_bondDirection_standard,
    ← chamberDiracC_eq_sum_bondDifferenceC_add_mass (n := 2) (ZMod.torusCast T) chamberGamma _ ρ
      m _ sum_smul_bondDirection_standard]
  exact det_chamberDiracC_linkPhaseC_connectionAct_add_chamberSeamField T _ ρ _ q hχ g B

/-- **`ℓ₀` is determined by the fine ratio on the printed disc** (QED3.tex 31a47c5
prop:interacting-one-cell, eq:interacting-one-cell-free-log l.18195–18199, the step "so the
resulting fine ratio is `N₀`", l.18237–18238), a THEOREM (no premise is another statement's
conclusion). WEAKER than the print, said first: the frame of
`exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball` (label RV141-a (1)–(5)): one
charge ceiling `ē₀`, one constant `𝒮 ≥ 1` and one cube threshold `M₀` after `(ρ, L, ε)`, odd
`L ≥ 5`, `ε ≤ 1/2`, the level data, real characters with `χ² = 1` below `k`, `e_* = q_k ≤ 1`,
`e_* ≤ e √h`, the masses `L^j m₀ ≤ 1`, the base the seam `A_χ`; the first clause of l.18190 at the
statement's `𝒮` (not the calibrated `𝒮` of l.17440); the probes are any two real fields `ĉ`, `ĉ'`
on the stop torus with the stop clause `L^k |ĉ| ≤ C_β / e` (l.17253–17254). STATEMENT: with the
level family `a(ĉ)(t)_j = L^{(k-j)/2} t ĉ`, the fine ratio `N₀(ĉ)(t)` at `a(ĉ)(t)_0 + A_χ` and the
object `ℓ₀(ĉ)(t) = ∑_{X ∈ 𝒫_k} 𝔓_k(X, t ĉ) + g(ĉ)(t)` of
`exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball`: if `N₀(ĉ') = N₀(ĉ)` on the
printed disc `|t| < t_x^+ = e_*^{3ε}/(√h C_β)` (l.17923), then `ℓ₀(ĉ') = ℓ₀(ĉ)` there. Proof:
`N₀ = e^{ℓ₀}` at each probe (`exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball`);
`ℓ₀` is continuous on the disc at each probe: the determinant part
(`exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_mul` at the constant radius
`e_*^{-1+3ε}`) and the trace-log series (`analyticOnNhd_tsum_trace_log_coarseOperatorC_mul_add`
with `exists_det_blockedOperatorC_chamberProbe_ne_zero_of_mem_ball` and
`exists_norm_insertion_chamberProbe_le_of_mem_ball`); both logarithms vanish together at `t = 0`
and the disc is connected (`Complex.eqOn_of_exp_comp_eqOn`). BINDER ORDER: as
`exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball` with the two probes and their
stop clauses in place of one; the hypothesis on the fine ratios after the `let`s. -/
theorem exists_chargeCeiling_oneCellFreeLog_eq_of_fineRatio_eq {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ,
      ∀ m T K : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m → M₀ ≤ ((L ^ m : ℕ) : ℝ) →
      ∀ (q : ℕ → ℝ) (m₀ : ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ),
        1 ≤ k → (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        0 < m₀ → (∀ j, j ≤ k → (L : ℝ) ^ j * m₀ ≤ 1) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * m₀ →
      ∀ e h Cβ : ℝ, 0 < h → 0 < Cβ → q k ≤ 1 → q k ≤ e * √h →
      ∀ ĉ ĉ' : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ, (∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ Cβ / e) →
        (∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ' l| ≤ Cβ / e) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
    let a : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ∀ j, LatticeLink
        (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ :=
      fun ĉ₀ t j l ↦ if hN : L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)) =
          L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) then
        (((L : ℝ) ^ (((k : ℝ) - j) / 2) : ℝ) : ℂ) *
          (t * (ĉ₀ (LatticeLink.congr (siteCast hN) (Equiv.refl (Fin 3)) l) : ℂ))
        else 0
    let N₀ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
        (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC (q 0) (a ĉ₀ t 0 +
              chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
            (m₀ : ℂ) • 1).det /
          (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC (q 0)
              (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
            (m₀ : ℂ) • 1).det
    let mj : ℕ → ℝ := fun _ ↦ m₀
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ k * m₀
    let qc : ℝ := q k
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ k
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
            (ej j) (αχ j))
          k X (fun l ↦ t * (ĉ₀ l : ℂ))) +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
            (chamberSitePhase L k qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))))) ^ i).trace / i
    (∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ)), N₀ ĉ' t = N₀ ĉ t) →
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ)), ℓ₀ ĉ' t = ℓ₀ ĉ t := by
  obtain ⟨ē₁, hē₁, 𝒮₁, h𝒮₁, M₁, H₁⟩ :=
    exists_chargeCeiling_fineRatio_eq_exp_oneCellFreeLog_of_mem_ball hρ hρ1 L hL hL5 hε hε2
  obtain ⟨a', -, ē₂, hē₂, H₂⟩ :=
    exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_mul hρ hρ1 L hL hL5 hε
      (αh := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨𝒮₃, h𝒮₃, M₃, H₃⟩ :=
    exists_norm_insertion_chamberProbe_le_of_mem_ball hρ hρ1 L hL (by omega)
  obtain ⟨𝒮₄, h𝒮₄, M₄, H₄⟩ :=
    exists_det_blockedOperatorC_chamberProbe_ne_zero_of_mem_ball hρ hρ1 L hL (by omega)
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, max 𝒮₁ (max 𝒮₃ 𝒮₄), le_max_of_le_left h𝒮₁,
    max M₁ (max (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2) (max M₃ M₄)),
    fun m T K hLM hodd h4 hM₀ q m₀ αχ k hk hlev hq0 hq hα hχ hm₀ hm1 μm hμm0 hμm e h Cβ hh hCβ
      hes1 hesh ĉ ĉ' hĉ hĉ' hcond ↦ ?_⟩
  intro a N₀ mj ej μ qc αc ℓ₀ hN
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (NeZero.pos L)
  have hes0 : 0 < q k := by
    have h1 := hq (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at h1
    rw [h1]
    exact mul_pos (Real.rpow_pos_of_pos hL0 _) (hq0 (k - 1) (by omega)).1
  have hK2 : 2 ≤ chamberFlowSide L m T K k := by
    have h1 := hlev (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at h1
    unfold chamberFlowSide
    calc 2 ≤ L ^ 1 := by rw [pow_one]; omega
      _ ≤ L ^ (T + (K - k) - m - 1) := Nat.pow_le_pow_right (NeZero.pos L) (by omega)
  have hg₁ : 0 ≤ (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm :=
    add_nonneg (inv_nonneg.2 (sub_nonneg.2 (inv_le_one_of_one_le₀ hL1)))
      (div_nonneg (by norm_num) hμm0.le)
  have hS : ∀ 𝒮' : ℝ, 1 ≤ 𝒮' → 𝒮' ≤ max 𝒮₁ (max 𝒮₃ 𝒮₄) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮' ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 := by
    intro 𝒮' h1 h2
    refine le_trans ?_ hcond
    have hsq : 𝒮' ^ 2 ≤ (max 𝒮₁ (max 𝒮₃ 𝒮₄)) ^ 2 := by nlinarith
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hes0.le _)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
  have hstep : ∀ j, j < k → q j ≤ q (j + 1) := fun j hj ↦ by
    rw [hq j hj]
    exact le_mul_of_one_le_left (hq0 j hj).1.le (Real.one_le_rpow hL1 (by norm_num))
  have hmono' : ∀ d j, j + d ≤ k → q j ≤ q (j + d) := by
    intro d
    induction d with
    | zero => intro j _; exact le_rfl
    | succ d ih => intro j hj; exact (ih j (by omega)).trans (hstep (j + d) (by omega))
  have hmono : ∀ j, j < k → q j ≤ q k := fun j hj ↦ by
    have h1 := hmono' (k - j) j (by omega)
    rwa [show j + (k - j) = k by omega] at h1
  have hq0' : ∀ j, j < k → 0 < q j ∧ q j ≤ ē₁ := fun j hj ↦
    ⟨(hq0 j hj).1, (hq0 j hj).2.trans (min_le_left _ _)⟩
  have hexp : ∀ c : LatticeLink
      (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ,
      (∀ l, ((L ^ k : ℕ) : ℝ) * |c l| ≤ Cβ / e) →
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ)), N₀ c t = Complex.exp (ℓ₀ c t) :=
    fun c hc ↦
    H₁ m T K hLM hodd h4 ((le_max_left _ _).trans hM₀) q m₀ αχ k hk hlev hq0' hq hα hχ hm₀
      hm1 μm hμm0 hμm e h Cβ hh hCβ hes1 hesh c hc (hS 𝒮₁ h𝒮₁ (le_max_left _ _))
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  have he : 0 < e := by
    by_contra hne
    have hne' : e ≤ 0 := not_lt.1 hne
    nlinarith
  have hρx : 0 < q k ^ (3 * ε) / (√h * Cβ) :=
    div_pos (Real.rpow_pos_of_pos hes0 _) (mul_pos hsh hCβ)
  have hrad : q k ^ (3 * ε) / (√h * Cβ) * (Cβ / e) ≤ q k ^ (-1 + 3 * ε) := by
    have hA : 0 ≤ q k ^ (3 * ε) := Real.rpow_nonneg hes0.le _
    rw [show (-1 + 3 * ε) = 3 * ε - 1 by ring, Real.rpow_sub_one hes0.ne', div_mul_div_comm,
      div_le_div_iff₀ (mul_pos (mul_pos hsh hCβ) he) hes0]
    nlinarith [mul_le_mul_of_nonneg_left hesh (mul_nonneg hA hCβ.le)]
  have hcont : ∀ c : LatticeLink
      (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ,
      (∀ l, ((L ^ k : ℕ) : ℝ) * |c l| ≤ Cβ / e) →
      ContinuousOn (ℓ₀ c) (Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ))) := by
    intro c hc
    have hP := H₂ m T K k hLM hodd h4 ((le_max_of_le_right (le_max_left _ _)).trans hM₀) hlev
      mj ej αχ
      (fun j hj ↦ ⟨hm₀.le, by
        change m₀ ≤ 1 / ((L ^ j : ℕ) : ℝ)
        rw [Nat.cast_pow, le_div_iff₀ (pow_pos hL0 j)]
        linarith [hm1 j hj.le], (hq0 j hj).1, (hq0 j hj).2.trans (min_le_right _ _), hχ j hj⟩)
      (fun _ ↦ q k ^ (-1 + 3 * ε))
      (fun j hj ↦ ⟨(Real.rpow_le_rpow_of_exponent_ge hes0 hes1 (by linarith)).trans
        (Real.rpow_le_rpow_of_nonpos (hq0 j hj).1 (hmono j hj) (by linarith)), le_rfl⟩)
      (Real.rpow_pos_of_pos hes0 _) c (q k ^ (3 * ε) / (√h * Cβ))
      (fun l ↦ (mul_le_mul_of_nonneg_left (hc l) hρx.le).trans hrad)
    have hg := analyticOnNhd_tsum_trace_log_coarseOperatorC_mul_add chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ L k (T := L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
      (N' := L * (L ^ m * chamberFlowSide L m T K k)) rfl μ qc c
      (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)
      Metric.isOpen_ball
      (fun t ht ↦ H₄ k hk (L ^ m) (chamberFlowSide L m T K k) hLM hodd h4
        ((le_max_of_le_right (le_max_of_le_right (le_max_right _ _))).trans hM₀) hK2 μ μm
        hμm0 hμm (hm1 k le_rfl) qc αc c e (q k) h Cβ ε hes0 hes1 hh hCβ hesh hε.le
        (abs_of_pos hes0).le hc (hS 𝒮₄ h𝒮₄ (le_max_of_le_right (le_max_right _ _))) t ht)
      (fun t ht ↦ (H₃ k hk (L ^ m) (chamberFlowSide L m T K k) hLM hodd h4
        ((le_max_of_le_right (le_max_of_le_right (le_max_left _ _))).trans hM₀) hK2 μ μm
        hμm0 hμm (hm1 k le_rfl) qc αc c e (q k) h Cβ ε hes0 hes1 hh hCβ hesh hε.le
        (abs_of_pos hes0).le hc (hS 𝒮₃ h𝒮₃ (le_max_of_le_right (le_max_left _ _))) t
        ht).2.trans_lt (by norm_num))
    exact (hP.add hg).continuousOn
  refine Complex.eqOn_of_exp_comp_eqOn (convex_ball _ _).isPreconnected (hcont ĉ' hĉ')
    (hcont ĉ hĉ) (fun s hs ↦ ?_) (Metric.mem_ball_self hρx) ?_
  · change Complex.exp (ℓ₀ ĉ' s) = Complex.exp (ℓ₀ ĉ s)
    rw [← hexp ĉ' hĉ' s hs, ← hexp ĉ hĉ s hs]
    exact hN s hs
  · simp only [ℓ₀, zero_mul]

/-- **`ℓ₀` is invariant under the lattice symmetries of the fine torus** (QED3.tex 31a47c5
prop:interacting-one-cell l.18200–18201 "It is independent of `c` and of the admitted placement",
proof l.18237–18238 "The lattice symmetries carrying one cell probe to another preserve the fine
determinant, so the resulting fine ratio is `N₀`"), a THEOREM in the frame of
`exists_chargeCeiling_oneCellFreeLog_eq_of_fineRatio_eq`, whose constants it takes by `obtain`.
WEAKER than the print, said first: that frame (label RV141-a (1)–(5)); the character of the fine
level is the antiperiodic one, `e^{i q_0 α_0{ν}} = -1` in every direction (l.948–949; the frame
has only `χ² = 1`); the statement is for the image `g ĉ` (`connectionAct`, read as a real field) of
a real stop probe `ĉ` under ANY affine signed permutation `g` of the torus, translations and
reflections included. NOT stated here: that the copy of the placed probe in an odd cell, or at
another admitted placement, is the image of the first cell's probe under the wall map of
l.17147–17153 composed with a translation (for the even cells the image identity is
`cellProbe_two_mul_eq_connectionAct`); the analyticity; the bounds l.18204–18208; `w_c`. STATEMENT:
with the `let`s of `exists_chargeCeiling_oneCellFreeLog_eq_of_fineRatio_eq`, the fine
ratios agree, `N₀(g ĉ)(t) = N₀(ĉ)(t)`, and `ℓ₀(g ĉ)(t) = ℓ₀(ĉ)(t)`, on `|t| < t_x^+`.
Proof: the level family of `g ĉ` at level zero is
`g` applied to that of `ĉ` (`connectionAct_mul_comp_linkCongr`); the fine determinant at the
antiperiodic seam is `g`-invariant
(`det_sum_bondDifferenceC_linkPhaseC_connectionAct_add_chamberSeamField`), so the two fine ratios
agree; then `exists_chargeCeiling_oneCellFreeLog_eq_of_fineRatio_eq`. BINDER ORDER: as
that statement with one probe, then `g` and the antiperiodic character. -/
theorem exists_chargeCeiling_oneCellFreeLog_connectionAct_eq {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ,
      ∀ m T K : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m → M₀ ≤ ((L ^ m : ℕ) : ℝ) →
      ∀ (q : ℕ → ℝ) (m₀ : ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ),
        1 ≤ k → (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        0 < m₀ → (∀ j, j ≤ k → (L : ℝ) ^ j * m₀ ≤ 1) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * m₀ →
      ∀ e h Cβ : ℝ, 0 < h → 0 < Cβ → q k ≤ 1 → q k ≤ e * √h →
      ∀ ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ, (∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ Cβ / e) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
      ∀ g : AffineSignedPerm (Fin 3),
      (∀ ν, Complex.exp (Complex.I * q 0 * αχ 0 (Set.powersetCard.ofSingleton ν)) = -1) →
    let a : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ∀ j, LatticeLink
        (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ :=
      fun ĉ₀ t j l ↦ if hN : L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)) =
          L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) then
        (((L : ℝ) ^ (((k : ℝ) - j) / 2) : ℝ) : ℂ) *
          (t * (ĉ₀ (LatticeLink.congr (siteCast hN) (Equiv.refl (Fin 3)) l) : ℂ))
        else 0
    let N₀ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
        (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC (q 0) (a ĉ₀ t 0 +
              chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
            (m₀ : ℂ) • 1).det /
          (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC (q 0)
              (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
            (m₀ : ℂ) • 1).det
    let mj : ℕ → ℝ := fun _ ↦ m₀
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ k * m₀
    let qc : ℝ := q k
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ k
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
            (ej j) (αχ j))
          k X (fun l ↦ t * (ĉ₀ l : ℂ))) +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
            (chamberSitePhase L k qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))))) ^ i).trace / i
    (∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ)),
      N₀ (fun l ↦ (connectionAct g (fun l ↦ (ĉ l : ℂ)) l).re) t = N₀ ĉ t) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ)),
      ℓ₀ (fun l ↦ (connectionAct g (fun l ↦ (ĉ l : ℂ)) l).re) t = ℓ₀ ĉ t := by
  obtain ⟨ē₀, hē₀, 𝒮, h𝒮, M₀, H⟩ :=
    exists_chargeCeiling_oneCellFreeLog_eq_of_fineRatio_eq hρ hρ1 L hL hL5 hε hε2
  refine ⟨ē₀, hē₀, 𝒮, h𝒮, M₀, fun m T K hLM hodd h4 hM₀ q m₀ αχ k hk hlev hq0 hq hα hχ hm₀ hm1
    μm hμm0 hμm e h Cβ hh hCβ hes1 hesh ĉ hĉ hcond g hanti ↦ ?_⟩
  intro a N₀ mj ej μ qc αc ℓ₀
  have hreal : ∀ l, (((connectionAct g (fun l ↦ (ĉ l : ℂ)) l).re : ℝ) : ℂ) =
      connectionAct g (fun l ↦ (ĉ l : ℂ)) l := fun l ↦
    Complex.ext (Complex.ofReal_re _) (by
      rw [Complex.ofReal_im, im_connectionAct_eq_zero g (fun l ↦ Complex.ofReal_im (ĉ l)) l])
  have hĉ' : ∀ l, ((L ^ k : ℕ) : ℝ) * |(connectionAct g (fun l ↦ (ĉ l : ℂ)) l).re| ≤
      Cβ / e := by
    rintro ⟨y, ν⟩
    have hu : |(((g.right.left ν : ℤˣ) : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (g.right.left ν) with h1 | h1 <;> simp [h1]
    simp only [connectionAct_apply_mk, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, abs_mul]
    rw [hu, one_mul]
    exact hĉ _
  have hfam : ∀ t : ℂ, a (fun l ↦ (connectionAct g (fun l ↦ (ĉ l : ℂ)) l).re) t 0 =
      connectionAct g (a ĉ t 0) := by
    intro t
    by_cases hP : L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
        L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))
    · simp only [a, dite_eq_left hP, hreal]
      exact (connectionAct_mul_comp_linkCongr hP g _ t (fun l ↦ (ĉ l : ℂ))).symm
    · simp only [a, dite_eq_right hP]
      exact (map_zero (connectionAct g)).symm
  have hNeq : ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * Cβ)),
      N₀ (fun l ↦ (connectionAct g (fun l ↦ (ĉ l : ℂ)) l).re) t = N₀ ĉ t := by
    intro t _
    have e1 := det_sum_bondDifferenceC_linkPhaseC_connectionAct_add_chamberSeamField
      (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ρ m₀ (q 0) hanti g (a ĉ t 0)
    rw [← hfam t] at e1
    exact congrArg (· / _) e1
  exact ⟨hNeq, H m T K hLM hodd h4 hM₀ q m₀ αχ k hk hlev hq0 hq hα hχ hm₀ hm1 μm hμm0 hμm e h Cβ
    hh hCβ hes1 hesh ĉ _ hĉ hĉ' hcond hNeq⟩

end AbelianGauge
