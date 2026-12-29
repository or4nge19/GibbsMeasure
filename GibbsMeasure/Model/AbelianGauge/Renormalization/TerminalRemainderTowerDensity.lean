/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderContinuous
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalBlockTwist
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalSmallFieldMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPartitionFree

/-!
# The terminal remainder at the tower density

QED3.tex 31a47c5 prop:term-remainder (l.14961–14971) at one stop, at the tower density and the
normaliser of the per-stop partition comparison (the premise `hrem` of
`exists_matterDefect_matterPartition_le_of_remainder_perStop`), with the continuity of the density
(thm:term-density, l.14996) and of the normaliser (l.14754–14756, l.14997) discharged.
RESTRICTION, said first: the Wilson parameter `ρ = 1/2` (l.949–950; the RG sections have
`0 < ρ < 1`, l.10244). REDUCTION on M1, VAC (the vacuum identity with `Λ`) and M2 and on the
READING `ε_B ≤ c_δ`, as `exists_forall_density_eq_mul_one_add_of_stop`.

* `AbelianGauge.exists_continuousOn_towerFineDensity_eq_mul_one_add_of_stop`.

## References

* QED3.tex 31a47c5: l.949–950, l.10244, l.14140–14152, l.14734, l.14754–14756,
  l.14901–14902, l.14961–14998.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal ComplexOrder

namespace AbelianGauge

/-- **The tower density at the twisted field is jointly continuous** (QED3.tex 31a47c5
thm:term-density, the continuity of l.14149–14150, used at l.14996): `(θ, A) ↦ Y(A + c_θ)`, with
`c_θ = θ_ν / (q N)` on the links of direction `ν`, is continuous. -/
theorem continuous_towerFineDensity_add_twist {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
    {L : ℕ} [NeZero L] (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin (n + 1)) L))
    (k N : ℕ) [NeZero N] (qb : Fin k → ℝ) (εv q M m : ℝ)
    (a : LatticeLink (Fin (n + 1) → ZMod (towerSize L N k)) (Fin (n + 1)) → ℂ) :
    Continuous fun x : (Fin (n + 1) → ℝ) × (LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ) ↦
      towerFineDensity L γ w ρ b k N qb εv q M m a (x.2 + fun l ↦ x.1 l.dir / (q * N)) :=
  (continuous_towerFineDensity γ w ρ b k N qb εv q M m a).comp'
    (continuous_snd.add (continuous_pi fun l ↦
      ((continuous_apply l.dir).comp continuous_fst).div_const _))

/-- **The normaliser of the per-stop comparison is continuous and has no zero** (QED3.tex
31a47c5 l.14997–14998, "the continuous positive twist determinant", with l.14754–14756): at `L > 1`,
`k ≥ 1`, a positive fine mass `m` with `m L^k ≤ 1` and `R` the antiperiodic twist
ratio, `θ ↦ det D_0(A_χ)/det D_0(1) · e^{-V} R(θ)` is continuous and positive, so nowhere zero. -/
theorem continuous_freeTwistNormaliser_and_ne_zero {L k N : ℕ} [NeZero L] [NeZero N] (hL : 1 < L)
    (hk : 1 ≤ k) {mf V : ℝ} (hmf : 0 < mf) (hmf1 : mf * (L : ℝ) ^ k ≤ 1)
    {R : (Fin 3 → ℝ) → ℝ}
    (hR : R = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k * N))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) (mf * (L : ℝ) ^ k)
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k * N))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) (mf * (L : ℝ) ^ k)
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)) :
    Continuous (fun θ : Fin 3 → ℝ ↦ (det (chamberDirac (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
            (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).re /
        (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
            (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
        (Real.exp (-V) * R θ)) ∧
      ∀ θ : Fin 3 → ℝ, (det (chamberDirac (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
            (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).re /
        (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
            (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
        (Real.exp (-V) * R θ) ≠ 0 := by
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k
  have hmfL : 0 < mf * (L : ℝ) ^ k := mul_pos hmf hLk
  have hRc : Continuous R := by
    rw [hR]
    exact continuous_twistCoarseRatio_antiperiodic (ZMod.torusCast (L ^ k * N)) hL hk
      (fun ν ↦ ZMod.torusCast_single _ ν) hmfL.le
  have hRp : ∀ θ, 0 < R θ := fun θ ↦ by
    rw [hR]
    exact twistCoarseRatio_antiperiodic_pos (ZMod.torusCast (L ^ k * N)) hL hk
      (fun ν ↦ ZMod.torusCast_single _ ν) hmfL hmf1 θ
  have hMf : 0 < mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i -
      1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := by linarith
  have hF1 : 0 < (det (chamberDirac (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
          (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).re :=
    (Complex.pos_iff.1 (det_chamberDirac_fromBlocks_neg_pos (ZMod.torusCast (towerSize L N k))
      (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) _ isHermitian_pauli (by norm_num)
      (fun i ↦ (standardWeights_pos i).le) hMf _)).1
  have hF2 : 0 < (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
          (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re :=
    (Complex.pos_iff.1 (det_chamberDiracC_one_pos (towerSize L N k) isHermitian_pauli
      (fun i ↦ (standardWeights_pos i).le) (by norm_num) hMf)).1
  exact ⟨continuous_const.mul (continuous_const.mul hRc),
    fun θ ↦ (mul_pos (div_pos hF1 hF2) (mul_pos (Real.exp_pos _) (hRp θ))).ne'⟩

/-- **prop:term-remainder at one stop at the tower density, with its continuity** (QED3.tex
31a47c5 l.14961–14971). RESTRICTION, said first: `ρ = 1/2` (l.949–950; the RG sections have
`0 < ρ < 1`, l.10244) and ONE stop. REDUCTION, NOT the source statement. PREMISES, named first:
(M1, lanes C9 and C9-B; l.14140–14152) `Y(θ, A) = Λ(θ) y_k^x(A^g + c_θ; 0)` on the terminal set,
`A^g = A - ∇λ₀`; (VAC, lane C9; l.14734, l.14988–14990) `Λ(θ) e^{-ε^v N³ + ∑ 𝔓(0)} det D^tw(θ + π𝟙)
/ det D^tw(π𝟙) = c(θ)`; (M2, lane C9; l.14901–14902) the activity and mass bounds with the domain
clause; the READING `ε_B ≤ c_δ` (l.17388–17390, l.17416–17418). DEFINITIONS, as hypotheses (as `R`):
`Y(θ, A)` is the tower density `towerFineDensity` at `A + c_θ`, `c(θ) = det D_0(A_χ)/det D_0(1) ·
e^{-V} R(θ)` with `R` the antiperiodic twist ratio: then the conclusion is the premise `hrem` of
`exists_matterDefect_matterPartition_le_of_remainder_perStop` at one stop. DISCHARGED: the
continuity of the density (`continuous_towerFineDensity_add_twist`, the print's thm:term-density,
l.14996) and of the normaliser, with no zero (`continuous_freeTwistNormaliser_and_ne_zero`,
l.14754–14756, l.14997). WEAKER, besides: the hypotheses of
`exists_forall_density_eq_mul_one_add_of_stop`, and `0 < m`, `m L^k ≤ 1` (the fine mass). BINDER
ORDER: `α`; `∃ 𝒮 ≥ 1`, `∃ M₀`, `∃ c_δ > 0`; the photon constants, `C^F`, `γ^F`, `L`, `K`, `q`, the
basis, `p₀`, the fine data and `ε`; then the stop and its data. -/
theorem exists_continuousOn_towerFineDensity_eq_mul_one_add_of_stop {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (L : ℕ) [NeZero L] {K : ℕ} {vK q : ℝ}, q = Real.exp (-depthLogCharge L vK K) →
      ∀ {ιb : Type*} [Fintype ιb] (b : OrthonormalBasis ιb ℝ (blockAxialKernel (Fin 3) L))
        (p₀ : ℕ) {εvf mf mc ε : ℝ},
      ∀ (μk : ℝ) {s k : ℕ}, s ≤ K → k = K - s → ∀ (N : ℕ) [NeZero N] {T : ℕ}
        [NeZero T] (sc K' : ℕ) [NeZero K'] [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*}
        [Fintype Cb] [DecidableEq Cb]
        (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) {e : ℝ},
      e = Real.exp (-depthLogCharge L vK s) →
      ∀ (εv m : ℂ) (Pol : Finset (Finset Cb))
        (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
        (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
            ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
        (Λ : (Fin 3 → ℝ) → ℂ) (cκ cfl p κ : ℝ)
        (h : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ) (d : Finset Cb → ℝ)
        (dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)))
        (wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt g)]
        {v V : ℝ} {R : (Fin 3 → ℝ) → ℝ}
        {Y : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ}
        {cR : (Fin 3 → ℝ) → ℝ},
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
        dirMean A = 0 →
        Y θ A = Λ θ * chamberTerminalDensity (1 / 2) μk L k N sc hT cube q α
          (fun _ ↦ Real.pi / q) εv m Pol 𝔓 𝓔 h𝓔
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N)) 0) →
      (∀ θ : Fin 3 → ℝ, Λ θ * (Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) *
          ((twistCoarseOperatorC (ZMod.torusCast (L ^ k * N)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ k * N)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
              (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det)) = ((cR θ : ℝ) : ℂ)) →
      activityNorm h κ d dom 𝓔 ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
        dirMean A = 0 →
        (chamberPhotonField L k N hT (A - gradient (Pi.single · 1) (basePointPotential A 0) +
          fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N)), 0) ∈ dom) →
      ‖m‖ ≤ e ^ (3 / 4 - 8 * ε) →
      2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * (towerCurlScale L (Fin 3) k * p) ≤
        cδ →
      0 ≤ p → 4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * p ≤ e ^ (-ε) →
      1 < L → Odd L → 1 ≤ k → 0 < μk → μk ≤ 1 →
      sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) → 3 * sc + L ^ k ≤ L ^ k * N →
      4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      e ≤ 1 → 0 ≤ ε → ε ≤ 1 / 6 → 226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ → 0 ≤ cfl →
      8 * terminalCalibConst CP γP CF γF ^ 2 * (N : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) k)⁻¹ + μk⁻¹) ≤ e ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ e ^ (-ε) →
      e ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ g, e ^ (-(1 / 4) + ε) ≤ h g) → (∀ Z ∈ Pol, Z.Nonempty) →
      (∀ y, ∑ Z ∈ Pol with y ∈ Z, Real.exp (-κ * d Z) ≤ cκ) →
      (Fintype.card Cb : ℝ) ≤ (N : ℝ) ^ 3 →
      (∀ g, wt g = (terminalCalibConst CP γP CF γF)⁻¹ * e ^ (-(1 / 4) + ε)) →
      0 < mf → mf * (L : ℝ) ^ k ≤ 1 →
      R = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k * N))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) (mf * (L : ℝ) ^ k)
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k * N))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) (mf * (L : ℝ) ^ k)
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) →
      (∀ (θ : Fin 3 → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ),
        Y θ A =
          towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) b k N
              (fun j : Fin k ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εvf q
              (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
              (fun _ ↦ ((Real.pi / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
              (A + fun l ↦ θ l.dir / (q * N))) →
      (∀ θ : Fin 3 → ℝ, cR θ =
          (det (chamberDirac (ZMod.torusCast (towerSize L N k))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N k : ℕ) : ℝ)))).re /
          (det (chamberDiracC (ZMod.torusCast (towerSize L N k))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
          (Real.exp (-V) * R θ)) →
      ∃ r : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
        ContinuousOn r {x | x.2 ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p) ∧
          dirMean x.2 = 0} ∧
        ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
          dirMean A = 0 → Y θ A = ((cR θ : ℝ) : ℂ) * (1 + r (θ, A)) ∧
            ‖r (θ, A)‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ := exists_continuousOn_density_eq_mul_one_add_of_stop hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, ?_⟩
  intro CP γP hCP hγP hP CF γF hCF hγF L _ K vK q hq ιb _ b p₀ εvf mf mc ε μk s k hs hk N _ T _ sc
    K' _ _ _ Cb _ _ hT cube e he εv m Pol 𝔓 𝓔 h𝓔 Λ cκ cfl p κ h d dom wt _ v V R Y cR hM1 hvac hE hζ
    hm hεδ hp hs4 hL1 hLo hk1 hμ hμ1 hNK hdvd hodd hN3 h4 hM he1 hε0 hε h226 hcκ0 hcfl hsc1 hsc2
    hsc3 hh hne hcκ hCb hwt hmf hmf1 hR hY hcR
  obtain ⟨hc, hc0⟩ := continuous_freeTwistNormaliser_and_ne_zero (V := V) hL1 hk1 hmf hmf1 hR
  have hYc : ContinuousOn (fun x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦
      Y x.1 x.2) {x | x.2 ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p) ∧
        dirMean x.2 = 0} :=
    (continuous_towerFineDensity_add_twist (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
      (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) b k N
      (fun j : Fin k ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εvf q
      (mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
      (fun _ ↦ ((Real.pi / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))).continuousOn.congr
      fun x _ ↦ hY x.1 x.2
  have hcRc : Continuous cR := hc.congr fun θ ↦ (hcR θ).symm
  have hcR0 : ∀ θ, cR θ ≠ 0 := fun θ ↦ by
    rw [hcR θ]
    exact hc0 θ
  exact H hCP hγP hP hCF hγF μk L hs hk N sc K' hT cube hq he εv m Pol 𝔓 𝓔 h𝓔 Y Λ cR ε cκ cfl p κ h
    d dom wt hYc hcRc hcR0 hM1 hvac hE hζ hm hεδ hp hs4 hL1 hLo hk1 hμ hμ1 hNK hdvd hodd hN3 h4 hM
    he1 hε0 hε h226 hcκ0 hcfl hsc1 hsc2 hsc3 hh hne hcκ hCb hwt

end AbelianGauge
