/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedStopConstants
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedStopLatticeUnits
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallFieldSeam
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSeamDeterminant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCommonPartitionPerStop

/-!
# The remainder of the tuned stop in the form of the common partition comparison

QED3.tex 31a47c5 prop:term-remainder (l.14961–14971) at the stop of the tuned trajectory, in the
form in which thm:term-common-partition (l.15103–15149) uses it: lattice units (l.13851–13858,
l.14039–14042), the antiperiodic boundary condition as the constant link `π/(q n)` on every link
of the fine torus of side `n` (l.948–949), and the normaliser
`det 𝒟_M[constantLink π/n] / det 𝒟_M[1] · e^{-V} R(θ)` with `V = 0`. RESTRICTION, said first: the
Wilson parameter `ρ = 1/2` (l.949–950; the RG sections have `0 < ρ < 1`, l.10244).

* `AbelianGauge.towerFineDensity_chamberSeamField_eq_const`: the iterated box density at the seam
  connection `A_χ` (`α_χ = π/q`) is the density at the constant link `π/(q n)` (the seam potential,
  l.6428–6431).
* `AbelianGauge.exists_constants_towerFineDensity_constantLink_eq_mul_one_add_of_tunedFlowStop`:
  the remainder of the tuned tower density at one stop in that form.

## References

* QED3.tex 31a47c5: l.948–950, l.6428–6431, l.10244, l.13851–13858, l.14039–14042,
  l.14961–14971, l.15103–15149.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **The iterated box density at the seam connection is the density at the constant
antiperiodic link** (QED3.tex 31a47c5 l.948–949, l.6428–6431): on the fine torus `(ℤ/n)³`,
`n = L^k N`, for `q ≠ 0`, every `γ`, `w`, `ρ`, basis, radius family, `ε^v`, `M`, `m` and every
real `A`, `Y(A)` with the external connection `A_χ` (the seam at `α_χ = π/q` in every direction)
equals `Y(A)` with the constant connection `π/(q n)` on every link. Proof: the integrands agree,
`fineWeight_twist_add_chamberSeamField` at the twist `θ = 0` and the external field `a = 0`. -/
theorem towerFineDensity_chamberSeamField_eq_const {s : Type*} [DecidableEq s] [Fintype s]
    (L : ℕ) [NeZero L] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {κ : Type*}
    [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N]
    (qb : Fin k → ℝ) (εv : ℝ) {q : ℝ} (hq : q ≠ 0) (M m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerFineDensity L γ w ρ b k N qb εv q M m
        (chamberSeamField (towerSize L N k) fun _ ↦ Real.pi / q) A =
      towerFineDensity L γ w ρ b k N qb εv q M m
        (fun _ ↦ ((Real.pi / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) A := by
  unfold towerFineDensity
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun z ↦ ?_)
  have h := fineWeight_twist_add_chamberSeamField (towerSize L N k) hq γ w ρ εv M m
    (towerFieldOfBasis (Fin 3) L b k N A z) 0 0
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg (fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m) ?_
    funext l
    simp
  · refine congrArg (fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m) ?_
    funext l
    simp

/-- REDUCTION on the remaining numerical premises of
`exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop` (named first, all
standing: the calibration premises `2 e C ℓ² P ≤ c_δ`, `4 C ℓ² P ≤ e^{-ε}`, the cube relations of
`K'`, the bounds on `M₀`, `𝒮`, `c_κ`, `c_fl`, the polymer sum and the weight `wt`). WEAKER THAN THE
PRINT, said first: every item of that statement stands (`ρ = 1/2`; `Y_*` the carrier's tower fine
density from the tuned initial pair; the external families `𝔓_i` parameters vanishing at the zero
connection; the vacuum term `e^{-ε_k^v ℓ³}` is `1`, here `V = 0`; the radius exponent `p_0` before
the threshold on `m`, here a natural number; the continuity clause not stated).
**prop:term-remainder at the stop of the tuned trajectory in the form of the premise of the
common partition comparison** (QED3.tex 31a47c5 l.14961–14971, used in l.15103–15149): at the
stop level `j + 1 = k_*`, with `n = L^{k_*} N`, `N = L (L^m K'_{k_*})`, the level-zero charge
`q = e^{-v̂_K}`, the stop charge `e = e^{-v̂_{K - k_*}}`, `v = v̂_{K - k_*}`, the tuned pair
`(m_c, ε^v)` and the reference mass `m = μ̂_K`: for every `θ` and every mean-zero real `A` with
`|curl A| ≤ c_{k_*} P` (lattice units), the tower density with the radii
`(v + (i+1) log L/2)^{p_0}`, the mass `m + (ρ/2) ∑ w`, the counterterm `m_c` and the constant
antiperiodic link `π/(q n)`, at
`A + θ/(q N)`, is `det 𝒟_M[constantLink π/n] / det 𝒟_M[1] · e^{-V} R(θ) · (1 + r)` with
`‖r‖ ≤ ½ e^{1/4-9ε}`, `R(θ)` the antiperiodic coarse ratio at the blocking coefficient
`(1 - L⁻¹)/(1 - L^{-k_*})` and the coarse mass `m L^{k_*}`: the premise `hrem` of
`exists_matterDefect_matterPartition_le_of_remainder_perStop` at these data. Proof: the source
statement at `p0 = p_0`; its print-unit field moved to lattice units (as in
`exists_forall_towerFineDensity_eq_mul_one_add_and_latticeUnits_of_tunedFlowStop`); the radii
`v̂_{K-(k_*-1-i)}^{p_0} = (v + (i+1) log L/2)^{p_0}` (`Real.rpow_natCast`); the seam moved to the
constant link in the density (`towerFineDensity_chamberSeamField_eq_const`) and in the free
determinant (`det_chamberDiracC_linkPhaseC_chamberSeamField_eq_constantLink`); the order of the
mass sums. BINDER ORDER: as the source statement with `p_0 ∈ ℕ` in the place of `p0`; then the
data `N`, `v`, `ε^v`, `q`, `m`, `m_c`, `V`, `p_1`, `e`, `R` given by equations, `θ`, `A`. -/
theorem exists_constants_towerFineDensity_constantLink_eq_mul_one_add_of_tunedFlowStop
    {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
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
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p₀ → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ (K' : ℕ) [NeZero K'] (cκ cfl : ℝ)
        (wt : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt g)],
      2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) * terminalCalibConst CP γP CF γF *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) →
      (L ^ (j + 1) * L ^ m) * K' = L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) →
      L ^ (j + 1) ∣ L ^ (j + 1) * L ^ m →
      Odd (L ^ (j + 1) * L ^ m / L ^ (j + 1)) →
      3 * (L ^ (j + 1) * L ^ m) + L ^ (j + 1) ≤ L ^ (j + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) →
      4 * L ^ (j + 1) < L ^ (j + 1) * L ^ m →
      M₀ * ((L ^ (j + 1) : ℕ) : ℝ) ≤ ((L ^ (j + 1) * L ^ m : ℕ) : ℝ) →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ → 0 ≤ cfl →
      8 * terminalCalibConst CP γP CF γF ^ 2 * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + ((L : ℝ) ^ (j + 1) * depthMass L mbar K)⁻¹) ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ + 5 * cfl + 6) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ y, ∑ Z ∈ connectedPolymers (L * chamberFlowSide L m T K (j + 1)) with y ∈ Z,
        Real.exp (-κd * size (L * chamberFlowSide L m T K (j + 1)) Z) ≤ cκ) →
      (∀ g, wt g = (terminalCalibConst CP γP CF γF)⁻¹ *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-(1 / 4) + ε)) →
      ∀ (N : ℕ) [NeZero N], N = L * (L ^ m * chamberFlowSide L m T K (j + 1)) →
      ∀ (v εv q ms mc V p₁ e : ℝ) (R : (Fin 3 → ℝ) → ℝ),
      v = depthLogCharge L vK (K - (j + 1)) →
      εv = (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar (p₀ : ℝ) r).2 →
      q = Real.exp (-depthLogCharge L vK K) → ms = depthMass L mbar K →
      mc = (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar (p₀ : ℝ) r).1 → V = 0 →
      p₁ = P → e = Real.exp (-depthLogCharge L vK (K - (j + 1))) →
      R = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * N))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ (j + 1))) (ms * (L : ℝ) ^ (j + 1))
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * N))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ (j + 1))) (ms * (L : ℝ) ^ (j + 1))
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) (j + 1) * p₁),
        dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) bE
          (j + 1) N (fun i : Fin (j + 1) ↦ (v + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
          (ms + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N (j + 1) : ℕ)) : ℝ) : ℂ))
          (A + fun l ↦ θ l.dir / (q * N)) =
          (((det (chamberDirac (ZMod.torusCast (towerSize L N (j + 1)))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (ms + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N (j + 1) : ℕ) : ℝ)))).re /
            (det (chamberDiracC (ZMod.torusCast (towerSize L N (j + 1)))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (ms + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
            (Real.exp (-V) * R θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p₀
  refine (H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα (p₀ : ℝ)).mono fun m Hm ↦ ?_
  intro p
  obtain ⟨ē, hē, H1⟩ := Hm p
  refine ⟨ē, hē, ?_⟩
  intro CP γP hCP hγP hLan CF γF hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop 𝔓 h𝔓 j hj P hP0 hPle K' _ cκ cfl wt _ hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ hcfl
    h8 h4b he18 hpol hwt N _ hN v εv q ms mc V p₁ e R hv hεv hqq hms hmc hV hp₁ he hR θ A hA hmean
  subst N v εv q ms mc V p₁ e R
  have hL8 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL13 : 13 ≤ L := by omega
  have hjK : j + 1 ≤ K := by
    rw [hj]
    exact (chamberFlowSide_data_of_stopDepth_lt hL13 hL (by linarith) hscale h31 hT hK).2.1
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
  obtain ⟨δ, hδ, hδn⟩ := H1 hCP hγP hLan hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX
    (by exact_mod_cast hp0) hmbar hstop 𝔓 h𝔓 j hj P hP0 hPle K' cκ cfl wt hδ1 hδ2 hK' hdvd hodd h3
    h4 hM0 h226 hcκ hcfl h8 h4b he18 hpol hwt θ _ hA' hm'
  have efield : ((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • ((towerCurlScale L (Fin 3) (j + 1))⁻¹ • A +
      fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
          (Fin 3) ↦
        θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) =
      A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
          (Fin 3) ↦
        θ l.dir / (Real.exp (-depthLogCharge L vK K) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)) := by
    rw [hsc, smul_add, smul_inv_smul₀ hcpos.ne', ← hq]
    congr 1
    funext l
    rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc',
      show Real.exp (-depthLogCharge L vK K) * towerCurlScale L (Fin 3) (j + 1) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) =
        towerCurlScale L (Fin 3) (j + 1) * (Real.exp (-depthLogCharge L vK K) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)) by ring,
      mul_div_mul_left _ _ hcpos.ne']
  rw [efield, inv_div] at hδ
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
  have hM : depthMass L mbar K + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i =
      1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + depthMass L mbar K :=
    add_comm _ _
  have hmL : depthMass L mbar K * (L : ℝ) ^ (j + 1) = (L : ℝ) ^ (j + 1) * depthMass L mbar K :=
    mul_comm _ _
  refine ⟨δ, ?_, hδn⟩
  rw [hqb, hM, hmL, ← towerFineDensity_chamberSeamField_eq_const L _ _ _ bE (j + 1)
      (L * (L ^ m * chamberFlowSide L m T K (j + 1))) _ _ hq0,
    ← det_chamberDiracC_linkPhaseC_chamberSeamField_eq_constantLink
      (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) _ _ _ _ hq0]
  simp only [neg_zero, Real.exp_zero, one_mul]
  exact hδ

universe u

open CubicalCochain

/-- REDUCTION, NOT the source statement. PREMISES, named first: (C2) the two tori's OWN tuned
pairs agree, `chamberTunedFlowPair` at `T₂` equals it at `T₁`. This premise is NOT
thm:rgfl-common-pair (QED3.tex 31a47c5 l.13749–13763), which asserts that the ONE pair `P_N(e)`,
tuned on the top torus, is controlled on every side and that its mass and vacuum sequences agree
with those of the top torus up to each side's stop. The print does not assert this premise, and it
fails whenever an extraction below the top stop is non-zero: the reference torus's own fixed point
has mass `0` at its own stop, which lies strictly below the top stop (the stop depths,
l.13434–13453), while the print's terminal mass on the reference torus is the top trajectory's,
`|m_*| ≤ ⅛ e_*^{3/4-8ε}`, in general not `0` (eq:rgfl-reference-terminal-input, l.13806–13811).
The statement is kept only as the algebra of the bridge. Further premises: at each stop the
numerical premises of
`exists_constants_towerFineDensity_constantLink_eq_mul_one_add_of_tunedFlowStop` (the
calibration premises, the cube relations of `K'_i`, the bounds on `M₀`, `𝒮`, `c_κ`, `c_fl`, the
polymer sum and the weight) and its stop data; and the premises of
`exists_matterDefect_matterPartition_le_of_remainder_perStop` other than `hrem`, `|V_i|`, `R_i`,
`1 ≤ v_i`, `1 ≤ C₀`, `0 < m ≤ 1` (the zero-flux isometries `f_i`, the directions `dl`, the
exponent condition `28 ≤ p₀ v_i^{p₀-1}`, the two tails `12 ℓ_i³(…) ≤ e_i`, the two penalty tails
at `C_Σ`, `γ_Σ` with their equations, the bounds on `μ₋`, the side relation `n_2 = L n_1` and the
mass relation at `m̄'`). WEAKER THAN THE PRINT, said first: the items of both statements (`ρ = 1/2`;
the external families `𝔓_i` parameters vanishing at the zero connection; the tuned pair of the
carrier); the premise C2, which is not the print's.
**thm:term-common-partition at two stops of the tuned trajectory, with the remainder of
prop:term-remainder discharged** (QED3.tex 31a47c5 l.15103–15149 through l.14961–14971): at the
level-zero charge `q = e^{-v̂_K}`, the reference mass `m = μ̂_K`, the counterterm `m_c` of the tuned
pair and the sides `N_i = L (L^m K'_{k_i})`, `k_i = j_i + 1`,
`|L³ log z_{n_1} - log z_{L n_1}| ≤ (L³ + 1)(C (-log(1 - e^{-κ/L})) + 1)` (eq:term-matter-comparison
with the carrier's `ε_5`), and the same without the absolute value. DISCHARGED: `hrem` at both
stops (`exists_constants_towerFineDensity_constantLink_eq_mul_one_add_of_tunedFlowStop`, with the
pair of `T₂` replaced by that of `T₁` through the premise C2), `V_i = 0`, `R_i` by its definition,
`v_i ≥ 1`, `C₀ = terminalCalibConst C_P γ_P C^F γ^F ≥ 1`, `0 < μ̂_K ≤ 1`, `0 < q`, `0 < e_i`.
BINDER ORDER: `α` and the linear orders; the comparison's `κ`, `C`, `κ'`, `C'`, `C^F`, `γ^F`; then
`𝒮`, `M₀`, `c_δ`; `L` and its frame, `κ_d`, `ε`, `p₀ ∈ ℕ`, eventually in `m`, `p`, `∃ ē`; the
photon constants; the shared flow data `r`, `K`, `v_K`, `m̄`, `c` and `q`; `T₁`, `T₂` and C2;
stop 1 with `N₁`; stop 2 with `N₂`; `m_f`, `m_c` by their equations; the comparison's data. -/
theorem exists_constants_matterDefect_matterPartition_le_of_tunedFlowStops {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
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
      ∀ (r K : ℕ) (vK mbar c : ℝ),
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p₀ → 0 < mbar →
      ∀ {q : ℝ}, q = Real.exp (-depthLogCharge L vK K) →
      ∀ T₁ T₂ : ℕ,
      chamberTunedFlowPair L m T₂ K vK ε α κd (1 / 2) bE mbar (p₀ : ℝ) r =
        chamberTunedFlowPair L m T₁ K vK ε α κd (1 / 2) bE mbar (p₀ : ℝ) r →
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T₁ K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      depthSizeIndex L m r T₁ vK 0 ≤ 0 → stopDepth L m r T₁ vK < K →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T₁ K vK)) ≤ ē →
      ∀ 𝔓₁ : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T₁ K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T₁ K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓₁ i X 0 = 0) →
      ∀ j₁ : ℕ, j₁ + 1 = stopLevel L m r T₁ K vK →
      ∀ P₁ : ℝ, 0 ≤ P₁ → P₁ ≤ depthLogCharge L vK (K - (j₁ + 1)) ^ p →
      ∀ (K'₁ : ℕ) [NeZero K'₁] (cκ₁ cfl₁ : ℝ)
        (wt₁ : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₁ K (j₁ + 1)))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt₁ g)],
      2 * Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) * terminalCalibConst CP γP CF γF *
          ((L * (L ^ m * chamberFlowSide L m T₁ K (j₁ + 1)) : ℕ) : ℝ) ^ 2 * P₁ ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * ((L * (L ^ m * chamberFlowSide L m T₁ K
          (j₁ + 1)) : ℕ) : ℝ) ^ 2 * P₁ ≤ Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (-ε) →
      (L ^ (j₁ + 1) * L ^ m) * K'₁ =
        L ^ (j₁ + 1) * (L * (L ^ m * chamberFlowSide L m T₁ K (j₁ + 1))) →
      L ^ (j₁ + 1) ∣ L ^ (j₁ + 1) * L ^ m →
      Odd (L ^ (j₁ + 1) * L ^ m / L ^ (j₁ + 1)) →
      3 * (L ^ (j₁ + 1) * L ^ m) + L ^ (j₁ + 1) ≤ L ^ (j₁ + 1) *
          (L * (L ^ m * chamberFlowSide L m T₁ K (j₁ + 1))) →
      4 * L ^ (j₁ + 1) < L ^ (j₁ + 1) * L ^ m →
      M₀ * ((L ^ (j₁ + 1) : ℕ) : ℝ) ≤ ((L ^ (j₁ + 1) * L ^ m : ℕ) : ℝ) →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ₁ → 0 ≤ cfl₁ →
      8 * terminalCalibConst CP γP CF γF ^ 2 * ((L * (L ^ m * chamberFlowSide L m T₁ K
          (j₁ + 1)) : ℕ) : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j₁ + 1))⁻¹ + ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)⁻¹) ≤
        Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ₁ + 5 * cfl₁ + 6) *
          ((L * (L ^ m * chamberFlowSide L m T₁ K (j₁ + 1)) : ℕ) : ℝ) ^ 3 ≤
        Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (-ε) →
      Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ y, ∑ Z ∈ connectedPolymers (L * chamberFlowSide L m T₁ K (j₁ + 1)) with y ∈ Z,
        Real.exp (-κd * size (L * chamberFlowSide L m T₁ K (j₁ + 1)) Z) ≤ cκ₁) →
      (∀ g, wt₁ g = (terminalCalibConst CP γP CF γF)⁻¹ *
        Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (-(1 / 4) + ε)) →
      ∀ {N₁ : ℕ} [NeZero N₁], N₁ = L * (L ^ m * chamberFlowSide L m T₁ K (j₁ + 1)) →
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T₂ K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      depthSizeIndex L m r T₂ vK 0 ≤ 0 → stopDepth L m r T₂ vK < K →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T₂ K vK)) ≤ ē →
      ∀ 𝔓₂ : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T₂ K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T₂ K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓₂ i X 0 = 0) →
      ∀ j₂ : ℕ, j₂ + 1 = stopLevel L m r T₂ K vK →
      ∀ P₂ : ℝ, 0 ≤ P₂ → P₂ ≤ depthLogCharge L vK (K - (j₂ + 1)) ^ p →
      ∀ (K'₂ : ℕ) [NeZero K'₂] (cκ₂ cfl₂ : ℝ)
        (wt₂ : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T₂ K (j₂ + 1)))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt₂ g)],
      2 * Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) * terminalCalibConst CP γP CF γF *
          ((L * (L ^ m * chamberFlowSide L m T₂ K (j₂ + 1)) : ℕ) : ℝ) ^ 2 * P₂ ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * ((L * (L ^ m * chamberFlowSide L m T₂ K
          (j₂ + 1)) : ℕ) : ℝ) ^ 2 * P₂ ≤ Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ^ (-ε) →
      (L ^ (j₂ + 1) * L ^ m) * K'₂ =
        L ^ (j₂ + 1) * (L * (L ^ m * chamberFlowSide L m T₂ K (j₂ + 1))) →
      L ^ (j₂ + 1) ∣ L ^ (j₂ + 1) * L ^ m →
      Odd (L ^ (j₂ + 1) * L ^ m / L ^ (j₂ + 1)) →
      3 * (L ^ (j₂ + 1) * L ^ m) + L ^ (j₂ + 1) ≤ L ^ (j₂ + 1) *
          (L * (L ^ m * chamberFlowSide L m T₂ K (j₂ + 1))) →
      4 * L ^ (j₂ + 1) < L ^ (j₂ + 1) * L ^ m →
      M₀ * ((L ^ (j₂ + 1) : ℕ) : ℝ) ≤ ((L ^ (j₂ + 1) * L ^ m : ℕ) : ℝ) →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ₂ → 0 ≤ cfl₂ →
      8 * terminalCalibConst CP γP CF γF ^ 2 * ((L * (L ^ m * chamberFlowSide L m T₂ K
          (j₂ + 1)) : ℕ) : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j₂ + 1))⁻¹ + ((L : ℝ) ^ (j₂ + 1) * depthMass L mbar K)⁻¹) ≤
        Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ₂ + 5 * cfl₂ + 6) *
          ((L * (L ^ m * chamberFlowSide L m T₂ K (j₂ + 1)) : ℕ) : ℝ) ^ 3 ≤
        Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ^ (-ε) →
      Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ y, ∑ Z ∈ connectedPolymers (L * chamberFlowSide L m T₂ K (j₂ + 1)) with y ∈ Z,
        Real.exp (-κd * size (L * chamberFlowSide L m T₂ K (j₂ + 1)) Z) ≤ cκ₂) →
      (∀ g, wt₂ g = (terminalCalibConst CP γP CF γF)⁻¹ *
        Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) ^ (-(1 / 4) + ε)) →
      ∀ {N₂ : ℕ} [NeZero N₂], N₂ = L * (L ^ m * chamberFlowSide L m T₂ K (j₂ + 1)) →
      ∀ {mf mc : ℝ}, mf = depthMass L mbar K →
      mc = (chamberTunedFlowPair L m T₁ K vK ε α κd (1 / 2) bE mbar (p₀ : ℝ) r).1 →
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
      0 < μm → μm ≤ mf * (L : ℝ) ^ (j₁ + 1) → mf * (L : ℝ) ^ (j₁ + 1) ≤ 1 →
      μm ≤ mf * (L : ℝ) ^ (j₂ + 1) → mf * (L : ℝ) ^ (j₂ + 1) ≤ 1 →
      Cs = twistPenaltyConst (2 * twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm)
          (enlargedDerivConst (responseScaleConst CF γF))
          (enlargedRadiusConst μm (responseScaleConst CF γF))) C' κ' μm →
      γs = twistPenaltyRate (enlargedRadiusConst μm (responseScaleConst CF γF)) κ' μm →
      towerSize L N₂ (j₂ + 1) = L * towerSize L N₁ (j₁ + 1) → 0 < mb →
      mf * ((towerSize L N₁ (j₁ + 1) : ℕ) : ℝ) = depthMass L mb d * (L : ℝ) ^ (Tm + d) →
      |matterDefect L (matterPartition (towerSize L N₁ (j₁ + 1)) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))
          (matterPartition (L * towerSize L N₁ (j₁ + 1)) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))| ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) ∧
        matterDefect L (matterPartition (towerSize L N₁ (j₁ + 1)) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))
          (matterPartition (L * towerSize L N₁ (j₁ + 1)) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((mf + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc)) ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  obtain ⟨κ, hκ, C, hC, κ', hκ', C', hC', CF, hCF, γF, hγF, hγF1, h𝒮F, H358⟩ :=
    exists_matterDefect_matterPartition_le_of_remainder_perStop
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, HA⟩ :=
    exists_constants_towerFineDensity_constantLink_eq_mul_one_add_of_tunedFlowStop hα0 hα1
  refine ⟨κ, hκ, C, hC, κ', hκ', C', hC', CF, hCF, γF, hγF, hγF1, h𝒮F, 𝒮, h𝒮, M₀, cδ, hcδ, ?_⟩
  intro L _ hL κb _ bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p₀
  refine (HA L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p₀).mono fun m Hm ↦ ?_
  intro p
  obtain ⟨ē, hē, H1⟩ := Hm p
  refine ⟨ē, hē, ?_⟩
  intro CP γP hCP hγP hLan r K vK mbar c hvK hr hscale h31 hcX hp0 hmbar q hq T₁ T₂ hpair
    hc₁ hT₁ hK₁ hstop₁ 𝔓₁ h𝔓₁ j₁ hj₁ P₁ hP0₁ hPle₁ K'₁ _ cκ₁ cfl₁ wt₁ _ hδ1₁ hδ2₁ hK'₁ hdvd₁ hodd₁
    h3₁ h4₁ hM0₁ h226₁ hcκ₁ hcfl₁ h8₁ h4b₁ he18₁ hpol₁ hwt₁ N₁ _ hN₁
    hc₂ hT₂ hK₂ hstop₂ 𝔓₂ h𝔓₂ j₂ hj₂ P₂ hP0₂ hPle₂ K'₂ _ cκ₂ cfl₂ wt₂ _ hδ1₂ hδ2₂ hK'₂ hdvd₂ hodd₂
    h3₂ h4₂ hM0₂ h226₂ hcκ₂ hcfl₂ h8₂ h4b₂ he18₂ hpol₂ hwt₂ N₂ _ hN₂ mf mc hmf hmc
    F₁ F₂ _ _ _ _ _ _ _ _ _ _ f₁ f₂ dl Cs γs mb μm Tm d hf₁ hf₂ hdl hdl3 hdl₁ hdl₂ h28₁ h28₂
    hgt₁ hgt₂ htt₁ htt₂ hμm hμm₁ hμu₁ hμm₂ hμu₂ hCs hγs h₁₂ hmb hmn
  subst mf mc
  have hCF0 : 0 ≤ CF := by linarith
  have hL8 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := by omega
  have hrem₁ := H1 hCP hγP hLan hCF0 hγF r T₁ K vK mbar c hc₁ hvK hr hscale h31 hT₁ hK₁ hcX hp0
    hmbar hstop₁ 𝔓₁ h𝔓₁ j₁ hj₁ P₁ hP0₁ hPle₁ K'₁ cκ₁ cfl₁ wt₁ hδ1₁ hδ2₁ hK'₁ hdvd₁ hodd₁ h3₁ h4₁
    hM0₁ h226₁ hcκ₁ hcfl₁ h8₁ h4b₁ he18₁ hpol₁ hwt₁ N₁ hN₁ _ _ q _ _ _ _ _ _ rfl rfl hq rfl rfl rfl
    rfl rfl rfl
  have hrem₂ := H1 hCP hγP hLan hCF0 hγF r T₂ K vK mbar c hc₂ hvK hr hscale h31 hT₂ hK₂ hcX hp0
    hmbar hstop₂ 𝔓₂ h𝔓₂ j₂ hj₂ P₂ hP0₂ hPle₂ K'₂ cκ₂ cfl₂ wt₂ hδ1₂ hδ2₂ hK'₂ hdvd₂ hodd₂ h3₂ h4₂
    hM0₂ h226₂ hcκ₂ hcfl₂ h8₂ h4b₂ he18₂ hpol₂ hwt₂ N₂ hN₂ _
    (chamberTunedFlowPair L m T₁ K vK ε α κd (1 / 2) bE mbar (p₀ : ℝ) r).2 q _
    (chamberTunedFlowPair L m T₁ K vK ε α κd (1 / 2) bE mbar (p₀ : ℝ) r).1 _ _ _ _ rfl
    (by rw [hpair]) hq rfl (by rw [hpair]) rfl rfl rfl rfl
  have hv : ∀ i : ℕ, 1 ≤ depthLogCharge L vK (K - i) := fun i ↦ by
    have h1 : (0 : ℝ) ≤ ((K - i : ℕ) : ℝ) / 2 * Real.log L :=
      mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hL1.le))
    simp only [depthLogCharge]
    linarith
  have hq0 : 0 < q := by
    rw [hq]
    exact Real.exp_pos _
  exact H358 bE N₁ (j₁ + 1) N₂ (j₂ + 1) f₁ f₂ hL (by omega) hq0 hf₁ hf₂ hdl hdl3 hdl₁ hdl₂
    (hv (j₁ + 1)) (hv (j₂ + 1)) h28₁ h28₂ (one_le_terminalCalibConst CP γP hCF0 hγF) hP0₁ hP0₂
    hε.le hεbar (Real.exp_pos (-depthLogCharge L vK (K - (j₁ + 1))))
    (Real.exp_pos (-depthLogCharge L vK (K - (j₂ + 1)))) he18₁ he18₂ hgt₁ hgt₂ htt₁ htt₂ hrem₁
    hrem₂ (by omega) (by omega) hμm hμm₁ hμu₁ hμm₂ hμu₂ rfl rfl hCs hγs
    (by rw [abs_zero]; positivity) (by rw [abs_zero]; positivity) h₁₂
    (depthMass_pos hL1 hmbar K) (depthMass_le_one hL1 hmbar K) hmb hmn

end AbelianGauge
