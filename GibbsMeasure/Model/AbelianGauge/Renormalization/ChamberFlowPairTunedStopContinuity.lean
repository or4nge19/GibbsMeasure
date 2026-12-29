/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedStopRemainder
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderContinuous
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalBlockTwist
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalSmallFieldMass

/-!
# The stop remainder of the tuned trajectory is continuous

QED3.tex 31a47c5 prop:term-remainder (l.14961–14971), its continuity sentence l.14971 "The
remainder is continuous in `(θ, A)` on this set" and its proof l.14996–14998, at the stop of the
tuned trajectory: the remainder of eq:term-density-remainder is one function, continuous on the
set of mean-zero fields with `|curl A| ≤ P` and all twists.

In `AbelianGauge`:

* `exists_continuousOn_towerFineDensity_eq_mul_one_add_of_tunedFlowStop`.

## References

* QED3.tex 31a47c5: l.14149–14150, l.14961–14971, l.14996–14998.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- REDUCTION on the remaining numerical premises of
`exists_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop` (named first, in its binder
order: the calibration premises `2 e C ℓ² P ≤ c_δ`, `4 C ℓ² P ≤ e^{-ε}`, the cube relations of
`K'`, the bounds on `M₀`, `𝒮`, `c_κ`, `c_fl`, the polymer sum and the weight `wt`); no other
premise. WEAKER THAN THE PRINT, said first: every item of that statement stands: `Y_*` is the
carrier's tower fine density from the tuned initial pair, normalised at the periodic free
operator, so the positive real `c = det 𝒟_M[1] / det 𝒟_M[A_χ]` divides the right side; the
external families `𝔓_i` are parameters vanishing at the zero connection; the vacuum term is `1`;
`p₀` is bound before the threshold on `m`; the weaker-than-print items of the statements composed
there. The continuity is on the set `S` of pairs `(θ, A)`, `θ ∈ ℝ³`, `A` mean-zero with
`|curl A| ≤ P`, in the print's units (the twist `θ/(e_{k_*} N_*)` inside the scaling
`(L^{k_*})^{1/2}`), for the product topology. The lattice-unit clause is not restated.

**prop:term-remainder at the stop of the tuned trajectory, with its continuity sentence**
(QED3.tex 31a47c5 l.14961–14971, the sentence l.14971, its proof l.14996–14998: "The density is
jointly continuous by thm:term-density; division by the continuous positive twist determinant
proves the remainder's continuity"): at the stop level `j + 1 = k_*` there is ONE function
`r_*` of `(θ, A)`, continuous on `S`, with
`Y_*((L^{k_*})^{1/2}(A + c_θ)) = c⁻¹ R_θ (1 + r_*(θ, A))` and `‖r_*(θ, A)‖ ≤ e_*^{1/4-9ε}/2` on
`S`, where `R_θ` is the real ratio of the twisted coarse determinants at `θ + π𝟙` and `π𝟙`.
Proof: the pointwise remainder of
`exists_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop` is made one function by
`exists_continuousOn_eq_mul_one_add`; the density is continuous (`continuous_towerFineDensity`,
the continuity of l.14149–14150), the normaliser `θ ↦ c⁻¹ R_θ` is continuous
(`continuous_twistCoarseRatio_antiperiodic`) and has no zero (`c > 0` by
`det_chamberDiracC_one_div_det_seam_eq_ofReal`, `R_θ > 0` by `twistCoarseRatio_antiperiodic_pos`,
at `μ_k = L^{k_*} m̄_K ∈ (0, 1]`). -/
theorem exists_continuousOn_towerFineDensity_eq_mul_one_add_of_tunedFlowStop
    (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ,
    ∃ ē : ℝ, 0 < ē ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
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
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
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
      ∃ rem : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) → ℂ,
        ContinuousOn rem {x | x.2 ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P ∧ dirMean x.2 = 0} ∧
        ∀ x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ),
          x.2 ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P →
          dirMean x.2 = 0 →
          towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) bE (j + 1)
              (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
              (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
              (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).2
              (Real.exp (-depthLogCharge L vK K))
              (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
              (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).1
              (chamberSeamField
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
              (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
                (x.2 + fun l : LatticeLink (Fin 3 → ZMod
                    (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦
                  x.1 l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) =
            ((((chamberDiracC (n := 2) (ZMod.torusCast
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
                chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
                (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                  depthMass L mbar K) 1).det.re /
              (chamberDiracC (n := 2) (ZMod.torusCast
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)))
                chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
                (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                  depthMass L mbar K)
                (linkPhaseC (Real.exp (-depthLogCharge L vK K))
                  (chamberSeamField
                    (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ *
              ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
                  (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
                  ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
                  (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
                  (fun ν ↦ ((x.1 ν + Real.pi : ℝ) : ℂ))).det.re /
                (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
                  (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
                  ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
                  (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
                  (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) : ℝ) : ℂ) * (1 + rem x) ∧
          ‖rem x‖ ≤ 1 / 2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  obtain ⟨hL8, hL2400⟩ := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL1 : 1 < L := by omega
  have hL13 : 13 ≤ L := by omega
  refine (exists_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop L hL hα0 hα1 bE hbE hLfl
    κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m hm p ↦ ?_
  obtain ⟨ē, hē, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ := hm p
  refine ⟨ē, hē, 𝒮, h𝒮, M₀, cδ, hcδ, ?_⟩
  intro CP γP hCP hγP hLan CF γF hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop 𝔓 h𝔓 j hj P hP0 hPle K' _ cκ cfl wt _ hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ hcfl
    h8 h4b he18 hpol hwt
  have HP := H hCP hγP hLan hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop 𝔓 h𝔓 j hj P hP0 hPle K' cκ cfl wt hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ hcfl h8
    h4b he18 hpol hwt
  have hjK : j + 1 ≤ K := by
    rw [hj]
    exact (chamberFlowSide_data_of_stopDepth_lt hL13 hL (by linarith) hscale h31 hT hK).2.1
  have hpm : ∀ n s : ℕ, (L : ℝ) ^ n * depthMass L mbar (s + n) = depthMass L mbar s := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [pow_succ, ← add_assoc, mul_assoc, mul_comm (L : ℝ), depthMass_succ_mul (NeZero.pos L),
        ih]
  have hμe := hpm (j + 1) (K - (j + 1))
  rw [Nat.sub_add_cancel hjK] at hμe
  have hμ0 : 0 < (L : ℝ) ^ (j + 1) * depthMass L mbar K :=
    mul_pos (pow_pos (by exact_mod_cast NeZero.pos L) _) (depthMass_pos hL1 hmbar K)
  have hμ1 : (L : ℝ) ^ (j + 1) * depthMass L mbar K ≤ 1 :=
    hμe.trans_le (depthMass_le_one hL1 hmbar _)
  obtain ⟨hcpos, -⟩ := det_chamberDiracC_one_div_det_seam_eq_ofReal
    (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) (ρ := 1 / 2)
    (μ := depthMass L mbar K) (by norm_num) (depthMass_pos hL1 hmbar K)
    (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
  refine (exists_continuousOn_eq_mul_one_add (S := {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
      (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) |
      x.2 ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P ∧
        dirMean x.2 = 0}) ?_ ?_ ?_ fun x hx ↦ HP x.1 x.2 hx.1 hx.2).imp
    fun rem h ↦ ⟨h.1, fun x h1 h2 ↦ h.2 x (And.intro h1 h2)⟩
  · refine Continuous.continuousOn ?_
    have hYc := continuous_towerFineDensity chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) bE (j + 1)
      (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
      (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
      (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).2
      (Real.exp (-depthLogCharge L vK K))
      (1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
      (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).1
      (chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
    have hg : Continuous fun x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
        (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℝ) ↦
        x.2 + fun l : LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦
          x.1 l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
            ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)) :=
      continuous_snd.add (continuous_pi fun l ↦
        ((continuous_apply l.dir).comp continuous_fst).div_const _)
    exact hYc.comp' (hg.const_smul (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ)))
  · exact (Complex.continuous_ofReal.comp' (continuous_const.mul
      ((continuous_twistCoarseRatio_antiperiodic (ZMod.torusCast (L ^ (j + 1) *
        (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) hL1 (Nat.succ_pos j)
        (fun ν ↦ ZMod.torusCast_single _ ν) hμ0.le).comp' continuous_fst))).continuousOn
  · exact fun x _ ↦ Complex.ofReal_ne_zero.2 (mul_pos (inv_pos.2 hcpos)
      (twistCoarseRatio_antiperiodic_pos (ZMod.torusCast (L ^ (j + 1) *
        (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) hL1 (Nat.succ_pos j)
        (fun ν ↦ ZMod.torusCast_single _ ν) hμ0 hμ1 x.1)).ne'

end AbelianGauge
