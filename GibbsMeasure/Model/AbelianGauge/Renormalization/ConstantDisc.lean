/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ConstantConnection
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionDisc

/-!
# Complex discs about constant torus connections

The constant-connection inverse bound supplies the reference estimate for the actual nested
contour reconstruction. In dimensions two and three, with mass in `[0, 1]`, penalty in a fixed
positive interval, a link direction bounded by `ε / L^k` gives radius `1 / (292 ε K)`,
mean-field row bound `3 b K`, and a volume-linear bound for the
coarse quadratic difference. The constant `K ≥ 1` precedes the mesh, volume, and real holonomy.
A common scaling of weights, mass, and penalty normalizes the hopping rows; the mean field
is unchanged and the scaling of the coarse matrix cancels the penalty factor in its estimate.
The block graph is the existing cube-wall graph; its degree is at most twice the dimension.
-/

@[expose] public section

noncomputable section

open Matrix Finset Metric ChamberDirac LatticeGauge ExteriorAlgebra
open scoped NNReal

namespace AffineSignedPerm

/-- A chamber bond stays in its torus block or crosses a wall of the coarse cube graph. -/
theorem torusBlockIndex_chamberNeighbor_eq_or_adj {n L J : ℕ} [NeZero L] [NeZero J]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L * J))}
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1)
    (x : (Fin (n + 1) → ZMod (L * J)) × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    torusBlockIndex L J (chamberNeighbor p x i).1 = torusBlockIndex L J x.1 ∨
      (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod J)).Adj
        (torusBlockIndex L J x.1) (torusBlockIndex L J (chamberNeighbor p x i).1) := by
  by_cases hi : i = Fin.last (n + 1)
  · subst i
    by_cases he : (chamberNeighbor p x (Fin.last (n + 1))).1 = x.1
    · exact Or.inl (congrArg (torusBlockIndex L J) he)
    have hstep : (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod (L * J))).Adj
        x.1 (chamberNeighbor p x (Fin.last (n + 1))).1 := by
      refine SimpleGraph.cubeWallGraph_adj_iff.mpr ⟨Ne.symm he, x.2.right 0, ?_⟩
      rw [chamberNeighbor_last_fst, hp]
      rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with h | h
      · simp [h]
      · right
        simp [h]
    exact (EuclideanSpace.torusCoarse_eq_or_adj hstep).imp Eq.symm id
  · exact Or.inl (congrArg (torusBlockIndex L J) (chamberNeighbor_fst_of_ne p x hi))


/-- The reconstruction about any real constant connection has a mesh- and volume-independent
complex disc. The hopping rows are normalized by a common positive scaling of weights, mass,
and penalty, which leaves the mean field unchanged. No hopping or reference-bound premise
is needed. -/
theorem exists_meanFieldC_constant_contour_disc_bounds
    {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hn : 1 ≤ n) (hn' : n + 1 ≤ 3) (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {bl : ℝ} (hbl : 0 < bl) :
    ∃ K ≥ 1, ∀ (L : ℕ) [NeZero L], Odd L →
      ∀ (k J : ℕ) [NeZero J] [LinearOrder ((Fin (n + 1) → ZMod J) × s)]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (θ : Fin (n + 1) → ℝ) (μ b : ℝ), 0 ≤ μ → μ ≤ 1 → bl ≤ b → b ≤ 1 →
      ∀ ε : ℝ, 0 < ε →
      ∀ A : LatticeLink (Fin (n + 1) → ZMod (L ^ k * J)) (Fin (n + 1)) → ℝ,
      (∀ l, ‖A l‖ ≤ ε / (L : ℝ) ^ k) →
      ∀ a : ℝ, 0 ≤ a → ∀ t : ℂ, t ∈ ball (0 : ℂ) (292 * ε * K)⁻¹ →
      let β := torusBlockIndex (L ^ k) J (ι := Fin (n + 1))
      let η : ℝ := (L ^ k : ℕ)⁻¹
      let z := fun l ↦ (constantLink (fun ν ↦ θ ν / (L ^ k : ℕ)) l : ℂ)
      let c := fun l ↦ Complex.I *
        (A ⟨(CubicalCell.linkEquiv.symm l).1, (CubicalCell.linkEquiv.symm l).2⟩ : ℂ)
      let ψ := fun x ↦ Circle.toUnits (Circle.exp
        (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
          (fun l ↦ θ l.dir / (L ^ k : ℕ))))
      let U := fun u x ↦ Units.mk0 (Complex.exp (u * (Complex.I *
        (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ)) A : ℂ))))
          (Complex.exp_ne_zero _)
      let D := fun u ↦ (b : ℂ) •
        (1 : Matrix ((Fin (n + 1) → ZMod J) × s) ((Fin (n + 1) → ZMod J) × s) ℂ) -
        (b : ℂ) • (blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (L ^ k * J)) × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ (ψ * U u) v.1) *
            meanFieldC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (u * c l)) (ψ * U u))
      IsUnit (blockedOperatorC p γ w ρ β η b μ
        (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U t)).det ∧
      (∀ i, ∑ j, ‖meanFieldC p γ w ρ β η b μ
        (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U t) i j‖ ≤ 3 * b * K) ∧
      weightedCoeffNorm
        (Pi.basisFun ℂ (((Fin (n + 1) → ZMod J) × s) ×ₗ Fin 2)) (fun _ ↦ a)
        (gaussianForm (D t - D 0)) ≤
          584 * Fintype.card ((Fin (n + 1) → ZMod J) × s) * a ^ 2 *
            (b + 9 / 2 * b ^ 2 * K) * ε * K * ‖t‖ := by
  classical
  let C := (Fintype.card s : ℝ) * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let σ := (1 + C)⁻¹
  have hσ : 0 < σ := inv_pos.mpr (by positivity)
  have hσ1 : σ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hσC : σ * C ≤ 1 := by
    have he : σ * (1 + C) = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith
  let w' := σ • w
  have hw' (r) : ∑ i, w' i • bondDirection r i = 0 := by
    simp only [w', Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hw, smul_zero]
  have hw0' (i) : 0 < w' i := mul_pos hσ (hw0 i)
  have hhop (r : SignedPerm (Fin (n + 1))) (α : s) :
      ∑ α', ‖bondHopping γ w' ρ r (Fin.last (n + 1)) α α'‖ ≤ 4 := by
    have hrow : ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ C := by
      calc
        _ ≤ ∑ _α' : s, |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) :=
          sum_le_sum fun α' _ ↦ (norm_apply_le_l2_opNorm _ α α').trans
            (l2_opNorm_bondHopping_le hγ hγγ w ρ r (Fin.last (n + 1)))
        _ = C := by simp [C]
    simp only [w', bondHopping_smul_weights, Matrix.smul_apply, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg hσ.le, ← mul_sum]
    exact (mul_le_mul_of_nonneg_left hrow hσ.le).trans (hσC.trans (by norm_num))
  obtain ⟨α, hα, K, hK, hbound⟩ :=
    exists_isUnit_blockedOperator_constant_and_blockMajorantNorm_inv_le
      (bu := 1) hn hγ hγγ hw' hρ hw0' (mul_pos hσ hbl)
  refine ⟨K, hK, ?_⟩
  intro L _ hL k J _ _ p hp θ μ b hμ hμ1 hb hb1 ε hε A hA a ha t ht β η z c ψ U D
  have hη : 0 < η := by
    apply inv_pos.mpr
    exact_mod_cast pow_pos hL.pos k
  let μ' := σ * μ
  let b' := σ * b
  have hb0' : 0 < b' := mul_pos hσ (hbl.trans_le hb)
  have hb1' : b' ≤ 1 := (mul_le_mul hσ1 hb1 (hbl.trans_le hb).le zero_le_one).trans_eq
    (one_mul 1)
  have href := hbound L k J p hp θ μ' b' (mul_nonneg hσ.le hμ)
    ((mul_le_mul hσ1 hμ1 hμ zero_le_one).trans_eq (one_mul 1))
    (mul_le_mul_of_nonneg_left hb hσ.le) hb1'
  have hF : IsUnit (blockedOperatorC p γ w' ρ β η b' μ' z ψ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp href.1
  rw [blockedOperatorC_eq_smul_terminalFineMaps p γ w' ρ β η b' μ' z ψ hw' hη.ne',
    det_smul] at hF
  have hF' := isUnit_of_mul_isUnit_right hF
  let S := terminalPropagatorMaps
    (chamberDiracC p γ w' ρ (ρ / 2 * ∑ i, w' i + η * μ') z)
    (blockAverageUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod (L ^ k * J)) × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ ψ v.1))
    (blockLiftUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod (L ^ k * J)) × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ ψ v.1)) (η * b')
  let 𝒮 := blockMajorantNorm (fun _ _ ↦ 1)
    (fun v : ((Fin (n + 1) → ZMod (L ^ k * J)) × SignedPerm (Fin (n + 1))) × s ↦
      β v.1.1) (fun v ↦ β v.1.1) S
  have hSK : η * 𝒮 ≤ K := by
    rw [← blockMajorantNorm_inv_blockedOperatorC p γ w' ρ β η b' μ' z ψ hw' hη]
    refine le_trans ?_ href.2
    apply NNReal.coe_le_coe.mpr
    apply max_le_max
    · exact weightedRowNorm_mono (fun x y ↦ one_le_expWeight hα.le (Abelian.torusDist_nonneg' x y))
        (fun _ _ ↦ le_rfl)
    · exact weightedColNorm_mono (fun x y ↦ one_le_expWeight hα.le (Abelian.torusDist_nonneg' x y))
        (fun _ _ ↦ le_rfl)
  let G := SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod J)
  have hdeg (y) : #{y' | G.Adj y y'} ≤ 6 := by
    rw [← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree]
    exact (SimpleGraph.degree_addCayley_range_single_le y).trans (by simp; omega)
  have hdeg' (y') : #{y | G.Adj y y'} ≤ 6 := by
    simpa only [G.adj_comm] using hdeg y'
  have hdisc := meanFieldC_contour_disc_bounds_of_reference_bound (U := U) p γ w' ρ μ' β
    (fun x ↦ torusBlockIndex_chamberNeighbor_eq_or_adj hp x (Fin.last (n + 1)))
    hdeg hdeg' (fun _ _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp)
    hw' (by norm_num) hb0'.le hb1' hhop ψ
    (fun x ↦ by simp [z, bondPhaseC_coe]) (fun x ↦ by simp [ψ])
    hF' (le_rfl : blockMajorantNorm _ _ _ S ≤ 𝒮) hL k (by simp [η])
    (fun x ν ↦ ((x ν).val : ℤ)) hn' A hA (fun _ _ ↦ rfl) le_rfl hε hK hSK ha ht
  dsimp only at hdisc
  simp only [w', b', μ', blockedOperatorC_smul_weights_mass_penalty,
    meanFieldC_smul_weights_mass_penalty _ _ _ _ _ _ _ _ _ _ σ hσ.ne',
    det_smul] at hdisc
  have hcoarse (u : ℂ) :
      (↑(σ * b) : ℂ) •
        (1 : Matrix ((Fin (n + 1) → ZMod J) × s) ((Fin (n + 1) → ZMod J) × s) ℂ) -
      (↑(σ * b) : ℂ) •
        (blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (L ^ k * J)) × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ (ψ * U u) v.1) *
          meanFieldC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (u * c l)) (ψ * U u)) =
        (σ : ℂ) • D u := by
    simp only [D, Complex.ofReal_mul, mul_smul, smul_sub]
  rw [hcoarse t, hcoarse 0, ← smul_sub, gaussianForm_smul, weightedCoeffNorm_smul,
    Complex.norm_real, Real.norm_of_nonneg hσ.le] at hdisc
  refine ⟨isUnit_of_mul_isUnit_right hdisc.1, fun i ↦ (hdisc.2.1 i).trans ?_, ?_⟩
  · gcongr
    exact mul_le_of_le_one_left (hbl.trans_le hb).le hσ1
  · have hquad := hdisc.2.2
    have hb0 : 0 ≤ b := (hbl.trans_le hb).le
    have hK0 : 0 ≤ K := zero_le_one.trans hK
    have hbound' : b' + 9 / 2 * b' ^ 2 * K ≤ σ * (b + 9 / 2 * b ^ 2 * K) := by
      dsimp [b']
      have hs : σ ^ 2 ≤ σ := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 9 / 2 * b ^ 2 * K)]
    have hquad' : σ * weightedCoeffNorm
        (Pi.basisFun ℂ (((Fin (n + 1) → ZMod J) × s) ×ₗ Fin 2)) (fun _ ↦ a)
        (gaussianForm (D t - D 0)) ≤
        σ * (584 * Fintype.card ((Fin (n + 1) → ZMod J) × s) * a ^ 2 *
          (b + 9 / 2 * b ^ 2 * K) * ε * K * ‖t‖) := by
      calc
        _ ≤ 584 * Fintype.card ((Fin (n + 1) → ZMod J) × s) * a ^ 2 *
            (b' + 9 / 2 * b' ^ 2 * K) * ε * K * ‖t‖ := hquad
        _ ≤ 584 * Fintype.card ((Fin (n + 1) → ZMod J) × s) * a ^ 2 *
            (σ * (b + 9 / 2 * b ^ 2 * K)) * ε * K * ‖t‖ := by gcongr
        _ = _ := by ring
    exact (mul_le_mul_iff_right₀ hσ).mp hquad'

end AffineSignedPerm
