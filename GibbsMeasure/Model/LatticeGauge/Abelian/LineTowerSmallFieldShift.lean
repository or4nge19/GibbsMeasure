/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerDensity

/-!
# The small-field event of the photon tower under a small shift of the curvature

The basis coordinates of the tower are pairings `⟪φ_c, F⟫` with orthonormal curvature fields
(`exists_orthonormal_towerBasisCoord_towerCoordOf_eq_inner`), and the terminal curvature on a
plaquette is a pairing `⟪g_p, F⟫` with `‖g_p‖ ≤ c_k` (`exists_apply_towerCoordOf_eq_inner`,
`norm_towerTerminalCurl_le`). A shift `F ↦ F + G` with `‖G‖ ≤ 1` therefore moves every basis
coordinate by at most one and every terminal curvature by at most `c_k`:

* `add_mem_towerGood_of_norm_le_one`: `F ∈ towerGood (q - 1) (t - c_k)` and `‖G‖ ≤ 1` give
  `F + G ∈ towerGood q t`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **A shift of norm at most one stays in the small-field event with thresholds one higher**:
if every basis coordinate of level `j` of `F` is at most `qⱼ - 1` in modulus, every terminal
curvature of `F` at most `t - c_k`, and `‖G‖ ≤ 1`, then `F + G ∈ towerGood q t`. -/
theorem add_mem_towerGood_of_norm_le_one {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (hL : Odd L) (k N : ℕ) [NeZero N]
    {q : Fin k → ℝ} {t : ℝ}
    {F G : EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N k)) ι)}
    (hF : F ∈ towerGood ι L b k N (fun j ↦ q j - 1) (t - towerCurlScale L ι k))
    (hG : ‖G‖ ≤ 1) : F + G ∈ towerGood ι L b k N q t := by
  obtain ⟨φ, hφ, -, hc⟩ := exists_orthonormal_towerBasisCoord_towerCoordOf_eq_inner b hL k N
  simp only [towerGood, towerBox, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc] at hF ⊢
  simp only [hc] at hF ⊢
  refine ⟨fun c ↦ ?_, fun p ↦ ?_⟩
  · have h2 : |⟪φ c, G⟫| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans (by rw [hφ.1 c, one_mul]; exact hG)
    obtain ⟨a1, a2⟩ := hF.1 c
    obtain ⟨b1, b2⟩ := abs_le.1 h2
    rw [inner_add_right]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨g, hg, hcg⟩ := exists_apply_towerCoordOf_eq_inner k N hL (towerTerminalCurl ι L k N p)
    have h1 := hF.2 p
    rw [← towerTerminalCurl_apply, hcg] at h1
    rw [← towerTerminalCurl_apply, hcg, inner_add_right]
    have h2 : |⟪g, G⟫| ≤ towerCurlScale L ι k :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg g) hG).trans
        (hg.trans (norm_towerTerminalCurl_le k N hL p)))
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_le.1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩

end LatticeGauge.Abelian
