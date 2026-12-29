/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRemainder

/-!
# The quadratic remainder of the composite ROOT average (0.4), on the whole torus of the tower

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The quadratic remainder of the composite ROOT average (0.4) at the flat background, on the whole
torus of the tower. NOT CMP 99a (1.56): (1.56) is CMP 98 Proposition 4 for the new average `(1/i)
log Ū̿₁ʲ` (PDF p. 38), whose linear part at `U₀ = 1` is the line sums. The occasion:
T. Bałaban, CMP 99 (1985) 75 (CMP 99a), the extract `10.1007@BF01466594/sections`, C.md:167 ("The
configuration `A` satisfies (1.42) also. Proposition 4 from [3] implies that"), C.md:171 ((1.56),
"`Q_j(U₀, ηA) = L^jηQ_jA + C_j(L^jηA)`, `|C_j(L^jηA)| ≤ C₂|L^jηA|² < C₂α₂²`") and C.md:173 ("hence
`L^jηQ_jA = B₁`, `B₁ = B − C_j(L^jηA)` on `Λ_j`, `|B₁| < 2dLα₁ + C₂α₂²`"); PDF p. 86.

* `exists_norm_iterCoarseLogC_sub_iterLinearAverageC_le`: the `k`-step average at `U₀ = 1`
  (`iterCoarseLogC`, the composite ROOT average) is its linear part `Q^k` (`iterLinearAverageC`,
  `fderiv_iterCoarseLogC_zero_apply`) plus a remainder bounded by `C ‖W‖²`, and if it equals `B`
  then `‖Q^k W‖ ≤ ‖B‖ + C ‖W‖²`, with `r`, `C` of `d`, `L` and the algebra only, uniformly in the
  depth and the volume.

NOT CMP 99a (1.56), and not weaker than it: another operation. Said first: the norms are the
curl-aware norms of `exists_iterCoarseLogC_curlBall` (the fine field and its curls; the print bounds
`C_j` by `|L^jηA|` alone); the whole torus of the tower (`Ω_j = T` for every `j ≤ k`, one level, no
layered domains); the linear part is the carrier's contour average `Q^k`, which is not the flat
chain's line sums `𝒬` of the levels (`map_linearAverageC_eq_torusLineAverage_sub_gradient`: they
differ by a gradient). It feeds no statement of the chain.
-/

@[expose] public section

open Complex Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A L) in
/-- **The quadratic remainder of the composite ROOT average (0.4) at the flat background, on the
whole torus of the tower. NOT CMP 99a (1.56): (1.56) is CMP 98 Proposition 4 for the new average
`(1/i) log Ū̿₁ʲ` (PDF p. 38), whose linear part at `U₀ = 1` is the line sums** (the occasion: CMP
99a C.md:167–173, PDF p. 86). At the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed. LABEL RV134-e (verbatim): "At the flat background (U₀ = 1). A
THEOREM about the composite ROOT average (0.4), certified on its statement and binders (the proof
was not read): `iterCoarseLogC`, the `k`-fold composite of `-i log` of the double-contour average,
is its derivative at `0` (`iterLinearAverageC`, the composite of the linearised root averages, each
the line sums minus a coarse gradient) plus a remainder of norm at most `C ‖W‖²` in the curl-aware
norms (the fine field and its curls at the spacing `η`, the coarse field at `L^k η`), for `‖W‖ ≤ r`,
with `r` and `C` bound after the dimension type, the algebra and `L` only and before the volume, the
depth and the spacing; and if the composite equals `B`, the linear part is at most `‖B‖ + C ‖W‖²`.
NOT CMP 99a (1.56) and not counted as it: (1.56) is CMP 98 Proposition 4 for the new average (PDF p.
38). Its one-step printed counterpart is CMP 98 (118) for the relative root average (extract
D.md:69; not read at the PDF); no printed composite statement for the root average was found on the
pages read. It feeds no statement of the chain. Witness of the hypotheses: `W = 0`, `B = 0` only."
The norms: the fine field and its curls at the spacing `η`, the coarse field and its curls at `σ =
L^k η` (`torusCurlScaling`); the whole torus of the tower at one level; the linear part is the
composite of the linearised root averages `Q^k` (`iterLinearAverageC`), not the flat chain's line
sums. There are `r > 0` and `C ≥ 0`, depending on `d`, `L ≥ 2` and the algebra only and bound before
the volume `N`, the depth `k` and the scale `η`, such that for `L^k η ≤ 1` and every fine field `W`
with `‖W‖_η ≤ r`: `iterCoarseLogC k W = Q^k W + R_k(W)` with `‖R_k(W)‖_σ ≤ C ‖W‖_η²`; and if
`iterCoarseLogC k W = B` then `‖Q^k W‖_σ ≤ ‖B‖_σ + C ‖W‖_η²`. A THEOREM:
`exists_iterCoarseLogC_curlBall` at the background `0`, `iterCoarseLogC_zero_apply`,
`fderiv_iterCoarseLogC_zero_apply`. Witness of the hypotheses: `W = 0`, `B = 0`. -/
theorem exists_norm_iterCoarseLogC_sub_iterLinearAverageC_le (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N] (k : ℕ) (η : ℝ) (hη : 0 < η),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ k * η ≤ 1 →
      ∀ W : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N k) η hη), ‖W‖ ≤ r →
      ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η)
          (mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k) hη))
        (iterCoarseLogC A L N k (ScaledSup.toFun W) -
          iterLinearAverageC A L N k (ScaledSup.toFun W))‖ ≤ C * ‖W‖ ^ 2 ∧
      ∀ B : LatticeLink (ι → ZMod N) ι → A, iterCoarseLogC A L N k (ScaledSup.toFun W) = B →
        ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η)
            (mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k) hη))
          (iterLinearAverageC A L N k (ScaledSup.toFun W))‖ ≤
        ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η)
            (mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k) hη)) B‖ + C * ‖W‖ ^ 2 := by
  obtain ⟨r, hr, C, hC, H⟩ := exists_iterCoarseLogC_curlBall (ι := ι) A L hL
  refine ⟨r, hr, C, hC, fun N _ k η hη hN hσ W hW ↦ ?_⟩
  have h0 : ‖(0 : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N k) η hη))‖ ≤ r := by
    rw [norm_zero]
    exact hr.le
  have h := (H N k η hη hN hσ 0 W h0 hW).2.2
  have e : iterCoarseLogC A L N k
      (ScaledSup.toFun (0 : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N k) η hη)) +
        ScaledSup.toFun W) -
      iterCoarseLogC A L N k
        (ScaledSup.toFun (0 : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N k) η hη))) -
      fderiv ℂ (iterCoarseLogC A L N k)
        (ScaledSup.toFun (0 : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N k) η hη)))
        (ScaledSup.toFun W) =
      iterCoarseLogC A L N k (ScaledSup.toFun W) -
        iterLinearAverageC A L N k (ScaledSup.toFun W) := by
    have h0f : ScaledSup.toFun
        (0 : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N k) η hη)) =
        (0 : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) := rfl
    rw [h0f, zero_add, iterCoarseLogC_zero_apply, sub_zero, fderiv_iterCoarseLogC_zero_apply]
  rw [e] at h
  refine ⟨h, fun B hB ↦ ?_⟩
  have hq : iterLinearAverageC A L N k (ScaledSup.toFun W) =
      B - (iterCoarseLogC A L N k (ScaledSup.toFun W) -
        iterLinearAverageC A L N k (ScaledSup.toFun W)) := by
    rw [← hB]
    exact (sub_sub_cancel _ _).symm
  refine (congrArg (fun a ↦ ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η)
      (mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k) hη)) a‖) hq).trans_le ?_
  exact (norm_sub_le _ _).trans (add_le_add le_rfl h)

end LatticeGauge
