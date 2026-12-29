/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLandauSourceTorus
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatNewAverageRemainder
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatCurlUnbounded
public import GibbsMeasure.Model.LatticeGauge.OneFormSliceFlat
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# CMP 99a Proposition 3 on the retained rows, its data premise derived from (1.42)

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 99 (1985) 75 (CMP 99a), (1.42), PDF p. 83 ("`R(U₀)D^{η*}_{U₀}A = 0`,
`Q_j(U₀, ηA) = B` on `Λ_j`, `|B| < 2dLα₁`"), and (1.56), PDF p. 86 ("hence `L^jηQ_jA = B₁`,
`B₁ = B − C_j(L^jηA)` on `Λ_j`, `|B₁| < 2dLα₁ + C₂α₂²`"). The data premise (R2) of the
Proposition 3 statement alongside (`exists_norm_le_card_mul_of_twistField_landau_torus`) is the
print's conclusion of (1.56). Here it is DERIVED from the nonlinear constraint of (1.42) at the
carrier's chart of the new average of CMP 98 (89)–(91) (`structureNewCoordC contourFamily 1` on
`retainedBonds`) and the remainder of that chart
(`exists_norm_structureNewCoordC_one_sub_towerBlockSumAverage_le`), through the identification of
the linear part of the chart with the line sums `𝒬` in the matrix entries of a vectorised field.

* `nsmul_towerBlockSumAverage_one_eq_sum`: at the trivial field, `L^{d(K-i)}` times the block-sum
  average of level `i` is the sum of the field over the lines of length `L^{K-i}` from the block
  of the corner of the row, as an identity of the algebra (the coordinate form is
  `map_towerBlockSumAverage_one`, (L4)).
* `levelLineSumMatrix_one_submatrix_mulVec_retainedLevelBond`: on a retained row, `𝒬 vec Y` is
  the entry of that matrix-valued line sum; with the first item, `m_c^{-d} 𝒬 vec Y` is the entry
  of the block-sum average `Q^B_j(1) Y`, the print's `L^jηQ_jA` (`m_c = L^{K-j}`).
* `exists_norm_le_card_mul_of_twistField_landau_torus_newAverage`: Proposition 3 with the four
  entries of (1.62) at `Ω₀ = T`, with (R1) and (R2) discharged; a REDUCTION to the curl bound of
  the field (named first in its docstring).
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

universe u

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. At
the average of CMP 109 (0.4), not at the average of CMP 98 at which CMP 99a Theorem 4 is stated.
**The block-sum average at the trivial field as an identity of the algebra** (CMP 98 (124)–(125) at
`U₀ = 1`, PDF p. 36: the linear part of the new average is the line sums; CMP 99 (3.15)). For the
contour family of CMP 109 (0.4), on the link `c` of level `i ≤ K`: `L^{d(K-i)} Q^B_i(1) Y c = ∑_{x ∈
B_{K-i}(towerCorner c)} ∑_{t < L^{K-i}} Y(x + t e_μ, μ)`, `μ` the direction of `c`. A THEOREM: every
real functional of the algebra sees the identity (`map_towerBlockSumAverage_one`), and the real
functionals separate points (`Module.forall_dual_apply_eq_zero_iff`). -/
theorem nsmul_towerBlockSumAverage_one_eq_sum {A : Type*} [CStarAlgebra A] {L N K : ℕ}
    [NeZero L] [NeZero N] {i : ℕ} (hi : i ≤ K) (Y : FineField ι A L N K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    (L ^ (Fintype.card ι * (K - i))) •
        (towerBlockSumAverage contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y c : A) =
      ∑ x ∈ univ.filter (fun x ↦ Multiscale.blockCorner L (K - i) x = towerCorner L N K i c.site),
        ∑ t ∈ range (L ^ (K - i)), (Y ⟨x + t • Pi.single c.dir 1, c.dir⟩ : A) := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ ↦ ?_
  have hL0 : ((L : ℝ) ^ (Fintype.card ι * (K - i))) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  rw [map_sub, map_nsmul, map_towerBlockSumAverage_one φ hi Y c, nsmul_eq_mul, Nat.cast_pow,
    mul_inv_cancel_left₀ hL0]
  simp only [Multiscale.blockLineSum, map_sum]
  exact sub_self _

/-- **The line sums of a vectorised field on a retained row** (CMP 98 (125), PDF p. 36; CMP 95
(1.11)). At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is
owed. For a field `Y` with values in `m × m` matrices and its vectorisation `A` on the bonds of
the torus (`A((x, ν), (a, a′)) = Y(x, ν)_{a a′}`), the row `retainedLevelBond hΩ j b` of the line
sums `𝒬 = levelLineSumMatrix univ o L K Ω 1` (the corner bond of the retained row `b` of level
`j`, at depth `K - j`) reads, at the colour `(a, a′)`, the entry `(a, a′)` of the sum of `Y` over
the lines of length `L^{K-j}` from the block of the corner of `b`. With
`nsmul_towerBlockSumAverage_one_eq_sum` this is `m_c^d` times the entry of `Q^B_j(1) Y` at `b`,
`m_c = L^{K-j}`: the carrier's normalisation `m_c^{-d} 𝒬` is the print's `L^jηQ_j`. A THEOREM. -/
theorem levelLineSumMatrix_one_submatrix_mulVec_retainedLevelBond {L : ℕ} [NeZero L]
    {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (o : List ι) {m : Type*} [Fintype m] [DecidableEq m]
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix m m ℂ)
    (A : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → ℂ)
    (hA : ∀ c, A c = Y ⟨c.1.1.1, c.1.1.2⟩ c.1.2.1 c.1.2.2)
    (j : Fin (K + 1)) (b : retainedBonds L N K Ω j) (i : m × m) :
    ((Multiscale.levelLineSumMatrix univ o L K Ω
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m)))).submatrix id
        (Subtype.val :
          Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → _) *ᵥ A)
        (retainedLevelBond hΩ j b, i) =
      (∑ x ∈ univ.filter (fun x ↦
          Multiscale.blockCorner L (K - (j : ℕ)) x = towerCorner L N K j b.1.site),
        ∑ t ∈ range (L ^ (K - (j : ℕ))), Y ⟨x + t • Pi.single b.1.dir 1, b.1.dir⟩) i.1 i.2 := by
  rw [Multiscale.submatrix_id_bondOn_univ_mulVec, Multiscale.levelLineSumMatrix_mulVec]
  simp only [retainedLevelBond, Multiscale.levelLineSum_one_eq_blockLineSum,
    Multiscale.blockLineSum, euclideanField, WithLp.ofLp_sum, Finset.sum_apply, hA,
    Matrix.sum_apply]

variable (ι) in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. At
the average of CMP 109 (0.4), not at the average of CMP 98 at which CMP 99a Theorem 4 is stated. At
the flat background (U₀ = 1). A REDUCTION, NOT counted as CMP 99a Proposition 3. Premise, named
first: the curl bound `‖curl Y(p)‖ ≤ b ℓ(p)⁻²`, not a printed hypothesis (discharged from (1.7) and
(1.41) in the statement of label RV137-a). The data premise is derived from the constraint of (1.42)
at the chart `structureNewCoordC contourFamily 1` through the remainder of that chart (label
RV137-c). Otherwise as label RV134-h: no Hölder entry; `D*D`, `Δ` read as `Δ₁`, `Δ₁ + 𝒟𝒟ᴴ`; `α₂′ =
L³ abs(m) b`; of (1.40) only (1.9); `Ω₀ = T`; base-point scales; matrix entries; `ρ`, `C₂` after the
matrix size. Witness of the hypotheses at every value of the constants:
`forall_exists_twistField_landau_torus_newAverage_premises`. **CMP 99a Proposition 3 with the four
entries of (1.62) at the torus-rooted tower, the data premise (R2) DERIVED from (1.42) at the chart
of the new average; a REDUCTION to the curl bound** (C.md:51–67, :145–221, the extract;
(1.40)–(1.42), PDF p. 83; (1.56), PDF p. 86). PREMISES THAT REMAIN, named first, each against the
printed hypotheses of Proposition 3 (PDF p. 83): from (1.40) (`U₀, U₁U₀ ∈ 𝔘_k({Ω_j}, α₀)`) the bound
`|D*∂U₁(l)| ≤ α₀ ℓ(l₋)⁻³` and the CURL BOUND `‖curl Y(p)‖ ≤ b ℓ(p)⁻²`, which is NOT a printed
hypothesis: it is the curl part of the norm of the chart, which the print does not ask (CMP 98
Proposition 4 asks the field alone; at `U₀ = 1` (1.40) bounds the plaquette variables of `U₁`, from
which the curl bound is not derived here); from (1.41) (`|A| < α₂(L^jη)⁻¹` on `Ω_j`) the bound
`‖Y(l)‖ ≤ b ℓ(l₋)⁻¹` with `b ≤ ρ`; from (1.42) the Landau rows `ℛ𝒟ᴴA = 0` and the nonlinear
constraint `Q_j(1, Y) = B` on the retained rows of every level (`structureNewCoordC contourFamily 1
(retainedBonds …) Y = B`) with `‖B‖ ≤ 2dLα₁`. (R1) is discharged by `retainedLevelBond_surjective`
(through the statement alongside) and (R2), `m_c^{-d} abs((𝒬A)(c, i)) ≤ 2dLα₁ + C₂α₂′²`, is DERIVED:
`𝒬 vec Y` on a retained row is `m_c^d` times the entry of `Q^B_j(1) Y`
(`levelLineSumMatrix_one_submatrix_mulVec_retainedLevelBond`,
`nsmul_towerBlockSumAverage_one_eq_sum`), an entry is at most the operator norm, and `‖Q^B_j(1) Y‖ ≤
‖B‖ + C₂ ‖Y‖²` in the layered curl-aware norm
(`exists_norm_structureNewCoordC_one_sub_towerBlockSumAverage_le`, (1.56) at the chart of the new
average). WEAKER THAN THE PRINT, said first: no Hölder entry of (1.62); `D*D` and `Δ` read as `Δ₁`
and `Δ₁ + 𝒟𝒟ᴴ`; `α₂′ = L³ abs(m) α₂`; of (1.40) only the two bounds above; `Ω₀ = T`; a bond at the
scale of its base point; the volume condition `2 (R + 1) ≤ L N` of the chart; `ρ` and `C₂` depend on
the matrix size; the chart is the carrier's new average built on CMP 109 (0.4) with the mean over
`contourFamily`. There are `B ≥ 0` and `ϱ₀`, depending on `d` and `L ≥ 2` only and bound before the
matrix size, and for every matrix size `m` there are `ρ > 0` and `C₂ ≥ 0` (of `d`, `L` and `m`),
bound before the separation, the volume, the depth, the domains, the order, the field and the
constants, such that under the premises above, the smallness conditions and (1.61) at `C₂`: `abs(A)
≤ 5dLB(α₀ + α₁) ℓ^{-1}`, `abs(∇A) ≤ 5dLB(α₀ + α₁) ℓ^{-2}` and `abs(Δ₁A), abs((Δ₁ + 𝒟𝒟ᴴ)A) ≤ 5dLB(α₀
+ α₁) ℓ^{-3}` entry by entry. Witness of the hypotheses (by hand): `Y = 0`, `A = 0`, `B = 0`, all
constants `0`. -/
theorem exists_norm_le_card_mul_of_twistField_landau_torus_newAverage [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) :
    ∃ B ϱ₀ : ℝ, 0 ≤ B ∧ ∀ (m : Type u) [Fintype m] [DecidableEq m], ∃ ρ > 0, ∃ C₂ ≥ 0,
    ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → Ω 0 = univ →
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint (Matrix m m ℂ))
        (A : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → ℂ)
        (α₀ α₁ b : ℝ)
        (Bd : (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix m m ℂ),
        (∀ c, A c = (Y ⟨c.1.1.1, c.1.1.2⟩ : Matrix m m ℂ) c.1.2.1 c.1.2.2) →
        0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ b → b ≤ ρ →
        72 * (Fintype.card ι : ℝ) * B * ((L : ℝ) ^ 3 * Fintype.card m * b) ≤ 1 →
        50 * (Fintype.card ι : ℝ) * ((L : ℝ) ^ 3 * Fintype.card m * b) ≤ 1 →
        20 * (Fintype.card ι : ℝ) * α₀ * ((L : ℝ) ^ 3 * Fintype.card m * b) +
          2 * (1 + C₂) * ((L : ℝ) ^ 3 * Fintype.card m * b) ^ 2 ≤ α₀ + α₁ →
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1
            (twistField 1 Y) l‖ ≤ α₀ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹) →
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          ‖(Y l : Matrix m m ℂ)‖ ≤ b * (Multiscale.layerScale L K Ω l.site)⁻¹) →
        (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y l : Matrix m m ℂ)) p‖ ≤
          b * (Multiscale.layerScale L K Ω p.site)⁻¹ ^ 2) →
        Multiscale.flatLandauCodiff (m × m) o L K Ω *ᵥ A = 0 →
        structureNewCoordC contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix m m ℂ))
          (retainedBonds L N K Ω) (fun l ↦ (Y l : Matrix m m ℂ)) = Bd →
        (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
          ‖Bd j c‖ ≤ 2 * (Fintype.card ι : ℝ) * L * α₁) →
        (∀ x ν i, ‖A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (5 * (Fintype.card ι : ℝ) * L * B * (α₀ + α₁)) * (Multiscale.layerScale L K Ω x)⁻¹) ∧
        (∀ x ν μ i, ‖A ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
          A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
            (5 * (Fintype.card ι : ℝ) * L * B * (α₀ + α₁)) *
              (Multiscale.layerScale L K Ω x ^ 2)⁻¹) ∧
        (∀ x ν i, ‖(((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) (1 : LatticeLink
              (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m))))ᴴ *
            Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1)).submatrix
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → _)
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → _)) *ᵥ
              A) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (5 * (Fintype.card ι : ℝ) * L * B * (α₀ + α₁)) *
            (Multiscale.layerScale L K Ω x ^ 3)⁻¹) ∧
        (∀ x ν i, ‖((((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) (1 : LatticeLink
              (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m))))ᴴ *
            Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1))).submatrix
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → _)
              Subtype.val +
            (Multiscale.torusDiffMatrix (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m)))).submatrix
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → _)
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × (m × m) //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            ((Multiscale.torusDiffMatrix (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m)))).submatrix
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → _)
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × (m × m) //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ) *ᵥ
            A) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (5 * (Fintype.card ι : ℝ) * L * B * (α₀ + α₁)) *
            (Multiscale.layerScale L K Ω x ^ 3)⁻¹) := by
  obtain ⟨B, ϱ₀, hB, H⟩ := exists_norm_le_card_mul_of_twistField_landau_torus ι hL
  refine ⟨B, max ϱ₀ (((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L), hB,
    fun m _ _ ↦ ?_⟩
  obtain ⟨ρ, hρ, C, hC, HC⟩ :=
    exists_norm_structureNewCoordC_one_sub_towerBlockSumAverage_le (ι := ι) (Matrix m m ℂ) L hL
  refine ⟨ρ, hρ, C, hC, fun ϱ hϱ N K Mc _ Ω hΩ h0 hN o ho ho' Y A α₀ α₁ b Bd hA hα₀ hα₁ hb hbρ
    hs₁ hs₂ h161 hdiv hY hcurl hlan hQ hBd ↦ ?_⟩
  have hZ : ‖ScaledSup.ofFun (layerCurlScaling (Matrix m m ℂ) L K N Ω)
      (fun l ↦ (Y l : Matrix m m ℂ))‖ ≤ b :=
    (CurlNorm.norm_le_iff hb).2 ⟨fun l ↦ by simpa only [ScaledSup.toFun_ofFun] using hY l,
      fun p ↦ by simpa only [ScaledSup.toFun_ofFun] using hcurl p⟩
  have H2 := (HC contourFamily isContourChoice_contourFamily N K Mc ϱ Ω hΩ hN
    ((le_max_right _ _).trans hϱ) _ (hZ.trans hbρ)).2 Bd hQ
  refine H ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ h0 o ho ho' m Y A α₀ α₁ b C hA hα₀ hα₁ hb
    hC hs₁ hs₂ h161 hdiv hY hlan fun s i ↦ ?_
  have hrow := H2 s.1 s.2
  have hz0 : towerBlockSumAverage contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix m m ℂ)) (s.1 : ℕ)
      (fun _ ↦ 0) = 0 := map_zero _
  simp only [ScaledSup.toFun_ofFun, selfAdjoint.realPart_coe, selfAdjoint.imaginaryPart_coe, hz0,
    Pi.zero_apply, ZeroMemClass.coe_zero, smul_zero, add_zero] at hrow
  have hm1 : (1 : ℝ) ≤ (L : ℝ) ^ 3 * Fintype.card m := by
    have h1 : (1 : ℝ) ≤ (L : ℝ) ^ 3 :=
      one_le_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L))
    have h2 : (1 : ℝ) ≤ Fintype.card m := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨i.1⟩
    nlinarith
  have hQB : ‖(towerBlockSumAverage contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix m m ℂ)) s.1 Y s.2.1 :
        Matrix m m ℂ)‖ ≤
      2 * (Fintype.card ι : ℝ) * L * α₁ + C * ((L : ℝ) ^ 3 * Fintype.card m * b) ^ 2 :=
    hrow.trans (add_le_add (hBd _ _) (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) hZ 2).trans
        (pow_le_pow_left₀ hb (le_mul_of_one_le_left hb hm1) 2)) hC))
  have hS := levelLineSumMatrix_one_submatrix_mulVec_retainedLevelBond hΩ o
    (fun l ↦ (Y l : Matrix m m ℂ)) A hA s.1 s.2 i
  have hn := nsmul_towerBlockSumAverage_one_eq_sum (A := Matrix m m ℂ) s.1.is_le Y s.2.1
  have hc : (0 : ℝ) < ((L : ℝ) ^ (K - (s.1 : ℕ))) ^ Fintype.card ι :=
    pow_pos (pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))) _) _
  have hcast : ((L ^ (Fintype.card ι * (K - (s.1 : ℕ))) : ℕ) : ℝ) =
      ((L : ℝ) ^ (K - (s.1 : ℕ))) ^ Fintype.card ι := by
    rw [Nat.cast_pow, ← pow_mul, mul_comm]
  rw [hS]
  refine le_trans (mul_le_mul_of_nonneg_left ((Matrix.norm_apply_le_l2_opNorm _ i.1 i.2).trans
    ((congrArg norm hn.symm).trans_le norm_nsmul_le)) (inv_nonneg.2 hc.le)) ?_
  rw [hcast, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  exact hQB

end LatticeGauge
