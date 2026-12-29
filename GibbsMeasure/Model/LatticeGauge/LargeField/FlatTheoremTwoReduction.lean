/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLandauSourcePlaquette

/-!
# CMP 99a Theorem 2 at the flat background: its conclusions reduced to the linear bound (1.67)

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

At the flat background (U₀ = 1). A REDUCTION, NOT CMP 99a Theorem 2 nor Theorem 4. Premise, named
first: the linear bound (1.67) (PDF p. 88), for an arbitrary `B′₁ ≥ 0` (the print: `B′₁ = C′₁ 5
B₀`). It is the print's step 'Proposition 3 implies that it is enough to prove (1.37), (1.38) and
(1.67)' (PDF p. 88), with (1.61) discharged by (1.63)–(1.64) (PDF p. 87); `c₁` is bound after the
matrix size and `B′₁`. No gauge transformation, no (1.29), no `U′`, no (1.35). Everything of label
RV137-a applies.

T. Bałaban, CMP 99 (1985) 75 (CMP 99a), Theorem 2 (PDF p. 83: "There exist constants `B₁`,
`B₂(β₀)`, `c₁` such that for arbitrary `U₀`, `U′U₀` satisfying (1.33)–(1.35) with `α₀ + α₁ ≦ c₁`
there exists exactly one gauge transformation `u` satisfying (1.29) and such that the conditions
(1.36)–(1.39) hold for the configuration `U₁ = U′^{u⁻¹}`"), applied in CMP 102b §F (PDF p. 301) to
the pair `U′_k, 1`. The print's first step (PDF p. 88, the line of (1.67) read in the extract
C.md:253–257): "Proposition 3 implies that it is enough to prove (1.37), (1.38) and
`|A| < B′₁(α₀ + α₁)(L^jη)^{−1}` on `Ω_j`, `B′₁ = C′₁5B₀` (1.67)", with (1.61) discharged by the
smallness of `α₀ + α₁` ((1.63)–(1.64)).

* `exists_pos_smallness_of_linear_bound`: the real arithmetic of (1.63)–(1.64).
* `exists_norm_le_card_mul_of_twistField_landau_torus_newAverage_linearBound`: the conclusions of
  the retained Proposition 3 on the printed hypotheses from (1.37), (1.38) and (1.67); a REDUCTION
  of the regularity half of Theorem 2 to (1.67) (named first in its docstring).
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

universe u

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The smallness bookkeeping of (1.63)–(1.64)** (real arithmetic; CMP 99a PDF p. 87). For
`d, X, B′₁, C₂ ≥ 0` and `c₀ > 0` there is `c₁ > 0` such that for `0 ≤ α₀, α₁` with
`α₀ + α₁ ≤ c₁` the number `α₂ = B′₁ (α₀ + α₁)` satisfies `α₀ ≤ c₀`, `0 ≤ α₂ ≤ c₀` and (1.61) at
`X α₂`: `20 d α₀ (X α₂) + 2 (1 + C₂) (X α₂)² ≤ α₀ + α₁`. A THEOREM
(`c₁ = min c₀ (min (c₀ / (B′₁ + 1)) (K + 1)⁻¹)`, `K = 20 d X B′₁ + 2 (1 + C₂) X² B′₁²`). -/
theorem exists_pos_smallness_of_linear_bound {d X B₁' C₂ c₀ : ℝ} (hd : 0 ≤ d) (hX : 0 ≤ X)
    (hB₁' : 0 ≤ B₁') (hC₂ : 0 ≤ C₂) (hc₀ : 0 < c₀) :
    ∃ c₁ > 0, ∀ α₀ α₁ : ℝ, 0 ≤ α₀ → 0 ≤ α₁ → α₀ + α₁ ≤ c₁ →
      α₀ ≤ c₀ ∧ 0 ≤ B₁' * (α₀ + α₁) ∧ B₁' * (α₀ + α₁) ≤ c₀ ∧
      20 * d * α₀ * (X * (B₁' * (α₀ + α₁))) + 2 * (1 + C₂) * (X * (B₁' * (α₀ + α₁))) ^ 2 ≤
        α₀ + α₁ := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 20 * d * X * B₁' + 2 * (1 + C₂) * X ^ 2 * B₁' ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hK1 : 0 < K + 1 := by linarith only [hK0]
  have hB1 : 0 < B₁' + 1 := by linarith only [hB₁']
  refine ⟨min c₀ (min (c₀ * (B₁' + 1)⁻¹) (K + 1)⁻¹),
    lt_min hc₀ (lt_min (mul_pos hc₀ (inv_pos.2 hB1)) (inv_pos.2 hK1)),
    fun α₀ α₁ hα₀ hα₁ hs ↦ ?_⟩
  have hs1 : α₀ + α₁ ≤ c₀ := hs.trans (min_le_left _ _)
  have hs2 : α₀ + α₁ ≤ c₀ * (B₁' + 1)⁻¹ :=
    hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs3 : α₀ + α₁ ≤ (K + 1)⁻¹ := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hS0 : 0 ≤ α₀ + α₁ := add_nonneg hα₀ hα₁
  have hBs : B₁' * (α₀ + α₁) ≤ c₀ := by
    have h1 := mul_le_mul_of_nonneg_left hs2 hB1.le
    have e : (B₁' + 1) * (c₀ * (B₁' + 1)⁻¹) = c₀ := by
      rw [mul_comm c₀, ← mul_assoc, mul_inv_cancel₀ hB1.ne', one_mul]
    rw [e] at h1
    linarith only [h1, hS0]
  have hKs : K * (α₀ + α₁) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hs3 hK1.le
    rw [mul_inv_cancel₀ hK1.ne'] at h1
    linarith only [h1, hS0]
  refine ⟨by linarith only [hs1, hα₁], mul_nonneg hB₁' hS0, hBs, ?_⟩
  have h1 : 20 * d * α₀ * (X * (B₁' * (α₀ + α₁))) ≤
      20 * d * (α₀ + α₁) * (X * (B₁' * (α₀ + α₁))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hα₁)
      (by positivity)) (by positivity)
  have h2 : (α₀ + α₁) * (K * (α₀ + α₁)) ≤ (α₀ + α₁) * 1 := mul_le_mul_of_nonneg_left hKs hS0
  have e : 20 * d * (α₀ + α₁) * (X * (B₁' * (α₀ + α₁))) +
      2 * (1 + C₂) * (X * (B₁' * (α₀ + α₁))) ^ 2 = (α₀ + α₁) * (K * (α₀ + α₁)) := by
    rw [hK]
    ring
  linarith only [h1, h2, e]

variable (ι) in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. At
the average of CMP 109 (0.4), not at the average of CMP 98 at which CMP 99a Theorem 4 is stated. At
the flat background (U₀ = 1). A REDUCTION, NOT CMP 99a Theorem 2 nor Theorem 4. Premise, named
first: the linear bound (1.67) (PDF p. 88), for an arbitrary `B′₁ ≥ 0` (the print: `B′₁ = C′₁ 5
B₀`). It is the print's step 'Proposition 3 implies that it is enough to prove (1.37), (1.38) and
(1.67)' (PDF p. 88), with (1.61) discharged by (1.63)–(1.64) (PDF p. 87); `c₁` is bound after the
matrix size and `B′₁`. No gauge transformation, no (1.29), no `U′`, no (1.35). Everything of label
RV137-a applies. **The conclusions of CMP 99a Theorem 2 (1.36), (1.39) at the flat background, on
the retained rows, from (1.37), (1.38) and the linear bound (1.67): a REDUCTION** (PDF p. 88:
"Proposition 3 implies that it is enough to prove (1.37), (1.38) and (1.67)"; Theorem 2, PDF p. 83).
PREMISES THAT REMAIN, named first: the linear bound (1.67) `‖Y(l)‖ ≤ B′₁(α₀ + α₁) ℓ(l)⁻¹` (the print
proves it by the induction of Theorem 4, CMP 99a §C–E: OWED); the constraint (1.37) as the chart
equation `structureNewCoordC contourFamily 1 (retainedBonds …) Y = B` with `‖B‖ ≤ 2dLα₁`; (1.38) as
the Landau rows; from (1.34) at `U₀ = 1` (`U′ ∈ 𝔘_k`, gauge invariant) the bounds (1.7) and (1.9)
for `U₁ = e^{iY}` at `α₀`. (1.61) is DISCHARGED by `α₀ + α₁ ≤ c₁` ((1.63)–(1.64)). NOT CMP 99a
Theorem 2, said first: no gauge transformation `u` (neither its existence nor its uniqueness, nor
(1.29)), the configuration `U′` and its averages (1.35) do not enter (the field `Y` of `U₁` is
given), and everything the statement used
(`exists_norm_le_card_mul_of_twistField_landau_torus_newAverage_plaquette`) lacks: no Hölder
conclusion, `B` not the norm of `G(U₀)`, `H(U₀)`, the readings of the retained statements; `c₁`
depends on `B′₁` and the matrix size (the print: `d` and `L`). There are `B ≥ 0` and `ϱ₀`, of `d`
and `L ≥ 2` only, and for every matrix size `m` and `B′₁ ≥ 0` a `c₁ > 0` such that under the
premises above the four bounds of (1.62) hold with `5dLB(α₀ + α₁)`. -/
theorem exists_norm_le_card_mul_of_twistField_landau_torus_newAverage_linearBound [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ B ϱ₀ : ℝ, 0 ≤ B ∧ ∀ (m : Type u) [Fintype m] [DecidableEq m] (B₁' : ℝ), 0 ≤ B₁' →
    ∃ c₁ > 0, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → Ω 0 = univ →
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint (Matrix m m ℂ))
        (A : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → ℂ)
        (α₀ α₁ : ℝ)
        (Bd : (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix m m ℂ),
        (∀ c, A c = (Y ⟨c.1.1.1, c.1.1.2⟩ : Matrix m m ℂ) c.1.2.1 c.1.2.2) →
        0 ≤ α₀ → 0 ≤ α₁ → α₀ + α₁ ≤ c₁ →
        (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) (twistField 1 Y) p : unitary (Matrix m m ℂ)) :
            Matrix m m ℂ) - 1‖ ≤ α₀ * (Multiscale.layerScale L K Ω p.site ^ 2)⁻¹) →
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1
            (twistField 1 Y) l‖ ≤ α₀ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹) →
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          ‖(Y l : Matrix m m ℂ)‖ ≤
            B₁' * (α₀ + α₁) * (Multiscale.layerScale L K Ω l.site)⁻¹) →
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
  obtain ⟨B, ϱ₀, hB, H⟩ :=
    exists_norm_le_card_mul_of_twistField_landau_torus_newAverage_plaquette ι hL
  refine ⟨B, ϱ₀, hB, fun m _ _ B₁' hB₁' ↦ ?_⟩
  obtain ⟨c₀, hc₀, C₂, hC₂, H'⟩ := H m
  obtain ⟨c₁, hc₁, Hc⟩ := exists_pos_smallness_of_linear_bound (Nat.cast_nonneg _)
    (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ 3 * Fintype.card m) hB₁' hC₂ hc₀
      (d := (Fintype.card ι : ℝ))
  refine ⟨c₁, hc₁, fun ϱ hϱ N K Mc _ Ω hΩ h0 hN o ho ho' Y A α₀ α₁ Bd hA hα₀ hα₁ hs hplaq hdiv
    hY hlan hQ hBd ↦ ?_⟩
  obtain ⟨hα₀c, hα₂0, hα₂c, h161⟩ := Hc α₀ α₁ hα₀ hα₁ hs
  exact H' ϱ hϱ N K Mc Ω hΩ h0 hN o ho ho' Y A α₀ α₁ (B₁' * (α₀ + α₁)) Bd hA hα₀ hα₁ hα₂0 hα₀c
    hα₂c h161 hplaq hdiv hY hlan hQ hBd

end LatticeGauge
