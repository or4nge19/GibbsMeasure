/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeMeanExistsUnique
public import GibbsMeasure.Model.LatticeGauge.LargeField.ContourLieMeanLogBound

/-!
# The determination of the level gauges at the averaged contour variable (0.11), unit background

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

The statement `existsUnique_chartGaugeLevelOf_contourLieMean_mem_specialUnitaryGroup` at the
unit background family `W₀ = 1`, with its hypotheses on the logarithms of the relative contour
variables (their bound `λₘ`, `exp (log r) = r`, `n λₘ < 2π`, the radius `δ` of the local
logarithm) DISCHARGED by `exists_norm_localLog_specialUnitaryContourLieMean_le` (CMP 99a (1.71)
at (0.11), PDF p. 88) and by the choice of one constant `ρ`, before the torus, the fields and the
depth.

**A REDUCTION; its premise, named first, is the link bound `‖W_{m+1}(b) - 1‖ ≤ εₘ < ρ` of the
level fields** (in the print (1.69) carried to the level by CMP 98 (130), CMP 99a PDF p. 88; not
composed here). Weaker than the print, said first: as
`existsUnique_chartGaugeLevelOf_contourLieMean` (the relative transports (108) are a condition
in the place of the axial gauge of `U₁^{u}`, CMP 98 (64)–(87), PDF pp. 29–31; the fields `W` are
arbitrary `SU(n)`-valued level fields, the averages (0.12) are not composed; the whole torus), and
the background is the unit one.

* `existsUnique_chartGaugeLevelOf_contourLieMean_flat_mem_specialUnitaryGroup`.
-/

@[expose] public section

open NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  [Nonempty n] {L : ℕ} [NeZero L]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A REDUCTION: its premise, named first, is the link bound `‖W_{m+1}(b) - 1‖ ≤ εₘ` of the level
fields on the levels `m < K` (in the print (1.69) carried to the level by CMP 98 (130), CMP 99a
PDF p. 88; not composed here). Weaker than the print: the relative transports (108) are a
condition in the place of the axial gauge of `U₁^{u}` (CMP 98 (64)–(87), PDF pp. 29–31); `W` is an
arbitrary family of `SU(n)`-valued level fields (the averages (0.12) are not composed); the whole
torus; the unit background `W₀ = 1`. **At the unit background and the averaged contour variable
(0.11), level fields within `εₘ < ρ` of `1` determine exactly one family of level gauges with the
three conditions, and it is an `SU(n)` gauge within `2 Σ_{m<i} 2 d L εₘ` of `1` on the levels
`i ≤ K`** (the sentence "`u₁` is determined uniquely in terms of `U₁` and is given by (106)" of
CMP 99a PDF p. 88, in reduced form, with the second line of (1.70) and the bound (1.71) at (0.11)):
there is `ρ > 0`, chosen before the torus, the fields and the depth (it depends on `n`, `d`, `L`
only), such that `existsUnique_chartGaugeLevelOf_contourLieMean_mem_specialUnitaryGroup` holds at
`W₀ = 1` with `λₘ = 2 d L εₘ`: its hypotheses `exp (log r) = r` and `‖log r‖ ≤ λₘ` are
`exists_norm_localLog_specialUnitaryContourLieMean_le` (the relative contour variable is the
averaged contour variable of `W`, the one of `W₀ = 1` being `1`), and `n λₘ < 2π`, `λₘ < δ` follow
from `εₘ < ρ`. -/
theorem existsUnique_chartGaugeLevelOf_contourLieMean_flat_mem_specialUnitaryGroup :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {N : ℕ} [NeZero N]
      (W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι →
        Matrix.specialUnitaryGroup n ℂ), W₀ = 1 → ∀ (K : ℕ) (ε : ℕ → ℝ),
      (∀ m < K, 0 ≤ ε m ∧ ε m < ρ) →
      (∀ m < K, ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
        ‖((W (m + 1) l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ ε m) →
      let φ : Matrix.specialUnitaryGroup n ℂ →* (Matrix n n ℂ)ˣ :=
        Unitary.toUnits.comp Matrix.specialUnitaryGroup.toUnitary
      let T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
          (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ :=
        fun M U x ↦ specialUnitaryContourLieMean U (torusBlockCenter L M (torusBlockIndex L M x))
          (torusBlockOffset L M x)
      (∃! v : (i : ℕ) → (ι → ZMod (towerSize L N i)) → (Matrix n n ℂ)ˣ, v 0 = 1 ∧
        (∀ (i : ℕ) (z : ι → ZMod (towerSize L N i)),
          v (i + 1) (torusBlockCenter L (towerSize L N i) z) *
            expUnit (∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
              localLog ℂ (Matrix n n ℂ)
                (((v (i + 1) (torusBlockCenter L (towerSize L N i) z))⁻¹ *
                  φ (T (towerSize L N i) (W₀ (i + 1))
                    (torusBlockCenter L (towerSize L N i) z +
                      fun ν ↦ (q ν : ZMod (L * towerSize L N i)))) *
                  v (i + 1) (torusBlockCenter L (towerSize L N i) z +
                    fun ν ↦ (q ν : ZMod (L * towerSize L N i))) *
                  (φ (T (towerSize L N i) (W₀ (i + 1))
                    (torusBlockCenter L (towerSize L N i) z +
                      fun ν ↦ (q ν : ZMod (L * towerSize L N i)))))⁻¹ : (Matrix n n ℂ)ˣ) :
                  Matrix n n ℂ)) = v i z) ∧
        ∀ (i : ℕ) (x : ι → ZMod (towerSize L N (i + 1))),
          (v (i + 1)
              (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x)))⁻¹ *
              φ (T (towerSize L N i) (W₀ (i + 1)) x) * v (i + 1) x *
              (φ (T (towerSize L N i) (W₀ (i + 1)) x))⁻¹ =
            φ (T (towerSize L N i) (W (i + 1)) x * (T (towerSize L N i) (W₀ (i + 1)) x)⁻¹)) ∧
      ∀ v : (i : ℕ) → (ι → ZMod (towerSize L N i)) → (Matrix n n ℂ)ˣ, (v 0 = 1 ∧
        (∀ (i : ℕ) (z : ι → ZMod (towerSize L N i)),
          v (i + 1) (torusBlockCenter L (towerSize L N i) z) *
            expUnit (∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
              localLog ℂ (Matrix n n ℂ)
                (((v (i + 1) (torusBlockCenter L (towerSize L N i) z))⁻¹ *
                  φ (T (towerSize L N i) (W₀ (i + 1))
                    (torusBlockCenter L (towerSize L N i) z +
                      fun ν ↦ (q ν : ZMod (L * towerSize L N i)))) *
                  v (i + 1) (torusBlockCenter L (towerSize L N i) z +
                    fun ν ↦ (q ν : ZMod (L * towerSize L N i))) *
                  (φ (T (towerSize L N i) (W₀ (i + 1))
                    (torusBlockCenter L (towerSize L N i) z +
                      fun ν ↦ (q ν : ZMod (L * towerSize L N i)))))⁻¹ : (Matrix n n ℂ)ˣ) :
                  Matrix n n ℂ)) = v i z) ∧
        ∀ (i : ℕ) (x : ι → ZMod (towerSize L N (i + 1))),
          (v (i + 1)
              (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x)))⁻¹ *
              φ (T (towerSize L N i) (W₀ (i + 1)) x) * v (i + 1) x *
              (φ (T (towerSize L N i) (W₀ (i + 1)) x))⁻¹ =
            φ (T (towerSize L N i) (W (i + 1)) x * (T (towerSize L N i) (W₀ (i + 1)) x)⁻¹)) →
        ∀ i ≤ K, ∀ x : ι → ZMod (towerSize L N i),
          ((v i x : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ ∧
            ‖((v i x : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
              2 * ∑ m ∈ Finset.range i, 2 * ((Fintype.card ι * L : ℝ) * ε m) := by
  obtain ⟨C, ρ₁, -, hρ₁, h171⟩ :=
    exists_norm_localLog_specialUnitaryContourLieMean_le (ι := ι) (n := n) (L := L)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ (Matrix n n ℂ)).2.2.2.1
  have hδ' : ∀ y : Matrix n n ℂ, ‖y‖ < δ →
      localLog ℂ (Matrix n n ℂ) (NormedSpace.exp y) = y := fun y hy ↦
    hball y (by rwa [Metric.mem_ball, dist_zero_right])
  have hd1 : (0 : ℝ) < Fintype.card ι * L + 1 := by positivity
  have hd2 : (0 : ℝ) < 2 * (Fintype.card ι * L) + 1 := by positivity
  have hd3 : (0 : ℝ) < Fintype.card n * (Fintype.card ι * L) + 1 := by positivity
  refine ⟨min (min (ρ₁ / (Fintype.card ι * L + 1)) (δ / (2 * (Fintype.card ι * L) + 1)))
      (Real.pi / (Fintype.card n * (Fintype.card ι * L) + 1)),
    lt_min (lt_min (div_pos hρ₁ hd1) (div_pos hδ hd2)) (div_pos Real.pi_pos hd3), ?_⟩
  intro N hN W₀ W hW₀ K ε hε hW φ T
  have hTW : ∀ m < K, ∀ y : ι → ZMod (towerSize L N (m + 1)),
      NormedSpace.exp (localLog ℂ (Matrix n n ℂ)
          (T (towerSize L N m) (W (m + 1)) y : Matrix n n ℂ)) =
        (T (towerSize L N m) (W (m + 1)) y : Matrix n n ℂ) ∧
      ‖localLog ℂ (Matrix n n ℂ) (T (towerSize L N m) (W (m + 1)) y : Matrix n n ℂ)‖ ≤
        2 * ((Fintype.card ι * L : ℝ) * ε m) := by
    intro m hm y
    have hεm : (Fintype.card ι * L : ℝ) * ε m < ρ₁ := by
      have h0 := (hε m hm).1
      have h1 : ε m < ρ₁ / (Fintype.card ι * L + 1) :=
        (hε m hm).2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      rw [lt_div_iff₀ hd1] at h1
      nlinarith
    obtain ⟨-, h1, -, h3⟩ := h171 (N := towerSize L N m) (W (m + 1))
      (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) y))
      (torusBlockOffset L (towerSize L N m) y)
      (torusBlockOffset_mem_blockOffsets (L := L) (N := towerSize L N m) y) (ε m)
      (hε m hm).1 hεm fun _ _ l _ ↦ hW m hm l
    exact ⟨h1, h3⟩
  have hφ : ∀ m (y : ι → ZMod (towerSize L N (m + 1))),
      ((φ (T (towerSize L N m) (W (m + 1)) y * (T (towerSize L N m) (W₀ (m + 1)) y)⁻¹) :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
        (T (towerSize L N m) (W (m + 1)) y : Matrix n n ℂ) := by
    intro m y
    have h1 : T (towerSize L N m) (W₀ (m + 1)) y = 1 := by
      rw [hW₀]
      exact specialUnitaryContourLieMean_one _ _
    rw [h1, inv_one, mul_one]
    rfl
  have hexp : ∀ m < K, ∀ y : ι → ZMod (towerSize L N (m + 1)),
      NormedSpace.exp (localLog ℂ (Matrix n n ℂ) ((φ (T (towerSize L N m) (W (m + 1)) y *
            (T (towerSize L N m) (W₀ (m + 1)) y)⁻¹) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) =
        ((φ (T (towerSize L N m) (W (m + 1)) y *
            (T (towerSize L N m) (W₀ (m + 1)) y)⁻¹) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    intro m hm y
    rw [hφ m y]
    exact (hTW m hm y).1
  have hlam : ∀ m < K, ∀ y : ι → ZMod (towerSize L N (m + 1)),
      ‖localLog ℂ (Matrix n n ℂ) ((φ (T (towerSize L N m) (W (m + 1)) y *
            (T (towerSize L N m) (W₀ (m + 1)) y)⁻¹) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        2 * ((Fintype.card ι * L : ℝ) * ε m) := by
    intro m hm y
    rw [hφ m y]
    exact (hTW m hm y).2
  have hs : ∀ m < K,
      (Fintype.card n : ℝ) * (2 * ((Fintype.card ι * L : ℝ) * ε m)) < 2 * Real.pi := by
    intro m hm
    have h0 := (hε m hm).1
    have h1 : ε m < Real.pi / (Fintype.card n * (Fintype.card ι * L) + 1) :=
      (hε m hm).2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hd3] at h1
    nlinarith
  have hlamδ : ∀ m < K, 2 * ((Fintype.card ι * L : ℝ) * ε m) < δ := by
    intro m hm
    have h0 := (hε m hm).1
    have h1 : ε m < δ / (2 * (Fintype.card ι * L) + 1) :=
      (hε m hm).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ hd2] at h1
    nlinarith
  exact existsUnique_chartGaugeLevelOf_contourLieMean_mem_specialUnitaryGroup W₀ W K
    (fun m ↦ 2 * ((Fintype.card ι * L : ℝ) * ε m)) hs δ hδ' hlamδ hexp hlam

end LatticeGauge
