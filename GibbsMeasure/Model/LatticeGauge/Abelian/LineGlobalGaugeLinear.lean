/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLocalGaugeLinear
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineGlobalGauge

/-!
# The global base-point gauge at `(d - 1) N² p`

The global real gauge of [MB1] (QED3.tex 31a47c5 l.5923–5925: `‖A⁰ - dλ‖_∞ ≤ 2 ℓ² ‖dA‖_∞`),
composed from the inner and the seam base-point bounds of
`LatticeGauge.Abelian.LineLocalGaugeLinear` (eq:photon-inner-basepoint-bound l.5900–5902,
eq:photon-seam-basepoint-bound l.5919–5922), and the physical photon background at the base-point
gauge (the proof of prop:term-remainder, l.14864–14877):

* `abs_sub_gradient_basePointPotential_le_card_sub_one_mul_sq`: a real field of mean zero in each
  direction with `|curl A| ≤ p` has `|A - ∇λ| ≤ (d - 1) N² p` on every link, `λ` the base-point
  potential at any `z₀`. At `d = 3` this is the print's `2 ℓ² p` (l.5925, l.14868). Off the seam
  the bound is `(d - 1) ⌊N / 2⌋ p`, on the seam `(d - 1) N² p`; the print's seam bound
  `(3/2) ℓ² p` is not needed for the global bound.
* `exists_mul_abs_lineLandauMinimizer_basePoint_le`: there is `C`, depending on `d` only, with
  `L^k |H_k (A - ∇λ₀)| ≤ C (d - 1) N² p` on every fine link, `λ₀` the base-point potential at `0`
  (`exists_mul_abs_lineLandauMinimizer_le` at the bound above).
* `abs_linkTransport_le`: a relabelling of the torus side keeps a bound on every link.

The polynomial form `(d + 4 (d + 1)² d²) N^(d + 3) p` (`abs_sub_gradient_basePointPotential_le_pow`)
and its physical background (`exists_physical_lineLandauMinimizer_gauge_le`) are unchanged.

## References

* QED3.tex 31a47c5: l.5889–5926, l.14864–14877.
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Global

variable {N : ℕ} [NeZero N]

/-- Label RV133-af. THE GLOBAL BASE-POINT GAUGE BOUND. QED3.tex 31a47c5 l.5923–5925 ('this
construction also gives a global real gauge with ‖A⁰ − dλ‖_∞ ≤ 2ℓ²‖dA‖_∞'), used at l.14868: for a
real link field A on (ℤ/N)^ι with zero mean in each direction and |curl A| ≤ p, |A − ∇λ| ≤ (d −
1)N²p on every link, λ the base-point potential at any base point; at d = 3 this is the print's
2ℓ²p. GENERALISATION: every dimension d and every base point. The seam value is bounded by (d −
1)N²p where the print has (3/2)ℓ²p (l.5920–5921).

**The global base-point gauge at `(d - 1) N² p`** (QED3.tex 31a47c5 l.5923–5925 and
l.14864–14868, `‖A^g‖_∞ ≤ 2 ℓ² p` at `d = 3`): a real field of mean zero in each direction with
`|curl A| ≤ p` has `|A - ∇λ| ≤ (d - 1) N² p` on every link of `(ℤ/N)^ι`, `λ` the base-point
potential at any `z₀`. Off the seam the bound `(d - 1) ⌊N / 2⌋ p` of
eq:photon-inner-basepoint-bound (l.5900–5902,
`abs_sub_gradient_basePointPotential_le_sum_natAbs`); on the seam `(d - 1) N² p`, the form of
eq:photon-seam-basepoint-bound (l.5919–5922, where the print has `(3/2) ℓ² p`;
`abs_sub_gradient_basePointPotential_le_of_seam_linear`). -/
theorem abs_sub_gradient_basePointPotential_le_card_sub_one_mul_sq
    (A : LatticeLink (ι → ZMod N) ι → ℝ) (z₀ : ι → ZMod N) {p : ℝ}
    (hp : ∀ P, |curl (Pi.single · 1) A P| ≤ p) (hp0 : 0 ≤ p) (hA : ∀ μ, ∑ z, A ⟨z, μ⟩ = 0)
    (c : LatticeLink (ι → ZMod N) ι) :
    |A c - gradient (Pi.single · 1) (basePointPotential A z₀) c| ≤
      ((Fintype.card ι - 1 : ℕ) : ℝ) * N ^ 2 * p := by
  obtain ⟨z, μ⟩ := c
  by_cases h : 2 * ((z μ - z₀ μ).valMinAbs + 1) ≤ N
  · refine (abs_sub_gradient_basePointPotential_le_sum_natAbs A hp0 hp z₀ z μ h).trans ?_
    have hs := sum_erase_natAbs_valMinAbs_le μ (z - z₀)
    have hN2 : ((N / 2 : ℕ) : ℝ) ≤ N / 2 := Nat.cast_div_le
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 NeZero.one_le
    have hb0 : (0 : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hs' : ((∑ ν ∈ univ.erase μ, (torusOffset z₀ z ν).natAbs : ℕ) : ℝ) ≤
        ((Fintype.card ι - 1 : ℕ) : ℝ) * N ^ 2 := by
      calc ((∑ ν ∈ univ.erase μ, (torusOffset z₀ z ν).natAbs : ℕ) : ℝ)
          ≤ (((Fintype.card ι - 1) * (N / 2) : ℕ) : ℝ) := Nat.cast_le.2 hs
        _ ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * N ^ 2 := by
          rw [Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left (hN2.trans (by nlinarith)) hb0
    exact mul_le_mul_of_nonneg_right hs' hp0
  · exact abs_sub_gradient_basePointPotential_le_of_seam_linear A z₀ z μ hp hp0 (hA μ) h

end Global

section Physical

variable (ι) in
/-- **The physical photon background at the base-point gauge** (QED3.tex 31a47c5 l.14864–14877,
`‖𝒜⁰‖ ≤ 2 C₀ ℓ² p` with `𝒜⁰ = H_k^ph A^g`): there is `C`, depending only on `d`, such that for
all `L ≥ 1`, all `k` and `N`, every real coarse field `A` of mean zero in each direction with
`|curl A| ≤ p` has `L^k |H_k (A - ∇λ₀)| ≤ C (d - 1) N² p` on every fine link, `λ₀` the base-point
potential at `0`. Weaker than the print, first: `C` is existential, where the print uses its one
`C₀` (l.14420–14422, which dominates the photon row sums); the print's `2 ℓ² p` is
`(d - 1) N² p`, equal at `d = 3`. -/
theorem exists_mul_abs_lineLandauMinimizer_basePoint_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]
      (A : LatticeLink (ι → ZMod N) ι → ℝ) (p : ℝ), 0 ≤ p →
      (∀ P, |curl (Pi.single · 1) A P| ≤ p) → (∀ μ, ∑ z, A ⟨z, μ⟩ = 0) →
      ∀ l, (L : ℝ) ^ k *
        |lineLandauMinimizer L N k (A - gradient (Pi.single · 1) (basePointPotential A 0)) l| ≤
        C * (((Fintype.card ι - 1 : ℕ) : ℝ) * N ^ 2 * p) := by
  obtain ⟨C, hC, hH⟩ := exists_mul_abs_lineLandauMinimizer_le ι
  exact ⟨C, hC, fun L _ k N _ A p hp0 hp hA l ↦ hH L k N _ _
    (fun c ↦ abs_sub_gradient_basePointPotential_le_card_sub_one_mul_sq A 0 hp hp0 hA c) l⟩

omit [Fintype ι] [LinearOrder ι] in
/-- A relabelling of the torus side (`linkTransport`) keeps a bound on every link. -/
theorem abs_linkTransport_le {M M' : ℕ} (h : M = M') (F : LatticeLink (ι → ZMod M) ι → ℝ)
    {b : ℝ} (hb : ∀ l, |F l| ≤ b) (l' : LatticeLink (ι → ZMod M') ι) :
    |linkTransport h F l'| ≤ b := by
  subst h
  exact hb l'

end Physical

end LatticeGauge.Abelian
