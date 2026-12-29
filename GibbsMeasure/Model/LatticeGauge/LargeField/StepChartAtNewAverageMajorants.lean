/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistRowPremises
public import GibbsMeasure.Model.LatticeGauge.BackgroundExpansion
public import GibbsMeasure.Model.LatticeGauge.HolomorphicRemainderHessian
public import GibbsMeasure.Model.LatticeGauge.BackgroundQuarticHessian
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBound
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexAxialBall

/-!
# CMP 98 (143) at the scale of a row, and (52) at the twisted field from the two inequalities

Said first: the block-sum objects are the carrier's normalised block-sum averages over the block
average (0.4) of T. Bałaban, CMP 109 (1987), with the contour family (a READING of `Q_j(U)` of
CMP 98 (1985), 17), on HERMITIAN fields (the print's `A′` of CMP 99b (3.37) has values in the
complexified algebra, PDF p. 396: the complex form is not stated here).

CMP 98 (143), PDF pp. 39–40: `|Q_j(U₀)A| ≤ Q_j|A| + 2C₁′α₀(L^jη)²Q_j″|A|`, `j ≤ k`, "assuming
that `U₀` satisfies the bound (52)"; (146) is its majorant form `(1 + 2C₁′α₀) Q_k″|A|`. CMP 99b
(3.81), PDF p. 406, applies it to the outer factors `Q_{j-1-n}(Ū^{n+1})` and to the inner factors
`Q_{n-1}(U′U)`; the latter ask (52) at `U′U`, which in the print comes from the class (3.37)
(PDF p. 396): `|A′| < α₁(L^jη)⁻¹` and `|∇_U^η A′| < α₁(L^jη)⁻²` with the covariant gradient.

* `norm_plaquetteHolonomy_twistField_sub_one_le_of_covariantGrad`: (52) at the twisted field at
  one plaquette from (52) at the background and the two inequalities of (3.37) near it;
* `norm_towerBlockSumAverageNormalized_le_one_add_of_plaquette_le`: (143) in majorant form at
  one link at the scale of the row (the layer form at the full domain sequence);
* `norm_towerBlockSumAverageNormalized_levelFieldN_le_one_add_of_plaquette_le`: the OUTER
  majorant of (3.81), at the averaged backgrounds, from (52) at `U` alone;
* `norm_towerBlockSumAverageNormalized_twistField_le_one_add_of_secondInequality`: the INNER
  majorant of (3.81), at the twisted field, from (52) at `U` and BOTH inequalities of (3.37).
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Plaquette

variable {X : Type*} [AddCommGroup X] (e : ι → X)

omit [Fintype ι] in
/-- Said first: THE SECOND INEQUALITY OF CMP 99b (3.37) (PDF p. 396) is used, as the bound `γ` on
the forward covariant difference `W(x, ν) Y(l + e ν) W(x, ν)⋆ - Y(l)` at unit spacing
(`covariantGrad e 1`) on a set `Ξ` of sites containing the three sites of the links of `p`,
where the print asks `|∇_U^η A′|` on its domain `Ω_j`; the first inequality as `‖Y‖ ≤ r` on `Ξ`.
One plaquette, any background, Hermitian `Y`; no printed counterpart as a separate statement
(CMP 99 (1985), 75, (1.141), with the covariant differences).

**The plaquettes of the twisted field from the two inequalities of (3.37)**: if the plaquette `p`
of `W` is within `ε` of `1`, `‖Y‖ ≤ r` and the covariant differences of `Y` are at most `γ` on
`Ξ`, and `4 r ≤ 1`, then the plaquette `p` of `exp (i Y) W` is within
`ε + (2 γ + 4 ε r) + 16 r²` of `1`. -/
theorem norm_plaquetteHolonomy_twistField_sub_one_le_of_covariantGrad
    (W : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) {Ξ : Set X} (hx : p.site ∈ Ξ) (hxμ : p.site + e p.dir1 ∈ Ξ)
    (hxν : p.site + e p.dir2 ∈ Ξ) {r γ ε : ℝ} (hr : 4 * r ≤ 1)
    (hY : ∀ l : LatticeLink X ι, l.site ∈ Ξ → ‖(Y l : A)‖ ≤ r)
    (hg : ∀ (ν : ι) (l : LatticeLink X ι), l.site ∈ Ξ →
      ‖covariantGrad e 1 W (fun l ↦ (Y l : A)) ν l‖ ≤ γ)
    (hp : ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ ε) :
    ‖((plaquetteHolonomy e (twistField W Y) p : unitary A) : A) - 1‖ ≤
      ε + (2 * γ + 4 * ε * r) + 16 * r ^ 2 := by
  have h1 := norm_plaquetteHolonomy_twistField_sub_one_le e W Y p
  have h2 := norm_pathHolonomyDeriv_squareWord_le e one_ne_zero W Y p hx hxν hY
    (fun ν l hl ↦ by rw [abs_one, one_mul]; exact hg ν l hl) hp
  have hs0 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖(Y l : A)‖).sum :=
    List.sum_nonneg fun x hx' ↦ by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx'
      exact norm_nonneg _
  have hs4 : ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖(Y l : A)‖).sum ≤ 4 * r :=
    sum_norm_pathLinks_squareWord_le e (Y := fun l ↦ (Y l : A)) (u := r) (p := p)
      fun l hl ↦ hY l (by
        rcases site_eq_or_of_mem_pathLinks_squareWord e p hl with h | h | h <;> rw [h]
        exacts [hx, hxμ, hxν])
  obtain ⟨s, hs⟩ : ∃ s : ℝ,
      s = ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖(Y l : A)‖).sum := ⟨_, rfl⟩
  rw [← hs] at h1 hs0 hs4
  have hexp : Real.exp s - 1 - s ≤ s ^ 2 :=
    (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (by rw [abs_of_nonneg hs0]; linarith))
  have hsq : s ^ 2 ≤ 16 * r ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs4) (by linarith : (0 : ℝ) ≤ 4 * r + s)]
  linarith

end Plaquette

section Row

variable {L : ℕ} [NeZero L]

/-- CMP 98 (146) (PDF p. 40), the majorant `(1 + 2C₁′α₀) Q_k″|A|` of (143) at `j = k`, for Hermitian
fields at the carrier's averages, at parameter constants `ε₀`, `E` under four numerical hypotheses;
`8 d E ≤ L⁴` is the print's closing condition `16 d C₁′ L⁻⁴ α₀ ≤ 1` at `E = 2C₁′α₀`. The two-term
form (143) with the leading term `Q_j|A|` is not stated. `E` stands in the place of the print's
`2C₁′α₀` with the carrier's one-step constant; which multiple of the `C₁′` of (139) (PDF p. 39) that
is, is not stated here. The constants are fixed before the torus and the depth in
`exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality`.

Said first: about the carrier's normalised block-sum averages over the block average (0.4)
of CMP 109 (a READING of `Q_j(V)` of CMP 98 over (42)), on Hermitian fields; WEAKER than (143)
(CMP 98 PDF pp. 39–40) as the row bound it comes from: the constant `E ≥ 2 C ε₀` with
`C = stepMajorantConst` of the colour algebra (the print's `2 C₁′ α₀`), the volume hypothesis on
`N`, and (52) asked only on the ball of radius `(d + 1 + (5 d + 5) L + 2) L^{n-i}` around the
fine corner of `c` (the print: on the whole lattice).

**CMP 98 (143) in majorant form at one link, at the scale of the row**: for `i ≤ n` and every
`Z`, if the plaquettes of `V` on that ball are within `ε₀ L^{-2(n-i)}` of `1`, then
`|Q_{n-i}(V) Z (c)| ≤ (1 + E) Q″_{n-i}|Z|(c)`. It is
`norm_towerBlockSumAverageNormalized_le_one_add_of_layer` at the full domain sequence, where the
layer of every site is `n - i`. -/
theorem norm_towerBlockSumAverageNormalized_le_one_add_of_plaquette_le (hL : 2 ≤ L) {N n : ℕ}
    [NeZero N] (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (V : LatticeLink (ι → ZMod (towerSize L N n)) ι → unitary A) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hρ : 2 * ε₀ < stepCompareRadius ι A L) {E : ℝ}
    (hE : 2 * stepMajorantConst ι A L * ε₀ ≤ E) (hdE : 8 * Fintype.card ι * E ≤ (L : ℝ) ^ 4)
    {i : ℕ} (hin : i ≤ n) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hV : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N n)) ι,
      torusDist p.site (towerCorner L N n i c.site) ≤
        (((Fintype.card ι + 1 : ℕ) : ℝ) + (5 * Fintype.card ι + 5) * L + 2) *
          (L : ℝ) ^ (n - i) →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤
        ε₀ * ((L : ℝ) ^ (n - i))⁻¹ ^ 2)
    (Z : LatticeLink (ι → ZMod (towerSize L N n)) ι → selfAdjoint A) :
    ‖(towerBlockSumAverageNormalized contourFamily V i Z c : A)‖ ≤
      (1 + E) * (((L : ℝ) ^ (Fintype.card ι * (n - i)))⁻¹ *
        blockPairSum (towerIndex L N n i) (fun l ↦ ‖Z l‖) c) := by
  have hlay : Multiscale.layer (n - i)
      (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N n))))
      (towerCorner L N n i c.site) = n - i := by
    unfold Multiscale.layer
    exact Nat.findGreatest_eq (Finset.mem_univ _)
  have hsc : Multiscale.layerScale L (n - i)
      (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N n))))
      (towerCorner L N n i c.site) = (L : ℝ) ^ (n - i) := by
    unfold Multiscale.layerScale
    rw [hlay]
  refine norm_towerBlockSumAverageNormalized_le_one_add_of_layer hL hN (Nat.sub_le n i)
    (fun _ ↦ Finset.univ) V hε₀ hC hρ hE hdE hin c (by rw [hlay]; omega) (fun p hp ↦ ?_) Z
  rw [hsc] at hp ⊢
  refine (hV p hp).trans (le_of_eq ?_)
  rw [inv_pow, div_eq_mul_inv]

/-- CMP 98 (146) (PDF p. 40), the majorant `(1 + 2C₁′α₀) Q_k″|A|` of (143) at `j = k`, for Hermitian
fields at the carrier's averages, at parameter constants `ε₀`, `E` under four numerical hypotheses;
`8 d E ≤ L⁴` is the print's closing condition `16 d C₁′ L⁻⁴ α₀ ≤ 1` at `E = 2C₁′α₀`. The two-term
form (143) with the leading term `Q_j|A|` is not stated. `E` stands in the place of the print's
`2C₁′α₀` with the carrier's one-step constant; which multiple of the `C₁′` of (139) (PDF p. 39) that
is, is not stated here. The constants are fixed before the torus and the depth in
`exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality`.

Said first: no inequality on the twist is used; (52) at `U` is asked on the ball of radius
`((10 d + 10) L + 2 d + 5) L^{K-i}` about a fine site `y` of the block of `c₋`, at the scale of
the row (the print: `U` in the class (3.35) of CMP 99b, PDF p. 396, not compiled into it); the
carrier's normalised block-sum averages and `levelFieldN` (a READING of `Q_j(Ū^n)` and `Ū^n` of
CMP 98 over (42)), Hermitian fields; the constant as in
`norm_towerBlockSumAverageNormalized_le_one_add_of_plaquette_le`.

**The OUTER majorant of CMP 99b (3.81)** (PDF p. 406, the factors `Q_{j-1-n}(Ū^{n+1})`; CMP 98
(143) at the averaged background, which has (52) at its own scale by CMP 98 (53) and
Proposition 2, localised): if the fine plaquettes of `U` on that ball are within
`ε L^{-2(K-i)}` of `1` with `2 ε ≤ ε₀`, then for every level `n ∈ [i, K]` and every `Z`,
`|Q_{n-i}(Ū^n) Z (c)| ≤ (1 + E) Q″_{n-i}|Z|(c)`. -/
theorem norm_towerBlockSumAverageNormalized_levelFieldN_le_one_add_of_plaquette_le (hL : 2 ≤ L)
    {N K : ℕ} [NeZero N] (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hρ : 2 * ε₀ < stepCompareRadius ι A L) {E : ℝ}
    (hE : 2 * stepMajorantConst ι A L * ε₀ ≤ E) (hdE : 8 * Fintype.card ι * E ≤ (L : ℝ) ^ 4)
    {i : ℕ} (hiK : i ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (y : ι → ZMod (towerSize L N K)) (hy : towerIndex L N K i y = c.site) {ε : ℝ}
    (hε : 0 ≤ ε) (hεε₀ : 2 * ε ≤ ε₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site y ≤
        ((10 * Fintype.card ι + 10) * L + 2 * Fintype.card ι + 5) * (L : ℝ) ^ (K - i) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε * ((L : ℝ) ^ (K - i))⁻¹ ^ 2)
    {n : ℕ} (hin : i ≤ n) (hnK : n ≤ K)
    (Z : LatticeLink (ι → ZMod (towerSize L N n)) ι → selfAdjoint A) :
    ‖(towerBlockSumAverageNormalized contourFamily (levelFieldN A L N K U n) i Z c : A)‖ ≤
      (1 + E) * (((L : ℝ) ^ (Fintype.card ι * (n - i)))⁻¹ *
        blockPairSum (towerIndex L N n i) (fun l ↦ ‖Z l‖) c) := by
  refine norm_towerBlockSumAverageNormalized_le_one_add_of_plaquette_le hL hN _ hε₀ hC hρ hE hdE
    hin c (fun p hp ↦ ?_) Z
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hP : (L : ℝ) ^ (K - i) ≠ 0 := (pow_pos hL0 _).ne'
  have hR0 : (0 : ℝ) < (L : ℝ) ^ (K - n) := pow_pos hL0 _
  have hκ : (0 : ℝ) ≤ 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 := by
    positivity
  have hεε : ε ≤ ε₀ := by linarith
  have hCε : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε ≤ 1 / 3 :=
    (mul_le_mul_of_nonneg_left hεε hκ).trans hC
  have hsplit : (L : ℝ) ^ (K - i) = (L : ℝ) ^ (K - n) * (L : ℝ) ^ (n - i) := by
    rw [← pow_add]
    congr 1
    omega
  have ha : 0 ≤ ε * ((L : ℝ) ^ (K - i))⁻¹ ^ 2 := mul_nonneg hε (by positivity)
  have hLa : (L : ℝ) ^ (2 * (K - i)) * (ε * ((L : ℝ) ^ (K - i))⁻¹ ^ 2) = ε := by
    rw [pow_mul', inv_pow, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 2 hP), mul_one]
  -- the corner of `c` at level `n` and the site of level `n` of `y` lie in one block of level `i`
  have hdist : torusDist (towerCorner L N n i c.site) (towerIndex L N K n y) ≤
      Fintype.card ι * (L : ℝ) ^ (n - i) := by
    have h := torusDist_le_pow_mul_torusDist_towerIndex (L := L) (N := N) hin
      (towerCorner L N n i c.site) (towerIndex L N K n y)
    rw [towerIndex_towerCorner hin, LargeField.towerIndex_towerIndex hin hnK, hy, torusDist_self,
      mul_zero, zero_add, mul_sub, mul_one] at h
    linarith
  have hKi : K - (K - i) = i := by omega
  -- CMP 98 (53) and Proposition 2 localised, at the scale of the row
  have key := norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul_of_near hL hN U y
    (Nat.sub_le K i) ha hLa hCε
    (s := ((Fintype.card ι + 1 : ℕ) : ℝ) + (5 * Fintype.card ι + 5) * L + 2 + Fintype.card ι)
    (fun p' hp' ↦ hU p' (hp'.trans (le_of_eq (by push_cast; ring)))) (i := n) (by omega) hnK p
    (by
      rw [hKi]
      have h3 := torusDist_triangle p.site (towerCorner L N n i c.site) (towerIndex L N K n y)
      have h4 : (0 : ℝ) ≤ 2 * (Fintype.card ι + 1) * L + 1 := by positivity
      have e5 : (((Fintype.card ι + 1 : ℕ) : ℝ) + (5 * Fintype.card ι + 5) * L + 2) *
            (L : ℝ) ^ (n - i) + Fintype.card ι * (L : ℝ) ^ (n - i) =
          (((Fintype.card ι + 1 : ℕ) : ℝ) + (5 * Fintype.card ι + 5) * L + 2 +
            Fintype.card ι) * (L : ℝ) ^ (n - i) := by ring
      linarith)
  have hid : (L : ℝ) ^ (2 * (K - n)) * ((L : ℝ) ^ (K - i))⁻¹ ^ 2 =
      ((L : ℝ) ^ (n - i))⁻¹ ^ 2 := by
    rw [hsplit, pow_mul', mul_inv, mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hR0.ne',
      one_pow, one_mul]
  calc _ ≤ 2 * ((L : ℝ) ^ (2 * (K - n)) * (ε * ((L : ℝ) ^ (K - i))⁻¹ ^ 2)) := key
    _ = 2 * ε * ((L : ℝ) ^ (n - i))⁻¹ ^ 2 := by rw [← hid]; ring
    _ ≤ ε₀ * ((L : ℝ) ^ (n - i))⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hεε₀ (by positivity)

/-- CMP 98 (146) (PDF p. 40), the majorant `(1 + 2C₁′α₀) Q_k″|A|` of (143) at `j = k`, for Hermitian
fields at the carrier's averages, at parameter constants `ε₀`, `E` under four numerical hypotheses;
`8 d E ≤ L⁴` is the print's closing condition `16 d C₁′ L⁻⁴ α₀ ≤ 1` at `E = 2C₁′α₀`. The two-term
form (143) with the leading term `Q_j|A|` is not stated. `E` stands in the place of the print's
`2C₁′α₀` with the carrier's one-step constant; which multiple of the `C₁′` of (139) (PDF p. 39) that
is, is not stated here. The constants are fixed before the torus and the depth in
`exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality`.

Said first: THE SECOND INEQUALITY OF CMP 99b (3.37) (PDF p. 396) is used, as the bound
`e L^{-(K-i)}` on the forward covariant difference `U(x, ν) Y(l + e ν) U(x, ν)⋆ - Y(l)` at unit
spacing on the links within `R L^{K-i} + 1` of `y`, `R = (5 d + 5) L + 2 d + 4`, where the print
asks `|∇_U^η A′| < α₁(L^jη)⁻²` on its domain `Ω_j`; the first inequality as `‖Y‖ ≤ e` on the
same links; (52) at `U` on the ball of radius `R L^{K-i}` about `y` (the print: `U` in the class
(3.35)); Hermitian `Y` (the print's `A′` takes complex values); the carrier's block-sum
averages (a READING of `Q_j(U′U)`); the constant as in
`norm_towerBlockSumAverageNormalized_le_one_add_of_plaquette_le`.

**The INNER majorant of CMP 99b (3.81)** (PDF p. 406, the factors `Q_{n-1}(U′U)`; CMP 98 (143)
at the twisted field, which has (52) by the two inequalities): if `4 e ≤ 1` and
`ε + 2 x + 4 ε x + 16 x² ≤ ε₀` with `x = e L^{K-i}`, then for every level `n ∈ [i, K)`, every
link `c′` of level `n` of the cone of `c` and every link `l` of level `n + 1` read from `c′`,
`|Q_{K-n-1}(e^{iY} U) Z (l)| ≤ (1 + E) Q″_{K-n-1}|Z|(l)`. -/
theorem norm_towerBlockSumAverageNormalized_twistField_le_one_add_of_secondInequality
    (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Y : FineField ι A L N K)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hρ : 2 * ε₀ < stepCompareRadius ι A L) {E : ℝ}
    (hE : 2 * stepMajorantConst ι A L * ε₀ ≤ E) (hdE : 8 * Fintype.card ι * E ≤ (L : ℝ) ^ 4)
    {i : ℕ} (hiK : i ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (y : ι → ZMod (towerSize L N K)) (hy : towerIndex L N K i y = c.site) {ε e : ℝ}
    (hε : 0 ≤ ε) (he : 0 ≤ e) (he4 : 4 * e ≤ 1)
    (hsum : ε + 2 * (e * (L : ℝ) ^ (K - i)) + 4 * ε * (e * (L : ℝ) ^ (K - i)) +
      16 * (e * (L : ℝ) ^ (K - i)) ^ 2 ≤ ε₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site y ≤
        ((5 * Fintype.card ι + 5) * L + 2 * Fintype.card ι + 4) * (L : ℝ) ^ (K - i) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε * ((L : ℝ) ^ (K - i))⁻¹ ^ 2)
    (hY₁ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      torusDist l.site y ≤
        ((5 * Fintype.card ι + 5) * L + 2 * Fintype.card ι + 4) * (L : ℝ) ^ (K - i) + 1 →
      ‖(Y l : A)‖ ≤ e)
    (hY₂ : ∀ (ν : ι) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      torusDist l.site y ≤
        ((5 * Fintype.card ι + 5) * L + 2 * Fintype.card ι + 4) * (L : ℝ) ^ (K - i) + 1 →
      ‖covariantGrad (Pi.single · 1) 1 U (fun l ↦ (Y l : A)) ν l‖ ≤
        e * ((L : ℝ) ^ (K - i))⁻¹)
    (Z : FineField ι A L N K) :
    ∀ n ∈ Finset.Ico i K, ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι,
      towerIndex L N n i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N n i (c'.site + Pi.single c'.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
      torusBlockIndex L (towerSize L N n) l.site ∈
        ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
      torusBlockIndex L (towerSize L N n) (l.site + Pi.single l.dir 1) ∈
        ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
        ‖(towerBlockSumAverageNormalized contourFamily (twistField U Y) (n + 1) Z l : A)‖ ≤
          (1 + E) * (((L : ℝ) ^ (Fintype.card ι * (K - (n + 1))))⁻¹ *
            blockPairSum (towerIndex L N K (n + 1)) (fun l ↦ ‖Z l‖) l) := by
  intro n hn c' h1 h2 l h3 _
  obtain ⟨hin, hnK⟩ := Finset.mem_Ico.1 hn
  refine norm_towerBlockSumAverageNormalized_le_one_add_of_plaquette_le hL hN _ hε₀ hC hρ hE hdE
    (by omega : n + 1 ≤ K) l (fun p hp ↦ ?_) Z
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) < (L : ℝ) ^ (K - i) := pow_pos hL0 _
  have hP1 : (1 : ℝ) ≤ (L : ℝ) ^ (K - i) := one_le_pow₀ hL1
  have hb0 : (0 : ℝ) < (L : ℝ) ^ (K - (n + 1)) := pow_pos hL0 _
  have hba : (L : ℝ) ^ (K - (n + 1)) ≤ (L : ℝ) ^ (K - i) := pow_le_pow_right₀ hL1 (by omega)
  -- the corner of `l` lies over the two blocks of `c`
  have hcorner : towerIndex L N K i (towerCorner L N K (n + 1) l.site) ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset _) := by
    rw [← LargeField.towerIndex_towerIndex (by omega : i ≤ n + 1) (by omega : n + 1 ≤ K),
      towerIndex_towerCorner (by omega : n + 1 ≤ K),
      towerIndex_succ_eq_towerIndex_torusBlockIndex hin]
    rcases Finset.mem_insert.1 h3 with h | h
    · rw [h]
      exact h1
    · rw [Finset.mem_singleton.1 h]
      exact h2
  have hdy : torusDist (towerCorner L N K (n + 1) l.site) y ≤
      (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) - Fintype.card ι := by
    refine torusDist_le_of_towerIndex_eq_or hiK c hy ?_
    rcases Finset.mem_insert.1 hcorner with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_singleton.1 h)
  have hpy : torusDist p.site y ≤
      ((5 * Fintype.card ι + 5) * L + 2 * Fintype.card ι + 4) * (L : ℝ) ^ (K - i) := by
    have h5 := torusDist_triangle p.site (towerCorner L N K (n + 1) l.site) y
    have h6 : (((Fintype.card ι + 1 : ℕ) : ℝ) + (5 * Fintype.card ι + 5) * L + 2) *
          (L : ℝ) ^ (K - (n + 1)) ≤
        (((Fintype.card ι + 1 : ℕ) : ℝ) + (5 * Fintype.card ι + 5) * L + 2) *
          (L : ℝ) ^ (K - i) :=
      mul_le_mul_of_nonneg_left hba (by positivity)
    have e7 : (((Fintype.card ι + 1 : ℕ) : ℝ) + (5 * Fintype.card ι + 5) * L + 2) *
          (L : ℝ) ^ (K - i) + (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) =
        ((5 * Fintype.card ι + 5) * L + 2 * Fintype.card ι + 4) * (L : ℝ) ^ (K - i) := by
      push_cast
      ring
    linarith
  -- (52) at the twisted field from the two inequalities
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : Set (ι → ZMod (towerSize L N K)), Ξ =
      {z | torusDist z y ≤
        ((5 * Fintype.card ι + 5) * L + 2 * Fintype.card ι + 4) * (L : ℝ) ^ (K - i) + 1} :=
    ⟨_, rfl⟩
  have hmem : ∀ z, torusDist z y ≤
      ((5 * Fintype.card ι + 5) * L + 2 * Fintype.card ι + 4) * (L : ℝ) ^ (K - i) + 1 →
      z ∈ Ξ := fun z hz ↦ by rw [hΞ]; exact hz
  have hmem' : ∀ z ∈ Ξ, torusDist z y ≤
      ((5 * Fintype.card ι + 5) * L + 2 * Fintype.card ι + 4) * (L : ℝ) ^ (K - i) + 1 :=
    fun z hz ↦ by rw [hΞ] at hz; exact hz
  have hadj : ∀ μ : ι, torusDist (p.site + Pi.single μ 1) y ≤
      ((5 * Fintype.card ι + 5) * L + 2 * Fintype.card ι + 4) * (L : ℝ) ^ (K - i) + 1 := by
    intro μ
    have h8 := torusDist_triangle (p.site + Pi.single μ 1) p.site y
    have h9 := torusDist_add_single_le p.site μ
    rw [torusDist_comm p.site] at h9
    linarith
  have hPa := norm_plaquetteHolonomy_twistField_sub_one_le_of_covariantGrad (Pi.single · 1) U Y p
    (hmem _ (by linarith)) (hmem _ (hadj p.dir1)) (hmem _ (hadj p.dir2))
    (r := e) (γ := e * ((L : ℝ) ^ (K - i))⁻¹) (ε := ε * ((L : ℝ) ^ (K - i))⁻¹ ^ 2) he4
    (fun l' hl' ↦ hY₁ l' (hmem' _ hl')) (fun ν l' hl' ↦ hY₂ ν l' (hmem' _ hl')) (hU p hpy)
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ((L : ℝ) ^ (K - i))⁻¹ := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = e * (L : ℝ) ^ (K - i) := ⟨_, rfl⟩
  rw [← hw] at hPa
  rw [← hx] at hsum
  have hw1 : w ≤ 1 := by
    rw [hw]
    exact inv_le_one_of_one_le₀ hP1
  have hex : e = x * w := by
    rw [hx, hw, mul_assoc, mul_inv_cancel₀ hP0.ne', mul_one]
  have hx0 : 0 ≤ x := by
    rw [hx]
    exact mul_nonneg he hP0.le
  have hxw : ε * x * w ≤ ε * x := mul_le_of_le_one_right (mul_nonneg hε hx0) hw1
  have hin' : ε + 2 * x + 4 * (ε * x * w) + 16 * x ^ 2 ≤ ε₀ := by linarith
  have hfin : ε * w ^ 2 + (2 * (e * w) + 4 * (ε * w ^ 2) * e) + 16 * e ^ 2 ≤ ε₀ * w ^ 2 := by
    calc ε * w ^ 2 + (2 * (e * w) + 4 * (ε * w ^ 2) * e) + 16 * e ^ 2
        = w ^ 2 * (ε + 2 * x + 4 * (ε * x * w) + 16 * x ^ 2) := by rw [hex]; ring
      _ ≤ w ^ 2 * ε₀ := mul_le_mul_of_nonneg_left hin' (sq_nonneg w)
      _ = ε₀ * w ^ 2 := mul_comm _ _
  have hww : w ^ 2 ≤ ((L : ℝ) ^ (K - (n + 1)))⁻¹ ^ 2 := by
    rw [hw]
    exact pow_le_pow_left₀ (inv_nonneg.2 hP0.le) (inv_anti₀ hb0 hba) 2
  calc _ ≤ ε * w ^ 2 + (2 * (e * w) + 4 * (ε * w ^ 2) * e) + 16 * e ^ 2 := hPa
    _ ≤ ε₀ * w ^ 2 := hfin
    _ ≤ ε₀ * ((L : ℝ) ^ (K - (n + 1)))⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hww hε₀

end Row

end LatticeGauge
