/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistRowPremises
public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRemainder
public import GibbsMeasure.Model.LatticeGauge.BlockSumBound
public import GibbsMeasure.Model.LatticeGauge.TowerLineJet

/-!
# The plaquette bounds of the (3.81) reduction from the curl-aware ball

Said first: the objects are the carrier's normalised block-sum averages over the block average
(0.4) of T. Bałaban, CMP 109 (1987), with the contour family (a READING of `Q_j(U)` of CMP 98
(1985), 17, over (42), and of the averaged backgrounds `Ū^n`), on HERMITIAN fields (no complex
form). The background condition is the curl-aware ball OF THE WHOLE TORUS in one gauge (links at
most `η r`, curls at most `η² r`, `L^K η ≤ 1`), in the place of CMP 99b (3.35) (PDF p. 396), which
asks a gauge per cube; the gradient of (3.35) and (3.37) is read as the plain lattice curl (the
print's `∇^η_U` is covariant). The volume hypotheses on `N` stay. The radius in the (3.81)
statements is `r ε₀`: the plaquette bounds `ε₀ ℓ⁻²` of the row bound need it.

* `norm_plaquetteHolonomy_expUnitary_sub_one_le_of_curlC`: the plaquettes of `exp (i Z)` on the
  curl-aware ball, `η² (r + 16 r²)` (CMP 98 (52), extract B.md:113, with `η ≤ L^{-K}` in the place
  of `η = L^{-k}`);
* `norm_plaquetteHolonomy_levelFieldN_expUnitary_sub_one_le`: the plaquettes of the averaged
  backgrounds `Ū₀ⁿ` of `exp (i Z₀)` within `4 r L^{-2n}` (CMP 98 (53), extract B.md:125, with
  Proposition 1 along the tower, B.md:101);
* `exists_norm_plaquetteHolonomy_twistField_expUnitary_sub_one_le`: the plaquettes of
  `exp (i Y') exp (i Z₀)` within `4 η² t` for both fields in the ball of radius `t` ((52) at the
  twisted field, through Bałaban's chart `mulChart`);
* `le_div_layerScale_sq_of_le_mul`: a bound `ε₀ L^{-2n}` is at most `ε₀ ℓ(x)⁻²` for every layer
  index of at most `n` scales;
* `exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_layers_curlBall`: CMP 99b
  (3.81) at `exp (i Y') exp (i Z₀)` with the LOCAL premises, NO PLAQUETTE PREMISE: what stays is
  the layer hypotheses on the corners, the curl-aware ball, `L^K η ≤ 1`, Hermitian fields;
* `exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_curlBall_rows`: the same with
  the whole torus as one layer: no premise beyond the curl-aware ball, `L^K η ≤ 1`, the volume.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Plaquettes

omit [Fintype ι] in
/-- Said first: one global gauge and the plain lattice curl (CMP 99b (3.35), PDF p. 396, asks a
gauge per cube and the gradient `∇^η`).

**The plaquettes of `exp (i Z)` on the curl-aware ball** (CMP 98 (52), extract B.md:113, at a
field near `1`): with `‖Z‖ ≤ η r`, `r ≤ 1 / 4`, `η ≤ 1`, a plaquette whose curl is at most
`η² r` is within `η² (r + 16 r²)` of `1` (the unitary form of
`norm_plaquetteHolonomy_expField_sub_one_le_of_curlC`). -/
theorem norm_plaquetteHolonomy_expUnitary_sub_one_le_of_curlC {M : ℕ}
    (Z : LatticeLink (ι → ZMod M) ι → selfAdjoint A) {η r : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hr : r ≤ 1 / 4) (hZ : ∀ l, ‖(Z l : A)‖ ≤ η * r) (p : LatticePlaquette (ι → ZMod M) ι)
    (hp : ‖curlC (Pi.single · 1) (fun l ↦ (Z l : A)) p‖ ≤ η ^ 2 * r) :
    ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ selfAdjoint.expUnitary (Z l)) p :
      unitary A) : A) - 1‖ ≤ η ^ 2 * (r + 16 * r ^ 2) := by
  have hU : Unitary.toUnits ∘ (fun l ↦ selfAdjoint.expUnitary (Z l)) =
      expField (fun l ↦ (Z l : A)) := by
    funext l
    ext
    simp [expField]
  have h : plaquetteHolonomy (Pi.single · 1)
      (Unitary.toUnits ∘ fun l ↦ selfAdjoint.expUnitary (Z l)) p =
        Unitary.toUnits (plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ selfAdjoint.expUnitary (Z l)) p) := by
    simp [plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
  have e : ((plaquetteHolonomy (Pi.single · 1) (fun l ↦ selfAdjoint.expUnitary (Z l)) p :
      unitary A) : A) = ((plaquetteHolonomy (Pi.single · 1) (expField fun l ↦ (Z l : A)) p :
        Aˣ) : A) := by
    rw [← hU, h, Unitary.val_toUnits_apply]
  rw [e]
  exact norm_plaquetteHolonomy_expField_sub_one_le_of_curlC (Pi.single · 1) _ hη0 hη1 hr hZ p hp

/-- Said first: the background `exp (i Z₀)` is in the curl-aware ball of the WHOLE torus in one
gauge (CMP 99b (3.35), PDF p. 396, asks a gauge per cube), `η ≤ L^{-K}` in the place of
`η = L^{-K}` of (52), and the plain curl; the averaged fields are the carrier's `levelFieldN` (a
READING of `Ū^n`).

**The plaquettes of the averaged backgrounds** (CMP 98 (53), extract B.md:125, from (52),
B.md:113, by Proposition 1 along the tower, B.md:101–105, in the form
`norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul`): for `L ≥ 2`,
`2 ((2 d + 3) L + 1) ≤ L N`, `0 < η`, `L^K η ≤ 1`, `0 ≤ r ≤ 1/16` and `432 κ² (2 r) ≤ 1/3`
(`κ = π (d + 1) (2 d + 3)`), if `Z₀` has links at most `η r` and curls at most `η² r`, every
plaquette of the averaged field of level `n ≤ K` of `exp (i Z₀)` is within `4 r L^{-2n}` of `1`. -/
theorem norm_plaquetteHolonomy_levelFieldN_expUnitary_sub_one_le {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    {η : ℝ} (hη : 0 < η) (hσ : (L : ℝ) ^ K * η ≤ 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 16)
    (hκ : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * (2 * r) ≤ 1 / 3)
    (Z₀ : FineField ι A L N K) (hZl : ∀ l, ‖(Z₀ l : A)‖ ≤ η * r)
    (hZc : ∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p‖ ≤ η ^ 2 * r) {n : ℕ}
    (hn : n ≤ K) (p : LatticePlaquette (ι → ZMod (towerSize L N n)) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1)
      (levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) n) p : unitary A) : A) - 1‖ ≤
      4 * r * (((L : ℝ) ^ n)⁻¹) ^ 2 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  have hLK : (0 : ℝ) < (L : ℝ) ^ K := pow_pos hL0 K
  have hη1 : η ≤ 1 := le_trans (le_mul_of_one_le_left hη.le (one_le_pow₀ hL1)) hσ
  have hηK : η ≤ ((L : ℝ) ^ K)⁻¹ :=
    calc η = ((L : ℝ) ^ K)⁻¹ * ((L : ℝ) ^ K * η) := by
          rw [← mul_assoc, inv_mul_cancel₀ hLK.ne', one_mul]
      _ ≤ ((L : ℝ) ^ K)⁻¹ * 1 := mul_le_mul_of_nonneg_left hσ (inv_nonneg.2 hLK.le)
      _ = ((L : ℝ) ^ K)⁻¹ := mul_one _
  have hη2 : η ^ 2 ≤ (((L : ℝ) ^ K)⁻¹) ^ 2 := pow_le_pow_left₀ hη.le hηK 2
  have hrr : 16 * r ^ 2 ≤ r := by nlinarith
  have hU : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1)
      (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) p : unitary A) : A) - 1‖ ≤
        2 * r * (((L : ℝ) ^ K)⁻¹) ^ 2 := fun p ↦ by
    have h := norm_plaquetteHolonomy_expUnitary_sub_one_le_of_curlC Z₀ hη.le hη1
      (by linarith) hZl p (hZc p)
    have h2 : η ^ 2 * (r + 16 * r ^ 2) ≤ η ^ 2 * (2 * r) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg η)
    have h3 : η ^ 2 * (2 * r) ≤ (((L : ℝ) ^ K)⁻¹) ^ 2 * (2 * r) :=
      mul_le_mul_of_nonneg_right hη2 (by linarith)
    linarith
  have h := norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul hL hN
    (by linarith : (0 : ℝ) ≤ 2 * r) hκ hU hn p
  have e : (L : ℝ) ^ (K - n) * ((L : ℝ) ^ K)⁻¹ = ((L : ℝ) ^ n)⁻¹ := by
    rw [← pow_sub_mul_pow (L : ℝ) hn, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hL0.ne'), one_mul]
  rw [e] at h
  exact h.trans (le_of_eq (by ring))

variable (A) in
omit [Fintype ι] in
/-- Said first: one global gauge and the plain lattice curl for both fields (CMP 99b (3.35) per
cube and (3.37) with the covariant gradient, PDF p. 396); the radius `r` depends on the colour
algebra only (through Bałaban's chart, `exists_norm_mulChart_sub_sub_le`).

**The plaquettes of the twisted field on the curl-aware ball** (CMP 98 (52), extract B.md:113, at
`U' U` with `U = exp (i Z₀)`, `U' = exp (i Y)`): there is `r > 0` such that for `0 ≤ η ≤ 1`,
`0 ≤ t ≤ r` and Hermitian `Z₀`, `Y` with links at most `η t` and curls at most `η² t`, every
plaquette of `exp (i Y) exp (i Z₀)` is within `4 η² t` of `1`. -/
theorem exists_norm_plaquetteHolonomy_twistField_expUnitary_sub_one_le :
    ∃ r > 0, ∀ (M : ℕ) (η : ℝ), 0 ≤ η → η ≤ 1 →
      ∀ (Z₀ Y : LatticeLink (ι → ZMod M) ι → selfAdjoint A) (t : ℝ), 0 ≤ t → t ≤ r →
      (∀ l, ‖(Z₀ l : A)‖ ≤ η * t) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p‖ ≤ η ^ 2 * t) →
      (∀ l, ‖(Y l : A)‖ ≤ η * t) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y l : A)) p‖ ≤ η ^ 2 * t) →
      ∀ p, ‖((plaquetteHolonomy (Pi.single · 1)
        (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y) p : unitary A) : A) - 1‖ ≤
          η ^ 2 * (4 * t) := by
  obtain ⟨ρB, hρB, CB, hCB, ρ₁, hρ₁, -, hB⟩ := exists_norm_mulChart_sub_sub_le A
  obtain ⟨ρu, hρu, hU⟩ := exists_unitaryField_mulChart_eq A
  refine ⟨min (min ρB ρu) (min (1 / 144) (1 / (4 * CB + 1))),
    lt_min (lt_min hρB hρu) (lt_min (by norm_num) (by positivity)),
    fun M η hη0 hη1 Z₀ Y t ht0 htr hZl hZc hYl hYc p ↦ ?_⟩
  have htB : t ≤ ρB := htr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htu : t ≤ ρu := htr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht144 : t ≤ 1 / 144 := htr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htC : 4 * CB * t ≤ 1 := by
    have h := htr.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hηt : η * t ≤ t := mul_le_of_le_one_left ht0 hη1
  have hη2 : η ^ 2 ≤ η := pow_le_of_le_one hη0 hη1 two_ne_zero
  have hηt0 : 0 ≤ η * t := mul_nonneg hη0 ht0
  obtain ⟨hs, hT⟩ := hU Z₀ Y (fun l ↦ (hZl l).trans (hηt.trans htu))
    (fun l ↦ (hYl l).trans (hηt.trans htu))
  have hD : ∀ l, ‖mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)) l - (Y l : A) -
      (Z₀ l : A)‖ ≤ η ^ 2 * (t / 4) := fun l ↦ by
    refine ((hB (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)) l ((hZl l).trans (hηt.trans htB))
      ((hYl l).trans (hηt.trans htB))).2.2.1).trans ?_
    calc CB * ‖(Y l : A)‖ * ‖(Z₀ l : A)‖ ≤ CB * (η * t) * (η * t) := by
          gcongr
          · exact hYl l
          · exact hZl l
      _ = η ^ 2 * (CB * t * t) := by ring
      _ ≤ η ^ 2 * (t / 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg η)
          nlinarith [mul_le_mul_of_nonneg_right htC ht0]
  have hXl : ∀ l, ‖mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)) l‖ ≤ η * (3 * t) :=
    fun l ↦ by
    have e : mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)) l =
        (mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)) l - (Y l : A) - (Z₀ l : A)) +
          (Y l : A) + (Z₀ l : A) := by abel
    rw [e]
    have h1 := norm_add_le (mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)) l - (Y l : A) -
      (Z₀ l : A) + (Y l : A)) (Z₀ l : A)
    have h2 := norm_add_le (mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)) l - (Y l : A) -
      (Z₀ l : A)) (Y l : A)
    have h3 : η ^ 2 * (t / 4) ≤ η * (t / 4) := mul_le_mul_of_nonneg_right hη2 (by positivity)
    linarith [hD l, hYl l, hZl l]
  have hXc : ∀ p, ‖curlC (Pi.single · 1) (mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)))
      p‖ ≤ η ^ 2 * (3 * t) := fun p ↦ by
    set D := fun l ↦ mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)) l - (Y l : A) -
      (Z₀ l : A) with hDdef
    have e : curlC (Pi.single · 1) (mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A))) p =
        curlC (Pi.single · 1) (fun l ↦ (Y l : A)) p +
          curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p + curlC (Pi.single · 1) D p := by
      simp only [curlC_eq_sub, hDdef]
      abel
    rw [e]
    have hDc : ‖curlC (Pi.single · 1) D p‖ ≤ 4 * (η ^ 2 * (t / 4)) := by
      rw [curlC_eq_sub]
      have h₁ := norm_sub_le (D ⟨p.site, p.dir1⟩ + D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
        D ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) (D ⟨p.site, p.dir2⟩)
      have h₂ := norm_sub_le (D ⟨p.site, p.dir1⟩ + D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
        (D ⟨p.site + Pi.single p.dir2 1, p.dir1⟩)
      have h₃ := norm_add_le (D ⟨p.site, p.dir1⟩) (D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
      linarith [hD ⟨p.site, p.dir1⟩, hD ⟨p.site + Pi.single p.dir1 1, p.dir2⟩,
        hD ⟨p.site + Pi.single p.dir2 1, p.dir1⟩, hD ⟨p.site, p.dir2⟩]
    have h1 := norm_add_le (curlC (Pi.single · 1) (fun l ↦ (Y l : A)) p +
      curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p) (curlC (Pi.single · 1) D p)
    have h2 := norm_add_le (curlC (Pi.single · 1) (fun l ↦ (Y l : A)) p)
      (curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p)
    linarith [hYc p, hZc p]
  have hT' : twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y = fun l ↦
      selfAdjoint.expUnitary (⟨mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)) l,
        congrFun hs l⟩ : selfAdjoint A) := by
    funext l
    exact (congrFun hT l).symm
  rw [hT']
  have h := norm_plaquetteHolonomy_expUnitary_sub_one_le_of_curlC
    (fun l ↦ (⟨mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)) l, congrFun hs l⟩ :
      selfAdjoint A)) hη0 hη1 (show 3 * t ≤ 1 / 4 by linarith) hXl p (hXc p)
  have h2 : η ^ 2 * (3 * t + 16 * (3 * t) ^ 2) ≤ η ^ 2 * (4 * t) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg η)
  exact h.trans h2

omit [LinearOrder ι] in
/-- **A bound at the scale `L^n` is a bound at the scale of the cell** (the plaquette bound of
CMP 98 (52) in the multiscale form `ε₀ ℓ(x)⁻²` of the row bound (146), extract D.md:311): if
`a ≤ ε₀ L^{-2n}` and the layer index is taken over at most `k ≤ n` domains, then
`a ≤ ε₀ ℓ(x)⁻²`, `ℓ(x) = L^{j(x)}`, `j(x) ≤ k`. -/
theorem le_div_layerScale_sq_of_le_mul {L : ℕ} (hL : 1 ≤ L) {M k n : ℕ}
    (Ω : ℕ → Finset (ι → ZMod M)) (x : ι → ZMod M) (hk : k ≤ n) {a ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (ha : a ≤ ε₀ * (((L : ℝ) ^ n)⁻¹) ^ 2) :
    a ≤ ε₀ / Multiscale.layerScale L k Ω x ^ 2 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hℓ0 : 0 < Multiscale.layerScale L k Ω x := by
    unfold Multiscale.layerScale
    exact pow_pos (by linarith) _
  have hℓ : Multiscale.layerScale L k Ω x ≤ (L : ℝ) ^ n := by
    unfold Multiscale.layerScale
    exact pow_le_pow_right₀ hL1 ((Multiscale.layer_le k Ω x).trans hk)
  calc a ≤ ε₀ * (((L : ℝ) ^ n)⁻¹) ^ 2 := ha
    _ = ε₀ / ((L : ℝ) ^ n) ^ 2 := by rw [inv_pow, div_eq_mul_inv]
    _ ≤ ε₀ / Multiscale.layerScale L k Ω x ^ 2 :=
      div_le_div_of_nonneg_left hε₀ (pow_pos hℓ0 2) (pow_le_pow_left₀ hℓ0.le hℓ 2)

end Plaquettes

section Row

variable {L : ℕ} [NeZero L]

variable (L) in
/-- Said first: the objects are the carrier's normalised block-sum averages over the block average
(0.4) of CMP 109 with the contour family (a READING of the print's `Q_j(U)`), on HERMITIAN fields.
THEOREMS, certified on their statements and binders (the proof of the whole-torus form was read, the
layered one not). The printed statement is CMP 99b (3.81) (PDF p. 406): `|F_{2,j}(A) A′| ≤ O(1) α₁
Q″_j |A′|` on `Λ_j`, `F_{2,j}(A) = Q_j(U′U) − Q_j(U)`, `U′ = e^{iηA}`, for complex `A` with the
first inequality of (3.37) and `U` in the class (3.35), for `Mα₀`, `α₁` sufficiently small, with a
constant depending on `d` and `L` only. WEAKER THAN THAT STATEMENT, said first: (i) the background
is `exp (i Z₀)` with `Z₀` in the curl-aware ball of the WHOLE torus in one gauge (the print: a gauge
per cube); (ii) Hermitian `Z₀`, `Y′`, `Y`; the analyticity in `A` is not stated; (iii) the
perturbation `Y′` is in the curl-aware ball of the whole torus, with BOTH inequalities of (3.37) and
the plain curl (the print: the first inequality only, with the weight of each layer); (iv) the
radius is `r ε₀` for both fields; (v) `L^K η ≤ 1` and the two volume hypotheses; (vi) the constant
`(2d)² (1 + E)² C L^{d−1} C_B` depends on `d`, `L`, the colour algebra and `E`; (vii) the sum over
`n` of (3.81) is not stated; (viii) in the layered form the layers are arbitrary nested sets with
the layer hypotheses on the corners, not a domain sequence. The factor `C_B s η L^{K−i}` is the
print's `O(1) α₁` in its normalisation (by hand). BINDERS: `r`, `C`, `C_B` after the dimension type,
the algebra and `L` only; then `ε₀`, `E`, the volume, the depth, the spacing, the fields, `s`, the
link, the layers and `Y`. The plaquette premises of the reduction it rests on are discharged from
the curl-aware ball: (52) at the twisted field, and (53) for the averaged backgrounds in the form `2
α₀ L^{2j} η²`.

Said first: the objects are the carrier's normalised block-sum averages over the block average
(0.4) of CMP 109 (a READING of the print's `Q_j(U)` and `Ū^n`), on HERMITIAN fields. WHAT STAYS A
HYPOTHESIS: the layer hypotheses on the corners (the corner of `c` in a layer of at least `n - i`
scales for every `i ≤ n < K`, the corners of the links of level `n + 1` of the cone of `c` in a
layer of at least `K - n - 1` scales); the background `Z₀` and the perturbation `Y'` in the
curl-aware ball of the WHOLE torus in one gauge, of radius `r ε₀` (CMP 99b (3.35), A.md:289,
PDF p. 396, asks a gauge per cube; (3.37), A.md:303, PDF p. 396, asks the covariant gradient: here
the plain lattice curl, and BOTH inequalities of (3.37), while the print's bound on `B_n`,
B.md:317, PDF p. 406, asks the first only); `L^K η ≤ 1` for the whole tower; the volume. The
constants `C`, `C_B` are of `d`, `L` and the colour algebra; `K₀ = 1 + E`.

**CMP 99b (3.81) at `exp (i Y') exp (i Z₀)` with no plaquette premise** (extract B.md:339,
PDF p. 406): the plaquette bounds of the averaged backgrounds `Ū₀ⁿ` on the balls of the corner of
`c` (CMP 98 (53), B.md:125, with Proposition 1 along the tower, B.md:101) and of
`exp (i Y') exp (i Z₀)` on the balls of the corners of the cone ((52), B.md:113, at the twisted
field) are DISCHARGED from the curl-aware ball (for every layer index, since `ℓ ≤ L^n`). For
`L ≥ 2` there are `r > 0`, `C ≥ 0`, `C_B ≥ 0`, chosen before `ε₀`, `E`, the volume, the depth,
the spacing, the fields, `s`, `i`, `c`, the layers and `Y`, such that
`‖P_i(exp (i Y') U) Y (c) - P_i(U) Y (c)‖` is at most
`(2 d)² (1 + E)² C L^{d-1} α Q_{K-i}''‖Y‖(c)`, `α = C_B s η L^{K-i}`, `U = exp (i Z₀)`. -/
theorem exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_layers_curlBall
    (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∃ CB ≥ 0, ∀ ε₀ E : ℝ, 0 < ε₀ →
      432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
      2 * ε₀ < stepCompareRadius ι A L → 2 * stepMajorantConst ι A L * ε₀ ≤ E →
      8 * Fintype.card ι * E ≤ (L : ℝ) ^ 4 →
      ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (Z₀ Y' : FineField ι A L N K) (s : ℝ), 0 < s → s ≤ r * ε₀ →
      (∀ l, ‖(Z₀ l : A)‖ ≤ η * (r * ε₀)) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p‖ ≤ η ^ 2 * (r * ε₀)) →
      (∀ l, ‖(Y' l : A)‖ ≤ η * s) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y' l : A)) p‖ ≤ η ^ 2 * s) →
      ∀ {i : ℕ}, i ≤ K →
      ∀ (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (k : ℕ → ℕ)
        (Ω : (n : ℕ) → ℕ → Finset (ι → ZMod (towerSize L N n))) (kf : ℕ)
        (Ωf : ℕ → Finset (ι → ZMod (towerSize L N K))),
      (∀ n ∈ Finset.Ico i K, k n ≤ n ∧
        n - Multiscale.layer (k n) (Ω n) (towerCorner L N n i c.site) ≤ i) →
      kf ≤ K →
      (∀ n ∈ Finset.Ico i K, ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι,
        towerIndex L N n i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        towerIndex L N n i (c'.site + Pi.single c'.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ∀ l : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
        torusBlockIndex L (towerSize L N n) l.site ∈
          ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
        torusBlockIndex L (towerSize L N n) (l.site + Pi.single l.dir 1) ∈
          ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
        K - Multiscale.layer kf Ωf (towerCorner L N K (n + 1) l.site) ≤ n + 1) →
      ∀ Y : FineField ι A L N K,
        ‖(towerBlockSumAverageNormalized contourFamily
            (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y') i Y c : A) -
            towerBlockSumAverageNormalized contourFamily
              (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) i Y c‖ ≤
          (2 * Fintype.card ι) ^ 2 * (1 + E) ^ 2 * C *
            ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) * (CB * s * (η * (L : ℝ) ^ (K - i))) *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
              blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) := by
  obtain ⟨r₁, hr₁, C, hC, CB, hCB, H⟩ :=
    exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_layers (ι := ι) (A := A) L hL
  obtain ⟨r₂, hr₂, H₂⟩ := exists_norm_plaquetteHolonomy_twistField_expUnitary_sub_one_le (ι := ι) A
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (min r₁ r₂) (1 / 16) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρdef ▸ lt_min (lt_min hr₁ hr₂) (by norm_num)
  have hρ₁ : ρ ≤ r₁ := hρdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hρ₂ : ρ ≤ r₂ := hρdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hρ16 : ρ ≤ 1 / 16 := hρdef ▸ min_le_right _ _
  refine ⟨ρ, hρ0, C, hC, CB, hCB, fun ε₀ E hε₀ hκ hsc hE hdE N _ hN hN' K η hη hσ Z₀ Y' s hs
    hsr hZl hZc hYl hYc i hiK c k Ω kf Ωf hb hkf hc Y ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  have hLK : (0 : ℝ) < (L : ℝ) ^ K := pow_pos hL0 K
  have hη1 : η ≤ 1 := le_trans (le_mul_of_one_le_left hη.le (one_le_pow₀ hL1)) hσ
  have hηK : η ≤ ((L : ℝ) ^ K)⁻¹ :=
    calc η = ((L : ℝ) ^ K)⁻¹ * ((L : ℝ) ^ K * η) := by
          rw [← mul_assoc, inv_mul_cancel₀ hLK.ne', one_mul]
      _ ≤ ((L : ℝ) ^ K)⁻¹ * 1 := mul_le_mul_of_nonneg_left hσ (inv_nonneg.2 hLK.le)
      _ = ((L : ℝ) ^ K)⁻¹ := mul_one _
  have hη2 : η ^ 2 ≤ (((L : ℝ) ^ K)⁻¹) ^ 2 := pow_le_pow_left₀ hη.le hηK 2
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hκ1 : 1 ≤ π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := by
    have h1 : (1 : ℝ) ≤ π * (Fintype.card ι + 1) := by nlinarith [Real.two_le_pi]
    exact one_le_mul_of_one_le_of_one_le h1 (by linarith)
  have hκ2 : 1 ≤ (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 := one_le_pow₀ hκ1
  have hε₀1 : ε₀ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hκ2 hε₀.le]
  have hρε : ρ * ε₀ ≤ ρ := mul_le_of_le_one_right hρ0.le hε₀1
  have hρε0 : 0 ≤ ρ * ε₀ := mul_nonneg hρ0.le hε₀.le
  have hρε₁ : ρ * ε₀ ≤ r₁ := hρε.trans hρ₁
  have hρε₂ : ρ * ε₀ ≤ r₂ := hρε.trans hρ₂
  have hρε16 : ρ * ε₀ ≤ 1 / 16 := hρε.trans hρ16
  have h4ρ : 4 * (ρ * ε₀) ≤ ε₀ := by nlinarith [mul_le_mul_of_nonneg_right hρ16 hε₀.le]
  have hκ' : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * (2 * (ρ * ε₀)) ≤
      1 / 3 :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hκ
  have hP1 : ∀ n, n ≤ K → ∀ (k' : ℕ) (Ω' : ℕ → Finset (ι → ZMod (towerSize L N n)))
      (x : ι → ZMod (towerSize L N n)), k' ≤ n →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N n)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
        (levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) n) p : unitary A) : A) -
          1‖ ≤ ε₀ / Multiscale.layerScale L k' Ω' x ^ 2 := by
    intro n hn k' Ω' x hk' p
    refine le_div_layerScale_sq_of_le_mul (by omega) Ω' x hk' hε₀.le ?_
    refine (norm_plaquetteHolonomy_levelFieldN_expUnitary_sub_one_le hL hN' hη hσ hρε0 hρε16
      hκ' Z₀ hZl hZc hn p).trans ?_
    exact mul_le_mul_of_nonneg_right h4ρ (sq_nonneg _)
  have hP2 : ∀ (x : ι → ZMod (towerSize L N K))
      (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι),
      ‖((plaquetteHolonomy (Pi.single · 1)
        (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y') p : unitary A) : A) - 1‖ ≤
        ε₀ / Multiscale.layerScale L kf Ωf x ^ 2 := by
    intro x p
    refine le_div_layerScale_sq_of_le_mul (by omega) Ωf x hkf hε₀.le ?_
    have h := H₂ (towerSize L N K) η hη.le hη1 Z₀ Y' (ρ * ε₀) hρε0 hρε₂ hZl hZc
      (fun l ↦ (hYl l).trans (mul_le_mul_of_nonneg_left hsr hη.le))
      (fun p ↦ (hYc p).trans (mul_le_mul_of_nonneg_left hsr (sq_nonneg η))) p
    refine h.trans ?_
    calc η ^ 2 * (4 * (ρ * ε₀)) ≤ (((L : ℝ) ^ K)⁻¹) ^ 2 * ε₀ :=
          mul_le_mul hη2 h4ρ (by linarith) (sq_nonneg _)
      _ = ε₀ * (((L : ℝ) ^ K)⁻¹) ^ 2 := mul_comm _ _
  exact H N hN hN' K η hη hσ Z₀ Y' s hs (hsr.trans hρε₁)
    (fun l ↦ (hZl l).trans (mul_le_mul_of_nonneg_left hρε₁ hη.le))
    (fun p ↦ (hZc p).trans (mul_le_mul_of_nonneg_left hρε₁ (sq_nonneg η))) hYl hYc hiK
    hε₀.le hκ hsc hE hdE c k Ω kf Ωf
    (fun n hn ↦ ⟨(hb n hn).1, (hb n hn).2, fun p _ ↦
      hP1 n (Finset.mem_Ico.1 hn).2.le (k n) (Ω n) _ (hb n hn).1 p⟩) hkf
    (fun n hn c' h₁ h₂ l h₃ h₄ ↦ ⟨hc n hn c' h₁ h₂ l h₃ h₄, fun p _ ↦ hP2 _ p⟩) Y

variable (L) in
/-- Said first: the objects are the carrier's normalised block-sum averages over the block average
(0.4) of CMP 109 with the contour family (a READING of the print's `Q_j(U)`), on HERMITIAN fields.
THEOREMS, certified on their statements and binders (the proof of the whole-torus form was read, the
layered one not). The printed statement is CMP 99b (3.81) (PDF p. 406): `|F_{2,j}(A) A′| ≤ O(1) α₁
Q″_j |A′|` on `Λ_j`, `F_{2,j}(A) = Q_j(U′U) − Q_j(U)`, `U′ = e^{iηA}`, for complex `A` with the
first inequality of (3.37) and `U` in the class (3.35), for `Mα₀`, `α₁` sufficiently small, with a
constant depending on `d` and `L` only. WEAKER THAN THAT STATEMENT, said first: (i) the background
is `exp (i Z₀)` with `Z₀` in the curl-aware ball of the WHOLE torus in one gauge (the print: a gauge
per cube); (ii) Hermitian `Z₀`, `Y′`, `Y`; the analyticity in `A` is not stated; (iii) the
perturbation `Y′` is in the curl-aware ball of the whole torus, with BOTH inequalities of (3.37) and
the plain curl (the print: the first inequality only, with the weight of each layer); (iv) the
radius is `r ε₀` for both fields; (v) `L^K η ≤ 1` and the two volume hypotheses; (vi) the constant
`(2d)² (1 + E)² C L^{d−1} C_B` depends on `d`, `L`, the colour algebra and `E`; (vii) the sum over
`n` of (3.81) is not stated; (viii) in the layered form the layers are arbitrary nested sets with
the layer hypotheses on the corners, not a domain sequence. The factor `C_B s η L^{K−i}` is the
print's `O(1) α₁` in its normalisation (by hand). BINDERS: `r`, `C`, `C_B` after the dimension type,
the algebra and `L` only; then `ε₀`, `E`, the volume, the depth, the spacing, the fields, `s`, the
link, the layers and `Y`. The plaquette premises of the reduction it rests on are discharged from
the curl-aware ball: (52) at the twisted field, and (53) for the averaged backgrounds in the form `2
α₀ L^{2j} η²`.

Said first: the objects are the carrier's normalised block-sum averages over the block average
(0.4) of CMP 109 (a READING of the print's `Q_j(U)` and `Ū^n`), on HERMITIAN fields. WHAT STAYS A
HYPOTHESIS: the background `Z₀` and the perturbation `Y'` in the curl-aware ball of the WHOLE
torus in one gauge, of radius `r ε₀` (CMP 99b (3.35), A.md:289, PDF p. 396, asks a gauge per cube;
(3.37), A.md:303, PDF p. 396, the covariant gradient: here the plain lattice curl, and BOTH
inequalities of (3.37), while the print's bound on `B_n`, B.md:317, PDF p. 406, asks the first
only); `L^K η ≤ 1` for the whole tower; the volume. The whole torus is one layer at every level.
The constants `C`, `C_B` are of `d`, `L` and the colour algebra; `K₀ = 1 + E`.

**CMP 99b (3.81) at `exp (i Y') exp (i Z₀)` on the curl-aware ball** (extract B.md:339, PDF
p. 17), with the bounds (143) (B.md:335) from the row bound (146) of CMP 98 (D.md:311) and the
plaquette bounds from (52)–(53) (B.md:113, B.md:125): for `L ≥ 2` there are `r > 0`, `C ≥ 0`,
`C_B ≥ 0`, chosen before `ε₀`, `E`, the volume, the depth, the spacing, the fields, `s`, `i`, `c`
and `Y`, such that `‖P_i(exp (i Y') U) Y (c) - P_i(U) Y (c)‖` is at most
`(2 d)² (1 + E)² C L^{d-1} α Q_{K-i}''‖Y‖(c)`, `α = C_B s η L^{K-i}`, `U = exp (i Z₀)`. -/
theorem exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_curlBall_rows
    (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∃ CB ≥ 0, ∀ ε₀ E : ℝ, 0 < ε₀ →
      432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
      2 * ε₀ < stepCompareRadius ι A L → 2 * stepMajorantConst ι A L * ε₀ ≤ E →
      8 * Fintype.card ι * E ≤ (L : ℝ) ^ 4 →
      ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (Z₀ Y' : FineField ι A L N K) (s : ℝ), 0 < s → s ≤ r * ε₀ →
      (∀ l, ‖(Z₀ l : A)‖ ≤ η * (r * ε₀)) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p‖ ≤ η ^ 2 * (r * ε₀)) →
      (∀ l, ‖(Y' l : A)‖ ≤ η * s) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y' l : A)) p‖ ≤ η ^ 2 * s) →
      ∀ {i : ℕ}, i ≤ K → ∀ (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
        (Y : FineField ι A L N K),
        ‖(towerBlockSumAverageNormalized contourFamily
            (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y') i Y c : A) -
            towerBlockSumAverageNormalized contourFamily
              (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) i Y c‖ ≤
          (2 * Fintype.card ι) ^ 2 * (1 + E) ^ 2 * C *
            ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) * (CB * s * (η * (L : ℝ) ^ (K - i))) *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
              blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) := by
  obtain ⟨r, hr, C, hC, CB, hCB, H⟩ :=
    exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_layers_curlBall
      (ι := ι) (A := A) L hL
  refine ⟨r, hr, C, hC, CB, hCB, fun ε₀ E hε₀ hκ hsc hE hdE N _ hN hN' K η hη hσ Z₀ Y' s hs
    hsr hZl hZc hYl hYc i hiK c Y ↦ ?_⟩
  have hlay : ∀ (M : ℕ) [NeZero M] (m : ℕ) (x : ι → ZMod M),
      Multiscale.layer m (fun _ ↦ (univ : Finset (ι → ZMod M))) x = m := by
    intro M _ m x
    exact Nat.findGreatest_eq (mem_univ x)
  exact H ε₀ E hε₀ hκ hsc hE hdE N hN hN' K η hη hσ Z₀ Y' s hs hsr hZl hZc hYl hYc hiK c
    (fun n ↦ n) (fun n _ ↦ univ) K (fun _ ↦ univ)
    (fun n _ ↦ ⟨le_rfl, (Nat.sub_eq_zero_of_le
      (hlay (towerSize L N n) n (towerCorner L N n i c.site)).ge).trans_le (Nat.zero_le i)⟩)
    le_rfl
    (fun n _ c' _ _ l _ _ ↦ (Nat.sub_eq_zero_of_le
      (hlay (towerSize L N K) K (towerCorner L N K (n + 1) l.site)).ge).trans_le
        (Nat.zero_le _)) Y

end Row

end LatticeGauge
