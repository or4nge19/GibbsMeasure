/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumCompare
public import GibbsMeasure.Model.LatticeGauge.GaugeAverageKernel

/-!
# The averaged backgrounds of the levels near a cell of a layer

On the tower of tori, near a fine site `c` whose cell has side `ℓ = L^j`, every level `i` with
`K - j ≤ i ≤ K` (`n = K - i` averaging steps, `n ≤ j`) is controlled by the plaquettes of the fine
field near `c` alone, at the scale of the cell. With `n = K - i`:
* the plaquettes of level `i` are within `2 ε₀ L^{-2(j-n)}` of `1`;
* in one gauge, the links of level `i` are within `C ε₀ L^{n-j}` of `1`, with `C` of `d` and of
  the radius parameter `s` only.

The object is the carrier's averaged field of the levels, `levelFieldN`: the composition of the
block average (0.4) of T. Bałaban, CMP 109 (1987), with the contour family, a READING of the
print's `Ū^n` (CMP 99 defines its operators over CMP 98 (1985), 17, (42)–(43)). The constants
depend on `d`, `L` and `s` only: every statement is for an arbitrary C⋆-algebra `A` in its own
norm, so no constant reads the colour algebra; no volume hypothesis is used beyond
`2 (s + 1) ≤ N` and `2 ((2 d + 3) L + 1) ≤ L N`, and no separation of the layers (the statements are
at one site).

The plaquette bounds are CMP 98 (1985), 17, (53) (extract B.md:125) and Proposition 1, localised to
a ball: the locality remark of CMP 98 after (53) (extract B.md:141) needs (52) only for the
plaquettes inside the union of the blocks of the four corners of
the plaquette, and the Lean region is LARGER. For the links: the link bound is the level bound of
CMP 99 (1985), 389, after (3.78) (extract B.md:319, `|B_n| < O(1) α₁ L^n ξ` for the averages
`Ũ′ⁿ = exp (i B_n)` of the PERTURBATION `U′` over a background `U` with (3.35)) AT THE TRIVIAL
DECOMPOSITION `U = 1`, `U′` the field in one gauge (by hand, in the carrier's reading of the
averages), with its hypothesis — the first inequality of (3.37) for that `U′`, at `α₁ = C ε₀` —
DERIVED here from the plaquette bound by the axial gauge; a decomposition with `U ≠ 1` is not
covered, and the gradient inequalities of (3.35) and (3.37) are neither assumed nor derived.

Against the print, said first:
* the hypothesis is the fine plaquette bound `ε₀ ℓ⁻²` on a ball of radius `R₁ ℓ` around `c`, with
  `R₁ = (d + 1) (3 s + 5 L + 2)`, and not CMP 99 (3.35) on the cubes of side `O(1) M L^j`; (3.35)
  implies it for `M` large, with `ε₀ = O(1) L² M α₀` at sites whose ball reaches the layer below; by
  hand (not compiled);
* the link bound is the level bound after (3.78) AT THE TRIVIAL DECOMPOSITION `U = 1` (above); a
  decomposition with `U ≠ 1` is not covered;
* the domain is a ball around `c`, which contains the two blocks of every level-`j` bond at the
  cell of `c` once `s ≥ 3 (d + 1)` (not compiled).

The constants depend on `d`, `L` and `s` only, not on the depth, `K`, `N` or the field.

* `norm_levelFieldN_sub_one_le_of_torusDist_of_near`: the links of the levels in a ball, from the
  plaquettes near the ball only (the local form of `norm_levelFieldN_sub_one_le_of_torusDist`, whose
  plaquette hypothesis is global);
* `norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul_of_near`: the plaquettes of the levels
  near a site, `2 L^{2(K-i)} a`, from the fine plaquettes within `(s + (5 d + 5) L + 2) L^j` of it;
* `exists_levelFieldN_gaugeTransform_sub_one_le_of_near`: the links of the levels in the axial
  gauge of the corner box of the ball (`exists_gaugeTransform_norm_sub_one_le_of_torusDist_le`);
* `Multiscale.exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer`: both bounds at
  the scale `ℓ(c) = L^{j(c)}` of the multiscale geometry (`layerScale`).
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L]
  [NeZero N]

/-- Said first: about the carrier's `levelFieldN` (the (0.4) block average of CMP 109 composed, a
READING of the print's `Ū^n` over CMP 98 (42)–(43)); NO PRINTED COUNTERPART as stated (CMP 98
Proposition 1 assumes every plaquette small, and this is its localisation to a ball); constants
as given, no colour-algebra dependence.

**The links of the levels in a ball, from the plaquettes near the ball** (T. Bałaban, CMP 98
(1985), 17, Proposition 1 with the straight transports, localised; the local form of
`norm_levelFieldN_sub_one_le_of_torusDist`, whose plaquette hypothesis is on all the plaquettes
of the levels). If the fine links within `ρ K` of the fine site `z₀` are within `b K` of `1`, the
plaquettes of level `j + 1` within `ρ (j + 1) + 2 (d + 1) L + 1` of the site of `z₀` are within
`δ (j + 1)` of `1`, `L ρ j + (d + 1) L ≤ ρ (j + 1)` and
`π / 2 (2 (d + 1) L)² δ (j + 1) + L b (j + 1) ≤ b j` for `i₀ ≤ j < K`, then every link of level
`i`, `i₀ ≤ i ≤ K`, within `ρ i` of the site of `z₀` is within `b i` of `1`. -/
theorem norm_levelFieldN_sub_one_le_of_torusDist_of_near
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N)
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (z₀ : ι → ZMod (towerSize L N K))
    {b δ ρ : ℕ → ℝ} {i₀ : ℕ} (hδ : ∀ j, i₀ ≤ j → j < K → 0 ≤ δ (j + 1))
    (hV : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, torusDist l.site z₀ ≤ ρ K →
      ‖((V l : unitary A) : A) - 1‖ ≤ b K)
    (hp : ∀ j, i₀ ≤ j → j < K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (j + 1))) ι,
      torusDist p.site (towerIndex L N K (j + 1) z₀) ≤
        ρ (j + 1) + (2 * (Fintype.card ι + 1) * L + 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K V (j + 1)) p : unitary A) : A) -
        1‖ ≤ δ (j + 1))
    (hρ : ∀ j, i₀ ≤ j → j < K → (L : ℝ) * ρ j + ((Fintype.card ι : ℝ) + 1) * L ≤ ρ (j + 1))
    (hb : ∀ j, i₀ ≤ j → j < K →
      π / 2 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ (j + 1)) + L * b (j + 1) ≤ b j)
    {i : ℕ} (hi₀ : i₀ ≤ i) (hiK : i ≤ K) (l : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hl : torusDist l.site (towerIndex L N K i z₀) ≤ ρ i) :
    ‖((levelFieldN A L N K V i l : unitary A) : A) - 1‖ ≤ b i := by
  suffices H : i₀ ≤ i → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      torusDist l.site (towerIndex L N K i z₀) ≤ ρ i →
      ‖((levelFieldN A L N K V i l : unitary A) : A) - 1‖ ≤ b i from H hi₀ l hl
  clear hl l hi₀
  induction hiK using Nat.decreasingInduction with
  | self =>
    intro _ l hl
    rw [towerIndex_self] at hl
    rw [levelFieldN_self]
    exact hV l hl
  | of_succ i hi ih =>
    intro hi₀ l hl
    have ih := ih (hi₀.trans (Nat.le_succ i))
    have hRM' : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * towerSize L N i :=
      hRM.trans (Nat.mul_le_mul_left L (le_towerSize i))
    have h1 := Abelian.torusDist_torusBlockCenter_le_mul (n := L) (N := towerSize L N i)
      (towerIndex L N K (i + 1) z₀) l.site
    rw [torusBlockIndex_towerIndex_succ (by omega), torusDist_comm _ l.site] at h1
    have h1' : torusDist (torusBlockCenter L (towerSize L N i) l.site)
        (towerIndex L N K (i + 1) z₀) ≤ _ := (torusDist_comm _ _).trans_le h1
    have h4 := hρ i hi₀ hi
    have h5 : (L : ℝ) * torusDist l.site (towerIndex L N K i z₀) ≤ L * ρ i :=
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg L)
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    rw [levelFieldN_succ V hi]
    refine (norm_torusBlockAverageMap_sub_one_le_of_near l (hδ i hi₀ hi) hRM'
      (fun p hp' ↦ hp i hi₀ hi p ?_) (fun l' hl' ↦ ih l' ?_)).trans (hb i hi₀ hi)
    · have h3 := torusDist_triangle p.site (torusBlockCenter L (towerSize L N i) l.site)
        (towerIndex L N K (i + 1) z₀)
      change torusDist (p.site : ι → ZMod (L * towerSize L N i))
        (towerIndex L N K (i + 1) z₀ : ι → ZMod (L * towerSize L N i)) ≤ _
      linarith
    · obtain ⟨k, hk, rfl⟩ := mem_pathLinks_replicate_true.1 hl'
      have h2 := Abelian.torusDist_add_nsmul_single_le
        (torusBlockCenter L (towerSize L N i) l.site) k l.dir
      have h3 := torusDist_triangle (torusBlockCenter L (towerSize L N i) l.site +
        k • (Pi.single l.dir 1 : ι → ZMod (L * towerSize L N i)))
        (torusBlockCenter L (towerSize L N i) l.site) (towerIndex L N K (i + 1) z₀)
      have hk' : (k : ℝ) ≤ L := by exact_mod_cast hk.le
      change torusDist (torusBlockCenter L (towerSize L N i) l.site +
        k • (Pi.single l.dir 1 : ι → ZMod (L * towerSize L N i))) (towerIndex L N K (i + 1) z₀) ≤ _
      linarith

/-- Said first: about the carrier's `levelFieldN` (a READING of the print's `Ū^n`, see the module
doc); the hypothesis is the fine plaquette bound on a ball of radius `(s + (5 d + 5) L + 2) L^j`
around `c`, in the place of CMP 99 (1985), 389, (3.35) on the cubes of side `O(1) M L^j` ((3.35)
implies it for `M` large, with `ε₀ = O(1) L² M α₀` at sites whose ball reaches the layer below; by
hand); the localisation is the locality remark of CMP 98 (1985), 17, after (53) (extract B.md:141),
and the Lean region is LARGER than the print's union of the
blocks of the four corners of the plaquette; the constant `2` does not depend on the colour algebra.

**The plaquettes of the levels near a site, at the scale of a cell** (T. Bałaban, CMP 98
(1985), 17, (53) and Proposition 1, localised to a ball:
`norm_plaquetteHolonomy_levelFieldN_sub_one_le` with the radii `X L^{i-(K-j)} - R₀`,
`X = s + (5 d + 5) L + 2`, `R₀ = (3 d + 3) L + 1`). Let `j ≤ K`, `L ≥ 2`,
`2 ((2 d + 3) L + 1) ≤ L N`, `L^{2j} a = ε₀` and `432 κ² ε₀ ≤ 1/3`
(`κ = π (d + 1) (2 d + 3)`). If the fine plaquettes within `(s + (5 d + 5) L + 2) L^j`
of `c` are within `a` of `1`, then every plaquette of level `i`, `K - j ≤ i ≤ K`, within
`s L^{i-(K-j)} + 2 (d + 1) L + 1` of the site of level `i` of `c` is within `2 L^{2(K-i)} a` of
`1`. -/
theorem norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul_of_near (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (c : ι → ZMod (towerSize L N K))
    {j : ℕ} (hjK : j ≤ K) {ε₀ a : ℝ} (ha : 0 ≤ a) (hLa : (L : ℝ) ^ (2 * j) * a = ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    {s : ℝ}
    (hp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ (s + (5 * Fintype.card ι + 5) * L + 2) * (L : ℝ) ^ j →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ a)
    {i : ℕ} (hji : K - j ≤ i) (hiK : i ≤ K) (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι)
    (hpi : torusDist p.site (towerIndex L N K i c) ≤
      s * (L : ℝ) ^ (i - (K - j)) + (2 * (Fintype.card ι + 1) * L + 1)) :
    ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K V i) p : unitary A) : A) - 1‖ ≤
      2 * ((L : ℝ) ^ (2 * (K - i)) * a) := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hκ1 : 1 ≤ π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := by
    have h1 : (1 : ℝ) ≤ π * (Fintype.card ι + 1) := by nlinarith [Real.two_le_pi]
    exact one_le_mul_of_one_le_of_one_le h1 (by linarith)
  have hC0 : (0 : ℝ) ≤ 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 := by
    positivity
  have key : ∀ m, m ≤ j → (L : ℝ) ^ (2 * m) * a ≤ ε₀ := fun m hm ↦ by
    rw [← hLa]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) ha
  have hR0 : (0 : ℝ) ≤ (3 * Fintype.card ι + 3) * L + 1 := by positivity
  have hQ0 : (0 : ℝ) ≤ 2 * (Fintype.card ι + 1) * L + 1 := by positivity
  refine (norm_plaquetteHolonomy_levelFieldN_sub_one_le hN V c
    (r := fun i ↦ (s + 2 * (Fintype.card ι + 1) * L + 1 + ((3 * Fintype.card ι + 3) * L + 1)) *
      (L : ℝ) ^ (i - (K - j)) - ((3 * Fintype.card ι + 3) * L + 1)) (i₀ := K - j)
    (fun p hp' ↦ hp p (hp'.trans ?_)) (fun i hi hiK ↦ ?_)
    (fun i hi hiK ↦ mul_iterate_sq_add_le_one hLR hκ1 hC ha (key _ (by omega))) hji hiK p
    ?_).trans (iterate_sq_add_le_two_mul hLR hC0 hC ha (key _ (by omega)))
  · rw [show K - (K - j) = j by omega]
    have e : (s + 2 * (Fintype.card ι + 1) * L + 1 + ((3 * Fintype.card ι + 3) * L + 1)) *
        (L : ℝ) ^ j = (s + (5 * Fintype.card ι + 5) * L + 2) * (L : ℝ) ^ j := by ring
    linarith
  · rw [show i + 1 - (K - j) = (i - (K - j)) + 1 by omega, pow_succ]
    have hP : 0 ≤ (L : ℝ) ^ (i - (K - j)) := by positivity
    have h2 := mul_le_mul_of_nonneg_right hLR hR0
    linarith
  · have hP1 : (1 : ℝ) ≤ (L : ℝ) ^ (i - (K - j)) := one_le_pow₀ hL1
    linarith [mul_le_mul_of_nonneg_left hP1 hQ0, mul_le_mul_of_nonneg_left hP1 hR0]

/-- Said first: about the carrier's `levelFieldN` (a READING of the print's `Ū^n`, see the module
doc); the hypothesis is the fine plaquette bound on a ball of radius `(d + 1) (3 s + 5 L + 2) L^j`
around `c`, in the place of CMP 99 (1985), 389, (3.35); the link bound is the level bound of CMP 99
(1985), 389, after (3.78) (extract B.md:319, `|B_n| < O(1) α₁ L^n ξ` for the averages
`Ũ′ⁿ = exp (i B_n)` of the PERTURBATION `U′` over a background `U` with (3.35)) AT THE TRIVIAL
DECOMPOSITION `U = 1`, `U′` the field in one gauge (by hand, in the carrier's reading of the
averages), with its hypothesis — the first inequality of (3.37) for that `U′`, at `α₁ = C ε₀` —
DERIVED here from the plaquette bound by the axial gauge; a decomposition with `U ≠ 1` is not
covered, and the gradient inequalities of (3.35) and (3.37) are neither assumed nor derived; the
constants depend on `d` and `s` only, not on the colour algebra.

**The links of the levels near a site, at the scale of a cell, in one gauge** (T. Bałaban,
CMP 98 (1985), 17, Propositions 1–2 localised to a ball; the level bound of CMP 99 (1985), 389,
after (3.78) at the trivial decomposition `U = 1`). Let `j ≤ K`, `L ≥ 2`,
`2 ((2 d + 3) L + 1) ≤ L N`, `L^{2j} a = ε₀`, `432 κ² ε₀ ≤ 1/3` and `2 (s + 1) ≤ N`. If the fine
plaquettes within `(d + 1) (3 s + 5 L + 2) L^j` of `c` are within `a` of `1`, there is one gauge
`u` (the axial gauge of the corner box of the ball of radius `R = s L^j` around `c`) in which every
link of level `i`, `K - j ≤ i ≤ K`, within `s L^{i-(K-j)} - 2 (d + 1)` of the site of level `i`
of `c` is within `L^{K-i} d (2 R + 2) a + 8 π (d + 1)² L^{2(K-i)} a` of `1`. -/
theorem exists_levelFieldN_gaugeTransform_sub_one_le_of_near (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (c : ι → ZMod (towerSize L N K))
    {j : ℕ} (hjK : j ≤ K) {ε₀ a : ℝ} (ha : 0 ≤ a) (hLa : (L : ℝ) ^ (2 * j) * a = ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    {s : ℕ} (hs : 2 * (s + 1) ≤ N)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ (Fintype.card ι + 1) * (3 * s + 5 * L + 2) * (L : ℝ) ^ j →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ a) :
    ∃ u : (ι → ZMod (towerSize L N K)) → unitary A,
      ∀ i, K - j ≤ i → i ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        torusDist l.site (towerIndex L N K i c) ≤
          s * (L : ℝ) ^ (i - (K - j)) - 2 * (Fintype.card ι + 1) →
        ‖((levelFieldN A L N K (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u V) i l : unitary A) : A) - 1‖ ≤
          (L : ℝ) ^ (K - i) * (Fintype.card ι * (2 * ((s * L ^ j : ℕ) : ℝ) + 2) * a) +
            2 * (4 * π * (Fintype.card ι + 1) ^ 2) * ((L : ℝ) ^ (2 * (K - i)) * a) := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hLn : 0 < L := NeZero.pos L
  have hPj : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ hL1
  have hR : 2 * (s * L ^ j) + 2 ≤ towerSize L N K := by
    rw [towerSize_eq]
    have h1 : L ^ j ≤ L ^ K := Nat.pow_le_pow_right hLn hjK
    have h2 : 1 ≤ L ^ j := Nat.one_le_pow _ _ hLn
    calc 2 * (s * L ^ j) + 2 ≤ 2 * (s + 1) * L ^ j := by nlinarith
      _ ≤ N * L ^ j := Nat.mul_le_mul_right _ hs
      _ ≤ N * L ^ K := Nat.mul_le_mul_left _ h1
      _ = L ^ K * N := mul_comm _ _
  have hcorner : torusDist (fun ν ↦ c ν - ((s * L ^ j : ℕ) : ZMod (towerSize L N K))) c ≤
      Fintype.card ι * ((s * L ^ j : ℕ) : ℝ) := by
    have h := Abelian.torusDist_add_intCast_le c (fun _ ↦ -((s * L ^ j : ℕ) : ℤ))
    convert h using 2
    · funext ν
      simp [sub_eq_add_neg]
    · simp
  have hbox : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      p.InCornerBox (fun ν ↦ c ν - ((s * L ^ j : ℕ) : ZMod (towerSize L N K)))
        (2 * (s * L ^ j) + 2) →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ a := fun p hp' ↦ by
    refine hp p ?_
    have h1 := Multiscale.torusDist_site_le_of_inCornerBox hp'
    have h3 := torusDist_triangle p.site
      (fun ν ↦ c ν - ((s * L ^ j : ℕ) : ZMod (towerSize L N K))) c
    have h2 := hcorner
    generalize (fun ν ↦ c ν - ((s * L ^ j : ℕ) : ZMod (towerSize L N K))) = z at h1 h2 h3
    push_cast at h1 h2
    have hx : (0 : ℝ) ≤ (5 * L * (Fintype.card ι + 1) + 3 * s) * (L : ℝ) ^ j := by positivity
    have hy : 2 * (Fintype.card ι : ℝ) + 2 ≤ (2 * Fintype.card ι + 2) * (L : ℝ) ^ j := by
      nlinarith
    linarith
  obtain ⟨u, hu⟩ := exists_gaugeTransform_norm_sub_one_le_of_torusDist_le hR ha hbox
  refine ⟨u, fun i hji hiK l hl ↦ ?_⟩
  have hN' : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N := le_trans (by nlinarith) hN
  refine norm_levelFieldN_sub_one_le_of_torusDist_of_near hN' _ c
    (b := fun i ↦ (L : ℝ) ^ (K - i) * (Fintype.card ι * (2 * ((s * L ^ j : ℕ) : ℝ) + 2) * a) +
      2 * (4 * π * (Fintype.card ι + 1) ^ 2) * ((L : ℝ) ^ (2 * (K - i)) * a))
    (δ := fun i ↦ 2 * ((L : ℝ) ^ (2 * (K - i)) * a))
    (ρ := fun i ↦ (s : ℝ) * (L : ℝ) ^ (i - (K - j)) - 2 * (Fintype.card ι + 1))
    (i₀ := K - j) (fun _ _ _ ↦ by positivity) ?_ ?_ ?_ ?_ hji hiK l hl
  · intro l' hl'
    refine (hu l' (hl'.trans ?_)).trans ?_
    · rw [show K - (K - j) = j by omega]
      push_cast
      linarith
    · simp only [Nat.sub_self, pow_zero, one_mul, mul_zero]
      have : (0 : ℝ) ≤ 2 * (4 * π * (Fintype.card ι + 1) ^ 2) * a := by positivity
      linarith
  · intro j' hj' hj'K p hpd
    rw [levelFieldN_gaugeTransform u V (by omega), norm_plaquetteHolonomy_gaugeTransform_sub_one]
    refine norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul_of_near hL hN V c hjK ha hLa hC
      (s := (s : ℝ)) (fun p' hp'' ↦ hp p' (hp''.trans ?_)) (by omega) (by omega) p ?_
    · have hz : (0 : ℝ) ≤ (3 * Fintype.card ι * s + 2 * s + 2 * Fintype.card ι) * (L : ℝ) ^ j := by
        positivity
      linarith
    · linarith
  · intro j' hj' hj'K
    rw [show j' + 1 - (K - j) = (j' - (K - j)) + 1 by omega, pow_succ]
    have h2 := mul_le_mul_of_nonneg_left hLR (by positivity : (0 : ℝ) ≤ Fintype.card ι + 1)
    linarith
  · intro i hti hiK
    rw [show K - i = K - (i + 1) + 1 by omega]
    have hX0 : 0 ≤ (L : ℝ) ^ (2 * (K - (i + 1))) * a := by positivity
    have e2 : π / 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 *
        (2 * ((L : ℝ) ^ (2 * (K - (i + 1))) * a)) =
        4 * π * (Fintype.card ι + 1) ^ 2 * ((L : ℝ) ^ 2 * ((L : ℝ) ^ (2 * (K - (i + 1))) * a)) := by
      push_cast
      ring
    have e3 : (L : ℝ) ^ (2 * (K - (i + 1) + 1)) * a =
        (L : ℝ) ^ 2 * ((L : ℝ) ^ (2 * (K - (i + 1))) * a) := by ring
    have hC₁ : (0 : ℝ) ≤ 4 * π * (Fintype.card ι + 1) ^ 2 := by positivity
    have e4 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLR (mul_nonneg hC₁ hX0)) hL0
    have eA : π / 2 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 *
        (2 * ((L : ℝ) ^ (2 * (K - (i + 1))) * a))) =
        4 * π * (Fintype.card ι + 1) ^ 2 * ((L : ℝ) ^ 2 * ((L : ℝ) ^ (2 * (K - (i + 1))) * a)) := by
      rw [← mul_assoc]
      exact e2
    rw [e3, pow_succ (L : ℝ) (K - (i + 1))]
    linarith

namespace Multiscale

/-- Said first: about the carrier's `levelFieldN` (the (0.4) block average of CMP 109 composed, a
READING of the print's `Ū^n` over CMP 98 (42)–(43)); the constants depend on `d` and `s` only (no
colour-algebra dependence, no separation of the layers: the statement is at one site, of any layer);
the hypothesis is the fine plaquette bound `ε₀ ℓ(c)⁻²` on the ball of radius
`(d + 1) (3 s + 5 L + 2) ℓ(c)` around `c`, in the place of CMP 99 (1985), 389, (3.35); the link
bound is the level bound of CMP 99 (1985), 389, after (3.78) (extract B.md:319,
`|B_n| < O(1) α₁ L^n ξ` for the averages `Ũ′ⁿ = exp (i B_n)` of the PERTURBATION `U′` over a
background `U` with (3.35)) AT THE TRIVIAL DECOMPOSITION `U = 1`, `U′` the field in one gauge (by
hand, in the carrier's reading of the averages), with its hypothesis — the first inequality of
(3.37) for that `U′`, at `α₁ = C ε₀` — DERIVED here from the plaquette bound by the axial gauge; a
decomposition with `U ≠ 1` is not covered, and the gradient inequalities of (3.35) and (3.37) are
neither assumed nor derived; the domain is the ball of radius `s L^{i-(K-j)} - 2 (d + 1)` around the
site of level `i` of `c`.

**The averaged backgrounds of the levels near a cell of a layer** (the level bound of T. Bałaban,
CMP 99 (1985), 389, after (3.78) at the trivial decomposition `U = 1`, extract B.md:317–319,
`|B_n| < O(1) α₁ L^n ξ`, `ξ = L^{-j}`, and CMP 98 (1985), 17, (53), extract B.md:125, at the scale
of the multiscale geometry).

Let `j = j(c)` be the layer of the fine site `c`, `ℓ(c) = L^j` (`layerScale`), `k ≤ K`, `L ≥ 2`,
`2 ((2 d + 3) L + 1) ≤ L N`, `432 κ² ε₀ ≤ 1/3` (`κ = π (d + 1) (2 d + 3)`), `0 ≤ ε₀` and
`2 (s + 1) ≤ N`. Then for every level `i`, `K - j ≤ i ≤ K` (`n = K - i ≤ j` averaging steps):
* every plaquette of level `i` within `s L^{i-(K-j)} + 2 (d + 1) L + 1` of the site of level `i`
  of `c` is within `2 ε₀ (L^{K-i} / ℓ(c))² = 2 ε₀ L^{-2(j-n)}` of `1`;
* in one gauge `u`, every link of level `i` within `s L^{i-(K-j)} - 2 (d + 1)` of that site is
  within `(2 d (s + 1) + 8 π (d + 1)²) ε₀ L^{K-i} / ℓ(c) = C ε₀ L^{n-j}` of `1`.
The constants depend on `d` and `s` only. -/
theorem exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {k : ℕ} (hkK : k ≤ K)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    {s : ℕ} (hs : 2 * (s + 1) ≤ N) (c : ι → ZMod (towerSize L N K))
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ (Fintype.card ι + 1) * (3 * s + 5 * L + 2) * layerScale L k Ω c →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω c ^ 2) :
    (∀ i, K - layer k Ω c ≤ i → i ≤ K →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι,
      torusDist p.site (towerIndex L N K i c) ≤
        s * (L : ℝ) ^ (i - (K - layer k Ω c)) + (2 * (Fintype.card ι + 1) * L + 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K V i) p : unitary A) : A) - 1‖ ≤
        2 * ε₀ * ((L : ℝ) ^ (K - i) / layerScale L k Ω c) ^ 2) ∧
    ∃ u : (ι → ZMod (towerSize L N K)) → unitary A,
      ∀ i, K - layer k Ω c ≤ i → i ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        torusDist l.site (towerIndex L N K i c) ≤
          s * (L : ℝ) ^ (i - (K - layer k Ω c)) - 2 * (Fintype.card ι + 1) →
        ‖((levelFieldN A L N K (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u V) i l : unitary A) : A) - 1‖ ≤
          (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ *
            ((L : ℝ) ^ (K - i) / layerScale L k Ω c) := by
  have hjK : layer k Ω c ≤ K := (layer_le k Ω c).trans hkK
  have hscale : layerScale L k Ω c = (L : ℝ) ^ layer k Ω c := rfl
  rw [hscale] at hU ⊢
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hℓ1 : (1 : ℝ) ≤ (L : ℝ) ^ layer k Ω c := one_le_pow₀ hL1
  have hℓ0 : (0 : ℝ) < (L : ℝ) ^ layer k Ω c := by linarith
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hℓne : (L : ℝ) ^ layer k Ω c ≠ 0 := hℓ0.ne'
  have ha : 0 ≤ ε₀ / ((L : ℝ) ^ layer k Ω c) ^ 2 := by positivity
  have hLa : (L : ℝ) ^ (2 * layer k Ω c) * (ε₀ / ((L : ℝ) ^ layer k Ω c) ^ 2) = ε₀ := by
    rw [mul_comm 2 (layer k Ω c), pow_mul]
    field_simp
  have hp' : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ (s + (5 * Fintype.card ι + 5) * L + 2) * (L : ℝ) ^ layer k Ω c →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤
        ε₀ / ((L : ℝ) ^ layer k Ω c) ^ 2 := fun p hp ↦ hU p (hp.trans (by
    have hz : (0 : ℝ) ≤ (3 * Fintype.card ι * s + 2 * s + 2 * Fintype.card ι) *
        (L : ℝ) ^ layer k Ω c := by positivity
    linarith))
  refine ⟨fun i hi hiK p hp ↦ ?_, ?_⟩
  · refine (norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul_of_near hL hN V c hjK ha hLa
      hC (s := (s : ℝ)) hp' hi hiK p hp).trans (le_of_eq ?_)
    rw [mul_comm 2 (K - i), pow_mul, div_pow]
    ring
  · obtain ⟨u, hu⟩ := exists_levelFieldN_gaugeTransform_sub_one_le_of_near hL hN V c hjK ha hLa hC
      hs hU
    refine ⟨u, fun i hi hiK l hl ↦ (hu i hi hiK l hl).trans ?_⟩
    have hP0 : (0 : ℝ) ≤ (L : ℝ) ^ (K - i) := by positivity
    have hP : (L : ℝ) ^ (K - i) ≤ (L : ℝ) ^ layer k Ω c := pow_le_pow_right₀ hL1 (by omega)
    have e1 : (L : ℝ) ^ (2 * (K - i)) = ((L : ℝ) ^ (K - i)) ^ 2 := by
      rw [mul_comm 2 (K - i), pow_mul]
    have e2 : ((s * L ^ layer k Ω c : ℕ) : ℝ) = s * (L : ℝ) ^ layer k Ω c := by push_cast; ring
    rw [e1, e2]
    have e : (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ *
          ((L : ℝ) ^ (K - i) / (L : ℝ) ^ layer k Ω c) -
        ((L : ℝ) ^ (K - i) * (Fintype.card ι * (2 * (s * (L : ℝ) ^ layer k Ω c) + 2) *
            (ε₀ / ((L : ℝ) ^ layer k Ω c) ^ 2)) +
          2 * (4 * π * (Fintype.card ι + 1) ^ 2) *
            (((L : ℝ) ^ (K - i)) ^ 2 * (ε₀ / ((L : ℝ) ^ layer k Ω c) ^ 2))) =
        ε₀ * (L : ℝ) ^ (K - i) * (2 * Fintype.card ι * ((L : ℝ) ^ layer k Ω c - 1) +
          2 * (4 * π * (Fintype.card ι + 1) ^ 2) * ((L : ℝ) ^ layer k Ω c - (L : ℝ) ^ (K - i))) /
          ((L : ℝ) ^ layer k Ω c) ^ 2 := by
      field_simp
      ring
    have h4 : (0 : ℝ) ≤ 2 * (4 * π * (Fintype.card ι + 1) ^ 2) := by positivity
    have h5 : 0 ≤ 2 * (Fintype.card ι : ℝ) * ((L : ℝ) ^ layer k Ω c - 1) :=
      mul_nonneg (by positivity) (by linarith)
    have h6 : 0 ≤ 2 * (4 * π * (Fintype.card ι + 1) ^ 2) *
        ((L : ℝ) ^ layer k Ω c - (L : ℝ) ^ (K - i)) := mul_nonneg h4 (by linarith)
    have key := div_nonneg (mul_nonneg (mul_nonneg hε₀ hP0) (add_nonneg h5 h6))
      (by positivity : (0 : ℝ) ≤ ((L : ℝ) ^ layer k Ω c) ^ 2)
    linarith

end Multiscale

end LatticeGauge
