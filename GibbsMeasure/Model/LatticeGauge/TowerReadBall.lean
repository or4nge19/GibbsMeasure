/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistCubeRegion
public import GibbsMeasure.Model.LatticeGauge.CurvatureFrame
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowChain

/-!
# Read-closed balls along the tower, and the cube of a link

Said first: geometry of the carrier's tower of tori (the periodic `ℓ¹` distance `torusDist`, the
sites `towerIndex` of a fine site at the levels, the fine corners `towerCorner`), and the reading
of one block average (0.4) of CMP 109 (`blockAverageReadLinks`). CMP 99b (3.35) (extract
A.md:281–291, PDF p. 396) defines the class of cubes through the domains of the print: "For each
cube □ of this class there exists a unique index `j`, `0 ≤ j ≤ k`, such that
`□ ⊂ B^j(Λ_j) ∪ B^{j+1}(Λ_{j+1})`, `□ ∩ B^j(Λ_j) ≠ ∅`, and □ is a union of several big blocks of
the lattice `T_{L^{-j}}`, which implies that its size in the lattice `T_η` is `O(1) M L^j η`. Here
`O(1)` will mean a number `≥ 10`." The carrier's domains are `IsDomainSequence` (DomainSequence)
and its cover of cubes `𝒟` (`coverCentres`, DomainCubePartition: CMP 96 p. 229 and CMP 99b §C,
cubes of side `2 M L^j` centred on the grid `M L^j ℤ^ι`); the statements below do not use them:
the cube is read here as a FINE BALL around the fine corner of a link, and that a cube of the class
of (3.35) (or of `𝒟`) contains this ball is THE HYPOTHESIS of every statement below (their gauge and
field hypotheses are asked on the ball); it is not derived. The print's layer `j` is the carrier's
level `K - j` (spacing `L^j η`).

* `torusDist_towerIndex_succ_le_of_mem_blockAverageReadLinks_of_le`: one reading step for any
  radii with `L r_j + (3 d + 2) L ≤ r_{j+1}` (CurvatureFrame's fixed radii, generalised);
* `towerIndexBall_mem_of_mem_blockAverageReadLinks`: **the balls `S_j` of radii `r_j` around the
  sites of level `j` of a fine site, from a level `i` on, are a read-closed family** (the
  hypothesis of `levelFieldN_apply_congr`; one statement for a cone of BAL-RG and a cube here);
* `towerIndexBall_mem_of_torusDist_torusBlockCenter_le`: the balls of sites are closed under one
  reading step of the log tower (the regions of `ComplexTowerRegion`) when
  `L r_j + (3 d + 3) L + 2 ≤ r_{j+1}`;
* `towerIndex_towerCorner_of_le`, `towerIndexBall_mem_of_mem_cone`,
  `towerIndex_succ_mem_of_torusBlockIndex_mem`, `torusDist_le_of_mem_pathLinks_plaquetteWord`:
  the cone of a link of level `i` at every level, the links of the next level of the cone and the
  links of the plaquettes of the balls of radius `ρ σ` (`σ ≤ L^{n-i}`, the layer of the corner)
  lie in the balls around the fine corner of the link;
* `towerRadius_spec`: the closed radii `(a₀ + q) L^{j-i} - q`, `q = c / (L - 1)`, grow as
  `L r_j + c = r_{j+1}` and are at least `a₀ L^{j-i}`;
* `exists_norm_levelFieldN_twistField_sub_le_of_ballGauge`: the bound on `B_n` on the balls with
  the gauge and the fields asked on the fine ball only;
* `exists_norm_levelFieldN_twistField_sub_le_of_coneBallGauge`: **the bound on `B_n` on the
  cone of a link `c` of level `i` at every level, with the gauge of (3.35) and the fields asked on
  the fine ball of radius `(d + 1 + q) L^{K-i} - q` around the fine corner of `c` only**,
  `q = ((3 d + 3) L + 2) / (L - 1)`: a cube of index `K - i` of the print (side
  `O(1) M L^{K-i}` fine spacings) contains this ball when `O(1) M ≥ 2 (d + 1 + q) + 2` and the
  corner lies deep enough in it.
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Balls

variable {L : ℕ} [NeZero L]

/-- Said first: geometry of the carrier's tower of tori (no printed counterpart).

**One reading step, for any radii**: if the coarse link `c` of level `j` lies within `r_j` of the
site of level `j` of the fine site `x` and `L r_j + (3 d + 2) L ≤ r_{j+1}`, the links read by the
block average on `c` lie within `r_{j+1}` of the site of level `j + 1` of `x` (one block average
reads within `2 (d + 1) L` of the centre of the block of `c`, and a block centre is within `d L`
of every site of its block). -/
theorem torusDist_towerIndex_succ_le_of_mem_blockAverageReadLinks_of_le {N K : ℕ} [NeZero N]
    (x : ι → ZMod (towerSize L N K)) {r : ℕ → ℝ} {j : ℕ} (hj : j < K)
    (hr : L * r j + (3 * Fintype.card ι + 2) * L ≤ r (j + 1))
    {c : LatticeLink (ι → ZMod (towerSize L N j)) ι}
    (hc : torusDist c.site (towerIndex L N K j x) ≤ r j)
    {l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι}
    (hl : l ∈ blockAverageReadLinks L (towerSize L N j) c) :
    torusDist l.site (towerIndex L N K (j + 1) x) ≤ r (j + 1) := by
  change torusDist (M := L * towerSize L N j) l.site (towerIndex L N K (j + 1) x) ≤ _
  have h₁ := LargeField.torusDist_site_le_of_mem_blockAverageReadLinks hl
  have h₂ := torusDist_torusBlockCenter_le (L := L) (N := towerSize L N j) c.site
    (towerIndex L N K j x)
  have h₃ := Abelian.torusDist_torusBlockCenter_le (L := L) (N := towerSize L N j)
    (towerIndex L N K (j + 1) x)
  rw [torusBlockIndex_towerIndex_succ hj x] at h₃
  have h₃' := (torusDist_comm (M := L * towerSize L N j)
    (torusBlockCenter L (towerSize L N j) (towerIndex L N K j x))
    (towerIndex L N K (j + 1) x)).trans_le h₃
  have h₄ := torusDist_triangle (M := L * towerSize L N j) l.site
    (torusBlockCenter L (towerSize L N j) c.site) (towerIndex L N K (j + 1) x)
  have h₅ := torusDist_triangle (M := L * towerSize L N j)
    (torusBlockCenter L (towerSize L N j) c.site)
    (torusBlockCenter L (towerSize L N j) (towerIndex L N K j x)) (towerIndex L N K (j + 1) x)
  have h₆ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) L)
  linarith

/-- Said first: geometry of the carrier's tower of tori (no printed counterpart).

**The balls around the sites of a fine site are a read-closed family**: for radii with
`L r_j + (3 d + 2) L ≤ r_{j+1}` from the level `i` on, the family
`S_j = {l | i ≤ j ∧ torusDist l.site (towerIndex K j x) ≤ r_j}` (empty below `i`) is closed under
the reading of one block average: the hypothesis of `levelFieldN_apply_congr`. -/
theorem towerIndexBall_mem_of_mem_blockAverageReadLinks {N K : ℕ} [NeZero N]
    (x : ι → ZMod (towerSize L N K)) (i : ℕ) {r : ℕ → ℝ}
    (hr : ∀ j, i ≤ j → j < K → L * r j + (3 * Fintype.card ι + 2) * L ≤ r (j + 1)) :
    ∀ j < K, ∀ c ∈ {c : LatticeLink (ι → ZMod (towerSize L N j)) ι |
        i ≤ j ∧ torusDist c.site (towerIndex L N K j x) ≤ r j},
      ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c,
        l ∈ {l : LatticeLink (ι → ZMod (towerSize L N (j + 1))) ι |
          i ≤ j + 1 ∧ torusDist l.site (towerIndex L N K (j + 1) x) ≤ r (j + 1)} :=
  fun j hj _ hc _ hl ↦ ⟨hc.1.trans (Nat.le_succ j),
    torusDist_towerIndex_succ_le_of_mem_blockAverageReadLinks_of_le x hj (hr j hc.1 hj) hc.2 hl⟩

omit [LinearOrder ι] in
/-- Said first: geometry of the carrier's tower of tori (no printed counterpart).

**The balls of sites are closed under one reading step of the log tower**: for radii with
`L r_j + (3 d + 3) L + 2 ≤ r_{j+1}` from the level `i` on, the sites within
`R + 2` (`R = coarsePlaquetteRadius = 2 d L + 3 L`) of the centre of the block of a site of the
ball of level `j` lie in the ball of level `j + 1`: the hypothesis on the regions of
`ComplexTowerRegion`. -/
theorem towerIndexBall_mem_of_torusDist_torusBlockCenter_le {N K : ℕ} [NeZero N]
    (x : ι → ZMod (towerSize L N K)) (i : ℕ) {r : ℕ → ℝ}
    (hr : ∀ j, i ≤ j → j < K → L * r j + ((3 * Fintype.card ι + 3) * L + 2) ≤ r (j + 1)) :
    ∀ j < K, ∀ y ∈ {y : ι → ZMod (towerSize L N j) |
        i ≤ j ∧ torusDist y (towerIndex L N K j x) ≤ r j},
      ∀ z : ι → ZMod (towerSize L N (j + 1)),
        torusDist z (torusBlockCenter L (towerSize L N j) y) ≤ coarsePlaquetteRadius ι L + 2 →
        z ∈ {z : ι → ZMod (towerSize L N (j + 1)) |
          i ≤ j + 1 ∧ torusDist z (towerIndex L N K (j + 1) x) ≤ r (j + 1)} := by
  intro j hj y hy z hz
  refine ⟨hy.1.trans (Nat.le_succ j), ?_⟩
  change torusDist (M := L * towerSize L N j) z (towerIndex L N K (j + 1) x) ≤ _
  have h₂ := torusDist_torusBlockCenter_le (L := L) (N := towerSize L N j) y
    (towerIndex L N K j x)
  have h₃ := Abelian.torusDist_torusBlockCenter_le (L := L) (N := towerSize L N j)
    (towerIndex L N K (j + 1) x)
  rw [torusBlockIndex_towerIndex_succ hj x] at h₃
  have h₃' := (torusDist_comm (M := L * towerSize L N j)
    (torusBlockCenter L (towerSize L N j) (towerIndex L N K j x))
    (towerIndex L N K (j + 1) x)).trans_le h₃
  have h₄ := torusDist_triangle (M := L * towerSize L N j) z
    (torusBlockCenter L (towerSize L N j) y) (towerIndex L N K (j + 1) x)
  have h₅ := torusDist_triangle (M := L * towerSize L N j)
    (torusBlockCenter L (towerSize L N j) y)
    (torusBlockCenter L (towerSize L N j) (towerIndex L N K j x)) (towerIndex L N K (j + 1) x)
  have h₆ := mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg (α := ℝ) L)
  have h₇ := hr j hy.1 hj
  have hR : ((coarsePlaquetteRadius ι L : ℕ) : ℝ) = 2 * Fintype.card ι * L + 3 * L := by
    unfold coarsePlaquetteRadius
    push_cast
    try ring
  rw [hR] at hz
  change torusDist (M := L * towerSize L N j) z (torusBlockCenter L (towerSize L N j) y) ≤ _ at hz
  linarith

omit [Fintype ι] [LinearOrder ι] in
/-- Said first: geometry of the carrier's tower of tori (no printed counterpart).

**The corner of a site at an intermediate level**: for `i ≤ n ≤ K`, the site of level `n` of the
fine corner of a site `s` of level `i` is the corner of `s` at the level `n`. -/
theorem towerIndex_towerCorner_of_le {N K : ℕ} [NeZero N] {i n : ℕ} (hin : i ≤ n) (hnK : n ≤ K)
    (s : ι → ZMod (towerSize L N i)) :
    towerIndex L N K n (towerCorner L N K i s) = towerCorner L N n i s := by
  funext ν
  change (((towerCorner L N K i s ν).val / L ^ (K - n) : ℕ) : ZMod (towerSize L N n)) =
    (((s ν).val * L ^ (n - i) : ℕ) : ZMod (towerSize L N n))
  rw [val_towerCorner (hin.trans hnK), show K - i = (n - i) + (K - n) by omega, pow_add,
    ← mul_assoc, Nat.mul_div_cancel _ (pow_pos (NeZero.pos L) _)]

/-- Said first: geometry of the carrier's tower of tori (no printed counterpart).

**The cone of a link lies in the balls around its fine corner**: if the radii are at least
`(d + 1) L^{n-i} - d` at the levels `n ≥ i`, every site of level `n ∈ [i, K]` whose site of level
`i` is an end point of the link `c` of level `i` lies in the ball of level `n` around the fine
corner of `c` (`torusDist_towerIndex_towerCorner_le_of_mem`). -/
theorem towerIndexBall_mem_of_mem_cone {N K : ℕ} [NeZero N] {i : ℕ}
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) {r : ℕ → ℝ}
    (hr : ∀ n, i ≤ n → n ≤ K →
      (Fintype.card ι + 1) * (L : ℝ) ^ (n - i) - Fintype.card ι ≤ r n)
    {n : ℕ} (hin : i ≤ n) (hnK : n ≤ K) {y : ι → ZMod (towerSize L N n)}
    (hy : towerIndex L N n i y ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _)) :
    i ≤ n ∧ torusDist y (towerIndex L N K n (towerCorner L N K i c.site)) ≤ r n :=
  ⟨hin, (torusDist_towerIndex_towerCorner_le_of_mem hin hnK c hy).trans (hr n hin hnK)⟩

/-- Said first: geometry of the carrier's tower of tori (no printed counterpart).

**The links of the next level of the cone are in the cone**: if both end points of the link `c'`
of level `n ≥ i` have their sites of level `i` among the end points of `c`, a site of level
`n + 1` whose block is an end point of `c'` has its site of level `i` among the end points of
`c`. -/
theorem towerIndex_succ_mem_of_torusBlockIndex_mem {N : ℕ} [NeZero N] {i n : ℕ} (hin : i ≤ n)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (c' : LatticeLink (ι → ZMod (towerSize L N n)) ι)
    (h₀ : towerIndex L N n i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _))
    (h₁ : towerIndex L N n i (c'.site + Pi.single c'.dir 1) ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset _))
    {y : ι → ZMod (towerSize L N (n + 1))}
    (hy : torusBlockIndex L (towerSize L N n) y ∈
      ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)) :
    towerIndex L N (n + 1) i y ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) := by
  rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hin]
  rcases Finset.mem_insert.1 hy with h | h
  · rw [h]
    exact h₀
  · rw [Finset.mem_singleton.1 h]
    exact h₁

/-- Said first: geometry of the carrier's tower of tori (no printed counterpart); the layer of the
corner enters through `σ ≤ L^{n-i}` (the corner of the link of level `i` in the layer of index
`K - i` of the print), which is the hypothesis named first.

**The plaquette balls of the row bound lie in the balls around the fine corner**: for `ρ ≥ 0`,
`σ ≤ L^{n-i}` and a plaquette `p` of level `n ∈ [i, K]` within `ρ σ` of the corner at level `n`
of a site `s` of level `i`, every link of `p` lies within `ρ L^{n-i} + 4` of the site of level
`n` of the fine corner of `s`. -/
theorem torusDist_le_of_mem_pathLinks_plaquetteWord {N K : ℕ} [NeZero N] {i n : ℕ}
    (hin : i ≤ n) (hnK : n ≤ K) (s : ι → ZMod (towerSize L N i)) {ρ σ : ℝ} (hρ : 0 ≤ ρ)
    (hσ : σ ≤ (L : ℝ) ^ (n - i)) {p : LatticePlaquette (ι → ZMod (towerSize L N n)) ι}
    (hp : torusDist p.site (towerCorner L N n i s) ≤ ρ * σ)
    {l : LatticeLink (ι → ZMod (towerSize L N n)) ι}
    (hl : l ∈ pathLinks (Pi.single · 1) p.site (plaquetteWord p)) :
    torusDist l.site (towerIndex L N K n (towerCorner L N K i s)) ≤
      ρ * (L : ℝ) ^ (n - i) + 4 := by
  rw [towerIndex_towerCorner_of_le hin hnK]
  have h₁ := torusDist_le_of_mem_pathLinks hl
  have h₄ : ((plaquetteWord p).length : ℝ) = 4 := by
    norm_num [plaquetteWord]
  have h₂ := torusDist_triangle l.site p.site (towerCorner L N n i s)
  have h₃ := mul_le_mul_of_nonneg_left hσ hρ
  linarith

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
/-- Said first: arithmetic of the radii (no printed counterpart).

**The closed radii**: `r_j = (a₀ + q) L^{j-i} - q`, `q = c / (L - 1)`, satisfy
`L r_j + c = r_{j+1}` for `j ≥ i` and `a₀ L^{j-i} ≤ r_j` (for `c ≥ 0`, `L ≥ 2`). -/
theorem towerRadius_spec (hL : 2 ≤ L) (i : ℕ) {a₀ c : ℝ} (hc : 0 ≤ c) {j : ℕ} (hij : i ≤ j) :
    L * ((a₀ + c / (L - 1)) * (L : ℝ) ^ (j - i) - c / (L - 1)) + c =
        (a₀ + c / (L - 1)) * (L : ℝ) ^ (j + 1 - i) - c / (L - 1) ∧
      a₀ * (L : ℝ) ^ (j - i) ≤ (a₀ + c / (L - 1)) * (L : ℝ) ^ (j - i) - c / (L - 1) := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (L : ℝ) - 1 ≠ 0 := by linarith
  have hq : c / (L - 1) * (L - 1) = c := div_mul_cancel₀ c hL1
  have hq0 : 0 ≤ c / (L - 1) := div_nonneg hc (by linarith)
  have hP : (1 : ℝ) ≤ (L : ℝ) ^ (j - i) := one_le_pow₀ (by linarith)
  refine ⟨?_, ?_⟩
  · rw [show j + 1 - i = (j - i) + 1 by omega, pow_succ]
    linear_combination (-1 : ℝ) * hq
  · nlinarith [mul_nonneg hq0 (sub_nonneg.2 hP)]

end Balls

section Cube

variable {L : ℕ} [NeZero L]

variable (L) in
/-- Said first: the carrier's `levelFieldN` (a READING of the print's `Ūⁿ`), HERMITIAN fields, the
plain lattice curl, BOTH inequalities of CMP 99b (3.37) (extract A.md:303; the print's bound asks
the first only, B.md:317, PDF p. 406). THE CUBE is read as the fine ball of radius `r_K` around
the fine site `x`: that a cube of the class of (3.35) (A.md:281–291, PDF p. 396) contains it is the
hypothesis (the gauge and the fields are asked on the ball), not derived.

**The bound on `B_n` on the balls, the fields asked on the fine ball only**: for `L ≥ 2` there
are `r > 0` and `C_B ≥ 0`, chosen before the volume, the depth, the spacing, the site `x`, the
level `i`, the radii, the background, the gauge, the fields and `s`, such that for radii with
`L r_j + (3 d + 3) L + 2 ≤ r_{j+1}` from the level `i` on, a gauge `u` with `u · U₀ = exp (i Z₀)`
and `Y' = Ad(u⁻¹) Y''` on the fine links based within `r_K` of `x`, and `Z₀`, `Y''` small on
the links based within `r_K` of `x` or one step above, every link `l` of level `m ∈ [i, K]`
within `r_m` of the site of level `m` of `x` has
`‖Ū^m(exp (i Y') U₀)(l) - Ū^m(U₀)(l)‖ ≤ C_B s L^{K-m} η`. -/
theorem exists_norm_levelFieldN_twistField_sub_le_of_ballGauge (hL : 2 ≤ L) :
    ∃ r > 0, ∃ CB ≥ 0, ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (x : ι → ZMod (towerSize L N K)) {i : ℕ}, i ≤ K → ∀ (a : ℕ → ℝ),
      (∀ j, i ≤ j → j < K → L * a j + ((3 * Fintype.card ι + 3) * L + 2) ≤ a (j + 1)) →
      ∀ (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Y' : FineField ι A L N K)
        (u : (ι → ZMod (towerSize L N K)) → unitary A) (Z₀ Y'' : FineField ι A L N K) (s : ℝ),
      0 < s → s ≤ r →
      (∀ l ∈ regionLinks (towerSize L N K) {y | torusDist y x ≤ a K}, ‖(Z₀ l : A)‖ ≤ η * r) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, torusDist p.site x ≤ a K →
        ‖curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p‖ ≤ η ^ 2 * r) →
      (∀ l ∈ regionLinks (towerSize L N K) {y | torusDist y x ≤ a K}, ‖(Y'' l : A)‖ ≤ η * s) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, torusDist p.site x ≤ a K →
        ‖curlC (Pi.single · 1) (fun l ↦ (Y'' l : A)) p‖ ≤ η ^ 2 * s) →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, torusDist l.site x ≤ a K →
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U₀ l =
          selfAdjoint.expUnitary (Z₀ l)) →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, torusDist l.site x ≤ a K →
        Y' l = frameConjInv u Y'' l) →
      ∀ m, i ≤ m → m ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        torusDist l.site (towerIndex L N K m x) ≤ a m →
        ‖((levelFieldN A L N K (twistField U₀ Y') m l : unitary A) : A) -
            levelFieldN A L N K U₀ m l‖ ≤ CB * s * ((L : ℝ) ^ (K - m) * η) := by
  obtain ⟨r, hr, CB, hCB, H⟩ := exists_norm_levelFieldN_twistField_sub_le_of_cubeGauge_region
    (ι := ι) (A := A) L hL
  refine ⟨r, hr, CB, hCB, fun N _ hN K η hη hσ x i hiK a ha U₀ Y' u Z₀ Y'' s hs hsr hZl hZc hYl
    hYc hU₀ hY' m him hmK l hl ↦ ?_⟩
  have hd : (3 * (Fintype.card ι : ℝ) + 2) * L ≤ (3 * Fintype.card ι + 3) * L + 2 := by
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  have hK (y : ι → ZMod (towerSize L N K))
      (hy : y ∈ {y : ι → ZMod (towerSize L N K) | i ≤ K ∧
        torusDist y (towerIndex L N K K x) ≤ a K}) : torusDist y x ≤ a K := by
    have h := hy.2
    rwa [towerIndex_self] at h
  have hKl (l' : LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (hl' : l' ∈ regionLinks (towerSize L N K) {y : ι → ZMod (towerSize L N K) | i ≤ K ∧
        torusDist y (towerIndex L N K K x) ≤ a K}) :
      l' ∈ regionLinks (towerSize L N K) {y | torusDist y x ≤ a K} :=
    Or.imp (hK l'.site) (fun ⟨ν, h⟩ ↦ ⟨ν, hK _ h⟩) hl'
  exact H N hN K η hη hσ
    (fun j ↦ {y | i ≤ j ∧ torusDist y (towerIndex L N K j x) ≤ a j})
    (towerIndexBall_mem_of_torusDist_torusBlockCenter_le x i ha)
    (fun j ↦ {l | i ≤ j ∧ torusDist l.site (towerIndex L N K j x) ≤ a j})
    (towerIndexBall_mem_of_mem_blockAverageReadLinks x i
      fun j h₁ h₂ ↦ by linarith [ha j h₁ h₂])
    (fun _ _ _ hl' ↦ hl') U₀ Y' u Z₀ Y'' s hs hsr
    (fun l' hl' ↦ hZl l' (hKl l' hl')) (fun p hp ↦ hZc p (hK _ hp))
    (fun l' hl' ↦ hYl l' (hKl l' hl')) (fun p hp ↦ hYc p (hK _ hp))
    (fun l' hl' ↦ hU₀ l' (hK _ hl')) (fun l' hl' ↦ hY' l' (hK _ hl')) m hmK l ⟨him, hl⟩

variable (L) in
/-- THE SCALE is `L^K η ≤ 1`, the fine spacing of the whole tower, not the print's: a cube of
index `j = K - i` has `|A| < α₁ (L^j η)⁻¹` (CMP 99b PDF p. 396, p. 406: `ξ = L^{-j}`), in these
letters `L^{K-i} η ≤ 1`; for `i ≥ 1` this statement asks fields `L^{-i}` times smaller than the
print's class allows. Said first: the carrier's `levelFieldN` (a READING of the print's `Ūⁿ`),
HERMITIAN fields, the plain lattice curl, BOTH inequalities of CMP 99b (3.37) (extract A.md:303;
the print's bound asks the first only, B.md:317, PDF p. 406). THE CUBE of the link `c` of level
`i` is read as the fine
ball of radius `ρ_K = (d + 1 + q) L^{K-i} - q`, `q = ((3 d + 3) L + 2) / (L - 1)`, around the
fine corner of `c`: that a cube of the class of (3.35) (A.md:281–291, PDF p. 396) contains it is the
hypothesis, not derived (a cube of index `K - i` has side `O(1) M L^{K-i}` fine spacings, so it
can contain the ball when `O(1) M ≥ 2 (d + 1 + q) + 2`; that the class has such a cube there is
the domain geometry of the print, not compiled).

**The bound on `B_n` on the cone of a link, the cube a fine ball around its corner**: for `L ≥ 2`
there are `r > 0` and `C_B ≥ 0`, chosen before the volume, the depth, the spacing, the link, the
background, the gauge, the fields and `s`, such that with the gauge of the cube and the fields
asked on the fine ball of radius `ρ_K` around the fine corner of `c` only, every link `c'` of level
`n ∈ [i, K]` of the cone of `c` (the sites of level `i` of its end points among those of `c`) has
`‖Ū^n(exp (i Y') U₀)(c') - Ū^n(U₀)(c')‖ ≤ C_B s L^{K-n} η`. -/
theorem exists_norm_levelFieldN_twistField_sub_le_of_coneBallGauge (hL : 2 ≤ L) :
    ∃ r > 0, ∃ CB ≥ 0, ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
      ∀ {i : ℕ}, i ≤ K → ∀ (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
        (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Y' : FineField ι A L N K)
        (u : (ι → ZMod (towerSize L N K)) → unitary A) (Z₀ Y'' : FineField ι A L N K) (s : ℝ),
      0 < s → s ≤ r →
      (∀ l ∈ regionLinks (towerSize L N K) {y | torusDist y (towerCorner L N K i c.site) ≤
          (Fintype.card ι + 1 + ((3 * Fintype.card ι + 3) * L + 2) / (L - 1)) *
            (L : ℝ) ^ (K - i) - ((3 * Fintype.card ι + 3) * L + 2) / (L - 1)},
        ‖(Z₀ l : A)‖ ≤ η * r) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site (towerCorner L N K i c.site) ≤
          (Fintype.card ι + 1 + ((3 * Fintype.card ι + 3) * L + 2) / (L - 1)) *
            (L : ℝ) ^ (K - i) - ((3 * Fintype.card ι + 3) * L + 2) / (L - 1) →
        ‖curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p‖ ≤ η ^ 2 * r) →
      (∀ l ∈ regionLinks (towerSize L N K) {y | torusDist y (towerCorner L N K i c.site) ≤
          (Fintype.card ι + 1 + ((3 * Fintype.card ι + 3) * L + 2) / (L - 1)) *
            (L : ℝ) ^ (K - i) - ((3 * Fintype.card ι + 3) * L + 2) / (L - 1)},
        ‖(Y'' l : A)‖ ≤ η * s) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site (towerCorner L N K i c.site) ≤
          (Fintype.card ι + 1 + ((3 * Fintype.card ι + 3) * L + 2) / (L - 1)) *
            (L : ℝ) ^ (K - i) - ((3 * Fintype.card ι + 3) * L + 2) / (L - 1) →
        ‖curlC (Pi.single · 1) (fun l ↦ (Y'' l : A)) p‖ ≤ η ^ 2 * s) →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c.site) ≤
          (Fintype.card ι + 1 + ((3 * Fintype.card ι + 3) * L + 2) / (L - 1)) *
            (L : ℝ) ^ (K - i) - ((3 * Fintype.card ι + 3) * L + 2) / (L - 1) →
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U₀ l =
          selfAdjoint.expUnitary (Z₀ l)) →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c.site) ≤
          (Fintype.card ι + 1 + ((3 * Fintype.card ι + 3) * L + 2) / (L - 1)) *
            (L : ℝ) ^ (K - i) - ((3 * Fintype.card ι + 3) * L + 2) / (L - 1) →
        Y' l = frameConjInv u Y'' l) →
      ∀ n, i ≤ n → n ≤ K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι,
        towerIndex L N n i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ‖((levelFieldN A L N K (twistField U₀ Y') n c' : unitary A) : A) -
            levelFieldN A L N K U₀ n c'‖ ≤ CB * s * ((L : ℝ) ^ (K - n) * η) := by
  obtain ⟨r, hr, CB, hCB, H⟩ := exists_norm_levelFieldN_twistField_sub_le_of_ballGauge
    (ι := ι) (A := A) L hL
  refine ⟨r, hr, CB, hCB, fun N _ hN K η hη hσ i hiK c U₀ Y' u Z₀ Y'' s hs hsr hZl hZc hYl hYc
    hU₀ hY' n hin hnK c' hc' ↦ ?_⟩
  have hc0 : (0 : ℝ) ≤ (3 * Fintype.card ι + 3) * L + 2 := by positivity
  have hrad (j : ℕ) (hij : i ≤ j) := towerRadius_spec hL i
    (a₀ := Fintype.card ι + 1) hc0 hij
  refine H N hN K η hη hσ (towerCorner L N K i c.site) hiK
    (fun j ↦ (Fintype.card ι + 1 + ((3 * Fintype.card ι + 3) * L + 2) / (L - 1)) *
      (L : ℝ) ^ (j - i) - ((3 * Fintype.card ι + 3) * L + 2) / (L - 1))
    (fun j hij _ ↦ (hrad j hij).1.le) U₀ Y' u Z₀ Y'' s hs hsr hZl hZc hYl hYc hU₀ hY' n hin hnK
    c' ?_
  refine (towerIndexBall_mem_of_mem_cone c (K := K)
    (r := fun j ↦ (Fintype.card ι + 1 + ((3 * Fintype.card ι + 3) * L + 2) / (L - 1)) *
      (L : ℝ) ^ (j - i) - ((3 * Fintype.card ι + 3) * L + 2) / (L - 1))
    (fun m him _ ↦ ?_) hin hnK hc').2
  have h := (hrad m him).2
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  linarith

end Cube

end LatticeGauge
