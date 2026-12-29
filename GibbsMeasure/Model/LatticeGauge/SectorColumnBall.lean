/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SectorColumnJet
public import GibbsMeasure.Model.LatticeGauge.TowerReadBall
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataLocality

/-!
# The chart of the blocks is read inside balls of a fixed radius

Said first: geometry of the carrier's tower of tori and of the Gaussian tower in the chart of the
blocks (no printed counterpart); it discharges the read-closed family `S` of the locality
statements of `SectorColumnJet` at the indices of the centred sector column.

* `torusDist_towerIndex_piBlockEquiv_symm_le`, `torusDist_site_zero_le_of_mem_pair`,
  `torusDist_site_zero_le_of_mem_plaquette`: distances to `0` of the sites of a chart site at the
  levels, of the link of a pair and of the links of a plaquette;
* `towerBallRadius_succ_le`: the radii `(2 d + 3 + (3 d + 2) L t) L^t` grow by one reading step;
* `chartLink_mem_towerBall`: a finest link near `0` is read inside the balls around `0`;
* `exists_fromBlocks_towerHessianMatrix_chart_apply_congr`: **the entries of the saddle matrix at
  the indices of the chart at the sites `v`, `|v_a| ≤ 1`, and `0` are the same at two backgrounds
  with loops near `1` that agree on the finest ball of radius `(2 d + 3 + (3 d + 2) L k) L^k`
  around `0`**, with one radius for all volumes;
* `towerLoopsNear_comp_torusReduce`: the loops of every level of a pulled-back background are those
  of the background.

With the frame `centredCurvatureBackground` (which agrees near `0` with the field of the cover) and
the two covers of `exists_fromBlocks_torusReduce_piBlockEquiv_symm`, these compare the column at a
flux quantized on one side with the column of the frame on a fixed side: that comparison is
`exists_fromBlocks_curvatureBackground_chart_eq_centred` (`SectorColumnChain`); the analyticity of
the entries of the frame in the flux and the jet of the column are in `TowerAnalyticFamily` and
`SectorColumnFrame`.
-/

@[expose] public section

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

omit [LinearOrder ι] in
/-- Said first: geometry of the carrier's tower of tori (no printed counterpart).

**The sites of a chart site at the levels between**: for `m ≤ k ≤ K`, the site of the level
`K - m` of the site `e (L^k z + r)` of the chart of the blocks (`ZMod.piBlockEquiv`) is within
`L^{k-m} d(z, 0) + d (L^{k-m} - 1)` of `0` (`d = card ι`): its site of the level `K - k` is `z`
(`towerIndex_piBlockEquiv_symm`, `LargeField.towerIndex_towerIndex`), and blocking expands
distances by at most the side of the blocks (`torusDist_le_pow_mul_torusDist_towerIndex`). -/
theorem torusDist_towerIndex_piBlockEquiv_symm_le {N K k m : ℕ} [NeZero N] (hmk : m ≤ k)
    (hk : k ≤ K) (e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)))
    (z : ι → ZMod (towerSize L N (K - k))) (r : ι → ZMod (L ^ k)) :
    torusDist (towerIndex L N (K - 0) (K - m)
        (fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm (z, r) a))) 0 ≤
      (L : ℝ) ^ (k - m) * torusDist z 0 + Fintype.card ι * ((L : ℝ) ^ (k - m) - 1) := by
  have h := torusDist_le_pow_mul_torusDist_towerIndex (L := L) (N := N) (k := K - m)
    (i := K - k) (by omega) (towerIndex L N (K - 0) (K - m)
      (fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm (z, r) a))) 0
  rw [LargeField.towerIndex_towerIndex (by omega) (by omega), towerIndex_piBlockEquiv_symm hk,
    towerIndex_zero, show K - m - (K - k) = k - m by omega] at h
  exact h

omit [NeZero L] in
/-- Said first: geometry of the torus (no printed counterpart).

**The link of a pair**: if a site `x` is an end of the link `c`, the site of `c` is within
`d(x, 0) + 1` of `0`. -/
theorem torusDist_site_zero_le_of_mem_pair {M : ℕ} [NeZero M] {x : ι → ZMod M}
    {c : LatticeLink (ι → ZMod M) ι}
    (hx : x ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod M))) :
    torusDist c.site 0 ≤ torusDist x 0 + 1 := by
  rcases Finset.mem_insert.1 hx with h | h
  · rw [h]
    linarith
  · rw [Finset.mem_singleton.1 h]
    have h1 := torusDist_triangle c.site (c.site + Pi.single c.dir 1) 0
    have h2 := torusDist_add_single_le c.site c.dir
    linarith

omit [NeZero L] in
/-- Said first: geometry of the torus (no printed counterpart).

**The links of a plaquette**: for two of the four links of a plaquette `p`, the site of the one
is within `d(y, 0) + 2` of `0`, `y` the site of the other (both sites are within `1` of the site
of `p`). -/
theorem torusDist_site_zero_le_of_mem_plaquette {M : ℕ} [NeZero M]
    {p : LatticePlaquette (ι → ZMod M) ι} {y l : LatticeLink (ι → ZMod M) ι}
    (hy : y ∈ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod M) ι), ⟨p.site, p.dir2⟩,
      ⟨p.site + Pi.single p.dir1 1, p.dir2⟩, ⟨p.site + Pi.single p.dir2 1, p.dir1⟩])
    (hl : l ∈ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod M) ι), ⟨p.site, p.dir2⟩,
      ⟨p.site + Pi.single p.dir1 1, p.dir2⟩, ⟨p.site + Pi.single p.dir2 1, p.dir1⟩]) :
    torusDist l.site 0 ≤ torusDist y.site 0 + 2 := by
  have key : ∀ x ∈ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod M) ι), ⟨p.site, p.dir2⟩,
      ⟨p.site + Pi.single p.dir1 1, p.dir2⟩, ⟨p.site + Pi.single p.dir2 1, p.dir1⟩],
      torusDist x.site p.site ≤ 1 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [torusDist_self]
      norm_num
    · rw [torusDist_self]
      norm_num
    · rw [torusDist_comm]
      exact torusDist_add_single_le _ _
    · rw [torusDist_comm]
      exact torusDist_add_single_le _ _
  have h1 := torusDist_triangle l.site p.site 0
  have h2 := torusDist_triangle p.site y.site 0
  have h3 := key l hl
  have h4 := key y hy
  rw [torusDist_comm] at h4
  linarith

omit [LinearOrder ι] in
/-- Said first: arithmetic of the radii (no printed counterpart).

**The radii of the chart balls grow by one reading step**: for `i ≤ j`, the radii
`ρ_j = (2 d + 3 + (3 d + 2) L (j - i)) L^{j-i}` satisfy `L ρ_j + (3 d + 2) L ≤ ρ_{j+1}` (the
hypothesis of `towerIndexBall_mem_of_mem_blockAverageReadLinks`), for every `L ≥ 1`. -/
theorem towerBallRadius_succ_le (i j : ℕ) (hij : i ≤ j) :
    (L : ℝ) * (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L *
        ((j - i : ℕ) : ℝ)) * (L : ℝ) ^ (j - i)) + (3 * (Fintype.card ι : ℝ) + 2) * (L : ℝ) ≤
      ((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * ((j + 1 - i : ℕ) : ℝ)) *
        (L : ℝ) ^ (j + 1 - i) := by
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (NeZero.pos L)
  have hP : (1 : ℝ) ≤ (L : ℝ) ^ (j - i) := one_le_pow₀ hL1
  rw [show j + 1 - i = (j - i) + 1 by omega, pow_succ, Nat.cast_succ]
  generalize ((j - i : ℕ) : ℝ) = t
  generalize (L : ℝ) ^ (j - i) = P at hP
  have hc : (0 : ℝ) ≤ (3 * (Fintype.card ι : ℝ) + 2) * L := by positivity
  have hm : (1 : ℝ) ≤ P * L := one_le_mul_of_one_le_of_one_le hP hL1
  have key := mul_nonneg hc (sub_nonneg.2 hm)
  linarith

/-- Said first: geometry of the carrier's tower of tori (no printed counterpart).

**A fine link is read inside the balls around `0`**: for radii `ρ`, if the sites of the levels
`K - m`, `m ≤ k`, of the site of a finest link `y` are within `ρ_{K-m} - 1` of `0` and its site is
within `ρ_K - 2`, then the links of the plaquettes containing `y` lie in the ball of the finest
level and every link of the level `K - m` with both ends of `y` at its ends (at the level
`K - m`) lies in the ball of that level: the hypothesis on a finest coordinate of
`exists_fromBlocks_towerHessianMatrix_apply_congr` for the family of the balls
`{l | K - k ≤ j ∧ d(l, 0) ≤ ρ_j}`. -/
theorem chartLink_mem_towerBall {N K k : ℕ} [NeZero N] (hk : k ≤ K) {ρ : ℕ → ℝ}
    (y : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι)
    (hy : ∀ m ≤ k, torusDist (towerIndex L N (K - 0) (K - m) y.site) 0 + 1 ≤ ρ (K - m))
    (hyK : torusDist y.site 0 + 2 ≤ ρ K) :
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        y ∈ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), ⟨p.site, p.dir2⟩,
          ⟨p.site + Pi.single p.dir1 1, p.dir2⟩, ⟨p.site + Pi.single p.dir2 1, p.dir1⟩] →
        ∀ l ∈ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), ⟨p.site, p.dir2⟩,
          ⟨p.site + Pi.single p.dir1 1, p.dir2⟩, ⟨p.site + Pi.single p.dir2 1, p.dir1⟩],
          l ∈ {l : LatticeLink (ι → ZMod (towerSize L N K)) ι |
            K - k ≤ K ∧ torusDist l.site (towerIndex L N K K 0) ≤ ρ K}) ∧
      ∀ m ≤ k, ∀ c : LatticeLink (ι → ZMod (towerSize L N (K - m))) ι,
        towerIndex L N (K - 0) (K - m) y.site ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N (K - m)))) →
        towerIndex L N (K - 0) (K - m) (y.site + Pi.single y.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N (K - m)))) →
        c ∈ {c : LatticeLink (ι → ZMod (towerSize L N (K - m))) ι |
          K - k ≤ K - m ∧ torusDist c.site (towerIndex L N K (K - m) 0) ≤ ρ (K - m)} := by
  refine ⟨fun p hyp l hl ↦ ⟨Nat.sub_le K k, ?_⟩, fun m hm c h₀ _ ↦ ⟨by omega, ?_⟩⟩
  · rw [towerIndex_zero]
    have h1 := torusDist_site_zero_le_of_mem_plaquette hyp hl
    linarith
  · rw [towerIndex_zero]
    have h1 := torusDist_site_zero_le_of_mem_pair h₀
    have h2 := hy m hm
    linarith

open scoped Matrix in
/-- **Locality in the background of the saddle matrix at the chart of the blocks**, with one
radius `r` and one ball for all volumes: on every tower over `(ℤ/N)^ι`, for two backgrounds whose
loops of every level are within `r` of `1` and which agree on the finest links within
`ρ_K = (2 d + 3 + (3 d + 2) L k) L^k` of `0` (`d = card ι`), the entries of
`Σ = [[H + Sᵀ S, Qᵀ], [-Q, 0]]` between the indices of the chart of the blocks of side `L^k`
(fine links `(e (L^k v + r), μ)`, multipliers `(v, μ)`) at the sites `v`, `|v_a| ≤ 1`, and `0` of
the level `K - k` are the same at the two backgrounds. The ball does not depend on `N` nor on
`K`. Proof: `exists_fromBlocks_towerHessianMatrix_apply_congr` with the read-closed family of the
balls of radii `(2 d + 3 + (3 d + 2) L (j - (K - k))) L^{j-(K-k)}` around `0`
(`towerIndexBall_mem_of_mem_blockAverageReadLinks`, `towerBallRadius_succ_le`), the chart
indices being read inside it (`chartLink_mem_towerBall`,
`torusDist_towerIndex_piBlockEquiv_symm_le`). -/
theorem exists_fromBlocks_towerHessianMatrix_chart_apply_congr {A κ : Type*} [CStarAlgebra A]
    [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (htr : ∀ a b, τ (a * b) = τ (b * a)) (o : List ι) : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N] (U U' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A),
      TowerLoopsNear A L N K r U → TowerLoopsNear A L N K r U' → ∀ {k : ℕ}, k ≤ K →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site 0 ≤ ((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) *
          (L : ℝ) ^ k → U l = U' l) →
      ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) k →
      ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
        (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
      ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ U k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
      ∀ Q', Q' = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U') k →
      ∀ S', S' = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U') (levelAxialSlice ι κ L N K o k 0)
        (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
      ∀ R', R' = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ U' k 0 + S'ᵀ * S') Q'ᵀ
        (-Q') 0 →
      ∀ (e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0))) (v : ι → ℤ),
        (∀ w, |v w| ≤ 1) → ∀ (i j : ((ι → ZMod (L ^ k)) × ι) ⊕ ι) (c c' : κ),
        R (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L N (K - k)) ι).symm (fun w ↦ (v w : ZMod (towerSize L N (K - k))), f.1)
                x), f.2⟩, c) : levelCoordIndex ι κ L N (K - 0)))
            (fun μ ↦ Sum.inr ((⟨fun w ↦ (v w : ZMod (towerSize L N (K - k))), μ⟩, c) :
              levelCoordIndex ι κ L N (K - k))) i)
          (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L N (K - k)) ι).symm (0, f.1) x), f.2⟩, c') :
                levelCoordIndex ι κ L N (K - 0)))
            (fun μ ↦ Sum.inr ((⟨0, μ⟩, c') : levelCoordIndex ι κ L N (K - k))) j) =
        R' (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L N (K - k)) ι).symm (fun w ↦ (v w : ZMod (towerSize L N (K - k))), f.1)
                x), f.2⟩, c) : levelCoordIndex ι κ L N (K - 0)))
            (fun μ ↦ Sum.inr ((⟨fun w ↦ (v w : ZMod (towerSize L N (K - k))), μ⟩, c) :
              levelCoordIndex ι κ L N (K - k))) i)
          (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L N (K - k)) ι).symm (0, f.1) x), f.2⟩, c') :
                levelCoordIndex ι κ L N (K - 0)))
            (fun μ ↦ Sum.inr ((⟨0, μ⟩, c') : levelCoordIndex ι κ L N (K - k))) j) := by
  obtain ⟨r, hr, H⟩ := exists_fromBlocks_towerHessianMatrix_apply_congr (ι := ι) (L := L) b τ htr o
  refine ⟨r, hr, fun N K _ U U' hU hU' k hk hUU Q hQ S hS R hR Q' hQ' S' hS' R' hR' e v hv i j c
    c' ↦ ?_⟩
  subst hQ hS hR hQ' hS' hR'
  have hKk : K - (K - k) = k := by omega
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (NeZero.pos L)
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hS := towerIndexBall_mem_of_mem_blockAverageReadLinks (L := L) (N := N) (K := K)
    (0 : ι → ZMod (towerSize L N K)) (K - k) (r := fun j : ℕ ↦ ((2 * Fintype.card ι + 3 : ℝ) +
      (3 * Fintype.card ι + 2) * L * ((j - (K - k) : ℕ) : ℝ)) * (L : ℝ) ^ (j - (K - k)))
    (fun j hj _ ↦ towerBallRadius_succ_le (K - k) j hj)
  have hfine : ∀ z : ι → ZMod (towerSize L N (K - k)), torusDist z 0 ≤ Fintype.card ι →
      ∀ f : (ι → ZMod (L ^ k)) × ι, ∀ m ≤ k,
        torusDist (towerIndex L N (K - 0) (K - m) (⟨fun x ↦ e ((ZMod.piBlockEquiv (L ^ k)
          (towerSize L N (K - k)) ι).symm (z, f.1) x), f.2⟩ :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι).site) 0 + 1 ≤
          ((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L *
            ((K - m - (K - k) : ℕ) : ℝ)) * (L : ℝ) ^ (K - m - (K - k)) := by
    intro z hz f m hm
    dsimp only
    have h1 := torusDist_towerIndex_piBlockEquiv_symm_le (L := L) hm hk e z f.1
    rw [show K - m - (K - k) = k - m by omega]
    have hP : (1 : ℝ) ≤ (L : ℝ) ^ (k - m) := one_le_pow₀ hL1
    have h0 : (0 : ℝ) ≤ (3 * Fintype.card ι + 2) * L * ((k - m : ℕ) : ℝ) * (L : ℝ) ^ (k - m) :=
      by positivity
    have h2 : (L : ℝ) ^ (k - m) * torusDist z 0 ≤ (L : ℝ) ^ (k - m) * Fintype.card ι :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    linarith
  have hfineK : ∀ z : ι → ZMod (towerSize L N (K - k)), torusDist z 0 ≤ Fintype.card ι →
      ∀ f : (ι → ZMod (L ^ k)) × ι,
        torusDist (⟨fun x ↦ e ((ZMod.piBlockEquiv (L ^ k)
          (towerSize L N (K - k)) ι).symm (z, f.1) x), f.2⟩ :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι).site 0 + 2 ≤
          ((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L *
            ((K - (K - k) : ℕ) : ℝ)) * (L : ℝ) ^ (K - (K - k)) := by
    intro z hz f
    dsimp only
    have h1 := torusDist_towerIndex_piBlockEquiv_symm_le (L := L) (Nat.zero_le k) hk e z f.1
    have e1 : (L : ℝ) ^ (k - 0) = (L : ℝ) ^ k := by rw [Nat.sub_zero]
    rw [e1, towerIndex_self] at h1
    rw [hKk]
    have hP : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ hL1
    have h0 : (0 : ℝ) ≤ (3 * Fintype.card ι + 2) * L * (k : ℝ) * (L : ℝ) ^ k := by positivity
    have h2 : (L : ℝ) ^ k * torusDist z 0 ≤ (L : ℝ) ^ k * Fintype.card ι :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    linarith
  have hcoarse : ∀ z : ι → ZMod (towerSize L N (K - k)), torusDist z 0 ≤ Fintype.card ι →
      torusDist z (towerIndex L N K (K - k) 0) ≤ ((2 * Fintype.card ι + 3 : ℝ) +
        (3 * Fintype.card ι + 2) * L * ((K - k - (K - k) : ℕ) : ℝ)) *
          (L : ℝ) ^ (K - k - (K - k)) := by
    intro z hz
    rw [towerIndex_zero, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one]
    linarith
  have hz : torusDist (fun w ↦ (v w : ZMod (towerSize L N (K - k)))) 0 ≤ Fintype.card ι := by
    have h1 := Abelian.torusDist_add_intCast_le (0 : ι → ZMod (towerSize L N (K - k))) v
    rw [zero_add] at h1
    refine h1.trans ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun w _ ↦ ?_).trans (by simp))
    have h3 := hv w
    rw [Int.abs_eq_natAbs] at h3
    exact_mod_cast (by omega : (v w).natAbs ≤ 1)
  have hz0 : torusDist (0 : ι → ZMod (towerSize L N (K - k))) 0 ≤ Fintype.card ι := by
    rw [torusDist_self]
    exact hd0
  refine H N K (S := fun j ↦ {c : LatticeLink (ι → ZMod (towerSize L N j)) ι | K - k ≤ j ∧
      torusDist c.site (towerIndex L N K j 0) ≤ ((2 * Fintype.card ι + 3 : ℝ) +
        (3 * Fintype.card ι + 2) * L * ((j - (K - k) : ℕ) : ℝ)) * (L : ℝ) ^ (j - (K - k))}) hS
    U U' hU hU' (fun l hl ↦ hUU l ?_) k hk _ _ ?_
  · have h2 := hl.2
    rw [towerIndex_zero, hKk] at h2
    exact h2
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rcases i with f | μ
      · exact chartLink_mem_towerBall hk (ρ := fun j : ℕ ↦ ((2 * Fintype.card ι + 3 : ℝ) +
          (3 * Fintype.card ι + 2) * L * ((j - (K - k) : ℕ) : ℝ)) * (L : ℝ) ^ (j - (K - k)))
          _ (hfine _ hz f) (hfineK _ hz f)
      · exact ⟨le_refl _, hcoarse _ hz⟩
    · rcases j with f | μ
      · exact chartLink_mem_towerBall hk (ρ := fun j : ℕ ↦ ((2 * Fintype.card ι + 3 : ℝ) +
          (3 * Fintype.card ι + 2) * L * ((j - (K - k) : ℕ) : ℝ)) * (L : ℝ) ^ (j - (K - k)))
          _ (hfine _ hz0 f) (hfineK _ hz0 f)
      · exact ⟨le_refl _, hcoarse _ hz0⟩

/-- **The loops of a pulled-back background**: for `N ∣ P`, if the loops of every level of a
background `U` of the finest torus over `(ℤ/N)^ι` are within `r` of `1`, so are those of its
pullback to the finest torus over `(ℤ/P)^ι` along the reduction: the averaged fields commute with
the reduction (`levelFieldN_comp_torusReduce`) and so do the transports and the block centres
(`pathHolonomy_comp_map`, `Abelian.torusReduce_torusBlockCenter`). -/
theorem towerLoopsNear_comp_torusReduce {A : Type*} [CStarAlgebra A] {N P K : ℕ} [NeZero N]
    [NeZero P] (h : N ∣ P) {r : ℝ} {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hU : TowerLoopsNear A L N K r U) :
    TowerLoopsNear A L P K r
      (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) := by
  intro i hi c t ht
  have e0 := levelFieldN_comp_torusReduce h U (i + 1)
  have e1 := pathHolonomy_comp_map (X := ι → ZMod (towerSize L P (i + 1)))
    (X' := ι → ZMod (towerSize L N (i + 1))) (e := fun μ ↦ Pi.single μ 1)
    (e' := fun μ ↦ Pi.single μ 1) (Abelian.torusReduce ι (towerSize_dvd_towerSize h (i + 1)))
    (fun μ ↦ Abelian.torusReduce_single _ μ) (levelFieldN A L N K U (i + 1))
    (torusBlockCenter L (towerSize L P i) c.site) (blockLoopWord L c.dir t.2.1 t.2.2)
  have e2 : Abelian.torusReduce ι (towerSize_dvd_towerSize h (i + 1))
      (torusBlockCenter L (towerSize L P i) c.site) =
        torusBlockCenter L (towerSize L N i)
          (Abelian.torusReduce ι (towerSize_dvd_towerSize h i) c.site) :=
    Abelian.torusReduce_torusBlockCenter (L := L) (towerSize_dvd_towerSize h i) c.site
  have key := hU i hi ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h i) c.site, c.dir⟩ t ht
  refine lt_of_eq_of_lt ?_ key
  exact congrArg (fun V : unitary A ↦ ‖(V : A) - 1‖)
    (((congrArg (fun F : LatticeLink (ι → ZMod (towerSize L P (i + 1))) ι → unitary A ↦
      pathHolonomy (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L P (i + 1)))) F
        (torusBlockCenter L (towerSize L P i) c.site) (blockLoopWord L c.dir t.2.1 t.2.2)) e0).trans
      e1).trans (congrArg (fun z : ι → ZMod (towerSize L N (i + 1)) ↦
        pathHolonomy (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N (i + 1))))
          (levelFieldN A L N K U (i + 1)) z (blockLoopWord L c.dir t.2.1 t.2.2)) e2))

end LatticeGauge

/-- info:
'LatticeGauge.torusDist_towerIndex_piBlockEquiv_symm_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusDist_towerIndex_piBlockEquiv_symm_le

/-- info:
'LatticeGauge.torusDist_site_zero_le_of_mem_pair' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusDist_site_zero_le_of_mem_pair

/-- info:
'LatticeGauge.torusDist_site_zero_le_of_mem_plaquette' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusDist_site_zero_le_of_mem_plaquette

/-- info:
'LatticeGauge.towerBallRadius_succ_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerBallRadius_succ_le

/-- info:
'LatticeGauge.chartLink_mem_towerBall' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.chartLink_mem_towerBall

/-- info:
'LatticeGauge.exists_fromBlocks_towerHessianMatrix_chart_apply_congr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_fromBlocks_towerHessianMatrix_chart_apply_congr

/-- info:
'LatticeGauge.towerLoopsNear_comp_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerLoopsNear_comp_torusReduce
