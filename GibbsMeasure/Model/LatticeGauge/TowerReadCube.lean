/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerReadBall
public import GibbsMeasure.Model.LatticeGauge.DomainCubePartition

/-!
# The cube of a row from the carrier's cover `𝒟`

Said first: geometry of the carrier's domains `IsDomainSequence` (DomainSequence) and of its
cover of cubes `𝒟` (`coverCentres`, DomainCubePartition: CMP 96 p. 229 and CMP 99b §C): the cubes
of `𝒟_j` have side `2 m`, `m = M L^j`, centre on the grid `m ℤ^ι`, and are in `𝒟_j` when one of
their `2^d` big blocks lies in `B^j(Λ_j)`. The class of cubes of CMP 99b (3.35) (p. 396) asks in
addition `□ ⊂ B^j(Λ_j) ∪ B^{j+1}(Λ_{j+1})` and a size `O(1) M L^j` with `O(1) ≥ 10`; the cubes of
`𝒟` have `O(1) = 2` and need not lie in `B^j(Λ_j) ∪ B^{j+1}(Λ_{j+1})`. The statements below use
the cubes of `𝒟`.

* `IsDomainSequence.vertex_mem_coverCentres`: the `2^d` vertices of the big block of a site of
  `Ω₀` of layer `j` are centres of `𝒟_j` (the step of the proof of `one_le_coverWeight`);
* `IsDomainSequence.exists_mem_coverCentres_ball_subset`: **a cube of `𝒟_j` contains the ball of
  radius `R` around a site of layer `j` when `2 R ≤ M L^j`** (`M ∣ N`, `2 M ≤ N`): the vertex of
  its big block nearest to it in every direction;
* `exists_norm_levelFieldN_twistField_sub_le_of_coverCube`: **the bound on `B_n` on the cone of
  every row of `Λ_{K-i}`, with the gauge and the fields of (3.35) given on EVERY cube of
  `𝒟_{K-i}`** (one gauge per cube): the hypothesis "a cube contains the fine ball of the row" of
  `exists_norm_levelFieldN_twistField_sub_le_of_coneBallGauge` is discharged when
  `2 (d + 2 + q) ≤ M`, `q = ((3 d + 3) L + 2) / (L - 1)`. Every row of every layer is covered by a
  cube of `𝒟`; a cube of the print's class of the same index needs the cube to stay in
  `B^j(Λ_j) ∪ B^{j+1}(Λ_{j+1})`, which fails for rows near the outer boundary of their layer
  (there the print has cubes of index `j - 1`); that is not compiled here.
-/

@[expose] public section

open Finset

namespace LatticeGauge

section Cover

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

/-- Said first: the carrier's domains and its cover `𝒟` (CMP 96 p. 229), not the print's class of
CMP 99b p. 396 (size `2 M L^j`, no condition on the layers the cube meets).

**The vertices of the big block of a site of layer `j` are centres of `𝒟_j`**: for `x ∈ Ω₀` of
layer `j`, `m = M L^j`, `M ∣ N`, every site `m (⌊x / m⌋ + δ)`, `δ ∈ {0, 1}^ι`, is in
`coverCentres L N k M Ω j` (the big block `m ⌊x / m⌋ + [0, m)^ι` lies in `B^j(Λ_j)`). -/
theorem IsDomainSequence.vertex_mem_coverCentres (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hMN : M ∣ N) {x : ι → ZMod (towerSize L N k)} (hx : x ∈ Ω 0)
    (δ : ι → Fin 2) :
    (fun μ ↦ ((((x μ).val / (M * L ^ Multiscale.layer k Ω x) + (δ μ).val) *
        (M * L ^ Multiscale.layer k Ω x) : ℕ) : ZMod (towerSize L N k))) ∈
      coverCentres L N k M Ω (Multiscale.layer k Ω x) := by
  have hj : Multiscale.layer k Ω x ≤ k := Multiscale.layer_le k Ω x
  set j := Multiscale.layer k Ω x with hjdef
  set m := M * L ^ j with hmdef
  have hL := NeZero.pos L
  have hmn : m ∣ towerSize L N k := by
    rw [hmdef, towerSize_eq, mul_comm (L ^ k)]
    exact Nat.mul_dvd_mul hMN (pow_dvd_pow L hj)
  have hq (μ : ι) : ((x μ).val / m + 1) * m ≤ towerSize L N k := by
    have h1 : (x μ).val / m < towerSize L N k / m :=
      Nat.div_lt_div_of_lt_of_dvd hmn (ZMod.val_lt _)
    calc ((x μ).val / m + 1) * m ≤ towerSize L N k / m * m := Nat.mul_le_mul_right m h1
      _ = towerSize L N k := Nat.div_mul_cancel hmn
  have hfin (b : Fin 2) : b.val = 0 ∨ b.val = 1 := by omega
  rw [mem_coverCentres]
  refine ⟨fun μ ↦ ?_, fun μ ↦ -((((δ μ).val * m : ℕ)) : ZMod (towerSize L N k)),
    fun μ ↦ ?_, fun y hy ↦ ?_⟩
  · rw [ZMod.val_natCast]
    exact (Nat.dvd_mod_iff hmn).2 (dvd_mul_left m _)
  · rcases hfin (δ μ) with h | h <;> simp [h, hmdef]
  · refine mem_filter.2 ⟨mem_univ y, ?_⟩
    have hyv : ∀ μ, (x μ).val / m = (y μ).val / m := by
      intro μ
      have hlt := mem_torusBox_iff_val.1 hy μ
      have hc : ((fun μ ↦ ((((x μ).val / m + (δ μ).val) * m : ℕ) : ZMod (towerSize L N k))) +
          (fun μ ↦ -((((δ μ).val * m : ℕ)) : ZMod (towerSize L N k))) :
            ι → ZMod (towerSize L N k)) μ =
          (((x μ).val / m * m : ℕ) : ZMod (towerSize L N k)) := by
        simp only [Pi.add_apply]
        push_cast
        ring
      rw [hc] at hlt
      have hy' : y μ = (((x μ).val / m * m +
          (y μ - (((x μ).val / m * m : ℕ) : ZMod (towerSize L N k))).val : ℕ) :
            ZMod (towerSize L N k)) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]
      have hqμ := hq μ
      rw [add_mul, one_mul] at hqμ
      rw [hy', ZMod.val_natCast_of_lt (by linarith)]
      exact (Nat.div_eq_of_lt_le (Nat.le_add_right _ _) (by rw [add_mul, one_mul]; linarith)).symm
    exact hΩ.towerIndex_mem_levelSites_of_val_div_eq hx hyv

/-- Said first: the carrier's domains and its cover `𝒟` (CMP 96 p. 229), not the print's class of
CMP 99b p. 396 (size `2 M L^j`, no condition on the layers the cube meets); the periodic `ℓ¹`
distance `torusDist`.

**A cube of `𝒟_j` contains the ball of radius `R` around a site of layer `j`**: for `x ∈ Ω₀` of
layer `j`, `m = M L^j`, `M ∣ N`, `2 M ≤ N` and `2 R ≤ m`, the vertex `v` of the big block of `x`
nearest to `x` in every direction is a centre of `𝒟_j`, and every site within `R` of `x` lies in
its cube `v + [-m, m)^ι`. -/
theorem IsDomainSequence.exists_mem_coverCentres_ball_subset (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hM : 0 < M) (hMN : M ∣ N) (hN : 2 * M ≤ N) {x : ι → ZMod (towerSize L N k)} (hx : x ∈ Ω 0)
    {R : ℝ} (hR : 2 * R ≤ ((M * L ^ Multiscale.layer k Ω x : ℕ) : ℝ)) :
    ∃ v ∈ coverCentres L N k M Ω (Multiscale.layer k Ω x), ∀ y : ι → ZMod (towerSize L N k),
      torusDist y x ≤ R →
        y ∈ torusBox (v - fun _ ↦ ((M * L ^ Multiscale.layer k Ω x : ℕ) : ZMod (towerSize L N k)))
          (2 * (M * L ^ Multiscale.layer k Ω x)) := by
  have hj : Multiscale.layer k Ω x ≤ k := Multiscale.layer_le k Ω x
  set j := Multiscale.layer k Ω x with hjdef
  set m := M * L ^ j with hmdef
  have hL := NeZero.pos L
  have hm : 0 < m := Nat.mul_pos hM (pow_pos hL _)
  have h2m : 2 * m ≤ towerSize L N k := by
    rw [hmdef, towerSize_eq, ← mul_assoc, mul_comm (L ^ k)]
    exact Nat.mul_le_mul hN (Nat.pow_le_pow_right hL hj)
  have hρ : 2 * ⌊R⌋₊ ≤ m := by
    rcases le_or_gt 0 R with h0 | h0
    · have h1 : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le h0
      have h2 : ((2 * ⌊R⌋₊ : ℕ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    · rw [Nat.floor_of_nonpos h0.le]
      omega
  obtain ⟨δ, hδ⟩ : ∃ δ : ι → Fin 2, ∀ μ,
      δ μ = if (x μ).val % m + ⌊R⌋₊ < m then 0 else 1 := ⟨_, fun _ ↦ rfl⟩
  refine ⟨_, hΩ.vertex_mem_coverCentres hMN hx δ, fun y hy ↦ ?_⟩
  rw [mem_torusBox_iff_val]
  intro μ
  obtain ⟨s, hsdef⟩ : ∃ s : ℤ, s = (y μ - x μ).valMinAbs := ⟨_, rfl⟩
  have hsR : ((s.natAbs : ℕ) : ℝ) ≤ R := by
    rw [hsdef]
    exact le_trans (single_le_sum (f := fun σ ↦ (((y σ - x σ).valMinAbs.natAbs : ℕ) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ μ)) hy
  have hsρ : s.natAbs ≤ ⌊R⌋₊ := Nat.le_floor hsR
  have hs : |s| ≤ (⌊R⌋₊ : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hsρ
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = (x μ).val / m := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = (x μ).val % m := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = q * m := ⟨_, rfl⟩
  have hqt : P + t = (x μ).val := by
    rw [hP, hq, ht]
    exact Nat.div_add_mod' _ _
  have htm : t < m := ht ▸ Nat.mod_lt _ hm
  have hyX : y μ = ((((P + t : ℕ) : ℤ) + s : ℤ) : ZMod (towerSize L N k)) := by
    rw [hqt, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, hsdef, ZMod.coe_valMinAbs,
      add_sub_cancel]
  by_cases hc : t + ⌊R⌋₊ < m
  · have hδ0 : (δ μ).val = 0 := by
      rw [hδ μ, ← ht]
      simp [hc]
    have hvA : ((fun μ ↦ ((((x μ).val / m + (δ μ).val) * m : ℕ) : ZMod (towerSize L N k))) -
        (fun _ ↦ ((m : ℕ) : ZMod (towerSize L N k))) : ι → ZMod (towerSize L N k)) μ =
        ((((P : ℕ) : ℤ) - (m : ℤ) : ℤ) : ZMod (towerSize L N k)) := by
      simp only [Pi.sub_apply]
      rw [hδ0, ← hq, add_zero, ← hP]
      push_cast
      ring
    refine (val_sub_lt_iff_of_eq_intCast hyX hvA ?_ ?_).2 ⟨?_, ?_⟩ <;> push_cast <;> omega
  · have hδ1 : (δ μ).val = 1 := by
      rw [hδ μ, ← ht]
      simp [hc]
    have hvA : ((fun μ ↦ ((((x μ).val / m + (δ μ).val) * m : ℕ) : ZMod (towerSize L N k))) -
        (fun _ ↦ ((m : ℕ) : ZMod (towerSize L N k))) : ι → ZMod (towerSize L N k)) μ =
        ((((P + m : ℕ) : ℤ) - (m : ℤ) : ℤ) : ZMod (towerSize L N k)) := by
      simp only [Pi.sub_apply]
      rw [hδ1, ← hq, add_mul, one_mul, ← hP]
      push_cast
      ring
    refine (val_sub_lt_iff_of_eq_intCast hyX hvA ?_ ?_).2 ⟨?_, ?_⟩ <;> push_cast <;> omega

end Cover

section Cube

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (L) in
/-- Said first: the carrier's `levelFieldN` (a READING of the print's `Ūⁿ`), HERMITIAN fields, the
plain lattice curl, BOTH inequalities of CMP 99b (3.37) (extract A.md:303; the print's bound asks
the first only, B.md:317, p. 406); THE CUBES are those of the carrier's cover `𝒟_{K-i}`
(`coverCentres`, CMP 96 p. 229: side `2 M L^{K-i}`, one big block in `B^{K-i}(Λ_{K-i})`), not the
print's class of p. 396 (size `O(1) M L^{K-i}`, `O(1) ≥ 10`, inside
`B^{K-i}(Λ_{K-i}) ∪ B^{K-i+1}(Λ_{K-i+1})`). THE SCALE is `L^K η ≤ 1`, the fine spacing of the
whole tower, not the print's: a cube of index `j = K - i` has `|A| < α₁ (L^j η)⁻¹` (CMP 99b PDF
p. 396, p. 406: `ξ = L^{-j}`), in these letters `L^{K-i} η ≤ 1`; for `i ≥ 1` this statement asks
fields `L^{-i}` times smaller than the print's class allows. Hypotheses besides: `M ∣ N`,
`2 M ≤ N`, `2 (d + 2 + q) ≤ M`, `q = ((3 d + 3) L + 2) / (L - 1)`.

**The bound on `B_n` on the cone of every row of `Λ_{K-i}`, with (3.35) on every cube of
`𝒟_{K-i}`**: for `L ≥ 2` there are `r > 0` and `C_B ≥ 0`, chosen before the volume, the depth, the
spacing, the domains, the row, the background, `Y'` and `s`, such that if for every cube of
`𝒟_{K-i}` there are a gauge `u` and fields `Z₀`, `Y''` with `u · U₀ = exp (i Z₀)`,
`Y' = Ad(u⁻¹) Y''`, `‖Z₀‖ ≤ η r`, `‖Y''‖ ≤ η s` on the links based in the cube and curls at most
`η² r`, `η² s` on its plaquettes, then for every link `c` of level `i` whose site lies in
`Λ_{K-i}` (`levelSites`) every link `c'` of level `n ∈ [i, K]` of the cone of `c` has
`‖Ūⁿ(exp (i Y') U₀)(c') - Ūⁿ(U₀)(c')‖ ≤ C_B s L^{K-n} η`. The cube of the row is the one of
`IsDomainSequence.exists_mem_coverCentres_ball_subset` around the fine corner of `c`. -/
theorem exists_norm_levelFieldN_twistField_sub_le_of_coverCube (hL : 2 ≤ L) :
    ∃ r > 0, ∃ CB ≥ 0, ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (M : ℕ) (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K M ϱ Ω → 0 < M → M ∣ N → 2 * M ≤ N →
      2 * (Fintype.card ι + 2 + ((3 * Fintype.card ι + 3) * L + 2) / (L - 1)) ≤ (M : ℝ) →
      ∀ {i : ℕ}, i ≤ K → ∀ (c : LatticeLink (ι → ZMod (towerSize L N i)) ι),
      c.site ∈ levelSites L N K Ω i →
      ∀ (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Y' : FineField ι A L N K)
        (s : ℝ), 0 < s → s ≤ r →
      (∀ v ∈ coverCentres L N K M Ω (K - i),
        ∃ (u : (ι → ZMod (towerSize L N K)) → unitary A) (Z₀ Y'' : FineField ι A L N K),
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          l.site ∈ torusBox (v - fun _ ↦ ((M * L ^ (K - i) : ℕ) : ZMod (towerSize L N K)))
            (2 * (M * L ^ (K - i))) →
          ‖(Z₀ l : A)‖ ≤ η * r ∧ ‖(Y'' l : A)‖ ≤ η * s ∧
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U₀ l =
            selfAdjoint.expUnitary (Z₀ l) ∧ Y' l = frameConjInv u Y'' l) ∧
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          p.site ∈ torusBox (v - fun _ ↦ ((M * L ^ (K - i) : ℕ) : ZMod (towerSize L N K)))
            (2 * (M * L ^ (K - i))) →
          ‖curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p‖ ≤ η ^ 2 * r ∧
          ‖curlC (Pi.single · 1) (fun l ↦ (Y'' l : A)) p‖ ≤ η ^ 2 * s) →
      ∀ n, i ≤ n → n ≤ K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι,
        towerIndex L N n i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ‖((levelFieldN A L N K (twistField U₀ Y') n c' : unitary A) : A) -
            levelFieldN A L N K U₀ n c'‖ ≤ CB * s * ((L : ℝ) ^ (K - n) * η) := by
  obtain ⟨r, hr, CB, hCB, H⟩ := exists_norm_levelFieldN_twistField_sub_le_of_coneBallGauge
    (ι := ι) (A := A) L hL
  refine ⟨r, hr, CB, hCB, fun N _ hN K η hη hσ M ϱ Ω hΩ hM hMN hMN2 hMq i hiK c hc U₀ Y' s hs
    hsr hcube n hin hnK c' hc' ↦ ?_⟩
  have hx := (mem_levelSites_towerIndex_iff hΩ hiK (towerCorner L N K i c.site)).1
    (by rw [towerIndex_towerCorner hiK]; exact hc)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hq0 : 0 ≤ ((3 * (Fintype.card ι : ℝ) + 3) * L + 2) / (L - 1) :=
    div_nonneg (by positivity) (by linarith)
  have hP1 : (1 : ℝ) ≤ (L : ℝ) ^ (K - i) := one_le_pow₀ (by linarith)
  have hMP := mul_le_mul_of_nonneg_right hMq (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ (K - i))
  obtain ⟨v, hv, hball⟩ := hΩ.exists_mem_coverCentres_ball_subset hM hMN hMN2 hx.1
    (R := (Fintype.card ι + 1 + ((3 * Fintype.card ι + 3) * L + 2) / (L - 1)) *
      (L : ℝ) ^ (K - i) - ((3 * Fintype.card ι + 3) * L + 2) / (L - 1) + 1) (by
      rw [hx.2]
      push_cast
      nlinarith [hMP, hq0, hP1])
  rw [hx.2] at hv hball
  obtain ⟨u, Z₀, Y'', hl, hp⟩ := hcube v hv
  have hreg : ∀ l ∈ regionLinks (towerSize L N K) {y | torusDist y (towerCorner L N K i c.site) ≤
      (Fintype.card ι + 1 + ((3 * Fintype.card ι + 3) * L + 2) / (L - 1)) *
        (L : ℝ) ^ (K - i) - ((3 * Fintype.card ι + 3) * L + 2) / (L - 1)},
      l.site ∈ torusBox (v - fun _ ↦ ((M * L ^ (K - i) : ℕ) : ZMod (towerSize L N K)))
        (2 * (M * L ^ (K - i))) := by
    intro l hl'
    refine hball _ ?_
    rcases hl' with h | ⟨ν, h⟩
    · change torusDist l.site (towerCorner L N K i c.site) ≤ _ at h
      linarith
    · change torusDist (l.site - Pi.single ν 1) (towerCorner L N K i c.site) ≤ _ at h
      have h1 := torusDist_triangle l.site (l.site - Pi.single ν 1) (towerCorner L N K i c.site)
      have h2 := torusDist_sub_single_le l.site ν
      rw [torusDist_comm] at h2
      linarith
  exact H N hN K η hη hσ hiK c U₀ Y' u Z₀ Y'' s hs hsr (fun l hl' ↦ (hl l (hreg l hl')).1)
    (fun p hp' ↦ (hp p (hball _ (by linarith))).1) (fun l hl' ↦ (hl l (hreg l hl')).2.1)
    (fun p hp' ↦ (hp p (hball _ (by linarith))).2)
    (fun l hl' ↦ (hl l (hball _ (by linarith))).2.2.1)
    (fun l hl' ↦ (hl l (hball _ (by linarith))).2.2.2) n hin hnK c' hc'

end Cube

end LatticeGauge
