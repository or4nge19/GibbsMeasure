/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerLevelField
public import GibbsMeasure.Model.LatticeGauge.LocalAverageBound

/-!
# Local bounds on the averaged fields of the levels of the tower

The averaged fields of the tower (`levelField`, CMP 98 (1985), 17, (52)–(53)) indexed by the
level `i ≤ K` (`levelFieldN`, `levelGaugeN`: `levelFieldN_succ`, `levelGaugeN_succ`,
`levelFieldN_gaugeTransform`), and bounds on them near one block that read the field only near
that block (CMP 98 Propositions 1–2 assume every plaquette small):

* `norm_plaquetteHolonomy_levelFieldN_sub_one_le`: **Proposition 1 along the tower, near a
  site.** If the fine plaquettes within `r K` of `c` are within `a` of `1`, the radii satisfy
  `L r i + (3 d + 3) L + 1 ≤ r (i + 1)` and the smallness of Proposition 1 holds at each step,
  the plaquettes of level `i` within `r i` of the site of level `i` of `c` are within
  `Φ^{K-i}(a)` of `1`, `Φ(x) = L² x + C₀ (L² x)²` (from
  `norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_near`);
* `norm_levelFieldN_sub_one_le_of_towerIndex_eq`: **links inside a set of blocks.** The links
  of level `i ≥ i₀ ≥ t` with both ends in blocks of level `t` of a set `S` are within `b i` of
  `1` if the fine ones are, the plaquettes of level `i + 1` near the centres in `S` are within
  `δ (i + 1)` and `π / 2 (2 (d + 1) L)² δ (i + 1) + L b (i + 1) ≤ b i`
  (`norm_torusBlockAverageMap_sub_one_le_of_near`; the straight transports stay in the blocks
  of the two ends,
  `torusBlockIndex_torusBlockCenter_add_nsmul`);
* `iterate_sq_add_le_two_mul`, `mul_iterate_sq_add_le_one`: the arithmetic of Proposition 1
  along the levels (`iterate_sq_add_le`);
* `norm_levelFieldN_sub_one_le_of_near`: **the levels inside a small block.** With
  `L^{2j} a = ε₀`, `C₀ ε₀ ≤ 1/3`, the plaquettes within `4 (d + 1) L L^j` of `c` within `a` of
  `1` and the fine links of the block of level `K - j` of `c` within `d L^j a` of `1`, the links of
  level `i > K - j` in that block are within `L^{K-i} d L^j a + 8 π (d + 1)² L^{2(K-i)} a` of `1`.

The sites: the site of level `t` of a site of level `i + 1` is that of its block
(`towerIndex_succ_eq_towerIndex_torusBlockIndex`), and the links of an axial word from a block
centre with offsets in the block have both ends in the block
(`torusBlockIndex_of_mem_pathLinks_axialWord`).
-/

@[expose] public section

open Real Finset

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K : ℕ}

/-! ### Levels indexed by natural numbers -/

section LevelsN

variable (A L N K) in
/-- The averaged field of level `i ≤ K` of a field on the finest torus (`1` above `K`). -/
noncomputable def levelFieldN (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (i : ℕ) : LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A :=
  if h : i < K + 1 then levelField A L N K U ⟨i, h⟩ else fun _ ↦ 1

variable (A L N K) in
/-- The restricted gauge transformation of level `i ≤ K` (`1` above `K`). -/
noncomputable def levelGaugeN (u : (ι → ZMod (towerSize L N K)) → unitary A) (i : ℕ) :
    (ι → ZMod (towerSize L N i)) → unitary A :=
  if h : i < K + 1 then levelGauge A L N K u ⟨i, h⟩ else fun _ ↦ 1

@[simp]
theorem levelFieldN_self (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) :
    levelFieldN A L N K U K = U := by
  rw [levelFieldN, dite_eq_left (Nat.lt_succ_self K)]
  exact levelField_last K U

omit [Fintype ι] [LinearOrder ι] in
@[simp]
theorem levelGaugeN_self (u : (ι → ZMod (towerSize L N K)) → unitary A) :
    levelGaugeN A L N K u K = u := by
  rw [levelGaugeN, dite_eq_left (Nat.lt_succ_self K)]
  exact levelGauge_last K u

/-- Each level of the averaged fields is the one-step average of the next. -/
theorem levelFieldN_succ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}
    (hi : i < K) :
    levelFieldN A L N K U i =
      torusBlockAverageMap L (towerSize L N i) (levelFieldN A L N K U (i + 1)) := by
  rw [levelFieldN, levelFieldN, dite_eq_left (by omega), dite_eq_left (by omega)]
  exact levelField_castSucc K U ⟨i, hi⟩

omit [Fintype ι] [LinearOrder ι] in
/-- Each level of the restricted gauge transformations is the next restricted to the centres. -/
theorem levelGaugeN_succ (u : (ι → ZMod (towerSize L N K)) → unitary A) {i : ℕ} (hi : i < K)
    (z : ι → ZMod (towerSize L N i)) :
    levelGaugeN A L N K u i z =
      levelGaugeN A L N K u (i + 1) (torusBlockCenter L (towerSize L N i) z) := by
  rw [levelGaugeN, levelGaugeN, dite_eq_left (by omega), dite_eq_left (by omega)]
  exact congrFun (levelGauge_castSucc K u ⟨i, hi⟩) z

variable [NeZero L] [NeZero N]

/-- **Gauge covariance of the averaged fields** of every level `i ≤ K`. -/
theorem levelFieldN_gaugeTransform (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i ≤ K) :
    levelFieldN A L N K
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) i =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (levelGaugeN A L N K u i) (levelFieldN A L N K U i) := by
  rw [levelFieldN, levelFieldN, levelGaugeN, dite_eq_left (by omega), dite_eq_left (by omega),
    dite_eq_left (by omega)]
  exact levelField_gaugeTransform K u U ⟨i, by omega⟩

end LevelsN

/-! ### Sites of the levels and of the blocks -/

section Sites

variable [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
/-- The site of level `t` of a site of level `i + 1` is the site of level `t` of its block. -/
theorem towerIndex_succ_eq_towerIndex_torusBlockIndex {t i : ℕ} (hti : t ≤ i)
    (y : ι → ZMod (towerSize L N (i + 1))) :
    towerIndex L N (i + 1) t y = towerIndex L N i t (torusBlockIndex L (towerSize L N i) y) := by
  funext μ
  have h1 : (torusBlockIndex L (towerSize L N i) y μ).val = (y μ).val / L :=
    val_torusBlockIndex (L := L) (N := towerSize L N i) _ μ
  change (((y μ).val / L ^ (i + 1 - t) : ℕ) : ZMod (towerSize L N t)) =
    (((torusBlockIndex L (towerSize L N i) y μ).val / L ^ (i - t) : ℕ) : ZMod (towerSize L N t))
  rw [h1, Nat.div_div_eq_div_mul, ← pow_succ']
  congr 3
  omega

omit [Fintype ι] [LinearOrder ι] in
/-- **The straight path from a block centre**: the sites `y + s e_μ`, `s ≤ L`, from the centre
`y` of the block `z` lie in `z` or in `z + e_μ`. -/
theorem torusBlockIndex_torusBlockCenter_add_nsmul [DecidableEq ι] {M : ℕ} [NeZero M]
    (z : ι → ZMod M) (μ : ι) {s : ℕ} (hs : s ≤ L) :
    torusBlockIndex L M (torusBlockCenter L M z + s • (Pi.single μ 1 : ι → ZMod (L * M))) = z ∨
      torusBlockIndex L M (torusBlockCenter L M z + s • (Pi.single μ 1 : ι → ZMod (L * M))) =
        z + Pi.single μ 1 := by
  have hL := NeZero.pos L
  have hL2 : L / 2 < L := Nat.div_lt_self hL (by norm_num)
  by_cases h : s < L - L / 2
  · left
    have e : s • (Pi.single μ 1 : ι → ZMod (L * M)) =
        fun ν ↦ (((Pi.single μ (s : ℤ) : ι → ℤ) ν : ℤ) : ZMod (L * M)) := by
      funext ν
      by_cases hν : ν = μ
      · subst hν
        simp
      · simp [hν]
    rw [e]
    refine (torusBlockIndex_torusBlockOffset_torusBlockCenter_add z fun ν ↦ ?_).1
    by_cases hν : ν = μ
    · subst hν
      simp only [Pi.single_eq_same]
      omega
    · simp only [Pi.single_eq_of_ne hν]
      omega
  · right
    have e : torusBlockCenter L M z + s • (Pi.single μ 1 : ι → ZMod (L * M)) =
        torusBlockCenter L M (z + Pi.single μ 1) +
          fun ν ↦ (((Pi.single μ ((s : ℤ) - L) : ι → ℤ) ν : ℤ) : ZMod (L * M)) := by
      rw [torusBlockCenter_add_single]
      funext ν
      by_cases hν : ν = μ
      · subst hν
        simp only [Pi.add_apply, Pi.mul_apply, Pi.natCast_apply, Pi.single_eq_same, mul_one,
          nsmul_eq_mul, Int.cast_sub, Int.cast_natCast]
        ring
      · simp [Pi.single_apply, hν]
    rw [e]
    refine (torusBlockIndex_torusBlockOffset_torusBlockCenter_add (z + Pi.single μ 1)
      fun ν ↦ ?_).1
    by_cases hν : ν = μ
    · subst hν
      simp only [Pi.single_eq_same]
      omega
    · simp only [Pi.single_eq_of_ne hν]
      omega

omit [Fintype ι] [LinearOrder ι] in
/-- **The axial contours inside a block**: every link of the axial word of offset `n`,
`-⌊L/2⌋ ≤ n < L - ⌊L/2⌋`, from the centre of the block `z` has both ends in `z`. -/
theorem torusBlockIndex_of_mem_pathLinks_axialWord [Finite ι] [DecidableEq ι] {M : ℕ}
    [NeZero M] {o : List ι} (ho : o.Nodup) (z : ι → ZMod M) {n : ι → ℤ}
    (hn : ∀ ν, -((L / 2 : ℕ) : ℤ) ≤ n ν ∧ n ν < L - (L / 2 : ℕ))
    {l : LatticeLink (ι → ZMod (L * M)) ι}
    (hl : l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L M z) (axialWord o n)) :
    torusBlockIndex L M l.site = z ∧ torusBlockIndex L M (l.site + Pi.single l.dir 1) = z := by
  have := Fintype.ofFinite ι
  have hL := NeZero.pos L
  have hL2 : L / 2 < L := Nat.div_lt_self hL (by norm_num)
  obtain ⟨q, hq, hqd, hsite⟩ := exists_eq_of_mem_pathLinks_axialWord
    (e := fun μ ↦ Pi.single μ (1 : ZMod (L * M))) ho (n := n) (p := 0)
    (fun κ ↦ ⟨min_le_left _ _, le_max_left _ _⟩) (fun κ _ ↦ rfl)
    (x := torusBlockCenter L M z) (l := l) (by simpa using hl)
  rw [sum_zsmul_single_one] at hsite
  have hb : ∀ κ, -((L / 2 : ℕ) : ℤ) ≤ q κ ∧ q κ < L - (L / 2 : ℕ) := fun κ ↦ by
    have h1 := hq κ
    have h2 := hn κ
    constructor
    · exact (le_min (by omega) h2.1).trans h1.1
    · exact h1.2.trans_lt (max_lt (by omega) h2.2)
  refine ⟨?_, ?_⟩
  · rw [hsite]
    exact (torusBlockIndex_torusBlockOffset_torusBlockCenter_add z hb).1
  · have e : l.site + Pi.single l.dir 1 = torusBlockCenter L M z +
        fun ν ↦ ((q ν + (Pi.single l.dir (1 : ℤ) : ι → ℤ) ν : ℤ) : ZMod (L * M)) := by
      rw [hsite]
      funext ν
      by_cases hν : ν = l.dir
      · subst hν
        simp [add_assoc]
      · simp [Pi.single_apply, hν]
    rw [e]
    refine (torusBlockIndex_torusBlockOffset_torusBlockCenter_add z fun ν ↦ ?_).1
    by_cases hν : ν = l.dir
    · rw [hν]
      have h1 := hq l.dir
      have h2 := hn l.dir
      simp only [Pi.single_eq_same]
      constructor
      · have := (le_min (by omega) h2.1).trans h1.1
        omega
      · exact lt_of_le_of_lt hqd (max_lt (by omega) h2.2)
    · simp only [Pi.single_eq_of_ne hν, add_zero]
      exact hb ν

end Sites

/-! ### Plaquettes and links of the levels near a block -/

section Near

variable [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [NeZero N] in
theorem le_towerSize (i : ℕ) : N ≤ towerSize L N i := by
  rw [towerSize_eq]
  exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) i)

/-- **Proposition 1 along the tower, near a site** (T. Bałaban, CMP 98 (1985), 17, the iteration
of (51), localised): if the plaquettes of `U` within `r K` of the fine site `c` are within `a` of
`1`, the radii satisfy `L r i + (3 d + 3) L + 1 ≤ r (i + 1)` and the smallness condition of
Proposition 1 holds at every step from `K` down to `i₀`, then every plaquette of level
`i ≥ i₀` within `r i` of the site of level `i` of `c` is within `Φ^{K - i}(a)` of `1`,
`Φ(x) = L² x + C₀ (L² x)²`, `C₀ = 432 κ²`, `κ = π (d + 1) (2 d + 3)`. -/
theorem norm_plaquetteHolonomy_levelFieldN_sub_one_le
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (c : ι → ZMod (towerSize L N K))
    {a : ℝ} {r : ℕ → ℝ} {i₀ : ℕ}
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, torusDist p.site c ≤ r K →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ a)
    (hr : ∀ i, i₀ ≤ i → i < K → L * r i + ((3 * Fintype.card ι + 3) * L + 1) ≤ r (i + 1))
    (hsmall : ∀ i, i₀ ≤ i → i < K →
      42 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) * (L ^ 2 *
        (fun x ↦ (L : ℝ) ^ 2 * x + 432 * (π * (Fintype.card ι + 1) *
          (2 * Fintype.card ι + 3)) ^ 2 * (L ^ 2 * x) ^ 2)^[K - (i + 1)] a) ≤ 1)
    {i : ℕ} (hi₀ : i₀ ≤ i) (hiK : i ≤ K) (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι)
    (hp : torusDist p.site (towerIndex L N K i c) ≤ r i) :
    ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U i) p : unitary A) : A) - 1‖ ≤
      (fun x ↦ (L : ℝ) ^ 2 * x + 432 * (π * (Fintype.card ι + 1) *
        (2 * Fintype.card ι + 3)) ^ 2 * (L ^ 2 * x) ^ 2)^[K - i] a := by
  set Φ := fun x : ℝ ↦ (L : ℝ) ^ 2 * x + 432 * (π * (Fintype.card ι + 1) *
    (2 * Fintype.card ι + 3)) ^ 2 * (L ^ 2 * x) ^ 2 with hΦ
  have key : ∀ m i, i + m = K → i₀ ≤ i →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι,
      torusDist p.site (towerIndex L N K i c) ≤ r i →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U i) p : unitary A) : A) - 1‖ ≤
        Φ^[m] a := by
    intro m
    induction m with
    | zero =>
      intro i hi _ p hp
      obtain rfl : K = i := by omega
      rw [towerIndex_self] at hp
      rw [levelFieldN_self, Function.iterate_zero, id]
      exact hU p hp
    | succ m ih =>
      intro i hi hi₀ p hp
      have hiK : i < K := by omega
      have hN' : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N i :=
        hN.trans (Nat.mul_le_mul_left L (le_towerSize i))
      obtain ⟨z, μ, ν, hμν⟩ := p
      change torusDist z (towerIndex L N K i c) ≤ r i at hp
      rw [levelFieldN_succ U hiK, Function.iterate_succ_apply']
      refine norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_near _ z hμν
        (fun p' hp' ↦ ih (i + 1) (by omega) (by omega) p' ?_) hN' ?_
      · have h1 := Abelian.torusDist_torusBlockCenter_le_mul (n := L) (N := towerSize L N i)
          (towerIndex L N K (i + 1) c) z
        rw [torusBlockIndex_towerIndex_succ (by omega), torusDist_comm _ z] at h1
        have h1' : torusDist (torusBlockCenter L (towerSize L N i) z)
            (towerIndex L N K (i + 1) c) ≤ _ := (torusDist_comm _ _).trans_le h1
        refine (torusDist_triangle p'.site (torusBlockCenter L (towerSize L N i) z)
          (towerIndex L N K (i + 1) c)).trans ?_
        have h3 := hr i hi₀ hiK
        have h4 : (L : ℝ) * torusDist z (towerIndex L N K i c) ≤ L * r i :=
          mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg L)
        have h5 : torusDist p'.site (torusBlockCenter L (towerSize L N i) z) ≤
            (2 * Fintype.card ι + 3) * L + 1 := hp'
        linarith
      · have h := hsmall i hi₀ hiK
        rwa [show K - (i + 1) = m by omega] at h
  exact key (K - i) i (by omega) hi₀ p hp

/-- **The links of the levels inside a set of blocks of level `t`** (T. Bałaban, CMP 98 (1985),
17, Proposition 1 with the straight transports): if the links of `V` with both ends in blocks of
level `t` in `S` are within `b K` of `1`, the plaquettes of level `i + 1` near the centres of the
blocks of level `i` in `S` are within `δ (i + 1)` of `1`, and
`π / 2 (2 (d + 1) L)² δ (i + 1) + L b (i + 1) ≤ b i` for `i₀ ≤ i < K`, `t ≤ i₀`, then every link
of level `i ≥ i₀` with both ends in blocks of `S` is within `b i` of `1` (`i₀ = t + 1`: the levels
above `t`; `i₀ = t`: level `t` as well). A single block is `S = {c_t}`; the straight
transport of a link stays in the blocks of its two ends. -/
theorem norm_levelFieldN_sub_one_le_of_towerIndex_eq
    (hN : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N)
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {t i₀ : ℕ} (hti₀ : t ≤ i₀)
    (S : Set (ι → ZMod (towerSize L N t))) {b δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i)
    (hV : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, towerIndex L N K t l.site ∈ S →
      towerIndex L N K t (l.site + Pi.single l.dir 1) ∈ S → ‖((V l : unitary A) : A) - 1‖ ≤ b K)
    (hp : ∀ i, i₀ ≤ i → i < K → ∀ z : ι → ZMod (towerSize L N i), towerIndex L N i t z ∈ S →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N (i + 1))) ι,
        torusDist p.site (torusBlockCenter L (towerSize L N i) z) ≤
          2 * (Fintype.card ι + 1) * L + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K V (i + 1)) p : unitary A) :
          A) - 1‖ ≤ δ (i + 1))
    (hb : ∀ i, i₀ ≤ i → i < K →
      π / 2 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ (i + 1)) + L * b (i + 1) ≤ b i)
    {i : ℕ} (hti : i₀ ≤ i) (hiK : i ≤ K) (l : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hl : towerIndex L N i t l.site ∈ S)
    (hl' : towerIndex L N i t (l.site + Pi.single l.dir 1) ∈ S) :
    ‖((levelFieldN A L N K V i l : unitary A) : A) - 1‖ ≤ b i := by
  have key : ∀ m i, i + m = K → i₀ ≤ i → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      towerIndex L N i t l.site ∈ S → towerIndex L N i t (l.site + Pi.single l.dir 1) ∈ S →
      ‖((levelFieldN A L N K V i l : unitary A) : A) - 1‖ ≤ b i := by
    intro m
    induction m with
    | zero =>
      intro i hi _ l hl hl'
      obtain rfl : K = i := by omega
      rw [levelFieldN_self]
      exact hV l hl hl'
    | succ m ih =>
      intro i hi hti l hl hl'
      have hiK : i < K := by omega
      have hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * towerSize L N i :=
        hN.trans (Nat.mul_le_mul_left L (le_towerSize i))
      rw [levelFieldN_succ V hiK]
      have hin : ∀ s ≤ L, towerIndex L N (i + 1) t (torusBlockCenter L (towerSize L N i) l.site +
          s • (Pi.single l.dir 1 : ι → ZMod (L * towerSize L N i))) ∈ S := fun s hs ↦ by
        refine Set.mem_of_eq_of_mem
          (towerIndex_succ_eq_towerIndex_torusBlockIndex (hti₀.trans hti) _) ?_
        rcases torusBlockIndex_torusBlockCenter_add_nsmul l.site l.dir hs with h | h
        · exact Set.mem_of_eq_of_mem (congrArg (towerIndex L N i t) h) hl
        · exact Set.mem_of_eq_of_mem (congrArg (towerIndex L N i t) h) hl'
      refine (norm_torusBlockAverageMap_sub_one_le_of_near (V := levelFieldN A L N K V (i + 1)) l
        (hδ (i + 1)) hRM (fun p hp' ↦ hp i hti hiK l.site hl p hp') (fun l'' hl'' ↦ ?_)).trans
        (hb i hti hiK)
      obtain ⟨s, hs, rfl⟩ := mem_pathLinks_replicate_true.1 hl''
      refine ih (i + 1) (by omega) (by omega) _ (hin s hs.le) ?_
      have e : torusBlockCenter L (towerSize L N i) l.site +
          s • (Pi.single l.dir 1 : ι → ZMod (L * towerSize L N i)) + Pi.single l.dir 1 =
          torusBlockCenter L (towerSize L N i) l.site +
            (s + 1) • (Pi.single l.dir 1 : ι → ZMod (L * towerSize L N i)) := by
        rw [succ_nsmul, add_assoc]
      exact Set.mem_of_eq_of_mem (congrArg (towerIndex L N (i + 1) t) e) (hin (s + 1) hs)
  exact key (K - i) i (by omega) hti l hl hl'

end Near

/-! ### The arithmetic of Proposition 1 along the levels -/

section Arithmetic

/-- **The iterates of Proposition 1 stay within twice the scaled bound**: `Φᵐ(a) ≤ 2 L^{2m} a`,
`Φ(x) = L² x + C (L² x)²`, when `L ≥ 2`, `C ε₀ ≤ 1/3` and `L^{2m} a ≤ ε₀` (`iterate_sq_add_le`). -/
theorem iterate_sq_add_le_two_mul {L C ε₀ a : ℝ} (hL : 2 ≤ L) (hC : 0 ≤ C)
    (hCε : C * ε₀ ≤ 1 / 3) (ha : 0 ≤ a) {m : ℕ} (hm : L ^ (2 * m) * a ≤ ε₀) :
    (fun x ↦ L ^ 2 * x + C * (L ^ 2 * x) ^ 2)^[m] a ≤ 2 * (L ^ (2 * m) * a) := by
  have h := iterate_sq_add_le hL hC hCε ha m hm
  have hb0 : 0 ≤ L ^ (2 * m) * a := mul_nonneg (pow_nonneg (by linarith) _) ha
  have hCb : C * (L ^ (2 * m) * a) ≤ 1 / 3 := (mul_le_mul_of_nonneg_left hm hC).trans hCε
  have h' : 2 * C * (L ^ (2 * m) * a) ^ 2 ≤ 2 * (1 / 3) * (L ^ (2 * m) * a) := by
    have e : 2 * C * (L ^ (2 * m) * a) ^ 2 = 2 * (C * (L ^ (2 * m) * a)) * (L ^ (2 * m) * a) := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) hb0
  linarith

/-- **The smallness of Proposition 1 along the levels**: `42 κ L² Φᵐ(a) ≤ 1`,
`Φ(x) = L² x + 432 κ² (L² x)²`, when `L ≥ 2`, `κ ≥ 1`, `432 κ² ε₀ ≤ 1/3` and
`L^{2(m + 1)} a ≤ ε₀`. -/
theorem mul_iterate_sq_add_le_one {L κ ε₀ a : ℝ} (hL : 2 ≤ L) (hκ : 1 ≤ κ)
    (hC : 432 * κ ^ 2 * ε₀ ≤ 1 / 3) (ha : 0 ≤ a) {m : ℕ} (hm : L ^ (2 * (m + 1)) * a ≤ ε₀) :
    42 * κ * (L ^ 2 * (fun x ↦ L ^ 2 * x + 432 * κ ^ 2 * (L ^ 2 * x) ^ 2)^[m] a) ≤ 1 := by
  have hL0 : 0 ≤ L := by linarith
  have hε₀ : 0 ≤ ε₀ := (mul_nonneg (pow_nonneg hL0 _) ha).trans hm
  have hm' : L ^ (2 * m) * a ≤ ε₀ := by
    refine le_trans ?_ hm
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) ha
  have h1 := iterate_sq_add_le_two_mul hL (by positivity) hC ha hm'
  have h2 : L ^ 2 * (L ^ (2 * m) * a) ≤ ε₀ := by
    calc L ^ 2 * (L ^ (2 * m) * a) = L ^ (2 * (m + 1)) * a := by ring
      _ ≤ ε₀ := hm
  have h3 : L ^ 2 * (fun x ↦ L ^ 2 * x + 432 * κ ^ 2 * (L ^ 2 * x) ^ 2)^[m] a ≤ 2 * ε₀ := by
    have := mul_le_mul_of_nonneg_left h1 (pow_nonneg hL0 2)
    linarith
  have h84 : 84 * κ * ε₀ ≤ 1 := by
    have : κ * ε₀ ≤ κ * (κ * ε₀) := by
      have : 0 ≤ κ * ε₀ := mul_nonneg (by linarith) hε₀
      nlinarith
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 42 * κ)
  linarith

end Arithmetic

/-! ### The levels near a small block -/

section Cell

variable [NeZero L] [NeZero N]

/-- **The links of the levels inside a small block** (T. Bałaban, CMP 98 (1985), 17,
Propositions 1–2, localised to a block). Let `c` be a fine site, `j ≤ K`, `L ≥ 2`,
`2 ((2 d + 3) L + 1) ≤ L N`, `L^{2j} a = ε₀` with `C₀ ε₀ ≤ 1/3` (`C₀ = 432 κ²`,
`κ = π (d + 1) (2 d + 3)`). If the plaquettes of `V` within `4 (d + 1) L L^j` of `c` are within
`a` of `1` and the links of `V` with both ends in the block of level `K - j` of `c` are within
`d L^j a` of `1`, then every link of level `i > K - j` with both ends in that block is within
`L^{K-i} d L^j a + 8 π (d + 1)² L^{2(K-i)} a` of `1`. -/
theorem norm_levelFieldN_sub_one_le_of_near (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (c : ι → ZMod (towerSize L N K))
    {j : ℕ} (hjK : j ≤ K) {ε₀ a : ℝ} (ha : 0 ≤ a) (hLa : (L : ℝ) ^ (2 * j) * a = ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * (L : ℝ) ^ j →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ a)
    (hfine : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      towerIndex L N K (K - j) l.site = towerIndex L N K (K - j) c →
      towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c →
      ‖((V l : unitary A) : A) - 1‖ ≤ Fintype.card ι * (L : ℝ) ^ j * a)
    {i : ℕ} (hti : K - j < i) (hiK : i ≤ K) (l : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hl : towerIndex L N i (K - j) l.site = towerIndex L N K (K - j) c)
    (hl' : towerIndex L N i (K - j) (l.site + Pi.single l.dir 1) = towerIndex L N K (K - j) c) :
    ‖((levelFieldN A L N K V i l : unitary A) : A) - 1‖ ≤
      (L : ℝ) ^ (K - i) * (Fintype.card ι * (L : ℝ) ^ j * a) +
        2 * (4 * π * (Fintype.card ι + 1) ^ 2) * ((L : ℝ) ^ (2 * (K - i)) * a) := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hκ1 : 1 ≤ π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := by
    have h1 : (1 : ℝ) ≤ π * (Fintype.card ι + 1) := by nlinarith [Real.two_le_pi]
    exact one_le_mul_of_one_le_of_one_le h1 (by linarith)
  have hC0 : (0 : ℝ) ≤ 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 := by
    positivity
  have key : ∀ m, m ≤ j → (L : ℝ) ^ (2 * m) * a ≤ ε₀ := fun m hm ↦ by
    rw [← hLa]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) ha
  have hR0 : (0 : ℝ) ≤ (3 * Fintype.card ι + 3) * L + 1 := by positivity
  -- the plaquettes of the levels near `c`
  have hplaq : ∀ i', K - j ≤ i' → i' ≤ K →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N i')) ι,
      torusDist p.site (towerIndex L N K i' c) ≤
        (Fintype.card ι + ((3 * Fintype.card ι + 3) * L + 1)) * (L : ℝ) ^ (i' - (K - j)) -
          ((3 * Fintype.card ι + 3) * L + 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K V i') p : unitary A) : A) - 1‖ ≤
        (fun x ↦ (L : ℝ) ^ 2 * x + 432 * (π * (Fintype.card ι + 1) *
          (2 * Fintype.card ι + 3)) ^ 2 * (L ^ 2 * x) ^ 2)^[K - i'] a := by
    intro i' h1 h2 p hp'
    refine norm_plaquetteHolonomy_levelFieldN_sub_one_le hN V c
      (r := fun i ↦ (Fintype.card ι + ((3 * Fintype.card ι + 3) * L + 1)) *
        (L : ℝ) ^ (i - (K - j)) - ((3 * Fintype.card ι + 3) * L + 1)) (i₀ := K - j)
      (fun p hp'' ↦ hp p (hp''.trans ?_)) (fun i hi hiK ↦ ?_)
      (fun i hi hiK ↦ mul_iterate_sq_add_le_one hLR hκ1 hC ha (key _ (by omega))) h1 h2 p hp'
    · rw [show K - (K - j) = j by omega]
      have hP : (0 : ℝ) ≤ (L : ℝ) ^ j := by positivity
      have hdL : (Fintype.card ι : ℝ) + 1 ≤ (Fintype.card ι + 1) * L := by nlinarith
      nlinarith
    · rw [show i + 1 - (K - j) = (i - (K - j)) + 1 by omega, pow_succ]
      have hP : 0 ≤ (L : ℝ) ^ (i - (K - j)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hLR hR0]
  have hN' : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N := le_trans (by nlinarith) hN
  refine norm_levelFieldN_sub_one_le_of_towerIndex_eq hN' V (i₀ := K - j + 1) (Nat.le_succ _)
    {towerIndex L N K (K - j) c}
    (b := fun i ↦ (L : ℝ) ^ (K - i) * (Fintype.card ι * (L : ℝ) ^ j * a) +
      2 * (4 * π * (Fintype.card ι + 1) ^ 2) * ((L : ℝ) ^ (2 * (K - i)) * a))
    (δ := fun i ↦ (fun x ↦ (L : ℝ) ^ 2 * x + 432 * (π * (Fintype.card ι + 1) *
      (2 * Fintype.card ι + 3)) ^ 2 * (L ^ 2 * x) ^ 2)^[K - i] a)
    (fun i ↦ iterate_sq_add_nonneg hC0 ha _) (fun l h1 h2 ↦ (hfine l h1 h2).trans ?_) ?_ ?_
    hti hiK l hl hl'
  · have : (0 : ℝ) ≤ 2 * (4 * π * (Fintype.card ι + 1) ^ 2) * a := by positivity
    simp only [Nat.sub_self, pow_zero, one_mul, mul_zero]
    linarith
  · intro i hti hiK z hz p hp
    refine hplaq (i + 1) (by omega) (by omega) p ?_
    have hci : towerIndex L N i (K - j) (towerIndex L N K i c) = towerIndex L N K (K - j) c :=
      LargeField.towerIndex_towerIndex (Nat.le_of_succ_le hti) hiK.le c
    have hzc : torusDist z (towerIndex L N K i c) ≤
        Fintype.card ι * ((L : ℝ) ^ (i - (K - j)) - 1) := by
      have h := torusDist_le_pow_mul_torusDist_towerIndex (L := L) (N := N) (k := i)
        (i := K - j) (Nat.le_of_succ_le hti) z (towerIndex L N K i c)
      rw [Set.mem_singleton_iff.1 hz, hci, torusDist_self, mul_zero, zero_add] at h
      exact h
    have h1 := Abelian.torusDist_torusBlockCenter_le_mul (n := L) (N := towerSize L N i)
      (towerIndex L N K (i + 1) c) z
    rw [torusBlockIndex_towerIndex_succ (by omega), torusDist_comm _ z] at h1
    have h1' : torusDist (M := towerSize L N (i + 1)) (torusBlockCenter L (towerSize L N i) z)
        (towerIndex L N K (i + 1) c) ≤ _ := (torusDist_comm _ _).trans_le h1
    refine (torusDist_triangle p.site (torusBlockCenter L (towerSize L N i) z)
      (towerIndex L N K (i + 1) c)).trans ?_
    rw [show i + 1 - (K - j) = (i - (K - j)) + 1 by omega, pow_succ]
    have hP : (L : ℝ) ≤ (L : ℝ) ^ (i - (K - j)) := le_self_pow₀ (by linarith) (by omega)
    have hPL : 4 ≤ (L : ℝ) ^ (i - (K - j)) * L := by nlinarith
    have hRP := mul_le_mul_of_nonneg_left hPL hR0
    have hLz := mul_le_mul_of_nonneg_left hzc hL0
    have hp' : torusDist p.site (torusBlockCenter L (towerSize L N i) z) ≤
        2 * (Fintype.card ι + 1) * L + 1 := hp
    have hdL : (0 : ℝ) ≤ Fintype.card ι * L := by positivity
    nlinarith
  · intro i hti hiK
    rw [show K - i = K - (i + 1) + 1 by omega]
    have h1 := iterate_sq_add_le_two_mul hLR hC0 hC ha (key (K - (i + 1)) (by omega))
    have hX0 : 0 ≤ (L : ℝ) ^ (2 * (K - (i + 1))) * a := by positivity
    have hc : (0 : ℝ) ≤ π / 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := by positivity
    have e1 := mul_le_mul_of_nonneg_left h1 hc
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
        (fun x ↦ (L : ℝ) ^ 2 * x + 432 * (π * (Fintype.card ι + 1) *
          (2 * Fintype.card ι + 3)) ^ 2 * (L ^ 2 * x) ^ 2)^[K - (i + 1)] a) ≤
        4 * π * (Fintype.card ι + 1) ^ 2 * ((L : ℝ) ^ 2 * ((L : ℝ) ^ (2 * (K - (i + 1))) * a)) := by
      rw [← mul_assoc]
      exact e1.trans_eq e2
    rw [e3, pow_succ (L : ℝ) (K - (i + 1))]
    linarith
end Cell

end LatticeGauge
