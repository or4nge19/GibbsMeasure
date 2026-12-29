/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexTowerSpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.ComplexTowerLocal

/-!
# The `k`-step average read on a region of the tower, at every level (AVG-X (b), part 1)

The coarse links of a domain sequence read the fine field only in their cones (CMP 99 (1985), 75,
(1.12)–(1.13); `LargeField.MixedDataLocality`), where the layered regularity of the domains is a
constant-scale regularity. A link of `Λ_j` lives on the level `K - j` of the tower, and its datum
is the average `levelLogC A L N K Z (K - j)` of the finest field. This file localizes the averages
at every level `m` to a family of regions `Rg j` of the levels `m ≤ j ≤ k` of the tower, closed
under the reading of one step: the sites within `R + 2` of the block centre of a site of `Rg j`
lie in `Rg (j + 1)`, `R = coarsePlaquetteRadius ι L` (the hypothesis of
`exists_levelLogC_le_of_near`). The regions below the level `m` are not read.

* `levelLogC_apply_congr_of_region`: on the links of level `m` based in `Rg m`, the average depends
  only on the field on the links based in `Rg k`.
* `regionLevelLogC A L N Rg k Z m`: the averages with the field cut to the region before every
  step (`Set.indicator` of the links based in `Rg j`), in the recursion of `levelLogC`. They agree
  with `levelLogC` on the links based in `Rg m` (`regionLevelLogC_apply_of_mem`), and every step
  reads a field which is `0` off the region: analyticity and bounds need hypotheses on the region
  only.
* `exists_regionLevelLogC_le`: **Proposition 1 along the cut tower, at every level**, with
  hypotheses on the region only (links based in `Rg k` at most `η a`, plaquettes based in `Rg k`
  within `η² b`): the cut average of level `m` is analytic at the field, with the tower bounds of
  `k - m` steps on `Rg m`. Every step reads a field which is the cut field near the block centres
  of the next region (closure) and `0` off it, so the localized step (`exists_towerStep_of_near`)
  and the uniform ball of analyticity of one step (`exists_ball_coarseLogC`) apply.

The coarsest level `m = 0` is the `k`-step constraint: `regionIterCoarseLogC A L N Rg k` is the cut
average of level `0`, and `iterCoarseLogC_apply_congr_of_region`,
`regionIterCoarseLogC_apply_of_mem`, `exists_regionIterCoarseLogC_le` are the specialisations
(`levelLogC_zero`). The level `m` of the tower over `N` is the tower over `towerSize L N m`
(`towerSize_add`), but not definitionally: the statements are made at the level `m` of one tower.
-/

@[expose] public section

open Complex Metric

namespace LatticeGauge

/-- **The tower over a level is the tower from that level**: `n_{m + k} = (n_m)_k`. The two sides
are not definitionally equal for a variable `k`. -/
theorem towerSize_add (L N m : ℕ) : ∀ k, towerSize L N (m + k) = towerSize L (towerSize L N m) k
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc, towerSize_succ, towerSize_succ, towerSize_add L N m k]

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N]

/-! ### Locality along the tower -/

section Locality

/-- **Locality of the averages along regions closed under one step**: on a link of level `m` based
in `Rg m`, `levelLogC` depends only on the field on the links based in `Rg k`. -/
theorem levelLogC_apply_congr_of_region (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))) :
    ∀ (k : ℕ) (m : Fin (k + 1)), (∀ j, (m : ℕ) ≤ j → j < k → ∀ x ∈ Rg j,
        ∀ y : ι → ZMod (towerSize L N (j + 1)),
        torusDist y (torusBlockCenter L (towerSize L N j) x) ≤ coarsePlaquetteRadius ι L + 2 →
        y ∈ Rg (j + 1)) →
      ∀ Y Y' : LatticeLink (ι → ZMod (towerSize L N k)) ι → A,
        (∀ l, l.site ∈ Rg k → Y l = Y' l) → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
          c.site ∈ Rg m → levelLogC A L N k Y m c = levelLogC A L N k Y' m c
  | 0, m, _, Y, Y', hY, c, hc => by
    obtain rfl : m = Fin.last 0 := Fin.ext (Nat.lt_one_iff.1 m.isLt)
    rw [levelLogC_last, levelLogC_last]
    exact hY c hc
  | k + 1, m, hRg, Y, Y', hY, c, hc => by
    induction m using Fin.lastCases with
    | last =>
      rw [levelLogC_last, levelLogC_last]
      exact hY c hc
    | cast m =>
      rw [levelLogC_succ_castSucc, levelLogC_succ_castSucc]
      refine levelLogC_apply_congr_of_region Rg k m (fun j hmj hj ↦ hRg j hmj (by omega))
        _ _ (fun l hl ↦ ?_) c hc
      refine coarseLogC_apply_eq_of_eqOn l fun l' hl' ↦ hY l' (hRg k
        (by rw [Fin.val_castSucc]; exact Nat.lt_succ_iff.1 m.isLt) (by omega) l.site hl _ ?_)
      refine hl'.trans ?_
      unfold coarsePlaquetteRadius
      push_cast
      nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]

/-- **Locality of the `k`-step constraint** (`levelLogC_apply_congr_of_region` at the coarsest
level): on a coarse link based in `Rg 0`, `iterCoarseLogC` depends only on the field on the links
based in `Rg k`. -/
theorem iterCoarseLogC_apply_congr_of_region (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))) :
    ∀ k : ℕ, (∀ j < k, ∀ x ∈ Rg j, ∀ y : ι → ZMod (towerSize L N (j + 1)),
        torusDist y (torusBlockCenter L (towerSize L N j) x) ≤ coarsePlaquetteRadius ι L + 2 →
        y ∈ Rg (j + 1)) →
      ∀ Y Y' : LatticeLink (ι → ZMod (towerSize L N k)) ι → A,
        (∀ l, l.site ∈ Rg k → Y l = Y' l) → ∀ c, c.site ∈ Rg 0 →
          iterCoarseLogC A L N k Y c = iterCoarseLogC A L N k Y' c := fun k hRg Y Y' hY c hc ↦ by
  have h := levelLogC_apply_congr_of_region Rg k 0 (fun j _ hj ↦ hRg j hj) Y Y' hY c hc
  rwa [levelLogC_zero, levelLogC_zero] at h

end Locality

/-! ### The tower cut to the regions -/

section Region

open Classical in
variable (A L N) in
/-- **The averages cut to the regions**: before each step from level `j + 1`, the field is cut to
the links based in `Rg (j + 1)` (`0` elsewhere); at the level `m` this is the average of `k - m`
cut steps (the recursion of `levelLogC`). -/
noncomputable def regionLevelLogC (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))) :
    (k : ℕ) → (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) →
      (j : Fin (k + 1)) → LatticeLink (ι → ZMod (towerSize L N j)) ι → A
  | 0, Z, j => Fin.lastCases (motive := fun j : Fin 1 ↦
      LatticeLink (ι → ZMod (towerSize L N j)) ι → A) Z (fun i ↦ i.elim0) j
  | k + 1, Z, j => Fin.lastCases (motive := fun j : Fin (k + 2) ↦
      LatticeLink (ι → ZMod (towerSize L N j)) ι → A) Z
      (fun i ↦ regionLevelLogC Rg k
        (coarseLogC L (towerSize L N k) ({l | l.site ∈ Rg (k + 1)}.indicator Z)) i) j

omit [NeZero L] [NeZero N] in
@[simp]
theorem regionLevelLogC_last (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))) (k : ℕ)
    (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) :
    regionLevelLogC A L N Rg k Z (Fin.last k) = Z := by
  cases k <;> simp only [regionLevelLogC, Fin.lastCases_last]

omit [NeZero L] [NeZero N] in
theorem regionLevelLogC_succ_castSucc (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))) (k : ℕ)
    (Z : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → A) (m : Fin (k + 1)) :
    regionLevelLogC A L N Rg (k + 1) Z m.castSucc = regionLevelLogC A L N Rg k
      (coarseLogC L (towerSize L N k) ({l | l.site ∈ Rg (k + 1)}.indicator Z)) m := by
  simp only [regionLevelLogC, Fin.lastCases_castSucc]

variable (A L N) in
/-- **The `k`-step constraint cut to the regions**: the cut average of the coarsest level. -/
noncomputable def regionIterCoarseLogC (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))) (k : ℕ)
    (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) : LatticeLink (ι → ZMod N) ι → A :=
  regionLevelLogC A L N Rg k Z 0

omit [NeZero L] [NeZero N] in
theorem regionIterCoarseLogC_zero (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j)))
    (Z : LatticeLink (ι → ZMod (towerSize L N 0)) ι → A) :
    regionIterCoarseLogC A L N Rg 0 Z = Z :=
  regionLevelLogC_last Rg 0 Z

omit [NeZero L] [NeZero N] in
theorem regionIterCoarseLogC_succ (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))) (k : ℕ)
    (Z : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → A) :
    regionIterCoarseLogC A L N Rg (k + 1) Z = regionIterCoarseLogC A L N Rg k
      (coarseLogC L (towerSize L N k) ({l | l.site ∈ Rg (k + 1)}.indicator Z)) :=
  regionLevelLogC_succ_castSucc Rg k Z 0

/-- **The cut averages are the averages on the links of level `m` based in `Rg m`.** -/
theorem regionLevelLogC_apply_of_mem (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))) :
    ∀ (k : ℕ) (m : Fin (k + 1)), (∀ j, (m : ℕ) ≤ j → j < k → ∀ x ∈ Rg j,
        ∀ y : ι → ZMod (towerSize L N (j + 1)),
        torusDist y (torusBlockCenter L (towerSize L N j) x) ≤ coarsePlaquetteRadius ι L + 2 →
        y ∈ Rg (j + 1)) →
      ∀ (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A)
        (c : LatticeLink (ι → ZMod (towerSize L N m)) ι), c.site ∈ Rg m →
        regionLevelLogC A L N Rg k Z m c = levelLogC A L N k Z m c
  | 0, m, _, Z, c, _ => by
    obtain rfl : m = Fin.last 0 := Fin.ext (Nat.lt_one_iff.1 m.isLt)
    rw [regionLevelLogC_last, levelLogC_last]
  | k + 1, m, hRg, Z, c, hc => by
    induction m using Fin.lastCases with
    | last => rw [regionLevelLogC_last, levelLogC_last]
    | cast m =>
      rw [regionLevelLogC_succ_castSucc, levelLogC_succ_castSucc,
        regionLevelLogC_apply_of_mem Rg k m (fun j hmj hj ↦ hRg j hmj (by omega)) _ c hc]
      refine levelLogC_apply_congr_of_region Rg k m (fun j hmj hj ↦ hRg j hmj (by omega)) _ _
        (fun l hl ↦ ?_) c hc
      refine coarseLogC_apply_eq_of_eqOn l fun l' hl' ↦ ?_
      have hmem : l'.site ∈ Rg (k + 1) := by
        refine hRg k (by rw [Fin.val_castSucc]; exact Nat.lt_succ_iff.1 m.isLt) (by omega)
          l.site hl _ (hl'.trans ?_)
        unfold coarsePlaquetteRadius
        push_cast
        nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
      exact Set.indicator_of_mem (s := {l : LatticeLink _ ι | l.site ∈ Rg (k + 1)}) hmem Z

/-- **The cut tower is the tower on the coarse links of `Rg 0`** (`regionLevelLogC_apply_of_mem`
at the coarsest level). -/
theorem regionIterCoarseLogC_apply_of_mem (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))) :
    ∀ k : ℕ, (∀ j < k, ∀ x ∈ Rg j, ∀ y : ι → ZMod (towerSize L N (j + 1)),
        torusDist y (torusBlockCenter L (towerSize L N j) x) ≤ coarsePlaquetteRadius ι L + 2 →
        y ∈ Rg (j + 1)) →
      ∀ (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) (c), c.site ∈ Rg 0 →
        regionIterCoarseLogC A L N Rg k Z c = iterCoarseLogC A L N k Z c :=
  fun k hRg Z c hc ↦ by
    rw [← levelLogC_zero]
    exact regionLevelLogC_apply_of_mem Rg k 0 (fun j _ hj ↦ hRg j hj) Z c hc

end Region

/-! ### Analyticity and bounds of the cut tower from the region -/

section Bounds

omit [Fintype ι] [NeZero N] in
/-- The field cut to a region has the plaquettes of the field on the plaquettes whose four links
are based in the region. -/
theorem plaquetteHolonomy_expField_indicator {M : ℕ} {R : Set (ι → ZMod M)}
    (Z : LatticeLink (ι → ZMod M) ι → A) (p : LatticePlaquette (ι → ZMod M) ι)
    (h₀ : p.site ∈ R) (h₁ : p.site + Pi.single p.dir1 1 ∈ R)
    (h₂ : p.site + Pi.single p.dir2 1 ∈ R) :
    plaquetteHolonomy (Pi.single · 1) (expField ({l | l.site ∈ R}.indicator Z)) p =
      plaquetteHolonomy (Pi.single · 1) (expField Z) p := by
  obtain ⟨x, μ, ν, h⟩ := p
  have hl (l : LatticeLink (ι → ZMod M) ι) (hl : l.site ∈ R) :
      expField ({l | l.site ∈ R}.indicator Z) l = expField Z l := by
    simp only [expField, Set.indicator_of_mem (s := {l : LatticeLink _ ι | l.site ∈ R}) hl Z]
  exact plaquetteHolonomy_congr _ x h (hl _ h₀) (hl _ h₁) (hl _ h₂) (hl _ h₀)

variable (A L) in
/-- **Holomorphic CMP 98 Proposition 1 along the cut tower, at every level**: with the constants
of `exists_towerStep` (`a₀` below the radius of the uniform ball of analyticity of one step), if the
field has its links based in `Rg k` at most `η a` and its plaquettes based in `Rg k` within `η² b`
of `1`, then the cut average of level `m` is analytic at the field, its links based in `Rg m` are
at most `L^{k-m} η (a + κ_a S)` and its plaquettes based in `Rg m` within
`(L^{k-m} η)² b e^{κ_b S}`, `S` the sum of the `k - m` spacings. The regions are read on the
levels `m ≤ j ≤ k` only. -/
theorem exists_regionLevelLogC_le :
    ∃ a₀ > 0, a₀ ≤ 1 / 4 ∧ ∃ b₀ > 0, ∃ κa ≥ 0, κa ≤ a₀ / 2 ∧ ∃ κb ≥ 0,
      ∀ (N : ℕ) [NeZero N] (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → ∀ (k : ℕ) (m : Fin (k + 1)),
      (Rg m).Nonempty →
      (∀ j, (m : ℕ) ≤ j → j < k → ∀ x ∈ Rg j, ∀ y : ι → ZMod (towerSize L N (j + 1)),
        torusDist y (torusBlockCenter L (towerSize L N j) x) ≤ coarsePlaquetteRadius ι L + 2 →
        y ∈ Rg (j + 1)) →
      ∀ (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) (η a b : ℝ),
      0 ≤ η → (L : ℝ) ^ (k - m : ℕ) * η ≤ 1 → 0 ≤ a → 0 ≤ b →
      a + κa * towerSpacingSum L (k - m) η ≤ a₀ →
      b * Real.exp (κb * towerSpacingSum L (k - m) η) ≤ b₀ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι, l.site ∈ Rg k → ‖Z l‖ ≤ η * a) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, p.site ∈ Rg k →
        ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) p : Aˣ) : A) - 1‖ ≤ η ^ 2 * b) →
      AnalyticAt ℂ (fun Z' ↦ regionLevelLogC A L N Rg k Z' m) Z ∧
      (∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι, c.site ∈ Rg m →
        ‖regionLevelLogC A L N Rg k Z m c‖ ≤
          (L : ℝ) ^ (k - m : ℕ) * η * (a + κa * towerSpacingSum L (k - m) η)) ∧
      ∀ P : LatticePlaquette (ι → ZMod (towerSize L N m)) ι, P.site ∈ Rg m →
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (regionLevelLogC A L N Rg k Z m)) P :
          Aˣ) : A) - 1‖ ≤ ((L : ℝ) ^ (k - m : ℕ) * η) ^ 2 *
            (b * Real.exp (κb * towerSpacingSum L (k - m) η)) := by
  obtain ⟨a₀, ha₀, ha₀4, b₀, hb₀, κa, hκa, hκa2, κb, hκb, hstep⟩ :=
    exists_towerStep (ι := ι) A L
  refine ⟨a₀, ha₀, ha₀4, b₀, hb₀, κa, hκa, hκa2, κb, hκb, fun N _ Rg hN k ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  -- the top level is the field
  have htop (k' : ℕ) (Z : LatticeLink (ι → ZMod (towerSize L N k')) ι → A) (η a b : ℝ)
      (hZ : ∀ l : LatticeLink (ι → ZMod (towerSize L N k')) ι, l.site ∈ Rg k' → ‖Z l‖ ≤ η * a)
      (hp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N k')) ι, p.site ∈ Rg k' →
        ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) p : Aˣ) : A) - 1‖ ≤ η ^ 2 * b) :
      AnalyticAt ℂ (fun Z' ↦ regionLevelLogC A L N Rg k' Z' (Fin.last k')) Z ∧
      (∀ c : LatticeLink (ι → ZMod (towerSize L N (Fin.last k'))) ι, c.site ∈ Rg (Fin.last k') →
        ‖regionLevelLogC A L N Rg k' Z (Fin.last k') c‖ ≤ (L : ℝ) ^ (k' - Fin.last k' : ℕ) * η *
          (a + κa * towerSpacingSum L (k' - Fin.last k') η)) ∧
      ∀ P : LatticePlaquette (ι → ZMod (towerSize L N (Fin.last k'))) ι,
        P.site ∈ Rg (Fin.last k') →
        ‖((plaquetteHolonomy (Pi.single · 1)
          (expField (regionLevelLogC A L N Rg k' Z (Fin.last k'))) P : Aˣ) : A) - 1‖ ≤
            ((L : ℝ) ^ (k' - Fin.last k' : ℕ) * η) ^ 2 *
              (b * Real.exp (κb * towerSpacingSum L (k' - Fin.last k') η)) := by
    have e0 : k' - ((Fin.last k' : Fin (k' + 1)) : ℕ) = 0 := Nat.sub_self k'
    have hid : (fun Z' ↦ regionLevelLogC A L N Rg k' Z' (Fin.last k')) = id :=
      funext fun Z' ↦ regionLevelLogC_last Rg k' Z'
    refine ⟨hid ▸ analyticAt_id, fun c hc ↦ ?_, fun P hP ↦ ?_⟩
    · rw [regionLevelLogC_last, e0, pow_zero, one_mul, towerSpacingSum_zero, mul_zero, add_zero]
      exact hZ c hc
    · rw [regionLevelLogC_last, e0, pow_zero, one_mul, towerSpacingSum_zero, mul_zero,
        Real.exp_zero, mul_one]
      exact hp P hP
  induction k with
  | zero =>
    intro m _ _ Z η a b _ _ _ _ _ _ hZ hp
    obtain rfl : m = Fin.last 0 := Fin.ext (Nat.lt_one_iff.1 m.isLt)
    exact htop 0 Z η a b hZ hp
  | succ k ih =>
    intro m
    refine Fin.lastCases ?_ (fun m ↦ ?_) m
    · intro _ _ Z η a b _ _ _ _ _ _ hZ hp
      exact htop (k + 1) Z η a b hZ hp
    intro hR0 hRg Z η a b hη0 hη1 ha0 hb0 ha hb hZ hp
    have hmk : (m : ℕ) ≤ k := Nat.lt_succ_iff.1 m.isLt
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = k - m := ⟨_, rfl⟩
    have hkn : k + 1 - ((m.castSucc : Fin (k + 2)) : ℕ) = n + 1 := by
      rw [Fin.val_castSucc, hn]
      omega
    rw [hkn] at hη1 ha hb ⊢
    simp only [regionLevelLogC_succ_castSucc]
    have hLk : (1 : ℝ) ≤ (L : ℝ) ^ (n + 1) := one_le_pow₀ hL1
    have hη1' : η ≤ 1 := by nlinarith
    have hS := towerSpacingSum_succ L n η
    have hS0 := towerSpacingSum_nonneg L (n + 1) hη0
    have haa : a ≤ a₀ := by
      have := mul_nonneg hκa hS0
      linarith
    have hbb : b ≤ b₀ := by
      have := Real.one_le_exp (mul_nonneg hκb hS0)
      nlinarith
    have hNk : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * towerSize L N k := by
      refine hN.trans (Nat.mul_le_mul_left L ?_)
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) k)
    set S : Set (LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι) :=
      {l | l.site ∈ Rg (k + 1)} with hSdef
    set Y := S.indicator Z with hY
    -- the cut field is small everywhere
    have hYl (l : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι) : ‖Y l‖ ≤ η * a := by
      by_cases hl : l.site ∈ Rg (k + 1)
      · rw [hY, Set.indicator_of_mem (s := S) hl Z]
        exact hZ l hl
      · rw [hY, Set.indicator_of_notMem (s := S) hl Z, norm_zero]
        positivity
    have hRgk (x : ι → ZMod (towerSize L N k)) (hx : x ∈ Rg k)
        (y : ι → ZMod (L * towerSize L N k))
        (hy : torusDist y (torusBlockCenter L (towerSize L N k) x) ≤
          coarsePlaquetteRadius ι L + 2) : y ∈ Rg (k + 1) :=
      hRg k (by rw [Fin.val_castSucc]; exact hmk) (by omega) x hx y hy
    -- the step at the sites of `Rg k`
    have hstepx (x : ι → ZMod (towerSize L N k)) (hx : x ∈ Rg k) :=
      hstep (towerSize L N k) Y η a b hNk hη0 hη1' ha0 haa hb0 hbb hYl x (fun p hpd ↦ by
          have d₁ := torusDist_add_single_sub_le p.site
            (torusBlockCenter L (towerSize L N k) x) p.dir1
          have d₂ := torusDist_add_single_sub_le p.site
            (torusBlockCenter L (towerSize L N k) x) p.dir2
          have hpY : plaquetteHolonomy (Pi.single · 1) (expField Y) p =
              plaquetteHolonomy (Pi.single · 1) (expField Z) p :=
            plaquetteHolonomy_expField_indicator (M := L * towerSize L N k) (R := Rg (k + 1)) Z p
              (hRgk x hx _ (by linarith)) (hRgk x hx _ (by linarith))
              (hRgk x hx _ (by linarith))
          exact (le_of_eq (congrArg (fun u : Aˣ ↦ ‖(u : A) - 1‖) hpY)).trans
            (hp p (hRgk x hx _ (by linarith))))
    have hlink (c : LatticeLink (ι → ZMod (towerSize L N k)) ι) (hc : c.site ∈ Rg k) :
        ‖coarseLogC L (towerSize L N k) Y c‖ ≤ L * η * (a + κa * η) :=
      (hstepx c.site hc).2.1 c.dir
    have hplaq (P : LatticePlaquette (ι → ZMod (towerSize L N k)) ι) (hP : P.site ∈ Rg k) :
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (coarseLogC L (towerSize L N k) Y)) P :
          Aˣ) : A) - 1‖ ≤ (L * η) ^ 2 * (b * Real.exp (κb * η)) := by
      obtain ⟨x, μ, ν, hμν⟩ := P
      exact (hstepx x hP).2.2 μ ν hμν
    -- the regions from `Rg m` on are nonempty, and the step is analytic at the cut field
    have hne : ∀ t, (m : ℕ) + t ≤ k → (Rg ((m : ℕ) + t)).Nonempty := by
      intro t
      induction t with
      | zero => exact fun _ ↦ hR0
      | succ t iht =>
        intro ht
        obtain ⟨x, hx⟩ := iht (by omega)
        exact ⟨torusBlockCenter L (towerSize L N ((m : ℕ) + t)) x,
          hRg ((m : ℕ) + t) (by rw [Fin.val_castSucc]; omega) (by omega) x hx _
            ((torusDist_self _).le.trans (by positivity))⟩
    obtain ⟨x₀, hx₀⟩ : (Rg k).Nonempty := by
      have h := hne (k - m) (by omega)
      rwa [Nat.add_sub_cancel' hmk] at h
    have hanY : AnalyticAt ℂ (coarseLogC L (towerSize L N k)) Y := (hstepx x₀ hx₀).1
    have hind : AnalyticAt ℂ (fun W : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → A ↦
        S.indicator W) Z := by
      refine analyticAt_pi_iff.2 fun l ↦ ?_
      by_cases hl : l ∈ S
      · simp only [Set.indicator_of_mem hl]
        exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink
          (ι → ZMod (towerSize L N (k + 1))) ι ↦ A) l).analyticAt Z
      · simp only [Set.indicator_of_notMem hl]
        exact analyticAt_const
    have hη1'' : (L : ℝ) ^ n * (L * η) ≤ 1 := by rw [← mul_assoc, ← pow_succ]; exact hη1
    have e₁ : (L : ℝ) ^ n * (L * η) = (L : ℝ) ^ (n + 1) * η := by ring
    have e₂ : a + κa * η + κa * towerSpacingSum L n (L * η) =
        a + κa * towerSpacingSum L (n + 1) η := by
      rw [hS]
      ring
    have e₃ : b * Real.exp (κb * η) * Real.exp (κb * towerSpacingSum L n (L * η)) =
        b * Real.exp (κb * towerSpacingSum L (n + 1) η) := by
      rw [hS, mul_add, Real.exp_add]
      ring
    obtain ⟨ih₀, ih₁, ih₂⟩ := ih m hR0 (fun j hmj hj ↦ hRg j hmj (by omega))
      (coarseLogC L (towerSize L N k) Y) (L * η) (a + κa * η) (b * Real.exp (κb * η))
      (by positivity) (by rw [← hn]; exact hη1'') (by positivity) (by positivity)
      (by rw [← hn, e₂]; exact ha) (by rw [← hn, e₃]; exact hb) hlink hplaq
    rw [← hn] at ih₁ ih₂
    refine ⟨?_, fun c hc ↦ ?_, fun P hP ↦ ?_⟩
    · exact AnalyticAt.comp (g := fun Z' ↦ regionLevelLogC A L N Rg k Z' m)
        (f := fun W ↦ coarseLogC L (towerSize L N k) (S.indicator W)) ih₀
        (AnalyticAt.comp (g := coarseLogC L (towerSize L N k)) hanY hind)
    · have h := ih₁ c hc
      rw [e₁, e₂] at h
      exact h
    · have h := ih₂ P hP
      rw [e₁, e₃] at h
      exact h

variable (A L) in
/-- **Holomorphic CMP 98 Proposition 1 along the cut tower** (`exists_regionLevelLogC_le` at the
coarsest level): if the field has its links based in `Rg k` at most `η a` and its plaquettes based
in `Rg k` within `η² b` of `1`, then the cut tower is analytic at the field, its links based in
`Rg 0` are at most `L^k η (a + κ_a S)` and its plaquettes based in `Rg 0` within
`(L^k η)² b e^{κ_b S}`. -/
theorem exists_regionIterCoarseLogC_le :
    ∃ a₀ > 0, a₀ ≤ 1 / 4 ∧ ∃ b₀ > 0, ∃ κa ≥ 0, κa ≤ a₀ / 2 ∧ ∃ κb ≥ 0,
      ∀ (N : ℕ) [NeZero N] (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (Rg 0).Nonempty → ∀ k : ℕ,
      (∀ j < k, ∀ x ∈ Rg j, ∀ y : ι → ZMod (towerSize L N (j + 1)),
        torusDist y (torusBlockCenter L (towerSize L N j) x) ≤ coarsePlaquetteRadius ι L + 2 →
        y ∈ Rg (j + 1)) →
      ∀ (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) (η a b : ℝ),
      0 ≤ η → (L : ℝ) ^ k * η ≤ 1 → 0 ≤ a → 0 ≤ b → a + κa * towerSpacingSum L k η ≤ a₀ →
      b * Real.exp (κb * towerSpacingSum L k η) ≤ b₀ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι, l.site ∈ Rg k → ‖Z l‖ ≤ η * a) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, p.site ∈ Rg k →
        ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) p : Aˣ) : A) - 1‖ ≤ η ^ 2 * b) →
      AnalyticAt ℂ (regionIterCoarseLogC A L N Rg k) Z ∧
      (∀ c : LatticeLink (ι → ZMod N) ι, c.site ∈ Rg 0 →
        ‖regionIterCoarseLogC A L N Rg k Z c‖ ≤
          (L : ℝ) ^ k * η * (a + κa * towerSpacingSum L k η)) ∧
      ∀ P : LatticePlaquette (ι → ZMod N) ι, P.site ∈ Rg 0 →
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (regionIterCoarseLogC A L N Rg k Z)) P :
          Aˣ) : A) - 1‖ ≤ ((L : ℝ) ^ k * η) ^ 2 * (b * Real.exp (κb * towerSpacingSum L k η)) := by
  obtain ⟨a₀, ha₀, ha₀4, b₀, hb₀, κa, hκa, hκa2, κb, hκb, hT⟩ :=
    exists_regionLevelLogC_le (ι := ι) A L
  refine ⟨a₀, ha₀, ha₀4, b₀, hb₀, κa, hκa, hκa2, κb, hκb,
    fun N _ Rg hN hR0 k hRg Z η a b hη0 hη1 ha0 hb0 ha hb hZ hp ↦ ?_⟩
  have e : k - ((0 : Fin (k + 1)) : ℕ) = k := by simp
  have h := hT N Rg hN k 0 hR0 (fun j _ hj ↦ hRg j hj) Z η a b hη0 (by rw [e]; exact hη1) ha0
    hb0 (by rw [e]; exact ha) (by rw [e]; exact hb) hZ hp
  rw [e] at h
  exact h

end Bounds

end LatticeGauge
