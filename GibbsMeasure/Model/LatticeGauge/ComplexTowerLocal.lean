/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexTower
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.UniformDecay

/-!
# Holomorphic CMP 98 Proposition 1 along the tower, localized by blocks

The averages of the levels of the tower read the field only near the block centres: one step
reads the links within `R + 2` of the centre of the block of a coarse site, `R = 2 d L + 3 L`
(`coarsePlaquetteRadius`), for its links and its plaquettes (`coarseLogC_apply_eq_of_eqOn`,
`plaquetteHolonomy_expField_nearField`). So the bounds of Proposition 1 along the tower hold on
sets of sites rather than on the whole torus.

**Theorem** (`exists_levelLogC_le_of_near`). Let `R_j` be sets of sites of the levels `j ≤ k`
such that the sites within `R + 2` of the centre of the block of a site of `R_j` lie in
`R_{j+1}`. If `‖Z‖ ≤ η a` on the links and the plaquettes of `exp (i Z)` are within `η² b` of `1`
on the plaquettes with site in `R_k`, then at every level `j` (`levelLogC`) the links with site in
`R_j` are at most `L^{k-j} η (a + κ_a S)` and the plaquettes with site in `R_j` within
`(L^{k-j} η)² b e^{κ_b S}` of `1`, `S = towerSpacingSum L (k - j) η`, with the constants of
`exists_norm_iterCoarseLogC_le` (`a + κ_a S_k ≤ a₀`, `b e^{κ_b S_k} ≤ b₀`).

The proof is that of `iterCoarseLogC_le_of_towerStep` with the step localized
(`exists_towerStep_of_near`): the field near the block (`nearField`, `0` elsewhere) has the same
average at the block and the same plaquettes near it, and satisfies the hypotheses of the
semi-local step `exists_towerStep` everywhere.
-/

@[expose] public section

open Complex Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-! ### The field near a site -/

section Near

variable {M : ℕ} [NeZero M]

open Classical in
/-- **The field near a site**: `Z` on the links whose site lies within `r` of `y`, `0` elsewhere. -/
noncomputable def nearField (y : ι → ZMod M) (r : ℝ) (Z : LatticeLink (ι → ZMod M) ι → A) :
    LatticeLink (ι → ZMod M) ι → A :=
  fun l ↦ if torusDist l.site y ≤ r then Z l else 0

omit [LinearOrder ι] [NeZero M] in
theorem nearField_apply_of_le {y : ι → ZMod M} {r : ℝ} (Z : LatticeLink (ι → ZMod M) ι → A)
    {l : LatticeLink (ι → ZMod M) ι} (hl : torusDist l.site y ≤ r) :
    nearField y r Z l = Z l := by
  simp only [nearField, hl, ↓reduceIte]

omit [LinearOrder ι] [NeZero M] in
theorem norm_nearField_le {y : ι → ZMod M} {r ρ : ℝ} {Z : LatticeLink (ι → ZMod M) ι → A}
    (hρ : 0 ≤ ρ) (hZ : ∀ l, torusDist l.site y ≤ r → ‖Z l‖ ≤ ρ) (l : LatticeLink (ι → ZMod M) ι) :
    ‖nearField y r Z l‖ ≤ ρ := by
  by_cases hl : torusDist l.site y ≤ r
  · rw [nearField_apply_of_le Z hl]
    exact hZ l hl
  · simp only [nearField, hl, ↓reduceIte, norm_zero]
    exact hρ

omit [LinearOrder ι] [NeZero M] in
theorem expField_nearField_of_le {y : ι → ZMod M} {r : ℝ} (Z : LatticeLink (ι → ZMod M) ι → A)
    {l : LatticeLink (ι → ZMod M) ι} (hl : torusDist l.site y ≤ r) :
    expField (nearField y r Z) l = expField Z l := by
  simp only [expField, nearField_apply_of_le Z hl]

omit [CStarAlgebra A] [Fintype ι] in
/-- **The plaquettes of a field are read on their four links.** -/
theorem plaquetteHolonomy_congr {X G : Type*} [AddCommGroup X] [Group G] (e : ι → X)
    {U U' : LatticeLink X ι → G} (x : X) {μ ν : ι} (h : μ < ν)
    (h₁ : U ⟨x, μ⟩ = U' ⟨x, μ⟩) (h₂ : U ⟨x + e μ, ν⟩ = U' ⟨x + e μ, ν⟩)
    (h₃ : U ⟨x + e ν, μ⟩ = U' ⟨x + e ν, μ⟩) (h₄ : U ⟨x, ν⟩ = U' ⟨x, ν⟩) :
    plaquetteHolonomy e U ⟨x, μ, ν, h⟩ = plaquetteHolonomy e U' ⟨x, μ, ν, h⟩ := by
  simp only [plaquetteHolonomy, squareHolonomy]
  rw [h₁, h₂, h₃, h₄]

omit [CStarAlgebra A] in
theorem torusDist_add_single_sub_le (x y : ι → ZMod M) (κ : ι) :
    torusDist (x + Pi.single κ 1) y ≤ torusDist x y + 1 := by
  linarith [torusDist_triangle (x + Pi.single κ 1) x y, torusDist_le_one_of_mem_plaquette x κ]

/-- **The plaquettes near the site are those of the field.** -/
theorem plaquetteHolonomy_expField_nearField {y : ι → ZMod M} {r : ℝ}
    (Z : LatticeLink (ι → ZMod M) ι → A) (p : LatticePlaquette (ι → ZMod M) ι)
    (hp : torusDist p.site y + 1 ≤ r) :
    plaquetteHolonomy (Pi.single · 1) (expField (nearField y r Z)) p =
      plaquetteHolonomy (Pi.single · 1) (expField Z) p := by
  obtain ⟨x, μ, ν, h⟩ := p
  change torusDist x y + 1 ≤ r at hp
  have h0 : torusDist x y ≤ r := by linarith
  have hnear (κ : ι) : torusDist (x + Pi.single κ 1) y ≤ r := by
    linarith [torusDist_add_single_sub_le x y κ]
  exact plaquetteHolonomy_congr _ x h (expField_nearField_of_le Z h0)
    (expField_nearField_of_le Z (hnear μ)) (expField_nearField_of_le Z (hnear ν))
    (expField_nearField_of_le Z h0)

end Near

/-! ### One step, localized -/

section Step

variable {L : ℕ} [NeZero L]

/-- The average of the field near the centre of a block is that of the field. -/
theorem coarseLogC_nearField_of_le {N : ℕ} [NeZero N] (Z : LatticeLink (ι → ZMod (L * N)) ι → A)
    (c : LatticeLink (ι → ZMod N) ι) {y : ι → ZMod (L * N)} {r : ℝ}
    (h : torusDist (torusBlockCenter L N c.site) y + (2 * Fintype.card ι * L + 2 * L) ≤ r) :
    coarseLogC L N (nearField y r Z) c = coarseLogC L N Z c :=
  coarseLogC_apply_eq_of_eqOn c fun l hl ↦ nearField_apply_of_le Z (by
    linarith [torusDist_triangle l.site (torusBlockCenter L N c.site) y])

variable (A L) in
/-- **One step of the tower, scaled and localized**: `exists_towerStep` with the hypotheses on the
links within `R + 2` and the plaquettes within `R + 1` of the centre of the block of `x` only. -/
theorem exists_towerStep_of_near :
    ∃ a₀ > 0, a₀ ≤ 1 / 4 ∧ ∃ b₀ > 0, ∃ κa ≥ 0, κa ≤ a₀ / 2 ∧ ∃ κb ≥ 0,
      ∀ (N : ℕ) [NeZero N] (Z : LatticeLink (ι → ZMod (L * N)) ι → A) (x : ι → ZMod N)
        (η a b : ℝ),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → 0 ≤ η → η ≤ 1 → 0 ≤ a → a ≤ a₀ → 0 ≤ b →
      b ≤ b₀ →
      (∀ l : LatticeLink (ι → ZMod (L * N)) ι,
        torusDist l.site (torusBlockCenter L N x) ≤ coarsePlaquetteRadius ι L + 2 →
        ‖Z l‖ ≤ η * a) →
      (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
        torusDist p.site (torusBlockCenter L N x) ≤ coarsePlaquetteRadius ι L + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) p : Aˣ) : A) - 1‖ ≤ η ^ 2 * b) →
      (∀ μ, ‖coarseLogC L N Z ⟨x, μ⟩‖ ≤ L * η * (a + κa * η)) ∧
      ∀ μ ν (h : μ < ν), ‖((plaquetteHolonomy (Pi.single · 1) (expField (coarseLogC L N Z))
        ⟨x, μ, ν, h⟩ : Aˣ) : A) - 1‖ ≤ (L * η) ^ 2 * (b * Real.exp (κb * η)) := by
  obtain ⟨a₀, ha₀, ha₀4, b₀, hb₀, κa, hκa, hκa2, κb, hκb, hstep⟩ :=
    exists_towerStep (ι := ι) A L
  refine ⟨a₀, ha₀, ha₀4, b₀, hb₀, κa, hκa, hκa2, κb, hκb,
    fun N _ Z x η a b hN hη0 hη1 ha0 haa hb0 hbb hZ hp ↦ ?_⟩
  set y := torusBlockCenter L N x with hy
  set r : ℝ := coarsePlaquetteRadius ι L + 2 with hr
  have hZ' : ∀ l, ‖nearField y r Z l‖ ≤ η * a := norm_nearField_le (mul_nonneg hη0 ha0) hZ
  have hp' : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      torusDist p.site y ≤ coarsePlaquetteRadius ι L + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) (expField (nearField y r Z)) p : Aˣ) : A) - 1‖ ≤
        η ^ 2 * b := fun p hp'' ↦ by
    rw [plaquetteHolonomy_expField_nearField Z p (by rw [hr]; linarith)]
    exact hp p hp''
  obtain ⟨-, h₁, h₂⟩ := hstep N (nearField y r Z) η a b hN hη0 hη1 ha0 haa hb0 hbb hZ' x hp'
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hRK : (2 * Fintype.card ι * L + 2 * L : ℝ) + L ≤ r := by
    rw [hr]
    simp only [coarsePlaquetteRadius]
    push_cast
    linarith
  have hcen (c : LatticeLink (ι → ZMod N) ι) (hc : torusDist (torusBlockCenter L N c.site) y ≤ L) :
      coarseLogC L N (nearField y r Z) c = coarseLogC L N Z c :=
    coarseLogC_nearField_of_le Z c (by linarith)
  have hd0 : torusDist (torusBlockCenter L N x) y ≤ L := by
    rw [hy, torusDist_self]
    positivity
  have hdκ (κ : ι) : torusDist (torusBlockCenter L N (x + Pi.single κ 1)) y ≤ L := by
    rw [torusBlockCenter_add_single]
    exact Abelian.torusDist_add_nsmul_single_le _ L κ
  refine ⟨fun μ ↦ ?_, fun μ ν h ↦ ?_⟩
  · rw [← hcen ⟨x, μ⟩ hd0]
    exact h₁ μ
  · have hpl : plaquetteHolonomy (Pi.single · 1) (expField (coarseLogC L N (nearField y r Z)))
        ⟨x, μ, ν, h⟩ = plaquetteHolonomy (Pi.single · 1) (expField (coarseLogC L N Z))
          ⟨x, μ, ν, h⟩ := by
      refine plaquetteHolonomy_congr _ x h ?_ ?_ ?_ ?_ <;>
        simp only [expField, hcen ⟨x, μ⟩ hd0, hcen ⟨x + Pi.single μ 1, ν⟩ (hdκ μ),
          hcen ⟨x + Pi.single ν 1, μ⟩ (hdκ ν), hcen ⟨x, ν⟩ hd0]
    rw [← hpl]
    exact h₂ μ ν h

end Step

/-! ### The tower, localized by blocks -/

section Tower

variable {L : ℕ} [NeZero L]

variable (A L) in
/-- **Holomorphic CMP 98 Proposition 1 along the tower, localized by blocks**: see the module
documentation. -/
theorem exists_levelLogC_le_of_near :
    ∃ a₀ > 0, a₀ ≤ 1 / 4 ∧ ∃ b₀ > 0, ∃ κa ≥ 0, κa ≤ a₀ / 2 ∧ ∃ κb ≥ 0,
      ∀ (N : ℕ) [NeZero N] (Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j))),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → ∀ k : ℕ,
      (∀ j < k, ∀ x ∈ Rg j, ∀ y : ι → ZMod (towerSize L N (j + 1)),
        torusDist y (torusBlockCenter L (towerSize L N j) x) ≤ coarsePlaquetteRadius ι L + 2 →
        y ∈ Rg (j + 1)) →
      ∀ (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) (η a b : ℝ),
      0 ≤ η → (L : ℝ) ^ k * η ≤ 1 → 0 ≤ a → 0 ≤ b → a + κa * towerSpacingSum L k η ≤ a₀ →
      b * Real.exp (κb * towerSpacingSum L k η) ≤ b₀ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N k)) ι, l.site ∈ Rg k → ‖Z l‖ ≤ η * a) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι, p.site ∈ Rg k →
        ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) p : Aˣ) : A) - 1‖ ≤ η ^ 2 * b) →
      ∀ j : Fin (k + 1),
        (∀ l : LatticeLink (ι → ZMod (towerSize L N j)) ι, l.site ∈ Rg j →
          ‖levelLogC A L N k Z j l‖ ≤
            (L : ℝ) ^ (k - j : ℕ) * η * (a + κa * towerSpacingSum L (k - j) η)) ∧
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι, p.site ∈ Rg j →
          ‖((plaquetteHolonomy (Pi.single · 1) (expField (levelLogC A L N k Z j)) p : Aˣ) :
            A) - 1‖ ≤
            ((L : ℝ) ^ (k - j : ℕ) * η) ^ 2 *
              (b * Real.exp (κb * towerSpacingSum L (k - j) η)) := by
  obtain ⟨a₀, ha₀, ha₀4, b₀, hb₀, κa, hκa, hκa2, κb, hκb, hstep⟩ :=
    exists_towerStep_of_near (ι := ι) A L
  refine ⟨a₀, ha₀, ha₀4, b₀, hb₀, κa, hκa, hκa2, κb, hκb, fun N _ Rg hN k ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  induction k with
  | zero =>
    intro _ Z η a b _ _ _ _ _ _ hZ hp j
    have hj : j = Fin.last 0 := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    subst hj
    simp only [levelLogC_last, Fin.val_last, Nat.sub_self, pow_zero, one_mul,
      towerSpacingSum_zero, mul_zero, add_zero, Real.exp_zero, mul_one]
    exact ⟨hZ, hp⟩
  | succ k ih =>
    intro hR Z η a b hη0 hη1 ha0 hb0 ha hb hZ hp j
    have hLk : (1 : ℝ) ≤ (L : ℝ) ^ (k + 1) := one_le_pow₀ (by exact_mod_cast NeZero.one_le)
    have hη1' : η ≤ 1 := by nlinarith
    have hS := towerSpacingSum_succ L k η
    have haa : a ≤ a₀ := by
      have := mul_nonneg hκa (towerSpacingSum_nonneg L (k + 1) hη0)
      linarith
    have hbb : b ≤ b₀ := by
      have := Real.one_le_exp (mul_nonneg hκb (towerSpacingSum_nonneg L (k + 1) hη0))
      nlinarith
    have hNk : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * towerSize L N k := by
      refine hN.trans (Nat.mul_le_mul_left L ?_)
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) k)
    -- the next level on `Rg k`
    have hstepx (x : ι → ZMod (towerSize L N k)) (hx : x ∈ Rg k) :=
      hstep (towerSize L N k) Z x η a b hNk hη0 hη1' ha0 haa hb0 hbb
        (fun l hl ↦ hZ l (hR k (Nat.lt_succ_self k) x hx l.site hl))
        (fun p hp' ↦ hp p (hR k (Nat.lt_succ_self k) x hx p.site
          (hp'.trans (by linarith))))
    set Z' := coarseLogC L (towerSize L N k) Z with hZ'
    have hlink (l : LatticeLink (ι → ZMod (towerSize L N k)) ι) (hl : l.site ∈ Rg k) :
        ‖Z' l‖ ≤ L * η * (a + κa * η) := (hstepx l.site hl).1 l.dir
    have hplaq (P : LatticePlaquette (ι → ZMod (towerSize L N k)) ι) (hP : P.site ∈ Rg k) :
        ‖((plaquetteHolonomy (Pi.single · 1) (expField Z') P : Aˣ) : A) - 1‖ ≤
          (L * η) ^ 2 * (b * Real.exp (κb * η)) := by
      obtain ⟨x, μ, ν, hμν⟩ := P
      exact (hstepx x hP).2 μ ν hμν
    have hη1'' : (L : ℝ) ^ k * (L * η) ≤ 1 := by rw [← mul_assoc, ← pow_succ]; exact hη1
    have e₂ : a + κa * η + κa * towerSpacingSum L k (L * η) =
        a + κa * towerSpacingSum L (k + 1) η := by
      rw [hS]
      ring
    have e₃ : b * Real.exp (κb * η) * Real.exp (κb * towerSpacingSum L k (L * η)) =
        b * Real.exp (κb * towerSpacingSum L (k + 1) η) := by
      rw [hS, mul_add, Real.exp_add]
      ring
    have hIH := ih (fun j hj ↦ hR j (Nat.lt_succ_of_lt hj)) Z' (L * η) (a + κa * η)
      (b * Real.exp (κb * η)) (by positivity) hη1'' (by positivity) (by positivity)
      (by rw [e₂]; exact ha) (by rw [e₃]; exact hb) hlink hplaq
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [levelLogC_last, Fin.val_last, Nat.sub_self, pow_zero, one_mul,
        towerSpacingSum_zero, mul_zero, add_zero, Real.exp_zero, mul_one]
      exact ⟨hZ, hp⟩
    · obtain ⟨h₁, h₂⟩ := hIH i
      have hi : (k + 1 - (i.castSucc : ℕ)) = (k - i) + 1 := by
        simp only [Fin.val_castSucc]
        have := i.is_le
        omega
      have hSi := towerSpacingSum_succ L (k - i) η
      have epow : (L : ℝ) ^ (k + 1 - (i.castSucc : ℕ)) * η = (L : ℝ) ^ (k - i : ℕ) * (L * η) := by
        rw [hi, pow_succ]
        ring
      have ea : a + κa * towerSpacingSum L (k + 1 - (i.castSucc : ℕ)) η =
          a + κa * η + κa * towerSpacingSum L (k - i) (L * η) := by
        rw [hi, hSi]
        ring
      have eb : b * Real.exp (κb * towerSpacingSum L (k + 1 - (i.castSucc : ℕ)) η) =
          b * Real.exp (κb * η) * Real.exp (κb * towerSpacingSum L (k - i) (L * η)) := by
        rw [hi, hSi, mul_add, Real.exp_add]
        ring
      rw [levelLogC_succ_castSucc]
      refine ⟨fun l hl ↦ ?_, fun p hp' ↦ ?_⟩
      · rw [epow, ea]
        exact h₁ l hl
      · rw [epow, eb]
        exact h₂ p hp'

end Tower

end LatticeGauge
