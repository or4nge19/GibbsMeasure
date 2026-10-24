/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoreGeometry

/-!
# The clock of a large-field component

The pre-payment induction ([CA] III Prop `9.2:prop-prepayment-induction`, `prepayment_induction`)
takes as hypothesis (c) the conclusions of the "clock lemma": the clock `K_n(Z)` of a component
decreases along quiet steps (c-i), is bounded by the fitting time of the component plus the
waiting window (c-ii), and vanishes only where the operation `𝐑` acts (c-iii). The account states
the lemma ([CA] III Def `9.2:def-histories-ages`, "the clock") without proof. This file proves
it for the clock of a lineage of regions of cells.

**Fitting under the ten-layer step.** A set fitting in `D` cells per axis (`FitsInCells`) fits,
after coarsening by `ℓ`, in `⌈(D - 1)/ℓ⌉ + 1` cells (`FitsInCells.coarsenSet`), after `s` layers
in `D + 2s` (`FitsInCells.cellNbhdSet`), and its box fits in `D` (`FitsInCells.cellHull`); so a
fictitious quiet step of Bałaban's operation `S(A) = (π A)^{~10}`, followed by a box step, maps
`D` to `fictitiousSize ℓ D = ⌈(D - 1)/ℓ⌉ + 21` (`FitsInCells.fictitiousStep`). With ratio
`L ≥ 5`, `fictitiousSize L` maps `[0, 100]` into itself (`fictitiousSize_le_100`) and its
iterates reach `100` after `Nat.log L D + 1` steps (`iterate_fictitiousSize_le_100`).

**The clock** (`lineageClock`). For a lineage given by regions `X m` at the levels `m`, quiet
steps `quiet m` (from `m` to `m + 1`) and a window length `R`, the clock at level `n` is the
least `u` such that on the window of the `R` steps ending at level `n + u` every step is quiet
and every region is connected and fits in `100` cells per axis (`ClockWindow`). Then:
* (c-i) `lineageClock_succ_le`: if the step `n → n + 1` is quiet, the window length does not
  increase and the clock is positive, the clock at `n + 1` is at most the clock at `n` minus one;
* (c-ii) `lineageClock_le`: if the regions from level `n` on are connected, the steps from `n` on
  are quiet, and from level `n + t` on the regions fit in `100` cells, the clock is at most
  `t + R`; with the fictitious evolution and `X n` fitting in `D` cells,
  `t = Nat.log L D + 1` (`lineageClock_le_log`), [CA]'s `2 log_L (D + 1) + 4 + R_n` up to the
  constant;
* (c-iii) `lineageClock_eq_zero_iff`: the clock vanishes exactly when the window of the `R` steps
  ending at `n` satisfies the maturity conditions (i), (ii) of the level of action ([CA] I Def
  `4.15:def-histories`), so that a component living after a step with clock `0` was acted upon.

Not formalized here: that the lineage of the construction family satisfies the hypotheses (the
construction is not in Lean).
-/

@[expose] public section

open Set

namespace LatticeGauge.LargeField

variable {ι : Type*}

/-! ### Fitting -/

/-- **A set fits in `D` cells per axis.** -/
def FitsInCells (D : ℕ) (A : Set (ι → ℤ)) : Prop :=
  ∃ v, A ⊆ cellCube v D

theorem FitsInCells.mono {D D' : ℕ} {A : Set (ι → ℤ)} (h : FitsInCells D A) (hD : D ≤ D') :
    FitsInCells D' A := by
  obtain ⟨v, hv⟩ := h
  refine ⟨v, fun x hx ν ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hv hx ν
  exact ⟨h₁, h₂.trans_le (by exact_mod_cast Int.add_le_add_left (by exact_mod_cast hD) _)⟩

theorem FitsInCells.subset {D : ℕ} {A B : Set (ι → ℤ)} (h : FitsInCells D B) (hAB : A ⊆ B) :
    FitsInCells D A := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, hAB.trans hv⟩

/-- **The box of a fitting set fits.** -/
theorem FitsInCells.cellHull {D : ℕ} {A : Set (ι → ℤ)} (h : FitsInCells D A) :
    FitsInCells D (LargeField.cellHull A) := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, cellHull_subset_cellCube hv⟩

/-- **Layers around a fitting set**: `s` layers add `2s` cells per axis. -/
theorem FitsInCells.cellNbhdSet {D : ℕ} {A : Set (ι → ℤ)} (h : FitsInCells D A) (s : ℕ) :
    FitsInCells (D + 2 * s) (LargeField.cellNbhdSet s A) := by
  obtain ⟨v, hv⟩ := h
  refine ⟨fun ν ↦ v ν - s, ?_⟩
  rintro x ⟨a, ha, hxa⟩ ν
  obtain ⟨h₁, h₂⟩ := hv ha ν
  have h₃ := hxa ν
  rw [abs_le] at h₃
  push_cast
  constructor <;> omega

/-- **Coarsening a fitting set**: a set fitting in `D ≥ 1` cells fits, after coarsening by
`ℓ ≥ 1`, in `⌈(D - 1)/ℓ⌉ + 1` cells. -/
theorem FitsInCells.coarsenSet {D ℓ : ℕ} (hℓ : 0 < ℓ) (hD : 1 ≤ D) {A : Set (ι → ℤ)}
    (h : FitsInCells D A) : FitsInCells ((D - 1 + ℓ - 1) / ℓ + 1) (LargeField.coarsenSet ℓ A) := by
  obtain ⟨v, hv⟩ := h
  have hℓ' : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  refine ⟨fun ν ↦ v ν / ℓ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ ν
  obtain ⟨h₁, h₂⟩ := hv hx ν
  have habs : |x ν - v ν| ≤ ((D - 1 : ℕ) : ℤ) := by
    rw [abs_le]; push_cast [Nat.cast_sub hD]; constructor <;> omega
  have h3 := abs_ediv_sub_ediv_le hℓ habs
  rw [abs_le] at h3
  have h4 : v ν / ℓ ≤ x ν / ℓ := Int.ediv_le_ediv hℓ' h₁
  dsimp only
  push_cast
  constructor <;> omega

/-- **The size after one fictitious quiet step** `S(A) = (π A)^{~10}` followed by a box step:
`⌈(D - 1)/ℓ⌉ + 21` cells. -/
def fictitiousSize (ℓ D : ℕ) : ℕ :=
  (D - 1 + ℓ - 1) / ℓ + 1 + 2 * 10

/-- **One fictitious quiet step keeps a fitting bound** (the clock lemma, the geometric step):
a set fitting in `D ≥ 1` cells is mapped by the ten-layer step and a box step into a set fitting
in `fictitiousSize ℓ D` cells. -/
theorem FitsInCells.fictitiousStep {D ℓ : ℕ} (hℓ : 0 < ℓ) (hD : 1 ≤ D) {A : Set (ι → ℤ)}
    (h : FitsInCells D A) :
    FitsInCells (fictitiousSize ℓ D)
      (LargeField.cellHull (LargeField.cellNbhdSet 10 (LargeField.coarsenSet ℓ A))) :=
  ((h.coarsenSet hℓ hD).cellNbhdSet 10).cellHull

/-- **A region fitting in `100` cells keeps fitting** under the fictitious step with `L ≥ 5`. -/
theorem fictitiousSize_le_100 {L D : ℕ} (hL : 5 ≤ L) (hD : D ≤ 100) : fictitiousSize L D ≤ 100 := by
  unfold fictitiousSize
  have : (D - 1 + L - 1) / L ≤ 20 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    omega
  omega

/-- **The fictitious step shrinks a large region**: `fictitiousSize L D ≤ D / L + 22`. -/
theorem fictitiousSize_le {L D : ℕ} (hL : 0 < L) :
    (fictitiousSize L D : ℝ) ≤ D / L + 22 := by
  unfold fictitiousSize
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 : (((D - 1 + L - 1) / L : ℕ) : ℝ) ≤ (D + L) / L := by
    rw [le_div_iff₀ hL']
    have := Nat.div_mul_le_self (D - 1 + L - 1) L
    have h2 : D - 1 + L - 1 ≤ D + L := by omega
    calc (((D - 1 + L - 1) / L : ℕ) : ℝ) * L = (((D - 1 + L - 1) / L * L : ℕ) : ℝ) := by
          push_cast; ring
      _ ≤ ((D + L : ℕ) : ℝ) := by exact_mod_cast this.trans h2
      _ = D + L := by push_cast; ring
  have h3 : ((D + L : ℝ)) / L = D / L + 1 := by field_simp
  push_cast
  linarith

/-- **The fitting time** ((c-ii), the geometric part): with ratio `L ≥ 5`, after
`Nat.log L D + 1` fictitious steps a region of `D` cells per axis fits in `100` cells. -/
theorem iterate_fictitiousSize_le_100 {L : ℕ} (hL : 5 ≤ L) (D : ℕ) :
    (fictitiousSize L)^[Nat.log L D + 1] D ≤ 100 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL5 : (5 : ℝ) ≤ L := by exact_mod_cast hL
  -- `D_t ≤ D / L^t + 28`
  have key : ∀ t, (((fictitiousSize L)^[t] D : ℕ) : ℝ) ≤ D / (L : ℝ) ^ t + 28 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      refine (fictitiousSize_le (by omega)).trans ?_
      have hpow : (0 : ℝ) < (L : ℝ) ^ t := pow_pos hL0 t
      have h1 : (((fictitiousSize L)^[t] D : ℕ) : ℝ) / L ≤ (D / (L : ℝ) ^ t + 28) / L :=
        div_le_div_of_nonneg_right ih hL0.le
      have h2 : (D / (L : ℝ) ^ t + 28) / L = D / (L : ℝ) ^ (t + 1) + 28 / L := by
        rw [pow_succ]; field_simp
      have h3 : (28 : ℝ) / L ≤ 6 := by
        rw [div_le_iff₀ hL0]; linarith
      linarith
  have hlt : (D : ℝ) < (L : ℝ) ^ (Nat.log L D + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by omega) D
  have hpos : (0 : ℝ) < (L : ℝ) ^ (Nat.log L D + 1) := pow_pos hL0 _
  have h1 : (D : ℝ) / (L : ℝ) ^ (Nat.log L D + 1) < 1 := (div_lt_one hpos).2 hlt
  have h2 := key (Nat.log L D + 1)
  have h3 : (((fictitiousSize L)^[Nat.log L D + 1] D : ℕ) : ℝ) < 29 := by linarith
  have : (fictitiousSize L)^[Nat.log L D + 1] D < 29 := by exact_mod_cast h3
  omega

/-! ### The clock -/

variable (X : ℕ → Set (ι → ℤ)) (quiet : ℕ → Prop) (conn : Set (ι → ℤ) → Prop)

/-- **The window condition of the clock** at level `n + u` with window length `R`: the steps
from level `n + u - R` to `n + u` are quiet and the regions at these levels satisfy `conn` (one
component) and fit in `100` cells per axis. -/
def ClockWindow (R n u : ℕ) : Prop :=
  (∀ m, n + u - R ≤ m → m < n + u → quiet m) ∧
    ∀ m, n + u - R ≤ m → m ≤ n + u → conn (X m) ∧ FitsInCells 100 (X m)

open Classical in
/-- **The clock** `K_n(Z)` ([CA] III Def `9.2:def-histories-ages`): the least `u` such that the
window of the `R` steps ending at level `n + u` satisfies the window condition, and `0` if there
is none. -/
noncomputable def lineageClock (R n : ℕ) : ℕ :=
  if h : ∃ u, ClockWindow X quiet conn R n u then Nat.find h else 0

variable {X quiet conn}

theorem lineageClock_spec {R n : ℕ} (h : ∃ u, ClockWindow X quiet conn R n u) :
    ClockWindow X quiet conn R n (lineageClock X quiet conn R n) := by
  classical
  rw [lineageClock, dite_eq_left_of_eq_true (eq_true h)]
  exact Nat.find_spec h

theorem lineageClock_le_of_window {R n u : ℕ} (h : ClockWindow X quiet conn R n u) :
    lineageClock X quiet conn R n ≤ u := by
  classical
  rw [lineageClock, dite_eq_left_of_eq_true (eq_true ⟨u, h⟩)]
  exact Nat.find_min' _ h

/-- **(c-iii): the clock vanishes exactly at maturity**: `K_n = 0` iff the window of the `R`
steps ending at `n` satisfies the conditions, when some window does. -/
theorem lineageClock_eq_zero_iff {R n : ℕ} (h : ∃ u, ClockWindow X quiet conn R n u) :
    lineageClock X quiet conn R n = 0 ↔ ClockWindow X quiet conn R n 0 := by
  constructor
  · intro h0
    have := lineageClock_spec h
    rwa [h0] at this
  · intro h0
    exact Nat.le_zero.1 (lineageClock_le_of_window h0)

/-- **(c-i): the clock decreases along quiet steps**: if the window length does not grow
(`R′ ≤ R`, the flow fact (C0b)) and `K_n ≥ 1`, then `K_{n+1} ≤ K_n - 1` for the same lineage.
After a quiet step the descendant `Z′ = S_n(Z₀)` (or its box, (G3)) is the first fictitious
region of `Z₀`, so the lineage of `Z′` (actual up to `n + 1`, fictitious after) is the lineage of
`Z₀` (actual up to `n`, fictitious after): the same `X`. -/
theorem lineageClock_succ_le {R R' n : ℕ} (hR : R' ≤ R) (h : ∃ u, ClockWindow X quiet conn R n u)
    (hpos : 1 ≤ lineageClock X quiet conn R n) :
    lineageClock X quiet conn R' (n + 1) ≤ lineageClock X quiet conn R n - 1 := by
  refine lineageClock_le_of_window ?_
  obtain ⟨hq, hf⟩ := lineageClock_spec h
  set K := lineageClock X quiet conn R n
  have e : n + 1 + (K - 1) = n + K := by omega
  refine ⟨fun m hm₁ hm₂ ↦ hq m (by omega) (by omega), fun m hm₁ hm₂ ↦ hf m (by omega) (by omega)⟩

/-- **(c-ii): the clock is at most the fitting time plus the window**: if from level `n` on the
steps are quiet and the regions satisfy `conn`, and from level `n + t` on they fit in `100`
cells, then `K_n ≤ t + R`. -/
theorem lineageClock_le {R n t : ℕ} (hq : ∀ m, n ≤ m → quiet m) (hc : ∀ m, n ≤ m → conn (X m))
    (hf : ∀ m, n + t ≤ m → FitsInCells 100 (X m)) :
    lineageClock X quiet conn R n ≤ t + R :=
  lineageClock_le_of_window ⟨fun m hm _ ↦ hq m (by omega),
    fun m hm _ ↦ ⟨hc m (by omega), hf m (by omega)⟩⟩

/-- **(c-ii) with the fictitious evolution**: if from level `n` on the lineage is the fictitious
quiet evolution (ten-layer step and box with ratio `L ≥ 5`, the regions contained in the image
of the previous one), the regions are connected, and `X n` fits in `D` cells, then
`K_n ≤ Nat.log L D + 1 + R`. -/
theorem lineageClock_le_log {R n L D : ℕ} (hL : 5 ≤ L)
    (hq : ∀ m, n ≤ m → quiet m) (hc : ∀ m, n ≤ m → conn (X m))
    (hX : ∀ m, n ≤ m → X (m + 1) ⊆
      LargeField.cellHull (LargeField.cellNbhdSet 10 (LargeField.coarsenSet L (X m))))
    (hfit : FitsInCells D (X n)) :
    lineageClock X quiet conn R n ≤ Nat.log L D + 1 + R := by
  refine lineageClock_le hq hc fun m hm ↦ ?_
  -- the size bound along the evolution
  have hfs : ∀ x, fictitiousSize L (max 1 x) = fictitiousSize L x := fun x ↦ by
    unfold fictitiousSize
    rw [show max 1 x - 1 = x - 1 by omega]
  have hsize : ∀ t, FitsInCells (max 1 ((fictitiousSize L)^[t] D)) (X (n + t)) := by
    intro t
    induction t with
    | zero => exact hfit.mono (le_max_right _ _)
    | succ t ih =>
      have hstep := (ih.fictitiousStep (ℓ := L) (by omega) (le_max_left _ _)).subset
        (hX (n + t) (by omega))
      rw [← add_assoc]
      refine hstep.mono ?_
      rw [Function.iterate_succ_apply', hfs]
      exact le_max_right _ _
  -- after the fitting time the regions stay within `100` cells
  have hstay : ∀ s, (fictitiousSize L)^[Nat.log L D + 1 + s] D ≤ 100 := by
    intro s
    induction s with
    | zero => exact iterate_fictitiousSize_le_100 hL D
    | succ s ih =>
      rw [← add_assoc, Function.iterate_succ_apply']
      exact fictitiousSize_le_100 hL ih
  obtain ⟨s, rfl⟩ : ∃ s, m = n + (Nat.log L D + 1) + s := ⟨m - (n + (Nat.log L D + 1)), by omega⟩
  have := hsize (Nat.log L D + 1 + s)
  rw [← add_assoc] at this
  exact this.mono (max_le (by norm_num) (hstay s))

end LatticeGauge.LargeField
