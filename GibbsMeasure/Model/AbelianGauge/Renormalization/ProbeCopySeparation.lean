/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeSeparationPolymers
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellLog
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedWitness

/-!
# The separation of distinct cell copies at the stopping scale

QED3.tex 31a47c5 l.17242–17251: "For distinct cells, a separating coordinate on the periodic
circle gives distance at least `ℓ_c/4` … the supporting endpoints of distinct `ĉ_c` are
separated, in coordinates at the stopping scale, by at least `ℓ_*/(8L)`", and l.17279–17281:
`d_sep := min_{c ≠ c'} d(P_c, P_{c'}) ≥ ℓ_*/(8L) - 1`.

* `exists_le_two_mul_add_mul_abs_of_periodizedSource_referenceCellForm_ne_zero`: two supporting
  base sites of distinct copies whose difference is represented by an integer vector `δ` have
  `ℓ_c/4 + 2s ≤ 2 (r + 3η/2) + η |δ_i|` in a coordinate `i` (every periodic representative).
* `exists_le_mul_natAbs_valMinAbs_sub_of_referenceCellForm`: the same for supporting endpoints, in
  the periodic distance of a coordinate.
* `div_sub_one_le_setTorusSupDist_of_admittedPlacement`: `ℓ_*/(8L) - 1 ≤ d(P_c, P_{c'})` for the
  unit blocks of the supporting endpoints of two distinct nonzero copies at an admitted placement.
* `exists_fermionThreshold_norm_component_accumulatedDeterminant_le_of_admittedPlacement`: the
  bound of the components of at least two cells with its separation premise discharged at
  `d_sep = ℓ_*/(8L) - 1`.
* `exists_markRadius_witness`: every hypothesis of T2 at `t_x^+` holds at a nonzero copy.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section CopySeparation

/-- **Distinct cell copies are separated in every periodic representative** (QED3.tex 31a47c5
l.17242–17251: "a separating coordinate on the periodic circle gives distance at least `ℓ_c/4`").
For a two-form `β` supported in `‖y - z‖ ≤ r`, cells of side `ℓ_c = p η / 2` on `(ℤ/n)³`,
`n = L p`, the centre `z + v` at the margin `ℓ_c/8 + s` from the walls of the first cell and cells
`c ≠ c'` of `{0, …, 2L - 1}³`: if the periodized source of the copy in `c` is nonzero on a bond at
`x` and that of the copy in `c'` on a bond at `x'`, and `x' = x + δ` for an integer vector `δ`,
then `ℓ_c/4 + 2s ≤ 2 (r + 3η/2) + η |δ_i|` in some coordinate `i`. It generalises
`eq_of_periodizedSource_referenceCellForm_ne_zero` (there `|δ_i| ≤ 1`), by the same argument. -/
theorem exists_le_two_mul_add_mul_abs_of_periodizedSource_referenceCellForm_ne_zero {n L p : ℕ}
    (hnp : n = L * p) {η r s : ℝ} (hη : 0 < η) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    {z : ProbeSpace} (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (v : ProbeSpace)
    (hadm : ∀ μ, (p : ℝ) * (η / 2) / 8 + s ≤ (z + v) μ ∧
      (z + v) μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8 - s) (hs : 0 < s)
    {c c' : Fin 3 → ℕ} (hc : ∀ μ, c μ < 2 * L) (hc' : ∀ μ, c' μ < 2 * L) (hcc : c ≠ c')
    {x x' : Fin 3 → ZMod n} {μ μ' : Fin 3} (δ : Fin 3 → ℤ)
    (hx : ∀ i, x' i = x i + ((δ i : ℤ) : ZMod n))
    (h : periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)
      (LatticeLink.equivCubicalCell ⟨x, μ⟩) ≠ 0)
    (h' : periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c')
      (LatticeLink.equivCubicalCell ⟨x', μ'⟩) ≠ 0) :
    ∃ i, (p : ℝ) * (η / 2) / 4 + 2 * s ≤ 2 * (r + 3 * η / 2) + η * |(δ i : ℝ)| := by
  subst hnp
  simp only [LatticeLink.equivCubicalCell_apply] at h h'
  obtain ⟨y, hyx, hy⟩ := exists_cubicProjHom_eq_abs_sub_le_of_periodizedSource_ne_zero hη.le
    (referenceCellForm_support hβz p η v c) h
  obtain ⟨y', hyx', hy'⟩ := exists_cubicProjHom_eq_abs_sub_le_of_periodizedSource_ne_zero hη.le
    (referenceCellForm_support hβz p η v c') h'
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ c' i := by
    by_contra hall
    push Not at hall
    exact hcc (funext hall)
  refine ⟨i, ?_⟩
  have hℓ : 0 < (p : ℝ) * (η / 2) := by linarith [(hadm i).1, (hadm i).2]
  have hxi : ((y' i : ℤ) : ZMod (L * p)) = ((y i + δ i : ℤ) : ZMod (L * p)) := by
    have e1 : x' i = ((y' i : ℤ) : ZMod (L * p)) := (congrFun hyx' i).symm
    have e2 : x i = ((y i : ℤ) : ZMod (L * p)) := (congrFun hyx i).symm
    rw [← e1, hx i, e2, Int.cast_add]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hxi.symm
  have hkR : ((y' i : ℤ) : ℝ) = (y i : ℝ) + (δ i : ℝ) + (L : ℝ) * p * k := by
    have h2 := congrArg (fun m : ℤ ↦ (m : ℝ)) hk
    push_cast at h2
    linarith
  have hsep := le_abs_sub_sub_of_cells (hc i) (hc' i) hi
    (wallCentre_mem_cell (z := z + v) (n := p) (η := η / 2) (r := s) c i (hadm i))
    (wallCentre_mem_cell (z := z + v) (n := p) (η := η / 2) (r := s) c' i (hadm i)) hℓ (-k)
  have key : wallCentre p (η / 2) c (z + v) i - wallCentre p (η / 2) c' (z + v) i -
      2 * (L : ℝ) * ((p : ℝ) * (η / 2)) * ((-k : ℤ) : ℝ) =
      -(η * (y i : ℝ) - wallCentre p (η / 2) c (z + v) i) +
        (η * (y' i : ℝ) - wallCentre p (η / 2) c' (z + v) i) - η * (δ i : ℝ) := by
    rw [hkR]
    push_cast
    ring
  have hδ : |η * (δ i : ℝ)| = η * |(δ i : ℝ)| := by rw [abs_mul, abs_of_pos hη]
  have hle : |wallCentre p (η / 2) c (z + v) i - wallCentre p (η / 2) c' (z + v) i -
      2 * (L : ℝ) * ((p : ℝ) * (η / 2)) * ((-k : ℤ) : ℝ)| ≤
        2 * (r + 3 * η / 2) + η * |(δ i : ℝ)| := by
    rw [key, ← hδ]
    have a1 := abs_le.1 (hy i)
    have a2 := abs_le.1 (hy' i)
    have a3 := abs_le.1 (le_refl |η * (δ i : ℝ)|)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- **A supporting endpoint is a supporting base site or one step after it**: if the bond
`(x, μ)` or the bond `(x - e_μ, μ)` carries a nonzero value of `f`, there are a base site `b` with
`f(b, μ) ≠ 0` and an offset `ε ∈ {0, 1}³` with `x = b + ε`. -/
theorem exists_base_of_endpoint {n : ℕ} {f : LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ}
    {x : Fin 3 → ZMod n} (h : ∃ μ, f ⟨x, μ⟩ ≠ 0 ∨ f ⟨x - Pi.single μ 1, μ⟩ ≠ 0) :
    ∃ (b : Fin 3 → ZMod n) (μ : Fin 3) (ε : Fin 3 → ℤ), f ⟨b, μ⟩ ≠ 0 ∧
      (∀ i, 0 ≤ ε i ∧ ε i ≤ 1) ∧ ∀ i, x i = b i + ((ε i : ℤ) : ZMod n) := by
  obtain ⟨μ, h1 | h2⟩ := h
  · exact ⟨x, μ, 0, h1, fun i ↦ by simp, fun i ↦ by simp⟩
  · refine ⟨x - Pi.single μ 1, μ, Pi.single μ 1, h2, fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hi : i = μ
      · subst hi
        simp
      · simp [hi]
    · by_cases hi : i = μ
      · subst hi
        simp
      · simp [hi]

/-- **The supporting endpoints of distinct copies are far apart in the periodic distance of a
coordinate** (QED3.tex 31a47c5 l.17242–17251). For the data of
`exists_le_two_mul_add_mul_abs_of_periodizedSource_referenceCellForm_ne_zero` and endpoints `x`,
`x'` of supporting bonds of the copies in `c ≠ c'`: in some coordinate `i`,
`ℓ_c/4 + 2s - 2 (r + 3η/2) - η ≤ η |x_i - x'_i|_per`. -/
theorem exists_le_mul_natAbs_valMinAbs_sub_of_referenceCellForm {n L p : ℕ} [NeZero n]
    (hnp : n = L * p) {η r s : ℝ} (hη : 0 < η) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    {z : ProbeSpace} (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (v : ProbeSpace)
    (hadm : ∀ μ, (p : ℝ) * (η / 2) / 8 + s ≤ (z + v) μ ∧
      (z + v) μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8 - s) (hs : 0 < s)
    {c c' : Fin 3 → ℕ} (hc : ∀ μ, c μ < 2 * L) (hc' : ∀ μ, c' μ < 2 * L) (hcc : c ≠ c')
    {x x' : Fin 3 → ZMod n}
    (h : ∃ μ, periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)
        (LatticeLink.equivCubicalCell ⟨x, μ⟩) ≠ 0 ∨
      periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)
        (LatticeLink.equivCubicalCell ⟨x - Pi.single μ 1, μ⟩) ≠ 0)
    (h' : ∃ μ, periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c')
        (LatticeLink.equivCubicalCell ⟨x', μ⟩) ≠ 0 ∨
      periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c')
        (LatticeLink.equivCubicalCell ⟨x' - Pi.single μ 1, μ⟩) ≠ 0) :
    ∃ i, (p : ℝ) * (η / 2) / 4 + 2 * s - 2 * (r + 3 * η / 2) - η ≤
      η * (((x i - x' i).valMinAbs.natAbs : ℕ) : ℝ) := by
  obtain ⟨b, μ, ε, hb, hε, hxb⟩ := exists_base_of_endpoint (f := fun l ↦ periodizedSource
    (fun _ ↦ n) η (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) h
  obtain ⟨b', μ', ε', hb', hε', hxb'⟩ := exists_base_of_endpoint (f := fun l ↦ periodizedSource
    (fun _ ↦ n) η (referenceCellForm p η v β c') (LatticeLink.equivCubicalCell l)) h'
  have hb'b : ∀ i, b' i = b i +
      (((ε i - (x i - x' i).valMinAbs - ε' i : ℤ)) : ZMod n) := fun i ↦ by
    have e1 := hxb i
    have e2 := hxb' i
    push_cast
    linear_combination e1 - e2
  obtain ⟨i, hi⟩ := exists_le_two_mul_add_mul_abs_of_periodizedSource_referenceCellForm_ne_zero
    hnp hη hβz v hadm hs hc hc' hcc (fun i ↦ ε i - (x i - x' i).valMinAbs - ε' i) hb'b hb hb'
  refine ⟨i, ?_⟩
  have hab : |((ε i - (x i - x' i).valMinAbs - ε' i : ℤ) : ℝ)| ≤
      (((x i - x' i).valMinAbs.natAbs : ℕ) : ℝ) + 1 := by
    have h1 := hε i
    have h2 := hε' i
    have hn : (((x i - x' i).valMinAbs.natAbs : ℕ) : ℝ) = |((x i - x' i).valMinAbs : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hn]
    have hD1 := abs_le.1 (le_refl |((x i - x' i).valMinAbs : ℝ)|)
    have e1 : (0 : ℝ) ≤ (ε i : ℝ) := by exact_mod_cast h1.1
    have e2 : (ε i : ℝ) ≤ 1 := by exact_mod_cast h1.2
    have e3 : (0 : ℝ) ≤ (ε' i : ℝ) := by exact_mod_cast h2.1
    have e4 : (ε' i : ℝ) ≤ 1 := by exact_mod_cast h2.2
    push_cast
    exact abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_left hab hη.le]

/-- **`d_sep ≥ ℓ_*/(8L) - 1` at every admitted placement** (QED3.tex 31a47c5 l.17242–17251 and
l.17279–17281: "the supporting endpoints of distinct `ĉ_c` are separated, in coordinates at the
stopping scale, by at least `ℓ_*/(8L)`", `d_sep := min_{c ≠ c'} d(P_c, P_{c'}) ≥ ℓ_*/(8L) - 1`),
a THEOREM. WHAT DIFFERS from eq:interacting-probe-separation (l.17279–17281), said first: (1) the
two copies are assumed nonzero (an empty `P_c` has distance `0` here, the print's `d_sep = ∞`,
l.17293–17294); (2) the bound is stated for each pair `c ≠ c'`, the print's `d_sep` is their
minimum; (3) `ℓ_*` is `N₁`, the unit blocks per side, and the print's `= M r_*/(8L) - 1`
(`ℓ_* = M r_*`, l.17120) is not part of the statement; (4) `P_c` are the labels of the carrier's
cornered unit blocks, the print's are the block centres (their differences agree). Also `η ≤ 1`
(the print's `η = L^{-N}`, l.17097) and cells of `{0, …, 2L - 1}³`.
For the fine torus `(ℤ/n)³`, `n = t N₁`
(`t = L^k` sites per unit block, `ℓ_* = N₁` unit blocks per side) `= L p`, cells of side
`ℓ_c = p η / 2`, a two-form supported in `‖y - z‖ ≤ r`, an admitted placement `v` (the cube
`z + v ± (r + 2)` in `[ℓ_c/8, 7ℓ_c/8]³`), any family `ĉ_c = κ₀ S_c` (`S_c` the periodized source
of `referenceCellForm p η v β c`) and cells `c ≠ c'`: the unit blocks `P_c`, `P_{c'}` of
the endpoints of the supporting bonds have periodic sup distance at least `N₁/(8L) - 1`. Even
and odd (reflected) cell indices are covered. -/
theorem div_sub_one_le_setTorusSupDist_of_admittedPlacement {L p t N₁ : ℕ} [NeZero t]
    [NeZero N₁] (hnp : t * N₁ = L * p) (hL : 0 < L) {η r : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hr : 0 ≤ r) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (v : ProbeSpace)
    (hadm : ∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8)
    {κ₀ : ℝ} (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (t * N₁)) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = κ₀ * periodizedSource (fun _ ↦ t * N₁) η
      (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l))
    {c c' : Fin 3 → ℕ} (hc : ∀ μ, c μ < 2 * L) (hc' : ∀ μ, c' μ < 2 * L) (hcc : c ≠ c')
    (hne : ĉ c ≠ 0) (hne' : ĉ c' ≠ 0) :
    (N₁ : ℝ) / (8 * L) - 1 ≤ ZMod.setTorusSupDist
      (((univ : Finset (Fin 3 → ZMod (t * N₁))).filter fun x ↦
        ∃ μ, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image (torusCoarse t N₁))
      (((univ : Finset (Fin 3 → ZMod (t * N₁))).filter fun x ↦
        ∃ μ, ĉ c' ⟨x, μ⟩ ≠ 0 ∨ ĉ c' ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image (torusCoarse t N₁)) := by
  have hadm' := add_le_and_le_sub_of_admittedPlacement hr hadm
  have hA : ∀ c₁, ĉ c₁ ≠ 0 → (((univ : Finset (Fin 3 → ZMod (t * N₁))).filter fun x ↦
      ∃ μ, ĉ c₁ ⟨x, μ⟩ ≠ 0 ∨ ĉ c₁ ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
        (torusCoarse t N₁)).Nonempty := by
    intro c₁ h₁
    obtain ⟨⟨x, μ⟩, hx⟩ := Function.ne_iff.1 h₁
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, μ, Or.inl hx⟩)⟩
  have hsrc : ∀ c₁ x, (∃ μ, ĉ c₁ ⟨x, μ⟩ ≠ 0 ∨ ĉ c₁ ⟨x - Pi.single μ 1, μ⟩ ≠ 0) →
      ∃ μ, periodizedSource (fun _ ↦ t * N₁) η (referenceCellForm p η v β c₁)
          (LatticeLink.equivCubicalCell ⟨x, μ⟩) ≠ 0 ∨
        periodizedSource (fun _ ↦ t * N₁) η (referenceCellForm p η v β c₁)
          (LatticeLink.equivCubicalCell ⟨x - Pi.single μ 1, μ⟩) ≠ 0 := by
    rintro c₁ x ⟨μ, h1 | h2⟩
    · rw [hĉ] at h1
      exact ⟨μ, Or.inl (right_ne_zero_of_mul h1)⟩
    · rw [hĉ] at h2
      exact ⟨μ, Or.inr (right_ne_zero_of_mul h2)⟩
  obtain ⟨a, ha, b, hb, hab⟩ := ZMod.exists_eq_setTorusSupDist (hA c hne) (hA c' hne')
  rw [hab]
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨i, hi⟩ := exists_le_mul_natAbs_valMinAbs_sub_of_referenceCellForm hnp hη hβz v hadm'
    (by linarith) hc hc' hcc (hsrc c x (Finset.mem_filter.1 hx).2)
    (hsrc c' x' (Finset.mem_filter.1 hx').2)
  have hblk := natAbs_valMinAbs_sub_le_torusCoarse x x' i
  have htor : ((((torusCoarse t N₁ x i - torusCoarse t N₁ x' i).valMinAbs.natAbs) : ℕ) : ℝ) ≤
      ((ZMod.torusSupDist (torusCoarse t N₁ x) (torusCoarse t N₁ x') : ℕ) : ℝ) := by
    exact_mod_cast ZMod.natAbs_valMinAbs_le_torusSupDist _ _ i
  have e1 : (p : ℝ) * (η / 2) / 4 + 2 * (r + 2) - 2 * (r + 3 * η / 2) - η =
      η * ((p : ℝ) / 8) + 4 * (1 - η) := by ring
  rw [e1] at hi
  have h4 : 0 ≤ 4 * (1 - η) := by linarith
  have hF : (p : ℝ) / 8 ≤ (((x i - x' i).valMinAbs.natAbs : ℕ) : ℝ) :=
    le_of_mul_le_mul_left (by linarith) hη
  have ht : (0 : ℝ) < t := by exact_mod_cast NeZero.pos t
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hpN : (t : ℝ) * N₁ = L * p := by exact_mod_cast hnp
  have hrat : (N₁ : ℝ) / (8 * L) = (p : ℝ) / 8 / t := by
    rw [div_eq_div_iff (mul_pos (by norm_num) hLr).ne' ht.ne']
    linear_combination hpN
  have hBk : (p : ℝ) / 8 / t - 1 ≤
      ((((torusCoarse t N₁ x i - torusCoarse t N₁ x' i).valMinAbs.natAbs) : ℕ) : ℝ) := by
    rw [div_sub_one ht.ne', div_le_iff₀ ht]
    nlinarith [hF, hblk]
  rw [hrat]
  linarith

/-- **The bound of the components of at least two cells at an admitted placement** (QED3.tex
31a47c5 l.18991–19007 with `d_sep ≥ ℓ_*/(8L) - 1`, l.17279–17281), a THEOREM. HYPOTHESIS, named
first: no copy of `S` vanishes (`∀ c ∈ S, ĉ c ≠ 0`; at a vanishing copy the component is `0` and
`exists_fermionThreshold_norm_component_accumulatedDeterminant_le_of_placement` holds without
it). The separation
premise of `exists_fermionThreshold_norm_component_accumulatedDeterminant_le_of_separation` is
discharged at `d_sep = ℓ_*/(8L) - 1` (`div_sub_one_le_setTorusSupDist_of_admittedPlacement`,
`ℓ_* = L M K'_k` unit blocks). WEAKER than the print, said first: as that statement (sup balls,
real characters, the existential `a` and `ē₀`, `‖t_c‖ ≤ τ` with
`τ √h C_β < e_*^{3ε}`, `e_* ≤ 1`, `ε ≤ 1`, one bound `B`, `η ≤ 1`, `p_β` with `D_β^buf = 2r + 4`).
GENERALISATION: `3M ≤ ℓ_*/(8L) - 1` in the place of
`6M + 8 ≤ d_sep` (l.18973). BINDER ORDER: as that statement with `∀ dsep` and its two premises
replaced by `3M ≤ ℓ_*/(8L) - 1` and the nonzero copies: `a` and `ē₀` are uniform in the cells,
the marks, the placement, the torus, the levels and `S`; the rate `κ` before the ceiling `ē₀` is
the print's order (l.20877–20880, l.21146–21148). -/
theorem exists_fermionThreshold_norm_component_accumulatedDeterminant_le_of_admittedPlacement
    {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
        Real.exp (-(L * (κ - Polymer.decay₀ - 1) - κ)) ≤ 1 / 2 →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ τ h e es : ℝ, 0 ≤ τ → 0 < e → 0 < es → es ≤ 1 → es ≤ e * √h →
      η * ((L ^ k : ℕ) : ℝ) ≤ h →
      τ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) < es ^ (3 * ε) →
      (∀ j < k, ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      ∀ ĉ : (Fin 3 → ℕ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
          ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ t : (Fin 3 → ℕ) → ℂ, (∀ c ∈ F, ‖t c‖ ≤ τ) →
      ∀ S : Finset (Fin 3 → ℕ), S ⊆ F → 1 < #S →
      3 * ((L ^ m : ℕ) : ℝ) ≤ ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) - 1 →
      (∀ c ∈ S, ĉ c ≠ 0) →
      ∀ G : Finset (Fin 3 → ℕ) → ℂ,
      (∀ C, G C = ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
          accumulatedDeterminant
              (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
              (A := fun j ↦ LatticeLink
                (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
              (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
              (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
                (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
                else ∅)
              (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
                (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
                  ((fun l : LatticeLink
                      (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                    c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                      (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
              (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
                (ej j) (αχ j))
          k X (fun l ↦ ∑ c ∈ C, t c * (ĉ c l : ℂ))) →
      ‖∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • G C‖ ≤
        2 ^ #S * (2 * (Cd * ((L ^ m : ℕ) : ℝ) ^ 3) *
          ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k) with
            ∀ c ∈ S, ¬Disjoint X 
          (((univ : Finset (Fin 3 →
              ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
            ∃ μ, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
              (cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m T K k))),
            Real.exp (-(κ * Polymer.size (L * chamberFlowSide L m T K k) X))) ∧
      ∀ ϑ₀ : ℝ, decay₀ + 2 ≤ κ → ϑ₀ * ((L ^ m : ℕ) : ℝ) ≤ 2 →
        ‖∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • G C‖ ≤
          2 ^ #S * 2 * Real.exp 4 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
            ((2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
            Real.exp
              (-(ϑ₀ * (((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) - 1))) := by
  obtain ⟨a, ha, H⟩ :=
    exists_fermionThreshold_norm_component_accumulatedDeterminant_le_of_separation hρ hρ1 L hL
      hL5 hε hε1 hαh0 hαh1
  refine ⟨a, ha, fun κ hκL hrate ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκL hrate
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd
    β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0 hes1 hesh hah
    hpoly hej ĉ hĉ t ht S hSF hS2 h3 hne G hG ↦ ?_⟩
  exact H CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd β z η r B hη
    hη1 hr hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0 hes1 hesh hah hpoly hej ĉ hĉ t ht
    S hSF hS2 _ h3 (fun c hc c' hc' hcc ↦
      div_sub_one_le_setTorusSupDist_of_admittedPlacement hp (NeZero.pos L) hη hη1 hr hβz v hadm
        ĉ hĉ (hF c (hSF hc)) (hF c' (hSF hc')) hcc (hne c hc) (hne c' hc')) G hG

/-- **Every hypothesis of T2 at the printed radius holds at a nonzero copy** (witness of
`exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_markRadius`; QED3.tex 31a47c5
l.17919–17923, l.17133–17138): for odd `L ≥ 5`, every stop level `k`, constant `a'`, ceiling
`ē₀ > 0` and exponent `ε`, at the frame of `exists_probeGain_stop_markedField_witness` (rate
`κ = 0`, so its threshold is the one at `κ_w = 2` of the theorem): the side data, the level
charges and characters, a smooth bump source with its bounds, an admitted placement, the scales
`h`, `e`, `e_* = e √a_*` with `e_* ≤ e √h` and `η L^k ≤ h`, the charges `e_j L^{(k-j)/2} = e_*`, a
positive printed radius `t_x^+`, and the copy in the cell `0`, which is NONZERO. NOT shown: any
size of the analytic function or of `t_x^+`; the premises of the free coarse log (the
reduction `exists_chargeCeiling_analyticOnNhd_oneCellFreeLog`); a cell other than `0` (no
reflected copy); a source other than this bump; that the print's frame implies the existential
constants. -/
theorem exists_markRadius_witness {L : ℕ} [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) (k : ℕ)
    (a' ē₀ ε : ℝ) (hē₀ : 0 < ē₀) :
    ∃ m T K : ℕ, L ∣ L ^ m ∧ Odd (L ^ m / L) ∧ 4 * L < L ^ m ∧
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) ∧
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) ∧
      ∃ (ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ j < k, 0 < ej j ∧ ej j ≤ ē₀ ∧ ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) ∧
      ∃ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η ∧ η ≤ 1 ∧
        0 ≤ r ∧ 0 < B ∧ (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) ∧ (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) ∧
        (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) ∧
        (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) ∧
      ∃ (p : ℕ) (v : ProbeSpace), L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p ∧
        (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
          ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) ∧
      ∃ h e es : ℝ, 0 < e ∧ 0 < es ∧ es ≤ 1 ∧ es ≤ e * √h ∧ η * ((L ^ k : ℕ) : ℝ) ≤ h ∧
        (∀ j < k, ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) ∧
        0 < es ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) ∧
      ∃ ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℝ, ĉ ≠ 0 ∧
        ∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
            (referenceCellForm p η v β 0) (LatticeLink.equivCubicalCell l) := by
  obtain ⟨_, _, _, _, m, T, K, _, hLM, hoddM, h4, hthr, _, _, hlev, _, g, z, η, r, B, _, hη, hr,
    hB, hg, hgz, hB₁, hB₂, hη1, p, v, hp, hadm, F, _, _, _, h0F, _, _, hcopy, _, as, es, h, _, _,
    e, _, _, _, hh, he, _, has, hash, hes, hes1, _, _, _, _, ej, αχ, _, hdata, haj, _⟩ :=
    exists_probeGain_stop_markedField_witness hL hL5 k a' 0 ē₀ ε hē₀
  rw [zero_add] at hthr
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hpos : 0 < as := by
    rcases hash with h1 | h1 <;> rw [h1]
    · exact div_pos hh hL0
    · exact div_pos hh (pow_pos hL0 2)
  have hle : as ≤ h := by
    rcases hash with h1 | h1 <;> rw [h1]
    · exact div_le_self hh.le hL1
    · exact div_le_self hh.le (one_le_pow₀ hL1)
  have hes0 : 0 < es := by
    rw [hes]
    exact mul_pos he (Real.sqrt_pos.2 hpos)
  have hesh : es ≤ e * √h := by
    rw [hes]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) he.le
  have hah : η * ((L ^ k : ℕ) : ℝ) ≤ h := by
    rw [has]
    exact hle
  have hN : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hκ₀ : e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ ≠ 0 :=
    mul_ne_zero (inv_ne_zero he.ne') (inv_ne_zero (Real.sqrt_pos.2 hN).ne')
  obtain ⟨l0, hl0⟩ := hcopy 0 h0F
  have hCβ : 0 < 2 * √h * (1 + h + 3 * h ^ 2) * B :=
    mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hh)) (by nlinarith [sq_nonneg h])) hB
  have hrad : 0 < es ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) :=
    div_pos (Real.rpow_pos_of_pos hes0 _) (mul_pos (Real.sqrt_pos.2 hh) hCβ)
  refine ⟨m, T, K, hLM, hoddM, h4, hthr, hlev, ej, αχ, fun j hj ↦ (hdata j hj).2.2, g, z, η, r,
    B, hη, hη1, hr, hB, hg, hgz, hB₁, hB₂, p, v, hp, hadm, h, e, es, he, hes0, hes1, hesh, hah,
    fun j hj ↦ (haj j hj).2.2, hrad, fun l ↦ e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
        (referenceCellForm p η v g 0) (LatticeLink.equivCubicalCell l), ?_, fun l ↦ rfl⟩
  intro h0
  have h1 := congrFun h0 l0
  simp only [Pi.zero_apply] at h1
  exact hl0 ((mul_eq_zero.1 h1).resolve_left hκ₀)

/-- **Every hypothesis of the component bound at an admitted placement holds at two nonzero cell
copies** (witness of
`exists_fermionThreshold_norm_component_accumulatedDeterminant_le_of_admittedPlacement`; QED3.tex
31a47c5 l.18991–19007, l.17279–17281): for odd `L ≥ 5`, every stop level `k`, constant `a`, rate
`κ`, ceiling `ē₀ > 0` and exponent `ε`, at the frame of `exists_probeGain_stop_markedField_witness`
(the smooth bump source, `η = 1/(L L^k)`, `h = 1`, the cells `0` and a second cell of
`{0, …, 2L - 1}³`, an admitted placement): the constants, the side data, the level data, the
probe, the placement, the scales, the copies `ĉ_c = e⁻¹ L^{-k/2} S_c`, constant nonzero marks with
`τ √h C_β < e_*^{3ε}`, a set `S ⊆ F` of two cells whose copies are NONZERO, and the size condition
`3M ≤ ℓ_*/(8L) - 1` (the flow side is at least `32` there) all hold. NOT shown: the two conditions
on `κ` that the theorem asks before `ē₀` (`κ ≤ L (κ - κ₀ - 1)` and the polymer-sum condition);
any size of the components or of the bound; marks of different moduli or phases; a reflected
copy; a source other than this bump; that the print's frame implies the existential constants. -/
theorem exists_componentBound_admittedPlacement_witness {L : ℕ} [NeZero L] (hL : Odd L)
    (hL5 : 5 ≤ L) (k : ℕ) (a κ ē₀ ε : ℝ) (hē₀ : 0 < ē₀) :
    ∃ CF γw : ℝ, 0 ≤ γw ∧ 32 * a * Real.exp (27 * (κ + 2)) ≤ CF ∧
    ∃ m T K : ℕ, L ∣ L ^ m ∧ Odd (L ^ m / L) ∧ 4 * L < L ^ m ∧
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) ∧
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) ∧
      ∃ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
          ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) ∧
      ∃ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η ∧ η ≤ 1 ∧
        0 ≤ r ∧ 0 < B ∧ (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) ∧ (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) ∧
        (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) ∧
        (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) ∧
      ∃ (p : ℕ) (v : ProbeSpace), L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p ∧
        (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
          ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) ∧
      ∃ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) ∧
      ∃ τ h e es : ℝ, 0 ≤ τ ∧ 0 < e ∧ 0 < es ∧ es ≤ 1 ∧ es ≤ e * √h ∧
        η * ((L ^ k : ℕ) : ℝ) ≤ h ∧
        τ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) < es ^ (3 * ε) ∧
        (∀ j < k, ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) ∧
      ∃ (ĉ : (Fin 3 → ℕ) →
          LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            (Fin 3) → ℝ) (t : (Fin 3 → ℕ) → ℂ) (S : Finset (Fin 3 → ℕ)),
        (∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
            (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) ∧
        (∀ c ∈ F, ‖t c‖ ≤ τ) ∧ (∀ c ∈ F, t c ≠ 0) ∧ S ⊆ F ∧ #S = 2 ∧
        3 * ((L ^ m : ℕ) : ℝ) ≤ ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) - 1 ∧
        ∀ c ∈ S, ĉ c ≠ 0 := by
  obtain ⟨CF, γw, hγw, hCF, m, T, K, _, hLM, hoddM, h4, hthr, _, _, hlev, hside, g, z, η, r, B, _,
    hη, hr, hB, hg, hgz, hB₁, hB₂, hη1, p, v, hp, hadm, F, _, hF, _, h0F, hc1, _, hcopy, _, as, es,
    h, Cβ, _, e, t, _, ht0, hh, he, _, has, hash, hes, hes1, hCβ, _, htx, mj, ej, αχ, _, hdata, haj,
    _⟩ := exists_probeGain_stop_markedField_witness hL hL5 k a κ ē₀ ε hē₀
  obtain ⟨c1, hc1F, hc1ne⟩ := hc1
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hpos : 0 < as := by
    rcases hash with h1 | h1 <;> rw [h1]
    · exact div_pos hh hL0
    · exact div_pos hh (pow_pos hL0 2)
  have hle : as ≤ h := by
    rcases hash with h1 | h1 <;> rw [h1]
    · exact div_le_self hh.le hL1
    · exact div_le_self hh.le (one_le_pow₀ hL1)
  have hes0 : 0 < es := by
    rw [hes]
    exact mul_pos he (Real.sqrt_pos.2 hpos)
  have hesh : es ≤ e * √h := by
    rw [hes]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) he.le
  have hah : η * ((L ^ k : ℕ) : ℝ) ≤ h := by
    rw [has]
    exact hle
  have hN : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hκ₀ : e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ ≠ 0 :=
    mul_ne_zero (inv_ne_zero he.ne') (inv_ne_zero (Real.sqrt_pos.2 hN).ne')
  have hSF : ({0, c1} : Finset (Fin 3 → ℕ)) ⊆ F := by
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact h0F
    · rw [Finset.mem_singleton.1 hc]
      exact hc1F
  have hsize : 3 * ((L ^ m : ℕ) : ℝ) ≤
      ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) - 1 := by
    have hs : 31 * L + 16 < L * chamberFlowSide L m T K k := by exact_mod_cast hside
    have h31 : L * 31 < L * chamberFlowSide L m T K k := by
      calc L * 31 = 31 * L := mul_comm _ _
        _ < 31 * L + 16 := by omega
        _ < _ := hs
    have h32n : 32 ≤ chamberFlowSide L m T K k := Nat.lt_of_mul_lt_mul_left h31
    have h32 : (32 : ℝ) ≤ (chamberFlowSide L m T K k : ℝ) := by exact_mod_cast h32n
    have hLm : (1 : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (NeZero.pos L)
    have e8 : ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) =
        ((L ^ m : ℕ) : ℝ) * (chamberFlowSide L m T K k : ℝ) / 8 := by
      rw [div_eq_div_iff (mul_pos (by norm_num) hL0).ne' (by norm_num)]
      push_cast
      ring
    rw [e8]
    nlinarith
  refine ⟨CF, γw, hγw, hCF, m, T, K, hLM, hoddM, h4, hthr, hlev, mj, ej, αχ, hdata, g, z, η, r, B,
    hη, hη1, hr, hB, hg, hgz, hB₁, hB₂, p, v, hp, hadm, F, hF, ‖t‖, h, e, es, norm_nonneg _, he,
    hes0, hes1, hesh, hah, by rw [← hCβ]; exact htx, fun j hj ↦ (haj j hj).2.2,
    fun c l ↦ e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
        (referenceCellForm p η v g c) (LatticeLink.equivCubicalCell l),
    fun _ ↦ t, {0, c1}, fun _ _ ↦ rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ ht0, hSF,
    Finset.card_pair hc1ne.symm, hsize, fun c hc h0 ↦ ?_⟩
  obtain ⟨l, hl⟩ := hcopy c (hSF hc)
  have h1 := congrFun h0 l
  simp only [Pi.zero_apply] at h1
  exact hl ((mul_eq_zero.1 h1).resolve_left hκ₀)

end CopySeparation

end AbelianGauge
