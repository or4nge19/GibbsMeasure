/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.StepPullback
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerNewAverageRebase
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteOneBlockLocal
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerRebase
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.SecondOfLip
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBoundWitness

/-!
# The second jet of a row of the new averages under a local plaquette bound

T. Bałaban, CMP 98 (1985), 17, (149) (PDF p. 40), read at the carrier's new average: the second
derivative at `0` of a row `Z ↦ Q_c(Z)` of the continued chart `towerNewCoordC` of level `i`,
under a plaquette bound `a s⁻²`, `s = L^{K-i}`, on the rectangle of the two blocks of `c` ONLY, is
`O(s^{2-d})` times the restriction of the first argument to the two blocks and the sum of the second
over them (`exists_norm_fderiv_fderiv_towerNewCoordC_apply_le_of_rect_plaquette`).

* The rectangle: `val_sub_towerCorner_le_of_towerIndex`, `val_sub_towerCorner_lt_of_towerIndex`
  (the sites and the links of the two blocks of `c`, at the fine corner `towerCorner … c.site`).
* The cast of the block sums: `towerIndex_castSite_towerSize_add_of_castSite`,
  `blockPairSum_castLink_towerSize_add`.
* The theorem, from the fold of the field onto the rectangle (`StepPullback`), the locality and the
  rebasing of the row (`TowerNewAverageRebase`), the global first-derivative bound
  (`StepChartAtPlaquetteOneBlockLocal`) and `analyticAt_and_norm_fderiv_fderiv_apply_le_of_comp`.

The scope is `N ≥ ν₁`: the torus of level `i` has at least four sites per direction, so the two
blocks form a genuine rectangle of the fine torus.
-/

@[expose] public section

open Complex Filter Topology

namespace LatticeGauge

open LargeField

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
/-- **The two blocks of a coarse link lie in a rectangle at the corner of the first**: for a link
`c` of level `i ≤ K` of a tower with at least two sites per direction on the level `i`, every fine
site `x` whose site of level `i` is an end point of `c` is `a + j` with `a` the fine corner of the
block of `c.site` (`towerCorner`) and `0 ≤ j κ ≤ q κ`, `q = 2 s - 1` in the direction of `c` and
`s - 1` in the others, `s = L^{K-i}` (`j κ = (x κ - a κ).val`; across the seam of the torus in the
direction of `c` the second block follows the first). -/
theorem val_sub_towerCorner_le_of_towerIndex {L N K : ℕ} [NeZero L] [NeZero N] {i : ℕ}
    (hi : i ≤ K) (hM2 : 2 ≤ towerSize L N i) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    {x : ι → ZMod (towerSize L N K)}
    (hx : towerIndex L N K i x = c.site ∨
      towerIndex L N K i x = c.site + Pi.single c.dir 1) (κ : ι) :
    (x κ - towerCorner L N K i c.site κ).val ≤
      if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1 := by
  have hs : 0 < L ^ (K - i) := pow_pos (NeZero.pos L) _
  have hM : 0 < towerSize L N i := towerSize_pos i
  have hn : towerSize L N K = L ^ (K - i) * towerSize L N i := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
  have ha := val_towerCorner (L := L) (N := N) hi c.site κ
  have ht := val_towerIndex (L := L) (N := N) hi x κ
  have hxlt := (x κ).val_lt
  have hclt := (c.site κ).val_lt
  have hle : ∀ m : ℕ, m ≤ L ^ (K - i) - 1 →
      m ≤ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1 := fun m hm ↦ by
    split_ifs <;> omega
  -- the same block as `c.site` in the direction `κ`
  have hsame : (towerIndex L N K i x κ).val = (c.site κ).val →
      (x κ - towerCorner L N K i c.site κ).val ≤ L ^ (K - i) - 1 := by
    intro h
    rw [ht] at h
    have h1 := Nat.div_mul_le_self (x κ).val (L ^ (K - i))
    have h2 := Nat.lt_div_mul_add (a := (x κ).val) hs
    rw [h] at h1 h2
    rw [ZMod.val_sub (by rw [ha]; exact h1), ha]
    omega
  rcases hx with hx | hx
  · exact hle _ (hsame (by rw [hx]))
  · by_cases hκ : κ = c.dir
    · subst hκ
      rw [ite_eq_left rfl]
      have hv := congrArg (fun z : ι → ZMod (towerSize L N i) ↦ (z c.dir).val) hx
      simp only [Pi.add_apply, Pi.single_eq_same] at hv
      rw [ht] at hv
      have hcv : (c.site c.dir + 1).val = ((c.site c.dir).val + 1) % towerSize L N i := by
        rw [← ZMod.val_natCast, Nat.cast_succ, ZMod.natCast_zmod_val]
      rw [hcv] at hv
      have h1 := Nat.div_mul_le_self (x c.dir).val (L ^ (K - i))
      have h2 := Nat.lt_div_mul_add (a := (x c.dir).val) hs
      rw [hv] at h1 h2
      by_cases hw : (c.site c.dir).val + 1 < towerSize L N i
      · rw [Nat.mod_eq_of_lt hw] at h1 h2
        rw [ZMod.val_sub (by rw [ha]; nlinarith), ha]
        have : ((c.site c.dir).val + 1) * L ^ (K - i) =
            (c.site c.dir).val * L ^ (K - i) + L ^ (K - i) := by ring
        omega
      · have hw' : (c.site c.dir).val + 1 = towerSize L N i := by omega
        rw [hw', Nat.mod_self, zero_mul, zero_add] at h2
        have hxa : x c.dir - towerCorner L N K i c.site c.dir =
            ((((x c.dir).val + L ^ (K - i)) : ℕ) : ZMod (towerSize L N K)) := by
          have e1 : (towerCorner L N K i c.site c.dir) =
              (((towerSize L N i - 1) * L ^ (K - i) : ℕ) : ZMod (towerSize L N K)) := by
            rw [← ZMod.natCast_zmod_val (towerCorner L N K i c.site c.dir), ha,
              show (c.site c.dir).val = towerSize L N i - 1 by omega]
          have key : ∀ v p M n : ℕ, n = p * M → 1 ≤ M →
              v + p + (M - 1) * p = v + n := by
            intro v p M n h hM1
            subst h
            obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hM1
            rw [Nat.add_sub_cancel_left]
            ring
          rw [e1, sub_eq_iff_eq_add, ← Nat.cast_add, key _ _ _ _ hn hM, Nat.cast_add,
            ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
        have h3 : 2 * L ^ (K - i) ≤ towerSize L N K :=
          hn ▸ (by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hM2)
        rw [hxa, ZMod.val_natCast_of_lt (by omega)]
        omega
    · rw [ite_eq_right hκ]
      refine hsame ?_
      rw [hx, Pi.add_apply, Pi.single_eq_of_ne hκ, add_zero]

/-- One step forward adds one to the residue `(x - a).val` while it stays below the modulus. -/
theorem val_add_one_sub_of_lt {n : ℕ} (x a : ZMod n) (h : (x - a).val + 1 < n) :
    (x + 1 - a).val = (x - a).val + 1 := by
  have : NeZero n := ⟨by omega⟩
  have e : x + 1 - a = (((x - a).val + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_succ, ZMod.natCast_zmod_val]
    ring
  rw [e, ZMod.val_natCast_of_lt h]

omit [Fintype ι] in
/-- **The links of the two blocks of a coarse link are internal to the rectangle**: on a tower with
at least three sites per direction on the level `i`, a fine link both of whose end points lie in the
two blocks of `c` starts at `a + j`, `j ≤ q` (`val_sub_towerCorner_le_of_towerIndex`), with
`j < q` in its own direction. -/
theorem val_sub_towerCorner_lt_of_towerIndex {L N K : ℕ} [NeZero L] [NeZero N] {i : ℕ}
    (hi : i ≤ K) (hM : 3 ≤ towerSize L N i) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι)
    (h1 : towerIndex L N K i l.site = c.site ∨
      towerIndex L N K i l.site = c.site + Pi.single c.dir 1)
    (h2 : towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site ∨
      towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) :
    (l.site l.dir - towerCorner L N K i c.site l.dir).val <
      if l.dir = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1 := by
  have hs : 0 < L ^ (K - i) := pow_pos (NeZero.pos L) _
  have hn : towerSize L N K = L ^ (K - i) * towerSize L N i := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
  have hj := val_sub_towerCorner_le_of_towerIndex hi (by omega) c h1 l.dir
  have hq : (if l.dir = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) + 1 <
      towerSize L N K := by
    have h3 : 3 * L ^ (K - i) ≤ towerSize L N K :=
      hn ▸ (by rw [mul_comm 3]; exact Nat.mul_le_mul_left _ hM)
    split_ifs <;> omega
  have hj' := val_sub_towerCorner_le_of_towerIndex hi (by omega) c h2 l.dir
  rw [Pi.add_apply, Pi.single_eq_same, val_add_one_sub_of_lt _ _ (by omega)] at hj'
  omega

omit [Fintype ι] [LinearOrder ι] in
/-- The inverse reading of `towerIndex_castSite_towerSize_add`: a fine site of the tower over
`(ℤ/n_i)^ι`, read on the tower over `(ℤ/N)^ι`, has there the site of level `i` that it has here at
level `0`. -/
theorem towerIndex_castSite_towerSize_add_of_castSite {L N i k : ℕ} [NeZero L] [NeZero N]
    (y : ι → ZMod (towerSize L (towerSize L N i) k)) :
    towerIndex L N (i + k) i
        (castSite ι (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) y) =
      towerIndex L (towerSize L N i) k 0 y := by
  rw [← towerIndex_castSite_towerSize_add, castSite_castSite (towerSize_add L N i k).symm]

/-- **The sums over the two blocks of a coarse link are the same on the two towers**: the
`blockPairSum` of level `0` of the tower of depth `k` over `(ℤ/n_i)^ι` of a function read through
`castLink` is the `blockPairSum` of level `i` of the tower of depth `i + k` over `(ℤ/N)^ι`. -/
theorem blockPairSum_castLink_towerSize_add {L N i k : ℕ} [NeZero L] [NeZero N]
    (f : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → ℝ)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    blockPairSum (towerIndex L (towerSize L N i) k 0)
        (fun b ↦ f (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) b)) c =
      blockPairSum (towerIndex L N (i + k) i) f c := by
  have h := towerSize_add L N i k
  refine (blockPairSum_apply _ _ _).trans (Eq.trans ?_ (blockPairSum_apply _ _ _).symm)
  refine Finset.sum_nbij' (castLink _ _) (castLink _ _) (fun b hb ↦ ?_) (fun b hb ↦ ?_)
    (fun b _ ↦ castLink_castLink h.symm b) (fun b _ ↦ castLink_castLink h b) (fun b _ ↦ rfl)
  · have hb' := (Finset.mem_filter.1 hb).2
    have e1 : towerIndex L N (i + k) i
        (castSite ι (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) b.site) =
          towerIndex L (towerSize L N i) k 0 b.site :=
      towerIndex_castSite_towerSize_add_of_castSite b.site
    have e2 : towerIndex L N (i + k) i
        (castSite ι (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) b.site +
          Pi.single b.dir 1) = towerIndex L (towerSize L N i) k 0 (b.site + Pi.single b.dir 1) :=
      (congrArg (towerIndex L N (i + k) i)
        (castSite_add_single_of_eq h.symm b.site b.dir).symm).trans
        (towerIndex_castSite_towerSize_add_of_castSite _)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (congrArg (· ∈ _) e1).mpr hb'.1, (congrArg (· ∈ _) e2).mpr hb'.2⟩
  · have hb' := (Finset.mem_filter.1 hb).2
    have e1 : towerIndex L (towerSize L N i) k 0
        (castSite ι (towerSize L N (i + k)) (towerSize L (towerSize L N i) k) b.site) =
          towerIndex L N (i + k) i b.site :=
      towerIndex_castSite_towerSize_add b.site
    have e2 : towerIndex L (towerSize L N i) k 0
        (castSite ι (towerSize L N (i + k)) (towerSize L (towerSize L N i) k) b.site +
          Pi.single b.dir 1) = towerIndex L N (i + k) i (b.site + Pi.single b.dir 1) :=
      (congrArg (towerIndex L (towerSize L N i) k 0)
        (castSite_add_single_of_eq h b.site b.dir).symm).trans
        (towerIndex_castSite_towerSize_add _)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (congrArg (· ∈ _) e1).mpr hb'.1, (congrArg (· ∈ _) e2).mpr hb'.2⟩

/-- Said first: a READING of CMP 98 (1985), 17, (149) (PDF p. 40: the derivative of the remainder
`C_j(U₀, A)` of `Q_j(U₀, A)` is bounded by `C₃ |A| Q″_j`), differentiated once more at `A = 0`, at
the carrier's new average (the root average CMP 109 (0.4) with the mean over its contour family;
`towerNewCoordC`); on the scope `N ≥ ν₁` (a small torus is outside this statement), with
`F = contourFamily`.

**The second jet of a row of the new averages under a plaquette bound on its two blocks only.** For
`2 ≤ L` there are `a₀ > 0`, `C ≥ 0` and `ν₁`, depending on `d`, `L` and the algebra, such that for
every torus base `N ≥ ν₁`, every depth `K`, every level `i ≤ K` and every coarse link `c` of level
`i`, with `s = L^{K-i}`: if the plaquettes of `U` internal to the rectangle of the two blocks of `c`
(lowest corner `towerCorner … c.site + j`, `j κ ≤ q κ`, `j < q` in the two directions,
`q = 2 s - 1` along `c` and `s - 1` across) are within `a s⁻²` of `1`, `0 ≤ a ≤ a₀`, then the row
`Z ↦ Q_c(Z)` of the continued chart is analytic at `0` and
`‖Q_c″(0)(u, δ)‖ ≤ C s^{2-d} ‖u_c‖ ∑_{b} ‖δ b‖`, with `u_c` the restriction of `u` to the fine links
with both end points in the two blocks and the sum over the same links (`blockPairSum`). Nothing is
assumed on the plaquettes outside the rectangle. Proof: fold `U` onto the rectangle
(`exists_periodicExtension_norm_plaquette_le`, the torus has side `n_i s ≥ 4 s`); the row of `U` is
the row of the folded field `V` (`towerNewCoordC_apply_congr_of_towerIndex`: the two fields agree on
the links of the two blocks, `val_sub_towerCorner_lt_of_towerIndex`), which is the row of level `0`
of the tower of depth `K - i` over `(ℤ/n_i)^ι` (`towerNewCoordC_towerSize_castLink`), where every
plaquette of `V` is within `a s⁻²` of `1`; there the first-derivative difference bound
`exists_norm_fderiv_towerNewCoordC_apply_le_blockPairSum_of_fine_plaquette_of_doubleBlock` holds on
a neighbourhood of `0`, and `analyticAt_and_norm_fderiv_fderiv_apply_le_of_comp` turns it into the
analyticity and the second-derivative bound, `C = C₃ Γ²` with the constants of that theorem at `a₀`.
-/
theorem exists_norm_fderiv_fderiv_towerNewCoordC_apply_le_of_rect_plaquette
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ a₀ > 0, ∃ C ≥ 0, ∃ ν₁ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (a : ℝ), 0 ≤ a → a ≤ a₀ →
      ∀ (i : ℕ), i ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      (∀ (j : ι → ℕ) (μ ν : ι) (h : μ < ν),
        (∀ κ, j κ ≤ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
        j μ < (if μ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
        j ν < (if ν = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) U
          ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩ :
            unitary A) : A) - 1‖ ≤ a * (((L : ℝ) ^ (K - i))⁻¹) ^ 2) →
      AnalyticAt ℂ (fun Z ↦ towerNewCoordC contourFamily U i Z c) 0 ∧
      ∀ u δ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
        ‖fderiv ℂ (fderiv ℂ (fun Z ↦ towerNewCoordC contourFamily U i Z c)) 0 u δ‖ ≤
          C * ((((L : ℝ) ^ Fintype.card ι) ^ (K - i))⁻¹ * ((L : ℝ) ^ (K - i)) ^ 2) *
            ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
              if towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
                towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
                  ({c.site, c.site + Pi.single c.dir 1} : Finset _) then u l else 0‖ *
            blockPairSum (towerIndex L N K i) (fun b ↦ ‖δ b‖) c := by
  obtain ⟨r, hr, B, hB, C₁', hC₁', a₀, ha₀, ρ₁, hρ₁, H⟩ :=
    exists_norm_fderiv_towerNewCoordC_apply_le_blockPairSum_of_fine_plaquette_of_doubleBlock
      (ι := ι) A hL
  have hL0 : 0 < L := NeZero.pos L
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = 4 + 2 * (coarsePlaquetteRadius ι L + 1) := ⟨_, rfl⟩
  have hM₀1 : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ := by rw [hM₀]; nlinarith
  have hM₀4 : 4 ≤ M₀ := by omega
  obtain ⟨Γ₀, hΓ₀⟩ : ∃ Γ₀ : ℝ,
      Γ₀ = Real.exp (4 * Fintype.card ι * C₁' * a₀ / (L * ((L : ℝ) ^ 2 - 1))) := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ, C₃ = 16 * Fintype.card ι * (8 * B / r ^ 2) *
      (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hB8 : 0 ≤ 8 * B / r ^ 2 := div_nonneg (by linarith) (sq_nonneg r)
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hB8) (by positivity)) (by positivity)
  have hΓ₀0 : 0 ≤ Γ₀ := by rw [hΓ₀]; positivity
  refine ⟨a₀, ha₀, C₃ * Γ₀ ^ 2, mul_nonneg hC₃0 (sq_nonneg _),
    M₀ + 2 * ((2 * Fintype.card ι + 3) * L + 1),
    fun N K _ hN U a ha haa₀ i hi c hloc ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  simp only [Nat.add_sub_cancel_left] at hloc ⊢
  obtain ⟨c', hc'⟩ : ∃ c' : LatticeLink (ι → ZMod (towerSize L (towerSize L N i) 0)) ι, c' = c :=
    ⟨c, rfl⟩
  have hNM : N ≤ towerSize L N i := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left N (pow_pos hL0 i)
  have hM4 : 4 ≤ towerSize L N i := by omega
  have hn : towerSize L N (i + k) = L ^ k * towerSize L N i := by
    rw [towerSize_eq, towerSize_eq, pow_add]
    ring
  -- the fold of `U` onto the rectangle of the two blocks of `c`
  have hq : ∀ ν, 2 * (fun κ ↦ if κ = c.dir then 2 * L ^ k - 1 else L ^ k - 1) ν <
      towerSize L N (i + k) := by
    intro ν
    have hs : 0 < L ^ k := pow_pos hL0 k
    have h4 : 4 * L ^ k ≤ towerSize L N (i + k) :=
      hn ▸ (by rw [mul_comm 4]; exact Nat.mul_le_mul_left _ hM4)
    dsimp only
    split_ifs <;> omega
  obtain ⟨V, hV, hVU⟩ := exists_periodicExtension_norm_plaquette_le
    (a := towerCorner L N (i + k) i c.site)
    (q := fun κ ↦ if κ = c.dir then 2 * L ^ k - 1 else L ^ k - 1) hq
    (δ := a * (((L : ℝ) ^ k)⁻¹) ^ 2) (mul_nonneg ha (sq_nonneg _)) U hloc
  -- the row of `U` is the row of `V`
  have hrow : ∀ Z, towerNewCoordC contourFamily U i Z c =
      towerNewCoordC contourFamily V i Z c := by
    intro Z
    refine towerNewCoordC_apply_congr_of_towerIndex contourFamily isContourChoice_contourFamily
      (Nat.le_add_right i k) c fun l h1 h2 ↦ ⟨?_, rfl⟩
    have hj : ∀ κ, (l.site κ - towerCorner L N (i + k) i c.site κ).val ≤
        if κ = c.dir then 2 * L ^ k - 1 else L ^ k - 1 := fun κ ↦ by
      have := val_sub_towerCorner_le_of_towerIndex (Nat.le_add_right i k) (by omega) c h1 κ
      simpa only [Nat.add_sub_cancel_left] using this
    have hjl : (l.site l.dir - towerCorner L N (i + k) i c.site l.dir).val <
        if l.dir = c.dir then 2 * L ^ k - 1 else L ^ k - 1 := by
      have := val_sub_towerCorner_lt_of_towerIndex (Nat.le_add_right i k) (by omega) c l h1 h2
      simpa only [Nat.add_sub_cancel_left] using this
    have hl : l = ⟨towerCorner L N (i + k) i c.site + fun κ ↦
        (((l.site κ - towerCorner L N (i + k) i c.site κ).val : ℕ) :
          ZMod (towerSize L N (i + k))), l.dir⟩ := by
      refine LatticeLink.ext ?_ rfl
      funext κ
      simp
    rw [hl]
    exact (hVU _ l.dir hj hjl).symm
  -- the row of `V` at the level `i` is the row of level `0` of the tower over `towerSize L N i`
  have hreb : ∀ Z, towerNewCoordC contourFamily V i Z c =
      towerNewCoordC contourFamily
        (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) 0
        (fun l' ↦ Z (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) c' :=
    fun Z ↦ ((towerNewCoordC_towerSize_castLink contourFamily V Z 0 c').trans
      (congrArg (towerNewCoordC contourFamily V (i + 0) Z) ((castLink_self _ c').trans hc'))).symm
  have hV' : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1)
      (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) p :
        unitary A) : A) - 1‖ ≤ a * (((L : ℝ) ^ k)⁻¹) ^ 2 := fun p ↦ by
    rw [plaquetteHolonomy_castLink (towerSize_add L N i k) V p]
    exact hV _
  -- the radius `e`
  have hmul : ∀ X Y e : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ e → e ≤ Y / (X + 1) → X * e ≤ Y := by
    intro X Y e hX hY he h
    have h1 : e * (X + 1) ≤ Y := (le_div_iff₀ (by linarith)).1 h
    nlinarith
  obtain ⟨Γa, hΓa⟩ : ∃ Γa : ℝ,
      Γa = Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))) := ⟨_, rfl⟩
  have hΓa0 : 0 ≤ Γa := by rw [hΓa]; positivity
  have hL21 : 0 < (L : ℝ) * ((L : ℝ) ^ 2 - 1) := by nlinarith
  have hΓaΓ₀ : Γa ≤ Γ₀ := by
    rw [hΓa, hΓ₀, Real.exp_le_exp]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left haa₀ (mul_nonneg (by positivity) hC₁')) hL21.le
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℝ, X₁ = 8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (k - 0) * Γa) := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℝ, X₂ = 2 * ((L : ℝ) ^ (k - (0 + 1)) * Γa) := ⟨_, rfl⟩
  obtain ⟨X₃, hX₃⟩ : ∃ X₃ : ℝ, X₃ = C₃ * ((L : ℝ) ^ (k - (0 + 1)) * Γa) := ⟨_, rfl⟩
  have hpos : ∀ m : ℕ, 0 ≤ (L : ℝ) ^ m * Γa := fun m ↦ mul_nonneg (by positivity) hΓa0
  have hX₁0 : 0 ≤ X₁ := by rw [hX₁]; exact mul_nonneg (mul_nonneg (by norm_num) hB8) (hpos _)
  have hX₂0 : 0 ≤ X₂ := by rw [hX₂]; exact mul_nonneg (by norm_num) (hpos _)
  have hX₃0 : 0 ≤ X₃ := by rw [hX₃]; exact mul_nonneg hC₃0 (hpos _)
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min ρ₁ (min ((L : ℝ) ^ 2 / (X₁ + 1))
      (min ((r / 4) / (X₂ + 1)) (1 / (X₃ + 1)))) := ⟨_, rfl⟩
  have he0 : 0 < e := by
    rw [he]
    exact lt_min hρ₁ (lt_min (div_pos (by positivity) (by linarith))
      (lt_min (div_pos (by linarith) (by linarith)) (div_pos one_pos (by linarith))))
  have heρ : e ≤ ρ₁ := by rw [he]; exact min_le_left _ _
  have he1 : X₁ * e ≤ (L : ℝ) ^ 2 := hmul _ _ _ hX₁0 (by positivity) he0.le
    (by rw [he]; exact (min_le_right _ _).trans (min_le_left _ _))
  have he2 : X₂ * e ≤ r / 4 := hmul _ _ _ hX₂0 (by linarith) he0.le
    (by rw [he]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he3 : X₃ * e ≤ 1 := hmul _ _ _ hX₃0 zero_le_one he0.le
    (by rw [he]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hLM : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N i := by
    have : towerSize L N i ≤ L * towerSize L N i := Nat.le_mul_of_pos_left _ hL0
    omega
  have G := fun (Z' : LatticeLink (ι → ZMod (towerSize L (towerSize L N i) k)) ι → A) ↦
    H M₀ hM₀1 hM₀4 (towerSize L N i) k (by omega) hLM
      (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) a ha
      haa₀ hV' 0 e he0 heρ (by rw [← hΓa, ← hX₁]; exact he1) (by rw [← hΓa, ← hX₂]; exact he2)
      (by rw [← hΓa, ← hC₃]; rw [hX₃] at he3; linarith) 0 le_rfl (Nat.zero_le k) c' Z'
  -- the restrictions to the two blocks
  let P : (LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → A) :=
    ContinuousLinearMap.pi fun l ↦
      if towerIndex L N (i + k) i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N (i + k) i (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _)
      then ContinuousLinearMap.proj l else 0
  have hP : ∀ x l, P x l =
      if towerIndex L N (i + k) i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N (i + k) i (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _) then x l else 0 := by
    intro x l
    simp only [P, ContinuousLinearMap.pi_apply]
    split_ifs <;> simp
  let P' : (LatticeLink (ι → ZMod (towerSize L (towerSize L N i) k)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L (towerSize L N i) k)) ι → A) :=
    ContinuousLinearMap.pi fun l ↦
      if towerIndex L (towerSize L N i) k 0 l.site ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) ∧
          towerIndex L (towerSize L N i) k 0 (l.site + Pi.single l.dir 1) ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)
      then ContinuousLinearMap.proj l else 0
  have hP' : ∀ x l, P' x l =
      if towerIndex L (towerSize L N i) k 0 l.site ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) ∧
          towerIndex L (towerSize L N i) k 0 (l.site + Pi.single l.dir 1) ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) then x l else 0 := by
    intro x l
    simp only [P', ContinuousLinearMap.pi_apply]
    split_ifs <;> simp
  let T : (LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L (towerSize L N i) k)) ι → A) :=
    ContinuousLinearMap.pi fun l' ↦
      ContinuousLinearMap.proj
        (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')
  have hT : ∀ x l', T x l' =
      x (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l') := fun _ _ ↦ rfl
  have hcond : ∀ l' : LatticeLink (ι → ZMod (towerSize L (towerSize L N i) k)) ι,
      (towerIndex L (towerSize L N i) k 0 l'.site ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) ∧
          towerIndex L (towerSize L N i) k 0 (l'.site + Pi.single l'.dir 1) ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _)) ↔
        (towerIndex L N (i + k) i
            (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l').site ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N (i + k) i
            ((castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l').site +
              Pi.single
                (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l').dir 1) ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset _)) := by
    intro l'
    simp only [castLink]
    rw [towerIndex_castSite_towerSize_add_of_castSite,
      ← castSite_add_single_of_eq (towerSize_add L N i k).symm,
      towerIndex_castSite_towerSize_add_of_castSite, hc']
    exact Iff.rfl
  have hPT : ∀ z, ‖P' (T z)‖ ≤ ‖P z‖ := by
    intro z
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l' ↦ ?_
    rw [hP', hT]
    split_ifs with h
    · have h' := (hcond l').1 h
      have e1 : P z (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l') =
          z (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l') := by
        rw [hP, ite_eq_left h']
      rw [← e1]
      exact norm_le_pi_norm _ _
    · rw [norm_zero]
      exact norm_nonneg _
  have hPZ : ∀ z', P' z' = fun l ↦
      if towerIndex L (towerSize L N i) k 0 l.site ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) ∧
          towerIndex L (towerSize L N i) k 0 (l.site + Pi.single l.dir 1) ∈
            ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) then z' l else 0 :=
    fun z' ↦ funext fun l ↦ hP' z' l
  have hd : ∀ z', ‖P' z'‖ < e → DifferentiableAt ℂ
      (fun x ↦ towerNewCoordC contourFamily
        (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) 0
        x c') z' := fun z' hz' ↦ (G z' (lt_of_eq_of_lt (congrArg norm (hPZ z')).symm hz')).1
  have hbps : ∀ δ : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → A,
      blockPairSum (towerIndex L (towerSize L N i) k 0) (fun b ↦ ‖T δ b‖) c' =
        blockPairSum (towerIndex L N (i + k) i) (fun b ↦ ‖δ b‖) c := fun δ ↦
    (congrArg (blockPairSum (towerIndex L (towerSize L N i) k 0) (fun b ↦ ‖T δ b‖)) hc').trans
      (blockPairSum_castLink_towerSize_add (fun b ↦ ‖δ b‖) c)
  have hfun : (fun Z ↦ towerNewCoordC contourFamily U i Z c) =
      (fun x ↦ towerNewCoordC contourFamily
        (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) 0
        x c') ∘ T := funext fun Z ↦ (hrow Z).trans (hreb Z)
  have key : ∀ δ, AnalyticAt ℂ (fun Z ↦ towerNewCoordC contourFamily U i Z c) 0 ∧
      ∀ u, ‖fderiv ℂ (fderiv ℂ (fun Z ↦ towerNewCoordC contourFamily U i Z c)) 0 u δ‖ ≤
        C₃ * ((L : ℝ) ^ (k - 0) * Γa) * ((((L : ℝ) ^ Fintype.card ι) ^ (k - 0))⁻¹ *
          ((L : ℝ) ^ (k - 0) * Γa)) * ‖P u‖ *
          blockPairSum (towerIndex L N (i + k) i) (fun b ↦ ‖δ b‖) c := by
    intro δ
    rw [hfun]
    have hQ : 0 ≤ blockPairSum (towerIndex L N (i + k) i) (fun b ↦ ‖δ b‖) c := by
      rw [blockPairSum_apply]
      exact Finset.sum_nonneg fun b _ ↦ norm_nonneg _
    refine analyticAt_and_norm_fderiv_fderiv_apply_le_of_comp T P P' he0
      (mul_nonneg (mul_nonneg hC₃0 (hpos _)) (mul_nonneg (by positivity) (hpos _))) hPT hd hQ
      fun z' hz' ↦ ?_
    have k2 := ((G z' (lt_of_eq_of_lt (congrArg norm (hPZ z')).symm hz')).2 (T δ)).2
    rw [← hPZ z', hbps, ← hΓa, ← hC₃] at k2
    calc _ ≤ _ := k2
      _ = _ := by ring
  obtain ⟨k1, -⟩ := key 0
  refine ⟨k1, fun u δ ↦ ?_⟩
  have k2 := (key δ).2 u
  have hPu : ‖P u‖ = ‖fun l : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι ↦
      if towerIndex L N (i + k) i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
        towerIndex L N (i + k) i (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) then u l else 0‖ :=
    congrArg norm (funext fun l ↦ hP u l)
  rw [← hPu]
  refine k2.trans ?_
  simp only [Nat.sub_zero]
  have hQ : 0 ≤ blockPairSum (towerIndex L N (i + k) i) (fun b ↦ ‖δ b‖) c := by
    rw [blockPairSum_apply]
    exact Finset.sum_nonneg fun b _ ↦ norm_nonneg _
  have hLk : 0 ≤ (L : ℝ) ^ k := by positivity
  have hLd : 0 ≤ (((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ := by positivity
  have hΓ2 : Γa * Γa ≤ Γ₀ ^ 2 := by nlinarith
  calc C₃ * ((L : ℝ) ^ k * Γa) * ((((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ * ((L : ℝ) ^ k * Γa)) *
        ‖P u‖ * blockPairSum (towerIndex L N (i + k) i) (fun b ↦ ‖δ b‖) c
      = C₃ * (Γa * Γa) * ((((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ * ((L : ℝ) ^ k) ^ 2) * ‖P u‖ *
        blockPairSum (towerIndex L N (i + k) i) (fun b ↦ ‖δ b‖) c := by ring
    _ ≤ C₃ * Γ₀ ^ 2 * ((((L : ℝ) ^ Fintype.card ι) ^ k)⁻¹ * ((L : ℝ) ^ k) ^ 2) * ‖P u‖ *
        blockPairSum (towerIndex L N (i + k) i) (fun b ↦ ‖δ b‖) c := by
      refine mul_le_mul_of_nonneg_right ?_ hQ
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hΓ2 hC₃0

open scoped Matrix.Norms.L2Operator in
omit [Fintype ι] in
/-- **Joint witness of the hypotheses of
`exists_norm_fderiv_fderiv_towerNewCoordC_apply_le_of_rect_plaquette`**: for every `a₀ > 0` (in
particular the theorem's), every torus base `N` (in particular `N ≥ ν₁`), depth `K`, level `i` and
coarse link `c`, a field `U` of `2 × 2` unitaries satisfies the rectangle plaquette bound with
`a = a₀` (every plaquette of the torus is within `a₀ s⁻²` of `1`,
`exists_const_plaquetteHolonomy_le_and_ne`), and is not flat: its plaquettes in the directions
`μ₀ < ν₀` are all `≠ 1`.

Exercises: (i) premise satisfiability (the plaquette hypothesis with `a = a₀`, every `N`); (iii) the
field is curved (the non-flatness conjunct). Not (ii). -/
theorem towerNewCoordC_rect_plaquette_witness
    {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {L : ℕ} [NeZero L] (N K i : ℕ)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ (j : ι → ℕ) (μ ν : ι) (h : μ < ν),
        (∀ κ, j κ ≤ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
        j μ < (if μ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
        j ν < (if ν = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) U
          ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩ :
            unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ a₀ * (((L : ℝ) ^ (K - i))⁻¹) ^ 2) ∧
      ∀ x, plaquetteHolonomy (Pi.single · 1) U ⟨x, μ₀, ν₀, hμν⟩ ≠ 1 := by
  obtain ⟨U, h1, -, h3⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod (towerSize L N K)) (Pi.single · 1) hμν
    (η := a₀ * (((L : ℝ) ^ (K - i))⁻¹) ^ 2)
    (mul_pos ha₀ (pow_pos (inv_pos.2 (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)) 2))
  exact ⟨U, fun j μ ν h _ _ _ ↦ h1 _, h3⟩

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.val_sub_towerCorner_le_of_towerIndex' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.val_sub_towerCorner_le_of_towerIndex

/-- info:
'LatticeGauge.val_add_one_sub_of_lt' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.val_add_one_sub_of_lt

/-- info:
'LatticeGauge.val_sub_towerCorner_lt_of_towerIndex' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.val_sub_towerCorner_lt_of_towerIndex

/-- info:
'LatticeGauge.towerIndex_castSite_towerSize_add_of_castSite' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerIndex_castSite_towerSize_add_of_castSite

/-- info:
'LatticeGauge.blockPairSum_castLink_towerSize_add' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.blockPairSum_castLink_towerSize_add

/-- info:
'LatticeGauge.exists_norm_fderiv_fderiv_towerNewCoordC_apply_le_of_rect_plaquette' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_fderiv_fderiv_towerNewCoordC_apply_le_of_rect_plaquette

/-- info:
'LatticeGauge.towerNewCoordC_rect_plaquette_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewCoordC_rect_plaquette_witness

end LatticeGauge
