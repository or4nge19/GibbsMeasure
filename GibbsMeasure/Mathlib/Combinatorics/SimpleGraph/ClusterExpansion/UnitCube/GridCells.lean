/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.GridReflection
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Cayley

/-!
# Domains of cubes and the cells of a coarser grid

On the torus `(ℤ/M)^d` of cubes of side `s`, a domain `X` is a set of cubes connected through
common walls; its hull `X⁺` (`EuclideanSpace.cubeHull s X`) is the union of the closed cubes of
side `s` that meet a cube of `X`, in all periodic lifts. The cells of side `a` of the grid with
`2N` cells per period `sM = 2Na` are the open boxes of `EuclideanSpace.gridOpenCell`.

* `floor_eq_of_forall_segment_not_mem`: a segment that meets no grid hyperplane stays in one cell.
* `exists_subset_gridOpenCell_of_forall_lt_dist`: if every point of the cubes of a connected domain
  is at distance `> s √d` from the hyperplanes, the hull lies in one open cell.
* `exists_dist_le_of_forall_not_subset` (**[Y] Lemma 3.13 (i)**): a connected domain whose hull lies
  in no open cell has a cube within `s √d` of a hyperplane (for `d = 4`, within `2s`: the hypothesis
  `hface` of `EuclideanSpace.sum_norm_le_card_mul_tsum_cubeCount_torus`).

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §3.6, Lemma 3.13 (i).
-/

@[expose] public section

open Set Metric

namespace EuclideanSpace

variable {d M N : ℕ}

/-- **The hull `X⁺`** of a domain `X` of cubes of side `s` of `(ℤ/M)^d`: the points of the closed
cubes of side `s` that meet a cube of `X`, in all lifts. -/
def cubeHull (s : ℝ) (X : Finset (Fin d → ZMod M)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∃ m m' : Fin d → ℤ, (fun k ↦ (m k : ZMod M)) ∈ X ∧ (unitCube m ∩ unitCube m').Nonempty ∧
    ∃ w ∈ unitCube m', z = s • w}

/-- **A segment that meets no grid hyperplane stays in one cell.** -/
theorem floor_eq_of_forall_segment_not_mem {a : ℝ} (ha : 0 < a)
    {x y : EuclideanSpace ℝ (Fin d)}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∉ gridPlanes a) (μ : Fin d) :
    ⌊x μ / a⌋ = ⌊y μ / a⌋ := by
  have hx : x ∉ gridPlanes a := by simpa using h 0 ⟨le_rfl, zero_le_one⟩
  have hy : y ∉ gridPlanes a := by simpa using h 1 ⟨zero_le_one, le_rfl⟩
  -- a multiple of `a` strictly between the coordinates gives a point on a hyperplane
  have hbetween : ∀ k : ℤ, ¬ (a * k - x μ) * (a * k - y μ) < 0 := by
    intro k hk
    have hk' : (a * k - x μ) * (a * k - (x μ + 1 * (y μ - x μ))) < 0 := by simpa using hk
    obtain ⟨t, ht0, ht1, ht⟩ := exists_time_of_mul_neg zero_le_one hk'
    refine h t ⟨ht0.le, ht1.le⟩ ⟨μ, k, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    exact ht
  obtain ⟨k, ⟨hx1, hx2⟩, hy1, hy2⟩ := exists_mem_Icc_of_forall ha hbetween
  have hxk : x μ ≠ a * k := fun he ↦ hx ⟨μ, k, he⟩
  have hxk' : x μ ≠ a * (k + 1) := fun he ↦ hx ⟨μ, k + 1, by rw [he]; push_cast; ring⟩
  have hyk : y μ ≠ a * k := fun he ↦ hy ⟨μ, k, he⟩
  have hyk' : y μ ≠ a * (k + 1) := fun he ↦ hy ⟨μ, k + 1, by rw [he]; push_cast; ring⟩
  have fl : ∀ u : ℝ, a * k ≤ u → u < a * (k + 1) → ⌊u / a⌋ = k := fun u h1 h2 ↦ by
    rw [Int.floor_eq_iff, le_div_iff₀ ha, div_lt_iff₀ ha]
    constructor <;> linarith
  rw [fl _ hx1 (lt_of_le_of_ne hx2 hxk'), fl _ hy1 (lt_of_le_of_ne hy2 hyk')]

/-- A point off the hyperplanes lies in the open cell of its floor. -/
theorem mem_gridOpenCell_floor {a : ℝ} (ha : 0 < a) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∉ gridPlanes a) :
    z ∈ gridOpenCell a (N := N) fun μ ↦ ((⌊z μ / a⌋ : ℤ) : ZMod (2 * N)) := fun μ ↦ by
  refine ⟨⌊z μ / a⌋, rfl, lt_of_le_of_ne ?_ fun he ↦ hz ⟨μ, _, he.symm⟩, ?_⟩
  · have := Int.floor_le (z μ / a)
    rw [le_div_iff₀ ha] at this
    linarith
  · have := Int.lt_floor_add_one (z μ / a)
    rw [div_lt_iff₀ ha] at this
    linarith

/-- The points of the segment `[x, y]` are within `dist x y` of `x`. -/
theorem dist_segment_le (x y : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x (x + t • (y - x)) ≤ dist x y := by
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht.1, dist_comm, dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

variable [NeZero M]

/-- **A connected domain far from the hyperplanes has its hull in one open cell**: if every point
of the cubes of `X` is at distance `> s √d` from the grid hyperplanes of side `a`, with the periods
`s M = 2 N a`, then `X⁺` lies in one open cell. -/
theorem exists_subset_gridOpenCell_of_forall_lt_dist {s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hper : s * M = 2 * N * a) {X : Finset (Fin d → ZMod M)}
    (hX : ((SimpleGraph.addCayley (Set.range fun k : Fin d ↦ Pi.single k (1 : ZMod M))).induce
      (X : Set (Fin d → ZMod M))).Connected)
    (h : ∀ m : Fin d → ℤ, (fun k ↦ (m k : ZMod M)) ∈ X → ∀ w ∈ unitCube m,
      ∀ q ∈ gridPlanes a, s * √d < dist (s • w) q) :
    ∃ c : Fin d → ZMod (2 * N), cubeHull s X ⊆ gridOpenCell a c := by
  -- the corner of a cube and the floor index of the cube
  set corner : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun m ↦
    WithLp.toLp 2 fun μ ↦ (m μ : ℝ) with hcorner
  set idx : (Fin d → ℤ) → Fin d → ℤ := fun m μ ↦ ⌊(s • corner m) μ / a⌋ with hidx
  have hsd : 0 ≤ s * √(d : ℝ) := mul_nonneg hs.le (Real.sqrt_nonneg _)
  -- points of the cubes of `X` are off the hyperplanes
  have hoff : ∀ m, (fun k ↦ (m k : ZMod M)) ∈ X → ∀ w ∈ unitCube m, s • w ∉ gridPlanes a :=
    fun m hm w hw hq ↦ by
      have := h m hm w hw _ hq
      rw [dist_self] at this
      linarith
  -- a cube of `X` lies in the cell of its index
  have hcube : ∀ m, (fun k ↦ (m k : ZMod M)) ∈ X → ∀ w ∈ unitCube m, ∀ μ,
      ⌊(s • w) μ / a⌋ = idx m μ := by
    intro m hm w hw μ
    refine (floor_eq_of_forall_segment_not_mem ha (fun t ht hq ↦ ?_) μ).symm
    have hmem : corner m + t • (w - corner m) ∈ unitCube m :=
      (convex_unitCube m).add_smul_sub_mem (toLp_mem_unitCube m) hw ht
    refine hoff m hm _ hmem ?_
    have e : s • corner m + t • (s • w - s • corner m) = s • (corner m + t • (w - corner m)) := by
      ext ν
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [← e]
    exact hq
  -- the points of the hull lie in the cell of a cube of `X`
  have hhull : ∀ z ∈ cubeHull s X, ∃ m, (fun k ↦ (m k : ZMod M)) ∈ X ∧ z ∉ gridPlanes a ∧
      ∀ μ, ⌊z μ / a⌋ = idx m μ := by
    rintro z ⟨m, m', hm, ⟨w'', hw''m, hw''m'⟩, w', hw', rfl⟩
    have hd : dist (s • w'') (s • w') ≤ s * √d := by
      rw [dist_smul₀, Real.norm_of_nonneg hs.le]
      have := dist_le_sqrt_card_of_mem_unitCube hw''m' hw'
      rw [Fintype.card_fin] at this
      exact mul_le_mul_of_nonneg_left this hs.le
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, s • w'' + t • (s • w' - s • w'') ∉ gridPlanes a :=
      fun t ht hq ↦ by
        have h1 := h m hm w'' hw''m _ hq
        have h2 := dist_segment_le (s • w'') (s • w') ht
        linarith
    refine ⟨m, hm, by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩, fun μ ↦ ?_⟩
    rw [← floor_eq_of_forall_segment_not_mem ha hseg μ, hcube m hm w'' hw''m μ]
  -- the cell of a cube does not depend on its lift
  have hlift : ∀ m m' : Fin d → ℤ, (fun k ↦ (m k : ZMod M)) = (fun k ↦ (m' k : ZMod M)) →
      (fun μ ↦ ((idx m μ : ℤ) : ZMod (2 * N))) = fun μ ↦ ((idx m' μ : ℤ) : ZMod (2 * N)) := by
    intro m m' hmm'
    funext μ
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (m μ) (m' μ) M).1
      (congrFun hmm' μ)
    have e : (s • corner m') μ / a = (s • corner m) μ / a + (2 * N * q : ℤ) := by
      simp only [hcorner, PiLp.smul_apply, smul_eq_mul]
      have hq' : (m' μ : ℝ) = m μ + M * q := by
        have := congrArg (fun z : ℤ ↦ (z : ℝ)) hq
        push_cast at this
        linarith
      rw [hq']
      field_simp
      push_cast
      linear_combination q * hper
    simp only [hidx]
    rw [e, Int.floor_add_intCast]
    push_cast
    rw [show ((2 : ZMod (2 * N)) * N) = ((2 * N : ℕ) : ZMod (2 * N)) by push_cast; ring,
      ZMod.natCast_self, zero_mul, add_zero]
  -- the cell of a cube of `X`, read through its canonical lift
  set cell : (Fin d → ZMod M) → Fin d → ZMod (2 * N) := fun b μ ↦
    ((idx (fun k ↦ ((b k).val : ℤ)) μ : ℤ) : ZMod (2 * N)) with hcell
  have hcanon : ∀ m : Fin d → ℤ, cell (fun k ↦ (m k : ZMod M)) =
      fun μ ↦ ((idx m μ : ℤ) : ZMod (2 * N)) := fun m ↦
    hlift _ m (funext fun k ↦ by simp)
  -- adjacent cubes of `X` have the same cell
  have hadj : ∀ b b' : Fin d → ZMod M, b ∈ X → b' ∈ X →
      (SimpleGraph.addCayley (Set.range fun k : Fin d ↦ Pi.single k (1 : ZMod M))).Adj b b' →
      cell b = cell b' := by
    have one_step : ∀ b b' : Fin d → ZMod M, b ∈ X → b' ∈ X → ∀ μ,
        -b + b' = Pi.single μ 1 → cell b = cell b' := by
      intro b b' hb hb' μ hbb'
      set m : Fin d → ℤ := fun k ↦ ((b k).val : ℤ) with hm
      have hmb : (fun k ↦ (m k : ZMod M)) = b := funext fun k ↦ by simp [hm]
      have hmb' : (fun k ↦ (((m + Pi.single μ (1 : ℤ)) : Fin d → ℤ) k : ZMod M)) = b' := by
        funext k
        have := congrFun hbb' k
        simp only [Pi.add_apply, Pi.neg_apply] at this
        by_cases hk : k = μ
        · subst hk
          simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_add, Int.cast_one] at this ⊢
          rw [show m k = ((b k).val : ℤ) from rfl]
          simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
          linear_combination -this
        · simp only [Pi.add_apply, Pi.single_eq_of_ne hk, add_zero] at this ⊢
          rw [show m k = ((b k).val : ℤ) from rfl]
          simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
          linear_combination -this
      have hp : corner (m + Pi.single μ (1 : ℤ)) ∈ unitCube m ∧
          corner (m + Pi.single μ (1 : ℤ)) ∈ unitCube (m + Pi.single μ (1 : ℤ)) := by
        refine ⟨fun k ↦ ?_, toLp_mem_unitCube _⟩
        simp only [hcorner, Pi.add_apply]
        by_cases hk : k = μ
        · subst hk; simp
        · simp [Pi.single_eq_of_ne hk]
      rw [← hmb, ← hmb', hcanon, hcanon]
      funext ν
      rw [← hcube m (hmb ▸ hb) _ hp.1 ν, hcube _ (hmb' ▸ hb') _ hp.2 ν]
    intro b b' hb hb' hbb'
    obtain ⟨-, ⟨μ, hμ⟩ | ⟨μ, hμ⟩⟩ := (SimpleGraph.addCayley_adj _ b b').1 hbb'
    · exact one_step b b' hb hb' μ hμ.symm
    · exact (one_step b' b hb' hb μ hμ.symm).symm
  -- by connectivity, all cubes of `X` have one cell
  obtain ⟨⟨b₀, hb₀⟩⟩ := hX.nonempty
  have hwalk : ∀ (u v : (X : Set (Fin d → ZMod M)))
      (_ : ((SimpleGraph.addCayley (Set.range fun k : Fin d ↦ Pi.single k (1 : ZMod M))).induce
        (X : Set (Fin d → ZMod M))).Walk u v), cell u.1 = cell v.1 := by
    intro u v p
    induction p with
    | nil => rfl
    | cons hu _ ih => exact (hadj _ _ (Subtype.prop _) (Subtype.prop _) hu).trans ih
  have hconst : ∀ b ∈ X, cell b = cell b₀ := fun b hb ↦ by
    obtain ⟨p⟩ := hX.preconnected ⟨b, Finset.mem_coe.2 hb⟩ ⟨b₀, hb₀⟩
    exact hwalk ⟨b, Finset.mem_coe.2 hb⟩ ⟨b₀, hb₀⟩ p
  refine ⟨cell b₀, fun z hz ↦ ?_⟩
  obtain ⟨m, hm, hzoff, hzidx⟩ := hhull z hz
  have hmem := mem_gridOpenCell_floor (N := N) ha hzoff
  have : (fun μ ↦ ((⌊z μ / a⌋ : ℤ) : ZMod (2 * N))) = cell b₀ := by
    rw [← hconst _ hm, hcanon]
    funext μ
    rw [hzidx]
  rwa [this] at hmem

/-- **[Y] Lemma 3.13 (i)**: a connected domain of cubes of side `s` whose hull lies in no open cell
of side `a` (`s M = 2 N a`) has a cube within `s √d` of a grid hyperplane. -/
theorem exists_dist_le_of_forall_not_subset {s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hper : s * M = 2 * N * a) {X : Finset (Fin d → ZMod M)}
    (hX : ((SimpleGraph.addCayley (Set.range fun k : Fin d ↦ Pi.single k (1 : ZMod M))).induce
      (X : Set (Fin d → ZMod M))).Connected)
    (h : ∀ c : Fin d → ZMod (2 * N), ¬ cubeHull s X ⊆ gridOpenCell a c) :
    ∃ m : Fin d → ℤ, (fun k ↦ (m k : ZMod M)) ∈ X ∧ ∃ w ∈ unitCube m,
      ∃ q ∈ gridPlanes a, dist (s • w) q ≤ s * √d := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c, hc⟩ := exists_subset_gridOpenCell_of_forall_lt_dist hs ha hper hX hcon
  exact h c hc

end EuclideanSpace
