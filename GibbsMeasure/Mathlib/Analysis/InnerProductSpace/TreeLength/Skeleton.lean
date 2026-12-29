/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.TorusLift
public import GibbsMeasure.Mathlib.Analysis.Convex.Topology

/-!
# The size of a set of torus cubes by connected unions of cube edges

For a set `X` of cubes of the discrete torus `(ℤ/N)^ι`, the **edge size**
`d_j(X) := torusTreeLengthIn cubeSkeleton N X` is the least length of a connected network lying
in the 1-skeletons (`cubeSkeleton`, the closed edges) of a set of cubes of `ℤ^ι` projecting onto
`X` and meeting each of them. It is the size `d_j(X)` of YM3 (`YM3/YM3_main.tex`, upstream
`5d883a6`, §`sec:local-source-energies`, L62993–62995): "the least number of cube edges in a
connected union of edges contained in `X` and meeting every cube of `X`; a single corner is
allowed and has size zero". With `d = #ι`:

* `torusTreeLength_le_torusTreeLengthIn_cubeSkeleton`: Bałaban's size `d(X)` (networks anywhere
  inside the cubes) is at most `d_j(X)`;
* **finiteness** `torusTreeLengthIn_cubeSkeleton_add_one_le_card`: `d_j(X) + 1 ≤ #X` for
  wall-connected `X` (a cube across a wall of a cube with a net corner `w` has a corner at most one
  edge away from `w`, `exists_corner_segment_subset_cubeSkeleton`); with the volume bound
  `#X ≤ 3ᵈ (d_j(X) + 1)` (`card_le_three_pow_mul_torusTreeLengthIn_add_one`, every region), the
  domain count and the family sum hold for `d_j` with the constants of `d`
  (`summable_exp_neg_mul_torusTreeLengthIn_cubeSkeleton`,
  `tsum_exp_neg_mul_torusTreeLengthIn_cubeSkeleton_le`,
  `sum_cover_prod_exp_neg_mul_torusTreeLengthIn_cubeSkeleton_le_one`);
* **the identification with the source's edge count** `torusTreeLengthIn_cubeSkeleton_eq_iInf`
  (every nonempty `X`, every `N`): `d_j(X)` is the infimum of `#E` over the finite sets `S` of
  torus vertices and `E` of torus edges `(v, μ)` (from `v` to `v + e_μ`; these pairs are the links
  `LatticeGauge.LatticeLink` through `LatticeLink.equivProd`) with endpoints in `S`, the graph on
  `S` with edges `E` connected, every edge an edge of a cube of `X`, and every cube of `X` with a
  corner in `S`; `isLeast_torusTreeLengthIn_cubeSkeleton` (wall-connected `X`, the source's
  `𝒟_j`): `d_j(X)` is a natural number, the least such `#E`. An edge lies in the union of the
  closed cubes of `X` iff it is an edge of one of them, and a union of edges meets a closed cube
  iff it contains a corner of it, so this is the source's sentence.

The lower bound is topological. A preconnected set `Γ` in the 1-skeleton of `ℤ^ι` with a lattice
point is joined through the edges of `ℤ^ι` it contains
(`eq_empty_or_eq_empty_of_isPreconnected`): a point of `Γ` inside an edge that `Γ` does not
contain lies, on its side of a missing point, towards an endpoint in `Γ`, since otherwise `Γ` would
lie strictly between two missing points (`forall_mem_of_isPreconnected_of_not_mem`,
`exists_mem_line_of_isPreconnected`). The edges `Γ` contains are segments of length `1` meeting
in endpoints, so there are at most `μH[1] Γ` of them
(`card_le_hausdorffMeasure_of_edges_subset`); their reduction is the torus network
(`exists_card_le_hausdorffMeasure_of_subset_cubeSkeleton`). The upper bound
`torusTreeLengthIn_cubeSkeleton_le_card` lifts a torus network one vertex at a time
(`connected_induction`).
-/

@[expose] public section

open MeasureTheory Set SimpleGraph
open scoped ENNReal

namespace EuclideanSpace

variable {ι : Type*} {N : ℕ}

/-! ### Coordinates of lattice points and lattice edges -/

/-- A lattice point lies in the cube of `n` iff it is a corner of it. -/
theorem toLp_intCast_mem_unitCube_iff {n w : ι → ℤ} :
    WithLp.toLp 2 (fun i => (w i : ℝ)) ∈ unitCube n ↔ ∀ i, w i = n i ∨ w i = n i + 1 := by
  simp only [mem_unitCube]
  refine forall_congr' fun i => ⟨fun ⟨h₁, h₂⟩ => ?_, fun h => ?_⟩
  · have h₁' : n i ≤ w i := by exact_mod_cast h₁
    have h₂' : w i ≤ n i + 1 := by exact_mod_cast h₂
    omega
  · rcases h with h | h <;> rw [h] <;> push_cast <;> constructor <;> linarith

/-- A corner of a cube lies in its 1-skeleton. -/
theorem toLp_intCast_mem_cubeSkeleton {n w : ι → ℤ} (hw : ∀ i, w i = n i ∨ w i = n i + 1) :
    WithLp.toLp 2 (fun i => (w i : ℝ)) ∈ cubeSkeleton n :=
  ⟨toLp_intCast_mem_unitCube_iff.2 hw, fun i _ _ => Or.inl ⟨w i, rfl⟩⟩

/-- Lattice points with the same coordinates are equal. -/
theorem eq_of_toLp_intCast_eq {v w : ι → ℤ}
    (h : WithLp.toLp 2 (fun i => (v i : ℝ)) = WithLp.toLp 2 (fun i => (w i : ℝ))) : v = w :=
  funext fun i => by
    have h' : (v i : ℝ) = w i := congrArg (fun x : EuclideanSpace ℝ ι => x i) h
    exact_mod_cast h'

/-- No integer lies strictly between two consecutive integers. -/
theorem not_intCast_mem_Ioo (k m : ℤ) (h₁ : (k : ℝ) < m) (h₂ : (m : ℝ) < k + 1) : False := by
  have h₁' : k < m := by exact_mod_cast h₁
  have h₂' : m < k + 1 := by exact_mod_cast h₂
  omega

/-- A point of the 1-skeleton of `ℤ^ι` that is not a lattice point lies strictly inside the edge
from `s` to `s + e_μ`, `s = ⌊x⌋`. -/
theorem exists_open_edge_of_not_lattice {x : EuclideanSpace ℝ ι}
    (hx : ∀ i j, i ≠ j → (∃ k : ℤ, x i = k) ∨ ∃ k : ℤ, x j = k)
    (hnl : ¬ ∀ i, ∃ k : ℤ, x i = k) :
    ∃ (s : ι → ℤ) (μ : ι),
      (∀ i, i ≠ μ → x i = (s i : ℝ)) ∧ (s μ : ℝ) < x μ ∧ x μ < (s μ : ℝ) + 1 := by
  obtain ⟨μ, hμ⟩ := not_forall.1 hnl
  refine ⟨fun i => ⌊x i⌋, μ, fun i hi => ?_, ?_, Int.lt_floor_add_one _⟩
  · rcases hx i μ hi with ⟨k, hk⟩ | h
    · simp only [hk, Int.floor_intCast]
    · exact absurd h hμ
  · exact lt_of_le_of_ne (Int.floor_le _) fun h => hμ ⟨_, h.symm⟩

/-- A point strictly inside the edge from `s` to `s + e_μ` lies on no other edge. -/
theorem eq_of_mem_open_edge {x : EuclideanSpace ℝ ι} {s s' : ι → ℤ} {μ μ' : ι}
    (h₁ : ∀ i, i ≠ μ → x i = (s i : ℝ)) (h₂ : (s μ : ℝ) < x μ) (h₃ : x μ < (s μ : ℝ) + 1)
    (h₁' : ∀ i, i ≠ μ' → x i = (s' i : ℝ)) (h₂' : (s' μ' : ℝ) ≤ x μ')
    (h₃' : x μ' ≤ (s' μ' : ℝ) + 1) :
    μ' = μ ∧ s' = s := by
  have hμ : μ' = μ := by
    by_contra h
    have := h₁' μ (Ne.symm h)
    rw [this] at h₂ h₃
    exact not_intCast_mem_Ioo (s μ) (s' μ) h₂ h₃
  subst μ'
  refine ⟨rfl, funext fun i => ?_⟩
  by_cases hi : i = μ
  · subst i
    have a₁ : (s' μ : ℝ) < (s μ : ℝ) + 1 := by linarith
    have a₂ : (s μ : ℝ) < (s' μ : ℝ) + 1 := by linarith
    have b₁ : s' μ < s μ + 1 := by exact_mod_cast a₁
    have b₂ : s μ < s' μ + 1 := by exact_mod_cast a₂
    omega
  · have c : (s' i : ℝ) = s i := (h₁' i hi).symm.trans (h₁ i hi)
    exact_mod_cast c

/-- A cube containing a point strictly inside the edge from `s` to `s + e_μ` has that edge as an
edge: `s` is a corner of it and `s_μ` its coordinate `μ`. -/
theorem corner_of_mem_open_edge_of_mem_unitCube {x : EuclideanSpace ℝ ι} {s n : ι → ℤ} {μ : ι}
    (h₁ : ∀ i, i ≠ μ → x i = (s i : ℝ)) (h₂ : (s μ : ℝ) < x μ) (h₃ : x μ < (s μ : ℝ) + 1)
    (hx : x ∈ unitCube n) : (∀ i, s i = n i ∨ s i = n i + 1) ∧ s μ = n μ := by
  have hμ : s μ = n μ := by
    obtain ⟨a₁, a₂⟩ := hx μ
    have c₁ : (s μ : ℝ) < (n μ : ℝ) + 1 := h₂.trans_le a₂
    have c₂ : (n μ : ℝ) < (s μ : ℝ) + 1 := a₁.trans_lt h₃
    have b₁ : s μ < n μ + 1 := by exact_mod_cast c₁
    have b₂ : n μ < s μ + 1 := by exact_mod_cast c₂
    omega
  refine ⟨fun i => ?_, hμ⟩
  by_cases hi : i = μ
  · subst i
    exact Or.inl hμ
  · obtain ⟨a₁, a₂⟩ := hx i
    have c₁ : (n i : ℝ) ≤ s i := (h₁ i hi) ▸ a₁
    have c₂ : (s i : ℝ) ≤ (n i : ℝ) + 1 := (h₁ i hi) ▸ a₂
    have b₁ : n i ≤ s i := by exact_mod_cast c₁
    have b₂ : s i ≤ n i + 1 := by exact_mod_cast c₂
    omega

/-- The points of a line through a lattice point in the direction `μ` are determined by their
coordinate `μ`. -/
theorem eq_toLp_intCast_of_line {y : EuclideanSpace ℝ ι} {w : ι → ℤ} {μ : ι}
    (h₁ : ∀ i, i ≠ μ → y i = (w i : ℝ)) (h₂ : y μ = (w μ : ℝ)) :
    y = WithLp.toLp 2 (fun i => (w i : ℝ)) := by
  ext i
  by_cases hi : i = μ
  · subst i
    simpa using h₂
  · simpa using h₁ i hi

/-- A set of points of a line in the direction `μ` with coordinate `μ` in `[a, b]` is closed. -/
theorem isClosed_setOf_line (s : ι → ℤ) (μ : ι) (a b : ℝ) :
    IsClosed {y : EuclideanSpace ℝ ι | (∀ i, i ≠ μ → y i = (s i : ℝ)) ∧ a ≤ y μ ∧ y μ ≤ b} := by
  simp only [ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_le (by fun_prop) continuous_const))

/-- **A preconnected subset of the 1-skeleton between two missing points.** Let `Γ` be a
preconnected set whose points have at most one coordinate off the lattice, and let `a`, `b` lie
in `[s_μ, s_μ + 1]` such that `Γ` has no point of the line through `s` in the direction `μ` with
coordinate `μ` equal to `a` or to `b`. If `Γ` has a point of that line with coordinate `μ` in
`(a, b)`, then all of `Γ` lies on that line with coordinate `μ` in `(a, b)`: the points of the
1-skeleton near the open segment are on it, so the segment cuts `Γ` into closed pieces. -/
theorem forall_mem_of_isPreconnected_of_not_mem [Finite ι] {Γ : Set (EuclideanSpace ℝ ι)}
    (hΓ : IsPreconnected Γ)
    (hsk : ∀ y ∈ Γ, ∀ i j, i ≠ j → (∃ k : ℤ, y i = k) ∨ ∃ k : ℤ, y j = k)
    {s : ι → ℤ} {μ : ι} {a b : ℝ} (ha : (s μ : ℝ) ≤ a) (hb : b ≤ (s μ : ℝ) + 1)
    (hna : ∀ y ∈ Γ, (∀ i, i ≠ μ → y i = (s i : ℝ)) → y μ ≠ a)
    (hnb : ∀ y ∈ Γ, (∀ i, i ≠ μ → y i = (s i : ℝ)) → y μ ≠ b)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ Γ) (hxl : ∀ i, i ≠ μ → x i = (s i : ℝ)) (hax : a < x μ)
    (hxb : x μ < b) :
    ∀ y ∈ Γ, (∀ i, i ≠ μ → y i = (s i : ℝ)) ∧ a < y μ ∧ y μ < b := by
  have hO : IsOpen
      {y : EuclideanSpace ℝ ι | (∀ i, i ≠ μ → |y i - (s i : ℝ)| < 1) ∧ a < y μ ∧ y μ < b} := by
    simp only [ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (by fun_prop) continuous_const).inter
        ((isOpen_lt continuous_const (by fun_prop)).inter
          (isOpen_lt (by fun_prop) continuous_const))
  have hcov : Γ ⊆ {y : EuclideanSpace ℝ ι | (∀ i, i ≠ μ → y i = (s i : ℝ)) ∧ a ≤ y μ ∧ y μ ≤ b} ∪
      {y : EuclideanSpace ℝ ι | (∀ i, i ≠ μ → |y i - (s i : ℝ)| < 1) ∧ a < y μ ∧ y μ < b}ᶜ := by
    intro y hy
    by_cases hyO : (∀ i, i ≠ μ → |y i - (s i : ℝ)| < 1) ∧ a < y μ ∧ y μ < b
    · left
      obtain ⟨h₁, h₂, h₃⟩ := hyO
      have hyμ : ¬ ∃ k : ℤ, y μ = k := by
        rintro ⟨k, hk⟩
        rw [hk] at h₂ h₃
        exact not_intCast_mem_Ioo (s μ) k (ha.trans_lt h₂) (h₃.trans_le hb)
      refine ⟨fun i hi => ?_, h₂.le, h₃.le⟩
      rcases hsk y hy i μ hi with ⟨k, hk⟩ | h
      · have h1 := h₁ i hi
        rw [hk] at h1 ⊢
        have h2 : |k - s i| < 1 := by
          have : |((k - s i : ℤ) : ℝ)| < 1 := by push_cast; exact h1
          exact_mod_cast this
        rw [abs_lt] at h2
        have : k = s i := by omega
        rw [this]
      · exact absurd h hyμ
    · exact Or.inr hyO
  have hdisj : Γ ∩
      ({y : EuclideanSpace ℝ ι | (∀ i, i ≠ μ → y i = (s i : ℝ)) ∧ a ≤ y μ ∧ y μ ≤ b} ∩
        {y : EuclideanSpace ℝ ι | (∀ i, i ≠ μ → |y i - (s i : ℝ)| < 1) ∧ a < y μ ∧ y μ < b}ᶜ) =
        ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
    obtain ⟨hyΓ, ⟨h₁, h₂, h₃⟩, hyO⟩ := hy
    refine hyO ⟨fun i hi => ?_, lt_of_le_of_ne h₂ fun e => hna y hyΓ h₁ e.symm,
      lt_of_le_of_ne h₃ (hnb y hyΓ h₁)⟩
    rw [h₁ i hi, sub_self, abs_zero]
    exact one_pos
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hΓ _ _ (isClosed_setOf_line s μ a b)
    hO.isClosed_compl hcov hdisj with h | h
  · intro y hy
    obtain ⟨h₁, h₂, h₃⟩ := h hy
    exact ⟨h₁, lt_of_le_of_ne h₂ fun e => hna y hy h₁ e.symm, lt_of_le_of_ne h₃ (hnb y hy h₁)⟩
  · refine absurd ?_ (h hx)
    refine ⟨fun i hi => ?_, hax, hxb⟩
    rw [hxl i hi, sub_self, abs_zero]
    exact one_pos

/-- **A side reaches `Γ`.** If a preconnected subset `Γ` of the 1-skeleton contains a lattice
point and a point `x` of the line through `s` in the direction `μ` with `a < x_μ < b`
(`s_μ ≤ a`, `b ≤ s_μ + 1`), then `Γ` has a point of that line with coordinate `μ` equal to `a` or
to `b`. -/
theorem exists_mem_line_of_isPreconnected [Finite ι] {Γ : Set (EuclideanSpace ℝ ι)}
    (hΓ : IsPreconnected Γ)
    (hsk : ∀ y ∈ Γ, ∀ i j, i ≠ j → (∃ k : ℤ, y i = k) ∨ ∃ k : ℤ, y j = k)
    {w : ι → ℤ} (hw : WithLp.toLp 2 (fun i => (w i : ℝ)) ∈ Γ)
    {s : ι → ℤ} {μ : ι} {a b : ℝ} (ha : (s μ : ℝ) ≤ a) (hb : b ≤ (s μ : ℝ) + 1)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ Γ) (hxl : ∀ i, i ≠ μ → x i = (s i : ℝ)) (hax : a < x μ)
    (hxb : x μ < b) :
    (∃ y ∈ Γ, (∀ i, i ≠ μ → y i = (s i : ℝ)) ∧ y μ = a) ∨
      ∃ y ∈ Γ, (∀ i, i ≠ μ → y i = (s i : ℝ)) ∧ y μ = b := by
  by_contra h
  have h₁ : ∀ y ∈ Γ, (∀ i, i ≠ μ → y i = (s i : ℝ)) → y μ ≠ a :=
    fun y hy hl e => h (Or.inl ⟨y, hy, hl, e⟩)
  have h₂ : ∀ y ∈ Γ, (∀ i, i ≠ μ → y i = (s i : ℝ)) → y μ ≠ b :=
    fun y hy hl e => h (Or.inr ⟨y, hy, hl, e⟩)
  obtain ⟨-, h₃, h₄⟩ :=
    forall_mem_of_isPreconnected_of_not_mem hΓ hsk ha hb h₁ h₂ hx hxl hax hxb _ hw
  exact not_intCast_mem_Ioo (s μ) (w μ) (ha.trans_lt h₃) (h₄.trans_le hb)

variable [DecidableEq ι]

/-- The far endpoint of the lattice edge from `s` in the direction `μ` is `s` plus the unit
vector. -/
theorem toLp_intCast_add_single (s : ι → ℤ) (μ : ι) :
    WithLp.toLp 2 (fun i => ((s + Pi.single μ 1 : ι → ℤ) i : ℝ)) =
      WithLp.toLp 2 (fun i => (s i : ℝ)) + WithLp.toLp 2 (Pi.single μ (1 : ℝ)) := by
  ext i
  by_cases hi : i = μ
  · subst i
    simp
  · simp [hi]

/-- A lattice edge has length `1`. -/
theorem edist_toLp_intCast_add_single [Fintype ι] (s : ι → ℤ) (μ : ι) :
    edist (WithLp.toLp 2 (fun i => (s i : ℝ)))
      (WithLp.toLp 2 (fun i => ((s + Pi.single μ 1 : ι → ℤ) i : ℝ))) = 1 := by
  rw [toLp_intCast_add_single, edist_dist, dist_self_add_right, PiLp.toLp_single,
    PiLp.norm_single, norm_one, ENNReal.ofReal_one]

/-- **The points of a lattice edge**: those of the edge from `s` to `s + e_μ` have the
coordinates of `s` off `μ` and the coordinate `μ` in `[s_μ, s_μ + 1]`. -/
theorem mem_segment_toLp_intCast_iff {s : ι → ℤ} {μ : ι} {x : EuclideanSpace ℝ ι} :
    x ∈ segment ℝ (WithLp.toLp 2 (fun i => (s i : ℝ)))
        (WithLp.toLp 2 (fun i => ((s + Pi.single μ 1 : ι → ℤ) i : ℝ))) ↔
      (∀ i, i ≠ μ → x i = (s i : ℝ)) ∧ (s μ : ℝ) ≤ x μ ∧ x μ ≤ (s μ : ℝ) + 1 := by
  rw [toLp_intCast_add_single, segment_eq_image']
  simp only [add_sub_cancel_left, mem_image, mem_Icc]
  constructor
  · rintro ⟨θ, ⟨h₀, h₁⟩, rfl⟩
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    · simp [hi]
    · simpa using h₀
    · simpa using h₁
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨x μ - s μ, ⟨by linarith, by linarith⟩, ?_⟩
    ext i
    by_cases hi : i = μ
    · subst i
      simp
    · simp [hi, h₁ i hi]

/-- An edge of a cube lies in its 1-skeleton. -/
theorem segment_subset_cubeSkeleton {n s : ι → ℤ} {μ : ι}
    (hs : ∀ i, s i = n i ∨ s i = n i + 1) (hsμ : s μ = n μ) :
    segment ℝ (WithLp.toLp 2 (fun i => (s i : ℝ)))
      (WithLp.toLp 2 (fun i => ((s + Pi.single μ 1 : ι → ℤ) i : ℝ))) ⊆ cubeSkeleton n := by
  intro x hx
  obtain ⟨h₁, h₂, h₃⟩ := mem_segment_toLp_intCast_iff.1 hx
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · by_cases hi : i = μ
    · subst i
      rw [hsμ] at h₂ h₃
      exact ⟨h₂, h₃⟩
    · rw [h₁ i hi]
      rcases hs i with h | h <;> rw [h] <;> push_cast <;> constructor <;> linarith
  · by_cases hi : i = μ
    · subst i
      exact Or.inr ⟨s j, h₁ j (Ne.symm hij)⟩
    · exact Or.inl ⟨s i, h₁ i hi⟩

/-- A lattice point of the edge from `s` to `s + e_μ` is one of its endpoints. -/
theorem eq_or_eq_add_single_of_mem_edge {w s : ι → ℤ} {μ : ι}
    (h₁ : ∀ i, i ≠ μ → (w i : ℝ) = s i) (h₂ : (s μ : ℝ) ≤ w μ) (h₃ : (w μ : ℝ) ≤ (s μ : ℝ) + 1) :
    w = s ∨ w = s + Pi.single μ 1 := by
  have b₂ : s μ ≤ w μ := by exact_mod_cast h₂
  have b₃ : w μ ≤ s μ + 1 := by exact_mod_cast h₃
  have hoff : ∀ i, i ≠ μ → w i = s i := fun i hi => by exact_mod_cast h₁ i hi
  rcases (by omega : w μ = s μ ∨ w μ = s μ + 1) with h | h
  · refine Or.inl (funext fun i => ?_)
    by_cases hi : i = μ
    · subst i
      exact h
    · exact hoff i hi
  · refine Or.inr (funext fun i => ?_)
    by_cases hi : i = μ
    · subst i
      simp [h]
    · simp [hoff i hi, hi]

/-- The lattice point `s + e_μ` is the point of the line through `s` in the direction `μ` with
coordinate `μ` equal to `s_μ + 1`. -/
theorem eq_toLp_intCast_add_single_of_line {y : EuclideanSpace ℝ ι} {s : ι → ℤ} {μ : ι}
    (h₁ : ∀ i, i ≠ μ → y i = (s i : ℝ)) (h₂ : y μ = (s μ : ℝ) + 1) :
    y = WithLp.toLp 2 (fun i => ((s + Pi.single μ 1 : ι → ℤ) i : ℝ)) :=
  eq_toLp_intCast_of_line (μ := μ) (fun i hi => by simp [h₁ i hi, hi])
    (by simp [h₂])

/-! ### Connected subsets of the 1-skeleton -/

/-- **Connected subsets of the 1-skeleton are joined through the edges they contain.** Let `Γ`
be a preconnected set whose points have at most one coordinate off the lattice, and split its
lattice points into disjoint sets `A` and `B` such that every edge of `ℤ^ι` contained in `Γ` has
both endpoints in `A` or none. Then `A` or `B` is empty. On an edge not contained in `Γ` pick a
missing point; the pieces of the edges between the lattice points of `A` (resp. `B`) and the
missing points are closed and cover `Γ` (`exists_mem_line_of_isPreconnected`), and the two
unions meet `Γ` only in common lattice points. -/
theorem eq_empty_or_eq_empty_of_isPreconnected [Finite ι] {Γ : Set (EuclideanSpace ℝ ι)}
    (hΓ : IsPreconnected Γ)
    (hsk : ∀ y ∈ Γ, ∀ i j, i ≠ j → (∃ k : ℤ, y i = k) ∨ ∃ k : ℤ, y j = k)
    {A B : Finset (ι → ℤ)} (hAB : Disjoint A B)
    (hA : ∀ w ∈ A, WithLp.toLp 2 (fun i => (w i : ℝ)) ∈ Γ)
    (hB : ∀ w ∈ B, WithLp.toLp 2 (fun i => (w i : ℝ)) ∈ Γ)
    (hV : ∀ w : ι → ℤ, WithLp.toLp 2 (fun i => (w i : ℝ)) ∈ Γ → w ∈ A ∨ w ∈ B)
    (hF : ∀ (s : ι → ℤ) (μ : ι), segment ℝ (WithLp.toLp 2 (fun i => (s i : ℝ)))
      (WithLp.toLp 2 (fun i => ((s + Pi.single μ 1 : ι → ℤ) i : ℝ))) ⊆ Γ →
        (s ∈ A ↔ s + Pi.single μ 1 ∈ A)) :
    A = ∅ ∨ B = ∅ := by
  classical
  by_contra hne
  obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.2 (not_or.1 hne).1
  obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.2 (not_or.1 hne).2
  have hdis : ∀ w, w ∈ A → w ∈ B → False := fun w h₁ h₂ => Finset.disjoint_left.1 hAB h₁ h₂
  have hFB : ∀ (s : ι → ℤ) (μ : ι), segment ℝ (WithLp.toLp 2 (fun i => (s i : ℝ)))
      (WithLp.toLp 2 (fun i => ((s + Pi.single μ 1 : ι → ℤ) i : ℝ))) ⊆ Γ →
        (s ∈ B ↔ s + Pi.single μ 1 ∈ B) := by
    intro s μ h
    have h₁ := h (left_mem_segment ℝ _ _)
    have h₂ := h (right_mem_segment ℝ _ _)
    exact ⟨fun hs => (hV _ h₂).resolve_left fun h' => hdis s ((hF s μ h).2 h') hs,
      fun hs => (hV _ h₁).resolve_left fun h' => hdis _ ((hF s μ h).1 h') hs⟩
  -- a missing value on every edge not contained in `Γ`
  have hgap : ∀ (s : ι → ℤ) (μ : ι), ∃ r : ℝ × ℝ,
      (segment ℝ (WithLp.toLp 2 (fun i => (s i : ℝ)))
        (WithLp.toLp 2 (fun i => ((s + Pi.single μ 1 : ι → ℤ) i : ℝ))) ⊆ Γ ∧
        r = ((s μ : ℝ) + 1, (s μ : ℝ))) ∨
      (r.1 = r.2 ∧ (s μ : ℝ) ≤ r.1 ∧ r.1 ≤ (s μ : ℝ) + 1 ∧
        ∀ y ∈ Γ, (∀ i, i ≠ μ → y i = (s i : ℝ)) → y μ ≠ r.1) := by
    intro s μ
    by_cases h : segment ℝ (WithLp.toLp 2 (fun i => (s i : ℝ)))
        (WithLp.toLp 2 (fun i => ((s + Pi.single μ 1 : ι → ℤ) i : ℝ))) ⊆ Γ
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · obtain ⟨z, hz, hzΓ⟩ := not_subset.1 h
      obtain ⟨h₁, h₂, h₃⟩ := mem_segment_toLp_intCast_iff.1 hz
      refine ⟨(z μ, z μ), Or.inr ⟨rfl, h₂, h₃, fun y hy hl e => hzΓ ?_⟩⟩
      have hyz : y = z := by
        ext i
        by_cases hi : i = μ
        · subst i
          exact e
        · rw [hl i hi, h₁ i hi]
      exact hyz ▸ hy
  choose ρ hρ using hgap
  have hρ₁ : ∀ s μ, (ρ s μ).1 ≤ (s μ : ℝ) + 1 := fun s μ => by
    rcases hρ s μ with ⟨-, h⟩ | ⟨-, -, h, -⟩
    · simp [h]
    · exact h
  have hρ₂ : ∀ s μ, (s μ : ℝ) ≤ (ρ s μ).2 := fun s μ => by
    rcases hρ s μ with ⟨-, h⟩ | ⟨h₁, h, -, -⟩
    · simp [h]
    · exact h₁ ▸ h
  -- the closed sets attached to a set of lattice points
  obtain ⟨P, hP⟩ : ∃ P : Finset (ι → ℤ) → Set (EuclideanSpace ℝ ι), ∀ C, P C =
      (⋃ w ∈ C, {WithLp.toLp 2 (fun i => (w i : ℝ))}) ∪
      ((⋃ w ∈ C, ⋃ μ, {y : EuclideanSpace ℝ ι | (∀ i, i ≠ μ → y i = (w i : ℝ)) ∧
          (w μ : ℝ) ≤ y μ ∧ y μ ≤ (ρ w μ).1}) ∪
        ⋃ w ∈ C, ⋃ μ, {y : EuclideanSpace ℝ ι | (∀ i, i ≠ μ → y i = (w i : ℝ)) ∧
          (ρ (w - Pi.single μ 1) μ).2 ≤ y μ ∧ y μ ≤ (w μ : ℝ)}) := ⟨_, fun _ => rfl⟩
  have hPc : ∀ C, IsClosed (P C) := fun C => by
    rw [hP]
    exact (isClosed_biUnion_finset fun w _ => isClosed_singleton).union
      ((isClosed_biUnion_finset fun w _ => isClosed_iUnion_of_finite fun μ =>
        isClosed_setOf_line w μ _ _).union
      (isClosed_biUnion_finset fun w _ => isClosed_iUnion_of_finite fun μ =>
        isClosed_setOf_line w μ _ _))
  -- the lattice points of `Γ` in the closed set of `C` lie in `C`
  have hL : ∀ C : Finset (ι → ℤ), (∀ (s : ι → ℤ) (μ : ι),
      segment ℝ (WithLp.toLp 2 (fun i => (s i : ℝ)))
        (WithLp.toLp 2 (fun i => ((s + Pi.single μ 1 : ι → ℤ) i : ℝ))) ⊆ Γ →
          (s ∈ C ↔ s + Pi.single μ 1 ∈ C)) → ∀ w' : ι → ℤ,
      WithLp.toLp 2 (fun i => (w' i : ℝ)) ∈ Γ → WithLp.toLp 2 (fun i => (w' i : ℝ)) ∈ P C →
        w' ∈ C := by
    intro C hC w' hΓw hPw
    rw [hP] at hPw
    simp only [mem_union, mem_iUnion, mem_singleton_iff, exists_prop, mem_ofPred_eq] at hPw
    rcases hPw with ⟨w, hw, e⟩ | ⟨w, hw, μ, h₁, h₂, h₃⟩ | ⟨w, hw, μ, h₁, h₂, h₃⟩
    · exact (eq_of_toLp_intCast_eq e) ▸ hw
    · rcases eq_or_eq_add_single_of_mem_edge h₁ h₂ (h₃.trans (hρ₁ w μ)) with rfl | rfl
      · exact hw
      · rcases hρ w μ with ⟨hfull, -⟩ | ⟨-, -, hle, hgap⟩
        · exact (hC w μ hfull).1 hw
        · refine absurd (le_antisymm h₃ (hle.trans_eq ?_)) (hgap _ hΓw fun i hi => ?_)
          · simp
          · simp [hi]
    · have hs₁ : ∀ i, i ≠ μ → (w' i : ℝ) = ((w - Pi.single μ 1 : ι → ℤ) i : ℝ) :=
        fun i hi => by
          rw [show (w' i : ℝ) = w i from h₁ i hi]
          simp [hi]
      have hs₂ : (((w - Pi.single μ 1 : ι → ℤ) μ : ℤ) : ℝ) ≤ w' μ := (hρ₂ _ μ).trans h₂
      have hs₃ : (w' μ : ℝ) ≤ ((w - Pi.single μ 1 : ι → ℤ) μ : ℝ) + 1 :=
        h₃.trans_eq (by simp)
      rcases eq_or_eq_add_single_of_mem_edge hs₁ hs₂ hs₃ with rfl | h
      · rcases hρ (w - Pi.single μ 1) μ with ⟨hfull, -⟩ | ⟨hρe, hge, -, hgap⟩
        · exact (hC _ μ hfull).2 (by simpa using hw)
        · refine absurd (le_antisymm ?_ (hρe.trans_le h₂)) (hgap _ hΓw fun i hi => rfl)
          exact hge
      · rw [h, sub_add_cancel]
        exact hw
  -- a point off the lattice in the closed set of `C` lies inside an edge with an endpoint in `C`
  have hN : ∀ C : Finset (ι → ℤ), ∀ y ∈ P C, (¬ ∀ i, ∃ k : ℤ, y i = k) →
      ∃ (s : ι → ℤ) (μ : ι), (∀ i, i ≠ μ → y i = (s i : ℝ)) ∧ (s μ : ℝ) < y μ ∧
        y μ < (s μ : ℝ) + 1 ∧ ((s ∈ C ∧ y μ ≤ (ρ s μ).1) ∨
          (s + Pi.single μ 1 ∈ C ∧ (ρ s μ).2 ≤ y μ)) := by
    intro C y hy hnl
    rw [hP] at hy
    simp only [mem_union, mem_iUnion, mem_singleton_iff, exists_prop, mem_ofPred_eq] at hy
    have hμ : ∀ (s : ι → ℤ) (μ : ι), (∀ i, i ≠ μ → y i = (s i : ℝ)) → ¬ ∃ k : ℤ, y μ = k :=
      fun s μ hl ⟨k, hk⟩ => hnl fun i => by
        by_cases hi : i = μ
        · subst i
          exact ⟨k, hk⟩
        · exact ⟨s i, hl i hi⟩
    rcases hy with ⟨w, -, rfl⟩ | ⟨w, hw, μ, h₁, h₂, h₃⟩ | ⟨w, hw, μ, h₁, h₂, h₃⟩
    · exact absurd (fun i => ⟨w i, rfl⟩) hnl
    · refine ⟨w, μ, h₁, lt_of_le_of_ne h₂ fun e => hμ w μ h₁ ⟨_, e.symm⟩,
        lt_of_le_of_ne (h₃.trans (hρ₁ w μ)) fun e => hμ w μ h₁ ⟨w μ + 1, by push_cast; exact e⟩,
        Or.inl ⟨hw, h₃⟩⟩
    · have hl : ∀ i, i ≠ μ → y i = ((w - Pi.single μ 1 : ι → ℤ) i : ℝ) := fun i hi => by
        rw [h₁ i hi]
        simp [hi]
      refine ⟨w - Pi.single μ 1, μ, hl, lt_of_le_of_ne ((hρ₂ _ μ).trans h₂)
        fun e => hμ _ μ hl ⟨_, e.symm⟩, lt_of_le_of_ne (h₃.trans_eq (by simp))
        fun e => hμ _ μ hl ⟨w μ, by rw [e]; simp⟩, Or.inr ⟨by simpa using hw, h₂⟩⟩
  have hw₀ := hA a₀ ha₀
  have hcov : Γ ⊆ P A ∪ P B := by
    intro y hy
    by_cases hlat : ∀ i, ∃ k : ℤ, y i = k
    · choose k hk using hlat
      have hyk : y = WithLp.toLp 2 (fun i => (k i : ℝ)) := by
        ext i
        simpa using hk i
      rw [hyk] at hy ⊢
      rcases hV k hy with h | h
      · exact Or.inl (by rw [hP]; exact Or.inl (mem_iUnion₂.2 ⟨k, h, rfl⟩))
      · exact Or.inr (by rw [hP]; exact Or.inl (mem_iUnion₂.2 ⟨k, h, rfl⟩))
    · obtain ⟨s, μ, h₁, h₂, h₃⟩ := exists_open_edge_of_not_lattice (hsk y hy) hlat
      -- `y` lies in the lower piece of `s` or the upper piece of `s + e_μ`
      have hlo : ∀ C, s ∈ C → y μ ≤ (ρ s μ).1 → y ∈ P C := fun C hs hle => by
        rw [hP]
        exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨s, hs, mem_iUnion.2 ⟨μ, h₁, h₂.le, hle⟩⟩))
      have hhi : ∀ C, s + Pi.single μ 1 ∈ C → (ρ s μ).2 ≤ y μ → y ∈ P C := fun C hs hle => by
        rw [hP]
        refine Or.inr (Or.inr (mem_iUnion₂.2 ⟨s + Pi.single μ 1, hs, mem_iUnion.2 ⟨μ,
          fun i hi => ?_, ?_, ?_⟩⟩))
        · rw [h₁ i hi]
          simp [hi]
        · rwa [add_sub_cancel_right]
        · exact h₃.le.trans_eq (by simp)
      rcases hρ s μ with ⟨hfull, hρe⟩ | ⟨hρe, hr₁, hr₂, hgap⟩
      · have hle : y μ ≤ (ρ s μ).1 := by simpa [hρe] using h₃.le
        rcases hV s (hfull (left_mem_segment ℝ _ _)) with h | h
        · exact Or.inl (hlo A h hle)
        · exact Or.inr (hlo B h hle)
      · rcases lt_or_gt_of_ne (hgap y hy h₁) with hlt | hgt
        · rcases exists_mem_line_of_isPreconnected hΓ hsk hw₀ le_rfl hr₂ hy h₁ h₂ hlt with
            ⟨z, hz, hzl, hzμ⟩ | ⟨z, hz, hzl, hzμ⟩
          · rw [eq_toLp_intCast_of_line hzl hzμ] at hz
            rcases hV s hz with h | h
            · exact Or.inl (hlo A h hlt.le)
            · exact Or.inr (hlo B h hlt.le)
          · exact absurd hzμ (hgap z hz hzl)
        · rw [hρe] at hgt hr₁
          rcases exists_mem_line_of_isPreconnected hΓ hsk hw₀ hr₁ le_rfl hy h₁ hgt h₃ with
            ⟨z, hz, hzl, hzμ⟩ | ⟨z, hz, hzl, hzμ⟩
          · exact absurd (hzμ.trans hρe.symm) (hgap z hz hzl)
          · rw [eq_toLp_intCast_add_single_of_line hzl hzμ] at hz
            rcases hV _ hz with h | h
            · exact Or.inl (hhi A h hgt.le)
            · exact Or.inr (hhi B h hgt.le)
  have hdisj : Γ ∩ (P A ∩ P B) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
    obtain ⟨hy, hyA, hyB⟩ := hy
    by_cases hlat : ∀ i, ∃ k : ℤ, y i = k
    · choose k hk using hlat
      have hyk : y = WithLp.toLp 2 (fun i => (k i : ℝ)) := by
        ext i
        simpa using hk i
      rw [hyk] at hy hyA hyB
      exact hdis k (hL A hF k hy hyA) (hL B hFB k hy hyB)
    · obtain ⟨s, μ, h₁, h₂, h₃, hs⟩ := hN A y hyA hlat
      obtain ⟨s', μ', h₁', h₂', h₃', hs'⟩ := hN B y hyB hlat
      obtain ⟨hμ, hs''⟩ := eq_of_mem_open_edge h₁ h₂ h₃ h₁' h₂'.le h₃'.le
      subst μ'
      subst s'
      rcases hs with ⟨hsA, hlo⟩ | ⟨hsA, hhi⟩ <;> rcases hs' with ⟨hsB, hlo'⟩ | ⟨hsB, hhi'⟩
      · exact hdis _ hsA hsB
      · rcases hρ s μ with ⟨hfull, -⟩ | ⟨hρe, -, -, hgap⟩
        · exact hdis _ ((hF s μ hfull).1 hsA) hsB
        · exact hgap y hy h₁ (le_antisymm hlo (hρe.trans_le hhi'))
      · rcases hρ s μ with ⟨hfull, -⟩ | ⟨hρe, -, -, hgap⟩
        · exact hdis _ ((hF s μ hfull).2 hsA) hsB
        · exact hgap y hy h₁ (le_antisymm hlo' (hρe.trans_le hhi))
      · exact hdis _ hsA hsB
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hΓ _ _ (hPc A) (hPc B) hcov hdisj with
    h | h
  · have hb := hB b₀ hb₀
    exact hdis b₀ (hL A hF b₀ hb (h hb)) hb₀
  · exact hdis a₀ ha₀ (hL B hFB a₀ hw₀ (h hw₀))

/-- **Counting edges by length**: a set containing `#F` distinct lattice edges has
one-dimensional Hausdorff measure at least `#F`; distinct edges meet in at most an endpoint. -/
theorem card_le_hausdorffMeasure_of_edges_subset [Fintype ι] {Γ : Set (EuclideanSpace ℝ ι)}
    {F : Finset ((ι → ℤ) × ι)}
    (hF : ∀ f ∈ F, segment ℝ (WithLp.toLp 2 (fun i => (f.1 i : ℝ)))
      (WithLp.toLp 2 (fun i => ((f.1 + Pi.single f.2 1 : ι → ℤ) i : ℝ))) ⊆ Γ) :
    (F.card : ℝ≥0∞) ≤ μH[1] Γ := by
  have : NullSingletonClass (μH[1] : Measure (EuclideanSpace ℝ ι)) :=
    Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ ι) one_pos
  have hd : (F : Set ((ι → ℤ) × ι)).Pairwise (Function.onFun (AEDisjoint μH[1]) fun f =>
      segment ℝ (WithLp.toLp 2 (fun i => (f.1 i : ℝ)))
        (WithLp.toLp 2 (fun i => ((f.1 + Pi.single f.2 1 : ι → ℤ) i : ℝ)))) := by
    intro f _ f' _ hne
    refine measure_mono_null (t := {WithLp.toLp 2 (fun i => (f.1 i : ℝ)),
      WithLp.toLp 2 (fun i => ((f.1 + Pi.single f.2 1 : ι → ℤ) i : ℝ))}) ?_
      ((Set.toFinite _).measure_zero _)
    rintro x ⟨hx, hx'⟩
    obtain ⟨h₁, h₂, h₃⟩ := mem_segment_toLp_intCast_iff.1 hx
    obtain ⟨h₁', h₂', h₃'⟩ := mem_segment_toLp_intCast_iff.1 hx'
    by_cases hk : ∃ k : ℤ, x f.2 = k
    · obtain ⟨k, hk⟩ := hk
      rw [hk] at h₂ h₃
      have c₂ : (f.1 f.2 : ℝ) ≤ k := h₂
      have c₃ : (k : ℝ) ≤ (f.1 f.2 : ℝ) + 1 := h₃
      have b₂ : f.1 f.2 ≤ k := by exact_mod_cast c₂
      have b₃ : k ≤ f.1 f.2 + 1 := by exact_mod_cast c₃
      rcases (by omega : k = f.1 f.2 ∨ k = f.1 f.2 + 1) with e | e
      · exact Or.inl (eq_toLp_intCast_of_line h₁ (by rw [hk, e]))
      · exact Or.inr (eq_toLp_intCast_add_single_of_line h₁ (by rw [hk, e]; push_cast; rfl))
    · have hlt : (f.1 f.2 : ℝ) < x f.2 := lt_of_le_of_ne h₂ fun e => hk ⟨_, e.symm⟩
      have hgt : x f.2 < (f.1 f.2 : ℝ) + 1 :=
        lt_of_le_of_ne h₃ fun e => hk ⟨f.1 f.2 + 1, by push_cast; exact e⟩
      obtain ⟨e₁, e₂⟩ := eq_of_mem_open_edge h₁ hlt hgt h₁' h₂' h₃'
      exact absurd (Prod.ext e₂ e₁).symm hne
  calc (F.card : ℝ≥0∞) = ∑ f ∈ F, μH[1] (segment ℝ (WithLp.toLp 2 (fun i => (f.1 i : ℝ)))
        (WithLp.toLp 2 (fun i => ((f.1 + Pi.single f.2 1 : ι → ℤ) i : ℝ)))) := by
        have h1 : ∀ f ∈ F, μH[1] (segment ℝ (WithLp.toLp 2 (fun i => (f.1 i : ℝ)))
            (WithLp.toLp 2 (fun i => ((f.1 + Pi.single f.2 1 : ι → ℤ) i : ℝ)))) = 1 :=
          fun f _ => by rw [hausdorffMeasure_segment, edist_toLp_intCast_add_single]
        rw [Finset.sum_congr rfl h1]
        simp
    _ = μH[1] (⋃ f ∈ F, segment ℝ (WithLp.toLp 2 (fun i => (f.1 i : ℝ)))
        (WithLp.toLp 2 (fun i => ((f.1 + Pi.single f.2 1 : ι → ℤ) i : ℝ)))) :=
        (measure_biUnion_finset₀ hd fun f _ =>
          (isClosed_segment _ _).measurableSet.nullMeasurableSet).symm
    _ ≤ μH[1] Γ := measure_mono (iUnion₂_subset hF)

omit [DecidableEq ι] in
/-- Corners of a cube of `ℤ^ι` reduce to corners of its reduction mod `N`. -/
theorem intCast_corner {w n : ι → ℤ} (h : ∀ i, w i = n i ∨ w i = n i + 1) (i : ι) :
    (w i : ZMod N) = (n i : ZMod N) ∨ (w i : ZMod N) = (n i : ZMod N) + 1 := by
  rcases h i with e | e <;> rw [e] <;> simp

/-- **A connected set in the 1-skeletons of a lift is at least an edge network of the torus.**
Let `Z` be a nonempty finite set of cubes of `ℤ^ι` and `Γ` a preconnected set in their
1-skeletons meeting each of them. Then there are finite sets `S` of torus vertices and `E` of
torus edges as in `torusTreeLengthIn_cubeSkeleton_eq_iInf`, for the reduction of `Z`, with
`#E ≤ μH[1] Γ`: the lattice points of `Γ` and the edges `Γ` contains, reduced mod `N`
(`eq_empty_or_eq_empty_of_isPreconnected`, `card_le_hausdorffMeasure_of_edges_subset`); if `Γ`
has no lattice point, it lies inside one edge (`forall_mem_of_isPreconnected_of_not_mem`), and a
corner of that edge with no edge. -/
theorem exists_card_le_hausdorffMeasure_of_subset_cubeSkeleton [Fintype ι] {Z : Finset (ι → ℤ)}
    (hZ : Z.Nonempty) {Γ : Set (EuclideanSpace ℝ ι)} (hΓ : IsPreconnected Γ)
    (hΓZ : Γ ⊆ ⋃ n ∈ Z, cubeSkeleton n) (hmeet : ∀ n ∈ Z, (unitCube n ∩ Γ).Nonempty) :
    ∃ (S : Finset (ι → ZMod N)) (E : Finset ((ι → ZMod N) × ι)),
      (∀ e ∈ E, e.1 ∈ S ∧ e.1 + Pi.single e.2 1 ∈ S) ∧
      ((SimpleGraph.fromRel fun u w : ι → ZMod N =>
        ∃ e ∈ E, e.1 = u ∧ e.1 + Pi.single e.2 1 = w).induce (S : Set (ι → ZMod N))).Connected ∧
      (∀ e ∈ E, ∃ c ∈ Z.image (fun n i => (n i : ZMod N)),
        (∀ i, e.1 i = c i ∨ e.1 i = c i + 1) ∧ e.1 e.2 = c e.2) ∧
      (∀ c ∈ Z.image (fun n i => (n i : ZMod N)), ∃ v ∈ S, ∀ i, v i = c i ∨ v i = c i + 1) ∧
      (E.card : ℝ≥0∞) ≤ μH[1] Γ := by
  classical
  have hsk : ∀ y ∈ Γ, ∀ i j, i ≠ j → (∃ k : ℤ, y i = k) ∨ ∃ k : ℤ, y j = k := fun y hy => by
    obtain ⟨n, -, hn⟩ := mem_iUnion₂.1 (hΓZ hy)
    exact hn.2
  have hcube : ∀ y ∈ Γ, ∃ n ∈ Z, y ∈ unitCube n := fun y hy => by
    obtain ⟨n, hn, h⟩ := mem_iUnion₂.1 (hΓZ hy)
    exact ⟨n, hn, h.1⟩
  have hlatpt : ∀ y : EuclideanSpace ℝ ι, (∀ i, ∃ k : ℤ, y i = k) →
      ∃ k : ι → ℤ, y = WithLp.toLp 2 (fun i => (k i : ℝ)) := fun y hl => by
    choose k hk using hl
    exact ⟨k, by ext i; simpa using hk i⟩
  by_cases hlat : ∃ w : ι → ℤ, WithLp.toLp 2 (fun i => (w i : ℝ)) ∈ Γ
  · obtain ⟨w₀, hw₀⟩ := hlat
    -- the lattice points of `Γ`
    obtain ⟨V, hV⟩ : ∃ V : Finset (ι → ℤ),
        ∀ w, w ∈ V ↔ WithLp.toLp 2 (fun i => (w i : ℝ)) ∈ Γ := by
      refine ⟨(Z.biUnion fun n => Fintype.piFinset fun i => ({n i, n i + 1} : Finset ℤ)).filter
        fun w => WithLp.toLp 2 (fun i => (w i : ℝ)) ∈ Γ, fun w =>
          ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩⟩
      obtain ⟨n, hn, hwn⟩ := hcube _ h
      refine Finset.mem_biUnion.2 ⟨n, hn, Fintype.mem_piFinset.2 fun i => ?_⟩
      rcases toLp_intCast_mem_unitCube_iff.1 hwn i with e | e <;> simp [e]
    -- the edges `Γ` contains
    obtain ⟨F, hF⟩ : ∃ F : Finset ((ι → ℤ) × ι), ∀ f, f ∈ F ↔
        segment ℝ (WithLp.toLp 2 (fun i => (f.1 i : ℝ)))
          (WithLp.toLp 2 (fun i => ((f.1 + Pi.single f.2 1 : ι → ℤ) i : ℝ))) ⊆ Γ := by
      have hfin : {f : (ι → ℤ) × ι | segment ℝ (WithLp.toLp 2 (fun i => (f.1 i : ℝ)))
          (WithLp.toLp 2 (fun i => ((f.1 + Pi.single f.2 1 : ι → ℤ) i : ℝ))) ⊆ Γ}.Finite :=
        (V ×ˢ (Finset.univ : Finset ι)).finite_toSet.subset fun f h => Finset.mem_coe.2
          (Finset.mem_product.2 ⟨(hV _).2 (h (left_mem_segment ℝ _ _)), Finset.mem_univ _⟩)
      exact ⟨hfin.toFinset, fun f => hfin.mem_toFinset⟩
    obtain ⟨G, hG⟩ : ∃ G : SimpleGraph (ι → ℤ), ∀ a b, G.Adj a b ↔ a ≠ b ∧
        ((∃ f ∈ F, f.1 = a ∧ f.1 + Pi.single f.2 1 = b) ∨
          ∃ f ∈ F, f.1 = b ∧ f.1 + Pi.single f.2 1 = a) :=
      ⟨_, fun a b => fromRel_adj (fun u w => ∃ f ∈ F, f.1 = u ∧ f.1 + Pi.single f.2 1 = w) a b⟩
    -- the graph of the lattice points of `Γ` and the edges it contains is connected
    have hGc : (G.induce (V : Set (ι → ℤ))).Connected := by
      have : Nonempty (V : Set (ι → ℤ)) := ⟨⟨w₀, (hV w₀).2 hw₀⟩⟩
      refine ⟨fun u v => ?_⟩
      obtain ⟨u, hu⟩ := u
      obtain ⟨v, hv⟩ := v
      obtain ⟨A, hA⟩ : ∃ A : Finset (ι → ℤ), ∀ w, w ∈ A ↔ w ∈ V ∧
          ∃ h : w ∈ (V : Set (ι → ℤ)), (G.induce (V : Set (ι → ℤ))).Reachable ⟨u, hu⟩ ⟨w, h⟩ :=
        ⟨V.filter _, fun w => Finset.mem_filter⟩
      obtain ⟨B, hB⟩ : ∃ B : Finset (ι → ℤ), ∀ w, w ∈ B ↔ w ∈ V ∧
          ¬ ∃ h : w ∈ (V : Set (ι → ℤ)), (G.induce (V : Set (ι → ℤ))).Reachable ⟨u, hu⟩ ⟨w, h⟩ :=
        ⟨V.filter _, fun w => Finset.mem_filter⟩
      have hfull : ∀ (s : ι → ℤ) (μ : ι), segment ℝ (WithLp.toLp 2 (fun i => (s i : ℝ)))
          (WithLp.toLp 2 (fun i => ((s + Pi.single μ 1 : ι → ℤ) i : ℝ))) ⊆ Γ →
            (s ∈ A ↔ s + Pi.single μ 1 ∈ A) := by
        intro s μ h
        have hs : s ∈ (V : Set (ι → ℤ)) := (hV s).2 (h (left_mem_segment ℝ _ _))
        have hs' : s + Pi.single μ 1 ∈ (V : Set (ι → ℤ)) := (hV _).2 (h (right_mem_segment ℝ _ _))
        have hne : s ≠ s + Pi.single μ 1 := fun e => by
          have := congrFun e μ
          simp at this
        have hadj : (G.induce (V : Set (ι → ℤ))).Adj ⟨s, hs⟩ ⟨_, hs'⟩ :=
          (hG _ _).2 ⟨hne, Or.inl ⟨(s, μ), (hF _).2 h, rfl, rfl⟩⟩
        constructor
        · rintro hsA
          obtain ⟨-, h₀, hr⟩ := (hA s).1 hsA
          exact (hA _).2 ⟨hs', hs', hr.trans hadj.reachable⟩
        · rintro hsA
          obtain ⟨-, h₀, hr⟩ := (hA _).1 hsA
          exact (hA s).2 ⟨hs, hs, hr.trans hadj.symm.reachable⟩
      rcases eq_empty_or_eq_empty_of_isPreconnected hΓ hsk (A := A) (B := B)
          (Finset.disjoint_left.2 fun w h₁ h₂ => ((hB w).1 h₂).2 ((hA w).1 h₁).2)
          (fun w h => (hV w).1 ((hA w).1 h).1) (fun w h => (hV w).1 ((hB w).1 h).1)
          (fun w h => by
            by_cases hr : ∃ h : w ∈ (V : Set (ι → ℤ)),
                (G.induce (V : Set (ι → ℤ))).Reachable ⟨u, hu⟩ ⟨w, h⟩
            · exact Or.inl ((hA w).2 ⟨(hV w).2 h, hr⟩)
            · exact Or.inr ((hB w).2 ⟨(hV w).2 h, hr⟩))
          hfull with h | h
      · exact absurd ((hA u).2 ⟨hu, hu, Reachable.refl _⟩) (by rw [h]; exact Finset.notMem_empty _)
      · by_contra hr
        have : v ∈ B := (hB v).2 ⟨hv, fun ⟨h', hr'⟩ => hr hr'⟩
        rw [h] at this
        exact Finset.notMem_empty _ this
    refine ⟨V.image fun w i => (w i : ZMod N),
      F.image fun f => ((fun i => (f.1 i : ZMod N)), f.2), ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
      have hfΓ := (hF f).1 hf
      exact ⟨Finset.mem_image.2 ⟨f.1, (hV _).2 (hfΓ (left_mem_segment ℝ _ _)), rfl⟩,
        Finset.mem_image.2 ⟨f.1 + Pi.single f.2 1, (hV _).2 (hfΓ (right_mem_segment ℝ _ _)),
          intCast_add_single f.1 f.2⟩⟩
    · rw [Finset.coe_image]
      refine hGc.induce_image_of_forall_adj fun a b _ _ hab => ?_
      by_cases hpe : (fun i => (a i : ZMod N)) = fun i => (b i : ZMod N)
      · exact Or.inl hpe
      · right
        obtain ⟨-, h⟩ := (hG a b).1 hab
        refine (fromRel_adj _ _ _).2 ⟨hpe, ?_⟩
        rcases h with ⟨f, hf, rfl, rfl⟩ | ⟨f, hf, rfl, rfl⟩
        · exact Or.inl ⟨_, Finset.mem_image_of_mem _ hf, rfl, (intCast_add_single f.1 f.2).symm⟩
        · exact Or.inr ⟨_, Finset.mem_image_of_mem _ hf, rfl, (intCast_add_single f.1 f.2).symm⟩
    · intro e he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
      have hm : WithLp.toLp 2 (fun i => (f.1 i : ℝ) + if i = f.2 then 1 / 2 else 0) ∈ Γ :=
        (hF f).1 hf (mem_segment_toLp_intCast_iff.2 ⟨fun i hi => by simp [hi], by simp,
          by simp; norm_num⟩)
      obtain ⟨n, hn, hmn⟩ := hcube _ hm
      obtain ⟨hc, hcμ⟩ := corner_of_mem_open_edge_of_mem_unitCube (s := f.1) (μ := f.2)
        (fun i hi => by simp [hi]) (by simp) (by simp; norm_num) hmn
      refine ⟨_, Finset.mem_image_of_mem _ hn, intCast_corner hc, ?_⟩
      change ((f.1 f.2 : ℤ) : ZMod N) = (n f.2 : ZMod N)
      rw [hcμ]
    · intro c hc
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨y, hyn, hy⟩ := hmeet n hn
      by_cases hyl : ∀ i, ∃ k : ℤ, y i = k
      · obtain ⟨k, rfl⟩ := hlatpt y hyl
        exact ⟨_, Finset.mem_image_of_mem _ ((hV k).2 hy),
          intCast_corner (toLp_intCast_mem_unitCube_iff.1 hyn)⟩
      · obtain ⟨s, μ, h₁, h₂, h₃⟩ := exists_open_edge_of_not_lattice (hsk y hy) hyl
        obtain ⟨hc, hcμ⟩ := corner_of_mem_open_edge_of_mem_unitCube h₁ h₂ h₃ hyn
        rcases exists_mem_line_of_isPreconnected hΓ hsk hw₀ le_rfl le_rfl hy h₁ h₂ h₃ with
          ⟨z, hz, hzl, hzμ⟩ | ⟨z, hz, hzl, hzμ⟩
        · rw [eq_toLp_intCast_of_line hzl hzμ] at hz
          exact ⟨_, Finset.mem_image_of_mem _ ((hV s).2 hz), intCast_corner hc⟩
        · rw [eq_toLp_intCast_add_single_of_line hzl hzμ] at hz
          refine ⟨_, Finset.mem_image_of_mem _ ((hV _).2 hz), intCast_corner fun i => ?_⟩
          by_cases hi : i = μ
          · subst i
            right
            simp [hcμ]
          · simpa [hi] using hc i
    · calc ((F.image fun f => ((fun i => (f.1 i : ZMod N)), f.2)).card : ℝ≥0∞) ≤ F.card := by
            exact_mod_cast Finset.card_image_le
        _ ≤ μH[1] Γ := card_le_hausdorffMeasure_of_edges_subset fun f hf => (hF f).1 hf
  · obtain ⟨n₀, hn₀⟩ := hZ
    obtain ⟨y₀, -, hy₀⟩ := hmeet n₀ hn₀
    have hnl : ∀ y ∈ Γ, ¬ ∀ i, ∃ k : ℤ, y i = k := fun y hy hl => by
      obtain ⟨k, rfl⟩ := hlatpt y hl
      exact hlat ⟨k, hy⟩
    obtain ⟨s, μ, h₁, h₂, h₃⟩ := exists_open_edge_of_not_lattice (hsk y₀ hy₀) (hnl y₀ hy₀)
    have hall := forall_mem_of_isPreconnected_of_not_mem hΓ hsk (s := s) (μ := μ) le_rfl le_rfl
      (fun y hy hl e => hlat ⟨s, by rw [← eq_toLp_intCast_of_line hl e]; exact hy⟩)
      (fun y hy hl e => hlat ⟨_, by rw [← eq_toLp_intCast_add_single_of_line hl e]; exact hy⟩)
      hy₀ h₁ h₂ h₃
    refine ⟨{fun i => (s i : ZMod N)}, ∅, by simp, ?_, by simp, ?_, by simp⟩
    · rw [connected_induce_iff_forall_exists_walk]
      refine ⟨⟨fun i => (s i : ZMod N), by simp⟩, fun u hu v hv => ?_⟩
      simp only [Finset.coe_singleton, mem_singleton_iff] at hu hv
      subst hu hv
      exact ⟨Walk.nil, by simp⟩
    · intro c hc
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨y, hyn, hy⟩ := hmeet n hn
      obtain ⟨hl, hlo, hhi⟩ := hall y hy
      exact ⟨_, Finset.mem_singleton_self _,
        intCast_corner (corner_of_mem_open_edge_of_mem_unitCube hl hlo hhi hyn).1⟩

/-- The reduction mod `N` of the near endpoint of a lattice edge. -/
theorem intCast_sub_single (w : ι → ℤ) (μ : ι) :
    (fun i => ((w - Pi.single μ 1 : ι → ℤ) i : ZMod N)) =
      (fun i => (w i : ZMod N)) - Pi.single μ 1 := by
  rw [eq_sub_iff_add_eq, ← intCast_add_single, sub_add_cancel]

omit [DecidableEq ι] in
/-- **Lifting a corner**: if `w` reduces to a corner of the torus cube `c`, then `w` is a corner of
a cube `n` of `ℤ^ι` reducing to `c`, with `n_i = w_i` wherever `w_i ≡ c_i`. -/
theorem exists_intCast_eq_corner (w : ι → ℤ) (c : ι → ZMod N)
    (h : ∀ i, (w i : ZMod N) = c i ∨ (w i : ZMod N) = c i + 1) :
    ∃ n : ι → ℤ, (fun i => (n i : ZMod N)) = c ∧ (∀ i, w i = n i ∨ w i = n i + 1) ∧
      ∀ i, (w i : ZMod N) = c i → n i = w i := by
  classical
  refine ⟨fun i => if (w i : ZMod N) = c i then w i else w i - 1, funext fun i => ?_,
    fun i => ?_, fun i hi => by simp [hi]⟩
  · by_cases hi : (w i : ZMod N) = c i
    · simp [hi]
    · simp only [hi]
      rcases h i with h' | h'
      · exact absurd h' hi
      · push_cast
        rw [h', add_sub_cancel_right]
  · by_cases hi : (w i : ZMod N) = c i <;> simp [hi]

/-- **An edge network of the torus bounds the edge size.** Let `X` be nonempty, `E` a finite set
of torus edges `(v, μ)` (from `v` to `v + e_μ`), each an edge of a cube of `X`, the graph on `S`
with edges `E` connected, and every cube of `X` with a corner in `S`. Then
`d_j(X) ≤ #E`: the network is lifted to `ℤ^ι` one vertex at a time along its edges
(`connected_induction`), each lifted edge an edge of a lift of a cube of `X`, and every lift of
a cube of `X` with a corner at a lifted vertex is met. -/
theorem torusTreeLengthIn_cubeSkeleton_le_card [Fintype ι] {X : Finset (ι → ZMod N)}
    (hX : X.Nonempty) {S : Finset (ι → ZMod N)} {E : Finset ((ι → ZMod N) × ι)}
    (hS : ((SimpleGraph.fromRel fun u w : ι → ZMod N =>
        ∃ e ∈ E, e.1 = u ∧ e.1 + Pi.single e.2 1 = w).induce (S : Set (ι → ZMod N))).Connected)
    (hEX : ∀ e ∈ E, ∃ c ∈ X, (∀ i, e.1 i = c i ∨ e.1 i = c i + 1) ∧ e.1 e.2 = c e.2)
    (hXS : ∀ c ∈ X, ∃ v ∈ S, ∀ i, v i = c i ∨ v i = c i + 1) :
    torusTreeLengthIn cubeSkeleton N X ≤ E.card := by
  classical
  generalize hG : (SimpleGraph.fromRel fun u w : ι → ZMod N =>
    ∃ e ∈ E, e.1 = u ∧ e.1 + Pi.single e.2 1 = w) = G at hS
  have hGadj : ∀ a b, G.Adj a b ↔ a ≠ b ∧ ((∃ e ∈ E, e.1 = a ∧ e.1 + Pi.single e.2 1 = b) ∨
      ∃ e ∈ E, e.1 = b ∧ e.1 + Pi.single e.2 1 = a) := fun a b => by
    rw [← hG, fromRel_adj]
  -- every vertex is a corner of a cube of `X`
  have hSX : ∀ v ∈ S, ∃ c ∈ X, ∀ i, v i = c i ∨ v i = c i + 1 := by
    intro v hv
    by_cases h : ∃ u ∈ S, u ≠ v
    · obtain ⟨u, hu, huv⟩ := h
      obtain ⟨p⟩ := hS.preconnected ⟨v, hv⟩ ⟨u, hu⟩
      obtain ⟨w', hadj, -, -⟩ := p.exists_eq_cons_of_ne fun e => huv (congrArg Subtype.val e).symm
      obtain ⟨-, ⟨e, he, h₁, -⟩ | ⟨e, he, -, h₂⟩⟩ := (hGadj _ _).1 hadj
      · obtain ⟨c, hc, hco, -⟩ := hEX e he
        refine ⟨c, hc, fun i => ?_⟩
        rw [show v = e.1 from h₁.symm]
        exact hco i
      · obtain ⟨c, hc, hco, hμ⟩ := hEX e he
        refine ⟨c, hc, fun i => ?_⟩
        rw [show v = e.1 + Pi.single e.2 1 from h₂.symm]
        by_cases hi : i = e.2
        · subst i
          right
          simp [hμ]
        · simpa [hi] using hco i
    · obtain ⟨c, hc⟩ := hX
      obtain ⟨v', hv', hcv⟩ := hXS c hc
      obtain rfl : v' = v := by
        by_contra hne
        exact h ⟨v', hv', hne⟩
      exact ⟨c, hc, hcv⟩
  -- the region of a lifted network
  obtain ⟨R, hR⟩ : ∃ R : Finset (ι → ℤ) → Set (EuclideanSpace ℝ ι), ∀ W x, x ∈ R W ↔
      (∃ w ∈ W, x = WithLp.toLp 2 (fun i => (w i : ℝ))) ∨ ∃ s ∈ W, ∃ μ,
        s + Pi.single μ 1 ∈ W ∧ ((fun i => (s i : ZMod N)), μ) ∈ E ∧
        x ∈ segment ℝ (WithLp.toLp 2 (fun i => (s i : ℝ)))
          (WithLp.toLp 2 (fun i => ((s + Pi.single μ 1 : ι → ℤ) i : ℝ))) :=
    ⟨fun W => {x | _}, fun W x => Iff.rfl⟩
  have hRmono : ∀ {W W' : Finset (ι → ℤ)}, W ⊆ W' → R W ⊆ R W' := fun hWW' x hx => by
    rcases (hR _ x).1 hx with ⟨w, hw, rfl⟩ | ⟨s, hs, μ, hs', he, hx⟩
    · exact (hR _ _).2 (Or.inl ⟨w, hWW' hw, rfl⟩)
    · exact (hR _ _).2 (Or.inr ⟨s, hWW' hs, μ, hWW' hs', he, hx⟩)
  have hlf : G.LocallyFinite := fun v => by
    refine (Set.Finite.subset (E.image Prod.fst ∪
      E.image fun e => e.1 + Pi.single e.2 1).finite_toSet fun u hu => ?_).fintype
    obtain ⟨-, ⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, -⟩⟩ := (hGadj _ _).1 hu
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))
  obtain ⟨s₀, hs₀⟩ : S.Nonempty := by
    obtain ⟨⟨v, hv⟩⟩ := hS.nonempty
    exact ⟨v, hv⟩
  -- lifted networks of the vertices reached so far
  obtain ⟨P, hP⟩ : ∃ P : Finset (ι → ZMod N) → Prop, ∀ Λ, P Λ ↔
      ∃ (W : Finset (ι → ℤ)) (E₀ : Finset ((ι → ZMod N) × ι)),
        W.image (fun w i => (w i : ZMod N)) = Λ ∧ E₀ ⊆ E ∧
        (∀ e ∈ E₀, e.1 ∈ Λ ∧ e.1 + Pi.single e.2 1 ∈ Λ) ∧
        treeLength (R W) ((fun w : ι → ℤ =>
          ({WithLp.toLp 2 (fun i => (w i : ℝ))} : Set (EuclideanSpace ℝ ι))) '' W) ≤ E₀.card :=
    ⟨_, fun _ => Iff.rfl⟩
  have hconn₀ : (G.induce (({s₀} : Finset (ι → ZMod N)) : Set (ι → ZMod N))).Connected := by
    rw [connected_induce_iff_forall_exists_walk]
    refine ⟨⟨s₀, by simp⟩, fun u hu v hv => ?_⟩
    simp only [Finset.coe_singleton, mem_singleton_iff] at hu hv
    subst hu hv
    exact ⟨Walk.nil, by simp⟩
  have hbase : P {s₀} := by
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ι → ℤ, (fun i => (w₀ i : ZMod N)) = s₀ :=
      ⟨fun i => (ZMod.intCast_surjective (s₀ i)).choose,
        funext fun i => (ZMod.intCast_surjective (s₀ i)).choose_spec⟩
    refine (hP _).2 ⟨{w₀}, ∅, by rw [Finset.image_singleton, hw₀], Finset.empty_subset _,
      by simp, ?_⟩
    rw [Finset.coe_singleton, image_singleton, treeLength_singleton
      ⟨_, (hR _ _).2 (Or.inl ⟨w₀, Finset.mem_singleton_self _, rfl⟩), mem_singleton _⟩]
    simp
  have hstep : ∀ Λ : Finset (ι → ZMod N), (G.induce (Λ : Set (ι → ZMod N))).Connected →
      {s₀} ⊆ Λ → Λ ⊆ S → ∀ i ∈ S, i ∈ G.outerBoundary Λ → P Λ → P (insert i Λ) := by
    intro Λ _ _ _ i _ hi hPΛ
    obtain ⟨W, E₀, hW, hE₀, hE₀Λ, hT⟩ := (hP Λ).1 hPΛ
    obtain ⟨hiΛ, j, hj, hij⟩ := (mem_outerBoundary _).1 hi
    obtain ⟨wj, hwj, hwjj⟩ := Finset.mem_image.1 (hW ▸ hj : j ∈ W.image _)
    obtain ⟨-, hr⟩ := (hGadj i j).1 hij
    -- the lift `wi` of `i`, the edge `e` from `i` to `j`, the lifted segment
    obtain ⟨wi, e, hwi, he, hend, hseg, hlen⟩ : ∃ (wi : ι → ℤ) (e : (ι → ZMod N) × ι),
        (fun k => (wi k : ZMod N)) = i ∧ e ∈ E ∧
        ((e.1 = i ∧ e.1 + Pi.single e.2 1 = j) ∨ (e.1 = j ∧ e.1 + Pi.single e.2 1 = i)) ∧
        segment ℝ (WithLp.toLp 2 (fun k => (wj k : ℝ))) (WithLp.toLp 2 (fun k => (wi k : ℝ))) ⊆
          R (insert wi W) ∧
        edist (WithLp.toLp 2 (fun k => (wj k : ℝ))) (WithLp.toLp 2 (fun k => (wi k : ℝ))) ≤ 1 := by
      rcases hr with ⟨e, he, h₁, h₂⟩ | ⟨e, he, h₁, h₂⟩
      · have hpe : (fun k => ((wj - Pi.single e.2 1 : ι → ℤ) k : ZMod N)) = e.1 := by
          rw [intCast_sub_single, hwjj, ← h₂, add_sub_cancel_right]
        refine ⟨wj - Pi.single e.2 1, e, hpe.trans h₁, he, Or.inl ⟨h₁, h₂⟩, fun x hx => ?_, ?_⟩
        · refine (hR _ x).2 (Or.inr ⟨wj - Pi.single e.2 1, Finset.mem_insert_self _ _, e.2,
            ?_, ?_, ?_⟩)
          · rw [sub_add_cancel]
            exact Finset.mem_insert_of_mem hwj
          · rw [hpe]
            exact he
          · rw [sub_add_cancel, segment_symm]
            exact hx
        · have h := edist_toLp_intCast_add_single (wj - Pi.single e.2 1) e.2
          rw [sub_add_cancel] at h
          rw [WeakPseudoEMetricSpace.edist_comm, h]
      · have hpe : (fun k => (wj k : ZMod N)) = e.1 := hwjj.trans h₁.symm
        refine ⟨wj + Pi.single e.2 1, e, ?_, he, Or.inr ⟨h₁, h₂⟩, fun x hx => ?_,
          (edist_toLp_intCast_add_single wj e.2).le⟩
        · rw [intCast_add_single, hpe, h₂]
        · refine (hR _ x).2 (Or.inr ⟨wj, Finset.mem_insert_of_mem hwj, e.2,
            Finset.mem_insert_self _ _, ?_, hx⟩)
          rw [hpe]
          exact he
    have heE₀ : e ∉ E₀ := fun h => hiΛ (by
      rcases hend with ⟨h₁, -⟩ | ⟨-, h₂⟩
      · exact h₁ ▸ (hE₀Λ e h).1
      · exact h₂ ▸ (hE₀Λ e h).2)
    refine (hP _).2 ⟨insert wi W, insert e E₀, by rw [Finset.image_insert, hW, hwi],
      Finset.insert_subset he hE₀, fun e' he' => ?_, ?_⟩
    · rcases Finset.mem_insert.1 he' with rfl | he'
      · rcases hend with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · rw [h₂, h₁]
          exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hj⟩
        · rw [h₂, h₁]
          exact ⟨Finset.mem_insert_of_mem hj, Finset.mem_insert_self _ _⟩
      · exact ⟨Finset.mem_insert_of_mem (hE₀Λ e' he').1,
          Finset.mem_insert_of_mem (hE₀Λ e' he').2⟩
    · rw [Finset.coe_insert, image_insert_eq, Finset.card_insert_of_notMem heE₀, Nat.cast_add,
        Nat.cast_one]
      calc treeLength (R (insert wi W)) (insert {WithLp.toLp 2 (fun k => (wi k : ℝ))}
            ((fun w : ι → ℤ => ({WithLp.toLp 2 (fun i => (w i : ℝ))} :
              Set (EuclideanSpace ℝ ι))) '' W))
          ≤ treeLength (R W) ((fun w : ι → ℤ => ({WithLp.toLp 2 (fun i => (w i : ℝ))} :
              Set (EuclideanSpace ℝ ι))) '' W) + 1 :=
            treeLength_insert_le (hRmono (Finset.subset_insert _ _))
              (mem_image_of_mem _ (Finset.mem_coe.2 hwj)) fun y hy => by
                rw [mem_singleton_iff.1 hy.1]
                exact ⟨_, rfl, hseg, hlen⟩
        _ ≤ E₀.card + 1 := by gcongr
  obtain ⟨W, E₀, hW, hE₀, -, hT⟩ := (hP S).1
    (connected_induction hconn₀ hS (Finset.singleton_subset_iff.2 hs₀) hbase hstep)
  -- the lifts of the cubes of `X` with a corner at a lifted vertex
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset (ι → ℤ), ∀ n, n ∈ Z ↔
      (fun i => (n i : ZMod N)) ∈ X ∧ ∃ w ∈ W, ∀ i, w i = n i ∨ w i = n i + 1 := by
    refine ⟨((W ×ˢ Fintype.piFinset fun _ : ι => ({0, 1} : Finset ℤ)).image
      fun p => p.1 - p.2).filter fun n => (fun i => (n i : ZMod N)) ∈ X, fun n => ?_⟩
    rw [Finset.mem_filter, and_comm]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun ⟨w, hw, hc⟩ => ?_⟩
    · obtain ⟨⟨w, t⟩, ht, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨hw, ht⟩ := Finset.mem_product.1 ht
      refine ⟨w, hw, fun i => ?_⟩
      have h01 := Fintype.mem_piFinset.1 ht i
      simp only [Finset.mem_insert, Finset.mem_singleton] at h01
      rcases h01 with h0 | h1
      · simp [h0]
      · simp [h1]
    · refine Finset.mem_image.2 ⟨(w, w - n), Finset.mem_product.2 ⟨hw,
        Fintype.mem_piFinset.2 fun i => ?_⟩, by simp⟩
      rcases hc i with e | e <;> simp [e]
  have hZX : Z.image (fun n i => (n i : ZMod N)) = X := by
    ext c
    rw [Finset.mem_image]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ((hZ n).1 hn).1
    · intro hc
      obtain ⟨v, hv, hcv⟩ := hXS c hc
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (hW ▸ hv : v ∈ W.image _)
      obtain ⟨n, hn, hwn, -⟩ := exists_intCast_eq_corner w c hcv
      exact ⟨n, (hZ n).2 ⟨hn ▸ hc, w, hw, hwn⟩, hn⟩
  have hRZ : R W ⊆ ⋃ n ∈ Z, cubeSkeleton n := by
    intro x hx
    rcases (hR W x).1 hx with ⟨w, hw, rfl⟩ | ⟨s, hs, μ, -, he, hxs⟩
    · have hwS : (fun i => (w i : ZMod N)) ∈ S := hW ▸ Finset.mem_image_of_mem _ hw
      obtain ⟨c, hc, hcv⟩ := hSX _ hwS
      obtain ⟨n, hn, hwn, -⟩ := exists_intCast_eq_corner w c hcv
      exact mem_iUnion₂.2 ⟨n, (hZ n).2 ⟨hn ▸ hc, w, hw, hwn⟩, toLp_intCast_mem_cubeSkeleton hwn⟩
    · obtain ⟨c, hc, hcs, hμ⟩ := hEX _ he
      obtain ⟨n, hn, hsn, hnμ⟩ := exists_intCast_eq_corner s c hcs
      exact mem_iUnion₂.2 ⟨n, (hZ n).2 ⟨hn ▸ hc, s, hs, hsn⟩,
        segment_subset_cubeSkeleton hsn (hnμ μ hμ).symm hxs⟩
  calc torusTreeLengthIn cubeSkeleton N X
      ≤ treeLength (⋃ n ∈ Z, cubeSkeleton n) (unitCube '' Z) := torusTreeLengthIn_le hZX
    _ ≤ treeLength (R W) ((fun w : ι → ℤ =>
          ({WithLp.toLp 2 (fun i => (w i : ℝ))} : Set (EuclideanSpace ℝ ι))) '' W) :=
        treeLength_le_treeLength hRZ fun Q hQ => by
          obtain ⟨n, hn, rfl⟩ := hQ
          obtain ⟨-, w, hw, hwn⟩ := (hZ n).1 hn
          exact ⟨_, mem_image_of_mem _ (Finset.mem_coe.2 hw),
            singleton_subset_iff.2 (toLp_intCast_mem_unitCube_iff.2 hwn)⟩
    _ ≤ E₀.card := hT
    _ ≤ E.card := by exact_mod_cast Finset.card_le_card hE₀

/-- **The edge size is the source's edge count** (YM3 `YM3_main.tex`, upstream `5d883a6`,
L62993–62995: "`d_j(X)` is the least number of cube edges in a connected union of edges contained
in `X` and meeting every cube of `X`; a single corner is allowed and has size zero"), for every
nonempty set `X` of cubes of the torus `(ℤ/N)^ι` and every `N`: `torusTreeLengthIn cubeSkeleton N X`
is the infimum of `#E` over the finite sets `S` of vertices and `E` of edges `(v, μ)` (from `v` to
`v + e_μ`) with endpoints in `S`, the graph on `S` with edges `E` connected, every edge an edge of
a cube of `X`, and every cube of `X` with a corner in `S`. An edge lies in the union of the closed
cubes of `X` iff it is an edge of one of them, and a union of edges meets a closed cube iff it
contains a corner of it. Lower bound `exists_card_le_hausdorffMeasure_of_subset_cubeSkeleton`,
upper bound `torusTreeLengthIn_cubeSkeleton_le_card`. -/
theorem torusTreeLengthIn_cubeSkeleton_eq_iInf [Fintype ι] {X : Finset (ι → ZMod N)}
    (hX : X.Nonempty) :
    torusTreeLengthIn cubeSkeleton N X =
      ⨅ (S : Finset (ι → ZMod N)) (E : Finset ((ι → ZMod N) × ι))
        (_ : (∀ e ∈ E, e.1 ∈ S ∧ e.1 + Pi.single e.2 1 ∈ S) ∧
          ((SimpleGraph.fromRel fun u w : ι → ZMod N =>
            ∃ e ∈ E, e.1 = u ∧ e.1 + Pi.single e.2 1 = w).induce
              (S : Set (ι → ZMod N))).Connected ∧
          (∀ e ∈ E, ∃ c ∈ X, (∀ i, e.1 i = c i ∨ e.1 i = c i + 1) ∧ e.1 e.2 = c e.2) ∧
          ∀ c ∈ X, ∃ v ∈ S, ∀ i, v i = c i ∨ v i = c i + 1), (E.card : ℝ≥0∞) := by
  refine le_antisymm (le_iInf₂ fun S E => le_iInf fun h =>
    torusTreeLengthIn_cubeSkeleton_le_card hX h.2.1 h.2.2.1 h.2.2.2) ?_
  refine le_torusTreeLengthIn fun Z hZ => le_treeLength fun T hT hTS hTQ => ?_
  have hZne : Z.Nonempty := by
    rw [← Finset.image_nonempty (f := fun n i => (n i : ZMod N)), hZ]
    exact hX
  obtain ⟨S, E, h₁, h₂, h₃, h₄, h₅⟩ := exists_card_le_hausdorffMeasure_of_subset_cubeSkeleton
    (N := N) hZne hT.isPreconnected hTS fun n hn => hTQ _ (mem_image_of_mem _ hn)
  rw [hZ] at h₃ h₄
  exact (iInf₂_le S E).trans ((iInf_le _ ⟨h₁, h₂, h₃, h₄⟩).trans
    (h₅.trans (hausdorffMeasure_biUnion_segment_le T)))

/-- **Attaching a cube across a wall in the 1-skeleton.** If `w` is a corner of the cube `j` and
the cube `i` shares a wall with `j`, some corner `w'` of `i` is joined to `w` by a segment of
length at most `1` in the 1-skeleton of `j`: `w` itself if it lies on the common wall, else its
neighbour across the edge of `j` perpendicular to the wall. -/
theorem exists_corner_segment_subset_cubeSkeleton [Fintype ι] {j i w : ι → ℤ}
    (hji : (cubeWallGraph ι ℤ).Adj j i) (hw : ∀ k, w k = j k ∨ w k = j k + 1) :
    ∃ w' : ι → ℤ, (∀ k, w' k = i k ∨ w' k = i k + 1) ∧
      segment ℝ (WithLp.toLp 2 (fun k => (w k : ℝ))) (WithLp.toLp 2 (fun k => (w' k : ℝ))) ⊆
        cubeSkeleton j ∧
      edist (WithLp.toLp 2 (fun k => (w k : ℝ))) (WithLp.toLp 2 (fun k => (w' k : ℝ))) ≤ 1 := by
  have hstay : ∀ w' : ι → ℤ, w' = w → (∀ k, w' k = i k ∨ w' k = i k + 1) →
      ∃ w' : ι → ℤ, (∀ k, w' k = i k ∨ w' k = i k + 1) ∧
        segment ℝ (WithLp.toLp 2 (fun k => (w k : ℝ))) (WithLp.toLp 2 (fun k => (w' k : ℝ))) ⊆
          cubeSkeleton j ∧
        edist (WithLp.toLp 2 (fun k => (w k : ℝ))) (WithLp.toLp 2 (fun k => (w' k : ℝ))) ≤ 1 := by
    rintro w' rfl hw'
    refine ⟨w', hw', ?_, by simp⟩
    rw [segment_same]
    exact singleton_subset_iff.2 (toLp_intCast_mem_cubeSkeleton hw)
  obtain ⟨-, l, hl | hl⟩ := cubeWallGraph_adj_iff.1 hji
  · -- `i = j + e_l`
    subst hl
    rcases hw l with h | h
    · refine ⟨w + Pi.single l 1, fun k => ?_, segment_subset_cubeSkeleton hw h,
        (edist_toLp_intCast_add_single w l).le⟩
      by_cases hk : k = l
      · subst k
        left
        simp [h]
      · simpa [hk] using hw k
    · refine hstay w rfl fun k => ?_
      by_cases hk : k = l
      · subst k
        left
        simp [h]
      · simpa [hk] using hw k
  · -- `j = i + e_l`
    subst hl
    rcases hw l with h | h
    · refine hstay w rfl fun k => ?_
      by_cases hk : k = l
      · subst k
        right
        simp [h]
      · simpa [hk] using hw k
    · have hw' : ∀ k, (w - Pi.single l 1 : ι → ℤ) k = (i + Pi.single l 1 : ι → ℤ) k ∨
          (w - Pi.single l 1 : ι → ℤ) k = (i + Pi.single l 1 : ι → ℤ) k + 1 := fun k => by
        by_cases hk : k = l
        · subst k
          left
          simp [h]
        · simpa [hk] using hw k
      refine ⟨w - Pi.single l 1, fun k => ?_, ?_, ?_⟩
      · by_cases hk : k = l
        · subst k
          right
          simp [h]
        · simpa [hk] using hw k
      · have := segment_subset_cubeSkeleton (μ := l) hw' (by simp [h])
        rwa [sub_add_cancel, segment_symm] at this
      · have := edist_toLp_intCast_add_single (w - Pi.single l 1) l
        rw [sub_add_cancel, WeakPseudoEMetricSpace.edist_comm] at this
        exact this.le

/-- **Finiteness of the edge size**: a wall-connected set of `M` torus cubes has edge size at
most `M - 1`, the analogue of `torusTreeLength_add_one_le_card`. The cubes are lifted one at a time
along a spanning tree of the wall graph (`exists_lift_adj`); a new cube has a corner at most one
edge of the adjacent cube away from a net corner of it
(`exists_corner_segment_subset_cubeSkeleton`). -/
theorem torusTreeLengthIn_cubeSkeleton_add_one_le_card [Fintype ι] {X : Finset (ι → ZMod N)}
    (hX : ((cubeWallGraph ι (ZMod N)).induce (X : Set (ι → ZMod N))).Connected) :
    torusTreeLengthIn cubeSkeleton N X + 1 ≤ X.card := by
  classical
  obtain ⟨x, hx⟩ := hX.induce_nonempty
  obtain ⟨P, hP⟩ : ∃ P : Finset (ι → ZMod N) → Prop, ∀ Λ, P Λ ↔ ∃ Z W : Finset (ι → ℤ),
      Z.image (fun n i => (n i : ZMod N)) = Λ ∧
      (∀ n ∈ Z, ∃ w ∈ W, ∀ i, w i = n i ∨ w i = n i + 1) ∧
      treeLength (⋃ n ∈ Z, cubeSkeleton n) ((fun w : ι → ℤ =>
        ({WithLp.toLp 2 (fun i => (w i : ℝ))} : Set (EuclideanSpace ℝ ι))) '' W) + 1 ≤ Λ.card :=
    ⟨_, fun _ => Iff.rfl⟩
  have hconn₀ : ((cubeWallGraph ι (ZMod N)).induce
      (({x} : Finset (ι → ZMod N)) : Set (ι → ZMod N))).Connected := by
    rw [connected_induce_iff_forall_exists_walk]
    refine ⟨⟨x, by simp⟩, fun u hu v hv => ?_⟩
    simp only [Finset.coe_singleton, mem_singleton_iff] at hu hv
    subst hu hv
    exact ⟨Walk.nil, by simp⟩
  have hbase : P {x} := by
    obtain ⟨x', hx'⟩ : ∃ x' : ι → ℤ, (fun i => (x' i : ZMod N)) = x :=
      ⟨fun i => (ZMod.intCast_surjective (x i)).choose,
        funext fun i => (ZMod.intCast_surjective (x i)).choose_spec⟩
    refine (hP _).2 ⟨{x'}, {x'}, by rw [Finset.image_singleton, hx'], fun n hn =>
      ⟨x', Finset.mem_singleton_self _, fun i => Or.inl (by rw [Finset.mem_singleton.1 hn])⟩, ?_⟩
    rw [Finset.set_biUnion_singleton, Finset.coe_singleton, image_singleton,
      treeLength_singleton ⟨_, toLp_intCast_mem_cubeSkeleton (n := x') fun i => Or.inl rfl,
        mem_singleton _⟩]
    simp
  have hstep : ∀ Λ : Finset (ι → ZMod N),
      ((cubeWallGraph ι (ZMod N)).induce (Λ : Set (ι → ZMod N))).Connected →
      {x} ⊆ Λ → Λ ⊆ X → ∀ i ∈ X, i ∈ (cubeWallGraph ι (ZMod N)).outerBoundary Λ → P Λ →
        P (insert i Λ) := by
    intro Λ _ _ _ i _ hi hPΛ
    obtain ⟨Z, W, hZ, hZW, hT⟩ := (hP Λ).1 hPΛ
    obtain ⟨hiΛ, j, hj, hij⟩ := (mem_outerBoundary _).1 hi
    obtain ⟨j', hj'Z, hj'⟩ := Finset.mem_image.1 (hZ ▸ hj : j ∈ Z.image _)
    obtain ⟨i', hi', hadj⟩ := exists_lift_adj hij.symm hj'
    obtain ⟨w, hwW, hw⟩ := hZW j' hj'Z
    obtain ⟨w', hw', hseg, hlen⟩ := exists_corner_segment_subset_cubeSkeleton hadj hw
    refine (hP _).2 ⟨insert i' Z, insert w' W, by rw [Finset.image_insert, hZ, hi'],
      fun n hn => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hn with rfl | hn
      · exact ⟨w', Finset.mem_insert_self _ _, hw'⟩
      · obtain ⟨w'', hw'', h''⟩ := hZW n hn
        exact ⟨w'', Finset.mem_insert_of_mem hw'', h''⟩
    · rw [Finset.card_insert_of_notMem hiΛ, Nat.cast_add, Nat.cast_one, Finset.coe_insert,
        image_insert_eq]
      calc treeLength (⋃ n ∈ insert i' Z, cubeSkeleton n)
            (insert {WithLp.toLp 2 (fun k => (w' k : ℝ))} ((fun w : ι → ℤ =>
              ({WithLp.toLp 2 (fun i => (w i : ℝ))} : Set (EuclideanSpace ℝ ι))) '' W)) + 1
          ≤ treeLength (⋃ n ∈ Z, cubeSkeleton n) ((fun w : ι → ℤ =>
              ({WithLp.toLp 2 (fun i => (w i : ℝ))} : Set (EuclideanSpace ℝ ι))) '' W) + 1 + 1 := by
            gcongr
            refine treeLength_insert_le ?_ (mem_image_of_mem _ (Finset.mem_coe.2 hwW))
              fun y hy => ?_
            · rw [Finset.set_biUnion_insert]
              exact subset_union_right
            · rw [mem_singleton_iff.1 hy.1]
              refine ⟨_, rfl, hseg.trans ?_, hlen⟩
              rw [Finset.set_biUnion_insert]
              exact subset_union_of_subset_right (Finset.subset_set_biUnion_of_mem hj'Z) _
        _ ≤ Λ.card + 1 := by gcongr
  obtain ⟨Z, W, hZ, hZW, hT⟩ := (hP X).1
    (connected_induction hconn₀ hX (Finset.singleton_subset_iff.2 hx) hbase hstep)
  calc torusTreeLengthIn cubeSkeleton N X + 1
      ≤ treeLength (⋃ n ∈ Z, cubeSkeleton n) (unitCube '' Z) + 1 := by
        gcongr
        exact torusTreeLengthIn_le hZ
    _ ≤ treeLength (⋃ n ∈ Z, cubeSkeleton n) ((fun w : ι → ℤ =>
          ({WithLp.toLp 2 (fun i => (w i : ℝ))} : Set (EuclideanSpace ℝ ι))) '' W) + 1 := by
        gcongr
        refine treeLength_le_treeLength subset_rfl fun Q hQ => ?_
        obtain ⟨n, hn, rfl⟩ := hQ
        obtain ⟨w, hw, hwn⟩ := hZW n hn
        exact ⟨_, mem_image_of_mem _ (Finset.mem_coe.2 hw),
          singleton_subset_iff.2 (toLp_intCast_mem_unitCube_iff.2 hwn)⟩
    _ ≤ X.card := hT

/-- **The edge size is the least number of edges** of the source's networks, for the
wall-connected `X` of the source (`𝒟_j`): it is finite, attained, and no admissible network has
fewer edges (`torusTreeLengthIn_cubeSkeleton_eq_iInf`,
`torusTreeLengthIn_cubeSkeleton_add_one_le_card`). -/
theorem isLeast_torusTreeLengthIn_cubeSkeleton [Fintype ι] {X : Finset (ι → ZMod N)}
    (hX : ((cubeWallGraph ι (ZMod N)).induce (X : Set (ι → ZMod N))).Connected) :
    ∃ n : ℕ, torusTreeLengthIn cubeSkeleton N X = n ∧
      IsLeast {k : ℕ | ∃ (S : Finset (ι → ZMod N)) (E : Finset ((ι → ZMod N) × ι)),
        ((∀ e ∈ E, e.1 ∈ S ∧ e.1 + Pi.single e.2 1 ∈ S) ∧
          ((SimpleGraph.fromRel fun u w : ι → ZMod N =>
            ∃ e ∈ E, e.1 = u ∧ e.1 + Pi.single e.2 1 = w).induce
              (S : Set (ι → ZMod N))).Connected ∧
          (∀ e ∈ E, ∃ c ∈ X, (∀ i, e.1 i = c i ∨ e.1 i = c i + 1) ∧ e.1 e.2 = c e.2) ∧
          ∀ c ∈ X, ∃ v ∈ S, ∀ i, v i = c i ∨ v i = c i + 1) ∧ E.card = k} n := by
  classical
  have hXne : X.Nonempty := by
    obtain ⟨x, hx⟩ := hX.induce_nonempty
    exact ⟨x, hx⟩
  have heq := torusTreeLengthIn_cubeSkeleton_eq_iInf (N := N) hXne
  have hex : ∃ k : ℕ, ∃ (S : Finset (ι → ZMod N)) (E : Finset ((ι → ZMod N) × ι)),
      ((∀ e ∈ E, e.1 ∈ S ∧ e.1 + Pi.single e.2 1 ∈ S) ∧
        ((SimpleGraph.fromRel fun u w : ι → ZMod N =>
          ∃ e ∈ E, e.1 = u ∧ e.1 + Pi.single e.2 1 = w).induce
            (S : Set (ι → ZMod N))).Connected ∧
        (∀ e ∈ E, ∃ c ∈ X, (∀ i, e.1 i = c i ∨ e.1 i = c i + 1) ∧ e.1 e.2 = c e.2) ∧
        ∀ c ∈ X, ∃ v ∈ S, ∀ i, v i = c i ∨ v i = c i + 1) ∧ E.card = k := by
    by_contra hM
    have htop : torusTreeLengthIn cubeSkeleton N X = ⊤ := by
      rw [heq]
      exact le_antisymm le_top
        (le_iInf₂ fun S E => le_iInf fun h => absurd ⟨E.card, S, E, h, rfl⟩ hM)
    have h := torusTreeLengthIn_cubeSkeleton_add_one_le_card hX
    rw [htop, top_add, top_le_iff] at h
    exact ENNReal.natCast_ne_top _ h
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun k hk => Nat.find_min' hex hk⟩
  rw [heq]
  obtain ⟨S, E, h, hE⟩ := Nat.find_spec hex
  refine le_antisymm ((iInf₂_le S E).trans ((iInf_le _ h).trans_eq (by rw [hE])))
    (le_iInf₂ fun S' E' => le_iInf fun h' => ?_)
  exact_mod_cast Nat.find_min' hex ⟨S', E', h', rfl⟩

/-! ### The domain count and the family sum for the edge size -/

omit [DecidableEq ι] in
/-- **The edge size dominates Bałaban's size**: the 1-skeleton of a cube lies in the cube
(`torusTreeLengthIn_mono`). Every bound in `e^{-κ d}` therefore holds in `e^{-κ d_j}`. -/
theorem torusTreeLength_le_torusTreeLengthIn_cubeSkeleton [Fintype ι] (N : ℕ)
    (X : Finset (ι → ZMod N)) : torusTreeLength N X ≤ torusTreeLengthIn cubeSkeleton N X :=
  torusTreeLengthIn_mono cubeSkeleton_subset_unitCube N X

/-- The torus volume bound in real numbers for a wall-connected `X`, whose edge size is finite:
`#X ≤ 3ᵈ (d_j(X) + 1)`. -/
theorem card_le_three_pow_mul_toReal_torusTreeLengthIn_cubeSkeleton_add_one [Fintype ι]
    {X : Finset (ι → ZMod N)}
    (hX : ((cubeWallGraph ι (ZMod N)).induce (X : Set (ι → ZMod N))).Connected) :
    (X.card : ℝ) ≤
      3 ^ Fintype.card ι * ((torusTreeLengthIn cubeSkeleton N X).toReal + 1) := by
  have htop : torusTreeLengthIn cubeSkeleton N X ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top X.card)
      (le_self_add.trans (torusTreeLengthIn_cubeSkeleton_add_one_le_card hX))
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
    (ENNReal.add_ne_top.2 ⟨htop, ENNReal.one_ne_top⟩))
    (card_le_three_pow_mul_torusTreeLengthIn_add_one (N := N) cubeSkeleton X)
  simpa [ENNReal.toReal_mul, ENNReal.toReal_add htop ENNReal.one_ne_top] using h

/-- **The domain count for the edge size is summable**: for every `N`, the wall-connected sets
`X ∋ x` of cubes of `(ℤ/N)ᵈ`, weighted by `exp (-κ d_j(X))`, form a summable family for
`κ ≥ κ(d) = 5ᵈ (2 log 2d + 1)`. -/
theorem summable_exp_neg_mul_torusTreeLengthIn_cubeSkeleton {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d → ZMod N) {κ : ℝ} (hκ : 5 ^ d * (2 * Real.log (2 * d) + 1) ≤ κ) :
    Summable fun X : {X : Finset (Fin d → ZMod N) // x ∈ X ∧
        ((cubeWallGraph (Fin d) (ZMod N)).induce
          (X : Set (Fin d → ZMod N))).Connected} =>
      Real.exp (-κ * (torusTreeLengthIn cubeSkeleton N X.1).toReal) := by
  have hcast : ((2 * d : ℕ) : ℝ) = 2 * d := by norm_cast
  refine SimpleGraph.summable_exp_neg_mul_of_card_le (Δ := 2 * d) (c := 5 ^ d) (by omega)
    (fun v => (degree_addCayley_range_single_le v).trans_eq (by rw [Fintype.card_fin])) x
    (fun X => (torusTreeLengthIn cubeSkeleton N X).toReal)
    (fun _ _ _ => ENNReal.toReal_nonneg) (fun X _ hX => ?_) (by rwa [hcast])
  refine (card_le_three_pow_mul_toReal_torusTreeLengthIn_cubeSkeleton_add_one hX).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
    (add_nonneg ENNReal.toReal_nonneg zero_le_one)

/-- **The domain count for the edge size**, with the constants of `ℤᵈ` and no condition on `N`:
for `κ ≥ κ(d) = 5ᵈ (2 log 2d + 1)`,
`∑_{X ∋ x wall-connected} exp (-κ d_j(X)) ≤ e^{κ(d)} / (4 d² (e - 1))`. -/
theorem tsum_exp_neg_mul_torusTreeLengthIn_cubeSkeleton_le {d : ℕ} (hd : 1 ≤ d)
    (x : Fin d → ZMod N) {κ : ℝ} (hκ : 5 ^ d * (2 * Real.log (2 * d) + 1) ≤ κ) :
    ∑' X : {X : Finset (Fin d → ZMod N) // x ∈ X ∧
        ((cubeWallGraph (Fin d) (ZMod N)).induce
          (X : Set (Fin d → ZMod N))).Connected},
      Real.exp (-κ * (torusTreeLengthIn cubeSkeleton N X.1).toReal) ≤
      Real.exp (5 ^ d * (2 * Real.log (2 * d) + 1)) / (4 * d ^ 2 * (Real.exp 1 - 1)) := by
  refine SimpleGraph.tsum_exp_neg_mul_le_of_card_le_five_pow hd x
    (fun X => (torusTreeLengthIn cubeSkeleton N X).toReal)
    (fun _ _ _ => ENNReal.toReal_nonneg) (fun X _ hX => ?_) hκ
  refine (card_le_three_pow_mul_toReal_torusTreeLengthIn_cubeSkeleton_add_one hX).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
    (add_nonneg ENNReal.toReal_nonneg zero_le_one)

/-- **The family sum for the edge size** (CMP 116 (2.29) for `d_j`), with the constants of
`sum_cover_prod_exp_neg_mul_torusTreeLength_le_one` and no condition on `N`: for a finite family
`𝒞` of wall-connected sets of torus cubes and every `Y₀`, `∑_D ∏_{Y ∈ D} α e^{-κ d_j(Y)} ≤ 1`
over the subfamilies `D ⊆ 𝒞` with union `Y₀`. -/
theorem sum_cover_prod_exp_neg_mul_torusTreeLengthIn_cubeSkeleton_le_one [Fintype ι]
    [Nonempty ι] {𝒞 : Finset (Finset (ι → ZMod N))}
    (h𝒞 : ∀ Y ∈ 𝒞, ((cubeWallGraph ι (ZMod N)).induce
      (Y : Set (ι → ZMod N))).Connected) {α κ : ℝ} (hα₀ : 0 ≤ α)
    (hα : α ≤ Real.exp (-3 ^ Fintype.card ι *
      (Real.exp (3 ^ Fintype.card ι * (2 * Real.log (2 * Fintype.card ι) + 1)) /
        (4 * Fintype.card ι ^ 2 * (Real.exp 1 - 1)))))
    (hκ₀ : 2 * (3 ^ Fintype.card ι * (2 * Real.log (2 * Fintype.card ι) + 1)) ≤ κ)
    (hκ : 2 * 3 ^ Fintype.card ι *
      (Real.exp (3 ^ Fintype.card ι * (2 * Real.log (2 * Fintype.card ι) + 1)) /
        (4 * Fintype.card ι ^ 2 * (Real.exp 1 - 1))) ≤ κ)
    (Y₀ : Finset (ι → ZMod N)) :
    ∑ D ∈ 𝒞.powerset with D.biUnion id = Y₀, ∏ Y ∈ D,
      α * Real.exp (-κ * (torusTreeLengthIn cubeSkeleton N Y).toReal) ≤ 1 := by
  have hcast : ((2 * Fintype.card ι : ℕ) : ℝ) = 2 * Fintype.card ι := by push_cast; ring
  have hsq : ((2 : ℝ) * Fintype.card ι) ^ 2 = 4 * Fintype.card ι ^ 2 := by ring
  refine SimpleGraph.sum_cover_prod_exp_neg_mul_le_one (Δ := 2 * Fintype.card ι)
    (c := 3 ^ Fintype.card ι) (by have := Fintype.card_pos (α := ι); omega)
    (fun v => degree_addCayley_range_single_le v) h𝒞
    (fun Y => (torusTreeLengthIn cubeSkeleton N Y).toReal) (fun _ _ => ENNReal.toReal_nonneg)
    (fun Y hY => card_le_three_pow_mul_toReal_torusTreeLengthIn_cubeSkeleton_add_one (h𝒞 Y hY))
    hα₀ ?_ ?_ ?_ Y₀
  · rwa [hcast, hsq]
  · rwa [hcast]
  · rwa [hcast, hsq]

end EuclideanSpace
