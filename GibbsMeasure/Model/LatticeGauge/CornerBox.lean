/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LocalGreen

/-!
# The covariant Laplacian of a small field on one box is bounded below

Let `c` be a site of the torus `(ℤ/n)^ι` (`d = #ι` directions) and `ℓ ≤ n` (no divisibility).
The box of side `ℓ` with corner `c` is the set of sites `c + i`, `i : ι → Fin ℓ`; a matter field
`φ` takes values in a complex Hilbert space `H` and is transported by a gauge field `U` with
values in the unitaries of `H →L[ℂ] H`. Only the plaquettes of the box enter: in a multiscale
setting different boxes carry different plaquette bounds `δ`.

**Objects.**
* `cornerBoxSite c i`: the site `c + i` of the box; `cornerBoxTransport o U c i`: the transport
  along the axial contour (order `o`) from the corner `c` to it.
* `LatticePlaquette.InCornerBox p c ℓ`: the plaquette `p` lies in the box, i.e. its lowest
  vertex is `c + j` with `j dir1 + 1 < ℓ` and `j dir2 + 1 < ℓ`.
* `covariantCornerBoxEnergy U c ℓ φ`: the covariant energy `∑ ‖U(x, μ) φ (x + e μ) - φ x‖ ^ 2`
  of the bonds of the box, both ends in the box; it is gauge invariant
  (`covariantCornerBoxEnergy_gaugeTransform`).

**Results.**
* `norm_pathHolonomy_sub_one_le`: a transport along `m` links each within `η` of `1` is within
  `m η` of `1`; `norm_pathHolonomy_sub_one_le_sum`: within the sum of the link defects, and
  for every representation into the unit ball of a normed ring
  (`norm_map_pathHolonomy_sub_one_le_sum`); `norm_apply_pathEnd_sub_le`: the flat counterpart, a
  function whose change across every traversed link is at most `η` changes by at most `|w| η`
  along the path.
* `norm_pathHolonomy_cons_sub_append_le_of_forall_take`: **localized discrete Stokes**. If
  exchanging a step `a` with the `k`-th letter of a word `w`, at the site reached by the first
  `k` letters, changes the transport by at most `δ` for every `k`, then moving `a` past `w`
  changes it by at most `|w| δ`. Exchanging two forward steps costs exactly the deviation of the
  square they span (`norm_pathHolonomy_pair_true_sub`).
* `exists_cornerBoxAxialGauge`: for `ℓ ≤ n`, every gauge field is gauge equivalent, by a
  transformation equal to `1` at `c`, to one whose transports from `c` to all sites of the box
  are `1`.
* `norm_sub_one_le_of_cornerBoxTransport_eq_one`: in that gauge, if every plaquette **of the
  box** is within `δ` of `1`, every link of the box is within `d ℓ δ` of `1`.
* `mul_sum_norm_sq_le_covariantCornerBoxEnergy`: **the lower bound on one box**. For `a ≥ 0`,
  `0 < θ ≤ 1`, `ℓ ≤ n` and every plaquette of the box within `δ` of `1`,

    `((1 - θ) min (2 / d, a) - (θ⁻¹ - 1) d ^ 3 (ℓ ^ 2 δ) ^ 2) ∑_{x ∈ box} ‖φ x‖ ^ 2`
      `≤ ℓ ^ 2 covariantCornerBoxEnergy U c ℓ φ + a ℓ^{-d} ‖∑_{x ∈ box} T(x) φ x‖ ^ 2`,

  `T(x)` the transport from the corner. The constant is that of
  `mul_sum_norm_sq_le_covariantInnerBlockEnergy`, whose plaquette hypothesis is global. Proof:
  pass to the axial gauge of the box; bound the links by the previous item; compare with the
  free energy; conclude by the Poincaré inequality of the box
  (`sum_norm_sub_mean_sq_le_boxEnergy`) and Pythagoras for the mean.

## References

* T. Bałaban, *Regularity and decay of lattice Green's functions*, Comm. Math. Phys. 89 (1983),
  (1.8), (2.27)–(2.28): the lower bound `-Δ^{η}_{A,Ω} + a P(A) ≥ γ₀` on a cube of a regular field.
-/

@[expose] public section

open Finset Function

namespace LatticeGauge

/-! ### Moving a step past a word, with the swaps along the way -/

section Swap

variable {X ι A : Type*} [AddCommGroup X] [CStarAlgebra A] {e : ι → X}
  {U : LatticeLink X ι → unitary A}

/-- **Moving one step past a word, localized**: if exchanging the step `a` with the `k`-th
letter of `w`, at the site reached by the first `k` letters, changes the transport by at most
`δ`, then moving `a` past `w` changes it by at most `|w| δ`. -/
theorem norm_pathHolonomy_cons_sub_append_le_of_forall_take {δ : ℝ} (a : ι × Bool)
    (w : List (ι × Bool)) (x : X)
    (h : ∀ (k : ℕ) (hk : k < w.length),
      ‖((pathHolonomy e U (pathEnd e x (w.take k)) [a, w[k]] : unitary A) : A) -
        pathHolonomy e U (pathEnd e x (w.take k)) [w[k], a]‖ ≤ δ) :
    ‖((pathHolonomy e U x (a :: w) : unitary A) : A) - pathHolonomy e U x (w ++ [a])‖ ≤
      w.length * δ := by
  induction w generalizing x with
  | nil => simp
  | cons b w ih =>
    have h₁ : ‖((pathHolonomy e U x (a :: b :: w) : unitary A) : A) -
        pathHolonomy e U x (b :: a :: w)‖ ≤ δ := by
      have hend : pathEnd e x [a, b] = pathEnd e x [b, a] :=
        pathEnd_eq_of_perm (List.Perm.swap b a []) x
      rw [show a :: b :: w = [a, b] ++ w from rfl, show b :: a :: w = [b, a] ++ w from rfl,
        pathHolonomy_append, pathHolonomy_append, ← hend]
      have h' := CStarRing.norm_coe_unitary_mul_mul_sub 1
        (pathHolonomy e U (pathEnd e x [a, b]) w) (pathHolonomy e U x [a, b])
        (pathHolonomy e U x [b, a])
      simp only [one_mul] at h'
      rw [h']
      have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero, List.take_zero, pathEnd_nil] at h0
      exact h0
    have h₂ : ‖((pathHolonomy e U x (b :: a :: w) : unitary A) : A) -
        pathHolonomy e U x (b :: (w ++ [a]))‖ ≤ w.length * δ := by
      rw [pathHolonomy_cons U x b (a :: w), pathHolonomy_cons U x b (w ++ [a])]
      have h' := CStarRing.norm_coe_unitary_mul_mul_sub (stepTransport e U x b) 1
        (pathHolonomy e U (stepTarget e x b) (a :: w))
        (pathHolonomy e U (stepTarget e x b) (w ++ [a]))
      simp only [mul_one] at h'
      rw [h']
      refine ih _ fun k hk ↦ ?_
      have hk' := h (k + 1) (by simp [hk])
      simp only [List.getElem_cons_succ, List.take_succ_cons, pathEnd_cons] at hk'
      exact hk'
    calc ‖((pathHolonomy e U x (a :: b :: w) : unitary A) : A) -
          pathHolonomy e U x (b :: w ++ [a])‖
        ≤ δ + w.length * δ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
      _ = (b :: w).length * δ := by simp only [List.length_cons]; push_cast; ring

/-- Exchanging two forward steps changes the transport by the deviation of the square they
span. -/
theorem norm_pathHolonomy_pair_true_sub (x : X) (α β : ι) :
    ‖((pathHolonomy e U x [(α, true), (β, true)] : unitary A) : A) -
        pathHolonomy e U x [(β, true), (α, true)]‖ =
      ‖((squareHolonomy e U x α β : unitary A) : A) - 1‖ := by
  rw [CStarRing.norm_coe_unitary_sub]
  congr 3
  simp [squareHolonomy, stepTransport, stepTarget, mul_assoc]

/-- **A transport along links close to `1` is close to `1`**: if every link traversed by the
path is within `η` of `1`, the transport is within `|w| η` of `1`. -/
theorem norm_pathHolonomy_sub_one_le {η : ℝ} {x : X} {w : List (ι × Bool)}
    (h : ∀ l ∈ pathLinks e x w, ‖((U l : unitary A) : A) - 1‖ ≤ η) :
    ‖((pathHolonomy e U x w : unitary A) : A) - 1‖ ≤ w.length * η := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    simp only [pathLinks_cons, List.mem_cons, forall_eq_or_imp] at h
    have h1 : ‖((stepTransport e U x s : unitary A) : A) - 1‖ ≤ η := by
      obtain ⟨μ, _ | _⟩ := s
      · simp only [stepTransport, stepLink, Bool.false_eq_true, ite_false] at h ⊢
        rw [CStarRing.norm_coe_unitary_inv_sub_one]
        exact h.1
      · simpa [stepTransport, stepLink] using h.1
    have h2 := CStarRing.norm_coe_unitary_mul_mul_sub_one_le (stepTransport e U x s)
      (pathHolonomy e U (stepTarget e x s) w) 1
    simp only [mul_one, OneMemClass.coe_one, sub_self, norm_zero, add_zero] at h2
    rw [pathHolonomy_cons]
    calc _ ≤ _ := h2
      _ ≤ η + w.length * η := add_le_add h1 (ih h.2)
      _ = (s :: w).length * η := by simp only [List.length_cons]; push_cast; ring

end Swap

/-! ### Transport under a contractive representation -/

section Representation

variable {X ι G R : Type*} [AddGroup X] [Group G] [NormedRing R] {e : ι → X}

/-- **Transport along a path under a contractive representation**: if `ρ : G →* R` takes values in
the closed unit ball of a normed ring (an isometric representation on a Banach space, or the
inclusion of the unitaries of a C⋆-algebra), then along every word `w` from `x`
`‖ρ(transport) - 1‖ ≤ ∑_{l ∈ pathLinks e x w} ‖ρ(U l) - 1‖`. A backward step costs the same as a
forward one: `ρ(g⁻¹) - 1 = ρ(g⁻¹) (1 - ρ g)`. -/
theorem norm_map_pathHolonomy_sub_one_le_sum (ρ : G →* R) (hρ : ∀ g, ‖ρ g‖ ≤ 1)
    (U : LatticeLink X ι → G) (x : X) (w : List (ι × Bool)) :
    ‖ρ (pathHolonomy e U x w) - 1‖ ≤ ((pathLinks e x w).map fun l ↦ ‖ρ (U l) - 1‖).sum := by
  have hstep (y : X) (s : ι × Bool) :
      ‖ρ (stepTransport e U y s) - 1‖ ≤ ‖ρ (U (stepLink e y s)) - 1‖ := by
    obtain ⟨μ, _ | _⟩ := s
    · simp only [stepTransport, stepLink, Bool.false_eq_true, ite_false]
      have hg : ρ (U ⟨y - e μ, μ⟩)⁻¹ - 1 =
          ρ (U ⟨y - e μ, μ⟩)⁻¹ * (1 - ρ (U ⟨y - e μ, μ⟩)) := by
        rw [mul_sub, mul_one, ← map_mul, inv_mul_cancel, map_one]
      rw [hg, norm_sub_rev (ρ (U ⟨y - e μ, μ⟩)) 1]
      exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hρ _))
    · simp [stepTransport, stepLink]
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathHolonomy_cons, pathLinks_cons, List.map_cons, List.sum_cons, map_mul]
    have hsplit : ρ (stepTransport e U x s) * ρ (pathHolonomy e U (stepTarget e x s) w) - 1 =
        ρ (stepTransport e U x s) * (ρ (pathHolonomy e U (stepTarget e x s) w) - 1) +
          (ρ (stepTransport e U x s) - 1) := by
      rw [mul_sub, mul_one, sub_add_sub_cancel]
    have h1 := hstep x s
    have h2 : ‖ρ (stepTransport e U x s) * (ρ (pathHolonomy e U (stepTarget e x s) w) - 1)‖ ≤
        ((pathLinks e (stepTarget e x s) w).map fun l ↦ ‖ρ (U l) - 1‖).sum :=
      (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hρ _)).trans (ih _))
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)

/-- **A transport is within the sum of its link defects of `1`**: for a gauge field with values in
the unitaries of a C⋆-algebra and every word `w` from `x`,
`‖transport - 1‖ ≤ ∑_{l ∈ pathLinks e x w} ‖U l - 1‖` (`norm_map_pathHolonomy_sub_one_le_sum` at the
inclusion of the unitaries). It refines `norm_pathHolonomy_sub_one_le`. -/
theorem norm_pathHolonomy_sub_one_le_sum {A : Type*} [CStarAlgebra A]
    (U : LatticeLink X ι → unitary A) (x : X) (w : List (ι × Bool)) :
    ‖((pathHolonomy e U x w : unitary A) : A) - 1‖ ≤
      ((pathLinks e x w).map fun l ↦ ‖((U l : unitary A) : A) - 1‖).sum :=
  norm_map_pathHolonomy_sub_one_le_sum (unitary A).subtype (fun g ↦ by
    change ‖(g : A)‖ ≤ 1
    rcases subsingleton_or_nontrivial A with hA | hA
    · rw [Subsingleton.elim (g : A) 0, norm_zero]
      exact zero_le_one
    · exact (CStarRing.norm_coe_unitary g).le) U x w

/-- **A function changes along a path by at most its changes across the traversed links**: for
`g : X → E` into a seminormed additive group, if `‖g (l.site + e l.dir) - g l.site‖ ≤ η` on every
link `l` traversed by the word `w` from `x`, then `‖g (pathEnd e x w) - g x‖ ≤ |w| η`. Only the
traversed links are read (a backward step reads its link in the forward direction); this is the
flat counterpart of `norm_pathHolonomy_sub_one_le`. -/
theorem norm_apply_pathEnd_sub_le {E : Type*} [SeminormedAddGroup E] {g : X → E} {η : ℝ}
    {x : X} {w : List (ι × Bool)}
    (h : ∀ l ∈ pathLinks e x w, ‖g (l.site + e l.dir) - g l.site‖ ≤ η) :
    ‖g (pathEnd e x w) - g x‖ ≤ w.length * η := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    simp only [pathLinks_cons, List.mem_cons, forall_eq_or_imp] at h
    have h1 : ‖g (stepTarget e x s) - g x‖ ≤ η := by
      obtain ⟨μ, _ | _⟩ := s
      · simp only [stepTarget, stepLink, Bool.false_eq_true, ite_false, sub_add_cancel] at h ⊢
        rw [norm_sub_rev]
        exact h.1
      · simpa [stepTarget, stepLink] using h.1
    rw [pathEnd_cons, List.length_cons, Nat.cast_succ]
    calc _ ≤ ‖g (pathEnd e (stepTarget e x s) w) - g (stepTarget e x s)‖ +
          ‖g (stepTarget e x s) - g x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ w.length * η + η := add_le_add (ih h.2) h1
      _ = _ := by ring

end Representation

/-! ### The box with a corner -/

section CornerBox

variable {ι : Type*} [DecidableEq ι] {n : ℕ}

/-- The site `c + i` of the box of side `ℓ` with corner `c` of the torus `(ℤ/n)^ι`. -/
def cornerBoxSite (c : ι → ZMod n) {ℓ : ℕ} (i : ι → Fin ℓ) : ι → ZMod n :=
  fun μ ↦ c μ + ((i μ : ℕ) : ZMod n)

/-- The transport along the axial contour (in the order `o`) from the corner `c` of the box to
its site `cornerBoxSite c i`. -/
def cornerBoxTransport {G : Type*} [Group G] (o : List ι) (U : LatticeLink (ι → ZMod n) ι → G)
    (c : ι → ZMod n) {ℓ : ℕ} (i : ι → Fin ℓ) : G :=
  pathHolonomy (Pi.single · 1) U c (axialWord o fun μ ↦ ((i μ : ℕ) : ℤ))

/-- A plaquette **lies in the box** of side `ℓ` with corner `c`: its lowest vertex is
`cornerBoxSite c j` with `j dir1 + 1 < ℓ` and `j dir2 + 1 < ℓ`, so that its four vertices are
sites of the box. -/
def LatticePlaquette.InCornerBox [LT ι] (p : LatticePlaquette (ι → ZMod n) ι) (c : ι → ZMod n)
    (ℓ : ℕ) : Prop :=
  ∃ j : ι → Fin ℓ, cornerBoxSite c j = p.site ∧ (j p.dir1 : ℕ) + 1 < ℓ ∧ (j p.dir2 : ℕ) + 1 < ℓ

/-- A step inside the box. -/
theorem cornerBoxSite_update (c : ι → ZMod n) {ℓ : ℕ} (i : ι → Fin ℓ) {μ : ι}
    (h : (i μ : ℕ) + 1 < ℓ) :
    cornerBoxSite c (update i μ ⟨i μ + 1, h⟩) = cornerBoxSite c i + Pi.single μ 1 := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [cornerBoxSite, update_self, Pi.add_apply, Pi.single_eq_same]
    push_cast
    ring
  · simp [cornerBoxSite, hν]

/-- The coordinates of the end of a path on `ι → R` with the unit steps: the start plus the
number of forward steps minus the number of backward steps along each direction. -/
theorem pathEnd_single_apply_eq_count {R : Type*} [AddCommGroupWithOne R] (x : ι → R)
    (w : List (ι × Bool)) (κ : ι) :
    pathEnd (Pi.single · 1) x w κ = x κ + (w.count (κ, true) : R) - w.count (κ, false) := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathEnd_cons, ih]
    obtain ⟨α, _ | _⟩ := s <;> by_cases hα : α = κ
    · subst hα
      simp [stepTarget]
      abel
    · simp [stepTarget, hα]
    · subst hα
      simp [stepTarget]
      abel
    · simp [stepTarget, hα]

omit [DecidableEq ι] in
/-- The axial word with a nonnegative offset `k` takes `k μ` forward steps along each `μ`. -/
theorem axialWord_natCast (o : List ι) (k : ι → ℕ) :
    axialWord o (fun μ ↦ (k μ : ℤ)) = o.flatMap fun μ ↦ List.replicate (k μ) (μ, true) := by
  simp [axialWord]

/-- The axial word with a nonnegative offset `k` in an order without repetition takes at most
`k κ` forward steps along `κ`. -/
theorem count_true_axialWord_natCast_le {o : List ι} (ho : o.Nodup) (k : ι → ℕ) (κ : ι) :
    (axialWord o fun μ ↦ (k μ : ℤ)).count (κ, true) ≤ k κ := by
  induction o with
  | nil => simp [axialWord]
  | cons ν o ih =>
    rw [axialWord_natCast] at ih ⊢
    rw [List.flatMap_cons, List.count_append, List.count_replicate]
    by_cases hν : ν = κ
    · subst hν
      have h0 : (o.flatMap fun μ ↦ List.replicate (k μ) (μ, true)).count (ν, true) = 0 := by
        rw [List.count_eq_zero]
        simp only [List.mem_flatMap, List.mem_replicate, not_exists, not_and]
        rintro μ hμ - h
        exact (List.nodup_cons.1 ho).1 ((Prod.mk.inj h).1 ▸ hμ)
      simp [h0]
    · simpa [hν] using ih (List.nodup_cons.1 ho).2

/-- The axial word with a nonnegative offset takes no backward step. -/
theorem count_false_axialWord_natCast (o : List ι) (k : ι → ℕ) (κ : ι) :
    (axialWord o fun μ ↦ (k μ : ℤ)).count (κ, false) = 0 := by
  rw [List.count_eq_zero, mem_axialWord]
  simp

/-- The axial contour from the corner to `cornerBoxSite c i` ends there. -/
theorem pathEnd_cornerBoxTransport [Finite ι] {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (c : ι → ZMod n) {ℓ : ℕ} (i : ι → Fin ℓ) :
    pathEnd (Pi.single · 1) c (axialWord o fun μ ↦ ((i μ : ℕ) : ℤ)) = cornerBoxSite c i := by
  have := Fintype.ofFinite ι
  rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
  funext μ
  simp [cornerBoxSite]

/-- **Gauge covariance of the corner transport**: it is conjugated by the frames at the corner
and at the site. -/
theorem cornerBoxTransport_gaugeTransform [Finite ι] {G : Type*} [Group G] {o : List ι}
    (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (u : (ι → ZMod n) → G) (U : LatticeLink (ι → ZMod n) ι → G)
    (c : ι → ZMod n) {ℓ : ℕ} (i : ι → Fin ℓ) :
    cornerBoxTransport o
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c i =
      u c * cornerBoxTransport o U c i * (u (cornerBoxSite c i))⁻¹ := by
  rw [cornerBoxTransport, pathHolonomy_gaugeTransform, pathEnd_cornerBoxTransport ho ho']
  rfl

/-- **The axial gauge of a box.** If `ℓ ≤ n`, every gauge field is gauge equivalent, by a
transformation equal to `1` at the corner `c`, to one whose transport along the axial contour
from `c` to every site of the box of side `ℓ` is `1`. -/
theorem exists_cornerBoxAxialGauge [Finite ι] [NeZero n] {G : Type*} [Group G] {o : List ι}
    (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ℓ : ℕ} (hℓ : ℓ ≤ n) (c : ι → ZMod n)
    (U : LatticeLink (ι → ZMod n) ι → G) :
    ∃ u : (ι → ZMod n) → G, u c = 1 ∧ ∀ i : ι → Fin ℓ,
      cornerBoxTransport o
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c i = 1 := by
  have := Fintype.ofFinite ι
  obtain ⟨u, hu₁, hu⟩ := exists_gaugeTransform_pathHolonomy_eq_one (Pi.single · 1) (fun _ ↦ c)
    (fun x ↦ axialWord o fun μ ↦ (((x μ - c μ).val : ℕ) : ℤ))
    (fun x ↦ by
      rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
      funext μ
      simp)
    (fun x ↦ by
      have h0 : (fun μ ↦ (((c μ - c μ).val : ℕ) : ℤ)) = 0 := by
        funext μ
        simp
      simp only [h0, axialWord_zero]) U
  refine ⟨u, hu₁ c, fun i ↦ ?_⟩
  have h := hu (cornerBoxSite c i)
  have hw : (fun μ ↦ (((cornerBoxSite c i μ - c μ).val : ℕ) : ℤ)) = fun μ ↦ ((i μ : ℕ) : ℤ) := by
    funext μ
    simp only [cornerBoxSite, add_sub_cancel_left]
    rw [ZMod.val_natCast_of_lt ((i μ).2.trans_le hℓ)]
  simp only [hw] at h
  exact h

variable [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
/-- A square of the box is within `δ` of `1` if the plaquettes of the box are. -/
theorem norm_squareHolonomy_cornerBoxSite_sub_one_le {A : Type*} [CStarAlgebra A] {ℓ : ℕ}
    {c : ι → ZMod n} {U : LatticeLink (ι → ZMod n) ι → unitary A} {δ : ℝ}
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.InCornerBox c ℓ →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (j : ι → Fin ℓ) {α β : ι} (hα : (j α : ℕ) + 1 < ℓ) (hβ : (j β : ℕ) + 1 < ℓ) (hαβ : α ≠ β) :
    ‖((squareHolonomy (Pi.single · 1) U (cornerBoxSite c j) α β : unitary A) : A) - 1‖ ≤ δ := by
  rcases hαβ.lt_or_gt with h | h
  · exact hU ⟨cornerBoxSite c j, α, β, h⟩ ⟨j, rfl, hα, hβ⟩
  · rw [squareHolonomy_swap, CStarRing.norm_coe_unitary_inv_sub_one]
    exact hU ⟨cornerBoxSite c j, β, α, h⟩ ⟨j, rfl, hβ, hα⟩

/-- **Links of the box in its axial gauge.** If the transport along the axial contour from the
corner to every site of the box is `1` and every plaquette of the box is within `δ` of `1`, then
every link of the box is within `d ℓ δ` of `1`. -/
theorem norm_sub_one_le_of_cornerBoxTransport_eq_one {A : Type*} [CStarAlgebra A] {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ℓ : ℕ} {c : ι → ZMod n}
    {U : LatticeLink (ι → ZMod n) ι → unitary A} {δ : ℝ}
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.InCornerBox c ℓ →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ) (hδ : 0 ≤ δ)
    (hT : ∀ i : ι → Fin ℓ, cornerBoxTransport o U c i = 1) (i : ι → Fin ℓ) {μ : ι}
    (h : (i μ : ℕ) + 1 < ℓ) :
    ‖((U ⟨cornerBoxSite c i, μ⟩ : unitary A) : A) - 1‖ ≤ Fintype.card ι * ℓ * δ := by
  set e : ι → ι → ZMod n := (Pi.single · 1)
  set x := cornerBoxSite c i
  set i' := update i μ ⟨i μ + 1, h⟩
  set m : ι → ℤ := fun ν ↦ ((i ν : ℕ) : ℤ)
  have hm' : (fun ν ↦ ((i' ν : ℕ) : ℤ)) = m + Pi.single μ (1 : ℤ) := by
    funext ν
    by_cases hν : ν = μ
    · subst hν
      simp [i', m]
    · simp [i', m, hν]
  have hTx : pathHolonomy e U c (axialWord o m) = 1 := hT i
  have hTx' : pathHolonomy e U c (axialWord o (m + Pi.single μ (1 : ℤ))) = 1 := by
    have := hT i'
    rwa [cornerBoxTransport, hm'] at this
  have hend : pathEnd e c (axialWord o m) = x := pathEnd_cornerBoxTransport ho ho' c i
  have hlink : pathHolonomy e U c (axialWord o m ++ [(μ, true)]) = U ⟨x, μ⟩ := by
    rw [pathHolonomy_append, hTx, one_mul, hend, pathHolonomy_singleton]
    rfl
  have hcountF : ∀ κ, (axialWord o m).count (κ, true) ≤ i κ :=
    fun κ ↦ count_true_axialWord_natCast_le ho (fun ν ↦ (i ν : ℕ)) κ
  have hfalseF : ∀ κ, (axialWord o m).count (κ, false) = 0 :=
    fun κ ↦ count_false_axialWord_natCast o (fun ν ↦ (i ν : ℕ)) κ
  obtain ⟨o₁, o₂, rfl⟩ := List.mem_iff_append.1 (ho' μ)
  have hμ : μ ∉ o₁ ++ o₂ := (List.nodup_cons.1 (List.nodup_middle.1 ho)).1
  have hμ₁ : ∀ ν ∈ o₁, m ν = (m + Pi.single μ (1 : ℤ) : ι → ℤ) ν := fun ν hν ↦ by
    have : ν ≠ μ := fun h ↦ hμ (h ▸ List.mem_append_left _ hν)
    simp [this]
  have hμ₂ : ∀ ν ∈ o₂, m ν = (m + Pi.single μ (1 : ℤ) : ι → ℤ) ν := fun ν hν ↦ by
    have : ν ≠ μ := fun h ↦ hμ (h ▸ List.mem_append_right _ hν)
    simp [this]
  set W₁ := axialWord o₁ m
  set W₂ := axialWord o₂ m
  set R := List.replicate (i μ : ℕ) (μ, true)
  have hsplit : ∀ m' : ι → ℤ, axialWord (o₁ ++ μ :: o₂) m' = axialWord o₁ m' ++
      (List.replicate (m' μ).natAbs (μ, decide (0 ≤ m' μ)) ++ axialWord o₂ m') := fun m' ↦ by
    rw [axialWord_append]
    rfl
  have hF : axialWord (o₁ ++ μ :: o₂) m = W₁ ++ R ++ W₂ := by
    rw [hsplit, List.append_assoc]
    simp [R, W₁, W₂, m]
  rw [hF] at hcountF hfalseF
  -- the contour to `x + e μ`: the step along `μ` comes before the directions after `μ`
  have hB : pathHolonomy e U c (W₁ ++ R ++ (μ, true) :: W₂) = 1 := by
    rw [← hTx', hsplit, ← axialWord_congr hμ₁, ← axialWord_congr hμ₂]
    have h1 : (m + Pi.single μ (1 : ℤ) : ι → ℤ) μ = ((i μ + 1 : ℕ) : ℤ) := by simp [m]
    rw [h1, Int.natAbs_natCast, show decide (0 ≤ ((i μ + 1 : ℕ) : ℤ)) = true from
      decide_eq_true (Int.natCast_nonneg _)]
    simp [R, W₁, W₂, List.replicate_succ']
  -- each swap of the step along `μ` with a later step is a plaquette of the box
  set y := pathEnd e c (W₁ ++ R)
  have hstep : ∀ (k : ℕ) (hk : k < W₂.length),
      ‖((pathHolonomy e U (pathEnd e y (W₂.take k)) [(μ, true), W₂[k]] : unitary A) : A) -
        pathHolonomy e U (pathEnd e y (W₂.take k)) [W₂[k], (μ, true)]‖ ≤ δ := by
    intro k hk
    have hb := mem_axialWord.1 (List.getElem_mem hk)
    obtain ⟨ν, hν⟩ : ∃ ν, W₂[k] = (ν, true) :=
      ⟨W₂[k].1, Prod.ext rfl (by simpa [m] using hb.2.2)⟩
    have hνo : ν ∈ o₂ := by
      have := hb.1
      rwa [hν] at this
    have hμν : μ ≠ ν := fun h ↦ hμ (h ▸ List.mem_append_right _ hνo)
    have hz : pathEnd e y (W₂.take k) = pathEnd e c (W₁ ++ R ++ W₂.take k) :=
      (pathEnd_append c _ _).symm
    have hQ : (W₁ ++ R ++ W₂.take k ++ [(ν, true)]).Sublist (W₁ ++ R ++ W₂) := by
      rw [← hν]
      simp only [List.append_assoc]
      rw [List.take_append_getElem hk]
      exact ((List.take_sublist _ _).append_left R).append_left W₁
    have hcount : ∀ κ, (W₁ ++ R ++ W₂.take k ++ [(ν, true)]).count (κ, true) ≤ i κ :=
      fun κ ↦ (hQ.count_le _).trans (hcountF κ)
    have hcountQ : ∀ κ, (W₁ ++ R ++ W₂.take k).count (κ, true) ≤ i κ :=
      fun κ ↦ ((List.sublist_append_left _ _).count_le _).trans (hcount κ)
    have hfalseQ : ∀ κ, (W₁ ++ R ++ W₂.take k).count (κ, false) = 0 := fun κ ↦
      Nat.eq_zero_of_le_zero ((((List.sublist_append_left _ _).trans hQ).count_le _).trans
        (hfalseF κ).le)
    let j : ι → Fin ℓ := fun κ ↦
      ⟨(W₁ ++ R ++ W₂.take k).count (κ, true), (hcountQ κ).trans_lt (i κ).2⟩
    have hzj : pathEnd e c (W₁ ++ R ++ W₂.take k) = cornerBoxSite c j := by
      funext κ
      rw [pathEnd_single_apply_eq_count, hfalseQ]
      simp [cornerBoxSite, j]
    have hjμ : (j μ : ℕ) + 1 < ℓ := by
      have := hcountQ μ
      simp only [j]
      omega
    have hjν : (j ν : ℕ) + 1 < ℓ := by
      have h1 := hcount ν
      have h2 := (i ν).2
      rw [List.count_append, List.count_singleton_self] at h1
      simp only [j]
      omega
    rw [hν, hz, hzj, norm_pathHolonomy_pair_true_sub]
    exact norm_squareHolonomy_cornerBoxSite_sub_one_le hU j hjμ hjν hμν
  have hA : ‖((pathHolonomy e U c (W₁ ++ R ++ W₂ ++ [(μ, true)]) : unitary A) : A) -
      ((pathHolonomy e U c (W₁ ++ R ++ (μ, true) :: W₂) : unitary A) : A)‖ ≤
        W₂.length * δ := by
    rw [List.append_assoc (W₁ ++ R) W₂, pathHolonomy_append U c (W₁ ++ R) (W₂ ++ [(μ, true)]),
      pathHolonomy_append U c (W₁ ++ R) ((μ, true) :: W₂), Submonoid.coe_mul, Submonoid.coe_mul,
      ← mul_sub, CStarRing.norm_coe_unitary_mul, norm_sub_rev]
    exact norm_pathHolonomy_cons_sub_append_le_of_forall_take _ _ _ hstep
  have hlen : (W₂.length : ℝ) ≤ Fintype.card ι * ℓ := by
    have h1 : W₂.length ≤ o₂.length * ℓ := by
      rw [length_axialWord]
      refine (List.sum_le_length_nsmul _ ℓ fun k hk ↦ ?_).trans_eq (by simp)
      obtain ⟨ν, -, rfl⟩ := List.mem_map.1 hk
      simp only [m, Int.natAbs_natCast]
      exact (i ν).2.le
    have h2 : o₂.length ≤ Fintype.card ι :=
      ((List.nodup_middle.1 ho).of_cons.sublist (List.sublist_append_right _ _)).length_le_card
    exact_mod_cast h1.trans (Nat.mul_le_mul_right ℓ h2)
  have heq : ((U ⟨x, μ⟩ : unitary A) : A) - 1 =
      ((pathHolonomy e U c (W₁ ++ R ++ W₂ ++ [(μ, true)]) : unitary A) : A) -
        ((pathHolonomy e U c (W₁ ++ R ++ (μ, true) :: W₂) : unitary A) : A) := by
    rw [← hF, hlink, hB]
    rfl
  rw [heq]
  exact hA.trans (mul_le_mul_of_nonneg_right hlen hδ)

end CornerBox

/-! ### The lower bound on a box -/

section LowerBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The covariant energy `∑ ‖U(x, μ) φ (x + e μ) - φ x‖ ^ 2` of the bonds `x → x + e μ` of the
box of side `ℓ` with corner `c`, both ends in the box. -/
noncomputable def covariantCornerBoxEnergy (U : LatticeLink (ι → ZMod n) ι → unitary (H →L[ℂ] H))
    (c : ι → ZMod n) (ℓ : ℕ) (φ : (ι → ZMod n) → H) : ℝ :=
  ∑ i : ι → Fin ℓ, ∑ μ, if h : (i μ : ℕ) + 1 < ℓ then
    ‖(U ⟨cornerBoxSite c i, μ⟩ : H →L[ℂ] H) (φ (cornerBoxSite c (update i μ ⟨i μ + 1, h⟩))) -
      φ (cornerBoxSite c i)‖ ^ 2 else 0

/-- **Gauge invariance of the covariant energy of a box.** -/
theorem covariantCornerBoxEnergy_gaugeTransform (u : (ι → ZMod n) → unitary (H →L[ℂ] H))
    (U : LatticeLink (ι → ZMod n) ι → unitary (H →L[ℂ] H)) (c : ι → ZMod n) (ℓ : ℕ)
    (φ : (ι → ZMod n) → H) :
    covariantCornerBoxEnergy (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) u U) c ℓ (fun x ↦ (u x : H →L[ℂ] H) (φ x)) =
      covariantCornerBoxEnergy U c ℓ φ := by
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun μ _ ↦ ?_
  split_ifs with h
  · congr 1
    rw [cornerBoxSite_update c i h]
    set x := cornerBoxSite c i
    have h' : ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ⟨x, μ⟩ :
        unitary (H →L[ℂ] H)) : H →L[ℂ] H) ((u (x + Pi.single μ 1) : H →L[ℂ] H)
          (φ (x + Pi.single μ 1))) - (u x : H →L[ℂ] H) (φ x) =
        (u x : H →L[ℂ] H) ((U ⟨x, μ⟩ : H →L[ℂ] H) (φ (x + Pi.single μ 1)) - φ x) := by
      simp only [gaugeTransform_apply, LatticeLink.target_mk, coe_unitary_mul_apply,
        coe_unitary_inv_apply_apply, map_sub]
    rw [h', Unitary.norm_map]
  · rfl

variable [LinearOrder ι]

/-- **The covariant Laplacian of a small field on a box is bounded below.** For `a ≥ 0`,
`0 < θ ≤ 1`, `ℓ ≤ n` and every plaquette of the box of side `ℓ` with corner `c` within `δ` of
`1`, `((1 - θ) min (2 / d, a) - (θ⁻¹ - 1) d ^ 3 (ℓ ^ 2 δ) ^ 2) ∑_{x ∈ box} ‖φ x‖ ^ 2` is at most
`ℓ ^ 2 covariantCornerBoxEnergy U c ℓ φ + a ℓ^{-d} ‖∑_{x ∈ box} T(x) φ x‖ ^ 2`, `T(x)` the
transport along the axial contour from the corner. -/
theorem mul_sum_norm_sq_le_covariantCornerBoxEnergy {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ ≤ n) (c : ι → ZMod n)
    {U : LatticeLink (ι → ZMod n) ι → unitary (H →L[ℂ] H)} {δ : ℝ}
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.InCornerBox c ℓ →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (H →L[ℂ] H)) : H →L[ℂ] H) - 1‖ ≤ δ)
    (hδ : 0 ≤ δ) {θ a : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ha : 0 ≤ a) (φ : (ι → ZMod n) → H) :
    ((1 - θ) * min (2 / (Fintype.card ι : ℝ)) a -
        (θ⁻¹ - 1) * (Fintype.card ι : ℝ) ^ 3 * (ℓ ^ 2 * δ) ^ 2) *
        ∑ i : ι → Fin ℓ, ‖φ (cornerBoxSite c i)‖ ^ 2 ≤
      ℓ ^ 2 * covariantCornerBoxEnergy U c ℓ φ +
        a * ((ℓ : ℝ) ^ Fintype.card ι)⁻¹ *
          ‖∑ i : ι → Fin ℓ, ((cornerBoxTransport o U c i : unitary (H →L[ℂ] H)) : H →L[ℂ] H)
            (φ (cornerBoxSite c i))‖ ^ 2 := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  have : NeZero n := ⟨by have := NeZero.pos ℓ; omega⟩
  obtain ⟨u, hu₁, hu⟩ := exists_cornerBoxAxialGauge ho ho' hℓ c U
  set U' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U
  set φ' : (ι → ZMod n) → H := fun x ↦ (u x : H →L[ℂ] H) (φ x)
  set d : ℝ := (Fintype.card ι : ℝ)
  set K : ℝ := d * ℓ * δ
  have hK : 0 ≤ K := by positivity
  -- gauge invariance
  have hE : covariantCornerBoxEnergy U' c ℓ φ' = covariantCornerBoxEnergy U c ℓ φ :=
    covariantCornerBoxEnergy_gaugeTransform u U c ℓ φ
  have hTu : ∀ i : ι → Fin ℓ, cornerBoxTransport o U c i = u (cornerBoxSite c i) := fun i ↦ by
    have h := hu i
    rw [cornerBoxTransport_gaugeTransform ho ho', hu₁, one_mul, mul_inv_eq_one] at h
    exact h
  set f : (ι → Fin ℓ) → H := fun i ↦ φ' (cornerBoxSite c i)
  have hP : ∑ i : ι → Fin ℓ, ((cornerBoxTransport o U c i : unitary (H →L[ℂ] H)) :
      H →L[ℂ] H) (φ (cornerBoxSite c i)) = ∑ i, f i :=
    sum_congr rfl fun i _ ↦ by rw [hTu]
  have hφ : ∑ i : ι → Fin ℓ, ‖φ (cornerBoxSite c i)‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 :=
    sum_congr rfl fun i _ ↦ by simp only [f, φ', Unitary.norm_map]
  -- the links of the box
  have hU' : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.InCornerBox c ℓ →
      ‖((plaquetteHolonomy (Pi.single · 1) U' p : unitary (H →L[ℂ] H)) : H →L[ℂ] H) - 1‖ ≤
        δ := fun p hp ↦ by
    have h := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one (u p.site)⁻¹
      (plaquetteHolonomy (Pi.single · 1) U p)
    rw [inv_inv] at h
    rw [plaquetteHolonomy_gaugeTransform, h]
    exact hU p hp
  have hlink : ∀ (i : ι → Fin ℓ) (μ : ι) (h : (i μ : ℕ) + 1 < ℓ),
      ‖((U' ⟨cornerBoxSite c i, μ⟩ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) - 1‖ ≤ K :=
    fun i μ h ↦ norm_sub_one_le_of_cornerBoxTransport_eq_one ho ho' hU' hδ hu i h
  clear_value φ' U'
  -- comparison with the free energy
  have hterm : ∀ (i : ι → Fin ℓ) (μ : ι), (1 - θ) * (if h : (i μ : ℕ) + 1 < ℓ then
      ‖f (update i μ ⟨i μ + 1, h⟩) - f i‖ ^ 2 else 0) - (θ⁻¹ - 1) * (K ^ 2 * ‖f i‖ ^ 2) ≤
      (if h : (i μ : ℕ) + 1 < ℓ then ‖((U' ⟨cornerBoxSite c i, μ⟩ : unitary (H →L[ℂ] H)) :
        H →L[ℂ] H) (f (update i μ ⟨i μ + 1, h⟩)) - f i‖ ^ 2 else 0) := fun i μ ↦ by
    have hθ' : 0 ≤ θ⁻¹ - 1 := by
      rw [sub_nonneg]
      exact one_le_inv₀ hθ |>.2 hθ1
    split_ifs with h
    · set v := f (update i μ ⟨i μ + 1, h⟩)
      set V := U' ⟨cornerBoxSite c i, μ⟩
      have h1 : ‖v - f i‖ ≤ ‖(V : H →L[ℂ] H) v - f i‖ + K * ‖f i‖ := by
        have e1 : ‖v - f i‖ = ‖(V : H →L[ℂ] H) v - (V : H →L[ℂ] H) (f i)‖ := by
          rw [← map_sub, Unitary.norm_map]
        have e2 : (V : H →L[ℂ] H) v - (V : H →L[ℂ] H) (f i) =
            ((V : H →L[ℂ] H) v - f i) - ((V : H →L[ℂ] H) - 1) (f i) := by
          simp only [sub_apply, one_apply_eq_self]
          abel
        rw [e1, e2]
        refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
        exact (((V : H →L[ℂ] H) - 1).le_opNorm (f i)).trans
          (mul_le_mul_of_nonneg_right (hlink i μ h) (norm_nonneg _))
      have h2 := one_sub_mul_sq_sub_le_sq (norm_nonneg _) hθ hθ1 h1
      rw [mul_pow] at h2
      exact h2
    · have : 0 ≤ (θ⁻¹ - 1) * (K ^ 2 * ‖f i‖ ^ 2) := by positivity
      linarith
  have hcomp : (1 - θ) * ∑ μ, boxEnergy μ f - (θ⁻¹ - 1) * (K ^ 2 * d) * ∑ i, ‖f i‖ ^ 2 ≤
      covariantCornerBoxEnergy U' c ℓ φ' := by
    have h := sum_le_sum fun i (_ : i ∈ univ) ↦ sum_le_sum fun μ (_ : μ ∈ univ) ↦ hterm i μ
    simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h
    refine le_of_eq_of_le ?_ h
    simp only [boxEnergy, d]
    rw [sum_comm (s := univ (α := ι))]
    simp only [mul_sum]
    ring_nf
  -- the free bound
  have hcard : (Fintype.card (ι → Fin ℓ) : ℝ) = (ℓ : ℝ) ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    rfl
  have hpoin := sum_norm_sub_mean_sq_le_boxEnergy f
  have hpyth := sum_norm_sq_eq_sum_norm_sub_sq_add f
  rw [hcard] at hpoin hpyth
  have hmean : (ℓ : ℝ) ^ Fintype.card ι * ‖((ℓ : ℝ) ^ Fintype.card ι)⁻¹ • ∑ i, f i‖ ^ 2 =
      ((ℓ : ℝ) ^ Fintype.card ι)⁻¹ * ‖∑ i, f i‖ ^ 2 := by
    have hℓ0 : (0 : ℝ) < (ℓ : ℝ) ^ Fintype.card ι := by
      have := NeZero.pos ℓ
      positivity
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hℓ0.le, mul_pow]
    field_simp
  rw [hmean] at hpyth
  have hE0 : 0 ≤ ∑ μ, boxEnergy μ f := sum_nonneg fun μ _ ↦ boxEnergy_nonneg μ f
  have hfree : min (2 / d) a * ∑ i, ‖f i‖ ^ 2 ≤
      ℓ ^ 2 * ∑ μ, boxEnergy μ f + a * (((ℓ : ℝ) ^ Fintype.card ι)⁻¹ * ‖∑ i, f i‖ ^ 2) := by
    rw [hpyth, mul_add]
    set m := ((ℓ : ℝ) ^ Fintype.card ι)⁻¹ • ∑ i, f i
    have hS0 : 0 ≤ ∑ i, ‖f i - m‖ ^ 2 := by positivity
    have hP0 : 0 ≤ ((ℓ : ℝ) ^ Fintype.card ι)⁻¹ * ‖∑ i, f i‖ ^ 2 := by positivity
    have h1 : min (2 / d) a * ∑ i, ‖f i - m‖ ^ 2 ≤ ℓ ^ 2 * ∑ μ, boxEnergy μ f := by
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hS0).trans ?_
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ d by positivity) with hd | hd
      · rw [← hd, div_zero, zero_mul]
        positivity
      · calc 2 / d * ∑ i, ‖f i - m‖ ^ 2
            ≤ 2 / d * (d / 2 * ℓ ^ 2 * ∑ μ, boxEnergy μ f) :=
              mul_le_mul_of_nonneg_left hpoin (by positivity)
          _ = ℓ ^ 2 * ∑ μ, boxEnergy μ f := by
              field_simp
    have h2 : min (2 / d) a * (((ℓ : ℝ) ^ Fintype.card ι)⁻¹ * ‖∑ i, f i‖ ^ 2) ≤
        a * (((ℓ : ℝ) ^ Fintype.card ι)⁻¹ * ‖∑ i, f i‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hP0
    linarith
  -- assembling
  have hL2 : (0 : ℝ) ≤ ℓ ^ 2 := by positivity
  have hP0 : 0 ≤ a * (((ℓ : ℝ) ^ Fintype.card ι)⁻¹ * ‖∑ i, f i‖ ^ 2) := by positivity
  have hcomp' := mul_le_mul_of_nonneg_left hcomp hL2
  have hfree' := mul_le_mul_of_nonneg_left hfree (show 0 ≤ 1 - θ by linarith)
  have hkey : (ℓ : ℝ) ^ 2 * ((θ⁻¹ - 1) * (K ^ 2 * d) * ∑ i, ‖f i‖ ^ 2) =
      (θ⁻¹ - 1) * d ^ 3 * (ℓ ^ 2 * δ) ^ 2 * ∑ i, ‖f i‖ ^ 2 := by
    simp only [K]
    ring
  rw [hφ, ← hE, hP, mul_assoc a]
  linarith [mul_nonneg hθ.le hP0]

end LowerBound

end LatticeGauge

/-- info:
'LatticeGauge.norm_map_pathHolonomy_sub_one_le_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_map_pathHolonomy_sub_one_le_sum

/-- info:
'LatticeGauge.norm_pathHolonomy_sub_one_le_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_pathHolonomy_sub_one_le_sum

/-- info:
'LatticeGauge.norm_apply_pathEnd_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_apply_pathEnd_sub_le
