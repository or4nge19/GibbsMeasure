/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.RootAverageLoop
public import Mathlib.Data.Fin.Tuple.Finset

/-!
# The root average (0.4) is not the line sums on a divergence-free field: `d = 4`

At the flat background (U₀ = 1). It concerns the ROOT average CMP 109 (0.4) only, as
`unitLoop_divergence_torusLineAverage_contourPotential_torusBlockAverage` (`d = 2`) does; the
constraint of CMP 102b (154) and of CMP 99a (1.42) is at the NEW average of CMP 98 (89)–(91),
whose linear part at `U₀ = 1` is the line sums (CMP 98 (125)). It contradicts nothing in the print.

NOT SHOWN: anything at another `L`, `N`, offset or volume, or after more than one blocking step;
anything at a background `U₀ ≠ 1`; anything about the nonlinear averages (the root average or the
new average) beyond their linearisations at `U₀ = 1`; nothing about CMP 99a (1.56) itself;
nothing against CMP 102b §F or CMP 99a Proposition 3, whose constraint is the NEW average. The
scope is exactly: `d = 4`, `L = 5`, `N = 2`, one blocking step (`k = 1`), `U₀ = 1`, linearised.

What it shows, in the dimension `d = 4` of the four-dimensional theory: on the torus `(ℤ/10)⁴`
blocked to `(ℤ/2)⁴` (`L = 5`), a divergence-free field whose every coarse line average
(`torusLineAverage`) is `0` and whose root average on the coarse link `(0, e₀)` is positive. The
field is a planar one, pulled back along `x ↦ (x₀, x₁)`: three plaquette loops of `(ℤ/10)²` across
the boundary between the blocks `(0, 0)` and `(0, 1)`, with coefficients `1, -2, 1`
(`stripLoopField`), so that every coarse line average vanishes (the line sums from single sites do
not all vanish).

* `comp_add_single_eq_elim`, `pathSum_elim_comp`, `divergence_elim_comp`: a field pulled back
  along a coordinate embedding `j : ι' → ι` of the directions (the other directions carry `0`)
  has the path sums of the projected words and the divergence of the projected site.
* `filterMap_axialWord`, `filterMap_mem_contourFamily`: the projection of an axial word is the
  axial word of the projected ordering; it maps the contour family of `n` into that of `n ∘ j`.
* `sum_blockOffsets_eq_zero_of_sum_cons`: a sum over the block offsets vanishes if each fibre
  sum over the first coordinate does.
* `stripLoopField_divergence`, `stripLoopField_lineSum`, `stripLoopField_axialWord`,
  `stripLoopField_axialWord_neg_one_two`: the integer identities of the planar field, decided
  by the kernel.
* `stripLoop_divergence_torusLineAverage_contourPotential_torusBlockAverage`: the statement.
* `re_linearAverageC_stripLoop_pos`, `linearAverageC_stripLoop_ne_zero`: the same at the
  C⋆-algebra object `linearAverageC` of complex fields.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Abelian

section Pullback

variable {ι ι' R : Type*} [Ring R] [DecidableEq ι] [DecidableEq ι'] {j : ι' → ι}
  {k : ι → Option ι'}

/-- **A step along `e μ` read through a coordinate embedding** `j` of the directions, `k` its
partial inverse: the step `e ν` if `μ = j ν`, no step otherwise. -/
theorem comp_add_single_eq_elim (hk : ∀ μ ν, k μ = some ν ↔ j ν = μ) (x : ι → R) (μ : ι) :
    (x + Pi.single μ 1) ∘ j = x ∘ j + (k μ).elim 0 fun ν ↦ Pi.single ν 1 := by
  funext ν'
  simp only [Function.comp_apply, Pi.add_apply]
  congr 1
  rcases h : k μ with _ | ν
  · have hne : j ν' ≠ μ := fun he ↦ by simp [(hk μ ν').2 he] at h
    simp [hne]
  · by_cases hν : ν' = ν
    · subst hν
      simp [(hk μ ν').1 h]
    · have hne : j ν' ≠ μ := fun he ↦
        hν (Option.some_injective _ (((hk μ ν').2 he).symm.trans h))
      simp [hne, hν]

/-- **Path sums of a field pulled back along a coordinate embedding of the directions**: the
field `l ↦ b (l.site ∘ j, ν)` on the directions `j ν` (`0` on the others) has, along a word `w`
from `x`, the path sum of `b` along the projected word (the steps along the directions `j ν`,
read as steps along `ν`) from `x ∘ j`. -/
theorem pathSum_elim_comp (hk : ∀ μ ν, k μ = some ν ↔ j ν = μ)
    (b : LatticeLink (ι' → R) ι' → ℝ) (x : ι → R) (w : List (ι × Bool)) :
    pathSum (Pi.single · 1) (fun l ↦ (k l.dir).elim 0 fun ν ↦ b ⟨l.site ∘ j, ν⟩) x w =
      pathSum (Pi.single · 1) b (x ∘ j) (w.filterMap fun s ↦ (k s.1).map fun ν ↦ (ν, s.2)) := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    obtain ⟨μ, t⟩ := s
    have hadd := comp_add_single_eq_elim hk x μ
    have hsub := comp_add_single_eq_elim hk (x - Pi.single μ 1) μ
    rw [sub_add_cancel] at hsub
    rw [pathSum_cons, ih]
    rcases h : k μ with _ | ν
    · have hs : (fun s : ι × Bool ↦ (k s.1).map fun ν ↦ (ν, s.2)) (μ, t) = none := by simp [h]
      rw [List.filterMap_cons_none (f := fun s : ι × Bool ↦ (k s.1).map fun ν ↦ (ν, s.2))
        (a := (μ, t)) hs]
      rw [h] at hadd hsub
      simp only [Option.elim_none, add_zero] at hadd hsub
      have ht : stepTarget (Pi.single · 1) x (μ, t) ∘ j = x ∘ j := by
        cases t
        · simpa [stepTarget] using hsub.symm
        · simpa [stepTarget] using hadd
      rw [ht]
      cases t <;> simp
    · have hs : (fun s : ι × Bool ↦ (k s.1).map fun ν ↦ (ν, s.2)) (μ, t) = some (ν, t) := by
        simp [h]
      rw [List.filterMap_cons_some (f := fun s : ι × Bool ↦ (k s.1).map fun ν ↦ (ν, s.2))
        (a := (μ, t)) (b := (ν, t)) hs, pathSum_cons]
      rw [h] at hadd hsub
      simp only [Option.elim_some] at hadd hsub
      have hsub' : (x - Pi.single μ 1) ∘ j = x ∘ j - Pi.single ν 1 :=
        eq_sub_of_add_eq hsub.symm
      have ht : stepTarget (Pi.single · 1) x (μ, t) ∘ j =
          stepTarget (Pi.single · 1) (x ∘ j) (ν, t) := by
        cases t
        · simpa [stepTarget] using hsub'
        · simpa [stepTarget] using hadd
      rw [ht]
      cases t
      · change -((some ν).elim 0 fun ν ↦ b ⟨(x - Pi.single μ 1) ∘ j, ν⟩) + _ =
          -b ⟨x ∘ j - Pi.single ν 1, ν⟩ + _
        rw [Option.elim_some, hsub']
      · change (some ν).elim 0 (fun ν ↦ b ⟨x ∘ j, ν⟩) + _ = b ⟨x ∘ j, ν⟩ + _
        rw [Option.elim_some]

/-- **The divergence of a field pulled back along a coordinate embedding of the directions** is
the divergence of the field at the projected site. -/
theorem divergence_elim_comp [Fintype ι] [Fintype ι'] (hk : ∀ μ ν, k μ = some ν ↔ j ν = μ)
    (b : LatticeLink (ι' → R) ι' → ℝ) (x : ι → R) :
    divergence (Pi.single · 1) (fun l ↦ (k l.dir).elim 0 fun ν ↦ b ⟨l.site ∘ j, ν⟩) x =
      divergence (Pi.single · 1) b (x ∘ j) := by
  rw [divergence_apply, divergence_apply]
  have hj : Function.Injective j := fun ν ν' he ↦
    Option.some_injective _ (((hk (j ν') ν).2 he).symm.trans ((hk (j ν') ν').2 rfl))
  refine (Fintype.sum_of_injective j hj _ _ (fun μ hμ ↦ ?_) fun ν ↦ ?_).symm
  · have h : k μ = none := by
      rcases h : k μ with _ | ν
      · rfl
      · exact absurd ⟨ν, (hk μ ν).1 h⟩ hμ
    simp [h]
  · have h : k (j ν) = some ν := (hk _ _).2 rfl
    have hsub := comp_add_single_eq_elim hk (x - Pi.single (j ν) 1) (j ν)
    rw [sub_add_cancel, h] at hsub
    simp only [Option.elim_some] at hsub
    change _ = (k (j ν)).elim 0 (fun ν' ↦ b ⟨(x - Pi.single (j ν) 1) ∘ j, ν'⟩) -
      (k (j ν)).elim 0 (fun ν' ↦ b ⟨x ∘ j, ν'⟩)
    rw [h, Option.elim_some, Option.elim_some, eq_sub_of_add_eq hsub.symm]

omit [DecidableEq ι] [DecidableEq ι'] in
/-- **The projection of an axial word** to the directions `j ν` is the axial word of the projected
ordering with the offset `n ∘ j`. -/
theorem filterMap_axialWord (hk : ∀ μ ν, k μ = some ν ↔ j ν = μ) (o : List ι) (n : ι → ℤ) :
    (axialWord o n).filterMap (fun s ↦ (k s.1).map fun ν ↦ (ν, s.2)) =
      axialWord (o.filterMap k) (n ∘ j) := by
  induction o with
  | nil => rfl
  | cons μ o ih =>
    have e1 : axialWord (μ :: o) n =
        List.replicate (n μ).natAbs (μ, decide (0 ≤ n μ)) ++ axialWord o n := rfl
    rw [e1, List.filterMap_append, ih]
    rcases h : k μ with _ | ν
    · rw [List.filterMap_replicate_of_none (f := fun s : ι × Bool ↦ (k s.1).map fun ν ↦ (ν, s.2))
        (a := (μ, decide (0 ≤ n μ))) (by simp [h]), List.filterMap_cons_none h, List.nil_append]
    · have hj : j ν = μ := (hk μ ν).1 h
      have e2 : axialWord (ν :: o.filterMap k) (n ∘ j) =
          List.replicate ((n ∘ j) ν).natAbs (ν, decide (0 ≤ (n ∘ j) ν)) ++
            axialWord (o.filterMap k) (n ∘ j) := rfl
      rw [List.filterMap_replicate_of_some (f := fun s : ι × Bool ↦ (k s.1).map fun ν ↦ (ν, s.2))
        (a := (μ, decide (0 ≤ n μ))) (b := (ν, decide (0 ≤ n μ))) (by simp [h]),
        List.filterMap_cons_some h, e2, Function.comp_apply, hj]

/-- **The projection maps the contour family of `n` into the contour family of `n ∘ j`.** -/
theorem filterMap_mem_contourFamily [Fintype ι] [Fintype ι']
    (hk : ∀ μ ν, k μ = some ν ↔ j ν = μ) {n : ι → ℤ} {w : List (ι × Bool)}
    (hw : w ∈ contourFamily n) :
    w.filterMap (fun s ↦ (k s.1).map fun ν ↦ (ν, s.2)) ∈ contourFamily (n ∘ j) := by
  obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 hw
  rw [filterMap_axialWord hk]
  refine mem_contourFamily.2 ⟨o.filterMap k, ho.filterMap fun a a' b ha ha' ↦ ?_, fun ν ↦ ?_, rfl⟩
  · rw [Option.mem_def] at ha ha'
    exact ((hk a b).1 ha).symm.trans ((hk a' b).1 ha')
  · exact List.mem_filterMap.2 ⟨j ν, ho' _, (hk _ _).2 rfl⟩

end Pullback

/-- **A sum over the block offsets vanishes if each fibre sum over the first coordinate does.** -/
theorem sum_blockOffsets_eq_zero_of_sum_cons {m L : ℕ} {F : (Fin (m + 1) → ℤ) → ℝ}
    (hF : ∀ t : Fin m → ℤ, t ∈ (blockOffsets L : Finset (Fin m → ℤ)) →
      ∑ x ∈ Ico (-((L / 2 : ℕ) : ℤ)) ((L : ℤ) - (L / 2 : ℕ)), F (Fin.cons x t) = 0) :
    ∑ n ∈ (blockOffsets L : Finset (Fin (m + 1) → ℤ)), F n = 0 := by
  have hS : (blockOffsets L : Finset (Fin (m + 1) → ℤ)) =
      (Ico (-((L / 2 : ℕ) : ℤ)) ((L : ℤ) - (L / 2 : ℕ)) ×ˢ
        (blockOffsets L : Finset (Fin m → ℤ))).map (Fin.consEquiv fun _ ↦ ℤ).toEmbedding := by
    have h := Finset.filter_piFinset_eq_map_consEquiv
      (fun _ : Fin (m + 1) ↦ Ico (-((L / 2 : ℕ) : ℤ)) ((L : ℤ) - (L / 2 : ℕ))) (fun _ ↦ True)
    simp only [Finset.filter_true] at h
    exact h
  rw [hS, Finset.sum_map, Finset.sum_product_right]
  exact Finset.sum_eq_zero fun t ht ↦ hF t ht

/-- **Three plaquette loops across the boundary between the blocks `(0, 0)` and `(0, 1)`** of side
`5` of `(ℤ/10)²`: `ℓ₀ - 2 ℓ₁ + ℓ₂`, `ℓ_c` the unit loop around the plaquette with lower left
corner `(c, 4)` (`+1` on its bottom and right links, `-1` on its top and left links). The
coefficients `1, -2, 1` make the sum of the line sums over every row of a block vanish
(`stripLoopField_lineSum`), hence every coarse line average. -/
def stripLoopField (l : LatticeLink (Fin 2 → ZMod (5 * 2)) (Fin 2)) : ℤ :=
  let loop : ZMod (5 * 2) → ℤ := fun c ↦
    (if l.site 0 = c ∧ l.site 1 = 4 ∧ l.dir = 0 then 1 else 0) +
      (if l.site 0 = c + 1 ∧ l.site 1 = 4 ∧ l.dir = 1 then 1 else 0) -
      (if l.site 0 = c ∧ l.site 1 = 5 ∧ l.dir = 0 then 1 else 0) -
      (if l.site 0 = c ∧ l.site 1 = 4 ∧ l.dir = 1 then 1 else 0)
  loop 0 - 2 * loop 1 + loop 2

/-- **The divergence of the planar field vanishes** at every site of `(ℤ/10)²` (decided by the
kernel). -/
theorem stripLoopField_divergence :
    ∀ x : Fin 2 → ZMod (5 * 2), ∑ μ : Fin 2,
      (stripLoopField ⟨x - Pi.single μ 1, μ⟩ - stripLoopField ⟨x, μ⟩) = 0 := by
  dsimp only [Nat.reduceMul]
  decide +kernel

/-- **The row sums of the line sums of the planar field vanish**: on every coarse link of `(ℤ/2)²`
and for every second offset `y`, the sum over the first offset `x` of the sums along the `5`
links from the site with offsets `(x, y)` of the block (decided by the kernel). -/
theorem stripLoopField_lineSum : ∀ (z : Fin 2 → ZMod 2) (μ : Fin 2), ∀ y ∈ Ico (-2 : ℤ) 3,
    ∑ x ∈ Ico (-2 : ℤ) 3, pathSum (Pi.single · 1) stripLoopField
      (torusBlockCenter 5 2 z + ∑ ν, (![x, y] : Fin 2 → ℤ) ν • Pi.single ν 1)
        (List.replicate 5 (μ, true)) = 0 := by
  simp only [sum_zsmul_single_one, intCast_zmod_eq_natCast_toNat_emod, pathSum_eq_rec]
  dsimp only [Nat.reduceMul]
  decide +kernel

/-- **The contour sums of the planar field**: from the centre of the block `0` every axial word
of a block offset has a nonnegative sum, from the centre of the block `e₀` every one has the sum
`0` (decided by the kernel). -/
theorem stripLoopField_axialWord : ∀ m ∈ (blockOffsets 5 : Finset (Fin 2 → ℤ)),
    0 ≤ pathSum (Pi.single · 1) stripLoopField (torusBlockCenter 5 2 0) (axialWord [0, 1] m) ∧
      0 ≤ pathSum (Pi.single · 1) stripLoopField (torusBlockCenter 5 2 0) (axialWord [1, 0] m) ∧
      pathSum (Pi.single · 1) stripLoopField (torusBlockCenter 5 2 (Pi.single 0 1))
        (axialWord [0, 1] m) = 0 ∧
      pathSum (Pi.single · 1) stripLoopField (torusBlockCenter 5 2 (Pi.single 0 1))
        (axialWord [1, 0] m) = 0 := by
  simp only [pathSum_eq_rec]
  dsimp only [Nat.reduceMul]
  decide +kernel

/-- **One contour sum of the planar field is `2`**: from the centre of the block `0` along the
axial word `[1, 0]` with offset `(-1, 2)` (decided by the kernel). -/
theorem stripLoopField_axialWord_neg_one_two :
    pathSum (Pi.single · 1) stripLoopField (torusBlockCenter 5 2 0)
      (axialWord [1, 0] (![-1, 2] : Fin 2 → ℤ)) = 2 := by
  simp only [pathSum_eq_rec]
  dsimp only [Nat.reduceMul]
  decide +kernel

/-- **The root average (0.4) of a divergence-free field with vanishing coarse line averages is not
zero in four dimensions** (`d = 4`, `L = 5`, the coarse torus `(ℤ/2)⁴`, one blocking step): the
planar field `stripLoopField` pulled back along `x ↦ (x₀, x₁)` (the directions `2`, `3` carry
`0`). At the flat background (U₀ = 1), linearised. It concerns the ROOT average CMP 109 (0.4)
only; the constraint of CMP 102b (154) and of CMP 99a (1.42) is at the NEW average of CMP 98
(89)–(91), whose linear part at `U₀ = 1` is the line sums (CMP 98 (125)), whose coarse average
vanishes here. It contradicts nothing in the print. The field `a` has divergence `0`, every coarse
line average (`torusLineAverage`) `0`, the contour potential `0` at the block `e₀` and positive at
the block `0` (`contourPotential`), hence a positive root average (`torusBlockAverage`, the
abelian linearisation of the double-contour average (0.4) of CMP 109) on the coarse link
`(0, e₀)`. -/
theorem stripLoop_divergence_torusLineAverage_contourPotential_torusBlockAverage
    (b : LatticeLink (Fin 2 → ZMod (5 * 2)) (Fin 2) → ℝ)
    (hb : b = fun l ↦ (stripLoopField l : ℝ)) (a : LatticeLink (Fin 4 → ZMod (5 * 2)) (Fin 4) → ℝ)
    (ha : a = fun l ↦ (![some 0, some 1, none, none] l.dir : Option (Fin 2)).elim 0
      fun ν ↦ b ⟨l.site ∘ ![0, 1], ν⟩) :
    divergence (Pi.single · 1) a = 0 ∧ torusLineAverage 5 2 a = 0 ∧
      contourPotential 5 2 a (Pi.single 0 1) = 0 ∧ 0 < contourPotential 5 2 a 0 ∧
      0 < torusBlockAverage 5 2 a ⟨0, 0⟩ := by
  have hk : ∀ (μ : Fin 4) (ν : Fin 2),
      (![some 0, some 1, none, none] : Fin 4 → Option (Fin 2)) μ = some ν ↔
        (![0, 1] : Fin 2 → Fin 4) ν = μ := by decide
  have hps : ∀ x w, pathSum (Pi.single · 1) b x w =
      ((pathSum (Pi.single · 1) stripLoopField x w : ℤ) : ℝ) := fun x w ↦ by
    rw [hb]
    exact pathSum_map_addMonoidHom _ (Int.castAddHom ℝ) stripLoopField x w
  have hcomp : ∀ z : Fin 4 → ZMod 2, torusBlockCenter 5 2 z ∘ (![0, 1] : Fin 2 → Fin 4) =
      torusBlockCenter 5 2 (z ∘ ![0, 1]) := fun _ ↦ rfl
  have hdiv : divergence (Pi.single · 1) a = 0 := by
    funext x
    rw [ha, divergence_elim_comp hk, divergence_apply, Pi.zero_apply, hb]
    have h := congrArg (Int.cast : ℤ → ℝ) (stripLoopField_divergence (x ∘ ![0, 1]))
    push_cast at h
    exact h
  have hline : torusLineAverage 5 2 a = 0 := by
    funext c
    obtain ⟨z, μ⟩ := c
    rw [torusLineAverage_apply, Pi.zero_apply, ha]
    simp only [pathSum_elim_comp hk]
    rcases h : (![some 0, some 1, none, none] : Fin 4 → Option (Fin 2)) μ with _ | ν
    · rw [List.filterMap_replicate_of_none (f := fun s : Fin 4 × Bool ↦
        (![some 0, some 1, none, none] s.1 : Option (Fin 2)).map fun ν ↦ (ν, s.2))
        (a := (μ, true)) (by simp [h])]
      simp only [pathSum_nil, mul_zero, Finset.sum_const_zero]
    · rw [List.filterMap_replicate_of_some (f := fun s : Fin 4 × Bool ↦
        (![some 0, some 1, none, none] s.1 : Option (Fin 2)).map fun ν ↦ (ν, s.2))
        (a := (μ, true)) (b := (ν, true)) (by simp [h])]
      have hsite : ∀ (x : ℤ) (t : Fin 3 → ℤ),
          (torusBlockCenter 5 2 z + ∑ ν, (Fin.cons x t : Fin 4 → ℤ) ν • Pi.single ν 1) ∘
            (![0, 1] : Fin 2 → Fin 4) =
          torusBlockCenter 5 2 (z ∘ ![0, 1]) + ∑ ν, (![x, t 0] : Fin 2 → ℤ) ν • Pi.single ν 1 := by
        intro x t
        rw [sum_zsmul_single_one, sum_zsmul_single_one]
        funext ν
        fin_cases ν <;> rfl
      refine sum_blockOffsets_eq_zero_of_sum_cons fun t ht ↦ ?_
      simp only [hsite]
      rw [← Finset.mul_sum]
      refine mul_eq_zero_of_right _ ?_
      simp only [hps]
      rw [← Int.cast_sum]
      have ht0 : t 0 ∈ Ico (-2 : ℤ) 3 := by
        have h0 := mem_blockOffsets.1 ht 0
        rw [Finset.mem_Ico]
        norm_num at h0
        exact h0
      exact_mod_cast stripLoopField_lineSum (z ∘ ![0, 1]) ν (t 0) ht0
  have hP1 : contourPotential 5 2 a (Pi.single 0 1) = 0 := by
    unfold contourPotential
    refine Finset.sum_eq_zero fun n hn ↦ mul_eq_zero_of_right _
      (Finset.sum_eq_zero fun Γ hΓ ↦ mul_eq_zero_of_right _ ?_)
    have hm : n ∘ ![0, 1] ∈ (blockOffsets 5 : Finset (Fin 2 → ℤ)) :=
      mem_blockOffsets.2 fun ν ↦ mem_blockOffsets.1 hn _
    have hΓ' := filterMap_mem_contourFamily hk hΓ
    rw [contourFamily_fin_two, Finset.mem_insert, Finset.mem_singleton] at hΓ'
    have hz : (Pi.single 0 1 : Fin 4 → ZMod 2) ∘ (![0, 1] : Fin 2 → Fin 4) = Pi.single 0 1 := by
      decide
    rw [ha, pathSum_elim_comp hk, hps, hcomp, hz]
    have K := stripLoopField_axialWord _ hm
    rcases hΓ' with h | h
    · rw [h, K.2.2.1, Int.cast_zero]
    · rw [h, K.2.2.2, Int.cast_zero]
  have hc0 : (0 : Fin 4 → ZMod 2) ∘ (![0, 1] : Fin 2 → Fin 4) = 0 := rfl
  have hnn : ∀ n ∈ (blockOffsets 5 : Finset (Fin 4 → ℤ)), ∀ Γ ∈ contourFamily n,
      0 ≤ pathSum (Pi.single · 1) a (torusBlockCenter 5 2 0) Γ := fun n hn Γ hΓ ↦ by
    have hm : n ∘ ![0, 1] ∈ (blockOffsets 5 : Finset (Fin 2 → ℤ)) :=
      mem_blockOffsets.2 fun ν ↦ mem_blockOffsets.1 hn _
    have hΓ' := filterMap_mem_contourFamily hk hΓ
    rw [contourFamily_fin_two, Finset.mem_insert, Finset.mem_singleton] at hΓ'
    rw [ha, pathSum_elim_comp hk, hps, hcomp, hc0]
    have K := stripLoopField_axialWord _ hm
    rcases hΓ' with h | h
    · rw [h]
      exact_mod_cast K.1
    · rw [h]
      exact_mod_cast K.2.1
  have hP0 : 0 < contourPotential 5 2 a 0 := by
    unfold contourPotential
    have hn0 : (![-1, 2, 0, 0] : Fin 4 → ℤ) ∈ (blockOffsets 5 : Finset (Fin 4 → ℤ)) :=
      mem_blockOffsets.2 (by decide)
    have hΓ0 : axialWord [1, 0, 2, 3] (![-1, 2, 0, 0] : Fin 4 → ℤ) ∈
        contourFamily (![-1, 2, 0, 0] : Fin 4 → ℤ) :=
      mem_contourFamily.2 ⟨[1, 0, 2, 3], by decide, by decide, rfl⟩
    have hw : 0 < pathSum (Pi.single · 1) a (torusBlockCenter 5 2 0)
        (axialWord [1, 0, 2, 3] (![-1, 2, 0, 0] : Fin 4 → ℤ)) := by
      rw [ha, pathSum_elim_comp hk, filterMap_axialWord hk, hps, hcomp, hc0]
      have e1 : ([1, 0, 2, 3] : List (Fin 4)).filterMap
          (![some 0, some 1, none, none] : Fin 4 → Option (Fin 2)) = [1, 0] := by decide
      have e2 : (![-1, 2, 0, 0] : Fin 4 → ℤ) ∘ (![0, 1] : Fin 2 → Fin 4) = ![-1, 2] := by
        decide
      rw [e1, e2, stripLoopField_axialWord_neg_one_two]
      norm_num
    refine Finset.sum_pos' (fun n hn ↦ ?_) ⟨_, hn0, ?_⟩
    · exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun Γ hΓ ↦ mul_nonneg (by positivity) (hnn n hn Γ hΓ))
    · refine mul_pos (by positivity) (Finset.sum_pos'
        (fun Γ hΓ ↦ mul_nonneg (by positivity) (hnn _ hn0 Γ hΓ)) ⟨_, hΓ0, ?_⟩)
      exact mul_pos (inv_pos.2 (by exact_mod_cast card_contourFamily_pos _)) hw
  refine ⟨hdiv, hline, hP1, hP0, ?_⟩
  have h := congrFun (torusBlockAverage_eq_torusLineAverage_sub_gradient a) ⟨0, 0⟩
  rw [h, Pi.sub_apply, hline, Pi.zero_apply, gradient_apply]
  simp only [LatticeLink.target_mk, zero_add, hP1]
  linarith

/-- **The same at the C⋆-algebra object** (`LatticeGauge.linearAverageC`, the linearisation of the
double-contour average (0.4) of CMP 109 for fields with values in a C⋆-algebra, here `ℂ`), in
four dimensions: the real part of the root average of the complex field `l ↦ a l` on the coarse
link `(0, e₀)` is positive. At the flat background (U₀ = 1). It concerns the ROOT average
CMP 109 (0.4) only; it contradicts nothing in the print (as
`stripLoop_divergence_torusLineAverage_contourPotential_torusBlockAverage`). -/
theorem re_linearAverageC_stripLoop_pos (b : LatticeLink (Fin 2 → ZMod (5 * 2)) (Fin 2) → ℝ)
    (hb : b = fun l ↦ (stripLoopField l : ℝ)) (a : LatticeLink (Fin 4 → ZMod (5 * 2)) (Fin 4) → ℝ)
    (ha : a = fun l ↦ (![some 0, some 1, none, none] l.dir : Option (Fin 2)).elim 0
      fun ν ↦ b ⟨l.site ∘ ![0, 1], ν⟩) :
    0 < (LatticeGauge.linearAverageC 5 2 (fun l ↦ (a l : ℂ)) ⟨0, 0⟩).re := by
  have h := map_linearAverageC_eq_torusLineAverage_sub_gradient (ι := Fin 4) Complex.reCLM
    (fun l ↦ (a l : ℂ)) ⟨0, 0⟩
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at h
  have h2 := congrFun (torusBlockAverage_eq_torusLineAverage_sub_gradient a) ⟨0, 0⟩
  rw [Pi.sub_apply] at h2
  rw [h, ← h2]
  exact (stripLoop_divergence_torusLineAverage_contourPotential_torusBlockAverage b hb a
    ha).2.2.2.2

/-- **The root average (0.4) of the complex field is not zero at the block `0`** in four
dimensions (`LatticeGauge.linearAverageC`, `A = ℂ`). At the flat background (U₀ = 1). It concerns
the ROOT average CMP 109 (0.4) only; it contradicts nothing in the print (as
`stripLoop_divergence_torusLineAverage_contourPotential_torusBlockAverage`). -/
theorem linearAverageC_stripLoop_ne_zero (b : LatticeLink (Fin 2 → ZMod (5 * 2)) (Fin 2) → ℝ)
    (hb : b = fun l ↦ (stripLoopField l : ℝ)) (a : LatticeLink (Fin 4 → ZMod (5 * 2)) (Fin 4) → ℝ)
    (ha : a = fun l ↦ (![some 0, some 1, none, none] l.dir : Option (Fin 2)).elim 0
      fun ν ↦ b ⟨l.site ∘ ![0, 1], ν⟩) :
    LatticeGauge.linearAverageC 5 2 (fun l ↦ (a l : ℂ)) ⟨0, 0⟩ ≠ 0 := by
  intro h
  have h1 := re_linearAverageC_stripLoop_pos b hb a ha
  rw [h, Complex.zero_re] at h1
  exact lt_irrefl _ h1

/-- info:
'LatticeGauge.Abelian.comp_add_single_eq_elim'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms comp_add_single_eq_elim

/-- info:
'LatticeGauge.Abelian.pathSum_elim_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pathSum_elim_comp

/-- info:
'LatticeGauge.Abelian.divergence_elim_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms divergence_elim_comp

/-- info:
'LatticeGauge.Abelian.filterMap_axialWord'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms filterMap_axialWord

/-- info:
'LatticeGauge.Abelian.filterMap_mem_contourFamily'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms filterMap_mem_contourFamily

/-- info:
'LatticeGauge.Abelian.sum_blockOffsets_eq_zero_of_sum_cons'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_blockOffsets_eq_zero_of_sum_cons

/-- info:
'LatticeGauge.Abelian.stripLoopField'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stripLoopField

/-- info:
'LatticeGauge.Abelian.stripLoopField_divergence'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stripLoopField_divergence

/-- info:
'LatticeGauge.Abelian.stripLoopField_lineSum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stripLoopField_lineSum

/-- info:
'LatticeGauge.Abelian.stripLoopField_axialWord'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stripLoopField_axialWord

/-- info:
'LatticeGauge.Abelian.stripLoopField_axialWord_neg_one_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stripLoopField_axialWord_neg_one_two

/-- info:
'LatticeGauge.Abelian.stripLoop_divergence_torusLineAverage_contourPotential_torusBlockAverage'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stripLoop_divergence_torusLineAverage_contourPotential_torusBlockAverage

/-- info:
'LatticeGauge.Abelian.re_linearAverageC_stripLoop_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms re_linearAverageC_stripLoop_pos

/-- info:
'LatticeGauge.Abelian.linearAverageC_stripLoop_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms linearAverageC_stripLoop_ne_zero

end LatticeGauge.Abelian
