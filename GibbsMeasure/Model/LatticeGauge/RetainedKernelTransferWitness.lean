/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedKernelTransfer

/-!
# A two-level witness of the multi-level kernel transfer

The multi-level kernel transfer (`iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero`) at a
domain sequence with three domains and an entering block, all its premises together
(`iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero_witness_twoLevel`): `d = 1`, `L = 3`,
`N = 3`, `K = 2`, cube side `1`, `ϱ = 6 = 2 d L`; on `(ℤ/27)^1`, `Ω₀ = Ω₁` the torus and `Ω₂` the
nine sites of the block `0` of side `9` (compiled: `0 ∈ Λ₂`, `e₀ ∉ Λ₂`, every sub-block of level
`1` of `e₀` in `Λ₁`, `Λ₀ = ∅`); the field `X = ∇(δ₁₃ - δ₁₄)`, `13` the fine centre of the block
`e₀` of the coarsest level. The root average of `X` at the retained bond `(0, e₀)` is `1`; its end
point `e₀` is entering (not in `Λ₂`, every sub-block of level `1` in `Λ₁`) with prescribed value
`-1 ≠ 0`; after the transfer the root averages vanish on every retained bond of every level.

* `Abelian.torusSiteAverage_single_sub_single_eq_zero`,
  `Abelian.torusLineAverage_gradient_single_sub_single_eq_zero`,
  `Abelian.contourPotential_gradient_single_sub_single`: a dipole inside one block (any `L`, `M`).
* `isDomainSequence_twoLevel`, `levelSites_twoLevel_two`, `zero_mem_levelSites_twoLevel`,
  `single_notMem_levelSites_twoLevel`, `mem_levelSites_twoLevel_one`: the domains and the `Λ`.

NOT SHOWN: the separated regime. Here the separation is vacuous (`Ω₀ = Ω₁` is the torus), so the
regime-dependent premise `ϱ ≥ 2 d L` is satisfied without exercising it.
-/

@[expose] public section

open Finset

namespace LatticeGauge

namespace Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L M : ℕ} [NeZero L] [NeZero M]

/-! ### A dipole inside one block -/

/-- **A dipole inside one block has block averages `0`**: if `a` and `a'` lie in the same block of
side `L`, the scalar block averages of `δ_a - δ_{a'}` vanish. -/
theorem torusSiteAverage_single_sub_single_eq_zero {a a' : ι → ZMod (L * M)}
    (h : torusBlockIndex L M a = torusBlockIndex L M a') :
    torusSiteAverage L M (Pi.single a (1 : ℝ) - Pi.single a' 1) = 0 := by
  funext y
  rw [map_sub, Pi.sub_apply, torusSiteAverage_single, torusSiteAverage_single, h, sub_self]
  rfl

/-- info:
'LatticeGauge.Abelian.torusSiteAverage_single_sub_single_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms torusSiteAverage_single_sub_single_eq_zero

/-- **The straight-line averages of the gradient of a dipole inside one block vanish.** -/
theorem torusLineAverage_gradient_single_sub_single_eq_zero {a a' : ι → ZMod (L * M)}
    (h : torusBlockIndex L M a = torusBlockIndex L M a') :
    torusLineAverage L M (gradient (Pi.single · 1) (Pi.single a (1 : ℝ) - Pi.single a' 1)) = 0 := by
  rw [torusLineAverage_gradient, torusSiteAverage_single_sub_single_eq_zero h, map_zero]

/-- info:
'LatticeGauge.Abelian.torusLineAverage_gradient_single_sub_single_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms torusLineAverage_gradient_single_sub_single_eq_zero

/-- **The contour potential of the gradient of a dipole inside one block** is minus the dipole at
the block centre. -/
theorem contourPotential_gradient_single_sub_single {a a' : ι → ZMod (L * M)}
    (h : torusBlockIndex L M a = torusBlockIndex L M a') (z : ι → ZMod M) :
    contourPotential L M (gradient (Pi.single · 1) (Pi.single a (1 : ℝ) - Pi.single a' 1)) z =
      -((Pi.single a (1 : ℝ) - Pi.single a' 1 : (ι → ZMod (L * M)) → ℝ)
        (torusBlockCenter L M z)) := by
  rw [contourPotential_gradient, Pi.sub_apply, torusSiteAverage_single_sub_single_eq_zero h,
    Function.comp_apply, Pi.zero_apply, zero_sub]

/-- info:
'LatticeGauge.Abelian.contourPotential_gradient_single_sub_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contourPotential_gradient_single_sub_single

end Abelian

/-! ### The domains of the witness -/

section TwoLevel

open Abelian

/-- **The domains of the two-level witness form a domain sequence**: on `(ℤ/27)^1` (`L = 3`,
`N = 3`, `K = 2`), `Ω₀ = Ω₁` the torus and `Ω₂` the nine sites of the block `0` of side `9`, cube
side `1`, any `ϱ` (the separation is vacuous: `Ω₀` and `Ω₁` are the torus). -/
theorem isDomainSequence_twoLevel (ϱ : ℝ) {Ω : ℕ → Finset (Fin 1 → ZMod (towerSize 3 3 2))}
    (h0 : Ω 0 = univ) (h1 : Ω 1 = univ)
    (h2 : Ω 2 = univ.filter fun x ↦ (x 0).val / 9 = 0) :
    IsDomainSequence 3 3 2 1 ϱ Ω := by
  refine ⟨fun j hj ↦ ?_, fun j hj x y hxy hx ↦ ?_, fun j hj x hx ↦ ?_⟩
  · interval_cases j
    · rw [h0]
      exact subset_univ _
    · rw [h1]
      exact subset_univ _
  · interval_cases j
    · rw [h0]
      exact mem_univ _
    · rw [h1]
      exact mem_univ _
    · rw [h2] at hx ⊢
      rw [mem_filter] at hx ⊢
      have h := hxy 0
      norm_num at h
      exact ⟨mem_univ _, by omega⟩
  · interval_cases j
    · rw [h0] at hx
      exact absurd (mem_univ x) hx
    · rw [h1] at hx
      exact absurd (mem_univ x) hx

/-- info:
'LatticeGauge.isDomainSequence_twoLevel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isDomainSequence_twoLevel

/-- **No site of the finest level of the witness is in `Λ₀`**: every fine site has layer at
least `1` (`Ω₁` is the torus). -/
theorem levelSites_twoLevel_two {Ω : ℕ → Finset (Fin 1 → ZMod (towerSize 3 3 2))}
    (h1 : Ω 1 = univ) : levelSites 3 3 2 Ω 2 = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy ↦ ?_
  obtain ⟨x, hx, -⟩ := mem_image.1 hy
  have hl := (mem_filter.1 hx).2
  have h : 1 ≤ Multiscale.layer 2 Ω x :=
    Nat.le_findGreatest (P := fun j ↦ x ∈ Ω j) (by norm_num) (by rw [h1]; exact mem_univ x)
  omega

/-- info:
'LatticeGauge.levelSites_twoLevel_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms levelSites_twoLevel_two

/-- A fine site of `Ω₂` has layer `2`. -/
theorem layer_twoLevel_of_mem {Ω : ℕ → Finset (Fin 1 → ZMod (towerSize 3 3 2))}
    {x : Fin 1 → ZMod (towerSize 3 3 2)} (hx : x ∈ Ω 2) : Multiscale.layer 2 Ω x = 2 :=
  Nat.findGreatest_eq (P := fun j ↦ x ∈ Ω j) hx

/-- info:
'LatticeGauge.layer_twoLevel_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms layer_twoLevel_of_mem

/-- A fine site outside `Ω₂` has layer `1` (`Ω₁` is the torus). -/
theorem layer_twoLevel_of_notMem {Ω : ℕ → Finset (Fin 1 → ZMod (towerSize 3 3 2))}
    (h1 : Ω 1 = univ) {x : Fin 1 → ZMod (towerSize 3 3 2)} (hx : x ∉ Ω 2) :
    Multiscale.layer 2 Ω x = 1 := by
  change Nat.findGreatest (fun j ↦ x ∈ Ω j) (1 + 1) = 1
  rw [Nat.findGreatest_of_not (P := fun j ↦ x ∈ Ω j) (n := 1) hx,
    Nat.findGreatest_eq (P := fun j ↦ x ∈ Ω j) (n := 1) (by rw [h1]; exact mem_univ x)]

/-- info:
'LatticeGauge.layer_twoLevel_of_notMem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms layer_twoLevel_of_notMem

/-- **The block `0` of the coarsest level is in `Λ₂`.** -/
theorem zero_mem_levelSites_twoLevel {Ω : ℕ → Finset (Fin 1 → ZMod (towerSize 3 3 2))}
    (h0 : Ω 0 = univ) (h2 : Ω 2 = univ.filter fun x ↦ (x 0).val / 9 = 0) :
    (0 : Fin 1 → ZMod (towerSize 3 3 0)) ∈ levelSites 3 3 2 Ω 0 := by
  have h02 : (0 : Fin 1 → ZMod (towerSize 3 3 2)) ∈ Ω 2 := by
    rw [h2, mem_filter]
    exact ⟨mem_univ _, by simp⟩
  refine mem_image.2 ⟨0, mem_filter.2 ⟨by rw [h0]; exact mem_univ _,
    layer_twoLevel_of_mem h02⟩, ?_⟩
  decide

/-- info:
'LatticeGauge.zero_mem_levelSites_twoLevel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zero_mem_levelSites_twoLevel

/-- **The block `e₀` of the coarsest level is not in `Λ₂`**: a fine site of layer `2` lies in
`Ω₂`, the block `0` of side `9`. -/
theorem single_notMem_levelSites_twoLevel {Ω : ℕ → Finset (Fin 1 → ZMod (towerSize 3 3 2))}
    (h2 : Ω 2 = univ.filter fun x ↦ (x 0).val / 9 = 0) :
    (0 + Pi.single 0 1 : Fin 1 → ZMod (towerSize 3 3 0)) ∉ levelSites 3 3 2 Ω 0 := by
  intro hmem
  obtain ⟨x, hx, hxw⟩ := mem_image.1 hmem
  have hl := (mem_filter.1 hx).2
  have hx2 : x ∈ Ω 2 := (Nat.findGreatest_eq_iff.1 hl).2.1 (by norm_num)
  rw [h2, mem_filter] at hx2
  have hv := congrArg (fun v ↦ (v 0).val) hxw
  simp only [val_towerIndex (L := 3) (N := 3) (show 0 ≤ 2 by norm_num)] at hv
  have e : ((0 + Pi.single 0 1 : Fin 1 → ZMod (towerSize 3 3 0)) 0).val = 1 := by decide
  have h := hv.trans e
  norm_num at h
  omega

/-- info:
'LatticeGauge.single_notMem_levelSites_twoLevel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms single_notMem_levelSites_twoLevel

/-- **The sub-blocks of the block `e₀` are in `Λ₁`**: a site `v` of level `1` with
`⌊v / 3⌋ = 1` is the block of the fine site `3 v + 1`, of layer `1`. -/
theorem mem_levelSites_twoLevel_one {Ω : ℕ → Finset (Fin 1 → ZMod (towerSize 3 3 2))}
    (h0 : Ω 0 = univ) (h1 : Ω 1 = univ) (h2 : Ω 2 = univ.filter fun x ↦ (x 0).val / 9 = 0)
    (v : Fin 1 → ZMod (towerSize 3 3 1)) (hv : towerIndex 3 3 1 0 v = 0 + Pi.single 0 1) :
    v ∈ levelSites 3 3 2 Ω 1 := by
  have hv' : (v 0).val / 3 = 1 := by
    have h := congrArg (fun u ↦ (u 0).val) hv
    simp only [val_towerIndex (L := 3) (N := 3) (show 0 ≤ 1 by norm_num)] at h
    have e : ((0 + Pi.single 0 1 : Fin 1 → ZMod (towerSize 3 3 0)) 0).val = 1 := by decide
    have h' := h.trans e
    norm_num at h'
    exact h'
  have hvlt : ∀ μ, (v μ).val < 9 := fun μ ↦ ZMod.val_lt (v μ)
  let x : Fin 1 → ZMod (towerSize 3 3 2) := fun μ ↦ ((3 * (v μ).val + 1 : ℕ) :
    ZMod (towerSize 3 3 2))
  have hxv : ∀ μ, (x μ).val = 3 * (v μ).val + 1 := fun μ ↦
    ZMod.val_natCast_of_lt (by have := hvlt μ; change 3 * (v μ).val + 1 < 27; omega)
  have hx2 : x ∉ Ω 2 := by
    rw [h2, mem_filter]
    rintro ⟨-, h⟩
    rw [hxv] at h
    omega
  refine mem_image.2 ⟨x, mem_filter.2 ⟨by rw [h0]; exact mem_univ _,
    layer_twoLevel_of_notMem h1 hx2⟩, ?_⟩
  funext μ
  apply ZMod.val_injective
  rw [val_towerIndex (show 1 ≤ 2 by norm_num), hxv]
  change (3 * (v μ).val + 1) / 3 = (v μ).val
  omega

/-- info:
'LatticeGauge.mem_levelSites_twoLevel_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_levelSites_twoLevel_one

/-- **The straight-line averages of the witness field vanish**: `f = δ_{13} - δ_{14}` on
`(ℤ/27)^1` is a dipole inside the block `4` of side `3`. -/
theorem torusLineAverage_twoLevel (f : (Fin 1 → ZMod (towerSize 3 3 2)) → ℝ)
    (hf : f = Pi.single (fun _ ↦ 13) 1 - Pi.single (fun _ ↦ 14) 1) :
    torusLineAverage 3 (towerSize 3 3 1) (gradient (Pi.single · 1) f) = 0 := by
  subst hf
  exact Abelian.torusLineAverage_gradient_single_sub_single_eq_zero (L := 3)
    (M := towerSize 3 3 1) (by decide)

/-- info:
'LatticeGauge.torusLineAverage_twoLevel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms torusLineAverage_twoLevel

/-- **The root average of the witness field at the coarse link `(0, e₀)` is `1`**: it is
`f(c₂(1)) - f(c₂(0)) = f(13) - f(4)`. -/
theorem iterBlockAverage_twoLevel (f : (Fin 1 → ZMod (towerSize 3 3 2)) → ℝ)
    (hf : f = Pi.single (fun _ ↦ 13) 1 - Pi.single (fun _ ↦ 14) 1) :
    iterBlockAverage 3 3 2 (gradient (Pi.single · 1) f) ⟨0, 0⟩ = 1 := by
  rw [iterBlockAverage_gradient, gradient_apply]
  change f (iterCentre 3 3 2 (0 + Pi.single 0 1)) - f (iterCentre 3 3 2 0) = 1
  rw [show iterCentre 3 3 2 (0 + Pi.single 0 1 : Fin 1 → ZMod 3) =
      (fun _ ↦ 13 : Fin 1 → ZMod (towerSize 3 3 2)) from by decide,
    show iterCentre 3 3 2 (0 : Fin 1 → ZMod 3) =
      (fun _ ↦ 4 : Fin 1 → ZMod (towerSize 3 3 2)) from by decide, hf]
  rw [Pi.sub_apply, Pi.sub_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (show (fun _ ↦ 13 : Fin 1 → ZMod (towerSize 3 3 2)) ≠ fun _ ↦ 14 by decide),
    Pi.single_eq_of_ne (show (fun _ ↦ 4 : Fin 1 → ZMod (towerSize 3 3 2)) ≠ fun _ ↦ 13 by decide),
    Pi.single_eq_of_ne (show (fun _ ↦ 4 : Fin 1 → ZMod (towerSize 3 3 2)) ≠ fun _ ↦ 14 by decide)]
  norm_num

/-- info:
'LatticeGauge.iterBlockAverage_twoLevel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterBlockAverage_twoLevel

/-- **The prescribed value at the entering block `e₀` is `-1`**: the contour potential of two
steps of the witness field there is `P₁ (Q f) + P₁ f (c₁ e₀) = 0 - f(c₂(e₀)) = -f(13)`. -/
theorem iterContourPotential_twoLevel (f : (Fin 1 → ZMod (towerSize 3 3 2)) → ℝ)
    (hf : f = Pi.single (fun _ ↦ 13) 1 - Pi.single (fun _ ↦ 14) 1) :
    iterContourPotential 3 3 2 (gradient (Pi.single · 1) f) (0 + Pi.single 0 1) = -1 := by
  have hl := torusLineAverage_twoLevel f hf
  change iterContourPotential 3 3 1
      (torusLineAverage 3 (towerSize 3 3 1) (gradient (Pi.single · 1) f)) (0 + Pi.single 0 1) +
    contourPotential 3 (towerSize 3 3 1) (gradient (Pi.single · 1) f)
      (iterCentre 3 3 1 (0 + Pi.single 0 1)) = -1
  rw [hl]
  have h0 : iterContourPotential 3 3 1
      (0 : LatticeLink (Fin 1 → ZMod (towerSize 3 3 1)) (Fin 1) → ℝ) (0 + Pi.single 0 1) = 0 := by
    rw [← iterContourPotentialₗ_apply, map_zero]
    rfl
  rw [h0, zero_add]
  have hc : contourPotential 3 (towerSize 3 3 1) (gradient (Pi.single · 1) f)
      (iterCentre 3 3 1 (0 + Pi.single 0 1)) =
      -f (torusBlockCenter 3 (towerSize 3 3 1) (iterCentre 3 3 1 (0 + Pi.single 0 1))) := by
    subst hf
    exact Abelian.contourPotential_gradient_single_sub_single (L := 3) (M := towerSize 3 3 1)
      (by decide) _
  rw [hc]
  change -f (iterCentre 3 3 2 (0 + Pi.single 0 1)) = -1
  rw [show iterCentre 3 3 2 (0 + Pi.single 0 1 : Fin 1 → ZMod 3) =
      (fun _ ↦ 13 : Fin 1 → ZMod (towerSize 3 3 2)) from by decide, hf, Pi.sub_apply,
    Pi.single_eq_same,
    Pi.single_eq_of_ne (show (fun _ ↦ 13 : Fin 1 → ZMod (towerSize 3 3 2)) ≠ fun _ ↦ 14 by decide)]
  norm_num

/-- info:
'LatticeGauge.iterContourPotential_twoLevel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterContourPotential_twoLevel

/-- **Joint witness of the multi-level kernel transfer at two levels with an entering block**
(`d = 1`, `L = 3`, `N = 3`, `K = 2`, cube side `1`, `ϱ = 6 = 2 d L`): on `(ℤ/27)^1` take
`Ω₀ = Ω₁` the torus and `Ω₂` the nine sites of the block `0` of side `9` (so `Λ₀ = ∅`,
`levelSites_twoLevel_two`); and the field
`X = ∇(δ_{13} - δ_{14})`, `13` the fine centre of the block `e₀` of the coarsest level. Then,
together:
* the domains form a domain sequence (`isDomainSequence_twoLevel`);
* the straight-line averages of `X` vanish on every retained bond of every level (at the levels
  `0` and `1` everywhere: `X` is the gradient of a dipole inside one block of side `3`; the finest
  level has no retained bond);
* `(0, e₀)` is a retained bond of the level `0`, and the root average of `X` there is `1`;
* its end point `e₀` is ENTERING: it is not in `Λ₂`, every sub-block of level `1` of it lies in
  `Λ₁`, and the prescribed value there, the contour potential of two steps of `X` at `e₀`, is
  `-1 ≠ 0`;
* the root averages of `X + ∇χ`, `χ = retainedKernelGauge`, vanish on every retained bond of every
  level (`iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero`; the finest level has none).
The separation premise `ϱ ≥ 2 d L` holds here with the separation vacuous (`Ω₀ = Ω₁` is the
torus); its satisfiability in the separated regime of the leaf is not shown here.

Exercises: (i)+(iii): the premises hold jointly; the root average `1` at `(0, e₀)` and the
entering prescribed value `P = -1` are nonzero conjuncts of this example. Degenerate aspects: the
separation is vacuous, the line averages of `X` vanish globally (not only on the retained bonds),
and `Λ₀ = ∅`. -/
theorem iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero_witness_twoLevel
    (Ω : ℕ → Finset (Fin 1 → ZMod (towerSize 3 3 2))) (h0 : Ω 0 = univ) (h1 : Ω 1 = univ)
    (h2 : Ω 2 = univ.filter fun x ↦ (x 0).val / 9 = 0)
    (f : (Fin 1 → ZMod (towerSize 3 3 2)) → ℝ)
    (hf : f = Pi.single (fun _ ↦ 13) 1 - Pi.single (fun _ ↦ 14) 1) :
    IsDomainSequence 3 3 2 1 6 Ω ∧
      (∀ (i : Fin (2 + 1)), ∀ b ∈ retainedBonds 3 3 2 Ω i,
        iterLineAverage 3 (towerSize 3 3 i) (2 - i)
          (linkTransport (towerSize_eq_towerSize_towerSize_sub 3 3 (Nat.le_of_lt_succ i.2))
            (gradient (Pi.single · 1) f)) b = 0) ∧
      (⟨0, 0⟩ : LatticeLink (Fin 1 → ZMod (towerSize 3 3 (0 : Fin (2 + 1)))) (Fin 1)) ∈
        retainedBonds 3 3 2 Ω 0 ∧
      iterBlockAverage 3 (towerSize 3 3 (0 : Fin (2 + 1))) (2 - (0 : Fin (2 + 1)))
          (linkTransport (towerSize_eq_towerSize_towerSize_sub 3 3
            (Nat.le_of_lt_succ (0 : Fin (2 + 1)).2)) (gradient (Pi.single · 1) f)) ⟨0, 0⟩ = 1 ∧
      (0 + Pi.single 0 1 : Fin 1 → ZMod (towerSize 3 3 0)) ∉ levelSites 3 3 2 Ω 0 ∧
      (∀ v : Fin 1 → ZMod (towerSize 3 3 1), towerIndex 3 3 1 0 v = 0 + Pi.single 0 1 →
        v ∈ levelSites 3 3 2 Ω 1) ∧
      iterContourPotential 3 (towerSize 3 3 0) (2 - 0)
          (linkTransport (towerSize_eq_towerSize_towerSize_sub 3 3 (Nat.zero_le 2))
            (gradient (Pi.single · 1) f)) (0 + Pi.single 0 1) = -1 ∧
      ∀ (i : Fin (2 + 1)), ∀ b ∈ retainedBonds 3 3 2 Ω i,
        iterBlockAverage 3 (towerSize 3 3 i) (2 - i)
          (linkTransport (towerSize_eq_towerSize_towerSize_sub 3 3 (Nat.le_of_lt_succ i.2))
            (gradient (Pi.single · 1) f + gradient (Pi.single · 1)
              (retainedKernelGauge 3 3 2 Ω (gradient (Pi.single · 1) f)))) b = 0 := by
  have hΩ := isDomainSequence_twoLevel 6 h0 h1 h2
  have hl := torusLineAverage_twoLevel f hf
  have hX : ∀ (i : Fin (2 + 1)), ∀ b ∈ retainedBonds 3 3 2 Ω i,
      iterLineAverage 3 (towerSize 3 3 i) (2 - i)
        (linkTransport (towerSize_eq_towerSize_towerSize_sub 3 3 (Nat.le_of_lt_succ i.2))
          (gradient (Pi.single · 1) f)) b = 0 := by
    intro i b hb
    fin_cases i
    · change iterLineAverage 3 3 1
        (torusLineAverage 3 (towerSize 3 3 1) (gradient (Pi.single · 1) f)) b = 0
      rw [hl, map_zero]
      rfl
    · change torusLineAverage 3 (towerSize 3 3 1) (gradient (Pi.single · 1) f) b = 0
      rw [hl]
      rfl
    · exfalso
      rw [mem_retainedBonds] at hb
      rcases hb.1 with h | h
      · exact (eq_empty_iff_forall_notMem.1 (levelSites_twoLevel_two h1)) _ h
      · exact (eq_empty_iff_forall_notMem.1 (levelSites_twoLevel_two h1)) _ h
  have hin : ∀ y, y ∉ levelInnerSites 3 3 2 Ω 0 := fun y ↦ by
    rw [levelInnerSites_zero]
    exact Finset.notMem_empty y
  have hb0 : (⟨0, 0⟩ : LatticeLink (Fin 1 → ZMod (towerSize 3 3 (0 : Fin (2 + 1)))) (Fin 1)) ∈
      retainedBonds 3 3 2 Ω 0 :=
    mem_retainedBonds.2 ⟨Or.inl (zero_mem_levelSites_twoLevel h0 h2), hin _, hin _⟩
  refine ⟨hΩ, hX, hb0, ?_, single_notMem_levelSites_twoLevel h2,
    mem_levelSites_twoLevel_one h0 h1 h2, ?_, fun i b hb ↦
      iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero ⟨1, rfl⟩ hΩ (by norm_num) _ hX
        i b hb⟩
  · change iterBlockAverage 3 3 2 (gradient (Pi.single · 1) f) ⟨0, 0⟩ = 1
    exact iterBlockAverage_twoLevel f hf
  · change iterContourPotential 3 3 2 (gradient (Pi.single · 1) f) (0 + Pi.single 0 1) = -1
    exact iterContourPotential_twoLevel f hf

/-- info:
'LatticeGauge.iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero_witness_twoLevel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterBlockAverage_add_gradient_retainedKernelGauge_eq_zero_witness_twoLevel

end TwoLevel

end LatticeGauge
