/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Ring

/-!
# The cylinder of a rectangular torus along a coordinate direction

The rectangular torus `∏ᵢ ℤ/Nᵢ` unrolled along the direction `μ` is the cylinder
`ℤ × ∏_{i ≠ μ} ℤ/Nᵢ` (`AxisCylinder`). It carries

* the projection of the lattice, `v ↦ (v μ, (v i mod Nᵢ)_{i ≠ μ})` (`axisCylinderHom`);
* the projection onto the torus (`axisProj`), with `axisProj ∘ axisCylinderHom` the reduction of
  every coordinate (`axisProj_axisCylinderHom`); it is onto (`surjective_axisProj`), with kernel
  the multiples of the closing vector `(N μ, 0)` (`exists_eq_zsmul_of_axisProj_eq_zero`);
* the doubled height `(t, y) ↦ 2 t` (`axisHeight`), `2 v_μ` on the lattice
  (`axisHeight_axisCylinderHom`), whose fibres are finite (`finite_axisHeight_preimage`).

Along the cylinder, **the alternating chain of width `p`** (`axisChain`, `axisChainClass`):
the points `s_j = (⌊j/2⌋ p, 0)` with the offsets `0` (`j` even) and `p` (`j` odd), so that the
`j`-th level is `h(s_j) + o_j = j p` (`axisChain_level`): the walls `x_μ = j p / 2` of the cells
of width `p / 2`, site planes for even `j` and, for odd `p`, link planes for odd `j`. The chain of
`2 K` slabs closes on the torus of side `N μ = K p` (`axisChain_last_sub_zero`).
-/

@[expose] public section

namespace CubicalCochain

variable {ι : Type*} [DecidableEq ι] (N : ι → ℕ) (μ : ι)

/-- **The cylinder of the rectangular torus `∏ᵢ ℤ/Nᵢ` along the direction `μ`**:
`ℤ × ∏_{i ≠ μ} ℤ/Nᵢ`. -/
abbrev AxisCylinder := ℤ × ((i : {i // i ≠ μ}) → ZMod (N i))

omit [DecidableEq ι] in
/-- **The projection of the lattice onto the cylinder**: `v ↦ (v μ, (v i mod Nᵢ)_{i ≠ μ})`. -/
def axisCylinderHom : (ι → ℤ) →+ AxisCylinder N μ where
  toFun v := (v μ, fun i : {i // i ≠ μ} ↦ (v i : ZMod (N i)))
  map_zero' := by
    ext i <;> simp
  map_add' v w := by
    ext i <;> simp

omit [DecidableEq ι] in
@[simp]
theorem axisCylinderHom_apply (v : ι → ℤ) :
    axisCylinderHom N μ v = (v μ, fun i : {i // i ≠ μ} ↦ (v i : ZMod (N i))) :=
  rfl

/-- **The projection of the cylinder onto the torus**: the coordinate along `μ` is reduced mod
`N μ`. -/
def axisProj : AxisCylinder N μ →+ ∀ i, ZMod (N i) where
  toFun x i := if hi : i = μ then (x.1 : ZMod (N i)) else x.2 ⟨i, hi⟩
  map_zero' := by
    funext i
    by_cases hi : i = μ
    · subst hi
      simp
    · simp [hi]
  map_add' x y := by
    funext i
    by_cases hi : i = μ
    · subst hi
      simp
    · simp [hi]

theorem axisProj_apply (x : AxisCylinder N μ) (i : ι) :
    axisProj N μ x i = if hi : i = μ then (x.1 : ZMod (N i)) else x.2 ⟨i, hi⟩ :=
  rfl

omit [DecidableEq ι] in
/-- **The doubled height along `μ`**: `(t, y) ↦ 2 t`. -/
def axisHeight : AxisCylinder N μ →+ ℤ :=
  (2 : ℤ) • AddMonoidHom.fst ℤ _

omit [DecidableEq ι] in
@[simp]
theorem axisHeight_apply (x : AxisCylinder N μ) : axisHeight N μ x = 2 * x.1 :=
  rfl

/-- The projection of the lattice onto the torus through the cylinder reduces every coordinate. -/
theorem axisProj_axisCylinderHom (v : ι → ℤ) :
    axisProj N μ (axisCylinderHom N μ v) = fun i ↦ (v i : ZMod (N i)) := by
  funext i
  rw [axisProj_apply]
  split_ifs with hi
  · subst hi
    rfl
  · rfl

omit [DecidableEq ι] in
theorem axisHeight_axisCylinderHom (v : ι → ℤ) :
    axisHeight N μ (axisCylinderHom N μ v) = 2 * v μ :=
  rfl

/-- **The projection onto the torus is onto.** -/
theorem surjective_axisProj : Function.Surjective (axisProj N μ) := by
  intro z
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective (z μ)
  refine ⟨(t, fun i ↦ z i), funext fun i ↦ ?_⟩
  rw [axisProj_apply]
  split_ifs with hi
  · subst hi
    exact ht
  · rfl

/-- The closing vector `(N μ, 0)` of the cylinder. -/
theorem axisCylinderHom_single_self :
    axisCylinderHom N μ (Pi.single μ (N μ : ℤ)) = ((N μ : ℤ), 0) := by
  rw [axisCylinderHom_apply]
  ext i
  · simp
  · simp [Pi.single_eq_of_ne i.2]

/-- **The kernel of the projection onto the torus** is the multiples of the closing vector
`(N μ, 0)`. -/
theorem exists_eq_zsmul_of_axisProj_eq_zero (x : AxisCylinder N μ) (hx : axisProj N μ x = 0) :
    ∃ k : ℤ, x = k • axisCylinderHom N μ (Pi.single μ (N μ : ℤ)) := by
  have h0 := congrFun hx μ
  rw [axisProj_apply, dite_eq_left rfl, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  obtain ⟨k, hk⟩ := h0
  refine ⟨k, ?_⟩
  rw [axisCylinderHom_single_self]
  ext i
  · simp [hk, mul_comm]
  · have := congrFun hx i
    rw [axisProj_apply, dite_eq_right i.2, Pi.zero_apply] at this
    simp [this]

theorem axisProj_axisCylinderHom_single_self :
    axisProj N μ (axisCylinderHom N μ (Pi.single μ (N μ : ℤ))) = 0 := by
  rw [axisProj_axisCylinderHom]
  funext i
  rcases eq_or_ne i μ with rfl | hi
  · simp
  · simp [Pi.single_eq_of_ne hi]

omit [DecidableEq ι] in
/-- **The fibres of the height are finite.** -/
theorem finite_axisHeight_preimage [Finite ι] [∀ i, NeZero (N i)] (t : ℤ) :
    (axisHeight N μ ⁻¹' {t}).Finite := by
  refine ((Set.finite_singleton (t / 2)).prod Set.finite_univ).subset fun x hx ↦ ?_
  simp only [Set.mem_preimage, axisHeight_apply, Set.mem_singleton_iff] at hx
  exact ⟨by simp only [Set.mem_singleton_iff]; omega, Set.mem_univ _⟩

/-! ### The alternating chain of width `p` -/

/-- **The points of the alternating chain of width `p`**: `s_j = (⌊j/2⌋ p, 0)`. -/
def axisChain (p : ℕ) {r : ℕ} (j : Fin (r + 1)) : AxisCylinder N μ :=
  axisCylinderHom N μ (Pi.single μ (((j : ℕ) / 2 * p : ℕ) : ℤ))

/-- **The class of the level `j` of the alternating chain**: `j mod 2` (site wall or link
wall). -/
def axisChainClass {r : ℕ} (j : Fin (r + 1)) : Fin 2 :=
  ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩

/-- **The offsets of the two classes**: `0` and `p`. -/
def axisChainOffset (p : ℕ) (q : Fin 2) : ℤ :=
  (q : ℕ) * p

theorem axisHeight_axisChain (p : ℕ) {r : ℕ} (j : Fin (r + 1)) :
    axisHeight N μ (axisChain N μ p j) = 2 * (((j : ℕ) / 2 * p : ℕ) : ℤ) := by
  rw [axisChain, axisHeight_axisCylinderHom, Pi.single_eq_same]

/-- **The `j`-th level of the alternating chain is `j p`.** -/
theorem axisChain_level (p : ℕ) {r : ℕ} (j : Fin (r + 1)) :
    axisHeight N μ (axisChain N μ p j) + axisChainOffset p (axisChainClass j) = (j : ℕ) * p := by
  rw [axisHeight_axisChain, axisChainOffset, axisChainClass]
  have h : 2 * ((j : ℕ) / 2 * p) + (j : ℕ) % 2 * p = (j : ℕ) * p := by
    have := Nat.div_add_mod (j : ℕ) 2
    calc 2 * ((j : ℕ) / 2 * p) + (j : ℕ) % 2 * p = (2 * ((j : ℕ) / 2) + (j : ℕ) % 2) * p := by
          ring
      _ = (j : ℕ) * p := by rw [this]
  show (2 : ℤ) * (((j : ℕ) / 2 * p : ℕ) : ℤ) + (((j : ℕ) % 2 : ℕ) : ℤ) * (p : ℤ) =
    ((j : ℕ) : ℤ) * p
  exact_mod_cast h

/-- **The levels of the alternating chain increase** for `p > 0`. -/
theorem strictMono_axisChain_level {p : ℕ} (hp : 0 < p) {r : ℕ} :
    StrictMono fun j : Fin (r + 1) ↦
      axisHeight N μ (axisChain N μ p j) + axisChainOffset p (axisChainClass j) := by
  intro i j hij
  simp only [axisChain_level]
  have : (i : ℕ) < j := hij
  exact_mod_cast Nat.mul_lt_mul_of_pos_right this hp

/-- **The alternating chain of `2 K` slabs closes on the torus of side `K p`.** -/
theorem axisChain_last_sub_zero (p K : ℕ) (hN : N μ = K * p) :
    axisChain N μ p (Fin.last (2 * K)) - axisChain N μ p (0 : Fin (2 * K + 1)) =
      axisCylinderHom N μ (Pi.single μ (N μ : ℤ)) := by
  rw [axisChain, axisChain, ← map_sub, Fin.val_last, Fin.val_zero, Nat.zero_div, zero_mul,
    Nat.cast_zero, Pi.single_zero, sub_zero, hN,
    show 2 * K / 2 * p = K * p by rw [Nat.mul_div_cancel_left _ two_pos]]

/-- The alternating chain of `2 K` slabs ends on a site wall, like it starts. -/
theorem axisChainClass_last (K : ℕ) :
    axisChainClass (Fin.last (2 * K)) = axisChainClass (0 : Fin (2 * K + 1)) := by
  simp [axisChainClass, Fin.ext_iff]

end CubicalCochain
