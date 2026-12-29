/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClassEdgeContact
public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialContinuationEdgeContact

/-!
# Finding F3 at a wall-connected family of cubes: a pair of Bałaban's spaces by vacuity

Review RV114 finding F3 (MAJOR; coordinator ruling 34 item 3; BAL-RG r38 order (A)), compiled at
a localization domain of the print. T. Bałaban, CMP 109 (1987): §0 (extract line 177) a
localization domain is a union of a connected family of cubes of `π_j`, "two consecutive cubes have
a common wall, i.e. their intersection is a `d-1`-dimensional cube"; §1 (1.10)–(1.16) the spaces
`𝒰^c_j(X, α₀, α₁)` (`balabanSet`); p. 250 (extract §0 line 19) names the bonds and plaquettes
INTERSECTING `X` (which plaquettes (1.11), (1.14) range over is a READING, review RV117 A1).

F3 AT A WALL-CONNECTED FAMILY (reviews RV114 F3, RV117 A1). COMPILED: the pair lies in the
Lean class (i)–(iii) (plaquettes LYING ON the domain; cube gauge per box) and in `balabanSet`; a
plaquette with a corner in the domain has holonomy `w`; no axial continuation and no real axial
minimiser at `εᵥ ≤ ‖w − 1‖/2`. At this family `X̃^{-2}` is empty: (1.16) bounds nothing and the
tower condition holds for every pair of (i)–(iii), so the witness does not show a pair admitted by
the universal form of (iv) where (1.16) bounds something. NOT COMPILED, INFERRED: that the pair is
outside the print's class. CMP 109 §0 (p. 250) names the plaquettes intersecting `X`, and §1
defines `𝐔` at the bonds intersecting `X` only; on a plaquette of `X` with a bond that does not
intersect `X` the print defines nothing. Under the readings of (1.11), (1.14) on the intersecting
plaquettes (a field on the torus, or an extension off the bonds of `X`) the pair is outside
the class at every representative once `‖w − 1‖ ≥ 2 α₀ ξ² + e^{6 ξ α₁} − 1` (by hand); under the
reading on the plaquettes whose four bonds intersect `X`, the Lean class, it satisfies (i)–(iii).

The family: the five cubes of `π_j` with indices `(0,1,0)`, `(0,1,1)`, `(1,1,1)`, `(1,0,1)`,
`(1,0,0)` in the directions `(μ, ν, κ)` (other indices `0`), of side `s = M L^j ≥ 2` on a torus of
at least `3 s` sites per direction. Consecutive cubes share a wall (their indices differ by one
unit vector); the first and the last meet only along the codimension-2 edge `{s} × {s} × [0, s]`.
At the edge: `z = (s - 1, s - 1, 0)` and `y = z + e_μ + e_ν` outside, `A = z + e_ν`,
`B = z + e_μ` inside. The field of Example X (`w` on `A → y`, `w⁻¹` on `z → A`, `1` elsewhere):

* `cubeSites_edge_facts`: the neighbourhood of the edge in every family of cubes containing the
  cubes `e_ν`, `e_μ` and avoiding the cubes `(0,0,·)` and `(1,1,c)`, `c ≠ 1` (the five cubes do,
  `fiveCubes_index_facts`);
* `not_isAxialContinuation_and_not_isDomainAxialMinimiser_of_edge`: on every maximal subsequence
  of CMP 109 (iv) there is no axial continuation and no real axial minimiser at the class constant;
* `exists_wallConnected_mem_balabanSet_not_isAxialContinuation` (THE COMBINED STATEMENT): the pair
  `(U, 0)` lies in `balabanSet` (conditions (i)–(iii) as formalised, the cube gauge per box, and the
  tower condition (iv) BY VACUITY) at every depth `K`, level `j`, separation `ϱ ≥ 1`, positive
  radii and cube-gauge bound and every class constant `εᵥ ≤ ‖w - 1‖ / 2`, while no axial
  continuation and no real axial minimiser exists; and the plaquette at `A` in the directions
  `μ, ν` intersects the domain with holonomy `w` (under the torus-field reading of (1.14), a
  READING, the pair is outside the class at this representative once `‖w - 1‖ ≥ α₀ ξ²`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

section Cubes

variable {T s Nc : ℕ}

omit [Fintype ι] [LinearOrder ι] in
/-- **The cube index of a coordinate below the side is `0`.** -/
theorem cubeIndex_apply_eq_zero_of_val_lt {x : ι → ZMod T} {c : ι} (h : (x c).val < s) :
    cubeIndex s Nc x c = 0 := by
  simp [cubeIndex, Nat.div_eq_of_lt h]

omit [Fintype ι] [LinearOrder ι] in
/-- **The cube index of a coordinate in `[s, 2 s)` is `1`.** -/
theorem cubeIndex_apply_eq_one_of_val {x : ι → ZMod T} {c : ι} (h₁ : s ≤ (x c).val)
    (h₂ : (x c).val < 2 * s) : cubeIndex s Nc x c = 1 := by
  have hk : (x c).val / s = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  simp [cubeIndex, hk]

omit [Fintype ι] [LinearOrder ι] in
/-- **The cube index of a coordinate at least `2 s` is not `1`** on a torus `ℤ/T` of at least three
cubes (`T / s = Nc ≥ 3`): the index lies in `[2, Nc]`, so modulo `Nc` it is `0` or at least `2`. -/
theorem cubeIndex_apply_ne_one_of_two_mul_le [NeZero T] (hNc : T / s = Nc) (h3 : 3 ≤ Nc)
    {x : ι → ZMod T} {c : ι} (h : 2 * s ≤ (x c).val) : cubeIndex s Nc x c ≠ 1 := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0, Nat.div_zero] at hNc
      omega
    · exact h0
  have : Fact (1 < Nc) := ⟨by omega⟩
  have hk2 : 2 ≤ (x c).val / s := (Nat.le_div_iff_mul_le hs).2 h
  have hkN : (x c).val / s ≤ Nc := by
    rw [← hNc]
    exact Nat.div_le_div_right (ZMod.val_lt (x c)).le
  intro h1
  have h' := congrArg ZMod.val h1
  simp only [cubeIndex, ZMod.val_natCast, ZMod.val_one] at h'
  rcases Nat.lt_or_ge ((x c).val / s) Nc with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h'
    omega
  · rw [le_antisymm hkN hge, Nat.mod_self] at h'
    omega

omit [Fintype ι] [LinearOrder ι] in
/-- **Sites below the side in `μ` and `ν` are outside** every family of cubes whose members have
the index `1` in `μ` or in `ν`. -/
theorem notMem_cubeSites_of_val_lt (hNc : 1 < Nc) {Xc : Set (ι → ZMod Nc)} {μ ν : ι}
    (hX : ∀ c ∈ Xc, c μ = 1 ∨ c ν = 1) {x : ι → ZMod T} (hμ : (x μ).val < s)
    (hν : (x ν).val < s) : x ∉ cubeSites s Nc Xc := fun hx ↦ by
  have : Fact (1 < Nc) := ⟨hNc⟩
  rcases hX (cubeIndex s Nc x) hx with h | h
  · rw [cubeIndex_apply_eq_zero_of_val_lt hμ] at h
    exact zero_ne_one h
  · rw [cubeIndex_apply_eq_zero_of_val_lt hν] at h
    exact zero_ne_one h

omit [Fintype ι] [LinearOrder ι] in
/-- **Sites in `[s, 2 s)` in `μ` and `ν`, and not in `[s, 2 s)` in `κ`, are outside** every
family of cubes whose members have the index `0` in `μ` or in `ν`, or `1` in `κ` (a torus of at
least three cubes). -/
theorem notMem_cubeSites_of_val_mem [NeZero T] (hNc : T / s = Nc) (h3 : 3 ≤ Nc)
    {Xc : Set (ι → ZMod Nc)} {μ ν κ : ι} (hX : ∀ c ∈ Xc, c μ = 0 ∨ c ν = 0 ∨ c κ = 1)
    {x : ι → ZMod T} (hμ₁ : s ≤ (x μ).val) (hμ₂ : (x μ).val < 2 * s) (hν₁ : s ≤ (x ν).val)
    (hν₂ : (x ν).val < 2 * s) (hκ : (x κ).val < s ∨ 2 * s ≤ (x κ).val) :
    x ∉ cubeSites s Nc Xc := fun hx ↦ by
  have : Fact (1 < Nc) := ⟨by omega⟩
  rcases hX (cubeIndex s Nc x) hx with h | h | h
  · rw [cubeIndex_apply_eq_one_of_val hμ₁ hμ₂] at h
    exact one_ne_zero h
  · rw [cubeIndex_apply_eq_one_of_val hν₁ hν₂] at h
    exact one_ne_zero h
  · rcases hκ with hκ | hκ
    · rw [cubeIndex_apply_eq_zero_of_val_lt hκ] at h
      exact zero_ne_one h
    · exact cubeIndex_apply_ne_one_of_two_mul_le hNc h3 hκ h

omit [Fintype ι] in
/-- **The cube of a site with index `1` in `ν` and `0` elsewhere** is the cube `e_ν`. -/
theorem cubeIndex_eq_single_of_val {x : ι → ZMod T} {ν : ι} (h₁ : s ≤ (x ν).val)
    (h₂ : (x ν).val < 2 * s) (h₀ : ∀ c, c ≠ ν → (x c).val < s) :
    cubeIndex s Nc x = Pi.single ν 1 := by
  funext c
  rcases eq_or_ne c ν with rfl | hc
  · rw [cubeIndex_apply_eq_one_of_val h₁ h₂, Pi.single_eq_same]
  · rw [cubeIndex_apply_eq_zero_of_val_lt (h₀ c hc), Pi.single_eq_of_ne hc]

omit [Fintype ι] in
/-- **The corner of the edge**: on a torus `ℤ/T` with `3 s ≤ T`, `2 ≤ s`, the site with the
coordinates `s - 1` in `μ` and `ν` and `0` elsewhere. -/
theorem exists_edge_corner [NeZero T] (hs : 2 ≤ s) (hT : 3 * s ≤ T) {μ ν : ι} (hμν : μ ≠ ν) :
    ∃ z : ι → ZMod T, (z μ).val = s - 1 ∧ (z ν).val = s - 1 ∧
      ∀ c, c ≠ μ → c ≠ ν → z c = 0 := by
  have hv : (((s - 1 : ℕ) : ZMod T)).val = s - 1 := ZMod.val_natCast_of_lt (by omega)
  refine ⟨Pi.single μ ((s - 1 : ℕ) : ZMod T) + Pi.single ν ((s - 1 : ℕ) : ZMod T), ?_, ?_,
    fun c hcμ hcν ↦ ?_⟩
  · rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hμν, add_zero, hv]
  · rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hμν.symm, zero_add, hv]
  · rw [Pi.add_apply, Pi.single_eq_of_ne hcμ, Pi.single_eq_of_ne hcν, add_zero]

omit [Fintype ι] in
/-- **The neighbourhood of the edge in a family of cubes** (the hypotheses of
`isRegularDecomposition_of_edge` and `towerCondition_of_edge`). On a torus `ℤ/T` with cubes of
side `s ≥ 2`, `T / s = Nc` and `3 s ≤ T`, for distinct directions `μ, ν, κ`, a family `Xc` of
cubes containing the cubes `e_ν`, `e_μ` whose members have the index `1` in `μ` or `ν` and the
index `0` in `μ` or `ν` or `1` in `κ`, and the corner `z` (coordinates `s - 1` in `μ`, `ν`, `0`
elsewhere): `A = z + e_ν`, `B = z + e_μ`, `A + e_κ`, `B + e_κ` are in the sites `Ξ` of `Xc`,
`z`, `y = z + e_μ + e_ν` are not, no `z - e_d` and no `y + e_d` is in `Ξ`, and `z + e_d`,
`y - e_d` are in `Ξ` only for `d ∈ {μ, ν}`. -/
theorem cubeSites_edge_facts [NeZero T] (hs : 2 ≤ s) (hT : 3 * s ≤ T) (hNc : T / s = Nc)
    {μ ν κ : ι} (hμν : μ ≠ ν) (hμκ : μ ≠ κ) (hνκ : ν ≠ κ) {Xc : Set (ι → ZMod Nc)}
    (hX₁ : ∀ c ∈ Xc, c μ = 1 ∨ c ν = 1) (hX₂ : ∀ c ∈ Xc, c μ = 0 ∨ c ν = 0 ∨ c κ = 1)
    (hXν : (Pi.single ν 1 : ι → ZMod Nc) ∈ Xc) (hXμ : (Pi.single μ 1 : ι → ZMod Nc) ∈ Xc)
    {z : ι → ZMod T} (hzμ : (z μ).val = s - 1) (hzν : (z ν).val = s - 1)
    (hz₀ : ∀ c, c ≠ μ → c ≠ ν → z c = 0) :
    z + Pi.single ν 1 ∈ cubeSites s Nc Xc ∧ z + Pi.single μ 1 ∈ cubeSites s Nc Xc ∧
      z + Pi.single ν 1 + Pi.single κ 1 ∈ cubeSites s Nc Xc ∧
      z + Pi.single μ 1 + Pi.single κ 1 ∈ cubeSites s Nc Xc ∧ z ∉ cubeSites s Nc Xc ∧
      z + Pi.single μ 1 + Pi.single ν 1 ∉ cubeSites s Nc Xc ∧
      (∀ d, z - Pi.single d 1 ∉ cubeSites s Nc Xc) ∧
      (∀ d, z + Pi.single d 1 ∈ cubeSites s Nc Xc → d = μ ∨ d = ν) ∧
      (∀ d, z + Pi.single μ 1 + Pi.single ν 1 + Pi.single d 1 ∉ cubeSites s Nc Xc) ∧
      (∀ d, z + Pi.single μ 1 + Pi.single ν 1 - Pi.single d 1 ∈ cubeSites s Nc Xc →
        d = μ ∨ d = ν) := by
  have : Fact (1 < T) := ⟨by omega⟩
  have hNc3 : 3 ≤ Nc := by
    rw [← hNc]
    exact (Nat.le_div_iff_mul_le (by omega)).2 hT
  have h1 : (1 : ZMod T).val = 1 := ZMod.val_one T
  have hp : ∀ v : ZMod T, v.val + 1 < T → (v + 1).val = v.val + 1 := fun v hv ↦ by
    rw [ZMod.val_add_of_lt (by rw [h1]; exact hv), h1]
  have hm : ∀ v : ZMod T, 1 ≤ v.val → (v - 1).val = v.val - 1 := fun v hv ↦ by
    rw [ZMod.val_sub (by rw [h1]; exact hv), h1]
  have hneg : (-1 : ZMod T).val = T - 1 := by
    rw [ZMod.neg_val', h1, Nat.mod_eq_of_lt (by omega)]
  have hstep : ∀ (x : ι → ZMod T) (c d : ι),
      (x + Pi.single d 1 : ι → ZMod T) c = x c ∨
        (x + Pi.single d 1 : ι → ZMod T) c = x c + 1 := fun x c d ↦ by
    rcases eq_or_ne c d with rfl | h
    · exact Or.inr (by simp)
    · exact Or.inl (by simp [Pi.single_eq_of_ne h])
  have hstep' : ∀ (x : ι → ZMod T) (c d : ι),
      (x - Pi.single d 1 : ι → ZMod T) c = x c ∨
        (x - Pi.single d 1 : ι → ZMod T) c = x c - 1 := fun x c d ↦ by
    rcases eq_or_ne c d with rfl | h
    · exact Or.inr (by simp)
    · exact Or.inl (by simp [Pi.single_eq_of_ne h])
  have hadd_ne : ∀ (x : ι → ZMod T) (c d : ι), c ≠ d → (x + Pi.single d 1 : ι → ZMod T) c = x c :=
    fun x c d h ↦ by simp [Pi.single_eq_of_ne h]
  have hsub_ne : ∀ (x : ι → ZMod T) (c d : ι), c ≠ d → (x - Pi.single d 1 : ι → ZMod T) c = x c :=
    fun x c d h ↦ by simp [Pi.single_eq_of_ne h]
  have hadd_self : ∀ (x : ι → ZMod T) (c : ι), (x + Pi.single c 1 : ι → ZMod T) c = x c + 1 :=
    fun x c ↦ by simp
  have vadd : ∀ (x : ι → ZMod T) (c d : ι), (x c).val + 1 < T →
      ((x + Pi.single d 1 : ι → ZMod T) c).val = (x c).val ∨
        ((x + Pi.single d 1 : ι → ZMod T) c).val = (x c).val + 1 :=
    fun x c d hc ↦ by
      rcases hstep x c d with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr (hp _ hc)
  have hzκ : z κ = 0 := hz₀ κ hμκ.symm hνκ.symm
  have hzlt : ∀ c, (z c).val < s := fun c ↦ by
    rcases eq_or_ne c μ with rfl | hcμ
    · omega
    rcases eq_or_ne c ν with rfl | hcν
    · omega
    rw [hz₀ c hcμ hcν, ZMod.val_zero]
    omega
  have low : ∀ x : ι → ZMod T, (x μ).val < s → (x ν).val < s → x ∉ cubeSites s Nc Xc :=
    fun x h₁ h₂ ↦ notMem_cubeSites_of_val_lt (by omega) hX₁ h₁ h₂
  have high : ∀ x : ι → ZMod T, s ≤ (x μ).val → (x μ).val < 2 * s → s ≤ (x ν).val →
      (x ν).val < 2 * s → ((x κ).val < s ∨ 2 * s ≤ (x κ).val) → x ∉ cubeSites s Nc Xc :=
    fun x h₁ h₂ h₃ h₄ h₅ ↦ notMem_cubeSites_of_val_mem hNc hNc3 hX₂ h₁ h₂ h₃ h₄ h₅
  have hzμ1 : (z μ + 1).val = s := by
    rw [hp (z μ) (by omega), hzμ]
    omega
  have hzν1 : (z ν + 1).val = s := by
    rw [hp (z ν) (by omega), hzν]
    omega
  have vyμ : ((z + Pi.single μ 1 + Pi.single ν 1 : ι → ZMod T) μ).val = s := by
    rw [hadd_ne _ _ _ hμν, hadd_self, hzμ1]
  have vyν : ((z + Pi.single μ 1 + Pi.single ν 1 : ι → ZMod T) ν).val = s := by
    rw [hadd_self, hadd_ne _ _ _ hμν.symm, hzν1]
  have hyκ : (z + Pi.single μ 1 + Pi.single ν 1 : ι → ZMod T) κ = 0 := by
    rw [hadd_ne _ _ _ hνκ.symm, hadd_ne _ _ _ hμκ.symm, hzκ]
  have vyκ : ((z + Pi.single μ 1 + Pi.single ν 1 : ι → ZMod T) κ).val = 0 := by
    simp only [hyκ, ZMod.val_zero]
  -- `A`, `B`, `A + e_κ`, `B + e_κ` are inside
  have hA : z + Pi.single ν 1 ∈ cubeSites s Nc Xc := by
    have vν : ((z + Pi.single ν 1 : ι → ZMod T) ν).val = s := by rw [hadd_self, hzν1]
    have hidx : cubeIndex s Nc (z + Pi.single ν 1) = Pi.single ν 1 :=
      cubeIndex_eq_single_of_val (by omega) (by omega) fun c hc ↦ by
        rw [hadd_ne _ _ _ hc]
        exact hzlt c
    change cubeIndex s Nc _ ∈ Xc
    rw [hidx]
    exact hXν
  have hB : z + Pi.single μ 1 ∈ cubeSites s Nc Xc := by
    have vμ : ((z + Pi.single μ 1 : ι → ZMod T) μ).val = s := by rw [hadd_self, hzμ1]
    have hidx : cubeIndex s Nc (z + Pi.single μ 1) = Pi.single μ 1 :=
      cubeIndex_eq_single_of_val (by omega) (by omega) fun c hc ↦ by
        rw [hadd_ne _ _ _ hc]
        exact hzlt c
    change cubeIndex s Nc _ ∈ Xc
    rw [hidx]
    exact hXμ
  have hAκ : z + Pi.single ν 1 + Pi.single κ 1 ∈ cubeSites s Nc Xc := by
    have vν : ((z + Pi.single ν 1 + Pi.single κ 1 : ι → ZMod T) ν).val = s := by
      rw [hadd_ne _ _ _ hνκ, hadd_self, hzν1]
    have hidx : cubeIndex s Nc (z + Pi.single ν 1 + Pi.single κ 1) = Pi.single ν 1 :=
      cubeIndex_eq_single_of_val (by omega) (by omega) fun c hc ↦ by
        rcases eq_or_ne c κ with rfl | hcκ
        · rw [hadd_self, hadd_ne _ _ _ hc, hzκ, zero_add, h1]
          omega
        · rw [hadd_ne _ _ _ hcκ, hadd_ne _ _ _ hc]
          exact hzlt c
    change cubeIndex s Nc _ ∈ Xc
    rw [hidx]
    exact hXν
  have hBκ : z + Pi.single μ 1 + Pi.single κ 1 ∈ cubeSites s Nc Xc := by
    have vμ : ((z + Pi.single μ 1 + Pi.single κ 1 : ι → ZMod T) μ).val = s := by
      rw [hadd_ne _ _ _ hμκ, hadd_self, hzμ1]
    have hidx : cubeIndex s Nc (z + Pi.single μ 1 + Pi.single κ 1) = Pi.single μ 1 :=
      cubeIndex_eq_single_of_val (by omega) (by omega) fun c hc ↦ by
        rcases eq_or_ne c κ with rfl | hcκ
        · rw [hadd_self, hadd_ne _ _ _ hc, hzκ, zero_add, h1]
          omega
        · rw [hadd_ne _ _ _ hcκ, hadd_ne _ _ _ hc]
          exact hzlt c
    change cubeIndex s Nc _ ∈ Xc
    rw [hidx]
    exact hXμ
  -- the neighbours of `z` and `y`
  have F5 : ∀ d, z - Pi.single d 1 ∉ cubeSites s Nc Xc := fun d ↦ by
    have v : ∀ c, (z c).val = s - 1 → ((z - Pi.single d 1 : ι → ZMod T) c).val < s := fun c hc ↦ by
      rcases hstep' z c d with h | h <;> rw [h]
      · omega
      · rw [hm (z c) (by omega)]
        omega
    exact low _ (v μ hzμ) (v ν hzν)
  have F6 : ∀ d, z + Pi.single d 1 ∈ cubeSites s Nc Xc → d = μ ∨ d = ν := fun d hd ↦ by
    rcases eq_or_ne d μ with h | h
    · exact Or.inl h
    rcases eq_or_ne d ν with h' | h'
    · exact Or.inr h'
    refine absurd hd (low _ ?_ ?_)
    · rw [hadd_ne _ _ _ (Ne.symm h)]
      exact hzlt μ
    · rw [hadd_ne _ _ _ (Ne.symm h')]
      exact hzlt ν
  have F7 : ∀ d, z + Pi.single μ 1 + Pi.single ν 1 + Pi.single d 1 ∉ cubeSites s Nc Xc :=
    fun d ↦ by
      have e₁ := vadd (z + Pi.single μ 1 + Pi.single ν 1 : ι → ZMod T) μ d (by omega)
      have e₂ := vadd (z + Pi.single μ 1 + Pi.single ν 1 : ι → ZMod T) ν d (by omega)
      have e₃ := vadd (z + Pi.single μ 1 + Pi.single ν 1 : ι → ZMod T) κ d (by omega)
      exact high _ (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
  have F8 : ∀ d, z + Pi.single μ 1 + Pi.single ν 1 - Pi.single d 1 ∈ cubeSites s Nc Xc →
      d = μ ∨ d = ν := fun d hd ↦ by
    rcases eq_or_ne d μ with h | h
    · exact Or.inl h
    rcases eq_or_ne d ν with h' | h'
    · exact Or.inr h'
    have wμ := hsub_ne (z + Pi.single μ 1 + Pi.single ν 1 : ι → ZMod T) μ d (Ne.symm h)
    have wν := hsub_ne (z + Pi.single μ 1 + Pi.single ν 1 : ι → ZMod T) ν d (Ne.symm h')
    refine absurd hd (high _ (by rw [wμ]; omega) (by rw [wμ]; omega) (by rw [wν]; omega)
      (by rw [wν]; omega) ?_)
    rcases hstep' (z + Pi.single μ 1 + Pi.single ν 1 : ι → ZMod T) κ d with h'' | h'' <;>
      rw [h'', hyκ]
    · left
      rw [ZMod.val_zero]
      omega
    · right
      rw [zero_sub, hneg]
      omega
  exact ⟨hA, hB, hAκ, hBκ, low z (hzlt μ) (hzlt ν),
    high _ (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)), F5, F6, F7, F8⟩

/-- **The five cubes** `(0,1,0)`, `(0,1,1)`, `(1,1,1)`, `(1,0,1)`, `(1,0,0)` (indices in the
directions `μ, ν, κ`, the others `0`): each has the index `1` in `μ` or in `ν`, and the index `0`
in `μ` or in `ν` or `1` in `κ` (the hypotheses of `cubeSites_edge_facts`). -/
theorem fiveCubes_index_facts (hNc : 1 < Nc) {μ ν κ : ι} (hμν : μ ≠ ν) (hμκ : μ ≠ κ)
    (hνκ : ν ≠ κ) :
    (∀ c ∈ ({Pi.single ν 1, Pi.single ν 1 + Pi.single κ 1,
        Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1, Pi.single κ 1 + Pi.single μ 1,
        Pi.single μ 1} : Finset (ι → ZMod Nc)), c μ = 1 ∨ c ν = 1) ∧
      ∀ c ∈ ({Pi.single ν 1, Pi.single ν 1 + Pi.single κ 1,
        Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1, Pi.single κ 1 + Pi.single μ 1,
        Pi.single μ 1} : Finset (ι → ZMod Nc)), c μ = 0 ∨ c ν = 0 ∨ c κ = 1 := by
  have : Fact (1 < Nc) := ⟨hNc⟩
  constructor <;> intro c hc <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hc <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    simp [hμν, hμν.symm, hμκ, hμκ.symm, hνκ, hνκ.symm]

end Cubes

section Tower

/-- **No axial continuation and no real axial minimiser on the maximal subsequences at an edge
contact** (CMP 109 (iv) with CMP 102b Theorem 1, review RV114 F3; the two clauses of
`TowerCondition`, here as negations at every `m`). Under the hypotheses of
`towerCondition_of_edge` (`Ξ` contains `A`, `B`, `A + e_κ`, `B + e_κ` and not `y`, `y + e_κ`,
separation `ϱ ≥ 1`, the six link values, `α₁ > 0`, `2 εᵥ ≤ ‖w - 1‖`), on every maximal subsequence
`{Ω₀, …, Ω_m}` of `Ξ`: no `F` is an axial continuation through `V` along the twist tube, and no
field equal to `V` on the links meeting `Ξ` has data with an axial minimiser. -/
theorem not_isAxialContinuation_and_not_isDomainAxialMinimiser_of_edge {M₁ : ℕ} {ϱ : ℝ}
    (hϱ : 1 ≤ ϱ) {Ξ : Set (ι → ZMod (towerSize L N K))} {μ ν κ : ι} (hμκ : μ < κ) (hνκ : ν < κ)
    {z : ι → ZMod (towerSize L N K)} (hA : z + Pi.single ν 1 ∈ Ξ) (hB : z + Pi.single μ 1 ∈ Ξ)
    (hAκ : z + Pi.single ν 1 + Pi.single κ 1 ∈ Ξ) (hBκ : z + Pi.single μ 1 + Pi.single κ 1 ∈ Ξ)
    (hy : z + Pi.single μ 1 + Pi.single ν 1 ∉ Ξ)
    (hyκ : z + Pi.single μ 1 + Pi.single ν 1 + Pi.single κ 1 ∉ Ξ)
    {w : Matrix.specialUnitaryGroup n ℂ} {V : LevelField ι n L N K}
    (h1 : V ⟨z + Pi.single ν 1, μ⟩ = w) (h2 : V ⟨z + Pi.single ν 1 + Pi.single κ 1, μ⟩ = 1)
    (h3 : V ⟨z + Pi.single ν 1, κ⟩ = 1) (h4 : V ⟨z + Pi.single μ 1, ν⟩ = 1)
    (h5 : V ⟨z + Pi.single μ 1 + Pi.single κ 1, ν⟩ = 1) (h6 : V ⟨z + Pi.single μ 1, κ⟩ = 1)
    {εᵥ ξ α₁ : ℝ} (hα₁ : 0 < α₁) (hε : 2 * εᵥ ≤ ‖(w : Matrix n n ℂ) - 1‖) (m : ℕ) :
    (∀ F, ¬ IsAxialContinuation εᵥ ξ (maximalDomainsUpTo L N K M₁ ϱ Ξ m) (toUnitaryLevelField V)
        (twistTube (Pi.single · 1) (tracelessSubmodule n) α₁ Ξ) F) ∧
      ∀ V' : LevelField ι n L N K, (∀ l, l.Meets (Pi.single · 1) Ξ →
          toUnitaryLevelField V' l = toUnitaryLevelField V l) →
        ∀ W, ¬ IsDomainAxialMinimiser εᵥ (maximalDomainsUpTo L N K M₁ ϱ Ξ m)
          (mixedData (maximalDomainsUpTo L N K M₁ ϱ Ξ m) V') W := by
  have hy' : z + Pi.single ν 1 + Pi.single μ 1 ∉ Ξ := by
    rwa [add_right_comm]
  have hyκA : z + Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1 ∉ Ξ := by
    rwa [show z + Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1 =
      z + Pi.single μ 1 + Pi.single ν 1 + Pi.single κ 1 by abel]
  have hyκB : z + Pi.single μ 1 + Pi.single κ 1 + Pi.single ν 1 ∉ Ξ := by
    rwa [add_right_comm]
  have hV' : ∀ V' : LevelField ι n L N K, (∀ l, l.Meets (Pi.single · 1) Ξ →
      toUnitaryLevelField V' l = toUnitaryLevelField V l) →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, l.site ∈ Ξ → V' l = V l :=
    fun V' hV' l hl ↦ by
      have h := congrArg (fun u : unitary (Matrix n n ℂ) ↦ (u : Matrix n n ℂ)) (hV' l (Or.inl hl))
      simp only [toUnitaryLevelField, Matrix.specialUnitaryGroup.coe_toUnitary] at h
      exact Subtype.ext h
  have hlA : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single ν 1 ∉ maximalDomainsUpTo L N K M₁ ϱ Ξ m j :=
    fun _ hj _ ↦ notMem_maximalDomainsUpTo_of_add_single_notMem hϱ hy' m hj
  have hlB : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 ∉ maximalDomainsUpTo L N K M₁ ϱ Ξ m j :=
    fun _ hj _ ↦ notMem_maximalDomainsUpTo_of_add_single_notMem hϱ hy m hj
  have hlAκ : ∀ j, 1 ≤ j → j ≤ K →
      z + Pi.single ν 1 + Pi.single κ 1 ∉ maximalDomainsUpTo L N K M₁ ϱ Ξ m j :=
    fun _ hj _ ↦ notMem_maximalDomainsUpTo_of_add_single_notMem hϱ hyκA m hj
  have hlBκ : ∀ j, 1 ≤ j → j ≤ K →
      z + Pi.single μ 1 + Pi.single κ 1 ∉ maximalDomainsUpTo L N K M₁ ϱ Ξ m j :=
    fun _ hj _ ↦ notMem_maximalDomainsUpTo_of_add_single_notMem hϱ hyκB m hj
  have hly : ∀ j, 1 ≤ j → j ≤ K →
      z + Pi.single μ 1 + Pi.single ν 1 ∉ maximalDomainsUpTo L N K M₁ ϱ Ξ m j :=
    fun j _ _ ↦ notMem_maximalDomainsUpTo_of_notMem (by linarith) hy m j
  have hlyκ : ∀ j, 1 ≤ j → j ≤ K → z + Pi.single μ 1 + Pi.single ν 1 + Pi.single κ 1 ∉
      maximalDomainsUpTo L N K M₁ ϱ Ξ m j :=
    fun j _ _ ↦ notMem_maximalDomainsUpTo_of_notMem (by linarith) hyκ m j
  refine ⟨fun F ↦ not_isAxialContinuation_of_edge hμκ hνκ
    (mem_maximalDomainsUpTo_zero hA m) (mem_maximalDomainsUpTo_zero hB m)
    (mem_maximalDomainsUpTo_zero hAκ m) (mem_maximalDomainsUpTo_zero hBκ m) hlA hlB hlAκ hlBκ
    hly hlyκ h1 h2 h3 h4 h5 h6 hε (zero_mem_twistTube _ _ hα₁ Ξ) F,
    fun V' hV'U W ↦ not_isDomainAxialMinimiser_of_edge hμκ hνκ
    (mem_maximalDomainsUpTo_zero hA m) (mem_maximalDomainsUpTo_zero hB m)
    (mem_maximalDomainsUpTo_zero hAκ m) (mem_maximalDomainsUpTo_zero hBκ m) hlA hlB hlAκ hlBκ
    hly hlyκ ((hV' V' hV'U _ hA).trans h1) ((hV' V' hV'U _ hAκ).trans h2)
    ((hV' V' hV'U _ hA).trans h3) ((hV' V' hV'U _ hB).trans h4) ((hV' V' hV'U _ hBκ).trans h5)
    ((hV' V' hV'U _ hB).trans h6) hε W⟩

end Tower

section Combined

/-- **Finding F3 at a localization domain of the print: the combined statement** (review RV114
F3, coordinator ruling 34 item 3; T. Bałaban, CMP 109 (1987), §0 the localization domains, §1
(1.10)–(1.16) the spaces `𝒰^c_j(X, α₀, α₁)`, p. 250 the plaquettes of `X`). At every depth `K`,
level `j` and block factor `L`, for cubes of side `s = M L^j ≥ 2` on a finest torus of at least
`3 s` sites per direction, three directions `μ < ν < κ` and every `w ∈ SU(n)`, there are a family
`Xc` of five cubes of `π_j` and a field `V` such that
* the cubes are `c₀ = e_ν, c₁, c₂, c₃, c₄ = e_μ` (indices `(0,1,0)`, `(0,1,1)`, `(1,1,1)`,
  `(1,0,1)`, `(1,0,0)` in `(μ, ν, κ)`) and two consecutive cubes have indices differing by one unit
  vector, i.e. a common wall (a localization domain of CMP 109 §0);
* a plaquette INTERSECTING the domain (a corner in it, CMP 109 p. 250) has holonomy `w`;
* for every class constant `εᵥ` with `2 εᵥ ≤ ‖w - 1‖`, separation `ϱ ≥ 1`, radii `α₀, α₁ > 0`,
  cube-gauge bound `b > 0`, big blocks `M₁` and box sides `side`: the pair `(V, 0)` lies in
  `balabanSet` — (i)–(iii) as formalised (the plaquettes LYING ON the domain, the cube gauge per
  box) and the tower condition (iv) by vacuity — and on every maximal subsequence
  `{Ω₀, …, Ω_m}` of the domain no axial continuation through `V` and no real axial minimiser for
  the data of a field equal to `V` on the links meeting the domain exists.
So the set on which the representation and the continuation leaves are asserted contains, at a
wall-connected domain, a pair with no continuation which, on a READING of (1.11), (1.14), is outside
the print's class.

F3 AT A WALL-CONNECTED FAMILY (reviews RV114 F3, RV117 A1). COMPILED: the pair lies in the
Lean class (i)–(iii) (plaquettes LYING ON the domain; cube gauge per box) and in `balabanSet`; a
plaquette with a corner in the domain has holonomy `w`; no axial continuation and no real axial
minimiser at `εᵥ ≤ ‖w − 1‖/2`. At this family `X̃^{-2}` is empty: (1.16) bounds nothing and the
tower condition holds for every pair of (i)–(iii), so the witness does not show a pair admitted by
the universal form of (iv) where (1.16) bounds something. NOT COMPILED, INFERRED: that the pair is
outside the print's class. CMP 109 §0 (p. 250) names the plaquettes intersecting `X`, and §1
defines `𝐔` at the bonds intersecting `X` only; on a plaquette of `X` with a bond that does not
intersect `X` the print defines nothing. Under the readings of (1.11), (1.14) on the intersecting
plaquettes (a field on the torus, or an extension off the bonds of `X`) the pair is outside
the class at every representative once `‖w − 1‖ ≥ 2 α₀ ξ² + e^{6 ξ α₁} − 1` (by hand); under the
reading on the plaquettes whose four bonds intersect `X`, the Lean class, it satisfies (i)–(iii).
(Since BAL-RG r39: under the torus-field reading the exclusion at every representative once
`‖w − 1‖ ≥ α₀ ξ²` is compiled in
`LargeField.exists_wallConnected_mem_balabanSet_forall_gaugeTransform`; under the extension
reading at `w = -1` once `α₀ ξ² ≤ 1`, in
`LargeField.exists_wallConnected_mem_balabanSet_not_isRegularDecompositionMeets`.) -/
theorem exists_wallConnected_mem_balabanSet_not_isAxialContinuation {μ ν κ : ι} (hμν : μ < ν)
    (hνκ : ν < κ) {M j : ℕ} (hs : 2 ≤ M * L ^ j) (hT : 3 * (M * L ^ j) ≤ towerSize L N K)
    (w : Matrix.specialUnitaryGroup n ℂ) :
    ∃ (Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))) (V : LevelField ι n L N K),
      (∃ c₀ c₁ c₂ c₃ c₄ : ι → ZMod (cubeCount (towerSize L N K) M L j),
        Xc = {c₀, c₁, c₂, c₃, c₄} ∧ c₀ = Pi.single ν 1 ∧ c₄ = Pi.single μ 1 ∧
          c₁ = c₀ + Pi.single κ 1 ∧ c₂ = c₁ + Pi.single μ 1 ∧ c₂ = c₃ + Pi.single ν 1 ∧
          c₃ = c₄ + Pi.single κ 1) ∧
      (∃ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        p.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) ∧
          plaquetteHolonomy (Pi.single · 1) V p = w) ∧
      ∀ (εᵥ ϱ b α₀ α₁ : ℝ) (M₁ : ℕ) (side : ℕ → ℕ), 1 ≤ ϱ → 0 < α₀ → 0 < α₁ → 0 < b →
        2 * εᵥ ≤ ‖(w : Matrix n n ℂ) - 1‖ →
        (Unitary.toUnits ∘ toUnitaryLevelField V, 0) ∈
            balabanSet L N K εᵥ ϱ b M₁ side M α₀ α₁ j Xc ∧
          ∀ m, (∀ F, ¬ IsAxialContinuation εᵥ (levelSpacing L j)
              (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m)
              (toUnitaryLevelField V) (twistTube (Pi.single · 1) (tracelessSubmodule n) α₁
                (domainSites (towerSize L N K) M L j Xc)) F) ∧
            ∀ V' : LevelField ι n L N K,
              (∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L j Xc) →
                toUnitaryLevelField V' l = toUnitaryLevelField V l) →
              ∀ W, ¬ IsDomainAxialMinimiser εᵥ
                (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m)
                (mixedData (maximalDomainsUpTo L N K M₁ ϱ
                  (domainSites (towerSize L N K) M L j Xc) m) V') W := by
  have hμκ : μ < κ := hμν.trans hνκ
  have hs0 : 0 < M * L ^ j := lt_of_lt_of_le (by norm_num) hs
  have hNc3 : 3 ≤ cubeCount (towerSize L N K) M L j := (Nat.le_div_iff_mul_le hs0).2 hT
  have : Fact (1 < towerSize L N K) :=
    ⟨lt_of_lt_of_le (by omega) (le_trans (Nat.mul_le_mul_left 3 hs) hT)⟩
  obtain ⟨hX₁, hX₂⟩ := fiveCubes_index_facts (Nc := cubeCount (towerSize L N K) M L j)
    (by omega) hμν.ne hμκ.ne hνκ.ne
  obtain ⟨z, hzμ, hzν, hz₀⟩ := exists_edge_corner (T := towerSize L N K) hs hT hμν.ne
  obtain ⟨hA, hB, hAκ, hBκ, hz, hy, hzn, hzp, hyp, hyn⟩ := cubeSites_edge_facts
    (T := towerSize L N K) (Nc := cubeCount (towerSize L N K) M L j) hs hT rfl hμν.ne hμκ.ne
    hνκ.ne (fun c hc ↦ hX₁ c (Finset.mem_coe.1 hc)) (fun c hc ↦ hX₂ c (Finset.mem_coe.1 hc))
    (by simp) (by simp) hzμ hzν hz₀
  have hne : ∀ (a b : ι → ZMod (towerSize L N K)) (c : ι), a c = b c + 1 → a ≠ b :=
    fun a b c h hab ↦ by
      rw [hab] at h
      exact one_ne_zero (add_left_cancel (h.symm.trans (add_zero (b c)).symm))
  -- the field of Example X
  obtain ⟨V, hV⟩ : ∃ V : LevelField ι n L N K, V = fun l ↦
      if l = (⟨z + Pi.single ν 1, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) then w
      else if l = (⟨z, ν⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) then w⁻¹ else 1 :=
    ⟨_, rfl⟩
  have hV1 : ∀ l, l ≠ ⟨z + Pi.single ν 1, μ⟩ → l ≠ ⟨z, ν⟩ → V l = 1 := fun l h1 h2 ↦ by
    rw [hV]
    exact (ite_eq_right h1).trans (ite_eq_right h2)
  have hVw : V ⟨z + Pi.single ν 1, μ⟩ = w := by
    rw [hV]
    exact ite_eq_left rfl
  have hVw' : V ⟨z, ν⟩ = w⁻¹ := by
    rw [hV]
    exact (ite_eq_right fun h ↦ hμν.ne' (congrArg LatticeLink.dir h)).trans (ite_eq_left rfl)
  have h2 : V ⟨z + Pi.single ν 1 + Pi.single κ 1, μ⟩ = 1 :=
    hV1 _ (fun h ↦ hne _ _ κ (by simp [hνκ.ne']) (congrArg LatticeLink.site h))
      (fun h ↦ hμν.ne (congrArg LatticeLink.dir h))
  have h3 : V ⟨z + Pi.single ν 1, κ⟩ = 1 :=
    hV1 _ (fun h ↦ hμκ.ne' (congrArg LatticeLink.dir h))
      (fun h ↦ hνκ.ne' (congrArg LatticeLink.dir h))
  have h4 : V ⟨z + Pi.single μ 1, ν⟩ = 1 :=
    hV1 _ (fun h ↦ hμν.ne' (congrArg LatticeLink.dir h))
      (fun h ↦ hne _ _ μ (by simp) (congrArg LatticeLink.site h))
  have h5 : V ⟨z + Pi.single μ 1 + Pi.single κ 1, ν⟩ = 1 :=
    hV1 _ (fun h ↦ hμν.ne' (congrArg LatticeLink.dir h))
      (fun h ↦ hne _ _ μ (by simp [hμκ.ne]) (congrArg LatticeLink.site h))
  have h6 : V ⟨z + Pi.single μ 1, κ⟩ = 1 :=
    hV1 _ (fun h ↦ hμκ.ne' (congrArg LatticeLink.dir h))
      (fun h ↦ hνκ.ne' (congrArg LatticeLink.dir h))
  -- the unitary field
  have hUw : toUnitaryLevelField V ⟨z + Pi.single ν 1, μ⟩ =
      Matrix.specialUnitaryGroup.toUnitary w := by
    simp only [toUnitaryLevelField, hVw]
  have hUw' : toUnitaryLevelField V ⟨z, ν⟩ = (Matrix.specialUnitaryGroup.toUnitary w)⁻¹ := by
    simp only [toUnitaryLevelField, hVw', map_inv]
  have hU1 : ∀ l, l ≠ ⟨z + Pi.single ν 1, μ⟩ → l ≠ ⟨z, ν⟩ → toUnitaryLevelField V l = 1 :=
    fun l h₁ h₂ ↦ by simp only [toUnitaryLevelField, hV1 l h₁ h₂, map_one]
  refine ⟨{Pi.single ν 1, Pi.single ν 1 + Pi.single κ 1,
      Pi.single ν 1 + Pi.single κ 1 + Pi.single μ 1, Pi.single κ 1 + Pi.single μ 1,
      Pi.single μ 1}, V,
    ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, by abel, by abel⟩, ?_,
    fun εᵥ ϱ b α₀ α₁ M₁ side hϱ hα₀ hα₁ hb hε ↦ ⟨?_, fun m ↦ ?_⟩⟩
  · exact ⟨_, meets_and_plaquetteHolonomy_eq_of_edge (Pi.single · 1) hμν hA hz
      (hne _ _ μ (by simp [hμν.ne])) (fun h ↦ by simpa using congrFun h ν) hVw hV1⟩
  · refine ⟨1, fun _ ↦ Subgroup.one_mem _, toUnitaryLevelField V, 0, ?_,
      towerCondition_of_edge hϱ hμκ hνκ hA hB hAκ hBκ hy (hyp κ) hVw h2 h3 h4 h5 h6 hα₁ hε j _ 0⟩
    rw [pairGaugeTransform_one]
    exact isRegularDecomposition_of_edge (Pi.single · 1) hμν hA hB hz hy hzn hzp hyp hyn
      (fun _ _ _ hsub hAb ↦ notMem_latticeBox_of_edge hμν.ne hy hsub hAb)
      (MonoidHom.mem_range.2 ⟨w, rfl⟩) hUw hUw' hU1
      (mul_pos hα₀ (pow_pos (levelSpacing_pos (NeZero.pos L) j) 2)) hα₁ hα₀ hb
  · exact not_isAxialContinuation_and_not_isDomainAxialMinimiser_of_edge hϱ hμκ hνκ hA hB hAκ hBκ
      hy (hyp κ) hVw h2 h3 h4 h5 h6 hα₁ hε m

end Combined

end LatticeGauge.LargeField
