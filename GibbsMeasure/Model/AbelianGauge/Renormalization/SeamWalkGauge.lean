/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensity
public import GibbsMeasure.Model.ChamberDirac.BoundaryCharacter
public import GibbsMeasure.Model.ChamberDirac.TerminalTorus

/-!
# The seam connection is a pure gauge on every walk window

The terminal input at the seam (QED3.tex 31a47c5 eq:interacting-terminal-input l.17409–17413,
from eq:global-propagator-bounds l.7391–7396 at `y = ∞`) is the walk expansion of FBM1 at the
seam connection `A_χ` of the level-`k` torus (`chamberSeamField`). The walk expansion
(`ChamberDirac.exists_smul_blockMajorantNorm_terminalPropagatorMaps_torus_le`) asks the link field
to be a pure gauge `d g_w` on every walk window `□^{~1}` (the cube and its neighbours) and the block
phases to be `g_w` times a block constant there. This file proves these inputs at `A_χ`:

* `AbelianGauge.chamberSitePhase_chamberSeamField`: the block phases of `A_χ` are one
  (`AffineSignedPerm.nestedPhaseMap_seam_eq_zero`: the nested contours stay in the aligned
  blocks, which do not meet the seam).
* `AbelianGauge.linkPhaseC_chamberSeamField`: the link field of `A_χ` is the `U(1)` field
  `b ↦ e^{i q A_χ(b)}`.
* `LatticeGauge.val_add_one_lt_iff_of_mem_cubeNeighbours`: on a window of three consecutive
  cubes of side `sc` of the circle `ℤ/(sc K)`, `K ≥ 4`, the threshold at the start
  `sc (k - 1)` of the window is crossed only by the seam link `-1 → 0`.
* `AbelianGauge.circleExp_seam_eq_gaugeLinkField_of_mem_cubeSites`: on the window of the cube
  `k`, `e^{i q A_χ} = d g_k` for the threshold gauge
  `g_k(y) = exp (i q ∑_ν α_χ{ν} [y_ν < sc (k_ν - 1)])`.
* `AffineSignedPerm.exists_circleExp_seamGauge_mul_eq_one`: `g_k` is constant on the aligned
  blocks of every side dividing `sc`, so `g_k c(β ·) = 1` for a block function `c`.
* `AffineSignedPerm.isTorusBlocks_torusBlockIndex_torusBlockIndex`: the blocks of side `L` of the
  blocks of side `ℓ` are the aligned blocks of side `L ℓ`.

## References

* QED3.tex 31a47c5: l.7330–7396 (the walk expansion and eq:global-propagator-bounds),
  l.17383–17413 (eq:interacting-terminal-input).
* FBM1: *Chamber fermion locality and local integration*, Proposition 3.3.
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge AffineSignedPerm

namespace LatticeGauge

/-- **A walk window crosses its start threshold only at the seam**: for the circle `ℤ/N`,
`N = sc K`, `K ≥ 4`, and a site `a` in the window of three cubes `j - 1, j, j + 1` of side `sc`,
the threshold `s = sc (j - 1)` (the start of the window) satisfies: if `a = -1`, then
`a + 1 < s ≤ a`; otherwise `a + 1 < s ↔ a < s` (in the coordinates `0 ≤ · < N`). -/
theorem val_add_one_lt_iff_of_mem_cubeNeighbours {sc K N : ℕ} [NeZero sc] [NeZero K]
    [NeZero N] (hN : sc * K = N) (hK : 4 ≤ K) {a : ZMod N} {j : ZMod K}
    (ha : ((a.val / sc : ℕ) : ZMod K) ∈ ({j - 1, j, j + 1} : Finset (ZMod K))) :
    (a = -1 → (a + 1).val < sc * (j - 1).val ∧ ¬ a.val < sc * (j - 1).val) ∧
      (a ≠ -1 → ((a + 1).val < sc * (j - 1).val ↔ a.val < sc * (j - 1).val)) := by
  have hsc : 0 < sc := Nat.pos_of_ne_zero (NeZero.ne sc)
  have haN : a.val < N := ZMod.val_lt a
  have hKN : K ≤ N := hN ▸ Nat.le_mul_of_pos_left K hsc
  obtain ⟨i, hi⟩ : ∃ i, (j - 1).val = i := ⟨_, rfl⟩
  have hiK : i < K := hi ▸ ZMod.val_lt (j - 1)
  have hj : j - 1 = ((i : ℕ) : ZMod K) := by rw [← hi, ZMod.natCast_zmod_val]
  rw [hi]
  have hv : a.val / sc < K := (Nat.div_lt_iff_lt_mul hsc).2 (by rw [mul_comm, hN]; exact haN)
  obtain ⟨t, ht, hc⟩ : ∃ t, t ≤ 2 ∧ a.val / sc = (i + t) % K := by
    have e : ∀ t : ℕ, ((a.val / sc : ℕ) : ZMod K) = ((i + t : ℕ) : ZMod K) →
        a.val / sc = (i + t) % K := fun t h ↦ by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hv] at h
      exact h
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h
    · exact ⟨0, by norm_num, e 0 (by rw [h, hj, Nat.add_zero])⟩
    · exact ⟨1, by norm_num, e 1 (by rw [h]; push_cast; rw [← hj]; ring)⟩
    · exact ⟨2, le_rfl, e 2 (by rw [h]; push_cast; rw [← hj]; ring)⟩
  have hmod : (i + t) % K = if i + t < K then i + t else i + t - K := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (not_lt.1 h), Nat.mod_eq_of_lt (by omega)]
  rw [hmod] at hc
  have h1 : (1 : ZMod N).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have hadd : (a + 1).val = (a.val + 1) % N := by rw [ZMod.val_add, h1]
  have hdiv : ∀ c, 1 ≤ c → (sc * c - 1) / sc = c - 1 := fun c hc1 ↦ by
    have e1 : (c - 1) * sc = sc * c - sc := by rw [Nat.sub_one_mul, mul_comm]
    have e2 : (c - 1 + 1) * sc = sc * c := by rw [Nat.sub_add_cancel hc1, mul_comm]
    have e3 : 0 < sc * c := Nat.mul_pos hsc hc1
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rcases Nat.lt_or_ge (a.val + 1) N with hlt | hge
  · have hne : a ≠ -1 := by
      intro h
      have h0 : (a + 1).val = 0 := by rw [h, neg_add_cancel, ZMod.val_zero]
      rw [hadd, Nat.mod_eq_of_lt hlt] at h0
      omega
    refine ⟨fun h ↦ absurd h hne, fun _ ↦ ?_⟩
    rw [hadd, Nat.mod_eq_of_lt hlt]
    have hs : a.val + 1 ≠ sc * i := by
      intro h
      have hi1 : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · rw [h0, mul_zero] at h
          omega
        · exact h0
      have hq : a.val / sc = i - 1 := by
        rw [show a.val = sc * i - 1 by omega]
        exact hdiv i hi1
      rw [hq] at hc
      split_ifs at hc <;> omega
    constructor <;> intro h <;> omega
  · have hv1 : a.val + 1 = N := le_antisymm (by omega) hge
    have h0 : (a + 1).val = 0 := by rw [hadd, hv1, Nat.mod_self]
    have ha1 : a = -1 := eq_neg_of_add_eq_zero_left ((ZMod.val_eq_zero _).1 h0)
    refine ⟨fun _ ↦ ?_, fun h ↦ absurd ha1 h⟩
    have hq : a.val / sc = K - 1 := by
      rw [show a.val = sc * K - 1 by omega]
      exact hdiv K (by omega)
    rw [hq] at hc
    have hi1 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with h0' | h0'
      · rw [h0'] at hc
        split_ifs at hc <;> omega
      · exact h0'
    rw [h0]
    have hsK : sc * i ≤ sc * (K - 1) := Nat.mul_le_mul_left sc (by omega)
    have hsK' : sc * (K - 1) = sc * K - sc := Nat.mul_sub_one sc K
    have hpos : 0 < sc * i := Nat.mul_pos hsc (by omega)
    exact ⟨hpos, by omega⟩

end LatticeGauge

namespace AffineSignedPerm

/-- **Composite aligned blocks**: the blocks of side `L` of the blocks of side `ℓ` of
`(ℤ/ℓ L J)^ι` are the aligned blocks of side `L ℓ`. -/
theorem isTorusBlocks_torusBlockIndex_torusBlockIndex {ι : Type*} (L ℓ J : ℕ) [NeZero L]
    [NeZero ℓ] [NeZero J] :
    IsTorusBlocks (L * ℓ)
      (fun x : ι → ZMod (ℓ * (L * J)) ↦ torusBlockIndex L J (torusBlockIndex ℓ (L * J) x)) := by
  refine ⟨⟨J, by ring⟩, fun x x' ↦ ?_⟩
  rw [(isTorusBlocks_torusBlockIndex (ι := ι) L J).2]
  simp only [val_torusBlockIndex, Nat.div_div_eq_div_mul, mul_comm ℓ L]

/-- **The window gauge of the seam is constant on the aligned blocks of a side dividing the cube
side**: for `a ∣ sc` and aligned blocks `β` of side `a`, there is a block function `c` with
`g_k(x) c(β x) = 1`, `g_k(y) = exp (i q ∑_ν α_χ{ν} [y_ν < sc (k_ν - 1)])`. -/
theorem exists_circleExp_seamGauge_mul_eq_one {sc K N a : ℕ} [NeZero a] {B : Type*}
    (ha : a ∣ sc) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (k : Fin 3 → ZMod K)
    {β : (Fin 3 → ZMod N) → B} (hβ : IsTorusBlocks a β) :
    ∃ c : B → Circle, ∀ x, Circle.exp (∑ ν, q * αχ (Set.powersetCard.ofSingleton ν) *
      if (x ν).val < sc * (k ν - 1).val then 1 else 0) * c (β x) = 1 := by
  have ha0 : 0 < a := NeZero.pos a
  have hconst : ∀ x x', β x = β x' →
      Circle.exp (∑ ν, q * αχ (Set.powersetCard.ofSingleton ν) *
        if (x ν).val < sc * (k ν - 1).val then 1 else 0) =
      Circle.exp (∑ ν, q * αχ (Set.powersetCard.ofSingleton ν) *
        if (x' ν).val < sc * (k ν - 1).val then 1 else 0) := by
    intro x x' h
    have hd := (hβ.2 x x').1 h
    refine congrArg Circle.exp (Finset.sum_congr rfl fun ν _ ↦ ?_)
    obtain ⟨r, hr⟩ : a ∣ sc * (k ν - 1).val := Dvd.dvd.mul_right ha _
    have e : ∀ y : Fin 3 → ZMod N, ((y ν).val < sc * (k ν - 1).val ↔ (y ν).val / a < r) :=
      fun y ↦ by rw [hr, Nat.div_lt_iff_lt_mul ha0, mul_comm]
    have hiff : ((x ν).val < sc * (k ν - 1).val ↔ (x' ν).val < sc * (k ν - 1).val) := by
      rw [e x, e x', hd ν]
    by_cases hc : (x ν).val < sc * (k ν - 1).val
    · rw [ite_eq_left hc, ite_eq_left (hiff.1 hc)]
    · rw [ite_eq_right hc, ite_eq_right (mt hiff.2 hc)]
  refine ⟨fun b ↦ (Function.extend β (fun x ↦ Circle.exp (∑ ν,
    q * αχ (Set.powersetCard.ofSingleton ν) *
      if (x ν).val < sc * (k ν - 1).val then 1 else 0)) 1 b)⁻¹, fun x ↦ ?_⟩
  dsimp only
  rw [Function.FactorsThrough.extend_apply (fun x x' h ↦ hconst x x' h) 1 x, mul_inv_cancel]

end AffineSignedPerm

namespace AbelianGauge

/-- **The block phases of the seam connection are one** (FBM1's phases `e^{i q τ_k A_χ}`):
for `L^k ∣ T` the nested contours of every site stay in its aligned block of side `L^k`, where
the seam cochain vanishes (`AffineSignedPerm.nestedPhaseMap_seam_eq_zero`). -/
theorem chamberSitePhase_chamberSeamField (L : ℕ) [NeZero L] (k : ℕ) {T : ℕ} [NeZero T]
    (hT : L ^ k ∣ T) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    chamberSitePhase L k q (chamberSeamField T αχ) = 1 := by
  have h : (fun b : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 ↦
      chamberSeamField T αχ (LatticeLink.equivCubicalCell.symm b)) =
      fun b ↦ ((CubicalCochain.seam (n := fun _ : Fin 3 ↦ T) αχ b : ℝ) : ℂ) := by
    funext b
    simp only [chamberSeamField, Equiv.apply_symm_apply]
  have h0 : nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
      (fun b ↦ chamberSeamField T αχ (LatticeLink.equivCubicalCell.symm b)) = 0 := by
    rw [h]
    exact nestedPhaseMap_seam_eq_zero (NeZero.pos L) hT αχ
  funext x
  ext
  simp only [chamberSitePhase, coe_expPhaseC, h0, Pi.zero_apply, mul_zero, Complex.exp_zero,
    Pi.one_apply, Units.val_one]

/-- **The link field of the seam connection** is the `U(1)` field `b ↦ e^{i q A_χ(b)}`. -/
theorem linkPhaseC_chamberSeamField (T : ℕ) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    linkPhaseC q (chamberSeamField T αχ) = fun b ↦
      ((Circle.exp (q * CubicalCochain.seam (n := fun _ : Fin 3 ↦ T) αχ b) : Circle) : ℂ) := by
  funext b
  simp only [linkPhaseC, chamberSeamField, Equiv.apply_symm_apply, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- **The seam connection is a pure gauge on every walk window** (the gauge premise of the walk
expansion of FBM1 Proposition 3.3 at `A_χ`, QED3.tex 31a47c5 l.7360–7372): on the torus
`(ℤ/N)³`, `N = sc K`, `K ≥ 4`, for every site `x` of the window `□^{~1}` of the cube `k` and every
direction `μ`, `e^{i q A_χ(x, μ)} = g_k(x)⁻¹ g_k(x + e_μ)` with the threshold gauge
`g_k(y) = exp (i q ∑_ν α_χ{ν} [y_ν < sc (k_ν - 1)])`. -/
theorem circleExp_seam_eq_gaugeLinkField_of_mem_cubeSites {sc K N : ℕ} [NeZero sc] [NeZero K]
    [NeZero N] (hN : sc * K = N) (hK : 4 ≤ K) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (k : Fin 3 → ZMod K) {x : Fin 3 → ZMod N} (hx : x ∈ cubeSites sc K (cubeNeighbours k))
    (μ : Fin 3) :
    Circle.exp (q * CubicalCochain.seam (n := fun _ : Fin 3 ↦ N) αχ
        (CubicalCell.linkEquiv (x, μ))) =
      gaugeLinkField (ZMod.torusCast N) (fun y ↦ Circle.exp (∑ ν,
        q * αχ (Set.powersetCard.ofSingleton ν) *
          if (y ν).val < sc * (k ν - 1).val then 1 else 0)) (CubicalCell.linkEquiv (x, μ)) := by
  have hxμ : (((x μ).val / sc : ℕ) : ZMod K) ∈ ({k μ - 1, k μ, k μ + 1} : Finset (ZMod K)) := by
    have h : cubeIndex sc K x ∈ cubeNeighbours k := hx
    exact Fintype.mem_piFinset.1 h μ
  obtain ⟨hA, hB⟩ := LatticeGauge.val_add_one_lt_iff_of_mem_cubeNeighbours hN hK hxμ
  rw [gaugeLinkField_linkEquiv, ← Circle.exp_neg, ← Circle.exp_add,
    CubicalCochain.seam_linkEquiv]
  congr 1
  rw [neg_add_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single μ]
  · simp only [Pi.add_apply, ZMod.torusCast_apply, Pi.single_eq_same, Int.cast_one]
    by_cases h : x μ = -1
    · rw [ite_eq_left h, ite_eq_left (hA h).1, ite_eq_right (hA h).2]
      ring
    · rw [ite_eq_right h]
      by_cases h' : (x μ).val < sc * (k μ - 1).val
      · rw [ite_eq_left h', ite_eq_left ((hB h).2 h')]
        ring
      · rw [ite_eq_right h', ite_eq_right (mt (hB h).1 h')]
        ring
  · intro ν _ hν
    simp only [Pi.add_apply, ZMod.torusCast_apply, Pi.single_eq_of_ne hν, Int.cast_zero,
      add_zero, sub_self]
  · simp

end AbelianGauge
