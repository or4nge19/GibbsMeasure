/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoreGeometry
public import GibbsMeasure.Model.LatticeGauge.LargeField.History
public import GibbsMeasure.Model.LatticeGauge.InductiveClass

/-!
# Cell towers: the alignment of the cell partitions of a history

`IsAdmissibleHistory` constrains the regions of a history, not its cell partitions `cell j`: an
admissible history (with empty regions) can have two cell partitions neither of which refines
the other (research note RS11 `solution.md` Proposition 5.1). The alignment spent by the
old-term estimates (leaf L-align) is therefore a property of the partitions, stated separately:

* `CellRefines fine coarse`: the coarse cell of a point is a function of its fine cell;
  `IsCellTower cell k`: every level `j ≤ k` refines the coarser levels.
* **The physical partitions** into the cubes of side `M L^j` (`physicalCell`) form a cell tower
  (`isCellTower_physicalCell`), the parent map being the floor quotient by `L^{j-i}`
  (`cubeIndex_cubeIndex`; RS11 `old_terms.md` (4.3)). The histories of the expansion are those
  with `cell = physicalCell n M L`; `IsAdmissibleHistory` is not strengthened.
* **The metric interface is one-sided** (RS11 `old_terms.md` (4.4)): the floor quotient
  `cubeIndex ℓ N` maps the `r`-neighbourhood of `A` into the `⌈r/ℓ⌉`-neighbourhood of its image
  (`cubeIndex_image_cubeNbhd_subset`) and pulls the `s`-neighbourhood of the image back into the
  `(ℓ(s + 1) - 1)`-neighbourhood of `A` (`cubeIndex_preimage_cubeNbhd_subset`). The exact
  pull-back of a neighbourhood is false (RS11 `old_terms.md` Proposition 4.3), and is not
  claimed. The length direction is `cellLinearSize_coarsenCells_le`; its bridge to the torus
  relative lengths (RS11 `old_terms.md` §4.4, item 4) is not in this file.
-/

@[expose] public section

open Set

namespace LatticeGauge.LargeField

variable {ι : Type*}

/-! ### Refinement of cell partitions -/

/-- **`fine` refines `coarse`**: the coarse cell of a point is a function of its fine cell. -/
def CellRefines {X Cf Cc : Type*} (fine : X → Cf) (coarse : X → Cc) : Prop :=
  ∃ q : Cf → Cc, coarse = q ∘ fine

theorem CellRefines.refl {X C : Type*} (c : X → C) : CellRefines c c :=
  ⟨id, rfl⟩

theorem CellRefines.trans {X C₁ C₂ C₃ : Type*} {c₁ : X → C₁} {c₂ : X → C₂} {c₃ : X → C₃}
    (h₁₂ : CellRefines c₁ c₂) (h₂₃ : CellRefines c₂ c₃) : CellRefines c₁ c₃ := by
  obtain ⟨q, rfl⟩ := h₁₂
  obtain ⟨q', rfl⟩ := h₂₃
  exact ⟨q' ∘ q, rfl⟩

/-- **The cells of a refinement are unions of fine cells**: the preimage of a set of coarse cells
is the preimage of the set of fine cells over it. -/
theorem CellRefines.preimage_eq {X Cf Cc : Type*} {fine : X → Cf} {coarse : X → Cc}
    (h : CellRefines fine coarse) : ∃ q : Cf → Cc, ∀ S : Set Cc,
      coarse ⁻¹' S = fine ⁻¹' (q ⁻¹' S) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨q, fun _ ↦ rfl⟩

/-- **A tower of cell partitions** up to level `k`: every level `j ≤ k` refines the coarser
levels. -/
def IsCellTower {X : Type*} {Nc : ℕ → ℕ} (cell : (j : ℕ) → X → (ι → ZMod (Nc j))) (k : ℕ) :
    Prop :=
  ∀ i j, i ≤ j → j ≤ k → CellRefines (cell i) (cell j)

/-! ### The floor quotient -/

theorem val_cubeIndex {m s N : ℕ} [NeZero m] (hm : m ≤ s * N) (x : ι → ZMod m) (μ : ι) :
    (cubeIndex s N x μ).val = (x μ).val / s := by
  have hs : 0 < s :=
    Nat.pos_of_ne_zero fun h ↦ NeZero.ne m (Nat.le_zero.1 (by simpa [h] using hm))
  refine ZMod.val_natCast_of_lt ((Nat.div_lt_iff_lt_mul hs).2 ?_)
  exact (ZMod.val_lt (x μ)).trans_le (hm.trans_eq (Nat.mul_comm s N))

/-- **Floor quotients compose** (RS11 `old_terms.md` (4.2)–(4.3)): dividing by `s` and then by
`t` is dividing by `s t`, when the fine torus has at most `s` times the intermediate size. -/
theorem cubeIndex_cubeIndex {m m' s t N : ℕ} [NeZero m] (hm : m ≤ s * m')
    (x : ι → ZMod m) : cubeIndex t N (cubeIndex s m' x) = cubeIndex (s * t) N x := by
  funext μ
  change (((cubeIndex s m' x μ).val / t : ℕ) : ZMod N) = (((x μ).val / (s * t) : ℕ) : ZMod N)
  rw [val_cubeIndex hm, Nat.div_div_eq_div_mul]

/-- **The floor quotient in integers**: the coarse cell of `x` is `⌊a / ℓ⌋` for every integer
lift `a` of `x`. -/
theorem cubeIndex_apply_eq_intCast {m ℓ N : ℕ} [NeZero m] (hm : m = ℓ * N) (x : ι → ZMod m)
    (μ : ι) {a : ℤ} (ha : (a : ZMod m) = x μ) :
    cubeIndex ℓ N x μ = ((a / ℓ : ℤ) : ZMod N) := by
  have hval : ((x μ).val : ℤ) = a % (ℓ * N : ℕ) := by
    rw [← ha, ZMod.val_intCast, hm]
  have hdiv : a / ℓ = (a % (ℓ * N : ℕ)) / ℓ + N * (a / (ℓ * N : ℕ)) := by
    have hℓ : (ℓ : ℤ) ≠ 0 := by
      rintro h
      have : ℓ = 0 := by exact_mod_cast h
      exact NeZero.ne m (by rw [hm, this, zero_mul])
    have h2 : a / (ℓ * N : ℕ) * (ℓ * N : ℕ) = (ℓ : ℤ) * (N * (a / (ℓ * N : ℕ))) := by
      push_cast
      ring
    conv_lhs => rw [← Int.emod_add_ediv_mul a (ℓ * N : ℕ), h2]
    rw [Int.add_mul_ediv_left _ _ hℓ]
  change (((x μ).val / ℓ : ℕ) : ZMod N) = _
  rw [hdiv, ← hval, Int.cast_add, Int.cast_mul, Int.cast_natCast N, ZMod.natCast_self, zero_mul,
    add_zero, ← Int.natCast_div, Int.cast_natCast]

/-- **The floor quotient maps neighbourhoods into neighbourhoods** (RS11 `old_terms.md` (4.4)):
`q_ℓ(A^{∼r}) ⊆ (q_ℓ A)^{∼⌈r/ℓ⌉}`. -/
theorem cubeIndex_image_cubeNbhd_subset {m ℓ N : ℕ} [NeZero m] (hℓ : 0 < ℓ) (hm : m = ℓ * N)
    (r : ℕ) (A : Set (ι → ZMod m)) :
    cubeIndex ℓ N '' cubeNbhd r A ⊆ cubeNbhd ((r + ℓ - 1) / ℓ) (cubeIndex ℓ N '' A) := by
  rintro _ ⟨y, ⟨t, ht, hyA⟩, rfl⟩
  refine ⟨fun μ ↦ ((y μ).val + t μ) / ℓ - ((y μ).val : ℤ) / ℓ, fun μ ↦ ?_, _, hyA, ?_⟩
  · exact abs_ediv_sub_ediv_le hℓ (a := (y μ).val + t μ) (b := (y μ).val) (e := r)
      (by simpa using ht μ)
  · funext μ
    have h1 : ((((y μ).val : ℤ) + t μ : ℤ) : ZMod m) = (y + fun i ↦ (t i : ZMod m)) μ := by
      simp
    rw [cubeIndex_apply_eq_intCast hm _ μ h1, Pi.add_apply,
      cubeIndex_apply_eq_intCast hm y μ (a := (y μ).val) (by simp), ← Int.cast_add]
    congr 1
    ring

/-- **The floor quotient pulls neighbourhoods back into neighbourhoods** (RS11 `old_terms.md`
(4.4)): `q_ℓ⁻¹((q_ℓ A)^{∼s}) ⊆ A^{∼(ℓ(s+1) - 1)}`. The exact pull-back is false. -/
theorem cubeIndex_preimage_cubeNbhd_subset {m ℓ N : ℕ} [NeZero m] (hℓ : 0 < ℓ)
    (hm : m = ℓ * N) (s : ℕ) (A : Set (ι → ZMod m)) :
    cubeIndex ℓ N ⁻¹' cubeNbhd s (cubeIndex ℓ N '' A) ⊆ cubeNbhd (ℓ * (s + 1) - 1) A := by
  rintro y ⟨t, ht, x, hxA, hx⟩
  have hℓ' : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  -- the fine translation `ℓ (⌊y/ℓ⌋ + t) + (x mod ℓ) - y`
  let t' : ι → ℤ := fun μ ↦ ℓ * (((y μ).val / ℓ : ℕ) + t μ) + ((x μ).val % ℓ : ℕ) - (y μ).val
  have hmz : (m : ℤ) = ℓ * N := by
    rw [hm]
    push_cast
    ring
  refine ⟨t', fun μ ↦ ?_, ?_⟩
  · have hu := Nat.mod_lt (x μ).val hℓ
    have hv := Nat.mod_lt (y μ).val hℓ
    have hy := Nat.div_add_mod (y μ).val ℓ
    have htμ := abs_le.1 (ht μ)
    have h1 : 1 ≤ ℓ * (s + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have heq : t' μ = ℓ * t μ + (((x μ).val % ℓ : ℕ) - ((y μ).val % ℓ : ℕ) : ℤ) := by
      simp only [t']
      have : ((y μ).val : ℤ) = ℓ * ((y μ).val / ℓ : ℕ) + ((y μ).val % ℓ : ℕ) := by
        exact_mod_cast hy.symm
      rw [this]
      ring
    have hc : (((ℓ * (s + 1) - 1 : ℕ) : ℤ)) = ℓ * s + ℓ - 1 := by
      rw [Nat.cast_sub h1]
      push_cast
      ring
    have hu' : (((x μ).val % ℓ : ℕ) : ℤ) < ℓ := by exact_mod_cast hu
    have hv' : (((y μ).val % ℓ : ℕ) : ℤ) < ℓ := by exact_mod_cast hv
    have hu0 : (0 : ℤ) ≤ ((x μ).val % ℓ : ℕ) := Nat.cast_nonneg _
    have hv0 : (0 : ℤ) ≤ ((y μ).val % ℓ : ℕ) := Nat.cast_nonneg _
    have hts := mul_le_mul_of_nonneg_left htμ.2 hℓ'.le
    have hts' := mul_le_mul_of_nonneg_left htμ.1 hℓ'.le
    rw [heq, hc, abs_le]
    constructor <;> linarith
  · convert hxA using 1
    funext μ
    have hxμ := congrFun hx μ
    rw [Pi.add_apply, cubeIndex_apply_eq_intCast hm x μ (a := (x μ).val) (by simp),
      cubeIndex_apply_eq_intCast hm y μ (a := (y μ).val) (by simp)] at hxμ
    have hmod : (((x μ).val : ℤ) / ℓ) ≡ ((y μ).val : ℤ) / ℓ + t μ [ZMOD N] := by
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_add]
      exact hxμ
    have hcast : ((((y μ).val : ℤ) + t' μ : ℤ) : ZMod m) = (((x μ).val : ℤ) : ZMod m) := by
      rw [ZMod.intCast_eq_intCast_iff, hmz]
      have key : ((y μ).val : ℤ) + t' μ =
          ℓ * (((y μ).val : ℤ) / ℓ + t μ) + ((x μ).val : ℤ) % ℓ := by
        simp only [t']
        push_cast
        ring
      have hx' : ((x μ).val : ℤ) = ℓ * (((x μ).val : ℤ) / ℓ) + ((x μ).val : ℤ) % ℓ := by
        have := Int.emod_add_ediv_mul ((x μ).val : ℤ) ℓ
        linarith
      rw [key]
      conv_rhs => rw [hx']
      exact Int.ModEq.add_right _ (hmod.symm.mul_left' (c := (ℓ : ℤ)))
    rw [Pi.add_apply]
    simpa using hcast

/-! ### The physical tower -/

/-- **The physical cell partitions** of the fine torus `(ℤ/n)^ι`: the cubes of side `M L^j`
(`cubeIndex`), indexed by the coarse torus of `cubeCount n M L j` cubes per axis. -/
def physicalCell (n M L j : ℕ) : (ι → ZMod n) → (ι → ZMod (cubeCount n M L j)) :=
  cubeIndex (M * L ^ j) (cubeCount n M L j)

/-- **The physical cell partitions form a tower** (RS11 `old_terms.md` (4.3)): if the cubes of
the coarsest level `k` tile the torus (`M L^k ∣ n`), every level `j ≤ k` refines the levels
`i ≤ j`, the parent being the floor quotient by `L^{j-i}`. -/
theorem isCellTower_physicalCell {n M L k : ℕ} [NeZero n] (hdvd : M * L ^ k ∣ n) :
    IsCellTower (ι := ι) (Nc := cubeCount n M L) (physicalCell n M L) k := by
  intro i j hij hjk
  refine ⟨cubeIndex (L ^ (j - i)) (cubeCount n M L j), ?_⟩
  have hi : M * L ^ i ∣ n :=
    (Nat.mul_dvd_mul_left M (pow_dvd_pow L (hij.trans hjk))).trans hdvd
  funext x
  change cubeIndex (M * L ^ j) (cubeCount n M L j) x =
    cubeIndex (L ^ (j - i)) (cubeCount n M L j) (cubeIndex (M * L ^ i) (cubeCount n M L i) x)
  have hle : n ≤ M * L ^ i * cubeCount n M L i := (Nat.mul_div_cancel' hi).symm.le
  rw [cubeIndex_cubeIndex hle, mul_assoc, ← pow_add, Nat.add_sub_cancel' hij]

end LatticeGauge.LargeField
