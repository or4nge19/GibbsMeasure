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
* **The physical partitions** into the cells of side `a_j = M R_j L^j` (`physicalCell`; [CA]
  I:53633ff, `R_j` the cell parameter of level `j`): each cell is the floor quotient by `R_j` of
  its level-`j` `M`-cubes of side `M L^j` (`physicalCell_eq_comp`), and the cells form a cell tower
  when `R_i ∣ L R_{i+1}` (a consequence of (R3), `dvd_mul_succ_of_eq_or_eq_mul`;
  `isCellTower_physicalCell`), the parent map being the floor quotient by `a_j / a_i`
  (`cubeIndex_cubeIndex`; RS11 `old_terms.md` (4.3)). `R = 1` gives the cells equal to the
  `M`-cubes. The histories of the expansion are those with `cell = physicalCell n M L R`;
  `IsAdmissibleHistory` is not strengthened.
* **The metric interface is one-sided** (RS11 `old_terms.md` (4.4)): the floor quotient
  `cubeIndex ℓ N` maps the `r`-neighbourhood of `A` into the `⌈r/ℓ⌉`-neighbourhood of its image
  (`cubeIndex_image_cubeNbhd_subset`) and pulls the `s`-neighbourhood of the image back into the
  `(ℓ(s + 1) - 1)`-neighbourhood of `A` (`cubeIndex_preimage_cubeNbhd_subset`). The exact
  pull-back of a neighbourhood is false (RS11 `old_terms.md` Proposition 4.3), and is not
  claimed. The length direction is `cellLinearSize_coarsenCells_le`; its bridge to the torus
  relative lengths (RS11 `old_terms.md` §4.4, item 4) is not in this file.
* **Cell volumes**: a cell of the floor quotient by `s` has `s^d` sites
  (`ncard_preimage_cubeIndex`, `ncard_preimage_physicalCell`), so the volume-loss rate of a
  surviving chain holds for the physical cells (`pow_mul_ncard_preimage_physicalCell_le_of_chain`).
* **Touching and ancestry**: the floor quotient preserves touching (`cellsTouch_cubeIndex`), the
  parent of a physical cell is its floor quotient by the ratio `ℓ_j = L R_{j+1} / R_j` (`L` for a
  constant cell parameter, `ℓ_j ∈ {1, L}` under (R3); `physicalCell_succ_apply`), so a
  component of `Z_j^post` has its parents in one component of `Z_{j+1}`
  (`image_regionComponent_postRegion_physicalCell_subset`, Codex rs26 (3.1)); on the literal
  reading of the waiting clause (iii) nothing is acted upon at the first level of action with
  more than `100` cubes per axis (`not_noPendingInside_of_acceptsAction_physicalCell`, rs26 §2.3).
* **Terminal discard** (Codex rs26 §6.3): the physical counts are `n / (M L^j) = L^{k-j} (n / (M
  L^k))` (`cubeCount_eq_pow_mul`), so for `L ≥ 5` all levels below the three terminal ones have
  `125` cubes per axis (`le_cubeCount_of_add_three_le`) and, for a constant cell parameter, the
  forest rate of a history holds there without any period hypothesis
  (`pow_mul_ncard_preimage_physicalCell_le_of_ancestor_families`); for ratios `1` or `L` with no
  two `1` in a row ([CA] III:31794–31804, the variable cells), `L^{⌊(k-j)/2⌋} N_k ≤ N_j`
  (`pow_div_two_mul_le_of_ratio`), six levels suffice (`le_of_ratio_of_add_six_le`), and the
  forest rate holds for the variable cells
  (`pow_mul_ncard_preimage_physicalCell_le_of_ancestor_families_of_ratio`).
* **The incoming margin in a finer partition**: if the cells of level `j + 1` are the floor
  quotients by `R` of a finer partition (the `M`-cubes, `R` the cell parameter, as for the physical
  cells), the `8 R`-layer neighbourhood of the sites of `Z_j^post` lies over `Ω_{j+1}ᶜ`
  (`cubeNbhd_image_postRegion_subset_preimage_smallFieldComplement`; at the physical cells
  `cubeNbhd_image_postRegion_physicalCell_subset_preimage_smallFieldComplement`). [CA]
  I:53823ff prints `Ω_tᶜ ⊃ (Z_{t-1})^{+5 L a_t}` with `a_t` the cell side; this is false
  (`not_forall_mem_preimage_smallFieldComplement_physicalCell`, `d = 4`, `L = 2`): the true
  margin is eight cells, and [CA]'s own premises give five.
* **The physical cells need no period hypothesis at the levels beyond the tower**: the regions are
  defined on `ZMod 0` (where `n / (M R_j L^j) = 0`), so no
  `∀ j, NeZero (cubeCount n (M * R j) L j)`, which fails for `L ≥ 2`, is assumed.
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

/-- **Every cube of a tiling has a site**: the floor quotient is onto. -/
theorem cubeIndex_surjective {m s Nc : ℕ} [NeZero m] (hm : m = s * Nc) :
    Function.Surjective (cubeIndex (ι := ι) (n := m) s Nc) := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun h ↦ NeZero.ne m (by rw [hm, h, zero_mul])
  have : NeZero Nc := ⟨fun h ↦ NeZero.ne m (by rw [hm, h, mul_zero])⟩
  intro c
  refine ⟨fun μ ↦ (((c μ).val * s : ℤ) : ZMod m), funext fun μ ↦ ?_⟩
  rw [cubeIndex_apply_eq_intCast hm _ μ rfl, Int.mul_ediv_cancel _ (by exact_mod_cast hs.ne'),
    Int.cast_natCast, ZMod.natCast_zmod_val]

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

/-- **The physical cell partitions** of the fine torus `(ℤ/n)^ι` ([CA] I:53633ff, Definition
`4.18:not-scales-partitions`, in the units of the fine lattice, level `j` of spacing `L^j`): the
level-`j` cells are the cubes of side `a_j = M R_j L^j` (`cubeIndex`), `R_j` the cell parameter of
level `j`, indexed by the coarse torus of `n / (M R_j L^j)` cells per axis. The level-`j`
`M`-cubes are the cubes of side `M L^j`; each cell is the floor quotient by `R_j` of its `M`-cubes
(`physicalCell_eq_comp`). [CA]'s (R1) (`R_j` a power of `L`, `R_j ≥ L`) and (R3)
(`R_{j-1} ∈ {R_j, L R_j}`) are hypotheses of the lemmas that use them; `R = 1` gives the cells
equal to the `M`-cubes. -/
def physicalCell (n M L : ℕ) (R : ℕ → ℕ) (j : ℕ) :
    (ι → ZMod n) → (ι → ZMod (cubeCount n (M * R j) L j)) :=
  cubeIndex (M * R j * L ^ j) (cubeCount n (M * R j) L j)

/-- **(R3) gives the divisibility of the cell parameters**: `R_j ∈ {R_{j+1}, L R_{j+1}}` implies
`R_j ∣ L R_{j+1}` (the hypothesis of `isCellTower_physicalCell`). -/
theorem dvd_mul_succ_of_eq_or_eq_mul {L j : ℕ} {R : ℕ → ℕ}
    (h : R j = R (j + 1) ∨ R j = L * R (j + 1)) : R j ∣ L * R (j + 1) := by
  rcases h with h | h <;> rw [h]
  · exact dvd_mul_left _ _

/-- **Consecutive cell sides**: `a_{j+1} = a_j ℓ_j` when `L R_{j+1} = ℓ_j R_j`. -/
theorem mul_mul_pow_succ_eq {M L ℓ j : ℕ} {R : ℕ → ℕ} (hℓ : L * R (j + 1) = ℓ * R j) :
    M * R (j + 1) * L ^ (j + 1) = M * R j * L ^ j * ℓ := by
  calc M * R (j + 1) * L ^ (j + 1) = M * L ^ j * (L * R (j + 1)) := by ring
    _ = M * R j * L ^ j * ℓ := by rw [hℓ]; ring

/-- **The cell sides divide along a tower** ([CA] I:53633ff, "`a_i ∣ a_{i'}` for `i ≤ i'`"): if
`R_i ∣ L R_{i+1}` for `i < k`, then `M R_i L^i ∣ M R_j L^j` for `i ≤ j ≤ k`. -/
theorem mul_mul_pow_dvd_of_le {M L k : ℕ} {R : ℕ → ℕ} (hR : ∀ i < k, R i ∣ L * R (i + 1))
    {i j : ℕ} (hij : i ≤ j) (hjk : j ≤ k) : M * R i * L ^ i ∣ M * R j * L ^ j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j hij ih =>
    obtain ⟨c, hc⟩ := hR j (by omega)
    refine (ih (by omega)).trans ⟨c, ?_⟩
    calc M * R (j + 1) * L ^ (j + 1) = M * L ^ j * (L * R (j + 1)) := by ring
      _ = M * R j * L ^ j * c := by rw [hc]; ring

/-- **The physical cell partitions form a tower** (RS11 `old_terms.md` (4.3)): if the cells of the
coarsest level `k` tile the torus (`M R_k L^k ∣ n`) and `R_i ∣ L R_{i+1}` for `i < k` ((R3)), every
level `j ≤ k` refines the levels `i ≤ j`, the parent being the floor quotient by `a_j / a_i`. -/
theorem isCellTower_physicalCell {n M L k : ℕ} {R : ℕ → ℕ} [NeZero n]
    (hR : ∀ i < k, R i ∣ L * R (i + 1)) (hdvd : M * R k * L ^ k ∣ n) :
    IsCellTower (ι := ι) (Nc := fun j ↦ cubeCount n (M * R j) L j) (physicalCell n M L R) k := by
  intro i j hij hjk
  have hij' : M * R i * L ^ i ∣ M * R j * L ^ j := mul_mul_pow_dvd_of_le hR hij hjk
  have hi : M * R i * L ^ i ∣ n := hij'.trans ((mul_mul_pow_dvd_of_le hR hjk le_rfl).trans hdvd)
  refine ⟨cubeIndex ((M * R j * L ^ j) / (M * R i * L ^ i)) (cubeCount n (M * R j) L j), ?_⟩
  funext x
  change cubeIndex (M * R j * L ^ j) (cubeCount n (M * R j) L j) x =
    cubeIndex ((M * R j * L ^ j) / (M * R i * L ^ i)) (cubeCount n (M * R j) L j)
      (cubeIndex (M * R i * L ^ i) (cubeCount n (M * R i) L i) x)
  have hle : n ≤ M * R i * L ^ i * cubeCount n (M * R i) L i := (Nat.mul_div_cancel' hi).symm.le
  rw [cubeIndex_cubeIndex hle, Nat.mul_div_cancel' hij']

/-! ### Cell volumes -/

/-- **Every cell of the floor quotient has `s^d` sites**: on the torus `(ℤ/(s N))^ι` the preimage
under `cubeIndex s N` of a set `S` of cells has `s^{|ι|} |S|` sites (the sites of a cell `c` are
`c s + k`, `0 ≤ k < s`). -/
theorem ncard_preimage_cubeIndex [Fintype ι] {m s N : ℕ} [NeZero m] (hm : m = s * N)
    (S : Set (ι → ZMod N)) :
    (cubeIndex (n := m) s N ⁻¹' S).ncard = s ^ Fintype.card ι * S.ncard := by
  classical
  have hs : 0 < s := Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne m (by rw [hm, h0, zero_mul])
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne m (by rw [hm, h0, mul_zero])
  have : NeZero N := ⟨hN.ne'⟩
  have hlt : ∀ (c : ZMod N) (k : Fin s), c.val * s + k < m := fun c k ↦ by
    have hc := ZMod.val_lt c
    have hk := k.2
    rw [hm]
    nlinarith
  let φ : (ι → ZMod N) × (ι → Fin s) ≃ (ι → ZMod m) :=
    { toFun := fun p i ↦ (((p.1 i).val * s + p.2 i : ℕ) : ZMod m)
      invFun := fun x ↦ (cubeIndex s N x, fun i ↦ ⟨(x i).val % s, Nat.mod_lt _ hs⟩)
      left_inv := fun p ↦ by
        obtain ⟨c, k⟩ := p
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ Fin.ext ?_)
        · change ((((((c i).val * s + k i : ℕ) : ZMod m)).val / s : ℕ) : ZMod N) = c i
          rw [ZMod.val_natCast_of_lt (hlt _ _), Nat.mul_comm, Nat.mul_add_div hs,
            Nat.div_eq_of_lt (k i).2, add_zero, ZMod.natCast_zmod_val]
        · change ((((c i).val * s + k i : ℕ) : ZMod m)).val % s = k i
          rw [ZMod.val_natCast_of_lt (hlt _ _), Nat.mul_comm, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (k i).2]
      right_inv := fun x ↦ funext fun i ↦ by
        change ((((cubeIndex s N x i).val * s + (x i).val % s : ℕ)) : ZMod m) = x i
        rw [val_cubeIndex hm.le x i, Nat.div_add_mod']
        exact ZMod.natCast_zmod_val (x i) }
  have hpre : cubeIndex (n := m) s N ⁻¹' S = φ '' (S ×ˢ Set.univ) := by
    ext x
    constructor
    · intro hx
      exact ⟨φ.symm x, ⟨hx, Set.mem_univ _⟩, φ.apply_symm_apply x⟩
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      have e : cubeIndex s N (φ p) = p.1 := congrArg Prod.fst (φ.symm_apply_apply p)
      change cubeIndex s N (φ p) ∈ S
      rw [e]
      exact hp
  rw [hpre, Set.ncard_image_of_injective _ φ.injective, Set.ncard_prod, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Nat.mul_comm]

/-- **The physical cells have `(M R_j L^j)^d` sites each** when they tile the torus. -/
theorem ncard_preimage_physicalCell [Fintype ι] {n M L j : ℕ} {R : ℕ → ℕ} [NeZero n]
    (hdvd : M * R j * L ^ j ∣ n) (S : Set (ι → ZMod (cubeCount n (M * R j) L j))) :
    (physicalCell n M L R j ⁻¹' S).ncard = (M * R j * L ^ j) ^ Fintype.card ι * S.ncard :=
  ncard_preimage_cubeIndex (Nat.mul_div_cancel' hdvd).symm S

/-- **The volume-loss rate along a surviving chain of the physical cells** (research note RS18 r3
(3.3)–(3.4)): `pow_mul_ncard_preimage_le_of_chain` for the cells of side `M R_j L^j`, whose common
number of sites per cell (`ncard_preimage_physicalCell`) is the cell-volume hypothesis there. -/
theorem pow_mul_ncard_preimage_physicalCell_le_of_chain [Fintype ι] {n M L : ℕ} {R : ℕ → ℕ}
    [NeZero n] (h : (j : ℕ) → HistoryStep (ι → ZMod (cubeCount n (M * R j) L j)))
    (t₀ m : ℕ) (hdvd : ∀ k < m, M * R (t₀ + k + 1) * L ^ (t₀ + k + 1) ∣ n)
    (C : (k : ℕ) → Set (ι → ZMod (cubeCount n (M * R (t₀ + k)) L (t₀ + k))))
    (hN : ∀ k < m, 100 < cubeCount n (M * R (t₀ + k + 1)) L (t₀ + k + 1))
    (hpost : ∀ k < m, C k ⊆ postRegion (physicalCell n M L R) h (t₀ + k))
    (hcomp : ∀ k < m, ∃ x, C (k + 1) =
      regionComponent (largeFieldRegion (physicalCell n M L R) h (t₀ + k + 1)) x ∧
        FitsIn 100 (C (k + 1)))
    (hnest : ∀ k < m, physicalCell n M L R (t₀ + k) ⁻¹' C k ⊆
      physicalCell n M L R (t₀ + k + 1) ⁻¹' C (k + 1)) :
    ((1 + 2 * 10 / 100 : ℝ) ^ Fintype.card ι) ^ m * (physicalCell n M L R t₀ ⁻¹' C 0).ncard ≤
      (physicalCell n M L R (t₀ + m) ⁻¹' C m).ncard :=
  pow_mul_ncard_preimage_le_of_chain (Nc := fun j ↦ cubeCount n (M * R j) L j)
    (cell := physicalCell n M L R) (h := h) t₀ m
    (fun k ↦ (M * R (t₀ + k + 1) * L ^ (t₀ + k + 1)) ^ Fintype.card ι) C
    (fun k hk S ↦ ncard_preimage_physicalCell (R := R) (j := t₀ + k + 1) (hdvd k hk) S) hN hpost
    hcomp hnest

/-! ### Discarding the terminal levels -/

/-- **The physical cube counts of a tower**: `n / (M L^j) = L^{k - j} (n / (M L^k))` when the
cubes of level `k` tile the torus, `j ≤ k`. -/
theorem cubeCount_eq_pow_mul {n M L j k : ℕ} [NeZero n] (hdvd : M * L ^ k ∣ n) (hjk : j ≤ k) :
    cubeCount n M L j = L ^ (k - j) * cubeCount n M L k := by
  obtain ⟨q, hq⟩ := hdvd
  have hk : M * L ^ k = M * L ^ j * L ^ (k - j) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hjk]
  have hk0 : 0 < M * L ^ k :=
    Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne n (by rw [hq, h0, zero_mul])
  have hj0 : 0 < M * L ^ j := Nat.pos_of_ne_zero fun h0 ↦ hk0.ne' (by rw [hk, h0, zero_mul])
  have e1 : n / (M * L ^ k) = q := by rw [hq, Nat.mul_div_cancel_left _ hk0]
  have e2 : n / (M * L ^ j) = L ^ (k - j) * q := by
    rw [hq, hk, show M * L ^ j * L ^ (k - j) * q = M * L ^ j * (L ^ (k - j) * q) by ring,
      Nat.mul_div_cancel_left _ hj0]
  unfold cubeCount
  rw [e1, e2]

/-- **A tiling level has a cube**: `1 ≤ n / (M L^k)` when `M L^k ∣ n ≠ 0`. -/
theorem one_le_cubeCount {n M L k : ℕ} [NeZero n] (hdvd : M * L ^ k ∣ n) :
    1 ≤ cubeCount n M L k := by
  obtain ⟨q, hq⟩ := hdvd
  have hk0 : 0 < M * L ^ k :=
    Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne n (by rw [hq, h0, zero_mul])
  have hq0 : q ≠ 0 := fun h0 ↦ NeZero.ne n (by rw [hq, h0, mul_zero])
  unfold cubeCount
  rw [hq, Nat.mul_div_cancel_left _ hk0]
  omega

/-- **Three terminal levels suffice for the physical tower** (Codex rs26 §6.4, last paragraph):
for `L ≥ 5`, every level `j` with `j + 3 ≤ k` has at least `5³ = 125` cubes per axis, more than
the `100` cells of a component fitting in `100`; no period is assumed at the top. -/
theorem le_cubeCount_of_add_three_le {n M L j k : ℕ} [NeZero n] (hL : 5 ≤ L)
    (hdvd : M * L ^ k ∣ n) (hjk : j + 3 ≤ k) : 125 ≤ cubeCount n M L j := by
  rw [cubeCount_eq_pow_mul hdvd (by omega)]
  have h3 : 5 ^ 3 ≤ L ^ (k - j) :=
    (Nat.pow_le_pow_left hL 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc 125 = 5 ^ 3 * 1 := by norm_num
    _ ≤ L ^ (k - j) * cubeCount n M L k := Nat.mul_le_mul h3 (one_le_cubeCount hdvd)

/-- **Ratios `1` or `L`, never two `1` in a row** (Codex rs26 §6.3): if `N_j = ℓ_j N_{j+1}` with
`ℓ_j ∈ {1, L}`, `L ≥ 1`, and of two consecutive ratios one is `L`, then
`L^{⌊(k - j)/2⌋} N_k ≤ N_j`: each consecutive pair of ratios contributes at least `L`. These are
the ratio conditions of the physical cells of [CA] III:31794–31804 (variable `R`); they are
hypotheses here, to be discharged at the source's cells. -/
theorem pow_div_two_mul_le_of_ratio {L k : ℕ} {Nc ℓ : ℕ → ℕ} (hL : 1 ≤ L)
    (hNc : ∀ j < k, Nc j = ℓ j * Nc (j + 1)) (hℓ : ∀ j < k, ℓ j = 1 ∨ ℓ j = L)
    (hpair : ∀ j, j + 1 < k → ℓ j = L ∨ ℓ (j + 1) = L) {j : ℕ} (hj : j ≤ k) :
    L ^ ((k - j) / 2) * Nc k ≤ Nc j := by
  suffices H : ∀ m j, j + m = k → L ^ (m / 2) * Nc k ≤ Nc j from H (k - j) j (by omega)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j hjm
    rcases m with _ | _ | m
    · rw [show j = k by omega]
      simp
    · have hjk : j < k := by omega
      have hℓ1 : 1 ≤ ℓ j := by rcases hℓ j hjk with h1 | h1 <;> omega
      rw [hNc j hjk, show j + 1 = k by omega]
      simpa using Nat.mul_le_mul_right (Nc k) hℓ1
    · have hjk : j < k := by omega
      have ih' := ih m (by omega) (j + 2) (by omega)
      have hpj : L ≤ ℓ j * ℓ (j + 1) := by
        rcases hpair j (by omega) with h3 | h3
        · rw [h3]
          rcases hℓ (j + 1) (by omega) with h2 | h2 <;> rw [h2] <;> nlinarith
        · rw [h3]
          rcases hℓ j hjk with h2 | h2 <;> rw [h2] <;> nlinarith
      rw [hNc j hjk, hNc (j + 1) (by omega)]
      calc L ^ ((m + 1 + 1) / 2) * Nc k = L * (L ^ (m / 2) * Nc k) := by
            rw [show (m + 1 + 1) / 2 = m / 2 + 1 by omega, pow_succ]
            ring
        _ ≤ (ℓ j * ℓ (j + 1)) * Nc (j + 2) := Nat.mul_le_mul hpj ih'
        _ = ℓ j * (ℓ (j + 1) * Nc (j + 1 + 1)) := by ring

/-- **Six terminal levels suffice for ratios `1` or `L`** (Codex rs26 §6.3): under the ratio
conditions of `pow_div_two_mul_le_of_ratio`, `L ≥ 5` and `N_k ≥ 1`, every level `j` with
`j + 6 ≤ k` has `N_j ≥ 125`. -/
theorem le_of_ratio_of_add_six_le {L k : ℕ} {Nc ℓ : ℕ → ℕ} (hL : 5 ≤ L)
    (hNc : ∀ j < k, Nc j = ℓ j * Nc (j + 1)) (hℓ : ∀ j < k, ℓ j = 1 ∨ ℓ j = L)
    (hpair : ∀ j, j + 1 < k → ℓ j = L ∨ ℓ (j + 1) = L) (hk : 1 ≤ Nc k) {j : ℕ}
    (hj : j + 6 ≤ k) : 125 ≤ Nc j := by
  have h := pow_div_two_mul_le_of_ratio (by omega) hNc hℓ hpair (j := j) (by omega)
  have h3 : 5 ^ 3 ≤ L ^ ((k - j) / 2) :=
    (Nat.pow_le_pow_left hL 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc 125 = 5 ^ 3 * 1 := by norm_num
    _ ≤ L ^ ((k - j) / 2) * Nc k := Nat.mul_le_mul h3 hk
    _ ≤ Nc j := h

/-- **The ratio conditions of the variable cells hold with drops** (the witness of the
hypotheses of `pow_mul_ncard_preimage_physicalCell_le_of_ancestor_families_of_ratio`): for
`K ≥ 1` the cell parameters `R_j = L^{⌊(K - j + 1)/2⌋ + 1}` (powers of `L`, `R_j ≥ L`: (R1)) have
the ratios `ℓ_j = 1` for `K - j` odd and `ℓ_j = L` for `K - j` even ((R3)), never `1` twice in a
row, and `ℓ_{K-1} = 1`. -/
theorem exists_cellRatio_of_one_le (L : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    ∃ R ℓ : ℕ → ℕ, (∀ j, ∃ e, 1 ≤ e ∧ R j = L ^ e) ∧ (∃ j < K, ℓ j = 1) ∧
      (∀ j < K, L * R (j + 1) = ℓ j * R j) ∧ (∀ j < K, ℓ j = 1 ∨ ℓ j = L) ∧
        ∀ j, j + 1 < K → ℓ j = L ∨ ℓ (j + 1) = L := by
  refine ⟨fun j ↦ L ^ ((K - j + 1) / 2 + 1), fun j ↦ if (K - j) % 2 = 1 then 1 else L,
    fun j ↦ ⟨_, by omega, rfl⟩, ⟨K - 1, by omega, ite_eq_left (by omega)⟩, fun j hj ↦ ?_,
    fun j _ ↦ ?_, fun j hj ↦ ?_⟩
  · dsimp only
    rcases Nat.mod_two_eq_zero_or_one (K - j) with h | h
    · rw [ite_eq_right (by omega), show K - (j + 1) + 1 = K - j by omega,
        show (K - j + 1) / 2 = (K - j) / 2 by omega]
    · rw [ite_eq_left h, show K - (j + 1) + 1 = K - j by omega,
        show (K - j + 1) / 2 = (K - j) / 2 + 1 by omega, pow_succ L ((K - j) / 2 + 1)]
      ring
  · dsimp only
    split_ifs <;> simp
  · dsimp only
    rcases Nat.mod_two_eq_zero_or_one (K - j) with h | h
    · exact Or.inl (ite_eq_right (by omega))
    · exact Or.inr (ite_eq_right (by omega))

/-- **Consecutive physical cell counts**: `n / a_j = ℓ_j (n / a_{j+1})` when the cells of level
`j + 1` tile the torus and `L R_{j+1} = ℓ_j R_j`. -/
theorem cubeCount_mul_eq_mul_cubeCount_mul_succ {n M L ℓ j : ℕ} {R : ℕ → ℕ} [NeZero n]
    (hdvd : M * R (j + 1) * L ^ (j + 1) ∣ n) (hℓ : L * R (j + 1) = ℓ * R j) :
    cubeCount n (M * R j) L j = ℓ * cubeCount n (M * R (j + 1)) L (j + 1) := by
  obtain ⟨q, hq⟩ := hdvd
  have e := mul_mul_pow_succ_eq (M := M) hℓ
  have h1 : 0 < M * R (j + 1) * L ^ (j + 1) :=
    Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne n (by rw [hq, h0, zero_mul])
  have h0 : 0 < M * R j * L ^ j :=
    Nat.pos_of_ne_zero fun h0 ↦ h1.ne' (by rw [e, h0, zero_mul])
  unfold cubeCount
  rw [Nat.div_eq_of_eq_mul_left h0 (show n = ℓ * q * (M * R j * L ^ j) by rw [hq, e]; ring),
    Nat.div_eq_of_eq_mul_left h1 (show n = q * (M * R (j + 1) * L ^ (j + 1)) by rw [hq]; ring)]

/-- **The volume-loss rate along a forest of ancestors of the physical cells of a constant cell
parameter `R₀`, below the three terminal levels** (Codex rs26 §6.4, (6.4) for the constant-ratio
tower): `pow_mul_ncard_preimage_le_of_ancestor_families` for the cells of side `M R₀ L^j`,
`L ≥ 5`, up to `t₀ + m` with `t₀ + m + 3 ≤ K`, `M R₀ L^K ∣ n`: the cell counts
(`le_cubeCount_of_add_three_le`) and the cell volumes (`ncard_preimage_physicalCell`) are
discharged; no period is assumed. -/
theorem pow_mul_ncard_preimage_physicalCell_le_of_ancestor_families [Fintype ι] {n M L R₀ : ℕ}
    [NeZero n]
    (h : (j : ℕ) → HistoryStep (ι → ZMod (cubeCount n (M * R₀) L j))) {K : ℕ} (hL : 5 ≤ L)
    (hdvd : M * R₀ * L ^ K ∣ n) (t₀ m : ℕ) (hm : t₀ + m + 3 ≤ K)
    (S : (k : ℕ) → Set (ι → ZMod (cubeCount n (M * R₀) L (t₀ + k))))
    (hpost : ∀ k < m, S k ⊆ postRegion (physicalCell n M L fun _ ↦ R₀) h (t₀ + k))
    (hfam : ∀ k < m, ∃ ℰ : Finset (Set (ι → ZMod (cubeCount n (M * R₀) L (t₀ + k + 1)))),
      S (k + 1) = (⋃ E ∈ ℰ, E) ∧ ∀ E ∈ ℰ,
        (∃ x, E = regionComponent
          (largeFieldRegion (physicalCell n M L fun _ ↦ R₀) h (t₀ + k + 1)) x) ∧ FitsIn 100 E)
    (hnest : ∀ k < m, physicalCell n M L (fun _ ↦ R₀) (t₀ + k) ⁻¹' S k ⊆
      physicalCell n M L (fun _ ↦ R₀) (t₀ + k + 1) ⁻¹' S (k + 1)) :
    ((1 + 2 * 10 / 100 : ℝ) ^ Fintype.card ι) ^ m *
        (physicalCell n M L (fun _ ↦ R₀) t₀ ⁻¹' S 0).ncard ≤
      (physicalCell n M L (fun _ ↦ R₀) (t₀ + m) ⁻¹' S m).ncard :=
  pow_mul_ncard_preimage_le_of_ancestor_families t₀ m
    (fun k ↦ (M * R₀ * L ^ (t₀ + k + 1)) ^ Fintype.card ι) S
    (fun k _ S' ↦ ncard_preimage_physicalCell (R := fun _ ↦ R₀)
      ((Nat.mul_dvd_mul_left (M * R₀) (pow_dvd_pow L (by omega))).trans hdvd) S')
    (fun k _ ↦ lt_of_lt_of_le (by norm_num)
      (le_cubeCount_of_add_three_le hL hdvd (j := t₀ + k + 1) (by omega))) hpost hfam hnest

/-- **The volume-loss rate along a forest of ancestors of the variable physical cells, below six
terminal levels** ([CA] III:31794–31804, Codex rs26 §6.3–§6.4): if the ratios
`ℓ_j = L R_{j+1} / R_j` of the cell parameters are `1` or `L`, never `1` twice in a row (the flow
facts of [CA] III; witness with drops: `exists_cellRatio_of_one_le`), `L ≥ 5`, `M R_K L^K ∣ n`
and `t₀ + m + 6 ≤ K`, the cell counts (`le_of_ratio_of_add_six_le`) and the cell volumes
(`ncard_preimage_physicalCell`) of `pow_mul_ncard_preimage_le_of_ancestor_families` are
discharged; no period is assumed. -/
theorem pow_mul_ncard_preimage_physicalCell_le_of_ancestor_families_of_ratio [Fintype ι]
    {n M L K : ℕ} {R ℓ : ℕ → ℕ} [NeZero n]
    (h : (j : ℕ) → HistoryStep (ι → ZMod (cubeCount n (M * R j) L j))) (hL : 5 ≤ L)
    (hdvd : M * R K * L ^ K ∣ n) (hR : ∀ j < K, L * R (j + 1) = ℓ j * R j)
    (hℓ : ∀ j < K, ℓ j = 1 ∨ ℓ j = L) (hpair : ∀ j, j + 1 < K → ℓ j = L ∨ ℓ (j + 1) = L)
    (t₀ m : ℕ) (hm : t₀ + m + 6 ≤ K)
    (S : (k : ℕ) → Set (ι → ZMod (cubeCount n (M * R (t₀ + k)) L (t₀ + k))))
    (hpost : ∀ k < m, S k ⊆ postRegion (physicalCell n M L R) h (t₀ + k))
    (hfam : ∀ k < m,
      ∃ ℰ : Finset (Set (ι → ZMod (cubeCount n (M * R (t₀ + k + 1)) L (t₀ + k + 1)))),
        S (k + 1) = (⋃ E ∈ ℰ, E) ∧ ∀ E ∈ ℰ,
          (∃ x, E = regionComponent (largeFieldRegion (physicalCell n M L R) h (t₀ + k + 1)) x) ∧
            FitsIn 100 E)
    (hnest : ∀ k < m, physicalCell n M L R (t₀ + k) ⁻¹' S k ⊆
      physicalCell n M L R (t₀ + k + 1) ⁻¹' S (k + 1)) :
    ((1 + 2 * 10 / 100 : ℝ) ^ Fintype.card ι) ^ m * (physicalCell n M L R t₀ ⁻¹' S 0).ncard ≤
      (physicalCell n M L R (t₀ + m) ⁻¹' S m).ncard := by
  have hR' : ∀ i < K, R i ∣ L * R (i + 1) := fun i hi ↦ ⟨ℓ i, by rw [hR i hi, mul_comm]⟩
  have hdj : ∀ j ≤ K, M * R j * L ^ j ∣ n :=
    fun j hj ↦ (mul_mul_pow_dvd_of_le hR' hj le_rfl).trans hdvd
  have hNc : ∀ j < K, cubeCount n (M * R j) L j = ℓ j * cubeCount n (M * R (j + 1)) L (j + 1) :=
    fun j hj ↦ cubeCount_mul_eq_mul_cubeCount_mul_succ (hdj (j + 1) hj) (hR j hj)
  refine pow_mul_ncard_preimage_le_of_ancestor_families (Nc := fun j ↦ cubeCount n (M * R j) L j)
    (cell := physicalCell n M L R) (h := h) t₀ m
    (fun k ↦ (M * R (t₀ + k + 1) * L ^ (t₀ + k + 1)) ^ Fintype.card ι) S
    (fun k _ S' ↦ ncard_preimage_physicalCell (R := R) (j := t₀ + k + 1) (hdj _ (by omega)) S')
    (fun k _ ↦ ?_) hpost hfam hnest
  exact lt_of_lt_of_le (by norm_num) (le_of_ratio_of_add_six_le
    (Nc := fun j ↦ cubeCount n (M * R j) L j) hL hNc hℓ hpair (one_le_cubeCount hdvd)
    (j := t₀ + k + 1) (by omega))

/-! ### Touching and ancestry through the floor quotient -/

/-- **The floor quotient preserves touching** (Codex rs26 §3.1): coarse cells of touching cells
touch (`cubeIndex_image_cubeNbhd_subset` at radius `1`, `cellsTouch_iff_mem_cubeNbhd_one`). -/
theorem cellsTouch_cubeIndex {m ℓ N : ℕ} [NeZero m] (hℓ : 0 < ℓ) (hm : m = ℓ * N)
    {a b : ι → ZMod m} (h : CellsTouch a b) :
    CellsTouch (cubeIndex ℓ N a) (cubeIndex ℓ N b) := by
  rw [cellsTouch_iff_mem_cubeNbhd_one] at h ⊢
  have := cubeIndex_image_cubeNbhd_subset hℓ hm 1 {a} ⟨b, h, rfl⟩
  rwa [Set.image_singleton, Nat.add_sub_cancel_left, Nat.div_self hℓ] at this

/-- **Consecutive physical counts**: `n / (M L^j) = L (n / (M L^{j+1}))` for `j < k`,
`M L^k ∣ n`. -/
theorem cubeCount_eq_mul_cubeCount_succ {n M L j k : ℕ} [NeZero n] (hdvd : M * L ^ k ∣ n)
    (hjk : j < k) : cubeCount n M L j = L * cubeCount n M L (j + 1) := by
  rw [cubeCount_eq_pow_mul hdvd hjk.le, cubeCount_eq_pow_mul hdvd hjk,
    show k - j = k - (j + 1) + 1 by omega, pow_succ]
  ring

/-- **The parent of a physical cell is its floor quotient by the ratio** `ℓ_j` of the cell sides,
`L R_{j+1} = ℓ_j R_j` (`ℓ_j = L` for a constant cell parameter, `ℓ_j ∈ {1, L}` under (R3)). -/
theorem physicalCell_succ_apply {n M L ℓ j : ℕ} {R : ℕ → ℕ} [NeZero n]
    (hdvd : M * R j * L ^ j ∣ n) (hℓ : L * R (j + 1) = ℓ * R j) (x : ι → ZMod n) :
    physicalCell n M L R (j + 1) x =
      cubeIndex ℓ (cubeCount n (M * R (j + 1)) L (j + 1)) (physicalCell n M L R j x) := by
  unfold physicalCell
  rw [cubeIndex_cubeIndex (m' := cubeCount n (M * R j) L j) (Nat.mul_div_cancel' hdvd).symm.le,
    mul_mul_pow_succ_eq hℓ]

/-- **The parent data of the physical cells** at a level `j + 1` whose cells tile the torus, with
`L R_{j+1} = ℓ_j R_j`: the cells of level `j` tile it, there is a cell of level `j`, and
`0 < ℓ_j`. -/
theorem physicalCell_parent_data {n M L ℓ j : ℕ} {R : ℕ → ℕ} [NeZero n]
    (hdvd : M * R (j + 1) * L ^ (j + 1) ∣ n) (hℓ : L * R (j + 1) = ℓ * R j) :
    M * R j * L ^ j ∣ n ∧ NeZero (cubeCount n (M * R j) L j) ∧ 0 < ℓ := by
  have hdj : M * R j * L ^ j ∣ n := (Dvd.intro ℓ (mul_mul_pow_succ_eq hℓ).symm).trans hdvd
  refine ⟨hdj, ⟨by have := one_le_cubeCount hdj; omega⟩, Nat.pos_of_ne_zero fun h0 ↦ ?_⟩
  obtain ⟨q, hq⟩ := hdvd
  exact NeZero.ne n (by rw [hq, mul_mul_pow_succ_eq hℓ, h0, mul_zero, zero_mul])

/-- **A component of `Z_j^post` of the physical cells has one parent** (Codex rs26 §3.1, (3.1),
for `cell = physicalCell n M L R`): the floor quotients by the ratio `ℓ_j` (`L R_{j+1} = ℓ_j R_j`)
of the cells of a component of `Z_j^post` lie in one component of `Z_{j+1}`, when the cells of
level `j + 1` tile the torus. -/
theorem image_regionComponent_postRegion_physicalCell_subset {n M L ℓ : ℕ} {R : ℕ → ℕ}
    [NeZero n] (h : (j : ℕ) → HistoryStep (ι → ZMod (cubeCount n (M * R j) L j))) {j : ℕ}
    (hdvd : M * R (j + 1) * L ^ (j + 1) ∣ n) (hℓ : L * R (j + 1) = ℓ * R j)
    (z : ι → ZMod (cubeCount n (M * R j) L j)) :
    cubeIndex ℓ (cubeCount n (M * R (j + 1)) L (j + 1)) ''
        regionComponent (postRegion (physicalCell n M L R) h j) z ⊆
      regionComponent (largeFieldRegion (physicalCell n M L R) h (j + 1))
        (cubeIndex ℓ (cubeCount n (M * R (j + 1)) L (j + 1)) z) := by
  obtain ⟨hdj, hNj, hℓ0⟩ := physicalCell_parent_data hdvd hℓ
  exact image_regionComponent_postRegion_subset (physicalCell n M L R) h
    (cubeIndex ℓ (cubeCount n (M * R (j + 1)) L (j + 1))) (physicalCell_succ_apply hdj hℓ)
    (fun _ _ ↦ cellsTouch_cubeIndex hℓ0 (cubeCount_mul_eq_mul_cubeCount_mul_succ hdvd hℓ))
    (cubeIndex_surjective (Nat.mul_div_cancel' hdj).symm) z

/-- **The literal reading of the waiting clause deadlocks on the physical cells** (Codex rs26
§2.3, `not_noPendingInside_of_acceptsAction` with the floor quotient by the ratio `ℓ_j` as parent
map): with more than `100` cells per axis at a level `j + 1` whose cells tile the torus, at the
first level of action no component accepting the action with a positive waiting depth satisfies
(iii) on the literal reading; it is proper since it fits in `100` cells (`not_fitsIn_univ`). -/
theorem not_noPendingInside_of_acceptsAction_physicalCell [Finite ι] [Nonempty ι] {n M L ℓ : ℕ}
    {R : ℕ → ℕ} [NeZero n] (h : (j : ℕ) → HistoryStep (ι → ZMod (cubeCount n (M * R j) L j)))
    {Nwait : ℕ → ℕ} {j : ℕ} (hdvd : M * R (j + 1) * L ^ (j + 1) ∣ n)
    (hℓ : L * R (j + 1) = ℓ * R j) (hN : 100 < cubeCount n (M * R (j + 1)) L (j + 1))
    (hfirst : ∀ s, 1 ≤ s → s ≤ j → (h s).acted = ∅)
    {C : Set (ι → ZMod (cubeCount n (M * R (j + 1)) L (j + 1)))}
    (hC : AcceptsAction (physicalCell n M L R) h Nwait (j + 1) C) (hw : 1 ≤ Nwait (j + 1)) :
    ¬ NoPendingInside (physicalCell n M L R) h (j + 1) C := by
  obtain ⟨hdj, hNj, hℓ0⟩ := physicalCell_parent_data hdvd hℓ
  have : NeZero (cubeCount n (M * R (j + 1)) L (j + 1)) := ⟨by omega⟩
  exact not_noPendingInside_of_acceptsAction (Nc := fun j ↦ cubeCount n (M * R j) L j)
    (cell := physicalCell n M L R) (h := h) (cubeIndex ℓ (cubeCount n (M * R (j + 1)) L (j + 1)))
    (physicalCell_succ_apply (R := R) (j := j) hdj hℓ)
    (fun _ _ ↦ cellsTouch_cubeIndex hℓ0 (cubeCount_mul_eq_mul_cubeCount_mul_succ hdvd hℓ))
    (cubeIndex_surjective (Nat.mul_div_cancel' hdj).symm)
    (cubeIndex_surjective (Nat.mul_div_cancel' hdvd).symm) hfirst hC hw
    fun hu ↦ not_fitsIn_univ hN (hu ▸ hC.2.1)

/-! ### The incoming margin of the small-field domain in a finer partition -/

/-- **The cells are floor quotients of the `M`-cubes** ([CA] I:53633ff, `M u_i ∣ a_i`): the cell
of level `j` of a site is the floor quotient by `R_j` of its `M`-cube of side `M L^j`, when the
`M`-cubes tile the torus: the hypothesis on the cells of
`inter_preimage_cubeNbhd_postRegion_subset_sdiff_preparedDomains`. -/
theorem physicalCell_eq_comp {n M L j : ℕ} {R : ℕ → ℕ} [NeZero n] (hdvd : M * L ^ j ∣ n) :
    physicalCell (ι := ι) n M L R j =
      cubeIndex (R j) (cubeCount n (M * R j) L j) ∘
        cubeIndex (M * L ^ j) (cubeCount n M L j) := by
  funext x
  unfold physicalCell
  rw [Function.comp_apply, cubeIndex_cubeIndex (m' := cubeCount n M L j)
    (Nat.mul_div_cancel' hdvd).symm.le, show M * L ^ j * R j = M * R j * L ^ j by ring]

/-- **The counts of a constant cell parameter**: `n / (M L^j) = R (n / (M R L^j))` when
`M R L^j ∣ n`. -/
theorem cubeCount_eq_mul_cubeCount_mul {n M R L j : ℕ} [NeZero n] (hdvd : M * R * L ^ j ∣ n) :
    cubeCount n M L j = R * cubeCount n (M * R) L j := by
  obtain ⟨q, rfl⟩ := hdvd
  have hpos : 0 < M * R * L ^ j :=
    Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne (M * R * L ^ j * q) (by rw [h0, zero_mul])
  have h1 : 0 < M * L ^ j := Nat.pos_of_ne_zero fun h0 ↦
    hpos.ne' (by rw [show M * R * L ^ j = M * L ^ j * R by ring, h0, zero_mul])
  unfold cubeCount
  rw [Nat.div_eq_of_eq_mul_left h1 (show M * R * L ^ j * q = R * q * (M * L ^ j) by ring),
    Nat.div_eq_of_eq_mul_left hpos (show M * R * L ^ j * q = q * (M * R * L ^ j) by ring)]

/-- **The incoming margin in a finer partition** (the margin of [CA] I:53823ff at the strength
(4.15.a) gives, with the cell parameter): if the cells of level `j + 1` are the floor quotient
by `R` of a finer partition `q` of the torus (the `M`-cubes of that level, `R = R_{j+1}` the cell
parameter of [CA] I:53633ff), the `8 R`-layer neighbourhood, in `q`, of the sites of `Z_j^post`
lies over `Ω_{j+1}ᶜ` (`cubeNbhd_eight_incomingHull_subset_smallFieldComplement`,
`cubeIndex_image_cubeNbhd_subset`). -/
theorem cubeNbhd_image_postRegion_subset_preimage_smallFieldComplement {X : Type*}
    {Nc : ℕ → ℕ} (cell : (j : ℕ) → X → ι → ZMod (Nc j))
    (h : (j : ℕ) → HistoryStep (ι → ZMod (Nc j))) {j m R : ℕ} [NeZero (Nc (j + 1))]
    (hR : 0 < R) (hm : m = R * Nc (j + 1)) (q : X → ι → ZMod m)
    (hq : cell (j + 1) = cubeIndex R (Nc (j + 1)) ∘ q) :
    cubeNbhd (8 * R) (q '' (cell j ⁻¹' postRegion cell h j)) ⊆
      cubeIndex R (Nc (j + 1)) ⁻¹' smallFieldComplement cell h (j + 1) := by
  have : NeZero m := ⟨by rw [hm]; exact mul_ne_zero hR.ne' (NeZero.ne _)⟩
  intro c hc
  have h8 : (8 * R + R - 1) / R = 8 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hc' := cubeIndex_image_cubeNbhd_subset hR hm (8 * R) _ ⟨c, hc, rfl⟩
  rw [h8, ← Set.image_comp, ← hq] at hc'
  exact cubeNbhd_eight_incomingHull_subset_smallFieldComplement cell h (j + 1) hc'

/-- **The incoming margin at the physical cells**: when the cells of level `j + 1` (side
`M R_{j+1} L^{j+1}`) tile the torus, the `8 R_{j+1}`-layer neighbourhood, in the `M`-cubes of
side `M L^{j+1}`, of the sites of `Z_j^post` lies over `Ω_{j+1}ᶜ`
(`cubeNbhd_image_postRegion_subset_preimage_smallFieldComplement` at `physicalCell_eq_comp`). -/
theorem cubeNbhd_image_postRegion_physicalCell_subset_preimage_smallFieldComplement
    {n M L : ℕ} {R : ℕ → ℕ} [NeZero n]
    (h : (j : ℕ) → HistoryStep (ι → ZMod (cubeCount n (M * R j) L j))) {j : ℕ}
    (hdvd : M * R (j + 1) * L ^ (j + 1) ∣ n) :
    cubeNbhd (8 * R (j + 1)) (cubeIndex (M * L ^ (j + 1)) (cubeCount n M L (j + 1)) ''
        (physicalCell n M L R j ⁻¹' postRegion (physicalCell n M L R) h j)) ⊆
      cubeIndex (R (j + 1)) (cubeCount n (M * R (j + 1)) L (j + 1)) ⁻¹'
        smallFieldComplement (physicalCell n M L R) h (j + 1) := by
  have hpos := one_le_cubeCount hdvd
  have : NeZero (cubeCount n (M * R (j + 1)) L (j + 1)) := ⟨by omega⟩
  have hR : 0 < R (j + 1) := Nat.pos_of_ne_zero fun h0 ↦ by
    obtain ⟨q, hq⟩ := hdvd
    exact NeZero.ne n (by rw [hq, h0, mul_zero, zero_mul, zero_mul])
  have hM : M * L ^ (j + 1) ∣ n := (Dvd.intro (R (j + 1)) (by ring)).trans hdvd
  exact cubeNbhd_image_postRegion_subset_preimage_smallFieldComplement (physicalCell n M L R) h
    hR (cubeCount_eq_mul_cubeCount_mul hdvd) _ (physicalCell_eq_comp hM)

/-- **The printed margin of [CA] I:53823ff is false**: "`Ω_tᶜ ⊃ (Z_{t-1})^{+5 L a_t}`" for the
levels `h < t ≤ k`. [CA] derives it from `Z_t ⊃ (Z′_{t-1})^{∼10} ⊃ (Z_{t-1})^{+10 a_t}` and
`Ω_t ⊂ ((Z′_{t-1})^{∼5})ᶜ`, which give `5 a_t`; (4.15.a) gives eight cells
(`cubeNbhd_eight_incomingHull_subset_smallFieldComplement`), not `5 L`. Counterexample in `d = 4`
on the physical cells of side `a_t = M R L^t`, `L = 2`, `M = L^{m′} = 2` (`m′ = 1`) and the
constant cell parameter `R = L = 2` ((R1)–(R3) of [CA] I:53633ff), `t = 2`: the history with
`P′ = {0}` at level `1` and nothing else created, tested or acted upon is admissible; `Z_1^post`
is the block `□̃⁶` of the cell `0`, its hull `Ŷ_2` lies in `□̃³` and `Ω_2ᶜ = Ŷ̃⁸ ⊆ □̃¹¹`. The site
`(55, 0, 0, 0)` of `Z_1^post` is at sup displacement `137 < 5 L a_2 = 160` from
`(192, 0, 0, 0)`, whose cell `(12, 0, 0, 0)` of level `2` is in `Ω_2`. -/
theorem not_forall_mem_preimage_smallFieldComplement_physicalCell :
    ¬ ∀ (hist : (j : ℕ) → HistoryStep (Fin 4 → ZMod (cubeCount 640 (2 * 2) 2 j)))
      (Nwait : ℕ → ℕ), IsAdmissibleHistory (physicalCell 640 2 2 fun _ ↦ 2) hist Nwait 2 →
      ∀ y ∈ physicalCell 640 2 2 (fun _ ↦ 2) 1 ⁻¹'
        postRegion (physicalCell 640 2 2 fun _ ↦ 2) hist 1,
      ∀ s : Fin 4 → ℤ, (∀ μ, |s μ| < 5 * 2 * (2 * 2 * 2 ^ 2)) →
        (y + fun μ ↦ (s μ : ZMod 640)) ∈ physicalCell 640 2 2 (fun _ ↦ 2) 2 ⁻¹'
          smallFieldComplement (physicalCell 640 2 2 fun _ ↦ 2) hist 2 := by
  intro H
  have : NeZero (cubeCount 640 (2 * 2) 2 1) := ⟨by decide⟩
  have : NeZero (cubeCount 640 (2 * 2) 2 2) := ⟨by decide⟩
  let hist : (j : ℕ) → HistoryStep (Fin 4 → ZMod (cubeCount 640 (2 * 2) 2 j)) := fun j ↦
    ⟨if j = 1 then {0} else ∅, ∅, ∅, fun _ ↦ ∅, 0, ∅, fun _ ↦ ∅⟩
  have hadm : IsAdmissibleHistory (physicalCell 640 2 2 (fun _ ↦ 2)) hist (fun _ ↦ 0) 2 :=
    isAdmissibleHistory_of_quiet _ _ _ _ fun _ ↦ ⟨rfl, rfl, rfl⟩
  have hZ1 : postRegion (physicalCell 640 2 2 (fun _ ↦ 2)) hist 1 = cubeNbhd 6 {0} := by
    rw [postRegion_eq_of_acted_eq_empty _ hist le_rfl rfl]
    have hY : incomingHull (physicalCell (ι := Fin 4) 640 2 2 (fun _ ↦ 2)) hist 1 = ∅ := by
      simp [incomingHull]
    have hc : (hist 1).complementOf ∅ = cubeNbhd 4 {0} := by
      simp [HistoryStep.complementOf, hist]
    change boxing 100 (stageRegion ((hist 1).complementOf
      (incomingHull (physicalCell 640 2 2 (fun _ ↦ 2)) hist 1)) ∅) = _
    rw [hY, hc, stageRegion, cubeNbhd_empty, Set.union_empty, cubeNbhd_cubeNbhd]
    exact boxing_eq_self_of_regionBox_subset (regionBox_cubeNbhd_singleton_subset 6 0)
  have hY2 : incomingHull (physicalCell (ι := Fin 4) 640 2 2 (fun _ ↦ 2)) hist 2 ⊆
      cubeNbhd 3 {0} := by
    rintro _ ⟨x, hx, rfl⟩
    have e : physicalCell (ι := Fin 4) 640 2 2 (fun _ ↦ 2) 2 x =
        cubeIndex 2 (cubeCount 640 (2 * 2) 2 2) (physicalCell 640 2 2 (fun _ ↦ 2) 1 x) :=
      physicalCell_succ_apply (j := 1) (ℓ := 2) (by decide) rfl x
    have hm : cubeCount 640 (2 * 2) 2 1 = 2 * cubeCount 640 (2 * 2) 2 2 := by decide
    have h3 := cubeIndex_image_cubeNbhd_subset (by norm_num) hm 6 {0}
      ⟨physicalCell 640 2 2 (fun _ ↦ 2) 1 x, hZ1 ▸ hx, rfl⟩
    have h0 : cubeIndex (ι := Fin 4) (n := cubeCount 640 (2 * 2) 2 1) 2
        (cubeCount 640 (2 * 2) 2 2) 0 = 0 :=
      funext fun _ ↦ by simp [cubeIndex]
    rwa [Set.image_singleton, h0, ← e] at h3
  have hΩ : smallFieldComplement (physicalCell 640 2 2 (fun _ ↦ 2)) hist 2 ⊆
      cubeNbhd 11 {0} := by
    intro c hc
    simp only [smallFieldComplement, HistoryStep.complementOf, Set.mem_union] at hc
    rcases hc with (hc | hc) | hc
    · simp [hist] at hc
    · simp [hist] at hc
    · rw [show (11 : ℕ) = 8 + 3 from rfl, ← cubeNbhd_cubeNbhd]
      exact cubeNbhd_mono 8 hY2 hc
  have hy : (Pi.single 0 55 : Fin 4 → ZMod 640) ∈
      physicalCell 640 2 2 (fun _ ↦ 2) 1 ⁻¹'
        postRegion (physicalCell 640 2 2 (fun _ ↦ 2)) hist 1 := by
    rw [Set.mem_preimage, hZ1]
    refine ⟨Pi.single 0 (-6), fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp
    · exact funext fun i ↦ by fin_cases i <;> decide
  have hs : ∀ μ, |(Pi.single 0 137 : Fin 4 → ℤ) μ| < 5 * 2 * (2 * 2 * 2 ^ 2) := by
    intro μ
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  obtain ⟨t, ht, hxt⟩ := hΩ (H hist (fun _ ↦ 0) hadm _ hy _ hs)
  have h0 := congrFun (Set.mem_singleton_iff.1 hxt) 0
  have hcell : physicalCell (ι := Fin 4) 640 2 2 (fun _ ↦ 2) 2
      (Pi.single 0 55 + fun μ ↦ (((Pi.single 0 137 : Fin 4 → ℤ) μ : ℤ) : ZMod 640)) 0 =
        12 := by
    decide
  rw [Pi.add_apply, hcell] at h0
  have h12 : (((12 + t 0 : ℤ)) : ZMod (cubeCount 640 (2 * 2) 2 2)) = 0 := by
    push_cast
    exact h0
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h12
  have h40 : ((cubeCount 640 (2 * 2) 2 2 : ℕ) : ℤ) = 40 := by decide
  rw [h40] at hq
  have := abs_le.1 (ht 0)
  omega

end LatticeGauge.LargeField
