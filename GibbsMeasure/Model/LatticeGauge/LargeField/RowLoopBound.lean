/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClass
public import GibbsMeasure.Model.LatticeGauge.AveragePlaquetteSpecialUnitary

/-!
# The loops of a row of the block average, from the plaquettes of its two blocks

The double-contour average (0.4) of CMP 109 on a coarse link `c` reads the fine field only in the
two blocks of the end points of `c`. Its loops are bounded by the plaquettes of those two blocks
alone, on every torus: in the integer chart at the centre of the block of `c₋` a loop is a closed
path of `ℤ^ι` whose vertices stay in the integer box of the two blocks, and the box loop estimate
applies to the pull-back of the field.

* `pathEnd_take_blockLoopWord_mem_integerBox`: the vertices of a loop in the integer box;
* `norm_plaquetteHolonomy_pullback_sub_one_le_of_twoBlocks`: the plaquettes of the box are
  plaquettes of the two blocks;
* `norm_pathHolonomy_blockLoopWord_sub_one_le_of_twoBlocks`: every loop of the row is within
  `(2 (d + 1) L)² δ` of `1` if the plaquettes of the two blocks are within `δ`;
* `trace_torusSpecialUnitaryBlockGenerator_eq_zero_of_twoBlocks`: then the generator of the
  special unitary average is traceless for `n (2 (d + 1) L)² δ < 2`.

The ball versions `norm_pathHolonomy_blockLoopWord_sub_one_le_of_near` and
`trace_torusSpecialUnitaryBlockGenerator_eq_zero_of_near` read the plaquettes within
`2 (d + 1) L + 1` of the centre and need a torus of side `≥ 2 (2 (d + 1) L + 1)`.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The vertices of a loop of the double-contour average in the integer chart**: from `0`,
every prefix of the loop (an axial contour `Γ` of an offset of the block, `L` steps along `μ`,
`Γ'` reversed, `L` steps back) ends in the integer box of the two blocks along `μ`,
`∏_σ [-⌊L/2⌋, L - ⌊L/2⌋ - 1 + L [σ = μ]]`. -/
theorem pathEnd_take_blockLoopWord_mem_integerBox {L : ℕ} (μ : ι)
    {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (ht : t ∈ loopIndex L) :
    ∀ k ≤ (blockLoopWord L μ t.2.1 t.2.2).length,
      pathEnd (Pi.single · 1) (0 : ι → ℤ) ((blockLoopWord L μ t.2.1 t.2.2).take k) ∈
        integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
          (fun σ ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single μ (L : ℤ) : ι → ℤ) σ) := by
  obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  have hb := mem_blockOffsets.1 hn
  have hLs : L • (Pi.single μ 1 : ι → ℤ) = Pi.single μ (L : ℤ) := by
    funext σ
    by_cases hσ : σ = μ
    · subst hσ
      simp
    · simp [hσ]
  -- a site `s + v`, `0 ≤ s ≤ L e_μ` and `v` between `-⌊L/2⌋` and `L - ⌊L/2⌋ - 1`
  have hbox (s v : ι → ℤ) (hs : ∀ σ, 0 ≤ s σ ∧ s σ ≤ (Pi.single μ (L : ℤ) : ι → ℤ) σ)
      (hv : ∀ σ, -((L / 2 : ℕ) : ℤ) ≤ v σ ∧ v σ < (L : ℤ) - (L / 2 : ℕ)) :
      s + v ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun σ ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single μ (L : ℤ) : ι → ℤ) σ) := by
    intro σ
    have h1 := hs σ
    have h2 := hv σ
    simp only [Pi.add_apply]
    constructor <;> omega
  have hsμ (m : ℕ) (hm : m ≤ L) :
      ∀ σ, 0 ≤ (Pi.single μ (m : ℤ) : ι → ℤ) σ ∧
        (Pi.single μ (m : ℤ) : ι → ℤ) σ ≤ (Pi.single μ (L : ℤ) : ι → ℤ) σ := by
    intro σ
    by_cases hσ : σ = μ
    · subst hσ
      simp only [Pi.single_eq_same]
      omega
    · simp [hσ]
  -- the prefixes of an axial contour of the offset `t.1` from such a base point `s`
  have hcontour (s : ι → ℤ) (hs : ∀ σ, 0 ≤ s σ ∧ s σ ≤ (Pi.single μ (L : ℤ) : ι → ℤ) σ)
      {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily t.1) :
      ∀ k ≤ Γ.length, pathEnd (Pi.single · 1) s (Γ.take k) ∈
        integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
          (fun σ ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single μ (L : ℤ) : ι → ℤ) σ) := by
    intro k _
    obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hΓ
    obtain ⟨d, hd, hend⟩ := exists_pathEnd_take_axialWord s ho t.1 k
    rw [hend]
    refine hbox s _ hs fun σ ↦ ?_
    have h1 := hb σ
    have h2 := hd σ
    have h3 : -((L / 2 : ℕ) : ℤ) ≤ min 0 (t.1 σ) := le_min (by omega) h1.1
    have h4 : max 0 (t.1 σ) < (L : ℤ) - (L / 2 : ℕ) := max_lt (by omega) h1.2
    simp only [Int.cast_id]
    constructor <;> omega
  have hR : pathEnd (Pi.single · 1) (0 : ι → ℤ) (List.replicate L (μ, true)) =
      Pi.single μ (L : ℤ) := by
    rw [pathEnd_replicate, zero_add, hLs]
  have hend : pathEnd (Pi.single · 1) (0 : ι → ℤ) (t.2.1 ++ List.replicate L (μ, true)) =
      pathEnd (Pi.single · 1) (Pi.single μ (L : ℤ)) t.2.2 := by
    rw [pathEnd_append, pathEnd_of_mem_contourFamily hΓ, pathEnd_replicate,
      pathEnd_of_mem_contourFamily hΓ', hLs]
    abel
  unfold blockLoopWord
  refine pathEnd_take_append_mem _ (pathEnd_take_append_mem _ (pathEnd_take_append_mem _
    (hcontour 0 (fun σ ↦ by simpa using hsμ 0 (Nat.zero_le _) σ) hΓ) ?_) ?_) ?_
  · -- the straight segment from the end of the first contour
    intro k _
    rw [pathEnd_of_mem_contourFamily hΓ, sum_zsmul_single_one, List.take_replicate,
      pathEnd_replicate, zero_add]
    have hm : min k L • (Pi.single μ 1 : ι → ℤ) = Pi.single μ ((min k L : ℕ) : ℤ) := by
      funext σ
      by_cases hσ : σ = μ
      · subst hσ
        simp
      · simp [hσ]
    rw [hm]
    intro σ
    have h1 := hb σ
    have h2 := hsμ _ (min_le_right k L) σ
    simp only [Pi.add_apply, Int.cast_id]
    constructor <;> omega
  · -- the reversed second contour, back to `L e_μ`
    intro k hk
    rw [hend]
    simp only [FreeGroup.invRev_length] at hk
    rw [pathEnd_take_invRev _ _ _ hk]
    exact hcontour _ (hsμ L le_rfl) hΓ' _ (Nat.sub_le _ _)
  · -- the straight segment back to `0`
    intro k hk
    simp only [FreeGroup.invRev_length, List.length_replicate] at hk
    have key := pathEnd_take_invRev (Pi.single · 1) (0 : ι → ℤ) (List.replicate L (μ, true))
      (j := k) (by simpa using hk)
    rw [hR, List.length_replicate, List.take_replicate, pathEnd_replicate, zero_add] at key
    rw [pathEnd_append, hend, pathEnd_invRev, key]
    have hm : min (L - k) L • (Pi.single μ 1 : ι → ℤ) =
        Pi.single μ ((min (L - k) L : ℕ) : ℤ) := by
      funext σ
      by_cases hσ : σ = μ
      · subst hσ
        simp
      · simp [hσ]
    rw [hm]
    intro σ
    have h1 := hb σ
    have h2 := hsμ _ (min_le_right (L - k) L) σ
    beta_reduce
    constructor <;> omega

/-- **The plaquettes of the two-block box in the integer chart**: if every plaquette of `V` with
all four corners in the blocks of `c₋` and `c₊` is within `δ` of `1`, so is every plaquette of the
pull-back of `V` to `ℤ^ι` from the centre of the block of `c₋` with its corners in the integer box
of the two blocks. -/
theorem norm_plaquetteHolonomy_pullback_sub_one_le_of_twoBlocks {A : Type*} [CStarAlgebra A]
    {L M : ℕ} [NeZero L] [NeZero M] (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (c : LatticeLink (ι → ZMod M) ι) {δ : ℝ}
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
        torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ)
    (q : LatticePlaquette (ι → ℤ) ι)
    (hq : q.site ∈ integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
      (fun σ ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) σ))
    (hq' : q.site + Pi.single q.dir1 1 + Pi.single q.dir2 1 ∈
      integerBox (fun _ ↦ -((L / 2 : ℕ) : ℤ))
        (fun σ ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) σ)) :
    ‖((plaquetteHolonomy (Pi.single · 1)
      (fun l : LatticeLink (ι → ℤ) ι ↦
        V ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) l.site, l.dir⟩) q :
          unitary A) : A) - 1‖ ≤ δ := by
  have hφ : ∀ μ, ZMod.torusCast (L * M) (Pi.single μ 1 : ι → ℤ) = Pi.single μ 1 :=
    fun μ ↦ ZMod.torusCast_single _ μ
  have hhol : plaquetteHolonomy (Pi.single · 1) (fun l : LatticeLink (ι → ℤ) ι ↦
      V ⟨torusBlockCenter L M c.site + ZMod.torusCast (L * M) l.site, l.dir⟩) q =
      plaquetteHolonomy (Pi.single · 1) V ⟨torusBlockCenter L M c.site +
        ZMod.torusCast (L * M) q.site, q.dir1, q.dir2, q.dir1_lt_dir2⟩ := by
    rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
    exact (pathHolonomy_add_map (ZMod.torusCast (L * M)) hφ (torusBlockCenter L M c.site) V
      q.site (plaquetteWord q)).symm
  rw [hhol]
  refine hp _ fun x hx ↦ ?_
  have hle (σ κ : ι) : 0 ≤ (Pi.single κ 1 : ι → ℤ) σ := by
    by_cases h : σ = κ <;> simp [h]
  -- the four corners of `q` lie in the box
  have hw : ∀ w ∈ ({q.site, q.site + Pi.single q.dir1 1, q.site + Pi.single q.dir2 1,
      q.site + Pi.single q.dir1 1 + Pi.single q.dir2 1} : Set (ι → ℤ)),
      ∀ σ, -((L / 2 : ℕ) : ℤ) ≤ w σ ∧
        w σ ≤ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) σ := by
    intro w hw σ
    have h1 := hq σ
    have h2 := hq' σ
    have e1 := hle σ q.dir1
    have e2 := hle σ q.dir2
    simp only [Pi.add_apply] at h1 h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> (try simp only [Pi.add_apply]) <;>
      constructor <;> linarith
  -- a point of the box lies in one of the two blocks
  have key (w : ι → ℤ) (hw' : ∀ σ, -((L / 2 : ℕ) : ℤ) ≤ w σ ∧
      w σ ≤ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) σ) :
      torusBlockIndex L M (torusBlockCenter L M c.site + ZMod.torusCast (L * M) w) = c.site ∨
        torusBlockIndex L M (torusBlockCenter L M c.site + ZMod.torusCast (L * M) w) =
          c.site + Pi.single c.dir 1 := by
    refine torusBlockIndex_torusBlockCenter_add_mem_pair c.site c.dir (fun ν hν ↦ ?_) ?_
    · have h := hw' ν
      simp only [Pi.single_eq_of_ne hν, add_zero] at h
      constructor <;> omega
    · have h := hw' c.dir
      simp only [Pi.single_eq_same] at h
      constructor <;> omega
  obtain ⟨l, hl, hxl⟩ := hx
  have hx' : x = l.site ∨ x = l.site + Pi.single l.dir 1 := hxl
  have hends := endpoints_mem_corners hl
  have hx'' : x ∈ ({torusBlockCenter L M c.site + ZMod.torusCast (L * M) q.site,
      torusBlockCenter L M c.site + ZMod.torusCast (L * M) q.site + Pi.single q.dir1 1,
      torusBlockCenter L M c.site + ZMod.torusCast (L * M) q.site + Pi.single q.dir2 1,
      torusBlockCenter L M c.site + ZMod.torusCast (L * M) q.site + Pi.single q.dir1 1 +
        Pi.single q.dir2 1} : Set (ι → ZMod (L * M))) := by
    rcases hx' with rfl | rfl
    exacts [hends.1, hends.2]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx''
  rcases hx'' with rfl | rfl | rfl | rfl
  · exact key _ (hw _ (by simp))
  · have h := key _ (hw (q.site + Pi.single q.dir1 1) (by simp))
    rwa [map_add, hφ, ← add_assoc] at h
  · have h := key _ (hw (q.site + Pi.single q.dir2 1) (by simp))
    rwa [map_add, hφ, ← add_assoc] at h
  · have h := key _ (hw (q.site + Pi.single q.dir1 1 + Pi.single q.dir2 1) (by simp))
    rwa [map_add, map_add, hφ, hφ, ← add_assoc, ← add_assoc] at h

/-- **A loop of the row of `c` from the plaquettes of the two blocks of `c`**, on every torus
(the double-contour average (0.4) of CMP 109): if every plaquette of `V` with all four corners in
the blocks of `c₋` and `c₊` is within `δ ≥ 0` of `1`, every loop of the average on `c` is within
`(2 (d + 1) L)² δ` of `1`. In the integer chart at the centre of the block of `c₋` the loop is a
closed path of `ℤ^ι` in the box of the two blocks (`pathEnd_take_blockLoopWord_mem_integerBox`),
and the box loop estimate `norm_pathHolonomy_sub_one_le_of_mem_integerBox` applies to the
pull-back of `V`. -/
theorem norm_pathHolonomy_blockLoopWord_sub_one_le_of_twoBlocks {A : Type*} [CStarAlgebra A]
    {L M : ℕ} [NeZero L] [NeZero M] (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (c : LatticeLink (ι → ZMod M) ι) {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
        torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ)
    {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (ht : t ∈ loopIndex L) :
    ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ := by
  obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  have hφ : ∀ μ, ZMod.torusCast (L * M) (Pi.single μ 1 : ι → ℤ) = Pi.single μ 1 :=
    fun μ ↦ ZMod.torusCast_single _ μ
  have hpull := pathHolonomy_add_map (ZMod.torusCast (L * M)) hφ (torusBlockCenter L M c.site) V
    (0 : ι → ℤ) (blockLoopWord L c.dir t.2.1 t.2.2)
  rw [map_zero, add_zero] at hpull
  rw [hpull]
  have hlen : ((blockLoopWord L c.dir t.2.1 t.2.2).length : ℝ) ≤
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
    have h1 := length_le_of_mem_contourFamily hn hΓ
    have h2 := length_le_of_mem_contourFamily hn hΓ'
    have : (blockLoopWord L c.dir t.2.1 t.2.2).length ≤ 2 * (Fintype.card ι + 1) * L := by
      simp only [length_blockLoopWord]
      nlinarith
    exact_mod_cast this
  have hab : (fun _ ↦ -((L / 2 : ℕ) : ℤ) : ι → ℤ) ≤
      fun σ ↦ (L : ℤ) - (L / 2 : ℕ) - 1 + (Pi.single c.dir (L : ℤ) : ι → ℤ) σ := by
    intro σ
    have hL := NeZero.pos L
    have h0 : 0 ≤ (Pi.single c.dir (L : ℤ) : ι → ℤ) σ := by
      by_cases h : σ = c.dir
      · subst h
        simp
      · simp [h]
    beta_reduce
    omega
  refine (norm_pathHolonomy_sub_one_le_of_mem_integerBox hab hδ
    (fun q hq hq' ↦ norm_plaquetteHolonomy_pullback_sub_one_le_of_twoBlocks V c hp q hq hq')
    (pathEnd_take_blockLoopWord_mem_integerBox c.dir ht)
    (pathEnd_blockLoopWord hΓ hΓ' 0)).trans ?_
  gcongr

open scoped Matrix.Norms.L2Operator in
/-- **The generator of the special unitary average on `c` is traceless** if the plaquettes with
all four corners in the blocks of `c₋` and `c₊` are within `δ` of `1` and `n (2 (d + 1) L)² δ < 2`,
on every torus: the loops of the row are special unitary and within `(2 (d + 1) L)² δ < 2 / n` of
`1` (`norm_pathHolonomy_blockLoopWord_sub_one_le_of_twoBlocks`), so their arguments are
traceless (`Matrix.trace_argSelfAdjoint_eq_zero_of_norm_sub_one_lt`). -/
theorem trace_torusSpecialUnitaryBlockGenerator_eq_zero_of_twoBlocks {n : Type*} [Fintype n]
    [DecidableEq n] {L M : ℕ} [NeZero L] [NeZero M]
    (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
    (c : LatticeLink (ι → ZMod M) ι) {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
        torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField U) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2) :
    ((torusSpecialUnitaryBlockGenerator L M U c : selfAdjoint (Matrix n n ℂ)) :
      Matrix n n ℂ).trace = 0 := by
  rcases isEmpty_or_nonempty n with hn0 | hn0
  · simp [Matrix.trace]
  have hc : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hr : ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ < 2 / Fintype.card n := by
    rw [lt_div_iff₀ hc, mul_comm]
    exact hn
  rw [coe_torusSpecialUnitaryBlockGenerator, blockAverageGenerator_eq_sum, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [Matrix.trace_smul, Matrix.trace_argSelfAdjoint_eq_zero_of_norm_sub_one_lt ?_ ?_, smul_zero]
  · rw [pathHolonomy_toUnitaryField]
    exact (pathHolonomy _ U _ _).2
  · exact (norm_pathHolonomy_blockLoopWord_sub_one_le_of_twoBlocks _ c hδ hp ht).trans_lt hr

end LatticeGauge


/-! ### Axiom guards -/

/-- info:
'LatticeGauge.pathEnd_take_blockLoopWord_mem_integerBox'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.pathEnd_take_blockLoopWord_mem_integerBox

/-- info:
'LatticeGauge.norm_plaquetteHolonomy_pullback_sub_one_le_of_twoBlocks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_plaquetteHolonomy_pullback_sub_one_le_of_twoBlocks

/-- info:
'LatticeGauge.norm_pathHolonomy_blockLoopWord_sub_one_le_of_twoBlocks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_pathHolonomy_blockLoopWord_sub_one_le_of_twoBlocks

/-- info:
'LatticeGauge.trace_torusSpecialUnitaryBlockGenerator_eq_zero_of_twoBlocks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.trace_torusSpecialUnitaryBlockGenerator_eq_zero_of_twoBlocks
