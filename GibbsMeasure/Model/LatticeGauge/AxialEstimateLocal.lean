/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AxialEstimateBarycentric
public import GibbsMeasure.Model.LatticeGauge.LargeField.InterfaceExtension
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone

/-!
# The axial-gauge estimate is local

T. Bałaban, CMP 99 (1985), 75, the remark after the proof of Lemma 1 (p. 80): "the result is
local in the sense that the bound (1.25) for a bond `b` depends on bounds (1.7), (1.24) on
`B(c₋) ∪ B(c₊)`, if `b` belongs to this set". This file proves Lemma 1 for `SU(n)` fields with the
plaquette bounds only on the plaquettes of the torus all of whose corners lie in the two blocks
`B(c₋)`, `B(c₊)` of the coarse link `c` of the bond, and the closeness of the averages only on
`c` (leaf L1′ of CHART-X: the domain form of CMP 99a (1.65) for nested `Ω_j`).

* `IsPlaquetteBoundOver S δ W`: the plaquettes of `W` whose corners all lie in blocks of the set
  `S` of coarse sites are within `δ` of `1` (Bałaban's (1.7) on `B(S)`).
* `norm_sub_le_of_torusSpecialUnitaryRelativeAxial_of_blocks`: **the single-contour Lemma 1,
  locally**. For `W` in the single-contour axial gauge relative to `W₀` (an equation, CMP 99a
  (1.19)), with the plaquettes of both over `{c₋, c₊}` within `δ` and the averages on `c` within
  `a`, the link `⟨x, μ⟩` of `c` satisfies
  `‖W ⟨x, μ⟩ - W₀ ⟨x, μ⟩‖ ≤ a + π (2 (d + 1) L)² δ + 2 (2 d L + L + 1)² δ`.
* `norm_sub_le_of_torusSpecialUnitaryBarycentricAxial_of_blocks`: **the barycentric Lemma 1,
  locally** (the averaged axial gauge of CMP 109 (0.11) relative to `W₀`, the gauge of
  `LargeField.IsDomainRelativeAxial`): with `1` an exponential barycenter within `r ≤ 1/4` of the
  relative contour variables at the two end points of the link only, the same bound plus
  `16 (2 d L)² δ` (the relative axial frame moves each end point by at most `8 (2 d L)² δ`).

**Proof.** The estimates of `AxialEstimateBackground` are replaced by their box forms of
`LargeField/InterfaceExtension` (`norm_sub_one_le_of_torusAxial_of_blockBox`,
`norm_sub_pathHolonomy_replicate_le_of_torusAxial_of_box`,
`norm_torusSpecialUnitaryBlockAverageMap_sub_pathHolonomy_le_of_box`), which read the plaquettes
of the lift to `ℤ^ι` of the pair of blocks; a lifted plaquette of the box of the pair has its
corners over `{c₋, c₊}` (`isPlaquetteBoundOver_box`). The contour variables of one family differ
by a loop over one block, of length at most `2 d L`
(`norm_pathHolonomy_sub_le_of_contourFamily_of_box`). The constants are those of the box
estimates; the order `δ` is that of Lemma 1.
-/

@[expose] public section

open Real Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### Plaquette bounds over a set of blocks -/

section Over

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L M : ℕ} [NeZero L]
  [NeZero M]

variable (L M) in
/-- **The plaquettes over a set of blocks are within `δ` of `1`** (CMP 99a (1.7) on `B(S)`): every
plaquette of the torus `(ℤ/LM)^ι` whose four corners lie in blocks of `S`. -/
def IsPlaquetteBoundOver (S : Set (ι → ZMod M)) (δ : ℝ)
    (U : LatticeLink (ι → ZMod (L * M)) ι → unitary A) : Prop :=
  ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
    (∀ q ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set (ι → ZMod (L * M))),
      torusBlockIndex L M q ∈ S) →
    ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ

omit [Fintype ι] [NeZero L] [NeZero M] in
theorem isPlaquetteBoundOver_of_forall {S : Set (ι → ZMod M)} {δ : ℝ}
    {U : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    (h : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ) :
    IsPlaquetteBoundOver L M S δ U :=
  fun p _ ↦ h p

omit [Fintype ι] [NeZero L] [NeZero M] in
theorem blockBoxHigh_mono (z : ι → ZMod M) (μ : ι) {j j' : ℕ} (h : j ≤ j') :
    blockBoxHigh L z μ j ≤ blockBoxHigh L z μ j' := fun ν ↦ by
  by_cases hν : ν = μ
  · subst hν
    simp only [blockBoxHigh, Pi.single_eq_same]
    omega
  · simp [blockBoxHigh, Pi.single_eq_of_ne hν]

omit [Fintype ι] in
/-- **The lifted plaquettes of the box of a pair of blocks lie over the pair.** -/
theorem isPlaquetteBoundOver_box {S : Set (ι → ZMod M)} {δ : ℝ}
    {U : LatticeLink (ι → ZMod (L * M)) ι → unitary A} (h : IsPlaquetteBoundOver L M S δ U)
    {z : ι → ZMod M} {μ : ι} (hz : z ∈ S) (hz' : z + Pi.single μ 1 ∈ S) {j : ℕ} (hj : j ≤ L) :
    ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow L z) (blockBoxHigh L z μ j) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow L z) (blockBoxHigh L z μ j) →
        ‖((plaquetteHolonomy (Pi.single · 1) U
          ⟨ZMod.torusCast (L * M) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : unitary A) : A) -
            1‖ ≤ δ := by
  intro p hs hf
  refine h _ fun q hq ↦ ?_
  obtain ⟨q', hq', rfl⟩ := exists_eq_torusCast_of_mem_corners hq
  have hb := mem_integerBox_of_mem_corners hs hf hq'
  have hb' : q' ∈ integerBox (blockBoxLow L z) (blockBoxHigh L z μ L) :=
    fun ν ↦ ⟨(hb ν).1, (hb ν).2.trans (blockBoxHigh_mono z μ hj ν)⟩
  rcases torusBlockIndex_torusCast_mem_pair hb' with h₁ | h₁
  · rw [h₁]
    exact hz
  · rw [h₁]
    exact hz'

omit [Fintype ι] in
/-- **The lifted plaquettes of the box of a block lie over the block.** -/
theorem isPlaquetteBoundOver_blockBox {S : Set (ι → ZMod M)} {δ : ℝ}
    {U : LatticeLink (ι → ZMod (L * M)) ι → unitary A} (h : IsPlaquetteBoundOver L M S δ U)
    {z : ι → ZMod M} (hz : z ∈ S) (μ : ι) :
    ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (blockBoxLow L z) (blockBoxHigh L z μ 0) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
        integerBox (blockBoxLow L z) (blockBoxHigh L z μ 0) →
        ‖((plaquetteHolonomy (Pi.single · 1) U
          ⟨ZMod.torusCast (L * M) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : unitary A) : A) -
            1‖ ≤ δ := by
  intro p hs hf
  refine h _ fun q hq ↦ ?_
  obtain ⟨q', hq', rfl⟩ := exists_eq_torusCast_of_mem_corners hq
  rw [torusBlockIndex_torusCast_eq (mem_integerBox_of_mem_corners hs hf hq')]
  exact hz

/-- **The contour variables of one family differ by a loop over one block**: if the plaquettes over
the block of `x` are within `δ` of `1`, any two transports along the contours `G(y, x)` from the
centre `y` are within `(2 d L)² δ` of each other. -/
theorem norm_pathHolonomy_sub_le_of_contourFamily_of_box {S : Set (ι → ZMod M)} {δ : ℝ}
    {U : LatticeLink (ι → ZMod (L * M)) ι → unitary A} (h : IsPlaquetteBoundOver L M S δ U)
    (hδ : 0 ≤ δ) (x : ι → ZMod (L * M)) (μ : ι) (hx : torusBlockIndex L M x ∈ S)
    {Γ₁ Γ₂ : List (ι × Bool)} (h₁ : Γ₁ ∈ contourFamily (torusBlockOffset L M x))
    (h₂ : Γ₂ ∈ contourFamily (torusBlockOffset L M x)) :
    ‖((pathHolonomy (Pi.single · 1) U (torusBlockCenter L M (torusBlockIndex L M x)) Γ₁ :
        unitary A) : A) -
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L M (torusBlockIndex L M x)) Γ₂‖ ≤
        ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ := by
  obtain ⟨o₁, ho₁, ho₁', rfl⟩ := mem_contourFamily.1 h₁
  obtain ⟨o₂, ho₂, ho₂', rfl⟩ := mem_contourFamily.1 h₂
  set z := torusBlockIndex L M x with hz
  set m := torusBlockOffset L M x with hm
  set y := torusBlockCenter L M z with hy
  have hb := torusBlockOffset_mem_box (L := L) (N := M) x
  -- the vertices of the lifted contours lie over the block
  have hbox (o : List ι) (ho : o.Nodup) : ∀ k ≤ (axialWord o m).length,
      pathEnd (Pi.single · 1) (blockCentreLift L z) ((axialWord o m).take k) ∈
        integerBox (blockBoxLow L z) (blockBoxHigh L z μ 0) := fun k _ ↦ by
    have h := pathEnd_take_axialWord_mem_blockBox (L := L) (z := z) (μ := μ) (j := 0) ho 0
      (m := m) (fun ν ↦ by simpa using hb ν) (fun ν ↦ by
        simp only [Pi.zero_apply, Nat.cast_zero, Pi.single_zero, add_zero]
        have := hb ν
        omega) k
    rwa [add_zero] at h
  have hu₁ := pathEnd_axialWord_int ho₁ ho₁' (blockCentreLift L z) m
  have hu₂ := pathEnd_axialWord_int ho₂ ho₂' (blockCentreLift L z) m
  set w := axialWord o₁ m ++ FreeGroup.invRev (axialWord o₂ m) with hw
  have hwB : ∀ k ≤ w.length, pathEnd (Pi.single · 1) (blockCentreLift L z) (w.take k) ∈
      integerBox (blockBoxLow L z) (blockBoxHigh L z μ 0) := by
    refine pathEnd_take_append_mem _ (hbox o₁ ho₁) fun k hk ↦ ?_
    rw [FreeGroup.invRev_length] at hk
    rw [hu₁, ← hu₂, pathEnd_take_invRev _ _ _ hk]
    exact hbox o₂ ho₂ _ (Nat.sub_le _ _)
  have hclosed : pathEnd (Pi.single · 1) (blockCentreLift L z) w = blockCentreLift L z := by
    rw [hw, pathEnd_append, hu₁, ← hu₂, pathEnd_invRev]
  have hloop := norm_pathHolonomy_torusCast_sub_one_le (blockBoxLow_le z μ 0) hδ
    (isPlaquetteBoundOver_blockBox h hx μ) hwB hclosed
  -- the loop is `U(Γ₁) U(Γ₂)⁻¹`
  have hend (o : List ι) (ho : o.Nodup) (ho' : ∀ ν, ν ∈ o) :
      pathEnd (Pi.single · 1) y (axialWord o m) = x := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
    exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset x
  have hhol : pathHolonomy (Pi.single · 1) U y w =
      pathHolonomy (Pi.single · 1) U y (axialWord o₁ m) *
        (pathHolonomy (Pi.single · 1) U y (axialWord o₂ m))⁻¹ := by
    rw [hw, pathHolonomy_append, hend o₁ ho₁ ho₁', ← hend o₂ ho₂ ho₂', pathHolonomy_invRev]
  rw [torusCast_blockCentreLift, ← hy, hhol] at hloop
  rw [CStarRing.norm_coe_unitary_sub]
  refine hloop.trans ?_
  have hl₁ : (axialWord o₁ m).length ≤ Fintype.card ι * L :=
    length_axialWord_le ho₁ fun ν ↦ natAbs_torusBlockOffset_le (L := L) (N := M) x ν
  have hl₂ : (axialWord o₂ m).length ≤ Fintype.card ι * L :=
    length_axialWord_le ho₂ fun ν ↦ natAbs_torusBlockOffset_le (L := L) (N := M) x ν
  have hlen : w.length ≤ 2 * (Fintype.card ι * L) := by
    rw [hw, List.length_append, FreeGroup.invRev_length]
    omega
  rw [← Nat.mul_assoc] at hlen
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast hlen) 2) hδ

end Over

/-! ### Lemma 1, locally -/

section Relative

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N] {o : List ι} {δ : ℝ}

/-- Conjugating by special unitaries does not move the distance of two special unitaries. -/
theorem norm_coe_specialUnitary_mul_mul_sub (u v a b : Matrix.specialUnitaryGroup n ℂ) :
    ‖((u * a * v : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - ((u * b * v :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ = ‖(a : Matrix n n ℂ) - b‖ :=
  CStarRing.norm_coe_unitary_mul_mul_sub (Matrix.specialUnitaryGroup.toUnitary u)
    (Matrix.specialUnitaryGroup.toUnitary v) (Matrix.specialUnitaryGroup.toUnitary a)
    (Matrix.specialUnitaryGroup.toUnitary b)

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- **The plaquette bounds over a set of blocks are gauge invariant.** -/
theorem IsPlaquetteBoundOver.gaugeTransform {S : Set (ι → ZMod N)}
    {V : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hV : IsPlaquetteBoundOver L N S δ (toUnitaryField V))
    (g : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ) :
    IsPlaquetteBoundOver L N S δ (toUnitaryField
      (LatticeGauge.gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V)) :=
  fun p hpS ↦ by
    rw [toUnitaryField_gaugeTransform, plaquetteHolonomy_gaugeTransform]
    have h := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one
      ((Matrix.specialUnitaryGroup.toUnitary ∘ g) p.site)⁻¹
      (plaquetteHolonomy (Pi.single · 1) (toUnitaryField V) p)
    rw [inv_inv] at h
    rw [h]
    exact hV p hpS

/-- **CMP 99a Lemma 1 for `SU(n)` fields, locally** (the remark after its proof, p. 80): for `W`
in the single-contour axial gauge relative to `W₀` along the axial words of an ordering `o` of all
directions, with the plaquettes of both fields over the two blocks `c₋ = z`, `c₊ = z + e μ` of the
coarse link `c = ⟨z, μ⟩` of `⟨x, μ⟩` within `δ` of `1`, `n (2 (d + 1) L)² δ < 2`, and the special
unitary averages on `c` within `a`, the link satisfies
`‖W ⟨x, μ⟩ - W₀ ⟨x, μ⟩‖ ≤ a + π (2 (d + 1) L)² δ + 2 (2 d L + L + 1)² δ`. -/
theorem norm_sub_le_of_torusSpecialUnitaryRelativeAxial_of_blocks (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {W₀ W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hW : ∀ x, pathHolonomy (Pi.single · 1) W (torusBlockCenter L N (torusBlockIndex L N x))
        (axialWord o (torusBlockOffset L N x)) =
      pathHolonomy (Pi.single · 1) W₀ (torusBlockCenter L N (torusBlockIndex L N x))
        (axialWord o (torusBlockOffset L N x)))
    (x : ι → ZMod (L * N)) (μ : ι)
    (hp₀ : IsPlaquetteBoundOver L N {torusBlockIndex L N x, torusBlockIndex L N x + Pi.single μ 1}
      δ (toUnitaryField W₀))
    (hp : IsPlaquetteBoundOver L N {torusBlockIndex L N x, torusBlockIndex L N x + Pi.single μ 1}
      δ (toUnitaryField W)) (hδ : 0 ≤ δ)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2)
    {a : ℝ} (hM : ‖((torusSpecialUnitaryBlockAverageMap L N W ⟨torusBlockIndex L N x, μ⟩ :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
        torusSpecialUnitaryBlockAverageMap L N W₀ ⟨torusBlockIndex L N x, μ⟩‖ ≤ a) :
    ‖((W ⟨x, μ⟩ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - W₀ ⟨x, μ⟩‖ ≤
      a + π * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) +
        2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2 * δ) := by
  set z := torusBlockIndex L N x with hz
  set S : Set (ι → ZMod N) := {z, z + Pi.single μ 1} with hS
  have hzS : z ∈ S := Set.mem_insert _ _
  have hz'S : z + Pi.single μ 1 ∈ S := Set.mem_insert_of_mem _ rfl
  set g : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ := fun x' ↦
    pathHolonomy (Pi.single · 1) W₀ (torusBlockCenter L N (torusBlockIndex L N x'))
      (axialWord o (torusBlockOffset L N x')) with hg
  set U₁ := LatticeGauge.gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g W
    with hU₁
  set V₁ := LatticeGauge.gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g W₀
    with hV₁
  -- both are in the block axial gauge
  have hax (V : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
      (hV : ∀ x', pathHolonomy (Pi.single · 1) V (torusBlockCenter L N (torusBlockIndex L N x'))
        (axialWord o (torusBlockOffset L N x')) = 1) :
      ∀ x', pathHolonomy (Pi.single · 1) (toUnitaryField V)
        (torusBlockCenter L N (torusBlockIndex L N x')) (axialWord o (torusBlockOffset L N x')) =
          1 := fun x' ↦ by
    rw [pathHolonomy_toUnitaryField, hV x', map_one]
  have hU₁a := hax U₁ (pathHolonomy_gaugeTransform_torusAxialFrame_eq_one ho ho' hW)
  have hV₁a := hax V₁ (pathHolonomy_gaugeTransform_torusAxialFrame_eq_one ho ho' fun _ ↦ rfl)
  have hpU := hp.gaugeTransform g
  rw [← hU₁] at hpU
  have hpV := hp₀.gaugeTransform g
  rw [← hV₁] at hpV
  -- the averages on `c` keep their distance
  have hM₁ : ‖((torusSpecialUnitaryBlockAverageMap L N U₁ ⟨z, μ⟩ :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
        torusSpecialUnitaryBlockAverageMap L N V₁ ⟨z, μ⟩‖ ≤ a := by
    rw [hU₁, hV₁, torusSpecialUnitaryBlockAverageMap_gaugeTransform,
      torusSpecialUnitaryBlockAverageMap_gaugeTransform, gaugeTransform_apply,
      gaugeTransform_apply, norm_coe_specialUnitary_mul_mul_sub]
    exact hM
  -- the link is the distance of the transformed links
  have hlink : ‖((W ⟨x, μ⟩ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - W₀ ⟨x, μ⟩‖ =
      ‖((toUnitaryField U₁ ⟨x, μ⟩ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
        toUnitaryField V₁ ⟨x, μ⟩‖ := by
    change _ = ‖((U₁ ⟨x, μ⟩ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - V₁ ⟨x, μ⟩‖
    rw [hU₁, hV₁, gaugeTransform_apply, gaugeTransform_apply,
      norm_coe_specialUnitary_mul_mul_sub]
  set K₁ : ℝ := ((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2 * δ with hK₁
  set K' : ℝ := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have ha : 0 ≤ a := (norm_nonneg _).trans hM
  rw [hlink]
  obtain ⟨h₀, h₁⟩ := torusBlockOffset_mem_box (L := L) (N := N) x μ
  rcases lt_or_eq_of_le (show torusBlockOffset L N x μ + 1 ≤ L - (L / 2 : ℕ) by omega) with
    hx | hx
  · have e₁ := norm_sub_one_le_of_torusAxial_of_blockBox ho ho' hU₁a hδ x μ
      (isPlaquetteBoundOver_blockBox hpU hzS μ) hx
    have e₂ := norm_sub_one_le_of_torusAxial_of_blockBox ho ho' hV₁a hδ x μ
      (isPlaquetteBoundOver_blockBox hpV hzS μ) hx
    have hK : ((2 * Fintype.card ι * L + 1 : ℕ) : ℝ) ^ 2 * δ ≤ K₁ := by
      rw [hK₁]
      gcongr
      omega
    calc _ ≤ ‖((toUnitaryField U₁ ⟨x, μ⟩ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ +
          ‖(1 : Matrix n n ℂ) - toUnitaryField V₁ ⟨x, μ⟩‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ K₁ + K₁ := by
          rw [norm_sub_rev (1 : Matrix n n ℂ)]
          exact add_le_add (e₁.trans hK) (e₂.trans hK)
      _ ≤ _ := by nlinarith [Real.pi_pos]
  · have f₁ := norm_sub_pathHolonomy_replicate_le_of_torusAxial_of_box ho ho' hU₁a hδ x μ
      (isPlaquetteBoundOver_box hpU hzS hz'S le_rfl) hx
    have f₂ := norm_sub_pathHolonomy_replicate_le_of_torusAxial_of_box ho ho' hV₁a hδ x μ
      (isPlaquetteBoundOver_box hpV hzS hz'S le_rfl) hx
    have g₁ := norm_torusSpecialUnitaryBlockAverageMap_sub_pathHolonomy_le_of_box U₁ z μ hδ
      (isPlaquetteBoundOver_box hpU hzS hz'S le_rfl) hn
    have g₂ := norm_torusSpecialUnitaryBlockAverageMap_sub_pathHolonomy_le_of_box V₁ z μ hδ
      (isPlaquetteBoundOver_box hpV hzS hz'S le_rfl) hn
    rw [pathHolonomy_toUnitaryField] at f₁ f₂
    set SU : Matrix n n ℂ := ((pathHolonomy (Pi.single · 1) U₁ (torusBlockCenter L N z)
      (List.replicate L (μ, true)) : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)
    set SV : Matrix n n ℂ := ((pathHolonomy (Pi.single · 1) V₁ (torusBlockCenter L N z)
      (List.replicate L (μ, true)) : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)
    set AU : Matrix n n ℂ := ((torusSpecialUnitaryBlockAverageMap L N U₁ ⟨z, μ⟩ :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)
    set AV : Matrix n n ℂ := ((torusSpecialUnitaryBlockAverageMap L N V₁ ⟨z, μ⟩ :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)
    set Ul : Matrix n n ℂ := ((toUnitaryField U₁ ⟨x, μ⟩ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)
    set Vl : Matrix n n ℂ := ((toUnitaryField V₁ ⟨x, μ⟩ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)
    have f₁' : ‖Ul - SU‖ ≤ K₁ := f₁
    have f₂' : ‖SV - Vl‖ ≤ K₁ := by rw [norm_sub_rev]; exact f₂
    have g₁' : ‖SU - AU‖ ≤ π / 2 * K' := by rw [norm_sub_rev]; exact g₁
    have g₂' : ‖AV - SV‖ ≤ π / 2 * K' := g₂
    have t : Ul - Vl = (Ul - SU) + (SU - AU) + (AU - AV) + (AV - SV) + (SV - Vl) := by abel
    calc ‖Ul - Vl‖ ≤ ‖Ul - SU‖ + ‖SU - AU‖ + ‖AU - AV‖ + ‖AV - SV‖ + ‖SV - Vl‖ := by
          rw [t]
          exact (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
            (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _))
            _)
      _ ≤ K₁ + π / 2 * K' + a + π / 2 * K' + K₁ := by
          gcongr
      _ = _ := by ring

/-- On a sliced block the relative axial frame is controlled by its plaquette diameter.
Only plaquettes over the displayed block set are read. This is the local relative
barycentre estimate used in Bałaban, CMP 99 (1985), p. 80–82, Lemma 1. -/
theorem norm_relativeAxialFrame_sub_one_le_of_barycentric {r : ℝ} (hr : r ≤ 1 / 4)
    {W₀ W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    {S : Set (ι → ZMod N)} (x : ι → ZMod (L * N))
    (hax : x ∉ Set.range (torusBlockCenter L N) →
      NormedSpace.IsExpBarycenter r (fun Γ : contourFamily (torusBlockOffset L N x) ↦
        ((relativeContourVariable W₀ W x Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1)
    (hp₀ : IsPlaquetteBoundOver L N S δ (toUnitaryField W₀))
    (hp : IsPlaquetteBoundOver L N S δ (toUnitaryField W)) (hδ : 0 ≤ δ)
    (hx : torusBlockIndex L N x ∈ S) :
    ‖((Matrix.specialUnitaryGroup.toUnitary (relativeAxialFrame L N W₀ W x) :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
        8 * (((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ) := by
  by_cases hc : x ∈ Set.range (torusBlockCenter L N)
  · obtain ⟨y, rfl⟩ := hc
    rw [relativeAxialFrame_torusBlockCenter, map_one, OneMemClass.coe_one, sub_self, norm_zero]
    positivity
  · have hι : Nonempty ι := by
      by_contra hn
      have : IsEmpty ι := not_nonempty_iff.1 hn
      exact hc ⟨0, Subsingleton.elim _ _⟩
    obtain ⟨μ⟩ := hι
    rw [norm_relativeAxialFrame_sub_one, CStarRing.norm_coe_unitary_sub]
    have hD : ∀ Γ₁ Γ₂ : contourFamily (torusBlockOffset L N x),
        ‖((relativeContourVariable W₀ W x Γ₁ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
          relativeContourVariable W₀ W x Γ₂‖ ≤
            2 * (((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ) := fun Γ₁ Γ₂ ↦ by
      have h₁ := norm_pathHolonomy_sub_le_of_contourFamily_of_box hp hδ x μ hx Γ₁.2 Γ₂.2
      have h₂ := norm_pathHolonomy_sub_le_of_contourFamily_of_box hp₀ hδ x μ hx Γ₁.2 Γ₂.2
      refine (CStarRing.norm_coe_unitary_mul_sub_mul_le _ _ _ _).trans ?_
      rw [CStarRing.norm_coe_unitary_inv_sub_inv]
      linarith
    have h := NormedSpace.IsExpBarycenter.norm_coe_sub_le (V := 1) hr
      (by simpa using hax hc) hD ⟨_, axialWord_mem_contourFamily (torusBlockOffset L N x)⟩
    simp only [OneMemClass.coe_one] at h
    linarith

/-- **CMP 99a Lemma 1 in the averaged axial gauge, locally** (CMP 109 (0.11) for the relative
variables (1.19), the gauge of `LargeField.IsDomainRelativeAxial`): if at the two end points of
the link `⟨x, μ⟩` (when not block centres) `1` is an exponential barycenter within `r ≤ 1/4` of the
relative contour variables, the plaquettes of `W` and `W₀` over the two blocks of the coarse link
`c = ⟨z, μ⟩` are within `δ` of `1`, `n (2 (d + 1) L)² δ < 2`, and the averages on `c` within `a`,
then `‖W ⟨x, μ⟩ - W₀ ⟨x, μ⟩‖ ≤ a + π (2 (d + 1) L)² δ + 2 (2 d L + L + 1)² δ + 16 (2 d L)² δ`. -/
theorem norm_sub_le_of_torusSpecialUnitaryBarycentricAxial_of_blocks {r : ℝ} (hr : r ≤ 1 / 4)
    {W₀ W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (x : ι → ZMod (L * N)) (μ : ι)
    (hax : ∀ x' ∈ ({x, x + Pi.single μ 1} : Set (ι → ZMod (L * N))),
      x' ∉ Set.range (torusBlockCenter L N) →
      NormedSpace.IsExpBarycenter r (fun Γ : contourFamily (torusBlockOffset L N x') ↦
        ((relativeContourVariable W₀ W x' Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1)
    (hp₀ : IsPlaquetteBoundOver L N {torusBlockIndex L N x, torusBlockIndex L N x + Pi.single μ 1}
      δ (toUnitaryField W₀))
    (hp : IsPlaquetteBoundOver L N {torusBlockIndex L N x, torusBlockIndex L N x + Pi.single μ 1}
      δ (toUnitaryField W)) (hδ : 0 ≤ δ)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2)
    {a : ℝ} (hM : ‖((torusSpecialUnitaryBlockAverageMap L N W ⟨torusBlockIndex L N x, μ⟩ :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
        torusSpecialUnitaryBlockAverageMap L N W₀ ⟨torusBlockIndex L N x, μ⟩‖ ≤ a) :
    ‖((W ⟨x, μ⟩ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - W₀ ⟨x, μ⟩‖ ≤
      a + π * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) +
        2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2 * δ) +
        16 * (((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ) := by
  set z := torusBlockIndex L N x with hz
  set K : ℝ := ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ with hK
  have hK0 : 0 ≤ K := by positivity
  -- the block of `x + e μ` is one of the two blocks
  have hz₁ : torusBlockIndex L N (x + Pi.single μ 1) ∈
      ({z, z + Pi.single μ 1} : Set (ι → ZMod N)) := by
    obtain ⟨h₀, h₁⟩ := torusBlockOffset_mem_box (L := L) (N := N) x μ
    rcases lt_or_eq_of_le (show torusBlockOffset L N x μ + 1 ≤ L - (L / 2 : ℕ) by omega) with
      hx | hx
    · exact Or.inl (torusBlock_add_single_of_lt x μ hx).1
    · exact Or.inr (torusBlock_add_single_of_eq x μ hx).1
  -- the relative axial frame moves the end points of the link by at most `8 K`
  have hframe (x' : ι → ZMod (L * N)) (hx' : x' ∈ ({x, x + Pi.single μ 1} : Set _))
      (hz' : torusBlockIndex L N x' ∈ ({z, z + Pi.single μ 1} : Set (ι → ZMod N))) :
      ‖((Matrix.specialUnitaryGroup.toUnitary (relativeAxialFrame L N W₀ W x') :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ 8 * K := by
    exact norm_relativeAxialFrame_sub_one_le_of_barycentric hr x'
      (fun hc ↦ hax x' hx' hc) hp₀ hp hδ hz'
  have hf₀ := hframe x (Set.mem_insert _ _) (Set.mem_insert _ _)
  have hf₁ := hframe (x + Pi.single μ 1) (Set.mem_insert_of_mem _ rfl) hz₁
  -- the gauge transform by the frame is in the single-contour relative axial gauge
  set u := relativeAxialFrame L N W₀ W with hu
  set W' := LatticeGauge.gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W
    with hW'
  have hW'ax := pathHolonomy_gaugeTransform_relativeAxialFrame (L := L) (N := N) W₀ W
  rw [← hu, ← hW'] at hW'ax
  have hpW' := hp.gaugeTransform u
  rw [← hW'] at hpW'
  have hMW' : ‖((torusSpecialUnitaryBlockAverageMap L N W' ⟨z, μ⟩ :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
        torusSpecialUnitaryBlockAverageMap L N W₀ ⟨z, μ⟩‖ ≤ a := by
    rw [hW', torusSpecialUnitaryBlockAverageMap_gaugeTransform, gaugeTransform_apply]
    simp only [Function.comp_apply, LatticeLink.target, hu, relativeAxialFrame_torusBlockCenter,
      one_mul, inv_one, mul_one]
    exact hM
  have hmain := norm_sub_le_of_torusSpecialUnitaryRelativeAxial_of_blocks
    (Finset.nodup_toList _) (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) hW'ax x μ hp₀ hpW'
    hδ hn hMW'
  -- the frame moves the link by at most the distances of its end points
  have key (tw tu tv : unitary (Matrix n n ℂ)) :
      ‖(tw : Matrix n n ℂ) - ((tu * tw * tv⁻¹ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤
        ‖(tu : Matrix n n ℂ) - 1‖ + ‖(tv : Matrix n n ℂ) - 1‖ := by
    have h1 := CStarRing.norm_coe_unitary_mul_sub_mul_le (1 * tw) (tu * tw) 1 tv⁻¹
    have h2 := CStarRing.norm_coe_unitary_mul_sub_mul_le 1 tu tw tw
    rw [mul_one, one_mul, OneMemClass.coe_one, norm_sub_rev (1 : Matrix n n ℂ),
      CStarRing.norm_coe_unitary_inv_sub_one] at h1
    rw [one_mul, sub_self, norm_zero, add_zero, OneMemClass.coe_one,
      norm_sub_rev (1 : Matrix n n ℂ)] at h2
    linarith
  have hmove : ‖((W ⟨x, μ⟩ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - W' ⟨x, μ⟩‖ ≤
      8 * K + 8 * K := by
    have e : Matrix.specialUnitaryGroup.toUnitary (W' ⟨x, μ⟩) =
        Matrix.specialUnitaryGroup.toUnitary (u x) *
          Matrix.specialUnitaryGroup.toUnitary (W ⟨x, μ⟩) *
          (Matrix.specialUnitaryGroup.toUnitary (u (x + Pi.single μ 1)))⁻¹ := by
      rw [hW', gaugeTransform_apply, map_mul, map_mul, map_inv]
      rfl
    change ‖((Matrix.specialUnitaryGroup.toUnitary (W ⟨x, μ⟩) : unitary (Matrix n n ℂ)) :
      Matrix n n ℂ) - ((Matrix.specialUnitaryGroup.toUnitary (W' ⟨x, μ⟩) :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤ _
    rw [e]
    exact (key _ _ _).trans (add_le_add hf₀ hf₁)
  calc ‖((W ⟨x, μ⟩ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - W₀ ⟨x, μ⟩‖
      ≤ ‖((W ⟨x, μ⟩ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - W' ⟨x, μ⟩‖ +
          ‖((W' ⟨x, μ⟩ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - W₀ ⟨x, μ⟩‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (8 * K + 8 * K) + (a + π * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) +
          2 * (((2 * Fintype.card ι * L + L + 1 : ℕ) : ℝ) ^ 2 * δ)) := add_le_add hmove hmain
    _ = _ := by ring

end Relative

end LatticeGauge

/-- info:
'LatticeGauge.norm_relativeAxialFrame_sub_one_le_of_barycentric' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_relativeAxialFrame_sub_one_le_of_barycentric

/-- info:
'LatticeGauge.norm_sub_le_of_torusSpecialUnitaryBarycentricAxial_of_blocks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_sub_le_of_torusSpecialUnitaryBarycentricAxial_of_blocks
