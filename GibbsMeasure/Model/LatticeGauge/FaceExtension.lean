/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.UnitaryTelescoping
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone

/-!
# The face-constant extension of a coarse field

T. Bałaban, CMP 102b (1985) 255, (11), p. 259: in the induction on the number of levels, the data
`V` of the coarsest level are replaced by a configuration `V₀` of the next level whose average is
`V` ("for example we can take `V_{0,b} = V_{b′}` for `b ∈ B(b′)` and `V_{0,b} = 1` for the
remaining bonds"). On the carrier this is the **face-constant extension** (`faceExtension`): a fine
link crossing from the block `z` into the next block along its own direction carries
`V ⟨z, μ⟩`, every other fine link carries `1`.

* `torusBlockIndex_add_single`: a unit step moves the block index by `e_κ` exactly when it starts
  at the top of its block along `κ`.
* `torusSpecialUnitaryBlockAverageMap_one`: the block average (0.4) of the unit field is `1`.
* `torusSpecialUnitaryBlockAverageMap_faceExtension`: **the extension averages exactly to `V`**,
  on tori of at least two blocks per direction. On the links read by the average on `c` (inside
  the blocks of `c₋`, `c₊`: `torusBlockIndex_mem_of_mem_blockAverageReadLinks`; never across the
  far face of `c₊`: `exists_lift_of_mem_blockAverageReadLinks`) the extension is
  the gauge transform of `1` by the block-constant gauge `1` on `c₋`, `V(c)⁻¹` on `c₊`
  (`faceExtension_eq_gaugeTransform_of_mem_blockAverageReadLinks`), and the average is gauge
  covariant.
* `plaquetteHolonomy_faceExtension`: **its curvature is that of `V`**: a fine plaquette has
  holonomy `1`, or, at the corner of its block in both of its directions, the holonomy of the
  coarse plaquette of its block.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M : ℕ}

/-! ### Unit steps across block faces -/

section Step

variable [NeZero L] [NeZero M]

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero M] in
theorem zmod_one_ne_zero (hM : 2 ≤ M) : (1 : ZMod M) ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this
  exact one_ne_zero this

omit [Fintype ι] [NeZero L] [NeZero M] in
theorem pi_single_ne_zero (hM : 2 ≤ M) (κ : ι) : (Pi.single κ (1 : ZMod M) : ι → ZMod M) ≠ 0 :=
  fun h ↦ zmod_one_ne_zero hM (by simpa using congrFun h κ)

omit [Fintype ι] in
/-- **A unit step moves the block index by `e_κ` exactly at the top of the block**: the block of
`x + e_κ` is that of `x`, or the next one along `κ` when `x` is at the top of its block. -/
theorem torusBlockIndex_add_single (x : ι → ZMod (L * M)) (κ : ι) :
    torusBlockIndex L M (x + Pi.single κ 1) = torusBlockIndex L M x +
      if (x κ).val % L = L - 1 then Pi.single κ 1 else 0 := by
  have hL := NeZero.pos L
  funext ν
  have hcoord : (x + Pi.single κ (1 : ZMod (L * M)) : ι → ZMod (L * M)) ν =
      x ν + (Pi.single κ (1 : ZMod (L * M)) : ι → ZMod (L * M)) ν := rfl
  change (((((x + Pi.single κ (1 : ZMod (L * M)) : ι → ZMod (L * M)) ν).val / L : ℕ) :
      ZMod M)) =
    ((((x ν).val / L : ℕ) : ZMod M)) +
      (if (x κ).val % L = L - 1 then (Pi.single κ (1 : ZMod M) : ι → ZMod M) else 0) ν
  rw [hcoord]
  by_cases hν : ν = κ
  · subst hν
    set a := (x ν).val with ha
    rw [Pi.single_eq_same, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod,
      Nat.mod_mul_right_div_self, ZMod.natCast_mod]
    have hq := Nat.div_add_mod a L
    have hr := Nat.mod_lt a hL
    split_ifs with h
    · rw [Pi.single_eq_same]
      have : (a + 1) / L = a / L + 1 := by
        have h2 : a + 1 = L * (a / L + 1) := by
          have := hq
          rw [h] at this
          rw [mul_add, mul_one]
          omega
        rw [h2, Nat.mul_div_cancel_left _ hL]
      rw [this]
      push_cast
      rfl
    · rw [Pi.zero_apply, add_zero]
      have : (a + 1) / L = a / L := by
        nth_rw 1 [← hq]
        rw [show L * (a / L) + a % L + 1 = (a % L + 1) + L * (a / L) by ring,
          Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt (by omega), zero_add]
      rw [this]
  · rw [Pi.single_eq_of_ne hν, add_zero]
    split_ifs
    · rw [Pi.single_eq_of_ne hν, add_zero]
    · rw [Pi.zero_apply, add_zero]

end Step

/-! ### The extension and its average -/

section Average

variable [NeZero L] [NeZero M]

variable (L M) in
/-- **The face-constant extension** of a coarse field `V` (CMP 102b (1985) (11)): a fine link
crossing from the block `z` into the next block along its direction `μ` carries `V ⟨z, μ⟩`, every
other fine link `1`. -/
noncomputable def faceExtension (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) :
    LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ :=
  fun l ↦ if torusBlockIndex L M (l.site + Pi.single l.dir 1) = torusBlockIndex L M l.site then 1
    else V ⟨torusBlockIndex L M l.site, l.dir⟩

/-- **The extension on a link**: `V ⟨z, μ⟩` at the top of its block along its direction, `1`
elsewhere. -/
theorem faceExtension_apply (hM : 2 ≤ M) (V : LatticeLink (ι → ZMod M) ι →
    Matrix.specialUnitaryGroup n ℂ) (l : LatticeLink (ι → ZMod (L * M)) ι) :
    faceExtension L M V l = if (l.site l.dir).val % L = L - 1 then
      V ⟨torusBlockIndex L M l.site, l.dir⟩ else 1 := by
  unfold faceExtension
  rw [torusBlockIndex_add_single]
  by_cases h : (l.site l.dir).val % L = L - 1
  · simp only [h, ↓reduceIte, add_eq_left, pi_single_ne_zero hM]
  · simp only [h, ↓reduceIte, add_zero]

omit [NeZero L] [NeZero M] in
/-- **The block average of the unit field is `1`.** -/
theorem torusSpecialUnitaryBlockAverageMap_one :
    torusSpecialUnitaryBlockAverageMap L M
      (1 : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) = 1 := by
  have h1 : toUnitaryField (1 : LatticeLink (ι → ZMod (L * M)) ι →
      Matrix.specialUnitaryGroup n ℂ) = 1 := funext fun _ ↦ map_one _
  have hg : torusSpecialUnitaryBlockGenerator L M
      (1 : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) = 0 := by
    funext c
    refine Subtype.ext ?_
    rw [coe_torusSpecialUnitaryBlockGenerator, blockAverageGenerator_eq_sum, h1]
    simp [pathHolonomy_one, Unitary.argSelfAdjoint_one]
  funext c
  simp only [torusSpecialUnitaryBlockAverageMap, hg, pathHolonomy_one, Pi.one_apply, mul_one]
  refine Subtype.ext ?_
  rw [Matrix.specialUnitaryGroup.coe_expTracelessPart]
  simp

/-- **On the links read on `c` the face-constant extension is a gauge transform of `1`**, by the
block-constant gauge equal to `1` on the block of `c₋` and to `V(c)⁻¹` on the block of `c₊`, on
tori of at least two blocks per direction (the identity read by
`torusSpecialUnitaryBlockAverageMap_faceExtension`). -/
theorem faceExtension_eq_gaugeTransform_of_mem_blockAverageReadLinks (hM : 2 ≤ M)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ)
    {c : LatticeLink (ι → ZMod M) ι} {l : LatticeLink (ι → ZMod (L * M)) ι}
    (hl : l ∈ blockAverageReadLinks L M c) :
    faceExtension L M V l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      ((fun w ↦ if w = c.site + Pi.single c.dir 1 then (V c)⁻¹ else 1) ∘ torusBlockIndex L M)
      1 l := by
  have hz : c.site + Pi.single c.dir 1 ≠ c.site := fun h ↦
    pi_single_ne_zero hM c.dir (add_eq_left.1 h)
  set v : (ι → ZMod M) → Matrix.specialUnitaryGroup n ℂ :=
    fun w ↦ if w = c.site + Pi.single c.dir 1 then (V c)⁻¹ else 1 with hv
  have hv0 : v c.site = 1 := by simp [hv, Ne.symm hz]
  have hv1 : v (c.site + Pi.single c.dir 1) = (V c)⁻¹ := by simp [hv]
  obtain ⟨hs, ht⟩ := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl
  rw [gaugeTransform_apply, Pi.one_apply, mul_one, Function.comp_apply, Function.comp_apply]
  change faceExtension L M V l = v (torusBlockIndex L M l.site) *
    (v (torusBlockIndex L M (l.site + Pi.single l.dir 1)))⁻¹
  rw [faceExtension_apply hM]
  have hstep := torusBlockIndex_add_single (L := L) (M := M) l.site l.dir
  by_cases htop : (l.site l.dir).val % L = L - 1
  · rw [ite_eq_left htop] at hstep
    rw [ite_eq_left htop, hstep]
    rw [hstep] at ht
    rcases hs with hs | hs <;> rw [hs] at ht ⊢
    · rcases ht with ht | ht
      · exact absurd (add_eq_left.1 ht) (pi_single_ne_zero hM _)
      · have hκ : l.dir = c.dir := by
          by_contra hκ
          have h1 := congrFun (add_left_cancel ht) l.dir
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne hκ] at h1
          exact zmod_one_ne_zero hM h1
        rw [hκ, hv0, hv1, inv_inv, one_mul]
    · exfalso
      rcases ht with ht | ht
      · rw [add_assoc] at ht
        have h0 := congrFun (add_eq_left.1 ht) c.dir
        by_cases hκ : l.dir = c.dir
        · -- the far face: the lift of `l` stays in the window of the two blocks
          obtain ⟨a, ha, hw⟩ := exists_lift_of_mem_blockAverageReadLinks hl
          obtain ⟨hv₁, hμ₁⟩ := hw a (Or.inl rfl)
          obtain ⟨hv₂, hμ₂⟩ := hw _ (Or.inr rfl)
          have hsite := torusBlockIndex_torusBlockCenter_add_eq_ite c.site c.dir hv₁ hμ₁
          have htgt := torusBlockIndex_torusBlockCenter_add_eq_ite c.site c.dir hv₂ hμ₂
          have hcast : torusBlockCenter L M c.site + (fun ν ↦
              (((a + Pi.single l.dir 1 : ι → ℤ) ν : ℤ) : ZMod (L * M))) =
              l.site + Pi.single l.dir 1 := by
            rw [ha, add_assoc]
            congr 1
            funext ν
            by_cases h : ν = l.dir
            · subst h
              simp
            · simp [Pi.single_eq_of_ne h]
          rw [← ha, hs] at hsite
          rw [hcast, hstep, hs, add_assoc, ht] at htgt
          by_cases h : a c.dir < L - (L / 2 : ℕ)
          · rw [ite_eq_left h] at hsite
            exact pi_single_ne_zero hM _ (add_eq_left.1 hsite)
          · have h' : ¬ (a + Pi.single l.dir 1 : ι → ℤ) c.dir < L - (L / 2 : ℕ) := by
              rw [hκ, Pi.add_apply, Pi.single_eq_same]
              omega
            rw [ite_eq_right h'] at htgt
            exact pi_single_ne_zero hM _ (add_eq_left.1 htgt.symm)
        · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hκ),
            add_zero, Pi.zero_apply] at h0
          exact zmod_one_ne_zero hM h0
      · exact pi_single_ne_zero hM _ (add_eq_left.1 ht)
  · rw [ite_eq_right htop] at hstep
    rw [ite_eq_right htop, hstep, add_zero, mul_inv_cancel]

/-- **The face-constant extension averages exactly to the coarse field** (CMP 102b (1985) (11),
`V̄₀ = V`), on tori of at least two blocks in every direction: on the links read by the average
on `c`, the extension is the gauge transform of `1` by the block-constant gauge equal to `1` on
the block of `c₋` and to `V(c)⁻¹` on the block of `c₊`. On a torus of two blocks along `c` the
average reads no link across the far face of the block of `c₊`
(`exists_lift_of_mem_blockAverageReadLinks`). -/
theorem torusSpecialUnitaryBlockAverageMap_faceExtension (hM : 2 ≤ M)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) :
    torusSpecialUnitaryBlockAverageMap L M (faceExtension L M V) = V := by
  funext c
  have hM2 : 2 ≤ M := hM
  have hz : c.site + Pi.single c.dir 1 ≠ c.site := fun h ↦
    pi_single_ne_zero hM2 c.dir (add_eq_left.1 h)
  set v : (ι → ZMod M) → Matrix.specialUnitaryGroup n ℂ :=
    fun w ↦ if w = c.site + Pi.single c.dir 1 then (V c)⁻¹ else 1 with hv
  have hv0 : v c.site = 1 := by simp [hv, Ne.symm hz]
  have hv1 : v (c.site + Pi.single c.dir 1) = (V c)⁻¹ := by simp [hv]
  have hFG : ∀ l ∈ blockAverageReadLinks L M c, faceExtension L M V l =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (v ∘ torusBlockIndex L M) 1 l := fun l hl ↦
    faceExtension_eq_gaugeTransform_of_mem_blockAverageReadLinks hM2 V hl
  rw [torusSpecialUnitaryBlockAverageMap_apply_congr hFG,
    torusSpecialUnitaryBlockAverageMap_gaugeTransform, torusSpecialUnitaryBlockAverageMap_one,
    gaugeTransform_apply]
  simp only [Function.comp_apply, torusBlockIndex_torusBlockCenter, Pi.one_apply, mul_one]
  change v c.site * (v (c.site + Pi.single c.dir 1))⁻¹ = V c
  rw [hv0, hv1, inv_inv, one_mul]

/-- **The curvature of the extension is that of the coarse field**: a fine plaquette has holonomy
`1`, or, at the corner of its block in both of its directions, the holonomy of the coarse
plaquette of its block. -/
theorem plaquetteHolonomy_faceExtension (hM : 2 ≤ M)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ)
    (p : LatticePlaquette (ι → ZMod (L * M)) ι) :
    plaquetteHolonomy (Pi.single · 1) (faceExtension L M V) p = 1 ∨
      plaquetteHolonomy (Pi.single · 1) (faceExtension L M V) p =
        plaquetteHolonomy (Pi.single · 1) V
          ⟨torusBlockIndex L M p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ := by
  obtain ⟨s, μ, ν, hμν⟩ := p
  have hne : μ ≠ ν := hμν.ne
  have h1 : (s + Pi.single μ (1 : ZMod (L * M)) : ι → ZMod (L * M)) ν = s ν := by
    simp [Pi.single_eq_of_ne (Ne.symm hne)]
  have h2 : (s + Pi.single ν (1 : ZMod (L * M)) : ι → ZMod (L * M)) μ = s μ := by
    simp [Pi.single_eq_of_ne hne]
  simp only [plaquetteHolonomy, squareHolonomy, faceExtension_apply hM, h1, h2]
  rw [torusBlockIndex_add_single s μ, torusBlockIndex_add_single s ν]
  by_cases hμt : (s μ).val % L = L - 1 <;> by_cases hνt : (s ν).val % L = L - 1 <;>
    simp [hμt, hνt]

/-- **The extension is as flat as the coarse field**: if every coarse plaquette is within `δ` of
`1`, so is every fine plaquette of the extension. -/
theorem norm_plaquetteHolonomy_faceExtension_sub_one_le (hM : 2 ≤ M)
    {V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hV : ∀ P : LatticePlaquette (ι → ZMod M) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) V P : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ δ)
    (p : LatticePlaquette (ι → ZMod (L * M)) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) (faceExtension L M V) p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ δ := by
  rcases plaquetteHolonomy_faceExtension hM V p with h | h <;> rw [h]
  · simpa using hδ
  · exact hV _

/-! ### The extension in a frame -/

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero M] in
/-- **Conjugation keeps the distance to `1`** in `SU(n)`. -/
theorem norm_coe_specialUnitary_mul_mul_inv_sub_one (g h : Matrix.specialUnitaryGroup n ℂ) :
    ‖((g * h * g⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ =
      ‖(h : Matrix n n ℂ) - 1‖ := by
  have h' := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one (E := Matrix n n ℂ)
    (Matrix.specialUnitaryGroup.toUnitary g⁻¹) (Matrix.specialUnitaryGroup.toUnitary h)
  simp only [← map_inv, inv_inv, ← map_mul] at h'
  exact h'

/-- **The extension is covariant under block-constant gauges**: transforming `V` by `u` transforms
its extension by `u` read on the block of each site. -/
theorem faceExtension_gaugeTransform (hM : 2 ≤ M)
    (u : (ι → ZMod M) → Matrix.specialUnitaryGroup n ℂ)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) :
    faceExtension L M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u ∘ torusBlockIndex L M) (faceExtension L M V) := by
  funext l
  have hstep := torusBlockIndex_add_single (L := L) (M := M) l.site l.dir
  rw [faceExtension_apply hM]
  simp only [gaugeTransform_apply, Function.comp_apply]
  rw [faceExtension_apply hM]
  change _ = _ * _ * (u (torusBlockIndex L M (l.site + Pi.single l.dir 1)))⁻¹
  by_cases htop : (l.site l.dir).val % L = L - 1
  · rw [ite_eq_left htop] at hstep
    rw [ite_eq_left htop, ite_eq_left htop, hstep]
    rfl
  · rw [ite_eq_right htop] at hstep
    rw [ite_eq_right htop, ite_eq_right htop, hstep, add_zero, mul_one, mul_inv_cancel]

variable (L M) in
/-- **The extension in a frame** (CMP 102b (1985) (11) near an interface): the extension of `V`
read in the frame `u` of the fine sites, `u⁻¹ ⋅ faceExtension (u_c ⋅ V)` with `u_c = u ∘ centre`
the frame at the block centres. In the frame `u` it is the face-constant extension of `V` read in
`u_c` (`gaugeTransform_frameExtension`), and it averages to `V` for every frame
(`torusSpecialUnitaryBlockAverageMap_frameExtension`). -/
noncomputable def frameExtension (u : (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) :
    LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ :=
  gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u⁻¹
    (faceExtension L M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (u ∘ torusBlockCenter L M) V))

omit [NeZero L] [NeZero M] in
/-- **In its frame the extension is face constant.** -/
theorem gaugeTransform_frameExtension (u : (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
        (frameExtension L M u V) =
      faceExtension L M (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u ∘ torusBlockCenter L M) V) := by
  rw [frameExtension, ← gaugeTransform_mul, mul_inv_cancel, gaugeTransform_one]

/-- **The extension in any frame averages exactly to `V`** (CMP 102b (1985) (11), `V̄₀ = V`), on
tori of at least two blocks in every direction. -/
theorem torusSpecialUnitaryBlockAverageMap_frameExtension (hM : 2 ≤ M)
    (u : (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) :
    torusSpecialUnitaryBlockAverageMap L M (frameExtension L M u V) = V := by
  have h1 : (u⁻¹ ∘ torusBlockCenter L M) * (u ∘ torusBlockCenter L M) = 1 := by
    funext z
    simp
  rw [frameExtension, torusSpecialUnitaryBlockAverageMap_gaugeTransform,
    torusSpecialUnitaryBlockAverageMap_faceExtension hM, ← gaugeTransform_mul, h1,
    gaugeTransform_one]

/-- **The extension in any frame is as flat as `V`**: if every coarse plaquette of `V` is within
`δ` of `1`, so is every fine plaquette of the extension. -/
theorem norm_plaquetteHolonomy_frameExtension_sub_one_le (hM : 2 ≤ M)
    (u : (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ)
    {V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hV : ∀ P : LatticePlaquette (ι → ZMod M) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) V P : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ δ)
    (p : LatticePlaquette (ι → ZMod (L * M)) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) (frameExtension L M u V) p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ δ := by
  rw [← norm_coe_specialUnitary_mul_mul_inv_sub_one (u p.site), ← plaquetteHolonomy_gaugeTransform,
    gaugeTransform_frameExtension]
  refine norm_plaquetteHolonomy_faceExtension_sub_one_le hM hδ (fun P ↦ ?_) p
  rw [plaquetteHolonomy_gaugeTransform, norm_coe_specialUnitary_mul_mul_inv_sub_one]
  exact hV P

/-! ### Fields near an extension -/

omit [Fintype ι] [NeZero L] [NeZero M] in
/-- **A plaquette moves by at most the moves of its four links.** -/
theorem norm_plaquetteHolonomy_sub_plaquetteHolonomy_le {X : Type*} [Add X] (e : ι → X)
    (F G : LatticeLink X ι → Matrix.specialUnitaryGroup n ℂ) (p : LatticePlaquette X ι) :
    ‖((plaquetteHolonomy e F p : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
        (plaquetteHolonomy e G p : Matrix.specialUnitaryGroup n ℂ)‖ ≤
      ‖(F ⟨p.site, p.dir1⟩ : Matrix n n ℂ) - G ⟨p.site, p.dir1⟩‖ +
        ‖(F ⟨p.site + e p.dir1, p.dir2⟩ : Matrix n n ℂ) - G ⟨p.site + e p.dir1, p.dir2⟩‖ +
        ‖(F ⟨p.site + e p.dir2, p.dir1⟩ : Matrix n n ℂ) - G ⟨p.site + e p.dir2, p.dir1⟩‖ +
        ‖(F ⟨p.site, p.dir2⟩ : Matrix n n ℂ) - G ⟨p.site, p.dir2⟩‖ := by
  have h := CStarRing.norm_coe_unitary_mul_mul_inv_mul_inv_sub_le (E := Matrix n n ℂ)
    (Matrix.specialUnitaryGroup.toUnitary (F ⟨p.site, p.dir1⟩))
    (Matrix.specialUnitaryGroup.toUnitary (F ⟨p.site + e p.dir1, p.dir2⟩))
    (Matrix.specialUnitaryGroup.toUnitary (F ⟨p.site + e p.dir2, p.dir1⟩))
    (Matrix.specialUnitaryGroup.toUnitary (F ⟨p.site, p.dir2⟩))
    (Matrix.specialUnitaryGroup.toUnitary (G ⟨p.site, p.dir1⟩))
    (Matrix.specialUnitaryGroup.toUnitary (G ⟨p.site + e p.dir1, p.dir2⟩))
    (Matrix.specialUnitaryGroup.toUnitary (G ⟨p.site + e p.dir2, p.dir1⟩))
    (Matrix.specialUnitaryGroup.toUnitary (G ⟨p.site, p.dir2⟩))
  simp only [← map_inv, ← map_mul] at h
  exact h

/-- **A field near an extension is near flat**: if on the four links of a fine plaquette `p` the
field `F` is within `η` of the extension of `Y`, and every coarse plaquette of `Y` is within
`ε ≥ 0` of `1`, then `p` is within `4 η + ε` of `1`. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_near_faceExtension (hM : 2 ≤ M)
    {F : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    {Y : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ} {η ε : ℝ} (hε : 0 ≤ ε)
    (hY : ∀ P : LatticePlaquette (ι → ZMod M) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) Y P : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ ε)
    (p : LatticePlaquette (ι → ZMod (L * M)) ι)
    (hF : ∀ l ∈ ({⟨p.site, p.dir1⟩, ⟨p.site + Pi.single p.dir1 1, p.dir2⟩,
        ⟨p.site + Pi.single p.dir2 1, p.dir1⟩, ⟨p.site, p.dir2⟩} :
          Set (LatticeLink (ι → ZMod (L * M)) ι)),
      ‖(F l : Matrix n n ℂ) - faceExtension L M Y l‖ ≤ η) :
    ‖((plaquetteHolonomy (Pi.single · 1) F p : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) - 1‖ ≤ 4 * η + ε := by
  have hd := norm_plaquetteHolonomy_sub_plaquetteHolonomy_le (Pi.single · 1) F
    (faceExtension L M Y) p
  have h1 := hF _ (Set.mem_insert _ _)
  have h2 := hF _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h3 := hF _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have h4 := hF _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ rfl)))
  have hc := norm_plaquetteHolonomy_faceExtension_sub_one_le hM hε hY p
  have ht := norm_sub_le_norm_sub_add_norm_sub
    ((plaquetteHolonomy (Pi.single · 1) F p : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)
    ((plaquetteHolonomy (Pi.single · 1) (faceExtension L M Y) p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) 1
  linarith

end Average

end LatticeGauge
