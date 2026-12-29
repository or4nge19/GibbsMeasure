/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BoxCollarTree
public import GibbsMeasure.Model.LatticeGauge.StepAverageCompare

/-!
# Local frames on a torus

On the torus `(ℤ/M)^ι`, a background `W` whose plaquettes within `R` of a site `y` are within `δ`
of `1` is within `O(R² δ)` of `1` around `y` in a suitable local frame, although no global frame
need exist (`Abelian.exists_link_not_near_of_constant_flux`). The frame is the box-tree frame of
`ℤ^ι` (`pathFrame`, `boxWord`, `norm_gaugeTransform_pathFrame_sub_one_le`) of the pulled-back
field on the box `ŷ + [-R, R]^ι` around the lift `ŷ` of `y`, read on the torus at the
**centred lift** `centredLift y x = ŷ + valMinAbs (x - y)`; for `2 R < M` the box embeds into the
torus (`centredLift_torusCast`).

* `torusFrame W y R`: the local frame;
* `norm_gaugeTransform_torusFrame_sub_one_le`: every link of the box is within `(2 R' + 1)² δ`
  of `1` in the frame, `R' = 2 d R` the depth of the box tree, if the plaquettes of the box (within
  `R` of `y` in every direction) are within `δ` of `1`: nothing is assumed outside the box;
* `norm_pathHolonomy_gaugeTransform_torusFrame_sub_one_le`: so is every transport of length `n`
  whose vertices stay in the box, within `n (2 R' + 1)² δ`
  (`norm_pathHolonomy_sub_one_le_of_vertices`).
-/

@[expose] public section

namespace LatticeGauge

/-! ### Transports along paths through links near `1` -/

section Vertices

variable {X ι A : Type*} [AddCommGroup X] [CStarAlgebra A] (e : ι → X)

/-- **A transport through links near `1`**: if every link with both ends in `B` is within `η`
of `1` and the vertices of the path stay in `B`, the transport is within `|w| η` of `1` (the case
of `norm_pathHolonomy_sub_one_le`: every link of the path has its ends among its vertices). -/
theorem norm_pathHolonomy_sub_one_le_of_vertices {B : Set X} {U : LatticeLink X ι → unitary A}
    {η : ℝ} (hU : ∀ l : LatticeLink X ι, l.site ∈ B → l.site + e l.dir ∈ B →
      ‖((U l : unitary A) : A) - 1‖ ≤ η)
    {x : X} {w : List (ι × Bool)} (hw : ∀ k ≤ w.length, pathEnd e x (w.take k) ∈ B) :
    ‖((pathHolonomy e U x w : unitary A) : A) - 1‖ ≤ w.length * η := by
  refine norm_pathHolonomy_sub_one_le fun l hl ↦ ?_
  induction w generalizing x with
  | nil => simp at hl
  | cons s w ih =>
    have h0 : x ∈ B := by simpa using hw 0 (Nat.zero_le _)
    have h1 : stepTarget e x s ∈ B := by simpa [pathEnd_cons] using hw 1 (by simp)
    rw [pathLinks_cons, List.mem_cons] at hl
    rcases hl with rfl | hl
    · obtain ⟨μ, _ | _⟩ := s
      · simp only [stepTarget, Bool.false_eq_true, ↓reduceIte] at h1
        simp only [stepLink, Bool.false_eq_true, ↓reduceIte]
        exact hU _ h1 (by simpa using h0)
      · simp only [stepTarget, ↓reduceIte] at h1
        simp only [stepLink, ↓reduceIte]
        exact hU _ h0 h1
    · exact ih (fun k hk ↦ by
        simpa [pathEnd_cons] using hw (k + 1) (by simp only [List.length_cons]; omega)) hl

end Vertices

/-! ### Paths in boxes of `ℤ^ι` -/

section Box

variable {ι : Type*} [DecidableEq ι]

/-- A path of length `n` moves every coordinate by at most `n`. -/
theorem abs_pathEnd_sub_le (x : ι → ℤ) (w : List (ι × Bool)) (ν : ι) :
    |pathEnd (Pi.single · 1) x w ν - x ν| ≤ w.length := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathEnd_cons]
    have h := ih (stepTarget (Pi.single · 1) x s)
    have hs : |stepTarget (Pi.single · 1) x s ν - x ν| ≤ 1 := by
      obtain ⟨μ, _ | _⟩ := s <;> by_cases hμ : ν = μ <;>
        simp [stepTarget, hμ]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    calc |pathEnd (Pi.single · 1) (stepTarget (Pi.single · 1) x s) w ν - x ν|
        ≤ |pathEnd (Pi.single · 1) (stepTarget (Pi.single · 1) x s) w ν -
            stepTarget (Pi.single · 1) x s ν| + |stepTarget (Pi.single · 1) x s ν - x ν| :=
          abs_sub_le _ _ _
      _ ≤ w.length + 1 := add_le_add h hs

/-- The vertices of a path of length `n` from `z` stay in a box containing the `ℓ^∞` ball of
radius `n` around `z`. -/
theorem pathEnd_take_mem_integerBox {a b z : ι → ℤ} {w : List (ι × Bool)}
    (hz : ∀ ν, a ν + w.length ≤ z ν ∧ z ν + w.length ≤ b ν) (k : ℕ) :
    pathEnd (Pi.single · 1) z (w.take k) ∈ integerBox a b := fun ν ↦ by
  have h := abs_pathEnd_sub_le z (w.take k) ν
  have hk : ((w.take k).length : ℤ) ≤ w.length := by
    exact_mod_cast List.length_take_le' k w
  rw [abs_le] at h
  have := hz ν
  constructor <;> omega

end Box

/-! ### The local frame -/

section Frame

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {M : ℕ} [NeZero M]

/-- **The lift of a site of the torus centred at a base site**:
`ŷ + valMinAbs (x - y)`, `ŷ` the lift of `y` in `(-M/2, M/2]^ι`. -/
def centredLift (y x : ι → ZMod M) : ι → ℤ :=
  fun ν ↦ (y ν).valMinAbs + (x ν - y ν).valMinAbs

omit [Fintype ι] [LinearOrder ι] [NeZero M] in
theorem torusCast_centredLift (y x : ι → ZMod M) : ZMod.torusCast M (centredLift y x) = x := by
  funext ν
  simp only [ZMod.torusCast_apply, centredLift, Int.cast_add, ZMod.coe_valMinAbs, add_sub_cancel]

/-- The lower corner `ŷ - R` of the box of radius `R` around the lift of `y`. -/
def frameBoxLow (y : ι → ZMod M) (R : ℕ) : ι → ℤ := fun ν ↦ (y ν).valMinAbs - R

/-- The upper corner `ŷ + R` of the box of radius `R` around the lift of `y`. -/
def frameBoxHigh (y : ι → ZMod M) (R : ℕ) : ι → ℤ := fun ν ↦ (y ν).valMinAbs + R

omit [Fintype ι] [LinearOrder ι] [NeZero M] in
theorem frameBoxLow_le (y : ι → ZMod M) (R : ℕ) : frameBoxLow y R ≤ frameBoxHigh y R :=
  fun ν ↦ by simp only [frameBoxLow, frameBoxHigh]; omega

omit [Fintype ι] [LinearOrder ι] in
/-- **The box embeds in the torus** for `2 R < M`: the centred lift recovers its sites. -/
theorem centredLift_torusCast (y : ι → ZMod M) {R : ℕ} (hM : 2 * R < M) {z : ι → ℤ}
    (hz : z ∈ integerBox (frameBoxLow y R) (frameBoxHigh y R)) :
    centredLift y (ZMod.torusCast M z) = z := by
  funext ν
  have h := hz ν
  simp only [frameBoxLow, frameBoxHigh] at h
  simp only [centredLift, ZMod.torusCast_apply]
  have e₁ : (z ν : ZMod M) - y ν = ((z ν - (y ν).valMinAbs : ℤ) : ZMod M) := by
    rw [Int.cast_sub, ZMod.coe_valMinAbs]
  have e₂ : ((z ν - (y ν).valMinAbs : ℤ) : ZMod M).valMinAbs = z ν - (y ν).valMinAbs := by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
    constructor <;> omega
  rw [e₁, e₂]
  ring

omit [Fintype ι] [LinearOrder ι] in
/-- **The sites of the box are within `R` of `y`** in every direction, for `2 R < M`. -/
theorem abs_valMinAbs_torusCast_sub_le (y : ι → ZMod M) {R : ℕ} (hM : 2 * R < M) {z : ι → ℤ}
    (hz : z ∈ integerBox (frameBoxLow y R) (frameBoxHigh y R)) (ν : ι) :
    |(ZMod.torusCast M z ν - y ν).valMinAbs| ≤ R := by
  have h := congrFun (centredLift_torusCast y hM hz) ν
  simp only [centredLift] at h
  have h' := hz ν
  simp only [frameBoxLow, frameBoxHigh] at h'
  rw [abs_le]
  constructor <;> omega

variable [Nonempty ι] (W : LatticeLink (ι → ZMod M) ι → unitary A) (y : ι → ZMod M) (R : ℕ)

/-- The field pulled back to `ℤ^ι`. -/
abbrev liftField : LatticeLink (ι → ℤ) ι → unitary A :=
  fun l ↦ W ⟨ZMod.torusCast M l.site, l.dir⟩

/-- **The local frame of `W` at `y`**: the box-tree frame of the pulled-back field on the box of
radius `R` around the lift of `y`, read at the centred lift. -/
noncomputable def torusFrame : (ι → ZMod M) → unitary A :=
  fun x ↦ pathFrame (Pi.single · 1) (frameBoxLow y R) (boxWord (frameBoxLow y R) (frameBoxHigh y R))
    (liftField W) (centredLift y x)

/-- The depth `2 d R` of the box tree. -/
def frameDepth (R : ℕ) : ℕ := Fintype.card ι * (2 * R)

omit [NeZero M] [Nonempty ι] [LinearOrder ι] in
theorem sum_frameBox_toNat :
    ∑ ν, (frameBoxHigh y R ν - frameBoxLow y R ν).toNat = frameDepth (ι := ι) R := by
  simp only [frameBoxHigh, frameBoxLow, frameDepth]
  rw [Finset.sum_congr rfl fun ν _ ↦ show ((y ν).valMinAbs + R - ((y ν).valMinAbs - R)).toNat =
    2 * R by omega]
  simp [Finset.sum_const, Finset.card_univ]

/-- **The frame on the links of the box** is the box-tree frame gauge of the pulled-back field. -/
theorem gaugeTransform_torusFrame_torusCast (hM : 2 * R < M) {l : LatticeLink (ι → ℤ) ι}
    (hl : l.site ∈ integerBox (frameBoxLow y R) (frameBoxHigh y R))
    (hl' : l.site + Pi.single l.dir 1 ∈ integerBox (frameBoxLow y R) (frameBoxHigh y R)) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (torusFrame W y R) W
        ⟨ZMod.torusCast M l.site, l.dir⟩ =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (pathFrame (Pi.single · 1) (frameBoxLow y R) (boxWord (frameBoxLow y R) (frameBoxHigh y R))
          (liftField W)) (liftField W) l := by
  have ht : ZMod.torusCast M l.site + Pi.single l.dir 1 =
      ZMod.torusCast M (l.site + Pi.single l.dir 1) := by
    rw [map_add, ZMod.torusCast_single]
  simp only [gaugeTransform_apply, torusFrame, ht,
    centredLift_torusCast y hM hl, centredLift_torusCast y hM hl', LatticeLink.target]

/-- **In the local frame the links of the box are near `1`**: within `(2 R' + 1)² δ`,
`R' = 2 d R`, if every plaquette within `R` of `y` in every direction (the plaquettes of the box)
is within `δ` of `1`. -/
theorem norm_gaugeTransform_torusFrame_sub_one_le (hM : 2 * R < M) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ p : LatticePlaquette (ι → ZMod M) ι, (∀ ν, |(p.site ν - y ν).valMinAbs| ≤ R) →
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ δ)
    {l : LatticeLink (ι → ℤ) ι}
    (hl : l.site ∈ integerBox (frameBoxLow y R) (frameBoxHigh y R))
    (hl' : l.site + Pi.single l.dir 1 ∈ integerBox (frameBoxLow y R) (frameBoxHigh y R)) :
    ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (torusFrame W y R) W
        ⟨ZMod.torusCast M l.site, l.dir⟩ : unitary A) : A) - 1‖ ≤
      ((2 * frameDepth (ι := ι) R + 1 : ℕ) : ℝ) ^ 2 * δ := by
  rw [gaugeTransform_torusFrame_torusCast W y R hM hl hl', ← sum_frameBox_toNat y R]
  refine norm_gaugeTransform_pathFrame_sub_one_le (frameBoxLow_le y R)
    isBoxTree_boxWord.toIsBoxPathFamily hδ (fun p hp _ ↦ ?_) hl hl'
  rw [plaquetteHolonomy_comp_map (ZMod.torusCast M) (ZMod.torusCast_single M)]
  exact hW _ (abs_valMinAbs_torusCast_sub_le y hM hp)

/-- **In the local frame the transports near `y` are near `1`**: along a path of length `n` from
the image of `z` whose vertices stay in the box, within `n (2 R' + 1)² δ`. -/
theorem norm_pathHolonomy_gaugeTransform_torusFrame_sub_one_le (hM : 2 * R < M) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hW : ∀ p : LatticePlaquette (ι → ZMod M) ι, (∀ ν, |(p.site ν - y ν).valMinAbs| ≤ R) →
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ δ)
    {z : ι → ℤ} {w : List (ι × Bool)}
    (hw : ∀ k ≤ w.length,
      pathEnd (Pi.single · 1) z (w.take k) ∈ integerBox (frameBoxLow y R) (frameBoxHigh y R)) :
    ‖((pathHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (torusFrame W y R) W)
        (ZMod.torusCast M z) w : unitary A) : A) - 1‖ ≤
      w.length * (((2 * frameDepth (ι := ι) R + 1 : ℕ) : ℝ) ^ 2 * δ) := by
  rw [← pathHolonomy_comp_map (ZMod.torusCast M) (ZMod.torusCast_single M)]
  exact norm_pathHolonomy_sub_one_le_of_vertices (Pi.single · 1)
    (fun l hl hl' ↦ norm_gaugeTransform_torusFrame_sub_one_le W y R hM hδ hW hl hl') hw

end Frame

end LatticeGauge
