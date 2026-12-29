/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantStep
public import GibbsMeasure.Model.LatticeGauge.BlockAverageSupport
public import GibbsMeasure.Model.LatticeGauge.FaceExtension
public import GibbsMeasure.Model.LatticeGauge.TowerMatrix
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.DetConj
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.RieszLemma
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The steps of the Gaussian tower are onto

The hypothesis `hq` of `Matrix.towerLogNormaliser_eq_regulated`: every step matrix
`q_j = gaussianStepMatrix b U j` has `q_j q_jᵀ` invertible, i.e. the one-step linearised average
`q(W)` at the averaged background `W` of each level is onto. Uniformly in the volume, for
backgrounds whose plaquettes of every level are near `1`; the background itself may be far from
`1` (it is read in the local frames `torusFrame` of the coarse links).

* `linearAverageC_apply_congr`: the flat linearised average on `c` reads only the links of
  `blockAverageReadLinks c`;
* `eq_of_mem_blockAverageReadLinks_of_face`: on a coarse torus of side `≥ 3`, the only face links
  read on `c` are those of `c`;
* `frameFaceField L W B`: **the face field in the local frames**: on the face links of the coarse
  link `c`, `B(c)` transported from the centre of the block of `c` in the frame of `c`;
  `frameFaceFieldC L W B` is its complexification (`A`-valued `B`, `frameFaceFieldC_coe`);
* `exists_surjective_stepAverageDeriv`: `q(W) (frameFaceField B)` is within `C a₀ ‖B‖` of `B`
  (the covariant comparison `covariant_block_bounds` and `linearAverageC_faceFieldC` in the frame
  of each `c`), so `q(W)` is onto for `C a₀ < 1`
  (`LinearMap.surjective_of_forall_exists_norm_sub_le`);
* `exists_isUnit_det_gaussianStepMatrix`: **`hq`** for every tower whose plaquettes of every level
  are within `ρ` of `1`.
-/

@[expose] public section

open Complex Matrix

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### Locality of the flat linearised average -/

section Locality

variable [AddCommGroup X] (e : ι → X)

/-- The generators along a path depend only on the field on its links. -/
theorem pathGens_congr {h h' : LatticeLink X ι → A} {x : X} {w : List (ι × Bool)}
    (hh : ∀ l ∈ pathLinks e x w, h l = h' l) : pathGens e h x w = pathGens e h' x w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    simp only [pathLinks_cons, List.mem_cons, forall_eq_or_imp] at hh
    rw [pathGens_cons, pathGens_cons, ih hh.2]
    congr 1
    obtain ⟨μ, _ | _⟩ := s <;> simp_all [stepGen, stepLink]

end Locality

section Average

variable [Fintype ι] [LinearOrder ι] {L N : ℕ}

/-- **The flat linearised average on `c` reads only the links of `blockAverageReadLinks c`.** -/
theorem linearAverageC_apply_congr {h h' : LatticeLink (ι → ZMod (L * N)) ι → A}
    {c : LatticeLink (ι → ZMod N) ι} (hh : ∀ l ∈ blockAverageReadLinks L N c, h l = h' l) :
    linearAverageC L N h c = linearAverageC L N h' c := by
  have hS : ∀ t ∈ loopIndex (ι := ι) L, (loopWeight L t : ℂ) •
      (pathGens (Pi.single · 1) h (torusBlockCenter L N c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2)).sum = (loopWeight L t : ℂ) •
      (pathGens (Pi.single · 1) h' (torusBlockCenter L N c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2)).sum := fun t ht ↦ by
    rw [pathGens_congr _ fun l hl ↦ hh l (Or.inr ⟨t, ht, hl⟩)]
  simp only [linearAverageC, Finset.sum_congr rfl hS,
    pathGens_congr _ fun l hl ↦ hh l (Or.inl hl)]

variable [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [NeZero N] in
/-- A face link is at the top of its block along its direction. -/
theorem val_mod_eq_of_torusBlockOffset_eq {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hface : torusBlockOffset L N l.site l.dir = (L : ℤ) - (L / 2 : ℕ) - 1) :
    (l.site l.dir).val % L = L - 1 := by
  have hL := NeZero.pos L
  simp only [torusBlockOffset] at hface
  omega

omit [Fintype ι] in
/-- **A face link with its two ends in the blocks of `c₋` and `c₊` is a face link of `c`**, on a
coarse torus of side at least `3`: a face link crosses from its block to the next one along its
direction. -/
theorem eq_of_torusBlockIndex_mem_of_face (hN : 3 ≤ N) {c : LatticeLink (ι → ZMod N) ι}
    {l : LatticeLink (ι → ZMod (L * N)) ι}
    (h₁ : torusBlockIndex L N l.site = c.site ∨
      torusBlockIndex L N l.site = c.site + Pi.single c.dir 1)
    (h₂ : torusBlockIndex L N (l.site + Pi.single l.dir 1) = c.site ∨
      torusBlockIndex L N (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1)
    (hface : torusBlockOffset L N l.site l.dir = (L : ℤ) - (L / 2 : ℕ) - 1) :
    (⟨torusBlockIndex L N l.site, l.dir⟩ : LatticeLink (ι → ZMod N) ι) = c := by
  rw [torusBlockIndex_add_single, ite_eq_left (val_mod_eq_of_torusBlockOffset_eq hface)] at h₂
  have h1 : (1 : ZMod N) ≠ 0 := zmod_one_ne_zero (by omega)
  have h2 : (2 : ZMod N) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod N) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact absurd (Nat.le_of_dvd two_pos h') (by omega)
  have hsingle : (Pi.single l.dir (1 : ZMod N) : ι → ZMod N) ≠ 0 :=
    pi_single_ne_zero (by omega) _
  obtain ⟨z, μ⟩ := c
  simp only at h₁ h₂ ⊢
  rcases h₁ with ha | ha <;> rw [ha] at h₂ ⊢
  · rcases h₂ with h | h
    · exact absurd (add_eq_left.1 h) hsingle
    · have hν : l.dir = μ := by
        by_contra hne
        exact h1 (by simpa [hne] using congrFun (add_left_cancel h) l.dir)
      rw [hν]
  · exfalso
    rcases h₂ with h | h
    · have h' : (Pi.single μ (1 : ZMod N) + Pi.single l.dir 1 : ι → ZMod N) = 0 := by
        have := congrArg (· - z) h
        simpa [add_assoc, add_sub_cancel_left] using this
      have hμ := congrFun h' μ
      by_cases hν : l.dir = μ
      · rw [hν] at hμ
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at hμ
        exact h2 (by rw [← one_add_one_eq_two]; exact hμ)
      · exact h1 (by simpa [Ne.symm hν] using hμ)
    · exact hsingle (add_eq_left.1 h)

/-- **The face links read on `c` are those of `c`**, on a coarse torus of side at least `3`: a
read link has its two ends in the blocks of `c₋` and `c₊` (`eq_of_torusBlockIndex_mem_of_face`). -/
theorem eq_of_mem_blockAverageReadLinks_of_face (hN : 3 ≤ N) {c : LatticeLink (ι → ZMod N) ι}
    {l : LatticeLink (ι → ZMod (L * N)) ι} (hl : l ∈ blockAverageReadLinks L N c)
    (hface : torusBlockOffset L N l.site l.dir = (L : ℤ) - (L / 2 : ℕ) - 1) :
    (⟨torusBlockIndex L N l.site, l.dir⟩ : LatticeLink (ι → ZMod N) ι) = c :=
  eq_of_torusBlockIndex_mem_of_face hN (torusBlockIndex_mem_of_mem_blockAverageReadLinks hl).1
    (torusBlockIndex_mem_of_mem_blockAverageReadLinks hl).2 hface

end Average

/-! ### The face field in the local frames -/

section Frame

variable [Fintype ι] [LinearOrder ι] [Nonempty ι] {L N : ℕ} [NeZero L] [NeZero N]

variable (L) in
/-- **The face field in the local frames of the coarse links**: on a face link `l` of the coarse
link `c` (`l` leaves the block `z` of its start across its face along its direction), `B(c)`
transported from the centre `y` of `z` to the start of `l` in the frame `u = torusFrame W y` of
`c`, `Ad(u(x)⁻¹ u(y)) B(c)`; `0` on the other links. -/
noncomputable def frameFaceField (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (B : LatticeLink (ι → ZMod N) ι → selfAdjoint A) :
    LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A :=
  fun l ↦ if torusBlockOffset L N l.site l.dir = (L : ℤ) - (L / 2 : ℕ) - 1 then
    selfAdjoint.unitaryConjLinear
      ((torusFrame W (torusBlockCenter L N (torusBlockIndex L N l.site)) (stepFrameRadius ι L)
          l.site)⁻¹ *
        torusFrame W (torusBlockCenter L N (torusBlockIndex L N l.site)) (stepFrameRadius ι L)
          (torusBlockCenter L N (torusBlockIndex L N l.site)))
      (B ⟨torusBlockIndex L N l.site, l.dir⟩)
  else 0

omit [NeZero L] in
/-- The face field in the frames is bounded by the coarse field. -/
theorem norm_coe_frameFaceField_le (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (B : LatticeLink (ι → ZMod N) ι → selfAdjoint A) (l : LatticeLink (ι → ZMod (L * N)) ι) :
    ‖(frameFaceField L W B l : A)‖ ≤ ‖B‖ := by
  rw [frameFaceField]
  split_ifs
  · rw [selfAdjoint.coe_unitaryConjLinear_apply, ← unitaryConj_apply, norm_unitaryConj_apply]
    exact norm_le_pi_norm B _
  · simp

variable (L) in
/-- **The complex face field in the local frames**, the complexification of `frameFaceField`: the
same formula on a coarse field `B` with values in `A`, with the `ℂ`-linear adjoint action
`unitaryConj` (`unitaryConj_smul_complex`); on self-adjoint input it is `frameFaceField`
(`frameFaceFieldC_coe`). -/
noncomputable def frameFaceFieldC (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (B : LatticeLink (ι → ZMod N) ι → A) : LatticeLink (ι → ZMod (L * N)) ι → A :=
  fun l ↦ if torusBlockOffset L N l.site l.dir = (L : ℤ) - (L / 2 : ℕ) - 1 then
    unitaryConj
      ((torusFrame W (torusBlockCenter L N (torusBlockIndex L N l.site)) (stepFrameRadius ι L)
          l.site)⁻¹ *
        torusFrame W (torusBlockCenter L N (torusBlockIndex L N l.site)) (stepFrameRadius ι L)
          (torusBlockCenter L N (torusBlockIndex L N l.site)))
      (B ⟨torusBlockIndex L N l.site, l.dir⟩)
  else 0

omit [NeZero L] [NeZero N] in
/-- **On self-adjoint input the complex face field is the face field.** -/
theorem frameFaceFieldC_coe (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (B : LatticeLink (ι → ZMod N) ι → selfAdjoint A) (l : LatticeLink (ι → ZMod (L * N)) ι) :
    frameFaceFieldC L W (fun c ↦ (B c : A)) l = (frameFaceField L W B l : A) := by
  rw [frameFaceFieldC, frameFaceField]
  split_ifs
  · rw [selfAdjoint.coe_unitaryConjLinear_apply, unitaryConj_apply]
  · rfl

/-- **In the frame of `c`, the face field of `B` reads as the flat face field of `Ad(u(y)) B(c)`
on the links read on `c`**, so its flat average on `c` is `Ad(u(y)) B(c)`. -/
theorem linearAverageC_frameConjInv_frameFaceField (hN : 3 ≤ N)
    (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (B : LatticeLink (ι → ZMod N) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod N) ι) :
    linearAverageC L N (fun l ↦ (frameConjInv (fun x ↦ (torusFrame W
        (torusBlockCenter L N c.site) (stepFrameRadius ι L) x)⁻¹) (frameFaceField L W B) l : A)) c =
      unitaryConj (torusFrame W (torusBlockCenter L N c.site) (stepFrameRadius ι L)
        (torusBlockCenter L N c.site)) (B c : A) := by
  set u := torusFrame W (torusBlockCenter L N c.site) (stepFrameRadius ι L) with hu
  set v : A := unitaryConj (u (torusBlockCenter L N c.site)) (B c : A)
  rw [linearAverageC_apply_congr (h' := faceFieldC L N (Pi.single c v)), linearAverageC_faceFieldC,
    Pi.single_eq_same]
  intro l hl
  by_cases hface : torusBlockOffset L N l.site l.dir = (L : ℤ) - (L / 2 : ℕ) - 1
  · have hc := eq_of_mem_blockAverageReadLinks_of_face hN hl hface
    have hs : torusBlockIndex L N l.site = c.site := congrArg LatticeLink.site hc
    rw [faceFieldC, ite_eq_left hface, hc, Pi.single_eq_same, coe_frameConjInv_apply, inv_inv,
      frameFaceField, ite_eq_left hface, hc, selfAdjoint.coe_unitaryConjLinear_apply]
    simp only [hs, ← hu, v, unitaryConj_apply]
    have h₁ : ((u l.site : unitary A) : A) * star ((u l.site : unitary A) : A) = 1 :=
      Unitary.mul_star_self_of_mem (u l.site).2
    simp only [← Unitary.star_eq_inv, Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star,
      ← mul_assoc]
    rw [h₁, one_mul, mul_assoc _ _ (star ((u l.site : unitary A) : A)), h₁, mul_one]
  · rw [faceFieldC, ite_eq_right hface, coe_frameConjInv_apply, frameFaceField, ite_eq_right hface]
    simp

end Frame

/-! ### The one-step average is onto -/

section Onto

variable [Fintype ι] [LinearOrder ι] [Nonempty ι]

variable (ι A) in
/-- The constant of the covariant one-step comparison:
`C₁ (1 + 2 (d + 1) L K₀)`, `C₁ = stepCompareConst`, `K₀ = stepFrameConst`. -/
noncomputable def stepOntoConst (L : ℕ) [NeZero L] : ℝ :=
  stepCompareConst ι A L * (1 + (2 * (Fintype.card ι + 1) * L : ℕ) * stepFrameConst ι L)

omit [Nonempty ι] in
theorem stepOntoConst_nonneg (L : ℕ) [NeZero L] : 0 ≤ stepOntoConst ι A L := by
  have h₁ := stepCompareConst_nonneg (ι := ι) (A := A) L
  have h₂ : 0 ≤ stepFrameConst ι L := by rw [stepFrameConst]; positivity
  rw [stepOntoConst]
  positivity

/-- **The face field in the frames is an approximate right inverse of the linearised average**:
at a background `W` whose plaquettes are within `a₀ < stepCompareRadius` of `1`, on a coarse torus
of side `N ≥ 3` with `2 R < L N`, `‖q(W) (frameFaceField B) - B‖ ≤ C a₀ ‖B‖`. -/
theorem norm_stepAverageDeriv_frameFaceField_sub_le {L N : ℕ} [NeZero L] [NeZero N]
    (hN : 2 * stepFrameRadius ι L < L * N) (hN3 : 3 ≤ N)
    (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (ha₀ρ : a₀ < stepCompareRadius ι A L)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (B : LatticeLink (ι → ZMod N) ι → selfAdjoint A) :
    ‖stepAverageDeriv L N W (frameFaceField L W B) - B‖ ≤ stepOntoConst ι A L * a₀ * ‖B‖ := by
  have hC := stepOntoConst_nonneg (ι := ι) (A := A) L
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦ ?_
  set y := torusBlockCenter L N c.site with hydef
  set u := torusFrame W y (stepFrameRadius ι L) with hudef
  have hcy :
      torusBlockCenter L N c.site = ZMod.torusCast (L * N) ((fun κ ↦ (y κ).valMinAbs) + 0) := by
    rw [add_zero, ZMod.torusCast_valMinAbs]
  obtain ⟨hq, -⟩ := covariant_block_bounds hN W ha₀ ha₀ρ hW (frameFaceField L W B)
    (norm_coe_frameFaceField_le W B) y 0 (fun κ ↦ by simp) c hcy
  rw [coe_stepAverageDeriv_frame W u c
    (differentiableAt_stepCoord_apply (differentiableAt_stepCoord W ha₀ ha₀ρ hW) c)
    (differentiableAt_stepCoord_apply (differentiableAt_stepCoord _ ha₀ ha₀ρ fun p ↦
      (norm_plaquetteHolonomy_gaugeTransform_sub_one (e := (Pi.single · 1)) _ W p).trans_le
        (hW p)) c), linearAverageC_frameConjInv_frameFaceField hN3 W B c, ← map_sub,
    norm_unitaryConj_apply] at hq
  change ‖((stepAverageDeriv L N W (frameFaceField L W B) c : A) - (B c : A))‖ ≤ _
  refine hq.trans (le_of_eq ?_)
  rw [stepOntoConst]
  ring

/-- **The one-step linearised average is onto** at every background whose plaquettes are within
`ρ` of `1`, uniformly in the volume, on a coarse torus of side `N ≥ 3` with `2 R < L N`, for a
finite-dimensional self-adjoint part (e.g. `A = M_n(ℂ)`). -/
theorem exists_surjective_stepAverageDeriv [FiniteDimensional ℝ (selfAdjoint A)] (L : ℕ)
    [NeZero L] : ∃ ρ > 0, ∀ (N : ℕ) [NeZero N],
    2 * stepFrameRadius ι L < L * N → 3 ≤ N →
    ∀ (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) {a₀ : ℝ}, 0 ≤ a₀ → a₀ < ρ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀) →
        Function.Surjective (stepAverageDeriv L N W) := by
  have hC := stepOntoConst_nonneg (ι := ι) (A := A) L
  refine ⟨min (stepCompareRadius ι A L) (1 / (stepOntoConst ι A L + 1)),
    lt_min (stepCompareRadius_pos L) (by positivity), fun N _ hN hN3 W a₀ ha₀ ha₀ρ hW ↦ ?_⟩
  have hθ : stepOntoConst ι A L * a₀ < 1 := by
    have h := ha₀ρ.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith
  have h := LinearMap.surjective_of_forall_exists_norm_sub_le (𝕜 := ℝ)
    (stepAverageDeriv L N W).toLinearMap hθ fun B ↦ ⟨frameFaceField L W B, by
      rw [ContinuousLinearMap.coe_coe]
      exact norm_stepAverageDeriv_frameFaceField_sub_le hN hN3 W ha₀
        (ha₀ρ.trans_le (min_le_left _ _)) hW B⟩
  rwa [ContinuousLinearMap.coe_coe] at h

omit [Nonempty ι] in
/-- **The loops of the double-contour average are gauge invariant in norm**: a loop from `y`
closes at `y` (`pathEnd_blockLoopWord`), so a gauge transform conjugates its holonomy. -/
theorem norm_pathHolonomy_blockLoopWord_gaugeTransform_sub_one {M : ℕ}
    (u : (ι → ZMod M) → unitary A) (W : LatticeLink (ι → ZMod M) ι → unitary A) (y : ι → ZMod M)
    (μ : ι) {L : ℕ} {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (ht : t ∈ loopIndex L) :
    ‖((pathHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) y
        (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A) - 1‖ =
      ‖((pathHolonomy (Pi.single · 1) W y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A) -
        1‖ := by
  obtain ⟨-, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  rw [pathHolonomy_gaugeTransform, pathEnd_blockLoopWord hΓ hΓ']
  have h := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one (u y)⁻¹
    (pathHolonomy (Pi.single · 1) W y (blockLoopWord L μ t.2.1 t.2.2))
  rwa [inv_inv] at h

omit [Nonempty ι] in
/-- **The loops of the double-contour average of `c` from the plaquettes of the box of its frame**:
on a coarse torus with `2 R < L N`, `R = stepFrameRadius`, if the plaquettes within `R` of the
centre `y` of the block of `c` in every direction are within `a₀` of `1`, every loop of the
double-contour average of `c` is within `(2 (d + 1) L)² a₀` of `1`
(`norm_pathHolonomy_blockLoopWord_sub_one_le_of_near`). -/
theorem norm_pathHolonomy_blockLoopWord_sub_one_le_sq_of_near {L N : ℕ} [NeZero L] [NeZero N]
    (hN : 2 * stepFrameRadius ι L < L * N) (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (c : LatticeLink (ι → ZMod N) ι) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L N c.site ν).valMinAbs| ≤ stepFrameRadius ι L) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (ht : t ∈ loopIndex L) :
    ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L N c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
        ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * a₀ := by
  have h3 : 2 * (Fintype.card ι + 1) * L + 1 ≤ stepFrameRadius ι L := by
    simp only [stepFrameRadius]
    nlinarith
  have hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N := by omega
  refine norm_pathHolonomy_blockLoopWord_sub_one_le_of_near ha₀ _ hRM (fun p hp ↦ hW p fun ν ↦ ?_)
    c.dir ht
  set y := torusBlockCenter L N c.site
  have h1 : (((p.site ν - y ν).valMinAbs.natAbs : ℕ) : ℝ) ≤ torusDist p.site y := by
    unfold torusDist
    exact Finset.single_le_sum (f := fun κ ↦ (((p.site κ - y κ).valMinAbs.natAbs : ℕ) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ ν)
  have h2 : (p.site ν - y ν).valMinAbs.natAbs ≤ 2 * (Fintype.card ι + 1) * L + 1 := by
    have := h1.trans hp
    exact_mod_cast this
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h2.trans h3

omit [Nonempty ι] in
/-- **The coordinate of one coarse link is analytic from the plaquettes of the box of its frame**:
on a coarse torus with `2 R < L N`, at every background whose plaquettes within `R` of the centre
of the block of `c` are within `a₀ < stepCompareRadius` of `1`. -/
theorem analyticAt_stepCoord_apply_of_near {L N : ℕ} [NeZero L] [NeZero N]
    (hN : 2 * stepFrameRadius ι L < L * N) (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (c : LatticeLink (ι → ZMod N) ι) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (ha₀ρ : a₀ < stepCompareRadius ι A L)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L N c.site ν).valMinAbs| ≤ stepFrameRadius ι L) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀) :
    AnalyticAt ℝ (fun Y ↦ stepCoord L N W Y c) 0 :=
  analyticAt_stepCoord_apply_of_loop W c ha₀ ha₀ρ fun _ ht ↦
    norm_pathHolonomy_blockLoopWord_sub_one_le_sq_of_near hN W c ha₀ hW ht

/-- **The face field in the frames is an approximate right inverse on one coarse link, from the
plaquettes of the box of its frame** (RS18 (R5.17) localised to the face-frame readers, §19.3): on
a coarse torus of side `N ≥ 3` with `2 R < L N`, `R = stepFrameRadius`, at every background `W`
and on every coarse link `c` whose plaquettes within `R` of the centre `y` of its block in every
direction are within `a₀ < stepCompareRadius` of `1`,
`‖q(W) (frameFaceField B) (c) - B c‖ ≤ stepOntoConst · a₀ ‖B‖`, with the constants of the
full-torus form `norm_stepAverageDeriv_frameFaceField_sub_le`. Nothing is assumed on `W` outside
the box of the frame of `c`. -/
theorem norm_stepAverageDeriv_frameFaceField_apply_sub_le {L N : ℕ} [NeZero L] [NeZero N]
    (hN : 2 * stepFrameRadius ι L < L * N) (hN3 : 3 ≤ N)
    (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (c : LatticeLink (ι → ZMod N) ι)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha₀ρ : a₀ < stepCompareRadius ι A L)
    (hW : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L N c.site ν).valMinAbs| ≤ stepFrameRadius ι L) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (B : LatticeLink (ι → ZMod N) ι → selfAdjoint A) :
    ‖stepAverageDeriv L N W (frameFaceField L W B) c - B c‖ ≤ stepOntoConst ι A L * a₀ * ‖B‖ := by
  set y := torusBlockCenter L N c.site with hydef
  set u := torusFrame W y (stepFrameRadius ι L) with hudef
  have hRm : ((2 * (Fintype.card ι + 1) * L : ℕ) : ℤ) ≤ stepFrameRadius ι L := by
    simp only [stepFrameRadius]
    push_cast
    nlinarith
  have hmar : ∀ κ, frameBoxLow y (stepFrameRadius ι L) κ + (2 * (Fintype.card ι + 1) * L : ℕ) ≤
      ((fun κ ↦ (y κ).valMinAbs) + 0) κ ∧ ((fun κ ↦ (y κ).valMinAbs) + 0) κ +
        (2 * (Fintype.card ι + 1) * L : ℕ) ≤ frameBoxHigh y (stepFrameRadius ι L) κ := fun κ ↦ by
    simp only [frameBoxLow, frameBoxHigh, Pi.add_apply, Pi.zero_apply, add_zero]
    constructor <;> omega
  have hcy : y = ZMod.torusCast (L * N) ((fun κ ↦ (y κ).valMinAbs) + 0) := by
    rw [add_zero, ZMod.torusCast_valMinAbs]
  obtain ⟨hpre, hstr⟩ :=
    torusFrame_blockWord_bounds (L := L) W y (stepFrameRadius ι L) hN ha₀ hW hmar c.dir
  rw [← hcy] at hpre hstr
  -- the loops of `c`, for `W` and in the frame
  have hloopW := fun t (ht : t ∈ loopIndex L) ↦
    norm_pathHolonomy_blockLoopWord_sub_one_le_sq_of_near hN W c ha₀ hW ht
  have hloopu : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1)
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) y
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
          ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * a₀ := fun t ht ↦ by
    rw [norm_pathHolonomy_blockLoopWord_gaugeTransform_sub_one u W y c.dir ht]
    exact hloopW t ht
  have hSW := analyticAt_stepCoord_apply_of_loop W c ha₀ ha₀ρ hloopW
  have hSu := analyticAt_stepCoord_apply_of_loop _ c ha₀ ha₀ρ hloopu
  have hq := norm_stepAverageDeriv_sub_linearAverageC_le_of_loop _ c ha₀ ha₀ρ hloopu hpre hstr
    (frameConjInv (fun x ↦ (u x)⁻¹) (frameFaceField L W B))
    (norm_coe_frameConjInv_inv_le u _ (norm_coe_frameFaceField_le W B))
  rw [coe_stepAverageDeriv_frame W u c hSW.differentiableAt hSu.differentiableAt,
    linearAverageC_frameConjInv_frameFaceField hN3 W B c, ← map_sub,
    norm_unitaryConj_apply] at hq
  change ‖((stepAverageDeriv L N W (frameFaceField L W B) c : A) - (B c : A))‖ ≤ _
  refine hq.trans (le_of_eq ?_)
  rw [stepOntoConst, stepFrameConst]
  ring

end Onto

/-! ### `hq` for the Gaussian tower -/

section Tower

variable {κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]

/-- **`hq` of the regulated tower identity**: there is `ρ > 0` such that on every tower with
`2 R < L N`, at every background `U` whose plaquettes of every level are within `ρ` of `1`, every
step matrix `q_j`, `j < K`, has `q_j q_jᵀ` invertible. -/
theorem exists_isUnit_det_gaussianStepMatrix (L : ℕ) [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint A)) : ∃ ρ > 0, ∀ (N K : ℕ) [NeZero N],
    2 * stepFrameRadius ι L < L * N →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {a₀ : ℝ}, 0 ≤ a₀ → a₀ < ρ →
      (∀ j ≤ K, ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p :
        unitary A) : A) - 1‖ ≤ a₀) →
      ∀ j < K, IsUnit (gaussianStepMatrix b U j * (gaussianStepMatrix b U j)ᵀ).det := by
  have : FiniteDimensional ℝ (selfAdjoint A) := b.finiteDimensional_of_finite
  obtain ⟨ρ, hρ, H⟩ := exists_surjective_stepAverageDeriv (ι := ι) (A := A) L
  refine ⟨ρ, hρ, fun N K _ hN U a₀ ha₀ ha₀ρ hU j hj ↦ ?_⟩
  set n := K - (j + 1) with hn
  have hL := NeZero.pos L
  have hR : 12 * L + 8 ≤ 2 * stepFrameRadius ι L := by
    have : 1 ≤ Fintype.card ι := Fintype.card_pos
    simp only [stepFrameRadius]
    nlinarith
  have hN12 : 12 < N := by
    by_contra h
    have : L * N ≤ L * 12 := Nat.mul_le_mul_left L (by omega)
    omega
  have hsize : N ≤ towerSize L N n := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left N (pow_pos hL n)
  have hN' : 2 * stepFrameRadius ι L < L * towerSize L N n :=
    hN.trans_le (Nat.mul_le_mul_left L hsize)
  have hsurj := H (towerSize L N n) hN' (by omega) (levelFieldN A L N K U (n + 1)) ha₀ ha₀ρ
    (hU (n + 1) (by omega))
  have hf : Function.Surjective ((stepAverageDeriv L (towerSize L N n)
      (levelFieldN A L N K U (n + 1))).toLinearMap ∘ₗ
        (levelCast ι A L N (by omega : K - j = n + 1)).toLinearMap) :=
    hsurj.comp (levelCast ι A L N _).surjective
  rw [gaussianStepMatrix, dite_eq_left_of_eq_true (eq_true hj)]
  exact Matrix.isUnit_det_mul_transpose_of_surjective
    (Matrix.mulVecLin_toMatrix_surjective _ _ hf)

end Tower

end LatticeGauge
