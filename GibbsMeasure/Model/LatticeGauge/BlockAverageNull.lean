/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.AbsoluteContinuity
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.Marginal
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryFinTwo

/-!
# The domain of the double-contour block average of `SU(2)` fields has full measure

The double-contour block average (0.4) of T. Bałaban, CMP 109 (1987), takes the principal
logarithm of the transports around its loops; it is defined on the fields whose loops all have
spectrum in the slit plane `ℂ ∖ (-∞, 0]` (`torusBlockAverageDomain`,
`torusSpecialUnitaryBlockAverageDomain`). This file shows that for `SU(2)`-valued fields on the
torus `(ℤ/LN)^ι` the complement of that domain is null for the product `ν^L` of every
probability `ν` on `SU(2)` without atoms, in particular for its Haar probability.

**Links traversed once.** If a path traverses a link `b` exactly once, its transport is
`A U * U b^{±1} * B U` with `A`, `B` independent of the field on `b`
(`exists_pathHolonomy_eq_mul_mul_of_count_eq_one`). Resampling the coordinate `b` of `ν^L`
(`MeasureTheory.lintegral_lintegral_update`) then makes the event that the transport lies in `S`
null as soon as all the two-sided translates `{g | A g^{±1} B ∈ S}` are `ν`-null
(`pi_pathHolonomy_mem_eq_zero_of_count_eq_one`).

**The loops of the average.** Let the loop through the offset `n` of the block run from the
centre `y` along `Γ`, `L` steps along `μ`, back along `Γ'` and back along the coarse link. If `n`
has a nonzero coordinate along some `ν ≠ μ`, the link of the straight segment at `μ`-offset
`L - 1 - ⌊L/2⌋` from `y` is traversed exactly once: the contours stay in the box of their offset
(`exists_eq_of_mem_pathLinks_of_mem_contourFamily`), and the coarse link has the transverse
coordinates of `y` (`exists_count_pathLinks_blockLoopWord_eq_one`). Otherwise every contour is the
straight word along `μ` (`axialWord_eq_replicate`) and the loop cancels freely to `1`
(`pathHolonomy_blockLoopWord_eq_one`).

**`SU(2)`.** A unitary has spectrum in the slit plane iff `-1` is not an eigenvalue
(`spectrum.subset_slitPlane_iff_of_unitary`), and `-1` is an eigenvalue of `g ∈ SU(2)` only for
`g = -1` (`Matrix.specialUnitaryGroup.neg_one_mem_spectrum_iff_fin_two`): `det (g + 1) = 2 + tr g`.
So off the domain some loop equals `-1`, an event whose translates are single points.

## Main statements

* `pi_torusSpecialUnitaryBlockAverageDomain_compl_eq_zero`: the complement of the domain is
  `ν^L`-null for an atomless probability `ν` on `SU(2)`;
  `ae_mem_torusSpecialUnitaryBlockAverageDomain` and
  `restrict_torusSpecialUnitaryBlockAverageDomain_pi` restate it.
* `Matrix.specialUnitaryGroup.nhdsNE_one_neBot_fin_two`: `SU(2)` has no isolated points, so its
  Haar measures have no atoms, and
  `pi_haarMeasure_torusSpecialUnitaryBlockAverageDomain_compl_eq_zero` holds for its Haar
  probability `Measure.haarMeasure ⊤` (`specialUnitaryHaar (Fin 2)`).
-/

@[expose] public section

open MeasureTheory Function Complex Set Filter Topology
open scoped ENNReal Matrix.Norms.L2Operator

namespace LatticeGauge

variable {X ι G : Type*} [Group G]

/-! ### Links traversed once -/

section Factor

variable [AddGroup X] {e : ι → X} [DecidableEq (LatticeLink X ι)]

/-- **A link traversed once enters the transport linearly**: if the path from `x` with word `w`
traverses the link `b` exactly once, its transport is `A U * U b^{±1} * B U` with `A U`, `B U`
not depending on the value of `U` at `b`. -/
theorem exists_pathHolonomy_eq_mul_mul_of_count_eq_one {x : X} {w : List (ι × Bool)}
    {b : LatticeLink X ι} (hb : (pathLinks e x w).count b = 1) :
    ∃ (A B : (LatticeLink X ι → G) → G) (ε : Bool),
      (∀ U, pathHolonomy e U x w = A U * (if ε then U b else (U b)⁻¹) * B U) ∧
        ∀ U g, A (update U b g) = A U ∧ B (update U b g) = B U := by
  induction w generalizing x with
  | nil => simp at hb
  | cons s w ih =>
    rw [pathLinks_cons] at hb
    by_cases hs : stepLink e x s = b
    · subst hs
      rw [List.count_cons_self] at hb
      have hnot : stepLink e x s ∉ pathLinks e (stepTarget e x s) w := by
        rw [← List.count_eq_zero]
        omega
      refine ⟨fun _ ↦ 1, fun U ↦ pathHolonomy e U (stepTarget e x s) w, s.2, fun U ↦ ?_,
        fun U g ↦ ⟨rfl, pathHolonomy_congr fun l hl ↦ update_of_ne ?_ _ _⟩⟩
      · rw [pathHolonomy_cons, one_mul]
        obtain ⟨μ, _ | _⟩ := s <;> rfl
      · rintro rfl
        exact hnot hl
    · rw [List.count_cons_of_ne hs] at hb
      obtain ⟨A, B, ε, hAB, hupd⟩ := ih hb
      refine ⟨fun U ↦ stepTransport e U x s * A U, B, ε, fun U ↦ ?_,
        fun U g ↦ ⟨?_, (hupd U g).2⟩⟩
      · rw [pathHolonomy_cons, hAB, mul_assoc, mul_assoc, mul_assoc]
      · simp only [(hupd U g).1]
        rw [stepTransport_congr (update_of_ne hs _ _)]

/-- **A once-traversed link makes holonomy events null.** Let `ν` be a probability on `G` and
`S ⊆ G` a measurable set such that `{g | A g B ∈ S}` and `{g | A g⁻¹ B ∈ S}` are `ν`-null for all
`A`, `B`. If the path from `x` with word `w` traverses some link exactly once, the event that its
transport lies in `S` is null for the product measure `ν^L`: resample the field on that link. -/
theorem pi_pathHolonomy_mem_eq_zero_of_count_eq_one [Fintype (LatticeLink X ι)]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (ν : Measure G)
    [IsProbabilityMeasure ν] {S : Set G} (hS : MeasurableSet S)
    (hν : ∀ A B : G, ν {g | A * g * B ∈ S} = 0)
    (hν' : ∀ A B : G, ν {g | A * g⁻¹ * B ∈ S} = 0)
    {x : X} {w : List (ι × Bool)} {b : LatticeLink X ι} (hb : (pathLinks e x w).count b = 1) :
    (Measure.pi fun _ : LatticeLink X ι ↦ ν) {U | pathHolonomy e U x w ∈ S} = 0 := by
  obtain ⟨A, B, ε, hAB, hupd⟩ := exists_pathHolonomy_eq_mul_mul_of_count_eq_one (G := G) hb
  have hE : MeasurableSet {U : LatticeLink X ι → G | pathHolonomy e U x w ∈ S} :=
    measurable_pathHolonomy x w hS
  rw [← lintegral_indicator_one hE, ← lintegral_lintegral_update (fun _ ↦ ν) b
    (measurable_one.indicator hE)]
  have hinner (U : LatticeLink X ι → G) :
      ∫⁻ g, {U | pathHolonomy e U x w ∈ S}.indicator 1 (update U b g) ∂ν = 0 := by
    have hT : ν {g | A U * (if ε then g else g⁻¹) * B U ∈ S} = 0 := by
      cases ε
      · simpa using hν' (A U) (B U)
      · simpa using hν (A U) (B U)
    refine (lintegral_congr_ae (ae_iff.2 (measure_mono_null (fun g hg ↦ ?_) hT))).trans
      lintegral_zero
    simp only [mem_ofPred_eq, indicator_apply_eq_zero, Pi.one_apply, one_ne_zero, imp_false,
      not_not] at hg
    rw [hAB, (hupd U g).1, (hupd U g).2, update_self] at hg
    exact hg
  simp [hinner]

end Factor

/-! ### The links of the loops of the double-contour average -/

section Axial

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- An axial word along an offset vanishing off the direction `μ` is the straight word along
`μ`. -/
theorem axialWord_eq_replicate {o : List ι} (ho : o.Nodup) {μ : ι} (hμ : μ ∈ o) {n : ι → ℤ}
    (hn : ∀ ν, ν ≠ μ → n ν = 0) :
    axialWord o n = List.replicate (n μ).natAbs (μ, decide (0 ≤ n μ)) := by
  induction o with
  | nil => simp at hμ
  | cons ν o ih =>
    rw [List.nodup_cons] at ho
    rw [axialWord, List.flatMap_cons, ← axialWord]
    by_cases hνμ : ν = μ
    · subst hνμ
      have h : axialWord o n = [] := by
        simp only [axialWord, List.flatMap_eq_nil_iff, List.replicate_eq_nil_iff,
          Int.natAbs_eq_zero]
        exact fun κ hκ ↦ hn κ fun h ↦ ho.1 (h ▸ hκ)
      rw [h, List.append_nil]
    · rw [hn ν hνμ, Int.natAbs_zero, List.replicate_zero, List.nil_append]
      exact ih ho.2 ((List.mem_cons.1 hμ).resolve_left (Ne.symm hνμ))

/-- **The loops along one line are trivial**: if the offset `n` vanishes off the direction `μ`,
the loop of the double-contour average runs back and forth along one line, and its transport is
`1` for every field. -/
theorem pathHolonomy_blockLoopWord_eq_one [Fintype ι] [AddGroup X] {e : ι → X} {L : ℕ} {μ : ι}
    {n : ι → ℤ} (hn : ∀ ν, ν ≠ μ → n ν = 0) {Γ Γ' : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily n) (hΓ' : Γ' ∈ contourFamily n) (U : LatticeLink X ι → G)
    (y : X) : pathHolonomy e U y (blockLoopWord L μ Γ Γ') = 1 := by
  have hW {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily n) :
      Γ = List.replicate (n μ).natAbs (μ, decide (0 ≤ n μ)) := by
    obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 hΓ
    exact axialWord_eq_replicate ho (ho' μ) hn
  rw [hW hΓ, hW hΓ', blockLoopWord, invRev_replicate, invRev_replicate]
  dsimp only
  generalize (n μ).natAbs = m
  rcases le_or_gt 0 (n μ) with h | h
  · rw [decide_eq_true h, List.replicate_append_replicate, List.append_assoc,
      List.replicate_append_replicate]
    simpa using pathHolonomy_replicate_append_replicate_not (e := e) U y μ true (m + L) []
  · rw [decide_eq_false (not_le.2 h), Bool.not_false,
      List.append_assoc (List.replicate m (μ, false)), List.replicate_append_replicate,
      Nat.add_comm, List.replicate_add]
    have h₁ := pathHolonomy_replicate_append_replicate_not (e := e) U y μ false m
      (List.replicate L (μ, true) ++ List.replicate L (μ, false))
    have h₂ := pathHolonomy_replicate_append_replicate_not (e := e) U y μ true L []
    simp only [Bool.not_false, Bool.not_true, List.append_nil, List.append_assoc,
      pathHolonomy_nil] at h₁ h₂
    simp only [Bool.not_true, List.append_assoc, h₁, h₂]

omit [DecidableEq ι] in
/-- The straight path of `k` steps along `μ` traverses distinct links when `i • e μ ≠ 0` for
`0 < i < k`. -/
theorem nodup_pathLinks_replicate_true [AddGroup X] {e : ι → X} {x : X} {μ : ι} {k : ℕ}
    (h : ∀ i < k, 0 < i → i • e μ ≠ 0) :
    (pathLinks e x (List.replicate k (μ, true))).Nodup := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, pathLinks_cons, List.nodup_cons, mem_pathLinks_replicate_true]
    refine ⟨fun ⟨i, hi, he⟩ ↦ h (i + 1) (by omega) (by omega) ?_,
      ih fun i hi hi₀ ↦ h i (by omega) hi₀⟩
    have hs := congrArg LatticeLink.site he
    simp only [stepLink, stepTarget, ite_true] at hs
    rw [add_assoc, ← succ_nsmul'] at hs
    exact (add_eq_left.1 hs.symm)

end Axial

section Torus

variable [Fintype ι] [DecidableEq ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **A link traversed once by a transverse loop.** On the torus `(ℤ/LN)^ι`, if the offset
`n` of a site of the block has a nonzero coordinate along a direction `ν ≠ μ`, then the loop of
the double-contour average from `y` traverses some link exactly once: the link of the segment of
`L` steps along `μ` from `y + n` at `μ`-offset `L - 1 - ⌊L/2⌋` from `y`. -/
theorem exists_count_pathLinks_blockLoopWord_eq_one {μ ν : ι} (hνμ : ν ≠ μ) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) (hnν : n ν ≠ 0) {Γ Γ' : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily n) (hΓ' : Γ' ∈ contourFamily n) (y : ι → ZMod (L * N)) :
    ∃ b, (pathLinks (Pi.single · 1) y (blockLoopWord L μ Γ Γ')).count b = 1 := by
  rw [mem_blockOffsets] at hn
  have hL : 0 < L := NeZero.pos L
  have hcast (d : ℤ) (hd : d ≠ 0) (h₁ : -(L : ℤ) < d) (h₂ : d < L) :
      (d : ZMod (L * N)) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hLN : L ≤ L * N := Nat.le_mul_of_pos_right L (NeZero.pos N)
    have hLN' : (L : ℤ) ≤ ((L * N : ℕ) : ℤ) := by exact_mod_cast hLN
    exact fun hdvd ↦ hd (Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩))
  set x : ι → ZMod (L * N) := y + fun κ ↦ (n κ : ZMod (L * N)) with hxdef
  have hx : pathEnd (Pi.single · 1) y Γ = x := by
    rw [pathEnd_of_mem_contourFamily hΓ, sum_zsmul_single_one]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = L - 1 - (L / 2 : ℕ) - n μ :=
    ⟨(L - 1 - (L / 2 : ℕ) - n μ).toNat, Int.toNat_of_nonneg (by have := hn μ; omega)⟩
  have hjL : j < L := by have := hn μ; omega
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = L - 1 - (L / 2 : ℕ) := ⟨_, rfl⟩
  set b : LatticeLink (ι → ZMod (L * N)) ι := ⟨x + j • Pi.single μ 1, μ⟩ with hbdef
  refine ⟨b, ?_⟩
  have hbμ : b.site μ = y μ + (t : ZMod (L * N)) := by
    simp only [hbdef, hxdef, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_one]
    rw [← Int.cast_natCast j, hj, ht]
    push_cast
    ring
  have hbν : b.site ν = y ν + (n ν : ZMod (L * N)) := by
    simp [hbdef, hxdef, hνμ]
  -- the four pieces of the loop
  have hend₁ : pathEnd (Pi.single · 1) y (Γ ++ List.replicate L (μ, true)) =
      x + L • Pi.single μ 1 := by
    rw [pathEnd_append, hx, pathEnd_replicate]
  have hend₂ : x + L • Pi.single μ 1 =
      pathEnd (Pi.single · 1) (y + L • Pi.single μ 1) Γ' := by
    rw [pathEnd_of_mem_contourFamily hΓ', sum_zsmul_single_one, hxdef]
    abel
  have hend₃ : pathEnd (Pi.single · 1) y
      (Γ ++ List.replicate L (μ, true) ++ FreeGroup.invRev Γ') = y + L • Pi.single μ 1 := by
    rw [pathEnd_append, hend₁, hend₂, pathEnd_invRev]
  have hrev₁ := pathLinks_invRev (e := (Pi.single · (1 : ZMod (L * N)))) y
    (List.replicate L (μ, true))
  rw [pathEnd_replicate] at hrev₁
  have hrev₂ := pathLinks_invRev (e := (Pi.single · (1 : ZMod (L * N))))
    (y + L • Pi.single μ 1) Γ'
  rw [← hend₂] at hrev₂
  have hsplit : (pathLinks (Pi.single · 1) y (blockLoopWord L μ Γ Γ')).count b =
      (pathLinks (Pi.single · 1) y Γ).count b +
        (pathLinks (Pi.single · 1) x (List.replicate L (μ, true))).count b +
        (pathLinks (Pi.single · 1) (y + L • Pi.single μ 1) Γ').count b +
        (pathLinks (Pi.single · 1) y (List.replicate L (μ, true))).count b := by
    rw [blockLoopWord, pathLinks_append, hend₃, hrev₁, pathLinks_append, hend₁, hrev₂,
      pathLinks_append, hx]
    simp only [List.count_append, List.count_reverse]
  -- the `μ`-links of an axial contour from `z` lie at `μ`-coordinates `z μ + k`
  have haxial (z : ι → ZMod (L * N)) (hz : ∀ k : ℤ, min 0 (n μ) ≤ k → k < max 0 (n μ) →
      b.site μ ≠ z μ + k) {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily n) :
      (pathLinks (Pi.single · 1) z Γ).count b = 0 := by
    refine List.count_eq_zero.2 fun hb ↦ ?_
    obtain ⟨q, hq, hq₁, hsite⟩ := exists_eq_of_mem_pathLinks_of_mem_contourFamily hΓ hb
    rw [sum_zsmul_single_one] at hsite
    exact hz (q μ) (hq μ).1 (Int.lt_iff_add_one_le.2 hq₁) (congrFun hsite μ)
  have hμn := hn μ
  have h₁ : (pathLinks (Pi.single · 1) y Γ).count b = 0 := by
    refine haxial y (fun k hk₁ hk₂ hk ↦ ?_) hΓ
    rw [hbμ] at hk
    have hk' : ((t - k : ℤ) : ZMod (L * N)) = 0 := by
      rw [Int.cast_sub]
      linear_combination hk
    rcases le_total 0 (n μ) with h | h
    · rw [min_eq_left h] at hk₁
      rw [max_eq_right h] at hk₂
      exact hcast _ (by omega) (by omega) (by omega) hk'
    · rw [min_eq_right h] at hk₁
      rw [max_eq_left h] at hk₂
      exact hcast _ (by omega) (by omega) (by omega) hk'
  have h₃ : (pathLinks (Pi.single · 1) (y + L • Pi.single μ 1) Γ').count b = 0 := by
    refine haxial _ (fun k hk₁ hk₂ hk ↦ ?_) hΓ'
    rw [hbμ] at hk
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_one] at hk
    have hk' : ((t - L - k : ℤ) : ZMod (L * N)) = 0 := by
      rw [Int.cast_sub, Int.cast_sub, Int.cast_natCast]
      linear_combination hk
    rcases le_total 0 (n μ) with h | h
    · rw [min_eq_left h] at hk₁
      rw [max_eq_right h] at hk₂
      exact hcast _ (by omega) (by omega) (by omega) hk'
    · rw [min_eq_right h] at hk₁
      rw [max_eq_left h] at hk₂
      exact hcast _ (by omega) (by omega) (by omega) hk'
  have h₄ : (pathLinks (Pi.single · 1) y (List.replicate L (μ, true))).count b = 0 := by
    refine List.count_eq_zero.2 fun hb ↦ ?_
    obtain ⟨i, -, hi⟩ := mem_pathLinks_replicate_true.1 hb
    have hs := congrFun (congrArg LatticeLink.site hi) ν
    rw [hbν] at hs
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hνμ, smul_zero, add_zero,
      add_eq_left] at hs
    have hnν' := hn ν
    exact hcast _ hnν (by omega) (by omega) hs
  have h₂ : (pathLinks (Pi.single · 1) x (List.replicate L (μ, true))).count b = 1 := by
    refine List.count_eq_one_of_mem (nodup_pathLinks_replicate_true fun i hi hi₀ h ↦ ?_)
      (mem_pathLinks_replicate_true.2 ⟨j, hjL, rfl⟩)
    have hs := congrFun h μ
    simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, Pi.zero_apply] at hs
    exact hcast i (by omega) (by omega) (by omega) (by exact_mod_cast hs)
  rw [hsplit, h₁, h₂, h₃, h₄]

end Torus

/-! ### The domain of the block average of `SU(2)` fields is of full measure -/

section Null

variable [Fintype ι] [DecidableEq ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The complement of the domain of the double-contour block average is null** for
`SU(2)`-valued fields on the torus `(ℤ/LN)^ι` under the product `ν^L` of any probability `ν` on
`SU(2)` without atoms. Off the domain some loop of the average has the eigenvalue `-1`, that is,
equals `-1`. A loop with a transverse offset traverses some link exactly once
(`exists_count_pathLinks_blockLoopWord_eq_one`), so resampling that link makes the event null
(`pi_pathHolonomy_mem_eq_zero_of_count_eq_one`); a loop along one line is trivial
(`pathHolonomy_blockLoopWord_eq_one`). -/
theorem pi_torusSpecialUnitaryBlockAverageDomain_compl_eq_zero
    (ν : Measure (Matrix.specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    (Measure.pi fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ ν)
      (torusSpecialUnitaryBlockAverageDomain (n := Fin 2) L N)ᶜ = 0 := by
  set S : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
    {h | (h : Matrix (Fin 2) (Fin 2) ℂ) = -1} with hSdef
  have hS : MeasurableSet S := by
    have : MeasurableSingletonClass (Matrix (Fin 2) (Fin 2) ℂ) :=
      inferInstanceAs (MeasurableSingletonClass (Fin 2 → Fin 2 → ℂ))
    exact measurable_subtype_coe (measurableSet_singleton _)
  have hsub (A B : Matrix.specialUnitaryGroup (Fin 2) ℂ) (f : _ → _) (hf : Injective f) :
      ν {g | A * f g * B ∈ S} = 0 := by
    refine Set.Subsingleton.measure_zero (fun g hg g' hg' ↦ hf ?_) ν
    have h : A * f g * B = A * f g' * B := Subtype.ext (hg.trans hg'.symm)
    simpa using h
  have hevent (c : LatticeLink (ι → ZMod N) ι) {n : ι → ℤ} (hn : n ∈ blockOffsets L)
      {Γ Γ' : List (ι × Bool)} (hΓ : Γ ∈ contourFamily n) (hΓ' : Γ' ∈ contourFamily n) :
      (Measure.pi fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ ν)
        {U | pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
          (blockLoopWord L c.dir Γ Γ') ∈ S} = 0 := by
    by_cases h : ∃ κ, κ ≠ c.dir ∧ n κ ≠ 0
    · obtain ⟨κ, hκ, hnκ⟩ := h
      obtain ⟨b, hb⟩ := exists_count_pathLinks_blockLoopWord_eq_one hκ hn hnκ hΓ hΓ'
        (torusBlockCenter L N c.site)
      exact pi_pathHolonomy_mem_eq_zero_of_count_eq_one ν hS
        (fun A B ↦ hsub A B id injective_id) (fun A B ↦ hsub A B _ inv_injective) hb
    · push Not at h
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1 := by
        intro h1
        have := congrFun (congrFun h1 0) 0
        norm_num at this
      simp [hSdef, pathHolonomy_blockLoopWord_eq_one h hΓ hΓ', h1]
  have hcover : (torusSpecialUnitaryBlockAverageDomain (n := Fin 2) L N)ᶜ ⊆
      ⋃ c : LatticeLink (ι → ZMod N) ι, ⋃ n ∈ blockOffsets L, ⋃ Γ ∈ contourFamily n,
        ⋃ Γ' ∈ contourFamily n, {U : LatticeLink (ι → ZMod (L * N)) ι →
          Matrix.specialUnitaryGroup (Fin 2) ℂ | pathHolonomy (Pi.single · 1) U
            (torusBlockCenter L N c.site) (blockLoopWord L c.dir Γ Γ') ∈ S} := by
    intro U hU
    simp only [torusSpecialUnitaryBlockAverageDomain, torusBlockAverageDomain,
      blockAverageDomain, mem_compl_iff, mem_preimage, mem_iInter, mem_ofPred_eq, not_forall,
      exists_prop] at hU
    obtain ⟨c, n, hn, Γ, hΓ, Γ', hΓ', h⟩ := hU
    simp only [mem_iUnion]
    refine ⟨c, n, hn, Γ, hΓ, Γ', hΓ', ?_⟩
    rw [pathHolonomy_toUnitaryField] at h
    exact not_not.1 (mt (Matrix.specialUnitaryGroup.spectrum_subset_slitPlane_iff_fin_two _).2 h)
  exact measure_mono_null hcover (measure_iUnion_null fun c ↦
    measure_iUnion_null fun n ↦ measure_iUnion_null fun hn ↦
      measure_iUnion_null fun Γ ↦ measure_iUnion_null fun hΓ ↦
        measure_iUnion_null fun Γ' ↦ measure_iUnion_null fun hΓ' ↦ hevent c hn hΓ hΓ')

/-- Almost every `SU(2)`-valued field lies in the domain of the double-contour block average,
for the product of an atomless probability on `SU(2)`. -/
theorem ae_mem_torusSpecialUnitaryBlockAverageDomain
    (ν : Measure (Matrix.specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    ∀ᵐ U ∂(Measure.pi fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ ν),
      U ∈ torusSpecialUnitaryBlockAverageDomain (n := Fin 2) L N :=
  mem_ae_iff.2 (pi_torusSpecialUnitaryBlockAverageDomain_compl_eq_zero ν)

/-- **Restricting to the domain of the block average does not change the product measure** of
an atomless probability on `SU(2)`. -/
theorem restrict_torusSpecialUnitaryBlockAverageDomain_pi
    (ν : Measure (Matrix.specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    (Measure.pi fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ ν).restrict
        (torusSpecialUnitaryBlockAverageDomain (n := Fin 2) L N) =
      Measure.pi fun _ ↦ ν :=
  Measure.restrict_eq_self_of_ae_mem (ae_mem_torusSpecialUnitaryBlockAverageDomain ν)

/-- **The block average of `SU(2)` fields is defined almost everywhere for Haar measure**: the
complement of its domain is null for the product of the Haar probability
`Measure.haarMeasure ⊤` of `SU(2)` (`specialUnitaryHaar (Fin 2)`), which has no atoms since
`SU(2)` has no isolated points (`Matrix.specialUnitaryGroup.nhdsNE_one_neBot_fin_two`). -/
theorem pi_haarMeasure_torusSpecialUnitaryBlockAverageDomain_compl_eq_zero :
    (Measure.pi fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ Measure.haarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts (Matrix.specialUnitaryGroup (Fin 2) ℂ)))
      (torusSpecialUnitaryBlockAverageDomain (n := Fin 2) L N)ᶜ = 0 := by
  have : IsProbabilityMeasure (Measure.haarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts (Matrix.specialUnitaryGroup (Fin 2) ℂ))) := by
    refine ⟨?_⟩
    have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)))
    rwa [TopologicalSpace.PositiveCompacts.coe_top] at h
  exact pi_torusSpecialUnitaryBlockAverageDomain_compl_eq_zero _

end Null

end LatticeGauge
