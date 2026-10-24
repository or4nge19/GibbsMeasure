/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabChamberFold
public import GibbsMeasure.Model.AbelianGauge.SlabKernelSteps

/-!
# Thick slabs of the chamber functional: insertions of several steps

The `k + 2` slabs of one step at the times `e i` group into `K + 2` thick slabs of `L + 1`
steps, `k + 2 = (K + 2)(L + 1)`; the step `l` (from the bottom) of the thick slab `J` is the slab
of one step `(L + 1) J + (L - l)` (`thickTimes`, `thickSlab`), and its half-slabs are the
half-slabs `2(L - l)` (upper) and `2(L - l) + 1` (lower) of the thick slab (`thickHalf`,
`thickCut_thickHalf`). With the slab data `D` of a thick slab (`SlabData e' r L`), the chain
matrix of its half-slab blocks (`thickBlock`) and of the crossings between them (`thickCross`)
is the chain matrix of the cycle (`pairBlocks_thickCut_thickHalf`, `pairBlocks_thickCut_cross`),
and the **thick slab integrand** (`thickChamberIntegrand`) carries the Maxwell weights of its
`L + 1` lower slices and of its electric fields, the thick slab fermion matrix
`ExteriorAlgebra.thickSlabMatrix` of the Gaussian of its chain matrix with an insertion `X D` of
the thick slab, and the site-plane weights below it.

With the antiperiodic seam at the last slab of one step, the seam is the closing parity of the
lowest half-slab (`ExteriorAlgebra.thickSlabMatrix_exp_gaussianForm_seam`), which cancels the
closing parity of the cycle when the insertions do not involve the lowest half-slab of a thick
slab. Then the chamber integrand with insertions in the thick slabs is the trace of the thick
slab integrands (`exp_mul_berezin_exp_chamberDirac_mul_thick_eq_trace`, [LP] `eq:slab-trace` for
slabs of several steps): the insertions are arbitrary even elements of the thick slabs, not
products of insertions of their half-slabs.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 `eq:slab-fermion-matrix`, `eq:slab-kernel`, `eq:slab-trace`.
-/

@[expose] public section

open Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge

/-! ### The half-slabs of a thick slab -/

/-- **The half-slab `h` of the step `p` (from the top)** of a thick slab of `L + 1` steps. -/
def thickHalf (L : ℕ) : Fin (L + 1) × Fin 2 ≃ Fin (2 * L + 1 + 1) :=
  finProdFinEquiv.trans (finCongr (by ring))

theorem val_thickHalf {L : ℕ} (p : Fin (L + 1)) (h : Fin 2) :
    (thickHalf L (p, h) : ℕ) = h + 2 * p := by
  simp [thickHalf, finProdFinEquiv_apply_val]

/-- **The times of the thick slabs**: the step `l` (from the bottom) of the thick slab `J` is the
slab of one step `(L + 1) J + (L - l)`. -/
def thickTimes {T : Type*} {k K L : ℕ} (hk : k + 2 = (K + 2) * (L + 1)) (e : Fin (k + 2) ≃ T) :
    Fin (K + 2) × Fin (L + 1) ≃ T :=
  ((Equiv.refl _).prodCongr Fin.revPerm).trans (finProdFinEquiv.trans ((finCongr hk.symm).trans e))

/-- The slab of one step of the step `p` (from the top) of the thick slab `J`. -/
def thickSlab {k K L : ℕ} (hk : k + 2 = (K + 2) * (L + 1)) (J : Fin (K + 2)) (p : Fin (L + 1)) :
    Fin (k + 2) :=
  Fin.cast hk.symm (finProdFinEquiv (J, p))

theorem val_thickSlab {k K L : ℕ} (hk : k + 2 = (K + 2) * (L + 1)) (J : Fin (K + 2))
    (p : Fin (L + 1)) : (thickSlab hk J p : ℕ) = p + (L + 1) * J := by
  simp [thickSlab, finProdFinEquiv_apply_val]

theorem thickTimes_apply {T : Type*} {k K L : ℕ} (hk : k + 2 = (K + 2) * (L + 1))
    (e : Fin (k + 2) ≃ T) (J : Fin (K + 2)) (l : Fin (L + 1)) :
    thickTimes hk e (J, l) = e (thickSlab hk J l.rev) :=
  rfl

/-- **The half-slab `h` of the step `p` of the thick slab `J` among the `2k + 4` half-slabs.** -/
theorem thickCut_thickHalf {k K L : ℕ} (hk : k + 2 = (K + 2) * (L + 1))
    (hk2 : 2 * k + 2 + 2 = (K + 2) * (2 * L + 1 + 1)) (J : Fin (K + 2)) (p : Fin (L + 1))
    (h : Fin 2) : thickCut hk2 J (thickHalf L (p, h)) = pairIndex k (thickSlab hk J p, h) := by
  ext
  rw [val_thickCut, val_thickHalf, val_pairIndex, val_thickSlab]
  ring

/-- Consecutive steps of a thick slab are consecutive slabs of one step. -/
theorem finRotate_thickSlab {k K L : ℕ} (hk : k + 2 = (K + 2) * (L + 1)) (J : Fin (K + 2))
    (p : Fin L) :
    finRotate (k + 2) (thickSlab hk J p.castSucc) = thickSlab hk J p.succ := by
  have hlt : (thickSlab hk J p.castSucc : ℕ) + 1 < k + 2 := by
    rw [val_thickSlab, Fin.val_castSucc, hk]
    have := J.isLt
    nlinarith [p.isLt]
  ext
  rw [finRotate_apply, Fin.val_add_one, ite_eq_right (by
    intro h'
    rw [Fin.ext_iff, Fin.val_last] at h'
    omega), val_thickSlab, val_thickSlab, Fin.val_castSucc, Fin.val_succ]
  ring

/-- The last step of a thick slab is followed by the first step of the next thick slab. -/
theorem finRotate_thickSlab_last {k K L : ℕ} (hk : k + 2 = (K + 2) * (L + 1))
    (J : Fin (K + 2)) :
    finRotate (k + 2) (thickSlab hk J (Fin.last L)) = thickSlab hk (finRotate (K + 2) J) 0 := by
  ext
  rw [finRotate_apply, finRotate_apply, Fin.val_add_one, val_thickSlab (J := J + 1),
    Fin.val_add_one]
  have hJ1 := J.isLt
  have hkv : k + 1 = L + (L + 1) * (K + 1) := by
    have := hk
    rw [Nat.add_mul, Nat.mul_comm] at this
    nlinarith
  by_cases hJ : J = Fin.last (K + 1)
  · subst hJ
    have h1 : thickSlab hk (Fin.last (K + 1)) (Fin.last L) = Fin.last (k + 1) := by
      ext
      rw [val_thickSlab, Fin.val_last, Fin.val_last, Fin.val_last, hkv]
    rw [h1, ite_eq_left rfl, ite_eq_left rfl, Fin.val_zero]
    ring
  · have hJl : (J : ℕ) < K + 1 := by
      rw [Fin.ext_iff, Fin.val_last] at hJ
      omega
    have h1 : thickSlab hk J (Fin.last L) ≠ Fin.last (k + 1) := by
      rw [Ne, Fin.ext_iff, val_thickSlab, Fin.val_last, Fin.val_last, hkv]
      intro h'
      have : (L + 1) * (J : ℕ) < (L + 1) * (K + 1) := Nat.mul_lt_mul_of_pos_left hJl (by omega)
      omega
    rw [ite_eq_right h1, ite_eq_right hJ, val_thickSlab, Fin.val_zero, Fin.val_last]
    ring

theorem two_mul_add_eq_of_eq {k K L : ℕ} (hk : k + 2 = (K + 2) * (L + 1)) :
    2 * k + 2 + 2 = (K + 2) * (2 * L + 1 + 1) := by
  have : 2 * k + 2 + 2 = 2 * (k + 2) := by ring
  rw [this, hk]
  ring

theorem thickSlab_eq_last {k K L : ℕ} (hk : k + 2 = (K + 2) * (L + 1)) (J : Fin (K + 2))
    (p : Fin (L + 1)) :
    thickSlab hk J p = Fin.last (k + 1) ↔ J = Fin.last (K + 1) ∧ p = Fin.last L := by
  have hkv : k + 1 = L + (L + 1) * (K + 1) := by
    have := hk
    rw [Nat.add_mul, Nat.mul_comm] at this
    nlinarith
  rw [Fin.ext_iff, val_thickSlab, Fin.val_last, hkv, Fin.ext_iff, Fin.ext_iff, Fin.val_last,
    Fin.val_last]
  have hp := p.isLt
  have hJ := J.isLt
  constructor
  · intro h
    have hJK : (J : ℕ) = K + 1 := by
      by_contra hne
      have : (J : ℕ) + 1 ≤ K + 1 := by omega
      nlinarith
    refine ⟨hJK, ?_⟩
    rw [hJK] at h
    omega
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y]
  [Fintype T] [Fintype Y] {n : ℕ} (τ : T) (e' : Fin n → Y) {r : ℝ} {s : Type*} [Fintype s]
  [DecidableEq s] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] {L : ℕ}

omit [DecidableEq T] [Fintype T] in
theorem thickTimes_castSucc_add {k K : ℕ} (hk : k + 2 = (K + 2) * (L + 1)) {e : Fin (k + 2) ≃ T}
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) (J : Fin (K + 2)) (l : Fin L) :
    thickTimes hk e (J, l.castSucc) + τ = thickTimes hk e (J, l.succ) := by
  rw [thickTimes_apply, thickTimes_apply, Fin.rev_castSucc, Fin.rev_succ, ←
    finRotate_thickSlab hk J l.rev, he]

omit [DecidableEq T] [Fintype T] in
theorem thickTimes_last_add {k K : ℕ} (hk : k + 2 = (K + 2) * (L + 1)) {e : Fin (k + 2) ≃ T}
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) (J : Fin (K + 2)) :
    thickTimes hk e (finRotate (K + 2) J, Fin.last L) + τ = thickTimes hk e (J, 0) := by
  rw [thickTimes_apply, thickTimes_apply, Fin.rev_last, Fin.rev_zero,
    ← finRotate_thickSlab_last hk J, he]

/-! ### The thick slab integrand of the chamber functional -/

variable (s) in
/-- **The blocks of the half-slabs of a thick slab** with the slab data `D`: the upper half-slab
of the step `l` (from the bottom) carries the adjoint of the spatial block of its upper slice, the
lower half-slab the spatial block of its lower slice. -/
noncomputable def thickBlock (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (bgs : CubicalCell Y (Fin n) 1 → Circle) (D : SlabData e' r L) (b : Fin (2 * L + 1 + 1)) :
    Matrix (SlabIndex s n Y) (SlabIndex s n Y) ℂ :=
  ![(spatialBlock τ e' γ w ρ M (bgs * linkField (D.1 ((thickHalf L).symm b).1.rev.succ)))ᴴ,
    spatialBlock τ e' γ w ρ M (bgs * linkField (D.1 ((thickHalf L).symm b).1.rev.castSucc))]
    ((thickHalf L).symm b).2

variable (s) in
/-- **The crossings after the half-slabs of a thick slab**: after an upper half-slab the
link-plane crossings with the phases of the time links of its step, after a lower half-slab the
site-plane crossings. -/
noncomputable def thickCross (w : Fin (n + 2) → ℝ) (ρ : ℝ) (ev : s → ℝ) (D : SlabData e' r L)
    (b : Fin (2 * L + 1 + 1)) : SlabIndex s n Y ×ₗ Fin 2 → ℂ :=
  ![fun m ↦ (linkWeight w ρ ev m : ℂ) * slabModePhase s (D.2.1 ((thickHalf L).symm b).1.rev) m,
    fun m ↦ (siteWeight w ρ ev m : ℂ)] ((thickHalf L).symm b).2

variable (s) in
/-- **The thick slab integrand of the chamber functional** for slabs of `L + 1` steps
(`SlabData e' r L`): the Maxwell weights of its lower `L + 1` slices and of its electric fields,
times the thick slab fermion matrix of the Gaussian of its chain matrix with the insertion `X D`,
and the site-plane crossing weights below it. -/
noncomputable def thickChamberIntegrand (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (X : SlabData e' r L →
      ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ))
    (D : SlabData e' r L) :
    Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ :=
  (((∏ m : Fin (L + 1), Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 m.castSucc) q ^ 2) / 2)) *
      ∏ l : Fin (L + 1), Real.exp (-(∑ b, D.2.2 l b ^ 2) / 2) : ℝ) : ℂ) •
    (thickSlabMatrix (IsNilpotent.exp (gaussianForm (chainMatrix
        (thickBlock τ e' s γ w ρ M bgs D) (thickCross e' s w ρ ev D))) * X D) *
      fockWeight (fun m ↦ (siteWeight w ρ ev m : ℂ)))

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
theorem lowerBlock_slabBackground_mul (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (x : Configuration (timeSteps τ e') r 1) (t : T) :
    lowerBlock τ e' γ w ρ M (slabBackground bgs t₀ * linkField x) t =
      spatialBlock τ e' γ w ρ M (bgs * linkField (configurationSlice τ e' r 1 t x)) := by
  rw [lowerBlock_eq_spatialBlock]
  congr 1
  funext b
  obtain ⟨⟨y, j⟩, rfl⟩ := linkEquiv.surjective b
  simp only [Pi.mul_apply, spatialCell_linkEquiv, slabBackground_linkEquiv_succ,
    ← linkField_spatialCell]

omit [DecidableEq Y] [Fintype T] [DecidableEq s]
  [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
theorem linkPhase_slabBackground_mul (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (x : Configuration (timeSteps τ e') r 1) (t : T) (m : SlabIndex s n Y ×ₗ Fin 2) :
    linkPhase (slabBackground bgs t₀ * linkField x) t m =
      (if t = t₀ then -1 else 1) * slabModePhase s (temporalPhase τ e' r t x) m := by
  simp only [linkPhase, slabModePhase, Pi.mul_apply, slabBackground_linkEquiv_zero,
    linkField_linkEquiv_zero]
  split_ifs <;> simp

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The blocks of the half-slabs of a thick slab** are the half-slab blocks of the cycle. -/
theorem pairBlocks_thickCut_thickHalf {k K : ℕ} (hk : k + 2 = (K + 2) * (L + 1))
    {e : Fin (k + 2) ≃ T} (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T) (x : Configuration (timeSteps τ e') r 1)
    (J : Fin (K + 2)) (p : Fin (L + 1)) (h : Fin 2) :
    pairBlocks
      (fun i ↦ (lowerBlock τ e' γ w ρ M (slabBackground bgs t₀ * linkField x)
        (e ((finRotate (k + 2)).symm i)))ᴴ)
      (fun i ↦ lowerBlock τ e' γ w ρ M (slabBackground bgs t₀ * linkField x) (e i))
      (thickCut (two_mul_add_eq_of_eq hk) J (thickHalf L (p, h))) =
      thickBlock τ e' s γ w ρ M bgs
        (restrictSlab τ e' r (thickTimes hk e) J (sliceData τ e' r x)) (thickHalf L (p, h)) := by
  have hτ (i : Fin (k + 2)) : e ((finRotate (k + 2)).symm i) = e i + τ := by
    have := he ((finRotate (k + 2)).symm i)
    rwa [Equiv.apply_symm_apply, eq_comm] at this
  rw [thickCut_thickHalf hk]
  fin_cases h
  · simp only [Fin.zero_eta, Fin.isValue, pairBlocks_zero, hτ, lowerBlock_slabBackground_mul,
      thickBlock, Equiv.symm_apply_apply, Matrix.cons_val_zero, restrictSlab, sliceData,
      slabTime_succ (thickTimes_castSucc_add τ hk he), thickTimes_apply, Fin.rev_rev]
  · simp only [Fin.mk_one, Fin.isValue, pairBlocks_one, lowerBlock_slabBackground_mul,
      thickBlock, Equiv.symm_apply_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      restrictSlab, sliceData, slabTime_castSucc, thickTimes_apply, Fin.rev_rev]

theorem thickHalf_last_zero : thickHalf L (Fin.last L, 0) = (Fin.last (2 * L)).castSucc := by
  ext
  rw [val_thickHalf, Fin.val_castSucc, Fin.val_last, Fin.val_last]
  simp

omit [DecidableEq Y] [Fintype T] [DecidableEq s]
  [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The crossings of a thick slab** are the crossings of the cycle; with the antiperiodic seam
at the last slab of one step, the link-plane crossing of the bottom step of the last thick slab
is reversed. -/
theorem pairBlocks_thickCut_cross {k K : ℕ} (hk : k + 2 = (K + 2) * (L + 1))
    {e : Fin (k + 2) ≃ T} (w : Fin (n + 2) → ℝ) (ρ : ℝ) (ev : s → ℝ)
    (bgs : CubicalCell Y (Fin n) 1 → Circle) (x : Configuration (timeSteps τ e') r 1)
    (J : Fin (K + 2)) :
    (fun b ↦ pairBlocks (fun i m ↦ (linkWeight w ρ ev m : ℂ) *
        linkPhase (slabBackground bgs (e (Fin.last (k + 1))) * linkField x) (e i) m)
      (fun _ m ↦ (siteWeight w ρ ev m : ℂ)) (thickCut (two_mul_add_eq_of_eq hk) J b)) =
      if J = Fin.last (K + 1) then
        Function.update (thickCross e' s w ρ ev
          (restrictSlab τ e' r (thickTimes hk e) J (sliceData τ e' r x)))
          (Fin.last (2 * L)).castSucc (-thickCross e' s w ρ ev
            (restrictSlab τ e' r (thickTimes hk e) J (sliceData τ e' r x))
              (Fin.last (2 * L)).castSucc)
      else thickCross e' s w ρ ev
        (restrictSlab τ e' r (thickTimes hk e) J (sliceData τ e' r x)) := by
  funext b
  obtain ⟨⟨p, h⟩, rfl⟩ := (thickHalf L).surjective b
  rw [thickCut_thickHalf hk, ← thickHalf_last_zero]
  have hseam : e (thickSlab hk J p) = e (Fin.last (k + 1)) ↔
      J = Fin.last (K + 1) ∧ p = Fin.last L := by
    rw [e.apply_eq_iff_eq, thickSlab_eq_last]
  fin_cases h
  · simp only [Fin.zero_eta, Fin.isValue, pairBlocks_zero, linkPhase_slabBackground_mul, hseam]
    by_cases hJ : J = Fin.last (K + 1)
    · subst hJ
      by_cases hp : p = Fin.last L
      · subst hp
        funext m
        simp [thickCross, restrictSlab, sliceData, thickTimes_apply]
      · rw [ite_eq_right (fun h' ↦ hp h'.2), ite_eq_left rfl, Function.update_of_ne (fun h' ↦ hp
          (congrArg Prod.fst ((thickHalf L).injective h')))]
        funext m
        simp [thickCross, restrictSlab, sliceData, thickTimes_apply]
    · rw [ite_eq_right (fun h' ↦ hJ h'.1), ite_eq_right hJ]
      funext m
      simp [thickCross, restrictSlab, sliceData, thickTimes_apply]
  · simp only [Fin.mk_one, Fin.isValue, pairBlocks_one]
    have hne : thickHalf L (p, 1) ≠ thickHalf L (Fin.last L, 0) := fun h' ↦ by
      have := congrArg Prod.snd ((thickHalf L).injective h')
      simp at this
    split_ifs with hJ
    · rw [Function.update_of_ne hne]
      funext m
      simp [thickCross]
    · funext m
      simp [thickCross]

/-- **The chamber integrand with insertions in thick slabs as a trace of thick slab integrands**
([LP] `eq:slab-trace` for slabs of several steps): with the antiperiodic seam at the last slab of
one step, the Maxwell weight times the chamber Berezin integral with even insertions `X J` of the
thick slabs, the last of which does not involve its lowest half-slab (`lastSign`), is the trace of
the thick slab integrands `thickChamberIntegrand` at the data of the thick slabs. -/
theorem exp_mul_berezin_exp_chamberDirac_mul_thick_eq_trace {k K : ℕ}
    (hk : k + 2 = (K + 2) * (L + 1)) (e : Fin (k + 2) ≃ T)
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (X : Fin (K + 2) → SlabData e' r L →
      ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ))
    (hX : ∀ J D, X J D ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n Y) ×ₗ Fin 2 → ℂ)))
    (hXs : ∀ D, ExteriorAlgebra.map (pairMap (lastSign ℂ (SlabIndex s n Y) (2 * L))
      (lastSign ℂ (SlabIndex s n Y) (2 * L))) (X (Fin.last (K + 1)) D) = X (Fin.last (K + 1)) D)
    (x : Configuration (timeSteps τ e') r 1) :
    (Real.exp (-(∑ q, fieldStrength (timeSteps τ e') r 1 x q ^ 2) / 2) : ℂ) *
      berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm (chamberDirac (timeHom τ e') γ w
        ρ M (slabBackground bgs (e (Fin.last (k + 1))) * linkField x))) *
        (List.ofFn fun J ↦ ExteriorAlgebra.map (thickSlabEmb τ e ev (two_mul_add_eq_of_eq hk) J)
          (X J (restrictSlab τ e' r (thickTimes hk e) J (sliceData τ e' r x)))).prod) =
      trace (List.ofFn fun J ↦ thickChamberIntegrand τ e' s γ w ρ M ev bgs (X J)
        (restrictSlab τ e' r (thickTimes hk e) J (sliceData τ e' r x))).prod := by
  set D := fun J ↦ restrictSlab τ e' r (thickTimes hk e) J (sliceData τ e' r x)
  rw [berezin_exp_chamberDirac_mul_thick_eq_trace τ e' e w ρ M _ (two_mul_add_eq_of_eq hk) he
    hγ hγγ hγ0 hev _ (fun J ↦ hX J _)]
  have hblock (J : Fin (K + 2)) : (fun b ↦ pairBlocks
      (fun i ↦ (lowerBlock τ e' γ w ρ M (slabBackground bgs (e (Fin.last (k + 1))) * linkField x)
        (e ((finRotate (k + 2)).symm i)))ᴴ)
      (fun i ↦ lowerBlock τ e' γ w ρ M (slabBackground bgs (e (Fin.last (k + 1))) * linkField x)
        (e i)) (thickCut (two_mul_add_eq_of_eq hk) J b)) = thickBlock τ e' s γ w ρ M bgs (D J) := by
    funext b
    obtain ⟨⟨p, h⟩, rfl⟩ := (thickHalf L).surjective b
    exact pairBlocks_thickCut_thickHalf τ e' hk he γ w ρ M bgs _ x J p h
  have hbdry (J : Fin (K + 2)) : pairBlocks (fun i m ↦ (linkWeight w ρ ev m : ℂ) *
        linkPhase (slabBackground bgs (e (Fin.last (k + 1))) * linkField x) (e i) m)
      (fun _ m ↦ (siteWeight w ρ ev m : ℂ))
      (thickCut (two_mul_add_eq_of_eq hk) J (Fin.last (2 * L + 1))) =
        fun m ↦ (siteWeight w ρ ev m : ℂ) := by
    have : Fin.last (2 * L + 1) = thickHalf L (Fin.last L, 1) := by
      ext
      rw [val_thickHalf, Fin.val_last, Fin.val_last]
      simp
      ring
    rw [this, thickCut_thickHalf hk, pairBlocks_one]
  have hfac (J : Fin (K + 2)) :
      thickSlabMatrix (IsNilpotent.exp (gaussianForm (chainMatrix
          (fun b ↦ pairBlocks
            (fun i ↦ (lowerBlock τ e' γ w ρ M
              (slabBackground bgs (e (Fin.last (k + 1))) * linkField x)
              (e ((finRotate (k + 2)).symm i)))ᴴ)
            (fun i ↦ lowerBlock τ e' γ w ρ M
              (slabBackground bgs (e (Fin.last (k + 1))) * linkField x) (e i))
            (thickCut (two_mul_add_eq_of_eq hk) J b))
          (fun b ↦ pairBlocks (fun i m ↦ (linkWeight w ρ ev m : ℂ) *
              linkPhase (slabBackground bgs (e (Fin.last (k + 1))) * linkField x) (e i) m)
            (fun _ m ↦ (siteWeight w ρ ev m : ℂ)) (thickCut (two_mul_add_eq_of_eq hk) J b))))
          * X J (D J)) *
        fockWeight (pairBlocks (fun i m ↦ (linkWeight w ρ ev m : ℂ) *
            linkPhase (slabBackground bgs (e (Fin.last (k + 1))) * linkField x) (e i) m)
          (fun _ m ↦ (siteWeight w ρ ev m : ℂ))
          (thickCut (two_mul_add_eq_of_eq hk) J (Fin.last (2 * L + 1)))) *
        (if J = Fin.last (K + 1) then fockParity else 1) =
      thickSlabMatrix (IsNilpotent.exp (gaussianForm (chainMatrix
        (thickBlock τ e' s γ w ρ M bgs (D J)) (thickCross e' s w ρ ev (D J)))) * X J (D J)) *
        fockWeight (fun m ↦ (siteWeight w ρ ev m : ℂ)) := by
    rw [hblock, hbdry, pairBlocks_thickCut_cross τ e' hk w ρ ev bgs x J]
    split_ifs with hJ
    · rw [thickSlabMatrix_exp_gaussianForm_seam (thickBlock τ e' s γ w ρ M bgs (D J))
        (thickCross e' s w ρ ev (D J)) (X J (D J)), hJ, hXs, ← hJ]
      have hPW := (commute_fockParity_fockWeight (R := ℂ) (κ := SlabIndex s n Y)
        (fun m ↦ (siteWeight w ρ ev m : ℂ))).eq
      generalize thickSlabMatrix (IsNilpotent.exp (gaussianForm (chainMatrix
        (thickBlock τ e' s γ w ρ M bgs (D J)) (thickCross e' s w ρ ev (D J)))) * X J (D J)) = Tm
      calc Tm * fockParity * fockWeight (fun m ↦ (siteWeight w ρ ev m : ℂ)) * fockParity
          = Tm * (fockParity * fockWeight (fun m ↦ (siteWeight w ρ ev m : ℂ))) * fockParity := by
            simp only [Matrix.mul_assoc]
        _ = Tm * fockWeight (fun m ↦ (siteWeight w ρ ev m : ℂ)) * (fockParity * fockParity) := by
            rw [hPW]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [fockParity_mul_self, Matrix.mul_one]
    · rw [Matrix.mul_one]
  rw [show (List.ofFn fun J ↦ _) = List.ofFn fun J ↦ thickSlabMatrix (IsNilpotent.exp
      (gaussianForm (chainMatrix (thickBlock τ e' s γ w ρ M bgs (D J))
        (thickCross e' s w ρ ev (D J)))) * X J (D J)) *
        fockWeight (fun m ↦ (siteWeight w ρ ev m : ℂ)) from
    List.ofFn_inj.2 (funext hfac)]
  simp only [thickChamberIntegrand, List.prod_ofFn_smul, trace_smul, smul_eq_mul]
  congr 1
  have h := exp_neg_sum_sq_fieldStrength_add_eq_prod (τ := τ) (e' := e') (r := r) 0 x
  simp only [Pi.zero_apply, add_zero, spatialSlice, temporalSlice] at h
  rw [h, ← Fintype.prod_equiv (thickTimes hk e) _ _ (fun _ ↦ rfl),
    ← Fintype.prod_equiv (thickTimes hk e) _ _ (fun _ ↦ rfl), Fintype.prod_prod_type,
    Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  push_cast
  refine Finset.prod_congr rfl fun J _ ↦ ?_
  simp only [restrictSlab, sliceData, slabTime_castSucc, temporalSlice]

end AbelianGauge
