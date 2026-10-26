/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalChessboard

/-!
# The chessboard estimate in a diagonal direction: the placed contents

DRAFT HEADER
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Matrix ExteriorAlgebra AffineSignedPerm

namespace AffineSignedPerm

open LatticeGauge AbelianGauge

/-! ### The translation and the reflection of the diagonal slabs -/

section Chessboard

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)]
  {τ σ : Fin (n + 1)} (hτσ : τ ≠ σ) {m : ℕ} [NeZero m]
  (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
  (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
  {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}
  {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

open Classical in
/-- **The reflection of the insertions in the diagonal mirror `ℓ = 0`.** -/
abbrev diagReflectAut : MulAut (ConfigEven s (QuotientAddGroup.mk' Γ) r) :=
  (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.reflectAut hγ hγγ

open Classical in
/-- **The translation of the insertions down by one diagonal slab.** -/
abbrev diagShiftAut (g : ℕ) : MulAut (ConfigEven s (QuotientAddGroup.mk' Γ) r) :=
  (shiftAut (QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g)))⁻¹

omit [NeZero m] [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] in
open Classical in
theorem diagShiftAut_inv_pow (g k : ℕ) :
    (diagShiftAut (s := s) (r := r) (Γ := Γ) (τ := τ) (σ := σ) g)⁻¹ ^ k =
      shiftAut (k • QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g)) := by
  rw [diagShiftAut, inv_inv, shiftAut_pow]

open Classical in
/-- **The reflection of a slab-local insertion of the slab `0` is local in the slab `2N - 1`.** -/
theorem SlabLocal.diagReflectAut {h N : ℕ} (hm : m = N * h) (hN : 0 < N)
    {G : ConfigEven s (QuotientAddGroup.mk' Γ) r} (hG : SlabLocal hdvd s r h 0 G) :
    SlabLocal hdvd s r h (2 * N - 1) (diagReflectAut hτσ hmem hdvd hγ hγγ G) := by
  have h := IsLocalIns.reflectAut (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit
    hγ hγγ hG
  have e : 2 * N - 1 = 2 * N - 1 - 0 := rfl
  rw [e]
  exact h.mono (fun c hc ↦ mem_diagSlabCells_of_reflect hdvd hτσ hmem hm (by omega) hc)
    (fun c hc ↦ mem_diagSlabCells_of_reflect hdvd hτσ hmem hm (by omega) hc)
    (fun x hx ↦ mem_diagSlabSites_of_reflect hdvd hτσ hmem hm (by omega) hx)

omit [NeZero m] [DecidableEq s] in
open Classical in
theorem SlabLocal.of_add {h N : ℕ} (hm : m = N * h) {j : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' Γ) r} (hG : SlabLocal hdvd s r h (j + 2 * N) G) :
    SlabLocal hdvd s r h j G :=
  IsLocalIns.mono (fun _ hc ↦ mem_diagSlabCells_of_add hdvd hm hc)
    (fun _ hc ↦ mem_diagSlabCells_of_add hdvd hm hc)
    (fun _ hx ↦ mem_diagSlabSites_of_add hdvd hm hx) hG

open Classical in
/-- **The placed letters are local in their slab**: the content `Y j` of the slab `0` placed in the
slab `z`, or its reflected copy placed there. -/
theorem slabLocal_slabPlace {g N : ℕ} (hm : m = N * (2 * g)) (hN : 0 < N)
    [NeZero N] {Y : ZMod (2 * N) → ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hY : ∀ j, SlabLocal hdvd s r (2 * g) 0 (Y j)) (z : ZMod (2 * N)) (a : ZMod (2 * N) × Bool) :
    SlabLocal hdvd s r (2 * g) z.val (MeasureTheory.GibbsMeasure.slabPlace
      (diagShiftAut (τ := τ) (σ := σ) g) (diagReflectAut hτσ hmem hdvd hγ hγγ) Y z a) := by
  obtain ⟨j, b⟩ := a
  cases b
  · simp only [MeasureTheory.GibbsMeasure.slabPlace, Bool.false_eq_true, ite_false,
      diagShiftAut_inv_pow]
    have h := (hY j).shiftAut hdvd hτσ z.val
    rw [zero_add] at h
    exact h
  · simp only [MeasureTheory.GibbsMeasure.slabPlace, ite_true, diagShiftAut_inv_pow]
    have h := ((hY j).diagReflectAut hτσ hmem hdvd hγ hγγ hm hN).shiftAut hdvd hτσ (z.val + 1)
    rw [show 2 * N - 1 + (z.val + 1) = z.val + 2 * N by omega] at h
    exact h.of_add hdvd hm

/-! ### The translation invariance of slab-local products -/

omit [NeZero m] in
include hτσ in
open Classical in
/-- **The translation by one diagonal slab leaves the functional of slab-local products
invariant**: the translated diagonal seam is the seam times a level gauge which is a sign on each
open slab, and a sign acts trivially on the even insertions of a slab. -/
theorem chamberFunctional_shiftAut_prod {g N : ℕ} (hm : m = N * (2 * g)) (hg : g < m)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀T : pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
      (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g))) τ₀ =
        τ₀)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (hr : 0 < r) {ι : Type*} (t : Finset ι)
    (y : ι → ConfigEven s (QuotientAddGroup.mk' Γ) r)
    (hy : ∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧ SlabLocal hdvd s r (2 * g) j (y i)) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
        (fun c ↦ (shiftAut (QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g))
          (∏ i ∈ t, y i) c : _)) =
      chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
        (fun c ↦ ((∏ i ∈ t, y i) c : _)) := by
  rw [chamberFunctional_shiftAut γ w ρ M _ hr, pullbackLinkField_mul, hτ₀T,
    show QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g) =
      ((((g : ℤ) • (Pi.single τ 1 - Pi.single σ 1)) : Fin (n + 1) → ℤ) :
        (Fin (n + 1) → ℤ) ⧸ Γ) from rfl,
    pullbackLinkField_translate_diagCoordSeam hdvd hτσ hg, ← mul_assoc,
    chamberFunctional_mul_gaugeLinkField]
  congr 1
  funext c
  rw [Finset.prod_apply]
  refine Finset.prod_induction (fun i ↦ y i c) (fun x ↦ ExteriorAlgebra.map
    (gaugeSubst (s := s) fun z ↦ (diagLevelGauge hdvd (fun l : ZMod (2 * m) ↦
      if 2 * m ≤ l.val + 2 * g then (-1 : Circle) else 1) z.1)⁻¹)
      (x : ExteriorAlgebra ℂ ((((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s) ×ₗ
        Fin 2) → ℂ)) = x) (fun a b ha hb ↦ ?_) ?_ (fun i hi ↦ ?_)
  · change ExteriorAlgebra.map _ (a.1 * b.1) = a.1 * b.1
    rw [map_mul, ha, hb]
  · exact map_one _
  obtain ⟨j, hj, Φ, hΦ, -, hs, he, -⟩ := hy i hi
  rw [hΦ]
  refine map_gaugeSubst_eq_self_of_mem_even (ε := (if j + 1 = 2 * N then -1 else 1)⁻¹)
    (by split_ifs <;> simp) (fun a ha ↦ ?_) (hs _) (he _)
  rw [levelGauge_shift_eq hdvd hm hj ha]

end Chessboard

end AffineSignedPerm
