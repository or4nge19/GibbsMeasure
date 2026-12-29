/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusArray

/-!
# Moving a diagonal seam across a cell wall

The sign gauge supported on the separating wall fixes admissible cell insertions.
Consequently the two adjacent seam positions give the same chamber functional.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge

namespace AbelianGauge

/-- The translation gauge for a shift of minus one is the negative of the level-zero gauge. -/
theorem diagSeamGauge_neg_one_eq_neg {m : ℕ} (hm : 1 ≤ m) (z : ZMod (2 * m)) :
    (if 2 * m ≤ z.val + ((-1 : ℤ) : ZMod (2 * m)).val then (-1 : Circle) else 1) =
      -(if z = 0 then (-1 : Circle) else 1) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have : Fact (1 < 2 * m) := ⟨by omega⟩
  have hv : ((-1 : ℤ) : ZMod (2 * m)).val = 2 * m - 1 := by
    rw [Int.cast_neg, Int.cast_one, ZMod.neg_val, ite_eq_right one_ne_zero, ZMod.val_one]
  rw [hv]
  by_cases h : z = 0
  · rw [h, ZMod.val_zero, zero_add, ite_eq_right (by omega), ite_eq_left rfl, neg_neg]
  · have hz : 0 < z.val := Nat.pos_of_ne_zero fun h' ↦ h ((ZMod.val_eq_zero z).1 h')
    rw [ite_eq_left (by omega), ite_eq_right h]

/-- A shift of minus one moves the diagonal seam by the level-zero sign gauge. -/
theorem pullbackLinkField_translate_diagCoordSeam_neg_one {n : ℕ}
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ : Fin (n + 1)} {m : ℕ}
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (hτσ : τ ≠ σ) (hm : 1 ≤ m)
    {u : Fin (n + 1) → ℤ} (hu : u τ - u σ = -1) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ u)) (diagCoordSeam τ σ hdvd) =
      diagCoordSeam τ σ hdvd * gaugeLinkField (QuotientAddGroup.mk' Γ)
        (diagLevelGauge hdvd fun z ↦ if z = 0 then (-1 : Circle) else 1) := by
  have : NeZero m := ⟨by omega⟩
  rw [pullbackLinkField_translate_diagCoordSeam_eq hdvd hτσ u, hu]
  congr 1
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [gaugeLinkField_linkEquiv, gaugeLinkField_linkEquiv]
  simp only [diagLevelGauge, diagSeamGauge_neg_one_eq_neg hm, inv_neg, neg_mul_neg]

/-- The seams shifted by minus two and minus one differ by the level-one sign gauge. -/
theorem pullbackLinkField_translate_diagCoordSeam_neg_two_eq_neg_one {n : ℕ}
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ : Fin (n + 1)} {m : ℕ}
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (hτσ : τ ≠ σ) (hm : 2 ≤ m)
    {u v : Fin (n + 1) → ℤ} (hu : u τ - u σ = -1) (hv : v τ - v σ = -2) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ v)) (diagCoordSeam τ σ hdvd) =
      pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ u)) (diagCoordSeam τ σ hdvd) *
          gaugeLinkField (QuotientAddGroup.mk' Γ)
            (diagLevelGauge hdvd fun z ↦ if z = 1 then (-1 : Circle) else 1) := by
  rw [← diagCoordSeam_mul_gaugeLinkField_diagSeam hdvd hτσ hm hv,
    pullbackLinkField_translate_diagCoordSeam_neg_one hdvd hτσ (by omega) hu,
    mul_assoc, ← gaugeLinkField_mul]
  congr 2
  funext x
  simp only [Pi.mul_apply, diagLevelGauge]
  have : NeZero (2 * m) := ⟨by omega⟩
  have : Fact (1 < 2 * m) := ⟨by omega⟩
  by_cases h0 : diagCoord τ σ 0 hdvd x = 0
  · simp [h0]
  · by_cases h1 : diagCoord τ σ 0 hdvd x = 1 <;> simp [h0, h1]

/-- Moving the diagonal seam across the wall at height one fixes the functional of an
admissible cell array whose brick spans one height period. -/
theorem chamberFunctional_diagMinus_seam_shift_eq {Γ : AddSubgroup (Fin 3 → ℤ)}
    [Fintype ((Fin 3 → ℤ) ⧸ Γ)] [DecidableEq ((Fin 3 → ℤ) ⧸ Γ)]
    {s : Type*} [Fintype s] [DecidableEq s]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]
    {m H : ℕ} (hm : 2 ≤ m) {N : Fin 3 → ℕ} (hN : (2 * N 0 + 2) * H = 2 * m)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ 0 - γ 1)
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ) {r : ℝ}
    (τ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle)
    {u v : Fin 3 → ℤ} (hu : u 0 - u 1 = -1) (hv : v 0 - v 1 = -2)
    (hτ : pullbackLinkField (LatticeIsometry.translate
      (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ v)) τ =
      pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ u)) τ)
    {O : Fin 3 → ℤ} (hO : O 0 = 2)
    {F : (∀ μ, Fin (2 * N μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
      (pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ v))
        (diagCoordSeam 0 1 hdvd * τ)) r
      (fun q ↦ ((∏ κ, ⟨quotRead (QuotientAddGroup.mk' Γ) r (F κ) q,
        quotRead_mem_even (hF κ) _ q⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ _)) :
          ExteriorAlgebra ℂ _)) =
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
      (pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ u))
        (diagCoordSeam 0 1 hdvd * τ)) r
      (fun q ↦ ((∏ κ, ⟨quotRead (QuotientAddGroup.mk' Γ) r (F κ) q,
        quotRead_mem_even (hF κ) _ q⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ _)) :
          ExteriorAlgebra ℂ _)) := by
  classical
  rw [pullbackLinkField_mul, pullbackLinkField_mul,
    pullbackLinkField_translate_diagCoordSeam_neg_two_eq_neg_one hdvd (by decide) hm hu hv, hτ,
    mul_right_comm]
  refine chamberFunctional_mul_gaugeLinkField_prod_quotRead _ γ w ρ M _ _ hF ?_
  intro κ
  refine ⟨1, one_mul _, fun x hx ↦ ?_⟩
  simp only [diagLevelGauge]
  refine ite_eq_right fun hx1 ↦ ?_
  have hcenter : intVec x.1.1 ∈ realCell diagFrame O (2 * (H : ℤ))
      (fun μ ↦ ((κ μ : ℕ) : ℤ)) := hx fun i ↦ by simp
  have hh := hcenter 0
  rw [realDot_intVec, dotInt_diagFrame_zero, hO] at hh
  have hh' : 2 + 2 * (H : ℤ) * (κ 0 : ℕ) < 2 * (x.1.1 0 - x.1.1 1) ∧
      2 * (x.1.1 0 - x.1.1 1) < 2 + 2 * (H : ℤ) * ((κ 0 : ℕ) + 1) := by
    exact_mod_cast hh
  have hN' : (2 * (N 0 : ℤ) + 2) * (H : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hN
  have hk : ((κ 0 : ℕ) : ℤ) + 1 ≤ 2 * (N 0 : ℤ) + 2 := by
    have := (κ 0).isLt
    omega
  have hmul := mul_le_mul_of_nonneg_left hk (show 0 ≤ (H : ℤ) by omega)
  have hb : 1 < x.1.1 0 - x.1.1 1 ∧ x.1.1 0 - x.1.1 1 < 2 * (m : ℤ) + 1 := by
    have : 0 ≤ (H : ℤ) * ((κ 0 : ℕ) : ℤ) := mul_nonneg (by omega) (by omega)
    constructor <;> nlinarith [hh'.1, hh'.2]
  have hd : (2 * m : ℤ) ∣ x.1.1 0 - x.1.1 1 - 1 := by
    change ((2 * m : ℕ) : ℤ) ∣ _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [QuotientAddGroup.mk'_apply, diagCoord_mk, sub_zero] at hx1
    push_cast at hx1
    exact sub_eq_zero.2 hx1
  have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) hd
  omega

open Classical in
/-- Reflection across the middle wall carries the second half-array to the first half-array
of the reflected family. The enumeration is reversed along the normal direction. -/
theorem diagReflectAutAt_prod_halfLayer_one {a p c H : ℕ} [NeZero a]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (p : ℤ) (c : ℤ))]
    {s : Type*} [Fintype s] [DecidableEq s]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]
    {r : ℝ} (hr : r ≠ 0) {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    {N : Fin 3 → ℕ} {O : Fin 3 → ℤ} {k : ℤ}
    {F : (∀ μ, Fin (2 * N μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
    let F' := fun κ ↦ obsReflect (ofIsometry (Equiv.swap (0 : Fin 3) 1) 1
      (k • (Pi.single 0 1 - Pi.single 1 1))) (spinMatrix γ (unitNormal diagMinusNormal))
      (F (Function.update κ 0 (κ 0).rev))
    diagReflectAutAt (Γ := diagTorus (a : ℤ) (p : ℤ) (c : ℤ)) (m := a) (by decide)
      (smul_diagonal_mem_diagTorus a p c)
      (dvd_sub_of_mem_diagTorus a p c) (r := r) hγ hγγ k
      (∏ x : Fin (N 0 + 1) × (∀ i : Fin 2, Fin (2 * N ((0 : Fin 3).succAbove i) + 2)),
        (fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ))) r
          (F (Fin.insertNth 0 (halfLayer 1 x.1) x.2)) q, quotRead_mem_even (hF _) _ q⟩ :
        ConfigEven s (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ))) r)) =
      ∏ x : Fin (N 0 + 1) × (∀ i : Fin 2, Fin (2 * N ((0 : Fin 3).succAbove i) + 2)),
        (fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ))) r
          (F' (Fin.insertNth 0 (halfLayer 0 x.1) x.2)) q,
          quotRead_mem_even (obsReflect_mem_admissible (hF _) _ _) _ q⟩ :
          ConfigEven s (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ))) r) := by
  dsimp only
  rw [diagReflectAutAt_prod_quotRead hγ hγγ hr k Finset.univ (fun _ ↦ hF _)]
  refine Fintype.prod_equiv (Fin.revPerm.prodCongr (Equiv.refl _)) _ _ fun x ↦ ?_
  funext q
  apply Subtype.ext
  change _ = quotRead _ r (obsReflect _ _ (F (Function.update (Fin.insertNth 0
    (halfLayer 0 x.1.rev) x.2 : ∀ μ, Fin (2 * N μ + 2)) 0
    ((Fin.insertNth 0 (halfLayer 0 x.1.rev) x.2 : ∀ μ, Fin (2 * N μ + 2)) 0).rev))) q
  rw [update_insertNth_halfLayer_zero_rev]

open Classical in
/-- The two folded half-arrays have the same functional at the adjacent diagonal seam
positions. This applies to both wall kinds used in the diagonal chessboard estimate. -/
theorem chamberFunctional_diagTorusPrime_fold_seam_shift_eq {m H : ℕ} (hm : 2 ≤ m) [NeZero m]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))]
    {s : Type*} [Fintype s] [DecidableEq s]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]
    (r : ℝ) (hr : 0 < r) {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (w : Fin 4 → ℝ) (ρ M : ℝ) {N : Fin 3 → ℕ}
    (hN : (2 * N 0 + 2) * H = 2 * m) {O : Fin 3 → ℤ} (hO : O 0 = 2) {k : ℤ}
    (hk : 2 * k = O 0 + 2 * (H : ℤ) * (N 0 + 1))
    {F : (∀ μ, Fin (2 * N μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    (G : Fin 2 → ConfigEven s (QuotientAddGroup.mk' (diagTorus (m : ℤ)
      ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ l, G l = ∏ x : Fin (N 0 + 1) × (∀ i : Fin 2,
      Fin (2 * N ((0 : Fin 3).succAbove i) + 2)),
        (fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ))) r (F (Fin.insertNth 0 (halfLayer l x.1) x.2)) q,
          quotRead_mem_even (hF _) _ q⟩ : ConfigEven s (QuotientAddGroup.mk'
            (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r)) (l : Fin 2) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ))) γ w ρ M
      (pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) (QuotientAddGroup.mk'
            (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) ![-1, 1, 0]))
        (diagTorusBackground m (2 * m) (2 * m) 1 0 1)) r
      (fun q ↦ ((G l * diagReflectAutAt (m := m) (by decide)
        (smul_diagonal_mem_diagTorus m (2 * m) (2 * m))
        (dvd_sub_of_mem_diagTorus m (2 * m) (2 * m)) (r := r) hγ hγγ k (G l)) q : _)) =
    chamberFunctional (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ))) γ w ρ M
      (pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) (QuotientAddGroup.mk'
            (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) ![0, 1, 0]))
        (diagTorusBackground m (2 * m) (2 * m) 1 0 1)) r
      (fun q ↦ ((G l * diagReflectAutAt (m := m) (by decide)
        (smul_diagonal_mem_diagTorus m (2 * m) (2 * m))
        (dvd_sub_of_mem_diagTorus m (2 * m) (2 * m)) (r := r) hγ hγγ k (G l)) q : _)) := by
  classical
  let Θ : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus (m : ℤ)
      ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r) :=
    diagReflectAutAt (Γ := diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) (m := m) (by decide)
    (smul_diagonal_mem_diagTorus m (2 * m) (2 * m))
    (dvd_sub_of_mem_diagTorus m (2 * m) (2 * m)) (r := r) hγ hγγ k
  let Z := fun (u : Fin 3 → ℤ) (Y : ConfigEven s (QuotientAddGroup.mk' (diagTorus (m : ℤ)
    ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r) ↦
    chamberFunctional (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ))) γ w ρ M
      (pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) (QuotientAddGroup.mk'
            (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) u))
        (diagTorusBackground m (2 * m) (2 * m) 1 0 1)) r
      (fun q ↦ (Y q : ExteriorAlgebra ℂ _))
  let half (F : (∀ μ, Fin (2 * N μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ))
    (hF : ∀ κ, F κ ∈ admissible s r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ))) (l : Fin 2) :
      ConfigEven s (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ))) r :=
    ∏ x : Fin (N 0 + 1) × (∀ i : Fin 2, Fin (2 * N ((0 : Fin 3).succAbove i) + 2)),
      fun q ↦ (⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ))) r (F (Fin.insertNth 0 (halfLayer l x.1) x.2)) q,
        quotRead_mem_even (hF _) _ q⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ _))
  have first (F : (∀ μ, Fin (2 * N μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ))
      (hF : ∀ κ, F κ ∈ admissible s r ⊥
        (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
      (Y : ConfigEven s (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ))) r) (hY : Y = half F hF 0) :
      Z ![-1, 1, 0] (Y * Θ Y) =
        Z ![0, 1, 0] (Y * Θ Y) := by
    rw [hY]
    dsimp only [half, Θ, Z]
    rw [mul_diagReflectAutAt_eq_prod_diagMinusFold hγ hγγ hr.ne' hk hF]
    have hbg : diagTorusBackground m (2 * m) (2 * m) 1 0 1 =
        diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus m (2 * m) (2 * m)) *
          axisCoordSeam 2 (dvd_two_of_mem_diagTorus m (2 * m) (2 * m)) := by
      simp only [diagTorusBackground, zpow_one, zpow_zero, mul_one]
    rw [hbg]
    simp only [Finset.prod_apply]
    exact chamberFunctional_diagMinus_seam_shift_eq
        (Γ := diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
        (s := s) (r := r) (N := N) hm hN
        (dvd_sub_of_mem_diagTorus m (2 * m) (2 * m)) γ w ρ M
        (axisCoordSeam 2 (dvd_two_of_mem_diagTorus m (2 * m) (2 * m)))
        (u := ![0, 1, 0]) (v := ![-1, 1, 0]) rfl rfl
        (by rw [pullbackLinkField_translate_axisCoordSeam_of_eq_zero _ rfl,
          pullbackLinkField_translate_axisCoordSeam_of_eq_zero _ rfl]) hO
        (ite_mem_admissible_diagMinusFold hk hF
          (spinMatrix γ (unitNormal diagMinusNormal)))
  simp only [hG]
  change Z _ (half F hF l * Θ (half F hF l)) = Z _ (half F hF l * Θ (half F hF l))
  fin_cases l
  · exact first F hF _ rfl
  · let F' := fun κ ↦ obsReflect (ofIsometry (Equiv.swap (0 : Fin 3) 1) 1
      (k • (Pi.single 0 1 - Pi.single 1 1))) (spinMatrix γ (unitNormal diagMinusNormal))
      (F (Function.update κ 0 (κ 0).rev))
    have hF' := obsReflect_update_rev_mem_admissible_diagMinus hk hF
      (spinMatrix γ (unitNormal diagMinusNormal))
    have hY : Θ (half F hF 1) = half F' hF' 0 :=
      diagReflectAutAt_prod_halfLayer_one hr.ne' hγ hγγ hF
    have hi : Θ (Θ (half F hF 1)) = half F hF 1 := by
      rw [← MulAut.mul_apply, LatticeReflection.reflectAut_mul_self _ (ChamberSplit.normal_dvd _)
        hγ hγγ, MulAut.one_apply]
    have key := first F' hF' _ rfl
    rw [← hY, hi, mul_comm (Θ (half F hF 1)) (half F hF 1)] at key
    exact key

end AbelianGauge
