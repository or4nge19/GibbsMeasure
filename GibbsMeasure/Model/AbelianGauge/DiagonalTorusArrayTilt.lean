/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ArrayTiltCoarseCells
public import GibbsMeasure.Model.AbelianGauge.ArrayTiltDenominator
public import GibbsMeasure.Model.ChamberDirac.FreePressureError
public import GibbsMeasure.Model.AbelianGauge.BosonicInsertion
public import GibbsMeasure.Model.AbelianGauge.DiagonalTorusChessboard
public import GibbsMeasure.Model.AbelianGauge.TranslationGauge

/-!
# The array tilt on the frame of the diagonal torus

The whole-torus array tilt `V = ∑_{[g]} O ∘ g*` of a real trigonometric polynomial `O` living in
the base cell of the diagonal cell structure `(diagFrame, A, 2h)` on `D(a, b, 2m)`
([LP1, eq:slab-two-arrays]) is the product of its coarse contents over the open cells of the frame
of `DiagonalTorusChessboard` (walls `ℓ_± ∈ Hℤ`, `x₂ ∈ Hℤ - ½` at the coarse width `H = kh`, or
`ℓ₋ ∈ Hℤ - 1` for the frame `oddMinus`), and these contents are carried into each other by the
moves of the frame. With the chessboard estimate of the frame this gives
eq:diag-amplified-power (CoordinateAmplifiedPower) for the tilted functional of the array tilt.

* `CubicalCochain.pullback_eq_torusPull`, `CubicalCochain.pullback_pullback_eq_torusPull`: a
  cubical map of the torus induced by an affine signed permutation, alone or read through a lattice
  isometry, pulls the torus fields back like the permutation (`torusPull`).
* `AbelianGauge.shiftAut_bosonIns_eq_torusPull`, `reflectAut_bosonIns_eq_torusPull`,
  `antidiagReflectAut_bosonIns`: the frame moves act on bosonic insertions by the torus pullbacks
  of the translations `T_v` and of the reflections `x ↦ (x₁, x₀, x₂)` (or
  `x ↦ (x₁ - 1, x₀ + 1, x₂)`, the wall `ℓ₋ = -1` of the frame `oddMinus`), `x ↦ (-x₁, -x₀, x₂)`,
  `x ↦ (x₀, x₁, -1 - x₂)`, wall elements of the cell structure with `A ≡ (0, 0, -1)` (or
  `(-2, 0, -1)`, `oddMinus`) `mod 2h` (LP1's `c₃ ∈ ℤ + ½`).
* `AbelianGauge.torusCell_mem_diagTorusCellCells`: the torus image of an open coarse cell of
  `(diagFrame, (0, 0, -1), 2H)` is the open cell of the frame.
* `AbelianGauge.diagArrayCell`: the coarse content `exp(t ∑_{[g] in κ} O ∘ g*)` as a bosonic
  insertion, at the frame `(0, 0, -½)` or, `oddMinus`, `(-1, 0, -½)`; the reflections of the frame
  move the contents (`diagTorusFrameReflect_diagArrayCell`), and their product is `e^{tV}`
  (`prod_diagArrayCell`).
* eq:diag-amplified-power itself (QED3.tex 31a47c5:3331–3345) is proved at the source's class,
  for both frames, by `norm_chamberFunctional_arrayTilt_quotRead_div_pow_le`
  (CoordinateAmplifiedPower), with the locality of the contents
  `diagTorusCellLocalOfWidth_diagArrayCell` and the translations `shiftAut_diagArrayCell` there.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.1 (eq:slab-two-arrays), §8.3 (eq:diag-coarse-widths, thm:diag-amplification,
  eq:diag-amplified-power).
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Matrix ExteriorAlgebra AffineSignedPerm RandomField

/-! ### Torus pullbacks by affine signed permutations -/

namespace CubicalCochain

variable {ι : Type*} [LinearOrder ι] {Γ Γ' : AddSubgroup (ι → ℤ)}

/-- **A cubical map of the torus induced by an affine signed permutation pulls back like it.** -/
theorem pullback_eq_torusPull (g : AffineSignedPerm ι) (hg : ∀ v ∈ Γ, g.right • v ∈ Γ)
    {φ : (ι → ℤ) ⧸ Γ → (ι → ℤ) ⧸ Γ}
    (hφ : ∀ y : ι → ℤ, φ y = ((g • y : ι → ℤ) : (ι → ℤ) ⧸ Γ)) {σ : ι ≃ ι} {s : ι → ℤˣ}
    (hσ : σ = dirs g) (hs : s = signs g) (k : ℕ) (u : CubicalCell ((ι → ℤ) ⧸ Γ) ι k → ℝ) :
    pullback φ σ s (fun i ↦ QuotientAddGroup.mk' Γ (Pi.single i 1)) k u =
      torusPull Γ g hg k u := by
  subst hσ hs
  obtain rfl : φ = torusMap Γ g hg :=
    funext fun x ↦ QuotientAddGroup.induction_on x fun y ↦ (hφ y).trans (torusMap_mk Γ g hg y).symm
  rfl

/-- **A cubical map read through a lattice isometry `R` pulls back like an affine signed
permutation `g`** when `ψ ∘ R = R ∘ g` with the matching directions and signs. -/
theorem pullback_pullback_eq_torusPull
    (R : LatticeIsometry (fun i ↦ QuotientAddGroup.mk' Γ (Pi.single i 1))
      (fun i ↦ QuotientAddGroup.mk' Γ' (Pi.single i 1)))
    {ψ : (ι → ℤ) ⧸ Γ' → (ι → ℤ) ⧸ Γ'} {σ : ι ≃ ι} {s : ι → ℤˣ}
    (hψ : ∀ y i, ψ (y + QuotientAddGroup.mk' Γ' (Pi.single i 1)) =
      ψ y + (s i : ℤ) • QuotientAddGroup.mk' Γ' (Pi.single (σ i) 1))
    (g : AffineSignedPerm ι) (hg : ∀ v ∈ Γ, g.right • v ∈ Γ)
    (hφ : ∀ y : ι → ℤ, ψ (R.toFun y) = R.toFun ((g • y : ι → ℤ) : (ι → ℤ) ⧸ Γ))
    (hσ : R.dirs.trans σ = (dirs g).trans R.dirs)
    (hs : ∀ i, R.sign i * s (R.dirs i) = signs g i * R.sign (dirs g i)) (k : ℕ)
    (G : CubicalCell ((ι → ℤ) ⧸ Γ') ι k → ℝ) :
    pullback R.toFun R.dirs R.sign (fun i ↦ QuotientAddGroup.mk' Γ' (Pi.single i 1)) k
        (pullback ψ σ s (fun i ↦ QuotientAddGroup.mk' Γ' (Pi.single i 1)) k G) =
      torusPull Γ g hg k
        (pullback R.toFun R.dirs R.sign (fun i ↦ QuotientAddGroup.mk' Γ' (Pi.single i 1)) k G) := by
  have hmap : ψ ∘ R.toFun = R.toFun ∘ torusMap Γ g hg :=
    funext fun x ↦ QuotientAddGroup.induction_on x fun y ↦ hφ y
  rw [pullback_pullback hψ, torusPull, pullback_pullback (e' := torusStep Γ) R.map_add_step, hmap,
    hσ, show (fun i ↦ R.sign i * s (R.dirs i)) = fun i ↦ signs g i * R.sign (dirs g i) from
      funext hs]

end CubicalCochain

namespace AbelianGauge

open LatticeGauge

/-! ### The frame moves on bosonic insertions -/

section Bosonic

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)]
  {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}

omit [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] in
open Classical in
/-- **A translation acts on bosonic insertions by the torus pullback of the translation.** -/
theorem shiftAut_bosonIns_eq_torusPull (v : Fin (n + 1) → ℤ)
    (f : (CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 2 → ℝ) → ℂ) :
    shiftAut (QuotientAddGroup.mk' Γ v) (bosonIns s (QuotientAddGroup.mk' Γ) r f) =
      bosonIns s (QuotientAddGroup.mk' Γ) r (fun F ↦ f (torusPull Γ (translation v)
        (fun w hw ↦ by rwa [translation_right, one_smul]) 2 F)) := by
  rw [shiftAut_bosonIns]
  congr 1
  funext F
  congr 1
  refine pullback_eq_torusPull _ _ (fun y ↦ ?_) (dirs_translation v).symm
    (signs_translation v).symm 2 F
  change (y : (Fin (n + 1) → ℤ) ⧸ Γ) + QuotientAddGroup.mk' Γ v = _
  rw [translation, ofIsometry_smul, isometry_apply, QuotientAddGroup.mk'_apply,
    ← QuotientAddGroup.mk_add]
  congr 1
  funext i
  simp [signedPerm_apply]

omit [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] in
open Classical in
/-- **A reflection acts on real bosonic insertions by the torus pullback of the reflection.** -/
theorem reflectAut_bosonIns_eq_torusPull
    (θ : LatticeReflection fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) {m : Fin (n + 1) → ℤ}
    (hm : m ⬝ᵥ m ∣ 2) {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (g : AffineSignedPerm (Fin (n + 1))) (hg : ∀ v ∈ Γ, g.right • v ∈ Γ)
    (hφ : ∀ y : Fin (n + 1) → ℤ,
      θ.toFun y = ((g • y : Fin (n + 1) → ℤ) : (Fin (n + 1) → ℤ) ⧸ Γ))
    (hσ : θ.dirs = dirs g) (hsg : θ.sign = signs g)
    (f : (CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 2 → ℝ) → ℂ)
    (hf : ∀ F, starRingEnd ℂ (f F) = f F) :
    θ.reflectAut hm (r := r) hγ hγγ (bosonIns s (QuotientAddGroup.mk' Γ) r f) =
      bosonIns s (QuotientAddGroup.mk' Γ) r (fun F ↦ f (torusPull Γ g hg 2 F)) := by
  rw [reflectAut_bosonIns]
  congr 1
  funext F
  rw [hf]
  congr 1
  exact pullback_eq_torusPull g hg hφ hσ hsg 2 F

end Bosonic

section QuarterTurn

variable (a b c : ℕ) {s : Type*} [Fintype s] [DecidableEq s] {γ : Fin 3 → Matrix s s ℂ}
  (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b c)] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a c)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b c) × SignedPerm (Fin 3)) × s)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a c) × SignedPerm (Fin 3)) × s)] (r : ℝ)

/-- **The reflection in the antidiagonal mirror `ℓ₊ = 0`**: `x ↦ (-x₁, -x₀, x₂)`. -/
abbrev antidiagReflection : AffineSignedPerm (Fin 3) :=
  ofIsometry (Equiv.swap 0 1) (fun i ↦ if i = 0 ∨ i = 1 then -1 else 1)
    (Pi.single 0 0 + Pi.single 1 0)

omit [Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a c)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a c) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The reflection in the antidiagonal mirror acts on real bosonic insertions** by the torus
pullback of `x ↦ (-x₁, -x₀, x₂)`. -/
theorem antidiagReflectAut_bosonIns [NeZero b]
    (hg : ∀ v ∈ diagTorus a b c, antidiagReflection.right • v ∈ diagTorus a b c)
    (f : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) 2 → ℝ) → ℂ)
    (hf : ∀ F, starRingEnd ℂ (f F) = f F) :
    antidiagReflectAut a b c s hγ hγγ r
        (bosonIns s (QuotientAddGroup.mk' (diagTorus a b c)) r f) =
      bosonIns s (QuotientAddGroup.mk' (diagTorus a b c)) r
        (fun F ↦ f (torusPull (diagTorus a b c) antidiagReflection hg 2 F)) := by
  let _ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a c) := Fintype.ofEquiv _ (quarterTurn a b c).toEquiv
  let _ : LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a c) × SignedPerm (Fin 3)) × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  rw [antidiagReflectAut_eq_mulAutConj, MeasureTheory.GibbsMeasure.mulAutConj_apply, quarterTurnIns,
    MulEquiv.trans_apply, gaugeAut_bosonIns, isometryIns_bosonIns, reflectAut_bosonIns,
    MulEquiv.symm_trans_apply,
    isometryIns_symm_bosonIns, gaugeAut_symm_bosonIns]
  congr 1
  funext F
  rw [hf]
  congr 1
  rw [pullback_pullback_eq_torusPull (quarterTurn a b c)
    (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) b (smul_diagonal_mem_diagTorus b a c)
      (dvd_sub_of_mem_diagTorus b a c) 0).toChamberSplit.refl.map_add_step _ hg ?_ ?_ ?_ 2]
  · congr 1
    exact ((quarterTurn a b c).pullbackEquiv ℝ 2).apply_symm_apply F
  · intro y
    rw [quarterTurn_mk, quarterTurn_mk]
    change diagRefl (0 : Fin 3) 1 0 _ ((_ : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ diagTorus b a c) = _
    rw [diagRefl_mk, ofIsometry_smul, isometry_apply]
    congr 1
    funext i
    fin_cases i <;> simp [signedPerm_apply, Equiv.swap_apply_def]
  · rfl
  · intro i
    change (quarterTurn a b c).sign i * 1 = _
    rw [signs_ofIsometry, dirs_ofIsometry]
    fin_cases i <;> simp [Equiv.swap_apply_def]

end QuarterTurn

/-! ### The open coarse cells of the diagonal cell structure on the frame -/

section Cells

variable {k : ℕ}

theorem cellMin_diagFrame_zero (c : CubicalCell (Fin 3 → ℤ) (Fin 3) k) :
    cellMin (diagFrame 0) c =
      c.site 0 - c.site 1 - if (1 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0 := by
  have h : ∀ i, min 0 (diagFrame 0 i) = if i = 1 then -1 else 0 := by
    intro i
    fin_cases i <;> simp [diagFrame, diagonalNormal]
  rw [cellMin, Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_ite_eq',
    show ∑ i, diagFrame 0 i * c.site i = c.site 0 - c.site 1 from dotInt_diagFrame_zero c.site]
  split_ifs <;> ring

theorem cellMax_diagFrame_zero (c : CubicalCell (Fin 3 → ℤ) (Fin 3) k) :
    cellMax (diagFrame 0) c =
      c.site 0 - c.site 1 + if (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0 := by
  have h : ∀ i, max 0 (diagFrame 0 i) = if i = 0 then 1 else 0 := by
    intro i
    fin_cases i <;> simp [diagFrame, diagonalNormal]
  rw [cellMax, Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_ite_eq',
    show ∑ i, diagFrame 0 i * c.site i = c.site 0 - c.site 1 from dotInt_diagFrame_zero c.site]

theorem cellMin_diagFrame_one (c : CubicalCell (Fin 3 → ℤ) (Fin 3) k) :
    cellMin (diagFrame 1) c = c.site 0 + c.site 1 := by
  have h : ∀ i, min 0 (diagFrame 1 i) = 0 := by
    intro i
    fin_cases i <;> simp [diagFrame, antidiagonalNormal]
  rw [cellMin, Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_const_zero, add_zero,
    show ∑ i, diagFrame 1 i * c.site i = c.site 0 + c.site 1 from dotInt_diagFrame_one c.site]

theorem cellMax_diagFrame_one (c : CubicalCell (Fin 3 → ℤ) (Fin 3) k) :
    cellMax (diagFrame 1) c = c.site 0 + c.site 1 +
      (if (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0) +
        if (1 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0 := by
  have h : ∀ i, max 0 (diagFrame 1 i) = (if i = 0 then 1 else 0) + if i = 1 then 1 else 0 := by
    intro i
    fin_cases i <;> simp [diagFrame, antidiagonalNormal]
  rw [cellMax, Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq',
    show ∑ i, diagFrame 1 i * c.site i = c.site 0 + c.site 1 from dotInt_diagFrame_one c.site]
  ring

theorem cellMin_diagFrame_two (c : CubicalCell (Fin 3 → ℤ) (Fin 3) k) :
    cellMin (diagFrame 2) c = c.site 2 := by
  have h : ∀ i, min 0 (diagFrame 2 i) = 0 := by
    intro i
    fin_cases i <;> simp [diagFrame]
  rw [cellMin, Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_const_zero, add_zero,
    show ∑ i, diagFrame 2 i * c.site i = c.site 2 from dotInt_diagFrame_two c.site]

theorem cellMax_diagFrame_two (c : CubicalCell (Fin 3 → ℤ) (Fin 3) k) :
    cellMax (diagFrame 2) c =
      c.site 2 + if (2 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0 := by
  have h : ∀ i, max 0 (diagFrame 2 i) = if i = 2 then 1 else 0 := by
    intro i
    fin_cases i <;> simp [diagFrame]
  rw [cellMax, Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_ite_eq',
    show ∑ i, diagFrame 2 i * c.site i = c.site 2 from dotInt_diagFrame_two c.site]

/-- An indicator `[p] ∈ {0, 1}`, read in `ℕ` and in `ℤ`. -/
theorem exists_ite_eq (p : Prop) [Decidable p] :
    ∃ e : ℕ, e ≤ 1 ∧ (if p then (1 : ℕ) else 0) = e ∧ (if p then (1 : ℤ) else 0) = e := by
  split_ifs
  · exact ⟨1, le_rfl, rfl, rfl⟩
  · exact ⟨0, zero_le_one, rfl, rfl⟩

theorem dvd_sub_of_intCast_eq_natCast {N : ℕ} {κ : ℤ} {j : ℕ}
    (hj : ((κ : ℤ) : ZMod (2 * N)) = (j : ZMod (2 * N))) : ((2 * N : ℕ) : ℤ) ∣ κ - j := by
  rw [← Int.cast_natCast] at hj
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hj.symm

/-- **The torus image of an open coarse slab in the direction `ℓ₋`** is the open diagonal slab of
the frame. -/
theorem torusCell_mem_diagSlabCells {a b C H N : ℕ} (ha : a = N * H) {κ : ℤ} {j : ℕ}
    (hj : ((κ : ℤ) : ZMod (2 * N)) = (j : ZMod (2 * N))) {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hc : c ∈ slabCells (diagFrame 0) (2 * H * κ) (2 * H * (κ + 1)) k) :
    torusCell (QuotientAddGroup.mk' (diagTorus a b C)) k c ∈
      diagSlabCells (dvd_sub_of_mem_diagTorus a b C) H j := by
  obtain ⟨h1, h2⟩ := hc
  rw [cellMin_diagFrame_zero] at h1
  rw [cellMax_diagFrame_zero] at h2
  obtain ⟨t, ht⟩ := dvd_sub_of_intCast_eq_natCast hj
  push_cast at ht
  obtain ⟨e0, he0, he0n, he0z⟩ := exists_ite_eq ((0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)))
  obtain ⟨e1, he1, he1n, he1z⟩ := exists_ite_eq ((1 : Fin 3) ∈ (c.dirs : Finset (Fin 3)))
  rw [he1z] at h1
  rw [he0z] at h2
  have hx : (1 : ℤ) ≤ c.site 0 - c.site 1 - e1 - H * κ := by nlinarith
  have hy : c.site 0 - c.site 1 + e0 + 1 ≤ H * κ + H := by nlinarith
  refine ⟨(c.site 0 - c.site 1 - e1 - H * κ).toNat, ?_, ?_, ?_⟩
  · omega
  · change _ + (if (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0) +
      (if (1 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0) + 1 ≤ H
    rw [he0n, he1n]
    omega
  · change diagCoord 0 1 0 _ ((c.site : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ diagTorus a b C) =
      ((j * H + (c.site 0 - c.site 1 - e1 - H * κ).toNat +
        (if (1 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0) : ℕ) : ZMod (2 * a))
    rw [diagCoord_mk, he1n, ← Int.cast_natCast (R := ZMod (2 * a)),
      ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨-t, ?_⟩
    have hnn : 0 ≤ c.site 0 - c.site 1 - e1 - H * κ := by omega
    rw [ha]
    push_cast [Int.toNat_of_nonneg hnn]
    linear_combination (-(H : ℤ)) * ht

/-- **The torus image of an open coarse slab in the direction `ℓ₊`** is the open antidiagonal
slab of the frame. -/
theorem torusCell_mem_antidiagSlabCells {a b C H N : ℕ} (hb : b = N * H) {κ : ℤ} {j : ℕ}
    (hj : ((κ : ℤ) : ZMod (2 * N)) = (j : ZMod (2 * N))) {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hc : c ∈ slabCells (diagFrame 1) (2 * H * κ) (2 * H * (κ + 1)) k) :
    torusCell (QuotientAddGroup.mk' (diagTorus a b C)) k c ∈
      antidiagSlabCells (dvd_add_of_mem_diagTorus a b C) H j := by
  obtain ⟨h1, h2⟩ := hc
  rw [cellMin_diagFrame_one] at h1
  rw [cellMax_diagFrame_one] at h2
  obtain ⟨t, ht⟩ := dvd_sub_of_intCast_eq_natCast hj
  push_cast at ht
  obtain ⟨e0, he0, he0n, he0z⟩ := exists_ite_eq ((0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)))
  obtain ⟨e1, he1, he1n, he1z⟩ := exists_ite_eq ((1 : Fin 3) ∈ (c.dirs : Finset (Fin 3)))
  rw [he0z, he1z] at h2
  have hx : (1 : ℤ) ≤ c.site 0 + c.site 1 - H * κ := by nlinarith
  have hy : c.site 0 + c.site 1 + e0 + e1 + 1 ≤ H * κ + H := by nlinarith
  refine ⟨(c.site 0 + c.site 1 - H * κ).toNat, ?_, ?_, ?_⟩
  · omega
  · change _ + (if (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0) +
      (if (1 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0) + 1 ≤ H
    rw [he0n, he1n]
    omega
  · change antidiagCoord 0 1 0 _ ((c.site : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ diagTorus a b C) = _
    rw [antidiagCoord_mk, ← Int.cast_natCast (R := ZMod (2 * b)),
      ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨-t, ?_⟩
    have hnn : 0 ≤ c.site 0 + c.site 1 - H * κ := by omega
    rw [hb]
    push_cast [Int.toNat_of_nonneg hnn]
    linear_combination (-(H : ℤ)) * ht

/-- **The torus image of an open coarse slab in the direction `x₂`** between the link planes
`x₂ ∈ H ℤ - ½` is the open link slab of the frame. -/
theorem torusCell_mem_axisLinkSlabCells {a b m H N : ℕ} (hm : m = N * H) {κ : ℤ} {j : ℕ}
    (hj : ((κ : ℤ) : ZMod (2 * N)) = (j : ZMod (2 * N))) {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hc : c ∈ slabCells (diagFrame 2) (-1 + 2 * H * κ) (-1 + 2 * H * (κ + 1)) k) :
    torusCell (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) k c ∈
      axisLinkSlabCells (dvd_two_of_mem_diagTorus a b (2 * m)) H j := by
  obtain ⟨h1, h2⟩ := hc
  rw [cellMin_diagFrame_two] at h1
  rw [cellMax_diagFrame_two] at h2
  obtain ⟨t, ht⟩ := dvd_sub_of_intCast_eq_natCast hj
  push_cast at ht
  obtain ⟨e2, he2, he2n, he2z⟩ := exists_ite_eq ((2 : Fin 3) ∈ (c.dirs : Finset (Fin 3)))
  rw [he2z, show (2 : ℤ) * H * (κ + 1) = 2 * (H * κ) + 2 * H by ring] at h2
  rw [show (2 : ℤ) * H * κ = 2 * (H * κ) by ring] at h1
  have hx : (0 : ℤ) ≤ c.site 2 - H * κ := by omega
  have hy : c.site 2 + e2 + 1 ≤ H * κ + H := by omega
  refine ⟨(c.site 2 - H * κ).toNat, ?_, ?_⟩
  · change _ + (if (2 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0) + 1 ≤ H
    rw [he2n]
    omega
  · change axisCoord 2 _ ((c.site : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) = _
    rw [axisCoord_mk, ← Int.cast_natCast (R := ZMod (2 * m)),
      ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨-t, ?_⟩
    rw [hm]
    push_cast [Int.toNat_of_nonneg hx]
    linear_combination (-(H : ℤ)) * ht

/-- **The torus image of an open coarse cell of `(diagFrame, (0, 0, -1), 2H)` is the open cell of
the frame of `D(a, b, 2m)`** with the indices modulo `2N`. -/
theorem torusCell_mem_diagTorusCellCells {a b m H : ℕ} {g N : Fin 3 → ℕ} (h0 : 2 * g 0 = H)
    (h1 : 2 * g 1 = H) (h2 : g 2 = H) (ha : a = N 0 * (2 * g 0)) (hb : b = N 1 * (2 * g 1))
    (hm : m = N 2 * g 2) {κ : Fin 3 → ℤ} {j : Fin 3 → ℕ}
    (hj : ∀ i, ((κ i : ℤ) : ZMod (2 * N i)) = (j i : ZMod (2 * N i)))
    {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hc : c ∈ frameCell diagFrame ![0, 0, -1] (2 * H) κ k) :
    torusCell (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) k c ∈
      diagTorusCellCells a b m g (j 0) (j 1) (j 2) := by
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, zero_add] at hc0 hc1 hc2
  refine ⟨⟨torusCell_mem_diagSlabCells ha (hj 0) ?_, torusCell_mem_antidiagSlabCells hb (hj 1) ?_⟩,
    torusCell_mem_axisLinkSlabCells hm (hj 2) ?_⟩
  · rw [h0]
    convert hc0 using 2
  · rw [h1]
    convert hc1 using 2
  · rw [h2]
    convert hc2 using 2

end Cells

/-! ### The coarse contents of the array tilt on the frame -/

section Tilt

theorem exists_ne_zero_diagFrame : ∀ i, ∃ j, diagFrame i j ≠ 0 := by
  intro i
  fin_cases i
  · exact ⟨0, by simp [diagFrame, diagonalNormal]⟩
  · exact ⟨0, by simp [diagFrame, antidiagonalNormal]⟩
  · exact ⟨2, by simp [diagFrame]⟩

theorem finEquiv_eq_natCast {n : ℕ} [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  rw [← ZMod.natCast_zmod_val (ZMod.finEquiv n i), MeasureTheory.GibbsMeasure.val_finEquiv]

/-- **The periods of `D(a, b, 2m)` in the heights of the diagonal frame** are the multiples
`2h · k Nᵢ` of the doubled fine width, for the coarse width `H = kh` (`a = N₀ H`, `b = N₁ H`,
`m = N₂ H`; any ratio `k`). -/
theorem diagTorus_periods {a b m h k H : ℕ} {N : Fin 3 → ℕ} (hH : H = k * h)
    (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H) :
    ∀ i, (![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] : Fin 3 → ℤ) i =
      2 * (h : ℤ) * ((k * N i : ℕ) : ℤ) := by
  intro i
  fin_cases i <;> simp [ha, hb, hm, hH] <;> ring

open Classical in
/-- **The coarse content of the array tilt in the open cell `κ` of the frame** `(0, 0, -½)` (or
`(-1, 0, -½)`, `oddMinus`: coarse doubled origins `(0, 0, -1)` or `(-2, 0, -1)`), as a bosonic
insertion of `D(a, b, 2m)`: `exp(t ∑_{[g] in κ} O ∘ g*)` ([LP1, thm:diag-amplification]). -/
def diagArrayCell (a b m : ℕ) (N : Fin 3 → ℕ) (h k : ℕ) (A : Fin 3 → ℤ) (oddMinus : Bool)
    (s : Type*) [Fintype s]
    [DecidableEq s] (r : ℝ) [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
    [Fintype (torusWallGroup diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)])]
    (hW : 2 * (h : ℤ) ≠ 0)
    (hp : ∀ i, (![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] : Fin 3 → ℤ) i =
      2 * (h : ℤ) * ((k * N i : ℕ) : ℤ))
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)) (t : ℝ)
    (κ : ∀ i, ZMod (2 * N i)) :
    ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r :=
  bosonIns s _ r (coarseTilt A exists_ne_zero_diagFrame hW hp
    (fun i ↦ ((![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i) / (2 * h)) 2 cO t κ)

variable {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}

variable {a b m : ℕ} {g N : Fin 3 → ℕ} {h k : ℕ} {A : Fin 3 → ℤ} {oddMinus : Bool}
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [Fintype (torusWallGroup diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)])]
  (hW : 2 * (h : ℤ) ≠ 0)
  (hp : ∀ i, (![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] : Fin 3 → ℤ) i =
    2 * (h : ℤ) * ((k * N i : ℕ) : ℤ))
  (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)) (t : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

/-- The translation index `k μ` of a translation by `μ` coarse layers of ratio `k` (the fine
index `2j` of `isWallElement_translate`, `2j = kμ`). -/
theorem lam_translate (k : ℕ) {j μ : Fin 3 → ℤ} (hj : ∀ i, 2 * j i = (k : ℤ) * μ i)
    (d : Fin 3 → ℤ) :
    ∀ i, 2 * j i = ((k : ℕ) : ℤ) * μ i + (1 - ((1 : Fin 3 → ℤˣ) i : ℤ)) * d i := by
  intro i
  simp only [Pi.one_apply, Units.val_one, sub_self, zero_mul, add_zero]
  exact hj i

theorem d_eq_of_dvd {h : ℕ} {A B : Fin 3 → ℤ}
    (hA : ∀ i, 2 * (h : ℤ) ∣ B i - A i) (i : Fin 3) :
    2 * (h : ℤ) * ((B i - A i) / (2 * h)) = B i - A i :=
  Int.mul_ediv_cancel' (hA i)

include hW in
open Classical in
/-- **The diagonal reflection in the wall `ℓ₋ = 0` (or `ℓ₋ = -1`, `oddMinus`) of the frame moves
the coarse contents** of the cell `κ₀` to the cell `-1 - κ₀`, for `A₀ ≡ 0` (or `-2`) `mod 2h`. -/
theorem diagReflectAut_diagArrayCell [NeZero a] [∀ i, NeZero (N i)] (hk : 0 < k)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) (κ : ∀ i, ZMod (2 * N i)) :
    diagReflectAutAt (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) hγ hγγ (bif oddMinus then -1 else 0)
        (diagArrayCell a b m N h k A oddMinus s r hW hp cO t κ) =
      diagArrayCell a b m N h k A oddMinus s r hW hp cO t (Function.update κ 0 (-1 - κ 0)) := by
  have hθ : IsWallElement diagFrame A (2 * h)
      (dirs (ofIsometry (Equiv.swap 0 1) 1 (Pi.single 0 (bif oddMinus then -1 else 0) -
        Pi.single 1 (bif oddMinus then -1 else 0))))
      (signs (ofIsometry (Equiv.swap 0 1) 1 (Pi.single 0 (bif oddMinus then -1 else 0) -
        Pi.single 1 (bif oddMinus then -1 else 0))))
      (translationPart (ofIsometry (Equiv.swap 0 1) 1 (Pi.single 0 (bif oddMinus then -1 else 0) -
        Pi.single 1 (bif oddMinus then -1 else 0))))
      ![-1, 1, 1] ![2 * (((![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) 0 - A 0) /
        (2 * h)), 0, 0] := by
    rw [dirs_ofIsometry, signs_ofIsometry, translationPart_ofIsometry]
    refine isWallElement_diagonalPlane ?_
    have := d_eq_of_dvd hA 0
    cases oddMinus <;> simp at this ⊢ <;> linarith
  rw [diagArrayCell, diagArrayCell]
  refine (reflectAut_bosonIns_eq_torusPull (Γ := diagTorus a b ((2 * m : ℕ) : ℤ))
    (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
      (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
        (bif oddMinus then -1 else 0)).toChamberSplit.refl
    (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
      (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
        (bif oddMinus then -1 else 0)).toChamberSplit.normal_dvd hγ hγγ _
    (fun _ hv ↦ smul_mem_frameLattice (mem_wallGroup_iff.2 ⟨_, _, hθ⟩) hv) (fun y ↦ ?_) rfl
    (signs_ofIsometry _ _ _).symm _ (conj_coarseTilt _ _ _ _ 2 cO hO t κ)).trans ?_
  rotate_left
  · congr 1
    funext F
    refine (coarseTilt_torusPull exists_ne_zero_diagFrame hW hp _ (by omega) 2 cO t _ hθ
      (μ := 0) (fun i ↦ by fin_cases i <;> simp) _ κ F).trans ?_
    congr 1
    funext i
    fin_cases i <;> simp [layerImage_one, layerImage_neg_one, Function.update]
    all_goals ring
  · change diagRefl (0 : Fin 3) 1 (bif oddMinus then -1 else 0) _
      ((y : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ diagTorus a b _) = _
    rw [diagRefl_mk, ofIsometry_smul, isometry_apply]
    congr 1
    funext i
    cases oddMinus <;> fin_cases i <;> simp [signedPerm_apply, Equiv.swap_apply_def]

include hW in
open Classical in
/-- **The antidiagonal reflection in `ℓ₊ = 0` moves the coarse contents** of the cell `κ₁` to the
cell `-1 - κ₁`, for `A₁ ≡ 0 mod 2h`. -/
theorem antidiagReflectAut_diagArrayCell [NeZero b] [∀ i, NeZero (N i)] (hk : 0 < k)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) (κ : ∀ i, ZMod (2 * N i)) :
    antidiagReflectAut a b (2 * m) s hγ hγγ r
        (diagArrayCell a b m N h k A oddMinus s r hW hp cO t κ) =
      diagArrayCell a b m N h k A oddMinus s r hW hp cO t (Function.update κ 1 (-1 - κ 1)) := by
  have hθ : IsWallElement diagFrame A (2 * h) (dirs antidiagReflection)
      (signs antidiagReflection) (translationPart antidiagReflection)
      ![1, -1, 1] ![0, 2 * (((![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) 1 - A 1) /
        (2 * h)), 0] := by
    rw [dirs_ofIsometry, signs_ofIsometry, translationPart_ofIsometry]
    exact isWallElement_antidiagonalPlane
      (by have := d_eq_of_dvd hA 1; simp at this ⊢; linarith)
  rw [diagArrayCell, diagArrayCell]
  refine (antidiagReflectAut_bosonIns a b (2 * m) hγ hγγ r
    (fun _ hv ↦ smul_mem_frameLattice (mem_wallGroup_iff.2 ⟨_, _, hθ⟩) hv) _
    (conj_coarseTilt _ _ _ _ 2 cO hO t κ)).trans ?_
  congr 1
  funext F
  refine (coarseTilt_torusPull exists_ne_zero_diagFrame hW hp _ (by omega) 2 cO t _ hθ
    (μ := 0) (fun i ↦ by fin_cases i <;> simp) _ κ F).trans ?_
  congr 1
  funext i
  fin_cases i <;> simp [layerImage_one, layerImage_neg_one, Function.update]
  all_goals ring

include hW in
open Classical in
/-- **The reflection in the link plane `x₂ = -½` moves the coarse contents** of the cell `κ₂` to
the cell `-1 - κ₂`, for `A₂ ≡ -1 mod 2h`. -/
theorem axisLinkReflectAut_diagArrayCell [NeZero m] [∀ i, NeZero (N i)] (hk : 0 < k)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) (κ : ∀ i, ZMod (2 * N i)) :
    axisLinkReflectAut (m := m) (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ
        (diagArrayCell a b m N h k A oddMinus s r hW hp cO t κ) =
      diagArrayCell a b m N h k A oddMinus s r hW hp cO t (Function.update κ 2 (-1 - κ 2)) := by
  have hθ : IsWallElement diagFrame A (2 * h)
      (dirs (ofIsometry (Equiv.refl _) (fun i ↦ if i = 2 then -1 else 1) (Pi.single 2 (-1))))
      (signs (ofIsometry (Equiv.refl _) (fun i ↦ if i = 2 then -1 else 1) (Pi.single 2 (-1))))
      (translationPart
        (ofIsometry (Equiv.refl _) (fun i ↦ if i = 2 then -1 else 1) (Pi.single 2 (-1))))
      ![1, 1, -1] ![0, 0, 2 * (((![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) 2 - A 2) /
        (2 * h))] := by
    rw [dirs_ofIsometry, signs_ofIsometry, translationPart_ofIsometry]
    exact isWallElement_coordinatePlane_diagFrame
      (by have := d_eq_of_dvd hA 2; simp at this ⊢; linarith)
  rw [diagArrayCell, diagArrayCell]
  refine (reflectAut_bosonIns_eq_torusPull (Γ := diagTorus a b ((2 * m : ℕ) : ℤ))
    (MirrorHeight.axisLinkOf (m := m) (2 : Fin 3) (map_diagTorus_axisNeg a b (2 * m))
      (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl
    (MirrorHeight.axisLinkOf (m := m) (2 : Fin 3) (map_diagTorus_axisNeg a b (2 * m))
      (dvd_two_of_mem_diagTorus a b (2 * m))
        (smul_axis_mem_diagTorus a b m)).toChamberSplit.normal_dvd
    hγ hγγ _
    (fun _ hv ↦ smul_mem_frameLattice (mem_wallGroup_iff.2 ⟨_, _, hθ⟩) hv) (fun y ↦ ?_) rfl
    (signs_ofIsometry _ _ _).symm _ (conj_coarseTilt _ _ _ _ 2 cO hO t κ)).trans ?_
  rotate_left
  · congr 1
    funext F
    refine (coarseTilt_torusPull exists_ne_zero_diagFrame hW hp _ (by omega) 2 cO t _ hθ
      (μ := 0) (fun i ↦ by fin_cases i <;> simp) _ κ F).trans ?_
    congr 1
    funext i
    fin_cases i <;> simp [layerImage_one, layerImage_neg_one, Function.update]
    all_goals ring
  · change axisLinkRefl (2 : Fin 3) _ ((y : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ diagTorus a b _) = _
    rw [axisLinkRefl_mk, ofIsometry_smul, isometry_apply]
    congr 1
    funext i
    fin_cases i <;> simp [signedPerm_apply]
    ring

include hW in
open Classical in
/-- **The reflections of the frame `(0, 0, -½)` (or `(-1, 0, -½)`, `oddMinus`) move the coarse
contents of the cell `κᵢ` to `-1 - κᵢ`.** -/
theorem diagTorusFrameReflect_diagArrayCell [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]
    (hk : 0 < k)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) (i : Fin 3)
    (κ : ∀ i, ZMod (2 * N i)) :
    diagTorusFrameReflectOf a b m s r hγ hγγ false oddMinus i
        (diagArrayCell a b m N h k A oddMinus s r hW hp cO t κ) =
      diagArrayCell a b m N h k A oddMinus s r hW hp cO t (Function.update κ i (-1 - κ i)) := by
  fin_cases i
  · exact diagReflectAut_diagArrayCell hW hp cO t hγ hγγ hk hA hO κ
  · exact antidiagReflectAut_diagArrayCell hW hp cO t hγ hγγ hk hA hO κ
  · exact axisLinkReflectAut_diagArrayCell hW hp cO t hγ hγγ hk hA hO κ

include hW in
open Classical in
/-- **The product of the coarse contents is the tilt** `e^{tV}`. -/
theorem prod_diagArrayCell [∀ i, NeZero (N i)] :
    ∏ κ : (∀ i, Fin (2 * N i)),
        diagArrayCell a b m N h k A oddMinus s r hW hp cO t (fun i ↦ ZMod.finEquiv _ (κ i)) =
      bosonIns s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
        (fun F ↦ NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
          (arrayTilt diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] 2 cO))
            F) := by
  simp only [diagArrayCell]
  refine (bosonIns_prod (s := s) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
    (r := r) Finset.univ _).symm.trans ?_
  congr 1
  funext F
  refine ((Finset.prod_apply F Finset.univ _).trans ?_).trans
    (BoundedContinuousFunction.exp_apply _ F).symm
  change _ = Complex.exp ((t : ℂ) * AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
    (arrayTilt diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] 2 cO) F)
  refine (Fintype.prod_equiv (Equiv.piCongrRight fun i ↦ (ZMod.finEquiv (2 * N i)).toEquiv) _
    (fun κ ↦ coarseTilt A exists_ne_zero_diagFrame hW hp
      (fun i ↦ ((![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i) / (2 * h)) 2 cO t κ F)
      fun κ ↦ rfl).trans ?_
  exact prod_coarseTilt exists_ne_zero_diagFrame hW hp _ 2 cO t F

end Tilt

/-! ### The seam background under the translations of the frame -/

section Translate

variable (a b : ℕ)

/-- **The translation by `g e₋` moves the seam background of `D(a, b, c)` by a level gauge** (for
`ea = 1`): the gauge `-1` on the `2g` levels of `ℓ₋` below `0`. With
`IsLocalIns.chamberFunctional_shiftAut_eq`, the functional is invariant under this translation on
the even insertions local on one side of the levels `0`, `-2g`. -/
theorem pullbackLinkField_translate_diagStep_diagTorusBackground (c : ℕ) (eb ec : ℤ) {g : ℕ}
    (hg : g < a) :
    pullbackLinkField (p := QuotientAddGroup.mk' (diagTorus a b c))
        (p' := QuotientAddGroup.mk' (diagTorus a b c)) (LatticeIsometry.translate _
          (QuotientAddGroup.mk' (diagTorus a b c) (diagStep (τ := 0) (σ := 1) g)))
        (diagTorusBackground a b c 1 eb ec) =
      diagTorusBackground a b c 1 eb ec * gaugeLinkField (QuotientAddGroup.mk' (diagTorus a b c))
        (diagLevelGauge (dvd_sub_of_mem_diagTorus a b c) fun z ↦
          if 2 * a ≤ z.val + 2 * g then -1 else 1) := by
  rw [diagTorusBackground_eq_mul_diagCoordSeam a b c 1 eb ec, sub_self, pullbackLinkField_mul,
    pullbackLinkField_translate_diagTorusBackground a b c eb ec g,
    show QuotientAddGroup.mk' (diagTorus a b c) (diagStep (τ := 0) (σ := 1) g) =
      ((((g : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) : Fin 3 → ℤ) :
        (Fin 3 → ℤ) ⧸ diagTorus a b c) from rfl,
    pullbackLinkField_translate_diagCoordSeam (dvd_sub_of_mem_diagTorus a b c) (by decide) hg]
  exact (mul_assoc _ _ _).symm

/-- **The translation by `g e₂` moves the seam background of `D(a, b, 2m)` by a level gauge** (for
`ec = 1`): the gauge `-1` on the `g` levels of `x₂` below `0`. -/
theorem pullbackLinkField_translate_axisStep_diagTorusBackground (m : ℕ) (ea eb : ℤ) {g : ℕ}
    (hg : g < 2 * m) :
    pullbackLinkField (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (p' := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (LatticeIsometry.translate _
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (axisStep (2 : Fin 3) g)))
        (diagTorusBackground a b (2 * m) ea eb 1) =
      diagTorusBackground a b (2 * m) ea eb 1 *
        gaugeLinkField (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (axisLevelGauge (dvd_two_of_mem_diagTorus a b (2 * m)) fun z ↦
            if 2 * m ≤ z.val + g then -1 else 1) := by
  simp only [diagTorusBackground, zpow_one]
  rw [pullbackLinkField_mul, pullbackLinkField_mul, pullbackLinkField_zpow,
    pullbackLinkField_zpow,
    pullbackLinkField_translate_axisStep_diagCoordSeam _ (by decide) (by decide),
    pullbackLinkField_translate_axisStep_antidiagCoordSeam _ (by decide) (by decide),
    show QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (axisStep (2 : Fin 3) g) =
      ((((g : ℤ) • Pi.single (2 : Fin 3) 1) : Fin 3 → ℤ) :
        (Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) from rfl,
    pullbackLinkField_axisTranslate_axisCoordSeam (dvd_two_of_mem_diagTorus a b (2 * m)) hg]
  exact (mul_assoc _ _ _).symm

end Translate

section TranslatePlus

variable (a b c : ℕ) {s : Type*} [Fintype s] [DecidableEq s] {γ : Fin 3 → Matrix s s ℂ}
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b c)] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a c)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b c) × SignedPerm (Fin 3)) × s)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a c) × SignedPerm (Fin 3)) × s)] {r : ℝ}

open Classical in
/-- **The translation by `g e₊` of `D(a, b, c)` up to a gauge** (antiperiodic background): the
functional of the insertion translated up by `g` along `ℓ₊` is that of `D(b, a, c)` of the turned
insertion transformed by the level gauge `-1` on the `2g` levels of `ℓ₋` of `D(b, a, c)` below `0`
(the turned form of `pullbackLinkField_translate_diagStep_diagTorusBackground`). -/
theorem chamberFunctional_antidiagShiftAut_inv_eq (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r)
    {g : ℕ} (hg : g < b) (G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b c)) r) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b c)) γ w ρ M
        (diagTorusBackground a b c 1 1 1) r
          (fun q ↦ ((antidiagShiftAut a b c s r g)⁻¹ G q : ExteriorAlgebra ℂ _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus b a c)) γ w ρ M
        (diagTorusBackground b a c 1 1 1) r (fun q ↦ (gaugeAut s
          (QuotientAddGroup.mk' (diagTorus b a c)) r (diagLevelGauge
            (dvd_sub_of_mem_diagTorus b a c) fun z ↦ if 2 * b ≤ z.val + 2 * g then -1 else 1)
          (quarterTurnIns a b c s hγγ r G) q : ExteriorAlgebra ℂ _)) := by
  rw [antidiagShiftAut_eq_mulAutConj a b c hγγ r,
    chamberFunctional_quarterTurnIns a b c hγγ _ w ρ M hr,
    MeasureTheory.GibbsMeasure.mulAutConj_inv_apply, MulEquiv.apply_symm_apply, diagShiftAut,
    inv_inv]
  exact chamberFunctional_shiftAut_eq_gaugeAut γ w ρ M hr
    (pullbackLinkField_translate_diagStep_diagTorusBackground b a c 1 1 hg) _

end TranslatePlus

end AbelianGauge
