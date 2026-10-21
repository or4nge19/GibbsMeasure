/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Mirror
public import GibbsMeasure.Specification.RandomField.TorusMirror

/-!
# Chamber mirrors of the cubic torus

This file owns the coordinate mirrors of the cubic torus `(ℤ/2N)ⁿ⁺¹` as height data of chamber
mirrors (`AffineSignedPerm.MirrorHeight`) over the projection `ℤⁿ⁺¹ → (ℤ/2N)ⁿ⁺¹`, in every
dimension and for every `N ≥ 1`:

* `MirrorHeight.torusLink N μ`: the link mirror `x_μ = -1/2` (`SplitReflection.torusLink`), with
  normal `e_μ`, half period `2N` and height `2 x_μ + 1 mod 4N`; the links crossing the levels
  `2N` and `4N ≡ 0` (from `x_μ = N - 1` and from `x_μ = 2N - 1`) are cut;
* `MirrorHeight.torusSite N μ`: the site mirror `x_μ = 0` (`SplitReflection.torusSite`), with
  normal `e_μ`, half period `2N` and height `2 x_μ mod 4N`; heights are even, so no link is cut.

## Main definitions

* `CubicalCochain.SplitReflection.congrSteps`: a split reflection along equal steps. The steps
  `p e_μ` of the projection are only propositionally the unit steps `e_μ` of the torus.
* `CubicalCochain.cubicProjHom`: the projection `ℤᵈ → ∏ᵢ ℤ/Nᵢ` onto the rectangular torus of
  sides `N` as an additive map. `CubicalCochain.cubicTorusProjHom d N` is its case of the equal
  sides `2N`, the projection `cubicTorusProj` onto `(ℤ/2N)ᵈ`.
-/

@[expose] public section

open Matrix

namespace CubicalCochain

/-! ### Transport along an equality of steps -/

namespace SplitReflection

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] [DecidableEq X]
  {e e' : ι → X}

/-- A split reflection along steps equal to `e`. -/
def congrSteps (M : SplitReflection e) (h : e = e') : SplitReflection e' :=
  h ▸ M

@[simp]
theorem congrSteps_toFun (M : SplitReflection e) (h : e = e') :
    (M.congrSteps h).toFun = M.toFun := by
  subst h
  rfl

@[simp]
theorem congrSteps_dirs (M : SplitReflection e) (h : e = e') :
    (M.congrSteps h).dirs = M.dirs := by
  subst h
  rfl

@[simp]
theorem congrSteps_sign (M : SplitReflection e) (h : e = e') :
    (M.congrSteps h).sign = M.sign := by
  subst h
  rfl

@[simp]
theorem congrSteps_upper (M : SplitReflection e) (h : e = e') :
    (M.congrSteps h).upper = M.upper := by
  subst h
  rfl

@[simp]
theorem congrSteps_boundary (M : SplitReflection e) (h : e = e') (k : ℕ) :
    (M.congrSteps h).toLatticeReflection.boundary k = M.toLatticeReflection.boundary k := by
  subst h
  rfl

@[simp]
theorem congrSteps_cut (M : SplitReflection e) (h : e = e') (k : ℕ) :
    (M.congrSteps h).toLatticeReflection.cut k = M.toLatticeReflection.cut k := by
  subst h
  rfl

@[simp]
theorem congrSteps_cellMap (M : SplitReflection e) (h : e = e') {k : ℕ}
    (c : CubicalCell X ι k) :
    (M.congrSteps h).cellMap c = M.cellMap c := by
  subst h
  rfl

@[simp]
theorem congrSteps_signedPerm (M : SplitReflection e) (h : e = e') :
    (M.congrSteps h).toLatticeReflection.signedPerm = M.toLatticeReflection.signedPerm := by
  subst h
  rfl

end SplitReflection

/-! ### The linear parts of the coordinate reflections -/

namespace LatticeReflection

variable {d : ℕ}

/-- The linear part of the link reflection in `x_μ = -1/2` is the reflection in `e_μ^⊥`. -/
theorem signedPerm_torusLink (N : ℕ) (μ : Fin d)
    (h : Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1 ∣ 2) :
    (torusLink N μ).signedPerm = SignedPerm.reflection (Pi.single μ 1) h := by
  rw [SignedPerm.reflection_single]
  refine SemidirectProduct.ext (funext fun i ↦ ?_) rfl
  simp [torusLink, Pi.mulSingle_apply]

/-- The linear part of the site reflection in `x_μ = 0` is the reflection in `e_μ^⊥`. -/
theorem signedPerm_torusSite (N : ℕ) (μ : Fin d)
    (h : Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1 ∣ 2) :
    (torusSite N μ).signedPerm = SignedPerm.reflection (Pi.single μ 1) h :=
  signedPerm_torusLink N μ h

end LatticeReflection

/-! ### The projection onto the rectangular torus -/

variable {d : ℕ}

/-- **The projection `ℤᵈ → ∏ᵢ ℤ/Nᵢ`** onto the rectangular torus of sides `N`, as an additive
map: every coordinate is reduced mod its side. -/
def cubicProjHom (N : Fin d → ℕ) : (Fin d → ℤ) →+ ∀ i, ZMod (N i) where
  toFun v i := (v i : ZMod (N i))
  map_zero' := by
    funext i
    simp
  map_add' v w := by
    funext i
    simp

/-- The projection reduces every coordinate mod its side. -/
@[simp]
theorem cubicProjHom_apply (N : Fin d → ℕ) (v : Fin d → ℤ) (i : Fin d) :
    cubicProjHom N v i = (v i : ZMod (N i)) :=
  rfl

/-- The projection maps the unit steps of `ℤᵈ` to the unit steps of the torus. -/
theorem cubicProjHom_single (N : Fin d → ℕ) (μ : Fin d) :
    cubicProjHom N (Pi.single μ 1) = Pi.single μ 1 := by
  funext i
  rcases eq_or_ne i μ with rfl | hi
  · simp
  · simp [Pi.single_eq_of_ne hi]

theorem cubicProjHom_steps (N : Fin d → ℕ) :
    (Pi.single · 1 : Fin d → ∀ i, ZMod (N i)) = fun μ ↦ cubicProjHom N (Pi.single μ 1) :=
  funext fun μ ↦ (cubicProjHom_single N μ).symm

/-- The projection `ℤᵈ → (ℤ/2N)ᵈ` onto the cubic torus (`cubicTorusProj`) as an additive map: the
projection onto the rectangular torus of sides `2N`. -/
abbrev cubicTorusProjHom (d N : ℕ) : (Fin d → ℤ) →+ (Fin d → ZMod (2 * N)) :=
  cubicProjHom fun _ : Fin d ↦ 2 * N

theorem coe_cubicTorusProjHom (N : ℕ) : ⇑(cubicTorusProjHom d N) = cubicTorusProj N :=
  rfl

/-- The projection maps the unit steps of `ℤᵈ` to the unit steps of the torus. -/
theorem cubicTorusProjHom_single (N : ℕ) (μ : Fin d) :
    cubicTorusProjHom d N (Pi.single μ 1) = Pi.single μ 1 :=
  cubicProjHom_single _ μ

theorem cubicTorusProjHom_steps (d N : ℕ) :
    (Pi.single · 1 : Fin d → Fin d → ZMod (2 * N)) =
      fun μ ↦ cubicTorusProjHom d N (Pi.single μ 1) :=
  cubicProjHom_steps _

end CubicalCochain

/-! ### Doubled residues -/

namespace ZMod

variable {M : ℕ} [NeZero M]

/-- Doubling a residue mod `M` and reading it mod `2M` is well defined:
`2 (w mod M) ≡ 2 w mod 2M`. -/
theorem two_mul_val_intCast (w : ℤ) :
    2 * (((w : ZMod M).val : ℕ) : ZMod (2 * M)) = ((2 * w : ℤ) : ZMod (2 * M)) := by
  rw [← Int.cast_natCast, ZMod.val_intCast, ← Int.cast_ofNat, ← Int.cast_mul,
    ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨w / M, ?_⟩
  have h := Int.mul_ediv_add_emod w M
  push_cast
  linear_combination -2 * h

/-- Doubling residues mod `M` into `ZMod (2M)` is additive. -/
theorem two_mul_val_add_intCast (z : ZMod M) (w : ℤ) :
    2 * (((z + w).val : ℕ) : ZMod (2 * M)) =
      2 * ((z.val : ℕ) : ZMod (2 * M)) + ((2 * w : ℤ) : ZMod (2 * M)) := by
  have hz : z + w = ((z.val + w : ℤ) : ZMod M) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hz, two_mul_val_intCast]
  push_cast
  ring

theorem val_two_mul_val (z : ZMod M) :
    (2 * ((z.val : ℕ) : ZMod (2 * M))).val = 2 * z.val := by
  have h : 2 * ((z.val : ℕ) : ZMod (2 * M)) = ((2 * z.val : ℕ) : ZMod (2 * M)) := by
    push_cast
    rfl
  rw [h]
  exact ZMod.val_natCast_of_lt (by have := z.val_lt; omega)

theorem val_two_mul_val_add_one (z : ZMod M) :
    (2 * ((z.val : ℕ) : ZMod (2 * M)) + 1).val = 2 * z.val + 1 := by
  have h : 2 * ((z.val : ℕ) : ZMod (2 * M)) + 1 = ((2 * z.val + 1 : ℕ) : ZMod (2 * M)) := by
    push_cast
    rfl
  rw [h]
  exact ZMod.val_natCast_of_lt (by have := z.val_lt; omega)

end ZMod

/-! ### The coordinate mirrors -/

namespace AffineSignedPerm.MirrorHeight

open CubicalCochain CubicalCell MeasureTheory.GibbsMeasure

variable {n : ℕ} (N : ℕ) [NeZero N]

/-- **The link mirror `x_μ = -1/2` of the cubic torus** as height data: normal `e_μ`, half period
`2N` and height `2 x_μ + 1 mod 4N`. -/
def torusLink (μ : Fin (n + 1)) : MirrorHeight (cubicTorusProjHom (n + 1) N) where
  photon := (SplitReflection.torusLink N μ).congrSteps (cubicTorusProjHom_steps (n + 1) N)
  normal := Pi.single μ 1
  normal_dvd := by rw [dotProduct_single_one_self]; exact one_dvd 2
  signedPerm_eq := by
    rw [SplitReflection.congrSteps_signedPerm]
    exact LatticeReflection.signedPerm_torusLink N μ _
  period := 2 * N
  period_pos := by have := NeZero.pos N; omega
  height x := 2 * ((x μ).val : ZMod (2 * (2 * N))) + 1
  height_add x v := by
    rw [dotProduct_single_one_self, Int.ediv_one]
    simp only [single_dotProduct, one_mul, Pi.add_apply, coe_cubicTorusProjHom, cubicTorusProj]
    rw [ZMod.two_mul_val_add_intCast]
    ring
  toFun_eq x := by
    rw [SplitReflection.congrSteps_toFun, ZMod.val_two_mul_val_add_one, cubicTorusProjHom_single]
    change torusReflAt N μ x = _
    funext i
    rcases eq_or_ne i μ with rfl | hi
    · rw [torusReflAt_apply_self, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, natCast_zsmul,
        nsmul_one, Nat.cast_add_one, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
      ring
    · rw [torusReflAt_apply_of_ne hi]
      simp [hi]
  period_smul := by
    rw [cubicTorusProjHom_single, ← Pi.single_smul, natCast_zsmul, nsmul_one, ZMod.natCast_self,
      Pi.single_zero]
  two_div_le := by
    rw [dotProduct_single_one_self, Int.ediv_one]
    have := NeZero.pos N
    omega
  link_mem_upper x ν h0 h1 h2 := by
    rw [ZMod.val_two_mul_val_add_one] at h0 h1 h2
    rw [dotProduct_single_one_self, Int.ediv_one] at h1 h2
    rw [SplitReflection.congrSteps_upper, SplitReflection.congrSteps_boundary]
    change linkEquiv (x, ν) ∈ torusUpperCells N μ 1 ∪ (LatticeReflection.torusLink N μ).boundary 1
    rw [LatticeReflection.torusLink_boundary, Set.union_empty]
    refine ⟨by change (x μ).val < N; omega, fun hν ↦ ?_⟩
    have hν' : ν = μ := by simpa [eq_comm] using hν
    subst hν'
    change (x ν + 1).val < N
    rw [Pi.single_eq_same] at h2
    rw [ZMod.val_add_one_eq_ite]
    split_ifs <;> omega
  link_mem_cut x ν h := by
    rw [ZMod.val_two_mul_val_add_one, dotProduct_single_one_self, Int.ediv_one] at h
    rw [SplitReflection.congrSteps_cut]
    change linkEquiv (x, ν) ∈ (LatticeReflection.torusLink N μ).cut 1
    rw [LatticeReflection.mem_torusLink_cut_iff]
    have := (x μ).val_lt
    have hν : ν = μ := by
      by_contra hν
      rw [Pi.single_eq_of_ne hν] at h
      omega
    subst hν
    rw [Pi.single_eq_same] at h
    refine ⟨by simp, ?_⟩
    have h2 : ((2 * ((x ν).val + 1) : ℕ) : ZMod (2 * N)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      rcases (by omega : (x ν).val + 1 = N ∨ (x ν).val + 1 = 2 * N) with h' | h'
      · exact ⟨1, by omega⟩
      · exact ⟨2, by omega⟩
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      ZMod.natCast_zmod_val] at h2
    change torusReflAt N ν x - Pi.single ν 1 = x
    funext i
    rcases eq_or_ne i ν with rfl | hi
    · rw [Pi.sub_apply, torusReflAt_apply_self, Pi.single_eq_same]
      linear_combination -h2
    · rw [Pi.sub_apply, torusReflAt_apply_of_ne hi, Pi.single_eq_of_ne hi, sub_zero]

/-- **The site mirror `x_μ = 0` of the cubic torus** as height data: normal `e_μ`, half period `2N`
and height `2 x_μ mod 4N`. -/
def torusSite (μ : Fin (n + 1)) : MirrorHeight (cubicTorusProjHom (n + 1) N) where
  photon := (SplitReflection.torusSite N μ).congrSteps (cubicTorusProjHom_steps (n + 1) N)
  normal := Pi.single μ 1
  normal_dvd := by rw [dotProduct_single_one_self]; exact one_dvd 2
  signedPerm_eq := by
    rw [SplitReflection.congrSteps_signedPerm]
    exact LatticeReflection.signedPerm_torusSite N μ _
  period := 2 * N
  period_pos := by have := NeZero.pos N; omega
  height x := 2 * ((x μ).val : ZMod (2 * (2 * N)))
  height_add x v := by
    rw [dotProduct_single_one_self, Int.ediv_one]
    simp only [single_dotProduct, one_mul, Pi.add_apply, coe_cubicTorusProjHom, cubicTorusProj]
    exact ZMod.two_mul_val_add_intCast _ _
  toFun_eq x := by
    rw [SplitReflection.congrSteps_toFun, ZMod.val_two_mul_val, cubicTorusProjHom_single]
    change hatReflAt N μ x = _
    funext i
    rcases eq_or_ne i μ with rfl | hi
    · rw [hatReflAt_apply_self, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, natCast_zsmul,
        nsmul_one, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
      ring
    · rw [hatReflAt_apply_of_ne hi]
      simp [hi]
  period_smul := by
    rw [cubicTorusProjHom_single, ← Pi.single_smul, natCast_zsmul, nsmul_one, ZMod.natCast_self,
      Pi.single_zero]
  two_div_le := by
    rw [dotProduct_single_one_self, Int.ediv_one]
    have := NeZero.pos N
    omega
  link_mem_upper x ν h0 h1 h2 := by
    rw [ZMod.val_two_mul_val] at h0 h1 h2
    rw [dotProduct_single_one_self, Int.ediv_one] at h1 h2
    rw [SplitReflection.congrSteps_upper, SplitReflection.congrSteps_boundary]
    change linkEquiv (x, ν) ∈
      torusSiteUpperCells N μ 1 ∪ (LatticeReflection.torusSite N μ).boundary 1
    rw [mem_torusSite_upper_union_boundary_iff]
    refine ⟨by change (x μ).val ≤ N; omega, fun hν ↦ ?_⟩
    have hν' : ν = μ := by simpa [eq_comm] using hν
    subst hν'
    rw [Pi.single_eq_same] at h2
    change (x ν).val < N
    omega
  link_mem_cut x ν h := by
    rw [ZMod.val_two_mul_val, dotProduct_single_one_self, Int.ediv_one] at h
    have := (x μ).val_lt
    rcases eq_or_ne ν μ with rfl | hν
    · rw [Pi.single_eq_same] at h
      omega
    · rw [Pi.single_eq_of_ne hν] at h
      omega

variable {N}

@[simp]
theorem torusLink_photon (μ : Fin (n + 1)) :
    (torusLink N μ).photon =
      (SplitReflection.torusLink N μ).congrSteps (cubicTorusProjHom_steps (n + 1) N) :=
  rfl

@[simp]
theorem torusLink_normal (μ : Fin (n + 1)) : (torusLink N μ).normal = Pi.single μ 1 :=
  rfl

@[simp]
theorem torusLink_period (μ : Fin (n + 1)) : (torusLink N μ).period = 2 * N :=
  rfl

theorem torusLink_height (μ : Fin (n + 1)) (x : Fin (n + 1) → ZMod (2 * N)) :
    (torusLink N μ).height x = (2 * ((x μ).val : ZMod (2 * (2 * N))) + 1 : ZMod (2 * (2 * N))) :=
  rfl

@[simp]
theorem val_torusLink_height (μ : Fin (n + 1)) (x : Fin (n + 1) → ZMod (2 * N)) :
    ((torusLink N μ).height x).val = 2 * (x μ).val + 1 :=
  ZMod.val_two_mul_val_add_one _

@[simp]
theorem torusSite_photon (μ : Fin (n + 1)) :
    (torusSite N μ).photon =
      (SplitReflection.torusSite N μ).congrSteps (cubicTorusProjHom_steps (n + 1) N) :=
  rfl

@[simp]
theorem torusSite_normal (μ : Fin (n + 1)) : (torusSite N μ).normal = Pi.single μ 1 :=
  rfl

@[simp]
theorem torusSite_period (μ : Fin (n + 1)) : (torusSite N μ).period = 2 * N :=
  rfl

theorem torusSite_height (μ : Fin (n + 1)) (x : Fin (n + 1) → ZMod (2 * N)) :
    (torusSite N μ).height x = (2 * ((x μ).val : ZMod (2 * (2 * N))) : ZMod (2 * (2 * N))) :=
  rfl

@[simp]
theorem val_torusSite_height (μ : Fin (n + 1)) (x : Fin (n + 1) → ZMod (2 * N)) :
    ((torusSite N μ).height x).val = 2 * (x μ).val :=
  ZMod.val_two_mul_val _

end AffineSignedPerm.MirrorHeight
