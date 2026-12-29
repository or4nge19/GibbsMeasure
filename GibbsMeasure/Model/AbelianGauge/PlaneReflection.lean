/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisReflection
public import GibbsMeasure.Model.ChamberDirac.ChamberChainReflection
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.SlabMirror
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.PlaneCylinder

/-!
# The reflection of a cylinder in a mirror plane

For a normal `m ∈ ℤⁿ⁺¹` with `m ⬝ m ∣ 2` (a coordinate or a diagonal direction) the reflection
`r_m` in `m^⊥` is an involutive signed permutation (`SignedPerm.reflection_mul_self`), fixing
`m^⊥` and reversing `m`. On the cylinder `ℤⁿ⁺¹ ⧸ S` of a cross-section `S ⊆ m^⊥` it is a lattice
reflection of the cubical cells:

* **The reflection of a quotient lattice by a signed permutation**
  (`CubicalCochain.LatticeReflection.ofSignedPerm`): `[y] ↦ [r • y]` for an involutive `r`
  preserving the lattice, with the directions and signs of `r` (`signedPerm_ofSignedPerm`). A
  lattice reflection is determined by its linear part and one value (`ext_of_signedPerm`); the
  coordinate site reflection `x_μ ↦ -x_μ` is the instance `r_{e_μ}` (`axisSite_eq_ofSignedPerm`),
  the diagonal reflection in `x_τ - x_σ = k` the instance `r_{e_τ - e_σ}` followed by the
  translation by `k (e_τ - e_σ)` (`diagonal_eq_translate_ofSignedPerm`).
* **The reflection of a cylinder in its plane `0`** (`CubicalCochain.planeRefl`): linear part
  `r_m`; it moves a site by its height along the normal, `θ x = x - h(x) m`
  (`planeRefl_toFun_eq_sub`), fixes the sites of height `0` and reverses the heights; **in its plane
  `a`** (`CubicalCochain.planeSlabRefl`, `x ↦ θ x + a m`): `h (θ x) = 2a - h x`
  (`planeHeight_planeSlabRefl`), the reflection of a slab of a chain along the normal onto its
  mirror slab (`SlabMirror`, `AbelianGauge.transferOp_dualKernel_one_eq_adjoint`).
* **The cells in a level** (`cellMap_planeRefl_of_mem_collarCells`,
  `cellMap_planeSlabRefl_of_mem_collarCells`): the cells in the plane `o` are carried to their
  translates by `(a - o) m` with orientation `1`; translations along the normal are reversed
  (`cellMap_planeSlabRefl_cellTranslate`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.2–4.3
  (the reflections of the mirror families `x₁`, `ℓ±` of `eq:slab-three-untwistings`).
-/

@[expose] public section

open Finset Matrix CubicalCell AffineSignedPerm

namespace SignedPerm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℤ}

/-- **A reflection is an involution.** -/
theorem reflection_mul_self (hn : n ⬝ᵥ n ∣ 2) : reflection n hn * reflection n hn = 1 := by
  refine smul_injective fun x ↦ funext fun i ↦ ?_
  have hc : 2 / (n ⬝ᵥ n) * (n ⬝ᵥ n) = 2 := Int.ediv_mul_cancel hn
  rw [mul_smul, one_smul, reflection_smul (R := ℤ), reflection_smul (R := ℤ)]
  simp only [Int.cast_id, dotProduct_sub, dotProduct_smul, smul_eq_mul, Pi.sub_apply,
    Pi.smul_apply]
  linear_combination (2 / (n ⬝ᵥ n) * (n ⬝ᵥ x) * n i) * hc

variable {r : SignedPerm ι}

omit [Fintype ι] [DecidableEq ι] in
theorem right_right_of_mul_self (hr : r * r = 1) (i : ι) : r.right (r.right i) = i := by
  have h := congrArg (fun g : SignedPerm ι ↦ g.right i) hr
  simpa using h

omit [Fintype ι] [DecidableEq ι] in
theorem left_right_of_mul_self (hr : r * r = 1) (i : ι) : r.left (r.right i) = r.left i := by
  have h := congrArg (fun g : SignedPerm ι ↦ g.left (r.right i)) hr
  simp only [mul_left_apply, SemidirectProduct.one_left, Pi.one_apply] at h
  have hi : r.right⁻¹ (r.right i) = i := by rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  rw [hi] at h
  calc r.left (r.right i) = r.left (r.right i) * (r.left i * r.left i) := by
        rw [Int.units_mul_self, mul_one]
    _ = r.left i := by rw [← mul_assoc, h, one_mul]

end SignedPerm

namespace CubicalCochain.LatticeReflection

variable {ι : Type*} [DecidableEq ι] {Γ : AddSubgroup (ι → ℤ)}

/-- **The reflection of `ℤ^ι ⧸ Γ` by an involutive signed permutation** `r` preserving `Γ`:
`[y] ↦ [r • y]`, with the directions and signs of `r`. -/
def ofSignedPerm (r : SignedPerm ι) (hr : r * r = 1) (hΓ : ∀ v ∈ Γ, r • v ∈ Γ) :
    LatticeReflection (X := (ι → ℤ) ⧸ Γ) (QuotientAddGroup.mk ∘ (Pi.single · 1 : ι → ι → ℤ))
    where
  toFun := QuotientAddGroup.map Γ Γ (DistribSMul.toAddMonoidHom (ι → ℤ) r)
    fun v hv ↦ AddSubgroup.mem_comap.2 (hΓ v hv)
  dirs := r.right
  sign := r.left
  map_add_step x i := by
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      change ((r • (y + Pi.single i 1) : ι → ℤ) : (ι → ℤ) ⧸ Γ) =
        ((r • y : ι → ℤ) : (ι → ℤ) ⧸ Γ) +
          (r.left i : ℤ) • ((Pi.single (r.right i) 1 : ι → ℤ) : (ι → ℤ) ⧸ Γ)
      rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add, smul_add,
        SignedPerm.smul_single, SignedPerm.left_right_of_mul_self hr]
      congr 2
      ext j
      by_cases hj : j = r.right i
      · subst hj
        simp [Units.smul_def]
      · simp [hj]
  toFun_toFun x := by
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      change ((r • r • y : ι → ℤ) : (ι → ℤ) ⧸ Γ) = y
      rw [← mul_smul, hr, one_smul]
  dirs_dirs := SignedPerm.right_right_of_mul_self hr
  sign_dirs := SignedPerm.left_right_of_mul_self hr

variable (r : SignedPerm ι) (hr : r * r = 1) (hΓ : ∀ v ∈ Γ, r • v ∈ Γ)

theorem ofSignedPerm_mk (y : ι → ℤ) :
    (ofSignedPerm r hr hΓ).toFun (y : (ι → ℤ) ⧸ Γ) = ((r • y : ι → ℤ) : (ι → ℤ) ⧸ Γ) :=
  rfl

theorem signedPerm_ofSignedPerm : (ofSignedPerm r hr hΓ).signedPerm = r :=
  rfl

theorem ofSignedPerm_add (x y : (ι → ℤ) ⧸ Γ) :
    (ofSignedPerm r hr hΓ).toFun (x + y) =
      (ofSignedPerm r hr hΓ).toFun x + (ofSignedPerm r hr hΓ).toFun y :=
  map_add _ x y

end CubicalCochain.LatticeReflection

namespace CubicalCochain.LatticeReflection

section Ext

variable {n : ℕ} {X : Type*} [AddCommGroup X] {p : (Fin (n + 1) → ℤ) →+ X}

/-- **A lattice reflection is determined by its linear part and one value**: on a lattice
generated by the `p eᵢ`, `p` onto, two reflections with the same signed permutation that agree
at one site are equal (`toFun_add`). -/
theorem ext_of_signedPerm (hp : Function.Surjective p)
    {θ θ' : LatticeReflection fun μ ↦ p (Pi.single μ 1)} (h : θ.signedPerm = θ'.signedPerm)
    (x₀ : X) (h₀ : θ.toFun x₀ = θ'.toFun x₀) : θ = θ' := by
  have hf : θ.toFun = θ'.toFun := funext fun x ↦ by
    obtain ⟨v, hv⟩ := hp (x - x₀)
    rw [show x = x₀ + p v by rw [hv, add_sub_cancel], toFun_add, toFun_add, h, h₀]
  have hd : θ.dirs = θ'.dirs := by rw [← signedPerm_right, h, signedPerm_right]
  have hs : θ.sign = θ'.sign := by rw [← signedPerm_left, h, signedPerm_left]
  cases θ
  cases θ'
  simp only [LatticeReflection.mk.injEq]
  exact ⟨hf, hd, hs⟩

end Ext

section Instances

open LatticeGauge SignedPerm

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)}

/-- **The coordinate site reflection is the reflection by the signed permutation `r_{e_μ}`**
(`ofSignedPerm`): `x_μ ↦ -x_μ` is the reflection in the normal `e_μ`. -/
theorem axisSite_eq_ofSignedPerm (μ : Fin d) (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ)
    (hn : (Pi.single μ 1 : Fin d → ℤ) ⬝ᵥ Pi.single μ 1 ∣ 2)
    (hΓ : ∀ v ∈ Γ, reflection (Pi.single μ 1) hn • v ∈ Γ) :
    axisSite μ hneg = ofSignedPerm (reflection (Pi.single μ 1) hn) (reflection_mul_self hn) hΓ := by
  cases d with
  | zero => exact μ.elim0
  | succ n =>
    have h : (axisSite μ hneg).signedPerm = reflection (Pi.single μ 1) hn := by
      refine SignedPerm.smul_injective fun x ↦ ?_
      rw [signedPerm_smul_eq, reflection_smul (R := ℤ)]
      funext i
      simp only [CubicalCochain.signedPerm_apply, axisSite, Equiv.refl_symm, Equiv.refl_apply]
      by_cases hi : i = μ
      · subst hi
        simp [dotProduct, Pi.single_apply]
        ring
      · simp [hi, dotProduct, Pi.single_apply]
    exact ext_of_signedPerm (p := QuotientAddGroup.mk' Γ) QuotientAddGroup.mk_surjective h 0
      (by simp [axisSite, ofSignedPerm])


/-- **The diagonal reflection is the reflection by `r_{e_τ - e_σ}` followed by a translation along
the normal** (`ofSignedPerm`, `translate`): the reflection in `x_τ - x_σ = k`. -/
theorem diagonal_eq_translate_ofSignedPerm {τ σ : Fin d} (k : ℤ)
    (hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ)
    (hn : (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ⬝ᵥ (Pi.single τ 1 - Pi.single σ 1) ∣ 2)
    (hΓ : ∀ v ∈ Γ, reflection (Pi.single τ 1 - Pi.single σ 1) hn • v ∈ Γ)
    (hv : ∀ x, (ofSignedPerm (reflection _ hn) (reflection_mul_self hn) hΓ).toFun
      (x + ((k • (Pi.single τ 1 - Pi.single σ 1) : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)) =
        (ofSignedPerm (reflection _ hn) (reflection_mul_self hn) hΓ).toFun x -
          ((k • (Pi.single τ 1 - Pi.single σ 1) : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)) :
    diagonal τ σ k hswap = (ofSignedPerm (reflection _ hn) (reflection_mul_self hn) hΓ).translate
      _ hv := by
  have hτσ : τ ≠ σ := by
    rintro rfl
    simp at hn
  cases d with
  | zero => exact τ.elim0
  | succ n =>
    have h : (diagonal τ σ k hswap).signedPerm = reflection _ hn := by
      refine SignedPerm.smul_injective fun x ↦ ?_
      have hnn : (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ⬝ᵥ
          (Pi.single τ 1 - Pi.single σ 1) = 2 := by
        simp [dotProduct_sub, hτσ, hτσ.symm]
      have hnx : (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ⬝ᵥ x = x τ - x σ := by
        simp [sub_dotProduct]
      rw [signedPerm_smul_eq, reflection_smul (R := ℤ)]
      simp only [Int.cast_id, hnn, hnx]
      funext i
      simp only [CubicalCochain.signedPerm_apply, diagonal, Equiv.symm_swap, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Units.val_one, one_mul]
      by_cases hi : i = τ
      · subst hi
        simp [hτσ]
      · by_cases hj : i = σ
        · subst hj
          simp [hi]
        · simp [hi, hj, Equiv.swap_apply_of_ne_of_ne]
    exact ext_of_signedPerm (p := QuotientAddGroup.mk' Γ) QuotientAddGroup.mk_surjective
      h 0 (by simp [diagonal, ofSignedPerm, diagRefl])

end Instances

end CubicalCochain.LatticeReflection

namespace SignedPerm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℤ} (hn : n ⬝ᵥ n ∣ 2)

include hn in
/-- **A reflection fixes its mirror**: `r_n v = v` for `n ⬝ᵥ v = 0`. -/
theorem reflection_smul_of_dotProduct_eq_zero {v : ι → ℤ} (hv : n ⬝ᵥ v = 0) :
    reflection n hn • v = v := by
  rw [reflection_smul (R := ℤ)]
  simp [hv]

include hn in
/-- **A reflection reverses its normal**: `r_n n = -n`. -/
theorem reflection_smul_self : reflection n hn • n = -n := by
  have hc : 2 / (n ⬝ᵥ n) * (n ⬝ᵥ n) = 2 := Int.ediv_mul_cancel hn
  rw [reflection_smul (R := ℤ)]
  simp only [Int.cast_id]
  rw [hc, two_smul]
  abel

end SignedPerm

namespace CubicalCochain

open SignedPerm

variable {n : ℕ} {S : AddSubgroup (Fin (n + 1) → ℤ)} {m : Fin (n + 1) → ℤ} (hm : m ⬝ᵥ m ∣ 2)
  (hS : ∀ v ∈ S, m ⬝ᵥ v = 0)

/-- **The reflection of a cylinder in its plane `0`**: `[v] ↦ [r_m v]` on `ℤⁿ⁺¹ ⧸ S`, `S ⊆ m^⊥`,
with the linear part the reflection in `m` (`signedPerm_planeRefl`). It fixes the sites of height
`0` (`planeRefl_of_planeHeight_eq_zero`) and reverses the heights (`planeHeight_planeRefl`). -/
noncomputable def planeRefl : LatticeReflection fun i ↦ planeCylinderHom S (Pi.single i 1) :=
  LatticeReflection.ofSignedPerm (Γ := S) (reflection m hm) (reflection_mul_self hm)
    fun v hv ↦ by rwa [reflection_smul_of_dotProduct_eq_zero hm (hS v hv)]

theorem signedPerm_planeRefl : (planeRefl hm hS).signedPerm = reflection m hm :=
  rfl

theorem planeRefl_planeCylinderHom (v : Fin (n + 1) → ℤ) :
    (planeRefl hm hS).toFun (planeCylinderHom S v) = planeCylinderHom S (reflection m hm • v) :=
  rfl

/-- **The reflection moves a site by its height along the normal**: `θ x = x - h(x) m`. -/
theorem planeRefl_toFun_eq_sub (x : PlaneCylinder S) :
    (planeRefl hm hS).toFun x = x - planeHeight hS x • planeCylinderHom S m := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    change planeCylinderHom S (reflection m hm • y) =
      planeCylinderHom S y - planeHeight hS (planeCylinderHom S y) • planeCylinderHom S m
    rw [reflection_smul (R := ℤ), planeHeight_planeCylinderHom, map_sub, map_zsmul]
    simp only [Int.cast_id]

/-- **The reflection fixes the sites of height `0`.** -/
theorem planeRefl_of_planeHeight_eq_zero (x : PlaneCylinder S) (hx : planeHeight hS x = 0) :
    (planeRefl hm hS).toFun x = x := by
  rw [planeRefl_toFun_eq_sub, hx, zero_smul, sub_zero]

/-- **The reflection reverses the heights.** -/
theorem planeHeight_planeRefl (x : PlaneCylinder S) :
    planeHeight hS ((planeRefl hm hS).toFun x) = -planeHeight hS x :=
  (height_toFun_of_level hm (planeHeight_planeCylinderHom hS) QuotientAddGroup.mk_surjective
    (signedPerm_planeRefl hm hS) ⟨0, map_zero _⟩ (planeRefl_of_planeHeight_eq_zero hm hS) x).trans
      (by ring)

include hm in
/-- **The normal read on the cylinder has the height `2`.** -/
theorem planeHeight_normal : planeHeight hS (planeCylinderHom S m) = 2 := by
  rw [planeHeight_planeCylinderHom]
  exact Int.ediv_mul_cancel hm

/-- **The reflection reverses the translations along the normal.** -/
theorem planeRefl_add_zsmul_normal (x : PlaneCylinder S) (k : ℤ) :
    (planeRefl hm hS).toFun (x + k • planeCylinderHom S m) =
      (planeRefl hm hS).toFun x - k • planeCylinderHom S m := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    change planeCylinderHom S (reflection m hm • (y + k • m)) =
      planeCylinderHom S (reflection m hm • y) - k • planeCylinderHom S m
    rw [smul_add, smul_comm, reflection_smul_self hm, map_add, map_zsmul, map_neg, zsmul_neg,
      sub_eq_add_neg]

/-- **The reflection of a cylinder in its plane `k`** (`h (θ x) = 2k - h x`): `x ↦ θ x + k m`,
`θ` the reflection in the plane `0` (`planeRefl`). -/
noncomputable def planeSlabRefl (k : ℤ) :
    LatticeReflection fun i ↦ planeCylinderHom S (Pi.single i 1) :=
  (planeRefl hm hS).translate (k • planeCylinderHom S m) fun x ↦
    planeRefl_add_zsmul_normal hm hS x k

theorem signedPerm_planeSlabRefl (k : ℤ) :
    (planeSlabRefl hm hS k).signedPerm = reflection m hm :=
  rfl

theorem planeHeight_planeSlabRefl (k : ℤ) (x : PlaneCylinder S) :
    planeHeight hS ((planeSlabRefl hm hS k).toFun x) = 2 * k - planeHeight hS x := by
  rw [planeSlabRefl, LatticeReflection.translate_toFun, map_add, planeHeight_planeRefl, map_zsmul,
    planeHeight_normal hm, smul_eq_mul]
  ring

/-- **The steps in the mirror are fixed with the sign `1`**: for `mᵢ = 0` the reflection fixes the
direction `i`. -/
theorem planeRefl_dirs_sign_of_eq_zero {i : Fin (n + 1)} (hi : m i = 0) :
    (planeRefl hm hS).dirs i = i ∧ (planeRefl hm hS).sign i = 1 := by
  have h := reflection_smul_of_dotProduct_eq_zero hm (v := Pi.single i 1)
    (by rw [dotProduct_single, mul_one, hi])
  rw [SignedPerm.smul_single] at h
  have hd : (reflection m hm).right i = i := by
    by_contra hne
    have h1 := congrFun h i
    rw [Pi.single_eq_of_ne' hne, Pi.single_eq_same] at h1
    exact zero_ne_one h1
  refine ⟨hd, ?_⟩
  have h1 := congrFun h i
  rw [hd, Pi.single_eq_same, Pi.single_eq_same, Units.smul_def, smul_eq_mul, mul_one] at h1
  exact Units.ext h1

include hm in
/-- **The cells in the plane `o`** have their sites at the height `o` and their directions in the
mirror (`mᵢ = 0`). -/
theorem of_mem_collarCells_zero {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite}
    {o : ℤ} {k : ℕ} {c : CubicalCell (PlaneCylinder S) (Fin (n + 1)) k}
    (hc : c ∈ collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o k) :
    planeHeight hS c.site = o ∧ ∀ i ∈ (c.dirs : Finset (Fin (n + 1))), m i = 0 := by
  have hc' := (mem_collarCells hfin).1 hc
  have h1 := hc'.1
  have h2 := hc'.2
  simp only [CubicalCell.heightMin, CubicalCell.heightMax, sub_zero, add_zero] at h1 h2
  have hmin : ∑ i ∈ (c.dirs : Finset (Fin (n + 1))),
      min 0 (planeHeight hS (planeCylinderHom S (Pi.single i 1))) ≤ 0 :=
    Finset.sum_nonpos fun _ _ ↦ min_le_left _ _
  have hmax : 0 ≤ ∑ i ∈ (c.dirs : Finset (Fin (n + 1))),
      max 0 (planeHeight hS (planeCylinderHom S (Pi.single i 1))) :=
    Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  have hmin0 := (Finset.sum_eq_zero_iff_of_nonpos fun _ _ ↦ min_le_left _ _).1
    (by omega : ∑ i ∈ (c.dirs : Finset (Fin (n + 1))),
      min 0 (planeHeight hS (planeCylinderHom S (Pi.single i 1))) = 0)
  have hmax0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ le_max_left _ _).1
    (by omega : ∑ i ∈ (c.dirs : Finset (Fin (n + 1))),
      max 0 (planeHeight hS (planeCylinderHom S (Pi.single i 1))) = 0)
  refine ⟨by omega, fun i hi ↦ ?_⟩
  have ha := hmin0 i hi
  have hb := hmax0 i hi
  have hh : planeHeight hS (planeCylinderHom S (Pi.single i 1)) = 0 := by
    rw [min_eq_iff] at ha
    rw [max_eq_iff] at hb
    omega
  rw [planeHeight_planeCylinderHom, dotProduct_single, mul_one] at hh
  exact (mul_eq_zero.1 hh).resolve_left (two_div_dotProduct_self_pos hm).ne'

/-- **The cells in the plane `o` are carried by the reflection to their translates by `-o m`,
with orientation `1`**: their directions lie in the mirror and their sites have height `o`. -/
theorem cellMap_planeRefl_of_mem_collarCells {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite}
    {o : ℤ} {k : ℕ} {c : CubicalCell (PlaneCylinder S) (Fin (n + 1)) k}
    (hc : c ∈ collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o k) :
    (planeRefl hm hS).cellMap c = cellTranslate (-(o • planeCylinderHom S m)) c ∧
      cellSign (planeRefl hm hS) c = 1 := by
  obtain ⟨hsite, hm0⟩ := of_mem_collarCells_zero hm hS hc
  have hds := fun i hi ↦ planeRefl_dirs_sign_of_eq_zero hm hS (hm0 i hi)
  refine ⟨CubicalCell.ext ?_ ?_, ?_⟩
  · rw [LatticeReflection.cellMap_site, planeRefl_toFun_eq_sub hm hS, hsite]
    rw [Finset.sum_eq_zero fun i hi ↦ absurd (Finset.mem_filter.1 hi).2 (by
      rw [(hds i (Finset.mem_filter.1 hi).1).2]; decide), sub_zero, cellTranslate_site,
      sub_eq_add_neg]
  · refine Subtype.ext (Finset.ext fun i ↦ ?_)
    rw [LatticeReflection.coe_cellMap_dirs, Finset.mem_map_equiv, cellTranslate_dirs]
    constructor
    · intro hi
      rw [LatticeReflection.dirs_symm_apply] at hi
      have h' := (hds _ hi).1
      rw [(planeRefl hm hS).dirs_dirs] at h'
      rwa [← h'] at hi
    · intro hi
      rw [LatticeReflection.dirs_symm_apply, (hds i hi).1]
      exact hi
  · change orientation (R := ℤ) (planeRefl hm hS).dirs (planeRefl hm hS).sign
      (c.dirs : Finset (Fin (n + 1))) = 1
    simp only [orientation]
    rw [Finset.prod_eq_one fun i hi ↦ by rw [(hds i hi).2]; rfl, one_mul]
    refine Finset.prod_eq_one fun a ha ↦ Finset.prod_eq_one fun b hb ↦ ?_
    rw [(hds a ha).1, (hds b hb).1]
    have hab : ¬(a < b ∧ b < a) := fun h ↦ lt_asymm h.1 h.2
    simp [hab]

/-- **A cell carried by the reflection in the plane `0` to its translate by `-o m`** is carried by
the reflection in the plane `a` to its translate by `(a - o) m`. -/
theorem cellMap_planeSlabRefl_of_cellMap_planeRefl (a : ℤ) {o : ℤ} {k : ℕ}
    {c : CubicalCell (PlaneCylinder S) (Fin (n + 1)) k}
    (hc : (planeRefl hm hS).cellMap c = cellTranslate (-(o • planeCylinderHom S m)) c) :
    (planeSlabRefl hm hS a).cellMap c = cellTranslate ((a - o) • planeCylinderHom S m) c := by
  rw [planeSlabRefl, LatticeReflection.translate_cellMap, hc]
  refine CubicalCell.ext ?_ rfl
  simp only [cellTranslate_site, sub_smul]
  abel

/-- **The cells in the plane `o` under the reflection in the plane `a`**: carried to their
translates by `(a - o) m`, with orientation `1`. -/
theorem cellMap_planeSlabRefl_of_mem_collarCells
    {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite} (a : ℤ) {o : ℤ} {k : ℕ}
    {c : CubicalCell (PlaneCylinder S) (Fin (n + 1)) k}
    (hc : c ∈ collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 o k) :
    (planeSlabRefl hm hS a).cellMap c = cellTranslate ((a - o) • planeCylinderHom S m) c ∧
      cellSign (planeSlabRefl hm hS a) c = 1 :=
  ⟨cellMap_planeSlabRefl_of_cellMap_planeRefl hm hS a
    (cellMap_planeRefl_of_mem_collarCells hm hS hc).1,
    (cellMap_planeRefl_of_mem_collarCells hm hS hc).2⟩

/-- **The reflection in the plane `a` reverses the translations of cells along the normal.** -/
theorem cellMap_planeSlabRefl_cellTranslate (a j : ℤ) {k : ℕ}
    (c : CubicalCell (PlaneCylinder S) (Fin (n + 1)) k) :
    (planeSlabRefl hm hS a).cellMap (cellTranslate (j • planeCylinderHom S m) c) =
      cellTranslate (-(j • planeCylinderHom S m)) ((planeSlabRefl hm hS a).cellMap c) := by
  refine CubicalCell.ext ?_ rfl
  simp only [LatticeReflection.cellMap_site, cellTranslate_site, cellTranslate_dirs]
  rw [planeSlabRefl, LatticeReflection.translate_toFun, LatticeReflection.translate_toFun,
    planeRefl_add_zsmul_normal]
  simp only [LatticeReflection.translate_sign, LatticeReflection.translate_dirs]
  abel

end CubicalCochain

/-! ### Directions, signs and orientations -/

namespace CubicalCochain

variable {ι ι' : Type*} [LinearOrder ι] [LinearOrder ι'] {R : Type*} [CommRing R]

/-- **The orientation splits into the signs and the inversions.** -/
theorem orientation_eq_prod_mul (σ : ι ≃ ι') (s : ι → ℤˣ) (I : Finset ι) :
    orientation (R := R) σ s I = (∏ i ∈ I, ((s i : ℤ) : R)) * orientation σ (fun _ ↦ 1) I := by
  simp only [orientation, Units.val_one, Int.cast_one, Finset.prod_const_one, one_mul]

end CubicalCochain

namespace CubicalCochain.LatticeReflection

variable {X ι : Type*} [AddCommGroup X] [DecidableEq ι] {e : ι → X}

/-- **The direction and sign of a step** read off the image of a unit vector under the linear
part. -/
theorem dirs_sign_of_signedPerm_smul_single (θ : LatticeReflection e) {i j : ι} {s : ℤˣ}
    (h : θ.signedPerm • (Pi.single i 1 : ι → ℤ) = (s : ℤ) • Pi.single j 1) :
    θ.dirs i = j ∧ θ.sign i = s := by
  rw [signedPerm_smul_single] at h
  have hd : θ.dirs i = j := by
    by_contra hne
    have h1 := congrFun h (θ.dirs i)
    simp only [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, smul_eq_mul, mul_one,
      mul_zero] at h1
    exact Units.ne_zero _ h1
  refine ⟨hd, ?_⟩
  have h1 := congrFun h j
  rw [hd] at h1
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
  exact Units.ext h1

end CubicalCochain.LatticeReflection
