/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalSlabChessboard
public import GibbsMeasure.Model.AbelianGauge.IsometryInsertion

/-!
# The quarter turn of the diagonal torus and the chessboard estimate in the direction `ℓ₊`

The quarter turn `(x₀, x₁, x₂) ↦ (x₁, -x₀, x₂)` is a lattice isometry `D(a, b, c) → D(b, a, c)`
(`AbelianGauge.quarterTurn`, from `CubicalCochain.LatticeIsometry.quotientSignedPerm`, the
isometry of quotient lattices of a signed permutation). It carries the antidiagonal level
`ℓ₊ = x₀ + x₁` of `D(a, b, c)` to the diagonal level `ℓ₋ = x₀ - x₁` of `D(b, a, c)`, so the open
antidiagonal slabs (`LatticeGauge.antidiagSlabSites`, `LatticeGauge.antidiagSlabCells`) to the
open diagonal slabs (`chamberEquiv_quarterTurn_mem_diagSlabSites_iff`,
`cellMap_quarterTurn_mem_diagSlabCells_iff`). Its linear part is the product of two
reflections, so it has a linear spin intertwiner of sign `+1`
(`AffineSignedPerm.spinMatrix_reflection_mul_reflection`, `quarterTurnSpin_conj`). It pulls the
antiperiodic background of `D(b, a, c)` back to that of `D(a, b, c)` up to the gauge `-1` on the
diagonal level `0`
(`diagTorusBackground_eq_pullbackLinkField_quarterTurn`). Hence the chamber functional of
`D(a, b, c)` is that of `D(b, a, c)` of the turned insertions (`quarterTurnIns`,
`chamberFunctional_quarterTurnIns`), and the chessboard estimate in the direction `ℓ₋` of
`D(b, a, c)` (`norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold`) is the estimate in the
direction `ℓ₊` of `D(a, b, c)`, with the translation and the reflection read through the quarter
turn (`antidiagShiftAut`, `antidiagReflectAut`,
`norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold_antidiag`).

The translation `T₊` is native: the translation by `-g e₊` of `D(a, b, c)` (`antidiagShiftAut`);
its quarter-turn reading is a theorem (`antidiagShiftAut_eq_mulAutConj`): the quarter turn carries
`g e₊` to `g e₋` (`quarterTurn_add_antidiagStep`), its gauge depends on `ℓ₋` only
(`quarterTurnGauge_add_antidiagStep`), so the turned insertions intertwine the two translations
(`quarterTurnIns_shiftAut_apply`).

The reflection `Θ₊` is native: the reflection of the insertions (`LatticeReflection.reflectAut`)
of the antidiagonal mirror `θ₊ : (x₀, x₁, x₂) ↦ (-x₁, -x₀, x₂)` of `D(a, b, c)`
(`antidiagRefl`, from `CubicalCochain.LatticeReflection.quotientSignedPerm`) with normal
`e₀ + e₁`. The quarter-turn reading is a theorem (`antidiagReflectAut_eq_mulAutConj`): the quarter
turn intertwines `θ₊` with the diagonal mirror of `D(b, a, c)` (`antidiagRefl_trans_quarterTurn`),
carries the normal `e₀ + e₁` to `e₀ - e₁` (`signedPerm_quarterTurn_smul_unitNormal_antidiag`), and
its gauge depends on `ℓ₋` only (`quarterTurnGauge_comp_antidiagRefl`).

## Main results

* `AbelianGauge.chamberFunctional_quarterTurnIns`, `AbelianGauge.slabLocal_quarterTurnIns`.
* `AbelianGauge.antidiagShiftAut_eq_mulAutConj`, `AbelianGauge.antidiagReflectAut_eq_mulAutConj`.
* `AbelianGauge.norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold_antidiag`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), `eq:slab-chessboard-rectangular` (the torus `D(a, b, c)`, rectangular in the diagonal
  frame), §3.1 (lattice isometry covariance).
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Matrix ExteriorAlgebra

/-! ### Lattice isometries of quotient lattices from signed permutations -/

namespace CubicalCochain.LatticeIsometry

variable {ι : Type*} [DecidableEq ι] {Γ Γ' : AddSubgroup (ι → ℤ)}

/-- **The lattice isometry of quotient lattices of a signed permutation** `e i ↦ s i • e (σ i)` of
`ℤⁱ` carrying `Γ` onto `Γ'`. -/
def quotientSignedPerm (σ : ι ≃ ι) (s : ι → ℤˣ)
    (h : Γ.map (CubicalCochain.signedPerm σ s).toAddMonoidHom = Γ') :
    LatticeIsometry (fun i ↦ QuotientAddGroup.mk' Γ (Pi.single i 1))
      (fun i ↦ QuotientAddGroup.mk' Γ' (Pi.single i 1)) where
  toEquiv := (QuotientAddGroup.congr Γ Γ' (CubicalCochain.signedPerm σ s) h).toEquiv
  dirs := σ
  sign := s
  map_add_step x i := by
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      have hs : CubicalCochain.signedPerm σ s (Pi.single i 1) = (s i : ℤ) • Pi.single (σ i) 1 := by
        ext j
        rcases eq_or_ne j (σ i) with rfl | hj
        · simp [signedPerm_apply]
        · rw [signedPerm_apply, Pi.single_eq_of_ne (by rwa [Ne, Equiv.symm_apply_eq]), mul_zero,
            Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
      change ((CubicalCochain.signedPerm σ s (y + Pi.single i 1) : ι → ℤ) : (ι → ℤ) ⧸ Γ') =
        ((CubicalCochain.signedPerm σ s y : ι → ℤ) : (ι → ℤ) ⧸ Γ') +
          (s i : ℤ) • ((Pi.single (σ i) 1 : ι → ℤ) : (ι → ℤ) ⧸ Γ')
      rw [map_add, hs, QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul]

theorem quotientSignedPerm_mk (σ : ι ≃ ι) (s : ι → ℤˣ)
    (h : Γ.map (CubicalCochain.signedPerm σ s).toAddMonoidHom = Γ') (y : ι → ℤ) :
    (quotientSignedPerm σ s h).toFun (y : (ι → ℤ) ⧸ Γ) =
      ((CubicalCochain.signedPerm σ s y : ι → ℤ) : (ι → ℤ) ⧸ Γ') :=
  rfl

@[simp]
theorem quotientSignedPerm_dirs (σ : ι ≃ ι) (s : ι → ℤˣ)
    (h : Γ.map (CubicalCochain.signedPerm σ s).toAddMonoidHom = Γ') :
    (quotientSignedPerm σ s h).dirs = σ :=
  rfl

@[simp]
theorem quotientSignedPerm_sign (σ : ι ≃ ι) (s : ι → ℤˣ)
    (h : Γ.map (CubicalCochain.signedPerm σ s).toAddMonoidHom = Γ') :
    (quotientSignedPerm σ s h).sign = s :=
  rfl

end CubicalCochain.LatticeIsometry

namespace CubicalCochain.LatticeReflection

variable {ι : Type*} [DecidableEq ι] {Γ : AddSubgroup (ι → ℤ)}

/-- **The lattice reflection of a quotient lattice of an involutive signed permutation**
`e i ↦ s i • e (σ i)` of `ℤⁱ` carrying `Γ` onto itself (`σ² = 1`, `s ∘ σ = s`). -/
def quotientSignedPerm (σ : ι ≃ ι) (s : ι → ℤˣ)
    (h : Γ.map (CubicalCochain.signedPerm σ s).toAddMonoidHom = Γ) (hσ : ∀ i, σ (σ i) = i)
    (hs : ∀ i, s (σ i) = s i) :
    LatticeReflection fun i ↦ QuotientAddGroup.mk' Γ (Pi.single i 1) where
  toFun := (LatticeIsometry.quotientSignedPerm σ s h).toFun
  dirs := σ
  sign := s
  map_add_step := (LatticeIsometry.quotientSignedPerm σ s h).map_add_step
  toFun_toFun x := by
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      have hsym (i : ι) : σ.symm i = σ i := by rw [Equiv.symm_apply_eq, hσ]
      rw [LatticeIsometry.quotientSignedPerm_mk, LatticeIsometry.quotientSignedPerm_mk]
      congr 1
      funext j
      simp only [signedPerm_apply, hsym, hσ, hs, ← mul_assoc, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, one_mul]
  dirs_dirs := hσ
  sign_dirs := hs

theorem quotientSignedPerm_mk (σ : ι ≃ ι) (s : ι → ℤˣ)
    (h : Γ.map (CubicalCochain.signedPerm σ s).toAddMonoidHom = Γ) (hσ : ∀ i, σ (σ i) = i)
    (hs : ∀ i, s (σ i) = s i) (y : ι → ℤ) :
    (quotientSignedPerm σ s h hσ hs).toFun (y : (ι → ℤ) ⧸ Γ) =
      ((CubicalCochain.signedPerm σ s y : ι → ℤ) : (ι → ℤ) ⧸ Γ) :=
  rfl

end CubicalCochain.LatticeReflection

/-! ### Spin intertwiners of rotations -/

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s] {γ : Fin (n + 1) → Matrix s s ℂ}

/-- **The spin intertwiner of a product of two reflections** is linear with sign `+1`:
`(γ_{n₁} γ_{n₂}) γ_v (γ_{n₂} γ_{n₁}) = γ_{r₁ r₂ v}`, `nᵢ` the unit normals. -/
theorem spinMatrix_reflection_mul_reflection
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {m₁ m₂ : Fin (n + 1) → ℤ}
    (h₁ : m₁ ⬝ᵥ m₁ ∣ 2) (h₂ : m₂ ⬝ᵥ m₂ ∣ 2) (v : Fin (n + 1) → ℝ) :
    spinMatrix γ (unitNormal m₁) * spinMatrix γ (unitNormal m₂) * spinMatrix γ v *
        (spinMatrix γ (unitNormal m₂) * spinMatrix γ (unitNormal m₁)) =
      spinMatrix γ ((SignedPerm.reflection m₁ h₁ * SignedPerm.reflection m₂ h₂) • v) := by
  rw [mul_smul, reflection_smul_eq h₂, reflection_smul_eq h₁]
  calc _ = spinMatrix γ (unitNormal m₁) * (spinMatrix γ (unitNormal m₂) * spinMatrix γ v *
        spinMatrix γ (unitNormal m₂)) * spinMatrix γ (unitNormal m₁) := by
          simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [spinMatrix_mul_spinMatrix_mul hγγ (unitNormal_dotProduct_self h₂), Matrix.mul_neg,
        Matrix.neg_mul, spinMatrix_mul_spinMatrix_mul hγγ (unitNormal_dotProduct_self h₁),
        neg_neg]

/-- The spin intertwiner of a product of two reflections is invertible. -/
theorem spinMatrix_reflection_mul_reflection_mul
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {m₁ m₂ : Fin (n + 1) → ℤ}
    (h₁ : m₁ ⬝ᵥ m₁ ∣ 2) (h₂ : m₂ ⬝ᵥ m₂ ∣ 2) :
    spinMatrix γ (unitNormal m₁) * spinMatrix γ (unitNormal m₂) *
        (spinMatrix γ (unitNormal m₂) * spinMatrix γ (unitNormal m₁)) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (spinMatrix γ (unitNormal m₂)),
    spinMatrix_mul_self_of_dotProduct hγγ (unitNormal_dotProduct_self h₂), Matrix.one_mul,
    spinMatrix_mul_self_of_dotProduct hγγ (unitNormal_dotProduct_self h₁)]

end AffineSignedPerm

/-! ### The open antidiagonal slabs -/

namespace LatticeGauge

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ : Fin (n + 1)} {m : ℕ}
  (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ)

/-- **The chamber sites of the open antidiagonal slab `j`**: at the levels `j h + i`, `0 < i < h`,
of `ℓ₊ = x_τ + x_σ mod 2m`. -/
def antidiagSlabSites (h j : ℕ) : Set (((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) :=
  {x | ∃ i : ℕ, 1 ≤ i ∧ i + 1 ≤ h ∧
    antidiagCoord τ σ 0 hadd x.1 = ((j * h + i : ℕ) : ZMod (2 * m))}

/-- **The cells of the open antidiagonal slab `j`**: all their vertices are at levels in
`(j h, (j + 1) h)`; the vertex levels of a cell at `x` are `ℓ₊ x, …, ℓ₊ x + [τ ∈ dirs] +
[σ ∈ dirs]`. -/
def antidiagSlabCells (h j : ℕ) {k : ℕ} :
    Set (CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) k) :=
  open Classical in
  {c | ∃ i : ℕ, 1 ≤ i ∧
    i + (if τ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0) +
      (if σ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0) + 1 ≤ h ∧
    antidiagCoord τ σ 0 hadd c.site = ((j * h + i : ℕ) : ZMod (2 * m))}

end LatticeGauge

/-! ### The quarter turn `D(a, b, c) → D(b, a, c)` -/

namespace AbelianGauge

open AffineSignedPerm LatticeGauge

variable (a b c : ℕ)

/-- The quarter turn `(x₀, x₁, x₂) ↦ (x₁, -x₀, x₂)` carries the periods of `D(a, b, c)` onto
those of `D(b, a, c)`. -/
theorem map_diagTorus_quarterTurn :
    (diagTorus a b c).map
        (signedPerm (Equiv.swap (0 : Fin 3) 1) (Pi.mulSingle 0 (-1))).toAddMonoidHom =
      diagTorus b a c := by
  ext y
  rw [AddSubgroup.mem_map_equiv, mem_diagTorus, mem_diagTorus]
  have h0 : (signedPerm (Equiv.swap (0 : Fin 3) 1) (Pi.mulSingle 0 (-1))).symm y 0 = -y 1 := by
    simp [signedPerm, Pi.mulSingle_apply]
  have h1 : (signedPerm (Equiv.swap (0 : Fin 3) 1) (Pi.mulSingle 0 (-1))).symm y 1 = y 0 := by
    simp [signedPerm, Pi.mulSingle_apply]
  have h2 : (signedPerm (Equiv.swap (0 : Fin 3) 1) (Pi.mulSingle 0 (-1))).symm y 2 = y 2 := by
    simp [signedPerm, Pi.mulSingle_apply, Equiv.swap_apply_def]
  rw [h0, h1, h2, show -y 1 - y 0 = -(y 0 + y 1) by ring, dvd_neg,
    show -y 1 + y 0 = y 0 - y 1 by ring]
  tauto

/-- **The quarter turn** `(x₀, x₁, x₂) ↦ (x₁, -x₀, x₂)` as a lattice isometry
`D(a, b, c) → D(b, a, c)`: it carries `ℓ₊ = x₀ + x₁` to `ℓ₋ = x₀ - x₁`. -/
def quarterTurn :
    LatticeIsometry (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b c) (Pi.single μ 1))
      (fun μ ↦ QuotientAddGroup.mk' (diagTorus b a c) (Pi.single μ 1)) :=
  LatticeIsometry.quotientSignedPerm _ _ (map_diagTorus_quarterTurn a b c)

/-- The linear part of the quarter turn is the product of the reflections in `e₁^⊥` and in
`(e₀ - e₁)^⊥`. -/
theorem signedPerm_quarterTurn (h₁ : (Pi.single 1 1 : Fin 3 → ℤ) ⬝ᵥ Pi.single 1 1 ∣ 2)
    (h₂ : (Pi.single 0 1 + Pi.single 1 (-1) : Fin 3 → ℤ) ⬝ᵥ
      (Pi.single 0 1 + Pi.single 1 (-1)) ∣ 2) :
    (quarterTurn a b c).signedPerm =
      SignedPerm.reflection (Pi.single 1 1) h₁ *
        SignedPerm.reflection (Pi.single 0 1 + Pi.single 1 (-1)) h₂ := by
  rw [SignedPerm.reflection_single 1 h₁,
    SignedPerm.reflection_single_add_single_neg_one (by decide) h₂]
  refine SignedPerm.smul_injective fun x ↦ funext fun i ↦ ?_
  rw [mul_smul, SignedPerm.inl_smul, SignedPerm.inr_smul, SignedPerm.smul_apply]
  fin_cases i <;> simp [LatticeIsometry.signedPerm, quarterTurn, Pi.mulSingle_apply,
    Equiv.swap_apply_def]

@[simp]
theorem quarterTurn_dirs : (quarterTurn a b c).dirs = Equiv.swap 0 1 :=
  rfl

@[simp]
theorem quarterTurn_sign : (quarterTurn a b c).sign = Pi.mulSingle 0 (-1) :=
  rfl

theorem quarterTurn_mk (y : Fin 3 → ℤ) :
    (quarterTurn a b c).toFun (y : (Fin 3 → ℤ) ⧸ diagTorus a b c) =
      ((![y 1, -y 0, y 2] : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ diagTorus b a c) := by
  rw [quarterTurn, LatticeIsometry.quotientSignedPerm_mk]
  congr 1
  funext i
  fin_cases i <;> simp [signedPerm_apply, Equiv.swap_apply_def]

/-! ### The reflection in the antidiagonal mirror -/

/-- The reflection `(x₀, x₁, x₂) ↦ (-x₁, -x₀, x₂)` carries the periods of `D(a, b, c)` onto
themselves. -/
theorem map_diagTorus_antidiagRefl :
    (diagTorus a b c).map
        (signedPerm (Equiv.swap (0 : Fin 3) 1) ![-1, -1, 1]).toAddMonoidHom = diagTorus a b c := by
  ext y
  rw [AddSubgroup.mem_map_equiv, mem_diagTorus, mem_diagTorus]
  have h0 : (signedPerm (Equiv.swap (0 : Fin 3) 1) ![-1, -1, 1]).symm y 0 = -y 1 := by
    simp [signedPerm]
  have h1 : (signedPerm (Equiv.swap (0 : Fin 3) 1) ![-1, -1, 1]).symm y 1 = -y 0 := by
    simp [signedPerm]
  have h2 : (signedPerm (Equiv.swap (0 : Fin 3) 1) ![-1, -1, 1]).symm y 2 = y 2 := by
    simp [signedPerm, Equiv.swap_apply_def]
  rw [h0, h1, h2, show -y 1 - -y 0 = y 0 - y 1 by ring,
    show -y 1 + -y 0 = -(y 0 + y 1) by ring, dvd_neg]

/-- **The reflection of `D(a, b, c)` in the antidiagonal mirror `ℓ₊ = 0`**:
`(x₀, x₁, x₂) ↦ (-x₁, -x₀, x₂)`, linear part the reflection in `(e₀ + e₁)^⊥`. -/
def antidiagRefl :
    LatticeReflection fun μ ↦ QuotientAddGroup.mk' (diagTorus a b c) (Pi.single μ 1) :=
  LatticeReflection.quotientSignedPerm (Equiv.swap 0 1) ![-1, -1, 1]
    (map_diagTorus_antidiagRefl a b c) (fun i ↦ Equiv.swap_apply_self _ _ i) (by decide)

theorem antidiagRefl_mk (y : Fin 3 → ℤ) :
    (antidiagRefl a b c).toFun (y : (Fin 3 → ℤ) ⧸ diagTorus a b c) =
      ((![-y 1, -y 0, y 2] : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ diagTorus a b c) := by
  rw [antidiagRefl, LatticeReflection.quotientSignedPerm_mk]
  congr 1
  funext i
  fin_cases i <;> simp [signedPerm_apply, Equiv.swap_apply_def]

/-- The normal `e₀ + e₁` of the antidiagonal mirror. -/
theorem antidiagNormal_dvd : (Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℤ) ⬝ᵥ
    (Pi.single 0 1 + Pi.single 1 1) ∣ 2 := by
  rw [dotProduct_single_one_add_single_one_self (by decide)]

open Classical in
/-- **The quarter turn intertwines the antidiagonal mirror of `D(a, b, c)` with the diagonal
mirror of `D(b, a, c)`**: `φ ∘ θ₊ = θ₋ ∘ φ`. -/
theorem antidiagRefl_trans_quarterTurn [NeZero b] :
    (antidiagRefl a b c).toLatticeIsometry.trans (quarterTurn a b c) =
      (quarterTurn a b c).trans (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) b
        (smul_diagonal_mem_diagTorus b a c) (dvd_sub_of_mem_diagTorus b a c)
          0).toChamberSplit.refl.toLatticeIsometry := by
  refine LatticeIsometry.ext (Equiv.ext fun x ↦ ?_) rfl (funext fun i ↦ ?_)
  · induction x using QuotientAddGroup.induction_on with
    | H y =>
      have hd (z : Fin 3 → ℤ) : (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) b
          (smul_diagonal_mem_diagTorus b a c) (dvd_sub_of_mem_diagTorus b a c)
            0).toChamberSplit.refl.toFun (z : (Fin 3 → ℤ) ⧸ diagTorus b a c) =
          ((z ∘ Equiv.swap 0 1 : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ diagTorus b a c) := by
        refine (diagRefl_mk z).trans ?_
        simp
      change (quarterTurn a b c).toFun ((antidiagRefl a b c).toFun (y : _)) =
        (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) b
          (smul_diagonal_mem_diagTorus b a c) (dvd_sub_of_mem_diagTorus b a c)
            0).toChamberSplit.refl.toFun ((quarterTurn a b c).toFun (y : _))
      rw [antidiagRefl_mk, quarterTurn_mk, quarterTurn_mk, hd]
      congr 1
      funext i
      fin_cases i <;> simp [Equiv.swap_apply_def]
  · rw [LatticeIsometry.trans_sign, LatticeIsometry.trans_sign,
      LatticeReflection.toLatticeIsometry_sign, LatticeReflection.toLatticeIsometry_sign,
      LatticeReflection.toLatticeIsometry_dirs, quarterTurn_sign, quarterTurn_dirs]
    change (![-1, -1, 1] : Fin 3 → ℤˣ) i *
        (Pi.mulSingle 0 (-1) : Fin 3 → ℤˣ) (Equiv.swap 0 1 i) =
      (Pi.mulSingle 0 (-1) : Fin 3 → ℤˣ) i * 1
    fin_cases i <;> decide

/-! ### The seams under the quarter turn -/

/-- **The quarter turn pulls the diagonal seam of `D(b, a, c)` back to the antidiagonal seam of
`D(a, b, c)`.** -/
theorem pullbackLinkField_quarterTurn_diagCoordSeam :
    pullbackLinkField (quarterTurn a b c) (diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus b a c)) =
      antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus a b c) := by
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [pullbackLinkField_linkEquiv, antidiagCoordSeam_linkEquiv, antidiagCoord_mk, quarterTurn_mk]
    fin_cases ν
    · simp only [Fin.zero_eta, Fin.isValue, quarterTurn_sign, quarterTurn_dirs,
        Pi.mulSingle_eq_same, Equiv.swap_apply_left, ↓reduceIte, Units.val_neg, Units.val_one]
      rw [QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_sub, diagCoordSeam_linkEquiv,
        diagCoord_mk]
      simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_eq_same,
        Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide), eq_neg_iff_add_eq_zero]
      push_cast
      ring_nf
      split_ifs <;> simp_all
    · have hne : (1 : ℤˣ) ≠ -1 := by decide
      simp only [Fin.mk_one, Fin.isValue, quarterTurn_sign, quarterTurn_dirs,
        Pi.mulSingle_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide), Equiv.swap_apply_right, hne,
        ↓reduceIte, sub_zero, Units.val_one, zpow_one]
      rw [diagCoordSeam_linkEquiv, diagCoord_mk]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eq_neg_iff_add_eq_zero]
      push_cast
      ring_nf
      split_ifs <;> simp_all
    · have hne : (1 : ℤˣ) ≠ -1 := by decide
      simp only [Fin.reduceFinMk, Fin.isValue, quarterTurn_sign, quarterTurn_dirs,
        Pi.mulSingle_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide), hne, ↓reduceIte, sub_zero,
        Units.val_one, zpow_one,
        Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide)
          (show (2 : Fin 3) ≠ 1 by decide)]
      rw [diagCoordSeam_linkEquiv]
      simp

/-- The level gauge `-1` on the diagonal level `0` of `D(a, b, c)`. -/
abbrev quarterTurnGauge : (Fin 3 → ℤ) ⧸ diagTorus a b c → Circle :=
  diagLevelGauge (dvd_sub_of_mem_diagTorus a b c) fun z ↦ if z = 0 then -1 else 1

/-- **The quarter turn pulls the antidiagonal seam of `D(b, a, c)` back to the diagonal seam of
`D(a, b, c)` up to the gauge `-1` on the diagonal level `0`.** -/
theorem pullbackLinkField_quarterTurn_antidiagCoordSeam :
    pullbackLinkField (quarterTurn a b c)
        (antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus b a c)) =
      diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus a b c) *
        gaugeLinkField (QuotientAddGroup.mk' (diagTorus a b c)) (quarterTurnGauge a b c) := by
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [pullbackLinkField_linkEquiv, Pi.mul_apply, diagCoordSeam_linkEquiv,
      gaugeLinkField_diagLevelGauge_linkEquiv _ (by decide), diagCoord_mk, quarterTurn_mk]
    have hne : (1 : ℤˣ) ≠ -1 := by decide
    fin_cases ν
    · simp only [Fin.zero_eta, Fin.isValue, quarterTurn_sign, quarterTurn_dirs,
        Pi.mulSingle_eq_same, Equiv.swap_apply_left, ↓reduceIte, Units.val_neg, Units.val_one]
      rw [QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_sub, antidiagCoordSeam_linkEquiv,
        antidiagCoord_mk]
      simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_eq_same,
        Pi.single_eq_of_ne (show (0 : Fin 3) ≠ 1 by decide), eq_neg_iff_add_eq_zero]
      push_cast
      obtain ⟨L, hL⟩ : ∃ L : ZMod (2 * a), ((y 0 : ℤ) : ZMod (2 * a)) =
          ((y 1 : ℤ) : ZMod (2 * a)) + L := ⟨_, (add_sub_cancel _ _).symm⟩
      rw [hL]
      ring_nf
      split_ifs <;> simp_all
    · simp only [Fin.mk_one, Fin.isValue, quarterTurn_sign, quarterTurn_dirs,
        Pi.mulSingle_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide), Equiv.swap_apply_right, hne,
        ↓reduceIte, sub_zero, Units.val_one, zpow_one]
      rw [antidiagCoordSeam_linkEquiv, antidiagCoord_mk]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eq_neg_iff_add_eq_zero]
      push_cast
      obtain ⟨L, hL⟩ : ∃ L : ZMod (2 * a), ((y 0 : ℤ) : ZMod (2 * a)) =
          ((y 1 : ℤ) : ZMod (2 * a)) + L := ⟨_, (add_sub_cancel _ _).symm⟩
      rw [hL]
      ring_nf
      split_ifs <;> simp_all [sub_eq_zero, neg_add_eq_zero]
    · simp only [Fin.reduceFinMk, Fin.isValue, quarterTurn_sign, quarterTurn_dirs,
        Pi.mulSingle_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide), hne, ↓reduceIte, sub_zero,
        Units.val_one, zpow_one,
        Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide)
          (show (2 : Fin 3) ≠ 1 by decide)]
      rw [antidiagCoordSeam_linkEquiv]
      simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, false_and,
        or_false, ↓reduceIte, add_zero, inv_mul_cancel, mul_one]

/-- **The quarter turn pulls the seam of `x₂` of `D(b, a, c)` back to that of `D(a, b, c)`.** -/
theorem pullbackLinkField_quarterTurn_axisCoordSeam :
    pullbackLinkField (quarterTurn a b c) (axisCoordSeam 2 (dvd_two_of_mem_diagTorus b a c)) =
      axisCoordSeam 2 (dvd_two_of_mem_diagTorus a b c) := by
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [pullbackLinkField_linkEquiv, quarterTurn_mk]
    simp only [axisCoordSeam_linkEquiv]
    have hne : (1 : ℤˣ) ≠ -1 := by decide
    fin_cases ν
    · simp only [Fin.zero_eta, Fin.isValue, quarterTurn_sign, quarterTurn_dirs,
        Pi.mulSingle_eq_same, Equiv.swap_apply_left, ↓reduceIte, Units.val_neg, Units.val_one]
      simp
    · simp only [Fin.mk_one, Fin.isValue, quarterTurn_sign, quarterTurn_dirs,
        Pi.mulSingle_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide), Equiv.swap_apply_right, hne,
        ↓reduceIte, sub_zero, Units.val_one, zpow_one]
      simp
    · simp only [Fin.reduceFinMk, Fin.isValue, quarterTurn_sign, quarterTurn_dirs,
        Pi.mulSingle_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide), hne, ↓reduceIte, sub_zero,
        Units.val_one, zpow_one,
        Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide)
          (show (2 : Fin 3) ≠ 1 by decide)]
      simp [axisCoord_mk]

/-- **The antiperiodic background of `D(a, b, c)` is the pulled-back antiperiodic background of
`D(b, a, c)` up to the gauge `-1` on the diagonal level `0`.** -/
theorem diagTorusBackground_eq_pullbackLinkField_quarterTurn :
    diagTorusBackground a b c 1 1 1 =
      pullbackLinkField (quarterTurn a b c) (diagTorusBackground b a c 1 1 1) *
        gaugeLinkField (QuotientAddGroup.mk' (diagTorus a b c)) (quarterTurnGauge a b c) := by
  have hg : quarterTurnGauge a b c * quarterTurnGauge a b c = 1 := by
    funext x
    simp only [Pi.mul_apply, Pi.one_apply, diagLevelGauge]
    split_ifs <;> simp
  have hD : gaugeLinkField (QuotientAddGroup.mk' (diagTorus a b c)) (quarterTurnGauge a b c) *
      gaugeLinkField (QuotientAddGroup.mk' (diagTorus a b c)) (quarterTurnGauge a b c) = 1 := by
    rw [← gaugeLinkField_mul, hg, gaugeLinkField_one]
  simp only [diagTorusBackground, zpow_one]
  rw [pullbackLinkField_mul, pullbackLinkField_mul, pullbackLinkField_quarterTurn_diagCoordSeam,
    pullbackLinkField_quarterTurn_antidiagCoordSeam, pullbackLinkField_quarterTurn_axisCoordSeam]
  calc _ = diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus a b c) *
        antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus a b c) *
          axisCoordSeam 2 (dvd_two_of_mem_diagTorus a b c) * 1 := by rw [mul_one]
    _ = _ := by rw [← hD]; ac_rfl

/-! ### Slabs under the quarter turn -/

theorem diagCoord_quarterTurn (x : (Fin 3 → ℤ) ⧸ diagTorus a b c) :
    diagCoord 0 1 0 (dvd_sub_of_mem_diagTorus b a c) ((quarterTurn a b c).toFun x) =
      antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus a b c) x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [quarterTurn_mk, diagCoord_mk, antidiagCoord_mk]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    ring

/-- **The quarter turn carries the open antidiagonal slabs of `D(a, b, c)` to the open diagonal
slabs of `D(b, a, c)`**: chamber sites. -/
theorem chamberEquiv_quarterTurn_mem_diagSlabSites_iff (h j : ℕ)
    (x : ((Fin 3 → ℤ) ⧸ diagTorus a b c) × SignedPerm (Fin 3)) :
    chamberEquiv (quarterTurn a b c).toEquiv (quarterTurn a b c).signedPerm x ∈
        diagSlabSites (dvd_sub_of_mem_diagTorus b a c) h j ↔
      x ∈ antidiagSlabSites (dvd_add_of_mem_diagTorus a b c) h j := by
  change (∃ i : ℕ, 1 ≤ i ∧ i + 1 ≤ h ∧ diagCoord 0 1 0 (dvd_sub_of_mem_diagTorus b a c)
    ((quarterTurn a b c).toFun x.1) = _) ↔ _
  rw [diagCoord_quarterTurn]
  rfl

open Classical in
/-- **The quarter turn carries the open antidiagonal slabs of `D(a, b, c)` to the open diagonal
slabs of `D(b, a, c)`**: cells. -/
theorem cellMap_quarterTurn_mem_diagSlabCells_iff (h j : ℕ) {k : ℕ}
    (q : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) k) :
    (quarterTurn a b c).cellMap q ∈ diagSlabCells (dvd_sub_of_mem_diagTorus b a c) h j ↔
      q ∈ antidiagSlabCells (dvd_add_of_mem_diagTorus a b c) h j := by
  have h0 : (0 : Fin 3) ∈ (((quarterTurn a b c).cellMap q).dirs : Finset (Fin 3)) ↔
      (1 : Fin 3) ∈ (q.dirs : Finset (Fin 3)) := by
    rw [LatticeIsometry.coe_cellMap_dirs, Finset.mem_map_equiv, quarterTurn_dirs,
      Equiv.symm_swap, Equiv.swap_apply_left]
  have h1 : (1 : Fin 3) ∈ (((quarterTurn a b c).cellMap q).dirs : Finset (Fin 3)) ↔
      (0 : Fin 3) ∈ (q.dirs : Finset (Fin 3)) := by
    rw [LatticeIsometry.coe_cellMap_dirs, Finset.mem_map_equiv, quarterTurn_dirs,
      Equiv.symm_swap, Equiv.swap_apply_right]
  have hsum : ∑ i ∈ (q.dirs : Finset (Fin 3)) with (quarterTurn a b c).sign i = -1,
      QuotientAddGroup.mk' (diagTorus b a c) (Pi.single ((quarterTurn a b c).dirs i) 1) =
      if (0 : Fin 3) ∈ (q.dirs : Finset (Fin 3)) then
        QuotientAddGroup.mk' (diagTorus b a c) (Pi.single 1 1) else 0 := by
    have hf : (q.dirs : Finset (Fin 3)).filter (fun i ↦ (quarterTurn a b c).sign i = -1) =
        (q.dirs : Finset (Fin 3)).filter (fun i ↦ i = 0) := by
      refine Finset.filter_congr fun i _ ↦ ?_
      rw [quarterTurn_sign]
      rcases eq_or_ne i 0 with rfl | hi
      · simp
      · rw [Pi.mulSingle_eq_of_ne hi]
        exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hi⟩
    rw [hf, Finset.sum_filter, Finset.sum_ite_eq']
    simp
  have hc : diagCoord 0 1 0 (dvd_sub_of_mem_diagTorus b a c) ((quarterTurn a b c).cellMap q).site =
      antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus a b c) q.site +
        ((if (0 : Fin 3) ∈ (q.dirs : Finset (Fin 3)) then 1 else 0 : ℕ) : ZMod (2 * b)) := by
    rw [LatticeIsometry.cellMap_site, hsum, ← diagCoord_quarterTurn]
    split_ifs
    · rw [sub_eq_add_neg, ← map_neg, QuotientAddGroup.mk'_apply, diagCoord_add_mk]
      simp
    · simp
  constructor
  · rintro ⟨i, hi1, hih, hq⟩
    refine ⟨i, hi1, by simp only [h0, h1] at hih; omega, ?_⟩
    simp only [h1] at hq
    rw [hc] at hq
    push_cast at hq ⊢
    exact add_right_cancel hq
  · rintro ⟨i, hi1, hih, hq⟩
    refine ⟨i, hi1, by simp only [h0, h1]; omega, ?_⟩
    simp only [h1]
    rw [hc, hq]
    push_cast
    ring

/-! ### The insertions under the quarter turn -/

theorem quarterTurn_normal₁ : (Pi.single 1 1 : Fin 3 → ℤ) ⬝ᵥ Pi.single 1 1 ∣ 2 := by
  rw [dotProduct_single_one_self]
  exact one_dvd 2

theorem quarterTurn_normal₂ :
    (Pi.single 0 1 + Pi.single 1 (-1) : Fin 3 → ℤ) ⬝ᵥ (Pi.single 0 1 + Pi.single 1 (-1)) ∣ 2 := by
  rw [dotProduct_single_one_add_single_neg_one_self (by decide)]

section Insertions

variable {s : Type*} [Fintype s] [DecidableEq s]

/-- The spin intertwiner of the quarter turn, `γ_{e₁} γ_{(e₀ - e₁)/√2} = (1 - γ₀ γ₁) / √2`
up to the order of the factors. -/
abbrev quarterTurnSpin (γ : Fin 3 → Matrix s s ℂ) : Matrix s s ℂ :=
  spinMatrix γ (unitNormal (Pi.single 1 1)) *
    spinMatrix γ (unitNormal (Pi.single 0 1 + Pi.single 1 (-1)))

/-- The inverse spin intertwiner of the quarter turn. -/
abbrev quarterTurnSpin' (γ : Fin 3 → Matrix s s ℂ) : Matrix s s ℂ :=
  spinMatrix γ (unitNormal (Pi.single 0 1 + Pi.single 1 (-1))) *
    spinMatrix γ (unitNormal (Pi.single 1 1))

variable {γ : Fin 3 → Matrix s s ℂ}
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

include hγγ in
theorem quarterTurnSpin_mul : quarterTurnSpin γ * quarterTurnSpin' γ = 1 :=
  spinMatrix_reflection_mul_reflection_mul hγγ quarterTurn_normal₁ quarterTurn_normal₂

include hγγ in
/-- **The quarter turn has a linear spin intertwiner** of sign `+1`. -/
theorem quarterTurnSpin_conj (v : Fin 3 → ℝ) :
    quarterTurnSpin γ * spinMatrix γ v * quarterTurnSpin' γ =
      spinMatrix γ ((quarterTurn a b c).signedPerm • v) := by
  rw [signedPerm_quarterTurn a b c quarterTurn_normal₁ quarterTurn_normal₂]
  exact spinMatrix_reflection_mul_reflection hγγ _ _ v

variable [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b c)] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a c)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b c) × SignedPerm (Fin 3)) × s)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a c) × SignedPerm (Fin 3)) × s)] (r : ℝ)

variable (s) in
open Classical in
/-- **The insertions of `D(a, b, c)` read on `D(b, a, c)`** by the quarter turn, after the gauge
`-1` on the diagonal level `0`: the transport of `chamberFunctional_quarterTurnIns`, typed with
the multiplication of the commutative monoid of insertions. -/
def quarterTurnIns : @MulEquiv (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b c)) r)
    (ConfigEven s (QuotientAddGroup.mk' (diagTorus b a c)) r)
    (@MulOne.toMul _ (@MulOneClass.toMulOne _ (@Monoid.toMulOneClass _
      (@CommMonoid.toMonoid _ inferInstance))))
    (@MulOne.toMul _ (@MulOneClass.toMulOne _ (@Monoid.toMulOneClass _
      (@CommMonoid.toMonoid _ inferInstance)))) :=
  (gaugeAut s (QuotientAddGroup.mk' (diagTorus a b c)) r (quarterTurnGauge a b c)).trans
    (isometryIns (quarterTurn a b c) (quarterTurnSpin_mul hγγ))

open Classical in
/-- **The functional of `D(a, b, c)` is that of `D(b, a, c)` of the turned insertions**, both
with the antiperiodic background. -/
theorem chamberFunctional_quarterTurnIns (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r)
    (G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b c)) r) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b c)) γ w ρ M
        (diagTorusBackground a b c 1 1 1) r (fun q ↦ (G q : ExteriorAlgebra ℂ _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus b a c)) γ w ρ M
        (diagTorusBackground b a c 1 1 1) r
          (fun q ↦ (quarterTurnIns a b c s hγγ r G q : ExteriorAlgebra ℂ _)) := by
  rw [diagTorusBackground_eq_pullbackLinkField_quarterTurn, chamberFunctional_gaugeAut,
    chamberFunctional_isometryIns _ w ρ M _ hr (quarterTurnSpin_mul hγγ)
      (quarterTurnSpin_conj a b c hγγ)]
  rfl

open Classical in
/-- **The turned insertions of an open antidiagonal slab of `D(a, b, c)` are local in the open
diagonal slab of `D(b, a, c)`.** -/
theorem slabLocal_quarterTurnIns {h j : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b c)) r}
    (hG : IsLocalIns (antidiagSlabCells (dvd_add_of_mem_diagTorus a b c) h j)
      (antidiagSlabCells (dvd_add_of_mem_diagTorus a b c) h j)
      (antidiagSlabSites (dvd_add_of_mem_diagTorus a b c) h j) G) :
    SlabLocal (dvd_sub_of_mem_diagTorus b a c) s r h j (quarterTurnIns a b c s hγγ r G) := by
  have h' := (hG.gaugeAut (quarterTurnGauge a b c)).isometryIns (quarterTurn a b c)
    (quarterTurnSpin_mul hγγ)
  refine h'.mono (fun d hd ↦ ?_) (fun d hd ↦ ?_) (fun y hy ↦ ?_)
  · rw [← (quarterTurn a b c).cellMap_cellInv d]
    exact (cellMap_quarterTurn_mem_diagSlabCells_iff a b c h j _).2 hd
  · rw [← (quarterTurn a b c).cellMap_cellInv d]
    exact (cellMap_quarterTurn_mem_diagSlabCells_iff a b c h j _).2 hd
  · rw [← Equiv.apply_symm_apply
      (chamberEquiv (quarterTurn a b c).toEquiv (quarterTurn a b c).signedPerm) y]
    exact (chamberEquiv_quarterTurn_mem_diagSlabSites_iff a b c h j _).2 hy

end Insertions

/-- **The quarter turn carries the translation by `g e₊` of `D(a, b, c)` to the translation by
`g e₋` of `D(b, a, c)`**: `q (x + g e₊) = q x + g e₋`, `q (x₀, x₁, x₂) = (x₁, -x₀, x₂)`. -/
theorem quarterTurn_add_antidiagStep (g : ℕ) (x : (Fin 3 → ℤ) ⧸ diagTorus a b c) :
    (quarterTurn a b c).toEquiv (x + QuotientAddGroup.mk' (diagTorus a b c)
      ((g : ℤ) • (Pi.single 0 1 + Pi.single 1 1))) =
      (quarterTurn a b c).toEquiv x +
        QuotientAddGroup.mk' (diagTorus b a c) (diagStep (τ := 0) (σ := 1) g) := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_add]
    change (quarterTurn a b c).toFun _ = (quarterTurn a b c).toFun _ + _
    rw [quarterTurn_mk, quarterTurn_mk, ← QuotientAddGroup.mk_add]
    congr 1
    funext i
    fin_cases i
    · simp [diagStep]
    · simp [diagStep]
      ring
    · simp [diagStep]

/-- **The gauge of the quarter turn is invariant under the translations along `e₊`**: it depends
on the diagonal level `ℓ₋` only. -/
theorem quarterTurnGauge_add_antidiagStep (g : ℕ) (x : (Fin 3 → ℤ) ⧸ diagTorus a b c) :
    quarterTurnGauge a b c (x + QuotientAddGroup.mk' (diagTorus a b c)
      ((g : ℤ) • (Pi.single 0 1 + Pi.single 1 1))) = quarterTurnGauge a b c x := by
  simp only [quarterTurnGauge, diagLevelGauge, QuotientAddGroup.mk'_apply, diagCoord_add_mk]
  simp

/-! ### The translation of the direction `ℓ₊` -/

section PlusShift

variable {s : Type*} [Fintype s] [DecidableEq s] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b c)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b c) × SignedPerm (Fin 3)) × s)] (r : ℝ)

variable (s) in
open Classical in
/-- **The translation of the insertions of `D(a, b, c)` down by one antidiagonal slab** of width
`2g`: `T₊ = T_{g e₊}⁻¹`, the translation by `-g e₊`, `e₊ = e₀ + e₁` (the source's translation of
the antidiagonal slabs, QED3.tex 31a47c5 L2025–2030). Its quarter-turn reading, the diagonal
translation of `D(b, a, c)`, is a theorem (`antidiagShiftAut_eq_mulAutConj`). -/
abbrev antidiagShiftAut (g : ℕ) :
    @MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b c)) r)
      (@MulOne.toMul _ (@MulOneClass.toMulOne _ (@Monoid.toMulOneClass _
        (@CommMonoid.toMonoid _ inferInstance)))) :=
  (shiftAut (s := s) (p := QuotientAddGroup.mk' (diagTorus a b c)) (r := r)
    (QuotientAddGroup.mk' (diagTorus a b c) ((g : ℤ) • (Pi.single 0 1 + Pi.single 1 1))))⁻¹

omit [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b c) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- The translation by one antidiagonal slab has order `2N`: `2N g e₊ = b e₊` is a period. -/
theorem antidiagShiftAut_pow {g N : ℕ} (hb : b = N * (2 * g)) :
    antidiagShiftAut a b c s r g ^ (2 * N) = 1 := by
  have ha : (2 * N) • QuotientAddGroup.mk' (diagTorus a b c)
      ((g : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) = 0 := by
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    convert smul_antidiagonalNormal_mem_diagTorus (a : ℤ) b c using 1
    rw [← natCast_zsmul, smul_smul, hb]
    push_cast
    ring_nf
  rw [antidiagShiftAut, inv_pow, shiftAut_pow, ha, shiftAut_zero, inv_one]

end PlusShift

/-! ### The chessboard estimate in the direction `ℓ₊` -/

section Plus

variable {s : Type*} [Fintype s] [DecidableEq s] {γ : Fin 3 → Matrix s s ℂ}
  (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b c)] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a c)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b c) × SignedPerm (Fin 3)) × s)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a c) × SignedPerm (Fin 3)) × s)] (r : ℝ)

open Classical in
/-- **The turned insertions intertwine the translations by `g e₊` of `D(a, b, c)` and by `g e₋` of
`D(b, a, c)`** (`gaugeAut_shiftAut_apply`, `quarterTurnGauge_add_antidiagStep`,
`isometryIns_shiftAut_apply`). -/
theorem quarterTurnIns_shiftAut_apply (g : ℕ)
    (G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b c)) r) :
    quarterTurnIns a b c s hγγ r (shiftAut (QuotientAddGroup.mk' (diagTorus a b c)
      ((g : ℤ) • (Pi.single 0 1 + Pi.single 1 1))) G) =
      shiftAut (QuotientAddGroup.mk' (diagTorus b a c) (diagStep (τ := 0) (σ := 1) g))
        (quarterTurnIns a b c s hγγ r G) := by
  have hq : (fun x ↦ quarterTurnGauge a b c (x + QuotientAddGroup.mk' (diagTorus a b c)
      ((g : ℤ) • (Pi.single 0 1 + Pi.single 1 1)))) = quarterTurnGauge a b c :=
    funext (quarterTurnGauge_add_antidiagStep a b c g)
  change isometryIns (quarterTurn a b c) (quarterTurnSpin_mul hγγ)
      (gaugeAut s _ r (quarterTurnGauge a b c) (shiftAut _ G)) =
    shiftAut _ (isometryIns (quarterTurn a b c) (quarterTurnSpin_mul hγγ)
      (gaugeAut s _ r (quarterTurnGauge a b c) G))
  rw [gaugeAut_shiftAut_apply, hq,
    isometryIns_shiftAut_apply _ _ (quarterTurn_add_antidiagStep a b c g)]

open Classical in
/-- **The translation of the direction `ℓ₊` read through the quarter turn** is the diagonal
translation of `D(b, a, c)`: `T₊ = qT⁻¹ T₋ qT` (`quarterTurnIns_shiftAut_apply`). -/
theorem antidiagShiftAut_eq_mulAutConj (g : ℕ) :
    antidiagShiftAut a b c s r g = MeasureTheory.GibbsMeasure.mulAutConj
      (quarterTurnIns a b c s hγγ r) (diagShiftAut (s := s) (r := r) (Γ := diagTorus b a c)
        (τ := 0) (σ := 1) g) := by
  have key : MeasureTheory.GibbsMeasure.mulAutConj (quarterTurnIns a b c s hγγ r)
      (shiftAut (s := s) (p := QuotientAddGroup.mk' (diagTorus b a c)) (r := r)
        (QuotientAddGroup.mk' (diagTorus b a c) (diagStep (τ := 0) (σ := 1) g))) =
      shiftAut (QuotientAddGroup.mk' (diagTorus a b c)
        ((g : ℤ) • (Pi.single 0 1 + Pi.single 1 1))) :=
    MulEquiv.ext fun x ↦ by
      rw [MeasureTheory.GibbsMeasure.mulAutConj_apply, ← quarterTurnIns_shiftAut_apply,
        MulEquiv.symm_apply_apply]
  rw [antidiagShiftAut, diagShiftAut, map_inv, key]


variable (s) in
open Classical in
include hγ hγγ in
/-- **The reflection of the insertions of `D(a, b, c)` in the antidiagonal mirror `ℓ₊ = 0`**:
the reflection of the insertions (`LatticeReflection.reflectAut`) of the antidiagonal mirror
`antidiagRefl`, normal `e₀ + e₁`; it is the diagonal reflection of `D(b, a, c)` read through the
quarter turn (`antidiagReflectAut_eq_mulAutConj`). -/
abbrev antidiagReflectAut : @MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b c)) r)
    (@MulOne.toMul _ (@MulOneClass.toMulOne _ (@Monoid.toMulOneClass _
      (@CommMonoid.toMonoid _ inferInstance)))) :=
  (antidiagRefl a b c).reflectAut (r := r) (antidiagNormal_dvd) hγ hγγ

omit [Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a c)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b c) × SignedPerm (Fin 3)) × s)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a c) × SignedPerm (Fin 3)) × s)] in
omit [DecidableEq s] in
include hγ in
/-- The spin intertwiner of the quarter turn is unitary: `S' = Sᴴ`. -/
theorem conjTranspose_quarterTurnSpin : (quarterTurnSpin γ)ᴴ = quarterTurnSpin' γ := by
  rw [quarterTurnSpin, quarterTurnSpin', conjTranspose_mul, (spinMatrix_isHermitian hγ _).eq,
    (spinMatrix_isHermitian hγ _).eq]

omit [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b c)] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a c)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b c) × SignedPerm (Fin 3)) × s)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a c) × SignedPerm (Fin 3)) × s)] in
/-- **The quarter turn carries the normal of `ℓ₊` to that of `ℓ₋`**:
`R (e₀ + e₁)/√2 = (e₀ - e₁)/√2`, `R` the linear part of the quarter turn. -/
theorem signedPerm_quarterTurn_smul_unitNormal_antidiag :
    (quarterTurn a b c).signedPerm • unitNormal (Pi.single 0 1 + Pi.single 1 1 : Fin 3 → ℤ) =
      unitNormal (Pi.single 0 1 + Pi.single 1 (-1)) := by
  funext i
  rw [SignedPerm.smul_apply]
  fin_cases i <;>
    simp [unitNormal, dotProduct, Fin.sum_univ_three, LatticeIsometry.signedPerm, quarterTurn,
      Pi.mulSingle_apply, Equiv.swap_apply_def, Pi.single_apply]

omit [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b c)] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a c)] in
/-- **The gauge of the quarter turn is invariant under the antidiagonal reflection**: it depends
on `ℓ₋ = x₀ - x₁`, which `θ₊` fixes. -/
theorem quarterTurnGauge_comp_antidiagRefl :
    quarterTurnGauge a b c ∘ (antidiagRefl a b c).toFun = quarterTurnGauge a b c := by
  funext x
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [Function.comp_apply, antidiagRefl_mk, quarterTurnGauge, diagLevelGauge, diagLevelGauge,
      diagCoord_mk, diagCoord_mk]
    congr 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a c) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The antidiagonal reflection is the diagonal reflection of `D(b, a, c)` read through the
quarter turn**: `Θ₊ = qT⁻¹ Θ₋ qT`, `qT` the gauge `-1` on the diagonal level `0` followed by the
quarter turn (`quarterTurnIns`). -/
theorem antidiagReflectAut_eq_mulAutConj [NeZero b] :
    antidiagReflectAut a b c s hγ hγγ r = MeasureTheory.GibbsMeasure.mulAutConj
      (quarterTurnIns a b c s hγγ r) (diagReflectAut (r := r) (by decide)
        (smul_diagonal_mem_diagTorus b a c) (dvd_sub_of_mem_diagTorus b a c) hγ hγγ) := by
  refine MulEquiv.ext fun G ↦ ?_
  rw [MeasureTheory.GibbsMeasure.mulAutConj_apply, eq_comm, MulEquiv.symm_apply_eq]
  simp only [quarterTurnIns, MulEquiv.trans_apply]
  rw [← isometryIns_reflectAut (quarterTurn a b c) (antidiagRefl_trans_quarterTurn a b c)
    (conjTranspose_quarterTurnSpin hγ) (quarterTurnSpin_mul hγγ)
    (by rw [quarterTurnSpin_conj a b c hγγ, signedPerm_quarterTurn_smul_unitNormal_antidiag]; rfl)
    antidiagNormal_dvd
    (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) b (smul_diagonal_mem_diagTorus b a c)
      (dvd_sub_of_mem_diagTorus b a c) 0).toChamberSplit.normal_dvd hγ hγγ,
    LatticeReflection.reflectAut_gaugeAut, quarterTurnGauge_comp_antidiagRefl]

omit [Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a c)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a c) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The chessboard estimate in the direction `ℓ₊` of `D(a, b, c)`** with the antiperiodic
background, for `b = N · 2g` and even insertions `Y_z` local in the open antidiagonal slab
`0 < x₀ + x₁ < 2g`: `‖Z(∏_z T₊^{-z} Y_z)‖^{2N} ≤ ∏_z ‖Z(Fold₊ Y_z)‖`, the translation `T₊` and the
reflection `Θ₊` those of the direction `ℓ₋` of `D(b, a, c)` read through the quarter turn. -/
theorem norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold_antidiag [NeZero b]
    {g N : ℕ} [NeZero N] (hb : b = N * (2 * g)) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    {Y : ZMod (2 * N) → ConfigEven s (QuotientAddGroup.mk' (diagTorus a b c)) r}
    (hY : ∀ j, IsLocalIns (antidiagSlabCells (dvd_add_of_mem_diagTorus a b c) (2 * g) 0)
      (antidiagSlabCells (dvd_add_of_mem_diagTorus a b c) (2 * g) 0)
      (antidiagSlabSites (dvd_add_of_mem_diagTorus a b c) (2 * g) 0) (Y j)) :
    ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b c)) γ w ρ M
        (diagTorusBackground a b c 1 1 1) r
        (fun q ↦ ((∏ z : ZMod (2 * N),
          ((antidiagShiftAut a b c s r g)⁻¹ ^ z.val) (Y z)) q : _))‖ ^ (2 * N) ≤
      ∏ z : ZMod (2 * N), ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b c)) γ w ρ M
        (diagTorusBackground a b c 1 1 1) r (fun q ↦ (MeasureTheory.GibbsMeasure.slabFold
          (𝒜 := ConfigEven s (QuotientAddGroup.mk' (diagTorus a b c)) r) N
          (antidiagShiftAut a b c s r g) (antidiagReflectAut a b c s hγ hγγ r) (Y z) q :
            _))‖ := by
  let _ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a c) := Fintype.ofEquiv _ (quarterTurn a b c).toEquiv
  let _ : LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus b a c) × SignedPerm (Fin 3)) × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  rw [antidiagShiftAut_eq_mulAutConj a b c hγγ r, antidiagReflectAut_eq_mulAutConj]
  have hprod : quarterTurnIns a b c s hγγ r (∏ z : ZMod (2 * N),
      ((MeasureTheory.GibbsMeasure.mulAutConj (quarterTurnIns a b c s hγγ r)
        (diagShiftAut (s := s) (r := r) (Γ := diagTorus b a c) (τ := 0) (σ := 1) g))⁻¹ ^
          z.val) (Y z)) =
      ∏ z : ZMod (2 * N), ((diagShiftAut (s := s) (r := r) (Γ := diagTorus b a c) (τ := 0)
        (σ := 1) g)⁻¹ ^ z.val) (quarterTurnIns a b c s hγγ r (Y z)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun z _ ↦ by
      rw [MeasureTheory.GibbsMeasure.mulAutConj_inv_pow_apply, MulEquiv.apply_symm_apply]
  rw [chamberFunctional_quarterTurnIns a b c hγγ r w ρ M hr]
  simp only [chamberFunctional_quarterTurnIns a b c hγγ r w ρ M hr]
  rw [hprod]
  simp only [MeasureTheory.GibbsMeasure.map_slabFold_mulAutConj]
  exact norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold b a c hb hγ hγγ hw hρ M hr
    (fun j ↦ slabLocal_quarterTurnIns a b c hγγ r (hY j))

end Plus

end AbelianGauge
