/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerLineLift
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovariance
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColour

/-!
# The operator of the `1`-forms at a background and the energy of the lift

T. Bałaban, CMP 99 (1985), 389, (3.26): at a background `U` the operator of the `1`-forms is
`T_U = ½ Cᴴ C + D R Dᴴ + Qᴴ W Q` with the covariant curl and differences of `R(U) = Ad U`, the
Landau projection `R` of the gauge average and the line sums `Q`. Here it is the carrier's
`Multiscale.multiscaleOneFormOperator` at the colour field `Ad U` in the coordinates of an
orthonormal basis `b` of the Lie algebra (`selfAdjoint.adjointColour`).

`T_U` is positive semidefinite for `a ≥ 0` and on the torus
`⟨v, T_U v⟩ ≤ ½ ‖C v‖² + ‖Dᴴ v‖² + ∑ W ‖Q v‖²` (`Multiscale.posSemidef_multiscaleOneFormOperator`,
`Multiscale.re_star_dotProduct_multiscaleOneFormOperator_univ_le`, at every field and averaging).

* `transportShift_adjointColour_mulVec`, `covariantCurlMatrix_adjointColour_mulVec`,
  `conjTranspose_torusDiffMatrix_adjointColour_mulVec`: on the coordinates of a Lie-algebra
  valued field the colour shift, curl and divergence at `Ad U` are those of `U` acting by
  conjugation.
* `sum_repr_curl_add_div_towerLiftFrame_le`, `sum_repr_curl_add_div_towerLift_le`: the curl and
  divergence energy at `U` of a framed column of the tower lift, and of the lift
  `J y = ∑_c Ad(u_c⁻¹) (Ψ_c ⊗ Ad(g_c) y_c)` (bounded overlap), `O(m^{d-2}) ∑ ‖y_c‖²_b` uniformly
  in `N` and `K`.
* `towerLineSum_mulVec`, `sum_levelBondWeight_mul_norm_towerLineSum_sq`: the line sums
  `Q = m^d · toMatrix Q^B_i(U)` on the bonds of the uniform geometry and their averaging energy
  `a m^{d-2} ∑_c ‖P_i(U) Y (c)‖²_b`.
* `exists_re_star_dotProduct_multiscaleOneFormOperator_towerLift_le`: rs17 (14.14) at a
  background, `⟨J y, T_U J y⟩ ≤ C m^{d-2} ∑_c ‖y_c‖²_b` for every averaging `Q'` and `a ≥ 0`,
  together with the defect of the lift; no gauge fixing.
* `exists_sq_mul_sum_repr_sq_le_re_star_dotProduct_towerLineSum_inv_mulVec`: reduction of rs17
  (14.15) at a background to the invertibility of `T_U` (owed: covariant principal coercivity,
  rs17 O-1 / N1.1): `(1 - χ² ε)² ∑_c ‖y_c‖²_b ≤ C m^{-(d+4)} ⟨ỹ, Q T_U⁻¹ Qᴴ ỹ⟩`.
* `towerLineSum_one_eq`, `isUnit_multiscaleOneFormOperator_towerLineSum_one`: at `U = 1` the line
  sums are `levelLineSumMatrix` and `T_1` is invertible for the axial cell sum, `a > 0`, `N > 3`
  (the witness of the invertibility hypothesis above).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The differences of a column along its bond** (the Lipschitz normal profile,
`sum_liftNormalProfile_val_add_one_sub_sq_le`): for a bond `c` whose block has its layer,
`∑_x (Ψ_c(x + e_μ) - Ψ_c(x))² ≤ 2 · 73² · 16^{d-1} m^d` along `μ = dir c`, `m = L^j`. -/
theorem sum_liftProfile_add_single_dir_sub_sq_le {S : Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) (c : LevelBond S L k Ω)
    (hl : layer k Ω c.1.1.2 = c.1.1.1) :
    ∑ x, (liftProfile L k Ω c c.1.2 (x + Pi.single c.1.2 1) - liftProfile L k Ω c c.1.2 x) ^ 2 ≤
      2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι := by
  have hL : 0 < L := hgeom.one_le
  have hjk : (c.1.1.1 : ℕ) ≤ k := Nat.lt_succ_iff.1 c.1.1.1.2
  have hLn : L ^ (c.1.1.1 : ℕ) ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  have hmn : L ^ (c.1.1.1 : ℕ) ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hLn
  have hm0 : 0 < L ^ (c.1.1.1 : ℕ) := pow_pos hL _
  have hm : (0 : ℝ) < (L : ℝ) ^ (c.1.1.1 : ℕ) := by positivity
  set m : ℝ := (L : ℝ) ^ (c.1.1.1 : ℕ) with hmdef
  set ψ : ι → ZMod n → ℝ := fun ν s ↦ liftFactor L k Ω c.1.1.1 c.1.1.2 c.1.2 ν s with hψ
  have hw : ∀ z, liftProfile L k Ω c c.1.2 z = m * ∏ ν, ψ ν (z ν) := fun z ↦ by
    rw [liftProfile_self]
    rfl
  have hsq : ∀ ν, ∑ s, ψ ν s ^ 2 = ∑ s, liftFactor L k Ω c.1.1.1 c.1.1.2 c.1.2 ν
      (s + c.1.1.2 ν) ^ 2 := fun ν ↦
    (Fintype.sum_equiv (Equiv.addRight (c.1.1.2 ν)) _ _ fun s ↦ rfl).symm
  have h1 : ∀ ν ∈ univ.erase c.1.2, ∑ s, ψ ν s ^ 2 ≤ 16 * m := fun ν hν ↦ by
    have hν' : ν ≠ c.1.2 := (mem_erase.1 hν).1
    rw [hsq]
    simp only [liftFactor, hν', ↓reduceIte, add_sub_cancel_right]
    have := sum_liftTentProfile_val_sq_le (m := L ^ (c.1.1.1 : ℕ)) hmn
    push_cast at this
    exact this
  have h0 : ∑ s, (ψ c.1.2 (s + 1) - ψ c.1.2 s) ^ 2 ≤ 2 * 73 ^ 2 / m := by
    have e : ∑ s, (ψ c.1.2 (s + 1) - ψ c.1.2 s) ^ 2 =
        ∑ s : ZMod n, (liftNormalProfile (L ^ (c.1.1.1 : ℕ)) (s + 1).val -
          liftNormalProfile (L ^ (c.1.1.1 : ℕ)) s.val) ^ 2 := by
      refine Fintype.sum_equiv (Equiv.subRight (c.1.1.2 c.1.2)) _ _ fun s ↦ ?_
      simp only [hψ, liftFactor, ↓reduceIte, hl, Equiv.subRight_apply, sub_add_eq_add_sub]
    rw [e]
    have := sum_liftNormalProfile_val_add_one_sub_sq_le hm0 hmn
    push_cast at this
    exact this
  have hnn : ∀ ν, 0 ≤ ∑ s, ψ ν s ^ 2 := fun ν ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod : ∏ ν ∈ univ.erase c.1.2, ∑ s, ψ ν s ^ 2 ≤ (16 * m) ^ (Fintype.card ι - 1) := by
    rw [← card_univ, ← card_erase_of_mem (mem_univ c.1.2), ← prod_const]
    exact prod_le_prod₀ (fun ν _ ↦ hnn ν) h1
  have e : ∑ x, (liftProfile L k Ω c c.1.2 (x + Pi.single c.1.2 1) -
      liftProfile L k Ω c c.1.2 x) ^ 2 = m ^ 2 * ((∑ s, (ψ c.1.2 (s + 1) - ψ c.1.2 s) ^ 2) *
        ∏ ν ∈ univ.erase c.1.2, ∑ s, ψ ν s ^ 2) := by
    simp only [hw, ← mul_sub, mul_pow, ← mul_sum]
    rw [Fintype.sum_prod_add_single_sub_prod_sq ψ c.1.2 1]
  rw [e]
  have hd1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨c.1.2⟩
  calc m ^ 2 * ((∑ s, (ψ c.1.2 (s + 1) - ψ c.1.2 s) ^ 2) *
        ∏ ν ∈ univ.erase c.1.2, ∑ s, ψ ν s ^ 2)
      ≤ m ^ 2 * (2 * 73 ^ 2 / m * (16 * m) ^ (Fintype.card ι - 1)) := by
        gcongr
    _ = 2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) * m ^ Fintype.card ι := by
        rw [mul_pow]
        rw [show m ^ Fintype.card ι = m * m ^ (Fintype.card ι - 1) by
          rw [← pow_succ']; congr 1; omega]
        field_simp

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [DecidableEq ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {n : ℕ} [NeZero n] (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
  (hτ : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)

/-- The colour field `Ad U` of a background. -/
local notation "𝒰" U => fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)

/-- **The colour shift at `Ad U`** on the coordinates of a Lie-algebra valued field `ω`:
`(S_ν ω)(x) = U(x, ν) ω(x + e_ν) U(x, ν)⋆`. -/
theorem transportShift_adjointColour_mulVec
    (U : LatticeLink (ι → ZMod n) ι → unitary A) (ν : ι) (ω : (ι → ZMod n) → selfAdjoint A)
    (x : ι → ZMod n) (α : κ) :
    (transportShift (Pi.single · 1) (𝒰 U) ν *ᵥ fun r ↦ ((b.repr (ω r.1) r.2 : ℝ) : ℂ)) (x, α) =
      ((b.repr (selfAdjoint.unitaryConjLinear (U ⟨x, ν⟩) (ω (x + Pi.single ν 1))) α : ℝ) :
        ℂ) := by
  have h := congrArg (fun z : EuclideanSpace ℂ κ ↦ z α)
    (euclideanField_transportShift_mulVec (Pi.single · 1) (𝒰 U) ν
      (fun r ↦ ((b.repr (ω r.1) r.2 : ℝ) : ℂ)) x)
  simp only at h
  rw [show euclideanField (fun r : (ι → ZMod n) × κ ↦ ((b.repr (ω r.1) r.2 : ℝ) : ℂ))
      (x + Pi.single ν 1) = WithLp.toLp 2 fun a ↦ (b.repr (ω (x + Pi.single ν 1)) a : ℂ) from rfl,
    selfAdjoint.adjointColour_toLp] at h
  exact h

/-- **The colour curl at `Ad U`** on the coordinates of a Lie-algebra valued `1`-form `Y`:
`(C Y)(x, μ, ν) = Ad U(x, μ) Y(x + e_μ, ν) - Y(x, ν) - (Ad U(x, ν) Y(x + e_ν, μ) - Y(x, μ))`. -/
theorem covariantCurlMatrix_adjointColour_mulVec
    (U : LatticeLink (ι → ZMod n) ι → unitary A) (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A)
    (x : ι → ZMod n) (μ ν : ι) (α : κ) :
    (covariantCurlMatrix (Pi.single · 1) (𝒰 U) *ᵥ
        fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ((x, (μ, ν)), α) =
      ((b.repr (selfAdjoint.unitaryConjLinear (U ⟨x, μ⟩) (Y ⟨x + Pi.single μ 1, ν⟩) -
          Y ⟨x, ν⟩ - (selfAdjoint.unitaryConjLinear (U ⟨x, ν⟩) (Y ⟨x + Pi.single ν 1, μ⟩) -
            Y ⟨x, μ⟩)) α : ℝ) : ℂ) := by
  rw [covariantCurlMatrix_mulVec]
  simp only [covariantStep, sub_mulVec, one_mulVec, Pi.sub_apply]
  rw [transportShift_adjointColour_mulVec b hτ hb U μ (fun y ↦ Y ⟨y, ν⟩),
    transportShift_adjointColour_mulVec b hτ hb U ν (fun y ↦ Y ⟨y, μ⟩)]
  simp only [map_sub, Finsupp.coe_sub, Pi.sub_apply]
  push_cast
  ring

/-- **The colour divergence at `Ad U`** on the coordinates of a Lie-algebra valued `1`-form `Y`:
`(Dᴴ Y)(y) = ∑_ν (Ad U(y - e_ν, ν)⁻¹ Y(y - e_ν, ν) - Y(y, ν))`. -/
theorem conjTranspose_torusDiffMatrix_adjointColour_mulVec
    (U : LatticeLink (ι → ZMod n) ι → unitary A) (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A)
    (y : ι → ZMod n) (α : κ) :
    ((torusDiffMatrix (𝒰 U))ᴴ *ᵥ fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) (y, α) =
      ((b.repr (∑ ν, (selfAdjoint.unitaryConjLinear (U ⟨y - Pi.single ν 1, ν⟩)⁻¹
          (Y ⟨y - Pi.single ν 1, ν⟩) - Y ⟨y, ν⟩)) α : ℝ) : ℂ) := by
  have hD : (torusDiffMatrix (𝒰 U))ᴴ *ᵥ (fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
      ∑ ν, (covariantStep (Pi.single · 1) (𝒰 U) ν)ᴴ *ᵥ
        fun r ↦ ((b.repr (Y ⟨r.1, ν⟩) r.2 : ℝ) : ℂ) := by
    funext r
    simp only [mulVec, dotProduct, conjTranspose_apply, Finset.sum_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun ν _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun i _ ↦ ?_
    rw [show torusDiffMatrix (𝒰 U) ((x, ν), i) r = covariantStep (Pi.single · 1) (𝒰 U) ν (x, i) r
      from covariantDiffMatrix_apply_eq _ _ x ν i r]
  rw [hD, Finset.sum_apply]
  have hν : ∀ ν, ((covariantStep (Pi.single · 1) (𝒰 U) ν)ᴴ *ᵥ
      fun r ↦ ((b.repr (Y ⟨r.1, ν⟩) r.2 : ℝ) : ℂ)) (y, α) =
      ((b.repr (selfAdjoint.unitaryConjLinear (U ⟨y - Pi.single ν 1, ν⟩)⁻¹
          (Y ⟨y - Pi.single ν 1, ν⟩) - Y ⟨y, ν⟩) α : ℝ) : ℂ) := fun ν ↦ by
    have h := congrArg (fun z : EuclideanSpace ℂ κ ↦ z α)
      (euclideanField_conjTranspose_transportShift_mulVec (Pi.single · 1) (𝒰 U) ν
        (fun r ↦ ((b.repr (Y ⟨r.1, ν⟩) r.2 : ℝ) : ℂ)) y)
    simp only [euclideanField, PiLp.toLp_apply] at h
    rw [selfAdjoint.star_adjointColour, selfAdjoint.adjointColour_toLp] at h
    simp only [covariantStep, conjTranspose_sub, conjTranspose_one, sub_mulVec, one_mulVec,
      Pi.sub_apply, h, map_sub, Finsupp.coe_sub]
    push_cast
    rfl
  simp only [hν, map_sum, map_sub, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_sub,
    Pi.sub_apply]
  push_cast
  rfl


/-! ### The norm of the coordinates -/

section Coordinates

omit [Fintype ι] [DecidableEq ι] [NeZero n] [DecidableEq κ] in
theorem sum_repr_add_sq_le (x y : selfAdjoint A) :
    ∑ α, b.repr (x + y) α ^ 2 ≤ 2 * ∑ α, b.repr x α ^ 2 + 2 * ∑ α, b.repr y α ^ 2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun α _ ↦ ?_
  rw [map_add, Finsupp.add_apply]
  nlinarith [sq_nonneg (b.repr x α - b.repr y α)]

omit [Fintype ι] [DecidableEq ι] [NeZero n] [DecidableEq κ] in
theorem sum_repr_sub_sq_le (x y : selfAdjoint A) :
    ∑ α, b.repr (x - y) α ^ 2 ≤ 2 * ∑ α, b.repr x α ^ 2 + 2 * ∑ α, b.repr y α ^ 2 := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun α _ ↦ ?_
  rw [map_sub, Finsupp.sub_apply]
  nlinarith [sq_nonneg (b.repr x α + b.repr y α)]

omit [Fintype ι] [DecidableEq ι] [NeZero n] [DecidableEq κ] in
theorem sum_repr_smul_sq (t : ℝ) (z : selfAdjoint A) :
    ∑ α, b.repr (t • z) α ^ 2 = t ^ 2 * ∑ α, b.repr z α ^ 2 := by
  rw [mul_sum]
  simp [map_smul, mul_pow]

omit [Fintype ι] [DecidableEq ι] [NeZero n] [DecidableEq κ] in
theorem sum_repr_finsetSum_sq_le {β : Type*} (s : Finset β) (z : β → selfAdjoint A) :
    ∑ α, b.repr (∑ j ∈ s, z j) α ^ 2 ≤ #s * ∑ j ∈ s, ∑ α, b.repr (z j) α ^ 2 := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun α _ ↦ ?_
  rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  exact sq_sum_le_card_mul_sum_sq

omit [Fintype ι] [DecidableEq ι] [NeZero n] in
include hτ hb in
/-- **The coordinates of an orthonormal basis are invariant under `Ad`**:
`∑_α (u z u⋆)_α² = τ (u z u⋆ u z u⋆) = τ (z z) = ∑_α z_α²`. -/
theorem sum_repr_unitaryConjLinear_sq (g : unitary A) (z : selfAdjoint A) :
    ∑ α, b.repr (selfAdjoint.unitaryConjLinear g z) α ^ 2 = ∑ α, b.repr z α ^ 2 := by
  have h1 := selfAdjoint.trace_mul_eq_sum_repr_mul hb (selfAdjoint.unitaryConjLinear g z)
    (selfAdjoint.unitaryConjLinear g z)
  have h2 := selfAdjoint.trace_mul_eq_sum_repr_mul hb z z
  simp only [sq]
  rw [← h1, ← h2, selfAdjoint.coe_unitaryConjLinear_apply]
  have hu : star (g : A) * g = 1 := Unitary.star_mul_self_of_mem g.2
  have e : (g : A) * z * star (g : A) * ((g : A) * z * star (g : A)) =
      (g : A) * ((z : A) * z * star (g : A)) := by
    simp only [mul_assoc, ← mul_assoc (star (g : A)) (g : A), hu, one_mul]
  rw [e, hτ, mul_assoc, hu, mul_one]

omit [Fintype ι] [DecidableEq ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- `‖u z u⋆ - z‖ ≤ 2 ‖u - 1‖ ‖z‖`. -/
theorem norm_unitaryConjLinear_sub_le (w : unitary A) (z : selfAdjoint A) :
    ‖((selfAdjoint.unitaryConjLinear w z - z : selfAdjoint A) : A)‖ ≤
      2 * ‖(w : A) - 1‖ * ‖(z : A)‖ := by
  have e : ((selfAdjoint.unitaryConjLinear w z - z : selfAdjoint A) : A) =
      ((w : A) - 1) * z * star (w : A) + z * star ((w : A) - 1) := by
    rw [AddSubgroupClass.coe_sub, selfAdjoint.coe_unitaryConjLinear_apply, star_sub, star_one]
    noncomm_ring
  rw [e]
  calc ‖((w : A) - 1) * z * star (w : A) + z * star ((w : A) - 1)‖
      ≤ ‖(w : A) - 1‖ * ‖(z : A)‖ * ‖star (w : A)‖ + ‖(z : A)‖ * ‖star ((w : A) - 1)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul₃_le) (norm_mul_le _ _))
    _ ≤ ‖(w : A) - 1‖ * ‖(z : A)‖ * 1 + ‖(z : A)‖ * ‖(w : A) - 1‖ := by
        rw [norm_star, norm_star]
        gcongr
        exact norm_coe_unitary_le_one w
    _ = 2 * ‖(w : A) - 1‖ * ‖(z : A)‖ := by ring

omit [Fintype ι] [DecidableEq ι] [NeZero n] [DecidableEq κ] in
/-- **`Ad w - 1` in the coordinates**: with the representation constant `χ` of `b`
(`exists_norm_sq_le_sum_repr_sq`), `∑_α (w z w⋆ - z)_α² ≤ 4 χ⁴ ‖w - 1‖² ∑_α z_α²`. -/
theorem sum_repr_unitaryConjLinear_sub_sq_le {χ : ℝ}
    (hχ : ∀ z : selfAdjoint A, ‖(z : A)‖ ^ 2 ≤ χ ^ 2 * ∑ a, b.repr z a ^ 2 ∧
      ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2) (w : unitary A) (z : selfAdjoint A) :
    ∑ α, b.repr (selfAdjoint.unitaryConjLinear w z - z) α ^ 2 ≤
      4 * χ ^ 4 * ‖(w : A) - 1‖ ^ 2 * ∑ α, b.repr z α ^ 2 := by
  have h1 := (hχ (selfAdjoint.unitaryConjLinear w z - z)).2
  have h2 := norm_unitaryConjLinear_sub_le w z
  have h3 := (hχ z).1
  have h0 : 0 ≤ ‖((selfAdjoint.unitaryConjLinear w z - z : selfAdjoint A) : A)‖ := norm_nonneg _
  calc ∑ α, b.repr (selfAdjoint.unitaryConjLinear w z - z) α ^ 2
      ≤ χ ^ 2 * ‖((selfAdjoint.unitaryConjLinear w z - z : selfAdjoint A) : A)‖ ^ 2 := h1
    _ ≤ χ ^ 2 * (2 * ‖(w : A) - 1‖ * ‖(z : A)‖) ^ 2 := by gcongr
    _ = 4 * χ ^ 2 * ‖(w : A) - 1‖ ^ 2 * ‖(z : A)‖ ^ 2 := by ring
    _ ≤ 4 * χ ^ 2 * ‖(w : A) - 1‖ ^ 2 * (χ ^ 2 * ∑ α, b.repr z α ^ 2) := by gcongr
    _ = _ := by ring

end Coordinates

/-! ### The frames of the columns -/

section Frame

omit [Fintype ι] [NeZero n] in
theorem coe_unitary_inv (g : unitary A) : ((g⁻¹ : unitary A) : A) = star (g : A) := by
  rw [← Unitary.star_eq_inv, Unitary.coe_star]

omit [Fintype ι] [NeZero n] in
/-- **The curl in a frame**: the colour curl at `U` of `Ad(u⁻¹) Y` is `Ad(u(x)⁻¹)` of the curl at
the gauge transform `W = u U u⁻¹` of `Y`. -/
theorem curl_frameConjInv (U : LatticeLink (ι → ZMod n) ι → unitary A)
    (u : (ι → ZMod n) → unitary A) (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A)
    (x : ι → ZMod n) (μ ν : ι) :
    selfAdjoint.unitaryConjLinear (U ⟨x, μ⟩) (frameConjInv u Y ⟨x + Pi.single μ 1, ν⟩) -
        frameConjInv u Y ⟨x, ν⟩ -
      (selfAdjoint.unitaryConjLinear (U ⟨x, ν⟩) (frameConjInv u Y ⟨x + Pi.single ν 1, μ⟩) -
        frameConjInv u Y ⟨x, μ⟩) =
    selfAdjoint.unitaryConjLinear (u x)⁻¹
      (selfAdjoint.unitaryConjLinear
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ⟨x, μ⟩)
          (Y ⟨x + Pi.single μ 1, ν⟩) - Y ⟨x, ν⟩ -
        (selfAdjoint.unitaryConjLinear
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ⟨x, ν⟩)
          (Y ⟨x + Pi.single ν 1, μ⟩) - Y ⟨x, μ⟩)) := by
  apply Subtype.ext
  simp only [AddSubgroupClass.coe_sub, selfAdjoint.coe_unitaryConjLinear_apply,
    coe_frameConjInv_apply, gaugeTransform_apply, LatticeLink.target_mk, MulMemClass.coe_mul,
    coe_unitary_inv, star_mul, star_star, mul_sub, sub_mul]
  have h : ∀ g : unitary A, star (g : A) * g = 1 := fun g ↦ Unitary.star_mul_self_of_mem g.2
  simp only [mul_assoc, h, mul_one]
  simp only [← mul_assoc, h, one_mul]

omit [Fintype ι] [NeZero n] in
/-- **The divergence in a frame**: the terms of the colour divergence at `U` of `Ad(u⁻¹) Y` are
`Ad(u(y)⁻¹)` of those at the gauge transform `W = u U u⁻¹` of `Y`. -/
theorem div_frameConjInv (U : LatticeLink (ι → ZMod n) ι → unitary A)
    (u : (ι → ZMod n) → unitary A) (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A)
    (y : ι → ZMod n) (ν : ι) :
    selfAdjoint.unitaryConjLinear (U ⟨y - Pi.single ν 1, ν⟩)⁻¹
        (frameConjInv u Y ⟨y - Pi.single ν 1, ν⟩) - frameConjInv u Y ⟨y, ν⟩ =
    selfAdjoint.unitaryConjLinear (u y)⁻¹
      (selfAdjoint.unitaryConjLinear
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U
            ⟨y - Pi.single ν 1, ν⟩)⁻¹ (Y ⟨y - Pi.single ν 1, ν⟩) - Y ⟨y, ν⟩) := by
  apply Subtype.ext
  simp only [AddSubgroupClass.coe_sub, selfAdjoint.coe_unitaryConjLinear_apply,
    coe_frameConjInv_apply, gaugeTransform_apply, LatticeLink.target_mk, sub_add_cancel,
    MulMemClass.coe_mul, coe_unitary_inv, star_mul, star_star, mul_sub, sub_mul]
  have h : ∀ g : unitary A, star (g : A) * g = 1 := fun g ↦ Unitary.star_mul_self_of_mem g.2
  simp only [mul_assoc, h, mul_one]
  simp only [← mul_assoc, h, one_mul]

end Frame


omit [CStarAlgebra A] [Fintype κ] [DecidableEq κ] in
/-- Shifting the sites along every direction: `∑_x ∑_μ ∑_ν g(x + e_μ, ν) = d ∑_x ∑_ν g(x, ν)`. -/
theorem sum_sum_sum_add_single (g : (ι → ZMod n) → ι → ℝ) :
    ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν, g (x + Pi.single μ 1) ν =
      Fintype.card ι * ∑ x, ∑ ν, g x ν := by
  rw [sum_comm]
  have h : ∀ μ : ι, ∑ x : ι → ZMod n, ∑ ν, g (x + Pi.single μ 1) ν = ∑ x, ∑ ν, g x ν :=
    fun μ ↦ Fintype.sum_equiv (Equiv.addRight (Pi.single μ 1)) _ _ fun x ↦ rfl
  rw [sum_congr rfl fun μ _ ↦ h μ, sum_const, card_univ, nsmul_eq_mul]

/-! ### The curl and the divergence of a field near `1` -/

section Near

omit [DecidableEq κ] in
/-- **The curl at a field near `1` on the support** (the coordinates of `b`, representation
constant `χ`): if `‖W(x, μ) - 1‖ ≤ δ` whenever `Z` does not vanish at `x + e_μ`, the curl of `Z`
at `W` is the flat curl up to `32 d χ⁴ δ² ∑ ‖Z‖²`. -/
theorem sum_repr_curl_sq_le_of_near {χ : ℝ}
    (hχ : ∀ z : selfAdjoint A, ‖(z : A)‖ ^ 2 ≤ χ ^ 2 * ∑ a, b.repr z a ^ 2 ∧
      ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2)
    (W : LatticeLink (ι → ZMod n) ι → unitary A) (Z : LatticeLink (ι → ZMod n) ι → selfAdjoint A)
    {δ : ℝ} (hW : ∀ x μ ν, Z ⟨x + Pi.single μ 1, ν⟩ ≠ 0 → ‖(W ⟨x, μ⟩ : A) - 1‖ ≤ δ) :
    ∑ x, ∑ μ, ∑ ν, ∑ α, b.repr (selfAdjoint.unitaryConjLinear (W ⟨x, μ⟩)
        (Z ⟨x + Pi.single μ 1, ν⟩) - Z ⟨x, ν⟩ - (selfAdjoint.unitaryConjLinear (W ⟨x, ν⟩)
          (Z ⟨x + Pi.single ν 1, μ⟩) - Z ⟨x, μ⟩)) α ^ 2 ≤
      2 * ∑ x, ∑ μ, ∑ ν, ∑ α, b.repr (Z ⟨x + Pi.single μ 1, ν⟩ - Z ⟨x, ν⟩ -
          (Z ⟨x + Pi.single ν 1, μ⟩ - Z ⟨x, μ⟩)) α ^ 2 +
        32 * Fintype.card ι * χ ^ 4 * δ ^ 2 * ∑ x, ∑ ν, ∑ α, b.repr (Z ⟨x, ν⟩) α ^ 2 := by
  set S : ℝ := ∑ x, ∑ ν, ∑ α, b.repr (Z ⟨x, ν⟩) α ^ 2 with hS
  have hp : ∀ x μ ν, ∑ α, b.repr (selfAdjoint.unitaryConjLinear (W ⟨x, μ⟩)
      (Z ⟨x + Pi.single μ 1, ν⟩) - Z ⟨x + Pi.single μ 1, ν⟩) α ^ 2 ≤
      4 * χ ^ 4 * δ ^ 2 * ∑ α, b.repr (Z ⟨x + Pi.single μ 1, ν⟩) α ^ 2 := fun x μ ν ↦ by
    by_cases h0 : Z ⟨x + Pi.single μ 1, ν⟩ = 0
    · simp [h0]
    have hδ := hW x μ ν h0
    refine (sum_repr_unitaryConjLinear_sub_sq_le b hχ _ _).trans ?_
    gcongr
  have hpt : ∀ x μ ν, ∑ α, b.repr (selfAdjoint.unitaryConjLinear (W ⟨x, μ⟩)
        (Z ⟨x + Pi.single μ 1, ν⟩) - Z ⟨x, ν⟩ - (selfAdjoint.unitaryConjLinear (W ⟨x, ν⟩)
          (Z ⟨x + Pi.single ν 1, μ⟩) - Z ⟨x, μ⟩)) α ^ 2 ≤
      2 * ∑ α, b.repr (Z ⟨x + Pi.single μ 1, ν⟩ - Z ⟨x, ν⟩ -
          (Z ⟨x + Pi.single ν 1, μ⟩ - Z ⟨x, μ⟩)) α ^ 2 +
        16 * χ ^ 4 * δ ^ 2 * (∑ α, b.repr (Z ⟨x + Pi.single μ 1, ν⟩) α ^ 2 +
          ∑ α, b.repr (Z ⟨x + Pi.single ν 1, μ⟩) α ^ 2) := fun x μ ν ↦ by
    have e : selfAdjoint.unitaryConjLinear (W ⟨x, μ⟩) (Z ⟨x + Pi.single μ 1, ν⟩) - Z ⟨x, ν⟩ -
        (selfAdjoint.unitaryConjLinear (W ⟨x, ν⟩) (Z ⟨x + Pi.single ν 1, μ⟩) - Z ⟨x, μ⟩) =
        (Z ⟨x + Pi.single μ 1, ν⟩ - Z ⟨x, ν⟩ - (Z ⟨x + Pi.single ν 1, μ⟩ - Z ⟨x, μ⟩)) +
          ((selfAdjoint.unitaryConjLinear (W ⟨x, μ⟩) (Z ⟨x + Pi.single μ 1, ν⟩) -
            Z ⟨x + Pi.single μ 1, ν⟩) - (selfAdjoint.unitaryConjLinear (W ⟨x, ν⟩)
              (Z ⟨x + Pi.single ν 1, μ⟩) - Z ⟨x + Pi.single ν 1, μ⟩)) := by abel
    rw [e]
    refine (sum_repr_add_sq_le b _ _).trans ?_
    have h2 := sum_repr_sub_sq_le b
      (selfAdjoint.unitaryConjLinear (W ⟨x, μ⟩) (Z ⟨x + Pi.single μ 1, ν⟩) -
        Z ⟨x + Pi.single μ 1, ν⟩) (selfAdjoint.unitaryConjLinear (W ⟨x, ν⟩)
          (Z ⟨x + Pi.single ν 1, μ⟩) - Z ⟨x + Pi.single ν 1, μ⟩)
    have h3 := hp x μ ν
    have h4 := hp x ν μ
    nlinarith
  have hsh := sum_sum_sum_add_single (ι := ι) (n := n)
    (fun (y : ι → ZMod n) (ν : ι) ↦ ∑ α : κ, b.repr (Z ⟨y, ν⟩) α ^ 2)
  have hsh' : ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, ∑ α, b.repr (Z ⟨x + Pi.single ν 1, μ⟩) α ^ 2 =
      Fintype.card ι * S := by
    rw [show (∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, ∑ α,
        b.repr (Z ⟨x + Pi.single ν 1, μ⟩) α ^ 2) =
      ∑ x : ι → ZMod n, ∑ ν : ι, ∑ μ : ι, ∑ α, b.repr (Z ⟨x + Pi.single ν 1, μ⟩) α ^ 2 from
        sum_congr rfl fun x _ ↦ sum_comm]
    exact hsh
  have hd : (0 : ℝ) ≤ 16 * χ ^ 4 * δ ^ 2 := by positivity
  calc _ ≤ ∑ x, ∑ μ, ∑ ν, (2 * ∑ α, b.repr (Z ⟨x + Pi.single μ 1, ν⟩ - Z ⟨x, ν⟩ -
          (Z ⟨x + Pi.single ν 1, μ⟩ - Z ⟨x, μ⟩)) α ^ 2 +
        16 * χ ^ 4 * δ ^ 2 * (∑ α, b.repr (Z ⟨x + Pi.single μ 1, ν⟩) α ^ 2 +
          ∑ α, b.repr (Z ⟨x + Pi.single ν 1, μ⟩) α ^ 2)) :=
        sum_le_sum fun x _ ↦ sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦ hpt x μ ν
    _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, mul_add]
        rw [hsh, hsh']
        ring


omit [DecidableEq κ] in
/-- **The divergence at a field near `1` on the support**: if `‖W(x, ν) - 1‖ ≤ δ` wherever `Z`
does not vanish, the divergence of `Z` at `W` is the flat divergence up to `8 d χ⁴ δ² ∑ ‖Z‖²`. -/
theorem sum_repr_div_sq_le_of_near {χ : ℝ}
    (hχ : ∀ z : selfAdjoint A, ‖(z : A)‖ ^ 2 ≤ χ ^ 2 * ∑ a, b.repr z a ^ 2 ∧
      ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2)
    (W : LatticeLink (ι → ZMod n) ι → unitary A) (Z : LatticeLink (ι → ZMod n) ι → selfAdjoint A)
    {δ : ℝ} (hW : ∀ x ν, Z ⟨x, ν⟩ ≠ 0 → ‖(W ⟨x, ν⟩ : A) - 1‖ ≤ δ) :
    ∑ y, ∑ α, b.repr (∑ ν, (selfAdjoint.unitaryConjLinear (W ⟨y - Pi.single ν 1, ν⟩)⁻¹
        (Z ⟨y - Pi.single ν 1, ν⟩) - Z ⟨y, ν⟩)) α ^ 2 ≤
      2 * ∑ y, ∑ α, b.repr (∑ ν, (Z ⟨y - Pi.single ν 1, ν⟩ - Z ⟨y, ν⟩)) α ^ 2 +
        8 * Fintype.card ι * χ ^ 4 * δ ^ 2 * ∑ x, ∑ ν, ∑ α, b.repr (Z ⟨x, ν⟩) α ^ 2 := by
  have hp : ∀ (y : ι → ZMod n) (ν : ι), ∑ α, b.repr
      (selfAdjoint.unitaryConjLinear (W ⟨y - Pi.single ν 1, ν⟩)⁻¹
      (Z ⟨y - Pi.single ν 1, ν⟩) - Z ⟨y - Pi.single ν 1, ν⟩) α ^ 2 ≤
      4 * χ ^ 4 * δ ^ 2 * ∑ α, b.repr (Z ⟨y - Pi.single ν 1, ν⟩) α ^ 2 := fun y ν ↦ by
    by_cases h0 : Z ⟨y - Pi.single ν 1, ν⟩ = 0
    · rw [h0, map_zero, sub_zero]
      simp
    have hδ := hW _ ν h0
    set w := W ⟨y - Pi.single ν 1, ν⟩ with hw
    have hinv : ‖(((w⁻¹ : unitary A) : A)) - 1‖ = ‖(w : A) - 1‖ := by
      rw [coe_unitary_inv, show star (w : A) - 1 = star ((w : A) - 1) by
        rw [star_sub, star_one], norm_star]
    refine (sum_repr_unitaryConjLinear_sub_sq_le b hχ _ _).trans ?_
    rw [hinv]
    gcongr
  have hpt : ∀ y : ι → ZMod n, ∑ α, b.repr
      (∑ ν, (selfAdjoint.unitaryConjLinear (W ⟨y - Pi.single ν 1, ν⟩)⁻¹
        (Z ⟨y - Pi.single ν 1, ν⟩) - Z ⟨y, ν⟩)) α ^ 2 ≤
      2 * ∑ α, b.repr (∑ ν, (Z ⟨y - Pi.single ν 1, ν⟩ - Z ⟨y, ν⟩)) α ^ 2 +
        8 * Fintype.card ι * χ ^ 4 * δ ^ 2 *
          ∑ ν, ∑ α, b.repr (Z ⟨y - Pi.single ν 1, ν⟩) α ^ 2 := fun y ↦ by
    have e : ∑ ν, (selfAdjoint.unitaryConjLinear (W ⟨y - Pi.single ν 1, ν⟩)⁻¹
        (Z ⟨y - Pi.single ν 1, ν⟩) - Z ⟨y, ν⟩) =
        ∑ ν, (Z ⟨y - Pi.single ν 1, ν⟩ - Z ⟨y, ν⟩) +
          ∑ ν, (selfAdjoint.unitaryConjLinear (W ⟨y - Pi.single ν 1, ν⟩)⁻¹
            (Z ⟨y - Pi.single ν 1, ν⟩) - Z ⟨y - Pi.single ν 1, ν⟩) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun ν _ ↦ by abel
    rw [e]
    refine (sum_repr_add_sq_le b _ _).trans ?_
    have h2 := sum_repr_finsetSum_sq_le b univ fun ν ↦
      selfAdjoint.unitaryConjLinear (W ⟨y - Pi.single ν 1, ν⟩)⁻¹ (Z ⟨y - Pi.single ν 1, ν⟩) -
        Z ⟨y - Pi.single ν 1, ν⟩
    rw [card_univ] at h2
    have h3 : ∑ ν, ∑ α, b.repr (selfAdjoint.unitaryConjLinear (W ⟨y - Pi.single ν 1, ν⟩)⁻¹
        (Z ⟨y - Pi.single ν 1, ν⟩) - Z ⟨y - Pi.single ν 1, ν⟩) α ^ 2 ≤
        4 * χ ^ 4 * δ ^ 2 * ∑ ν, ∑ α, b.repr (Z ⟨y - Pi.single ν 1, ν⟩) α ^ 2 := by
      rw [mul_sum]
      exact sum_le_sum fun ν _ ↦ hp y ν
    have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    nlinarith
  have hsh : ∑ y : ι → ZMod n, ∑ ν : ι, ∑ α, b.repr (Z ⟨y - Pi.single ν 1, ν⟩) α ^ 2 =
      ∑ x : ι → ZMod n, ∑ ν : ι, ∑ α, b.repr (Z ⟨x, ν⟩) α ^ 2 := by
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun ν _ ↦
      Fintype.sum_equiv (Equiv.subRight (Pi.single ν 1)) _ _ fun x ↦ rfl
  calc _ ≤ ∑ y, (2 * ∑ α, b.repr (∑ ν, (Z ⟨y - Pi.single ν 1, ν⟩ - Z ⟨y, ν⟩)) α ^ 2 +
        8 * Fintype.card ι * χ ^ 4 * δ ^ 2 *
          ∑ ν, ∑ α, b.repr (Z ⟨y - Pi.single ν 1, ν⟩) α ^ 2) := sum_le_sum fun y _ ↦ hpt y
    _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsh]

omit [DecidableEq κ] in
/-- **The flat curl of a column along one direction**: for `Z(x, ν) = (t Ψ_ν(x)) a` with
`Ψ_ν = 0` for `ν ≠ μ₀` and `∑_x (Ψ_{μ₀}(x + e_μ) - Ψ_{μ₀}(x))² ≤ D` for every `μ`,
`∑ ‖flat curl Z‖² ≤ 4 d t² D ∑ a²`. -/
theorem sum_repr_flatCurl_sq_le (Ψ : ι → (ι → ZMod n) → ℝ) (μ₀ : ι)
    (hΨ : ∀ ν, ν ≠ μ₀ → ∀ x, Ψ ν x = 0) {D : ℝ}
    (hD : ∀ μ, ∑ x, (Ψ μ₀ (x + Pi.single μ 1) - Ψ μ₀ x) ^ 2 ≤ D) (t : ℝ) (a : selfAdjoint A)
    (Z : LatticeLink (ι → ZMod n) ι → selfAdjoint A) (hZ : ∀ x ν, Z ⟨x, ν⟩ = (t * Ψ ν x) • a) :
    ∑ x, ∑ μ, ∑ ν, ∑ α, b.repr (Z ⟨x + Pi.single μ 1, ν⟩ - Z ⟨x, ν⟩ -
        (Z ⟨x + Pi.single ν 1, μ⟩ - Z ⟨x, μ⟩)) α ^ 2 ≤
      4 * Fintype.card ι * t ^ 2 * D * ∑ α, b.repr a α ^ 2 := by
  have e : ∀ x μ ν, Z ⟨x + Pi.single μ 1, ν⟩ - Z ⟨x, ν⟩ - (Z ⟨x + Pi.single ν 1, μ⟩ - Z ⟨x, μ⟩) =
      (t * ((Ψ ν (x + Pi.single μ 1) - Ψ ν x) - (Ψ μ (x + Pi.single ν 1) - Ψ μ x))) • a :=
    fun x μ ν ↦ by
      simp only [hZ, ← sub_smul]
      congr 1
      ring
  simp only [e, sum_repr_smul_sq]
  have h1 : ∀ x μ ν, (t * ((Ψ ν (x + Pi.single μ 1) - Ψ ν x) -
      (Ψ μ (x + Pi.single ν 1) - Ψ μ x))) ^ 2 ≤
      2 * t ^ 2 * (Ψ ν (x + Pi.single μ 1) - Ψ ν x) ^ 2 +
        2 * t ^ 2 * (Ψ μ (x + Pi.single ν 1) - Ψ μ x) ^ 2 := fun x μ ν ↦ by
    nlinarith [sq_nonneg (t * ((Ψ ν (x + Pi.single μ 1) - Ψ ν x) +
      (Ψ μ (x + Pi.single ν 1) - Ψ μ x)))]
  have hA : ∀ x μ, ∑ ν, (Ψ ν (x + Pi.single μ 1) - Ψ ν x) ^ 2 =
      (Ψ μ₀ (x + Pi.single μ 1) - Ψ μ₀ x) ^ 2 := fun x μ ↦
    Fintype.sum_eq_single μ₀ fun ν hν ↦ by rw [hΨ ν hν, hΨ ν hν]; ring
  have hB : ∀ x, ∑ μ, ∑ ν, (Ψ μ (x + Pi.single ν 1) - Ψ μ x) ^ 2 =
      ∑ ν, (Ψ μ₀ (x + Pi.single ν 1) - Ψ μ₀ x) ^ 2 := fun x ↦
    Fintype.sum_eq_single μ₀ fun μ hμ ↦ sum_eq_zero fun ν _ ↦ by rw [hΨ μ hμ, hΨ μ hμ]; ring
  have hsum : ∑ x, ∑ μ, (Ψ μ₀ (x + Pi.single μ 1) - Ψ μ₀ x) ^ 2 ≤ Fintype.card ι * D := by
    rw [sum_comm]
    calc ∑ μ, ∑ x, (Ψ μ₀ (x + Pi.single μ 1) - Ψ μ₀ x) ^ 2 ≤ ∑ _μ : ι, D :=
          sum_le_sum fun μ _ ↦ hD μ
      _ = Fintype.card ι * D := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hnn : (0 : ℝ) ≤ ∑ α, b.repr a α ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  generalize ∑ α, b.repr a α ^ 2 = S at hnn ⊢
  calc ∑ x, ∑ μ, ∑ ν, (t * ((Ψ ν (x + Pi.single μ 1) - Ψ ν x) -
        (Ψ μ (x + Pi.single ν 1) - Ψ μ x))) ^ 2 * S
      ≤ ∑ x, ∑ μ, ∑ ν, (2 * t ^ 2 * (Ψ ν (x + Pi.single μ 1) - Ψ ν x) ^ 2 +
          2 * t ^ 2 * (Ψ μ (x + Pi.single ν 1) - Ψ μ x) ^ 2) * S :=
        sum_le_sum fun x _ ↦ sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦
          mul_le_mul_of_nonneg_right (h1 x μ ν) hnn
    _ = 2 * t ^ 2 * (∑ x, ∑ μ, ∑ ν, (Ψ ν (x + Pi.single μ 1) - Ψ ν x) ^ 2 +
          ∑ x, ∑ μ, ∑ ν, (Ψ μ (x + Pi.single ν 1) - Ψ μ x) ^ 2) * S := by
        rw [← sum_add_distrib, mul_sum, sum_mul]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← sum_add_distrib, mul_sum, sum_mul]
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [← sum_add_distrib, mul_sum, sum_mul]
        refine sum_congr rfl fun ν _ ↦ ?_
        ring
    _ = 2 * t ^ 2 * (∑ x, ∑ μ, (Ψ μ₀ (x + Pi.single μ 1) - Ψ μ₀ x) ^ 2 +
          ∑ x, ∑ ν, (Ψ μ₀ (x + Pi.single ν 1) - Ψ μ₀ x) ^ 2) * S := by
        rw [sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ hA x μ,
          sum_congr rfl fun x _ ↦ hB x]
    _ ≤ 2 * t ^ 2 * (Fintype.card ι * D + Fintype.card ι * D) * S := by
        gcongr
    _ = _ := by ring

omit [DecidableEq κ] in
/-- **The flat divergence of a column along one direction**: `∑ ‖flat div Z‖² ≤ t² D ∑ a²`. -/
theorem sum_repr_flatDiv_sq_le (Ψ : ι → (ι → ZMod n) → ℝ) (μ₀ : ι)
    (hΨ : ∀ ν, ν ≠ μ₀ → ∀ x, Ψ ν x = 0) {D : ℝ}
    (hD : ∑ x, (Ψ μ₀ (x + Pi.single μ₀ 1) - Ψ μ₀ x) ^ 2 ≤ D) (t : ℝ) (a : selfAdjoint A)
    (Z : LatticeLink (ι → ZMod n) ι → selfAdjoint A) (hZ : ∀ x ν, Z ⟨x, ν⟩ = (t * Ψ ν x) • a) :
    ∑ y, ∑ α, b.repr (∑ ν, (Z ⟨y - Pi.single ν 1, ν⟩ - Z ⟨y, ν⟩)) α ^ 2 ≤
      t ^ 2 * D * ∑ α, b.repr a α ^ 2 := by
  have e : ∀ y, ∑ ν, (Z ⟨y - Pi.single ν 1, ν⟩ - Z ⟨y, ν⟩) =
      (t * (Ψ μ₀ (y - Pi.single μ₀ 1) - Ψ μ₀ y)) • a := fun y ↦ by
    rw [Fintype.sum_eq_single μ₀ fun ν hν ↦ by rw [hZ, hZ, hΨ ν hν, hΨ ν hν]; simp]
    rw [hZ, hZ, ← sub_smul, mul_sub]
  simp only [e, sum_repr_smul_sq]
  have hsh : ∑ y, (t * (Ψ μ₀ (y - Pi.single μ₀ 1) - Ψ μ₀ y)) ^ 2 =
      t ^ 2 * ∑ x, (Ψ μ₀ (x + Pi.single μ₀ 1) - Ψ μ₀ x) ^ 2 := by
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (Pi.single μ₀ 1)).symm _ _ fun y ↦ ?_
    simp only [Equiv.coe_addRight, Equiv.addRight_symm, ← sub_eq_add_neg, sub_add_cancel]
    ring
  rw [← sum_mul, hsh]
  have hnn : (0 : ℝ) ≤ ∑ α, b.repr a α ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  gcongr


omit [DecidableEq κ] in
/-- **The coordinates of the defect**: if `∑_c ‖P_c - y_c‖² ≤ ε² ∑_c ‖y_c‖²` in the norm of `A`,
then `∑_c ‖P_c‖²_b ≤ (2 χ⁴ ε² + 2) ∑_c ‖y_c‖²_b` (representation constant `χ`). -/
theorem sum_repr_sq_le_of_sum_norm_sub_sq_le {χ : ℝ}
    (hχ : ∀ z : selfAdjoint A, ‖(z : A)‖ ^ 2 ≤ χ ^ 2 * ∑ a, b.repr z a ^ 2 ∧
      ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2) {C : Type*} [Fintype C]
    (P y : C → selfAdjoint A) {ε : ℝ}
    (hd : ∑ c, ‖(P c : A) - (y c : A)‖ ^ 2 ≤ ε ^ 2 * ∑ c, ‖(y c : A)‖ ^ 2) :
    ∑ c, ∑ α, b.repr (P c) α ^ 2 ≤ (2 * χ ^ 4 * ε ^ 2 + 2) * ∑ c, ∑ α, b.repr (y c) α ^ 2 := by
  set Y : ℝ := ∑ c, ∑ α, b.repr (y c) α ^ 2 with hY
  have h1 : ∀ c, ∑ α, b.repr (P c) α ^ 2 ≤
      2 * (χ ^ 2 * ‖(P c : A) - (y c : A)‖ ^ 2) + 2 * ∑ α, b.repr (y c) α ^ 2 := fun c ↦ by
    have h := sum_repr_add_sq_le b (P c - y c) (y c)
    rw [sub_add_cancel] at h
    have := (hχ (P c - y c)).2
    rw [AddSubgroupClass.coe_sub] at this
    linarith
  have h2 : ∑ c, ‖(y c : A)‖ ^ 2 ≤ χ ^ 2 * Y := by
    rw [hY, mul_sum]
    exact sum_le_sum fun c _ ↦ (hχ (y c)).1
  have h3 : ∑ c, ∑ α, b.repr (P c) α ^ 2 ≤
      2 * χ ^ 2 * ∑ c, ‖(P c : A) - (y c : A)‖ ^ 2 + 2 * Y := by
    calc _ ≤ ∑ c, (2 * (χ ^ 2 * ‖(P c : A) - (y c : A)‖ ^ 2) + 2 * ∑ α, b.repr (y c) α ^ 2) :=
          sum_le_sum fun c _ ↦ h1 c
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hY]; ring
  have h4 : 2 * χ ^ 2 * ∑ c, ‖(P c : A) - (y c : A)‖ ^ 2 ≤ 2 * χ ^ 2 * (ε ^ 2 * (χ ^ 2 * Y)) :=
    mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)))
      (by positivity)
  have e : 2 * χ ^ 2 * (ε ^ 2 * (χ ^ 2 * Y)) + 2 * Y = (2 * χ ^ 4 * ε ^ 2 + 2) * Y := by ring
  linarith

/-- **The colour curl energy at `Ad U`** of a Lie-algebra valued `1`-form, in the coordinates. -/
theorem sum_norm_covariantCurlMatrix_adjointColour_mulVec_sq
    (U : LatticeLink (ι → ZMod n) ι → unitary A) (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) (𝒰 U) *ᵥ
        fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) p‖ ^ 2 =
      ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, ∑ α, b.repr
        (selfAdjoint.unitaryConjLinear (U ⟨x, μ⟩) (Y ⟨x + Pi.single μ 1, ν⟩) - Y ⟨x, ν⟩ -
          (selfAdjoint.unitaryConjLinear (U ⟨x, ν⟩) (Y ⟨x + Pi.single ν 1, μ⟩) -
            Y ⟨x, μ⟩)) α ^ 2 := by
  simp only [Fintype.sum_prod_type, covariantCurlMatrix_adjointColour_mulVec b hτ hb,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The colour divergence energy at `Ad U`** of a Lie-algebra valued `1`-form. -/
theorem sum_norm_conjTranspose_torusDiffMatrix_adjointColour_mulVec_sq
    (U : LatticeLink (ι → ZMod n) ι → unitary A) (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    ∑ x, ‖((torusDiffMatrix (𝒰 U))ᴴ *ᵥ fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) x‖ ^ 2 =
      ∑ z : ι → ZMod n, ∑ α, b.repr (∑ ν : ι,
        (selfAdjoint.unitaryConjLinear (U ⟨z - Pi.single ν 1, ν⟩)⁻¹ (Y ⟨z - Pi.single ν 1, ν⟩) -
          Y ⟨z, ν⟩)) α ^ 2 := by
  simp only [Fintype.sum_prod_type, conjTranspose_torusDiffMatrix_adjointColour_mulVec b hτ hb,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

end Near

end LatticeGauge

namespace LatticeGauge

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint A))

/-! ### The columns of the tower -/

section TowerColumn

omit [DecidableEq κ] in
/-- **The differences of a column of the tower in every direction**:
`∑_x (Ψ_c(x + e_μ) - Ψ_c(x))² ≤ (2 · 73² · 16^{d-1} + 1152 · 16^{d-2}) m^d`, `m = L^{K-i}`
(along the bond from the Lipschitz normal profile, across it from the tent). -/
theorem sum_towerLiftProfile_add_single_sub_sq_le {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (μ : ι) :
    ∑ x, (liftProfile L (K - i) (fun _ ↦ univ) (towerLevelBond hi c) c.dir (x + Pi.single μ 1) -
        liftProfile L (K - i) (fun _ ↦ univ) (towerLevelBond hi c) c.dir x) ^ 2 ≤
      (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2)) *
        ((L : ℝ) ^ (K - i)) ^ Fintype.card ι := by
  have hL : 0 < L := NeZero.pos L
  have hgeom := isMultiscaleGeometry_towerLevel (ι := ι) (N := N) (K := K) i hL
  have hlev : (((towerLevelBond hi c).1.1.1 : Fin (K - i + 1)) : ℕ) = K - i := Fin.val_last _
  have hm : (0 : ℝ) ≤ ((L : ℝ) ^ (K - i)) ^ Fintype.card ι := by positivity
  by_cases hμ : μ = c.dir
  · subst hμ
    have h := sum_liftProfile_add_single_dir_sub_sq_le hgeom (towerLevelBond hi c)
      (by rw [layer_const_univ]; exact hlev.symm)
    rw [hlev] at h
    have : (0 : ℝ) ≤ 1152 * 16 ^ (Fintype.card ι - 2) * ((L : ℝ) ^ (K - i)) ^ Fintype.card ι :=
      by positivity
    exact h.trans (by nlinarith)
  · have h :=
      (sum_liftProfile_sq_le_and_sum_add_single_sub_sq_le hgeom (towerLevelBond hi c)).2 μ hμ
    rw [hlev] at h
    have : (0 : ℝ) ≤
        2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) * ((L : ℝ) ^ (K - i)) ^ Fintype.card ι := by
      positivity
    exact h.trans (by nlinarith)


/-- **The curl and the divergence of a column at `U`, in its frame** (rs17 (14.13) at `U ≠ 1`):
if the links of the gauge transform `W = u U u⁻¹` within `(d + 2) L^{K-i}` of the corner of `c`
are within `δ` of `1`, the transported column `J = Ad(u⁻¹) (Ψ_c ⊗ a)` has
`∑ ‖C_U J‖² + ∑ ‖D_U* J‖² ≤ ((8 d + 2) C_Ψ + 1440 d χ⁴ 16^{d-1} (δ m)²) m^{d-2} ∑ a²`,
`m = L^{K-i}`, `C_Ψ = 2 · 73² · 16^{d-1} + 1152 · 16^{d-2}` (frame covariance, the curl and the
divergence near `1`, the flat bounds of the Lipschitz profile). -/
theorem sum_repr_curl_add_div_towerLiftFrame_le {χ : ℝ}
    (hχ : ∀ z : selfAdjoint A, ‖(z : A)‖ ^ 2 ≤ χ ^ 2 * ∑ a, b.repr z a ^ 2 ∧
      ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (u : (ι → ZMod (towerSize L N K)) → unitary A) {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (a : selfAdjoint A) {δ : ℝ}
    (hlink : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      torusDist l.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 2) * (L : ℝ) ^ (K - i) →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
        unitary A) : A) - 1‖ ≤ δ) :
    (∑ x : ι → ZMod (towerSize L N K), ∑ μ : ι, ∑ ν : ι, ∑ α, b.repr
        (selfAdjoint.unitaryConjLinear (U ⟨x, μ⟩)
        (frameConjInv u (towerLiftColumn hi c a) ⟨x + Pi.single μ 1, ν⟩) -
          frameConjInv u (towerLiftColumn hi c a) ⟨x, ν⟩ -
        (selfAdjoint.unitaryConjLinear (U ⟨x, ν⟩)
          (frameConjInv u (towerLiftColumn hi c a) ⟨x + Pi.single ν 1, μ⟩) -
            frameConjInv u (towerLiftColumn hi c a) ⟨x, μ⟩)) α ^ 2) +
      ∑ y : ι → ZMod (towerSize L N K), ∑ α, b.repr (∑ ν : ι,
        (selfAdjoint.unitaryConjLinear (U ⟨y - Pi.single ν 1, ν⟩)⁻¹
        (frameConjInv u (towerLiftColumn hi c a) ⟨y - Pi.single ν 1, ν⟩) -
          frameConjInv u (towerLiftColumn hi c a) ⟨y, ν⟩)) α ^ 2 ≤
      ((8 * Fintype.card ι + 2) *
          (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2)) +
        1440 * Fintype.card ι * χ ^ 4 * 16 ^ (Fintype.card ι - 1) *
          (δ * (L : ℝ) ^ (K - i)) ^ 2) *
        ((L : ℝ) ^ (K - i)) ^ Fintype.card ι * (((L : ℝ) ^ (K - i))⁻¹) ^ 2 *
          ∑ α, b.repr a α ^ 2 := by
  have hL : 0 < L := NeZero.pos L
  have hgeom := isMultiscaleGeometry_towerLevel (ι := ι) (N := N) (K := K) i hL
  set m : ℝ := (L : ℝ) ^ (K - i) with hm
  have hm1 : 1 ≤ m := one_le_pow₀ (by exact_mod_cast hL)
  have hm0 : 0 < m := by linarith
  set W := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U with hW
  set col := towerLiftColumn (L := L) (N := N) (K := K) hi c a with hcol
  set Ψ : ι → (ι → ZMod (towerSize L N K)) → ℝ :=
    fun ν x ↦ liftProfile L (K - i) (fun _ ↦ univ) (towerLevelBond hi c) ν x with hΨdef
  set C : ℝ := 2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2) with hC
  set P : ℝ := ∑ α, b.repr a α ^ 2 with hP
  have hP0 : 0 ≤ P := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hZ : ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι), col ⟨x, ν⟩ = (m⁻¹ * Ψ ν x) • a :=
    fun x ν ↦ rfl
  have hΨ : ∀ ν, ν ≠ c.dir → ∀ x, Ψ ν x = 0 := fun ν hν x ↦ liftProfile_of_ne _ hν x
  have hDμ : ∀ μ, ∑ x, (Ψ c.dir (x + Pi.single μ 1) - Ψ c.dir x) ^ 2 ≤ C * m ^ Fintype.card ι :=
    fun μ ↦ sum_towerLiftProfile_add_single_sub_sq_le hi c μ
  -- the support of the column
  have hsupp : ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι), col ⟨x, ν⟩ ≠ 0 →
      torusDist x (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) * m := fun x ν h ↦
    torusDist_le_of_towerLiftColumn_ne_zero (l := ⟨x, ν⟩) hi c a h
  have hW1 : ∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι), col ⟨x + Pi.single μ 1, ν⟩ ≠ 0 →
      ‖(W ⟨x, μ⟩ : A) - 1‖ ≤ δ := fun x μ ν h ↦ by
    have h1 := hsupp _ _ h
    have h2 := torusDist_triangle x (x + Pi.single μ 1) (towerCorner L N K i c.site)
    have h3 := torusDist_add_single_le x μ
    exact hlink ⟨x, μ⟩ (show torusDist x _ ≤ _ by linarith)
  have hW2 : ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι), col ⟨x, ν⟩ ≠ 0 →
      ‖(W ⟨x, ν⟩ : A) - 1‖ ≤ δ := fun x ν h ↦ by
    have h1 := hsupp _ _ h
    exact hlink ⟨x, ν⟩ (show torusDist x _ ≤ _ by linarith)
  -- frame covariance
  have hcurl : ∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι), ∑ α, b.repr
      (selfAdjoint.unitaryConjLinear (U ⟨x, μ⟩)
        (frameConjInv u col ⟨x + Pi.single μ 1, ν⟩) - frameConjInv u col ⟨x, ν⟩ -
        (selfAdjoint.unitaryConjLinear (U ⟨x, ν⟩)
          (frameConjInv u col ⟨x + Pi.single ν 1, μ⟩) - frameConjInv u col ⟨x, μ⟩)) α ^ 2 =
      ∑ α, b.repr (selfAdjoint.unitaryConjLinear (W ⟨x, μ⟩) (col ⟨x + Pi.single μ 1, ν⟩) -
        col ⟨x, ν⟩ - (selfAdjoint.unitaryConjLinear (W ⟨x, ν⟩) (col ⟨x + Pi.single ν 1, μ⟩) -
          col ⟨x, μ⟩)) α ^ 2 := fun x μ ν ↦ by
    rw [curl_frameConjInv, sum_repr_unitaryConjLinear_sq b hτ hb]
  have hdiv : ∀ y : ι → ZMod (towerSize L N K), ∑ α, b.repr
      (∑ ν, (selfAdjoint.unitaryConjLinear (U ⟨y - Pi.single ν 1, ν⟩)⁻¹
        (frameConjInv u col ⟨y - Pi.single ν 1, ν⟩) - frameConjInv u col ⟨y, ν⟩)) α ^ 2 =
      ∑ α, b.repr (∑ ν, (selfAdjoint.unitaryConjLinear (W ⟨y - Pi.single ν 1, ν⟩)⁻¹
        (col ⟨y - Pi.single ν 1, ν⟩) - col ⟨y, ν⟩)) α ^ 2 := fun y ↦ by
    rw [sum_congr rfl fun ν _ ↦ div_frameConjInv U u col y ν, ← map_sum,
      sum_repr_unitaryConjLinear_sq b hτ hb]
  simp only [hcurl, hdiv]
  -- the three bounds
  have h1 := sum_repr_curl_sq_le_of_near b hχ W col hW1
  have h2 := sum_repr_div_sq_le_of_near b hχ W col hW2
  have h3 := sum_repr_flatCurl_sq_le b Ψ c.dir hΨ hDμ m⁻¹ a col hZ
  have h4 := sum_repr_flatDiv_sq_le b Ψ c.dir hΨ (hDμ c.dir) m⁻¹ a col hZ
  have h5 : ∑ x : ι → ZMod (towerSize L N K), ∑ ν : ι, ∑ α,
      b.repr (col ⟨x, ν⟩) α ^ 2 ≤
      (m⁻¹) ^ 2 * (36 * 16 ^ (Fintype.card ι - 1) * m ^ (Fintype.card ι + 2)) * P := by
    simp only [hZ, sum_repr_smul_sq]
    have hb2 := (sum_liftProfile_sq_le_and_sum_add_single_sub_sq_le hgeom (towerLevelBond hi c)).1
    rw [show ((towerLevelBond hi c).1.1.1 : ℕ) = K - i from Fin.val_last _] at hb2
    have e : ∑ x, ∑ ν, (m⁻¹ * Ψ ν x) ^ 2 * P = (m⁻¹) ^ 2 * (∑ ν, ∑ x, Ψ ν x ^ 2) * P := by
      clear_value P
      rw [sum_comm, mul_sum, sum_mul]
      refine sum_congr rfl fun ν _ ↦ ?_
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun x _ ↦ by ring
    rw [e]
    gcongr
  have hχδ : 0 ≤ χ ^ 4 * δ ^ 2 := by positivity
  have hC0 : 0 ≤ C := by positivity
  calc _ ≤ 2 * (4 * Fintype.card ι * (m⁻¹) ^ 2 * (C * m ^ Fintype.card ι) * P) +
          32 * Fintype.card ι * χ ^ 4 * δ ^ 2 * ∑ x, ∑ ν, ∑ α, b.repr (col ⟨x, ν⟩) α ^ 2 +
        (2 * ((m⁻¹) ^ 2 * (C * m ^ Fintype.card ι) * P) +
          8 * Fintype.card ι * χ ^ 4 * δ ^ 2 * ∑ x, ∑ ν, ∑ α, b.repr (col ⟨x, ν⟩) α ^ 2) := by
        gcongr
        · exact h1.trans (by linarith)
        · exact h2.trans (by linarith)
    _ = (8 * Fintype.card ι + 2) * (m⁻¹) ^ 2 * (C * m ^ Fintype.card ι) * P +
          40 * Fintype.card ι * (χ ^ 4 * δ ^ 2) *
            ∑ x, ∑ ν, ∑ α, b.repr (col ⟨x, ν⟩) α ^ 2 := by ring
    _ ≤ (8 * Fintype.card ι + 2) * (m⁻¹) ^ 2 * (C * m ^ Fintype.card ι) * P +
          40 * Fintype.card ι * (χ ^ 4 * δ ^ 2) *
            ((m⁻¹) ^ 2 * (36 * 16 ^ (Fintype.card ι - 1) * m ^ (Fintype.card ι + 2)) * P) := by
        gcongr
    _ = _ := by ring


omit [DecidableEq κ] in
/-- **Bounded overlap in the coordinates**: if at every point `p` at most `M` of the `w c p` do not
vanish, `∑_p ‖∑_c w c p‖² ≤ M ∑_c ∑_p ‖w c p‖²` (Cauchy–Schwarz on the coordinates of `b`). -/
theorem sum_repr_sum_sq_le_of_card {C P : Type*} [Fintype C] [Fintype P]
    (w : C → P → selfAdjoint A) (S : P → Finset C) (hS : ∀ c p, c ∉ S p → w c p = 0) {M : ℝ}
    (hM : ∀ p, (#(S p) : ℝ) ≤ M) :
    ∑ p, ∑ α, b.repr (∑ c, w c p) α ^ 2 ≤ M * ∑ c, ∑ p, ∑ α, b.repr (w c p) α ^ 2 := by
  have hpt : ∀ p, ∑ α, b.repr (∑ c, w c p) α ^ 2 ≤ M * ∑ c, ∑ α, b.repr (w c p) α ^ 2 :=
    fun p ↦ by
      have e : ∑ c, w c p = ∑ c ∈ S p, w c p :=
        (sum_subset (subset_univ _) fun c _ hc ↦ hS c p hc).symm
      rw [e]
      have hnn : ∀ c, 0 ≤ ∑ α, b.repr (w c p) α ^ 2 := fun c ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
      calc ∑ α, b.repr (∑ c ∈ S p, w c p) α ^ 2
          ≤ #(S p) * ∑ c ∈ S p, ∑ α, b.repr (w c p) α ^ 2 := sum_repr_finsetSum_sq_le b _ _
        _ ≤ M * ∑ c, ∑ α, b.repr (w c p) α ^ 2 :=
          mul_le_mul (hM p) (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ ↦ hnn c)
            (sum_nonneg fun c _ ↦ hnn c) ((Nat.cast_nonneg _).trans (hM p))
  calc ∑ p, ∑ α, b.repr (∑ c, w c p) α ^ 2 ≤ ∑ p, M * ∑ c, ∑ α, b.repr (w c p) α ^ 2 :=
        sum_le_sum fun p _ ↦ hpt p
    _ = M * ∑ c, ∑ p, ∑ α, b.repr (w c p) α ^ 2 := by rw [← mul_sum, sum_comm]

omit [DecidableEq κ] in
/-- **The rows whose columns reach a site are boundedly many**: at most `d e 4^d (2 d + 2)^d` rows
of level `i` have a corner within `(d + 1) L^{K-i} + 1` of a site of the finest torus. -/
theorem card_filter_torusDist_towerCorner_site_le {i : ℕ} (hi : i ≤ K)
    (x : ι → ZMod (towerSize L N K)) :
    (#{c : LatticeLink (ι → ZMod (towerSize L N i)) ι | torusDist x (towerCorner L N K i c.site) ≤
        (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) + 1} : ℝ) ≤
      Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        (2 * Fintype.card ι + 2 : ℝ) ^ Fintype.card ι) := by
  have hL : 0 < L := NeZero.pos L
  have hm1 : (1 : ℝ) ≤ (L : ℝ) ^ (K - i) := one_le_pow₀ (by exact_mod_cast hL)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨μ₀⟩⟩
  · have : IsEmpty (LatticeLink (ι → ZMod (towerSize L N i)) ι) :=
      ⟨fun c ↦ isEmptyElim c.dir⟩
    simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  set c₀ : LatticeLink (ι → ZMod (towerSize L N i)) ι := ⟨towerIndex L N K i x, μ₀⟩
  have hx : torusDist x (towerCorner L N K i c₀.site) ≤ Fintype.card ι * (L : ℝ) ^ (K - i) := by
    change torusDist x (towerCorner L N K i (towerIndex L N K i x)) ≤ _
    rw [← blockCorner_eq_towerCorner_towerIndex hi]
    exact Multiscale.torusDist_le_of_blockCorner_eq hL
      (Multiscale.blockCorner_blockCorner hL _ x).symm
  refine le_trans (Nat.cast_le.2 (card_le_card fun c hc ↦ ?_))
    (card_filter_torusDist_towerCorner_le hi c₀ (s := 2 * Fintype.card ι + 2) (by linarith))
  simp only [mem_filter, mem_univ, true_and] at hc ⊢
  have h := torusDist_triangle (towerCorner L N K i c.site) x (towerCorner L N K i c₀.site)
  rw [torusDist_comm] at hc
  nlinarith


omit [DecidableEq κ] in
/-- The pointwise form of `sum_repr_sum_sq_le_of_card`. -/
theorem sum_repr_sum_sq_le_of_card_pt {C : Type*} [Fintype C] (w : C → selfAdjoint A)
    (S : Finset C) (hS : ∀ c, c ∉ S → w c = 0) {M : ℝ} (hM : (#S : ℝ) ≤ M) :
    ∑ α, b.repr (∑ c, w c) α ^ 2 ≤ M * ∑ c, ∑ α, b.repr (w c) α ^ 2 := by
  have e : ∑ c, w c = ∑ c ∈ S, w c := (sum_subset (subset_univ _) fun c _ hc ↦ hS c hc).symm
  rw [e]
  have hnn : ∀ c, 0 ≤ ∑ α, b.repr (w c) α ^ 2 := fun c ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  calc ∑ α, b.repr (∑ c ∈ S, w c) α ^ 2 ≤ #S * ∑ c ∈ S, ∑ α, b.repr (w c) α ^ 2 :=
        sum_repr_finsetSum_sq_le b _ _
    _ ≤ M * ∑ c, ∑ α, b.repr (w c) α ^ 2 :=
        mul_le_mul hM (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ ↦ hnn c)
          (sum_nonneg fun c _ ↦ hnn c) ((Nat.cast_nonneg _).trans hM)

/-- **The curl and the divergence of the lift at `U`** (rs17 (14.13)–(14.14) at `U ≠ 1`, the curl
and Landau parts): with one frame `u_c` per row whose gauge transform has its links within
`(d + 2) L^{K-i}` of the corner of `c` within `δ` of `1`, the lift
`J y = ∑_c Ad(u_c⁻¹) (Ψ_c ⊗ Ad(g_c) y_c)` has
`∑ ‖C_U J y‖² + ∑ ‖D_U* J y‖² ≤ M ((8 d + 2) C_Ψ + 1440 d χ⁴ 16^{d-1} (δ m)²) m^{d-2} ∑ ‖y‖²`,
`M = d e 4^d (2 d + 2)^d` (bounded overlap, `card_filter_torusDist_towerCorner_site_le`). -/
theorem sum_repr_curl_add_div_towerLift_le {χ : ℝ}
    (hχ : ∀ z : selfAdjoint A, ‖(z : A)‖ ^ 2 ≤ χ ^ 2 * ∑ a, b.repr z a ^ 2 ∧
      ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i ≤ K)
    (u : LatticeLink (ι → ZMod (towerSize L N i)) ι → (ι → ZMod (towerSize L N K)) → unitary A)
    (g : LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A) {δ : ℝ}
    (hlink : ∀ c, ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      torusDist l.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 2) * (L : ℝ) ^ (K - i) →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (u c) U l :
        unitary A) : A) - 1‖ ≤ δ)
    (y : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A) :
    (∑ x : ι → ZMod (towerSize L N K), ∑ μ : ι, ∑ ν : ι, ∑ α, b.repr
        (selfAdjoint.unitaryConjLinear (U ⟨x, μ⟩)
          ((∑ c, frameConjInv (u c) (towerLiftColumn hi c (selfAdjoint.unitaryConjLinear (g c)
            (y c)))) ⟨x + Pi.single μ 1, ν⟩) -
          (∑ c, frameConjInv (u c) (towerLiftColumn hi c (selfAdjoint.unitaryConjLinear (g c)
            (y c)))) ⟨x, ν⟩ -
        (selfAdjoint.unitaryConjLinear (U ⟨x, ν⟩)
          ((∑ c, frameConjInv (u c) (towerLiftColumn hi c (selfAdjoint.unitaryConjLinear (g c)
            (y c)))) ⟨x + Pi.single ν 1, μ⟩) -
          (∑ c, frameConjInv (u c) (towerLiftColumn hi c (selfAdjoint.unitaryConjLinear (g c)
            (y c)))) ⟨x, μ⟩)) α ^ 2) +
      ∑ z : ι → ZMod (towerSize L N K), ∑ α, b.repr (∑ ν : ι,
        (selfAdjoint.unitaryConjLinear (U ⟨z - Pi.single ν 1, ν⟩)⁻¹
          ((∑ c, frameConjInv (u c) (towerLiftColumn hi c (selfAdjoint.unitaryConjLinear (g c)
            (y c)))) ⟨z - Pi.single ν 1, ν⟩) -
          (∑ c, frameConjInv (u c) (towerLiftColumn hi c (selfAdjoint.unitaryConjLinear (g c)
            (y c)))) ⟨z, ν⟩)) α ^ 2 ≤
      Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
          (2 * Fintype.card ι + 2 : ℝ) ^ Fintype.card ι) *
        (((8 * Fintype.card ι + 2) *
          (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2)) +
        1440 * Fintype.card ι * χ ^ 4 * 16 ^ (Fintype.card ι - 1) *
          (δ * (L : ℝ) ^ (K - i)) ^ 2) *
        ((L : ℝ) ^ (K - i)) ^ Fintype.card ι * (((L : ℝ) ^ (K - i))⁻¹) ^ 2) *
          ∑ c, ∑ α, b.repr (y c) α ^ 2 := by
  have hL : 0 < L := NeZero.pos L
  set m : ℝ := (L : ℝ) ^ (K - i) with hm
  have hm1 : 1 ≤ m := one_le_pow₀ (by exact_mod_cast hL)
  set M : ℝ := Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
    (2 * Fintype.card ι + 2 : ℝ) ^ Fintype.card ι) with hMdef
  have hM0 : 0 ≤ M := by positivity
  set J : LatticeLink (ι → ZMod (towerSize L N i)) ι → FineField ι A L N K := fun c ↦
    frameConjInv (u c) (towerLiftColumn hi c (selfAdjoint.unitaryConjLinear (g c) (y c))) with hJ
  have hfar : ∀ (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (z : ι → ZMod (towerSize L N K))
      (ρ : ι),
      (Fintype.card ι + 1) * m < torusDist z (towerCorner L N K i c.site) → J c ⟨z, ρ⟩ = 0 := by
    intro c z ρ h
    have hcol : towerLiftColumn hi c (selfAdjoint.unitaryConjLinear (g c) (y c)) ⟨z, ρ⟩ = 0 := by
      by_contra hne
      have := torusDist_le_of_towerLiftColumn_ne_zero (l := ⟨z, ρ⟩) hi c _ hne
      change torusDist z _ ≤ _ at this
      linarith
    apply Subtype.ext
    simp only [hJ, coe_frameConjInv_apply, hcol, ZeroMemClass.coe_zero, mul_zero, zero_mul]
  have hstep : ∀ (x z : ι → ZMod (towerSize L N K)), torusDist x z ≤ 1 →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      (Fintype.card ι + 1) * m + 1 < torusDist x (towerCorner L N K i c.site) →
      (Fintype.card ι + 1) * m < torusDist z (towerCorner L N K i c.site) := fun x z hxz c h ↦ by
    have := torusDist_triangle x z (towerCorner L N K i c.site)
    linarith
  have hS : ∀ x : ι → ZMod (towerSize L N K), (#{c : LatticeLink (ι → ZMod (towerSize L N i)) ι |
      torusDist x (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) * m + 1} : ℝ) ≤ M :=
    fun x ↦ card_filter_torusDist_towerCorner_site_le hi x
  -- the curl of the sum
  have hcurl : ∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι), ∑ α, b.repr
      (selfAdjoint.unitaryConjLinear (U ⟨x, μ⟩) ((∑ c, J c) ⟨x + Pi.single μ 1, ν⟩) -
        (∑ c, J c) ⟨x, ν⟩ - (selfAdjoint.unitaryConjLinear (U ⟨x, ν⟩)
          ((∑ c, J c) ⟨x + Pi.single ν 1, μ⟩) - (∑ c, J c) ⟨x, μ⟩)) α ^ 2 ≤
      M * ∑ c, ∑ α, b.repr (selfAdjoint.unitaryConjLinear (U ⟨x, μ⟩) (J c ⟨x + Pi.single μ 1, ν⟩) -
        J c ⟨x, ν⟩ - (selfAdjoint.unitaryConjLinear (U ⟨x, ν⟩) (J c ⟨x + Pi.single ν 1, μ⟩) -
          J c ⟨x, μ⟩)) α ^ 2 := fun x μ ν ↦ by
    have e : selfAdjoint.unitaryConjLinear (U ⟨x, μ⟩) ((∑ c, J c) ⟨x + Pi.single μ 1, ν⟩) -
        (∑ c, J c) ⟨x, ν⟩ - (selfAdjoint.unitaryConjLinear (U ⟨x, ν⟩)
          ((∑ c, J c) ⟨x + Pi.single ν 1, μ⟩) - (∑ c, J c) ⟨x, μ⟩) =
        ∑ c, (selfAdjoint.unitaryConjLinear (U ⟨x, μ⟩) (J c ⟨x + Pi.single μ 1, ν⟩) -
          J c ⟨x, ν⟩ - (selfAdjoint.unitaryConjLinear (U ⟨x, ν⟩) (J c ⟨x + Pi.single ν 1, μ⟩) -
            J c ⟨x, μ⟩)) := by
      simp only [Finset.sum_apply, map_sum, sum_sub_distrib]
    rw [e]
    refine sum_repr_sum_sq_le_of_card_pt b _ _ (fun c hc ↦ ?_) (hS x)
    simp only [mem_filter, mem_univ, true_and, not_le] at hc
    have h1 := hfar c _ μ (hstep x (x + Pi.single ν 1) (torusDist_add_single_le x ν) c hc)
    have h2 := hfar c _ ν (hstep x (x + Pi.single μ 1) (torusDist_add_single_le x μ) c hc)
    have h3 := hfar c x ν (by linarith)
    have h4 := hfar c x μ (by linarith)
    rw [h1, h2, h3, h4]
    simp
  -- the divergence of the sum
  have hdiv : ∀ z : ι → ZMod (towerSize L N K), ∑ α, b.repr (∑ ν : ι,
      (selfAdjoint.unitaryConjLinear (U ⟨z - Pi.single ν 1, ν⟩)⁻¹
        ((∑ c, J c) ⟨z - Pi.single ν 1, ν⟩) - (∑ c, J c) ⟨z, ν⟩)) α ^ 2 ≤
      M * ∑ c, ∑ α, b.repr (∑ ν : ι, (selfAdjoint.unitaryConjLinear (U ⟨z - Pi.single ν 1, ν⟩)⁻¹
        (J c ⟨z - Pi.single ν 1, ν⟩) - J c ⟨z, ν⟩)) α ^ 2 := fun z ↦ by
    have e : ∑ ν : ι, (selfAdjoint.unitaryConjLinear (U ⟨z - Pi.single ν 1, ν⟩)⁻¹
        ((∑ c, J c) ⟨z - Pi.single ν 1, ν⟩) - (∑ c, J c) ⟨z, ν⟩) =
        ∑ c, ∑ ν : ι, (selfAdjoint.unitaryConjLinear (U ⟨z - Pi.single ν 1, ν⟩)⁻¹
          (J c ⟨z - Pi.single ν 1, ν⟩) - J c ⟨z, ν⟩) := by
      rw [sum_comm]
      simp only [Finset.sum_apply, map_sum, sum_sub_distrib]
    rw [e]
    refine sum_repr_sum_sq_le_of_card_pt b _ _ (fun c hc ↦ ?_) (hS z)
    simp only [mem_filter, mem_univ, true_and, not_le] at hc
    refine sum_eq_zero fun ν _ ↦ ?_
    have hzν : torusDist z (z - Pi.single ν 1) ≤ 1 := by
      have := torusDist_add_single_le (z - Pi.single ν 1) ν
      rw [sub_add_cancel, torusDist_comm] at this
      exact this
    rw [hfar c _ ν (hstep z _ hzν c hc), hfar c z ν (by linarith)]
    simp
  have hcol : ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      (∑ x : ι → ZMod (towerSize L N K), ∑ μ : ι, ∑ ν : ι, ∑ α, b.repr
        (selfAdjoint.unitaryConjLinear (U ⟨x, μ⟩) (J c ⟨x + Pi.single μ 1, ν⟩) -
          J c ⟨x, ν⟩ - (selfAdjoint.unitaryConjLinear (U ⟨x, ν⟩) (J c ⟨x + Pi.single ν 1, μ⟩) -
            J c ⟨x, μ⟩)) α ^ 2) +
      ∑ z : ι → ZMod (towerSize L N K), ∑ α, b.repr (∑ ν : ι,
        (selfAdjoint.unitaryConjLinear (U ⟨z - Pi.single ν 1, ν⟩)⁻¹
          (J c ⟨z - Pi.single ν 1, ν⟩) - J c ⟨z, ν⟩)) α ^ 2 ≤
      (((8 * Fintype.card ι + 2) *
          (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2)) +
        1440 * Fintype.card ι * χ ^ 4 * 16 ^ (Fintype.card ι - 1) * (δ * m) ^ 2) *
        m ^ Fintype.card ι * (m⁻¹) ^ 2) * ∑ α, b.repr (y c) α ^ 2 := fun c ↦ by
    have h := sum_repr_curl_add_div_towerLiftFrame_le b hχ hτ hb U (u c) hi c
      (selfAdjoint.unitaryConjLinear (g c) (y c)) (hlink c)
    rwa [sum_repr_unitaryConjLinear_sq b hτ hb] at h
  have hswap : ∀ F : LatticeLink (ι → ZMod (towerSize L N i)) ι →
      (ι → ZMod (towerSize L N K)) → ι → ι → ℝ,
      ∑ x, ∑ μ, ∑ ν, ∑ c, F c x μ ν = ∑ c, ∑ x, ∑ μ, ∑ ν, F c x μ ν := fun F ↦ by
    calc ∑ x, ∑ μ, ∑ ν, ∑ c, F c x μ ν = ∑ x, ∑ μ, ∑ c, ∑ ν, F c x μ ν :=
          sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_comm
      _ = ∑ x, ∑ c, ∑ μ, ∑ ν, F c x μ ν := sum_congr rfl fun x _ ↦ sum_comm
      _ = _ := sum_comm
  calc _ ≤ (∑ x : ι → ZMod (towerSize L N K), ∑ μ : ι, ∑ ν : ι, M * ∑ c, ∑ α, b.repr
          (selfAdjoint.unitaryConjLinear (U ⟨x, μ⟩) (J c ⟨x + Pi.single μ 1, ν⟩) -
            J c ⟨x, ν⟩ - (selfAdjoint.unitaryConjLinear (U ⟨x, ν⟩) (J c ⟨x + Pi.single ν 1, μ⟩) -
              J c ⟨x, μ⟩)) α ^ 2) +
        ∑ z : ι → ZMod (towerSize L N K), M * ∑ c, ∑ α, b.repr (∑ ν : ι,
          (selfAdjoint.unitaryConjLinear (U ⟨z - Pi.single ν 1, ν⟩)⁻¹
            (J c ⟨z - Pi.single ν 1, ν⟩) - J c ⟨z, ν⟩)) α ^ 2 :=
        add_le_add (sum_le_sum fun x _ ↦ sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦ hcurl x μ ν)
          (sum_le_sum fun z _ ↦ hdiv z)
    _ = M * ∑ c, ((∑ x : ι → ZMod (towerSize L N K), ∑ μ : ι, ∑ ν : ι, ∑ α, b.repr
          (selfAdjoint.unitaryConjLinear (U ⟨x, μ⟩) (J c ⟨x + Pi.single μ 1, ν⟩) -
            J c ⟨x, ν⟩ - (selfAdjoint.unitaryConjLinear (U ⟨x, ν⟩) (J c ⟨x + Pi.single ν 1, μ⟩) -
              J c ⟨x, μ⟩)) α ^ 2) +
        ∑ z : ι → ZMod (towerSize L N K), ∑ α, b.repr (∑ ν : ι,
          (selfAdjoint.unitaryConjLinear (U ⟨z - Pi.single ν 1, ν⟩)⁻¹
            (J c ⟨z - Pi.single ν 1, ν⟩) - J c ⟨z, ν⟩)) α ^ 2) := by
        simp only [← mul_sum]
        rw [hswap, ← mul_add,
          sum_comm (s := (univ : Finset (ι → ZMod (towerSize L N K))))
            (t := (univ : Finset (LatticeLink (ι → ZMod (towerSize L N i)) ι))),
          ← sum_add_distrib]
    _ ≤ M * ∑ c, ((((8 * Fintype.card ι + 2) *
          (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2)) +
        1440 * Fintype.card ι * χ ^ 4 * 16 ^ (Fintype.card ι - 1) * (δ * m) ^ 2) *
        m ^ Fintype.card ι * (m⁻¹) ^ 2) * ∑ α, b.repr (y c) α ^ 2) := by
        gcongr with c
        exact hcol c
    _ = _ := by rw [← mul_sum, ← mul_assoc]

end TowerColumn

/-! ### The line sums of the tower as the `Q` of the operator of the `1`-forms -/

section LineSums

omit [DecidableEq κ] in
/-- **The links of level `i` are the bonds of the uniform geometry with `K - i` layers**:
`towerLevelBond` is a bijection. -/
theorem bijective_towerLevelBond {i : ℕ} (hi : i ≤ K) :
    Function.Bijective (towerLevelBond (ι := ι) (L := L) (N := N) (K := K) hi) := by
  refine ⟨fun c c' h ↦ ?_, fun r ↦ ?_⟩
  · have h1 := congrArg (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
      (fun _ ↦ univ) ↦ r.1.1.2) h
    have h2 := congrArg (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
      (fun _ ↦ univ) ↦ r.1.2) h
    exact LatticeLink.ext (towerCorner_injective hi h1) h2
  · obtain ⟨hj, hc⟩ := (isLevelBond_univ_const_univ_iff L (K - i) _ _ _).1 r.2
    refine ⟨⟨towerIndex L N K i r.1.1.2, r.1.2⟩, Subtype.ext ?_⟩
    change ((Fin.last (K - i), towerCorner L N K i (towerIndex L N K i r.1.1.2)), r.1.2) = r.1
    rw [towerCorner_towerIndex_of_blockCorner hi hc]
    exact Prod.ext (Prod.ext (Fin.ext hj.symm) rfl) rfl

omit [DecidableEq κ] in
/-- The row of a bond of the uniform geometry: the link of level `i` of its corner. -/
theorem towerIndex_towerLevelBond {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    (⟨towerIndex L N K i (towerLevelBond hi c).1.1.2, (towerLevelBond hi c).1.2⟩ :
      LatticeLink (ι → ZMod (towerSize L N i)) ι) = c := by
  change (⟨towerIndex L N K i (towerCorner L N K i c.site), c.dir⟩ :
    LatticeLink (ι → ZMod (towerSize L N i)) ι) = c
  rw [towerIndex_towerCorner hi]

/-- **The line sums at `U` in the coordinates of the operator of the `1`-forms**: the matrix
`Q = m^d · toMatrix Q^B_i(U)` on the bonds of the uniform geometry (Ruling 1: the tower itself,
`toMatrix_towerBlockSumAverage_one_mulVec` at `U = 1`) reads the coordinates of `Y` as
`m^d (Q^B_i(U) Y)(c_r)`, `c_r` the link of level `i` of the corner of the bond `r`. -/
theorem towerLineSum_mulVec (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {i : ℕ} (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
      (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
        (towerBlockSumAverage contourFamily U i)
          (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
    (Y : FineField ι A L N K) (r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
      (fun _ ↦ univ) × κ) :
    (Q *ᵥ fun p ↦ ((b.repr (Y ⟨p.1.1, p.1.2⟩) p.2 : ℝ) : ℂ)) r =
      ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
        b.repr (towerBlockSumAverage contourFamily U i Y
          ⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩) r.2 : ℝ) : ℂ) := by
  subst hQ
  set M := LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
    (towerBlockSumAverage contourFamily U i) with hM
  have h := congrFun (LinearMap.toMatrix_mulVec_repr (levelBasis b K) (levelBasis b i)
    (towerBlockSumAverage contourFamily U i) Y) (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2)
  rw [← hM, levelBasis_repr_apply] at h
  rw [← h]
  simp only [mulVec, dotProduct, of_apply, Complex.ofReal_mul, Complex.ofReal_sum]
  rw [mul_sum]
  refine Fintype.sum_equiv ((LatticeLink.equivProd.prodCongr (Equiv.refl κ)).symm) _ _
    fun p ↦ ?_
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
    levelBasis_repr_apply]
  push_cast
  rw [mul_assoc]
  rfl


/-- **The averaging energy of a field** (CMP 99 (3.16) at `U`, weights `a m^{-d-4}`):
`∑_r W_r ‖(Q Y)_r‖² = a m^{d-2} ∑_c ‖P_i(U) Y (c)‖²_b`, `P_i(U) = m⁻¹ Q^B_i(U)` the normalised
tower. -/
theorem sum_levelBondWeight_mul_norm_towerLineSum_sq
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i ≤ K)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
      (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
        (towerBlockSumAverage contourFamily U i)
          (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
    (a : ℝ) (Y : FineField ι A L N K) :
    ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
        ‖(Q *ᵥ fun p ↦ ((b.repr (Y ⟨p.1.1, p.1.2⟩) p.2 : ℝ) : ℂ)) r‖ ^ 2 =
      a * ((L : ℝ) ^ (K - i)) ^ Fintype.card ι * (((L : ℝ) ^ (K - i))⁻¹) ^ 2 *
        ∑ c, ∑ α, b.repr (towerBlockSumAverageNormalized contourFamily U i Y c) α ^ 2 := by
  have hL : 0 < L := NeZero.pos L
  set m : ℝ := (L : ℝ) ^ (K - i) with hm
  have hm0 : 0 < m := pow_pos (by exact_mod_cast hL) _
  have hlev : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
      (fun _ ↦ univ), (r.1.1.1 : ℕ) = K - i := fun r ↦
    ((isLevelBond_univ_const_univ_iff L (K - i) _ _ _).1 r.2).1
  have hPB : towerBlockSumAverage contourFamily U i = m • towerBlockSumAverageNormalized
      contourFamily U i := by
    rw [towerBlockSumAverageNormalized_eq_smul, smul_smul, mul_inv_cancel₀ hm0.ne', one_smul]
  have hpt : ∀ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
      ‖(Q *ᵥ fun p ↦ ((b.repr (Y ⟨p.1.1, p.1.2⟩) p.2 : ℝ) : ℂ)) r‖ ^ 2 =
      a * m ^ Fintype.card ι * (m⁻¹) ^ 2 * b.repr (towerBlockSumAverageNormalized contourFamily
        U i Y ⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩) r.2 ^ 2 := fun r ↦ by
    rw [towerLineSum_mulVec b U Q hQ Y r, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      levelBondWeight, hlev r.1, hPB, LinearMap.smul_apply, Pi.smul_apply, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [sum_congr rfl fun r _ ↦ hpt r, ← mul_sum, Fintype.sum_prod_type]
  congr 1
  exact (Fintype.sum_bijective (towerLevelBond hi) (bijective_towerLevelBond hi) _ _
    fun c ↦ by dsimp only; rw [towerIndex_towerLevelBond hi c]).symm

omit [DecidableEq κ] in
/-- **Sums over the bonds of the uniform geometry are sums over the links of level `i`**
(`towerLevelBond` is a bijection). -/
theorem sum_towerLevelBond_eq {M : Type*} [AddCommMonoid M] {i : ℕ} (hi : i ≤ K)
    (g : LatticeLink (ι → ZMod (towerSize L N i)) ι → κ → M) :
    ∑ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i) (fun _ ↦ univ) × κ,
      g ⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩ r.2 = ∑ c, ∑ α, g c α := by
  rw [Fintype.sum_prod_type]
  exact (Fintype.sum_bijective (towerLevelBond hi) (bijective_towerLevelBond hi) _ _
    fun c ↦ by dsimp only; rw [towerIndex_towerLevelBond hi c]).symm

/-- **The line sums at `U` read the normalised tower**: `(Q Y)_r = m^{d+1} (P_i(U) Y)(c_r)`,
`P_i(U) = m⁻¹ Q^B_i(U)`, `m = L^{K-i}`. -/
theorem towerLineSum_mulVec_normalized
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
      (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
        (towerBlockSumAverage contourFamily U i)
          (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
    (Y : FineField ι A L N K) (r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
      (fun _ ↦ univ) × κ) :
    (Q *ᵥ fun p ↦ ((b.repr (Y ⟨p.1.1, p.1.2⟩) p.2 : ℝ) : ℂ)) r =
      ((((L : ℝ) ^ (K - i)) ^ (Fintype.card ι + 1) *
        b.repr (towerBlockSumAverageNormalized contourFamily U i Y
          ⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩) r.2 : ℝ) : ℂ) := by
  have hL : 0 < L := NeZero.pos L
  have hm0 : 0 < (L : ℝ) ^ (K - i) := pow_pos (by exact_mod_cast hL) _
  rw [towerLineSum_mulVec b U Q hQ Y r, towerBlockSumAverageNormalized_eq_smul,
    LinearMap.smul_apply, Pi.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  rw [pow_succ]
  field_simp

end LineSums


/-! ### (14.14) at a background -/

section Energy

open scoped Real

variable (ι A) in
/-- The constant of `exists_re_star_dotProduct_multiscaleOneFormOperator_towerLift_le`:
`M ((8 d + 2) C_Ψ + 1440 d χ⁴ 16^{d-1} β²) + a (2 χ⁴ ε² + 2)`, `M = d e 4^d (2 d + 2)^d`,
`C_Ψ = 2 · 73² · 16^{d-1} + 1152 · 16^{d-2}`, `β = d (4 (3 d + 2) + 2 (7 d + 5)) α₀`,
`ε = towerLiftDefectConst ι A L α₀ i`: constants of the dimension, the representation (`χ`), the
coupling `a` and `α₀`, not of `N`, `K` or `i` beyond `ε = O(α₀ L^{-i})`. -/
noncomputable def towerLiftEnergyConst (L : ℕ) [NeZero L] (χ α₀ a : ℝ) (i : ℕ) : ℝ :=
  Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
      (2 * Fintype.card ι + 2 : ℝ) ^ Fintype.card ι) *
    ((8 * Fintype.card ι + 2) *
        (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2)) +
      1440 * Fintype.card ι * χ ^ 4 * 16 ^ (Fintype.card ι - 1) *
        (Fintype.card ι * (4 * (3 * Fintype.card ι + 2) +
          2 * ((7 * Fintype.card ι + 5 : ℕ) : ℝ)) * α₀) ^ 2) +
    a * (2 * χ ^ 4 * towerLiftDefectConst ι A L α₀ i ^ 2 + 2)

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- The arithmetic of `exists_re_star_dotProduct_multiscaleOneFormOperator_towerLift_le`. -/
theorem towerLiftEnergy_assemble {E Cu Dv Q β t m a Y M C₀ c₁ χ ε : ℝ} {c : ℕ}
    (hδm : t ^ 2 ≤ β ^ 2) (hc₁ : 0 ≤ c₁) (ha : 0 ≤ a) (hY0 : 0 ≤ Y) (hm0 : 0 < m)
    (hCu : 0 ≤ Cu) (hM : 0 ≤ M)
    (hT : E ≤ 1 / 2 * Cu + Dv + a * m ^ c * (m⁻¹) ^ 2 * Q)
    (hCD : Cu + Dv ≤ M * ((C₀ + c₁ * t ^ 2) * m ^ c * (m⁻¹) ^ 2) * Y)
    (hPJ : Q ≤ (2 * χ ^ 4 * ε ^ 2 + 2) * Y) :
    E ≤ (M * (C₀ + c₁ * β ^ 2) + a * (2 * χ ^ 4 * ε ^ 2 + 2)) * m ^ c * (m⁻¹) ^ 2 * Y := by
  have hmm : 0 ≤ m ^ c * (m⁻¹) ^ 2 := by positivity
  have h1 : a * m ^ c * (m⁻¹) ^ 2 * Q ≤ a * m ^ c * (m⁻¹) ^ 2 * ((2 * χ ^ 4 * ε ^ 2 + 2) * Y) :=
    mul_le_mul_of_nonneg_left hPJ (by positivity)
  have h2 : (C₀ + c₁ * t ^ 2) * m ^ c * (m⁻¹) ^ 2 ≤ (C₀ + c₁ * β ^ 2) * m ^ c * (m⁻¹) ^ 2 := by
    have : C₀ + c₁ * t ^ 2 ≤ C₀ + c₁ * β ^ 2 := by nlinarith
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right this hmm
  have h3 : M * ((C₀ + c₁ * t ^ 2) * m ^ c * (m⁻¹) ^ 2) * Y ≤
      M * ((C₀ + c₁ * β ^ 2) * m ^ c * (m⁻¹) ^ 2) * Y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hM) hY0
  have e : (M * (C₀ + c₁ * β ^ 2) + a * (2 * χ ^ 4 * ε ^ 2 + 2)) * m ^ c * (m⁻¹) ^ 2 * Y =
      M * ((C₀ + c₁ * β ^ 2) * m ^ c * (m⁻¹) ^ 2) * Y +
        a * m ^ c * (m⁻¹) ^ 2 * ((2 * χ ^ 4 * ε ^ 2 + 2) * Y) := by ring
  rw [e]
  linarith

/-- **(14.14) at a background `U ≠ 1`** (research note rs17 (14.14) at `U`; the energy of the lift
for T. Bałaban's operator of the `1`-forms, CMP 99 (1985), 389, (3.26), at the background):
for `L ≥ 2`, a trace `τ` and a basis `b` of the Lie algebra orthonormal for `τ`, there are
`r > 0` and `χ > 0` (the representation constant of `b`: `‖z‖² ≤ χ² ∑ (b.repr z)²` and
`∑ (b.repr z)² ≤ χ² ‖z‖²`) such that on the tower of tori,
`2 ((2 d + 3) L + 1) ≤ L N`, `4 (3 d + 2) + 2 (7 d + 5) ≤ N`, at every field with
`TowerLoopsNear r U` whose plaquettes are within `α₀ η²` of `1`, `η = L^{-K}`,
`2 α₀ < stepCompareRadius`, `432 κ² α₀ ≤ 1/3`, every level `i ≤ K` has frames `u_c` (one per row)
for which the lift `J y = ∑_c Ad(u_c⁻¹) (Ψ_c ⊗ Ad(ū_c(c)) y_c)` has the defect of
`exists_sum_norm_towerBlockSumAverageNormalized_towerLift_sub_sq_le` and, for the operator
`T_U = multiscaleOneFormOperator univ L (K - i) univ (Ad U) Q' Q a` of the uniform geometry at the
colour field `Ad U` (`selfAdjoint.adjointColour`) with `Q = m^d · toMatrix Q^B_i(U)` (Ruling 1),
**every** averaging `Q'` and every coupling `a ≥ 0`,
`⟨J y, T_U J y⟩ ≤ C m^{d-2} ∑_c ‖y_c‖²_b`, `C = towerLiftEnergyConst ι A L χ α₀ a i`,
`m = L^{K-i}`, uniformly in `N` and `K`. No gauge fixing is used: the Landau part is bounded by
the divergence of the Lipschitz lift (`sum_repr_curl_add_div_towerLift_le`). -/
theorem exists_re_star_dotProduct_multiscaleOneFormOperator_towerLift_le (hL : 2 ≤ L)
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ r > 0, ∃ χ > 0, (∀ z : selfAdjoint A, ‖(z : A)‖ ^ 2 ≤ χ ^ 2 * ∑ a, b.repr z a ^ 2 ∧
      ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2) ∧
      ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      4 * (3 * Fintype.card ι + 2) + 2 * (7 * Fintype.card ι + 5) ≤ N →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, TowerLoopsNear A L N K r U →
      ∀ α₀ : ℝ, 0 ≤ α₀ → 2 * α₀ < stepCompareRadius ι A L →
      432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3 →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ i (hi : i ≤ K), ∃ u : LatticeLink (ι → ZMod (towerSize L N i)) ι →
        (ι → ZMod (towerSize L N K)) → unitary A,
      (∀ y : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A,
        ∑ c', ‖(towerBlockSumAverageNormalized contourFamily U i
          (∑ c, frameConjInv (u c) (towerLiftColumn hi c (selfAdjoint.unitaryConjLinear
            (levelGaugeN A L N K (u c) i c.site) (y c)))) c' : A) - (y c' : A)‖ ^ 2 ≤
        towerLiftDefectConst ι A L α₀ i ^ 2 * ∑ c, ‖(y c : A)‖ ^ 2) ∧
      ∀ (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
        (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
          (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ),
        Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
          LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
            (towerBlockSumAverage contourFamily U i)
              (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)) →
        ∀ a : ℝ, 0 ≤ a → ∀ y : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A,
        RCLike.re (star (fun r : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
            ((b.repr ((∑ c, frameConjInv (u c) (towerLiftColumn hi c
              (selfAdjoint.unitaryConjLinear (levelGaugeN A L N K (u c) i c.site) (y c))))
                ⟨r.1.1.1, r.1.1.2⟩) r.1.2 : ℝ) : ℂ)) ⬝ᵥ
          (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a *ᵥ
            fun r ↦ ((b.repr ((∑ c, frameConjInv (u c) (towerLiftColumn hi c
              (selfAdjoint.unitaryConjLinear (levelGaugeN A L N K (u c) i c.site) (y c))))
                ⟨r.1.1.1, r.1.1.2⟩) r.1.2 : ℝ) : ℂ))) ≤
          towerLiftEnergyConst ι A L χ α₀ a i * ((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
            (((L : ℝ) ^ (K - i))⁻¹) ^ 2 * ∑ c, ∑ α, b.repr (y c) α ^ 2 := by
  obtain ⟨r, hr, H⟩ :=
    exists_sum_norm_towerBlockSumAverageNormalized_towerLift_sub_sq_le (ι := ι) (A := A) hL
  obtain ⟨χ, hχ, hbχ⟩ := exists_norm_sq_le_sum_repr_sq b
  refine ⟨r, hr, χ, hχ, hbχ, fun N K _ hN hNb U hU α₀ hα₀ hρ hκ hUp i hi ↦ ?_⟩
  obtain ⟨u, hlink, hdef⟩ := H N K hN hNb U hU α₀ hα₀ hρ hκ hUp i hi
  refine ⟨u, hdef, fun Q' Q hQ a ha y ↦ ?_⟩
  have hL0 : 0 < L := NeZero.pos L
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  set m : ℝ := (L : ℝ) ^ (K - i) with hm
  have hm0 : 0 < m := pow_pos (by linarith) _
  set β : ℝ := Fintype.card ι * (4 * (3 * Fintype.card ι + 2) +
    2 * ((7 * Fintype.card ι + 5 : ℕ) : ℝ)) * α₀ with hβ
  have hβ0 : 0 ≤ β := by positivity
  set ε := towerLiftDefectConst ι A L α₀ i with hε
  set J : FineField ι A L N K := ∑ c, frameConjInv (u c) (towerLiftColumn hi c
    (selfAdjoint.unitaryConjLinear (levelGaugeN A L N K (u c) i c.site) (y c))) with hJ
  set Y : ℝ := ∑ c, ∑ α, b.repr (y c) α ^ 2 with hY
  have hY0 : 0 ≤ Y := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hT := re_star_dotProduct_multiscaleOneFormOperator_univ_le
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a
    (fun p ↦ ((b.repr (J ⟨p.1.1, p.1.2⟩) p.2 : ℝ) : ℂ)) (L := L) (k := K - i)
    (Ω := fun _ ↦ univ)
  rw [sum_norm_covariantCurlMatrix_adjointColour_mulVec_sq b hτ hb U J,
    sum_norm_conjTranspose_torusDiffMatrix_adjointColour_mulVec_sq b hτ hb U J,
    sum_levelBondWeight_mul_norm_towerLineSum_sq b U hi Q hQ a J] at hT
  have hlink' : ∀ c, ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      torusDist l.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 2) * m →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (u c) U l :
        unitary A) : A) - 1‖ ≤ β * ((L : ℝ) ^ K)⁻¹ := fun c l hl ↦ by
    refine hlink c l (hl.trans ?_)
    push_cast
    have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    nlinarith
  have hCD := sum_repr_curl_add_div_towerLift_le b hbχ hτ hb U hi u
    (fun c ↦ levelGaugeN A L N K (u c) i c.site) hlink' y
  have hPJ := sum_repr_sq_le_of_sum_norm_sub_sq_le b hbχ
    (fun c ↦ towerBlockSumAverageNormalized contourFamily U i J c) y (hdef y)
  have hδm : (β * ((L : ℝ) ^ K)⁻¹ * m) ^ 2 ≤ β ^ 2 := by
    have h1 : ((L : ℝ) ^ K)⁻¹ * m ≤ 1 := by
      rw [inv_mul_le_iff₀ (pow_pos (by linarith) _), mul_one, hm]
      exact pow_le_pow_right₀ hLR (Nat.sub_le K i)
    have h3 : 0 ≤ β * ((L : ℝ) ^ K)⁻¹ * m := by positivity
    have h4 : β * ((L : ℝ) ^ K)⁻¹ * m ≤ β := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right hβ0 h1
    nlinarith
  rw [towerLiftEnergyConst]
  exact towerLiftEnergy_assemble hδm (by positivity) ha hY0 hm0 (sum_nonneg fun _ _ ↦
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    hT hCD hPJ

/-- **(14.15) at a background `U ≠ 1`: reduction to the invertibility of `T_U`** (reduction of
rs17 (14.15) at `U`, the lower bound of CMP 99 (1985), 389, Proposition 2.7, at the background, to
the invertibility of `T_U`; owed: the covariant principal coercivity, rs17 O-1 / N1.1; at `U = 1`
the hypothesis holds, `isUnit_multiscaleOneFormOperator_towerLineSum_one`). `T_U` is positive
semidefinite (`posSemidef_multiscaleOneFormOperator`) and the lift has the energy (14.14)
(`exists_re_star_dotProduct_multiscaleOneFormOperator_towerLift_le`); with `χ² ε ≤ 1` for the
defect of the lift, if `T_U` is invertible then
`(1 - χ² ε)² ∑_c ‖y_c‖²_b ≤ C m^{-(d+4)} ⟨ỹ, Q T_U⁻¹ Qᴴ ỹ⟩`, `Q = m^d · toMatrix Q^B_i(U)` read on
the `1`-forms of the torus, `ỹ_r = y_{c_r}` the coordinates of `y` on the bonds of the uniform
geometry, `C = towerLiftEnergyConst ι A L χ α₀ a i`, `m = L^{K-i}`, uniformly in `N` and `K`.
With `b = m⁻¹ ỹ` (the sum normalisation) this reads `(1 - χ² ε)² ‖b‖²_F ≤ C ⟨z, Q T_U⁻¹ Qᴴ z⟩`,
`z = m⁻² b`, the form of `sum_mul_norm_sq_le_re_star_dotProduct_levelLineSum_inv_mulVec`. -/
theorem exists_sq_mul_sum_repr_sq_le_re_star_dotProduct_towerLineSum_inv_mulVec (hL : 2 ≤ L)
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ r > 0, ∃ χ > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      4 * (3 * Fintype.card ι + 2) + 2 * (7 * Fintype.card ι + 5) ≤ N →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, TowerLoopsNear A L N K r U →
      ∀ α₀ : ℝ, 0 ≤ α₀ → 2 * α₀ < stepCompareRadius ι A L →
      432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3 →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ i, i ≤ K → χ ^ 2 * towerLiftDefectConst ι A L α₀ i ≤ 1 →
      ∀ (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
        (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
          (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ),
        Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
          LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
            (towerBlockSumAverage contourFamily U i)
              (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)) →
        ∀ a : ℝ, 0 ≤ a → IsUnit (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a) →
        ∀ y : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A,
        (1 - χ ^ 2 * towerLiftDefectConst ι A L α₀ i) ^ 2 * ∑ c, ∑ α, b.repr (y c) α ^ 2 ≤
          towerLiftEnergyConst ι A L χ α₀ a i * (((L : ℝ) ^ (K - i))⁻¹) ^ (Fintype.card ι + 4) *
            RCLike.re (star (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L
                (K - i) (fun _ ↦ univ) × κ ↦
                ((b.repr (y ⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
              ((Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K)))
                  κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) *
                (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
                  (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a)⁻¹ *
                (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K)))
                  κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))ᴴ) *ᵥ
                fun r ↦ ((b.repr (y ⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩) r.2 : ℝ) : ℂ))) := by
  obtain ⟨r, hr, χ, hχ, hbχ, H⟩ :=
    exists_re_star_dotProduct_multiscaleOneFormOperator_towerLift_le (ι := ι) b hL hτ hb
  refine ⟨r, hr, χ, hχ, fun N K _ hN hNb U hU α₀ hα₀ hρ hκ hUp i hi hχε Q' Q hQ a ha hTu y ↦ ?_⟩
  obtain ⟨u, hdef, hE⟩ := H N K hN hNb U hU α₀ hα₀ hρ hκ hUp i hi
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (0 : ℝ) < L - 1 := by linarith
  have hCB := stepBlockSumConst_nonneg (ι := ι) (A := A) L
  have hε0 : 0 ≤ towerLiftDefectConst ι A L α₀ i := by
    simp only [towerLiftDefectConst, blockSumCompareConst]
    positivity
  have hm0 : (0 : ℝ) < (L : ℝ) ^ (K - i) := pow_pos (by linarith) _
  set ε := towerLiftDefectConst ι A L α₀ i with hε
  set T := multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a with hT
  set Q₁ := Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K)))
    κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) with hQ₁
  set J : FineField ι A L N K := ∑ c, frameConjInv (u c) (towerLiftColumn hi c
    (selfAdjoint.unitaryConjLinear (levelGaugeN A L N K (u c) i c.site) (y c))) with hJ
  set x : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ :=
    fun r ↦ ((b.repr (J ⟨r.1.1.1, r.1.1.2⟩) r.1.2 : ℝ) : ℂ) with hx
  set w : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i) (fun _ ↦ univ) × κ →
    ℂ := fun r ↦ ((b.repr (y ⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩) r.2 : ℝ) : ℂ) with hw
  set Y : ℝ := ∑ c, ∑ α, b.repr (y c) α ^ 2 with hY
  set P := towerBlockSumAverageNormalized contourFamily U i J with hP
  set c₀ : ℂ := (((((L : ℝ) ^ (K - i)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ) with hc₀
  have hwY : ∑ r, ‖w r‖ ^ 2 = Y := by
    simp only [hw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact sum_towerLevelBond_eq hi fun c α ↦ b.repr (y c) α ^ 2
  have hext : Function.extend Subtype.val x 0 =
      fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((b.repr (J ⟨p.1.1, p.1.2⟩) p.2 : ℝ) : ℂ) :=
    extend_val_bondOn_univ fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      ((b.repr (J ⟨p.1.1, p.1.2⟩) p.2 : ℝ) : ℂ)
  have hBx : ∀ r, ((c₀ • Q₁) *ᵥ x) r = ((b.repr (P ⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩) r.2 :
      ℝ) : ℂ) := fun r ↦ by
    rw [smul_mulVec, Pi.smul_apply, hQ₁,
      submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective, hext,
      towerLineSum_mulVec_normalized b U Q hQ J r, smul_eq_mul, hc₀, ← Complex.ofReal_mul,
      ← mul_assoc, inv_mul_cancel₀ (pow_pos hm0 _).ne', one_mul]
  have hdefw : ∑ r, ‖((c₀ • Q₁) *ᵥ x) r - w r‖ ^ 2 ≤ (χ ^ 2 * ε) ^ 2 * ∑ r, ‖w r‖ ^ 2 := by
    rw [hwY]
    simp only [hBx, hw, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc _ = ∑ c, ∑ α, (b.repr (P c) α - b.repr (y c) α) ^ 2 :=
          sum_towerLevelBond_eq hi fun c α ↦ (b.repr (P c) α - b.repr (y c) α) ^ 2
      _ = ∑ c, ∑ α, b.repr (P c - y c) α ^ 2 := by simp [map_sub]
      _ ≤ ∑ c, χ ^ 2 * ‖((P c - y c : selfAdjoint A) : A)‖ ^ 2 :=
          sum_le_sum fun c _ ↦ (hbχ _).2
      _ = χ ^ 2 * ∑ c, ‖(P c : A) - (y c : A)‖ ^ 2 := by rw [mul_sum]; rfl
      _ ≤ χ ^ 2 * (ε ^ 2 * ∑ c, ‖(y c : A)‖ ^ 2) := by gcongr; exact hdef y
      _ ≤ χ ^ 2 * (ε ^ 2 * ∑ c, χ ^ 2 * ∑ α, b.repr (y c) α ^ 2) := by
          gcongr with c
          exact (hbχ _).1
      _ = (χ ^ 2 * ε) ^ 2 * Y := by rw [← mul_sum, hY]; ring
  have h1 := Matrix.one_sub_mul_sum_mul_norm_sq_le_re_star_dotProduct (𝕜 := ℂ)
    (ω := fun _ ↦ 1) (fun _ ↦ zero_le_one) (y := w) (v := (c₀ • Q₁) *ᵥ x) (ε := χ ^ 2 * ε)
    (by positivity) (by simp only [one_mul]; exact hdefw)
  have hTpsd : T.PosSemidef := posSemidef_multiscaleOneFormOperator univ
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q ha
  have h2 := Matrix.sq_mul_sum_norm_sq_le_re_star_dotProduct_mul_inv_mul_conjTranspose_mulVec
    (𝕜 := ℂ) hTpsd hTu (c₀ • Q₁) (x := x) (y := w) (θ := 1 - χ ^ 2 * ε)
    (C := towerLiftEnergyConst ι A L χ α₀ a i * ((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
      (((L : ℝ) ^ (K - i))⁻¹) ^ 2) (by linarith)
    (by simpa only [one_mul, RCLike.ofReal_one] using h1)
    (by rw [hwY]; exact hE Q' Q hQ a ha y)
  have hc : (c₀ • Q₁) * T⁻¹ * (c₀ • Q₁)ᴴ =
      ((((((L : ℝ) ^ (K - i)) ^ (Fintype.card ι + 1))⁻¹ ^ 2 : ℝ) : ℂ)) • (Q₁ * T⁻¹ * Q₁ᴴ) := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [hc₀, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [hc, smul_mulVec, dotProduct_smul, smul_eq_mul, RCLike.re_to_complex,
    Complex.re_ofReal_mul, hwY] at h2
  refine h2.trans_eq ?_
  rw [RCLike.re_to_complex]
  have hpow : ((L : ℝ) ^ (K - i)) ^ Fintype.card ι * (((L : ℝ) ^ (K - i))⁻¹) ^ 2 *
      (((L : ℝ) ^ (K - i)) ^ (Fintype.card ι + 1))⁻¹ ^ 2 =
        (((L : ℝ) ^ (K - i))⁻¹) ^ (Fintype.card ι + 4) := by
    generalize (L : ℝ) ^ (K - i) = t at hm0 ⊢
    calc t ^ Fintype.card ι * t⁻¹ ^ 2 * (t ^ (Fintype.card ι + 1))⁻¹ ^ 2 =
        (t * t⁻¹) ^ Fintype.card ι * t⁻¹ ^ (Fintype.card ι + 4) := by rw [← inv_pow]; ring
      _ = t⁻¹ ^ (Fintype.card ι + 4) := by rw [mul_inv_cancel₀ hm0.ne', one_pow, one_mul]
  linear_combination (towerLiftEnergyConst ι A L χ α₀ a i *
    (star w ⬝ᵥ (Q₁ * T⁻¹ * Q₁ᴴ) *ᵥ w).re) * hpow

end Energy

/-! ### The invertibility of `T_U` at the trivial field -/

section TrivialField

/-- **The line sums of the tower at the trivial field are the flat line sums** (the matrix form
of `toMatrix_towerBlockSumAverage_one_mulVec`): at `U = 1` the matrix `Q = m^d · toMatrix Q^B_i(1)`
on the bonds of the uniform geometry is `levelLineSumMatrix` of that geometry, for every order `o`
of the axes. -/
theorem towerLineSum_one_eq (o : List ι) {i : ℕ} (hi : i ≤ K)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
      (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
        (towerBlockSumAverage contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i)
          (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)) :
    Q = levelLineSumMatrix univ o L (K - i) (fun _ ↦ univ) 1 := by
  subst hQ
  ext ⟨r, α⟩ p
  obtain ⟨c, rfl⟩ := (bijective_towerLevelBond hi).2 r
  set q : levelCoordIndex ι κ L N K := (⟨p.1.1, p.1.2⟩, p.2) with hq
  have hv : (fun p' : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      (((Pi.single q (1 : ℝ) : levelCoordIndex ι κ L N K → ℝ) (⟨p'.1.1, p'.1.2⟩, p'.2) : ℝ) :
        ℂ)) = Pi.single p 1 := by
    funext p'
    by_cases h : p' = p
    · subst h
      simp [hq]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne, Complex.ofReal_zero]
      intro h'
      simp only [hq, Prod.mk.injEq, LatticeLink.mk.injEq] at h'
      exact h (Prod.ext (Prod.ext h'.1.1 h'.1.2) h'.2)
  have h := toMatrix_towerBlockSumAverage_one_mulVec b o hi (Pi.single q 1) c α
  rw [hv, mulVec_single_one, mulVec_single_one] at h
  simp only [col_apply] at h
  rw [of_apply]
  dsimp only
  rw [towerIndex_towerLevelBond hi c, ← h, ← pow_mul, mul_comm (K - i)]

/-- **The operator of the `1`-forms of the tower at the trivial field is positive definite**: by
`Ad 1 = 1` and `towerLineSum_one_eq`, `T_1` is the flat operator of the uniform geometry with
`K - i` layers, whose gauge-fixed form is coercive in the scale norm (rs17 (19.4),
`exists_sum_mul_norm_sq_le_gaugeFixed_one`), so `posDef_multiscaleOneFormOperator_one` applies for
`N > 3`, `a > 0` and every averaging `Q'` of the cells with the kernel of the axial cell sum. -/
theorem posDef_multiscaleOneFormOperator_towerLineSum_one [Nonempty ι] [Nonempty κ]
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (hN : 3 < N) {i : ℕ}
    (hi : i ≤ K) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {a : ℝ} (ha : 0 < a)
    {Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ}
    {γ : ℝ} (hγ : 0 < γ)
    (hQ' : IsCellAverage L (K - i) (fun _ ↦ univ) (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L (K - i) (fun _ ↦ univ) 1 Q' a))
    (hker : ∀ l, averageOn univ L (K - i) (fun _ ↦ univ) Q' *ᵥ l = 0 ↔
      averageOn univ L (K - i) (fun _ ↦ univ)
        (layerCellSumMatrix o L (K - i) (fun _ ↦ univ) 1) *ᵥ l = 0)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
      (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
        (towerBlockSumAverage contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i)
          (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)) :
    (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
        ((1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l)) Q' Q a).PosDef := by
  have hL : 0 < L := NeZero.pos L
  have hgeom := isMultiscaleGeometry_towerLevel (ι := ι) (N := N) (K := K) i hL
  obtain ⟨C, ϱ₀, hC, H⟩ := exists_sum_mul_norm_sq_le_gaugeFixed_one ι κ (L := L) hL ha
  have h3 : 3 * L ^ (K - i) < towerSize L N K := by
    rw [towerSize_eq]
    calc 3 * L ^ (K - i) ≤ 3 * L ^ K :=
          Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right hL (Nat.sub_le K i))
      _ < L ^ K * N := by
          rw [mul_comm]
          exact Nat.mul_lt_mul_of_pos_left hN (pow_pos hL K)
  have hcoer := H _ _ _ o hgeom ho ho' ϱ₀ le_rfl fun _ _ _ x hx ↦ (hx (mem_univ x)).elim
  have h1 : (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
      ((1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l)) = 1 := by
    funext l
    exact map_one _
  rw [h1, towerLineSum_one_eq b o hi Q hQ]
  exact posDef_multiscaleOneFormOperator_one hgeom ho ho' ha hC hcoer hγ hQ' hKQ hker

/-- **Witness of the invertibility of `T_U`** in
`exists_sq_mul_sum_repr_sq_le_re_star_dotProduct_towerLineSum_inv_mulVec`: at `U = 1` it holds
for the axial cell sum `Q' = layerCellSumMatrix`, every `a > 0` and `N > 3`. -/
theorem isUnit_multiscaleOneFormOperator_towerLineSum_one [Nonempty ι] [Nonempty κ]
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (hN : 3 < N) {i : ℕ}
    (hi : i ≤ K) {a : ℝ} (ha : 0 < a)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
      (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
        (towerBlockSumAverage contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i)
          (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)) :
    IsUnit (multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
        ((1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l))
      (layerCellSumMatrix (univ : Finset ι).toList L (K - i) (fun _ ↦ univ) 1) Q a) := by
  have hgeom := isMultiscaleGeometry_towerLevel (ι := ι) (N := N) (K := K) i (NeZero.pos L)
  have ho := nodup_toList (univ : Finset ι)
  have ho' : ∀ μ, μ ∈ (univ : Finset ι).toList := fun μ ↦ mem_toList.2 (mem_univ μ)
  have hQ' := isCellAverage_layerCellSumMatrix (κ := κ)
    (U := (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) hgeom ho ho' le_rfl
    (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
    (θ := 1 / 2) (by norm_num) (by norm_num) ha.le
  have hγ := cellBound_one_pos (ι := ι) ha
  have hB := isUnit_multiscaleOperatorOn hgeom ha.le hγ hQ' univ
  exact (posDef_multiscaleOneFormOperator_towerLineSum_one b hτ hb hN hi ho ho' ha hγ hQ'
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hB) (fun _ ↦ Iff.rfl) Q hQ).isUnit

end TrivialField

end LatticeGauge
