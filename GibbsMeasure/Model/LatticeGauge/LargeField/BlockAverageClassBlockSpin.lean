/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClass
public import GibbsMeasure.Model.LatticeGauge.BlockSpinLieAlgebra

/-!
# The linear part of every centred block average, in Lie coordinates

Every member `𝓐` of the averaging class `LatticeGauge.IsBlockAverage` (a reading of T. Bałaban's
unprinted list of the properties of his averaging operations, CMP 109 (1987), p. 254) has, on
every torus of side `M ≥ M₀`, a logarithm `G` at the flat field: `𝓐 (exp (i Z)) = exp (i G Z)`
near `Z = 0`, `G` analytic at `0`, `G 0 = 0`, with derivative along every traceless field `h`
equal to `linearAverageC h` (the class field `analytic`). In **Lie coordinates** — a family
`T : s → M_n(ℂ)` and the real coordinates `x : links × s → ℝ` of the field `∑ₐ x(·, a) Tₐ`; for
`SU(n)`, `T` a real basis of the traceless Hermitian matrices, the Lie algebra up to the factor
`i` — that linear part is the matrix `Q ⊗ₖ 1`, `Q = Abelian.blockAverageMatrix ι L M` the
abelian block average:

* `hasDerivAt_sum_smul_kronecker_of_hasDerivAt_linearAverageC`: for every `G` with the class
  derivative, the derivative of `t ↦ G (t h)` at `0`, `h` the field of coordinates `x`, is the
  field of coordinates `(Q ⊗ₖ 1) x`;
* `eq_kronecker_one_iff_hasDerivAt_sum_smul`: for `T` real-linearly independent and traceless, a
  real matrix `P` is the linear part of `G` in these coordinates iff `P = Q ⊗ₖ 1`;
* `IsBlockAverage.exists_log_hasDerivAt_sum_smul_kronecker`,
  `IsBlockAverage.exists_log_eq_kronecker_one_iff`: the same for the logarithm of every member;
* `IsBlockAverage.exists_log_inv_add_mul_inv_mul_le_penaltySchur`:
  **the Gaussian block-spin step of every member** — for the linear part `P` of the logarithm in
  the coordinates `T`, every fine operator `A` with `μ ‖x‖² ≤ ⟨x, A x⟩`, `μ > 0` (not
  necessarily symmetric) and every penalty `b > 0`, the coarse operator
  `Matrix.penaltySchur A P b` has `(b⁻¹ + κ μ⁻¹)⁻¹ ‖v‖² ≤ ⟨v, D v⟩`, `κ = R · d R`,
  `R = 2 (2 d L + 2 L)` (the Schur constant of `LatticeGauge.sum_sq_blockAverageMatrix_mulVec_le`).

**The two real actions on `M_n(ℂ)`.** `linearAverageC` is stated for a complex C⋆-algebra, whose
real action is the restriction of scalars `(r : ℂ) • X`; the coordinates use the entrywise real
action. The two agree by `rfl` (`Complex.coe_smul`, `Complex.real_smul`; the guard examples
below), so the generic lemmas apply to `M_n(ℂ)` by unification and the statements carry no clash.

The class is consumed through its field `analytic` only; no new average is defined. Witness: the
double-contour average (0.4) at `d = 1`, `L = 2`, `SU(2)`, with the coordinate `diag (1, -1)`.
-/

@[expose] public section

open Filter Topology Finset Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace LatticeGauge

/-- The restriction of scalars of the complex C⋆-algebra `M_n(ℂ)` is its entrywise real action,
by `rfl`. -/
example {n : Type*} [Fintype n] [DecidableEq n] (r : ℝ) (X : Matrix n n ℂ) :
    (r : ℂ) • X = Matrix.of fun i j ↦ r • X i j :=
  rfl

/-- The same, against the real action found by instance search on `M_n(ℂ)`. -/
example {n : Type*} [Fintype n] [DecidableEq n] (r : ℝ) (X : Matrix n n ℂ) :
    (r : ℂ) • X = r • X :=
  rfl

section Coordinates

variable {ι n s : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype s]
  [DecidableEq s] {L M : ℕ} [NeZero L] [NeZero M]

omit [DecidableEq n] [DecidableEq s] in
/-- A real combination of traceless matrices is a traceless field. -/
theorem sum_smul_mem_tracelessFields {Y : Type*} {T : s → Matrix n n ℂ}
    (hT : ∀ a, (T a).trace = 0) (x : Y × s → ℝ) :
    (fun l ↦ ∑ a, x (l, a) • T a) ∈ tracelessFields n Y :=
  mem_tracelessFields.2 fun l ↦ by simp [Matrix.trace_sum, Matrix.trace_smul, hT]

/-- **The linear part in Lie coordinates**: if the derivative at `0` of `t ↦ G (t h)` is
`linearAverageC h` for every traceless field `h` (the class field `analytic`), then for the field
`h = ∑ₐ x(·, a) Tₐ` of real coordinates `x` it is `∑ₐ ((Q ⊗ₖ 1) x)(·, a) Tₐ`,
`Q = Abelian.blockAverageMatrix ι L M`. -/
theorem hasDerivAt_sum_smul_kronecker_of_hasDerivAt_linearAverageC
    {G : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)) →
      LatticeLink (ι → ZMod M) ι → Matrix n n ℂ}
    (hG : ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h))
      (linearAverageC L M (h : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)) 0)
    (T : s → Matrix n n ℂ) (x : LatticeLink (ι → ZMod (L * M)) ι × s → ℝ)
    (h : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)))
    (hh : (h : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) = fun l ↦ ∑ a, x (l, a) • T a) :
    HasDerivAt (fun t : ℝ ↦ G (t • h)) (fun c ↦
      ∑ a, ((Abelian.blockAverageMatrix ι L M ⊗ₖ (1 : Matrix s s ℝ)) *ᵥ x) (c, a) • T a) 0 := by
  refine (hG h).congr_deriv ?_
  rw [hh]
  funext c
  exact linearAverageC_sum_smul_eq_sum_kronecker_mulVec_smul T x c

/-- **The linear part in Lie coordinates is `Q ⊗ₖ 1`**: for `G` as above and a real-linearly
independent family `T` of traceless matrices, a real matrix `P` is the linear part of `G` in the
coordinates `T` — for every `x` the derivative at `0` along the field `∑ₐ x(·, a) Tₐ` is
`∑ₐ (P x)(·, a) Tₐ` — iff `P = Q ⊗ₖ 1`. -/
theorem eq_kronecker_one_iff_hasDerivAt_sum_smul
    {G : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)) →
      LatticeLink (ι → ZMod M) ι → Matrix n n ℂ}
    (hG : ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h))
      (linearAverageC L M (h : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ)) 0)
    {T : s → Matrix n n ℂ} (hT : LinearIndependent ℝ T) (hTr : ∀ a, (T a).trace = 0)
    (P : Matrix (LatticeLink (ι → ZMod M) ι × s) (LatticeLink (ι → ZMod (L * M)) ι × s) ℝ) :
    (∀ (x : LatticeLink (ι → ZMod (L * M)) ι × s → ℝ)
      (h : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι))),
      (h : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) = (fun l ↦ ∑ a, x (l, a) • T a) →
      HasDerivAt (fun t : ℝ ↦ G (t • h)) (fun c ↦ ∑ a, (P *ᵥ x) (c, a) • T a) 0) ↔
      P = Abelian.blockAverageMatrix ι L M ⊗ₖ (1 : Matrix s s ℝ) := by
  refine ⟨fun hP ↦ Matrix.ext_iff_mulVec.2 fun x ↦ funext fun p ↦ ?_, ?_⟩
  · have hx := sum_smul_mem_tracelessFields hTr x
    have hd := (hP x ⟨_, hx⟩ rfl).unique
      (hasDerivAt_sum_smul_kronecker_of_hasDerivAt_linearAverageC hG T x ⟨_, hx⟩ rfl)
    exact Fintype.linearIndependent_iffₛ.1 hT (fun a ↦ (P *ᵥ x) (p.1, a))
      (fun a ↦ ((Abelian.blockAverageMatrix ι L M ⊗ₖ (1 : Matrix s s ℝ)) *ᵥ x) (p.1, a))
      (congrFun hd p.1) p.2
  · rintro rfl x h hh
    exact hasDerivAt_sum_smul_kronecker_of_hasDerivAt_linearAverageC hG T x h hh

end Coordinates

/-! ### Every member of the averaging class -/

section Member

variable {ι n s : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype s]
  [DecidableEq s] {L M M₀ : ℕ} [NeZero L] [NeZero M]
  {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
    LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}

/-- **The linear part of the logarithm of every member, in Lie coordinates**: for every member
`𝓐` of `IsBlockAverage`, every torus of side `M ≥ M₀` and every family `T : s → M_n(ℂ)`, the
logarithm `G` of the class (`𝓐 (exp (i Z)) = exp (i G Z)` near the flat field, `G` analytic,
`G 0 = 0`) has, along the field of real coordinates `x`, the derivative at `0` equal to the field
of coordinates `(Q ⊗ₖ 1) x`, `Q = Abelian.blockAverageMatrix ι L M`. -/
theorem IsBlockAverage.exists_log_hasDerivAt_sum_smul_kronecker (h𝓐 : IsBlockAverage L M₀ 𝓐)
    (hM : M₀ ≤ M) (T : s → Matrix n n ℂ) :
    ∃ G : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)) →
        LatticeLink (ι → ZMod M) ι → Matrix n n ℂ,
      G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      (∀ᶠ (Z : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι))) in 𝓝 0,
        ∀ (hZ : fieldStar (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) = Z)
          (c : LatticeLink (ι → ZMod M) ι),
          ((𝓐 M (specialUnitaryField Z hZ Z.2) c : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) = NormedSpace.exp (Complex.I • G Z c)) ∧
      ∀ (x : LatticeLink (ι → ZMod (L * M)) ι × s → ℝ)
        (h : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι))),
        (h : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) = (fun l ↦ ∑ a, x (l, a) • T a) →
        HasDerivAt (fun t : ℝ ↦ G (t • h)) (fun c ↦
          ∑ a, ((Abelian.blockAverageMatrix ι L M ⊗ₖ (1 : Matrix s s ℝ)) *ᵥ x) (c, a) • T a) 0 := by
  obtain ⟨G, h0, ha, hd, he⟩ := h𝓐.analytic M hM
  exact ⟨G, h0, ha, he, fun x h hh ↦
    hasDerivAt_sum_smul_kronecker_of_hasDerivAt_linearAverageC hd T x h hh⟩

/-- **The linear part of the logarithm of every member is `Q ⊗ₖ 1`**: for every member `𝓐` of
`IsBlockAverage`, every torus of side `M ≥ M₀` and every real-linearly independent family `T` of
traceless matrices (Lie coordinates), the logarithm `G` of the class has linear part `P` in the
coordinates `T` iff `P = Q ⊗ₖ 1`, `Q = Abelian.blockAverageMatrix ι L M`. -/
theorem IsBlockAverage.exists_log_eq_kronecker_one_iff (h𝓐 : IsBlockAverage L M₀ 𝓐)
    (hM : M₀ ≤ M) {T : s → Matrix n n ℂ} (hT : LinearIndependent ℝ T)
    (hTr : ∀ a, (T a).trace = 0) :
    ∃ G : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)) →
        LatticeLink (ι → ZMod M) ι → Matrix n n ℂ,
      G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      (∀ᶠ (Z : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι))) in 𝓝 0,
        ∀ (hZ : fieldStar (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) = Z)
          (c : LatticeLink (ι → ZMod M) ι),
          ((𝓐 M (specialUnitaryField Z hZ Z.2) c : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) = NormedSpace.exp (Complex.I • G Z c)) ∧
      ∀ P : Matrix (LatticeLink (ι → ZMod M) ι × s) (LatticeLink (ι → ZMod (L * M)) ι × s) ℝ,
        (∀ (x : LatticeLink (ι → ZMod (L * M)) ι × s → ℝ)
          (h : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι))),
          (h : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) = (fun l ↦ ∑ a, x (l, a) • T a) →
          HasDerivAt (fun t : ℝ ↦ G (t • h)) (fun c ↦ ∑ a, (P *ᵥ x) (c, a) • T a) 0) ↔
        P = Abelian.blockAverageMatrix ι L M ⊗ₖ (1 : Matrix s s ℝ) := by
  obtain ⟨G, h0, ha, hd, he⟩ := h𝓐.analytic M hM
  exact ⟨G, h0, ha, he, eq_kronecker_one_iff_hasDerivAt_sum_smul hd hT hTr⟩

/-- **The Gaussian block-spin step of every member of the averaging class**: for every member `𝓐`
of `IsBlockAverage`, every torus of side `M ≥ M₀` and every real-linearly independent family `T`
of traceless matrices, let `P` be the linear part of the logarithm of the class in the
coordinates `T`. For every fine operator `A` on the coordinates of the link fields with
`μ ‖x‖² ≤ ⟨x, A x⟩`, `μ > 0` (not necessarily symmetric), and every penalty `b > 0`, the coarse
operator `D = Matrix.penaltySchur A P b` has `(b⁻¹ + κ μ⁻¹)⁻¹ ‖v‖² ≤ ⟨v, D v⟩`, `κ = R · d R`,
`R = 2 (2 d L + 2 L)`. -/
theorem IsBlockAverage.exists_log_inv_add_mul_inv_mul_le_penaltySchur
    (h𝓐 : IsBlockAverage L M₀ 𝓐) (hM : M₀ ≤ M) {T : s → Matrix n n ℂ}
    (hT : LinearIndependent ℝ T) (hTr : ∀ a, (T a).trace = 0) :
    ∃ G : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)) →
        LatticeLink (ι → ZMod M) ι → Matrix n n ℂ,
      G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      (∀ᶠ (Z : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι))) in 𝓝 0,
        ∀ (hZ : fieldStar (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) = Z)
          (c : LatticeLink (ι → ZMod M) ι),
          ((𝓐 M (specialUnitaryField Z hZ Z.2) c : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) = NormedSpace.exp (Complex.I • G Z c)) ∧
      ∀ P : Matrix (LatticeLink (ι → ZMod M) ι × s) (LatticeLink (ι → ZMod (L * M)) ι × s) ℝ,
        (∀ (x : LatticeLink (ι → ZMod (L * M)) ι × s → ℝ)
          (h : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι))),
          (h : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) = (fun l ↦ ∑ a, x (l, a) • T a) →
          HasDerivAt (fun t : ℝ ↦ G (t • h)) (fun c ↦ ∑ a, (P *ᵥ x) (c, a) • T a) 0) →
        ∀ (A : Matrix (LatticeLink (ι → ZMod (L * M)) ι × s)
          (LatticeLink (ι → ZMod (L * M)) ι × s) ℝ) {b μ : ℝ}, 0 < b → 0 < μ →
          (∀ x, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) → ∀ v : LatticeLink (ι → ZMod M) ι × s → ℝ,
          (b⁻¹ + 2 * (2 * Fintype.card ι * L + 2 * L) *
            (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))) * μ⁻¹)⁻¹ * (v ⬝ᵥ v) ≤
            v ⬝ᵥ (penaltySchur A P b *ᵥ v) := by
  obtain ⟨G, h0, ha, he, hP⟩ := h𝓐.exists_log_eq_kronecker_one_iff hM hT hTr
  refine ⟨G, h0, ha, he, fun P hPG A b μ hb hμ hA v ↦ ?_⟩
  rw [(hP P).1 hPG]
  exact inv_add_mul_inv_mul_dotProduct_le_dotProduct_penaltySchur_blockAverageMatrix hb hμ hA v

end Member

/-! ### Witness -/

/-- **Witness**: the double-contour average (0.4) of CMP 109 at `d = 1`, `L = 2`, `M = 1`, for
`SU(2)` with the one Lie coordinate `diag (1, -1)` (real-linearly independent and traceless):
the linear part of its logarithm in this coordinate is `Q ⊗ₖ 1`. -/
example : ∃ G : ↥(tracelessFields (Fin 2) (LatticeLink (Fin 1 → ZMod (2 * 1)) (Fin 1))) →
      LatticeLink (Fin 1 → ZMod 1) (Fin 1) → Matrix (Fin 2) (Fin 2) ℂ,
    G 0 = 0 ∧ ∀ P : Matrix (LatticeLink (Fin 1 → ZMod 1) (Fin 1) × Unit)
      (LatticeLink (Fin 1 → ZMod (2 * 1)) (Fin 1) × Unit) ℝ,
      (∀ (x : LatticeLink (Fin 1 → ZMod (2 * 1)) (Fin 1) × Unit → ℝ)
        (h : ↥(tracelessFields (Fin 2) (LatticeLink (Fin 1 → ZMod (2 * 1)) (Fin 1)))),
        (h : LatticeLink (Fin 1 → ZMod (2 * 1)) (Fin 1) → Matrix (Fin 2) (Fin 2) ℂ) =
          (fun l ↦ ∑ a, x (l, a) • (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℂ)) →
        HasDerivAt (fun t : ℝ ↦ G (t • h)) (fun c ↦
          ∑ a, (P *ᵥ x) (c, a) • (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℂ)) 0) ↔
        P = Abelian.blockAverageMatrix (Fin 1) 2 1 ⊗ₖ (1 : Matrix Unit Unit ℝ) := by
  have hT : LinearIndependent ℝ fun _ : Unit ↦
      (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine Fintype.linearIndependent_iffₛ.2 fun f g hfg a ↦ ?_
    have h00 := congrFun (congrFun hfg 0) 0
    cases a
    simpa using h00
  obtain ⟨G, h0, -, -, hP⟩ :=
    (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := Fin 1) (n := Fin 2)
      (L := 2)).exists_log_eq_kronecker_one_iff (M := 1) le_rfl hT
      (fun _ ↦ by simp [Matrix.trace_diagonal, Fin.sum_univ_two])
  exact ⟨G, h0, hP⟩

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.IsBlockAverage.exists_log_eq_kronecker_one_iff' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsBlockAverage.exists_log_eq_kronecker_one_iff

/-- info:
'LatticeGauge.IsBlockAverage.exists_log_inv_add_mul_inv_mul_le_penaltySchur'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsBlockAverage.exists_log_inv_add_mul_inv_mul_le_penaltySchur

/-- info:
'LatticeGauge.sum_smul_mem_tracelessFields' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_smul_mem_tracelessFields

/-- info:
'LatticeGauge.hasDerivAt_sum_smul_kronecker_of_hasDerivAt_linearAverageC' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.hasDerivAt_sum_smul_kronecker_of_hasDerivAt_linearAverageC

/-- info:
'LatticeGauge.eq_kronecker_one_iff_hasDerivAt_sum_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eq_kronecker_one_iff_hasDerivAt_sum_smul

/-- info:
'LatticeGauge.IsBlockAverage.exists_log_hasDerivAt_sum_smul_kronecker' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsBlockAverage.exists_log_hasDerivAt_sum_smul_kronecker
