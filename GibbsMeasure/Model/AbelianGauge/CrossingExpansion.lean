/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CrossingProjectors
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.InsertionKernel

/-!
# The crossing expansion of the chamber fermion action at a mirror

Let `J` be a finite family of bonds crossing a mirror `Π` with upward normal `n`, the bond `j`
from its lower end `x_j` to its upper end `x'_j = θ_Π x_j`. With the spin matrix `γ = γ_n`
(a Hermitian involution) diagonalized as `γ V = V diag(ε)`, `V` unitary and `ε_k = ±1`, the
crossing modes of [LP1, eq:reg-crossing-modes] are, for each bond `j` and eigenvector `k`,

* group `0`: `ζ = e_k⋆ ψ(x')`, weight `ω = (w/2)(1 - ε_k ρ)`, phase `U(x, x')`;
* group `1`: `ζ = ψ̄(x') e_k`, weight `ω = (w/2)(1 + ε_k ρ)`, phase `conj U(x, x')`,

`e_k` the `k`-th column of `V`, with reflected modes `Θ ζ = -ε_k ψ̄(x) e_k` and
`Θ ζ = -ε_k e_k⋆ ψ(x)`. This file owns [LP1, prop:reg-crossing-expansion]:

  `-S^×_Π(J) = ∑ᵢ ωᵢ uᵢ Θ(ζᵢ) ζᵢ`.

## Main definitions

* `ExteriorAlgebra.bilin Y a b = ∑_{αβ} Y_{αβ} a_α b_β`, `ExteriorAlgebra.crossingAction`:
  `-S^×_Π(J) = ∑_j U_j ψ̄(x_j) w(x_j, x'_j) ψ(x'_j) + conj U_j ψ̄(x'_j) w(x'_j, x_j) ψ(x_j)` with
  `w(x, x') = (w/2)(ρ - γ)` and `w(x', x) = (w/2)(ρ + γ)` ([LP1, eq:reg-crossing-projectors]).
* `ExteriorAlgebra.upMode`, `ExteriorAlgebra.loMode`, `ExteriorAlgebra.modeWeight`,
  `ExteriorAlgebra.modeCharge`: the modes, their reflections, weights and charges.

## Main results

* `ExteriorAlgebra.crossingAction_eq_sum` ([LP1, eq:reg-crossing-positive]).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §3.1 (eq:reg-grassmann-reflection) and §3.2.
-/

@[expose] public section

open Finset Matrix

namespace ExteriorAlgebra

variable {N s : Type*} [AddCommGroup N] [Module ℂ N] [Fintype s] [DecidableEq s]

/-- The bilinear element `∑_{αβ} Y_{αβ} a_α b_β` of the exterior algebra. -/
noncomputable def bilin (Y : Matrix s s ℂ) (a b : s → N) : ExteriorAlgebra ℂ N :=
  ∑ α, ∑ β, Y α β • (ι ℂ (a α) * ι ℂ (b β))

omit [DecidableEq s] in
theorem bilin_smul (c : ℂ) (Y : Matrix s s ℂ) (a b : s → N) :
    bilin (c • Y) a b = c • bilin Y a b := by
  simp only [bilin, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

/-- **The spectral sum of products of modes**:
`∑ₖ cₖ (∑_α V_{αk} a_α)(∑_β conj V_{βk} b_β) = ∑_{αβ} (V diag(c) Vᴴ)_{αβ} a_α b_β`. -/
theorem sum_smul_ι_mul_ι_eq_bilin (V : Matrix s s ℂ) (c : s → ℂ) (a b : s → N) :
    ∑ k, c k • (ι ℂ (∑ α, V α k • a α) * ι ℂ (∑ β, star (V β k) • b β)) =
      bilin (V * diagonal c * Vᴴ) a b := by
  have hcoef : ∀ α β, (V * diagonal c * Vᴴ) α β = ∑ k, c k * (V α k * star (V β k)) := by
    intro α β
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, conjTranspose_apply]
    ring
  simp only [bilin, hcoef, Finset.sum_smul, map_sum, map_smul, Finset.sum_mul_sum,
    smul_mul_smul_comm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]

/-! ### The crossing modes -/

section Modes

variable {J : Type*} [Fintype J]

/-- The charge `𝔮 = ±1` of the mode groups: `+1` for `e⋆ ψ(x')`, `-1` for `ψ̄(x') e`. -/
def modeCharge (i : J × Fin 2 × s) : ℤ :=
  if i.2.1 = 0 then 1 else -1

/-- **The crossing modes** `ζ_{j,g,k}` ([LP1, eq:reg-crossing-modes]): `e_k⋆ ψ(x'_j)` for `g = 0`
and `ψ̄(x'_j) e_k` for `g = 1`, `e_k` the `k`-th column of `V`. -/
noncomputable def upMode (V : Matrix s s ℂ) (ψu ψbu : J → s → N) (i : J × Fin 2 × s) : N :=
  if i.2.1 = 0 then ∑ α, star (V α i.2.2) • ψu i.1 α else ∑ α, V α i.2.2 • ψbu i.1 α

/-- **The reflected modes** `Θ ζ_{j,g,k}`: `-ε_k ψ̄(x_j) e_k` for `g = 0` and `-ε_k e_k⋆ ψ(x_j)` for
`g = 1`. -/
noncomputable def loMode (V : Matrix s s ℂ) (ε : s → ℤˣ) (ψl ψbl : J → s → N)
    (i : J × Fin 2 × s) : N :=
  (-((ε i.2.2 : ℤ) : ℂ)) •
    if i.2.1 = 0 then ∑ α, V α i.2.2 • ψbl i.1 α else ∑ α, star (V α i.2.2) • ψl i.1 α

/-- **The weights of the crossing modes**: `(w_j/2)(1 - 𝔮 ε_k ρ)`, i.e. `(w/2)(1 ∓ ε_k ρ)`. -/
noncomputable def modeWeight (w : J → ℝ) (ρ : ℝ) (ε : s → ℤˣ) (i : J × Fin 2 × s) : ℝ :=
  w i.1 / 2 * (1 - (modeCharge i : ℝ) * (ε i.2.2 : ℤ) * ρ)

/-- **The crossing part of the action** `-S^×_Π(J)` ([LP1, eq:reg-crossing-projectors]):
`∑_j U_j ψ̄(x_j) (w_j/2)(ρ - γ) ψ(x'_j) + conj U_j ψ̄(x'_j) (w_j/2)(ρ + γ) ψ(x_j)`. -/
noncomputable def crossingAction (γ : Matrix s s ℂ) (w : J → ℝ) (ρ : ℝ) (U : J → ℂ)
    (ψl ψbl ψu ψbu : J → s → N) : ExteriorAlgebra ℂ N :=
  ∑ j, (U j • bilin (((w j / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 - γ)) (ψbl j) (ψu j) +
    star (U j) • bilin (((w j / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 + γ)) (ψbu j) (ψl j))

theorem units_cast_mul_self (ε : ℤˣ) : ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num

/-- The spectral form of a combination of `1` and `γ = V diag(ε) Vᴴ`. -/
theorem mul_diagonal_mul_conjTranspose_eq {V γ : Matrix s s ℂ} (hV : V * Vᴴ = 1)
    {ε : s → ℤˣ} (hγ : γ = V * diagonal (fun k ↦ ((ε k : ℤ) : ℂ)) * Vᴴ) (a b : ℂ) :
    V * diagonal (fun k ↦ a + b * ((ε k : ℤ) : ℂ)) * Vᴴ = a • 1 + b • γ := by
  have hd : diagonal (fun k ↦ a + b * ((ε k : ℤ) : ℂ)) =
      a • 1 + b • diagonal (fun k ↦ ((ε k : ℤ) : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    hV, Matrix.mul_smul, Matrix.smul_mul, ← hγ]

variable {V γ : Matrix s s ℂ} {ε : s → ℤˣ}

/-- **[LP1, prop:reg-crossing-expansion], eq:reg-crossing-positive**: for `γ = V diag(ε) Vᴴ`,
`V` unitary, the crossing part of the action is `∑ᵢ ωᵢ uᵢ Θ(ζᵢ) ζᵢ`, with the phases `U_j` on
the group `0` and `conj U_j` on the group `1`. -/
theorem crossingAction_eq_sum (hV : V * Vᴴ = 1)
    (hγ : γ = V * diagonal (fun k ↦ ((ε k : ℤ) : ℂ)) * Vᴴ) (w : J → ℝ) (ρ : ℝ) (U : J → ℂ)
    (ψl ψbl ψu ψbu : J → s → N) :
    crossingAction γ w ρ U ψl ψbl ψu ψbu =
      ∑ i : J × Fin 2 × s, (((modeWeight w ρ ε i : ℝ) : ℂ) *
        (if i.2.1 = 0 then U i.1 else star (U i.1))) •
          (ι ℂ (loMode V ε ψl ψbl i) * ι ℂ (upMode V ψu ψbu i)) := by
  rw [Fintype.sum_prod_type, crossingAction]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  set c : ℂ := U j * ((w j / 2 : ℝ) : ℂ)
  set c' : ℂ := star (U j) * ((w j / 2 : ℝ) : ℂ)
  congr 1
  · -- the group `0`: `U ψ̄(x) w(x, x') ψ(x')`
    have h := sum_smul_ι_mul_ι_eq_bilin (N := N) V
      (fun k ↦ c * ρ + (-c) * ((ε k : ℤ) : ℂ)) (ψbl j) (ψu j)
    rw [mul_diagonal_mul_conjTranspose_eq hV hγ] at h
    have hY : U j • (((w j / 2 : ℝ) : ℂ) • ((ρ : ℂ) • (1 : Matrix s s ℂ) - γ)) =
        (c * ρ) • 1 + (-c) • γ := by
      simp only [c]
      module
    rw [← bilin_smul, hY, ← h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [upMode, loMode, modeWeight, modeCharge, Fin.isValue, ↓reduceIte, map_smul,
      smul_mul_assoc, smul_smul]
    congr 1
    simp only [c]
    rcases Int.units_eq_one_or (ε k) with hk | hk <;>
      simp only [hk, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] <;> push_cast <;>
      ring
  · -- the group `1`: `conj U ψ̄(x') w(x', x) ψ(x)`, after anticommuting
    have h := sum_smul_ι_mul_ι_eq_bilin (N := N) V
      (fun k ↦ c' * ρ + c' * ((ε k : ℤ) : ℂ)) (ψbu j) (ψl j)
    rw [mul_diagonal_mul_conjTranspose_eq hV hγ] at h
    have hY : star (U j) • (((w j / 2 : ℝ) : ℂ) • ((ρ : ℂ) • (1 : Matrix s s ℂ) + γ)) =
        (c' * ρ) • 1 + c' • γ := by
      simp only [c']
      module
    rw [← bilin_smul, hY, ← h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : ((1 : Fin 2) = 0) = False := by decide
    simp only [upMode, loMode, modeWeight, modeCharge, Fin.isValue, hne, ↓reduceIte, map_smul,
      smul_mul_assoc, smul_smul]
    rw [show ι ℂ (∑ α, star (V α k) • ψl j α) * ι ℂ (∑ α, V α k • ψbu j α) =
      -(ι ℂ (∑ α, V α k • ψbu j α) * ι ℂ (∑ α, star (V α k) • ψl j α)) from
        eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _), smul_neg, ← neg_smul]
    congr 1
    simp only [c']
    rcases Int.units_eq_one_or (ε k) with hk | hk <;>
      simp only [hk, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] <;> push_cast <;>
      ring

end Modes

end ExteriorAlgebra
