/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CrossingProjectors
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.InsertionKernel
public import Mathlib.Analysis.Matrix.Spectrum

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

  `-S^×_Π(J) = ∑ᵢ ωᵢ uᵢ Θ(ζᵢ) ζᵢ`,

and its form in the mode space `I ⊕ₗ I → ℂ` consumed by `ExteriorAlgebra.insKernel`: the standard
basis, the antilinear exchange `modeSwap` of the two blocks (`f (b (inr i)) = b (inl i)`), and the
embedding `modeEmb` (`inl i ↦ Θ ζᵢ`, `inr i ↦ ζᵢ`) into the field generators.

## Main definitions

* `ExteriorAlgebra.bilin Y a b = ∑_{αβ} Y_{αβ} a_α b_β`, `ExteriorAlgebra.crossingAction`:
  `-S^×_Π(J) = ∑_j U_j ψ̄(x_j) w(x_j, x'_j) ψ(x'_j) + conj U_j ψ̄(x'_j) w(x'_j, x_j) ψ(x_j)` with
  `w(x, x') = (w/2)(ρ - γ)` and `w(x', x) = (w/2)(ρ + γ)` ([LP1, eq:reg-crossing-projectors]).
* `ExteriorAlgebra.upMode`, `ExteriorAlgebra.loMode`, `ExteriorAlgebra.modeWeight`,
  `ExteriorAlgebra.modeCharge`: the modes, their reflections, weights and charges.
* `ExteriorAlgebra.modeSwap`, `ExteriorAlgebra.modeEmb`: the antilinear exchange of the mode
  space and its embedding into the field generators.

## Main results

* `ExteriorAlgebra.crossingAction_eq_sum` ([LP1, eq:reg-crossing-positive]).
* `ExteriorAlgebra.exists_unitary_mul_eq_mul_diagonal_sign`,
  `eq_mul_diagonal_mul_conjTranspose`: every Hermitian involution `γ` has such spectral data.
* `ExteriorAlgebra.reflection_upMode`, `reflection_loMode`: the Grassmann reflection of
  [LP1, eq:reg-grassmann-reflection] maps each mode to its reflected mode and back.
* `ExteriorAlgebra.map_modeEmb_crossingSum`, `modeSwap_basisFun_inr`, `modeEmb_modeSwap`: the
  crossing sum of the mode space embeds as the expansion, and `modeSwap` is `Θ_Π` there.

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

/-! ### The reflection of the modes -/

section Reflection

variable {J : Type*} {V γ : Matrix s s ℂ} {ε : s → ℤˣ}
  (Θ : N →ₛₗ[starRingEnd ℂ] N)

/-- `γ e_k = ε_k e_k` in components. -/
theorem sum_mul_eq_of_mul_eq (hγV : γ * V = V * diagonal (fun k ↦ ((ε k : ℤ) : ℂ))) (β k : s) :
    ∑ α, V α k * γ β α = ((ε k : ℤ) : ℂ) * V β k := by
  have h := congrFun (congrFun hγV β) k
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at h
  rw [mul_comm _ (V β k), ← h]
  exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _

/-- `e_k⋆ γ = ε_k e_k⋆` in components, for Hermitian `γ`. -/
theorem sum_star_mul_eq_of_mul_eq (hγ : γᴴ = γ)
    (hγV : γ * V = V * diagonal (fun k ↦ ((ε k : ℤ) : ℂ))) (β k : s) :
    ∑ α, star (V α k) * γ α β = ((ε k : ℤ) : ℂ) * star (V β k) := by
  have h := congrArg star (sum_mul_eq_of_mul_eq hγV β k)
  rw [star_sum, star_mul, star_intCast] at h
  rw [mul_comm _ (star (V β k)), ← h]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hc : star (γ β α) = γ α β := by
    have := congrFun (congrFun hγ α) β
    rwa [conjTranspose_apply] at this
  rw [star_mul, hc, mul_comm]

/-- The components of `-ε_k ψ̄(x) e_k` from `-ψ̄(x) γ e_k`. -/
theorem sum_smul_neg_sum_eq (hγV : γ * V = V * diagonal (fun k ↦ ((ε k : ℤ) : ℂ)))
    (x : s → N) (k : s) :
    ∑ α, V α k • -∑ β, γ β α • x β = (-((ε k : ℤ) : ℂ)) • ∑ β, V β k • x β := by
  calc ∑ α, V α k • -∑ β, γ β α • x β = -∑ β, (∑ α, V α k * γ β α) • x β := by
        simp only [smul_neg, Finset.sum_neg_distrib, Finset.smul_sum, smul_smul,
          Finset.sum_smul]
        rw [Finset.sum_comm]
    _ = -∑ β, (((ε k : ℤ) : ℂ) * V β k) • x β := by simp only [sum_mul_eq_of_mul_eq hγV]
    _ = _ := by simp only [Finset.smul_sum, smul_smul, neg_smul, Finset.sum_neg_distrib, neg_mul]

/-- The components of `-ε_k e_k⋆ ψ(x)` from `-e_k⋆ γ ψ(x)`. -/
theorem sum_star_smul_neg_sum_eq (hγ : γᴴ = γ)
    (hγV : γ * V = V * diagonal (fun k ↦ ((ε k : ℤ) : ℂ))) (x : s → N) (k : s) :
    ∑ α, star (V α k) • -∑ β, γ α β • x β = (-((ε k : ℤ) : ℂ)) • ∑ β, star (V β k) • x β := by
  calc ∑ α, star (V α k) • -∑ β, γ α β • x β = -∑ β, (∑ α, star (V α k) * γ α β) • x β := by
        simp only [smul_neg, Finset.sum_neg_distrib, Finset.smul_sum, smul_smul,
          Finset.sum_smul]
        rw [Finset.sum_comm]
    _ = -∑ β, (((ε k : ℤ) : ℂ) * star (V β k)) • x β := by
        simp only [sum_star_mul_eq_of_mul_eq hγ hγV]
    _ = _ := by simp only [Finset.smul_sum, smul_smul, neg_smul, Finset.sum_neg_distrib, neg_mul]

/-- **The reflection of the modes** ([LP1, eq:reg-grassmann-reflection]): if
`Θ ψ(x') = -ψ̄(x) γ` and `Θ ψ̄(x') = -γ ψ(x)` on the upper ends, then `Θ ζᵢ` is the reflected
mode. -/
theorem reflection_upMode (hγ : γᴴ = γ) (hγV : γ * V = V * diagonal (fun k ↦ ((ε k : ℤ) : ℂ)))
    {ψl ψbl ψu ψbu : J → s → N} (h₁ : ∀ j α, Θ (ψu j α) = -∑ β, γ β α • ψbl j β)
    (h₂ : ∀ j α, Θ (ψbu j α) = -∑ β, γ α β • ψl j β) (i : J × Fin 2 × s) :
    Θ (upMode V ψu ψbu i) = loMode V ε ψl ψbl i := by
  obtain ⟨j, g, k⟩ := i
  simp only [upMode, loMode]
  split_ifs
  · simp only [map_sum, map_smulₛₗ, h₁, starRingEnd_apply, star_star]
    exact sum_smul_neg_sum_eq hγV _ k
  · simp only [map_sum, map_smulₛₗ, h₂, starRingEnd_apply]
    exact sum_star_smul_neg_sum_eq hγ hγV _ k

/-- **The reflection of the reflected modes**: with `Θ ψ(x) = -ψ̄(x') γ` and `Θ ψ̄(x) = -γ ψ(x')`
on the lower ends, `Θ (Θ ζᵢ) = ζᵢ`. -/
theorem reflection_loMode (hγ : γᴴ = γ) (hγV : γ * V = V * diagonal (fun k ↦ ((ε k : ℤ) : ℂ)))
    {ψl ψbl ψu ψbu : J → s → N} (h₃ : ∀ j α, Θ (ψl j α) = -∑ β, γ β α • ψbu j β)
    (h₄ : ∀ j α, Θ (ψbl j α) = -∑ β, γ α β • ψu j β) (i : J × Fin 2 × s) :
    Θ (loMode V ε ψl ψbl i) = upMode V ψu ψbu i := by
  obtain ⟨j, g, k⟩ := i
  have hε := units_cast_mul_self (ε k)
  have hstar : star (-((ε k : ℤ) : ℂ)) = -((ε k : ℤ) : ℂ) := by rw [star_neg, star_intCast]
  simp only [upMode, loMode]
  split_ifs
  · simp only [map_smulₛₗ, map_sum, h₄, starRingEnd_apply, hstar]
    rw [sum_star_smul_neg_sum_eq hγ hγV _ k, smul_smul, neg_mul_neg, hε, one_smul]
  · simp only [map_smulₛₗ, map_sum, h₃, starRingEnd_apply, star_star, hstar]
    rw [sum_smul_neg_sum_eq hγV _ k, smul_smul, neg_mul_neg, hε, one_smul]

end Reflection

/-! ### The mode space -/

section ModeSpace

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- **The antilinear exchange of the two blocks** of the mode space `I ⊕ₗ I → ℂ`, the Grassmann
reflection in the mode basis. -/
noncomputable def modeSwap : (I ⊕ₗ I → ℂ) →ₛₗ[starRingEnd ℂ] (I ⊕ₗ I → ℂ) where
  toFun v m := star (v (toLex (Sum.swap (ofLex m))))
  map_add' _ _ := by ext; simp only [Pi.add_apply, star_add]
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, smul_eq_mul, star_mul', starRingEnd_apply]

omit [Fintype I] [LinearOrder I] in
theorem modeSwap_apply (v : I ⊕ₗ I → ℂ) (m : I ⊕ₗ I) :
    modeSwap v m = star (v (toLex (Sum.swap (ofLex m)))) :=
  rfl

omit [Fintype I] [LinearOrder I] in
theorem modeSwap_modeSwap (v : I ⊕ₗ I → ℂ) : modeSwap (modeSwap v) = v := by
  ext m
  simp [modeSwap_apply]

/-- `modeSwap` exchanges the two blocks of the standard basis. -/
theorem modeSwap_basisFun_inr (i : I) :
    modeSwap (Pi.basisFun ℂ (I ⊕ₗ I) (toLex (Sum.inr i))) =
      Pi.basisFun ℂ (I ⊕ₗ I) (toLex (Sum.inl i)) := by
  ext m
  obtain ⟨m, rfl⟩ := toLex.surjective m
  rcases m with m | m <;> simp [modeSwap_apply, Pi.single_apply, eq_comm]

/-- **The embedding of the mode space** into the field generators: `inl i ↦ Θ ζᵢ`,
`inr i ↦ ζᵢ`. -/
noncomputable def modeEmb (lo up : I → N) : (I ⊕ₗ I → ℂ) →ₗ[ℂ] N :=
  Fintype.linearCombination ℂ fun m : I ⊕ₗ I ↦ Sum.elim lo up (ofLex m)

theorem modeEmb_basisFun (lo up : I → N) (m : I ⊕ₗ I) :
    modeEmb lo up (Pi.basisFun ℂ (I ⊕ₗ I) m) = Sum.elim lo up (ofLex m) := by
  classical
  rw [modeEmb, Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul]

/-- **The crossing sum of the mode space is the crossing expansion**:
`map modeEmb (∑ᵢ cᵢ Θ(ζᵢ) ζᵢ) = ∑ᵢ cᵢ ι(Θ ζᵢ) ι(ζᵢ)`. -/
theorem map_modeEmb_crossingSum (lo up : I → N) (c : I → ℂ) :
    map (modeEmb lo up) (crossingSum (Pi.basisFun ℂ (I ⊕ₗ I)) c) =
      ∑ i, c i • (ι ℂ (lo i) * ι ℂ (up i)) := by
  simp only [crossingSum, quadratic, map_sum, map_smul, map_mul, map_apply_ι, modeEmb_basisFun,
    ofLex_toLex, Sum.elim_inl, Sum.elim_inr]

omit [LinearOrder I] in
/-- **`modeSwap` is the Grassmann reflection** in the mode space: if `Θ` exchanges the modes and
their reflections, then `modeEmb ∘ modeSwap = Θ ∘ modeEmb`. -/
theorem modeEmb_modeSwap (Θ : N →ₛₗ[starRingEnd ℂ] N) {lo up : I → N}
    (hlo : ∀ i, Θ (lo i) = up i) (hup : ∀ i, Θ (up i) = lo i) (v : I ⊕ₗ I → ℂ) :
    modeEmb lo up (modeSwap v) = Θ (modeEmb lo up v) := by
  simp only [modeEmb, Fintype.linearCombination_apply, map_sum, map_smulₛₗ, modeSwap_apply,
    starRingEnd_apply]
  set e : I ⊕ₗ I ≃ I ⊕ₗ I := toLex.symm.trans ((Equiv.sumComm I I).trans toLex)
  refine Fintype.sum_equiv e _ _ fun m ↦ ?_
  obtain ⟨m, rfl⟩ := toLex.surjective m
  rcases m with m | m <;> simp [e, hlo, hup]

end ModeSpace

/-! ### Spectral data of a Hermitian involution -/

section Spectral

/-- **Spectral data of a Hermitian involution**: `J = Jᴴ` with `J² = 1` has a unitary `V` and signs
`ε` with `J V = V diag(ε)` (the eigenbases `e^±` of [LP1, eq:reg-crossing-modes]). -/
theorem exists_unitary_mul_eq_mul_diagonal_sign {J : Matrix s s ℂ} (hJ : J.IsHermitian)
    (hJJ : J * J = 1) : ∃ (V : Matrix s s ℂ) (ε : s → ℤˣ), V * Vᴴ = 1 ∧
      J * V = V * diagonal (fun k ↦ ((ε k : ℤ) : ℂ)) := by
  classical
  set V : Matrix s s ℂ := (hJ.eigenvectorUnitary : Matrix s s ℂ)
  have hsq : ∀ k, hJ.eigenvalues k = 1 ∨ hJ.eigenvalues k = -1 := by
    intro k
    set e : s → ℂ := ⇑(hJ.eigenvectorBasis k)
    have he := hJ.mulVec_eigenvectorBasis k
    have h2 : J *ᵥ (J *ᵥ e) = e := by rw [mulVec_mulVec, hJJ, one_mulVec]
    rw [he, mulVec_smul, he, smul_smul] at h2
    have hne : e ≠ 0 := by
      intro h0
      have := (hJ.eigenvectorBasis.orthonormal).ne_zero k
      apply this
      ext i
      exact congrFun h0 i
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have h3 := congrFun h2 i
    simp only [Pi.smul_apply] at h3
    have h4 : ((hJ.eigenvalues k : ℂ) * (hJ.eigenvalues k : ℂ) - 1) * e i = 0 := by
      rw [sub_mul, one_mul]
      exact sub_eq_zero.2 (by simpa [RCLike.ofReal] using h3)
    have h5 := (mul_eq_zero.1 h4).resolve_right hi
    have h6 : hJ.eigenvalues k * hJ.eigenvalues k = 1 := by
      have := congrArg Complex.re (sub_eq_zero.1 h5)
      simpa using this
    have : (hJ.eigenvalues k - 1) * (hJ.eigenvalues k + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  refine ⟨V, fun k ↦ if hJ.eigenvalues k = 1 then 1 else -1, ?_, ?_⟩
  · have := Unitary.coe_mul_star_self hJ.eigenvectorUnitary
    rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose] at this
  · ext i k
    have he := congrFun (hJ.mulVec_eigenvectorBasis k) i
    simp only [Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)] at he
    have hcol : (fun j ↦ V j k) = ⇑(hJ.eigenvectorBasis k) :=
      funext fun j ↦ hJ.eigenvectorUnitary_apply j k
    have h1 : (J * V) i k = (J *ᵥ ⇑(hJ.eigenvectorBasis k)) i := by
      rw [← hcol]
      rfl
    rw [h1, he, Matrix.mul_diagonal, show V i k = _ from hJ.eigenvectorUnitary_apply i k,
      smul_eq_mul, mul_comm]
    rcases hsq k with h | h
    · simp [h]
    · simp [h, show (-1 : ℝ) ≠ 1 by norm_num]

/-- With `J V = V diag(ε)` and `V Vᴴ = 1`, `J = V diag(ε) Vᴴ`. -/
theorem eq_mul_diagonal_mul_conjTranspose {J V : Matrix s s ℂ} {ε : s → ℤˣ} (hV : V * Vᴴ = 1)
    (hJV : J * V = V * diagonal (fun k ↦ ((ε k : ℤ) : ℂ))) :
    J = V * diagonal (fun k ↦ ((ε k : ℤ) : ℂ)) * Vᴴ := by
  rw [← hJV, Matrix.mul_assoc, hV, Matrix.mul_one]

end Spectral

end ExteriorAlgebra
