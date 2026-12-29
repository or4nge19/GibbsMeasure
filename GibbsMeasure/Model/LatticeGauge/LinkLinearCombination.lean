/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The linear combination of a family of colours on a finite set of links

For a finite set `s` of links of a lattice and a family `b : κ → selfAdjoint A` of colours,
`linkLinearCombination b s` is the continuous linear map from `EuclideanSpace ℝ (s × κ)` to the
fields, `u ↦ (l ↦ ∑ i, u (l, i) • b i)` on the links of `s` and `0` on the others:

* `linkLinearCombination_apply`: the formula;
* `linkLinearCombination_toLp_single`: a vector of the standard basis goes to the field
  `δ_l b_c`;
* `sum_trace_sq_linkLinearCombination`: for `b` orthonormal for a functional `τ`,
  `∑_l τ ((φ u l)²) = ‖u‖²`;
* `linkLinearCombination_apply_of_notMem`: `φ u l = 0` on a link not in `s`.

At `s` the links with an end point in a set of sites `S` (`LatticeLink.Meets`), the three
properties `linkLinearCombination_apply`, `sum_trace_sq_linkLinearCombination` and
`linkLinearCombination_apply_of_notMem` are the three clauses of
`exists_dirichlet_trace_coordinates`.
-/

@[expose] public section

namespace LatticeGauge

variable {X ι A κ : Type*} [CStarAlgebra A] [DecidableEq X] [DecidableEq ι] [Fintype κ]

/-- **The linear combination of a family of colours on the links of `s`**:
`u ↦ (l ↦ ∑ i, u (l, i) • b i)` on the links of `s`, `0` on the others. Data only: no trace
enters. For `b` orthonormal for a functional `τ` it is isometric for `∑_l τ (·²)`
(`sum_trace_sq_linkLinearCombination`). At `s` the links with an end point in `S`
(`LatticeLink.Meets`) it satisfies the three clauses of `exists_dirichlet_trace_coordinates`. -/
noncomputable def linkLinearCombination (b : κ → selfAdjoint A) (s : Finset (LatticeLink X ι)) :
    EuclideanSpace ℝ (s × κ) →L[ℝ] (LatticeLink X ι → selfAdjoint A) :=
  let Φ : EuclideanSpace ℝ (s × κ) →ₗ[ℝ] (LatticeLink X ι → selfAdjoint A) :=
    LinearMap.pi fun l ↦ if h : l ∈ s then
      ∑ i, (EuclideanSpace.proj (⟨l, h⟩, i)).toLinearMap.smulRight (b i) else 0
  Φ.toContinuousLinearMap

/-- **The formula of the linear combination.** -/
theorem linkLinearCombination_apply (b : κ → selfAdjoint A) (s : Finset (LatticeLink X ι))
    (u : EuclideanSpace ℝ (s × κ)) (l : LatticeLink X ι) :
    linkLinearCombination b s u l =
      if h : l ∈ s then ∑ i, u (⟨l, h⟩, i) • b i else 0 := by
  simp only [linkLinearCombination, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply]
  split_ifs <;> simp

/-- **A vector of the standard basis goes to the field `δ_l b_c`.** -/
theorem linkLinearCombination_toLp_single [DecidableEq κ] (b : κ → selfAdjoint A)
    (s : Finset (LatticeLink X ι)) (l₀ : LatticeLink X ι) (h₀ : l₀ ∈ s) (c₀ : κ) :
    linkLinearCombination b s (WithLp.toLp 2 (Pi.single ((⟨l₀, h₀⟩ : s), c₀) (1 : ℝ))) =
      Pi.single l₀ (b c₀) := by
  funext l
  rw [linkLinearCombination_apply]
  by_cases hl : l = l₀
  · subst hl
    rw [dite_eq_left h₀, Pi.single_eq_same,
      Finset.sum_eq_single c₀ (fun i _ hi ↦ by
        rw [PiLp.toLp_apply, Pi.single_eq_of_ne (fun h ↦ hi (congrArg Prod.snd h)), zero_smul])
        (fun h ↦ absurd (Finset.mem_univ c₀) h),
      PiLp.toLp_apply, Pi.single_eq_same, one_smul]
  · rw [Pi.single_eq_of_ne hl]
    split_ifs with h
    · exact Finset.sum_eq_zero fun i _ ↦ by
        rw [PiLp.toLp_apply, Pi.single_eq_of_ne (fun h' ↦ hl
          (congrArg (fun q : s × κ ↦ (q.1 : LatticeLink X ι)) h')), zero_smul]
    · rfl

/-- **The linear combination is isometric** for colours orthonormal for `τ`:
`∑_l τ ((φ u l)²) = ‖u‖²`. -/
theorem sum_trace_sq_linkLinearCombination [Fintype X] [Fintype ι] [DecidableEq κ]
    (τ : A →L[ℝ] ℝ) {b : κ → selfAdjoint A}
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    (s : Finset (LatticeLink X ι)) (u : EuclideanSpace ℝ (s × κ)) :
    ∑ l, τ ((linkLinearCombination b s u l : A) ^ 2) = ‖u‖ ^ 2 := by
  have hrow (v : κ → ℝ) : τ ((∑ i, v i • (b i : A)) ^ 2) = ∑ i, v i ^ 2 := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_smul_comm,
      map_smul, smul_eq_mul, hb]
    simp
  simp_rw [linkLinearCombination_apply]
  have he (l : LatticeLink X ι) :
      τ ((↑(if h : l ∈ s then ∑ i, u (⟨l, h⟩, i) • b i else 0) : A) ^ 2) =
        if h : l ∈ s then ∑ i, u (⟨l, h⟩, i) ^ 2 else 0 := by
    split_ifs <;> simp [selfAdjoint.val_smul, hrow]
  simp_rw [he]
  rw [Finset.sum_congr_set ((s : Finset (LatticeLink X ι)) : Set (LatticeLink X ι))
    (fun l ↦ if h : l ∈ s then ∑ i, u (⟨l, h⟩, i) ^ 2 else 0)
    (fun l : s ↦ ∑ i, u (l, i) ^ 2)
    (fun _ hl ↦ dite_eq_left hl) (fun _ hl ↦ dite_eq_right hl)]
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- **The linear combination vanishes off the links of `s`.** -/
theorem linkLinearCombination_apply_of_notMem (b : κ → selfAdjoint A)
    (s : Finset (LatticeLink X ι)) (u : EuclideanSpace ℝ (s × κ)) {l : LatticeLink X ι}
    (hl : l ∉ s) : linkLinearCombination b s u l = 0 := by
  rw [linkLinearCombination_apply, dite_eq_right hl]

end LatticeGauge
