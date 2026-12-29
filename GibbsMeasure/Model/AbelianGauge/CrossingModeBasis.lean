/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CoverInsertionLocal

/-!
# The crossing modes form a basis of the two-layer generators

QED3.tex 31a47c5:3466–3475 (eq:diag-two-layer-matrix): "The crossing modes and their reflected
modes form a basis of the two-layer generators. Since all their weights are positive when
`0 < ρ < 1`, there is a unique finite matrix `Υ_Y` with
`Ψ e^{-S_c^×(Λ)}|_{â_j = 0} = Ins_c[ω^{1/2} Υ_Y ω^{1/2}]`. To obtain it, expand the left side in
the basis `Θ_c ζ_J ζ_I` and multiply the resulting matrix by `ω^{-1/2}` on both sides." This file
owns the statements on the mode space; the instance at the chamber crossing placement is
`AbelianGauge.diag_two_layer_matrix` (DiagonalTwoLayerMatrix).

* `ExteriorAlgebra.eq_sum_smul_upMode_zero`, `…_upMode_one`, `…_loMode_zero`, `…_loMode_one`:
  the field generators are combinations of the crossing modes (`V` unitary).
* `ExteriorAlgebra.linearIndependent_modes`: **the crossing modes and their reflected modes are
  linearly independent** when the fields at the two ends are (they span the same space and are
  as many); `ExteriorAlgebra.map_modeEmb_injective`.
* `ExteriorAlgebra.existsUnique_mul_exp_eq_map_modeEmb_ins`: for positive weights, every element
  `x` of the algebra of the modes has a unique matrix `Υ` with
  `x e^{∑ᵢ ωᵢ Θ(ζᵢ) ζᵢ} = Ins[ω^{1/2} Υ ω^{1/2}]`.
* `ExteriorAlgebra.fockWeight_mul_mul_fockWeight_eq_smul`: a diagonal symmetry of the fields
  fixing the crossing sum and scaling `x` by `c` gives `diag(∏ u) Υ diag(∏ l) = c Υ` (the charge
  of `Υ`, :3473–3475).
* `ExteriorAlgebra.modeWeight_pos`: the weights `(w/2)(1 ∓ ε ρ)` are positive for `|ρ| < 1`.
-/
@[expose] public section

noncomputable section

open Matrix

namespace ExteriorAlgebra

section ModeBasis

variable {N s J : Type*} [AddCommGroup N] [Module ℂ N] [Fintype s] [DecidableEq s]
  {V : Matrix s s ℂ}

/-- `∑_β (∑_k V_{αk} conj V_{βk}) φ_β = φ_α` for `V Vᴴ = 1`. -/
theorem sum_mul_star_smul (hV : V * Vᴴ = 1) (φ : s → N) (α : s) :
    ∑ β, (∑ k, V α k * star (V β k)) • φ β = φ α := by
  have h : ∀ β, ∑ k, V α k * star (V β k) = (1 : Matrix s s ℂ) α β := fun β ↦ by
    rw [← hV, Matrix.mul_apply]
    rfl
  simp only [h, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- `∑_β (∑_k conj V_{αk} V_{βk}) φ_β = φ_α` for `V Vᴴ = 1`. -/
theorem sum_star_mul_smul (hV : V * Vᴴ = 1) (φ : s → N) (α : s) :
    ∑ β, (∑ k, star (V α k) * V β k) • φ β = φ α := by
  have h : ∀ β, ∑ k, star (V α k) * V β k = (1 : Matrix s s ℂ) β α := fun β ↦ by
    rw [← hV, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  simp only [h, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The upper `ψ(x'_j)_α` is `∑_k V_{αk} ζ_{j,0,k}`. -/
theorem eq_sum_smul_upMode_zero (hV : V * Vᴴ = 1) (ψu ψbu : J → s → N) (j : J) (α : s) :
    ψu j α = ∑ k, V α k • upMode V ψu ψbu (j, 0, k) := by
  simp only [upMode, ite_true, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  exact (sum_mul_star_smul hV _ α).symm

/-- The upper `ψ̄(x'_j)_α` is `∑_k conj V_{αk} ζ_{j,1,k}`. -/
theorem eq_sum_smul_upMode_one (hV : V * Vᴴ = 1) (ψu ψbu : J → s → N) (j : J) (α : s) :
    ψbu j α = ∑ k, star (V α k) • upMode V ψu ψbu (j, 1, k) := by
  simp only [upMode, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  exact (sum_star_mul_smul hV _ α).symm

/-- The lower `ψ̄(x_j)_α` is `∑_k (-ε_k) conj V_{αk} Θζ_{j,0,k}`. -/
theorem eq_sum_smul_loMode_zero (hV : V * Vᴴ = 1) (ε : s → ℤˣ) (ψl ψbl : J → s → N) (j : J)
    (α : s) :
    ψbl j α = ∑ k, (-((ε k : ℤ) : ℂ) * star (V α k)) • loMode V ε ψl ψbl (j, 0, k) := by
  simp only [loMode, ite_true, Finset.smul_sum, smul_smul]
  have h : ∀ k β, -((ε k : ℤ) : ℂ) * star (V α k) * (-((ε k : ℤ) : ℂ) * V β k) =
      star (V α k) * V β k := fun k β ↦ by
    linear_combination (star (V α k) * V β k) * units_cast_mul_self (ε k)
  simp only [h]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  exact (sum_star_mul_smul hV _ α).symm

/-- The lower `ψ(x_j)_α` is `∑_k (-ε_k) V_{αk} Θζ_{j,1,k}`. -/
theorem eq_sum_smul_loMode_one (hV : V * Vᴴ = 1) (ε : s → ℤˣ) (ψl ψbl : J → s → N) (j : J)
    (α : s) :
    ψl j α = ∑ k, (-((ε k : ℤ) : ℂ) * V α k) • loMode V ε ψl ψbl (j, 1, k) := by
  simp only [loMode, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, Finset.smul_sum,
    smul_smul]
  have h : ∀ k β, -((ε k : ℤ) : ℂ) * V α k * (-((ε k : ℤ) : ℂ) * star (V β k)) =
      V α k * star (V β k) := fun k β ↦ by
    linear_combination (V α k * star (V β k)) * units_cast_mul_self (ε k)
  simp only [h]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  exact (sum_mul_star_smul hV _ α).symm

/-- **The crossing modes and their reflected modes form a basis of the two-layer generators**
(QED3.tex 31a47c5:3466–3467): if the `4 |J| |s|` fields `ψ(x_j)`, `ψ̄(x_j)`, `ψ(x'_j)`, `ψ̄(x'_j)`
are linearly independent and `V` is unitary, the `4 |J| |s|` modes `Θζᵢ`, `ζᵢ` are linearly
independent; they span the same space (`eq_sum_smul_upMode_zero`, …). -/
theorem linearIndependent_modes [Finite J] (hV : V * Vᴴ = 1) (ε : s → ℤˣ)
    {ψl ψbl ψu ψbu : J → s → N}
    (hψ : LinearIndependent ℂ (Sum.elim (Sum.elim (fun p : J × s ↦ ψl p.1 p.2)
      (fun p : J × s ↦ ψbl p.1 p.2)) (Sum.elim (fun p : J × s ↦ ψu p.1 p.2)
        (fun p : J × s ↦ ψbu p.1 p.2)))) :
    LinearIndependent ℂ fun m : (J × Fin 2 × s) ⊕ₗ (J × Fin 2 × s) ↦
      Sum.elim (loMode V ε ψl ψbl) (upMode V ψu ψbu) (ofLex m) := by
  have := Fintype.ofFinite J
  set F := Sum.elim (Sum.elim (fun p : J × s ↦ ψl p.1 p.2) (fun p : J × s ↦ ψbl p.1 p.2))
    (Sum.elim (fun p : J × s ↦ ψu p.1 p.2) (fun p : J × s ↦ ψbu p.1 p.2)) with hF
  have hmem : ∀ j α, ψl j α ∈ Submodule.span ℂ (Set.range F) ∧
      ψbl j α ∈ Submodule.span ℂ (Set.range F) ∧ ψu j α ∈ Submodule.span ℂ (Set.range F) ∧
      ψbu j α ∈ Submodule.span ℂ (Set.range F) := fun j α ↦
    ⟨Submodule.subset_span ⟨Sum.inl (Sum.inl (j, α)), rfl⟩,
      Submodule.subset_span ⟨Sum.inl (Sum.inr (j, α)), rfl⟩,
      Submodule.subset_span ⟨Sum.inr (Sum.inl (j, α)), rfl⟩,
      Submodule.subset_span ⟨Sum.inr (Sum.inr (j, α)), rfl⟩⟩
  have hspan : Submodule.span ℂ (Set.range fun m : (J × Fin 2 × s) ⊕ₗ (J × Fin 2 × s) ↦
      Sum.elim (loMode V ε ψl ψbl) (upMode V ψu ψbu) (ofLex m)) =
      Submodule.span ℂ (Set.range F) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨m, rfl⟩
      obtain ⟨m, rfl⟩ := toLex.surjective m
      rcases m with ⟨j, g, k⟩ | ⟨j, g, k⟩
      · simp only [ofLex_toLex, Sum.elim_inl, loMode]
        refine Submodule.smul_mem _ _ ?_
        split_ifs
        · exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (hmem j β).2.1
        · exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (hmem j β).1
      · simp only [ofLex_toLex, Sum.elim_inr, upMode]
        split_ifs
        · exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (hmem j β).2.2.1
        · exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (hmem j β).2.2.2
    · have hlo : ∀ (j : J) (g : Fin 2) (k : s), loMode V ε ψl ψbl (j, g, k) ∈
          Submodule.span ℂ (Set.range fun m : (J × Fin 2 × s) ⊕ₗ (J × Fin 2 × s) ↦
            Sum.elim (loMode V ε ψl ψbl) (upMode V ψu ψbu) (ofLex m)) := fun j g k ↦
        Submodule.subset_span ⟨toLex (Sum.inl (j, g, k)), rfl⟩
      have hup : ∀ (j : J) (g : Fin 2) (k : s), upMode V ψu ψbu (j, g, k) ∈
          Submodule.span ℂ (Set.range fun m : (J × Fin 2 × s) ⊕ₗ (J × Fin 2 × s) ↦
            Sum.elim (loMode V ε ψl ψbl) (upMode V ψu ψbu) (ofLex m)) := fun j g k ↦
        Submodule.subset_span ⟨toLex (Sum.inr (j, g, k)), rfl⟩
      rintro _ ⟨p, rfl⟩
      rcases p with (⟨j, α⟩ | ⟨j, α⟩) | (⟨j, α⟩ | ⟨j, α⟩)
      · rw [hF, Sum.elim_inl, Sum.elim_inl, eq_sum_smul_loMode_one hV ε ψl ψbl j α]
        exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hlo j 1 k)
      · rw [hF, Sum.elim_inl, Sum.elim_inr, eq_sum_smul_loMode_zero hV ε ψl ψbl j α]
        exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hlo j 0 k)
      · rw [hF, Sum.elim_inr, Sum.elim_inl, eq_sum_smul_upMode_zero hV ψu ψbu j α]
        exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hup j 0 k)
      · rw [hF, Sum.elim_inr, Sum.elim_inr, eq_sum_smul_upMode_one hV ψu ψbu j α]
        exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hup j 1 k)
  refine linearIndependent_iff_card_eq_finrank_span.2 ?_
  rw [Set.finrank, hspan, finrank_span_eq_card hψ]
  simp only [Fintype.card_lex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

variable {I : Type*} [Fintype I] [LinearOrder I]

omit [LinearOrder I] in
/-- **The mode embedding is injective on the exterior algebra** for linearly independent modes
(`ExteriorAlgebra.map_injective_field`). -/
theorem map_modeEmb_injective {lo up : I → N}
    (h : LinearIndependent ℂ fun m : I ⊕ₗ I ↦ Sum.elim lo up (ofLex m)) :
    Function.Injective (map (modeEmb lo up)) :=
  map_injective_field (LinearMap.ker_eq_bot.2
    (linearIndependent_iff_injective_fintypeLinearCombination.1 h))

/-- The crossing exponential of the field generators is the image of the crossing exponential of
the mode space: `e^{∑ᵢ cᵢ Θ(ζᵢ) ζᵢ} = modeEmb (e^{crossingSum c})`. -/
theorem map_modeEmb_exp_crossingSum [Module ℚ (ExteriorAlgebra ℂ N)] (lo up : I → N)
    (c : I → ℂ) :
    map (modeEmb lo up) (IsNilpotent.exp (crossingSum (Pi.basisFun ℂ (I ⊕ₗ I)) c)) =
      IsNilpotent.exp (∑ i, c i • (ι ℂ (lo i) * ι ℂ (up i))) := by
  have hnil : IsNilpotent (crossingSum (Pi.basisFun ℂ (I ⊕ₗ I)) c) :=
    isNilpotent_sum_smul_ι_mul_ι _ _ _ _
  rw [IsNilpotent.map_exp hnil, map_modeEmb_crossingSum]

/-- `ω^{1/2} ω^{-1/2} = 1` on the Fock space for positive weights. -/
theorem fockWeight_sqrt_mul_inv {ω : I → ℝ} (hω : ∀ i, 0 < ω i) :
    fockWeight (fun i ↦ (√(ω i) : ℂ)) * fockWeight (fun i ↦ ((√(ω i))⁻¹ : ℂ)) = 1 := by
  rw [fockWeight_mul]
  have h : ((fun i ↦ (√(ω i) : ℂ)) * fun i ↦ ((√(ω i))⁻¹ : ℂ)) = fun _ ↦ 1 := funext fun i ↦ by
    simp only [Pi.mul_apply]
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hω i)).ne')
  rw [h, fockWeight_one]

/-- `ω^{-1/2} ω^{1/2} = 1` on the Fock space for positive weights. -/
theorem fockWeight_inv_mul_sqrt {ω : I → ℝ} (hω : ∀ i, 0 < ω i) :
    fockWeight (fun i ↦ ((√(ω i))⁻¹ : ℂ)) * fockWeight (fun i ↦ (√(ω i) : ℂ)) = 1 := by
  rw [fockWeight_mul, mul_comm, ← fockWeight_mul, fockWeight_sqrt_mul_inv hω]

/-- **The inserted matrix of an element of the mode algebra** (eq:diag-two-layer-matrix, QED3.tex
31a47c5:3466–3475, at the level of the modes): for positive weights `ω` and injective
`map modeEmb`, every `x` in its range has a unique matrix `Υ` with
`x e^{∑ᵢ ωᵢ Θ(ζᵢ) ζᵢ} = Ins[ω^{1/2} Υ ω^{1/2}]` (`exists_ins_eq`, `ins_injective`; "expand the left
side in the basis `Θ_c ζ_J ζ_I` and multiply the resulting matrix by `ω^{-1/2}` on both sides"). -/
theorem existsUnique_mul_exp_eq_map_modeEmb_ins [Module ℚ (ExteriorAlgebra ℂ N)]
    {lo up : I → N}
    (hinj : Function.Injective (map (modeEmb lo up))) {ω : I → ℝ} (hω : ∀ i, 0 < ω i)
    {x : ExteriorAlgebra ℂ N} (hx : x ∈ (map (modeEmb lo up)).range) :
    ∃! Υ : Matrix (Finset I) (Finset I) ℂ,
      x * IsNilpotent.exp (∑ i, (ω i : ℂ) • (ι ℂ (lo i) * ι ℂ (up i))) =
        map (modeEmb lo up) (ins (Pi.basisFun ℂ (I ⊕ₗ I)) modeSwap
          (fockWeight (fun i ↦ (√(ω i) : ℂ)) * Υ * fockWeight (fun i ↦ (√(ω i) : ℂ)))) := by
  obtain ⟨z, rfl⟩ := (AlgHom.mem_range _).1 hx
  obtain ⟨T, hT⟩ := exists_ins_eq (b := Pi.basisFun ℂ (I ⊕ₗ I)) modeSwap_basisFun_inr
    (z * IsNilpotent.exp (crossingSum (Pi.basisFun ℂ (I ⊕ₗ I)) fun i ↦ (ω i : ℂ)))
  have hE := map_modeEmb_exp_crossingSum lo up fun i ↦ (ω i : ℂ)
  have hW : fockWeight (fun i ↦ (√(ω i) : ℂ)) * (fockWeight (fun i ↦ ((√(ω i))⁻¹ : ℂ)) * T *
      fockWeight (fun i ↦ ((√(ω i))⁻¹ : ℂ))) * fockWeight (fun i ↦ (√(ω i) : ℂ)) = T := by
    simp only [Matrix.mul_assoc]
    rw [fockWeight_inv_mul_sqrt hω, Matrix.mul_one, ← Matrix.mul_assoc,
      fockWeight_sqrt_mul_inv hω, Matrix.one_mul]
  refine ⟨fockWeight (fun i ↦ ((√(ω i))⁻¹ : ℂ)) * T * fockWeight (fun i ↦ ((√(ω i))⁻¹ : ℂ)),
    ?_, fun Υ hΥ ↦ ?_⟩
  · dsimp only
    rw [hW, hT, map_mul, hE]
  · dsimp only at hΥ
    rw [← hE, ← map_mul, ← hT] at hΥ
    have h := ins_injective (b := Pi.basisFun ℂ (I ⊕ₗ I)) modeSwap_basisFun_inr (hinj hΥ)
    rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, fockWeight_inv_mul_sqrt hω, Matrix.one_mul,
      Matrix.mul_assoc, fockWeight_sqrt_mul_inv hω, Matrix.mul_one]

/-- Cancelling `ω^{1/2}` on both sides for positive weights. -/
theorem eq_of_fockWeight_sqrt_mul_mul {ω : I → ℝ} (hω : ∀ i, 0 < ω i)
    {M M' : Matrix (Finset I) (Finset I) ℂ}
    (h : fockWeight (fun i ↦ (√(ω i) : ℂ)) * M * fockWeight (fun i ↦ (√(ω i) : ℂ)) =
      fockWeight (fun i ↦ (√(ω i) : ℂ)) * M' * fockWeight (fun i ↦ (√(ω i) : ℂ))) : M = M' := by
  have e : ∀ M : Matrix (Finset I) (Finset I) ℂ, M = fockWeight (fun i ↦ ((√(ω i))⁻¹ : ℂ)) *
      (fockWeight (fun i ↦ (√(ω i) : ℂ)) * M * fockWeight (fun i ↦ (√(ω i) : ℂ))) *
        fockWeight (fun i ↦ ((√(ω i))⁻¹ : ℂ)) := fun M ↦ by
    simp only [← Matrix.mul_assoc]
    rw [fockWeight_inv_mul_sqrt hω, Matrix.one_mul, Matrix.mul_assoc,
      fockWeight_sqrt_mul_inv hω, Matrix.mul_one]
  rw [e M, e M', h]

/-- **A diagonal symmetry of the fields scales the inserted matrix** (QED3.tex 31a47c5:3473–3475,
"its nonzero entries have `𝔮(I) - 𝔮(J) = 𝔮₋ + 𝔮₊`"): if a linear map `F` of the fields scales the
reflected modes by `l` and the modes by `u` with `l u = 1` (so it fixes `e^{∑ ωᵢ Θζᵢ ζᵢ}`) and
`F x = c x`, then the matrix `Υ` of `x` satisfies `diag(∏ u) Υ diag(∏ l) = c Υ`. -/
theorem fockWeight_mul_mul_fockWeight_eq_smul [Module ℚ (ExteriorAlgebra ℂ N)] {lo up : I → N}
    (hinj : Function.Injective (map (modeEmb lo up))) {ω : I → ℝ} (hω : ∀ i, 0 < ω i)
    {F : N →ₗ[ℂ] N} {u l : I → ℂ} (hlo : ∀ i, F (lo i) = l i • lo i)
    (hup : ∀ i, F (up i) = u i • up i) (hlu : ∀ i, l i * u i = 1) {x : ExteriorAlgebra ℂ N}
    {c : ℂ} (hx : map F x = c • x) {Υ : Matrix (Finset I) (Finset I) ℂ}
    (hΥ : x * IsNilpotent.exp (∑ i, (ω i : ℂ) • (ι ℂ (lo i) * ι ℂ (up i))) =
      map (modeEmb lo up) (ins (Pi.basisFun ℂ (I ⊕ₗ I)) modeSwap
        (fockWeight (fun i ↦ (√(ω i) : ℂ)) * Υ * fockWeight (fun i ↦ (√(ω i) : ℂ))))) :
    fockWeight u * Υ * fockWeight l = c • Υ := by
  have hS : map F (∑ i, (ω i : ℂ) • (ι ℂ (lo i) * ι ℂ (up i))) =
      ∑ i, (ω i : ℂ) • (ι ℂ (lo i) * ι ℂ (up i)) := by
    simp only [map_sum, map_smul, map_mul, map_apply_ι, hlo, hup, smul_mul_smul_comm, hlu,
      one_smul]
  have hnil : IsNilpotent (∑ i, (ω i : ℂ) • (ι ℂ (lo i) * ι ℂ (up i))) :=
    isNilpotent_sum_smul_ι_mul_ι _ _ _ _
  have h1 := congrArg (map F) hΥ
  rw [map_mul, hx, IsNilpotent.map_exp hnil, hS, smul_mul_assoc, hΥ,
    map_map_modeEmb_of_eq_smul F hlo hup, map_blockScale_ins modeSwap_basisFun_inr, ← map_smul,
    ← ins_smul] at h1
  have h2 := ins_injective (b := Pi.basisFun ℂ (I ⊕ₗ I)) modeSwap_basisFun_inr (hinj h1)
  have hc : ∀ v : I → ℂ, fockWeight v * fockWeight (fun i ↦ (√(ω i) : ℂ)) =
      fockWeight (fun i ↦ (√(ω i) : ℂ)) * fockWeight v := fun v ↦ by
    rw [fockWeight_mul, fockWeight_mul, mul_comm]
  refine eq_of_fockWeight_sqrt_mul_mul hω ?_
  have e1 : fockWeight (fun i ↦ (√(ω i) : ℂ)) * (fockWeight u * Υ * fockWeight l) *
      fockWeight (fun i ↦ (√(ω i) : ℂ)) = (fockWeight (fun i ↦ (√(ω i) : ℂ)) * fockWeight u) *
        Υ * (fockWeight l * fockWeight (fun i ↦ (√(ω i) : ℂ))) := by
    simp only [Matrix.mul_assoc]
  calc _ = fockWeight u * (fockWeight (fun i ↦ (√(ω i) : ℂ)) * Υ *
        fockWeight (fun i ↦ (√(ω i) : ℂ))) * fockWeight l := by
        rw [e1, ← hc u, hc l]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [← h2, Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype s] [DecidableEq s] in
/-- The crossing weights are positive for `w > 0` and `|ρ| < 1`. -/
theorem modeWeight_pos {w : J → ℝ} (hw : ∀ j, 0 < w j) {ρ : ℝ} (hρ : |ρ| < 1)
    (ε : s → ℤˣ) (i : J × Fin 2 × s) : 0 < modeWeight w ρ ε i := by
  rw [abs_lt] at hρ
  unfold modeWeight modeCharge
  have hw' := hw i.1
  rcases Int.units_eq_one_or (ε i.2.2) with h | h <;> split_ifs <;>
    simp only [h, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, Int.cast_neg] <;>
    nlinarith

end ModeBasis

end ExteriorAlgebra
