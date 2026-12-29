/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracLoopSymmetry

/-!
# The quartic loop coefficient on field strengths

In three dimensions, for a Clifford family `γ` with a chirality `U`, the quartic form of the loop
coefficient (`ContinuousLinearMap.quarticForm`) on a real matrix `G` (the gradient `∂_ν a_μ` of a
vector field at a point) is

  `Q(G, G, G, G) = -2π³ dim F ‖curl G‖⁴`
  (`ContinuousLinearMap.IsCliffordFamily.quarticForm_map_ofReal_eq`),

with `curl G = (G₁₂ - G₂₁, G₂₀ - G₀₂, G₀₁ - G₁₀)` (`ContinuousLinearMap.matCurl`). The proof:

* **gauge invariance** reduces `G` to its antisymmetric part `curlMat (curl G)`
  (`antisymPart_map_ofReal`, `IsCliffordFamily.quarticForm_antisymPart_const`);
* **reflection invariance** rotates `curl G` to `‖curl G‖ e₂`: the reflection matrix conjugates
  `curlMat B` to `-curlMat (R B)` (`conjTransposeLM_reflMat_curlMat`), and a Householder
  reflection maps `B` to `‖B‖ e₂` (`IsCliffordFamily.quarticForm_curlMat`);
* **the constant-field value**: `curlMat e₂` splits into the two field legs `(e₀, ½ γ₁)`,
  `(e₁, -½ γ₀)` of the unit field along `e₂` in the symmetric gauge
  (`IsCliffordFamily.quarticForm_curlMat_single_two`); the symmetrization over the 24 orders of
  the legs and the sum over the leg types give `24 ∫ tr f₄` for the constant-field jet
  `f₄ = diracFieldJet γ 4` (`IsCliffordFamily.diracFieldJet_eq_sum`), and
  `∫ tr f₄ = -(π³/12) dim F` (`IsCliffordFamily.integral_trace_diracFieldJet_four`), so
  `Q(M_{e₂}, …) = -2π³ dim F` (`IsCliffordFamily.quarticForm_curlMat_single_two_eq`).

This is the constant-field coefficient of [PR1] eq:probe-constant-field (`Ψ(F) = -|B|⁴/(48π)` at
`dim F = 4`, in the physics normalization), in Mathlib's Fourier normalization.

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §2.3.

## Searches

Mathlib `d13f23b7` has `Submodule.reflection_sub` (Householder) and multilinear maps; no Dirac
loops. The carrier's `DiracLoopSymmetry` and `DiracConstantField` provide the quartic form and the
constant-field integral.
-/

@[expose] public section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {γ : Fin 3 → F →L[ℂ] F}

local notation "V" => EuclideanSpace ℝ (Fin 3)


/-! ### The constant-field jets as sums of nested derivative chains -/

/-- The two legs of the constant unit field along `e₂` in the symmetric gauge:
`(e₀, ½ γ₁)` and `(e₁, -½ γ₀)`. -/
noncomputable def fieldLeg (γ : Fin 3 → F →L[ℂ] F) (b : Fin 2) : V × (F →L[ℂ] F) :=
  if b = 0 then (EuclideanSpace.single 0 1, (1 / 2 : ℂ) • γ 1)
  else (EuclideanSpace.single 1 1, (-1 / 2 : ℂ) • γ 0)

/-- **The constant-field jets are sums of nested derivative chains** over the field legs. -/
theorem IsCliffordFamily.diracFieldJet_eq_sum (hγ : IsCliffordFamily γ) (k : ℕ) :
    diracFieldJet γ k = ∑ s : Fin k → Fin 2, diracJetChain γ (List.ofFn (fieldLeg γ ∘ s)) := by
  induction k with
  | zero =>
    funext v
    simp [diracJetChain]
  | succ k ih =>
    funext v
    rw [diracFieldJet_succ, ← (Fin.consEquiv fun _ : Fin (k + 1) ↦ Fin 2).sum_comp,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    have hd : ∀ s : Fin k → Fin 2, DifferentiableAt ℝ
        (diracJetChain γ (List.ofFn (fieldLeg γ ∘ s))) v := fun s ↦
      (hγ.contDiff_diracJetChain (n := 1) _).differentiable one_ne_zero v
    have hcons : ∀ (b : Fin 2) (s : Fin k → Fin 2),
        diracJetChain γ (List.ofFn (fieldLeg γ ∘ (Fin.consEquiv fun _ ↦ Fin 2) (b, s))) v =
          diracSymbol γ 1 v * (fieldLeg γ b).2 *
            fderiv ℝ (diracJetChain γ (List.ofFn (fieldLeg γ ∘ s))) v (-(fieldLeg γ b).1) := by
      intro b s
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Function.comp_apply,
        Fin.cons_zero, Fin.cons_succ]
      rfl
    simp only [Pi.add_apply, Finset.sum_apply, hcons]
    rw [ih, constFieldVertex, fderiv_sum fun s _ ↦ hd s]
    simp only [fieldLeg, sum_apply, ite_true, Fin.isValue, one_ne_zero, ite_false]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, smul_sub, mul_assoc, neg_div, neg_smul,
      neg_mul, mul_neg]
    abel

/-! ### Antisymmetric matrices and the curl -/

/-- The antisymmetric matrix with curl `B`:
`(M_{12} - M_{21}, M_{20} - M_{02}, M_{01} - M_{10}) = B`. -/
noncomputable def curlMat (B : V) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, ((B 2 / 2 : ℝ) : ℂ), ((-(B 1 / 2) : ℝ) : ℂ);
    ((-(B 2 / 2) : ℝ) : ℂ), 0, ((B 0 / 2 : ℝ) : ℂ);
    ((B 1 / 2 : ℝ) : ℂ), ((-(B 0 / 2) : ℝ) : ℂ), 0]

/-- The curl `(G₁₂ - G₂₁, G₂₀ - G₀₂, G₀₁ - G₁₀)` of a real `3 × 3` matrix. -/
noncomputable def matCurl (G : Matrix (Fin 3) (Fin 3) ℝ) : V :=
  !₂[G 1 2 - G 2 1, G 2 0 - G 0 2, G 0 1 - G 1 0]

theorem antisymPart_map_ofReal (G : Matrix (Fin 3) (Fin 3) ℝ) :
    antisymPart 3 (G.map ((↑) : ℝ → ℂ)) = curlMat (matCurl G) := by
  rw [antisymPart_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [curlMat, matCurl, Matrix.map_apply, Matrix.transpose_apply] <;> ring

theorem curlMat_smul (c : ℝ) (B : V) : curlMat (c • B) = (c : ℂ) • curlMat B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [curlMat] <;> ring

theorem curlMat_neg (B : V) : curlMat (-B) = -curlMat B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [curlMat] <;> ring

theorem norm_sq_eq_sum_three (n : V) : ‖n‖ ^ 2 = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

theorem inner_coord (n B : V) : ⟪n, B⟫_ℝ = n 0 * B 0 + n 1 * B 1 + n 2 * B 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

theorem reflection_apply_coord {n : V} (hn : ‖n‖ = 1) (B : V) (a : Fin 3) :
    (ℝ ∙ n)ᗮ.reflection B a = B a - 2 * (n 0 * B 0 + n 1 * B 1 + n 2 * B 2) * n a := by
  rw [reflection_orthogonal_singleton_apply hn, inner_coord]
  simp

theorem reflection_single_apply {n : V} (hn : ‖n‖ = 1) (b a : Fin 3) :
    (ℝ ∙ n)ᗮ.reflection (EuclideanSpace.single b 1) a =
      (if a = b then 1 else 0) - 2 * n b * n a := by
  rw [reflection_apply_coord hn]
  fin_cases a <;> fin_cases b <;> simp

/-- **A reflection conjugates the antisymmetric matrix of `B` to minus that of `R B`**. -/
theorem conjTransposeLM_reflMat_curlMat {n : V} (hn : ‖n‖ = 1) (B : V) :
    conjTransposeLM (reflMat n) (curlMat B) = -curlMat ((ℝ ∙ n)ᗮ.reflection B) := by
  have hn2 : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    rw [← norm_sq_eq_sum_three, hn, one_pow]
  have hc : ((n 0 : ℂ)) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by
    have := congrArg (fun x : ℝ ↦ (x : ℂ)) hn2
    push_cast at this
    exact this
  ext i j
  simp only [conjTransposeLM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
    Matrix.transpose_apply, reflMat, Matrix.of_apply, Fin.sum_univ_three, Matrix.neg_apply,
    reflection_single_apply hn]
  fin_cases i <;> fin_cases j <;> simp [curlMat, reflection_apply_coord hn]
  · ring
  · linear_combination (-(B 2 : ℂ)) * hc
  · linear_combination (B 1 : ℂ) * hc
  · linear_combination (B 2 : ℂ) * hc
  · ring
  · linear_combination (-(B 0 : ℂ)) * hc
  · linear_combination (-(B 1 : ℂ)) * hc
  · linear_combination (B 0 : ℂ) * hc
  · ring

/-! ### The quartic form on field strengths -/

variable [FiniteDimensional ℂ F]

omit [CompleteSpace F] in
theorem quarticForm_const_smul {d : ℕ} {γ : Fin d → F →L[ℂ] F} (c : ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    quarticForm γ (fun _ ↦ c • M) = c ^ 4 * quarticForm γ (fun _ ↦ M) := by
  rw [MultilinearMap.map_smul_univ (quarticForm γ) (fun _ ↦ c) (fun _ ↦ M),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, RingHom.id_apply]

omit [CompleteSpace F] in
theorem quarticForm_neg_const {d : ℕ} {γ : Fin d → F →L[ℂ] F} (M : Matrix (Fin d) (Fin d) ℂ) :
    quarticForm γ (fun _ ↦ -M) = quarticForm γ (fun _ ↦ M) := by
  rw [← neg_one_smul ℂ M, quarticForm_const_smul]
  norm_num

theorem IsCliffordFamily.quarticForm_antisymPart_const {d : ℕ} {γ : Fin d → F →L[ℂ] F}
    (hγ : IsCliffordFamily γ) {U : F →L[ℂ] F} (hU2 : U * U = 1)
    (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) (hd : d < 4) (M : Matrix (Fin d) (Fin d) ℂ) :
    quarticForm γ (fun _ ↦ antisymPart d M) = quarticForm γ (fun _ ↦ M) :=
  hγ.quarticForm_antisymPart hU2 hUγ hd (fun _ ↦ M)

theorem IsCliffordFamily.quarticForm_conj_reflMat_const {d : ℕ} {γ : Fin d → F →L[ℂ] F}
    (hγ : IsCliffordFamily γ) {U : F →L[ℂ] F} (hU2 : U * U = 1)
    (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) (hd : d < 4) {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) (M : Matrix (Fin d) (Fin d) ℂ) :
    quarticForm γ (fun _ ↦ conjTransposeLM (reflMat n) M) = quarticForm γ (fun _ ↦ M) := by
  have h := congrArg (fun f ↦ f (fun _ ↦ M)) (hγ.quarticForm_conj_reflMat hU2 hUγ hd hn)
  simpa only [MultilinearMap.compLinearMap_apply] using h

/-- **Rotation invariance on field strengths**: `Q(M_B, M_B, M_B, M_B) = ‖B‖⁴ Q(M_{e₂}, …)`. -/
theorem IsCliffordFamily.quarticForm_curlMat (hγ : IsCliffordFamily γ) {U : F →L[ℂ] F}
    (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) (B : V) :
    quarticForm γ (fun _ ↦ curlMat B) =
      (‖B‖ : ℂ) ^ 4 * quarticForm γ (fun _ ↦ curlMat (EuclideanSpace.single 2 1)) := by
  set w : V := ‖B‖ • EuclideanSpace.single 2 1
  have hw : curlMat w = (‖B‖ : ℂ) • curlMat (EuclideanSpace.single 2 1) := curlMat_smul _ _
  by_cases hB : B = w
  · have hBw : (‖B‖ : ℂ) = ‖w‖ := by simp [w, norm_smul]
    rw [hB, hw, quarticForm_const_smul, hBw]
  · set u := B - w
    have hu : u ≠ 0 := sub_ne_zero.2 hB
    have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    set n : V := ‖u‖⁻¹ • u
    have hn : ‖n‖ = 1 := by
      simp only [n, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hu0
    have hspan : (ℝ ∙ n) = (ℝ ∙ u) :=
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hu0)) u
    have hnorm : ‖B‖ = ‖w‖ := by simp [w, norm_smul]
    have hR : (ℝ ∙ n)ᗮ.reflection B = w := by
      have h := Submodule.reflection_sub hnorm
      simp only [u] at hspan
      simpa only [hspan] using h
    rw [← hγ.quarticForm_conj_reflMat_const hU2 hUγ (by norm_num) hn,
      conjTransposeLM_reflMat_curlMat hn, hR, quarticForm_neg_const, hw, quarticForm_const_smul]

/-- **The quartic form on a real matrix is `‖curl G‖⁴` times the constant-field value.** -/
theorem IsCliffordFamily.quarticForm_map_ofReal (hγ : IsCliffordFamily γ) {U : F →L[ℂ] F}
    (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    quarticForm γ (fun _ ↦ G.map ((↑) : ℝ → ℂ)) = (‖matCurl G‖ : ℂ) ^ 4 *
      quarticForm γ (fun _ ↦ curlMat (EuclideanSpace.single 2 1)) := by
  rw [← hγ.quarticForm_antisymPart_const hU2 hUγ (by norm_num), antisymPart_map_ofReal]
  exact hγ.quarticForm_curlMat hU2 hUγ _

/-! ### The constant-field value -/

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
/-- A permutation of `finRange n` is `ofFn σ` for a permutation `σ`. -/
theorem exists_perm_eq_ofFn {n : ℕ} {π : List (Fin n)}
    (hπ : π ∈ (List.finRange n).permutations') : ∃ σ : Equiv.Perm (Fin n), π = List.ofFn σ := by
  obtain ⟨hnd, -, hlen⟩ := mem_permutations'_finRange hπ
  set f : Fin n → Fin n := fun j ↦ π.get (Fin.cast hlen.symm j)
  have hf : Function.Injective f := fun i j hij ↦ by
    have := (List.nodup_iff_injective_get.1 hnd) hij
    exact Fin.cast_injective _ this
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_⟩
  conv_lhs => rw [← List.ofFn_get π]
  exact List.ofFn_congr hlen _

theorem length_permutations'_finRange (n : ℕ) :
    ((List.finRange n).permutations').length = n.factorial := by
  rw [← (List.permutations_perm_permutations' _).length_eq, List.length_permutations,
    List.length_finRange]

/-- The momentum of the field leg `b`. -/
noncomputable def fieldMom (b : Fin 2) : V :=
  if b = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1

/-- The Clifford coefficients of the field leg `b`. -/
noncomputable def fieldCoef (b : Fin 2) (μ : Fin 3) : ℂ :=
  if b = 0 then (if μ = 1 then 1 / 2 else 0) else (if μ = 0 then -1 / 2 else 0)

omit [CompleteSpace F] [FiniteDimensional ℂ F] in
theorem fieldLeg_eq (b : Fin 2) : fieldLeg γ b = (fieldMom b, ∑ μ, fieldCoef b μ • γ μ) := by
  fin_cases b <;> simp [fieldLeg, fieldMom, fieldCoef]

theorem curlMat_single_two : curlMat (EuclideanSpace.single 2 1) =
    ∑ b : Fin 2, Matrix.of fun ν μ ↦ (fieldMom b ν : ℂ) * fieldCoef b μ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [curlMat, fieldMom, fieldCoef, PiLp.single_apply]

theorem IsCliffordFamily.quarticForm_curlMat_single_two (hγ : IsCliffordFamily γ) :
    quarticForm γ (fun _ ↦ curlMat (EuclideanSpace.single 2 1)) =
      ∑ s : Fin 4 → Fin 2, loopCoeff γ (fieldLeg γ ∘ s) := by
  rw [curlMat_single_two, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← hγ.loopCoeff_eq_quarticForm (by norm_num) (fun j ↦ fieldMom (s j))
    (fun j ↦ fieldCoef (s j))]
  congr 1
  funext j
  exact (fieldLeg_eq (s j)).symm

/-- **The constant-field value of the quartic form**: `Q(M_{e₂}, …) = -2π³ dim F`. -/
theorem IsCliffordFamily.quarticForm_curlMat_single_two_eq (hγ : IsCliffordFamily γ) :
    quarticForm γ (fun _ ↦ curlMat (EuclideanSpace.single 2 1)) =
      -2 * (Real.pi : ℂ) ^ 3 * Module.finrank ℂ F := by
  rw [hγ.quarticForm_curlMat_single_two]
  simp only [loopCoeff, Function.comp_def]
  rw [← List.sum_map_finsetSum]
  have hπ : ∀ π ∈ (List.finRange 4).permutations',
      ∑ s : Fin 4 → Fin 2, chainCoeff γ (π.map fun j ↦ fieldLeg γ (s j)) =
        ∑ s : Fin 4 → Fin 2, chainCoeff γ (List.ofFn (fieldLeg γ ∘ s)) := by
    intro π hπ
    obtain ⟨σ, rfl⟩ := exists_perm_eq_ofFn hπ
    simp only [List.map_ofFn, Function.comp_def]
    exact Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl (Fin 2)))
      _ _ fun s ↦ by simp [Equiv.arrowCongr_apply, Function.comp_def]
  rw [List.map_congr_left hπ, List.map_const', List.sum_replicate,
    length_permutations'_finRange, nsmul_eq_mul]
  have hint : ∀ s : Fin 4 → Fin 2, Integrable fun v ↦
      clmTrace F (diracJetChain γ (List.ofFn (fieldLeg γ ∘ s)) v) := fun s ↦
    (clmTrace F).toContinuousLinearMap.integrable_comp
      (hγ.integrable_diracJetChain _ (by simp))
  simp only [hγ.chainCoeff_eq_integral]
  rw [← integral_finsetSum _ fun s _ ↦ hint s]
  have hsum : (fun v ↦ ∑ s : Fin 4 → Fin 2,
      clmTrace F (diracJetChain γ (List.ofFn (fieldLeg γ ∘ s)) v)) =
      fun v ↦ LinearMap.trace ℂ F (diracFieldJet γ 4 v) := by
    funext v
    rw [hγ.diracFieldJet_eq_sum, Finset.sum_apply]
    exact (map_sum (clmTrace F) _ _).symm
  rw [hsum, hγ.integral_trace_diracFieldJet_four]
  push_cast
  norm_num
  ring

/-- **The quartic form on a real gradient matrix**: `Q(G, G, G, G) = -2π³ dim F ‖curl G‖⁴`. -/
theorem IsCliffordFamily.quarticForm_map_ofReal_eq (hγ : IsCliffordFamily γ) {U : F →L[ℂ] F}
    (hU2 : U * U = 1) (hUγ : ∀ μ, U * γ μ = -(γ μ * U)) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    quarticForm γ (fun _ ↦ G.map ((↑) : ℝ → ℂ)) =
      -2 * (Real.pi : ℂ) ^ 3 * Module.finrank ℂ F * (‖matCurl G‖ : ℂ) ^ 4 := by
  rw [hγ.quarticForm_map_ofReal hU2 hUγ, hγ.quarticForm_curlMat_single_two_eq]
  ring

end ContinuousLinearMap
