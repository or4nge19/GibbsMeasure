/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.RegionalFormGauge
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.MulLeftDet

/-!
# The normalizer at a gauge-transformed pair

`YM3/YM3_main.tex` @5d883a6, Proposition II-44-37 (L38446–38471: the normalizer bond terms are
gauge invariant), by its proof (L38580–38584: "Gauge covariance conjugates every diagonal matrix in
(II-44-14); traces and determinants are unchanged"), at the step `k → k + 1`, for a unitary gauge
`g` of the bare sites and a colour basis orthogonal for the trace form
(`tr (t_a t_{a′}) = c₀ δ_{a a′}`, `c₀ ≠ 0`; the source's `½ tr`, L37462–37463):

* `sum_colourRotation_row_mul`, `colourRotation_mul_mul_transpose_apply`,
  `submatrix_colourRotation_mul_mul_transpose`: the entries of `O A O′ᵀ` for colour rotations, and
  the compression of `O A Oᵀ` to the colour blocks of a family of bonds is the conjugate of the
  compression by the compressed rotation;
* `sum_colourRotation_mul_mul_transpose_diag`: the colour trace of a diagonal block is invariant;
* `normalizerDiagonal_colourRotation`: **the local normalizer series `f_b` (II-44-14) of `O A Oᵀ`
  is that of `A`** (`(O T Oᵀ)ⁿ = O Tⁿ Oᵀ`);
* `normalizerLocalSeries_colourRotation`: the same at the compression to the deep bonds `Y_N^-`;
* `det_tracelessConj_units`: **`det Ad(T) = 1` on `𝔰𝔩(n, ℂ)`** for every invertible `T`
  (L38558–38560, "their adjoint matrices have determinant one";
  `Matrix.det_mulLeft_comp_mulRight_inv` on
  `𝔤𝔩(n, ℂ)` and the trivial action on the quotient by `𝔰𝔩(n, ℂ)`);
* `pivotNormalizerTerm_gaugeTransform`, `pairPivotTerm_pairGaugeTransform`: **the pivot terms are
  gauge invariant**, `z_c(P^g) = z_c(P)`, on the domain of the block field of the step
  (`stepFieldDefined`; `pivotCoefficient_gaugeTransform`, `pivotLog_comp_comp`);
* `pairAtPreviousLevel_pairGaugeTransform`: the level-`k` reading commutes with the gauge action;
* `normalizerForm_pairGaugeTransform`: **`𝖠_Y(P^g) = O 𝖠_Y(P) Oᵀ`**, `O = ⊕_b Ad(g_k(b₋))`, on the
  domain of the regional form of the maximal tower over `Y` (`regionalFormDefined`);
* `normalizerBond_pairGaugeTransform_of_notMem` (nonpivot bonds, no pivot hypothesis) and
  `normalizerBond_pairGaugeTransform` (every bond): **`N(X, b; P^g) = N(X, b; P)`** when the block
  field of the step and the regional forms of the regions `S_N(b) ⊆ Y ⊆ X` are defined at `P`.

These are reductions of the gauge-invariance clause of Proposition II-44-37 to the domains: the
inclusion of the normalizer domain `𝒬^N(X)` in `stepFieldDefined` and `regionalFormDefined`
(I-93-100) is owed (lgt Divergences YM3-STEP-PROGRAMME).
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-! ### The colour rotation on compressions and diagonal blocks -/

section Rotation

variable {n B B' κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
  [DecidableEq B] [Fintype B]

/-- Row form: `∑_x O(i, x) F(x) = ∑_c R_{i₂ c} F(i₁, c)`, `R` the matrix of `Ad(u(i₁))`. -/
theorem sum_colourRotation_row_mul (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (u : B → unitary (Matrix n n ℂ)) (F : B × κ → ℂ) (i : B × κ) :
    ∑ x, colourRotation β u i x * F x =
      ∑ c, ((LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj (u i.1)) i.2 c : ℝ) : ℂ) *
        F (i.1, c) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i.1]
  · simp only [colourRotation_apply, ite_true]
  · intro b _ hb
    simp only [colourRotation_apply, Ne.symm hb, ite_false, zero_mul, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The entries of `O F O′ᵀ`**:
`(O F O′ᵀ)(i, j) = ∑_c ∑_{c′} R_{i₂ c} F((i₁, c), (j₁, c′)) R′_{j₂ c′}`. -/
theorem colourRotation_mul_mul_transpose_apply
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (u u' : B → unitary (Matrix n n ℂ))
    (F : Matrix (B × κ) (B × κ) ℂ) (i j : B × κ) :
    (colourRotation β u * F * (colourRotation β u')ᵀ) i j =
      ∑ c, ∑ c', ((LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj (u i.1)) i.2 c : ℝ) : ℂ) *
        F (i.1, c) (j.1, c') *
          ((LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj (u' j.1)) j.2 c' : ℝ) : ℂ) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  have e : ∑ x, (colourRotation β u * F) i x * colourRotation β u' j x =
      ∑ x, colourRotation β u' j x * (colourRotation β u * F) i x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [e, sum_colourRotation_row_mul β u' ((colourRotation β u * F) i) j]
  simp only [Matrix.mul_apply]
  simp only [sum_colourRotation_row_mul β u (fun y ↦ F y _) i, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
  ring

variable [DecidableEq B'] [Fintype B']

/-- **The compression of `O A Oᵀ` to the colour blocks of a family of bonds** `f : B′ → B` is the
conjugate of the compression of `A` by the compressed rotation `O(u ∘ f)`. -/
theorem submatrix_colourRotation_mul_mul_transpose
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (u : B → unitary (Matrix n n ℂ))
    (A : Matrix (B × κ) (B × κ) ℂ) (f : B' → B) :
    (colourRotation β u * A * (colourRotation β u)ᵀ).submatrix (fun i : B' × κ ↦ (f i.1, i.2))
        (fun i : B' × κ ↦ (f i.1, i.2)) =
      colourRotation β (u ∘ f) * A.submatrix (fun i : B' × κ ↦ (f i.1, i.2))
        (fun i : B' × κ ↦ (f i.1, i.2)) * (colourRotation β (u ∘ f))ᵀ := by
  ext i j
  rw [Matrix.submatrix_apply, colourRotation_mul_mul_transpose_apply,
    colourRotation_mul_mul_transpose_apply]
  rfl

variable {c₀ : ℂ} {β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)}

/-- **The colour trace of a diagonal block is invariant** under an orthogonal colour rotation:
`∑_a (O S Oᵀ)((b, a), (b, a)) = ∑_a S((b, a), (b, a))`. -/
theorem sum_colourRotation_mul_mul_transpose_diag
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c₀ else 0) (hc₀ : c₀ ≠ 0)
    (u : B → unitary (Matrix n n ℂ)) (S : Matrix (B × κ) (B × κ) ℂ) (b : B) :
    ∑ a, (colourRotation β u * S * (colourRotation β u)ᵀ) (b, a) (b, a) =
      ∑ a, S (b, a) (b, a) := by
  have horth (c c' : κ) :
      ∑ a, ((LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj (u b)) a c : ℝ) : ℂ) *
        ((LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj (u b)) a c' : ℝ) : ℂ) =
          if c = c' then 1 else 0 := by
    have h := congrFun (congrFun
      (Matrix.transpose_toMatrix_tracelessUnitaryConj_mul_self hβ hc₀ (u b)) c) c'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    have h' := congrArg (fun r : ℝ ↦ (r : ℂ)) h
    push_cast at h'
    rw [h']
    split_ifs <;> simp
  simp only [colourRotation_mul_mul_transpose_apply]
  calc ∑ a, ∑ c, ∑ c',
        ((LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj (u b)) a c : ℝ) : ℂ) *
          S (b, c) (b, c') *
            ((LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj (u b)) a c' : ℝ) : ℂ)
      = ∑ c, ∑ c', (∑ a,
          ((LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj (u b)) a c : ℝ) : ℂ) *
            ((LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj (u b)) a c' : ℝ) : ℂ)) *
              S (b, c) (b, c') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ a, S (b, a) (b, a) := by
        simp only [horth, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]

/-- `(O T Oᵀ)ⁿ = O Tⁿ Oᵀ` for an orthogonal colour rotation. -/
theorem colourRotation_mul_mul_transpose_pow
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c₀ else 0) (hc₀ : c₀ ≠ 0)
    (u : B → unitary (Matrix n n ℂ)) (T : Matrix (B × κ) (B × κ) ℂ) (q : ℕ) :
    (colourRotation β u * T * (colourRotation β u)ᵀ) ^ q =
      colourRotation β u * T ^ q * (colourRotation β u)ᵀ := by
  induction q with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, colourRotation_mul_transpose hβ hc₀ u]
  | succ q ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (colourRotation β u)ᵀ (colourRotation β u),
      transpose_mul_colourRotation hβ hc₀ u, Matrix.one_mul]

/-- **The local normalizer series is invariant under an orthogonal colour rotation**
(II-44-14, L38508–38514, with L38582–38584: "Gauge covariance conjugates every diagonal matrix in
(II-44-14); traces … are unchanged"): `f_b(O A Oᵀ) = f_b(A)`. -/
theorem normalizerDiagonal_colourRotation
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c₀ else 0) (hc₀ : c₀ ≠ 0)
    (u : B → unitary (Matrix n n ℂ)) (c : ℝ) (A : Matrix (B × κ) (B × κ) ℂ) (b : B) :
    normalizerDiagonal c (colourRotation β u * A * (colourRotation β u)ᵀ) b =
      normalizerDiagonal c A b := by
  have hT : 1 - (c : ℂ)⁻¹ • (colourRotation β u * A * (colourRotation β u)ᵀ) =
      colourRotation β u * (1 - (c : ℂ)⁻¹ • A) * (colourRotation β u)ᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, colourRotation_mul_transpose hβ hc₀ u,
      Matrix.mul_smul, Matrix.smul_mul]
  simp only [normalizerDiagonal, hT, colourRotation_mul_mul_transpose_pow hβ hc₀,
    sum_colourRotation_mul_mul_transpose_diag hβ hc₀]

end Rotation

/-! ### The pivot terms -/

section Pivot

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The adjoint action on `𝔰𝔩(n, ℂ)` has determinant one** for every invertible `T`
(L38558–38560: "Their adjoint matrices have determinant one"): on `𝔤𝔩(n, ℂ)` the conjugation has
determinant `det T^n det T^{-n} = 1` (`Matrix.det_mulLeft_comp_mulRight_inv`), it preserves the
traceless matrices and acts trivially on the quotient by them (`tr (T X T⁻¹) = tr X`). -/
theorem det_tracelessConj_units (T : (Matrix n n ℂ)ˣ) :
    LinearMap.det (tracelessConj n (T : Matrix n n ℂ)) = 1 := by
  have he : tracelessSubmodule n ≤ (tracelessSubmodule n).comap
      (LinearMap.mulLeft ℂ (T : Matrix n n ℂ) ∘ₗ
        LinearMap.mulRight ℂ (Ring.inverse (T : Matrix n n ℂ))) := fun X hX ↦
    (tracelessConj n (T : Matrix n n ℂ) ⟨X, hX⟩).2
  have hq : (tracelessSubmodule n).mapQ (tracelessSubmodule n)
      (LinearMap.mulLeft ℂ (T : Matrix n n ℂ) ∘ₗ
        LinearMap.mulRight ℂ (Ring.inverse (T : Matrix n n ℂ))) he = LinearMap.id := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun X ↦ ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      LinearMap.id_apply]
    rw [Submodule.Quotient.eq]
    simp only [tracelessSubmodule, LinearMap.mem_ker, map_sub, Matrix.traceLinearMap_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Ring.inverse_unit]
    rw [← Matrix.mul_assoc, Matrix.trace_units_conj, sub_self]
  have h := LinearMap.det_eq_det_mul_det (tracelessSubmodule n)
    (LinearMap.mulLeft ℂ (T : Matrix n n ℂ) ∘ₗ
      LinearMap.mulRight ℂ (Ring.inverse (T : Matrix n n ℂ))) he
  have h1 : LinearMap.det (LinearMap.mulLeft ℂ (T : Matrix n n ℂ) ∘ₗ
      LinearMap.mulRight ℂ (Ring.inverse (T : Matrix n n ℂ))) = 1 := by
    rw [Ring.inverse_unit]
    exact Matrix.det_mulLeft_comp_mulRight_inv T
  rw [hq, LinearMap.det_id, mul_one, h1] at h
  exact h.symm

/-- `det Ad(u) = 1` on `𝔰𝔩(n, ℂ)` for a unitary `u`. -/
theorem det_tracelessConj_unitary (u : unitary (Matrix n n ℂ)) :
    LinearMap.det (tracelessConj n (u : Matrix n n ℂ)) = 1 :=
  det_tracelessConj_units (Unitary.toUnits u)

/-- **The pivot logarithm is invariant under conjugations of determinant one**:
`-Log det (L A m B) = -Log det (L m)` when `det A = det B = 1`. -/
theorem pivotLog_comp_comp {V : Type*} [AddCommGroup V] [Module ℂ V] (L : ℕ)
    {A B : Module.End ℂ V} (m : Module.End ℂ V) (hA : LinearMap.det A = 1)
    (hB : LinearMap.det B = 1) :
    pivotLog L (A ∘ₗ m ∘ₗ B) = pivotLog L m := by
  unfold pivotLog
  rw [← LinearMap.comp_smul, ← LinearMap.smul_comp, LinearMap.det_comp, LinearMap.det_comp, hA,
    hB, one_mul, mul_one]

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty n]

/-- **The pivot term is gauge invariant** on the germ of the chart domain (L38529–38531 with
L38555–38560: "Gauge covariance gives `T = L³ Ad(g) m_c(V) Ad(g′)⁻¹` … their adjoint matrices have
determinant one, so `det T = det(L³ m_c(V))`"): `z_c(V^h) = z_c(V)` for a unitary gauge `h`
(`pivotCoefficient_gaugeTransform`, `det_tracelessConj_unitary`). -/
theorem pivotNormalizerTerm_gaugeTransform {L N : ℕ} [NeZero L] [NeZero N]
    (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    (hV : ∀ᶠ B in 𝓝 (0 : Form ι n (ι → ZMod (L * N))), ∀ c,
      expField (fun l ↦ (B l : Matrix n n ℂ)) * V ∈
        complexBlockAverageDomain (Matrix n n ℂ) L N c)
    (c : LatticeLink (ι → ZMod N) ι) :
    pivotNormalizerTerm L N (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ h) V) c = pivotNormalizerTerm L N V c := by
  unfold pivotNormalizerTerm
  have e : (pivotCoefficient L N (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V) c :
        Module.End ℂ (tracelessSubmodule n)) =
      tracelessConj n (h (torusBlockCenter L N c.site) : Matrix n n ℂ) ∘ₗ
        (pivotCoefficient L N V c : Module.End ℂ (tracelessSubmodule n)) ∘ₗ
          tracelessConj n (star (h (pivotLink L N c).site : Matrix n n ℂ)) :=
    LinearMap.ext fun X ↦ pivotCoefficient_gaugeTransform h c (hV.mono fun _ hB ↦ hB c) X
  have hB : LinearMap.det (tracelessConj n (star (h (pivotLink L N c).site : Matrix n n ℂ))) = 1 :=
    det_tracelessConj_unitary (star (h (pivotLink L N c).site))
  rw [e, pivotLog_comp_comp L _ (det_tracelessConj_unitary _) hB]

/-- **The pivot terms of a gauge-transformed pair** (II-44-37, L38529–38560): on the domain of the
block field of the step (`stepFieldDefined`), `z_c(P^g) = z_c(P)`. -/
theorem pairPivotTerm_pairGaugeTransform {L N K : ℕ} [NeZero L] [NeZero N] {k : ℕ} (hk : k < K)
    (P : Pair ι n (BareSite ι L N K)) (g : BareSite ι L N K → unitary (Matrix n n ℂ))
    (hS : stepFieldDefined L N K k P)
    (c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι) :
    pairPivotTerm L N K k (pairGaugeTransform (Pi.single · 1) (Unitary.toUnits ∘ g) P :
      Pair ι n (BareSite ι L N K)) c = pairPivotTerm L N K k P c := by
  rw [pairPivotTerm_eq, pairPivotTerm_eq, pairStepField_pairGaugeTransform hk g P hS.1]
  exact pivotNormalizerTerm_gaugeTransform _ hS.2 c

end Pivot

/-! ### The local normalizer series and the normalizer forms -/

section Normalizer

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ] {c₀ : ℂ} {β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)}

/-- **The local normalizer series of a region is invariant under an orthogonal colour rotation**
(II-44-14, L38508–38514, at the compression `A_{Y,N} = χ_{Y_N^-} A χ_{Y_N^-}ᵀ` to the deep bonds):
`f_b(Y; O A Oᵀ) = f_b(Y; A)`. -/
theorem normalizerLocalSeries_colourRotation {L N K M k : ℕ} [NeZero L] [NeZero N]
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c₀ else 0) (hc₀ : c₀ ≠ 0)
    (u : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι → unitary (Matrix n n ℂ)) (r : ℕ)
    (cN : ℝ) (Y : Region ι L N K M (k + 1))
    (A : Matrix (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) ℂ)
    (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) :
    normalizerLocalSeries L N K M k r cN Y (colourRotation β u * A * (colourRotation β u)ᵀ) b =
      normalizerLocalSeries L N K M k r cN Y A b := by
  unfold normalizerLocalSeries
  split_ifs with h
  · rw [submatrix_colourRotation_mul_mul_transpose β u A Subtype.val]
    exact normalizerDiagonal_colourRotation hβ hc₀ _ cN _ _
  · rfl

omit [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] in
/-- **The level-`k` reading of a gauge-transformed pair** (II-38-12): `(U^g, L^{-d} Ad(g) 𝐉)` is the
gauge transform of `(U, L^{-d} 𝐉)`. -/
theorem pairAtPreviousLevel_pairGaugeTransform [Fintype ι] {X : Type*} [AddCommGroup X]
    (e : ι → X) (L' : ℕ) (g : X → (Matrix n n ℂ)ˣ) (P : Pair ι n X) :
    pairAtPreviousLevel L' (pairGaugeTransform e g P : Pair ι n X) =
      (pairGaugeTransform e g (pairAtPreviousLevel L' P) : Pair ι n X) := by
  refine Prod.ext rfl (funext fun l ↦ ?_)
  simp only [pairAtPreviousLevel, pairGaugeTransform, Pi.smul_apply, mul_smul_comm,
    smul_mul_assoc]

open Classical in
/-- **The normalizer forms at a gauge-transformed pair** (II-44, L38433–38444, with II-147-20 at
the kernels): on the domain of the regional form of the maximal tower over the bare sites of `Y`
(`regionalFormDefined`, read at `P`: the reading `pairAtPreviousLevel` keeps the configuration),
in a colour basis orthogonal for the trace form, `𝖠_Y(P^g) = O 𝖠_Y(P) Oᵀ` with
`O = ⊕_b Ad(g_k(b₋))` (`colourRotation`, `g_k = g ∘ levelEmbedN`). -/
theorem normalizerForm_pairGaugeTransform (D : ConstructionData ι n) [NeZero D.L] (N K : ℕ)
    [NeZero N] [Nonempty n] (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace =
      if a = a' then c₀ else 0) (hc₀ : c₀ ≠ 0) {k : ℕ} (hk : k < K)
    (P : Pair ι n (BareSite ι D.L N K)) (g : BareSite ι D.L N K → unitary (Matrix n n ℂ))
    (Y : Region ι D.L N K D.M (k + 1))
    (hD : regionalFormDefined D.L N K k D.𝔐 (D.L ^ D.r₁')
      (univ.filter (· ∈ domainSites (towerSize D.L N K) D.M D.L (k + 1) Y)) P) :
    normalizerForm D N K β k (pairGaugeTransform (Pi.single · 1) (Unitary.toUnits ∘ g) P :
        Pair ι n (BareSite ι D.L N K)) Y =
      (colourRotation β fun b ↦ g (levelEmbedN D.L N K (K - k) b.site)) *
        normalizerForm D N K β k P Y *
          (colourRotation β fun b ↦ g (levelEmbedN D.L N K (K - k) b.site))ᵀ := by
  unfold normalizerForm
  rw [pairAtPreviousLevel_pairGaugeTransform]
  exact regionalFormMatrix_pairGaugeTransform_of_trace hk β hβ hc₀ _ _ _ _ g hD

/-- **The unnormalised normalizer term at a nonpivot bond is invariant** under an orthogonal colour
rotation of the forms of the regions it reads (II-44-16, L38518–38521; L38580–38584): if
`A′(Y) = O A(Y) Oᵀ` for every region `S_N(b) ⊆ Y ⊆ X`, then `N^{un}(X, b)` is unchanged. -/
theorem normalizerUnnormalizedOn_colourRotation_of_notMem {L N K M k : ℕ} [NeZero L] [NeZero N]
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c₀ else 0) (hc₀ : c₀ ≠ 0)
    (u : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι → unitary (Matrix n n ℂ)) {r : ℕ}
    {cN : ℝ}
    {A A' : Region ι L N K M (k + 1) → Matrix (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) ℂ}
    (z z' : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι → ℂ)
    {X : Region ι L N K M (k + 1)} {b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι}
    (hb : b ∉ levelPivotLinks L N K k)
    (hA : ∀ Y, normalizerNeighbourhood L N K M k r b ⊆ Y → Y ⊆ X →
      A' Y = colourRotation β u * A Y * (colourRotation β u)ᵀ) :
    normalizerUnnormalizedOn L N K M k r cN A' z' X b =
      normalizerUnnormalizedOn L N K M k r cN A z X b := by
  rw [normalizerUnnormalizedOn_of_notMem hb, normalizerUnnormalizedOn_of_notMem hb]
  split_ifs with hX
  · refine congrArg (fun t ↦ -(1 / 2 : ℂ) * t) ?_
    unfold normalizerDifference
    refine Finset.sum_congr rfl fun Y hY ↦ congrArg (fun w ↦ (-1 : ℤ) ^ (#X - #Y) • w) ?_
    have hY' := Finset.mem_filter.1 hY
    dsimp only
    rw [hA Y hY'.2 (Finset.mem_powerset.1 hY'.1)]
    exact normalizerLocalSeries_colourRotation hβ hc₀ u r cN Y (A Y) b
  · rfl

open Classical in
/-- **The normalizer bond terms are gauge invariant at the nonpivot bonds** (Proposition II-44-37,
L38446–38452, by its proof L38580–38584, at `b ∉ b₀(Γ)`): in a colour basis orthogonal for the trace
form, if the regional forms of the regions `S_N(b) ⊆ Y ⊆ X` are defined at `P`
(`regionalFormDefined`), then `N(X, b; P^g) = N(X, b; P)`. A reduction: the inclusion of the
normalizer domain `𝒬^N(X)` in these domains (I-93-100) and the pivot bonds are owed (lgt Divergences
YM3-STEP-PROGRAMME). -/
theorem normalizerBond_pairGaugeTransform_of_notMem (D : ConstructionData ι n) [NeZero D.L]
    (N K : ℕ) [NeZero N] [Nonempty n] (γ Ca δa : ℝ)
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c₀ else 0) (hc₀ : c₀ ≠ 0)
    {k : ℕ} (hk : k < K) (X : Region ι D.L N K D.M (k + 1))
    {b : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι}
    (hb : b ∉ levelPivotLinks D.L N K k) (P : Pair ι n (BareSite ι D.L N K))
    (g : BareSite ι D.L N K → unitary (Matrix n n ℂ))
    (hD : ∀ Y, normalizerNeighbourhood D.L N K D.M k D.normalizerClearance b ⊆ Y → Y ⊆ X →
      regionalFormDefined D.L N K k D.𝔐 (D.L ^ D.r₁')
        (univ.filter (· ∈ domainSites (towerSize D.L N K) D.M D.L (k + 1) Y)) P) :
    normalizerBond D N K γ Ca δa β k X b
        (pairGaugeTransform (Pi.single · 1) (Unitary.toUnits ∘ g) P :
          Pair ι n (BareSite ι D.L N K)) =
      normalizerBond D N K γ Ca δa β k X b P := by
  unfold normalizerBond normalizerBondOn
  rw [normalizerUnnormalizedOn_colourRotation_of_notMem hβ hc₀
    (fun b ↦ g (levelEmbedN D.L N K (K - k) b.site)) (pairPivotTerm D.L N K k P)
    (pairPivotTerm D.L N K k (pairGaugeTransform (Pi.single · 1) (Unitary.toUnits ∘ g) P :
      Pair ι n (BareSite ι D.L N K))) hb
    (fun Y hY hYX ↦ normalizerForm_pairGaugeTransform D N K hβ hc₀ hk P g Y (hD Y hY hYX))]

/-- **The unnormalised normalizer term is invariant** under an orthogonal colour rotation of the
forms of the regions it reads, at equal pivot terms (II-44-16, II-44-18; L38580–38584): if
`A′(Y) = O A(Y) Oᵀ` for every region `S_N(b) ⊆ Y ⊆ X` and `z′ = z`, then
`N^{un}(X, b; A′, z′) = N^{un}(X, b; A, z)` at every bond `b`. -/
theorem normalizerUnnormalizedOn_colourRotation {L N K M k : ℕ} [NeZero L] [NeZero N]
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c₀ else 0) (hc₀ : c₀ ≠ 0)
    (u : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι → unitary (Matrix n n ℂ)) {r : ℕ}
    {cN : ℝ}
    {A A' : Region ι L N K M (k + 1) → Matrix (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) ℂ}
    {z z' : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι → ℂ} (hz : z' = z)
    {X : Region ι L N K M (k + 1)} {b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι}
    (hA : ∀ Y, normalizerNeighbourhood L N K M k r b ⊆ Y → Y ⊆ X →
      A' Y = colourRotation β u * A Y * (colourRotation β u)ᵀ) :
    normalizerUnnormalizedOn L N K M k r cN A' z' X b =
      normalizerUnnormalizedOn L N K M k r cN A z X b := by
  subst hz
  by_cases hb : b ∈ levelPivotLinks L N K k
  · unfold normalizerUnnormalizedOn
    rw [ite_eq_right fun h ↦ h.1 hb, ite_eq_right fun h ↦ h.1 hb]
  · exact normalizerUnnormalizedOn_colourRotation_of_notMem hβ hc₀ u z' z' hb hA

open Classical in
/-- **The normalizer bond terms are gauge invariant** (Proposition II-44-37, L38446–38452, by its
proof L38555–38560 and L38580–38584): in a colour basis orthogonal for the trace form, if the block
field of the step is defined at `P` (`stepFieldDefined`) and the regional forms of the regions
`S_N(b) ⊆ Y ⊆ X` are defined at `P` (`regionalFormDefined`), then `N(X, b; P^g) = N(X, b; P)` at
every bond `b`. A reduction: the inclusion of the normalizer domain `𝒬^N(X)` in these domains
(I-93-100) is owed (lgt Divergences YM3-STEP-PROGRAMME). -/
theorem normalizerBond_pairGaugeTransform (D : ConstructionData ι n) [NeZero D.L]
    (N K : ℕ) [NeZero N] [Nonempty n] (γ Ca δa : ℝ)
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c₀ else 0) (hc₀ : c₀ ≠ 0)
    {k : ℕ} (hk : k < K) (X : Region ι D.L N K D.M (k + 1))
    (b : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι) (P : Pair ι n (BareSite ι D.L N K))
    (g : BareSite ι D.L N K → unitary (Matrix n n ℂ)) (hS : stepFieldDefined D.L N K k P)
    (hD : ∀ Y, normalizerNeighbourhood D.L N K D.M k D.normalizerClearance b ⊆ Y → Y ⊆ X →
      regionalFormDefined D.L N K k D.𝔐 (D.L ^ D.r₁')
        (univ.filter (· ∈ domainSites (towerSize D.L N K) D.M D.L (k + 1) Y)) P) :
    normalizerBond D N K γ Ca δa β k X b
        (pairGaugeTransform (Pi.single · 1) (Unitary.toUnits ∘ g) P :
          Pair ι n (BareSite ι D.L N K)) =
      normalizerBond D N K γ Ca δa β k X b P := by
  unfold normalizerBond normalizerBondOn
  rw [normalizerUnnormalizedOn_colourRotation hβ hc₀
    (fun b ↦ g (levelEmbedN D.L N K (K - k) b.site))
    (funext fun c ↦ pairPivotTerm_pairGaugeTransform hk P g hS c)
    (fun Y hY hYX ↦ normalizerForm_pairGaugeTransform D N K hβ hc₀ hk P g Y (hD Y hY hYX))]

end Normalizer

end LatticeGauge.LargeField
