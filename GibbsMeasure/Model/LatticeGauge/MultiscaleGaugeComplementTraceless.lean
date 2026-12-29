/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementRows
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColourCentre
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.DotProductSumElim

/-!
# The premises of the closed form of `G` at the traceless colour

T. Bałaban, CMP 99 (1985), 389, (3.7)–(3.10), pp. 391–392, gives `Δ(U)` for `U(N)`; for `SU(N)` the
operator is its compression to the traceless directions. Restricting the directions in the
real second variation gives the corresponding principal submatrix. The form bound and the
averaging-frame results therefore apply directly to the traceless basis. The block identities
below also describe how the curl acts on an extension by zero.

* `Multiscale.covariantCurlMatrix_mulVec_sumElim`: the curl at a colour field that is block
  diagonal on `κ₀ ⊕ κ₁` maps the fields on `κ₀` to fields on `κ₀` by the curl at the block;
* `Multiscale.star_dotProduct_submatrix_sub_smul_mulVec_sumElim`: the form of `H|κ₀ - c C₀ᴴ C₀` is
  that of `H - c Cᴴ C` on the extension by zero;
* `abs_re_star_dotProduct_tracelessHessian_sub_mulVec_le_sum`: the curl defect of the traceless
  compression of the torus Hessian has the form bound of the full one;
* `IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_tracelessHessian_add_of_rows`,
  `IsUniformAveragingFrame.exists_premises_of_rows_tracelessHessian`: the two finals of
  `MultiscaleGaugeComplementRows` at the traceless colour and the traceless Hessian.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

/-- Selecting any family of colour directions selects the corresponding rows and columns
of the second variation, even when some directions coincide. -/
theorem torusHessianMatrixOfFamily_comp {ι κ κ' A : Type*} [Fintype ι] [LinearOrder ι]
    [CStarAlgebra A] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    {n : ℕ} [NeZero n] (b : κ → selfAdjoint A) (f : κ' → κ) (τ : A →L[ℝ] ℝ)
    (P : Finset (LatticePlaquette (ι → ZMod n) ι)) (W : LatticeLink (ι → ZMod n) ι → unitary A) :
    torusHessianMatrixOfFamily (b ∘ f) τ P W =
      (torusHessianMatrixOfFamily b τ P W).submatrix
        (fun p : ((ι → ZMod n) × ι) × κ' ↦ (p.1, f p.2))
        (fun p : ((ι → ZMod n) × ι) × κ' ↦ (p.1, f p.2)) := by
  ext i j
  simp only [Matrix.submatrix_apply, torusHessianMatrixOfFamily_apply, Function.comp_apply]

namespace Multiscale

section Block

variable {ι X κ₀ κ₁ : Type*} [Fintype ι] [AddCommGroup X] [Fintype X] [DecidableEq X]
  [Fintype κ₀] [DecidableEq κ₀] [Fintype κ₁] [DecidableEq κ₁]

omit [Fintype ι] in
/-- **The transported shift at a block-diagonal colour field on the fields of the first block**:
if `U l` maps the coordinate vectors of `κ₀` into `κ₀` by `U₀ l`, the transported shift at `U` of
the extension by zero of `v` is the extension by zero of the transported shift at `U₀`. -/
theorem transportShift_mulVec_sumElim (e : ι → X)
    (U : LatticeLink X ι →
      unitary (EuclideanSpace ℂ (κ₀ ⊕ κ₁) →L[ℂ] EuclideanSpace ℂ (κ₀ ⊕ κ₁)))
    (U₀ : LatticeLink X ι → unitary (EuclideanSpace ℂ κ₀ →L[ℂ] EuclideanSpace ℂ κ₀))
    (h₀ : ∀ l a a', ((U l : EuclideanSpace ℂ (κ₀ ⊕ κ₁) →L[ℂ] EuclideanSpace ℂ (κ₀ ⊕ κ₁))
      (EuclideanSpace.single (Sum.inl a') 1)) (Sum.inl a) =
        ((U₀ l : EuclideanSpace ℂ κ₀ →L[ℂ] EuclideanSpace ℂ κ₀) (EuclideanSpace.single a' 1)) a)
    (h₁ : ∀ l a' c, ((U l : EuclideanSpace ℂ (κ₀ ⊕ κ₁) →L[ℂ] EuclideanSpace ℂ (κ₀ ⊕ κ₁))
      (EuclideanSpace.single (Sum.inl a') 1)) (Sum.inr c) = 0)
    (ν : ι) (v : X × κ₀ → ℂ) :
    transportShift e U ν *ᵥ (fun s ↦ Sum.elim (fun a ↦ v (s.1, a)) (fun _ ↦ 0) s.2) =
      fun r ↦ Sum.elim (fun a ↦ (transportShift e U₀ ν *ᵥ v) (r.1, a)) (fun _ ↦ 0) r.2 := by
  funext r
  obtain ⟨x, i⟩ := r
  cases i with
  | inl a =>
    simp only [mulVec, dotProduct, transportShift, of_apply, Fintype.sum_prod_type,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, add_zero, h₀]
  | inr c =>
    simp only [mulVec, dotProduct, transportShift, of_apply, Fintype.sum_prod_type,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, add_zero, h₁,
      ite_self, zero_mul]

/-- **The covariant curl at a block-diagonal colour field on the fields of the first block**: the
curl at `U` of the extension by zero of `w` is the extension by zero of the curl at `U₀`. -/
theorem covariantCurlMatrix_mulVec_sumElim [DecidableEq ι] (e : ι → X)
    (U : LatticeLink X ι →
      unitary (EuclideanSpace ℂ (κ₀ ⊕ κ₁) →L[ℂ] EuclideanSpace ℂ (κ₀ ⊕ κ₁)))
    (U₀ : LatticeLink X ι → unitary (EuclideanSpace ℂ κ₀ →L[ℂ] EuclideanSpace ℂ κ₀))
    (h₀ : ∀ l a a', ((U l : EuclideanSpace ℂ (κ₀ ⊕ κ₁) →L[ℂ] EuclideanSpace ℂ (κ₀ ⊕ κ₁))
      (EuclideanSpace.single (Sum.inl a') 1)) (Sum.inl a) =
        ((U₀ l : EuclideanSpace ℂ κ₀ →L[ℂ] EuclideanSpace ℂ κ₀) (EuclideanSpace.single a' 1)) a)
    (h₁ : ∀ l a' c, ((U l : EuclideanSpace ℂ (κ₀ ⊕ κ₁) →L[ℂ] EuclideanSpace ℂ (κ₀ ⊕ κ₁))
      (EuclideanSpace.single (Sum.inl a') 1)) (Sum.inr c) = 0)
    (w : (X × ι) × κ₀ → ℂ) :
    covariantCurlMatrix e U *ᵥ (fun p ↦ Sum.elim (fun a ↦ w (p.1, a)) (fun _ ↦ 0) p.2) =
      fun r ↦ Sum.elim (fun a ↦ (covariantCurlMatrix e U₀ *ᵥ w) (r.1, a)) (fun _ ↦ 0) r.2 := by
  funext r
  obtain ⟨⟨x, μ, ν⟩, i⟩ := r
  cases i with
  | inl a =>
    have hμ : (transportShift e U μ *ᵥ fun s ↦ Sum.elim (fun a ↦ w ((s.1, ν), a))
        (fun _ ↦ 0) s.2) (x, Sum.inl a) =
        (transportShift e U₀ μ *ᵥ fun r ↦ w ((r.1, ν), r.2)) (x, a) :=
      congrFun (transportShift_mulVec_sumElim e U U₀ h₀ h₁ μ fun r ↦ w ((r.1, ν), r.2))
        (x, Sum.inl a)
    have hν : (transportShift e U ν *ᵥ fun s ↦ Sum.elim (fun a ↦ w ((s.1, μ), a))
        (fun _ ↦ 0) s.2) (x, Sum.inl a) =
        (transportShift e U₀ ν *ᵥ fun r ↦ w ((r.1, μ), r.2)) (x, a) :=
      congrFun (transportShift_mulVec_sumElim e U U₀ h₀ h₁ ν fun r ↦ w ((r.1, μ), r.2))
        (x, Sum.inl a)
    change (covariantCurlMatrix e U *ᵥ fun p ↦ Sum.elim (fun a ↦ w (p.1, a)) (fun _ ↦ 0) p.2)
      ((x, μ, ν), Sum.inl a) = (covariantCurlMatrix e U₀ *ᵥ w) ((x, μ, ν), a)
    rw [covariantCurlMatrix_mulVec, covariantCurlMatrix_mulVec]
    simp only [covariantStep, sub_mulVec, one_mulVec, Pi.sub_apply, Sum.elim_inl]
    rw [hμ, hν]
  | inr c =>
    have hμ : (transportShift e U μ *ᵥ fun s ↦ Sum.elim (fun a ↦ w ((s.1, ν), a))
        (fun _ ↦ 0) s.2) (x, Sum.inr c) = 0 :=
      congrFun (transportShift_mulVec_sumElim e U U₀ h₀ h₁ μ fun r ↦ w ((r.1, ν), r.2))
        (x, Sum.inr c)
    have hν : (transportShift e U ν *ᵥ fun s ↦ Sum.elim (fun a ↦ w ((s.1, μ), a))
        (fun _ ↦ 0) s.2) (x, Sum.inr c) = 0 :=
      congrFun (transportShift_mulVec_sumElim e U U₀ h₀ h₁ ν fun r ↦ w ((r.1, μ), r.2))
        (x, Sum.inr c)
    change (covariantCurlMatrix e U *ᵥ fun p ↦ Sum.elim (fun a ↦ w (p.1, a)) (fun _ ↦ 0) p.2)
      ((x, μ, ν), Sum.inr c) = 0
    rw [covariantCurlMatrix_mulVec]
    simp only [covariantStep, sub_mulVec, one_mulVec, Pi.sub_apply, Sum.elim_inr]
    rw [hμ, hν]
    simp

/-- **The curl defect of a compression at a block-diagonal colour field**: the form of
`H|κ₀ - c C₀ᴴ C₀` is the form of `H - c Cᴴ C` on the extension by zero, `C`, `C₀` the covariant
curls at `U` and at its block `U₀`. -/
theorem star_dotProduct_submatrix_sub_smul_mulVec_sumElim [DecidableEq ι] (e : ι → X)
    (U : LatticeLink X ι →
      unitary (EuclideanSpace ℂ (κ₀ ⊕ κ₁) →L[ℂ] EuclideanSpace ℂ (κ₀ ⊕ κ₁)))
    (U₀ : LatticeLink X ι → unitary (EuclideanSpace ℂ κ₀ →L[ℂ] EuclideanSpace ℂ κ₀))
    (h₀ : ∀ l a a', ((U l : EuclideanSpace ℂ (κ₀ ⊕ κ₁) →L[ℂ] EuclideanSpace ℂ (κ₀ ⊕ κ₁))
      (EuclideanSpace.single (Sum.inl a') 1)) (Sum.inl a) =
        ((U₀ l : EuclideanSpace ℂ κ₀ →L[ℂ] EuclideanSpace ℂ κ₀) (EuclideanSpace.single a' 1)) a)
    (h₁ : ∀ l a' c, ((U l : EuclideanSpace ℂ (κ₀ ⊕ κ₁) →L[ℂ] EuclideanSpace ℂ (κ₀ ⊕ κ₁))
      (EuclideanSpace.single (Sum.inl a') 1)) (Sum.inr c) = 0)
    (H : Matrix ((X × ι) × (κ₀ ⊕ κ₁)) ((X × ι) × (κ₀ ⊕ κ₁)) ℂ) (c : ℂ)
    (w : (X × ι) × κ₀ → ℂ) :
    star w ⬝ᵥ ((H.submatrix (fun p : (X × ι) × κ₀ ↦ (p.1, Sum.inl p.2))
        (fun p : (X × ι) × κ₀ ↦ (p.1, Sum.inl p.2)) -
          c • ((covariantCurlMatrix e U₀)ᴴ * covariantCurlMatrix e U₀)) *ᵥ w) =
      star (fun p : (X × ι) × (κ₀ ⊕ κ₁) ↦ Sum.elim (fun a ↦ w (p.1, a)) (fun _ ↦ 0) p.2) ⬝ᵥ
        ((H - c • ((covariantCurlMatrix e U)ᴴ * covariantCurlMatrix e U)) *ᵥ
          fun p : (X × ι) × (κ₀ ⊕ κ₁) ↦ Sum.elim (fun a ↦ w (p.1, a)) (fun _ ↦ 0) p.2) := by
  rw [sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub, smul_mulVec, smul_mulVec,
    dotProduct_smul, dotProduct_smul, star_dotProduct_submatrix_mulVec_sumElim,
    star_dotProduct_conjTranspose_mul_mulVec, star_dotProduct_conjTranspose_mul_mulVec,
    covariantCurlMatrix_mulVec_sumElim e U U₀ h₀ h₁ w, star_dotProduct_sumElim]

end Block

end Multiscale

open Multiscale

attribute [local instance] instDecidableEqLevelBondRows

section Traceless

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m : Type*} [Fintype m] [DecidableEq m]
  {κ₀ : Type*} [Fintype κ₀] [DecidableEq κ₀]
  (τ : Matrix m m ℂ →ₚ[ℂ] ℂ) (b : Module.Basis (κ₀ ⊕ Unit) ℝ (selfAdjoint (Matrix m m ℂ)))
  {cβ : ℂ} (β : Module.Basis κ₀ ℝ (Matrix.tracelessSelfAdjoint m))
  (hβ : ∀ a a', ((β a : Matrix m m ℂ) * β a').trace = if a = a' then cβ else 0) (hcβ : cβ ≠ 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix m m ℂ →L[ℂ] ℂ))

/-- The traceless adjoint colour in the coordinates of `β`. -/
local notation "𝒯" => Matrix.tracelessAdjointColour β hβ hcβ

/-- **The adjoint colour in a basis adapted to the centre is block diagonal**: if
`b (inl a) = β a` and `b (inr ()) = c₁ 1`, then `Ad u` maps the coordinate vector of `inl a'` to
the traceless adjoint colour of the coordinate vector of `a'`, with no central coordinate. -/
theorem adjointColour_apply_single_inl_eq_and_inr_eq_zero
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', τᵣ ((b c : Matrix m m ℂ) * b c') = if c = c' then 1 else 0)
    (hbβ : ∀ a, (b (Sum.inl a) : Matrix m m ℂ) = β a) {c₁ : ℝ}
    (hbc : (b (Sum.inr ()) : Matrix m m ℂ) = c₁ • 1) (u : unitary (Matrix m m ℂ)) :
    (∀ a a', ((selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb u :
      EuclideanSpace ℂ (κ₀ ⊕ Unit) →L[ℂ] EuclideanSpace ℂ (κ₀ ⊕ Unit))
      (EuclideanSpace.single (Sum.inl a') 1)) (Sum.inl a) =
        ((𝒯 u : EuclideanSpace ℂ κ₀ →L[ℂ] EuclideanSpace ℂ κ₀) (EuclideanSpace.single a' 1)) a) ∧
    ∀ a' c, ((selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb u :
      EuclideanSpace ℂ (κ₀ ⊕ Unit) →L[ℂ] EuclideanSpace ℂ (κ₀ ⊕ Unit))
      (EuclideanSpace.single (Sum.inl a') 1)) (Sum.inr c) = 0 := by
  refine ⟨fun a a' ↦ selfAdjoint.adjointColour_apply_single_inl b
    (fun x y ↦ congrArg Complex.re (htr x y)) hb β hβ hcβ hbβ u a a', fun a' c ↦ ?_⟩
  have hc₁ : c₁ ≠ 0 := by
    rintro rfl
    have h := hb (Sum.inr ()) (Sum.inr ())
    rw [hbc, zero_smul, zero_mul, map_zero] at h
    simp at h
  have hj : τᵣ (b (Sum.inl a') : Matrix m m ℂ) = 0 := by
    have h := hb (Sum.inl a') (Sum.inr ())
    rw [hbc, mul_smul_comm, mul_one, map_smul, ite_eq_right Sum.inl_ne_inr] at h
    exact (smul_eq_zero.1 h).resolve_left hc₁
  cases c
  exact selfAdjoint.adjointColour_apply_single_eq_zero_of_eq_smul_one b
    (fun x y ↦ congrArg Complex.re (htr x y)) hb u hbc hj

/-- **The curl defect of the traceless Hessian** (T. Bałaban, CMP 99 (1985), 389, (3.10), p. 392,
at `SU(N)`; here all links of the torus): for `b` adapted to `β` and the centre, under the
hypotheses of `abs_re_star_dotProduct_hessianCurlDefect_mulVec_le_sum`, the compression `H₀` of the
torus Hessian to the traceless coordinates and the curl `C₀` at the traceless colour have
`|Re ⟨w, (H₀ - ½ C₀ᴴ C₀) w⟩| ≤ 8 (d - 1) L² κ₁ ∑ ℓ⁻² ‖w‖²`. -/
theorem abs_re_star_dotProduct_tracelessHessian_sub_mulVec_le_sum
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', τᵣ ((b c : Matrix m m ℂ) * b c') = if c = c' then 1 else 0)
    (hbβ : ∀ a, (b (Sum.inl a) : Matrix m m ℂ) = β a) {c₁ : ℝ}
    (hbc : (b (Sum.inr ()) : Matrix m m ℂ) = c₁ • 1) {n : ℕ} [NeZero n] (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (W : LatticeLink (ι → ZMod n) ι → unitary (Matrix m m ℂ))
    {κ₁ ϱ : ℝ} (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ) - 1‖ ≤
        κ₁ / layerScale L k Ω p.site ^ 2)
    (w : ((ι → ZMod n) × ι) × κ₀ → ℂ) :
    |RCLike.re (star w ⬝ᵥ (((torusHessianMatrix b τᵣ W).submatrix
        (fun p : ((ι → ZMod n) × ι) × κ₀ ↦ (p.1, Sum.inl p.2))
        (fun p : ((ι → ZMod n) × ι) × κ₀ ↦ (p.1, Sum.inl p.2)) - ((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒯 (W l)))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒯 (W l)))) *ᵥ w))| ≤
      8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
        ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖w p‖ ^ 2 := by
  -- The adapted basis supplies the centre as well, but compression only reads the first block.
  have _ := hbc
  have hg : Matrix.tracelessSelfAdjoint m ≤ selfAdjoint.submodule ℝ (Matrix m m ℂ) :=
    fun _ hx ↦ hx.1
  have he : (b ∘ Sum.inl : κ₀ → selfAdjoint (Matrix m m ℂ)) =
      fun i ↦ Submodule.inclusion hg (β i) := funext fun i ↦ Subtype.ext (hbβ i)
  have ht (i j) : τᵣ ((β i : Matrix m m ℂ) * β j) = if i = j then 1 else 0 := by
    simpa only [hbβ, Sum.inl.injEq] using hb (Sum.inl i) (Sum.inl j)
  unfold torusHessianMatrix
  rw [← torusHessianMatrixOfFamily_comp, he]
  exact abs_re_star_dotProduct_torusHessianMatrixOfFamily_sub_mulVec_le_sum β hg τ htr ht
    L k Ω W (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l)) hκ₁ hL hΩ hsep hϱ hW w

/-- **`Δ_a` at the traceless colour is bounded below for a uniformly averaging frame and rows in
the class** (the `SU(N)` operator of T. Bałaban, CMP 99 (1985), 389, (3.111), p. 417, the
compression of (3.10), p. 392, to the traceless directions; here all links of the torus): for `Φ`
uniformly averaging at the traceless colour `𝒯` read through `φ : G →* U(N)`, `ε₁ > 0`, `C₀ ≥ 0`,
`L ≥ 2`, `a > 0` and a radius `R` there are `K₃ > 0`, `ϱ₀`, `ε₀ > 0`, `q₀ > 0`, bound before the
volume, the geometry, the order, the contour choice, the background `W` and the rows, with
`∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, (H₀ + D R Dᴴ + Qbᴴ Wb Qb) v⟩`, `H₀` the compression of the torus Hessian at
`φ ∘ W` to the coordinates of `β`, whenever `‖φ W(∂p) - 1‖ ≤ ε₀ ℓ(p)⁻²` and `Qb` is in
`IsLevelBondRows` at the kernel of `Φ` with `|q| ≤ q₀`. The instance of
the weighted bound on a colour subspace at `ρ = 𝒯`. -/
theorem IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_tracelessHessian_add_of_rows
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', τᵣ ((b c : Matrix m m ℂ) * b c') = if c = c' then 1 else 0)
    (hbβ : ∀ a, (b (Sum.inl a) : Matrix m m ℂ) = β a) {c₁ : ℝ}
    (hbc : (b (Sum.inr ()) : Matrix m m ℂ) = c₁ • 1) [Nonempty ι] {G : Type*} [Group G]
    {φ : G →* unitary (Matrix m m ℂ)} {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ₀ →L[ℂ] EuclideanSpace ℂ κ₀}
    (hΦ : IsUniformAveragingFrame L M₀ φ 𝒯 a γ ε₁ ϱ₁ C₀ Φ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (R : ℕ) :
    ∃ K₃ ϱ₀ ε₀ q₀ : ℝ, 0 < K₃ ∧ 0 < ε₀ ∧ 0 < q₀ ∧ ∀ (N K : ℕ) [NeZero N], M₀ ≤ L * N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → G,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) W p) : unitary (Matrix m m ℂ)) :
          Matrix m m ℂ) - 1‖ ≤ ε₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (q KQ : ℝ), |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ₀)
        (((ι → ZMod (towerSize L N K)) × ι) × κ₀) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒯 (φ (W l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q KQ Qb →
      ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ₀ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ (((torusHessianMatrix b τᵣ (fun l ↦ φ (W l))).submatrix
                (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ₀ ↦ (p.1, Sum.inl p.2))
                (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ₀ ↦ (p.1, Sum.inl p.2)) +
              (torusDiffMatrix (fun l ↦ 𝒯 (φ (W l)))).submatrix id
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ₀ //
                    x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
                multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒯 (φ (W l)))
                  (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a *
                ((torusDiffMatrix (fun l ↦ 𝒯 (φ (W l)))).submatrix id Subtype.val)ᴴ +
              Qbᴴ * diagonal (fun r : LevelBond univ L k Ω × κ₀ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb).submatrix
              Subtype.val Subtype.val *ᵥ v)) := by
  -- The adapted basis supplies the centre as well, but compression only reads the first block.
  have _ := hbc
  have hg : Matrix.tracelessSelfAdjoint m ≤ selfAdjoint.submodule ℝ (Matrix m m ℂ) :=
    fun _ hx ↦ hx.1
  have he : (b ∘ Sum.inl : κ₀ → selfAdjoint (Matrix m m ℂ)) =
      fun i ↦ Submodule.inclusion hg (β i) := funext fun i ↦ Subtype.ext (hbβ i)
  have ht (i j) : τᵣ ((β i : Matrix m m ℂ) * β j) = if i = j then 1 else 0 := by
    simpa only [hbβ, Sum.inl.injEq] using hb (Sum.inl i) (Sum.inl j)
  obtain ⟨K₃, ϱ₀, ε₀, q₀, hK₃, hε₀, hq₀, H⟩ :=
    hΦ.exists_sum_mul_norm_sq_le_re_torusHessianMatrixOfFamily_add_of_rows
      β hg τ htr ht (by positivity)
      (Matrix.norm_tracelessAdjointColour_sub_one_le_mul_norm hβ hcβ)
      hL ha hε₁ hC₀ R
  refine ⟨K₃, ϱ₀, ε₀, q₀, hK₃, hε₀, hq₀,
    fun N K _ hM₀ k Ω hkK hgeom h4L ϱ hϱ hsep o ho ho' F hF W hW ↦ ?_⟩
  have hW' : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ φ (W l)) p : unitary (Matrix m m ℂ)) :
        Matrix m m ℂ) - 1‖ ≤ ε₀ / layerScale L k Ω p.site ^ 2 := fun p ↦ by
    have hmap : plaquetteHolonomy (Pi.single · 1) (fun l ↦ φ (W l)) p =
        φ (plaquetteHolonomy (Pi.single · 1) W p) := by
      simp [plaquetteHolonomy, squareHolonomy]
    rw [hmap]
    exact hW p
  unfold torusHessianMatrix
  rw [← torusHessianMatrixOfFamily_comp, he]
  exact H N K hM₀ k Ω hkK hgeom h4L ϱ hϱ hsep o ho ho' F hF W hW (fun l ↦ φ (W l))
    (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (φ (W l))) rfl hW'

/-- **The premises of the closed form of `G` at the traceless colour** (the `SU(N)` operator of
T. Bałaban, CMP 99 (1985), 389, (3.111), (3.115), (3.122), pp. 417–420, with the compression of
(3.10), p. 392, to the traceless directions; here all links of the torus): for `Φ` uniformly
averaging at the traceless colour `𝒯` read through `φ : G →* U(N)`, `γ, ε₁ > 0`, `C₀ ≥ 0`,
`L ≥ 2`, `a > 0` and a radius `R` there are `ϱ₀`, `ε₀ > 0`, `q₀ > 0` and `ν₀` such that, as in
`IsUniformAveragingFrame.exists_gaugeComplementHessian_premises_of_rows`, `G'` and `Q' G'² Q'*` are
invertible, `Qb (D v) = 0` whenever `Q' v = 0`, and `T = H₀ + D R Dᴴ + Qbᴴ Wb Qb` is positive
definite with `Qb T⁻¹ Qbᴴ` invertible, `H₀` the compression of the torus Hessian at `φ ∘ W` to
the coordinates of `β`. The instance of
`IsUniformAveragingFrame.exists_premises_of_rows_of_curlDefect` at `ρ = 𝒯`. -/
theorem IsUniformAveragingFrame.exists_premises_of_rows_tracelessHessian
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', τᵣ ((b c : Matrix m m ℂ) * b c') = if c = c' then 1 else 0)
    (hbβ : ∀ a, (b (Sum.inl a) : Matrix m m ℂ) = β a) {c₁ : ℝ}
    (hbc : (b (Sum.inr ()) : Matrix m m ℂ) = c₁ • 1) [Nonempty ι] {G : Type*} [Group G]
    {φ : G →* unitary (Matrix m m ℂ)} {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ₀ →L[ℂ] EuclideanSpace ℂ κ₀}
    (hΦ : IsUniformAveragingFrame L M₀ φ 𝒯 a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) (R : ℕ) :
    ∃ ϱ₀ ε₀ q₀ : ℝ, ∃ ν₀ : ℕ, 0 < ε₀ ∧ 0 < q₀ ∧ ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → G,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) W p) : unitary (Matrix m m ℂ)) :
          Matrix m m ℂ) - 1‖ ≤ ε₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (q KQ : ℝ), |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ₀)
        (((ι → ZMod (towerSize L N K)) × ι) × κ₀) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒯 (φ (W l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q KQ Qb →
      IsUnit (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒯 (φ (W l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a) ∧
      IsUnit (cornerGreenSq univ L k Ω (fun l ↦ 𝒯 (φ (W l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a) ∧
      (∀ v : {x : (ι → ZMod (towerSize L N K)) × κ₀ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ,
        averageOn univ L k Ω (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) *ᵥ
            v = 0 →
        Qb *ᵥ ((torusDiffMatrix (fun l ↦ 𝒯 (φ (W l)))).submatrix id
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ₀ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *ᵥ v) = 0) ∧
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ₀)
          (((ι → ZMod (towerSize L N K)) × ι) × κ₀) ℂ,
        T = (torusHessianMatrix b τᵣ (fun l ↦ φ (W l))).submatrix
              (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ₀ ↦ (p.1, Sum.inl p.2))
              (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ₀ ↦ (p.1, Sum.inl p.2)) +
          (torusDiffMatrix (fun l ↦ 𝒯 (φ (W l)))).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ₀ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒯 (φ (W l)))
              (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a *
            ((torusDiffMatrix (fun l ↦ 𝒯 (φ (W l)))).submatrix id Subtype.val)ᴴ +
          Qbᴴ * diagonal (fun r : LevelBond univ L k Ω × κ₀ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qb →
        T.PosDef ∧ IsUnit (Qb * T⁻¹ * Qbᴴ).det := by
  -- The adapted basis supplies the centre as well, but compression only reads the first block.
  have _ := hbc
  have hg : Matrix.tracelessSelfAdjoint m ≤ selfAdjoint.submodule ℝ (Matrix m m ℂ) :=
    fun _ hx ↦ hx.1
  have he : (b ∘ Sum.inl : κ₀ → selfAdjoint (Matrix m m ℂ)) =
      fun i ↦ Submodule.inclusion hg (β i) := funext fun i ↦ Subtype.ext (hbβ i)
  have ht (i j) : τᵣ ((β i : Matrix m m ℂ) * β j) = if i = j then 1 else 0 := by
    simpa only [hbβ, Sum.inl.injEq] using hb (Sum.inl i) (Sum.inl j)
  obtain ⟨ϱ₀, ε₀, q₀, ν₀, hε₀, hq₀, H⟩ :=
    hΦ.exists_premises_of_rows_conjRep
      β hg τ htr ht (by positivity)
      (Matrix.norm_tracelessAdjointColour_sub_one_le_mul_norm hβ hcβ)
      hL ha hγ hε₁ hC₀ R
  refine ⟨ϱ₀, ε₀, q₀, ν₀, hε₀, hq₀,
    fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep o ho ho' F hF W hW ↦ ?_⟩
  have hW' : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ φ (W l)) p : unitary (Matrix m m ℂ)) :
        Matrix m m ℂ) - 1‖ ≤ ε₀ / layerScale L k Ω p.site ^ 2 := fun p ↦ by
    have hmap : plaquetteHolonomy (Pi.single · 1) (fun l ↦ φ (W l)) p =
        φ (plaquetteHolonomy (Pi.single · 1) W p) := by
      simp [plaquetteHolonomy, squareHolonomy]
    rw [hmap]
    exact hW p
  unfold torusHessianMatrix
  rw [← torusHessianMatrixOfFamily_comp, he]
  exact H N K hN k Ω hkK hgeom ϱ hϱ hsep o ho ho' F hF W hW (fun l ↦ φ (W l))
    (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (φ (W l))) rfl hW'

end Traceless

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Multiscale.transportShift_mulVec_sumElim'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.transportShift_mulVec_sumElim

/-- info:
'LatticeGauge.Multiscale.covariantCurlMatrix_mulVec_sumElim'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.covariantCurlMatrix_mulVec_sumElim

/-- info:
'LatticeGauge.Multiscale.star_dotProduct_submatrix_sub_smul_mulVec_sumElim'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.star_dotProduct_submatrix_sub_smul_mulVec_sumElim

/-- info:
'LatticeGauge.adjointColour_apply_single_inl_eq_and_inr_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.adjointColour_apply_single_inl_eq_and_inr_eq_zero

/-- info:
'LatticeGauge.abs_re_star_dotProduct_tracelessHessian_sub_mulVec_le_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.abs_re_star_dotProduct_tracelessHessian_sub_mulVec_le_sum

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_tracelessHessian_add_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_tracelessHessian_add_of_rows

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_premises_of_rows_tracelessHessian'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsUniformAveragingFrame.exists_premises_of_rows_tracelessHessian
