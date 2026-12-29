/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsDataLift
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.TrueHessian
public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrectionEntry
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsSecondJet
public import GibbsMeasure.Mathlib.LinearAlgebra.NondegenerateLift
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TraceBasisCoordinates
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ConjInvariant
public import GibbsMeasure.Model.LatticeGauge.BlockSumAverageInvariant
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauTowerColour
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.TransposedLift

/-!
# The a priori bound of the Landau gauge at the rows

T. Bałaban, CMP 99 (1985), 75, Proposition 3, (1.58)–(1.62), in the norms (43), (115) of
CMP 102 (1985), 277, at the rows of the averages: a field `A` with `Q c(A) = v` and
`R D⋆ c(A) = 0` has `β(δ, A) = ⟨δ, J + Δ' A - Ξ A⟩` on `ker G`, `J` the dual field of
`½ Cᴴ C c(A)`; so `A = H₁ v + 𝔊 (J + Δ' A - Ξ A)` with the lift `H₁ v` and the operator `𝔊` of
(111), and the parts `Δ'` and `Ξ`, of norm `O(α)`, are absorbed.

## Main results

* `dotProduct_gaugeComplementHessian_mulVec_eq_add_of_landau`: on the Landau gauge,
  `u ⬝ Δ_π v = u ⬝ ½ Cᴴ C v + u ⬝ Δ' v`;
* `exists_sum_trace_mul_eq_dotProduct_and_norm_le`: coordinates at the scale `ℓ⁻³` are the trace
  pairing with a field of `|·|_(-3)`;
* `exists_sum_trace_mul_hessianCurlDefect_and_norm_le`: the form of `Δ'` is the trace pairing
  with an operator of norm `O(α)` into `|·|_(-3)`.
* `exists_norm_le_of_curlBound_of_colour` gives the scaled estimate and nonlinear absorption
  for fields valued in the complex span of a real colour subspace.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

include htr hb in
/-- **On the Landau gauge the form of `Δ_π` is the curl form plus the form of `Δ'`** (T. Bałaban,
CMP 99 (1985), 389, (3.10), (3.119)–(3.120)): for a real averaging `Q'` and `u`, `v` with
`R D⋆ u = R D⋆ v = 0`, `u ⬝ Δ_π v = u ⬝ ½ Cᴴ C v + u ⬝ Δ' v`. -/
theorem dotProduct_gaugeComplementHessian_mulVec_eq_add_of_landau {n : ℕ} [NeZero n] (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ' : Q'.map (starRingEnd ℂ) = Q')
    (a : ℝ) {u v : ((ι → ZMod n) × ι) × κ → ℂ}
    (hu : multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *ᵥ
      (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ *ᵥ u) = 0)
    (hv : multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *ᵥ
      (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ *ᵥ v) = 0) :
    u ⬝ᵥ (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ v) =
      u ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ v) +
      u ⬝ᵥ (hessianCurlDefect b τ htr hb W *ᵥ v) := by
  have h0 := dotProduct_hessianGaugeDefect_mulVec_eq_zero_of_mulVec_eq b τ htr hb L k Ω W hQ' a
    (one_sub_mul_multiscaleLandauGauge_mulVec_eq_self_of_landau _ Q' a hu)
    (one_sub_mul_multiscaleLandauGauge_mulVec_eq_self_of_landau _ Q' a hv)
  rw [hessianGaugeDefect, sub_mulVec, dotProduct_sub, sub_eq_zero] at h0
  rw [hessianCurlDefect, sub_mulVec, dotProduct_sub, ← h0]
  ring


omit [LinearOrder ι] [DecidableEq κ] [PartialOrder A] [StarOrderedRing A] in
/-- A coordinate source with a pointwise Euclidean bound synthesises to an ambient
field with the same weights. The trace formula holds on every test field. -/
theorem exists_sum_trace_mul_eq_dotProduct_and_norm_le_of_family
    {X : Type*} [Fintype X] (τ : A →L[ℂ] ℂ) (u : κ → A)
    (s : LatticeLink X ι → ℝ) (hs : ∀ l, 0 < s l) (m : ℕ)
    (w : (X × ι) × κ → ℂ) {E : ℝ} (hE : 0 ≤ E)
    (hw : ∀ l : LatticeLink X ι, ‖euclideanField w (l.site, l.dir)‖ ≤ E * (s l ^ m)⁻¹) :
    ∃ J : ScaledSup (ScaledSupData.ofScale s hs m
        (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0 :
          ScaledSupData ℂ (LatticeLink X ι) Empty A),
      (∀ δ : LatticeLink X ι → A, ∑ l, τ (δ l * ScaledSup.toFun J l) =
        (fun r : (X × ι) × κ ↦ τ (δ ⟨r.1.1, r.1.2⟩ * u r.2)) ⬝ᵥ w) ∧
      ‖J‖ ≤ E * ∑ i, ‖u i‖ := by
  refine ⟨ScaledSup.ofFun _ (fun l ↦ ∑ i, w ((l.site, l.dir), i) • u i), fun δ ↦ ?_, ?_⟩
  · rw [dotProduct, Fintype.sum_prod_type, ← LatticeLink.equivProd.sum_comp]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change τ (δ l * ∑ i, w ((l.site, l.dir), i) • u i) =
      ∑ i, τ (δ l * u i) * w ((l.site, l.dir), i)
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, mul_comm]
  refine (ScaledSup.norm_le_iff (by positivity)).2 ⟨fun l ↦ ?_, fun d ↦ d.elim⟩
  change s l ^ m * ‖∑ i, w ((l.site, l.dir), i) • u i‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (hs l).le m)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_smul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have he : ‖w ((l.site, l.dir), i)‖ ≤ E * (s l ^ m)⁻¹ :=
    (PiLp.norm_apply_le (euclideanField w (l.site, l.dir)) i).trans (hw l)
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (hs l) m)] at he
  rwa [mul_comm]

omit [DecidableEq κ] [PartialOrder A] [StarOrderedRing A] in
/-- In coordinates normalised by the trace, the synthesis bound implies the
coarser estimate in terms of the sum of the coordinate norms. -/
theorem exists_sum_trace_mul_eq_dotProduct_and_norm_le_of_dual
    (t : A →L[ℂ] ℂ) (u : κ → A) (d : κ → A →L[ℂ] ℂ)
    (hd : ∀ i x, t (x * u i) = d i x) (h1 : ∀ i, d i (u i) = 1) {P : Type*}
    [Finite P] {n L k : ℕ} [NeZero n] [NeZero L] {Ω : ℕ → Finset (ι → ZMod n)}
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) P A) (w : ((ι → ZMod n) × ι) × κ → ℂ)
    {E : ℝ} (hE : 0 ≤ E)
    (hw : ∀ x : (ι → ZMod n) × ι, ‖euclideanField w x‖ ≤ E * (layerScale L k Ω x.1 ^ 3)⁻¹) :
    ∃ J : ScaledSup (ScaledSupData.ofScale
        (fun l : LatticeLink (ι → ZMod n) ι ↦ layerScale L k Ω l.site)
        (fun l ↦ layerScale_pos (k := k) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
        (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0 :
          ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) Empty A),
      (∀ δ : ScaledSup S, ∑ l, t
        (ScaledSup.toFun δ l * ScaledSup.toFun J l) =
          (fun r : ((ι → ZMod n) × ι) × κ ↦
            d r.2 (ScaledSup.toFun δ ⟨r.1.1, r.1.2⟩)) ⬝ᵥ w) ∧
      ‖J‖ ≤ Fintype.card κ * ((∑ i, ‖d i‖) * E) * ∑ i, ‖u i‖ ^ 2 := by
  obtain ⟨J, hJ, hJE⟩ := exists_sum_trace_mul_eq_dotProduct_and_norm_le_of_family t u
    (fun l : LatticeLink (ι → ZMod n) ι ↦ layerScale L k Ω l.site)
    (fun l ↦ layerScale_pos (k := k) (Ω := Ω) (NeZero.pos L) l.site) 3 w hE
    (fun l ↦ hw (l.site, l.dir))
  refine ⟨J, fun δ ↦ ?_, hJE.trans ?_⟩
  · simpa only [hd] using hJ (ScaledSup.toFun δ)
  have he (i : κ) : ‖u i‖ ≤ (Fintype.card κ : ℝ) * (∑ j, ‖d j‖) * ‖u i‖ ^ 2 := by
    have hc : (1 : ℝ) ≤ Fintype.card κ := by
      let _ : Nonempty κ := ⟨i⟩
      exact_mod_cast Fintype.card_pos (α := κ)
    have hi := (d i).le_opNorm (u i)
    rw [h1, norm_one] at hi
    calc ‖u i‖ ≤ ‖d i‖ * ‖u i‖ * ‖u i‖ := le_mul_of_one_le_left (norm_nonneg _) hi
      _ = 1 * ‖d i‖ * ‖u i‖ ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (d j)) (mem_univ i)
  calc E * ∑ i, ‖u i‖
      ≤ E * ∑ i, (Fintype.card κ : ℝ) * (∑ j, ‖d j‖) * ‖u i‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ he i) hE
    _ = _ := by rw [← Finset.mul_sum]; ring

include htr hb in
/-- **Coordinates at the scale `ℓ⁻³` are the trace pairing with a field of `|·|_(-3)`**: for `w`
with `‖w(x)‖ ≤ E ℓ(x)⁻³`, `c(δ) ⬝ w = ∑_l τ (δ_l J_l)` for a field `J` with
`|J|_(-3) ≤ #κ (∑_c ‖coord_c‖) E ∑_c ‖b_c‖²`. -/
theorem exists_sum_trace_mul_eq_dotProduct_and_norm_le [FiniteDimensional ℂ A] {P : Type*}
    [Finite P] {n L k : ℕ} [NeZero n] [NeZero L] {Ω : ℕ → Finset (ι → ZMod n)}
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) P A) (w : ((ι → ZMod n) × ι) × κ → ℂ)
    {E : ℝ} (hE : 0 ≤ E)
    (hw : ∀ x : (ι → ZMod n) × ι, ‖euclideanField w x‖ ≤ E * (layerScale L k Ω x.1 ^ 3)⁻¹) :
    ∃ J : ScaledSup (ScaledSupData.ofScale
        (fun l : LatticeLink (ι → ZMod n) ι ↦ layerScale L k Ω l.site)
        (fun l ↦ layerScale_pos (k := k) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
        (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0 :
          ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) Empty A),
      (∀ δ : ScaledSup S, ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (ScaledSup.toFun δ l * ScaledSup.toFun J l) =
          (fun r : ((ι → ZMod n) × ι) × κ ↦
            b.ofSelfAdjoint.repr (ScaledSup.toFun δ ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ w) ∧
      ‖J‖ ≤ Fintype.card κ * ((∑ c', ‖LinearMap.toContinuousLinearMap
        (b.ofSelfAdjoint.coord c')‖) * E) * ∑ c, ‖(b c : A)‖ ^ 2 :=
  exists_sum_trace_mul_eq_dotProduct_and_norm_le_of_dual
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun i ↦ (b i : A))
    (fun i ↦ LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord i))
    (fun i x ↦ by
      have ht := trace_mul_eq_sum_repr_mul_repr b τ htr hb x (b.ofSelfAdjoint i)
      simp only [Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, mem_univ, ite_true] at ht
      rw [Module.Basis.ofSelfAdjoint_apply] at ht
      exact ht)
    (fun i ↦ by
      rw [← Module.Basis.ofSelfAdjoint_apply]
      exact (b.ofSelfAdjoint.repr_self_apply i i).trans (ite_eq_left rfl)) S w hE hw


include htr hb in
/-- **The form of `Δ'` is the trace pairing with an operator of norm `O(α)` into `|·|_(-3)`**
(T. Bałaban, CMP 99 (1985), 389, (3.10)): on a separated geometry at `ϱ ≥ 4 L`, at a background
with `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²` and for a space `S` whose weight is at least `ℓ`,
`c(δ) ⬝ Δ' c(x) = ∑_l τ (δ_l (𝔈 x)_l)` with `|𝔈 x|_(-3) ≤ α C_E ‖x‖`, `C_E` depending on `d`,
`L` and `b` only. -/
theorem exists_sum_trace_mul_hessianCurlDefect_and_norm_le [FiniteDimensional ℂ A] {P : Type*}
    [Fintype P] {n L k : ℕ} [NeZero n] [NeZero L] {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (W : LatticeLink (ι → ZMod n) ι → unitary A) {α : ℝ} (hα : 0 ≤ α)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L k Ω p.site ^ 2)
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) P A)
    (hS : ∀ l, layerScale L k Ω l.site ≤ S.weight l) :
    ∃ 𝔈 : ScaledSup S →ₗ[ℂ] ScaledSup (ScaledSupData.ofScale
        (fun l : LatticeLink (ι → ZMod n) ι ↦ layerScale L k Ω l.site)
        (fun l ↦ layerScale_pos (k := k) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
        (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0 :
          ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) Empty A),
      (∀ δ x : ScaledSup S, ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (ScaledSup.toFun δ l * ScaledSup.toFun (𝔈 x) l) =
          (fun r : ((ι → ZMod n) × ι) × κ ↦
            b.ofSelfAdjoint.repr (ScaledSup.toFun δ ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
          (hessianCurlDefect b τ htr hb W *ᵥ fun r ↦
            b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2)) ∧
      ∀ x : ScaledSup S, ‖𝔈 x‖ ≤ α * ((∑ c', ‖LinearMap.toContinuousLinearMap
        (b.ofSelfAdjoint.coord c')‖) ^ 2 * Fintype.card κ * (L * (√(Fintype.card κ) *
          (4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
            (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
              2 ^ Fintype.card ι)))))) * ∑ c, ‖(b c : A)‖ ^ 2) * ‖x‖ := by
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  obtain ⟨cL, hcL⟩ : ∃ cL : ScaledSup S →ₗ[ℂ] (((ι → ZMod n) × ι) × κ → ℂ), ∀ x,
      cL x = fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2 :=
    ⟨{ toFun := fun x r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2
       map_add' := fun x y ↦ funext fun r ↦ by
         simp only [ScaledSup.toFun_add, Pi.add_apply, map_add, Finsupp.add_apply]
       map_smul' := fun c x ↦ funext fun r ↦ by
         simp only [ScaledSup.toFun_smul, Pi.smul_apply, map_smul, Finsupp.smul_apply,
           RingHom.id_apply] }, fun _ ↦ rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ScaledSup S →ₗ[ℂ] ScaledSup S →ₗ[ℂ] ℂ, ∀ δ x,
      ξ δ x = cL δ ⬝ᵥ (hessianCurlDefect b τ htr hb W *ᵥ cL x) :=
    ⟨LinearMap.mk₂ ℂ (fun δ x ↦ cL δ ⬝ᵥ (hessianCurlDefect b τ htr hb W *ᵥ cL x))
      (fun m₁ m₂ n ↦ by simp only [map_add, add_dotProduct])
      (fun c m n ↦ by simp only [map_smul, smul_dotProduct, smul_eq_mul])
      (fun m n₁ n₂ ↦ by simp only [map_add, mulVec_add, dotProduct_add])
      (fun c m n ↦ by simp only [map_smul, mulVec_smul, dotProduct_smul, smul_eq_mul]),
      fun _ _ ↦ rfl⟩
  have hΞ : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ v) x‖ ≤
        4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * α *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι))) / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι //
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
            y.1 x.1 : ℝ) ≤ 2 * layerScale L k Ω x.1}, ‖euclideanField v y.1‖ :=
    fun v x ↦ norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette L k Ω b τ htr hb W
      hα hL1 hΩ hsep hϱ le_rfl hW v x
  have he : (0 : ℝ) ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * α *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))) := by positivity
  obtain ⟨𝔈, h1, h2⟩ := exists_sum_trace_mul_eq_and_norm_le_of_supForm b τ htr hb hΩ hsep
    (R := 2) (by norm_num) (by linarith) he (hessianCurlDefect b τ htr hb W)
    (fun p q ↦ (isSymm_hessianCurlDefect b τ htr hb W).apply p q) hΞ S hS ξ
    (fun δ x ↦ by rw [hξ, hcL, hcL])
  refine ⟨𝔈, fun δ x ↦ by rw [h1, hξ, hcL, hcL], fun x ↦ (h2 x).trans_eq (by ring)⟩


include htr hb in
/-- **The weak equation on the Landau gauge** (T. Bałaban, CMP 99 (1985), 75, (1.58), with
CMP 99 (1985), 389, (3.10), (3.119)): for `P(Z, Z′) = c(Z) ⬝ Δ_π c(Z′)` at a real averaging and
`x`, `δ` with `R D⋆ c(x) = R D⋆ c(δ) = 0`, if `J` and `E` represent `c(δ) ⬝ ½ Cᴴ C c(x)` and
`c(δ) ⬝ Δ' c(x)` in the trace pairing, then `½ (P(x, δ) + P(δ, x)) = ⟨δ, J + E⟩`. -/
theorem half_mul_add_eq_sum_trace_mul_of_landau [FiniteDimensional ℂ A] {P' : Type*} [Finite P']
    {n : ℕ} [NeZero n] (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ' : Q'.map (starRingEnd ℂ) = Q')
    (a : ℝ) {S : ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) P' A}
    {Y : ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) Empty A}
    (P : (LatticeLink (ι → ZMod n) ι → A) →L[ℂ] (LatticeLink (ι → ZMod n) ι → A) →L[ℂ] ℂ)
    (hP : ∀ Z Z', P Z Z' = (fun r : ((ι → ZMod n) × ι) × κ ↦
        b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
      (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ
        fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2))
    {x δ : ScaledSup S}
    (hx : multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *ᵥ
      (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ *ᵥ
        fun r : ((ι → ZMod n) × ι) × κ ↦
          b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2) = 0)
    (hδ : multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *ᵥ
      (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ *ᵥ
        fun r : ((ι → ZMod n) × ι) × κ ↦
          b.ofSelfAdjoint.repr (ScaledSup.toFun δ ⟨r.1.1, r.1.2⟩) r.2) = 0)
    {J E : ScaledSup Y}
    (hJ : ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (ScaledSup.toFun δ l * ScaledSup.toFun J l) =
      (fun r : ((ι → ZMod n) × ι) × κ ↦
        b.ofSelfAdjoint.repr (ScaledSup.toFun δ ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
        fun r : ((ι → ZMod n) × ι) × κ ↦
          b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2))
    (hE : ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (ScaledSup.toFun δ l * ScaledSup.toFun E l) =
      (fun r : ((ι → ZMod n) × ι) × κ ↦
        b.ofSelfAdjoint.repr (ScaledSup.toFun δ ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
      (hessianCurlDefect b τ htr hb W *ᵥ fun r : ((ι → ZMod n) × ι) × κ ↦
        b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2)) :
    (1 / 2 : ℂ) * (P (ScaledSup.toFun x) (ScaledSup.toFun δ) +
      P (ScaledSup.toFun δ) (ScaledSup.toFun x)) =
      ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (ScaledSup.toFun δ l * ScaledSup.toFun (J + E) l) := by
  let _ : Fintype P' := Fintype.ofFinite P'
  have hsw : ∀ u w : ((ι → ZMod n) × ι) × κ → ℂ,
      u ⬝ᵥ (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ w) =
        w ⬝ᵥ (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ u) := fun u w ↦ by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose,
      (isSymm_gaugeComplementHessian L k Ω b τ htr hb W hQ' a).eq]
  rw [hP, hP, hsw (fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2),
    dotProduct_gaugeComplementHessian_mulVec_eq_add_of_landau b τ htr hb L k Ω W hQ' a hδ hx,
    ← hJ, ← hE, ScaledSup.toFun_add]
  simp only [Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib]
  ring

/-- **The absorption of the curl term** (T. Bałaban, CMP 99 (1985), 75, (1.62)): if `B₀, X ≥ 0`,
`X ≤ B₀ (B + 2 α₀ + d (36 α₂ X + 50 α₂³ + 10 α₂ α₀))`, `B ≤ β₁ + C₂ α₂²`, `36 d B₀ α₂ ≤ 1/2` and
`50 d α₂ ≤ 1`, then `X ≤ B₀ (4 α₀ + 2 β₁ + 2 (1 + C₂) α₂² + 20 d α₀ α₂)`. -/
theorem le_of_le_mul_add_curlBound {X B₀ Bv d α₀ α₂ β₁ C₂ : ℝ}
    (hX : X ≤ B₀ * (Bv + (2 * α₀ + d * (36 * α₂ * X + 50 * α₂ ^ 3 + 10 * α₂ * α₀))))
    (hX0 : 0 ≤ X) (hB₀ : 0 ≤ B₀) (hBv : Bv ≤ β₁ + C₂ * α₂ ^ 2)
    (h36 : 36 * d * B₀ * α₂ ≤ 1 / 2) (h50 : 50 * d * α₂ ≤ 1) :
    X ≤ B₀ * (4 * α₀ + 2 * β₁ + 2 * (1 + C₂) * α₂ ^ 2 + 20 * d * α₀ * α₂) := by
  have h1 : 36 * d * B₀ * α₂ * X ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right h36 hX0
  have h2 : B₀ * Bv ≤ B₀ * (β₁ + C₂ * α₂ ^ 2) := mul_le_mul_of_nonneg_left hBv hB₀
  have h3 : 50 * d * α₂ * (B₀ * α₂ ^ 2) ≤ 1 * (B₀ * α₂ ^ 2) :=
    mul_le_mul_of_nonneg_right h50 (mul_nonneg hB₀ (sq_nonneg α₂))
  linarith only [hX, h1, h2, h3]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

include htr hb in
open scoped Matrix.Norms.L2Operator in
/-- **The a priori bound of the Landau gauge at the rows** (T. Bałaban, CMP 99 (1985), 75,
Proposition 3, (1.58)–(1.62), with the current part of CMP 102 (1985), 277, (99); in the norms
(43) and (115) of CMP 102; REDUCTION of Proposition 3 to the curl bound `E` of (1.55) and the datum
bound `B` of (1.56)): there are `B₀ ≥ 0` and thresholds, chosen before the volume, such that at
every background of the class (14) at `0 ≤ α ≤ α_*`, every field `A` with `G A = (v, 0)`
(`Q c(A) = v`, `R D⋆ c(A) = 0`), `m_c^{-d} |v(c)| ≤ B` and `|½ Cᴴ C c(A)| ≤ E ℓ⁻³` has
`‖A‖ ≤ B₀ (B + E)`. Proof: `A - H₁ v = 𝔊 (J + 𝔈 A - Ξ A)` (`sub_eq_apply_sub_of_nondegenerate`,
the lift `H₁ v` of `exists_constrainedMinimizer_lift_of_rows`, the operator `𝔊` of (111), the
weak equation `half_mul_add_eq_sum_trace_mul_of_landau`), the bound of `𝔊`, and the absorption of
`𝔈 A` (`exists_sum_trace_mul_hessianCurlDefect_and_norm_le`) and `Ξ A`, both `O(α) ‖A‖`. -/
theorem exists_norm_le_of_curlCurl_le_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ B₀ αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ B₀ ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
          (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
          let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
            ScaledSup.equiv S
          ∀ G : ScaledSup S →L[ℂ]
              (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ) ×
                ({x : (ι → ZMod (towerSize L N K)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ),
            (∀ x, G x = (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2,
              (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)) →
          ∀ (A' : ScaledSup S)
            (v : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ)
            (Bv E : ℝ), G A' = (v, 0) → 0 ≤ Bv →
            (∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖ ≤ Bv) → 0 ≤ E →
            (∀ x : (ι → ZMod (towerSize L N K)) × ι,
              ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
                ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
                  covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
                fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                  b.ofSelfAdjoint.repr (T A' ⟨r.1.1, r.1.2⟩) r.2) x‖ ≤
                E * (layerScale L K Ω x.1 ^ 3)⁻¹) →
            ‖A'‖ ≤ B₀ * (Bv + E) := by
  obtain ⟨K₁, αs₁, ϱs₁, νs₁, hK₁, hαs₁, H1⟩ := exists_constrainedMinimizer_lift_of_rows b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨C₀, αs₂, ϱs₂, νs₂, hC₀, hαs₂, H2⟩ :=
    exists_norm_le_of_forall_mem_ker_and_forall_apply_eq_of_rows b τ htr hb (ι := ι) (κ := κ) hL
      ha proj hproj
  obtain ⟨αs₃, ϱs₃, νs₃, hαs₃, H3⟩ := exists_forall_mem_ker_and_forall_apply_eq_of_rows b τ htr
    hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨αs₄, ϱs₄, νs₄, hαs₄, H4⟩ := exists_eq_zero_of_forall_apply_eq_zero_of_rows b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨K₀, αs₅, ϱs₅, νs₅, hK₀, hαs₅, H5⟩ := exists_currentSecondJet_trace_and_norm_le_of_rows b
    τ htr hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ,
      Cb = ∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖ := ⟨_, rfl⟩
  have hCb0 : 0 ≤ Cb := hCb ▸ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  obtain ⟨CE, hCE⟩ : ∃ CE : ℝ, CE = Cb ^ 2 * Fintype.card κ * (L * (√(Fintype.card κ) *
      (4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) *
        (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
          2 ^ Fintype.card ι)))))) * ∑ c, ‖(b c : A)‖ ^ 2 := ⟨_, rfl⟩
  have hCE0 : 0 ≤ CE := by rw [hCE]; positivity
  obtain ⟨CJ, hCJ⟩ : ∃ CJ : ℝ, CJ = Fintype.card κ * Cb * ∑ c, ‖(b c : A)‖ ^ 2 := ⟨_, rfl⟩
  have hCJ0 : 0 ≤ CJ := by rw [hCJ]; positivity
  have hd0 : 0 < 4 * (C₀ * (CE + K₀)) + 1 := by positivity
  refine ⟨2 * K₁ + 4 * C₀ * CJ, min (min αs₁ αs₂) (min (min αs₃ αs₄) (min αs₅
      (1 / (4 * (C₀ * (CE + K₀)) + 1)))),
    max (max ϱs₁ ϱs₂) (max (max ϱs₃ ϱs₄) (max ϱs₅ (4 * (L : ℝ)))),
    max (max νs₁ νs₂) (max (max νs₃ νs₄) νs₅), by positivity,
    lt_min (lt_min hαs₁ hαs₂) (lt_min (lt_min hαs₃ hαs₄) (lt_min hαs₅ (div_pos one_pos hd0))),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro P hP T G hG A' v Bv E hGA hBv hv hE hcurl
  simp only [le_min_iff] at hαα
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨hα₁, hα₂⟩, ⟨hα₃, hα₄⟩, hα₅, hα₀⟩ := hαα
  obtain ⟨⟨hϱ₁, hϱ₂⟩, ⟨hϱ₃, hϱ₄⟩, hϱ₅, hϱL⟩ := hϱ
  obtain ⟨⟨hN₁, hN₂⟩, ⟨hN₃, hN₄⟩, hN₅⟩ := hN
  have hL1 : 1 ≤ L := by omega
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) hL1 hα (fun _ _ ↦ le_rfl) hW
  have hSw : ∀ l, layerScale L K Ω l.site ≤ S.weight l := fun l ↦ by
    rw [hS]
    exact layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l
  have hQ'r : Q'.map (starRingEnd ℂ) = Q' := by
    subst hQ'
    exact map_starRingEnd_cellKernelMatrix_gaugeAverageKernel b τᵣ
      (fun x y ↦ congrArg Complex.re (htr x y)) hb contourFamily K Ω W
  -- the lift, the operator of (111), its bound, nondegeneracy, the current and `Δ'` parts
  obtain ⟨HB, hHB1, hHB2, hHB3⟩ := H1 N K Mc hN₁ ϱ Ω hΩ hϱ₁ W α hα hα₁ hW Qb hQb Wb hWb Q' hQ'
    D hD Rℓ hRℓ H₀ hH₀ S hS P hP G hG v Bv hBv hv
  obtain ⟨𝔊, h𝔊K, h𝔊⟩ := H3 N K Mc hN₃ ϱ Ω hΩ hϱ₃ W α hα hα₃ hW Qb hQb Wb hWb Q' hQ' D hD Rℓ
    hRℓ H₀ hH₀ S hS P hP G hG
  have h𝔊n := H2 N K Mc hN₂ ϱ Ω hΩ hϱ₂ W α hα hα₂ hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀
    S hS P hP G hG 𝔊 h𝔊K h𝔊
  have hnd := H4 N K Mc hN₄ ϱ Ω hΩ hϱ₄ W α hα hα₄ hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀
    S hS P hP G hG
  obtain ⟨Ξs, hΞ1, hΞ2⟩ := H5 N K Mc hN₅ ϱ Ω hΩ hϱ₅ W α hα hα₅ hW Qb hQb Wb hWb Q' hQ' D hD Rℓ
    hRℓ H₀ hH₀ S hS
  obtain ⟨𝔈, hE1, hE2⟩ := exists_sum_trace_mul_hessianCurlDefect_and_norm_le b τ htr hb
    hΩ.isMultiscaleGeometry.nested hΩ.separated_of_one_le hϱL W hα hWp S hSw
  obtain ⟨J, hJ1, hJ2⟩ := exists_sum_trace_mul_eq_dotProduct_and_norm_le b τ htr hb (k := K)
    (Ω := Ω) S _ hE hcurl
  -- the form `β` of (99) and the trace pairing
  let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
    structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
  let Act := weightedWilsonActionC (Pi.single · 1)
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
  let H := retainedLift S b (retainedBonds L N K Ω) H₀
  let β : ScaledSup S → ScaledSup S → ℂ := fun δ x ↦ (1 / 2 : ℂ) * (P (T x) (T δ) +
    P (T δ) (T x) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
      fderiv ℂ (fderiv ℂ Φ) 0 δ x))))
  obtain ⟨p, hp⟩ : ∃ p : ScaledSup S → type_of% J → ℂ, ∀ δ w, p δ w =
      ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (ScaledSup.toFun δ l * ScaledSup.toFun w l) := ⟨_, fun _ _ ↦ rfl⟩
  have hpsub : ∀ δ w w', p δ (w - w') = p δ w - p δ w' := fun δ w w' ↦ by
    simp only [hp, ScaledSup.toFun_sub, Pi.sub_apply, mul_sub, map_sub, Finset.sum_sub_distrib]
  have hp0 : ∀ δ, p δ 0 = 0 := fun δ ↦ by
    simp only [hp, ScaledSup.toFun_zero, Pi.zero_apply, mul_zero, map_zero, Finset.sum_const_zero]
  have hβeq : ∀ δ x, β δ x = (1 / 2 : ℂ) * (P (ScaledSup.toFun x) (ScaledSup.toFun δ) +
      P (ScaledSup.toFun δ) (ScaledSup.toFun x)) - p δ (Ξs x) := fun δ x ↦ by
    rw [hp, hΞ1 δ x]
    simp only [β, Φ, Act, H, T, ContinuousLinearEquiv.coe_coe, ScaledSup.equiv_apply]
    ring
  have hβsub : ∀ δ x y, β δ (x - y) = β δ x - β δ y := fun δ x y ↦ by
    simp only [hβeq, ScaledSup.toFun_sub, map_sub, _root_.sub_apply, hpsub]
    ring
  -- the weak equation on `ker G`
  have hland : ∀ x : ScaledSup S, (G x).2 = 0 →
      multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a *ᵥ
        (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ *ᵥ
          fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2) = 0 := fun x hx ↦ by
    rw [hG] at hx
    rw [← hRℓ, ← hD, mulVec_mulVec]
    exact hx
  have hweak : ∀ δ, G δ = 0 → β δ A' = p δ (J + 𝔈 A' - Ξs A') := fun δ hδ ↦ by
    rw [hβeq, half_mul_add_eq_sum_trace_mul_of_landau b τ htr hb L K Ω W hQ'r a P hP
      (hland A' (congrArg Prod.snd hGA)) (hland δ (congrArg Prod.snd hδ)) (hJ1 δ) (hE1 δ A')]
    simp only [hp, ScaledSup.toFun_sub, ScaledSup.toFun_add, Pi.sub_apply, Pi.add_apply, mul_sub,
      map_sub, Finset.sum_sub_distrib]
  -- the bound and the absorption
  have hJ2' : ‖J‖ ≤ CJ * E := hJ2.trans_eq (by subst hCJ hCb; ring)
  have hE2' : ‖𝔈 A'‖ ≤ α * CE * ‖A'‖ := (hE2 A').trans_eq (by subst hCE hCb; ring)
  have hJb : ‖J + 𝔈 A' - Ξs A' - 0‖ ≤ CJ * E + α * (CE + K₀) * ‖A'‖ := by
    rw [sub_zero]
    calc ‖J + 𝔈 A' - Ξs A'‖ ≤ ‖J + 𝔈 A'‖ + ‖Ξs A'‖ := norm_sub_le _ _
      _ ≤ ‖J‖ + ‖𝔈 A'‖ + ‖Ξs A'‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ CJ * E + α * CE * ‖A'‖ + α * K₀ * ‖A'‖ := add_le_add (add_le_add hJ2' hE2') (hΞ2 A')
      _ = CJ * E + α * (CE + K₀) * ‖A'‖ := by ring
  have hc : 2 * C₀ * (α * (CE + K₀)) ≤ 1 / 2 := by
    have h1 : α * (4 * (C₀ * (CE + K₀)) + 1) ≤ 1 := (le_div_iff₀ hd0).1 hα₀
    linarith only [h1, hα]
  have hfin := norm_le_two_mul_add_of_nondegenerate (G := G.toLinearMap.toAddMonoidHom) (β := β)
    (p := p) (𝔊 := ⇑𝔊) hβsub hpsub (fun x hx hx' ↦ hnd x hx hx') h𝔊K
    (fun δ hδ w ↦ (h𝔊 δ hδ w).trans (hp δ w).symm) (C := 2 * C₀) (by positivity) h𝔊n
    (A := A') (h := HB) (J := J + 𝔈 A' - Ξs A') (g := 0) (hGA.trans hHB1.symm) hweak
    (fun δ hδ ↦ (hHB2 δ hδ).trans (hp0 δ).symm) (y₀ := CJ * E) (c := α * (CE + K₀)) hJb hc
  have h2 : 0 ≤ K₁ * E := mul_nonneg hK₁ hE
  have h3 : 0 ≤ C₀ * CJ * Bv := mul_nonneg (mul_nonneg hC₀ hCJ0) hBv
  linarith only [hfin, hHB3, h2, h3]

section Colour

open Function

variable {η : Type*} [DecidableEq η] {𝔤 : Submodule ℝ A}

local notation "τ₀" t:arg => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass t : A →L[ℂ] ℂ))

/-- A uniform scaled estimate and its nonlinear absorption, with the colour basis
chosen before the constants. The bond constraint uses all level rows. Only the
corner rows of the scalar average are required to preserve the trace annihilator. -/
theorem exists_norm_le_of_curlBound_of_colour (b : Module.Basis κ ℝ 𝔤)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', (τ₀ τ) ((b c : A) * b c') = if c = c' then 1 else 0)
    [Finite η] (B : Module.Basis η ℝ (selfAdjoint A))
    (hB : ∀ i j, (τ₀ τ) ((B i : A) * B j) = if i = j then 1 else 0)
    [Nonempty ι] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B₀ αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ B₀ ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      ∀ hW : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)),
      (∀ i Y, (∀ l, (Y l : A) ∈ 𝔤) → ∀ c,
        (towerBlockSumAverage contourFamily W i Y c : A) ∈ 𝔤) →
      (∀ c, layerCorner L K Ω c = c → ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
        (∀ x, ∀ y ∈ 𝔤, (τ₀ τ) (y * (ω x : A)) = 0) → ∀ y ∈ 𝔤, (τ₀ τ) (y *
          (towerGaugeAverage contourFamily W (K - layer K Ω c) ω
            (towerIndex L N K (K - layer K Ω c) c) : A)) = 0) →
      let U := fun l ↦
        LinearMap.toEuclideanUnitary (LinearMap.restrict (Unitary.conjRep ℝ A (W l)) (hW l)) b
          (Unitary.transpose_toMatrix_restrict_conjRep_mul_self
            (τ := τ₀ τ) (fun x y ↦ congrArg Complex.re (htr x y)) hb (hW l))
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦
        (((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          (τ₀ τ) ((b r.2 : A) * (towerBlockSumAverage contourFamily W (K - r.1.1.1.1)
            (Pi.single ⟨p.1.1, p.1.2⟩ (Submodule.inclusion h𝔤 (b p.2)))
            ⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩ : A)) : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = Matrix.of (fun r p ↦ if layerCorner L K Ω r.1 = r.1 then
        ((L : ℂ) ^ (Fintype.card ι * layer K Ω r.1)) *
          ((τ₀ τ) ((b r.2 : A) * (towerGaugeAverage contourFamily W (K - layer K Ω r.1)
            (Pi.single p.1 (Submodule.inclusion h𝔤 (b p.2)))
            (towerIndex L N K (K - layer K Ω r.1) r.1) : A)) : ℂ) else 0) →
      let X := ι → ZMod (towerSize L N K)
      let D := (torusDiffMatrix U).submatrix id
        (Subtype.val : {x : X × κ // x.1 ∈ (univ : Finset X)} → _)
      let R := multiscaleLandauProjection univ L K Ω U Q' a
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        ∀ (A' : ScaledSup S) (v : LevelBond (univ : Finset X) L K Ω × κ → ℂ) (Bv : ℝ),
        (∀ l, ScaledSup.toFun A' l ∈ Submodule.span ℂ (𝔤 : Set A)) →
        let u := fun r : (X × ι) × κ ↦ τ ((b r.2 : A) * ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩)
        Qb *ᵥ u = v → R *ᵥ (Dᴴ *ᵥ u) = 0 → 0 ≤ Bv →
        (∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖ ≤ Bv) →
        let C := covariantCurlMatrix (Pi.single · 1) U
        let J := euclideanField ((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ u)
        (∀ E : ℝ, 0 ≤ E → (∀ x : X × ι, ‖J x‖ ≤ E * (layerScale L K Ω x.1 ^ 3)⁻¹) →
          ‖A'‖ ≤ B₀ * (Bv + E)) ∧
        ∀ d α₀ α₂ β₁ C₂ : ℝ, 0 ≤ d → 0 ≤ α₀ → 0 ≤ α₂ → Bv ≤ β₁ + C₂ * α₂ ^ 2 →
        36 * d * B₀ * α₂ ≤ 1 / 2 → 50 * d * α₂ ≤ 1 →
        (∀ x : X × ι, ‖J x‖ ≤ (2 * α₀ + d * (36 * α₂ * ‖A'‖ + 50 * α₂ ^ 3 + 10 * α₂ * α₀)) *
          (layerScale L K Ω x.1 ^ 3)⁻¹) →
        ‖A'‖ ≤ B₀ * (4 * α₀ + 2 * β₁ + 2 * (1 + C₂) * α₂ ^ 2 + 20 * d * α₀ * α₂) := by
  let := Fintype.ofFinite η
  obtain ⟨B', e, hB', he⟩ := Submodule.exists_basis_extension_of_trace_mul
    (b := b) (B := B) (τ := τ₀ τ) h𝔤 hb hB
  let B₁ : Module.Basis η ℝ (selfAdjoint A) := B'
  let : Nonempty η := B₁.ofSelfAdjoint.index_nonempty
  have ht : ∀ x y, (τ₀ τ) (x * y) = (τ₀ τ) (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  obtain ⟨B₀, αs, ϱs, νs, hB₀, hαs, H⟩ :=
    exists_norm_le_of_curlCurl_le_of_rows B₁ τ htr hB' (ι := ι) hL ha
      (ContinuousLinearMap.id ℂ A) (fun _ _ _ ↦ rfl)
  obtain ⟨ϱ₀, ε, ν₀, hε, HP⟩ :=
    exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette B₁ τ htr hB' (ι := ι) hL ha
  refine ⟨B₀, min αs ε, max ϱs ϱ₀, max νs ν₀, hB₀, lt_min hαs hε, ?_⟩
  intro N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs' hreg hW hQ hperp U Qb hQb Q' hQ' X D R
    S hS A' v Bv hA u hQu hRu hBv hv C J
  obtain ⟨hN₁, hN₂⟩ := max_le_iff.mp hN
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.mp hϱ
  obtain ⟨hα₁, hα₂⟩ := le_min_iff.mp hαs'
  have hWp : ∀ p : LatticePlaquette X ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) (by omega) hα (fun _ _ ↦ le_rfl) hreg
  let V := selfAdjoint.adjointColour B₁ (τ₀ τ) ht hB'
  let Q₁ : Matrix (LevelBond (univ : Finset X) L K Ω × η) ((X × ι) × η) ℂ :=
    Matrix.of fun r p ↦
      (((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis B₁ K) (levelBasis B₁ (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
          (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)
  let Q₂ := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z V)
  let D₁ := (torusDiffMatrix (fun l ↦ V (W l))).submatrix id
    (Subtype.val : {x : X × η // x.1 ∈ (univ : Finset X)} → _)
  let R₁ := multiscaleLandauProjection univ L K Ω (fun l ↦ V (W l)) Q₂ a
  obtain ⟨hM, hK, -⟩ := HP N K hN₂ K Ω le_rfl hΩ.isMultiscaleGeometry ϱ hϱ₂
    hΩ.separated_of_one_le W
    (fun p ↦ (hWp p).trans (div_le_div_of_nonneg_right hα₂ (sq_nonneg _))) Q₁ rfl
  have hlink (l) := adjointColour_apply_single_of_inclusion b B₁ e he ht hb hB' (W l) (hW l)
  have hC := half_curl_mulVec_extend (U := U) (V := fun l ↦ V (W l)) e
    (fun l ↦ (hlink l).1) (fun l ↦ (hlink l).2.1) (fun l ↦ (hlink l).2.2) u
  have hr : (fun r : (X × ι) × η ↦
      B₁.ofSelfAdjoint.repr (ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩) r.2) =
      extend (fun p : (X × ι) × κ ↦ (p.1, e p.2)) u 0 := by
    have hi : Injective (fun p : (X × ι) × κ ↦ (p.1, e p.2)) :=
      injective_id.prodMap e.injective
    funext ⟨x, i⟩
    refine (congrFun (Module.Basis.ofSelfAdjoint_repr_eq_extend b τ (fun _ _ ↦ htr _ _)
      hb B₁ e he (hA ⟨x.1, x.2⟩)) i).trans ?_
    by_cases h : i ∈ Set.range e
    · obtain ⟨k, rfl⟩ := h
      exact (e.injective.extend_apply _ _ k).trans (hi.extend_apply u 0 (x, k)).symm
    · have h' : (x, i) ∉ Set.range (fun p : (X × ι) × κ ↦ (p.1, e p.2)) :=
        fun ⟨p, hp⟩ ↦ h ⟨p.2, congrArg Prod.snd hp⟩
      simp only [extend_apply' _ _ _ h, extend_apply' _ _ _ h', Pi.zero_apply]
  let j := fun r : LevelBond univ L K Ω × κ ↦ (r.1, e r.2)
  have hj : Injective j := injective_id.prodMap e.injective
  obtain ⟨P, hP⟩ := exists_clm_bilinear_eq_dotProduct_mulVec
    (LinearMap.pi fun r : (X × ι) × η ↦
      (Finsupp.lapply r.2 ∘ₗ (B₁.ofSelfAdjoint.repr : A →ₗ[ℂ] η →₀ ℂ)) ∘ₗ
        LinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink X ι ↦ A) ⟨r.1.1, r.1.2⟩)
    (gaugeComplementHessian L K Ω B₁ τ htr hB' W Q₂ a)
  obtain ⟨G, hG⟩ := exists_clm_apply_eq_mulVec_prod_mulVec B₁ S Q₁ (R₁ * D₁ᴴ)
  have hGA : G A' = (extend j v 0, 0) := by
    rw [hG, hr, ← mulVec_mulVec]
    refine Prod.ext ?_ ?_
    · exact (towerLevelLineSum_mulVec_extend b B₁ e he ht hB' h𝔤 hQ Qb hQb Q₁ rfl u).trans
        (congrArg (fun w : LevelBond univ L K Ω × κ → ℂ ↦ extend j w 0) hQu)
    · exact landau_towerGaugeAverage_of_inclusion b B₁ e he ht hb hB'
        isContourChoice_contourFamily hΩ.isMultiscaleGeometry le_rfl hperp h𝔤 hQ' hW univ
        (fun _ _ ↦ mem_univ _) u hM hK hRu
  have hv' : ∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      ‖extend j v 0 c‖ ≤ Bv := by
    intro c
    by_cases hc : c ∈ Set.range j
    · obtain ⟨p, rfl⟩ := hc
      rw [hj.extend_apply]
      exact hv p
    · rw [extend_apply' _ _ _ hc, Pi.zero_apply, norm_zero, mul_zero]
      exact hBv
  have hlin : ∀ E : ℝ, 0 ≤ E → (∀ x : X × ι, ‖J x‖ ≤ E * (layerScale L K Ω x.1 ^ 3)⁻¹) →
      ‖A'‖ ≤ B₀ * (Bv + E) := by
    intro E hE hc
    apply H N K Mc hN₁ ϱ Ω hΩ hϱ₁ W α hα hα₁ hreg Q₁ rfl _ rfl Q₂ rfl D₁ rfl R₁ rfl _ rfl S
      hS P hP G hG A' _ Bv E hGA hBv hv' hE
    intro x
    simp only [ContinuousLinearEquiv.coe_coe, ScaledSup.equiv_apply]
    rw [hr, hC, norm_euclideanField_extend]
    exact hc x
  refine ⟨hlin, ?_⟩
  intro d α₀ α₂ β₁ C₂ hd hα₀ hα₂ hβ h36 h50 hc
  have hE : 0 ≤ 2 * α₀ + d * (36 * α₂ * ‖A'‖ + 50 * α₂ ^ 3 + 10 * α₂ * α₀) := by positivity
  exact le_of_le_mul_add_curlBound (hlin _ hE hc) (norm_nonneg _) hB₀ hβ h36 h50

end Colour

include htr hb in
open scoped Matrix.Norms.L2Operator in
/-- **The a priori estimate of the Landau gauge at the rows** (T. Bałaban, CMP 99 (1985), 75,
Proposition 3, (1.55)–(1.62), in the norms (43), (115) of CMP 102 (1985), 277; REDUCTION to the
curl bound (1.55) for the coordinates `c(A)` and to the datum bound (1.56)): with the constants of
`exists_norm_le_of_curlCurl_le_of_rows`, if `m_c^{-d} |v(c)| ≤ B ≤ β₁ + C₂ α₂²`,
`|½ Cᴴ C c(A)| ≤ (2 α₀ + d (36 α₂ ‖A‖ + 50 α₂³ + 10 α₂ α₀)) ℓ⁻³`, `36 d B₀ α₂ ≤ 1/2` and
`50 d α₂ ≤ 1`, then `‖A‖ ≤ B₀ (4 α₀ + 2 β₁ + 2 (1 + C₂) α₂² + 20 d α₀ α₂)`. The curl bound is
(1.55) (`norm_curlAdjointCurl_le_of_mem_domainRegularSet`, `d L³` in the place of `d`) in the
coordinates of `b`; the datum bound is (1.56) for `v = Q c(A)`. -/
theorem exists_norm_le_of_curlBound_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ B₀ αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ B₀ ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
          (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
          let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
            ScaledSup.equiv S
          ∀ G : ScaledSup S →L[ℂ]
              (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ) ×
                ({x : (ι → ZMod (towerSize L N K)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ),
            (∀ x, G x = (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2,
              (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)) →
          ∀ (A' : ScaledSup S)
            (v : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ)
            (Bv : ℝ), G A' = (v, 0) → 0 ≤ Bv →
            (∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖ ≤ Bv) →
            ∀ d α₀ α₂ β₁ C₂ : ℝ, 0 ≤ d → 0 ≤ α₀ → 0 ≤ α₂ → Bv ≤ β₁ + C₂ * α₂ ^ 2 →
            36 * d * B₀ * α₂ ≤ 1 / 2 → 50 * d * α₂ ≤ 1 →
            (∀ x : (ι → ZMod (towerSize L N K)) × ι,
              ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
                ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
                  covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ
                fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                  b.ofSelfAdjoint.repr (T A' ⟨r.1.1, r.1.2⟩) r.2) x‖ ≤
                (2 * α₀ + d * (36 * α₂ * ‖A'‖ + 50 * α₂ ^ 3 + 10 * α₂ * α₀)) *
                  (layerScale L K Ω x.1 ^ 3)⁻¹) →
            ‖A'‖ ≤ B₀ * (4 * α₀ + 2 * β₁ + 2 * (1 + C₂) * α₂ ^ 2 + 20 * d * α₀ * α₂) := by
  clear hproj proj
  have ht : ∀ x y, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hc (i : κ) (z : A) : b.ofSelfAdjoint.repr z i = τ ((b i : A) * z) := by
    rw [htr]
    have h := trace_mul_eq_sum_repr_mul_repr b τ htr hb z (b.ofSelfAdjoint i)
    simp only [Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, mem_univ, ite_true] at h
    rw [Module.Basis.ofSelfAdjoint_apply] at h
    exact h.symm
  obtain ⟨B₀, αs, ϱs, νs, hB₀, hαs, H⟩ := exists_norm_le_of_curlBound_of_colour
    (𝔤 := selfAdjoint.submodule ℝ A) b le_rfl τ htr hb b hb (ι := ι) hL ha
  refine ⟨B₀, αs, ϱs, νs, hB₀, hαs, ?_⟩
  intro N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb _ Q' hQ' D hD Rℓ hRℓ H₀ _ S hS
    P _ T G hG A' v Bv hGA hBv hv d α₀ α₂ β₁ C₂ hd hα₀ hα₂ hβ h36 h50 hcurl
  have h := H N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW
    (fun l ↦ Submodule.IsUnitaryConjInvariant.le_comap (W l))
    (fun i Y _ ↦ towerBlockSumAverage_mem_selfAdjoint contourFamily W i Y)
    (fun c _ ω hω ↦ trace_mul_towerGaugeAverage_eq_zero (F := contourFamily) (W := W) ht
      (i := K - layer K Ω c) (fun _ _ _ _ _ _ _ _ ↦ Submodule.IsUnitaryConjInvariant.le_comap _)
      hω (towerIndex L N K (K - layer K Ω c) c))
  have hq : Qb = Matrix.of (fun r p ↦
      (((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        τᵣ ((b r.2 : A) * (towerBlockSumAverage contourFamily W (K - r.1.1.1.1)
          (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2))
          ⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩ : A)) : ℝ) : ℂ)) := by
    ext r p
    simp only [hQb, of_apply, LinearMap.toMatrix_apply, levelBasis_repr_apply, levelBasis_apply,
      selfAdjoint.repr_eq_trace_mul b hb]
  have hq' : Q' = Matrix.of (fun r p ↦ if layerCorner L K Ω r.1 = r.1 then
      (L : ℂ) ^ (Fintype.card ι * layer K Ω r.1) *
        (τᵣ ((b r.2 : A) * (towerGaugeAverage contourFamily W (K - layer K Ω r.1)
          (Pi.single p.1 (b p.2)) (towerIndex L N K (K - layer K Ω r.1) r.1) : A)) : ℂ)
      else 0) := by
    ext r p
    rw [hQ', of_apply]
    split_ifs with hr
    · exact cellKernelMatrix_gaugeAverageKernel_apply_corner b ht hb isContourChoice_contourFamily
        hΩ.isMultiscaleGeometry le_rfl W r p hr
    · by_contra hn
      have hcp := cellKernelMatrix_apply_ne_zero hn
      apply hr
      rw [← hcp]
      exact layerCorner_layerCorner (NeZero.pos L) hΩ.isMultiscaleGeometry.nested
        hΩ.isMultiscaleGeometry.block _
  have hA (l) : T A' l ∈ Submodule.span ℂ ((selfAdjoint.submodule ℝ A : Submodule ℝ A) : Set A) :=
    (Submodule.mem_span_complex_iff_of_selfAdjoint le_rfl).2 ⟨Subtype.prop _, Subtype.prop _⟩
  rw [hG, Prod.mk.injEq, hD, hRℓ, ← mulVec_mulVec] at hGA
  simp only [hc] at hGA hcurl
  exact (h Qb hq Q' hq' S hS A' v Bv hA hGA.1 hGA.2 hBv hv).2
    d α₀ α₂ β₁ C₂ hd hα₀ hα₂ hβ h36 h50 hcurl

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.dotProduct_gaugeComplementHessian_mulVec_eq_add_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.dotProduct_gaugeComplementHessian_mulVec_eq_add_of_landau

/-- info:
'LatticeGauge.Multiscale.exists_sum_trace_mul_eq_dotProduct_and_norm_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_sum_trace_mul_eq_dotProduct_and_norm_le

/-- info:
'LatticeGauge.Multiscale.exists_sum_trace_mul_hessianCurlDefect_and_norm_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_sum_trace_mul_hessianCurlDefect_and_norm_le

/-- info:
'LatticeGauge.Multiscale.half_mul_add_eq_sum_trace_mul_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.half_mul_add_eq_sum_trace_mul_of_landau

/-- info:
'LatticeGauge.Multiscale.exists_norm_le_of_curlCurl_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_le_of_curlCurl_le_of_rows

/-- info:
'LatticeGauge.Multiscale.le_of_le_mul_add_curlBound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.le_of_le_mul_add_curlBound

/-- info:
'LatticeGauge.Multiscale.exists_norm_le_of_curlBound_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_le_of_curlBound_of_rows
