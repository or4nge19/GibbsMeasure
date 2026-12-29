/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsSource
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsSolutionLift

/-!
# The bound (136) at the critical configuration of Proposition 6

T. Bałaban, CMP 102 (1985), 277, (115), (126)–(136), pp. 294–298, at the rows: the critical
configuration `A₁′ = A₁ + H₁ B` of Proposition 6 satisfies `Q A₁′ = B` and the Landau condition
`R D⋆ A₁′ = 0` (p. 297, after (127)); its coordinates obey the bounds (115) from the norm (43), and
(136) holds for it given (128).

## Main results

* `mulVec_eq_and_mulVec_mulVec_eq_zero_of_add_add_eq_zero`: the constraint of a fixed point of
  (116) shifted by `𝔄` is the constraint of `𝔄`.
* `norm_euclideanField_repr_toFun_le_of_covariantGradScaling`,
  `norm_euclideanField_torusDiffMatrix_repr_toFun_le`: the bounds (115) in coordinates.
* `exists_norm_covariantLaplacian_le_of_critical_of_datum`: (136) from (128), `R D⋆ A′ = 0`, the
  norm of `A′` and the datum `B`; `exists_norm_covariantLaplacian_le_of_critical_of_scale`: the same
  at the scale `ε₁` of Proposition 6.
* `exists_norm_covariantLaplacian_le_lift_of_rows`: Proposition 6 at `𝔄 = H₁ B` with the Landau
  condition and (136) at `A₁′`, a reduction to (128).
* `exists_norm_covariantLaplacian_le_lift_of_rows_curved_witness`: its premises jointly at a curved
  background with a nonzero datum.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

/-- **The constraint of a shifted fixed point of (116)**: if `G = (Qb c(·), R Dᴴ c(·))` kills the
range of `𝔊`, `A₁ + 𝔊 j + 𝔊 g = 0` and `G 𝔄 = (v, 0)`, then `Qb c(A₁ + 𝔄) = v` and
`R (Dᴴ c(A₁ + 𝔄)) = 0`. -/
theorem mulVec_eq_and_mulVec_mulVec_eq_zero_of_add_add_eq_zero {E Y FG F𝔊 R C C' P : Type*}
    [Fintype P] [Fintype C'] [AddCommGroup E] [AddCommGroup Y]
    [FunLike FG E ((R → ℂ) × (C → ℂ))] [AddMonoidHomClass FG E ((R → ℂ) × (C → ℂ))]
    [FunLike F𝔊 Y E] [AddMonoidHomClass F𝔊 Y E] (G : FG) (𝔊 : F𝔊) (c : E → P → ℂ)
    (Qb : Matrix R P ℂ) (Rℓ : Matrix C C' ℂ) (Dh : Matrix C' P ℂ)
    (hG : ∀ x, G x = (Qb *ᵥ c x, (Rℓ * Dh) *ᵥ c x)) (h𝔊 : ∀ w, G (𝔊 w) = 0) {A₁ 𝔄 : E}
    {j g : Y} (hA : A₁ + 𝔊 j + 𝔊 g = 0) {v : R → ℂ} (h𝔄 : G 𝔄 = (v, 0)) :
    Qb *ᵥ c (A₁ + 𝔄) = v ∧ Rℓ *ᵥ (Dh *ᵥ c (A₁ + 𝔄)) = 0 := by
  have hA₁ : A₁ = -𝔊 (j + g) := by
    rw [map_add]
    exact eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans hA)
  have h : G (A₁ + 𝔄) = (v, 0) := by
    rw [map_add, hA₁, map_neg, h𝔊, neg_zero, zero_add, h𝔄]
  rw [hG] at h
  refine ⟨congrArg Prod.fst h, ?_⟩
  rw [mulVec_mulVec]
  exact congrArg Prod.snd h

/-- `√(∑ᵢ ‖m v i‖²) ≤ √#X B` when `0 ≤ m`, `0 ≤ B` and `m ‖v i‖ ≤ B` for every `i`. -/
theorem sqrt_sum_norm_ofReal_mul_sq_le_of_le {X : Type*} [Fintype X] {m B : ℝ} (hm : 0 ≤ m)
    (hB : 0 ≤ B) {v : X → ℂ} (hv : ∀ i, m * ‖v i‖ ≤ B) :
    √(∑ i, ‖(m : ℂ) * v i‖ ^ 2) ≤ √(Fintype.card X) * B := by
  have hi : ∀ i, ‖(m : ℂ) * v i‖ ^ 2 ≤ B ^ 2 := fun i ↦ by
    rw [norm_mul, Complex.norm_of_nonneg hm]
    exact pow_le_pow_left₀ (mul_nonneg hm (norm_nonneg _)) (hv i) 2
  have h : ∑ i, ‖(m : ℂ) * v i‖ ^ 2 ≤ Fintype.card X * B ^ 2 := by
    calc ∑ i, ‖(m : ℂ) * v i‖ ^ 2 ≤ ∑ _i : X, B ^ 2 := Finset.sum_le_sum fun i _ ↦ hi i
      _ = Fintype.card X * B ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc √(∑ i, ‖(m : ℂ) * v i‖ ^ 2) ≤ √(Fintype.card X * B ^ 2) := Real.sqrt_le_sqrt h
    _ = √(Fintype.card X) * B := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB]

omit [DecidableEq κ] in
/-- **The value bound of (115) in coordinates, from the norm (43)**: for `Z` in the space of
`covariantGradScaling` at the weights `L^{j(l)}`, `L^{2 j(l)}`, the coordinates of `Z` in
`b.ofSelfAdjoint` have `‖c(Z)(y)‖ ≤ #κ C_b ‖Z‖ ℓ(y)⁻¹` (`layerScale_le_pow_linkLayer`). -/
theorem norm_euclideanField_repr_toFun_le_of_covariantGradScaling {A : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) {L n K : ℕ} [NeZero L]
    [NeZero n] (Ω : ℕ → Finset (ι → ZMod n)) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) (LatticeLink (ι → ZMod n) ι × ι) A)
    (hS : S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) W
      (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) K Ω d.1) ^ 2)
      (fun _ ↦ sq_nonneg _)) (Z : ScaledSup S) (y : (ι → ZMod n) × ι) :
    ‖euclideanField (fun r : ((ι → ZMod n) × ι) × κ ↦
        b.ofSelfAdjoint.repr (ScaledSup.toFun Z ⟨r.1.1, r.1.2⟩) r.2) y‖ ≤
      Fintype.card κ * (∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖) *
        ‖Z‖ * (layerScale L K Ω y.1)⁻¹ := by
  subst hS
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hℓ := layerScale_pos (k := K) (Ω := Ω) hL0 y.1
  have h1 := norm_euclideanField_ofSelfAdjoint_repr_le b
    (fun p : (ι → ZMod n) × ι ↦ ScaledSup.toFun Z ⟨p.1, p.2⟩) y
  have h2 : layerScale L K Ω y.1 * ‖ScaledSup.toFun Z ⟨y.1, y.2⟩‖ ≤ ‖Z‖ :=
    (mul_le_mul_of_nonneg_right (layerScale_le_pow_linkLayer hL0 K Ω ⟨y.1, y.2⟩)
      (norm_nonneg _)).trans (ScaledSup.weight_mul_norm_le Z ⟨y.1, y.2⟩)
  have h3 : ‖ScaledSup.toFun Z ⟨y.1, y.2⟩‖ ≤ ‖Z‖ * (layerScale L K Ω y.1)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hℓ, mul_comm]
    exact h2
  have hC : 0 ≤ (Fintype.card κ : ℝ) *
      ∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖ := by positivity
  exact h1.trans ((mul_le_mul_of_nonneg_left h3 hC).trans_eq (mul_assoc _ _ _).symm)

/-- **The gradient bound of (115) in coordinates, from the norm (43)**: as
`norm_euclideanField_repr_toFun_le_of_covariantGradScaling`, the covariant differences of the
coordinates have `‖(D c(Z)_ν)(y, μ)‖ ≤ #κ C_b ‖Z‖ ℓ(y)⁻²`, `D = torusDiffMatrix (Ad ∘ W)`. -/
theorem norm_euclideanField_torusDiffMatrix_repr_toFun_le {A : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    {L n K : ℕ} [NeZero L] [NeZero n] (Ω : ℕ → Finset (ι → ZMod n))
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) (LatticeLink (ι → ZMod n) ι × ι) A)
    (hS : S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) W
      (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) K Ω d.1) ^ 2)
      (fun _ ↦ sq_nonneg _)) (Z : ScaledSup S) (y : ι → ZMod n) (ν μ : ι) :
    ‖euclideanField (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)) *ᵥ
        fun s : (ι → ZMod n) × κ ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun Z ⟨s.1, ν⟩) s.2)
          (y, μ)‖ ≤
      Fintype.card κ * (∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖) *
        ‖Z‖ * (layerScale L K Ω y ^ 2)⁻¹ := by
  subst hS
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hℓ := layerScale_pos (k := K) (Ω := Ω) hL0 y
  obtain ⟨u, hu⟩ : ∃ u, u = torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)) *ᵥ
      fun s : (ι → ZMod n) × κ ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun Z ⟨s.1, ν⟩) s.2 :=
    ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : A, Ψ = unitaryConj (W ⟨y, μ⟩)
      (ScaledSup.toFun Z ⟨y + Pi.single μ 1, ν⟩) - ScaledSup.toFun Z ⟨y, ν⟩ := ⟨_, rfl⟩
  have hrec : ∀ z : ι → ZMod n, ∑ i, b.ofSelfAdjoint.repr (ScaledSup.toFun Z ⟨z, ν⟩) i •
      (b i : A) = ScaledSup.toFun Z ⟨z, ν⟩ := fun z ↦ by
    conv_rhs => rw [← b.ofSelfAdjoint.sum_repr (ScaledSup.toFun Z ⟨z, ν⟩)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Module.Basis.ofSelfAdjoint_apply]
  have h := sum_smul_covariantDiffMatrix b τ hτ hb (fun μ' ↦ (Pi.single μ' 1 : ι → ZMod n)) W
    (fun s : (ι → ZMod n) × κ ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun Z ⟨s.1, ν⟩) s.2) y μ
  rw [CubicalCochain.covariantFwdDiff_apply] at h
  have h' : ∑ i, u ((y, μ), i) • (b i : A) = Ψ := by
    rw [hu, hΨ, ← hrec y, ← hrec (y + Pi.single μ 1)]
    exact h
  have hcoord : ∀ a, u ((y, μ), a) = b.ofSelfAdjoint.repr Ψ a := fun a ↦ by
    have h'' : b.ofSelfAdjoint.repr (∑ i, u ((y, μ), i) • b.ofSelfAdjoint i) a =
        u ((y, μ), a) := by
      rw [Module.Basis.repr_sum_self]
    simp only [Module.Basis.ofSelfAdjoint_apply, h'] at h''
    exact h''.symm
  have he : euclideanField u (y, μ) = euclideanField
      (fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr Ψ r.2) (y, μ) := by
    unfold euclideanField
    congr 1
    funext a
    exact hcoord a
  have h3 : ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) K Ω ⟨y, ν⟩) ^ 2 *
      ‖Ψ‖ ≤ ‖Z‖ := by
    rw [hΨ]
    exact ScaledSup.derWeight_mul_norm_le Z (⟨y, ν⟩, μ)
  have h4 := pow_le_pow_left₀ hℓ.le (layerScale_le_pow_linkLayer hL0 K Ω ⟨y, ν⟩) 2
  have h2 : ‖Ψ‖ ≤ ‖Z‖ * (layerScale L K Ω y ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hℓ 2), mul_comm]
    exact (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans h3
  have hC : 0 ≤ (Fintype.card κ : ℝ) *
      ∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖ := by positivity
  have h1 := norm_euclideanField_ofSelfAdjoint_repr_le b (fun _ : (ι → ZMod n) × ι ↦ Ψ) (y, μ)
  rw [← hu, he]
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 hC).trans_eq (mul_assoc _ _ _).symm)

/-- For nonnegative reals, `C (α + a + C_b a + s v) X ≤ C (1 + C_b + s) (α + a + v) X`. -/
theorem mul_add_add_add_le_mul_add_add {C Cb s α a v X : ℝ} (hC : 0 ≤ C) (hCb : 0 ≤ Cb)
    (hs : 0 ≤ s) (hα : 0 ≤ α) (ha : 0 ≤ a) (hv : 0 ≤ v) (hX : 0 ≤ X) :
    C * (α + a + Cb * a + s * v) * X ≤ C * (1 + Cb + s) * (α + a + v) * X := by
  have key : C * (1 + Cb + s) * (α + a + v) * X - C * (α + a + Cb * a + s * v) * X =
      C * (v + Cb * α + Cb * v + s * α + s * a) * X := by ring
  have h : 0 ≤ C * (v + Cb * α + Cb * v + s * α + s * a) * X := by positivity
  linarith only [key, h]

/-- For nonnegative reals with `α ≤ ε`, `a ≤ 3 B₀ C₁ B₃ ε + 2 d L B₀ C₁ ε` and
`v ≤ 2 d L C₁ ε`: `C (α + a + v) X ≤ C (1 + 3 B₀ + 2 d L (B₀ + 1)) (1 + C₁ + C₁ B₃) ε X`. -/
theorem mul_add_add_le_mul_mul_mul_of_le {C α a v ε B₀ C₁ B₃ d L X : ℝ} (hC : 0 ≤ C)
    (hX : 0 ≤ X) (hε : 0 ≤ ε) (hB₀ : 0 ≤ B₀) (hC₁ : 0 ≤ C₁) (hB₃ : 0 ≤ B₃) (hd : 0 ≤ d)
    (hL : 0 ≤ L) (hα : α ≤ ε) (ha : a ≤ 3 * B₀ * C₁ * B₃ * ε + 2 * d * L * B₀ * C₁ * ε)
    (hv : v ≤ 2 * d * L * C₁ * ε) :
    C * (α + a + v) * X ≤
      C * (1 + 3 * B₀ + 2 * d * L * (B₀ + 1)) * (1 + C₁ + C₁ * B₃) * ε * X := by
  have key : (1 + 3 * B₀ + 2 * d * L * (B₀ + 1)) * (1 + C₁ + C₁ * B₃) * ε -
      (ε + (3 * B₀ * C₁ * B₃ * ε + 2 * d * L * B₀ * C₁ * ε) + 2 * d * L * C₁ * ε) =
      ε * (C₁ + C₁ * B₃ + 3 * B₀ + 3 * B₀ * C₁ + 2 * d * L * (B₀ + 1) +
        2 * d * L * (B₀ + 1) * C₁ * B₃) := by ring
  have h0 : 0 ≤ ε * (C₁ + C₁ * B₃ + 3 * B₀ + 3 * B₀ * C₁ + 2 * d * L * (B₀ + 1) +
      2 * d * L * (B₀ + 1) * C₁ * B₃) := by positivity
  have h1 : α + a + v ≤ (1 + 3 * B₀ + 2 * d * L * (B₀ + 1)) * (1 + C₁ + C₁ * B₃) * ε := by
    linarith only [key, h0, hα, ha, hv]
  calc C * (α + a + v) * X ≤
        C * ((1 + 3 * B₀ + 2 * d * L * (B₀ + 1)) * (1 + C₁ + C₁ * B₃) * ε) * X :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC) hX
    _ = C * (1 + 3 * B₀ + 2 * d * L * (B₀ + 1)) * (1 + C₁ + C₁ * B₃) * ε * X := by ring

section Regime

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
/-- **(136) from (128), the Landau condition, the norm (43) and the datum (75)** (T. Bałaban,
CMP 102 (1985), 277, (75), (115), (127)–(136)): a REDUCTION of (136) to (128). As
`exists_norm_covariantLaplacian_le_of_critical_of_landau`, with its premises `|x|_{(-1)}`,
`|∇ x|_{(-2)} ≤ B_x` and `|m^{-d} Qb x| ≤ β` discharged from `‖A′‖` and from
`m_c^{-d} ‖(Qb x)(c)‖ ≤ B_v`: `|Δ_{U₀} x|_{(-3)} ≤ C₃ (α + ‖A′‖ + B_v)`. -/
theorem exists_norm_covariantLaplacian_le_of_critical_of_datum [Nonempty ι]
    [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∃ r₀ αs ϱs : ℝ, ∃ νs : ℕ, 0 < r₀ ∧ 0 < αs ∧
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
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
          ScaledSup.equiv S
        let H := retainedLift S b (retainedBonds L N K Ω) H₀
        ∀ A' : ScaledSup S, ‖A'‖ < r₀ →
        let x : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun r ↦
          b.ofSelfAdjoint.repr (ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩) r.2
        let f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun r ↦
          fderiv ℂ (fun B ↦ weightedWilsonActionC (Pi.single · 1)
              (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
                (T (B - H (Dl B)))) A'
            (ScaledSup.ofFun S (Pi.single ⟨r.1.1, r.1.2⟩ ((b r.2 : selfAdjoint A) : A))) -
          (torusHessianMatrix b τᵣ W *ᵥ x) r
        Rℓ *ᵥ (Dᴴ *ᵥ x) = 0 →
        (∀ δ, Qb *ᵥ δ = 0 → star δ ⬝ᵥ ((torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb) *ᵥ
          x + f) = 0) →
        ∀ Bv : ℝ, 0 ≤ Bv →
        (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ,
          (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖(Qb *ᵥ x) c‖ ≤ Bv) →
        ∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
              torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ x ((s.1, ν), s.2)) z‖ ≤
            C₃ * (α + ‖A'‖ + Bv) * (layerScale L K Ω z ^ 3)⁻¹ := by
  obtain ⟨C₉, hC₉, r₀, αs, ϱs, νs, hr₀, hαs, H9⟩ :=
    exists_norm_covariantLaplacian_le_of_critical_of_landau b τ htr hb (ι := ι) (κ := κ) hL ha proj
      hproj
  have hCb : 0 ≤ (Fintype.card κ : ℝ) *
      ∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖ := by positivity
  refine ⟨C₉ * (1 + Fintype.card κ *
      (∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖) +
      √(Fintype.card κ)), by positivity, r₀, αs, ϱs, νs, hr₀, hαs,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl T H A' hA' x f hLan hfx Bv hBv hv z ν
  have hx := norm_euclideanField_repr_toFun_le_of_covariantGradScaling b Ω W S hS A'
  have hDx := norm_euclideanField_torusDiffMatrix_repr_toFun_le b τᵣ
    (fun x y ↦ congrArg Complex.re (htr x y)) hb Ω W S hS A'
  have hβ : ∀ u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω,
      √(∑ i, ‖(((((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) *
        (Qb *ᵥ x) (u, i)‖ ^ 2) ≤ √(Fintype.card κ) * Bv := fun u ↦
    sqrt_sum_norm_ofReal_mul_sq_le_of_le (m := (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹)
      (v := fun i ↦ (Qb *ᵥ x) (u, i)) (by positivity) hBv fun i ↦ hv (u, i)
  have h := H9 N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
    A' hA' hLan hfx (Fintype.card κ *
      (∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖) * ‖A'‖)
    (√(Fintype.card κ) * Bv) (mul_nonneg hCb (norm_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) hBv) hx hDx hβ z ν
  have hℓ := layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) z
  exact h.trans (mul_add_add_add_le_mul_add_add hC₉ hCb (Real.sqrt_nonneg _) hα (norm_nonneg _)
    hBv (inv_nonneg.2 (pow_nonneg hℓ.le 3)))

include htr hb in
/-- **(136) at the scale `ε₁` of Proposition 6** (T. Bałaban, CMP 102 (1985), 277, (75), (115),
(127)–(136)): a REDUCTION of (136) to (128). As
`exists_norm_covariantLaplacian_le_of_critical_of_datum`, for `α ≤ ε₁`,
`‖A′‖ ≤ (3 B₀ C₁ B₃ + 2 d L B₀ C₁) ε₁` and `|B| < 2 d L C₁ ε₁` (the bounds of `A₁`, `H₁ B` in
Proposition 6 and (75)): `|Δ_{U₀} x|_{(-3)} ≤ C₃ (1 + 3 B₀ + 2 d L (B₀ + 1)) (1 + C₁ + C₁ B₃) ε₁`.
-/
theorem exists_norm_covariantLaplacian_le_of_critical_of_scale [Nonempty ι]
    [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∃ r₀ αs ϱs : ℝ, ∃ νs : ℕ, 0 < r₀ ∧ 0 < αs ∧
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
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
          ScaledSup.equiv S
        let H := retainedLift S b (retainedBonds L N K Ω) H₀
        ∀ A' : ScaledSup S, ‖A'‖ < r₀ →
        let x : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun r ↦
          b.ofSelfAdjoint.repr (ScaledSup.toFun A' ⟨r.1.1, r.1.2⟩) r.2
        let f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun r ↦
          fderiv ℂ (fun B ↦ weightedWilsonActionC (Pi.single · 1)
              (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
                (T (B - H (Dl B)))) A'
            (ScaledSup.ofFun S (Pi.single ⟨r.1.1, r.1.2⟩ ((b r.2 : selfAdjoint A) : A))) -
          (torusHessianMatrix b τᵣ W *ᵥ x) r
        Rℓ *ᵥ (Dᴴ *ᵥ x) = 0 →
        (∀ δ, Qb *ᵥ δ = 0 → star δ ⬝ᵥ ((torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb) *ᵥ
          x + f) = 0) →
        ∀ B₀ C₁ B₃ ε₁ Bv : ℝ, 0 ≤ B₀ → 0 ≤ C₁ → 0 ≤ B₃ → α ≤ ε₁ →
        ‖A'‖ ≤ 3 * B₀ * C₁ * B₃ * ε₁ + 2 * Fintype.card ι * L * B₀ * C₁ * ε₁ →
        (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ,
          (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖(Qb *ᵥ x) c‖ ≤ Bv) →
        Bv < 2 * Fintype.card ι * L * C₁ * ε₁ →
        ∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
              torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ x ((s.1, ν), s.2)) z‖ ≤
            C₃ * (1 + 3 * B₀ + 2 * Fintype.card ι * L * (B₀ + 1)) * (1 + C₁ + C₁ * B₃) * ε₁ *
              (layerScale L K Ω z ^ 3)⁻¹ := by
  obtain ⟨C₉, hC₉, r₀, αs, ϱs, νs, hr₀, hαs, H9⟩ :=
    exists_norm_covariantLaplacian_le_of_critical_of_datum b τ htr hb (ι := ι) (κ := κ) hL ha proj
      hproj
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  refine ⟨C₉, hC₉, r₀, αs, ϱs, νs, hr₀, hαs,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl T H A' hA' x f hLan hfx B₀ C₁ B₃ ε₁ Bv hB₀ hC₁ hB₃ hαε hA'ε hv hBv z ν
  have hε₁ : 0 ≤ ε₁ := hα.trans hαε
  have hv' : ∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ,
      (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖(Qb *ᵥ x) c‖ ≤ max Bv 0 :=
    fun c ↦ (hv c).trans (le_max_left _ _)
  have hBv' : max Bv 0 ≤ 2 * Fintype.card ι * L * C₁ * ε₁ :=
    max_le hBv.le (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hd0) hL0) hC₁) hε₁)
  have h9 := H9 N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
    A' hA' hLan hfx (max Bv 0) (le_max_right _ _) hv' z ν
  have hℓ := layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) z
  exact h9.trans (mul_add_add_le_mul_mul_mul_of_le hC₉ (inv_nonneg.2 (pow_nonneg hℓ.le 3)) hε₁
    hB₀ hC₁ hB₃ hd0 hL0 hαε hA'ε hBv')

include htr hb in
/-- **(136) at the critical configuration of Proposition 6** (T. Bałaban, CMP 102 (1985), 277, (75),
(111), (115)–(136), Proposition 6): a REDUCTION of (136) to (128). As
`exists_analyticOnNhd_eq_neg_dualGradient_lift_of_rows` (its readings), for `ε₁ ≤ a₁`: the
critical configuration `A₁′ = 𝒜₁ (H₁ B) + H₁ B` satisfies `Qb x = v` and the Landau condition
`R D⋆ x = 0` (p. 297), `x = v(A₁′)`, and if `x` solves (128) with the source `∇𝔉(A₁′) - Δ x` of
`exists_norm_covariantLaplacian_le_of_critical_of_landau`, then
`|Δ_{U₀} x|_{(-3)} ≤ C₃ (1 + C₁ + C₁ B₃) ε₁` (the print's `O(1) C₁ B₃ ε₁` for `C₁, B₃ ≥ 1`). -/
theorem exists_norm_covariantLaplacian_le_lift_of_rows
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ B₀ CJ C₃ : ℝ, 0 < B₀ ∧ 0 ≤ CJ ∧ 0 ≤ C₃ ∧ ∀ C₁ B₃ : ℝ, 0 < C₁ → 0 < B₃ →
    CJ ≤ C₁ * B₃ →
    ∃ a₄ a₁ αs ϱs : ℝ, ∃ νs : ℕ, 0 < a₄ ∧ 0 < a₁ ∧ 0 < αs ∧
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
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
          (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
          let Act := weightedWilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
          let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
            ScaledSup.equiv S
          let H := retainedLift S b (retainedBonds L N K Ω) H₀
          let V : ScaledSup S → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (T (B - H (Dl B))) +
            (1 / 2 : ℂ) * P (T (B - H (Dl B))) (T (B - H (Dl B))) +
            (Act (T (B - H (Dl B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (Dl B))) -
              (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (Dl B))) (T (B - H (Dl B)))) -
            Act 0 - fderiv ℂ Act 0 (T B) -
            (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B))))
          let β : ScaledSup S → ScaledSup S → ℂ := fun δ x ↦ (1 / 2 : ℂ) * (P (T x) (T δ) +
            P (T δ) (T x) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
              fderiv ℂ (fderiv ℂ Φ) 0 δ x))))
          ∀ G : ScaledSup S →L[ℂ]
              (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ) ×
                ({x : (ι → ZMod (towerSize L N K)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ),
            (∀ x, G x = (Qb *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2,
              (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)) →
          let Y₃ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
            ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
              (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
              (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
          ∀ 𝔊 : ScaledSup Y₃ →L[ℂ] ScaledSup S, (∀ w, G (𝔊 w) = 0) →
            (∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = ∑ l, (PositiveContinuousLinearMap.ofClass τ :
              A →L[ℂ] ℂ) (ScaledSup.toFun δ l * ScaledSup.toFun w l)) →
            ∀ ε₁ ε₄ : ℝ, 0 < ε₁ → α ≤ ε₁ → ε₁ ≤ a₁ → 2 * B₀ * C₁ * B₃ * ε₁ ≤ ε₄ → ε₄ ≤ a₄ →
            ∃ 𝒜₁ : ScaledSup S → ScaledSup S,
              AnalyticOnNhd ℂ 𝒜₁ (Metric.ball 0 (2 * Fintype.card ι * L * B₀ * C₁ * ε₁)) ∧
              (∀ 𝔄 ∈ Metric.ball (0 : ScaledSup S) (2 * Fintype.card ι * L * B₀ * C₁ * ε₁),
                ‖𝒜₁ 𝔄‖ < ε₄ ∧ ‖𝒜₁ 𝔄‖ < 3 * B₀ * C₁ * B₃ * ε₁ ∧
                𝒜₁ 𝔄 + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                  ((fderiv ℂ Act 0).comp T)) + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                    (fderiv ℂ V (𝒜₁ 𝔄 + 𝔄))) = 0 ∧
                ∀ A₁ : ScaledSup S, ‖A₁‖ < ε₄ →
                  A₁ + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                    ((fderiv ℂ Act 0).comp T)) + 𝔊 (ScaledSup.dualGradient S Y₃
                      (fun c ↦ (b c : A)) (fderiv ℂ V (A₁ + 𝔄))) = 0 → A₁ = 𝒜₁ 𝔄) ∧
              ∀ (v : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ)
                (Bv : ℝ), (∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖ ≤ Bv) →
                Bv < 2 * Fintype.card ι * L * C₁ * ε₁ →
                ∃ HB : ScaledSup S, ((G HB = (v, 0) ∧ ∀ δ, G δ = 0 → β δ HB = 0) ∧
                  ∀ HB' : ScaledSup S, (G HB' = (v, 0) ∧ ∀ δ, G δ = 0 → β δ HB' = 0) → HB' = HB) ∧
                  HB ∈ Metric.ball (0 : ScaledSup S) (2 * Fintype.card ι * L * B₀ * C₁ * ε₁) ∧
                  (let x : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun r ↦
                    b.ofSelfAdjoint.repr (ScaledSup.toFun (𝒜₁ HB + HB) ⟨r.1.1, r.1.2⟩) r.2
                  let f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun r ↦
                    fderiv ℂ (fun B ↦ weightedWilsonActionC (Pi.single · 1)
                        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
                          (T (B - H (Dl B)))) (𝒜₁ HB + HB)
                      (ScaledSup.ofFun S (Pi.single ⟨r.1.1, r.1.2⟩ ((b r.2 : selfAdjoint A) : A))) -
                    (torusHessianMatrix b τᵣ W *ᵥ x) r
                  Qb *ᵥ x = v ∧ Rℓ *ᵥ (Dᴴ *ᵥ x) = 0 ∧
                  ((∀ δ, Qb *ᵥ δ = 0 → star δ ⬝ᵥ ((torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ +
                      Qbᴴ * Wb * Qb) *ᵥ x + f) = 0) →
                    ∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
                      ‖euclideanField (((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *
                          torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ fun s ↦ x ((s.1, ν), s.2)) z‖ ≤
                        C₃ * (1 + C₁ + C₁ * B₃) * ε₁ * (layerScale L K Ω z ^ 3)⁻¹)) := by
  obtain ⟨B₀, CJ, hB₀, hCJ, HP⟩ := exists_analyticOnNhd_eq_neg_dualGradient_lift_of_rows b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨C₉, hC₉, r₀, αs₉, ϱs₉, νs₉, hr₀, hαs₉, HU⟩ :=
    exists_norm_covariantLaplacian_le_of_critical_of_scale b τ htr hb (ι := ι) (κ := κ) hL ha proj
      hproj
  refine ⟨B₀, CJ, C₉ * (1 + 3 * B₀ + 2 * Fintype.card ι * L * (B₀ + 1)), hB₀, hCJ,
    by positivity, fun C₁ B₃ hC₁ hB₃ hCJ₁ ↦ ?_⟩
  obtain ⟨a₄, αs₆, ϱs₆, νs₆, ha₄, hαs₆, H6⟩ := HP C₁ B₃ hC₁ hB₃ hCJ₁
  have hden : 0 < 3 * B₀ * C₁ * B₃ + 2 * Fintype.card ι * L * B₀ * C₁ := by positivity
  refine ⟨a₄, r₀ / (3 * B₀ * C₁ * B₃ + 2 * Fintype.card ι * L * B₀ * C₁), min αs₆ αs₉,
    max ϱs₆ ϱs₉, max νs₆ νs₉, ha₄, div_pos hr₀ hden, lt_min hαs₆ hαs₉,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H V β G hGdef Y₃ 𝔊 h𝔊K h𝔊 ε₁ ε₄ hε₁ hαε hε₁a hε₄ hε₄'
  have h6 := H6 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α hα
    (hαα.trans (min_le_left _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP G hGdef 𝔊
    h𝔊K h𝔊
  obtain ⟨𝒜₁, han, hsol, hlift⟩ := h6.2.2.2 ε₁ ε₄ hε₁ hαε hε₄ hε₄'
  refine ⟨𝒜₁, han, hsol, fun v Bv hv hBv ↦ ?_⟩
  obtain ⟨HB, hHB, hball⟩ := hlift v Bv hv hBv
  refine ⟨HB, hHB, hball, ?_⟩
  intro x f
  have hs := hsol HB hball
  obtain ⟨j, g, hjg⟩ : ∃ j g, 𝒜₁ HB + 𝔊 j + 𝔊 g = 0 := ⟨_, _, hs.2.2.1⟩
  have hT : ∀ z : ScaledSup S, T z = ScaledSup.toFun z := fun _ ↦ rfl
  have hA₁ : 𝒜₁ HB = -(𝔊 j + 𝔊 g) := eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans hjg)
  have hGA : G (𝒜₁ HB + HB) = (v, 0) := by
    rw [map_add, hA₁, map_neg, map_add, h𝔊K, h𝔊K, add_zero, neg_zero, zero_add, hHB.1.1]
  rw [hGdef] at hGA
  simp only [hT] at hGA
  have hQx : Qb *ᵥ x = v := congrArg Prod.fst hGA
  have hLan : Rℓ *ᵥ (Dᴴ *ᵥ x) = 0 := by
    rw [mulVec_mulVec]
    exact congrArg Prod.snd hGA
  have hlt : ‖𝒜₁ HB + HB‖ <
      3 * B₀ * C₁ * B₃ * ε₁ + 2 * Fintype.card ι * L * B₀ * C₁ * ε₁ :=
    (norm_add_le _ _).trans_lt (add_lt_add hs.2.1 (mem_ball_zero_iff.1 hball))
  have hA' : ‖𝒜₁ HB + HB‖ < r₀ :=
    hlt.trans_le ((le_of_eq (by ring)).trans ((le_div_iff₀ hden).1 hε₁a))
  have hv' : ∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ,
      (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖(Qb *ᵥ x) c‖ ≤ Bv := fun c ↦ by
    rw [hQx]
    exact hv c
  exact ⟨hQx, hLan, fun hfx ↦ HU N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ
    ((le_max_right _ _).trans hϱ) W α hα (hαα.trans (min_le_right _ _)) hW Qb hQb Wb hWb Q' hQ'
    D hD Rℓ hRℓ H₀ hH₀ S hS (𝒜₁ HB + HB) hA' hLan hfx B₀ C₁ B₃ ε₁ Bv hB₀.le hC₁.le hB₃.le hαε
    hlt.le hv' hBv⟩

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- The `2 × 2` complex matrices. -/
local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℂ

variable (b : Module.Basis κ ℝ (selfAdjoint 𝕄)) (τ : 𝕄 →ₚ[ℂ] ℂ)
  (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ)) ((b c : 𝕄) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **The premises of `exists_norm_covariantLaplacian_le_lift_of_rows` hold jointly at a curved
background, at every choice of its thresholds, with a nonzero datum**: for `L ≥ 3`, `μ₀ < ν₀`,
`a > 0`, `B₀, C₁, B₃ > 0` and thresholds `a₄, a₁, α_* > 0`, `ϱ_*`, `ν_*`, there are
`N + 1 ≥ ν_*`, `ϱ ≥ ϱ_*`, `0 < α ≤ α_*`, `ε₁ = α ≤ a₁`, `2 B₀ C₁ B₃ ε₁ ≤ ε₄ ≤ a₄` and a
constant field `W` of `2 × 2` unitaries whose `(μ₀, ν₀)` plaquette is nowhere `1`, such that
`Ω = univ` at depth `1` is a domain sequence, `W` is in the class (14) at `α`, a datum `v ≠ 0` has
`|B| < 2 d L C₁ ε₁`, the form `P = Δ_π` and the map `G` exist, and every such `P`, `G` carry an
operator `𝔊` with (G1)–(G2).

Exercises: (i) premise satisfiability, jointly, at the thresholds of that theorem whatever they are
(and at those of `exists_forall_mem_ker_and_norm_le_of_rows`, for `𝔊`); (iii) the curvature,
`α > 0` and `v ≠ 0` in the same example, so the critical configuration `A₁′` of that theorem has
`Qb v(A₁′) = v ≠ 0` and `A₁′ ≠ 0`. Not (ii). Not shown: (128), owed by T01-CHART (N19 → T40); a
proper domain; a depth above `1`. -/
theorem exists_norm_covariantLaplacian_le_lift_of_rows_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : 𝕄 →L[ℂ] 𝕄) (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    {B₀ C₁ B₃ a₄ a₁ αs : ℝ} (hB₀ : 0 < B₀) (hC₁ : 0 < C₁) (hB₃ : 0 < B₃) (ha₄ : 0 < a₄)
    (ha₁ : 0 < a₁) (hαs : 0 < αs) (ϱs : ℝ) (νs : ℕ) :
    ∃ (N : ℕ) (ϱ α ε₁ ε₄ : ℝ) (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄),
      νs ≤ N + 1 ∧ ϱs ≤ ϱ ∧ 0 < α ∧ α ≤ αs ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      0 < ε₁ ∧ α ≤ ε₁ ∧ ε₁ ≤ a₁ ∧ 2 * B₀ * C₁ * B₃ * ε₁ ≤ ε₄ ∧ ε₄ ≤ a₄ ∧
      ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)), Ω = (fun _ ↦ univ) →
      IsDomainSequence L (N + 1) 1 1 ϱ Ω ∧
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω 1 Set.univ ∧
      (∃ (v : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ)
        (Bv : ℝ), v ≠ 0 ∧
        (∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖ ≤ Bv) ∧
        Bv < 2 * Fintype.card ι * L * C₁ * ε₁) ∧
      ∀ hΩ : IsDomainSequence L (N + 1) 1 1 ϱ Ω,
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
            (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ)
        ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L (N + 1) 1)
          ((Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L (N + 1) 1 ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (1 - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι)
          (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι × ι) 𝕄,
        S = covariantGradScaling
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) W
          (fun l ↦ (L : ℝ) ^ linkLayer
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) 1 Ω l)
          (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) 1 Ω d.1) ^ 2)
          (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (1 + 1)) → retainedBonds L (N + 1) 1 Ω j → 𝕄 := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L (N + 1) 1 Ω) (ScaledSup.toFun Z)
        (∃ P : (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → 𝕄) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → 𝕄) →L[ℂ] ℂ,
          ∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) ∧
        ∀ P : (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → 𝕄) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → 𝕄) →L[ℂ] ℂ,
          (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
          let Act := weightedWilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ) (fun _ ↦ 1) W
          let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → 𝕄) :=
            ScaledSup.equiv S
          let H := retainedLift S b (retainedBonds L (N + 1) 1 Ω) H₀
          let β : ScaledSup S → ScaledSup S → ℂ := fun δ x ↦ (1 / 2 : ℂ) * (P (T x) (T δ) +
            P (T δ) (T x) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
              fderiv ℂ (fderiv ℂ Φ) 0 δ x))))
          (∃ G : ScaledSup S →L[ℂ]
              (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ) ×
                ({x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} → ℂ),
            ∀ x, G x = (Qb *ᵥ fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2,
              (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)) ∧
          ∀ G : ScaledSup S →L[ℂ]
              (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ) ×
                ({x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
                  x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} → ℂ),
            (∀ x, G x = (Qb *ᵥ fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2,
              (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2)) →
          let Y₃ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι) Empty 𝕄 :=
            ScaledSupData.ofScale (fun l ↦ layerScale L 1 Ω l.site)
              (fun l ↦ layerScale_pos (k := 1) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site)
              3 (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
          ∃ 𝔊 : ScaledSup Y₃ →L[ℂ] ScaledSup S, (∀ w, G (𝔊 w) = 0) ∧
            ∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = ∑ l, (PositiveContinuousLinearMap.ofClass τ :
              𝕄 →L[ℂ] ℂ) (ScaledSup.toFun δ l * ScaledSup.toFun w l) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hL1 : 1 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hBC : 0 < 2 * B₀ * C₁ * B₃ := by positivity
  obtain ⟨C₀, αs₇, ϱs₇, νs₇, -, hαs₇, H78⟩ :=
    exists_forall_mem_ker_and_norm_le_of_rows b τ htr hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, νs ≤ N ∧ νs₇ ≤ N :=
    ⟨max νs νs₇, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨ϱ, hϱ1, hϱ2⟩ : ∃ ϱ : ℝ, ϱs ≤ ϱ ∧ ϱs₇ ≤ ϱ :=
    ⟨max ϱs ϱs₇, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨α, hα, hα1, hα2, hα3, hα4⟩ : ∃ α : ℝ, 0 < α ∧ α ≤ αs ∧ α ≤ αs₇ ∧ α ≤ a₁ ∧
      α ≤ a₄ / (2 * B₀ * C₁ * B₃) :=
    ⟨min (min αs αs₇) (min a₁ (a₄ / (2 * B₀ * C₁ * B₃))),
      lt_min (lt_min hαs hαs₇) (lt_min ha₁ (div_pos ha₄ hBC)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hα₄ : 2 * B₀ * C₁ * B₃ * α ≤ a₄ := by
    rw [le_div_iff₀ hBC, mul_comm] at hα4
    exact hα4
  have harith := div_four_mul_pow_three_lt_mul_levelSpacing_one (L := L) hd1 hL1 hα
  have hX : 0 < α / (4 * Fintype.card ι * (L : ℝ) ^ 3) :=
    div_pos hα (mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos hL0 3))
  obtain ⟨W, hW1, -, hW3⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod (towerSize L (N + 1) 1)) (Pi.single · 1) hμν
    (η := α / (4 * Fintype.card ι * (L : ℝ) ^ 3)) hX
  have hmem : W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
      (fun _ ↦ α) (fun _ ↦ α)
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))) 1 Set.univ := by
    refine ⟨fun p _ ↦ ?_, fun l _ ↦ ?_⟩
    · have hle : levelSpacing L 1 ≤ levelSpacing L (plaquetteLayer
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) 1
          (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))) p) :=
        levelSpacing_anti hL1 (plaquetteLayer_le _ _ _ _)
      exact ((hW1 p).trans_lt harith.1).trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (levelSpacing_nonneg L 1) hle 2) hα.le)
    · have hle : levelSpacing L 1 ≤ levelSpacing L (linkLayer
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) 1
          (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))) l) :=
        levelSpacing_anti hL1 (linkLayer_le _ _ _ _)
      have hD := LargeField.norm_plaquetteDivergence_le_of_meets
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) hX.le W l
        (fun p _ _ ↦ hW1 p)
      exact (hD.trans_lt harith.2).trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (levelSpacing_nonneg L 1) hle 3) hα.le)
  obtain ⟨P, hP⟩ := exists_clm_bilinear_eq_dotProduct_mulVec
    (LinearMap.pi fun r : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
      (Finsupp.lapply r.2 ∘ₗ (b.ofSelfAdjoint.repr : 𝕄 →ₗ[ℂ] κ →₀ ℂ)) ∘ₗ
        LinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι ↦
          𝕄) ⟨r.1.1, r.1.2⟩)
    (gaugeComplementHessian L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))) b τ
      htr hb W (cellKernelMatrix L 1 (fun _ ↦ univ) (fun c z ↦ gaugeAverageKernel L (N + 1) 1
        contourFamily 1 (fun _ ↦ univ) W c z 𝒜)) a)
  refine ⟨N, ϱ, α, α, 2 * B₀ * C₁ * B₃ * α, W, hN1.trans (Nat.le_succ _), hϱ1, hα, hα1, hW3,
    hα, le_rfl, hα3, le_rfl, hα₄, fun Ω hΩu ↦ ?_⟩
  subst hΩu
  refine ⟨⟨fun _ _ ↦ subset_refl _, fun _ _ _ y _ _ ↦ mem_univ y,
      fun _ _ x hx ↦ absurd (mem_univ x) hx⟩, hmem, ?_,
    fun hΩ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  · obtain ⟨u₀⟩ := nonempty_levelBond_const_univ (ι := ι) (n := towerSize L (N + 1) 1)
      (Nat.pos_of_ne_zero (NeZero.ne L)) 1
    obtain ⟨i₀⟩ : Nonempty κ := inferInstance
    have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
    have ht : 0 < (Fintype.card ι : ℝ) * L * C₁ * α := mul_pos (mul_pos (mul_pos hd hL0) hC₁) hα
    have hm : ∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1
        (fun _ ↦ univ) × κ,
        (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ ≤ 1 := fun c ↦
      inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ (Nat.one_le_cast.2 (NeZero.pos L))))
    refine ⟨Pi.single (u₀, i₀) (((Fintype.card ι : ℝ) * L * C₁ * α : ℝ) : ℂ),
      (Fintype.card ι : ℝ) * L * C₁ * α, fun h ↦ ?_, fun c ↦ ?_, ?_⟩
    · have h1 := congrFun h (u₀, i₀)
      rw [Pi.single_eq_same, Pi.zero_apply] at h1
      exact (Complex.ofReal_ne_zero.2 ht.ne') h1
    · by_cases hc : c = (u₀, i₀)
      · subst hc
        rw [Pi.single_eq_same, Complex.norm_of_nonneg ht.le]
        exact mul_le_of_le_one_left ht.le (hm _)
      · rw [Pi.single_eq_of_ne hc, norm_zero, mul_zero]
        exact ht.le
    · exact (lt_mul_of_one_lt_left ht one_lt_two).trans_eq (by ring)
  · intro Φ
    refine ⟨by rw [hQ']; exact ⟨P, hP⟩, fun P' hP' ↦ ?_⟩
    intro Act T H β
    refine ⟨exists_clm_apply_eq_mulVec_prod_mulVec b S Qb (Rℓ * Dᴴ), fun G hGdef ↦ ?_⟩
    intro Y₃
    obtain ⟨𝔊, h1, h2, -⟩ := H78 (N + 1) 1 1 (hN2.trans (Nat.le_succ _)) ϱ _ hΩ hϱ2 W α hα.le hα2
      hmem Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P' hP' G hGdef
    exact ⟨𝔊, h1, h2⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.mulVec_eq_and_mulVec_mulVec_eq_zero_of_add_add_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mulVec_eq_and_mulVec_mulVec_eq_zero_of_add_add_eq_zero

/-- info:
'LatticeGauge.Multiscale.sqrt_sum_norm_ofReal_mul_sq_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sqrt_sum_norm_ofReal_mul_sq_le_of_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_repr_toFun_le_of_covariantGradScaling'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_repr_toFun_le_of_covariantGradScaling

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_torusDiffMatrix_repr_toFun_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_torusDiffMatrix_repr_toFun_le

/-- info:
'LatticeGauge.Multiscale.mul_add_add_add_le_mul_add_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_add_add_add_le_mul_add_add

/-- info:
'LatticeGauge.Multiscale.mul_add_add_le_mul_mul_mul_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_add_add_le_mul_mul_mul_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_covariantLaplacian_le_of_critical_of_datum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_covariantLaplacian_le_of_critical_of_datum

/-- info:
'LatticeGauge.Multiscale.exists_norm_covariantLaplacian_le_of_critical_of_scale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_covariantLaplacian_le_of_critical_of_scale

/-- info:
'LatticeGauge.Multiscale.exists_norm_covariantLaplacian_le_lift_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_covariantLaplacian_le_lift_of_rows

/-- info:
'LatticeGauge.Multiscale.exists_norm_covariantLaplacian_le_lift_of_rows_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_covariantLaplacian_le_lift_of_rows_curved_witness
