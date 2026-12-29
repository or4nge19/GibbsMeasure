/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.FreeKernelDecay
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.Matrix

/-!
# The free chamber kernel inverts the chamber Dirac matrix

FBM1 §2.3 (L717–718): "Fourier multiplication gives both inverse identities on finitely supported
functions." On `ℤ^(n+1)`, `n ≥ 1`, for `0 ≤ m ≤ 1`, the free kernel `G_m` (`freeKernelBlock`) is a
two-sided inverse of the chamber Dirac matrix `𝒟` with trivial link field and lattice mass `m`
(`M = m + (ρ/2) ∑ᵢ wᵢ`): each row and each column of `𝒟` is finite, and

* `finsum_chamberDirac_mul_freeKernelBlock`: `∑_b 𝒟(a, b) G_m(b, a') = δ_{a a'}`;
* `finsum_freeKernelBlock_mul_chamberDirac`: `∑_b G_m(a, b) 𝒟(b, a') = δ_{a a'}`;
* `finsum_chamberDirac_mul_finsum_freeKernelBlock`,
  `finsum_freeKernelBlock_mul_finsum_chamberDirac`: on finitely supported `f`, `𝒟 (G_m f) = f`
  and `G_m (𝒟 f) = f`.

The symbol `𝒟_m(2πx)` is invertible off `x = 0`, and also at `x = 0` for `m > 0`
(`isUnit_torusChamberSymbol`), so `𝒟_m 𝒟_m⁻¹ = 𝒟_m⁻¹ 𝒟_m = 1` almost everywhere on the torus
(`ae_isUnit_torusChamberSymbol`, `UnitAddTorus.volume_singleton`). The hops of `𝒟_m` are
modulations by the characters of the bond displacements `g • t_i`, `t_i` the translation part of the
wall reflection `s_i` (`torusChamberSymbol_eq_sum`), and they shift the Fourier coefficients
(`UnitAddTorus.mFourierCoeff_diagonal_mFourier_mul`); the two products give
`freeChamberKernel_row`, `freeChamberKernel_column`.

The `48⁻¹` of FBM1's label measure is absent: here kernels are relative to the counting measure on
the labels.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix SemidirectProduct CubicalCell MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- As in `Mathlib/Analysis/Fourier/AddCircleMulti.lean`, the measure on `ℝ / ℤ` is the Haar
probability measure, so that `volume` on `UnitAddTorus d` is the one used by `mFourierCoeff`. -/
local instance measureSpaceUnitAddCircleFreeKernelInverse : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-! ### Invertibility of the symbol on the torus -/

/-- **The symbol on the momentum torus is invertible** at `x ≠ 0`, and everywhere for `m > 0`:
reduce a representative to `[-π, π]^(n+1)` and use the ellipticity of `B_m` and the heavy gap. -/
theorem isUnit_torusChamberSymbol (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) {m : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) {x : UnitAddTorus (Fin (n + 1))} (hx : 0 < m ∨ x ≠ 0) :
    IsUnit (torusChamberSymbol γ w ρ m x) := by
  obtain ⟨κ, hκ, hκθ, hB⟩ :=
    exists_norm_iteratedFDeriv_inverse_complexSchurSymbol_le γ w ρ hγ hγγ hw hρ hw0
  obtain ⟨C, hC⟩ := hB 0
  set y : Fin (n + 1) → ℝ := fun μ ↦ (x μ).out
  have hxy : x = fun μ ↦ (y μ : UnitAddCircle) :=
    funext fun μ ↦ (QuotientAddGroup.out_eq' (x μ)).symm
  choose j hj using fun μ ↦ exists_abs_sub_two_pi_mul_le_pi (2 * Real.pi * y μ)
  set z' : Fin (n + 1) → ℂ := fun μ ↦ ((2 * Real.pi * y μ - 2 * Real.pi * j μ : ℝ) : ℂ)
  have hre : ∀ μ, (z' μ).re = 2 * Real.pi * y μ - 2 * Real.pi * j μ := fun μ ↦ by simp [z']
  have him : ∀ μ, (z' μ).im = 0 := fun μ ↦ by simp [z']
  have hpos : 0 < ∑ μ, (z' μ).re ^ 2 + m ^ 2 := by
    have h0 := Finset.sum_nonneg fun μ (_ : μ ∈ Finset.univ) ↦ sq_nonneg (z' μ).re
    rcases hx with hm | hx
    · positivity
    · obtain ⟨μ, hμ⟩ : ∃ μ, y μ ≠ j μ := by
        by_contra! h
        refine hx (hxy.trans (funext fun μ ↦ ?_))
        rw [h μ, Pi.zero_apply, AddCircle.coe_eq_zero_iff]
        exact ⟨j μ, by simp⟩
      have h1 : 0 < (z' μ).re ^ 2 := by
        rw [hre]
        have : 2 * Real.pi * y μ - 2 * Real.pi * j μ ≠ 0 := by
          rw [← mul_sub]
          exact mul_ne_zero (by positivity) (sub_ne_zero.2 hμ)
        positivity
      have h2 := Finset.single_le_sum (f := fun μ ↦ (z' μ).re ^ 2) (fun μ _ ↦ sq_nonneg _)
        (Finset.mem_univ μ)
      nlinarith [sq_nonneg m]
  obtain ⟨hu, -⟩ := hC m hm0 hm1 z'
    (fun μ ↦ by rw [hre]; exact (hj μ).trans (by linarith [Real.pi_pos]))
    (fun μ ↦ by rw [him, abs_zero]; positivity) hpos
  have hmem : ((m : ℂ), z') ∈ complexInvertibleDomain γ w ρ :=
    ⟨mem_complexHeavyDomain γ w ρ hγ hγγ hρ hw0 hm0 fun μ ↦ by
      rw [him, abs_zero]; exact hκ.le.trans hκθ, hu⟩
  have hz : (fun μ ↦ ((2 * Real.pi * y μ : ℝ) : ℂ)) = z' + fun μ ↦ 2 * Real.pi * (j μ : ℂ) := by
    funext μ
    simp [z']
  rw [← mem_complexInvertibleDomain_add_two_pi_mul γ w ρ j] at hmem
  rw [hxy, torusChamberSymbol_coe, hz]
  exact isUnit_complexChamberSymbol_of_mem γ w ρ hmem

/-- **The symbol is invertible almost everywhere on the torus** for `0 ≤ m ≤ 1`. -/
theorem ae_isUnit_torusChamberSymbol (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) {m : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    ∀ᵐ x, IsUnit (torusChamberSymbol γ w ρ m x) := by
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (UnitAddTorus.volume_singleton 0)
  by_contra h
  exact hx (isUnit_torusChamberSymbol γ w ρ hγ hγγ hw hρ hw0 hm0 hm1 (Or.inr h))

/-! ### The symbol as a sum of modulated hops -/

/-- **Reversing a bond reverses its displacement**: `(g s_i) • t_i = -(g • t_i)`, `t_i` the
translation part of `s_i`. -/
theorem mul_right_smul_translationPart_wallReflection (g : SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) :
    (g * (wallReflection i).right) • translationPart (wallReflection i) =
      -(g • translationPart (wallReflection i)) := by
  have h := congrArg translationPart (wallReflection_mul_self i)
  rw [translationPart_mul, translationPart_one] at h
  rw [mul_smul, eq_neg_of_add_eq_zero_right h, smul_neg]

/-- **The symbol on the torus is the mass minus the hops modulated by their displacements**: the
hop of type `i` at the label `g` carries `e^{2πi (g • t_i) · x}`, trivial for the internal bonds
(`t_i = 0`). -/
theorem torusChamberSymbol_eq_sum (m : ℂ) (x : UnitAddTorus (Fin (n + 1))) :
    torusChamberSymbol γ w ρ m x = (m + ((ρ / 2 * ∑ i, w i : ℝ) : ℂ)) • 1 -
      ∑ i, diagonal (fun a : (Unit × SignedPerm (Fin (n + 1))) × s ↦
        UnitAddTorus.mFourier (a.1.2 • translationPart (wallReflection i)) x) *
          symbolHopping γ w ρ i := by
  rw [torusChamberSymbol, Fin.sum_univ_castSucc (fun i : Fin (n + 2) ↦
    diagonal (fun a : (Unit × SignedPerm (Fin (n + 1))) × s ↦
      UnitAddTorus.mFourier (a.1.2 • translationPart (wallReflection i)) x) *
        symbolHopping γ w ρ i), ← sub_sub]
  congr 2
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [translationPart_wallReflection, ite_eq_right (Fin.castSucc_lt_last j).ne]
    simp only [smul_zero, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, diagonal_one,
      Matrix.one_mul]
  · congr 2
    funext a
    rw [translationPart_wallReflection, ite_eq_left rfl, SignedPerm.smul_single,
      UnitAddTorus.mFourier_piSingle, Units.smul_def, smul_eq_mul, mul_one]

/-! ### The inverse identities of the symbol, in Fourier coefficients -/

theorem freeChamberKernel_eq_mFourierCoeff (m : ℂ) (c : Fin (n + 1) → ℤ) :
    freeChamberKernel γ w ρ m c =
      UnitAddTorus.mFourierCoeff (fun x ↦ Ring.inverse (torusChamberSymbol γ w ρ m x)) (-c) :=
  rfl

/-- **`𝒟_m 𝒟_m⁻¹ = 1` in Fourier coefficients**: the hop of type `i` at the label `g` shifts the
kernel by the bond displacement `g • t_i`,
`M G_m(c) - ∑ᵢ H_i G_m(c + g • t_i) = δ_{c 0}`, `M = m + (ρ/2) ∑ᵢ wᵢ`. -/
theorem freeChamberKernel_row (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) {m : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (c : Fin (n + 1) → ℤ) :
    ((m : ℂ) + ((ρ / 2 * ∑ i, w i : ℝ) : ℂ)) • freeChamberKernel γ w ρ m c -
      ∑ i, of (fun a b ↦ (symbolHopping γ w ρ i * freeChamberKernel γ w ρ m
        (c + a.1.2 • translationPart (wallReflection i))) a b) =
      if c = 0 then 1 else 0 := by
  obtain ⟨κ, -, C, hH⟩ := exists_norm_freeHeavyKernel_le γ w ρ hn hγ hγγ hw hρ hw0
  set G := fun x ↦ Ring.inverse (torusChamberSymbol γ w ρ m x)
  have hG : Integrable G := (hH m hm0 hm1).1
  set M : ℂ := (m : ℂ) + ((ρ / 2 * ∑ i, w i : ℝ) : ℂ)
  set e : Fin (n + 2) → (Unit × SignedPerm (Fin (n + 1))) × s → Fin (n + 1) → ℤ :=
    fun i a ↦ a.1.2 • translationPart (wallReflection i)
  have hae : (fun x ↦ torusChamberSymbol γ w ρ m x * G x) =ᵐ[volume] fun _ ↦ 1 :=
    (ae_isUnit_torusChamberSymbol γ w ρ hγ hγγ hw hρ hw0 hm0 hm1).mono fun x hx ↦
      Ring.mul_inverse_cancel _ hx
  have h1 := congrFun (UnitAddTorus.mFourierCoeff_congr_ae hae) (-c)
  have hT : (fun x ↦ torusChamberSymbol γ w ρ m x * G x) =
      (fun x ↦ M • G x) - fun x ↦ ∑ i, diagonal (fun a ↦ UnitAddTorus.mFourier (e i a) x) *
        (symbolHopping γ w ρ i * G x) := by
    funext x
    simp only [torusChamberSymbol_eq_sum, Pi.sub_apply, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, Finset.sum_mul, Matrix.mul_assoc, M, e]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin (n + 2))), Integrable fun x ↦
      diagonal (fun a ↦ UnitAddTorus.mFourier (e i a) x) * (symbolHopping γ w ρ i * G x) :=
    fun i _ ↦ UnitAddTorus.integrable_diagonal_mFourier_mul _
      (UnitAddTorus.integrable_mul_left _ hG)
  rw [hT, UnitAddTorus.mFourierCoeff_sub (f := fun x ↦ M • G x) (hG.smul M)
    (integrable_finsetSum _ hint),
    UnitAddTorus.mFourierCoeff_const_smul, UnitAddTorus.mFourierCoeff_finset_sum _ hint,
    UnitAddTorus.mFourierCoeff_const] at h1
  simp only [neg_eq_zero] at h1
  rw [← h1, freeChamberKernel_eq_mFourierCoeff]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [UnitAddTorus.mFourierCoeff_diagonal_mFourier_mul _ (UnitAddTorus.integrable_mul_left _ hG)]
  ext a b
  rw [of_apply, of_apply, UnitAddTorus.mFourierCoeff_mul_left _ hG,
    freeChamberKernel_eq_mFourierCoeff, neg_add, sub_eq_add_neg]

/-- **`𝒟_m⁻¹ 𝒟_m = 1` in Fourier coefficients**: `M G_m(c) - ∑ᵢ G_m(c + g' • t_i) H_i = δ_{c 0}`,
the shift read at the column label `g'`. -/
theorem freeChamberKernel_column (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) {m : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (c : Fin (n + 1) → ℤ) :
    ((m : ℂ) + ((ρ / 2 * ∑ i, w i : ℝ) : ℂ)) • freeChamberKernel γ w ρ m c -
      ∑ i, of (fun a b ↦ freeChamberKernel γ w ρ m
        (c + b.1.2 • translationPart (wallReflection i)) a b) * symbolHopping γ w ρ i =
      if c = 0 then 1 else 0 := by
  obtain ⟨κ, -, C, hH⟩ := exists_norm_freeHeavyKernel_le γ w ρ hn hγ hγγ hw hρ hw0
  set G := fun x ↦ Ring.inverse (torusChamberSymbol γ w ρ m x)
  have hG : Integrable G := (hH m hm0 hm1).1
  set M : ℂ := (m : ℂ) + ((ρ / 2 * ∑ i, w i : ℝ) : ℂ)
  set e : Fin (n + 2) → (Unit × SignedPerm (Fin (n + 1))) × s → Fin (n + 1) → ℤ :=
    fun i a ↦ a.1.2 • translationPart (wallReflection i)
  have hae : (fun x ↦ G x * torusChamberSymbol γ w ρ m x) =ᵐ[volume] fun _ ↦ 1 :=
    (ae_isUnit_torusChamberSymbol γ w ρ hγ hγγ hw hρ hw0 hm0 hm1).mono fun x hx ↦
      Ring.inverse_mul_cancel _ hx
  have h1 := congrFun (UnitAddTorus.mFourierCoeff_congr_ae hae) (-c)
  have hT : (fun x ↦ G x * torusChamberSymbol γ w ρ m x) =
      (fun x ↦ M • G x) - fun x ↦ ∑ i, G x * diagonal (fun a ↦ UnitAddTorus.mFourier (e i a) x) *
        symbolHopping γ w ρ i := by
    funext x
    simp only [torusChamberSymbol_eq_sum, Pi.sub_apply, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_one, Finset.mul_sum, Matrix.mul_assoc, M, e]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin (n + 2))), Integrable fun x ↦
      G x * diagonal (fun a ↦ UnitAddTorus.mFourier (e i a) x) * symbolHopping γ w ρ i :=
    fun i _ ↦ UnitAddTorus.integrable_mul_right _
      (UnitAddTorus.integrable_mul_diagonal_mFourier _ hG)
  rw [hT, UnitAddTorus.mFourierCoeff_sub (f := fun x ↦ M • G x) (hG.smul M)
    (integrable_finsetSum _ hint),
    UnitAddTorus.mFourierCoeff_const_smul, UnitAddTorus.mFourierCoeff_finset_sum _ hint,
    UnitAddTorus.mFourierCoeff_const] at h1
  simp only [neg_eq_zero] at h1
  rw [← h1, freeChamberKernel_eq_mFourierCoeff]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [UnitAddTorus.mFourierCoeff_mul_right _ (UnitAddTorus.integrable_mul_diagonal_mFourier _ hG),
    UnitAddTorus.mFourierCoeff_mul_diagonal_mFourier _ hG]
  congr 1
  ext a b
  rw [of_apply, of_apply, freeChamberKernel_eq_mFourierCoeff, neg_add, sub_eq_add_neg]

/-! ### Between chamber sites -/

theorem symbolHopping_mul_apply (i : Fin (n + 2))
    (X : Matrix ((Unit × SignedPerm (Fin (n + 1))) × s) ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ)
    (g : SignedPerm (Fin (n + 1))) (α : s) (b : (Unit × SignedPerm (Fin (n + 1))) × s) :
    (symbolHopping γ w ρ i * X) (((), g), α) b =
      ∑ β, bondHopping γ w ρ g i α β * X (((), g * (wallReflection i).right), β) b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [symbolHopping, hoppingMatrix_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rfl

theorem mul_symbolHopping_apply (i : Fin (n + 2))
    (X : Matrix ((Unit × SignedPerm (Fin (n + 1))) × s) ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ)
    (a : (Unit × SignedPerm (Fin (n + 1))) × s) (g : SignedPerm (Fin (n + 1))) (β : s) :
    (X * symbolHopping γ w ρ i) a (((), g), β) =
      ∑ α, X a (((), g * (wallReflection i).right), α) *
        bondHopping γ w ρ (g * (wallReflection i).right) i α β := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [symbolHopping, hoppingMatrix_apply, mul_ite, mul_zero,
    (chamberNeighbor_involutive _ i).eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

theorem bondPhase_one {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhase p (fun _ ↦ 1) x i = 1 := by
  simp [bondPhase]

/-- **FBM1 (L717–718), `𝒟 G_m = 1`**: on `ℤ^(n+1)`, `0 ≤ m ≤ 1`, the row of the chamber Dirac
matrix with trivial link field and lattice mass `m` against the free kernel is `δ`:
`∑_b 𝒟(a, b) G_m(b, a') = δ_{a a'}` (each row of `𝒟` is finite). -/
theorem finsum_chamberDirac_mul_freeKernelBlock (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) {m : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (a a' : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s) :
    ∑ᶠ b, chamberDirac (AddMonoidHom.id (Fin (n + 1) → ℤ)) γ w ρ (m + ρ / 2 * ∑ i, w i)
        (fun _ ↦ 1) a b * freeKernelBlock γ w ρ m b.1 a'.1 b.2 a'.2 =
      if a = a' then 1 else 0 := by
  rw [finsum_chamberDirac_mul]
  have h := congrFun (congrFun (freeChamberKernel_row γ w ρ hn hγ hγγ hw hρ hw0 hm0 hm1
    (a.1.1 - a'.1.1)) (((), a.1.2), a.2)) (((), a'.1.2), a'.2)
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, of_apply, smul_eq_mul,
    symbolHopping_mul_apply] at h
  simp only [freeKernelBlock, submatrix_apply, bondPhase_one, Circle.coe_one, one_mul,
    chamberNeighbor_snd]
  have hN : ∀ i, (chamberNeighbor (AddMonoidHom.id (Fin (n + 1) → ℤ)) a.1 i).1 - a'.1.1 =
      a.1.1 - a'.1.1 + a.1.2 • translationPart (wallReflection i) := fun i ↦ by
    change a.1.1 + a.1.2 • translationPart (wallReflection i) - a'.1.1 = _
    abel
  simp only [hN]
  push_cast at h ⊢
  rw [h]
  rcases a with ⟨⟨c, g⟩, α⟩
  rcases a' with ⟨⟨c', g'⟩, β⟩
  by_cases hc : c - c' = 0
  · simp [Matrix.one_apply, sub_eq_zero.1 hc]
  · rw [ite_eq_right hc, Matrix.zero_apply,
      ite_eq_right fun h' ↦ hc (sub_eq_zero.2 (congrArg (·.1.1) h'))]

/-- **FBM1 (L717–718), `G_m 𝒟 = 1`**: `∑_b G_m(a, b) 𝒟(b, a') = δ_{a a'}` (each column of `𝒟`
is finite); the bond `a'^{(i)} → a'` has displacement `-(g' • t_i)`
(`mul_right_smul_translationPart_wallReflection`). -/
theorem finsum_freeKernelBlock_mul_chamberDirac (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) {m : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (a a' : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s) :
    ∑ᶠ b, freeKernelBlock γ w ρ m a.1 b.1 a.2 b.2 *
        chamberDirac (AddMonoidHom.id (Fin (n + 1) → ℤ)) γ w ρ (m + ρ / 2 * ∑ i, w i)
          (fun _ ↦ 1) b a' =
      if a = a' then 1 else 0 := by
  rw [finsum_mul_chamberDirac]
  have h := congrFun (congrFun (freeChamberKernel_column γ w ρ hn hγ hγγ hw hρ hw0 hm0 hm1
    (a.1.1 - a'.1.1)) (((), a.1.2), a.2)) (((), a'.1.2), a'.2)
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    mul_symbolHopping_apply, of_apply, mul_right_smul_translationPart_wallReflection,
    ← sub_eq_add_neg] at h
  simp only [freeKernelBlock, submatrix_apply, bondPhase_one, Circle.coe_one, one_mul,
    chamberNeighbor_snd]
  have hN : ∀ i, a.1.1 - (chamberNeighbor (AddMonoidHom.id (Fin (n + 1) → ℤ)) a'.1 i).1 =
      a.1.1 - a'.1.1 - a'.1.2 • translationPart (wallReflection i) := fun i ↦ by
    change a.1.1 - (a'.1.1 + a'.1.2 • translationPart (wallReflection i)) = _
    abel
  simp only [hN]
  push_cast at h ⊢
  rw [mul_comm (freeChamberKernel γ w ρ m (a.1.1 - a'.1.1) _ _), h]
  rcases a with ⟨⟨c, g⟩, α⟩
  rcases a' with ⟨⟨c', g'⟩, β⟩
  by_cases hc : c - c' = 0
  · simp [Matrix.one_apply, sub_eq_zero.1 hc]
  · rw [ite_eq_right hc, Matrix.zero_apply,
      ite_eq_right fun h' ↦ hc (sub_eq_zero.2 (congrArg (·.1.1) h'))]

/-- **FBM1 (L717–718) on finitely supported functions, `𝒟 (G_m f) = f`.** -/
theorem finsum_chamberDirac_mul_finsum_freeKernelBlock (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) {m : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) {f : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s → ℂ}
    (hf : (support f).Finite) (a : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s) :
    ∑ᶠ b, chamberDirac (AddMonoidHom.id (Fin (n + 1) → ℤ)) γ w ρ (m + ρ / 2 * ∑ i, w i)
        (fun _ ↦ 1) a b * ∑ᶠ b', freeKernelBlock γ w ρ m b.1 b'.1 b.2 b'.2 * f b' = f a := by
  classical
  set D := chamberDirac (AddMonoidHom.id (Fin (n + 1) → ℤ)) γ w ρ (m + ρ / 2 * ∑ i, w i)
    (fun _ ↦ 1)
  set T := hf.toFinset
  have hT : ∀ b : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s,
      ∑ᶠ b', freeKernelBlock γ w ρ m b.1 b'.1 b.2 b'.2 * f b' =
      ∑ b' ∈ T, freeKernelBlock γ w ρ m b.1 b'.1 b.2 b'.2 * f b' := fun b ↦
    finsum_eq_sum_of_support_subset _ fun b' hb' ↦ by
      simpa [T] using Function.support_mul_subset_right _ _ hb'
  simp only [hT, Finset.mul_sum]
  rw [finsum_sum_comm _ _ fun b' _ ↦ (finite_support_chamberDirac_row _ γ w ρ _ _ a).subset
    fun b hb ↦ Function.support_mul_subset_left _ _ hb]
  simp only [← mul_assoc]
  have hrow : ∀ b' ∈ T, ∑ᶠ b, D a b * freeKernelBlock γ w ρ m b.1 b'.1 b.2 b'.2 * f b' =
      (if a = b' then 1 else 0) * f b' := fun b' _ ↦ by
    rw [← finsum_mul, finsum_chamberDirac_mul_freeKernelBlock γ w ρ hn hγ hγγ hw hρ hw0 hm0 hm1]
  rw [Finset.sum_congr rfl hrow]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Set.Finite.mem_toFinset, T]
  split_ifs with ha
  · rfl
  · exact (Function.notMem_support.1 ha).symm

/-- **FBM1 (L717–718) on finitely supported functions, `G_m (𝒟 f) = f`.** -/
theorem finsum_freeKernelBlock_mul_finsum_chamberDirac (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) {m : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) {f : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s → ℂ}
    (hf : (support f).Finite) (a : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s) :
    ∑ᶠ b, freeKernelBlock γ w ρ m a.1 b.1 a.2 b.2 *
        ∑ᶠ b', chamberDirac (AddMonoidHom.id (Fin (n + 1) → ℤ)) γ w ρ (m + ρ / 2 * ∑ i, w i)
          (fun _ ↦ 1) b b' * f b' = f a := by
  classical
  set D := chamberDirac (AddMonoidHom.id (Fin (n + 1) → ℤ)) γ w ρ (m + ρ / 2 * ∑ i, w i)
    (fun _ ↦ 1)
  set T := hf.toFinset
  have hT : ∀ b : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s,
      ∑ᶠ b', D b b' * f b' = ∑ b' ∈ T, D b b' * f b' := fun b ↦
    finsum_eq_sum_of_support_subset _ fun b' hb' ↦ by
      simpa [T] using Function.support_mul_subset_right _ _ hb'
  simp only [hT, Finset.mul_sum]
  rw [finsum_sum_comm _ _ fun b' _ ↦ (finite_support_chamberDirac_column _ γ w ρ _ _ b').subset
    fun b hb ↦ Function.support_mul_subset_left _ _ (Function.support_mul_subset_right _ _ hb)]
  simp only [← mul_assoc]
  have hcol : ∀ b' ∈ T, ∑ᶠ b, freeKernelBlock γ w ρ m a.1 b.1 a.2 b.2 * D b b' * f b' =
      (if a = b' then 1 else 0) * f b' := fun b' _ ↦ by
    rw [← finsum_mul, finsum_freeKernelBlock_mul_chamberDirac γ w ρ hn hγ hγγ hw hρ hw0 hm0 hm1]
  rw [Finset.sum_congr rfl hcol]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Set.Finite.mem_toFinset, T]
  split_ifs with ha
  · rfl
  · exact (Function.notMem_support.1 ha).symm

end AffineSignedPerm
