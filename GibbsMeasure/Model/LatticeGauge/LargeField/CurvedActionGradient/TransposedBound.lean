/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.CurrentBound

/-!
# The transposed terms of (88)–(89) through the kernel package

T. Bałaban, CMP 102 (1985), 277, (88)–(89), p. 291: a continuous bilinear form `P` tested on
`H D′(A′) δ_l u` through a row family of order `s_p^{d-4}` is `O(‖A′‖²) ℓ(l)⁻³ ‖u‖`, by the
transposed clause of `exists_linearizingMap_structureNewCoordC_spec_kernel_of_layer` at `r = d - 4`.

* `exists_norm_bilinear_linearizingMap_fderiv_le_cube_of_family`: the term of (89) at the print's
  order, `‖P(H D(A′))(H D′(A′) δ_l u)‖ ≤ K ‖A′‖³ ℓ(l)⁻³ ‖u‖`;
* `exists_norm_bilinear_linearizingMap_fderiv_le_sq_of_family`: the term of (89),
  `‖P(H D(A′))(H D′(A′) δ_l u)‖ ≤ K ‖A′‖² ℓ(l)⁻³ ‖u‖`, a reduction to the package's hypotheses on
  `H` and the row family of `P(H w)(H δ_p ·)`;
* `exists_norm_bilinear_toFun_fderiv_linearizingMap_le_sq_of_family`: the transposed term of
  (88), `‖P(A′)(H D′(A′) δ_l u)‖ ≤ K ‖A′‖² ℓ(l)⁻³ ‖u‖`, the same reduction with the row family of
  `P(A″)(H δ_p ·)`;
* `exists_norm_apply_sub_toFun_fderiv_linearizingMap_le_of_dual`: the term (90), a functional `f`
  with `‖f h‖ ≤ ε₁ ∑_l ℓ(l)⁻³ ‖h(l)‖` tested on `δ_l u - H D′(A′) δ_l u`.
-/

@[expose] public section

open Metric

namespace LatticeGauge

/-- A reduction of the term of CMP 102, (89), at the order of the print: under the hypotheses of the
kernel package on `H` and the row family `‖P(H w)(H δ_p u)‖ ≤ C₉ ‖w‖ s_p^{d-4} ‖u‖`, with `a₃`
chosen before the volume, the depth, the domains, the background, `H`, `P` and `ζ`,
`‖P(H D(A′))(H D′(A′) δ_l u)‖ ≤ K ‖A′‖³ ℓ(l)⁻³ ‖u‖` for `‖A′‖ < a₃`. -/
theorem exists_norm_bilinear_linearizingMap_fderiv_le_cube_of_family
    {ι A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] [Fintype ι]
    [LinearOrder ι] [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C ≥ 0, ∃ C₂ ≥ 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ B₀ : ℝ, 0 < B₀ → ∀ δ g : ℝ, 0 ≤ δ →
      0 < g → ∃ a₃ > 0, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / Multiscale.layerScale L K Ω p.site ^ 2) →
      ∀ (κ : Type*) [Fintype κ]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A),
      (∀ l, Multiscale.layerScale L K Ω l.site ≤ S.weight l) →
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S),
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) c.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) c.1 : A) = w j c) →
      ‖H‖ ≤ B₀ → ∀ δ₀ : ℝ,
      (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (H fun j c ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩) l‖ ≤
          B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) →
      Real.log L / (ϱ - 1) ≤ δ₀ - (δ + g) → Real.log L / (ϱ - 1) ≤ g / 2 →
      2 * Fintype.card ι * Real.log L ≤ g / 2 / 4 / 2 * (ϱ - 1) →
      ∀ ζ : ℝ, 0 < ζ → Real.log L / (ϱ - 1) ≤ ζ / 2 →
      2 * Fintype.card ι * Real.log L ≤ ζ / 2 / 4 / 2 * (ϱ - 1) →
      ζ + ((Fintype.card ι : ℤ) - 4).natAbs * (Real.log L / (ϱ - 1)) ≤ δ →
      ∀ (P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
          (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ) (C₉ : ℝ), 0 ≤ C₉ →
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
          (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (u : A),
        ‖P (ScaledSup.toFun (H w)) (ScaledSup.toFun (H fun j c ↦
            (Pi.single p u : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩))‖ ≤
          C₉ * ‖w‖ * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖u‖) →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      ∀ A' : ScaledSup S, ‖A'‖ < a₃ →
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
        ‖P (ScaledSup.toFun (H (D A')))
            (ScaledSup.toFun (H (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤
          (L : ℝ) ^ ((Fintype.card ι : ℤ) - 4).natAbs *
              (L * (2 * Fintype.card ι * (L * (1 + 2 / (ζ / 2)) *
                Multiscale.layerSumConst (Fintype.card ι) L (ζ / 2 / 4)))) *
              (4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L +
                Fintype.card ι))) * (C₉ * (4 * C₂)) *
            ‖A'‖ ^ 3 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨α₀, hα₀, C₂, hC₂, c₄, hc₄, C, hC, ρT, hρT, ρc, hρc, M, hM, ν₁, ϱ₀, HP⟩ :=
    exists_linearizingMap_structureNewCoordC_spec_kernel_of_layer (ι := ι) (A := A) hL
  refine ⟨α₀, hα₀, C, hC, C₂, hC₂, ν₁, ϱ₀, fun B₀ hB₀ δ g hδ hg ↦ ?_⟩
  obtain ⟨a₃, ha₃, hc₄', hεC, ha1, ha2, ha3, ha4, ha5⟩ :=
    exists_pos_radius_linearizingMap_structureNewCoordC_spec (ι := ι) (L := L) (δ := δ) hC₂ hc₄
      hC hρT hρc hM hB₀ hg
  refine ⟨a₃, ha₃, fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hWp κ _ S hS H hH hHB δ₀ hker hθ hθg
    hcond ζ hζ hθζ hcondζ hζr P C₉ hC₉ hfam ↦ ?_⟩
  intro Φ D A' hA' l u
  have hP := HP N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hWp κ S hS H B₀ hH hHB hB₀ a₃ ha₃ hc₄' hεC
  have hT := (hP.2.2.2.2 δ₀ δ g hδ hg hker hθ hθg hcond ha1 ha2 ha3 ha4 ha5).2 ζ hζ hθζ
    hcondζ ((Fintype.card ι : ℤ) - 4) hζr A' hA'
  have h55 : ‖D A'‖ ≤ 4 * C₂ * ‖A'‖ ^ 2 := (hP.2.1 A' (mem_ball_zero_iff.2 hA')).2.1
  obtain ⟨φ, hφ⟩ : ∃ φ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A →L[ℂ] ℂ, ∀ p w,
      φ p w = P (ScaledSup.toFun (H (D A'))) (ScaledSup.toFun (H fun j c ↦
          (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩)) :=
    ⟨fun p ↦ (P (ScaledSup.toFun (H (D A')))).comp
      ((ScaledSup.equiv S : ScaledSup S →L[ℂ]
        (LatticeLink (ι → ZMod (towerSize L N K)) ι → A)).comp
        (H.comp (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun c ↦
          (ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦ A) ⟨j, c⟩).comp
            (ContinuousLinearMap.single ℂ
              (fun _ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦ A) p)))),
      fun _ _ ↦ rfl⟩
  have hM' : 0 ≤ C₉ * ‖D A'‖ := mul_nonneg hC₉ (norm_nonneg _)
  have hφb : ∀ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), ‖φ p‖ ≤
      (C₉ * ‖D A'‖) * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) := by
    intro p
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hM' (zpow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _)) fun w ↦ ?_
    rw [hφ]
    exact hfam (D A') p w
  have hb := (hT ℂ φ _ hM' hφb l u).1
  have hsum := apply_toFun_eq_sum_apply_toFun_single S H (P (ScaledSup.toFun (H (D A'))))
    (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)))
  have hℓpos := Multiscale.layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L))
    l.site
  have hℓ := zpow_sub_four_mul_div_pow_eq_inv_pow_three hℓpos.ne' (Fintype.card ι)
  have hS0 := Multiscale.layerSumConst_nonneg (Fintype.card ι) L (ζ / 2 / 4)
  have hK0 : 0 ≤ (L : ℝ) ^ ((Fintype.card ι : ℤ) - 4).natAbs *
      (L * (2 * Fintype.card ι * (L * (1 + 2 / (ζ / 2)) *
        Multiscale.layerSumConst (Fintype.card ι) L (ζ / 2 / 4)))) *
      (4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι))) := by
    positivity
  have hcube : ‖A'‖ * ‖D A'‖ ≤ 4 * C₂ * ‖A'‖ ^ 3 :=
    (mul_le_mul_of_nonneg_left h55 (norm_nonneg A')).trans_eq (by ring)
  have hinv : 0 ≤ (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ :=
    inv_nonneg.2 (pow_nonneg hℓpos.le 3)
  calc ‖P (ScaledSup.toFun (H (D A')))
          (ScaledSup.toFun (H (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)))))‖ =
        ‖∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          φ p (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)) p.1 p.2)‖ := by
        rw [hsum]
        exact congrArg norm (Finset.sum_congr rfl fun p _ ↦ (hφ p _).symm)
    _ ≤ _ := hb
    _ = (L : ℝ) ^ ((Fintype.card ι : ℤ) - 4).natAbs *
          (L * (2 * Fintype.card ι * (L * (1 + 2 / (ζ / 2)) *
            Multiscale.layerSumConst (Fintype.card ι) L (ζ / 2 / 4)))) *
          (4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι))) *
          C₉ * (‖A'‖ * ‖D A'‖) * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
        rw [← hℓ]
        ring
    _ ≤ (L : ℝ) ^ ((Fintype.card ι : ℤ) - 4).natAbs *
          (L * (2 * Fintype.card ι * (L * (1 + 2 / (ζ / 2)) *
            Multiscale.layerSumConst (Fintype.card ι) L (ζ / 2 / 4)))) *
          (4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι))) *
          C₉ * (4 * C₂ * ‖A'‖ ^ 3) * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcube (mul_nonneg hK0 hC₉)) hinv) (norm_nonneg u)
    _ = _ := by ring

/-- A reduction of the term of CMP 102, (89), to the hypotheses of the kernel package on `H`
((45), `‖H‖ ≤ B₀`, the kernel value bound, the rates) and the row family
`‖P(H w)(H δ_p u)‖ ≤ C₉ ‖w‖ s_p^{d-4} ‖u‖`: with `a₃` chosen before the volume, the depth, the
domains, the background, `H`, `P` and `ζ`, `‖P(H D(A′))(H D′(A′) δ_l u)‖ ≤ K ‖A′‖² ℓ(l)⁻³ ‖u‖` for
`‖A′‖ < a₃`. -/
theorem exists_norm_bilinear_linearizingMap_fderiv_le_sq_of_family
    {ι A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] [Fintype ι]
    [LinearOrder ι] [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C ≥ 0, ∃ C₂ ≥ 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ B₀ : ℝ, 0 < B₀ → ∀ δ g : ℝ, 0 ≤ δ →
      0 < g → ∃ a₃ > 0, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / Multiscale.layerScale L K Ω p.site ^ 2) →
      ∀ (κ : Type*) [Fintype κ]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A),
      (∀ l, Multiscale.layerScale L K Ω l.site ≤ S.weight l) →
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S),
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) c.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) c.1 : A) = w j c) →
      ‖H‖ ≤ B₀ → ∀ δ₀ : ℝ,
      (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (H fun j c ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩) l‖ ≤
          B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) →
      Real.log L / (ϱ - 1) ≤ δ₀ - (δ + g) → Real.log L / (ϱ - 1) ≤ g / 2 →
      2 * Fintype.card ι * Real.log L ≤ g / 2 / 4 / 2 * (ϱ - 1) →
      ∀ ζ : ℝ, 0 < ζ → Real.log L / (ϱ - 1) ≤ ζ / 2 →
      2 * Fintype.card ι * Real.log L ≤ ζ / 2 / 4 / 2 * (ϱ - 1) →
      ζ + ((Fintype.card ι : ℤ) - 4).natAbs * (Real.log L / (ϱ - 1)) ≤ δ →
      ∀ (P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
          (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ) (C₉ : ℝ), 0 ≤ C₉ →
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
          (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (u : A),
        ‖P (ScaledSup.toFun (H w)) (ScaledSup.toFun (H fun j c ↦
            (Pi.single p u : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩))‖ ≤
          C₉ * ‖w‖ * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖u‖) →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      ∀ A' : ScaledSup S, ‖A'‖ < a₃ →
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
        ‖P (ScaledSup.toFun (H (D A')))
            (ScaledSup.toFun (H (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤
          (L : ℝ) ^ ((Fintype.card ι : ℤ) - 4).natAbs *
              (L * (2 * Fintype.card ι * (L * (1 + 2 / (ζ / 2)) *
                Multiscale.layerSumConst (Fintype.card ι) L (ζ / 2 / 4)))) *
              (4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L +
                Fintype.card ι))) * (C₉ * (4 * C₂ * a₃)) *
            ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨α₀, hα₀, C, hC, C₂, hC₂, ν₁, ϱ₀, HC⟩ :=
    exists_norm_bilinear_linearizingMap_fderiv_le_cube_of_family (ι := ι) (A := A) hL
  refine ⟨α₀, hα₀, C, hC, C₂, hC₂, ν₁, ϱ₀, fun B₀ hB₀ δ g hδ hg ↦ ?_⟩
  obtain ⟨a₃, ha₃, HA⟩ := HC B₀ hB₀ δ g hδ hg
  refine ⟨a₃, ha₃, fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hWp κ _ S hS H hH hHB δ₀ hker hθ hθg
    hcond ζ hζ hθζ hcondζ hζr P C₉ hC₉ hfam ↦ ?_⟩
  intro Φ D A' hA' l u
  have h := HA N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hWp κ S hS H hH hHB δ₀ hker hθ hθg hcond ζ hζ hθζ
    hcondζ hζr P C₉ hC₉ hfam A' hA' l u
  have hS0 := Multiscale.layerSumConst_nonneg (Fintype.card ι) L (ζ / 2 / 4)
  have hK0 : 0 ≤ (L : ℝ) ^ ((Fintype.card ι : ℤ) - 4).natAbs *
      (L * (2 * Fintype.card ι * (L * (1 + 2 / (ζ / 2)) *
        Multiscale.layerSumConst (Fintype.card ι) L (ζ / 2 / 4)))) *
      (4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι))) := by
    positivity
  have hℓpos := Multiscale.layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L))
    l.site
  have hinv : 0 ≤ (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ :=
    inv_nonneg.2 (pow_nonneg hℓpos.le 3)
  have key : ‖A'‖ ^ 3 ≤ a₃ * ‖A'‖ ^ 2 :=
    (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hA'.le (sq_nonneg ‖A'‖))
  have hc0 : 0 ≤ C₉ * (4 * C₂) := mul_nonneg hC₉ (mul_nonneg (by norm_num) hC₂)
  refine h.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left key (mul_nonneg hK0 hc0)) hinv) (norm_nonneg u)) ?_)
  ring

/-- A reduction of the transposed term of CMP 102, (88), to the hypotheses of the kernel package
on `H` ((45), `‖H‖ ≤ B₀`, the kernel value bound, the rates) and the row family
`‖P(A″)(H δ_p u)‖ ≤ C₈ ‖A″‖ s_p^{d-4} ‖u‖`: with `a₃` chosen before the volume, the depth, the
domains, the background, `H`, `P` and `ζ`, `‖P(A′)(H D′(A′) δ_l u)‖ ≤ K ‖A′‖² ℓ(l)⁻³ ‖u‖` for
`‖A′‖ < a₃`. -/
theorem exists_norm_bilinear_toFun_fderiv_linearizingMap_le_sq_of_family
    {ι A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] [Fintype ι]
    [LinearOrder ι] [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C ≥ 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ B₀ : ℝ, 0 < B₀ → ∀ δ g : ℝ, 0 ≤ δ →
      0 < g → ∃ a₃ > 0, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / Multiscale.layerScale L K Ω p.site ^ 2) →
      ∀ (κ : Type*) [Fintype κ]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A),
      (∀ l, Multiscale.layerScale L K Ω l.site ≤ S.weight l) →
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S),
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) c.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) c.1 : A) = w j c) →
      ‖H‖ ≤ B₀ → ∀ δ₀ : ℝ,
      (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (H fun j c ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩) l‖ ≤
          B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) →
      Real.log L / (ϱ - 1) ≤ δ₀ - (δ + g) → Real.log L / (ϱ - 1) ≤ g / 2 →
      2 * Fintype.card ι * Real.log L ≤ g / 2 / 4 / 2 * (ϱ - 1) →
      ∀ ζ : ℝ, 0 < ζ → Real.log L / (ϱ - 1) ≤ ζ / 2 →
      2 * Fintype.card ι * Real.log L ≤ ζ / 2 / 4 / 2 * (ϱ - 1) →
      ζ + ((Fintype.card ι : ℤ) - 4).natAbs * (Real.log L / (ϱ - 1)) ≤ δ →
      ∀ (P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
          (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ) (C₈ : ℝ), 0 ≤ C₈ →
      (∀ (A'' : ScaledSup S) (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (u : A),
        ‖P (ScaledSup.toFun A'') (ScaledSup.toFun (H fun j c ↦
            (Pi.single p u : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩))‖ ≤
          C₈ * ‖A''‖ * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖u‖) →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      ∀ A' : ScaledSup S, ‖A'‖ < a₃ →
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
        ‖P (ScaledSup.toFun A')
            (ScaledSup.toFun (H (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤
          (L : ℝ) ^ ((Fintype.card ι : ℤ) - 4).natAbs *
              (L * (2 * Fintype.card ι * (L * (1 + 2 / (ζ / 2)) *
                Multiscale.layerSumConst (Fintype.card ι) L (ζ / 2 / 4)))) *
              (4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L +
                Fintype.card ι))) * C₈ *
            ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨α₀, hα₀, C₂, hC₂, c₄, hc₄, C, hC, ρT, hρT, ρc, hρc, M, hM, ν₁, ϱ₀, HP⟩ :=
    exists_linearizingMap_structureNewCoordC_spec_kernel_of_layer (ι := ι) (A := A) hL
  refine ⟨α₀, hα₀, C, hC, ν₁, ϱ₀, fun B₀ hB₀ δ g hδ hg ↦ ?_⟩
  obtain ⟨a₃, ha₃, hc₄', hεC, ha1, ha2, ha3, ha4, ha5⟩ :=
    exists_pos_radius_linearizingMap_structureNewCoordC_spec (ι := ι) (L := L) (δ := δ) hC₂ hc₄
      hC hρT hρc hM hB₀ hg
  refine ⟨a₃, ha₃, fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hWp κ _ S hS H hH hHB δ₀ hker hθ hθg
    hcond ζ hζ hθζ hcondζ hζr P C₈ hC₈ hfam ↦ ?_⟩
  intro Φ D A' hA' l u
  have hP := HP N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hWp κ S hS H B₀ hH hHB hB₀ a₃ ha₃ hc₄' hεC
  have hT := (hP.2.2.2.2 δ₀ δ g hδ hg hker hθ hθg hcond ha1 ha2 ha3 ha4 ha5).2 ζ hζ hθζ
    hcondζ ((Fintype.card ι : ℤ) - 4) hζr A' hA'
  obtain ⟨φ, hφ⟩ : ∃ φ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A →L[ℂ] ℂ, ∀ p w,
      φ p w = P (ScaledSup.toFun A') (ScaledSup.toFun (H fun j c ↦
          (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩)) :=
    ⟨fun p ↦ (P (ScaledSup.toFun A')).comp
      ((ScaledSup.equiv S : ScaledSup S →L[ℂ]
        (LatticeLink (ι → ZMod (towerSize L N K)) ι → A)).comp
        (H.comp (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun c ↦
          (ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦ A) ⟨j, c⟩).comp
            (ContinuousLinearMap.single ℂ
              (fun _ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦ A) p)))),
      fun _ _ ↦ rfl⟩
  have hM' : 0 ≤ C₈ * ‖A'‖ := mul_nonneg hC₈ (norm_nonneg _)
  have hφb : ∀ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), ‖φ p‖ ≤
      (C₈ * ‖A'‖) * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) := by
    intro p
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hM' (zpow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _)) fun w ↦ ?_
    rw [hφ]
    exact hfam A' p w
  have hb := (hT ℂ φ _ hM' hφb l u).1
  have hsum := apply_toFun_eq_sum_apply_toFun_single S H (P (ScaledSup.toFun A'))
    (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)))
  have hℓpos := Multiscale.layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L))
    l.site
  have hℓ := zpow_sub_four_mul_div_pow_eq_inv_pow_three hℓpos.ne' (Fintype.card ι)
  calc ‖P (ScaledSup.toFun A')
          (ScaledSup.toFun (H (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)))))‖ =
        ‖∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          φ p (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)) p.1 p.2)‖ := by
        rw [hsum]
        exact congrArg norm (Finset.sum_congr rfl fun p _ ↦ (hφ p _).symm)
    _ ≤ _ := hb
    _ = _ := by
        rw [← hℓ]
        ring

/-- A reduction of the term (90) of CMP 102 (and of the functional derivatives of (91)–(96)) to
the hypotheses of the kernel package on `H` and a bound `‖f h‖ ≤ ε₁ ∑_l ℓ(l)⁻³ ‖h(l)‖` of the
functional `f` (the derivative of the Taylor remainder at `χ = A′ - H D(A′)`): with `a₃` chosen
before the volume, the depth, the domains, the background, `H`, `f` and the rates,
`‖f(δ_l u - H D′(A′) δ_l u)‖ ≤ (1 + K ‖A′‖) ε₁ ℓ(l)⁻³ ‖u‖` for `‖A′‖ < a₃`. -/
theorem exists_norm_apply_sub_toFun_fderiv_linearizingMap_le_of_dual
    {ι A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] [Fintype ι]
    [LinearOrder ι] [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C ≥ 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ B₀ : ℝ, 0 < B₀ → ∀ δ g : ℝ, 0 ≤ δ →
      0 < g → ∃ a₃ > 0, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / Multiscale.layerScale L K Ω p.site ^ 2) →
      ∀ (κ : Type*) [Fintype κ]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A),
      (∀ l, Multiscale.layerScale L K Ω l.site ≤ S.weight l) →
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S),
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) c.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) c.1 : A) = w j c) →
      ‖H‖ ≤ B₀ → ∀ δ₀ : ℝ,
      (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (H fun j c ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩) l‖ ≤
          B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) →
      Real.log L / (ϱ - 1) ≤ δ₀ - (δ + g) → Real.log L / (ϱ - 1) ≤ g / 2 →
      2 * Fintype.card ι * Real.log L ≤ g / 2 / 4 / 2 * (ϱ - 1) →
      ∀ ζ : ℝ, 0 < ζ → Real.log L / (ϱ - 1) ≤ ζ / 2 →
      2 * Fintype.card ι * Real.log L ≤ ζ / 2 / 4 / 2 * (ϱ - 1) →
      ζ + ((Fintype.card ι : ℤ) - 4).natAbs * (Real.log L / (ϱ - 1)) ≤ δ →
      ∀ ν : ℝ, 0 < ν → ν + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ₀ →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      ∀ A' : ScaledSup S, ‖A'‖ < a₃ →
      ∀ (f : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ) (ε₁ : ℝ), 0 ≤ ε₁ →
      (∀ h, ‖f h‖ ≤ ε₁ * ∑ l, (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖h l‖) →
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
        ‖f (ScaledSup.toFun (ScaledSup.ofFun S (Pi.single l u)) -
            ScaledSup.toFun (H (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤
          (1 + (L : ℝ) ^ ((Fintype.card ι : ℤ) - 4).natAbs *
              (L * (2 * Fintype.card ι * (L * (1 + 2 / (ζ / 2)) *
                Multiscale.layerSumConst (Fintype.card ι) L (ζ / 2 / 4)))) *
              (4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L +
                Fintype.card ι))) *
              (B₀ * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
                Multiscale.layerSumConst (Fintype.card ι) L ν) * ‖A'‖) *
            ε₁ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨α₀, hα₀, C₂, hC₂, c₄, hc₄, C, hC, ρT, hρT, ρc, hρc, M, hM, ν₁, ϱ₀, HP⟩ :=
    exists_linearizingMap_structureNewCoordC_spec_kernel_of_layer (ι := ι) (A := A) hL
  refine ⟨α₀, hα₀, C, hC, ν₁, max ϱ₀ 2, fun B₀ hB₀ δ g hδ hg ↦ ?_⟩
  obtain ⟨a₃, ha₃, hc₄', hεC, ha1, ha2, ha3, ha4, ha5⟩ :=
    exists_pos_radius_linearizingMap_structureNewCoordC_spec (ι := ι) (L := L) (δ := δ) hC₂ hc₄
      hC hρT hρc hM hB₀ hg
  refine ⟨a₃, ha₃, fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hWp κ _ S hS H hH hHB δ₀ hker hθ hθg
    hcond ζ hζ hθζ hcondζ hζr ν hν hνδ hcondν ↦ ?_⟩
  intro Φ D A' hA' f ε₁ hε₁ hf l u
  have hϱ1 : 1 < ϱ := one_lt_two.trans_le ((le_max_right _ _).trans hϱ)
  have hP := HP N K Mc hN ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α hα hαα hWp κ S hS H B₀ hH
    hHB hB₀ a₃ ha₃ hc₄' hεC
  have hT := (hP.2.2.2.2 δ₀ δ g hδ hg hker hθ hθg hcond ha1 ha2 ha3 ha4 ha5).2 ζ hζ hθζ
    hcondζ ((Fintype.card ι : ℤ) - 4) hζr A' hA'
  obtain ⟨φ, hφ⟩ : ∃ φ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A →L[ℂ] ℂ, ∀ p w,
      φ p w = f (ScaledSup.toFun (H fun j c ↦
          (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩)) :=
    ⟨fun p ↦ f.comp
      ((ScaledSup.equiv S : ScaledSup S →L[ℂ]
        (LatticeLink (ι → ZMod (towerSize L N K)) ι → A)).comp
        (H.comp (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun c ↦
          (ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦ A) ⟨j, c⟩).comp
            (ContinuousLinearMap.single ℂ
              (fun _ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦ A) p)))),
      fun _ _ ↦ rfl⟩
  have hM' : 0 ≤ ε₁ * B₀ * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
      Multiscale.layerSumConst (Fintype.card ι) L ν :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hε₁ hB₀.le) (Nat.cast_nonneg _))
      (pow_nonneg (Nat.cast_nonneg L) _)) (Multiscale.layerSumConst_nonneg _ _ _)
  have hφb : ∀ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), ‖φ p‖ ≤
      (ε₁ * B₀ * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
        Multiscale.layerSumConst (Fintype.card ι) L ν) *
        ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) := by
    intro p
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hM' (zpow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _)) fun w ↦ ?_
    rw [hφ]
    exact norm_apply_toFun_single_le_of_current hΩ hϱ1 S H hB₀.le hker f hε₁ hf hν hνδ hcondν
      p w
  have hb := (hT ℂ φ _ hM' hφb l u).1
  have hsum := apply_toFun_eq_sum_apply_toFun_single S H f
    (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)))
  have hℓpos := Multiscale.layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L))
    l.site
  have hℓ := zpow_sub_four_mul_div_pow_eq_inv_pow_three hℓpos.ne' (Fintype.card ι)
  have h1 : ‖f (ScaledSup.toFun (ScaledSup.ofFun S (Pi.single l u)))‖ ≤
      ε₁ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
    refine (hf _).trans_eq ?_
    rw [Finset.sum_eq_single l (fun l' _ hl' ↦ by
      simp only [ScaledSup.toFun, ScaledSup.ofFun, Pi.single_eq_of_ne hl', norm_zero, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ l) h)]
    simp only [ScaledSup.toFun, ScaledSup.ofFun, Pi.single_eq_same]
    ring
  have h2 : ‖f (ScaledSup.toFun (H (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤
      (L : ℝ) ^ ((Fintype.card ι : ℤ) - 4).natAbs *
          (L * (2 * Fintype.card ι * (L * (1 + 2 / (ζ / 2)) *
            Multiscale.layerSumConst (Fintype.card ι) L (ζ / 2 / 4)))) *
          (4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι))) *
          (B₀ * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
            Multiscale.layerSumConst (Fintype.card ι) L ν) * ‖A'‖ *
        ε₁ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
    calc ‖f (ScaledSup.toFun (H (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)))))‖ =
          ‖∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
            φ p (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)) p.1 p.2)‖ := by
          rw [hsum]
          exact congrArg norm (Finset.sum_congr rfl fun p _ ↦ (hφ p _).symm)
      _ ≤ _ := hb
      _ = _ := by
          rw [← hℓ]
          ring
  rw [map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-- info:
'LatticeGauge.exists_norm_bilinear_linearizingMap_fderiv_le_cube_of_family'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_bilinear_linearizingMap_fderiv_le_cube_of_family

/-- info:
'LatticeGauge.exists_norm_bilinear_linearizingMap_fderiv_le_sq_of_family'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_bilinear_linearizingMap_fderiv_le_sq_of_family

/-- info:
'LatticeGauge.exists_norm_bilinear_toFun_fderiv_linearizingMap_le_sq_of_family'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_bilinear_toFun_fderiv_linearizingMap_le_sq_of_family

/-- info:
'LatticeGauge.exists_norm_apply_sub_toFun_fderiv_linearizingMap_le_of_dual'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_apply_sub_toFun_fderiv_linearizingMap_le_of_dual

end LatticeGauge
