/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerBackgroundSystemBare

/-!
# The physical lift of the new-average system and the derivative of the chart

T. Bałaban, CMP 102 (1985), 255 (CMP 102b), (45) (PDF p. 285): the source operator `H` has
`L^jηQ_jHB = B on Λ_j`; CMP 99 (1985), 389 (CMP 99b), (3.13)–(3.15) (PDF pp. 392–393): the
linear part `Q_j(U)` of the continued chart `Q_j(U, ·)`. At the background system
`towerBackgroundSystem` of the new-average chart on the reduced rows, with
`Φ = scaledStructureNewCoordC contourFamily U₀ (reducedRows L N K Ω) ξ`, `ξ = L^{-K}` (the
scaled rows `(L^{K-i} ξ)⁻¹ Q_{K-i}(U₀, ·)` of (3.14)), and `E A = ξ A` extended by zero from the
inner bonds of `Ω₀`:

* `exists_towerBackgroundSystem_physicalMean_apply`: at a background whose loops of every level
  are within `r` of `1` (`TowerLoopsNear`, `r` depending on the matrix algebra and `L` only),
  `Φ` and the constraint are differentiable at `0`, and `Q A = toTraceless (Φ′(0) (E A))` row by
  row (the chain rule);
* `exists_toTraceless_fderiv_physicalLift`: where `Q 𝖦 Qᵀ` is invertible,
  `toTraceless (Φ′(0) (E 𝖧 v)) = v` (`BackgroundSystem.physicalMean_comp_physicalLift`);
* `exists_towerBackgroundSystem_physicalMean_last`: on a bare reduced row, `Q` is the evaluation.

Said first: the rows are read through their traceless part (`toTraceless`); the trace part of
`Φ′(0)` on traceless fields is not stated here. No bound on `𝖧` and no instance of the
invertibility of `Q 𝖦 Qᵀ`.
-/

@[expose] public section

open Filter Topology

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}
  [NeZero L]

/-- Said first: the rows are read through their traceless part.

**The physical average of the new-average system is the derivative of the scaled chart** (CMP 99b
(3.13)–(3.15), PDF pp. 392–393; CMP 98 (124)): there is `r > 0`, depending on the matrix algebra
and `L` only, such that at every background `U₀` whose loops of every level are within `r` of
`1`, the scaled rows `Φ = scaledStructureNewCoordC contourFamily U₀ (reducedRows L N K Ω) ξ`
(`ξ = L^{-K}`) and the constraint `towerReducedRowConstraint L N K Ω U₀` are differentiable at
`0` (`exists_towerNewCoordC`), and for every current `J`, every field `A` on the inner bonds of
`Ω₀` and every reduced row `c`, `Q A (c) = toTraceless (Φ′(0) (ξ A)(c))`, `ξ A` extended by zero
(the chain rule). -/
theorem exists_towerBackgroundSystem_physicalMean_apply : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ)),
    TowerLoopsNear (Matrix n n ℂ) L N K r U₀ →
      DifferentiableAt ℂ
          (scaledStructureNewCoordC contourFamily U₀ (reducedRows L N K Ω) (levelSpacing L K)) 0 ∧
        DifferentiableAt ℂ (towerReducedRowConstraint L N K Ω U₀) 0 ∧
        ∀ (J : LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ)
          (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
          (c : RowIndex (reducedRows L N K Ω)),
          (towerBackgroundSystem L N K Ω U₀ J).physicalMean A c =
            toTraceless n (fderiv ℂ
              (scaledStructureNewCoordC contourFamily U₀ (reducedRows L N K Ω) (levelSpacing L K))
              0 (fun l ↦ ((levelSpacing L K : ℝ) : ℂ) •
                (innerExtend n (Pi.single · 1) (Ω 0) A l : Matrix n n ℂ)) c.1 c.2) := by
  obtain ⟨r, hr, H⟩ := exists_towerNewCoordC (ι := ι) (A := Matrix n n ℂ) (L := L)
  refine ⟨r, hr, fun N K _ Ω U₀ hU ↦ ?_⟩
  have hΦ : DifferentiableAt ℂ
      (scaledStructureNewCoordC contourFamily U₀ (reducedRows L N K Ω) (levelSpacing L K)) 0 := by
    refine differentiableAt_pi.2 fun j ↦ differentiableAt_pi.2 fun b ↦ ?_
    have hj := (H N K U₀ hU contourFamily (Nat.le_of_lt_succ j.2)).2.1.differentiableAt
    exact ((differentiableAt_apply b.1 _).comp _ hj).const_smul
      ((((L : ℝ) ^ (K - (j : ℕ)) * levelSpacing L K)⁻¹ : ℝ) : ℂ)
  obtain ⟨E, hE⟩ : ∃ E : (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) →L[ℂ]
      (LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ), ∀ A, E A = fun l ↦
        ((levelSpacing L K : ℝ) : ℂ) • (innerExtend n (Pi.single · 1) (Ω 0) A l : Matrix n n ℂ) :=
    ⟨LinearMap.toContinuousLinearMap (((levelSpacing L K : ℝ) : ℂ) •
      (LinearMap.pi fun l ↦ (tracelessSubmodule n).subtype ∘ₗ
        LinearMap.proj (φ := fun _ : LatticeLink (BareSite ι L N K) ι ↦ tracelessSubmodule n) l)
        ∘ₗ innerExtend n (Pi.single · 1) (Ω 0)), fun _ ↦ rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ((j : Fin (K + 1)) → ↥(reducedRows L N K Ω j) → Matrix n n ℂ) →L[ℂ]
      (RowIndex (reducedRows L N K Ω) → tracelessSubmodule n),
      ∀ z c, T z c = toTraceless n (z c.1 c.2) :=
    ⟨ContinuousLinearMap.pi fun c ↦ (toTraceless n).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ↥(reducedRows L N K Ω c.1) ↦
        Matrix n n ℂ) c.2).comp (ContinuousLinearMap.proj (R := ℂ)
          (φ := fun j : Fin (K + 1) ↦ ↥(reducedRows L N K Ω j) → Matrix n n ℂ) c.1)),
      fun _ _ ↦ rfl⟩
  have hrw : towerReducedRowConstraint L N K Ω U₀ = T ∘
      (scaledStructureNewCoordC contourFamily U₀ (reducedRows L N K Ω) (levelSpacing L K) ∘ E) := by
    funext A c
    rw [Function.comp_apply, Function.comp_apply, hT, hE]
    all_goals rfl
  have hΦ0 : DifferentiableAt ℂ
      (scaledStructureNewCoordC contourFamily U₀ (reducedRows L N K Ω) (levelSpacing L K))
      (E 0) := by
    rw [map_zero]
    exact hΦ
  have h1 := hΦ0.hasFDerivAt.comp
    (0 : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) E.hasFDerivAt
  rw [map_zero] at h1
  have hd : HasFDerivAt (towerReducedRowConstraint L N K Ω U₀)
      (T.comp ((fderiv ℂ (scaledStructureNewCoordC contourFamily U₀ (reducedRows L N K Ω)
        (levelSpacing L K)) 0).comp E)) 0 := by
    rw [hrw]
    exact T.hasFDerivAt.comp _ h1
  refine ⟨hΦ, hd.differentiableAt, fun J A c ↦ ?_⟩
  change fderiv ℂ (towerReducedRowConstraint L N K Ω U₀) 0 A c = _
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hT, hE]

/-- Said first: the rows are read through their traceless part; the invertibility of `Q 𝖦 Qᵀ` is
a hypothesis, not shown here for any non-empty region.

**The physical lift is a right inverse of the derivative of the scaled chart** (CMP 102b (45),
PDF p. 285, the first clause `L^jηQ_jHB = B on Λ_j`, with the scale of CMP 99b (3.14)): with the
radius `r` of `exists_towerBackgroundSystem_physicalMean_apply`, at a background whose loops of
every level are within `r` of `1`, where `Q 𝖦 Qᵀ` is invertible, for every datum `v` on the
reduced rows and every reduced row `c`, `toTraceless (Φ′(0) (ξ 𝖧 v)(c)) = v(c)`, `ξ 𝖧 v` extended
by zero from the inner bonds of `Ω₀` (`BackgroundSystem.physicalMean_comp_physicalLift`). -/
theorem exists_toTraceless_fderiv_physicalLift : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ))
    (J : LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ),
    TowerLoopsNear (Matrix n n ℂ) L N K r U₀ →
    IsUnit ((towerBackgroundSystem L N K Ω U₀ J).physicalMean ∘ₗ
        (towerBackgroundSystem L N K Ω U₀ J).physicalInverse ∘ₗ
          (towerBackgroundSystem L N K Ω U₀ J).physicalMeanTranspose :
        Module.End ℂ (RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)) →
      ∀ (v : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)
        (c : RowIndex (reducedRows L N K Ω)),
        toTraceless n (fderiv ℂ
          (scaledStructureNewCoordC contourFamily U₀ (reducedRows L N K Ω) (levelSpacing L K)) 0
          (fun l ↦ ((levelSpacing L K : ℝ) : ℂ) • (innerExtend n (Pi.single · 1) (Ω 0)
            ((towerBackgroundSystem L N K Ω U₀ J).physicalLift v) l : Matrix n n ℂ)) c.1 c.2) =
          v c := by
  obtain ⟨r, hr, H⟩ := exists_towerBackgroundSystem_physicalMean_apply (ι := ι) (n := n) (L := L)
  refine ⟨r, hr, fun N K _ Ω U₀ J hU hQ v c ↦ ?_⟩
  have h1 := LinearMap.congr_fun
    ((towerBackgroundSystem L N K Ω U₀ J).physicalMean_comp_physicalLift hQ) v
  rw [LinearMap.comp_apply, LinearMap.id_apply] at h1
  rw [← (H N K Ω U₀ hU).2.2 J ((towerBackgroundSystem L N K Ω U₀ J).physicalLift v) c, h1]

/-- **On a bare reduced row the physical average is the evaluation** (CMP 99b (3.14), PDF p. 393,
at `j = 0`): with the radius `r` of `exists_towerBackgroundSystem_physicalMean_apply`, at a
background whose loops of every level are within `r` of `1`, for every current `J`, every field
`A` on the inner bonds of `Ω₀` and every reduced row `b` of the finest level,
`Q A (b) = A(b)` (`towerReducedRowConstraint_last_eventuallyEq`; the differentiability of all the
rows at `0` makes the derivative a row-by-row one). -/
theorem exists_towerBackgroundSystem_physicalMean_last : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ))
    (J : LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ),
    TowerLoopsNear (Matrix n n ℂ) L N K r U₀ →
      ∀ (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)
        {b : LatticeLink (BareSite ι L N K) ι} (hb : b ∈ reducedRows L N K Ω (Fin.last K)),
        (towerBackgroundSystem L N K Ω U₀ J).physicalMean A ⟨Fin.last K, ⟨b, hb⟩⟩ =
          A ⟨b, mem_innerBonds_of_mem_reducedRows_last hb⟩ := by
  obtain ⟨r, hr, H⟩ := exists_towerBackgroundSystem_physicalMean_apply (ι := ι) (n := n) (L := L)
  refine ⟨r, hr, fun N K _ Ω U₀ J hU A b hb ↦ ?_⟩
  have h1 := hasFDerivAt_pi'.1 (H N K Ω U₀ hU).2.1.hasFDerivAt ⟨Fin.last K, ⟨b, hb⟩⟩
  have h2 := (hasFDerivAt_apply (𝕜 := ℂ) (⟨b, mem_innerBonds_of_mem_reducedRows_last hb⟩ :
      ↥(innerBonds (Pi.single · 1) (Ω 0)))
    (0 : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)).congr_of_eventuallyEq
      (towerReducedRowConstraint_last_eventuallyEq Ω U₀ hb)
  have h3 := congrArg (fun T ↦ T A) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h3
  exact h3

end LatticeGauge.LargeField
