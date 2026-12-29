/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.LieMean
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.IntrinsicLog.Injective
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMeanUnitary

/-!
# Gauge covariance of the Lie-mean `𝓜` at every threshold

[CA] I:L828–842 builds `𝓜` from gauge covariant pieces: CMP 109's mean (0.10) is covariant under
both factors (0.6), the intrinsic logarithm is covariant under conjugation, and the loops of
(0.4) and (0.12) are conjugated by the frame at the block centre. The covariance of the averaged
contour variables and of the (0.12) loop on the means is in `…ContourBarycenter.LieMean`
(`LatticeGauge.contourLieMean_gaugeTransform`, `LatticeGauge.lieMeanBlockLoop_gaugeTransform`).
Here, for every `n`:

* `LatticeGauge.lieMeanExtendedBlockAverageMap_gaugeTransform`: **at every threshold of the
  Lie-mean predicate `IsLieMeanThreshold`, the Lie-mean `𝓜 = lieMeanExtendedBlockAverageMap ω` is
  gauge covariant on every torus**: `𝓜 (U^u) = (𝓜 U)^{u ∘ centre}`. On `S_c(ω)` the predicate
  puts the families in the domain of the mean and the loops in the image of the intrinsic-log
  domain, where the intrinsic logarithm is covariant (`Matrix.coe_intrinsicLog_unitary_conj`,
  from the injectivity `Matrix.injOn_intrinsicLogDomain`); off `S_c(ω)` the domain of (0.4) is
  gauge invariant and so are its logarithms; otherwise the straight transport is covariant.

No smallness of `ω` beyond the predicate, no tolerance.
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LatticeGauge

section SpecialUnitary

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}

/-- **The closed loops of (0.4) are conjugated by the frame at the block centre.** -/
theorem coe_pathHolonomy_blockLoopWord_gaugeTransform {N : ℕ}
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (y : ι → ZMod (L * N)) (μ : ι) {m : ι → ℤ} {Γ Γ' : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily m) (hΓ' : Γ' ∈ contourFamily m) :
    ((pathHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) y
          (blockLoopWord L μ Γ Γ') : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
      (u y : Matrix n n ℂ) * ((pathHolonomy (Pi.single · 1) U y (blockLoopWord L μ Γ Γ') :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) * star (u y : Matrix n n ℂ) := by
  rw [pathHolonomy_gaugeTransform, pathEnd_blockLoopWord hΓ hΓ']
  rfl

/-- **The domain of [CA]'s branch (b) is gauge invariant**: its loops are conjugated by the frame
at the block centre, and the image of the intrinsic-logarithm domain is invariant under unitary
conjugation (`Matrix.conj_mem_image_intrinsicLogDomain`). -/
theorem gaugeTransform_mem_intrinsicBlockAverageDomain_iff {N : ℕ}
    {c : LatticeLink (ι → ZMod N) ι} (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U ∈
        intrinsicBlockAverageDomain n L N c ↔ U ∈ intrinsicBlockAverageDomain n L N c := by
  have hv : ((u (torusBlockCenter L N c.site) : Matrix.specialUnitaryGroup n ℂ) :
      Matrix n n ℂ) ∈ unitary (Matrix n n ℂ) :=
    Matrix.specialUnitaryGroup_le_unitaryGroup (u (torusBlockCenter L N c.site)).2
  have hc (X : Matrix n n ℂ) : star (u (torusBlockCenter L N c.site) : Matrix n n ℂ) *
      ((u (torusBlockCenter L N c.site) : Matrix n n ℂ) * X *
        star (u (torusBlockCenter L N c.site) : Matrix n n ℂ)) *
          star (star (u (torusBlockCenter L N c.site) : Matrix n n ℂ)) = X := by
    rw [star_star]
    simp only [mul_assoc, Unitary.star_mul_self_of_mem hv, mul_one]
    rw [← mul_assoc, Unitary.star_mul_self_of_mem hv, Matrix.one_mul]
  constructor
  · intro h m hm Γ hΓ Γ' hΓ'
    have h' := Matrix.conj_mem_image_intrinsicLogDomain (h m hm Γ hΓ Γ' hΓ')
      (star (Matrix.specialUnitaryGroup.toUnitary (u (torusBlockCenter L N c.site))))
    simp only [Unitary.coe_star, Matrix.specialUnitaryGroup.coe_toUnitary] at h'
    rw [coe_pathHolonomy_blockLoopWord_gaugeTransform u U _ _ hΓ hΓ', hc] at h'
    exact h'
  · intro h m hm Γ hΓ Γ' hΓ'
    rw [coe_pathHolonomy_blockLoopWord_gaugeTransform u U _ _ hΓ hΓ']
    exact Matrix.conj_mem_image_intrinsicLogDomain (h m hm Γ hΓ Γ' hΓ')
      (Matrix.specialUnitaryGroup.toUnitary (u (torusBlockCenter L N c.site)))

/-- **The generator of [CA]'s branch (b) is conjugated by the frame at the block centre** on the
domain of (b) (`Matrix.coe_intrinsicLog_unitary_conj`). -/
theorem intrinsicBlockAverageGenerator_gaugeTransform {N : ℕ} {c : LatticeLink (ι → ZMod N) ι}
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hD : U ∈ intrinsicBlockAverageDomain n L N c)
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ) :
    intrinsicBlockAverageGenerator L N
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c =
      (u (torusBlockCenter L N c.site) : Matrix n n ℂ) * intrinsicBlockAverageGenerator L N U c *
        star (u (torusBlockCenter L N c.site) : Matrix n n ℂ) := by
  simp only [intrinsicBlockAverageGenerator, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc]
  refine Finset.sum_congr rfl fun m hm ↦ congrArg _ (Finset.sum_congr rfl fun Γ hΓ ↦
    congrArg _ (Finset.sum_congr rfl fun Γ' hΓ' ↦ congrArg _ ?_))
  rw [coe_pathHolonomy_blockLoopWord_gaugeTransform u U _ _ hΓ hΓ']
  exact Matrix.coe_intrinsicLog_unitary_conj (hD m hm Γ hΓ Γ' hΓ')
    (Matrix.specialUnitaryGroup.toUnitary (u (torusBlockCenter L N c.site)))

/-- **The generator of [CA]'s branch (a) is conjugated by the frame at the block centre** on
`S_c(ω)` at a threshold of the Lie-mean predicate: the predicate puts both families of each loop
in the domain of the mean (`lieMeanBlockLoop_gaugeTransform`) and the loop in the image of the
intrinsic-logarithm domain (`Matrix.coe_intrinsicLog_unitary_conj`). -/
theorem lieMeanBlockGenerator_gaugeTransform {ω : ℝ} (hT : IsLieMeanThreshold ι n L ω)
    {N : ℕ} [NeZero N] {c : LatticeLink (ι → ZMod N) ι}
    {U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hU : U ∈ doubleBlockSmallSet n L N ω c)
    (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ) :
    lieMeanBlockGenerator L N
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c =
      (u (torusBlockCenter L N c.site) : Matrix n n ℂ) * lieMeanBlockGenerator L N U c *
        star (u (torusBlockCenter L N c.site) : Matrix n n ℂ) := by
  simp only [lieMeanBlockGenerator, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc]
  refine Finset.sum_congr rfl fun m hm ↦ congrArg _ ?_
  obtain ⟨h₁, h₂, h₃⟩ := hT.mem_lieExpMeanDomain N c U hU m hm
  have hloop : lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (Pi.single · 1) L
      (toUnitaryField (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U))
        (torusBlockCenter L N c.site) c.dir m =
      ((Matrix.specialUnitaryGroup.toUnitary (u (torusBlockCenter L N c.site)) :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) *
        lieMeanBlockLoop (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule (Pi.single · 1) L
          (toUnitaryField U) (torusBlockCenter L N c.site) c.dir m *
        star ((Matrix.specialUnitaryGroup.toUnitary (u (torusBlockCenter L N c.site)) :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) := by
    have hsl : ∀ g : unitary (Matrix n n ℂ), ∀ Y ∈ (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule,
        (g : Matrix n n ℂ) * Y * star (g : Matrix n n ℂ) ∈
          (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule :=
      fun g Y hY ↦ Matrix.unitary_conj_mem_sl g hY
    have key := lieMeanBlockLoop_gaugeTransform (A := Matrix n n ℂ) (R := ℂ)
      (𝔤 := (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule) hsl (Pi.single · 1) L
      (Matrix.specialUnitaryGroup.toUnitary ∘ u) (toUnitaryField U)
      (torusBlockCenter L N c.site) c.dir m h₁ h₂
    rw [toUnitaryField_gaugeTransform]
    exact key
  rw [hloop]
  exact Matrix.coe_intrinsicLog_unitary_conj h₃
    (Matrix.specialUnitaryGroup.toUnitary (u (torusBlockCenter L N c.site)))

/-- **The Lie-mean `𝓜` is gauge covariant at every threshold of the Lie-mean
predicate** ([CA] I:L828–842, every `n`, every torus, every field, no smallness of `ω` beyond
`IsLieMeanThreshold`): `𝓜 (U^u) = (𝓜 U)^{u ∘ centre}`. Each branch set is gauge invariant
(`gaugeTransform_mem_doubleBlockSmallSet_iff`,
`gaugeTransform_mem_intrinsicBlockAverageDomain_iff`), each generator is conjugated by the frame
at the block centre (`lieMeanBlockGenerator_gaugeTransform`,
`intrinsicBlockAverageGenerator_gaugeTransform`), and so is the exponential of its traceless
part (`Matrix.specialUnitaryGroup.expTracelessPart_of_coe_eq_mul_mul_star`); the straight
transport is covariant. -/
theorem lieMeanExtendedBlockAverageMap_gaugeTransform {ω : ℝ} (hT : IsLieMeanThreshold ι n L ω)
    [NeZero L] (N : ℕ) [NeZero N] (u : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) :
    lieMeanExtendedBlockAverageMap ω L N
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (u ∘ torusBlockCenter L N) (lieMeanExtendedBlockAverageMap ω L N U) := by
  funext c
  have hS := gaugeTransform_mem_doubleBlockSmallSet_iff (ω := ω) (c := c) u U
  have hD := gaugeTransform_mem_intrinsicBlockAverageDomain_iff (c := c) u U
  rw [gaugeTransform_apply]
  by_cases h₁ : U ∈ doubleBlockSmallSet n L N ω c
  · simp only [lieMeanExtendedBlockAverageMap, hS.2 h₁, h₁, ↓reduceIte]
    rw [Matrix.specialUnitaryGroup.expTracelessPart_of_coe_eq_mul_mul_star
      (X := ⟨_, lieMeanBlockGenerator_mem_selfAdjoint L N U c⟩)
      (Y := ⟨_, lieMeanBlockGenerator_mem_selfAdjoint L N
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c⟩)
      (u (torusBlockCenter L N c.site)) (lieMeanBlockGenerator_gaugeTransform hT h₁ u),
      pathHolonomy_gaugeTransform,
      pathEnd_replicate]
    simp only [Function.comp_apply, LatticeLink.target, torusBlockCenter_add_single]
    group
  by_cases h₂ : U ∈ intrinsicBlockAverageDomain n L N c
  · simp only [lieMeanExtendedBlockAverageMap, mt hS.1 h₁, h₁, hD.2 h₂, h₂, ↓reduceIte]
    rw [Matrix.specialUnitaryGroup.expTracelessPart_of_coe_eq_mul_mul_star
      (X := ⟨_, intrinsicBlockAverageGenerator_mem_selfAdjoint L N U c⟩)
      (Y := ⟨_, intrinsicBlockAverageGenerator_mem_selfAdjoint L N
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c⟩)
      (u (torusBlockCenter L N c.site)) (intrinsicBlockAverageGenerator_gaugeTransform h₂ u),
      pathHolonomy_gaugeTransform,
      pathEnd_replicate]
    simp only [Function.comp_apply, LatticeLink.target, torusBlockCenter_add_single]
    group
  · simp only [lieMeanExtendedBlockAverageMap, mt hS.1 h₁, h₁, mt hD.1 h₂, h₂, ↓reduceIte]
    rw [pathHolonomy_gaugeTransform, pathEnd_replicate]
    simp only [Function.comp_apply, LatticeLink.target, torusBlockCenter_add_single]

end SpecialUnitary

end LatticeGauge
