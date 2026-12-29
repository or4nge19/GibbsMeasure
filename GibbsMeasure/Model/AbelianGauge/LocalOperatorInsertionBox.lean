/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AdmissibleReflect
public import GibbsMeasure.Model.AbelianGauge.LocalOperatorInsertionTransport

/-!
# Images of the local operator insertions and their boxes

The images `G^g` of an observable of the cover under the lattice symmetries are the existing
`obsReflect g J` (`(Θ_g F)(Â) = Θ(F(g* Â))`) and `obsTranslate v`. At a coordinate mirror the field
action `fieldPull` is the oriented pullback along the mirror and the covering reflection is the
paired spin reflection (`obsReflect_mirrorReflection_single_apply`), so the transport theorems of
`LocalOperatorInsertionTransport` read `Θ_θ G_X = G_{X^θ}` for the actual image operation:
`obsReflect_coverLatticeInsKernel_localWeyl`. The local observables of a box are covariant under
these images (`obsReflect_mem_boxObsEven`, `obsTranslate_mem_boxObsEven`), hence the box of an
insertion transforms with the insertion (QED3.tex 31a47c5:3081–3082):
`reflect_coverLatticeInsKernel_localWeyl_mem_boxObsEven`,
`translate_coverLatticeInsKernel_localWeyl_mem_boxObsEven`. These are covariance statements; the
membership of `G_X` in the even local observables of its box `B^♯` (QED3.tex 31a47c5:2979–3009) is
`coverLatticeInsKernel_localWeyl_mem_boxObsEven_sharp` (`LocalOperatorInsertionLocal`).
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory ExteriorAlgebra AffineSignedPerm CubicalCell CubicalCochain Matrix
open scoped BoundedContinuousFunction
namespace AffineSignedPerm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A coordinate mirror `x_μ ↦ c - x_μ` fixes every direction and changes only the sign of
`e_μ`. -/
theorem dirs_apply_mirrorReflection_single (μ : ι) (c : ℤ) (i : ι) :
    dirs (mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c) i = i ∧
      (signs (mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c) i :
        ℤ) = if i = μ then -1 else 1 := by
  set g := mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c
  have h1 := right_smul_eq_signedPerm g (Pi.single i 1)
  have h2 (j : ι) : (g.right • (Pi.single i 1 : ι → ℤ)) j =
      if j = μ then -(Pi.single i 1 : ι → ℤ) j else (Pi.single i 1 : ι → ℤ) j := by
    have e := mirrorReflection_single_smul_apply (R := ℤ) μ c (Pi.single i 1) j
    rw [smul_apply] at e
    have ht : translationPart g j = if j = μ then c else 0 := by
      simp [g, translationPart, mirrorReflection, Pi.single_apply]
    rw [ht] at e
    split_ifs at e ⊢ <;> push_cast at e <;> linarith
  have hs := congrFun h1 (dirs g i)
  rw [h2, signedPerm_apply, Equiv.symm_apply_apply, Pi.single_eq_same, mul_one] at hs
  have hd : dirs g i = i := by
    by_contra hne
    rw [Pi.single_eq_of_ne hne] at hs
    have h0 : (signs g i : ℤ) = 0 := by
      rw [← hs]
      split_ifs <;> simp
    exact (signs g i).ne_zero h0
  refine ⟨hd, ?_⟩
  rw [hd, Pi.single_eq_same] at hs
  rw [← hs]

end AffineSignedPerm

namespace AffineSignedPerm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The directions of a coordinate mirror are the identity. -/
theorem dirs_mirrorReflection_single (μ : ι) (c : ℤ) :
    dirs (mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c) =
      Equiv.refl ι :=
  Equiv.ext fun i ↦ (dirs_apply_mirrorReflection_single μ c i).1

/-- The signs of a coordinate mirror: `-1` in the normal direction, `1` otherwise. -/
theorem signs_mirrorReflection_single (μ : ι) (c : ℤ) :
    signs (mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c) =
      fun i ↦ if i = μ then -1 else 1 := by
  funext i
  refine Units.ext ?_
  rw [(dirs_apply_mirrorReflection_single μ c i).2]
  split_ifs <;> rfl

end AffineSignedPerm

namespace AffineSignedPerm

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The field action `fieldPull` of a coordinate mirror is the oriented pullback along the mirror
with identity directions and the mirror signs (the form used by `coverLatticeInsKernel`). -/
theorem fieldPull_mirrorReflection_single {R : Type*} [CommRing R] (μ : ι) (c : ℤ) (k : ℕ)
    (F : CubicalCell (ι → ℤ) ι k → R) :
    fieldPull (mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c) k F =
      pullback (fun z ↦ mirrorReflection (Pi.single μ 1)
          (by simp [dotProduct, Pi.single_apply]) c • z) (Equiv.refl ι)
        (fun i ↦ if i = μ then -1 else 1) (fun i ↦ Pi.single i 1) k F := by
  have hiso : (isometry (dirs (mirrorReflection (Pi.single μ 1)
      (by simp [dotProduct, Pi.single_apply]) c)) (signs (mirrorReflection (Pi.single μ 1)
        (by simp [dotProduct, Pi.single_apply]) c)) (translationPart (mirrorReflection
          (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c)) : (ι → ℤ) → ι → ℤ) =
      fun z ↦ mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c • z :=
    funext fun z ↦ (smul_eq_isometry _ z).symm
  unfold fieldPull
  rw [hiso, dirs_mirrorReflection_single, signs_mirrorReflection_single]

end AffineSignedPerm

namespace AbelianGauge

variable {n : ℕ} {s : Type*} [Fintype s]

/-- The reflection of the covering generators is the paired spin reflection at the site map
`(x, σ) ↦ (g x, g.right σ)`. -/
theorem coverReflection_eq_pairReflection (g : AffineSignedPerm (Fin (n + 1)))
    (J : Matrix s s ℂ) :
    coverReflection g J = Finsupp.pairReflection
      (fun z : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)) ↦ (g • z.1, g.right * z.2)) J := by
  refine LinearMap.ext fun v ↦ ?_
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | single q a =>
    rw [coverReflection_single, ← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smulₛₗ]
    rcases q with ⟨⟨z, α⟩, i⟩
    rw [show ((((z, α), i) : (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s) × Fin 2) :
      CoverGen n s) = toLex ((z, α), i) from rfl]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · rw [Finsupp.pairReflection_single_zero]
      simp [coverReflImage, coverReflGen, Finset.smul_sum, mul_comm]
    · rw [Finsupp.pairReflection_single_one]
      simp [coverReflImage, coverReflGen, Finset.smul_sum, mul_comm]

/-- The image `obsReflect g J F` at a coordinate mirror `g : x_μ ↦ c - x_μ` is the covering
reflection `reflection (pairReflection θ J)` of `F` at the oriented mirror pullback of the
potential, the form of `reflection_pauli_coverLatticeInsKernel`. -/
theorem obsReflect_mirrorReflection_single_apply (μ : Fin (n + 1)) (c : ℤ) (J : Matrix s s ℂ)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ))
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    let g := mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c
    obsReflect g J F Â = reflection (Finsupp.pairReflection
        (fun z : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)) ↦ (g • z.1, g.right * z.2)) J)
      (F (CubicalCochain.pullback (fun z ↦ g • z) (Equiv.refl _)
        (fun i ↦ if i = μ then -1 else 1) (fun i ↦ Pi.single i 1) 1 Â)) := by
  intro g
  rw [obsReflect_apply, coverReflect_apply, fieldPull_mirrorReflection_single,
    coverReflection_eq_pairReflection]
  rfl

end AbelianGauge

namespace AbelianGauge

variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S]
  [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))]

/-- **`Θ_θ G_X = G_{X^θ}` for the image operation of the cover** (QED3.tex 31a47c5:3071–3081):
the image `obsReflect g (diag(σ_ν, -σ_ν))` of the covering insertion `G_X` under the coordinate
mirror `g` in the spatial direction `ν.succ` is the covering insertion `G_{X^θ}` of
`X^θ = J X J⁻¹` at the reflected placement. The insertions are built from arbitrary Gaussian
presentations of `X ∈ 𝔚(S, Λ)` and of `X^θ`, at any heat parameter `t > 0`
(`t = 1/4`: `G_X`; `t = 1/8`: `G'_X`); `X^θ ∈ 𝔚` and `‖X^θ‖ = ‖X‖` are
`reflection_pauli_coverLatticeInsKernel_localWeyl`. Spatial mirrors only; the time mirror
(`Θ_c G_X = G_{X*}`) is `obsReflect_timeMirror_coverLatticeInsKernel_localWeyl`. -/
theorem obsReflect_coverLatticeInsKernel_localWeyl [DecidableEq S] {κ κ' : Type*}
    [Fintype κ] [Fintype κ'] {q : ℝ} (hq : 0 < q) (ν : Fin 2) (c : ℤ)
    (x : J → (Fin 3 → ℤ) × SignedPerm (Fin 3)) (b : J → Fin 4) (w : Fin 4 → ℝ) (ρ : ℝ)
    (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (L : S → (Fin 2 → ℤ) × Fin 2) {t : ℝ} (ht : 0 < t)
    {X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hx : X ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge
      fun σ ↦ linkEquiv (L σ))
    {δ : κ → EuclideanSpace ℝ S} {Q : κ → Matrix S S ℝ} {lam : κ → S → ℂ} {cc : κ → ℂ}
    {Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))}
    {u : κ → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))}
    (hQ : ∀ j, (Q j).PosSemidef)
    (hu : ∀ j ξ, u j ξ = (cc j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Υ j)
    (hX : X = ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j))
    {δ' : κ' → EuclideanSpace ℝ S} {Q' : κ' → Matrix S S ℝ} {lam' : κ' → S → ℂ}
    {cc' : κ' → ℂ} {Υ' : κ' → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))}
    {u' : κ' → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))}
    (hQ' : ∀ j, (Q' j).PosSemidef)
    (hu' : ∀ j ξ, u' j ξ = (cc' j * EuclideanSpace.scaledGaussian (Q' j) (lam' j) ξ) • Υ' j)
    (hX' : (pauliLocalReflection ν L).arrowCongrSL (pauliLocalReflection ν L) X =
      ∑ j, Lp.weyl _ (δ' j) * Lp.fourierMultiplierStarAlgHom _ (u' j)) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let g := mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply]) c
    let h := mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) c
    let θ := fun z : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • z.1, g.right * z.2)
    let L' := fun σ ↦ (h • (L σ).1 - (if (L σ).2 = ν then Pi.single ν 1 else 0), (L σ).2)
    obsReflect g (fromBlocks (pauli ν.succ) 0 0 (-pauli ν.succ))
        (coverLatticeInsKernel x b hadamardUnitaryDouble ε w ρ q t₀ L yJ
          (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
            (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
            (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
              (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
            (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
              (WithLp.toLp 2 A) (WithLp.toLp 2 B)))) =
      coverLatticeInsKernel (θ ∘ x) b hadamardUnitaryDouble ε w ρ q t₀ L' (fun j ↦ h • yJ j)
        (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
            (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
            (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
              (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
            (Lp.regularizedKernel t (Q' j) (lam' j) (cc' j) (δ' j) (Υ' j)
              (WithLp.toLp 2 A) (WithLp.toLp 2 B))) := by
  intro ε g h θ L'
  funext Â
  rw [obsReflect_mirrorReflection_single_apply]
  exact (reflection_pauli_coverLatticeInsKernel_localWeyl hq ν c x b w ρ t₀ yJ L ht hx hQ hu hX
    hQ' hu' hX' Â).2.2

/-- **The box transforms with the reflected insertion** (QED3.tex 31a47c5:3081–3082): if the
covering insertion `G_X` is an even local observable of the cube `B = cube y R`, then `G_{X^θ}`
at the reflected placement is an even local observable of the mirror image `g B`. Covariance only;
the membership `G_X ∈ 𝒢^{ev}(B^♯)` (QED3.tex 31a47c5:2979–3009) is
`coverLatticeInsKernel_localWeyl_mem_boxObsEven_sharp`. -/
theorem reflect_coverLatticeInsKernel_localWeyl_mem_boxObsEven [DecidableEq S] {κ κ' : Type*}
    [Fintype κ] [Fintype κ']
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {q : ℝ} (hq : 0 < q)
    (ν : Fin 2) (c : ℤ)
    (x : J → (Fin 3 → ℤ) × SignedPerm (Fin 3)) (b : J → Fin 4) (w : Fin 4 → ℝ) (ρ : ℝ)
    (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (L : S → (Fin 2 → ℤ) × Fin 2) {t : ℝ} (ht : 0 < t)
    {X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hx : X ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge
      fun σ ↦ linkEquiv (L σ))
    {δ : κ → EuclideanSpace ℝ S} {Q : κ → Matrix S S ℝ} {lam : κ → S → ℂ} {cc : κ → ℂ}
    {Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))}
    {u : κ → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))}
    (hQ : ∀ j, (Q j).PosSemidef)
    (hu : ∀ j ξ, u j ξ = (cc j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Υ j)
    (hX : X = ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j))
    {δ' : κ' → EuclideanSpace ℝ S} {Q' : κ' → Matrix S S ℝ} {lam' : κ' → S → ℂ}
    {cc' : κ' → ℂ} {Υ' : κ' → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))}
    {u' : κ' → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))}
    (hQ' : ∀ j, (Q' j).PosSemidef)
    (hu' : ∀ j ξ, u' j ξ = (cc' j * EuclideanSpace.scaledGaussian (Q' j) (lam' j) ξ) • Υ' j)
    (hX' : (pauliLocalReflection ν L).arrowCongrSL (pauliLocalReflection ν L) X =
      ∑ j, Lp.weyl _ (δ' j) * Lp.fourierMultiplierStarAlgHom _ (u' j))
    {r R : ℝ} {y : Fin 3 → ℝ} :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let g := mirrorReflection (Pi.single ν.succ 1) (by simp [dotProduct, Pi.single_apply]) c
    let h := mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) c
    let θ := fun z : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • z.1, g.right * z.2)
    let L' := fun σ ↦ (h • (L σ).1 - (if (L σ).2 = ν then Pi.single ν 1 else 0), (L σ).2)
    coverLatticeInsKernel x b hadamardUnitaryDouble ε w ρ q t₀ L yJ
          (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
            (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
            (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
              (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
            (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
              (WithLp.toLp 2 A) (WithLp.toLp 2 B))) ∈
        boxObsEven (Fin 2 ⊕ Fin 2) r y R →
      coverLatticeInsKernel (θ ∘ x) b hadamardUnitaryDouble ε w ρ q t₀ L' (fun j ↦ h • yJ j)
        (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
            (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
            (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
              (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
            (Lp.regularizedKernel t (Q' j) (lam' j) (cc' j) (δ' j) (Υ' j)
              (WithLp.toLp 2 A) (WithLp.toLp 2 B))) ∈
        boxObsEven (Fin 2 ⊕ Fin 2) r (g • y) R := by
  intro ε g h θ L' hG
  rw [← obsReflect_coverLatticeInsKernel_localWeyl hq ν c x b w ρ t₀ yJ L ht hx hQ hu hX hQ' hu'
    hX']
  exact obsReflect_mem_boxObsEven hG g _

end AbelianGauge

namespace AbelianGauge

variable {J s : Type*} [Fintype J] [Fintype s] [LinearOrder (J × Fin 2 × s)]

/-- **The box transforms with the translated insertion** (QED3.tex 31a47c5:3077–3082): if the
covering insertion `G_X` is an even local observable of the cube `cube y R`, then the insertion
of the same operator at the placement translated by `v`
(`obsTranslate_coverLatticeInsKernel_localWeyl`) is an even local observable of
`cube (y + v) R`, for arbitrary Gaussian presentations of `X`. Covariance only;
`G_X ∈ 𝒢^{ev}(B^♯)` (QED3.tex 31a47c5:2979–3009) is
`coverLatticeInsKernel_localWeyl_mem_boxObsEven_sharp`. -/
theorem translate_coverLatticeInsKernel_localWeyl_mem_boxObsEven {n : ℕ} {S κ κ' : Type*}
    [Fintype S] [DecidableEq S] [Fintype κ] [Fintype κ']
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] (v : Fin (n + 1) → ℤ)
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (b : J → Fin (n + 2))
    (V : Matrix s s ℂ) (ε : s → ℤˣ) (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ) {t : ℝ} (ht : 0 < t)
    {X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × s))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × s))) 2 (volume : Measure (EuclideanSpace ℝ S))}
    {δ : κ → EuclideanSpace ℝ S} {Q : κ → Matrix S S ℝ} {lam : κ → S → ℂ} {cc : κ → ℂ}
    {Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × s)) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × s))}
    {u : κ → EuclideanSpace ℝ S →ᵇ (EuclideanSpace ℂ (Finset (J × Fin 2 × s)) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × s)))}
    (hQ : ∀ j, (Q j).PosSemidef)
    (hu : ∀ j ξ, u j ξ = (cc j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Υ j)
    (hX : X = ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j))
    {δ' : κ' → EuclideanSpace ℝ S} {Q' : κ' → Matrix S S ℝ} {lam' : κ' → S → ℂ}
    {cc' : κ' → ℂ} {Υ' : κ' → EuclideanSpace ℂ (Finset (J × Fin 2 × s)) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × s))}
    {u' : κ' → EuclideanSpace ℝ S →ᵇ (EuclideanSpace ℂ (Finset (J × Fin 2 × s)) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × s)))}
    (hQ' : ∀ j, (Q' j).PosSemidef)
    (hu' : ∀ j ξ, u' j ξ = (cc' j * EuclideanSpace.scaledGaussian (Q' j) (lam' j) ξ) • Υ' j)
    (hX' : X = ∑ j, Lp.weyl _ (δ' j) * Lp.fourierMultiplierStarAlgHom _ (u' j)) {r R : ℝ}
    {y : Fin (n + 1) → ℝ} :
    coverLatticeInsKernel x b V ε w ρ q t₀ L yJ
      (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ (Finset (J × Fin 2 × s))
        inferInstance inferInstance (@Finset.decidableEq (J × Fin 2 × s)
          (@LinearOrder.toDecidableEq (J × Fin 2 × s) inferInstance))).symm
        (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
          (WithLp.toLp 2 A) (WithLp.toLp 2 B))) ∈ boxObsEven s r y R →
      coverLatticeInsKernel (fun j ↦ ((x j).1 + v, (x j).2)) b V ε w ρ q (t₀ + v 0)
        (fun σ ↦ ((L σ).1 + Fin.tail v, (L σ).2)) (fun j ↦ yJ j + Fin.tail v)
        (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ (Finset (J × Fin 2 × s))
          inferInstance inferInstance (@Finset.decidableEq (J × Fin 2 × s)
            (@LinearOrder.toDecidableEq (J × Fin 2 × s) inferInstance))).symm
          (Lp.regularizedKernel t (Q' j) (lam' j) (cc' j) (δ' j) (Υ' j)
            (WithLp.toLp 2 A) (WithLp.toLp 2 B))) ∈ boxObsEven s r (y + intVec v) R := by
  intro hG
  rw [← (obsTranslate_coverLatticeInsKernel_localWeyl v x b V ε w ρ q t₀ L yJ (X := X) ht hQ hu
    hX hQ' hu' hX').2]
  exact obsTranslate_mem_boxObsEven hG v

end AbelianGauge
