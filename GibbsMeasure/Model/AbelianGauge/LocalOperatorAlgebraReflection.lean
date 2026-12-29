/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CoverPotentialReflection
public import GibbsMeasure.Model.AbelianGauge.LocalOperatorReflection
public import GibbsMeasure.Model.AbelianGauge.SliceInsertionKernel

/-!
# The local Weyl algebra under the source antiunitary

The source antiunitary `J` of `QED3/QED3.tex` (31a47c5):3071–3072 at the coordinate mirror
`x_ν ↦ c - x_ν` (`ν` a spatial direction, `c` any offset) maps the local algebra
`𝔚(S, Λ)` of the original links and modes into the local algebra of the reflected links and
modes, on the same labelled Hilbert space (QED3.tex 31a47c5:3076–3077, "it preserves the
charge constraint, the local algebra"): `pauliLocalReflection_mem_localWeylAlgebra`. The
reflected links are those of `reflection_pauli_regularizedCoverLatticeInsKernel`. Every Fock
gauge unitary commutes with the Fock antiunitary `U conj`: the charge reversal of `U` cancels
the conjugation of the gauge phases (`pauliFockConj_fockGauge`). The reflected exponent of a
term with charge-constrained exponent is again charge-constrained
(`hasIntegerCharge_mirrorReflection`).
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm
open scoped Matrix RealInnerProductSpace

namespace AbelianGauge

variable {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S]
  [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))]

omit [Fintype J] [DecidableEq J] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] in
/-- The orientation change is an involution: its inverse changes the same signs. -/
theorem normalLinkReflection_symm_apply (ν : Fin 2) (L : S → (Fin 2 → ℤ) × Fin 2)
    (A : EuclideanSpace ℝ S) :
    (normalLinkReflection ν L).symm A =
      WithLp.toLp 2 fun σ ↦ if (L σ).2 = ν then -A σ else A σ := by
  rw [LinearIsometryEquiv.symm_apply_eq, normalLinkReflection_apply]
  ext σ
  dsimp only
  split_ifs <;> simp

omit [Fintype J] [DecidableEq J] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] in
/-- The gauge phase of a reflected exponent: with `δ' = (δ on normal links, -δ on tangential
links)` on the reflected links `L'` and the gauge parameter `b`, the pairing is the negative of
the original pairing at the pulled-back parameter `b ∘ h`. -/
theorem inner_linkCoboundary_mirrorReflection (ν : Fin 2) (c : ℤ)
    (L : S → (Fin 2 → ℤ) × Fin 2) (δ : EuclideanSpace ℝ S)
    (b : CubicalCell (Fin 2 → ℤ) (Fin 2) 0 → ℝ) :
    let h := mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) c
    ⟪-(normalLinkReflection ν L).symm δ, linkCoboundary 0 (fun σ ↦
        linkEquiv (h • (L σ).1 - (if (L σ).2 = ν then Pi.single ν 1 else 0), (L σ).2)) b⟫ =
      -⟪δ, linkCoboundary 0 (fun σ ↦ linkEquiv (L σ))
        (fun v ↦ b (vertexEquiv (h • vertexEquiv.symm v)))⟫ := by
  intro h
  set a₀ : (Fin 2 → ℤ) → ℝ := fun y ↦ b (vertexEquiv y)
  have hb : b = fun v ↦ a₀ (vertexEquiv.symm v) := funext fun v ↦ by
    simp only [a₀, Equiv.apply_symm_apply]
  have h₁ : linkCoboundary 0 (fun σ ↦
      linkEquiv (h • (L σ).1 - (if (L σ).2 = ν then Pi.single ν 1 else 0), (L σ).2)) b =
      WithLp.toLp 2 (linkGradient (fun σ ↦
        (h • (L σ).1 - (if (L σ).2 = ν then Pi.single ν 1 else 0), (L σ).2)) a₀) := by
    rw [hb]
    exact linkCoboundary_linkEquiv _ a₀
  have h₂ : linkCoboundary 0 (fun σ ↦ linkEquiv (L σ))
      (fun v : CubicalCell (Fin 2 → ℤ) (Fin 2) 0 ↦ b (vertexEquiv (h • vertexEquiv.symm v))) =
      WithLp.toLp 2 (linkGradient L fun y ↦ a₀ (h • y)) :=
    linkCoboundary_linkEquiv L fun y ↦ a₀ (h • y)
  have h₃ := linkGradient_mirrorReflection ν c L a₀
  rw [h₁, h₂, h₃, normalLinkReflection_symm_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.neg_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  split_ifs <;> ring

/-- Every Fock gauge unitary of the crossing modes commutes with the Fock antiunitary
`x ↦ U conj(x)`: `U` reverses the mode charges and the conjugation reverses the phases. -/
theorem pauliFockConj_fockGauge (ν : Fin 2) (q : ℝ) (yJ : J → Fin 2 → ℤ)
    (a : (Fin 2 → ℤ) → ℝ) :
    (pauliFockConj J ν).arrowCongrSL (pauliFockConj J ν)
        (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge
          (fun v ↦ a (vertexEquiv.symm v))) =
      fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge
        (fun v ↦ a (vertexEquiv.symm v)) := by
  have hcomm (W : Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ)
      (hW : pauliFockReflection ν.succ * W.map star = W * pauliFockReflection ν.succ)
      (inst : DecidableEq (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
      (y : EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) :
      pauliFockConj J ν (@Matrix.toEuclideanCLM ℂ _ _ _ inst W y) =
        @Matrix.toEuclideanCLM ℂ _ _ _ inst W (pauliFockConj J ν y) := by
    have hs (v : Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)) → ℂ) :
        star (W *ᵥ v) = W.map star *ᵥ star v := by
      funext i
      simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul',
        Matrix.map_apply]
    ext i
    change (pauliFockReflection ν.succ *ᵥ star (W *ᵥ y.ofLp)) i =
      (W *ᵥ (pauliFockReflection ν.succ *ᵥ star y.ofLp)) i
    rw [hs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hW]
  have hW (inst : DecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))) : pauliFockReflection ν.succ *
      (@fockWeight ℂ _ inst _ (modePhase (s := Fin 2 ⊕ Fin 2) q (siteEval yJ) a)).map star =
      @fockWeight ℂ _ inst _ (modePhase (s := Fin 2 ⊕ Fin 2) q (siteEval yJ) a) *
        pauliFockReflection ν.succ := by
    have hmap : (@fockWeight ℂ _ inst _
        (modePhase (s := Fin 2 ⊕ Fin 2) q (siteEval yJ) a)).map star =
        @fockWeight ℂ _ inst _ (star (modePhase (s := Fin 2 ⊕ Fin 2) q (siteEval yJ) a)) := by
      unfold fockWeight
      rw [Matrix.diagonal_map (star_zero _)]
      congr 1
      funext A
      exact star_prod _ _
    rw [hmap]
    convert pauliFockReflection_mul_modePhase ν q (siteEval yJ) a
  rw [fockGauge_eq_toEuclideanCLM_fockWeight_modePhase]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [LinearIsometryEquiv.arrowCongrSL_apply]
  refine (hcomm _ ?_ _ _).trans ?_
  · exact hW _
  · rw [LinearIsometryEquiv.apply_symm_apply]

/-- **The Fock coefficients under the source antiunitary**: an operator `Υ` of gauge grade `δ`
for the original modes and links is mapped to `U conj(Υ) U*` of grade
`(δ on normal links, -δ on tangential links)` for the reflected modes `h y_j` and links `L'`. -/
theorem pauliFockConj_mem_gaugeGrading {q : ℝ} (ν : Fin 2) (c : ℤ)
    (yJ : J → Fin 2 → ℤ) (L : S → (Fin 2 → ℤ) × Fin 2) {δ : EuclideanSpace ℝ S}
    {Υ : EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))}
    (hΥ : Υ ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom δ) :
    let h := mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) c
    (pauliFockConj J ν).arrowCongrSL (pauliFockConj J ν) Υ ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (h • yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦
        linkEquiv (h • (L σ).1 - (if (L σ).2 = ν then Pi.single ν 1 else 0),
          (L σ).2)).toAddMonoidHom
      (-(normalLinkReflection ν L).symm δ) := by
  intro h
  refine LinearIsometryEquiv.arrowCongrSL_mem_gaugeGrading (pauliFockConj J ν)
    (fun b v ↦ b (vertexEquiv (h • vertexEquiv.symm v))) (fun b ↦ ?_) (fun b ↦ ?_) hΥ
  · have e₁ : fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1))
        modeCharge (fun v ↦ b (vertexEquiv (h • vertexEquiv.symm v))) =
        fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (h • yJ m.1))
          modeCharge b := by
      unfold fockGauge fockGaugePhase
      simp only [Equiv.symm_apply_apply]
    exact e₁.symm.trans (pauliFockConj_fockGauge ν q yJ fun y ↦ b (vertexEquiv (h • y))).symm
  · exact inner_linkCoboundary_mirrorReflection ν c L δ b

/-- **The local algebra under the source antiunitary** (QED3.tex 31a47c5:3076–3077): at the
coordinate mirror `h : x_ν ↦ c - x_ν`, `J X J⁻¹` belongs to the local algebra of the reflected
modes `h y_j` and the reflected links `L'`, for every `X ∈ 𝔚(S, Λ)`. The Weyl exponent `δ`
becomes `(δ on normal links, -δ on tangential links)`, the Gaussian symbol `g` becomes
`conj(g(-θ_s* ·))` and the Fock coefficient `Υ` becomes `U conj(Υ) U*`. -/
theorem pauliLocalReflection_mem_localWeylAlgebra {q : ℝ} (ν : Fin 2) (c : ℤ)
    (yJ : J → Fin 2 → ℤ) (L : S → (Fin 2 → ℤ) × Fin 2)
    {X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hX : X ∈ localWeylAlgebra 0 q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1))
      modeCharge fun σ ↦ linkEquiv (L σ)) :
    let h := mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) c
    (pauliLocalReflection ν L).arrowCongrSL (pauliLocalReflection ν L) X ∈
      localWeylAlgebra 0 q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (h • yJ m.1))
        modeCharge fun σ ↦
          linkEquiv (h • (L σ).1 - (if (L σ).2 = ν then Pi.single ν 1 else 0), (L σ).2) := by
  intro h
  rw [pauliLocalReflection_eq]
  exact Lp.arrowCongrSL_mem_subalgebra (normalLinkReflection ν L) (pauliFockConj J ν) _ _
    (fun δ Υ hΥ ↦ pauliFockConj_mem_gaugeGrading ν c yJ L hΥ) hX

omit [Fintype J] [DecidableEq J] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] in
/-- **The charge constraint under the source antiunitary** (QED3.tex 31a47c5:3076): if the
exponent `δ` has integer charges on the original links, the reflected exponent
`(δ on normal links, -δ on tangential links)` has integer charges on the reflected links. -/
theorem hasIntegerCharge_mirrorReflection {q : ℝ} (ν : Fin 2) (c : ℤ)
    (L : S → (Fin 2 → ℤ) × Fin 2) {δ : EuclideanSpace ℝ S}
    (hδ : HasIntegerCharge 0 q (fun σ ↦ linkEquiv (L σ)) δ) :
    let h := mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) c
    HasIntegerCharge 0 q (fun σ ↦
        linkEquiv (h • (L σ).1 - (if (L σ).2 = ν then Pi.single ν 1 else 0), (L σ).2))
      (-(normalLinkReflection ν L).symm δ) := by
  intro h l
  obtain ⟨m, hm⟩ := hδ fun v ↦ l (vertexEquiv (h • vertexEquiv.symm v))
  refine ⟨-m, ?_⟩
  have e₁ (s : S → CubicalCell (Fin 2 → ℤ) (Fin 2) 1)
      (l' : CubicalCell (Fin 2 → ℤ) (Fin 2) 0 → ℤ) :
      linkRead 1 s (fun b ↦ ((coboundary (fun i ↦ Pi.single i 1) 0 l' b : ℤ) : ℝ)) =
        linkCoboundary 0 s (fun v ↦ (l' v : ℝ)) := by
    rw [← coboundary_intCast]
    rfl
  rw [e₁] at hm ⊢
  rw [inner_linkCoboundary_mirrorReflection ν c L δ (fun v ↦ (l v : ℝ))]
  change -⟪δ, linkCoboundary 0 (fun σ ↦ linkEquiv (L σ))
    (fun v ↦ ((l (vertexEquiv (h • vertexEquiv.symm v)) : ℤ) : ℝ))⟫ = _
  rw [hm]
  push_cast
  ring

end AbelianGauge
