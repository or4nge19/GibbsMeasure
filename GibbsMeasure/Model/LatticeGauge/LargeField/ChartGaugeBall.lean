/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeMultiplier

/-!
# Gauge coefficients on the field ball

The pure gauge multiplier is Lipschitz and commutes with complex conjugation. The transformed
field and divergence source are chosen as functions of the Hermitian gauge parameter. In
particular they take the same values at a complex coordinate vector and its conjugate when
the parameter is reconstructed from real parts.
-/

@[expose] public section

open Finset Metric ScaledSup

namespace LatticeGauge

variable {A κ : Type*} [CStarAlgebra A] [Fintype κ] {𝔤 : Submodule ℝ A}

/-- The operator multiplying the colour Laplacian minus its identity part. The constants
precede the lattice, the weights and the choice of parameter space. -/
theorem exists_scaledSup_linkChart_multiplier (b : Module.Basis κ ℝ 𝔤)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (p : κ → A →L[ℂ] ℂ) (hp : ∀ i y, p i (star y) = star (p i y)) :
    ∃ ρ > 0, ∃ C ≥ 0, ∀ {X : Type*} [Fintype X] (S : Finset X) [DecidablePred (· ∈ S)]
      (Y : ScaledSupData ℂ {q : X × κ // q.1 ∈ S} Empty ℂ),
      (∀ (x : X) (hx : x ∈ S) (i j : κ), Y.weight ⟨(x, i), hx⟩ = Y.weight ⟨(x, j), hx⟩) →
      ∃ V : (X → selfAdjoint A) → ScaledSup Y →L[ℂ] ScaledSup Y,
        (∀ s u q, toFun (V s u) q = p q.1.2
          ((fderiv ℂ (fun h ↦ linkChart (-(s q.1.1 : A)) 0 (-((s q.1.1 : A) + h))) 0 -
            ContinuousLinearMap.id ℂ A) (∑ i, toFun u ⟨(q.1.1, i), q.2⟩ • (b i : A)))) ∧
        ∀ s, (∀ x, ‖(s x : A)‖ ≤ ρ) →
          (∀ u, toFun (V s (ofFun Y (star u))) = star (toFun (V s (ofFun Y u)))) ∧
          (∀ r, 0 ≤ r → (∀ x, ‖(s x : A)‖ ≤ r) → ‖V s‖ ≤ C * r) ∧
          ∀ t, (∀ x, ‖(t x : A)‖ ≤ ρ) → ∀ d, 0 ≤ d →
            (∀ x, ‖(s x : A) - (t x : A)‖ ≤ d) → ‖V s - V t‖ ≤ C * d := by
  obtain ⟨r, hr, K, hK, h⟩ := exists_norm_fderiv_linkChart_zero_sub_le (A := A)
  obtain ⟨δ, hδ, hstar⟩ := exists_isSelfAdjoint_fderiv_linkChart_zero_apply A
  refine ⟨min r (δ / 2), by positivity,
    (∑ i, ‖p i‖) * (∑ i, ‖(b i : A)‖) * K, by positivity, ?_⟩
  intro X _ S _ Y hw
  obtain ⟨M, hM, hnorm⟩ := exists_scaledSup_colourMultiplier b p S Y hw
  let T (s : X → selfAdjoint A) (x : X) :=
    fderiv ℂ (fun h ↦ linkChart (-(s x : A)) 0 (-((s x : A) + h))) 0 -
      ContinuousLinearMap.id ℂ A
  refine ⟨fun s ↦ M (T s), fun s ↦ hM (T s), fun s hs ↦ ⟨?_, ?_, ?_⟩⟩
  · intro u
    funext q
    have hs' := hstar (s q.1.1) (s q.1.1).2
      (lt_of_le_of_lt (le_trans (hs q.1.1) (min_le_right _ _)) (half_lt_self hδ))
    have ht := (T s q.1.1).map_star_of_forall_isSelfAdjoint fun y hy ↦ (hs' y hy).sub hy
    have hb (i : κ) : star (b i : A) = (b i : A) := h𝔤 (b i).2
    rw [Pi.star_apply, hM, hM, ← hp, ← ht]
    simp only [toFun_ofFun, star_sum, star_smul, hb, Pi.star_apply]
  · intro a ha hsa
    rw [mul_assoc _ K a]
    exact hnorm _ _ (by positivity) fun x ↦
      (h _ (le_trans (hs x) (min_le_left _ _))).1.trans (mul_le_mul_of_nonneg_left (hsa x) hK)
  · intro t ht d hd hst
    rw [← map_sub, mul_assoc _ K d]
    refine hnorm _ _ (by positivity) fun x ↦ ?_
    rw [Pi.sub_apply]
    unfold T
    rw [sub_sub_sub_cancel_right]
    exact ((h _ (le_trans (hs x) (min_le_left _ _))).2 _
      (le_trans (ht x) (min_le_left _ _))).trans (mul_le_mul_of_nonneg_left (hst x) hK)

/-- Uniform choice of the transformed field and of the source on the scaled ball. Here
`B` bounds synthesis in the value and first difference norms. The source has size at most
the original divergence plus its Lipschitz constant times the radius. -/
theorem exists_scaledSup_linkChart_source (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ i y, p i (star y) = star (p i y)) :
    ∃ ρ > 0, ∃ C ≥ 0, ∀ {ι X E : Type*} [Fintype ι] [Fintype X] [AddCommGroup X]
      [NormedAddCommGroup E] (e : ι → X) (W : LatticeLink X ι → unitary A)
      (A₁ : LatticeLink X ι → selfAdjoint A) (s : E → X → selfAdjoint A)
      (S : Finset X) [DecidablePred (· ∈ S)]
      (Y : ScaledSupData ℂ {q : X × κ // q.1 ∈ S} Empty ℂ) (w : X → ℝ)
      (L B α x₁ : ℝ), 1 ≤ L → 0 ≤ B → 0 ≤ α → 0 ≤ x₁ → x₁ + 2 * B * α ≤ ρ →
      (∀ q, Y.weight q = w q.1.1 ^ 2) → (∀ x, 1 ≤ w x) →
      (∀ x μ, w x ≤ L * w (x - e μ)) →
      (∀ l : LatticeLink X ι, w l.site * ‖(A₁ l : A)‖ ≤ x₁) →
      (∀ x, w x ^ 2 * ‖backgroundDivergence e W A₁ x‖ ≤ x₁) →
      s 0 = 0 → (∀ u v x, ‖(s u x : A) - (s v x : A)‖ ≤ B * ‖u - v‖) →
      (∀ u v (l : LatticeLink X ι), w l.site * ‖(gaugeDirection e W (s u) l : A) -
        (gaugeDirection e W (s v) l : A)‖ ≤ B * ‖u - v‖) →
      let P := ∑ i, ‖p i‖
      let K := P * ((C * Fintype.card ι * (4 * L ^ 2) + 2 * Real.exp 2) *
        (x₁ + 2 * B * α) * B)
      ∃ (F : (X → selfAdjoint A) → LatticeLink X ι → selfAdjoint A)
        (a : (X → selfAdjoint A) → ScaledSup Y),
        (∀ t q, toFun (a t) q = p q.1.2 (backgroundDivergence e W (F t) q.1.1 +
          fderiv ℂ (fun h ↦ linkChart (-(t q.1.1 : A)) 0 (-((t q.1.1 : A) + h))) 0
            (backgroundDivergence e W (gaugeDirection e W t) q.1.1))) ∧
        ∀ u ∈ closedBall (0 : E) α,
          twistField W (F (s u)) = gaugeTransform LatticeLink.site (LatticeLink.target e)
            (fun x ↦ selfAdjoint.expUnitary (-s u x)) (twistField W A₁) ∧
          (∀ l : LatticeLink X ι, w l.site * ‖(F (s u) l : A)‖ ≤ 2 * (x₁ + B * ‖u‖)) ∧
          star (toFun (a (s u))) = toFun (a (s u)) ∧ ‖a (s u)‖ ≤ P * x₁ + K * ‖u‖ ∧
          ∀ v ∈ closedBall (0 : E) α, ‖a (s u) - a (s v)‖ ≤ K * ‖u - v‖ := by
  classical
  obtain ⟨r, hr, hF⟩ := exists_twistField_eq_gaugeTransform_and_norm_le A
  obtain ⟨δ, hδ, C, hC, hM⟩ := exists_weighted_norm_backgroundDivergence_add_fderiv_sub_le A
  obtain ⟨z, hz, hz'⟩ := exists_isSelfAdjoint_fderiv_linkChart_zero_apply A
  refine ⟨min r (min δ (z / 2)), by positivity, C, hC, ?_⟩
  intro ι X E _ _ _ _ e W A₁ s S _ Y w L B α x₁ hL hB hα hx hsmall hY hw hi hA hδA
    hs hs' hd P K
  let T := x₁ + 2 * B * α
  have hT : 0 ≤ T := by unfold T; positivity
  obtain ⟨hTr, hTδ, hTz⟩ := (show T ≤ r ∧ T ≤ δ ∧ T ≤ z / 2 from by
    simpa only [le_min_iff] using hsmall)
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hP : 0 ≤ P := by unfold P; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hxT : x₁ ≤ T := le_add_of_nonneg_right (by positivity)
  have hAT (l) : ‖(A₁ l : A)‖ ≤ r :=
    (le_mul_of_one_le_left (norm_nonneg _) (hw l.site)).trans
      ((hA l).trans (hxT.trans hTr))
  have hsT (u : E) (hu : u ∈ closedBall (0 : E) α) (x) : ‖(s u x : A)‖ ≤ T := by
    have hu' := mem_closedBall_zero_iff.mp hu
    have h : ‖(s u x : A)‖ ≤ B * ‖u‖ := by simpa [hs] using hs' u 0 x
    exact h.trans ((mul_le_mul_of_nonneg_left hu' hB).trans (by unfold T; nlinarith))
  have hdu (u : E) (l : LatticeLink X ι) :
      w l.site * ‖(gaugeDirection e W (s u) l : A)‖ ≤ B * ‖u‖ := by
    simpa [hs] using hd u 0 l
  have hex (t : X → selfAdjoint A) : ∃ Z : LatticeLink X ι → selfAdjoint A,
      (t = 0 → Z = A₁) ∧ ((∀ x, ‖(t x : A)‖ ≤ r) →
        twistField W Z = gaugeTransform LatticeLink.site (LatticeLink.target e)
          (fun x ↦ selfAdjoint.expUnitary (-t x)) (twistField W A₁) ∧
        ∀ l, ‖(Z l : A)‖ ≤ 2 * (‖(A₁ l : A)‖ + ‖(gaugeDirection e W t l : A)‖)) := by
    by_cases h : t = 0
    · subst t
      refine ⟨A₁, fun _ ↦ rfl, fun _ ↦ ⟨?_, fun l ↦ ?_⟩⟩
      · simp only [Pi.zero_apply, neg_zero, selfAdjoint.expUnitary_zero]
        exact (gaugeTransform_one _ _ _).symm
      · linarith [norm_nonneg (A₁ l : A), norm_nonneg (gaugeDirection e W 0 l : A)]
    by_cases ht : ∀ x, ‖(t x : A)‖ ≤ r
    · obtain ⟨Z, he, hn⟩ := hF e W A₁ t ht hAT
      exact ⟨Z, fun h' ↦ (h h').elim, fun _ ↦ ⟨he, hn⟩⟩
    exact ⟨A₁, fun _ ↦ rfl, fun h' ↦ (ht h').elim⟩
  choose F hzero hfield using hex
  have hfu (u : E) (hu : u ∈ closedBall (0 : E) α) :=
    hfield (s u) fun x ↦ (hsT u hu x).trans hTr
  have hbound (u : E) (hu : u ∈ closedBall (0 : E) α) (l : LatticeLink X ι) :
      w l.site * ‖(F (s u) l : A)‖ ≤ 2 * (x₁ + B * ‖u‖) := by
    refine (mul_le_mul_of_nonneg_left ((hfu u hu).2 l) (zero_le_one.trans (hw l.site))).trans ?_
    rw [mul_left_comm, mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add (hA l) (hdu u l)) zero_le_two
  have hft (u : E) (hu : u ∈ closedBall (0 : E) α) (l) : ‖(F (s u) l : A)‖ ≤ 2 * T := by
    refine (le_mul_of_one_le_left (norm_nonneg _) (hw l.site)).trans ((hbound u hu l).trans ?_)
    have := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hu) hB
    unfold T
    nlinarith
  let g (t : X → selfAdjoint A) (x : X) :=
    fderiv ℂ (fun h ↦ linkChart (-(t x : A)) 0 (-((t x : A) + h))) 0
  let f (t : X → selfAdjoint A) (x : X) := backgroundDivergence e W (F t) x +
    g t x (backgroundDivergence e W (gaugeDirection e W t) x)
  let a (t : X → selfAdjoint A) := ofFun Y fun q ↦ p q.1.2 (f t q.1.1)
  have hcoord (i : κ) (x : X) (y : A) :
      w x ^ 2 * ‖p i y‖ ≤ P * (w x ^ 2 * ‖y‖) := by
    have hpi : ‖p i‖ ≤ P :=
      single_le_sum (f := fun j ↦ ‖p j‖) (fun _ _ ↦ norm_nonneg _) (mem_univ i)
    rw [mul_left_comm P]
    exact mul_le_mul_of_nonneg_left (((p i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hpi (norm_nonneg _))) (sq_nonneg _)
  have h0 : ‖a (s 0)‖ ≤ P * x₁ := by
    refine (ScaledSup.norm_le_iff (by positivity)).2 ⟨fun q ↦ ?_, fun j ↦ isEmptyElim j⟩
    have hz0 : backgroundDivergence e W 0 q.1.1 = 0 := by
      simp [backgroundDivergence_apply]
    rw [hY]
    change _ * ‖p _ (f _ _)‖ ≤ _
    unfold f
    rw [hs, hzero _ rfl, map_zero, hz0, map_zero, add_zero]
    exact (hcoord _ _ _).trans (mul_le_mul_of_nonneg_left (hδA _) hP)
  have lip (u : E) (hu : u ∈ closedBall (0 : E) α)
      (v : E) (hv : v ∈ closedBall (0 : E) α) : ‖a (s u) - a (s v)‖ ≤ K * ‖u - v‖ := by
    refine (ScaledSup.norm_le_iff (by positivity)).2 ⟨fun q ↦ ?_, fun j ↦ isEmptyElim j⟩
    have hsum (l : LatticeLink X ι) :
      w l.site * (‖(A₁ l : A)‖ + ‖(gaugeDirection e W (s u) l : A)‖ +
        ‖(gaugeDirection e W (s v) l : A)‖) ≤ T := by
      rw [mul_add, mul_add]
      refine (add_le_add (add_le_add (hA l) (hdu u l)) (hdu v l)).trans ?_
      unfold T
      linarith [mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hu) hB,
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hv) hB]
    have hm := hM e W A₁ (F (s u)) (F (s v)) (s u) (s v) w (fun l ↦ w l.site)
      L T (B * ‖u - v‖) (hfu u hu).1 (hfu v hv).1 hL₀ hT hTδ (fun l ↦ hw l.site)
      (fun x ↦ (hsT u hu x).trans hTδ) (fun x ↦ (hsT v hv x).trans hTδ)
      (hft u hu) (hft v hv) hsum (hd u v) q.1.1 (zero_le_one.trans (hw _)) (hi _)
      (fun _ ↦ le_mul_of_one_le_left (zero_le_one.trans (hw _)) hL)
      ((hδA _).trans hxT) (hs' u v _)
    rw [hY, toFun_sub, Pi.sub_apply]
    change _ * ‖p q.1.2 (f (s u) q.1.1) - p q.1.2 (f (s v) q.1.1)‖ ≤ _
    rw [← map_sub]
    refine (hcoord _ _ _).trans ((mul_le_mul_of_nonneg_left hm hP).trans ?_)
    unfold K T
    exact le_of_eq (by ring)
  refine ⟨F, a, fun _ _ ↦ rfl, fun u hu ↦
    ⟨(hfu u hu).1, hbound u hu, ?_, ?_, lip u hu⟩⟩
  · funext q
    have ht := hz' (s u q.1.1) (s u q.1.1).2
      ((hsT u hu _).trans_lt (hTz.trans_lt (half_lt_self hz)))
    have hf : IsSelfAdjoint (f (s u) q.1.1) :=
      (isSelfAdjoint_backgroundDivergence _ _ _ _).add
        (ht _ (isSelfAdjoint_backgroundDivergence _ _ _ _))
    change star (p q.1.2 (f (s u) q.1.1)) = _
    rw [← hp, hf.star_eq]
    rfl
  · have hh := lip u hu 0 (mem_closedBall_self hα)
    rw [sub_zero] at hh
    exact (norm_le_norm_sub_add _ (a (s 0))).trans
      ((add_le_add hh h0).trans_eq (add_comm _ _))

end LatticeGauge
