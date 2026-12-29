/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationCurved

/-!
# Critical configurations in a complex colour subspace

On a linear fibre only its tangent vectors must take values in the complex span.
The trace identity then turns the Green operator into a right inverse on the full
dual. Symmetry gives nondegeneracy. A quadratic bound for the analytic remainder
gradient gives the analytic critical configuration, uniformly in the offset.
-/

@[expose] public section

open Metric Topology Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {A κ Λ η η' Y Z : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A] [Fintype κ] [DecidableEq κ] [Fintype Λ] [DecidableEq Λ]
  [Fintype η] [Fintype η'] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] {𝔤 : Submodule ℝ A}
  (b : Module.Basis κ ℝ 𝔤) (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
  (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', (τ ((b c : A) * b c')).re = if c = c' then 1 else 0)
  (S : ScaledSupData ℂ Λ η A) (T : ScaledSupData ℂ Λ η' A)
  (P : ScaledSup S →L[ℂ] ScaledSup S →L[ℂ] ℂ) (J' : Y →L[ℂ] ℂ)
  (Q : ScaledSup S →L[ℂ] ScaledSup S →L[ℂ] Y)
  (G : ScaledSup S →L[ℂ] Z)
  (hG : ∀ x, G x = 0 → ∀ l, ScaledSup.toFun x l ∈ Submodule.span ℂ (𝔤 : Set A))
  (𝔊 : ScaledSup T →L[ℂ] ScaledSup S) (h𝔊K : ∀ w, G (𝔊 w) = 0)
  (h𝔊 : ∀ δ, G δ = 0 → ∀ w,
    (1 / 2 : ℂ) * (P (𝔊 w) δ + P δ (𝔊 w) - J' (Q (𝔊 w) δ + Q δ (𝔊 w))) =
      ∑ l, τ (ScaledSup.toFun δ l * ScaledSup.toFun w l))

local notation "gradB" => ScaledSup.dualGradient S T (fun c ↦ (b c : A))

include h𝔤 htr hb in
/-- The subspace condition is necessary as well as sufficient for the gradient
pairing to represent every functional on a direction. -/
theorem mem_span_iff_forall_sum_trace_mul_toFun_dualGradient (x : ScaledSup S) :
    (∀ l, ScaledSup.toFun x l ∈ Submodule.span ℂ (𝔤 : Set A)) ↔
      ∀ f : ScaledSup S →L[ℂ] ℂ,
        ∑ l, τ (ScaledSup.toFun x l * ScaledSup.toFun (gradB f) l) = f x := by
  refine ⟨fun hx f ↦ sum_trace_mul_toFun_dualGradient_of_mem_span b h𝔤 τ htr hb S T f x hx,
    fun h ↦ ?_⟩
  let y := ∑ l, ∑ i, τ (ScaledSup.toFun x l * (b i : A)) •
    ScaledSup.ofFun S (Pi.single l (b i : A))
  have he : x = y := by
    refine sub_eq_zero.mp (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun f ↦ ?_)
    rw [map_sub, ← h f, sub_eq_zero]
    simp only [ScaledSup.toFun_dualGradient, Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
      y, smul_eq_mul, mul_comm]
  rw [he]
  intro l
  change (ScaledSup.equiv S) y l ∈ _
  simp only [y, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, ScaledSup.equiv_apply,
    ScaledSup.toFun_ofFun]
  refine Submodule.sum_mem _ fun p _ ↦ Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ ?_
  by_cases hp : l = p
  · rw [hp, Pi.single_eq_same]
    exact Submodule.subset_span (b i).2
  · rw [Pi.single_eq_of_ne hp]
    exact Submodule.zero_mem _

omit [DecidableEq Λ] [FiniteDimensional ℂ A] in
include h𝔤 htr hb in
/-- The trace pairing is the coordinate dot product as soon as the first field
is admissible. The source field is arbitrary. -/
theorem sum_trace_mul_eq_dotProduct_of_mem_span (x w : Λ → A)
    (hx : ∀ l, x l ∈ Submodule.span ℂ (𝔤 : Set A)) :
    ∑ l, τ (x l * w l) =
      (fun p : Λ × κ ↦ τ ((b p.2 : A) * x p.1)) ⬝ᵥ fun p ↦ τ ((b p.2 : A) * w p.1) := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  conv_lhs =>
    rw [← PositiveLinearMap.sum_map_mul_smul_of_mem_span (b := b) h𝔤
      (fun i j ↦ htr (b i) (b j)) hb (hx l)]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]

omit [DecidableEq Λ] in
include h𝔤 htr hb in
/-- A symmetric constrained inverse in colour coordinates gives the unique field
Green operator. The constraint subspace may be the intersection of any family of
row kernels. Its real structure and positivity of the Hessian are unnecessary
once the inverse identity is known. -/
theorem existsUnique_constrainedGreen_of_trace (K : Submodule ℂ (Λ × κ → ℂ))
    {Δ M : Matrix (Λ × κ) (Λ × κ) ℂ} (hΔ : Δ.IsSymm) (hM : ∀ v, M *ᵥ v ∈ K)
    (hinv : ∀ y ∈ K, ∀ v, y ⬝ᵥ (Δ *ᵥ (M *ᵥ v)) = y ⬝ᵥ v) :
    let c := fun (x : Λ → A) (p : Λ × κ) ↦ τ ((b p.2 : A) * x p.1)
    let tangent := fun x : ScaledSup S ↦ c (ScaledSup.toFun x) ∈ K ∧
      ∀ l, ScaledSup.toFun x l ∈ Submodule.span ℂ (𝔤 : Set A)
    ∃! R : ScaledSup T →L[ℂ] ScaledSup S, (∀ w, tangent (R w)) ∧ ∀ x, tangent x → ∀ w,
      c (ScaledSup.toFun x) ⬝ᵥ (Δ *ᵥ c (ScaledSup.toFun (R w))) =
        ∑ l, τ (ScaledSup.toFun x l * ScaledSup.toFun w l) := by
  classical
  intro c tangent
  let C : ScaledSup T →ₗ[ℂ] Λ × κ → ℂ :=
    { toFun := fun w ↦ c (ScaledSup.toFun w)
      map_add' := by
        intro w z
        funext p
        simp only [c, ScaledSup.toFun_add, Pi.add_apply, mul_add, map_add]
      map_smul' := by
        intro a w
        funext p
        simp only [c, ScaledSup.toFun_smul, Pi.smul_apply, mul_smul_comm, map_smul,
          RingHom.id_apply] }
  let B : (Λ × κ → ℂ) →ₗ[ℂ] Λ → A :=
    { toFun := fun v l ↦ ∑ i, v (l, i) • (b i : A)
      map_add' := by
        intro w z
        funext l
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro a z
        funext l
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_assoc] }
  let R := (ScaledSup.equiv S).symm.toContinuousLinearMap.comp
    (B.comp (M.mulVecLin.comp C)).toContinuousLinearMap
  have hc (v) : c (B v) = v := by
    funext p
    change τ ((b p.2 : A) * ∑ i, v (p.1, i) • (b i : A)) = _
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul,
      PositiveLinearMap.map_mul_eq_ite_of_re (b := b) h𝔤 (fun i j ↦ htr (b i) (b j)) hb,
      mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hK (w) : tangent (R w) := by
    constructor
    · change c (B (M *ᵥ C w)) ∈ K
      rw [hc]
      exact hM _
    · intro l
      change ∑ i, (M *ᵥ C w) (l, i) • (b i : A) ∈ _
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (b i).2)
  have he (x) (hx : tangent x) (w : ScaledSup T) :
      c (ScaledSup.toFun x) ⬝ᵥ (Δ *ᵥ c (ScaledSup.toFun (R w))) =
        ∑ l, τ (ScaledSup.toFun x l * ScaledSup.toFun w l) := by
    change _ ⬝ᵥ (Δ *ᵥ c (B (M *ᵥ C w))) = _
    rw [hc, hinv _ hx.1]
    exact (sum_trace_mul_eq_dotProduct_of_mem_span b h𝔤 τ htr hb _ _ hx.2).symm
  refine ⟨R, ⟨hK, he⟩, fun R' hR' ↦ ?_⟩
  apply ContinuousLinearMap.ext
  intro w
  refine sub_eq_zero.mp (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun f ↦ ?_)
  have hs (u v : Λ × κ → ℂ) : u ⬝ᵥ (Δ *ᵥ v) = v ⬝ᵥ (Δ *ᵥ u) := by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hΔ.eq]
  have hf (x) (hx : tangent x) :
      c (ScaledSup.toFun (R (gradB f))) ⬝ᵥ (Δ *ᵥ c (ScaledSup.toFun x)) = f x :=
    (hs _ _).trans ((he x hx (gradB f)).trans
      (sum_trace_mul_toFun_dualGradient_of_mem_span b h𝔤 τ htr hb S T f x hx.2))
  rw [map_sub, sub_eq_zero, ← hf _ (hR'.1 w), ← hf _ (hK w)]
  exact (hR'.2 _ (hK _) w).trans (he _ (hK _) w).symm

include h𝔤 htr hb hG h𝔊K h𝔊

/-- On a fibre tangent to the complex span, the field Green identity suffices for
both uniqueness of the orthogonal lift and the critical equation. -/
theorem existsUnique_and_isCriticalConfiguration_iff_of_mem_span
    (c : ℂ) (J : ScaledSup S →L[ℂ] ℂ) {V : ScaledSup S → ℂ}
    {x : ScaledSup S} (hV : DifferentiableAt ℂ V x)
    {R : Set (ScaledSup S)} (hR : R ∈ 𝓝 x) :
    let β := fun δ z ↦ (1 / 2 : ℂ) * (P z δ + P δ z - J' (Q z δ + Q δ z))
    (∃! H, G H = G x ∧ ∀ δ, G δ = 0 → β δ H = 0) ∧
      ∀ H, G H = G x → (∀ δ, G δ = 0 → β δ H = 0) →
        (IsCriticalConfiguration id (fun z ↦
          (c + J z + (1 / 2 : ℂ) * (P z z - J' (Q z z)) + V z).re) G R (G x) x ↔
          x - H + 𝔊 (gradB J) + 𝔊 (gradB (fderiv ℂ V x)) = 0) := by
  intro β
  have hd (δ) (hδ : G δ = 0) (f : ScaledSup S →L[ℂ] ℂ) : β δ (𝔊 (gradB f)) = f δ :=
    (h𝔊 δ hδ (gradB f)).trans
      (sum_trace_mul_toFun_dualGradient_of_mem_span b h𝔤 τ htr hb S T f δ (hG δ hδ))
  have hn (z) (hz : G z = 0) (h : ∀ δ, G δ = 0 → β δ z = 0) : z = 0 := by
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun f ↦ ?_
    rw [← hd z hz f]
    exact Eq.trans (show β z (𝔊 (gradB f)) = β (𝔊 (gradB f)) z by
      unfold β
      rw [add_comm (P _ _), add_comm (Q _ _)]) (h _ (h𝔊K _))
  have he := existsUnique_and_forall_add_half_sub_add_eq_zero_iff_add_add_eq_zero P J' Q G
    (𝔊.comp gradB) (fun f ↦ h𝔊K _) hd hn x
  refine ⟨he.1, fun H hH hβ ↦ ?_⟩
  have h := (he.2 J (fderiv ℂ V x) (x - H) H (sub_add_cancel x H) hH hβ).2
  exact (isCriticalConfiguration_id_re_add_half_sub_add_iff c J P J' Q hV G hR).trans h

/-- For an analytic remainder whose gradient is quadratically bounded, the small
solutions form an analytic function of the offset. On offsets orthogonal to the
tangent space the solutions are exactly the critical configurations in the ball.
The thresholds depend only on the gradient bound, the radius and the Green bound. -/
theorem exists_analyticOnNhd_isCriticalConfiguration_re_iff_eq_add_of_mem_span
    (c : ℂ) (J : ScaledSup S →L[ℂ] ℂ) {V : ScaledSup S → ℂ}
    {a C B k j r ε₃ ε₄ : ℝ} (hV : AnalyticOnNhd ℂ V (ball 0 a))
    (hgrad : ∀ x ∈ ball (0 : ScaledSup S) a, ‖gradB (fderiv ℂ V x)‖ ≤ C * ‖x‖ ^ 2)
    (hC : 0 ≤ C) (hB : ‖𝔊‖ ≤ B) (hk : 0 ≤ k) (hj : 0 < j) (hJ : ‖𝔊 (gradB J)‖ ≤ j)
    (hr : 0 < r) (hrj : r ≤ k * j) (hε₃ : ε₃ ≤ a) (h2 : 2 * j ≤ ε₄)
    (hε₄ : ε₄ ≤ min (a / (4 * (1 + k)))
      (1 / (8 * B * C * ((1 + k) ^ 2 + (1 + k) + k ^ 2) + 1))) :
    ∃ ξ : ScaledSup S → ScaledSup S, AnalyticOnNhd ℂ ξ (ball 0 r) ∧
      ∀ H ∈ ball (0 : ScaledSup S) r, G (ξ H) = 0 ∧ ‖ξ H‖ < ε₄ ∧ ‖ξ H‖ < 3 * j ∧
        ξ H + 𝔊 (gradB J) + 𝔊 (gradB (fderiv ℂ V (ξ H + H))) = 0 ∧
        (∀ z : ScaledSup S, ‖z‖ < ε₄ →
          z + 𝔊 (gradB J) + 𝔊 (gradB (fderiv ℂ V (z + H))) = 0 → z = ξ H) ∧
        ((∀ δ, G δ = 0 → (1 / 2 : ℂ) * (P H δ + P δ H - J' (Q H δ + Q δ H)) = 0) →
          ∀ x : ScaledSup S, ‖x‖ < ε₃ → G x = G H →
            ((IsCriticalConfiguration id (fun z ↦
              (c + J z + (1 / 2 : ℂ) * (P z z - J' (Q z z)) + V z).re)
              G (ball 0 ε₃) (G x) x ∧ ‖x - H‖ < ε₄) ↔ x = ξ H + H)) := by
  have ha : AnalyticOnNhd ℂ (fun x ↦ gradB (fderiv ℂ V x)) (ball 0 a) :=
    (ContinuousLinearMap.analyticOnNhd gradB Set.univ).comp hV.fderiv (Set.mapsTo_univ _ _)
  obtain ⟨ξ, hξ, hsol⟩ := exists_analyticOnNhd_eq_sub_comp_add_of_small 𝔊 hB ha hgrad
    (-𝔊 (gradB J)) ((norm_nonneg _).trans hB) hC hk hj (by rwa [norm_neg]) h2 hε₄ hr hrj
  refine ⟨ξ, hξ, fun H hH ↦ ?_⟩
  obtain ⟨hε, h3, he, hu⟩ := hsol H hH
  have hGξ : G (ξ H) = 0 := by rw [he, map_sub, map_neg, h𝔊K, h𝔊K, neg_zero, sub_zero]
  have hξ0 : ξ H + 𝔊 (gradB J) + 𝔊 (gradB (fderiv ℂ V (ξ H + H))) = 0 := by
    refine Eq.trans ?_ (sub_eq_zero.2 he)
    abel
  have huniq (z : ScaledSup S) (hz : ‖z‖ < ε₄)
      (hz0 : z + 𝔊 (gradB J) + 𝔊 (gradB (fderiv ℂ V (z + H))) = 0) : z = ξ H :=
    hu z hz ((eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left hz0)).trans (by abel))
  refine ⟨hGξ, hε, h3, hξ0, huniq, fun hβ x hx hg ↦ ?_⟩
  have hv := (hV x (mem_ball_zero_iff.2 (hx.trans_le hε₃))).differentiableAt
  have hc := (existsUnique_and_isCriticalConfiguration_iff_of_mem_span b h𝔤 τ htr hb S T
    P J' Q G hG 𝔊 h𝔊K h𝔊 c J hv (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx))).2 H hg.symm hβ
  rw [hc]
  constructor
  · rintro ⟨hx0, hxr⟩
    exact (sub_eq_iff_eq_add).1 (huniq (x - H) hxr (by rwa [sub_add_cancel]))
  · rintro rfl
    rw [add_sub_cancel_right]
    exact ⟨hξ0, hε⟩

end LatticeGauge.Multiscale
