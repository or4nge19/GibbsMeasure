/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionExpansion

/-!
# The first variation of the action through the linearising change

T. Bałaban, CMP 102 (1985), 277, (74)–(90): for `𝒜 = weightedWilsonActionC e τ c W` at a
background `W` of any curvature, the first variation (84) and the splitting (81), with `V` of
(80), of `𝒜(T (B - H D(B)))` and of the functional (74) at a symmetric bilinear form `P` (the
print's `Δ_π`); the analyticity of `V`; and `𝒜′(0)` as the current pairing of (27).

* `exists_hasFDerivAt_weightedWilsonActionC_comp_sub_eq_add_remainder`,
  `exists_hasFDerivAt_weightedWilsonActionC_bilinear_comp_sub_eq_add_remainder`: (84);
* `weightedWilsonActionC_comp_sub_sub_quadratic_eq_remainder`,
  `weightedWilsonActionC_bilinear_comp_sub_eq_add_remainder`: (81) with `V` of (80).
-/

@[expose] public section

namespace LatticeGauge

/-- The first variation (84) of `𝔉(B) = 𝒜(T (B - H D(B)))` (CMP 102, (74)–(90)) at every `B`
where `D` is differentiable: `𝔉′(B) δ = J (T δ) + (Δ (T B) (T δ) - J (T H Q(B, δ))) + V′(B) δ`,
`J = 𝒜′(0)`, `Δ = 𝒜″(0)`, `V′(B)` the term (85), the two terms of (88), the term of (89) and the
remainder term (90). An identity; no symmetry of `Δ` or `Q` is used. -/
theorem exists_hasFDerivAt_weightedWilsonActionC_comp_sub_eq_add_remainder
    {X ι A Γ E Y : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι]
    [LinearOrder ι] [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : ι → X) (τ : A →L[ℂ] ℂ)
    (c : LatticePlaquette X ι → ℂ) (W : LatticeLink X ι → Γ)
    (T : E →L[ℂ] (LatticeLink X ι → A)) (H : Y →L[ℂ] E) (Q : E →L[ℂ] E →L[ℂ] Y) {D : E → Y}
    {B : E} (hD : DifferentiableAt ℂ D B) :
    ∃ ℓ : E →L[ℂ] ℂ,
      HasFDerivAt (fun B ↦ weightedWilsonActionC e τ c W (T (B - H (D B)))) ℓ B ∧
      ∀ δ, ℓ δ = fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T δ) +
        (fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 (T B) (T δ) -
          fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (Q B δ)))) +
        (-fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (fderiv ℂ D B δ - Q B δ))) -
          fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 (T B)
            (T (H (fderiv ℂ D B δ))) -
          fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 (T (H (D B))) (T δ) +
          fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 (T (H (D B)))
            (T (H (fderiv ℂ D B δ))) +
          (fderiv ℂ (weightedWilsonActionC e τ c W) (T (B - H (D B))) -
            fderiv ℂ (weightedWilsonActionC e τ c W) 0 -
            fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 (T (B - H (D B))))
            (T (δ - H (fderiv ℂ D B δ)))) := by
  have hg : HasFDerivAt (fun B ↦ T (B - H (D B))) (T ∘L (1 - H ∘L fderiv ℂ D B)) B :=
    T.hasFDerivAt.comp B ((hasFDerivAt_id B).sub (H.hasFDerivAt.comp B hD.hasFDerivAt))
  have hA := ((analyticAt_weightedWilsonActionC e τ c W
    (T (B - H (D B)))).differentiableAt.hasFDerivAt).comp B hg
  refine ⟨_, hA, fun δ ↦ ?_⟩
  simp only [sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, one_apply_eq_self,
    map_sub]
  ring

/-- The splitting (81) of `𝒜(T (B - H D(B)))` (CMP 102, (74)–(81)) with `V` of (80):
`V(B) = -J (T H (D(B) - ½ Q(B, B))) - Δ (T B) (T H D(B)) + ½ Δ (T H D(B)) (T H D(B)) + V₀(χ)`,
`χ = T (B - H D(B))`, `V₀` the Taylor remainder of `𝒜` of order three. An identity; it uses only
the symmetry of `Δ = 𝒜″(0)`. -/
theorem weightedWilsonActionC_comp_sub_sub_quadratic_eq_remainder
    {X ι A Γ E Y : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι]
    [LinearOrder ι] [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : ι → X) (τ : A →L[ℂ] ℂ)
    (c : LatticePlaquette X ι → ℂ) (W : LatticeLink X ι → Γ)
    (T : E →L[ℂ] (LatticeLink X ι → A)) (H : Y →L[ℂ] E) (Q : E →L[ℂ] E →L[ℂ] Y) (D : E → Y)
    (B : E) :
    weightedWilsonActionC e τ c W (T (B - H (D B))) - weightedWilsonActionC e τ c W 0 -
        fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T B) -
        (1 / 2 : ℂ) * (fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 (T B) (T B) -
          fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (Q B B)))) =
      -fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (D B - (1 / 2 : ℂ) • Q B B))) -
        fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 (T B) (T (H (D B))) +
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 (T (H (D B)))
          (T (H (D B))) +
        (weightedWilsonActionC e τ c W (T (B - H (D B))) - weightedWilsonActionC e τ c W 0 -
          fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (B - H (D B))) -
          (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0
            (T (B - H (D B))) (T (B - H (D B)))) := by
  have hsym : IsSymmSndFDerivAt ℂ (weightedWilsonActionC e τ c W) 0 :=
    ((analyticAt_weightedWilsonActionC e τ c W 0).contDiffAt (n := ⊤)).isSymmSndFDerivAt_of_omega
  have hs := hsym (T (H (D B))) (T B)
  simp only [map_sub, map_smul, sub_apply, smul_eq_mul]
  linear_combination (-(1 / 2 : ℂ)) * hs

/-- `V` of (80) and its derivative are analytic on every set on which `D` is analytic. -/
theorem analyticOnNhd_weightedWilsonActionC_comp_sub_sub_quadratic
    {X ι A Γ E Y : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι]
    [LinearOrder ι] [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : ι → X) (τ : A →L[ℂ] ℂ)
    (c : LatticePlaquette X ι → ℂ) (W : LatticeLink X ι → Γ)
    (T : E →L[ℂ] (LatticeLink X ι → A)) (H : Y →L[ℂ] E) (Q : E →L[ℂ] E →L[ℂ] Y) {D : E → Y}
    {s : Set E} (hD : AnalyticOnNhd ℂ D s) :
    AnalyticOnNhd ℂ (fun B ↦ weightedWilsonActionC e τ c W (T (B - H (D B))) -
        weightedWilsonActionC e τ c W 0 - fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T B) -
        (1 / 2 : ℂ) * (fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 (T B) (T B) -
          fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (Q B B))))) s ∧
      AnalyticOnNhd ℂ (fderiv ℂ (fun B ↦ weightedWilsonActionC e τ c W (T (B - H (D B))) -
        weightedWilsonActionC e τ c W 0 - fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T B) -
        (1 / 2 : ℂ) * (fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 (T B) (T B) -
          fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (Q B B)))))) s := by
  have hV : AnalyticOnNhd ℂ (fun B ↦ weightedWilsonActionC e τ c W (T (B - H (D B))) -
      weightedWilsonActionC e τ c W 0 - fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T B) -
      (1 / 2 : ℂ) * (fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 (T B) (T B) -
        fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (Q B B))))) s := by
    intro B hB
    have hg : AnalyticAt ℂ (fun B ↦ T (B - H (D B))) B :=
      (T.analyticAt _).comp (analyticAt_id.sub ((H.analyticAt _).comp (hD B hB)))
    have hW : AnalyticAt ℂ (fun B ↦ weightedWilsonActionC e τ c W (T (B - H (D B)))) B :=
      AnalyticAt.comp (g := weightedWilsonActionC e τ c W) (f := fun B ↦ T (B - H (D B)))
        (analyticAt_weightedWilsonActionC e τ c W (T (B - H (D B)))) hg
    have hJ : AnalyticAt ℂ (fun B ↦ fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T B)) B :=
      ((fderiv ℂ (weightedWilsonActionC e τ c W) 0).comp T).analyticAt B
    have hΔ : AnalyticAt ℂ
        (fun B ↦ fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 (T B) (T B)) B :=
      ((fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0).analyticAt_bilinear
        (T B, T B)).comp₂ (T.analyticAt B) (T.analyticAt B)
    have hQ0 : AnalyticAt ℂ (fun B ↦ Q B B) B :=
      (Q.analyticAt_bilinear (B, B)).comp₂ analyticAt_id analyticAt_id
    have hQ : AnalyticAt ℂ
        (fun B ↦ fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (Q B B)))) B :=
      (((fderiv ℂ (weightedWilsonActionC e τ c W) 0).comp (T.comp H)).analyticAt _).comp hQ0
    exact ((hW.sub analyticAt_const).sub hJ).sub (analyticAt_const.mul (hΔ.sub hQ))
  exact ⟨hV, hV.fderiv⟩

/-- At unit weights `J = 𝒜′(0)` is the current pairing `J h = ξ³ ∑_l τ (h(l) 𝐉_ξ(W)(l))` of
CMP 102, (27), on all plaquettes, for a cyclic `τ` and every background `W`. -/
theorem fderiv_weightedWilsonActionC_zero_apply_eq_current
    {X ι A Γ : Type*} [CStarAlgebra A] [Nontrivial A] [AddCommGroup X] [Fintype X] [Fintype ι]
    [LinearOrder ι] [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A] (e : ι → X) (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (proj : A →L[ℂ] A) {ξ : ℝ} (hξ : ξ ≠ 0)
    (W : LatticeLink X ι → Γ) (h : LatticeLink X ι → A)
    (hproj : ∀ l z, τ (h l * proj z) = τ (h l * z)) :
    fderiv ℂ (weightedWilsonActionC e τ (fun _ ↦ 1) W) 0 h = (ξ : ℂ) ^ 3 * ∑ l, τ (h l *
      current e proj ξ ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W) l) := by
  change fderiv ℂ (wilsonActionC e τ W) 0 h = _
  have H := fderiv_wilsonActionC_apply e τ hτ proj hξ W 0 h fun l z ↦ by
    simpa only [Pi.zero_apply, smul_zero, neg_zero, NormedSpace.expDeriv_zero_apply,
      NormedSpace.exp_zero, mul_one] using hproj l z
  simpa only [Pi.zero_apply, smul_zero, neg_zero, NormedSpace.expDeriv_zero_apply,
    NormedSpace.exp_zero, mul_one, expField_zero, one_mul] using H

/-- The first variation (84) of the functional (74) `𝒜(0) + J χ + ½ P χ χ + V₀(χ)`,
`χ = T (B - H D(B))`, at a symmetric continuous bilinear form `P` (the print's `Δ_π`): the
formula of `exists_hasFDerivAt_weightedWilsonActionC_comp_sub_eq_add_remainder` with `P` in the
place of `𝒜″(0)` and the term (85) as `-J (T H D₃′(B) δ)`, `D₃ = D - ½ Q(·, ·)`. -/
theorem exists_hasFDerivAt_weightedWilsonActionC_bilinear_comp_sub_eq_add_remainder
    {X ι A Γ E Y : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι]
    [LinearOrder ι] [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : ι → X) (τ : A →L[ℂ] ℂ)
    (c : LatticePlaquette X ι → ℂ) (W : LatticeLink X ι → Γ)
    (T : E →L[ℂ] (LatticeLink X ι → A)) (H : Y →L[ℂ] E) (Q : E →L[ℂ] E →L[ℂ] Y)
    (hQ : ∀ x y, Q x y = Q y x)
    (P : (LatticeLink X ι → A) →L[ℂ] (LatticeLink X ι → A) →L[ℂ] ℂ) (hP : ∀ x y, P x y = P y x)
    {D : E → Y} {B : E} (hD : DifferentiableAt ℂ D B) :
    ∃ ℓ : E →L[ℂ] ℂ,
      HasFDerivAt (fun B ↦ weightedWilsonActionC e τ c W 0 +
        fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (B - H (D B))) +
        (1 / 2 : ℂ) * P (T (B - H (D B))) (T (B - H (D B))) +
        (weightedWilsonActionC e τ c W (T (B - H (D B))) - weightedWilsonActionC e τ c W 0 -
          fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (B - H (D B))) -
          (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0
            (T (B - H (D B))) (T (B - H (D B))))) ℓ B ∧
      ∀ δ, ℓ δ = fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T δ) +
        (P (T B) (T δ) - fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (Q B δ)))) +
        (-fderiv ℂ (weightedWilsonActionC e τ c W) 0
            (T (H (fderiv ℂ (fun y ↦ D y - (1 / 2 : ℂ) • Q y y) B δ))) -
          P (T B) (T (H (fderiv ℂ D B δ))) - P (T (H (D B))) (T δ) +
          P (T (H (D B))) (T (H (fderiv ℂ D B δ))) +
          (fderiv ℂ (weightedWilsonActionC e τ c W) (T (B - H (D B))) -
            fderiv ℂ (weightedWilsonActionC e τ c W) 0 -
            fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 (T (B - H (D B))))
            (T (δ - H (fderiv ℂ D B δ)))) := by
  have hg : HasFDerivAt (fun B ↦ T (B - H (D B))) (T ∘L (1 - H ∘L fderiv ℂ D B)) B :=
    T.hasFDerivAt.comp B ((hasFDerivAt_id B).sub (H.hasFDerivAt.comp B hD.hasFDerivAt))
  have hA := ((analyticAt_weightedWilsonActionC e τ c W
    (T (B - H (D B)))).differentiableAt.hasFDerivAt).comp B hg
  have hJ := (fderiv ℂ (weightedWilsonActionC e τ c W) 0).hasFDerivAt.comp B hg
  have hPq := (P.hasFDerivAt.comp B hg).clm_apply hg
  have hΔq := ((fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0).hasFDerivAt.comp B
    hg).clm_apply hg
  have hF := (((hasFDerivAt_const (weightedWilsonActionC e τ c W 0) B).add hJ).add
    (hPq.const_mul (1 / 2 : ℂ))).add (((hA.sub (hasFDerivAt_const
      (weightedWilsonActionC e τ c W 0) B)).sub hJ).sub (hΔq.const_mul (1 / 2 : ℂ)))
  refine ⟨_, hF, fun δ ↦ ?_⟩
  have hsym : IsSymmSndFDerivAt ℂ (weightedWilsonActionC e τ c W) 0 :=
    ((analyticAt_weightedWilsonActionC e τ c W 0).contDiffAt (n := ⊤)).isSymmSndFDerivAt_of_omega
  have hD3 : fderiv ℂ (fun y ↦ D y - (1 / 2 : ℂ) • Q y y) B δ = fderiv ℂ D B δ - Q B δ := by
    have h3 : HasFDerivAt (fun y ↦ D y - (1 / 2 : ℂ) • Q y y)
        (fderiv ℂ D B - (1 / 2 : ℂ) • ((Q B).comp (ContinuousLinearMap.id ℂ E) + Q.flip B)) B :=
      hD.hasFDerivAt.fun_sub ((Q.hasFDerivAt.clm_apply (hasFDerivAt_id B)).fun_const_smul
        (1 / 2 : ℂ))
    rw [h3.fderiv]
    simp only [_root_.sub_apply, _root_.smul_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, hQ δ B]
    rw [← two_smul ℂ (Q B δ), smul_smul]
    norm_num
  have hsΔ := hsym (T (δ - H (fderiv ℂ D B δ))) (T (B - H (D B)))
  have hsP := hP (T (δ - H (fderiv ℂ D B δ))) (T (B - H (D B)))
  rw [hD3]
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
    Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    one_apply_eq_self, map_sub, zero_apply, zero_add] at hsΔ hsP ⊢
  linear_combination (1 / 2 : ℂ) * hsP - (1 / 2 : ℂ) * hsΔ

/-- The functional (74) at a symmetric bilinear form `P` splits as (81) with `V` of (80): the
formula of `weightedWilsonActionC_comp_sub_sub_quadratic_eq_remainder` with `P` for `𝒜″(0)`. -/
theorem weightedWilsonActionC_bilinear_comp_sub_eq_add_remainder
    {X ι A Γ E Y : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι]
    [LinearOrder ι] [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : ι → X) (τ : A →L[ℂ] ℂ)
    (c : LatticePlaquette X ι → ℂ) (W : LatticeLink X ι → Γ)
    (T : E →L[ℂ] (LatticeLink X ι → A)) (H : Y →L[ℂ] E) (Q : E →L[ℂ] E →L[ℂ] Y)
    (P : (LatticeLink X ι → A) →L[ℂ] (LatticeLink X ι → A) →L[ℂ] ℂ) (hP : ∀ x y, P x y = P y x)
    (D : E → Y) (B : E) :
    weightedWilsonActionC e τ c W 0 +
        fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (B - H (D B))) +
        (1 / 2 : ℂ) * P (T (B - H (D B))) (T (B - H (D B))) +
        (weightedWilsonActionC e τ c W (T (B - H (D B))) - weightedWilsonActionC e τ c W 0 -
          fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (B - H (D B))) -
          (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0
            (T (B - H (D B))) (T (B - H (D B)))) =
      weightedWilsonActionC e τ c W 0 + fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T B) +
        (1 / 2 : ℂ) * (P (T B) (T B) -
          fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (Q B B)))) +
        (-fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (D B - (1 / 2 : ℂ) • Q B B))) -
          P (T B) (T (H (D B))) + (1 / 2 : ℂ) * P (T (H (D B))) (T (H (D B))) +
          (weightedWilsonActionC e τ c W (T (B - H (D B))) - weightedWilsonActionC e τ c W 0 -
            fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (B - H (D B))) -
            (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0
              (T (B - H (D B))) (T (B - H (D B))))) := by
  have hs := hP (T (H (D B))) (T B)
  simp only [map_sub, map_smul, _root_.sub_apply, smul_eq_mul] at hs ⊢
  linear_combination (-(1 / 2 : ℂ)) * hs

/-- `V` of (80) at a bilinear form `P` and its derivative are analytic on every set on which
`D` is analytic. -/
theorem analyticOnNhd_weightedWilsonActionC_bilinear_comp_sub_sub_quadratic
    {X ι A Γ E Y : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι]
    [LinearOrder ι] [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : ι → X) (τ : A →L[ℂ] ℂ)
    (c : LatticePlaquette X ι → ℂ) (W : LatticeLink X ι → Γ)
    (T : E →L[ℂ] (LatticeLink X ι → A)) (H : Y →L[ℂ] E) (Q : E →L[ℂ] E →L[ℂ] Y)
    (P : (LatticeLink X ι → A) →L[ℂ] (LatticeLink X ι → A) →L[ℂ] ℂ) {D : E → Y} {s : Set E}
    (hD : AnalyticOnNhd ℂ D s) :
    AnalyticOnNhd ℂ (fun B ↦ weightedWilsonActionC e τ c W 0 +
        fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (B - H (D B))) +
        (1 / 2 : ℂ) * P (T (B - H (D B))) (T (B - H (D B))) +
        (weightedWilsonActionC e τ c W (T (B - H (D B))) - weightedWilsonActionC e τ c W 0 -
          fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (B - H (D B))) -
          (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0
            (T (B - H (D B))) (T (B - H (D B)))) -
        weightedWilsonActionC e τ c W 0 - fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T B) -
        (1 / 2 : ℂ) * (P (T B) (T B) -
          fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (Q B B))))) s ∧
      AnalyticOnNhd ℂ (fderiv ℂ (fun B ↦ weightedWilsonActionC e τ c W 0 +
        fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (B - H (D B))) +
        (1 / 2 : ℂ) * P (T (B - H (D B))) (T (B - H (D B))) +
        (weightedWilsonActionC e τ c W (T (B - H (D B))) - weightedWilsonActionC e τ c W 0 -
          fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (B - H (D B))) -
          (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0
            (T (B - H (D B))) (T (B - H (D B)))) -
        weightedWilsonActionC e τ c W 0 - fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T B) -
        (1 / 2 : ℂ) * (P (T B) (T B) -
          fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (Q B B)))))) s := by
  have hV : AnalyticOnNhd ℂ (fun B ↦ weightedWilsonActionC e τ c W 0 +
      fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (B - H (D B))) +
      (1 / 2 : ℂ) * P (T (B - H (D B))) (T (B - H (D B))) +
      (weightedWilsonActionC e τ c W (T (B - H (D B))) - weightedWilsonActionC e τ c W 0 -
        fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (B - H (D B))) -
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0
          (T (B - H (D B))) (T (B - H (D B)))) -
      weightedWilsonActionC e τ c W 0 - fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T B) -
      (1 / 2 : ℂ) * (P (T B) (T B) -
        fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (Q B B))))) s := by
    intro B hB
    have hg : AnalyticAt ℂ (fun B ↦ T (B - H (D B))) B :=
      (T.analyticAt _).comp (analyticAt_id.sub ((H.analyticAt _).comp (hD B hB)))
    have hW : AnalyticAt ℂ (fun B ↦ weightedWilsonActionC e τ c W (T (B - H (D B)))) B :=
      AnalyticAt.comp (g := weightedWilsonActionC e τ c W) (f := fun B ↦ T (B - H (D B)))
        (analyticAt_weightedWilsonActionC e τ c W (T (B - H (D B)))) hg
    have hJg : AnalyticAt ℂ
        (fun B ↦ fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (B - H (D B)))) B :=
      ((fderiv ℂ (weightedWilsonActionC e τ c W) 0).analyticAt _).comp hg
    have hPg : AnalyticAt ℂ (fun B ↦ P (T (B - H (D B))) (T (B - H (D B)))) B :=
      AnalyticAt.comp (g := fun x : (LatticeLink X ι → A) × (LatticeLink X ι → A) ↦ P x.1 x.2)
        (f := fun B ↦ (T (B - H (D B)), T (B - H (D B)))) (P.analyticAt_bilinear _) (hg.prod hg)
    have hΔg : AnalyticAt ℂ (fun B ↦ fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0
        (T (B - H (D B))) (T (B - H (D B)))) B :=
      AnalyticAt.comp (g := fun x : (LatticeLink X ι → A) × (LatticeLink X ι → A) ↦
          fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 x.1 x.2)
        (f := fun B ↦ (T (B - H (D B)), T (B - H (D B))))
        ((fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0).analyticAt_bilinear _)
        (hg.prod hg)
    have hJ : AnalyticAt ℂ (fun B ↦ fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T B)) B :=
      ((fderiv ℂ (weightedWilsonActionC e τ c W) 0).comp T).analyticAt B
    have hP : AnalyticAt ℂ (fun B ↦ P (T B) (T B)) B :=
      (P.analyticAt_bilinear (T B, T B)).comp₂ (T.analyticAt B) (T.analyticAt B)
    have hQ0 : AnalyticAt ℂ (fun B ↦ Q B B) B :=
      (Q.analyticAt_bilinear (B, B)).comp₂ analyticAt_id analyticAt_id
    have hQ : AnalyticAt ℂ
        (fun B ↦ fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (Q B B)))) B :=
      (((fderiv ℂ (weightedWilsonActionC e τ c W) 0).comp (T.comp H)).analyticAt _).comp hQ0
    exact (((((analyticAt_const.add hJg).add (analyticAt_const.mul hPg)).add
      (((hW.sub analyticAt_const).sub hJg).sub (analyticAt_const.mul hΔg))).sub
        analyticAt_const).sub hJ).sub (analyticAt_const.mul (hP.sub hQ))
  exact ⟨hV, hV.fderiv⟩

/-- info:
'LatticeGauge.exists_hasFDerivAt_weightedWilsonActionC_comp_sub_eq_add_remainder' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_hasFDerivAt_weightedWilsonActionC_comp_sub_eq_add_remainder

/-- info:
'LatticeGauge.weightedWilsonActionC_comp_sub_sub_quadratic_eq_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.weightedWilsonActionC_comp_sub_sub_quadratic_eq_remainder

/-- info:
'LatticeGauge.analyticOnNhd_weightedWilsonActionC_comp_sub_sub_quadratic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticOnNhd_weightedWilsonActionC_comp_sub_sub_quadratic

/-- info:
'LatticeGauge.fderiv_weightedWilsonActionC_zero_apply_eq_current' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fderiv_weightedWilsonActionC_zero_apply_eq_current

/-- info:
'LatticeGauge.exists_hasFDerivAt_weightedWilsonActionC_bilinear_comp_sub_eq_add_remainder'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_hasFDerivAt_weightedWilsonActionC_bilinear_comp_sub_eq_add_remainder

/-- info:
'LatticeGauge.weightedWilsonActionC_bilinear_comp_sub_eq_add_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.weightedWilsonActionC_bilinear_comp_sub_eq_add_remainder

/-- info:
'LatticeGauge.analyticOnNhd_weightedWilsonActionC_bilinear_comp_sub_sub_quadratic' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticOnNhd_weightedWilsonActionC_bilinear_comp_sub_sub_quadratic

end LatticeGauge
