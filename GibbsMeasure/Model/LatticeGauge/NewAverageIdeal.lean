/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogIdeal
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplex

/-!
# The new averages in a closed ideal of the colour algebra

Let `𝔫` be a closed complex subspace of the colour algebra which is invariant under the
conjugations by the units and contains `[a, n]` for all `a` and all `n ∈ 𝔫`. A variation of the
fine field with values in `𝔫` changes the new averages of T. Bałaban, CMP 98 (1985), 17, (63),
(89)–(91), by elements of `𝔫`: the right-logarithmic derivative of every average, in such a
direction, has values in `𝔫`. The property passes through products, inverses, exponentials and
logarithms.

* `fderiv_pathHolonomy_units_mem`: the transports;
* `exists_fderiv_stepNewAverageUnits_mem`: the new average of one step;
* `exists_eventually_fderiv_towerNewCoordC_mem`: the continued source chart
  `Q_j(U, A) = i⁻¹ log (Ū^j(e^{iA} U) Ū^j(U)⁻¹)` of CMP 99 (1985), 389, (3.13), near `A = 0`.
-/

@[expose] public section

open Complex Filter Topology NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

section Path

variable {X P : Type*} [AddCommGroup X] (e : ι → X) [NormedAddCommGroup P] [NormedSpace ℂ P]
  {𝔫 : Submodule ℂ A}

/-- **The transports in an ideal**: if the right-logarithmic derivatives of the links of a family of
fields in the units have values in `𝔫`, so do those of its transports. -/
theorem fderiv_pathHolonomy_units_mem (hN : ∀ g : Aˣ, ∀ n ∈ 𝔫, (g : A) * n * (g⁻¹ : Aˣ) ∈ 𝔫)
    {G : P → LatticeLink X ι → Aˣ} {x v : P}
    (hG : ∀ l, DifferentiableAt ℂ (fun p ↦ (G p l : A)) x)
    (h : ∀ l, fderiv ℂ (fun p ↦ (G p l : A)) x v * ((G x l)⁻¹ : Aˣ) ∈ 𝔫) (y : X)
    (w : List (ι × Bool)) :
    DifferentiableAt ℂ (fun p ↦ ((pathHolonomy e (G p) y w : Aˣ) : A)) x ∧
      fderiv ℂ (fun p ↦ ((pathHolonomy e (G p) y w : Aˣ) : A)) x v *
        ((pathHolonomy e (G x) y w)⁻¹ : Aˣ) ∈ 𝔫 := by
  induction w generalizing y with
  | nil =>
    simp only [pathHolonomy_nil, Units.val_one]
    exact ⟨differentiableAt_const _, by simp⟩
  | cons s w ih =>
    simp only [pathHolonomy_cons]
    obtain ⟨μ, _ | _⟩ := s
    · have hs := Submodule.fderiv_units_inv_mem hN (hG ⟨y - e μ, μ⟩) (h ⟨y - e μ, μ⟩)
      simp only [stepTransport, Bool.false_eq_true, ↓reduceIte]
      exact Submodule.fderiv_units_mul_mem hN hs.1 (ih _).1 hs.2 (ih _).2
    · simp only [stepTransport, ↓reduceIte]
      exact Submodule.fderiv_units_mul_mem hN (hG _) (ih _).1 (h _) (ih _).2

end Path

section Step

variable [Fintype ι] [LinearOrder ι] [Nontrivial A]

variable (ι A) in
/-- **The new average of one step in an ideal**: there is `r > 0`, depending on `A` only, such that
for every closed ideal `𝔫`, if the right-logarithmic derivatives of the links of a family `G` at
`x` in the direction `v` have values in `𝔫`, the loops of `G x` at the coarse link `c` and the
contour variables of `G x` relative to `V₀` are within `r` of `1`, then the right-logarithmic
derivative of the new average at `c` has values in `𝔫`. -/
theorem exists_fderiv_stepNewAverageUnits_mem :
    ∃ r > 0, ∀ 𝔫 : Submodule ℂ A, IsClosed (𝔫 : Set A) → (∀ a : A, ∀ n ∈ 𝔫, ⁅a, n⁆ ∈ 𝔫) →
      (∀ g : Aˣ, ∀ n ∈ 𝔫, (g : A) * n * (g⁻¹ : Aˣ) ∈ 𝔫) →
    ∀ (P : Type*) [NormedAddCommGroup P] [NormedSpace ℂ P]
      (F : (ι → ℤ) → Finset (List (ι × Bool))) (L M : ℕ)
      (V₀ : LatticeLink (ι → ZMod (L * M)) ι → Aˣ)
      (G : P → LatticeLink (ι → ZMod (L * M)) ι → Aˣ) (x v : P),
      (∀ l, DifferentiableAt ℂ (fun p ↦ (G p l : A)) x) →
      (∀ l, fderiv ℂ (fun p ↦ (G p l : A)) x v * ((G x l)⁻¹ : Aˣ) ∈ 𝔫) →
    ∀ c : LatticeLink (ι → ZMod M) ι,
      (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (G x) (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < r) →
      (∀ z, ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ‖((pathHolonomy (Pi.single · 1) (G x) (torusBlockCenter L M z) Γ *
          (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : Aˣ) : A) - 1‖ < r) →
      DifferentiableAt ℂ (fun p ↦ (stepNewAverageUnits F L M V₀ (G p) c : A)) x ∧
        fderiv ℂ (fun p ↦ (stepNewAverageUnits F L M V₀ (G p) c : A)) x v *
          ((stepNewAverageUnits F L M V₀ (G x) c)⁻¹ : Aˣ) ∈ 𝔫 := by
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 (eventually_fderiv_localLog_mem (A := A))
  refine ⟨r, hr, fun 𝔫 hc hl hN P _ _ F L M V₀ G x v hG h c hloops hrel ↦ ?_⟩
  -- the logarithm of a family in the units near `1`
  have hlog : ∀ g : P → Aˣ, DifferentiableAt ℂ (fun p ↦ (g p : A)) x →
      fderiv ℂ (fun p ↦ (g p : A)) x v * ((g x)⁻¹ : Aˣ) ∈ 𝔫 → ‖(g x : A) - 1‖ < r →
      DifferentiableAt ℂ (fun p ↦ localLog ℂ A (g p)) x ∧
        fderiv ℂ (fun p ↦ localLog ℂ A (g p)) x v ∈ 𝔫 := fun g hg hgv hgr ↦ by
    have h1 := H (y := (g x : A)) (by rwa [dist_eq_norm])
    exact ⟨h1.1.differentiableAt.comp x hg,
      h1.2 𝔫 hc hl P (fun p ↦ (g p : A)) x hg rfl v (g x) rfl hgv⟩
  -- the relative logarithmic average
  have hR : ∀ z : ι → ZMod M,
      DifferentiableAt ℂ (fun p ↦ relativeLogAverageUnits (Pi.single · 1) F L V₀ (G p)
        (torusBlockCenter L M z)) x ∧
      fderiv ℂ (fun p ↦ relativeLogAverageUnits (Pi.single · 1) F L V₀ (G p)
        (torusBlockCenter L M z)) x v ∈ 𝔫 := fun z ↦ by
    have h1 : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        DifferentiableAt ℂ (fun p ↦ localLog ℂ A ((pathHolonomy (Pi.single · 1) (G p)
          (torusBlockCenter L M z) Γ * (pathHolonomy (Pi.single · 1) V₀
            (torusBlockCenter L M z) Γ)⁻¹ : Aˣ) : A)) x ∧
        fderiv ℂ (fun p ↦ localLog ℂ A ((pathHolonomy (Pi.single · 1) (G p)
          (torusBlockCenter L M z) Γ * (pathHolonomy (Pi.single · 1) V₀
            (torusBlockCenter L M z) Γ)⁻¹ : Aˣ) : A)) x v ∈ 𝔫 := fun n hn Γ hΓ ↦ by
      have h2 := fderiv_pathHolonomy_units_mem (Pi.single · 1) hN hG h (torusBlockCenter L M z) Γ
      have h3 := Submodule.fderiv_units_mul_mem (x := x) (v := v)
        (H := fun _ : P ↦ (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹) hN h2.1
        (differentiableAt_const _) h2.2 (by simp)
      exact hlog _ h3.1 h3.2 (hrel z n hn Γ hΓ)
    have h4 : HasFDerivAt (𝕜 := ℂ) (fun p ↦ relativeLogAverageUnits (Pi.single · 1) F L V₀ (G p)
        (torusBlockCenter L M z)) _ x :=
      HasFDerivAt.fun_sum fun n hn ↦ (HasFDerivAt.fun_sum fun Γ hΓ ↦
        ((h1 n hn Γ hΓ).1.hasFDerivAt.fun_const_smul _)).fun_const_smul _
    refine ⟨h4.differentiableAt, ?_⟩
    rw [h4.fderiv]
    simp only [_root_.sum_apply, _root_.smul_apply]
    exact 𝔫.sum_mem fun n hn ↦ 𝔫.smul_of_tower_mem _ (𝔫.sum_mem fun Γ hΓ ↦
      𝔫.smul_of_tower_mem _ (h1 n hn Γ hΓ).2)
  -- the exponentials
  have hexp : ∀ Y : P → A, DifferentiableAt ℂ Y x → fderiv ℂ Y x v ∈ 𝔫 →
      DifferentiableAt ℂ (fun p ↦ ((expUnit (Y p) : Aˣ) : A)) x ∧
        fderiv ℂ (fun p ↦ ((expUnit (Y p) : Aˣ) : A)) x v * ((expUnit (Y x))⁻¹ : Aˣ) ∈ 𝔫 :=
    fun Y hY hYv ↦ by
      simp only [coe_expUnit, coe_expUnit_inv]
      exact Submodule.fderiv_exp_mem hc hl hY hYv
  -- the root average
  have hM : DifferentiableAt ℂ (fun p ↦ (unitBlockAverage (Pi.single · 1) L (G p)
        (torusBlockCenter L M c.site) c.dir : A)) x ∧
      fderiv ℂ (fun p ↦ (unitBlockAverage (Pi.single · 1) L (G p)
        (torusBlockCenter L M c.site) c.dir : A)) x v *
        ((unitBlockAverage (Pi.single · 1) L (G x)
          (torusBlockCenter L M c.site) c.dir)⁻¹ : Aˣ) ∈ 𝔫 := by
    have h1 : ∀ t ∈ loopIndex L, DifferentiableAt ℂ (fun p ↦ localLog ℂ A
          ((pathHolonomy (Pi.single · 1) (G p) (torusBlockCenter L M c.site)
            (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A)) x ∧
        fderiv ℂ (fun p ↦ localLog ℂ A ((pathHolonomy (Pi.single · 1) (G p)
          (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A)) x v ∈ 𝔫 :=
      fun t ht ↦ by
        have h2 := fderiv_pathHolonomy_units_mem (Pi.single · 1) hN hG h
          (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2)
        exact hlog _ h2.1 h2.2 (hloops t ht)
    have h4 : HasFDerivAt (𝕜 := ℂ) (fun p ↦ ∑ t ∈ loopIndex L, (loopWeight L t : ℂ) •
        localLog ℂ A ((pathHolonomy (Pi.single · 1) (G p) (torusBlockCenter L M c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A)) _ x :=
      HasFDerivAt.fun_sum fun t ht ↦ (h1 t ht).1.hasFDerivAt.fun_const_smul _
    have h5 := hexp _ h4.differentiableAt (by
      rw [h4.fderiv]
      simp only [_root_.sum_apply, _root_.smul_apply]
      exact 𝔫.sum_mem fun t ht ↦ 𝔫.smul_mem _ (h1 t ht).2)
    have h6 := fderiv_pathHolonomy_units_mem (Pi.single · 1) hN hG h
      (torusBlockCenter L M c.site) (List.replicate L (c.dir, true))
    exact Submodule.fderiv_units_mul_mem hN h5.1 h6.1 h5.2 h6.2
  have hR₁ := hR c.site
  have h7 := hexp (fun p ↦ -relativeLogAverageUnits (Pi.single · 1) F L V₀ (G p)
    (torusBlockCenter L M c.site)) hR₁.1.fun_neg (by
      rw [fderiv_fun_neg, _root_.neg_apply]
      exact 𝔫.neg_mem hR₁.2)
  have hR₂ := hR (c.target (Pi.single · 1))
  have h8 := hexp _ hR₂.1 hR₂.2
  have h9 := Submodule.fderiv_units_mul_mem hN h7.1 hM.1 h7.2 hM.2
  exact Submodule.fderiv_units_mul_mem hN h9.1 h8.1 h9.2 h8.2

end Step

section Tower

variable [Fintype ι] [LinearOrder ι] [Nontrivial A] {L : ℕ} [NeZero L]

/-- **The continued source chart in an ideal, near the background**: there is `r > 0`, depending on
`A` only, such that on every tower, at every background `U` whose loops of every level are within
`r` of `1`, for every choice of contours, every level `i ≤ K` and every closed ideal `𝔫`: at every
complex field `Z` near `0`, the derivative of `Q_{K-i}(U, ·)` in a direction with values in `𝔫` has
values in `𝔫`. -/
theorem exists_eventually_fderiv_towerNewCoordC_mem : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) {i : ℕ}, i ≤ K →
      ∀ 𝔫 : Submodule ℂ A, IsClosed (𝔫 : Set A) → (∀ a : A, ∀ n ∈ 𝔫, ⁅a, n⁆ ∈ 𝔫) →
        (∀ g : Aˣ, ∀ n ∈ 𝔫, (g : A) * n * (g⁻¹ : Aˣ) ∈ 𝔫) →
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
        ∀ (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
          (v : LatticeLink (ι → ZMod (towerSize L N K)) ι → A), (∀ l, v l ∈ 𝔫) →
          fderiv ℂ (fun Z ↦ towerNewCoordC F U i Z c) Z v ∈ 𝔫 := by
  obtain ⟨ρ, hρ, hlog, harg⟩ := exists_ball_localLog_unitary A
  obtain ⟨r₁, hr₁, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  obtain ⟨r₂, hr₂, HS⟩ := exists_fderiv_stepNewAverageUnits_mem ι A
  obtain ⟨r₃, hr₃, HL⟩ := Metric.eventually_nhds_iff.1 (eventually_fderiv_localLog_mem (A := A))
  refine ⟨min (min ρ r₁) r₂, lt_min (lt_min hρ hr₁) hr₂,
    fun N K _ U hU F i hi 𝔫 hc hl hN ↦ ?_⟩
  have hU₁ : TowerLoopsNear A L N K (min ρ r₁) U := fun j hj c t ht ↦
    (hU j hj c t ht).trans_le (min_le_left _ _)
  have hTA := fun {j : ℕ} (hj : j ≤ K) ↦
    towerNewAverageUnits_expField F U hρ hlog harg (fun hf h₀ ↦ H hf h₀) hU₁ hj
  -- the averages of every level
  have key : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
      ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        DifferentiableAt ℂ (fun Z ↦ (towerNewAverageUnits F U
          (expField Z * (Unitary.toUnits ∘ U)) i c : A)) Z ∧
        ∀ v : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, (∀ l, v l ∈ 𝔫) →
          fderiv ℂ (fun Z ↦ (towerNewAverageUnits F U
            (expField Z * (Unitary.toUnits ∘ U)) i c : A)) Z v *
            ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) i c)⁻¹ : Aˣ) ∈ 𝔫 := by
    induction hi using Nat.decreasingInduction with
    | self =>
      refine Eventually.of_forall fun Z c ↦ ?_
      simp only [towerNewAverageUnits_self]
      have hY : HasFDerivAt (𝕜 := ℂ)
          (fun Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦ Complex.I • Z c)
          (Complex.I • ContinuousLinearMap.proj c) Z :=
        HasFDerivAt.fun_const_smul (ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ A) c).hasFDerivAt Complex.I
      have h1 : ∀ v : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, (∀ l, v l ∈ 𝔫) →
          DifferentiableAt ℂ (fun Z ↦ (((expField Z * (Unitary.toUnits ∘ U)) c : Aˣ) : A)) Z ∧
          fderiv ℂ (fun Z ↦ (((expField Z * (Unitary.toUnits ∘ U)) c : Aˣ) : A)) Z v *
            (((expField Z * (Unitary.toUnits ∘ U)) c)⁻¹ : Aˣ) ∈ 𝔫 := fun v hv ↦ by
        have h2 := Submodule.fderiv_exp_mem (x := Z) (v := v) hc hl hY.differentiableAt (by
          rw [hY.fderiv]
          exact 𝔫.smul_mem _ (hv c))
        refine Submodule.fderiv_units_mul_mem (G := fun Z ↦ expField Z c)
          (H := fun _ ↦ (Unitary.toUnits ∘ U) c) hN ?_ (differentiableAt_const _) ?_ (by simp)
        · simp only [coe_expField]
          exact h2.1
        · simp only [coe_expField, coe_expField_inv]
          exact h2.2
      exact ⟨(h1 0 fun _ ↦ 𝔫.zero_mem).1, fun v hv ↦ (h1 v hv).2⟩
    | of_succ i hiK ih =>
      obtain ⟨ha, h0, -⟩ := hTA hiK
      have hcont := fun (y : ι → ZMod (towerSize L N (i + 1))) (w : List (ι × Bool)) ↦
        (analyticAt_coe_pathHolonomy_units (Pi.single · 1) ha y w).continuousAt
      have hval : ∀ (y : ι → ZMod (towerSize L N (i + 1))) (w : List (ι × Bool)),
          ((pathHolonomy (Pi.single · 1) (towerNewAverageUnits F U
            (expField 0 * (Unitary.toUnits ∘ U)) (i + 1)) y w : Aˣ) : A) =
          ((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1)) y w : unitary A) : A) :=
        fun y w ↦ by rw [h0, coe_pathHolonomy_toUnits]
      have hlp : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
          ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι, ∀ t ∈ loopIndex L,
            ‖((pathHolonomy (Pi.single · 1) (towerNewAverageUnits F U
              (expField Z * (Unitary.toUnits ∘ U)) (i + 1))
              (torusBlockCenter L (towerSize L N i) c.site)
                (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < r₂ := by
        refine eventually_all.2 fun c ↦ (eventually_all_finset _).2 fun t ht ↦ ?_
        have h1 := ((hcont (torusBlockCenter L (towerSize L N i) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2)).sub (continuousAt_const (y := (1 : A)))).norm
        refine h1.eventually (gt_mem_nhds ?_)
        exact (congrArg (fun a : A ↦ ‖a - 1‖) (hval _ _)).trans_lt
          ((hU i hiK c t ht).trans_le (min_le_right _ _))
      have hrl : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
          ∀ z : ι → ZMod (towerSize L N i), ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
          ‖((pathHolonomy (Pi.single · 1) (towerNewAverageUnits F U
              (expField Z * (Unitary.toUnits ∘ U)) (i + 1))
              (torusBlockCenter L (towerSize L N i) z) Γ * (pathHolonomy (Pi.single · 1)
              (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
                (torusBlockCenter L (towerSize L N i) z) Γ)⁻¹ : Aˣ) : A) - 1‖ < r₂ := by
        refine eventually_all.2 fun z ↦ (eventually_all_finset _).2 fun n _ ↦
          (eventually_all_finset _).2 fun Γ _ ↦ ?_
        have h1 := (((hcont (torusBlockCenter L (towerSize L N i) z) Γ).mul
          (continuousAt_const (y := (((pathHolonomy (Pi.single · 1)
            (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
              (torusBlockCenter L (towerSize L N i) z) Γ)⁻¹ : Aˣ) : A)))).sub
                (continuousAt_const (y := (1 : A)))).norm
        refine h1.eventually (gt_mem_nhds ?_)
        simp only [Pi.sub_apply, Pi.mul_apply, h0, Units.mul_inv, sub_self, norm_zero]
        exact hr₂
      filter_upwards [ih, hlp, hrl] with Z hZ hlZ hrZ c
      simp only [towerNewAverageUnits_of_lt F U _ hiK]
      have h1 := fun (v : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (hv : ∀ l, v l ∈ 𝔫) ↦
        HS 𝔫 hc hl hN _ F L (towerSize L N i) (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
          (fun Z ↦ towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1)) Z v
          (fun l ↦ (hZ l).1) (fun l ↦ (hZ l).2 v hv) c (hlZ c) hrZ
      exact ⟨(h1 0 fun _ ↦ 𝔫.zero_mem).1, fun v hv ↦ (h1 v hv).2⟩
  -- the logarithm of the relative average
  obtain ⟨ha, h0, -⟩ := hTA hi
  have hnear : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
      ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        dist (((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) i c *
          (Unitary.toUnits (levelFieldN A L N K U i c))⁻¹ : Aˣ) : A)) 1 < r₃ := by
    refine eventually_all.2 fun c ↦ ?_
    have h1 := (((ha c).continuousAt.mul (continuousAt_const
      (y := (((Unitary.toUnits (levelFieldN A L N K U i c))⁻¹ : Aˣ) : A)))).dist
        (continuousAt_const (y := (1 : A))))
    refine h1.eventually (gt_mem_nhds ?_)
    simp only [Pi.mul_apply, h0, Function.comp_apply, Units.mul_inv, dist_self]
    exact hr₃
  filter_upwards [key, hnear] with Z hZ hZ1 c v hv
  have h1 := Submodule.fderiv_units_mul_mem (x := Z) (v := v)
    (H := fun _ ↦ (Unitary.toUnits (levelFieldN A L N K U i c))⁻¹) hN (hZ c).1
    (differentiableAt_const _) ((hZ c).2 v hv) (by simp)
  have h2 := HL (hZ1 c)
  have h3 := h2.2 𝔫 hc hl _ _ Z h1.1 rfl v _ rfl h1.2
  have h4 : DifferentiableAt ℂ (fun Z ↦ localLog ℂ A
      ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) i c *
        (Unitary.toUnits (levelFieldN A L N K U i c))⁻¹ : Aˣ) : A)) Z :=
    h2.1.differentiableAt.comp Z h1.1
  have h5 : (fun Z ↦ towerNewCoordC F U i Z c) = fun Z ↦ -(Complex.I • localLog ℂ A
      ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) i c *
        (Unitary.toUnits (levelFieldN A L N K U i c))⁻¹ : Aˣ) : A)) := by
    funext Z
    rw [towerNewCoordC, Units.val_mul, ← map_inv, Unitary.val_toUnits_apply]
  rw [h5, fderiv_fun_neg, _root_.neg_apply, fderiv_fun_const_smul h4, _root_.smul_apply]
  exact 𝔫.neg_mem (𝔫.smul_mem _ h3)

end Tower

end LatticeGauge
