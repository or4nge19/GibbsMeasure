/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeConeDeriv
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeColumn

/-!
# The composite T2-5′ in column form on the backward cone of a link

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, (149), (153)–(156) (extract D l.329–375): the column bounds of
`IsStepChartAt.sum_norm_fderiv_towerNewCoordC_le` READ ON THE BACKWARD CONE of a link `c₀` of level
`j`: the sums run over the links of the cone of level `m` on the left and over the links of the
cone of the finest level on the right, the plaquette premise is on the cone, and the field is
bounded only on the cone of the finest level. Per level, the derivative read on the cone is the
chain rule through the cut to the cone (`differentiableAt_towerNewCoordC_apply_of_cone`), and the
one-step column comparison is summed over the cone only (the kernel bound is used only at the
links of the cone).

* `sum_filter_norm_le_of_lineSumKernelBound`, `sum_filter_norm_comp_sub_comp_apply_le` — the
  column sums of (139) and of T2-5 for one level over a set of coarse links, from bounds at the
  links of that set only.
* `fderiv_towerNewCoordC_self_apply` — the derivative of the finest level at one link.
* `IsStepChartAt.sum_norm_fderiv_towerNewCoordC_apply_le_of_cone` — **the composite T2-5′ in
  column form on the cone**; `exists_sum_norm_fderiv_towerNewCoordC_apply_le_of_cone`
  — its instance at the step of (0.4).
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Level

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- **The kernel bound gives the column sums over a set of coarse links** (CMP 98 (139)–(140),
(125), the local form of `sum_norm_le_of_lineSumKernelBound`): a coarse field `v` with
`‖v c‖ ≤ (Q ‖w‖)(c) + ε (Q″ ‖w‖)(c)` at the links `c` of a set `P` has
`∑_{c ∈ P} ‖v c‖ ≤ L^{-d} (L + 2 d ε) ∑_l ‖w l‖`. -/
theorem sum_filter_norm_le_of_lineSumKernelBound {E : Type*} [SeminormedAddCommGroup E] {ε : ℝ}
    (hε : 0 ≤ ε) (P : LatticeLink (ι → ZMod M) ι → Prop) [DecidablePred P]
    {w : LatticeLink (ι → ZMod (L * M)) ι → E} {v : LatticeLink (ι → ZMod M) ι → E}
    (hv : ∀ c, P c → ‖v c‖ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
      ε * (((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖)) :
    ∑ c ∈ univ.filter P, ‖v c‖ ≤
      ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L + 2 * Fintype.card ι * ε) * ∑ l, ‖w l‖ := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hinv : 0 ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ := inv_nonneg.2 (pow_pos hL _).le
  have h := sum_norm_le_of_lineSumKernelBound hε (w := w) (v := fun c ↦ if P c then v c else 0)
    fun c ↦ by
      by_cases hc : P c
      · simp only [hc, ↓reduceIte]
        exact hv c hc
      · simp only [hc, ↓reduceIte, norm_zero]
        positivity
  refine le_trans (le_of_eq ?_) h
  rw [sum_filter]
  exact sum_congr rfl fun c _ ↦ by by_cases hc : P c <;> simp [hc]

/-- **T2-5 for one level over a set of coarse links** (CMP 98 (153)–(154), column sums; the local
form of `sum_norm_comp_sub_comp_apply_le`): the bounds (148) and (139) only at the links of a set
`P` give the column bound of the composite over `P`. -/
theorem sum_filter_norm_comp_sub_comp_apply_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (P : LatticeLink (ι → ZMod M) ι → Prop) [DecidablePred P]
    {Pz P0 : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ] (LatticeLink (ι → ZMod M) ι → A)}
    {Dz D0 : V →L[ℂ] (LatticeLink (ι → ZMod (L * M)) ι → A)} {κ ε : ℝ} (hκ : 0 ≤ κ)
    (hε : 0 ≤ ε)
    (h148 : ∀ w c, P c →
      ‖(Pz - P0) w c‖ ≤ κ * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖)
    (hP : ∀ w c, P c → ‖P0 w c‖ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
      ε * (((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖))
    (δ : V) :
    ∑ c ∈ univ.filter P, ‖((Pz.comp Dz - P0.comp D0) δ) c‖ ≤
      2 * Fintype.card ι * κ * (∑ l, ‖D0 δ l‖ + ∑ l, ‖(Dz - D0) δ l‖) +
        ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L + 2 * Fintype.card ι * ε) *
          ∑ l, ‖(Dz - D0) δ l‖ := by
  have e : (Pz.comp Dz - P0.comp D0) δ = (Pz - P0) (Dz δ) + P0 ((Dz - D0) δ) := by
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  have h1 : ∑ c ∈ univ.filter P, ‖(Pz - P0) (Dz δ) c‖ ≤
      κ * (2 * Fintype.card ι * ∑ l, ‖Dz δ l‖) := by
    calc ∑ c ∈ univ.filter P, ‖(Pz - P0) (Dz δ) c‖
        ≤ ∑ c ∈ univ.filter P, κ * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖Dz δ l‖ :=
          sum_le_sum fun c hc ↦ h148 (Dz δ) c (mem_filter.1 hc).2
      _ ≤ ∑ c, κ * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖Dz δ l‖ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ ↦
            mul_nonneg hκ (sum_nonneg fun l _ ↦ norm_nonneg _)
      _ = κ * ∑ c, ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖Dz δ l‖ := by
          rw [Finset.mul_sum]
      _ ≤ κ * (2 * Fintype.card ι * ∑ l, ‖Dz δ l‖) :=
          mul_le_mul_of_nonneg_left (sum_sum_norm_doubleBlockLinks_le (Dz δ)) hκ
  have h2 := sum_filter_norm_le_of_lineSumKernelBound hε P (v := P0 ((Dz - D0) δ))
    fun c hc ↦ hP ((Dz - D0) δ) c hc
  have h3 : ∑ l, ‖Dz δ l‖ ≤ ∑ l, ‖D0 δ l‖ + ∑ l, ‖(Dz - D0) δ l‖ := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun l _ ↦ ?_
    calc ‖Dz δ l‖ = ‖D0 δ l + (Dz - D0) δ l‖ := by simp
      _ ≤ ‖D0 δ l‖ + ‖(Dz - D0) δ l‖ := norm_add_le _ _
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 *
    Fintype.card ι) hκ)
  calc ∑ c ∈ univ.filter P, ‖((Pz.comp Dz - P0.comp D0) δ) c‖
      ≤ ∑ c ∈ univ.filter P, (‖(Pz - P0) (Dz δ) c‖ + ‖P0 ((Dz - D0) δ) c‖) :=
        sum_le_sum fun c _ ↦ by rw [e, Pi.add_apply]; exact norm_add_le _ _
    _ = ∑ c ∈ univ.filter P, ‖(Pz - P0) (Dz δ) c‖ +
        ∑ c ∈ univ.filter P, ‖P0 ((Dz - D0) δ) c‖ := sum_add_distrib
    _ ≤ _ := by nlinarith [h1, h2, h4]

end Level

/-- **The derivative of the finest level at one link is the evaluation** (under the hypotheses of
`towerNewCoordC_self_apply_of_norm_lt` at `W₀`, `‖W₀ c‖ < ρ₁`). -/
theorem fderiv_towerNewCoordC_self_apply {L N K : ℕ} [NeZero L] [NeZero N]
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ρ₁ : ℝ}
    (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x)
    {W₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A}
    (c : LatticeLink (ι → ZMod (towerSize L N K)) ι) (hW₀ : ‖W₀ c‖ < ρ₁) :
    fderiv ℂ (fun W ↦ towerNewCoordC F U K W c) W₀ =
      ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ A) c := by
  have hopen : IsOpen {W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A | ‖W c‖ < ρ₁} :=
    isOpen_lt (continuous_norm.comp (continuous_apply c)) continuous_const
  have hev : (fun W ↦ towerNewCoordC F U K W c) =ᶠ[𝓝 W₀] fun W ↦ W c :=
    eventuallyEq_of_mem (hopen.mem_nhds (by exact hW₀)) fun W hW ↦
      towerNewCoordC_self_apply_of_norm_lt F U hρ₁ W c hW
  rw [hev.fderiv_eq]
  exact (hasFDerivAt_apply (𝕜 := ℂ) c W₀).fderiv

namespace IsStepChartAt

variable {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B r₀ C₁' : ℝ}

/-- **The composite T2-5′ in column form on the backward cone of a link** (CMP 98 (149),
(153)–(156), extract D l.329–375, Proposition 5, at the level backgrounds; AT LINK-SMALL
BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all
`V₀` with the plaquette bound (109); the regular-background form is owed). WEAKER THAN THE PRINT:
as `sum_norm_fderiv_towerNewCoordC_le` (the column form, not the pointwise domination by
`Q″_{j+1} |δA|` of (154) nor the entry bound (157); `C₃ = 16 d (8 B / r²) L^d / L²` against the
print's `6 C₁″`; the `α₁`-part of the condition (155) is the premise `C₃ Λ_{j+1} e ≤ 1` (with `h1`,
`h2`); its `α₀`-part is not a premise: the level factors stay in `Λ_m` and `μ_m`. NOT STATED: the
entry forms (156), (157); at a direction carried by one link they follow from the two column
bounds with the constants `P_0` and `C₃ P_0²` (by hand, not compiled); the kernel domination (149)
needs in addition the support of the composite) and as
`norm_towerNewCoordC_apply_le_of_cone` (the link-smallness of the level backgrounds and `h0` on the
whole level torus). THE CONE of the link `c₀` of level `j`: at level `m` the links whose two end
points have their sites of level `j` in `{c₀₋, c₀₊}`; the plaquette premise is on the plaquettes
of the cone, the field is bounded (`‖Z_l‖ < e`) only on the cone of the finest level. Under these
premises, `0 < e ≤ ρ₁`, `8 (8 B / r²) Λ_j e ≤ L²`, `2 Λ_{j+1} e ≤ r / 4` and `C₃ Λ_{j+1} e ≤ 1`,
for every fine direction `δ` and every level `m ∈ [j, K]`, with `a_m(W) δ (c)` the derivative at
`W` of `W ↦ z_m(W)(c)` (`differentiableAt_towerNewCoordC_apply_of_cone`) and
`μ_m = ∏_{m ≤ l < K} L^{-d} λ_l`: `∑_{c ∈ cone_m} ‖a_m(0) δ (c)‖ ≤ μ_m ∑_{l ∈ cone_K} ‖δ l‖` and
`∑_{c ∈ cone_m} ‖(a_m(Z) − a_m(0)) δ (c)‖ ≤ C₃ (Λ_m e) (μ_m ∑_{l ∈ cone_K} ‖δ l‖)`. -/
theorem sum_norm_fderiv_towerNewCoordC_apply_le_of_cone
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (h0 : ∀ m, j ≤ m → m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m)
    (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ)
    (hY : ∀ m, j < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
      fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ r₀ ∧ 0 ≤ α m)
    (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hp : ∀ m, j < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
        towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {e : ℝ} (he0 : 0 < e)
    (he : e ≤ ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4) {C₃ : ℝ}
    (hC₃ : C₃ = 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2)
    (h3 : C₃ * ((∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) ≤ 1)
    {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A}
    (hZ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      ‖Z l‖ < e)
    (δ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) :
    ∑ c ∈ univ.filter (fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
        (towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)),
        ‖fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) 0 δ‖ ≤
      (∏ l ∈ Ico m K, (((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))))) *
        ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          (towerIndex L N K j l.site = c₀.site ∨
            towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
            towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1)),
          ‖δ l‖ ∧
    ∑ c ∈ univ.filter (fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
        (towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)),
        ‖(fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) Z -
          fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) 0) δ‖ ≤
      C₃ * ((∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) *
        ((∏ l ∈ Ico m K, (((L : ℝ) ^ Fintype.card ι)⁻¹ *
          ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))))) *
          ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
            (towerIndex L N K j l.site = c₀.site ∨
              towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1)),
            ‖δ l‖) := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ → ℝ,
      lam = fun l ↦ (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)) := ⟨_, rfl⟩
  have hr := hS.flat.pos
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.flat.norm_le N hN)
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (by linarith) (by positivity)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hLd : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos hL0 _
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hρ₁0 : 0 < ρ₁ := he0.trans_le he
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd0) hK₂) hLd.le)
      (by positivity)
  have hlamL : ∀ l, j ≤ l → l < K → (L : ℝ) ≤ lam l := fun l hjl hlK ↦ by
    simp only [hlam]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (mul_nonneg hC (hY (l + 1) (by omega) (by omega)).2.2.2))
  have hlam1 : ∀ l, j ≤ l → l < K → 1 ≤ lam l := fun l hjl hlK ↦ by
    linarith [hlamL l hjl hlK]
  have h2' : 2 * (∏ l ∈ Ico (j + 1) K, lam l) * e ≤ r / 4 := by
    simp only [hlam]
    exact h2
  have h3' : C₃ * ((∏ l ∈ Ico (j + 1) K, lam l) * e) ≤ 1 := by
    simp only [hlam]
    exact h3
  have hZ0 : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      ‖(0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) l‖ < e := fun l _ _ ↦ by
    rw [Pi.zero_apply, norm_zero]
    exact he0
  have hz0 : ∀ i, j ≤ i → i ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ((towerIndex L N i j l.site = c₀.site ∨
        towerIndex L N i j l.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N i j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N i j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      towerNewCoordC F U i 0 l = 0 := fun i hji hiK l hl ↦ by
    have h := (hS.norm_towerNewCoordC_apply_le_of_cone hC hL hN U h0 Y α hY c₀ hp hρ₁ 0 le_rfl
      (fun l _ _ ↦ ⟨by rw [Pi.zero_apply, norm_zero], by rw [Pi.zero_apply, norm_zero]; exact hρ₁0⟩)
      (by rw [mul_zero]; positivity) (by rw [mul_zero]; linarith) hji hiK l hl).2.2.2
    rw [mul_zero] at h
    exact norm_le_zero_iff.1 h
  have hW : 0 ≤ ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1)),
      ‖δ l‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  obtain ⟨Wt, hWt⟩ : ∃ Wt : ℝ, Wt = ∑ l ∈ univ.filter
      (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ ((towerIndex L N K j l.site = c₀.site ∨
                towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) ∧
              (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
                towerIndex L N K j (l.site + Pi.single l.dir 1) =
                  c₀.site + Pi.single c₀.dir 1))),
      ‖δ l‖ := ⟨_, rfl⟩
  have hWt0 : 0 ≤ Wt := by rw [hWt]; exact hW
  rw [← hWt]
  have key : ∀ m, j ≤ m → m ≤ K →
      ∑ c ∈ univ.filter (fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
          ((towerIndex L N m j c.site = c₀.site ∨
                towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
              (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
                towerIndex L N m j (c.site + Pi.single c.dir 1) =
                  c₀.site + Pi.single c₀.dir 1))),
          ‖fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) 0 δ‖ ≤
        (∏ l ∈ Ico m K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l) * Wt ∧
      ∑ c ∈ univ.filter (fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
          ((towerIndex L N m j c.site = c₀.site ∨
                towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
              (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
                towerIndex L N m j (c.site + Pi.single c.dir 1) =
                  c₀.site + Pi.single c₀.dir 1))),
          ‖(fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) Z -
            fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) 0) δ‖ ≤
        C₃ * ((∏ l ∈ Ico m K, lam l) * e) *
          ((∏ l ∈ Ico m K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l) * Wt) := by
    intro m hjm hmK
    revert hjm
    induction hmK using Nat.decreasingInduction with
    | self =>
      intro _
      have hc : ∀ c : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          ((towerIndex L N K j c.site = c₀.site ∨
              towerIndex L N K j c.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N K j (c.site + Pi.single c.dir 1) = c₀.site ∨
              towerIndex L N K j (c.site + Pi.single c.dir 1) =
                c₀.site + Pi.single c₀.dir 1)) →
          fderiv ℂ (fun W ↦ towerNewCoordC F U K W c) 0 =
              ContinuousLinearMap.proj (R := ℂ)
                (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ A) c ∧
            fderiv ℂ (fun W ↦ towerNewCoordC F U K W c) Z =
              ContinuousLinearMap.proj (R := ℂ)
                (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ A) c :=
        fun c hc ↦ ⟨fderiv_towerNewCoordC_self_apply F U hρ₁ c
          (by rw [Pi.zero_apply, norm_zero]; exact hρ₁0),
          fderiv_towerNewCoordC_self_apply F U hρ₁ c ((hZ c hc.1 hc.2).trans_le he)⟩
      simp only [Ico_self, prod_empty, one_mul]
      refine ⟨le_of_eq ?_, ?_⟩
      · rw [hWt]
        exact sum_congr rfl fun c hc' ↦ by rw [(hc c (mem_filter.1 hc').2).1]; rfl
      · rw [sum_eq_zero fun c hc' ↦ by
          rw [(hc c (mem_filter.1 hc').2).1, (hc c (mem_filter.1 hc').2).2, sub_self]
          simp]
        exact mul_nonneg (mul_nonneg hC₃0 he0.le) hWt0
    | of_succ m hmK ih =>
      intro hjm
      obtain ⟨ihl, ihg⟩ := ih (by omega)
      obtain ⟨-, hYh, hYr, hα⟩ := hY (m + 1) (by omega) hmK
      have hM : M₀ ≤ towerSize L N m := hN.trans (by
        rw [towerSize_eq]
        exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
      have hΛ0 : 0 ≤ ∏ l ∈ Ico (m + 1) K, lam l := prod_nonneg fun l hl ↦ by
        obtain ⟨hl1, hl2⟩ := mem_Ico.1 hl
        linarith [hlam1 l (by omega) hl2]
      have hμ0 : 0 ≤ ∏ l ∈ Ico (m + 1) K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l :=
        prod_nonneg fun l hl ↦ by
          obtain ⟨hl1, hl2⟩ := mem_Ico.1 hl
          exact mul_nonneg (inv_nonneg.2 hLd.le) (by linarith [hlam1 l (by omega) hl2])
      have hs0 : 0 ≤ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e :=
        mul_nonneg (mul_nonneg (by norm_num) hΛ0) he0.le
      have h5 := prod_Ico_le_prod_Ico_of_one_le hlam1 (a := j + 1) (b := m + 1) (by omega)
        (by omega)
      have hs : 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e ≤ r / 4 := by
        have h6 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 2)) he0.le
        linarith
      have hiv : C₃ * ((∏ l ∈ Ico (m + 1) K, lam l) * e) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 he0.le) hC₃0).trans h3'
      obtain ⟨zh, hzh⟩ : ∃ zh : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι → A,
          zh = fun l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι ↦ if
              ((towerIndex L N (m + 1) j l.site = c₀.site ∨
                  towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
                (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
                  towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                    c₀.site + Pi.single c₀.dir 1))
            then towerNewCoordC F U (m + 1) Z l else 0 := ⟨_, rfl⟩
      obtain ⟨Dz, hDz⟩ : ∃ Dz : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
          (LatticeLink (ι → ZMod (L * towerSize L N m)) ι → A),
          Dz = ContinuousLinearMap.pi fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
            if ((towerIndex L N (m + 1) j l.site = c₀.site ∨
                  towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
                (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
                  towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                    c₀.site + Pi.single c₀.dir 1))
            then fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) Z else 0 := ⟨_, rfl⟩
      obtain ⟨D0, hD0⟩ : ∃ D0 : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
          (LatticeLink (ι → ZMod (L * towerSize L N m)) ι → A),
          D0 = ContinuousLinearMap.pi fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
            if ((towerIndex L N (m + 1) j l.site = c₀.site ∨
                  towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
                (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
                  towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                    c₀.site + Pi.single c₀.dir 1))
            then fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0 else 0 := ⟨_, rfl⟩
      have hz0h : (fun l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι ↦ if
          ((towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1))
          then towerNewCoordC F U (m + 1) 0 l else 0) = 0 := by
        funext l
        simp only [Pi.zero_apply]
        by_cases hl : ((towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hl)]
          exact hz0 (m + 1) (by omega) hmK l hl
        · exact ite_eq_right_of_eq_false _ _ (eq_false hl)
      have hzh1 : ‖zh‖ ≤ 2 * (∏ l ∈ Ico (m + 1) K, lam l) * e := by
        refine (pi_norm_le_iff_of_nonneg hs0).2 fun l ↦ ?_
        simp only [hzh]
        by_cases hl : ((towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hl)]
          simp only [hlam]
          exact (hS.norm_towerNewCoordC_apply_le_of_cone hC hL hN U h0 Y α hY c₀ hp hρ₁ Z he0.le
            (fun l h1 h2 ↦ ⟨(hZ l h1 h2).le, (hZ l h1 h2).trans_le he⟩) h1 h2 (m := m + 1)
            (by omega) hmK l hl).2.2.2
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hl), norm_zero]
          exact hs0
      have hfZ : ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
          ((towerIndex L N m j c.site = c₀.site ∨
              towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
              towerIndex L N m j (c.site + Pi.single c.dir 1) =
                c₀.site + Pi.single c₀.dir 1)) →
          fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) Z δ =
            fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1)))
              zh (Dz δ) c := fun c hc ↦ by
        rw [(hS.differentiableAt_towerNewCoordC_apply_of_cone hC hL hN U h0 Y α hY c₀ hp hρ₁
          he0 he h1 h2 hZ hjm hmK.le c hc).2 hmK, hzh, hDz]
        rfl
      have hf0 : ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
          ((towerIndex L N m j c.site = c₀.site ∨
              towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
              towerIndex L N m j (c.site + Pi.single c.dir 1) =
                c₀.site + Pi.single c₀.dir 1)) →
          fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) 0 δ =
            fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1)))
              0 (D0 δ) c := fun c hc ↦ by
        rw [(hS.differentiableAt_towerNewCoordC_apply_of_cone hC hL hN U h0 Y α hY c₀ hp hρ₁
          he0 he h1 h2 hZ0 hjm hmK.le c hc).2 hmK, hz0h, hD0]
        rfl
      have hsD0 : ∑ l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι, ‖D0 δ l‖ =
          ∑ l ∈ univ.filter
          (fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
          ((towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1))),
          ‖fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0 δ‖ := by
        rw [sum_filter]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [hD0, ContinuousLinearMap.pi_apply]
        by_cases hl : ((towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hl), ite_eq_left_of_eq_true _ _ (eq_true hl)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hl),
            ite_eq_right_of_eq_false _ _ (eq_false hl)]
          simp
      have hsDd : ∑ l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι, ‖(Dz - D0) δ l‖ =
          ∑ l ∈ univ.filter
          (fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
          ((towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1))),
          ‖(fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) Z -
            fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0) δ‖ := by
        rw [sum_filter]
        refine sum_congr rfl fun l _ ↦ ?_
        have e1 : (Dz - D0) δ l = Dz δ l - D0 δ l := rfl
        rw [e1, hDz, hD0, ContinuousLinearMap.pi_apply, ContinuousLinearMap.pi_apply]
        by_cases hl : ((towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1))
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hl), ite_eq_left_of_eq_true _ _ (eq_true hl),
            ite_eq_left_of_eq_true _ _ (eq_true hl), _root_.sub_apply]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hl),
            ite_eq_right_of_eq_false _ _ (eq_false hl),
            ite_eq_right_of_eq_false _ _ (eq_false hl)]
          simp
      have hcol := sum_filter_norm_comp_sub_comp_apply_le
        (fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
            ((towerIndex L N m j c.site = c₀.site ∨
            towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
            towerIndex L N m j (c.site + Pi.single c.dir 1) =
              c₀.site + Pi.single c₀.dir 1)))
        (Pz := fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1))) zh)
        (P0 := fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1))) 0)
        (Dz := Dz) (D0 := D0)
        (mul_nonneg hK₂ hs0) (mul_nonneg hC hα)
        (fun w c _ ↦ hS.norm_fderiv_stepChartAt_sub_apply_le hM hYh hYr hs0 hs hzh1 w c)
        (fun w c hc ↦ hS.norm_fderiv_le (towerSize L N m) hM (Y (m + 1)) hYh hYr c (α (m + 1)) hα
          (fun p hpc ↦ hp (m + 1) (by omega) hmK p fun x hx ↦
            towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc (hpc x hx)) w) δ
      have hlin := sum_filter_norm_le_of_lineSumKernelBound (mul_nonneg hC hα)
        (fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
            ((towerIndex L N m j c.site = c₀.site ∨
            towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
            towerIndex L N m j (c.site + Pi.single c.dir 1) =
              c₀.site + Pi.single c₀.dir 1)))
        (w := D0 δ)
        (v := fderiv ℂ (stepChartAt (stepNewAverageUnits F L) (towerSize L N m) (Y (m + 1)))
          0 (D0 δ))
        (fun c hc ↦ hS.norm_fderiv_le (towerSize L N m) hM (Y (m + 1)) hYh hYr c (α (m + 1)) hα
          (fun p hpc ↦ hp (m + 1) (by omega) hmK p fun x hx ↦
            towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc (hpc x hx)) (D0 δ))
      have hlm : (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (m + 1)) = lam m := by
        simp only [hlam]
      rw [hlm, hsD0] at hlin
      rw [hlm, hsD0, hsDd] at hcol
      have hlin' : ∑ c ∈ univ.filter (fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
            ((towerIndex L N m j c.site = c₀.site ∨
              towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
              towerIndex L N m j (c.site + Pi.single c.dir 1) =
                c₀.site + Pi.single c₀.dir 1))),
            ‖fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) 0 δ‖ ≤
          ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam m * ∑ l ∈ univ.filter
            (fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
            ((towerIndex L N (m + 1) j l.site = c₀.site ∨
                towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
              (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
                towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                  c₀.site + Pi.single c₀.dir 1))),
            ‖fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0 δ‖ :=
        (le_of_eq (sum_congr rfl fun c hc ↦ by rw [hf0 c (mem_filter.1 hc).2])).trans hlin
      have hcol' : ∑ c ∈ univ.filter (fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
            ((towerIndex L N m j c.site = c₀.site ∨
              towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
              towerIndex L N m j (c.site + Pi.single c.dir 1) =
                c₀.site + Pi.single c₀.dir 1))),
            ‖(fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) Z -
              fderiv ℂ (fun W ↦ towerNewCoordC F U m W c) 0) δ‖ ≤
          2 * Fintype.card ι * (8 * B / r ^ 2 * (2 * (∏ l ∈ Ico (m + 1) K, lam l) * e)) *
            (∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
              ((towerIndex L N (m + 1) j l.site = c₀.site ∨
                  towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
                (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
                  towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                    c₀.site + Pi.single c₀.dir 1))),
              ‖fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0 δ‖ +
            ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
              ((towerIndex L N (m + 1) j l.site = c₀.site ∨
                  towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
                (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
                  towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                    c₀.site + Pi.single c₀.dir 1))),
              ‖(fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) Z -
                fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0) δ‖) +
          ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam m *
            ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
              ((towerIndex L N (m + 1) j l.site = c₀.site ∨
                  towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
                (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
                  towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                    c₀.site + Pi.single c₀.dir 1))),
              ‖(fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) Z -
                fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0) δ‖ :=
        (le_of_eq (sum_congr rfl fun c hc ↦ by
          simp only [_root_.sub_apply, Pi.sub_apply, ContinuousLinearMap.comp_apply]
          rw [hfZ c (mem_filter.1 hc).2, hf0 c (mem_filter.1 hc).2])).trans hcol
      have ihl' : ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
            ((towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1))),
            ‖fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0 δ‖ ≤
          (∏ l ∈ Ico (m + 1) K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l) * Wt := ihl
      have ihg' : ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (L * towerSize L N m)) ι ↦
            ((towerIndex L N (m + 1) j l.site = c₀.site ∨
              towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
              towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
                c₀.site + Pi.single c₀.dir 1))),
            ‖(fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) Z -
              fderiv ℂ (fun W ↦ towerNewCoordC F U (m + 1) W l) 0) δ‖ ≤
          C₃ * ((∏ l ∈ Ico (m + 1) K, lam l) * e) *
            ((∏ l ∈ Ico (m + 1) K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l) * Wt) := ihg
      have hΛs : ∏ l ∈ Ico m K, lam l = lam m * ∏ l ∈ Ico (m + 1) K, lam l :=
        prod_eq_prod_Ico_succ_bot hmK lam
      have hμs : ∏ l ∈ Ico m K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l =
          ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam m *
            ∏ l ∈ Ico (m + 1) K, ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l :=
        prod_eq_prod_Ico_succ_bot hmK (fun l ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹ * lam l)
      rw [hΛs, hμs]
      exact column_le_of_step hL2 (hlamL m hjm hmK) hLd hd0 hK₂ he0.le hΛ0 hμ0 hWt0 hC₃ hiv ihl'
        ihg' hlin' hcol'
  have hk := key m hjm hmK
  subst hlam
  exact hk

end IsStepChartAt

variable (A) in
/-- **The composite T2-5′ in column form on the backward cone of a link, for the step of (0.4)**
(CMP 98 (149), (153)–(156), extract D l.329–375, on the print's contours `contourFamily`, CMP 109
(0.4); AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed).
WEAKER THAN THE PRINT: as `IsStepChartAt.sum_norm_fderiv_towerNewCoordC_apply_le_of_cone` and
`exists_norm_towerNewCoordC_apply_le_of_cone` (the loops on every link of the levels `j ≤ i < K`);
the constants depend on `d`, `L` and `A` (a READING of "depend on d and L only"). BINDERS: `r, B,
r₀, C₁′, ρ₁` are chosen first (so `C₃ = 16 d (8 B / r²) L^d / L²` is fixed by them and `L`), then
the threshold `M₀`, the torus `N` and the depth `K`, the background `U`, the loop ball `ρ`, the
level `j`, the level backgrounds `Y`, `α`, the link `c₀`, the radius `e`, the field `Z`, the
direction `δ` and the level `m`: the constants do not depend on `M₀`, `N`, `K`, `U`, `c₀`, `Z` or
`δ`. Under the premises of `exists_norm_towerNewCoordC_apply_le_of_cone` with `0 < e ≤ ρ₁`,
`‖Z_l‖ < e` on the cone of the finest level and `C₃ Λ_{j+1} e ≤ 1`, the two column bounds over the
cone hold at every level `m ∈ [j, K]`. -/
theorem exists_sum_norm_fderiv_towerNewCoordC_apply_le_of_cone [FiniteDimensional ℂ A] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ r₀ > 0, ∃ C₁' ≥ 0, ∃ ρ₁ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ρ : ℝ), 0 < ρ →
      (∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
        localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) →
      ∀ j : ℕ, (∀ i, j ≤ i → i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
          (torusBlockCenter L (towerSize L N i) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ) →
      ∀ (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ),
      (∀ m, j < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
        fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ r₀ ∧ 0 ≤ α m) →
      ∀ c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      (∀ m, j < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
          towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m) →
      ∀ e : ℝ, 0 < e → e ≤ ρ₁ →
      8 * (8 * B / r ^ 2) *
        (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2 →
      2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
        r / 4 →
      16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 *
        ((∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) ≤ 1 →
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        ‖Z l‖ < e) →
      ∀ δ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, ∀ m, j ≤ m → m ≤ K →
        ∑ c ∈ univ.filter (fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
            ((towerIndex L N m j c.site = c₀.site ∨
              towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
              towerIndex L N m j (c.site + Pi.single c.dir 1) =
                c₀.site + Pi.single c₀.dir 1))),
            ‖fderiv ℂ (fun W ↦ towerNewCoordC contourFamily U m W c) 0 δ‖ ≤
          (∏ l ∈ Ico m K, (((L : ℝ) ^ Fintype.card ι)⁻¹ *
            ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))))) *
            ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
              ((towerIndex L N K j l.site = c₀.site ∨
                  towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) ∧
                (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
                  towerIndex L N K j (l.site + Pi.single l.dir 1) =
                    c₀.site + Pi.single c₀.dir 1))),
              ‖δ l‖ ∧
        ∑ c ∈ univ.filter (fun c : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦
            ((towerIndex L N m j c.site = c₀.site ∨
              towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
            (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
              towerIndex L N m j (c.site + Pi.single c.dir 1) =
                c₀.site + Pi.single c₀.dir 1))),
            ‖(fderiv ℂ (fun W ↦ towerNewCoordC contourFamily U m W c) Z -
              fderiv ℂ (fun W ↦ towerNewCoordC contourFamily U m W c) 0) δ‖ ≤
          16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 *
            ((∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) *
            ((∏ l ∈ Ico m K, (((L : ℝ) ^ Fintype.card ι)⁻¹ *
              ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))))) *
              ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
                ((towerIndex L N K j l.site = c₀.site ∨
                    towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) ∧
                  (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
                    towerIndex L N K j (l.site + Pi.single l.dir 1) =
                      c₀.site + Pi.single c₀.dir 1))),
                ‖δ l‖) := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', H⟩ :=
    isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  refine ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', ρ₁, hρ₁, fun M₀ hM₀ hM₀4 N K _ hN U ρ hρ harg j
    hloops Y α hY c₀ hp e he0 he h1 h2 h3 Z hZ δ m hjm hmK ↦ ?_⟩
  have h0 := towerNewAverageUnits_toUnits_of_loops contourFamily U hρ harg hloops
  have hlog' : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x := fun x hx ↦
    hlog x (by rwa [Metric.mem_ball, dist_zero_right])
  exact (H M₀ hM₀ hM₀4).sum_norm_fderiv_towerNewCoordC_apply_le_of_cone hC₁' hL hN U h0 Y α hY c₀
    hp hlog' he0 he h1 h2 rfl h3 hZ δ hjm hmK

end LatticeGauge
