/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeConeColumn
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartLinkAveraging

/-!
# CMP 98 Proposition 5 in the form CMP 102b (72) at link-small backgrounds (T2′, the assembly)

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, Proposition 5, (149), (153)–(157) (extract D l.329–379), used as
CMP 102 (1985) 277 (72) (journal p. 288): the retained rows `structureNewCoordC contourFamily U` of
the composite of the new averages of (0.4) at a background `U` whose level backgrounds are
link-small satisfy the averaging weight of one fine link `IsLayeredLinkAveraging` on the layered
ball, and are differentiable there. Per row: the cone cut (CMP 102b (152), the layered norm of
(43): the field of the layered ball is small on the cone of the row, `norm_toFun_le_of_mem_cone`),
the derivative on the cone (`IsStepChartAt.differentiableAt_towerNewCoordC_apply_of_cone`) and the
column bound on the cone (`IsStepChartAt.sum_norm_fderiv_towerNewCoordC_apply_le_of_cone`) at the
direction of one fine link.

* `le_mul_of_forall_lt_le_mul` — a bound `a ≤ k e` for every `e ∈ (x, y]` gives `a ≤ k x`.
* `IsStepChartAt.norm_fderiv_sub_towerNewCoordC_row_le` — one retained row.
* `IsStepChartAt.isLayeredLinkAveraging_structureNewCoordC_at` — **the assembly**, class form.
* `exists_isLayeredLinkAveraging_structureNewCoordC_of_linkSmall` — the instance at the step of
  (0.4), constants before the volume, the depth and the background.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **A bound on a right-open interval of scales holds at its left end**: if `a ≤ k e` for every
`e ∈ (x, y]`, `k ≥ 0`, `x < y`, then `a ≤ k x`. -/
theorem le_mul_of_forall_lt_le_mul {a k x y : ℝ} (hk : 0 ≤ k) (hxy : x < y)
    (h : ∀ e, x < e → e ≤ y → a ≤ k * e) : a ≤ k * x := by
  by_contra hlt
  rw [not_le] at hlt
  have hk1 : 0 < k + 1 := by linarith
  have hq : 0 < (a - k * x) / (k + 1) := div_pos (by linarith) hk1
  have hxe : x < min y (x + (a - k * x) / (k + 1)) := lt_min hxy (by linarith)
  have h1 := h _ hxe (min_le_left _ _)
  have h2 := mul_le_mul_of_nonneg_left (min_le_right y (x + (a - k * x) / (k + 1))) hk
  have h3 : k * ((a - k * x) / (k + 1)) < a - k * x := by
    rw [mul_div_assoc', div_lt_iff₀ hk1]
    nlinarith
  nlinarith

namespace IsStepChartAt

variable {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B r₀ C₁' : ℝ}

/-- **One retained row of the composite at a link-small background: differentiable on the layered
ball, with the averaging weight of one fine link** (CMP 98 Proposition 5, (149), (157), extract D
l.329–379, in the form CMP 102b (72); AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y`
Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed). WEAKER THAN THE PRINT: every level background
`Ū^{K-m}(U) = exp (i Y_m)`, `0 < m ≤ K`, is link-small on the whole level torus and every
plaquette of level `m` is within `α_m` (a free premise; the print's is `2 α₀ (L^j η)²`); the
bound is uniform in the depth through the premise `Λ_j ≤ P L^{K-j}`,
`Λ_j = ∏_{j ≤ l < K} (L + 2 d C₁′ α_{l+1})` (true with `P = exp (2 d C₁′ ∑ α / L)`); the constant
is `C₃ L P²`, `C₃ = 16 d (8 B / r²) L^d / L²`, against the print's `C₃ = 6 C₁″` of (155)–(157);
the column form of the remainder ((154) summed) read at one fine link, not the pointwise weights
`Q_j″` of (142)–(154); `‖z‖` is the layered norm of CMP 102b (43), only its link part is read.
For a row `c` of level `j ≤ K` with an end point in `Λ_{K-j}`, a domain sequence with separation
`ϱ ≥ (d (d + 3) + 2) L` and `ρT > 0` with `8 (8 B / r²) P ρT ≤ 1`, `8 P L ρT ≤ r`,
`C₃ P L ρT ≤ 1`, `L ρT ≤ ρ₁`: at every `z₀` with `‖z₀‖ < ρT` the row `z ↦ z_j(z)(c)` is
differentiable, and for every fine link `l` and value `u`,
`‖(z_j′(z₀) − z_j′(0)) (δ_l u) (c)‖ ≤ C₃ L P² ‖z₀‖ L^{K-j} / L^{(K-j) d} ‖u‖`. -/
theorem norm_fderiv_sub_towerNewCoordC_row_le
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L) {N K Mc : ℕ} [NeZero N] (hN : M₀ ≤ N) {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (h0 : ∀ m, m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m)
    (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ)
    (hY : ∀ m, 0 < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
      fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ r₀ ∧ 0 ≤ α m)
    (hp : ∀ m, 0 < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m)
    {P : ℝ} (hΛ : ∀ j, j ≤ K → ∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) ≤
      P * (L : ℝ) ^ (K - j))
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {C₃ ρT : ℝ}
    (hC₃ : C₃ = 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2)
    (hρT0 : 0 < ρT) (hρT1 : 8 * (8 * B / r ^ 2) * P * ρT ≤ 1) (hρT2 : 8 * P * L * ρT ≤ r)
    (hρT3 : C₃ * P * L * ρT ≤ 1) (hρT4 : L * ρT ≤ ρ₁)
    {j : ℕ} (hj : j ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hc : c.site ∈ levelSites L N K Ω j ∨ c.target (Pi.single · 1) ∈ levelSites L N K Ω j)
    {z₀ : ScaledSup (layerCurlScaling A L K N Ω)} (hz₀ : ‖z₀‖ < ρT) :
    DifferentiableAt ℂ (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        towerNewCoordC F U j (ScaledSup.toFun z) c) z₀ ∧
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
        ‖fderiv ℂ (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              towerNewCoordC F U j (ScaledSup.toFun z) c) z₀
              (ScaledSup.ofFun _ (Pi.single l u)) -
            fderiv ℂ (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              towerNewCoordC F U j (ScaledSup.toFun z) c) 0
              (ScaledSup.ofFun _ (Pi.single l u))‖ ≤
          C₃ * L * P ^ 2 * ‖z₀‖ * ((L : ℝ) ^ (K - j) / (L : ℝ) ^ ((K - j) * Fintype.card ι)) *
            ‖u‖ := by
  have hr := hS.flat.pos
  have hB0 : 0 ≤ B := nonneg_of_forall_mem_ball_zero hr (hS.flat.norm_le N hN)
  have hK₂ : 0 ≤ 8 * B / r ^ 2 := div_nonneg (by linarith) (by positivity)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hLd : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos hL0 _
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd0) hK₂) hLd.le)
      (by positivity)
  have hP1 : 1 ≤ P := by
    have h := hΛ K le_rfl
    rwa [Ico_self, prod_empty, Nat.sub_self, pow_zero, mul_one] at h
  have hP0 : 0 ≤ P := by linarith
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ,
      Λ = ∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) := ⟨_, rfl⟩
  obtain ⟨Λ₁, hΛ₁def⟩ : ∃ Λ₁ : ℝ,
      Λ₁ = ∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) := ⟨_, rfl⟩
  have hlam1 : ∀ l, j ≤ l → l < K →
      1 ≤ (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)) := fun l hjl hlK ↦
    le_add_of_le_of_nonneg hL1 (mul_nonneg (by positivity)
      (mul_nonneg hC (hY (l + 1) (by omega) (by omega)).2.2.2))
  have hΛ0 : 0 ≤ Λ := by
    rw [hΛdef]
    exact prod_nonneg fun l hl ↦ by
      obtain ⟨h1, h2⟩ := mem_Ico.1 hl
      linarith [hlam1 l h1 h2]
  have hΛ₁0 : 0 ≤ Λ₁ := by
    rw [hΛ₁def]
    exact prod_nonneg fun l hl ↦ by
      obtain ⟨h1, h2⟩ := mem_Ico.1 hl
      linarith [hlam1 l (by omega) h2]
  have hΛj : Λ ≤ P * (L : ℝ) ^ (K - j) := by
    rw [hΛdef]
    exact hΛ j hj
  have hΛj1 : Λ₁ ≤ P * (L : ℝ) ^ (K - j) := by
    rw [hΛ₁def]
    rcases hj.lt_or_eq with hjK | hjK
    · have hpow : (L : ℝ) ^ (K - (j + 1)) ≤ (L : ℝ) ^ (K - j) :=
        pow_le_pow_right₀ hL1 (by omega)
      exact (hΛ (j + 1) hjK).trans (mul_le_mul_of_nonneg_left hpow hP0)
    · rw [Ico_eq_empty_of_le (by omega), prod_empty, hjK, Nat.sub_self, pow_zero, mul_one]
      exact hP1
  have hLsp : (0 : ℝ) < levelSpacing L (K - j) :=
    levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _
  have hw : (0 : ℝ) < L * levelSpacing L (K - j) := mul_pos hL0 hLsp
  have hLe : (L : ℝ) ^ (K - j) * (L * levelSpacing L (K - j)) = L := by
    have hne : (L : ℝ) ^ (K - j) ≠ 0 := (pow_pos hL0 _).ne'
    rw [levelSpacing, mul_left_comm, mul_inv_cancel₀ hne, mul_one]
  have hwL : L * levelSpacing L (K - j) ≤ L := by
    have h1 : levelSpacing L (K - j) ≤ 1 := by
      rw [levelSpacing]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
    nlinarith
  -- the premises of the cone statements at a bound `e ≤ ρT L L^{-(K-j)}` of the field on the cone
  have hsmall : ∀ e, 0 < e → e ≤ ρT * (L * levelSpacing L (K - j)) →
      e ≤ ρ₁ ∧ 8 * (8 * B / r ^ 2) * Λ * e ≤ (L : ℝ) ^ 2 ∧ 2 * Λ₁ * e ≤ r / 4 ∧
        C₃ * (Λ₁ * e) ≤ 1 := by
    intro e he0 he
    have hPw : P * (L : ℝ) ^ (K - j) * e ≤ P * ρT * L := by
      calc P * (L : ℝ) ^ (K - j) * e
          ≤ P * (L : ℝ) ^ (K - j) * (ρT * (L * levelSpacing L (K - j))) :=
            mul_le_mul_of_nonneg_left he (mul_nonneg hP0 (pow_pos hL0 _).le)
        _ = P * ρT * ((L : ℝ) ^ (K - j) * (L * levelSpacing L (K - j))) := by ring
        _ = P * ρT * L := by rw [hLe]
    have hA : Λ * e ≤ P * ρT * L := (mul_le_mul_of_nonneg_right hΛj he0.le).trans hPw
    have hB : Λ₁ * e ≤ P * ρT * L := (mul_le_mul_of_nonneg_right hΛj1 he0.le).trans hPw
    have hwρ : ρT * (L * levelSpacing L (K - j)) ≤ ρT * L :=
      mul_le_mul_of_nonneg_left hwL hρT0.le
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · have h8 := mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK₂)
      have h9 : 8 * (8 * B / r ^ 2) * P * ρT * L ≤ 1 * L :=
        mul_le_mul_of_nonneg_right hρT1 hL0.le
      have h10 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
      calc 8 * (8 * B / r ^ 2) * Λ * e = 8 * (8 * B / r ^ 2) * (Λ * e) := by ring
        _ ≤ 8 * (8 * B / r ^ 2) * (P * ρT * L) := h8
        _ = 8 * (8 * B / r ^ 2) * P * ρT * L := by ring
        _ ≤ (L : ℝ) ^ 2 := by linarith
    · have h8 : 2 * (Λ₁ * e) ≤ 2 * (P * ρT * L) := by linarith
      calc 2 * Λ₁ * e = 2 * (Λ₁ * e) := by ring
        _ ≤ 2 * (P * ρT * L) := h8
        _ ≤ r / 4 := by linarith
    · calc C₃ * (Λ₁ * e) ≤ C₃ * (P * ρT * L) := mul_le_mul_of_nonneg_left hB hC₃0
        _ = C₃ * P * L * ρT := by ring
        _ ≤ 1 := hρT3
  -- the cone of `c` and the global premises read from level `j` on
  have hcc : (towerIndex L N j j c.site = c.site ∨
        towerIndex L N j j c.site = c.site + Pi.single c.dir 1) ∧
      (towerIndex L N j j (c.site + Pi.single c.dir 1) = c.site ∨
        towerIndex L N j j (c.site + Pi.single c.dir 1) = c.site + Pi.single c.dir 1) :=
    ⟨Or.inl (towerIndex_self _), Or.inr (towerIndex_self _)⟩
  have h0' : ∀ m, j ≤ m → m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m := fun m _ hmK ↦ h0 m hmK
  have hY' : ∀ m, j < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
      fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ r₀ ∧ 0 ≤ α m := fun m hjm hmK ↦ hY m (by omega) hmK
  have hp' : ∀ m, j < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c.site ∨
        towerIndex L N m j x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m :=
    fun m hjm hmK p _ ↦ hp m (by omega) hmK p
  have hconeZ : ∀ (z : ScaledSup (layerCurlScaling A L K N Ω))
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      (towerIndex L N K j l.site = c.site ∨
        towerIndex L N K j l.site = c.site + Pi.single c.dir 1) →
      ‖ScaledSup.toFun z l‖ ≤ ‖z‖ * (L * levelSpacing L (K - j)) :=
    fun z l hl ↦ norm_toFun_le_of_mem_cone hΩ hϱ hj hc z hl
  -- the component is differentiable at every field small on the cone
  have hdiffW : ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c.site ∨
          towerIndex L N K j l.site = c.site + Pi.single c.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
        ‖Z l‖ < ρT * (L * levelSpacing L (K - j))) →
      DifferentiableAt ℂ (fun W ↦ towerNewCoordC F U j W c) Z := fun Z hZ ↦ by
    obtain ⟨hρ, h1, h2, -⟩ := hsmall _ (mul_pos hρT0 hw) le_rfl
    rw [hΛdef] at h1
    rw [hΛ₁def] at h2
    exact (hS.differentiableAt_towerNewCoordC_apply_of_cone hC hL hN U h0' Y α hY' c hp' hρ₁
      (mul_pos hρT0 hw) hρ h1 h2 hZ le_rfl hj c hcc).1
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_toFun_layerCurlScaling (A := A) (L := L) Ω
  have hrowfun : (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
      towerNewCoordC F U j (ScaledSup.toFun z) c) =
      (fun W ↦ towerNewCoordC F U j W c) ∘ ⇑T := funext fun z ↦ by
    rw [Function.comp_apply, hT]
  have hdz : ∀ z : ScaledSup (layerCurlScaling A L K N Ω), ‖z‖ < ρT →
      DifferentiableAt ℂ (fun W ↦ towerNewCoordC F U j W c) (T z) := fun z hz ↦ by
    rw [hT]
    exact hdiffW _ fun l h1 _ ↦ (hconeZ z l h1).trans_lt (mul_lt_mul_of_pos_right hz hw)
  have hfd : ∀ z : ScaledSup (layerCurlScaling A L K N Ω), ‖z‖ < ρT →
      ∀ v, fderiv ℂ (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        towerNewCoordC F U j (ScaledSup.toFun z) c) z v =
        fderiv ℂ (fun W ↦ towerNewCoordC F U j W c) (ScaledSup.toFun z) (ScaledSup.toFun v) :=
    fun z hz v ↦ by
      rw [hrowfun, fderiv_comp z (hdz z hz) T.differentiableAt, ContinuousLinearMap.fderiv,
        ContinuousLinearMap.comp_apply, hT, hT]
  refine ⟨by rw [hrowfun]; exact (hdz z₀ hz₀).comp z₀ T.differentiableAt, fun l u ↦ ?_⟩
  have h00 : ‖(0 : ScaledSup (layerCurlScaling A L K N Ω))‖ < ρT := by
    rw [norm_zero]
    exact hρT0
  rw [hfd z₀ hz₀, hfd 0 h00, ScaledSup.toFun_ofFun, ScaledSup.toFun_zero,
    ← _root_.sub_apply]
  -- the column bound at every scale `e ∈ (‖z₀‖ L L^{-(K-j)}, ρT L L^{-(K-j)}]`
  have hδ : ∑ l' ∈ univ.filter (fun l' : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
      (towerIndex L N K j l'.site = c.site ∨
        towerIndex L N K j l'.site = c.site + Pi.single c.dir 1) ∧
      (towerIndex L N K j (l'.site + Pi.single l'.dir 1) = c.site ∨
        towerIndex L N K j (l'.site + Pi.single l'.dir 1) = c.site + Pi.single c.dir 1)),
      ‖(Pi.single l u : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) l'‖ ≤ ‖u‖ := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ ↦ norm_nonneg _).trans_eq ?_
    rw [Finset.sum_eq_single l (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, norm_zero])
      (fun h ↦ absurd (mem_univ l) h), Pi.single_eq_same]
  have hμ : ∏ l ∈ Ico j K, (((L : ℝ) ^ Fintype.card ι)⁻¹ *
      ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) =
      (((L : ℝ) ^ Fintype.card ι)⁻¹) ^ (K - j) * Λ := by
    rw [prod_mul_distrib, prod_const, Nat.card_Ico, hΛdef]
  have hq0 : 0 ≤ (((L : ℝ) ^ Fintype.card ι)⁻¹) ^ (K - j) := by positivity
  have hcol : ∀ e, ‖z₀‖ * (L * levelSpacing L (K - j)) < e →
      e ≤ ρT * (L * levelSpacing L (K - j)) →
      ‖(fderiv ℂ (fun W ↦ towerNewCoordC F U j W c) (ScaledSup.toFun z₀) -
          fderiv ℂ (fun W ↦ towerNewCoordC F U j W c) 0) (Pi.single l u)‖ ≤
        (C₃ * Λ ^ 2 * (((L : ℝ) ^ Fintype.card ι)⁻¹) ^ (K - j) * ‖u‖) * e := by
    intro e hlt hle
    have he0 : 0 < e := lt_of_le_of_lt (mul_nonneg (norm_nonneg _) hw.le) hlt
    obtain ⟨hρ, h1, h2, h3⟩ := hsmall e he0 hle
    rw [hΛdef] at h1
    rw [hΛ₁def] at h2 h3
    have hcolm := (hS.sum_norm_fderiv_towerNewCoordC_apply_le_of_cone hC hL hN U h0' Y α hY' c
      hp' hρ₁ he0 hρ h1 h2 hC₃ h3 (Z := ScaledSup.toFun z₀)
      (fun l' h1 _ ↦ (hconeZ z₀ l' h1).trans_lt hlt) (Pi.single l u) le_rfl hj).2
    rw [← hΛdef, hμ] at hcolm
    have hone := single_le_sum
      (s := univ.filter (fun c' : LatticeLink (ι → ZMod (towerSize L N j)) ι ↦
        (towerIndex L N j j c'.site = c.site ∨
          towerIndex L N j j c'.site = c.site + Pi.single c.dir 1) ∧
        (towerIndex L N j j (c'.site + Pi.single c'.dir 1) = c.site ∨
          towerIndex L N j j (c'.site + Pi.single c'.dir 1) = c.site + Pi.single c.dir 1)))
      (f := fun c' : LatticeLink (ι → ZMod (towerSize L N j)) ι ↦
      ‖(fderiv ℂ (fun W ↦ towerNewCoordC F U j W c') (ScaledSup.toFun z₀) -
        fderiv ℂ (fun W ↦ towerNewCoordC F U j W c') 0) (Pi.single l u)‖)
      (fun _ _ ↦ norm_nonneg _) (mem_filter.2 ⟨mem_univ c, hcc⟩)
    refine hone.trans (hcolm.trans ?_)
    have hX : 0 ≤ C₃ * (Λ * e) := mul_nonneg hC₃0 (mul_nonneg hΛ0 he0.le)
    calc C₃ * (Λ * e) * ((((L : ℝ) ^ Fintype.card ι)⁻¹) ^ (K - j) * Λ *
          ∑ l' ∈ univ.filter (fun l' : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
            (towerIndex L N K j l'.site = c.site ∨
              towerIndex L N K j l'.site = c.site + Pi.single c.dir 1) ∧
            (towerIndex L N K j (l'.site + Pi.single l'.dir 1) = c.site ∨
              towerIndex L N K j (l'.site + Pi.single l'.dir 1) = c.site + Pi.single c.dir 1)),
            ‖(Pi.single l u : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) l'‖)
        ≤ C₃ * (Λ * e) * ((((L : ℝ) ^ Fintype.card ι)⁻¹) ^ (K - j) * Λ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ (mul_nonneg hq0 hΛ0)) hX
      _ = (C₃ * Λ ^ 2 * (((L : ℝ) ^ Fintype.card ι)⁻¹) ^ (K - j) * ‖u‖) * e := by ring
  have hKc : 0 ≤ C₃ * Λ ^ 2 * (((L : ℝ) ^ Fintype.card ι)⁻¹) ^ (K - j) * ‖u‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₃0 (sq_nonneg _)) hq0) (norm_nonneg _)
  refine (le_mul_of_forall_lt_le_mul hKc (mul_lt_mul_of_pos_right hz₀ hw) hcol).trans ?_
  have hq : (((L : ℝ) ^ Fintype.card ι)⁻¹) ^ (K - j) =
      ((L : ℝ) ^ ((K - j) * Fintype.card ι))⁻¹ := by
    rw [inv_pow, ← pow_mul, mul_comm]
  have hΛ2 : Λ ^ 2 ≤ (P * (L : ℝ) ^ (K - j)) ^ 2 := pow_le_pow_left₀ hΛ0 hΛj 2
  have hY0 : 0 ≤ C₃ * (((L : ℝ) ^ Fintype.card ι)⁻¹) ^ (K - j) * ‖u‖ *
      (‖z₀‖ * (L * levelSpacing L (K - j))) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₃0 hq0) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) hw.le)
  calc C₃ * Λ ^ 2 * (((L : ℝ) ^ Fintype.card ι)⁻¹) ^ (K - j) * ‖u‖ *
        (‖z₀‖ * (L * levelSpacing L (K - j)))
      = C₃ * (((L : ℝ) ^ Fintype.card ι)⁻¹) ^ (K - j) * ‖u‖ *
          (‖z₀‖ * (L * levelSpacing L (K - j))) * Λ ^ 2 := by ring
    _ ≤ C₃ * (((L : ℝ) ^ Fintype.card ι)⁻¹) ^ (K - j) * ‖u‖ *
          (‖z₀‖ * (L * levelSpacing L (K - j))) * (P * (L : ℝ) ^ (K - j)) ^ 2 :=
        mul_le_mul_of_nonneg_left hΛ2 hY0
    _ = C₃ * (((L : ℝ) ^ Fintype.card ι)⁻¹) ^ (K - j) * ‖u‖ * ‖z₀‖ * P ^ 2 *
          (L : ℝ) ^ (K - j) * ((L : ℝ) ^ (K - j) * (L * levelSpacing L (K - j))) := by ring
    _ = C₃ * L * P ^ 2 * ‖z₀‖ * ((L : ℝ) ^ (K - j) / (L : ℝ) ^ ((K - j) * Fintype.card ι)) *
          ‖u‖ := by
        rw [hLe, hq, div_eq_mul_inv]
        ring

/-- **The assembly: CMP 98 Proposition 5 in the form CMP 102b (72) at a link-small background**
(extract D l.329–379; AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian,
`‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed). WEAKER THAN THE PRINT: as
`IsStepChartAt.norm_fderiv_sub_towerNewCoordC_row_le` (link-small level backgrounds on the whole
level torus, `α_m` a free premise, uniformity in the depth through `Λ_j ≤ P L^{K-j}`, the
constant `C₃ L P²`, the column form). Under its premises, the retained rows
`structureNewCoordC F U (retainedBonds …)` of the composite at the background `U`, as a function of
the layered field, satisfy `IsLayeredLinkAveraging … ρT (C₃ L P²)` and are differentiable at every
field of the layered ball of radius `ρT` (the differentiability with which CMP 102b (72) is
read). -/
theorem isLayeredLinkAveraging_structureNewCoordC_at
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L) {N K Mc : ℕ} [NeZero N] (hN : M₀ ≤ N) {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (h0 : ∀ m, m ≤ K → towerNewAverageUnits F U (Unitary.toUnits ∘ U) m =
      Unitary.toUnits ∘ levelFieldN A L N K U m)
    (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ)
    (hY : ∀ m, 0 < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
      fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ r₀ ∧ 0 ≤ α m)
    (hp : ∀ m, 0 < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m)
    {P : ℝ} (hΛ : ∀ j, j ≤ K → ∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) ≤
      P * (L : ℝ) ^ (K - j))
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {C₃ ρT : ℝ}
    (hC₃ : C₃ = 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2)
    (hρT0 : 0 < ρT) (hρT1 : 8 * (8 * B / r ^ 2) * P * ρT ≤ 1) (hρT2 : 8 * P * L * ρT ≤ r)
    (hρT3 : C₃ * P * L * ρT ≤ 1) (hρT4 : L * ρT ≤ ρ₁) :
    IsLayeredLinkAveraging (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) ρT (C₃ * L * P ^ 2) ∧
      ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρT,
        DifferentiableAt ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) z := by
  have hrow := fun (j : Fin (K + 1)) (c : retainedBonds L N K Ω j)
      (z₀ : ScaledSup (layerCurlScaling A L K N Ω)) (hz₀ : ‖z₀‖ < ρT) ↦
    hS.norm_fderiv_sub_towerNewCoordC_row_le hC hL hN hΩ hϱ U h0 Y α hY hp hΛ hρ₁ hC₃ hρT0 hρT1
      hρT2 hρT3 hρT4 (Nat.lt_succ_iff.1 j.2) c.1 (mem_retainedBonds.1 c.2).1 hz₀
  have hdiff : ∀ z₀ : ScaledSup (layerCurlScaling A L K N Ω), ‖z₀‖ < ρT →
      ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
      DifferentiableAt ℂ (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun z) j c) z₀ :=
    fun z₀ hz₀ j c ↦ (hrow j c z₀ hz₀).1
  have h00 : ‖(0 : ScaledSup (layerCurlScaling A L K N Ω))‖ < ρT := by
    rw [norm_zero]
    exact hρT0
  refine ⟨fun z hz j c l u ↦ ?_, fun z hz ↦ differentiableAt_pi.2 fun j ↦
    differentiableAt_pi.2 fun c ↦ hdiff z (mem_ball_zero_iff.1 hz) j c⟩
  have hz' : ‖z‖ < ρT := mem_ball_zero_iff.1 hz
  rw [fderiv_apply_apply_of_differentiableAt (hdiff z hz'),
    fderiv_apply_apply_of_differentiableAt (hdiff 0 h00)]
  exact (hrow j c z hz').2 l u

end IsStepChartAt

variable (A) in
/-- **The assembly at the step of (0.4): CMP 98 Proposition 5 in the form CMP 102b (72) at
link-small backgrounds, constants before the volume, the depth and the background** (extract D
l.329–379, on the print's contours `contourFamily`, CMP 109 (0.4); AT LINK-SMALL BACKGROUNDS
ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the
plaquette bound (109); the regular-background form is owed). WEAKER THAN THE PRINT: as
`IsStepChartAt.isLayeredLinkAveraging_structureNewCoordC_at`; the loops of `U` are bounded on every
link of every level (global in space); the level plaquette bounds are summable,
`∑_{m ≤ K} α_m ≤ A₀` (the print's `α_m = 2 α₀ (L^j η)²` have a sum bounded in the depth); the
constants depend on `d`, `L`, the algebra `A` and `A₀` (a READING of "depend on d and L only");
`N ≥ 4` with `2 (R + 1) ≤ L N`. BINDERS: `r₀` is chosen first; then for every `A₀ ≥ 0`
the radius `ρ`, the constant `C` and the separation `ϱ₀`; then the domain sequence, the torus `N`,
the depth `K`, the background `U`, the loop ball, the level backgrounds `Y` and `α`: `ρ`, `C`, `ϱ₀`
do not depend on `N`, `K`, `Ω` or `U`. Conclusion: the retained rows of the composite at `U`
satisfy `IsLayeredLinkAveraging … ρ C` and are differentiable on the layered ball of radius `ρ`
(a conclusion of an instance theorem; in REDUCTIONS for a variable chart it is a premise only,
with the differentiability). -/
theorem exists_isLayeredLinkAveraging_structureNewCoordC_of_linkSmall [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r₀ > 0, ∀ A₀ : ℝ, 0 ≤ A₀ → ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        4 ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ρ' : ℝ), 0 < ρ' →
      (∀ u : unitary A, ‖(u : A) - 1‖ < ρ' →
        localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) →
      (∀ i, i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
          (torusBlockCenter L (towerSize L N i) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ') →
      ∀ (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ),
      (∀ m, 0 < m → m ≤ K → Unitary.toUnits ∘ levelFieldN A L N K U m = expField (Y m) ∧
        fieldStar (Y m) = Y m ∧ ‖Y m‖ ≤ r₀ ∧ 0 ≤ α m) →
      (∀ m, 0 < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m) →
      ∑ l ∈ range K, α (l + 1) ≤ A₀ →
        IsLayeredLinkAveraging (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
            structureNewCoordC contourFamily U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) ρ C ∧
          ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ,
            DifferentiableAt ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily U (retainedBonds L N K Ω)
                (ScaledSup.toFun Z)) z := by
  obtain ⟨r, hr, B, hB, r₀, hr₀, C₁', hC₁', H⟩ :=
    isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  have hlog' : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x := fun x hx ↦
    hlog x (by rwa [Metric.mem_ball, dist_zero_right])
  refine ⟨r₀, hr₀, fun A₀ hA₀ ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Real.exp (2 * Fintype.card ι * (C₁' * A₀) / L) := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by
    rw [hP]
    exact Real.one_le_exp (div_nonneg (by positivity) hL0.le)
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = 8 * B / r ^ 2 := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by
    rw [hK₂]
    exact div_nonneg (by linarith) (by positivity)
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ,
      C₃ = 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 :=
    ⟨_, rfl⟩
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd0) (by
      rw [← hK₂]; exact hK₂0)) (pow_nonneg hL0.le _)) (by positivity)
  obtain ⟨ρT, hρT⟩ : ∃ ρT : ℝ, ρT = min (min (1 / (8 * K₂ * P + 1)) (r / (8 * P * L + 1)))
      (min (1 / (C₃ * P * L + 1)) (ρ₁ / L)) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by linarith
  have hPL : 0 ≤ P * L := mul_nonneg hP0 hL0.le
  have hpos1 : 0 < 8 * K₂ * P + 1 := by nlinarith [mul_nonneg hK₂0 hP0]
  have hpos2 : 0 < 8 * P * L + 1 := by nlinarith
  have hpos3 : 0 < C₃ * P * L + 1 := by nlinarith [mul_nonneg (mul_nonneg hC₃0 hP0) hL0.le]
  have hρT0 : 0 < ρT := by
    rw [hρT]
    exact lt_min (lt_min (one_div_pos.2 hpos1) (div_pos hr hpos2))
      (lt_min (one_div_pos.2 hpos3) (div_pos hρ₁ hL0))
  have hρT1 : 8 * K₂ * P * ρT ≤ 1 := by
    have h : ρT ≤ 1 / (8 * K₂ * P + 1) := by
      rw [hρT]
      exact (min_le_left _ _).trans (min_le_left _ _)
    have h' := (le_div_iff₀ hpos1).1 h
    nlinarith
  have hρT2 : 8 * P * L * ρT ≤ r := by
    have h : ρT ≤ r / (8 * P * L + 1) := by
      rw [hρT]
      exact (min_le_left _ _).trans (min_le_right _ _)
    have h' := (le_div_iff₀ hpos2).1 h
    nlinarith
  have hρT3 : C₃ * P * L * ρT ≤ 1 := by
    have h : ρT ≤ 1 / (C₃ * P * L + 1) := by
      rw [hρT]
      exact (min_le_right _ _).trans (min_le_left _ _)
    have h' := (le_div_iff₀ hpos3).1 h
    nlinarith
  have hρT4 : L * ρT ≤ ρ₁ := by
    have h : ρT ≤ ρ₁ / L := by
      rw [hρT]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have h' := (le_div_iff₀ hL0).1 h
    linarith
  refine ⟨ρT, hρT0, C₃ * L * P ^ 2, mul_nonneg (mul_nonneg hC₃0 hL0.le) (sq_nonneg P),
    ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L,
    fun ϱ hϱ N K Mc _ Ω hΩ hN hN4 U ρ hρ harg hloops Y α hY hp hα ↦ ?_⟩
  have h0 := towerNewAverageUnits_toUnits_of_loops contourFamily U hρ harg
    (i := 0) fun i _ hiK c t ht ↦ hloops i hiK c t ht
  have hΛ : ∀ j, j ≤ K →
      ∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) ≤
        P * (L : ℝ) ^ (K - j) := by
    intro j hj
    have hnn : ∀ l ∈ Ico j K, 0 ≤ 2 * (Fintype.card ι : ℝ) * (C₁' * α (l + 1)) :=
      fun l hl ↦ mul_nonneg (by positivity)
        (mul_nonneg hC₁' (hY (l + 1) (by omega) (by have := (mem_Ico.1 hl).2; omega)).2.2.2)
    have h1 := prod_add_le_pow_card_mul_exp (Ico j K) hL0 hnn
    rw [Nat.card_Ico] at h1
    have hsum : ∑ l ∈ Ico j K, 2 * (Fintype.card ι : ℝ) * (C₁' * α (l + 1)) ≤
        2 * Fintype.card ι * (C₁' * A₀) := by
      rw [← mul_sum, ← mul_sum]
      have hsub : ∑ l ∈ Ico j K, α (l + 1) ≤ ∑ l ∈ range K, α (l + 1) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun l hl _ ↦
          (hY (l + 1) (by omega) (by have := mem_range.1 hl; omega)).2.2.2
        intro l hl
        exact mem_range.2 (mem_Ico.1 hl).2
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsub.trans hα) hC₁')
        (by positivity)
    have hexp : Real.exp ((∑ l ∈ Ico j K, 2 * (Fintype.card ι : ℝ) * (C₁' * α (l + 1))) / L) ≤
        P := by
      rw [hP]
      exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right hsum hL0.le)
    calc ∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))
        ≤ (L : ℝ) ^ (K - j) *
            Real.exp ((∑ l ∈ Ico j K, 2 * (Fintype.card ι : ℝ) * (C₁' * α (l + 1))) / L) := h1
      _ ≤ (L : ℝ) ^ (K - j) * P := mul_le_mul_of_nonneg_left hexp (pow_nonneg hL0.le _)
      _ = P * (L : ℝ) ^ (K - j) := mul_comm _ _
  have hρT1' : 8 * (8 * B / r ^ 2) * P * ρT ≤ 1 := by
    rw [← hK₂]
    exact hρT1
  exact (H N hN hN4).isLayeredLinkAveraging_structureNewCoordC_at hC₁' hL le_rfl hΩ hϱ U
    (fun m hm ↦ h0 m (Nat.zero_le m) hm) Y α hY hp hΛ hlog' hC₃ hρT0 hρT1' hρT2 hρT3 hρT4

end LatticeGauge
