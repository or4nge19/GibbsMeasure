/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteCone
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.BarycentricTwist
public import GibbsMeasure.Model.LatticeGauge.TowerLevelBound
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionGradient

/-!
# The relative contour variables on the backward cone of a link

T. Bałaban, CMP 98 (1985) 17, (105), (127), (131), PDF pp. 33, 37–38, at the root averages
`levelFieldN U m` with the plaquette bound (109) on the backward cone of a link `c₀`: at the links
of the cone the new averages of `e^{iZ} U` are `e^{i z_m} levelFieldN U m`, and the relative contour
variables `W(Γ) W₀(Γ)⁻¹` of the next step, on the contours of a block of a link of the cone, are
close to `1` at the rate of the growth (131).

* `IsStepChartAtPlaquette.towerNewAverageUnits_apply_eq_of_cone` — the averages of `e^{iZ} U` on
  the cone.
* `IsStepChartAtPlaquette.norm_pathHolonomy_mul_inv_sub_one_le_of_cone` — the
  relative contour variables of the next step within `exp (d L · 2 Λ e) − 1` of `1`.
* `IsStepChartAtPlaquette.norm_relativeLogAverageUnits_le_of_cone` — (5.4): their logarithmic
  average is at most `4 d L · 2 Λ e`.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge.IsStepChartAtPlaquette

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B α₀ C₁' : ℝ}

/-- **The new averages of `e^{iZ} U` on the backward cone of a link** (CMP 98 (127), (150)): under
the premises of `norm_towerNewCoordC_apply_le_of_cone`, at every link `c` of the cone of level
`m ∈ [j, K]`, `Ū^{K-m}_{new}(e^{iZ} U)_c = e^{i z_m(Z)(c)} Ū^{K-m}(U)_c`, `Ū^{K-m}(U)` the root
average `levelFieldN U m`. -/
theorem towerNewAverageUnits_apply_eq_of_cone
    (hS : IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (A := A) F L) r B α₀ C₁')
    (hC : 0 ≤ C₁') (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (h0 : ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      towerNewAverageUnits F U (Unitary.toUnits ∘ U) m c =
        Unitary.toUnits (levelFieldN A L N K U m c))
    (α : ℕ → ℝ)
    (hα : ∀ m, j < m → m ≤ K → 0 ≤ α m ∧ α m ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
          towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) - 1‖ ≤
          α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {e : ℝ} (he0 : 0 ≤ e)
    (hZ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      ‖Z l‖ ≤ e ∧ ‖Z l‖ < ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (hc : (towerIndex L N m j c.site = c₀.site ∨
        towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) :
    towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c =
      expField (towerNewCoordC F U m Z) c * Unitary.toUnits (levelFieldN A L N K U m c) := by
  have hexp := (hS.norm_towerNewCoordC_apply_le_of_cone hC hL hN U c₀ h0 α hα hρ₁ Z he0 hZ h1
    h2 hjm hmK c hc).2.1
  refine Units.ext ?_
  have hz : I • towerNewCoordC F U m Z c = localLog ℂ A
      ((towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
        (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A)) := by
    simp only [towerNewCoordC, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
  rw [Units.val_mul, Unitary.val_toUnits_apply, coe_expField, hz, hexp, mul_assoc,
    ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, mul_one]

/-- **The relative contour variables of the next step on the backward cone of a link** (CMP 98
(105), (131), PDF pp. 33, 38; the bound (5.4) of the tower Taylor estimate, multiplicative form):
under the premises of `norm_towerNewCoordC_apply_le_of_cone`, at a link `c′` of the cone of level
`i ∈ [j, K)`, a block point `z ∈ {c′₋, c′₊}` and a contour `Γ ∈ contourFamily n`,
`n ∈ blockOffsets L`, from the centre of the block of `z`: with `W = Ū^{K-i-1}_{new}(e^{iZ} U)` and
the root average `W₀ = levelFieldN U (i + 1)`,
`‖W(Γ) W₀(Γ)⁻¹ − 1‖ ≤ exp (d L · 2 Λ_{i+1} e) − 1`. -/
theorem norm_pathHolonomy_mul_inv_sub_one_le_of_cone [Nontrivial A]
    (hS : IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (A := A) F L) r B α₀ C₁')
    (hC : 0 ≤ C₁') (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (h0 : ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      towerNewAverageUnits F U (Unitary.toUnits ∘ U) m c =
        Unitary.toUnits (levelFieldN A L N K U m c))
    (α : ℕ → ℝ)
    (hα : ∀ m, j < m → m ≤ K → 0 ≤ α m ∧ α m ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
          towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) - 1‖ ≤
          α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {e : ℝ} (he0 : 0 ≤ e)
    (hZ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      ‖Z l‖ ≤ e ∧ ‖Z l‖ < ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    {i : ℕ} (hji : j ≤ i) (hiK : i < K) (c' : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hc' : (towerIndex L N i j c'.site = c₀.site ∨
        towerIndex L N i j c'.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c₀.site ∨
        towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c₀.site + Pi.single c₀.dir 1))
    {z : ι → ZMod (towerSize L N i)} (hz : z = c'.site ∨ z = c'.site + Pi.single c'.dir 1)
    {n : ι → ℤ} (hn : n ∈ blockOffsets L) {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily n) :
    ‖((pathHolonomy (Pi.single · 1)
          (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1))
          (torusBlockCenter L (towerSize L N i) z) Γ *
        (pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
          (torusBlockCenter L (towerSize L N i) z) Γ)⁻¹ : Aˣ) : A) - 1‖ ≤
      Real.exp (Fintype.card ι * L *
        (2 * (∏ l ∈ Ico (i + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e)) -
        1 := by
  have hcone : ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      l ∈ pathLinks (Pi.single · 1)
        (torusBlockCenter L (towerSize L N i) z : ι → ZMod (towerSize L N (i + 1))) Γ →
      ((towerIndex L N (i + 1) j l.site = c₀.site ∨
          towerIndex L N (i + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N (i + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N (i + 1) j (l.site + Pi.single l.dir 1) =
            c₀.site + Pi.single c₀.dir 1)) := by
    intro l hl
    obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hΓ
    have hb := torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hn) hl
    exact ⟨towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hji c₀ hc'
        (hz.imp (fun h ↦ hb.1.trans h) fun h ↦ hb.1.trans h),
      towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hji c₀ hc'
        (hz.imp (fun h ↦ hb.2.trans h) fun h ↦ hb.2.trans h)⟩
  have hΛ0 : 0 ≤ 2 * (∏ l ∈ Ico (i + 1) K,
      ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e := by
    refine mul_nonneg (mul_nonneg (by norm_num) (prod_nonneg fun l hl ↦ ?_)) he0
    obtain ⟨hl1, hl2⟩ := mem_Ico.1 hl
    exact add_nonneg (Nat.cast_nonneg L) (mul_nonneg (by positivity)
      (mul_nonneg hC (hα (l + 1) (by omega) (by omega)).1))
  obtain ⟨Y, hY⟩ : ∃ Y : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → A,
      Y = fun l ↦ if (towerIndex L N (i + 1) j l.site = c₀.site ∨
          towerIndex L N (i + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N (i + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N (i + 1) j (l.site + Pi.single l.dir 1) =
            c₀.site + Pi.single c₀.dir 1)
        then towerNewCoordC F U (i + 1) Z l else 0 := ⟨_, rfl⟩
  have hYb : ∀ l, ‖Y l‖ ≤ 2 * (∏ l ∈ Ico (i + 1) K,
      ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e := fun l ↦ by
    rw [hY]
    by_cases hl : (towerIndex L N (i + 1) j l.site = c₀.site ∨
        towerIndex L N (i + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N (i + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N (i + 1) j (l.site + Pi.single l.dir 1) =
          c₀.site + Pi.single c₀.dir 1)
    · simp only [hl, and_self, ↓reduceIte]
      exact (hS.norm_towerNewCoordC_apply_le_of_cone hC hL hN U c₀ h0 α hα hρ₁ Z he0 hZ h1 h2
        (m := i + 1) (by omega) hiK l hl).2.2.2
    · simp only [hl, ↓reduceIte, norm_zero]
      exact hΛ0
  have hV : ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      l ∈ pathLinks (Pi.single · 1)
        (torusBlockCenter L (towerSize L N i) z : ι → ZMod (towerSize L N (i + 1))) Γ →
      towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1) l =
        twistedField 1 Y (levelFieldN A L N K U (i + 1)) l := fun l hl ↦ by
    rw [hS.towerNewAverageUnits_apply_eq_of_cone hC hL hN U c₀ h0 α hα hρ₁ Z he0 hZ h1 h2
      (m := i + 1) (by omega) hiK l (hcone l hl)]
    simp only [twistedField, hY, ite_eq_left (hcone l hl), Complex.ofReal_one, one_smul,
      expField]
  have hP := pathHolonomy_congr hV
  obtain ⟨u, hu⟩ : ∃ u : unitary A, u = pathHolonomy (Pi.single · 1)
      (levelFieldN A L N K U (i + 1))
      (torusBlockCenter L (towerSize L N i) z : ι → ZMod (towerSize L N (i + 1))) Γ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Aˣ, T = pathHolonomy (Pi.single · 1)
      (twistedField 1 Y (levelFieldN A L N K U (i + 1)))
      (torusBlockCenter L (towerSize L N i) z : ι → ZMod (towerSize L N (i + 1))) Γ := ⟨_, rfl⟩
  have hPC : pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
      (torusBlockCenter L (towerSize L N i) z : ι → ZMod (towerSize L N (i + 1))) Γ =
        Unitary.toUnits u := by
    rw [hu]
    exact (map_pathHolonomy _ _ _ _).symm
  have hTu : ‖(T : A) - (u : A)‖ ≤ Real.exp (Γ.length * (2 * (∏ l ∈ Ico (i + 1) K,
      ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e)) - 1 := by
    rw [hT, hu]
    exact norm_pathHolonomy_twistedField_sub_le (Pi.single · 1) (levelFieldN A L N K U (i + 1))
      Y hYb _ Γ
  have huu : (u : A) * ((u⁻¹ : unitary A) : A) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
  have hlen : ((Γ.length : ℕ) : ℝ) ≤ (Fintype.card ι : ℝ) * L := by
    exact_mod_cast length_le_of_mem_contourFamily_blockOffsets hn hΓ
  have key : ‖((T * (Unitary.toUnits u)⁻¹ : Aˣ) : A) - 1‖ ≤ Real.exp (Fintype.card ι * L *
      (2 * (∏ l ∈ Ico (i + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e)) -
        1 := by
    rw [← map_inv (Unitary.toUnits (R := A)), Units.val_mul, Unitary.val_toUnits_apply]
    calc ‖(T : A) * ((u⁻¹ : unitary A) : A) - 1‖ =
          ‖((T : A) - u) * ((u⁻¹ : unitary A) : A)‖ := by
          rw [sub_mul, huu]
      _ = ‖(T : A) - u‖ := CStarRing.norm_mul_coe_unitary _ _
      _ ≤ _ := hTu
      _ ≤ _ := sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlen hΛ0)) 1
  exact (congrArg (fun w : Aˣ ↦ ‖(w : A) - 1‖)
    (congrArg₂ (fun a b : Aˣ ↦ a * b⁻¹) (hP.trans hT.symm) hPC)).trans_le key

/-- **The bound (5.4) on the backward cone of a link, in logarithm** (CMP 98 (105), (131), PDF
pp. 33, 38; the tower Taylor estimate (5.4)): under the premises of
`norm_pathHolonomy_mul_inv_sub_one_le_of_cone`, for a contour choice `F` and a second-order bound
`‖log a − (a − 1)‖ ≤ C₂ ‖a − 1‖²` on `‖a − 1‖ ≤ ρ`, if `x = d L · 2 Λ_{i+1} e` has `x ≤ 1`,
`2 x ≤ ρ` and `2 C₂ x ≤ 1`, the logarithmic average of the relative contour variables of the next
step at the centre of a block of `c′` is at most `4 x`. -/
theorem norm_relativeLogAverageUnits_le_of_cone [Nontrivial A]
    (hS : IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (A := A) F L) r B α₀ C₁')
    (hC : 0 ≤ C₁') (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (h0 : ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      towerNewAverageUnits F U (Unitary.toUnits ∘ U) m c =
        Unitary.toUnits (levelFieldN A L N K U m c))
    (α : ℕ → ℝ)
    (hα : ∀ m, j < m → m ≤ K → 0 ≤ α m ∧ α m ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
          towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m) p : unitary A) : A) - 1‖ ≤
          α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {e : ℝ} (he0 : 0 ≤ e)
    (hZ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      ‖Z l‖ ≤ e ∧ ‖Z l‖ < ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    (hF : IsContourChoice F) {ρ C₂ : ℝ}
    (hlog : ∀ a : A, ‖a - 1‖ ≤ ρ → ‖localLog ℂ A a - (a - 1)‖ ≤ C₂ * ‖a - 1‖ ^ 2)
    (hC₂ : 0 ≤ C₂) {i : ℕ}
    (hx1 : Fintype.card ι * L *
      (2 * (∏ l ∈ Ico (i + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) ≤ 1)
    (hxρ : 2 * (Fintype.card ι * L *
      (2 * (∏ l ∈ Ico (i + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e)) ≤ ρ)
    (hxC : C₂ * (2 * (Fintype.card ι * L *
      (2 * (∏ l ∈ Ico (i + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e))) ≤
        1)
    (hji : j ≤ i) (hiK : i < K) (c' : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hc' : (towerIndex L N i j c'.site = c₀.site ∨
        towerIndex L N i j c'.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c₀.site ∨
        towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c₀.site + Pi.single c₀.dir 1))
    {z : ι → ZMod (towerSize L N i)} (hz : z = c'.site ∨ z = c'.site + Pi.single c'.dir 1) :
    ‖relativeLogAverageUnits (Pi.single · 1) F L
        (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
        (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (i + 1))
        (torusBlockCenter L (towerSize L N i) z)‖ ≤
      4 * (Fintype.card ι * L *
        (2 * (∏ l ∈ Ico (i + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e)) := by
  have hΛ0 : 0 ≤ 2 * (∏ l ∈ Ico (i + 1) K,
      ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e := by
    refine mul_nonneg (mul_nonneg (by norm_num) (prod_nonneg fun l hl ↦ ?_)) he0
    obtain ⟨hl1, hl2⟩ := mem_Ico.1 hl
    exact add_nonneg (Nat.cast_nonneg L) (mul_nonneg (by positivity)
      (mul_nonneg hC (hα (l + 1) (by omega) (by omega)).1))
  have hx0 : 0 ≤ (Fintype.card ι : ℝ) * L *
      (2 * (∏ l ∈ Ico (i + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) :=
    mul_nonneg (by positivity) hΛ0
  have hδ : Real.exp ((Fintype.card ι : ℝ) * L *
      (2 * (∏ l ∈ Ico (i + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e)) -
        1 ≤ 2 * ((Fintype.card ι : ℝ) * L *
      (2 * (∏ l ∈ Ico (i + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e)) := by
    have h := Real.abs_exp_sub_one_le (abs_le.2 ⟨by linarith, hx1⟩)
    rw [abs_of_nonneg hx0] at h
    exact (le_abs_self _).trans h
  unfold relativeLogAverageUnits
  refine norm_contourAverage_le hF fun n hn Γ hΓ ↦ ?_
  have h := hS.norm_pathHolonomy_mul_inv_sub_one_le_of_cone hC hL hN U c₀ h0 α hα hρ₁ Z he0 hZ
    h1 h2 hji hiK c' hc' hz hn ((hF n).2 hΓ)
  exact (norm_localLog_le_two_mul hlog hC₂ (h.trans hδ) hxρ hxC).trans_eq (by ring)

end LatticeGauge.IsStepChartAtPlaquette

/-- info:
'LatticeGauge.IsStepChartAtPlaquette.towerNewAverageUnits_apply_eq_of_cone' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsStepChartAtPlaquette.towerNewAverageUnits_apply_eq_of_cone

/-- info:
'LatticeGauge.IsStepChartAtPlaquette.norm_pathHolonomy_mul_inv_sub_one_le_of_cone' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsStepChartAtPlaquette.norm_pathHolonomy_mul_inv_sub_one_le_of_cone

/-- info:
'LatticeGauge.IsStepChartAtPlaquette.norm_relativeLogAverageUnits_le_of_cone' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsStepChartAtPlaquette.norm_relativeLogAverageUnits_le_of_cone
