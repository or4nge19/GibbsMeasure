/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NormalizerReturnStencil
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeRateClass
public import GibbsMeasure.Model.LatticeGauge.MultiscaleConeSpacing
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquette
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAverage
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeConeLocal

/-!
# The new averages of a weighted twist on the backward cones of the regularity class

T. Bałaban, CMP 99 (1985), 75, p. 100, (1.140), (1.143), (1.145), with CMP 98 (1985), 17,
(127)–(131): on the regularity class at a constant plaquette threshold `α`, with `Ω₀` the whole
torus, a twist `Y` of size `θ L^{-(K-j)}` on the backward cone of a link `c₀` of level
`j ≥ K - j(z₀)` moves the new averages of level `m` on that cone by at most `C θ L^{-(m-j)}`.

* `norm_coe_towerNewAverage_twistField_sub_le_of_mem_domainRegularSet`: the composition at given
  instances of the step and given constants.
* `exists_norm_coe_towerNewAverage_twistField_sub_le_of_mem_domainRegularSet`: the constants fixed
  before the volume.
-/

@[expose] public section

open Complex NormedSpace
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-- **The new averages of a weighted twist on a backward cone of the class, at given constants**
(the cone growth `IsStepChartAtPlaquette.norm_coe_towerNewAverage_twistField_sub_le_of_cone` fed by
the class stencil): on the regularity class at a constant plaquette threshold `α` with `Ω₀` the
whole torus and the separation of the cone loops, a twist within `θ L^{-(K-j)}` on the fine cone of
a link `c₀` of level `j ≥ K - j(z₀)` moves the new averages of level `m ∈ [j, K]` on the cone by at
most `4 Γ θ L^{-(m-j)}`, for `Γ ≥ exp (4 d C₁′ L² α / (L (L² - 1)))` and `α`, `θ` below the given
constants of the step instances `hS`, `hS'` and of the logarithm balls. -/
theorem norm_coe_towerNewAverage_twistField_sub_le_of_mem_domainRegularSet
    {L M₀ : ℕ} [NeZero L] {r B α₀ C₁' r' B' r₀' C' : ℝ}
    (hS : IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (ι := ι) (A := A) contourFamily L)
      r B α₀ C₁')
    (hS' : IsStepChartAt L M₀ (stepNewAverageUnits (ι := ι) (A := A) contourFamily L)
      r' B' r₀' C')
    (hB : 0 ≤ B) (hC : 0 ≤ C₁') (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (hN' : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (h0 : Ω 0 = Finset.univ)
    (hϱ : 2 * (((Fintype.card ι : ℝ) + 1) * (3 * (Fintype.card ι + 1) + 5 * L + 2)) * L ≤ ϱ)
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {α : ℝ} (hα : 0 ≤ α)
    (hκ : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * α) ≤ 1 / 3) (hα₀ : 2 * ((L : ℝ) ^ 2 * α) ≤ α₀) {εl : ℕ → ℝ}
    {Yr : Set (ι → ZMod (towerSize L N K))} (hYr : (Ω 0 : Set (ι → ZMod (towerSize L N K))) ⊆ Yr)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hU : U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl Ω K Yr)
    {ρ : ℝ} (hρ : 0 < ρ) (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (hαρ : 8 * (Fintype.card ι + 1) ^ 2 * ((L : ℝ) ^ 2 * α) < ρ / 2)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x)
    {Γ θ : ℝ} (hΓ : Real.exp (4 * Fintype.card ι * C₁' * ((L : ℝ) ^ 2 * α) /
      (L * ((L : ℝ) ^ 2 - 1))) ≤ Γ) (hθ : 0 ≤ θ) (hθ1 : 2 * (Γ * θ) ≤ 1) (hθρ₁ : θ < ρ₁)
    (hθB : 8 * (8 * B / r ^ 2) * (Γ * θ) ≤ (L : ℝ) ^ 2) (hθr : 2 * (Γ * θ) ≤ r / 4)
    (hθρ : 8 * ((Fintype.card ι + 1) * L) * (Γ * θ) < ρ / 2)
    {j : ℕ} (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hj : K - Multiscale.layer K Ω (towerCorner L N K j c₀.site) ≤ j)
    (Y : FineField ι A L N K)
    (hY : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      ‖(Y l : A)‖ ≤ θ * ((L : ℝ) ^ (K - j))⁻¹)
    {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (hc : (towerIndex L N m j c.site = c₀.site ∨
        towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) :
    ‖((towerNewAverage contourFamily U (twistField U Y) m c : unitary A) : A) -
      levelFieldN A L N K U m c‖ ≤ 4 * (Γ * θ) * ((L : ℝ) ^ (m - j))⁻¹ := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hΓ0 : 0 < Γ := (Real.exp_pos _).trans_le hΓ
  have hΓθ : 0 ≤ Γ * θ := mul_nonneg hΓ0.le hθ
  have hLj : (0 : ℝ) < (L : ℝ) ^ (K - j) := pow_pos hL0 _
  -- the separation of the level plaquettes, from that of the loops
  have hϱB : 2 * ((Fintype.card ι : ℝ) + 1 + (5 * Fintype.card ι + 5) * L + 2) * L ≤ ϱ := by
    refine le_trans ?_ hϱ
    have e : ((Fintype.card ι : ℝ) + 1) * (3 * (Fintype.card ι + 1) + 5 * L + 2) -
        ((Fintype.card ι : ℝ) + 1 + (5 * Fintype.card ι + 5) * L + 2) =
          3 * ((Fintype.card ι : ℝ) + 1) ^ 2 + Fintype.card ι - 1 := by ring
    have h1 : (1 : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    have h : (Fintype.card ι : ℝ) + 1 + (5 * Fintype.card ι + 5) * L + 2 ≤
        ((Fintype.card ι : ℝ) + 1) * (3 * (Fintype.card ι + 1) + 5 * L + 2) := by
      linarith only [e, h1, hd0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h zero_le_two) hL0.le
  -- the level rates on the cone and their products
  obtain ⟨αf, hαf⟩ : ∃ αf : ℕ → ℝ, αf = fun m' ↦ 2 * ((L : ℝ) ^ (2 * (K - m')) *
      ((L : ℝ) ^ 2 * α / Multiscale.layerScale L K Ω (towerCorner L N K j c₀.site) ^ 2)) :=
    ⟨_, rfl⟩
  have hαf0 : ∀ m', 0 ≤ αf m' := fun m' ↦ by simp only [hαf]; positivity
  have hplaq : ∀ m', j < m' → m' ≤ K → 0 ≤ αf m' ∧ αf m' ≤ α₀ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m')) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m' j x = c₀.site ∨
          towerIndex L N m' j x = c₀.site + Pi.single c₀.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U m') p : unitary A) : A) -
          1‖ ≤ αf m' := by
    intro m' hjm' hm'K
    refine ⟨hαf0 m', ?_, fun p hp ↦ ?_⟩
    · have hℓ0 : 0 < Multiscale.layerScale L K Ω (towerCorner L N K j c₀.site) ^ 2 :=
        pow_pos (Multiscale.layerScale_pos (NeZero.pos L) _) 2
      have hle : (L : ℝ) ^ (2 * (K - m')) ≤
          Multiscale.layerScale L K Ω (towerCorner L N K j c₀.site) ^ 2 := by
        change (L : ℝ) ^ (2 * (K - m')) ≤
          ((L : ℝ) ^ Multiscale.layer K Ω (towerCorner L N K j c₀.site)) ^ 2
        rw [← pow_mul]
        exact pow_le_pow_right₀ hL1 (by omega)
      have ha2 : (0 : ℝ) ≤ (L : ℝ) ^ 2 * α := by positivity
      have h := mul_le_mul_of_nonneg_right ((div_le_one hℓ0).2 hle) ha2
      rw [hαf]
      calc 2 * ((L : ℝ) ^ (2 * (K - m')) * ((L : ℝ) ^ 2 * α /
            Multiscale.layerScale L K Ω (towerCorner L N K j c₀.site) ^ 2))
          = 2 * ((L : ℝ) ^ (2 * (K - m')) /
            Multiscale.layerScale L K Ω (towerCorner L N K j c₀.site) ^ 2 *
              ((L : ℝ) ^ 2 * α)) := by ring
        _ ≤ 2 * (1 * ((L : ℝ) ^ 2 * α)) := mul_le_mul_of_nonneg_left h zero_le_two
        _ ≤ α₀ := by rw [one_mul]; exact hα₀
    · rw [hαf]
      exact norm_plaquetteHolonomy_levelFieldN_sub_one_le_of_mem_domainRegularSet hL hN' hΩ h0
        hϱB hα hκ hYr hU c₀ hj hjm'.le hm'K p hp
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, P = fun m' ↦ ∏ l ∈ Finset.Ico m' K,
      ((L : ℝ) + 2 * Fintype.card ι * (C₁' * αf (l + 1))) := ⟨_, rfl⟩
  have hP0 : ∀ m', 0 ≤ P m' := fun m' ↦ by
    simp only [hP]
    exact Finset.prod_nonneg fun l _ ↦ by have := hαf0 (l + 1); positivity
  have hΛ : ∀ m', j ≤ m' → P m' ≤ (L : ℝ) ^ (K - m') * Γ := by
    intro m' hm'
    simp only [hP, hαf]
    exact (prod_Ico_add_mul_two_mul_pow_mul_div_sq_le (x := (L : ℝ))
      (J := Multiscale.layer K Ω (towerCorner L N K j c₀.site)) (by exact_mod_cast hL) hd0 hC
      (by positivity) le_rfl (by omega)).trans (mul_le_mul_of_nonneg_left hΓ (by positivity))
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = θ * ((L : ℝ) ^ (K - j))⁻¹ := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  have heθ : e ≤ θ := by
    rw [he]
    exact mul_le_of_le_one_right hθ (inv_le_one_of_one_le₀ (one_le_pow₀ hL1))
  have hPj : ∀ m', j ≤ m' → P m' * e ≤ Γ * θ := by
    intro m' hm'
    have h2 : P m' ≤ (L : ℝ) ^ (K - j) * Γ := (hΛ m' hm').trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) hΓ0.le)
    calc P m' * e ≤ (L : ℝ) ^ (K - j) * Γ * e := mul_le_mul_of_nonneg_right h2 he0
      _ = ((L : ℝ) ^ (K - j) * ((L : ℝ) ^ (K - j))⁻¹) * (Γ * θ) := by rw [he]; ring
      _ = Γ * θ := by rw [mul_inv_cancel₀ hLj.ne', one_mul]
  have hexp : ∀ Q : ℝ, 0 ≤ Q * e → 2 * (Q * e) ≤ 1 →
      Real.exp (2 * Q * e) - 1 ≤ 4 * (Q * e) := by
    intro Q h0' h1'
    rw [mul_assoc]
    have h0'' : 0 ≤ 2 * (Q * e) := by linarith only [h0']
    have hb := Real.abs_exp_sub_one_le (x := 2 * (Q * e)) (by rw [abs_of_nonneg h0'']; exact h1')
    rw [abs_of_nonneg h0'', abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp h0''))] at hb
    linarith only [hb]
  have hPj1 := hPj (j + 1) (by omega)
  have hE1 : Real.exp (2 * P (j + 1) * e) - 1 ≤ 4 * (Γ * θ) :=
    (hexp (P (j + 1)) (mul_nonneg (hP0 _) he0) (by linarith only [hPj1, hθ1])).trans
      (by linarith only [hPj1])
  -- the loops on the cone
  have hloop : ∀ i, j ≤ i → i < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ((towerIndex L N i j c'.site = c₀.site ∨
          towerIndex L N i j c'.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c₀.site ∨
          towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) c'.site)
        (blockLoopWord L c'.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
          8 * (Fintype.card ι + 1) ^ 2 * ((L : ℝ) ^ 2 * α) :=
    fun i hji hiK c' hc' t ht ↦ norm_pathHolonomy_blockLoopWord_sub_one_le_of_mem_domainRegularSet
      hL hN' hΩ h0 hϱ hα hκ hYr hU c₀ hj hji hiK c' hc' ht
  have hN0 : (0 : ℝ) ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := Nat.cast_nonneg _
  have hloops : ∀ i, j ≤ i → i < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ((towerIndex L N i j c'.site = c₀.site ∨
          towerIndex L N i j c'.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c₀.site ∨
          towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) c'.site)
        (blockLoopWord L c'.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ +
          ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * (Real.exp (2 * P (j + 1) * e) - 1) < ρ := by
    intro i hji hiK c' hc' t ht
    have h1 := hloop i hji hiK c' hc' t ht
    have h2 := mul_le_mul_of_nonneg_left hE1 hN0
    have h3 : ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * (4 * (Γ * θ)) =
        8 * ((Fintype.card ι + 1) * L) * (Γ * θ) := by push_cast; ring
    linarith only [h1, h2, h3, hαρ, hθρ]
  have hε : ((Fintype.card ι * L : ℕ) : ℝ) * (Real.exp (2 * P (j + 1) * e) - 1) < ρ := by
    have h2 := mul_le_mul_of_nonneg_left hE1 (Nat.cast_nonneg (Fintype.card ι * L))
    have h3 : ((Fintype.card ι * L : ℕ) : ℝ) * (4 * (Γ * θ)) ≤
        8 * ((Fintype.card ι + 1) * L) * (Γ * θ) := by
      have h4 : 0 ≤ (Fintype.card ι : ℝ) * L * (Γ * θ) := by positivity
      have h5 : 0 ≤ (L : ℝ) * (Γ * θ) := by positivity
      push_cast
      linarith only [h4, h5]
    linarith only [h2, h3, hθρ, hρ]
  -- the cone theorem
  have h1 : 8 * (8 * B / r ^ 2) * P j * e ≤ (L : ℝ) ^ 2 := by
    have hK₂ : 0 ≤ 8 * (8 * B / r ^ 2) := by positivity
    calc 8 * (8 * B / r ^ 2) * P j * e = 8 * (8 * B / r ^ 2) * (P j * e) := by ring
      _ ≤ 8 * (8 * B / r ^ 2) * (Γ * θ) := mul_le_mul_of_nonneg_left (hPj j le_rfl) hK₂
      _ ≤ (L : ℝ) ^ 2 := hθB
  have h2 : 2 * P (j + 1) * e ≤ r / 4 := by
    calc 2 * P (j + 1) * e = 2 * (P (j + 1) * e) := by ring
      _ ≤ 2 * (Γ * θ) := mul_le_mul_of_nonneg_left hPj1 zero_le_two
      _ ≤ r / 4 := hθr
  have hb : ‖((towerNewAverage contourFamily U (twistField U Y) m c : unitary A) : A) -
      levelFieldN A L N K U m c‖ ≤ Real.exp (2 * P m * e) - 1 := by
    rw [hP]
    exact hS.norm_coe_towerNewAverage_twistField_sub_le_of_cone isContourChoice_contourFamily hC
      hL hN U Y c₀ (hS'.towerNewAverageUnits_toUnits_apply_of_cone hN U hρ harg c₀
        fun i hji hiK c' hc' t ht ↦
          (hloop i hji hiK c' hc' t ht).trans_lt (by linarith only [hαρ, hρ]))
      αf hplaq hρ₁ he0
      (fun l h₁ h₂ ↦ ⟨(hY l h₁ h₂).trans_eq he.symm,
        ((hY l h₁ h₂).trans_eq he.symm).trans_lt (heθ.trans_lt hθρ₁)⟩)
      (by rw [hP] at h1; exact h1) (by rw [hP] at h2; exact h2) harg
      (by rw [hP] at hloops; exact hloops) (by rw [hP] at hε; exact hε) hjm hmK c hc
  -- the rate `L^{-(m-j)}`
  have hsplit : (L : ℝ) ^ (K - j) = (L : ℝ) ^ (K - m) * (L : ℝ) ^ (m - j) := by
    rw [← pow_add]
    congr 1
    omega
  have hPm : P m * e ≤ Γ * θ * ((L : ℝ) ^ (m - j))⁻¹ :=
    calc P m * e ≤ (L : ℝ) ^ (K - m) * Γ * e := mul_le_mul_of_nonneg_right (hΛ m hjm) he0
      _ = ((L : ℝ) ^ (K - m) * ((L : ℝ) ^ (K - m))⁻¹) * (Γ * θ * ((L : ℝ) ^ (m - j))⁻¹) := by
        rw [he, hsplit, mul_inv]
        ring
      _ = Γ * θ * ((L : ℝ) ^ (m - j))⁻¹ := by
        rw [mul_inv_cancel₀ (pow_pos hL0 _).ne', one_mul]
  have hPjm := hPj m hjm
  calc _ ≤ Real.exp (2 * P m * e) - 1 := hb
    _ ≤ 4 * (P m * e) :=
        hexp (P m) (mul_nonneg (hP0 _) he0) (by linarith only [hPjm, hθ1])
    _ ≤ 4 * (Γ * θ * ((L : ℝ) ^ (m - j))⁻¹) := mul_le_mul_of_nonneg_left hPm zero_le_four
    _ = 4 * (Γ * θ) * ((L : ℝ) ^ (m - j))⁻¹ := by ring

variable (A) in
/-- **The new averages of a weighted twist on the backward cones of the class, with constants
fixed before the volume** (CMP 99 (1985), 75, (1.140), (1.143), (1.145); CMP 98 (127)–(131)): for
`2 ≤ L` and finite-dimensional `A` there are `ν`, `α₁ > 0`, `θ₀ > 0` and `C ≥ 0` such that, on
every torus `N ≥ ν` and depth `K`, for a domain sequence with `Ω₀` the whole torus and the
separation of the cone loops, a class member `U` at a constant plaquette threshold `α ≤ α₁`, a
link `c₀` of level `j ≥ K - j(z₀)` and a twist within `θ L^{-(K-j)}` on its fine cone, `θ ≤ θ₀`,
the new averages of level `m ∈ [j, K]` on the cone move by at most `C θ L^{-(m-j)}`. WEAKER THAN
THE PRINT in the constant: `C = 4 Γ` depends on `d`, `L` and `A` (the print's (1.143) has `2`). -/
theorem exists_norm_coe_towerNewAverage_twistField_sub_le_of_mem_domainRegularSet
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ α₁ > 0, ∃ θ₀ > 0, ∃ C ≥ 0, ∀ (N K : ℕ) [NeZero N], ν ≤ N →
      ∀ {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      IsDomainSequence L N K M ϱ Ω → Ω 0 = Finset.univ →
      2 * (((Fintype.card ι : ℝ) + 1) * (3 * (Fintype.card ι + 1) + 5 * L + 2)) * L ≤ ϱ →
      ∀ {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) →
        LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {α : ℝ}, 0 ≤ α → α ≤ α₁ →
      ∀ {εl : ℕ → ℝ} {Yr : Set (ι → ZMod (towerSize L N K))},
      (Ω 0 : Set (ι → ZMod (towerSize L N K))) ⊆ Yr →
      ∀ {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A},
      U ∈ domainRegularSet (Pi.single · 1) S L (fun _ ↦ α) εl Ω K Yr →
      ∀ (j : ℕ) (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι),
      K - Multiscale.layer K Ω (towerCorner L N K j c₀.site) ≤ j →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ θ₀ → ∀ Y : FineField ι A L N K,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        ‖(Y l : A)‖ ≤ θ * ((L : ℝ) ^ (K - j))⁻¹) →
      ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ((towerIndex L N m j c.site = c₀.site ∨
            towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
            towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        ‖((towerNewAverage contourFamily U (twistField U Y) m c : unitary A) : A) -
          levelFieldN A L N K U m c‖ ≤ C * θ * ((L : ℝ) ^ (m - j))⁻¹ := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', HS⟩ :=
    isStepChartAtPlaquette_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨r', -, B', -, r₀', -, C', -, HS'⟩ := isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ₁, hρ₁, hlog⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_localLog_coe_unitary A)
  have harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A) := fun u hu ↦
    hball (u : A) (by rwa [Metric.mem_ball, dist_eq_norm]) u rfl
  have hlog' : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x := fun x hx ↦
    hlog x (by rwa [Metric.mem_ball, dist_zero_right])
  have hL2' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hLL : (0 : ℝ) < L * ((L : ℝ) ^ 2 - 1) := mul_pos hL0 (by nlinarith)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  obtain ⟨α₁, hα₁⟩ : ∃ α₁ : ℝ, α₁ = min (min (1 / (3 * (κ + 1) * (L : ℝ) ^ 2))
      (α₀ / (2 * (L : ℝ) ^ 2))) (ρ / (32 * ((Fintype.card ι : ℝ) + 1) ^ 2 * (L : ℝ) ^ 2)) :=
    ⟨_, rfl⟩
  have hα₁0 : 0 < α₁ := by
    rw [hα₁]
    exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hα₁a : α₁ ≤ 1 / (3 * (κ + 1) * (L : ℝ) ^ 2) := by
    rw [hα₁]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hα₁b : α₁ ≤ α₀ / (2 * (L : ℝ) ^ 2) := by
    rw [hα₁]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hα₁c : α₁ ≤ ρ / (32 * ((Fintype.card ι : ℝ) + 1) ^ 2 * (L : ℝ) ^ 2) := by
    rw [hα₁]; exact min_le_right _ _
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ, Γ = Real.exp (4 * Fintype.card ι * C₁' * ((L : ℝ) ^ 2 * α₁) /
      (L * ((L : ℝ) ^ 2 - 1))) := ⟨_, rfl⟩
  have hΓ0 : 0 < Γ := by rw [hΓ]; exact Real.exp_pos _
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, θ₀ = min (min (1 / (2 * Γ)) (ρ₁ / 2))
      (min ((L : ℝ) ^ 2 / ((8 * (8 * B / r ^ 2) + 1) * Γ))
        (min (r / (8 * Γ)) (ρ / (32 * ((Fintype.card ι + 1) * L) * Γ)))) := ⟨_, rfl⟩
  have hθ₀0 : 0 < θ₀ := by
    rw [hθ₀]
    exact lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨2 * (coarsePlaquetteRadius ι L + 1) + 4 + 2 * ((2 * Fintype.card ι + 3) * L + 1),
    α₁, hα₁0, θ₀, hθ₀0, 4 * Γ, by positivity, ?_⟩
  intro N K _ hN M ϱ Ω hΩ h0 hϱ S α hα hαα₁ εl Yr hYr U hU j c₀ hj θ hθ hθθ₀ Y hY m hjm hmK c hc
  have hM₀ : 2 * (coarsePlaquetteRadius ι L + 1) ≤
      L * (2 * (coarsePlaquetteRadius ι L + 1) + 4) :=
    le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  have hN₀ : 2 * (coarsePlaquetteRadius ι L + 1) + 4 ≤ N := by omega
  have hN' : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N :=
    le_trans (by omega) (Nat.le_mul_of_pos_left N (by omega))
  have hLα : (0 : ℝ) ≤ (L : ℝ) ^ 2 * α := by positivity
  have hκα : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * α) ≤ 1 / 3 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (κ + 1) * (L : ℝ) ^ 2)).1
      (hαα₁.trans hα₁a)
    rw [← hκ]
    linarith only [h, hLα]
  have hαα₀ : 2 * ((L : ℝ) ^ 2 * α) ≤ α₀ := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (L : ℝ) ^ 2)).1 (hαα₁.trans hα₁b)
    linarith only [h]
  have hαρ : 8 * (Fintype.card ι + 1) ^ 2 * ((L : ℝ) ^ 2 * α) < ρ / 2 := by
    have h := (le_div_iff₀ (by positivity :
      (0 : ℝ) < 32 * ((Fintype.card ι : ℝ) + 1) ^ 2 * (L : ℝ) ^ 2)).1 (hαα₁.trans hα₁c)
    linarith only [h, hρ]
  have hΓα : Real.exp (4 * Fintype.card ι * C₁' * ((L : ℝ) ^ 2 * α) /
      (L * ((L : ℝ) ^ 2 - 1))) ≤ Γ := by
    rw [hΓ]
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hLL.le)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hαα₁ (sq_nonneg _))
      (by positivity)
  have hΓθ : 0 ≤ Γ * θ := mul_nonneg hΓ0.le hθ
  have hθ1 : 2 * (Γ * θ) ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Γ)).1
      (hθθ₀.trans (by rw [hθ₀]; exact (min_le_left _ _).trans (min_le_left _ _)))
    linarith only [h]
  have hθρ₁ : θ < ρ₁ := by
    have h : θ ≤ ρ₁ / 2 :=
      hθθ₀.trans (by rw [hθ₀]; exact (min_le_left _ _).trans (min_le_right _ _))
    linarith only [h, hρ₁]
  have hθB : 8 * (8 * B / r ^ 2) * (Γ * θ) ≤ (L : ℝ) ^ 2 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < (8 * (8 * B / r ^ 2) + 1) * Γ)).1
      (hθθ₀.trans (by rw [hθ₀]; exact (min_le_right _ _).trans (min_le_left _ _)))
    linarith only [h, hΓθ]
  have hθr : 2 * (Γ * θ) ≤ r / 4 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * Γ)).1
      (hθθ₀.trans (by
        rw [hθ₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    linarith only [h]
  have hθρ : 8 * ((Fintype.card ι + 1) * L) * (Γ * θ) < ρ / 2 := by
    have h := (le_div_iff₀ (by positivity :
      (0 : ℝ) < 32 * ((Fintype.card ι + 1) * L) * Γ)).1
      (hθθ₀.trans (by
        rw [hθ₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    linarith only [h, hρ]
  have hb := norm_coe_towerNewAverage_twistField_sub_le_of_mem_domainRegularSet
    (HS _ hM₀ (by omega)) (HS' _ hM₀ (by omega)) hB hC₁' hL hN₀ hN' hΩ h0 hϱ hα hκα hαα₀ hYr hU
    hρ harg hαρ hlog' hΓα hθ hθ1 hθρ₁ hθB hθr hθρ c₀ hj Y hY hjm hmK c hc
  calc _ ≤ 4 * (Γ * θ) * ((L : ℝ) ^ (m - j))⁻¹ := hb
    _ = 4 * Γ * θ * ((L : ℝ) ^ (m - j))⁻¹ := by ring

end LatticeGauge

/-- info:
'LatticeGauge.prod_Ico_add_mul_two_mul_pow_mul_div_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.prod_Ico_add_mul_two_mul_pow_mul_div_sq_le

/-- info:
'LatticeGauge.norm_coe_towerNewAverage_twistField_sub_le_of_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_coe_towerNewAverage_twistField_sub_le_of_mem_domainRegularSet

/-- info:
'LatticeGauge.exists_norm_coe_towerNewAverage_twistField_sub_le_of_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_coe_towerNewAverage_twistField_sub_le_of_mem_domainRegularSet

/-- info:
'LatticeGauge.layer_towerCorner_sub_one_le_layer_of_towerIndex_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.layer_towerCorner_sub_one_le_layer_of_towerIndex_mem

/-- info:
'LatticeGauge.levelSpacing_linkLayer_le_of_towerIndex_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelSpacing_linkLayer_le_of_towerIndex_mem
