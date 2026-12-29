/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteCone
public import GibbsMeasure.Model.LatticeGauge.BlockSumStepTwist
public import GibbsMeasure.Model.LatticeGauge.TowerStepOnto

/-!
# The unitary new averages on the backward cone of a link

T. Bałaban, CMP 98 (1985) 17, (89)–(91), (127)–(131): on the backward cone of a link the carrier's
new averages `towerNewAverage F U (twistField U Y)` of a twisted unitary field are the new averages
in the units, `exp (i z_m) Ū^{K-m}(U)` with the continued chart `z_m = towerNewCoordC`, so the cone
growth of `z_m` bounds their distance to the root averages of the background.

* `coe_stepNewAverageUnits_toUnits_apply` — one step, read at the two end blocks of a link.
* `coe_towerNewAverageUnits_eq_towerNewAverage_twistField_of_cone` — the two new averages agree on
  the cone.
* `IsStepChartAtPlaquette.norm_coe_towerNewAverage_twistField_sub_le_of_cone` — weighted cone
  growth: `‖Ū^{K-m}_{new}(e^{iY} U)_c - Ū^{K-m}(U)_c‖ ≤ e^{2 Λ_m e} - 1`.
* `norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le`,
  `norm_pathHolonomy_towerNewAverage_mul_inv_sub_one_le` — loops of the root averages and relative
  contour variables from closeness of the new averages.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-- One step of the new averages of a unitary field is the step in the units at a link `c` when
the loops of the block average of `c` and the relative contour variables from the centres of the
two end blocks of `c` lie in a ball on which `log` is `i` times the argument. -/
theorem coe_stepNewAverageUnits_toUnits_apply (F : (ι → ℤ) → Finset (List (ι × Bool)))
    {L M : ℕ} {r : ℝ}
    (hr : ∀ u : unitary A, ‖(u : A) - 1‖ < r →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
    (hloops : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r)
    (hrel : ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) →
      ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) -
          1‖ < r) :
    (stepNewAverageUnits F L M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V) c : A) =
      (stepNewAverage F L M V₀ V c : A) := by
  have hθ (z : ι → ZMod M) (hz : z = c.site ∨ z = c.target (Pi.single · 1)) :
      I • (stepNewGauge F L M V₀ V z : A) =
        relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z) := by
    set S : A := contourAverage F L fun _ Γ ↦ (Unitary.argSelfAdjoint
      (pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹) : A) with hS
    have hR : relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z) = I • S := by
      rw [hS, ← contourAverage_smul_complex]
      unfold relativeLogAverage contourAverage
      refine Finset.sum_congr rfl fun n hn ↦ congrArg _ (Finset.sum_congr rfl fun Γ hΓ ↦ ?_)
      exact congrArg _ (hr _ (hrel z hz n hn Γ hΓ))
    have hs : S ∈ selfAdjoint A :=
      contourAverage_mem_selfAdjoint fun _ _ ↦ (Unitary.argSelfAdjoint _).2
    have e₁ : -(I • relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z)) = S := by
      rw [hR, smul_smul, I_mul_I, neg_one_smul, neg_neg]
    rw [hR, stepNewGauge, e₁]
    exact congrArg (I • ·) (congrArg Subtype.val (selfAdjointPartL_coe (A := A) ⟨S, hs⟩))
  rw [coe_stepNewAverage_apply]
  simp only [stepNewAverageUnits, Units.val_mul, coe_expUnit, relativeLogAverageUnits_toUnits]
  rw [coe_unitBlockAverage_toUnits _ hr L V _ _ hloops, smul_neg, hθ _ (Or.inl rfl),
    hθ _ (Or.inr rfl)]
  rfl

/-- On the backward cone of a link `c₀` of level `j` the carrier's new averages of the twisted field
`twistField U Y` are the new averages in the units of `exp (i Y) U`, when on the cone of every
level `m ∈ (j, K]` the latter are within `ε` of the root averages of `U`, the loops of the root
averages are within `ρ - 2 (d + 1) L ε` of `1` and `d L ε < ρ`, `ρ` a ball on which `log` is `i`
times the argument (CMP 98 (89)–(91)). -/
theorem coe_towerNewAverageUnits_eq_towerNewAverage_twistField_of_cone
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) {L M₀ : ℕ} [NeZero L]
    {r B α₀ C₁' : ℝ}
    (hS : IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (A := A) F L) r B α₀ C₁')
    {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Y : FineField ι A L N K)
    {ρ ε : ℝ} (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) (hε0 : 0 ≤ ε)
    {j : ℕ} (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hclose : ∀ m, j < m → m ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j l.site = c₀.site ∨
          towerIndex L N m j l.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N m j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      ‖(towerNewAverageUnits F U (expField (fun l ↦ (Y l : A)) * (Unitary.toUnits ∘ U)) m l :
        A) - levelFieldN A L N K U m l‖ ≤ ε)
    (hloops : ∀ i, j ≤ i → i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ((towerIndex L N i j c.site = c₀.site ∨
          towerIndex L N i j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ +
          ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * ε < ρ)
    (hε : ((Fintype.card ι * L : ℕ) : ℝ) * ε < ρ) :
    ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      (towerNewAverageUnits F U (expField (fun l ↦ (Y l : A)) * (Unitary.toUnits ∘ U)) m c :
        A) = (towerNewAverage F U (twistField U Y) m c : A) := by
  intro m hjm hmK
  revert hjm
  induction hmK using Nat.decreasingInduction with
  | self =>
    intro _ c _
    rw [towerNewAverageUnits_self, towerNewAverage_of_le F U _ le_rfl, levelFieldN_self]
    simp [twistField, selfAdjoint.expUnitary_coe]
  | of_succ m hmK ih =>
    intro hjm c hc
    have hM : M₀ ≤ towerSize L N m := hN.trans (by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
    have hcone (l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι)
        (hl : (torusBlockIndex L (towerSize L N m) l.site = c.site ∨
            torusBlockIndex L (towerSize L N m) l.site = c.site + Pi.single c.dir 1) ∧
          (torusBlockIndex L (towerSize L N m) (l.site + Pi.single l.dir 1) = c.site ∨
            torusBlockIndex L (towerSize L N m) (l.site + Pi.single l.dir 1) =
              c.site + Pi.single c.dir 1)) :
        (towerIndex L N (m + 1) j l.site = c₀.site ∨
            towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
            towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) =
              c₀.site + Pi.single c₀.dir 1) :=
      ⟨towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc hl.1,
        towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc hl.2⟩
    have hlink (l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι)
        (hl : (torusBlockIndex L (towerSize L N m) l.site = c.site ∨
            torusBlockIndex L (towerSize L N m) l.site = c.site + Pi.single c.dir 1) ∧
          (torusBlockIndex L (towerSize L N m) (l.site + Pi.single l.dir 1) = c.site ∨
            torusBlockIndex L (towerSize L N m) (l.site + Pi.single l.dir 1) =
              c.site + Pi.single c.dir 1)) :
        ‖((towerNewAverage F U (twistField U Y) (m + 1) l : unitary A) : A) -
          levelFieldN A L N K U (m + 1) l‖ ≤ ε := by
      rw [← ih (by omega) l (hcone l hl)]
      exact hclose (m + 1) (by omega) hmK l (hcone l hl)
    have hloop' : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1)
        (towerNewAverage F U (twistField U Y) (m + 1))
        (torusBlockCenter L (towerSize L N m) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ := by
      intro t ht
      have hp := norm_coe_pathHolonomy_sub_le_of_pathLinks (Pi.single · 1)
        (V₀ := levelFieldN A L N K U (m + 1)) (V₁ := towerNewAverage F U (twistField U Y) (m + 1))
        (x := torusBlockCenter L (towerSize L N m) c.site)
        (w := blockLoopWord L c.dir t.2.1 t.2.2) (β := ε) fun l hl ↦ hlink l (by
          have h := torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          exact h)
      have hlen := length_blockLoopWord_le_of_mem ht c.dir
      have hlen' : ((blockLoopWord L c.dir t.2.1 t.2.2).length : ℝ) ≤
          ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by exact_mod_cast hlen
      have h1 := hp.trans (mul_le_mul_of_nonneg_right hlen' hε0)
      have h2 := hloops m hjm hmK c hc t ht
      have h3 := norm_sub_le_norm_sub_add_norm_sub
        ((pathHolonomy (Pi.single · 1) (towerNewAverage F U (twistField U Y) (m + 1))
          (torusBlockCenter L (towerSize L N m) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A)
        ((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (m + 1))
          (torusBlockCenter L (towerSize L N m) c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) 1
      linarith
    have hrel' : ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) →
        ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ‖((pathHolonomy (Pi.single · 1) (towerNewAverage F U (twistField U Y) (m + 1))
            (torusBlockCenter L (towerSize L N m) z) Γ *
          (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (m + 1))
            (torusBlockCenter L (towerSize L N m) z) Γ)⁻¹ : unitary A) : A) - 1‖ < ρ := by
      intro z hz n hn Γ hΓ
      have hΓ' := (hF n).2 hΓ
      rw [← CStarRing.norm_coe_unitary_sub]
      have hp := norm_coe_pathHolonomy_sub_le_of_pathLinks (Pi.single · 1)
        (V₀ := levelFieldN A L N K U (m + 1)) (V₁ := towerNewAverage F U (twistField U Y) (m + 1))
        (x := torusBlockCenter L (towerSize L N m) z) (w := Γ) (β := ε) fun l hl ↦ hlink l (by
          obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hΓ'
          obtain ⟨h1, h2⟩ := torusBlockIndex_of_mem_pathLinks_axialWord ho z
            (mem_blockOffsets.1 hn) hl
          rcases hz with rfl | rfl
          · exact ⟨Or.inl h1, Or.inl h2⟩
          · exact ⟨Or.inr h1, Or.inr h2⟩)
      have hlen : (Γ.length : ℝ) ≤ ((Fintype.card ι * L : ℕ) : ℝ) := by
        exact_mod_cast length_le_of_mem_contourFamily hn hΓ'
      exact (hp.trans (mul_le_mul_of_nonneg_right hlen hε0)).trans_lt hε
    rw [towerNewAverage_of_lt F U _ hmK,
      ← coe_stepNewAverageUnits_toUnits_apply F harg _ _ c hloop' hrel',
      towerNewAverageUnits_of_lt F U _ hmK]
    refine congrArg Units.val (hS.congr (towerSize L N m) hM _ _ _ _ c fun l hl ↦
      ⟨rfl, Units.ext ?_⟩)
    exact ih (by omega) l (hcone l (LargeField.mem_doubleBlockLinks.1 hl))

/-- **The new averages in the units are close to the root averages on the backward cone** (CMP 98
(127)–(131)): under the premises of the cone growth `norm_towerNewCoordC_apply_le_of_cone`, at every
link `c` of the cone of level `m ∈ [j, K]`,
`‖Ū^{K-m}_{new}(e^{iZ} U)_c - Ū^{K-m}(U)_c‖ ≤ e^{2 Λ_m e} - 1`,
`Λ_m = ∏_{m ≤ l < K} (L + 2 d C₁′ α_{l+1})`. -/
theorem IsStepChartAtPlaquette.norm_coe_towerNewAverageUnits_sub_le_of_cone
    {F : (ι → ℤ) → Finset (List (ι × Bool))} {L M₀ : ℕ} [NeZero L] {r B α₀ C₁' : ℝ}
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
      (∏ l ∈ Finset.Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
        (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Finset.Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) *
      e ≤ r / 4)
    {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (hc : (towerIndex L N m j c.site = c₀.site ∨
        towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) :
    ‖(towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) -
      levelFieldN A L N K U m c‖ ≤
        Real.exp (2 * (∏ l ∈ Finset.Ico m K,
          ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) - 1 := by
  have g := hS.norm_towerNewCoordC_apply_le_of_cone hC hL hN U c₀ h0 α hα hρ₁ Z he0 hZ h1 h2
    hjm hmK c hc
  obtain ⟨x, hx⟩ : ∃ x : A, x =
      (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) *
        (((levelFieldN A L N K U m c)⁻¹ : unitary A) : A) := ⟨_, rfl⟩
  have hz : I • towerNewCoordC F U m Z c = localLog ℂ A x := by
    rw [hx]
    simp only [towerNewCoordC, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
  have hxe : x = exp (I • towerNewCoordC F U m Z c) := by
    rw [hz, hx]
    exact g.2.1.symm
  have hdiff : (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) m c : A) -
      (levelFieldN A L N K U m c : A) = (x - 1) * (levelFieldN A L N K U m c : A) := by
    rw [sub_mul, one_mul, hx, mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel,
      OneMemClass.coe_one, mul_one]
  rw [hdiff, CStarRing.norm_mul_coe_unitary, hxe]
  refine (NormedSpace.norm_exp_sub_one_le _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul]
  exact sub_le_sub_right (Real.exp_le_exp.2 g.2.2.2) 1

/-- **Weighted cone growth of the unitary new averages** (CMP 98 (127)–(131), (89)–(91)): under the
premises of the cone growth at a link `c₀` of level `j`, a ball `ρ` on which `log` is `i` times the
argument, the loops of the root averages on the cone within `ρ - 2 (d + 1) L ε` of `1` and
`d L ε < ρ`, `ε = e^{2 Λ_{j+1} e} - 1`, the carrier's new averages of `twistField U Y` satisfy
`‖Ū^{K-m}_{new}(e^{iY} U)_c - Ū^{K-m}(U)_c‖ ≤ e^{2 Λ_m e} - 1` at every link `c` of the cone of
level `m ∈ [j, K]`, `Λ_m = ∏_{m ≤ l < K} (L + 2 d C₁′ α_{l+1})`. -/
theorem IsStepChartAtPlaquette.norm_coe_towerNewAverage_twistField_sub_le_of_cone
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) {L M₀ : ℕ} [NeZero L]
    {r B α₀ C₁' : ℝ}
    (hS : IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (A := A) F L) r B α₀ C₁')
    (hC : 0 ≤ C₁') (hL : 2 ≤ L) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Y : FineField ι A L N K) {j : ℕ}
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
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {e : ℝ} (he0 : 0 ≤ e)
    (hY : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      ‖(Y l : A)‖ ≤ e ∧ ‖(Y l : A)‖ < ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Finset.Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
        (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Finset.Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) *
      e ≤ r / 4)
    {ρ : ℝ} (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (hloops : ∀ i, j ≤ i → i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ((towerIndex L N i j c.site = c₀.site ∨
          towerIndex L N i j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ +
          ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * (Real.exp (2 * (∏ l ∈ Finset.Ico (j + 1) K,
            ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) - 1) < ρ)
    (hε : ((Fintype.card ι * L : ℕ) : ℝ) * (Real.exp (2 * (∏ l ∈ Finset.Ico (j + 1) K,
      ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) - 1) < ρ)
    {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (hc : (towerIndex L N m j c.site = c₀.site ∨
        towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) :
    ‖((towerNewAverage F U (twistField U Y) m c : unitary A) : A) - levelFieldN A L N K U m c‖ ≤
      Real.exp (2 * (∏ l ∈ Finset.Ico m K,
        ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) - 1 := by
  have hf (i : ℕ) (hi : i ∈ Finset.Ico (j + 1) K) :
      1 ≤ (L : ℝ) + 2 * Fintype.card ι * (C₁' * α (i + 1)) := by
    have hi' := Finset.mem_Ico.1 hi
    have hα0 := (hα (i + 1) (by omega) (by omega)).1
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    have : 0 ≤ 2 * (Fintype.card ι : ℝ) * (C₁' * α (i + 1)) :=
      mul_nonneg (by positivity) (mul_nonneg hC hα0)
    linarith
  have hP1 : 1 ≤ ∏ l ∈ Finset.Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) :=
    Finset.one_le_prod₀ hf
  have hε0 : 0 ≤ Real.exp (2 * (∏ l ∈ Finset.Ico (j + 1) K,
      ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) - 1 :=
    sub_nonneg.2 (Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two (zero_le_one.trans hP1)) he0))
  have hclose (m' : ℕ) (hjm' : j < m') (hm'K : m' ≤ K)
      (l : LatticeLink (ι → ZMod (towerSize L N m')) ι)
      (hl : (towerIndex L N m' j l.site = c₀.site ∨
          towerIndex L N m' j l.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m' j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N m' j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1)) :
      ‖(towerNewAverageUnits F U (expField (fun l ↦ (Y l : A)) * (Unitary.toUnits ∘ U)) m' l :
        A) - levelFieldN A L N K U m' l‖ ≤ Real.exp (2 * (∏ l ∈ Finset.Ico (j + 1) K,
          ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e) - 1 := by
    have hb := hS.norm_coe_towerNewAverageUnits_sub_le_of_cone hC hL hN U c₀ h0 α hα hρ₁
      (fun l ↦ (Y l : A)) he0 hY h1 h2 hjm'.le hm'K l hl
    have hsub : Finset.Ico m' K ⊆ Finset.Ico (j + 1) K := Finset.Ico_subset_Ico_left hjm'
    have hmono : ∏ l ∈ Finset.Ico m' K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) ≤
        ∏ l ∈ Finset.Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) :=
      Finset.prod_le_prod_of_subset_of_one_le₀ hsub
        (fun i hi ↦ (zero_le_one.trans (hf i (hsub hi))))
        (fun i hi _ ↦ hf i hi)
    refine hb.trans (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono zero_le_two) he0
  have key := coe_towerNewAverageUnits_eq_towerNewAverage_twistField_of_cone hF hS hN U Y harg
    hε0 c₀ hclose hloops hε m hjm hmK c hc
  rw [← key]
  exact hS.norm_coe_towerNewAverageUnits_sub_le_of_cone hC hL hN U c₀ h0 α hα hρ₁
    (fun l ↦ (Y l : A)) he0 hY h1 h2 hjm hmK c hc

/-- The loops of the root averages of a field `W` are conjugate to those of its new averages at the
background `U`, so they are within `2 (d + 1) L ε` of the loops of the root averages of `U` when
the new averages are within `ε` of the latter on the double block (CMP 98 (89)–(91)). -/
theorem norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {L N K : ℕ} [NeZero L] [NeZero N]
    (U W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (ht : t ∈ loopIndex L) {ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hclose : ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N i) c,
      ‖((towerNewAverage F U W (i + 1) l : unitary A) : A) - levelFieldN A L N K U (i + 1) l‖ ≤
        ε) :
    ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K W (i + 1))
        (torusBlockCenter L (towerSize L N i) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
          unitary A) : A) - 1‖ ≤
      ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
          unitary A) : A) - 1‖ + ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * ε := by
  have e := norm_pathHolonomy_blockLoopWord_gaugeTransform_sub_one
    (towerNewNormalizer F U W (i + 1))⁻¹ (levelFieldN A L N K W (i + 1))
    (torusBlockCenter L (towerSize L N i) c.site) c.dir ht
  rw [← towerNewAverage_eq_gaugeTransform] at e
  rw [← e]
  have hp := norm_coe_pathHolonomy_sub_le_of_pathLinks (Pi.single · 1)
    (V₀ := levelFieldN A L N K U (i + 1)) (V₁ := towerNewAverage F U W (i + 1))
    (x := torusBlockCenter L (towerSize L N i) c.site)
    (w := blockLoopWord L c.dir t.2.1 t.2.2) (β := ε) fun l hl ↦ hclose l (by
      have h := torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      exact LargeField.mem_doubleBlockLinks.2 h)
  have hlen : ((blockLoopWord L c.dir t.2.1 t.2.2).length : ℝ) ≤
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
    exact_mod_cast length_blockLoopWord_le_of_mem ht c.dir
  have h1 := hp.trans (mul_le_mul_of_nonneg_right hlen hε0)
  have h3 := norm_sub_le_norm_sub_add_norm_sub
    ((pathHolonomy (Pi.single · 1) (towerNewAverage F U W (i + 1))
      (torusBlockCenter L (towerSize L N i) c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A)
    ((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
      (torusBlockCenter L (towerSize L N i) c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) 1
  linarith

/-- The relative contour variables of the new averages from the centre of a block are within
`d L ε` of `1` when the new averages are within `ε` of the root averages of the background on the
links of the block (CMP 98 (105)). -/
theorem norm_pathHolonomy_towerNewAverage_mul_inv_sub_one_le
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) {L N K : ℕ} [NeZero L]
    [NeZero N] (U W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}
    (z : ι → ZMod (towerSize L N i)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hclose : ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      torusBlockIndex L (towerSize L N i) l.site = z →
      torusBlockIndex L (towerSize L N i) (l.site + Pi.single l.dir 1) = z →
      ‖((towerNewAverage F U W (i + 1) l : unitary A) : A) - levelFieldN A L N K U (i + 1) l‖ ≤
        ε)
    {q : ι → ℤ} (hq : q ∈ blockOffsets L) {Γ : List (ι × Bool)} (hΓ : Γ ∈ F q) :
    ‖((pathHolonomy (Pi.single · 1) (towerNewAverage F U W (i + 1))
        (torusBlockCenter L (towerSize L N i) z) Γ *
      (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) z) Γ)⁻¹ : unitary A) : A) - 1‖ ≤
      ((Fintype.card ι * L : ℕ) : ℝ) * ε := by
  have hΓ' := (hF q).2 hΓ
  rw [← CStarRing.norm_coe_unitary_sub]
  have hp := norm_coe_pathHolonomy_sub_le_of_pathLinks (Pi.single · 1)
    (V₀ := levelFieldN A L N K U (i + 1)) (V₁ := towerNewAverage F U W (i + 1))
    (x := torusBlockCenter L (towerSize L N i) z) (w := Γ) (β := ε) fun l hl ↦ by
      obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hΓ'
      obtain ⟨h1, h2⟩ := torusBlockIndex_of_mem_pathLinks_axialWord ho z
        (mem_blockOffsets.1 hq) hl
      exact hclose l h1 h2
  have hlen : (Γ.length : ℝ) ≤ ((Fintype.card ι * L : ℕ) : ℝ) := by
    exact_mod_cast length_le_of_mem_contourFamily hq hΓ'
  exact hp.trans (mul_le_mul_of_nonneg_right hlen hε0)

end LatticeGauge

/-- info:
'LatticeGauge.coe_stepNewAverageUnits_toUnits_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.coe_stepNewAverageUnits_toUnits_apply

/-- info:
'LatticeGauge.coe_towerNewAverageUnits_eq_towerNewAverage_twistField_of_cone'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.coe_towerNewAverageUnits_eq_towerNewAverage_twistField_of_cone

/-- info:
'LatticeGauge.IsStepChartAtPlaquette.norm_coe_towerNewAverageUnits_sub_le_of_cone'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsStepChartAtPlaquette.norm_coe_towerNewAverageUnits_sub_le_of_cone

/-- info:
'LatticeGauge.IsStepChartAtPlaquette.norm_coe_towerNewAverage_twistField_sub_le_of_cone'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsStepChartAtPlaquette.norm_coe_towerNewAverage_twistField_sub_le_of_cone

/-- info:
'LatticeGauge.norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le

/-- info:
'LatticeGauge.norm_pathHolonomy_towerNewAverage_mul_inv_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_pathHolonomy_towerNewAverage_mul_inv_sub_one_le
