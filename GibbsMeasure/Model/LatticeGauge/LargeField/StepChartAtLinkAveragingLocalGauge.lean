/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtLinkAveragingLocal
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexLocalGauge
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexCurlBallLogs
public import GibbsMeasure.Model.LatticeGauge.CovariantStep

/-!
# CMP 98 Proposition 5, one row, at a background gauge equivalent on its cone to a link-small field

AT BACKGROUNDS THAT ARE GAUGE EQUIVALENT, ON THE BACKWARD CONE OF THE ROW, TO A LINK-SMALL FIELD:
the print's regular backgrounds (CMP 99b (3.35)) are of this kind on each cube; the supply of the
gauge from (3.35) is owed. T. Bałaban, CMP 98 (1985) 17, §D, Proposition 5, (149), (153)–(157)
(extract D l.329–379), used as CMP 102 (1985) 277 (72) (extract C l.195); CMP 99 (1985) 389,
(3.33)–(3.35) (PDF p. 396) and Corollary 3.6 (extract B l.383–387), where the operators localized
in one cube `□` at a regular background are those of `U^u = e^{iηA}` for the gauge `u` of that
cube. Here one unitary gauge `g` per row `(j, c)`, on the backward cone of `c` (the fine links whose
two end points have their sites of level `j` in `{c₋, c₊}`), with `U^g = V` there and `V`
link-small on the cone as in `IsStepChartAt.norm_fderiv_sub_towerNewCoordC_row_le_of_local`. The
chart of the row transforms by `Ad(g_j(c₋))` (`towerNewCoordC_eq_unitaryConj_of_eqOn`) wherever the
logarithms it reads lie in a ball of conjugation covariance of `log`; at a field small on the cone
of a link-small `V` those reads are within `e^{2·2(d+1)L(a + r₀)} − 1` of `1`, `a` a bound of the
charts of the levels of the cone. The transport is made in the fields on the links of the cone,
where `Ad(g)` keeps every `‖Z l‖`; it is not an isometry of the layered norm (the curl part).

* `IsStepChartAt.towerNewCoordC_logs_of_cone` — the reads at a field link-small on the cone.
* `IsStepChartAt.towerNewCoordC_eq_unitaryConj_of_cone` — the chart of the row through the gauge.
* `IsStepChartAt.norm_fderiv_sub_towerNewCoordC_row_le_of_localGauge` — the row bound.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

namespace IsStepChartAt

variable {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B r₀ C₁' : ℝ}

/-- **The logarithms read by the chart of a row at a field link-small on its cone are near `1`**
(AT BACKGROUNDS THAT ARE GAUGE EQUIVALENT, ON THE BACKWARD CONE OF THE ROW, TO A LINK-SMALL FIELD:
the print's regular backgrounds (CMP 99b (3.35)) are of this kind on each cube; the supply of the
gauge from (3.35) is owed — here the link-small field `V` itself). CMP 98 (63), (89)–(91), (105),
(150); CMP 99 (1985) 75 (CMP 99a), (1.17)–(1.18), (1.23), the remark after (1.26). WEAKER THAN THE
PRINT: the premises of `norm_towerNewCoordC_apply_le_of_cone_of_local` (the level backgrounds
`exp (i Y_m)` link-small at the links of the cone, `h0`, the plaquettes of the cone within `α_m`;
the print: (3.35) on cubes) and a contour choice. Under them, with `a` a bound of `2 Λ_m e` for
every `m ∈ [j, K]`, every loop of a block average and every relative contour variable read by one
step of the new averages of `exp (i Z) V` on a link of the cone of a level `i ∈ [j, K)`, and the
quotient `Ū^{K-j}_{new} Ū^{K-j}(V)⁻¹` at `c₀`, are within `ρ` of `1` whenever
`e^{2·2(d+1)L(a + r₀)} − 1 < ρ`: the hypotheses `hsmall`, `hq` of
`towerNewCoordC_eq_unitaryConj_of_eqOn` on the two end blocks of `c₀`. Each read link of a level
`m > j` is `exp (i z_m) exp (i Y_m)` with `‖z_m‖ ≤ a`, `‖Y_m‖ ≤ r₀`; a loop has at most
`2 (d + 1) L` steps and a contour at most `d L`. -/
theorem towerNewCoordC_logs_of_cone
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L) (hF : IsContourChoice F) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ} (hj : j ≤ K)
    (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (h0 : ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      towerNewAverageUnits F V (Unitary.toUnits ∘ V) m c =
        Unitary.toUnits (levelFieldN A L N K V m c))
    (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ)
    (hY : ∀ m, j < m → m ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j l.site = c₀.site ∨
          towerIndex L N m j l.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N m j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      Unitary.toUnits (levelFieldN A L N K V m l) = expField (Y m) l ∧
        star (Y m l) = Y m l ∧ ‖Y m l‖ ≤ r₀)
    (hα : ∀ m, j < m → m ≤ K → 0 ≤ α m)
    (hp : ∀ m, j < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
        towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m)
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
    {a ρ : ℝ}
    (ha : ∀ m, j ≤ m → m ≤ K →
      2 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ a)
    (hlog : Real.exp (2 * (2 * (Fintype.card ι + 1) * L) * (a + r₀)) - 1 < ρ) :
    (∀ i < K, ∀ c' ∈ towerBlockPairLinks L N c₀ i,
      (∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1)
          (towerNewAverageUnits F V (expField Z * (Unitary.toUnits ∘ V)) (i + 1))
          (torusBlockCenter L (towerSize L N i) c'.site) (blockLoopWord L c'.dir t.2.1 t.2.2) :
            Aˣ) : A) - 1‖ < ρ) ∧
      ∀ z, (z = c'.site ∨ z = c'.target (Pi.single · 1)) → ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ‖((pathHolonomy (Pi.single · 1)
            (towerNewAverageUnits F V (expField Z * (Unitary.toUnits ∘ V)) (i + 1))
            (torusBlockCenter L (towerSize L N i) z) Γ *
          (pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K V (i + 1))
            (torusBlockCenter L (towerSize L N i) z) Γ)⁻¹ : Aˣ) : A) - 1‖ < ρ) ∧
    ‖(towerNewAverageUnits F V (expField Z * (Unitary.toUnits ∘ V)) j c₀ : A) *
      (((levelFieldN A L N K V j c₀)⁻¹ : unitary A) : A) - 1‖ < ρ := by
  have hr₀ : 0 ≤ r₀ := hS.pos_r₀.le
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have ha0 : 0 ≤ a := by
    have h := ha K hj le_rfl
    rw [Ico_self, prod_empty, mul_one] at h
    linarith
  have hs0 : 0 ≤ a + r₀ := by linarith
  have hexp (x y : ℝ) (h : x ≤ y) : Real.exp x - 1 ≤ Real.exp y - 1 := by
    linarith [Real.exp_le_exp.2 h]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 2 * ((Fintype.card ι : ℝ) + 1) * L := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    rw [hR]
    nlinarith
  rw [← hR] at hlog
  -- transports along a word whose links and their inverses are within `e^b - 1` of `1`
  have hhol : ∀ {M : ℕ} (W : LatticeLink (ι → ZMod M) ι → Aˣ) (b : ℝ) (x : ι → ZMod M)
      (w : List (ι × Bool)),
      (∀ l ∈ pathLinks (Pi.single · 1) x w, ‖((W l : Aˣ) : A) - 1‖ ≤ Real.exp b - 1 ∧
        ‖(((W l)⁻¹ : Aˣ) : A) - 1‖ ≤ Real.exp b - 1) →
      ‖((pathHolonomy (Pi.single · 1) W x w : Aˣ) : A) - 1‖ ≤ Real.exp (w.length * b) - 1 ∧
        ‖(((pathHolonomy (Pi.single · 1) W x w)⁻¹ : Aˣ) : A) - 1‖ ≤
          Real.exp (w.length * b) - 1 := by
    intro M W b x w hw
    induction w generalizing x with
    | nil => simp
    | cons st w ih =>
      simp only [pathLinks_cons, List.mem_cons, forall_eq_or_imp] at hw
      obtain ⟨hw₁, hw₂⟩ := ih (stepTarget (Pi.single · 1) x st) hw.2
      have hst : ‖((stepTransport (Pi.single · 1) W x st : Aˣ) : A) - 1‖ ≤ Real.exp b - 1 ∧
          ‖(((stepTransport (Pi.single · 1) W x st)⁻¹ : Aˣ) : A) - 1‖ ≤ Real.exp b - 1 := by
        obtain ⟨μ, _ | _⟩ := st
        · have h := hw.1
          simp only [stepLink, Bool.false_eq_true, ↓reduceIte] at h
          simp only [stepTransport, Bool.false_eq_true, ↓reduceIte, inv_inv]
          exact ⟨h.2, h.1⟩
        · have h := hw.1
          simp only [stepLink, ↓reduceIte] at h
          simp only [stepTransport, ↓reduceIte]
          exact h
      have hlen : ((st :: w).length : ℝ) * b = b + w.length * b := by
        rw [List.length_cons]
        push_cast
        ring
      rw [hlen, pathHolonomy_cons, mul_inv_rev, Units.val_mul, Units.val_mul]
      exact ⟨norm_mul_sub_one_le_exp_add hst.1 hw₁,
        (norm_mul_sub_one_le_exp_add hw₂ hst.2).trans_eq (by rw [add_comm])⟩
  -- the links of the new averages and of the background on the cone of a level `m > j`
  have hlink : ∀ m, j < m → m ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j l.site = c₀.site ∨
          towerIndex L N m j l.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N m j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      (‖((towerNewAverageUnits F V (expField Z * (Unitary.toUnits ∘ V)) m l : Aˣ) : A) - 1‖ ≤
          Real.exp (a + r₀) - 1 ∧
        ‖(((towerNewAverageUnits F V (expField Z * (Unitary.toUnits ∘ V)) m l)⁻¹ : Aˣ) : A) -
          1‖ ≤ Real.exp (a + r₀) - 1) ∧
      (‖((Unitary.toUnits (levelFieldN A L N K V m l) : Aˣ) : A) - 1‖ ≤ Real.exp (a + r₀) - 1 ∧
        ‖(((Unitary.toUnits (levelFieldN A L N K V m l))⁻¹ : Aˣ) : A) - 1‖ ≤
          Real.exp (a + r₀) - 1) := by
    intro m hjm hmK l hl
    obtain ⟨-, hq, -, hz⟩ := hS.norm_towerNewCoordC_apply_le_of_cone_of_local hC hL hN V c₀ h0 Y
      α hY hα hp hρ₁ Z he0 hZ h1 h2 hjm.le hmK l hl
    obtain ⟨hY1, -, hY3⟩ := hY m hjm hmK l hl
    have hlq : ‖localLog ℂ A
        ((towerNewAverageUnits F V (expField Z * (Unitary.toUnits ∘ V)) m l : A) *
          (((levelFieldN A L N K V m l)⁻¹ : unitary A) : A))‖ ≤ a := by
      have h := hz.trans (ha m hjm.le hmK)
      simp only [towerNewCoordC, norm_neg, norm_smul, Complex.norm_I, one_mul] at h
      exact h
    have hX : towerNewAverageUnits F V (expField Z * (Unitary.toUnits ∘ V)) m l *
        (Unitary.toUnits (levelFieldN A L N K V m l))⁻¹ =
        expUnit (localLog ℂ A
          ((towerNewAverageUnits F V (expField Z * (Unitary.toUnits ∘ V)) m l : A) *
            (((levelFieldN A L N K V m l)⁻¹ : unitary A) : A))) := by
      refine Units.ext ?_
      rw [Units.val_mul, Unitary.val_inv_toUnits_apply, coe_expUnit, hq]
    have hsplit : towerNewAverageUnits F V (expField Z * (Unitary.toUnits ∘ V)) m l =
        expUnit (localLog ℂ A
          ((towerNewAverageUnits F V (expField Z * (Unitary.toUnits ∘ V)) m l : A) *
            (((levelFieldN A L N K V m l)⁻¹ : unitary A) : A))) *
          Unitary.toUnits (levelFieldN A L N K V m l) := by
      rw [← hX, inv_mul_cancel_right]
    have hlev1 : ‖((Unitary.toUnits (levelFieldN A L N K V m l) : Aˣ) : A) - 1‖ ≤
        Real.exp r₀ - 1 := by
      rw [hY1, coe_expField]
      refine (NormedSpace.norm_exp_sub_one_le _).trans (hexp _ _ ?_)
      rw [norm_smul, Complex.norm_I, one_mul]
      exact hY3
    have hlev2 : ‖(((Unitary.toUnits (levelFieldN A L N K V m l))⁻¹ : Aˣ) : A) - 1‖ ≤
        Real.exp r₀ - 1 := by
      rw [hY1, coe_expField_inv]
      refine (NormedSpace.norm_exp_sub_one_le _).trans (hexp _ _ ?_)
      rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
      exact hY3
    have hq1 : ‖((expUnit (localLog ℂ A
        ((towerNewAverageUnits F V (expField Z * (Unitary.toUnits ∘ V)) m l : A) *
          (((levelFieldN A L N K V m l)⁻¹ : unitary A) : A))) : Aˣ) : A) - 1‖ ≤
        Real.exp a - 1 := by
      rw [coe_expUnit]
      exact (NormedSpace.norm_exp_sub_one_le _).trans (hexp _ _ hlq)
    have hq2 : ‖(((expUnit (localLog ℂ A
        ((towerNewAverageUnits F V (expField Z * (Unitary.toUnits ∘ V)) m l : A) *
          (((levelFieldN A L N K V m l)⁻¹ : unitary A) : A))))⁻¹ : Aˣ) : A) - 1‖ ≤
        Real.exp a - 1 := by
      rw [coe_expUnit_inv]
      refine (NormedSpace.norm_exp_sub_one_le _).trans (hexp _ _ ?_)
      rw [norm_neg]
      exact hlq
    refine ⟨⟨?_, ?_⟩, hlev1.trans (hexp _ _ (by linarith)), hlev2.trans (hexp _ _ (by linarith))⟩
    · rw [hsplit, Units.val_mul]
      exact norm_mul_sub_one_le_exp_add hq1 hlev1
    · rw [hsplit, mul_inv_rev, Units.val_mul]
      exact (norm_mul_sub_one_le_exp_add hlev2 hq2).trans_eq (by rw [add_comm])
  refine ⟨fun i hi c' hc' ↦ ⟨fun t ht ↦ ?_, fun z hz n hn Γ hΓ ↦ ?_⟩, ?_⟩
  · -- the loops of the block average of `c'`
    have hji : j ≤ i := hc'.1
    have hrd := (towerBlockPairLinks_closed F hF c₀ i c' hc').1
    have hb := hhol (towerNewAverageUnits F V (expField Z * (Unitary.toUnits ∘ V)) (i + 1))
      (a + r₀) (torusBlockCenter L (towerSize L N i) c'.site)
      (blockLoopWord L c'.dir t.2.1 t.2.2) fun l hl ↦
        (hlink (i + 1) (by omega) (by omega) l
          ⟨(hrd l (Or.inr ⟨t, ht, hl⟩)).2.1, (hrd l (Or.inr ⟨t, ht, hl⟩)).2.2⟩).1
    have hlen : ((blockLoopWord L c'.dir t.2.1 t.2.2).length : ℝ) ≤ R := by
      rw [hR]
      exact_mod_cast length_blockLoopWord_le_of_mem ht c'.dir
    refine hb.1.trans_lt ((hexp _ _ ?_).trans_lt hlog)
    have h₁ := mul_le_mul_of_nonneg_right hlen hs0
    have h₂ := mul_nonneg (by linarith : (0 : ℝ) ≤ R) hs0
    linarith
  · -- the relative contour variables from the centres of the end blocks of `c'`
    have hji : j ≤ i := hc'.1
    have hrd := (towerBlockPairLinks_closed F hF c₀ i c' hc').2 z hz n hn Γ hΓ
    have hb := hhol (towerNewAverageUnits F V (expField Z * (Unitary.toUnits ∘ V)) (i + 1))
      (a + r₀) (torusBlockCenter L (towerSize L N i) z) Γ fun l hl ↦
        (hlink (i + 1) (by omega) (by omega) l ⟨(hrd l hl).2.1, (hrd l hl).2.2⟩).1
    have hb' := hhol (Unitary.toUnits ∘ levelFieldN A L N K V (i + 1))
      (a + r₀) (torusBlockCenter L (towerSize L N i) z) Γ fun l hl ↦
        (hlink (i + 1) (by omega) (by omega) l ⟨(hrd l hl).2.1, (hrd l hl).2.2⟩).2
    have hlen : (Γ.length : ℝ) ≤ R := by
      have h := length_le_of_mem_contourFamily hn ((hF n).2 hΓ)
      have h' : (Γ.length : ℝ) ≤ Fintype.card ι * L := by exact_mod_cast h
      have h'' := mul_nonneg hd0 hL0.le
      rw [hR]
      nlinarith
    rw [Units.val_mul]
    refine (norm_mul_sub_one_le_exp_add hb.1 hb'.2).trans_lt ((hexp _ _ ?_).trans_lt hlog)
    have h₁ := mul_le_mul_of_nonneg_right hlen hs0
    linarith
  · -- the quotient at `c₀`
    obtain ⟨-, hq, -, hz⟩ := hS.norm_towerNewCoordC_apply_le_of_cone_of_local hC hL hN V c₀ h0 Y
      α hY hα hp hρ₁ Z he0 hZ h1 h2 le_rfl hj c₀
      ⟨Or.inl (towerIndex_self _), Or.inr (towerIndex_self _)⟩
    have hlq : ‖localLog ℂ A
        ((towerNewAverageUnits F V (expField Z * (Unitary.toUnits ∘ V)) j c₀ : A) *
          (((levelFieldN A L N K V j c₀)⁻¹ : unitary A) : A))‖ ≤ a := by
      have h := hz.trans (ha j le_rfl hj)
      simp only [towerNewCoordC, norm_neg, norm_smul, Complex.norm_I, one_mul] at h
      exact h
    rw [← hq]
    refine ((NormedSpace.norm_exp_sub_one_le _).trans (hexp _ _ hlq)).trans_lt
      ((hexp _ _ ?_).trans_lt hlog)
    nlinarith

/-- **The chart of a row through a gauge on its cone** (AT BACKGROUNDS THAT ARE GAUGE EQUIVALENT, ON
THE BACKWARD CONE OF THE ROW, TO A LINK-SMALL FIELD: the print's regular backgrounds (CMP 99b
(3.35)) are of this kind on each cube; the supply of the gauge from (3.35) is owed). CMP 99 (1985)
75 (CMP 99a), (1.17)–(1.18), (1.23), the remark after (1.26); CMP 99 (1985) 389 (CMP 99b), (3.33),
PDF p. 396; CMP 98 (89)–(91). WEAKER THAN THE PRINT: as `towerNewCoordC_logs_of_cone` at `V`. If on
the fine links of the cone of `c₀` the background `U` is the gauge transform `U^g = V` of a field
`V` link-small on the cone (`g` is read on the double block of `c₀` only), `log` commutes with
conjugation on the ball `ρ` (`hconj`, a hypothesis on the algebra; `exists_localLog_conj` gives such
a ball) and `e^{2·2(d+1)L(a + r₀)} − 1 < ρ`, then for every field `W` with `‖W l‖ ≤ e` on the cone
the chart of the row is `z_j(U; W)(c₀) = Ad(g_j(c₀₋)⁻¹) z_j(V; Ad(g) W)(c₀)` (`levelGaugeN`,
`frameConjC`). -/
theorem towerNewCoordC_eq_unitaryConj_of_cone
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L) (hF : IsContourChoice F) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (g : (ι → ZMod (towerSize L N K)) → unitary A) {j : ℕ} (hj : j ≤ K)
    (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hV : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U l = V l)
    (h0 : ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      towerNewAverageUnits F V (Unitary.toUnits ∘ V) m c =
        Unitary.toUnits (levelFieldN A L N K V m c))
    (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ)
    (hY : ∀ m, j < m → m ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j l.site = c₀.site ∨
          towerIndex L N m j l.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N m j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      Unitary.toUnits (levelFieldN A L N K V m l) = expField (Y m) l ∧
        star (Y m l) = Y m l ∧ ‖Y m l‖ ≤ r₀)
    (hα : ∀ m, j < m → m ≤ K → 0 ≤ α m)
    (hp : ∀ m, j < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c₀.site ∨
        towerIndex L N m j x = c₀.site + Pi.single c₀.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m)
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {ρ : ℝ}
    (hconj : ∀ a : A, ‖a - 1‖ < ρ → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A))
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {e : ℝ} (he0 : 0 ≤ e)
    (hW : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c₀.site ∨
        towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
      ‖W l‖ ≤ e ∧ ‖W l‖ < ρ₁)
    (h1 : 8 * (8 * B / r ^ 2) *
      (∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ (L : ℝ) ^ 2)
    (h2 : 2 * (∏ l ∈ Ico (j + 1) K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤
      r / 4)
    {a : ℝ}
    (ha : ∀ m, j ≤ m → m ≤ K →
      2 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) * e ≤ a)
    (hlog : Real.exp (2 * (2 * (Fintype.card ι + 1) * L) * (a + r₀)) - 1 < ρ) :
    towerNewCoordC F U j W c₀ =
      unitaryConj (levelGaugeN A L N K g j c₀.site)⁻¹
        (towerNewCoordC F V j (frameConjC g W) c₀) := by
  obtain ⟨hsm, hq⟩ := hS.towerNewCoordC_logs_of_cone hC hL hF hN V hj c₀ h0 Y α hY hα hp hρ₁
    (frameConjC g W) he0 (fun l hl₁ hl₂ ↦ by
      rw [frameConjC_apply, norm_unitaryConj_apply]
      exact hW l hl₁ hl₂) h1 h2 ha hlog
  exact towerNewCoordC_eq_unitaryConj_of_eqOn F hconj hF U V W (frameConjC g W) g hj c₀
    (fun l hl ↦ hV l hl.2.1 hl.2.2) (fun l _ ↦ rfl) hsm hq

/-- **One retained row at a background gauge equivalent, on the cone of the row, to a link-small
field** (CMP 98 Proposition 5, (149), (157), extract D l.329–379, in the form CMP 102b (72), extract
C l.195; AT BACKGROUNDS THAT ARE GAUGE EQUIVALENT, ON THE BACKWARD CONE OF THE ROW, TO A LINK-SMALL
FIELD: the print's regular backgrounds (CMP 99b (3.35)) are of this kind on each cube; the supply of
the gauge from (3.35) is owed). WEAKER THAN THE PRINT: on the fine links of the backward cone of the
row `(j, c)` the background is `U^g = V` for a unitary gauge `g` (read on the double block of `c`
only) and `V` meets the premises of `IsStepChartAt.norm_fderiv_sub_towerNewCoordC_row_le_of_local`
on the cone (the level backgrounds of `V` link-small, `h0`, the plaquettes within `α_m`; the print:
(3.35), one gauge per cube with a bound on the fine field, PDF p. 396, the level backgrounds and
`h0` not stated there); `log` commutes with conjugation on the ball `ρc` (`hconj`, a named
hypothesis on the algebra, met by `exists_localLog_conj`) and `e^{2·2(d+1)L(2 P L ρT + r₀)} − 1 <
ρc`; a contour choice; `α_m ≥ 0` free; uniformity in the depth through `Λ_j ≤ P L^{K-j}`; the
constant `C₃ L P²`; the column form. The conclusion is at `U` itself, the bound of
`IsStepChartAt.norm_fderiv_sub_towerNewCoordC_row_le_of_local`: at every `z₀` with `‖z₀‖ < ρT` the
row is differentiable, and for every fine link `l` and value `u`,
`‖(z_j′(z₀) − z_j′(0)) (δ_l u) (c)‖ ≤ C₃ L P² ‖z₀‖ L^{K-j} / L^{(K-j) d} ‖u‖`. The chart at `U` is
`Ad(g_j(c₋)⁻¹)` of the chart at `V` along `Ad(g)` on the fields small on the cone
(`towerNewCoordC_eq_unitaryConj_of_cone`), and `Ad(g)` keeps the norm of every link.

LABEL RV134-d (verbatim): "AT BACKGROUNDS THAT ARE GAUGE EQUIVALENT, ON THE BACKWARD CONE OF THE
ROW, TO A LINK-SMALL FIELD: the print's regular backgrounds (CMP 99b (3.35)) are of this kind on
each cube; the supply of the gauge from (3.35) is owed. THEOREMS, certified on their statements and
binders (the proofs were not read). The printed statement is CMP 98 Proposition 5 (PDF p. 42), the
bound (157) of `δ/δA_b C_k(U₀, A, c)` by `C₃ |A|`, in the form of (149) (PDF p. 40) and of CMP 102b
(72) (PDF p. 289). Its hypothesis on the background is the plaquette bound (52) (one step: (109));
no gauge and no link-smallness enter it. NOT THAT STATEMENT, said first: (i) the background
hypothesis is, for every retained row, a unitary gauge `g` with `U^g = V` on the fine links of the
cone and, at `V`, level backgrounds `exp (i Y_m)` with `Y_m` Hermitian and `‖Y_m‖ ≤ r₀` at every
level of the cone, the loops within `ρ′` (which gives `h0`) and the plaquettes within `α_m` with
`∑ α_m ≤ A₀`; that the print's backgrounds meet it is owed: the gauge on the cone, the level
backgrounds, the loops and the plaquettes of the gauge-transformed field; (ii) the field `z` is
measured in the layered curl norm of the whole torus (links and curls), on the ball and on the right
side, where (157) has `|A|` and (72) has `2 ε₃` of (51); (iii) the constants depend on `d`, `L`, the
algebra and `A₀` (the print: `d` and `L`); (iv) the bound (156) of the whole derivative and the
bound (147) of the linear part are not stated; (v) (72) in kernel form only, not (68)–(71), (73);
(vi) the new average is the carrier's reading: the root average CMP 109 (0.4) with the mean over its
contour family, where CMP 98 has (15) and one contour per block point. `hconj` is a hypothesis of
the row statement and of the class form; the instance and the consumer discharge it by
`exists_localLog_conj`. BINDERS of the instance and of the consumer: `r₀` after the dimension type,
the algebra and `L` only; then, for every `A₀`, `ρ`, `C` and `ϱ₀`; all before the separation, the
volume, the depth, the domains, the background, the gauges, the fields `V`, the loop ball, `Y` and
`α`. The transport is made on the links of the cone: conjugation by a gauge that is not constant is
not an isometry of the layered norm (the curl part). NOT WITNESSED by a compiled statement at a
background that is not itself link-small; by hand every pure gauge meets the premises with `V = 1`,
`Y = 0`, `α = 0`." -/
theorem norm_fderiv_sub_towerNewCoordC_row_le_of_localGauge
    (hS : IsStepChartAt L M₀ (stepNewAverageUnits (A := A) F L) r B r₀ C₁') (hC : 0 ≤ C₁')
    (hL : 2 ≤ L) (hF : IsContourChoice F) {N K Mc : ℕ} [NeZero N] (hN : M₀ ≤ N) {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (g : (ι → ZMod (towerSize L N K)) → unitary A)
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Y : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → A) (α : ℕ → ℝ)
    (hα : ∀ m, 0 < m → m ≤ K → 0 ≤ α m)
    {P : ℝ} (hΛ : ∀ j, j ≤ K → ∏ l ∈ Ico j K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) ≤
      P * (L : ℝ) ^ (K - j))
    {ρ₁ : ℝ} (hρ₁ : ∀ x : A, ‖x‖ < ρ₁ → localLog ℂ A (exp x) = x) {C₃ ρT : ℝ}
    (hC₃ : C₃ = 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2)
    (hρT0 : 0 < ρT) (hρT1 : 8 * (8 * B / r ^ 2) * P * ρT ≤ 1) (hρT2 : 8 * P * L * ρT ≤ r)
    (hρT3 : C₃ * P * L * ρT ≤ 1) (hρT4 : L * ρT ≤ ρ₁) {ρc : ℝ}
    (hconj : ∀ a : A, ‖a - 1‖ < ρc → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρc →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A))
    (hlog : Real.exp (2 * (2 * (Fintype.card ι + 1) * L) * (2 * P * L * ρT + r₀)) - 1 < ρc)
    {j : ℕ} (hj : j ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hc : c.site ∈ levelSites L N K Ω j ∨ c.target (Pi.single · 1) ∈ levelSites L N K Ω j)
    (hV : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site = c.site ∨
        towerIndex L N K j l.site = c.site + Pi.single c.dir 1) →
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U l = V l)
    (h0 : ∀ m, j ≤ m → m ≤ K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c'.site = c.site ∨
          towerIndex L N m j c'.site = c.site + Pi.single c.dir 1) ∧
        (towerIndex L N m j (c'.site + Pi.single c'.dir 1) = c.site ∨
          towerIndex L N m j (c'.site + Pi.single c'.dir 1) = c.site + Pi.single c.dir 1)) →
      towerNewAverageUnits F V (Unitary.toUnits ∘ V) m c' =
        Unitary.toUnits (levelFieldN A L N K V m c'))
    (hY : ∀ m, j < m → m ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j l.site = c.site ∨
          towerIndex L N m j l.site = c.site + Pi.single c.dir 1) ∧
        (towerIndex L N m j (l.site + Pi.single l.dir 1) = c.site ∨
          towerIndex L N m j (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1)) →
      Unitary.toUnits (levelFieldN A L N K V m l) = expField (Y m) l ∧
        star (Y m l) = Y m l ∧ ‖Y m l‖ ≤ r₀)
    (hp : ∀ m, j < m → m ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N m j x = c.site ∨
        towerIndex L N m j x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (expField (Y m)) p : Aˣ) : A) - 1‖ ≤ α m)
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
      (mul_nonneg hC (hα (l + 1) (by omega) (by omega))))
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
  have hα' : ∀ m, j < m → m ≤ K → 0 ≤ α m := fun m hjm hmK ↦ hα m (by omega) hmK
  have hconeZ : ∀ (z : ScaledSup (layerCurlScaling A L K N Ω))
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      (towerIndex L N K j l.site = c.site ∨
        towerIndex L N K j l.site = c.site + Pi.single c.dir 1) →
      ‖ScaledSup.toFun z l‖ ≤ ‖z‖ * (L * levelSpacing L (K - j)) :=
    fun z l hl ↦ norm_toFun_le_of_mem_cone hΩ hϱ hj hc z hl
  -- the component at `V` is differentiable at every field small on the cone
  have hdiffV : ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c.site ∨
          towerIndex L N K j l.site = c.site + Pi.single c.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
        ‖Z l‖ < ρT * (L * levelSpacing L (K - j))) →
      DifferentiableAt ℂ (fun W ↦ towerNewCoordC F V j W c) Z := fun Z hZ ↦ by
    obtain ⟨hρ, h1, h2, -⟩ := hsmall _ (mul_pos hρT0 hw) le_rfl
    rw [hΛdef] at h1
    rw [hΛ₁def] at h2
    exact (hS.differentiableAt_towerNewCoordC_apply_of_cone_of_local hC hL hN V c h0 Y α hY hα' hp
      hρ₁
      (mul_pos hρT0 hw) hρ h1 h2 hZ le_rfl hj c hcc).1
  -- the frame conjugation of the fields and the conjugation by `g_j(c₋)⁻¹`, ℂ-linear
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → A), ∀ W, Φ W = frameConjC g W :=
    ⟨ContinuousLinearMap.pi fun l ↦ ((ContinuousLinearMap.mul ℂ A (g l.site : A)).comp
      ((ContinuousLinearMap.mul ℂ A).flip (star (g l.site : A)))).comp
        (ContinuousLinearMap.proj l), fun W ↦ funext fun l ↦ by
      simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.mul_apply',
        ContinuousLinearMap.flip_apply, frameConjC_apply, unitaryConj_apply, mul_assoc]⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : A →L[ℂ] A,
      ∀ x, Ψ x = unitaryConj (levelGaugeN A L N K g j c.site)⁻¹ x :=
    ⟨(ContinuousLinearMap.mul ℂ A (((levelGaugeN A L N K g j c.site)⁻¹ : unitary A) : A)).comp
      ((ContinuousLinearMap.mul ℂ A).flip
        (star (((levelGaugeN A L N K g j c.site)⁻¹ : unitary A) : A))), fun x ↦ by
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, unitaryConj_apply,
        mul_assoc]⟩
  have hΦn : ∀ (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) l, ‖Φ Z l‖ = ‖Z l‖ :=
    fun Z l ↦ by rw [hΦ, frameConjC_apply, norm_unitaryConj_apply]
  -- the chart of the row at `U` through the gauge, at every field small on the cone
  have hO : ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c.site ∨
          towerIndex L N K j l.site = c.site + Pi.single c.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
        ‖W l‖ < ρT * (L * levelSpacing L (K - j))) →
      towerNewCoordC F U j W c = Ψ (towerNewCoordC F V j (Φ W) c) := by
    intro W hW
    obtain ⟨hρ, h1, h2, -⟩ := hsmall _ (mul_pos hρT0 hw) le_rfl
    rw [hΛdef] at h1
    rw [hΛ₁def] at h2
    rw [hΨ, hΦ]
    refine hS.towerNewCoordC_eq_unitaryConj_of_cone hC hL hF hN U V g hj c hV h0 Y α hY hα' hp hρ₁
      hconj W (mul_pos hρT0 hw).le (fun l hl₁ hl₂ ↦ ⟨(hW l hl₁ hl₂).le,
        (hW l hl₁ hl₂).trans_le hρ⟩) h1 h2 (a := 2 * P * L * ρT) (fun m hjm hmK ↦ ?_) hlog
    have hΛm : (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) ≤
        P * (L : ℝ) ^ (K - j) :=
      (hΛ m hmK).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) hP0)
    have hw0 : 0 ≤ ρT * (L * levelSpacing L (K - j)) := (mul_pos hρT0 hw).le
    calc 2 * (∏ l ∈ Ico m K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))) *
          (ρT * (L * levelSpacing L (K - j)))
        ≤ 2 * (P * (L : ℝ) ^ (K - j)) * (ρT * (L * levelSpacing L (K - j))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛm (by norm_num)) hw0
      _ = 2 * P * ρT * ((L : ℝ) ^ (K - j) * (L * levelSpacing L (K - j))) := by ring
      _ = 2 * P * L * ρT := by rw [hLe]; ring
  have hev : ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c.site ∨
          towerIndex L N K j l.site = c.site + Pi.single c.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
        ‖Z l‖ < ρT * (L * levelSpacing L (K - j))) →
      (fun W ↦ towerNewCoordC F U j W c) =ᶠ[𝓝 Z]
        ⇑Ψ ∘ ((fun W ↦ towerNewCoordC F V j W c) ∘ ⇑Φ) := by
    intro Z hZ
    have hnear : ∀ᶠ W in 𝓝 Z, ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c.site ∨
          towerIndex L N K j l.site = c.site + Pi.single c.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
        ‖W l‖ < ρT * (L * levelSpacing L (K - j)) := by
      refine Filter.eventually_all.2 fun l ↦ ?_
      by_cases hl : (towerIndex L N K j l.site = c.site ∨
          towerIndex L N K j l.site = c.site + Pi.single c.dir 1) ∧
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1)
      · have hopen : IsOpen {W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A |
            ‖W l‖ < ρT * (L * levelSpacing L (K - j))} :=
          isOpen_lt (continuous_norm.comp (continuous_apply l)) continuous_const
        filter_upwards [hopen.mem_nhds (by exact hZ l hl.1 hl.2)] with W hW _ _
        exact hW
      · exact Filter.Eventually.of_forall fun W h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hl
    filter_upwards [hnear] with W hW
    exact hO W hW
  have hderiv : ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c.site ∨
          towerIndex L N K j l.site = c.site + Pi.single c.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
        ‖Z l‖ < ρT * (L * levelSpacing L (K - j))) →
      HasFDerivAt (fun W ↦ towerNewCoordC F U j W c)
        (Ψ.comp ((fderiv ℂ (fun W ↦ towerNewCoordC F V j W c) (Φ Z)).comp Φ)) Z := by
    intro Z hZ
    have hZ' : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c.site ∨
          towerIndex L N K j l.site = c.site + Pi.single c.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
        ‖Φ Z l‖ < ρT * (L * levelSpacing L (K - j)) := fun l h₁ h₂ ↦ by
      rw [hΦn]
      exact hZ l h₁ h₂
    exact (Ψ.hasFDerivAt.comp Z ((hdiffV (Φ Z) hZ').hasFDerivAt.comp Z
      Φ.hasFDerivAt)).congr_of_eventuallyEq (hev Z hZ)
  -- the component at `U` is differentiable at every field small on the cone
  have hdiffW : ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c.site ∨
          towerIndex L N K j l.site = c.site + Pi.single c.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
        ‖Z l‖ < ρT * (L * levelSpacing L (K - j))) →
      DifferentiableAt ℂ (fun W ↦ towerNewCoordC F U j W c) Z := fun Z hZ ↦
    (hderiv Z hZ).differentiableAt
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
    have hz₀s : ∀ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l'.site = c.site ∨
          towerIndex L N K j l'.site = c.site + Pi.single c.dir 1) →
        (towerIndex L N K j (l'.site + Pi.single l'.dir 1) = c.site ∨
          towerIndex L N K j (l'.site + Pi.single l'.dir 1) = c.site + Pi.single c.dir 1) →
        ‖ScaledSup.toFun z₀ l'‖ < ρT * (L * levelSpacing L (K - j)) := fun l' h₁ _ ↦
      (hconeZ z₀ l' h₁).trans_lt (mul_lt_mul_of_pos_right hz₀ hw)
    have h0s : ∀ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l'.site = c.site ∨
          towerIndex L N K j l'.site = c.site + Pi.single c.dir 1) →
        (towerIndex L N K j (l'.site + Pi.single l'.dir 1) = c.site ∨
          towerIndex L N K j (l'.site + Pi.single l'.dir 1) = c.site + Pi.single c.dir 1) →
        ‖(0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) l'‖ <
          ρT * (L * levelSpacing L (K - j)) := fun l' _ _ ↦ by
      rw [Pi.zero_apply, norm_zero]
      exact mul_pos hρT0 hw
    have hZΦ : ∀ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l'.site = c.site ∨
          towerIndex L N K j l'.site = c.site + Pi.single c.dir 1) →
        (towerIndex L N K j (l'.site + Pi.single l'.dir 1) = c.site ∨
          towerIndex L N K j (l'.site + Pi.single l'.dir 1) = c.site + Pi.single c.dir 1) →
        ‖Φ (ScaledSup.toFun z₀) l'‖ < e := fun l' h₁ _ ↦ by
      rw [hΦn]
      exact (hconeZ z₀ l' h₁).trans_lt hlt
    have hcolm := (hS.sum_norm_fderiv_towerNewCoordC_apply_le_of_cone_of_local hC hL hN V c h0 Y
      α hY hα' hp hρ₁ he0 hρ h1 h2 hC₃ h3 (Z := Φ (ScaledSup.toFun z₀)) hZΦ
      (Φ (Pi.single l u)) le_rfl hj).2
    rw [← hΛdef, hμ] at hcolm
    have hone := single_le_sum
      (s := univ.filter (fun c' : LatticeLink (ι → ZMod (towerSize L N j)) ι ↦
        (towerIndex L N j j c'.site = c.site ∨
          towerIndex L N j j c'.site = c.site + Pi.single c.dir 1) ∧
        (towerIndex L N j j (c'.site + Pi.single c'.dir 1) = c.site ∨
          towerIndex L N j j (c'.site + Pi.single c'.dir 1) = c.site + Pi.single c.dir 1)))
      (f := fun c' : LatticeLink (ι → ZMod (towerSize L N j)) ι ↦
      ‖(fderiv ℂ (fun W ↦ towerNewCoordC F V j W c') (Φ (ScaledSup.toFun z₀)) -
        fderiv ℂ (fun W ↦ towerNewCoordC F V j W c') 0) (Φ (Pi.single l u))‖)
      (fun _ _ ↦ norm_nonneg _) (mem_filter.2 ⟨mem_univ c, hcc⟩)
    have hδΦ : ∑ l' ∈ univ.filter (fun l' : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        (towerIndex L N K j l'.site = c.site ∨
          towerIndex L N K j l'.site = c.site + Pi.single c.dir 1) ∧
        (towerIndex L N K j (l'.site + Pi.single l'.dir 1) = c.site ∨
          towerIndex L N K j (l'.site + Pi.single l'.dir 1) = c.site + Pi.single c.dir 1)),
        ‖Φ (Pi.single l u) l'‖ ≤ ‖u‖ :=
      (Finset.sum_congr rfl fun l' _ ↦ hΦn (Pi.single l u) l').trans_le hδ
    have hUV : (fderiv ℂ (fun W ↦ towerNewCoordC F U j W c) (ScaledSup.toFun z₀) -
        fderiv ℂ (fun W ↦ towerNewCoordC F U j W c) 0) (Pi.single l u) =
        Ψ ((fderiv ℂ (fun W ↦ towerNewCoordC F V j W c) (Φ (ScaledSup.toFun z₀)) -
          fderiv ℂ (fun W ↦ towerNewCoordC F V j W c) 0) (Φ (Pi.single l u))) := by
      rw [(hderiv _ hz₀s).fderiv, (hderiv 0 h0s).fderiv, map_zero]
      simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    rw [hUV, hΨ, norm_unitaryConj_apply]
    refine hone.trans (hcolm.trans ?_)
    have hX : 0 ≤ C₃ * (Λ * e) := mul_nonneg hC₃0 (mul_nonneg hΛ0 he0.le)
    calc C₃ * (Λ * e) * ((((L : ℝ) ^ Fintype.card ι)⁻¹) ^ (K - j) * Λ *
          ∑ l' ∈ univ.filter (fun l' : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
            (towerIndex L N K j l'.site = c.site ∨
              towerIndex L N K j l'.site = c.site + Pi.single c.dir 1) ∧
            (towerIndex L N K j (l'.site + Pi.single l'.dir 1) = c.site ∨
              towerIndex L N K j (l'.site + Pi.single l'.dir 1) = c.site + Pi.single c.dir 1)),
            ‖Φ (Pi.single l u) l'‖)
        ≤ C₃ * (Λ * e) * ((((L : ℝ) ^ Fintype.card ι)⁻¹) ^ (K - j) * Λ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδΦ (mul_nonneg hq0 hΛ0)) hX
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

end IsStepChartAt

end LatticeGauge
