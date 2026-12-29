/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeGaugeTower

/-!
# The unitary new averages on the backward cone of a link

On the backward cone of a link the new averages of a unitary field `W` along the tower agree with
the new averages taken in the units, where the loops and the relative contour variables of the
units tower are near `1`. At `W = e^{i A₁} U` with `A₁` small on the cone this gives the bound
(5.4) for the relative contour variables of the unitary new averages, and Lemma 5.2 (i) of the
pair gauge averages at `W` with no premise on those variables.

## Main results

* `LatticeGauge.coe_stepNewAverageUnits_toUnits_of_ends`: one step, read at the two ends of a link.
* `LatticeGauge.IsStepChartAtPlaquette.toUnits_towerNewAverage_apply_of_cone`: the tower.
* `LatticeGauge.exists_toUnits_towerNewAverage_twistField_apply_of_cone_of_ball`: the tower at
  `W = e^{i A₁} U`, from the fine plaquettes near the link.
* `LatticeGauge.exists_towerNewAverage_twistField_relative_eq_exp_of_cone_of_ball`: (5.4) for the
  unitary new averages of `e^{i A₁} U`.
* `LatticeGauge.exists_towerNormalizerQuotient_twistField_eq_exp_and_norm_sub_le_of_cone_of_ball`:
  Lemma 5.2 (i) at `e^{i A₁} U`.

Host: `LatticeGauge.towerNewAverage`, `LatticeGauge.towerNewAverageUnits` (carrier); no new
object.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **On unitary fields one step in the units is the carrier's new average at a link** `c`, where
the loops of `V` read at `c` and the relative contour variables from the centres of the two end
blocks of `c` are within the ball on which `log` is `i` times the argument. -/
theorem coe_stepNewAverageUnits_toUnits_of_ends (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (L M : ℕ) {r : ℝ}
    (hr : ∀ u : unitary A, ‖(u : A) - 1‖ < r →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A))
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
    (hloops : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r)
    (hrel : ∀ z, (z = c.site ∨ z = c.site + Pi.single c.dir 1) → ∀ n ∈ blockOffsets L,
      ∀ Γ ∈ F n, ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : unitary A) : A) -
          1‖ < r) :
    (stepNewAverageUnits F L M (Unitary.toUnits ∘ V₀) (Unitary.toUnits ∘ V) c : A) =
      (stepNewAverage F L M V₀ V c : A) := by
  have hθ (z : ι → ZMod M) (hz : z = c.site ∨ z = c.site + Pi.single c.dir 1) :
      I • (stepNewGauge F L M V₀ V z : A) =
        relativeLogAverage F L (Pi.single · 1) V₀ V (torusBlockCenter L M z) :=
    I_smul_stepNewGauge_eq_of_localLog F hr V₀ V z (hrel z hz)
  rw [coe_stepNewAverage_apply]
  simp only [stepNewAverageUnits, Units.val_mul, coe_expUnit, relativeLogAverageUnits_toUnits]
  rw [coe_unitBlockAverage_toUnits _ hr L V _ _ hloops, smul_neg, hθ c.site (Or.inl rfl),
    hθ (c.target (Pi.single · 1)) (Or.inr rfl)]
  rfl

omit [Fintype ι] [LinearOrder ι] in
/-- **A transport of a field that is `e^{i Y}` times a unitary field on the links of a path moves
by at most `exp (|w| s) − 1`** when `‖Y‖ ≤ s` on those links. -/
theorem norm_coe_pathHolonomy_sub_le_of_eq_expField_mul [Nontrivial A] {X : Type*}
    [AddCommGroup X] (e : ι → X) {V₀ : LatticeLink X ι → unitary A} {V : LatticeLink X ι → Aˣ}
    {Y : LatticeLink X ι → A} {s : ℝ} (hs : 0 ≤ s) {x : X} {w : List (ι × Bool)}
    (hV : ∀ l ∈ pathLinks e x w, V l = expField Y l * Unitary.toUnits (V₀ l))
    (hY : ∀ l ∈ pathLinks e x w, ‖Y l‖ ≤ s) :
    ‖((pathHolonomy e V x w : Aˣ) : A) - ((pathHolonomy e V₀ x w : unitary A) : A)‖ ≤
      Real.exp (w.length * s) - 1 := by
  classical
  have hT : pathHolonomy e V x w =
      pathHolonomy e (twistedField 1 (fun l ↦ if l ∈ pathLinks e x w then Y l else 0) V₀) x w :=
    pathHolonomy_congr fun l hl ↦ by
      rw [hV l hl]
      simp only [twistedField, hl, ite_true, Complex.ofReal_one, one_smul, expField]
  rw [hT]
  refine norm_pathHolonomy_twistedField_sub_le e V₀ _ (fun l ↦ ?_) x w
  by_cases hl : l ∈ pathLinks e x w
  · simp only [hl, ite_true]
    exact hY l hl
  · simp only [hl, ite_false, norm_zero]
    exact hs

/-- **Every site of level `i` of the backward cone of a link is an end of a link of the cone of
level `i`**: `⟨z, c₀.dir⟩` when `z` lies under `c₀₋`, `⟨z - e, c₀.dir⟩` when it lies under `c₀₊`. -/
theorem exists_cone_link_of_towerIndex_mem {L N : ℕ} [NeZero L] [NeZero N] {i j : ℕ}
    (hji : j ≤ i) (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    {z : ι → ZMod (towerSize L N i)}
    (hz : towerIndex L N i j z ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _)) :
    ∃ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ((towerIndex L N i j c.site = c₀.site ∨
          towerIndex L N i j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) ∧
      (z = c.site ∨ z = c.site + Pi.single c.dir 1) := by
  rw [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with h | h
  · refine ⟨⟨z, c₀.dir⟩, ⟨Or.inl h, ?_⟩, Or.inl rfl⟩
    rcases towerIndex_add_single_eq_or hji z c₀.dir with h' | h'
    · exact Or.inl (h'.trans h)
    · exact Or.inr (h'.trans (by rw [h]))
  · have h' := towerIndex_add_single_eq_or hji (z - Pi.single c₀.dir 1) c₀.dir
    rw [sub_add_cancel] at h'
    refine ⟨⟨z - Pi.single c₀.dir 1, c₀.dir⟩, ⟨?_, ?_⟩, Or.inr (sub_add_cancel _ _).symm⟩
    · rcases h' with h' | h'
      · exact Or.inr (h'.symm.trans h)
      · exact Or.inl (add_right_cancel (h'.symm.trans h))
    · exact Or.inr ((congrArg (towerIndex L N i j)
        (sub_add_cancel z (Pi.single c₀.dir 1))).trans h)

namespace IsStepChartAtPlaquette

variable {L M₀ : ℕ} [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))} {r B α₀ C₁' : ℝ}

/-- **The unitary new averages on the backward cone of a link are the new averages in the units**
(CMP 98 (89)–(91)): for a contour choice `F` and the step `stepNewAverageUnits F L` with the
bundle, if at every link `c` of the cone of level `i ∈ [j, K)` the loops read at `c` and the
relative contour variables from the centres of the two end blocks of `c` of the units tower of
`W` at level `i + 1` are within a ball on which `log` is `i` times the argument, then the unitary
and the units new averages of `W` agree at every link of the cone of level `m ∈ [j, K]`. -/
theorem toUnits_towerNewAverage_apply_of_cone
    (hS : IsStepChartAtPlaquette L M₀ (stepNewAverageUnits (A := A) F L) r B α₀ C₁')
    (hF : IsContourChoice F) {N K : ℕ} [NeZero N] (hN : M₀ ≤ N)
    (U W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ρ : ℝ}
    (harg : ∀ u : unitary A, ‖(u : A) - 1‖ < ρ →
      localLog ℂ A u = I • (Unitary.argSelfAdjoint u : A)) {j : ℕ}
    (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hloops : ∀ i, j ≤ i → i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ((towerIndex L N i j c.site = c₀.site ∨
          towerIndex L N i j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1)
        (towerNewAverageUnits F U (Unitary.toUnits ∘ W) (i + 1))
        (torusBlockCenter L (towerSize L N i) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ)
    (hrel : ∀ i, j ≤ i → i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ((towerIndex L N i j c.site = c₀.site ∨
          towerIndex L N i j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N i j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      ∀ z : ι → ZMod (towerSize L N i), (z = c.site ∨ z = c.site + Pi.single c.dir 1) →
      ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ‖((pathHolonomy (Pi.single · 1) (towerNewAverageUnits F U (Unitary.toUnits ∘ W) (i + 1))
            (torusBlockCenter L (towerSize L N i) z) Γ *
          (pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
            (torusBlockCenter L (towerSize L N i) z) Γ)⁻¹ : Aˣ) : A) - 1‖ < ρ) :
    ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      Unitary.toUnits (towerNewAverage F U W m c) =
        towerNewAverageUnits F U (Unitary.toUnits ∘ W) m c := by
  intro m hjm hmK
  revert hjm
  induction hmK using Nat.decreasingInduction with
  | self =>
    intro _ c _
    rw [towerNewAverageUnits_self, towerNewAverage_of_le F U W le_rfl, levelFieldN_self,
      Function.comp_apply]
  | of_succ m hmK ih =>
    intro hjm c hc
    have hM : M₀ ≤ towerSize L N m := hN.trans (by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) m))
    have hnext : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
        (torusBlockIndex L (towerSize L N m) l.site = c.site ∨
          torusBlockIndex L (towerSize L N m) l.site = c.site + Pi.single c.dir 1) →
        (torusBlockIndex L (towerSize L N m) (l.site + Pi.single l.dir 1) = c.site ∨
          torusBlockIndex L (towerSize L N m) (l.site + Pi.single l.dir 1) =
            c.site + Pi.single c.dir 1) →
        Unitary.toUnits (towerNewAverage F U W (m + 1) l) =
          towerNewAverageUnits F U (Unitary.toUnits ∘ W) (m + 1) l := fun l h1 h2 ↦
      ih (by omega) l ⟨towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc h1,
        towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc h2⟩
    have hloopsV : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1)
        (towerNewAverage F U W (m + 1)) (torusBlockCenter L (towerSize L N m) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ := fun t ht ↦ by
      have e1 : Unitary.toUnits (pathHolonomy (Pi.single · 1) (towerNewAverage F U W (m + 1))
          (torusBlockCenter L (towerSize L N m) c.site) (blockLoopWord L c.dir t.2.1 t.2.2)) =
          pathHolonomy (Pi.single · 1) (towerNewAverageUnits F U (Unitary.toUnits ∘ W) (m + 1))
            (torusBlockCenter L (towerSize L N m) c.site)
            (blockLoopWord L c.dir t.2.1 t.2.2) :=
        (map_pathHolonomy _ _ _ _).trans (pathHolonomy_congr fun l hl ↦ by
          have hb := torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          exact hnext l hb.1 hb.2)
      have key := (Unitary.val_toUnits_apply _).symm.trans (congrArg Units.val e1)
      rw [key]
      exact hloops m hjm hmK c hc t ht
    have hrelV : ∀ z, (z = c.site ∨ z = c.site + Pi.single c.dir 1) → ∀ n ∈ blockOffsets L,
        ∀ Γ ∈ F n, ‖((pathHolonomy (Pi.single · 1) (towerNewAverage F U W (m + 1))
            (torusBlockCenter L (towerSize L N m) z) Γ *
          (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (m + 1))
            (torusBlockCenter L (towerSize L N m) z) Γ)⁻¹ : unitary A) : A) - 1‖ < ρ := by
      intro z hz n hn Γ hΓ
      have e1 : Unitary.toUnits (pathHolonomy (Pi.single · 1) (towerNewAverage F U W (m + 1))
          (torusBlockCenter L (towerSize L N m) z) Γ) =
          pathHolonomy (Pi.single · 1) (towerNewAverageUnits F U (Unitary.toUnits ∘ W) (m + 1))
            (torusBlockCenter L (towerSize L N m) z) Γ :=
        (map_pathHolonomy _ _ _ _).trans (pathHolonomy_congr fun l hl ↦ by
          obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 ((hF n).2 hΓ)
          have hb := torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hn) hl
          exact hnext l (hz.imp (fun h ↦ hb.1.trans h) fun h ↦ hb.1.trans h)
            (hz.imp (fun h ↦ hb.2.trans h) fun h ↦ hb.2.trans h))
      have e2 : Unitary.toUnits (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (m + 1))
          (torusBlockCenter L (towerSize L N m) z) Γ) =
          pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
            (torusBlockCenter L (towerSize L N m) z) Γ :=
        map_pathHolonomy _ _ _ _
      have hU : Unitary.toUnits (pathHolonomy (Pi.single · 1) (towerNewAverage F U W (m + 1))
            (torusBlockCenter L (towerSize L N m) z) Γ *
          (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (m + 1))
            (torusBlockCenter L (towerSize L N m) z) Γ)⁻¹) =
          pathHolonomy (Pi.single · 1) (towerNewAverageUnits F U (Unitary.toUnits ∘ W) (m + 1))
            (torusBlockCenter L (towerSize L N m) z) Γ *
          (pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
            (torusBlockCenter L (towerSize L N m) z) Γ)⁻¹ := by
        rw [map_mul, map_inv, e1, e2]
      have key := (Unitary.val_toUnits_apply _).symm.trans (congrArg Units.val hU)
      rw [key]
      exact hrel m hjm hmK c hc z hz n hn Γ hΓ
    have hcongr : stepNewAverageUnits F L (towerSize L N m)
          (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
          (Unitary.toUnits ∘ towerNewAverage F U W (m + 1)) c =
        stepNewAverageUnits F L (towerSize L N m)
          (Unitary.toUnits ∘ levelFieldN A L N K U (m + 1))
          (towerNewAverageUnits F U (Unitary.toUnits ∘ W) (m + 1)) c :=
      hS.congr (towerSize L N m) hM _ _ _ _ c fun l hl ↦ ⟨rfl, by
        simp only [LargeField.doubleBlockLinks, Finset.mem_filter, Finset.mem_univ,
          true_and] at hl
        exact hnext l hl.1 hl.2⟩
    rw [towerNewAverageUnits_of_lt F U _ hmK, ← hcongr]
    refine Units.ext ?_
    rw [Unitary.val_toUnits_apply, towerNewAverage_of_lt F U W hmK]
    exact (coe_stepNewAverageUnits_toUnits_of_ends F L (towerSize L N m) harg
      (levelFieldN A L N K U (m + 1)) (towerNewAverage F U W (m + 1)) c hloopsV hrelV).symm

end IsStepChartAtPlaquette

variable (A) in
/-- **The unitary new averages of `e^{i A₁} U` on the backward cone of a link are the new averages
in the units, from the fine plaquettes near the link** (CMP 98 (52) on a ball, (89)–(91), (127),
(131), PDF pp. 26, 31, 37–38): there are `a₀`, `δ` depending on `d`, `L` and the algebra such
that, under the plaquette premise, for a Hermitian field `A₁` with `‖A₁ l‖ ≤ e` on the cone of
the finest level and `L^{K-j} e ≤ δ`, the new average of `e^{i A₁} U` at every link of the cone of
level `m ∈ [j, K]` is the new average of `exp (i A₁) U` in the units. -/
theorem exists_toUnits_towerNewAverage_twistField_apply_of_cone_of_ball
    [FiniteDimensional ℂ A] [Nontrivial A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ a₀ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ)
        (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι) (a lam : ℝ), 0 ≤ a → a ≤ a₀ →
      0 < lam → lam ≤ (L : ℝ) ^ j →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site (towerCorner L N K j c₀.site) ≤
          (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) * (L : ℝ) ^ (K - j) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          a * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (A₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) (e : ℝ), 0 ≤ e →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        ‖(A₁ l : A)‖ ≤ e) →
      (L : ℝ) ^ (K - j) * e ≤ δ →
      ∀ m, j ≤ m → m ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ((towerIndex L N m j c.site = c₀.site ∨
          towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        Unitary.toUnits (towerNewAverage contourFamily U (twistField U A₁) m c) =
          towerNewAverageUnits contourFamily U
            (expField (fun l ↦ (A₁ l : A)) * (Unitary.toUnits ∘ U)) m c := by
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', ρ₁, hρ₁, a₁, ha₁, δ₁, hδ₁, HI⟩ :=
    exists_norm_relativeLogAverageUnits_le_of_cone_of_ball (ι := ι) A hL
  obtain ⟨r', hr', B', hB', α₀', hα₀', C₁'', hC₁'', ρ₁', hρ₁', a₂, ha₂, HB⟩ :=
    exists_norm_towerNewCoordC_apply_sub_le_of_cone_of_ball (ι := ι) A hL
  obtain ⟨_r₃, -, _B₃, -, _α₃, -, _C₃, -, H₃⟩ :=
    isStepChartAtPlaquette_stepNewAverageUnits (ι := ι) A L hL
  obtain ⟨ρ, hρ, -, harg⟩ := exists_ball_localLog_unitary A
  obtain ⟨a₄, ha₄, HL⟩ := exists_cone_loops_lt_of_ball (ι := ι) A hL (half_pos hρ)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ,
      Γ = Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) := ⟨_, rfl⟩
  obtain ⟨Γ', hΓ'⟩ : ∃ Γ' : ℝ,
      Γ' = Real.exp (2 * Fintype.card ι * C₁'' * α₀' / (L * ((L : ℝ) ^ 2 - 1))) := ⟨_, rfl⟩
  rw [← hΓ] at HI
  rw [← hΓ'] at HB
  have hΓ0 : 0 ≤ Γ := by rw [hΓ]; exact (Real.exp_pos _).le
  have hΓ'0 : 0 ≤ Γ' := by rw [hΓ']; exact (Real.exp_pos _).le
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) ≤ L := by linarith only [hL1]
  have hLsq : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (by linarith only [hL1]) 2
  have hpick : ∀ c T : ℝ, 0 ≤ c → ∀ x : ℝ, 0 ≤ x → x ≤ T / (c + 1) → c * x ≤ T :=
    fun c T hc x hx hle ↦ by
      have h := (le_div_iff₀ (by linarith only [hc])).1 hle
      linarith only [h, hx, hc]
  have hk₁ : 0 ≤ 8 * (8 * B / r ^ 2) * Γ :=
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) hB)
      (sq_nonneg r))) hΓ0
  have hk₂ : 0 ≤ 2 * Γ := mul_nonneg zero_le_two hΓ0
  have hk₃ : 0 ≤ (Fintype.card ι : ℝ) * L * 2 * Γ := mul_nonneg (by positivity) hΓ0
  have hk₄ : 0 ≤ 8 * (8 * B' / r' ^ 2) * Γ' :=
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) hB')
      (sq_nonneg r'))) hΓ'0
  have hk₅ : 0 ≤ 2 * Γ' := mul_nonneg zero_le_two hΓ'0
  have hk₇ : 0 ≤ 2 * ((Fintype.card ι : ℝ) + 1) * L * (2 * Γ') :=
    mul_nonneg (by positivity) hk₅
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min ((L : ℝ) ^ 2 / (8 * (8 * B / r ^ 2) * Γ + 1))
      (min ((r / 4) / (2 * Γ + 1))
      (min (min δ₁ (min 1 (ρ / 4)) / ((Fintype.card ι : ℝ) * L * 2 * Γ + 1))
      (min ((L : ℝ) ^ 2 / (8 * (8 * B' / r' ^ 2) * Γ' + 1))
      (min ((r' / 4) / (2 * Γ' + 1))
      (min (min ρ₁ ρ₁' / 2 / (1 + 1))
        (min 1 (ρ / 4) / (2 * ((Fintype.card ι : ℝ) + 1) * L * (2 * Γ') + 1))))))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    refine lt_min (div_pos hLsq (by linarith only [hk₁]))
      (lt_min (div_pos (by linarith only [hr]) (by linarith only [hk₂]))
      (lt_min (div_pos (lt_min hδ₁ (lt_min one_pos (by linarith only [hρ])))
        (by linarith only [hk₃]))
      (lt_min (div_pos hLsq (by linarith only [hk₄]))
      (lt_min (div_pos (by linarith only [hr']) (by linarith only [hk₅]))
      (lt_min (div_pos (half_pos (lt_min hρ₁ hρ₁')) (by norm_num))
        (div_pos (lt_min one_pos (by linarith only [hρ])) (by linarith only [hk₇])))))))
  have hδ₁' : δ ≤ (L : ℝ) ^ 2 / (8 * (8 * B / r ^ 2) * Γ + 1) := by
    rw [hδ]
    exact min_le_left _ _
  have hδ₂' : δ ≤ (r / 4) / (2 * Γ + 1) := by
    rw [hδ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃' : δ ≤ min δ₁ (min 1 (ρ / 4)) / ((Fintype.card ι : ℝ) * L * 2 * Γ + 1) := by
    rw [hδ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₄' : δ ≤ (L : ℝ) ^ 2 / (8 * (8 * B' / r' ^ 2) * Γ' + 1) := by
    rw [hδ]
    exact (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ₅' : δ ≤ (r' / 4) / (2 * Γ' + 1) := by
    rw [hδ]
    exact (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))
  have hδ₆' : δ ≤ min ρ₁ ρ₁' / 2 / (1 + 1) := by
    rw [hδ]
    exact (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
  have hδ₇' : δ ≤ min 1 (ρ / 4) / (2 * ((Fintype.card ι : ℝ) + 1) * L * (2 * Γ') + 1) := by
    rw [hδ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  refine ⟨min a₁ (min a₂ a₄), lt_min ha₁ (lt_min ha₂ ha₄), δ, hδ0,
    fun M₀ hM₀ hM₀4 N K _ hN U j c₀ a lam ha haa₀ hlam0 hlamj hU A₁ e he hA₁ hX ↦ ?_⟩
  have hN' : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N :=
    hM₀.trans (Nat.mul_le_mul_left L hN)
  have hX0 : 0 ≤ (L : ℝ) ^ (K - j) * e := mul_nonneg (pow_nonneg hL0 _) he
  have heX : e ≤ (L : ℝ) ^ (K - j) * e := le_mul_of_one_le_left he (one_le_pow₀ hL1)
  have hpow : ∀ i, j ≤ i → (L : ℝ) ^ (K - (i + 1)) ≤ (L : ℝ) ^ (K - j) := fun i hi ↦
    pow_le_pow_right₀ hL1 (by omega)
  have c₁ := hpick _ _ hk₁ _ hX0 (hX.trans hδ₁')
  have c₂ := hpick _ _ hk₂ _ hX0 (hX.trans hδ₂')
  have c₃ := hpick _ _ hk₃ _ hX0 (hX.trans hδ₃')
  have c₄ := hpick _ _ hk₄ _ hX0 (hX.trans hδ₄')
  have c₅ := hpick _ _ hk₅ _ hX0 (hX.trans hδ₅')
  have c₆ := hpick _ _ zero_le_one _ hX0 (hX.trans hδ₆')
  have c₇ := hpick _ _ hk₇ _ hX0 (hX.trans hδ₇')
  have heρ : e < min ρ₁ ρ₁' := by
    have := heX.trans (by linarith only [c₆] : (L : ℝ) ^ (K - j) * e ≤ min ρ₁ ρ₁' / 2)
    linarith only [this, lt_min hρ₁ hρ₁']
  have hj1 : (L : ℝ) ^ (K - (j + 1)) * e ≤ (L : ℝ) ^ (K - j) * e :=
    mul_le_mul_of_nonneg_right (hpow j le_rfl) he
  have hI := HI M₀ hM₀ hM₀4 N K hN U j c₀ a lam ha (haa₀.trans (min_le_left _ _)) hlam0 hlamj
    hU (fun l ↦ (A₁ l : A)) e he
    (fun l h1 h2 ↦ ⟨hA₁ l h1 h2, (hA₁ l h1 h2).trans_lt (heρ.trans_le (min_le_left _ _))⟩)
    (by linarith only [c₁, show 8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - j) * Γ) * e =
      8 * (8 * B / r ^ 2) * Γ * ((L : ℝ) ^ (K - j) * e) by ring])
    (by linarith only [c₂, show 2 * ((L : ℝ) ^ (K - (j + 1)) * Γ) * e =
      2 * Γ * ((L : ℝ) ^ (K - (j + 1)) * e) by ring, mul_le_mul_of_nonneg_left hj1 hk₂])
    (by linarith only [c₃, show (Fintype.card ι : ℝ) * L * (2 * ((L : ℝ) ^ (K - (j + 1)) * Γ) * e) =
      Fintype.card ι * L * 2 * Γ * ((L : ℝ) ^ (K - (j + 1)) * e) by ring,
      mul_le_mul_of_nonneg_left hj1 hk₃, min_le_left δ₁ (min 1 (ρ / 4))])
  have hB1 := HB M₀ hM₀ hM₀4 N K hN U j c₀ a lam ha
    (haa₀.trans ((min_le_right _ _).trans (min_le_left _ _))) hlam0 hlamj hU
    (fun l ↦ (A₁ l : A)) e he
    (fun l h1 h2 ↦ ⟨hA₁ l h1 h2, (hA₁ l h1 h2).trans_lt (heρ.trans_le (min_le_right _ _))⟩)
    (by linarith only [c₄, show 8 * (8 * B' / r' ^ 2) * ((L : ℝ) ^ (K - j) * Γ') * e =
      8 * (8 * B' / r' ^ 2) * Γ' * ((L : ℝ) ^ (K - j) * e) by ring])
    (by linarith only [c₅, show 2 * ((L : ℝ) ^ (K - (j + 1)) * Γ') * e =
      2 * Γ' * ((L : ℝ) ^ (K - (j + 1)) * e) by ring, mul_le_mul_of_nonneg_left hj1 hk₅])
  have hTW : Unitary.toUnits ∘ twistField U A₁ =
      expField (fun l ↦ (A₁ l : A)) * (Unitary.toUnits ∘ U) := by
    funext l
    refine Units.ext ?_
    simp only [Pi.mul_apply, Units.val_mul, coe_expField, Function.comp_apply,
      Unitary.val_toUnits_apply, twistField, Submonoid.coe_mul, selfAdjoint.expUnitary_coe]
  have hrel : ∀ i, j ≤ i → i < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ((towerIndex L N i j c'.site = c₀.site ∨
          towerIndex L N i j c'.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c₀.site ∨
          towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      ∀ z : ι → ZMod (towerSize L N i), (z = c'.site ∨ z = c'.site + Pi.single c'.dir 1) →
      ∀ n ∈ blockOffsets L, ∀ Γ₀ ∈ contourFamily n,
        ‖((pathHolonomy (Pi.single · 1) (towerNewAverageUnits contourFamily U
              (Unitary.toUnits ∘ twistField U A₁) (i + 1))
            (torusBlockCenter L (towerSize L N i) z) Γ₀ *
          (pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
            (torusBlockCenter L (towerSize L N i) z) Γ₀)⁻¹ : Aˣ) : A) - 1‖ < ρ := by
    intro i hji hiK c' hc' z hz n hn Γ₀ hΓ₀
    rw [hTW]
    have hx0 : 0 ≤ (Fintype.card ι : ℝ) * L * (2 * ((L : ℝ) ^ (K - (i + 1)) * Γ) * e) :=
      mul_nonneg (mul_nonneg hd hL0) (mul_nonneg (mul_nonneg zero_le_two
        (mul_nonneg (pow_nonneg hL0 _) hΓ0)) he)
    have hxle : (Fintype.card ι : ℝ) * L * (2 * ((L : ℝ) ^ (K - (i + 1)) * Γ) * e) ≤
        min 1 (ρ / 4) := by
      have h1 : (Fintype.card ι : ℝ) * L * (2 * ((L : ℝ) ^ (K - (i + 1)) * Γ) * e) =
          Fintype.card ι * L * 2 * Γ * ((L : ℝ) ^ (K - (i + 1)) * e) := by ring
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hpow i hji) he) hk₃
      linarith only [h1, h2, c₃, min_le_right δ₁ (min 1 (ρ / 4))]
    have habs := Real.abs_exp_sub_one_le
      (x := (Fintype.card ι : ℝ) * L * (2 * ((L : ℝ) ^ (K - (i + 1)) * Γ) * e))
      (by rw [abs_of_nonneg hx0]; exact hxle.trans (min_le_left _ _))
    rw [abs_of_nonneg hx0] at habs
    have h := (hI.2 i hji hiK c' hc' z hz).1 n hn Γ₀ hΓ₀
    linarith only [h, habs, hxle, hρ, le_abs_self (Real.exp ((Fintype.card ι : ℝ) * L *
      (2 * ((L : ℝ) ^ (K - (i + 1)) * Γ) * e)) - 1), min_le_right 1 (ρ / 4)]
  have hloops : ∀ i, j ≤ i → i < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ((towerIndex L N i j c'.site = c₀.site ∨
          towerIndex L N i j c'.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c₀.site ∨
          towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
      ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1)
        (towerNewAverageUnits contourFamily U (Unitary.toUnits ∘ twistField U A₁) (i + 1))
        (torusBlockCenter L (towerSize L N i) c'.site)
        (blockLoopWord L c'.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ := by
    intro i hji hiK c' hc' t ht
    rw [hTW]
    have hcone : ∀ l ∈ pathLinks (Pi.single · 1)
        (torusBlockCenter L (towerSize L N i) c'.site : ι → ZMod (towerSize L N (i + 1)))
        (blockLoopWord L c'.dir t.2.1 t.2.2),
        ((towerIndex L N (i + 1) j l.site = c₀.site ∨
            towerIndex L N (i + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N (i + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
            towerIndex L N (i + 1) j (l.site + Pi.single l.dir 1) =
              c₀.site + Pi.single c₀.dir 1)) := fun l hl ↦ by
      have hb := torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      exact ⟨towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hji c₀ hc' hb.1,
        towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hji c₀ hc' hb.2⟩
    have hs0 : 0 ≤ 2 * ((L : ℝ) ^ (K - (i + 1)) * Γ') * e :=
      mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (pow_nonneg hL0 _) hΓ'0)) he
    have hG := norm_coe_pathHolonomy_sub_le_of_eq_expField_mul (Pi.single · 1)
      (V₀ := levelFieldN A L N K U (i + 1))
      (x := (torusBlockCenter L (towerSize L N i) c'.site : ι → ZMod (towerSize L N (i + 1))))
      (w := blockLoopWord L c'.dir t.2.1 t.2.2)
      (Y := towerNewCoordC contourFamily U (i + 1) (fun l ↦ (A₁ l : A))) hs0
      (fun l hl ↦ (hI.1 (i + 1) (by omega) hiK l (hcone l hl)))
      (fun l hl ↦ (hB1 (i + 1) (by omega) hiK l (hcone l hl)).2.1)
    have hroot := HL N K hN' U j c₀ a lam ha
      (haa₀.trans ((min_le_right _ _).trans (min_le_right _ _))) hlam0 hlamj hU i hji hiK c'
      hc' t ht
    have hlen : ((blockLoopWord L c'.dir t.2.1 t.2.2).length : ℝ) ≤
        2 * ((Fintype.card ι : ℝ) + 1) * L := by
      exact_mod_cast length_blockLoopWord_le_of_mem ht c'.dir
    have hy0 : 0 ≤ ((blockLoopWord L c'.dir t.2.1 t.2.2).length : ℝ) *
        (2 * ((L : ℝ) ^ (K - (i + 1)) * Γ') * e) := mul_nonneg (Nat.cast_nonneg _) hs0
    have hyle : ((blockLoopWord L c'.dir t.2.1 t.2.2).length : ℝ) *
        (2 * ((L : ℝ) ^ (K - (i + 1)) * Γ') * e) ≤ min 1 (ρ / 4) := by
      have h1 : 2 * ((L : ℝ) ^ (K - (i + 1)) * Γ') * e ≤ 2 * Γ' * ((L : ℝ) ^ (K - j) * e) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hpow i hji) he) hk₅
        linarith only [this, show 2 * ((L : ℝ) ^ (K - (i + 1)) * Γ') * e =
          2 * Γ' * ((L : ℝ) ^ (K - (i + 1)) * e) by ring]
      have h2 := mul_le_mul hlen h1 hs0 (by positivity)
      linarith only [h2, c₇,
        show 2 * ((Fintype.card ι : ℝ) + 1) * L * (2 * Γ' * ((L : ℝ) ^ (K - j) * e)) =
          2 * ((Fintype.card ι : ℝ) + 1) * L * (2 * Γ') * ((L : ℝ) ^ (K - j) * e) by ring]
    have habs := Real.abs_exp_sub_one_le (x := ((blockLoopWord L c'.dir t.2.1 t.2.2).length : ℝ) *
      (2 * ((L : ℝ) ^ (K - (i + 1)) * Γ') * e))
      (by rw [abs_of_nonneg hy0]; exact hyle.trans (min_le_left _ _))
    rw [abs_of_nonneg hy0] at habs
    have htri := norm_sub_le_norm_sub_add_norm_sub
      ((pathHolonomy (Pi.single · 1) (towerNewAverageUnits contourFamily U
        (expField (fun l ↦ (A₁ l : A)) * (Unitary.toUnits ∘ U)) (i + 1))
        (torusBlockCenter L (towerSize L N i) c'.site)
        (blockLoopWord L c'.dir t.2.1 t.2.2) : Aˣ) : A)
      ((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) c'.site)
        (blockLoopWord L c'.dir t.2.1 t.2.2) : unitary A) : A) 1
    linarith only [htri, hG, hroot, habs, hyle, le_abs_self (Real.exp
      (((blockLoopWord L c'.dir t.2.1 t.2.2).length : ℝ) *
        (2 * ((L : ℝ) ^ (K - (i + 1)) * Γ') * e)) - 1), min_le_right 1 (ρ / 4)]
  have key := (H₃ M₀ hM₀ hM₀4).toUnits_towerNewAverage_apply_of_cone
    isContourChoice_contourFamily hN U (twistField U A₁) harg c₀ hloops hrel
  intro m hjm hmK c hc
  rw [← hTW]
  exact key m hjm hmK c hc

variable (A) in
/-- **(5.4) for the unitary new averages of `e^{i A₁} U` on the backward cone of a link, from the
fine plaquettes near the link** (CMP 98 (52) on a ball, (105), (131), PDF pp. 26, 33, 38): there
are `q`, `a₀`, `δ` depending on `d`, `L` and the algebra such that, under the plaquette premise,
for a Hermitian field `A₁` with `‖A₁ l‖ ≤ e` on the cone of the finest level and `L^{K-j} e ≤ δ`,
at every site `z` of level `i ∈ [j, K)` above `{c₀₋, c₀₊}` and every contour `γ` of its block,
the relative contour variable of the new averages of `e^{i A₁} U` of level `i + 1` is `exp t`
with `‖t‖ ≤ q L^{K-i-1} e`. -/
theorem exists_towerNewAverage_twistField_relative_eq_exp_of_cone_of_ball
    [FiniteDimensional ℂ A] [Nontrivial A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ q ≥ (0 : ℝ), ∃ a₀ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ)
        (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι) (a lam : ℝ), 0 ≤ a → a ≤ a₀ →
      0 < lam → lam ≤ (L : ℝ) ^ j →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site (towerCorner L N K j c₀.site) ≤
          (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) * (L : ℝ) ^ (K - j) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          a * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (A₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) (e : ℝ), 0 ≤ e →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        ‖(A₁ l : A)‖ ≤ e) →
      (L : ℝ) ^ (K - j) * e ≤ δ →
      ∀ i, j ≤ i → i < K → ∀ z : ι → ZMod (towerSize L N i),
        towerIndex L N i j z ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) →
        ∀ n ∈ blockOffsets L, ∀ γ ∈ contourFamily n, ∃ t : A,
          ((pathHolonomy (Pi.single · 1)
              (towerNewAverage contourFamily U (twistField U A₁) (i + 1))
              (torusBlockCenter L (towerSize L N i) z) γ *
            (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
              (torusBlockCenter L (towerSize L N i) z) γ)⁻¹ : unitary A) : A) = exp t ∧
            ‖t‖ ≤ q * ((L : ℝ) ^ (K - (i + 1)) * e) := by
  obtain ⟨a₁, ha₁, δ₁, hδ₁, HU⟩ :=
    exists_toUnits_towerNewAverage_twistField_apply_of_cone_of_ball (ι := ι) A hL
  obtain ⟨r, hr, B, hB, α₀, hα₀, C₁', hC₁', ρ₁, hρ₁, a₂, ha₂, δ₂, hδ₂, HI⟩ :=
    exists_norm_relativeLogAverageUnits_le_of_cone_of_ball (ι := ι) A hL
  obtain ⟨δ₃, hδ₃, Hlog⟩ := NormedSpace.exists_ball_norm_localLog_le_one_add ℂ A one_pos
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ,
      Γ = Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) := ⟨_, rfl⟩
  rw [← hΓ] at HI
  have hΓ0 : 0 ≤ Γ := by rw [hΓ]; exact (Real.exp_pos _).le
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) ≤ L := by linarith only [hL1]
  have hLsq : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (by linarith only [hL1]) 2
  have hpick : ∀ c T : ℝ, 0 ≤ c → ∀ x : ℝ, 0 ≤ x → x ≤ T / (c + 1) → c * x ≤ T :=
    fun c T hc x hx hle ↦ by
      have h := (le_div_iff₀ (by linarith only [hc])).1 hle
      linarith only [h, hx, hc]
  have hk₁ : 0 ≤ 8 * (8 * B / r ^ 2) * Γ :=
    mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by norm_num) hB)
      (sq_nonneg r))) hΓ0
  have hk₂ : 0 ≤ 2 * Γ := mul_nonneg zero_le_two hΓ0
  have hk₃ : 0 ≤ (Fintype.card ι : ℝ) * L * 2 * Γ := mul_nonneg (by positivity) hΓ0
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min δ₁ (min ((L : ℝ) ^ 2 / (8 * (8 * B / r ^ 2) * Γ + 1))
      (min ((r / 4) / (2 * Γ + 1))
      (min (min δ₂ (min 1 (δ₃ / 4)) / ((Fintype.card ι : ℝ) * L * 2 * Γ + 1))
        (ρ₁ / 2 / (1 + 1))))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact lt_min hδ₁ (lt_min (div_pos hLsq (by linarith only [hk₁]))
      (lt_min (div_pos (by linarith only [hr]) (by linarith only [hk₂]))
      (lt_min (div_pos (lt_min hδ₂ (lt_min one_pos (by linarith only [hδ₃])))
        (by linarith only [hk₃]))
        (div_pos (half_pos hρ₁) (by norm_num)))))
  have hδa : δ ≤ δ₁ := by
    rw [hδ]
    exact min_le_left _ _
  have hδb : δ ≤ (L : ℝ) ^ 2 / (8 * (8 * B / r ^ 2) * Γ + 1) := by
    rw [hδ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδc : δ ≤ (r / 4) / (2 * Γ + 1) := by
    rw [hδ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδd : δ ≤ min δ₂ (min 1 (δ₃ / 4)) / ((Fintype.card ι : ℝ) * L * 2 * Γ + 1) := by
    rw [hδ]
    exact (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδe : δ ≤ ρ₁ / 2 / (1 + 1) := by
    rw [hδ]
    exact (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨4 * ((Fintype.card ι : ℝ) * L * 2 * Γ), mul_nonneg (by norm_num) hk₃,
    min a₁ a₂, lt_min ha₁ ha₂, δ, hδ0, fun M₀ hM₀ hM₀4 N K _ hN U j c₀ a lam ha haa₀ hlam0
    hlamj hU A₁ e he hA₁ hX i hji hiK z hz n hn γ hγ ↦ ?_⟩
  have hX0 : 0 ≤ (L : ℝ) ^ (K - j) * e := mul_nonneg (pow_nonneg hL0 _) he
  have heX : e ≤ (L : ℝ) ^ (K - j) * e := le_mul_of_one_le_left he (one_le_pow₀ hL1)
  have hj1 : (L : ℝ) ^ (K - (j + 1)) * e ≤ (L : ℝ) ^ (K - j) * e :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) he
  have hi1 : (L : ℝ) ^ (K - (i + 1)) * e ≤ (L : ℝ) ^ (K - j) * e :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) he
  have c₁ := hpick _ _ hk₁ _ hX0 (hX.trans hδb)
  have c₂ := hpick _ _ hk₂ _ hX0 (hX.trans hδc)
  have c₃ := hpick _ _ hk₃ _ hX0 (hX.trans hδd)
  have c₆ := hpick _ _ zero_le_one _ hX0 (hX.trans hδe)
  have heρ : e < ρ₁ := by
    have := heX.trans (by linarith only [c₆] : (L : ℝ) ^ (K - j) * e ≤ ρ₁ / 2)
    linarith only [this, hρ₁]
  have hid := HU M₀ hM₀ hM₀4 N K hN U j c₀ a lam ha (haa₀.trans (min_le_left _ _)) hlam0 hlamj
    hU A₁ e he hA₁ (hX.trans hδa)
  have hI := HI M₀ hM₀ hM₀4 N K hN U j c₀ a lam ha (haa₀.trans (min_le_right _ _)) hlam0 hlamj
    hU (fun l ↦ (A₁ l : A)) e he (fun l h1 h2 ↦ ⟨hA₁ l h1 h2, (hA₁ l h1 h2).trans_lt heρ⟩)
    (by linarith only [c₁, show 8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - j) * Γ) * e =
      8 * (8 * B / r ^ 2) * Γ * ((L : ℝ) ^ (K - j) * e) by ring])
    (by linarith only [c₂, show 2 * ((L : ℝ) ^ (K - (j + 1)) * Γ) * e =
      2 * Γ * ((L : ℝ) ^ (K - (j + 1)) * e) by ring, mul_le_mul_of_nonneg_left hj1 hk₂])
    (by linarith only [c₃, show (Fintype.card ι : ℝ) * L * (2 * ((L : ℝ) ^ (K - (j + 1)) * Γ) * e) =
      Fintype.card ι * L * 2 * Γ * ((L : ℝ) ^ (K - (j + 1)) * e) by ring,
      mul_le_mul_of_nonneg_left hj1 hk₃, min_le_left δ₂ (min 1 (δ₃ / 4))])
  obtain ⟨c', hc', hzc'⟩ := exists_cone_link_of_towerIndex_mem hji c₀ hz
  have hcone : ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
      l ∈ pathLinks (Pi.single · 1)
        (torusBlockCenter L (towerSize L N i) z : ι → ZMod (towerSize L N (i + 1))) γ →
      ((towerIndex L N (i + 1) j l.site = c₀.site ∨
          towerIndex L N (i + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N (i + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N (i + 1) j (l.site + Pi.single l.dir 1) =
            c₀.site + Pi.single c₀.dir 1)) := by
    intro l hl
    obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hγ
    have hb := torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hn) hl
    exact ⟨towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hji c₀ hc'
        (hzc'.imp (fun h ↦ hb.1.trans h) fun h ↦ hb.1.trans h),
      towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hji c₀ hc'
        (hzc'.imp (fun h ↦ hb.2.trans h) fun h ↦ hb.2.trans h)⟩
  have e1 : Unitary.toUnits (pathHolonomy (Pi.single · 1)
      (towerNewAverage contourFamily U (twistField U A₁) (i + 1))
      (torusBlockCenter L (towerSize L N i) z) γ) =
      pathHolonomy (Pi.single · 1) (towerNewAverageUnits contourFamily U
        (expField (fun l ↦ (A₁ l : A)) * (Unitary.toUnits ∘ U)) (i + 1))
        (torusBlockCenter L (towerSize L N i) z) γ :=
    (map_pathHolonomy _ _ _ _).trans (pathHolonomy_congr fun l hl ↦
      hid (i + 1) (by omega) hiK l (hcone l hl))
  have e2 : Unitary.toUnits (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
      (torusBlockCenter L (towerSize L N i) z) γ) =
      pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) z) γ :=
    map_pathHolonomy _ _ _ _
  have hUeq : Unitary.toUnits (pathHolonomy (Pi.single · 1)
        (towerNewAverage contourFamily U (twistField U A₁) (i + 1))
        (torusBlockCenter L (towerSize L N i) z) γ *
      (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) z) γ)⁻¹) =
      pathHolonomy (Pi.single · 1) (towerNewAverageUnits contourFamily U
          (expField (fun l ↦ (A₁ l : A)) * (Unitary.toUnits ∘ U)) (i + 1))
          (torusBlockCenter L (towerSize L N i) z) γ *
        (pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
          (torusBlockCenter L (towerSize L N i) z) γ)⁻¹ := by
    rw [map_mul, map_inv, e1, e2]
  have key := (Unitary.val_toUnits_apply _).symm.trans (congrArg Units.val hUeq)
  have h := (hI.2 i hji hiK c' hc' z hzc').1 n hn γ hγ
  have hx0 : 0 ≤ (Fintype.card ι : ℝ) * L * (2 * ((L : ℝ) ^ (K - (i + 1)) * Γ) * e) :=
    mul_nonneg (mul_nonneg hd hL0) (mul_nonneg (mul_nonneg zero_le_two
      (mul_nonneg (pow_nonneg hL0 _) hΓ0)) he)
  have hxeq : (Fintype.card ι : ℝ) * L * (2 * ((L : ℝ) ^ (K - (i + 1)) * Γ) * e) =
      Fintype.card ι * L * 2 * Γ * ((L : ℝ) ^ (K - (i + 1)) * e) := by ring
  have hxle : (Fintype.card ι : ℝ) * L * (2 * ((L : ℝ) ^ (K - (i + 1)) * Γ) * e) ≤
      min 1 (δ₃ / 4) := by
    linarith only [hxeq, mul_le_mul_of_nonneg_left hi1 hk₃, c₃,
      min_le_right δ₂ (min 1 (δ₃ / 4))]
  have habs := Real.abs_exp_sub_one_le
    (x := (Fintype.card ι : ℝ) * L * (2 * ((L : ℝ) ^ (K - (i + 1)) * Γ) * e))
    (by rw [abs_of_nonneg hx0]; exact hxle.trans (min_le_left _ _))
  rw [abs_of_nonneg hx0] at habs
  have hle := le_abs_self (Real.exp ((Fintype.card ι : ℝ) * L *
    (2 * ((L : ℝ) ^ (K - (i + 1)) * Γ) * e)) - 1)
  have hrel1 : ‖((pathHolonomy (Pi.single · 1)
        (towerNewAverage contourFamily U (twistField U A₁) (i + 1))
        (torusBlockCenter L (towerSize L N i) z) γ *
      (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) z) γ)⁻¹ : unitary A) : A) - 1‖ ≤
      Real.exp ((Fintype.card ι : ℝ) * L * (2 * ((L : ℝ) ^ (K - (i + 1)) * Γ) * e)) - 1 := by
    rw [key]
    exact h
  have hlt : ‖((pathHolonomy (Pi.single · 1)
        (towerNewAverage contourFamily U (twistField U A₁) (i + 1))
        (torusBlockCenter L (towerSize L N i) z) γ *
      (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
        (torusBlockCenter L (towerSize L N i) z) γ)⁻¹ : unitary A) : A) - 1‖ < δ₃ := by
    linarith only [hrel1, habs, hle, hxle, min_le_right 1 (δ₃ / 4), hδ₃]
  obtain ⟨hexp, hnorm⟩ := Hlog _ hlt
  refine ⟨_, hexp.symm, ?_⟩
  linarith only [hnorm, hrel1, habs, hle, hxeq]

variable (A) in
/-- **Lemma 5.2 (i) on the backward cone of a link at `W = e^{i A₁} U`, from the fine plaquettes
near the link** (CMP 98 (52) on a ball, (89)–(91), (105), (131)): there are `r`, `C`, `α₀`, `C₁′`,
`q`, `a₀`, `δ` depending on `d`, `L` and the algebra such that, under the plaquette premise, for a
Hermitian field `A₁` with `‖A₁ l‖ ≤ e` on the cone of the finest level, `L^{K-j} e ≤ δ`, and a
gauge function `ω` with `‖ω‖ ≤ α`, `‖D(U) ω‖ ≤ s` on the fine links of the cone,
`d L · 2 Γ s ≤ p`, `Γ = exp (2 d C₁′ α₀ / (L (L² - 1)))`, `B (L² - 1) = 2 C p (q e + 2 p)`,
`q e L^{K-j-1} ≤ r`, `2 p L^{K-j-1} ≤ r`, `2 B L^{K-j-1} ≤ p` and `α + B L^{2(K-j)} ≤ 1/4`, at
every site `z` of level `i ∈ [j, K]` above `{c₀₋, c₀₊}` the normaliser quotient of `e^{-iω}` at
`e^{i A₁} U` is `e^{-iμ}` with `‖μ - Q'_i ω (z)‖ ≤ B (L^{2(K-i)} - 1)`. -/
theorem exists_towerNormalizerQuotient_twistField_eq_exp_and_norm_sub_le_of_cone_of_ball
    [FiniteDimensional ℂ A] [Nontrivial A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∃ α₀ > 0, ∃ C₁' ≥ 0, ∃ q ≥ (0 : ℝ), ∃ a₀ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ)
        (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι) (a lam : ℝ), 0 ≤ a → a ≤ a₀ →
      0 < lam → lam ≤ (L : ℝ) ^ j →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site (towerCorner L N K j c₀.site) ≤
          (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) * (L : ℝ) ^ (K - j) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          a * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (A₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) (e : ℝ), 0 ≤ e →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        ‖(A₁ l : A)‖ ≤ e) →
      (L : ℝ) ^ (K - j) * e ≤ δ →
      ∀ (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) (α s p B : ℝ), 0 ≤ s → 0 ≤ B →
      (∀ x, ‖(ω x : A)‖ ≤ α) →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        ‖(gaugeDirection (Pi.single · 1) U ω l : A)‖ ≤ s) →
      Fintype.card ι * L *
          (2 * Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) * s) ≤ p →
      B * ((L : ℝ) ^ 2 - 1) = 2 * C * p * (q * e + 2 * p) →
      q * e * (L : ℝ) ^ (K - (j + 1)) ≤ r → 2 * p * (L : ℝ) ^ (K - (j + 1)) ≤ r →
      2 * B * (L : ℝ) ^ (K - (j + 1)) ≤ p → α + B * ((L : ℝ) ^ (K - j)) ^ 2 ≤ 1 / 4 →
      ∀ i, j ≤ i → i ≤ K → ∀ z : ι → ZMod (towerSize L N i),
        towerIndex L N i j z ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) →
        ∃ μ : A, (towerNormalizerQuotient contourFamily U
            (fun x ↦ selfAdjoint.expUnitary (-ω x)) (twistField U A₁) i z : A) =
              exp (-(I • μ)) ∧
          ‖μ - (towerGaugeAverage contourFamily U i ω z : A)‖ ≤
            B * (((L : ℝ) ^ (K - i)) ^ 2 - 1) := by
  obtain ⟨r, hr, C, hC, α₀, hα₀, C₁', hC₁', a₁, ha₁, HE⟩ :=
    exists_towerNormalizerQuotient_eq_exp_and_norm_sub_le_of_cone_of_ball (ι := ι) A hL
  obtain ⟨q, hq, a₂, ha₂, δ, hδ, HS⟩ :=
    exists_towerNewAverage_twistField_relative_eq_exp_of_cone_of_ball (ι := ι) A hL
  refine ⟨r, hr, C, hC, α₀, hα₀, C₁', hC₁', q, hq, min a₁ a₂, lt_min ha₁ ha₂, δ, hδ,
    fun M₀ hM₀ hM₀4 N K _ hN U j c₀ a lam ha haa₀ hlam0 hlamj hU A₁ e he hA₁ hX ω α s p B hs
      hB0 hωα hω hp hB hqr hpr hBp hα ↦ ?_⟩
  have hσ := HS M₀ hM₀ hM₀4 N K hN U j c₀ a lam ha (haa₀.trans (min_le_right _ _)) hlam0 hlamj
    hU A₁ e he hA₁ hX
  exact HE M₀ hM₀ hM₀4 N K hN U (twistField U A₁) j c₀ a lam ha (haa₀.trans (min_le_left _ _))
    hlam0 hlamj hU ω α s p (q * e) B hs (mul_nonneg hq he) hB0 hωα hω hp hB hqr hpr hBp hα
    fun i hji hiK z hz n hn γ hγ ↦ (hσ i hji hiK z hz n hn γ hγ).imp fun t ht ↦
      ⟨ht.1, ht.2.trans_eq (by ring)⟩

end LatticeGauge

/-- info:
'LatticeGauge.coe_stepNewAverageUnits_toUnits_of_ends' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.coe_stepNewAverageUnits_toUnits_of_ends

/-- info:
'LatticeGauge.norm_coe_pathHolonomy_sub_le_of_eq_expField_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_coe_pathHolonomy_sub_le_of_eq_expField_mul

/-- info:
'LatticeGauge.exists_cone_link_of_towerIndex_mem' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_cone_link_of_towerIndex_mem

/-- info:
'LatticeGauge.IsStepChartAtPlaquette.toUnits_towerNewAverage_apply_of_cone' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsStepChartAtPlaquette.toUnits_towerNewAverage_apply_of_cone

/-- info:
'LatticeGauge.exists_toUnits_towerNewAverage_twistField_apply_of_cone_of_ball' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_toUnits_towerNewAverage_twistField_apply_of_cone_of_ball

/-- info:
'LatticeGauge.exists_towerNewAverage_twistField_relative_eq_exp_of_cone_of_ball' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_towerNewAverage_twistField_relative_eq_exp_of_cone_of_ball

/-- info:
'LatticeGauge.exists_towerNormalizerQuotient_twistField_eq_exp_and_norm_sub_le_of_cone_of_ball'
depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_towerNormalizerQuotient_twistField_eq_exp_and_norm_sub_le_of_cone_of_ball
