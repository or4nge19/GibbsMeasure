/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexLocality
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexUniform

/-!
# Gauge covariance of the continued source chart

T. Bałaban, CMP 98 (1985), 17, (63), (89)–(91), (105); CMP 99 (1985), 389, (1.17)–(1.18), (3.13):
under a gauge transformation `u` of the background `U` and of the fine field, transforming the
relative field by `Ad(u)` at the initial site of each link (CMP 99a (1.18), `ᵘU' = R(u(x)) U'`,
`frameConjC`), the continued source chart `towerNewCoordC` (`NewAverageComplex`) transforms by
`Ad(u_i(c₋))`, `u_i` the restriction of `u` to the centres of level `i` (`levelGaugeN`):

  `towerNewCoordC F (U^u) i (Ad(u) Z) c = Ad(u_i(c₋)) (towerNewCoordC F U i Z c)`,

wherever the logarithms read by the chart lie in a ball on which `log` commutes with conjugation
(`exists_localLog_conj`). The local logarithm is a local inverse of `exp`; away from `1` it is not
conjugation covariant, so these hypotheses are part of the statement.

* `contourAverage_conj`, `expUnit_units_conj`, `relativeLogAverageUnits_gaugeTransform`: the
  pieces of one step.
* `stepNewAverageUnits_gaugeTransform`: one step of the new averages of a gauge transform by units.
* `towerNewAverageUnits_gaugeTransform_apply`: along the tower, for unitary gauges, on a family of
  link sets closed under the reads of one step (`towerNewAverageUnits_apply_congr`), the root tower
  being `levelFieldN_gaugeTransform`.
* `towerNewCoordC_gaugeTransform_apply`: the chart.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### The pieces of one step -/

section Pieces

variable [Fintype ι] [LinearOrder ι] {X : Type*} [AddCommGroup X] {e : ι → X}

/-- A product of contour averages: `a ⟨f⟩ b = ⟨a f b⟩`. -/
theorem contourAverage_conj (F : (ι → ℤ) → Finset (List (ι × Bool))) (L : ℕ)
    (f : (ι → ℤ) → List (ι × Bool) → A) (a b : A) :
    a * contourAverage F L f * b = contourAverage F L fun n Γ ↦ a * f n Γ * b := by
  simp only [contourAverage, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- The exponential unit of a conjugate is the conjugate of the exponential unit. -/
theorem expUnit_units_conj (u : Aˣ) (a : A) :
    expUnit ((u : A) * a * ((u⁻¹ : Aˣ) : A)) = u * expUnit a * u⁻¹ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  exact Units.ext (by simp only [coe_expUnit, Units.val_mul, exp_units_conj])

/-- **The relative logarithmic average of a gauge transform** is conjugated by the gauge at its
site, where the relative contour variables lie in a ball of conjugation covariance of `log`. -/
theorem relativeLogAverageUnits_gaugeTransform {ρ : ℝ}
    (hρ : ∀ a : A, ‖a - 1‖ < ρ → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A))
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (L : ℕ) (V₀ V : LatticeLink X ι → Aˣ)
    (u : X → Aˣ) (y : X)
    (hrel : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      ‖((pathHolonomy e V y Γ * (pathHolonomy e V₀ y Γ)⁻¹ : Aˣ) : A) - 1‖ < ρ ∧
      ‖((u y : Aˣ) : A)‖ * ‖(((u y)⁻¹ : Aˣ) : A)‖ *
        ‖((pathHolonomy e V y Γ * (pathHolonomy e V₀ y Γ)⁻¹ : Aˣ) : A) - 1‖ < ρ) :
    relativeLogAverageUnits e F L (gaugeTransform LatticeLink.site (LatticeLink.target e) u V₀)
        (gaugeTransform LatticeLink.site (LatticeLink.target e) u V) y =
      (u y : A) * relativeLogAverageUnits e F L V₀ V y * (((u y)⁻¹ : Aˣ) : A) := by
  have hΓ (Γ : List (ι × Bool)) :
      pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) u V) y Γ *
        (pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) u V₀) y Γ)⁻¹ =
      u y * (pathHolonomy e V y Γ * (pathHolonomy e V₀ y Γ)⁻¹) * (u y)⁻¹ := by
    rw [pathHolonomy_gaugeTransform, pathHolonomy_gaugeTransform]
    group
  rw [relativeLogAverageUnits, relativeLogAverageUnits, contourAverage_conj]
  refine contourAverage_congr fun n hn Γ hΓ' ↦ ?_
  rw [hΓ, Units.val_mul, Units.val_mul, hρ _ (hrel n hn Γ hΓ').1 (u y) (hrel n hn Γ hΓ').2]

end Pieces

/-! ### One step -/

section Step

variable [Fintype ι] [LinearOrder ι] (F : (ι → ℤ) → Finset (List (ι × Bool))) {L M : ℕ}
  [NeZero L] [NeZero M]

/-- Negation commutes with conjugation by a unit. -/
theorem neg_units_conj (u : Aˣ) (a : A) :
    -((u : A) * a * ((u⁻¹ : Aˣ) : A)) = (u : A) * (-a) * ((u⁻¹ : Aˣ) : A) := by
  rw [mul_neg, neg_mul]

/-- **One step of the new averages of a gauge transform** (CMP 98 (63), (89), (105)): for a
gauge `u` with values in the units, where the loops of the block average of `c` and the relative
contour variables from the centres of both end blocks lie in a ball of conjugation covariance of
`log` (also after conjugation by `u`), the new average of the gauge transforms on `c` is
`u(c₋') M_c u(c₊')⁻¹`, `c₋'`, `c₊'` the centres of the blocks of the end points. -/
theorem stepNewAverageUnits_gaugeTransform {ρ : ℝ}
    (hρ : ∀ a : A, ‖a - 1‖ < ρ → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A))
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) (u : (ι → ZMod (L * M)) → Aˣ)
    (c : LatticeLink (ι → ZMod M) ι)
    (hloop : ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ ∧
      ‖((u (torusBlockCenter L M c.site) : Aˣ) : A)‖ *
        ‖(((u (torusBlockCenter L M c.site))⁻¹ : Aˣ) : A)‖ *
        ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ)
    (hrel : ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) → ∀ n ∈ blockOffsets L,
      ∀ Γ ∈ F n,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
        (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : Aˣ) : A) - 1‖ < ρ ∧
      ‖((u (torusBlockCenter L M z) : Aˣ) : A)‖ * ‖(((u (torusBlockCenter L M z))⁻¹ : Aˣ) : A)‖ *
        ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ *
          (pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M z) Γ)⁻¹ : Aˣ) : A) - 1‖ < ρ) :
    stepNewAverageUnits F L M
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V₀)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) c =
      u (torusBlockCenter L M c.site) * stepNewAverageUnits F L M V₀ V c *
        (u (torusBlockCenter L M (c.target (Pi.single · 1))))⁻¹ := by
  have hR (z : ι → ZMod M) (hz : z = c.site ∨ z = c.target (Pi.single · 1)) :=
    relativeLogAverageUnits_gaugeTransform hρ F L V₀ V u (torusBlockCenter L M z) (hrel z hz)
  have hM := unitBlockAverage_gaugeTransform hρ L V u (torusBlockCenter L M c.site) c.dir hloop
  have ht : torusBlockCenter L M c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * M)) =
      torusBlockCenter L M (c.target (Pi.single · 1)) :=
    (torusBlockCenter_add_single c.site c.dir).symm
  rw [ht] at hM
  unfold stepNewAverageUnits
  rw [hR _ (Or.inl rfl), hR _ (Or.inr rfl), hM, neg_units_conj, expUnit_units_conj,
    expUnit_units_conj]
  group

end Step

/-! ### Along the tower -/

section Tower

variable [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]
  (F : (ι → ℤ) → Finset (List (ι × Bool)))

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- A unitary unit has `‖u‖ ‖u⁻¹‖ ≤ 1`. -/
theorem norm_toUnits_mul_norm_inv_le_one (v : unitary A) :
    ‖((Unitary.toUnits v : Aˣ) : A)‖ * ‖(((Unitary.toUnits v)⁻¹ : Aˣ) : A)‖ ≤ 1 := by
  rw [Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply]
  exact (mul_le_mul (norm_coe_unitary_le_one v) (norm_coe_unitary_le_one _) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

/-- **The new averages of a unitary gauge transform, along the tower** (CMP 98 (89)–(91)): on a
family `S` of link sets closed under the reads of one step, if the loops of the block averages
and the relative contour variables read on the links of `S` lie in a ball of conjugation
covariance of `log`, the new average of level `i` of the gauge transforms by `g` on a link of
`S i` is the gauge transform by `g_i` (`levelGaugeN`) of the new average. -/
theorem towerNewAverageUnits_gaugeTransform_apply {ρ : ℝ}
    (hρ : ∀ a : A, ‖a - 1‖ < ρ → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A))
    {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)}
    (hS : ∀ j < K, ∀ c ∈ S j,
      (∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1)) ∧
      ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) → ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L (towerSize L N j) z) Γ,
          l ∈ S (j + 1))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ)
    (g : (ι → ZMod (towerSize L N K)) → unitary A)
    (hsmall : ∀ j < K, ∀ c ∈ S j,
      (∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1) (towerNewAverageUnits F U W (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            Aˣ) : A) - 1‖ < ρ) ∧
      ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) → ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ‖((pathHolonomy (Pi.single · 1) (towerNewAverageUnits F U W (j + 1))
            (torusBlockCenter L (towerSize L N j) z) Γ *
          (pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K U (j + 1))
            (torusBlockCenter L (towerSize L N j) z) Γ)⁻¹ : Aˣ) : A) - 1‖ < ρ)
    {i : ℕ} (hi : i ≤ K) :
    ∀ c ∈ S i, towerNewAverageUnits F
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ g) W) i c =
      Unitary.toUnits (levelGaugeN A L N K g i c.site) * towerNewAverageUnits F U W i c *
        (Unitary.toUnits (levelGaugeN A L N K g i (c.target (Pi.single · 1))))⁻¹ := by
  have hu (v : unitary A) {a : A} (ha : ‖a - 1‖ < ρ) :
      ‖((Unitary.toUnits v : Aˣ) : A)‖ * ‖(((Unitary.toUnits v)⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ :=
    (mul_le_of_le_one_left (norm_nonneg _) (norm_toUnits_mul_norm_inv_le_one v)).trans_lt ha
  induction hi using Nat.decreasingInduction with
  | self =>
    intro c _
    rw [towerNewAverageUnits_self, towerNewAverageUnits_self, levelGaugeN_self]
    rfl
  | of_succ i hiK ih =>
    intro c hc
    set u : (ι → ZMod (towerSize L N (i + 1))) → Aˣ :=
      Unitary.toUnits ∘ levelGaugeN A L N K g (i + 1) with hu_def
    have hbg : Unitary.toUnits ∘ levelFieldN A L N K
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U) (i + 1) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1)) := by
      rw [levelFieldN_gaugeTransform g U (by omega), map_gaugeTransform]
    have key : stepNewAverageUnits F L (towerSize L N i)
        (Unitary.toUnits ∘ levelFieldN A L N K
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U) (i + 1))
        (towerNewAverageUnits F
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (Unitary.toUnits ∘ g) W) (i + 1)) c =
      stepNewAverageUnits F L (towerSize L N i)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1)))
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (towerNewAverageUnits F U W (i + 1))) c :=
      stepNewAverageUnits_apply_congr F (fun l hl ↦ ih l ((hS i hiK c hc).1 l hl))
        fun z hz n hn Γ hΓ l hl ↦ ⟨congrFun hbg l, ih l ((hS i hiK c hc).2 z hz n hn Γ hΓ l hl)⟩
    rw [towerNewAverageUnits_of_lt F _ _ hiK, towerNewAverageUnits_of_lt F U W hiK]
    refine key.trans ((stepNewAverageUnits_gaugeTransform F hρ _ _ u c
      (fun t ht ↦ ⟨(hsmall i hiK c hc).1 t ht, hu _ ((hsmall i hiK c hc).1 t ht)⟩)
      fun z hz n hn Γ hΓ ↦ ⟨(hsmall i hiK c hc).2 z hz n hn Γ hΓ,
        hu _ ((hsmall i hiK c hc).2 z hz n hn Γ hΓ)⟩).trans ?_)
    simp only [hu_def, levelGaugeN_succ g hiK]
    rfl

/-- **Gauge covariance of the continued source chart** (CMP 99a (1.17)–(1.18); CMP 98 (89)–(91)):
for a unitary gauge `g`, the chart at the background `U^g` of the relative field `Ad(g) Z`
(`frameConjC`, `ᵘU' = R(u(x)) U'`) on a link `c` of `S i` is `Ad(g_i(c₋))` (`levelGaugeN`) of the
chart at `U` of `Z`, where the loops and the relative contour variables read along the tower on
`S` and the quotient `Ū^{K-i}_{new}(e^{iZ} U)_c Ū^{K-i}(U)_c⁻¹` lie in a ball of conjugation
covariance of `log`. -/
theorem towerNewCoordC_gaugeTransform_apply {ρ : ℝ}
    (hρ : ∀ a : A, ‖a - 1‖ < ρ → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A))
    {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)}
    (hS : ∀ j < K, ∀ c ∈ S j,
      (∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1)) ∧
      ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) → ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L (towerSize L N j) z) Γ,
          l ∈ S (j + 1))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    (g : (ι → ZMod (towerSize L N K)) → unitary A)
    (hsmall : ∀ j < K, ∀ c ∈ S j,
      (∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1)
          (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            Aˣ) : A) - 1‖ < ρ) ∧
      ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) → ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ‖((pathHolonomy (Pi.single · 1)
            (towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) (j + 1))
            (torusBlockCenter L (towerSize L N j) z) Γ *
          (pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘ levelFieldN A L N K U (j + 1))
            (torusBlockCenter L (towerSize L N j) z) Γ)⁻¹ : Aˣ) : A) - 1‖ < ρ)
    {i : ℕ} (hi : i ≤ K) {c : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hc : c ∈ S i)
    (hq : ‖(towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) i c : A) *
      (((levelFieldN A L N K U i c)⁻¹ : unitary A) : A) - 1‖ < ρ) :
    towerNewCoordC F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U) i
        (frameConjC g Z) c =
      unitaryConj (levelGaugeN A L N K g i c.site) (towerNewCoordC F U i Z c) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hinv (v : unitary A) : (((Unitary.toUnits v)⁻¹ : Aˣ) : A) = star (v : A) := by
    rw [Unitary.val_inv_toUnits_apply, ← Unitary.star_eq_inv, Unitary.coe_star]
  have hW : expField (frameConjC g Z) *
      (Unitary.toUnits ∘ gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g)
        (expField Z * (Unitary.toUnits ∘ U)) := by
    funext l
    have hU : (Unitary.toUnits ∘
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U) l =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ g) (Unitary.toUnits ∘ U) l := by
      rw [map_gaugeTransform]
    have hE : expField (frameConjC g Z) l =
        Unitary.toUnits (g l.site) * expField Z l * (Unitary.toUnits (g l.site))⁻¹ := by
      refine Units.ext ?_
      have hc := exp_units_conj (Unitary.toUnits (g l.site)) (I • Z l)
      rw [Unitary.val_toUnits_apply, hinv] at hc
      have hs : I • ((g l.site : A) * Z l * star (g l.site : A)) =
          (g l.site : A) * (I • Z l) * star (g l.site : A) := by
        rw [mul_smul_comm, smul_mul_assoc]
      rw [coe_expField, frameConjC_apply, unitaryConj_apply, hs, hc, Units.val_mul,
        Units.val_mul, Unitary.val_toUnits_apply, hinv, coe_expField]
    rw [Pi.mul_apply, hU, hE, gaugeTransform_apply, gaugeTransform_apply, Pi.mul_apply]
    simp only [Function.comp_apply]
    group
  set s := levelGaugeN A L N K g i c.site with hs
  set t := levelGaugeN A L N K g i (c.target (Pi.single · 1)) with ht
  set X := towerNewAverageUnits F U (expField Z * (Unitary.toUnits ∘ U)) i c with hX
  set Ub := levelFieldN A L N K U i c with hUb
  have key : Unitary.toUnits s * X * (Unitary.toUnits t)⁻¹ * (Unitary.toUnits (s * Ub * t⁻¹))⁻¹ =
      Unitary.toUnits s * (X * (Unitary.toUnits Ub)⁻¹) * (Unitary.toUnits s)⁻¹ := by
    rw [map_mul, map_mul, map_inv]
    group
  have key' := congrArg Units.val key
  simp only [Units.val_mul, Unitary.val_inv_toUnits_apply, Unitary.val_toUnits_apply] at key'
  have hu' : ‖((Unitary.toUnits s : Aˣ) : A)‖ * ‖(((Unitary.toUnits s)⁻¹ : Aˣ) : A)‖ *
      ‖(X : A) * ((Ub⁻¹ : unitary A) : A) - 1‖ < ρ :=
    (mul_le_of_le_one_left (norm_nonneg _) (norm_toUnits_mul_norm_inv_le_one s)).trans_lt hq
  have hlog := hρ _ hq (Unitary.toUnits s) hu'
  simp only [Unitary.val_inv_toUnits_apply, Unitary.val_toUnits_apply] at hlog
  have hstar : ((s⁻¹ : unitary A) : A) = star (s : A) := by
    rw [← Unitary.star_eq_inv, Unitary.coe_star]
  unfold towerNewCoordC
  rw [hW, towerNewAverageUnits_gaugeTransform_apply F hρ hS U _ g hsmall hi c hc,
    levelFieldN_gaugeTransform g U hi, gaugeTransform_apply]
  simp only [Units.val_mul, Unitary.val_inv_toUnits_apply, Unitary.val_toUnits_apply]
  rw [key', hlog, unitaryConj_apply, hstar, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]

end Tower

end LatticeGauge
