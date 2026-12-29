/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedNormaliserBackground
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalPullback
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthRetraction

/-!
# Criticality at the recentred background

T. Bałaban, CMP 102 (1985) 277–309, p. 299, before (141): "To see that `U_k` is a minimum we
apply the whole procedure with the configuration `U_k` instead of `U₀`. We get a functional
`𝔉(A′)` for which the critical configuration is equal to `0`." The fibres of the new data at
`W` through `y₁` and at `W₁ = g · exp (i y₁) W` through `0` differ. A gauge correction with the
prescribed normaliser quotient `R₀` carries the second fibre into the first and keeps the
action. This file owns that reduction, for any colour algebra.

* `levelGaugeN_mul`: the restricted gauges of a product.
* `isCriticalConfiguration_zero_of_background_normalizer`: a gauge-corrected map of the fibres,
  differentiable within the class at `0` and with the normaliser quotient `R₀` on the level sites,
  carries criticality of `y₁` at `W` to criticality of `0` at `W₁`, given the branch of the new
  averages of `W₁` near `0`.
* `exists_analyticAt_argSelfAdjoint_mul_star_of_eq_twistField`: the logarithms of a family
  through `exp (i Y₀) U`, relative to `U`, are analytic and recover the family near the point.
-/

@[expose] public section

open Finset Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K : ℕ}

omit [Fintype ι] [LinearOrder ι] in
/-- The restricted gauge of a product is the product of the restricted gauges. -/
theorem levelGaugeN_mul (u v : (ι → ZMod (towerSize L N K)) → unitary A) {i : ℕ} (hi : i ≤ K) :
    levelGaugeN A L N K (u * v) i = levelGaugeN A L N K u i * levelGaugeN A L N K v i := by
  induction hi using Nat.decreasingInduction with
  | self => rw [levelGaugeN_self, levelGaugeN_self, levelGaugeN_self]
  | of_succ i hiK ih =>
    funext z
    rw [Pi.mul_apply, levelGaugeN_succ (u * v) hiK, levelGaugeN_succ u hiK,
      levelGaugeN_succ v hiK, ih]
    rfl

end LatticeGauge

namespace LatticeGauge.LargeField

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N K M : ℕ} [NeZero L]
  [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

local notation "X" => ι → ZMod (towerSize L N K)

/-- **Criticality of `0` at the recentred background, from a gauge-corrected map of the fibres.**
Let `W₁ = g · exp (i y₁) W`, and let `Ψ`, `h` and `S ∈ 𝓝[C] 0` satisfy, for `t ∈ S`:
`Ψ t ∈ C`, `exp (i Ψ t) W = h t · g⁻¹ · exp (i t) W₁`, and the normaliser quotient of `h t` at
`W` is `R₀ t = a_W(e^{i y₁} W)⁻¹ g⁻¹ a_{W₁}(e^{i t} W₁)⁻¹ g a_W(g⁻¹ e^{i t} W₁)` on the level
sites. If `Ψ 0 = y₁`, `Ψ` is differentiable within `S` at `0` and the new averages of
`exp (i t) W₁` stay within `2` of those of `W₁` on the retained bonds near `0`, then
criticality of `y₁` for the action in the class `C` with the new data at `W` gives criticality of
`0` with the new data at `W₁`. The two new data agree along `Ψ`
(`towerNewAverage_gaugeTransform_eq_of_background_normalizer`), the action is gauge invariant,
and `IsCriticalConfiguration.of_eventually_comp` transports criticality. -/
theorem isCriticalConfiguration_zero_of_background_normalizer
    (hΩ : IsDomainSequence L N K M ϱ Ω) (h0 : Ω 0 = univ) (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (W W₁ : LatticeLink X ι → unitary A) (g : X → unitary A) (y₁ : FineField ι A L N K)
    (hW₁ : W₁ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g
      (twistField W y₁))
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (P : Finset (LatticePlaquette X ι))
    (C S : Set (FineField ι A L N K)) (hC : (0 : FineField ι A L N K) ∈ C) (hS : S ∈ 𝓝[C] 0)
    (Ψ : FineField ι A L N K → FineField ι A L N K)
    (h : FineField ι A L N K → X → unitary A) (hΨ : Ψ 0 = y₁)
    (hd : DifferentiableWithinAt ℝ Ψ S 0)
    (hsol : ∀ t ∈ S, Ψ t ∈ C ∧
      twistField W (Ψ t) = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (h t) (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g⁻¹
          (twistField W₁ t)) ∧
      ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
        towerNormalizerQuotient F W (h t) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) g⁻¹ (twistField W₁ t)) i z =
        (towerNewNormalizer F W (twistField W y₁) i z)⁻¹ * levelGaugeN A L N K g⁻¹ i z *
          (towerNewNormalizer F W₁ (twistField W₁ t) i z)⁻¹ *
          (levelGaugeN A L N K g⁻¹ i z)⁻¹ *
          towerNewNormalizer F W (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) g⁻¹ (twistField W₁ t)) i z)
    (hbr : ∀ᶠ t in 𝓝 (0 : FineField ι A L N K), ∀ (i : Fin (K + 1))
      (b : ↥(retainedBonds L N K Ω i)),
      ‖(towerNewAverage F W₁ (twistField W₁ t) i b.1 : A) - levelFieldN A L N K W₁ i b.1‖ < 2) :
    let data := fun (U : LatticeLink X ι → unitary A) (y : FineField ι A L N K)
      (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) ↦ towerNewCoord F U i y b.1
    IsCriticalConfiguration id (fun y ↦ plaquetteAction (Pi.single · 1) τ P (twistField W y))
      (data W) C (data W y₁) y₁ →
    IsCriticalConfiguration id (fun y ↦ plaquetteAction (Pi.single · 1) τ P (twistField W₁ y))
      (data W₁) C (data W₁ 0) 0 := by
  intro data hcrit
  obtain ⟨O, hO, hOS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hS
  have hX₀ : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g⁻¹ W₁ =
      twistField W y₁ := by
    rw [hW₁, gaugeTransform_inv_gaugeTransform]
  let T := {y | y ∈ C ∧ data W₁ y = data W₁ 0}
  have hdT : DifferentiableWithinAt ℝ Ψ T 0 :=
    (differentiableWithinAt_inter hO).1 (hd.mono fun y hy ↦ hOS ⟨hy.2, hy.1.1⟩)
  refine hcrit.of_eventually_comp hC rfl hΨ hdT ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO,
    mem_nhdsWithin_of_mem_nhds hbr] with y hy hyO hyb
  obtain ⟨hΨC, htw, hq⟩ := hsol y (hOS ⟨hyO, hy.1⟩)
  have htw' : twistField W (Ψ y) = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (h y * g⁻¹) (twistField W₁ y) := by
    rw [htw, gaugeTransform_mul]
  refine ⟨hΨC, ?_, ?_⟩
  · -- the new averages of `exp (i y) W₁` are those of `W₁` on the retained bonds
    have hV : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        towerNewAverage F W₁ (twistField W₁ y) i b.1 = towerNewAverage F W₁ W₁ i b.1 := by
      intro i b
      have hdat : towerNewCoord F W₁ i y b.1 = towerNewCoord F W₁ i 0 b.1 :=
        congrFun (congrFun hy.2 i) b
      rw [towerNewCoord_zero, Pi.zero_apply] at hdat
      have hexp := Unitary.expUnitary_eq_mul_inv
        (towerNewAverage F W₁ (twistField W₁ y) i b.1) (levelFieldN A L N K W₁ i b.1) (hyb i b)
      have hdat' : Unitary.argSelfAdjoint (towerNewAverage F W₁ (twistField W₁ y) i b.1 *
          star (levelFieldN A L N K W₁ i b.1)) = 0 := hdat
      rw [hdat', selfAdjoint.expUnitary_zero] at hexp
      rw [towerNewAverage_self]
      have h1 := congrArg (· * levelFieldN A L N K W₁ i b.1) hexp
      simp only [one_mul, mul_assoc, Unitary.star_mul_self, mul_one] at h1
      exact h1.symm
    have hP : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
        (towerNewNormalizer F W (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) (h y * g⁻¹) (twistField W₁ y)) i z)⁻¹ *
          levelGaugeN A L N K (h y * g⁻¹) i z * towerNewNormalizer F W₁ (twistField W₁ y) i z =
        (towerNewNormalizer F W (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) g⁻¹ W₁) i z)⁻¹ *
          levelGaugeN A L N K g⁻¹ i z * towerNewNormalizer F W₁ W₁ i z := by
      intro i hi z hz
      have hq' := hq i hi z hz
      rw [towerNormalizerQuotient, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply,
        ← gaugeTransform_mul] at hq'
      rw [hX₀, towerNewNormalizer_self, Pi.one_apply, mul_one, levelGaugeN_mul _ _ hi,
        Pi.mul_apply]
      calc _ = ((towerNewNormalizer F W (gaugeTransform LatticeLink.site
              (LatticeLink.target (Pi.single · 1)) (h y * g⁻¹) (twistField W₁ y)) i z)⁻¹ *
            levelGaugeN A L N K (h y) i z * towerNewNormalizer F W (gaugeTransform
              LatticeLink.site (LatticeLink.target (Pi.single · 1)) g⁻¹ (twistField W₁ y)) i z) *
            (towerNewNormalizer F W (gaugeTransform LatticeLink.site
              (LatticeLink.target (Pi.single · 1)) g⁻¹ (twistField W₁ y)) i z)⁻¹ *
            levelGaugeN A L N K g⁻¹ i z * towerNewNormalizer F W₁ (twistField W₁ y) i z := by
            group
        _ = _ := by
          rw [hq']
          group
    have hE : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) z,
        (z = b.1.site ∨ z = b.1.target (Pi.single · 1)) → (i : ℕ) = K →
        z ∉ levelSites L N K Ω i →
        levelGaugeN A L N K (h y * g⁻¹) i z = levelGaugeN A L N K g⁻¹ i z := by
      intro i b z hz hi hn
      have hn₀ : ∀ w : X → unitary A, levelGaugeN A L N K w i z = 1 := fun w ↦
        levelGaugeN_eq_one_of_exterior hΩ w (fun x hx ↦ (hx (h0 ▸ mem_univ x)).elim) i b z hz
          hi hn
      rw [hn₀, hn₀]
    funext i b
    have hc := towerNewAverage_gaugeTransform_eq_of_background_normalizer F W W₁ hΩ hϱ hF
      (h y * g⁻¹) g⁻¹ (twistField W₁ y) W₁ hP hV hE i b
    rw [hX₀] at hc
    change Unitary.argSelfAdjoint (towerNewAverage F W (twistField W (Ψ y)) i b.1 *
        (levelFieldN A L N K W i b.1)⁻¹) =
      Unitary.argSelfAdjoint (towerNewAverage F W (twistField W y₁) i b.1 *
        (levelFieldN A L N K W i b.1)⁻¹)
    rw [htw', hc]
  · change plaquetteAction (Pi.single · 1) τ P (twistField W (Ψ y)) =
      plaquetteAction (Pi.single · 1) τ P (twistField W₁ y)
    rw [htw', plaquetteAction_gaugeTransform_of_trace _ τ hτ]

omit [LinearOrder ι] in
variable (A) in
/-- **The logarithmic chart through a twisted point.** There is `r > 0` such that for every
family `V` analytic at `x` with `V x = exp (i Y₀) U` and `‖Y₀‖ < r` on every link, the
logarithms `Y y = arg (V y U⋆)` are analytic at `x` with `Y x = Y₀`, `exp (i Y y) U = V y` near
`x`, and `‖V y U⋆ - 1‖ < s` near `x` for every `s` exceeding `‖Y₀‖` on every link. -/
theorem exists_analyticAt_argSelfAdjoint_mul_star_of_eq_twistField :
    ∃ r > 0, ∀ {Λ : Type*} [Fintype Λ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (U : LatticeLink Λ ι → unitary A) {V : E → LatticeLink Λ ι → unitary A} {x : E},
      (∀ l, AnalyticAt ℝ (fun y ↦ (V y l : A)) x) → ∀ Y₀ : LatticeLink Λ ι → selfAdjoint A,
      V x = twistField U Y₀ → (∀ l, ‖(Y₀ l : A)‖ < r) →
      AnalyticAt ℝ (fun y l ↦ Unitary.argSelfAdjoint (V y l * star (U l))) x ∧
      (fun l ↦ Unitary.argSelfAdjoint (V x l * star (U l))) = Y₀ ∧
      (∀ᶠ y in 𝓝 x, twistField U (fun l ↦ Unitary.argSelfAdjoint (V y l * star (U l))) = V y) ∧
      ∀ s : ℝ, (∀ l, ‖(Y₀ l : A)‖ < s) →
        ∀ᶠ y in 𝓝 x, ∀ l, ‖((V y l * star (U l) : unitary A) : A) - 1‖ < s := by
  obtain ⟨ra, hra, harg⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  refine ⟨min ra 2, by positivity, ?_⟩
  intro Λ _ E _ _ U V x hV Y₀ h₀ hY₀
  have hY₂ (l : LatticeLink Λ ι) : ‖(Y₀ l : A)‖ < 2 := (hY₀ l).trans_le (min_le_right _ _)
  have h₁ (l : LatticeLink Λ ι) : V x l * star (U l) = selfAdjoint.expUnitary (Y₀ l) := by
    rw [h₀, Unitary.star_eq_inv]
    exact mul_inv_cancel_right _ _
  have h₂ (l : LatticeLink Λ ι) :
      ‖((V x l * star (U l) : unitary A) : A) - 1‖ ≤ ‖(Y₀ l : A)‖ := by
    rw [h₁]
    exact Unitary.norm_expUnitary_sub_one_le _
  have ha (l : LatticeLink Λ ι) :
      AnalyticAt ℝ (fun y ↦ ((V y l * star (U l) : unitary A) : A)) x := by
    simp only [Submonoid.coe_mul]
    exact (hV l).mul analyticAt_const
  have hev (s : ℝ) (hs : ∀ l, ‖(Y₀ l : A)‖ < s) :
      ∀ᶠ y in 𝓝 x, ∀ l, ‖((V y l * star (U l) : unitary A) : A) - 1‖ < s :=
    eventually_all.mpr fun l ↦ ((ha l).continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds ((h₂ l).trans_lt (hs l)))
  refine ⟨analyticAt_pi_iff.mpr fun l ↦ AnalyticAt.of_coe_selfAdjoint
    (harg (ha l) ((h₂ l).trans_lt ((hY₀ l).trans_le (min_le_left _ _)))), ?_, ?_, hev⟩
  · funext l
    rw [h₁]
    exact argSelfAdjoint_expUnitary ((hY₂ l).trans (by linarith [Real.pi_gt_three]))
  · filter_upwards [hev 2 hY₂] with y hy
    funext l
    have h' : ‖((V y l : A) - U l)‖ < 2 := by
      rw [Unitary.norm_sub_eq]
      exact hy l
    change selfAdjoint.expUnitary (Unitary.argSelfAdjoint (V y l * star (U l))) * U l = V y l
    rw [Unitary.expUnitary_eq_mul_inv _ _ h', mul_assoc, Unitary.star_mul_self, mul_one]

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.levelGaugeN_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelGaugeN_mul

/-- info:
'LatticeGauge.LargeField.isCriticalConfiguration_zero_of_background_normalizer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.isCriticalConfiguration_zero_of_background_normalizer

/-- info:
'LatticeGauge.LargeField.exists_analyticAt_argSelfAdjoint_mul_star_of_eq_twistField' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_analyticAt_argSelfAdjoint_mul_star_of_eq_twistField
