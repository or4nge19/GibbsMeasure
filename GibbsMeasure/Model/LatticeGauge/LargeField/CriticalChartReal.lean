/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSupStar
public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMapConj
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.Semiconj
public import GibbsMeasure.Mathlib.Analysis.Complex.SelfAdjointIdentity
public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChartCovariant
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepRealityBackground

/-!
# The reality of the chart of the retained rows at a background with the layer bound

T. Bałaban, CMP 102 (1985), 277, (45)–(55), p. 285, and (99), p. 292, on configurations with
values in `𝔤^c`: the averaging of CMP 99 (1985), 389, (3.13) is real on configurations with values
in `𝔤`, hence so are the chart of the retained rows, its linearising map and the functional `𝔉`.

* `norm_ofFun_star_covariantGradScaling`: the adjoint is an isometry of the covariant jet norm;
* `weightedWilsonActionC_unitary_star`: the action at a unitary background is conjugation real;
* `exists_structureNewCoordC_star_of_layer`: `Φ(Z⋆) = Φ(Z)⋆` on a ball, at a background with the
  layer bound, on every scaled space with layer weights that the adjoint does not expand;
* `exists_linearizingMap_star_structureNewCoordC_of_layer`: `D(B⋆) = D(B)⋆` for every real `H`
  with (45) and (46);
* `fderiv_apply_semiconj_of_chart`: `𝔉′(x) (σ v) = conj (𝔉′(x) v)` at the real points.
-/

@[expose] public section

open Complex Metric Filter Topology
open scoped ComplexConjugate

namespace LatticeGauge

section Norm

variable {X ι A : Type*} [CStarAlgebra A] [AddGroup X] [Fintype X] [Fintype ι] (e : ι → X)
  (W : LatticeLink X ι → unitary A)

/-- **The adjoint is an isometry of the covariant jet norm**: `‖Z⋆‖ = ‖Z‖`, since `‖a⋆‖ = ‖a‖`
and unitary conjugation is a `⋆`-automorphism, so the covariant difference of `Z⋆` is the adjoint
of that of `Z`. -/
theorem norm_ofFun_star_covariantGradScaling {w : LatticeLink X ι → ℝ} {hw : ∀ l, 0 < w l}
    {w' : LatticeLink X ι × ι → ℝ} {hw' : ∀ k, 0 ≤ w' k}
    (Z : ScaledSup (covariantGradScaling e W w hw w' hw')) :
    ‖ScaledSup.ofFun (covariantGradScaling e W w hw w' hw') (star (ScaledSup.toFun Z))‖ =
      ‖Z‖ := by
  have key (Y : ScaledSup (covariantGradScaling e W w hw w' hw')) :
      ‖ScaledSup.ofFun (covariantGradScaling e W w hw w' hw') (star (ScaledSup.toFun Y))‖ ≤
        ‖Y‖ := by
    refine (ScaledSup.norm_le_iff (norm_nonneg Y)).2 ⟨fun l ↦ ?_, fun k ↦ ?_⟩
    · rw [ScaledSup.toFun_ofFun, Pi.star_apply, norm_star]
      exact ScaledSup.weight_mul_norm_le Y l
    · have hd : (covariantGradScaling e W w hw w' hw').der (ScaledSup.toFun
          (ScaledSup.ofFun (covariantGradScaling e W w hw w' hw') (star (ScaledSup.toFun Y)))) k =
          star ((covariantGradScaling e W w hw w' hw').der (ScaledSup.toFun Y) k) := by
        change Unitary.conjStarAlgAut ℂ A (W ⟨k.1.site, k.2⟩)
            (star (ScaledSup.toFun Y ⟨k.1.site + e k.2, k.1.dir⟩)) - star (ScaledSup.toFun Y k.1) =
          star (Unitary.conjStarAlgAut ℂ A (W ⟨k.1.site, k.2⟩)
            (ScaledSup.toFun Y ⟨k.1.site + e k.2, k.1.dir⟩) - ScaledSup.toFun Y k.1)
        rw [map_star, star_sub]
      rw [hd, norm_star]
      exact ScaledSup.derWeight_mul_norm_le Y k
  refine le_antisymm (key Z) ?_
  have h := key (ScaledSup.ofFun (covariantGradScaling e W w hw w' hw') (star (ScaledSup.toFun Z)))
  rwa [ScaledSup.toFun_ofFun, star_star, ScaledSup.ofFun_toFun] at h

end Norm

section Wilson

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι]
  [LinearOrder ι] (e : ι → X)

/-- **The weighted holomorphic Wilson action at a unitary background is conjugation real** for a
trace with `τ (a⋆) = conj (τ a)` and real weights: `𝒜(W; Z⋆) = conj 𝒜(W; Z)`. The background read
in the units is fixed by `u ↦ (u⋆)⁻¹` (`weightedWilsonActionC_unitsConjHom_star`). -/
theorem weightedWilsonActionC_unitary_star (τ : A →L[ℂ] ℂ) (hτ : ∀ x, τ (star x) = conj (τ x))
    (c : LatticePlaquette X ι → ℂ) (hc : ∀ p, conj (c p) = c p)
    (W : LatticeLink X ι → unitary A) (Z : LatticeLink X ι → A) :
    weightedWilsonActionC e τ c W (fun l ↦ star (Z l)) =
      conj (weightedWilsonActionC e τ c W Z) := by
  have hu (u : Aˣ) : (MonoidHom.smulOneHom : Aˣ →* A).toHomUnits u = u :=
    Units.ext (by simp [MonoidHom.toHomUnits, Units.smul_def])
  have hW : ∀ Y : LatticeLink X ι → A, weightedWilsonActionC e τ c W Y =
      weightedWilsonActionC e τ c (fun l ↦ Unitary.toUnits (W l)) Y := by
    intro Y
    have h : (MonoidHom.smulOneHom : Aˣ →* A).toHomUnits ∘ (fun l ↦ Unitary.toUnits (W l)) =
        (MonoidHom.smulOneHom : unitary A →* A).toHomUnits ∘ W := by
      rw [MonoidHom.toHomUnits_smulOneHom_unitary]
      funext l
      exact hu _
    unfold weightedWilsonActionC
    rw [h]
  have hΘ : (fun l ↦ unitsConjHom (Unitary.toUnits (W l))) = fun l ↦ Unitary.toUnits (W l) :=
    funext fun l ↦ by
      ext
      simp [unitsConjHom_apply, ← Unitary.star_eq_inv, Unitary.coe_star]
  calc weightedWilsonActionC e τ c W (fun l ↦ star (Z l))
      = weightedWilsonActionC e τ c (fun l ↦ unitsConjHom (Unitary.toUnits (W l)))
          (fun l ↦ star (Z l)) := by rw [hW, hΘ]
    _ = conj (weightedWilsonActionC e τ c (fun l ↦ Unitary.toUnits (W l)) Z) :=
        LargeField.weightedWilsonActionC_unitsConjHom_star e τ hτ c hc _ Z
    _ = conj (weightedWilsonActionC e τ c W Z) := by rw [hW]

end Wilson

section Chart

open LargeField Multiscale

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The chart of the retained rows at a background with the layer bound is real on a ball**
(CMP 99 (1985), 389, (3.13)–(3.14): the averaging `Q_j(U, ·)` is real on configurations with values
in `𝔤`): in the regime of `exists_analyticOnNhd_structureNewCoordC_retainedBonds_of_layer`, on every
scaled space whose link weights are at least the layer scale and whose norm the adjoint does not
increase, the chart `Φ` of the retained rows is holomorphic and bounded by `M` on the ball of radius
`ρ`, `Φ 0 = 0`, and `Φ(Z⋆) = Φ(Z)⋆` there. Proof: the identity principle on the self-adjoint part
(`AnalyticOnNhd.apply_star_eq`) on the ball, closed under the adjoint, from the agreement of the
continued rows with the real rows on Hermitian fields near `0`
(`exists_eventually_towerNewCoordC_apply_eq_coe_of_layer`). -/
theorem exists_structureNewCoordC_star_of_layer [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ ρ > 0, ∃ M ≥ 0, ∃ ν₁ : ℕ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      2 * (Fintype.card ι + 1) * L ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      ∀ (P : Type*) [Fintype P]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A),
      (∀ l, layerScale L K Ω l.site ≤ S.weight l) →
      (∀ Z : ScaledSup S, ‖ScaledSup.ofFun S (star (ScaledSup.toFun Z))‖ ≤ ‖Z‖) →
      AnalyticOnNhd ℂ (fun Z : ScaledSup S ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z))
        (ball 0 ρ) ∧
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) 0 = 0 ∧
      (∀ Z ∈ ball (0 : ScaledSup S) ρ,
        ‖structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)‖ ≤ M) ∧
      ∀ Z ∈ ball (0 : ScaledSup S) ρ,
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (star (ScaledSup.toFun Z)) =
          star (structureNewCoordC contourFamily W (retainedBonds L N K Ω)
            (ScaledSup.toFun Z)) := by
  obtain ⟨α₁, hα₁, ρ, hρ, M, hM, ν₁, H1⟩ :=
    exists_analyticOnNhd_structureNewCoordC_retainedBonds_of_layer (ι := ι) (A := A) hL
  obtain ⟨α₃, hα₃, ν₃, H3⟩ :=
    exists_eventually_towerNewCoordC_apply_eq_coe_of_layer (ι := ι) (A := A) hL
  refine ⟨min α₁ α₃, lt_min hα₁ hα₃, ρ, hρ, M, hM, max ν₁ ν₃,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW P _ S hS hSs ↦ ?_⟩
  obtain ⟨han, hzero, hbd⟩ := H1 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ hϱ W α hα
    (hαα.trans (min_le_left _ _)) hW P S hS
  refine ⟨han, hzero, hbd, fun Z hZ ↦ ?_⟩
  have hnest : ∀ j, 1 ≤ j → j < K → Ω (j + 1) ⊆ Ω j := fun j _ hj ↦ hΩ.antitone j hj
  -- every continued row is the real row on Hermitian fields near `0`
  have hrow : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
      ∀ᶠ Y in 𝓝 (0 : FineField ι A L N K),
        towerNewCoordC contourFamily W j (fun l ↦ (Y l : A)) c.1 =
          (towerNewCoord contourFamily W j Y c.1 : A) := by
    intro j c
    have hjK : (j : ℕ) ≤ K := Nat.le_of_lt_succ j.2
    obtain ⟨x₀, hx, hlay⟩ := exists_towerCorner_le_layer_of_mem_retainedBonds hΩ c.2
    exact H3 N K ((le_max_right _ _).trans hN) K Ω hnest ϱ hϱ hΩ.separated_of_one_le W α hα
      (hαα.trans (min_le_right _ _)) j hjK c.1 x₀ hx hlay fun p _ ↦ hW p
  have hev : ∀ᶠ Y in 𝓝 (0 : FineField ι A L N K), ∀ (j : Fin (K + 1))
      (c : retainedBonds L N K Ω j), towerNewCoordC contourFamily W j (fun l ↦ (Y l : A)) c.1 =
        (towerNewCoord contourFamily W j Y c.1 : A) :=
    eventually_all.2 fun j ↦ eventually_all.2 fun c ↦ hrow j c
  have hpre : IsPreconnected ((ScaledSup.equiv S) '' ball (0 : ScaledSup S) ρ) :=
    (convex_ball (0 : ScaledSup S) ρ).isPreconnected.image _
      (ScaledSup.equiv S).continuous.continuousOn
  have h0 : (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ∈
      (ScaledSup.equiv S) '' ball (0 : ScaledSup S) ρ :=
    ⟨0, mem_ball_self hρ, map_zero _⟩
  have hstar : ∀ x ∈ (ScaledSup.equiv S) '' ball (0 : ScaledSup S) ρ,
      star x ∈ (ScaledSup.equiv S) '' ball (0 : ScaledSup S) ρ := by
    rintro _ ⟨Y, hY, rfl⟩
    refine ⟨ScaledSup.ofFun S (star (ScaledSup.toFun Y)), ?_, rfl⟩
    rw [mem_ball_zero_iff] at hY ⊢
    exact (hSs Y).trans_lt hY
  have hf : AnalyticOnNhd ℂ (structureNewCoordC contourFamily W (retainedBonds L N K Ω))
      ((ScaledSup.equiv S) '' ball (0 : ScaledSup S) ρ) := by
    rintro _ ⟨Y, hY, rfl⟩
    exact (han Y hY).comp_of_eq ((ScaledSup.equiv S).symm.analyticAt _)
      ((ScaledSup.equiv S).symm_apply_apply Y)
  have hreal : ∀ᶠ x in 𝓝 (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
      star x = x → star (structureNewCoordC contourFamily W (retainedBonds L N K Ω) x) =
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) x := by
    have hP : Tendsto (fun x : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
        fun l ↦ selfAdjointPartL ℝ A (x l)) (𝓝 0) (𝓝 0) :=
      (continuous_pi fun l ↦ (selfAdjointPartL ℝ A).continuous.comp
        (continuous_apply l)).tendsto' 0 0 (funext fun l ↦ map_zero _)
    filter_upwards [hP.eventually hev] with x hx hxs
    have hxe : (fun l ↦ ((selfAdjointPartL ℝ A (x l) : selfAdjoint A) : A)) = x :=
      funext fun l ↦ by
        have hm : x l ∈ selfAdjoint A := selfAdjoint.mem_iff.2 (congrFun hxs l)
        exact congrArg Subtype.val (selfAdjointPartL_coe (⟨x l, hm⟩ : selfAdjoint A))
    funext j c
    have h := hx j c
    rw [hxe] at h
    change star (towerNewCoordC contourFamily W (j : ℕ) x c) =
      towerNewCoordC contourFamily W (j : ℕ) x c
    rw [h]
    exact selfAdjoint.mem_iff.1 (towerNewCoord contourFamily W (j : ℕ) _ _).2
  exact hf.apply_star_eq hpre h0 hstar hreal ⟨Z, hZ, rfl⟩

/-- **The linearising map of the chart of the retained rows commutes with the adjoint** (CMP 102
(1985), 277, (49)–(55) on `𝔤^c`: `D(A′)` takes values in `𝔤` on configurations with values in
`𝔤`): in the regime of `exists_structureNewCoordC_star_of_layer`, for every scaled space as there
and every real `H` with (45) in the block-sum form and `‖H‖ ≤ η`, the map
`D = linearizingMap (Φ - Φ′(0)) H` satisfies `D(B⋆) = D(B)⋆` on the ball of radius
`b = min (ρ / 8) (1 / (4 K η + 1))`, `K = 24 M / ρ²`. Proof: `linearizingMap_conj_of_fderiv`, with
`Φ′(0) H = 1` from the block-sum form of the derivative at `0`
(`exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer`). -/
theorem exists_linearizingMap_star_structureNewCoordC_of_layer [FiniteDimensional ℂ A] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ ρ > 0, ∃ M ≥ 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      ∀ (P : Type*) [Fintype P]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A),
      (∀ l, layerScale L K Ω l.site ≤ S.weight l) →
      (∀ Z : ScaledSup S, ‖ScaledSup.ofFun S (star (ScaledSup.toFun Z))‖ ≤ ‖Z‖) →
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S) (η : ℝ),
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (b : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) b.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) b.1 : A) = w j b) →
      ‖H‖ ≤ η → (∀ w, ScaledSup.toFun (H (star w)) = star (ScaledSup.toFun (H w))) →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      ∀ B ∈ ball (0 : ScaledSup S) (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))),
        linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
            (ScaledSup.ofFun S (star (ScaledSup.toFun B))) =
          star (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H B) := by
  obtain ⟨α₂, hα₂, ρ, hρ, M, hM, ν₂, H2⟩ :=
    exists_structureNewCoordC_star_of_layer (ι := ι) (A := A) hL
  obtain ⟨α₆, hα₆, ν₆, ϱ₆, H6⟩ :=
    exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer (ι := ι) (A := A) hL
  refine ⟨min α₂ α₆, lt_min hα₂ hα₆, ρ, hρ, M, hM, max ν₂ ν₆,
    max (2 * (Fintype.card ι + 1) * L) ϱ₆,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW P _ S hS hSs H η hH hη hHs ↦ ?_⟩
  intro Φ B hB
  obtain ⟨han, h0, hbd, hst⟩ := H2 N K Mc (le_of_max_le_left hN) ϱ Ω hΩ
    ((le_max_left _ _).trans hϱ) W α hα (hαα.trans (min_le_left _ _)) hW P S hS hSs
  have hFh : ∀ w, fderiv ℂ Φ 0 (H w) = w := fun w ↦
    (H6 N K Mc (le_of_max_le_right hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W α hα
      (hαα.trans (min_le_right _ _)) hW P S (H w)).trans
      (funext fun j ↦ funext fun b ↦ hH w j b)
  obtain ⟨σE, hσE, hσn, -, -⟩ := ScaledSup.exists_starCLM hSs
  have key := linearizingMap_conj_of_fderiv (F := Φ) H hρ han hbd h0 hFh hη σE
    (starL' ℝ : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) ≃L[ℝ]
      ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A)).toContinuousLinearMap
    hσn (fun y ↦ norm_star y) (fun z hz ↦ by rw [hσE]; exact hst z hz)
    (fun w ↦ by rw [hσE, ← hHs w]; rfl) hB
  rw [hσE] at key
  exact key

end Chart

section Functional

/-- **The derivative of the functional of CMP 102 (99) is real at the real points**: for an
antilinear involution `σ`, `T` with `T ∘ σ = ⋆ ∘ T`, `H` with `H (w⋆) = σ (H w)`, `D` with
`D (σ y) = (D y)⋆` on an open set `U`, an action with `𝒜(Z⋆) = conj 𝒜(Z)` and a form with
`P(Z⋆, Z′⋆) = conj P(Z, Z′)`, the functional `𝔉(B) = 𝒜(0) + 𝒜′(0) T B + ½ (P(TB, TB) - 𝒜′(0) T K B)
+ V(B)` with `V` of (80) at `χ(B) = B - H D(B)` (every `K`) satisfies
`𝔉′(x) (σ v) = conj (𝔉′(x) v)` at every `x ∈ U` with `σ x = x`. Proof: `𝔉 = Ψ ∘ T ∘ χ` with
`Ψ = 𝒜 + ½ P - ½ 𝒜″(0)`, real by `fderiv_fderiv_apply_semiconj`; then `fderiv_apply_semiconj`. -/
theorem fderiv_apply_semiconj_of_chart {E Fd Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Fd] [NormedSpace ℂ Fd] [StarAddMonoid Fd] [StarModule ℂ Fd]
    [ContinuousStar Fd] [Star Y] {σ : E →L[ℝ] E}
    (hσ : ∀ (c : ℂ) v, σ (c • v) = starRingEnd ℂ c • σ v) (hσi : Function.Involutive σ)
    {T : E →L[ℂ] Fd} (hT : ∀ x, T (σ x) = star (T x)) {H : Y → E}
    (hH : ∀ w, H (star w) = σ (H w)) {D : E → Y} {U : Set E} (hU : IsOpen U)
    (hD : ∀ y ∈ U, D (σ y) = star (D y)) {Act : Fd → ℂ}
    (hAct : ∀ Z, Act (star Z) = starRingEnd ℂ (Act Z)) {P : Fd →L[ℂ] Fd →L[ℂ] ℂ}
    (hP : ∀ Z Z', P (star Z) (star Z') = starRingEnd ℂ (P Z Z')) (K : E → E) {x : E}
    (hx : x ∈ U) (hσx : σ x = x) (v : E) :
    fderiv ℂ (fun B ↦ Act 0 + fderiv ℂ Act 0 (T B) +
        (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (K B))) +
        (Act 0 + fderiv ℂ Act 0 (T (B - H (D B))) +
          (1 / 2 : ℂ) * P (T (B - H (D B))) (T (B - H (D B))) +
          (Act (T (B - H (D B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (D B))) -
            (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (D B))) (T (B - H (D B)))) -
          Act 0 - fderiv ℂ Act 0 (T B) -
          (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (K B))))) x (σ v) =
      starRingEnd ℂ (fderiv ℂ (fun B ↦ Act 0 + fderiv ℂ Act 0 (T B) +
        (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (K B))) +
        (Act 0 + fderiv ℂ Act 0 (T (B - H (D B))) +
          (1 / 2 : ℂ) * P (T (B - H (D B))) (T (B - H (D B))) +
          (Act (T (B - H (D B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (D B))) -
            (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (D B))) (T (B - H (D B)))) -
          Act 0 - fderiv ℂ Act 0 (T B) -
          (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (K B))))) x v) := by
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : Fd → ℂ, Ψ = fun Z ↦ Act Z + (1 / 2 : ℂ) * P Z Z -
      (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 Z Z := ⟨_, rfl⟩
  -- the conjugations as real continuous linear maps
  let τc : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hτc : ∀ w, τc w = starRingEnd ℂ w := fun w ↦ Complex.conjCLE_apply w
  have hτ : ∀ (c w : ℂ), τc (c • w) = starRingEnd ℂ c • τc w := fun c w ↦ by
    rw [hτc, hτc, smul_eq_mul, smul_eq_mul, map_mul]
  have hτi : Function.Involutive τc := fun w ↦ by rw [hτc, hτc, Complex.conj_conj]
  let σF : Fd →L[ℝ] Fd :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun c Z ↦ by
        rw [RingHom.id_apply, ← Complex.coe_smul, ← Complex.coe_smul, star_smul,
          Complex.star_def, Complex.conj_ofReal]
      cont := continuous_star }
  have hσF : ∀ (c : ℂ) Z, σF (c • Z) = starRingEnd ℂ c • σF Z := fun c Z ↦ star_smul c Z
  have hσFi : Function.Involutive σF := fun Z ↦ star_star Z
  -- the second derivative of the action at `0` is real
  have hQ : ∀ Z Z', fderiv ℂ (fderiv ℂ Act) 0 (star Z) (star Z') =
      starRingEnd ℂ (fderiv ℂ (fderiv ℂ Act) 0 Z Z') := fun Z Z' ↦ by
    have h := fderiv_fderiv_apply_semiconj (𝕜 := ℂ) hσF hτ hσFi hτi (f₁ := Act) (f₂ := Act)
      (x := 0) (Eventually.of_forall fun y ↦ (hAct y).trans (hτc _).symm) Z' Z
    have h0 : σF 0 = 0 := star_zero _
    rw [h0, hτc] at h
    exact h
  have hΨ : ∀ Z, Ψ (star Z) = starRingEnd ℂ (Ψ Z) := fun Z ↦ by
    simp only [hΨdef, hAct, hP, hQ, map_sub, map_add, map_mul, map_div₀, map_one, map_ofNat]
  have key : ∀ F : E → ℂ, (∀ B, F B = Ψ (T (B - H (D B)))) →
      fderiv ℂ F x (σ v) = starRingEnd ℂ (fderiv ℂ F x v) := by
    intro F hF
    have hF' : F = fun B ↦ Ψ (T (B - H (D B))) := funext hF
    subst hF'
    have hloc : ∀ᶠ y in 𝓝 x, Ψ (T (σ y - H (D (σ y)))) = τc (Ψ (T (y - H (D y)))) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ by
        rw [hD y hy, hH, ← map_sub σ, hT, hΨ, hτc]
    have h := fderiv_apply_semiconj (𝕜 := ℂ) hσ hτ hσi hτi
      (f₁ := fun B ↦ Ψ (T (B - H (D B)))) (f₂ := fun B ↦ Ψ (T (B - H (D B)))) hloc v
    rw [hσx, hτc] at h
    exact h
  exact key _ fun B ↦ by simp only [hΨdef]; ring

end Functional

/-- info:
'LatticeGauge.norm_ofFun_star_covariantGradScaling'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_ofFun_star_covariantGradScaling

/-- info:
'LatticeGauge.weightedWilsonActionC_unitary_star'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weightedWilsonActionC_unitary_star

/-- info:
'LatticeGauge.exists_structureNewCoordC_star_of_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_structureNewCoordC_star_of_layer

/-- info:
'LatticeGauge.exists_linearizingMap_star_structureNewCoordC_of_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_linearizingMap_star_structureNewCoordC_of_layer

/-- info:
'LatticeGauge.fderiv_apply_semiconj_of_chart'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_apply_semiconj_of_chart

end LatticeGauge
