/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthJet
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthRelative

/-!
# The relative Landau retraction on the covariant jet ball

One choice works on the product of the closed jet ball with the real projected
forcing ball. The parameter and link estimates hold up to the boundary. The
normaliser estimate is used only for the input field, independently of the
forcing. Joint analytic dependence is a separate hypothesis on the solution
graph at the point of interest.
-/

@[expose] public section

open Filter Topology Finset Matrix Metric Complex NormedSpace ScaledSup

namespace LatticeGauge.LargeField

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [CStarAlgebra A] [Fintype κ] [DecidableEq κ] {𝔤 : Submodule ℝ A} {L : ℕ} [NeZero L]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- The relative step with a common radius for all depths. The forcing and
the site parameter use ordinary coordinates in the analytic graph and their
scaled norms in the estimates. The variational tests apply to every admissible
class preserved locally by the gauge action, at every interior fixed point. -/
theorem exists_relativeLandauRetraction (b : Module.Basis κ ℝ 𝔤)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ i y, p i (star y) = star (p i y))
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (𝔼 →L[ℂ] 𝔼)) {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cσ * ‖(u : A) - 1‖)
    (hreal : ∀ u i j, starRingEnd ℂ ((σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i) =
      (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i)
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ η > 0, ∃ δ > 0, ∃ ε > 0, ∃ α₀ > 0, ∃ ϱ₀ : ℝ, ∃ ν : ℕ,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) (W : LatticeLink X ι → unitary A),
    IsContourChoice F →
    (∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l))) →
    (∀ l i j, (σ (W l) : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj (W l) (b j : A))) →
    let w := layerScale L K Ω
    (∀ pl : LatticePlaquette X ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤ ε / w pl.site ^ 2) →
    let U := fun l ↦ σ (W l)
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z σ)
    let J := {x : X × κ // x.1 ∈ (univ : Finset X)}
    let R := multiscaleLandauProjection univ L K Ω U Q a
    let D := (torusDiffMatrix U).submatrix id (Subtype.val : J → X × κ)
    let Q' := averageOn univ L K Ω Q
    let hw := fun x ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
    let E := ScaledSupData.ofScale (fun q : J ↦ w q.1.1) (fun _ ↦ hw _) 0
      (fun j ↦ w j.1.1) (fun _ ↦ (hw _).le) 1 D.mulVecLin
    let Y : ScaledSupData ℂ J Empty ℂ := ScaledSupData.ofScale
      (fun q ↦ w q.1.1) (fun _ ↦ hw _) 2 0 (fun _ ↦ le_rfl) 0 0
    let Z : ScaledSupData ℂ (CornerIndex L K Ω univ κ) Empty ℂ := ScaledSupData.ofScale
      (fun q ↦ (w q.1.1)⁻¹) (fun _ ↦ inv_pos.mpr (hw _)) (Fintype.card ι)
      0 (fun _ ↦ le_rfl) 0 0
    let H := J → ℂ
    let G := FineField ι A L N K
    let d := (Fintype.card ι : ℝ)
    let B := ∑ i, ‖(b i : A)‖
    let v := fun l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω l
    let jet := fun y : G ↦ ‖ofFun (covariantGradScaling (Pi.single · 1) W v
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (fun z ↦ v z.1 ^ 2)
      (fun _ ↦ sq_nonneg _)) (fun l ↦ (y l : A))‖
    let s := fun (l : H) (x : X) ↦
      let g := b.equivFun.symm (fun i ↦ (l ⟨(x, i), mem_univ x⟩).re)
      (⟨g, h𝔤 g.2⟩ : selfAdjoint A)
    let u := fun l x ↦ selfAdjoint.expUnitary (-s l x)
    let V := twistField W
    let TN := fun y l ↦ towerNormalizerQuotient F W (u l) (V y)
    let re := fun (l : ScaledSup E) (q : J) ↦ ((toFun l q).re : ℂ)
    let 𝒞 := fun y (l : ScaledSup E) ↦ ofFun Z fun q ↦
      let i := K - layer K Ω q.1.1
      let z := TN y (toFun l) i (towerIndex L N K i q.1.1)
      (Z.weight q)⁻¹ • p q.1.2 (I • localLog ℂ A (z : A)) - (Q' *ᵥ re l) q
    let div := fun y : G ↦ R *ᵥ fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W y q.1.1)
    let data := fun (y : G) (i : Fin (K + 1)) (c : ↥(retainedBonds L N K Ω i)) ↦
      towerNewCoord F W i y c.1
    ∀ (α : ℝ), 0 < α → α ≤ α₀ →
    let xL := η * α / (4 * d)
    let ball := closedBall (0 : ScaledSup E) α
    let T := {f : H | R *ᵥ f = f ∧ star f = f ∧ ‖ofFun Y f‖ ≤ xL}
    let out := {z : G | ∀ j, ‖(z j : A)‖ ≤ 2 * ((η + B) * α)}
    let sol := fun (B' : Set G) (t : G × H) (l : H) (z : G) ↦
      ofFun E l ∈ ball ∧ star l = l ∧ z ∈ B' ∧ V z = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (u l) (V t.1) ∧ div z = t.2 ∧
      (∀ i ≤ K, ∀ a ∈ levelSites L N K Ω i, TN t.1 l i a = 1) ∧ ∀ a ∉ Ω 0, u l a = 1
    ∀ C : Set G, let inputs := {y ∈ C | jet y ≤ 2 * xL}
    ∀ (_hN14c : ∀ y ∈ inputs,
      (∀ l ∈ ball, ∀ i ≤ K, ∀ a ∈ levelSites L N K Ω i,
        let z := TN y (toFun l) i a
        ‖(z : A) - 1‖ < δ ∧ I • localLog ℂ A (z : A) ∈ 𝔤) ∧
      ∀ l ∈ ball, ∀ m ∈ ball, ‖𝒞 y l - 𝒞 y m‖ ≤ η * ‖l - m‖),
    0 < xL ∧ ∃ (l : G × H → H) (r : G × H → G),
    (∀ t ∈ inputs ×ˢ T, sol out t (l t) (r t) ∧
      (∀ m z, sol {y | ∀ j, ‖(y j : A)‖ < Real.pi} t m z →
        m = l t ∧ z = r t) ∧
      ‖ofFun E (l t)‖ ≤ (d * jet t.1 + ‖ofFun Y t.2‖) / η ∧
      (∀ j, w j.site * ‖(r t j : A)‖ ≤ 2 * (d * jet t.1 + B * ‖ofFun E (l t)‖)) ∧
      (div t.1 = t.2 → l t = 0 ∧ r t = t.1) ∧ data (r t) = data t.1 ∧
      ∀ τ : A →L[ℝ] ℝ, (∀ a b, τ (a * b) = τ (b * a)) →
      ∀ P, plaquetteAction (Pi.single · 1) τ P (V (r t)) =
        plaquetteAction (Pi.single · 1) τ P (V t.1)) ∧
    ∀ t ∈ inputs ×ˢ T,
    ∀ (_hN16 : ∀ (m : G × H → H) (z : G × H → G),
      (∀ᶠ q in 𝓝[inputs ×ˢ T] t, sol out q (m q) (z q)) →
      AnalyticWithinAt ℝ m (inputs ×ˢ T) t ∧ AnalyticWithinAt ℝ z (inputs ×ˢ T) t),
    AnalyticWithinAt ℝ l (inputs ×ˢ T) t ∧ AnalyticWithinAt ℝ r (inputs ×ˢ T) t ∧
    (jet t.1 < 2 * xL → div t.1 = t.2 →
      (∀ᶠ q : G × G in 𝓝 (t.1, t.1), q.1 ∈ C →
        ∀ g : X → selfAdjoint A, (∀ x, (g x : A) ∈ 𝔤) →
        V q.2 = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun x ↦ selfAdjoint.expUnitary (-g x)) (V q.1) → q.2 ∈ C) →
      ∀ O ∈ 𝓝[C] t.1, ∀ τ : A →L[ℝ] ℝ, (∀ a b, τ (a * b) = τ (b * a)) → ∀ P,
      let S := fun y ↦ plaquetteAction (Pi.single · 1) τ P (V y)
      let slice := {y ∈ C | div y = t.2 ∧ y ∈ O}
      let fibre := {y | data y = data t.1}
      (IsCriticalConfiguration id S data slice (data t.1) t.1 ↔
        IsCriticalConfiguration id S data C (data t.1) t.1) ∧
      (IsLocalMinOn S (slice ∩ fibre) t.1 ↔ IsLocalMinOn S (C ∩ fibre) t.1)) := by
  classical
  obtain ⟨η, hη, δ, hδ, ε, hε, α₁, hα₁, ϱ₀, ν, step⟩ :=
    existsUnique_relativeLandauStep (ι := ι) b h𝔤 p hp hpb σ hCσ hσ hreal hL ha
  refine ⟨η, hη, δ, hδ, ε, hε, α₁, hα₁,
    max ϱ₀ (2 * Fintype.card ι * L), ν, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hΩ X F W hF hW hσW w hpl U Q J R D Q' hw E Y Z
    H G d B v jet s u V TN re 𝒞 div data α hα hα₀ xL ball T out sol C inputs h14
  have hd : 1 ≤ d := Nat.one_le_cast.mpr Fintype.card_pos
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hx : 0 < xL := by unfold xL; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have budget (t : G × H) (ht : t ∈ inputs ×ˢ T) :
      d * jet t.1 + ‖ofFun Y t.2‖ ≤ η * α := by
    have hx' : xL * (4 * d) = η * α := div_mul_cancel₀ _ (by positivity)
    linarith only [hx', hx.le, mul_le_mul_of_nonneg_left ht.1.2 hd'.le, ht.2.2.2,
      le_mul_of_one_le_left hx.le hd]
  have run (t : G × H) (ht : t ∈ inputs ×ˢ T) :=
    step hN (le_of_max_le_left hϱ) hg hΩ F W hF hW hσW hpl t.1 (ofFun Y t.2) α
      (d * jet t.1) hα.le hα₀ (mul_nonneg hd'.le (norm_nonneg _))
      (budget t ht) (fun j ↦
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (Nat.one_le_cast.mpr (NeZero.pos L)) (le_max_left _ _))
          (norm_nonneg _)).trans
            ((weight_mul_norm_le_covariantGradScaling (Pi.single · 1) W (w := v)
              (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
              (w' := fun z ↦ v z.1 ^ 2) (fun _ ↦ sq_nonneg _) (fun j ↦ (t.1 j : A)) j).trans
                (le_mul_of_one_le_left (norm_nonneg _) hd)))
      (norm_backgroundDivergence_le_covariantGradScaling_linkLayer
        (Pi.single · 1) W t.1 (L := L) K Ω) ht.2.1 ht.2.2.1 (h14 _ ht.1).1 (h14 _ ht.1).2
  let l (t : G × H) : H :=
    if ht : t ∈ inputs ×ˢ T then toFun (run t ht).choose else 0
  let V' (t : G × H) (m : H) := gaugeTransform LatticeLink.site
    (LatticeLink.target (Pi.single · 1)) (u m) (V t.1)
  let arg (t : G × H) (m : H) : G := fun j ↦ Unitary.argSelfAdjoint (V' t m j * (W j)⁻¹)
  let r (t : G × H) := arg t (l t)
  have he (t : G × H) (ht : t ∈ inputs ×ˢ T) : l t = toFun (run t ht).choose :=
    dite_eq_left ht
  have hs (t : G × H) (ht : t ∈ inputs ×ˢ T) : sol out t (l t) (r t) := by
    obtain ⟨⟨hl, hr, hq, hdv⟩, -, -, htwi, hz, -⟩ := (run t ht).choose_spec
    unfold r
    rw [he t ht]
    refine ⟨hl, hr, ?_, htwi, hdv, hq, fun a ha ↦ (ha (by rw [hΩ]; exact mem_univ a)).elim⟩
    intro j
    have hh := budget t ht
    have ht' : d * jet t.1 ≤ η * α := (le_add_of_nonneg_right (norm_nonneg _)).trans hh
    have hw' : 1 ≤ w j.site := one_le_pow₀ (Nat.one_le_cast.mpr (NeZero.pos L))
    refine (le_mul_of_one_le_left (norm_nonneg _) hw').trans ((hz j).trans ?_)
    rw [add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add ht'
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hl) hB)) zero_le_two
  refine ⟨hx, l, r, ?_, ?_⟩
  · intro t ht
    refine ⟨hs t ht, ?_⟩
    obtain ⟨-, hu, hn, -, hz, hfix, hdata, hact⟩ := (run t ht).choose_spec
    unfold r
    rw [he t ht]
    refine ⟨?_, hn, hz, fun he ↦ ⟨congrArg toFun (hfix he).1, (hfix he).2⟩,
      funext fun i ↦ funext (hdata i), hact⟩
    intro m z hm
    obtain ⟨hm₁, hm₂, hm₃, hm₄, hm₅, hm₆, -⟩ := hm
    have ha' : arg t m = z := by
      funext j
      have hh : V' t m = twistField W z := hm₄.symm
      unfold arg
      rw [hh, twistField, mul_inv_cancel_right]
      exact argSelfAdjoint_expUnitary (x := z j) (hm₃ j)
    have hm' := hu (ofFun E m) ⟨hm₁, hm₂, hm₆, by
      change div (arg t m) = t.2
      rwa [ha']⟩
    have hm'' : m = toFun (run t ht).choose := congrArg toFun hm'
    exact ⟨hm'', ha'.symm.trans (congrArg (arg t) hm'')⟩
  · intro t ht hN16
    obtain ⟨hl, hr⟩ := hN16 l r (by
      filter_upwards [self_mem_nhdsWithin] with q hq using hs q hq)
    refine ⟨hl, hr, ?_⟩
    intro hint heq hC O hO τ hτ P
    have hfix : r t = t.1 := by
      unfold r
      rw [he t ht]
      exact ((run t ht).choose_spec.2.2.2.2.2.1 heq).2
    have hc : Continuous jet := continuous_norm_ofFun_covariantGradScaling (Pi.single · 1) W
      (w := v) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (v := fun z ↦ v z.1 ^ 2) (fun _ ↦ sq_nonneg _)
    have hnear : inputs ∈ 𝓝[C] t.1 := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually (gt_mem_nhds hint))]
        with y hy hy'
      exact ⟨hy, le_of_lt hy'⟩
    apply isCriticalConfiguration_iff_of_analytic_relativeLandauStep hg (le_of_max_le_right hϱ)
      hF W ht.1.1 hnear ht.2 div r hr hfix _ O hO τ hτ P
    have hy₀ : Tendsto (fun y : G ↦ y) (𝓝[C] t.1) (𝓝 t.1) := nhdsWithin_le_nhds
    have hj : Tendsto (fun y ↦ (y, t.2)) (𝓝[C] t.1) (𝓝[inputs ×ˢ T] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hy₀.prodMk_nhds tendsto_const_nhds,
        Filter.mem_of_superset hnear fun _ hy ↦ ⟨hy, ht.2⟩⟩
    have hr' : Tendsto (fun y ↦ r (y, t.2)) (𝓝[C] t.1) (𝓝 t.1) := by
      have hh := hr.continuousWithinAt.tendsto.comp hj
      rwa [hfix] at hh
    filter_upwards [hnear, (hy₀.prodMk_nhds hr').eventually hC] with y hy hcy
    obtain ⟨-, -, -, hv, hdiv, hn, hout⟩ := hs (y, t.2) ⟨hy, ht.2⟩
    refine ⟨hcy hy.1 (s (l (y, t.2))) ?_ hv, hdiv, u (l (y, t.2)), hv, hn, hout⟩
    intro x
    exact (b.equivFun.symm (fun i ↦ (l (y, t.2) ⟨(x, i), mem_univ x⟩).re)).property

end LatticeGauge.LargeField
