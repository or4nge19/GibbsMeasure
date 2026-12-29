/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.LocallyConvex.SubmoduleSeparation
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverTangent

/-!
# First variations at a minimum on the closure of a mixed fibre

Separate the image of the retained kernel from the open set of inward
descent steps. Only constraints attained at the minimum enter the support
inequality. This works for the operator norm, including at a multiple
largest singular value.
-/

@[expose] public section

open Filter Topology Finset Matrix.specialUnitaryGroup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L : ℕ} [NeZero L]

local notation "𝔸" => Matrix n n ℂ

/-- A normalized supporting functional at every minimum on the closure of
the exact fibre. It annihilates the joint first variation on the retained
kernel. Its strict sign holds for arbitrary increments on the inactive
coordinates. No constraint qualification at the boundary is required. -/
theorem exists_dual_of_isMinOn_mixedData (hL : 2 ≤ L) :
    ∃ c > 0, ∀ {N : ℕ} [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ → ∀ {k : ℕ}, k ≤ K →
      ∀ ε εl : ℕ → ℝ, (∀ p, ε (plaquetteLayer (Pi.single · 1) k Ω p) ≤ c) →
      let E := LatticeLink (ι → ZMod (towerSize L N K)) ι
      let S := domainWilsonAction (L := L) (N := N) (m := K) (ι := ι) (n := n) Set.univ
      let R := (domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := 𝔸) (Pi.single · 1) 1) L ε εl Ω k Set.univ).preimage
          (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))
      let F := fun (W : LevelField ι n L N K) i b ↦ mixedData (truncatedDomains Ω k) W i b
      ∀ Φ, ∀ U ∈ closure {W ∈ R | F W = Φ},
      IsMinOn S (closure {W ∈ R | F W = Φ}) U →
      let ψ := fun (x : E → Matrix.tracelessSelfAdjoint n) (l : E) ↦
        expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U l
      let P := fun p x ↦ ((plaquetteHolonomy (Pi.single · 1)
        (toUnitaryLevelField (ψ x)) p : unitary 𝔸) : 𝔸) - 1
      let Q := fun l x ↦ plaquetteDivergence (Pi.single · 1) 1 (toUnitaryLevelField (ψ x)) l
      let I := LatticePlaquette (ι → ZMod (towerSize L N K)) ι
      let r := fun p ↦ let j := plaquetteLayer (Pi.single · 1) k Ω p
        ε j * levelSpacing L j ^ 2
      let s := fun l ↦ let j := linkLayer (Pi.single · 1) k Ω l
        εl j * levelSpacing L j ^ 3
      F U = Φ ∧ ∃ f : StrongDual ℝ (ℝ × (I → 𝔸) × (E → 𝔸)),
        f (1, (fun p ↦ P p 0), (fun l ↦ Q l 0)) = 1 ∧
        (∀ v, fderiv ℝ (fun x i b ↦ (F (ψ x) i b : 𝔸)) 0 v = 0 →
          f (fderiv ℝ (S ∘ ψ) 0 v, (fun p ↦ fderiv ℝ (P p) 0 v),
            (fun l ↦ fderiv ℝ (Q l) 0 v)) = 0) ∧
        ∀ d < 0, ∀ A B, (∀ p, ‖P p 0‖ = r p → ‖P p 0 + A p‖ < r p) →
          (∀ l, ‖Q l 0‖ = s l → ‖Q l 0 + B l‖ < s l) → f (d, A, B) < 0 := by
  obtain ⟨c, hc, H⟩ := exists_descent_of_linear (ι := ι) (n := n) hL
  refine ⟨c, hc, ?_⟩
  intro N _ K M ϱ Ω hΩ hϱ k hk ε εl hε E S R F Φ U hu hm ψ P Q I r s
  obtain ⟨he, ht⟩ := H hΩ hϱ hk ε εl hε Φ U hu
  let X := E → Matrix.tracelessSelfAdjoint n
  let Y := ℝ × (I → 𝔸) × (E → 𝔸)
  let D : X →ₗ[ℝ] Y := (fderiv ℝ (S ∘ ψ) 0).toLinearMap.prod
    ((LinearMap.pi fun p ↦ (fderiv ℝ (P p) 0).toLinearMap).prod
      (LinearMap.pi fun l ↦ (fderiv ℝ (Q l) 0).toLinearMap))
  let Z := LinearMap.ker (fderiv ℝ (fun x i b ↦ (F (ψ x) i b : 𝔸)) 0).toLinearMap
  let A := Set.pi {p | ‖P p 0‖ = r p} (fun p ↦ Metric.ball (-P p 0) (r p))
  let B := Set.pi {l | ‖Q l 0‖ = s l} (fun l ↦ Metric.ball (-Q l 0) (s l))
  let G : Set Y := Set.Iio 0 ×ˢ A ×ˢ B
  have hcA : Convex ℝ A := by
    apply convex_pi
    exact fun _ _ ↦ convex_ball _ _
  have hcB : Convex ℝ B := by
    apply convex_pi
    exact fun _ _ ↦ convex_ball _ _
  have hcG : Convex ℝ G := (convex_Iio _).prod (hcA.prod hcB)
  have ho : IsOpen G := isOpen_Iio.prod
    ((isOpen_set_pi (Set.toFinite _) fun _ _ ↦ Metric.isOpen_ball).prod
      (isOpen_set_pi (Set.toFinite _) fun _ _ ↦ Metric.isOpen_ball))
  let y : Y := (1, (fun p ↦ P p 0), (fun l ↦ Q l 0))
  have hy : -y ∈ G := by
    obtain ⟨W, hw, -⟩ := closure_nonempty_iff.mp
      (show (closure {W ∈ R | F W = Φ}).Nonempty from ⟨U, hu⟩)
    exact ⟨neg_one_lt_zero, fun p _ ↦ Metric.mem_ball_self
      ((norm_nonneg _).trans_lt (hw.1 p (LatticePlaquette.meets_univ _ _))),
      fun l _ ↦ Metric.mem_ball_self ((norm_nonneg _).trans_lt (hw.2 l (Or.inl trivial)))⟩
  have hdis : Disjoint (Z.map D : Set Y) G := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨hd, hp, hq⟩
    obtain ⟨W, hw, hf, hl⟩ := (ht v hv).2 hd
      (fun p heq ↦ by
        refine ⟨1, zero_lt_one, ?_⟩
        rw [one_smul, add_comm, ← sub_neg_eq_add, ← dist_eq_norm]
        exact hp p heq)
      (fun l heq ↦ by
        refine ⟨1, zero_lt_one, ?_⟩
        rw [one_smul, add_comm, ← sub_neg_eq_add, ← dist_eq_norm]
        exact hq l heq)
    exact hl.not_ge (hm (subset_closure ⟨hw, hf⟩))
  obtain ⟨f, hf, hZ, hG⟩ :=
    ((Z.map D).disjoint_iff_exists_dual_of_isOpen hcG ho hy).mp hdis
  rw [map_neg, neg_inj] at hf
  refine ⟨he, f, hf, fun v hv ↦ hZ _ ⟨v, hv, rfl⟩, ?_⟩
  intro d hd a b hp hq
  refine hG _ ⟨hd, fun p heq ↦ ?_, fun l heq ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm]
    exact hp p heq
  · rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, add_comm]
    exact hq l heq

end LatticeGauge.LargeField
