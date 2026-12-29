/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.StepPullbackGauge
public import GibbsMeasure.Model.LatticeGauge.CornerBox

/-!
# The fold of a field onto a box, in the axial gauge of the box

* `torusDist_site_le_of_inCornerBox`: the plaquettes of a box of side `ℓ` are within `d (ℓ - 1)`
  of its corner;
* `exists_cornerBoxFold_axialGauge`: if the plaquettes of the box of side `ℓ` at `y` are within `δ`
of `1`, the fold of the field onto the box, transformed by the axial gauge of the box pulled back
along the fold, has EVERY plaquette within `δ` of `1` and EVERY link within `d ℓ δ` of `1`, and the
fold agrees with the field on the links of the box.
-/

@[expose] public section

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {G A : Type*} [Group G] [CStarAlgebra A]

omit [LinearOrder ι] in
/-- The `ℓ¹` distance from `y` to `y + j` is at most `∑ j`. -/
theorem torusDist_add_natCast_le {M : ℕ} [NeZero M] (y : ι → ZMod M) (j : ι → ℕ) :
    torusDist y (y + fun κ ↦ (j κ : ZMod M)) ≤ ∑ κ, (j κ : ℝ) := by
  unfold torusDist
  refine Finset.sum_le_sum fun ν _ ↦ ?_
  have h : ((-(j ν : ℤ) : ℤ) : ZMod M) = y ν - (y + fun κ ↦ (j κ : ZMod M)) ν := by
    simp only [Pi.add_apply, Int.cast_neg, Int.cast_natCast]
    ring
  have h2 := natAbs_valMinAbs_le_of_intCast_eq h
  rw [Int.natAbs_neg, Int.natAbs_natCast] at h2
  exact_mod_cast h2

/-- The base point of a plaquette of the box of side `ℓ` at `y` is within `d (ℓ - 1)` of `y`. -/
theorem torusDist_site_le_of_inCornerBox {M ℓ : ℕ} [NeZero M]
    {p : LatticePlaquette (ι → ZMod M) ι} {y : ι → ZMod M} (hp : p.InCornerBox y ℓ) :
    torusDist p.site y ≤ Fintype.card ι * ((ℓ : ℝ) - 1) := by
  obtain ⟨i, hi, -, -⟩ := hp
  rw [← hi, torusDist_comm]
  refine (torusDist_add_natCast_le y fun κ ↦ (i κ : ℕ)).trans ?_
  calc ∑ κ, ((i κ : ℕ) : ℝ) ≤ ∑ _κ : ι, ((ℓ : ℝ) - 1) := Finset.sum_le_sum fun κ _ ↦ by
        have h1 := (i κ).2
        have h2 : ((i κ : ℕ) : ℝ) + 1 ≤ ℓ := by exact_mod_cast h1
        linarith
    _ = Fintype.card ι * ((ℓ : ℝ) - 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The fold onto a box in the axial gauge of the box** (`2 (ℓ - 1) < M`): if every plaquette
of the box of side `ℓ` at `y` is within `δ ≥ 0` of `1` through `φ`, there is a gauge `u` such
that the fold `V` of `U` onto the box, transformed by `u ∘ fold`, has every plaquette within `δ` of
`1` and every link within `d ℓ δ` of `1`, and `V` agrees with `U` on the links of the box; `u y = 1`
and the axial transports of `U^u` from `y` in the box are `1`. -/
theorem exists_cornerBoxFold_axialGauge (φ : G →* unitary A) {M ℓ : ℕ} [NeZero M]
    (hℓ : 2 * (ℓ - 1) < M) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (y : ι → ZMod M)
    (U : LatticeLink (ι → ZMod M) ι → G) {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ p : LatticePlaquette (ι → ZMod M) ι, p.InCornerBox y ℓ →
      ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary A) : A) - 1‖ ≤ δ) :
    ∃ u : (ι → ZMod M) → G,
      (∀ l, ‖((φ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (u ∘ rectFold y fun _ ↦ ℓ - 1)
          (stepPullback (Pi.single · 1) (rectFold y fun _ ↦ ℓ - 1)
            (rectFoldSign y fun _ ↦ ℓ - 1) U) l) : unitary A) : A) - 1‖ ≤
        Fintype.card ι * ℓ * δ) ∧
      (∀ p : LatticePlaquette (ι → ZMod M) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (u ∘ rectFold y fun _ ↦ ℓ - 1)
            (stepPullback (Pi.single · 1) (rectFold y fun _ ↦ ℓ - 1)
              (rectFoldSign y fun _ ↦ ℓ - 1) U)) p) : unitary A) : A) - 1‖ ≤ δ) ∧
      (∀ (j : ι → ℕ), (∀ κ, j κ ≤ ℓ - 1) → ∀ ν, j ν < ℓ - 1 →
        stepPullback (Pi.single · 1) (rectFold y fun _ ↦ ℓ - 1) (rectFoldSign y fun _ ↦ ℓ - 1) U
            ⟨y + fun κ ↦ (j κ : ZMod M), ν⟩ = U ⟨y + fun κ ↦ (j κ : ZMod M), ν⟩) ∧
      u y = 1 ∧ ∀ i : ι → Fin ℓ, cornerBoxTransport o
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) y i = 1 := by
  have hq : ∀ ν : ι, 2 * (fun _ : ι ↦ ℓ - 1) ν < M := fun _ ↦ hℓ
  have hℓM : ℓ ≤ M := by omega
  have hmapP : ∀ (V : LatticeLink (ι → ZMod M) ι → G) (p : LatticePlaquette (ι → ZMod M) ι),
      φ (plaquetteHolonomy (Pi.single · 1) V p) = plaquetteHolonomy (Pi.single · 1) (φ ∘ V) p :=
    fun V p ↦ by simp [plaquetteHolonomy, squareHolonomy]
  have hconj : ∀ g P : G, ‖((φ (g⁻¹ * P * g) : unitary A) : A) - 1‖ =
      ‖((φ P : unitary A) : A) - 1‖ := fun g P ↦ by
    have e := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one (φ g) (φ P)
    rwa [← map_inv, ← map_mul, ← map_mul] at e
  have hconj2 : ∀ g P : G, ‖((φ (g * P * g⁻¹) : unitary A) : A) - 1‖ =
      ‖((φ P : unitary A) : A) - 1‖ := fun g P ↦ by
    simpa only [inv_inv] using hconj g⁻¹ P
  have hinv : ∀ P : G, ‖((φ P⁻¹ : unitary A) : A) - 1‖ = ‖((φ P : unitary A) : A) - 1‖ :=
    fun P ↦ by rw [map_inv, CStarRing.norm_coe_unitary_inv_sub_one]
  obtain ⟨u, hu1, hT⟩ := exists_cornerBoxAxialGauge (G := G) ho ho' hℓM y U
  -- the plaquettes of the box in the axial gauge
  have hUu : ∀ p : LatticePlaquette (ι → ZMod M) ι, p.InCornerBox y ℓ →
      ‖((φ (plaquetteHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) p) :
          unitary A) : A) - 1‖ ≤ δ := fun p hp ↦ by
    rw [plaquetteHolonomy_gaugeTransform, hconj2]
    exact hU p hp
  -- the links of the box in the axial gauge
  have hlink : ∀ (j : ι → ℕ), (∀ κ, j κ ≤ ℓ - 1) → ∀ ν, j ν < ℓ - 1 →
      ‖((φ (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U
        ⟨y + fun κ ↦ (j κ : ZMod M), ν⟩) : unitary A) : A) - 1‖ ≤ Fintype.card ι * ℓ * δ := by
    intro j hj ν hjν
    let i : ι → Fin ℓ := fun κ ↦ ⟨j κ, by have := hj κ; omega⟩
    have h := norm_sub_one_le_of_cornerBoxTransport_eq_one (A := A) ho ho' (c := y)
      (U := φ ∘ gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
      (fun p hp ↦ by rw [← hmapP]; exact hUu p hp) hδ
      (fun i' ↦ by
        unfold cornerBoxTransport
        rw [← map_pathHolonomy]
        exact (congrArg φ (hT i')).trans (map_one φ)) i (μ := ν)
      (by change j ν + 1 < ℓ; omega)
    exact h
  have hW : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (u ∘ rectFold y fun _ ↦ ℓ - 1)
      (stepPullback (Pi.single · 1) (rectFold y fun _ ↦ ℓ - 1) (rectFoldSign y fun _ ↦ ℓ - 1) U) =
      stepPullback (Pi.single · 1) (rectFold y fun _ ↦ ℓ - 1) (rectFoldSign y fun _ ↦ ℓ - 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) :=
    (stepPullback_gaugeTransform (fun x ν ↦ rectFold_add_single hq x ν) u U).symm
  refine ⟨u, fun l ↦ ?_, fun p ↦ ?_, fun j hj ν hjν ↦ ?_, hu1, hT⟩
  · rw [hW]
    exact norm_stepPullback_rectFold_sub_one_le φ _ (mul_nonneg (by positivity) hδ) hlink l
  · rw [hW]
    rcases plaquetteHolonomy_foldRect (a := y) hq
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) p with
      hp | ⟨j, g, hj, h1, h2, hp | hp⟩
    · rw [hp, map_one, OneMemClass.coe_one, sub_self, norm_zero]
      exact hδ
    · have hin : LatticePlaquette.InCornerBox
          ⟨y + fun κ ↦ (j κ : ZMod M), p.dir1, p.dir2, p.dir1_lt_dir2⟩ y ℓ :=
        ⟨fun κ ↦ ⟨j κ, by have := hj κ; omega⟩, rfl, by change j p.dir1 + 1 < ℓ; omega,
          by change j p.dir2 + 1 < ℓ; omega⟩
      rw [hp, hconj]
      exact hUu _ hin
    · have hin : LatticePlaquette.InCornerBox
          ⟨y + fun κ ↦ (j κ : ZMod M), p.dir1, p.dir2, p.dir1_lt_dir2⟩ y ℓ :=
        ⟨fun κ ↦ ⟨j κ, by have := hj κ; omega⟩, rfl, by change j p.dir1 + 1 < ℓ; omega,
          by change j p.dir2 + 1 < ℓ; omega⟩
      rw [hp, hconj, hinv]
      exact hUu _ hin
  · exact (stepPullback_of_eq_one U (rectFoldSign_add_natCast hq hj hjν)).trans
      (congrArg (fun x ↦ U ⟨x, ν⟩) (rectFold_add_natCast hq hj))

end LatticeGauge

/-- info:
'LatticeGauge.exists_cornerBoxFold_axialGauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_cornerBoxFold_axialGauge

/-- info:
'LatticeGauge.torusDist_add_natCast_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusDist_add_natCast_le

/-- info:
'LatticeGauge.torusDist_site_le_of_inCornerBox' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusDist_site_le_of_inCornerBox
