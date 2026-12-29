/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceDisjoint
public import GibbsMeasure.Model.AbelianGauge.CubicBackground

/-!
# Boundary characters and free-column lifts for insertion slabs

A spatial boundary character is realised by a closed seam potential, together with the
temporal seam. The resulting flat configuration supplies the background used by the
insertion trace; `cellSection` supplies its local lifts away from the free plaquette.

The printed mixed trace and variance trace of `QED3.tex` at `31a47c5`, labels
`eq:diag-mixed-trace` and `eq:diag-variance-trace`, remain in Divergences row C10-MT.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm Matrix ExteriorAlgebra
open scoped InnerProductSpace

namespace AbelianGauge

/-- Every spatial boundary character and temporal seam have an actual flat configuration.
The spatial seam potential is constructed; no background configuration is assumed. -/
theorem exists_linkField_eq_slabBackground_cubicBackground
    {T : Type*} [AddCommGroup T] [DecidableEq T] (τ : T) {n : ℕ}
    (m : Fin (n + 1) → ℕ) {r : ℝ} (hr : r ≠ 0) (t₀ : T)
    (c : Set.powersetCard (Fin (n + 1)) 1 → ℤ) :
    ∃ β : Configuration (timeSteps τ (torusSteps m)) r 1,
      fieldStrength (timeSteps τ (torusSteps m)) r 1 β = 0 ∧
        linkField β = slabBackground (cubicBackground m c) t₀ := by
  let A : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → ℝ :=
    (r / 2) • seam (n := m) (fun I ↦ (c I : ℝ))
  have hA : coboundary (torusSteps m) 1 A = 0 := by
    dsimp only [A]
    rw [coboundary_smul, coboundary_seam, smul_zero]
  have hbg : (fun b ↦ AddCircle.toCircle (A b : AddCircle r)) =
      cubicBackground m c := by
    have hhalf : AddCircle.toCircle ((r / 2 : ℝ) : AddCircle r) = (-1 : Circle) := by
      apply Subtype.ext
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp,
        show 2 * Real.pi / r * (r / 2) = Real.pi by field_simp,
        Complex.exp_pi_mul_I]
      rfl
    funext b
    have hs : seam (n := m) (fun I ↦ (c I : ℝ)) b =
        (seam (R := ℤ) (n := m) c b : ℝ) := by
      simp only [seam_apply]
      split_ifs <;> simp
    change AddCircle.toCircle (((r / 2) *
      seam (n := m) (fun I ↦ (c I : ℝ)) b : ℝ) : AddCircle r) = _
    rw [hs, mul_comm (r / 2), ← zsmul_eq_mul, AddCircle.coe_zsmul,
      AddCircle.toCircle_zsmul, hhalf]
    rfl
  have h := exists_linkField_eq_slabBackground_of_coboundary_eq_zero
    (τ := τ) (e' := torusSteps m) hr t₀ A hA
  rw [hbg] at h
  exact h

/-- A free spatial plaquette at each time supplies measurable lifts on every local domain,
simultaneously for all slabs and all flux sectors. The flat background is independent of
these choices. The domains need not share a box, a free plaquette, or a bounded union.
This supplies the background and lift instance in the reduction of
[LP1, eq:diag-mixed-trace] at `QED3.tex` (31a47c5):3169–3184;
the complete disjoint kernel trace remains in C10-MT. -/
theorem exists_flat_slabBackground_local_lifts
    {T A : Type*} [AddCommGroup T] [DecidableEq T] (τ : T)
    (m : Fin 2 → ℕ) [∀ i, NeZero (m i)] {r : ℝ} (hr : r ≠ 0) (t₀ : T)
    (χ : Set.powersetCard (Fin 2) 1 → ℤ)
    (D : T → A → Set (CubicalCell (Fin 2 → ℤ) (Fin 2) 2))
    (hfree : ∀ t, ∃ σ₀ : CubicalCell (∀ i, ZMod (m i)) (Fin 2) 2, ∀ a, ∀ σ ∈ D t a,
      (⟨Fintype.linearCombination ℤ (torusSteps m) σ.site, σ.dirs⟩ :
        CubicalCell (∀ i, ZMod (m i)) (Fin 2) 2) ≠ σ₀) :
    ∃ β₀ : Configuration (timeSteps τ (torusSteps m)) r 1,
      fieldStrength (timeSteps τ (torusSteps m)) r 1 β₀ = 0 ∧
        linkField β₀ = slabBackground (cubicBackground m χ) t₀ ∧
      let σ₀ := fun t ↦ Classical.choose (hfree t)
      let sec := fun t ↦ cellSection m (by simp : Fintype.card (Fin 2) = 1 + 1) (σ₀ t)
      let hsec := fun t ↦ periods_cellSection (by simp : Fintype.card (Fin 2) = 1 + 1) (σ₀ t)
      let Ā := fun t x ↦ sectorRep r (sec t) (hsec t)
        (x + configurationSlice τ (torusSteps m) r 1 t β₀)
      (∀ t, Measurable (Ā t)) ∧
        ∀ t x a, IsLiftOn (Fintype.linearCombination ℤ (torusSteps m))
          (x + configurationSlice τ (torusSteps m) r 1 t β₀) Set.univ (D t a)
          (fun b ↦ Ā t x ⟨Fintype.linearCombination ℤ (torusSteps m) b.site, b.dirs⟩) := by
  obtain ⟨β₀, hflat, hbg⟩ :=
    exists_linkField_eq_slabBackground_cubicBackground τ m hr t₀ χ
  refine ⟨β₀, hflat, hbg, ?_⟩
  intro σ₀ sec hsec Ā
  refine ⟨?_, fun t x a ↦ ?_⟩
  · intro t
    exact (sectorRep_cellSection_add_configurationSlice_isLift hr hflat t (σ₀ t)
      (H := ∅) (Set.notMem_empty (σ₀ t))).1
  · exact isLiftOn_sectorRep_cellSection (by simp : Fintype.card (Fin 2) = 1 + 1) (σ₀ t)
      (fun σ hσ ↦ Classical.choose_spec (hfree t) a σ hσ)
      (x + configurationSlice τ (torusSteps m) r 1 t β₀)

end AbelianGauge
