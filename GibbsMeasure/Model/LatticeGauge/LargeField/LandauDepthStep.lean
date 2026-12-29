/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthInstance

/-!
# Depth induction with the incoming gauge equation

The normaliser estimates can use the special unitarity of the incoming twisted field.
It follows from the gauge equation, which must therefore be retained when invoking
the perturbative step. The two bounds are on the jet and on the link values respectively.
-/

@[expose] public section

open Finset ScaledSup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

local notation "A" => Matrix n n ℂ
local notation "X" => ι → ZMod (towerSize L N K)
local notation "SU" => Matrix.specialUnitaryGroup n ℂ

/-- Bounded induction for a fixed representative. At each step the quotient is
prescribed on the new retained set, while the incoming gauge equation is available
on every link. The step and the a priori estimate need only hold through depth `k`. -/
theorem exists_gaugeTransform_twistField_of_normalisedLandauStep
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {M k : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset X} (hΩ : IsDomainSequence L N K M ϱ Ω) (hk : k ≤ K)
    (U V : LevelField ι n L N K) (W : LatticeLink X ι → unitary A) (hW : toUnitaryLevelField U = W)
    (E : ℕ → FineField ι A L N K → Prop) (hE : ∀ Y, E 0 Y)
    {β t S b : ℝ} (hβ : 0 ≤ β) (hβ₂ : β < 2) (hπ : Real.pi * β ≤ t) (hb : b ≤ t)
    (hV : ∀ l, ‖(V l : A) - U l‖ ≤ β) :
    let Δ := truncatedDomains Ω
    let w := fun j l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K (Δ j) l
    let J := fun j (Y : FineField ι A L N K) ↦ ‖ofFun (covariantGradScaling
      (Pi.single · 1) W (w j) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun r ↦ w j r.1 ^ 2) (fun _ ↦ sq_nonneg _)) (fun l ↦ (Y l : A))‖
    let eqn := fun (v : X → SU) Y ↦ toUnitaryLevelField V = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ v)
        (twistField W Y)
    let nc := fun j (v : X → SU) Y ↦ ∀ i ≤ K, ∀ z ∈ levelSites L N K (Δ j) i,
      Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
        towerNewNormalizer F W (twistField W Y) i z = 1
    (∀ j < k, ∀ v Y, eqn v Y → nc j v Y → E j Y → J (j + 1) Y ≤ (L : ℝ) ^ 2 * t →
      ∃ (u : X → SU) (Z : FineField ι A L N K),
        twistField W Z = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Matrix.specialUnitaryGroup.toUnitary ∘ u) (twistField W Y) ∧
        (∀ i ≤ K, ∀ z ∈ levelSites L N K (Δ (j + 1)) i,
          Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
              towerNewNormalizer F W (twistField W Y) i z =
            towerNormalizerQuotient F W (Matrix.specialUnitaryGroup.toUnitary ∘ u)
              (twistField W Y) i z) ∧
        E (j + 1) Z ∧ ∀ l, w (j + 1) l * ‖(Z l : A)‖ ≤ S) →
    (∀ j < k, ∀ v Y, eqn v Y → nc (j + 1) v Y → E (j + 1) Y →
      (∀ l, w (j + 1) l * ‖(Y l : A)‖ ≤ S) → J (j + 1) Y ≤ b) →
    ∃ v Y, eqn v Y ∧ nc k v Y ∧ E k Y ∧ J k Y ≤ t := by
  intro Δ w J eqn nc hP hA
  have he (j : ℕ) (hj : j ≤ K) (Y : FineField ι A L N K) :
      J j Y = ‖ofFun (covariantGradScaling (Pi.single · 1) W
        (fun l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) j (Δ j) l)
        (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun r ↦ ((L : ℝ) ^ linkLayer (Pi.single · 1) j (Δ j) r.1) ^ 2)
        (fun _ ↦ sq_nonneg _)) (fun l ↦ (Y l : A))‖ := by
    have h : linkLayer (Pi.single · 1) K (Δ j) = linkLayer (Pi.single · 1) j (Δ j) := by
      funext l
      unfold linkLayer Δ
      rw [layer_truncatedDomains hj Ω, layer_truncatedDomains hj Ω]
    exact congrArg (fun m : LatticeLink X ι → ℕ ↦ ‖ofFun (covariantGradScaling
      (Pi.single · 1) W (fun l ↦ (L : ℝ) ^ m l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun r ↦ ((L : ℝ) ^ m r.1) ^ 2) (fun _ ↦ sq_nonneg _)) (fun l ↦ (Y l : A))‖) h
  suffices ∀ j ≤ k, ∃ v Y, eqn v Y ∧ nc j v Y ∧ E j Y ∧ J j Y ≤ t from this k le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨v, Y, hv, hn, hy⟩ :=
      exists_gaugeTransform_twistField_and_normaliser_zero F Ω U V hβ hβ₂ hV
    rw [hW] at hv hn hy
    exact ⟨v, Y, hv, hn, hE Y, (he 0 (Nat.zero_le _) Y).trans_le (hy.trans hπ)⟩
  | succ j ih =>
    intro hj
    obtain ⟨v, Y, hv, hn, hy, ht⟩ := ih (by omega)
    have hw := norm_ofFun_covariantGradScaling_truncatedDomains_succ_le
      (hΩ.antitone j (by omega)) W (fun l ↦ (Y l : A))
    have hjy := (he (j + 1) (by omega) Y).trans_le (hw.trans
      (mul_le_mul_of_nonneg_left ((he j (by omega) Y).symm.trans_le ht) (sq_nonneg _)))
    obtain ⟨u, Z, hz, hq, hE', hS⟩ := hP j hj v Y hv hn hy hjy
    obtain ⟨hv', hn'⟩ := gaugeTransform_twistField_and_normaliser_of_quotient F W V v u Y Z
      hv hz hq
    exact ⟨v * u⁻¹, Z, hv', hn', hE', (hA j hj _ _ hv' hn' hE' hS).trans hb⟩

end LatticeGauge.LargeField
