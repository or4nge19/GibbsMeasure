/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CoarsePlaquette
public import Mathlib.Topology.Connected.PathConnected

/-!
# Paths of plaquette holonomies

Two orders of traversal of a rectangle can be joined at a cost of its area
times the cost of a single plaquette. The paths stay in the original group.
A unitary representation measures the radii and need not be faithful.
-/

@[expose] public section

open scoped Pointwise

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing A] [StarRing A] [CStarRing A] {ρ : G →* unitary A}

local notation "B" => (fun (b : G) (r : ℝ) ↦ Set.ofPred fun x : G ↦ ‖(ρ x : A) - ρ b‖ ≤ r)

namespace JoinedIn

variable {a b c d : G} {r s : ℝ}

omit [IsTopologicalGroup G] [CStarRing A] in
theorem trans_unitary (h : JoinedIn (B b r) a b) (k : JoinedIn (B c s) b c) :
    JoinedIn (B c (r + s)) a c := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (show ‖(ρ a : A) - ρ b‖ ≤ r from h.mem.1)
  exact (h.mono fun x hx ↦ (norm_sub_le_norm_sub_add_norm_sub (ρ x : A) (ρ b) (ρ c)).trans
    (add_le_add hx k.mem.1)).trans (k.mono fun _ hy ↦ le_add_of_nonneg_of_le hr hy)

theorem mul_unitary (h : JoinedIn (B b r) a b) (k : JoinedIn (B d s) c d) :
    JoinedIn (B (b * d) (r + s)) (a * c) (b * d) := by
  refine (h.mul k).mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  change ‖(ρ (x * y) : A) - ρ (b * d)‖ ≤ _
  rw [map_mul, map_mul]
  exact (CStarRing.norm_coe_unitary_mul_sub_mul_le _ _ _ _).trans (add_le_add hx hy)

theorem inv_unitary (h : JoinedIn (B b r) a b) :
    JoinedIn (B b⁻¹ r) a⁻¹ b⁻¹ := by
  refine h.inv.mono fun x hx ↦ ?_
  change ‖(ρ x : A) - ρ b⁻¹‖ ≤ r
  change ‖(ρ x⁻¹ : A) - ρ b‖ ≤ r at hx
  rwa [map_inv, ← CStarRing.norm_coe_unitary_inv_sub_inv, inv_inv, ← map_inv]

omit [IsTopologicalGroup G] [CStarRing A] in
theorem refl_unitary (ρ : G →* unitary A) (a : G) :
    JoinedIn {x : G | ‖(ρ x : A) - ρ a‖ ≤ 0} a a :=
  .refl (by simp)

end JoinedIn

namespace LatticeGauge

variable {ι X : Type*} [LinearOrder ι] [AddCommGroup X]

/-- Sliding the two positive sides of a rectangle through one another uses
one plaquette per square, without a lower bound on the torus period. -/
theorem joinedIn_pathHolonomy_rectangle {e : ι → X} {U : LatticeLink X ι → G}
    {δ : ℝ} (h : ∀ p, JoinedIn (B 1 δ) (plaquetteHolonomy e U p) 1)
    {μ ν : ι} (hμν : μ < ν) (m k : ℕ) (x : X) :
    let P := fun (y : X) (i : ι) (j : ℕ) ↦ pathHolonomy e U y (List.replicate j (i, true))
    let a := P x μ m * P (x + m • e μ) ν k
    let b := P x ν k * P (x + k • e ν) μ m
    JoinedIn (B b (m * (k * δ))) a b := by
  intro P
  dsimp only
  have step (x : X) (i : ι) (j : ℕ) :
      P x i (j + 1) = U ⟨x, i⟩ * P (x + e i) i j := by
    simp [P, List.replicate_succ, stepTransport, stepTarget]
  have zero (x : X) (i : ι) : P x i 0 = 1 := rfl
  have strip (x : X) (k : ℕ) :
      JoinedIn (B (P x ν k * U ⟨x + k • e ν, μ⟩) (k * δ))
        (U ⟨x, μ⟩ * P (x + e μ) ν k) (P x ν k * U ⟨x + k • e ν, μ⟩) := by
    induction k generalizing x with
    | zero =>
      simp only [zero, zero_smul, add_zero, one_mul, mul_one, Nat.cast_zero, zero_mul]
      exact JoinedIn.refl_unitary ρ _
    | succ k ih =>
      have q := (h ⟨x, μ, ν, hμν⟩).mul_unitary
        (JoinedIn.refl_unitary ρ (U ⟨x, ν⟩ * U ⟨x + e ν, μ⟩))
      simp only [plaquetteHolonomy, squareHolonomy, one_mul, add_zero, ← mul_assoc,
        inv_mul_cancel_right] at q
      have z := q.mul_unitary (JoinedIn.refl_unitary ρ (P (x + e μ + e ν) ν k))
      rw [add_right_comm x (e μ) (e ν)] at z
      simp only [mul_assoc] at z
      have w := (JoinedIn.refl_unitary ρ (U ⟨x, ν⟩)).mul_unitary (ih (x + e ν))
      have f := z.trans_unitary w
      simp only [step, succ_nsmul, add_comm (k • e ν) (e ν), ← add_assoc, mul_assoc,
        Nat.cast_succ, add_mul, one_mul, add_comm (k * δ) δ]
      rw [add_right_comm x (e μ) (e ν)]
      simpa only [add_zero, zero_add, mul_assoc] using f
  induction m generalizing x with
  | zero =>
    simp only [zero, zero_smul, add_zero, one_mul, mul_one, Nat.cast_zero, zero_mul]
    exact JoinedIn.refl_unitary ρ _
  | succ m ih =>
    have w := (JoinedIn.refl_unitary ρ (U ⟨x, μ⟩)).mul_unitary (ih (x + e μ))
    have z := (strip x k).mul_unitary (JoinedIn.refl_unitary ρ (P (x + e μ + k • e ν) μ m))
    simp only [mul_assoc] at z
    have f := w.trans_unitary z
    simp only [step, succ_nsmul, add_comm (m • e μ) (e μ), ← add_assoc, mul_assoc,
      Nat.cast_succ, add_mul, one_mul]
    rw [add_right_comm x (k • e ν) (e μ)]
    simpa only [add_zero, zero_add, mul_assoc] using f

end LatticeGauge

namespace LatticeGauge

variable {ι : Type*} [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- Passing from straight sides to corrected sides adds the four path radii.
The coarse square may wrap around the torus. -/
theorem joinedIn_plaquetteHolonomy_of_joinedIn_pathHolonomy
    {U : LatticeLink (ι → ZMod (L * N)) ι → G} {V : LatticeLink (ι → ZMod N) ι → G}
    {δ r : ℝ} (h : ∀ p, JoinedIn (B 1 δ) (plaquetteHolonomy (Pi.single · 1) U p) 1)
    (hv : ∀ c : LatticeLink (ι → ZMod N) ι,
      let p := pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
        (List.replicate L (c.dir, true))
      JoinedIn (B p r) (V c) p)
    (q : LatticePlaquette (ι → ZMod N) ι) :
    JoinedIn (B 1 (4 * r + (L : ℝ) ^ 2 * δ)) (plaquetteHolonomy (Pi.single · 1) V q) 1 := by
  obtain ⟨z, μ, ν, hμν⟩ := q
  let P := fun c : LatticeLink (ι → ZMod N) ι ↦ pathHolonomy (Pi.single · 1) U
    (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))
  have hs := joinedIn_pathHolonomy_rectangle h hμν L L (torusBlockCenter L N z)
  have he : JoinedIn (B (P ⟨z, ν⟩ * P ⟨z + Pi.single ν 1, μ⟩) (L * (L * δ)))
      (P ⟨z, μ⟩ * P ⟨z + Pi.single μ 1, ν⟩) (P ⟨z, ν⟩ * P ⟨z + Pi.single ν 1, μ⟩) := by
    simpa only [P, torusBlockCenter_add_single] using hs
  have hc := he.mul_unitary
    (JoinedIn.refl_unitary ρ ((P ⟨z, ν⟩ * P ⟨z + Pi.single ν 1, μ⟩)⁻¹))
  rw [mul_inv_cancel, add_zero, mul_inv_rev, ← mul_assoc, ← mul_assoc] at hc
  have hv' (c) : JoinedIn (B (P c) r) (V c) (P c) := hv c
  have hh := (((hv' ⟨z, μ⟩).mul_unitary (hv' ⟨z + Pi.single μ 1, ν⟩)).mul_unitary
    (hv' ⟨z + Pi.single ν 1, μ⟩).inv_unitary).mul_unitary (hv' ⟨z, ν⟩).inv_unitary
  rw [show 4 * r + (L : ℝ) ^ 2 * δ = r + r + r + r + L * L * δ by ring]
  exact hh.trans_unitary hc

end LatticeGauge
