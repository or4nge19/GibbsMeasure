/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Poincare
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Pullback
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Pairing finitely supported cochains of `ℤᵈ` with closed integer cochains of a quotient

Let `φ : ℤᵈ → Y` send the unit steps to steps `e'` of `Y` (`φ (x + eᵢ) = φ x + e' i`: the
covering `ℤᵈ → ∏ ℤ/nᵢ`, or a translation). Let `δ` be a real `(k + 1)`-cochain of `ℤᵈ` supported
in a finite set `S` whose codifferential is `q` times an integer `k`-cochain `z` supported in a
finite set `Λ`, in the weak form `⟨δ, d a⟩ = q ⟨z, a⟩` for every real `k`-cochain `a`
([LP1, §7.1]: `d_s* δ = q z(δ)`, `z(δ) ∈ ℤ^Λ`). Then for every closed integer `(k + 1)`-cochain `u`
of `Y`,

`∑_{b ∈ S} δ_b u(φ b) ∈ q ℤ`

(`exists_sum_mul_comp_eq_mul_intCast`): the lift `u ∘ φ` is closed on `ℤᵈ`, hence `d v` for an
integer `v` by the Poincaré lemma (`exists_coboundary_eq`), and `⟨δ, d v⟩ = q ⟨z, v⟩`. This is the
box Poincaré argument of [LP1, §7.1]: for `r q = 2π` the Weyl character `e^{i⟨δ, A⟩}` of a local
operator is invariant under the closed shifts `r u` of the potentials of a quotient
(`exp_sum_mul_comp_eq_one`), so it is a function on the slice quotient `ℝ^{Σ¹}/Γ_s`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §7.1 (the phase `e^{i⟨δ, A⟩}` is well defined on the quotient).
-/

@[expose] public section

open Finset

namespace CubicalCochain

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {Y : Type*} [AddCommGroup Y]
  {e' : ι → Y} {φ : (ι → ℤ) → Y} {k : ℕ}

/-- **A closed integer cochain of a quotient pairs with an admissible finitely supported cochain of
`ℤᵈ` into `q ℤ`** ([LP1, §7.1], the box Poincaré argument). -/
theorem exists_sum_mul_comp_eq_mul_intCast (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e' i)
    {u : CubicalCell Y ι (k + 1) → ℤ} (hu : coboundary e' (k + 1) u = 0)
    (S : Finset (CubicalCell (ι → ℤ) ι (k + 1))) (δ : CubicalCell (ι → ℤ) ι (k + 1) → ℝ) (q : ℝ)
    (Λ : Finset (CubicalCell (ι → ℤ) ι k)) (z : CubicalCell (ι → ℤ) ι k → ℤ)
    (hδ : ∀ a : CubicalCell (ι → ℤ) ι k → ℝ,
      ∑ b ∈ S, δ b * coboundary (fun i ↦ Pi.single i 1) k a b = q * ∑ x ∈ Λ, (z x : ℝ) * a x) :
    ∃ m : ℤ, ∑ b ∈ S, δ b * (u ⟨φ b.site, b.dirs⟩ : ℝ) = q * m := by
  have hlift : coboundary (fun i ↦ Pi.single i 1) (k + 1)
      (fun c : CubicalCell (ι → ℤ) ι (k + 1) ↦ u ⟨φ c.site, c.dirs⟩) = 0 := by
    rw [coboundary_comp hφ u, hu]
    rfl
  obtain ⟨v, hv⟩ := exists_coboundary_eq hlift
  refine ⟨∑ x ∈ Λ, z x * v x, ?_⟩
  have hcast : (fun b : CubicalCell (ι → ℤ) ι (k + 1) ↦ (u ⟨φ b.site, b.dirs⟩ : ℝ)) =
      coboundary (fun i ↦ Pi.single i 1) k (fun x ↦ (v x : ℝ)) := by
    have h := coboundary_map (e := fun i ↦ (Pi.single i 1 : ι → ℤ)) (k := k)
      (Int.castRingHom ℝ) v
    simp only [eq_intCast] at h
    rw [h, hv]
  have h := hδ fun x ↦ (v x : ℝ)
  rw [← hcast] at h
  rw [h]
  push_cast
  rfl

/-- **The Weyl character of an admissible cochain is invariant under closed integer shifts**: for
`r q = 2π`, `e^{i r ∑_{b ∈ S} δ_b u(φ b)} = 1`. -/
theorem exp_sum_mul_comp_eq_one (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e' i)
    {u : CubicalCell Y ι (k + 1) → ℤ} (hu : coboundary e' (k + 1) u = 0)
    (S : Finset (CubicalCell (ι → ℤ) ι (k + 1))) (δ : CubicalCell (ι → ℤ) ι (k + 1) → ℝ)
    {q r : ℝ} (hrq : r * q = 2 * Real.pi)
    (Λ : Finset (CubicalCell (ι → ℤ) ι k)) (z : CubicalCell (ι → ℤ) ι k → ℤ)
    (hδ : ∀ a : CubicalCell (ι → ℤ) ι k → ℝ,
      ∑ b ∈ S, δ b * coboundary (fun i ↦ Pi.single i 1) k a b = q * ∑ x ∈ Λ, (z x : ℝ) * a x) :
    Complex.exp ((r * ∑ b ∈ S, δ b * (u ⟨φ b.site, b.dirs⟩ : ℝ) : ℝ) * Complex.I) = 1 := by
  obtain ⟨m, hm⟩ := exists_sum_mul_comp_eq_mul_intCast hφ hu S δ q Λ z hδ
  rw [hm, ← mul_assoc, hrq]
  have : ((2 * Real.pi * m : ℝ) : ℂ) * Complex.I = m * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

end CubicalCochain
