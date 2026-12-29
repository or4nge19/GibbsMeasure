/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.DiracPrimitiveSignedCover
public import GibbsMeasure.Model.AbelianGauge.Renormalization.BarWeakenedMeanFieldCoverChart
public import GibbsMeasure.Model.ChamberDirac.WeakenedFamiliesGauge

/-!
# The weakened mean fields of a torus and of a cover of it, up to the antiperiodic sign

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13261 ("the supported-row lemma
identifies `H_k, H̄_k, Γ_k` at all rows used by ordinary fields and admissible pair endpoints"),
on two tori whose connections differ over a covering polymer by the sign gauge of the cover,
`e^{iπ ∑_μ ⌊y_μ / N₁⌋}` (the spinor period character `χ(w) = (-1)^{w₁+w₂+w₃}`,
l.12925–12930). The comparisons are `weakenedMeanField_apply_eq_of_cover`,
`barWeakenedMeanField_apply_eq_of_cover` (termwise on the walks) and the gauge covariances
`weakenedMeanField_gauge`, `barWeakenedMeanField_gauge`: NO summability, smallness or majorant
hypothesis. The forms of `weakenedDiracPrimitive_apply_eq_signed_of_cover`
(`Renormalization/DiracPrimitiveSignedCover`) for the rows of `H_k` and `H̄_k` over the polymer.

* `exists_coverSign_gauge`: the sign of the cover as a gauge of the top torus with its factors on
  the unit blocks and on the coarse blocks, and the gauge data it leaves unchanged.
* **`weakenedMeanField_apply_eq_signed_of_cover`**,
  **`barWeakenedMeanField_apply_eq_signed_of_cover`**: at the row of the reduction of a lattice
  site `x` over `X` and the column of the unit block of the reduction of a lattice site `x'`
  over `X`, `H₂(t₂) = σ(x) σ(x') H₁(t₁)` and `H̄₂(t₂) = σ(x) σ(x') H̄₁(t₁)`,
  `σ(x) = (-1)^{∑_μ ⌊x_μ / N₁⌋}` read on the top torus.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix
open scoped Kronecker

namespace AffineSignedPerm

/-- **The sign of the cover as a gauge of the top torus** (QED3.tex 31a47c5 l.12925–12930, the
spinor period character): for coarse blocks `π₂ ∘ β₂` of side `a ∣ N₁` on the torus of side `N₂`
and unit blocks `β₂` (onto), the sign `h(y) = e^{iπ ∑_μ ⌊y_μ / N₁⌋}` is constant on the coarse
blocks (`IsTorusBlocks.val_div_eq_of_dvd`), so it factors through the unit blocks (`κ`) and the
coarse blocks (`χ`); its values are `(-1)^{∑_μ ⌊y_μ / N₁⌋}`, the gauge data
`ψ_L κ (χ ∘ π)⁻¹`, `ψ h (κ ∘ β)⁻¹` and `(z · dh⁻¹) · dh` are `ψ_L`, `ψ`, `z`, and a number `c` with
`c · dh(l) = z(l)` is `(z · dh⁻¹)(l)`. -/
theorem exists_coverSign_gauge {n a N₁ N₂ : ℕ} {B₂ Bc₂ : Type*}
    {β₂ : (Fin (n + 1) → ZMod N₂) → B₂} {π₂ : B₂ → Bc₂}
    (hπ₂ : IsTorusBlocks a (π₂ ∘ β₂)) (haN : a ∣ N₁) (hs₂ : Surjective β₂) (ψL₂ : B₂ → ℂˣ)
    (z₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ)
    (ψ₂ : (Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1)) → ℂˣ) :
    ∃ (hsg : (Fin (n + 1) → ZMod N₂) → Circle) (κ : B₂ → ℂˣ) (χ : Bc₂ → ℂˣ),
      (fun y : Fin (n + 1) → ZMod N₂ ↦
        Circle.exp (Real.pi * (∑ μ, (y μ).val / N₁ : ℕ))) = hsg ∧
      (∀ y, ((hsg y : Circle) : ℂ) = (-1 : ℂ) ^ ∑ μ, (y μ).val / N₁) ∧
      (∀ y, ((κ (β₂ y) : ℂˣ) : ℂ) = (-1 : ℂ) ^ ∑ μ, (y μ).val / N₁) ∧
      (∀ y, (((κ (β₂ y))⁻¹ : ℂˣ) : ℂ) = (-1 : ℂ) ^ ∑ μ, (y μ).val / N₁) ∧
      (fun e ↦ ψL₂ e * κ e * (χ (π₂ e))⁻¹) = ψL₂ ∧
      ((z₂ * fun l ↦ (gaugeLinkField (ZMod.torusCast N₂) hsg⁻¹ l : ℂ)) *
        fun l ↦ (gaugeLinkField (ZMod.torusCast N₂) hsg l : ℂ)) = z₂ ∧
      (fun v : (Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1)) ↦
        ψ₂ v * Circle.toUnits (hsg v.1) * (κ (β₂ v.1))⁻¹) = ψ₂ ∧
      ∀ (c : ℂ) l, c * (gaugeLinkField (ZMod.torusCast N₂) hsg l : ℂ) = z₂ l →
        c = (z₂ * fun l ↦ (gaugeLinkField (ZMod.torusCast N₂) hsg⁻¹ l : ℂ)) l := by
  obtain ⟨hsg, hsgdef⟩ : ∃ hsg : (Fin (n + 1) → ZMod N₂) → Circle,
      (fun y : Fin (n + 1) → ZMod N₂ ↦
        Circle.exp (Real.pi * (∑ μ, (y μ).val / N₁ : ℕ))) = hsg := ⟨_, rfl⟩
  have hval : ∀ y, hsg y = Circle.exp (Real.pi * (∑ μ, (y μ).val / N₁ : ℕ)) :=
    fun y ↦ (congrFun hsgdef y).symm
  have hsgπ : ∀ y y', π₂ (β₂ y) = π₂ (β₂ y') → hsg y = hsg y' := fun y y' h ↦ by
    rw [hval, hval,
      Finset.sum_congr rfl fun μ _ ↦ IsTorusBlocks.val_div_eq_of_dvd hπ₂ haN h μ]
  have hsgc : ∀ y, ((hsg y : Circle) : ℂ) = (-1 : ℂ) ^ ∑ μ, (y μ).val / N₁ := fun y ↦ by
    rw [hval, Circle.coe_exp]
    generalize (∑ μ, (y μ).val / N₁) = k
    rw [show ((Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I = (k : ℂ) * (Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  obtain ⟨κ, hκ⟩ : ∃ κ : B₂ → ℂˣ, ∀ y, κ (β₂ y) = Circle.toUnits (hsg y) :=
    ⟨Function.extend β₂ (fun y ↦ Circle.toUnits (hsg y)) 1, fun y ↦
      Function.FactorsThrough.extend_apply
        (fun y y' h ↦ congrArg Circle.toUnits (hsgπ y y' (congrArg π₂ h))) 1 y⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : Bc₂ → ℂˣ, ∀ y, χ (π₂ (β₂ y)) = Circle.toUnits (hsg y) :=
    ⟨Function.extend (π₂ ∘ β₂) (fun y ↦ Circle.toUnits (hsg y)) 1, fun y ↦
      Function.FactorsThrough.extend_apply
        (fun y y' h ↦ congrArg Circle.toUnits (hsgπ y y' h)) 1 y⟩
  have hm : ∀ l, gaugeLinkField (ZMod.torusCast N₂) hsg⁻¹ l *
      gaugeLinkField (ZMod.torusCast N₂) hsg l = 1 := fun l ↦ by
    have h := congrFun (gaugeLinkField_mul (n := n) (ZMod.torusCast N₂) hsg⁻¹ hsg) l
    rw [inv_mul_cancel, gaugeLinkField_one] at h
    exact h.symm
  have hκc : ∀ y, ((κ (β₂ y) : ℂˣ) : ℂ) = (-1 : ℂ) ^ ∑ μ, (y μ).val / N₁ := fun y ↦ by
    rw [hκ, Circle.toUnits_apply, Units.val_mk0, hsgc]
  refine ⟨hsg, κ, χ, hsgdef, hsgc, hκc, fun y ↦ ?_, funext fun e ↦ ?_, funext fun l ↦ ?_,
    funext fun v ↦ ?_, fun c l h ↦ ?_⟩
  · rw [Units.val_inv_eq_inv_val, hκc y, ← inv_pow, inv_neg_one]
  · obtain ⟨y, rfl⟩ := hs₂ e
    rw [hκ, hχ, mul_inv_cancel_right]
  · simp only [Pi.mul_apply]
    rw [mul_assoc, ← Circle.coe_mul, hm, Circle.coe_one, mul_one]
  · rw [hκ, mul_inv_cancel_right]
  · simp only [Pi.mul_apply]
    rw [← h, mul_assoc, ← Circle.coe_mul, mul_comm (gaugeLinkField _ hsg _), hm,
      Circle.coe_one, mul_one]

section Signed

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {L ℓ₁ sc K₁ K₂ N₁ N₂ : ℕ} [NeZero L] [NeZero ℓ₁] [NeZero sc]
  [NeZero K₁] [NeZero K₂] [NeZero N₁] [NeZero N₂] {B₁ B₂ Bc₁ Bc₂ : Type*} [DecidableEq B₁]
  [Fintype B₁] [DecidableEq B₂] [Fintype B₂] [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂]
  [Finite Bc₂]

/-- HYPOTHESES, said first: those of `weakenedCovariance_apply_eq_signed_of_cover` without the
coarse parameter `c` (the sizes, aligned unit blocks onto and coarse blocks, a covering polymer
`X` of spread at most `K_i - 2`; over `X` the link field of the top torus is that of the smaller
torus times the gauge link of the sign of the cover, the fine and coarse phases agree; the
parameters vanish off the reductions of `X` and agree along the lift).
**The rows of the weakened mean field of the top torus are the signed rows of the smaller torus
over the polymer** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13261; the
characters l.12925–12930): at the row of the reduction of a lattice site `x` over `X` (any chamber
label and spin) and the column of the unit block of the reduction of a lattice site `x'` over `X`,
`H₂(t₂) = σ(x) σ(x') H₁(t₁)`, `σ(x) = (-1)^{∑_μ ⌊x_μ / N₁⌋}` read on the top torus
(`weakenedMeanField_gauge` at the sign of the cover, `exists_coverSign_gauge`;
`weakenedMeanField_apply_eq_of_cover`). NO summability, smallness or majorant hypothesis. -/
theorem weakenedMeanField_apply_eq_signed_of_cover (hN₁ : sc * K₁ = N₁)
    (hN₂ : sc * K₂ = N₂) (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hsc : 4 * (L * ℓ₁) < sc) (hN3₁ : 3 * sc + L * ℓ₁ ≤ N₁) (hN3₂ : 3 * sc + L * ℓ₁ ≤ N₂)
    {β₁ : (Fin (n + 1) → ZMod N₁) → B₁} {β₂ : (Fin (n + 1) → ZMod N₂) → B₂}
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) {π₁ : B₁ → Bc₁} {π₂ : B₂ → Bc₂}
    (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁)) (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (M : ℝ)
    (Γ : Matrix s s ℂ) (a b : ℝ) {X : Finset (Fin (n + 1) → ℤ)}
    (hX₁ : ∀ k ∈ X, ∀ k' ∈ X, ∀ ν, |k ν - k' ν| + 2 ≤ K₁)
    (hX₂ : ∀ k ∈ X, ∀ k' ∈ X, ∀ ν, |k ν - k' ν| + 2 ≤ K₂) {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}
    {z₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {z₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ : (Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {ψ₂ : (Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hz : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ μ,
      z₁ (linkEquiv (ZMod.torusCast N₁ x, μ)) *
          (gaugeLinkField (ZMod.torusCast N₂)
            (fun y : Fin (n + 1) → ZMod N₂ ↦ Circle.exp (Real.pi * (∑ μ, (y μ).val / N₁ : ℕ)))
            (linkEquiv (ZMod.torusCast N₂ x, μ)) : ℂ) =
        z₂ (linkEquiv (ZMod.torusCast N₂ x, μ)))
    (hψ : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ σ,
      ψ₁ (ZMod.torusCast N₁ x, σ) = ψ₂ (ZMod.torusCast N₂ x, σ))
    (hψL : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X →
      ψL₁ (β₁ (ZMod.torusCast N₁ x)) = ψL₂ (β₂ (ZMod.torusCast N₂ x)))
    {t₁ : (Fin (n + 1) → ZMod K₁) → ℂ} {t₂ : (Fin (n + 1) → ZMod K₂) → ℂ}
    (ht₁ : ∀ k, k ∉ X.image (ZMod.torusCast K₁) → t₁ k = 0)
    (ht₂ : ∀ k, k ∉ X.image (ZMod.torusCast K₂) → t₂ k = 0)
    (ht : ∀ k ∈ X, t₁ (ZMod.torusCast K₁ k) = t₂ (ZMod.torusCast K₂ k))
    {x x' : Fin (n + 1) → ℤ} (hx : (fun ν ↦ x ν / (sc : ℤ)) ∈ X)
    (hx' : (fun ν ↦ x' ν / (sc : ℤ)) ∈ X) (σ : SignedPerm (Fin (n + 1))) (α α' : s) :
    weakenedMeanField γ w ρ (ZMod.torusCast N₂) L ℓ₁ β₂ M sc Γ cubeNeighbours π₂ ψL₂ a b z₂ ψ₂
        t₂ ((ZMod.torusCast N₂ x, σ), α) (β₂ (ZMod.torusCast N₂ x'), α') =
      (-1 : ℂ) ^ (∑ μ, (ZMod.torusCast N₂ x μ).val / N₁) *
          (-1 : ℂ) ^ (∑ μ, (ZMod.torusCast N₂ x' μ).val / N₁) *
        weakenedMeanField γ w ρ (ZMod.torusCast N₁) L ℓ₁ β₁ M sc Γ cubeNeighbours π₁ ψL₁ a b
          z₁ ψ₁ t₁ ((ZMod.torusCast N₁ x, σ), α) (β₁ (ZMod.torusCast N₁ x'), α') := by
  subst hN₁ hN₂
  obtain ⟨hsg, κ, χ, hsgdef, hsgc, hκc, -, e1, e2, e3, hrem⟩ :=
    exists_coverSign_gauge (N₁ := sc * K₁) hπ₂ (hdvd.mul_right K₁) hs₂ ψL₂ z₂ ψ₂
  rw [hsgdef] at hz
  have hz' : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ μ,
      z₁ (linkEquiv (ZMod.torusCast (sc * K₁) x, μ)) =
        (z₂ * fun l ↦ (gaugeLinkField (ZMod.torusCast (sc * K₂)) hsg⁻¹ l : ℂ))
          (linkEquiv (ZMod.torusCast (sc * K₂) x, μ)) := fun x hx μ ↦ hrem _ _ (hz x hx μ)
  have hgauge := weakenedMeanField_gauge γ w ρ (ZMod.torusCast (sc * K₂)) L ℓ₁ β₂ M sc Γ
    cubeNeighbours π₂ ψL₂ a b
    (z₂ * fun l ↦ (gaugeLinkField (ZMod.torusCast (sc * K₂)) hsg⁻¹ l : ℂ)) ψ₂ hsg κ χ
    (ZMod.torusCast_single _) t₂
  rw [e1, e2, e3] at hgauge
  have hT2 := weakenedMeanField_apply_eq_of_cover γ w ρ hdvd hodd hsc hN3₁ hN3₂ hβ₁ hβ₂ hs₁
    hs₂ hπ₁ hπ₂ M Γ a b hX₁ hX₂ hz' hψ hψL ht₁ ht₂ ht hx hx' σ α α'
  rw [hgauge]
  simp only [gaugeDiag, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Pi.star_apply]
  rw [hsgc, hκc, ← hT2]
  simp only [star_pow, star_neg, star_one]
  ring

/-- HYPOTHESES, said first: those of `weakenedMeanField_apply_eq_signed_of_cover`; `V`, `V'` any
spin matrices.
**The rows of the barred weakened mean field of the top torus are the signed rows of the smaller
torus over the polymer** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13261; the
characters l.12925–12930): `H̄₂(t₂) = σ(x) σ(x') H̄₁(t₁)` at the row of the reduction of `x` and
the column of the unit block of the reduction of `x'`, both over `X`
(`barWeakenedMeanField_gauge` at the sign of the cover, `exists_coverSign_gauge`;
`barWeakenedMeanField_apply_eq_of_cover`). NO summability, smallness or majorant hypothesis. -/
theorem barWeakenedMeanField_apply_eq_signed_of_cover (hN₁ : sc * K₁ = N₁)
    (hN₂ : sc * K₂ = N₂) (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hsc : 4 * (L * ℓ₁) < sc) (hN3₁ : 3 * sc + L * ℓ₁ ≤ N₁) (hN3₂ : 3 * sc + L * ℓ₁ ≤ N₂)
    {β₁ : (Fin (n + 1) → ZMod N₁) → B₁} {β₂ : (Fin (n + 1) → ZMod N₂) → B₂}
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) {π₁ : B₁ → Bc₁} {π₂ : B₂ → Bc₂}
    (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁)) (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (M : ℝ)
    (Γ : Matrix s s ℂ) (a b : ℝ) {X : Finset (Fin (n + 1) → ℤ)}
    (hX₁ : ∀ k ∈ X, ∀ k' ∈ X, ∀ ν, |k ν - k' ν| + 2 ≤ K₁)
    (hX₂ : ∀ k ∈ X, ∀ k' ∈ X, ∀ ν, |k ν - k' ν| + 2 ≤ K₂) {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}
    {z₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {z₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ : (Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {ψ₂ : (Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hz : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ μ,
      z₁ (linkEquiv (ZMod.torusCast N₁ x, μ)) *
          (gaugeLinkField (ZMod.torusCast N₂)
            (fun y : Fin (n + 1) → ZMod N₂ ↦ Circle.exp (Real.pi * (∑ μ, (y μ).val / N₁ : ℕ)))
            (linkEquiv (ZMod.torusCast N₂ x, μ)) : ℂ) =
        z₂ (linkEquiv (ZMod.torusCast N₂ x, μ)))
    (hψ : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ σ,
      ψ₁ (ZMod.torusCast N₁ x, σ) = ψ₂ (ZMod.torusCast N₂ x, σ))
    (hψL : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X →
      ψL₁ (β₁ (ZMod.torusCast N₁ x)) = ψL₂ (β₂ (ZMod.torusCast N₂ x)))
    (V V' : Matrix s s ℂ)
    {t₁ : (Fin (n + 1) → ZMod K₁) → ℂ} {t₂ : (Fin (n + 1) → ZMod K₂) → ℂ}
    (ht₁ : ∀ k, k ∉ X.image (ZMod.torusCast K₁) → t₁ k = 0)
    (ht₂ : ∀ k, k ∉ X.image (ZMod.torusCast K₂) → t₂ k = 0)
    (ht : ∀ k ∈ X, t₁ (ZMod.torusCast K₁ k) = t₂ (ZMod.torusCast K₂ k))
    {x x' : Fin (n + 1) → ℤ} (hx : (fun ν ↦ x ν / (sc : ℤ)) ∈ X)
    (hx' : (fun ν ↦ x' ν / (sc : ℤ)) ∈ X) (σ : SignedPerm (Fin (n + 1))) (α α' : s) :
    barWeakenedMeanField γ w ρ (ZMod.torusCast N₂) L ℓ₁ β₂ M sc Γ cubeNeighbours π₂ ψL₂ a b z₂
        ψ₂ V V' t₂ ((ZMod.torusCast N₂ x, σ), α) (β₂ (ZMod.torusCast N₂ x'), α') =
      (-1 : ℂ) ^ (∑ μ, (ZMod.torusCast N₂ x μ).val / N₁) *
          (-1 : ℂ) ^ (∑ μ, (ZMod.torusCast N₂ x' μ).val / N₁) *
        barWeakenedMeanField γ w ρ (ZMod.torusCast N₁) L ℓ₁ β₁ M sc Γ cubeNeighbours π₁ ψL₁ a b
          z₁ ψ₁ V V' t₁ ((ZMod.torusCast N₁ x, σ), α) (β₁ (ZMod.torusCast N₁ x'), α') := by
  subst hN₁ hN₂
  obtain ⟨hsg, κ, χ, hsgdef, hsgc, -, hκi, e1, e2, e3, hrem⟩ :=
    exists_coverSign_gauge (N₁ := sc * K₁) hπ₂ (hdvd.mul_right K₁) hs₂ ψL₂ z₂ ψ₂
  rw [hsgdef] at hz
  have hz' : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ μ,
      z₁ (linkEquiv (ZMod.torusCast (sc * K₁) x, μ)) =
        (z₂ * fun l ↦ (gaugeLinkField (ZMod.torusCast (sc * K₂)) hsg⁻¹ l : ℂ))
          (linkEquiv (ZMod.torusCast (sc * K₂) x, μ)) := fun x hx μ ↦ hrem _ _ (hz x hx μ)
  have hgauge := barWeakenedMeanField_gauge γ w ρ (ZMod.torusCast (sc * K₂)) L ℓ₁ β₂ M sc Γ
    cubeNeighbours π₂ ψL₂ a b
    (z₂ * fun l ↦ (gaugeLinkField (ZMod.torusCast (sc * K₂)) hsg⁻¹ l : ℂ)) ψ₂ hsg κ χ
    (ZMod.torusCast_single _) V V' t₂
  rw [e1, e2, e3] at hgauge
  have hT2 := barWeakenedMeanField_apply_eq_of_cover γ w ρ hdvd hodd hsc hN3₁ hN3₂ hβ₁ hβ₂ hs₁
    hs₂ hπ₁ hπ₂ M Γ a b hX₁ hX₂ hz' hψ hψL V V' ht₁ ht₂ ht hx hx' σ α α'
  rw [hgauge]
  simp only [gaugeDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hsgc, hκi, ← hT2]
  ring

end Signed

end AffineSignedPerm
