/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedFamiliesCoverChart
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.TorusLimit

/-!
# The local Dirac primitives of a torus and of a cover of it, up to the antiperiodic sign

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13261–13262 ("It identifies every
`M_k(X, B_i(t))`, `X ⊆ U_i`") with prop:rgcov-supported-rows l.13121–13124 (connections agreeing
on the bonds meeting `X̃`), on two tori of sides `N₁ ∣ N₂` whose connections differ over a
covering polymer by the sign gauge of the cover, `e^{iπ ∑_μ ⌊y_μ / N₁⌋}` (the antiperiodic
characters, l.12925–12930). The comparison is `weakenedDiracPrimitive_apply_eq_of_cover`
(termwise on the walks) and the gauge covariance `weakenedDiracPrimitive_gauge`: NO summability,
smallness or majorant hypothesis.

* `IsTorusBlocks.val_div_eq_of_dvd`: `⌊y_μ / N⌋` is constant on the aligned blocks of side
  `a ∣ N`.
* **`weakenedDiracPrimitive_apply_eq_signed_of_cover`**: at every row and column,
  `M(pr₂ X)(r, e) = σ(r) σ(e) M(pr₁ X)(p r, p e)`, for a sign `σ` on the unit blocks equal to the
  sign of the cover over `X` and separating the copies (`hσ`, `hoff`), `p` the reduction of the
  unit blocks.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix
open scoped Kronecker

namespace AffineSignedPerm

/-- **`⌊y_μ / N⌋` is constant on aligned blocks of side `a ∣ N`** (`⌊y / (a m)⌋ =
⌊⌊y / a⌋ / m⌋`; the weighted exponential form at a translate is
`exp_sum_val_div_eq_of_isTorusBlocks`). -/
theorem IsTorusBlocks.val_div_eq_of_dvd {ι B : Type*} {T a N : ℕ} {β : (ι → ZMod T) → B}
    (hβ : IsTorusBlocks a β) (haN : a ∣ N) {y y' : ι → ZMod T} (h : β y = β y') (μ : ι) :
    (y μ).val / N = (y' μ).val / N := by
  obtain ⟨m, rfl⟩ := haN
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, (hβ.2 y y').1 h μ]

section Signed

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {L ℓ₁ sc K₁ K₂ N₁ N₂ : ℕ} [NeZero L] [NeZero ℓ₁] [NeZero sc]
  [NeZero K₁] [NeZero K₂] [NeZero N₁] [NeZero N₂] {B₁ B₂ Bc₁ Bc₂ : Type*} [DecidableEq B₁]
  [Fintype B₁] [DecidableEq B₂] [Fintype B₂] [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂]
  [Finite Bc₂]

/-- HYPOTHESES, said first: the sizes (`sc K_i = N_i`, `N₁ ∣ N₂`, `L ℓ₁ ∣ sc` with odd quotient,
`4 L ℓ₁ < sc`, `3 sc + L ℓ₁ ≤ N_i`); aligned unit blocks `β_i` (onto) and coarse blocks
`π_i ∘ β_i`; a covering polymer `X` of spread at most `K_i - 2`; over `X` (at the reductions of the
lattice sites whose cube lies in `X`): the link field of the top torus is that of the smaller
torus times the gauge link of the sign of the cover (`hz`), the fine and the coarse phases agree
(`hψ`, `hψL`); `hbp`: `p` is the reduction on the unit blocks; `hσ`: `σ` is the sign of the cover
at the unit blocks over `X`; `hoff`: a unit block with `σ ≠ 0` whose reduction lies over `X` lies
over `X`.
**The local Dirac primitive of the top torus is the signed pullback of that of the smaller torus**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13261–13262; prop:rgcov-supported-rows
l.13121–13124; the characters l.12925–12930): `M(pr₂ X)(r, e) = σ(r) σ(e) M(pr₁ X)(p r, p e)` at
EVERY row and column. The sign of the cover is a gauge of the top torus, constant on the coarse
blocks (`IsTorusBlocks.val_div_eq_of_dvd`), so `M₂` is the conjugate by the unit signs of the
primitive at the link field with the sign removed (`weakenedDiracPrimitive_gauge`), which agrees
with `M₁` over `X` (`weakenedDiracPrimitive_apply_eq_of_cover`); off the unit blocks over `X`
both sides vanish (`exists_torusCast_eq_of_weakenedDiracPrimitive_apply_ne_zero`, `hoff`).
NO summability, smallness or majorant hypothesis. -/
theorem weakenedDiracPrimitive_apply_eq_signed_of_cover (hN₁ : sc * K₁ = N₁)
    (hN₂ : sc * K₂ = N₂) (hNT : N₁ ∣ N₂) (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hsc : 4 * (L * ℓ₁) < sc) (hN3₁ : 3 * sc + L * ℓ₁ ≤ N₁) (hN3₂ : 3 * sc + L * ℓ₁ ≤ N₂)
    {β₁ : (Fin (n + 1) → ZMod N₁) → B₁} {β₂ : (Fin (n + 1) → ZMod N₂) → B₂}
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) {π₁ : B₁ → Bc₁} {π₂ : B₂ → Bc₂}
    (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁)) (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (M : ℝ)
    (Γ : Matrix s s ℂ) (a b : ℝ) {X : Finset (Fin (n + 1) → ℤ)}
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂) {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}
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
    {bp : B₂ → B₁} (hbp : ∀ y, β₁ (torusReduce (Fin (n + 1)) hNT y) = bp (β₂ y)) {σu : B₂ → ℂ}
    (hσ : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X →
      σu (β₂ (ZMod.torusCast N₂ x)) = (-1 : ℂ) ^ ∑ μ, (ZMod.torusCast N₂ x μ).val / N₁)
    (hoff : ∀ c, σu c ≠ 0 →
      (∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧ β₁ (ZMod.torusCast N₁ x) = bp c) →
        ∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧ β₂ (ZMod.torusCast N₂ x) = c)
    (r e : B₂ × s) :
    weakenedDiracPrimitive γ w ρ (ZMod.torusCast N₂) L ℓ₁ β₂ M sc Γ cubeNeighbours π₂ ψL₂ a b z₂
        ψ₂ (X.image (ZMod.torusCast K₂)) r e =
      σu r.1 * σu e.1 *
        weakenedDiracPrimitive γ w ρ (ZMod.torusCast N₁) L ℓ₁ β₁ M sc Γ cubeNeighbours π₁ ψL₁ a b
          z₁ ψ₁ (X.image (ZMod.torusCast K₁)) (bp r.1, r.2) (bp e.1, e.2) := by
  subst hN₁ hN₂
  have hLN : L * ℓ₁ ∣ sc * K₁ := hdvd.mul_right K₁
  -- the sign of the cover, a gauge of the top torus that is constant on the coarse blocks
  obtain ⟨hsg, hsgdef⟩ : ∃ hsg : (Fin (n + 1) → ZMod (sc * K₂)) → Circle,
      (fun y : Fin (n + 1) → ZMod (sc * K₂) ↦
        Circle.exp (Real.pi * (∑ μ, (y μ).val / (sc * K₁) : ℕ))) = hsg := ⟨_, rfl⟩
  rw [hsgdef] at hz
  have hval : ∀ y, hsg y = Circle.exp (Real.pi * (∑ μ, (y μ).val / (sc * K₁) : ℕ)) :=
    fun y ↦ (congrFun hsgdef y).symm
  have hsgπ : ∀ y y', π₂ (β₂ y) = π₂ (β₂ y') → hsg y = hsg y' := fun y y' h ↦ by
    rw [hval, hval,
      Finset.sum_congr rfl fun μ _ ↦ IsTorusBlocks.val_div_eq_of_dvd hπ₂ hLN h μ]
  have hsgc : ∀ y, ((hsg y : Circle) : ℂ) = (-1 : ℂ) ^ ∑ μ, (y μ).val / (sc * K₁) := fun y ↦ by
    rw [hval, Circle.coe_exp]
    generalize (∑ μ, (y μ).val / (sc * K₁)) = k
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
  have hm : ∀ l, gaugeLinkField (ZMod.torusCast (sc * K₂)) hsg⁻¹ l *
      gaugeLinkField (ZMod.torusCast (sc * K₂)) hsg l = 1 := fun l ↦ by
    have h := congrFun (gaugeLinkField_mul (n := n) (ZMod.torusCast (sc * K₂)) hsg⁻¹ hsg) l
    rw [inv_mul_cancel, gaugeLinkField_one] at h
    exact h.symm
  -- over `X` the link field with the sign removed is the link field of the smaller torus
  have hz' : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ μ,
      z₁ (linkEquiv (ZMod.torusCast (sc * K₁) x, μ)) =
        (z₂ * fun l ↦ (gaugeLinkField (ZMod.torusCast (sc * K₂)) hsg⁻¹ l : ℂ))
          (linkEquiv (ZMod.torusCast (sc * K₂) x, μ)) := fun x hx μ ↦ by
    have h := hz x hx μ
    simp only [Pi.mul_apply]
    rw [← h, mul_assoc, ← Circle.coe_mul, mul_comm (gaugeLinkField _ hsg _), hm,
      Circle.coe_one, mul_one]
  -- the gauge covariance at the sign of the cover
  have hgauge := weakenedDiracPrimitive_gauge γ w ρ (ZMod.torusCast (sc * K₂)) L ℓ₁ β₂ M sc Γ
    cubeNeighbours π₂ ψL₂ a b
    (z₂ * fun l ↦ (gaugeLinkField (ZMod.torusCast (sc * K₂)) hsg⁻¹ l : ℂ)) ψ₂ hsg κ χ
    (ZMod.torusCast_single _) (X.image (ZMod.torusCast K₂))
  have e1 : (fun e ↦ ψL₂ e * κ e * (χ (π₂ e))⁻¹) = ψL₂ := funext fun e ↦ by
    obtain ⟨y, rfl⟩ := hs₂ e
    rw [hκ, hχ, mul_inv_cancel_right]
  have e2 : ((z₂ * fun l ↦ (gaugeLinkField (ZMod.torusCast (sc * K₂)) hsg⁻¹ l : ℂ)) *
      fun l ↦ (gaugeLinkField (ZMod.torusCast (sc * K₂)) hsg l : ℂ)) = z₂ := funext fun l ↦ by
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← Circle.coe_mul, hm, Circle.coe_one, mul_one]
  have e3 : (fun v : (Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1)) ↦
      ψ₂ v * Circle.toUnits (hsg v.1) * (κ (β₂ v.1))⁻¹) = ψ₂ := funext fun v ↦ by
    rw [hκ, mul_inv_cancel_right]
  rw [e1, e2, e3] at hgauge
  have hzero : ∀ {A C : ℂ}, (A ≠ 0 → False) → (C ≠ 0 → False) → A = C :=
    fun h1 h2 ↦ (not_not.1 h1).trans (not_not.1 h2).symm
  by_cases hP : (∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧
      β₂ (ZMod.torusCast (sc * K₂) x) = r.1) ∧
      ∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧
        β₂ (ZMod.torusCast (sc * K₂) x) = e.1
  · obtain ⟨⟨x, hx, hxr⟩, ⟨x', hx', hxe⟩⟩ := hP
    obtain ⟨r1, r2⟩ := r
    obtain ⟨e1', e2'⟩ := e
    dsimp only at hxr hxe ⊢
    subst hxr hxe
    have hT2 := weakenedDiracPrimitive_apply_eq_of_cover γ w ρ hdvd hodd hsc hN3₁ hN3₂ hβ₁ hβ₂
      hs₁ hs₂ hπ₁ hπ₂ M Γ a b hX₁ hX₂ hz' hψ hψL (Finset.Subset.refl X) hx hx' r2 e2'
    have hb : ∀ x : Fin (n + 1) → ℤ, bp (β₂ (ZMod.torusCast (sc * K₂) x)) =
        β₁ (ZMod.torusCast (sc * K₁) x) := fun x ↦ by rw [← hbp, torusReduce_torusCast]
    have hκc : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X →
        ((κ (β₂ (ZMod.torusCast (sc * K₂) x)) : ℂˣ) : ℂ) =
          σu (β₂ (ZMod.torusCast (sc * K₂) x)) := fun x hx ↦ by
      rw [hκ, hσ x hx, Circle.toUnits_apply, Units.val_mk0, hsgc]
    have hκi : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X →
        (((κ (β₂ (ZMod.torusCast (sc * K₂) x)))⁻¹ : ℂˣ) : ℂ) =
          σu (β₂ (ZMod.torusCast (sc * K₂) x)) := fun x hx ↦ by
      rw [Units.val_inv_eq_inv_val, hκc x hx, hσ x hx, ← inv_pow, inv_neg_one]
    rw [hgauge]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, hb]
    rw [hκi x hx, hκc x' hx', ← hT2]
    ring
  · refine hzero (fun hne ↦ hP
      (exists_torusCast_eq_of_weakenedDiracPrimitive_apply_ne_zero γ w ρ β₂ M Γ π₂ ψL₂ a b z₂
        ψ₂ hX₂ hne)) fun hne ↦ ?_
    have h1 := left_ne_zero_of_mul hne
    obtain ⟨hr, he⟩ := exists_torusCast_eq_of_weakenedDiracPrimitive_apply_ne_zero γ w ρ β₁ M Γ
      π₁ ψL₁ a b z₁ ψ₁ hX₁ (right_ne_zero_of_mul hne)
    exact hP ⟨hoff r.1 (left_ne_zero_of_mul h1) hr, hoff e.1 (right_ne_zero_of_mul h1) he⟩

end Signed

end AffineSignedPerm
