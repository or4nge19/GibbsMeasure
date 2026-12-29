/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.PerturbationFarProducts

/-!
# The walk series of a perturbation converge at the data of the walk expansion

At the data of `exists_perturbedPolymerKernel_spec` (FBM1 Proposition 4.1 off the real
connections) the majorants of the pieces and of the defects are at most `2^(n+3) C ℓ₁` and
`q = 2^(n+3) (C_C / s + v) C ℓ₁ ≤ 1/2` in one weighted row norm, so for every support `Z` the
series of the walks of support `Z` converges absolutely (`Matrix.summable_polymerKernel`). The
constants are those of the spec: they are chosen before the torus, so the same constants serve
every volume (both tori of an odd cover).

* `window_range_three_mul_div_two`: at the spec's window `J = ⌊3 (s / a) / 2⌋` (`a ∣ s`, `s / a`
  odd, `2 a < s`) the window holds with the margin `a`: `3 s + 4 a + 3 ≤ 4 a J`; it fails at
  `s = a` (`not_window_range_three_mul_div_two_self`).
* `exists_perturbedPolymerKernel_summable`: the walk series converge at every support.
* `exists_summable_walkProd_penalizedOperatorC`: the same at the chain's operators
  `F' = penalizedOperatorC`, `R = chartPenalizedOperatorC`, with the sup range hypothesis
  discharged (`torusSupDist_le_of_penalizedOperatorC_ne_zero`).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix PEquiv
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-- **The window with the margin of the range** at the spec's window: for `a ∣ s` with `s / a`
odd and `2 a < s`, the window `J = ⌊3 (s / a) / 2⌋` satisfies `3 s + 4 a + 3 ≤ 4 a J` (`s / a ≥ 3`,
so `4 a + 2 a + 3 ≤ 3 s`). At the data of `exists_perturbedPolymerKernel_spec` (`4 L ℓ₁ < s_c`)
this is the deeper window `3 s_c + 4 L ℓ₁ + 3 ≤ 4 L ℓ₁ J_c` of the defect level of theorem F.
The margin hypothesis is needed: at `s = a` the window fails
(`not_window_range_three_mul_div_two_self`). -/
theorem window_range_three_mul_div_two {a s : ℕ} [NeZero a] (hdvd : a ∣ s)
    (hodd : Odd (s / a)) (hs : 2 * a < s) : 3 * s + 4 * a + 3 ≤ 4 * (a * (3 * (s / a) / 2)) := by
  refine window_three_mul_div_two hdvd hodd ?_
  obtain ⟨m, rfl⟩ := hdvd
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have hm : 3 ≤ m := by
    by_contra h
    have h' : a * m ≤ a * 2 := Nat.mul_le_mul_left a (by omega)
    generalize a * m = X at h' hs
    omega
  have h3 : a * 3 ≤ a * m := Nat.mul_le_mul_left a hm
  generalize a * m = X at h3 ⊢
  omega

/-- **The window fails without the margin**: at `s = a` (one coarse block per cube side) the
window `⌊3 (s / a) / 2⌋ = 1` does not satisfy `3 s + 4 a + 3 ≤ 4 a J`. -/
theorem not_window_range_three_mul_div_two_self {a : ℕ} [NeZero a] :
    ¬ 3 * a + 4 * a + 3 ≤ 4 * (a * (3 * (a / a) / 2)) := by
  rw [Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne a))]
  omega

/-- **The margin hypotheses are inhabited** at the spec's data `L ℓ₁ = 6`, `s_c = 30`
(`s_c / (L ℓ₁) = 5` odd, `4 · 6 < 30`): the window `J_c = 7` satisfies
`3 · 30 + 4 · 6 + 3 ≤ 4 · 6 · 7`. -/
theorem window_range_three_mul_div_two_six_thirty :
    3 * 30 + 4 * 6 + 3 ≤ 4 * (6 * (3 * (30 / 6) / 2)) :=
  window_range_three_mul_div_two (a := 6) ⟨5, rfl⟩ (by decide) (by norm_num)

section Summable

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The walk series of a perturbation converge** at the data of
`exists_perturbedPolymerKernel_spec` (FBM1 Proposition 4.1 off the real connections): with the
spec's constants, chosen before the torus (the same for every volume), for every support `Z` the
series of the walks of support `Z` of the pieces and defects of `F'` converges absolutely
(`Matrix.summable_polymerKernel` at the majorants `2^(n+3) C ℓ₁` and
`2^(n+3) (C_C / s + v) C ℓ₁ ≤ 1/2`). -/
theorem exists_perturbedPolymerKernel_summable (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (v : ℝ),
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (F' - blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) : ℝ) ≤ v →
      ∀ (R : (Fin (n + 1) → ZMod K) →
        Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1))) × s)
          (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1))) × s) ℂ),
      (∀ k, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
          (R k - chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i)
            (3 * (sc / (L * ℓ₁)) / 2) sc k u Γ φ₁' φL c) : ℝ) ≤ v) →
      (∀ x e, F' x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁) →
      v * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + v) * (C * ℓ₁) ≤ 1 / 2 →
      ∀ Z : Finset κ', Summable fun ω : (j : ℕ) × (Fin (j + 1) → Fin (n + 1) → ZMod K) ↦
        if X' (ω.2 0) ∪ walkSupport X' ω.2 = Z then
          walkProd (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F')
            (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F') ω.2
        else 0 := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ := exists_perturbedPolymerKernel_spec γ w ρ hn
    hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁
    Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr u
      φ₁' φL g δ hδ hu hφ₁ hφL hsmall F' v hV R hR hsupp hvG hrq Z ↦ ?_⟩
  have hall := hspec N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K
    hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr u φ₁' φL g δ hδ hu hφ₁ hφL hsmall F' v hV R hR hsupp
    hvG hrq
  have hP := hall.2.2.1
  have hT := hall.2.2.2.1
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hv : 0 ≤ v := (NNReal.coe_nonneg _).trans hV
  have hC0 : 0 ≤ (2 : ℝ) ^ (n + 3) * (C * ℓ₁) := by positivity
  have hq0 : 0 ≤ (2 : ℝ) ^ (n + 3) * (CC / sc + v) * (C * ℓ₁) :=
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg (by positivity) hv)) (by positivity)
  have hq : (2 : ℝ) ^ (n + 3) * (CC / sc + v) * (C * ℓ₁) ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ r ^ Kc := one_le_pow₀ hr
    calc (2 : ℝ) ^ (n + 3) * (CC / sc + v) * (C * ℓ₁)
        ≤ r ^ Kc * ((2 : ℝ) ^ (n + 3) * (CC / sc + v) * (C * ℓ₁)) := le_mul_of_one_le_left hq0 h1
      _ = (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + v) * (C * ℓ₁) := by ring
      _ ≤ 1 / 2 := hrq
  have hD : weightedRowNorm (expWeight (ϑ / ℓ₁)
      (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1))
      (∑ k, ((1 : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) *
          perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F' k).map (‖·‖)) ≤
      ⟨(2 : ℝ) ^ (n + 3) * (C * ℓ₁), hC0⟩ := by
    simp only [Matrix.one_mul]
    exact NNReal.coe_le_coe.1 hP
  have hT' : weightedRowNorm (expWeight (ϑ / ℓ₁)
      (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1))
      (∑ k, (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F' k).map (‖·‖)) ≤
      ⟨(2 : ℝ) ^ (n + 3) * (CC / sc + v) * (C * ℓ₁), hq0⟩ :=
    NNReal.coe_le_coe.1 hT
  have key := summable_polymerKernel (expWeight_ne_zero _ _)
    (expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1)
    (fun ω : (j : ℕ) × (Fin (j + 1) → Fin (n + 1) → ZMod K) ↦ X' (ω.2 0) ∪ walkSupport X' ω.2) 1
    (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F')
    (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F') hD hT'
    (NNReal.coe_lt_coe.1 (hq.trans_lt (by norm_num))) Z
  simpa only [Matrix.one_mul] using key

/-- **The walk series at the chain's operators converge, on every torus** (the summability
premises of the polymer level of theorem F, the lane's route: not in the print). At the data of
`exists_perturbedPolymerKernel_spec` with `F' = penalizedOperatorC`, the local operators
`R = chartPenalizedOperatorC` at the spec's window, the blocks `π ∘ β₁` of side `L ℓ₁` and
`p = torusCast`, the walk series of the pieces and defects converge at every support. The
constants are chosen before the torus (uniform in the volume); the sup range hypothesis of the
spec is discharged (`torusSupDist_le_of_penalizedOperatorC_ne_zero`). -/
theorem exists_summable_walkProd_penalizedOperatorC (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B₁ Bc : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (N : ℕ) [NeZero N]
      (ℓ₁ : ℕ) [NeZero ℓ₁] (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (π : B₁ → Bc), IsTorusBlocks (L * ℓ₁) (π ∘ β₁) →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ (π ∘ β₁) v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ (π ∘ β₁) v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) -
          gaugeLinkField (ZMod.torusCast N) (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : Bc → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL ((π ∘ β₁) v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (M : ℝ) (ψL : B₁ → ℂˣ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
        (v : ℝ),
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL z ψ cf -
            blockedChamberDirac γ w ρ (ZMod.torusCast N) (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ (π ∘ β₁) v.1) φL) c) : ℝ) ≤ v →
      (∀ k : Fin (n + 1) → ZMod K, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ cf k -
            chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i)
            (3 * (sc / (L * ℓ₁)) / 2) sc k u Γ φ₁' φL c) : ℝ) ≤ v) →
      v * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + v) * (C * ℓ₁) ≤ 1 / 2 →
      ∀ Z : Finset κ', Summable fun ω : (j : ℕ) × (Fin (j + 1) → Fin (n + 1) → ZMod K) ↦
        if X' (ω.2 0) ∪ walkSupport X' ω.2 = Z then
          walkProd
            (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
              (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ cf)
              (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL z ψ cf))
            (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
              (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ cf)
              (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL z ψ cf)) ω.2
        else 0 := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hsum⟩ := exists_perturbedPolymerKernel_summable γ w ρ hn
    hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B₁ Bc} _ _ _ N _ ℓ₁ _ β₁ hβ₁t π hπ φ₁ hL₁
    Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr u
      φ₁' φL g δ hδ hu hφ₁ hφL hsmall M ψL z ψ cf v hV hR hvG hrq Z ↦ ?_⟩
  exact hsum N (ZMod.torusCast N) (ZMod.torusCast_single N) ℓ₁ (π ∘ β₁) hπ β₁ hβ₁t φ₁ hL₁ Γ hΓ
    hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr u φ₁' φL g δ
    hδ hu hφ₁ hφL hsmall (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL z ψ cf) v hV
    (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL z ψ cf) hR
    (fun x e h ↦ torusSupDist_le_of_penalizedOperatorC_ne_zero (L := L) (ℓ₁ := ℓ₁) γ w ρ M Γ hπ ψL
      z ψ cf h) hvG hrq Z

end Summable

end AffineSignedPerm
