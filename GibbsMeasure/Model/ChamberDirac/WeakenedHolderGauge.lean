/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.WeakenedPrimitiveGauge
public import GibbsMeasure.Model.ChamberDirac.WeakenedHolderPerturbation

/-!
# The weakened families near a locally gauge-trivial connection, with their Hölder rows

Reductions (NOT the source statements: the carrier's `ℓ¹`-weighted pair-row norm and existential
constants, uncalibrated to `N_γ` and the printed `a'`, Divergences DEF-W111-SCALE (13)) of FBM1
Propositions 4.1 and 4.3 at the complex connections of NLM1 §5.3, in three dimensions, at the single
constant set `(ϑ, C, C_V, C_C)` of the Hölder parametrix (`exists_weakenedFamiliesC_holder_spec`):
the weakened mean field `H(t) = a b' S'(t) 𝒬♯` (`weakenedMeanField`), its Hölder rows `δ_{α,U} H(t)`
and the local Dirac primitives at a complex connection `A` within `θ₁` of a real reference `A₀`,
whose links are within `θ₀` of the local gauges `dν_k` on the enlarged cubes.

* `WeakenedHolderGaugeBounds`, `exists_weakenedFamiliesC_holder_spec_of_gauge`: the conclusions of
  `exists_weakenedFamiliesC_spec_of_gauge` (rows of `H(t)`, majorants of `M(Z)`, holomorphy along
  curves) and, for short pairs (sup distance at most `ℓ₁`, `d_X = max(d_∞, 1)/ℓ₁`; FBM1's pairs
  `0 < d_X < 1` of QED3.tex 31a47c5 l.6781, 7131–7137 and in addition `d_X = 1`) with phases `U`
  whose gauged values `U e^{i q ν_k(fst)} e^{-i q ν_k(snd)}` are within `θ d_X^α` of one, the rows
  of `δ_U H(t)` at most `|a b'| e^{|q| Λ θ₁} 32 r^{K_c} (2 + 2θ + 3π) C ℓ₁`, with one constant set.
  The distance of the complex blocked operator to the real one, its range and the reference phases
  are discharged by `coe_weightedRowNorm_chamberDiracC_expLinkC_sub_le`,
  `coe_weightedRowNorm_penaltyPiece_expPhaseC_sub_le`,
  `torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero`, `gaugeReference_spec` and
  `norm_expPhaseC_le_and_norm_inv_le`.

## References

* FBM1: *Chamber fermion locality and local integration*, §4.1, Propositions 4.1 and 4.3.
* NLM1: *The exact nonlinear renormalization step for lattice QED in three dimensions*, §5.3
  (`|H_k^#|_{1,∞} ≤ 4 C_w`).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix ChamberDirac
open scoped Kronecker NNReal

namespace AffineSignedPerm

universe uQ

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **The carrier's bounds near a locally gauge-trivial connection at the constants
`(ϑ, C, C_V, C_C)`** (reductions of FBM1 Propositions 4.1, 4.3, NOT the source bounds: the carrier's
`ℓ¹`-weighted pair-row norm and existential constants, uncalibrated to `N_γ` and the printed `a'`,
Divergences DEF-W111-SCALE (13); three dimensions; unit blocks `B₁` inside the `L ℓ₁`-blocks `B`,
labels `Bc`): at every complex connection `A` within `θ₁` of a real reference `A₀` whose links are
within `θ₀` of the local gauges `dν_k` on the enlarged cubes, the rows of the weakened mean field
`H(t)`, the majorants of the local Dirac primitives `M(Z)`, the Hölder rows `δ_U H(t)` along short
pairs (sup distance at most `ℓ₁`: FBM1's `0 < d_X < 1` and in addition `d_X = 1`) whose phases are
within `θ d_X^α`, `d_X = max(d_∞, 1)/ℓ₁`, of the gauge ratios, and the holomorphy of `H` and `M`
along curves. This is the conclusion of `exists_weakenedFamiliesC_holder_spec_of_gauge`: the one
constant set of NLM1's `G₁`, `G₂`, `G₃`, `J_k^#` and `J̄_k^#`. -/
def WeakenedHolderGaugeBounds (B B₁ Bc : Type*) [DecidableEq B] [DecidableEq B₁] [Fintype B₁]
    [DecidableEq Bc] (L : ℕ) [NeZero L] (b κ α ϑ C CV CC : ℝ) : Prop :=
      ∀ (N : ℕ) [NeZero N] (p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (2 + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (2 + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s)
          (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤ b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') → 0 ≤ a * b' → κ / ℓ₁ ≤ a * b' →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (2 + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ π : B₁ → Bc, (∀ ψ : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) → ℂˣ,
        blockLiftUnits (s := s) (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦
          β₁ v.1) ψ * blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin (2 + 1) → ZMod N) ×
            SignedPerm (Fin (2 + 1)) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ (q : ℝ) (τ : (CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ) →ₗ[ℂ]
        ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) → ℂ))
        (ctr : (Fin (2 + 1) → ZMod N) → Fin (2 + 1) → ZMod N) (Λ : ℝ), 1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin (2 + 1) → ZMod N) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
          p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (A₀ : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℝ)
        (ν : (Fin (2 + 1) → ZMod K) → (Fin (2 + 1) → ZMod N) → ℝ) (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2 →
      2 * |q| * (Λ * θ₁) ≤ 1 →
      ∀ e : ℝ, (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e) → |a * b'| ≤ e →
      2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 *
          (|ρ| + 1)))) + 4 * e * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁)))))) *
        (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (2 + 3) * r ^ Kc * (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ *
          (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1)))) +
          4 * e * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤
        1 / 2 →
      ∀ (dY : B₁ → B₁ → ℝ) (D : ℝ), (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ R : ℝ, (∀ z z', π z = π z' → dY z z' ≤ R) →
      (∀ A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ,
        (∀ l, ‖A l - A₀ l‖ ≤ θ₁) →
        (∀ t : κ' → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ x, ∑ e', ‖weakenedMeanField γ w ρ p L ℓ₁ β₁
          (m + ρ / 2 * ∑ i, w i) sc Γ X' π 1 a b' (expLinkC q A) (expPhaseC q τ A) t x e'‖ ≤
            |a * b'| * (Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ Kc * (C * ℓ₁)))) ∧
        (∀ (Z : Finset κ') (y y' : B₁), blockMajorant Prod.fst Prod.fst
          (weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π 1 a b'
            (expLinkC q A) (expPhaseC q τ A) Z) y y' ≤
          |a| * b' ^ 2 * (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) *
            (2 ^ (2 + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z)) * Real.exp (ϑ / ℓ₁ * D) *
            Real.exp (-(ϑ * dY y y'))) ∧
        ∀ (Q : Type uQ) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
        (∀ q', ZMod.torusSupDist (fst q').1 (snd q').1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
        (∀ k q', (fst q').1 ∈ cubeSites sc K (cubeNeighbours k) → (snd q').1 ∈ cubeSites sc K
            (cubeNeighbours k) →
          ‖U q' * (Circle.exp (q * ν k (fst q').1) : ℂ) *
              starRingEnd ℂ (Circle.exp (q * ν k (snd q').1)) - 1‖ ≤
            θ * (max (ZMod.torusSupDist (fst q').1 (snd q').1 : ℝ) 1 / ℓ₁) ^ α) →
        ∀ t : κ' → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ i,
        ∑ e', ‖(holderQuotient (s := s) fst snd
            (fun q' ↦ (max (ZMod.torusSupDist (fst q').1 (snd q').1 : ℝ) 1 / ℓ₁) ^ α) U *
          weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π 1 a b'
            (expLinkC q A) (expPhaseC q τ A) t) i e'‖ ≤
          |a * b'| * (Real.exp (|q| * (Λ * θ₁)) *
            (32 * r ^ Kc * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁)))) ∧
      ∀ (U : Set ℂ), IsOpen U →
      ∀ A : ℂ → CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ,
      (∀ l, DifferentiableOn ℂ (fun t ↦ A t l) U) → (∀ t ∈ U, ∀ l, ‖A t l - A₀ l‖ ≤ θ₁) →
      (∀ (Z : Finset κ') (x y : B₁ × s),
        DifferentiableOn ℂ (fun t ↦ weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i)
          sc Γ X' π 1 a b'
          (expLinkC q (A t)) (expPhaseC q τ (A t)) Z x y) U) ∧
      ∀ (t' : κ' → ℂ) (x : ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1))) × s)
        (e' : B₁ × s),
        DifferentiableOn ℂ (fun t ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc
          Γ X' π 1 a b' (expLinkC q (A t)) (expPhaseC q τ (A t)) t' x e') U

/-- **Reduction of FBM1 Propositions 4.1 and 4.3 near a locally gauge-trivial connection, one
constant set** (NOT the source statements: the carrier's `ℓ¹`-weighted pair-row norm and existential
constants, uncalibrated to `N_γ` and the printed `a'`, Divergences DEF-W111-SCALE (13); three
dimensions): the statement of `exists_weakenedFamiliesC_spec_of_gauge` at the constants of
`exists_weakenedFamiliesC_holder_spec`, with, at every complex connection `A` within `θ₁` of `A₀`,
the Hölder rows of the weakened mean field along short pairs (sup distance at most `ℓ₁`, FBM1's and
in addition `d_X = 1`) whose phases are within `θ d_X^α`, `d_X = max(d_∞, 1)/ℓ₁`, of the gauge
ratios on each enlarged cube: `|δ_U H(t)| ≤ |a b'| e^{|q| Λ θ₁} 32 r^{K_c} (2 + 2θ + 3π) C ℓ₁` for
`|t_□| ≤ r`. -/
theorem exists_weakenedFamiliesC_holder_spec_of_gauge
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ Bc : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc],
      WeakenedHolderGaugeBounds.{uQ} γ w ρ B B₁ Bc L b κ α ϑ C CV CC := by
  obtain ⟨ϑ, hϑ, -, C, hC, CV, hCV, CC, hCC, hspec⟩ :=
    exists_weakenedFamiliesC_holder_spec γ w ρ hγ hγγ hw hρ hw0 L hb hκ (s := s) hα0 hα1 1 one_pos
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁ Bc} _ _ _ _ ↦ ?_⟩
  unfold WeakenedHolderGaugeBounds
  refine fun N _ p hp ℓ₁ _ β hβt β₁ hβ₁t
    hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _
      _ X' Kc
    hX' r hr π hQPQ q τ ctr Λ hΛ hctr hτd hτr hτb A₀ ν θ₀ θ₁ hθ₀ hA₀ h1 h2 e hey hei hvG hrq dY D
    hd htri R hπ ↦ ?_
  classical
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  have hnest : ∀ x x', β₁ x = β₁ x' → β x = β x' := fun _ _ h ↦ hβt.nest hβ₁t h
  obtain ⟨hu, hφ₁, hφL⟩ := gaugeReference_spec p hnest sc q τ ctr hctr hτd hτb A₀ ν hA₀
  obtain ⟨hδ0, hδu, hδφ, hδ1⟩ := gaugeReference_distances_le (q := q)
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne ℓ₁))) (by linarith : (0 : ℝ) ≤ Λ) hθ₀ CV C
  replace hu := fun k x μ hx ↦ (hu k x μ hx).trans hδu
  replace hφ₁ := fun k ↦ (hφ₁ k).imp fun _ h v hv ↦ (h v hv).trans hδφ
  replace hφL := fun k ↦ (hφL k).imp fun _ h v hv ↦ (h v hv).trans hδφ
  replace h1 := hδ1.trans_le h1
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hqθ : ∀ {A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ},
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → |q| * θ₁ ≤ 1 / 2 := fun hA ↦ by
    have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
    have : |q| * θ₁ ≤ |q| * (Λ * θ₁) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hθ₁ hΛ) (abs_nonneg q)
    linarith
  have hε : ∀ {A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ},
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → 0 ≤ 2 * |q| * θ₁ := fun hA ↦ by
    have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
    positivity
  have hψ : ∀ {A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ},
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → ∀ v, ‖(expPhaseC q τ A v : ℂ)‖ ≤ Real.exp (|q| * (Λ * θ₁)) ∧
        ‖(((expPhaseC q τ A v)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (|q| * (Λ * θ₁)) := fun hA ↦
    norm_expPhaseC_le_and_norm_inv_le q τ (fun v ↦ hτr A₀ v) fun v ↦ by
      rw [← Pi.sub_apply, ← map_sub]
      exact hτb _ v θ₁ fun y μ _ ↦ hA _
  -- the family spec at every connection near `A₀`
  have key := fun (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ)
      (hA : ∀ l, ‖A l - A₀ l‖ ≤ θ₁) ↦
    hspec N p hp ℓ₁ β hβt β₁ hβ₁t 1 hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi
    hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr (fun l ↦ Circle.exp (q * A₀ l))
    (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
    (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
    (fun k x ↦ Circle.exp (q * ν k x)) (|q| * ((ℓ₁ + Λ) * θ₀) / ℓ₁)
    hδ0 hu hφ₁ hφL h1 PEmpty.{uQ + 1}
    PEmpty.elim PEmpty.elim (fun q ↦ q.elim) PEmpty.elim 0 (fun _ q ↦ q.elim) π 1
    (expLinkC q A) (expPhaseC q τ A) e (2 * |q| * θ₁)
    (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1))) _ _ (hε hA) (by positivity)
    (fun l ↦ norm_expLinkC_sub_circleExp_le q (hA l) (hqθ hA))
    (fun r σ ↦ sum_norm_bondHopping_apply_le hγ hγγ w ρ r _ σ) le_rfl
    (coe_weightedRowNorm_penaltyPiece_expPhaseC_sub_le hp hβ hnest hΓ hΓΓ π hQPQ q τ hΛ hτr hτb
      hA h2 hϑ.le)
    hey (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hei)
    (fun a' x e' h ↦ (torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero hp hβ hnest Γ π
      hQPQ _ a' x e' h))
    hvG hrq _ _ (Real.exp_pos _).le (Real.exp_pos _).le (fun v ↦ (hψ hA v).1)
    (fun v ↦ (hψ hA v).2) dY D hd htri 1 1 zero_le_one zero_le_one (fun _ ↦ by simp)
    (fun _ ↦ by simp) R hπ
  dsimp only at key
  refine ⟨fun A hA ↦ ⟨(key A hA).1, (key A hA).2.2.1, fun Q _ fst snd hshort U θ hU ↦ ?_⟩,
    fun U hU A hAd hAU ↦ ?_⟩
  · -- the short-pair Hölder rows, at the same constants
    have hQ := hspec N p hp ℓ₁ β hβt β₁ hβ₁t 1 hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi
      hfi hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr (fun l ↦ Circle.exp (q * A₀ l))
      (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
      (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
      (fun k x ↦ Circle.exp (q * ν k x)) (|q| * ((ℓ₁ + Λ) * θ₀) / ℓ₁)
      hδ0 hu hφ₁ hφL h1 Q fst snd hshort U
      θ hU π 1 (expLinkC q A) (expPhaseC q τ A) e (2 * |q| * θ₁)
      (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1))) _ _ (hε hA) (by positivity)
      (fun l ↦ norm_expLinkC_sub_circleExp_le q (hA l) (hqθ hA))
      (fun r σ ↦ sum_norm_bondHopping_apply_le hγ hγγ w ρ r _ σ) le_rfl
      (coe_weightedRowNorm_penaltyPiece_expPhaseC_sub_le hp hβ hnest hΓ hΓΓ π hQPQ q τ hΛ hτr
        hτb hA h2 hϑ.le)
      hey (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hei)
      (fun a' x e' h ↦ (torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero hp hβ hnest Γ π
        hQPQ _ a' x e' h))
      hvG hrq _ _ (Real.exp_pos _).le (Real.exp_pos _).le (fun v ↦ (hψ hA v).1)
      (fun v ↦ (hψ hA v).2) dY D hd htri 1 1 zero_le_one zero_le_one (fun _ ↦ by simp)
      (fun _ ↦ by simp) R hπ
    dsimp only at hQ
    exact hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  set V := Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 *
    (|ρ| + 1)))) + 4 * e * ((1 + Fintype.card s) / 2 *
      (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁))))) with hVdef
  have hC0 : (0 : ℝ) ≤ 2 ^ (2 + 3) * (C * ℓ₁) := by positivity
  have hq0 : ∀ t ∈ U, (0 : ℝ) ≤ 2 ^ (2 + 3) * (CC / sc + V) * (C * ℓ₁) := fun t ht ↦
    (NNReal.coe_nonneg _).trans (key (A t) (hAU t ht)).2.2.2.2.2.2.2.1
  rcases U.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨fun _ _ _ ↦ differentiableOn_empty, fun _ _ _ ↦ differentiableOn_empty⟩
  have hq1 : 2 ^ (2 + 3) * (CC / sc + V) * (C * ℓ₁) ≤ 1 / 2 :=
    calc 2 ^ (2 + 3) * (CC / sc + V) * (C * ℓ₁)
        ≤ r ^ Kc * (2 ^ (2 + 3) * (CC / sc + V) * (C * ℓ₁)) :=
          le_mul_of_one_le_left (hq0 t₀ ht₀) (one_le_pow₀ hr)
      _ = 2 ^ (2 + 3) * r ^ Kc * (CC / sc + V) * (C * ℓ₁) := by ring
      _ ≤ 1 / 2 := hrq
  have hz := fun l ↦ differentiableOn_expLinkC_apply q hAd l
  have hψU := fun v ↦ differentiableOn_coe_expPhaseC_apply q τ hAd v
  have hψL : ∀ e : B₁, DifferentiableOn ℂ (fun _ : ℂ ↦ (((1 : B₁ → ℂˣ) e : ℂˣ) : ℂ)) U :=
    fun _ ↦ differentiableOn_const _
  have hP := fun t ht ↦
    (Real.le_toNNReal_iff_coe_le hC0).2 (key (A t) (hAU t ht)).2.2.2.2.2.2.1
  have hT := fun t ht ↦
    (Real.le_toNNReal_iff_coe_le (hq0 t₀ ht₀)).2 (key (A t) (hAU t ht)).2.2.2.2.2.2.2.1
  have hq' : (2 ^ (2 + 3) * (CC / sc + V) * (C * ℓ₁)).toNNReal < 1 :=
    Real.toNNReal_lt_one.2 (by linarith)
  refine ⟨fun Z x y ↦ differentiableOn_weakenedDiracPrimitive_apply γ w ρ p L ℓ₁ β₁
    (m + ρ / 2 * ∑ i, w i) _ sc Γ X' π a b' rfl hU (z := fun t ↦ expLinkC q (A t))
    (ψ := fun t ↦ expPhaseC q τ (A t)) (ψL := fun _ ↦ 1) hz (fun t _ l ↦ expLinkC_ne_zero q _ l)
    hψU hψL
    (fun t ht ↦ (key (A t) (hAU t ht)).2.2.2.2.1)
    (fun t ht ↦ (key (A t) (hAU t ht)).2.2.2.2.2.1) hω0 hωm hP hT
    (fun t ht ↦ (Real.le_toNNReal_iff_coe_le hC0).2 (key (A t) (hAU t ht)).2.2.2.2.2.2.2.2.1)
    (fun t ht ↦ (Real.le_toNNReal_iff_coe_le (hq0 t₀ ht₀)).2
      (key (A t) (hAU t ht)).2.2.2.2.2.2.2.2.2.1) hq' Z x y,
    fun t' x e' ↦ ?_⟩
  have hF := fun i j ↦ differentiableOn_penalizedOperatorC_apply γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i)
    Γ π (fun _ ↦ ((a * b' : ℝ) : ℂ)) (z := fun t ↦ expLinkC q (A t))
    (ψ := fun t ↦ expPhaseC q τ (A t)) (ψL := fun _ ↦ 1) hz
    (fun t _ l ↦ expLinkC_ne_zero q _ l) hψU hψL i j
  have hR := fun (k : Fin (2 + 1) → ZMod K) i j ↦ differentiableOn_chartPenalizedOperatorC_apply
    γ w ρ L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) (3 * (sc / (L * ℓ₁)) / 2) sc Γ π
        (fun _ ↦ ((a * b' : ℝ) : ℂ))
    (z := fun t ↦ expLinkC q (A t)) (ψ := fun t ↦ expPhaseC q τ (A t)) (ψL := fun _ ↦ 1) hz
    (fun t _ l ↦ expLinkC_ne_zero q _ l) hψU hψL k i j
  have hS := fun (Z : Finset κ') i j ↦ differentiableOn_perturbedPolymerKernel_apply L ℓ₁ _ sc hU
    hF hR (fun t ht ↦ (key (A t) (hAU t ht)).2.2.2.2.1) hω0 hωm hP hT hq' X' Z i j
  have hL := fun i j ↦ differentiableOn_blockLiftUnits_apply (s := s)
    (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ β₁ v.1) hψU i j
  simp only [weakenedMeanField, weakenedSum, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.sum_apply]
  exact (DifferentiableOn.fun_sum fun j _ ↦ (DifferentiableOn.fun_sum fun Z _ ↦
    (hS Z x j).const_mul _).mul (hL j e')).const_mul _

end AffineSignedPerm
