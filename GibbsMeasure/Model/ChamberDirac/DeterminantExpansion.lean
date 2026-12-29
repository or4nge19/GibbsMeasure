/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ConnectionGain

/-!
# The local determinant expansion at complex connections

FBM1 Proposition 6.1 (`prop:local-determinant-expansion`), the first identity of
eq:local-determinant-quotient, on a domain of complex connections. Take the constants of
`exists_localDeterminant_blockedPropagatorC`, real reference data, FBM1's phase map `τ_k`
(`nestedPhaseMap p L k lift`, every depth `k` and every `lift`), the coarse involution `1 ⊗ Γ` and
a coarse projection `P` commuting with it. Let `𝒟` be a set of
complex connections on which the link field `e^{i q A}` and its inverse are within `ε₁` of the
real link field link by link (`v₁ ≥ e^{ϑ/ℓ₁} ε₁ h`) and the penalty pieces within `v₂` of the
reference data, with the smallness conditions there, compressed penalty pieces bounded by `q₀`
and penalty pieces of sup range `L ℓ₁` (the domain hypotheses of
`exists_norm_symmetrizedTerm_localDeterminantC_add_sub_le`). On `𝒟`:

* `F_∞(A)` is invertible;
* `δZ(A) = det (b + b_L P) exp (∑_Z Ẽ(Z, A))` (`coarseDetC`, `localDeterminantC`);
* every integral `Ẽ(Z, A)` converges absolutely (`localDeterminantIntegrandC`, QED3.tex 31a47c5
  l.8281–8282);
* along the segment `t ↦ t A`, `t ∈ [0, 1]`, every `Ẽ(Z, ·)` is continuous when an open set of
  `t ∈ ℂ` containing `[0, 1]` keeps `t A` in `𝒟`
  (`exists_coarseDetC_eq_mul_exp_sum_localDeterminantC`).

These are the premises `hF`, `hδZ`, `he` of `coarseDetC_div_eq_exp`, which then gives the second
identity of eq:local-determinant-quotient, `δZ(A) / δZ(0) = exp ∑_Z (E^d(Z, A) - E^d(Z, 0))`, on a
star-shaped `𝒟` closed under `A ↦ -A`, `A ↦ Ā`.

FBM1 states the identity on the model domain `G̃_k` (a real part gauge-equivalent on every `11 M`
enlargement to a small one, and a small imaginary part). The reduction of `G̃_k` to the
distances `ε₁`, `v₂` (the local real gauges) is not formalized here: the distances are hypotheses
on `𝒟`, as in `ConnectionGain`.

## References

* FBM1: *Chamber fermion locality and local integration*, §6, Proposition 6.1.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Metric Complex
open scoped Kronecker

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

theorem exists_coarseDetC_eq_mul_exp_sum_localDeterminantC (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b₀ b₁ bL : ℝ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ ≤ b₁) (hbL : 0 < bL) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ b : ℝ, b₀ ≤ b → b ≤ b₁ →
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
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
      ∀ (P : Matrix (B₁ × s) (B₁ × s) ℂ), P * P = P →
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) * P = P * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) →
      ∀ (q : ℝ) (k : ℕ) (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ)
        (𝒟 : Set (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)),
      ∀ q₀ : ℝ, 0 ≤ q₀ →
      (∀ A ∈ 𝒟, ∀ x i j, ‖(blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) ×
          SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A) *
            penaltyPiece ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) 1 P x *
          blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A)) i j‖ ≤
              q₀) →
      ∀ ε₁ h v₁ v₂ : ℝ, 0 ≤ ε₁ → 0 ≤ h →
      (∀ A ∈ 𝒟, ∀ l, ‖expLinkC q A l - u l‖ ≤ ε₁ ∧
        ‖(expLinkC q A l)⁻¹ - ((u l : ℂ))⁻¹‖ ≤ ε₁) →
      (∀ (r' : SignedPerm (Fin (n + 1))) (σ : s),
        ∑ σ', ‖bondHopping γ w ρ r' (Fin.last (n + 1)) σ σ'‖ ≤ h) →
      Real.exp (ϑ / ℓ₁) * (ε₁ * h) ≤ v₁ →
      (∀ A ∈ 𝒟, ∀ a, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (penaltyPiece (1 ⊗ₖ Γ)
            (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              (expPhaseC q (nestedPhaseMap p L k lift) A) *
                blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
                SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A))
            (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
              (expPhaseC q (nestedPhaseMap p L k lift) A) * P *
                blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
                SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A)) a -
            penaltyPiece (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
              (blockMean (fun v ↦ β v.1) φL) a) : ℝ) ≤ v₂) →
      (∀ A ∈ 𝒟, ∀ a x e, penaltyPiece (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A) *
              blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A))
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A) * P *
              blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A)) a x e
                ≠ 0 →
        ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁) →
      (v₁ + 4 * ((ℓ₁ : ℝ)⁻¹ * b₁) * v₂) * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + (v₁ + 4 * ((ℓ₁ : ℝ)⁻¹ * b₁) * v₂)) * (C * ℓ₁) ≤
        1 / 2 →
      (∀ A ∈ 𝒟, IsUnit (blockedChamberDiracC γ w ρ p (m + ρ / 2 * ∑ i, w i) (expLinkC q A)
          (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A) *
              blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A))
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A) * P *
              blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A))
          (fun _ ↦ (((ℓ₁ : ℝ)⁻¹ * b : ℝ) : ℂ))).det) ∧
      (∀ A ∈ 𝒟,
        coarseDetC γ w ρ p (m + ρ / 2 * ∑ i, w i) β₁ Γ P b bL (ℓ₁ : ℝ)⁻¹ q L k lift A =
        ((b : ℂ) • 1 + (bL : ℂ) • P).det * Complex.exp (∑ Z : Finset κ',
          localDeterminantC γ w ρ p β₁ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k lift
            ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) P X' Z A)) ∧
      (∀ A ∈ 𝒟, ∀ Z : Finset κ', MeasureTheory.IntegrableOn
        (localDeterminantIntegrandC γ w ρ p β₁ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k lift
          ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) P X' Z A) (Set.Ioi 0)) ∧
      ∀ A ∈ 𝒟, (∃ U : Set ℂ, IsOpen U ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, (t : ℂ) ∈ U) ∧
          ∀ t ∈ U, t • A ∈ 𝒟) →
        ∀ Z : Finset κ', ContinuousOn (fun t : ℝ ↦ localDeterminantC γ w ρ p β₁ L ℓ₁
          (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k lift ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) P X' Z (t • A))
          (Set.Icc 0 1) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ := exists_localDeterminant_blockedPropagatorC γ w ρ
    hn hγ hγγ hw hρ hw0 L hb₀ hb₀₁ hbL (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun b hb₀b hbb₁ {B B₁} _ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t
    φ₁
    hL₁ Γ hΓ hΓΓ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr u φ₁' φL g δ hδ hu
      hφ₁ hφL
    hsmall P hPP hSP q k lift 𝒟 q₀ hq₀ hq ε₁ h v₁ v₂ hε₁ hh hzu hhop hv₁ hV₂ hPs hvG hrq ↦ ?_⟩
  set τ := nestedPhaseMap p L k lift with hτdef
  set Su : Matrix (B₁ × s) (B₁ × s) ℂ := (1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ with hSudef
  have hSuSu : Su * Su = 1 := by
    rw [hSudef, ← mul_kronecker_mul, Matrix.one_mul, hΓΓ, one_kronecker_one]
  -- the walk expansion at a point of `𝒟` (a constant curve)
  have hconst := fun (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) (hA : A ∈ 𝒟) ↦
    hspec b hb₀b hbb₁ N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3
      hsc κ' X' Kc hX'
      r
      hr u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Su P hSuSu hPP hSP Set.univ isOpen_univ
      (fun _ ↦ expLinkC q A) (fun l ↦ differentiableOn_const _)
      (fun t _ l ↦ expLinkC_ne_zero q _ l)
      (fun _ ↦ blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) ×
        SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q τ A))
      (fun _ ↦ blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) (expPhaseC q τ A))
      (fun i j ↦ differentiableOn_const _) (fun i j ↦ differentiableOn_const _)
      (fun t _ ↦ kronecker_one_mul_blockLiftUnits _ _ Γ) q₀ hq₀ (fun t _ ↦ hq A hA) ε₁ h v₁
      v₂ hε₁ hh (fun t _ ↦ hzu A hA) hhop hv₁ (fun t _ ↦ hV₂ A hA) (fun t _ ↦ hPs A hA) hvG hrq
  -- the walk expansion along the ray `t ↦ t A` on an open set inside `𝒟`
  have hray := fun (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
      (U : Set ℂ) (hU : IsOpen U) (hUD : ∀ t ∈ U, t • A + 0 ∈ 𝒟) ↦
    hspec b hb₀b hbb₁ N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3
      hsc κ' X' Kc hX'
      r
      hr u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Su P hSuSu hPP hSP U hU
      (fun t ↦ expLinkC q (t • A + 0))
      (fun l ↦ (differentiable_expLinkC_affine q A 0 l).differentiableOn)
      (fun t _ l ↦ expLinkC_ne_zero q _ l)
      (fun t ↦ blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) ×
        SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q τ (t • A + 0)))
      (fun t ↦ blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) (expPhaseC q τ (t • A + 0)))
      (fun i j ↦ by
        simp only [blockAverageUnits_apply]
        split_ifs
        · exact ((differentiable_coe_expPhaseC_affine q τ A 0 j.1).mul_const _).differentiableOn
        · exact differentiableOn_const _)
      (fun i j ↦ by
        simp only [blockLiftUnits_apply]
        split_ifs
        · exact (differentiable_coe_inv_expPhaseC_affine q τ A 0 i.1).differentiableOn
        · exact differentiableOn_const _)
      (fun t _ ↦ kronecker_one_mul_blockLiftUnits _ _ Γ) q₀ hq₀
      (fun t ht ↦ hq _ (hUD t ht)) ε₁ h v₁ v₂ hε₁ hh (fun t ht ↦ hzu _ (hUD t ht)) hhop hv₁
      (fun t ht ↦ hV₂ _ (hUD t ht)) (fun t ht ↦ hPs _ (hUD t ht)) hvG hrq
  refine ⟨fun A hA ↦ ((hconst A hA).1 0 trivial).1, fun A hA ↦ ((hconst A hA).1 0 trivial).2.1,
    fun A hA Z ↦ ((hconst A hA).1 0 trivial).2.2 Z, fun A hA hU Z ↦ ?_⟩
  obtain ⟨U, hUo, hIcc, hUD⟩ := hU
  have hd := (hray A U hUo fun t ht ↦ by rw [add_zero]; exact hUD t ht).2.1 Z
  have hreal : ∀ t : ℝ, ((t : ℂ) • A + 0) = t • A := fun t ↦ by
    funext l
    simp [Complex.real_smul]
  refine (hd.continuousOn.comp Complex.continuous_ofReal.continuousOn hIcc).congr fun t _ ↦ ?_
  simp only [Function.comp_apply]
  rw [← hreal t]
  rfl

end AffineSignedPerm
