/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedSmallFieldComplex
public import GibbsMeasure.Model.ChamberDirac.BlockedLocalInverse

/-!
# The blocked inverse at complex data near the walk domain

The walk expansion of FBM1 Proposition 3.3
(`exists_isUnit_and_hasSum_walkProd_blockedChamberDirac`) bounds the inverse of the blocked
chamber operator at `U(1)` link fields and phases that are locally close to a pure gauge. The
print bounds the propagator on the complex domain `G̃_k` (QED3.tex 31a47c5 l.7215–7219:
`A = A_0 + A_1`, `A_0` real and locally a small field plus a gradient, `A_1` complex and small),
eq:global-propagator-bounds l.7391–7396. Here the complex data enter as a small deviation from a
`U(1)` datum of the walk domain (the real part `A_0`), and the bound follows from the `U(1)`
walk bound by the Neumann series, with the perturbation estimate
`coe_weightedRowNorm_blockedChamberDiracC_blockMeanUnits_sub_le`.

## Main results

* `exists_isUnit_and_weightedRowNorm_inv_blockedChamberDiracC_le_of_near`: at complex links within
  `ε` of the `U(1)` links (with their inverses) and complex phases whose block ratios are within
  `ℓ₁ ε` of those of the `U(1)` phases, with `C_V' ε 2^(n+3) C ℓ₁ ≤ 1/2`, the complex blocked
  operator is invertible and its inverse has weighted row norm at most `2 · 2^(n+3) C ℓ₁`.

## References

* FBM1: *Chamber fermion locality and local integration*, Propositions 3.2 and 3.3.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell
open scoped Kronecker NNReal

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The blocked inverse at complex data near the walk domain** (a weakened form of the first
bound of QED3.tex 31a47c5 eq:global-propagator-bounds, l.7391–7392, at complex connections of
`G̃_k`, l.7215–7219). WEAKER than the print, first: the constants `ϑ`, `C`, `C_V`, `C_C`, `C_V'`
are existential (the bound `2 · 2^(n+3) C ℓ₁` in place of `32 a' w_k(y)`), the depths `k ≥ 1`
only, the complex data are a deviation `ε` of the links, of their inverses and of the block
ratios of the phases (`ℓ₁ ε`) from a `U(1)` datum of the walk domain of
`exists_isUnit_and_hasSum_walkProd_blockedChamberDirac` (the print's `A_0`), under
`C_V' ε 2^(n+3) C ℓ₁ ≤ 1/2` (the print: `‖A_1‖_∞ < e_k^{-1+ε}`); the second bound, the
analyticity of `S_y(A)` and the walk expansion at complex data are not stated. The proof is the
Neumann series from the `U(1)` walk bound, NOT the print's route (which expands the walks at
complex `A`, l.7399 ff.). Conclusion: the complex blocked operator `F'` is invertible,
`N(F'⁻¹) ≤ 2 · 2^(n+3) C ℓ₁` and `N(F' - F) ≤ C_V' ε`, `F` the `U(1)` operator. -/
theorem exists_isUnit_and_weightedRowNorm_inv_blockedChamberDiracC_le_of_near (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ CV' : ℝ, 0 ≤ CV' ∧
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
      (2 : ℝ) ^ (n + 3) * CC * (C * ℓ₁) ≤ sc →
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
      ∀ (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (ψ₁ ψL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (ε : ℝ), 0 ≤ ε →
      (∀ l, ‖z l - (u l : ℂ)‖ ≤ ε ∧ ‖(z l)⁻¹ - (u l : ℂ)⁻¹‖ ≤ ε) →
      (∀ v v', β₁ v.1 = β₁ v'.1 →
        ‖(ψ₁ v : ℂ)⁻¹ * ψ₁ v' - (φ₁' v : ℂ)⁻¹ * φ₁' v'‖ ≤ ℓ₁ * ε) →
      (∀ v v', β v.1 = β v'.1 →
        ‖(ψL v : ℂ)⁻¹ * ψL v' - (φL v : ℂ)⁻¹ * φL v'‖ ≤ ℓ₁ * ε) →
      CV' * ε * (2 ^ (n + 3) * (C * ℓ₁)) ≤ 1 / 2 →
      IsUnit (blockedChamberDiracC γ w ρ p (m + ρ / 2 * ∑ i, w i) z (1 ⊗ₖ Γ)
          (blockMeanUnits (fun v ↦ β₁ v.1) ψ₁) (blockMeanUnits (fun v ↦ β v.1) ψL) c) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedChamberDiracC γ w ρ p (m + ρ / 2 * ∑ i, w i) z (1 ⊗ₖ Γ)
            (blockMeanUnits (fun v ↦ β₁ v.1) ψ₁) (blockMeanUnits (fun v ↦ β v.1) ψL) c)⁻¹ :
            ℝ) ≤ 2 * (2 ^ (n + 3) * (C * ℓ₁)) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedChamberDiracC γ w ρ p (m + ρ / 2 * ∑ i, w i) z (1 ⊗ₖ Γ)
            (blockMeanUnits (fun v ↦ β₁ v.1) ψ₁) (blockMeanUnits (fun v ↦ β v.1) ψL) c -
          blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) : ℝ) ≤
          CV' * ε := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hwalk⟩ :=
    exists_isUnit_and_hasSum_walkProd_blockedChamberDirac γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ
      (s := s)
  set cw := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) with hcwdef
  set CV' := Real.exp ϑ * (Fintype.card s * cw) +
    4 * b * ((1 + Fintype.card s) / 2) * (2 * Real.exp (ϑ * (n + 1) * L)) with hCV'def
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CV', by positivity, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβt
    β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM u φ₁'
      φL g δ hδ hu hφ₁ hφL hsmall z ψ₁ ψL ε hε hz hψ₁ hψL hsmall' ↦ ?_⟩
  obtain ⟨hU, -, hN⟩ := hwalk N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m
    hm0 hm1 sc K hNK hdvd hodd hN3 hsc hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  have hℓ₁1 : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hℓ₁0 : (ℓ₁ : ℝ) ≠ 0 := by positivity
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hLℓ0 : 0 < L * ℓ₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hβ := fun x ↦ hβt.exists_photonCube hLℓ0 hp x
  have hnest : ∀ x x', β₁ x = β₁ x' → β x = β x' := fun x x' h ↦ hβt.nest hβ₁t h
  set Kw := Real.exp (ϑ * (n + 1) * L) with hKwdef
  have hKw0 : 0 ≤ Kw := (Real.exp_pos _).le
  have hKw : ∀ a a' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β a'.1.1 → (ω a a' : ℝ) ≤ Kw := by
    intro a a' h
    obtain ⟨k₀, -, hk⟩ := hβ a.1.1
    have h1 : a.1.1 ∈ photonCube p k₀ (L * ℓ₁) := by rw [← hk]; simp
    have h2 : a'.1.1 ∈ photonCube p k₀ (L * ℓ₁) := by rw [← hk]; simp [h]
    have hd := torusDist_le_of_mem_photonCube hp h1 h2
    rw [hωdef, coe_expWeight, hKwdef, Real.exp_le_exp]
    calc ϑ / ℓ₁ * torusDist a.1.1 a'.1.1 ≤ ϑ / ℓ₁ * ((n + 1) * ((L * ℓ₁ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hd hϑℓ
      _ = ϑ * (n + 1) * L := by
          push_cast
          field_simp
  have hc : ∀ a, ‖c a‖ ≤ b / ℓ₁ := fun a ↦ by
    have h := hdisk a
    have hb' : 0 ≤ b / ℓ₁ := by positivity
    have h' : ‖c a‖ ^ 2 ≤ b / ℓ₁ * ‖c a‖ :=
      h.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hb')
    by_cases h0 : ‖c a‖ = 0
    · rw [h0]
      exact hb'
    · exact le_of_mul_le_mul_right (by rwa [sq] at h')
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  set F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c with hFdef
  set F' := blockedChamberDiracC γ w ρ p (m + ρ / 2 * ∑ i, w i) z (1 ⊗ₖ Γ)
    (blockMeanUnits (fun v ↦ β₁ v.1) ψ₁) (blockMeanUnits (fun v ↦ β v.1) ψL) c with hF'def
  set V := F' - F with hVdef
  have hUF : IsUnit F := hU
  have hNF : (weightedRowNorm ω (Ring.inverse F) : ℝ) ≤ 2 ^ (n + 3) * (C * ℓ₁) := hN
  -- the perturbation
  have hψ₁1 : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β₁ v.1 = β₁ v'.1 →
      ‖(ψ₁ v : ℂ)⁻¹ * ψ₁ v' - ((Circle.toUnits (φ₁' v) : ℂˣ) : ℂ)⁻¹ *
        (Circle.toUnits (φ₁' v') : ℂˣ)‖ ≤ ℓ₁ * ε :=
    fun v v' h ↦ by simpa only [coe_toUnits] using hψ₁ v v' h
  have hψL1 : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      ‖(ψL v : ℂ)⁻¹ * ψL v' - ((Circle.toUnits (φL v) : ℂˣ) : ℂ)⁻¹ *
        (Circle.toUnits (φL v') : ℂˣ)‖ ≤ ℓ₁ * ε :=
    fun v v' h ↦ by simpa only [coe_toUnits] using hψL v v' h
  have hFC : blockedChamberDiracC γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun l ↦ (u l : ℂ)) (1 ⊗ₖ Γ)
      (blockMeanUnits (fun v ↦ β₁ v.1) fun v ↦ Circle.toUnits (φ₁' v))
      (blockMeanUnits (fun v ↦ β v.1) fun v ↦ Circle.toUnits (φL v)) c = F := by
    rw [hFdef]
    exact blockedChamberDiracC_coe γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ) _ _ c
  have h1 := coe_weightedRowNorm_blockedChamberDiracC_blockMeanUnits_sub_le γ w ρ
    (m + ρ / 2 * ∑ i, w i) hp hγ hγγ hϑℓ β β₁ hnest hKw0 hKw hΓ hΓΓ hc (z := z)
    (z' := fun l ↦ (u l : ℂ)) (ψ₁ := ψ₁) (ψ₁' := fun v ↦ Circle.toUnits (φ₁' v)) (ψL := ψL)
    (ψL' := fun v ↦ Circle.toUnits (φL v)) hε (by positivity) hz hψ₁1 hψL1
  rw [hFC] at h1
  have hbℓ : b / ℓ₁ * ℓ₁ = b := by field_simp
  have hV : (weightedRowNorm ω V : ℝ) ≤ CV' * ε := by
    calc (weightedRowNorm ω V : ℝ)
        ≤ Real.exp (ϑ / ℓ₁) * ε * (Fintype.card s * cw) +
          4 * (b / ℓ₁) * ((1 + Fintype.card s) / 2 * (2 * Kw * (ℓ₁ * ε))) := h1
      _ ≤ Real.exp ϑ * ε * (Fintype.card s * cw) +
          4 * (b / ℓ₁) * ((1 + Fintype.card s) / 2 * (2 * Kw * (ℓ₁ * ε))) := by
          gcongr
          exact div_le_self hϑ.le hℓ₁1
      _ = CV' * ε := by
          rw [hCV'def, hKwdef]
          linear_combination
            (8 * ((1 + Fintype.card s) / 2) * Real.exp (ϑ * (n + 1) * L) * ε) * hbℓ
  -- the Neumann series
  have hF'eq : F' = F + V := by rw [hVdef]; abel
  have hC' : 0 ≤ 2 ^ (n + 3) * (C * ℓ₁) := by positivity
  have hη : 0 ≤ CV' * ε := by positivity
  obtain ⟨hU', hN'⟩ := isUnit_add_and_weightedRowNorm_ringInverse_add_le hω0 hωm hUF
    (C := (2 ^ (n + 3) * (C * ℓ₁)).toNNReal) (η := (CV' * ε).toNNReal)
    (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC']; exact hNF)
    (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hη]; exact hV)
    (by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hC',
        Real.coe_toNNReal _ hη]
      push_cast
      linarith)
  rw [← hF'eq] at hU' hN'
  refine ⟨hU', ?_, hV⟩
  rw [nonsing_inv_eq_ringInverse]
  calc (weightedRowNorm ω (Ring.inverse F') : ℝ) ≤
        ((2 * (2 ^ (n + 3) * (C * ℓ₁)).toNNReal : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.2 hN'
    _ = 2 * (2 ^ (n + 3) * (C * ℓ₁)) := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ hC']
        norm_num

end AffineSignedPerm
