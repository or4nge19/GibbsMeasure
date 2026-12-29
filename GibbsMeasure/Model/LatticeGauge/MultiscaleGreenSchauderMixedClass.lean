/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenSchauderMixed
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledGreen

/-!
# The Schauder step with a Hölder source at every geometry

* `exists_norm_torusDiffMatrix_covariantStep_inv_cellKernel_le_of_holder`: the second covariant
  differences of the scalar Green function on a Hölder source in `Y_p` are in `X_p`, with constants
  chosen before the torus, the geometry, the averaging kernel, the field and the source;
* `norm_pathHolonomy_apply_sub_le_zpow_of_covariantDiff_le`,
  `norm_pathHolonomy_apply_sub_le_zpow_of_eq_sub`: a source whose covariant differences are in
  `X_{p-1}` has the transported Hölder bound read by these theorems, and the bound passes to
  `s - v`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, CMP 99 (1985).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

section Telescope

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {n : ℕ}
  [NeZero n]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **A transported Hölder bound from covariant differences in `X_{p-1}`**: if
`‖(D v)(z, μ)‖ ≤ A ℓ(z)^{p-1} e^{-λ D(z, c₀)}` at every link and `ϱ ≥ 2 L`, then for every word `q`
from `y` of length at most `ℓ(y)` and every `β ≤ 1`,
`‖T_q v(y_q) - v(y)‖ ≤ A L^{|p-1|} e^{λ L} ℓ(y)^p (|q| / ℓ(y))^β e^{-λ D(y, c₀)}`
(`norm_pathHolonomy_apply_sub_le_length_mul_of_torusDist_le` on the ball of radius `ℓ(y)`). -/
theorem norm_pathHolonomy_apply_sub_le_zpow_of_covariantDiff_le {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ} (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((𝕋).dist x y : ℝ))
    (hϱ : 2 * L ≤ ϱ) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (v : (ι → ZMod n) × κ → ℂ) (p : ℤ) {lam A β : ℝ} (hlam : 0 ≤ lam) (hA : 0 ≤ A)
    (hβ : β ≤ 1) (c₀ : ι → ZMod n)
    (hv : ∀ z μ, ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)
      (z, μ)‖ ≤ A * layerScale L k Ω z ^ (p - 1) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)))
    (y : ι → ZMod n) (q : List (ι × Bool)) (hq : (q.length : ℝ) ≤ layerScale L k Ω y) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y q : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) (euclideanField v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q)) -
        euclideanField v y‖ ≤
      A * ((L : ℝ) ^ (p - 1).natAbs * Real.exp (lam * (1 * L))) * layerScale L k Ω y ^ p *
        ((q.length : ℝ) / layerScale L k Ω y) ^ β *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := by
  have hℓ0 := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le y
  have hD : ∀ (z : ι → ZMod n) (μ : ι), torusDist y z ≤ q.length →
      ‖(U ⟨z, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField v (z + Pi.single μ 1)) - euclideanField v z‖ ≤
        A * ((L : ℝ) ^ (p - 1).natAbs * Real.exp (lam * (1 * L)) *
          (layerScale L k Ω y ^ (p - 1) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))) := by
    intro z μ hz
    rw [← euclideanField_torusDiffMatrix_mulVec U v z μ]
    exact norm_le_mul_zpow_mul_exp_of_torusDist_le (u := fun z' ↦ euclideanField
      (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v) (z', μ)) hgeom hsep
      zero_le_one (by linarith) (p - 1) hlam c₀ hA (fun z' ↦ hv z' μ)
      (by rw [one_mul]; exact hz.trans hq)
  refine (norm_pathHolonomy_apply_sub_le_length_mul_of_torusDist_le U (euclideanField v) y q
    hD).trans ?_
  have hx0 : 0 ≤ (q.length : ℝ) / layerScale L k Ω y := div_nonneg (Nat.cast_nonneg _) hℓ0.le
  have hx1 : (q.length : ℝ) / layerScale L k Ω y ≤ 1 := (div_le_one hℓ0).2 hq
  have e1 : (q.length : ℝ) * (A * ((L : ℝ) ^ (p - 1).natAbs * Real.exp (lam * (1 * L)) *
      (layerScale L k Ω y ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))))) =
      A * ((L : ℝ) ^ (p - 1).natAbs * Real.exp (lam * (1 * L))) * layerScale L k Ω y ^ p *
        ((q.length : ℝ) / layerScale L k Ω y) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := by
    rw [zpow_sub_one₀ hℓ0.ne']
    ring
  have h0 : 0 ≤ A * ((L : ℝ) ^ (p - 1).natAbs * Real.exp (lam * (1 * L))) *
      layerScale L k Ω y ^ p := mul_nonneg (by positivity) (zpow_pos hℓ0 p).le
  rw [e1]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.self_le_rpow_of_le_one hx0 hx1 hβ) h0) (Real.exp_pos _).le

/-- **The transported Hölder bound of a difference**: if `t = s - v` site by site, the transported
differences of `s` along the words of length at most `ℓ(y)` from `y` are at most
`A₁ ℓ(y)^p (|q| / ℓ(y))^β e^{-λ D(y, c₀)}` and the covariant differences of `v` are in `X_{p-1}`
(norm `A`, `β ≤ 1`, `ϱ ≥ 2 L`), then those of `t` are at most
`(A₁ + A L^{|p-1|} e^{λ L}) ℓ(y)^p (|q| / ℓ(y))^β e^{-λ D(y, c₀)}`
(`norm_pathHolonomy_apply_sub_le_zpow_of_covariantDiff_le` for `v`). -/
theorem norm_pathHolonomy_apply_sub_le_zpow_of_eq_sub {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ} (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((𝕋).dist x y : ℝ))
    (hϱ : 2 * L ≤ ϱ) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (s v t : (ι → ZMod n) × κ → ℂ)
    (ht : ∀ z, euclideanField t z = euclideanField s z - euclideanField v z) (p : ℤ)
    {lam A A₁ β : ℝ} (hlam : 0 ≤ lam) (hA : 0 ≤ A) (hβ : β ≤ 1) (c₀ : ι → ZMod n)
    (hs : ∀ y (q : List (ι × Bool)), (q.length : ℝ) ≤ layerScale L k Ω y →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y q : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼) (euclideanField s (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q)) -
          euclideanField s y‖ ≤
        A₁ * layerScale L k Ω y ^ p * ((q.length : ℝ) / layerScale L k Ω y) ^ β *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (hv : ∀ z μ, ‖euclideanField (torusDiffMatrix U *ᵥ v) (z, μ)‖ ≤
      A * layerScale L k Ω z ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)))
    (y : ι → ZMod n) (q : List (ι × Bool)) (hq : (q.length : ℝ) ≤ layerScale L k Ω y) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y q : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) (euclideanField t (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q)) -
        euclideanField t y‖ ≤
      (A₁ + A * ((L : ℝ) ^ (p - 1).natAbs * Real.exp (lam * (1 * L)))) *
        layerScale L k Ω y ^ p * ((q.length : ℝ) / layerScale L k Ω y) ^ β *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := by
  have h3 := norm_pathHolonomy_apply_sub_le_zpow_of_covariantDiff_le hgeom hsep hϱ U v p hlam hA
    hβ c₀ hv y q hq
  have e : ∀ a b c d : 𝔼, (a - b) - (c - d) = (a - c) - (b - d) := fun a b c d ↦ by abel
  rw [ht, ht, map_sub, e]
  exact (norm_sub_le _ _).trans ((add_le_add (hs y q hq) h3).trans_eq (by ring))

end Telescope

section Class

variable (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The Schauder step for a Hölder source, at every geometry** (the second covariant differences
of the scalar Green function on a Hölder source, T. Bałaban, CMP 99 (1985), 389, for an averaging
kernel within `δ` of the axial cell sum). For every `L ≥ 2`, `a > 0`, `γ > 0` and integer `p` there
are `δ' > 0`, `ϱ₀ > 1`, `δ₀ > 0`, `ε₁ > 0` and `ν₀`, and for every `0 < β < 1` a constant `C`, such
that on every torus with `n ≥ ν₀ L^k`, for every geometry separated by `ϱ₀`, averaging kernel within
`δ ≤ δ₀` of the axial cell sum with cell lower bound `γ`, field with `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²` and
`‖(D⋆ ∂U)(l)‖ ≤ ε ℓ(l)⁻³`, `ε ≤ ε₁`, rate `0 ≤ λ ≤ δ' / 2` and source `t ∈ Y_p` (norm `A`) with
`Dᴴ D G′ t = t` whose transported differences along words of length at most `ℓ(y)` are at most
`A₁ ℓ(y)^p (|q| / ℓ(y))^β e^{-λ D(y, c₀)}`,
`‖(∇_μ ∇_ν G′ t)(x)‖ ≤ C (A + A₁) ℓ(x)^p e^{-λ D(x, c₀)}`.
Proof: the cell bounds of `exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette` in
`exists_norm_torusDiffMatrix_covariantStep_mulVec_le_of_holder`. -/
theorem exists_norm_torusDiffMatrix_covariantStep_inv_cellKernel_le_of_holder
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    (p : ℤ) :
    ∃ δ' ϱ₀ δ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < δ' ∧ 1 < ϱ₀ ∧ 0 < δ₀ ∧ 0 < ε₁ ∧
      ∀ β : ℝ, 0 < β → β < 1 → ∃ C ≥ 0,
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω → ν₀ * L ^ k ≤ n →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼)
        (δ : ℝ), IsAveragingKernel o L k Ω U M δ → 0 ≤ δ → δ ≤ δ₀ →
      IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₁ →
      (∀ pl : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U pl : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      (∀ l : LatticeLink (ι → ZMod n) ι,
        ‖plaquetteDivergence (Pi.single · 1) 1 U l‖ ≤ ε / layerScale L k Ω l.site ^ 3) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ δ' / 2 →
      ∀ (c₀ : ι → ZMod n) (t : (ι → ZMod n) × κ → ℂ) (A A₁ : ℝ), 0 ≤ A → 0 ≤ A₁ →
      (∀ y, ‖euclideanField t y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      (∀ y (q : List (ι × Bool)), (q.length : ℝ) ≤ layerScale L k Ω y →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y q : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (euclideanField t (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q)) -
          euclideanField t y‖ ≤
        A₁ * layerScale L k Ω y ^ p * ((q.length : ℝ) / layerScale L k Ω y) ^ β *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ
          ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ t) = t →
      ∀ (ν : ι) (x : ι → ZMod n) (μ : ι),
      ‖euclideanField (torusDiffMatrix U *ᵥ (covariantStep (Pi.single · 1) U ν *ᵥ
          ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ t))) (x, μ)‖ ≤
        C * (A + A₁) * layerScale L k Ω x ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c₀)) := by
  have key : ∀ (C A A₁ c Cp P1 P1' K2 K2' P2 P2' K1 K1' Λ E E' Z₁ Z₂ : ℝ), 0 ≤ C → 0 ≤ A →
      0 ≤ A₁ → 0 ≤ c → c ≤ Cp → 0 ≤ P1 → P1 ≤ P1' → 0 ≤ K2 → K2 ≤ K2' → 0 ≤ P2 → P2 ≤ P2' →
      0 ≤ K1 → K1 ≤ K1' → 0 ≤ Λ → 0 ≤ E → E ≤ E' → 0 ≤ Z₁ → 0 ≤ Z₂ →
      C * (Λ * E * (c * A + A + A₁ + (P1 * K2 * (c * A) + P2 * (K1 + K1 ^ 2) * (c * A))) *
          (Z₁ * Z₂)) ≤
        C * (Λ * E' * (Cp + 2 + (P1' * K2' + P2' * (K1' + K1' ^ 2)) * Cp)) * (A + A₁) * Z₁ *
          Z₂ := by
    intro C A A₁ c Cp P1 P1' K2 K2' P2 P2' K1 K1' Λ E E' Z₁ Z₂ hC hA hA₁ hc hcp hP1 hP1' hK2
      hK2' hP2 hP2' hK1 hK1' hΛ hE hE' hZ₁ hZ₂
    have hCp := hc.trans hcp
    have hP10 := hP1.trans hP1'
    have hK20 := hK2.trans hK2'
    have hP20 := hP2.trans hP2'
    have hK10 := hK1.trans hK1'
    have hE'0 := hE.trans hE'
    have hW : (P1 * K2 + P2 * (K1 + K1 ^ 2)) * c ≤ (P1' * K2' + P2' * (K1' + K1' ^ 2)) * Cp := by
      gcongr
    have hW0 : 0 ≤ (P1' * K2' + P2' * (K1' + K1' ^ 2)) * Cp := by positivity
    have h1 := mul_le_mul_of_nonneg_right hcp hA
    have h2 := mul_le_mul_of_nonneg_right hW hA
    have h3 := mul_nonneg hCp hA₁
    have h4 := mul_nonneg hW0 hA₁
    have hS : c * A + A + A₁ + (P1 * K2 * (c * A) + P2 * (K1 + K1 ^ 2) * (c * A)) ≤
        (Cp + 2 + (P1' * K2' + P2' * (K1' + K1' ^ 2)) * Cp) * (A + A₁) := by
      linarith
    have hS0 : 0 ≤ c * A + A + A₁ + (P1 * K2 * (c * A) + P2 * (K1 + K1 ^ 2) * (c * A)) := by
      positivity
    calc C * (Λ * E * (c * A + A + A₁ + (P1 * K2 * (c * A) + P2 * (K1 + K1 ^ 2) * (c * A))) *
          (Z₁ * Z₂)) ≤
        C * (Λ * E' * ((Cp + 2 + (P1' * K2' + P2' * (K1' + K1' ^ 2)) * Cp) * (A + A₁)) *
          (Z₁ * Z₂)) := by gcongr
      _ = _ := by ring
  obtain ⟨B, δ', ϱ₀, δ₀, ε₁, ν₀, hB, hδ', hδ₀, hε₁, hS1⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨εS, hεS, HS⟩ := exists_norm_torusDiffMatrix_covariantStep_mulVec_le_of_holder
    (ι := ι) (κ := κ)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (p.natAbs + 4 * Fintype.card ι) * Real.log L := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  obtain ⟨ϱ₁, hϱ₁⟩ : ∃ r : ℝ, r = max (max ϱ₀ (2 + 4 * Y / δ'))
      (2 * ((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2)) *
        L) := ⟨_, rfl⟩
  have hm : 2 + 4 * Y / δ' ≤ ϱ₁ := by
    rw [hϱ₁]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hm₀ : ϱ₀ ≤ ϱ₁ := by
    rw [hϱ₁]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hmr : 2 * ((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) +
      2)) * L ≤ ϱ₁ := by
    rw [hϱ₁]
    exact le_max_right _ _
  have h4Y : 0 ≤ 4 * Y / δ' := by positivity
  have hϱ1 : 1 < ϱ₁ := by linarith
  have hbase : Y ≤ δ' / 4 * (ϱ₁ - 1) := by
    calc Y = Y * (δ' / δ') := by rw [div_self hδ'.ne', mul_one]
      _ = δ' / 4 * (4 * Y / δ') := by ring
      _ ≤ δ' / 4 * (ϱ₁ - 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hpY : (p.natAbs : ℝ) * Real.log L ≤ Y := by
    rw [hY]
    exact mul_le_mul_of_nonneg_right (by linarith) hlog
  have hdY : 4 * Fintype.card ι * Real.log L ≤ Y := by
    have h1 : 0 ≤ (p.natAbs : ℝ) * Real.log L := by positivity
    rw [hY]
    linarith
  have hsum : 2 * Fintype.card ι * Real.log L ≤ δ' / 4 / 2 * (ϱ₁ - 1) := by linarith
  have hrate : ∀ lam : ℝ, lam ≤ δ' / 2 →
      (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - δ' / 4) * (ϱ₁ - 1) := by
    intro lam hlam
    have h1 : δ' / 4 * (ϱ₁ - 1) ≤ (δ' - lam - δ' / 4) * (ϱ₁ - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hS := layerSumConst_nonneg (Fintype.card ι) L (δ' / 4)
  obtain ⟨ε₂, hε₂⟩ : ∃ r : ℝ, r = min ε₁ εS := ⟨_, rfl⟩
  have hε₂0 : 0 < ε₂ := by
    rw [hε₂]
    exact lt_min hε₁ hεS
  obtain ⟨Cp, hCp⟩ : ∃ r : ℝ, r = B * (L : ℝ) ^ p.natAbs *
      Real.exp ((2 * (δ' / 2) + δ' / 4) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ' / 4) := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ r : ℝ, r = ε₂ + 2 * Fintype.card ι * ε₂ ^ 2 * (L : ℝ) ^ 4 := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ r : ℝ, r = Fintype.card ι * ε₂ * (L : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ r : ℝ, r = (L : ℝ) ^ (p + 2).natAbs *
      Real.exp ((p + 2).natAbs * (Real.log L / (ϱ₁ - 1)) + δ' / 2) := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ r : ℝ, r = (L : ℝ) ^ (p + 1).natAbs *
      Real.exp ((p + 1).natAbs * (Real.log L / (ϱ₁ - 1)) + δ' / 2) := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ r : ℝ, r = Real.exp (δ' / 2 *
      ((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) * L)) :=
    ⟨_, rfl⟩
  have hCp0 : 0 ≤ Cp := by rw [hCp]; positivity
  have hP10 : 0 ≤ P1 := by rw [hP1]; positivity
  have hP20 : 0 ≤ P2 := by rw [hP2]; positivity
  have hK20 : 0 ≤ K2 := by rw [hK2]; positivity
  have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
  have hE'0 : 0 ≤ E' := by rw [hE']; positivity
  refine ⟨δ', ϱ₁, δ₀, ε₂, ν₀, hδ', hϱ1, hδ₀, hε₂0, fun β hβ0 hβ1 ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := HS β hβ0 hβ1
  refine ⟨C * ((L : ℝ) ^ (p.natAbs + 2) * E' * (Cp + 2 + (P1 * K2 + P2 * (K1 + K1 ^ 2)) * Cp)),
    by positivity, fun n _ k Ω hgeom hn hsep o ho ho' U M δ hM hδ hδδ hQ ε hε0 hε hU hdiv lam
      hlam hlam' c₀ t A A₁ hA hA₁ ht hH hΔ ν x μ ↦ ?_⟩
  have hsep0 : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hm₀ (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hεa : ε ≤ ε₁ := hε.trans (by rw [hε₂]; exact min_le_left _ _)
  have hεb : ε ≤ εS := hε.trans (by rw [hε₂]; exact min_le_right _ _)
  have hx := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have h := H n L k Ω ϱ₁ hgeom hmr hsep U ε hε0 hεb hU hdiv
    ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹) B δ' hB
    (fun c hc f m₀ hf hm' z ↦ (hS1 n k Ω hgeom hn hsep0 o ho ho' U M δ hM hδ hδδ hQ ε hε0 hεa hU
      c hc f m₀ hf hm' z).1)
    (fun c hc f m₀ hf hm' z μ' ↦ (hS1 n k Ω hgeom hn hsep0 o ho ho' U M δ hM hδ hδδ hQ ε hε0 hεa
      hU c hc f m₀ hf hm' z).2 μ')
    p lam (δ' / 4) hlam (by positivity) (hrate lam hlam') hsum c₀ t A A₁ hA hA₁ ht hH hΔ ν x μ
  refine h.trans (key C A A₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC hA hA₁ (by positivity) ?_
    (by positivity) ?_ (by positivity) ?_ (by positivity) ?_ (by positivity) ?_ (by positivity)
    (by positivity) ?_ (zpow_nonneg hx.le _) (Real.exp_pos _).le)
  · rw [hCp]
    gcongr
  · rw [hP1]
    gcongr
  · rw [hK2]
    gcongr
  · rw [hP2]
    gcongr
  · rw [hK1]
    gcongr
  · rw [hE']
    gcongr

/-- **Joint example of the premises of the Schauder step for a Hölder source at every geometry**
(`exists_norm_torusDiffMatrix_covariantStep_inv_cellKernel_le_of_holder`). Exercises: (i) PREMISE
SATISFIABILITY only. For every `L ≥ 2`, `a > 0`, `p` and `0 < β < 1`, with the constants of that
theorem at the cell lower bound `γ = cellBound d (1/2) a 0 > 0` of the flat axial cell sum, every
premise holds together on every torus `(ℤ/n)^ι` with `n ≥ ν₀`, and the theorem is applied there:
depth `0`, the colour space `ℂ^1`, the flat field, its axial transports, `λ = 0`, `c₀ = x` and the
source `t = 0` with `A = A₁ = 0`, whose transported differences vanish. Nothing is claimed about the
conclusion, which reads `0 ≤ 0`. Not exercised: a curved field, a coarse geometry, a nonzero
source. -/
theorem exists_norm_covariantStep_inv_cellKernel_le_of_holder_flat [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (p : ℤ) :
    ∃ ν₀ : ℕ, ∀ β : ℝ, 0 < β → β < 1 → ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n], ν₀ ≤ n →
      ∀ (ν : ι) (x : ι → ZMod n) (μ : ι),
      ‖euclideanField (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) *ᵥ
        (covariantStep (Pi.single · 1) 1 ν *ᵥ
          ((multiscaleOperator L 0 (fun _ ↦ (univ : Finset (ι → ZMod n))) 1
            (cellKernelMatrix L 0 (fun _ ↦ (univ : Finset (ι → ZMod n)))
              (fun _ y ↦ ((layerTransport (univ : Finset ι).toList L 0
                (fun _ ↦ (univ : Finset (ι → ZMod n))) 1 y :
                  unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) :
                  EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))) a)⁻¹ *ᵥ 0))) (x, μ)‖ ≤
        C * (0 + 0) * layerScale L 0 (fun _ ↦ (univ : Finset (ι → ZMod n))) x ^ p *
          Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) 0 (fun _ ↦ (univ : Finset (ι → ZMod n)))
              x x)) := by
  obtain ⟨δ', ϱ₀, δ₀, ε₁, ν₀, hδ', -, hδ₀, hε₁, H⟩ :=
    exists_norm_torusDiffMatrix_covariantStep_inv_cellKernel_le_of_holder ι Unit hL ha
      (cellBound_one_pos (ι := ι) ha) p
  refine ⟨ν₀, fun β hβ0 hβ1 ↦ ?_⟩
  obtain ⟨C, hC, HC⟩ := H β hβ0 hβ1
  refine ⟨C, hC, fun n _ hn ν x μ ↦ ?_⟩
  have hgeom : IsMultiscaleGeometry L 0 (fun _ ↦ (univ : Finset (ι → ZMod n))) :=
    ⟨by omega, by simp, fun _ _ _ ↦ Finset.Subset.refl _, fun _ _ _ _ y _ _ ↦ mem_univ y⟩
  have hn' : ν₀ * L ^ 0 ≤ n := by simpa using hn
  have hz0 : ∀ y : ι → ZMod n, euclideanField (0 : (ι → ZMod n) × Unit → ℂ) y = 0 := fun y ↦ by
    ext i
    simp [euclideanField]
  have hdiv0 : ∀ l : LatticeLink (ι → ZMod n) ι, plaquetteDivergence (Pi.single · 1) 1
      (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) l = 0 := fun l ↦ by
    simp [plaquetteDivergence_apply, squareHolonomy]
  exact HC n 0 (fun _ ↦ univ) hgeom hn' (fun j _ hjk ↦ absurd hjk (Nat.not_lt_zero j))
    (univ : Finset ι).toList (nodup_toList _) (fun μ' ↦ mem_toList.2 (mem_univ μ')) 1 _ 0
    isAveragingKernel_layerTransport le_rfl hδ₀.le
    (isCellAverage_layerCellSumMatrix_one hgeom ha.le) 0 le_rfl hε₁.le
    (fun pl ↦ by rw [norm_plaquetteHolonomy_one_sub_one]; simp)
    (fun l ↦ by rw [hdiv0 l]; simp) 0 le_rfl (by positivity) x 0 0 0 le_rfl le_rfl
    (fun y ↦ by rw [hz0 y]; simp) (fun y q _ ↦ by simp [hz0])
    (by rw [mulVec_zero, mulVec_zero]) ν x μ

end Class

section Witness

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The premises of the weighted local Schauder bound hold together at a curved field** (those of
`exists_norm_covariantDiff_le_zpow_of_covariantLaplacian_eq_holder`, at `L = 1`, depth `0`, the
constant domains, rate `0` and corner `0`): for `ε₀ > 0`, `β ≥ 0`, directions `μ₀ < ν₀`, `ν` and
`p`, a torus carries the constant curvature field `U` of one flux quantum in the plane `(μ₀, ν₀)`,
with every plaquette within `α ≤ ε₀` of `1` and its plaquette at the origin not `1`, the unit
vector `w = t` at the origin, `f = D* D w - (D t)(·, ν)`, and constants of every weighted bound.
Exercises: (i) premise satisfiability; (iii) non-degeneracy (the curvature and `w ≠ 0` are
conjuncts). Not exercised: a coarse geometry (`ℓ = 1` here). -/
theorem exists_covariantLaplacian_eq_holder_zpow_premises [Nonempty κ] {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) {ε₀ : ℝ} (hε₀ : 0 < ε₀) {β : ℝ} (hβ : 0 ≤ β) (ν : ι) (p : ℤ) :
    ∃ (n : ℕ) (_ : NeZero n) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (α ϱ : ℝ)
      (w t : (ι → ZMod n) × κ → ℂ) (f : (ι → ZMod n) → 𝔼) (Aw A A₁ Af : ℝ),
      IsMultiscaleGeometry 1 0 (fun _ ↦ (univ : Finset (ι → ZMod n))) ∧
      2 * ((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2)) *
        ((1 : ℕ) : ℝ) ≤ ϱ ∧
      (∀ j, 1 ≤ j → j < 0 → ∀ x ∉ (univ : Finset (ι → ZMod n)),
        ∀ y ∈ (univ : Finset (ι → ZMod n)), ϱ * ((1 : ℕ) : ℝ) ^ j <
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) ∧
      0 ≤ α ∧ α ≤ ε₀ ∧
      (∀ pl : LatticePlaquette (ι → ZMod n) ι, pl.site ∈ (univ : Finset (ι → ZMod n)) →
        ‖((plaquetteHolonomy (Pi.single · 1) U pl : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          α / layerScale 1 0 (fun _ ↦ (univ : Finset (ι → ZMod n))) pl.site ^ 2) ∧
      0 ≤ Aw ∧ 0 ≤ A ∧ 0 ≤ A₁ ∧ 0 ≤ Af ∧
      (∀ y, euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ w) y =
        euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ t) (y, ν) +
          f y) ∧
      (∀ y, ‖euclideanField w y‖ ≤
        Aw * layerScale 1 0 (fun _ ↦ (univ : Finset (ι → ZMod n))) y ^ (p + 1) *
          Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) ((1 : ℕ) : ℝ) 0
              (fun _ ↦ (univ : Finset (ι → ZMod n))) y 0))) ∧
      (∀ y, ‖euclideanField t y‖ ≤
        A * layerScale 1 0 (fun _ ↦ (univ : Finset (ι → ZMod n))) y ^ p *
          Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) ((1 : ℕ) : ℝ) 0
              (fun _ ↦ (univ : Finset (ι → ZMod n))) y 0))) ∧
      (∀ y, ‖f y‖ ≤
        Af * layerScale 1 0 (fun _ ↦ (univ : Finset (ι → ZMod n))) y ^ (p - 1) *
          Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) ((1 : ℕ) : ℝ) 0
              (fun _ ↦ (univ : Finset (ι → ZMod n))) y 0))) ∧
      (∀ y (q : List (ι × Bool)),
        (q.length : ℝ) ≤ layerScale 1 0 (fun _ ↦ (univ : Finset (ι → ZMod n))) y →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y q : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (euclideanField t (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q)) -
          euclideanField t y‖ ≤
        A₁ * layerScale 1 0 (fun _ ↦ (univ : Finset (ι → ZMod n))) y ^ p *
          ((q.length : ℝ) / layerScale 1 0 (fun _ ↦ (univ : Finset (ι → ZMod n))) y) ^ β *
          Real.exp (-(0 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) ((1 : ℕ) : ℝ) 0
              (fun _ ↦ (univ : Finset (ι → ZMod n))) y 0))) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧ w ≠ 0 := by
  obtain ⟨n, hn, U, ε, w, t, f, W, T, TH, F, -, hε0, hεε, hU, hTH, heq, hw, ht, hf, hH, hU1,
    hw0⟩ := exists_covariantLaplacian_eq_covariantDiff_holder_premises (κ := κ) hμν hε₀ hβ ν
  have hℓ : ∀ y : ι → ZMod n, layerScale 1 0 (fun _ ↦ (univ : Finset (ι → ZMod n))) y = 1 :=
    fun y ↦ by simp [layerScale]
  refine ⟨n, hn, U, ε, 2 * ((Fintype.card ι : ℝ) *
      (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2)) * ((1 : ℕ) : ℝ), w, t, f, W, T,
    TH, F, ⟨le_rfl, by simp, fun _ _ _ ↦ Finset.Subset.refl _, fun _ _ _ _ y _ _ ↦ mem_univ y⟩,
    le_rfl, fun j _ hj ↦ absurd hj (Nat.not_lt_zero j), hε0, hεε,
    fun pl _ ↦ by simpa [hℓ] using hU pl, (norm_nonneg _).trans (hw 0),
    (norm_nonneg _).trans (ht 0), hTH, (norm_nonneg _).trans (hf 0), heq,
    fun y ↦ by simpa [hℓ] using hw y, fun y ↦ by simpa [hℓ] using ht y,
    fun y ↦ by simpa [hℓ] using hf y,
    fun y q hq ↦ by simpa [hℓ] using hH y q (by simpa [hℓ] using hq), hU1, hw0⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_apply_sub_le_zpow_of_covariantDiff_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_pathHolonomy_apply_sub_le_zpow_of_covariantDiff_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_torusDiffMatrix_covariantStep_inv_cellKernel_le_of_holder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_torusDiffMatrix_covariantStep_inv_cellKernel_le_of_holder

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_apply_sub_le_zpow_of_eq_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_pathHolonomy_apply_sub_le_zpow_of_eq_sub

/-- info:
'LatticeGauge.Multiscale.exists_norm_covariantStep_inv_cellKernel_le_of_holder_flat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_covariantStep_inv_cellKernel_le_of_holder_flat

/-- info:
'LatticeGauge.Multiscale.exists_covariantLaplacian_eq_holder_zpow_premises'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_covariantLaplacian_eq_holder_zpow_premises
