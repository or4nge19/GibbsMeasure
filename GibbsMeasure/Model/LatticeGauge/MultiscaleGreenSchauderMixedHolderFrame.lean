/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenSchauderMixedHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenSchauderMixedFrame

/-!
# The Schauder step with a Hölder source in the transported Hölder norm, at every geometry

* `exists_norm_pathHolonomy_covariantStep_inv_cellKernel_sub_le_of_holder`: the second covariant
  differences of the scalar Green function on a Hölder source in `Y_p` are Hölder at every exponent
  below the exponent of the source, with constants chosen before the torus, the geometry, the
  averaging kernel, the field and the source;
* `IsUniformAveragingFrame.exists_norm_pathHolonomy_covariantStep_inv_landau_of_holder`: the same on
  the range of the Landau projection, at every uniformly averaging frame family.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.40), (3.45), pp. 397–398.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

section Class

variable (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The Schauder step for a Hölder source in the transported Hölder norm, at every geometry**
(the Hölder form of `exists_norm_torusDiffMatrix_covariantStep_inv_cellKernel_le_of_holder`: there
are `δ'`, `ϱ₀`, `δ₀`, `ε₁`, `ν₀` and, for all `0 ≤ α < β < 1`, a constant `C` such that): under
its hypotheses, for every word `q` from `x` of length at most `ℓ(x)`,
`‖T_q (∇_μ ∇_ν G′ t)(x_q) - (∇_μ ∇_ν G′ t)(x)‖ ≤ C (A + A₁) ℓ(x)^p e^{-λ D(x, c₀)} (|q| / ℓ(x))^α`.
Proof: the cell bounds of `exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette` in
`exists_norm_pathHolonomy_torusDiffMatrix_covariantStep_sub_le_of_holder`. -/
theorem exists_norm_pathHolonomy_covariantStep_inv_cellKernel_sub_le_of_holder
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    (p : ℤ) :
    ∃ δ' ϱ₀ δ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < δ' ∧ 1 < ϱ₀ ∧ 0 < δ₀ ∧ 0 < ε₁ ∧
      ∀ α β : ℝ, 0 ≤ α → α < β → β < 1 → ∃ C ≥ 0,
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
      ∀ (ν : ι) (x : ι → ZMod n) (μ : ι) (q : List (ι × Bool)),
      (q.length : ℝ) ≤ layerScale L k Ω x →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x q : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼)
          (euclideanField (torusDiffMatrix U *ᵥ (covariantStep (Pi.single · 1) U ν *ᵥ
            ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ t)))
            (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x q, μ)) -
        euclideanField (torusDiffMatrix U *ᵥ (covariantStep (Pi.single · 1) U ν *ᵥ
          ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ t))) (x, μ)‖ ≤
        C * (A + A₁) * layerScale L k Ω x ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c₀)) *
          ((q.length : ℝ) / layerScale L k Ω x) ^ α := by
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
  obtain ⟨εS, hεS, HS⟩ := exists_norm_pathHolonomy_torusDiffMatrix_covariantStep_sub_le_of_holder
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
      (((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) + 1) *
        L)) :=
    ⟨_, rfl⟩
  have hCp0 : 0 ≤ Cp := by rw [hCp]; positivity
  have hP10 : 0 ≤ P1 := by rw [hP1]; positivity
  have hP20 : 0 ≤ P2 := by rw [hP2]; positivity
  have hK20 : 0 ≤ K2 := by rw [hK2]; positivity
  have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
  have hE'0 : 0 ≤ E' := by rw [hE']; positivity
  refine ⟨δ', ϱ₁, δ₀, ε₂, ν₀, hδ', hϱ1, hδ₀, hε₂0, fun α β hα0 hαβ hβ1 ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := HS α β hα0 hαβ hβ1
  refine ⟨C * ((L : ℝ) ^ (2 * p.natAbs + 3) * E' *
      (Cp + 2 + (P1 * K2 + P2 * (K1 + K1 ^ 2)) * Cp)),
    by positivity, fun n _ k Ω hgeom hn hsep o ho ho' U M δ hM hδ hδδ hQ ε hε0 hε hU hdiv lam
      hlam hlam' c₀ t A A₁ hA hA₁ ht hH hΔ ν x μ q hq ↦ ?_⟩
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
    q hq
  refine h.trans (mul_le_mul_of_nonneg_right (key C A A₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC hA hA₁
    (by positivity) ?_ (by positivity) ?_ (by positivity) ?_ (by positivity) ?_ (by positivity) ?_
    (by positivity) (by positivity) ?_ (zpow_nonneg hx.le _) (Real.exp_pos _).le)
    (by positivity))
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

end Class

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

section Frame

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The Schauder step for a Hölder source on the range of the Landau projection, in the
transported Hölder norm, at every uniformly averaging frame family** (the second covariant
differences of the scalar Green function, T. Bałaban, CMP 99 (1985), 389, (3.40), (3.45),
pp. 397–398; the Hölder form of
`IsUniformAveragingFrame.exists_norm_covariantStep_inv_landau_le_of_holder`: there are `λ₀`, `ϱ₀`,
`ε₂`, `ν₀` and, for all `0 ≤ α < β < 1`, a constant `C` such that): under its hypotheses, with
`β` the Hölder exponent of `s`, for every word `q` from `x` of length at most `ℓ(x)`,
`‖T_q (∇_μ ∇_ν G′ ℛ s)(x_q) - (∇_μ ∇_ν G′ ℛ s)(x)‖ ≤
C (A + A₁) ℓ(x)^p e^{-λ D(x, c₀)} (|q| / ℓ(x))^α`. Proof: as that theorem, with
`exists_norm_pathHolonomy_covariantStep_inv_cellKernel_sub_le_of_holder`. -/
theorem IsUniformAveragingFrame.exists_norm_pathHolonomy_covariantStep_inv_landau_of_holder
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (p : ℤ) :
    ∃ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ α β : ℝ, 0 ≤ α → α < β → β < 1 → ∃ C ≥ 0,
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖plaquetteDivergence (Pi.single · 1) 1 (fun l ↦ ρ (φ (U l))) l‖ ≤
          ε / layerScale L k Ω l.site ^ 3) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : (ι → ZMod (towerSize L N K)) × κ → ℂ)
        (A A₁ : ℝ), 0 ≤ A → 0 ≤ A₁ →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      (∀ y (q : List (ι × Bool)), (q.length : ℝ) ≤ layerScale L k Ω y →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
            (fun l ↦ ρ (φ (U l))) y q : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            (euclideanField s (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) y q)) -
          euclideanField s y‖ ≤
        A₁ * layerScale L k Ω y ^ p * ((q.length : ℝ) / layerScale L k Ω y) ^ β *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (ν : ι) (x : ι → ZMod (towerSize L N K)) (μ : ι) (q : List (ι × Bool)),
      (q.length : ℝ) ≤ layerScale L k Ω x →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
          (fun l ↦ ρ (φ (U l))) x q : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          (covariantStep (Pi.single · 1) (fun l ↦ ρ (φ (U l))) ν *ᵥ
            ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                    fun y ↦ s y.1) ⟨q, mem_univ _⟩)))
          (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x q, μ)) -
      euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          (covariantStep (Pi.single · 1) (fun l ↦ ρ (φ (U l))) ν *ᵥ
            ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                (multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                    fun y ↦ s y.1) ⟨q, mem_univ _⟩))) (x, μ)‖ ≤
        C * (A + A₁) * layerScale L k Ω x ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) *
          ((q.length : ℝ) / layerScale L k Ω x) ^ α := by
  obtain ⟨δ', ϱs, δ₀, εs, νs, hδ', -, hδ₀, hεs, HS⟩ :=
    exists_norm_pathHolonomy_covariantStep_inv_cellKernel_sub_le_of_holder ι κ hL ha hγ p
  obtain ⟨C₂, lam₂, ϱ₂, e₂, ν₂, hC₂, hlam₂, he₂, H2⟩ :=
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha p
  obtain ⟨B₃, β₃, ϱ₃, ε₃, -, -, hε₃, hK⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq hγ hε₁ hC₀ hCρ hρ hL ha
  have hL0 : 0 < L := by omega
  refine ⟨min (δ' / 2) lam₂, max (max ϱ ϱs) (max (max ϱ₂ ϱ₃) (2 * L)),
    min (min ε₁ e₂) (min ε₃ (min (εs / (Cρ + 1)) (δ₀ / (C₀ + 1)))), max νs ν₂,
    lt_min (half_pos hδ') hlam₂, by positivity, fun α β hα0 hαβ hβ1 ↦ ?_⟩
  obtain ⟨Cs, hCs, HSβ⟩ := HS α β hα0 hαβ hβ1
  obtain ⟨X, hX⟩ : ∃ r : ℝ, r = (L : ℝ) ^ (p - 1).natAbs *
      Real.exp (min (δ' / 2) lam₂ * (1 * L)) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  refine ⟨Cs * (2 + C₂ + C₂ * X), by positivity,
    fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU hdiv lam hlam hlamle c₀ s A A₁
      hA hA₁ hs hHs ν x μ q hq ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ max (max ϱ ϱs) (max (max ϱ₂ ϱ₃) (2 * L))) :=
    fun t ht htk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
        (hsep t ht htk x hx y hy)
  have hεa : ε ≤ ε₁ := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεb : ε ≤ e₂ := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεc : ε ≤ ε₃ := hεε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεd : (Cρ + 1) * ε ≤ εs := (le_div_iff₀' (by positivity)).1
    (hεε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεe : C₀ * ε ≤ δ₀ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  obtain ⟨hMk, hQ⟩ := hΦ N K k Ω hgeom hkK hM₀
    (hsep' ((le_max_left _ _).trans (le_max_left _ _))) o ho ho' F hF U ε hε hεa hU
  have hνk : νs * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    calc νs * L ^ k ≤ N * L ^ K :=
          Nat.mul_le_mul ((le_max_left _ _).trans hν) (Nat.pow_le_pow_right hL0 hkK)
      _ = L ^ K * N := Nat.mul_comm _ _
  have hUρ : ∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) pl : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          (Cρ + 1) * ε / layerScale L k Ω pl.site ^ 2 := by
    intro pl
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) pl =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U pl)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    have hℓ := pow_pos (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le pl.site) 2
    rw [he]
    calc _ ≤ Cρ * ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ := hρ _
      _ ≤ Cρ * (ε / layerScale L k Ω pl.site ^ 2) := mul_le_mul_of_nonneg_left (hU pl) hCρ
      _ ≤ (Cρ + 1) * ε / layerScale L k Ω pl.site ^ 2 := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (div_nonneg hε hℓ.le)
  have hdiv' : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖plaquetteDivergence (Pi.single · 1) 1 (fun l ↦ ρ (φ (U l))) l‖ ≤
        (Cρ + 1) * ε / layerScale L k Ω l.site ^ 3 := fun l ↦
    (hdiv l).trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left hε
      (le_add_of_nonneg_left hCρ)) (pow_pos (layerScale_pos hgeom.one_le l.site) 3).le)
  have hBu : IsUnit (multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a) := by
    open scoped ComplexOrder in
    exact (posDef_multiscaleOperatorOn_of_isCellAverage hgeom ha.le hγ hQ univ).isUnit
  have hKu := (hK N K k Ω hgeom hkK hM₀
    (hsep' ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))))
    o ho ho' F hF U ε hε hεc hU univ (fun x _ ↦ mem_univ x)).1
  have hΔ := conjTranspose_torusDiffMatrix_mul_self_mulVec_inv_mulVec_landau hgeom hQ.supp hBu hKu
    (fun y ↦ s y.1)
  have h2 := H2 N K k Ω hgeom hkK hM₀ ((le_max_right _ _).trans hν)
    (hsep' ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))) o ho ho' F hF
    U ε hε hεb hU lam hlam (hlamle.trans (min_le_right _ _)) c₀ s A hs
  generalize multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
    (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a = R at hΔ h2 ⊢
  have hP : ∀ q : (ι → ZMod (towerSize L N K)) × κ, (R *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩ =
      s q - ((1 - R) *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩ := fun q ↦ by
    simp only [sub_mulVec, one_mulVec, Pi.sub_apply, sub_sub_cancel]
  have hev : ∀ z : ι → ZMod (towerSize L N K),
      euclideanField (fun q ↦ (R *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩) z =
        euclideanField s z -
          euclideanField (fun q ↦ ((1 - R) *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩) z := fun z ↦ by
    ext i
    exact hP (z, i)
  have h2L : 2 * (L : ℝ) ≤ max (max ϱ ϱs) (max (max ϱ₂ ϱ₃) (2 * L)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hv : ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι),
      ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
        fun w ↦ ((1 - R) *ᵥ fun y ↦ s y.1) ⟨w, mem_univ _⟩) (z, μ')‖ ≤
        C₂ * A * layerScale L k Ω z ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) :=
    fun z μ' ↦ (h2 z).2 μ'
  have hHt : ∀ (y : ι → ZMod (towerSize L N K)) (q : List (ι × Bool)),
      (q.length : ℝ) ≤ layerScale L k Ω y →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
          (fun l ↦ ρ (φ (U l))) y q : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField (fun w ↦ (R *ᵥ fun y ↦ s y.1) ⟨w, mem_univ _⟩)
            (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) y q)) -
          euclideanField (fun w ↦ (R *ᵥ fun y ↦ s y.1) ⟨w, mem_univ _⟩) y‖ ≤
        (A₁ + C₂ * A * ((L : ℝ) ^ (p - 1).natAbs * Real.exp (lam * (1 * L)))) *
          layerScale L k Ω y ^ p * ((q.length : ℝ) / layerScale L k Ω y) ^ β *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀)) :=
    norm_pathHolonomy_apply_sub_le_zpow_of_eq_sub (L := L) (k := k) (Ω := Ω) hgeom hsep h2L
      (fun l ↦ ρ (φ (U l))) s _ _ hev p hlam (mul_nonneg hC₂ hA) hβ1.le c₀ hHs hv
  refine (HSβ (towerSize L N K) k Ω hgeom hνk
    (hsep' ((le_max_right _ _).trans (le_max_left _ _))) o ho ho' (fun l ↦ ρ (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεe hQ ((Cρ + 1) * ε)
    (by positivity) hεd hUρ hdiv' lam hlam (hlamle.trans (min_le_left _ _)) c₀
    (fun q ↦ (R *ᵥ fun y ↦ s y.1) ⟨q, mem_univ _⟩) ((1 + C₂) * A)
    (A₁ + C₂ * A * ((L : ℝ) ^ (p - 1).natAbs * Real.exp (lam * (1 * L))))
    (by positivity) (by positivity) (fun y ↦ ?_)
    hHt hΔ ν x μ q hq).trans
    (mul_le_mul_of_nonneg_right (landauHolderBound_le hCs hC₂ hX0 hA hA₁ ?_
      (zpow_nonneg (layerScale_pos hgeom.one_le x).le _) (Real.exp_pos _).le)
      (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _)
        (layerScale_pos hgeom.one_le x).le) _))
  · rw [hev]
    exact (norm_sub_le _ _).trans ((add_le_add (hs y) (h2 y).1).trans_eq (by ring))
  · rw [hX]
    gcongr

end Frame

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_covariantStep_inv_cellKernel_sub_le_of_holder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_covariantStep_inv_cellKernel_sub_le_of_holder

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_covariantStep_inv_landau_of_holder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_covariantStep_inv_landau_of_holder
