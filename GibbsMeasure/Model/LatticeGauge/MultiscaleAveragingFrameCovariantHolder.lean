/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFramePointwise
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCovariantHolder

/-!
# Transported Hölder bounds of the `1`-form Green operator for uniformly averaging frames
AGAINST THE PRINT'S SETTING, FIRST: T. Bałaban, CMP 99 (1985), 389, Theorem 3.3 (p. 399) states
(3.43) (p. 398) for `G` on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` under the regularity
conditions (3.35); here the domain is the torus `(ℤ/L^K N)^ι` of a uniformly averaging frame family
(`IsUniformAveragingFrame`), the background enters through its plaquettes only, and the line sums
are the covariant model `levelLineSumMatrix` (ANOTHER OBJECT than the print's `Q_j(U)` of (3.15)).
The operator is `T = G⁻¹ + E_loc` with the LOCAL part `E_loc` only: the print's `Δ'(U)` of (3.10)
enters through its block Schur bound, its range and its row sums, kept as premises. The averaged
part of the print's operator is absent: the averaged part of the Hessian (T. Bałaban, CMP 99 (1985),
389, (3.131), p. 422) needs a separate argument, not given here. The frame theorems of
`MultiscaleAveragingFramePointwise` give the value, covariant gradient and Hodge-Laplace bounds of
`T⁻¹ f` on a source in one cell, and the cutoff lifts of `MultiscaleOneFormCovariantHolder` turn
them into transported Hölder bounds:

* `IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_covariantDiff_inv_add_le_local`: the first
  entry of (3.43) in this setting, the cut covariant gradient `ζ D_μ' (T⁻¹ f)_ν'`, with the
  constants of `IsUniformAveragingFrame.exists_laplacian_inv_add_le_local_of_plaquette` at `E = 0`
  and of `exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le`.
* `IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_inv_codiff_add_le_local`: the second
  entry of (3.43) in this setting, a cut component of `T⁻¹ ∇_U* J` for a two-index source `J` on one
  cell, the premises of `exists_norm_pathHolonomy_smul_inv_oneFormOperator_codiff_sub_le` discharged
  at the frame's data as in `IsUniformAveragingFrame.exists_laplacian_inv_add_le_local`, `E_loc`
  Hermitian with its three premises kept.
-/

@[expose] public section

open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

attribute [local instance] instDecidableEqLevelBondRows

/-- **The transported Hölder bound of the cut covariant gradient of `T⁻¹ f` for every uniformly
averaging frame family, at the local part only** (the averaged part `E = 0`; the averaged part of
the Hessian (T. Bałaban, CMP 99 (1985), 389, (3.131), p. 422) needs a separate argument, not given
here). The frame form of `exists_norm_pathHolonomy_smul_covariantDiff_inv_oneFormOperator_sub_le` at
`E = 0`: the constants, hypotheses and regime of
`IsUniformAveragingFrame.exists_laplacian_inv_add_le_local_of_plaquette` at `E = 0` (its row-to-cell
premise on `E` then holds with `v_E = 0`), with the block Schur bound `𝒩_ν(S E_loc S) ≤ e₀`, the
range `R_l` and the row sums `e` of the local part `E_loc` KEPT as premises, and the constants `ε₀`,
`C` of `exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le` at the observation radius `R`,
under `L² Cρ ε ≤ ε₀` and `2 r_* L ≤ ϱ` (`r_* = d (3 (d (R + 3) + 6) + 2)`): the operator `T = G⁻¹ +
E_loc` at the covariant line sums `levelLineSumMatrix` (ANOTHER OBJECT than the print's `Q_j(U)` of
(3.15)) is invertible, and for `f` on the cell of a corner `c` with colour vectors of norm at most
`M₀`, `u = T⁻¹ f` read on every bond, every `0 ≤ β < 1`, observation site `y`, scalar `ζ` with `‖ζ‖
≤ Z`, vanishing outside `R ℓ(y)` of `y` and with `ℓ(y)^β ‖ζ(z') - ζ(z)‖ ≤ Z_β d(z, z')^β` whenever
`d(z, z') ≤ ℓ(y)`, every site `x`, word `w` and directions `ν'`, `μ'`: `‖T_w (ζ D_μ' u_ν')(x_w) - (ζ
D_μ' u_ν')(x)‖ ≤ (Q + 2 F_v L) (Z_β + Z) ℓ(y)^{1-β} |w|^β e E`, with `F_v = 2 c_p κ_{μ/4} F₀ M₀` and
`N₀ = F₄ M₀` the value / covariant-gradient and Hodge-Laplace constants of the frame theorem at `v_E
= 0`, `κ₀ = Cρ ε`, `Q` the constant of `exists_norm_pathHolonomy_covariantDiff_component_sub_le` at
`(N₀, F_v, F_v)` and rate `μ/4`, `e = e^{(μ/4) (r_* L + 2 d)}` and `E = e^{-(μ/4) D(r(y), c)}`.
REDUCTION on the three premises on `E_loc`; BY SETTING at the instance; AGAINST THE PRINT, FIRST: T.
Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, states the first entry of (3.43) (p. 398) for `G`
on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ` under the regularity conditions (3.35); here the
torus, unit spacing, the plaquettes only in the place of (3.35), the line sums the covariant model,
and no averaged part. The range and row premises have the shape of
`layerDist_layerCorner_le_add_two_of_hessianCurlDefect_ne_zero` and
`sum_norm_hessianCurlDefect_apply_mul_layerScale_sq_le_mul` (the entries of the local part `Δ'` of
(3.10)); the block Schur premise is kept. -/
theorem IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_covariantDiff_inv_add_le_local
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (R : ℕ) :
    ∃ K₃ c_p δ c_g c_K lam lamK ϱK εK ε₀ C : ℝ, ∃ ν₀ : ℕ, 0 < K₃ ∧ 0 ≤ c_p ∧ 0 < δ ∧
    0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧ 0 < ε₀ ∧ 0 ≤ C ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N → 4 * L ^ k ≤ towerSize L N K → ν₀ ≤ N →
      ∀ ϱ : ℝ, ϱK ≤ ϱ →
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (L : ℝ) ^ 2 * (Cρ * ε) ≤ ε₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
      ∀ e₀ t : ℝ, e₀ ≤ K₃⁻¹ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
      ∀ Eloc : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) * Eloc *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      ∀ Rl e : ℝ, 0 ≤ e →
      (∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω b.1.1) (layerCorner L k Ω b'.1.1) ≤ Rl) →
      (∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L k Ω b'.1.1 ^ 2 ≤ e) →
      ∀ μ : ℝ, 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) →
      c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) *
        Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
          Fintype.card κ * e * Real.exp (μ / 4 * Rl)) ≤ 1 / 2 →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x))
        (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) a +
        Eloc.submatrix Subtype.val Subtype.val
      let F₀ : ℝ := 1 + √(Fintype.card ι) * (2 / K₃⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
          (8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))
      let F₄ : ℝ := 1 + √(Fintype.card ι) * (2 / K₃⁻¹ * Real.exp (2 * Fintype.card ι * t)) *
          (8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) +
        Fintype.card κ * e * Real.exp (μ / 4 * Rl) *
          (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * F₀)
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν' μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        let Fv : ℝ := 2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (F₀ * M₀)
        let N₀ : ℝ := F₄ * M₀
        let κ₀ : ℝ := Cρ * ε
        let u : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ :=
          fun b ↦ (T⁻¹ *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ ρ (φ (U l))) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
                  fun s ↦ u ((s.1, ν'), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
              fun s ↦ u ((s.1, ν'), s.2)) (x, μ')‖ ≤
        ((32 / (1 - β) * ((N₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
              Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) * Fv) +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * κ₀)) * (Fv * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * κ₀)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2) * (Fv * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * κ₀)) * (Fv * L) +
          ((C * ((L : ℝ) ^ 2 * κ₀)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - β)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * κ₀)) +
            (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * κ₀ + 12 * (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2))) * (Fv * (L : ℝ) ^ 2)) +
          2 * (Fv * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (Real.exp (μ / 4 *
            (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L +
              2 * Fintype.card ι)) *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c))) := by
  obtain ⟨K₃, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ν₀, h0, h1, h2, h3, h4, h5, h6, h7, h8, H⟩ :=
    hΦ.exists_laplacian_inv_add_le_local_of_plaquette hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨ε₀, hε₀, C, hC, H₁⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le (κ := κ) (ι := ι) R
  refine ⟨K₃, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ε₀, C, ν₀, h0, h1, h2, h3, h4, h5, h6, h7,
    h8, hε₀, hC, fun N K _ k Ω hgeom hkK hM' h4L hN ϱ hϱ hϱR hsep o ho ho' F hF U ε hε hεK hLε
      hU ν hν hνl hνK hθ hcond hϱL e₀ t he₀ ht ht1 htν hbud Eloc hE Rl e he hsupp hrow μ hμ hμt
      hμδ hμν hθμ hcondμ hsmall ↦ ?_⟩
  intro T F₀ F₄
  have key := H N K k Ω hgeom hkK hM' h4L hN ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK
    hθ hcond hϱL e₀ t he₀ ht ht1 htν hbud 0 Eloc (by rw [zero_add Eloc]; exact hE) Rl e he hsupp
    hrow 0 μ le_rfl hμ hμt hμδ hμν hθμ hcondμ hsmall (fun w x ν' ↦ by
      have hz := euclideanField_sub
        (0 : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) 0 (x, ν')
      rw [sub_self, sub_self] at hz
      simp only [Matrix.mul_zero, Matrix.zero_mulVec, hz, norm_zero, zero_mul, le_refl])
  simp only [zero_add, add_zero] at key
  refine ⟨key.1, fun c hc f hf M₀ hM β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν' μ' x w ↦ ?_⟩
  intro Fv N₀ κ₀ u
  have hb := key.2 c hc f hf M₀ hM
  have hU' : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ε / layerScale L k Ω p.site ^ 2 := by
    intro p
    have hp : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U p)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    rw [hp, mul_div_assoc]
    exact (hρ _).trans (mul_le_mul_of_nonneg_left (hU p) hCρ)
  have hadj := layer_add_single_le hgeom hsep (h7.trans_le hϱ).le
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM (0, Classical.arbitrary ι))
  have hκν : 0 ≤ layerSumConst (Fintype.card ι) L ν := layerSumConst_nonneg _ _ _
  have hF₀ : 0 ≤ F₀ := add_nonneg zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (div_nonneg zero_le_two (inv_pos.2 h0).le)
      (Real.exp_pos _).le)) (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (by norm_num) (Nat.cast_nonneg _)) ha.le) (Real.exp_pos _).le)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 (Real.sqrt_nonneg _))
        (mul_nonneg h4 hκν)) (mul_nonneg (mul_nonneg h3 (Nat.cast_nonneg _)) hκν))
        (sq_nonneg _))) ha.le)) (layerSumConst_nonneg _ _ _)) (Real.sqrt_nonneg _))
  have hFv : 0 ≤ Fv := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two h1)
    (layerSumConst_nonneg _ _ _)) (mul_nonneg hF₀ hM0)
  exact H₁ L β hβ0 hβ1 (towerSize L N K) k Ω ϱ hgeom hadj hϱR hsep (fun l ↦ ρ (φ (U l))) κ₀
    (mul_nonneg hCρ hε) hLε hU' u c (μ / 4) N₀ Fv Fv (div_nonneg hμ.le (by norm_num)) hFv hFv
    (fun z μ'' ↦ (hb z μ'').1) (fun z ν'' μ'' ↦ (hb z ν'').2.1 μ'')
    (fun z ν'' ↦ (hb z ν'').2.2) y ζ Z Zβ hZβ hζZ hζy hζβ ν' μ' x w

/-- **The transported Hölder bound of a cut component of `T⁻¹ ∇_U* J` for every uniformly averaging
frame family, at the local part only** (the averaged part `E = 0`; the averaged part of the
Hessian (T. Bałaban, CMP 99 (1985), 389, (3.131), p. 422) needs a separate argument, not given
here). The frame form of `exists_norm_pathHolonomy_smul_inv_oneFormOperator_codiff_sub_le` at `E
= 0`, its premises discharged at the frame's data as in
`IsUniformAveragingFrame.exists_laplacian_inv_add_le_local`: the scalar Green operator `G_s = (Dᴴ
D + Q'ᴴ W_a Q')⁻¹` with its value and gradient bounds at `(c_p, δ)`
(`exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette`), the Landau blocks at `(c_K
κ_ν, ν)` and `(c_g L κ_ν, ν)` (`IsUniformAveragingFrame.exists_blockSchurNorm_landau_le`), the
lower bound `K₃⁻¹` of `T` from that of the operator without `E_loc`
(`IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator`) and `𝒩_ν(S
E_loc S) ≤ e₀ ≤ K₃⁻¹`, the block Schur bound `m₀ = m_Q + p₀ + e₀` of the mass, `T` invertible
(`isUnit_and_blockNorm_scale_inv_mul_inv_oneFormLaplacian_add_le`), the cell average
`IsCellAverage` at `(a, γ)` and the row-to-cell bound of the covariant line sums with `v_Q = 8 d
a e^{2 μ (4 d L + 4)}`; the local part `E_loc` Hermitian with its block Schur bound, range `R_l`
and row sums `e` KEPT as premises, the smallness of the bootstrap of the second entry and `μ/4 ≤
δ_s` kept, and `L² Cρ ε ≤ ε₀`, `2 r_* L ≤ ϱ` for the constants `ε₀`, `C` (and `B_s`, `δ_s`) of
that theorem at `(R, L, a, a, γ)`: `T = G⁻¹ + E_loc` (the covariant line sums
`levelLineSumMatrix`, ANOTHER OBJECT than the print's `Q_j(U)` of (3.15)) is invertible, and for
a two-index source `J` on the bonds based in the cell of a corner `c` with colour vectors of norm
at most `H` and `u = T⁻¹ Xᴴ J` read on every bond, every component obeys, for every `0 ≤ β < 1`,
observation site `y`, scalar `ζ` as in that theorem, site `x` and word `w`, `‖T_w (ζ u_ν')(x_w) -
(ζ u_ν')(x)‖ ≤ (Q + 2 U₁ L) (Z_β + Z) ℓ(y)^{1-β} |w|^β e E`, the constants of that theorem at `γ
= K₃⁻¹`, `m₀`, `c_K κ_ν`, `c_g L κ_ν`, `v_E = 0` and `κ₀ = Cρ ε`. REDUCTION on the premises on
`E_loc`; BY SETTING at the instance; AGAINST THE PRINT, FIRST: T. Bałaban, CMP 99 (1985), 389,
Theorem 3.3, p. 399, states the second entry of (3.43) (p. 398) for `G` on a domain `Ω₀` with
Dirichlet conditions on `Ω₀ᶜ` under the regularity conditions (3.35); here the torus, unit
spacing, the plaquettes only in the place of (3.35), the line sums the covariant model, and no
averaged part. -/
theorem IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_inv_codiff_add_le_local [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (R : ℕ) :
    ∃ K₃ c_p δ c_g c_K lam lamK ϱK εK ε₀ C B_s δ_s : ℝ, ∃ ν₀ : ℕ, 0 < K₃ ∧ 0 ≤ c_p ∧ 0 < δ ∧
    0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧ 0 < ε₀ ∧ 0 ≤ C ∧ 0 ≤ B_s ∧
    0 < δ_s ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N → 4 * L ^ k ≤ towerSize L N K → ν₀ ≤ N →
      ∀ ϱ : ℝ, ϱK ≤ ϱ →
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (L : ℝ) ^ 2 * (Cρ * ε) ≤ ε₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
      ∀ e₀ t : ℝ, e₀ ≤ K₃⁻¹ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
      ∀ Eloc : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ, Eloc.IsHermitian →
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) * Eloc *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      ∀ Rl e : ℝ, 0 ≤ e →
      (∀ b b', Eloc b b' ≠ 0 → layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω b.1.1) (layerCorner L k Ω b'.1.1) ≤ Rl) →
      (∀ b, ∑ b', ‖Eloc b b'‖ * layerScale L k Ω b'.1.1 ^ 2 ≤ e) →
      ∀ μ : ℝ, 0 < μ → μ ≤ t → 8 * μ ≤ δ → 2 * μ ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1) → μ / 4 ≤ δ_s →
      c_p * L * layerSumConst (Fintype.card ι) L (μ / 4) *
          (Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
            Fintype.card κ * e * L * Real.exp (Real.log L / (ϱ - 1) * Rl) *
              Real.exp (μ / 4 * Rl)) ≤ 1 / 2 →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x))
        (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) a +
        Eloc.submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        let κ₀ : ℝ := Cρ * ε
        let m₀ : ℝ := a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
              Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
            (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
              (c_K * layerSumConst (Fintype.card ι) L ν) + e₀
        let F_E : ℝ := 2 * (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀) / K₃⁻¹) +
            √(Fintype.card ι) * Real.exp 1 * t / √K₃⁻¹) / √K₃⁻¹ *
          Real.exp (2 * Fintype.card ι * t) *
          (8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) *
          √((L : ℝ) ^ Fintype.card ι) * (Fintype.card ι * H)
        let U₁ : ℝ := 2 * (B_s * H + c_p * L * layerSumConst (Fintype.card ι) L (μ / 4) * F_E)
        let F_M : ℝ := F_E + (Fintype.card κ * e * L * Real.exp (Real.log L / (ϱ - 1) * Rl) *
          Real.exp (μ / 4 * Rl) + a) * U₁
        let u : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun b ↦ (T⁻¹ *ᵥ
          (((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
              (b : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
            if r.1 = b.1.2 then torusDiffMatrix (fun l ↦ ρ (φ (U l))) r.2 (b.1.1, b.2) else 0 :
              Matrix _ _ ℂ).submatrix id (Subtype.val : BondOn (univ : Finset
                (ι → ZMod (towerSize L N K))) κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))ᴴ *ᵥ
            J)) ⟨b, Or.inl (mem_univ _)⟩
        let F' : ℝ := F_M + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
          Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) * U₁
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ ρ (φ (U l))) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (fun s ↦ u ((s.1, ν'), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
          ζ x • euclideanField (fun s ↦ u ((s.1, ν'), s.2)) x‖ ≤
        (((Fintype.card ι * (32 / (1 - β)) * (2 * (C * ((L : ℝ) ^ 2 * κ₀)) + 2 * 1) +
            6 * (1 + 2 * Fintype.card ι + Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) ^ 2 +
              (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2) +
              2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * κ₀))) + C * ((L : ℝ) ^ 2 * κ₀)) *
            (U₁ * L) +
          (Fintype.card ι * (32 / (1 - β)) +
            6 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) + 1)) * H + 6 * (F' * L)) +
          2 * (U₁ * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (Real.exp (μ / 4 * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) :
            ℝ) * L + 2 * Fintype.card ι)) *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c))) := by
  obtain ⟨Bs, δ', ϱ₀, δ₀, εs, ν₀, hBs, hδ', hδ₀, hεs, HS⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨c_g, c₀, c_K, lam, lamK, ϱK, εK, h1, _h2, h3, h4, h5, h6, h7, HLd⟩ :=
    hΦ.exists_blockSchurNorm_landau_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨K₀, ϱ₃, ε₃, hK₀, hε₃, HK⟩ :=
    hΦ.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨ε₀, hε₀, C, hC, B_s, δ_s, ϱ₄, hBs0, hδs, H6⟩ :=
    exists_norm_pathHolonomy_smul_inv_oneFormOperator_codiff_sub_le (κ := κ) (ι := ι) R L
      ha.le le_rfl hγ
  refine ⟨2 * K₀, Bs * Real.exp (2 * Fintype.card ι * δ'), δ', c_g, c_K, lam, lamK,
    max (max (max ϱK ϱ₀) ϱ₁) (max ϱ₃ ϱ₄),
    min (min (min εK ε₁) (min (εs / (Cρ + 1)) (δ₀ / (C₀ + 1)))) ε₃, ε₀, C, B_s, δ_s, ν₀,
    by positivity, by positivity, hδ', h1, h3, h4, h5,
    h6.trans_le ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),
    by positivity, hε₀, hC, hBs0, hδs,
    fun N K _ k Ω hgeom hkK hM' h4L hN ϱ hϱ hϱR hsep o ho ho' F hF U ε hε hεK hLε hU ν hν hνl
      hνK hθ hcond hϱL e₀ t he₀ ht ht1 htν hbud Eloc hEh hE Rl e he hsupp hrow μ hμ hμt hμδ hμν
      hθμ hcondμ hδsμ hsmall ↦ ?_⟩
  intro T
  have hsep' {r : ℝ} (hr : r ≤ ϱ) : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hϱA : max (max ϱK ϱ₀) ϱ₁ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱK : ϱK ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱA)
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱA)
  have hϱ₁ : ϱ₁ ≤ ϱ := (le_max_right _ _).trans hϱA
  have hϱ₃ : ϱ₃ ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱ₄ : ϱ₄ ≤ ϱ := (le_max_right _ _).trans ((le_max_right _ _).trans hϱ)
  have hεA : ε ≤ min (min εK ε₁) (min (εs / (Cρ + 1)) (δ₀ / (C₀ + 1))) :=
    hεK.trans (min_le_left _ _)
  have hε1 : ε ≤ εK := hεA.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ ε₁ := hεA.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : Cρ * ε ≤ εs := by
    have h := (le_div_iff₀ (by linarith only [hCρ] : (0 : ℝ) < Cρ + 1)).1
      (hεA.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [h, hε]
  have hε4 : C₀ * ε ≤ δ₀ := by
    have h := (le_div_iff₀ (by linarith only [hC₀] : (0 : ℝ) < C₀ + 1)).1
      (hεA.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [h, hε]
  have hε5 : ε ≤ ε₃ := hεK.trans (min_le_right _ _)
  have hfr := hΦ N K k Ω hgeom hkK hM' (hsep' hϱ₁) o ho ho' F hF U ε hε hε2 hU
  have HL := HLd N K k Ω hgeom hkK hM' ϱ hϱK hsep o ho ho' F hF U ε hε hε1 hU ν hν hνl hνK hθ
    hcond univ (fun _ _ ↦ mem_univ _)
  have hPr := (blockSchurNorm_landauProjection_le_of_le hgeom univ hν.le HL.1 HL.2.2.1
    HL.2.2.2).1
  have hQd := blockSchurNorm_scale_lineMass_scale_le o hgeom hϱL hsep (fun l ↦ ρ (φ (U l))) ha.le
    hν.le (S := univ) (κ := κ)
  have hE' : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
      (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          (layerScale L k Ω b.1.1 : ℂ)) * (0 + Eloc) *
        diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀ := by
    rw [zero_add Eloc]
    exact hE
  have hMb := blockSchurNorm_scale_oneFormMass_le_of_lineMass_le (fun l ↦ ρ (φ (U l)))
    (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x))
    (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) a
    (mQ := a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
      Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2)
    (p₀ := (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K * layerSumConst (Fintype.card ι) L ν)) (by convert hQd) (by convert hPr) (0 + Eloc) hE'
  have hU' : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ε / layerScale L k Ω p.site ^ 2 := by
    intro p
    have hp : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U p)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    rw [hp, mul_div_assoc]
    exact (hρ _).trans (mul_le_mul_of_nonneg_left (hU p) hCρ)
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq (fun l ↦ ρ (φ (U l)))
    (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x))
    (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) a (0 + Eloc)
  have hK3 : ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        2 * K₀ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω
          (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x))
          (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) a +
          (0 + Eloc).submatrix Subtype.val Subtype.val) *ᵥ v)) := by
    intro v
    have k0 := HK N K k Ω o hgeom hkK hM' h4L ho ho' ϱ hϱ₃ hsep F hF U ε hε hε5 hU v
    have k1 := abs_re_star_dotProduct_submatrix_mulVec_le_blockSchurNorm hgeom hν.le (0 + Eloc) v
    have hS : 0 ≤ ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
      sum_nonneg fun _ _ ↦ by positivity
    have hB := (neg_le_abs _).trans (k1.trans (mul_le_mul_of_nonneg_right hE' hS))
    have hK : 2 * K₀ * e₀ ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left he₀ (by positivity : (0 : ℝ) ≤ 2 * K₀)
      rwa [mul_inv_cancel₀ (show (2 * K₀ : ℝ) ≠ 0 by positivity)] at h
    have k2 := mul_le_mul_of_nonneg_left hB hK₀.le
    have k3 := mul_le_mul_of_nonneg_right hK hS
    rw [add_mulVec, dotProduct_add, map_add]
    linarith only [k0, k2, k3]
  have hB' := inv_mul_sum_le_re_oneFormLaplacian_add_of_le hK3 (by positivity) hId
  have hϱ1 : 1 < ϱ := h6.trans_le hϱK
  have hadj := layer_add_single_le hgeom hsep hϱ1.le
  have hTu := (isUnit_and_blockNorm_scale_inv_mul_inv_oneFormLaplacian_add_le hB'
    (inv_pos.2 (by positivity : (0 : ℝ) < 2 * K₀)) hgeom hadj (mul_nonneg hCρ hε) hU' hν hMb ht
    ht1 htν hbud).1
  rw [hId] at hTu
  refine ⟨by simpa only [zero_add] using hTu,
    fun c hc J hJ H hJH β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν' x w ↦ ?_⟩
  have hvol : ν₀ * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    exact (Nat.mul_le_mul hN (Nat.pow_le_pow_right (by omega) hkK)).trans_eq (mul_comm _ _)
  have hG : ∀ c', layerCorner L k Ω c' = c' →
      ∀ (g : (ι → ZMod (towerSize L N K)) × κ → ℂ) (m : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ m) → ∀ x,
      ‖euclideanField ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a)⁻¹ *ᵥ g) x‖ ≤
          Bs * Real.exp (2 * Fintype.card ι * δ') * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c')) * m ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          ((multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a)⁻¹ *ᵥ g)) (x, μ)‖ ≤
        Bs * Real.exp (2 * Fintype.card ι * δ') * layerScale L k Ω x *
          Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω x) c')) * m := by
    intro c' hc' g m hg hm x
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0)
    have hS := HS (towerSize L N K) k Ω hgeom hvol (hsep' hϱ₀) o ho ho' (fun l ↦ ρ (φ (U l)))
      (fun c x ↦ Φ N K F U (layer k Ω c) x) (C₀ * ε) hfr.1 (mul_nonneg hC₀ hε) hε4 hfr.2
      (Cρ * ε) (mul_nonneg hCρ hε) hε3 hU' c' hc' g m hg hm x
    have hx := exp_neg_mul_infLayerDist_cellSites_le hgeom hc' hδ'.le x
    have hℓ := (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x).le
    refine ⟨hS.1.trans ?_, fun μ ↦ (hS.2 μ).trans ?_⟩
    · calc _ ≤ Bs * layerScale L k Ω x ^ 2 * (Real.exp (2 * Fintype.card ι * δ') *
            Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω x) c'))) * m := by gcongr
        _ = _ := by ring
    · calc _ ≤ Bs * layerScale L k Ω x * (Real.exp (2 * Fintype.card ι * δ') *
            Real.exp (-(δ' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              (layerCorner L k Ω x) c'))) * m := by gcongr
        _ = _ := by ring
  have hκν : 0 ≤ layerSumConst (Fintype.card ι) L ν := layerSumConst_nonneg _ _ _
  have hJk := fun c c' ↦ blockNorm_le_mul_exp_of_blockSchurNorm_le _ _ _ HL.2.2.2 c c'
  have hBl := fun y c (_ : layerCorner L k Ω y = y) (_ : layerCorner L k Ω c = c) ↦
    blockNorm_le_mul_exp_of_blockSchurNorm_le _ _ _ HL.1 y c
  have h := H6 β hβ0 hβ1 (towerSize L N K) k Ω ϱ hgeom hadj hϱ1 hϱR hϱ₄ hsep
    (fun l ↦ ρ (φ (U l))) (Cρ * ε) (mul_nonneg hCρ hε) hLε hU'
    (fun c x ↦ Φ N K F U (layer k Ω c) x) hfr.1.norm_le a le_rfl le_rfl
    (hfr.2.isUnit_multiscaleOperator hgeom ha.le hγ) hfr.2
    (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) 0 Eloc
    (by rw [zero_add Eloc]; exact hEh) ((Matrix.isUnit_iff_isUnit_det _).1 hTu) (2 * K₀)⁻¹
    (by positivity) hB' ν _ hν hMb t ht ht1 htν hbud
    (Bs * Real.exp (2 * Fintype.card ι * δ')) δ' (by positivity) hG
    (8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4))) 0 μ
    (by positivity) le_rfl hμ hμt
    (fun w x' ν'' ↦ norm_euclideanField_scale_lineMass_scale_mulVec_le o hgeom hϱL hsep
      (fun l ↦ ρ (φ (U l))) ha.le hμ.le w x' ν'')
    (fun w x' ν'' ↦ by
      have hz := euclideanField_sub
        (0 : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) 0 (x', ν'')
      rw [sub_self, sub_self] at hz
      simp only [Matrix.mul_zero, Matrix.zero_mulVec, hz, norm_zero, zero_mul, le_refl])
    Rl e he hsupp hrow (c_K * layerSumConst (Fintype.card ι) L ν) ν
    (c_g * L * layerSumConst (Fintype.card ι) L ν) ν (mul_nonneg h3 hκν)
    (mul_nonneg (mul_nonneg h1 (Nat.cast_nonneg L)) hκν) hJk hBl (by linarith only [hμν])
    (by linarith only [hμν]) hμδ hθμ hcondμ hδsμ hsmall c hc J hJ H hJH y ζ Z Zβ hZβ hζZ hζy
    hζβ ν' x w
  simp only [zero_add, add_zero] at h
  exact h

end LatticeGauge

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_covariantDiff_inv_add_le_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_covariantDiff_inv_add_le_local

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_inv_codiff_add_le_local'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_inv_codiff_add_le_local
