/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SectorColumnFrame
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticPerSiteAccretive

/-!
# The power form of the charge sector determinants, without premise

At the constant curvature background `U_s` of the tower (side `N`, depth `K`, level `k`), the
diagonal block of charge `q₀` of the saddle matrix in the coordinates of the entries has the
determinant of a magnetic periodization of the centred column `C(N, s)` of the sector
(`det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize_valMinAbs`). This file
proves the power form of that determinant with no hypothesis on the column:

* `exists_det_toSquareBlock_curvatureBackground_eq_exp_pow_centred`: there are `ε' > 0`, `s₁ > 0`
  and `Y`, independent of the side `N` and of the flux `s`, such that for `|s| ≤ s₁` the segment
  from `1` to the column `h(s)` of the centred frame on a fixed side consists of units of the
  weighted twisted algebra with the bound `Y`, and at every side `N` on which `s θ` is link
  quantized, `C(N, s) = h(s)` and the sector determinant is `exp (Λ + W) ^ (N' ^ |ι|)`,
  `|W| ≤ |F| e^{-ε' N'} Y`. The rate, the radius and the bound come from the jet of `h` and the
  flat saddle symbol of its order zero
  (`exists_hasTwistedJet_centred_column_saddle_of_smul_reTrace`), for every `τ = α re tr`,
  `α > 0`, the print's `½ re tr` included.
* `exists_diagonal_nonflat_det_toSquareBlock_eq_exp_pow_centred`: joint example at nonflat data
  and `τ = ½ re tr` (`s = 2π / (L^K N)`, every large `N`).
* `abs_inv_mul_log_norm_det_toSquareBlock_curvatureBackground_sub_re_le`: the per-site form: the
  per-site log-determinant of the sector is within `|F| e^{-ε' N'} Y` of `Re Λ(s)`, which does not
  depend on `N`.
* `exists_curvatureCoeff_centred_column_eq_regulatorTransgression`: the constant-curvature
  coefficient of one charge sector of the frame column is the real part of a regulator
  transgression of its jet (rational `θ`): a number at fixed `k`.
* `abs_inv_mul_towerLogNormaliser_curvatureBackground_sub_le`: **the per-site limit of the
  normaliser of the tower at `U_s`**, for every `τ = α re tr`, `α > 0`: within
  `½ ∑_a |F_a| e^{-ε'_a N'} Y_a` of
  `|ι| |κ| ((L^{k|ι|} - 1) / 2 · log 2π - (L^{k|ι|} + 1) / 2 · log α) - ½ ∑_a Re Λ_a(s)`, the sum
  over the charges `a` of the Jacobi integrals of the sector columns.
* `exists_inv_mul_towerLogNormaliser_curvatureBackground_eq_sub_sum`: the exact identity behind
  it, with no frame and no limit: the per-site normaliser is the constant minus half the sum over
  the charges of `N'^{-|ι|} log |det Ξ_{a a}|`.
* `exists_tendsto_torusLogDetPerSite_centred_column`: at one sector, the per-site log-determinant
  of the sector block is the torus per-site log-determinant of the frame column, whose limit is
  the weight-free `perSiteLogDet`, with second difference tending to the sector's
  `curvatureCoeff`, together with the jet of the column at the chosen scale (invertible and
  accretive symbol of order zero).
* `exists_diagonal_nonflat_curvatureCoeff_centred_column_eq_regulatorTransgression`: joint
  example of the coefficient of one sector at `τ = ½ re tr` and the plane curvature (`c = 1` in
  the rationality premise), with nonflat quantized backgrounds.

The carrier's constant-curvature reading of `B_k` as the normalised curvature coefficient of the
sector jets (S19 of the ONE-LOOP design) is
`exists_tendsto_towerLogNormaliser_curvatureBackground_normalisedCurvatureCoeff`
(`TowerCurvatureCoeff`). The examples at `τ = ½ re tr` take the basis `√2 · hermitianBasis` of all
Hermitian matrices: the tower of `U(2)`; the print's group is `SU(2)` (`TowerCentralSplit`).
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

open scoped _root_.Matrix Matrix.Norms.L2Operator NNReal in
/-- **The power form of a charge sector determinant, without premise** (S16): for `t₀ = diag d`,
`τ = α re tr` with `α > 0` (the print's `½ re tr` is `α = ½`), a basis orthonormal for `τ`, an
ordering `o` of the directions and a fixed side `N₁` with `3 ≤ L^{K-k} N₁` and
`2 (ρ_k + 1) < L^K N₁`, let `h(s)` be the centred column of the sector of charge
`q₀ = d p₀.1 - d p₀.2` of the centred frame `W_s` on the side `N₁` (defined at every flux). There
are a rate `ε' > 0`, a radius `s₁ > 0` and a bound `Y`, which do not depend on the side `N` or on
`s`, such that for `|s| ≤ s₁`, with `X = h(s)` in the weighted twisted algebra
`TwistedL1 (expL1 ε')` of the phase `L^{2k} (-(q₀ s θ).flip)`:
* the segment `X_t = (1 - t) 1 + t X`, `t ∈ [0, 1]`, consists of units with
  `‖X_t⁻¹ (X - 1)‖ ≤ Y`;
* for every side `N` with `3 ≤ L^{K-k} N` on whose finest torus `s θ` is link quantized along
  `t₀`, the centred column `C(N, s)` of the charge sector block of `Ξ = E Σ Eᴴ` at `U_s` is `h(s)`,
  and the diagonal block of `Ξ` of charge `q₀` has the determinant `exp (Λ + W) ^ (N' ^ |ι|)`,
  `N' = L^{K-k} N`, with `Λ = ∫₀¹ tr (X_t⁻¹ (X - 1))(0) dt` and `|W| ≤ |F| e^{-ε' N'} Y`.

Proof: the jet of the frame column and the flat saddle symbol of its order zero
(`exists_hasTwistedJet_centred_column_saddle_of_smul_reTrace`) give the segment through
`MagneticKernel.HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks` at the phase
`σ θ_{Θ''}`, `σ = s / s₀`, which is the sector phase (`intPhase_apply_single`,
`MagneticKernel.smul_neg_flip_smul_smul_intPhase`); the column comparison
`eventually_mapDomain_valMinAbs_blockChart_curvatureBackground_eq_centred` gives `C(N, s) = h(s)`
near `0`; Jacobi's formula on the torus (`MagneticKernel.TwistedL1.det_torusHom_eq`) and the
centred sector determinant
(`det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize_valMinAbs`) give the
power form. The invertibility of the segment is a conclusion here, not a hypothesis. The
quantization, `|s| ≤ s₁` and `3 ≤ L^{K-k} N` are regime conditions; they hold together with all
the hypotheses at nonflat data in `exists_diagonal_nonflat_det_toSquareBlock_eq_exp_pow_centred`.
It holds for every decidable equality on the entry indices. -/
theorem exists_det_toSquareBlock_curvatureBackground_eq_exp_pow_centred
    {ι κ n : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    [Fintype n] [DecidableEq n] {L : ℕ} [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∃ α > 0, ∀ x, τ x = α * (Matrix.trace x).re)
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (N₁ K : ℕ) [NeZero N₁]
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = Matrix.diagonal fun k ↦ (d k : ℂ))
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c₀ : ι → ℝ) (p₀ : n × n) {k : ℕ} (hk : k ≤ K)
    (hN₁ : 3 ≤ towerSize L N₁ (K - k))
    (hρ : 2 * (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) *
      (L : ℝ) ^ k + 1) < (towerSize L N₁ K : ℝ)) :
    ∀ R₂ : ℝ → Matrix (levelCoordIndex ι κ L N₁ (K - 0) ⊕ levelCoordIndex ι κ L N₁ (K - k))
        (levelCoordIndex ι κ L N₁ (K - 0) ⊕ levelCoordIndex ι κ L N₁ (K - k)) ℝ,
      (∀ s, R₂ s = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
          (centredCurvatureBackground L N₁ K t₀ θ c₀ s) k 0 +
          (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
            (levelAxialSlice ι κ L N₁ K o k 0) (fun j ↦ levelAxialSlice ι κ L N₁ K o k (j + 1))
            k)ᵀ *
          Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
            (levelAxialSlice ι κ L N₁ K o k 0) (fun j ↦ levelAxialSlice ι κ L N₁ K o k (j + 1)) k)
        (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k)ᵀ
        (-Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k) 0) →
    ∀ F₀, F₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N₁ (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ F₁, F₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N₁ (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ e₂ : ZMod (L ^ k * towerSize L N₁ (K - k)) ≃+* ZMod (towerSize L N₁ (K - 0)),
    ∀ ρ₂, ρ₂ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
        (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N₁ K (K - k) 0)) g.1) →
    ∀ x₂, x₂ = (fun α : (ι → ZMod (towerSize L N₁ (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e₂ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N₁ (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ X₂ : ℝ → Matrix ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}))
        ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ℂ,
      (∀ s, X₂ s = Matrix.of fun α β ↦
        (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ α.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (α.1 a).valMinAbs))⁻¹ *
        (Matrix.fromBlocks F₀ 0 0 F₁ * (R₂ s).map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks F₀ 0 0 F₁)ᴴ) (x₂ α) (x₂ β) *
        MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ β.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (β.1 a).valMinAbs)) →
    ∀ h : ℝ → (ι → ℤ) →₀ Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ,
      (∀ s, h s = Finsupp.mapDomain
        (fun (u : ι → ZMod (towerSize L N₁ (K - k))) (a : ι) ↦ (u a).valMinAbs)
        (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₂ s (u, i) (0, j))) →
    ∃ ε' : ℝ≥0, 0 < ε' ∧ ∃ s₁ > 0, ∃ Y : ℝ, ∀ s, |s| ≤ s₁ →
    ∀ X : MagneticKernel.TwistedL1 (MagneticKernel.SubmulWeight.expL1 ε')
        ((((L ^ k : ℕ) : ℝ) ^ 2) • -((d p₀.1 - d p₀.2) • (s • θ)).flip)
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}),
      X = MagneticKernel.TwistedL1.ofFinsupp (h s) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (((1 - t : ℝ) : ℂ) • 1 + ((t : ℝ) : ℂ) • X) ∧
      ‖Ring.inverse (((1 - t : ℝ) : ℂ) • 1 + ((t : ℝ) : ℂ) • X) * (X - 1)‖ ≤ Y) ∧
    ∀ (N : ℕ) [NeZero N], IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      3 ≤ towerSize L N (K - k) →
    ∀ [DecidableEq (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
      LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))],
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (curvatureBackground L N K t₀ θ c₀ s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ q, q = Sum.elim (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) →
    ∀ e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
    ∀ ρ, ρ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
        (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N K (K - k) 0)) g.1) →
    ∀ x, x = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ M, M = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
        (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ α.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
        (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ)
          (x α) (x β) *
        MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ β.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) →
    Finsupp.mapDomain (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
        (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ M (u, i) (0, j)) = h s ∧
    ∃ W : ℂ, ‖W‖ ≤ Fintype.card ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) *
        (Real.exp (-(ε' * towerSize L N (K - k))) * Y) ∧
      ((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q (d p₀.1 - d p₀.2)).det =
        Complex.exp ((∫ t in (0 : ℝ)..1, ((Ring.inverse (((1 - t : ℝ) : ℂ) • 1 +
          ((t : ℝ) : ℂ) • X) * (X - 1)).kernel 0).trace) + W) ^
          (towerSize L N (K - k) ^ Fintype.card ι) := by
  intro R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh
  have hτc : ∀ x y : Matrix n n ℂ, τ (x * y) = τ (y * x) := fun x y ↦ by
    obtain ⟨α, -, hα⟩ := hτ
    rw [hα, hα, Matrix.trace_mul_comm]
  have hJ := exists_hasTwistedJet_centred_column_saddle_of_smul_reTrace b hτ hb ho ho' N₁ K t₀ d
    θ c₀ p₀ hk hN₁ (one_pos : (0 : ℝ) < 1) R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh
  have hev := eventually_mapDomain_valMinAbs_blockChart_curvatureBackground_eq_centred (L := L)
    (κ := κ) b hτc o N₁ K ht θ c₀ p₀ hk hN₁ hρ
  refine hJ.elim fun s₀ hJs ↦ ?_
  refine (hJs.2.1 1).elim fun B hB ↦ ?_
  have hseg := MagneticKernel.HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks
    (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * ((d p₀.1 - d p₀.2) * s₀)) *
      θ (Pi.single b 1) (Pi.single a 1)) one_pos (Equiv.sumProdDistrib _ _ _) hB hJs.2.2
  refine hseg.elim fun ε' hε' ↦ ?_
  refine hε'.2.2.elim fun s₀' hs₀' ↦ ?_
  refine hs₀'.2.elim fun Y H ↦ ?_
  refine (Metric.eventually_nhds_iff.1 hev).elim fun s₂ hs₂ ↦ ?_
  refine ⟨ε', hε'.1, min (s₂ / 2) (s₀ * s₀'), lt_min (half_pos hs₂.1) (mul_pos hJs.1 hs₀'.1),
    Y, fun s hs X hX ↦ ?_⟩
  have hσ : |s / s₀| ≤ s₀' := by
    rw [abs_div, abs_of_pos hJs.1, div_le_iff₀ hJs.1]
    exact le_of_le_of_eq (hs.trans (min_le_right _ _)) (mul_comm _ _)
  have hsσ : s₀ * (s / s₀) = s := mul_div_cancel₀ s hJs.1.ne'
  have hψ : (((L ^ k : ℕ) : ℝ) ^ 2) • -((d p₀.1 - d p₀.2) • (s • θ)).flip =
      (s / s₀) • MagneticKernel.intPhase (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) *
        ((d p₀.1 - d p₀.2) * s₀)) * θ (Pi.single b 1) (Pi.single a 1)) := by
    have e : (d p₀.1 - d p₀.2) • (s • θ) = ((d p₀.1 - d p₀.2) * s₀) • ((s / s₀) •
        MagneticKernel.intPhase (fun a b ↦ θ (Pi.single a 1) (Pi.single b 1))) := by
      rw [intPhase_apply_single θ, smul_smul, smul_smul, mul_assoc, hsσ]
    rw [e]
    exact MagneticKernel.smul_neg_flip_smul_smul_intPhase _ _ _ _
  have hX' : X = MagneticKernel.TwistedL1.ofKernel ⇑(h (s₀ * (s / s₀))) := by
    rw [hX, hsσ]
    exact MagneticKernel.TwistedL1.ext (by
      rw [MagneticKernel.TwistedL1.kernel_ofKernel (MagneticKernel.wSummable_finsupp _),
        MagneticKernel.TwistedL1.kernel_ofFinsupp])
  have H1 := H (s / s₀) hσ
  rw [← hψ, ← hX'] at H1
  refine ⟨H1, fun N _ hq hN _ Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq' e ρ hρ x hx M hM ↦ ?_⟩
  have hcol : Finsupp.mapDomain
      (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
      (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ M (u, i) (0, j)) = h s := by
    have hd : dist s 0 < s₂ := by
      rw [Real.dist_eq, sub_zero]
      exact (hs.trans (min_le_left _ _)).trans_lt (half_lt_self hs₂.1)
    rw [hh s]
    exact hs₂.2 hd N hq hN Q hQ S hS R hR E₀ hE₀ E₁ hE₁ e ρ hρ x hx M hM _ rfl _ rfl (R₂ s)
      (hR₂ s) F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ (X₂ s) (hX₂ s)
  have hA := det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize_valMinAbs
    hτc hb o ht hq c₀ hk p₀ Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq' e ρ hρ x hx M hM
  have hsize : towerSize L N K = L ^ k * towerSize L N (K - k) := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  have hQ0 := isTorusQuantized_smul_of_isLinkQuantizedAlong ht hq p₀.1 p₀.2
  have hQ1 : MagneticKernel.IsTorusQuantized (L ^ k * towerSize L N (K - k))
      (-((d p₀.1 - d p₀.2) • (s • θ)).flip) := hsize ▸ hQ0.neg_flip
  obtain ⟨W, hW, hdet⟩ := MagneticKernel.TwistedL1.det_torusHom_eq hQ1.sq_smul
    (fun t ht ↦ (H1 t ht).1) (fun t ht ↦ (H1 t ht).2)
  refine ⟨hcol, W, hW, ?_⟩
  have hker : X.kernel = ⇑(Finsupp.mapDomain
      (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
      (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ M (u, i) (0, j))) := by
    rw [hX, MagneticKernel.TwistedL1.kernel_ofFinsupp, hcol]
  let _ : DecidableEq ((ι → ZMod (towerSize L N (K - k))) ×
      ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) :=
    instDecidableEqProd
  rw [map_one, Matrix.det_one, one_mul, MagneticKernel.TwistedL1.torusHom_apply, hker] at hdet
  rw [hA, hdet, ← Complex.exp_nat_mul, Nat.cast_pow (towerSize L N (K - k)) (Fintype.card ι)]

open scoped _root_.Matrix Matrix.Norms.L2Operator NNReal in
/-- **Joint example of the power form at nonflat data, at `τ = ½ re tr` on `U(2)`** (S17): on
`Matrix (Fin 2) (Fin 2) ℂ` (the tower of `U(2)`; the print's group is `SU(2)`, see
`TowerCentralSplit`) with `τ = ½ re tr` (YM4's Wilson convention `1 - ½ Re tr U_p`) and the
basis `√2 · Matrix.hermitianBasis`, orthonormal for it
(`half_reTrace_sqrt_two_smul_hermitianBasis`),
there are `t₀ = diag d` with the charge `d 0 - d 1 = 2` such that, for every depth `K`, `k ≤ K`,
the plane curvature `θ = intPhase E_{μν}`, every twist `c₀`, every pair `p₀`, the ordering of the
directions by `≤` and every fixed side `N₁ ≥ 2 ⌈ρ_k⌉ + 3`, with `h` the column of the centred
frame on the side `N₁`: there are `ε' > 0`, `s₁ > 0`, `Y` and `N₀` such that for every `N ≥ N₀` the
background of curvature `s = 2π / (L^K N)` is nonflat, `|s| ≤ s₁`, `s θ` is link quantized on the
side `N`, `3 ≤ L^{K-k} N`, the segment from `1` to `h(s)` consists of units with the bound `Y`,
and every sector data of the side `N` has `C(N, s) = h(s)` and the power form of
`exists_det_toSquareBlock_curvatureBackground_eq_exp_pow_centred`. Every hypothesis of that
statement and its regime conditions are discharged here at the same data; `N₀` is not explicit.
-/
theorem exists_diagonal_nonflat_det_toSquareBlock_eq_exp_pow_centred
    {ι : Type*} [Fintype ι] [LinearOrder ι] (L : ℕ) [NeZero L] {μ ν : ι} (hμν : μ < ν) :
    ∃ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧ d 0 - d 1 = 2 ∧
    ∀ τ, τ = (1 / 2 : ℝ) • reTrace (Fin 2) →
    ∀ b : Module.Basis (Fin 2 × Fin 2) ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      b = Matrix.hermitianBasis.isUnitSMul (fun _ ↦ (Real.sqrt_pos.2 two_pos).ne'.isUnit) →
    ∀ (K : ℕ) {k : ℕ}, k ≤ K → ∀ θ, θ = MagneticKernel.intPhase (planeCurvature μ ν) →
    ∀ (c₀ : ι → ℝ) (p₀ : Fin 2 × Fin 2) (o : List ι), o = (Finset.univ : Finset ι).sort (· ≤ ·) →
    ∀ (N₁ : ℕ) [NeZero N₁], 2 * ⌈((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L *
        k) * (L : ℝ) ^ k⌉₊ + 3 ≤ N₁ →
    ∀ R₂ : ℝ → Matrix (levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - 0) ⊕ levelCoordIndex ι (Fin 2 ×
        Fin 2) L N₁ (K - k))
        (levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - 0) ⊕ levelCoordIndex ι (Fin 2 × Fin 2) L N₁
            (K - k)) ℝ,
      (∀ s, R₂ s = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
          (centredCurvatureBackground L N₁ K t₀ θ c₀ s) k 0 +
          (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
            (levelAxialSlice ι (Fin 2 × Fin 2) L N₁ K o k 0) (fun j ↦ levelAxialSlice ι (Fin 2 ×
                Fin 2) L N₁ K o k (j + 1))
            k)ᵀ *
          Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
            (levelAxialSlice ι (Fin 2 × Fin 2) L N₁ K o k 0) (fun j ↦ levelAxialSlice ι (Fin 2 ×
                Fin 2) L N₁ K o k (j + 1)) k)
        (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k)ᵀ
        (-Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k) 0) →
    ∀ F₀, F₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (Fin 2 ×
        Fin 2))
      (y : levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else 0) →
    ∀ F₁, F₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (Fin 2 ×
        Fin 2))
      (y : levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else 0) →
    ∀ e₂ : ZMod (L ^ k * towerSize L N₁ (K - k)) ≃+* ZMod (towerSize L N₁ (K - 0)),
    ∀ ρ₂, ρ₂ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
        (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N₁ K (K - k) 0)) g.1) →
    ∀ x₂, x₂ = (fun α : (ι → ZMod (towerSize L N₁ (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e₂ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N₁ (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (Fin 2 × Fin 2) ⊕
              LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (Fin 2 × Fin 2)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ X₂ : ℝ → Matrix ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}))
        ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d
              p₀.2})) ℂ,
      (∀ s, X₂ s = Matrix.of fun α β ↦
        (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ α.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (α.1 a).valMinAbs))⁻¹ *
        (Matrix.fromBlocks F₀ 0 0 F₁ * (R₂ s).map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks F₀ 0 0 F₁)ᴴ) (x₂ α) (x₂ β) *
        MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ β.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (β.1 a).valMinAbs)) →
    ∀ h : ℝ → (ι → ℤ) →₀ Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2})
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ,
      (∀ s, h s = Finsupp.mapDomain
        (fun (u : ι → ZMod (towerSize L N₁ (K - k))) (a : ι) ↦ (u a).valMinAbs)
        (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₂ s (u, i) (0, j))) →
    ∃ ε' : ℝ≥0, 0 < ε' ∧ ∃ s₁ > 0, ∃ Y : ℝ, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
    ∀ s : ℝ, s = 2 * Real.pi / (towerSize L N K : ℝ) →
    plaquetteHolonomy (Pi.single · 1) (curvatureBackground L N K t₀ θ c₀ s) ⟨0, μ, ν, hμν⟩ ≠ 1 ∧
    |s| ≤ s₁ ∧ IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ ∧ 3 ≤ towerSize L N (K - k) ∧
    ∀ X : MagneticKernel.TwistedL1 (MagneticKernel.SubmulWeight.expL1 ε')
        ((((L ^ k : ℕ) : ℝ) ^ 2) • -((d p₀.1 - d p₀.2) • (s • θ)).flip)
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}),
      X = MagneticKernel.TwistedL1.ofFinsupp (h s) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (((1 - t : ℝ) : ℂ) • 1 + ((t : ℝ) : ℂ) • X) ∧
      ‖Ring.inverse (((1 - t : ℝ) : ℂ) • 1 + ((t : ℝ) : ℂ) • X) * (X - 1)‖ ≤ Y) ∧
    ∀ [DecidableEq (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ⊕
      LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2))],
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s))
      (levelAxialSlice ι (Fin 2 × Fin 2) L N K o k 0) (fun j ↦ levelAxialSlice ι (Fin 2 × Fin 2) L
          N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (curvatureBackground L N K t₀ θ c₀ s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin
        2))
      (y : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin
        2))
      (y : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else 0) →
    ∀ q, q = Sum.elim (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ↦
      d x.2.1 - d x.2.2) (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin
          2) ↦
      d x.2.1 - d x.2.2) →
    ∀ e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
    ∀ ρ, ρ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
        (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N K (K - k) 0)) g.1) →
    ∀ x, x = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ M, M = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d
              p₀.2})) ↦
        (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ α.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
        (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ)
          (x α) (x β) *
        MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ β.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) →
    Finsupp.mapDomain (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
        (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ M (u, i) (0, j)) = h s ∧
    ∃ W : ℂ, ‖W‖ ≤ Fintype.card ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) *
        (Real.exp (-(ε' * towerSize L N (K - k))) * Y) ∧
      ((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q (d p₀.1 - d p₀.2)).det =
        Complex.exp ((∫ t in (0 : ℝ)..1, ((Ring.inverse (((1 - t : ℝ) : ℂ) • 1 +
          ((t : ℝ) : ℂ) • X) * (X - 1)).kernel 0).trace) + W) ^
          (towerSize L N (K - k) ^ Fintype.card ι) := by
  obtain ⟨t₀, d, ht, hd, -, -, hW⟩ :=
    exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground (ι := ι) L hμν
  refine ⟨t₀, d, ht, hd, fun τ hτ b hb K k hk θ hθ c₀ p₀ o ho N₁ _ hN₁ R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂
    ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh ↦ ?_⟩
  have hle : ∀ (M j : ℕ), M ≤ towerSize L M j := fun M j ↦ by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left M (pow_pos (NeZero.pos L) j)
  have h3 : 3 ≤ towerSize L N₁ (K - k) := (by omega : 3 ≤ N₁).trans (hle N₁ (K - k))
  have hc := Nat.le_ceil (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) *
    (L : ℝ) ^ k)
  have hN₁r : ((2 * ⌈((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) *
      (L : ℝ) ^ k⌉₊ + 3 : ℕ) : ℝ) ≤ (towerSize L N₁ K : ℝ) := by
    exact_mod_cast hN₁.trans (hle N₁ K)
  have hρ : 2 * (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) *
      (L : ℝ) ^ k + 1) < (towerSize L N₁ K : ℝ) := by
    push_cast at hN₁r
    linarith
  have hnd : o.Nodup := by
    rw [ho]
    exact Finset.sort_nodup _ _
  have hall : ∀ a, a ∈ o := fun a ↦ by
    rw [ho]
    exact (Finset.mem_sort _).2 (Finset.mem_univ a)
  have : Nonempty ι := ⟨μ⟩
  have hp := half_reTrace_sqrt_two_smul_hermitianBasis (Fin 2)
  subst hτ hb
  refine (exists_det_toSquareBlock_curvatureBackground_eq_exp_pow_centred _ hp.1 hp.2 hnd hall
    N₁ K ht θ c₀ p₀ hk h3 hρ R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh).elim
    fun ε' hε' ↦ ?_
  refine hε'.2.elim fun s₁ hs₁ ↦ ?_
  refine hs₁.2.elim fun Y H ↦ ?_
  have hT : Tendsto (fun N : ℕ ↦ 2 * Real.pi / (towerSize L N K : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp
      (tendsto_atTop_mono (fun N ↦ hle N K) tendsto_id)
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.1 (hT.eventually (Metric.closedBall_mem_nhds (0 : ℝ) hs₁.1))
  refine ⟨ε', hε'.1, s₁, hs₁.1, Y, max N₂ (max 3 (2 * stepFrameRadius ι L +
    ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / 1⌉₊ + 2)), fun N _ hN s hs ↦ ?_⟩
  have hw := hW one_pos K N (le_of_max_le_right (le_of_max_le_right hN))
  have h3N : 3 ≤ towerSize L N (K - k) :=
    (le_of_max_le_left (le_of_max_le_right hN)).trans (hle N (K - k))
  have hsN : |s| ≤ s₁ := by
    have h1 := hN₂ N (le_of_max_le_left hN)
    rw [Real.dist_0_eq_abs] at h1
    rw [hs]
    exact h1
  subst hθ hs
  refine ⟨hw.2 c₀, hsN, hw.1, h3N, fun X hX ↦ ?_⟩
  exact ⟨(H _ hsN X hX).1, (H _ hsN X hX).2 N hw.1 h3N⟩

open scoped _root_.Matrix Matrix.Norms.L2Operator NNReal in
/-- **The per-site form of a charge sector determinant** (S18 at one sector): under the hypotheses
of `exists_det_toSquareBlock_curvatureBackground_eq_exp_pow_centred`, there are `ε' > 0`, `s₁ > 0`
and `Y` such that for `|s| ≤ s₁`, every side `N` with `3 ≤ L^{K-k} N` on whose finest torus `s θ`
is link quantized along `t₀` and every sector data, `N'^{-|ι|} log |det Ξ_{q₀ q₀}|`,
`N' = L^{K-k} N`, is within `|F| e^{-ε' N'} Y` of `Re Λ(s)`, where `Λ(s) = ∫₀¹ tr (X_t⁻¹ (X -
1))(0) dt`
for the column `X = h(s)` of the centred frame on the fixed side `N₁`, which does not depend on `N`:
the per-site log-determinant of the sector tends to `Re Λ(s)` as `N' → ∞` along the quantized
sides (`‖exp z‖ = e^{Re z}`, `|Re W| ≤ ‖W‖`). The sum over the charges, the per-site limit of
the normaliser of the tower, is
`abs_inv_mul_towerLogNormaliser_curvatureBackground_sub_le`. -/
theorem abs_inv_mul_log_norm_det_toSquareBlock_curvatureBackground_sub_re_le
    {ι κ n : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    [Fintype n] [DecidableEq n] {L : ℕ} [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∃ α > 0, ∀ x, τ x = α * (Matrix.trace x).re)
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (N₁ K : ℕ) [NeZero N₁]
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = Matrix.diagonal fun k ↦ (d k : ℂ))
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c₀ : ι → ℝ) (p₀ : n × n) {k : ℕ} (hk : k ≤ K)
    (hN₁ : 3 ≤ towerSize L N₁ (K - k))
    (hρ : 2 * (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) *
      (L : ℝ) ^ k + 1) < (towerSize L N₁ K : ℝ)) :
    ∀ R₂ : ℝ → Matrix (levelCoordIndex ι κ L N₁ (K - 0) ⊕ levelCoordIndex ι κ L N₁ (K - k))
        (levelCoordIndex ι κ L N₁ (K - 0) ⊕ levelCoordIndex ι κ L N₁ (K - k)) ℝ,
      (∀ s, R₂ s = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
          (centredCurvatureBackground L N₁ K t₀ θ c₀ s) k 0 +
          (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
            (levelAxialSlice ι κ L N₁ K o k 0) (fun j ↦ levelAxialSlice ι κ L N₁ K o k (j + 1))
            k)ᵀ *
          Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
            (levelAxialSlice ι κ L N₁ K o k 0) (fun j ↦ levelAxialSlice ι κ L N₁ K o k (j + 1)) k)
        (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k)ᵀ
        (-Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k) 0) →
    ∀ F₀, F₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N₁ (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ F₁, F₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N₁ (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ e₂ : ZMod (L ^ k * towerSize L N₁ (K - k)) ≃+* ZMod (towerSize L N₁ (K - 0)),
    ∀ ρ₂, ρ₂ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
        (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N₁ K (K - k) 0)) g.1) →
    ∀ x₂, x₂ = (fun α : (ι → ZMod (towerSize L N₁ (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e₂ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N₁ (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ X₂ : ℝ → Matrix ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}))
        ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ℂ,
      (∀ s, X₂ s = Matrix.of fun α β ↦
        (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ α.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (α.1 a).valMinAbs))⁻¹ *
        (Matrix.fromBlocks F₀ 0 0 F₁ * (R₂ s).map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks F₀ 0 0 F₁)ᴴ) (x₂ α) (x₂ β) *
        MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ β.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (β.1 a).valMinAbs)) →
    ∀ h : ℝ → (ι → ℤ) →₀ Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ,
      (∀ s, h s = Finsupp.mapDomain
        (fun (u : ι → ZMod (towerSize L N₁ (K - k))) (a : ι) ↦ (u a).valMinAbs)
        (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₂ s (u, i) (0, j))) →
    ∃ ε' : ℝ≥0, 0 < ε' ∧ ∃ s₁ > 0, ∃ Y : ℝ, ∀ s, |s| ≤ s₁ →
    ∀ X : MagneticKernel.TwistedL1 (MagneticKernel.SubmulWeight.expL1 ε')
        ((((L ^ k : ℕ) : ℝ) ^ 2) • -((d p₀.1 - d p₀.2) • (s • θ)).flip)
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}),
      X = MagneticKernel.TwistedL1.ofFinsupp (h s) →
    ∀ (N : ℕ) [NeZero N], IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      3 ≤ towerSize L N (K - k) →
    ∀ [DecidableEq (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
      LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))],
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (curvatureBackground L N K t₀ θ c₀ s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ q, q = Sum.elim (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) →
    ∀ e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
    ∀ ρ, ρ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
        (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N K (K - k) 0)) g.1) →
    ∀ x, x = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ M, M = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
        (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ α.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
        (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ)
          (x α) (x β) *
        MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ β.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) →
    |((towerSize L N (K - k) : ℝ) ^ Fintype.card ι)⁻¹ *
        Real.log ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q (d p₀.1 - d p₀.2)).det‖ -
      (∫ t in (0 : ℝ)..1, ((Ring.inverse (((1 - t : ℝ) : ℂ) • 1 +
          ((t : ℝ) : ℂ) • X) * (X - 1)).kernel 0).trace).re| ≤
      Fintype.card ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) *
        (Real.exp (-(ε' * towerSize L N (K - k))) * Y) := by
  intro R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh
  refine (exists_det_toSquareBlock_curvatureBackground_eq_exp_pow_centred b hτ hb ho ho' N₁ K ht θ
    c₀ p₀ hk hN₁ hρ R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh).elim fun ε' hε' ↦ ?_
  refine hε'.2.elim fun s₁ hs₁ ↦ ?_
  refine hs₁.2.elim fun Y H ↦ ?_
  refine ⟨ε', hε'.1, s₁, hs₁.1, Y, fun s hs X hX N _ hq hN _ Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq' e ρ
    hρ' x hx M hM ↦ ?_⟩
  have hP := ((H s hs X hX).2 N hq hN Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq' e ρ hρ' x hx M hM).2
  refine hP.elim fun W hW ↦ ?_
  have hm : ((towerSize L N (K - k) : ℝ) ^ Fintype.card ι) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne _))
  rw [hW.2, norm_pow, Complex.norm_exp, ← Real.exp_nat_mul, Real.log_exp, Nat.cast_pow, ← mul_assoc,
    inv_mul_cancel₀ hm, one_mul, Complex.add_re, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm W).trans hW.1

open scoped _root_.Matrix Matrix.Norms.L2Operator NNReal in
/-- **The constant-curvature coefficient of one charge sector of the frame column** (S19 at one
sector): under the hypotheses of `exists_hasTwistedJet_centred_column_saddle_of_smul_reTrace`, for a
form `θ` with rational values on the unit vectors (`c θ(e_a, e_b) ∈ ℤ` for some `c ≠ 0`; the plane
curvature has integer values), there is `s₀ > 0` such that the coefficient of `σ²` of the per-site
log-determinant `N^{-|ι|} log |det T_N(h(s₀ σ))|` along the quantized tori and fluxes of the phase
`σ θ_{Θ''}`, `Θ''_{ab} = -L^{2k} q₀ s₀ θ(e_b, e_a)` (the sector phase at `s = s₀ σ`, as in
`exists_det_toSquareBlock_curvatureBackground_eq_exp_pow_centred`), is the real part of the
regulator transgression from the unit jet to the jet `J` of `σ ↦ h(s₀ σ)`
(`MagneticKernel.HasTwistedJet.curvatureCoeff_single_zero_one_eq`). The symbol of the order zero
`h(0)` is invertible and accretive, being the flat saddle symbol
(`Matrix.isUnit_of_reindex_eq_fromBlocks_conjTranspose_neg_zero`,
`Matrix.re_star_dotProduct_mulVec_nonneg_of_reindex_eq_fromBlocks`); the rationality makes the
quantized fluxes accumulate at `0` (`MagneticKernel.nhdsWithin_quantizedFluxes_neBot`). The
identification of the coefficient of `s²` of the per-site normaliser of the tower with the
weighted sum over the charges of these coefficients is
`exists_tendsto_towerLogNormaliser_curvatureBackground_normalisedCurvatureCoeff`
(`TowerCurvatureCoeff`; the per-site normaliser as the sum over the charges is
`abs_inv_mul_towerLogNormaliser_curvatureBackground_sub_le`). -/
theorem exists_curvatureCoeff_centred_column_eq_regulatorTransgression
    {ι κ n : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    [Fintype n] [DecidableEq n] {L : ℕ} [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∃ α > 0, ∀ x, τ x = α * (Matrix.trace x).re)
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (N₁ K : ℕ) [NeZero N₁]
    (t₀ : selfAdjoint (Matrix n n ℂ)) (d : n → ℝ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c₀ : ι → ℝ)
    (p₀ : n × n) {k : ℕ} (hk : k ≤ K) (hN₁ : 3 ≤ towerSize L N₁ (K - k))
    (hθ : ∃ c : ℝ, c ≠ 0 ∧ ∀ a b, ∃ z : ℤ, c * θ (Pi.single a 1) (Pi.single b 1) = z) :
    ∀ R₂ : ℝ → Matrix (levelCoordIndex ι κ L N₁ (K - 0) ⊕ levelCoordIndex ι κ L N₁ (K - k))
        (levelCoordIndex ι κ L N₁ (K - 0) ⊕ levelCoordIndex ι κ L N₁ (K - k)) ℝ,
      (∀ s, R₂ s = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
          (centredCurvatureBackground L N₁ K t₀ θ c₀ s) k 0 +
          (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
            (levelAxialSlice ι κ L N₁ K o k 0) (fun j ↦ levelAxialSlice ι κ L N₁ K o k (j + 1))
            k)ᵀ *
          Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
            (levelAxialSlice ι κ L N₁ K o k 0) (fun j ↦ levelAxialSlice ι κ L N₁ K o k (j + 1)) k)
        (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k)ᵀ
        (-Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k) 0) →
    ∀ F₀, F₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N₁ (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ F₁, F₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N₁ (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ e₂ : ZMod (L ^ k * towerSize L N₁ (K - k)) ≃+* ZMod (towerSize L N₁ (K - 0)),
    ∀ ρ₂, ρ₂ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
        (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N₁ K (K - k) 0)) g.1) →
    ∀ x₂, x₂ = (fun α : (ι → ZMod (towerSize L N₁ (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e₂ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N₁ (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ X₂ : ℝ → Matrix ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}))
        ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ℂ,
      (∀ s, X₂ s = Matrix.of fun α β ↦
        (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ α.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (α.1 a).valMinAbs))⁻¹ *
        (Matrix.fromBlocks F₀ 0 0 F₁ * (R₂ s).map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks F₀ 0 0 F₁)ᴴ) (x₂ α) (x₂ β) *
        MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ β.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (β.1 a).valMinAbs)) →
    ∀ h : ℝ → (ι → ℤ) →₀ Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ,
      (∀ s, h s = Finsupp.mapDomain
        (fun (u : ι → ZMod (towerSize L N₁ (K - k))) (a : ι) ↦ (u a).valMinAbs)
        (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₂ s (u, i) (0, j))) →
    ∃ s₀ > 0, MagneticKernel.curvatureCoeff
        (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * ((d p₀.1 - d p₀.2) * s₀)) *
          θ (Pi.single b 1) (Pi.single a 1))
        (fun _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)))
        (fun σ ↦ ⇑(h (s₀ * σ))) =
      (MagneticSymbol.regulatorTransgression
        (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * ((d p₀.1 - d p₀.2) * s₀)) *
          θ (Pi.single b 1) (Pi.single a 1)) 0
        (MagneticKernel.TJet.one : MagneticKernel.TJet ι ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})).symb
        (⟨⇑(h 0), fun v ↦ Matrix.of fun i j ↦ (s₀ : ℂ) * deriv (fun s ↦ h s v i j) 0,
          fun v ↦ Matrix.of fun i j ↦ ((s₀ ^ 2 / 2 : ℝ) : ℂ) *
            iteratedDeriv 2 (fun s ↦ h s v i j) 0⟩ : MagneticKernel.TJet ι
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d
              p₀.2})).symb).re := by
  intro R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh
  refine (exists_hasTwistedJet_centred_column_saddle_of_smul_reTrace b hτ hb ho ho' N₁ K t₀ d θ c₀
    p₀ hk hN₁ (one_pos : (0 : ℝ) < 1) R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh).elim
    fun s₀ hJs ↦ ?_
  refine ⟨s₀, hJs.1, ?_⟩
  refine (hJs.2.1 1).elim fun B hB ↦ ?_
  have hne : (𝓝[MagneticKernel.quantizedFluxes ι (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) *
      ((d p₀.1 - d p₀.2) * s₀)) * θ (Pi.single b 1) (Pi.single a 1))] (0 : ℝ)).NeBot := by
    by_cases hq : d p₀.1 - d p₀.2 = 0
    · refine MagneticKernel.nhdsWithin_quantizedFluxes_neBot one_ne_zero fun a b ↦ ⟨0, ?_⟩
      rw [hq]
      simp
    · refine hθ.elim fun c hc ↦ ?_
      have hD : -((((L ^ k : ℕ) : ℝ) ^ 2) * ((d p₀.1 - d p₀.2) * s₀)) ≠ 0 :=
        neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.2 (pow_ne_zero k (NeZero.ne
            L))))
          (mul_ne_zero hq hJs.1.ne'))
      refine MagneticKernel.nhdsWithin_quantizedFluxes_neBot (div_ne_zero hc.1 hD) fun a b ↦ ?_
      refine (hc.2 b a).elim fun z hz ↦ ⟨z, ?_⟩
      rw [← mul_assoc, div_mul_cancel₀ c hD, hz]
  exact hB.curvatureCoeff_single_zero_one_eq one_pos
    (fun κ ↦ (hJs.2.2 κ).elim fun _ hA ↦ hA.elim fun _ hM ↦ hM.elim fun _ hZ ↦ hZ.elim fun _ hc ↦
      Matrix.isUnit_of_reindex_eq_fromBlocks_conjTranspose_neg_zero (Equiv.sumProdDistrib _ _ _)
        hc.1 hc.2.1 hc.2.2.2.1 hc.2.2.2.2)
    (fun κ v ↦ (hJs.2.2 κ).elim fun _ hA ↦ hA.elim fun _ hM ↦ hM.elim fun _ hZ ↦ hZ.elim fun _ hc ↦
      Matrix.re_star_dotProduct_mulVec_nonneg_of_reindex_eq_fromBlocks (Equiv.sumProdDistrib _ _ _)
        hc.2.1 hc.2.2.1 v)

open scoped _root_.Matrix Matrix.Norms.L2Operator NNReal in
/-- **The per-site limit of the normaliser of the tower at the constant curvature backgrounds is
the sum over the charge sectors** (S18): for `L ≥ 2`, `τ = α re tr` with `α > 0` (the print's
`½ re tr` is `α = ½`), a basis `b` orthonormal for `τ`, an ordering `o` of the directions,
`t₀ = diag d`, a fixed side `N₁` as in
`exists_det_toSquareBlock_curvatureBackground_eq_exp_pow_centred` and a pair `r a` of charge `a`
for every charge `a = d_j - d_k` (any choice), let `h_{p₀}(s)` be the centred column of the
sector of the pair `p₀` of the centred frame on the side `N₁`. There are rates `ε'_{p₀} > 0`, a
radius `s₁ > 0` and bounds `Y_{p₀}`, independent of the side `N` and of `s`, such that for
`|s| ≤ s₁`, `X_{p₀} = h_{p₀}(s)` in `TwistedL1 (expL1 ε'_{p₀})` and every side `N` with
`2 R < L N` on whose finest torus `s θ` is link quantized along `t₀` and with
`N' = L^{K-k} N ≥ 3`, the per-site normaliser `N'^{-|ι|} ∑_{j<k} log Z^{(j)}(U_s)` is within
`½ ∑_a |F_{r a}| e^{-ε'_{r a} N'} Y_{r a}` of
`|ι| |κ| ((L^{k|ι|} - 1) / 2 · log 2π - (L^{k|ι|} + 1) / 2 · log α) - ½ ∑_a Re Λ_{r a}(s)`,
`Λ_{p₀}(s) = ∫₀¹ tr (X_t⁻¹ (X - 1))(0) dt` the Jacobi integral of the sector column, which does
not depend on `N`: the per-site normaliser converges, with an exponential rate in `N'`, along the
quantized sides. Proof: the normaliser is one determinant
(`towerLogNormaliser_eq_sub_log_det_fromBlocks_curvatureBackground`; its regime
`|s| Θ ‖t₀‖ L^{2K} ≤ κ₀` is absorbed into `s₁`), that determinant is `α ^ m` times the product
over the charges of the sector determinants, `m = |ι| |κ| (L^{k|ι|} + 1) N'^{|ι|}`
(`det_fromBlocks_towerHessianMatrix_add_curvatureBackground_of_smul_reTrace`), and the per-site
form of each sector determinant is
`abs_inv_mul_log_norm_det_toSquareBlock_curvatureBackground_sub_re_le`. -/
theorem abs_inv_mul_towerLogNormaliser_curvatureBackground_sub_le
    {ι κ n : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    [Fintype n] [DecidableEq n] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ} {α : ℝ}
    (hα : 0 < α) (hτ : ∀ x, τ x = α * (Matrix.trace x).re)
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (N₁ K : ℕ) [NeZero N₁]
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = Matrix.diagonal fun k ↦ (d k : ℂ))
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c₀ : ι → ℝ) {k : ℕ} (hk : k ≤ K)
    (hN₁ : 3 ≤ towerSize L N₁ (K - k))
    (hρ : 2 * (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) *
      (L : ℝ) ^ k + 1) < (towerSize L N₁ K : ℝ)) (r : ℝ → n × n)
    (hr : ∀ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2, d (r a).1 - d (r a).2 = a) :
    ∀ R₂ : ℝ → Matrix (levelCoordIndex ι κ L N₁ (K - 0) ⊕ levelCoordIndex ι κ L N₁ (K - k))
        (levelCoordIndex ι κ L N₁ (K - 0) ⊕ levelCoordIndex ι κ L N₁ (K - k)) ℝ,
      (∀ s, R₂ s = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
          (centredCurvatureBackground L N₁ K t₀ θ c₀ s) k 0 +
          (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
            (levelAxialSlice ι κ L N₁ K o k 0) (fun j ↦ levelAxialSlice ι κ L N₁ K o k (j + 1))
            k)ᵀ *
          Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
            (levelAxialSlice ι κ L N₁ K o k 0) (fun j ↦ levelAxialSlice ι κ L N₁ K o k (j + 1)) k)
        (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k)ᵀ
        (-Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k) 0) →
    ∀ F₀, F₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N₁ (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ F₁, F₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N₁ (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ e₂ : ZMod (L ^ k * towerSize L N₁ (K - k)) ≃+* ZMod (towerSize L N₁ (K - 0)),
    ∀ ρ₂ : (p₀ : n × n) → (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2} → ι → ℤ,
      (∀ p₀, ρ₂ p₀ = fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
          (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N₁ K (K - k) 0)) g.1) →
    ∀ x₂ : (p₀ : n × n) → (ι → ZMod (towerSize L N₁ (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) →
        LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (n × n) ⊕
          LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (n × n),
      (∀ p₀, x₂ p₀ = fun α : (ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
            (Sum.inl (⟨fun a ↦ e₂ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N₁ (K - k)) ι).symm
              (α.1, f.1) a), f.2⟩, α.2.2.1) :
              LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (n × n) ⊕
                LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (n × n)))
          (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ X₂ : (p₀ : n × n) → ℝ → Matrix ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}))
        ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ℂ,
      (∀ p₀ s, X₂ p₀ s = Matrix.of fun α β ↦
        (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ p₀ α.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (α.1 a).valMinAbs))⁻¹ *
        (Matrix.fromBlocks F₀ 0 0 F₁ * (R₂ s).map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks F₀ 0 0 F₁)ᴴ) (x₂ p₀ α) (x₂ p₀ β) *
        MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ p₀ β.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (β.1 a).valMinAbs)) →
    ∀ h : (p₀ : n × n) → ℝ → (ι → ℤ) →₀ Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ,
      (∀ p₀ s, h p₀ s = Finsupp.mapDomain
        (fun (u : ι → ZMod (towerSize L N₁ (K - k))) (a : ι) ↦ (u a).valMinAbs)
        (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₂ p₀ s (u, i) (0, j))) →
    ∃ ε' : n × n → ℝ≥0, (∀ p₀, 0 < ε' p₀) ∧ ∃ s₁ > 0, ∃ Y : n × n → ℝ, ∀ s, |s| ≤ s₁ →
    ∀ X : (p₀ : n × n) → MagneticKernel.TwistedL1 (MagneticKernel.SubmulWeight.expL1 (ε' p₀))
        ((((L ^ k : ℕ) : ℝ) ^ 2) • -((d p₀.1 - d p₀.2) • (s • θ)).flip)
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}),
      (∀ p₀, X p₀ = MagneticKernel.TwistedL1.ofFinsupp (h p₀ s)) →
    ∀ (N : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
      IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ → 3 ≤ towerSize L N (K - k) →
    |((towerSize L N (K - k) : ℝ) ^ Fintype.card ι)⁻¹ *
        Matrix.towerLogNormaliser (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s))
          (fun j ↦ (levelAxialSlice ι κ L N K o k (j + 1))ᵀ *
            levelAxialSlice ι κ L N K o k (j + 1))
          (towerHessianMatrix b τ Finset.univ (curvatureBackground L N K t₀ θ c₀ s) k 0 +
            (levelAxialSlice ι κ L N K o k 0)ᵀ * levelAxialSlice ι κ L N K o k 0) k -
      (Fintype.card ι * Fintype.card κ * ((((L : ℝ) ^ k) ^ Fintype.card ι - 1) / 2 *
          Real.log (2 * Real.pi) - (((L : ℝ) ^ k) ^ Fintype.card ι + 1) / 2 * Real.log α) -
        (∑ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2,
          (∫ t in (0 : ℝ)..1, ((Ring.inverse (((1 - t : ℝ) : ℂ) • 1 +
            ((t : ℝ) : ℂ) • X (r a)) * (X (r a) - 1)).kernel 0).trace).re) / 2)| ≤
      (∑ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2,
        Fintype.card ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d (r a).1 - d (r a).2}) *
        (Real.exp (-(ε' (r a) * towerSize L N (K - k))) * Y (r a))) / 2 := by
  intro R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh
  have hτ' : ∃ α > 0, ∀ x, τ x = α * (Matrix.trace x).re := ⟨α, hα, hτ⟩
  have hτc : ∀ x y : Matrix n n ℂ, τ (x * y) = τ (y * x) := fun x y ↦ by
    rw [hτ, hτ, Matrix.trace_mul_comm]
  have key := fun p₀ : n × n ↦
    abs_inv_mul_log_norm_det_toSquareBlock_curvatureBackground_sub_re_le b hτ' hb ho ho' N₁ K ht θ
      c₀ p₀ hk hN₁ hρ R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ (ρ₂ p₀) (hρ₂ p₀) (x₂ p₀) (hx₂ p₀) (X₂ p₀) (hX₂ p₀)
      (h p₀) (hh p₀)
  choose ε' hε' s₁ hs₁ Y hY using key
  refine (towerLogNormaliser_eq_sub_log_det_fromBlocks_curvatureBackground (ι := ι)
    (A := Matrix n n ℂ) hL b τ hτc hb ho ho').elim fun κ₀ hκ₀ ↦ ?_
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ, Θ = ∑ μ : ι, ∑ ν : ι,
      |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| := ⟨_, rfl⟩
  have hΘ0 : 0 ≤ Θ := hΘ ▸ Finset.sum_nonneg fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦ abs_nonneg _
  have hΘle : ∀ μ ν : ι,
      |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ := by
    intro μ ν
    rw [hΘ]
    exact (Finset.single_le_sum (f := fun ν ↦
        |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)|)
        (fun ν _ ↦ abs_nonneg _) (Finset.mem_univ ν)).trans
      (Finset.single_le_sum (f := fun μ ↦ ∑ ν : ι,
        |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)|)
        (fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦ abs_nonneg _) (Finset.mem_univ μ))
  obtain ⟨s₂, hs₂, hs₂le⟩ : ∃ s₂ > 0, ∀ p, s₂ ≤ s₁ p := by
    rcases isEmpty_or_nonempty (n × n) with hn | hn
    · exact ⟨1, one_pos, fun p ↦ (IsEmpty.false p).elim⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty s₁,
        (Finset.lt_inf'_iff _).2 fun p _ ↦ hs₁ p, fun p ↦ Finset.inf'_le _ (Finset.mem_univ p)⟩
  have hL0 : (0 : ℝ) < ((L : ℝ) ^ K) ^ 2 := pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) K) 2
  have hX0 : 0 < (Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2 :=
    mul_pos (mul_pos (by linarith) (by linarith [norm_nonneg t₀])) hL0
  refine ⟨ε', hε', min s₂ (κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2)),
    lt_min hs₂ (div_pos hκ₀.1 hX0), Y, fun s hs X hX N _ hNR hq hN ↦ ?_⟩
  have hκ : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ := by
    have hs3 : |s| ≤ κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) :=
      hs.trans (min_le_right _ _)
    have hc : 0 ≤ κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) := (div_pos hκ₀.1 hX0).le
    have h1 : |s| * Θ ≤ κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) * (Θ + 1) :=
      mul_le_mul hs3 (by linarith) hΘ0 hc
    have h2 : |s| * Θ * ‖t₀‖ ≤ κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) * (Θ + 1) *
        (‖t₀‖ + 1) :=
      mul_le_mul h1 (by linarith [norm_nonneg t₀]) (norm_nonneg _) (mul_nonneg hc (by linarith))
    calc |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2
        ≤ κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) * (Θ + 1) * (‖t₀‖ + 1) *
          ((L : ℝ) ^ K) ^ 2 := mul_le_mul_of_nonneg_right h2 hL0.le
      _ = κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) *
          ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) := by ring
      _ = κ₀ := div_mul_cancel₀ κ₀ hX0.ne'
  have hsize : towerSize L N (K - 0) = L ^ k * towerSize L N (K - k) := by
    rw [Nat.sub_zero, towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  let _ : DecidableEq (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
      LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)) := instDecidableEqSum
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s)) k := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k :=
    ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (curvatureBackground L N K t₀ θ c₀ s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 := ⟨_, rfl⟩
  obtain ⟨E₀, hE₀⟩ : ∃ E₀, E₀ = (Matrix.of fun
      (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) := ⟨_, rfl⟩
  obtain ⟨E₁, hE₁⟩ : ∃ E₁, E₁ = (Matrix.of fun
      (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = Sum.elim
      (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ↦ d x.2.1 - d x.2.2)
      (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n) ↦ d x.2.1 - d x.2.2) :=
    ⟨_, rfl⟩
  have hsad := hκ₀.2 N K hNR t₀ θ c₀ s Θ hq.isFluxQuantizedAlong hΘle hκ _ rfl k hk Q hQ S hS
  rw [← hR] at hsad
  have hdet := det_fromBlocks_towerHessianMatrix_add_curvatureBackground_of_smul_reTrace
    (L := L) (N := N) hα hτ hb o ht θ c₀ s hk Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq'
  have himg : Finset.univ.image q = Finset.univ.image fun p : n × n ↦ d p.1 - d p.2 := by
    subst hq'
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x | x, rfl⟩
      · exact ⟨x.2, rfl⟩
      · exact ⟨x.2, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨Sum.inl (⟨0, Classical.arbitrary ι⟩, p), rfl⟩
  rw [himg] at hdet
  have hsec : ∀ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2,
      |((towerSize L N (K - k) : ℝ) ^ Fintype.card ι)⁻¹ *
          Real.log ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
            (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det‖ -
        (∫ t in (0 : ℝ)..1, ((Ring.inverse (((1 - t : ℝ) : ℂ) • 1 +
          ((t : ℝ) : ℂ) • X (r a)) * (X (r a) - 1)).kernel 0).trace).re| ≤
        Fintype.card ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d (r a).1 - d (r a).2}) *
        (Real.exp (-(ε' (r a) * towerSize L N (K - k))) * Y (r a)) := by
    intro a ha
    have H := hY (r a) s (hs.trans ((min_le_left _ _).trans (hs₂le (r a)))) (X (r a)) (hX (r a))
      N hq hN Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq' (ZMod.ringEquivCongr hsize.symm) _ rfl _ rfl _ rfl
    have hblk : ((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q (d (r a).1 - d (r a).2)).det =
        ((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det := by
      rw [hr a ha]
    rw [hblk] at H
    exact H
  have hnorm : ‖(R.det : ℂ)‖ = R.det := by
    rw [Complex.norm_real, Real.norm_of_nonneg hsad.1.le]
  have hRn : R.det = α ^ Fintype.card (levelCoordIndex ι κ L N (K - 0) ⊕
      levelCoordIndex ι κ L N (K - k)) * ∏ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2,
        ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det‖ := by
    rw [← hnorm, hdet, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hα.le,
      norm_prod]
  have hne : ∀ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2,
      ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det‖ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.1 fun h0 ↦ ?_
    have hp := hsad.1
    rw [hRn, h0, mul_zero] at hp
    exact lt_irrefl _ hp
  have hlog : Real.log R.det = (Fintype.card (levelCoordIndex ι κ L N (K - 0) ⊕
      levelCoordIndex ι κ L N (K - k)) : ℝ) * Real.log α +
      ∑ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2,
        Real.log ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det‖ := by
    rw [hRn, Real.log_mul (pow_ne_zero _ hα.ne') (Finset.prod_ne_zero_iff.2 hne), Real.log_pow,
      Real.log_prod hne]
  have hcardN : ∀ m, Fintype.card (levelCoordIndex ι κ L N m) =
      towerSize L N m ^ Fintype.card ι * Fintype.card ι * Fintype.card κ := fun m ↦ by
    rw [Fintype.card_prod, Fintype.card_congr LatticeLink.equivProd, Fintype.card_prod,
      Fintype.card_fun, ZMod.card]
  have hcs : (Fintype.card (levelCoordIndex ι κ L N (K - 0) ⊕
      levelCoordIndex ι κ L N (K - k)) : ℝ) = Fintype.card (levelCoordIndex ι κ L N (K - 0)) +
      Fintype.card (levelCoordIndex ι κ L N (K - k)) := by
    rw [Fintype.card_sum, Nat.cast_add]
  have hc0 : (Fintype.card (levelCoordIndex ι κ L N (K - 0)) : ℝ) =
      ((L : ℝ) ^ k) ^ Fintype.card ι * (towerSize L N (K - k) : ℝ) ^ Fintype.card ι *
        Fintype.card ι * Fintype.card κ := by
    rw [hcardN, hsize]
    push_cast
    ring
  have hc1 : (Fintype.card (levelCoordIndex ι κ L N (K - k)) : ℝ) =
      (towerSize L N (K - k) : ℝ) ^ Fintype.card ι * Fintype.card ι * Fintype.card κ := by
    exact_mod_cast hcardN (K - k)
  have hm : ((towerSize L N (K - k) : ℝ) ^ Fintype.card ι) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne _))
  have hbound : |((towerSize L N (K - k) : ℝ) ^ Fintype.card ι)⁻¹ *
      (∑ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2,
        Real.log ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det‖) -
      ∑ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2,
        (∫ t in (0 : ℝ)..1, ((Ring.inverse (((1 - t : ℝ) : ℂ) • 1 +
          ((t : ℝ) : ℂ) • X (r a)) * (X (r a) - 1)).kernel 0).trace).re| ≤
      ∑ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2,
        Fintype.card ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d (r a).1 - d (r a).2}) *
        (Real.exp (-(ε' (r a) * towerSize L N (K - k))) * Y (r a)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hsec)
  rw [hsad.2, hlog, hcs, hc0, hc1]
  generalize (∑ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2,
      Real.log ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det‖) = Sl at hbound ⊢
  generalize (∑ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2,
      (∫ t in (0 : ℝ)..1, ((Ring.inverse (((1 - t : ℝ) : ℂ) • 1 +
        ((t : ℝ) : ℂ) • X (r a)) * (X (r a) - 1)).kernel 0).trace).re) = Sm at hbound ⊢
  generalize (∑ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2,
      Fintype.card ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d (r a).1 - d (r a).2}) *
      (Real.exp (-(ε' (r a) * towerSize L N (K - k))) * Y (r a))) = Se at hbound ⊢
  generalize ((towerSize L N (K - k) : ℝ) ^ Fintype.card ι) = m at hm hbound ⊢
  have habs : ∀ E Z : ℝ, E = -(Z / 2) → |E| = |Z| / 2 := fun E Z hE ↦ by
    rw [hE, abs_neg, abs_div, abs_two]
  refine (habs _ (m⁻¹ * Sl - Sm) ?_).trans_le (by linarith)
  field_simp
  ring

open scoped _root_.Matrix Matrix.Norms.L2Operator NNReal in
/-- **Joint example of the constant-curvature coefficient of a charge sector, at `τ = ½ re tr` on
`U(2)` and the plane curvature** (S19a joint example): on `Matrix (Fin 2) (Fin 2) ℂ` with
`τ = ½ re tr` (YM4's Wilson convention `1 - ½ Re tr U_p`) and the basis
`√2 · Matrix.hermitianBasis`, orthonormal for it (`half_reTrace_sqrt_two_smul_hermitianBasis`),
there are `t₀ = diag d` with the charge `d 0 - d 1 = 2` such that, for every depth `K`, `k ≤ K`
and the plane curvature `θ = intPhase E_{μν}`: the rationality premise of
`exists_curvatureCoeff_centred_column_eq_regulatorTransgression` holds with `c = 1` (`θ` has
integer values on the unit vectors, `intPhase_single_single`); for every side
`N ≥ 2 R + ⌈2π ‖t₀‖ L^K⌉ + 2` the flux `s = 2π / (L^K N)` is link quantized along `t₀` and the
background `U_s` is nonflat at every twist
(`exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground`); and for every twist `c₀`,
pair `p₀`, the ordering of the directions by `≤` and every fixed side `N₁ ≥ 3`, with `h` the
column of the centred frame on the side `N₁`, the conclusion of
`exists_curvatureCoeff_centred_column_eq_regulatorTransgression` holds: there is `s₀ > 0` such
that the constant-curvature coefficient of the sector of `p₀` of `σ ↦ h(s₀ σ)` is the real part of
the regulator transgression from the unit jet to its jet. All its premises hold together here. -/
theorem exists_diagonal_nonflat_curvatureCoeff_centred_column_eq_regulatorTransgression
    {ι : Type*} [Fintype ι] [LinearOrder ι] (L : ℕ) [NeZero L] {μ ν : ι} (hμν : μ < ν) :
    ∃ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧ d 0 - d 1 = 2 ∧
    ∀ τ, τ = (1 / 2 : ℝ) • reTrace (Fin 2) →
    ∀ b : Module.Basis (Fin 2 × Fin 2) ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      b = Matrix.hermitianBasis.isUnitSMul (fun _ ↦ (Real.sqrt_pos.2 two_pos).ne'.isUnit) →
    ∀ (K : ℕ) {k : ℕ}, k ≤ K → ∀ θ, θ = MagneticKernel.intPhase (planeCurvature μ ν) →
    (∀ a a' : ι, ∃ z : ℤ, (1 : ℝ) * θ (Pi.single a 1) (Pi.single a' 1) = z) ∧
    (∀ (N : ℕ) [NeZero N],
      2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / 1⌉₊ + 2 ≤ N →
      IsLinkQuantizedAlong (towerSize L N K) ((2 * Real.pi / (towerSize L N K : ℝ)) • θ) t₀ ∧
      ∀ c₀ : ι → ℝ, plaquetteHolonomy (Pi.single · 1)
        (curvatureBackground L N K t₀ θ c₀ (2 * Real.pi / (towerSize L N K : ℝ)))
        ⟨0, μ, ν, hμν⟩ ≠ 1) ∧
    ∀ (c₀ : ι → ℝ) (p₀ : Fin 2 × Fin 2) (o : List ι), o = (Finset.univ : Finset ι).sort (· ≤ ·) →
    ∀ (N₁ : ℕ) [NeZero N₁], 3 ≤ N₁ →
    ∀ R₂ : ℝ → Matrix (levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - 0) ⊕ levelCoordIndex ι (Fin 2 ×
        Fin 2) L N₁ (K - k))
        (levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - 0) ⊕ levelCoordIndex ι (Fin 2 × Fin 2) L N₁
            (K - k)) ℝ,
      (∀ s, R₂ s = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
          (centredCurvatureBackground L N₁ K t₀ θ c₀ s) k 0 +
          (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
            (levelAxialSlice ι (Fin 2 × Fin 2) L N₁ K o k 0) (fun j ↦ levelAxialSlice ι (Fin 2 ×
                Fin 2) L N₁ K o k (j + 1))
            k)ᵀ *
          Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
            (levelAxialSlice ι (Fin 2 × Fin 2) L N₁ K o k 0) (fun j ↦ levelAxialSlice ι (Fin 2 ×
                Fin 2) L N₁ K o k (j + 1)) k)
        (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k)ᵀ
        (-Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k) 0) →
    ∀ F₀, F₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (Fin 2 ×
        Fin 2))
      (y : levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else 0) →
    ∀ F₁, F₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (Fin 2 ×
        Fin 2))
      (y : levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else 0) →
    ∀ e₂ : ZMod (L ^ k * towerSize L N₁ (K - k)) ≃+* ZMod (towerSize L N₁ (K - 0)),
    ∀ ρ₂, ρ₂ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
        (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N₁ K (K - k) 0)) g.1) →
    ∀ x₂, x₂ = (fun α : (ι → ZMod (towerSize L N₁ (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e₂ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N₁ (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (Fin 2 × Fin 2) ⊕
              LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (Fin 2 × Fin 2)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ X₂ : ℝ → Matrix ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}))
        ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d
              p₀.2})) ℂ,
      (∀ s, X₂ s = Matrix.of fun α β ↦
        (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ α.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (α.1 a).valMinAbs))⁻¹ *
        (Matrix.fromBlocks F₀ 0 0 F₁ * (R₂ s).map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks F₀ 0 0 F₁)ᴴ) (x₂ α) (x₂ β) *
        MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ β.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (β.1 a).valMinAbs)) →
    ∀ h : ℝ → (ι → ℤ) →₀ Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2})
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ,
      (∀ s, h s = Finsupp.mapDomain
        (fun (u : ι → ZMod (towerSize L N₁ (K - k))) (a : ι) ↦ (u a).valMinAbs)
        (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₂ s (u, i) (0, j))) →
    ∃ s₀ > 0, MagneticKernel.curvatureCoeff
        (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * ((d p₀.1 - d p₀.2) * s₀)) *
          θ (Pi.single b 1) (Pi.single a 1))
        (fun _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)))
        (fun σ ↦ ⇑(h (s₀ * σ))) =
      (MagneticSymbol.regulatorTransgression
        (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * ((d p₀.1 - d p₀.2) * s₀)) *
          θ (Pi.single b 1) (Pi.single a 1)) 0
        (MagneticKernel.TJet.one : MagneticKernel.TJet ι ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2})).symb
        (⟨⇑(h 0), fun v ↦ Matrix.of fun i j ↦ (s₀ : ℂ) * deriv (fun s ↦ h s v i j) 0,
          fun v ↦ Matrix.of fun i j ↦ ((s₀ ^ 2 / 2 : ℝ) : ℂ) *
            iteratedDeriv 2 (fun s ↦ h s v i j) 0⟩ : MagneticKernel.TJet ι
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d
              p₀.2})).symb).re := by
  obtain ⟨t₀, d, ht, hd, -, -, hW⟩ :=
    exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground (ι := ι) L hμν
  refine ⟨t₀, d, ht, hd, fun τ hτ b hb K k hk θ hθ ↦ ?_⟩
  subst hθ
  have hθc : ∀ a a' : ι, ∃ z : ℤ, (1 : ℝ) * MagneticKernel.intPhase (planeCurvature μ ν)
      (Pi.single a 1) (Pi.single a' 1) = z := by
    intro a a'
    rw [intPhase_single_single, one_mul]
    unfold planeCurvature
    split_ifs
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  refine ⟨hθc, fun N _ hN ↦ hW one_pos K N hN, fun c₀ p₀ o ho N₁ _ hN₁ R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂
    ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh ↦ ?_⟩
  have h3 : 3 ≤ towerSize L N₁ (K - k) := by
    rw [towerSize_eq]
    exact hN₁.trans (Nat.le_mul_of_pos_left N₁ (pow_pos (NeZero.pos L) (K - k)))
  have hnd : o.Nodup := by
    rw [ho]
    exact Finset.sort_nodup _ _
  have hall : ∀ a, a ∈ o := fun a ↦ by
    rw [ho]
    exact (Finset.mem_sort _).2 (Finset.mem_univ a)
  have hp := half_reTrace_sqrt_two_smul_hermitianBasis (Fin 2)
  subst hτ hb
  exact exists_curvatureCoeff_centred_column_eq_regulatorTransgression _ hp.1 hp.2 hnd hall N₁ K
    t₀ d (MagneticKernel.intPhase (planeCurvature μ ν)) c₀ p₀ hk h3 ⟨1, one_ne_zero, hθc⟩ R₂ hR₂
    F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh

open scoped _root_.Matrix Matrix.Norms.L2Operator NNReal in
/-- **The per-site normaliser of the tower at the constant curvature backgrounds is a constant minus
half the sum over the charges of the per-site sector log-determinants** (S19, the tower normaliser
as one determinant and the determinant per sector): for `L ≥ 2`, `τ = α re tr` with `α > 0`, a
basis `b` orthonormal for `τ`, `t₀ = diag d` and `k ≤ K`, there is `s₁ > 0` (the regime
`|s| Θ ‖t₀‖ L^{2K} ≤ κ₀` of `towerLogNormaliser_eq_sub_log_det_fromBlocks_curvatureBackground`)
such that for `|s| ≤ s₁` and every side `N` with `2 R < L N` on whose finest torus `s θ` is link
quantized along `t₀`, with `N' = L^{K-k} N`, exactly
`N'^{-|ι|} ∑_{j<k} log Z^{(j)}(U_s) = |ι| |κ| ((L^{k|ι|} - 1) / 2 · log 2π - (L^{k|ι|} + 1) / 2 ·
log α) - ½ ∑_a N'^{-|ι|} log |det Ξ_{a a}|`, the sum over the charges `a = d_j - d_k` of the
diagonal blocks of `Ξ = E Σ Eᴴ`
(`det_fromBlocks_towerHessianMatrix_add_curvatureBackground_of_smul_reTrace`, `Real.log_prod`).
No frame and no limit enter. -/
theorem exists_inv_mul_towerLogNormaliser_curvatureBackground_eq_sub_sum
    {ι κ n : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    [Fintype n] [DecidableEq n] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ} {α : ℝ}
    (hα : 0 < α) (hτ : ∀ x, τ x = α * (Matrix.trace x).re)
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = Matrix.diagonal fun k ↦ (d k : ℂ))
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c₀ : ι → ℝ) {K k : ℕ} (hk : k ≤ K) :
    ∃ s₁ > 0, ∀ s, |s| ≤ s₁ → ∀ (N : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
      IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ →
    ∀ [DecidableEq (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
      LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))],
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (curvatureBackground L N K t₀ θ c₀ s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ q, q = Sum.elim (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) →
    ((towerSize L N (K - k) : ℝ) ^ Fintype.card ι)⁻¹ *
        Matrix.towerLogNormaliser (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s))
          (fun j ↦ (levelAxialSlice ι κ L N K o k (j + 1))ᵀ *
            levelAxialSlice ι κ L N K o k (j + 1))
          (towerHessianMatrix b τ Finset.univ (curvatureBackground L N K t₀ θ c₀ s) k 0 +
            (levelAxialSlice ι κ L N K o k 0)ᵀ * levelAxialSlice ι κ L N K o k 0) k =
      Fintype.card ι * Fintype.card κ * ((((L : ℝ) ^ k) ^ Fintype.card ι - 1) / 2 *
          Real.log (2 * Real.pi) - (((L : ℝ) ^ k) ^ Fintype.card ι + 1) / 2 * Real.log α) -
        (∑ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2,
          ((towerSize L N (K - k) : ℝ) ^ Fintype.card ι)⁻¹ *
            Real.log ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
              (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det‖) / 2 := by
  have hτc : ∀ x y : Matrix n n ℂ, τ (x * y) = τ (y * x) := fun x y ↦ by
    rw [hτ, hτ, Matrix.trace_mul_comm]
  refine (towerLogNormaliser_eq_sub_log_det_fromBlocks_curvatureBackground (ι := ι)
    (A := Matrix n n ℂ) hL b τ hτc hb ho ho').elim fun κ₀ hκ₀ ↦ ?_
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ, Θ = ∑ μ : ι, ∑ ν : ι,
      |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| := ⟨_, rfl⟩
  have hΘ0 : 0 ≤ Θ := hΘ ▸ Finset.sum_nonneg fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦ abs_nonneg _
  have hΘle : ∀ μ ν : ι,
      |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ := by
    intro μ ν
    rw [hΘ]
    exact (Finset.single_le_sum (f := fun ν ↦
        |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)|)
        (fun ν _ ↦ abs_nonneg _) (Finset.mem_univ ν)).trans
      (Finset.single_le_sum (f := fun μ ↦ ∑ ν : ι,
        |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)|)
        (fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦ abs_nonneg _) (Finset.mem_univ μ))
  have hL0 : (0 : ℝ) < ((L : ℝ) ^ K) ^ 2 := pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) K) 2
  have hX0 : 0 < (Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2 :=
    mul_pos (mul_pos (by linarith) (by linarith [norm_nonneg t₀])) hL0
  refine ⟨κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2), div_pos hκ₀.1 hX0,
    fun s hs N _ hNR hq _ Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq' ↦ ?_⟩
  have hκ : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ := by
    have hs3 : |s| ≤ κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) := hs
    have hc : 0 ≤ κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) := (div_pos hκ₀.1 hX0).le
    have h1 : |s| * Θ ≤ κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) * (Θ + 1) :=
      mul_le_mul hs3 (by linarith) hΘ0 hc
    have h2 : |s| * Θ * ‖t₀‖ ≤ κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) * (Θ + 1) *
        (‖t₀‖ + 1) :=
      mul_le_mul h1 (by linarith [norm_nonneg t₀]) (norm_nonneg _) (mul_nonneg hc (by linarith))
    calc |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2
        ≤ κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) * (Θ + 1) * (‖t₀‖ + 1) *
          ((L : ℝ) ^ K) ^ 2 := mul_le_mul_of_nonneg_right h2 hL0.le
      _ = κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) *
          ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) := by ring
      _ = κ₀ := div_mul_cancel₀ κ₀ hX0.ne'
  have hsize : towerSize L N (K - 0) = L ^ k * towerSize L N (K - k) := by
    rw [Nat.sub_zero, towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  have hsad := hκ₀.2 N K hNR t₀ θ c₀ s Θ hq.isFluxQuantizedAlong hΘle hκ _ rfl k hk Q hQ S hS
  rw [← hR] at hsad
  have hdet := det_fromBlocks_towerHessianMatrix_add_curvatureBackground_of_smul_reTrace
    (L := L) (N := N) hα hτ hb o ht θ c₀ s hk Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq'
  have himg : Finset.univ.image q = Finset.univ.image fun p : n × n ↦ d p.1 - d p.2 := by
    subst hq'
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x | x, rfl⟩
      · exact ⟨x.2, rfl⟩
      · exact ⟨x.2, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨Sum.inl (⟨0, Classical.arbitrary ι⟩, p), rfl⟩
  rw [himg] at hdet
  have hnorm : ‖(R.det : ℂ)‖ = R.det := by
    rw [Complex.norm_real, Real.norm_of_nonneg hsad.1.le]
  have hRn : R.det = α ^ Fintype.card (levelCoordIndex ι κ L N (K - 0) ⊕
      levelCoordIndex ι κ L N (K - k)) * ∏ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2,
        ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det‖ := by
    rw [← hnorm, hdet, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hα.le,
      norm_prod]
  have hne : ∀ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2,
      ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det‖ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.1 fun h0 ↦ ?_
    have hp := hsad.1
    rw [hRn, h0, mul_zero] at hp
    exact lt_irrefl _ hp
  have hlog : Real.log R.det = (Fintype.card (levelCoordIndex ι κ L N (K - 0) ⊕
      levelCoordIndex ι κ L N (K - k)) : ℝ) * Real.log α +
      ∑ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2,
        Real.log ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det‖ := by
    rw [hRn, Real.log_mul (pow_ne_zero _ hα.ne') (Finset.prod_ne_zero_iff.2 hne), Real.log_pow,
      Real.log_prod hne]
  have hcardN : ∀ m, Fintype.card (levelCoordIndex ι κ L N m) =
      towerSize L N m ^ Fintype.card ι * Fintype.card ι * Fintype.card κ := fun m ↦ by
    rw [Fintype.card_prod, Fintype.card_congr LatticeLink.equivProd, Fintype.card_prod,
      Fintype.card_fun, ZMod.card]
  have hcs : (Fintype.card (levelCoordIndex ι κ L N (K - 0) ⊕
      levelCoordIndex ι κ L N (K - k)) : ℝ) = Fintype.card (levelCoordIndex ι κ L N (K - 0)) +
      Fintype.card (levelCoordIndex ι κ L N (K - k)) := by
    rw [Fintype.card_sum, Nat.cast_add]
  have hc0 : (Fintype.card (levelCoordIndex ι κ L N (K - 0)) : ℝ) =
      ((L : ℝ) ^ k) ^ Fintype.card ι * (towerSize L N (K - k) : ℝ) ^ Fintype.card ι *
        Fintype.card ι * Fintype.card κ := by
    rw [hcardN, hsize]
    push_cast
    ring
  have hc1 : (Fintype.card (levelCoordIndex ι κ L N (K - k)) : ℝ) =
      (towerSize L N (K - k) : ℝ) ^ Fintype.card ι * Fintype.card ι * Fintype.card κ := by
    exact_mod_cast hcardN (K - k)
  have hm : ((towerSize L N (K - k) : ℝ) ^ Fintype.card ι) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne _))
  rw [hsad.2, hlog, hcs, hc0, hc1, ← Finset.mul_sum]
  generalize (∑ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2,
      Real.log ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det‖) = Sl
  generalize ((towerSize L N (K - k) : ℝ) ^ Fintype.card ι) = m at hm ⊢
  field_simp
  ring

open scoped _root_.Matrix Matrix.Norms.L2Operator NNReal in
/-- **The per-site log-determinant of a charge sector converges to the weight-free per-site limit of
the frame column, and its second difference to the sector's curvature coefficient** (S19, the
centred sector determinant and the Jacobi expansion, at one sector): under the hypotheses of
`exists_det_toSquareBlock_curvatureBackground_eq_exp_pow_centred`, there are the scale `s₀ > 0` of
the jet of the frame column `σ ↦ h(s₀ σ)` and a radius `s₂ > 0` such that, with
`Θ''_{ab} = -L^{2k} q₀ s₀ θ(e_b, e_a)` and `T_M` the magnetic periodization on `(ℤ/M)^ι`:
* link quantization of `s θ` on the side `N` gives torus quantization of `(s / s₀) θ_{Θ''}` on
  `(ℤ/N')^ι`, `N' = L^{K-k} N`;
* for `|σ| ≤ s₂` with `σ θ_{Θ''}` quantized on some torus, `M^{-|ι|} log |det T_M(h(s₀ σ))|`
  converges along the quantized tori to `perSiteLogDet (σ θ_{Θ''}) δ₀ (h(s₀ σ))`
  (`MagneticKernel.HasTwistedJet.exists_abs_perSiteLogDet_sub_le`);
* the second symmetric difference in `σ` of that per-site limit tends, along the quantized fluxes,
  to the constant-curvature coefficient of the sector
  (`MagneticKernel.HasTwistedJet.tendsto_perSiteLogDet_secondDifference_single_zero_one`,
  `MagneticKernel.HasTwistedJet.curvatureCoeff_single_zero_one_eq` when the fluxes accumulate);
* for `|s| ≤ s₀ s₂`, every link-quantized side `N` with `N' ≥ 3` and every sector data,
  `N'^{-|ι|} log |det Ξ_{q₀ q₀}| = torusLogDetPerSite N' ((s / s₀) θ_{Θ''}) δ₀ (h(s))`: the
  centred sector determinant
  (`det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize_valMinAbs`) at the
  column of the frame
  (`eventually_mapDomain_valMinAbs_blockChart_curvatureBackground_eq_centred`);
* a jet `J` and a constant `B` of the column `σ ↦ h(s₀ σ)` with `HasTwistedJet 1`, at the same
  `s₀`, whose symbol of order zero `symbT J.k₀ ξ` is invertible and accretive at every momentum
  `ξ`: the flat saddle symbol (`exists_hasTwistedJet_centred_column_saddle_of_smul_reTrace`), the
  data `MagneticKernel.HasTwistedJet.curvatureCoeff_single_zero_one_eq` and
  `normalisedCurvatureCoeff_single_zero_one_eq` ask for. No weighted Banach algebra (`TwistedL1`)
  appears in the statement. -/
theorem exists_tendsto_torusLogDetPerSite_centred_column
    {ι κ n : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    [Fintype n] [DecidableEq n] {L : ℕ} [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∃ α > 0, ∀ x, τ x = α * (Matrix.trace x).re)
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (N₁ K : ℕ) [NeZero N₁]
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = Matrix.diagonal fun k ↦ (d k : ℂ))
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c₀ : ι → ℝ) (p₀ : n × n) {k : ℕ} (hk : k ≤ K)
    (hN₁ : 3 ≤ towerSize L N₁ (K - k))
    (hρ : 2 * (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) *
      (L : ℝ) ^ k + 1) < (towerSize L N₁ K : ℝ)) :
    ∀ R₂ : ℝ → Matrix (levelCoordIndex ι κ L N₁ (K - 0) ⊕ levelCoordIndex ι κ L N₁ (K - k))
        (levelCoordIndex ι κ L N₁ (K - 0) ⊕ levelCoordIndex ι κ L N₁ (K - k)) ℝ,
      (∀ s, R₂ s = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
          (centredCurvatureBackground L N₁ K t₀ θ c₀ s) k 0 +
          (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
            (levelAxialSlice ι κ L N₁ K o k 0) (fun j ↦ levelAxialSlice ι κ L N₁ K o k (j + 1))
            k)ᵀ *
          Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
            (levelAxialSlice ι κ L N₁ K o k 0) (fun j ↦ levelAxialSlice ι κ L N₁ K o k (j + 1)) k)
        (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k)ᵀ
        (-Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k) 0) →
    ∀ F₀, F₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N₁ (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ F₁, F₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N₁ (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ e₂ : ZMod (L ^ k * towerSize L N₁ (K - k)) ≃+* ZMod (towerSize L N₁ (K - 0)),
    ∀ ρ₂, ρ₂ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
        (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N₁ K (K - k) 0)) g.1) →
    ∀ x₂, x₂ = (fun α : (ι → ZMod (towerSize L N₁ (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e₂ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N₁ (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ X₂ : ℝ → Matrix ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}))
        ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ℂ,
      (∀ s, X₂ s = Matrix.of fun α β ↦
        (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ α.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (α.1 a).valMinAbs))⁻¹ *
        (Matrix.fromBlocks F₀ 0 0 F₁ * (R₂ s).map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks F₀ 0 0 F₁)ᴴ) (x₂ α) (x₂ β) *
        MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ β.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (β.1 a).valMinAbs)) →
    ∀ h : ℝ → (ι → ℤ) →₀ Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ,
      (∀ s, h s = Finsupp.mapDomain
        (fun (u : ι → ZMod (towerSize L N₁ (K - k))) (a : ι) ↦ (u a).valMinAbs)
        (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₂ s (u, i) (0, j))) →
    ∃ s₀ > 0, ∃ s₂ > 0,
    (∀ (s : ℝ) (N : ℕ), IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      MagneticKernel.IsTorusQuantized (towerSize L N (K - k)) ((s / s₀) •
        MagneticKernel.intPhase (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * ((d p₀.1 - d p₀.2) * s₀)) *
          θ (Pi.single b 1) (Pi.single a 1)))) ∧
    (∀ σ, |σ| ≤ s₂ → ∀ N₀ : ℕ, 0 < N₀ → MagneticKernel.IsTorusQuantized N₀ (σ •
        MagneticKernel.intPhase (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * ((d p₀.1 - d p₀.2) * s₀)) *
          θ (Pi.single b 1) (Pi.single a 1))) →
      Tendsto (fun N ↦ MagneticKernel.torusLogDetPerSite N (σ • MagneticKernel.intPhase
          (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * ((d p₀.1 - d p₀.2) * s₀)) *
            θ (Pi.single b 1) (Pi.single a 1)))
          ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)) ⇑(h (s₀ * σ)))
        (MagneticKernel.quantizedAtTop ι (σ • MagneticKernel.intPhase
          (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * ((d p₀.1 - d p₀.2) * s₀)) *
            θ (Pi.single b 1) (Pi.single a 1))))
        (𝓝 (MagneticKernel.perSiteLogDet (σ • MagneticKernel.intPhase
          (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * ((d p₀.1 - d p₀.2) * s₀)) *
            θ (Pi.single b 1) (Pi.single a 1)))
          ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)) ⇑(h (s₀ * σ))))) ∧
    Tendsto (fun σ ↦ (MagneticKernel.perSiteLogDet (σ • MagneticKernel.intPhase
          (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * ((d p₀.1 - d p₀.2) * s₀)) *
            θ (Pi.single b 1) (Pi.single a 1)))
          ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)) ⇑(h (s₀ * σ)) +
        MagneticKernel.perSiteLogDet ((-σ) • MagneticKernel.intPhase
          (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * ((d p₀.1 - d p₀.2) * s₀)) *
            θ (Pi.single b 1) (Pi.single a 1)))
          ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)) ⇑(h (s₀ * -σ)) -
        2 * MagneticKernel.perSiteLogDet ((0 : ℝ) • MagneticKernel.intPhase
          (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * ((d p₀.1 - d p₀.2) * s₀)) *
            θ (Pi.single b 1) (Pi.single a 1)))
          ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)) ⇑(h (s₀ * 0))) / (2 * σ ^ 2))
      (𝓝[MagneticKernel.quantizedFluxes ι
        (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * ((d p₀.1 - d p₀.2) * s₀)) *
          θ (Pi.single b 1) (Pi.single a 1))] 0)
      (𝓝 (MagneticKernel.curvatureCoeff
        (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * ((d p₀.1 - d p₀.2) * s₀)) *
          θ (Pi.single b 1) (Pi.single a 1))
        (fun _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)))
        (fun σ ↦ ⇑(h (s₀ * σ))))) ∧
    (∀ s, |s| ≤ s₀ * s₂ → ∀ (N : ℕ) [NeZero N], IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      3 ≤ towerSize L N (K - k) →
    ∀ [DecidableEq (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
      LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))],
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (curvatureBackground L N K t₀ θ c₀ s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ q, q = Sum.elim (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n) ↦
      d x.2.1 - d x.2.2) →
    ∀ e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
    ∀ ρ, ρ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
        (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N K (K - k) 0)) g.1) →
    ∀ x, x = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ M, M = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
        (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ α.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
        (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ)
          (x α) (x β) *
        MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ β.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) →
      ((towerSize L N (K - k) : ℝ) ^ Fintype.card ι)⁻¹ *
          Real.log ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
            (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q (d p₀.1 - d p₀.2)).det‖ =
        MagneticKernel.torusLogDetPerSite (towerSize L N (K - k)) ((s / s₀) •
          MagneticKernel.intPhase (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * ((d p₀.1 - d p₀.2) * s₀)) *
            θ (Pi.single b 1) (Pi.single a 1)))
          ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)) ⇑(h s)) ∧
    ∃ (J : MagneticKernel.TJet ι ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) (B : ℝ),
      MagneticKernel.HasTwistedJet 1 (fun σ ↦ ⇑(h (s₀ * σ))) J B ∧
      (∀ ξ, IsUnit (MagneticKernel.symbT J.k₀ ξ)) ∧
      ∀ ξ (v : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2} →
        ℂ), 0 ≤ (star v ⬝ᵥ (MagneticKernel.symbT J.k₀ ξ *ᵥ v)).re := by
  intro R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh
  have hτc : ∀ x y : Matrix n n ℂ, τ (x * y) = τ (y * x) := fun x y ↦ by
    obtain ⟨α, -, hα⟩ := hτ
    rw [hα, hα, Matrix.trace_mul_comm]
  have hJ := exists_hasTwistedJet_centred_column_saddle_of_smul_reTrace b hτ hb ho ho' N₁ K t₀ d
    θ c₀ p₀ hk hN₁ (one_pos : (0 : ℝ) < 1) R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh
  have hev := eventually_mapDomain_valMinAbs_blockChart_curvatureBackground_eq_centred (L := L)
    (κ := κ) b hτc o N₁ K ht θ c₀ p₀ hk hN₁ hρ
  refine hJ.elim fun s₀ hJs ↦ ?_
  refine (hJs.2.1 1).elim fun B hB ↦ ?_
  have hu := fun κ' ↦ (hJs.2.2 κ').elim fun _ hA ↦ hA.elim fun _ hM ↦ hM.elim fun _ hZ ↦
    hZ.elim fun _ hc ↦ Matrix.isUnit_of_reindex_eq_fromBlocks_conjTranspose_neg_zero
      (Equiv.sumProdDistrib _ _ _) hc.1 hc.2.1 hc.2.2.2.1 hc.2.2.2.2
  have hacc := fun κ' v ↦ (hJs.2.2 κ').elim fun _ hA ↦ hA.elim fun _ hM ↦ hM.elim fun _ hZ ↦
    hZ.elim fun _ hc ↦ Matrix.re_star_dotProduct_mulVec_nonneg_of_reindex_eq_fromBlocks
      (Equiv.sumProdDistrib _ _ _) hc.2.1 hc.2.2.1 v
  have hseg := MagneticKernel.isUnit_symbT_segment_one hB.hasExpMoments.exp₀.summable_norm hu hacc
  refine (MagneticKernel.HasTwistedJet.exists_abs_perSiteLogDet_sub_le
    (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * ((d p₀.1 - d p₀.2) * s₀)) *
      θ (Pi.single b 1) (Pi.single a 1)) one_pos (MagneticKernel.hasTwistedJet_single_zero_one 1)
    hB hseg).elim fun s₂ hs₂ ↦ ?_
  refine hs₂.2.elim fun C H ↦ ?_
  refine (Metric.eventually_nhds_iff.1 hev).elim fun s₃ hs₃ ↦ ?_
  have hψ : ∀ s : ℝ, (((L ^ k : ℕ) : ℝ) ^ 2) • -((d p₀.1 - d p₀.2) • (s • θ)).flip =
      (s / s₀) • MagneticKernel.intPhase (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) *
        ((d p₀.1 - d p₀.2) * s₀)) * θ (Pi.single b 1) (Pi.single a 1)) := fun s ↦ by
    have hsσ : s₀ * (s / s₀) = s := mul_div_cancel₀ s hJs.1.ne'
    have e : (d p₀.1 - d p₀.2) • (s • θ) = ((d p₀.1 - d p₀.2) * s₀) • ((s / s₀) •
        MagneticKernel.intPhase (fun a b ↦ θ (Pi.single a 1) (Pi.single b 1))) := by
      rw [intPhase_apply_single θ, smul_smul, smul_smul, mul_assoc, hsσ]
    rw [e]
    exact MagneticKernel.smul_neg_flip_smul_smul_intPhase _ _ _ _
  have hs0 : s₀ * min s₂ (s₃ / (2 * s₀)) ≤ s₃ / 2 := by
    calc s₀ * min s₂ (s₃ / (2 * s₀)) ≤ s₀ * (s₃ / (2 * s₀)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hJs.1.le
      _ = s₃ / 2 := by
          have := hJs.1.ne'
          field_simp
  refine ⟨s₀, hJs.1, min s₂ (s₃ / (2 * s₀)), lt_min hs₂.1 (div_pos hs₃.1 (by linarith [hJs.1])),
    fun s N hq ↦ ?_, fun σ hσ N₀ hN₀ hq₀ ↦ (H σ (hσ.trans (min_le_left _ _)) N₀ hN₀ hq₀).1, ?_,
    fun s hs N _ hq hN _ Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq' e ρ hρ' x hx M hM ↦ ?_, _, B, hB, hu,
    hacc⟩
  · have hsize : towerSize L N K = L ^ k * towerSize L N (K - k) := by
      rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
    have hQ0 := isTorusQuantized_smul_of_isLinkQuantizedAlong ht hq p₀.1 p₀.2
    have hQ1 : MagneticKernel.IsTorusQuantized (L ^ k * towerSize L N (K - k))
        (-((d p₀.1 - d p₀.2) • (s • θ)).flip) := hsize ▸ hQ0.neg_flip
    rw [← hψ s]
    exact hQ1.sq_smul
  · have hT := hB.tendsto_perSiteLogDet_secondDifference_single_zero_one
      (Θ := fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) * ((d p₀.1 - d p₀.2) * s₀)) *
        θ (Pi.single b 1) (Pi.single a 1)) one_pos hu hacc
    rcases (𝓝[MagneticKernel.quantizedFluxes ι (fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) *
        ((d p₀.1 - d p₀.2) * s₀)) * θ (Pi.single b 1) (Pi.single a 1))] (0 : ℝ)).eq_or_neBot
      with h0 | h0
    · rw [h0]
      exact tendsto_bot
    · rw [hB.curvatureCoeff_single_zero_one_eq one_pos hu hacc]
      exact hT
  · have hd : dist s 0 < s₃ := by
      rw [Real.dist_eq, sub_zero]
      exact (hs.trans hs0).trans_lt (half_lt_self hs₃.1)
    have hcol : Finsupp.mapDomain
        (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
        (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ M (u, i) (0, j)) = h s := by
      rw [hh s]
      exact hs₃.2 hd N hq hN Q hQ S hS R hR E₀ hE₀ E₁ hE₁ e ρ hρ' x hx M hM _ rfl _ rfl (R₂ s)
        (hR₂ s) F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ (X₂ s) (hX₂ s)
    have hA := det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize_valMinAbs
      hτc hb o ht hq c₀ hk p₀ Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq' e ρ hρ' x hx M hM
    let _ : DecidableEq ((ι → ZMod (towerSize L N (K - k))) ×
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) :=
      instDecidableEqProd
    rw [hA, hcol, hψ s, MagneticKernel.torusLogDetPerSite_single_zero_one]

end LatticeGauge

/-- info:
'LatticeGauge.exists_det_toSquareBlock_curvatureBackground_eq_exp_pow_centred' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_det_toSquareBlock_curvatureBackground_eq_exp_pow_centred

/-- info:
'LatticeGauge.exists_diagonal_nonflat_det_toSquareBlock_eq_exp_pow_centred' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_diagonal_nonflat_det_toSquareBlock_eq_exp_pow_centred

/-- info:
'LatticeGauge.abs_inv_mul_log_norm_det_toSquareBlock_curvatureBackground_sub_re_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.abs_inv_mul_log_norm_det_toSquareBlock_curvatureBackground_sub_re_le

/-- info:
'LatticeGauge.exists_curvatureCoeff_centred_column_eq_regulatorTransgression' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_curvatureCoeff_centred_column_eq_regulatorTransgression

/-- info:
'LatticeGauge.abs_inv_mul_towerLogNormaliser_curvatureBackground_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.abs_inv_mul_towerLogNormaliser_curvatureBackground_sub_le

/-- info:
'LatticeGauge.exists_diagonal_nonflat_curvatureCoeff_centred_column_eq_regulatorTransgression'
depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_diagonal_nonflat_curvatureCoeff_centred_column_eq_regulatorTransgression

/-- info:
'LatticeGauge.exists_inv_mul_towerLogNormaliser_curvatureBackground_eq_sub_sum' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_inv_mul_towerLogNormaliser_curvatureBackground_eq_sub_sum

/-- info:
'LatticeGauge.exists_tendsto_torusLogDetPerSite_centred_column' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_tendsto_torusLogDetPerSite_centred_column
