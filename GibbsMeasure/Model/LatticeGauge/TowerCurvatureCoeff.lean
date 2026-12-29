/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SectorPowerForm
public import GibbsMeasure.Model.LatticeGauge.RegulatedReference

/-!
# The constant-curvature coefficient of the tower normaliser at fixed scale

At the constant curvature backgrounds `U_s` of the tower (depth `K`, level `k`, `t₀ = diag d`,
`τ = α re tr`, `α > 0`), this file identifies the coefficient of `s²` of the per-site limit of
the normaliser `∑_{j<k} log Z^{(j)}` with the normalised constant-curvature coefficient of the
charge sector jets (`normalisedCurvatureCoeff`, `RegulatedReference`):

* `exists_tendsto_towerLogNormaliser_curvatureBackground_normalisedCurvatureCoeff`: there are a
  radius `s₁ > 0` and, for every pair `p₀`, the scale `s₀(p₀) > 0` of the jet of the column of the
  centred frame of the sector of `p₀`, such that, with `P(s)` the constant minus half the sum over
  the charges `a` of the weight-free per-site log-determinants of the sector columns
  (`MagneticKernel.perSiteLogDet`): the per-site normaliser converges to `P(s)` along the sides on
  which `s θ` is link quantized, for `|s| ≤ s₁`; and for every form `f`, `4 / ∑ f² ·` the second
  symmetric difference `(P(s) + P(-s) - 2 P(0)) / (2 s²)` tends, along the fluxes quantized on
  the tower, to `normalisedCurvatureCoeff f c Θ δ₀ h(s₀ ·)` with weights `c_a = -1 / (2 s₀(a)²)`:
  the carrier's constant-curvature reading of `B_k` at fixed `k`.
* `exists_diagonal_nonflat_tendsto_towerLogNormaliser_normalisedCurvatureCoeff`: joint example at
  `τ = ½ re tr`, `t₀ = diag d` with charge `2` and the plane curvature: all hypotheses together,
  the backgrounds are nonflat, and the fluxes quantized on the tower accumulate at `0`.

The constant of `P` is `|ι| |κ| ((L^{k|ι|} - 1) / 2 · log 2π - (L^{k|ι|} + 1) / 2 · log α)`. Where
the fluxes quantized on the tower do not accumulate at `0` the second statement is empty; at the
plane curvature (carrier witness data) and `t₀ = diag d` with the charge `d 0 - d 1 = 2` they do
(`exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground`), and each sector coefficient
is the real part of a regulator transgression
(`exists_curvatureCoeff_centred_column_eq_regulatorTransgression`).

**Reading and group.** `normalisedCurvatureCoeff` here is the carrier's constant-curvature reading
of `B_k`; its identification with the second-moment coefficient of the print (owed: ID-REAL) and
its comparison with the regulated reference (owed: CMP-WB) are not proved here, and the value
depends a priori on the data `(K, c₀, θ, t₀)`. The basis `b` spans all Hermitian matrices: for
`n = 2` the tower is that of `U(2)`, while the print's group is `SU(2)`. At the backgrounds on
`SU(2)` the centre decouples and the saddle determinant is the product of its `su(2)` and central
parts (`exists_det_fromBlocks_curvatureBackground_eq_mul_toSquareBlockProp`,
`TowerCentralSplit`); the coefficient of the tower of `SU(2)` (the neutral sector's weight halved)
is `exists_tendsto_towerLogNormaliser_traceless_normalisedCurvatureCoeff` (`TowerNeutralSector`).
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

open scoped _root_.Matrix Matrix.Norms.L2Operator NNReal in
/-- **The constant-curvature coefficient of the tower of `U(n)` at fixed `k`: the coefficient of
`s²` of the per-site tower normaliser is the normalised constant-curvature coefficient of the
charge sector jets** (S19; on the print's group `SU(2)` the carrier's reading of `B_k` is
`exists_tendsto_towerLogNormaliser_traceless_normalisedCurvatureCoeff`): for `L ≥ 2`,
`τ = α re tr` with `α > 0` (the print's normalisation `½ re tr` is `α = ½`; on `n = 2` this is the
tower of `U(2)`, see the module note), a basis `b` orthonormal for `τ`,
an ordering `o` of the directions, `t₀ = diag d`, a fixed side `N₁` as in
`exists_det_toSquareBlock_curvatureBackground_eq_exp_pow_centred`, a pair `r a` of charge `a` for
every charge `a = d_j - d_k` and the columns `h_{p₀}(s)` of the centred frames on the side `N₁`,
there are `s₁ > 0` and the jet scales `s₀(p₀) > 0` of the sector columns such that, with
`Θ_{p₀}(a, b) = -L^{2k} (d p₀.1 - d p₀.2) s₀(p₀) θ(e_b, e_a)`,
`T_{p₀}(s) = perSiteLogDet ((s / s₀(p₀)) θ_{Θ_{p₀}}) δ₀ (h_{p₀}(s))` (weight-free) and
`P(s) = |ι| |κ| ((L^{k|ι|} - 1) / 2 · log 2π - (L^{k|ι|} + 1) / 2 · log α) - ½ ∑_a T_{r a}(s)`:
* for `|s| ≤ s₁`, `N'^{-|ι|} ∑_{j<k} log Z^{(j)}(U_s)`, `N' = L^{K-k} N`, tends to `P(s)` along
  the sides `N` (written `N + 1`) on whose finest torus `s θ` is link quantized along `t₀`: `P` is
  the per-site limit of the normaliser;
* for every `f` (`f` is free; the background's own form is `f_{ab} = θ(e_a, e_b) - θ(e_b, e_a)`),
  `4 / ∑_{a,b} f_{ab}² · (P(s) + P(-s) - 2 P(0)) / (2 s²)` tends, as `s → 0`
  through the nonzero fluxes link quantized on some side of the tower, to
  `normalisedCurvatureCoeff f c Θ δ₀ (σ ↦ h(s₀ σ))` over the charges, `c_a = -1 / (2 s₀(r a)²)`.
Proof: the per-site normaliser is the constant minus half the sum of the per-site sector
log-determinants (`exists_inv_mul_towerLogNormaliser_curvatureBackground_eq_sub_sum`), each of
which is the torus per-site log-determinant of the frame column and converges to the weight-free
per-site limit, with second difference tending to the sector's coefficient
(`exists_tendsto_torusLogDetPerSite_centred_column`); the substitution `σ = s / s₀` maps the fluxes
quantized on the tower into the quantized fluxes of each sector. No hypothesis is added: where the
fluxes quantized on the tower do not accumulate at `0` the second statement is empty. -/
theorem exists_tendsto_towerLogNormaliser_curvatureBackground_normalisedCurvatureCoeff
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
    ∃ s₁ > 0, ∃ s₀ : n × n → ℝ, (∀ p₀, 0 < s₀ p₀) ∧
    ∀ Θ : n × n → ι → ι → ℝ, (∀ p₀, Θ p₀ = fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) *
        ((d p₀.1 - d p₀.2) * s₀ p₀)) * θ (Pi.single b 1) (Pi.single a 1)) →
    ∀ T : n × n → ℝ → ℝ, (∀ p₀ s, T p₀ s = MagneticKernel.perSiteLogDet ((s / s₀ p₀) •
        MagneticKernel.intPhase (Θ p₀))
        ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)) ⇑(h p₀ s)) →
    ∀ P : ℝ → ℝ, P = (fun s ↦ Fintype.card ι * Fintype.card κ *
        ((((L : ℝ) ^ k) ^ Fintype.card ι - 1) / 2 * Real.log (2 * Real.pi) -
          (((L : ℝ) ^ k) ^ Fintype.card ι + 1) / 2 * Real.log α) -
        (∑ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2, T (r a) s) / 2) →
    (∀ s, |s| ≤ s₁ → Tendsto (fun N : ℕ ↦ ((towerSize L (N + 1) (K - k) : ℝ) ^ Fintype.card ι)⁻¹ *
        Matrix.towerLogNormaliser (Y := fun j ↦ levelCoordIndex ι κ L (N + 1) (K - j))
          (gaussianStepMatrix b (curvatureBackground L (N + 1) K t₀ θ c₀ s))
          (fun j ↦ (levelAxialSlice ι κ L (N + 1) K o k (j + 1))ᵀ *
            levelAxialSlice ι κ L (N + 1) K o k (j + 1))
          (towerHessianMatrix b τ Finset.univ (curvatureBackground L (N + 1) K t₀ θ c₀ s) k 0 +
            (levelAxialSlice ι κ L (N + 1) K o k 0)ᵀ * levelAxialSlice ι κ L (N + 1) K o k 0) k)
      (atTop ⊓ 𝓟 {N : ℕ | IsLinkQuantizedAlong (towerSize L (N + 1) K) (s • θ) t₀})
      (𝓝 (P s))) ∧
    ∀ f : ι → ι → ℝ, Tendsto (fun s ↦ 4 / (∑ a, ∑ b, f a b ^ 2) *
        ((P s + P (-s) - 2 * P 0) / (2 * s ^ 2)))
      (𝓝[{s | s ≠ 0 ∧ ∃ N : ℕ, 0 < N ∧ IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀}] 0)
      (𝓝 (normalisedCurvatureCoeff f
        (fun i : {a // a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2} ↦
          -(s₀ (r i) ^ 2)⁻¹ / 2)
        (fun i : {a // a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2} ↦ Θ (r i))
        (fun i _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d (r i).1 - d (r i).2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d (r i).1 - d (r i).2}) ℂ)))
        (fun i σ ↦ ⇑(h (r i) (s₀ (r i) * σ))))) := by
  intro R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh
  have hτ' : ∃ α > 0, ∀ x, τ x = α * (Matrix.trace x).re := ⟨α, hα, hτ⟩
  have key := fun p₀ : n × n ↦
    exists_tendsto_torusLogDetPerSite_centred_column b hτ' hb ho ho' N₁ K ht θ c₀ p₀ hk hN₁ hρ R₂
      hR₂ F₀ hF₀ F₁ hF₁ e₂ (ρ₂ p₀) (hρ₂ p₀) (x₂ p₀) (hx₂ p₀) (X₂ p₀) (hX₂ p₀) (h p₀) (hh p₀)
  choose s₀ hs₀ s₂ hs₂ H using key
  refine (exists_inv_mul_towerLogNormaliser_curvatureBackground_eq_sub_sum hL b hα hτ hb ho ho' ht
    θ c₀ hk).elim fun s₃ hs₃ ↦ ?_
  obtain ⟨s₄, hs₄, hs₄le⟩ : ∃ s₄ > 0, ∀ p, s₄ ≤ s₀ p * s₂ p := by
    rcases isEmpty_or_nonempty (n × n) with hn | hn
    · exact ⟨1, one_pos, fun p ↦ (IsEmpty.false p).elim⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty fun p ↦ s₀ p * s₂ p,
        (Finset.lt_inf'_iff _).2 fun p _ ↦ mul_pos (hs₀ p) (hs₂ p),
        fun p ↦ Finset.inf'_le (fun p ↦ s₀ p * s₂ p) (Finset.mem_univ p)⟩
  have hle : ∀ N : ℕ, N + 1 ≤ towerSize L (N + 1) (K - k) := fun N ↦ by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos L) _)
  refine ⟨min s₃ s₄, lt_min hs₃.1 hs₄, s₀, hs₀, fun Θ hΘ T hT P hP ↦ ⟨fun s hs ↦ ?_, fun f ↦ ?_⟩⟩
  · have hsq : ∀ p, |s / s₀ p| ≤ s₂ p := fun p ↦ by
      rw [abs_div, abs_of_pos (hs₀ p), div_le_iff₀ (hs₀ p), mul_comm]
      exact (hs.trans (min_le_right _ _)).trans (hs₄le p)
    rcases (atTop ⊓ 𝓟 {N : ℕ | IsLinkQuantizedAlong (towerSize L (N + 1) K) (s • θ) t₀}).eq_or_neBot
      with h0 | h0
    · rw [h0]
      exact tendsto_bot
    obtain ⟨N₀, hN₀⟩ := h0.nonempty_of_mem (mem_inf_of_right (mem_principal_self _))
    have hterm : ∀ p : n × n, Tendsto (fun N : ℕ ↦ MagneticKernel.torusLogDetPerSite
        (towerSize L (N + 1) (K - k)) ((s / s₀ p) • MagneticKernel.intPhase (Θ p))
        ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p' : n × n // d p'.1 - d p'.2 = d p.1 - d p.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p' : n × n // d p'.1 - d p'.2 = d p.1 - d p.2}) ℂ)) ⇑(h p s))
        (atTop ⊓ 𝓟 {N : ℕ | IsLinkQuantizedAlong (towerSize L (N + 1) K) (s • θ) t₀})
        (𝓝 (T p s)) := by
      intro p
      have hq0 := (H p).1 s (N₀ + 1) hN₀
      have hl := (H p).2.1 (s / s₀ p) (hsq p) _ (Nat.lt_of_lt_of_le (Nat.succ_pos N₀) (hle N₀))
        hq0
      rw [mul_div_cancel₀ s (hs₀ p).ne', ← hΘ p] at hl
      rw [hT p s]
      refine hl.comp ?_
      unfold MagneticKernel.quantizedAtTop
      refine tendsto_inf.2 ⟨tendsto_atTop_mono hle ((tendsto_add_atTop_nat 1).mono_left
        inf_le_left), tendsto_principal.2 ?_⟩
      refine Filter.mem_of_superset (mem_inf_of_right (mem_principal_self _)) fun N hN ↦ ?_
      have hqN := (H p).1 s (N + 1) hN
      rw [← hΘ p] at hqN
      exact hqN
    have hev : ∀ᶠ N in atTop ⊓ 𝓟 {N : ℕ | IsLinkQuantizedAlong (towerSize L (N + 1) K) (s • θ) t₀},
        (2 * stepFrameRadius ι L < L * (N + 1) ∧ 3 ≤ towerSize L (N + 1) (K - k)) ∧
        IsLinkQuantizedAlong (towerSize L (N + 1) K) (s • θ) t₀ := by
      refine Filter.Eventually.and (Filter.Eventually.filter_mono inf_le_left
        (Filter.eventually_atTop.2 ⟨2 * stepFrameRadius ι L + 3, fun N hN ↦ ⟨?_, ?_⟩⟩))
        (mem_inf_of_right (mem_principal_self _))
      · exact lt_of_lt_of_le (by omega : 2 * stepFrameRadius ι L < N + 1)
          (Nat.le_mul_of_pos_left (N + 1) (by omega : 0 < L))
      · exact (by omega : 3 ≤ N + 1).trans (hle N)
    rw [hP]
    refine Tendsto.congr' ?_ (tendsto_const_nhds.sub
      ((tendsto_finsetSum _ fun a _ ↦ hterm (r a)).div_const 2))
    refine hev.mono fun N hN ↦ ?_
    beta_reduce
    obtain ⟨⟨hNR, h3⟩, hqN⟩ := hN
    let _ : DecidableEq (LatticeLink (ι → ZMod (towerSize L (N + 1) (K - 0))) ι × (n × n) ⊕
        LatticeLink (ι → ZMod (towerSize L (N + 1) (K - k))) ι × (n × n)) := instDecidableEqSum
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = Matrix.towerConstraint
        (Y := fun j ↦ levelCoordIndex ι κ L (N + 1) (K - j))
        (gaussianStepMatrix b (curvatureBackground L (N + 1) K t₀ θ c₀ s)) k := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L (N + 1) (K - j))
        (gaussianStepMatrix b (curvatureBackground L (N + 1) K t₀ θ c₀ s))
        (levelAxialSlice ι κ L (N + 1) K o k 0)
        (fun j ↦ levelAxialSlice ι κ L (N + 1) K o k (j + 1)) k := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
        (curvatureBackground L (N + 1) K t₀ θ c₀ s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 := ⟨_, rfl⟩
    obtain ⟨E₀, hE₀⟩ : ∃ E₀, E₀ = (Matrix.of fun
        (x : LatticeLink (ι → ZMod (towerSize L (N + 1) (K - 0))) ι × (n × n))
        (y : levelCoordIndex ι κ L (N + 1) (K - 0)) ↦
        if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) := ⟨_, rfl⟩
    obtain ⟨E₁, hE₁⟩ : ∃ E₁, E₁ = (Matrix.of fun
        (x : LatticeLink (ι → ZMod (towerSize L (N + 1) (K - k))) ι × (n × n))
        (y : levelCoordIndex ι κ L (N + 1) (K - k)) ↦
        if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) := ⟨_, rfl⟩
    obtain ⟨q, hq'⟩ : ∃ q, q = Sum.elim
        (fun x : LatticeLink (ι → ZMod (towerSize L (N + 1) (K - 0))) ι × (n × n) ↦
          d x.2.1 - d x.2.2)
        (fun x : LatticeLink (ι → ZMod (towerSize L (N + 1) (K - k))) ι × (n × n) ↦
          d x.2.1 - d x.2.2) := ⟨_, rfl⟩
    have hsize : towerSize L (N + 1) (K - 0) = L ^ k * towerSize L (N + 1) (K - k) := by
      rw [Nat.sub_zero, towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add,
        Nat.add_sub_cancel' hk]
    rw [hs₃.2 s (hs.trans (min_le_left _ _)) (N + 1) hNR hqN Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq',
      sub_right_inj, div_left_inj' two_ne_zero]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hD := (H (r a)).2.2.2.1 s ((hs.trans (min_le_right _ _)).trans (hs₄le (r a))) (N + 1) hqN
      h3 Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq' (ZMod.ringEquivCongr hsize.symm) _ rfl _ rfl _ rfl
    have hblk : ((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q (d (r a).1 - d (r a).2)).det =
        ((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det := by
      rw [hr a ha]
    rw [hblk, ← hΘ (r a)] at hD
    exact hD.symm
  · have hC : ∀ p : n × n, Tendsto (fun σ ↦ (MagneticKernel.perSiteLogDet
          (σ • MagneticKernel.intPhase (Θ p))
          ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p' : n × n // d p'.1 - d p'.2 = d p.1 - d p.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p' : n × n // d p'.1 - d p'.2 = d p.1 - d p.2}) ℂ)) ⇑(h p (s₀ p * σ)) +
        MagneticKernel.perSiteLogDet ((-σ) • MagneticKernel.intPhase (Θ p))
          ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p' : n × n // d p'.1 - d p'.2 = d p.1 - d p.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p' : n × n // d p'.1 - d p'.2 = d p.1 - d p.2}) ℂ)) ⇑(h p (s₀ p * -σ)) -
        2 * MagneticKernel.perSiteLogDet ((0 : ℝ) • MagneticKernel.intPhase (Θ p))
          ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p' : n × n // d p'.1 - d p'.2 = d p.1 - d p.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p' : n × n // d p'.1 - d p'.2 = d p.1 - d p.2}) ℂ)) ⇑(h p (s₀ p * 0))) /
          (2 * σ ^ 2))
        (𝓝[MagneticKernel.quantizedFluxes ι (Θ p)] 0)
        (𝓝 (MagneticKernel.curvatureCoeff (Θ p)
          (fun _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p' : n × n // d p'.1 - d p'.2 = d p.1 - d p.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p' : n × n // d p'.1 - d p'.2 = d p.1 - d p.2}) ℂ)))
          (fun σ ↦ ⇑(h p (s₀ p * σ))))) := fun p ↦ by
      have hc := (H p).2.2.1
      rw [← hΘ p] at hc
      exact hc
    have hmap : ∀ p : n × n, Tendsto (fun s ↦ s / s₀ p)
        (𝓝[{s | s ≠ 0 ∧ ∃ N : ℕ, 0 < N ∧ IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀}] 0)
        (𝓝[MagneticKernel.quantizedFluxes ι (Θ p)] 0) := fun p ↦ by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : Tendsto (fun s : ℝ ↦ s / s₀ p) (𝓝 0) (𝓝 (0 / s₀ p)) :=
          (continuous_id.div_const _).tendsto 0
        rw [zero_div] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
        change s / s₀ p ≠ 0 ∧ ∃ N : ℕ, 0 < N ∧ MagneticKernel.IsTorusQuantized N
          ((s / s₀ p) • MagneticKernel.intPhase (Θ p))
        refine ⟨div_ne_zero hs.1 (hs₀ p).ne', hs.2.elim fun N hN ↦ ?_⟩
        have hqN := (H p).1 s N hN.2
        rw [← hΘ p] at hqN
        refine ⟨towerSize L N (K - k), ?_, hqN⟩
        rw [towerSize_eq]
        exact Nat.mul_pos (pow_pos (NeZero.pos L) _) hN.1
    unfold normalisedCurvatureCoeff
    refine Tendsto.const_mul _ ?_
    refine Tendsto.congr' ?_ (tendsto_finsetSum Finset.univ fun
      (i : {a // a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2}) _ ↦
      ((hC (r i)).comp (hmap (r i))).const_mul (-(s₀ (r i) ^ 2)⁻¹ / 2))
    refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
    have hs0 : s ≠ 0 := hs.1
    have hhelp : ∀ (A B C' u : ℝ), u ≠ 0 →
        -(u ^ 2)⁻¹ / 2 * ((A + B - 2 * C') / (2 * (s / u) ^ 2)) =
          -(A + B - 2 * C') / (4 * s ^ 2) := fun A B C' u hu ↦ by
      field_simp
      ring
    calc _ = ∑ i : {a // a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2},
          -(T (r i) s + T (r i) (-s) - 2 * T (r i) 0) / (4 * s ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Function.comp_apply]
          rw [hT (r i) s, hT (r i) (-s), hT (r i) 0, neg_div (s₀ (r i)) s, zero_div, mul_neg,
            mul_zero, mul_div_cancel₀ s (hs₀ (r i)).ne']
          exact hhelp _ _ _ _ (hs₀ (r i)).ne'
      _ = ∑ a ∈ Finset.univ.image fun p : n × n ↦ d p.1 - d p.2,
          -(T (r a) s + T (r a) (-s) - 2 * T (r a) 0) / (4 * s ^ 2) :=
          Finset.sum_coe_sort (Finset.univ.image fun p : n × n ↦ d p.1 - d p.2)
            (fun a ↦ -(T (r a) s + T (r a) (-s) - 2 * T (r a) 0) / (4 * s ^ 2))
      _ = (P s + P (-s) - 2 * P 0) / (2 * s ^ 2) := by
          rw [hP, ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
            Finset.sum_add_distrib, ← Finset.mul_sum]
          field_simp
          ring

open scoped _root_.Matrix Matrix.Norms.L2Operator NNReal in
/-- **Joint example of the constant-curvature reading of `B_k` at fixed `k`, at `τ = ½ re tr` on
`U(2)` and the plane curvature** (S19 joint example): on `Matrix (Fin 2) (Fin 2) ℂ` (the tower of
`U(2)`) with `τ = ½ re tr` and the basis
`√2 · Matrix.hermitianBasis`, orthonormal for it (`half_reTrace_sqrt_two_smul_hermitianBasis`),
for every `L ≥ 2` there are `t₀ = diag d` with the charge `d 0 - d 1 = 2` such that, for every
depth `K`, `k ≤ K` and the plane curvature `θ = intPhase E_{μν}`: the fluxes link quantized on
some side of the tower accumulate at `0` (`s = 2π / (L^K N)` for every large `N`,
`exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground`), so the second statement of
`exists_tendsto_towerLogNormaliser_curvatureBackground_normalisedCurvatureCoeff` is not empty; for
every large side `N` and every twist the background of curvature `2π / (L^K N)` has a plaquette
holonomy `≠ 1` (nonflat); a pair of each charge exists; and for every twist `c₀`, the ordering of
the directions by `≤`, every fixed side `N₁ ≥ 2 ⌈ρ_k⌉ + 3` and every choice `r` of pairs, the
conclusion of that theorem holds with `α = ½`. All its hypotheses (they are those of
`abs_inv_mul_towerLogNormaliser_curvatureBackground_sub_le` as well) hold together here. -/
theorem exists_diagonal_nonflat_tendsto_towerLogNormaliser_normalisedCurvatureCoeff
    {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ ν : ι}
    (hμν : μ < ν) :
    ∃ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧ d 0 - d 1 = 2 ∧
    ∀ τ, τ = (1 / 2 : ℝ) • reTrace (Fin 2) →
    ∀ b : Module.Basis (Fin 2 × Fin 2) ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      b = Matrix.hermitianBasis.isUnitSMul (fun _ ↦ (Real.sqrt_pos.2 two_pos).ne'.isUnit) →
    ∀ (K : ℕ) {k : ℕ}, k ≤ K → ∀ θ, θ = MagneticKernel.intPhase (planeCurvature μ ν) →
    (𝓝[{s | s ≠ 0 ∧ ∃ N : ℕ, 0 < N ∧ IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀}]
      (0 : ℝ)).NeBot ∧
    (∀ (N : ℕ) [NeZero N],
      2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / 1⌉₊ + 2 ≤ N →
      ∀ c₀ : ι → ℝ, plaquetteHolonomy (Pi.single · 1) (curvatureBackground L N K t₀ θ c₀
        (2 * Real.pi / (towerSize L N K : ℝ))) ⟨0, μ, ν, hμν⟩ ≠ 1) ∧
    (∃ r : ℝ → Fin 2 × Fin 2, ∀ a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2,
      d (r a).1 - d (r a).2 = a) ∧
    ∀ (c₀ : ι → ℝ) (o : List ι), o = (Finset.univ : Finset ι).sort (· ≤ ·) →
    ∀ (N₁ : ℕ) [NeZero N₁], 2 * ⌈((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L *
        k) * (L : ℝ) ^ k⌉₊ + 3 ≤ N₁ →
    ∀ r : ℝ → Fin 2 × Fin 2, (∀ a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2,
      d (r a).1 - d (r a).2 = a) →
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
    ∀ ρ₂ : (p₀ : Fin 2 × Fin 2) → (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2} → ι → ℤ,
      (∀ p₀, ρ₂ p₀ = fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
          (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N₁ K (K - k) 0)) g.1) →
    ∀ x₂ : (p₀ : Fin 2 × Fin 2) → (ι → ZMod (towerSize L N₁ (K - k))) × ((((ι → ZMod (L ^ k)) × ι)
        ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) →
        LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (Fin 2 × Fin 2) ⊕
          LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (Fin 2 × Fin 2),
      (∀ p₀, x₂ p₀ = fun α : (ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d
              p₀.2}) ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
            (Sum.inl (⟨fun a ↦ e₂ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N₁ (K - k)) ι).symm
              (α.1, f.1) a), f.2⟩, α.2.2.1) :
              LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (Fin 2 × Fin 2) ⊕
                LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (Fin 2 × Fin 2)))
          (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ X₂ : (p₀ : Fin 2 × Fin 2) → ℝ → Matrix ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}))
        ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d
              p₀.2})) ℂ,
      (∀ p₀ s, X₂ p₀ s = Matrix.of fun α β ↦
        (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ p₀ α.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (α.1 a).valMinAbs))⁻¹ *
        (Matrix.fromBlocks F₀ 0 0 F₁ * (R₂ s).map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks F₀ 0 0 F₁)ᴴ) (x₂ p₀ α) (x₂ p₀ β) *
        MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ p₀ β.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (β.1 a).valMinAbs)) →
    ∀ h : (p₀ : Fin 2 × Fin 2) → ℝ → (ι → ℤ) →₀ Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2})
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ,
      (∀ p₀ s, h p₀ s = Finsupp.mapDomain
        (fun (u : ι → ZMod (towerSize L N₁ (K - k))) (a : ι) ↦ (u a).valMinAbs)
        (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₂ p₀ s (u, i) (0, j))) →
    ∃ s₁ > 0, ∃ s₀ : Fin 2 × Fin 2 → ℝ, (∀ p₀, 0 < s₀ p₀) ∧
    ∀ Θ : Fin 2 × Fin 2 → ι → ι → ℝ, (∀ p₀, Θ p₀ = fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) *
        ((d p₀.1 - d p₀.2) * s₀ p₀)) * θ (Pi.single b 1) (Pi.single a 1)) →
    ∀ T : Fin 2 × Fin 2 → ℝ → ℝ, (∀ p₀ s, T p₀ s = MagneticKernel.perSiteLogDet ((s / s₀ p₀) •
        MagneticKernel.intPhase (Θ p₀))
        ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)) ⇑(h p₀ s)) →
    ∀ P : ℝ → ℝ, P = (fun s ↦ Fintype.card ι * Fintype.card (Fin 2 × Fin 2) *
        ((((L : ℝ) ^ k) ^ Fintype.card ι - 1) / 2 * Real.log (2 * Real.pi) -
          (((L : ℝ) ^ k) ^ Fintype.card ι + 1) / 2 * Real.log (1 / 2)) -
        (∑ a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2, T (r a) s) / 2) →
    (∀ s, |s| ≤ s₁ → Tendsto (fun N : ℕ ↦ ((towerSize L (N + 1) (K - k) : ℝ) ^ Fintype.card ι)⁻¹ *
        Matrix.towerLogNormaliser (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L (N + 1) (K - j))
          (gaussianStepMatrix b (curvatureBackground L (N + 1) K t₀ θ c₀ s))
          (fun j ↦ (levelAxialSlice ι (Fin 2 × Fin 2) L (N + 1) K o k (j + 1))ᵀ *
            levelAxialSlice ι (Fin 2 × Fin 2) L (N + 1) K o k (j + 1))
          (towerHessianMatrix b τ Finset.univ (curvatureBackground L (N + 1) K t₀ θ c₀ s) k 0 +
            (levelAxialSlice ι (Fin 2 × Fin 2) L (N + 1) K o k 0)ᵀ * levelAxialSlice ι (Fin 2 ×
                Fin 2) L (N + 1) K o k 0) k)
      (atTop ⊓ 𝓟 {N : ℕ | IsLinkQuantizedAlong (towerSize L (N + 1) K) (s • θ) t₀})
      (𝓝 (P s))) ∧
    ∀ f : ι → ι → ℝ, Tendsto (fun s ↦ 4 / (∑ a, ∑ b, f a b ^ 2) *
        ((P s + P (-s) - 2 * P 0) / (2 * s ^ 2)))
      (𝓝[{s | s ≠ 0 ∧ ∃ N : ℕ, 0 < N ∧ IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀}] 0)
      (𝓝 (normalisedCurvatureCoeff f
        (fun i : {a // a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2} ↦
          -(s₀ (r i) ^ 2)⁻¹ / 2)
        (fun i : {a // a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2} ↦ Θ (r i))
        (fun i _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d (r i).1 - d (r i).2}) ((((ι → ZMod (L ^ k)) × ι)
              ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d (r i).1 - d (r i).2}) ℂ)))
        (fun i σ ↦ ⇑(h (r i) (s₀ (r i) * σ))))) := by
  obtain ⟨t₀, d, ht, hd, -, -, hW⟩ :=
    exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground (ι := ι) L hμν
  refine ⟨t₀, d, ht, hd, fun τ hτ b hb K k hk θ hθ ↦ ⟨?_, fun N _ hN c₀ ↦ ?_, ?_, fun c₀ o ho N₁ _
    hN₁ r hr R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh ↦ ?_⟩⟩
  · subst hθ
    obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ,
        N₀ = 2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / 1⌉₊ + 2 := ⟨_, rfl⟩
    have hpos : ∀ m : ℕ, 0 < towerSize L (m + N₀) K := fun m ↦ by
      rw [towerSize_eq]
      exact Nat.mul_pos (pow_pos (NeZero.pos L) K) (by omega)
    have hle' : ∀ m : ℕ, m ≤ towerSize L (m + N₀) K := fun m ↦ by
      rw [towerSize_eq]
      exact (Nat.le_add_right m N₀).trans (Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos L) K))
    refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_of_tendsto
      (f := fun m : ℕ ↦ 2 * Real.pi / (towerSize L (m + N₀) K : ℝ)) (b := atTop) ?_
      (Eventually.of_forall fun m ↦ ⟨?_, m + N₀, by omega, ?_⟩))
    · exact (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp
        (tendsto_atTop_mono hle' tendsto_id)
    · exact div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (Nat.cast_ne_zero.2 (hpos m).ne')
    · have : NeZero (m + N₀) := ⟨by omega⟩
      exact (hW one_pos K (m + N₀) (by omega)).1
  · subst hθ
    exact (hW one_pos K N hN).2 c₀
  · have hex : ∀ a : ℝ, ∃ p : Fin 2 × Fin 2,
        a ∈ Finset.univ.image (fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2) → d p.1 - d p.2 = a :=
      fun a ↦ by
        by_cases ha : a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2
        · obtain ⟨p, -, hp⟩ := Finset.mem_image.1 ha
          exact ⟨p, fun _ ↦ hp⟩
        · exact ⟨(0, 0), fun h ↦ absurd h ha⟩
    choose r' hr' using hex
    exact ⟨r', fun a ha ↦ hr' a ha⟩
  · have hle : ∀ (M j : ℕ), M ≤ towerSize L M j := fun M j ↦ by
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
    have hτ' : ∀ x : Matrix (Fin 2) (Fin 2) ℂ,
        ((1 / 2 : ℝ) • reTrace (Fin 2)) x = 1 / 2 * (Matrix.trace x).re := fun x ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, reTrace_apply, smul_eq_mul]
    exact exists_tendsto_towerLogNormaliser_curvatureBackground_normalisedCurvatureCoeff hL _
      (by norm_num) hτ' hp.2 hnd hall N₁ K ht θ c₀ hk h3 hρ r hr R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂
      x₂ hx₂ X₂ hX₂ h hh

end LatticeGauge

/-- info:
'LatticeGauge.exists_tendsto_towerLogNormaliser_curvatureBackground_normalisedCurvatureCoeff'
depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_tendsto_towerLogNormaliser_curvatureBackground_normalisedCurvatureCoeff

/-- info:
'LatticeGauge.exists_diagonal_nonflat_tendsto_towerLogNormaliser_normalisedCurvatureCoeff'
depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_diagonal_nonflat_tendsto_towerLogNormaliser_normalisedCurvatureCoeff
