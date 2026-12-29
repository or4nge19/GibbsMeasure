/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SectorColumnChain
public import GibbsMeasure.Model.LatticeGauge.TowerAnalyticFamily
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticAnalyticJet
public import GibbsMeasure.Model.LatticeGauge.FlatSectorColumnScaled

/-!
# The centred column at a quantized flux, the column of the centred frame, and its jet

The centred column `C(N, s)` of the charge sector block at the constant curvature background
`U_s` (side `N`) is defined with the phases of the charge form at the lifts `ZMod.torusLift`, and
it is the column of the cover only at the fluxes `s` quantized on the finest torus. The column
`h(s)` of the centred frame `W_s` on ONE fixed side `N₁`, with the phases at the centred lifts
`(u a).valMinAbs`, is defined at every flux. This file shows:

* `eventually_mapDomain_valMinAbs_blockChart_curvatureBackground_eq_centred`: **for every flux
  near `0` and every side `N` on whose finest torus `s θ` is link quantized, `C(N, s) = h(s)`**
  (`t₀ = diag d`; the neighbourhood does not depend on `N`);
* `exists_hasTwistedJet_mapDomain_valMinAbs_blockChart_centred`: **`h` has a twisted jet**
  after a rescaling of the flux (`MagneticKernel.exists_hasTwistedJet_of_analyticAt`: `h(s)`
  vanishes off the unit box and its entries are analytic at `0`);
* `exists_hasTwistedJet_mapDomain_valMinAbs_blockChart_centred_saddle`: for `τ = re tr` and a
  basis orthonormal for it, the order zero `h(0)` of the jet has at every momentum the flat
  saddle symbol of `exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks`: the
  two hypotheses of
  `MagneticKernel.HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks` hold together
  for the frame column;
* `exists_hasTwistedJet_centred_column_saddle_of_smul_reTrace`: the same
  for every `τ = α re tr`, `α > 0` (the print's `½ re tr`);
* `exists_diagonal_nonflat_hasTwistedJet_centred_column_eq_half_reTrace`: the same joint example
  for the scaled form at `τ = ½ re tr`;
* `exists_diagonal_nonflat_hasTwistedJet_centred_column_eq`: **joint
  example** at nonflat data (`t₀ = diag d`, plane curvature, `s = 2π / (L^K N)`, every large `N`):
  all the premises of the comparison and of the jet hold together.

Helpers: `val_levelEmbedN_zero_lt`, `torusLift_levelEmbedN_zero_eq` (the lift of the embedded
origin of a level does not depend on the side), `toTorus_smul_torusLift_intCast`,
`abs_le_one_of_mapDomain_valMinAbs_blockChart_mul_ne_zero` (the unit box carries the column with
any unit factors), `analyticAt_phase_neg_smul_smul_flip`,
`analyticAt_phase_mul_fromBlocks_entries_of_analyticAt`.

The power form of the sector determinants without premise (the jet composed with
`HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks` at the quantized fluxes) is
`exists_det_toSquareBlock_curvatureBackground_eq_exp_pow_centred` (`SectorPowerForm`).
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

section Lift

variable {ι : Type*} {L : ℕ} [NeZero L]

/-- **The embedded origin of a level lies in the first block**: for `k ≤ K`, every coordinate of
the site of the finest torus at which the origin of the level `K - k` is embedded
(`levelEmbedN`, the centre of the block of side `L^k` at the origin) has value `< L^k`: its block
corner is the corner of the origin, `0` (`blockCorner_levelEmbedN`, `val_towerCorner`). -/
theorem val_levelEmbedN_zero_lt {N K k : ℕ} [NeZero N] (hk : k ≤ K) (a : ι) :
    (levelEmbedN L N K (K - k) (0 : ι → ZMod (towerSize L N (K - k))) a).val < L ^ k := by
  have h1 := congrFun (blockCorner_levelEmbedN (L := L) (N := N) (K := K) (Nat.sub_le K k)
    (0 : ι → ZMod (towerSize L N (K - k)))) a
  have h2 := congrArg ZMod.val h1
  rw [Multiscale.val_blockCorner, val_towerCorner (Nat.sub_le K k), Nat.sub_sub_self hk] at h2
  simp only [Pi.zero_apply, ZMod.val_zero, zero_mul] at h2
  have hL : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have h3 : (levelEmbedN L N K (K - k) 0 a).val / L ^ k = 0 := by
    rcases Nat.mul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd h hL.ne'
  by_contra hge
  have h4 := Nat.div_pos (not_lt.1 hge) hL
  omega

/-- **The lift of the embedded origin of a level does not depend on the side**: for `k ≤ K` the
integral lifts `ZMod.torusLift` of the embedded origin of the level `K - k` on the finest tori over
`(ℤ/N)^ι` and over `(ℤ/N₁)^ι` are the same vector of `ℤ^ι`: both are the lift on the side `N N₁`
(`torusReduce_levelEmbedN`), whose coordinates are `< L^k ≤ L^K N` (`val_levelEmbedN_zero_lt`), so
the reductions do not change them. -/
theorem torusLift_levelEmbedN_zero_eq {N N₁ K k : ℕ} [NeZero N] [NeZero N₁] (hk : k ≤ K) :
    ZMod.torusLift (levelEmbedN L N K (K - k) (0 : ι → ZMod (towerSize L N (K - k)))) =
      ZMod.torusLift (levelEmbedN L N₁ K (K - k) (0 : ι → ZMod (towerSize L N₁ (K - k)))) := by
  have key : ∀ {M P : ℕ} [NeZero M] [NeZero P] (h : M ∣ P),
      ZMod.torusLift (levelEmbedN L M K (K - k) (0 : ι → ZMod (towerSize L M (K - k)))) =
        ZMod.torusLift (levelEmbedN L P K (K - k) (0 : ι → ZMod (towerSize L P (K - k)))) := by
    intro M P _ _ h
    have e := torusReduce_levelEmbedN (L := L) (K := K) h (Nat.sub_le K k)
      (0 : ι → ZMod (towerSize L P (K - k)))
    rw [map_zero] at e
    have hle : L ^ k ≤ towerSize L M K := by
      rw [towerSize_eq]
      exact (Nat.pow_le_pow_right (NeZero.pos L) hk).trans
        (Nat.le_mul_of_pos_right _ (NeZero.pos M))
    funext a
    rw [ZMod.torusLift_apply, ZMod.torusLift_apply, ← e, Abelian.torusReduce_apply,
      ZMod.castHom_apply, ZMod.val_cast_eq_val_of_lt ((val_levelEmbedN_zero_lt hk a).trans_le hle)]
  exact (key (Dvd.intro N₁ rfl)).trans (key (Dvd.intro_left N rfl)).symm

/-- **The phase point of the chart is the centred one modulo the finest torus**: for `k ≤ K` and an
integral vector `v`, `L^k` times the lift of the class of `v` on the torus of the level `K - k`
over `(ℤ/N)^ι` is `L^k v` modulo `L^K N`: the lift is `v` modulo `L^{K-k} N`. -/
theorem toTorus_smul_torusLift_intCast {N K k : ℕ} [NeZero N] (hk : k ≤ K) (v : ι → ℤ) :
    MagneticKernel.toTorus (towerSize L N K) (((L ^ k : ℕ) : ℤ) •
        ZMod.torusLift (fun a ↦ (v a : ZMod (towerSize L N (K - k))))) =
      MagneticKernel.toTorus (towerSize L N K) (((L ^ k : ℕ) : ℤ) • v) := by
  funext a
  simp only [MagneticKernel.toTorus, Pi.smul_apply, smul_eq_mul, ZMod.torusLift_apply]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h2 : towerSize L N K = L ^ k * towerSize L N (K - k) := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  have hN' : ((towerSize L N (K - k) : ℕ) : ℤ) ∣
      v a - (((v a : ZMod (towerSize L N (K - k))).val : ℕ) : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ (v a) _).1 (by simp)
  rw [h2, Nat.cast_mul, ← mul_sub]
  exact mul_dvd_mul_left _ hN'

end Lift

open scoped Matrix.Norms.L2Operator

section Vanish

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

open scoped _root_.Matrix in
/-- **The column of a block of the chart with any unit factors is carried by the unit box**: as
`abs_le_one_of_mapDomain_valMinAbs_blockChart_ne_zero`, for the entries of `Ξ = E Σ Eᴴ` between
`x α`, `x β` multiplied on the left by `φ α` and on the right by `φ' β` for ANY functions `φ`,
`φ'` (the phases at the centred lifts of the frame, at every flux): the column unwrapped at the
centred representatives vanishes at every `v` with a coordinate `|v a| > 1`
(`eq_zero_or_eq_one_or_eq_neg_one_of_fromBlocks_blockChart_ne_zero`). -/
theorem abs_le_one_of_mapDomain_valMinAbs_blockChart_mul_ne_zero
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) (o : List ι)
    {k : ℕ} (hk : k ≤ K) {P : Type*} (π : P → n × n) :
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b U) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b U)
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ U k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
    ∀ x, x = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × P) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, π α.2.2) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, π α.2.2)) α.2.1) →
    ∀ φ φ' : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × P) → ℂ,
    ∀ M, M = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × P)) ↦
        φ α * (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) (x α) (x β) * φ' β) →
    ∀ v : ι → ℤ,
      (Finsupp.mapDomain (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
          (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ M (u, i) (0, j))) v ≠ 0 →
      ∀ a, |v a| ≤ 1 := by
  intro Q hQ S hS R hR E₀ hE₀ E₁ hE₁ e x hx φ φ' M hM v hv a
  classical
  have hval : ∀ y : ZMod (towerSize L N (K - k)), y = 0 ∨ y = 1 ∨ y = -1 →
      |y.valMinAbs| ≤ 1 := by
    have h1 : (1 : ZMod (towerSize L N (K - k))).valMinAbs.natAbs ≤ 1 := by
      rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one_eq_one_mod]
      exact (min_le_left _ _).trans (Nat.mod_le 1 _)
    rintro y (rfl | rfl | rfl)
    · simp [ZMod.valMinAbs_zero]
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    · rw [Int.abs_eq_natAbs, ZMod.natAbs_valMinAbs_neg]
      exact_mod_cast h1
  have hv' : v ∈ (Finsupp.mapDomain
      (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
      (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ M (u, i) (0, j))).support :=
    Finsupp.mem_support_iff.2 hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hv')
  rw [Finsupp.mem_support_iff, Finsupp.coe_equivFunOnFinite_symm] at hu
  have hij : ∃ i j, M (u, i) (0, j) ≠ 0 := by
    by_contra hc
    simp only [ne_eq, not_exists, not_not] at hc
    exact hu (Matrix.ext fun i j ↦ by simp [hc i j])
  obtain ⟨i, j, hij⟩ := hij
  have hΞ : (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
      (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) (x (u, i)) (x (0, j)) ≠ 0 := by
    intro h0
    apply hij
    rw [hM, Matrix.of_apply, h0, mul_zero, zero_mul]
  exact hval _ (eq_zero_or_eq_one_or_eq_neg_one_of_fromBlocks_blockChart_ne_zero b hτ U o hk
    π Q hQ S hS R hR E₀ hE₀ E₁ hE₁ e x hx u i j hΞ a)

end Vanish

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

open scoped _root_.Matrix in
/-- **The centred column at a quantized flux is the column of the centred frame on a fixed side**
(S13 at the column level): for `t₀ = diag d`, a fixed side `N₁` with `3 ≤ L^{K-k} N₁` and
`2 (ρ_k + 1) < L^K N₁`, for every flux `s` near `0` and every side `N` with `3 ≤ L^{K-k} N` on whose
finest torus `s θ` is link quantized along `t₀`, the centred column `C(N, s)` of the charge sector
block at `U_s` (phases of `-(q₀ s θ).flip` at `L^k` times the lifts `ZMod.torusLift`, as in
`exists_mapDomain_valMinAbs_blockChart_torusReduce`) equals the column of the centred frame `W_s`
on the side `N₁` with the phases at `L^k` times the CENTRED lifts `(u a).valMinAbs`. The frame
column is defined at every `s`; the neighbourhood depends on `N₁`, `K`, `θ`, `t₀`, `c₀`, not on
`N`. Proof: off the unit box both vanish (`abs_le_one_of_mapDomain_valMinAbs_blockChart_ne_zero`,
`abs_le_one_of_mapDomain_valMinAbs_blockChart_mul_ne_zero`); on it the saddle entries agree
(`eventually_fromBlocks_curvatureBackground_chart_eq_centred`,
`fromBlocks_entries_mul_map_mul_conjTranspose_apply`), the phases at the sites agree by the
quantization of the charge form on the side `N` (`isTorusQuantized_smul_of_isLinkQuantizedAlong`,
`toTorus_smul_torusLift_intCast`) and the multipliers' lifts are the same integers
(`torusLift_levelEmbedN_zero_eq`). The quantization premise is regime-dependent: all the premises
hold together in `exists_diagonal_nonflat_fromBlocks_curvatureBackground_chart_eq_centred`. -/
theorem eventually_mapDomain_valMinAbs_blockChart_curvatureBackground_eq_centred
    {κ n : Type*} [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] [Nonempty ι]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (o : List ι) (N₁ K : ℕ) [NeZero N₁]
    {t₀ : selfAdjoint (Matrix n n ℂ)} {d : n → ℝ}
    (ht : (t₀ : Matrix n n ℂ) = Matrix.diagonal fun k ↦ (d k : ℂ))
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c₀ : ι → ℝ) (p₀ : n × n) {k : ℕ} (hk : k ≤ K)
    (hN₁ : 3 ≤ towerSize L N₁ (K - k))
    (hρ : 2 * (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) *
      (L : ℝ) ^ k + 1) < (towerSize L N₁ K : ℝ)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ (N : ℕ) [NeZero N], IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      3 ≤ towerSize L N (K - k) →
      ∀ Q₁, Q₁ = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s)) k →
      ∀ S₁, S₁ = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s))
        (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
      ∀ R₁, R₁ = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
          (curvatureBackground L N K t₀ θ c₀ s) k 0 + S₁ᵀ * S₁) Q₁ᵀ (-Q₁) 0 →
      ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
        (y : levelCoordIndex ι κ L N (K - 0)) ↦
        if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
      ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
        (y : levelCoordIndex ι κ L N (K - k)) ↦
        if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
      ∀ e₁ : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
      ∀ ρ₁, ρ₁ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
          (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N K (K - k) 0)) g.1) →
      ∀ x₁, x₁ = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
            (Sum.inl (⟨fun a ↦ e₁ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
              (α.1, f.1) a), f.2⟩, α.2.2.1) :
              LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
                LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)))
          (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
      ∀ X₁, X₁ = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
            ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
          (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₁ α.2)
            (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
          (Matrix.fromBlocks E₀ 0 0 E₁ * R₁.map (algebraMap ℝ ℂ) *
            (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) (x₁ α) (x₁ β) *
          MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₁ β.2)
            (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) →
      ∀ Q₂, Q₂ = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
        (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k →
      ∀ S₂, S₂ = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
        (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
        (levelAxialSlice ι κ L N₁ K o k 0) (fun j ↦ levelAxialSlice ι κ L N₁ K o k (j + 1)) k →
      ∀ R₂, R₂ = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
          (centredCurvatureBackground L N₁ K t₀ θ c₀ s) k 0 + S₂ᵀ * S₂) Q₂ᵀ (-Q₂) 0 →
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
      ∀ X₂, X₂ = (Matrix.of fun (α β : (ι → ZMod (towerSize L N₁ (K - k))) ×
            ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
          (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ α.2)
            (((L ^ k : ℕ) : ℤ) • fun a ↦ (α.1 a).valMinAbs))⁻¹ *
          (Matrix.fromBlocks F₀ 0 0 F₁ * R₂.map (algebraMap ℝ ℂ) *
            (Matrix.fromBlocks F₀ 0 0 F₁)ᴴ) (x₂ α) (x₂ β) *
          MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ β.2)
            (((L ^ k : ℕ) : ℤ) • fun a ↦ (β.1 a).valMinAbs)) →
      Finsupp.mapDomain (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
          (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₁ (u, i) (0, j)) =
        Finsupp.mapDomain (fun (u : ι → ZMod (towerSize L N₁ (K - k))) (a : ι) ↦ (u a).valMinAbs)
          (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₂ (u, i) (0, j)) := by
  have hev := eventually_fromBlocks_curvatureBackground_chart_eq_centred (L := L) (κ := κ) b τ hτ
    o N₁ K t₀ θ c₀ hk hN₁ hρ
  refine hev.mono fun s hs N _ hq hN Q₁ hQ₁ S₁ hS₁ R₁ hR₁ E₀ hE₀ E₁ hE₁ e₁ ρ₁ hρ₁ x₁ hx₁ X₁ hX₁
    Q₂ hQ₂ S₂ hS₂ R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ ↦ ?_
  have hq' : MagneticKernel.IsTorusQuantized (towerSize L N K)
      (-((d p₀.1 - d p₀.2) • (s • θ)).flip) :=
    (isTorusQuantized_smul_of_isLinkQuantizedAlong ht hq p₀.1 p₀.2).neg_flip
  have hinj : ∀ {M : ℕ}, Function.Injective (fun (u : ι → ZMod M) (a : ι) ↦ (u a).valMinAbs) := by
    intro M u u' hu
    exact funext fun a ↦ ZMod.valMinAbs_inj.1 (congrFun hu a)
  refine Finsupp.ext fun v ↦ ?_
  by_cases hv : ∀ a, |v a| ≤ 1
  · have hval : ∀ {M : ℕ}, 3 ≤ M → (fun a ↦ ((v a : ZMod M)).valMinAbs) = v := by
      intro M hM
      have : NeZero M := ⟨by omega⟩
      funext a
      have h1 := abs_le.1 (hv a)
      exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩
    have key : ∀ {M : ℕ}, 3 ≤ M → ∀ g : (ι → ZMod M) →₀ Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ,
        (Finsupp.mapDomain (fun (u : ι → ZMod M) (a : ι) ↦ (u a).valMinAbs) g) v =
          g (fun a ↦ (v a : ZMod M)) := by
      intro M hM g
      conv_lhs => rw [← hval hM]
      exact Finsupp.mapDomain_apply_of_injective hinj g _
    have hρ' : ∀ g, ρ₂ g = ρ₁ g := by
      intro g
      rw [hρ₁, hρ₂]
      rcases g with ⟨f | μ, p⟩
      · rfl
      · exact torusLift_levelEmbedN_zero_eq hk
    have h0 : (fun a ↦ ((0 : ι → ZMod (towerSize L N₁ (K - k))) a).valMinAbs) = 0 :=
      funext fun a ↦ by simp
    rw [key hN, key hN₁, Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_equivFunOnFinite_symm]
    ext i j
    rw [hX₁, hX₂]
    simp only [Matrix.of_apply]
    congr 1
    · congr 1
      · congr 1
        rw [hρ' i, hval hN₁]
        exact hq'.phase_eq rfl (toTorus_smul_torusLift_intCast hk v).symm
      · rw [fromBlocks_entries_mul_map_mul_conjTranspose_apply b R₁ E₀ hE₀ E₁ hE₁,
          fromBlocks_entries_mul_map_mul_conjTranspose_apply b R₂ F₀ hF₀ F₁ hF₁]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
        rcases i with ⟨g, p⟩
        rcases j with ⟨g', p'⟩
        have hR' := hs N hq hN Q₁ hQ₁ S₁ hS₁ R₁ hR₁ Q₂ hQ₂ S₂ hS₂ R₂ hR₂ e₁ e₂ v hv g g' c c'
        rcases g with f | μ <;> rcases g' with f' | μ' <;>
          simp only [hx₁, hx₂, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
            Matrix.map_apply] at hR' ⊢ <;> rw [hR']
    · rw [ZMod.torusLift_zero, h0, hρ' j]
  · have hb₁ := abs_le_one_of_mapDomain_valMinAbs_blockChart_ne_zero b hτ
      (curvatureBackground L N K t₀ θ c₀ s) o hk d θ s p₀
      Q₁ hQ₁ S₁ hS₁ R₁ hR₁ E₀ hE₀ E₁ hE₁ e₁ ρ₁ hρ₁ x₁ hx₁ X₁ hX₁ v
    have hb₂ := abs_le_one_of_mapDomain_valMinAbs_blockChart_mul_ne_zero b hτ
      (centredCurvatureBackground L N₁ K t₀ θ c₀ s) o hk Subtype.val
      Q₂ hQ₂ S₂ hS₂ R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ x₂ hx₂
      (fun α ↦ (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ α.2)
        (((L ^ k : ℕ) : ℤ) • fun a ↦ (α.1 a).valMinAbs))⁻¹)
      (fun β ↦ MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ β.2)
        (((L ^ k : ℕ) : ℤ) • fun a ↦ (β.1 a).valMinAbs)) X₂ hX₂ v
    rw [not_not.1 (mt hb₁ hv), not_not.1 (mt hb₂ hv)]

omit [Fintype ι] [LinearOrder ι] in
/-- **The phases of a charge form are analytic in the flux**: for a charge `q`, a form `θ` and
integral points `ρ`, `w`, the phase `e^{-i q s θ(w, ρ)}` of `-(q s θ).flip` is real analytic in `s`
(an exponential of a linear function). -/
theorem analyticAt_phase_neg_smul_smul_flip (q : ℝ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (ρ w : ι → ℤ) :
    AnalyticAt ℝ (fun s : ℝ ↦ MagneticKernel.phase (-(q • (s • θ)).flip) ρ w) 0 := by
  have hfun : (fun s : ℝ ↦ MagneticKernel.phase (-(q • (s • θ)).flip) ρ w) =
      Complex.exp ∘ fun s : ℝ ↦ (s : ℂ) * (((-(q * θ w ρ) : ℝ) : ℂ) * Complex.I) := by
    funext s
    simp only [Function.comp_apply, MagneticKernel.phase, AddMonoidHom.neg_apply,
      AddMonoidHom.flip_apply, AddMonoidHom.smul_apply, smul_eq_mul]
    congr 1
    push_cast
    ring
  rw [hfun]
  exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
    ((Complex.ofRealCLM.analyticAt 0).mul analyticAt_const)

/-- **The phased entries of the saddle matrix in the coordinates of the entries are analytic**:
for a family `R(s)` of real matrices on the coordinates of the levels `K`, `K - k` whose entries
are analytic in `s` at `0`, every entry of `E R(s) Eᴴ` between `x α` and `x β`, multiplied by the
inverse phase of `-(q s θ).flip` at `(ρ α, w α)` and by the phase at `(ρ β, w β)`, is analytic in
`s` at `0` (`fromBlocks_entries_mul_map_mul_conjTranspose_apply`: a finite sum with constant
coefficients; `analyticAt_phase_neg_smul_smul_flip`). -/
theorem analyticAt_phase_mul_fromBlocks_entries_of_analyticAt {n κ I : Type*} [Fintype κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {M K k : ℕ} [NeZero M]
    (R : ℝ → Matrix (levelCoordIndex ι κ L M (K - 0) ⊕ levelCoordIndex ι κ L M (K - k))
      (levelCoordIndex ι κ L M (K - 0) ⊕ levelCoordIndex ι κ L M (K - k)) ℝ)
    (hR : ∀ i j, AnalyticAt ℝ (fun s ↦ R s i j) 0) (q : ℝ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (ρ w : I → ι → ℤ)
    (x : I → LatticeLink (ι → ZMod (towerSize L M (K - 0))) ι × (n × n) ⊕
      LatticeLink (ι → ZMod (towerSize L M (K - k))) ι × (n × n)) :
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L M (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L M (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L M (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L M (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ α β, AnalyticAt ℝ (fun s ↦
      (MagneticKernel.phase (-(q • (s • θ)).flip) (ρ α) (w α))⁻¹ *
        (Matrix.fromBlocks E₀ 0 0 E₁ * (R s).map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁).conjTranspose) (x α) (x β) *
        MagneticKernel.phase (-(q • (s • θ)).flip) (ρ β) (w β)) 0 := by
  intro E₀ hE₀ E₁ hE₁ α β
  have hRc : ∀ i j, AnalyticAt ℝ (fun s ↦ (R s).map (algebraMap ℝ ℂ) i j) 0 := fun i j ↦
    ((Complex.ofRealCLM.analyticAt _).comp (hR i j)).congr
      (Eventually.of_forall fun s ↦ by simp [Matrix.map_apply])
  have hΞ : AnalyticAt ℝ (fun s ↦ (Matrix.fromBlocks E₀ 0 0 E₁ * (R s).map (algebraMap ℝ ℂ) *
      (Matrix.fromBlocks E₀ 0 0 E₁).conjTranspose) (x α) (x β)) 0 := by
    have key := fun s ↦ fromBlocks_entries_mul_map_mul_conjTranspose_apply b (R s) E₀ hE₀ E₁ hE₁
      (x α) (x β)
    refine AnalyticAt.congr ?_ (Eventually.of_forall fun s ↦ (key s).symm)
    exact Finset.analyticAt_fun_sum _ fun c _ ↦ Finset.analyticAt_fun_sum _ fun c' _ ↦
      (analyticAt_const.mul (hRc _ _)).mul analyticAt_const
  have hp := analyticAt_phase_neg_smul_smul_flip q θ (ρ α) (w α)
  refine ((hp.inv ?_).mul hΞ).mul (analyticAt_phase_neg_smul_smul_flip q θ (ρ β) (w β))
  rw [MagneticKernel.phase]
  exact Complex.exp_ne_zero _

open scoped _root_.Matrix Matrix.Norms.L2Operator NNReal in
/-- **The column of the centred frame has a twisted jet** (S15): for a cyclic `τ` and a fixed side
`N₁` with `3 ≤ L^{K-k} N₁`, the family `h(s)` of centred columns of the charge sector block of the
centred frame `W_s` on the side `N₁` (phases at the centred lifts, defined at every flux `s`) has,
after a rescaling `σ ↦ s₀ σ` of the flux, a twisted jet for every rate `ε`, with
`J = (h(0), s₀ h′(0), (s₀² / 2) h″(0))` (entrywise derivatives at `0`): the kernels vanish off the
unit box (`abs_le_one_of_mapDomain_valMinAbs_blockChart_mul_ne_zero`) and their entries there are
analytic at `0` (`analyticAt_fromBlocks_towerHessianMatrix_of_analyticAt` along
`centredCurvatureBackground`, `analyticAt_phase_mul_fromBlocks_entries_of_analyticAt`), so
`MagneticKernel.exists_hasTwistedJet_of_analyticAt` applies. For `t₀ = diag d` and
`2 (ρ_k + 1) < L^K N₁`, `h(s)` is the column `C(N, s)` of every side `N` with `3 ≤ L^{K-k} N` at the
fluxes near `0` quantized on its finest torus
(`eventually_mapDomain_valMinAbs_blockChart_curvatureBackground_eq_centred`). -/
theorem exists_hasTwistedJet_mapDomain_valMinAbs_blockChart_centred
    {κ n : Type*} [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (o : List ι) (N₁ K : ℕ) [NeZero N₁]
    (t₀ : selfAdjoint (Matrix n n ℂ)) (d : n → ℝ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c₀ : ι → ℝ)
    (p₀ : n × n) {k : ℕ} (hk : k ≤ K) (hN₁ : 3 ≤ towerSize L N₁ (K - k)) :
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
    ∃ s₀ > 0, ∀ ε : ℝ≥0, ∃ B, MagneticKernel.HasTwistedJet ε (fun σ ↦ ⇑(h (s₀ * σ)))
      ⟨⇑(h 0), fun v ↦ Matrix.of fun i j ↦ (s₀ : ℂ) * deriv (fun s ↦ h s v i j) 0,
        fun v ↦ Matrix.of fun i j ↦ ((s₀ ^ 2 / 2 : ℝ) : ℂ) *
          iteratedDeriv 2 (fun s ↦ h s v i j) 0⟩ B := by
  intro R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh
  have hinj : Function.Injective
      (fun (u : ι → ZMod (towerSize L N₁ (K - k))) (a : ι) ↦ (u a).valMinAbs) := by
    intro u u' hu
    exact funext fun a ↦ ZMod.valMinAbs_inj.1 (congrFun hu a)
  have hV : ∀ l, AnalyticAt ℝ
      (fun s ↦ (centredCurvatureBackground L N₁ K t₀ θ c₀ s l : Matrix n n ℂ)) 0 :=
    analyticAt_coe_centredCurvatureBackground t₀ θ c₀
  have hV0 := centredCurvatureBackground_zero (L := L) (N := N₁) (K := K) t₀ θ c₀
  have hR : ∀ i j, AnalyticAt ℝ (fun s ↦ R₂ s i j) 0 := fun i j ↦
    (analyticAt_fromBlocks_towerHessianMatrix_of_analyticAt b τ o hV hV0 hk i j).congr
      (Eventually.of_forall fun s ↦ (congrFun (congrFun (hR₂ s) i) j).symm)
  have hX : ∀ α β, AnalyticAt ℝ (fun s ↦ X₂ s α β) 0 := fun α β ↦
    (analyticAt_phase_mul_fromBlocks_entries_of_analyticAt b R₂ hR (d p₀.1 - d p₀.2) θ
      (fun α ↦ ρ₂ α.2) (fun α ↦ ((L ^ k : ℕ) : ℤ) • fun a ↦ (α.1 a).valMinAbs) x₂ F₀ hF₀ F₁ hF₁
      α β).congr (Eventually.of_forall fun s ↦ by
        beta_reduce
        rw [hX₂ s, Matrix.of_apply])
  have hF : ∀ s, ∀ v ∉ Fintype.piFinset (fun _ : ι ↦ Finset.Icc (-1 : ℤ) 1), ⇑(h s) v = 0 := by
    intro s v hv
    by_contra hne
    apply hv
    rw [Fintype.mem_piFinset]
    intro a
    rw [Finset.mem_Icc, ← abs_le]
    rw [hh s] at hne
    exact abs_le_one_of_mapDomain_valMinAbs_blockChart_mul_ne_zero b hτ
      (centredCurvatureBackground L N₁ K t₀ θ c₀ s) o hk Subtype.val _ rfl _ rfl (R₂ s) (hR₂ s)
      F₀ hF₀ F₁ hF₁ e₂ x₂ hx₂
      (fun α ↦ (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ α.2)
        (((L ^ k : ℕ) : ℤ) • fun a ↦ (α.1 a).valMinAbs))⁻¹)
      (fun β ↦ MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ β.2)
        (((L ^ k : ℕ) : ℤ) • fun a ↦ (β.1 a).valMinAbs)) (X₂ s) (hX₂ s) v hne a
  have ha : ∀ v ∈ Fintype.piFinset (fun _ : ι ↦ Finset.Icc (-1 : ℤ) 1), ∀ i j,
      AnalyticAt ℝ (fun s ↦ ⇑(h s) v i j) 0 := by
    intro v hv i j
    have hv' : ∀ a, |v a| ≤ 1 := fun a ↦ abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hv a))
    have hval : (fun a ↦ ((v a : ZMod (towerSize L N₁ (K - k)))).valMinAbs) = v := by
      funext a
      have h1 := abs_le.1 (hv' a)
      exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩
    refine (hX ((fun a ↦ (v a : ZMod (towerSize L N₁ (K - k)))), i) (0, j)).congr
      (Eventually.of_forall fun s ↦ ?_)
    have e : (Finsupp.mapDomain
        (fun (u : ι → ZMod (towerSize L N₁ (K - k))) (a : ι) ↦ (u a).valMinAbs)
        (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₂ s (u, i) (0, j))) v =
          Matrix.of fun i j ↦ X₂ s ((fun a ↦ (v a : ZMod (towerSize L N₁ (K - k)))), i) (0, j) := by
      conv_lhs => rw [← hval]
      exact Finsupp.mapDomain_apply_of_injective hinj _ _
    beta_reduce
    rw [hh s, e, Matrix.of_apply]
  exact MagneticKernel.exists_hasTwistedJet_of_analyticAt (h := fun s ↦ ⇑(h s)) hF ha

open scoped _root_.Matrix Matrix.Norms.L2Operator NNReal in
/-- **The column of the centred frame has a twisted jet whose order zero has the flat saddle
symbol**: for `τ = re tr`, a basis orthonormal for `τ`, an ordering `o` of the directions and
`w > 0`, in addition to `exists_hasTwistedJet_mapDomain_valMinAbs_blockChart_centred`, the order
zero `J.k₀ = h(0)` of the jet is the flat centred column on the side `N₁` (at `s = 0` the frame is
`1`, `centredCurvatureBackground_zero`, and the phases are `1`), so its symbol at every momentum is
the saddle matrix of `exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks`: the
hypotheses `hh` and `hJ` of
`MagneticKernel.HasTwistedJet.exists_isUnit_segment_one_of_reindex_eq_fromBlocks` hold together
for the frame column. -/
theorem exists_hasTwistedJet_mapDomain_valMinAbs_blockChart_centred_saddle
    {κ n : Type*} [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∀ x, τ x = (Matrix.trace x).re)
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (N₁ K : ℕ) [NeZero N₁]
    (t₀ : selfAdjoint (Matrix n n ℂ)) (d : n → ℝ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c₀ : ι → ℝ)
    (p₀ : n × n) {k : ℕ} (hk : k ≤ K) (hN₁ : 3 ≤ towerSize L N₁ (K - k)) {w : ℝ} (hw : 0 < w) :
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
    ∃ s₀ > 0, (∀ ε : ℝ≥0, ∃ B, MagneticKernel.HasTwistedJet ε (fun σ ↦ ⇑(h (s₀ * σ)))
      ⟨⇑(h 0), fun v ↦ Matrix.of fun i j ↦ (s₀ : ℂ) * deriv (fun s ↦ h s v i j) 0,
        fun v ↦ Matrix.of fun i j ↦ ((s₀ ^ 2 / 2 : ℝ) : ℂ) *
          iteratedDeriv 2 (fun s ↦ h s v i j) 0⟩ B) ∧
      ∀ ξ : ι → ℝ, ∃ (A : Matrix (((ι → ZMod (L ^ k)) × ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})
          (((ι → ZMod (L ^ k)) × ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)
        (M : Matrix (ι × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})
          (((ι → ZMod (L ^ k)) × ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)
        (Z : Matrix (ι × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})
          (ι × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ) (c : ℝ), 0 < c ∧
        Matrix.reindex (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _)
          (MagneticKernel.symbT ⇑(h 0) ξ) = Matrix.fromBlocks A Mᴴ (-M) 0 ∧
        (∀ v, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) ∧
        (∀ v, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ ((A + Mᴴ * Z * M) *ᵥ v)).re) ∧
        IsUnit (M * Mᴴ).det := by
  intro R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh
  have hτc : ∀ x y : Matrix n n ℂ, τ (x * y) = τ (y * x) := fun x y ↦ by
    rw [hτ, hτ, Matrix.trace_mul_comm]
  obtain ⟨s₀, hs₀, H⟩ := exists_hasTwistedJet_mapDomain_valMinAbs_blockChart_centred b hτc o N₁ K
    t₀ d θ c₀ p₀ hk hN₁ R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh
  refine ⟨s₀, hs₀, H, fun ξ ↦ ?_⟩
  have hW0 := centredCurvatureBackground_zero (L := L) (N := N₁) (K := K) t₀ θ c₀
  have hp : ∀ ρ v : ι → ℤ,
      MagneticKernel.phase (-((d p₀.1 - d p₀.2) • ((0 : ℝ) • θ)).flip) ρ v = 1 := by
    intro ρ v
    simp [MagneticKernel.phase, AddMonoidHom.flip_apply]
  exact exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks b hτ hb ho ho' d p₀
    hk hN₁ hw _ rfl _ rfl (R₂ 0) (by rw [hR₂ 0, hW0]) F₀ hF₀ F₁ hF₁ e₂ x₂ hx₂ (X₂ 0)
    (by
      rw [hX₂ 0]
      ext α β
      simp only [Matrix.of_apply, hp, inv_one, one_mul, mul_one]) (h 0) (hh 0) ξ

open scoped _root_.Matrix Matrix.Norms.L2Operator NNReal in
/-- **The scaled form, for every `τ = α re tr`, `α > 0`** (the print's `½ re tr`, YM4's Wilson
convention `1 - ½ Re tr U_p`): `exists_hasTwistedJet_mapDomain_valMinAbs_blockChart_centred_saddle`
with the saddle symbol of the order zero from
`exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks_of_smul_reTrace` (a basis
orthonormal for `τ`; the print-regime witness of the trace premises is
`half_reTrace_sqrt_two_smul_hermitianBasis`). All its hypotheses hold together at nonflat data at
`τ = ½ re tr` in `exists_diagonal_nonflat_hasTwistedJet_centred_column_eq_half_reTrace`. -/
theorem exists_hasTwistedJet_centred_column_saddle_of_smul_reTrace
    {κ n : Type*} [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∃ α > 0, ∀ x, τ x = α * (Matrix.trace x).re)
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (N₁ K : ℕ) [NeZero N₁]
    (t₀ : selfAdjoint (Matrix n n ℂ)) (d : n → ℝ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c₀ : ι → ℝ)
    (p₀ : n × n) {k : ℕ} (hk : k ≤ K) (hN₁ : 3 ≤ towerSize L N₁ (K - k)) {w : ℝ} (hw : 0 < w) :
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
    ∃ s₀ > 0, (∀ ε : ℝ≥0, ∃ B, MagneticKernel.HasTwistedJet ε (fun σ ↦ ⇑(h (s₀ * σ)))
      ⟨⇑(h 0), fun v ↦ Matrix.of fun i j ↦ (s₀ : ℂ) * deriv (fun s ↦ h s v i j) 0,
        fun v ↦ Matrix.of fun i j ↦ ((s₀ ^ 2 / 2 : ℝ) : ℂ) *
          iteratedDeriv 2 (fun s ↦ h s v i j) 0⟩ B) ∧
      ∀ ξ : ι → ℝ, ∃ (A : Matrix (((ι → ZMod (L ^ k)) × ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})
          (((ι → ZMod (L ^ k)) × ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)
        (M : Matrix (ι × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})
          (((ι → ZMod (L ^ k)) × ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)
        (Z : Matrix (ι × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})
          (ι × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ) (c : ℝ), 0 < c ∧
        Matrix.reindex (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _)
          (MagneticKernel.symbT ⇑(h 0) ξ) = Matrix.fromBlocks A Mᴴ (-M) 0 ∧
        (∀ v, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) ∧
        (∀ v, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ ((A + Mᴴ * Z * M) *ᵥ v)).re) ∧
        IsUnit (M * Mᴴ).det := by
  intro R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh
  have hτc : ∀ x y : Matrix n n ℂ, τ (x * y) = τ (y * x) := fun x y ↦ by
    obtain ⟨α, -, hα⟩ := hτ
    rw [hα, hα, Matrix.trace_mul_comm]
  obtain ⟨s₀, hs₀, H⟩ := exists_hasTwistedJet_mapDomain_valMinAbs_blockChart_centred b hτc o N₁ K
    t₀ d θ c₀ p₀ hk hN₁ R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh
  refine ⟨s₀, hs₀, H, fun ξ ↦ ?_⟩
  have hW0 := centredCurvatureBackground_zero (L := L) (N := N₁) (K := K) t₀ θ c₀
  have hp : ∀ ρ v : ι → ℤ,
      MagneticKernel.phase (-((d p₀.1 - d p₀.2) • ((0 : ℝ) • θ)).flip) ρ v = 1 := by
    intro ρ v
    simp [MagneticKernel.phase, AddMonoidHom.flip_apply]
  exact exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks_of_smul_reTrace b hτ
    hb ho ho' d p₀
    hk hN₁ hw _ rfl _ rfl (R₂ 0) (by rw [hR₂ 0, hW0]) F₀ hF₀ F₁ hF₁ e₂ x₂ hx₂ (X₂ 0)
    (by
      rw [hX₂ 0]
      ext α β
      simp only [Matrix.of_apply, hp, inv_one, one_mul, mul_one]) (h 0) (hh 0) ξ

open scoped _root_.Matrix Matrix.Norms.L2Operator NNReal in
/-- **Joint example of the column comparison and of the jet at nonflat data**: on
`Matrix (Fin 2) (Fin 2) ℂ` with `τ = re tr` and `Matrix.hermitianBasis` there are `t₀ = diag d`
with the charge `d 0 - d 1 = 2` such that, for every depth `K`, `k ≤ K`, the plane curvature
`θ = intPhase E_{μν}`, every twist `c₀`, every pair `p₀`, the ordering of the directions by `≤` and
every fixed side `N₁ ≥ 2 ⌈ρ_k⌉ + 3`, the column `h` of the centred frame on the side `N₁` has a
twisted jet whose order zero has the flat saddle symbol at every momentum
(`exists_hasTwistedJet_mapDomain_valMinAbs_blockChart_centred_saddle`, `w = 1`), and there is `N₀`
such that for every `N ≥ N₀` the background of curvature `s = 2π / (L^K N)` is nonflat, `s θ` is
link quantized on the side `N`, `3 ≤ L^{K-k} N`, and the centred column `C(N, s)` equals `h(s)`
(`eventually_mapDomain_valMinAbs_blockChart_curvatureBackground_eq_centred`; the neighbourhood of
`0` does not depend on `N`, and `2π / (L^K N) → 0`). Every premise of the two theorems is
discharged here; `N₀` is not explicit. -/
theorem exists_diagonal_nonflat_hasTwistedJet_centred_column_eq
    {ι : Type*} [Fintype ι] [LinearOrder ι] (L : ℕ) [NeZero L] {μ ν : ι} (hμν : μ < ν) :
    ∃ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧ d 0 - d 1 = 2 ∧
      ∀ (K : ℕ) {k : ℕ}, k ≤ K → ∀ θ, θ = MagneticKernel.intPhase (planeCurvature μ ν) →
      ∀ (c₀ : ι → ℝ) (p₀ : Fin 2 × Fin 2) (o : List ι), o = (Finset.univ : Finset ι).sort (· ≤ ·) →
      ∀ (N₁ : ℕ) [NeZero N₁], 2 * ⌈((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L *
          k) * (L : ℝ) ^ k⌉₊ + 3 ≤ N₁ →
      ∀ R₂ : ℝ → Matrix (levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - 0) ⊕ levelCoordIndex ι (Fin 2
          × Fin 2) L N₁ (K - k))
          (levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - 0) ⊕ levelCoordIndex ι (Fin 2 × Fin 2) L N₁
              (K - k)) ℝ,
        (∀ s, R₂ s = Matrix.fromBlocks (towerHessianMatrix Matrix.hermitianBasis (reTrace (Fin 2))
            Finset.univ
            (centredCurvatureBackground L N₁ K t₀ θ c₀ s) k 0 +
            (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - j))
              (gaussianStepMatrix Matrix.hermitianBasis (centredCurvatureBackground L N₁ K t₀ θ c₀
                  s))
              (levelAxialSlice ι (Fin 2 × Fin 2) L N₁ K o k 0) (fun j ↦ levelAxialSlice ι (Fin 2 ×
                  Fin 2) L N₁ K o k (j + 1))
              k)ᵀ *
            Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - j))
              (gaussianStepMatrix Matrix.hermitianBasis (centredCurvatureBackground L N₁ K t₀ θ c₀
                  s))
              (levelAxialSlice ι (Fin 2 × Fin 2) L N₁ K o k 0) (fun j ↦ levelAxialSlice ι (Fin 2 ×
                  Fin 2) L N₁ K o k (j + 1)) k)
          (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - j))
            (gaussianStepMatrix Matrix.hermitianBasis (centredCurvatureBackground L N₁ K t₀ θ c₀
                s)) k)ᵀ
          (-Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - j))
            (gaussianStepMatrix Matrix.hermitianBasis (centredCurvatureBackground L N₁ K t₀ θ c₀
                s)) k) 0) →
      ∀ F₀, F₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (Fin 2 ×
          Fin 2))
        (y : levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - 0)) ↦
        if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else
            0) →
      ∀ F₁, F₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (Fin 2 ×
          Fin 2))
        (y : levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - k)) ↦
        if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else
            0) →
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
            ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d
                p₀.2}))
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
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d
              p₀.2}) ℂ,
        (∀ s, h s = Finsupp.mapDomain
          (fun (u : ι → ZMod (towerSize L N₁ (K - k))) (a : ι) ↦ (u a).valMinAbs)
          (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₂ s (u, i) (0, j))) →
      (      ∃ s₀ > 0, (∀ ε : ℝ≥0, ∃ B, MagneticKernel.HasTwistedJet ε (fun σ ↦ ⇑(h (s₀ * σ)))
        ⟨⇑(h 0), fun v ↦ Matrix.of fun i j ↦ (s₀ : ℂ) * deriv (fun s ↦ h s v i j) 0,
          fun v ↦ Matrix.of fun i j ↦ ((s₀ ^ 2 / 2 : ℝ) : ℂ) *
            iteratedDeriv 2 (fun s ↦ h s v i j) 0⟩ B) ∧
        ∀ ξ : ι → ℝ, ∃ (A : Matrix (((ι → ZMod (L ^ k)) × ι) ×
            {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2})
            (((ι → ZMod (L ^ k)) × ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)
          (M : Matrix (ι × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2})
            (((ι → ZMod (L ^ k)) × ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)
          (Z : Matrix (ι × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2})
            (ι × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ) (c : ℝ), 0 < c ∧
          Matrix.reindex (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _)
            (MagneticKernel.symbT ⇑(h 0) ξ) = Matrix.fromBlocks A Mᴴ (-M) 0 ∧
          (∀ v, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) ∧
          (∀ v, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ ((A + Mᴴ * Z * M) *ᵥ v)).re) ∧
          IsUnit (M * Mᴴ).det) ∧
      ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ s : ℝ, s = 2 * Real.pi / (towerSize L N K : ℝ) →
        plaquetteHolonomy (Pi.single · 1) (curvatureBackground L N K t₀ θ c₀ s)
          ⟨0, μ, ν, hμν⟩ ≠ 1 ∧
        IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ ∧ 3 ≤ towerSize L N (K - k) ∧
          ∀ Q₁, Q₁ = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K
              - j))
            (gaussianStepMatrix Matrix.hermitianBasis (curvatureBackground L N K t₀ θ c₀ s)) k →
          ∀ S₁, S₁ = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K - j))
            (gaussianStepMatrix Matrix.hermitianBasis (curvatureBackground L N K t₀ θ c₀ s))
            (levelAxialSlice ι (Fin 2 × Fin 2) L N K o k 0) (fun j ↦ levelAxialSlice ι (Fin 2 ×
                Fin 2) L N K o k (j + 1)) k →
          ∀ R₁, R₁ = Matrix.fromBlocks (towerHessianMatrix Matrix.hermitianBasis (reTrace (Fin 2))
              Finset.univ
              (curvatureBackground L N K t₀ θ c₀ s) k 0 + S₁ᵀ * S₁) Q₁ᵀ (-Q₁) 0 →
          ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2
              × Fin 2))
            (y : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - 0)) ↦
            if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2
                else 0) →
          ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2
              × Fin 2))
            (y : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - k)) ↦
            if x.1 = y.1 then (Matrix.hermitianBasis y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2
                else 0) →
          ∀ e₁ : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
          ∀ ρ₁, ρ₁ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
              {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
            Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
              (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N K (K - k) 0)) g.1) →
          ∀ x₁, x₁ = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
              {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
            Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
                (Sum.inl (⟨fun a ↦ e₁ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
                  (α.1, f.1) a), f.2⟩, α.2.2.1) :
                  LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ⊕
                    LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2)))
              (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
          ∀ X₁, X₁ = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
                ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d
                    p₀.2})) ↦
              (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₁ α.2)
                (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
              (Matrix.fromBlocks E₀ 0 0 E₁ * R₁.map (algebraMap ℝ ℂ) *
                (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) (x₁ α) (x₁ β) *
              MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₁ β.2)
                (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) →
        Finsupp.mapDomain (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
          (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₁ (u, i) (0, j)) = h s := by
  obtain ⟨t₀, d, ht, hd, hcyc, horth, hW⟩ :=
    exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground (ι := ι) L hμν
  refine ⟨t₀, d, ht, hd, fun K k hk θ hθ c₀ p₀ o ho N₁ _ hN₁ R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂
    X₂ hX₂ h hh ↦ ?_⟩
  have hle : ∀ (M j : ℕ), M ≤ towerSize L M j := fun M j ↦ by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left M (pow_pos (NeZero.pos L) j)
  have h3 : 3 ≤ towerSize L N₁ (K - k) := (by omega : 3 ≤ N₁).trans (hle N₁ (K - k))
  have hc := Nat.le_ceil (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) * (L :
      ℝ) ^ k)
  have hN₁r : ((2 * ⌈((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) * (L : ℝ) ^
      k⌉₊ + 3 : ℕ) : ℝ) ≤ (towerSize L N₁ K : ℝ) := by
    exact_mod_cast hN₁.trans (hle N₁ K)
  have hρ : 2 * (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) * (L : ℝ) ^ k +
      1) < (towerSize L N₁ K : ℝ) := by
    push_cast at hN₁r
    linarith
  have hnd : o.Nodup := by
    rw [ho]
    exact Finset.sort_nodup _ _
  have hall : ∀ a, a ∈ o := fun a ↦ by
    rw [ho]
    exact (Finset.mem_sort _).2 (Finset.mem_univ a)
  have : Nonempty ι := ⟨μ⟩
  have hev := eventually_mapDomain_valMinAbs_blockChart_curvatureBackground_eq_centred (L := L)
    (κ := Fin 2 × Fin 2) Matrix.hermitianBasis hcyc o N₁ K ht θ c₀ p₀ hk h3 hρ
  have hT : Tendsto (fun N : ℕ ↦ 2 * Real.pi / (towerSize L N K : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp
      (tendsto_atTop_mono (fun N ↦ hle N K) tendsto_id)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hT.eventually hev)
  refine ⟨exists_hasTwistedJet_mapDomain_valMinAbs_blockChart_centred_saddle Matrix.hermitianBasis
    reTrace_apply horth hnd hall N₁ K t₀ d θ c₀ p₀ hk h3 one_pos R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂
    hx₂ X₂ hX₂ h hh, max N₂ (max 3 (2 * stepFrameRadius ι L +
    ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / 1⌉₊ + 2)), fun N _ hN s hs ↦ ?_⟩
  have hw := hW one_pos K N (le_of_max_le_right (le_of_max_le_right hN))
  have h3N : 3 ≤ towerSize L N (K - k) :=
    (le_of_max_le_left (le_of_max_le_right hN)).trans (hle N (K - k))
  subst hθ hs
  refine ⟨hw.2 c₀, hw.1, h3N, fun Q₁ hQ₁ S₁ hS₁ R₁ hR₁ E₀ hE₀ E₁ hE₁ e₁ ρ₁ hρ₁ x₁ hx₁ X₁ hX₁ ↦ ?_⟩
  rw [hh]
  exact hN₂ N (le_of_max_le_left hN) N hw.1 h3N Q₁ hQ₁ S₁ hS₁ R₁ hR₁ E₀ hE₀ E₁ hE₁ e₁ ρ₁ hρ₁ x₁
    hx₁ X₁ hX₁ _ rfl _ rfl (R₂ _) (hR₂ _) F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ (X₂ _) (hX₂ _)


open scoped _root_.Matrix Matrix.Norms.L2Operator NNReal in
/-- **Joint example of the scaled form at `τ = ½ re tr` on `U(2)`** (the print's group is `SU(2)`,
see `TowerCentralSplit`): as
`exists_diagonal_nonflat_hasTwistedJet_centred_column_eq`, on `Matrix (Fin 2) (Fin 2) ℂ` with
`τ = ½ re tr` (YM4's Wilson convention `1 - ½ Re tr U_p`) and the basis `√2 · hermitianBasis`,
orthonormal for it (`half_reTrace_sqrt_two_smul_hermitianBasis`): for `t₀ = diag d` with the charge
`d 0 - d 1 = 2`, every depth `K`, `k ≤ K`, the plane curvature, every twist `c₀`, every pair `p₀`,
the ordering by `≤` and every fixed side `N₁ ≥ 2 ⌈ρ_k⌉ + 3`, the column `h` of the centred frame
has a twisted jet whose order zero has the flat saddle symbol at every momentum
(`exists_hasTwistedJet_centred_column_saddle_of_smul_reTrace`, `w = 1`), and there is `N₀` such
that for every `N ≥ N₀` the background of curvature `s = 2π / (L^K N)` is nonflat, `s θ` is link
quantized on the side `N`, `3 ≤ L^{K-k} N`, and `C(N, s) = h(s)`
(`eventually_mapDomain_valMinAbs_blockChart_curvatureBackground_eq_centred`). Every hypothesis of
the two statements holds here at the same data; `N₀` is not explicit. -/
theorem exists_diagonal_nonflat_hasTwistedJet_centred_column_eq_half_reTrace
    {ι : Type*} [Fintype ι] [LinearOrder ι] (L : ℕ) [NeZero L] {μ ν : ι} (hμν : μ < ν) :
    ∃ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧ d 0 - d 1 = 2 ∧
      ∀ b : Module.Basis (Fin 2 × Fin 2) ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      b = Matrix.hermitianBasis.isUnitSMul (fun _ ↦ (Real.sqrt_pos.2 two_pos).ne'.isUnit) →
      ∀ τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ, τ = (1 / 2 : ℝ) • reTrace (Fin 2) →
      ∀ (K : ℕ) {k : ℕ}, k ≤ K → ∀ θ, θ = MagneticKernel.intPhase (planeCurvature μ ν) →
      ∀ (c₀ : ι → ℝ) (p₀ : Fin 2 × Fin 2) (o : List ι), o = (Finset.univ : Finset ι).sort (· ≤ ·) →
      ∀ (N₁ : ℕ) [NeZero N₁], 2 * ⌈((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L *
          k) * (L : ℝ) ^ k⌉₊ + 3 ≤ N₁ →
      ∀ R₂ : ℝ → Matrix (levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - 0) ⊕ levelCoordIndex ι (Fin 2
          × Fin 2) L N₁ (K - k))
          (levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - 0) ⊕ levelCoordIndex ι (Fin 2 × Fin 2) L N₁
              (K - k)) ℝ,
        (∀ s, R₂ s = Matrix.fromBlocks (towerHessianMatrix b (τ)
            Finset.univ
            (centredCurvatureBackground L N₁ K t₀ θ c₀ s) k 0 +
            (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - j))
              (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀
                  s))
              (levelAxialSlice ι (Fin 2 × Fin 2) L N₁ K o k 0) (fun j ↦ levelAxialSlice ι (Fin 2 ×
                  Fin 2) L N₁ K o k (j + 1))
              k)ᵀ *
            Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - j))
              (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀
                  s))
              (levelAxialSlice ι (Fin 2 × Fin 2) L N₁ K o k 0) (fun j ↦ levelAxialSlice ι (Fin 2 ×
                  Fin 2) L N₁ K o k (j + 1)) k)
          (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀
                s)) k)ᵀ
          (-Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀
                s)) k) 0) →
      ∀ F₀, F₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (Fin 2 ×
          Fin 2))
        (y : levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - 0)) ↦
        if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else
            0) →
      ∀ F₁, F₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (Fin 2 ×
          Fin 2))
        (y : levelCoordIndex ι (Fin 2 × Fin 2) L N₁ (K - k)) ↦
        if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else
            0) →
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
            ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d
                p₀.2}))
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
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d
              p₀.2}) ℂ,
        (∀ s, h s = Finsupp.mapDomain
          (fun (u : ι → ZMod (towerSize L N₁ (K - k))) (a : ι) ↦ (u a).valMinAbs)
          (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₂ s (u, i) (0, j))) →
      (      ∃ s₀ > 0, (∀ ε : ℝ≥0, ∃ B, MagneticKernel.HasTwistedJet ε (fun σ ↦ ⇑(h (s₀ * σ)))
        ⟨⇑(h 0), fun v ↦ Matrix.of fun i j ↦ (s₀ : ℂ) * deriv (fun s ↦ h s v i j) 0,
          fun v ↦ Matrix.of fun i j ↦ ((s₀ ^ 2 / 2 : ℝ) : ℂ) *
            iteratedDeriv 2 (fun s ↦ h s v i j) 0⟩ B) ∧
        ∀ ξ : ι → ℝ, ∃ (A : Matrix (((ι → ZMod (L ^ k)) × ι) ×
            {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2})
            (((ι → ZMod (L ^ k)) × ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)
          (M : Matrix (ι × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2})
            (((ι → ZMod (L ^ k)) × ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)
          (Z : Matrix (ι × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2})
            (ι × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ) (c : ℝ), 0 < c ∧
          Matrix.reindex (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _)
            (MagneticKernel.symbT ⇑(h 0) ξ) = Matrix.fromBlocks A Mᴴ (-M) 0 ∧
          (∀ v, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) ∧
          (∀ v, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ ((A + Mᴴ * Z * M) *ᵥ v)).re) ∧
          IsUnit (M * Mᴴ).det) ∧
      ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ s : ℝ, s = 2 * Real.pi / (towerSize L N K : ℝ) →
        plaquetteHolonomy (Pi.single · 1) (curvatureBackground L N K t₀ θ c₀ s)
          ⟨0, μ, ν, hμν⟩ ≠ 1 ∧
        IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ ∧ 3 ≤ towerSize L N (K - k) ∧
          ∀ Q₁, Q₁ = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K
              - j))
            (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s)) k →
          ∀ S₁, S₁ = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Fin 2 × Fin 2) L N (K - j))
            (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s))
            (levelAxialSlice ι (Fin 2 × Fin 2) L N K o k 0) (fun j ↦ levelAxialSlice ι (Fin 2 ×
                Fin 2) L N K o k (j + 1)) k →
          ∀ R₁, R₁ = Matrix.fromBlocks (towerHessianMatrix b (τ)
              Finset.univ
              (curvatureBackground L N K t₀ θ c₀ s) k 0 + S₁ᵀ * S₁) Q₁ᵀ (-Q₁) 0 →
          ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2
              × Fin 2))
            (y : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - 0)) ↦
            if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2
                else 0) →
          ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2
              × Fin 2))
            (y : levelCoordIndex ι (Fin 2 × Fin 2) L N (K - k)) ↦
            if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2
                else 0) →
          ∀ e₁ : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
          ∀ ρ₁, ρ₁ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
              {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
            Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
              (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N K (K - k) 0)) g.1) →
          ∀ x₁, x₁ = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
              {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
            Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
                (Sum.inl (⟨fun a ↦ e₁ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
                  (α.1, f.1) a), f.2⟩, α.2.2.1) :
                  LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ⊕
                    LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2)))
              (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
          ∀ X₁, X₁ = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
                ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d
                    p₀.2})) ↦
              (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₁ α.2)
                (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
              (Matrix.fromBlocks E₀ 0 0 E₁ * R₁.map (algebraMap ℝ ℂ) *
                (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) (x₁ α) (x₁ β) *
              MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₁ β.2)
                (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) →
        Finsupp.mapDomain (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
          (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₁ (u, i) (0, j)) = h s := by
  obtain ⟨t₀, d, ht, hd, hcyc, horth, hW⟩ :=
    exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground (ι := ι) L hμν
  refine ⟨t₀, d, ht, hd, fun b hb τ hτ K k hk θ hθ c₀ p₀ o ho N₁ _ hN₁ R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂
    hρ₂ x₂ hx₂ X₂ hX₂ h hh ↦ ?_⟩
  have hτ1 : ∃ α > 0, ∀ x, τ x = α * (Matrix.trace x).re := by
    subst hτ
    exact (half_reTrace_sqrt_two_smul_hermitianBasis (Fin 2)).1
  have hb1 : ∀ a a', τ ((b a : Matrix (Fin 2) (Fin 2) ℂ) * b a') = if a = a' then 1 else 0 := by
    subst hb hτ
    exact (half_reTrace_sqrt_two_smul_hermitianBasis (Fin 2)).2
  have hcyc' : ∀ x y : Matrix (Fin 2) (Fin 2) ℂ, τ (x * y) = τ (y * x) := fun x y ↦ by
    obtain ⟨α, -, hα⟩ := hτ1
    rw [hα, hα, Matrix.trace_mul_comm]
  have hle : ∀ (M j : ℕ), M ≤ towerSize L M j := fun M j ↦ by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left M (pow_pos (NeZero.pos L) j)
  have h3 : 3 ≤ towerSize L N₁ (K - k) := (by omega : 3 ≤ N₁).trans (hle N₁ (K - k))
  have hc := Nat.le_ceil (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) * (L :
      ℝ) ^ k)
  have hN₁r : ((2 * ⌈((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) * (L : ℝ) ^
      k⌉₊ + 3 : ℕ) : ℝ) ≤ (towerSize L N₁ K : ℝ) := by
    exact_mod_cast hN₁.trans (hle N₁ K)
  have hρ : 2 * (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) * (L : ℝ) ^ k +
      1) < (towerSize L N₁ K : ℝ) := by
    push_cast at hN₁r
    linarith
  have hnd : o.Nodup := by
    rw [ho]
    exact Finset.sort_nodup _ _
  have hall : ∀ a, a ∈ o := fun a ↦ by
    rw [ho]
    exact (Finset.mem_sort _).2 (Finset.mem_univ a)
  have : Nonempty ι := ⟨μ⟩
  have hev := eventually_mapDomain_valMinAbs_blockChart_curvatureBackground_eq_centred (L := L)
    (κ := Fin 2 × Fin 2) b hcyc' o N₁ K ht θ c₀ p₀ hk h3 hρ
  have hT : Tendsto (fun N : ℕ ↦ 2 * Real.pi / (towerSize L N K : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp
      (tendsto_atTop_mono (fun N ↦ hle N K) tendsto_id)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hT.eventually hev)
  refine ⟨exists_hasTwistedJet_centred_column_saddle_of_smul_reTrace b
    hτ1 hb1 hnd hall N₁ K t₀ d θ c₀ p₀ hk h3 one_pos R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂
    hx₂ X₂ hX₂ h hh, max N₂ (max 3 (2 * stepFrameRadius ι L +
    ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / 1⌉₊ + 2)), fun N _ hN s hs ↦ ?_⟩
  have hw := hW one_pos K N (le_of_max_le_right (le_of_max_le_right hN))
  have h3N : 3 ≤ towerSize L N (K - k) :=
    (le_of_max_le_left (le_of_max_le_right hN)).trans (hle N (K - k))
  subst hθ hs
  refine ⟨hw.2 c₀, hw.1, h3N, fun Q₁ hQ₁ S₁ hS₁ R₁ hR₁ E₀ hE₀ E₁ hE₁ e₁ ρ₁ hρ₁ x₁ hx₁ X₁ hX₁ ↦ ?_⟩
  rw [hh]
  exact hN₂ N (le_of_max_le_left hN) N hw.1 h3N Q₁ hQ₁ S₁ hS₁ R₁ hR₁ E₀ hE₀ E₁ hE₁ e₁ ρ₁ hρ₁ x₁
    hx₁ X₁ hX₁ _ rfl _ rfl (R₂ _) (hR₂ _) F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ (X₂ _) (hX₂ _)

end LatticeGauge

/-- info:
'LatticeGauge.val_levelEmbedN_zero_lt' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.val_levelEmbedN_zero_lt

/-- info:
'LatticeGauge.torusLift_levelEmbedN_zero_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusLift_levelEmbedN_zero_eq

/-- info:
'LatticeGauge.toTorus_smul_torusLift_intCast' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toTorus_smul_torusLift_intCast

/-- info:
'LatticeGauge.abs_le_one_of_mapDomain_valMinAbs_blockChart_mul_ne_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.abs_le_one_of_mapDomain_valMinAbs_blockChart_mul_ne_zero

/-- info:
'LatticeGauge.eventually_mapDomain_valMinAbs_blockChart_curvatureBackground_eq_centred' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventually_mapDomain_valMinAbs_blockChart_curvatureBackground_eq_centred

/-- info:
'LatticeGauge.analyticAt_phase_neg_smul_smul_flip' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_phase_neg_smul_smul_flip

/-- info:
'LatticeGauge.analyticAt_phase_mul_fromBlocks_entries_of_analyticAt' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_phase_mul_fromBlocks_entries_of_analyticAt

/-- info:
'LatticeGauge.exists_hasTwistedJet_mapDomain_valMinAbs_blockChart_centred' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_hasTwistedJet_mapDomain_valMinAbs_blockChart_centred

/-- info:
'LatticeGauge.exists_hasTwistedJet_mapDomain_valMinAbs_blockChart_centred_saddle' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_hasTwistedJet_mapDomain_valMinAbs_blockChart_centred_saddle

/-- info:
'LatticeGauge.exists_diagonal_nonflat_hasTwistedJet_centred_column_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_diagonal_nonflat_hasTwistedJet_centred_column_eq

/-- info:
'LatticeGauge.exists_hasTwistedJet_centred_column_saddle_of_smul_reTrace' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_hasTwistedJet_centred_column_saddle_of_smul_reTrace

/-- info:
'LatticeGauge.exists_diagonal_nonflat_hasTwistedJet_centred_column_eq_half_reTrace' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_diagonal_nonflat_hasTwistedJet_centred_column_eq_half_reTrace
