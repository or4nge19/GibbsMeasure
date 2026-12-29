/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameEndpoint
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormSecondDifferenceEndpoint

/-!
# The second covariant differences of the `1`-form Green operator for uniformly averaging frames

AGAINST THE PRINT'S SETTING, FIRST: T. Bałaban, CMP 99 (1985), 389, Theorem 3.3 (p. 399) states
(3.42)–(3.47) for `G = Δ_a⁻¹` on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`; here the domain
is the torus `(ℤ/L^K N)^ι` of the frame, the background enters through its plaquettes only (in the
place of (3.35)), and the part `Δ' - Δ'_π` of the print's operator is a Hermitian binder `E` whose
block Schur bound is a premise. Entries 4 and 6 of (3.46) (printed in `L²` norms, p. 398: the second
covariant differences `‖h ∇_U ∇_U G(U) λ‖` and `‖h G(U) ∇_U⋆ ∇_U⋆ λ‖`, with no power of the scale)
are proved here for the operator of record of a uniformly averaging frame family
(`IsUniformAveragingFrame`), as reductions by setting only, GENERIC in the matrix `Q` of the
averages of the `1`-forms under the same two premises as the entries 2, 3, 5
(`IsUniformAveragingFrame.exists_endpoints_inv_oneFormOperator_add_le`):

* `IsUniformAveragingFrame.exists_secondDiff_inv_oneFormOperator_add_le` (REDUCTION; the premises
  on `Q` named first: the line-mass bound `𝒩_ν(S Qᴴ W Q S) ≤ m_Q` and the lower bound `K₃` of the
  operator of record with that `Q`): the two entries, the frame's constants chosen first, the
  conjugation budget at the rate `t₀ + log L / (ϱ - 1)` (Lemma 2.1 of T. Bałaban, CMP 96 (1984),
  through the weight `a - ψ`, `abs_sub_logScaleWeight_sub_le_and_exp_le`; regime-dependent: it
  needs `ϱ` large against the other constants).
* `IsUniformAveragingFrame.exists_secondDiff_inv_oneFormOperator_add_le_of_plaquette`: the instance
  at the covariant line sums `levelLineSumMatrix` (ANOTHER OBJECT than the print's `Q_j(U)`), both
  premises discharged (`blockSchurNorm_scale_lineMass_scale_le` and
  `IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator`, `K₃ = 2 K₀`).
* `conjugationBudget_le_of_le`, `conjugationBudget_le_of_one_add_le`, `conjugationBudget_rate_pos`:
  the conjugation budget at the rate `t₀ + log L / (ϱ - 1)` is met for `0 ≤ t₀ ≤ s_B / 2` and
  `ϱ ≥ 1 + 2 log L / s_B`, `s_B > 0` explicit in the other constants (the regime of the leaf).
-/

@[expose] public section

open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

attribute [local instance] instDecidableEqLevelBondRows

/-- **The second covariant differences of the `1`-form Green operator for every uniformly averaging
frame family, GENERIC in the matrix of the `1`-form averages** (REDUCTION; the premises on `Q`,
named first, are the line-mass bound `𝒩_ν(S Qᴴ W Q S) ≤ m_Q` and the lower bound `∑ ℓ⁻² ‖v‖² ≤ K₃ Re
⟨v, (G⁻¹ + E) v⟩` of the operator of record with that `Q`; AGAINST THE PRINT, FIRST: the print's
operator is on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`, T. Bałaban, CMP 99 (1985), 389, p.
417, here the torus; the part `E` (the print's `Δ' - Δ'_π`) is a binder whose block Schur bound
`𝒩_ν(S E S) ≤ e₀` is a premise; the plaquettes only, in the place of (3.35); a reduction BY SETTING
ONLY of entries 4 and 6 of (3.46), printed in `L²` norms, p. 398, Theorem 3.3, p. 399, with the
weight `e^{-t₀ D}`): the constants `c_g, c_K, λ, λ_K, ϱK, εK` of
`IsUniformAveragingFrame.exists_blockSchurNorm_landauProjection_le` are chosen from the frame's
data, `Cρ`, `L` and `a`, before `ν, ϱ`, the constants `K₃, m_Q, e₀, t₀`, the volume, the depth, the
domains, the field, `E` and `Q`; then for every field whose plaquettes are within `ε ℓ(p)⁻²` of `1`
(read through `φ`), every `E` with `𝒩_ν(S E S) ≤ e₀`, every `Q` with the two premises and every `t₀
≥ 0` with the conjugation budget at the rate `s = t₀ + log L / (ϱ - 1)`, `2 d e s² + 4 d L² Cρ ε s +
s c_ν m₀ ≤ K₃⁻¹ / 4`, `s ≤ 1/2`, `s ≤ ν/2` (`m₀ = m_Q + p₀ + e₀`), the inverse of `G⁻¹ + E` (the
`1`-form operator of the kernel of the frame, the averages `Q`, at `ρ ∘ φ ∘ U`, on `BondOn univ κ`)
satisfies, with the componentwise second covariant differences `N = (∇_μ ∇_ρ ·_ν)` read on `BondOn
univ κ`: `|⟨J, N (G⁻¹ + E)⁻¹ f⟩| ≤ √B e^{-D₀} ‖J‖ ‖f‖` and, for `E` Hermitian, `|⟨g, (G⁻¹ + E)⁻¹ Nᴴ
J⟩| ≤ √B e^{-D₀} ‖g‖ ‖J‖`, the sources `f`, `g` supported (at the base sites) in `F` and `t₀ ·
dist(·, F) ≥ D₀` on the support of `J`; `B` explicit in `A₁ = (4/3) L K₃`, `A₂² = b² · 2 (1 + η²)
(4/3)² L² K₃` and `A₃ = (1 + s c_ν) m₀ (4/3) L K₃`, the constants of the target splits
`target_splits_of_oneFormLaplacian_add_mulVec_eq` at `γ = K₃⁻¹`, `κ₀ = Cρ ε`
(`norm_star_dotProduct_covariantStep_mul_inv_submatrix_le_of_plaquette`,
`norm_star_dotProduct_inv_submatrix_conjTranspose_covariantStep_le` at one geometry with the mass
part `M = Qᴴ W Q - X (1 - R) Xᴴ + E`, `submatrix_oneFormLaplacian_add_oneFormMass_eq`,
`blockSchurNorm_scale_oneFormMass_le_of_lineMass_le`). The invertibility `IsUnit T` of the operator
is exported (ruling 748, F2). -/
theorem IsUniformAveragingFrame.exists_secondDiff_inv_oneFormOperator_add_le [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ c_g c_K lam lamK ϱK εK : ℝ, 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N →
      ∀ ϱ : ℝ, ϱK ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      ∀ K₃ mQ e₀ t₀ : ℝ, 0 < K₃ → 0 ≤ t₀ → t₀ + Real.log L / (ϱ - 1) ≤ 1 / 2 →
      t₀ + Real.log L / (ϱ - 1) ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * (t₀ + Real.log L / (ϱ - 1)) ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * (t₀ + Real.log L / (ϱ - 1)) +
          (t₀ + Real.log L / (ϱ - 1)) *
            (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (mQ + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
      ∀ E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      ∀ Qd : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) *
            (Qdᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
                ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Qd) *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ mQ →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)
      (∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q
            Qd a + E.submatrix Subtype.val Subtype.val) *ᵥ v))) →
      let m₀ : ℝ := mQ + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) + e₀
      let A₁ : ℝ := 4 / 3 * L / K₃⁻¹
      let A₂ : ℝ := √((1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε)) / K₃⁻¹) *
          (2 * (1 + (2 * √(Fintype.card ι) * (t₀ + Real.log L / (ϱ - 1)) /
            (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε)) / K₃⁻¹) * √(K₃⁻¹))) ^ 2) *
            ((4 / 3) ^ 2 * ((L : ℝ) ^ 2 / K₃⁻¹))))
      let A₃ : ℝ := (1 + (t₀ + Real.log L / (ϱ - 1)) *
          (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))) * m₀ *
            (4 / 3 * L / K₃⁻¹)
      let Bc : ℝ := 2 * (1 + 4 * t₀ / 2 * Fintype.card ι) * (3 * (1 + A₃ ^ 2 +
          (Fintype.card ι : ℝ) ^ 2 * ((Cρ * ε) ^ 2 * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 4) *
            A₁ ^ 2)) +
        2 * (4 * t₀ / 2 + (4 * t₀ * L) ^ 2 * Fintype.card ι +
            (4 * t₀ * (Cρ * ε) + Cρ * ε + Cρ * ε * Real.exp (2 * t₀) ^ 2) * (L : ℝ) ^ 2 *
              Fintype.card ι / 2) * A₂ ^ 2 +
        2 * (((Cρ * ε) ^ 2 + 4 * t₀ * (Cρ * ε) / 2) * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 8 *
          Fintype.card ι ^ 2) * A₁ ^ 2
      let Nd := of fun (r : ι × ((ι × ι) × ((ι → ZMod (towerSize L N K)) × κ)))
          (b : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
        if r.1 = b.1.2 then
          (covariantStep (Pi.single · 1) (fun l ↦ ρ (φ (U l))) r.2.1.1 *
            covariantStep (Pi.single · 1) (fun l ↦ ρ (φ (U l))) r.2.1.2) r.2.2 (b.1.1, b.2)
        else 0
      let Ndv := Nd.submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
          ((ι → ZMod (towerSize L N K)) × ι) × κ)
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q Qd a +
        E.submatrix Subtype.val Subtype.val
      IsUnit T ∧
      (∀ (Fs : Finset (ι → ZMod (towerSize L N K))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ)
          (J : ι × ((ι × ι) × ((ι → ZMod (towerSize L N K)) × κ)) → ℂ),
        (∀ i, f i ≠ 0 → i.1.1.1 ∈ Fs) →
        (∀ r, J r ≠ 0 → D₀ ≤ t₀ * infLayerDist L k Ω Fs hFs r.2.2.1) →
        ‖star J ⬝ᵥ (Ndv *ᵥ (T⁻¹ *ᵥ f))‖ ≤ √Bc * Real.exp (-D₀) *
          (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, ‖f i‖ ^ 2))) ∧
      (E.IsHermitian → ∀ (Fs : Finset (ι → ZMod (towerSize L N K))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (g : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ)
          (J : ι × ((ι × ι) × ((ι → ZMod (towerSize L N K)) × κ)) → ℂ),
        (∀ i, g i ≠ 0 → i.1.1.1 ∈ Fs) →
        (∀ r, J r ≠ 0 → D₀ ≤ t₀ * infLayerDist L k Ω Fs hFs r.2.2.1) →
        ‖star g ⬝ᵥ (T⁻¹ *ᵥ (Ndvᴴ *ᵥ J))‖ ≤ √Bc * Real.exp (-D₀) *
          (√(∑ i, ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2))) := by
  obtain ⟨c_g, c₀, c_K, lam, lamK, ϱK, εK, h1, _h2, h3, h4, h5, h6, h7, H⟩ :=
    hΦ.exists_blockSchurNorm_landauProjection_le hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨c_g, c_K, lam, lamK, ϱK, εK, h1, h3, h4, h5, h6, h7,
    fun N K _ k Ω hgeom hkK hM' ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ hcond
      K₃ mQ e₀ t₀ hK₃ ht₀ ht1 htν hbud E hE Qd hQd ↦ ?_⟩
  intro Q hK3 m₀ A₁ A₂ A₃ Bc Nd Ndv T
  have hP := (H N K k Ω hgeom hkK hM' ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ
    hcond univ (fun _ _ ↦ mem_univ _)).1
  have hMb := blockSchurNorm_scale_oneFormMass_le_of_lineMass_le (fun l ↦ ρ (φ (U l))) Q Qd a hQd
    (by convert hP) E hE
  have hU' : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ε / layerScale L k Ω p.site ^ 2 := by
    intro p
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U p)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    rw [he, mul_div_assoc]
    exact (hρ _).trans (mul_le_mul_of_nonneg_left (hU p) hCρ)
  have hId := submatrix_oneFormLaplacian_add_oneFormMass_eq (fun l ↦ ρ (φ (U l))) Q Qd a E
  have hB := inv_mul_sum_le_re_oneFormLaplacian_add_of_le hK3 hK₃ hId
  have hϱ1 : 1 < ϱ := h6.trans_le hϱ
  have hadj := layer_add_single_le hgeom hsep hϱ1.le
  have hK : (0 : ℝ) < K₃⁻¹ := inv_pos.2 hK₃
  have hm₀ : 0 ≤ m₀ := (NNReal.coe_nonneg _).trans hMb
  have hnn : 0 ≤ (1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε)) / K₃⁻¹) *
      (2 * (1 + (2 * √(Fintype.card ι) * (t₀ + Real.log L / (ϱ - 1)) /
        (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε)) / K₃⁻¹) * √(K₃⁻¹))) ^ 2) *
        ((4 / 3) ^ 2 * ((L : ℝ) ^ 2 / K₃⁻¹))) :=
    mul_nonneg (add_nonneg zero_le_one (div_nonneg (add_nonneg hm₀ (mul_nonneg (mul_nonneg
      (Nat.cast_nonneg _) (sq_nonneg _)) (mul_nonneg hCρ hε))) hK.le))
      (mul_nonneg (mul_nonneg zero_le_two (add_nonneg zero_le_one (sq_nonneg _)))
        (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hK.le)))
  have hTu := (isUnit_and_blockNorm_scale_inv_mul_inv_oneFormLaplacian_add_le hB hK hgeom hadj
    (mul_nonneg hCρ hε) hU' hν hMb (add_nonneg ht₀ (div_nonneg (Real.log_natCast_nonneg L)
      (sub_pos.2 hϱ1).le)) ht1 htν hbud).1
  rw [hId] at hTu
  refine ⟨hTu, fun Fs hFs D₀ f J hf hJ ↦ ?_, fun hEH Fs hFs D₀ g J hg hJ ↦ ?_⟩
  · have h := norm_star_dotProduct_covariantStep_mul_inv_submatrix_le_of_plaquette hgeom hadj hϱ1
      hsep (mul_nonneg hCρ hε) hU' hν hMb hK hB ht₀ ht1 htν hbud le_rfl (Real.sq_sqrt hnn).symm.le
      (mul_pow _ _ 2).symm.le hFs hf hJ
    rw [hId] at h
    exact h
  · have hT : T.IsHermitian :=
      (posSemidef_multiscaleOneFormOperator univ (fun l ↦ ρ (φ (U l))) Q Qd ha.le).isHermitian.add
        (hEH.submatrix _)
    have h := norm_star_dotProduct_inv_submatrix_conjTranspose_covariantStep_le hgeom hadj hϱ1 hsep
      (mul_nonneg hCρ hε) hU' hν hMb hK hB (by rw [hId]; exact hT) ht₀ ht1 htν hbud le_rfl
      (Real.sq_sqrt hnn).symm.le (mul_pow _ _ 2).symm.le hFs hg hJ
    rw [hId] at h
    exact h
/-- **The second covariant differences of the `1`-form Green operator for every uniformly averaging
frame family at the covariant line sums, every premise discharged** (the instance of
`IsUniformAveragingFrame.exists_secondDiff_inv_oneFormOperator_add_le` at `Q` the covariant line
sums `levelLineSumMatrix` at `ρ ∘ φ ∘ U`, ANOTHER OBJECT than the print's `Q_j(U)` of (3.15): the
line-mass bound `blockSchurNorm_scale_lineMass_scale_le` and the lower bound
`IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator`, doubled for the
part `E` with `e₀ ≤ K₃⁻¹`, as in
`IsUniformAveragingFrame.exists_endpoints_inv_oneFormOperator_add_le_of_plaquette`; AGAINST THE
PRINT, FIRST: the torus in the place of `Ω₀` with Dirichlet conditions, the plaquettes only in the
place of (3.35), the volume hypothesis `4 L^k ≤ L^K N` of the lower bound; a reduction BY SETTING
ONLY of entries 4 and 6 of (3.46), printed in `L²` norms, p. 398, of T. Bałaban, CMP 99 (1985), 389,
Theorem 3.3, p. 399, with the weight `e^{-t₀ D}`): `K₃ > 0` and the constants `c_g, c_K, λ, λ_K, ϱK,
εK` are chosen from the frame's data, `Cρ`, `L` and `a`, before `ν, ϱ`, `e₀, t₀`, the volume, the
depth, the domains, the field and `E`; then under the conjugation budget at the rate `s = t₀ + log L
/ (ϱ - 1)`, `2 d e s² + 4 d L² Cρ ε s + s c_ν (m₀ + p₀ + e₀) ≤ K₃⁻¹ / 4`, `m₀ = a y₀²`, the two
bounds of the generic theorem hold for the operator of record `G⁻¹ + E` (the second for `E`
Hermitian). The conjugation budget is regime-dependent: it needs `ϱ` large against `K₃`, `L`, `ν`
and the line-mass constants. The invertibility `IsUnit T` of the operator is exported (ruling 748,
F2). -/
theorem IsUniformAveragingFrame.exists_secondDiff_inv_oneFormOperator_add_le_of_plaquette
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M' : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M' φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ K₃ c_g c_K lam lamK ϱK εK : ℝ, 0 < K₃ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧
    0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M' ≤ L * N → 4 * L ^ k ≤ towerSize L N K →
      ∀ ϱ : ℝ, ϱK ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
      ∀ e₀ t₀ : ℝ, e₀ ≤ K₃⁻¹ → 0 ≤ t₀ → t₀ + Real.log L / (ϱ - 1) ≤ 1 / 2 →
      t₀ + Real.log L / (ϱ - 1) ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * (t₀ + Real.log L / (ϱ - 1)) ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * (t₀ + Real.log L / (ϱ - 1)) +
          (t₀ + Real.log L / (ϱ - 1)) *
            (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            (a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) ≤ K₃⁻¹ / 4 →
      ∀ E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) * E *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀ →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)
      let m₀ : ℝ := a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
        (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) + e₀
      let A₁ : ℝ := 4 / 3 * L / K₃⁻¹
      let A₂ : ℝ := √((1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε)) / K₃⁻¹) *
          (2 * (1 + (2 * √(Fintype.card ι) * (t₀ + Real.log L / (ϱ - 1)) /
            (√(1 + (m₀ + Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε)) / K₃⁻¹) * √(K₃⁻¹))) ^ 2) *
            ((4 / 3) ^ 2 * ((L : ℝ) ^ 2 / K₃⁻¹))))
      let A₃ : ℝ := (1 + (t₀ + Real.log L / (ϱ - 1)) *
          (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))) * m₀ *
            (4 / 3 * L / K₃⁻¹)
      let Bc : ℝ := 2 * (1 + 4 * t₀ / 2 * Fintype.card ι) * (3 * (1 + A₃ ^ 2 +
          (Fintype.card ι : ℝ) ^ 2 * ((Cρ * ε) ^ 2 * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 4) *
            A₁ ^ 2)) +
        2 * (4 * t₀ / 2 + (4 * t₀ * L) ^ 2 * Fintype.card ι +
            (4 * t₀ * (Cρ * ε) + Cρ * ε + Cρ * ε * Real.exp (2 * t₀) ^ 2) * (L : ℝ) ^ 2 *
              Fintype.card ι / 2) * A₂ ^ 2 +
        2 * (((Cρ * ε) ^ 2 + 4 * t₀ * (Cρ * ε) / 2) * Real.exp (2 * t₀) ^ 2 * (L : ℝ) ^ 8 *
          Fintype.card ι ^ 2) * A₁ ^ 2
      let Nd := of fun (r : ι × ((ι × ι) × ((ι → ZMod (towerSize L N K)) × κ)))
          (b : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
        if r.1 = b.1.2 then
          (covariantStep (Pi.single · 1) (fun l ↦ ρ (φ (U l))) r.2.1.1 *
            covariantStep (Pi.single · 1) (fun l ↦ ρ (φ (U l))) r.2.1.2) r.2.2 (b.1.1, b.2)
        else 0
      let Ndv := Nd.submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
          ((ι → ZMod (towerSize L N K)) × ι) × κ)
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q
        (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) a +
        E.submatrix Subtype.val Subtype.val
      IsUnit T ∧
      (∀ (Fs : Finset (ι → ZMod (towerSize L N K))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ)
          (J : ι × ((ι × ι) × ((ι → ZMod (towerSize L N K)) × κ)) → ℂ),
        (∀ i, f i ≠ 0 → i.1.1.1 ∈ Fs) →
        (∀ r, J r ≠ 0 → D₀ ≤ t₀ * infLayerDist L k Ω Fs hFs r.2.2.1) →
        ‖star J ⬝ᵥ (Ndv *ᵥ (T⁻¹ *ᵥ f))‖ ≤ √Bc * Real.exp (-D₀) *
          (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, ‖f i‖ ^ 2))) ∧
      (E.IsHermitian → ∀ (Fs : Finset (ι → ZMod (towerSize L N K))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (g : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ)
          (J : ι × ((ι × ι) × ((ι → ZMod (towerSize L N K)) × κ)) → ℂ),
        (∀ i, g i ≠ 0 → i.1.1.1 ∈ Fs) →
        (∀ r, J r ≠ 0 → D₀ ≤ t₀ * infLayerDist L k Ω Fs hFs r.2.2.1) →
        ‖star g ⬝ᵥ (T⁻¹ *ᵥ (Ndvᴴ *ᵥ J))‖ ≤ √Bc * Real.exp (-D₀) *
          (√(∑ i, ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2))) := by
  obtain ⟨c_g, c_K, lam, lamK, ϱK, εK, h1, h2, h3, h4, h5, h6, H⟩ :=
    hΦ.exists_secondDiff_inv_oneFormOperator_add_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨K₀, ϱ₃, ε₃, hK₀, hε₃, HK⟩ :=
    hΦ.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator hε₁ hC₀ hCρ hρ hL ha
  refine ⟨2 * K₀, c_g, c_K, lam, lamK, max ϱK ϱ₃, min εK ε₃, by positivity, h1, h2, h3, h4,
    h5.trans_le (le_max_left _ _), lt_min h6 hε₃,
    fun N K _ k Ω hgeom hkK hM' h4L ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ hcond
      hϱL e₀ t₀ he₀ ht₀ ht1 htν hbud E hE ↦ ?_⟩
  have hQd := blockSchurNorm_scale_lineMass_scale_le o hgeom hϱL hsep (fun l ↦ ρ (φ (U l))) ha.le
    hν.le (S := univ) (κ := κ)
  refine H N K k Ω hgeom hkK hM' ϱ ((le_max_left _ _).trans hϱ) hsep o ho ho' F hF U ε hε
    (hεK.trans (min_le_left _ _)) hU ν hν hνl hνK hθ hcond (2 * K₀) _ e₀ t₀ (by positivity) ht₀ ht1
    htν hbud E hE (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) (by convert hQd)
    fun v ↦ ?_
  have k0 := HK N K k Ω o hgeom hkK hM' h4L ho ho' ϱ ((le_max_right _ _).trans hϱ) hsep F hF U ε
    hε (hεK.trans (min_le_right _ _)) hU v
  have k1 := abs_re_star_dotProduct_submatrix_mulVec_le_blockSchurNorm hgeom hν.le E v
  have hS : 0 ≤ ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ by positivity
  have hB := (neg_le_abs _).trans (k1.trans (mul_le_mul_of_nonneg_right hE hS))
  have hK : 2 * K₀ * e₀ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left he₀ (by positivity : (0 : ℝ) ≤ 2 * K₀)
    rwa [mul_inv_cancel₀ (show (2 * K₀ : ℝ) ≠ 0 by positivity)] at h
  have k2 := mul_le_mul_of_nonneg_left hB hK₀.le
  have k3 := mul_le_mul_of_nonneg_right hK hS
  rw [add_mulVec, dotProduct_add, map_add]
  linarith

/-- **The conjugation budget at a small rate** (the regime-dependent premise of
`IsUniformAveragingFrame.exists_secondDiff_inv_oneFormOperator_add_le` and its instance at the
covariant line sums, met at small rates): for `d, L₂, Cρ, c ≥ 0`, `ε ≤ ε_K`,
`e₀ ≤ K₃⁻¹` and `C₁ = 2 d e + 4 d L₂ Cρ ε_K + c (m₁ + K₃⁻¹) > 0`, every rate `0 ≤ s ≤ 1` with
`s ≤ K₃⁻¹ / (4 C₁)` has `2 d e s² + 4 d L₂ Cρ ε s + s c (m₁ + e₀) ≤ K₃⁻¹ / 4` (`s² ≤ s`, the
smallness bounds term by term). At `s = t₀ + log L / (ϱ - 1)` this is the conjugation budget of the
second differences for `t₀` small and `ϱ` large. -/
theorem conjugationBudget_le_of_le {d L₂ Cρ εK K₃ c m₁ ε e₀ s : ℝ} (hd : 0 ≤ d) (hL₂ : 0 ≤ L₂)
    (hCρ : 0 ≤ Cρ) (hc : 0 ≤ c) (hεK : ε ≤ εK) (he₀ : e₀ ≤ K₃⁻¹) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) (hC : 0 < 2 * d * Real.exp 1 + 4 * d * L₂ * (Cρ * εK) + c * (m₁ + K₃⁻¹))
    (hsB : s ≤ K₃⁻¹ / (4 * (2 * d * Real.exp 1 + 4 * d * L₂ * (Cρ * εK) + c * (m₁ + K₃⁻¹)))) :
    2 * d * Real.exp 1 * s ^ 2 + 4 * d * L₂ * (Cρ * ε) * s + s * c * (m₁ + e₀) ≤ K₃⁻¹ / 4 := by
  have h4 := (le_div_iff₀ (mul_pos four_pos hC)).1 hsB
  have k1 : 2 * d * Real.exp 1 * s ^ 2 ≤ 2 * d * Real.exp 1 * s :=
    mul_le_mul_of_nonneg_left (pow_le_of_le_one hs hs1 two_ne_zero) (by positivity)
  have k2 : 4 * d * L₂ * (Cρ * ε) * s ≤ 4 * d * L₂ * (Cρ * εK) * s :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεK hCρ) (by positivity)) hs
  have k3 : s * c * (m₁ + e₀) ≤ s * c * (m₁ + K₃⁻¹) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hs hc)
  linarith [k1, k2, k3, h4]

/-- **The conjugation budget of the second differences in the regime of a large separation**
(regime-dependent: met for a separation `ϱ` large against the other constants): with
`C₁ = 2 d e + 4 d L₂ Cρ ε_K + c (m₁ + K₃⁻¹)` and `s_B = min (min (1/2) (ν/2)) (K₃⁻¹ / (4 C₁))`,
for `d > 0`, `L₂, Cρ, c, m₁ ≥ 0`, `K₃, ν, x > 0`, `0 ≤ ε ≤ ε_K`, `e₀ ≤ K₃⁻¹`, every
`0 ≤ t₀ ≤ s_B / 2` and every `ϱ ≥ 1 + 2 x / s_B`, the rate `s = t₀ + x / (ϱ - 1)` has `s ≤ 1/2`,
`s ≤ ν/2` and `2 d e s² + 4 d L₂ Cρ ε s + s c (m₁ + e₀) ≤ K₃⁻¹ / 4` (`x / (ϱ - 1) ≤ s_B / 2`,
`conjugationBudget_le_of_le`). At `x = log L` this is the budget of
`IsUniformAveragingFrame.exists_secondDiff_inv_oneFormOperator_add_le_of_plaquette` at the rate
`t₀ + log L / (ϱ - 1)`. -/
theorem conjugationBudget_le_of_one_add_le {d L₂ Cρ εK K₃ c m₁ ν ε e₀ t₀ x ϱ : ℝ} (hd : 0 < d)
    (hL₂ : 0 ≤ L₂) (hCρ : 0 ≤ Cρ) (hc : 0 ≤ c) (hm₁ : 0 ≤ m₁) (hK₃ : 0 < K₃) (hν : 0 < ν)
    (hx : 0 < x) (hε : 0 ≤ ε) (hεK : ε ≤ εK) (he₀ : e₀ ≤ K₃⁻¹) (ht₀ : 0 ≤ t₀)
    (ht₀B : t₀ ≤ min (min (1 / 2) (ν / 2))
      (K₃⁻¹ / (4 * (2 * d * Real.exp 1 + 4 * d * L₂ * (Cρ * εK) + c * (m₁ + K₃⁻¹)))) / 2)
    (hϱ : 1 + 2 * x / min (min (1 / 2) (ν / 2))
      (K₃⁻¹ / (4 * (2 * d * Real.exp 1 + 4 * d * L₂ * (Cρ * εK) + c * (m₁ + K₃⁻¹)))) ≤ ϱ) :
    t₀ + x / (ϱ - 1) ≤ 1 / 2 ∧ t₀ + x / (ϱ - 1) ≤ ν / 2 ∧
    2 * d * Real.exp 1 * (t₀ + x / (ϱ - 1)) ^ 2 + 4 * d * L₂ * (Cρ * ε) * (t₀ + x / (ϱ - 1)) +
      (t₀ + x / (ϱ - 1)) * c * (m₁ + e₀) ≤ K₃⁻¹ / 4 := by
  have hεK0 : 0 ≤ εK := hε.trans hεK
  have hC : 0 < 2 * d * Real.exp 1 + 4 * d * L₂ * (Cρ * εK) + c * (m₁ + K₃⁻¹) := by positivity
  generalize hsBdef : min (min (1 / 2) (ν / 2))
    (K₃⁻¹ / (4 * (2 * d * Real.exp 1 + 4 * d * L₂ * (Cρ * εK) + c * (m₁ + K₃⁻¹)))) = sB at ht₀B hϱ
  have hsB : 0 < sB := by
    rw [← hsBdef]
    exact lt_min (lt_min (by norm_num) (by linarith)) (div_pos (inv_pos.2 hK₃) (by positivity))
  have hs1 : sB ≤ 1 / 2 := by
    rw [← hsBdef]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hs2 : sB ≤ ν / 2 := by
    rw [← hsBdef]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hs3 : sB ≤ K₃⁻¹ / (4 * (2 * d * Real.exp 1 + 4 * d * L₂ * (Cρ * εK) + c * (m₁ + K₃⁻¹))) := by
    rw [← hsBdef]
    exact min_le_right _ _
  have hpos : 0 < 2 * x / sB := div_pos (by linarith) hsB
  have hϱ1 : 2 * x / sB ≤ ϱ - 1 := le_sub_iff_add_le'.2 hϱ
  have hθ : x / (ϱ - 1) ≤ sB / 2 := by
    refine (div_le_div_of_nonneg_left hx.le hpos hϱ1).trans_eq ?_
    rw [div_div_eq_mul_div, mul_comm x, mul_div_mul_right _ _ hx.ne']
  have hθ0 : 0 ≤ x / (ϱ - 1) := div_nonneg hx.le (hpos.trans_le hϱ1).le
  refine ⟨by linarith, by linarith, conjugationBudget_le_of_le hd.le hL₂ hCρ hc hεK he₀
    (add_nonneg ht₀ hθ0) (by linarith) hC (by linarith)⟩

/-- The rate `s_B = min (min (1/2) (ν/2)) (K₃⁻¹ / (4 C₁))` of
`conjugationBudget_le_of_one_add_le` is positive (`C₁ = 2 d e + 4 d L₂ Cρ ε_K + c (m₁ + K₃⁻¹)`). -/
theorem conjugationBudget_rate_pos {d L₂ Cρ εK K₃ c m₁ ν : ℝ} (hd : 0 < d) (hL₂ : 0 ≤ L₂)
    (hCρ : 0 ≤ Cρ) (hεK : 0 ≤ εK) (hc : 0 ≤ c) (hm₁ : 0 ≤ m₁) (hK₃ : 0 < K₃) (hν : 0 < ν) :
    0 < min (min (1 / 2) (ν / 2))
      (K₃⁻¹ / (4 * (2 * d * Real.exp 1 + 4 * d * L₂ * (Cρ * εK) + c * (m₁ + K₃⁻¹)))) :=
  lt_min (lt_min (by norm_num) (by linarith)) (div_pos (inv_pos.2 hK₃) (by positivity))

/-- **The admissible rate `ν = min λ λ_K / 4` at every large separation, displayed** (the witness of
`Multiscale.exists_rate_of_one_add_le` named, so that a statement at this rate, as the regime of the
conjugation budget of `exists_fun_eventuallyChosenAt_secondDiff_inv_add_le_extended`, can be read
at it): for `d ≥ 1`, `L > 1`, `λ, λ_K > 0` and `ϱ ≥ 1 + 16 d log L / min λ λ_K`, the rate
`ν = min λ λ_K / 4` has `ν > 0`, `4 ν ≤ λ`, `4 ν ≤ λ_K`, `log L / (ϱ - 1) ≤ ν` and
`2 d log L ≤ (ν / 2) (ϱ - 1)` (the steps of `Multiscale.exists_rate_of_one_add_le`). -/
theorem Multiscale.rate_conditions_min_div_four_of_one_add_le {d : ℕ} (hd : 1 ≤ d)
    {L lam lamK ϱ : ℝ} (hL : 1 < L) (hlam : 0 < lam) (hlamK : 0 < lamK)
    (hϱ : 1 + 16 * d * Real.log L / min lam lamK ≤ ϱ) :
    0 < min lam lamK / 4 ∧ 4 * (min lam lamK / 4) ≤ lam ∧ 4 * (min lam lamK / 4) ≤ lamK ∧
      Real.log L / (ϱ - 1) ≤ min lam lamK / 4 ∧
      2 * d * Real.log L ≤ min lam lamK / 4 / 2 * (ϱ - 1) := by
  have hm : 0 < min lam lamK := lt_min hlam hlamK
  have hlog : 0 < Real.log L := Real.log_pos hL
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 16 * d * Real.log L ≤ (ϱ - 1) * min lam lamK :=
    (div_le_iff₀ hm).1 (by linarith)
  have hpos : 0 < 16 * (d : ℝ) * Real.log L := by positivity
  have hϱ1 : 0 < ϱ - 1 := by
    by_contra hneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hm.le]
  have hdl : Real.log L ≤ d * Real.log L := by nlinarith
  refine ⟨by positivity, by linarith [min_le_left lam lamK], by linarith [min_le_right lam lamK],
    ?_, ?_⟩
  · rw [div_le_iff₀ hϱ1]
    nlinarith
  · nlinarith

end LatticeGauge

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_secondDiff_inv_oneFormOperator_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_secondDiff_inv_oneFormOperator_add_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_secondDiff_inv_oneFormOperator_add_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_secondDiff_inv_oneFormOperator_add_le_of_plaquette

/-- info:
'LatticeGauge.conjugationBudget_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.conjugationBudget_le_of_le

/-- info:
'LatticeGauge.conjugationBudget_le_of_one_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.conjugationBudget_le_of_one_add_le

/-- info:
'LatticeGauge.conjugationBudget_rate_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.conjugationBudget_rate_pos

/-- info:
'LatticeGauge.Multiscale.rate_conditions_min_div_four_of_one_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.rate_conditions_min_div_four_of_one_add_le
