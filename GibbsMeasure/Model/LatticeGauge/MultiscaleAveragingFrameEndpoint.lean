/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormEndpointBackground
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameCoercive

/-!
# The `L²` gradient endpoints of the `1`-form Green operator for uniformly averaging frames

AGAINST THE PRINT'S SETTING, FIRST: T. Bałaban, CMP 99 (1985), 389, Theorem 3.3 (p. 399) states
(3.42)–(3.47) for `G = Δ_a⁻¹` on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`; here the domain
is the torus `(ℤ/L^K N)^ι` of the frame, the background enters through its plaquettes only (in the
place of (3.35)), and the part `Δ' - Δ'_π` of the print's operator is a Hermitian binder `E` whose
block Schur bound is a premise. The averaging of the gauge functions is the kernel of a uniformly
averaging frame family (`IsUniformAveragingFrame`; the leaf's frame is that of the tower
`finestAverageTower L 𝓜`). Entries 2, 3, 5 of (3.46) (printed in `L²` norms, p. 398) are proved
here, as reductions by setting only, GENERIC in the matrix `Q` of the averages of the `1`-forms
(the print's `Q_j(U)` of (3.15) is to be plugged in at Stage B3), the covariant line sums an
instance:

* `IsUniformAveragingFrame.exists_endpoints_inv_oneFormOperator_add_le` (REDUCTION; the premises on
  `Q` named first: the line-mass bound `𝒩_ν(S Qᴴ W Q S) ≤ m_Q` and the lower bound `K₃` of the
  operator of record with that `Q`): the three endpoints, the frame's constants chosen first.
* `IsUniformAveragingFrame.exists_endpoints_inv_oneFormOperator_add_le_of_plaquette`: the instance
  at the covariant line sums `levelLineSumMatrix` (ANOTHER OBJECT than the print's `Q_j(U)`), both
  premises discharged (`blockSchurNorm_scale_lineMass_scale_le` and
  `IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator`).
-/

@[expose] public section

open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

attribute [local instance] instDecidableEqLevelBondRows


/-- **`IsUniformAveragingFrame.exists_endpoints_inv_oneFormOperator_add_le` with the premise
`E.IsHermitian` inside the one conjunct that reads it** (RV342 F10: the entries `∇G` and `∇G∇*` hold
for every `E` with `𝒩_ν(S E S) ≤ e₀`; the entry `G∇*` reads `T` Hermitian, so `E` Hermitian):
the hypotheses and the three bounds of that theorem, the second under `E.IsHermitian`. -/
theorem IsUniformAveragingFrame.exists_endpoints_inv_oneFormOperator_add_le' [NeZero L]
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
      ∀ K₃ mQ e₀ t : ℝ, 0 < K₃ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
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
      let bt : ℝ := √(1 + (mQ + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) + e₀ +
            Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε)) / K₃⁻¹) +
        √(Fintype.card ι) * Real.exp 1 * t / √(K₃⁻¹)
      let D := of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
          (b : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
        if r.1 = b.1.2 then torusDiffMatrix (fun l ↦ ρ (φ (U l))) r.2 (b.1.1, b.2) else 0
      let Dv := D.submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
          ((ι → ZMod (towerSize L N K)) × ι) × κ)
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q Qd a +
        E.submatrix Subtype.val Subtype.val
      (∀ (Fs : Finset (ι → ZMod (towerSize L N K))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ)
          (J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ),
        (∀ i, f i ≠ 0 → i.1.1.1 ∈ Fs) →
        (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Fs hFs r.2.1.1) →
        ‖star J ⬝ᵥ (Dv *ᵥ (T⁻¹ *ᵥ f))‖ ≤ 2 * bt / √(K₃⁻¹) * Real.exp (-D₀) *
          (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2))) ∧
      (E.IsHermitian → ∀ (Fs : Finset (ι → ZMod (towerSize L N K))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (g : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ)
          (J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ),
        (∀ r, J r ≠ 0 → r.2.1.1 ∈ Fs) →
        (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Fs hFs i.1.1.1) →
        ‖star g ⬝ᵥ (T⁻¹ *ᵥ (Dvᴴ *ᵥ J))‖ ≤ 2 * bt / √(K₃⁻¹) * Real.exp (-D₀) *
          (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2))) ∧
      (∀ (Fs : Finset (ι → ZMod (towerSize L N K))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (J₁ J₂ : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ),
        (∀ r, J₂ r ≠ 0 → r.2.1.1 ∈ Fs) →
        (∀ r, J₁ r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Fs hFs r.2.1.1) →
        ‖star J₁ ⬝ᵥ (Dv *ᵥ (T⁻¹ *ᵥ (Dvᴴ *ᵥ J₂)))‖ ≤ 2 * bt ^ 2 * Real.exp (-D₀) *
          (√(∑ r, ‖J₁ r‖ ^ 2) * √(∑ r, ‖J₂ r‖ ^ 2))) := by
  obtain ⟨c_g, c₀, c_K, lam, lamK, ϱK, εK, h1, _h2, h3, h4, h5, h6, h7, H⟩ :=
    hΦ.exists_blockSchurNorm_landauProjection_le hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨c_g, c_K, lam, lamK, ϱK, εK, h1, h3, h4, h5, h6, h7,
    fun N K _ k Ω hgeom hkK hM' ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ hcond
      K₃ mQ e₀ t hK₃ ht ht1 htν hbud E hE Qd hQd ↦ ?_⟩
  intro Q h3 bt D Dv T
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
  have hB := inv_mul_sum_le_re_oneFormLaplacian_add_of_le h3 hK₃ hId
  have hadj := layer_add_single_le hgeom hsep (h6.trans_le hϱ).le
  have hK : (0 : ℝ) < K₃⁻¹ := inv_pos.2 hK₃
  refine ⟨fun Fs hFs D₀ f J hf hJ ↦ ?_, fun hEH Fs hFs D₀ g J hJ hg ↦ ?_,
    fun Fs hFs D₀ J₁ J₂ hJ₂ hJ₁ ↦ ?_⟩
  · have h := norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_le hB hK hgeom hadj
      (mul_nonneg hCρ hε) hU' hν hMb ht ht1 htν hbud hFs hf hJ
    rw [hId] at h
    exact h
  · have hT : T.IsHermitian :=
      (posSemidef_multiscaleOneFormOperator univ (fun l ↦ ρ (φ (U l))) Q Qd ha.le).isHermitian.add
        (hEH.submatrix _)
    have h := norm_star_dotProduct_inv_oneFormLaplacian_add_componentwise_le hB hK hgeom hadj
      (mul_nonneg hCρ hε) hU' hν hMb ht ht1 htν hbud (by rw [hId]; exact hT) hFs hJ hg
    rw [hId] at h
    exact h
  · have h := norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_mixed_le hB hK
      hgeom hadj (mul_nonneg hCρ hε) hU' hν hMb ht ht1 htν hbud hFs hJ₂ hJ₁
    rw [hId] at h
    exact h


/-- **The `L²` gradient endpoints of the `1`-form Green operator for every uniformly averaging frame
family, GENERIC in the matrix of the `1`-form averages** (REDUCTION; the premises on `Q`, named
first, are the line-mass bound `𝒩_ν(S Qᴴ W Q S) ≤ m_Q` and the lower bound `∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v,
(G⁻¹ + E) v⟩` of the operator of record with that `Q`; AGAINST THE PRINT, FIRST: the print's
operator is on a domain `Ω₀` with Dirichlet conditions on `Ω₀ᶜ`, T. Bałaban, CMP 99 (1985), 389, p.
417, here the torus; the part `E` (the print's `Δ' - Δ'_π`) is a Hermitian binder whose block Schur
bound `𝒩_ν(S E S) ≤ e₀` is a premise; the plaquettes only, in the place of (3.35); a reduction
BY SETTING ONLY of entries 2, 3, 5 of (3.46), printed in `L²` norms, p. 398, Theorem 3.3, p. 399,
with the weight `e^{-t D}`): the constants `c_g, c_K, λ, λ_K, ϱK, εK` of
`IsUniformAveragingFrame.exists_blockSchurNorm_landauProjection_le` are chosen from the frame's
data, `Cρ`, `L` and `a`, before `ν, ϱ`, the constants `K₃, m_Q, e₀, t`, the volume, the depth, the
domains, the field, `E` and `Q`; then for every field whose plaquettes are within `ε ℓ(p)⁻²` of `1`
(read through `φ`), every Hermitian `E` with `𝒩_ν(S E S) ≤ e₀`, every `Q` with the two premises and
every `t` in the budget `2 d e t² + 4 d L² Cρ ε t + t c_ν (m_Q + p₀ + e₀) ≤ K₃⁻¹ / 4`, the inverse
of `G⁻¹ + E` (the `1`-form operator of the kernel of the frame, the averages `Q`, at `ρ ∘ φ ∘ U`)
satisfies, with `b_t = √(1 + (m_Q + p₀ + e₀ + d L² Cρ ε) K₃) + √d e t √K₃`: `|⟨J, ∇_U (G⁻¹ + E)⁻¹
f⟩| ≤ 2 b_t √K₃ e^{-D₀} ‖J‖ ‖S f‖`, `|⟨g, (G⁻¹ + E)⁻¹ ∇_U* J⟩| ≤ 2 b_t √K₃ e^{-D₀} ‖S g‖ ‖J‖` and
`|⟨J₁, ∇_U (G⁻¹ + E)⁻¹ ∇_U* J₂⟩| ≤ 2 b_t² e^{-D₀} ‖J₁‖ ‖J₂‖`, the sources supported in `F` and `t ·
dist(·, F) ≥ D₀` on the support of the outputs (at the base sites), `∇_U` the componentwise
covariant difference at `ρ ∘ φ ∘ U`
(`norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_le`,
`norm_star_dotProduct_inv_oneFormLaplacian_add_componentwise_le`,
`norm_star_dotProduct_componentwise_inv_oneFormLaplacian_add_mixed_le` at one geometry with
the mass part `M = Qᴴ W Q - X (1 - R) Xᴴ + E`, `submatrix_oneFormLaplacian_add_oneFormMass_eq` and
`blockSchurNorm_scale_oneFormMass_le_of_lineMass_le`). The covariant line sums are the instance
`IsUniformAveragingFrame.exists_endpoints_inv_oneFormOperator_add_le_of_plaquette`. -/
theorem IsUniformAveragingFrame.exists_endpoints_inv_oneFormOperator_add_le [NeZero L]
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
      ∀ K₃ mQ e₀ t : ℝ, 0 < K₃ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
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
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀ → E.IsHermitian →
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
      let bt : ℝ := √(1 + (mQ + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) + e₀ +
            Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε)) / K₃⁻¹) +
        √(Fintype.card ι) * Real.exp 1 * t / √(K₃⁻¹)
      let D := of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
          (b : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
        if r.1 = b.1.2 then torusDiffMatrix (fun l ↦ ρ (φ (U l))) r.2 (b.1.1, b.2) else 0
      let Dv := D.submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
          ((ι → ZMod (towerSize L N K)) × ι) × κ)
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q Qd a +
        E.submatrix Subtype.val Subtype.val
      (∀ (Fs : Finset (ι → ZMod (towerSize L N K))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ)
          (J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ),
        (∀ i, f i ≠ 0 → i.1.1.1 ∈ Fs) →
        (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Fs hFs r.2.1.1) →
        ‖star J ⬝ᵥ (Dv *ᵥ (T⁻¹ *ᵥ f))‖ ≤ 2 * bt / √(K₃⁻¹) * Real.exp (-D₀) *
          (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2))) ∧
      (∀ (Fs : Finset (ι → ZMod (towerSize L N K))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (g : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ)
          (J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ),
        (∀ r, J r ≠ 0 → r.2.1.1 ∈ Fs) →
        (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Fs hFs i.1.1.1) →
        ‖star g ⬝ᵥ (T⁻¹ *ᵥ (Dvᴴ *ᵥ J))‖ ≤ 2 * bt / √(K₃⁻¹) * Real.exp (-D₀) *
          (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2))) ∧
      (∀ (Fs : Finset (ι → ZMod (towerSize L N K))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (J₁ J₂ : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ),
        (∀ r, J₂ r ≠ 0 → r.2.1.1 ∈ Fs) →
        (∀ r, J₁ r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Fs hFs r.2.1.1) →
        ‖star J₁ ⬝ᵥ (Dv *ᵥ (T⁻¹ *ᵥ (Dvᴴ *ᵥ J₂)))‖ ≤ 2 * bt ^ 2 * Real.exp (-D₀) *
          (√(∑ r, ‖J₁ r‖ ^ 2) * √(∑ r, ‖J₂ r‖ ^ 2))) := by
  obtain ⟨c_g, c_K, lam, lamK, ϱK, εK, h1, h3, h4, h5, h6, h7, H⟩ :=
    hΦ.exists_endpoints_inv_oneFormOperator_add_le' hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨c_g, c_K, lam, lamK, ϱK, εK, h1, h3, h4, h5, h6, h7,
    fun N K _ k Ω hgeom hkK hM' ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ hcond
      K₃ mQ e₀ t hK₃ ht ht1 htν hbud E hE hEH Qd hQd ↦ ?_⟩
  intro Q h3 bt D Dv T
  have key := H N K k Ω hgeom hkK hM' ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ hcond
    K₃ mQ e₀ t hK₃ ht ht1 htν hbud E hE Qd hQd h3
  exact ⟨key.1, key.2.1 hEH, key.2.2⟩
/-- **The `L²` gradient endpoints of the `1`-form Green operator for every uniformly averaging frame
family at the covariant line sums, every premise discharged** (the instance of
`IsUniformAveragingFrame.exists_endpoints_inv_oneFormOperator_add_le` at `Q` the covariant line sums
`levelLineSumMatrix` at `ρ ∘ φ ∘ U`, ANOTHER OBJECT than the print's `Q_j(U)` of (3.15): the
line-mass bound `blockSchurNorm_scale_lineMass_scale_le` and the lower bound
`IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator`, doubled for the
part `E` with `e₀ ≤ K₃⁻¹`; AGAINST THE PRINT, FIRST: the torus in the place of `Ω₀` with Dirichlet
conditions, the plaquettes only in the place of (3.35), the volume hypothesis `4 L^k ≤ L^K N` of the
lower bound; a reduction BY SETTING ONLY of entries 2, 3, 5 of (3.46), printed in `L²` norms,
p. 398, of T. Bałaban, CMP 99 (1985), 389, Theorem 3.3, p. 399, with the weight `e^{-t D}`):
`K₃ > 0` and the constants `c_g, c_K, λ, λ_K, ϱK, εK` are chosen from the frame's data, `Cρ`, `L`
and `a`, before `ν, ϱ`, `e₀, t`, the volume, the depth, the domains, the field and `E`; then under
the budget `2 d e
t² + 4 d L² Cρ ε t + t c_ν (m₀ + p₀ + e₀) ≤ K₃⁻¹ / 4`, `m₀ = a y₀²`, the three endpoint bounds of
the generic theorem hold for the operator of record `G⁻¹ + E`. -/
theorem IsUniformAveragingFrame.exists_endpoints_inv_oneFormOperator_add_le_of_plaquette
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
      ∀ e₀ t : ℝ, e₀ ≤ K₃⁻¹ → 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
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
                (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤ e₀ → E.IsHermitian →
      let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)
      let bt : ℝ := √(1 + (a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
                Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) + e₀ +
            Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε)) / K₃⁻¹) +
        √(Fintype.card ι) * Real.exp 1 * t / √(K₃⁻¹)
      let D := of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
          (b : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
        if r.1 = b.1.2 then torusDiffMatrix (fun l ↦ ρ (φ (U l))) r.2 (b.1.1, b.2) else 0
      let Dv := D.submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
          ((ι → ZMod (towerSize L N K)) × ι) × κ)
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q
        (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) a +
        E.submatrix Subtype.val Subtype.val
      (∀ (Fs : Finset (ι → ZMod (towerSize L N K))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ)
          (J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ),
        (∀ i, f i ≠ 0 → i.1.1.1 ∈ Fs) →
        (∀ r, J r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Fs hFs r.2.1.1) →
        ‖star J ⬝ᵥ (Dv *ᵥ (T⁻¹ *ᵥ f))‖ ≤ 2 * bt / √(K₃⁻¹) * Real.exp (-D₀) *
          (√(∑ r, ‖J r‖ ^ 2) * √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2))) ∧
      (∀ (Fs : Finset (ι → ZMod (towerSize L N K))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (g : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ)
          (J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ),
        (∀ r, J r ≠ 0 → r.2.1.1 ∈ Fs) →
        (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Fs hFs i.1.1.1) →
        ‖star g ⬝ᵥ (T⁻¹ *ᵥ (Dvᴴ *ᵥ J))‖ ≤ 2 * bt / √(K₃⁻¹) * Real.exp (-D₀) *
          (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * √(∑ r, ‖J r‖ ^ 2))) ∧
      (∀ (Fs : Finset (ι → ZMod (towerSize L N K))) (hFs : Fs.Nonempty) (D₀ : ℝ)
          (J₁ J₂ : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ),
        (∀ r, J₂ r ≠ 0 → r.2.1.1 ∈ Fs) →
        (∀ r, J₁ r ≠ 0 → D₀ ≤ t * infLayerDist L k Ω Fs hFs r.2.1.1) →
        ‖star J₁ ⬝ᵥ (Dv *ᵥ (T⁻¹ *ᵥ (Dvᴴ *ᵥ J₂)))‖ ≤ 2 * bt ^ 2 * Real.exp (-D₀) *
          (√(∑ r, ‖J₁ r‖ ^ 2) * √(∑ r, ‖J₂ r‖ ^ 2))) := by
  obtain ⟨c_g, c_K, lam, lamK, ϱK, εK, h1, h2, h3, h4, h5, h6, H⟩ :=
    hΦ.exists_endpoints_inv_oneFormOperator_add_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨K₀, ϱ₃, ε₃, hK₀, hε₃, HK⟩ :=
    hΦ.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator hε₁ hC₀ hCρ hρ hL ha
  refine ⟨2 * K₀, c_g, c_K, lam, lamK, max ϱK ϱ₃, min εK ε₃, by positivity, h1, h2, h3, h4,
    h5.trans_le (le_max_left _ _), lt_min h6 hε₃,
    fun N K _ k Ω hgeom hkK hM' h4L ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ hcond
      hϱL e₀ t he₀ ht ht1 htν hbud E hE hEH ↦ ?_⟩
  have hQd := blockSchurNorm_scale_lineMass_scale_le o hgeom hϱL hsep (fun l ↦ ρ (φ (U l))) ha.le
    hν.le (S := univ) (κ := κ)
  refine H N K k Ω hgeom hkK hM' ϱ ((le_max_left _ _).trans hϱ) hsep o ho ho' F hF U ε hε
    (hεK.trans (min_le_left _ _)) hU ν hν hνl hνK hθ hcond (2 * K₀) _ e₀ t (by positivity) ht ht1
    htν hbud E hE hEH (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) (by convert hQd)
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

end LatticeGauge

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_endpoints_inv_oneFormOperator_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_endpoints_inv_oneFormOperator_add_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_endpoints_inv_oneFormOperator_add_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_endpoints_inv_oneFormOperator_add_le_of_plaquette

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_endpoints_inv_oneFormOperator_add_le''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_endpoints_inv_oneFormOperator_add_le'
