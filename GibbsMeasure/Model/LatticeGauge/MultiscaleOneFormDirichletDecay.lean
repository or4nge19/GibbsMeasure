/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowCovarianceCurved
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeAverageDirichlet

/-!
# The `1`-form Green operator on a first domain with Dirichlet conditions

T. Bałaban, CMP 99 (1985), 389, (3.26)–(3.27), p. 395: the operator `Δ_a` of the `1`-forms is
taken on a domain `Ω₀ ⊇ Ω₁` with Dirichlet conditions on `Ω₀ᶜ`, `Δ_a↾Ω₀ = Ω₀ Δ_a Ω₀`, every
operator in it with Dirichlet conditions on `Ω₀` (pp. 394, 417). The Combes–Thomas bound of the
torus holds for every compression of the operator of the torus, and on a domain `S ⊇ Ω₁`
separated from `Sᶜ` by more than one step the operator of `S` at the print's averages is such a
compression.

* `IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_lineMass_submatrix`,
  `IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_rows_submatrix`: the class
  bounds of the torus on the compression to the `1`-forms of every set `S`;
* `multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ`: the operator of `S` at the
  print's averages, plus a part `E`, is the compression of the operator of the torus;
* `exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette_on`: the `Ω₀` form of
  `exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

attribute [local instance] instDecidableEqLevelBondRows

open scoped Matrix.Norms.L2Operator

open Real in
/-- **The class bound of the operator of record on every compression**: under the premises and
with the constants of `IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_lineMass`,
for every set `S` of sites the compression of `G⁻¹ + E` to `BondOn S κ` is invertible and the
blocks of its scaled inverse are at most `2 K₃ e^{2 d t} e^{-t D(y, z)}`
(`isUnit_and_blockNorm_scale_inv_mul_inv_submatrix_multiscaleOneFormOperator_add_le`). -/
theorem IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_lineMass_submatrix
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
            (mQ +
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
            Qd a +
            E.submatrix Subtype.val Subtype.val) *ᵥ v))) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)),
      IsUnit ((multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q Qd a +
          E.submatrix Subtype.val Subtype.val).submatrix
        (fun i : BondOn S κ ↦ (⟨i.1, Or.inl (mem_univ _)⟩ :
          BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ))
        (fun i : BondOn S κ ↦ (⟨i.1, Or.inl (mem_univ _)⟩ :
          BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ))) ∧
      ∀ y z : ι → ZMod (towerSize L N K), layerCorner L k Ω z = z →
        blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
          (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
          (diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            ((multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l))) Q Qd a +
                E.submatrix Subtype.val Subtype.val).submatrix
              (fun i : BondOn S κ ↦ (⟨i.1, Or.inl (mem_univ _)⟩ :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ))
              (fun i : BondOn S κ ↦ (⟨i.1, Or.inl (mem_univ _)⟩ :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)))⁻¹ *
            diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          2 * K₃ * Real.exp (2 * Fintype.card ι * t) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z)) := by
  obtain ⟨c_g, c₀, c_K, lam, lamK, ϱK, εK, h1, _h2, h3, h4, h5, h6, h7, H⟩ :=
    hΦ.exists_blockSchurNorm_landauProjection_le hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨c_g, c_K, lam, lamK, ϱK, εK, h1, h3, h4, h5, h6, h7,
    fun N K _ k Ω hgeom hkK hM' ϱ hϱ hsep o ho ho' F hF U ε hε hεK hU ν hν hνl hνK hθ hcond
      K₃ mQ e₀ t hK₃ ht ht1 htν hbud E hE Qd hQd ↦ ?_⟩
  intro Q h3 S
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
  exact isUnit_and_blockNorm_scale_inv_mul_inv_submatrix_multiscaleOneFormOperator_add_le h3 hK₃
    (submatrix_oneFormLaplacian_add_oneFormMass_eq _ _ _ a E) hgeom
    (layer_add_single_le hgeom hsep (h6.trans_le hϱ).le) (mul_nonneg hCρ hε) hU' hν hMb ht ht1
    htν hbud S

/-- **The class bound for a class of rows on every compression**: under the premises and with
the constants of `IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_rows` (the same
REDUCTION on the rows and on `E`), the bound on the compression to `BondOn S κ` of every `S`. -/
theorem IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_rows_submatrix
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ K₀ c_g c_K lam lamK ϱK εK : ℝ, 0 < K₀ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧
      1 < ϱK ∧ 0 < εK ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N →
      4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱK ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ R : ℕ, 2 * ((R : ℝ) + 1) * L ≤ ϱ → ∀ σ : ℝ, 0 < σ →
      2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1) →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      ∀ (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (q₂ : ℝ),
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) →
          (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0) →
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        ∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
              ((Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
                EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 fun i ↦
                (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l))) *ᵥ v) (c, i))‖ ^ 2 ≤
            q₂ ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ b ∈ univ.filter (fun b : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b.1 c.1.1.2 : ℝ) ≤
                  (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2) →
      ∀ (E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), 0 ≤ e → E.IsHermitian →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
        (b : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (E *ᵥ v) b‖ ≤ e / layerScale L k Ω b.1 ^ 2 *
          ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 b.1 : ℝ) ≤
              (R : ℝ) * layerScale L k Ω b.1}, ‖euclideanField v b'.1‖) →
      a * (q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)) +
          L * √(Fintype.card κ) * e ≤ (4 * K₀)⁻¹ →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → t ≤ ν / 2 →
      2 * Fintype.card ι * Real.exp 1 * t ^ 2 +
          4 * Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * ε) * t +
          t * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
            ((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
                Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
                ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ)) ^ 2 +
              (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
                (c_K * layerSumConst (Fintype.card ι) L ν) +
              L * √(Fintype.card κ) * e * Real.exp (2 * ν * ((R : ℝ) * L + 2 * Fintype.card ι)) *
                layerSumConst (Fintype.card ι) L ν) ≤ (4 * K₀)⁻¹ / 4 →
      ∀ S : Finset (ι → ZMod (towerSize L N K)),
      IsUnit ((multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q a +
          E.submatrix Subtype.val Subtype.val).submatrix
        (fun i : BondOn S κ ↦ (⟨i.1, Or.inl (mem_univ _)⟩ :
          BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ))
        (fun i : BondOn S κ ↦ (⟨i.1, Or.inl (mem_univ _)⟩ :
          BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ))) ∧
      ∀ y z : ι → ZMod (towerSize L N K), layerCorner L k Ω z = z →
        blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
          (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
          (diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            ((multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) Q a +
                E.submatrix Subtype.val Subtype.val).submatrix
              (fun i : BondOn S κ ↦ (⟨i.1, Or.inl (mem_univ _)⟩ :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ))
              (fun i : BondOn S κ ↦ (⟨i.1, Or.inl (mem_univ _)⟩ :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)))⁻¹ *
            diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          2 * (4 * K₀) * Real.exp (2 * Fintype.card ι * t) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z)) := by
  obtain ⟨K₀, ϱ₀, ε₂, hK₀, hε₂, H8⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_of_iSup hΦ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨c_g, c_K, lam, lamK, ϱK, εK, hcg, hcK, hlam, hlamK, hϱK, hεK, H6⟩ :=
    hΦ.exists_isUnit_and_blockNorm_inv_add_le_of_lineMass_submatrix hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨K₀, c_g, c_K, lam, lamK, max ϱK ϱ₀, min εK ε₂, hK₀, hcg, hcK, hlam, hlamK,
    lt_max_of_lt_left hϱK, lt_min hεK hε₂, fun N K _ k Ω o hgeom hkK hM₀ h4L ho ho' ϱ hϱ hsep
      F hF U ε hε hεε hU R hR σ hσ hcond ν hν hνl hνK hθ hcondν Q q₂ hB1 hB2a E e he hH hE1
      hβe t ht ht1 htν hbud S ↦ ?_⟩
  have hϱK' : ϱK ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ₀' : ϱ₀ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱ1 : 1 < ϱ := hϱK.trans_le hϱK'
  have hϱR : 2 * (R : ℝ) * L ≤ ϱ := by
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    linarith
  have hQd := blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows o hgeom hϱ1 hsep hR
    hσ hcond hν.le (fun l ↦ ρ (φ (U l))) ha.le Q hB1 hB2a
  have hE := blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup hgeom hϱ1
    hsep (Nat.cast_nonneg R) hϱR he hν hcondν E hH hE1
  have h3 := H8 N K k Ω o hgeom hkK hM₀ h4L ho ho' ϱ hϱ₀' hsep F hF U ε hε
    (hεε.trans (min_le_right _ _)) hU R hR σ hσ hcond Q q₂ hB2a E e he hH hE1 hβe
  exact H6 N K k Ω hgeom hkK hM₀ ϱ hϱK' hsep o ho ho' F hF U ε hε
    (hεε.trans (min_le_left _ _)) hU ν hν hνl hνK hθ hcondν (4 * K₀) _ _ t (by positivity) ht
    ht1 htν hbud E hE Q hQd h3 S

end LatticeGauge

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

open scoped Matrix.Norms.L2Operator

/-- **The operator of the `1`-forms of a domain at the print's averages, with a part `E`, is the
compression of the operator of the torus** (T. Bałaban, CMP 99 (1985), 389, (3.26)–(3.27),
p. 395: `Δ_a↾Ω₀ = Ω₀ Δ_a Ω₀`): on `S ⊇ Ω₁` separated from `Sᶜ` by more than one step, at a
background at which the print's average of the gauge functions is an averaging of the cells and
the coarse operators `Q' G'² Q'*` are invertible, for the print's line sums (the carrier's reading
of `Q_j(U)`) and every matrix `E` on the links. -/
theorem multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {L N K k : ℕ} [NeZero L] [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom : IsMultiscaleGeometry L k Ω)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {a γ : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω (fun l ↦ ρ (U l))
      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z ρ)) a γ)
    (hK : ∀ S : Finset (ι → ZMod (towerSize L N K)), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      IsUnit (cornerGreenSq S L k Ω (fun l ↦ ρ (U l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z ρ)) a))
    (S : Finset (ι → ZMod (towerSize L N K))) (hS : Ω 1 ⊆ S)
    (hsep : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y)
    (QS : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQS : QS = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))))
    (QT : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQT : QT = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))))
    (E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) :
    multiscaleOneFormOperator S L k Ω (fun l ↦ ρ (U l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z ρ))
        QS a + E.submatrix Subtype.val Subtype.val =
      (multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (U l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z ρ))
        QT a + E.submatrix Subtype.val Subtype.val).submatrix
        (fun i : BondOn S κ ↦ (⟨i.1, Or.inl (mem_univ _)⟩ :
          BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ))
        (fun i : BondOn S κ ↦ (⟨i.1, Or.inl (mem_univ _)⟩ :
          BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) := by
  have hBS := isUnit_multiscaleOperatorOn hgeom ha hγ hQ S
  have hBT := isUnit_multiscaleOperatorOn hgeom ha hγ hQ univ
  have hKS := hK S fun x hx ↦ (mem_iff_layerCorner_mem_of_subset hgeom hS x).2 hx
  have hKT := hK univ fun x _ ↦ mem_univ x
  -- the rows of the line sums of the torus that are not rows of `S` vanish on the `1`-forms of `S`
  have hzero : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ¬ IsLevelBond S L k Ω r.1.1.1.1 r.1.1.1.2 r.1.1.2 → ∀ p : BondOn S κ, QT r p.1 = 0 := by
    intro r hr p
    rw [hQT]
    have hT := r.1.2
    have hj : (r.1.1.1.1 : ℕ) = 0 := by
      by_contra hj
      exact hr ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1,
        IsLevelBond.meets_of_pos hgeom hS (Nat.pos_of_ne_zero hj) hT⟩
    have hends : r.1.1.1.2 ∉ S ∧ r.1.1.1.2 + Pi.single r.1.1.2 1 ∉ S := by
      have hn : ¬ (r.1.1.1.2 ∈ S ∨ r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) •
          (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)) ∈ S) :=
        fun hh ↦ hr ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hh⟩
      simpa only [hj, pow_zero, one_smul, not_or] using hn
    have hp : p.1.1 ≠ (r.1.1.1.2, r.1.1.2) := by
      intro h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      rcases p.2 with h' | h'
      · rw [h1] at h'
        exact hends.1 h'
      · rw [h1, h2] at h'
        exact hends.2 h'
    simp only [Matrix.of_apply]
    rw [towerLevelLineSum_entry_eq_zero_of_level_zero b U hj _ _ _ _ hp, Complex.ofReal_zero]
  have hcomp := multiscaleOneFormOperator_eq_submatrix_univ_of_supp
    (Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z ρ))
    hgeom hS hsep (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h)
    (fun x hx i y ↦
      cellKernelMatrix_gaugeAverageKernel_apply_of_layer_zero hgeom contourFamily U _ hx i y)
    (fun l ↦ ρ (U l)) hBS hBT hKS hKT QS QT (by rw [hQS, hQT]; ext r p; rfl) hzero
  rw [hcomp, submatrix_add]
  rfl

open scoped ComplexOrder Real

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

open scoped Matrix.Norms.L2Operator in
/-- WEAKER THAN THE PRINT, FIRST: the plaquette bound on every plaquette of the torus in the place
of (3.35) on `Ω₀` (no constraint outside `Ω₀`, p. 396).

**`Δ_a↾Ω₀ + Δ' - Ξ` is invertible with decaying blocks on a first domain**: the `Ω₀` form of
`exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette` (the same REDUCTION to the
bound of the multiplier of `Ξ`, the same reading of the print's averages, constants and premises
there), for the operator on `S = Ω₀ ⊇ Ω₁`, `dist(Sᶜ, Ω₁) > 1`, with Dirichlet conditions on `Sᶜ`
(T. Bałaban, CMP 99 (1985), 389, (3.26)–(3.27), p. 395). At `φ = 0` the operator is `Δ_a↾Ω₀` of
(3.27), `Δ` the Hessian of the action, and the bound is the first inequality of (3.46) with
`(L^j η)²` written `ℓ(y) ℓ(z)` (p. 398) and `layerDist` for `d(y, y')`. -/
theorem exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette_on [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₀ t : ℝ, 0 < K₀ ∧ 0 < t ∧ ∃ Bs εs ϱs : ℝ, ∃ νs : ℕ, 0 < Bs ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
      0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
    ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
          fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
            (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ)) →
    ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
    ∀ QbS : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      QbS = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      IsUnit (multiscaleOneFormOperator S L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          QbS a + (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val) ∧
      ∀ y z : ι → ZMod (towerSize L N K), layerCorner L k Ω z = z →
        blockNorm (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
          (fun i : BondOn S κ ↦ layerCorner L k Ω i.1.1.1)
          (diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) *
            (multiscaleOneFormOperator S L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω
                (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) QbS a +
              (hessianCurlDefect b τ htr hb W - Ξ).submatrix Subtype.val Subtype.val)⁻¹ *
            diagonal (fun i : BondOn S κ ↦ (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
          2 * (4 * K₀) * Real.exp (2 * Fintype.card ι * t) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z)) := by
  have hL2 : 2 ≤ L := by omega
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γa, _, ϱa, εa, hγa, _, hεa, Ha⟩ :=
    exists_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_mulVec_sq_le_of_plaquette_map
      (ι := ι) 𝒜 hCad hρ hL2 ha
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨K₀, c_g, c_K, lam, lamK, ϱK, εK, hK₀, hcg, hcK, hlam, hlamK, -, hεK, H⟩ :=
    hΦ.exists_isUnit_and_blockNorm_inv_add_le_of_rows_submatrix hγ hε₀ hC hCad hρ hL2 ha
  obtain ⟨ν, ϱν, hν, hνl, hνK, -, Hν⟩ := exists_rate_forall_log_div_sub_one_le hd hL1 hlam hlamK
  obtain ⟨cH, CΞ, hcH, hCΞ, α₁, ϱ₂, ν₁, hα₁, HE⟩ :=
    exists_isHermitian_and_supForm_hessianCurlDefect_sub_of_plaquette b τ htr hb (ι := ι)
      (κ := κ) hL
  have hK4 : 0 < (4 * K₀)⁻¹ := inv_pos.2 (by positivity)
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  obtain ⟨q₂, ε₃, B₀, hq₂, -, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH hCΞ one_pos
  obtain ⟨_KQ, _CΞ', -, -, H7⟩ := exists_towerLevelLineSum_rows_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL one_pos
  obtain ⟨α₂, ϱ₃, ν₂, hα₂, H7q⟩ := H7 q₂ hq₂
  have hεs : 0 < min (min εK α₁) (min α₂ ε₃) := lt_min (lt_min hεK hα₁) (lt_min hα₂ hε₃)
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := (4 * K₀)⁻¹ / 4) (ε₀ := min (min εK α₁) (min α₂ ε₃))
    (e₀ := cH * min (min εK α₁) (min α₂ ε₃) + CΞ * B₀)
    (β := 4 * Fintype.card ι * (L : ℝ) ^ 2)
    (C := 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν (div_pos hK4 four_pos) hεs.le
    (add_nonneg (mul_nonneg hcH hεs.le) (mul_nonneg hCΞ hB₀.le)) (by positivity) hCad
    (by positivity) (by positivity) (by positivity) (by positivity) hκν
  refine ⟨K₀, t, hK₀, ht0, B₀, min (min (min εK α₁) (min α₂ ε₃)) εa,
    max (max (max ϱK ϱν) (max (max ϱ₂ ϱ₃)
      (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L))) ϱa,
    max (max ν₁ ν₂) (12 * L + 16 * Fintype.card ι + 16), hB₀, lt_min hεs hεa,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs'' hW φm Bφ hBφ0 hBφ hφ hφr Ξ hΞ S hS hsepS
      QbS hQbS ↦ ?_⟩
  subst hQbS
  have hεs' : ε ≤ min (min εK α₁) (min α₂ ε₃) := hεs''.trans (min_le_left _ _)
  have hεa' : ε ≤ εa := hεs''.trans (min_le_right _ _)
  simp only [max_le_iff] at hϱ hN
  obtain ⟨⟨⟨hϱK, hϱν⟩, ⟨hϱ₂, hϱ₃⟩, hϱR⟩, hϱa⟩ := hϱ
  obtain ⟨⟨hN₁, hN₂⟩, hN₃⟩ := hN
  have hεK' : ε ≤ εK := hεs'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεα₁ : ε ≤ α₁ := hεs'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεα₂ : ε ≤ α₂ := hεs'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₃ : ε ≤ ε₃ := hεs'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN₃
  have hW2 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₂ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hεα₂ (sq_nonneg _))
  have Hc := H7q N K k Ω hgeom hkK hN₂ ϱ hϱ₃ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW2 _ rfl
  have He := HE N K k Ω hgeom hkK hN₁ ϱ hϱ₂ hsep W ε hε0 hεα₁ hW φm Bφ hBφ0 hφ hφr Ξ hΞ
  obtain ⟨hrl, hrc⟩ := Hν ϱ hϱν
  have he0 : 0 ≤ cH * ε + CΞ * Bφ := add_nonneg (mul_nonneg hcH hε0) (mul_nonneg hCΞ hBφ0)
  have he1 : cH * ε + CΞ * Bφ ≤ cH * min (min εK α₁) (min α₂ ε₃) + CΞ * B₀ :=
    add_le_add (mul_le_mul_of_nonneg_left hεs' hcH) (mul_le_mul_of_nonneg_left hBφ hCΞ)
  have hH := H N K k Ω univ.toList hgeom hkK (Nat.zero_le _) hV.2.2.1 (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ hϱK hsep contourFamily isContourChoice_contourFamily
    W ε hε0 hεK' hW (2 * (Fintype.card ι + 1) * L) hϱR ν hν hrc ν hν hνl hνK hrl hrc _ q₂
    Hc.1 Hc.2.1 (hessianCurlDefect b τ htr hb W - Ξ) (cH * ε + CΞ * Bφ) he0 He.1 He.2
    (HQ ε Bφ hε0 hεε₃ hBφ0 hBφ) t ht0.le ht1 htν (HB ε _ hε0 hεs' he0 he1) S
  have hsepa : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱa * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hϱa (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  obtain ⟨-, hQa, hKa⟩ := Ha N K k Ω hgeom hkK hsepa univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily W ε hε0
    hεa' hW
  rw [multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ b 𝒜 hgeom W ha.le hγa hQa
    (fun S' hS' ↦ (hKa S' hS').1) S hS hsepS _ rfl _ rfl]
  exact hH

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_lineMass_submatrix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_lineMass_submatrix

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_rows_submatrix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_isUnit_and_blockNorm_inv_add_le_of_rows_submatrix

/-- info:
'LatticeGauge.Multiscale.multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ

/-- info:
'LatticeGauge.Multiscale.exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette_on'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isUnit_and_blockNorm_inv_hessianCurlDefect_sub_le_of_plaquette_on
