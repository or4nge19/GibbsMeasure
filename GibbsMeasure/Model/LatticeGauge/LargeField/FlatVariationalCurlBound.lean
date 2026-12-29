/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatVariationalKronecker

/-!
# The `(-3)` bound of the curl form on the variational `H`: CMP 102b P4a at `U₀ = 1`

T. Bałaban, CMP 102 (1985) 277, (87)–(88) (D.md:89–97, journal p. 291): the first line of (88),
`Q* (Q G Q*)⁻¹ (L^{j(·)}η)⁻¹ D(A′) - Q* a (L^{j(·)}η)⁻¹ D(A′) = Δ_π H D(A′)`, is estimated by
`O(1) ε₃² (L^j η)⁻³` on `Ω_j` ("applying the inequalities (3.132) from [5], (55), (73)"). By (55)
the datum `D(A′)` is dimensionless, `|D(A′)| ≤ 4 C₂ ε₃²`, so the estimate is the LINEAR bound
`|Δ_π H (L^{j(·)}η)⁻¹ X| ≤ O(1) (L^j η)⁻³ sup |X|` on `Ω_j`, i.e. `≤ O(1) ℓ(b)⁻³ sup |X|` at every
link `b`, `ℓ = layerScale`. In the carrier's units (line SUMS, `m_c = L^{j(c)}`, η = 1) the
datum is `X_c = m_c^d w_c` (`towerFlatVariationalH`), and the curl form is `Δ₁ = ½ Cᴴ C`.

* `Multiscale.exists_sum_mul_norm_curlForm_flatVariationalH_mulVec_le`: on every torus, for
  separated domains (`ϱ ≥ ϱ₀`) and every complete axial order, the kernel of `Δ₁ H` at one colour
  satisfies `∑_c m_c^d |(Δ₁ H)(b, c)| ≤ B ℓ(b)⁻³`, with `B`, `ϱ₀` depending on `d` and `L` only.
* `exists_norm_curlForm_towerFlatVariationalH_le` (**P4a**): on every domain sequence with
  `ϱ ≥ ϱ₀`, for every `C*`-algebra `A` of field values and every datum `w` of the retained rows,
  `‖(Δ₁ H w)(l)‖ ≤ B ‖w‖ ℓ(l)⁻³` (`Δ₁` acting on `A`-valued `1`-forms through its one-colour
  kernel); `B`, `ϱ₀` are chosen before the volume, the depth, the domains, `A` and `w`.
* `exists_norm_curlForm_towerFlatVariationalH_le_univ`: the instance at the whole torus.

SCOPE: this is the flat P4a (`U₀ = 1`); the regular-background form needs CMP 99b at `U ≠ 1`
((3.132) at a regular `U₀`, (137)–(140)) and is owed.

ALTERNATIVE PROOF (the printed exponent, constants from `d`, `L` only, every torus): the print's
route is (87) and the kernel (3.132) of `(Q G Q*)⁻¹` (carrier: `exists_blockNorm_scale_mul_inv_
lineCovariance_mul_scale_le`, whose proof needs `3 L^k < n`, i.e. coarsest side `N ≥ 4` on a
tower — a restriction of the carrier's proof of (3.132), not of the background). Here the kernel of
`Δ₁ H` comes from the `∂*∂` entry of (161) (`exists_norm_euclideanField_le_sum_of_isMinimizer`,
third clause, on every torus through the fourfold cover): `|(Δ₁ H)(b, c)| ≤ B₀ ℓ(b)⁻² m_c^{-d-1}
e^{-δ₀ D}`, and the count of the coarse bonds `∑_c m_c⁻¹ (D + 1) e^{-δ₀ D} ≤ C ℓ(b)⁻¹`
(`sum_inv_mul_exp_neg_layerDist_anchor_le_layerScale`, (162)). The exponent `-3` is the printed one.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

attribute [local instance] instDecidableEqLevelBondRows

variable (ι) in
/-- **The `(-3)` kernel bound of the curl form on the variational `H`** (CMP 102b (87)–(88),
D.md:97, at `U₀ = 1`; ALTERNATIVE PROOF through the `∂*∂` entry of (161)): there are `B ≥ 0`, `ϱ₀`,
depending on `d` and `L ≥ 2` only, such that on every torus, for separated domains (`ϱ ≥ ϱ₀`)
and every complete axial order `o`, the columns of `Δ₁ H` (`Δ₁ = ½ Cᴴ C` at one colour,
`H = flatVariationalH`) satisfy `∑_c m_c^d |(Δ₁ H)((x, ν), c)| ≤ B ℓ(x)⁻³`, `m_c = L^{j(c)}`. -/
theorem exists_sum_mul_norm_curlForm_flatVariationalH_mulVec_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ B ϱ₀ : ℝ, 0 ≤ B ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (x : ι → ZMod n) (ν : ι),
        ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι *
            ‖((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
              (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
              covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)) *ᵥ
              fun b ↦ flatVariationalH Unit o L k Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ()))
                ((x, ν), ())‖ ≤
          B * (layerScale L k Ω x ^ 3)⁻¹ := by
  obtain ⟨B₀, δ₀, ϱ₀, hB₀, hδ₀, H⟩ := exists_norm_euclideanField_le_sum_of_isMinimizer ι hL
  obtain ⟨ϱP, HP⟩ := exists_posDef_multiscaleOneFormOperator_one ι (by omega : 1 ≤ L) one_pos
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hS := layerSumConst_nonneg (Fintype.card ι) L (δ₀ / 4)
  have hC0 : 0 ≤ 2 * Fintype.card ι * (L * (1 + 2 / δ₀) *
      layerSumConst (Fintype.card ι) L (δ₀ / 4)) := by positivity
  refine ⟨B₀ * (2 * Fintype.card ι * (L * (1 + 2 / δ₀) *
      layerSumConst (Fintype.card ι) L (δ₀ / 4))),
    max (max ϱ₀ ϱP) (2 + 16 * Fintype.card ι * Real.log L / δ₀),
    mul_nonneg hB₀ hC0, fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep x ν ↦ ?_⟩
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱP : ϱP ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱc : 2 + 16 * Fintype.card ι * Real.log L / δ₀ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hX : 0 ≤ 16 * Fintype.card ι * Real.log L / δ₀ := by positivity
  have hϱ1 : 1 < ϱ := by linarith
  have hcond : 2 * Fintype.card ι * Real.log L ≤ δ₀ / 4 / 2 * (ϱ - 1) := by
    have h : 16 * Fintype.card ι * Real.log L / δ₀ ≤ ϱ - 1 := by linarith
    rw [div_le_iff₀ hδ₀] at h
    linarith
  have hγ₀ := cellBound_one_pos (ι := ι) (one_pos : (0 : ℝ) < 1)
  have hQ₀ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
      (layerCellSumMatrix o L k Ω 1) 1 (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  have hKQ₀ := isUnit_cornerGreenSq_layerCellSumMatrix univ
    (isUnit_multiscaleOperatorOn hgeom zero_le_one hγ₀ hQ₀ univ)
  have hT := HP ϱ hϱP n k Ω o hgeom ho ho' hsep Unit
  have hls := fun B ↦ isLeast_constrainedMinimizer_multiscaleOneFormOperator_one hgeom ho ho'
    zero_le_one hγ₀ hQ₀ hKQ₀ (fun _ ↦ Iff.rfl) hT B
  have hcol (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
      flatVariationalH Unit o L k Ω *ᵥ Pi.single (c, ()) 1 =
        fun b ↦ flatVariationalH Unit o L k Ω b (c, ()) := by
    rw [mulVec_single_one]
    rfl
  -- the kernel of `Δ₁ H` from the `∂*∂` entry of (161) at the unit datum `δ_c`
  have hker (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
      ‖((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)) *ᵥ
          fun b ↦ flatVariationalH Unit o L k Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ())) ((x, ν), ())‖ ≤
        B₀ * (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ := by
    have hmin := hls (Pi.single (c, ()) 1)
    have hH := (H ϱ hϱ₀ n k Ω o hgeom ho ho' hsep Unit (Pi.single (c, ()) 1)
      (flatVariationalH Unit o L k Ω *ᵥ Pi.single (c, ()) 1)
      hmin.1.1 hmin.1.2 (fun A' hA' hRA' ↦ hmin.2.1.2 ⟨A', ⟨hA', hRA'⟩, rfl⟩) x ν).2.2.1
    simp only [sqrt_sum_norm_single_unit_sq, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, ite_true] at hH
    rw [norm_euclideanField_unit, hcol] at hH
    exact hH
  calc ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι *
          ‖((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
            (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)) *ᵥ
            fun b ↦ flatVariationalH Unit o L k Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ()))
              ((x, ν), ())‖
      ≤ ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          B₀ * (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
            ((layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
              (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) + 1) *
            Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
              (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))))) := by
        refine sum_le_sum fun c _ ↦ ?_
        have hm : (0 : ℝ) < (L : ℝ) ^ (c.1.1.1 : ℕ) := pow_pos (by positivity) _
        have hmd : ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι ≠ 0 := (pow_pos hm _).ne'
        have hk := hker c
        set D := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) with hD
        have hD0 : 0 ≤ D := layerDist_nonneg (Nat.cast_nonneg L) _ _
        have he := Real.exp_pos (-(δ₀ * D))
        calc _ ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι *
              (B₀ * (layerScale L k Ω x ^ 2)⁻¹ *
                (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * Real.exp (-(δ₀ * D)) *
                ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) :=
              mul_le_mul_of_nonneg_left hk (pow_pos hm _).le
          _ = (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι *
                (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
              (B₀ * (layerScale L k Ω x ^ 2)⁻¹ *
                (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * Real.exp (-(δ₀ * D)))) := by ring
          _ = B₀ * (layerScale L k Ω x ^ 2)⁻¹ *
                (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * Real.exp (-(δ₀ * D))) := by
              rw [mul_inv_cancel₀ hmd, one_mul]
          _ ≤ B₀ * (layerScale L k Ω x ^ 2)⁻¹ *
                (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * ((D + 1) * Real.exp (-(δ₀ * D)))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
                (inv_nonneg.2 hm.le)) (by positivity)
              nlinarith
    _ = B₀ * (layerScale L k Ω x ^ 2)⁻¹ * ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
            ((layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
              (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) + 1) *
            Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
              (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))))) :=
        (mul_sum _ _ _).symm
    _ ≤ B₀ * (layerScale L k Ω x ^ 2)⁻¹ * ((layerScale L k Ω x)⁻¹ *
          (2 * Fintype.card ι * (L * (1 + 2 / δ₀) * layerSumConst (Fintype.card ι) L (δ₀ / 4)))) :=
        mul_le_mul_of_nonneg_left
          (sum_inv_mul_exp_neg_layerDist_anchor_le_layerScale hgeom hϱ1 hsep hδ₀ hcond x)
          (by positivity)
    _ = B₀ * (2 * Fintype.card ι * (L * (1 + 2 / δ₀) *
          layerSumConst (Fintype.card ι) L (δ₀ / 4))) * (layerScale L k Ω x ^ 3)⁻¹ := by
        ring

end LatticeGauge.Multiscale

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

universe u

variable (ι L) in
/-- **CMP 102b P4a at `U₀ = 1` on the tower `H`** (the first line of (88), D.md:97, journal p. 291:
`|Δ_π H (L^{j(·)}η)⁻¹ D| ≤ O(1) ε₃² (L^j η)⁻³` on `Ω_j`, with `|D| ≤ 4 C₂ ε₃²` by (55)): there are
`B ≥ 0` and `ϱ₀`, depending on `d` and `L ≥ 2` only, such that on every domain sequence separated
by `ϱ ≥ ϱ₀` (every coarsest side `N`, depth `K`, cube side `Mc`), for every complete axial order
`o`, every `C*`-algebra `A` of field values and every datum `w` of the retained rows, the flat curl
form `Δ₁ = ½ Cᴴ C` (its one-colour kernel acting on `A`-valued `1`-forms) of `H w`
(`towerFlatVariationalH`, Bałaban's `H (L^{j(·)}η)⁻¹ D` with `D = w`) satisfies
`‖(Δ₁ H w)(l)‖ ≤ B ‖w‖ ℓ(l)⁻³`, `ℓ = layerScale`: the `(-3)` norm of the print. ALTERNATIVE PROOF
(the `∂*∂` entry of (161), `Multiscale.exists_sum_mul_norm_curlForm_flatVariationalH_mulVec_le`);
the print's route through (3.132) needs `N ≥ 4` on the carrier. This is the flat P4a (`U₀ = 1`);
the regular-background form needs CMP 99b at `U ≠ 1` ((3.132) at a regular `U₀`, (137)–(140)):
owed. -/
theorem exists_norm_curlForm_towerFlatVariationalH_le [Nonempty ι] (hL : 2 ≤ L) :
    ∃ B ϱ₀ : ℝ, 0 ≤ B ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
    ∀ (A : Type u) [CStarAlgebra A] [FiniteDimensional ℂ A]
      (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      ‖∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
          (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) :
            Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
              (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ)
            ((l.site, l.dir), ()) b •
          ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨b.1.1, b.1.2⟩‖ ≤
        B * ‖w‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := by
  obtain ⟨B, ϱ₀, hB, H⟩ := Multiscale.exists_sum_mul_norm_curlForm_flatVariationalH_mulVec_le ι hL
  refine ⟨B, ϱ₀, hB, fun ϱ hϱ N K Mc _ Ω hΩ o ho ho' A _ _ w l ↦ ?_⟩
  have hk := H ϱ hϱ (towerSize L N K) K Ω o hΩ.isMultiscaleGeometry ho ho'
    hΩ.separated_of_one_le l.site l.dir
  set Δ := ((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
    (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
    Multiscale.covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1)
    with hΔ
  obtain ⟨g, hg⟩ : ∃ g : Multiscale.LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω →
      ℝ, ∀ c, g c = ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι *
        ‖(Δ *ᵥ fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ()))
          ((l.site, l.dir), ())‖ := ⟨_, fun _ ↦ rfl⟩
  have hg0 : ∀ c, 0 ≤ g c := fun c ↦ by rw [hg]; positivity
  have hk' : ∑ c, g c ≤ B * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := by
    simp only [hg]
    exact hk
  have hexp : (∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
      Δ ((l.site, l.dir), ()) b •
        ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨b.1.1, b.1.2⟩) =
      ∑ j, ∑ β : retainedBonds L N K Ω j,
        (((L : ℂ) ^ (K - (j : ℕ))) ^ Fintype.card ι *
          (Δ *ᵥ fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩
            (retainedLevelBond hΩ j β, ())) ((l.site, l.dir), ())) • w j β := by
    simp only [towerFlatVariationalH_apply hΩ o w, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ mul_left_comm _ _ _
  rw [hexp]
  calc ‖∑ j, ∑ β : retainedBonds L N K Ω j,
        (((L : ℂ) ^ (K - (j : ℕ))) ^ Fintype.card ι *
          (Δ *ᵥ fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩
            (retainedLevelBond hΩ j β, ())) ((l.site, l.dir), ())) • w j β‖
      ≤ ∑ j, ∑ β : retainedBonds L N K Ω j,
          ‖(((L : ℂ) ^ (K - (j : ℕ))) ^ Fintype.card ι *
            (Δ *ᵥ fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩
              (retainedLevelBond hΩ j β, ())) ((l.site, l.dir), ())) • w j β‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ norm_sum_le _ _)
    _ ≤ ∑ j, ∑ β : retainedBonds L N K Ω j, g (retainedLevelBond hΩ j β) * ‖w‖ :=
        sum_le_sum fun j _ ↦ sum_le_sum fun β _ ↦ by
          rw [hg, norm_smul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left
            ((norm_le_pi_norm (w j) β).trans (norm_le_pi_norm w j)) (by positivity)
    _ = (∑ j, ∑ β : retainedBonds L N K Ω j, g (retainedLevelBond hΩ j β)) * ‖w‖ := by
        simp only [Finset.sum_mul]
    _ ≤ (∑ c, g c) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (sum_retainedLevelBond_le hΩ g hg0) (norm_nonneg _)
    _ ≤ B * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖w‖ :=
        mul_le_mul_of_nonneg_right hk' (norm_nonneg _)
    _ = B * ‖w‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := by ring

variable (ι L) in
/-- **Witness of P4a's hypotheses: the whole torus** (`Ω_j = T` for every `j` is a domain sequence
at every separation; the sorted order of the axes is complete and without repetition): with the
constants of `exists_norm_curlForm_towerFlatVariationalH_le`, on every tower (every `N`, `K`) and
for every datum `w`, `‖(Δ₁ H w)(l)‖ ≤ B ‖w‖ ℓ(l)⁻³` with `ℓ(l) = L^K`. -/
theorem exists_norm_curlForm_towerFlatVariationalH_le_univ [Nonempty ι] (hL : 2 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N K : ℕ) [NeZero N] (A : Type u) [CStarAlgebra A]
      [FiniteDimensional ℂ A]
      (w : (j : Fin (K + 1)) →
        retainedBonds L N K (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) j → A)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      ‖∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
          (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) :
            Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
              (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ)
            ((l.site, l.dir), ()) b •
          ScaledSup.toFun (towerFlatVariationalH A L K N (fun _ ↦ univ)
            ((univ : Finset ι).sort (· ≤ ·)) w) ⟨b.1.1, b.1.2⟩‖ ≤
        B * ‖w‖ * (Multiscale.layerScale L K (fun _ ↦ univ) l.site ^ 3)⁻¹ := by
  obtain ⟨B, ϱ₀, hB, H⟩ := exists_norm_curlForm_towerFlatVariationalH_le ι L hL
  refine ⟨B, hB, fun N K _ A _ _ w l ↦ ?_⟩
  have hΩ : IsDomainSequence L N K 1 ϱ₀
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) :=
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y, fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
  exact H ϱ₀ le_rfl N K 1 _ hΩ _ (Finset.sort_nodup _ _)
    (fun μ ↦ (Finset.mem_sort _).2 (Finset.mem_univ μ)) A w l

end LatticeGauge
