/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapCurlFormSymm
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.MatrixPairing

/-!
# CMP 102b (88): the derivative of the second term of `V` through the linearising map

T. Bałaban, CMP 102 (1985) 277, (87)–(88) (D.md:89–97): the second term `⟨A′, Δ_n H D(A′)⟩` of
`V`, whose functional derivative is the four lines of (88), all bounded by
`O(1) ε₃² (L^j η)^{-3}` on `Ω_j` ("Applying the inequalities (3.132) from [5], (55), (73) …",
D.md:97). At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is
owed.

* `exists_hasFDerivAt_curlForm_pairing_towerFlatVariationalH_linearizingMap` (**(88) through the
  chain rule**, RV107 A2 (a) for (88)): for every continuous linear `τ`, the functional
  `B′ ↦ τ ⟨B′, Δ₁ H D(B′)⟩` has at `A′` the derivative
  `δ ↦ τ ⟨A′, Δ₁ H D′(A′) δ⟩ + τ ⟨δ, Δ₁ H D(A′)⟩` (`Matrix.hasFDerivAt_map_sum_mul_sum_smul`;
  `D` holomorphic on the ball, `towerFlatLinearizingMap_spec`), and at `δ = δ_l u` it is at most
  `‖τ‖ B ‖A′‖² ℓ(l)^{-3} ‖u‖`: the first term by P4c (lines 3–4 of (88), through `D′`), the
  second by P4a with (55) (lines 1–2 of (88): `‖Δ₁ H w‖ ≤ B₁ ‖w‖ ℓ^{-3}`, `‖D(A′)‖ ≤ K₂ ‖A′‖²`).
  The pairing is `τ (∑_l A(l) (Δ₁ B)(l))` for any continuous linear `τ` (no trace property is used);
  `Δ₁ = ½ Cᴴ C` on the whole torus (the restricted `Δ₁^c` of a proper `Ω₀` and the identification
  of `Δ₁` with the operator of the trace pairing of `DomainActionVariation` are not here).
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

open Matrix

/-- **CMP 102b (88) through the chain rule, with its bound** ((87)–(88), D.md:89–97; at the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed): there are
`a > 0`, `B ≥ 0` and `ϱ₀`, depending on `d`, `L ≥ 2` and `A` only, such that for every tower with
`2 (R + 1) ≤ L N`, every depth, every domain sequence with `ϱ ≥ ϱ₀`, every complete axial order,
every `A′` of the layered ball of radius `a` and every continuous linear `τ`, the functional
`B′ ↦ τ ⟨B′, Δ₁ H D(B′)⟩` (`Δ₁ = ½ Cᴴ C`, `H` the flat `H`, `D` the linearising map of (0.4)) has
at `A′` a derivative `ℓ` with `ℓ δ = τ ⟨A′, Δ₁ H D′(A′) δ⟩ + τ ⟨δ, Δ₁ H D(A′)⟩` and
`‖ℓ (δ_l u)‖ ≤ ‖τ‖ B ‖A′‖² ℓ(l)^{-3} ‖u‖` — the print's `O(1) ε₃² (L^j η)^{-3}` for the four
lines of (88) with `ε₃ ↦ ‖A′‖` (the layered norm), `L^j η ↦ ℓ(l)`; `B = B_{P4c} + B₁ K₂` (P4a's
`B₁`, (55)'s `K₂`). ALTERNATIVE PROOF without (3.132) (as P4a, P4c). No compiled instance with a
non-vacuous separation (the instance on the two-layer sequence of
`towerFlatLinearizingMap_spec_hypotheses_separated` is owed). -/
theorem exists_hasFDerivAt_curlForm_pairing_towerFlatVariationalH_linearizingMap [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ τ : A →L[ℂ] ℂ,
        ∃ ℓ : ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ] ℂ,
          HasFDerivAt (fun B' : ScaledSup (layerCurlScaling A L K N Ω) ↦
            τ (∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
              ScaledSup.toFun B' l' *
              ∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
                (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
                    unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                  Multiscale.covariantCurlMatrix
                    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) :
                  Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
                    (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                (towerFlatLinearizingMap A L K N Ω o B')) ⟨b.1.1, b.1.2⟩)) ℓ A' ∧
          (∀ δ, ℓ δ =
            τ (∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
              ScaledSup.toFun A' l' *
              ∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
                (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
                    unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                  Multiscale.covariantCurlMatrix
                    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) :
                  Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
                    (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A' δ)) ⟨b.1.1, b.1.2⟩) +
            τ (∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
              ScaledSup.toFun δ l' *
              ∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
                (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
                  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
                    unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
                  Multiscale.covariantCurlMatrix
                    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) :
                  Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
                    (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
                ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                (towerFlatLinearizingMap A L K N Ω o A')) ⟨b.1.1, b.1.2⟩)) ∧
          ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
            ‖ℓ (ScaledSup.ofFun _ (Pi.single l u))‖ ≤
              ‖τ‖ * (B * ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le (ι := ι) (A := A) hL
  obtain ⟨B₁, ϱ₁, hB₁, H₁⟩ := exists_norm_curlForm_towerFlatVariationalH_le ι L hL
  obtain ⟨a₃, ha₃, K₂, hK₂, R₀, -, ϱ₃, -, hspec⟩ := towerFlatLinearizingMap_spec (ι := ι) A L hL
  refine ⟨min a a₃, lt_min ha ha₃, B + B₁ * K₂, by positivity, max ϱ₀ (max ϱ₁ ϱ₃),
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' τ ↦ ?_⟩
  have hϱ0 : ϱ₀ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ1 : ϱ₁ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ3 : ϱ₃ ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hA3 : A' ∈ Metric.ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) a₃ :=
    mem_ball_zero_iff.2 (hA'.trans_le (min_le_right _ _))
  have hsp := hspec ϱ hϱ3 N K Mc Ω hΩ hN o ho ho'
  have hD : HasFDerivAt (towerFlatLinearizingMap A L K N Ω o)
      (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A') A' :=
    (hsp.1 A' hA3).differentiableAt.hasFDerivAt
  have hY : HasFDerivAt (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
      ScaledSup.toFun (towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o z)))
      (((ScaledSup.equiv (layerCurlScaling A L K N Ω) :
          ScaledSup (layerCurlScaling A L K N Ω) ≃L[ℂ] _) :
        ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ] _).comp
        ((towerFlatVariationalH A L K N Ω o).comp
          (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A'))) A' :=
    (ScaledSup.equiv (layerCurlScaling A L K N Ω)).hasFDerivAt.comp A'
      ((towerFlatVariationalH A L K N Ω o).hasFDerivAt.comp A' hD)
  have hX : HasFDerivAt (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦ ScaledSup.toFun z)
      ((ScaledSup.equiv (layerCurlScaling A L K N Ω) :
          ScaledSup (layerCurlScaling A L K N Ω) ≃L[ℂ] _) :
        ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ] _) A' :=
    (ScaledSup.equiv (layerCurlScaling A L K N Ω)).hasFDerivAt
  -- `Δ₁` read on the links
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Matrix (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticeLink (ι → ZMod (towerSize L N K)) ι) ℂ, ∀ l' l'',
      Δ l' l'' =
        (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
          Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) :
          Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
            (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ())
          ((l''.site, l''.dir), ()) := ⟨_, fun _ _ ↦ rfl⟩
  have hre : ∀ (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (l' : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      ∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
        (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
          Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) :
          Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
            (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
          Z ⟨b.1.1, b.1.2⟩ =
        ∑ l'' : LatticeLink (ι → ZMod (towerSize L N K)) ι, Δ l' l'' • Z l'' := fun Z l' ↦
    (Fintype.sum_equiv (LatticeLink.equivProd.trans (Equiv.prodPUnit _).symm)
      (fun l'' ↦ Δ l' l'' • Z l'')
      (fun b : ((ι → ZMod (towerSize L N K)) × ι) × Unit ↦
        (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
          Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) :
          Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
            (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
          Z ⟨b.1.1, b.1.2⟩) (fun l'' ↦ by rw [hΔ]; rfl)).symm
  obtain ⟨ℓ₀, hℓ₀, hval⟩ := Matrix.hasFDerivAt_map_sum_mul_sum_smul Δ τ hX hY
  have hval2 := fun δ ↦ (hval δ).trans (congrArg₂ (· + ·)
    (congrArg τ (Finset.sum_congr rfl fun l' _ ↦ congrArg (_ * ·) (hre _ l').symm))
    (congrArg τ (Finset.sum_congr rfl fun l' _ ↦ congrArg (_ * ·) (hre _ l').symm)))
  refine ⟨ℓ₀, hℓ₀.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ congrArg τ
    (Finset.sum_congr rfl fun l' _ ↦ congrArg (_ * ·) (hre _ l'))), hval2, fun l u ↦ ?_⟩
  rw [hval2]
  have hℓl : 0 < Multiscale.layerScale L K Ω l.site :=
    Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω) l.site
  have h1 := (H ϱ hϱ0 N K Mc Ω hΩ hN o ho ho' A' (hA'.trans_le (min_le_left _ _)) l u).1
  have h2 : ‖∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          ScaledSup.toFun (ScaledSup.ofFun (layerCurlScaling A L K N Ω) (Pi.single l u)) l' *
          ∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
            (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
                unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
              Multiscale.covariantCurlMatrix
                (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) :
              Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
                (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ) ((l'.site, l'.dir), ()) b •
            ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                (towerFlatLinearizingMap A L K N Ω o A')) ⟨b.1.1, b.1.2⟩‖ ≤
      B₁ * K₂ * ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
    rw [ScaledSup.toFun_ofFun, Fintype.sum_eq_single l]
    swap
    · intro l' hl'
      rw [Pi.single_eq_of_ne hl', zero_mul]
    rw [Pi.single_eq_same]
    have hP4a := H₁ ϱ hϱ1 N K Mc Ω hΩ o ho ho' A (towerFlatLinearizingMap A L K N Ω o A') l
    have hDn := (hsp.2.1 A' hA3).2.1
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hP4a (norm_nonneg _)).trans ?_)
    calc ‖u‖ * (B₁ * ‖towerFlatLinearizingMap A L K N Ω o A'‖ *
          (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹)
        ≤ ‖u‖ * (B₁ * (K₂ * ‖A'‖ ^ 2) * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹) := by
          gcongr
      _ = B₁ * K₂ * ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by ring
  refine ((norm_add_le _ _).trans (add_le_add
    ((τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))
    ((τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))))).trans_eq ?_
  ring

end LatticeGauge
