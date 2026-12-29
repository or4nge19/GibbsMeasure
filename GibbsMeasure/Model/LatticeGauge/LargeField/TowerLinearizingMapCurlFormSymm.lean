/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapCurlForm
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.SymmPairing

/-!
# (89) as the derivative of the third term of `V`: the symmetry of `Δ₁` and of the trace pairing

T. Bałaban, CMP 102 (1985) 277, (80), (89) (D.md:49, :99–105): the third term of `V(A′)` is
`½ ⟨H D(A′), Δ H D(A′)⟩` and its functional derivative is printed as `𝔇*(A′) H* Δ H D(A′)`, i.e.
the derivative in the direction `δ` is `⟨H D(A′), Δ H D′(A′) δ⟩` — the two terms of the product
rule are equal because `Δ` is real symmetric and the trace pairing is symmetric. At the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

* `Multiscale.star_covariantStep_one_apply`: the covariant differences at `U = 1` are real;
* `Multiscale.isSymm_curlForm_one`: `Δ₁ = ½ Cᴴ C` at `U = 1` is symmetric (`Δ₁ᵀ = Δ₁`);
* `exists_hasFDerivAt_half_curlForm_towerFlatVariationalH_linearizingMap`: **P4c in the print's form
  of (89)** — for every trace `τ`, `B′ ↦ ½ τ ⟨H D(B′), Δ₁ H D(B′)⟩` has at `A′` the derivative
  `δ ↦ τ ⟨H D(A′), Δ₁ H D′(A′) δ⟩`, bounded at `δ = δ_l u` by `‖τ‖ B ‖A′‖³ ℓ(l)^{-3} ‖u‖` — the
  `O(1) ε₃³ (L^j η)^{-3}` after (89) of the READING of the scan (journal p. 291; the local extract
  has `ε₃²`; READING. The lane of round 19 reports no sign between the two terms of (89) on the scan
  (journal p. 291); review RV122 could not open the scan; the extract D.md:103 shows none either.
  Used: their difference, the sign forced by (87).), by the second clause of
  `exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι X κ : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [DecidableEq X]
  [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
/-- **The covariant differences at `U = 1` are real**: every entry of `∇_μ = S_μ - 1` at the unit
field is its own conjugate (`covariantStep_one_mulVec`: the entries are `0`, `1` or `-1`). -/
theorem star_covariantStep_one_apply [Finite X] (e : ι → X) (μ : ι) (s t : X × κ) :
    star (covariantStep e
      (1 : LatticeLink X ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) μ s t) =
      covariantStep e
        (1 : LatticeLink X ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) μ s t := by
  let _ := Fintype.ofFinite X
  have h := covariantStep_one_mulVec e (Pi.single t (1 : ℂ)) μ s.1 s.2
  rw [mulVec_single_one] at h
  have h' : covariantStep e
      (1 : LatticeLink X ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) μ s t =
      (Pi.single t (1 : ℂ) : X × κ → ℂ) (s.1 + e μ, s.2) -
        (Pi.single t (1 : ℂ) : X × κ → ℂ) (s.1, s.2) := h
  have hr : ∀ y : X × κ, star ((Pi.single t (1 : ℂ) : X × κ → ℂ) y) =
      (Pi.single t (1 : ℂ) : X × κ → ℂ) y := fun y ↦ by
    by_cases hy : y = t <;> simp [hy]
  rw [h', star_sub, hr, hr]

/-- **`Δ₁ = ½ Cᴴ C` at `U = 1` is symmetric** (`Δ₁ᵀ = Δ₁`): the curl at the unit field is real
(`star_covariantStep_one_apply`), so `Cᴴ = Cᵀ` and `(Cᵀ C)ᵀ = Cᵀ C`. With the Hermitian property
this says that `Δ₁` is a real symmetric matrix on the links. -/
theorem isSymm_curlForm_one [Fintype X] (e : ι → X) :
    ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix e
        (1 : LatticeLink X ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
      covariantCurlMatrix e 1)) : Matrix ((X × ι) × κ) ((X × ι) × κ) ℂ).IsSymm := by
  have hC : (covariantCurlMatrix e
      (1 : LatticeLink X ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ =
      (covariantCurlMatrix e 1)ᵀ := by
    ext i j
    rw [conjTranspose_apply, transpose_apply]
    unfold covariantCurlMatrix
    rw [of_apply]
    split_ifs <;> rw [star_sub] <;> (try rw [star_covariantStep_one_apply]) <;>
      (try rw [star_covariantStep_one_apply]) <;> (try rw [star_zero])
  rw [hC]
  refine IsSymm.smul ?_ _
  change ((covariantCurlMatrix e
      (1 : LatticeLink X ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᵀ *
    covariantCurlMatrix e 1)ᵀ = _
  rw [transpose_mul, transpose_transpose]

end LatticeGauge.Multiscale

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- **CMP 102b P4c in the print's form of (89): the derivative of the third term of `V`** (D.md:49,
:99–105; at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is
owed): there are `a > 0`, `B ≥ 0` and `ϱ₀`, depending on `d`, `L ≥ 2` and `A` only, such that for
every tower with `2 (R + 1) ≤ L N`, every depth, every domain sequence with `ϱ ≥ ϱ₀`, every complete
axial order, every `A′` of the layered ball of radius `a` and every trace `τ` (`τ (x y) = τ (y x)`),
the third term `B′ ↦ ½ τ ⟨H D(B′), Δ₁ H D(B′)⟩` of (80) (`Δ₁ = ½ Cᴴ C`, `H` the flat `H`, `D` the
linearising map of (0.4)) has at `A′` a derivative `ℓ` with `ℓ δ = τ ⟨H D(A′), Δ₁ H D′(A′) δ⟩` — the
printed `𝔇*(A′) H* Δ H D(A′)` of (89): the two terms of the product rule are equal by the symmetry
of `Δ₁` (`Multiscale.isSymm_curlForm_one`) and of the trace pairing
(`Matrix.IsSymm.hasFDerivAt_map_sum_mul_sum_smul`) — and `‖ℓ (δ_l u)‖ ≤ ‖τ‖ B ‖A′‖³ ℓ(l)^{-3} ‖u‖`,
the `O(1) ε₃³ (L^j η)^{-3}` of the READING of the scan (journal p. 291; the local extract has `ε₃²`)
with `ε₃ ↦ ‖A′‖`, `L^j η ↦ ℓ(l)`. READING. The lane of round 19 reports no sign between the two
terms of (89) on the scan (journal p. 291); review RV122 could not open the scan; the extract
D.md:103 shows none either. Used: their difference, the sign forced by (87). ALTERNATIVE PROOF
without (3.132), as `exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le`, whose `B` this
is; its guard `2 (R + 1) ≤ L N` already forces `N ≥ 4 d + 7`, so no torus is gained here over the
(3.132) route (review RV107, LABEL 3). -/
theorem exists_hasFDerivAt_half_curlForm_towerFlatVariationalH_linearizingMap [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ τ : A →L[ℂ] ℂ, (∀ x y, τ (x * y) = τ (y * x)) →
        ∃ ℓ : ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ] ℂ,
          HasFDerivAt (fun B' : ScaledSup (layerCurlScaling A L K N Ω) ↦ (1 / 2 : ℂ) * τ
            (∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
              ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                (towerFlatLinearizingMap A L K N Ω o B')) l' *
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
          (∀ δ, ℓ δ = τ (∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
              ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                (towerFlatLinearizingMap A L K N Ω o A')) l' *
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
                  (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A' δ)) ⟨b.1.1, b.1.2⟩)) ∧
          ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
            ‖ℓ (ScaledSup.ofFun _ (Pi.single l u))‖ ≤
              ‖τ‖ * (B * ‖A'‖ ^ 3 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_norm_curlForm_terms_fderiv_towerFlatLinearizingMap_le (ι := ι) (A := A) hL
  obtain ⟨a₃, ha₃, K₂, -, R₀, -, ϱ₃, -, hspec⟩ := towerFlatLinearizingMap_spec (ι := ι) A L hL
  refine ⟨min a a₃, lt_min ha ha₃, B, hB, max ϱ₀ ϱ₃,
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' τ hτ ↦ ?_⟩
  have hD : HasFDerivAt (towerFlatLinearizingMap A L K N Ω o)
      (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A') A' :=
    ((hspec ϱ ((le_max_right _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho').1 A'
      (mem_ball_zero_iff.2 (hA'.trans_le (min_le_right _ _)))).differentiableAt.hasFDerivAt
  have hY : HasFDerivAt (fun z : ScaledSup (layerCurlScaling A L K N Ω) ↦
      ScaledSup.toFun (towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o z)))
      (((ScaledSup.equiv (layerCurlScaling A L K N Ω) :
          ScaledSup (layerCurlScaling A L K N Ω) ≃L[ℂ] _) :
        ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ] _).comp
        ((towerFlatVariationalH A L K N Ω o).comp
          (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A'))) A' :=
    (ScaledSup.equiv (layerCurlScaling A L K N Ω)).hasFDerivAt.comp A'
      ((towerFlatVariationalH A L K N Ω o).hasFDerivAt.comp A' hD)
  -- `Δ₁` read on the links, symmetric
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Matrix (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticeLink (ι → ZMod (towerSize L N K)) ι) ℂ, ∀ l' l'', Δ l' l'' =
        (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
          Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) :
          Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
            (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ)
          ((l'.site, l'.dir), ()) ((l''.site, l''.dir), ()) := ⟨_, fun _ _ ↦ rfl⟩
  have hsymm : Δ.IsSymm := IsSymm.ext fun l' l'' ↦ by
    rw [hΔ, hΔ]
    exact (Multiscale.isSymm_curlForm_one (κ := Unit)
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).apply
        ((l'.site, l'.dir), ()) ((l''.site, l''.dir), ())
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
  obtain ⟨ℓ₀, hℓ₀, hval⟩ := hsymm.hasFDerivAt_map_sum_mul_sum_smul τ hτ hY
  have hval' : ∀ δ, ((1 / 2 : ℂ) • ℓ₀) δ = τ (∑ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
        (towerFlatLinearizingMap A L K N Ω o A')) l' *
      ∑ l'' : LatticeLink (ι → ZMod (towerSize L N K)) ι, Δ l' l'' •
        ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
          (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A' δ)) l'') := fun δ ↦ by
    rw [_root_.smul_apply, hval δ, smul_eq_mul, ← mul_assoc,
      show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_mul]
    rfl
  have hval2 := fun δ ↦ (hval' δ).trans (congrArg τ
    (Finset.sum_congr rfl fun l' _ ↦ congrArg (_ * ·) (hre _ l').symm))
  refine ⟨(1 / 2 : ℂ) • ℓ₀, (hℓ₀.const_mul (1 / 2 : ℂ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ congrArg (fun S ↦ (1 / 2 : ℂ) * τ S)
      (Finset.sum_congr rfl fun l' _ ↦ congrArg (_ * ·) (hre _ l'))), hval2, fun l u ↦ ?_⟩
  rw [hval2]
  exact (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (H ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho' A'
      (hA'.trans_le (min_le_left _ _)) l u).2 (norm_nonneg _))

end LatticeGauge
