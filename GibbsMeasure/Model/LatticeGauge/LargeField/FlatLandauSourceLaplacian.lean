/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLandauSourceProposition

/-!
# The fourth entry of CMP 102b (161) and CMP 99a Proposition 3 with four entries

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277 (CMP 102b), PDF p. 303 (the extract lines cited), F.md:123 ((161),
the fourth entry "`|Δ^n HB|`") and F.md:129 (the count (162)); T. Bałaban, CMP 99 (1985) 75 (CMP
99a), PDF pp. 77, 84, 86 (the extract lines cited), C.md:39 ((1.39), "`|D*DA|, |ΔA|`") and C.md:217
((1.62)).

* `exists_norm_curlForm_add_torusDiff_flatVariationalH_col_le`: the column kernel of
  `(Δ₁ + 𝒟𝒟ᴴ) H` at one colour, from the fourth clause of the minimiser bound
  `exists_norm_euclideanField_le_sum_of_isMinimizer` at the unit datum.
* `exists_norm_curlForm_add_torusDiff_flatVariationalH_mulVec_le_colour`: the summed fourth entry
  `|(Δ₁ + 𝒟𝒟ᴴ) H B| ≤ B_H β ℓ^{-3}` for data `m_c^{-d} |B(c, i)| ≤ β`, every colour type.
* `exists_norm_le_card_mul_of_twistField_landau_laplacian`: CMP 99a Proposition 3 alongside, with
  the four entries of (1.62) without the Hölder bound; a REDUCTION to its data premise.

WEAKER THAN THE PRINT, said first: the print's `Δ` is read as the carrier's `Δ₁ + 𝒟𝒟ᴴ`
(`Δ₁ = ½ Cᴴ C`, the flat curl form of the torus, a READING of `D*D`); the operators are those of
the torus geometry; a bond carries the scale of its base point, in the hypotheses and in the
conclusions (the print: a bond belongs to `Ω_j` when one of its end-points does, A.md:27); unit
spacing.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace LatticeGauge.Multiscale

universe u

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

attribute [local instance] instDecidableEqLevelBondRows

/-- **`Δ₁ + 𝒟𝒟ᴴ` read on the `1`-form coordinates of the torus is `Δ₁ + 𝒟𝒟ᴴ` on all links.** -/
theorem curlForm_add_torusDiff_bondOn_univ_mulVec_apply {n : ℕ} [NeZero n] {κ : Type*}
    [Fintype κ] [DecidableEq κ] (u : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ)
    (s : BondOn (univ : Finset (ι → ZMod n)) κ) :
    ((((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
        covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) Subtype.val +
        (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *
        ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ) *ᵥ
        u) s =
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ) *ᵥ
        fun r ↦ u ⟨r, Or.inl (mem_univ _)⟩) s.1 := by
  rw [add_mulVec, Pi.add_apply, torusDiffMatrix_one_bondOn_univ_mul_conjTranspose_mulVec,
    submatrix_val_val_bondOn_univ_mulVec, add_mulVec, Pi.add_apply]

variable (ι) in
/-- **The entry kernel of `(Δ₁ + 𝒟𝒟ᴴ) H`** (the fourth clause "`|Δ^n HB|`" of CMP 102b (161),
F.md:123, at `U = 1`, read entrywise; the extract). At the flat background (U₀ = 1), the §F use of
CMP 102b; the regular-background form is owed. WEAKER THAN THE PRINT, said first: the print's `Δ`
is read as `Δ₁ + 𝒟𝒟ᴴ` with `Δ₁ = ½ Cᴴ C` (a READING); the torus geometry;
a bond carries the scale of its base point (the print: either end-point, A.md:27). There are
`B₀ ≥ 0`,
`δ₀ > 0`, `ϱ₀`, depending on `d` and `L ≥ 2` only, such that on every torus, for separated domains
(`ϱ ≥ ϱ₀`) and every complete axial order, the columns of `(Δ₁ + 𝒟𝒟ᴴ) H` at one colour
(`H = flatVariationalH`) satisfy
`|((Δ₁ + 𝒟𝒟ᴴ) H)((x, ν), c)| ≤ B₀ ℓ(x)⁻² m_c^{-d} e^{-δ₀ D(x̄, c₋)} m_c⁻¹`, `m_c = L^{j(c)}`: the
fourth clause of `exists_norm_euclideanField_le_sum_of_isMinimizer` at the unit datum `δ_c`,
whose column is the minimiser. -/
theorem exists_norm_curlForm_add_torusDiff_flatVariationalH_col_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) :
    ∃ B₀ δ₀ ϱ₀ : ℝ, 0 ≤ B₀ ∧ 0 < δ₀ ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (x : ι → ZMod n) (ν : ι) (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω),
        ‖((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
            (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
          torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) *
            (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ) *ᵥ
            fun b ↦ flatVariationalH Unit o L k Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ()))
              ((x, ν), ())‖ ≤
          B₀ * (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
              (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
            ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ := by
  obtain ⟨B₀, δ₀, ϱ₀, hB₀, hδ₀, H⟩ := exists_norm_euclideanField_le_sum_of_isMinimizer ι hL
  obtain ⟨ϱP, HP⟩ := exists_posDef_multiscaleOneFormOperator_one ι (by omega : 1 ≤ L) one_pos
  refine ⟨B₀, δ₀, max ϱ₀ ϱP, hB₀, hδ₀, fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep x ν c ↦ ?_⟩
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱP : ϱP ≤ ϱ := (le_max_right _ _).trans hϱ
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
  have hmin := hls (Pi.single (c, ()) 1)
  have hH := (H ϱ hϱ₀ n k Ω o hgeom ho ho' hsep Unit (Pi.single (c, ()) 1)
    (flatVariationalH Unit o L k Ω *ᵥ Pi.single (c, ()) 1)
    hmin.1.1 hmin.1.2 (fun A' hA' hRA' ↦ hmin.2.1.2 ⟨A', ⟨hA', hRA'⟩, rfl⟩) x ν).2.2.2
  simp only [sqrt_sum_norm_single_unit_sq, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ite_true] at hH
  rw [norm_euclideanField_unit, hcol] at hH
  exact hH

/-- **The colour `i` of `(Δ₁ + 𝒟𝒟ᴴ) H B` is the one-colour `(Δ₁ + 𝒟𝒟ᴴ) H` on the colour `i` of
the data** (`Δ₁ + 𝒟𝒟ᴴ` and `H` are pairs `X ⊗ₖ 1`,
`exists_half_curl_add_torusDiff_bondOn_kronecker`,
`exists_flatVariationalH_kronecker`). -/
theorem curlForm_add_torusDiff_mul_flatVariationalH_mulVec_colour_apply {n : ℕ} [NeZero n]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (o : List ι) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (Bd : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) (x : ι → ZMod n) (ν : ι) (i : κ) :
    (((((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
        covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) Subtype.val +
        (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *
        ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ) *
        flatVariationalH κ o L k Ω) *ᵥ Bd) ⟨((x, ν), i), Or.inl (mem_univ _)⟩ =
      (((((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
        covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) Subtype.val +
        (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
          (Subtype.val : {x : (ι → ZMod n) × Unit // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *
        ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
          (Subtype.val : {x : (ι → ZMod n) × Unit // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            _))ᴴ) *
        flatVariationalH Unit o L k Ω) *ᵥ fun r ↦ Bd (r.1, i))
        ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ :=
  mulVec_apply_eq_mulVec_apply_of_kronecker_one
    (exists_kronecker_one_submatrix_mul
      (exists_half_curl_add_torusDiff_bondOn_kronecker (ι := ι) (n := n) (κ := κ) (κ' := Unit))
      (exists_flatVariationalH_kronecker (ι := ι) (n := n) (κ := κ) (κ' := Unit) o L k Ω)) Bd
    (fun r ↦ Bd (r.1, i)) i () (fun _ ↦ rfl) ⟨(x, ν), Or.inl (mem_univ _)⟩

/-- **An entry of `(Δ₁ + 𝒟𝒟ᴴ) H` is the full operator on the column of `H`** (one colour). -/
theorem curlForm_add_torusDiff_mul_flatVariationalH_apply_unit {n : ℕ} [NeZero n] (o : List ι)
    (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (x : ι → ZMod n) (ν : ι)
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    ((((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
        covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) Subtype.val +
        (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
          (Subtype.val : {x : (ι → ZMod n) × Unit // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *
        ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
          (Subtype.val : {x : (ι → ZMod n) × Unit // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            _))ᴴ) *
        flatVariationalH Unit o L k Ω :
          Matrix (BondOn (univ : Finset (ι → ZMod n)) Unit)
            (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × Unit) ℂ)
        ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ()) =
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ) *ᵥ
        fun b ↦ flatVariationalH Unit o L k Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ())) ((x, ν), ()) := by
  rw [mul_apply_eq_mulVec_col]
  exact curlForm_add_torusDiff_bondOn_univ_mulVec_apply
    (fun b ↦ flatVariationalH Unit o L k Ω b (c, ())) ⟨((x, ν), ()), Or.inl (mem_univ _)⟩

variable (ι) in
/-- **The summed fourth entry of `H B` at the flat background** (the clause "`|Δ^n HB|`" of CMP 102b
(161), F.md:123, summed against the data by the count (162), F.md:129; the extract; at `U = 1`,
every colour type). At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background
form is owed. WEAKER THAN THE PRINT, said first: the print's `Δ` is read as `Δ₁ + 𝒟𝒟ᴴ` with `Δ₁ = ½
Cᴴ C` (a READING); the operators are those of the torus geometry; a bond carries the scale of its
base point (the print: either end-point, A.md:27). There are `B_H ≥ 0` and `ϱ₀`, depending on `d`
and `L ≥ 2` only and bound before the volume, the depth, the domains, the order, the colour type and
the data, such that for separated domains (`ϱ ≥ ϱ₀`), every complete axial order, every finite
colour type `κ` and all data with `m_c^{-d} |B(c, i)| ≤ β` (`m_c = L^{j(c)}`), `|(Δ₁ + 𝒟𝒟ᴴ) H B| ≤
B_H β ℓ^{-3}` entry by entry. A THEOREM: the kernel
`exists_norm_curlForm_add_torusDiff_flatVariationalH_col_le`, the colour pair
`curlForm_add_torusDiff_mul_flatVariationalH_mulVec_colour_apply` and the count
`norm_dotProduct_le_of_kernel`. Witness of the hypotheses: `B = 0`, `β = 0`. LABEL RV134-g
(verbatim): "At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is
owed. A THEOREM, certified on its statement and binders (the proof was not read): the fourth entry
`|Δ^η HB|` of CMP 102b (161) (PDF p. 303) in the carrier's layered form: for data with `m_c^{-d}
|B(c, i)| ≤ β`, `|(Δ₁ + 𝒟𝒟ᴴ) H B| ≤ B_H β ℓ(x)⁻³` at every site with its layer scale, `B_H` and `ϱ₀`
bound after the dimension type and `L` only. The print states (161) on a cube of the top scale as a
sum over the bonds `c` with the weight `e^{-δ₀ d(y₁, c₋)} (L^{j(c)} η)⁻¹ |B(c)|`; the decay in `c`
is not in this statement. READING: the print's `Δ` is `Δ₁ + 𝒟𝒟ᴴ` with `Δ₁ = ½ CᴴC`. Witness of the
hypotheses: `B = 0` only." -/
theorem exists_norm_curlForm_add_torusDiff_flatVariationalH_mulVec_le_colour [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ BH ϱ₀ : ℝ, 0 ≤ BH ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (κ : Type u) [Fintype κ] [DecidableEq κ]
        (Bd : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) (β : ℝ), 0 ≤ β →
        (∀ c i, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖Bd (c, i)‖ ≤ β) →
        ∀ x ν i, ‖((((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) Subtype.val +
            (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                _) *
            ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                _))ᴴ) *ᵥ
            (flatVariationalH κ o L k Ω *ᵥ Bd)) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          BH * β * (layerScale L k Ω x ^ 3)⁻¹ := by
  obtain ⟨B₃, δ₃, ϱW, hB₃, hδ₃, HW⟩ :=
    exists_norm_curlForm_add_torusDiff_flatVariationalH_col_le ι hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hS := layerSumConst_nonneg (Fintype.card ι) L (δ₃ / 4)
  have hK : 0 ≤ 2 * Fintype.card ι * (L * (1 + 2 / δ₃) *
      layerSumConst (Fintype.card ι) L (δ₃ / 4)) := by positivity
  refine ⟨B₃ * (2 * Fintype.card ι * (L * (1 + 2 / δ₃) *
      layerSumConst (Fintype.card ι) L (δ₃ / 4))),
    max ϱW (2 + 16 * Fintype.card ι * Real.log L / δ₃), mul_nonneg hB₃ hK,
    fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep κ _ _ Bd β hβ hBd x ν i ↦ ?_⟩
  have hϱW : ϱW ≤ ϱ := (le_max_left _ _).trans hϱ
  have hc : 2 + 16 * Fintype.card ι * Real.log L / δ₃ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hX : 0 ≤ 16 * Fintype.card ι * Real.log L / δ₃ := by positivity
  have hϱ1 : 1 < ϱ := by linarith
  have hcond : 2 * Fintype.card ι * Real.log L ≤ δ₃ / 4 / 2 * (ϱ - 1) := by
    have h : 16 * Fintype.card ι * Real.log L / δ₃ ≤ ϱ - 1 := by linarith
    rw [div_le_iff₀ hδ₃] at h
    linarith
  have hker := HW ϱ hϱW n k Ω o hgeom ho ho' hsep
  have hP : 0 ≤ (layerScale L k Ω x ^ 2)⁻¹ :=
    inv_nonneg.2 (pow_pos (layerScale_pos (by omega) x) 2).le
  rw [mulVec_mulVec, curlForm_add_torusDiff_mul_flatVariationalH_mulVec_colour_apply o L k Ω Bd
    x ν i]
  have h := norm_dotProduct_le_of_kernel hgeom hϱ1 hsep hδ₃ hcond x
    (fun q ↦ ((((((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
        covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) Subtype.val +
        (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
          (Subtype.val : {x : (ι → ZMod n) × Unit // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *
        ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
          (Subtype.val : {x : (ι → ZMod n) × Unit // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            _))ᴴ) *
        flatVariationalH Unit o L k Ω :
          Matrix (BondOn (univ : Finset (ι → ZMod n)) Unit)
            (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × Unit) ℂ))
        ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ q))
    (fun r ↦ Bd (r.1, i)) (mul_nonneg hB₃ hP) hβ
    (fun c ↦ (le_of_eq (congrArg norm
      (curlForm_add_torusDiff_mul_flatVariationalH_apply_unit o L k Ω x ν c))).trans
        (hker x ν c))
    (fun c ↦ hBd c i)
  refine h.trans (le_of_eq ?_)
  rw [← inv_pow, ← inv_pow]
  ring

variable (ι) in
/-- **CMP 99a Proposition 3 at the flat background with the four entries of (1.62), a REDUCTION to
the data premise** (C.md:51–67, :145–221, the extract; (1.39) "`|D*DA|, |ΔA| < B₁(α₀ + α₁)
(L^jη)^{-3}`", C.md:39, and (1.62), C.md:217). At the flat background (U₀ = 1), the §F use of CMP
102b; the regular-background form is owed. REDUCTION, premise named first: the data premise
`|m_c^{-d} (𝒬A)(c, i)| ≤ 2dLα₁ + C₂α₂′²` on every bond of the levels is the bound of `B₁` that the
print derives from (1.42) through (1.56) (C.md:171–173); here it is a hypothesis. WEAKER THAN THE
PRINT, said first: (1.62) without its Hölder bound; the print's `D*D` and `Δ` are read as `Δ₁ = ½ Cᴴ
C` and `Δ₁ + 𝒟𝒟ᴴ` of the torus (a READING); `α₂` enters the smallness conditions and (1.61) as `α₂′
= L³ |m| α₂` (`forall_norm_curlForm_vec_le_of_twistField`); of (1.40) only `|D*∂U₁(l)| ≤ α₀
ℓ(l₋)^{-3}` enters; `Ω₀` is the torus; a bond carries the scale of its base point (the print: either
end-point, A.md:27). There are `B ≥ 0` and `ϱ₀`, depending on `d` and `L ≥ 2` only and bound before
the volume, the depth, the domains, the order, the matrix size, the field and the constants, such
that for separated domains (`ϱ ≥ ϱ₀`), every complete axial order and every self-adjoint `m × m`
field `Y` with `A = vec Y`, under `72 d B α₂′ ≤ 1`, `50 d α₂′ ≤ 1` and (1.61) `20 d α₀ α₂′ + 2 (1 +
C₂) α₂′² ≤ α₀ + α₁`: `|D*∂ e^{iY}(l)| ≤ α₀ ℓ(l₋)^{-3}`, `|Y(l)| ≤ α₂ ℓ(l₋)^{-1}`, `ℛ 𝒟ᴴ A = 0` and
the data premise give `|A| ≤ 5dLB(α₀ + α₁) ℓ^{-1}`, `|∇A| ≤ 5dLB(α₀ + α₁) ℓ^{-2}` and `|Δ₁A|, |(Δ₁ +
𝒟𝒟ᴴ)A| ≤ 5dLB(α₀ + α₁) ℓ^{-3}` entry by entry. The other steps are theorems: (1.55) is
`forall_norm_curlForm_vec_le_of_twistField`, the four entries of `HB` are
`exists_norm_flatVariationalH_mulVec_le_colour` and
`exists_norm_curlForm_add_torusDiff_flatVariationalH_mulVec_le_colour`, (1.57)–(1.62) is
`exists_norm_le_card_mul_of_curlForm_eq_source_reset`. Witness of the hypotheses: `Y = 0`, `A = 0`,
all constants `0`. LABEL RV134-h (verbatim): "At the flat background (U₀ = 1), the §F use of CMP
102b; the regular-background form is owed. A REDUCTION, NOT counted as CMP 99a Proposition 3.
Premise, named first: the bound `2 d L α₁ + C₂ α₂′²` of `m_c^{-d} abs(𝒬A)` on EVERY bond of the
levels. It is the print's conclusion `|B₁| < 2dLα₁ + C₂α₂²` of (1.56) (PDF p. 86) for the line sums,
the linear part at `U₀ = 1` of the new average; (1.56) at the carrier's chart of the new average is
owed. GIVEN IT: the four entries of (1.60), (1.62) (`|A|`, `|∇A|`, `|D*DA|`, `|ΔA|`) with the
constant `5 d L B`, `B` and `ϱ₀` bound after the dimension type and `L` only and before the matrix
size. WEAKER THAN THE PRINT: no Hölder entry; `D*D` and `Δ` read as `Δ₁` and `Δ₁ + 𝒟𝒟ᴴ`; `α₂′ = L³
abs(m) α₂` in the smallness conditions and in (1.61), so the admissible `α₂` depends on the matrix
size; the condition `50 d α₂′ ≤ 1` is asked, which the print uses between (1.59) and (1.60) without
stating it; of (1.40) only the bound (1.9) of `D*∂U₁`; a bond at the scale of its base point; the
torus geometry; unit spacing. NOT WITNESSED beyond `Y = 0`." -/
theorem exists_norm_le_card_mul_of_twistField_landau_laplacian [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ B ϱ₀ : ℝ, 0 ≤ B ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (m : Type u) [Fintype m] [DecidableEq m]
        (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint (Matrix m m ℂ))
        (A : BondOn (univ : Finset (ι → ZMod n)) (m × m) → ℂ) (α₀ α₁ b C₂ : ℝ),
        (∀ c, A c = (Y ⟨c.1.1.1, c.1.1.2⟩ : Matrix m m ℂ) c.1.2.1 c.1.2.2) →
        0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ b → 0 ≤ C₂ →
        72 * (Fintype.card ι : ℝ) * B * ((L : ℝ) ^ 3 * Fintype.card m * b) ≤ 1 →
        50 * (Fintype.card ι : ℝ) * ((L : ℝ) ^ 3 * Fintype.card m * b) ≤ 1 →
        20 * (Fintype.card ι : ℝ) * α₀ * ((L : ℝ) ^ 3 * Fintype.card m * b) +
          2 * (1 + C₂) * ((L : ℝ) ^ 3 * Fintype.card m * b) ^ 2 ≤ α₀ + α₁ →
        (∀ l : LatticeLink (ι → ZMod n) ι,
          ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1 (twistField 1 Y) l‖ ≤
            α₀ * (layerScale L k Ω l.site ^ 3)⁻¹) →
        (∀ l : LatticeLink (ι → ZMod n) ι,
          ‖(Y l : Matrix m m ℂ)‖ ≤ b * (layerScale L k Ω l.site)⁻¹) →
        flatLandauCodiff (m × m) o L k Ω *ᵥ A = 0 →
        (∀ c i, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          ‖((levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m)))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) (m × m) → _) *ᵥ A) (c, i)‖ ≤
          2 * (Fintype.card ι : ℝ) * L * α₁ + C₂ * ((L : ℝ) ^ 3 * Fintype.card m * b) ^ 2) →
        (∀ x ν i, ‖A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (5 * (Fintype.card ι : ℝ) * L * B * (α₀ + α₁)) * (layerScale L k Ω x)⁻¹) ∧
        (∀ x ν μ i, ‖A ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
          A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
            (5 * (Fintype.card ι : ℝ) * L * B * (α₀ + α₁)) * (layerScale L k Ω x ^ 2)⁻¹) ∧
        (∀ x ν i, ‖(((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ (m × m) →L[ℂ]
                EuclideanSpace ℂ (m × m))))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) (m × m) → _)
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) (m × m) → _)) *ᵥ A)
            ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (5 * (Fintype.card ι : ℝ) * L * B * (α₀ + α₁)) * (layerScale L k Ω x ^ 3)⁻¹) ∧
        (∀ x ν i, ‖((((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m))))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) (m × m) → _) Subtype.val +
            (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m)))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) (m × m) → _)
              (Subtype.val : {x : (ι → ZMod n) × (m × m) //
                x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *
            ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m)))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) (m × m) → _)
              (Subtype.val : {x : (ι → ZMod n) × (m × m) //
                x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ) *ᵥ
            A) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (5 * (Fintype.card ι : ℝ) * L * B * (α₀ + α₁)) * (layerScale L k Ω x ^ 3)⁻¹) := by
  obtain ⟨B₀', ϱ₁, hB₀', H1⟩ := exists_norm_le_card_mul_of_curlForm_eq_source_reset ι hL
  obtain ⟨BH, ϱ₂, hBH, H2⟩ := exists_norm_flatVariationalH_mulVec_le_colour ι hL
  obtain ⟨BW, ϱ₃, hBW, H3⟩ :=
    exists_norm_curlForm_add_torusDiff_flatVariationalH_mulVec_le_colour ι hL
  refine ⟨max B₀' (max BH BW), max (max ϱ₁ ϱ₂) (max ϱ₃ (4 * L)), le_max_of_le_left hB₀',
    fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep m _ _ Y A α₀ α₁ b C₂ hA hα₀ hα₁ hb hC₂ hb₁ hb₂ ha hD
      hY hRA hdata ↦ ?_⟩
  have hϱ₁ : ϱ₁ ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ₂ : ϱ₂ ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ₃ : ϱ₃ ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱ₄ : 4 * (L : ℝ) ≤ ϱ := (le_max_right _ _).trans ((le_max_right _ _).trans hϱ)
  obtain ⟨b', hb'⟩ : ∃ b' : ℝ, b' = ((L : ℝ) ^ 3 * Fintype.card m * b) := ⟨_, rfl⟩
  rw [← hb'] at hb₁ hb₂ ha hdata
  have hb'0 : 0 ≤ b' := by
    rw [hb']
    exact mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 3) (Nat.cast_nonneg _)) hb
  obtain ⟨Bd, hBd⟩ : ∃ Bd : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × (m × m) → ℂ,
      Bd = ((levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m)))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) (m × m) → _) *ᵥ A) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : BondOn (univ : Finset (ι → ZMod n)) (m × m) → ℂ,
      J = ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ (m × m) →L[ℂ]
                EuclideanSpace ℂ (m × m))))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) (m × m) → _)
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) (m × m) → _)) *ᵥ A := ⟨_, rfl⟩
  have hJb := forall_norm_curlForm_vec_le_of_twistField ι (by omega : 1 ≤ L) hgeom.nested hsep
    hϱ₄ Y hα₀ hb hD hY A J hA hJ.symm
  rw [← hb'] at hJb
  have hd0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hβ : 0 ≤ 2 * (Fintype.card ι : ℝ) * L * α₁ + C₂ * b' ^ 2 := by
    have p4 : 0 ≤ (Fintype.card ι : ℝ) * L * α₁ :=
      mul_nonneg (mul_nonneg hd0 (Nat.cast_nonneg L)) hα₁
    have p5 : 0 ≤ C₂ * b' ^ 2 := mul_nonneg hC₂ (sq_nonneg b')
    nlinarith
  have hdata' : ∀ c i, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖Bd (c, i)‖ ≤
      2 * (Fintype.card ι : ℝ) * L * α₁ + C₂ * b' ^ 2 := fun c i ↦ by
    rw [hBd]
    exact hdata c i
  have hpos (x : ι → ZMod n) : 0 < layerScale L k Ω x :=
    lt_of_lt_of_le one_pos (one_le_layerScale hgeom.one_le x)
  obtain ⟨w1, w2, w3⟩ := H2 ϱ hϱ₂ n k Ω o hgeom ho ho' hsep (m × m) Bd
    (2 * (Fintype.card ι : ℝ) * L * α₁ + C₂ * b' ^ 2) hβ hdata'
  have w4 := H3 ϱ hϱ₃ n k Ω o hgeom ho ho' hsep (m × m) Bd
    (2 * (Fintype.card ι : ℝ) * L * α₁ + C₂ * b' ^ 2) hβ hdata'
  have up : ∀ (B' P v : ℝ), B' ≤ max BH BW → 0 ≤ P →
      v ≤ B' * (2 * (Fintype.card ι : ℝ) * L * α₁ + C₂ * b' ^ 2) * P →
      v ≤ (max BH BW * (2 * (Fintype.card ι : ℝ) * L * α₁ + C₂ * b' ^ 2)) * P :=
    fun B' P v hB' hP hv ↦ hv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB' hβ) hP)
  exact H1 ϱ hϱ₁ n k Ω o hgeom ho ho' hsep (m × m) A J Bd (max BH BW) α₀ α₁ b' C₂
    (le_max_of_le_left hBH) hα₀ hα₁ hb'0 hC₂ hb₁ hb₂ ha hBd.symm hRA hJ.symm hJb
    ⟨fun x ν i ↦ up BH _ _ (le_max_left _ _) (inv_nonneg.2 (hpos x).le) (w1 x ν i),
      fun x ν μ i ↦ up BH _ _ (le_max_left _ _) (inv_nonneg.2 (pow_pos (hpos x) 2).le)
        (w2 x ν μ i),
      fun x ν i ↦ up BH _ _ (le_max_left _ _) (inv_nonneg.2 (pow_pos (hpos x) 3).le) (w3 x ν i),
      fun x ν i ↦ up BW _ _ (le_max_right _ _) (inv_nonneg.2 (pow_pos (hpos x) 3).le)
        (w4 x ν i)⟩

end LatticeGauge.Multiscale
