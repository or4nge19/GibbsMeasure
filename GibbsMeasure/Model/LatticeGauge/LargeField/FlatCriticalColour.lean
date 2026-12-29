/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatGaugeOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalScale
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.KroneckerSlice

/-!
# The corrected CMP 102b (165)–(167) at every number of colours

T. Bałaban, CMP 102 (1985) 277 (CMP 102b; local `reference_docs/balaban1985-3`), F.md:93–167, at
`U₀ = 1`. The `1`-forms of the leaf are `𝔤`-valued (`n × n` matrices); vectorised entrywise they
are `1`-forms with the colour type `κ = n × n` (`BondOn univ κ`). At the trivial background every
operator of the flat chain is the one-colour operator tensored with `1_κ` (`MultiscaleColourFree`);
this file records the five operators of the corrected (165)–(167) as such pairs and transfers the
one-colour statements colour by colour, **with the same constants for every colour type**.

* `exists_torusDiffMatrix_one_bondOn_kronecker`, `exists_flatLandauCodiff_kronecker`,
  `exists_half_curl_bondOn_kronecker`, `exists_flatVariationalH_kronecker`,
  `exists_half_curl_add_torusDiff_bondOn_kronecker`: `𝒟`, the Landau rows `ℛ 𝒟ᴴ`, `Δ₁ = ½ Cᴴ C`,
  the variational `H` and `Δ = Δ₁ + 𝒟 𝒟ᴴ` on the `1`-form coordinates are `X ⊗ₖ 1` at `κ` and `κ'`
  for one `X`.
* `exists_norm_le_max_of_forall_star_dotProduct_eq_zero_of_source_colour`: **the corrected
  (165)–(167), `A₁` term, at the critical configuration, for every colour type**, entrywise, with
  the constants of one colour.
* `exists_norm_le_max_of_isCriticalConfiguration_of_chart_colour`: the same for a critical
  configuration of (6) through a chart, the derivative read on `c S` (`c = n`: the action
  without its normalising factor `1/n`); a REDUCTION to the chart and to (98), as at one colour.
* `exists_isCriticalConfiguration_chart_flat_colour_witness`: its hypotheses at `2 × 2` matrices
  (`c = 2`), `A ≠ 0`, `φ ≠ 0`, with a source taking non-commuting values at two links.

No averaging operation enters any statement of this file (the flat operators at `U₀ = 1` read
only the line sums of the levels, the linear part shared by the class of averages).
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace LatticeGauge.Multiscale

universe u

/-! ### The operators of (165)–(167) are pairs `X ⊗ₖ 1` -/

section Pairs

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {κ' : Type*} [Fintype κ'] [DecidableEq κ']

attribute [local instance] instDecidableEqLevelBondRows

/-- The `1`-form coordinates of the torus relabelled with their colour. -/
local notation "eB" => Equiv.prodSubtypeFstEquivSubtypeProd
  (p := fun y : (ι → ZMod n) × ι ↦ Prod.fst y ∈ (univ : Finset (ι → ZMod n)) ∨
    Prod.fst y + Pi.single (Prod.snd y) 1 ∈ (univ : Finset (ι → ZMod n)))

/-- The sites of the torus relabelled with their colour. -/
local notation "eS" => Equiv.prodSubtypeFstEquivSubtypeProd
  (p := (· ∈ (univ : Finset (ι → ZMod n))))

/-- **The differences on the `1`-form coordinates of the torus at `U = 1` are a pair**
`X ⊗ₖ 1` at `κ` and `κ'`. -/
theorem exists_torusDiffMatrix_one_bondOn_kronecker :
    ∃ X : Matrix {y : (ι → ZMod n) × ι // y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))}
        {x // x ∈ (univ : Finset (ι → ZMod n))} ℂ,
      ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _)).submatrix
          (eB).symm (eS).symm = X ⊗ₖ 1 ∧
      ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ' →L[ℂ] EuclideanSpace ℂ κ'))).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ' → _)
        (Subtype.val : {x : (ι → ZMod n) × κ' // x.1 ∈ (univ : Finset (ι → ZMod n))} →
          _)).submatrix (eB).symm (eS).symm = X ⊗ₖ 1 :=
  exists_kronecker_one_submatrix_submatrix (exists_kronecker_one_of_eq
    (torusDiffMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := κ))
    (torusDiffMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := κ')))
    (f₀ := Subtype.val) (g₀ := Subtype.val) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- **The flat Landau rows `ℛ 𝒟ᴴ` are a pair** `X ⊗ₖ 1` at `κ` and `κ'`. -/
theorem exists_flatLandauCodiff_kronecker (o : List ι) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) :
    ∃ X : Matrix {x // x ∈ (univ : Finset (ι → ZMod n))}
        {y : (ι → ZMod n) × ι // y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))} ℂ,
      (flatLandauCodiff κ o L k Ω).submatrix (eS).symm (eB).symm = X ⊗ₖ 1 ∧
      (flatLandauCodiff κ' o L k Ω).submatrix (eS).symm (eB).symm = X ⊗ₖ 1 := by
  unfold flatLandauCodiff
  exact exists_kronecker_one_submatrix_mul
    (exists_multiscaleLandauProjection_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ)
      (κ' := κ') univ o 1)
    (exists_kronecker_one_submatrix_conjTranspose exists_torusDiffMatrix_one_bondOn_kronecker)

/-- **The flat curl form `Δ₁ = ½ Cᴴ C` on the `1`-form coordinates of the torus is a pair**
`X ⊗ₖ 1` at `κ` and `κ'`. -/
theorem exists_half_curl_bondOn_kronecker :
    ∃ X : Matrix {y : (ι → ZMod n) × ι // y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))}
        {y : (ι → ZMod n) × ι // y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))} ℂ,
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)).submatrix
          (eB).symm (eB).symm = X ⊗ₖ 1 ∧
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ' →L[ℂ] EuclideanSpace ℂ κ')))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ' → _)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ' → _)).submatrix
          (eB).symm (eB).symm = X ⊗ₖ 1 := by
  have hC := exists_kronecker_one_of_eq
    (covariantCurlMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := κ))
    (covariantCurlMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := κ'))
  exact exists_kronecker_one_submatrix_submatrix (exists_kronecker_one_submatrix_smul _
    (exists_kronecker_one_submatrix_mul (exists_kronecker_one_submatrix_conjTranspose hC) hC))
    (f₀ := Subtype.val) (g₀ := Subtype.val) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- **The flat variational `H = G 𝒬ᴴ (𝒬 G 𝒬ᴴ)⁻¹` is a pair** `X ⊗ₖ 1` at `κ` and `κ'`. -/
theorem exists_flatVariationalH_kronecker (o : List ι) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) :
    ∃ X : Matrix {y : (ι → ZMod n) × ι // y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))}
        (LevelBond (univ : Finset (ι → ZMod n)) L k Ω) ℂ,
      (flatVariationalH κ o L k Ω).submatrix (eB).symm (Equiv.refl _).symm = X ⊗ₖ 1 ∧
      (flatVariationalH κ' o L k Ω).submatrix (eB).symm (Equiv.refl _).symm = X ⊗ₖ 1 := by
  have hQ := exists_levelLineSumMatrix_one_submatrix_kronecker (L := L) (k := k) (Ω := Ω)
    (κ := κ) (κ' := κ') univ o
  have hG := exists_kronecker_one_submatrix_inv
    (exists_multiscaleOneFormOperator_one_kronecker (L := L) (k := k) (Ω := Ω) (κ := κ)
      (κ' := κ') univ o o 1)
  unfold flatVariationalH constrainedMinimizer
  exact exists_kronecker_one_submatrix_mul
    (exists_kronecker_one_submatrix_mul hG (exists_kronecker_one_submatrix_conjTranspose hQ))
    (exists_kronecker_one_submatrix_inv (exists_kronecker_one_submatrix_mul
      (exists_kronecker_one_submatrix_mul hQ hG) (exists_kronecker_one_submatrix_conjTranspose hQ)))

/-- **The componentwise Laplacian `Δ = Δ₁ + 𝒟 𝒟ᴴ` on the `1`-form coordinates of the torus is a
pair** `X ⊗ₖ 1` at `κ` and `κ'`. -/
theorem exists_half_curl_add_torusDiff_bondOn_kronecker :
    ∃ X : Matrix {y : (ι → ZMod n) × ι // y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))}
        {y : (ι → ZMod n) × ι // y.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          y.1 + Pi.single y.2 1 ∈ (univ : Finset (ι → ZMod n))} ℂ,
      (((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) Subtype.val +
        (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *
        ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ)
          ).submatrix (eB).symm (eB).symm = X ⊗ₖ 1 ∧
      (((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ' →L[ℂ] EuclideanSpace ℂ κ')))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ' → _) Subtype.val +
        (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ' →L[ℂ] EuclideanSpace ℂ κ'))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ' → _)
          (Subtype.val : {x : (ι → ZMod n) × κ' // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *
        ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ' →L[ℂ] EuclideanSpace ℂ κ'))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ' → _)
          (Subtype.val : {x : (ι → ZMod n) × κ' // x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ)
          ).submatrix (eB).symm (eB).symm = X ⊗ₖ 1 :=
  exists_kronecker_one_submatrix_add exists_half_curl_bondOn_kronecker
    (exists_kronecker_one_submatrix_mul exists_torusDiffMatrix_one_bondOn_kronecker
      (exists_kronecker_one_submatrix_conjTranspose exists_torusDiffMatrix_one_bondOn_kronecker))

end Pairs

/-! ### The corrected (165)–(167) at every number of colours -/

section Colour

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

attribute [local instance] instDecidableEqLevelBondRows

variable (ι) in
/-- **CMP 102b (165)–(167), the `A₁` term, at the critical configuration, for every colour type**
(F.md:93–161 at `U₀ = 1`; the `𝔤`-valued `1`-forms of the print vectorised entrywise, `κ = n × n`):
there are `B₀, B♯, B_P ≥ 0` and `ϱ₀`, depending on `d` and `L` only — NOT on the colour type — such
that for separated domains, every axial order, every finite colour type `κ` and every `1`-form `A`
on the Landau slice (`𝒬 A = B`, `ℛ 𝒟ᴴ A = 0`) with `Δ₁ A + f ⊥ ker 𝒬` (criticality on the fibre),
the fixed point `A₁ = A - H B` satisfies all four entries of (165), entry by entry, with
`B₀′ = max {B₀, 1 + B♯ + B_P B₀}`, given only `|f|_(-3) ≤ F` entry by entry. The one-colour
statement (`exists_norm_le_max_of_forall_star_dotProduct_eq_zero_of_source`) applied colour by
colour: `𝒬`, `ℛ 𝒟ᴴ`, `Δ₁`, `H` and `Δ₁ + 𝒟 𝒟ᴴ` are pairs `X ⊗ₖ 1`
(`exists_flatVariationalH_kronecker`, …), so the colour `i` of every hypothesis is the one-colour
hypothesis for the colour `i` of the data (`Matrix.mulVec_eq_of_kronecker_one`,
`Matrix.forall_star_dotProduct_eq_zero_of_kronecker_one`) and the colour `i` of every entry is the
one-colour entry (`Matrix.mulVec_apply_eq_mulVec_apply_of_kronecker_one`). Criticality on the fibre
is a hypothesis exactly as in the one-colour form; with a chart it follows from Proposition 8's
hypothesis (`exists_norm_le_max_of_isCriticalConfiguration_of_chart_colour`). No averaging
operation enters. -/
theorem exists_norm_le_max_of_forall_star_dotProduct_eq_zero_of_source_colour {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ B₀ B Bp ϱ₀ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B ∧ 0 ≤ Bp ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (κ : Type u) [Fintype κ] [DecidableEq κ]
        (f A A₁ : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ)
        (Bd : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) (F : ℝ),
        (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *ᵥ A = Bd →
        flatLandauCodiff κ o L k Ω *ᵥ A = 0 →
        (∀ δ, (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *ᵥ δ = 0 →
          star δ ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *ᵥ A + f) = 0) →
        A₁ = A - flatVariationalH κ o L k Ω *ᵥ Bd →
        (∀ x ν i, ‖f ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤ F * (layerScale L k Ω x ^ 3)⁻¹) →
        (∀ x ν i, ‖A₁ ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x)⁻¹) ∧
        (∀ x ν μ i, ‖A₁ ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
          A₁ ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
            max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 2)⁻¹) ∧
        (∀ x ν i, ‖(((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) Subtype.val *ᵥ A₁)
            ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 3)⁻¹) ∧
        (∀ x ν i, ‖((((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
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
                _))ᴴ) *ᵥ A₁) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 3)⁻¹) := by
  obtain ⟨B₀, B, Bp, ϱ₀, hB₀, hB, hBp, H⟩ :=
    exists_norm_le_max_of_forall_star_dotProduct_eq_zero_of_source ι hL
  refine ⟨B₀, B, Bp, ϱ₀, hB₀, hB, hBp, fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep κ _ _ f A A₁ Bd F
    hQA hRA hcrit hA₁ hf ↦ ?_⟩
  have hQ := exists_levelLineSumMatrix_one_submatrix_kronecker (L := L) (k := k) (Ω := Ω)
    (κ := κ) (κ' := Unit) univ o
  have hR := exists_flatLandauCodiff_kronecker (κ := κ) (κ' := Unit) o L k Ω
  have hΔ := exists_half_curl_bondOn_kronecker (ι := ι) (n := n) (κ := κ) (κ' := Unit)
  have hH := exists_flatVariationalH_kronecker (κ := κ) (κ' := Unit) o L k Ω
  have hΔD := exists_half_curl_add_torusDiff_bondOn_kronecker (ι := ι) (n := n) (κ := κ)
    (κ' := Unit)
  have key (i : κ) := H ϱ hϱ n k Ω o hgeom ho ho' hsep (fun b ↦ f ⟨(b.1.1, i), b.2⟩)
    (fun b ↦ A ⟨(b.1.1, i), b.2⟩) (fun b ↦ A₁ ⟨(b.1.1, i), b.2⟩) (fun r ↦ Bd (r.1, i)) F
    (mulVec_eq_of_kronecker_one hQ A Bd _ _ i () (fun _ ↦ rfl) (fun _ ↦ rfl) hQA)
    (mulVec_eq_of_kronecker_one hR A 0 _ 0 i () (fun _ ↦ rfl) (fun _ ↦ rfl) hRA)
    (forall_star_dotProduct_eq_zero_of_kronecker_one hQ _ _ i ()
      (fun y ↦ congrArg (· + f _) (mulVec_apply_eq_mulVec_apply_of_kronecker_one hΔ A
        (fun b ↦ A ⟨(b.1.1, i), b.2⟩) i () (fun _ ↦ rfl) y).symm) hcrit)
    (by
      have e := mulVec_eq_of_kronecker_one hH Bd (A - A₁) (fun r ↦ Bd (r.1, i))
        ((fun b ↦ A ⟨(b.1.1, i), b.2⟩) - fun b ↦ A₁ ⟨(b.1.1, i), b.2⟩) i () (fun _ ↦ rfl)
        (fun _ ↦ rfl) (by rw [hA₁, sub_sub_cancel])
      rw [e, sub_sub_cancel])
    (fun x ν ↦ hf x ν i)
  refine ⟨fun x ν i ↦ (key i).1 x ν, fun x ν μ i ↦ (key i).2.1 x ν μ, fun x ν i ↦ ?_,
    fun x ν i ↦ ?_⟩
  · exact (congrArg norm (mulVec_apply_eq_mulVec_apply_of_kronecker_one hΔ A₁
      (fun b ↦ A₁ ⟨(b.1.1, i), b.2⟩) i () (fun _ ↦ rfl) ⟨(x, ν), Or.inl (mem_univ _)⟩)).trans_le
      ((key i).2.2.1 x ν)
  · exact (congrArg norm (mulVec_apply_eq_mulVec_apply_of_kronecker_one hΔD A₁
      (fun b ↦ A₁ ⟨(b.1.1, i), b.2⟩) i () (fun _ ↦ rfl) ⟨(x, ν), Or.inl (mem_univ _)⟩)).trans_le
      ((key i).2.2.2 x ν)

variable (ι) in
/-- **CMP 102b (165)–(167), the `A₁` term, for a critical configuration of (6) through a chart,
for every colour type, with the action rescaled** (F.md:53, :87–161 at `U₀ = 1`; the action
multiplied by the constant `c` of the chart): the corrected (165)–(167) at every colour type
(`exists_norm_le_max_of_forall_star_dotProduct_eq_zero_of_source_colour`) with its criticality
on the `Q`-fibre derived (`star_dotProduct_eq_zero_of_isCriticalConfiguration`) from
Proposition 8's own hypothesis, a critical configuration `U` of `S` in (6), through a chart
`Ψ` with `Ψ A = U` mapping the linear fibre near `A` into the class and the data fibre, where
the real derivative `δ ↦ Re ⟨δ, Δ₁ A + f⟩` is that of `c S ∘ Ψ` for a real factor `c` (`c S` is
critical with `S`, `IsCriticalConfiguration.const_mul`). For the leaf: `κ = n × n` (the matrix
entries), `S` the normalised action `domainWilsonAction` (`n⁻¹ tr`) and `c = n`, so that `c S` is
the unnormalised action of the `dotProduct` pairing and `f` is Bałaban's `δV/δA′` vectorised. No
gauge orbit and no averaging operation enter. REDUCTION to the chart and to (98) (Divergences
CMP102b-P4-C4, E2-ROUTE), as the one-colour form
`exists_norm_le_max_of_isCriticalConfiguration_of_chart`. Witness:
`exists_isCriticalConfiguration_chart_flat_colour_witness`. -/
theorem exists_norm_le_max_of_isCriticalConfiguration_of_chart_colour {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ B₀ B Bp ϱ₀ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B ∧ 0 ≤ Bp ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] (C D E : Type*) [AddCommGroup E] [Module ℝ E]
        [TopologicalSpace E] (j : C → E) (S : C → ℝ) (M : C → D) (R : Set C) (V : D) (U : C)
        (Ψ : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) → C) (c : ℝ)
        (φ : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) →L[ℝ] ℝ)
        (f A A₁ : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ)
        (Bd : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) (F : ℝ),
        IsCriticalConfiguration j S M R V U → Ψ A = U →
        (∀ᶠ x in 𝓝 A, (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *ᵥ x =
          (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *ᵥ A →
          Ψ x ∈ R ∧ M (Ψ x) = V) →
        (∀ δ, (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *ᵥ δ = 0 →
          DifferentiableAt ℝ (fun t : ℝ ↦ j (Ψ (A + t • δ))) 0) →
        HasFDerivAt (fun x ↦ c * S (Ψ x)) φ A →
        (∀ δ, φ δ = (star δ ⬝ᵥ (((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) Subtype.val) *ᵥ A +
              f)).re) →
        (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *ᵥ A = Bd →
        flatLandauCodiff κ o L k Ω *ᵥ A = 0 →
        A₁ = A - flatVariationalH κ o L k Ω *ᵥ Bd →
        (∀ x ν i, ‖f ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤ F * (layerScale L k Ω x ^ 3)⁻¹) →
        (∀ x ν i, ‖A₁ ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x)⁻¹) ∧
        (∀ x ν μ i, ‖A₁ ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
          A₁ ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
            max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 2)⁻¹) ∧
        (∀ x ν i, ‖(((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) Subtype.val) *ᵥ A₁)
            ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 3)⁻¹) ∧
        (∀ x ν i, ‖((((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) Subtype.val) +
            (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                _) *
            ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                _))ᴴ) *ᵥ A₁) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 3)⁻¹) := by
  obtain ⟨B₀, B, Bp, ϱ₀, hB₀, hB, hBp, H⟩ :=
    exists_norm_le_max_of_forall_star_dotProduct_eq_zero_of_source_colour ι hL
  refine ⟨B₀, B, Bp, ϱ₀, hB₀, hB, hBp, ?_⟩
  intro ϱ hϱ n _ k Ω o hgeom ho ho' hsep κ _ _ C D E _ _ _ j S M R V U Ψ c φ f A A₁ Bd F hU hΨ
    hfib hj hS hφ hQA hRA hA₁ hf
  exact H ϱ hϱ n k Ω o hgeom ho ho' hsep κ f A A₁ Bd F hQA hRA
    (star_dotProduct_eq_zero_of_isCriticalConfiguration (hU.const_mul c) hΨ _ hfib hj hS hφ) hA₁ hf

omit [Nonempty ι] in
/-- **Two bonds of the levels on the uniform geometry**: `(k, blockCorner L k 0, μ)` for two
directions `μ₁ ≠ μ₂`. -/
theorem exists_levelBond_ne_const_univ {n : ℕ} [NeZero n] {L : ℕ} (hL : 0 < L) (k : ℕ)
    {μ₁ μ₂ : ι} (hμ : μ₁ ≠ μ₂) :
    ∃ c₁ c₂ : LevelBond (univ : Finset (ι → ZMod n)) L k (fun _ ↦ univ), c₁ ≠ c₂ :=
  ⟨⟨((⟨k, Nat.lt_succ_self k⟩, blockCorner L k 0), μ₁), blockCorner_blockCorner hL k 0,
    fun x _ ↦ (layer_const_univ k x).le, fun x _ ↦ (layer_const_univ k x).le,
    Or.inl (layer_const_univ k _), Or.inl (mem_univ _)⟩,
    ⟨((⟨k, Nat.lt_succ_self k⟩, blockCorner L k 0), μ₂), blockCorner_blockCorner hL k 0,
    fun x _ ↦ (layer_const_univ k x).le, fun x _ ↦ (layer_const_univ k x).le,
    Or.inl (layer_const_univ k _), Or.inl (mem_univ _)⟩,
    fun h ↦ hμ (congrArg (fun c ↦ c.1.2) h)⟩

end Colour

/-! ### A witness at `2 × 2` matrices -/

section Witness

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} (k : ℕ) [NeZero (L ^ k)] {o : List ι}

attribute [local instance] instDecidableEqLevelBondRows

/-- The `1`-forms of the one-cell torus with the entries of a `2 × 2` matrix as colours. -/
local notation "𝔅₂" => BondOn (univ : Finset (ι → ZMod (L ^ k))) (Fin 2 × Fin 2)

/-- The line sums on the `1`-forms of the one-cell torus at `2 × 2` matrices. -/
local notation "𝒬₂" => Matrix.submatrix (levelLineSumMatrix univ o L k (fun _ ↦ univ)
  (1 : LatticeLink (ι → ZMod (L ^ k)) ι → unitary (EuclideanSpace ℂ (Fin 2 × Fin 2) →L[ℂ]
    EuclideanSpace ℂ (Fin 2 × Fin 2)))) id (Subtype.val : 𝔅₂ → _)

/-- The flat curl form on the `1`-forms of the one-cell torus at `2 × 2` matrices. -/
local notation "Δ₂" => Matrix.submatrix (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
  (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ k))) (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
    unitary (EuclideanSpace ℂ (Fin 2 × Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2 × Fin 2))))ᴴ *
  covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ k))) 1))
    (Subtype.val : 𝔅₂ → _) (Subtype.val : 𝔅₂ → _)

/-- **Witness of the hypotheses of `exists_norm_le_max_of_isCriticalConfiguration_of_chart_colour`
at `2 × 2` matrices, with a non-commuting pair in the source** (one-cell torus `n = L^k`,
`8^7 ≤ L^k`, two directions `μ₁ ≠ μ₂`; separated at every `ϱ`): `κ = Fin 2 × Fin 2` (the entries of
a `2 × 2` matrix), the factor `c = 2` (`= n`, the unnormalised action), the chart and the
coordinates the identity. `A ≠ 0` is the one-colour slice field of
`exists_isCriticalConfiguration_chart_flat_witness` in the entry `(0, 0)` (Landau rows by the pair
`exists_flatLandauCodiff_kronecker`); the action is `S = ½ Re ⟨·, 𝒬ᴴ w⟩`, `w` the unit data in the
entry `(0, 1)` at a bond `c₁` and in the entry `(1, 0)` at a bond `c₂ ≠ c₁`, critical at `A` in the
fibre of `𝒬`, with `2 S` of derivative `φ ≠ 0`; `f = 𝒬ᴴ w - Δ₁ A`. The source `f` takes
NON-COMMUTING matrix values at two links: the `(1, 1)` entry of the commutator is
`β(b) α(b′) - β(b′) α(b)` with `α = q₁ᴴ e_{c₁}`, `β = q₁ᴴ e_{c₂}` the one-colour rows, which are
independent (`injective_vecMul_levelLineSumMatrix_submatrix`). -/
theorem exists_isCriticalConfiguration_chart_flat_colour_witness (hL : 2 ≤ L) {μ₁ μ₂ : ι}
    (hμ : μ₁ ≠ μ₂) (hk : 8 ^ 7 ≤ L ^ k) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∃ (S : (𝔅₂ → ℂ) → ℝ) (φ : (𝔅₂ → ℂ) →L[ℝ] ℝ) (f A : 𝔅₂ → ℂ) (F : ℝ),
      IsCriticalConfiguration id S (fun x ↦ 𝒬₂ *ᵥ x) Set.univ (𝒬₂ *ᵥ A) A ∧
      (∀ᶠ x in 𝓝 A, 𝒬₂ *ᵥ x = 𝒬₂ *ᵥ A →
        id x ∈ (Set.univ : Set (𝔅₂ → ℂ)) ∧ 𝒬₂ *ᵥ id x = 𝒬₂ *ᵥ A) ∧
      (∀ δ, 𝒬₂ *ᵥ δ = 0 → DifferentiableAt ℝ (fun t : ℝ ↦ id (id (A + t • δ))) 0) ∧
      HasFDerivAt (fun x ↦ (2 : ℝ) * S (id x)) φ A ∧
      (∀ δ, φ δ = (star δ ⬝ᵥ (Δ₂ *ᵥ A + f)).re) ∧
      flatLandauCodiff (Fin 2 × Fin 2) o L k (fun _ ↦ univ) *ᵥ A = 0 ∧
      (∀ x ν i, ‖f ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
        F * (layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k)))) x ^ 3)⁻¹) ∧
      A ≠ 0 ∧ φ ≠ 0 ∧
      ∃ b b' : (ι → ZMod (L ^ k)) × ι,
        Matrix.of (fun p q ↦ f ⟨(b, (p, q)), Or.inl (mem_univ _)⟩) *
            Matrix.of (fun p q ↦ f ⟨(b', (p, q)), Or.inl (mem_univ _)⟩) ≠
          Matrix.of (fun p q ↦ f ⟨(b', (p, q)), Or.inl (mem_univ _)⟩) *
            Matrix.of (fun p q ↦ f ⟨(b, (p, q)), Or.inl (mem_univ _)⟩) := by
  have : Nonempty ι := ⟨μ₁⟩
  have hgeom : IsMultiscaleGeometry L k (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k)))) :=
    isMultiscaleGeometry_const_univ (by omega) dvd_rfl
  obtain ⟨-, -, -, A₀, -, -, -, -, -, -, -, hRA₀, -, hA₀, -⟩ :=
    exists_isCriticalConfiguration_chart_flat_witness hL hμ k hk ho ho'
  obtain ⟨c₁, c₂, hc⟩ := exists_levelBond_ne_const_univ (n := L ^ k) (by omega : 0 < L) k hμ
  have hQ := exists_levelLineSumMatrix_one_submatrix_kronecker (L := L) (k := k)
    (Ω := fun _ ↦ (univ : Finset (ι → ZMod (L ^ k)))) (κ := Fin 2 × Fin 2) (κ' := Unit) univ o
  have hQH := exists_kronecker_one_submatrix_conjTranspose hQ
  have hR := exists_flatLandauCodiff_kronecker (κ := Fin 2 × Fin 2) (κ' := Unit) o L k
    (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k))))
  have hΔ := exists_half_curl_bondOn_kronecker (ι := ι) (n := L ^ k) (κ := Fin 2 × Fin 2)
    (κ' := Unit)
  set A : 𝔅₂ → ℂ := fun r ↦ if r.1.2 = (0, 0) then A₀ ⟨(r.1.1, ()), r.2⟩ else 0 with hAdef
  set w : LevelBond (univ : Finset (ι → ZMod (L ^ k))) L k (fun _ ↦ univ) × (Fin 2 × Fin 2) → ℂ :=
    Pi.single (c₁, (0, 1)) 1 + Pi.single (c₂, (1, 0)) 1 with hw
  set g : 𝔅₂ → ℂ := (𝒬₂)ᴴ *ᵥ w with hg
  set φ : (𝔅₂ → ℂ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (star x ⬝ᵥ g).re
      map_add' := fun x y ↦ by rw [star_add, add_dotProduct, Complex.add_re]
      map_smul' := fun r x ↦ by
        rw [star_smul, smul_dotProduct, RingHom.id_apply, star_trivial, Complex.smul_re,
          smul_eq_mul] } with hφ
  have hφx : ∀ x, φ x = (star x ⬝ᵥ g).re := fun _ ↦ rfl
  have hRA : flatLandauCodiff (Fin 2 × Fin 2) o L k (fun _ ↦ univ) *ᵥ A = 0 :=
    mulVec_lift_eq_zero_of_kronecker_one hR A₀ (0, 0) () hRA₀
  -- the one-colour rows `α`, `β` and the entries `(0, 1)`, `(1, 0)` of the source
  set Q₁ := (levelLineSumMatrix univ o L k (fun _ ↦ univ) (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
    unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
    (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _) with hQ₁
  set α := (Q₁)ᴴ *ᵥ fun r ↦ w (r.1, (0, 1)) with hα
  set β := (Q₁)ᴴ *ᵥ fun r ↦ w (r.1, (1, 0)) with hβ
  have hΔA (i : Fin 2 × Fin 2) (hi : i ≠ (0, 0))
      (b : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit) :
      (Δ₂ *ᵥ A) ⟨(b.1.1, i), b.2⟩ = 0 := by
    refine (mulVec_apply_eq_mulVec_apply_of_kronecker_one hΔ A 0 i () (fun y ↦ ?_)
      ⟨b.1.1, b.2⟩).trans (by rw [mulVec_zero]; rfl)
    change (0 : ℂ) = if i = (0, 0) then A₀ ⟨(y.1, ()), y.2⟩ else 0
    rw [ite_eq_right hi]
  have hgα (b : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit) : g ⟨(b.1.1, (0, 1)), b.2⟩ = α b :=
    mulVec_apply_eq_mulVec_apply_of_kronecker_one hQH w _ (0, 1) () (fun _ ↦ rfl) ⟨b.1.1, b.2⟩
  have hgβ (b : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit) : g ⟨(b.1.1, (1, 0)), b.2⟩ = β b :=
    mulVec_apply_eq_mulVec_apply_of_kronecker_one hQH w _ (1, 0) () (fun _ ↦ rfl) ⟨b.1.1, b.2⟩
  have hinj : ∀ v v' : LevelBond (univ : Finset (ι → ZMod (L ^ k))) L k (fun _ ↦ univ) × Unit → ℂ,
      (Q₁)ᴴ *ᵥ v = (Q₁)ᴴ *ᵥ v' → v = v' := fun v v' h ↦ by
    have h' := congrArg star h
    rw [star_mulVec, star_mulVec, conjTranspose_conjTranspose] at h'
    exact star_injective (injective_vecMul_levelLineSumMatrix_submatrix (o := o) (κ := Unit)
      hgeom h')
  have hα0 : α ≠ 0 := fun h ↦ by
    have h1 := congrFun (hinj _ 0 (h.trans (mulVec_zero _).symm)) (c₁, ())
    simp [hw] at h1
  have hindep : ∃ b b' : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit,
      β b * α b' ≠ β b' * α b := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    obtain ⟨b₀, hb₀⟩ := Function.ne_iff.1 hα0
    have hβα : β = (β b₀ / α b₀) • α := funext fun b ↦ by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hb₀, hall b b₀]
    have h1 := congrFun (hinj _ _ (hβα.trans (mulVec_smul _ _ _).symm)) (c₂, ())
    simp [hw, hc.symm, Pi.single_apply] at h1
  obtain ⟨b, b', hbb⟩ := hindep
  obtain ⟨F, hF⟩ := exists_forall_norm_euclideanField_le_mul_inv_layerScale_pow (k := k)
    (by omega : 0 < L) (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k)))) 3 (g - Δ₂ *ᵥ A)
  have hfib : ∀ x, 𝒬₂ *ᵥ x = 𝒬₂ *ᵥ A → φ x = φ A := fun x hx ↦ by
    rw [← sub_eq_zero, ← map_sub, hφx, Matrix.star_dotProduct_conjTranspose_mulVec_eq_zero
      (by rw [mulVec_sub, hx, sub_self]), Complex.zero_re]
  refine ⟨fun x ↦ φ x / 2, φ, g - Δ₂ *ᵥ A, A, F, ⟨Set.mem_univ _, rfl, ?_⟩,
    Eventually.of_forall fun x hx ↦ ⟨Set.mem_univ _, hx⟩, fun _ _ ↦ by fun_prop,
    φ.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp only [id]; ring),
    fun δ ↦ by rw [add_sub_cancel, hφx], hRA, fun x ν i ↦ (PiLp.norm_apply_le _ i).trans (hF x ν),
    fun h ↦ ?_, fun h ↦ ?_, b.1.1, b'.1.1, fun h ↦ hbb ?_⟩
  · intro γ hγ hev _
    refine (hasDerivAt_const (0 : ℝ) (φ A / 2)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    rw [hfib _ ht.2]
  · obtain ⟨b₀, hb₀⟩ := Function.ne_iff.1 hA₀
    exact hb₀ ((ite_eq_left rfl).symm.trans (congrFun h ⟨(b₀.1.1, (0, 0)), b₀.2⟩))
  · have h1 : ∀ δ, star δ ⬝ᵥ g = 0 := fun δ ↦ star_dotProduct_eq_zero_of_re
      (by rw [← hφx, h, _root_.zero_apply])
      (by rw [← hφx, h, _root_.zero_apply])
    obtain ⟨b₀, hb₀⟩ := Function.ne_iff.1 hα0
    have hg0 := dotProduct_star_self_eq_zero.1 (h1 g)
    exact hb₀ ((hgα b₀).symm.trans (congrFun hg0 _))
  · have h11 := congrFun (congrFun h 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Pi.sub_apply] at h11
    rw [hgα b, hgα b', hgβ b, hgβ b', hΔA (0, 1) (by decide) b, hΔA (0, 1) (by decide) b',
      hΔA (1, 0) (by decide) b, hΔA (1, 0) (by decide) b'] at h11
    linear_combination h11

end Witness

end LatticeGauge.Multiscale
