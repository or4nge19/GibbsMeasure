/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatBasicEstimateSource
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatGreenWeighted
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapCurlForm
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatCriticalColour

/-!
# The summed bounds of `H B` and CMP 99a Proposition 3 reduced to its data premise

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 99 (1985) 75 (CMP 99a), the extract `10.1007@BF01466594/sections` (not a scan),
C.md:51–67 ((1.40)–(1.42)), C.md:145–221 (the basic estimate, (1.55)–(1.62), Proposition 3); T.
Bałaban, CMP 102 (1985) 277 (CMP 102b), the extract `balaban1985-3/sections`, C.md:13 ("`|HB| ≤
B₀ (L^jη)^{-1}|B|`, `|∇HB| ≤ B₀ (L^jη)^{-2}|B|` on `Ω_j`") and F.md:123 ((161), the kernel form).

* `exists_norm_flatVariationalH_mulVec_le_colour`: the summed bounds of `H B` — `|HB|`, `|∇HB|`,
  `|Δ₁HB|` at most `B_H β ℓ^{-1}`, `ℓ^{-2}`, `ℓ^{-3}` for data `|m_c^{-d} B(c)| ≤ β`, every colour
  type — from the kernel forms of (161) (`exists_norm_flatVariationalH_le`,
  `exists_norm_curlForm_flatVariationalH_col_le`) and the count (162)
  (`norm_dotProduct_le_of_kernel`). The fourth entry of (161), `|ΔHB|`, is not here.
* `exists_norm_le_card_mul_of_twistField_landau`: a REDUCTION of Proposition 3 to its data
  premise, the bound `|m_c^{-d} 𝒬A| ≤ 2dLα₁ + C₂α₂′²` of `B₁` (C.md:171–173, derived in the print
  from (1.42) through (1.56)); its other premises are (1.40)–(1.41) and the Landau rows of (1.42);
  (1.62) without the Hölder bound and without `|ΔA|`.

WEAKER THAN THE PRINT, said first: no Hölder bound of (1.62) and no `|ΔA|` of (1.39); (1.55) at
`α₂′ = L³ |m| α₂` (`forall_norm_curlForm_vec_le_of_twistField`); the data clause of (1.42) is read
with the linear averages, `|m_c^{-d} 𝒬A| ≤ 2dLα₁ + C₂α₂′²`, the bound of `B₁` of C.md:173 (the
nonlinear `Q_j(U₀, ηA)` and (1.56) at the flat chain's objects are owed); of (1.40) only the
clause `|D*∂U₁(l)| ≤ α₀ ℓ(l₋)^{-3}` enters; `Ω₀` is the torus; unit spacing.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace LatticeGauge.Multiscale

universe u

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

attribute [local instance] instDecidableEqLevelBondRows

omit [LinearOrder ι] in
/-- On the `1`-forms `BondOn univ` of the torus (every bond), a submatrix read through the bonds
is the full matrix: `(M|_S *ᵥ u|_S)(i) = (M *ᵥ u)(i)`. -/
theorem submatrix_val_mulVec_bondOn_univ_apply {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
    [DecidableEq ι]
    (M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (u : ((ι → ZMod n) × ι) × κ → ℂ) (i : BondOn (univ : Finset (ι → ZMod n)) κ) :
    (M.submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *ᵥ
      fun b : BondOn (univ : Finset (ι → ZMod n)) κ ↦ u b.1) i = (M *ᵥ u) i.1 := by
  have hall : ∀ r : ((ι → ZMod n) × ι) × κ, r.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
      r.1.1 + Pi.single r.1.2 1 ∈ (univ : Finset (ι → ZMod n)) := fun r ↦ Or.inl (mem_univ _)
  simp only [mulVec, dotProduct, submatrix_apply]
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv hall) _ _ fun _ ↦ rfl

/-- An entry of a product is the first factor applied to a column of the second. -/
theorem mul_apply_eq_mulVec_col {α β γ : Type*} [Fintype β] (M : Matrix α β ℂ)
    (N : Matrix β γ ℂ) (r : α) (c : γ) : (M * N) r c = (M *ᵥ fun b ↦ N b c) r := rfl

/-- **The colour `i` of `H B` is the one-colour `H` on the colour `i` of the data** (`H` is a pair
`X ⊗ₖ 1`, `exists_flatVariationalH_kronecker`). -/
theorem flatVariationalH_mulVec_colour_apply {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (o : List ι) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (Bd : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) (x : ι → ZMod n) (ν : ι) (i : κ) :
    (flatVariationalH κ o L k Ω *ᵥ Bd) ⟨((x, ν), i), Or.inl (mem_univ _)⟩ =
      (flatVariationalH Unit o L k Ω *ᵥ fun r ↦ Bd (r.1, i))
        ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ :=
  mulVec_apply_eq_mulVec_apply_of_kronecker_one
    (exists_flatVariationalH_kronecker (ι := ι) (n := n) (κ := κ) (κ' := Unit) o L k Ω) Bd
    (fun r ↦ Bd (r.1, i)) i () (fun _ ↦ rfl) ⟨(x, ν), Or.inl (mem_univ _)⟩

/-- **The colour `i` of `Δ₁ H B` is the one-colour `Δ₁ H` on the colour `i` of the data**
(`Δ₁` and `H` are pairs `X ⊗ₖ 1`, `exists_half_curl_bondOn_kronecker`,
`exists_flatVariationalH_kronecker`). -/
theorem curlForm_mul_flatVariationalH_mulVec_colour_apply {n : ℕ} [NeZero n] {κ : Type*}
    [Fintype κ] [DecidableEq κ] (o : List ι) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (Bd : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) (x : ι → ZMod n) (ν : ι) (i : κ) :
    ((((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
        covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
        flatVariationalH κ o L k Ω) *ᵥ Bd) ⟨((x, ν), i), Or.inl (mem_univ _)⟩ =
      ((((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
        covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)) *
        flatVariationalH Unit o L k Ω) *ᵥ fun r ↦ Bd (r.1, i))
        ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ :=
  mulVec_apply_eq_mulVec_apply_of_kronecker_one
    (exists_kronecker_one_submatrix_mul
      (exists_half_curl_bondOn_kronecker (ι := ι) (n := n) (κ := κ) (κ' := Unit))
      (exists_flatVariationalH_kronecker (ι := ι) (n := n) (κ := κ) (κ' := Unit) o L k Ω)) Bd
    (fun r ↦ Bd (r.1, i)) i () (fun _ ↦ rfl) ⟨(x, ν), Or.inl (mem_univ _)⟩

/-- **An entry of `Δ₁ H` is the full flat curl form on the column of `H`** (one colour). -/
theorem curlForm_mul_flatVariationalH_apply_unit {n : ℕ} [NeZero n] (o : List ι) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (x : ι → ZMod n) (ν : ι)
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    (((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
        covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)) *
        flatVariationalH Unit o L k Ω) ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ()) =
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)) *ᵥ
        fun b ↦ flatVariationalH Unit o L k Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ())) ((x, ν), ()) := by
  rw [mul_apply_eq_mulVec_col]
  exact submatrix_val_mulVec_bondOn_univ_apply _
    (fun b ↦ flatVariationalH Unit o L k Ω ⟨b, Or.inl (mem_univ _)⟩ (c, ()))
    ⟨((x, ν), ()), Or.inl (mem_univ _)⟩

/-- **The difference of two entries of `H w` is the dot product with the difference of rows.** -/
theorem mulVec_apply_sub_mulVec_apply_eq_dotProduct {α β : Type*} [Fintype β]
    (M : Matrix α β ℂ) (w : β → ℂ) (r₁ r₂ : α) :
    (M *ᵥ w) r₁ - (M *ᵥ w) r₂ = (fun q ↦ M r₁ q - M r₂ q) ⬝ᵥ w := by
  simp only [mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- **The first summed bound of `H B` from its kernel** (CMP 102b (161), F.md:123, summed by the
count (162), F.md:129; the extract; at `U = 1`, every colour type): a step whose kernel hypothesis
is the first clause of `exists_norm_flatVariationalH_le`. -/
theorem norm_flatVariationalH_mulVec_le_of_kernel {n : ℕ} [NeZero n] [Nonempty ι] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 4 / 2 * (ϱ - 1))
    (o : List ι) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Bd : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) {β : ℝ} (hβ : 0 ≤ β)
    (hBd : ∀ c i, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖Bd (c, i)‖ ≤ β)
    {W : ℝ} (hW : 0 ≤ W) (x : ι → ZMod n) (ν : ι) (i : κ)
    (hker : ∀ c, ‖flatVariationalH Unit o L k Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ())‖ ≤
      W *
          (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(a * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) :
    ‖(flatVariationalH κ o L k Ω *ᵥ Bd) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
      W * β * ((layerScale L k Ω x)⁻¹ *
        (2 * Fintype.card ι * (L * (1 + 2 / a) * layerSumConst (Fintype.card ι) L (a / 4)))) := by
  rw [flatVariationalH_mulVec_colour_apply o L k Ω Bd x ν i]
  exact norm_dotProduct_le_of_kernel hgeom hϱ hsep ha hcond x
    (fun q ↦ flatVariationalH Unit o L k Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ q)
    (fun r ↦ Bd (r.1, i)) hW hβ hker (fun c ↦ hBd c i)

/-- **The gradient summed bound of `H B` from its kernel** (CMP 102b (161), F.md:123, the `∇`
clause, summed by the count (162); the extract; at `U = 1`, every colour type): a step whose kernel
hypothesis is the second clause of `exists_norm_flatVariationalH_le`. -/
theorem norm_flatVariationalH_mulVec_sub_le_of_kernel {n : ℕ} [NeZero n] [Nonempty ι] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 4 / 2 * (ϱ - 1))
    (o : List ι) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Bd : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) {β : ℝ} (hβ : 0 ≤ β)
    (hBd : ∀ c i, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖Bd (c, i)‖ ≤ β)
    {W : ℝ} (hW : 0 ≤ W) (x : ι → ZMod n) (ν : ι) (μ : ι) (i : κ)
    (hker : ∀ c, ‖flatVariationalH Unit o L k Ω
        ⟨((x + Pi.single μ 1, ν), ()), Or.inl (mem_univ _)⟩ (c, ()) -
      flatVariationalH Unit o L k Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ (c, ())‖ ≤
      W *
          (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(a * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) :
    ‖(flatVariationalH κ o L k Ω *ᵥ Bd) ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
      (flatVariationalH κ o L k Ω *ᵥ Bd) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
      W * β * ((layerScale L k Ω x)⁻¹ *
        (2 * Fintype.card ι * (L * (1 + 2 / a) * layerSumConst (Fintype.card ι) L (a / 4)))) := by
  rw [flatVariationalH_mulVec_colour_apply o L k Ω Bd (x + Pi.single μ 1) ν i,
    flatVariationalH_mulVec_colour_apply o L k Ω Bd x ν i,
    mulVec_apply_sub_mulVec_apply_eq_dotProduct]
  exact norm_dotProduct_le_of_kernel hgeom hϱ hsep ha hcond x
    (fun q ↦ flatVariationalH Unit o L k Ω
      ⟨((x + Pi.single μ 1, ν), ()), Or.inl (mem_univ _)⟩ q -
      flatVariationalH Unit o L k Ω ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ q)
    (fun r ↦ Bd (r.1, i)) hW hβ hker (fun c ↦ hBd c i)

variable (ι) in
/-- **The summed bounds of `H B` at the flat background** (CMP 102b C.md:13, "`|HB| ≤ B₀
(L^jη)^{-1}|B|`, `|∇HB| ≤ B₀ (L^jη)^{-2}|B|` on `Ω_j`", and the `∂*∂` entry of (161), F.md:123,
summed against the data by the count (162), F.md:129; the extract; at `U = 1`, every colour type).
At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
WEAKER THAN THE PRINT, said first: the fourth entry of (161), `|ΔHB|`, is not here (its bound is
the fourth clause of `exists_norm_euclideanField_le_sum_of_isMinimizer`); the operators are those
of the torus geometry. There are `B_H ≥ 0` and
`ϱ₀`, depending on `d` and `L ≥ 2` only and bound before the volume, the depth, the domains, the
order, the colour type and the data, such that for separated domains (`ϱ ≥ ϱ₀`), every complete
axial order, every finite colour type `κ` and all data with `m_c^{-d} |B(c, i)| ≤ β`
(`m_c = L^{j(c)}`; the normalisation of C.md:13 on the carrier's line sums), `H = flatVariationalH`
satisfies `|HB| ≤ B_H β ℓ^{-1}`, `|∇HB| ≤ B_H β ℓ^{-2}` and `|Δ₁HB| ≤ B_H β ℓ^{-3}` entry by
entry. A THEOREM: the kernel bounds `exists_norm_flatVariationalH_le`,
`exists_norm_curlForm_flatVariationalH_col_le` at one colour, the colour pairs
(`exists_flatVariationalH_kronecker`, `exists_half_curl_bondOn_kronecker`) and the count
`norm_dotProduct_le_of_kernel`.
The entries `|HB|`, `|∇HB|` are CMP 102b (46) (p. 285); the entry `|Δ₁HB| ≤ B_H β ℓ^{-3}` at every
site with its layer scale is the carrier's layered form of the `∂*∂` entry of (161), which the print
states on a cube of the top scale (p. 303).
Witness of the hypotheses: `B = 0`, `β = 0`. -/
theorem exists_norm_flatVariationalH_mulVec_le_colour [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ BH ϱ₀ : ℝ, 0 ≤ BH ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (κ : Type u) [Fintype κ] [DecidableEq κ]
        (Bd : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) (β : ℝ), 0 ≤ β →
        (∀ c i, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖Bd (c, i)‖ ≤ β) →
        (∀ x ν i, ‖(flatVariationalH κ o L k Ω *ᵥ Bd) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          BH * β * (layerScale L k Ω x)⁻¹) ∧
        (∀ x ν μ i, ‖(flatVariationalH κ o L k Ω *ᵥ Bd)
            ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
          (flatVariationalH κ o L k Ω *ᵥ Bd) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
            BH * β * (layerScale L k Ω x ^ 2)⁻¹) ∧
        (∀ x ν i, ‖(((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *ᵥ
            (flatVariationalH κ o L k Ω *ᵥ Bd)) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          BH * β * (layerScale L k Ω x ^ 3)⁻¹) := by
  obtain ⟨B₀, δ₀, ϱH, hB₀, hδ₀, HH⟩ := exists_norm_flatVariationalH_le ι hL
  obtain ⟨B₁, δ₁, ϱC, hB₁, hδ₁, HC⟩ := exists_norm_curlForm_flatVariationalH_col_le ι hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hS₀ := layerSumConst_nonneg (Fintype.card ι) L (δ₀ / 4)
  have hS₁ := layerSumConst_nonneg (Fintype.card ι) L (δ₁ / 4)
  have hK₀ : 0 ≤ 2 * Fintype.card ι * (L * (1 + 2 / δ₀) *
      layerSumConst (Fintype.card ι) L (δ₀ / 4)) := by positivity
  have hK₁ : 0 ≤ 2 * Fintype.card ι * (L * (1 + 2 / δ₁) *
      layerSumConst (Fintype.card ι) L (δ₁ / 4)) := by positivity
  refine ⟨max (B₀ * (2 * Fintype.card ι * (L * (1 + 2 / δ₀) *
      layerSumConst (Fintype.card ι) L (δ₀ / 4))))
      (B₁ * (2 * Fintype.card ι * (L * (1 + 2 / δ₁) *
      layerSumConst (Fintype.card ι) L (δ₁ / 4)))),
    max (max ϱH ϱC) (max (2 + 16 * Fintype.card ι * Real.log L / δ₀)
      (2 + 16 * Fintype.card ι * Real.log L / δ₁)),
    le_max_of_le_left (mul_nonneg hB₀ hK₀),
    fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep κ _ _ Bd β hβ hBd ↦ ?_⟩
  have hϱH : ϱH ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱC : ϱC ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hc₀ : 2 + 16 * Fintype.card ι * Real.log L / δ₀ ≤ ϱ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
  have hc₁ : 2 + 16 * Fintype.card ι * Real.log L / δ₁ ≤ ϱ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hϱ)
  have hX₀ : 0 ≤ 16 * Fintype.card ι * Real.log L / δ₀ := by positivity
  have hϱ1 : 1 < ϱ := by linarith
  have hcond₀ : 2 * Fintype.card ι * Real.log L ≤ δ₀ / 4 / 2 * (ϱ - 1) := by
    have h : 16 * Fintype.card ι * Real.log L / δ₀ ≤ ϱ - 1 := by linarith
    rw [div_le_iff₀ hδ₀] at h
    linarith
  have hcond₁ : 2 * Fintype.card ι * Real.log L ≤ δ₁ / 4 / 2 * (ϱ - 1) := by
    have h : 16 * Fintype.card ι * Real.log L / δ₁ ≤ ϱ - 1 := by linarith
    rw [div_le_iff₀ hδ₁] at h
    linarith
  obtain ⟨-, -, hker⟩ := HH ϱ hϱH n k Ω o hgeom ho ho' hsep
  have hcurl := HC ϱ hϱC n k Ω o hgeom ho ho' hsep
  have hpos (z : ι → ZMod n) : 0 < layerScale L k Ω z := layerScale_pos (by omega) z
  -- the reset of a kernel sum to the summed form
  have fin : ∀ (Bk K P v : ℝ), Bk * K ≤ max (B₀ * (2 * Fintype.card ι * (L * (1 + 2 / δ₀) *
      layerSumConst (Fintype.card ι) L (δ₀ / 4))))
      (B₁ * (2 * Fintype.card ι * (L * (1 + 2 / δ₁) *
      layerSumConst (Fintype.card ι) L (δ₁ / 4)))) → 0 ≤ P → v ≤ Bk * β * (P * K) →
      v ≤ max (B₀ * (2 * Fintype.card ι * (L * (1 + 2 / δ₀) *
      layerSumConst (Fintype.card ι) L (δ₀ / 4))))
      (B₁ * (2 * Fintype.card ι * (L * (1 + 2 / δ₁) *
      layerSumConst (Fintype.card ι) L (δ₁ / 4)))) * β * P := by
    intro Bk K P v hBk hP hv
    have e : Bk * β * (P * K) = Bk * K * (β * P) := by ring
    have h2 := mul_le_mul_of_nonneg_right hBk (mul_nonneg hβ hP)
    rw [e] at hv
    linarith
  refine ⟨fun x ν i ↦ ?_, fun x ν μ i ↦ ?_, fun x ν i ↦ ?_⟩
  · refine fin B₀ _ _ _ (le_max_left _ _) (inv_nonneg.2 (hpos x).le) ?_
    exact norm_flatVariationalH_mulVec_le_of_kernel hgeom hϱ1 hsep hδ₀ hcond₀ o Bd hβ hBd hB₀
      x ν i (fun c ↦ (hker x ν c).1)
  · have hP : 0 ≤ (layerScale L k Ω x)⁻¹ := inv_nonneg.2 (hpos x).le
    have h := norm_flatVariationalH_mulVec_sub_le_of_kernel hgeom hϱ1 hsep hδ₀ hcond₀ o Bd hβ hBd
      (mul_nonneg hB₀ hP) x ν μ i (fun c ↦ (hker x ν c).2 μ)
    refine fin B₀ _ _ _ (le_max_left _ _) (inv_nonneg.2 (pow_pos (hpos x) 2).le) ?_
    refine h.trans (le_of_eq ?_)
    rw [← inv_pow]
    ring
  · rw [mulVec_mulVec, curlForm_mul_flatVariationalH_mulVec_colour_apply o L k Ω Bd x ν i]
    have hP : 0 ≤ (layerScale L k Ω x ^ 2)⁻¹ := inv_nonneg.2 (pow_pos (hpos x) 2).le
    have h := norm_dotProduct_le_of_kernel hgeom hϱ1 hsep hδ₁ hcond₁ x
      (fun q ↦ ((((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)) *
            flatVariationalH Unit o L k Ω) ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ q))
      (fun r ↦ Bd (r.1, i)) (mul_nonneg hB₁ hP) hβ
      (fun c ↦ (le_of_eq (congrArg norm
        (curlForm_mul_flatVariationalH_apply_unit o L k Ω x ν c))).trans (hcurl x ν c))
      (fun c ↦ hBd c i)
    refine fin B₁ _ _ _ (le_max_right _ _) (inv_nonneg.2 (pow_pos (hpos x) 3).le) ?_
    refine h.trans (le_of_eq ?_)
    rw [← inv_pow, ← inv_pow]
    ring

variable (ι) in
/-- **CMP 99a Proposition 3 at the flat background, a REDUCTION to the data premise; (1.62)
without the Hölder bound and without `|ΔA|`** (C.md:51–67, :145–221, the extract; (1.40) "`U₀, U₁U₀
∈ 𝔘_k({Ω_j}, α₀)`", (1.41) "`U₁ = e^{iηA}, |A| < α₂(L^jη)^{-1}` on `Ω_j`", (1.42) "`R(U₀)D*A = 0,
Q_j(U₀, ηA) = B` on `Λ_j`, `|B| < 2dLα₁`", (1.61) and the conclusion (1.62) with "`B₁ = 5dLB₀`"; at
`U₀ = 1`, unit spacing, `m × m` matrix fields vectorised entrywise).
At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
REDUCTION, premise named first: the bound `m_c^{-d} |𝒬A| ≤ 2 d L α₁ + C₂ α₂′²` of the LINEAR
averages on the bonds of the levels. It is the bound of `B₁ = B − C_j(L^jηA)` that the print derives
from the data clause of (1.42) ("`Q_j(U₀, ηA) = B` on `Λ_j`, `|B| < 2dLα₁`", CMP 99a extract
C.md:65) by (1.56) (C.md:171–173, CMP 98 Proposition 4). The data clause of (1.42) itself is not a
premise here, and (1.56) at the flat chain's objects is owed. Not counted as Proposition 3. GIVEN
THAT PREMISE: (1.62) for `|A|`, `|∇A|` and `|D*DA|` with the constant reset to `5 d L B`. WEAKER
THAN THE PRINT, said first: no Hölder bound and no `|ΔA|`; `α₂` enters as `α₂′ = L³ |m| α₂`, so the
admissible `α₂` depends on the matrix size; of (1.40) only the bound (1.9) of `D*∂U₁`; a bond
carries the scale of its base point; `Ω₀` is the torus; unit spacing.
There are
`B ≥ 0` and `ϱ₀`, depending on `d` and `L ≥ 2` only and bound before the volume, the depth, the
domains, the order, the matrix size, the field and the constants, such that for separated domains
(`ϱ ≥ ϱ₀`), every complete axial order and every self-adjoint `m × m` field `Y` with `A = vec Y`,
under `72 d B α₂′ ≤ 1`, `50 d α₂′ ≤ 1` and (1.61) `20 d α₀ α₂′ + 2 (1 + C₂) α₂′² ≤ α₀ + α₁`:
`|D*∂ e^{iY}(l)| ≤ α₀ ℓ(l₋)^{-3}`, `|Y(l)| ≤ α₂ ℓ(l₋)^{-1}`, `ℛ 𝒟ᴴ A = 0` and the data bound give
`|A| ≤ 5dLB(α₀ + α₁) ℓ^{-1}`, `|∇A| ≤ 5dLB(α₀ + α₁) ℓ^{-2}`, `|Δ₁A| ≤ 5dLB(α₀ + α₁) ℓ^{-3}` entry by
entry: (1.62) with the constant reset, never raised to the depth. The other steps are theorems:
(1.55) is `forall_norm_curlForm_vec_le_of_twistField`, (1.57)–(1.59) for `A₁ = A - HB` is
`exists_norm_le_of_curlForm_eq_source_colour`, the entries of `HB` are
`exists_norm_flatVariationalH_mulVec_le_colour`, the reset is `le_reset_of_le_bracket`. Witness of
the hypotheses: `Y = 0`, `A = 0`, all constants `0`. -/
theorem exists_norm_le_card_mul_of_twistField_landau [Nonempty ι] {L : ℕ} [NeZero L]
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
          (5 * (Fintype.card ι : ℝ) * L * B * (α₀ + α₁)) * (layerScale L k Ω x ^ 3)⁻¹) := by
  obtain ⟨B₀', ϱ₁, hB₀', H1⟩ := exists_norm_le_of_curlForm_eq_source_colour ι hL
  obtain ⟨BH, ϱ₂, hBH, H2⟩ := exists_norm_flatVariationalH_mulVec_le_colour ι hL
  refine ⟨max B₀' BH, max (max ϱ₁ ϱ₂) (4 * L), le_max_of_le_left hB₀',
    fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep m _ _ Y A α₀ α₁ b C₂ hA hα₀ hα₁ hb hC₂ hb₁ hb₂ ha hD
      hY hRA hdata ↦ ?_⟩
  have hϱ₁ : ϱ₁ ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ₂ : ϱ₂ ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱ₄ : 4 * (L : ℝ) ≤ ϱ := (le_max_right _ _).trans hϱ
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
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hdL : 1 ≤ d * (L : ℝ) := by
    have h1 : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
    have h2 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    nlinarith
  have hB0 : 0 ≤ max B₀' BH := le_max_of_le_left hB₀'
  have hpos (x : ι → ZMod n) : 0 < layerScale L k Ω x :=
    lt_of_lt_of_le one_pos (one_le_layerScale hgeom.one_le x)
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = ⨆ q : (ι → ZMod n) × ι × ι × (m × m), layerScale L k Ω q.1 ^ 2 *
      ‖A ⟨((q.1 + Pi.single q.2.2.1 1, q.2.1), q.2.2.2), Or.inl (mem_univ _)⟩ -
        A ⟨((q.1, q.2.1), q.2.2.2), Or.inl (mem_univ _)⟩‖ := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by
    rw [hGdef]
    exact Real.iSup_nonneg fun q ↦ mul_nonneg (pow_nonneg (hpos q.1).le 2) (norm_nonneg _)
  have hGe : ∀ x ν μ i, ‖A ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
            A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤ G * (layerScale L k Ω x ^ 2)⁻¹ := by
    intro x ν μ i
    rw [le_mul_inv_iff₀ (pow_pos (hpos x) 2), mul_comm, hGdef]
    exact le_ciSup (f := fun q : (ι → ZMod n) × ι × ι × (m × m) ↦ layerScale L k Ω q.1 ^ 2 *
      ‖A ⟨((q.1 + Pi.single q.2.2.1 1, q.2.1), q.2.2.2), Or.inl (mem_univ _)⟩ -
        A ⟨((q.1, q.2.1), q.2.2.2), Or.inl (mem_univ _)⟩‖) (Set.finite_range _).bddAbove
      (x, ν, μ, i)
  have hβ : 0 ≤ 2 * d * L * α₁ + C₂ * b' ^ 2 := by
    have p4 : 0 ≤ d * L * α₁ := mul_nonneg (mul_nonneg hd0 (Nat.cast_nonneg L)) hα₁
    have p5 : 0 ≤ C₂ * b' ^ 2 := mul_nonneg hC₂ (sq_nonneg b')
    nlinarith
  obtain ⟨h1, h2, h3, -⟩ := H1 ϱ hϱ₁ n k Ω o hgeom ho ho' hsep (m × m) A
    (A - flatVariationalH (m × m) o L k Ω *ᵥ Bd) J Bd
    (2 * α₀ + 36 * d * b' * G + 50 * d * b' ^ 3 + 10 * d * α₀ * b') hBd.symm hRA hJ.symm rfl
    (hJb G hG0 hGe)
  obtain ⟨w1, w2, w3⟩ := H2 ϱ hϱ₂ n k Ω o hgeom ho ho' hsep (m × m) Bd
    (2 * d * L * α₁ + C₂ * b' ^ 2) hβ (fun c i ↦ by rw [hBd]; exact hdata c i)
  have hAdec : A = (A - flatVariationalH (m × m) o L k Ω *ᵥ Bd) +
      flatVariationalH (m × m) o L k Ω *ᵥ Bd := (sub_add_cancel _ _).symm
  have e1 : 0 ≤ (2 * α₀ + 36 * d * b' * G + 50 * d * b' ^ 3 + 10 * d * α₀ * b') := by
    have p1 : 0 ≤ d * b' * G := mul_nonneg (mul_nonneg hd0 hb'0) hG0
    have p2 : 0 ≤ d * b' ^ 3 := mul_nonneg hd0 (pow_nonneg hb'0 3)
    have p3 : 0 ≤ d * α₀ * b' := mul_nonneg (mul_nonneg hd0 hα₀) hb'0
    nlinarith
  have hbr : B₀' * (2 * α₀ + 36 * d * b' * G + 50 * d * b' ^ 3 + 10 * d * α₀ * b') +
      BH * (2 * d * L * α₁ + C₂ * b' ^ 2) ≤
      max B₀' BH * (2 * α₀ + 2 * d * L * α₁ + 36 * d * b' * G + 50 * d * b' ^ 3 +
        10 * d * α₀ * b' + C₂ * b' ^ 2) := by
    have q1 := mul_le_mul_of_nonneg_right (le_max_left B₀' BH) e1
    have q2 := mul_le_mul_of_nonneg_right (le_max_right B₀' BH) hβ
    nlinarith
  have c2 : ∀ x ν μ i, ‖A ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
      A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
      (B₀' * (2 * α₀ + 36 * d * b' * G + 50 * d * b' ^ 3 + 10 * d * α₀ * b') +
        BH * (2 * d * L * α₁ + C₂ * b' ^ 2)) * (layerScale L k Ω x ^ 2)⁻¹ := by
    intro x ν μ i
    rw [hAdec, Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h2 x ν μ i) (w2 x ν μ i))
  have hGb : G ≤ max B₀' BH * (2 * α₀ + 2 * d * L * α₁ + 36 * d * b' * G + 50 * d * b' ^ 3 +
      10 * d * α₀ * b' + C₂ * b' ^ 2) := by
    nth_rewrite 1 [hGdef]
    refine Real.iSup_le (fun q ↦ ?_) (mul_nonneg hB0 (by nlinarith))
    have h := c2 q.1 q.2.1 q.2.2.1 q.2.2.2
    rw [le_mul_inv_iff₀ (pow_pos (hpos q.1) 2)] at h
    exact (le_of_eq (mul_comm _ _)).trans (h.trans hbr)
  have key : ∀ X : ℝ, X ≤ max B₀' BH * (2 * α₀ + 2 * d * L * α₁ + 36 * d * b' * G +
      50 * d * b' ^ 3 + 10 * d * α₀ * b' + C₂ * b' ^ 2) →
      X ≤ 5 * d * L * max B₀' BH * (α₀ + α₁) := fun X hX ↦
    (le_reset_of_le_bracket hd0 hdL hB0 hC₂ hα₀ hα₁ hb'0 hG0 hGb hX hb₁ hb₂ ha).2
  refine ⟨fun x ν i ↦ ?_, fun x ν μ i ↦ ?_, fun x ν i ↦ ?_⟩
  · have h : ‖A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
        (B₀' * (2 * α₀ + 36 * d * b' * G + 50 * d * b' ^ 3 + 10 * d * α₀ * b') +
          BH * (2 * d * L * α₁ + C₂ * b' ^ 2)) * (layerScale L k Ω x)⁻¹ := by
      rw [hAdec, Pi.add_apply, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (h1 x ν i) (w1 x ν i))
    rw [le_mul_inv_iff₀ (hpos x)] at h ⊢
    exact key _ (h.trans hbr)
  · have h := c2 x ν μ i
    rw [le_mul_inv_iff₀ (pow_pos (hpos x) 2)] at h ⊢
    exact key _ (h.trans hbr)
  · have h : ‖(((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ (m × m) →L[ℂ]
                EuclideanSpace ℂ (m × m))))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) (m × m) → _)
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) (m × m) → _)) *ᵥ A)
            ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
        (B₀' * (2 * α₀ + 36 * d * b' * G + 50 * d * b' ^ 3 + 10 * d * α₀ * b') +
          BH * (2 * d * L * α₁ + C₂ * b' ^ 2)) * (layerScale L k Ω x ^ 3)⁻¹ := by
      rw [hAdec, mulVec_add, Pi.add_apply, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (h3 x ν i) (w3 x ν i))
    rw [le_mul_inv_iff₀ (pow_pos (hpos x) 3)] at h ⊢
    exact key _ (h.trans hbr)

end LatticeGauge.Multiscale
