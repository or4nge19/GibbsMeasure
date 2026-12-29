/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatCriticalColour
public import GibbsMeasure.Model.LatticeGauge.LandauChartReset

/-!
# CMP 99a Proposition 3 at the flat background: the source form of the Landau representative

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 99 (1985) 75 (CMP 99a), the extract `10.1007@BF01466594/sections` (not a scan),
C.md:149–221: from (1.40)–(1.42) the Landau representative `A` of `U₁ = e^{iηA}` solves
"`D*_{U₀} D_{U₀} A = J`" (C.md:153) with the bound (1.55) on `J`; with `L^j η Q_j A = B₁` and
"the translation `A = A₁ + H(U₀) B₁`" (C.md:173) it solves (1.57),
"`D* D A₁ = J − D* D H(U₀) B₁`, `Q_j A₁ = 0` on `Λ_j`, `R(U₀) D* A₁ = 0`", whose solution (1.58)
obeys the bounds (1.59) "`|A|_(−1), |∇A|_(−2), |D*DA|_(−3), |ΔA|_(−3) ≤ B₀ (|J|_(−3) + |B₁|)`"
(C.md:199). Proposition 3 (C.md:221) then resets the constant to `5 d L B₀` through (1.60)–(1.62).
This file states the linear core (1.57)–(1.59) at `U₀ = 1` on the carrier's flat operators, for
every colour type (the `𝔤`-valued forms vectorised entrywise):

* `exists_norm_le_of_curlForm_eq_source_colour`: if `Δ₁ A = J` with `|J|_(−3) ≤ F`, `𝒬 A = B`
  and `ℛ 𝒟ᴴ A = 0`, then `A₁ = A − H B` has the four entries of (1.59) with `B₀′ F`, `B₀′`
  depending on `d` and `L` only — the carrier's form of (165)–(167) at the source `f = −J`, for
  which criticality on the fibre holds identically (`Δ₁ A + f = 0`);
* `exists_norm_le_add_of_curlForm_eq_source_colour`: (1.59) for `A = A₁ + H B` itself, given the
  four entries of `H B` (REDUCTION to them: (161), C.md:13, summed against the data; its kernel
  form is `exists_norm_flatVariationalH_le`).
* `exists_norm_le_card_mul_of_curlForm_eq_source_reset`: Proposition 3 itself, (1.55) and (1.59)
  with (1.61) give (1.62), the constant reset to `5 d L B` (REDUCTION to (1.55) and to the entries
  of `H B`).

WEAKER THAN THE PRINT, said first: the bound of `J` is a hypothesis (its derivation from
(1.40)–(1.42) by the basic estimate (1.54) at the carrier's objects is owed; the corrected local
form of (1.54) is `norm_plaquetteDivergence_twistField_sub_sub_le`); the data `B` are the carrier's
line-sum data `𝒬 A` (the linear part of CMP 98 Proposition 4, (1.56)), not `B₁ = B − C_j(L^j η A)`;
`H B` enters through its four entries, not through `|B₁|`; the operators are those of the torus
geometry (for `Ω₀` a proper subset of the torus their identification with the print's is owed); the
Hölder bound of (1.62) is not here.
-/

@[expose] public section

open Finset Matrix

universe u

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

variable (ι) in
/-- **CMP 99a (1.57)–(1.59) at the flat background, for the fluctuation** (C.md:149–199, the
extract; at `U₀ = 1`, for every colour type): there are `B₀′ ≥ 0` and `ϱ₀`, depending on `d` and
`L ≥ 2` only, bound before the volume, the depth, the domains, the order and the colour type, such
that for separated domains (`ϱ ≥ ϱ₀`), every complete axial order, every finite colour type and
every `1`-form `A` with `𝒬 A = B`, `ℛ 𝒟ᴴ A = 0` and `Δ₁ A = J`, `|J(x, ν)| ≤ F ℓ(x)^{-3}` entry
by entry, the fluctuation `A₁ = A − H B` satisfies `|A₁| ≤ B₀′ F ℓ^{-1}`, `|∇A₁| ≤ B₀′ F ℓ^{-2}`,
`|Δ₁ A₁|, |(Δ₁ + 𝒟 𝒟ᴴ) A₁| ≤ B₀′ F ℓ^{-3}`. At the flat background (U₀ = 1), the §F use of CMP
102b; the regular-background form is owed. WEAKER THAN THE PRINT, said first: the bound of `J`
((1.55)) is a hypothesis; the data are the carrier's line sums `𝒬 A`; the torus-geometry operators.
A THEOREM: `exists_norm_le_max_of_forall_star_dotProduct_eq_zero_of_source_colour` at the source
`f = −J`, where `Δ₁ A + f = 0` makes criticality on the fibre hold. Witness of the hypotheses:
`A = 0`, `B = 0`, `J = 0`, `F = 0`. -/
theorem exists_norm_le_of_curlForm_eq_source_colour {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ B₀' ϱ₀ : ℝ, 0 ≤ B₀' ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (κ : Type u) [Fintype κ] [DecidableEq κ]
        (A A₁ J : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ)
        (Bd : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) (F : ℝ),
        (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *ᵥ A = Bd →
        flatLandauCodiff κ o L k Ω *ᵥ A = 0 →
        ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *ᵥ A = J →
        A₁ = A - flatVariationalH κ o L k Ω *ᵥ Bd →
        (∀ x ν i, ‖J ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤ F * (layerScale L k Ω x ^ 3)⁻¹) →
        (∀ x ν i, ‖A₁ ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          B₀' * F * (layerScale L k Ω x)⁻¹) ∧
        (∀ x ν μ i, ‖A₁
            ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
          A₁ ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
            B₀' * F * (layerScale L k Ω x ^ 2)⁻¹) ∧
        (∀ x ν i, ‖(((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *ᵥ
            A₁) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          B₀' * F * (layerScale L k Ω x ^ 3)⁻¹) ∧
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
                _))ᴴ) *ᵥ
            A₁) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          B₀' * F * (layerScale L k Ω x ^ 3)⁻¹) := by
  obtain ⟨B₀, B, Bp, ϱ₀, hB₀, hB, hBp, H⟩ :=
    exists_norm_le_max_of_forall_star_dotProduct_eq_zero_of_source_colour ι hL
  refine ⟨max B₀ (1 + B + Bp * B₀), ϱ₀, le_max_of_le_left hB₀,
    fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep κ _ _ A A₁ J Bd F hQA hRA hJ hA₁ hJb ↦ ?_⟩
  refine H ϱ hϱ n k Ω o hgeom ho ho' hsep κ (-J) A A₁ Bd F hQA hRA (fun δ _ ↦ ?_) hA₁
    (fun x ν i ↦ ?_)
  · rw [hJ, add_neg_cancel, dotProduct_zero]
  · rw [Pi.neg_apply, norm_neg]
    exact hJb x ν i

variable (ι) in
/-- **CMP 99a (1.58)–(1.59) at the flat background, for the representative** (C.md:173–199, the
extract; "`A = A₁ + H(U₀) B₁`"; at `U₀ = 1`, every colour type). At the flat background (U₀ = 1),
the §F use of CMP 102b; the regular-background form is owed. REDUCTION to the four entries of `H B`
(premise named first: `|H B| ≤ F_B ℓ^{-1}`, `|∇ H B| ≤ F_B ℓ^{-2}`, `|Δ₁ H B|, |(Δ₁ + 𝒟 𝒟ᴴ) H B| ≤
F_B ℓ^{-3}` — the print's (161) and C.md:13 summed against the data; the carrier has the kernel
form `exists_norm_flatVariationalH_le`, not this summed form). WEAKER THAN THE PRINT, said first:
the bound of `J` ((1.55)) is a hypothesis; the data are the carrier's line sums `𝒬 A`; the
torus-geometry operators. With `B₀′` of `exists_norm_le_of_curlForm_eq_source_colour`: for `A`
with `𝒬 A = B`, `ℛ 𝒟ᴴ A = 0`, `Δ₁ A = J`, `|J|_(−3) ≤ F`, all four entries of `A` are at most
`(B₀′ F + F_B) ℓ^{-1}`, `ℓ^{-2}`, `ℓ^{-3}`, `ℓ^{-3}` — the form of (1.59) with `|B₁|` replaced by
`F_B`.
Witness of the hypotheses: `A = 0`, `B = 0`, `J = 0`, `F = F_B = 0`. -/
theorem exists_norm_le_add_of_curlForm_eq_source_colour {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ B₀' ϱ₀ : ℝ, 0 ≤ B₀' ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (κ : Type u) [Fintype κ] [DecidableEq κ]
        (A J : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ)
        (Bd : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) (F FB : ℝ),
        (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *ᵥ A = Bd →
        flatLandauCodiff κ o L k Ω *ᵥ A = 0 →
        ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *ᵥ A = J →
        (∀ x ν i, ‖J ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤ F * (layerScale L k Ω x ^ 3)⁻¹) →
        (∀ x ν i, ‖(flatVariationalH κ o L k Ω *ᵥ Bd) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          FB * (layerScale L k Ω x)⁻¹) ∧
        (∀ x ν μ i, ‖(flatVariationalH κ o L k Ω *ᵥ Bd)
            ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
          (flatVariationalH κ o L k Ω *ᵥ Bd) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
            FB * (layerScale L k Ω x ^ 2)⁻¹) ∧
        (∀ x ν i, ‖(((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *ᵥ
            (flatVariationalH κ o L k Ω *ᵥ Bd)) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          FB * (layerScale L k Ω x ^ 3)⁻¹) ∧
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
                _))ᴴ) *ᵥ
            (flatVariationalH κ o L k Ω *ᵥ Bd)) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          FB * (layerScale L k Ω x ^ 3)⁻¹) →
        (∀ x ν i, ‖A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (B₀' * F + FB) * (layerScale L k Ω x)⁻¹) ∧
        (∀ x ν μ i, ‖A
            ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
          A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
            (B₀' * F + FB) * (layerScale L k Ω x ^ 2)⁻¹) ∧
        (∀ x ν i, ‖(((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *ᵥ
            A) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (B₀' * F + FB) * (layerScale L k Ω x ^ 3)⁻¹) ∧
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
                _))ᴴ) *ᵥ
            A) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (B₀' * F + FB) * (layerScale L k Ω x ^ 3)⁻¹) := by
  obtain ⟨B₀', ϱ₀, hB₀', H⟩ := exists_norm_le_of_curlForm_eq_source_colour ι hL
  refine ⟨B₀', ϱ₀, hB₀', fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep κ _ _ A J Bd F FB hQA hRA hJ hJb
    hW ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := H ϱ hϱ n k Ω o hgeom ho ho' hsep κ A
    (A - flatVariationalH κ o L k Ω *ᵥ Bd) J Bd F hQA hRA hJ rfl hJb
  obtain ⟨w1, w2, w3, w4⟩ := hW
  have hA : A = (A - flatVariationalH κ o L k Ω *ᵥ Bd) + flatVariationalH κ o L k Ω *ᵥ Bd :=
    (sub_add_cancel _ _).symm
  refine ⟨fun x ν i ↦ ?_, fun x ν μ i ↦ ?_, fun x ν i ↦ ?_, fun x ν i ↦ ?_⟩
  · rw [hA, Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h1 x ν i) (w1 x ν i))
  · rw [hA, Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h2 x ν μ i) (w2 x ν μ i))
  · rw [hA, mulVec_add, Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h3 x ν i) (w3 x ν i))
  · rw [hA, mulVec_add, Pi.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h4 x ν i) (w4 x ν i))

variable (ι) in
/-- **CMP 99a Proposition 3 at the flat background** (C.md:149–221, the extract: (1.55), (1.59),
the assumption (1.61) "`2α₂² + 20dα₀α₂ + 2C₂α₂² ≤ α₀ + α₁`" and the conclusion (1.62) with
"`B₁ = 5dLB₀`"; at `U₀ = 1`, every colour type). At the flat background (U₀ = 1), the §F use of CMP
102b; the regular-background form is owed. REDUCTION, premises named first: (i) the bound (1.55) of
`J = Δ₁ A` in terms of the gradient amplitude, `|J|_(−3) ≤ 2α₀ + 36 d α₂ G + 50 d α₂³ + 10 d α₀ α₂`
for every `G ≥ |∇A|_(−2)` (C.md:157–163; its derivation from (1.40)–(1.41) by the basic estimate
(1.54) at the carrier's objects is owed); (ii) the four entries of `H B` at most
`B_H (2 d L α₁ + C₂ α₂²)` ((161) and C.md:13 summed against the data, with the bound
`|B₁| < 2 d L α₁ + C₂ α₂²` of C.md:173; the kernel form is `exists_norm_flatVariationalH_le`).
WEAKER THAN THE PRINT, said first: the data are the carrier's line sums `𝒬 A` (the linear part of
CMP 98 Proposition 4); the torus-geometry operators; the Hölder bound of (1.62) is not here; the
smallness is stated with the larger constant `B = max B₀′ B_H`. There are `B₀′ ≥ 0` and `ϱ₀`,
depending on `d` and `L ≥ 2` only and bound before the volume, the depth, the domains, the order,
the colour type, the field and `α₀, α₁, α₂, C₂, B_H`, such that under (i), (ii), `72 d B α₂ ≤ 1`,
`50 d α₂ ≤ 1` and (1.61) in the form `20 d α₀ α₂ + 2 (1 + C₂) α₂² ≤ α₀ + α₁`, every `A` with
`𝒬 A = B`, `ℛ 𝒟ᴴ A = 0` has `|A| ≤ 5 d L B (α₀ + α₁) ℓ^{-1}`, `|∇A| ≤ 5 d L B (α₀ + α₁) ℓ^{-2}`,
`|Δ₁ A|, |(Δ₁ + 𝒟 𝒟ᴴ) A| ≤ 5 d L B (α₀ + α₁) ℓ^{-3}`: the constant reset of (1.62), never raised to
the depth. The gradient amplitude `G` is the largest `ℓ² |∇A|` (`Real.iSup_le`), and the reset is
`le_reset_of_le_bracket`. Witness of the hypotheses: `A = 0`, `B = 0`, `J = 0`, all constants
`0`. -/
theorem exists_norm_le_card_mul_of_curlForm_eq_source_reset {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ B₀' ϱ₀ : ℝ, 0 ≤ B₀' ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (κ : Type u) [Fintype κ] [DecidableEq κ]
        (A J : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ)
        (Bd : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) (BH α₀ α₁ b C₂ : ℝ),
        0 ≤ BH → 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ b → 0 ≤ C₂ →
        72 * (Fintype.card ι : ℝ) * max B₀' BH * b ≤ 1 → 50 * (Fintype.card ι : ℝ) * b ≤ 1 →
        20 * (Fintype.card ι : ℝ) * α₀ * b + 2 * (1 + C₂) * b ^ 2 ≤ α₀ + α₁ →
        (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *ᵥ A = Bd →
        flatLandauCodiff κ o L k Ω *ᵥ A = 0 →
        ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *ᵥ A = J →
        (∀ G : ℝ, 0 ≤ G → (∀ x ν μ i, ‖A ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
            A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤ G * (layerScale L k Ω x ^ 2)⁻¹) →
          ∀ x ν i, ‖J ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
            (2 * α₀ + 36 * (Fintype.card ι : ℝ) * b * G + 50 * (Fintype.card ι : ℝ) * b ^ 3 +
              10 * (Fintype.card ι : ℝ) * α₀ * b) * (layerScale L k Ω x ^ 3)⁻¹) →
        (∀ x ν i, ‖(flatVariationalH κ o L k Ω *ᵥ Bd) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (BH *
            (2 * (Fintype.card ι : ℝ) * L * α₁ + C₂ * b ^ 2)) * (layerScale L k Ω x)⁻¹) ∧
        (∀ x ν μ i, ‖(flatVariationalH κ o L k Ω *ᵥ Bd)
            ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
          (flatVariationalH κ o L k Ω *ᵥ Bd) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
            (BH *
            (2 * (Fintype.card ι : ℝ) * L * α₁ + C₂ * b ^ 2)) * (layerScale L k Ω x ^ 2)⁻¹) ∧
        (∀ x ν i, ‖(((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *ᵥ
            (flatVariationalH κ o L k Ω *ᵥ Bd)) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (BH *
            (2 * (Fintype.card ι : ℝ) * L * α₁ + C₂ * b ^ 2)) * (layerScale L k Ω x ^ 3)⁻¹) ∧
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
                _))ᴴ) *ᵥ
            (flatVariationalH κ o L k Ω *ᵥ Bd)) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (BH *
            (2 * (Fintype.card ι : ℝ) * L * α₁ + C₂ * b ^ 2)) * (layerScale L k Ω x ^ 3)⁻¹) →
        (∀ x ν i, ‖A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (5 * (Fintype.card ι : ℝ) * L * max B₀' BH *
            (α₀ + α₁)) * (layerScale L k Ω x)⁻¹) ∧
        (∀ x ν μ i, ‖A
            ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
          A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
            (5 * (Fintype.card ι : ℝ) * L * max B₀' BH *
            (α₀ + α₁)) * (layerScale L k Ω x ^ 2)⁻¹) ∧
        (∀ x ν i, ‖(((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *ᵥ
            A) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (5 * (Fintype.card ι : ℝ) * L * max B₀' BH *
            (α₀ + α₁)) * (layerScale L k Ω x ^ 3)⁻¹) ∧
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
                _))ᴴ) *ᵥ
            A) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (5 * (Fintype.card ι : ℝ) * L * max B₀' BH *
            (α₀ + α₁)) * (layerScale L k Ω x ^ 3)⁻¹) := by
  obtain ⟨B₀', ϱ₀, hB₀', H⟩ := exists_norm_le_add_of_curlForm_eq_source_colour ι hL
  refine ⟨B₀', ϱ₀, hB₀', fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep κ _ _ A J Bd BH α₀ α₁ b C₂ hBH
    hα₀ hα₁ hb hC₂ hb₁ hb₂ ha hQA hRA hJ hJb hW ↦ ?_⟩
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hdL : 1 ≤ d * (L : ℝ) := by
    have h1 : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
    have h2 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    nlinarith
  have hB0 : 0 ≤ max B₀' BH := le_max_of_le_left hB₀'
  have hpos (x : ι → ZMod n) : 0 < layerScale L k Ω x :=
    lt_of_lt_of_le one_pos (one_le_layerScale hgeom.one_le x)
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = ⨆ q : (ι → ZMod n) × ι × ι × κ, layerScale L k Ω q.1 ^ 2 *
      ‖A ⟨((q.1 + Pi.single q.2.2.1 1, q.2.1), q.2.2.2), Or.inl (mem_univ _)⟩ -
        A ⟨((q.1, q.2.1), q.2.2.2), Or.inl (mem_univ _)⟩‖ := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by
    rw [hGdef]
    exact Real.iSup_nonneg fun q ↦ mul_nonneg (pow_nonneg (hpos q.1).le 2) (norm_nonneg _)
  have hGe : ∀ x ν μ i, ‖A ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
            A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤ G * (layerScale L k Ω x ^ 2)⁻¹ := by
    intro x ν μ i
    rw [le_mul_inv_iff₀ (pow_pos (hpos x) 2), mul_comm, hGdef]
    exact le_ciSup (f := fun q : (ι → ZMod n) × ι × ι × κ ↦ layerScale L k Ω q.1 ^ 2 *
      ‖A ⟨((q.1 + Pi.single q.2.2.1 1, q.2.1), q.2.2.2), Or.inl (mem_univ _)⟩ -
        A ⟨((q.1, q.2.1), q.2.2.2), Or.inl (mem_univ _)⟩‖) (Set.finite_range _).bddAbove
      (x, ν, μ, i)
  obtain ⟨h1, h2, h3, h4⟩ := H ϱ hϱ n k Ω o hgeom ho ho' hsep κ A J Bd
    (2 * α₀ + 36 * d * b * G + 50 * d * b ^ 3 + 10 * d * α₀ * b)
    (BH * (2 * d * L * α₁ + C₂ * b ^ 2)) hQA hRA hJ
    (hJb G hG0 hGe) hW
  have e1 : 0 ≤ (2 * α₀ + 36 * d * b * G + 50 * d * b ^ 3 + 10 * d * α₀ * b) := by
    have p1 : 0 ≤ d * b * G := mul_nonneg (mul_nonneg hd0 hb) hG0
    have p2 : 0 ≤ d * b ^ 3 := mul_nonneg hd0 (pow_nonneg hb 3)
    have p3 : 0 ≤ d * α₀ * b := mul_nonneg (mul_nonneg hd0 hα₀) hb
    nlinarith
  have e2 : 0 ≤ 2 * d * L * α₁ + C₂ * b ^ 2 := by
    have p4 : 0 ≤ d * L * α₁ := mul_nonneg (mul_nonneg hd0 (Nat.cast_nonneg L)) hα₁
    have p5 : 0 ≤ C₂ * b ^ 2 := mul_nonneg hC₂ (sq_nonneg b)
    nlinarith
  have hbr : B₀' * (2 * α₀ + 36 * d * b * G + 50 * d * b ^ 3 + 10 * d * α₀ * b) +
      (BH * (2 * d * L * α₁ + C₂ * b ^ 2)) ≤
      max B₀' BH * (2 * α₀ + 2 * d * L * α₁ + 36 * d * b * G + 50 * d * b ^ 3 +
        10 * d * α₀ * b + C₂ * b ^ 2) := by
    have q1 := mul_le_mul_of_nonneg_right (le_max_left B₀' BH) e1
    have q2 := mul_le_mul_of_nonneg_right (le_max_right B₀' BH) e2
    nlinarith
  have hGb : G ≤ max B₀' BH * (2 * α₀ + 2 * d * L * α₁ + 36 * d * b * G + 50 * d * b ^ 3 +
      10 * d * α₀ * b + C₂ * b ^ 2) := by
    nth_rewrite 1 [hGdef]
    refine Real.iSup_le (fun q ↦ ?_) (mul_nonneg hB0 (by nlinarith))
    have h := h2 q.1 q.2.1 q.2.2.1 q.2.2.2
    rw [le_mul_inv_iff₀ (pow_pos (hpos q.1) 2)] at h
    exact (le_of_eq (mul_comm _ _)).trans (h.trans hbr)
  have key : ∀ X : ℝ, X ≤ max B₀' BH * (2 * α₀ + 2 * d * L * α₁ + 36 * d * b * G +
      50 * d * b ^ 3 + 10 * d * α₀ * b + C₂ * b ^ 2) →
      X ≤ 5 * d * L * max B₀' BH * (α₀ + α₁) := fun X hX ↦
    (le_reset_of_le_bracket hd0 hdL hB0 hC₂ hα₀ hα₁ hb hG0 hGb hX hb₁ hb₂ ha).2
  refine ⟨fun x ν i ↦ ?_, fun x ν μ i ↦ ?_, fun x ν i ↦ ?_, fun x ν i ↦ ?_⟩
  · have h := h1 x ν i
    rw [le_mul_inv_iff₀ (hpos x)] at h ⊢
    exact key _ (h.trans hbr)
  · have h := h2 x ν μ i
    rw [le_mul_inv_iff₀ (pow_pos (hpos x) 2)] at h ⊢
    exact key _ (h.trans hbr)
  · have h := h3 x ν i
    rw [le_mul_inv_iff₀ (pow_pos (hpos x) 3)] at h ⊢
    exact key _ (h.trans hbr)
  · have h := h4 x ν i
    rw [le_mul_inv_iff₀ (pow_pos (hpos x) 3)] at h ⊢
    exact key _ (h.trans hbr)

end LatticeGauge.Multiscale
