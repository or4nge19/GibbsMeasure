/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumStepTwistRoot
public import GibbsMeasure.Model.LatticeGauge.BlockSumStepDomination
public import GibbsMeasure.Model.LatticeGauge.NoncommutingBackgroundWitness

/-!
# CMP 99b (3.79): the one-step block-sum average at a twisted background

Said first: the objects are the carrier's one-step block-sum averages
`Q^B(V) = stepBlockSumAverage contourFamily V` over the block average (0.4) of T. Bałaban, CMP 109
(1987), with the contour family (a READING of the print's `Q(V)`, CMP 99b (1985) extract B.md:317,
over CMP 98 (42)), on HERMITIAN fields `B`, `B'` (the print's `B` is complex, B.md:317, and
`Q(exp (i B) V)` is analytic in it: not stated here). WEAKER than (3.79) (extract B.md:319–327):
the constant depends on `d`, `L` and the colour algebra ("depends only on `d` and `L`",
B.md:329, read so); the support sum runs over the set `R(c)` of the fine links with both end
points in the two blocks of `c`, the carrier's reading of the bonds of `B(c-) ∪ B(c+)` of CMP 98
(140), so that `∑_{R(c)} |B'| = L^d Q''|B'|(c)`; the hypothesis on `V` is that the loops of the
double-contour average of `c` are within `r` of `1`, in the place of the domain (3.37) of the
averaged backgrounds; `sup |B|` is the supremum over `R(c)` only. The route is not the print's
(ALTERNATIVE PROOF): the root part (`exists_norm_stepAverageDeriv_sub_le`) and the coarse gauge
direction (`exists_norm_gaugeDirection_stepContourPotential_sub_le`) move linearly with the
background, in place of analyticity in complex `B` and one Cauchy estimate.

* `exists_norm_stepBlockSumAverage_sub_le`: `Q^B` at two backgrounds with small loops, linear in
  the move of the links of the two blocks of `c` (supremum form);
* `exists_norm_stepBlockSumAverage_twistField_sub_le`: (3.79) in the domination form,
  `‖(Q^B(exp (i B) V) - Q^B(V)) B' (c)‖ ≤ C sup_{R(c)} ‖B‖ ∑_{R(c)} ‖B'‖`;
* `exists_noncommuting_stepBlockSumAverage_twistField_sub_le`: a WITNESS of its hypotheses at a
  background whose links do not commute, with `B ≠ 0`, applied.
-/

@[expose] public section

open Finset Complex Matrix
open scoped Real Matrix.Norms.L2Operator

namespace LatticeGauge

section Step

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- Said first: about the carrier's one-step block-sum average (a READING of the print's `Q(V)`
over the block average (0.4) of CMP 109), on Hermitian fields; the constants depend on `d`, `L`
and the colour algebra and are chosen BEFORE the torus, the backgrounds, `c`, `β`, `η` and `Y`;
the hypothesis is on the loops of `c` at both backgrounds; an ingredient of CMP 99b (3.79)
(extract B.md:319–327) in the supremum form, by the ALTERNATIVE PROOF of this file.

In the print's normalisation the constant is `C L^{d-1}` (`∑_{R(c)} = L^d Q''`, the step
unnormalised). The hypothesis on the loops is gauge invariant and follows from a plaquette bound on
the two blocks of `c` (by hand, not compiled): on unitary backgrounds this is the print's domain;
the statement is its Hermitian slice (`B` real, no analyticity in complex `B`; for a complex `B'`
the bound holds with the constant doubled, by hand).

**The one-step block-sum average moves linearly with the background**: there are `r > 0` and
`C ≥ 0` such that on every torus `(ℤ/LM)^ι`, if the loops of the double-contour average of `c` are
within `r` of `1` at `V₀` and at `V₁`, and the links with both ends in the two blocks of `c` move by
at most `β`, then for every `Y` with `‖Y‖ ≤ η`, `‖Q^B(V₁) Y (c) - Q^B(V₀) Y (c)‖ ≤ C β η`. -/
theorem exists_norm_stepBlockSumAverage_sub_le (L : ℕ) [NeZero L] :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M]
      (V₀ V₁ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
      {β η : ℝ} (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A), 0 ≤ β → 0 ≤ η →
      (∀ l, ‖Y l‖ ≤ η) →
      (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ r) →
      (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V₁ (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ r) →
      (∀ l : LatticeLink (ι → ZMod (L * M)) ι,
        torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ‖((V₁ l : unitary A) : A) - V₀ l‖ ≤ β) →
      ‖(stepBlockSumAverage contourFamily V₁ Y c : A) -
          stepBlockSumAverage contourFamily V₀ Y c‖ ≤ C * β * η := by
  obtain ⟨r₁, C₁, hr₁, hC₁, H₁⟩ := exists_norm_stepAverageDeriv_sub_le (ι := ι) (A := A) L
  obtain ⟨r₂, C₂, hr₂, hC₂, H₂⟩ :=
    exists_norm_gaugeDirection_stepContourPotential_sub_le (ι := ι) (A := A) L
  refine ⟨min r₁ r₂, C₁ + C₂, lt_min hr₁ hr₂, add_nonneg hC₁ hC₂,
    fun M _ V₀ V₁ c β η Y hβ hη hY h₀ h₁ hR ↦ ?_⟩
  have e : ∀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A,
      (stepBlockSumAverage contourFamily V Y c : A) = (stepAverageDeriv L M V Y c : A) -
        (gaugeDirection (Pi.single · 1) (torusBlockAverageMap L M V)
          (stepContourPotential contourFamily L M V Y) c : A) := fun V ↦ by
    rw [stepBlockSumAverage_apply]
    rfl
  rw [e V₁, e V₀, sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ?_
  have h1 := H₁ M V₀ V₁ c Y hβ hη hY (fun t ht ↦ (h₀ t ht).trans (min_le_left _ _))
    (fun t ht ↦ (h₁ t ht).trans (min_le_left _ _)) hR
  have h2 := H₂ M V₀ V₁ c Y hβ hη hY (fun t ht ↦ (h₀ t ht).trans (min_le_right _ _))
    (fun t ht ↦ (h₁ t ht).trans (min_le_right _ _)) hR
  calc _ ≤ C₁ * β * η + C₂ * β * η := add_le_add h1 h2
    _ = (C₁ + C₂) * β * η := by ring

/-- Said first: about the carrier's one-step block-sum average (a READING of the print's `Q(V)`
over the block average (0.4) of CMP 109), on HERMITIAN `B`, `B'` (the print's `B` is complex);
the constants depend on `d`, `L` and the colour algebra (a READING of "depends only on `d` and
`L`", CMP 99b extract B.md:329) and are chosen BEFORE the torus, `V`, `c`, `B`, `β` and `B'`; the
support sum runs over `R(c)`, the carrier's reading of `B(c-) ∪ B(c+)` (`∑_{R(c)} = L^d Q''`);
the hypothesis on `V` is that the loops of the double-contour average of `c` are within `r` of `1`
(in the place of the domain (3.37)); `sup |B|` is over `R(c)`. ALTERNATIVE PROOF (not analyticity
in complex `B` and a Cauchy estimate, B.md:317).

In the print's normalisation the constant is `C L^{d-1}` (`∑_{R(c)} = L^d Q''`, the step
unnormalised). The hypothesis on the loops is gauge invariant and follows from a plaquette bound on
the two blocks of `c` (by hand, not compiled): on unitary backgrounds this is the print's domain;
the statement is its Hermitian slice (`B` real, no analyticity in complex `B`; for a complex `B'`
the bound holds with the constant doubled, by hand).

**CMP 99b (3.79): the one-step block-sum average at a twisted background** (extract
B.md:319–327, `Q(exp (i B) V) = Q(V) + F₂(B)`, `|F₂(B) B'| ≤ O(1) sup |B| Q'' |B'|`): there are
`r > 0` and `C ≥ 0` such that on every torus `(ℤ/LM)^ι`, if the loops of the double-contour
average of `c` at `V` are within `r` of `1` and `‖B l‖ ≤ β ≤ r` on the links with both ends in the
two blocks of `c`, then for every `B'`,
`‖Q^B(exp (i B) V) B' (c) - Q^B(V) B' (c)‖ ≤ C β ∑_{l ∈ R(c)} ‖B' l‖`. -/
theorem exists_norm_stepBlockSumAverage_twistField_sub_le (L : ℕ) [NeZero L] :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M]
      (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι)
      (B : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) {β : ℝ}, 0 ≤ β → β ≤ r →
      (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ r) →
      (∀ l : LatticeLink (ι → ZMod (L * M)) ι,
        torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) → ‖B l‖ ≤ β) →
      ∀ B' : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A,
        ‖(stepBlockSumAverage contourFamily (twistField V B) B' c : A) -
            stepBlockSumAverage contourFamily V B' c‖ ≤
          C * β * ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (L * M)) ι ↦
            torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
            torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset _)), ‖B' l‖ := by
  obtain ⟨r₀, C, hr₀, hC, H⟩ := exists_norm_stepBlockSumAverage_sub_le (ι := ι) (A := A) L
  set m : ℝ := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hm1 : 0 < m + 1 := by linarith
  refine ⟨r₀ / (m + 1), C, div_pos hr₀ hm1, hC, fun M _ V c B β hβ hβr h₀ hB B' ↦ ?_⟩
  have hr' : r₀ / (m + 1) ≤ r₀ := div_le_self hr₀.le (by linarith)
  have hmr : (m + 1) * (r₀ / (m + 1)) = r₀ := by field_simp
  -- the links of the two blocks move by at most `β`
  have hR : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      ‖((twistField V B l : unitary A) : A) - V l‖ ≤ β := fun l h1 h2 ↦
    (norm_coe_twistField_sub_le V B l).trans (hB l h1 h2)
  -- the loops of the twisted background
  have h₁ : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (twistField V B)
      (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
        r₀ := fun t ht ↦ by
    have hd := norm_coe_pathHolonomy_sub_le_of_pathLinks (Pi.single · 1) (V₀ := V)
      (V₁ := twistField V B) (β := β) (x := torusBlockCenter L M c.site)
      (w := blockLoopWord L c.dir t.2.1 t.2.2) fun l hl ↦
        hR l (torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl).1
          (torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl).2
    obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    have h₁' := length_le_of_mem_contourFamily hn hΓ
    have h₂' := length_le_of_mem_contourFamily hn hΓ'
    have hlen : ((blockLoopWord L c.dir t.2.1 t.2.2).length : ℝ) ≤ m := by
      rw [length_blockLoopWord, hm]
      exact_mod_cast (by nlinarith :
        t.2.1.length + L + t.2.2.length + L ≤ 2 * (Fintype.card ι + 1) * L)
    calc ‖((pathHolonomy (Pi.single · 1) (twistField V B) (torusBlockCenter L M c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖
        ≤ ‖((pathHolonomy (Pi.single · 1) (twistField V B) (torusBlockCenter L M c.site)
            (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) -
            pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
              (blockLoopWord L c.dir t.2.1 t.2.2)‖ +
          ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M c.site)
            (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (blockLoopWord L c.dir t.2.1 t.2.2).length * β + r₀ / (m + 1) := add_le_add hd (h₀ t ht)
      _ ≤ m * (r₀ / (m + 1)) + r₀ / (m + 1) :=
          add_le_add (mul_le_mul hlen hβr hβ hm0) le_rfl
      _ = (m + 1) * (r₀ / (m + 1)) := by ring
      _ = r₀ := hmr
  -- the domination over `R(c)`
  set R := univ.filter (fun l : LatticeLink (ι → ZMod (L * M)) ι ↦
    torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
    torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset _)) with hRdef
  set Y' : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A :=
    ∑ l ∈ R, Pi.single l (B' l) with hY'
  have hYY : ∀ W : LatticeLink (ι → ZMod (L * M)) ι → unitary A,
      stepBlockSumAverage contourFamily W B' c = stepBlockSumAverage contourFamily W Y' c :=
    fun W ↦ stepBlockSumAverage_congr isContourChoice_contourFamily fun l h1 h2 ↦ by
      rw [hY', Finset.sum_apply, Finset.sum_pi_single,
        ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)]
  set D : (LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) →ₗ[ℝ] selfAdjoint A :=
    LinearMap.proj c ∘ₗ (stepBlockSumAverage contourFamily (twistField V B) -
      stepBlockSumAverage contourFamily V) with hD
  have hDa : ∀ Z, ‖D Z‖ = ‖(stepBlockSumAverage contourFamily (twistField V B) Z c : A) -
      (stepBlockSumAverage contourFamily V Z c : A)‖ := fun Z ↦ rfl
  rw [hYY (twistField V B), hYY V, ← hDa, hY', map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [hDa]
  have hsingle : ∀ l', ‖(Pi.single l (B' l) : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A)
      l'‖ ≤ ‖B' l‖ := fun l' ↦ by
    by_cases h : l' = l
    · subst h
      simp
    · simp [h]
  exact H M V (twistField V B) c (Pi.single l (B' l)) hβ (norm_nonneg _) hsingle
    (fun t ht ↦ (h₀ t ht).trans hr') h₁ hR

end Step

/-- Said first: a WITNESS for the hypotheses of `exists_norm_stepBlockSumAverage_twistField_sub_le`
(CMP 99b (3.79), extract B.md:319–327), applied there at the colour algebra of the complex `2 × 2`
matrices (the `L²` operator norm). It does NOT show that the left side is non-zero (the averages
at these backgrounds are not computed), a depth above one, or a layered background.

**(3.79) at a background whose links do not commute, with a non-zero twist**: on `(ℤ/26)²` with
`L = 2` and the constants `r`, `C` of `exists_norm_stepBlockSumAverage_twistField_sub_le`, there
are `g h ≠ h g` and a Hermitian field `B ≠ 0` (the constant field `diag (r/2, -r/2)`) with
`‖B‖ ≤ r`, such that the field `V(x, μ) = (g, h)_μ` has every plaquette `≠ 1` and, for every coarse
link `c` and every `B'`,
`‖Q^B(exp (i B) V) B' (c) - Q^B(V) B' (c)‖ ≤ C r ∑_{R(c)} ‖B'‖`. -/
theorem exists_noncommuting_stepBlockSumAverage_twistField_sub_le :
    ∃ (r C : ℝ) (g h : unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (B : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      0 < r ∧ 0 ≤ C ∧ g * h ≠ h * g ∧
      (∀ p : LatticePlaquette (Fin 2 → ZMod (2 * 13)) (Fin 2),
        plaquetteHolonomy (Pi.single · 1)
          (fun l : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) ↦ ![g, h] l.dir) p ≠ 1) ∧
      B ≠ 0 ∧ (∀ l, ‖B l‖ ≤ r) ∧
      ∀ (c : LatticeLink (Fin 2 → ZMod 13) (Fin 2))
        (B' : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
        ‖(stepBlockSumAverage contourFamily (twistField
              (fun l : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) ↦ ![g, h] l.dir) B) B' c :
                Matrix (Fin 2) (Fin 2) ℂ) -
            stepBlockSumAverage contourFamily
              (fun l : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) ↦ ![g, h] l.dir) B' c‖ ≤
          C * r * ∑ l ∈ univ.filter (fun l : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) ↦
            torusBlockIndex 2 13 l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
            torusBlockIndex 2 13 (l.site + Pi.single l.dir 1) ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset _)), ‖B' l‖ := by
  obtain ⟨r, C, hr, hC, H⟩ := exists_norm_stepBlockSumAverage_twistField_sub_le
    (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) 2
  -- the links within `r / 13` of `1`
  obtain ⟨g, h, hg, hh, hgh⟩ :=
    exists_unitary_fin_two_mul_ne (show (0 : ℝ) < r / 13 by positivity)
  have hf : ∀ k : Fin 2,
      ‖((![g, h] k : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        r / 13 := by
    intro k
    fin_cases k
    · exact hg
    · exact hh
  -- the twist `diag (r/2, -r/2)`
  set s : ℝ := r / 2 with hs
  have hs0 : 0 < s := by positivity
  set w : Fin 2 → ℝ := ![s, -s] with hw
  set D : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun k ↦ (w k : ℂ) with hD
  have hDsa : D ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [selfAdjoint.mem_iff, star_eq_conjTranspose, hD, diagonal_conjTranspose]
    congr 1
    funext k
    simp
  set X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := ⟨D, hDsa⟩ with hX
  have hXn : ‖X‖ ≤ r := by
    have h1 := sq_l2_opNorm_le_re_trace_star_mul_self D
    rw [re_trace_star_mul_self_eq_sum] at h1
    have h2 : ∑ j, ∑ i, ‖D i j‖ ^ 2 = 2 * s ^ 2 := by
      simp [hD, hw, Fin.sum_univ_two, diagonal_apply]
      ring
    rw [h2] at h1
    have h3 : ‖X‖ = ‖D‖ := rfl
    rw [h3]
    nlinarith [norm_nonneg D, sq_nonneg s]
  have hX0 : X ≠ 0 := fun h0 ↦ by
    have h1 : (X : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
      rw [h0]
      rfl
    have h2 : (X : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (s : ℂ) := by
      simp [hX, hD, hw, diagonal_apply_eq]
    rw [h2] at h1
    exact hs0.ne' (by exact_mod_cast h1)
  refine ⟨r, C, g, h, fun _ ↦ X, hr, hC, hgh, fun p hp ↦ ?_,
    fun h0 ↦ hX0 (congrFun h0 ⟨0, 0⟩), fun _ ↦ hXn, fun c B' ↦ ?_⟩
  · have hc := (plaquetteHolonomy_dir_eq_one_iff _ ![g, h] p).1 hp
    obtain ⟨h1, h2⟩ := LatticePlaquette.dir1_eq_zero_and_dir2_eq_one p
    rw [h1, h2] at hc
    exact hgh hc
  · refine H 13 _ c (fun _ ↦ X) hr.le le_rfl (fun t ht ↦ ?_) (fun _ _ _ ↦ hXn) B'
    have hd := norm_coe_pathHolonomy_sub_le_of_pathLinks (Pi.single · 1)
      (V₀ := (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ)))
      (V₁ := fun l : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) ↦ ![g, h] l.dir) (β := r / 13)
      (x := torusBlockCenter 2 13 c.site) (w := blockLoopWord 2 c.dir t.2.1 t.2.2)
      fun l _ ↦ by simpa using hf l.dir
    rw [pathHolonomy_one] at hd
    obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    have h₁' := length_le_of_mem_contourFamily hn hΓ
    have h₂' := length_le_of_mem_contourFamily hn hΓ'
    simp only [Fintype.card_fin] at h₁' h₂'
    have hlen : ((blockLoopWord 2 c.dir t.2.1 t.2.2).length : ℝ) ≤ 12 := by
      rw [length_blockLoopWord]
      have h12 : t.2.1.length + 2 + t.2.2.length + 2 ≤ 12 := by omega
      exact_mod_cast h12
    calc ‖((pathHolonomy (Pi.single · 1)
          (fun l : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) ↦ ![g, h] l.dir)
          (torusBlockCenter 2 13 c.site) (blockLoopWord 2 c.dir t.2.1 t.2.2) :
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖
        ≤ (blockLoopWord 2 c.dir t.2.1 t.2.2).length * (r / 13) := by simpa using hd
      _ ≤ 12 * (r / 13) := mul_le_mul_of_nonneg_right hlen (by positivity)
      _ ≤ r := by linarith

end LatticeGauge
