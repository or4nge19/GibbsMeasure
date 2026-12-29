/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleStepMembership

/-!
# Witnesses of the contraction on `K_k` and of the membership of the printed step map

A statement whose hypotheses have no compiled joint instance in its own spelling may be void
(non-vacuity not shown). This file gives the two instances.

* `exists_chamberContraction_extendFamily_fst_mem_chamberSingleActivitySpace_ne_zero`: the
  hypotheses of `chamberContraction_extendFamily_fst_mem_chamberSingleActivitySpace` (the
  contraction on `K_k` as one statement, READING / OPEN: the pair proof of
  prop:rg-activity-contraction, l.10041–10203, read at one connection) hold jointly in its own
  spelling at the cube side `M = 1` and the torus side `N_c = 13 L` (the side `L * (1 * (13 L))`
  of the statement, reached through the equation of sides `1 * (L * (13 L)) = L * (1 * (13 L))`),
  at a NONZERO member of
  `K_k` of every radius and every level; its output lies in `K_{k+1}^ℂ`;
* `exists_chamberSingleStepActivity_frame_ne_zero`: the frame of target (a)
  (`exists_chargeCeiling_restrictFamily_chamberSingleStepActivity_mem_chamberSingleActivitySpace`)
  is inhabited below EVERY charge ceiling, at every rate, cube side and level: an odd torus side
  `K' ≥ 13 L` with the volume condition, a positive bare mass, the antiperiodic character, the box
  radius, the generator weights, a nonzero real mass and a NONZERO `E ∈ K_k` of the ball
  (the pattern of `exists_chamberStep_frame_ne_zero`);
* `exists_chargeCeiling_chamberSingleStepActivity_mem_ne_zero`: target (a) at such an instance:
  below its own ceiling the printed step map sends a nonzero `(m, E)` of `Ball_k(4)` into
  `K_{k+1}^ℂ`, at every level `k ≥ 1`.

The generator orders are quantified over, as in `exists_chamberStep_frame_ne_zero`.

## References

* QED3.tex (31a47c5): §RG prop:rg-activity-contraction; §RGNL thm:rgnl-current-step;
  §RGFL eq:rgfl-activity-recursion.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge.Extraction

open AbelianGauge.Polymer

/-- **A joint instance of the contraction on `K_k` in its own spelling** (witness of
`chamberContraction_extendFamily_fst_mem_chamberSingleActivitySpace`; READING / OPEN as that
statement: the pair proof of prop:rg-activity-contraction, l.10041–10203, read at one connection).
For every `0 < ε ≤ 1/200` and
`1 - ε < α < 1` there are an odd `L` with RN1's large-`L` condition, a rate `κ` with
eq:rg-contraction-polymer-parameters and a charge `e > 0` with the charge conditions, written at the
cube side `M = 1` exactly as the statement spells them (`((1 : ℕ) : ℝ)`), with the side condition
`13 L² · 1 ≤ L (1 · 13 L)`, such that at every level `k` (scale `L^k`, odd), for every order of the
generators of both levels and every radius `B > 0`, a NONZERO `E` of `K_k^ℂ` at the sides
`(L (1 · 13 L), 1, L · 13 L)` — the statement's `(L (M N_c), M, L N_c)` at `M = 1`, `N_c = 13 L` —
with `‖E‖_k ≤ B` exists, and the output of the contraction (at the site measure `ν = 1`) lies in
`K_{k+1}^ℂ`. Suppliers: `exists_chamberContraction_extendFamily_fst_premises` (the numbers) and
`exists_ne_zero_mem_chamberSingleActivitySpace_activityNorm_le` (the member, through the equation
of sides `1 · (L · 13 L) = L (1 · 13 L)`). -/
theorem exists_chamberContraction_extendFamily_fst_mem_chamberSingleActivitySpace_ne_zero
    {ε α : ℝ} (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) (hα : 1 - ε < α) (hα1 : α < 1) :
    ∃ (L : ℕ) (_ : NeZero L), Odd L ∧ 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400) ∧
    ∃ κ : ℝ, 7 * decay₀ + 7 ≤ κ ∧ κ ≤ L * (κ - 6 * decay₀ - 4) - 1 ∧
    ∃ e : ℝ, 0 < e ∧ e ^ ε ≤ 1 / 4 ∧
      160 * (L : ℝ) ^ (1 + 3 * ε / 2) * ((1 : ℕ) : ℝ) * e ^ ε ≤ 1 ∧
      9 * ((1 : ℕ) : ℝ) * (L : ℝ) ^ ε * e ^ (2 * ε) ≤ 1 ∧
      90 * sizeConst * L * ((1 : ℕ) : ℝ) * e ^ ε ≤ 1 ∧ 13 * L ^ 2 * 1 ≤ L * (1 * (13 * L)) ∧
    ∀ (k : ℕ)
      [LinearOrder (ActivityLeg (L ^ k * (L * (1 * (13 * L)))) (L ^ k * 1) (Fin 2 ⊕ Fin 2))]
      [LinearOrder (ActivityLeg (L * L ^ k * (1 * (13 * L))) (L * L ^ k * 1) (Fin 2 ⊕ Fin 2))]
      {B : ℝ}, 0 < B →
    ∃ E ∈ chamberSingleActivitySpace (L ^ k) (L * (1 * (13 * L))) 1 (L * (13 * L)) e ε α κ
        ((L : ℝ) * ((1 : ℕ) : ℝ)), E ≠ 0 ∧
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
        κ (size (L * (13 * L))) Set.univ E ≤ ENNReal.ofReal B ∧
      restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (1 * (13 * L)) 1
          ((L : ℝ) * ((1 : ℕ) : ℝ)) α (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
        (fun Y A ↦ chamberContraction (rfl : 1 * (13 * L) = 1 * (13 * L)) e α 1
          (polymerLiftSign (L ^ k * 1) (L * (13 * L))) (connectedPolymers (L * (13 * L)))
          (fun X ζ ↦ extendFamily _ E X ζ.1) Y (A, 0)) ∈
        chamberSingleActivitySpace (L * L ^ k) (1 * (13 * L)) 1 (13 * L)
          ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε α κ ((L : ℝ) * ((1 : ℕ) : ℝ)) := by
  obtain ⟨L, _, hLo, hL, κ, hκ, hLκ, e, he, he4, h160, h9, h90, -, -, -⟩ :=
    exists_chamberContraction_extendFamily_fst_premises hε hεbar hα
  have hN : 13 * L ^ 2 * 1 ≤ L * (1 * (13 * L)) := le_of_eq (by ring)
  refine ⟨L, inferInstance, hLo, hL, κ, hκ, hLκ, e, he, he4, h160, h9, h90, hN,
    fun k _ _ B hB ↦ ?_⟩
  obtain ⟨E, hE, hE0, hEB, -⟩ := exists_ne_zero_mem_chamberSingleActivitySpace_activityNorm_le
    (n := L ^ k) (N := L * (1 * (13 * L))) (M := 1) (K := L * (13 * L)) (by ring) hLo.pow
    odd_one (ε := ε) (α := α) (κ := κ) (R₀ := (L : ℝ) * ((1 : ℕ) : ℝ)) he hB
  exact ⟨E, hE, hE0, hEB, (chamberContraction_extendFamily_fst_mem_chamberSingleActivitySpace
    (n := L ^ k) (L := L) (M := 1) (Nc := 13 * L) hLo.pow hLo odd_one hε hεbar hα hα1 hL he he4
    h160 h9 h90 hN hκ hLκ one_pos hE).1⟩

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction Polymer OddCover SimpleGraph

/-- **The frame of the membership (a) is inhabited below every ceiling, off the trivial
instance**
(witness of
`exists_chargeCeiling_restrictFamily_chamberSingleStepActivity_mem_chamberSingleActivitySpace`;
the pattern of `exists_chamberStep_frame_ne_zero`): for odd
`L > 1`, every odd cube side `M` (the powers `M = L^j` of the statement are odd), every `ε`, `α`,
every rate `κ_d` and EVERY charge ceiling `ē > 0`, there are a charge `0 < q ≤ ē` and an odd torus
side `K' ≥ 13 L` with the volume condition `M (-log q)² ≤ L M K'` of the determinant term, the
antiperiodic character (`α_χ = π / q`), a positive box radius `p₀ = q^{-ε/4}` and a NONZERO real
mass `m` with `|m| ≤ 4 q^{3/4-8ε}`, such that at every level `k`: a positive bare mass
`m₀ ≤ L^{-k}`, the two generator-weight conditions of the statement, and, for every order of the
generators, a NONZERO `E ∈ K_k^ℂ` with `‖E‖_k ≤ 4 q^{1/4-7ε}`. Suppliers:
`exists_ne_zero_mem_chamberSingleActivitySpace_activityNorm_le` (the member, through the equation
of sides `M (L K') = L (M K')`), `legWeight_pos`, `reconstructionRowConstant_pos`. -/
theorem exists_chamberSingleStepActivity_frame_ne_zero (L : ℕ) [NeZero L] (hL : Odd L)
    (hL1 : 1 < L) (M : ℕ) [NeZero M] (hMo : Odd M) {ε α κd : ℝ} (ē : ℝ) (hē : 0 < ē) :
    ∃ q : ℝ, 0 < q ∧ q ≤ ē ∧ ∃ (K' : ℕ) (_ : NeZero K'), Odd K' ∧ 13 * L ≤ K' ∧
      (M : ℝ) * (-Real.log q) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) ∧
      (∃ αχ : Set.powersetCard (Fin 3) 1 → ℝ, ∀ I, Complex.exp (Complex.I * q * αχ I) = -1) ∧
      0 < q ^ (-ε / 4) ∧ (∃ m : ℝ, m ≠ 0 ∧ |m| ≤ 4 * q ^ (3 / 4 - 8 * ε)) ∧
      ∀ k : ℕ, (∃ m₀ : ℝ, 0 < m₀ ∧ m₀ ≤ 1 / (L ^ k : ℕ)) ∧
      (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
        (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
        (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j) ∧
      (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
        (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
        (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) ∧
      ∀ [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))],
      ∃ E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd ((L : ℝ) * M),
        E ≠ 0 ∧ activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε))
          (ofLex g).1) κd (size (L * K')) Set.univ E ≤
            ENNReal.ofReal (4 * q ^ (1 / 4 - 7 * ε)) := by
  obtain ⟨K', hK'o, hK'L, hK'c⟩ : ∃ K' : ℕ, Odd K' ∧ 13 * L ≤ K' ∧ ⌈(-Real.log ē) ^ 2⌉₊ ≤ K' :=
    ⟨2 * (13 * L + ⌈(-Real.log ē) ^ 2⌉₊) + 1, ⟨_, rfl⟩, by omega, by omega⟩
  have : NeZero K' := ⟨hK'o.pos.ne'⟩
  have hvol : (M : ℝ) * (-Real.log ē) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) := by
    have hc : (-Real.log ē) ^ 2 ≤ (K' : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hK'c)
    have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
    calc (M : ℝ) * (-Real.log ē) ^ 2 ≤ M * K' := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
      _ ≤ L * (M * K') := le_mul_of_one_le_left (by positivity) hL1'
      _ = ((L * (M * K') : ℕ) : ℝ) := by push_cast; ring
  have hχ : ∃ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      ∀ I, Complex.exp (Complex.I * ē * αχ I) = -1 := by
    have he' : (ē : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hē.ne'
    have h2 : (ē : ℂ) * ((Real.pi : ℂ) / ē) = Real.pi := by field_simp
    refine ⟨fun _ ↦ Real.pi / ē, fun I ↦ ?_⟩
    change Complex.exp (Complex.I * (ē : ℂ) * ((Real.pi / ē : ℝ) : ℂ)) = -1
    rw [show Complex.I * (ē : ℂ) * ((Real.pi / ē : ℝ) : ℂ) = Real.pi * Complex.I by
      rw [Complex.ofReal_div, mul_assoc, h2, mul_comm], Complex.exp_pi_mul_I]
  have hm : ∃ m : ℝ, m ≠ 0 ∧ |m| ≤ 4 * ē ^ (3 / 4 - 8 * ε) := by
    have h := Real.rpow_pos_of_pos hē (3 / 4 - 8 * ε)
    exact ⟨ē ^ (3 / 4 - 8 * ε), h.ne', by rw [abs_of_pos h]; linarith⟩
  have hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * ē ^ (-1 / 4 : ℝ) / 4 :=
    div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
      (by exact_mod_cast hL1)))) (Real.rpow_pos_of_pos hē _)) four_pos
  have hw₁ : 0 < ē ^ (-1 / 4 : ℝ) / 4 := div_pos (Real.rpow_pos_of_pos hē _) four_pos
  have hw₂ : 0 < ē ^ (-1 / 4 + ε) / 4 := div_pos (Real.rpow_pos_of_pos hē _) four_pos
  refine ⟨ē, hē, le_rfl, K', inferInstance, hK'o, hK'L, hvol, hχ, Real.rpow_pos_of_pos hē _, hm,
    fun k ↦ ⟨⟨1 / (L ^ k : ℕ), one_div_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) k)), le_rfl⟩,
      fun j ↦ legWeight_pos hw hw₁ hw₂ j, fun g ↦ ?_, ?_⟩⟩
  · rcases ofLex g with _ | b
    · exact one_pos
    · exact legWeight_pos hw hw₁ hw₂ b
  · intro _
    obtain ⟨E, hE, hE0, hEB, -⟩ := exists_ne_zero_mem_chamberSingleActivitySpace_activityNorm_le
      (n := L ^ k) (N := L * (M * K')) (M := M) (K := L * K') (by ring) hL.pow hMo (ε := ε)
      (α := α) (κ := κd) (R₀ := (L : ℝ) * M) hē
      (by positivity : (0 : ℝ) < 4 * ē ^ (1 / 4 - 7 * ε))
    exact ⟨E, hE, hE0, hEB⟩

/-- **The membership (a) at a nonzero instance** (witness of
`exists_chargeCeiling_restrictFamily_chamberSingleStepActivity_mem_chamberSingleActivitySpace`;
WEAKER than the print as (a) is: one decay rate `κ_d`). With the
fixed parameters of (a): its rate `κ_d`, and for every `0 < ε ≤ 1/200` with `1 - ε < α` and every
large power `M = L^j`, a charge `q > 0` (below the ceiling of (a)) and an odd torus side
`K' ≥ 13 L` with the volume condition such that at every level `k ≥ 1` there are a positive bare
mass `m₀ ≤ L^{-k}`, the antiperiodic character and the box radius `p₀ = q^{-ε/4}` with the
generator-weight conditions (all as proved facts), and, for every order of the generators, a
NONZERO real mass `m` and a NONZERO `E ∈ K_k^ℂ` of `Ball_k(4)` whose image under the printed step
map, restricted to `R̃_{k+1}`, lies in `K_{k+1}^ℂ`. Suppliers: (a) and
`exists_chamberSingleStepActivity_frame_ne_zero` at the ceiling of (a). -/
theorem exists_chargeCeiling_chamberSingleStepActivity_mem_ne_zero
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE) :
    ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ (M : ℕ) in Filter.map (L ^ ·) atTop, ∀ [NeZero M], ∃ q : ℝ, 0 < q ∧
      ∃ (K' : ℕ) (_ : NeZero K'), Odd K' ∧ 13 * L ≤ K' ∧
        (M : ℝ) * (-Real.log q) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ (m₀ : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (p₀ : ℝ),
        0 < m₀ ∧ m₀ ≤ 1 / (L ^ k : ℕ) ∧ p₀ ≤ q ^ (-ε / 4) ∧
        (∀ I, Complex.exp (Complex.I * q * αχ I) = -1) ∧
      ∃ (_ : Fact (0 < p₀))
        (_ : Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
          (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
          (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j))
        (_ : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
          (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
          (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
          (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))),
      ∀ [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))))]
        [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        [DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false],
      ∃ m : ℝ, m ≠ 0 ∧ |m| ≤ 4 * q ^ (3 / 4 - 8 * ε) ∧
      ∃ E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd ((L : ℝ) * M),
        E ≠ 0 ∧ activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε))
          (ofLex g).1) κd (size (L * K')) Set.univ E ≤ ENNReal.ofReal (4 * q ^ (1 / 4 - 7 * ε)) ∧
        restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
          (fun Y A ↦ chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ m E Y A) ∈
          chamberSingleActivitySpace (L * L ^ k) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd
            ((L : ℝ) * M) := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  obtain ⟨κd, hκ1, hκ2, H⟩ :=
    exists_chargeCeiling_restrictFamily_chamberSingleStepActivity_mem_chamberSingleActivitySpace
      hρ hρ1 L hL hL8 hL2400 hα0 hα1 hαh0 hαh1 bE hbE
  refine ⟨κd, hκ1, hκ2, fun ε hε hεbar hα ↦ ?_⟩
  have hodd : ∀ᶠ M in Filter.map (L ^ ·) atTop, Odd M :=
    Filter.eventually_map.2 (Filter.Eventually.of_forall fun j ↦ hL.pow)
  filter_upwards [H ε hε hεbar hα, hodd] with M hM hMo
  intro _
  obtain ⟨ē, hē, H'⟩ := hM
  obtain ⟨q, hq, hqē, K', _, hK'o, hK'L, hvol, ⟨αχ, hχ⟩, hp, ⟨m, hm0, hm⟩, hk⟩ :=
    exists_chamberSingleStepActivity_frame_ne_zero L hL hL1 M hMo (ε := ε) (α := α) (κd := κd)
      ē hē
  refine ⟨q, hq, K', inferInstance, hK'o, hK'L, hvol, fun k hk1 ↦ ?_⟩
  obtain ⟨⟨m₀, hm₀, hm₀1⟩, hl, hl', hEk⟩ := hk k
  have i₁ : Fact (0 < q ^ (-ε / 4)) := ⟨hp⟩
  have i₂ := Fact.mk hl
  have i₃ := Fact.mk hl'
  refine ⟨m₀, αχ, q ^ (-ε / 4), hm₀, hm₀1, le_rfl, hχ, i₁, i₂, i₃, ?_⟩
  intro _ _ _ _ _
  obtain ⟨E, hE, hE0, hEB⟩ := hEk
  exact ⟨m, hm0, hm, E, hE, hE0, hEB, H' q hq hqē m₀ αχ (q ^ (-ε / 4)) hk1 hK'o hK'L hvol hm₀.le
    hm₀1 le_rfl hχ m E hE hEB hm⟩

end AbelianGauge
