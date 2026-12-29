/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AbsoluteContinuityBarycentric

/-!
# The coarse plaquettes of the block averages are small

**Theorem** (a one-step form of T. Bałaban, *Averaging operations for lattice gauge theories*,
CMP 98 (1985), Proposition 1, with the leading constant `4 + 2 π (d + 1)²` in place of `1` and no
smallness; as used in CMP 102 p. 258 and CMP 109 (1.2), (3.3)). On the torus
`(ℤ/LN)^ι`, `d = |ι|`, for a unitary gauge field with every plaquette holonomy within `δ` of `1`,
every coarse plaquette holonomy of the double-contour average (0.4) is within
`(4 + 2 π (d + 1)²) L² δ` of `1` (`norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le`).
For the block average (0.12) with averaged contour variables the same bound holds up to `4 π η`
for all small barycenter radii `r` and contour diameters `ε`, every `η > 0`
(`eventually_norm_plaquetteHolonomy_torusBarycentricBlockAverageMap_sub_one_le`). Iterated, a
leading constant above `1` grows geometrically in the number of steps; Bałaban's sharp
Proposition 1 (`L² δ + C₀ (L² δ)²`) and his Proposition 2 (`|∂U - 1| < α₀ η²` on the lattice of
spacing `η = L⁻ᵏ` gives `|∂Ū^k - 1| < 2 α₀`, uniformly in `k`) are in `AveragePlaquette.lean`.

**Proof.** A coarse link is `exp (i Y) U(c)`, `U(c)` the straight transport along it and `Y` the
weighted average of the arguments of the loops (`blockAverageGenerator_eq_sum`,
`barycentricBlockAverage_eq_expUnitary_sum`). The weights sum to `1` (`sum_loopWeight`), every loop
is within `((d + 1) L)² δ` of `1` (`norm_pathHolonomy_blockLoopWord_sub_one_le`; for (0.12)
within `2 η + ((d + 1) L)² δ`, `norm_baryLoop_sub_one_le`), and `‖arg u‖ ≤ π / 2 ‖u - 1‖`
(`Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one`), so
`‖exp (i Y) - 1‖ ≤ ‖Y‖ ≤ π / 2 ((d + 1) L)² δ` (`Unitary.norm_expUnitary_sub_one_le`,
`norm_blockAverageGenerator_le`). The straight transports
around a coarse plaquette compose to the two orders of `L` steps along each of its directions,
which differ by at most `(2 L)² δ` (discrete Stokes, `norm_pathHolonomy_sub_le_of_perm`); the four
factors `exp (i Y)` add at most `4 · π / 2 ((d + 1) L)² δ`
(`norm_plaquetteHolonomy_sub_one_le_of_norm_mul_inv_sub_one_le`).
-/

@[expose] public section

open Real Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

omit [LinearOrder ι] in
/-- **The weights of the loops of the double-contour average sum to one.** -/
theorem sum_loopWeight [DecidableEq ι] {L : ℕ} (hL : 0 < L) :
    ∑ t ∈ loopIndex (ι := ι) L, loopWeight L t = 1 := by
  rw [loopIndex, Finset.sum_sigma]
  have hG (n : ι → ℤ) : (Finset.card (contourFamily n) : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨_, axialWord_mem_contourFamily n⟩).ne'
  have hLd : ((L : ℝ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hL.ne')
  have hn (n : ι → ℤ) : ∑ x ∈ contourFamily n ×ˢ contourFamily n,
      loopWeight L ⟨n, x⟩ = ((L : ℝ) ^ Fintype.card ι)⁻¹ := by
    simp only [loopWeight, Finset.sum_const, Finset.card_product, nsmul_eq_mul]
    push_cast
    field_simp
    exact div_self (hG n)
  rw [Finset.sum_congr rfl fun n _ ↦ hn n, Finset.sum_const, card_blockOffsets, nsmul_eq_mul]
  push_cast
  field_simp

/-- **The generator of the double-contour average is small on small loops**: at most `π / 2 η` if
every loop of the average is within `η` of `1`. -/
theorem norm_blockAverageGenerator_le_of_loop {X : Type*} [AddCommGroup X] {e : ι → X}
    {U : LatticeLink X ι → unitary A} {L : ℕ} (hL : 0 < L) (y : X) (μ : ι) {η : ℝ}
    (hloop : ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy e U y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ η) :
    ‖blockAverageGenerator e L U y μ‖ ≤ π / 2 * η := by
  rw [blockAverageGenerator_eq_sum]
  calc ‖∑ t ∈ loopIndex L, loopWeight L t •
        (Unitary.argSelfAdjoint (pathHolonomy e U y (blockLoopWord L μ t.2.1 t.2.2)) : A)‖
      ≤ ∑ t ∈ loopIndex L, loopWeight L t * (π / 2 * η) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (loopWeight_pos hL t)]
        refine mul_le_mul_of_nonneg_left ?_ (loopWeight_pos hL t).le
        exact (Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one _).trans
          (mul_le_mul_of_nonneg_left (hloop t ht) (by positivity))
    _ = π / 2 * η := by rw [← Finset.sum_mul, sum_loopWeight hL, one_mul]

/-- **The generator of the double-contour average is small on small plaquettes**: at most
`π / 2 ((d + 1) L)² δ` if every plaquette holonomy is within `δ` of `1`. -/
theorem norm_blockAverageGenerator_le {X : Type*} [AddCommGroup X] {e : ι → X}
    {U : LatticeLink X ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ p : LatticePlaquette X ι, ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ)
    {L : ℕ} (hL : 0 < L) (y : X) (μ : ι) :
    ‖blockAverageGenerator e L U y μ‖ ≤
      π / 2 * ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) := by
  refine norm_blockAverageGenerator_le_of_loop hL y μ fun t ht ↦ ?_
  obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  refine (norm_pathHolonomy_blockLoopWord_sub_one_le hU hδ hΓ hΓ' y).trans ?_
  have hlen : ((t.2.1.length + L : ℕ) : ℝ) ≤ ((Fintype.card ι + 1) * L : ℕ) := by
    have := length_le_of_mem_contourFamily hn hΓ
    exact_mod_cast (by nlinarith : t.2.1.length + L ≤ (Fintype.card ι + 1) * L)
  gcongr
  exact_mod_cast hlen

omit [Fintype ι] in
/-- **Coarse plaquettes of a field close to the straight transports**: if on every coarse link
`c` the coarse field `V` is within `a` of the straight transport `U(c)` along it, in the form
`‖V(c) U(c)⁻¹ - 1‖ ≤ a`, and every plaquette holonomy of `U` is within `δ` of `1`, then every
coarse plaquette holonomy of `V` is within `4 a + (2 L)² δ` of `1`. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_norm_mul_inv_sub_one_le {L N : ℕ} [NeZero L]
    [NeZero N] {U : LatticeLink (ι → ZMod (L * N)) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    {V : LatticeLink (ι → ZMod N) ι → unitary A} {a : ℝ}
    (hV : ∀ c, ‖((V c * (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true)))⁻¹ : unitary A) : A) - 1‖ ≤ a)
    (p' : LatticePlaquette (ι → ZMod N) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) V p' : unitary A) : A) - 1‖ ≤
      4 * a + ((2 * L : ℕ) : ℝ) ^ 2 * δ := by
  set P : LatticeLink (ι → ZMod N) ι → unitary A := fun c ↦
    pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))
    with hP
  have hVP (c : LatticeLink (ι → ZMod N) ι) : ‖(V c : A) - P c‖ ≤ a := by
    rw [CStarRing.norm_coe_unitary_sub]
    exact hV c
  obtain ⟨z, μ, ν, hμν⟩ := p'
  set y := torusBlockCenter L N z
  -- the straight transports compose to the two orders of the sides
  have h₁ : P ⟨z, μ⟩ * P ⟨z + Pi.single μ 1, ν⟩ = pathHolonomy (Pi.single · 1) U y
      (List.replicate L (μ, true) ++ List.replicate L (ν, true)) := by
    rw [pathHolonomy_append, pathEnd_replicate]
    simp only [hP, torusBlockCenter_add_single, y]
  have h₂ : P ⟨z, ν⟩ * P ⟨z + Pi.single ν 1, μ⟩ = pathHolonomy (Pi.single · 1) U y
      (List.replicate L (ν, true) ++ List.replicate L (μ, true)) := by
    rw [pathHolonomy_append, pathEnd_replicate]
    simp only [hP, torusBlockCenter_add_single, y]
  have hPq : ‖((P ⟨z, μ⟩ * P ⟨z + Pi.single μ 1, ν⟩ * (P ⟨z + Pi.single ν 1, μ⟩)⁻¹ *
      (P ⟨z, ν⟩)⁻¹ : unitary A) : A) - 1‖ ≤ ((2 * L : ℕ) : ℝ) ^ 2 * δ := by
    rw [mul_assoc, ← mul_inv_rev, h₁, h₂, ← CStarRing.norm_coe_unitary_sub]
    refine (norm_pathHolonomy_sub_le_of_perm hU hδ List.perm_append_comm y).trans_eq ?_
    simp only [List.length_append, List.length_replicate]
    push_cast
    ring
  -- the four coarse links are close to the straight transports
  have hVq : ‖((plaquetteHolonomy (Pi.single · 1) V ⟨z, μ, ν, hμν⟩ : unitary A) : A) -
      ((P ⟨z, μ⟩ * P ⟨z + Pi.single μ 1, ν⟩ * (P ⟨z + Pi.single ν 1, μ⟩)⁻¹ *
        (P ⟨z, ν⟩)⁻¹ : unitary A) : A)‖ ≤ 4 * a := by
    change ‖((V ⟨z, μ⟩ * V ⟨z + Pi.single μ 1, ν⟩ * (V ⟨z + Pi.single ν 1, μ⟩)⁻¹ *
      (V ⟨z, ν⟩)⁻¹ : unitary A) : A) - _‖ ≤ _
    have h₁ := CStarRing.norm_coe_unitary_mul_sub_mul_le (E := A) (V ⟨z, μ⟩) (P ⟨z, μ⟩)
      (V ⟨z + Pi.single μ 1, ν⟩) (P ⟨z + Pi.single μ 1, ν⟩)
    have h₂ := CStarRing.norm_coe_unitary_mul_sub_mul_le (E := A)
      (V ⟨z, μ⟩ * V ⟨z + Pi.single μ 1, ν⟩) (P ⟨z, μ⟩ * P ⟨z + Pi.single μ 1, ν⟩)
      (V ⟨z + Pi.single ν 1, μ⟩)⁻¹ (P ⟨z + Pi.single ν 1, μ⟩)⁻¹
    have h₃ := CStarRing.norm_coe_unitary_mul_sub_mul_le (E := A)
      (V ⟨z, μ⟩ * V ⟨z + Pi.single μ 1, ν⟩ * (V ⟨z + Pi.single ν 1, μ⟩)⁻¹)
      (P ⟨z, μ⟩ * P ⟨z + Pi.single μ 1, ν⟩ * (P ⟨z + Pi.single ν 1, μ⟩)⁻¹)
      (V ⟨z, ν⟩)⁻¹ (P ⟨z, ν⟩)⁻¹
    rw [CStarRing.norm_coe_unitary_inv_sub_inv] at h₂ h₃
    linarith [hVP ⟨z, μ⟩, hVP ⟨z + Pi.single μ 1, ν⟩, hVP ⟨z + Pi.single ν 1, μ⟩, hVP ⟨z, ν⟩]
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 4 * a + ((2 * L : ℕ) : ℝ) ^ 2 * δ := add_le_add hVq hPq

/-- **The coarse plaquettes of the double-contour average (0.4) are small** (a one-step form of
CMP 98 Proposition 1 with a leading constant above `1`; the sharp form is
`norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_near`): on the torus, if every
plaquette holonomy of the field is within
`δ` of `1`, every coarse plaquette holonomy of the block average is within
`(4 + 2 π (d + 1)²) L² δ` of `1`. -/
theorem norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le {L N : ℕ} [NeZero L] [NeZero N]
    {U : LatticeLink (ι → ZMod (L * N)) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (p' : LatticePlaquette (ι → ZMod N) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap L N U) p' : unitary A) : A) - 1‖ ≤
      (4 + 2 * π * (Fintype.card ι + 1) ^ 2) * L ^ 2 * δ := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  refine (norm_plaquetteHolonomy_sub_one_le_of_norm_mul_inv_sub_one_le hδ hU
    (a := π / 2 * ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ)) (fun c ↦ ?_) p').trans_eq ?_
  · change ‖((blockAverage (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir *
      (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
        (List.replicate L (c.dir, true)))⁻¹ : unitary A) : A) - 1‖ ≤ _
    rw [blockAverage, mul_inv_cancel_right]
    exact (Unitary.norm_expUnitary_sub_one_le _).trans
      (norm_blockAverageGenerator_le hδ hU hL _ _)
  · push_cast
    ring

/-- **The coarse plaquettes of the block average (0.12) are small**: for every `η > 0`, for all
small `r` and `ε`, if `(d L)² δ < ε` and every plaquette holonomy of the field is within `δ` of
`1`, every coarse plaquette holonomy of the block average (0.12) is within
`(4 + 2 π (d + 1)²) L² δ + 4 π η` of `1`. -/
theorem eventually_norm_plaquetteHolonomy_torusBarycentricBlockAverageMap_sub_one_le {L N : ℕ}
    [NeZero L] [NeZero N] {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ →
      ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ < ε →
      ∀ U ∈ smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N))) δ,
        ∀ p' : LatticePlaquette (ι → ZMod N) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) (torusBarycentricBlockAverageMap r ε L N U) p' :
            unitary A) : A) - 1‖ ≤
            (4 + 2 * π * (Fintype.card ι + 1) ^ 2) * L ^ 2 * δ + 4 * π * η := by
  filter_upwards [eventually_norm_pathHolonomy_sub_contourBarycenter_lt (A := A) (ι := ι)
    (Pi.single · (1 : ZMod (L * N)) : ι → ι → ZMod (L * N)) hη (blockOffsets L)] with r hr
  filter_upwards [hr] with ε hbary δ hδ hδε U hU p'
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hw0 : 0 ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ := by positivity
  set C₁ := (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 with hC₁
  refine (norm_plaquetteHolonomy_sub_one_le_of_norm_mul_inv_sub_one_le hδ (fun p ↦ (hU p).le)
    (a := π / 2 * (2 * η + C₁ * δ)) (fun c ↦ ?_) p').trans_eq ?_
  · change ‖((barycentricBlockAverage r ε (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir *
      (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
        (List.replicate L (c.dir, true)))⁻¹ : unitary A) : A) - 1‖ ≤ _
    rw [barycentricBlockAverage, mul_inv_cancel_right]
    refine (Unitary.norm_expUnitary_sub_one_le _).trans ?_
    change ‖barycentricBlockAverageGenerator r ε (Pi.single · 1) L U
      (torusBlockCenter L N c.site) c.dir‖ ≤ _
    rw [barycentricBlockAverageGenerator]
    simp only [neg_I_smul_cfc_log_coe_unitary]
    calc ‖∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          (Unitary.argSelfAdjoint (barycentricBlockLoop r ε (Pi.single · 1) L U
            (torusBlockCenter L N c.site) c.dir n) : A)‖
        ≤ ∑ _n ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ *
            (π / 2 * (2 * η + C₁ * δ)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw0]
          refine mul_le_mul_of_nonneg_left ?_ hw0
          refine (Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one _).trans
            (mul_le_mul_of_nonneg_left ?_ (by positivity))
          exact norm_baryLoop_sub_one_le hδ hU hδε (fun n hn y ↦ hbary n hn U y) c.site c.dir hn
      _ = π / 2 * (2 * η + C₁ * δ) := by
          rw [Finset.sum_const, card_blockOffsets, nsmul_eq_mul]
          have hLd : ((L : ℝ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hL.ne')
          push_cast
          field_simp
  · rw [hC₁]
    push_cast
    ring

end LatticeGauge
