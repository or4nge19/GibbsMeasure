/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockPenalty
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Extraction
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.MonomialSubstitution
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockIntegration

/-!
# The determinant normalization and the first chamber vertex

Two exact identities of the block-spin step of [NL1, §3].

**The determinant normalization** ([NL1, prop:rg-step-determinant-normalization]): the coarse
quadratic operator `D⁰ = b_L - b_L² 𝒜 Γ 𝒜♯`, `Γ = (𝒟 + b_L 𝒜♯𝒜)⁻¹`, has
`det D⁰ = b_L^{|m|} det 𝒟 / δZ` (Sylvester, `Matrix.det_coarse_eq`), and the scaling
`D⁰ R = L⁻¹ R D'` to the outgoing operator `D'` gives `det D' = (L b_L)^{|m|} det 𝒟 / δZ`
(`Matrix.det_eq_pow_mul_det_coarse_of_mul_eq`); `AffineSignedPerm.det_eq_of_blockPenaltyDirac` is
the chamber instance on C9's `AffineSignedPerm.blockPenaltyDirac`, and
`Matrix.div_det_eq_inv_mul_det` the zero normalization
`c/det D_k(0) = 1/(det D_{k+1}(0) δZ_k(0))`, `c = b^{-|m|}`.

**The first chamber vertex** ([NL1, prop:rg-step-first-vertex]): for a fluctuation `Z` of the
connection with bond phases `e^{iqZ}` (`v`), the vertex of a set `S` of chamber sites (a cube)

  `𝒱₀(Z, S) = (ν/2) ∑_{x ∈ S} [ψ̄(x)ᵀ M₃(x) (e^{iqZ} - 1)(ψ(x) + χ(x, x⁽³⁾))
                + (ψ̄(x) + χ̄(x, x⁽³⁾))ᵀ M₃(x⁽³⁾) (e^{-iqZ} - 1) ψ(x)]`

(`firstVertex`, `M₃` the hopping block of the last bond) has, summed over a partition into cubes
and evaluated at a field `f` with its covariant differences, exactly the value
`-ν ⟨f̄, (D_{T+Z} - D_T) f⟩` (`map_sum_firstVertex`): the two halves agree after reindexing by the
involution of the last bond. Its coefficient norm is at most `|ν| #S K δ w₁ (w₁ + w₂)`
(`weightedCoeffNorm_firstVertex_le`), `K` the entry sum of the last hopping block and `δ` the
size of `e^{iqZ} - 1`; for the cube of side `M` with `ν = 1/48`, `#S = 48 M³` and
`K = 12(1 + ρ)` this is [NL1, eq:rg-step-first-vertex-bound].

The vertex is invariant under real gauges, which act on the generators over a photon site by
opposite phases on the barred and unbarred legs (`map_monomialSubst_firstVertex`).

**The fermionic step of the exact density identity** ([NL1, prop:rg-step-density-identity] at a
fixed photon field, `ExteriorAlgebra.berezinPartial_exp_blockAction_mul_map_exp`): on C9's Gaussian
block integration `ExteriorAlgebra.blockIntegration_eq`, if the interaction translated by the mean
field (`ExteriorAlgebra.meanFieldShift`, `Ψ ↦ K⁻¹ W + Ψ^c`) splits as `c + V`, `c` the interaction
at the mean field (a central coarse element) and `V` the fluctuation exponent, then
`∫ e^{blockAction} e^{𝓡} = det K · e^{-⟨Φ̄, D⁰ Φ⟩} · ∫ e^{-⟨W̄, W⟩} e^{V} · e^{c}`.

Not formalized here: the rest of the exact density identity (the photon box integral, the removal
of the gauge `ω_k`, the scaling `D⁰ ↔ D_{k+1}` of the coarse operator, and the rescaled mass and
vacuum terms), and the lattice, charge-conjugation and reality symmetries of the vertex (they need
the spin intertwiners of the hopping block `M₃`).

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §3: Propositions 3.2
  and 3.4.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The determinant of a scaled matrix**: if `D R = L⁻¹ R D'` with `R` invertible and `L ≠ 0`,
then `det D' = L^{|m|} det D`. -/
theorem det_eq_pow_mul_det_of_mul_eq {D D' R : Matrix m m ℂ} {L : ℂ} (hL : L ≠ 0)
    (hR : IsUnit R.det) (h : D * R = L⁻¹ • (R * D')) :
    D'.det = L ^ Fintype.card m * D.det := by
  have h1 := congrArg det h
  rw [det_mul, det_smul, det_mul, inv_pow] at h1
  have hRne : R.det ≠ 0 := hR.ne_zero
  field_simp at h1
  rw [← h1]
  ring

/-- **The determinant normalization** ([NL1, prop:rg-step-determinant-normalization]): with
`F = 𝒟 + b_L 𝒜♯𝒜` invertible and the scaling `D⁰ R = L⁻¹ R D'` of the coarse operator
`D⁰ = b_L - b_L² 𝒜 F⁻¹ 𝒜♯` to `D'`, `det D' = (L b_L)^{|m|} det 𝒟 / det F`. -/
theorem det_eq_pow_mul_det_coarse_of_mul_eq {G : Matrix n n ℂ} {Q : Matrix m n ℂ}
    {Q' : Matrix n m ℂ} {b L : ℂ} (hL : L ≠ 0) (hF : IsUnit (G + b • (Q' * Q)).det)
    {D' R : Matrix m m ℂ} (hR : IsUnit R.det)
    (h : (b • (1 : Matrix m m ℂ) - b ^ 2 • (Q * (G + b • (Q' * Q))⁻¹ * Q')) * R =
      L⁻¹ • (R * D')) :
    D'.det = (L * b) ^ Fintype.card m * G.det / (G + b • (Q' * Q)).det := by
  rw [det_eq_pow_mul_det_of_mul_eq hL hR h, det_coarse_eq hF, mul_pow]
  ring

/-- **The zero normalization** ([NL1, eq:rg-step-zero-normalization]): if
`det D' = b^{|m|} det D / δZ` with `det D, δZ, b ≠ 0`, then `b^{-|m|} / det D = 1/(det D' δZ)`. -/
theorem div_det_eq_inv_mul_det {d d' δZ b : ℂ} {k : ℕ} (hd : d ≠ 0) (hZ : δZ ≠ 0) (hb : b ≠ 0)
    (h : d' = b ^ k * d / δZ) : (b ^ k)⁻¹ / d = (d' * δZ)⁻¹ := by
  rw [h]
  field_simp

end Matrix

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  {B : Type*} [DecidableEq B] [Fintype B] (β : X × SignedPerm (Fin (n + 1)) → B)
  (φ : X × SignedPerm (Fin (n + 1)) → Circle)

/-- **The determinant normalization on the chamber** ([NL1, prop:rg-step-determinant-normalization]
at level zero, [TP1, eq:term-free-block-determinant]): if the block-penalized coarse operator
scales to `D'`, `D^bl R = L⁻¹ R D'`, then `det D' = (L b)^{|B × s|} det 𝒟 / det (𝒟 + b Π)`. -/
theorem det_eq_of_blockPenaltyDirac {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < M - ρ / 2 * ∑ i, w i) {b : ℝ} (hb : 0 ≤ b)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {L : ℂ} (hL : L ≠ 0)
    {D' R : Matrix (B × s) (B × s) ℂ} (hR : IsUnit R.det)
    (h : blockPenaltyDirac p w ρ M β φ γ u b * R = L⁻¹ • (R * D')) :
    D'.det = (L * b) ^ Fintype.card (B × s) * det (chamberDirac p γ w ρ M u) /
      det (chamberDirac p γ w ρ M u + (b : ℂ) • blockMean β φ) := by
  rw [Matrix.det_eq_pow_mul_det_of_mul_eq hL hR h,
    det_blockPenaltyDirac p w ρ M β φ hγ hρ hw hm hb u, mul_pow]
  ring

end AffineSignedPerm

namespace AffineSignedPerm

open AbelianGauge.Extraction ExteriorAlgebra

section Vertex

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] {s : Type*} [DecidableEq s]
  (p : (Fin (n + 1) → ℤ) →+ X)

variable [Fintype X] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {G : Type*} [LinearOrder G] (ψ ψb χ χb : (X × SignedPerm (Fin (n + 1))) × s → G)

/-- **The first chamber vertex** ([NL1, eq:rg-step-first-vertex]) of a set `S` of chamber sites,
`ν` the site measure, `v` the bond phases `e^{iqZ}` of the fluctuation: the generators `ψ, ψ̄` of
the sites and `χ, χ̄` of the pairs `(x, x^{(l)})` of the last bond. -/
def firstVertex (ν : ℂ) (v : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (S : Finset (X × SignedPerm (Fin (n + 1)))) : ExteriorAlgebra ℂ (G → ℂ) :=
  (ν / 2) • ∑ x ∈ S, ∑ α, ∑ β',
    ((bondHopping γ w ρ x.2 (Fin.last (n + 1)) α β' *
        ((bondPhase p v x (Fin.last (n + 1)) : ℂ) - 1)) •
        (gen (ψb (x, α)) * (gen (ψ (x, β')) + gen (χ (x, β')))) +
      (bondHopping γ w ρ (chamberNeighbor p x (Fin.last (n + 1))).2 (Fin.last (n + 1)) α β' *
        ((bondPhase p v (chamberNeighbor p x (Fin.last (n + 1))) (Fin.last (n + 1)) : ℂ) - 1)) •
        ((gen (ψb (x, α)) + gen (χb (x, α))) * gen (ψ (x, β'))))

omit [Fintype X] [Fintype s] in
/-- **The entries of the change of the chamber Dirac matrix** under a fluctuation: only the last
bond reads the connection, `(D_{uv} - D_u)(a, b) = -[a^{(l)} = b] U_u (V - 1) w(a, a^{(l)})`. -/
theorem chamberDirac_mul_sub_chamberDirac_apply (M : ℝ)
    (u v : CubicalCell X (Fin (n + 1)) 1 → Circle) (a b : (X × SignedPerm (Fin (n + 1))) × s) :
    (chamberDirac p γ w ρ M (u * v) - chamberDirac p γ w ρ M u) a b =
      -(if chamberNeighbor p a.1 (Fin.last (n + 1)) = b.1 then
        (bondPhase p u a.1 (Fin.last (n + 1)) : ℂ) *
          ((bondPhase p v a.1 (Fin.last (n + 1)) : ℂ) - 1) *
            bondHopping γ w ρ a.1.2 (Fin.last (n + 1)) a.2 b.2 else 0) := by
  rw [Matrix.sub_apply, chamberDirac_apply, chamberDirac_apply, sub_sub_sub_cancel_left,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single (Fin.last (n + 1))]
  · rw [bondPhase_mul p u v, Circle.coe_mul]
    split_ifs <;> ring
  · intro i _ hi
    have h : bondPhase p (u * v) a.1 i = bondPhase p u a.1 i := by simp [bondPhase, hi]
    rw [h, sub_self]
  · simp

/-- **The evaluation of the first vertex** ([NL1, eq:rg-step-first-vertex-evaluation]): summed
over the cubes of a partition and evaluated at `ψ = f`, `ψ̄ = f̄` and the covariant differences
`χ = U f(x^{(l)}) - f(x)`, `χ̄ = U⁻¹ f̄(x^{(l)}) - f̄(x)` of the last bond, the vertices give
`-ν ⟨f̄, (D_{uv} - D_u) f⟩`. -/
theorem map_sum_firstVertex {A : Type*} [Ring A] [Algebra ℂ A] (M : ℝ) (ν : ℂ)
    (u v : CubicalCell X (Fin (n + 1)) 1 → Circle) (ev : ExteriorAlgebra ℂ (G → ℂ) →ₐ[ℂ] A)
    (f fb : (X × SignedPerm (Fin (n + 1))) × s → A) (hψ : ∀ a, ev (gen (ψ a)) = f a)
    (hψb : ∀ a, ev (gen (ψb a)) = fb a)
    (hχ : ∀ x β', ev (gen (χ (x, β'))) = (bondPhase p u x (Fin.last (n + 1)) : ℂ) •
      f (chamberNeighbor p x (Fin.last (n + 1)), β') - f (x, β'))
    (hχb : ∀ x α, ev (gen (χb (x, α))) =
      (((bondPhase p u x (Fin.last (n + 1)))⁻¹ : Circle) : ℂ) •
        fb (chamberNeighbor p x (Fin.last (n + 1)), α) - fb (x, α))
    {C : Type*} [Fintype C] [DecidableEq C] (cube : X × SignedPerm (Fin (n + 1)) → C) :
    ∑ q : C, ev (firstVertex p γ w ρ ψ ψb χ χb ν v {x | cube x = q}) =
      -(ν • ∑ a, ∑ b, (chamberDirac p γ w ρ M (u * v) - chamberDirac p γ w ρ M u) a b •
        (fb a * f b)) := by
  set l := Fin.last (n + 1)
  set H : A := ∑ x : X × SignedPerm (Fin (n + 1)), ∑ α, ∑ β',
    ((bondPhase p u x l : ℂ) * ((bondPhase p v x l : ℂ) - 1) * bondHopping γ w ρ x.2 l α β') •
      (fb (x, α) * f (chamberNeighbor p x l, β'))
  -- the left side
  have hL : ∑ q : C, ev (firstVertex p γ w ρ ψ ψb χ χb ν v {x | cube x = q}) =
      (ν / 2) • (H + H) := by
    simp only [firstVertex, map_smul, ← Finset.smul_sum]
    rw [← map_sum, Finset.sum_fiberwise (g := cube)
      (f := fun x ↦ ∑ α, ∑ β', ((bondHopping γ w ρ x.2 l α β' *
        ((bondPhase p v x l : ℂ) - 1)) • (gen (ψb (x, α)) * (gen (ψ (x, β')) + gen (χ (x, β')))) +
        (bondHopping γ w ρ (chamberNeighbor p x l).2 l α β' *
          ((bondPhase p v (chamberNeighbor p x l) l : ℂ) - 1)) •
          ((gen (ψb (x, α)) + gen (χb (x, α))) * gen (ψ (x, β')))))]
    congr 1
    simp only [map_sum, map_add, map_smul, map_mul, hψ, hψb, hχ, hχb, add_sub_cancel,
      Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun α _ ↦
        Finset.sum_congr rfl fun β' _ ↦ ?_
      rw [mul_smul_comm, smul_smul]
      congr 1
      ring
    · rw [← (Equiv.sum_comp ((chamberNeighbor_involutive p l).toPerm _))]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun α _ ↦
        Finset.sum_congr rfl fun β' _ ↦ ?_
      simp only [Involutive.coe_toPerm, chamberNeighbor_chamberNeighbor]
      rw [smul_mul_assoc, smul_smul, bondPhase_chamberNeighbor, inv_inv]
      congr 1
      ring
  -- the right side
  have hR : ∑ a, ∑ b, (chamberDirac p γ w ρ M (u * v) - chamberDirac p γ w ρ M u) a b •
      (fb a * f b) = -H := by
    have hentry (a b : (X × SignedPerm (Fin (n + 1))) × s) :
        (chamberDirac p γ w ρ M (u * v) - chamberDirac p γ w ρ M u) a b • (fb a * f b) =
          -(if chamberNeighbor p a.1 l = b.1 then
            ((bondPhase p u a.1 l : ℂ) * ((bondPhase p v a.1 l : ℂ) - 1) *
              bondHopping γ w ρ a.1.2 l a.2 b.2) • (fb a * f b) else 0) := by
      rw [chamberDirac_mul_sub_chamberDirac_apply p γ w ρ M u v, neg_smul, ite_smul, zero_smul]
    simp only [hentry, Finset.sum_neg_distrib]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (chamberNeighbor p x l)]
    · simp
    · intro y _ hy
      exact Finset.sum_eq_zero fun β' _ ↦ ite_eq_right (Ne.symm hy)
    · simp
  rw [hL, hR, smul_neg, neg_neg, ← two_smul ℂ H, smul_smul, div_mul_cancel₀ _ two_ne_zero]

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s] in
theorem weightedCoeffNorm_gen [Fintype G] (wt : G → ℝ) (g : G) :
    weightedCoeffNorm (Pi.basisFun ℂ G) wt (gen g) = wt g := by
  rw [gen, ← Pi.basisFun_apply, weightedCoeffNorm_ι_basis]

omit [DecidableEq X] [Fintype X] in
/-- **The coefficient bound of the first vertex** ([NL1, eq:rg-step-first-vertex-bound]): with
ordinary weight `w₁`, pair weight `w₂`, `|e^{iqZ} - 1| ≤ δ` on the last bonds of `S` and
`∑_{α β} |w(x, x^{(l)})_{α β}| ≤ K`, `‖𝒱₀(Z, S)‖ ≤ |ν| #S K δ w₁ (w₁ + w₂)`. -/
theorem weightedCoeffNorm_firstVertex_le [Fintype G] {wt : G → ℝ} (hwt : 0 ≤ wt) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hψ : ∀ a, wt (ψ a) = w₁) (hψb : ∀ a, wt (ψb a) = w₁)
    (hχ : ∀ a, wt (χ a) = w₂) (hχb : ∀ a, wt (χb a) = w₂) {K δ : ℝ}
    (hK : ∀ r, ∑ α, ∑ β', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α β'‖ ≤ K) (ν : ℂ)
    (v : CubicalCell X (Fin (n + 1)) 1 → Circle) (S : Finset (X × SignedPerm (Fin (n + 1))))
    (hδ : ∀ x ∈ S, ‖(bondPhase p v x (Fin.last (n + 1)) : ℂ) - 1‖ ≤ δ) :
    weightedCoeffNorm (Pi.basisFun ℂ G) wt (firstVertex p γ w ρ ψ ψb χ χb ν v S) ≤
      ‖ν‖ * #S * K * δ * (w₁ * (w₁ + w₂)) := by
  set l := Fin.last (n + 1)
  have hK0 : 0 ≤ K := (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans
    (hK 1)
  have hgen := weightedCoeffNorm_gen (G := G) wt
  have hprod (g₁ g₂ g₃ : G) : weightedCoeffNorm (Pi.basisFun ℂ G) wt (gen g₁ * (gen g₂ + gen g₃)) ≤
      wt g₁ * (wt g₂ + wt g₃) := by
    refine (weightedCoeffNorm_mul_le hwt _ _).trans ?_
    rw [hgen]
    exact mul_le_mul_of_nonneg_left ((weightedCoeffNorm_add_le hwt _ _).trans (by rw [hgen, hgen]))
      (hwt _)
  have hprod' (g₁ g₂ g₃ : G) :
      weightedCoeffNorm (Pi.basisFun ℂ G) wt ((gen g₁ + gen g₂) * gen g₃) ≤
        (wt g₁ + wt g₂) * wt g₃ := by
    refine (weightedCoeffNorm_mul_le hwt _ _).trans ?_
    rw [hgen]
    exact mul_le_mul_of_nonneg_right ((weightedCoeffNorm_add_le hwt _ _).trans (by rw [hgen, hgen]))
      (hwt _)
  have hδ' (x : X × SignedPerm (Fin (n + 1))) (hx : x ∈ S) :
      ‖(bondPhase p v (chamberNeighbor p x l) l : ℂ) - 1‖ ≤ δ := by
    rw [bondPhase_chamberNeighbor, Circle.coe_inv_eq_conj, ← map_one (starRingEnd ℂ), ← map_sub,
      Complex.norm_conj]
    exact hδ x hx
  have hsite (x : X × SignedPerm (Fin (n + 1))) (hx : x ∈ S) :
      weightedCoeffNorm (Pi.basisFun ℂ G) wt (∑ α, ∑ β',
        ((bondHopping γ w ρ x.2 l α β' * ((bondPhase p v x l : ℂ) - 1)) •
          (gen (ψb (x, α)) * (gen (ψ (x, β')) + gen (χ (x, β')))) +
        (bondHopping γ w ρ (chamberNeighbor p x l).2 l α β' *
          ((bondPhase p v (chamberNeighbor p x l) l : ℂ) - 1)) •
          ((gen (ψb (x, α)) + gen (χb (x, α))) * gen (ψ (x, β'))))) ≤
        2 * K * δ * (w₁ * (w₁ + w₂)) := by
    have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ x hx)
    calc _ ≤ ∑ α, ∑ β', (‖bondHopping γ w ρ x.2 l α β'‖ * δ * (w₁ * (w₁ + w₂)) +
          ‖bondHopping γ w ρ (chamberNeighbor p x l).2 l α β'‖ * δ * (w₁ * (w₁ + w₂))) := by
          refine (weightedCoeffNorm_sum_le hwt _ _).trans (Finset.sum_le_sum fun α _ ↦
            (weightedCoeffNorm_sum_le hwt _ _).trans (Finset.sum_le_sum fun β' _ ↦ ?_))
          refine (weightedCoeffNorm_add_le hwt _ _).trans (add_le_add ?_ ?_)
          · refine (weightedCoeffNorm_smul_le hwt _ _).trans ?_
            rw [norm_mul]
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hδ x hx) (norm_nonneg _))
              ((hprod _ _ _).trans_eq (by rw [hψb, hψ, hχ])) (weightedCoeffNorm_nonneg hwt _)
              (mul_nonneg (norm_nonneg _) hδ0)
          · refine (weightedCoeffNorm_smul_le hwt _ _).trans ?_
            rw [norm_mul]
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hδ' x hx) (norm_nonneg _))
              ((hprod' _ _ _).trans_eq (by rw [hψb, hχb, hψ]; ring))
              (weightedCoeffNorm_nonneg hwt _) (mul_nonneg (norm_nonneg _) hδ0)
      _ = (∑ α, ∑ β', ‖bondHopping γ w ρ x.2 l α β'‖ +
            ∑ α, ∑ β', ‖bondHopping γ w ρ (chamberNeighbor p x l).2 l α β'‖) *
              δ * (w₁ * (w₁ + w₂)) := by
          simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ (K + K) * δ * (w₁ * (w₁ + w₂)) := by
          gcongr
          · exact hK _
          · exact hK _
      _ = 2 * K * δ * (w₁ * (w₁ + w₂)) := by ring
  calc weightedCoeffNorm (Pi.basisFun ℂ G) wt (firstVertex p γ w ρ ψ ψb χ χb ν v S)
      ≤ ‖ν / 2‖ * ∑ x ∈ S, 2 * K * δ * (w₁ * (w₁ + w₂)) := by
        refine (weightedCoeffNorm_smul_le hwt _ _).trans (mul_le_mul_of_nonneg_left ?_
          (norm_nonneg _))
        exact (weightedCoeffNorm_sum_le hwt _ _).trans (Finset.sum_le_sum hsite)
    _ = ‖ν‖ * #S * K * δ * (w₁ * (w₁ + w₂)) := by
        rw [Finset.sum_const, nsmul_eq_mul, norm_div, Complex.norm_ofNat]
        ring

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s] in
/-- A monomial substitution with the identity permutation multiplies each generator by its
phase. -/
theorem map_monomialSubst_refl_gen [Finite G] (lam : G → ℂ) (g : G) :
    map (monomialSubst (Equiv.refl G) lam) (gen g) = lam g • gen g := by
  rw [gen, map_apply_ι, ← Pi.basisFun_apply, monomialSubst_basisFun, map_smul]
  rfl

omit [DecidableEq X] [Fintype X] in
/-- **The real-gauge invariance of the first vertex** ([NL1, eq:rg-step-first-vertex-symmetries],
second line): a gauge acting on the generators by the phase `θ(c)` of the first photon site on
`ψ` and `χ` and by `θ'(c) = θ(c)⁻¹` on `ψ̄` and `χ̄` fixes the vertex, every term pairing a barred
and an unbarred generator over the same first site. -/
theorem map_monomialSubst_firstVertex [Finite G] {θ θ' : X → ℂ} (hθ : ∀ c, θ' c * θ c = 1)
    (lam : G → ℂ) (hψ : ∀ x β, lam (ψ (x, β)) = θ x.1) (hχ : ∀ x β, lam (χ (x, β)) = θ x.1)
    (hψb : ∀ x α, lam (ψb (x, α)) = θ' x.1) (hχb : ∀ x α, lam (χb (x, α)) = θ' x.1) (ν : ℂ)
    (v : CubicalCell X (Fin (n + 1)) 1 → Circle) (S : Finset (X × SignedPerm (Fin (n + 1)))) :
    map (monomialSubst (Equiv.refl G) lam) (firstVertex p γ w ρ ψ ψb χ χb ν v S) =
      firstVertex p γ w ρ ψ ψb χ χb ν v S := by
  have hθ' (c : X) : θ c * θ' c = 1 := by rw [mul_comm]; exact hθ c
  simp only [firstVertex, map_smul, map_sum, map_add, map_mul, map_monomialSubst_refl_gen, hψ,
    hχ, hψb, hχb, ← smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, hθ', mul_one]

end Vertex

end AffineSignedPerm

namespace ExteriorAlgebra

section FermionStep

variable {R κ μ N : Type*} [CommRing R] [Fintype κ] [LinearOrder κ] [Fintype μ]
  [AddCommGroup N] [Module R N] [DecidableEq μ] [Algebra ℚ R] [Module ℚ (ExteriorAlgebra R N)]
  [Module ℚ (ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N))]

/-- **The mean-field translation** of the block integration ([NL1, eq:rg-step-mean-fields]):
the substitution `Ψ ↦ Ψ^f = K⁻¹ W + Ψ^c`, `Ψ^c = K⁻¹ s = b K⁻¹ 𝒜♯ Φ` (and the barred one) of
`ExteriorAlgebra.blockIntegration_eq`, `K = 𝒟 + b 𝒜'ᵀ 𝒜`. -/
noncomputable def meanFieldShift (𝒟 : Matrix κ κ R) (𝒜 𝒜' : Matrix μ κ R) (b : R) (φ φ' : μ → N) :
    ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N) →ₐ[R] ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N) :=
  map (((pairMap (𝒟 + b • (𝒜'ᵀ * 𝒜))⁻¹ᵀ 1).prodMap LinearMap.id) ∘ₗ
    (LinearMap.id + LinearMap.inr R _ N ∘ₗ
      pairShift (fun t ↦ ∑ u, (𝒟 + b • (𝒜'ᵀ * 𝒜))⁻¹ t u • ∑ z, (b * 𝒜' z u) • φ z)
        (fun t ↦ ∑ u, (𝒟 + b • (𝒜'ᵀ * 𝒜))⁻¹ u t • ∑ z, (b * 𝒜 z u) • φ' z) ∘ₗ
      LinearMap.fst R _ N))

/-- **The fermionic step of the exact density identity** ([NL1, prop:rg-step-density-identity],
at a fixed photon field): integrating the fine fields of `exp (blockAction) · e^{𝓡(Ψ)}` gives
`det K · e^{-⟨Φ̄, D⁰ Φ⟩} · ∫ e^{-⟨W̄, W⟩} e^{V} · e^{c}` whenever the translated interaction splits
as `𝓡(Ψ^f) = c + V`, `c` (the interaction at the mean field, `I(A, C; Ψ^c)`) depending only on the
coarse fields and central, and `V` the fluctuation exponent. -/
theorem berezinPartial_exp_blockAction_mul_map_exp (𝒟 : Matrix κ κ R) (𝒜 𝒜' : Matrix μ κ R)
    (b : R) (φ φ' : μ → N) (hK : IsUnit (𝒟 + b • (𝒜'ᵀ * 𝒜)).det)
    {𝓡 : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)} (h𝓡 : IsNilpotent 𝓡) {c : ExteriorAlgebra R N}
    (hc : IsNilpotent c) {V : ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N)} (hV : IsNilpotent V)
    (hsplit : meanFieldShift 𝒟 𝒜 𝒜' b φ φ' (map (LinearMap.inl R _ N) 𝓡) =
      map (LinearMap.inr R _ N) c + V)
    (hcV : Commute (map (LinearMap.inr R (κ ×ₗ Fin 2 → R) N) c) V)
    (hcen : ∀ y, Commute (map (LinearMap.inr R (κ ×ₗ Fin 2 → R) N) (IsNilpotent.exp c)) y) :
    berezinPartial (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (blockAction 𝒟 𝒜 𝒜' b φ φ') *
          map (LinearMap.inl R _ N) (IsNilpotent.exp 𝓡)) =
      (𝒟 + b • (𝒜'ᵀ * 𝒜)).det •
        (IsNilpotent.exp (-∑ z, ∑ z', (b • (1 : Matrix μ μ R) -
            b ^ 2 • (𝒜 * (𝒟 + b • (𝒜'ᵀ * 𝒜))⁻¹ * 𝒜'ᵀ)) z z' • (ι R (φ' z) * ι R (φ z'))) *
          (berezinPartial (Pi.basisFun R (κ ×ₗ Fin 2))
            (map (LinearMap.inl R _ N) (IsNilpotent.exp (gaussianForm 1)) * IsNilpotent.exp V) *
            IsNilpotent.exp c)) := by
  rw [blockIntegration_eq 𝒟 𝒜 𝒜' b φ φ' hK]
  have hshift : map (((pairMap (𝒟 + b • (𝒜'ᵀ * 𝒜))⁻¹ᵀ 1).prodMap LinearMap.id) ∘ₗ
      (LinearMap.id + LinearMap.inr R _ N ∘ₗ
        pairShift (fun t ↦ ∑ u, (𝒟 + b • (𝒜'ᵀ * 𝒜))⁻¹ t u • ∑ z, (b * 𝒜' z u) • φ z)
          (fun t ↦ ∑ u, (𝒟 + b • (𝒜'ᵀ * 𝒜))⁻¹ u t • ∑ z, (b * 𝒜 z u) • φ' z) ∘ₗ
        LinearMap.fst R _ N)) (map (LinearMap.inl R _ N) (IsNilpotent.exp 𝓡)) =
      map (LinearMap.inr R _ N) (IsNilpotent.exp c) * IsNilpotent.exp V := by
    have h1 := IsNilpotent.map_exp h𝓡 (map (LinearMap.inl R (κ ×ₗ Fin 2 → R) N))
    have h2 := IsNilpotent.map_exp (h𝓡.map (map (LinearMap.inl R (κ ×ₗ Fin 2 → R) N)))
      (meanFieldShift 𝒟 𝒜 𝒜' b φ φ')
    have h3 := IsNilpotent.map_exp hc (map (LinearMap.inr R (κ ×ₗ Fin 2 → R) N))
    change meanFieldShift 𝒟 𝒜 𝒜' b φ φ' _ = _
    rw [h1, h2, hsplit, IsNilpotent.exp_add_of_commute hcV (hc.map _) hV, h3]
  rw [hshift, ← mul_assoc, mul_assoc _ (map _ (IsNilpotent.exp c)), (hcen _).eq, ← mul_assoc,
    berezinPartial_mul_map_inr]

end FermionStep

end ExteriorAlgebra
