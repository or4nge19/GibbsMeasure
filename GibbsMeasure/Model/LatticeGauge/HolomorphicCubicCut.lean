/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.HolomorphicCubicWord
public import GibbsMeasure.Model.LatticeGauge.BackgroundExpansion
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exponential.ListProdTaylorAppend

/-!
# The cubic part of the plaquette action at the opposite corner

T. Bałaban, CMP 102 (1985), 277, (24)–(25), (34), (39), pp. 282–284: the print reads the boundary
of `p = ⟨x, y, z, w⟩` from the corner `z` opposite to the base site, `z → w → x → y → z`, with the
generators transported to `x` along the sides of `p`. Up to one conjugation, which leaves every
trace unchanged (`map_unitaryConj_covPathGens_oppositeSquareWord`), these are the covariant
generators of the word
`oppositeSquareWord p = (squareWord p).rotate 2` from `z = x + e μ + e ν`. The cubic part of the
plaquette term does not depend on the corner: with the background holonomies `W_p` from `x` and
`W_p^z` from `z`, `τ ((T₄ - T₃)(i g) W_p) = τ ((T₄ - T₃)(i g^z) W_p^z)` and likewise for the
reversed half. Hence the flat-form cubic and the cubic part carrying `W_p - 1` at the two
corners have the same sum.

* `covPathGens_append`: the covariant generators of a concatenated word;
* `map_unitaryConj_covPathGens_oppositeSquareWord`: the print's generators (25);
* `trace_expProdTaylor_succ_sub_covPathGens_mul_eq_opposite`,
  `trace_mul_expProdTaylor_succ_sub_covPathGens_eq_opposite`: the two halves at one plaquette;
* `sum_halfSum_flatCubic_add_cubicTerm_mul_sub_one_eq_opposite`: `F₃ + C₃` at the two corners;
* `norm_fderiv_weightedWilsonActionC_sub_add_oppositeFlatCubic_single_le_of_stencil`: the
  derivative of the remainder `V₀′` of (39) at the print's cut, of order `(δ + a) a²` per link.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-- The Taylor polynomials of a product of exponentials commute with unitary conjugation. -/
theorem expProdTaylor_map_unitaryConj (u : unitary A) (n : ℕ) (L : List A) :
    List.expProdTaylor n (L.map (unitaryConj u)) = unitaryConj u (List.expProdTaylor n L) := by
  have hf : ∀ a, ((Unitary.conjStarAlgAut ℂ A u).toAlgEquiv.toAlgHom.restrictScalars ℝ) a =
      unitaryConj u a := fun _ ↦ rfl
  have h := List.expProdTaylor_map_algHom
    ((Unitary.conjStarAlgAut ℂ A u).toAlgEquiv.toAlgHom.restrictScalars ℝ) n L
  rw [hf] at h
  rw [← h]
  exact congrArg _ (List.map_congr_left fun a _ ↦ (hf a).symm)

/-- **The trace of a homogeneous part of a two-block product under exchange of the blocks**: for a
cyclic `τ` and unitaries `u, v`,
`τ ((T_{k+1} - T_k)(P ++ u Q u⋆) (u v)) = τ ((T_{k+1} - T_k)(Q ++ v P v⋆) (v u))`. -/
theorem trace_expProdTaylor_succ_sub_append_map_mul_eq (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (u v : unitary A) (P Q : List A) (k : ℕ) :
    τ ((List.expProdTaylor (k + 1) (P ++ Q.map (unitaryConj u)) -
        List.expProdTaylor k (P ++ Q.map (unitaryConj u))) * ((u * v : unitary A) : A)) =
      τ ((List.expProdTaylor (k + 1) (Q ++ P.map (unitaryConj v)) -
        List.expProdTaylor k (Q ++ P.map (unitaryConj v))) * ((v * u : unitary A) : A)) := by
  have hu : ∀ y : A, star (u : A) * ((u : A) * y) = y := fun y ↦ by
    rw [← mul_assoc, Unitary.star_mul_self_of_mem u.2, one_mul]
  have hv : ∀ y : A, star (v : A) * ((v : A) * y) = y := fun y ↦ by
    rw [← mul_assoc, Unitary.star_mul_self_of_mem v.2, one_mul]
  rw [List.expProdTaylor_succ_sub_append, List.expProdTaylor_succ_sub_append, Finset.sum_mul,
    Finset.sum_mul, map_sum, map_sum]
  conv_rhs => rw [← Finset.sum_range_reflect _ (k + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega,
    expProdTaylor_map_unitaryConj, expProdTaylor_map_unitaryConj, ← map_sub,
    expProdTaylor_map_unitaryConj, expProdTaylor_map_unitaryConj, ← map_sub]
  generalize List.expProdTaylor (j + 1) P - List.expProdTaylor j P = a
  generalize List.expProdTaylor (k - j + 1) Q - List.expProdTaylor (k - j) Q = b
  rw [unitaryConj_apply, unitaryConj_apply, Submonoid.coe_mul, Submonoid.coe_mul]
  calc τ (a * ((u : A) * b * star (u : A)) * ((u : A) * v)) = τ ((a * u) * (b * v)) := by
        congr 1
        simp only [mul_assoc, hu]
    _ = τ ((b * v) * (a * u)) := hτ _ _
    _ = τ (b * ((v : A) * a * star (v : A)) * ((v : A) * u)) := by
        congr 1
        simp only [mul_assoc, hv]

/-- **The reversed half of the exchange of blocks**: for a cyclic `τ` and unitaries `u, v`,
`τ ((u v)⁻¹ (T_{k+1} - T_k)(u Q u⋆ ++ P)) = τ ((v u)⁻¹ (T_{k+1} - T_k)(v P v⋆ ++ Q))`. -/
theorem trace_mul_expProdTaylor_succ_sub_map_append_eq (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (u v : unitary A) (P Q : List A) (k : ℕ) :
    τ ((((u * v)⁻¹ : unitary A) : A) *
        (List.expProdTaylor (k + 1) (Q.map (unitaryConj u) ++ P) -
          List.expProdTaylor k (Q.map (unitaryConj u) ++ P))) =
      τ ((((v * u)⁻¹ : unitary A) : A) *
        (List.expProdTaylor (k + 1) (P.map (unitaryConj v) ++ Q) -
          List.expProdTaylor k (P.map (unitaryConj v) ++ Q))) := by
  have hu : ∀ y : A, star (u : A) * ((u : A) * y) = y := fun y ↦ by
    rw [← mul_assoc, Unitary.star_mul_self_of_mem u.2, one_mul]
  have hv : ∀ y : A, star (v : A) * ((v : A) * y) = y := fun y ↦ by
    rw [← mul_assoc, Unitary.star_mul_self_of_mem v.2, one_mul]
  rw [List.expProdTaylor_succ_sub_append, List.expProdTaylor_succ_sub_append, Finset.mul_sum,
    Finset.mul_sum, map_sum, map_sum]
  conv_rhs => rw [← Finset.sum_range_reflect _ (k + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega,
    expProdTaylor_map_unitaryConj, expProdTaylor_map_unitaryConj, ← map_sub,
    expProdTaylor_map_unitaryConj, expProdTaylor_map_unitaryConj, ← map_sub]
  generalize List.expProdTaylor (j + 1) Q - List.expProdTaylor j Q = a
  generalize List.expProdTaylor (k - j + 1) P - List.expProdTaylor (k - j) P = b
  rw [unitaryConj_apply, unitaryConj_apply, ← Unitary.star_eq_inv, ← Unitary.star_eq_inv,
    Unitary.coe_star, Unitary.coe_star, Submonoid.coe_mul, Submonoid.coe_mul, star_mul, star_mul]
  calc τ (star (v : A) * star (u : A) * ((u : A) * a * star (u : A) * b)) =
        τ ((star (v : A) * a) * (star (u : A) * b)) := by
        congr 1
        simp only [mul_assoc, hu]
    _ = τ ((star (u : A) * b) * (star (v : A) * a)) := hτ _ _
    _ = τ (star (u : A) * star (v : A) * ((v : A) * b * star (v : A) * a)) := by
        congr 1
        simp only [mul_assoc, hv]

/-- Unitary conjugation commutes with complex multiples, along a list. -/
theorem map_smul_map_unitaryConj (u : unitary A) (c : ℂ) (L : List A) :
    (L.map (unitaryConj u)).map (c • ·) = (L.map (c • ·)).map (unitaryConj u) := by
  simp only [List.map_map]
  exact List.map_congr_left fun z _ ↦ (unitaryConj_smul_complex u c z).symm

section Word

variable [LinearOrder ι]

/-- The boundary word of a plaquette read from the corner `x + e μ + e ν` opposite to its base
site `x`: `z → w → x → y → z` for `p = ⟨x, y, z, w⟩`. -/
def oppositeSquareWord (p : LatticePlaquette X ι) : List (ι × Bool) :=
  [(p.dir1, false), (p.dir2, false), (p.dir1, true), (p.dir2, true)]

theorem oppositeSquareWord_eq_rotate (p : LatticePlaquette X ι) :
    oppositeSquareWord p = (squareWord p).rotate 2 :=
  rfl

end Word

section Cut

variable [AddCommGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)

/-- **The covariant generators of a concatenated word**: those of the first word, then those of
the second word from its end point, transported by the holonomy of the first. -/
theorem covPathGens_append (h : LatticeLink X ι → A) (x : X) (w₁ w₂ : List (ι × Bool)) :
    covPathGens e W h x (w₁ ++ w₂) = covPathGens e W h x w₁ ++
      (covPathGens e W h (pathEnd e x w₁) w₂).map (unitaryConj (pathHolonomy e W x w₁)) := by
  induction w₁ generalizing x with
  | nil =>
    have h1 : ⇑(unitaryConj (1 : unitary A)) = id := funext (unitaryConj_one_apply (A := A))
    rw [List.nil_append, covPathGens_nil, List.nil_append, pathEnd_nil, pathHolonomy_nil, h1,
      List.map_id]
  | cons s w ih =>
    rw [List.cons_append, covPathGens_cons, covPathGens_cons, ih, List.map_append, List.map_map,
      List.cons_append, pathEnd_cons, pathHolonomy_cons]
    congr 2
    exact List.map_congr_left fun z _ ↦ (unitaryConj_mul_apply _ _ z).symm

variable [LinearOrder ι]

/-- The opposite corner is the end of the first half of the boundary. -/
theorem pathEnd_squareWord_take_two (p : LatticePlaquette X ι) :
    pathEnd e p.site [(p.dir1, true), (p.dir2, true)] = p.site + e p.dir1 + e p.dir2 :=
  rfl

/-- The base site is the end of the second half of the boundary, read from the opposite corner. -/
theorem pathEnd_oppositeSquareWord_take_two (p : LatticePlaquette X ι) :
    pathEnd e (p.site + e p.dir1 + e p.dir2) [(p.dir1, false), (p.dir2, false)] = p.site := by
  change p.site + e p.dir1 + e p.dir2 - e p.dir1 - e p.dir2 = p.site
  abel

/-- The background holonomy of a plaquette is the product `V V′` of the transports along the two
halves of its boundary. -/
theorem plaquetteHolonomy_eq_pathHolonomy_mul (p : LatticePlaquette X ι) :
    plaquetteHolonomy e W p = pathHolonomy e W p.site [(p.dir1, true), (p.dir2, true)] *
      pathHolonomy e W (p.site + e p.dir1 + e p.dir2) [(p.dir1, false), (p.dir2, false)] := by
  rw [plaquetteHolonomy_eq_pathHolonomy,
    show plaquetteWord p = [(p.dir1, true), (p.dir2, true)] ++
      [(p.dir1, false), (p.dir2, false)] from rfl, pathHolonomy_append,
    pathEnd_squareWord_take_two]

/-- The background holonomy from the opposite corner is `V′ V`. -/
theorem pathHolonomy_oppositeSquareWord (p : LatticePlaquette X ι) :
    pathHolonomy e W (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p) =
      pathHolonomy e W (p.site + e p.dir1 + e p.dir2) [(p.dir1, false), (p.dir2, false)] *
        pathHolonomy e W p.site [(p.dir1, true), (p.dir2, true)] := by
  rw [show oppositeSquareWord p = [(p.dir1, false), (p.dir2, false)] ++
      [(p.dir1, true), (p.dir2, true)] from rfl, pathHolonomy_append,
    pathEnd_oppositeSquareWord_take_two]

/-- The holonomy defect does not depend on the corner. -/
theorem norm_pathHolonomy_oppositeSquareWord_sub_one (p : LatticePlaquette X ι) :
    ‖((pathHolonomy e W (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p) : unitary A) : A) -
      1‖ = ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ := by
  rw [pathHolonomy_oppositeSquareWord, plaquetteHolonomy_eq_pathHolonomy_mul]
  have h := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one
    (pathHolonomy e W p.site [(p.dir1, true), (p.dir2, true)])
    (pathHolonomy e W p.site [(p.dir1, true), (p.dir2, true)] *
      pathHolonomy e W (p.site + e p.dir1 + e p.dir2) [(p.dir1, false), (p.dir2, false)])
  rwa [inv_mul_cancel_left] at h

/-- The links of the boundary read from the opposite corner are those from the base site, in
rotated order. -/
theorem pathLinks_oppositeSquareWord_perm (p : LatticePlaquette X ι) :
    (pathLinks e (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p)).Perm
      (pathLinks e p.site (squareWord p)) := by
  rw [show oppositeSquareWord p = [(p.dir1, false), (p.dir2, false)] ++
      [(p.dir1, true), (p.dir2, true)] from rfl,
    show squareWord p = [(p.dir1, true), (p.dir2, true)] ++
      [(p.dir1, false), (p.dir2, false)] from rfl, pathLinks_append, pathLinks_append,
    pathEnd_oppositeSquareWord_take_two, pathEnd_squareWord_take_two]
  exact List.perm_append_comm

/-- The covariant generators of the boundary from the base site: those of the first half, then
those of the second half transported by `V`. -/
theorem covPathGens_squareWord_eq_append (Z : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    covPathGens e W Z p.site (squareWord p) =
      covPathGens e W Z p.site [(p.dir1, true), (p.dir2, true)] ++
        (covPathGens e W Z (p.site + e p.dir1 + e p.dir2)
          [(p.dir1, false), (p.dir2, false)]).map
          (unitaryConj (pathHolonomy e W p.site [(p.dir1, true), (p.dir2, true)])) := by
  rw [show squareWord p = [(p.dir1, true), (p.dir2, true)] ++
      [(p.dir1, false), (p.dir2, false)] from rfl, covPathGens_append,
    pathEnd_squareWord_take_two]

/-- The covariant generators of the boundary from the opposite corner: those of the second half,
then those of the first half transported by `V′`. -/
theorem covPathGens_oppositeSquareWord_eq_append (Z : LatticeLink X ι → A)
    (p : LatticePlaquette X ι) :
    covPathGens e W Z (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p) =
      covPathGens e W Z (p.site + e p.dir1 + e p.dir2) [(p.dir1, false), (p.dir2, false)] ++
        (covPathGens e W Z p.site [(p.dir1, true), (p.dir2, true)]).map
          (unitaryConj
            (pathHolonomy e W (p.site + e p.dir1 + e p.dir2)
              [(p.dir1, false), (p.dir2, false)])) := by
  rw [show oppositeSquareWord p = [(p.dir1, false), (p.dir2, false)] ++
      [(p.dir1, true), (p.dir2, true)] from rfl, covPathGens_append,
    pathEnd_oppositeSquareWord_take_two]

/-- **The print's generators** (T. Bałaban, CMP 102 (1985), 277, (24)–(25), p. 282, with
`p = ⟨x, y, z, w⟩` and `U = exp (i A) U₀`): conjugated by the transport `T = W(x, ν) W(w, μ)`
from `x` to `z` through `w`, the covariant generators of `oppositeSquareWord p` from `z` are
`R(U₀(x, w)) A(z, w), A(w, x), A(x, y), R(U₀(x, y)) A(y, z)`, `A(z, w) = -A(w, z)`,
`A(w, x) = -A(x, w)`. -/
theorem map_unitaryConj_covPathGens_oppositeSquareWord (Z : LatticeLink X ι → A)
    (p : LatticePlaquette X ι) :
    (covPathGens e W Z (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p)).map
        (unitaryConj (W ⟨p.site, p.dir2⟩ * W ⟨p.site + e p.dir2, p.dir1⟩)) =
      [-unitaryConj (W ⟨p.site, p.dir2⟩) (Z ⟨p.site + e p.dir2, p.dir1⟩), -Z ⟨p.site, p.dir2⟩,
        Z ⟨p.site, p.dir1⟩, unitaryConj (W ⟨p.site, p.dir1⟩) (Z ⟨p.site + e p.dir1, p.dir2⟩)] := by
  have h1 : p.site + e p.dir1 + e p.dir2 - e p.dir1 = p.site + e p.dir2 := by abel
  have h2 : p.site + e p.dir2 - e p.dir2 = p.site := by abel
  simp only [oppositeSquareWord, covPathGens_cons, covPathGens_nil, covStepGen_unitary,
    stepTarget, stepTransport, List.map_cons, List.map_nil, Bool.false_eq_true,
    ↓reduceIte, h1, h2, map_neg, ← unitaryConj_mul_apply, mul_assoc,
    mul_inv_cancel_left, mul_inv_cancel, mul_one, unitaryConj_one_apply]

/-- **One half of the cubic part at the two corners**: for a cyclic `τ` and every `k`,
`τ ((T_{k+1} - T_k)(i g) W_p) = τ ((T_{k+1} - T_k)(i g^z) W_p^z)`, `g` the covariant generators of
`∂p` from the base site and `W_p` its background holonomy, `g^z`, `W_p^z` the same from the
opposite corner `z = x + e μ + e ν` along `oppositeSquareWord p`. -/
theorem trace_expProdTaylor_succ_sub_covPathGens_mul_eq_opposite (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (Z : LatticeLink X ι → A) (p : LatticePlaquette X ι)
    (k : ℕ) :
    τ ((List.expProdTaylor (k + 1) ((covPathGens e W Z p.site (squareWord p)).map
        (Complex.I • ·)) - List.expProdTaylor k ((covPathGens e W Z p.site (squareWord p)).map
          (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary A) : A)) =
      τ ((List.expProdTaylor (k + 1) ((covPathGens e W Z (p.site + e p.dir1 + e p.dir2)
          (oppositeSquareWord p)).map (Complex.I • ·)) - List.expProdTaylor k
            ((covPathGens e W Z (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p)).map
              (Complex.I • ·))) *
        ((pathHolonomy e W (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p) : unitary A) :
          A)) := by
  rw [covPathGens_squareWord_eq_append, covPathGens_oppositeSquareWord_eq_append,
    plaquetteHolonomy_eq_pathHolonomy_mul, pathHolonomy_oppositeSquareWord, List.map_append,
    List.map_append, map_smul_map_unitaryConj, map_smul_map_unitaryConj]
  exact trace_expProdTaylor_succ_sub_append_map_mul_eq τ hτ _ _ _ _ k

/-- **The reversed half of the cubic part at the two corners**: for a cyclic `τ` and every `k`,
`τ (W_p⁻¹ (T_{k+1} - T_k)(-i g^{rev})) = τ ((W_p^z)⁻¹ (T_{k+1} - T_k)(-i (g^z)^{rev}))`. -/
theorem trace_mul_expProdTaylor_succ_sub_covPathGens_eq_opposite (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (Z : LatticeLink X ι → A) (p : LatticePlaquette X ι)
    (k : ℕ) :
    τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
        (List.expProdTaylor (k + 1) ((covPathGens e W Z p.site (squareWord p)).reverse.map
          ((-Complex.I) • ·)) - List.expProdTaylor k ((covPathGens e W Z p.site
            (squareWord p)).reverse.map ((-Complex.I) • ·)))) =
      τ ((((pathHolonomy e W (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p))⁻¹ :
          unitary A) : A) *
        (List.expProdTaylor (k + 1) ((covPathGens e W Z (p.site + e p.dir1 + e p.dir2)
          (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor k
            ((covPathGens e W Z (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p)).reverse.map
              ((-Complex.I) • ·)))) := by
  rw [covPathGens_squareWord_eq_append, covPathGens_oppositeSquareWord_eq_append,
    plaquetteHolonomy_eq_pathHolonomy_mul, pathHolonomy_oppositeSquareWord, List.reverse_append,
    List.reverse_append, List.map_append, List.map_append, ← List.map_reverse,
    ← List.map_reverse, map_smul_map_unitaryConj, map_smul_map_unitaryConj]
  exact trace_mul_expProdTaylor_succ_sub_map_append_eq τ hτ _ _ _ _ k

omit [AddCommGroup X] [LinearOrder ι] in
/-- The half-sums of a part `a, a′` and of the same part times the defects `U - 1`, `U′ - 1` add to
the half-sum of `a U` and `U′ a′`. -/
theorem halfSum_add_halfSum_mul_sub_one (τ : A →L[ℂ] ℂ) (a a' U U' : A) :
    (2 : ℂ)⁻¹ * (τ a + τ a') + (2 : ℂ)⁻¹ * (τ (a * (U - 1)) + τ ((U' - 1) * a')) =
      (2 : ℂ)⁻¹ * (τ (a * U) + τ (U' * a')) := by
  rw [mul_sub, mul_one, sub_mul, one_mul, map_sub, map_sub]
  ring

/-- **The flat-form cubic and the cubic part carrying the defect, at the two corners**: for a
cyclic `τ`, the sum over `P` of the flat-form cubics `F₃` and of the cubic parts `C₃` carrying
`W_p - 1` read from the base sites equals the same sum read from the opposite corners. -/
theorem sum_halfSum_flatCubic_add_cubicTerm_mul_sub_one_eq_opposite (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (P : Finset (LatticePlaquette X ι))
    (Z : LatticeLink X ι → A) :
    (∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
          (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
            (squareWord p)).map (Complex.I • ·))) +
        τ (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
          ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
            (squareWord p)).reverse.map ((-Complex.I) • ·))))) +
    (∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ ((List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).map
          (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
            (squareWord p)).map (Complex.I • ·))) *
              (((plaquetteHolonomy e W p : unitary A) : A) - 1)) +
        τ (((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) *
          (List.expProdTaylor 4 ((covPathGens e W Z p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W Z p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·)))))) =
    (∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ (List.expProdTaylor 4 ((covPathGens e W Z (p.site + e p.dir1 + e p.dir2)
          (oppositeSquareWord p)).map (Complex.I • ·)) - List.expProdTaylor 3
            ((covPathGens e W Z (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p)).map
              (Complex.I • ·))) +
        τ (List.expProdTaylor 4 ((covPathGens e W Z (p.site + e p.dir1 + e p.dir2)
          (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
            ((covPathGens e W Z (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p)).reverse.map
              ((-Complex.I) • ·))))) +
    (∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ ((List.expProdTaylor 4 ((covPathGens e W Z (p.site + e p.dir1 + e p.dir2)
          (oppositeSquareWord p)).map (Complex.I • ·)) - List.expProdTaylor 3
            ((covPathGens e W Z (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p)).map
              (Complex.I • ·))) *
          (((pathHolonomy e W (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p) :
            unitary A) : A) - 1)) +
        τ (((((pathHolonomy e W (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p))⁻¹ :
            unitary A) : A) - 1) *
          (List.expProdTaylor 4 ((covPathGens e W Z (p.site + e p.dir1 + e p.dir2)
            (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
              ((covPathGens e W Z (p.site + e p.dir1 + e p.dir2)
                (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·)))))) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [halfSum_add_halfSum_mul_sub_one, halfSum_add_halfSum_mul_sub_one]
  have h1 := trace_expProdTaylor_succ_sub_covPathGens_mul_eq_opposite e W τ hτ Z p 3
  have h2 := trace_mul_expProdTaylor_succ_sub_covPathGens_eq_opposite e W τ hτ Z p 3
  rw [h1, h2]

/-- **The derivative of the remainder `V₀′` of the split (39) at the print's cut, at one link, on a
local stencil** (T. Bałaban, CMP 102 (1985), 277, (24)–(25), (39)–(40), (90), pp. 282–284, 291):
for a cyclic `τ`, the action `𝒜` of the plaquettes of `P`, the flat-form cubic `F₃ᶻ` of the
covariant generators read from the corners opposite to the base sites (the commutator term of
(39)) and a field at most `a` on the links of the plaquettes of `P` through `b` with
`‖W_p - 1‖ ≤ δ` there, in the direction `w = z δ_b`,
`‖𝒜′(Z) w - 𝒜′(0) w - 𝒜″(0) Z w + F₃ᶻ′(Z) w‖ ≤ ‖τ‖ ‖z‖ (16 (d - 1) δ a² + (64/3)(d - 1) a³ e^{4a})`.
Proof: the left side is minus the derivative of the cubic part carrying the defect at the opposite
corners plus the quartic remainder (`sum_halfSum_flatCubic_add_cubicTerm_mul_sub_one_eq_opposite`).
-/
theorem norm_fderiv_weightedWilsonActionC_sub_add_oppositeFlatCubic_single_le_of_stencil
    [Fintype X] [DecidableEq X] [Fintype ι] (τ : A →L[ℂ] ℂ) (hτ : ∀ u v, τ (u * v) = τ (v * u))
    (P : Finset (LatticePlaquette X ι))
    (Z : LatticeLink X ι → A) (b : LatticeLink X ι) {a δ : ℝ} (ha0 : 0 ≤ a) (hδ0 : 0 ≤ δ)
    (ha : ∀ p ∈ P, b ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), ‖Z l‖ ≤ a)
    (hδ : ∀ p ∈ P, b ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ) (z : A) :
    ‖fderiv ℂ (weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W) Z (Pi.single b z) -
        fderiv ℂ (weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W) 0
          (Pi.single b z) -
        fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ (fun p ↦ if p ∈ P then 1 else 0) W)) 0 Z
          (Pi.single b z) +
        fderiv ℂ (fun V : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
          (τ (List.expProdTaylor 4 ((covPathGens e W V (p.site + e p.dir1 + e p.dir2)
              (oppositeSquareWord p)).map (Complex.I • ·)) - List.expProdTaylor 3
                ((covPathGens e W V (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p)).map
                  (Complex.I • ·))) +
            τ (List.expProdTaylor 4 ((covPathGens e W V (p.site + e p.dir1 + e p.dir2)
              (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
                ((covPathGens e W V (p.site + e p.dir1 + e p.dir2)
                  (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·))))) Z (Pi.single b z)‖ ≤
      ‖τ‖ * ‖z‖ * (16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ * a ^ 2 +
        64 / 3 * ((Fintype.card ι - 1 : ℕ) : ℝ) * a ^ 3 * Real.exp (4 * a)) := by
  obtain ⟨F₃, hF₃⟩ : ∃ F₃ : (LatticeLink X ι → A) → ℂ, F₃ = fun V : LatticeLink X ι → A ↦
      ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).map
            (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
              (squareWord p)).map (Complex.I • ·))) +
          τ (List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).reverse.map
            ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·)))) := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : (LatticeLink X ι → A) → ℂ, C₃ = fun V : LatticeLink X ι → A ↦
      ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).map
            (Complex.I • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
              (squareWord p)).map (Complex.I • ·))) *
                (((plaquetteHolonomy e W p : unitary A) : A) - 1)) +
          τ (((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) *
            (List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)) - List.expProdTaylor 3 ((covPathGens e W V p.site
                (squareWord p)).reverse.map ((-Complex.I) • ·))))) := ⟨_, rfl⟩
  obtain ⟨R₄, hR₄⟩ : ∃ R₄ : (LatticeLink X ι → A) → ℂ, R₄ = fun V : LatticeLink X ι → A ↦
      ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (((((covPathGens e W V p.site (squareWord p)).map (Complex.I • ·)).map exp).prod -
            List.expProdTaylor 4 ((covPathGens e W V p.site (squareWord p)).map
              (Complex.I • ·))) * ((plaquetteHolonomy e W p : unitary A) : A)) +
          τ ((((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) *
            ((((covPathGens e W V p.site (squareWord p)).reverse.map
              ((-Complex.I) • ·)).map exp).prod - List.expProdTaylor 4
                ((covPathGens e W V p.site (squareWord p)).reverse.map
                  ((-Complex.I) • ·))))) := ⟨_, rfl⟩
  have hid := congrArg (fun T : (LatticeLink X ι → A) →L[ℂ] ℂ ↦ T (Pi.single b z))
    (fderiv_weightedWilsonActionC_sub_fderiv_zero_sub_fderiv_fderiv_zero_apply_eq e W τ P
      (F₃ := F₃) (C₃ := C₃) (R₄ := R₄) (fun V ↦ by rw [hF₃]) (fun V ↦ by rw [hC₃])
      (fun V ↦ by rw [hR₄]) Z)
  simp only [_root_.sub_apply, _root_.neg_apply, _root_.add_apply] at hid
  obtain ⟨F₃z, hF₃z⟩ : ∃ F₃z : (LatticeLink X ι → A) → ℂ, F₃z =
      fun V : LatticeLink X ι → A ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
          (τ (List.expProdTaylor 4 ((covPathGens e W V (p.site + e p.dir1 + e p.dir2)
              (oppositeSquareWord p)).map (Complex.I • ·)) - List.expProdTaylor 3
                ((covPathGens e W V (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p)).map
                  (Complex.I • ·))) +
            τ (List.expProdTaylor 4 ((covPathGens e W V (p.site + e p.dir1 + e p.dir2)
              (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
                ((covPathGens e W V (p.site + e p.dir1 + e p.dir2)
                  (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·)))) := ⟨_, rfl⟩
  obtain ⟨C₃z, hC₃z⟩ : ∃ C₃z : (LatticeLink X ι → A) → ℂ, C₃z =
    fun V : LatticeLink X ι → A ↦
      ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ ((List.expProdTaylor 4 ((covPathGens e W V (p.site + e p.dir1 + e p.dir2)
            (oppositeSquareWord p)).map (Complex.I • ·)) - List.expProdTaylor 3
              ((covPathGens e W V (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p)).map
                (Complex.I • ·))) *
            (((pathHolonomy e W (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p) :
              unitary A) : A) - 1)) +
          τ (((((pathHolonomy e W (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p))⁻¹ :
              unitary A) : A) - 1) *
            (List.expProdTaylor 4 ((covPathGens e W V (p.site + e p.dir1 + e p.dir2)
              (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
                ((covPathGens e W V (p.site + e p.dir1 + e p.dir2)
                  (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·))))) := ⟨_, rfl⟩
  have hcut (V : LatticeLink X ι → A) : F₃ V + C₃ V = F₃z V + C₃z V := by
    rw [hF₃, hC₃, hF₃z, hC₃z]
    exact sum_halfSum_flatCubic_add_cubicTerm_mul_sub_one_eq_opposite e W τ hτ P V
  have hF₃c : ContDiff ℂ 1 F₃ := by
    rw [hF₃]
    exact contDiff_sum_halfSum_flatCubicTerm e W τ P
  have hC₃c : ContDiff ℂ 1 C₃ := by
    rw [hC₃]
    exact contDiff_sum_halfSum_expProdTaylor_sub_mul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A) - 1)
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A) - 1) 4 3
  have hC₃zc : ContDiff ℂ 1 C₃z := by
    rw [hC₃z]
    exact contDiff_sum_halfSum_expProdTaylor_sub_mul_of_word e W τ P
      (fun p ↦ p.site + e p.dir1 + e p.dir2) oppositeSquareWord
      (fun p ↦ ((pathHolonomy e W (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p) :
        unitary A) : A) - 1)
      (fun p ↦ (((pathHolonomy e W (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p))⁻¹ :
        unitary A) : A) - 1) 4 3
  have hFz : F₃z = F₃ + C₃ - C₃z :=
    funext fun V ↦ eq_sub_of_add_eq (hcut V).symm
  have hFz' : fderiv ℂ F₃z Z (Pi.single b z) = fderiv ℂ F₃ Z (Pi.single b z) +
      fderiv ℂ C₃ Z (Pi.single b z) - fderiv ℂ C₃z Z (Pi.single b z) := by
    have hd1 : DifferentiableAt ℂ F₃ Z := hF₃c.differentiable one_ne_zero Z
    have hd2 : DifferentiableAt ℂ C₃ Z := hC₃c.differentiable one_ne_zero Z
    have hd3 : DifferentiableAt ℂ C₃z Z := hC₃zc.differentiable one_ne_zero Z
    rw [hFz, ((hd1.hasFDerivAt.add hd2.hasFDerivAt).sub hd3.hasFDerivAt).fderiv,
      _root_.sub_apply, _root_.add_apply]
  rw [hid, ← hF₃z, hFz']
  have hcancel : -(fderiv ℂ F₃ Z (Pi.single b z) + fderiv ℂ C₃ Z (Pi.single b z) +
      (fderiv ℂ R₄ Z (Pi.single b z) - fderiv ℂ R₄ 0 (Pi.single b z) -
        fderiv ℂ (fderiv ℂ R₄) 0 Z (Pi.single b z))) + (fderiv ℂ F₃ Z (Pi.single b z) +
      fderiv ℂ C₃ Z (Pi.single b z) - fderiv ℂ C₃z Z (Pi.single b z)) =
      -(fderiv ℂ C₃z Z (Pi.single b z) + (fderiv ℂ R₄ Z (Pi.single b z) -
        fderiv ℂ R₄ 0 (Pi.single b z) - fderiv ℂ (fderiv ℂ R₄) 0 Z (Pi.single b z))) := by
    abel
  rw [hcancel, norm_neg]
  obtain ⟨ν, hν⟩ : ∃ ν : Seminorm ℂ A, ∀ u, ν u = ‖τ‖ * ‖u‖ :=
    ⟨‖τ‖₊ • normSeminorm ℂ A, fun u ↦ by
      rw [_root_.smul_apply, coe_normSeminorm, NNReal.smul_def, smul_eq_mul, coe_nnnorm]⟩
  have hνc : Continuous ν := by
    have h : (ν : A → ℝ) = fun u ↦ ‖τ‖ * ‖u‖ := funext hν
    rw [h]
    exact continuous_const.mul continuous_norm
  have hνl : ∀ u v : A, ν (u * v) ≤ ‖u‖ * ν v := fun u v ↦ by
    rw [hν, hν]
    calc ‖τ‖ * ‖u * v‖ ≤ ‖τ‖ * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖u‖ * (‖τ‖ * ‖v‖) := by ring
  have hνr : ∀ u v : A, ν (u * v) ≤ ν u * ‖v‖ := fun u v ↦ by
    rw [hν, hν]
    calc ‖τ‖ * ‖u * v‖ ≤ ‖τ‖ * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖τ‖ * ‖u‖ * ‖v‖ := by ring
  have hτν : ∀ u, ‖τ u‖ ≤ ν u := fun u ↦ by
    rw [hν]
    exact τ.le_opNorm u
  have hR₄c : ContDiff ℂ 1 R₄ := by
    rw [hR₄]
    exact contDiff_sum_halfSum_prod_exp_sub_expProdTaylor_mul e W τ P
      (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A))
      (fun p ↦ (((plaquetteHolonomy e W p)⁻¹ : unitary A) : A)) 4
  have hline (V : LatticeLink X ι → A) : deriv (fun t : ℝ ↦ R₄ (V + t •
      (Pi.single b z : LatticeLink X ι → A))) 0 = fderiv ℂ R₄ V (Pi.single b z) :=
    (hasDerivAt_add_real_smul_of_differentiableAt (hR₄c.differentiable one_ne_zero V) _).deriv
  have hC := norm_fderiv_sum_halfSum_cubicTerm_mul_sub_one_single_le_of_stencil_of_word e W hνl
    hνr τ hτν P (fun p ↦ p.site + e p.dir1 + e p.dir2) oppositeSquareWord
    (fun p ↦ pathHolonomy e W (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p))
    (fun p _ ↦ pathLinks_oppositeSquareWord_perm e p) Z b ha0 hδ0 ha
    (fun p hp hb ↦ (norm_pathHolonomy_oppositeSquareWord_sub_one e W p).trans_le (hδ p hp hb)) z
  rw [← hC₃z, hν] at hC
  have hR : ‖fderiv ℂ R₄ Z (Pi.single b z)‖ ≤
      ‖τ‖ * (64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * a ^ 3 * Real.exp (4 * a) * ‖z‖ := by
    rw [← hline, hR₄]
    exact norm_deriv_quarticRemainder_halfSum_single_le_of_stencil e W τ P Z b ha0 ha z
  have hR0 : ‖fderiv ℂ R₄ 0 (Pi.single b z)‖ ≤ 0 := by
    rw [← hline, hR₄]
    refine (norm_deriv_quarticRemainder_halfSum_single_le_of_stencil e W τ P 0 b le_rfl
      (fun _ _ _ _ _ ↦ by simp) z).trans_eq ?_
    simp
  have hR00 : ‖fderiv ℂ (fderiv ℂ R₄) 0 Z (Pi.single b z)‖ ≤ 0 := by
    rw [hR₄]
    refine (norm_fderiv_fderiv_quarticRemainder_halfSum_single_le_seminorm e W hνc hνl hνr τ hτν
      P (Y := 0) (k := Z) (u := 0) (v := ‖Z‖) (fun _ ↦ by simp) (fun l ↦ norm_le_pi_norm Z l)
      b z).trans_eq ?_
    simp
  have htri : ‖fderiv ℂ C₃z Z (Pi.single b z) +
      (fderiv ℂ R₄ Z (Pi.single b z) - fderiv ℂ R₄ 0 (Pi.single b z) -
        fderiv ℂ (fderiv ℂ R₄) 0 Z (Pi.single b z))‖ ≤
      ‖fderiv ℂ C₃z Z (Pi.single b z)‖ +
        (‖fderiv ℂ R₄ Z (Pi.single b z)‖ + ‖fderiv ℂ R₄ 0 (Pi.single b z)‖ +
          ‖fderiv ℂ (fderiv ℂ R₄) 0 Z (Pi.single b z)‖) :=
    (norm_add_le _ _).trans (add_le_add le_rfl
      ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)))
  refine (htri.trans (add_le_add hC (add_le_add (add_le_add hR hR0) hR00))).trans_eq ?_
  ring

/-- **The remainder of (39) at the print's cut for the action of all plaquettes**: the case
`P = univ` (unit weights) of
`norm_fderiv_weightedWilsonActionC_sub_add_oppositeFlatCubic_single_le_of_stencil`. -/
theorem norm_fderiv_weightedWilsonActionC_sub_add_oppositeFlatCubic_single_le_of_stencil_univ
    [Fintype X] [DecidableEq X] [Fintype ι] (τ : A →L[ℂ] ℂ) (hτ : ∀ u v, τ (u * v) = τ (v * u))
    (Z : LatticeLink X ι → A) (b : LatticeLink X ι) {a δ : ℝ} (ha0 : 0 ≤ a) (hδ0 : 0 ≤ δ)
    (ha : ∀ p : LatticePlaquette X ι, b ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), ‖Z l‖ ≤ a)
    (hδ : ∀ p : LatticePlaquette X ι, b ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ) (z : A) :
    ‖fderiv ℂ (weightedWilsonActionC e τ (fun _ ↦ 1) W) Z (Pi.single b z) -
        fderiv ℂ (weightedWilsonActionC e τ (fun _ ↦ 1) W) 0 (Pi.single b z) -
        fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ (fun _ ↦ 1) W)) 0 Z (Pi.single b z) +
        fderiv ℂ (fun V : LatticeLink X ι → A ↦ ∑ p, (2 : ℂ)⁻¹ *
          (τ (List.expProdTaylor 4 ((covPathGens e W V (p.site + e p.dir1 + e p.dir2)
              (oppositeSquareWord p)).map (Complex.I • ·)) - List.expProdTaylor 3
                ((covPathGens e W V (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p)).map
                  (Complex.I • ·))) +
            τ (List.expProdTaylor 4 ((covPathGens e W V (p.site + e p.dir1 + e p.dir2)
              (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·)) - List.expProdTaylor 3
                ((covPathGens e W V (p.site + e p.dir1 + e p.dir2)
                  (oppositeSquareWord p)).reverse.map ((-Complex.I) • ·))))) Z (Pi.single b z)‖ ≤
      ‖τ‖ * ‖z‖ * (16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ * a ^ 2 +
        64 / 3 * ((Fintype.card ι - 1 : ℕ) : ℝ) * a ^ 3 * Real.exp (4 * a)) := by
  have h := norm_fderiv_weightedWilsonActionC_sub_add_oppositeFlatCubic_single_le_of_stencil e W
    τ hτ Finset.univ Z b ha0 hδ0 (fun p _ ↦ ha p) (fun p _ ↦ hδ p) z
  have hc : (fun p : LatticePlaquette X ι ↦ if p ∈ Finset.univ then (1 : ℂ) else 0) =
      fun _ ↦ 1 :=
    funext fun p ↦ ite_eq_left (Finset.mem_univ p)
  rw [hc] at h
  exact h

end Cut

/-- info: 'LatticeGauge.expProdTaylor_map_unitaryConj'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.expProdTaylor_map_unitaryConj

/-- info: 'LatticeGauge.trace_expProdTaylor_succ_sub_append_map_mul_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.trace_expProdTaylor_succ_sub_append_map_mul_eq

/-- info: 'LatticeGauge.trace_mul_expProdTaylor_succ_sub_map_append_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.trace_mul_expProdTaylor_succ_sub_map_append_eq

/-- info: 'LatticeGauge.map_smul_map_unitaryConj'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.map_smul_map_unitaryConj

/-- info: 'LatticeGauge.covPathGens_append'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.covPathGens_append

/-- info: 'LatticeGauge.oppositeSquareWord_eq_rotate'
  depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.oppositeSquareWord_eq_rotate

/-- info: 'LatticeGauge.pathEnd_squareWord_take_two'
  depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.pathEnd_squareWord_take_two

/-- info: 'LatticeGauge.pathEnd_oppositeSquareWord_take_two'
  depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.pathEnd_oppositeSquareWord_take_two

/-- info: 'LatticeGauge.plaquetteHolonomy_eq_pathHolonomy_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.plaquetteHolonomy_eq_pathHolonomy_mul

/-- info: 'LatticeGauge.pathHolonomy_oppositeSquareWord'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.pathHolonomy_oppositeSquareWord

/-- info: 'LatticeGauge.norm_pathHolonomy_oppositeSquareWord_sub_one'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_pathHolonomy_oppositeSquareWord_sub_one

/-- info: 'LatticeGauge.pathLinks_oppositeSquareWord_perm'
  depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.pathLinks_oppositeSquareWord_perm

/-- info: 'LatticeGauge.covPathGens_squareWord_eq_append'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.covPathGens_squareWord_eq_append

/-- info: 'LatticeGauge.covPathGens_oppositeSquareWord_eq_append'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.covPathGens_oppositeSquareWord_eq_append

/-- info: 'LatticeGauge.map_unitaryConj_covPathGens_oppositeSquareWord'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.map_unitaryConj_covPathGens_oppositeSquareWord

/-- info: 'LatticeGauge.trace_expProdTaylor_succ_sub_covPathGens_mul_eq_opposite'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.trace_expProdTaylor_succ_sub_covPathGens_mul_eq_opposite

/-- info: 'LatticeGauge.trace_mul_expProdTaylor_succ_sub_covPathGens_eq_opposite'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.trace_mul_expProdTaylor_succ_sub_covPathGens_eq_opposite

/-- info: 'LatticeGauge.halfSum_add_halfSum_mul_sub_one'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.halfSum_add_halfSum_mul_sub_one

/-- info: 'LatticeGauge.sum_halfSum_flatCubic_add_cubicTerm_mul_sub_one_eq_opposite'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_halfSum_flatCubic_add_cubicTerm_mul_sub_one_eq_opposite

/-- info:
'LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_add_oppositeFlatCubic_single_le_of_stencil'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_add_oppositeFlatCubic_single_le_of_stencil

/-- info:
'LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_add_oppositeFlatCubic_single_le_of_stencil_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_fderiv_weightedWilsonActionC_sub_add_oppositeFlatCubic_single_le_of_stencil_univ

end LatticeGauge
