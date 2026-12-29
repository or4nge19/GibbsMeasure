/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockBloch
public import GibbsMeasure.Model.ChamberDirac.FreeSingularPart
public import GibbsMeasure.Model.ChamberDirac.FreeResponse
public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.BlochSchatten
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.ShiftedLatticeSum

/-!
# Schatten-four bounds for the free chamber operator on the torus

On the torus `(ℤ/M)^(n+1)` with a constant link field `e^{iφ}` (for `φ_μ = π/M` the antiperiodic
boundary condition), the chamber operator, read on the sites `x` with fibre `(g, α)`
(`Equiv.prodAssoc`), is torus invariant (`isTorusInvariant_chamberDirac_constantLink`) and its
Bloch symbol at `P` is the free chamber symbol of the one-site quotient at the momentum
`φ + 2πP/M` (`blochSymbol_chamberDirac_constantLink`). Hence the Schatten-four ideal bound of the
torus (`Matrix.IsTorusInvariant.schattenNorm_four_pow_mul_diagonal_le`) applies to the free
propagator `G = 𝒟⁻¹` and a function `v` of the sites:

  `‖G diag(v)‖₄⁴ ≤ (∑_x |v_x|⁴) M^{-(n+1)} ∑_P ‖𝒟(φ + 2πP/M)⁻¹‖₄⁴`
  (`schattenNorm_four_pow_inv_chamberDirac_mul_diagonal_le`),

[PR1] eq:response-four-ideal-lattice for the free chamber propagator. For the antiperiodic twist
`φ_μ = π/N` the Bloch momenta are, modulo `2π`, the half-shifted lattice points
`(2π/N)(k(P) + ½) ∈ [-π, π]³` (`antiperiodicRep`, `antiperiodicMomentum`,
`constantLink_blochMomentum_antiperiodic`); with the singular part of the inverse
(`exists_l2_opNorm_ringInverse_chamberSymbol_sub_le`) and the momentum sum
(`EuclideanSpace.tsum_ofReal_inv_sq_add_norm_sq_sq_le`) this gives
`N⁻³ ∑_P ‖𝒟_m(φ_P)⁻¹‖₄⁴ ≤ C (1 + m⁻¹)` for `0 < m ≤ 1`
(`exists_sum_schattenNorm_four_pow_inv_chamberSymbol_le`, [PR1] eq:response-bloch-bounds summed).

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §3.2 and §4, eq:response-four-ideal-lattice.
-/

@[expose] public section

open Finset Matrix

noncomputable section

namespace AffineSignedPerm

variable {n M : ℕ} [NeZero M] {s : Type*} [Fintype s] [DecidableEq s]

/-- The fibre index `(g, α) ↦ ((⋆, g), α)` of the one-site quotient. -/
def fibreEquiv : SignedPerm (Fin (n + 1)) × s ≃ (Unit × SignedPerm (Fin (n + 1))) × s :=
  (Equiv.punitProd _).symm.prodCongr (Equiv.refl s)

omit [Fintype s] [DecidableEq s] in
@[simp]
theorem fibreEquiv_apply (g : SignedPerm (Fin (n + 1))) (α : s) :
    fibreEquiv (n := n) (s := s) (g, α) = (((), g), α) :=
  rfl

/-- **The Bloch symbol of the free chamber operator on the torus** is the chamber operator of the
one-site quotient at the momentum `φ + 2πP/M`. -/
theorem blochSymbol_chamberDirac_constantLink (pM : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod M))
    (hp : ∀ ν, pM (Pi.single ν 1) = Pi.single ν 1) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ mass : ℝ) (φ : Fin (n + 1) → ℝ) (P : Fin (n + 1) → ZMod M) :
    ((chamberDirac pM γ w ρ mass (constantLink φ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm).blochSymbol P =
      (chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ mass
        (constantLink (blochMomentum φ P))).submatrix fibreEquiv fibreEquiv := by
  have hT := isTorusInvariant_chamberDirac_constantLink pM γ w ρ mass φ
  refine (toLin' : Matrix _ _ ℂ ≃ₗ[ℂ] _).injective (LinearMap.ext fun c ↦ ?_)
  simp only [toLin'_apply]
  apply hT.blochSymbol_mulVec_eq
  have hw : ZMod.blochWave P c ∘ ⇑(Equiv.prodAssoc _ _ _).symm.symm =
      fun a : ((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s ↦
        ZMod.torusChar M P a.1.1 *
          (c ∘ fibreEquiv.symm) (((0 : (Fin (n + 1) → ZMod M) →+ Unit) a.1.1, a.1.2), a.2) := by
    funext ⟨⟨x, g⟩, α⟩
    simp [fibreEquiv]
  rw [submatrix_mulVec_equiv, hw, chamberDirac_mulVec_torusChar_comp pM γ w ρ mass hp 0 φ P,
    AddMonoidHom.zero_comp]
  funext ⟨x, g, α⟩
  simp only [Function.comp_apply, Equiv.prodAssoc_symm_apply, ZMod.blochWave_apply,
    AddMonoidHom.zero_apply, submatrix_mulVec_equiv]
  rfl

/-- **[PR1] eq:response-four-ideal-lattice for the free chamber propagator**: on the torus with a
constant link field, for an invertible chamber operator `𝒟` and a function `v` of the sites,
`‖𝒟⁻¹ diag(v)‖₄⁴ ≤ (∑_x |v_x|⁴) M^{-(n+1)} ∑_P ‖𝒟(φ + 2πP/M)⁻¹‖₄⁴`. -/
theorem schattenNorm_four_pow_inv_chamberDirac_mul_diagonal_le
    (pM : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod M))
    (hp : ∀ ν, pM (Pi.single ν 1) = Pi.single ν 1) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ mass : ℝ) (φ : Fin (n + 1) → ℝ)
    (hdet : IsUnit (chamberDirac pM γ w ρ mass (constantLink φ)).det)
    (v : (Fin (n + 1) → ZMod M) → ℂ) :
    (toEuclideanLin (((chamberDirac pM γ w ρ mass (constantLink φ)).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)⁻¹ *
          diagonal fun a ↦ v a.1)).schattenNorm 4 ^ 4 ≤
      (∑ x, ‖v x‖ ^ 4) * (((M : ℝ) ^ (n + 1))⁻¹ * ∑ P : Fin (n + 1) → ZMod M, (toEuclideanLin
        (chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ mass
          (constantLink (blochMomentum φ P)))⁻¹).schattenNorm 4 ^ 4) := by
  set T := (chamberDirac pM γ w ρ mass (constantLink φ)).submatrix
    (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm
  have hT : T.IsTorusInvariant := isTorusInvariant_chamberDirac_constantLink pM γ w ρ mass φ
  have hdetT : IsUnit T.det := by rwa [det_submatrix_equiv_self]
  have h := hT.inv.schattenNorm_four_pow_mul_diagonal_le v
  rw [Fintype.card_fin] at h
  refine h.trans_eq ?_
  congr 2
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [hT.blochSymbol_inv hdetT, blochSymbol_chamberDirac_constantLink pM hp, inv_submatrix_equiv,
    schattenNorm_four_pow_eq_sum, schattenNorm_four_pow_eq_sum, conjTranspose_submatrix,
    submatrix_mul_equiv]
  simp only [submatrix_apply]
  rw [← Equiv.sum_comp fibreEquiv.symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Equiv.sum_comp fibreEquiv.symm]
  simp

/-! ### Antiperiodic momenta -/

/-- The representative `k` of `a ∈ ℤ/N` with antiperiodic momentum `(2π/N)(k + ½) ∈ (-π, π]`. -/
def antiperiodicRep (N : ℕ) (a : ZMod N) : ℤ :=
  if 2 * a.val + 1 ≤ N then a.val else a.val - N

theorem antiperiodicRep_cast {N : ℕ} [NeZero N] (a : ZMod N) :
    ((antiperiodicRep N a : ℤ) : ZMod N) = a := by
  unfold antiperiodicRep
  split_ifs <;> simp

theorem antiperiodicRep_injective {N : ℕ} [NeZero N] : Function.Injective (antiperiodicRep N) :=
  fun a b h ↦ by rw [← antiperiodicRep_cast a, ← antiperiodicRep_cast b, h]

/-- The antiperiodic momentum `(2π/N)(k + ½)` of the representative lies in `[-π, π]`. -/
theorem abs_antiperiodicMomentum_le {N : ℕ} [NeZero N] (a : ZMod N) :
    |2 * (Real.pi / N) * ((antiperiodicRep N a : ℝ) + 1 / 2)| ≤ Real.pi := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hπ := Real.pi_pos
  have hval : a.val < N := ZMod.val_lt a
  have e : 2 * (Real.pi / N) * ((antiperiodicRep N a : ℝ) + 1 / 2) =
      Real.pi * ((2 * (antiperiodicRep N a : ℝ) + 1) / N) := by
    field_simp
  rw [e, abs_mul, abs_of_pos hπ]
  refine mul_le_of_le_one_right hπ.le ?_
  rw [abs_div, abs_of_pos hN, div_le_one hN, abs_le]
  unfold antiperiodicRep
  split_ifs with h
  · have h' : (2 * (a.val : ℝ) + 1) ≤ N := by exact_mod_cast h
    push_cast
    constructor <;> linarith [(Nat.cast_nonneg a.val : (0 : ℝ) ≤ a.val)]
  · have h' : (N : ℝ) < 2 * (a.val : ℝ) + 1 := by exact_mod_cast not_le.1 h
    have h'' : (a.val : ℝ) + 1 ≤ N := by exact_mod_cast hval
    push_cast
    constructor <;> linarith

/-- The Bloch momentum of the antiperiodic twist differs from the representative momentum by a
multiple of `2π`. -/
theorem blochMomentum_antiperiodic_eq {N : ℕ} [NeZero N] (P : Fin (n + 1) → ZMod N)
    (μ : Fin (n + 1)) :
    ∃ z : ℤ, blochMomentum (fun _ ↦ Real.pi / N) P μ =
      2 * (Real.pi / N) * ((antiperiodicRep N (P μ) : ℝ) + 1 / 2) + z * (2 * Real.pi) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold antiperiodicRep
  split_ifs
  · refine ⟨0, ?_⟩
    simp only [blochMomentum, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]
    field_simp
    ring
  · refine ⟨1, ?_⟩
    simp only [blochMomentum, Int.cast_sub, Int.cast_natCast, Int.cast_one, one_mul]
    field_simp
    ring

/-- Constant link fields at momenta differing by multiples of `2π` agree. -/
theorem constantLink_eq_of_forall_exists_int {X : Type*} {φ φ' : Fin (n + 1) → ℝ}
    (h : ∀ μ, ∃ z : ℤ, φ' μ = φ μ + z * (2 * Real.pi)) :
    constantLink (X := X) φ' = constantLink φ := by
  funext b
  obtain ⟨z, hz⟩ := h (CubicalCell.linkEquiv.symm b).2
  simp only [constantLink, hz, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

/-- The representative momentum `(2π/N)(k(P) + ½) ∈ [-π, π]^(n+1)` of the antiperiodic Bloch
momentum `π/N + 2πP/N`. -/
def antiperiodicMomentum (N : ℕ) (P : Fin (n + 1) → ZMod N) : Fin (n + 1) → ℝ :=
  fun μ ↦ 2 * (Real.pi / N) * ((antiperiodicRep N (P μ) : ℝ) + 1 / 2)

theorem constantLink_blochMomentum_antiperiodic {X : Type*} {N : ℕ} [NeZero N]
    (P : Fin (n + 1) → ZMod N) :
    constantLink (X := X) (blochMomentum (fun _ ↦ Real.pi / N) P) =
      constantLink (antiperiodicMomentum N P) :=
  constantLink_eq_of_forall_exists_int fun μ ↦ blochMomentum_antiperiodic_eq P μ

theorem antiperiodicMomentum_eq_ofLp {N : ℕ} (P : Fin (n + 1) → ZMod N) :
    antiperiodicMomentum N P = WithLp.ofLp
      (EuclideanSpace.shiftedLatticePoint (Real.pi / N) fun μ ↦ antiperiodicRep N (P μ)) :=
  rfl

/-- `(a + b)⁴ ≤ 8 (a⁴ + b⁴)`. -/
theorem add_pow_four_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  nlinarith [mul_nonneg (sq_nonneg (a - b))
    (by positivity : (0 : ℝ) ≤ 2 * (a + b) ^ 2 + 5 * (a ^ 2 + b ^ 2))]

open scoped Matrix.Norms.L2Operator in
/-- **The inverse chamber symbol at an antiperiodic momentum** ([PR1] eq:response-bloch-bounds):
if `‖𝒟_m(q)⁻¹ - J (m + iκγ·q)⁻¹ J*‖ ≤ C₁` on the cube, then
`‖𝒟_m(φ_P)⁻¹‖ ≤ C₁ + k⁻¹ (m² + |q_P|²)^{-1/2}`, `k = min(1, κ)`, `q_P` the representative
antiperiodic momentum. -/
theorem l2_opNorm_inv_chamberSymbol_antiperiodic_le {γ : Fin 3 → Matrix s s ℂ}
    {w : Fin 4 → ℝ} {ρ : ℝ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {C1 : ℝ}
    (hC1 : ∀ m : ℝ, 0 < m → m ≤ 1 → ∀ q : Fin 3 → ℝ, (∀ μ, |q μ| ≤ Real.pi) →
      ‖Ring.inverse (chamberSymbol γ w ρ m q) -
        lightLift (Ring.inverse (lightDiracSymbol γ (lightCoeff w) m q))‖ ≤ C1)
    (hκ : 0 < lightCoeff w) {N : ℕ} [NeZero N] {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (P : Fin 3 → ZMod N) :
    ‖Ring.inverse (chamberSymbol γ w ρ m (blochMomentum (fun _ ↦ Real.pi / N) P))‖ ≤
      C1 + (min 1 (lightCoeff w))⁻¹ * (√(m ^ 2 + ‖EuclideanSpace.shiftedLatticePoint
        (Real.pi / N) (fun μ ↦ antiperiodicRep N (P μ))‖ ^ 2))⁻¹ := by
  set κ := lightCoeff w
  set k := min 1 κ
  have hk : 0 < k := lt_min one_pos hκ
  set q := antiperiodicMomentum N P
  have hq : ∀ μ, |q μ| ≤ Real.pi := fun μ ↦ abs_antiperiodicMomentum_le (P μ)
  have hsym : chamberSymbol γ w ρ m (blochMomentum (fun _ ↦ Real.pi / N) P) =
      chamberSymbol γ w ρ m q := by
    simp only [chamberSymbol, momentumLink, constantLink_blochMomentum_antiperiodic]
    rfl
  rw [hsym]
  set r2 := ∑ μ, q μ ^ 2
  have hr2 : r2 = ‖EuclideanSpace.shiftedLatticePoint (Real.pi / N)
      (fun μ ↦ antiperiodicRep N (P μ))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [r2, q, antiperiodicMomentum, EuclideanSpace.shiftedLatticePoint, mul_pow, sq_abs]
  rw [← hr2]
  have hr0 : 0 ≤ r2 := by positivity
  obtain ⟨-, hL⟩ := isUnit_and_l2_opNorm_ringInverse_lightDiracSymbol_le hγ hγγ κ hm q
  have h3 : (√(m ^ 2 + κ ^ 2 * r2))⁻¹ ≤ k⁻¹ * (√(m ^ 2 + r2))⁻¹ := by
    rw [← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    rw [← Real.sqrt_sq hk.le, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hk1 : k ≤ 1 := min_le_left _ _
    have hkκ : k ≤ κ := min_le_right _ _
    have hk2 : k ^ 2 ≤ 1 := by nlinarith
    have hk3 : k ^ 2 ≤ κ ^ 2 := by nlinarith
    nlinarith [sq_nonneg m]
  have h2 := (l2_opNorm_lightLift_apply_le (n := 2) (s := s)
    (Ring.inverse (lightDiracSymbol γ κ m q))).trans hL
  calc ‖Ring.inverse (chamberSymbol γ w ρ m q)‖
      ≤ ‖Ring.inverse (chamberSymbol γ w ρ m q) -
          lightLift (Ring.inverse (lightDiracSymbol γ κ m q))‖ +
        ‖lightLift (n := 2) (Ring.inverse (lightDiracSymbol γ κ m q))‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ C1 + k⁻¹ * (√(m ^ 2 + r2))⁻¹ := add_le_add (hC1 m hm hm1 q hq) (h2.trans h3)

open scoped Matrix.Norms.L2Operator in
/-- **The Bloch bound at one antiperiodic momentum**: if `‖𝒟_m(q)⁻¹ - J (m + iκγ·q)⁻¹ J*‖ ≤ C₁` on
the cube, then `‖𝒟_m(φ_P)⁻¹‖₄⁴ ≤ 8 D (C₁⁴ + k⁻⁴ ((m² + |q_P|²)²)⁻¹)`, `k = min(1, κ)`, `D` the
fibre dimension and `q_P` the representative antiperiodic momentum. -/
theorem schattenNorm_four_pow_inv_chamberSymbol_antiperiodic_le {γ : Fin 3 → Matrix s s ℂ}
    {w : Fin 4 → ℝ} {ρ : ℝ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {C1 : ℝ}
    (hC1 : ∀ m : ℝ, 0 < m → m ≤ 1 → ∀ q : Fin 3 → ℝ, (∀ μ, |q μ| ≤ Real.pi) →
      ‖Ring.inverse (chamberSymbol γ w ρ m q) -
        lightLift (Ring.inverse (lightDiracSymbol γ (lightCoeff w) m q))‖ ≤ C1)
    (hκ : 0 < lightCoeff w) {N : ℕ} [NeZero N] {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (P : Fin 3 → ZMod N) :
    (toEuclideanLin (Ring.inverse
      (chamberSymbol γ w ρ m (blochMomentum (fun _ ↦ Real.pi / N) P)))).schattenNorm 4 ^ 4 ≤
        8 * (Fintype.card ((Unit × SignedPerm (Fin 3)) × s) : ℝ) * (C1 ^ 4 +
          ((min 1 (lightCoeff w)) ^ 4)⁻¹ * ((m ^ 2 + ‖EuclideanSpace.shiftedLatticePoint
            (Real.pi / N) (fun μ ↦ antiperiodicRep N (P μ))‖ ^ 2) ^ 2)⁻¹) := by
  set k := min 1 (lightCoeff w)
  have hk : 0 < k := lt_min one_pos hκ
  set r2 := ‖EuclideanSpace.shiftedLatticePoint (Real.pi / N)
    (fun μ ↦ antiperiodicRep N (P μ))‖ ^ 2
  have hr0 : 0 ≤ r2 := by positivity
  set R := Ring.inverse (chamberSymbol γ w ρ m (blochMomentum (fun _ ↦ Real.pi / N) P))
  have hnorm : ‖R‖ ≤ C1 + k⁻¹ * (√(m ^ 2 + r2))⁻¹ :=
    l2_opNorm_inv_chamberSymbol_antiperiodic_le hγ hγγ hC1 hκ hm hm1 P
  have hb : (k⁻¹ * (√(m ^ 2 + r2))⁻¹) ^ 4 = (k ^ 4)⁻¹ * ((m ^ 2 + r2) ^ 2)⁻¹ := by
    have hs : (√(m ^ 2 + r2)) ^ 4 = (m ^ 2 + r2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
    rw [mul_pow, inv_pow, inv_pow, hs]
  have hpow : ‖R‖ ^ 4 ≤ 8 * (C1 ^ 4 + (k ^ 4)⁻¹ * ((m ^ 2 + r2) ^ 2)⁻¹) := by
    calc ‖R‖ ^ 4 ≤ (C1 + k⁻¹ * (√(m ^ 2 + r2))⁻¹) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hnorm 4
      _ ≤ 8 * (C1 ^ 4 + (k⁻¹ * (√(m ^ 2 + r2))⁻¹) ^ 4) := add_pow_four_le _ _
      _ = _ := by rw [hb]
  calc (toEuclideanLin R).schattenNorm 4 ^ 4
      ≤ (Fintype.card ((Unit × SignedPerm (Fin 3)) × s) : ℝ) * ‖R‖ ^ 4 :=
        schattenNorm_four_pow_le_card_mul _
    _ ≤ (Fintype.card ((Unit × SignedPerm (Fin 3)) × s) : ℝ) *
          (8 * (C1 ^ 4 + (k ^ 4)⁻¹ * ((m ^ 2 + r2) ^ 2)⁻¹)) := by gcongr
    _ = _ := by ring

/-- `∑_P ((m² + |q_P|²)²)⁻¹ ≤ N³ (π m)⁻¹` over the antiperiodic momenta of the torus of side `N`
(the first momentum sum of [PR1] eq:response-four-momentum-sums). -/
theorem sum_inv_sq_add_norm_antiperiodic_sq_sq_le {N : ℕ} [NeZero N] {m : ℝ} (hm : 0 < m) :
    ∑ P : Fin 3 → ZMod N, ((m ^ 2 + ‖EuclideanSpace.shiftedLatticePoint (Real.pi / N)
      (fun μ ↦ antiperiodicRep N (P μ))‖ ^ 2) ^ 2)⁻¹ ≤ (N : ℝ) ^ 3 * (Real.pi * m)⁻¹ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hπ := Real.pi_pos
  have hinj : Function.Injective fun (P : Fin 3 → ZMod N) (μ : Fin 3) ↦ antiperiodicRep N (P μ) :=
    fun P Q h ↦ funext fun μ ↦ antiperiodicRep_injective (congrFun h μ)
  have hlat := EuclideanSpace.tsum_ofReal_inv_sq_add_norm_sq_sq_le (R := N) hN hm
  set g : (Fin 3 → ℤ) → ENNReal := fun z ↦ ENNReal.ofReal (((m ^ 2 +
    ‖EuclideanSpace.shiftedLatticePoint (Real.pi / N) z‖ ^ 2) ^ 2)⁻¹)
  have h1 : ∑ P : Fin 3 → ZMod N, g (fun μ ↦ antiperiodicRep N (P μ)) ≤ ∑' z, g z := by
    rw [← Finset.sum_image (f := g) (g := fun P μ ↦ antiperiodicRep N (P μ))
      (fun P _ Q _ h ↦ hinj h)]
    exact ENNReal.sum_le_tsum _
  have hc : ENNReal.ofReal (N : ℝ) ^ 3 ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hN).ne'
  have hc' : ENNReal.ofReal (N : ℝ) ^ 3 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have h2 : ∑' z, g z ≤ ENNReal.ofReal ((N : ℝ) ^ 3 * (Real.pi * m)⁻¹) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hN.le]
    calc ∑' z, g z = ENNReal.ofReal (N : ℝ) ^ 3 * ((ENNReal.ofReal (N : ℝ) ^ 3)⁻¹ * ∑' z, g z) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hc hc', one_mul]
      _ ≤ _ := by gcongr
  have h3 : ENNReal.ofReal (∑ P : Fin 3 → ZMod N, ((m ^ 2 +
      ‖EuclideanSpace.shiftedLatticePoint (Real.pi / N) (fun μ ↦ antiperiodicRep N (P μ))‖ ^ 2) ^
        2)⁻¹) ≤ ENNReal.ofReal ((N : ℝ) ^ 3 * (Real.pi * m)⁻¹) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun P _ ↦ by positivity)]
    exact h1.trans h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

open scoped Matrix.Norms.L2Operator in
/-- **The summed Bloch bound** ([PR1] eq:response-bloch-bounds with the first momentum sum of
eq:response-four-momentum-sums): on the antiperiodic torus of side `N`, for `0 < m ≤ 1`,
`N⁻³ ∑_P ‖𝒟_m(π/N + 2πP/N)⁻¹‖₄⁴ ≤ C (1 + m⁻¹)`. -/
theorem exists_sum_schattenNorm_four_pow_inv_chamberSymbol_le {γ : Fin 3 → Matrix s s ℂ}
    {w : Fin 4 → ℝ} {ρ : ℝ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C, ∀ (N : ℕ) [NeZero N] (m : ℝ), 0 < m → m ≤ 1 →
      ((N : ℝ) ^ 3)⁻¹ * ∑ P : Fin 3 → ZMod N, (toEuclideanLin (Ring.inverse
        (chamberSymbol γ w ρ m (blochMomentum (fun _ ↦ Real.pi / N) P)))).schattenNorm 4 ^ 4 ≤
          C * (1 + m⁻¹) := by
  obtain ⟨C1, hC1⟩ := exists_l2_opNorm_ringInverse_chamberSymbol_sub_le hγ hγγ hw hρ hw0
  have hκ : 0 < lightCoeff w := by
    have := hw0 (Fin.last 3)
    simp only [lightCoeff]
    positivity
  set k := min 1 (lightCoeff w)
  have hk : 0 < k := lt_min one_pos hκ
  set D : ℝ := (Fintype.card ((Unit × SignedPerm (Fin 3)) × s) : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  set C1' := max C1 0
  have hC1' : ∀ m : ℝ, 0 < m → m ≤ 1 → ∀ q : Fin 3 → ℝ, (∀ μ, |q μ| ≤ Real.pi) →
      ‖Ring.inverse (chamberSymbol γ w ρ m q) -
        lightLift (Ring.inverse (lightDiracSymbol γ (lightCoeff w) m q))‖ ≤ C1' :=
    fun m hm hm1 q hq ↦ (hC1 m hm hm1 q hq).trans (le_max_left _ _)
  have hπ := Real.pi_pos
  refine ⟨8 * D * max (C1' ^ 4) ((k ^ 4)⁻¹ * Real.pi⁻¹), fun N _ m hm hm1 ↦ ?_⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hP := schattenNorm_four_pow_inv_chamberSymbol_antiperiodic_le hγ hγγ hC1' hκ (N := N) hm hm1
  have hsum := sum_inv_sq_add_norm_antiperiodic_sq_sq_le (N := N) hm
  set f : (Fin 3 → ZMod N) → ℝ := fun P ↦
    ((m ^ 2 + ‖EuclideanSpace.shiftedLatticePoint (Real.pi / N)
      (fun μ ↦ antiperiodicRep N (P μ))‖ ^ 2) ^ 2)⁻¹
  have hcard : ((Finset.univ : Finset (Fin 3 → ZMod N)).card : ℝ) = (N : ℝ) ^ 3 := by
    simp [Finset.card_univ, ZMod.card]
  have hNi : ((N : ℝ) ^ 3)⁻¹ * ∑ P : Fin 3 → ZMod N, f P ≤ (Real.pi * m)⁻¹ := by
    rw [inv_mul_le_iff₀ (by positivity)]
    exact hsum
  calc ((N : ℝ) ^ 3)⁻¹ * ∑ P : Fin 3 → ZMod N, (toEuclideanLin (Ring.inverse
        (chamberSymbol γ w ρ m (blochMomentum (fun _ ↦ Real.pi / N) P)))).schattenNorm 4 ^ 4
      ≤ ((N : ℝ) ^ 3)⁻¹ * ∑ P : Fin 3 → ZMod N, 8 * D * (C1' ^ 4 + (k ^ 4)⁻¹ * f P) := by
        gcongr with P
        exact hP P
    _ = 8 * D * (C1' ^ 4 + (k ^ 4)⁻¹ * (((N : ℝ) ^ 3)⁻¹ * ∑ P : Fin 3 → ZMod N, f P)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
          ← Finset.mul_sum]
        field_simp
    _ ≤ 8 * D * (C1' ^ 4 + (k ^ 4)⁻¹ * (Real.pi * m)⁻¹) := by gcongr
    _ ≤ 8 * D * max (C1' ^ 4) ((k ^ 4)⁻¹ * Real.pi⁻¹) * (1 + m⁻¹) := by
        rw [mul_assoc (8 * D)]
        gcongr
        rw [mul_inv, ← mul_assoc, mul_add, mul_one]
        exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (by positivity))

/-- **[PR1] eq:response-four-ideal-lattice with eq:response-bloch-bounds for the free chamber
propagator**: on the antiperiodic torus of side `N` (`φ_μ = π/N`), with lattice mass `0 < m ≤ 1`
(`M = m + (ρ/2) ∑ wᵢ`), for every function `v` of the sites,
`‖𝒟⁻¹ diag(v)‖₄⁴ ≤ C (1 + m⁻¹) ∑_x |v_x|⁴`. -/
theorem exists_schattenNorm_four_pow_inv_chamberDirac_mul_diagonal_le
    {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C, ∀ (N : ℕ) [NeZero N] (m : ℝ), 0 < m → m ≤ 1 →
      ∀ (pM : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ ν, pM (Pi.single ν 1) = Pi.single ν 1) →
      ∀ v : (Fin 3 → ZMod N) → ℂ,
        (toEuclideanLin (𝕜 := ℂ) ((((chamberDirac pM γ w ρ (m + ρ / 2 * ∑ i, w i)
          (constantLink fun _ ↦ Real.pi / N)).submatrix (Equiv.prodAssoc _ _ _).symm
            (Equiv.prodAssoc _ _ _).symm)⁻¹ * diagonal fun a ↦ v a.1 :
              Matrix ((Fin 3 → ZMod N) × SignedPerm (Fin 3) × s)
                ((Fin 3 → ZMod N) × SignedPerm (Fin 3) × s) ℂ))).schattenNorm 4 ^ 4 ≤
          C * (1 + m⁻¹) * ∑ x, ‖v x‖ ^ 4 := by
  obtain ⟨C, hC⟩ := exists_sum_schattenNorm_four_pow_inv_chamberSymbol_le hγ hγγ hw hρ hw0
  refine ⟨C, fun N _ m hm hm1 pM hp v ↦ ?_⟩
  have hunit := isUnit_chamberDirac pM w ρ (m + ρ / 2 * ∑ i, w i) hγ hρ.le (fun i ↦ (hw0 i).le)
    (by linarith) (constantLink fun _ ↦ Real.pi / N)
  have hdet := (isUnit_iff_isUnit_det _).1 hunit
  refine (schattenNorm_four_pow_inv_chamberDirac_mul_diagonal_le pM hp γ w ρ _ _ hdet v).trans ?_
  have h := hC N m hm hm1
  have e : ∀ P : Fin 3 → ZMod N, (chamberDirac (0 : (Fin 3 → ℤ) →+ Unit) γ w ρ
      (m + ρ / 2 * ∑ i, w i) (constantLink (blochMomentum (fun _ ↦ Real.pi / N) P)))⁻¹ =
        Ring.inverse (chamberSymbol γ w ρ m (blochMomentum (fun _ ↦ Real.pi / N) P)) :=
    fun P ↦ by rw [nonsing_inv_eq_ringInverse]; rfl
  simp only [e]
  calc (∑ x, ‖v x‖ ^ 4) * (((N : ℝ) ^ 3)⁻¹ * ∑ P : Fin 3 → ZMod N, (toEuclideanLin (Ring.inverse
        (chamberSymbol γ w ρ m (blochMomentum (fun _ ↦ Real.pi / N) P)))).schattenNorm 4 ^ 4)
      ≤ (∑ x, ‖v x‖ ^ 4) * (C * (1 + m⁻¹)) := by gcongr
    _ = C * (1 + m⁻¹) * ∑ x, ‖v x‖ ^ 4 := by ring

end AffineSignedPerm
