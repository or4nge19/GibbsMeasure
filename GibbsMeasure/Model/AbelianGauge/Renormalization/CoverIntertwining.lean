/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverShell
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.WeightedImage
public import GibbsMeasure.Model.ChamberDirac

/-!
# The chamber Dirac operator intertwines with the antiperiodic pullback

[CV1, eq:rgcov-exact-fermion-intertwining] for the chamber Dirac operator: on an odd cover
`p : (ℤ/JN)^{n+1} → (ℤ/N)^{n+1}` (`OddCover.siteProj`), the signed image kernel
(`OddCover.fermionProjection`) of the chamber Dirac operator of a covering link field `u₂` is the
chamber Dirac operator of `u₁` when the antiperiodic signs `σ = OddCover.fermionSign` match the two
link fields, `σ(x + e_μ) u₂(x, μ) = σ(x) u₁(p x, μ)`. Equivalently
(`OddCover.fermionProjection_mulVec`), `𝒟₂(u₂) (σ p^* ψ) = σ p^* (𝒟₁(u₁) ψ)` on the rows over the
fundamental cell. The antiperiodic boundary twist of either torus is carried by its link field,
so the matching condition is exactly the compatibility of the two twists; its witness is the
signed pullback `OddCover.signedPullbackLinkField`.

* `OddCover.fermionSign_minimalLift`: for odd `J` the canonical lift of a site has sign `1`.
* `OddCover.fermionSign_mul_self`: `σ² = 1`.
* `OddCover.isWeightedImage_chamberDirac`: every row, `𝒟₂(u₂) (σ p^* ψ) = σ p^* (𝒟₁(u₁) ψ)`
  (`Matrix.IsWeightedImage`).
* `OddCover.fermionProjection_chamberDirac`: the intertwining identity.
* `OddCover.fermionProjection_inv_chamberDirac`: the resolvents intertwine.
* `OddCover.signedPullbackLinkField`, `OddCover.signedPullbackLinkField_spec`: the signed
  pullback `u₂(x, μ) = σ(x) σ(x + e_μ) u₁(p x, μ)` satisfies the matching condition. (It is a
  finite odd cover; `AbelianGauge.coverLinkField` of `QuasiPeriodic` is the lift to `ℤ^{n+1}`.)

## References

* [CV1] *Cover agreement and common tuning* (`CVM1.tex`), §4.1, lines 1043–1061.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge CubicalCell AffineSignedPerm

namespace AbelianGauge

namespace OddCover

variable (J N : ℕ) [NeZero J] [NeZero N]

/-- For odd `J`, the canonical lift `ẑ` of `z ∈ ℤ/N` (the cast of `valMinAbs z`) has even deck
cell `⌊ẑ / N⌋ ∈ {0, J - 1}`. -/
theorem even_val_intCast_valMinAbs_div (hJ : Odd J) (z : ZMod N) :
    Even ((((z.valMinAbs : ℤ) : ZMod (J * N))).val / N) := by
  have hN : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  have hJ1 : (1 : ℤ) ≤ J := by exact_mod_cast NeZero.pos J
  have hI := z.valMinAbs_mem_Ioc
  have hm : (((((z.valMinAbs : ℤ) : ZMod (J * N))).val : ℕ) : ℤ) =
      z.valMinAbs % ((J * N : ℕ) : ℤ) := ZMod.val_intCast _
  push_cast at hm
  set m := (((z.valMinAbs : ℤ) : ZMod (J * N))).val with hmdef
  set v := z.valMinAbs with hv
  have hP : (N : ℤ) ≤ (J : ℤ) * N := le_mul_of_one_le_left hN.le hJ1
  rcases le_or_gt 0 v with h0 | h0
  · have hlt : v < (J : ℤ) * N := by
      have := hI.2
      simp only [Set.mem_Ioc] at hI
      linarith [hI.2]
    rw [Int.emod_eq_of_lt h0 hlt] at hm
    have hmN : m < N := by
      have : (m : ℤ) < N := by
        simp only [Set.mem_Ioc] at hI
        linarith [hI.2]
      exact_mod_cast this
    rw [Nat.div_eq_of_lt hmN]
    exact ⟨0, rfl⟩
  · have he : v % ((J : ℤ) * N) = v + (J : ℤ) * N := by
      rw [← Int.add_mul_emod_self_right v 1 ((J : ℤ) * N), one_mul]
      exact Int.emod_eq_of_lt (by simp only [Set.mem_Ioc] at hI; linarith [hI.1]) (by linarith)
    rw [he] at hm
    obtain ⟨k, hk⟩ := hJ
    have hJk : (J : ℤ) = 2 * k + 1 := by exact_mod_cast hk
    have hdiv : m / N = 2 * k := by
      apply Nat.div_eq_of_lt_le
      · have : ((2 * k * N : ℕ) : ℤ) ≤ m := by
          push_cast
          rw [hm]
          simp only [Set.mem_Ioc] at hI
          nlinarith [hI.1]
        exact_mod_cast this
      · have : (m : ℤ) < ((2 * k + 1) * N : ℕ) := by
          push_cast
          rw [hm, ← hJk]
          linarith
        exact_mod_cast this
    rw [hdiv]
    exact even_two_mul k

variable {J N}
variable {ι : Type*} [Fintype ι]

/-- **For odd `J` the canonical lift has antiperiodic sign `1`.** -/
theorem fermionSign_minimalLift (hJ : Odd J) (x : ι → ZMod N) :
    fermionSign J N (minimalLift J N x) = 1 := by
  rw [fermionSign]
  apply Even.neg_one_pow
  apply Finset.even_sum
  intro μ _
  exact even_val_intCast_valMinAbs_div J N hJ (x μ)

omit [NeZero J] [NeZero N] in
/-- The antiperiodic sign squares to `1`. -/
theorem fermionSign_mul_self (x : ι → ZMod (J * N)) :
    fermionSign J N x * fermionSign J N x = 1 := by
  rw [fermionSign, ← pow_add, ← two_mul, pow_mul]
  simp

/-- The antiperiodic sign as a unit complex number, `e^{i π ∑_μ ⌊x_μ / N⌋}`. -/
def fermionSignCircle (x : ι → ZMod (J * N)) : Circle :=
  Circle.exp (Real.pi * (∑ μ, (x μ).val / N : ℕ))

omit [NeZero J] [NeZero N] in
@[simp]
theorem coe_fermionSignCircle (x : ι → ZMod (J * N)) :
    (fermionSignCircle x : ℂ) = fermionSign J N x := by
  rw [fermionSignCircle, Circle.coe_exp, fermionSign]
  generalize (∑ μ, (x μ).val / N) = k
  rw [show ((Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I = (k : ℂ) * (Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

section Dirac

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]

omit [NeZero J] [NeZero N] in
/-- The projection of a chamber neighbour is the chamber neighbour of the projection. -/
theorem siteProj_chamberNeighbor (p₂ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (J * N)))
    (p₁ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) (hp : ∀ z, siteProj J N (p₂ z) = p₁ z)
    (v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    (siteProj J N (chamberNeighbor p₂ v i).1, (chamberNeighbor p₂ v i).2) =
      chamberNeighbor p₁ (siteProj J N v.1, v.2) i := by
  simp only [chamberNeighbor, chamberAct, siteProj_add, hp]

omit [NeZero J] [NeZero N] in
theorem siteProj_sub (x y : Fin (n + 1) → ZMod (J * N)) :
    siteProj J N (x - y) = siteProj J N x - siteProj J N y := by
  funext μ
  simp [siteProj]

omit [NeZero J] [NeZero N] in
/-- **The bond phases match** under the antiperiodic signs: `σ(x^{(i)}) U₂(x, x^{(i)}) =
σ(x) U₁(p x, (p x)^{(i)})`. -/
theorem fermionSign_mul_bondPhase (p₂ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (J * N)))
    (p₁ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) (hp : ∀ z, siteProj J N (p₂ z) = p₁ z)
    (u₂ : CubicalCell (Fin (n + 1) → ZMod (J * N)) (Fin (n + 1)) 1 → Circle)
    (u₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (hu : ∀ x μ, fermionSign J N (x + p₂ (Pi.single μ 1)) * (u₂ (linkEquiv (x, μ)) : ℂ) =
      fermionSign J N x * u₁ (linkEquiv (siteProj J N x, μ)))
    (v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    fermionSign J N (chamberNeighbor p₂ v i).1 * (bondPhase p₂ u₂ v i : ℂ) =
      fermionSign J N v.1 * bondPhase p₁ u₁ (siteProj J N v.1, v.2) i := by
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    rw [chamberNeighbor_last_fst]
    simp only [bondPhase, ite_true]
    set μ := v.2.right 0
    rcases Int.units_eq_one_or (v.2.left μ) with h | h
    · simp only [h, ite_true, Units.val_one, one_smul]
      exact hu v.1 μ
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [h, Units.val_neg, Units.val_one, neg_smul, one_smul]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne),
        ite_eq_right_of_eq_false _ _ (eq_false hne)]
      have h' := hu (v.1 - p₂ (Pi.single μ 1)) μ
      rw [sub_add_cancel, siteProj_sub, hp] at h'
      rw [← sub_eq_add_neg, Circle.coe_inv, Circle.coe_inv]
      have hu₂ : (u₂ (linkEquiv (v.1 - p₂ (Pi.single μ 1), μ)) : ℂ) ≠ 0 := Circle.coe_ne_zero _
      have hu₁ : (u₁ (linkEquiv (siteProj J N v.1 - p₁ (Pi.single μ 1), μ)) : ℂ) ≠ 0 :=
        Circle.coe_ne_zero _
      field_simp
      linear_combination -h'
  · rw [chamberNeighbor_fst_of_ne p₂ v hi]
    simp [bondPhase, hi]

/-- **The signed pullback of a link field** to the odd cover,
`u₂(x, μ) = σ(x) σ(x + e_μ) u₁(p x, μ)`: the witness of the matching condition of
`fermionProjection_chamberDirac` (`signedPullbackLinkField_spec`). -/
def signedPullbackLinkField (p₂ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (J * N)))
    (u₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) :
    CubicalCell (Fin (n + 1) → ZMod (J * N)) (Fin (n + 1)) 1 → Circle :=
  fun c ↦ fermionSignCircle (linkEquiv.symm c).1 *
    fermionSignCircle ((linkEquiv.symm c).1 + p₂ (Pi.single (linkEquiv.symm c).2 1)) *
      u₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))

omit [NeZero J] [NeZero N] in
theorem signedPullbackLinkField_spec (p₂ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (J * N)))
    (u₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (x : Fin (n + 1) → ZMod (J * N)) (μ : Fin (n + 1)) :
    fermionSign J N (x + p₂ (Pi.single μ 1)) *
        (signedPullbackLinkField p₂ u₁ (linkEquiv (x, μ)) : ℂ) =
      fermionSign J N x * u₁ (linkEquiv (siteProj J N x, μ)) := by
  simp only [signedPullbackLinkField, Equiv.symm_apply_apply, Circle.coe_mul,
    coe_fermionSignCircle]
  linear_combination (fermionSign J N x * u₁ (linkEquiv (siteProj J N x, μ))) *
    fermionSign_mul_self (x + p₂ (Pi.single μ 1))

/-- **[CV1, eq:rgcov-exact-fermion-intertwining] for the chamber Dirac operator, every row**:
`𝒟(u₂)` is the `σ`-weighted image of `𝒟(u₁)` along the projection,
`∑_{p t = b} 𝒟₂(a, t) σ(t) = σ(a) 𝒟₁(p a, b)`, i.e. `𝒟₂(u₂) (σ p^* ψ) = σ p^* (𝒟₁(u₁) ψ)`, when
the antiperiodic signs match the link fields. -/
theorem isWeightedImage_chamberDirac
    (p₂ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (J * N)))
    (p₁ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) (hp : ∀ z, siteProj J N (p₂ z) = p₁ z)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (u₂ : CubicalCell (Fin (n + 1) → ZMod (J * N)) (Fin (n + 1)) 1 → Circle)
    (u₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (hu : ∀ x μ, fermionSign J N (x + p₂ (Pi.single μ 1)) * (u₂ (linkEquiv (x, μ)) : ℂ) =
      fermionSign J N x * u₁ (linkEquiv (siteProj J N x, μ))) :
    Matrix.IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (chamberDirac p₂ γ w ρ M u₂) (chamberDirac p₁ γ w ρ M u₁) := by
  intro a b
  simp only [chamberDirac_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_sub,
    Finset.mul_sum]
  congr 1
  · -- the mass term
    by_cases hab : chamberProj J N a = b
    · rw [Finset.sum_eq_single_of_mem a (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩)]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true hab),
          mul_comm]
      · intro t _ ht
        rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm ht)), zero_mul]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hab), mul_zero]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [ite_eq_right_of_eq_false, zero_mul]
      refine eq_false fun h ↦ hab ?_
      rw [h]
      exact (Finset.mem_filter.1 ht).2
  · -- the hopping terms, bond by bond
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnb : (siteProj J N (chamberNeighbor p₂ a.1 i).1, (chamberNeighbor p₂ a.1 i).2) =
        chamberNeighbor p₁ (chamberProj J N a).1 i := siteProj_chamberNeighbor p₂ p₁ hp a.1 i
    by_cases hb : chamberNeighbor p₁ (chamberProj J N a).1 i = b.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb),
        Finset.sum_eq_single_of_mem (chamberNeighbor p₂ a.1 i, b.2)]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        have hph := fermionSign_mul_bondPhase p₂ p₁ hp u₂ u₁ hu a.1 i
        simp only [chamberProj]
        linear_combination (bondHopping γ w ρ a.1.2 i a.2 b.2 : ℂ) * hph
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        simp only [chamberProj]
        rw [hnb, hb]
      · intro t ht hne
        rw [ite_eq_right_of_eq_false, zero_mul]
        refine eq_false fun h ↦ hne ?_
        have ht' := (Finset.mem_filter.1 ht).2
        refine Prod.ext h.symm ?_
        rw [← ht']
        rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb), mul_zero]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [ite_eq_right_of_eq_false, zero_mul]
      refine eq_false fun h ↦ hb ?_
      have ht' := (Finset.mem_filter.1 ht).2
      rw [← hnb, h, ← ht']
      rfl

/-- **[CV1, eq:rgcov-exact-fermion-intertwining] for the chamber Dirac operator**: on an odd
cover, the signed image kernel of `𝒟(u₂)` is `𝒟(u₁)` when the antiperiodic signs match the link
fields. -/
theorem fermionProjection_chamberDirac (hJ : Odd J)
    (p₂ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (J * N)))
    (p₁ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) (hp : ∀ z, siteProj J N (p₂ z) = p₁ z)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (u₂ : CubicalCell (Fin (n + 1) → ZMod (J * N)) (Fin (n + 1)) 1 → Circle)
    (u₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (hu : ∀ x μ, fermionSign J N (x + p₂ (Pi.single μ 1)) * (u₂ (linkEquiv (x, μ)) : ℂ) =
      fermionSign J N x * u₁ (linkEquiv (siteProj J N x, μ))) :
    fermionProjection J N (chamberDirac p₂ γ w ρ M u₂) = chamberDirac p₁ γ w ρ M u₁ :=
  (isWeightedImage_chamberDirac p₂ p₁ hp γ w ρ M u₂ u₁ hu).periodize_eq (chamberLift J N)
    (chamberProj_chamberLift J N) fun a ↦ fermionSign_minimalLift hJ a.1.1

/-- **The resolvents intertwine** ([CV1, L1052–1056]): if the covering chamber operator is
invertible, so is the projected one, and the signed image kernel of the covering resolvent is the
projected resolvent. -/
theorem fermionProjection_inv_chamberDirac (hJ : Odd J)
    (p₂ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (J * N)))
    (p₁ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) (hp : ∀ z, siteProj J N (p₂ z) = p₁ z)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (u₂ : CubicalCell (Fin (n + 1) → ZMod (J * N)) (Fin (n + 1)) 1 → Circle)
    (u₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (hu : ∀ x μ, fermionSign J N (x + p₂ (Pi.single μ 1)) * (u₂ (linkEquiv (x, μ)) : ℂ) =
      fermionSign J N x * u₁ (linkEquiv (siteProj J N x, μ)))
    (hD : IsUnit (chamberDirac p₂ γ w ρ M u₂)) :
    IsUnit (chamberDirac p₁ γ w ρ M u₁) ∧
      fermionProjection J N (chamberDirac p₂ γ w ρ M u₂)⁻¹ = (chamberDirac p₁ γ w ρ M u₁)⁻¹ := by
  have h := isWeightedImage_chamberDirac p₂ p₁ hp γ w ρ M u₂ u₁ hu
  have hπ : Function.Surjective (chamberProj (s := s) (ι := Fin (n + 1)) J N) :=
    fun a ↦ ⟨chamberLift J N a, chamberProj_chamberLift J N a⟩
  have hw : ∀ a : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s,
      fermionSign J N a.1.1 ≠ 0 := fun a h0 ↦ by
    have h1 := fermionSign_mul_self (J := J) (N := N) a.1.1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact ⟨h.isUnit hπ hw hD, (h.inv hπ hw hD).periodize_eq (chamberLift J N)
    (chamberProj_chamberLift J N) fun a ↦ fermionSign_minimalLift hJ a.1.1⟩

end Dirac

end OddCover

end AbelianGauge
