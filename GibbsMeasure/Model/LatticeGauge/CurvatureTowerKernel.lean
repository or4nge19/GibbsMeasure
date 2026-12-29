/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerMajorant
public import GibbsMeasure.Model.LatticeGauge.BlockSumAverage
public import GibbsMeasure.Model.LatticeGauge.CurvatureFrame

/-!
# The covariantly constant gauge functions along the tower of the constant curvature backgrounds

A gauge function `ω` is covariantly constant for a field `W` when `D(W) ω = 0`; it is then
transported along every path, `ω(x) = Ad(W(w)) ω(x_w)`
(`coe_eq_unitaryConj_pathHolonomy_of_gaugeDirection_eq_zero`). This file proves that at the
constant curvature backgrounds `U_s` every covariantly constant gauge function of a level `i` of
the tower is the restriction to the sites of level `i` of one of the finest torus
(`exists_gaugeDirection_curvatureBackground_eq_zero_comp_levelEmbedN`), the input of the root
renormalisation of the gauge directions. The proof splits on the plaquette fluxes
`F_{μν} = s (θ(e_μ, e_ν) - θ(e_ν, e_μ))`:

* **some `F_{μν} ≠ 0`.** The plaquettes of every level are `exp (i (L²)^{K-i} F_{μν} t₀)` with
  `0 < (L²)^{K-i} |F_{μν}| ‖t₀‖ < π`; the fixed points of their adjoint action commute with `t₀`
  (`commute_of_unitaryConj_expUnitary_eq`: `t₀` is a multiple of the argument of the plaquette, by
  the continuous functional calculus), so the covariantly constant gauge functions of every level
  are the constants commuting with `t₀` (`eq_and_commute_of_gaugeDirection_lineField_eq_zero`).
  The lift is the same constant.
* **all `F_{μν} = 0`.** Then `s θ` is symmetric and `U_s` is flat with a twist: it is the gauge
  transform of the constant field `Λ_μ = s c_μ + (M - 1) s θ(e_μ, e_μ) / 2` by
  `exp (i G t₀)`, `G` quadratic on the fundamental domain
  (`curvatureBackground_eq_gaugeTransform_of_symm`); the averaged fields of a constant field are
  the constant fields `L^{K-i} Λ`, so the Polyakov loops `exp (i M_i L^{K-i} Λ_μ t₀)` of every level
  are those of the finest torus, and a covariantly constant gauge function of level `i` lifts one
  block at a time (`exists_gaugeDirection_lineField_const_eq_zero_comp_torusBlockCenter`).
-/

@[expose] public section

open Complex Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### Fixed points of the adjoint action and covariant constancy -/

section Fixed

/-- Conjugation by a unitary commuting with `a` fixes `a`. -/
theorem unitaryConj_eq_of_commute {u : unitary A} {a : A} (h : Commute (u : A) a) :
    unitaryConj u a = a := by
  rw [unitaryConj_apply, h.eq, mul_assoc, Unitary.mul_star_self_of_mem u.2, mul_one]

/-- An element commuting with `t₀` commutes with `exp (i r t₀)`. -/
theorem commute_coe_expUnitary_smul {t₀ : selfAdjoint A} {a : A} (h : Commute (t₀ : A) a)
    (r : ℝ) : Commute ((selfAdjoint.expUnitary (r • t₀) : unitary A) : A) a := by
  rw [selfAdjoint.expUnitary_coe]
  exact (((h.smul_left r).smul_left I)).exp_left

/-- **The fixed points of the adjoint action of `exp (i x)` commute with `x`** when `‖x‖ < π`:
`x` is the argument of `exp (i x)` (`argSelfAdjoint_expUnitary`, the continuous functional
calculus), and a self-adjoint element commuting with a unitary commutes with its star. -/
theorem commute_of_unitaryConj_expUnitary_eq {x : selfAdjoint A} (hx : ‖x‖ < Real.pi) {a : A}
    (ha : IsSelfAdjoint a) (h : unitaryConj (selfAdjoint.expUnitary x) a = a) :
    Commute (x : A) a := by
  set u := selfAdjoint.expUnitary x
  have hu : Commute (u : A) a := by
    have h' := congrArg (· * (u : A)) h
    simp only [unitaryConj_apply, mul_assoc, Unitary.star_mul_self_of_mem u.2, mul_one] at h'
    exact h'
  have hu' : Commute (star (u : A)) a := by
    have h' := hu.star_star
    rwa [ha.star_eq] at h'
  rw [← argSelfAdjoint_expUnitary hx, Unitary.argSelfAdjoint_coe]
  exact hu.cfc hu' _

/-- **A covariantly constant gauge function is transported along every path**:
`D(W) ω = 0` gives `ω(x) = Ad(W(w)) ω(x_w)`. -/
theorem coe_eq_unitaryConj_pathHolonomy_of_gaugeDirection_eq_zero {X : Type*} [AddGroup X]
    (e : ι → X) {W : LatticeLink X ι → unitary A} {ω : X → selfAdjoint A}
    (hω : gaugeDirection e W ω = 0) (x : X) (w : List (ι × Bool)) :
    (ω x : A) = unitaryConj (pathHolonomy e W x w) (ω (pathEnd e x w)) := by
  have h := pathHolonomyDeriv_gaugeDirection e W ω x w
  have h0 : pathHolonomyDeriv W e 0 x w = 0 := by
    simpa using pathHolonomyDeriv_smul e W 0 0 x w
  rw [hω, h0] at h
  exact (sub_eq_zero.1 h.symm)

/-- A function on the torus invariant under the unit steps is constant. -/
theorem eq_apply_zero_of_forall_add_single [Finite ι] [DecidableEq ι] {M : ℕ} [NeZero M]
    {β : Type*} {f : (ι → ZMod M) → β} (h : ∀ x μ, f (x + Pi.single μ 1) = f x)
    (x : ι → ZMod M) : f x = f 0 := by
  have := Fintype.ofFinite ι
  have hn (y : ι → ZMod M) (μ : ι) (n : ℕ) : f (y + n • Pi.single μ 1) = f y := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, ← add_assoc, h, ih]
  have hs (s : Finset ι) : f (∑ μ ∈ s, (x μ).val • (Pi.single μ 1 : ι → ZMod M)) = f 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [sum_insert ha, add_comm, hn, ih]
  have hx : x = ∑ μ, (x μ).val • (Pi.single μ 1 : ι → ZMod M) := by
    funext ν
    rw [Finset.sum_apply, Finset.sum_eq_single ν
      (fun μ _ hμ ↦ by rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hμ), smul_zero])
      (fun h ↦ absurd (mem_univ ν) h), Pi.smul_apply, Pi.single_eq_same, nsmul_one,
      ZMod.natCast_zmod_val]
  rw [hx]
  exact hs univ

variable [Finite ι] [LinearOrder ι]

/-- **At a field along `t₀` with a plaquette `exp (i φ t₀)`, `φ ≠ 0`, `‖φ t₀‖ < π`, at every site,
the covariantly constant gauge functions are the constants commuting with `t₀`.** -/
theorem eq_and_commute_of_gaugeDirection_lineField_eq_zero {M : ℕ} [NeZero M]
    (t₀ : selfAdjoint A) (T : LatticeLink (ι → ZMod M) ι → ℝ) {φ : ℝ} (hφ : φ ≠ 0)
    (hφπ : ‖φ • t₀‖ < Real.pi)
    (hpl : ∀ x : ι → ZMod M, ∃ p : LatticePlaquette (ι → ZMod M) ι, p.site = x ∧
      plaquetteHolonomy (Pi.single · 1) (lineField t₀ T) p =
        selfAdjoint.expUnitary (φ • t₀))
    {ω : (ι → ZMod M) → selfAdjoint A}
    (hω : gaugeDirection (Pi.single · 1) (lineField t₀ T) ω = 0) (x : ι → ZMod M) :
    ω x = ω 0 ∧ Commute (t₀ : A) (ω x) := by
  have hcomm (y : ι → ZMod M) : Commute (t₀ : A) (ω y) := by
    obtain ⟨p, rfl, hp⟩ := hpl y
    have h := coe_eq_unitaryConj_pathHolonomy_of_gaugeDirection_eq_zero _ hω p.site
      (plaquetteWord p)
    rw [← plaquetteHolonomy_eq_pathHolonomy, hp, plaquetteWord, pathEnd_square] at h
    have hc := commute_of_unitaryConj_expUnitary_eq hφπ (ω p.site).2 h.symm
    have e : (t₀ : A) = φ⁻¹ • ((φ • t₀ : selfAdjoint A) : A) := by
      rw [selfAdjoint.val_smul, smul_smul, inv_mul_cancel₀ hφ, one_smul]
    rw [e]
    exact hc.smul_left _
  refine ⟨eq_apply_zero_of_forall_add_single (fun y μ ↦ ?_) x, hcomm x⟩
  have h := coe_eq_unitaryConj_pathHolonomy_of_gaugeDirection_eq_zero _ hω y [(μ, true)]
  rw [pathHolonomy_singleton, pathEnd_cons, pathEnd_nil] at h
  have hs : stepTarget (Pi.single · 1) y (μ, true) = y + Pi.single μ 1 := rfl
  rw [hs] at h
  refine Subtype.ext (h.trans ?_).symm
  exact unitaryConj_eq_of_commute (commute_coe_expUnitary_smul (hcomm _) _)

end Fixed

/-! ### Flat backgrounds: the gauge to a constant field -/

section Flat

variable [DecidableEq ι]

/-- **The wrap of a link is `0` or `M e_μ`.** -/
theorem exists_torusWrap_eq_smul_single {M : ℕ} [NeZero M] (l : LatticeLink (ι → ZMod M) ι) :
    ∃ m : ℤ, m * (m - M) = 0 ∧ torusWrap l = m • Pi.single l.dir 1 := by
  have h1 : (1 : ZMod M).val = 1 % M := ZMod.val_one_eq_one_mod M
  have hstep (y : ZMod M) : (y + 1).val = (y.val + 1) % M := by
    rw [ZMod.val_add, h1, Nat.add_mod_mod]
  have hoff (a : ι) (ha : a ≠ l.dir) : torusWrap l a = 0 := by
    simp only [torusWrap, LatticeLink.target, ZMod.torusLift_apply, Pi.add_apply, Pi.sub_apply,
      Pi.single_eq_of_ne ha, add_zero, sub_self]
  have hval := (l.site l.dir).val_lt
  have hdir : torusWrap l l.dir = (l.site l.dir).val + 1 - (((l.site l.dir).val + 1) % M : ℕ) := by
    simp only [torusWrap, LatticeLink.target, ZMod.torusLift_apply, Pi.add_apply, Pi.sub_apply,
      Pi.single_eq_same, hstep]
  by_cases h : (l.site l.dir).val + 1 < M
  · refine ⟨0, by ring, funext fun a ↦ ?_⟩
    by_cases ha : a = l.dir
    · subst ha
      rw [hdir, Nat.mod_eq_of_lt h, Pi.smul_apply, zero_smul]
      push_cast
      ring
    · rw [hoff a ha, Pi.smul_apply, Pi.single_eq_of_ne ha, smul_zero]
  · have hv : (l.site l.dir).val + 1 = M := by omega
    refine ⟨M, by ring, funext fun a ↦ ?_⟩
    by_cases ha : a = l.dir
    · subst ha
      rw [hdir, hv, Nat.mod_self, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      push_cast
      omega
    · rw [hoff a ha, Pi.smul_apply, Pi.single_eq_of_ne ha, smul_zero]

variable [Fintype ι]

variable (M : ℕ) in
/-- **The quadratic phase of a symmetric flux on the torus**: `χ(x) = S(x̃, x̃)/2 -
(M/2) ∑_ν x̃_ν S(e_ν, e_ν)`, `x̃` the lift of `x` to the fundamental domain `[0, M)^ι`. -/
noncomputable def torusSymmPhase (S : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (x : ι → ZMod M) : ℝ :=
  S (ZMod.torusLift x) (ZMod.torusLift x) / 2 -
    (M : ℝ) / 2 * ∑ ν, (ZMod.torusLift x ν : ℝ) * S (Pi.single ν 1) (Pi.single ν 1)

/-- **A symmetric constant curvature field on the torus is a constant field plus a gradient**: for
`S` symmetric, `T_{S,c,0}(l) = Λ_μ + χ(x') - χ(x)`, `χ = torusSymmPhase M S`, with the constant
`Λ_μ = c_μ + (M - 1) S(e_μ, e_μ)/2` (the Polyakov loop along `μ` is `exp (i M Λ_μ t₀)`). -/
theorem torusCurvatureField_of_symm {M : ℕ} [NeZero M] (S : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (hS : ∀ v w, S v w = S w v) (c : ι → ℝ) :
    torusCurvatureField M S c 0 = (fun l ↦ c l.dir +
        ((M : ℝ) - 1) / 2 * S (Pi.single l.dir 1) (Pi.single l.dir 1)) +
      Abelian.gradient (Pi.single · 1) (torusSymmPhase M S) := by
  funext l
  obtain ⟨m, hm, hw⟩ := exists_torusWrap_eq_smul_single l
  set y := ZMod.torusLift (l.target (Pi.single · 1)) with hy
  have hx : ZMod.torusLift l.site = y + (m - 1) • Pi.single l.dir 1 := by
    have h : ZMod.torusLift l.site + Pi.single l.dir 1 - y = m • Pi.single l.dir 1 := hw
    calc ZMod.torusLift l.site = (ZMod.torusLift l.site + Pi.single l.dir 1 - y) + y -
          Pi.single l.dir 1 := by abel
      _ = y + (m - 1) • Pi.single l.dir 1 := by rw [h, sub_smul, one_smul]; abel
  have hsum : ∑ ν, (((y + (m - 1) • Pi.single l.dir 1 : ι → ℤ) ν : ℤ) : ℝ) *
      S (Pi.single ν 1) (Pi.single ν 1) = ∑ ν, (y ν : ℝ) * S (Pi.single ν 1) (Pi.single ν 1) +
        ((m : ℝ) - 1) * S (Pi.single l.dir 1) (Pi.single l.dir 1) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, add_mul,
      sum_add_distrib]
    congr 1
    rw [sum_eq_single l.dir (fun ν _ hν ↦ by rw [Pi.single_eq_of_ne hν]; simp)
      (fun h ↦ absurd (mem_univ _) h)]
    simp
  have hm' : (m : ℝ) * (m - M) = 0 := by exact_mod_cast hm
  simp only [torusCurvatureField, Pi.add_apply, Abelian.gradient_apply, torusSymmPhase, ← hy, hw,
    AddMonoidHom.zero_apply, add_zero]
  rw [hx, hsum]
  simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.zsmul_apply]
  simp only [zsmul_eq_mul]
  rw [hS (Pi.single l.dir 1) y]
  push_cast
  linear_combination (S (Pi.single l.dir 1) (Pi.single l.dir 1) / 2) * hm'

/-- `exp (i r t₀)⁻¹ = exp (-i r t₀)`. -/
theorem expUnitary_smul_inv (t₀ : selfAdjoint A) (r : ℝ) :
    (selfAdjoint.expUnitary (r • t₀))⁻¹ = selfAdjoint.expUnitary ((-r) • t₀) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← expUnitary_smul_add, add_neg_cancel, zero_smul, selfAdjoint.expUnitary_zero]

/-- **A symmetric constant curvature background is a gauge transform of a constant field**:
`exp (i T_{S,c,0} t₀) = g · exp (i Λ t₀)`, `g = exp (-i χ t₀)`, `χ = torusSymmPhase M S` and
`Λ_μ = c_μ + (M - 1) S(e_μ, e_μ)/2` (`torusCurvatureField_of_symm`). -/
theorem lineField_torusCurvatureField_of_symm {M : ℕ} [NeZero M] (t₀ : selfAdjoint A)
    (S : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (hS : ∀ v w, S v w = S w v) (c : ι → ℝ) :
    lineField t₀ (torusCurvatureField M S c 0) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun x ↦ selfAdjoint.expUnitary ((-torusSymmPhase M S x) • t₀))
        (lineField t₀ fun l ↦ c l.dir +
          ((M : ℝ) - 1) / 2 * S (Pi.single l.dir 1) (Pi.single l.dir 1)) := by
  funext l
  rw [gaugeTransform_apply, torusCurvatureField_of_symm S hS c, expUnitary_smul_inv, neg_neg]
  simp only [lineField, Pi.add_apply, Abelian.gradient_apply]
  rw [← expUnitary_smul_add, ← expUnitary_smul_add]
  congr 2
  ring

end Flat

/-! ### The tower of a constant field and the lift of its covariantly constant gauge functions -/

section Constant

variable [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
/-- The constant field on the torus is the constant curvature field with no flux. -/
theorem torusCurvatureField_zero_zero {M : ℕ} (a : ι → ℝ) :
    torusCurvatureField M 0 a 0 = fun l : LatticeLink (ι → ZMod M) ι ↦ a l.dir := by
  funext l
  simp [torusCurvatureField]

/-- **The twists of the tower of a constant field** are `L^d a`. -/
theorem towerTwist_zero (L : ℕ) (a : ι → ℝ) (d : ℕ) :
    towerTwist L 0 a d = ((L : ℝ) ^ d) • a := by
  induction d with
  | zero => simp [towerTwist]
  | succ d ih =>
    have hlin : linearCurvatureField (0 : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (((L : ℝ) ^ d) • a) =
        Abelian.gradient (Pi.single · 1) fun y : ι → ℤ ↦ ∑ ν, (y ν : ℝ) * ((L : ℝ) ^ d * a ν) := by
      funext l
      simp only [linearCurvatureField, AddMonoidHom.zero_apply, zero_add, Pi.smul_apply,
        smul_eq_mul, Abelian.gradient_apply, LatticeLink.target, Pi.add_apply, Int.cast_add,
        add_mul, sum_add_distrib, add_sub_cancel_left]
      rw [sum_eq_single l.dir (fun ν _ hν ↦ by rw [Pi.single_eq_of_ne hν]; simp)
        (fun h ↦ absurd (mem_univ _) h)]
      simp
    funext μ
    rw [towerTwist, ih, smul_zero, blockTwist, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply,
      zero_add, hlin, Abelian.blockAverage_gradient, zero_add]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, nsmul_eq_mul, Int.cast_natCast,
      mul_ite, mul_one, mul_zero, Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, sum_ite_eq',
      mem_univ, ite_true, pow_succ, Pi.zero_apply, sum_const_zero, sub_zero]
    ring

omit [Fintype ι] [LinearOrder ι] in
/-- The seam phases of the tower of a field with no flux and no seam phase vanish. -/
theorem towerSeam_zero (L : ℕ) (d : ℕ) :
    towerSeam L (0 : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) 0 d = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [towerSeam, ih, smul_zero]
    ext v
    simp [blockSeam_apply]

/-- **The averaged fields of a constant field** `exp (i a t₀)` are the constant fields
`exp (i L^{K-i} a t₀)`. -/
theorem levelFieldN_lineField_const {L N K : ℕ} [NeZero L] [NeZero N] (t₀ : selfAdjoint A)
    (a : ι → ℝ) {i : ℕ} (hi : i ≤ K) :
    levelFieldN A L N K (lineField t₀ fun l ↦ a l.dir) i =
      lineField t₀ fun l ↦ (L : ℝ) ^ (K - i) * a l.dir := by
  have hq : IsFluxQuantizedAlong (towerSize L N K) (0 : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) t₀ :=
    fun v w ↦ by simp
  have hsmall : ∀ d < K, ∀ μ, ∀ t ∈ loopIndex L,
      ‖loopFlux L (((L : ℝ) ^ 2) ^ d • (0 : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)) μ t • t₀‖ <
        Real.pi := fun d _ μ t _ ↦ by
    rw [smul_zero, show (0 : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) = (0 : ℝ) • 0 from (zero_smul _ _).symm,
      loopFlux_smul, zero_mul, zero_smul, norm_zero]
    exact Real.pi_pos
  rw [← torusCurvatureField_zero_zero, levelFieldN_lineField_torusCurvatureField hq hsmall a 0 hi,
    smul_zero, towerTwist_zero, towerSeam_zero, torusCurvatureField_zero_zero]
  rfl

omit [Fintype ι] in
/-- **One block at a time: the covariantly constant gauge functions of the averaged constant field
lift.** On `(ℤ/LM)^ι`, if `D(exp (i L a t₀)) ω_c = 0` on `(ℤ/M)^ι`, then
`ω(c(z) + o) = Ad(exp (-i ⟨o, a⟩ t₀)) ω_c(z)` (`o` the offset of the site in its block) is
covariantly constant for `exp (i a t₀)` and equals `ω_c` at the block centres: inside a block the
phase follows the field, and across the top of a block `exp (i L a_μ t₀)` is the coarse link. -/
theorem exists_gaugeDirection_lineField_const_eq_zero_comp_torusBlockCenter [Finite ι] {L M : ℕ}
    [NeZero L] [NeZero M] (t₀ : selfAdjoint A) (a : ι → ℝ)
    {ωc : (ι → ZMod M) → selfAdjoint A}
    (hωc : gaugeDirection (Pi.single · 1) (lineField t₀ fun l ↦ (L : ℝ) * a l.dir) ωc = 0) :
    ∃ ω : (ι → ZMod (L * M)) → selfAdjoint A,
      gaugeDirection (Pi.single · 1) (lineField t₀ fun l ↦ a l.dir) ω = 0 ∧
        ω ∘ torusBlockCenter L M = ωc := by
  have := Fintype.ofFinite ι
  set p : (ι → ℤ) → ℝ := fun o ↦ ∑ ν, (o ν : ℝ) * a ν with hp
  have hpk (o : ι → ℤ) (μ : ι) (k : ℤ) : p (o + k • Pi.single μ 1) = p o + k * a μ := by
    simp only [hp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, add_mul,
      sum_add_distrib]
    congr 1
    rw [sum_eq_single μ (fun ν _ hν ↦ by rw [Pi.single_eq_of_ne hν]; simp)
      (fun h ↦ absurd (mem_univ _) h)]
    simp
  have had (r r' : ℝ) (y : A) : unitaryConj (selfAdjoint.expUnitary (r • t₀))
      (unitaryConj (selfAdjoint.expUnitary (r' • t₀)) y) =
        unitaryConj (selfAdjoint.expUnitary ((r + r') • t₀)) y := by
    rw [← unitaryConj_mul_apply, ← expUnitary_smul_add]
  let ω : (ι → ZMod (L * M)) → selfAdjoint A := fun x ↦
    ⟨unitaryConj (selfAdjoint.expUnitary ((-p (torusBlockOffset L M x)) • t₀))
      (ωc (torusBlockIndex L M x)), isSelfAdjoint_unitaryConj _ (ωc _).2⟩
  have hchart (z : ι → ZMod M) {o : ι → ℤ} (ho : o ∈ blockOffsets L) :
      (ω (torusBlockCenter L M z + fun ν ↦ (o ν : ZMod (L * M))) : A) =
        unitaryConj (selfAdjoint.expUnitary ((-p o) • t₀)) (ωc z) := by
    obtain ⟨h₁, h₂⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add z
      (mem_blockOffsets.1 ho)
    simp only [ω, h₁, h₂]
  refine ⟨ω, funext fun l ↦ Subtype.ext ?_, funext fun z ↦ Subtype.ext ?_⟩
  · obtain ⟨x, μ⟩ := l
    change _ = ((0 : selfAdjoint A) : A)
    rw [ZeroMemClass.coe_zero, coe_gaugeDirection_apply, ← unitaryConj_apply, sub_eq_zero]
    change (ω x : A) = unitaryConj (selfAdjoint.expUnitary (a μ • t₀)) (ω (x + Pi.single μ 1))
    set z := torusBlockIndex L M x
    set o := torusBlockOffset L M x
    have ho : o ∈ blockOffsets L := torusBlockOffset_mem_blockOffsets x
    have hx : x = torusBlockCenter L M z + fun ν ↦ (o ν : ZMod (L * M)) :=
      (torusBlockCenter_torusBlockIndex_add_torusBlockOffset x).symm
    have hcast (k : ℤ) : (fun ν ↦ (((o + k • Pi.single μ 1 : ι → ℤ) ν : ℤ) : ZMod (L * M))) =
        (fun ν ↦ (o ν : ZMod (L * M))) + (k : ZMod (L * M)) • Pi.single μ 1 := by
      funext ν
      by_cases h : ν = μ
      · subst h
        simp
      · simp [Pi.single_eq_of_ne h]
    have hωx : (ω x : A) = unitaryConj (selfAdjoint.expUnitary ((-p o) • t₀)) (ωc z) := by
      conv_lhs => rw [hx]
      exact hchart z ho
    rw [hωx]
    by_cases htop : o + (1 : ℤ) • Pi.single μ 1 ∈ blockOffsets L
    · have e : x + Pi.single μ 1 = torusBlockCenter L M z +
          fun ν ↦ (((o + (1 : ℤ) • Pi.single μ 1 : ι → ℤ) ν : ℤ) : ZMod (L * M)) := by
        conv_lhs => rw [hx]
        rw [hcast, Int.cast_one, one_smul, add_assoc]
      rw [e, hchart z htop, had, hpk]
      congr 3
      push_cast
      ring_nf
    · have hμ : o μ + 1 = (L : ℤ) - (L / 2 : ℕ) := by
        have ho' := mem_blockOffsets.1 ho
        by_contra hne
        refine htop (mem_blockOffsets.2 fun ν ↦ ?_)
        by_cases hν : ν = μ
        · subst hν
          simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          have := ho' ν
          omega
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hν, smul_zero, add_zero]
          exact ho' ν
      have ho₁ : o + ((1 : ℤ) - L) • Pi.single μ 1 ∈ blockOffsets L := by
        have ho' := mem_blockOffsets.1 ho
        refine mem_blockOffsets.2 fun ν ↦ ?_
        by_cases hν : ν = μ
        · subst hν
          simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
          have := ho' ν
          have hL := NeZero.pos L
          omega
        · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hν, smul_zero, add_zero]
          exact ho' ν
      have e : x + Pi.single μ 1 = torusBlockCenter L M (z + Pi.single μ 1) +
          fun ν ↦ (((o + ((1 : ℤ) - L) • Pi.single μ 1 : ι → ℤ) ν : ℤ) : ZMod (L * M)) := by
        conv_lhs => rw [hx]
        rw [hcast, torusBlockCenter_add_single, Int.cast_sub, Int.cast_one, Int.cast_natCast,
          sub_smul, one_smul, ← Nat.cast_smul_eq_nsmul (ZMod (L * M))]
        abel
      have hc : (ωc z : A) = unitaryConj (selfAdjoint.expUnitary (((L : ℝ) * a μ) • t₀))
          (ωc (z + Pi.single μ 1)) := by
        have h := congrArg (fun f ↦ (f ⟨z, μ⟩ : A)) hωc
        simp only [coe_gaugeDirection_apply, Pi.zero_apply, ZeroMemClass.coe_zero,
          sub_eq_zero] at h
        rw [h, unitaryConj_apply]
        rfl
      rw [e, hchart _ ho₁, had, hpk, hc, had]
      congr 3
      push_cast
      ring_nf
  · change (ω (torusBlockCenter L M z) : A) = ωc z
    simp only [ω, torusBlockOffset_torusBlockCenter, torusBlockIndex_torusBlockCenter]
    have h0 : p 0 = 0 := by simp [hp]
    rw [h0, neg_zero, zero_smul, selfAdjoint.expUnitary_zero, unitaryConj_apply]
    simp

omit [Fintype ι] in
/-- **The covariantly constant gauge functions of every level of a constant field lift to the
finest torus**: if `D(exp (i L^{K-i} a t₀)) ω_c = 0` on the torus of level `i`, there is `ω` with
`D(exp (i a t₀)) ω = 0` and `ω ∘ ρ_i = ω_c` (one block at a time,
`exists_gaugeDirection_lineField_const_eq_zero_comp_torusBlockCenter`). -/
theorem exists_gaugeDirection_lineField_const_eq_zero_comp_levelEmbedN [Finite ι] {L N K : ℕ}
    [NeZero L] [NeZero N] (t₀ : selfAdjoint A) (a : ι → ℝ) {i : ℕ} (hi : i ≤ K)
    {ωc : (ι → ZMod (towerSize L N i)) → selfAdjoint A}
    (hωc : gaugeDirection (Pi.single · 1)
      (lineField t₀ fun l ↦ (L : ℝ) ^ (K - i) * a l.dir) ωc = 0) :
    ∃ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
      gaugeDirection (Pi.single · 1) (lineField t₀ fun l ↦ a l.dir) ω = 0 ∧
        ω ∘ levelEmbedN L N K i = ωc := by
  have key (j : ℕ) (hj : j ≤ K) : ∀ ωc : (ι → ZMod (towerSize L N j)) → selfAdjoint A,
      gaugeDirection (Pi.single · 1) (lineField t₀ fun l ↦ (L : ℝ) ^ (K - j) * a l.dir) ωc = 0 →
      ∃ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
        gaugeDirection (Pi.single · 1) (lineField t₀ fun l ↦ a l.dir) ω = 0 ∧
          ω ∘ levelEmbedN L N K j = ωc := by
    induction hj using Nat.decreasingInduction with
    | self =>
      intro ωc hωc
      refine ⟨ωc, by simpa using hωc, ?_⟩
      rw [levelEmbedN_self_eq_id]
      rfl
    | of_succ j hj ih =>
      intro ωc hωc
      have h' : gaugeDirection (Pi.single · 1) (lineField t₀ fun l ↦
          (L : ℝ) * ((L : ℝ) ^ (K - (j + 1)) * a l.dir)) ωc = 0 := by
        have e : (fun l : LatticeLink (ι → ZMod (towerSize L N j)) ι ↦
            (L : ℝ) * ((L : ℝ) ^ (K - (j + 1)) * a l.dir)) =
              fun l ↦ (L : ℝ) ^ (K - j) * a l.dir := by
          funext l
          rw [← mul_assoc, ← pow_succ', show K - (j + 1) + 1 = K - j by omega]
        rw [e]
        exact hωc
      obtain ⟨ω', hω', hω'c⟩ :=
        exists_gaugeDirection_lineField_const_eq_zero_comp_torusBlockCenter (M := towerSize L N j)
          t₀ (fun μ ↦ (L : ℝ) ^ (K - (j + 1)) * a μ) h'
      obtain ⟨ω, hω, hωc'⟩ := ih ω' hω'
      refine ⟨ω, hω, funext fun z ↦ ?_⟩
      change ω (levelEmbedN L N K j z) = ωc z
      rw [← levelEmbedN_succ_torusBlockCenter hj]
      exact (congrFun hωc' _).trans (congrFun hω'c z)
  exact key i hi ωc hωc

omit [Fintype ι] in
/-- **A biadditive form on `ℤ^ι` symmetric on the basis is symmetric.** -/
theorem eq_swap_of_forall_single [Finite ι] (S : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (h : ∀ μ ν : ι, S (Pi.single μ 1) (Pi.single ν 1) = S (Pi.single ν 1) (Pi.single μ 1))
    (v w : ι → ℤ) : S v w = S w v := by
  have := Fintype.ofFinite ι
  have hv (x : ι → ℤ) : x = ∑ μ, x μ • (Pi.single μ 1 : ι → ℤ) := by
    funext ν
    rw [Finset.sum_apply, sum_eq_single ν
      (fun μ _ hμ ↦ by rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hμ), smul_zero])
      (fun h ↦ absurd (mem_univ ν) h), Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  have key (x y : ι → ℤ) : S x y = ∑ μ, ∑ ν, ((y μ : ℝ) * x ν) *
      S (Pi.single ν 1) (Pi.single μ 1) := by
    conv_lhs => rw [hv x, hv y]
    simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply]
    simp only [zsmul_eq_mul, mul_sum]
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
    ring
  rw [key, key, sum_comm]
  refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  rw [h]
  ring

/-- **Flat case of the lift**: for a symmetric flux `S`, every covariantly constant gauge function
of the averaged field of level `i ≤ K` of `exp (i T_{S,c,0} t₀)` is the restriction to the sites of
level `i` of one covariantly constant for `exp (i T_{S,c,0} t₀)`: gauge to the constant field
(`lineField_torusCurvatureField_of_symm`), whose tower is constant (`levelFieldN_lineField_const`),
and lift one block at a time (`exists_gaugeDirection_lineField_const_eq_zero_comp_levelEmbedN`). -/
theorem exists_gaugeDirection_eq_zero_comp_levelEmbedN_of_symm {L N K : ℕ} [NeZero L]
    [NeZero N] (t₀ : selfAdjoint A) (S : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (hS : ∀ v w, S v w = S w v)
    (c : ι → ℝ) {i : ℕ} (hi : i ≤ K) {ωc : (ι → ZMod (towerSize L N i)) → selfAdjoint A}
    (hωc : gaugeDirection (Pi.single · 1) (levelFieldN A L N K
      (lineField t₀ (torusCurvatureField (towerSize L N K) S c 0)) i) ωc = 0) :
    ∃ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
      gaugeDirection (Pi.single · 1)
        (lineField t₀ (torusCurvatureField (towerSize L N K) S c 0)) ω = 0 ∧
        ω ∘ levelEmbedN L N K i = ωc := by
  set g : (ι → ZMod (towerSize L N K)) → unitary A :=
    fun x ↦ selfAdjoint.expUnitary ((-torusSymmPhase (towerSize L N K) S x) • t₀)
  set Λ : ι → ℝ := fun μ ↦ c μ + ((towerSize L N K : ℝ) - 1) / 2 * S (Pi.single μ 1) (Pi.single μ 1)
  have hU : lineField t₀ (torusCurvatureField (towerSize L N K) S c 0) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g
        (lineField t₀ fun l ↦ Λ l.dir) :=
    lineField_torusCurvatureField_of_symm t₀ S hS c
  rw [hU, levelFieldN_gaugeTransform g _ hi, levelFieldN_lineField_const t₀ Λ hi] at hωc
  rw [hU]
  set gi := levelGaugeN A L N K g i
  let ωc' : (ι → ZMod (towerSize L N i)) → selfAdjoint A := fun z ↦
    ⟨unitaryConj (gi z)⁻¹ (ωc z), isSelfAdjoint_unitaryConj _ (ωc z).2⟩
  have hrel (z : ι → ZMod (towerSize L N i)) : (ωc z : A) = unitaryConj (gi z) (ωc' z) := by
    change (ωc z : A) = unitaryConj (gi z) (unitaryConj (gi z)⁻¹ (ωc z))
    rw [← unitaryConj_mul_apply, mul_inv_cancel, unitaryConj_apply]
    simp
  have hωc' : gaugeDirection (Pi.single · 1)
      (lineField t₀ fun l ↦ (L : ℝ) ^ (K - i) * Λ l.dir) ωc' = 0 := by
    funext l
    refine Subtype.ext ?_
    have h := coe_gaugeDirection_gaugeTransform (Pi.single · 1) gi
      (lineField t₀ fun l ↦ (L : ℝ) ^ (K - i) * Λ l.dir) hrel l
    rw [hωc] at h
    have hn := norm_unitaryConj_apply (gi l.site)
      (gaugeDirection (Pi.single · 1) (lineField t₀ fun l ↦ (L : ℝ) ^ (K - i) * Λ l.dir) ωc' l :
        A)
    rw [← h, Pi.zero_apply, ZeroMemClass.coe_zero, norm_zero] at hn
    rw [Pi.zero_apply, ZeroMemClass.coe_zero]
    exact norm_eq_zero.1 hn.symm
  obtain ⟨ω', hω', hω'c⟩ :=
    exists_gaugeDirection_lineField_const_eq_zero_comp_levelEmbedN (N := N) t₀ Λ hi hωc'
  refine ⟨fun x ↦ ⟨unitaryConj (g x) (ω' x), isSelfAdjoint_unitaryConj _ (ω' x).2⟩, ?_, ?_⟩
  · funext l
    refine Subtype.ext ?_
    rw [coe_gaugeDirection_gaugeTransform (Pi.single · 1) g _ (fun x ↦ rfl) l, hω']
    simp
  · funext z
    refine Subtype.ext ?_
    change unitaryConj (g (levelEmbedN L N K i z)) (ω' (levelEmbedN L N K i z)) = ωc z
    rw [show ω' (levelEmbedN L N K i z) = ωc' z from congrFun hω'c z,
      ← levelGaugeN_eq g hi z, hrel z]

/-- **The covariantly constant gauge functions of every level of `U_s` lift to the finest torus**:
for fluxes `s θ` quantized along `t₀` with `κ = |s| Θ ‖t₀‖ L^{2K} ≤ π / (2 (C_l + 1))`, for every
level `i ≤ K` and every `ω_c` with `D(Ū^i(U_s)) ω_c = 0` there is `ω` with `D(U_s) ω = 0` and
`ω ∘ ρ_i = ω_c`. If a plaquette flux `F_{μν} = s (θ(e_μ, e_ν) - θ(e_ν, e_μ))` is nonzero, the
plaquettes of level `i` are `exp (i (L²)^{K-i} F_{μν} t₀)` with
`0 < (L²)^{K-i} |F_{μν}| ‖t₀‖ < π`, so `ω_c` is a constant commuting with `t₀`
(`eq_and_commute_of_gaugeDirection_lineField_eq_zero`) and the lift is that constant; if all vanish,
`s θ` is symmetric and the field is flat with a twist
(`exists_gaugeDirection_eq_zero_comp_levelEmbedN_of_symm`). -/
theorem exists_gaugeDirection_curvatureBackground_eq_zero_comp_levelEmbedN {L N K : ℕ}
    [NeZero L] [NeZero N] {t₀ : selfAdjoint A} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {c : ι → ℝ}
    {s Θ : ℝ} (hq : IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀)
    (hΘ : ∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ)
    (hκπ : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ Real.pi / (2 * (loopFluxConst ι L + 1)))
    {i : ℕ} (hi : i ≤ K) {ωc : (ι → ZMod (towerSize L N i)) → selfAdjoint A}
    (hωc : gaugeDirection (Pi.single · 1)
      (levelFieldN A L N K (curvatureBackground L N K t₀ θ c s) i) ωc = 0) :
    ∃ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
      gaugeDirection (Pi.single · 1) (curvatureBackground L N K t₀ θ c s) ω = 0 ∧
        ω ∘ levelEmbedN L N K i = ωc := by
  by_cases hsym : ∀ μ ν : ι, (s • θ) (Pi.single μ 1) (Pi.single ν 1) =
      (s • θ) (Pi.single ν 1) (Pi.single μ 1)
  · exact exists_gaugeDirection_eq_zero_comp_levelEmbedN_of_symm t₀ (s • θ)
      (eq_swap_of_forall_single _ hsym) (s • c) hi hωc
  push Not at hsym
  obtain ⟨μ₀, ν₀, hne⟩ := hsym
  -- a plaquette with nonzero flux, `μ < ν`
  obtain ⟨μ, ν, hμν, hF⟩ : ∃ μ ν : ι, μ < ν ∧
      (s • θ) (Pi.single μ 1) (Pi.single ν 1) - (s • θ) (Pi.single ν 1) (Pi.single μ 1) ≠ 0 := by
    rcases lt_trichotomy μ₀ ν₀ with h | h | h
    · exact ⟨μ₀, ν₀, h, sub_ne_zero.2 hne⟩
    · subst h
      exact absurd rfl hne
    · exact ⟨ν₀, μ₀, h, sub_ne_zero.2 (Ne.symm hne)⟩
  set φ : ℝ := ((L : ℝ) ^ 2) ^ (K - i) *
    ((s • θ) (Pi.single μ 1) (Pi.single ν 1) - (s • θ) (Pi.single ν 1) (Pi.single μ 1))
  have hL0 : ((L : ℝ) ^ 2) ^ (K - i) ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L)))
  have hφ : φ ≠ 0 := mul_ne_zero hL0 hF
  have hCl0 : 0 ≤ loopFluxConst ι L := loopFluxConst_nonneg L
  have hφπ : ‖φ • t₀‖ < Real.pi := by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
    have hpow : ((L : ℝ) ^ 2) ^ (K - i) ≤ ((L : ℝ) ^ K) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm]
      exact pow_le_pow_right₀ hL1 (by omega)
    have hθ : |(s • θ) (Pi.single μ 1) (Pi.single ν 1) - (s • θ) (Pi.single ν 1) (Pi.single μ 1)|
        ≤ |s| * Θ := by
      simp only [AddMonoidHom.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (hΘ μ ν) (abs_nonneg s)
    have hb : ‖φ • t₀‖ ≤ |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((L : ℝ) ^ 2) ^ (K - i))]
      have h0 : 0 ≤ |s| * Θ := (abs_nonneg _).trans hθ
      calc ((L : ℝ) ^ 2) ^ (K - i) * |(s • θ) (Pi.single μ 1) (Pi.single ν 1) -
            (s • θ) (Pi.single ν 1) (Pi.single μ 1)| * ‖t₀‖
          ≤ ((L : ℝ) ^ K) ^ 2 * (|s| * Θ) * ‖t₀‖ := by gcongr
        _ = _ := by ring
    have hπ : Real.pi / (2 * (loopFluxConst ι L + 1)) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    linarith
  have hlev := levelFieldN_curvatureBackground (c := c) hq hΘ hκπ hi
  rw [hlev] at hωc
  have hpl (z : ι → ZMod (towerSize L N i)) : ∃ p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι,
      p.site = z ∧ plaquetteHolonomy (Pi.single · 1) (lineField t₀ (torusCurvatureField
        (towerSize L N i) (((L : ℝ) ^ 2) ^ (K - i) • (s • θ)) (towerTwist L (s • θ) (s • c) (K - i))
        (towerSeam L (s • θ) 0 (K - i)))) p = selfAdjoint.expUnitary (φ • t₀) := by
    refine ⟨⟨z, μ, ν, hμν⟩, rfl, ?_⟩
    rw [plaquetteHolonomy_lineField_torusCurvatureField (hq.level hi)]
    simp only [AddMonoidHom.smul_apply, smul_eq_mul, φ, ← mul_sub]
  have hconst := eq_and_commute_of_gaugeDirection_lineField_eq_zero t₀ _ hφ hφπ hpl hωc
  refine ⟨fun _ ↦ ωc 0, ?_, funext fun z ↦ ((hconst z).1).symm⟩
  funext l
  refine Subtype.ext ?_
  rw [coe_gaugeDirection_apply, ← unitaryConj_apply, Pi.zero_apply, ZeroMemClass.coe_zero,
    sub_eq_zero]
  exact (unitaryConj_eq_of_commute (commute_coe_expUnitary_smul (hconst 0).2 _)).symm

end Constant

end LatticeGauge
