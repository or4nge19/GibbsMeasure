/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TorusReference
public import GibbsMeasure.Model.LatticeGauge.HeatHessianUniform

/-!
# Local families on the torus: the method of images and the torus Hessian

A local family `F` (`LinkFamily`) on `ℤ^ι` defines, for every `M ≥ 1`, an operator on the torus
`(ℤ/M)^ι` at every complex link field `B` of the torus (`LinkFamily.torusOp`):
`(T_B)_{(y,i),(y',j)} = ∑_{m : y' = y - π v_m} e^{i⟨γ_m(· - y), B⟩} (M_m)_{ij}`, the chain `γ_m`
placed at `y` by the reduction `π : ℤ^ι → (ℤ/M)^ι` (`torusPush`).

* `LinkFamily.torusOp_mulVec_torusProj`, `LinkFamily.torusOp_pow_mulVec_torusProj`: **the method
  of images**: on the periodic functions `c ∘ π`, the torus operator at `B` and its powers act as
  the operator on `ℤ^ι` (`LinkFamily.siteOp`) at the periodic field `B ∘ π`.
* `LinkFamily.torusOp_pow_apply`, `LinkFamily.trace_torusOp_pow`: **the powers as sums over
  words** and **the torus trace** `Tr T_B^N = ∑_y ∑_{w : π(v_w) = 0} e^{i⟨γ_w(· - y), B⟩} tr M_w`,
  over the words closed on the torus.
* `LinkFamily.torusHessN`, `LinkFamily.hasDerivAt_deriv_trace_torusOp_pow`: **the torus Hessian
  of order `N`**, the second derivative of `Tr T_B^N` at `B = 0` in the directions `δ_b`, `δ_{b'}`
  (no constant curvature is used: the torus carries only quantised fluxes, and the Hessian is
  taken at `B = 0` in arbitrary link directions).
* `LinkFamily.torusHessN_eq_pointedTorusKernel_add_torusWindN`: **the torus Hessian is the
  torus kernel of the pointed Hessian `hessN` plus the winding words** (`v_w ∈ Mℤ^ι ∖ 0`); the
  contractible part `pointedTorusKernel M (hessN F N)` sums the pointed Hessian over the pairs of
  links of `ℤ^ι` reducing to `(b, b')` at a common site; `LinkFamily.torusWindN_eq_zero`: **the
  winding part vanishes if `N R < M`**, `R` a bound of the displacements.
-/

@[expose] public section

open Complex Finset MagneticKernel
open scoped Matrix

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}

/-! ### Links of the torus -/

/-- The reduction `ℤ^ι → (ℤ/M)^ι` of the links. -/
def linkProj (M : ℕ) (l : LatticeLink (ι → ℤ) ι) : LatticeLink (ι → ZMod M) ι :=
  ⟨torusProj M l.site, l.dir⟩

/-- The link `l` of `ℤ^ι` placed at the site `y` of the torus: `⟨π(x_l) + y, μ_l⟩`. -/
def torusLinkAt (M : ℕ) (y : ι → ZMod M) (l : LatticeLink (ι → ℤ) ι) :
    LatticeLink (ι → ZMod M) ι :=
  ⟨torusProj M l.site + y, l.dir⟩

omit [Fintype ι] [DecidableEq ι] in
theorem torusProj_add (u v : ι → ℤ) : torusProj M (u + v) = torusProj M u + torusProj M v := by
  funext μ
  simp [torusProj]

omit [Fintype ι] [DecidableEq ι] in
theorem torusProj_sub (u v : ι → ℤ) : torusProj M (u - v) = torusProj M u - torusProj M v := by
  funext μ
  simp [torusProj]

omit [Fintype ι] [DecidableEq ι] in
theorem torusProj_neg (u : ι → ℤ) : torusProj M (-u) = -torusProj M u := by
  funext μ
  simp [torusProj]

omit [Fintype ι] [DecidableEq ι] in
theorem torusProj_zero : torusProj M (0 : ι → ℤ) = 0 := by
  funext μ
  simp [torusProj]

omit [DecidableEq ι] [Fintype ι] in
theorem torusLinkAt_torusProj (u : ι → ℤ) (l : LatticeLink (ι → ℤ) ι) :
    torusLinkAt M (torusProj M u) l = linkProj M (linkTranslate u l) := by
  simp [torusLinkAt, linkProj, torusProj_add]

omit [DecidableEq ι] [Fintype ι] in
theorem torusLinkAt_linkTranslate (y : ι → ZMod M) (u : ι → ℤ) (l : LatticeLink (ι → ℤ) ι) :
    torusLinkAt M y (linkTranslate u l) = torusLinkAt M (y + torusProj M u) l := by
  simp only [torusLinkAt, linkTranslate_eq_mk, torusProj_add]
  congr 1
  abel

/-- The integer lift `y ↦ (val y_μ)_μ` of a site of the torus. -/
def torusLift (M : ℕ) (y : ι → ZMod M) : ι → ℤ := fun μ ↦ ((y μ).val : ℤ)

omit [Fintype ι] [DecidableEq ι] in
theorem torusProj_torusLift [NeZero M] (y : ι → ZMod M) : torusProj M (torusLift M y) = y := by
  funext μ
  simp [torusProj, torusLift]

omit [DecidableEq ι] in
/-- **A reduced displacement shorter than `M` vanishes**: `π u = 0` and `|u|₁ < M` force
`u = 0`. -/
theorem eq_zero_of_torusProj_eq_zero {u : ι → ℤ} (hu : torusProj M u = 0)
    (hM : oneNorm u < M) : u = 0 := by
  funext μ
  have h1 : (M : ℤ) ∣ u μ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun hu μ)
  have h2 : |((u μ : ℤ) : ℝ)| ≤ oneNorm u :=
    Finset.single_le_sum (f := fun ν ↦ |((u ν : ℤ) : ℝ)|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ μ)
  have h3 : |u μ| < (M : ℤ) := by
    have : ((|u μ| : ℤ) : ℝ) < ((M : ℤ) : ℝ) := by
      rw [Int.cast_abs]
      push_cast
      linarith
    exact_mod_cast this
  exact Int.eq_zero_of_abs_lt_dvd h1 h3

/-- The pairing of a chain of links of `ℤ^ι` placed at the site `y` of the torus with a link
field of the torus. -/
noncomputable def torusChainPair (γ : LatticeLink (ι → ℤ) ι →₀ ℝ) (y : ι → ZMod M)
    (B : LatticeLink (ι → ZMod M) ι → ℝ) : ℝ :=
  chainPair γ fun l ↦ B (torusLinkAt M y l)

omit [DecidableEq ι] [Fintype ι] in
theorem torusChainPair_torusProj (γ : LatticeLink (ι → ℤ) ι →₀ ℝ) (u : ι → ℤ)
    (B : LatticeLink (ι → ZMod M) ι → ℝ) :
    torusChainPair γ (torusProj M u) B =
      chainPair (γ.mapDomain (linkTranslate u)) (fun l ↦ B (linkProj M l)) := by
  rw [torusChainPair, chainPair_mapDomain_linkTranslate]
  simp_rw [torusLinkAt_torusProj]

/-! ### Chains placed on the torus -/

/-- **The chain `γ` of `ℤ^ι` placed at the site `y` of the torus**: its push-forward by
`l ↦ ⟨π(x_l) + y, μ_l⟩`. -/
noncomputable def torusPush (M : ℕ) (y : ι → ZMod M) (γ : LatticeLink (ι → ℤ) ι →₀ ℝ) :
    LatticeLink (ι → ZMod M) ι →₀ ℝ :=
  γ.mapDomain (torusLinkAt M y)

omit [Fintype ι] [DecidableEq ι] in
theorem torusPush_add (y : ι → ZMod M) (γ γ' : LatticeLink (ι → ℤ) ι →₀ ℝ) :
    torusPush M y (γ + γ') = torusPush M y γ + torusPush M y γ' :=
  Finsupp.mapDomain_add

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem torusPush_zero (y : ι → ZMod M) : torusPush M y (0 : LatticeLink (ι → ℤ) ι →₀ ℝ) = 0 :=
  Finsupp.mapDomain_zero

omit [DecidableEq ι] [Fintype ι] in
theorem torusPush_mapDomain_linkTranslate (y : ι → ZMod M) (u : ι → ℤ)
    (γ : LatticeLink (ι → ℤ) ι →₀ ℝ) :
    torusPush M y (γ.mapDomain (linkTranslate u)) = torusPush M (y + torusProj M u) γ := by
  rw [torusPush, torusPush, ← Finsupp.mapDomain_comp]
  congr 1
  funext l
  exact torusLinkAt_linkTranslate y u l

/-- **The value of a placed chain**: `(torusPush y γ)(b) = ∑_{l ∈ S, ⟨π x_l + y, μ_l⟩ = b} γ(l)`
for every finite `S` containing the support of `γ`. -/
theorem torusPush_apply_eq_sum {γ : LatticeLink (ι → ℤ) ι →₀ ℝ}
    {S : Finset (LatticeLink (ι → ℤ) ι)} (hS : γ.support ⊆ S) (y : ι → ZMod M)
    (b : LatticeLink (ι → ZMod M) ι) :
    torusPush M y γ b = ∑ l ∈ S, if torusLinkAt M y l = b then γ l else 0 := by
  classical
  rw [torusPush, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.single_apply]
  refine Finset.sum_subset hS fun l _ hl ↦ ?_
  rw [Finsupp.notMem_support_iff.1 hl]
  simp

/-! ### Word chains -/

namespace LinkFamily

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] (F : LinkFamily K ι n)

omit [Fintype ι] [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
/-- **The chain of a word started at `y` is the translate of the chain started at `0`.** -/
theorem wordChain_eq_mapDomain (y : ι → ℤ) {N : ℕ} (w : Fin N → K) :
    F.wordChain y w = (F.wordChain 0 w).mapDomain (linkTranslate y) := by
  induction N generalizing y with
  | zero => simp [wordChain]
  | succ N ih =>
    rw [← Fin.cons_self_tail w, wordChain_cons, wordChain_cons, ih (y - F.v (w 0)),
      ih (0 - F.v (w 0)), Finsupp.mapDomain_add, mapDomain_linkTranslate_mapDomain_linkTranslate,
      mapDomain_linkTranslate_mapDomain_linkTranslate, zero_add]
    congr 2
    abel

omit [DecidableEq ι] [DecidableEq n] [Fintype ι] [Fintype K] [Fintype n] in
theorem torusPush_wordChain_cons (y : ι → ZMod M) {N : ℕ} (m : K) (w : Fin N → K) :
    torusPush M y (F.wordChain 0 (Fin.cons m w : Fin (N + 1) → K)) =
      torusPush M y (F.γ m) + torusPush M (y - torusProj M (F.v m)) (F.wordChain 0 w) := by
  rw [wordChain_cons, torusPush_add, torusPush_mapDomain_linkTranslate, torusProj_zero, add_zero,
    F.wordChain_eq_mapDomain (0 - F.v m), torusPush_mapDomain_linkTranslate, zero_sub,
    torusProj_neg, ← sub_eq_add_neg]

omit [DecidableEq ι] [Fintype K] [Fintype n] [DecidableEq n] in
theorem oneNorm_wordSum_le {R : ℝ} (hv : ∀ m, oneNorm (F.v m) ≤ R) {N : ℕ} (w : Fin N → K) :
    oneNorm (wordSum F.v w) ≤ N * R := by
  induction N with
  | zero => simp [wordSum, oneNorm]
  | succ N ih =>
    rw [← Fin.cons_self_tail w, wordSum_cons]
    have := oneNorm_add_le (F.v (w 0)) (wordSum F.v (Fin.tail w))
    have := ih (Fin.tail w)
    have := hv (w 0)
    push_cast
    linarith

end LinkFamily

/-! ### The operator of a local family on the torus -/

section Torus

variable [NeZero M]

/-- The pairing `∑_l γ(l) B(l)` of a chain of links of the torus with a complex link field. -/
noncomputable def torusPair (γ : LatticeLink (ι → ZMod M) ι →₀ ℝ)
    (B : LatticeLink (ι → ZMod M) ι → ℂ) : ℂ :=
  ∑ l, (γ l : ℂ) * B l

theorem torusPair_add_left (γ γ' : LatticeLink (ι → ZMod M) ι →₀ ℝ)
    (B : LatticeLink (ι → ZMod M) ι → ℂ) :
    torusPair (γ + γ') B = torusPair γ B + torusPair γ' B := by
  simp only [torusPair, Finsupp.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

@[simp]
theorem torusPair_zero_left (B : LatticeLink (ι → ZMod M) ι → ℂ) :
    torusPair (0 : LatticeLink (ι → ZMod M) ι →₀ ℝ) B = 0 := by
  simp [torusPair]

@[simp]
theorem torusPair_zero_right (γ : LatticeLink (ι → ZMod M) ι →₀ ℝ) :
    torusPair γ (0 : LatticeLink (ι → ZMod M) ι → ℂ) = 0 := by
  simp [torusPair]

theorem torusPair_single_add_single (γ : LatticeLink (ι → ZMod M) ι →₀ ℝ)
    (b b' : LatticeLink (ι → ZMod M) ι) (z z' : ℂ) :
    torusPair γ (Pi.single b z + Pi.single b' z') = γ b * z + γ b' * z' := by
  simp [torusPair, Pi.single_apply, mul_add, Finset.sum_add_distrib]

/-- The pairing of a pushed-forward chain is the pairing with the pulled-back field. -/
theorem torusPair_mapDomain {L : Type*} (f : L → LatticeLink (ι → ZMod M) ι) (γ : L →₀ ℝ)
    (B : LatticeLink (ι → ZMod M) ι → ℂ) :
    torusPair (γ.mapDomain f) B = γ.sum fun l t ↦ (t : ℂ) * B (f l) := by
  classical
  rw [torusPair, ← Finsupp.sum_fintype (γ.mapDomain f) (fun l t ↦ (t : ℂ) * B l)
    (fun _ ↦ by simp), Finsupp.sum_mapDomain_index (fun _ ↦ by simp)
    (fun _ _ _ ↦ by push_cast; ring)]

/-- For a real field, the placed pairing is the pairing on `ℤ^ι` with the periodic field. -/
theorem torusPair_torusPush_ofReal (y : ι → ZMod M) (γ : LatticeLink (ι → ℤ) ι →₀ ℝ)
    (B : LatticeLink (ι → ZMod M) ι → ℝ) :
    torusPair (torusPush M y γ) (fun l ↦ (B l : ℂ)) = (torusChainPair γ y B : ℂ) := by
  rw [torusPush, torusPair_mapDomain, torusChainPair, chainPair, Finsupp.sum, Finsupp.sum,
    Complex.ofReal_sum]
  push_cast
  rfl

namespace LinkFamily

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] (F : LinkFamily K ι n)

/-- **The operator of a local family on the torus `(ℤ/M)^ι`** at the complex link field `B`:
`(T_B)_{(y,i),(y',j)} = ∑_{m : y' = y - π v_m} e^{i⟨γ_m(· - y), B⟩} (M_m)_{ij}`. -/
noncomputable def torusOp (B : LatticeLink (ι → ZMod M) ι → ℂ) :
    Matrix ((ι → ZMod M) × n) ((ι → ZMod M) × n) ℂ :=
  Matrix.of fun p p' ↦ ∑ m, if p'.1 = p.1 - torusProj M (F.v m) then
    exp (I * torusPair (torusPush M p.1 (F.γ m)) B) * F.M m p.2 p'.2 else 0

omit [Fintype n] [DecidableEq n] in
theorem torusOp_apply (B : LatticeLink (ι → ZMod M) ι → ℂ) (p p' : (ι → ZMod M) × n) :
    F.torusOp B p p' = ∑ m, if p'.1 = p.1 - torusProj M (F.v m) then
      exp (I * torusPair (torusPush M p.1 (F.γ m)) B) * F.M m p.2 p'.2 else 0 :=
  rfl

omit [DecidableEq n] in
theorem sum_prod_ite_fst {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (a : Λ) (f : Λ × n → ℂ) :
    ∑ q : Λ × n, (if q.1 = a then f q else 0) = ∑ k, f (a, k) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- **The powers of the torus operator as sums over words**:
`(T_B^N)_{(y,i),(y',j)} = ∑_{w : y' = y - π v_w} e^{i⟨γ_w(· - y), B⟩} (M_w)_{ij}`. -/
theorem torusOp_pow_apply (B : LatticeLink (ι → ZMod M) ι → ℂ) (N : ℕ)
    (p p' : (ι → ZMod M) × n) :
    (F.torusOp B ^ N) p p' = ∑ w : Fin N → K, if p'.1 = p.1 - torusProj M (wordSum F.v w) then
      exp (I * torusPair (torusPush M p.1 (F.wordChain 0 w)) B) * wordProd F.M w p.2 p'.2
      else 0 := by
  induction N generalizing p with
  | zero =>
    obtain ⟨y, i⟩ := p
    obtain ⟨y', j⟩ := p'
    rw [Fintype.sum_unique]
    simp [Matrix.one_apply, wordSum, wordChain, wordProd, torusProj_zero, eq_comm, ite_and]
  | succ N ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, F.torusOp_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [← (Fin.consEquiv fun _ : Fin (N + 1) ↦ K).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    change _ = if p'.1 = p.1 - torusProj M (wordSum F.v (Fin.cons m w : Fin (N + 1) → K)) then
      exp (I * torusPair (torusPush M p.1 (F.wordChain 0 (Fin.cons m w : Fin (N + 1) → K))) B) *
        wordProd F.M (Fin.cons m w : Fin (N + 1) → K) p.2 p'.2 else 0
    rw [F.torusPush_wordChain_cons, torusPair_add_left, wordSum_cons, torusProj_add]
    simp only [wordProd, Fin.cons_zero, Fin.tail_cons]
    have e : ∀ q : (ι → ZMod M) × n,
        (if q.1 = p.1 - torusProj M (F.v m) then
          exp (I * torusPair (torusPush M p.1 (F.γ m)) B) * F.M m p.2 q.2 else 0) *
        (if p'.1 = q.1 - torusProj M (wordSum F.v w) then
          exp (I * torusPair (torusPush M q.1 (F.wordChain 0 w)) B) * wordProd F.M w q.2 p'.2
          else 0) =
        if q.1 = p.1 - torusProj M (F.v m) then
          (exp (I * torusPair (torusPush M p.1 (F.γ m)) B) * F.M m p.2 q.2) *
          (if p'.1 = (p.1 - torusProj M (F.v m)) - torusProj M (wordSum F.v w) then
            exp (I * torusPair (torusPush M (p.1 - torusProj M (F.v m)) (F.wordChain 0 w)) B) *
              wordProd F.M w q.2 p'.2 else 0) else 0 := by
      intro q
      by_cases h1 : q.1 = p.1 - torusProj M (F.v m)
      · rw [ite_eq_left h1, ite_eq_left h1, h1]
      · rw [ite_eq_right h1, ite_eq_right h1, zero_mul]
    simp_rw [e, sum_prod_ite_fst]
    rw [sub_sub]
    split_ifs with h
    · rw [Matrix.mul_apply, Finset.mul_sum, mul_add, Complex.exp_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    · simp

/-- **The trace of the powers of the torus operator**: the sum over the sites `y` and the words
closed on the torus (`π v_w = 0`) of `e^{i⟨γ_w(· - y), B⟩} tr M_w`. -/
theorem trace_torusOp_pow (B : LatticeLink (ι → ZMod M) ι → ℂ) (N : ℕ) :
    (F.torusOp B ^ N).trace = ∑ y, ∑ w : Fin N → K, if torusProj M (wordSum F.v w) = 0 then
      exp (I * torusPair (torusPush M y (F.wordChain 0 w)) B) * (wordProd F.M w).trace
      else 0 := by
  have hc (y x : ι → ZMod M) : (y = y - x) ↔ x = 0 := by
    constructor
    · intro h
      have := congrArg (fun z ↦ y - z) h
      simpa using this.symm
    · rintro rfl
      simp
  rw [Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Matrix.diag, F.torusOp_pow_apply, hc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs
  · rw [Matrix.trace, Finset.mul_sum]
    rfl
  · simp

/-! ### The method of images -/

omit [DecidableEq n] in
/-- **The method of images**: on a periodic function `c ∘ π`, the torus operator at the field
`B` acts as the operator on `ℤ^ι` at the periodic field `B ∘ π`. -/
theorem torusOp_mulVec_torusProj (B : LatticeLink (ι → ZMod M) ι → ℝ)
    (c : (ι → ZMod M) × n → ℂ) (x : ι → ℤ) (i : n) :
    (F.torusOp (fun l ↦ (B l : ℂ)) *ᵥ c) (torusProj M x, i) =
      F.siteOp (fun l ↦ B (linkProj M l)) (fun x' j ↦ c (torusProj M x', j)) x i := by
  simp only [Matrix.mulVec, dotProduct, F.torusOp_apply, siteOp, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have e : ∀ q : (ι → ZMod M) × n,
      (if q.1 = torusProj M x - torusProj M (F.v m) then
        exp (I * torusPair (torusPush M (torusProj M x) (F.γ m)) fun l ↦ (B l : ℂ)) *
          F.M m i q.2 else 0) * c q =
      if q.1 = torusProj M (x - F.v m) then
        exp (I * torusPair (torusPush M (torusProj M x) (F.γ m)) fun l ↦ (B l : ℂ)) *
          F.M m i q.2 * c q else 0 := by
    intro q
    rw [torusProj_sub]
    split_ifs <;> simp
  simp_rw [e, sum_prod_ite_fst, torusPair_torusPush_ofReal, torusChainPair_torusProj,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **The method of images for the powers**: `(T_B^N c)(π x) = (H_{B ∘ π}^N (c ∘ π))(x)`. -/
theorem torusOp_pow_mulVec_torusProj (B : LatticeLink (ι → ZMod M) ι → ℝ) (N : ℕ)
    (c : (ι → ZMod M) × n → ℂ) (x : ι → ℤ) (i : n) :
    (F.torusOp (fun l ↦ (B l : ℂ)) ^ N *ᵥ c) (torusProj M x, i) =
      ((F.siteOp fun l ↦ B (linkProj M l))^[N] (fun x' j ↦ c (torusProj M x', j))) x i := by
  induction N generalizing x i with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, F.torusOp_mulVec_torusProj,
      Function.iterate_succ_apply']
    have e : (fun x' j ↦ (F.torusOp (fun l ↦ (B l : ℂ)) ^ N *ᵥ c) (torusProj M x', j)) =
        (F.siteOp fun l ↦ B (linkProj M l))^[N] (fun x' j ↦ c (torusProj M x', j)) :=
      funext fun x' ↦ funext fun j ↦ ih x' j
    rw [e]

/-! ### The torus Hessian -/

/-- **The torus Hessian kernel of order `N`**:
`-∑_y ∑_{w : π v_w = 0} (γ_w placed at y)(b) (γ_w placed at y)(b') tr M_w`, the second
derivative of `Tr T_B^N` at `B = 0` in the directions `δ_b`, `δ_{b'}`
(`hasDerivAt_deriv_trace_torusOp_pow`). -/
noncomputable def torusHessN (N : ℕ) (b b' : LatticeLink (ι → ZMod M) ι) : ℂ :=
  ∑ y, ∑ w : Fin N → K, if torusProj M (wordSum F.v w) = 0 then
    -((wordProd F.M w).trace * (torusPush M y (F.wordChain 0 w) b : ℂ) *
      (torusPush M y (F.wordChain 0 w) b' : ℂ)) else 0

end LinkFamily

end Torus

/-- **The second derivative of an exponential sum**:
`∂_{z'} ∂_z ∑_x e^{i(a_x z + a'_x z')} c_x |_{0} = -∑_x a_x a'_x c_x`. -/
theorem hasDerivAt_deriv_sum_cexp {α : Type*} (s : Finset α) (a a' c : α → ℂ) :
    HasDerivAt (fun z' : ℂ ↦ deriv (fun z : ℂ ↦
      ∑ x ∈ s, exp (I * (a x * z + a' x * z')) * c x) 0) (∑ x ∈ s, -(c x * a x * a' x)) 0 := by
  have hexp (p q z : ℂ) : HasDerivAt (fun z : ℂ ↦ exp (I * (p * z + q)))
      (exp (I * (p * z + q)) * (I * p)) z := by
    have h1 : HasDerivAt (fun z : ℂ ↦ p * z + q) p z := by
      simpa using ((hasDerivAt_id z).const_mul p).add_const q
    exact (h1.const_mul I).cexp
  have hin (z' : ℂ) : deriv (fun z : ℂ ↦ ∑ x ∈ s, exp (I * (a x * z + a' x * z')) * c x) 0 =
      ∑ x ∈ s, exp (I * (a' x * z')) * (I * a x) * c x := by
    refine HasDerivAt.deriv (HasDerivAt.fun_sum fun x _ ↦ ?_)
    have := (hexp (a x) (a' x * z') 0).mul_const (c x)
    simpa using this
  simp_rw [hin]
  refine HasDerivAt.fun_sum fun x _ ↦ ?_
  have := ((hexp (a' x) 0 0).mul_const (I * a x)).mul_const (c x)
  simp only [mul_zero, add_zero, Complex.exp_zero, one_mul] at this
  convert this using 1
  linear_combination (-(c x) * a x * a' x) * Complex.I_sq

section Torus

variable [NeZero M]

namespace LinkFamily

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] (F : LinkFamily K ι n)

theorem trace_torusOp_pow_single_add_single (N : ℕ) (b b' : LatticeLink (ι → ZMod M) ι)
    (z z' : ℂ) :
    (F.torusOp (Pi.single b z + Pi.single b' z') ^ N).trace =
      ∑ x : (ι → ZMod M) × (Fin N → K),
        exp (I * ((torusPush M x.1 (F.wordChain 0 x.2) b : ℂ) * z +
          (torusPush M x.1 (F.wordChain 0 x.2) b' : ℂ) * z')) *
        (if torusProj M (wordSum F.v x.2) = 0 then (wordProd F.M x.2).trace else 0) := by
  rw [trace_torusOp_pow, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  rw [torusPair_single_add_single]
  split_ifs <;> simp

/-- **The torus Hessian kernel is the second derivative of the torus trace**:
`∂_{z'} ∂_z Tr (T_{z δ_b + z' δ_{b'}}^N) |_{0} = torusHessN F N b b'`. -/
theorem hasDerivAt_deriv_trace_torusOp_pow (N : ℕ) (b b' : LatticeLink (ι → ZMod M) ι) :
    HasDerivAt (fun z' : ℂ ↦ deriv (fun z : ℂ ↦
      (F.torusOp (Pi.single b z + Pi.single b' z') ^ N).trace) 0) (F.torusHessN N b b') 0 := by
  simp_rw [trace_torusOp_pow_single_add_single]
  convert hasDerivAt_deriv_sum_cexp Finset.univ
    (fun x : (ι → ZMod M) × (Fin N → K) ↦ (torusPush M x.1 (F.wordChain 0 x.2) b : ℂ))
    (fun x ↦ (torusPush M x.1 (F.wordChain 0 x.2) b' : ℂ))
    (fun x ↦ if torusProj M (wordSum F.v x.2) = 0 then (wordProd F.M x.2).trace else 0) using 1
  rw [torusHessN, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs <;> simp

/-! ### Contractible and winding words -/

/-- **The winding part of the torus Hessian**: the words closed on the torus but not on `ℤ^ι`,
`v_w ∈ Mℤ^ι ∖ 0`. -/
noncomputable def torusWindN (N : ℕ) (b b' : LatticeLink (ι → ZMod M) ι) : ℂ :=
  ∑ y, ∑ w : Fin N → K, if torusProj M (wordSum F.v w) = 0 ∧ wordSum F.v w ≠ 0 then
    -((wordProd F.M w).trace * (torusPush M y (F.wordChain 0 w) b : ℂ) *
      (torusPush M y (F.wordChain 0 w) b' : ℂ)) else 0

/-- **The winding part vanishes for short words**: if every displacement has `ℓ¹` norm at most
`R` and `N R < M`, no word of length `N` winds around the torus. -/
theorem torusWindN_eq_zero {R : ℝ} (hv : ∀ m, oneNorm (F.v m) ≤ R) {N : ℕ} (hN : N * R < M)
    (b b' : LatticeLink (ι → ZMod M) ι) : F.torusWindN N b b' = 0 := by
  refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
  refine ite_eq_right fun ⟨h1, h2⟩ ↦
    h2 (eq_zero_of_torusProj_eq_zero h1 ((F.oneNorm_wordSum_le hv w).trans_lt hN))

/-- The support of the chains of the words of length `N`. -/
noncomputable def wordSupport (N : ℕ) : Finset (LatticeLink (ι → ℤ) ι) :=
  Finset.univ.biUnion fun w : Fin N → K ↦ (F.wordChain 0 w).support

omit [Fintype n] [DecidableEq n] in
theorem support_wordChain_subset {N : ℕ} (w : Fin N → K) :
    (F.wordChain 0 w).support ⊆ F.wordSupport N :=
  fun _ hl ↦ Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, hl⟩

theorem hessN_eq_zero_of_notMem {N : ℕ} {l l' : LatticeLink (ι → ℤ) ι}
    (h : l ∉ F.wordSupport N ∨ l' ∉ F.wordSupport N) : F.hessN N l l' = 0 := by
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  split_ifs
  · rcases h with h | h
    · rw [Finsupp.notMem_support_iff.1 fun hl ↦ h (F.support_wordChain_subset w hl)]
      simp
    · rw [Finsupp.notMem_support_iff.1 fun hl ↦ h (F.support_wordChain_subset w hl)]
      simp
  · rfl

open Classical in
/-- **The pointed Hessian kernel of the words with displacement in `S`**:
`-∑_{w : v_w ∈ S} γ_w(b) γ_w(b') tr M_w`; `S = {0}` is `hessN` (`hessNWith_singleton_zero`), the
words winding around the torus are `S = Mℤ^ι ∖ 0` (`torusWindN_eq_pointedTorusKernel`). -/
noncomputable def hessNWith (S : Set (ι → ℤ)) (N : ℕ) (b b' : LatticeLink (ι → ℤ) ι) : ℂ :=
  ∑ w : Fin N → K, if wordSum F.v w ∈ S then
    -((wordProd F.M w).trace * (F.wordChain 0 w b : ℂ) * (F.wordChain 0 w b' : ℂ)) else 0

omit [DecidableEq ι] in
theorem hessNWith_singleton_zero (N : ℕ) : F.hessNWith {0} N = F.hessN N := by
  funext b b'
  simp [hessNWith, hessN]

theorem hessNWith_eq_zero_of_notMem (S : Set (ι → ℤ)) {N : ℕ} {l l' : LatticeLink (ι → ℤ) ι}
    (h : l ∉ F.wordSupport N ∨ l' ∉ F.wordSupport N) : F.hessNWith S N l l' = 0 := by
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  split_ifs
  · rcases h with h | h
    · rw [Finsupp.notMem_support_iff.1 fun hl ↦ h (F.support_wordChain_subset w hl)]
      simp
    · rw [Finsupp.notMem_support_iff.1 fun hl ↦ h (F.support_wordChain_subset w hl)]
      simp
  · rfl

end LinkFamily

/-! ### The torus kernel of a pointed kernel -/

/-- Two links `l`, `l'` of `ℤ^ι` reduce to the links `b`, `b'` of the torus at a common site:
same directions and `π(x_{l'} - x_l) = x_{b'} - x_b`. -/
def TorusPair (M : ℕ) (b b' : LatticeLink (ι → ZMod M) ι)
    (p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) : Prop :=
  p.1.dir = b.dir ∧ p.2.dir = b'.dir ∧ torusProj M (p.2.site - p.1.site) = b'.site - b.site

instance (b b' : LatticeLink (ι → ZMod M) ι) (p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) :
    Decidable (TorusPair M b b' p) := by
  unfold TorusPair
  infer_instance

/-- **The torus kernel of a pointed kernel** `K` on the links of `ℤ^ι`: the sum of `K(l, l')`
over the pairs of links reducing to `(b, b')` at a common site of the torus — the Hessian of the
sum over the torus of the translates of the pointed functional. -/
noncomputable def pointedTorusKernel (M : ℕ) (K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℂ)
    (b b' : LatticeLink (ι → ZMod M) ι) : ℂ :=
  ∑' p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι,
    if TorusPair M b b' p then K p.1 p.2 else 0

/-- **A common site exists for exactly the torus pairs**: the number of `y` with
`⟨π x_l + y, μ_l⟩ = b` and `⟨π x_{l'} + y, μ_{l'}⟩ = b'` is `1` on the torus pairs, `0` else. -/
theorem sum_ite_torusLinkAt (b b' : LatticeLink (ι → ZMod M) ι)
    (l l' : LatticeLink (ι → ℤ) ι) (f : ℂ) :
    ∑ y : ι → ZMod M, (if torusLinkAt M y l = b ∧ torusLinkAt M y l' = b' then f else 0) =
      if TorusPair M b b' (l, l') then f else 0 := by
  have hl (y : ι → ZMod M) : torusLinkAt M y l = b ↔
      y = b.site - torusProj M l.site ∧ l.dir = b.dir := by
    obtain ⟨xb, μb⟩ := b
    simp only [torusLinkAt, LatticeLink.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [← h1]; abel, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1]; abel, h2⟩
  simp_rw [hl, and_assoc]
  rw [Finset.sum_eq_single (b.site - torusProj M l.site)]
  · have e : (torusLinkAt M (b.site - torusProj M l.site) l' = b') ↔
        (l'.dir = b'.dir ∧ torusProj M (l'.site - l.site) = b'.site - b.site) := by
      obtain ⟨xb', μb'⟩ := b'
      simp only [torusLinkAt, LatticeLink.mk.injEq, torusProj_sub]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, by rw [← h1]; abel⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        rw [show torusProj M l'.site = xb' - b.site + torusProj M l.site by rw [← h2]; abel]
        abel
    have hc : (b.site - torusProj M l.site = b.site - torusProj M l.site ∧ l.dir = b.dir ∧
        torusLinkAt M (b.site - torusProj M l.site) l' = b') ↔ TorusPair M b b' (l, l') := by
      rw [e]
      simp [TorusPair]
    exact if_congr hc rfl rfl
  · intro y _ hy
    simp [hy]
  · simp

namespace LinkFamily

variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] (F : LinkFamily K ι n)

open Classical in
/-- **The words with displacement in `S`, placed on the torus, give the torus kernel of
`hessNWith S`**. -/
theorem sum_torusPush_eq_pointedTorusKernel (S' : Set (ι → ℤ)) (N : ℕ)
    (b b' : LatticeLink (ι → ZMod M) ι) :
    (∑ y, ∑ w : Fin N → K, if wordSum F.v w ∈ S' then
      -((wordProd F.M w).trace * (torusPush M y (F.wordChain 0 w) b : ℂ) *
        (torusPush M y (F.wordChain 0 w) b' : ℂ)) else 0) =
      pointedTorusKernel M (F.hessNWith S' N) b b' := by
  set S := F.wordSupport N
  have hz (p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) (hp : p ∉ S ×ˢ S) :
      (if TorusPair M b b' p then F.hessNWith S' N p.1 p.2 else 0) = 0 := by
    rw [Finset.mem_product, not_and_or] at hp
    split_ifs
    · exact F.hessNWith_eq_zero_of_notMem S' hp
    · rfl
  rw [pointedTorusKernel, tsum_eq_sum (s := S ×ˢ S) fun p hp ↦ hz p hp, Finset.sum_product]
  have hpush (y : ι → ZMod M) (w : Fin N → K) (c : LatticeLink (ι → ZMod M) ι) :
      (torusPush M y (F.wordChain 0 w) c : ℂ) =
        ∑ l ∈ S, if torusLinkAt M y l = c then (F.wordChain 0 w l : ℂ) else 0 := by
    rw [torusPush_apply_eq_sum (F.support_wordChain_subset w) y c]
    push_cast
    exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp
  have hlhs (y : ι → ZMod M) (w : Fin N → K) :
      (if wordSum F.v w ∈ S' then -((wordProd F.M w).trace * (torusPush M y (F.wordChain 0 w) b : ℂ)
        * (torusPush M y (F.wordChain 0 w) b' : ℂ)) else 0) =
      ∑ l ∈ S, ∑ l' ∈ S, if torusLinkAt M y l = b ∧ torusLinkAt M y l' = b' then
        (if wordSum F.v w ∈ S' then -((wordProd F.M w).trace * (F.wordChain 0 w l : ℂ) *
          (F.wordChain 0 w l' : ℂ)) else 0) else 0 := by
    rw [hpush y w b, hpush y w b']
    split_ifs with hw
    · rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      by_cases h1 : torusLinkAt M y l = b <;> by_cases h2 : torusLinkAt M y l' = b' <;>
        simp [h1, h2, mul_assoc]
    · simp
  simp_rw [hlhs]
  calc ∑ y, ∑ w : Fin N → K, ∑ l ∈ S, ∑ l' ∈ S,
        (if torusLinkAt M y l = b ∧ torusLinkAt M y l' = b' then
          (if wordSum F.v w ∈ S' then -((wordProd F.M w).trace * (F.wordChain 0 w l : ℂ) *
            (F.wordChain 0 w l' : ℂ)) else 0) else 0)
      = ∑ l ∈ S, ∑ l' ∈ S, ∑ y : ι → ZMod M,
          (if torusLinkAt M y l = b ∧ torusLinkAt M y l' = b' then F.hessNWith S' N l l'
            else 0) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N → K)))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs
        · rw [hessNWith]
        · simp
    _ = _ := by
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
        exact sum_ite_torusLinkAt b b' l l' _

/-- **The contractible part of the torus Hessian is the torus kernel of the pointed Hessian**:
the words closed on `ℤ^ι` give `pointedTorusKernel M (hessN F N)`. -/
theorem sum_contractible_eq_pointedTorusKernel (N : ℕ) (b b' : LatticeLink (ι → ZMod M) ι) :
    (∑ y, ∑ w : Fin N → K, if wordSum F.v w = 0 then
      -((wordProd F.M w).trace * (torusPush M y (F.wordChain 0 w) b : ℂ) *
        (torusPush M y (F.wordChain 0 w) b' : ℂ)) else 0) =
      pointedTorusKernel M (F.hessN N) b b' := by
  classical
  rw [← hessNWith_singleton_zero, ← sum_torusPush_eq_pointedTorusKernel]
  simp

/-- **The winding part is the torus kernel of the winding words** `v_w ∈ Mℤ^ι ∖ 0`. -/
theorem torusWindN_eq_pointedTorusKernel (N : ℕ) (b b' : LatticeLink (ι → ZMod M) ι) :
    F.torusWindN N b b' =
      pointedTorusKernel M (F.hessNWith {u | torusProj M u = 0 ∧ u ≠ 0} N) b b' := by
  rw [← sum_torusPush_eq_pointedTorusKernel, torusWindN]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun w _ ↦ by congr 1

/-- **The torus Hessian is the torus kernel of the pointed Hessian plus the winding part.** -/
theorem torusHessN_eq_pointedTorusKernel_add_torusWindN (N : ℕ)
    (b b' : LatticeLink (ι → ZMod M) ι) :
    F.torusHessN N b b' = pointedTorusKernel M (F.hessN N) b b' + F.torusWindN N b b' := by
  rw [← sum_contractible_eq_pointedTorusKernel, torusWindN, torusHessN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases h0 : wordSum F.v w = 0
  · simp [h0, torusProj_zero]
  · simp [h0]

/-- **For `N R < M` the torus Hessian of order `N` is the torus kernel of the pointed
Hessian.** -/
theorem torusHessN_eq_pointedTorusKernel {R : ℝ} (hv : ∀ m, oneNorm (F.v m) ≤ R) {N : ℕ}
    (hN : N * R < M) (b b' : LatticeLink (ι → ZMod M) ι) :
    F.torusHessN N b b' = pointedTorusKernel M (F.hessN N) b b' := by
  rw [torusHessN_eq_pointedTorusKernel_add_torusWindN, F.torusWindN_eq_zero hv hN, add_zero]

end LinkFamily

end Torus

end LatticeGauge
