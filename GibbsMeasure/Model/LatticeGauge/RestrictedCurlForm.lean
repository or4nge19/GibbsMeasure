/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleCurl
public import GibbsMeasure.Model.LatticeGauge.CurlAdjointCurl

/-!
# The restricted curl form `Δ₁^c = ½ Cᴴ diag(c̃) C` is the operator of the weighted curl pairing

T. Bałaban, CMP 102 (1985) 277, (79)–(81) and (84) (D.md:30–67): the quadratic part
`½ ⟨A′, Δ₁ A′⟩` of the functional `𝔉` comes from the plaquette terms of the action, in the
pairing `⟨A, B⟩ = ∑_b tr A(b) B(b)`; on a first domain `Ω₀` the action has only the plaquettes
contained in `Ω₀` (F.md:87–93), so the operator is the curl form RESTRICTED to those plaquettes.
Here `C` is the flat `Multiscale.covariantCurlMatrix` at one colour (`U = 1`, `κ = Unit`): its rows
are the oriented plaquettes `(x, (α, β))`, every plaquette with both orientations, and the rows
`α = β` (which vanish). For a plaquette weight `c` with symmetric extension `c̃ = symmPlaquette c`
on the rows, `Δ₁^c = ½ Cᴴ diag(c̃) C` acts on fields with values in any `ℂ`-module by its scalar
entries. At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is
owed.

## Main statements

* `covariantCurlMatrix_one_unit_apply`: the entries of `C`, the oriented curl of a unit field
  (orientation signs: `covariantCurlMatrix_one_unit_apply_swap`; the rows `α = β` vanish:
  `covariantCurlMatrix_one_unit_apply_self`; real: `star_covariantCurlMatrix_one_unit`).
* `sum_covariantCurlMatrix_one_unit_smul`: `∑_{b′} C(r, b′) • Z(b′)` is the oriented curl of `Z`
  at the row `r`.
* `sum_mul_curl_single_smul_curl_eq` (**the identification**, premise (c) of (98)):
  `∑_p (c_p ε(b, p)) • curl Z(p) = ∑_{b′} Δ₁^c(b, b′) • Z(b′)`, `ε(b, p) = curl (1_b)(p)`, for
  every weight `c` and every field with values in a `ℂ`-module. At `c = 1_{p ⊂ Ω₀}` and `n × n`
  matrices the left side is the term `∂ᵀ c ∂ A′` of the first variation of `V`
  (`exists_hasFDerivAt_towerFlatAction_sub_trace`): that term is `Δ₁^c A′`.
* `sum_smul_curl_mul_curl_eq`: the weighted pairing of curls in any `ℂ`-algebra,
  `∑_p c_p • (curl δ(p) * curl B(p)) = ∑_l δ(l) * ∑_{b′} Δ₁^c(l, b′) • B(b′)`.
* `conjTranspose_mul_diagonal_symmPlaquette_one_mul`: at `c ≡ 1`, `Δ₁^c = ½ Cᴴ C`, the `Δ₁` of
  P4a, P4c and of (88)–(89) as compiled; `conjTranspose_mul_diagonal_symmPlaquette_add_mul`:
  `Δ₁^c` is additive in `c` (so `Δ₁^c = Δ₁ − Δ₁^{1−c}`).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

variable {X ι : Type*} [AddCommGroup X] [DecidableEq X] [LinearOrder ι]

/-- **The curl as an incidence sum** in any `ℂ`-module: `curl Z (p) = ∑_b ε(b, p) • Z(b)`,
`ε(b, p) = curl (1_b)(p)` the signed incidence of the link `b` in the boundary of `p`. -/
theorem curl_eq_sum_curl_single_smul [Fintype X] [Fintype ι] {M : Type*} [AddCommGroup M]
    [Module ℂ M] (e : ι → X)
    (Z : LatticeLink X ι → M) (p : LatticePlaquette X ι) :
    curl e Z p = ∑ b, curl e (Pi.single b (1 : ℂ)) p • Z b := by
  have hs (b : LatticeLink X ι) :
      curl e (Pi.single b (Z b)) p = curl e (Pi.single b (1 : ℂ)) p • Z b := by
    simp only [curl_apply, add_smul, sub_smul, Pi.single_apply, ite_smul, one_smul, zero_smul]
  conv_lhs => rw [← Finset.univ_sum_single Z]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun b _ ↦ hs b

/-- **The entries of the flat curl at one colour**: `C((x, (α, β)), l)` is the oriented curl
`1_l(x + e α, β) − 1_l(x, β) − (1_l(x + e β, α) − 1_l(x, α))` of the unit field on the link `l`. -/
theorem covariantCurlMatrix_one_unit_apply [Finite X] [Finite ι] (e : ι → X) (x : X) (α β : ι)
    (l : LatticeLink X ι) :
    Multiscale.covariantCurlMatrix e (1 : LatticeLink X ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) ((x, (α, β)), ())
        ((l.site, l.dir), ()) =
      (Pi.single l (1 : ℂ) : LatticeLink X ι → ℂ) ⟨x + e α, β⟩ -
          (Pi.single l (1 : ℂ) : LatticeLink X ι → ℂ) ⟨x, β⟩ -
        ((Pi.single l (1 : ℂ) : LatticeLink X ι → ℂ) ⟨x + e β, α⟩ -
          (Pi.single l (1 : ℂ) : LatticeLink X ι → ℂ) ⟨x, α⟩) := by
  cases nonempty_fintype X
  cases nonempty_fintype ι
  have h := Multiscale.covariantCurlMatrix_mulVec e (1 : LatticeLink X ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
    (Pi.single ((l.site, l.dir), ()) (1 : ℂ)) x α β ()
  rw [mulVec_single_one, Multiscale.covariantStep_one_mulVec,
    Multiscale.covariantStep_one_mulVec] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · simp only [Pi.single_apply, Prod.mk.injEq, LatticeLink.ext_iff, and_true]

/-- The rows `α = β` of the flat curl vanish. -/
theorem covariantCurlMatrix_one_unit_apply_self [Finite X] [Finite ι] (e : ι → X) (x : X) (α : ι)
    (b : (X × ι) × Unit) :
    Multiscale.covariantCurlMatrix e (1 : LatticeLink X ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) ((x, (α, α)), ()) b = 0 := by
  obtain ⟨⟨y, μ⟩, ⟨⟩⟩ := b
  exact (covariantCurlMatrix_one_unit_apply e x α α ⟨y, μ⟩).trans (sub_self _)

/-- The two orientations of a plaquette carry opposite signs in the flat curl. -/
theorem covariantCurlMatrix_one_unit_apply_swap [Finite X] [Finite ι] (e : ι → X) (x : X)
    (α β : ι)
    (b : (X × ι) × Unit) :
    Multiscale.covariantCurlMatrix e (1 : LatticeLink X ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) ((x, (β, α)), ()) b =
      -Multiscale.covariantCurlMatrix e (1 : LatticeLink X ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) ((x, (α, β)), ()) b := by
  obtain ⟨⟨y, μ⟩, ⟨⟩⟩ := b
  have h1 := covariantCurlMatrix_one_unit_apply e x β α ⟨y, μ⟩
  have h2 := covariantCurlMatrix_one_unit_apply e x α β ⟨y, μ⟩
  dsimp only at h1 h2
  rw [h1, h2]
  ring

/-- The flat curl is real. -/
theorem star_covariantCurlMatrix_one_unit [Finite X] [Finite ι] (e : ι → X)
    (r : (X × (ι × ι)) × Unit)
    (b : (X × ι) × Unit) :
    star (Multiscale.covariantCurlMatrix e (1 : LatticeLink X ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) r b) =
      Multiscale.covariantCurlMatrix e (1 : LatticeLink X ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) r b := by
  obtain ⟨⟨x, α, β⟩, ⟨⟩⟩ := r
  obtain ⟨⟨y, μ⟩, ⟨⟩⟩ := b
  have h := covariantCurlMatrix_one_unit_apply e x α β ⟨y, μ⟩
  dsimp only at h
  rw [h]
  simp only [star_sub, Pi.single_apply]
  split_ifs <;> simp

/-- **The flat curl applied to a field** with values in a `ℂ`-module: at the row `(x, (α, β))`,
`∑_{b′} C(r, b′) • Z(b′) = Z(x + e α, β) − Z(x, β) − (Z(x + e β, α) − Z(x, α))`. -/
theorem sum_covariantCurlMatrix_one_unit_smul [Fintype X] [Fintype ι] {M : Type*} [AddCommGroup M]
    [Module ℂ M]
    (e : ι → X) (Z : LatticeLink X ι → M) (x : X) (α β : ι) :
    ∑ b : (X × ι) × Unit, Multiscale.covariantCurlMatrix e (1 : LatticeLink X ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) ((x, (α, β)), ()) b •
        Z ⟨b.1.1, b.1.2⟩ =
      Z ⟨x + e α, β⟩ - Z ⟨x, β⟩ - (Z ⟨x + e β, α⟩ - Z ⟨x, α⟩) := by
  have hpt (k : LatticeLink X ι) :
      ∑ l : LatticeLink X ι, (Pi.single l (1 : ℂ) : LatticeLink X ι → ℂ) k • Z l = Z k := by
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hre : ∑ b : (X × ι) × Unit, Multiscale.covariantCurlMatrix e (1 : LatticeLink X ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) ((x, (α, β)), ()) b •
        Z ⟨b.1.1, b.1.2⟩ =
      ∑ l : LatticeLink X ι, Multiscale.covariantCurlMatrix e (1 : LatticeLink X ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) ((x, (α, β)), ())
        ((l.site, l.dir), ()) • Z l :=
    Eq.symm <| Fintype.sum_equiv (LatticeLink.equivProd.trans (Equiv.prodPUnit (X × ι)).symm)
      _ _ fun _ ↦ rfl
  rw [hre]
  have hent (l : LatticeLink X ι) := covariantCurlMatrix_one_unit_apply e x α β l
  simp only [hent, sub_smul, Finset.sum_sub_distrib, hpt]

omit [AddCommGroup X] [DecidableEq X] in
/-- The symmetric extension of a plaquette weight is symmetric. -/
theorem symmPlaquette_swap {R : Type*} [Zero R] (c : LatticePlaquette X ι → R) (x : X)
    (α β : ι) : symmPlaquette c x β α = symmPlaquette c x α β := by
  unfold symmPlaquette
  by_cases h : α < β
  · simp only [h, lt_asymm h, ↓reduceDIte]
  · by_cases h' : β < α
    · simp only [h, h', ↓reduceDIte]
    · simp only [h, h', ↓reduceDIte]

/-- **The restricted curl form is the operator of the weighted incidence sum** (premise (c) of
CMP 102b (98); (79)–(81), (84), D.md:30–67; at the flat background (U₀ = 1), the §F use of CMP
102b; the regular-background form is owed): for every plaquette weight `c`, every field `Z` with
values in a `ℂ`-module and every link `b`,
`∑_p (c_p ε(b, p)) • curl Z(p) = ∑_{b′} (½ Cᴴ diag(c̃) C)(b, b′) • Z(b′)`,
`ε(b, p) = curl (1_b)(p)`, `C` the flat curl at one colour, `c̃ = symmPlaquette c` on its rows.
The rows `(x, (α, β))` and `(x, (β, α))` carry the plaquette twice with opposite signs (the
factor `2` cancels the `½`) and the rows `α = β` vanish. -/
theorem sum_mul_curl_single_smul_curl_eq [Fintype X] [Fintype ι] {M : Type*} [AddCommGroup M]
    [Module ℂ M] (e : ι → X)
    (c : LatticePlaquette X ι → ℂ) (Z : LatticeLink X ι → M) (b : LatticeLink X ι) :
    ∑ p : LatticePlaquette X ι, (c p * curl e (Pi.single b (1 : ℂ)) p) • curl e Z p =
      ∑ b' : (X × ι) × Unit,
        (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix e (1 : LatticeLink X ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
          diagonal (fun r : (X × (ι × ι)) × Unit ↦ symmPlaquette c r.1.1 r.1.2.1 r.1.2.2) *
          Multiscale.covariantCurlMatrix e 1) :
          Matrix ((X × ι) × Unit) ((X × ι) × Unit) ℂ) ((b.site, b.dir), ()) b' •
          Z ⟨b'.1.1, b'.1.2⟩ := by
  obtain ⟨C, hC⟩ : ∃ C, C = Multiscale.covariantCurlMatrix e (1 : LatticeLink X ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : (X × (ι × ι)) × Unit → ℂ,
      d = fun r ↦ symmPlaquette c r.1.1 r.1.2.1 r.1.2.2 := ⟨_, rfl⟩
  rw [← hC, ← hd]
  have hstar (r : (X × (ι × ι)) × Unit) (b₁ : (X × ι) × Unit) : star (C r b₁) = C r b₁ := by
    rw [hC]
    exact star_covariantCurlMatrix_one_unit e r b₁
  have hsum (x : X) (α β : ι) : ∑ b₁ : (X × ι) × Unit, C ((x, (α, β)), ()) b₁ • Z ⟨b₁.1.1, b₁.1.2⟩ =
      Z ⟨x + e α, β⟩ - Z ⟨x, β⟩ - (Z ⟨x + e β, α⟩ - Z ⟨x, α⟩) := by
    rw [hC]
    exact sum_covariantCurlMatrix_one_unit_smul e Z x α β
  have hdapp (x : X) (α β : ι) : d ((x, (α, β)), ()) = symmPlaquette c x α β := by
    rw [hd]
  -- the summand of the rows, as a function of the base site and the ordered pair of directions
  obtain ⟨G, hG⟩ : ∃ G : X → ι × ι → M, G = fun x q ↦
      (C ((x, q), ()) ((b.site, b.dir), ()) * d ((x, q), ())) •
        (Z ⟨x + e q.1, q.2⟩ - Z ⟨x, q.2⟩ - (Z ⟨x + e q.2, q.1⟩ - Z ⟨x, q.1⟩)) := ⟨_, rfl⟩
  have hGapp (x : X) (q : ι × ι) : G x q =
      (C ((x, q), ()) ((b.site, b.dir), ()) * d ((x, q), ())) •
        (Z ⟨x + e q.1, q.2⟩ - Z ⟨x, q.2⟩ - (Z ⟨x + e q.2, q.1⟩ - Z ⟨x, q.1⟩)) := by
    rw [hG]
  have hGs (x : X) (q : ι × ι) : G x q.swap = G x q := by
    obtain ⟨α, β⟩ := q
    have hCs : C ((x, (β, α)), ()) ((b.site, b.dir), ()) =
        -C ((x, (α, β)), ()) ((b.site, b.dir), ()) := by
      rw [hC]
      exact covariantCurlMatrix_one_unit_apply_swap e x α β _
    change G x (β, α) = G x (α, β)
    rw [hGapp, hGapp]
    dsimp only
    rw [hCs, hdapp, hdapp, symmPlaquette_swap, ← neg_sub (Z ⟨x + e α, β⟩ - Z ⟨x, β⟩), neg_mul,
      neg_smul, smul_neg, neg_neg]
  have hGd (x : X) (q : ι × ι) (hq : q.1 = q.2) : G x q = 0 := by
    obtain ⟨α, β⟩ := q
    dsimp only at hq
    subst hq
    have h0 : C ((x, (α, α)), ()) ((b.site, b.dir), ()) = 0 := by
      rw [hC]
      exact covariantCurlMatrix_one_unit_apply_self e x α _
    rw [hGapp, h0, zero_mul, zero_smul]
  -- the sum over the ordered pairs of directions is twice the sum over the plaquettes
  have hpair (x : X) :
      ∑ q : ι × ι, G x q = (2 : ℂ) • ∑ s : {q : ι × ι // q.1 < q.2}, G x s.1 := by
    have hsplit : ∀ q : ι × ι, G x q =
        (if q.1 < q.2 then G x q else 0) + (if q.2 < q.1 then G x q else 0) := fun q ↦ by
      rcases lt_trichotomy q.1 q.2 with h | h | h
      · simp [h, lt_asymm h]
      · simp [h, hGd x q h]
      · simp [h, lt_asymm h]
    have hsub : ∑ s : {q : ι × ι // q.1 < q.2}, G x s.1 =
        ∑ q : ι × ι, if q.1 < q.2 then G x q else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (p := fun q : ι × ι ↦ q.1 < q.2) _ (fun q ↦ by simp)
        (G x)).symm
    have hrev : (∑ q : ι × ι, if q.2 < q.1 then G x q else 0) =
        ∑ q : ι × ι, if q.1 < q.2 then G x q else 0 := by
      refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun q ↦ ?_
      simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      by_cases h : q.2 < q.1 <;> simp [h, hGs x q]
    calc ∑ q : ι × ι, G x q =
        ∑ q : ι × ι, ((if q.1 < q.2 then G x q else 0) + (if q.2 < q.1 then G x q else 0)) :=
          Finset.sum_congr rfl fun q _ ↦ hsplit q
      _ = (2 : ℂ) • ∑ s : {q : ι × ι // q.1 < q.2}, G x s.1 := by
          rw [Finset.sum_add_distrib, hrev, hsub, two_smul]
  -- the right side: the entries of `½ Cᴴ diag(c̃) C`, then the rows
  have hK (b₁ : (X × ι) × Unit) :
      (((1 / 2 : ℝ) : ℂ) • (Cᴴ * diagonal d * C)) ((b.site, b.dir), ()) b₁ =
        ((1 / 2 : ℝ) : ℂ) * ∑ r, C r ((b.site, b.dir), ()) * d r * C r b₁ := by
    rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_diagonal, conjTranspose_apply, hstar]
  have hR : ∑ b₁ : (X × ι) × Unit,
      (((1 / 2 : ℝ) : ℂ) • (Cᴴ * diagonal d * C)) ((b.site, b.dir), ()) b₁ • Z ⟨b₁.1.1, b₁.1.2⟩ =
        ((1 / 2 : ℝ) : ℂ) • ∑ r, (C r ((b.site, b.dir), ()) * d r) •
          ∑ b₁ : (X × ι) × Unit, C r b₁ • Z ⟨b₁.1.1, b₁.1.2⟩ := by
    simp only [hK, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  have hrows : ∑ r, (C r ((b.site, b.dir), ()) * d r) •
      ∑ b₁ : (X × ι) × Unit, C r b₁ • Z ⟨b₁.1.1, b₁.1.2⟩ = ∑ x : X, ∑ q : ι × ι, G x q := by
    refine (Fintype.sum_equiv (Equiv.prodPUnit (X × (ι × ι))) _ (fun p ↦ G p.1 p.2)
      fun r ↦ ?_).trans (Fintype.sum_prod_type _)
    obtain ⟨⟨x, α, β⟩, ⟨⟩⟩ := r
    rw [hsum x α β]
    exact (hGapp x (α, β)).symm
  -- the left side: the plaquettes are the base sites and the increasing pairs
  have hplaq : ∑ p : LatticePlaquette X ι, (c p * curl e (Pi.single b (1 : ℂ)) p) • curl e Z p =
      ∑ x : X, ∑ s : {q : ι × ι // q.1 < q.2}, G x s.1 := by
    rw [← Equiv.sum_comp LatticePlaquette.equivProd.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    obtain ⟨⟨α, β⟩, h⟩ := s
    have hε : curl e (Pi.single b (1 : ℂ)) ⟨x, α, β, h⟩ =
        C ((x, (α, β)), ()) ((b.site, b.dir), ()) := by
      rw [hC, covariantCurlMatrix_one_unit_apply]
      simp only [curl_apply]
      ring
    have hcd : c ⟨x, α, β, h⟩ = d ((x, (α, β)), ()) := by
      rw [hdapp]
      simp only [symmPlaquette, h, ↓reduceDIte]
    have hz : curl e Z ⟨x, α, β, h⟩ = Z ⟨x + e α, β⟩ - Z ⟨x, β⟩ - (Z ⟨x + e β, α⟩ - Z ⟨x, α⟩) := by
      simp only [curl_apply]
      abel
    change (c ⟨x, α, β, h⟩ * curl e (Pi.single b (1 : ℂ)) ⟨x, α, β, h⟩) • curl e Z ⟨x, α, β, h⟩ =
      G x (α, β)
    rw [hGapp, hε, hcd, hz, mul_comm]
  rw [hplaq, hR, hrows, Finset.sum_congr rfl fun x _ ↦ hpair x, ← Finset.smul_sum, smul_smul,
    show ((1 / 2 : ℝ) : ℂ) * 2 = 1 by push_cast; norm_num, one_smul]

/-- **The weighted pairing of curls is the pairing with the restricted curl form** (CMP 102b (80),
(84) in the trace pairing; at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed): in any `ℂ`-algebra, for every plaquette weight `c`,
`∑_p c_p • (curl δ(p) * curl B(p)) = ∑_l δ(l) * ∑_{b′} (½ Cᴴ diag(c̃) C)(l, b′) • B(b′)`. -/
theorem sum_smul_curl_mul_curl_eq [Fintype X] [Fintype ι] {R : Type*} [Ring R] [Algebra ℂ R]
    (e : ι → X)
    (c : LatticePlaquette X ι → ℂ) (δ B : LatticeLink X ι → R) :
    ∑ p : LatticePlaquette X ι, c p • (curl e δ p * curl e B p) =
      ∑ l : LatticeLink X ι, δ l * ∑ b' : (X × ι) × Unit,
        (((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix e (1 : LatticeLink X ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
          diagonal (fun r : (X × (ι × ι)) × Unit ↦ symmPlaquette c r.1.1 r.1.2.1 r.1.2.2) *
          Multiscale.covariantCurlMatrix e 1) :
          Matrix ((X × ι) × Unit) ((X × ι) × Unit) ℂ) ((l.site, l.dir), ()) b' •
          B ⟨b'.1.1, b'.1.2⟩ := by
  calc ∑ p : LatticePlaquette X ι, c p • (curl e δ p * curl e B p)
      = ∑ l : LatticeLink X ι, δ l *
          ∑ p : LatticePlaquette X ι, (c p * curl e (Pi.single l (1 : ℂ)) p) • curl e B p := by
        simp only [curl_eq_sum_curl_single_smul e δ, Finset.sum_mul, Finset.smul_sum,
          Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
        exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun l _ ↦
        congrArg (δ l * ·) (sum_mul_curl_single_smul_curl_eq e c B l)

/-- **At the weight `1` the restricted curl form is the curl form** `½ Cᴴ C` (the `Δ₁` of P4a,
P4c and (88)–(89) as compiled): `diag(c̃)` is `1` on every row that `C` does not kill. -/
theorem conjTranspose_mul_diagonal_symmPlaquette_one_mul [Fintype X] [Fintype ι] (e : ι → X) :
    (Multiscale.covariantCurlMatrix e (1 : LatticeLink X ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
        diagonal (fun r : (X × (ι × ι)) × Unit ↦
          symmPlaquette (fun _ : LatticePlaquette X ι ↦ (1 : ℂ)) r.1.1 r.1.2.1 r.1.2.2) *
        Multiscale.covariantCurlMatrix e 1 =
      (Multiscale.covariantCurlMatrix e (1 : LatticeLink X ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
        Multiscale.covariantCurlMatrix e 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mul_diagonal]
  obtain ⟨⟨x, α, β⟩, ⟨⟩⟩ := r
  rcases lt_trichotomy α β with h | h | h
  · simp only [symmPlaquette, h, ↓reduceDIte, mul_one]
  · subst h
    simp only [covariantCurlMatrix_one_unit_apply_self, mul_zero]
  · simp only [symmPlaquette, h, lt_asymm h, ↓reduceDIte, mul_one]

/-- **The restricted curl form is additive in the weight**: with `c + c′ = 1` this is
`Δ₁^c = Δ₁ − Δ₁^{c′}` (`conjTranspose_mul_diagonal_symmPlaquette_one_mul`). -/
theorem conjTranspose_mul_diagonal_symmPlaquette_add_mul [Fintype X] [Fintype ι] (e : ι → X)
    (c c' : LatticePlaquette X ι → ℂ) :
    (Multiscale.covariantCurlMatrix e (1 : LatticeLink X ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
        diagonal (fun r : (X × (ι × ι)) × Unit ↦ symmPlaquette (c + c') r.1.1 r.1.2.1 r.1.2.2) *
        Multiscale.covariantCurlMatrix e 1 =
      (Multiscale.covariantCurlMatrix e (1 : LatticeLink X ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
        diagonal (fun r : (X × (ι × ι)) × Unit ↦ symmPlaquette c r.1.1 r.1.2.1 r.1.2.2) *
        Multiscale.covariantCurlMatrix e 1 +
      (Multiscale.covariantCurlMatrix e (1 : LatticeLink X ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
        diagonal (fun r : (X × (ι × ι)) × Unit ↦ symmPlaquette c' r.1.1 r.1.2.1 r.1.2.2) *
        Multiscale.covariantCurlMatrix e 1 := by
  have h : (fun r : (X × (ι × ι)) × Unit ↦ symmPlaquette (c + c') r.1.1 r.1.2.1 r.1.2.2) =
      fun r : (X × (ι × ι)) × Unit ↦
        symmPlaquette c r.1.1 r.1.2.1 r.1.2.2 + symmPlaquette c' r.1.1 r.1.2.1 r.1.2.2 := by
    funext r
    simp only [symmPlaquette, Pi.add_apply]
    split_ifs <;> simp
  rw [h, ← diagonal_add, Matrix.mul_add, Matrix.add_mul]

end LatticeGauge
