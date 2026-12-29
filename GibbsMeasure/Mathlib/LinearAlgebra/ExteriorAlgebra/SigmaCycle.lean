/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.HalfSlab
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.PartialBerezin
public import Mathlib.Data.Sigma.Order
public import Mathlib.Data.Fintype.Sigma

/-!
# Gaussian Berezin integrals on a cycle of blocks of different sizes

The generators of the Grassmann algebra on `(Σₗ j, G j) → R` are grouped into `N + 1` consecutive
blocks `j`, the block `j` a copy of the generators `G j` (`sigmaEmb j`), of different sizes, and
ordered block by block. This is the transfer-matrix form of `Cycle` (blocks of one size `κ`) for
blocks of different sizes, as a chain of slabs of different heights has:

* `berezin_list_prod_ofFn_map_sigmaEmb`: **Berezin–Fubini over the blocks**, the ordered product
  of elements of the blocks integrates to the product of their integrals;
* `berezin_exp_mul_sigmaCycle_involute`: **the transfer-matrix form for insertions of any
  parity**, the closing crossing monomial passing every insertion by the grade involution;
* `berezin_exp_mul_sigmaCycle_of_even_card`, `berezin_exp_mul_sigmaCycle`,
  `berezin_exp_add_mul_sigmaCycle`: **the transfer-matrix form**: with insertions `Xⱼ` of any
  parity on blocks with an even number of generators each (or even insertions on any blocks),
  block quadratic forms `Qⱼ` and crossing pairs
  `c_{j m} ι(α_{j m}) ι(β_{j m})` of the modes `m ∈ K j` of the cut `j` between the blocks `j`
  and `j + 1` (cyclically; the modes of different cuts may differ, as at the cuts of a chain with
  several offsets),

  `∫ exp (∑ⱼ Qⱼ + ∑ⱼ ∑ₘ c_{j m} ι(α_{j m}) ι(β_{j m})) X₀ ⋯ X_N =
    ∑_I (∏ⱼ ∏_{m ∈ Iⱼ} c_{j m}) (-1)^{|I_last|}
      ∏ⱼ ∫ β_{j, Iⱼ} exp(Q_{j+1}) X_{j+1} ᵗα_{j+1, I_{j+1}}`,

  `α_{j m}` the generator of the block `j` and `β_{j m}` that of the block `j + 1`; the factor of
  `j` is the integral over the block `j + 1`, between its lower cut `j` and its upper cut `j + 1`
  (`berezin_list_prod_ofFn_map_sigmaEmb_perm`: Berezin–Fubini with the factors listed through a
  permutation of the blocks).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2 (`eq:slab-fermion-matrix`, `eq:slab-matrix-composition`, `eq:slab-trace`).
-/

@[expose] public section

open Module

namespace List

variable {M : Type*}

/-- **An element semiconjugating every factor semiconjugates the ordered product**:
`a pⱼ = p'ⱼ a` for all `j` gives `a (p₀ ⋯ pₙ) = (p'₀ ⋯ p'ₙ) a`. -/
theorem semiconjBy_prod_ofFn [Monoid M] {a : M} :
    ∀ {n : ℕ} (p p' : Fin n → M), (∀ j, SemiconjBy a (p j) (p' j)) →
      SemiconjBy a (ofFn p).prod (ofFn p').prod
  | 0, _, _, _ => by simp
  | n + 1, p, p', h => by
    rw [ofFn_succ, ofFn_succ, prod_cons, prod_cons]
    exact (h 0).mul_right (semiconjBy_prod_ofFn _ _ fun j ↦ h j.succ)

/-- **An ordered product around a cycle, the closing factor twisting the others.** Let the pairs
`aⱼ bⱼ` be central and `aₙ pⱼ = p'ⱼ aₙ`. Then `∏ⱼ pⱼ (aⱼ bⱼ)` regroups as the ordered product of
`b_{j-1} p'ⱼ aⱼ` (cyclically, `b_{-1} = bₙ`), up to the exchange `aₙ bₙ = s • bₙ aₙ` of the
closing pair. For central `pⱼ` (`p' = p`) this is `prod_ofFn_mul_mul_eq_smul_prod_ofFn_finRotate`;
in a Grassmann algebra `p'ⱼ` is the grade involution of `pⱼ` to the degree of `aₙ`. -/
theorem prod_ofFn_mul_mul_eq_smul_prod_ofFn_finRotate_of_semiconjBy {S : Type*}
    [CommSemiring S] [Semiring M] [Algebra S M] {n : ℕ} (p p' a b : Fin (n + 1) → M)
    (hp : ∀ j, SemiconjBy (a (Fin.last n)) (p j) (p' j))
    (hab : ∀ j y, Commute (a j * b j) y) (s : S)
    (hs : a (Fin.last n) * b (Fin.last n) = s • (b (Fin.last n) * a (Fin.last n))) :
    (ofFn fun j ↦ p j * (a j * b j)).prod =
      s • (ofFn fun j ↦ b ((finRotate (n + 1)).symm j) * (p' j * a j)).prod := by
  have h₀ : (finRotate (n + 1)).symm 0 = Fin.last n :=
    (Equiv.symm_apply_eq _).2 (finRotate_last (n := n)).symm
  have hsucc (i : Fin n) : (finRotate (n + 1)).symm i.succ = i.castSucc := by
    refine (Equiv.symm_apply_eq _).2 (Fin.ext ?_)
    rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne]
    simp
  have hC (y : M) : Commute (ofFn fun i : Fin n ↦ a i.castSucc * b i.castSucc).prod y := by
    refine Commute.list_prod_left _ _ fun x hx ↦ ?_
    obtain ⟨i, rfl⟩ := (mem_ofFn' _ _).1 hx
    exact hab _ y
  have hL : (ofFn fun j ↦ p j * (a j * b j)).prod =
      (ofFn fun j ↦ a j * b j).prod * (ofFn p).prod := by
    rw [prod_ofFn_mul_prod_ofFn_of_commute (fun j ↦ a j * b j) p hab]
    exact congrArg prod (congrArg ofFn (funext fun j ↦ (hab j (p j)).eq.symm))
  have hP' : (ofFn fun i : Fin n ↦ a i.castSucc * b i.castSucc).prod * (ofFn p').prod =
      (ofFn fun i : Fin n ↦ p' i.castSucc * (a i.castSucc * b i.castSucc)).prod *
        p' (Fin.last n) := by
    rw [ofFn_succ' p', prod_concat, ← mul_assoc,
      prod_ofFn_mul_prod_ofFn_of_commute _ _ fun i ↦ hab i.castSucc]
    exact congrArg (· * p' (Fin.last n)) (congrArg prod (congrArg ofFn
      (funext fun i ↦ (hab i.castSucc (p' i.castSucc)).eq)))
  have hsem : SemiconjBy (a (Fin.last n))
      ((ofFn fun i : Fin n ↦ a i.castSucc * b i.castSucc).prod * (ofFn p).prod)
      ((ofFn fun i : Fin n ↦ a i.castSucc * b i.castSucc).prod * (ofFn p').prod) :=
    SemiconjBy.mul_right (hC (a (Fin.last n))).symm (semiconjBy_prod_ofFn p p' hp)
  rw [hL, ofFn_succ' (fun j ↦ a j * b j), prod_concat, ← (hab (Fin.last n) _).eq, hs,
    smul_mul_assoc, smul_mul_assoc,
    prod_ofFn_mul_eq_mul_prod_ofFn_mul_mul (fun j ↦ b ((finRotate (n + 1)).symm j))
      (fun j ↦ p' j * a j)]
  congr 1
  simp only [h₀, hsucc]
  calc _ = b (Fin.last n) * (a (Fin.last n) *
        ((ofFn fun i : Fin n ↦ a i.castSucc * b i.castSucc).prod * (ofFn p).prod)) := by
        simp only [mul_assoc]
    _ = _ := by rw [hsem.eq, hP']; simp only [mul_assoc]

end List

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R]

/-! ### The embeddings of the blocks -/

section Emb

variable {N : ℕ} {G : Fin (N + 1) → Type*} [∀ j, Fintype (G j)] [∀ j, LinearOrder (G j)]

/-- **The embedding of the block `j`**: the generator `q` of the block goes to `(j, q)`. -/
noncomputable def sigmaEmb (j : Fin (N + 1)) : (G j → R) →ₗ[R] ((Σₗ i, G i) → R) :=
  (Pi.basisFun R (G j)).constr R fun q ↦ Pi.single (toLex (⟨j, q⟩ : Σ i, G i)) 1

theorem sigmaEmb_single (j : Fin (N + 1)) (q : G j) :
    sigmaEmb (R := R) j (Pi.single q 1) = Pi.single (toLex (⟨j, q⟩ : Σ i, G i)) 1 := by
  rw [← Pi.basisFun_apply R, sigmaEmb, Basis.constr_basis]

end Emb

/-! ### Berezin–Fubini over blocks of different sizes -/

section Fubini

universe u

/-- The generators of a block followed by those of `N + 1` blocks, as the generators of `N + 2`
blocks. -/
def sigmaConsIndex {N : ℕ} (G : Fin (N + 1 + 1) → Type u)
    (x : G 0 ⊕ₗ (Σₗ j : Fin (N + 1), G j.succ)) : Σₗ j : Fin (N + 1 + 1), G j :=
  Sum.elim (fun q ↦ toLex (⟨0, q⟩ : Σ i, G i))
    (fun p ↦ toLex (⟨(ofLex p).1.succ, (ofLex p).2⟩ : Σ i, G i)) (ofLex x)

theorem surjective_sigmaConsIndex {N : ℕ} (G : Fin (N + 1 + 1) → Type u) :
    Function.Surjective (sigmaConsIndex G) := by
  intro p
  obtain ⟨⟨j, a⟩, rfl⟩ := toLex.surjective p
  revert a
  refine Fin.cases (fun a ↦ ⟨toLex (Sum.inl a), rfl⟩) (fun j a ↦ ?_) j
  exact ⟨toLex (Sum.inr (toLex (⟨j, a⟩ : Σ i : Fin (N + 1), G i.succ))), rfl⟩

theorem strictMono_sigmaConsIndex {N : ℕ} (G : Fin (N + 1 + 1) → Type u)
    [∀ j, LinearOrder (G j)] : StrictMono (sigmaConsIndex G) := by
  intro x y h
  obtain ⟨q | p, rfl⟩ := toLex.surjective x <;> obtain ⟨q' | p', rfl⟩ := toLex.surjective y
  · have h' : q < q' := Sum.Lex.inl_lt_inl_iff.1 h
    change toLex (⟨0, q⟩ : Σ i, G i) < toLex (⟨0, q'⟩ : Σ i, G i)
    exact Sigma.Lex.right _ _ h'
  · obtain ⟨⟨j, a⟩, rfl⟩ := toLex.surjective p'
    change toLex (⟨0, q⟩ : Σ i, G i) < toLex (⟨j.succ, a⟩ : Σ i, G i)
    exact Sigma.Lex.left _ _ (Fin.succ_pos j)
  · exact absurd h Sum.Lex.not_inr_lt_inl
  · have h' : p < p' := Sum.Lex.inr_lt_inr_iff.1 h
    obtain ⟨⟨j, a⟩, rfl⟩ := toLex.surjective p
    obtain ⟨⟨j', a'⟩, rfl⟩ := toLex.surjective p'
    change toLex (⟨j.succ, a⟩ : Σ i, G i) < toLex (⟨j'.succ, a'⟩ : Σ i, G i)
    rcases (Sigma.lex_iff.1 h') with hj | ⟨hj, ha⟩
    · exact Sigma.Lex.left _ _ (Fin.succ_lt_succ_iff.2 hj)
    · obtain rfl : j = j' := hj
      exact Sigma.Lex.right _ _ ha

/-- The extension by zero of the blocks `0, …, N` to the blocks `1, …, N + 1`. -/
noncomputable def sigmaShift {N : ℕ} (G : Fin (N + 1 + 1) → Type u) [∀ j, Fintype (G j)]
    [∀ j, LinearOrder (G j)] :
    ((Σₗ j : Fin (N + 1), G j.succ) → R) →ₗ[R] ((Σₗ j : Fin (N + 1 + 1), G j) → R) :=
  (Pi.basisFun R _).constr R fun p ↦ Pi.single (sigmaConsIndex G (toLex (Sum.inr p))) 1

theorem sigmaShift_single {N : ℕ} (G : Fin (N + 1 + 1) → Type u) [∀ j, Fintype (G j)]
    [∀ j, LinearOrder (G j)] (p : Σₗ j : Fin (N + 1), G j.succ) :
    sigmaShift (R := R) G (Pi.single p 1) =
      Pi.single (sigmaConsIndex G (toLex (Sum.inr p))) 1 := by
  rw [← Pi.basisFun_apply R, sigmaShift, Basis.constr_basis]

theorem sigmaShift_comp_sigmaEmb {N : ℕ} (G : Fin (N + 1 + 1) → Type u) [∀ j, Fintype (G j)]
    [∀ j, LinearOrder (G j)] (j : Fin (N + 1)) :
    sigmaShift (R := R) G ∘ₗ sigmaEmb (G := fun i ↦ G i.succ) j = sigmaEmb j.succ := by
  refine (Pi.basisFun R _).ext fun q ↦ ?_
  rw [LinearMap.comp_apply, Pi.basisFun_apply, sigmaEmb_single, sigmaShift_single,
    sigmaEmb_single]
  rfl

/-- **Berezin–Fubini over blocks of different sizes**: the ordered product of elements of the
blocks integrates to the product of their integrals. -/
theorem berezin_list_prod_ofFn_map_sigmaEmb : ∀ {N : ℕ} {G : Fin (N + 1) → Type u}
    [∀ j, Fintype (G j)] [∀ j, LinearOrder (G j)]
    (x : (j : Fin (N + 1)) → ExteriorAlgebra R (G j → R)),
    berezin (Pi.basisFun R (Σₗ j, G j)) (List.ofFn fun j ↦ map (sigmaEmb j) (x j)).prod =
      ∏ j, berezin (Pi.basisFun R (G j)) (x j)
  | 0, G, _, _, x => by
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_singleton, Fin.prod_univ_one]
    have hmono : StrictMono fun q : G 0 ↦ toLex (⟨0, q⟩ : Σ i, G i) :=
      fun q q' h ↦ Sigma.Lex.right _ _ h
    have hsurj : Function.Surjective fun q : G 0 ↦ toLex (⟨0, q⟩ : Σ i, G i) := by
      intro p
      obtain ⟨⟨j, a⟩, rfl⟩ := toLex.surjective p
      obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      exact ⟨a, rfl⟩
    refine berezin_map_of_orderIso _ _ (StrictMono.orderIsoOfSurjective _ hmono hsurj)
      (fun q ↦ ?_) (x 0)
    rw [Pi.basisFun_apply, sigmaEmb_single, StrictMono.coe_orderIsoOfSurjective,
      Pi.basisFun_apply]
  | N + 1, G, _, _, x => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
      ← berezin_list_prod_ofFn_map_sigmaEmb (G := fun i ↦ G i.succ) (fun j ↦ x j.succ)]
    have hY : (List.ofFn fun i : Fin (N + 1) ↦ map (sigmaEmb i.succ) (x i.succ)).prod =
        map (sigmaShift G) (List.ofFn fun j ↦
          map (sigmaEmb (G := fun i ↦ G i.succ) j) (x j.succ)).prod := by
      rw [map_list_prod, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun j ↦ ?_))
      rw [Function.comp_apply, ← AlgHom.comp_apply, map_comp_map, sigmaShift_comp_sigmaEmb]
    let e := StrictMono.orderIsoOfSurjective _ (strictMono_sigmaConsIndex G)
      (surjective_sigmaConsIndex G)
    rw [hY, ← berezin_reindex _ e.symm]
    refine berezin_map_mul_map _ _ _ (fun q ↦ ?_) (fun p ↦ ?_) _ _
    · rw [Pi.basisFun_apply, sigmaEmb_single, Basis.reindex_apply, Pi.basisFun_apply]
      rfl
    · rw [Pi.basisFun_apply, sigmaShift_single, Basis.reindex_apply, Pi.basisFun_apply]
      rfl

end Fubini

/-! ### Parity of the block factors -/

section Parity

/-- **The grade involution inside a block factor between crossing monomials**: on a block with an
even number of generators, `∫ β (involute^[k] x) ᵗα = (-1)^{k (|β| + |α|)} ∫ β x ᵗα`, `β` and `α`
products of generators (`ᵗα` the reverse of `α`). -/
theorem berezin_list_prod_mul_involute_iterate_mul {I M : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup M] [Module R M] (b : Basis I R M) (hI : Even (Fintype.card I))
    (l₁ l₂ : List M) (x : ExteriorAlgebra R M) (k : ℕ) :
    berezin b ((l₁.map (ι R)).prod *
        (CliffordAlgebra.involute : ExteriorAlgebra R M → ExteriorAlgebra R M)^[k] x *
        CliffordAlgebra.reverse (l₂.map (ι R)).prod) =
      (-1) ^ (k * (l₁.length + l₂.length)) *
        berezin b ((l₁.map (ι R)).prod * x * CliffordAlgebra.reverse (l₂.map (ι R)).prod) := by
  have h₁ (y : ExteriorAlgebra R M) :
      berezin b ((l₁.map (ι R)).prod * CliffordAlgebra.involute y *
          CliffordAlgebra.reverse (l₂.map (ι R)).prod) =
        (-1) ^ (l₁.length + l₂.length) *
          berezin b ((l₁.map (ι R)).prod * y * CliffordAlgebra.reverse (l₂.map (ι R)).prod) := by
    have hZ : CliffordAlgebra.involute ((l₁.map (ι R)).prod * y *
        CliffordAlgebra.reverse (l₂.map (ι R)).prod) =
        (-1 : R) ^ (l₁.length + l₂.length) • ((l₁.map (ι R)).prod * CliffordAlgebra.involute y *
          CliffordAlgebra.reverse (l₂.map (ι R)).prod) := by
      rw [map_mul, map_mul, ← CliffordAlgebra.reverse_involute,
        CliffordAlgebra.involute_prod_map_ι, CliffordAlgebra.involute_prod_map_ι, map_smul,
        smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, pow_add]
    calc _ = (-1) ^ (l₁.length + l₂.length) * (-1) ^ (l₁.length + l₂.length) *
          berezin b ((l₁.map (ι R)).prod * CliffordAlgebra.involute y *
            CliffordAlgebra.reverse (l₂.map (ι R)).prod) := by
          rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]
      _ = _ := by
          rw [mul_assoc]
          congr 1
          rw [← smul_eq_mul, ← map_smul, ← hZ, berezin_involute, hI.neg_one_pow, one_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', h₁, ih, ← mul_assoc, ← pow_add, add_mul, one_mul,
      add_comm]

/-- **The crossing signs of a cycle telescope**: `∏ⱼ (-1)^{k (|Iⱼ| + |I_{j+1}|)} = 1`. -/
theorem prod_neg_one_pow_card_add_card_finRotate {N : ℕ} {K : Fin (N + 1) → Type*}
    (I : (j : Fin (N + 1)) → Finset (K j)) (k : ℕ) :
    ∏ j, (-1 : R) ^ (k * ((I j).card + (I (finRotate (N + 1) j)).card)) = 1 := by
  have hrot : ∏ j, (-1 : R) ^ (k * (I (finRotate (N + 1) j)).card) =
      ∏ j, (-1 : R) ^ (k * (I j).card) :=
    Fintype.prod_equiv (finRotate (N + 1)) _ _ fun _ ↦ rfl
  simp only [mul_add, pow_add, Finset.prod_mul_distrib, hrot]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ ↦ by rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]

end Parity

/-! ### The transfer-matrix form -/

section Cycle

variable [Algebra ℚ R] {N : ℕ} {G : Fin (N + 1) → Type*} [∀ j, Fintype (G j)]
  [∀ j, LinearOrder (G j)]

omit [Algebra ℚ R] in
/-- **Berezin–Fubini over the blocks, the factors listed through a permutation `σ`**: the factor
`x c` of the block `σ c`, in the order of the blocks, integrates to `∏_c ∫ x c`. -/
theorem berezin_list_prod_ofFn_map_sigmaEmb_perm (σ : Equiv.Perm (Fin (N + 1)))
    (x : (c : Fin (N + 1)) → ExteriorAlgebra R (G (σ c) → R)) :
    berezin (Pi.basisFun R (Σₗ j, G j))
        (List.ofFn fun j ↦ map (sigmaEmb (σ (σ.symm j))) (x (σ.symm j))).prod =
      ∏ c, berezin (Pi.basisFun R (G (σ c))) (x c) := by
  have key : ∀ (j k : Fin (N + 1)) (hk : k = j) (z : ExteriorAlgebra R (G k → R)),
      map (sigmaEmb k) z =
          map (sigmaEmb j) (cast (congrArg (fun i ↦ ExteriorAlgebra R (G i → R)) hk) z) ∧
        berezin (Pi.basisFun R (G j))
            (cast (congrArg (fun i ↦ ExteriorAlgebra R (G i → R)) hk) z) =
          berezin (Pi.basisFun R (G k)) z := by
    rintro j k rfl z
    exact ⟨rfl, rfl⟩
  have hl : (List.ofFn fun j ↦ map (sigmaEmb (σ (σ.symm j))) (x (σ.symm j))) =
      List.ofFn fun j ↦ map (sigmaEmb j) (cast (congrArg (fun i ↦ ExteriorAlgebra R (G i → R))
        (σ.apply_symm_apply j)) (x (σ.symm j))) :=
    congrArg List.ofFn (funext fun j ↦ (key j _ (σ.apply_symm_apply j) _).1)
  rw [hl, berezin_list_prod_ofFn_map_sigmaEmb]
  refine (Finset.prod_congr rfl fun j _ ↦ (key j _ (σ.apply_symm_apply j) _).2).trans ?_
  exact Equiv.prod_comp σ.symm fun c ↦ berezin (Pi.basisFun R (G (σ c))) (x c)

/-- **The transfer-matrix form of a Berezin integral on a cycle of blocks of different sizes**,
for insertions of any parity: with crossing pairs `c_{j m} ι(α_{j m}) ι(β_{j m})` of the modes
`m ∈ K j` of the cut `j` between the blocks `j` and `j + 1` (cyclically; `α_{j m}` in the block
`j`, `β_{j m}` in the block `j + 1`) and elements `Xⱼ` of the blocks,
`∫ exp (∑ⱼ ∑ₘ c_{j m} ι(α_{j m}) ι(β_{j m})) X₀ ⋯ X_N =
  ∑_I (∏ⱼ ∏_{m ∈ Iⱼ} c_{j m}) (-1)^{|I_last|} ∏ⱼ ∫ β_{j, Iⱼ} X̂_{j+1} ᵗα_{j+1, I_{j+1}}`,
`X̂ = involute^[|I_last|] X` (the closing monomial `ᵗα_{last}` passes every insertion), the factor
of `j` the integral over the block `j + 1`, between the cuts `j` and `j + 1`. -/
theorem berezin_exp_mul_sigmaCycle_involute {K : Fin (N + 1) → Type*} [∀ j, Fintype (K j)]
    [∀ j, LinearOrder (K j)]
    (X : (j : Fin (N + 1)) → ExteriorAlgebra R (G j → R))
    (c : (j : Fin (N + 1)) → K j → R) (α : (j : Fin (N + 1)) → K j → (G j → R))
    (β : (j : Fin (N + 1)) → K j → (G (finRotate (N + 1) j) → R)) :
    berezin (Pi.basisFun R (Σₗ j, G j))
        (IsNilpotent.exp (∑ j, ∑ m, c j m • (ι R (sigmaEmb j (α j m)) *
            ι R (sigmaEmb (finRotate (N + 1) j) (β j m)))) *
          (List.ofFn fun j ↦ map (sigmaEmb j) (X j)).prod) =
      ∑ I : (j : Fin (N + 1)) → Finset (K j), (∏ j, ∏ m ∈ I j, c j m) *
        (-1) ^ (I (Fin.last N)).card *
        ∏ j, berezin (Pi.basisFun R (G (finRotate (N + 1) j)))
          (((I j).sort.map fun m ↦ ι R (β j m)).prod *
            (CliffordAlgebra.involute : ExteriorAlgebra R _ → _)^[(I (Fin.last N)).card]
              (X (finRotate (N + 1) j)) *
            CliffordAlgebra.reverse (((I (finRotate (N + 1) j)).sort.map fun m ↦
              ι R (α (finRotate (N + 1) j) m)).prod)) := by
  let Z := Subalgebra.center R (ExteriorAlgebra R ((Σₗ j, G j) → R))
  -- the crossing exponent as a sum of square-zero elements of the centre
  let zP (j : Fin (N + 1)) (m : K j) : Z := c j m • ⟨_, ι_mul_ι_mem_center (R := R)
    (sigmaEmb j (α j m)) (sigmaEmb (finRotate (N + 1) j) (β j m))⟩
  have hzP (j : Fin (N + 1)) (m : K j) : zP j m ^ 2 = 0 := by
    apply Subtype.ext
    simp [zP, pow_two, ι_mul_ι_mul_self]
  have hn : IsNilpotent (∑ j, ∑ m, zP j m) :=
    isNilpotent_sum fun j _ ↦ isNilpotent_sum fun m _ ↦ ⟨2, hzP j m⟩
  have hsum : ∑ j, ∑ m, c j m • (ι R (sigmaEmb j (α j m)) *
      ι R (sigmaEmb (finRotate (N + 1) j) (β j m))) =
      ((∑ j, ∑ m, zP j m : Z) : ExteriorAlgebra R ((Σₗ j, G j) → R)) := by
    simp [zP]
  have hexp : IsNilpotent.exp ((∑ j, ∑ m, zP j m : Z) :
      ExteriorAlgebra R ((Σₗ j, G j) → R)) =
      ((IsNilpotent.exp (∑ j, ∑ m, zP j m) : Z) : ExteriorAlgebra R ((Σₗ j, G j) → R)) :=
    (IsNilpotent.map_exp hn (Subalgebra.val _)).symm
  have hZ : IsNilpotent.exp (∑ j, ∑ m, zP j m) =
      ∑ I : (j : Fin (N + 1)) → Finset (K j), ∏ j, ∏ m ∈ I j, zP j m :=
    IsNilpotent.exp_sum_sum zP hzP
  rw [hsum, hexp, hZ, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  -- the factors of the term of `I`
  let P (j : Fin (N + 1)) := map (sigmaEmb j) (X j)
  let A (j : Fin (N + 1)) := CliffordAlgebra.reverse
    (((I j).sort.map fun m ↦ ι R (sigmaEmb j (α j m))).prod)
  let B (j : Fin (N + 1)) := ((I j).sort.map fun m ↦
    ι R (sigmaEmb (finRotate (N + 1) j) (β j m))).prod
  have hcoe (F : Fin (N + 1) → Z) :
      ((∏ j, F j : Z) : ExteriorAlgebra R ((Σₗ j, G j) → R)) =
      (List.ofFn fun j ↦ (F j : ExteriorAlgebra R ((Σₗ j, G j) → R))).prod := by
    rw [← Fin.prod_ofFn, SubmonoidClass.coe_list_prod, List.map_ofFn]
    rfl
  have hF (j : Fin (N + 1)) : ((∏ m ∈ I j, zP j m : Z) :
      ExteriorAlgebra R ((Σₗ j, G j) → R)) = (∏ m ∈ I j, c j m) • (A j * B j) :=
    coe_prod_smul_ι_mul_ι _ _ _ _
  have hAB (j : Fin (N + 1)) (y) : Commute (A j * B j) y := by
    have h := list_prod_ι_mul_ι (R := R) (I j).sort (fun m ↦ sigmaEmb j (α j m))
      (fun m ↦ sigmaEmb (finRotate (N + 1) j) (β j m))
    simp only [A, B]
    rw [← h]
    refine Commute.list_prod_left _ _ fun z hz ↦ ?_
    obtain ⟨m, _, rfl⟩ := List.mem_map.1 hz
    exact ((Subalgebra.mem_center_iff.1 (ι_mul_ι_mem_center _ _)) y).symm
  have hs : A (Fin.last N) * B (Fin.last N) =
      (-1 : R) ^ (I (Fin.last N)).card • (B (Fin.last N) * A (Fin.last N)) := by
    have h := reverse_list_prod_mul_list_prod (R := R) (I (Fin.last N)).sort
      (fun m ↦ sigmaEmb (Fin.last N) (α (Fin.last N) m))
      (fun m ↦ sigmaEmb (finRotate (N + 1) (Fin.last N)) (β (Fin.last N) m))
    rw [Finset.length_sort] at h
    exact h
  -- the closing monomial `ᵗα_{last}` passes every insertion by the grade involution
  let l := (I (Fin.last N)).sort.map fun m ↦ sigmaEmb (Fin.last N) (α (Fin.last N) m)
  have hA (y : ExteriorAlgebra R ((Σₗ j, G j) → R)) : A (Fin.last N) * y =
      (CliffordAlgebra.involute : ExteriorAlgebra R _ → _)^[(I (Fin.last N)).card] y *
        A (Fin.last N) := by
    have hAl : A (Fin.last N) = (l.reverse.map (ι R)).prod := by
      have h := CliffordAlgebra.reverse_prod_map_ι
        (Q := (0 : QuadraticForm R ((Σₗ j, G j) → R))) l
      rw [← List.map_reverse] at h
      refine Eq.trans ?_ h
      simp only [A, l, List.map_map, Function.comp_def]
    have hlen : l.reverse.length = (I (Fin.last N)).card := by
      simp only [l, List.length_reverse, List.length_map, Finset.length_sort]
    have h := list_prod_map_ι_mul (R := R) l.reverse y
    rw [hlen] at h
    rw [hAl, h]
  let P' (j : Fin (N + 1)) := map (sigmaEmb j)
    ((CliffordAlgebra.involute : ExteriorAlgebra R (G j → R) → _)^[(I (Fin.last N)).card] (X j))
  have hPA (j : Fin (N + 1)) : SemiconjBy (A (Fin.last N)) (P j) (P' j) := by
    rw [SemiconjBy, hA]
    simp only [P, P', map_involute_iterate]
  -- the factor of the block `σ c`, `σ` the rotation
  let Y : (c : Fin (N + 1)) → ExteriorAlgebra R (G (finRotate (N + 1) c) → R) := fun c ↦
    ((I c).sort.map fun m ↦ ι R (β c m)).prod *
      (CliffordAlgebra.involute : ExteriorAlgebra R _ → _)^[(I (Fin.last N)).card]
        (X (finRotate (N + 1) c)) *
      CliffordAlgebra.reverse (((I (finRotate (N + 1) c)).sort.map fun m ↦
        ι R (α (finRotate (N + 1) c) m)).prod)
  have hx' : ∀ c j : Fin (N + 1), finRotate (N + 1) c = j →
      B c * (P' j * A j) = map (sigmaEmb (finRotate (N + 1) c)) (Y c) := by
    rintro c j rfl
    simp only [A, B, P', Y, map_mul, map_reverse, map_list_prod, List.map_map, Function.comp_def,
      map_apply_ι, mul_assoc]
  have hx : (List.ofFn fun j ↦ B ((finRotate (N + 1)).symm j) * (P' j * A j)) =
      List.ofFn fun j ↦ map (sigmaEmb (finRotate (N + 1) ((finRotate (N + 1)).symm j)))
        (Y ((finRotate (N + 1)).symm j)) :=
    congrArg List.ofFn (funext fun j ↦ hx' _ j ((finRotate (N + 1)).apply_symm_apply j))
  have hPAB : (List.ofFn fun j ↦ A j * B j * P j) = List.ofFn fun j ↦ P j * (A j * B j) :=
    congrArg List.ofFn (funext fun j ↦ (hAB j (P j)).eq)
  -- regrouping around the cycle and Berezin–Fubini
  rw [hcoe]
  simp only [hF]
  rw [List.prod_ofFn_smul, smul_mul_assoc,
    List.prod_ofFn_mul_prod_ofFn_of_commute (fun j ↦ A j * B j) P hAB, hPAB,
    List.prod_ofFn_mul_mul_eq_smul_prod_ofFn_finRotate_of_semiconjBy P P' A B hPA hAB _ hs,
    hx, map_smul, map_smul, berezin_list_prod_ofFn_map_sigmaEmb_perm (finRotate (N + 1)) Y,
    smul_eq_mul, smul_eq_mul, mul_assoc]

/-- **The transfer-matrix form of a Berezin integral on a cycle of blocks of different sizes with
even insertions**: `berezin_exp_mul_sigmaCycle_involute`, the grade involution fixing even
elements: with crossing pairs `c_{j m} ι(α_{j m}) ι(β_{j m})` of the modes `m ∈ K j` of the cut
`j` between the blocks `j` and `j + 1` and even elements `Xⱼ` of the blocks,
`∫ exp (∑ⱼ ∑ₘ c_{j m} ι(α_{j m}) ι(β_{j m})) X₀ ⋯ X_N =
  ∑_I (∏ⱼ ∏_{m ∈ Iⱼ} c_{j m}) (-1)^{|I_last|} ∏ⱼ ∫ β_{j, Iⱼ} X_{j+1} ᵗα_{j+1, I_{j+1}}`. -/
theorem berezin_exp_mul_sigmaCycle {K : Fin (N + 1) → Type*} [∀ j, Fintype (K j)]
    [∀ j, LinearOrder (K j)]
    (X : (j : Fin (N + 1)) → ExteriorAlgebra R (G j → R))
    (hX : ∀ j, X j ∈ CliffordAlgebra.even (0 : QuadraticForm R (G j → R)))
    (c : (j : Fin (N + 1)) → K j → R) (α : (j : Fin (N + 1)) → K j → (G j → R))
    (β : (j : Fin (N + 1)) → K j → (G (finRotate (N + 1) j) → R)) :
    berezin (Pi.basisFun R (Σₗ j, G j))
        (IsNilpotent.exp (∑ j, ∑ m, c j m • (ι R (sigmaEmb j (α j m)) *
            ι R (sigmaEmb (finRotate (N + 1) j) (β j m)))) *
          (List.ofFn fun j ↦ map (sigmaEmb j) (X j)).prod) =
      ∑ I : (j : Fin (N + 1)) → Finset (K j), (∏ j, ∏ m ∈ I j, c j m) *
        (-1) ^ (I (Fin.last N)).card *
        ∏ j, berezin (Pi.basisFun R (G (finRotate (N + 1) j)))
          (((I j).sort.map fun m ↦ ι R (β j m)).prod * X (finRotate (N + 1) j) *
            CliffordAlgebra.reverse (((I (finRotate (N + 1) j)).sort.map fun m ↦
              ι R (α (finRotate (N + 1) j) m)).prod)) := by
  rw [berezin_exp_mul_sigmaCycle_involute]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hfix (j : Fin (N + 1)) : (CliffordAlgebra.involute : ExteriorAlgebra R (G j → R) → _)^[
      (I (Fin.last N)).card] (X j) = X j := by
    have h := hX j
    rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at h
    exact Function.iterate_fixed (CliffordAlgebra.involute_eq_of_mem_even h) _
  simp only [hfix]

/-- **The transfer-matrix form of a Berezin integral on a cycle of blocks with an even number of
generators each, for insertions of any parity**: `berezin_exp_mul_sigmaCycle_involute`, the signs
`(-1)^{|I_last| (|Iⱼ| + |I_{j+1}|)}` of the grade involution in the block factors telescoping
around the cycle: with crossing pairs `c_{j m} ι(α_{j m}) ι(β_{j m})` and elements `Xⱼ` of the
blocks, `∫ exp (∑ⱼ ∑ₘ c_{j m} ι(α_{j m}) ι(β_{j m})) X₀ ⋯ X_N =
  ∑_I (∏ⱼ ∏_{m ∈ Iⱼ} c_{j m}) (-1)^{|I_last|} ∏ⱼ ∫ β_{j, Iⱼ} X_{j+1} ᵗα_{j+1, I_{j+1}}`. -/
theorem berezin_exp_mul_sigmaCycle_of_even_card {K : Fin (N + 1) → Type*}
    [∀ j, Fintype (K j)] [∀ j, LinearOrder (K j)] (hG : ∀ j, Even (Fintype.card (G j)))
    (X : (j : Fin (N + 1)) → ExteriorAlgebra R (G j → R))
    (c : (j : Fin (N + 1)) → K j → R) (α : (j : Fin (N + 1)) → K j → (G j → R))
    (β : (j : Fin (N + 1)) → K j → (G (finRotate (N + 1) j) → R)) :
    berezin (Pi.basisFun R (Σₗ j, G j))
        (IsNilpotent.exp (∑ j, ∑ m, c j m • (ι R (sigmaEmb j (α j m)) *
            ι R (sigmaEmb (finRotate (N + 1) j) (β j m)))) *
          (List.ofFn fun j ↦ map (sigmaEmb j) (X j)).prod) =
      ∑ I : (j : Fin (N + 1)) → Finset (K j), (∏ j, ∏ m ∈ I j, c j m) *
        (-1) ^ (I (Fin.last N)).card *
        ∏ j, berezin (Pi.basisFun R (G (finRotate (N + 1) j)))
          (((I j).sort.map fun m ↦ ι R (β j m)).prod * X (finRotate (N + 1) j) *
            CliffordAlgebra.reverse (((I (finRotate (N + 1) j)).sort.map fun m ↦
              ι R (α (finRotate (N + 1) j) m)).prod)) := by
  rw [berezin_exp_mul_sigmaCycle_involute]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hb (j : Fin (N + 1)) := berezin_list_prod_mul_involute_iterate_mul
    (Pi.basisFun R (G (finRotate (N + 1) j))) (hG _) ((I j).sort.map (β j))
    ((I (finRotate (N + 1) j)).sort.map (α (finRotate (N + 1) j))) (X (finRotate (N + 1) j))
    (I (Fin.last N)).card
  simp only [List.map_map, Function.comp_def, List.length_map, Finset.length_sort] at hb
  simp only [hb, Finset.prod_mul_distrib, prod_neg_one_pow_card_add_card_finRotate, one_mul]

/-- **The transfer-matrix form of a Gaussian Berezin integral on a cycle of blocks of different
sizes, each with an even number of generators, for insertions of any parity**
(`berezin_exp_mul_sigmaCycle_of_even_card`): with block quadratic forms `Qⱼ`,
`∫ exp (∑ⱼ Qⱼ + ∑ⱼ ∑ₘ c_{j m} ι(α_{j m}) ι(β_{j m})) X₀ ⋯ X_N =
  ∑_I (∏ⱼ ∏_{m ∈ Iⱼ} c_{j m}) (-1)^{|I_last|} ∏ⱼ ∫ β_{j, Iⱼ} exp(Q_{j+1}) X_{j+1}
    ᵗα_{j+1, I_{j+1}}`. -/
theorem berezin_exp_add_mul_sigmaCycle {K : Fin (N + 1) → Type*} [∀ j, Fintype (K j)]
    [∀ j, LinearOrder (K j)]
    (Q : (j : Fin (N + 1)) → ExteriorAlgebra R (G j → R))
    (hQ : ∀ j, Q j ∈ ⋀[R]^2 (G j → R))
    (hG : ∀ j, Even (Fintype.card (G j))) (X : (j : Fin (N + 1)) → ExteriorAlgebra R (G j → R))
    (c : (j : Fin (N + 1)) → K j → R) (α : (j : Fin (N + 1)) → K j → (G j → R))
    (β : (j : Fin (N + 1)) → K j → (G (finRotate (N + 1) j) → R)) :
    berezin (Pi.basisFun R (Σₗ j, G j))
        (IsNilpotent.exp (∑ j, map (sigmaEmb j) (Q j) +
          ∑ j, ∑ m, c j m • (ι R (sigmaEmb j (α j m)) *
            ι R (sigmaEmb (finRotate (N + 1) j) (β j m)))) *
          (List.ofFn fun j ↦ map (sigmaEmb j) (X j)).prod) =
      ∑ I : (j : Fin (N + 1)) → Finset (K j), (∏ j, ∏ m ∈ I j, c j m) *
        (-1) ^ (I (Fin.last N)).card *
        ∏ j, berezin (Pi.basisFun R (G (finRotate (N + 1) j)))
          (((I j).sort.map fun m ↦ ι R (β j m)).prod *
            (IsNilpotent.exp (Q (finRotate (N + 1) j)) * X (finRotate (N + 1) j)) *
            CliffordAlgebra.reverse (((I (finRotate (N + 1) j)).sort.map fun m ↦
              ι R (α (finRotate (N + 1) j) m)).prod)) := by
  have hQn (j : Fin (N + 1)) : IsNilpotent (Q j) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun R (G j)) two_ne_zero (hQ j)
  have hQc (j : Fin (N + 1)) (y) : Commute (map (sigmaEmb j) (Q j)) y :=
    ((Subalgebra.mem_center_iff.1
      (mem_center_of_mem_exteriorPower_two (map_mem_exteriorPower _ (hQ j)))) y).symm
  have hQs : IsNilpotent (∑ j, map (sigmaEmb j) (Q j)) :=
    Commute.isNilpotent_sum (fun j _ ↦ (hQn j).map _) fun i j _ _ ↦ hQc i _
  have hC : IsNilpotent (∑ j, ∑ m, c j m • (ι R (sigmaEmb j (α j m)) *
      ι R (sigmaEmb (finRotate (N + 1) j) (β j m)))) := by
    have h := isNilpotent_sum_smul_ι_mul_ι (R := R) (Finset.univ : Finset (Σ j, K j))
      (fun p ↦ c p.1 p.2) (fun p ↦ sigmaEmb p.1 (α p.1 p.2))
      (fun p ↦ sigmaEmb (finRotate (N + 1) p.1) (β p.1 p.2))
    rw [Finset.univ_sigma_univ.symm, Finset.sum_sigma] at h
    exact h
  have hX' (j : Fin (N + 1)) : IsNilpotent.exp (map (sigmaEmb j) (Q j)) *
      map (sigmaEmb j) (X j) = map (sigmaEmb j) (IsNilpotent.exp (Q j) * X j) := by
    rw [map_mul, IsNilpotent.map_exp (hQn j)]
  rw [add_comm (∑ j, map (sigmaEmb j) (Q j)), IsNilpotent.exp_add_of_commute
      (Commute.sum_right _ _ _ fun j _ ↦ (hQc j _).symm) hC hQs, mul_assoc,
    IsNilpotent.exp_sum_eq_prod_ofFn _ (fun j ↦ (hQn j).map _) (fun i j ↦ hQc i _),
    List.prod_ofFn_mul_prod_ofFn_of_commute _ _
      (fun j y ↦ IsNilpotent.commute_exp_left (hQc j y))]
  simp only [hX']
  exact berezin_exp_mul_sigmaCycle_of_even_card hG (fun j ↦ IsNilpotent.exp (Q j) * X j) c α β

end Cycle

end ExteriorAlgebra
