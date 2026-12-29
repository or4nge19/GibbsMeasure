/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CrossingModeBasis
public import GibbsMeasure.Model.AbelianGauge.DiagonalTwoLayer

/-!
# The matrix of a two-layer monomial and its insertion

QED3.tex 31a47c5:3463–3498 (eq:diag-two-layer-matrix, eq:diag-two-layer-is-insertion).

* `AbelianGauge.linearIndependent_coverFields`, `linearIndependent_coverModes`: at a family of
  crossing bonds with distinct ends, the crossing modes and their reflected modes are linearly
  independent (QED3.tex 31a47c5:3466–3467).
* `AbelianGauge.diag_two_layer_matrix`: **[QED3, eq:diag-two-layer-matrix]** at the time link
  plane `t₀ + ½`: for every `Ψ` in the algebra of the fields at the two ends of the crossing bonds,
  `0 < w`, `|ρ| < 1`, there is a unique finite matrix `Υ` with
  `Ψ e^{-S_c^×(Λ)}|_{â = 0} = Ins_c[ω^{1/2} Υ ω^{1/2}]`.
* `AbelianGauge.diag_two_layer_matrix_mem_gaugeGrading`, `diag_two_layer_matrix_even`
  (:3473–3475): `Υ_Y` has grade `δ₀ + δ₁` and is even (`even_card_add_of_mem_gaugeGrading`).
* `AbelianGauge.diag_two_layer_is_insertion` (eq:diag-two-layer-is-insertion): `Y = G[k_Y^0]`.
* `AbelianGauge.diag_two_layer_principle_monomial`, `diag_two_layer_principle_monomial_sum`:
  reductions of prop:diag-two-layer-principle (:3557–3608) at the two-layer monomials and their
  finite sums to eq:diag-two-layer-gauss, for the transports `π Y` to every time direction
  `π e₀` (`obsIsometry`, :3213–3214, :3554–3555; `π = 1` is the first coordinate) (NOT the source
  statement, which is `diag_two_layer_principle`, DiagonalTwoLayerPolynomial).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge RandomField
open scoped ComplexConjugate

namespace ExteriorAlgebra

variable {N : Type*} [AddCommGroup N] [Module ℂ N] {I : Type*} [Fintype I] [LinearOrder I]

omit [LinearOrder I] in
/-- An element of the span of the modes generates an element of the range of `map modeEmb`. -/
theorem ι_mem_range_map_modeEmb {lo up : I → N} {v : N}
    (hv : v ∈ Submodule.span ℂ (Set.range fun m : I ⊕ₗ I ↦ Sum.elim lo up (ofLex m))) :
    ι ℂ v ∈ (map (modeEmb lo up)).range := by
  rw [← Fintype.range_linearCombination] at hv
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 hv
  exact (AlgHom.mem_range _).2 ⟨ι ℂ w, map_apply_ι _ _⟩

/-- **The inserted kernel of `g · ∏ g₁ · Υ`** (QED3.tex 31a47c5:3488–3489, "the Gaussian factors in
the insertion cancel"): for `k(B', B) = g(B', B) ∏_{b ∈ S} g₁(B'_b - B_b) Υ`,
`G[k](A', A, a) = g(A', A + d a) · modeEmb (α_a (Ins[ω^{1/2} Υ ω^{1/2}] e^{-∑ᵢ ωᵢ Θ(ζᵢ) ζᵢ}))`,
`α_a` the scaling of the reflected modes by the phases `φ(a)` (`blockScale`, `map_blockScale_ins`;
the crossing exponential is the insertion of a Fock weight, `ins_fockWeight_eq_exp_crossingSum`). -/
theorem crossingInsKernel_smul_gaussian {S P : Type*} [Fintype S] [AddCommGroup P]
    (lo up : I → N) (ω : I → ℝ) (φ : P → I → ℂ) (d : P →+ (S → ℝ))
    (g : (S → ℝ) → (S → ℝ) → ℂ) (Υ : Matrix (Finset I) (Finset I) ℂ) (A' A : S → ℝ) (a : P) :
    crossingInsKernel lo up ω φ d (fun B' B ↦ (g B' B *
      ((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (B' σ - B σ) : ℝ) : ℂ)) • Υ) A' A a =
      g A' (A + d a) • map (modeEmb lo up) (map (blockScale (Pi.basisFun ℂ (I ⊕ₗ I))
        (fun _ ↦ 1) (φ a)) (ins (Pi.basisFun ℂ (I ⊕ₗ I)) modeSwap
          (fockWeight (fun i ↦ (√(ω i) : ℂ)) * Υ * fockWeight (fun i ↦ (√(ω i) : ℂ))) *
          IsNilpotent.exp (-crossingSum (Pi.basisFun ℂ (I ⊕ₗ I)) fun i ↦ (ω i : ℂ)))) := by
  have hc : ∀ v : I → ℂ, fockWeight v * fockWeight (fun i ↦ (√(ω i) : ℂ)) =
      fockWeight (fun i ↦ (√(ω i) : ℂ)) * fockWeight v := fun v ↦ by
    rw [fockWeight_mul, fockWeight_mul, mul_comm]
  have hG : (∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (A' σ - (A + d a) σ)) =
      ∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (A' σ - A σ - d a σ) :=
    Finset.prod_congr rfl fun σ _ ↦ by rw [Pi.add_apply, sub_add_eq_sub_sub]
  have hpos : (∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (A' σ - A σ - d a σ)) ≠ 0 :=
    (Finset.prod_pos fun σ _ ↦ gaussianPDFReal_zero_one_pos _).ne'
  have e1 : IsNilpotent.exp (-crossingSum (Pi.basisFun ℂ (I ⊕ₗ I)) fun i ↦ (ω i : ℂ)) =
      ins (Pi.basisFun ℂ (I ⊕ₗ I)) modeSwap (fockWeight (-fun i ↦ (ω i : ℂ))) := by
    rw [← crossingSum_neg, ins_fockWeight_eq_exp_crossingSum modeSwap_basisFun_inr]
  have e2 : IsNilpotent.exp (-crossingSum (Pi.basisFun ℂ (I ⊕ₗ I)) fun i ↦ (ω i : ℂ) * φ a i) =
      ins (Pi.basisFun ℂ (I ⊕ₗ I)) modeSwap (fockWeight (-fun i ↦ (ω i : ℂ) * φ a i)) := by
    rw [← crossingSum_neg, ins_fockWeight_eq_exp_crossingSum modeSwap_basisFun_inr]
  have hF : fockWeight (fun _ ↦ (1 : ℂ)) * fockWeight (-fun i ↦ (ω i : ℂ)) * fockWeight (φ a) =
      fockWeight (-fun i ↦ (ω i : ℂ) * φ a i) := by
    rw [fockWeight_mul, fockWeight_mul]
    congr 1
    funext i
    simp only [Pi.mul_apply, Pi.neg_apply, one_mul, neg_mul]
  have hM : fockWeight (fun i ↦ (√(ω i) : ℂ)) * ((g A' (A + d a) *
      ((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (A' σ - (A + d a) σ) : ℝ) : ℂ)) • Υ) *
        fockWeight (φ a) * fockWeight (fun i ↦ (√(ω i) : ℂ)) =
      (g A' (A + d a) * ((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1
        (A' σ - A σ - d a σ) : ℝ) : ℂ)) • (fockWeight (fun _ ↦ (1 : ℂ)) *
          (fockWeight (fun i ↦ (√(ω i) : ℂ)) * Υ * fockWeight (fun i ↦ (√(ω i) : ℂ))) *
            fockWeight (φ a)) := by
    rw [hG, fockWeight_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [hc]
  have hR : map (blockScale (Pi.basisFun ℂ (I ⊕ₗ I)) (fun _ ↦ 1) (φ a))
      (ins (Pi.basisFun ℂ (I ⊕ₗ I)) modeSwap
        (fockWeight (fun i ↦ (√(ω i) : ℂ)) * Υ * fockWeight (fun i ↦ (√(ω i) : ℂ))) *
          IsNilpotent.exp (-crossingSum (Pi.basisFun ℂ (I ⊕ₗ I)) fun i ↦ (ω i : ℂ))) =
      ins (Pi.basisFun ℂ (I ⊕ₗ I)) modeSwap (fockWeight (fun _ ↦ (1 : ℂ)) *
          (fockWeight (fun i ↦ (√(ω i) : ℂ)) * Υ * fockWeight (fun i ↦ (√(ω i) : ℂ))) *
            fockWeight (φ a)) *
        IsNilpotent.exp (-crossingSum (Pi.basisFun ℂ (I ⊕ₗ I)) fun i ↦ (ω i : ℂ) * φ a i) := by
    rw [map_mul, e1, e2, map_blockScale_ins modeSwap_basisFun_inr,
      map_blockScale_ins modeSwap_basisFun_inr, hF]
  rw [crossingInsKernel, insKernel, RCLike.ofReal_eq_complex_ofReal, hM, ins_smul, smul_mul_assoc,
    smul_smul, hR, map_smul]
  congr 1
  rw [Complex.ofReal_inv, mul_comm (g A' (A + d a)), ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hpos), one_mul]

/-- **An ordered monomial of generators in `s` lies in the algebra generated by `s`**
(`prod_sort_ι_basis`). -/
theorem basis_exteriorAlgebra_mem_adjoin {R M ι' : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [LinearOrder ι'] (b : Module.Basis ι' R M) {Ψs : Finset ι'} {s : Set M}
    (h : ∀ g ∈ Ψs, b g ∈ s) : b.ExteriorAlgebra Ψs ∈ Algebra.adjoin R (ι R '' s) := by
  have e := prod_sort_ι_basis b (OrderIso.refl ι').toOrderEmbedding Ψs
  rw [show Ψs.map (OrderIso.refl ι').toOrderEmbedding.toEmbedding = Ψs from Finset.map_refl] at e
  rw [← e]
  refine Subalgebra.list_prod_mem _ fun x hx ↦ ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
  exact Algebra.subset_adjoin ⟨b g, h g ((Finset.mem_sort _).1 hg), rfl⟩

end ExteriorAlgebra

namespace AbelianGauge

open ExteriorAlgebra

section Cover

variable {n : ℕ} {s J : Type*} [Fintype s] [DecidableEq s] [Fintype J]

omit [Fintype s] [DecidableEq s] [Fintype J] in
/-- **The fields at the two ends of a family of bonds with distinct ends are linearly
independent**: `ψ(x_j)`, `ψ̄(x_j)`, `ψ(x'_j)`, `ψ̄(x'_j)` are distinct basis vectors. -/
theorem linearIndependent_coverFields (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2))
    (hx : Function.Injective
      (Sum.elim x fun j ↦ chamberNeighbor (AddMonoidHom.id _) (x j) (b j))) :
    LinearIndependent ℂ (Sum.elim (Sum.elim
      (fun p : J × s ↦ Finsupp.single (toLex ((x p.1, p.2), 0) : CoverGen n s) (1 : ℂ))
      (fun p : J × s ↦ Finsupp.single (toLex ((x p.1, p.2), 1) : CoverGen n s) (1 : ℂ)))
      (Sum.elim
        (fun p : J × s ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x p.1)
          (b p.1), p.2), 0) : CoverGen n s) (1 : ℂ))
        (fun p : J × s ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x p.1)
          (b p.1), p.2), 1) : CoverGen n s) (1 : ℂ)))) := by
  set e : (J × s ⊕ J × s) ⊕ (J × s ⊕ J × s) → CoverGen n s :=
    Sum.elim (Sum.elim (fun p ↦ toLex ((x p.1, p.2), 0)) (fun p ↦ toLex ((x p.1, p.2), 1)))
      (Sum.elim (fun p ↦ toLex ((chamberNeighbor (AddMonoidHom.id _) (x p.1) (b p.1), p.2), 0))
        (fun p ↦ toLex ((chamberNeighbor (AddMonoidHom.id _) (x p.1) (b p.1), p.2), 1))) with he
  have hxl : Function.Injective x := fun j j' h ↦
    Sum.inl_injective (hx (a₁ := Sum.inl j) (a₂ := Sum.inl j') h)
  have hxu : Function.Injective fun j ↦ chamberNeighbor (AddMonoidHom.id _) (x j) (b j) :=
    fun j j' h ↦ Sum.inr_injective (hx (a₁ := Sum.inr j) (a₂ := Sum.inr j') h)
  have hx' : ∀ j j', x j ≠ chamberNeighbor (AddMonoidHom.id _) (x j') (b j') := fun j j' h ↦
    Sum.inl_ne_inr (hx (a₁ := Sum.inl j) (a₂ := Sum.inr j') h)
  have hinj : Function.Injective e := by
    rintro ((⟨j, α⟩ | ⟨j, α⟩) | (⟨j, α⟩ | ⟨j, α⟩))
      ((⟨j', α'⟩ | ⟨j', α'⟩) | (⟨j', α'⟩ | ⟨j', α'⟩)) h <;>
      simp only [he, Sum.elim_inl, Sum.elim_inr, toLex_inj, Prod.mk.injEq] at h <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] <;>
      first
        | exact ⟨hxl h.1.1, h.1.2⟩
        | exact ⟨hxu h.1.1, h.1.2⟩
        | exact absurd h.2 (by decide)
        | exact absurd h.1.1 (hx' _ _)
        | exact absurd h.1.1.symm (hx' _ _)
  have h := (Finsupp.basisSingleOne (R := ℂ) (ι := CoverGen n s)).linearIndependent.comp e hinj
  convert h using 1
  funext p
  rcases p with (p | p) | (p | p) <;> simp [he, Finsupp.coe_basisSingleOne]

omit [Fintype J] in
/-- **The crossing modes and their reflected modes are linearly independent** at a family of
bonds with distinct ends (QED3.tex 31a47c5:3466–3467, `linearIndependent_modes`). -/
theorem linearIndependent_coverModes [Finite J]
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (b : J → Fin (n + 2))
    {V : Matrix s s ℂ} (hV : V * Vᴴ = 1) (ε : s → ℤˣ)
    (hx : Function.Injective
      (Sum.elim x fun j ↦ chamberNeighbor (AddMonoidHom.id _) (x j) (b j))) :
    LinearIndependent ℂ fun m : (J × Fin 2 × s) ⊕ₗ (J × Fin 2 × s) ↦ Sum.elim
      (loMode V ε (fun j α ↦ Finsupp.single (toLex ((x j, α), 0) : CoverGen n s) (1 : ℂ))
        (fun j α ↦ Finsupp.single (toLex ((x j, α), 1) : CoverGen n s) (1 : ℂ)))
      (upMode V
        (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α),
          0) : CoverGen n s) (1 : ℂ))
        (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α),
          1) : CoverGen n s) (1 : ℂ))) (ofLex m) :=
  linearIndependent_modes hV ε (linearIndependent_coverFields x b hx)

omit [Fintype J] in
/-- **Every field at the two ends of a bond is a combination of the crossing modes**
(`eq_sum_smul_loMode_one`, …): `ψ(x_j)`, `ψ̄(x_j)`, `ψ(x'_j)`, `ψ̄(x'_j)` lie in the span of the
modes and their reflections. -/
theorem single_mem_span_coverModes (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) {V : Matrix s s ℂ} (hV : V * Vᴴ = 1) (ε : s → ℤˣ) (j : J) (α : s)
    (t : Fin 2) :
    (Finsupp.single (toLex ((x j, α), t) : CoverGen n s) (1 : ℂ) ∈ Submodule.span ℂ
      (Set.range fun m : (J × Fin 2 × s) ⊕ₗ (J × Fin 2 × s) ↦ Sum.elim
        (loMode V ε (fun j α ↦ Finsupp.single (toLex ((x j, α), 0) : CoverGen n s) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 1) : CoverGen n s) (1 : ℂ)))
        (upMode V
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
            α), 0) : CoverGen n s) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
            α), 1) : CoverGen n s) (1 : ℂ))) (ofLex m))) ∧
    (Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), t) :
        CoverGen n s) (1 : ℂ) ∈ Submodule.span ℂ
      (Set.range fun m : (J × Fin 2 × s) ⊕ₗ (J × Fin 2 × s) ↦ Sum.elim
        (loMode V ε (fun j α ↦ Finsupp.single (toLex ((x j, α), 0) : CoverGen n s) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 1) : CoverGen n s) (1 : ℂ)))
        (upMode V
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
            α), 0) : CoverGen n s) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
            α), 1) : CoverGen n s) (1 : ℂ))) (ofLex m))) := by
  have klo : ∀ (v : CoverGen n s →₀ ℂ) (c : s → ℂ) (g : Fin 2), v = ∑ k, c k • loMode V ε
      (fun j α ↦ Finsupp.single (toLex ((x j, α), 0) : CoverGen n s) (1 : ℂ))
      (fun j α ↦ Finsupp.single (toLex ((x j, α), 1) : CoverGen n s) (1 : ℂ)) (j, g, k) →
      v ∈ Submodule.span ℂ (Set.range fun m : (J × Fin 2 × s) ⊕ₗ (J × Fin 2 × s) ↦ Sum.elim
        (loMode V ε (fun j α ↦ Finsupp.single (toLex ((x j, α), 0) : CoverGen n s) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 1) : CoverGen n s) (1 : ℂ)))
        (upMode V
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
            α), 0) : CoverGen n s) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
            α), 1) : CoverGen n s) (1 : ℂ))) (ofLex m)) := by
    rintro v c g rfl
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨toLex (Sum.inl (j, g, k)), rfl⟩)
  have kup : ∀ (v : CoverGen n s →₀ ℂ) (c : s → ℂ) (g : Fin 2), v = ∑ k, c k • upMode V
      (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
        α), 0) : CoverGen n s) (1 : ℂ))
      (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
        α), 1) : CoverGen n s) (1 : ℂ)) (j, g, k) →
      v ∈ Submodule.span ℂ (Set.range fun m : (J × Fin 2 × s) ⊕ₗ (J × Fin 2 × s) ↦ Sum.elim
        (loMode V ε (fun j α ↦ Finsupp.single (toLex ((x j, α), 0) : CoverGen n s) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 1) : CoverGen n s) (1 : ℂ)))
        (upMode V
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
            α), 0) : CoverGen n s) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
            α), 1) : CoverGen n s) (1 : ℂ))) (ofLex m)) := by
    rintro v c g rfl
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨toLex (Sum.inr (j, g, k)), rfl⟩)
  have hu0 := eq_sum_smul_upMode_zero hV
    (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
      α), 0) : CoverGen n s) (1 : ℂ))
    (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
      α), 1) : CoverGen n s) (1 : ℂ)) j α
  have hu1 := eq_sum_smul_upMode_one hV
    (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
      α), 0) : CoverGen n s) (1 : ℂ))
    (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
      α), 1) : CoverGen n s) (1 : ℂ)) j α
  have hl0 := eq_sum_smul_loMode_zero hV ε
    (fun j α ↦ Finsupp.single (toLex ((x j, α), 0) : CoverGen n s) (1 : ℂ))
    (fun j α ↦ Finsupp.single (toLex ((x j, α), 1) : CoverGen n s) (1 : ℂ)) j α
  have hl1 := eq_sum_smul_loMode_one hV ε
    (fun j α ↦ Finsupp.single (toLex ((x j, α), 0) : CoverGen n s) (1 : ℂ))
    (fun j α ↦ Finsupp.single (toLex ((x j, α), 1) : CoverGen n s) (1 : ℂ)) j α
  fin_cases t
  · exact ⟨klo _ _ 1 hl1, kup _ _ 0 hu0⟩
  · exact ⟨klo _ _ 0 hl0, kup _ _ 1 hu1⟩

/-- **The algebra of the fields at the two ends of the bonds lies in the image of the mode
algebra** (`single_mem_span_coverModes`). -/
theorem mem_range_map_modeEmb_of_mem_adjoin
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (b : J → Fin (n + 2))
    {V : Matrix s s ℂ} (hV : V * Vᴴ = 1) (ε : s → ℤˣ)
    {Ψ : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (hΨ : Ψ ∈ Algebra.adjoin ℂ (ι ℂ '' {v | ∃ j α t,
      v = Finsupp.single (toLex ((x j, α), t) : CoverGen n s) (1 : ℂ) ∨
      v = Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), t) :
        CoverGen n s) (1 : ℂ)})) :
    Ψ ∈ (map (modeEmb
      (loMode V ε (fun j α ↦ Finsupp.single (toLex ((x j, α), 0) : CoverGen n s) (1 : ℂ))
        (fun j α ↦ Finsupp.single (toLex ((x j, α), 1) : CoverGen n s) (1 : ℂ)))
      (upMode V
        (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α),
          0) : CoverGen n s) (1 : ℂ))
        (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α),
          1) : CoverGen n s) (1 : ℂ))))).range := by
  refine Algebra.adjoin_le ?_ hΨ
  rintro _ ⟨v, ⟨j, α, t, rfl | rfl⟩, rfl⟩
  · exact ι_mem_range_map_modeEmb (single_mem_span_coverModes x b hV ε j α t).1
  · exact ι_mem_range_map_modeEmb (single_mem_span_coverModes x b hV ε j α t).2

omit [Fintype s] [DecidableEq s] in
/-- **The upper end of a crossing bond at the time link plane** lies over `(t₀ + 1, y)`: for a
crossing chamber label (`r.left 0 = 1`, `r.right⁻¹ 0 = 0`) the neighbour of type `n + 1` of
`(t₀, y; r)` has photon site `(t₀ + 1, y)` (`chamberNeighbor_last_fst`). -/
theorem chamberNeighbor_last_fst_cons (t₀ : ℤ) (y : Fin n → ℤ) {r : SignedPerm (Fin (n + 1))}
    (hl : r.left 0 = 1) (hr : r.right⁻¹ 0 = 0) :
    (chamberNeighbor (AddMonoidHom.id _) ((Fin.cons t₀ y : Fin (n + 1) → ℤ), r)
      (Fin.last (n + 1))).1 = Fin.cons (t₀ + 1) y := by
  have h0 : r.right 0 = 0 := (Equiv.Perm.inv_eq_iff_eq.1 hr).symm
  rw [chamberNeighbor_last_fst]
  dsimp only
  rw [h0, hl]
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Fin.cons_zero, AddMonoidHom.id_apply, Units.val_one, one_smul, Pi.add_apply,
      Pi.single_eq_same]
  · simp [Fin.succ_ne_zero]

omit [Fintype J] in
/-- **The ends of the crossing bonds at the time link plane are distinct**: for crossing chamber
labels (`r.left 0 = 1`, `r.right⁻¹ 0 = 0`) and distinct `(y_j, r_j)`, the lower ends
`(t₀, y_j; r_j)` and the upper ends (photon site `(t₀ + 1, y_j)`) are pairwise distinct. -/
theorem injective_sumElim_timeCrossing (t₀ : ℤ) (yJ : J → Fin n → ℤ)
    (rJ : J → SignedPerm (Fin (n + 1))) (hl : ∀ j, (rJ j).left 0 = 1)
    (hr : ∀ j, (rJ j).right⁻¹ 0 = 0) (hJ : Function.Injective fun j ↦ (yJ j, rJ j)) :
    Function.Injective (Sum.elim (fun j ↦ ((Fin.cons t₀ (yJ j) : Fin (n + 1) → ℤ), rJ j))
      fun j ↦ chamberNeighbor (AddMonoidHom.id _) ((Fin.cons t₀ (yJ j) : Fin (n + 1) → ℤ), rJ j)
        (Fin.last (n + 1))) := by
  have h0 : ∀ j, (chamberNeighbor (AddMonoidHom.id _) ((Fin.cons t₀ (yJ j) : Fin (n + 1) → ℤ),
      rJ j) (Fin.last (n + 1))).1 0 = t₀ + 1 := fun j ↦ by
    rw [chamberNeighbor_last_fst_cons t₀ (yJ j) (hl j) (hr j), Fin.cons_zero]
  refine Function.Injective.sumElim (fun j j' h ↦ hJ ?_) (fun j j' h ↦ hJ ?_) fun j j' h ↦ ?_
  · simp only [Prod.mk.injEq, Fin.cons_inj] at h ⊢
    exact ⟨h.1.2, h.2⟩
  · have h' := (chamberNeighbor_involutive (AddMonoidHom.id _) (Fin.last (n + 1))).injective h
    simp only [Prod.mk.injEq, Fin.cons_inj] at h' ⊢
    exact ⟨h'.1.2, h'.2⟩
  · have h' := congrArg (fun z ↦ z.1 0) h
    simp only [Fin.cons_zero] at h'
    rw [h0 j'] at h'
    omega

variable [LinearOrder (J × Fin 2 × s)]

/-- **[QED3, eq:diag-two-layer-matrix] at a family of bonds with distinct ends** (QED3.tex
31a47c5:3463–3475): for unitary `V`, positive weights `ω` and `Ψ` in the algebra of the fields at
the two ends of the bonds, there is a unique finite matrix `Υ` with
`Ψ e^{∑ᵢ ωᵢ Θ(ζᵢ) ζᵢ} = Ins_c[ω^{1/2} Υ ω^{1/2}]`, `Ins_c[T] = modeEmb (Ins[T])`
(`existsUnique_mul_exp_eq_map_modeEmb_ins`, `linearIndependent_coverModes`). -/
theorem existsUnique_coverModes_ins (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) {V : Matrix s s ℂ} (hV : V * Vᴴ = 1) (ε : s → ℤˣ)
    (hx : Function.Injective
      (Sum.elim x fun j ↦ chamberNeighbor (AddMonoidHom.id _) (x j) (b j)))
    {ω : J × Fin 2 × s → ℝ} (hω : ∀ i, 0 < ω i) {Ψ : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (hΨ : Ψ ∈ Algebra.adjoin ℂ (ι ℂ '' {v | ∃ j α t,
      v = Finsupp.single (toLex ((x j, α), t) : CoverGen n s) (1 : ℂ) ∨
      v = Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), t) :
        CoverGen n s) (1 : ℂ)})) :
    ∃! Υ : Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ,
      Ψ * IsNilpotent.exp (∑ i, (ω i : ℂ) •
        (ι ℂ (loMode V ε (fun j α ↦ Finsupp.single (toLex ((x j, α), 0) : CoverGen n s) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 1) : CoverGen n s) (1 : ℂ)) i) *
        ι ℂ (upMode V
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
            α), 0) : CoverGen n s) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
            α), 1) : CoverGen n s) (1 : ℂ)) i))) =
        map (modeEmb
          (loMode V ε (fun j α ↦ Finsupp.single (toLex ((x j, α), 0) : CoverGen n s) (1 : ℂ))
            (fun j α ↦ Finsupp.single (toLex ((x j, α), 1) : CoverGen n s) (1 : ℂ)))
          (upMode V
            (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
              α), 0) : CoverGen n s) (1 : ℂ))
            (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
              α), 1) : CoverGen n s) (1 : ℂ))))
          (ins (Pi.basisFun ℂ ((J × Fin 2 × s) ⊕ₗ (J × Fin 2 × s))) modeSwap
            (fockWeight (fun i ↦ (√(ω i) : ℂ)) * Υ * fockWeight (fun i ↦ (√(ω i) : ℂ)))) :=
  existsUnique_mul_exp_eq_map_modeEmb_ins
    (map_modeEmb_injective (linearIndependent_coverModes x b hV ε hx)) hω
    (mem_range_map_modeEmb_of_mem_adjoin x b hV ε hΨ)

/-- **The charge of the matrix of a monomial** (QED3.tex 31a47c5:3473–3475, "its nonzero entries
have `𝔮(I) - 𝔮(J) = 𝔮₋ + 𝔮₊`"): if both ends of each bond lie over the spatial site `y_j`, the
matrix `Υ` of an ordered monomial `Ψ` (`existsUnique_coverModes_ins`) satisfies
`u(a) Υ = e^{iq⟨λ_a, 𝔮(Ψ)⟩} Υ u(a)` for every real spatial gauge `a`, with `λ_a` its extension
constant in time and `u(a) = diag(∏_{i ∈ I} e^{iq𝔮(i) a(y_i)})`. The diagonal map of the fields
with the charge weights `e^{±iqλ_a}` scales `Ψ` by `e^{iq⟨λ_a, 𝔮(Ψ)⟩}` (`map_basis_eq_prod_smul`),
the reflected modes by `u(a)⁻¹` and the modes by `u(a)` (`coverScale_loMode`,
`coverScale_upMode`), so it fixes the crossing sum (`fockWeight_mul_mul_fockWeight_eq_smul`). -/
theorem fockWeight_mul_coverModes_ins_eq
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (b : J → Fin (n + 2))
    {V : Matrix s s ℂ} (hV : V * Vᴴ = 1) (ε : s → ℤˣ)
    (hx : Function.Injective
      (Sum.elim x fun j ↦ chamberNeighbor (AddMonoidHom.id _) (x j) (b j)))
    {ω : J × Fin 2 × s → ℝ} (hω : ∀ i, 0 < ω i) (yJ : J → Fin n → ℤ)
    (hxy : ∀ j, Fin.tail (x j).1 = yJ j)
    (hx'y : ∀ j, Fin.tail (chamberNeighbor (AddMonoidHom.id _) (x j) (b j)).1 = yJ j) (q : ℝ)
    {Ψs : Finset (CoverGen n s)} {Υ : Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hΥ : (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
        (CoverGen n s →₀ ℂ)).ExteriorAlgebra Ψs * IsNilpotent.exp (∑ i, (ω i : ℂ) •
        (ι ℂ (loMode V ε (fun j α ↦ Finsupp.single (toLex ((x j, α), 0) : CoverGen n s) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex ((x j, α), 1) : CoverGen n s) (1 : ℂ)) i) *
        ι ℂ (upMode V
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
            α), 0) : CoverGen n s) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
            α), 1) : CoverGen n s) (1 : ℂ)) i))) =
        map (modeEmb
          (loMode V ε (fun j α ↦ Finsupp.single (toLex ((x j, α), 0) : CoverGen n s) (1 : ℂ))
            (fun j α ↦ Finsupp.single (toLex ((x j, α), 1) : CoverGen n s) (1 : ℂ)))
          (upMode V
            (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
              α), 0) : CoverGen n s) (1 : ℂ))
            (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j),
              α), 1) : CoverGen n s) (1 : ℂ))))
          (ins (Pi.basisFun ℂ ((J × Fin 2 × s) ⊕ₗ (J × Fin 2 × s))) modeSwap
            (fockWeight (fun i ↦ (√(ω i) : ℂ)) * Υ * fockWeight (fun i ↦ (√(ω i) : ℂ)))))
    (a : CubicalCell (Fin n → ℤ) (Fin n) 0 → ℝ) :
    fockWeight (fun i : J × Fin 2 × s ↦ Complex.exp
        (((q * ((modeCharge i : ℝ) * a (vertexEquiv (yJ i.1))) : ℝ) : ℂ) * Complex.I)) * Υ =
      Complex.exp (((q * chargePairing (fun v ↦ a (vertexEquiv (Fin.tail (vertexEquiv.symm v))))
          Ψs : ℝ) : ℂ) * Complex.I) •
        (Υ * fockWeight (fun i : J × Fin 2 × s ↦ Complex.exp
          (((q * ((modeCharge i : ℝ) * a (vertexEquiv (yJ i.1))) : ℝ) : ℂ) * Complex.I))) := by
  set c : CoverGen n s → ℂ := fun g ↦ Complex.exp (((q * (![1, -1] (ofLex g).2 *
    a (vertexEquiv (Fin.tail (vertexEquiv.symm (vertexEquiv (ofLex g).1.1.1))))) : ℝ) : ℂ) *
      Complex.I) with hc
  set κ₀ : J → ℂ := fun j ↦ Complex.exp (((q * a (vertexEquiv (yJ j)) : ℝ) : ℂ) * Complex.I)
    with hκ₀
  set κ₁ : J → ℂ := fun j ↦ Complex.exp (((q * -a (vertexEquiv (yJ j)) : ℝ) : ℂ) * Complex.I)
    with hκ₁
  have hcx : ∀ (z : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (α : s) (t : Fin 2),
      c (toLex ((z, α), t)) = Complex.exp (((q * (![1, -1] t * a (vertexEquiv (Fin.tail z.1))) :
        ℝ) : ℂ) * Complex.I) := fun z α t ↦ by
    simp only [hc, ofLex_toLex, Equiv.symm_apply_apply]
  have h₀ : ∀ j α, c (toLex ((x j, α), 0)) = κ₀ j := fun j α ↦ by
    rw [hcx, hxy]
    simp [hκ₀]
  have h₁ : ∀ j α, c (toLex ((x j, α), 1)) = κ₁ j := fun j α ↦ by
    rw [hcx, hxy]
    simp [hκ₁]
  have h₀' : ∀ j α, c (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), 0)) =
      κ₀ j := fun j α ↦ by
    rw [hcx, hx'y]
    simp [hκ₀]
  have h₁' : ∀ j α, c (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), 1)) =
      κ₁ j := fun j α ↦ by
    rw [hcx, hx'y]
    simp [hκ₁]
  have hlo := coverScale_loMode (c := c) x h₀ h₁ V ε
  have hup := coverScale_upMode (c := c) (fun j ↦ chamberNeighbor (AddMonoidHom.id _) (x j) (b j))
    h₀' h₁' V
  have hκ : ∀ j, κ₁ j * κ₀ j = 1 := fun j ↦ by
    rw [hκ₀, hκ₁, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  have hlu : ∀ i : J × Fin 2 × s, (if i.2.1 = 0 then κ₁ i.1 else κ₀ i.1) *
      (if i.2.1 = 0 then κ₀ i.1 else κ₁ i.1) = 1 := fun i ↦ by
    split_ifs
    · exact hκ i.1
    · rw [mul_comm]
      exact hκ i.1
  have hbasis : map (coverScale c)
      ((Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ (CoverGen n s →₀ ℂ)).ExteriorAlgebra
        Ψs) = (∏ g ∈ Ψs, c g) •
      (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ (CoverGen n s →₀ ℂ)).ExteriorAlgebra
        Ψs := map_basis_eq_prod_smul _ (fun g ↦ by
    simp only [Finsupp.coe_basisSingleOne]
    rw [coverScale_single, one_mul, Finsupp.smul_single, smul_eq_mul, mul_one]) Ψs
  have key := fockWeight_mul_mul_fockWeight_eq_smul
    (map_modeEmb_injective (linearIndependent_coverModes x b hV ε hx)) hω hlo hup hlu hbasis hΥ
  have hu : (fun i : J × Fin 2 × s ↦ if i.2.1 = 0 then κ₀ i.1 else κ₁ i.1) = fun i ↦
      Complex.exp (((q * ((modeCharge i : ℝ) * a (vertexEquiv (yJ i.1))) : ℝ) : ℂ) *
        Complex.I) := funext fun i ↦ by
    unfold modeCharge
    split_ifs <;> simp [hκ₀, hκ₁]
  have hprod : ∏ g ∈ Ψs, c g = Complex.exp (((q * chargePairing
      (fun v ↦ a (vertexEquiv (Fin.tail (vertexEquiv.symm v)))) Ψs : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_sum]
    congr 1
    simp only [chargePairing, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    rfl
  have hLU : fockWeight (fun i : J × Fin 2 × s ↦ if i.2.1 = 0 then κ₁ i.1 else κ₀ i.1) *
      fockWeight (fun i : J × Fin 2 × s ↦ if i.2.1 = 0 then κ₀ i.1 else κ₁ i.1) = 1 := by
    rw [fockWeight_mul]
    have h1 : ((fun i : J × Fin 2 × s ↦ if i.2.1 = 0 then κ₁ i.1 else κ₀ i.1) *
        fun i : J × Fin 2 × s ↦ if i.2.1 = 0 then κ₀ i.1 else κ₁ i.1) = fun _ ↦ 1 :=
      funext fun i ↦ hlu i
    rw [h1, fockWeight_one]
  rw [← hu, ← hprod]
  calc _ = fockWeight (fun i : J × Fin 2 × s ↦ if i.2.1 = 0 then κ₀ i.1 else κ₁ i.1) * Υ *
        (fockWeight (fun i : J × Fin 2 × s ↦ if i.2.1 = 0 then κ₁ i.1 else κ₀ i.1) *
          fockWeight (fun i : J × Fin 2 × s ↦ if i.2.1 = 0 then κ₀ i.1 else κ₁ i.1)) := by
        rw [hLU, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, key, Matrix.smul_mul]

end Cover

section Parity

variable {ι : Type*} [LinearOrder ι] {S Λ' : Type*} [Fintype S] [LinearOrder Λ'] [Fintype Λ']

/-- **A Fock matrix of a gauge grade is even when the mode charges are `±1`** (the step "and is
even" of QED3.tex 31a47c5:3474–3475): if `q ≠ 0`, every charge `c l` is `±1` and `Υ` has grade `δ`
for the gauge unitaries `u(a)` of the local modes (`gaugeGrading`, the potentials read on the
links `s` by `linkCoboundary`), then `Υ_{IJ} ≠ 0` implies that `#I + #J` is even: at the constant
gauge `a = π/q`, `d a = 0` and `u(a) = diag((-1)^{#I})`. -/
theorem even_card_add_of_mem_gaugeGrading {q : ℝ} (hq : q ≠ 0)
    {site : Λ' → CubicalCell (ι → ℤ) ι 0} {c : Λ' → ℤ} (hc : ∀ l, c l = 1 ∨ c l = -1)
    {s : S → CubicalCell (ι → ℤ) ι 1} {δ : EuclideanSpace ℝ S}
    {Υ : Matrix (Finset Λ') (Finset Λ') ℂ}
    (hΥ : Matrix.toEuclideanCLM (𝕜 := ℂ) Υ ∈
      gaugeGrading (fockGauge q site c) (linkCoboundary 0 s).toAddMonoidHom δ)
    {I J : Finset Λ'} (hIJ : Υ I J ≠ 0) : Even (I.card + J.card) := by
  have hexp : ∀ l, Complex.exp ((((c l : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) = -1 := fun l ↦ by
    rcases hc l with h | h <;> simp [h, Complex.exp_pi_mul_I, Complex.exp_neg_pi_mul_I]
  have hD : ∀ K : Finset Λ', Complex.exp ((fockGaugePhase q site c
      (fun _ ↦ Real.pi / q) K : ℂ) * Complex.I) = (-1) ^ K.card := fun K ↦ by
    have hr : fockGaugePhase q site c (fun _ ↦ Real.pi / q) K = ∑ l ∈ K, (c l : ℝ) * Real.pi := by
      simp only [fockGaugePhase, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      field_simp
    rw [hr, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
      Finset.prod_congr rfl fun l _ ↦ hexp l, Finset.prod_const]
  have h0 : inner ℝ δ ((linkCoboundary 0 s).toAddMonoidHom fun _ ↦ Real.pi / q) = 0 := by
    rw [LinearMap.toAddMonoidHom_coe, linkCoboundary, LinearMap.comp_apply, inner_linkRead]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    obtain ⟨⟨x, μ⟩, hx⟩ := linkEquiv.surjective (s σ)
    rw [coboundaryₗ_apply, ← hx, coboundary_zero_apply, sub_self, mul_zero]
  have ha := (mem_gaugeGrading.1 hΥ) fun _ ↦ Real.pi / q
  rw [h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at ha
  unfold fockGauge at ha
  rw [← map_mul, ← map_mul] at ha
  have he := congrArg (fun M : Matrix (Finset Λ') (Finset Λ') ℂ ↦ M I J) (EquivLike.injective _ ha)
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, hD] at he
  have h1 : ((-1 : ℂ) ^ I.card) = (-1) ^ J.card :=
    mul_right_cancel₀ hIJ (he.trans (mul_comm _ _))
  refine (neg_one_pow_eq_one_iff_even (R := ℂ) (by norm_num)).1 ?_
  rw [pow_add, h1, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

end Parity

/-! ### The time link plane -/

section Time

variable {J S : Type*} [Fintype J] [Fintype S] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))]

/-- The source frame `H ⊕ H` is unitary: `V Vᴴ = 1`. -/
theorem hadamardUnitaryDouble_mul_conjTranspose :
    (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.1 hadamardUnitaryDouble.2

/-- **[QED3, eq:diag-two-layer-matrix]** (QED3.tex 31a47c5:3463–3475, the matrix `Υ_Y`) at the
time link plane `c = t₀ + ½` and the source crossing placement of `coverLatticeInsKernel`: bonds
`x_j = (t₀, y_j; r_j) → x'_j` of type `3` with crossing labels (`r_j.left 0 = 1`,
`r_j.right⁻¹ 0 = 0`) and distinct `(y_j, r_j)`, the frame `V = H ⊕ H` of `γ₀`, its signs `ε` and
the weights `ωᵢ = (w/2)(1 ∓ ε ρ)` (`modeWeight`). For `0 < w`, `|ρ| < 1` and every `Ψ` in the
algebra of the fields at the two ends of the bonds there is a unique finite matrix `Υ` with
`Ψ e^{-S_c^×(Λ)}|_{â = 0} = Ins_c[ω^{1/2} Υ ω^{1/2}]`; here
`-S_c^×(Λ)|_{â = 0} = ∑ᵢ ωᵢ Θ(ζᵢ) ζᵢ` (prop:reg-crossing-expansion,
`chamberCrossingAction_eq_sum`, at trivial link phases) and `Ins_c[T] = modeEmb (Ins[T])` is the
insertion of `coverLatticeInsKernel`. The source asks `0 < ρ < 1`; `|ρ| < 1` suffices. -/
theorem diag_two_layer_matrix (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
    (hl : ∀ j, (rJ j).left 0 = 1) (hr : ∀ j, (rJ j).right⁻¹ 0 = 0)
    (hJ : Function.Injective fun j ↦ (yJ j, rJ j)) {w : Fin 4 → ℝ} (hw : 0 < w (Fin.last 3))
    {ρ : ℝ} (hρ : |ρ| < 1) {Ψ : ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hΨ : Ψ ∈ Algebra.adjoin ℂ (ι ℂ '' {v | ∃ j α t,
      v = Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), t) :
        CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ) ∨
      v = Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (Fin.cons t₀ (yJ j), rJ j)
        (Fin.last 3), α), t) : CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ)})) :
    ∃! Υ : Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ,
      Ψ * IsNilpotent.exp (∑ i, (modeWeight (fun _ ↦ w (Fin.last 3)) ρ
          (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)) i : ℂ) •
        (ι ℂ (loMode hadamardUnitaryDouble
          (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
          (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 0) :
            CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 1) :
            CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ)) i) *
        ι ℂ (upMode hadamardUnitaryDouble
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
            (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), 0) : CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
            (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), 1) : CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
          i))) =
        map (modeEmb
          (loMode hadamardUnitaryDouble
            (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
            (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 0) :
              CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
            (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 1) :
              CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ)))
          (upMode hadamardUnitaryDouble
            (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
              (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), 0) : CoverGen 2 (Fin 2 ⊕ Fin 2))
              (1 : ℂ))
            (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
              (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), 1) : CoverGen 2 (Fin 2 ⊕ Fin 2))
              (1 : ℂ))))
          (ins (Pi.basisFun ℂ ((J × Fin 2 × (Fin 2 ⊕ Fin 2)) ⊕ₗ (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
            modeSwap (fockWeight (fun i ↦ (√(modeWeight (fun _ ↦ w (Fin.last 3)) ρ
              (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
                i) : ℂ)) * Υ * fockWeight (fun i ↦ (√(modeWeight (fun _ ↦ w (Fin.last 3)) ρ
              (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
                i) : ℂ)))) :=
  existsUnique_coverModes_ins (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3)
    hadamardUnitaryDouble_mul_conjTranspose _
    (injective_sumElim_timeCrossing t₀ yJ rJ hl hr hJ)
    (modeWeight_pos (fun _ ↦ hw) hρ _) hΨ

/-- **The charge of `Υ_Y`** (QED3.tex 31a47c5:3473–3475, "Thus `Υ_Y` has charge
`q⁻¹ d_s*(δ₀ + δ₁)`") at the time link plane and the source placement of
`diag_two_layer_matrix`: if `d_s*δ = q 𝔮(Ψ)` for the ordered monomial `Ψ` (in the pairing form
`⟨δ, d_s a⟩ = q ⟨λ_a, 𝔮(Ψ)⟩` for every real spatial gauge `a`, `λ_a` its extension constant in
time; at `δ = δ₀ + δ₁` this is the sum of the two equations of eq:diag-two-layer-gauss), then
every matrix `Υ` of eq:diag-two-layer-matrix for `Ψ` has grade `δ` for the gauge unitaries,
`u(a) Υ = e^{i⟨δ, d_s a⟩} Υ u(a)` (`gaugeGrading`; the hypothesis `hΥ` of
`diag_two_layer_principle_kernel`). -/
theorem diag_two_layer_matrix_mem_gaugeGrading
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
    (hl : ∀ j, (rJ j).left 0 = 1) (hr : ∀ j, (rJ j).right⁻¹ 0 = 0)
    (hJ : Function.Injective fun j ↦ (yJ j, rJ j)) {w : Fin 4 → ℝ} (hw : 0 < w (Fin.last 3))
    {ρ : ℝ} (hρ : |ρ| < 1) (q : ℝ) (L : S → (Fin 2 → ℤ) × Fin 2)
    {Ψs : Finset (CoverGen 2 (Fin 2 ⊕ Fin 2))} {δ : EuclideanSpace ℝ S}
    (hδ : ∀ a : CubicalCell (Fin 2 → ℤ) (Fin 2) 0 → ℝ,
      inner ℝ δ (linkCoboundary 0 (fun σ ↦ linkEquiv (L σ)) a) =
        q * chargePairing (fun v ↦ a (vertexEquiv (Fin.tail (vertexEquiv.symm v)))) Ψs)
    {Υ : Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ}
    (hΥ : (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
        (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra Ψs *
      IsNilpotent.exp (∑ i, (modeWeight (fun _ ↦ w (Fin.last 3)) ρ
        (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)) i : ℂ) •
        (ι ℂ (loMode hadamardUnitaryDouble
          (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
          (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 0) :
            CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 1) :
            CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ)) i) *
        ι ℂ (upMode hadamardUnitaryDouble
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
            (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), 0) : CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
            (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), 1) : CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
          i))) =
        map (modeEmb
          (loMode hadamardUnitaryDouble
            (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
            (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 0) :
              CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
            (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 1) :
              CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ)))
          (upMode hadamardUnitaryDouble
            (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
              (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), 0) : CoverGen 2 (Fin 2 ⊕ Fin 2))
              (1 : ℂ))
            (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
              (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), 1) : CoverGen 2 (Fin 2 ⊕ Fin 2))
              (1 : ℂ))))
          (ins (Pi.basisFun ℂ ((J × Fin 2 × (Fin 2 ⊕ Fin 2)) ⊕ₗ (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
            modeSwap (fockWeight (fun i ↦ (√(modeWeight (fun _ ↦ w (Fin.last 3)) ρ
              (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
                i) : ℂ)) * Υ * fockWeight (fun i ↦ (√(modeWeight (fun _ ↦ w (Fin.last 3)) ρ
                  (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
                i) : ℂ))))) :
    (@Matrix.toEuclideanCLM ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
      (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
        (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))) Υ ∈
      gaugeGrading (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1))
        ExteriorAlgebra.modeCharge)
        (linkCoboundary 0 (fun σ ↦ linkEquiv (L σ))).toAddMonoidHom δ := by
  refine mem_gaugeGrading.2 fun a ↦ ?_
  have key := fockWeight_mul_coverModes_ins_eq (fun j ↦ (Fin.cons t₀ (yJ j), rJ j))
    (fun _ ↦ Fin.last 3) hadamardUnitaryDouble_mul_conjTranspose _
    (injective_sumElim_timeCrossing t₀ yJ rJ hl hr hJ) (modeWeight_pos (fun _ ↦ hw) hρ _) yJ
    (fun j ↦ Fin.tail_cons _ _)
    (fun j ↦ by rw [chamberNeighbor_last_fst_cons t₀ (yJ j) (hl j) (hr j), Fin.tail_cons]) q hΥ a
  have hd : (Matrix.diagonal fun A : Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)) ↦ Complex.exp
      ((fockGaugePhase q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1))
        ExteriorAlgebra.modeCharge a A : ℂ) * Complex.I)) =
      fockWeight (fun i : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ Complex.exp
        (((q * ((modeCharge i : ℝ) * a (vertexEquiv (yJ i.1))) : ℝ) : ℂ) * Complex.I)) := by
    unfold fockWeight fockGaugePhase
    congr 1
    funext A
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  have hδ' : (inner ℝ δ ((linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom a) : ℂ) =
      ((q * chargePairing (fun v ↦ a (vertexEquiv (Fin.tail (vertexEquiv.symm v)))) Ψs : ℝ) :
        ℂ) := by
    rw [LinearMap.toAddMonoidHom_coe, hδ a]
  unfold fockGauge
  rw [hd, ← map_mul, key, map_smul, map_mul, hδ']

/-- **[QED3, eq:diag-two-layer-matrix], "and is even"** (QED3.tex 31a47c5:3474–3475) at the time
link plane and the source placement of `diag_two_layer_matrix`: for `q ≠ 0`, every matrix `Υ` of
eq:diag-two-layer-matrix for an ordered monomial `Ψ` with `d_s*δ = q 𝔮(Ψ)` (the hypothesis of
`diag_two_layer_matrix_mem_gaugeGrading`) is even, `Υ_{IJ} ≠ 0 ⇒ #I + #J` even
(`even_card_add_of_mem_gaugeGrading`; the mode charges `𝔮 = ±1`). -/
theorem diag_two_layer_matrix_even
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
    (hl : ∀ j, (rJ j).left 0 = 1) (hr : ∀ j, (rJ j).right⁻¹ 0 = 0)
    (hJ : Function.Injective fun j ↦ (yJ j, rJ j)) {w : Fin 4 → ℝ} (hw : 0 < w (Fin.last 3))
    {ρ : ℝ} (hρ : |ρ| < 1) {q : ℝ} (hq : q ≠ 0) (L : S → (Fin 2 → ℤ) × Fin 2)
    {Ψs : Finset (CoverGen 2 (Fin 2 ⊕ Fin 2))} {δ : EuclideanSpace ℝ S}
    (hδ : ∀ a : CubicalCell (Fin 2 → ℤ) (Fin 2) 0 → ℝ,
      inner ℝ δ (linkCoboundary 0 (fun σ ↦ linkEquiv (L σ)) a) =
        q * chargePairing (fun v ↦ a (vertexEquiv (Fin.tail (vertexEquiv.symm v)))) Ψs)
    {Υ : Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ}
    (hΥ : (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
        (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra Ψs *
      IsNilpotent.exp (∑ i, (modeWeight (fun _ ↦ w (Fin.last 3)) ρ
        (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)) i : ℂ) •
        (ι ℂ (loMode hadamardUnitaryDouble
          (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
          (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 0) :
            CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 1) :
            CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ)) i) *
        ι ℂ (upMode hadamardUnitaryDouble
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
            (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), 0) : CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
            (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), 1) : CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
          i))) =
        map (modeEmb
          (loMode hadamardUnitaryDouble
            (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
            (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 0) :
              CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
            (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 1) :
              CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ)))
          (upMode hadamardUnitaryDouble
            (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
              (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), 0) : CoverGen 2 (Fin 2 ⊕ Fin 2))
              (1 : ℂ))
            (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
              (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), 1) : CoverGen 2 (Fin 2 ⊕ Fin 2))
              (1 : ℂ))))
          (ins (Pi.basisFun ℂ ((J × Fin 2 × (Fin 2 ⊕ Fin 2)) ⊕ₗ (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
            modeSwap (fockWeight (fun i ↦ (√(modeWeight (fun _ ↦ w (Fin.last 3)) ρ
              (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
                i) : ℂ)) * Υ * fockWeight (fun i ↦ (√(modeWeight (fun _ ↦ w (Fin.last 3)) ρ
                  (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
                i) : ℂ))))) :
    ∀ I J, Υ I J ≠ 0 → Even (I.card + J.card) :=
  fun _ _ hIJ ↦ even_card_add_of_mem_gaugeGrading hq
    (fun i ↦ by unfold modeCharge; split_ifs <;> simp)
    (diag_two_layer_matrix_mem_gaugeGrading t₀ yJ rJ hl hr hJ hw hρ q L hδ hΥ) hIJ

/-- **[QED3, eq:diag-two-layer-is-insertion]** (QED3.tex 31a47c5:3486–3498, `Y = G[k_Y^0]`) at the
time link plane and the source placement of `diag_two_layer_matrix`: let `Ψ` be an ordered
monomial, `Υ` a matrix of eq:diag-two-layer-matrix for `Ψ`, and let the exponent
`(δ₀, δ₁, δ_⊥)` (lower spatial links `L σ` at `t₀`, upper ones at `t₀ + 1`, temporal links over
`y` at `t₀`) satisfy the lower Gauss law of eq:diag-two-layer-gauss, `d_s*δ₀ - δ_⊥ = q 𝔮₋`, in the
pairing form `⟨δ₀, d_s a⟩ - ⟨δ_⊥, a⟩ = q ⟨λ_a, 𝔮(Ψ)⟩` for every real `a`, `λ_a` its extension by
zero off the time `t₀` (so `⟨λ_a, 𝔮(Ψ)⟩ = ⟨a, 𝔮₋⟩`). Then for every potential `Â`,
`e^{i(⟨δ₁, A'⟩ + ⟨δ₀, A⟩ + ⟨δ_⊥, a⟩)} Ψ = G[k_Y^0](Â)`,
`k_Y^0(A', A) = e^{i⟨δ₁, A'⟩ + i⟨δ₀, A⟩} ∏_{b ∈ S} g₁(A'(b) - A(b)) Υ` (eq:diag-two-layer-kernel).
Route = the print: the Gaussian factors cancel (`crossingInsKernel_smul_gaussian`); the phases
`u(a)` of the reflected modes are the automorphism multiplying the lower fields by their charge
phases (`coverScale_loMode`, `map_map_modeEmb_of_eq_smul`), which sends `Ψ` to
`e^{-iq⟨𝔮₋, a⟩} Ψ` (`map_basis_eq_prod_smul`); the remaining temporal exponent is
`d_s*δ₀ - q 𝔮₋ = δ_⊥`. -/
theorem diag_two_layer_is_insertion
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
    (hl : ∀ j, (rJ j).left 0 = 1) (hr : ∀ j, (rJ j).right⁻¹ 0 = 0) (w : Fin 4 → ℝ) (ρ q : ℝ)
    (L : S → (Fin 2 → ℤ) × Fin 2) {Ψs : Finset (CoverGen 2 (Fin 2 ⊕ Fin 2))}
    (δ₀ δ₁ : EuclideanSpace ℝ S) (δp : (Fin 2 → ℤ) →₀ ℝ)
    (hgauss : ∀ a : (Fin 2 → ℤ) → ℝ, inner ℝ δ₀ (WithLp.toLp 2 (linkGradient L a)) -
      pairing δp a = q * chargePairing (fun v ↦ if (vertexEquiv.symm v) 0 = t₀ then
        a (Fin.tail (vertexEquiv.symm v)) else 0) Ψs)
    {Υ : Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ}
    (hΥ : (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
        (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra Ψs *
      IsNilpotent.exp (∑ i, (modeWeight (fun _ ↦ w (Fin.last 3)) ρ
        (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)) i : ℂ) •
        (ι ℂ (loMode hadamardUnitaryDouble
          (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
          (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 0) :
            CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 1) :
            CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ)) i) *
        ι ℂ (upMode hadamardUnitaryDouble
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
            (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), 0) : CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
          (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
            (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), 1) : CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
          i))) =
        map (modeEmb
          (loMode hadamardUnitaryDouble
            (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
            (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 0) :
              CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
            (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 1) :
              CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ)))
          (upMode hadamardUnitaryDouble
            (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
              (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), 0) : CoverGen 2 (Fin 2 ⊕ Fin 2))
              (1 : ℂ))
            (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
              (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), 1) : CoverGen 2 (Fin 2 ⊕ Fin 2))
              (1 : ℂ))))
          (ins (Pi.basisFun ℂ ((J × Fin 2 × (Fin 2 ⊕ Fin 2)) ⊕ₗ (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
            modeSwap (fockWeight (fun i ↦ (√(modeWeight (fun _ ↦ w (Fin.last 3)) ρ
              (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
                i) : ℂ)) * Υ * fockWeight (fun i ↦ (√(modeWeight (fun _ ↦ w (Fin.last 3)) ρ
                  (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
                i) : ℂ)))))
    (Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) :
    Complex.exp (((inner ℝ δ₁ (WithLp.toLp 2 fun σ ↦
        Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ))) +
      inner ℝ δ₀ (WithLp.toLp 2 fun σ ↦ Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ))) +
      pairing δp (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) : ℝ) : ℂ) * Complex.I) •
        (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
          (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra Ψs =
      coverLatticeInsKernel (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3)
        hadamardUnitaryDouble
          (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
        w ρ q t₀ L yJ (fun A' A : S → ℝ ↦ (Complex.exp ((inner ℝ δ₁ (WithLp.toLp 2 A') : ℂ) *
          Complex.I + (inner ℝ δ₀ (WithLp.toLp 2 A) : ℂ) * Complex.I) *
          ((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (A' σ - A σ) : ℝ) : ℂ)) • Υ) Â := by
  set a : (Fin 2 → ℤ) → ℝ := fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0)) with ha
  set c : CoverGen 2 (Fin 2 ⊕ Fin 2) → ℂ := fun g ↦ Complex.exp (((q * -(![1, -1] (ofLex g).2 *
    (if (vertexEquiv.symm (vertexEquiv (ofLex g).1.1.1)) 0 = t₀ then
      a (Fin.tail (vertexEquiv.symm (vertexEquiv (ofLex g).1.1.1))) else 0)) : ℝ) : ℂ) *
      Complex.I) with hc
  have hcx : ∀ (z : (Fin 3 → ℤ) × SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2) (t : Fin 2),
      c (toLex ((z, α), t)) = Complex.exp (((q * -(![1, -1] t * (if z.1 0 = t₀ then
        a (Fin.tail z.1) else 0)) : ℝ) : ℂ) * Complex.I) := fun z α t ↦ by
    simp only [hc, ofLex_toLex, Equiv.symm_apply_apply]
    rfl
  have hup1 : ∀ j, (chamberNeighbor (AddMonoidHom.id _) ((Fin.cons t₀ (yJ j) : Fin 3 → ℤ), rJ j)
      (Fin.last 3)).1 0 ≠ t₀ := fun j ↦ by
    rw [chamberNeighbor_last_fst_cons t₀ (yJ j) (hl j) (hr j), Fin.cons_zero]
    omega
  have hlo := coverScale_loMode (c := c) (fun j ↦ ((Fin.cons t₀ (yJ j) : Fin 3 → ℤ), rJ j))
    (κ₀ := fun j ↦ Complex.exp (((q * -a (yJ j) : ℝ) : ℂ) * Complex.I))
    (κ₁ := fun j ↦ Complex.exp (((q * a (yJ j) : ℝ) : ℂ) * Complex.I))
    (fun j α ↦ by rw [hcx]; simp) (fun j α ↦ by rw [hcx]; simp)
    hadamardUnitaryDouble
      (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
  have hup := coverScale_upMode (c := c) (fun j ↦ chamberNeighbor (AddMonoidHom.id _)
      ((Fin.cons t₀ (yJ j) : Fin 3 → ℤ), rJ j) (Fin.last 3)) (κ₀ := fun _ ↦ 1) (κ₁ := fun _ ↦ 1)
    (fun j α ↦ by rw [hcx, ite_eq_right (hup1 j)]; simp)
    (fun j α ↦ by rw [hcx, ite_eq_right (hup1 j)]; simp)
    hadamardUnitaryDouble
  simp only [ite_self] at hup
  have hlo' : ∀ i, coverScale c (loMode hadamardUnitaryDouble
    (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
      (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 0) :
        CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
      (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 1) :
        CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ)) i) =
      modePhase q (siteEval yJ) a i • loMode hadamardUnitaryDouble
        (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
      (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 0) :
        CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
      (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 1) :
        CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ)) i := fun i ↦ by
    rw [hlo i]
    congr 1
    simp only [modePhase, modeCharge, siteEval, LinearMap.toAddMonoidHom_coe,
      LinearMap.funLeft_apply]
    split_ifs <;> congr 1 <;> push_cast <;> ring
  have hbasis : map (coverScale c)
      ((Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
        (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra Ψs) = (∏ g ∈ Ψs, c g) •
      (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
        (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra Ψs :=
    map_basis_eq_prod_smul _ (fun g ↦ by
      simp only [Finsupp.coe_basisSingleOne]
      rw [coverScale_single, one_mul, Finsupp.smul_single, smul_eq_mul, mul_one]) Ψs
  have hprod : ∏ g ∈ Ψs, c g = Complex.exp (((q * -chargePairing (fun v ↦
      if (vertexEquiv.symm v) 0 = t₀ then a (Fin.tail (vertexEquiv.symm v)) else 0) Ψs : ℝ) :
        ℂ) * Complex.I) := by
    rw [← Complex.exp_sum]
    congr 1
    simp only [chargePairing, Finset.sum_neg_distrib, mul_neg, Finset.mul_sum,
      Complex.ofReal_sum, Complex.ofReal_neg, Finset.sum_mul, neg_mul]
    rfl
  have hnil : IsNilpotent (crossingSum (Pi.basisFun ℂ
      ((J × Fin 2 × (Fin 2 ⊕ Fin 2)) ⊕ₗ (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
      fun i ↦ (modeWeight (fun _ ↦ w (Fin.last 3)) ρ
        (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)) i : ℂ)) :=
    isNilpotent_sum_smul_ι_mul_ι _ _ _ _
  have hnil' : IsNilpotent (∑ i, (modeWeight (fun _ ↦ w (Fin.last 3)) ρ
    (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)) i : ℂ) •
      (ι ℂ (loMode hadamardUnitaryDouble
        (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
        (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 0) :
          CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
        (fun j α ↦ Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), 1) :
          CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ)) i) *
      ι ℂ (upMode hadamardUnitaryDouble
        (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
          (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), 0) : CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
        (fun j α ↦ Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
          (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), 1) : CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ))
        i))) := isNilpotent_sum_smul_ι_mul_ι _ _ _ _
  unfold coverLatticeInsKernel
  rw [crossingInsKernel_smul_gaussian, ← map_map_modeEmb_of_eq_smul (coverScale c) hlo' hup,
    map_mul, hΥ.symm, IsNilpotent.map_exp hnil.neg, map_neg, map_modeEmb_crossingSum,
    mul_assoc, IsNilpotent.exp_mul_exp_neg_self hnil', mul_one, hbasis, hprod, smul_smul,
    ← Complex.exp_add]
  congr 2
  rw [← ha, WithLp.toLp_add, inner_add_right]
  have hg := congrArg Complex.ofReal (hgauss a)
  push_cast at hg ⊢
  linear_combination (-Complex.I) * hg

end Time

/-! ### The principle at a two-layer monomial -/

open Classical in
/-- **Reduction of [QED3, prop:diag-two-layer-principle] at a two-layer monomial to
eq:diag-two-layer-gauss** (QED3.tex 31a47c5:3433–3448, 3557–3562), at the time link plane
`t₀ + ½`: let `Ψ` be an ordered monomial whose fields lie at the two ends of the crossing bonds
`x_j → x'_j` of `diag_two_layer_matrix`, and `(δ₀, δ₁, δ_⊥)` an exponent on the lower spatial
links `L σ` at `t₀`, the upper ones at `t₀ + 1` and the temporal links at `t₀`, satisfying the two
equations of eq:diag-two-layer-gauss in pairing form (the lower one `d_s*δ₀ - δ_⊥ = q 𝔮₋`, and
their sum `d_s*(δ₀ + δ₁) = q (𝔮₋ + 𝔮₊)`). With the standing data of
`diag_two_layer_principle_kernel`, the monomial `Y = e^{i(⟨δ₁, A'⟩ + ⟨δ₀, A⟩ + ⟨δ_⊥, a⟩)} Ψ`
satisfies: for every `η > 0` there is `t₁ > 0` with `|μ_i^t(Θ_cY) - \overline{μ_i^t(Y)}| ≤ η`
for all large `i`, uniformly in `t ∈ [0, t₁)` and in the presentation of `D_i`. Route = the
print: the matrix `Υ_Y` (eq:diag-two-layer-matrix, `diag_two_layer_matrix`), its grade `δ₀ + δ₁`
(`diag_two_layer_matrix_mem_gaugeGrading`), `Y = G[k_Y^0]` (eq:diag-two-layer-is-insertion,
`diag_two_layer_is_insertion`), then `diag_two_layer_principle_kernel`. The source statement
(the class `𝒫₁(c)` at the concrete objects: both Gauss laws from the gauge invariance
`d*δ = q 𝔮(Ψ)` on `ℤ³`, the bonds and links chosen from the supports; every coordinate link
plane, :3554–3555) is `diag_two_layer_principle`
(DiagonalTwoLayerPolynomial). The statement is made for the transports `π Y` of `Y` to the time
direction `π e₀` (`obsIsometry` with a unitary spin intertwiner `U`; `π = 1`, `U = 1` is `Y`). -/
theorem diag_two_layer_principle_monomial {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) (R : ℝ) (J S : Type) [Fintype J]
    [Fintype S] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] [Nonempty J]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] :
    ∀ h'' k : ℕ, h ∣ h'' → 2 * R + 6 * h ≤ h'' → 16 * h'' ≤ k * h → h'' ∣ k * h →
      (∀ᶠ i in Filter.atTop, 4 * h'' ∣ n i) → (∀ᶠ i in Filter.atTop, 2 * (k * h) ∣ n i) →
      ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) → Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ q : ℝ, 0 < q → ∀ r : ℝ, r * q = 2 * Real.pi → ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) →
      ∀ ρ : ℝ, |ρ| < 1 → ∀ M : ℝ,
      ∀ (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
        (L : S → (Fin 2 → ℤ) × Fin 2),
        (∀ j, (rJ j).left 0 = 1) → (∀ j, (rJ j).right⁻¹ 0 = 0) → Function.Injective L →
        Function.Injective (fun j ↦ (yJ j, rJ j)) →
        (∀ σ, (∃ j, yJ j = (L σ).1) ∧ ∃ j, yJ j = (L σ).1 + Pi.single (L σ).2 1) →
        insBoxSharpRadius t₀ yJ = R →
        ∀ (π : SignedPerm (Fin 3)) (U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), U * Uᴴ = 1 →
        (∀ v, U * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * Uᴴ =
          spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (π • v)) →
        ∀ (δ₀ δ₁ : EuclideanSpace ℝ S) (δp : (Fin 2 → ℤ) →₀ ℝ)
          (Ψs : Finset (CoverGen 2 (Fin 2 ⊕ Fin 2))),
        (∀ g ∈ Ψs, ∃ j α e, g = toLex (((Fin.cons t₀ (yJ j), rJ j), α), e) ∨
          g = toLex ((chamberNeighbor (AddMonoidHom.id _) (Fin.cons t₀ (yJ j), rJ j)
            (Fin.last 3), α), e)) →
        (∀ a : CubicalCell (Fin 2 → ℤ) (Fin 2) 0 → ℝ,
          inner ℝ (δ₀ + δ₁) (linkCoboundary 0 (fun σ ↦ linkEquiv (L σ)) a) =
            q * chargePairing (fun v ↦ a (vertexEquiv (Fin.tail (vertexEquiv.symm v)))) Ψs) →
        (∀ a : (Fin 2 → ℤ) → ℝ, inner ℝ δ₀ (WithLp.toLp 2 (linkGradient L a)) -
          pairing δp a = q * chargePairing (fun v ↦ if (vertexEquiv.symm v) 0 = t₀ then
            a (Fin.tail (vertexEquiv.symm v)) else 0) Ψs) →
        ∀ η : ℝ, 0 < η → ∃ t₁ : ℝ, 0 < t₁ ∧
        ∀ᶠ i in Filter.atTop, ∀ k' : ℕ, n i = 2 * k' →
        ∀ [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
          [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
          [Fintype (torusWallGroup diagFrame A (2 * h)
            ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])],
        ∀ t : ℝ, 0 ≤ t → t < t₁ →
        ∀ (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) (Fin 3) 1 → Circle) (bD : (Fin 3 → ℤ) → Circle),
        (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1)) →
        (∀ y, bD (y + (k' : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • Pi.single 2 1) = -bD y) →
        ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                      (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                        (obsReflect (mirrorReflection (Pi.single (0 : Fin 3) 1)
                        (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1))
                        (fromBlocks (pauli 0) 0 0 (-pauli 0))
                      (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ Complex.exp
                        (((inner ℝ δ₁ (WithLp.toLp 2 fun σ ↦
                            Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ))) +
                          inner ℝ δ₀ (WithLp.toLp 2 fun σ ↦
                            Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ))) +
                          pairing δp (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) : ℝ) : ℂ) *
                            Complex.I) •
                        (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
                          (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra Ψs))) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1) -
          conj (chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                      (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                        (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ Complex.exp
                        (((inner ℝ δ₁ (WithLp.toLp 2 fun σ ↦
                            Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ))) +
                          inner ℝ δ₀ (WithLp.toLp 2 fun σ ↦
                            Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ))) +
                          pairing δp (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) : ℝ) : ℂ) *
                            Complex.I) •
                        (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
                          (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra Ψs)) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1))‖ ≤ η := by
  intro h'' k hdiv hL h16 hdvd h4'' h2k A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq
    w hw ρ hρ M t₀ yJ rJ L hl hr' hLi hJ hΛ hR π U hUU hU δ₀ δ₁ δp Ψs hΨs hδ hgauss η hη
  have hΨ : (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
      (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra Ψs ∈ Algebra.adjoin ℂ (ι ℂ '' {v | ∃ j α e,
        v = Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), e) :
          CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ) ∨
        v = Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _) (Fin.cons t₀ (yJ j), rJ j)
          (Fin.last 3), α), e) : CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ)}) :=
    basis_exteriorAlgebra_mem_adjoin _ fun g hg ↦ by
      obtain ⟨j, α, e, hge⟩ := hΨs g hg
      exact ⟨j, α, e, by rcases hge with rfl | rfl <;> simp⟩
  obtain ⟨Υ, hΥ, -⟩ := diag_two_layer_matrix t₀ yJ rJ hl hr' hJ (hw (Fin.last 3)) hρ hΨ
  have hY : (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ Complex.exp
      (((inner ℝ δ₁ (WithLp.toLp 2 fun σ ↦
          Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ))) +
        inner ℝ δ₀ (WithLp.toLp 2 fun σ ↦ Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ))) +
        pairing δp (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) : ℝ) : ℂ) * Complex.I) •
      (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
        (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra Ψs) =
      coverLatticeInsKernel (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3)
        hadamardUnitaryDouble
        (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)) w ρ q t₀ L yJ
        (fun B' B : S → ℝ ↦ (Complex.exp ((inner ℝ δ₁ (WithLp.toLp 2 B') : ℂ) * Complex.I +
          (inner ℝ δ₀ (WithLp.toLp 2 B) : ℂ) * Complex.I) *
          ((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (B' σ - B σ) : ℝ) : ℂ)) • Υ) :=
    funext fun Â ↦ diag_two_layer_is_insertion t₀ yJ rJ hl hr' w ρ q L δ₀ δ₁ δp hgauss hΥ Â
  rw [hY]
  exact diag_two_layer_principle_kernel hn h8 h𝒟 hh heven h4 R J S h'' k hdiv hL h16 hdvd h4'' h2k
    A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ hρ M t₀ yJ rJ L hl hr' hLi hJ
    hΛ hR π U hUU hU δ₀ δ₁ Υ (diag_two_layer_matrix_mem_gaugeGrading t₀ yJ rJ hl hr' hJ
      (hw (Fin.last 3)) hρ q L hδ hΥ) η hη

open Classical in
/-- **Reduction of [QED3, prop:diag-two-layer-principle] at the two-layer polynomials to
eq:diag-two-layer-gauss, with the finite sums** (QED3.tex 31a47c5:3433–3448, 3554, 3557–3608,
"All constructions extend linearly to two-layer polynomials", "Finite sums … give the stated
result"): `diag_two_layer_principle_monomial` for every finite linear combination
`Y = ∑_{a ∈ I} b_a e^{i(⟨δ₁ a, A'⟩ + ⟨δ₀ a, A⟩ + ⟨δ_⊥ a, a⟩)} Ψ_a` at one placement, each term
with the hypotheses of the single-term theorem: for every `η > 0` there is `t₁ > 0` with
`|μ_i^t(Θ_cY) - \overline{μ_i^t(Y)}| ≤ η` for all large `i`, uniformly in `t ∈ [0, t₁)` and the
presentation. Route: the matrices `Υ_a` (`diag_two_layer_matrix`), `Y = ∑ b_a G[k^0_a]`
(`diag_two_layer_is_insertion`), then `diag_two_layer_principle_kernel_sum`; for the transports
`π Y` to every time direction as in `diag_two_layer_principle_monomial`. The source statement is
`diag_two_layer_principle` (DiagonalTwoLayerPolynomial). -/
theorem diag_two_layer_principle_monomial_sum {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) (R : ℝ) (J S : Type) [Fintype J]
    [Fintype S] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] [Nonempty J]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] :
    ∀ h'' k : ℕ, h ∣ h'' → 2 * R + 6 * h ≤ h'' → 16 * h'' ≤ k * h → h'' ∣ k * h →
      (∀ᶠ i in Filter.atTop, 4 * h'' ∣ n i) → (∀ᶠ i in Filter.atTop, 2 * (k * h) ∣ n i) →
      ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) → Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ q : ℝ, 0 < q → ∀ r : ℝ, r * q = 2 * Real.pi → ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) →
      ∀ ρ : ℝ, |ρ| < 1 → ∀ M : ℝ,
      ∀ (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
        (L : S → (Fin 2 → ℤ) × Fin 2),
        (∀ j, (rJ j).left 0 = 1) → (∀ j, (rJ j).right⁻¹ 0 = 0) → Function.Injective L →
        Function.Injective (fun j ↦ (yJ j, rJ j)) →
        (∀ σ, (∃ j, yJ j = (L σ).1) ∧ ∃ j, yJ j = (L σ).1 + Pi.single (L σ).2 1) →
        insBoxSharpRadius t₀ yJ = R →
        ∀ (π : SignedPerm (Fin 3)) (U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), U * Uᴴ = 1 →
        (∀ v, U * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * Uᴴ =
          spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (π • v)) →
        ∀ {ι : Type} (I : Finset ι) (bY : ι → ℂ) (δ₀ δ₁ : ι → EuclideanSpace ℝ S)
          (δp : ι → (Fin 2 → ℤ) →₀ ℝ) (Ψs : ι → Finset (CoverGen 2 (Fin 2 ⊕ Fin 2))),
        (∀ a ∈ I, ∀ g ∈ Ψs a, ∃ j α e, g = toLex (((Fin.cons t₀ (yJ j), rJ j), α), e) ∨
          g = toLex ((chamberNeighbor (AddMonoidHom.id _) (Fin.cons t₀ (yJ j), rJ j)
            (Fin.last 3), α), e)) →
        (∀ a ∈ I, ∀ l : CubicalCell (Fin 2 → ℤ) (Fin 2) 0 → ℝ,
          inner ℝ (δ₀ a + δ₁ a) (linkCoboundary 0 (fun σ ↦ linkEquiv (L σ)) l) =
            q * chargePairing (fun v ↦ l (vertexEquiv (Fin.tail (vertexEquiv.symm v)))) (Ψs a)) →
        (∀ a ∈ I, ∀ l : (Fin 2 → ℤ) → ℝ, inner ℝ (δ₀ a) (WithLp.toLp 2 (linkGradient L l)) -
          pairing (δp a) l = q * chargePairing (fun v ↦ if (vertexEquiv.symm v) 0 = t₀ then
            l (Fin.tail (vertexEquiv.symm v)) else 0) (Ψs a)) →
        ∀ η : ℝ, 0 < η → ∃ t₁ : ℝ, 0 < t₁ ∧
        ∀ᶠ i in Filter.atTop, ∀ k' : ℕ, n i = 2 * k' →
        ∀ [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
          [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
          [Fintype (torusWallGroup diagFrame A (2 * h)
            ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])],
        ∀ t : ℝ, 0 ≤ t → t < t₁ →
        ∀ (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) (Fin 3) 1 → Circle) (bD : (Fin 3 → ℤ) → Circle),
        (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1)) →
        (∀ y, bD (y + (k' : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • Pi.single 2 1) = -bD y) →
        ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                      (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                        (obsReflect (mirrorReflection (Pi.single (0 : Fin 3) 1)
                        (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1))
                        (fromBlocks (pauli 0) 0 0 (-pauli 0))
                      (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ ∑ a ∈ I, bY a •
                        (Complex.exp (((inner ℝ (δ₁ a) (WithLp.toLp 2 fun σ ↦
                            Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ))) +
                          inner ℝ (δ₀ a) (WithLp.toLp 2 fun σ ↦
                            Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ))) +
                          pairing (δp a) (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) : ℝ) : ℂ) *
                            Complex.I) •
                        (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
                          (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs a))))) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1) -
          conj (chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                      (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                        (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ ∑ a ∈ I, bY a •
                        (Complex.exp (((inner ℝ (δ₁ a) (WithLp.toLp 2 fun σ ↦
                            Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ))) +
                          inner ℝ (δ₀ a) (WithLp.toLp 2 fun σ ↦
                            Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ))) +
                          pairing (δp a) (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) : ℝ) : ℂ) *
                            Complex.I) •
                        (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
                          (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs a)))) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1))‖ ≤ η := by
  intro h'' k hdiv hL h16 hdvd h4'' h2k A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq
    w hw ρ hρ M t₀ yJ rJ L hl hr' hLi hJ hΛ hR π U hUU hU κ I bY δ₀ δ₁ δp Ψs hΨs hδ hgauss η hη
  have hΨ : ∀ a ∈ I, (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
      (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs a) ∈ Algebra.adjoin ℂ
        (ι ℂ '' {v | ∃ j α e,
          v = Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), e) :
            CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ) ∨
          v = Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
            (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), e) : CoverGen 2 (Fin 2 ⊕ Fin 2))
              (1 : ℂ)}) :=
    fun a ha ↦ basis_exteriorAlgebra_mem_adjoin _ fun g hg ↦ by
      obtain ⟨j, α, e, hge⟩ := hΨs a ha g hg
      exact ⟨j, α, e, by rcases hge with rfl | rfl <;> simp⟩
  choose Υ hΥ using fun a (ha : a ∈ I) ↦
    (diag_two_layer_matrix t₀ yJ rJ hl hr' hJ (hw (Fin.last 3)) hρ (hΨ a ha)).exists
  have hY : (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ ∑ a ∈ I, bY a •
      (Complex.exp (((inner ℝ (δ₁ a) (WithLp.toLp 2 fun σ ↦
          Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ))) +
        inner ℝ (δ₀ a) (WithLp.toLp 2 fun σ ↦ Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ))) +
        pairing (δp a) (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) : ℝ) : ℂ) * Complex.I) •
      (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
        (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs a))) =
      fun Â ↦ ∑ a : I, bY a • coverLatticeInsKernel (fun j ↦ (Fin.cons t₀ (yJ j), rJ j))
        (fun _ ↦ Fin.last 3) hadamardUnitaryDouble
        (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)) w ρ q t₀ L yJ
        (fun B' B : S → ℝ ↦ (Complex.exp ((inner ℝ (δ₁ a) (WithLp.toLp 2 B') : ℂ) * Complex.I +
          (inner ℝ (δ₀ a) (WithLp.toLp 2 B) : ℂ) * Complex.I) *
          ((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (B' σ - B σ) : ℝ) : ℂ)) • Υ a a.2) Â := by
    refine funext fun Â ↦ ?_
    beta_reduce
    rw [← Finset.sum_coe_sort I]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [diag_two_layer_is_insertion t₀ yJ rJ hl hr' w ρ q L (δ₀ a) (δ₁ a) (δp a) (hgauss a a.2)
      (hΥ a a.2) Â]
  rw [hY]
  exact diag_two_layer_principle_kernel_sum hn h8 h𝒟 hh heven h4 R J S h'' k hdiv hL h16 hdvd h4''
    h2k A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ hρ M t₀ yJ rJ L hl hr' hLi
    hJ hΛ hR π U hUU hU Finset.univ (fun a : I ↦ bY a) (fun a ↦ δ₀ a) (fun a ↦ δ₁ a)
    (fun a ↦ Υ a a.2)
    (fun a _ ↦ diag_two_layer_matrix_mem_gaugeGrading t₀ yJ rJ hl hr' hJ (hw (Fin.last 3)) hρ q L
      (hδ a a.2) (hΥ a a.2)) η hη

/-! ### A witness -/

section Witness

/-- A linear order on the chamber sites with spins (any injection into `ℕ`). -/
noncomputable local instance twoLayerWitnessSiteOrder :
    LinearOrder (((Fin (2 + 1) → ℤ) × SignedPerm (Fin (2 + 1))) × (Fin 2 ⊕ Fin 2)) :=
  @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
    (@Encodable.encode_injective _ (Encodable.ofCountable _))

/-- A linear order on the modes of one bond. -/
noncomputable local instance twoLayerWitnessModeOrder :
    LinearOrder (Fin 1 × Fin 2 × (Fin 2 ⊕ Fin 2)) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

/-- The witness monomial `ψ̄(x) ψ(x')` at the crossing bond `x = (0, 0; 1) → x'` of type `3`. -/
abbrev twoLayerWitnessMonomial : Finset (CoverGen 2 (Fin 2 ⊕ Fin 2)) :=
  {toLex ((((Fin.cons 0 0 : Fin 3 → ℤ), (1 : SignedPerm (Fin 3))),
      (Sum.inl 0 : Fin 2 ⊕ Fin 2)), (1 : Fin 2)),
    toLex ((chamberNeighbor (AddMonoidHom.id _) ((Fin.cons 0 0 : Fin 3 → ℤ),
      (1 : SignedPerm (Fin 3))) (Fin.last 3), (Sum.inl 0 : Fin 2 ⊕ Fin 2)), (0 : Fin 2))}

/-- **The hypotheses of `diag_two_layer_matrix`, `diag_two_layer_matrix_mem_gaugeGrading` and
`diag_two_layer_is_insertion` hold jointly** at one crossing bond `(0, 0; 1) → x'` of the time
link plane `½` (`J = Fin 1`, `y = 0`, `r = 1`), `w = 1`, `ρ = 1/2`, `q = 1`, no spatial links
(`S = Fin 0`), the hopping monomial `Ψ = ψ̄_1(x) ψ_1(x')` (`twoLayerWitnessMonomial`) with
`δ₀ = δ₁ = 0` and `δ_⊥ = 1_0`: the bond is crossing and distinct, `0 < w`, `|ρ| < 1`, `Ψ` lies in
the algebra of the two-layer fields, `d_s*(δ₀ + δ₁) = q 𝔮(Ψ)` (both sides vanish) and the lower
Gauss law `d_s*δ₀ - δ_⊥ = q 𝔮₋` (both sides are `-a(0)`). -/
theorem diagTwoLayerMatrixWitness :
    (∀ _ : Fin 1, (1 : SignedPerm (Fin 3)).left 0 = 1) ∧
    (∀ _ : Fin 1, (1 : SignedPerm (Fin 3)).right⁻¹ 0 = 0) ∧
    Function.Injective (fun _ : Fin 1 ↦ ((0 : Fin 2 → ℤ), (1 : SignedPerm (Fin 3)))) ∧
    (0 : ℝ) < (fun _ : Fin 4 ↦ (1 : ℝ)) (Fin.last 3) ∧ |(1 / 2 : ℝ)| < 1 ∧
    (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
        (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra twoLayerWitnessMonomial ∈
      Algebra.adjoin ℂ (ι ℂ '' {v | ∃ (j : Fin 1) (α : Fin 2 ⊕ Fin 2) (t : Fin 2),
        v = Finsupp.single (toLex ((((Fin.cons 0 ((fun _ : Fin 1 ↦ (0 : Fin 2 → ℤ)) j) :
          Fin 3 → ℤ), (1 : SignedPerm (Fin 3))), α), t) : CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ) ∨
        v = Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
          ((Fin.cons 0 ((fun _ : Fin 1 ↦ (0 : Fin 2 → ℤ)) j) : Fin 3 → ℤ),
            (1 : SignedPerm (Fin 3))) (Fin.last 3), α), t) : CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ)})
      ∧
    (∀ a : CubicalCell (Fin 2 → ℤ) (Fin 2) 0 → ℝ,
      inner ℝ ((0 : EuclideanSpace ℝ (Fin 0)) + 0)
        (linkCoboundary 0 (fun σ : Fin 0 ↦ linkEquiv (σ.elim0 : (Fin 2 → ℤ) × Fin 2)) a) =
        1 * chargePairing (fun v ↦ a (vertexEquiv (Fin.tail (vertexEquiv.symm v))))
          twoLayerWitnessMonomial) ∧
    (∀ a : (Fin 2 → ℤ) → ℝ, inner ℝ (0 : EuclideanSpace ℝ (Fin 0))
      (WithLp.toLp 2 (linkGradient (fun σ : Fin 0 ↦ (σ.elim0 : (Fin 2 → ℤ) × Fin 2)) a)) -
      pairing (Finsupp.single 0 1) a = 1 * chargePairing (fun v ↦ if (vertexEquiv.symm v) 0 = 0 then
        a (Fin.tail (vertexEquiv.symm v)) else 0) twoLayerWitnessMonomial) := by
  have hx' : (chamberNeighbor (AddMonoidHom.id _) ((Fin.cons 0 0 : Fin 3 → ℤ),
      (1 : SignedPerm (Fin 3))) (Fin.last 3)).1 = Fin.cons (0 + 1) 0 :=
    chamberNeighbor_last_fst_cons 0 0 rfl rfl
  have hne : toLex ((((Fin.cons 0 0 : Fin 3 → ℤ), (1 : SignedPerm (Fin 3))),
      (Sum.inl 0 : Fin 2 ⊕ Fin 2)), (1 : Fin 2)) ∉
      ({toLex ((chamberNeighbor (AddMonoidHom.id _) ((Fin.cons 0 0 : Fin 3 → ℤ),
        (1 : SignedPerm (Fin 3))) (Fin.last 3), (Sum.inl 0 : Fin 2 ⊕ Fin 2)), (0 : Fin 2))} :
          Finset (CoverGen 2 (Fin 2 ⊕ Fin 2))) := by
    rw [Finset.mem_singleton]
    intro h
    have := congrArg (fun g : CoverGen 2 (Fin 2 ⊕ Fin 2) ↦ (ofLex g).2) h
    simp at this
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun a b _ ↦ Subsingleton.elim a b, one_pos,
    by norm_num [abs_of_pos], ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · refine basis_exteriorAlgebra_mem_adjoin _ fun g hg ↦ ?_
    rw [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact ⟨0, Sum.inl 0, 1, Or.inl (by simp)⟩
    · exact ⟨0, Sum.inl 0, 0, Or.inr (by simp)⟩
  · rw [chargePairing, Finset.sum_insert hne, Finset.sum_singleton]
    simp only [ofLex_toLex, Equiv.symm_apply_apply, hx', Fin.tail_cons]
    simp
  · rw [chargePairing, Finset.sum_insert hne, Finset.sum_singleton]
    simp only [ofLex_toLex, Equiv.symm_apply_apply, hx', Fin.tail_cons, Fin.cons_zero]
    simp [pairing]

end Witness

end AbelianGauge
