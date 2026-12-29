/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatVariationalReal
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainActionVariation

/-!
# The trace pairing of curls is the flat curl form

T. Bałaban, CMP 102 (1985) 277, (80) at `U₀ = 1`, `J = 0` (journal p. 290):
`V(A′) = −⟨A′, Δ_π H D(A′)⟩ + ½ ⟨H D(A′), Δ_π H D(A′)⟩ + V₀(A′ − H D(A′))`, with the pairing
`⟨A, B⟩ = ∑_b tr A(b) B(b)` of (85) on `𝔤^c`-valued fields and `Δ_π = ∂*∂` at `U₀ = 1`. The
carrier states `V` in the matrix-field form (`DomainActionVariation`: `∑_p τ (curl A(p) curl B(p))`)
and the identities (87)–(89) for the flat `H` on vectorised `1`-forms (`FlatVariationalCurlForm`:
`Δ₁ = ½ Cᴴ C`, `C = covariantCurlMatrix` with both orientations of each plaquette). This file is
the link (lane BAL-P4's vectorisation): for `m × m` matrix fields on the torus, with the colours of
the vectorised forms the entries `(a, b) ∈ m × m`, `vec Z ((x, μ), (a, b)) = Z(x, μ)_{ab}`,

`∑_p tr (curl δ(p) curl B(p)) = vec δ ⬝ᵥ Δ₁ vec (Bᵀ)`

(the bilinear trace pairing becomes the dot product against the transposed field; `C` is real, so
`Cᴴ = Cᵀ`, and each plaquette is counted twice by `C`). Every plaquette of the torus is counted
(the weights `c ≡ 1`: `Ω₀` the torus; for `Ω₀` a proper subset the form is the contained-plaquette
one, Divergences E2-ROUTE).

## Main statements

* `covariantCurlMatrix_one_mulVec_vec`: `C vec Z` entry by entry.
* `sum_trace_curlC_mul_curlC_eq_dotProduct_curlForm`: the identity above.
* `dotProduct_curlForm_bondOn_univ`: the same pairing in the coordinates `BondOn univ` of
  `FlatVariationalCurlForm` (its `Δ₁`).
* `half_sum_trace_curlC_sub_sq_sub_eq`: the quadratic part splits as in (80):
  `½ ⟨A − W, Δ (A − W)⟩ − ½ ⟨A, Δ A⟩ = −⟨A, Δ W⟩ + ½ ⟨W, Δ W⟩` in the trace pairing.
* `weightedWilsonActionC_sub_eq_curlForm` ((80) at `U₀ = 1`, `J = 0`, for `τ = n⁻¹ tr` and
  `c ≡ 1`): `𝒜(A − W) − ½ ∑_p τ (curl A(p)²) = V₀(A − W) − n⁻¹ vec A ⬝ᵥ Δ₁ vec Wᵀ
  + (2n)⁻¹ vec W ⬝ᵥ Δ₁ vec Wᵀ`, `V₀(Z) = 𝒜(Z) − ½ ∑_p τ (curl Z(p)²)`; at `W = H D(A′)` the second
  and third terms are the terms (87)–(89) evaluate, the first is the term (90). NOT here: the
  colour (Kronecker) form of `vec (H w)ᵀ` through the flat `H` of `FlatVariationalCurlForm`, which
  that evaluation needs (owed).
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {m : Type*} [Fintype m]
  [DecidableEq m]

/-- The flat gauge field on the colours `m × m` of the matrix entries. -/
local notation "𝟙" => (1 : LatticeLink (ι → ZMod n) ι →
  unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m)))

/-- **The flat curl of a vectorised matrix field** (CMP 102b (85) on `𝔤^c`; `U₀ = 1`): with
`vec Z ((x, μ), (a, b)) = Z(x, μ)_{ab}`,
`(C vec Z)((x, (μ, ν)), (a, b)) = (Z(x + e_μ, ν) − Z(x, ν) − (Z(x + e_ν, μ) − Z(x, μ)))_{ab}`. -/
theorem covariantCurlMatrix_one_mulVec_vec (Z : LatticeLink (ι → ZMod n) ι → Matrix m m ℂ)
    (x : ι → ZMod n) (μ ν : ι) (a b : m) :
    (covariantCurlMatrix (Pi.single · 1) 𝟙 *ᵥ fun r : ((ι → ZMod n) × ι) × (m × m) ↦
        Z ⟨r.1.1, r.1.2⟩ r.2.1 r.2.2) ((x, (μ, ν)), (a, b)) =
      (Z ⟨x + Pi.single μ 1, ν⟩ - Z ⟨x, ν⟩ - (Z ⟨x + Pi.single ν 1, μ⟩ - Z ⟨x, μ⟩)) a b := by
  rw [covariantCurlMatrix_mulVec, covariantStep_one_mulVec, covariantStep_one_mulVec]
  simp only [Matrix.sub_apply]

/-- **The trace pairing of curls is the flat curl form** (CMP 102b (85), (87); the pairing
`⟨A, B⟩ = ∑_b tr A(b) B(b)` on `𝔤^c` and `∂*∂` at `U₀ = 1`): for `m × m` matrix fields `δ`, `B`
on the torus, `∑_p tr (curl δ(p) curl B(p)) = vec δ ⬝ᵥ (½ Cᴴ C) vec (Bᵀ)`, `C` the flat
`covariantCurlMatrix` on the colours `m × m` (each plaquette with both orientations),
`vec δ ((x, μ), (a, b)) = δ(x, μ)_{ab}`, `vec (Bᵀ) ((x, μ), (a, b)) = B(x, μ)_{ba}`. -/
theorem sum_trace_curlC_mul_curlC_eq_dotProduct_curlForm
    (δ B : LatticeLink (ι → ZMod n) ι → Matrix m m ℂ) :
    ∑ p : LatticePlaquette (ι → ZMod n) ι,
        (curlC (Pi.single · 1) δ p * curlC (Pi.single · 1) B p).trace =
      (fun r : ((ι → ZMod n) × ι) × (m × m) ↦ δ ⟨r.1.1, r.1.2⟩ r.2.1 r.2.2) ⬝ᵥ
        ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) 𝟙)ᴴ *
          covariantCurlMatrix (Pi.single · 1) 𝟙)) *ᵥ
          fun r : ((ι → ZMod n) × ι) × (m × m) ↦ B ⟨r.1.1, r.1.2⟩ r.2.2 r.2.1) := by
  obtain ⟨C, hC⟩ : ∃ C, C = covariantCurlMatrix (Pi.single · 1) 𝟙 := ⟨_, rfl⟩
  rw [← hC]
  -- the flat curl is real
  have hCT : Cᴴ = Cᵀ := by
    ext i j
    have h := congrFun (congrFun (map_starRingEnd_covariantCurlMatrix_one (n := n)
      (κ := m × m)) j) i
    rw [Matrix.map_apply, ← hC] at h
    rw [conjTranspose_apply, transpose_apply]
    exact h
  -- the plaquette curls of the oriented pairs
  obtain ⟨F, hF⟩ : ∃ F : (LatticeLink (ι → ZMod n) ι → Matrix m m ℂ) → (ι → ZMod n) → ι → ι →
      Matrix m m ℂ, F = fun Z x μ ν ↦
        Z ⟨x + Pi.single μ 1, ν⟩ - Z ⟨x, ν⟩ - (Z ⟨x + Pi.single ν 1, μ⟩ - Z ⟨x, μ⟩) := ⟨_, rfl⟩
  have hFapp (Z : LatticeLink (ι → ZMod n) ι → Matrix m m ℂ) (x : ι → ZMod n) (μ ν : ι) :
      F Z x μ ν = Z ⟨x + Pi.single μ 1, ν⟩ - Z ⟨x, ν⟩ - (Z ⟨x + Pi.single ν 1, μ⟩ - Z ⟨x, μ⟩) := by
    rw [hF]
  have hCδ (x : ι → ZMod n) (μ ν : ι) (a b : m) :
      (C *ᵥ fun r : ((ι → ZMod n) × ι) × (m × m) ↦ δ ⟨r.1.1, r.1.2⟩ r.2.1 r.2.2)
        ((x, (μ, ν)), (a, b)) = F δ x μ ν a b := by
    rw [hFapp, hC]
    exact covariantCurlMatrix_one_mulVec_vec δ x μ ν a b
  have hCB (x : ι → ZMod n) (μ ν : ι) (a b : m) :
      (C *ᵥ fun r : ((ι → ZMod n) × ι) × (m × m) ↦ B ⟨r.1.1, r.1.2⟩ r.2.2 r.2.1)
        ((x, (μ, ν)), (a, b)) = F B x μ ν b a := by
    have h := covariantCurlMatrix_one_mulVec_vec (fun l ↦ (B l)ᵀ) x μ ν a b
    simp only [Matrix.sub_apply, Matrix.transpose_apply] at h
    rw [hFapp, hC]
    simp only [Matrix.sub_apply]
    exact h
  have hswap (Z : LatticeLink (ι → ZMod n) ι → Matrix m m ℂ) (x : ι → ZMod n) (μ ν : ι) :
      F Z x ν μ = -F Z x μ ν := by
    rw [hFapp, hFapp]
    abel
  have hdiag (Z : LatticeLink (ι → ZMod n) ι → Matrix m m ℂ) (x : ι → ZMod n) (μ : ι) :
      F Z x μ μ = 0 := by
    rw [hFapp]
    abel
  have hcurl (Z : LatticeLink (ι → ZMod n) ι → Matrix m m ℂ) (p : LatticePlaquette (ι → ZMod n) ι) :
      curlC (Pi.single · 1) Z p = F Z p.site p.dir1 p.dir2 := by
    rw [curlC_eq_sub, hFapp]
    abel
  -- the trace of a product, entry by entry
  have htr (M M' : Matrix m m ℂ) : (M * M').trace = ∑ ab : m × m, M ab.1 ab.2 * M' ab.2 ab.1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  -- the sum over the ordered pairs of directions is twice the sum over the plaquettes
  obtain ⟨G, hG⟩ : ∃ G : (ι → ZMod n) → ι × ι → ℂ,
      G = fun x q ↦ (F δ x q.1 q.2 * F B x q.1 q.2).trace := ⟨_, rfl⟩
  have hGapp (x : ι → ZMod n) (q : ι × ι) : G x q = (F δ x q.1 q.2 * F B x q.1 q.2).trace := by
    rw [hG]
  have hGs (x : ι → ZMod n) (q : ι × ι) : G x q.swap = G x q := by
    rw [hGapp, hGapp, Prod.fst_swap, Prod.snd_swap, hswap δ x q.1 q.2, hswap B x q.1 q.2,
      neg_mul_neg]
  have hGd (x : ι → ZMod n) (q : ι × ι) (hq : q.1 = q.2) : G x q = 0 := by
    rw [hGapp, hq, hdiag, zero_mul, Matrix.trace_zero]
  have hpair (x : ι → ZMod n) :
      ∑ q : ι × ι, G x q = 2 * ∑ s : {q : ι × ι // q.1 < q.2}, G x s.1 := by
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
      _ = 2 * ∑ s : {q : ι × ι // q.1 < q.2}, G x s.1 := by
          rw [Finset.sum_add_distrib, hrev, hsub]
          ring
  -- assemble
  have hR : (fun r : ((ι → ZMod n) × ι) × (m × m) ↦ δ ⟨r.1.1, r.1.2⟩ r.2.1 r.2.2) ⬝ᵥ
      ((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ
        fun r : ((ι → ZMod n) × ι) × (m × m) ↦ B ⟨r.1.1, r.1.2⟩ r.2.2 r.2.1) =
      ((1 / 2 : ℝ) : ℂ) * ((C *ᵥ fun r : ((ι → ZMod n) × ι) × (m × m) ↦
          δ ⟨r.1.1, r.1.2⟩ r.2.1 r.2.2) ⬝ᵥ (C *ᵥ fun r : ((ι → ZMod n) × ι) × (m × m) ↦
          B ⟨r.1.1, r.1.2⟩ r.2.2 r.2.1)) := by
    rw [smul_mulVec, dotProduct_smul, hCT, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      smul_eq_mul]
  have hdot : (C *ᵥ fun r : ((ι → ZMod n) × ι) × (m × m) ↦ δ ⟨r.1.1, r.1.2⟩ r.2.1 r.2.2) ⬝ᵥ
      (C *ᵥ fun r : ((ι → ZMod n) × ι) × (m × m) ↦ B ⟨r.1.1, r.1.2⟩ r.2.2 r.2.1) =
      ∑ x, ∑ q : ι × ι, G x q := by
    simp only [dotProduct, Fintype.sum_prod_type, hCδ, hCB, hG, htr]
  have hplaq : ∑ p : LatticePlaquette (ι → ZMod n) ι,
      (curlC (Pi.single · 1) δ p * curlC (Pi.single · 1) B p).trace =
      ∑ x, ∑ s : {q : ι × ι // q.1 < q.2}, G x s.1 := by
    rw [← Equiv.sum_comp LatticePlaquette.equivProd.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hcurl, hcurl, hGapp]
    rfl
  rw [hR, hdot, hplaq, Finset.sum_congr rfl fun x _ ↦ hpair x, ← Finset.mul_sum]
  push_cast
  ring

/-- **The curl form in the coordinates of `FlatVariationalCurlForm`**: on the `1`-form
coordinates `BondOn univ κ` of the torus (every link), the pairing with the submatrix `Δ₁` of
`½ Cᴴ C` is the pairing of the full vectors: `u|_S ⬝ᵥ Δ₁ v|_S = u ⬝ᵥ (½ Cᴴ C) v`. -/
theorem dotProduct_curlForm_bondOn_univ {κ : Type*} [Fintype κ] [DecidableEq κ]
    (u v : ((ι → ZMod n) × ι) × κ → ℂ) :
    (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ u i.1) ⬝ᵥ
        (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))))
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *ᵥ
          fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ v i.1) =
      u ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))) *ᵥ v) := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      M = ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) := ⟨_, rfl⟩
  rw [← hM]
  have hall : ∀ b : ((ι → ZMod n) × ι) × κ, b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
      b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)) := fun b ↦ Or.inl (mem_univ _)
  have hrow (i : BondOn (univ : Finset (ι → ZMod n)) κ) :
      (M.submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *ᵥ
        fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ v i.1) i = (M *ᵥ v) i.1 := by
    simp only [mulVec, dotProduct, submatrix_apply]
    exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv hall) _ _ fun _ ↦ rfl
  simp only [dotProduct, hrow]
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv hall) _ _ fun _ ↦ rfl

/-- **The quadratic part splits as in CMP 102b (80)** (journal p. 290, at `U₀ = 1`, in the trace
pairing): for `m × m` matrix fields `A`, `W` on the torus,
`½ ∑_p tr (curl (A − W)(p)²) − ½ ∑_p tr (curl A(p)²) = −vec A ⬝ᵥ Δ₁ vec Wᵀ + ½ vec W ⬝ᵥ Δ₁ vec Wᵀ`,
`Δ₁ = ½ Cᴴ C`: at `W = H D(A′)` the terms `−⟨A′, Δ_π H D(A′)⟩` and `½ ⟨H D(A′), Δ_π H D(A′)⟩`
of (80). -/
theorem half_sum_trace_curlC_sub_sq_sub_eq (A W : LatticeLink (ι → ZMod n) ι → Matrix m m ℂ) :
    (1 / 2 : ℂ) * ∑ p : LatticePlaquette (ι → ZMod n) ι,
        (curlC (Pi.single · 1) (A - W) p * curlC (Pi.single · 1) (A - W) p).trace -
      (1 / 2 : ℂ) * ∑ p : LatticePlaquette (ι → ZMod n) ι,
        (curlC (Pi.single · 1) A p * curlC (Pi.single · 1) A p).trace =
      -((fun r : ((ι → ZMod n) × ι) × (m × m) ↦ A ⟨r.1.1, r.1.2⟩ r.2.1 r.2.2) ⬝ᵥ
          ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) 𝟙)ᴴ *
            covariantCurlMatrix (Pi.single · 1) 𝟙)) *ᵥ
            fun r : ((ι → ZMod n) × ι) × (m × m) ↦ W ⟨r.1.1, r.1.2⟩ r.2.2 r.2.1)) +
        (1 / 2 : ℂ) * ((fun r : ((ι → ZMod n) × ι) × (m × m) ↦ W ⟨r.1.1, r.1.2⟩ r.2.1 r.2.2) ⬝ᵥ
          ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) 𝟙)ᴴ *
            covariantCurlMatrix (Pi.single · 1) 𝟙)) *ᵥ
            fun r : ((ι → ZMod n) × ι) × (m × m) ↦ W ⟨r.1.1, r.1.2⟩ r.2.2 r.2.1)) := by
  rw [← sum_trace_curlC_mul_curlC_eq_dotProduct_curlForm A W,
    ← sum_trace_curlC_mul_curlC_eq_dotProduct_curlForm W W]
  have h (p : LatticePlaquette (ι → ZMod n) ι) :
      (curlC (Pi.single · 1) (A - W) p * curlC (Pi.single · 1) (A - W) p).trace =
        (curlC (Pi.single · 1) A p * curlC (Pi.single · 1) A p).trace -
          2 * (curlC (Pi.single · 1) A p * curlC (Pi.single · 1) W p).trace +
          (curlC (Pi.single · 1) W p * curlC (Pi.single · 1) W p).trace := by
    rw [curlC_sub, sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub,
      trace_mul_comm (curlC (Pi.single · 1) W p) (curlC (Pi.single · 1) A p)]
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- **CMP 102b (80) at `U₀ = 1`, `J = 0`** (journal p. 290; (157), F.md:87–93): for the
normalised trace `τ = n⁻¹ tr` (`n = |m|`), plaquette weights `c ≡ 1` (`Ω₀` the torus) and any
`m × m` matrix fields `A`, `W`, the functional
`V = 𝒜(A − W) − ½ ∑_p c_p τ (curl A(p)²)` of the Wilson action `𝒜` at the flat background is
`V₀(A − W) − n⁻¹ vec A ⬝ᵥ Δ₁ vec Wᵀ + (2n)⁻¹ vec W ⬝ᵥ Δ₁ vec Wᵀ`,
`V₀(Z) = 𝒜(Z) − ½ ∑_p c_p τ (curl Z(p)²)` the part of the action of order `≥ 3`
(`norm_weightedWilsonActionC_one_sub_le`). At `W = H D(A′)` these are the terms of (80): the
second and third are the ones (87)–(89) evaluate (`FlatVariationalCurlForm`, in the coordinates of
`dotProduct_curlForm_bondOn_univ`, once `vec (H w)ᵀ` is written through the flat `H` of colour
`n × n`: owed), the first is the term (90)–(96). -/
theorem weightedWilsonActionC_sub_eq_curlForm {Γ : Type*} [Group Γ] [MulAction Γ (Matrix m m ℂ)]
    [IsScalarTower Γ (Matrix m m ℂ) (Matrix m m ℂ)]
    (c : LatticePlaquette (ι → ZMod n) ι → ℂ) (hc : ∀ p, c p = 1)
    (A W : LatticeLink (ι → ZMod n) ι → Matrix m m ℂ) :
    weightedWilsonActionC (Pi.single · 1) ((Fintype.card m : ℂ)⁻¹ • traceCLM m) c
        (1 : LatticeLink (ι → ZMod n) ι → Γ) (A - W) -
      ∑ p, c p * (((Fintype.card m : ℂ)⁻¹ • traceCLM m)
        (curlC (Pi.single · 1) A p * curlC (Pi.single · 1) A p) / 2) =
    (weightedWilsonActionC (Pi.single · 1) ((Fintype.card m : ℂ)⁻¹ • traceCLM m) c
        (1 : LatticeLink (ι → ZMod n) ι → Γ) (A - W) -
      ∑ p, c p * (((Fintype.card m : ℂ)⁻¹ • traceCLM m)
        (curlC (Pi.single · 1) (A - W) p * curlC (Pi.single · 1) (A - W) p) / 2)) -
      (Fintype.card m : ℂ)⁻¹ *
        ((fun r : ((ι → ZMod n) × ι) × (m × m) ↦ A ⟨r.1.1, r.1.2⟩ r.2.1 r.2.2) ⬝ᵥ
          ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) 𝟙)ᴴ *
            covariantCurlMatrix (Pi.single · 1) 𝟙)) *ᵥ
            fun r : ((ι → ZMod n) × ι) × (m × m) ↦ W ⟨r.1.1, r.1.2⟩ r.2.2 r.2.1)) +
      (2 * (Fintype.card m : ℂ))⁻¹ *
        ((fun r : ((ι → ZMod n) × ι) × (m × m) ↦ W ⟨r.1.1, r.1.2⟩ r.2.1 r.2.2) ⬝ᵥ
          ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) 𝟙)ᴴ *
            covariantCurlMatrix (Pi.single · 1) 𝟙)) *ᵥ
            fun r : ((ι → ZMod n) × ι) × (m × m) ↦ W ⟨r.1.1, r.1.2⟩ r.2.2 r.2.1)) := by
  have key := half_sum_trace_curlC_sub_sq_sub_eq (n := n) A W
  have hτ (M : Matrix m m ℂ) :
      ((Fintype.card m : ℂ)⁻¹ • traceCLM m) M = (Fintype.card m : ℂ)⁻¹ * M.trace := rfl
  simp only [hc, one_mul, hτ]
  have e (f : LatticePlaquette (ι → ZMod n) ι → ℂ) :
      ∑ p, (Fintype.card m : ℂ)⁻¹ * f p / 2 =
        (Fintype.card m : ℂ)⁻¹ * ((1 / 2 : ℂ) * ∑ p, f p) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [e, e]
  linear_combination (Fintype.card m : ℂ)⁻¹ * key

end LatticeGauge.Multiscale
