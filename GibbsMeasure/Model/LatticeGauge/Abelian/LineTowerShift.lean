/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerFluctuation
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.TorusHodge

/-!
# The closed terminal shift of the photon tower

[TP1, §3.1] (`TPM1.tex`): a closed terminal field shifts the downward photon tower by the scaled
mean of the field and a gradient,

> `A_0^↓(A + A^c, ζ) = A_0^↓(A, ζ) + L^{-k/2} mean(A^c) + dλ` (eq:term-closed-terminal-shift).

The tower of `Abelian/LineTower` is in lattice units, where the factor is `L^{-k}`.

* `dirMean` (the mean of a link field in each direction), `sum_gradient_eq_zero`,
  `dirMean_dirConst`, `dirMean_gradient`.
* `exists_eq_dirConst_add_gradient_of_curl_eq_zero` ([TP1, eq:term-unit-Hodge], degree one): a
  closed link field on the torus is its directional mean plus a gradient, from the Hodge
  decomposition of closed cubical cochains `CubicalCochain.cocycles_eq_coboundaries_sup_harmonic`.
* `sum_torusLineAverage_apply`, `dirMean_torusLineAverage`: the straight-line average multiplies
  the directional means by `L`; hence `dirMean_towerField`: the tower field has the mean
  `L^{-k} mean(A)`, the fluctuations having mean zero.
* `exists_towerField_add_eq_of_curl_eq_zero` (**the closed terminal shift**): for a closed `A^c`,
  `A_0^↓(A + A^c, ζ) = A_0^↓(A, ζ) + L^{-k} mean(A^c) + ∇λ`; in particular a coarse gradient adds a
  fine gradient (`exists_towerField_add_gradient_eq`) and a constant terminal field `c` adds the
  constant `L^{-k} c` (`exists_towerField_add_dirConst_eq`, the harmonic twist
  `L^{-k} c_θ = H_θ`).

## References

* [TP1] *Terminal measure and pressure* (`TPM1.tex` of the paper host), §3.1,
  eq:term-unit-Hodge, eq:term-closed-terminal-shift.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Directional means and the Hodge decomposition in degree one -/

section Hodge

variable {M : ℕ} [NeZero M]

/-- **The directional mean** `(1 / #sites) ∑_z A(z, μ)` of a link field. -/
def dirMean (A : LatticeLink (ι → ZMod M) ι → ℝ) (μ : ι) : ℝ :=
  (Fintype.card (ι → ZMod M) : ℝ)⁻¹ * ∑ z, A ⟨z, μ⟩

theorem dirMean_add (A B : LatticeLink (ι → ZMod M) ι → ℝ) :
    dirMean (A + B) = dirMean A + dirMean B := by
  funext μ
  simp only [dirMean, Pi.add_apply, sum_add_distrib, mul_add]

theorem dirMean_sub (A B : LatticeLink (ι → ZMod M) ι → ℝ) :
    dirMean (A - B) = dirMean A - dirMean B := by
  funext μ
  simp only [dirMean, Pi.sub_apply, sum_sub_distrib, mul_sub]

theorem dirMean_dirConst (f : ι → ℝ) :
    dirMean (fun l : LatticeLink (ι → ZMod M) ι ↦ f l.dir) = f := by
  funext μ
  have hc : (Fintype.card (ι → ZMod M) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [dirMean, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- **A gradient sums to zero in each direction** on the torus. -/
theorem sum_gradient_eq_zero (φ : (ι → ZMod M) → ℝ) (μ : ι) :
    ∑ z, gradient (Pi.single · 1) φ ⟨z, μ⟩ = 0 := by
  simp only [gradient_apply, LatticeLink.target, sum_sub_distrib]
  rw [sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight (Pi.single μ 1))
    (fun z ↦ φ (z + Pi.single μ 1)) φ fun z ↦ rfl

theorem dirMean_gradient (φ : (ι → ZMod M) → ℝ) :
    dirMean (gradient (Pi.single · 1) φ) = 0 := by
  funext μ
  rw [dirMean, sum_gradient_eq_zero, mul_zero, Pi.zero_apply]

/-- Pairing with the unit constant field of direction `μ` sums a link field along `μ`. -/
theorem dotProduct_dirConst_single (A : LatticeLink (ι → ZMod M) ι → ℝ) (μ : ι) :
    A ⬝ᵥ (fun l ↦ (Pi.single μ 1 : ι → ℝ) l.dir) = ∑ z, A ⟨z, μ⟩ := by
  rw [dotProduct]
  calc ∑ l, A l * (Pi.single μ 1 : ι → ℝ) l.dir
      = ∑ p : (ι → ZMod M) × ι, A ⟨p.1, p.2⟩ * (Pi.single μ 1 : ι → ℝ) p.2 :=
        Fintype.sum_equiv LatticeLink.equivProd _ _ fun l ↦ rfl
    _ = ∑ z, A ⟨z, μ⟩ := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun z _ ↦ ?_
        simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
          ite_true]

/-- **A closed link field on the torus is its directional mean plus a gradient**
([TP1, eq:term-unit-Hodge], `ker d = dC⁰ ⊕ {constant bond fields}`). -/
theorem exists_eq_dirConst_add_gradient_of_curl_eq_zero {A : LatticeLink (ι → ZMod M) ι → ℝ}
    (hA : curl (Pi.single · 1) A = 0) :
    ∃ φ : (ι → ZMod M) → ℝ,
      A = (fun l ↦ dirMean A l.dir) + gradient (Pi.single · 1) φ := by
  set u : CubicalCell (ι → ZMod M) ι 1 → ℝ := A ∘ LatticeLink.equivCubicalCell.symm with hu_def
  have hu : u ∈ CubicalCochain.cocycles ℝ (fun i ↦ (Pi.single i 1 : ι → ZMod M)) 1 := by
    rw [CubicalCochain.mem_cocycles_iff]
    funext σ
    obtain ⟨p, rfl⟩ := LatticePlaquette.equivCubicalCell.surjective σ
    rw [← curl_apply_eq_coboundary, hA]
    rfl
  have h := (CubicalCochain.cocycles_eq_coboundaries_sup_harmonic (K := ℝ)
    (n := fun _ : ι ↦ M) (k := 1)).le hu
  obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.1 h
  obtain ⟨χ, rfl⟩ : v ∈ LinearMap.range (CubicalCochain.coboundaryₗ ℝ
      (fun i ↦ (Pi.single i 1 : ι → ZMod M)) 0) := hv
  obtain ⟨c, rfl⟩ := hw
  set f : ι → ℝ := fun μ ↦ c (Set.powersetCard.ofCard (Finset.card_singleton μ))
  have hA' : A = (fun l ↦ f l.dir) + gradient (Pi.single · 1) (χ ∘ CubicalCell.vertexEquiv) := by
    funext l
    have hl := congrFun hvw (LatticeLink.equivCubicalCell l)
    simp only [Pi.add_apply, LinearMap.funLeft_apply, hu_def, Function.comp_apply,
      Equiv.symm_apply_apply] at hl
    rw [Pi.add_apply, gradient_apply_eq_coboundary]
    have hχ : (χ ∘ CubicalCell.vertexEquiv) ∘ CubicalCell.vertexEquiv.symm = χ := by
      funext x
      simp
    rw [hχ, ← hl, add_comm]
    rfl
  refine ⟨χ ∘ CubicalCell.vertexEquiv, ?_⟩
  have hf : dirMean A = f := by
    rw [hA', dirMean_add, dirMean_dirConst, dirMean_gradient, add_zero]
  rw [hf]
  exact hA'

end Hodge

/-! ### The means of the straight-line average and of the tower -/

section Means

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The straight-line average sums the fine field `L^{1-d}` times**:
`∑_z (Q A)(z, μ) = L^{-d} L ∑_x A(x, μ)`, each fine link lying on `L` straight paths. -/
theorem sum_torusLineAverage_apply (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) (μ : ι) :
    ∑ z, torusLineAverage L N A ⟨z, μ⟩ =
      ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L * ∑ x, A ⟨x, μ⟩) := by
  have h1 : ∀ z, torusLineAverage L N A ⟨z, μ⟩ = ((L : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ j ∈ range L, ∑ n ∈ blockOffsets L,
        A ⟨torusBlockCenter L N z + ∑ ν, n ν • Pi.single ν 1 + j • Pi.single μ 1, μ⟩ := by
    intro z
    simp only [torusLineAverage, LinearMap.coe_mk, AddHom.coe_mk, pathSum_replicate]
    rw [← mul_sum, sum_comm]
  simp only [h1, ← mul_sum]
  congr 1
  rw [sum_comm]
  have h2 : ∀ j ∈ range L, ∑ z, ∑ n ∈ blockOffsets L,
      A ⟨torusBlockCenter L N z + ∑ ν, n ν • Pi.single ν 1 + j • Pi.single μ 1, μ⟩ =
        ∑ x, A ⟨x, μ⟩ := by
    intro j _
    exact (sum_sum_blockOffsets_torusBlockCenter_add (L := L) (N := N)
      (fun y ↦ A ⟨y + j • Pi.single μ 1, μ⟩)).trans
        (Fintype.sum_equiv (Equiv.addRight (j • Pi.single μ 1))
          (fun x ↦ A ⟨x + j • Pi.single μ 1, μ⟩) (fun x ↦ A ⟨x, μ⟩) fun x ↦ rfl)
  rw [sum_congr rfl h2, sum_const, card_range, nsmul_eq_mul]

/-- **The straight-line average multiplies the directional means by `L`.** -/
theorem dirMean_torusLineAverage (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    dirMean (torusLineAverage L N A) = (L : ℝ) • dirMean A := by
  funext μ
  rw [dirMean, sum_torusLineAverage_apply, Pi.smul_apply, smul_eq_mul, dirMean]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hN : (Fintype.card (ι → ZMod N) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hc : (Fintype.card (ι → ZMod (L * N)) : ℝ) =
      (L : ℝ) ^ Fintype.card ι * Fintype.card (ι → ZMod N) := by
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_mul, mul_pow]
  rw [hc]
  field_simp

omit [NeZero L] in
theorem dirMean_linkTransport {M M' : ℕ} [NeZero M] [NeZero M'] (h : M = M')
    (A : LatticeLink (ι → ZMod M) ι → ℝ) : dirMean (linkTransport h A) = dirMean A := by
  subst h
  rw [linkTransport_self]

/-- **The mean of the tower field** is `L^{-k}` times the mean of the terminal field: the block
minimiser has the mean `L⁻¹ mean(A')` and the fluctuations have mean zero. -/
theorem dirMean_towerField (hL : Odd L) : ∀ (k N : ℕ) [NeZero N]
    (A : LatticeLink (ι → ZMod N) ι → ℝ) (ζ : TowerFluct ι L N k),
    dirMean (towerField ι L k N A ζ) = ((L : ℝ) ^ k)⁻¹ • dirMean A
  | 0, _, _, A, _ => by
    rw [pow_zero, inv_one, one_smul]
    rfl
  | k + 1, N, _, A, ζ => by
    have hLr : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    have hB : torusLineAverage L N (blockMinimizer L N k A + sliceSqrt ι L N k *ᵥ ζ.head) = A := by
      rw [map_add, (torusLineAverage_blockMinimizer k A).1,
        (sliceSqrt_mulVec_mem_slice hL k ζ.head).1, add_zero]
    have hmB : dirMean (blockMinimizer L N k A + sliceSqrt ι L N k *ᵥ ζ.head) =
        ((L : ℝ))⁻¹ • dirMean A := by
      have h := dirMean_torusLineAverage (L := L) (N := N)
        (blockMinimizer L N k A + sliceSqrt ι L N k *ᵥ ζ.head)
      rw [hB] at h
      rw [h, smul_smul, inv_mul_cancel₀ hLr, one_smul]
    rw [towerField_succ, dirMean_linkTransport, dirMean_towerField hL k (L * N), hmB, smul_smul,
      pow_succ, mul_inv]

end Means

/-! ### The closed terminal shift -/

section Shift

variable {L : ℕ} [NeZero L]

/-- **The closed terminal shift** ([TP1, eq:term-closed-terminal-shift]): for a closed terminal
field `A^c`, `A_0^↓(A + A^c, ζ) = A_0^↓(A, ζ) + L^{-k} mean(A^c) + ∇λ`. -/
theorem exists_towerField_add_eq_of_curl_eq_zero (hL : Odd L) (k N : ℕ) [NeZero N]
    (A Ac : LatticeLink (ι → ZMod N) ι → ℝ) (hAc : curl (Pi.single · 1) Ac = 0)
    (ζ : TowerFluct ι L N k) :
    ∃ χ : (ι → ZMod (towerSize L N k)) → ℝ,
      towerField ι L k N (A + Ac) ζ = towerField ι L k N A ζ +
        (fun l ↦ ((L : ℝ) ^ k)⁻¹ * dirMean Ac l.dir) + gradient (Pi.single · 1) χ := by
  obtain ⟨φ, hφ⟩ := exists_eq_dirConst_add_gradient_of_curl_eq_zero hAc
  obtain ⟨ψ, hψ⟩ := iterSiteAverage_surjective (ι := ι) (L := L) (N := N) k φ
  have hY : curl (Pi.single · 1) (towerField ι L k N Ac 0) = 0 := by
    rw [curl_towerField_zero hL]
    exact curl_lineLandauMinimizer_eq_zero k hAc
  have hD : curl (Pi.single · 1) (fun l : LatticeLink (ι → ZMod (towerSize L N k)) ι ↦
      ((L : ℝ) ^ k)⁻¹ * dirMean Ac l.dir) = 0 :=
    curl_dirConst _ fun μ ↦ ((L : ℝ) ^ k)⁻¹ * dirMean Ac μ
  have hQD : iterLineAverage L N k (fun l : LatticeLink (ι → ZMod (towerSize L N k)) ι ↦
      ((L : ℝ) ^ k)⁻¹ * dirMean Ac l.dir) = fun c ↦ dirMean Ac c.dir :=
    iterLineAverage_dirConst k _
  have hZ : curl (Pi.single · 1) (towerField ι L k N Ac 0 -
      (fun l : LatticeLink (ι → ZMod (towerSize L N k)) ι ↦ ((L : ℝ) ^ k)⁻¹ * dirMean Ac l.dir) -
      gradient (Pi.single · 1) ψ) = 0 := by
    rw [map_sub, map_sub, hY, hD, curl_gradient, sub_zero, sub_zero]
  have hQZ : iterLineAverage L N k (towerField ι L k N Ac 0 -
      (fun l : LatticeLink (ι → ZMod (towerSize L N k)) ι ↦ ((L : ℝ) ^ k)⁻¹ * dirMean Ac l.dir) -
      gradient (Pi.single · 1) ψ) = 0 := by
    rw [map_sub, map_sub, iterLineAverage_towerField hL, hQD, iterLineAverage_gradient, hψ,
      sub_sub, sub_eq_zero]
    exact hφ
  obtain ⟨χ, -, hχ⟩ := exists_eq_gradient_of_curl_eq_zero_of_iterLineAverage_eq_zero k hZ hQZ
  refine ⟨ψ + χ, ?_⟩
  have hsplit := towerField_add (ι := ι) (L := L) k N A Ac ζ 0
  rw [add_zero] at hsplit
  have hYe : towerField ι L k N Ac 0 =
      (fun l : LatticeLink (ι → ZMod (towerSize L N k)) ι ↦ ((L : ℝ) ^ k)⁻¹ * dirMean Ac l.dir) +
        gradient (Pi.single · 1) ψ + gradient (Pi.single · 1) χ := by
    rw [← hχ]
    abel
  rw [hsplit, map_add, hYe]
  abel

/-- **A coarse gradient adds a fine gradient** ([TP1, §3.1]). -/
theorem exists_towerField_add_gradient_eq (hL : Odd L) (k N : ℕ) [NeZero N]
    (A : LatticeLink (ι → ZMod N) ι → ℝ) (φ : (ι → ZMod N) → ℝ) (ζ : TowerFluct ι L N k) :
    ∃ χ : (ι → ZMod (towerSize L N k)) → ℝ,
      towerField ι L k N (A + gradient (Pi.single · 1) φ) ζ =
        towerField ι L k N A ζ + gradient (Pi.single · 1) χ := by
  obtain ⟨χ, hχ⟩ := exists_towerField_add_eq_of_curl_eq_zero hL k N A _ (curl_gradient φ) ζ
  refine ⟨χ, ?_⟩
  have h0 : (fun l : LatticeLink (ι → ZMod (towerSize L N k)) ι ↦
      ((L : ℝ) ^ k)⁻¹ * (0 : ι → ℝ) l.dir) = 0 := by
    funext l
    simp
  rw [hχ, dirMean_gradient, h0, add_zero]

/-- **A constant terminal field adds the constant `L^{-k} c`** ([TP1, §3.1]: for the harmonic
twist, `L^{-k} c_θ = H_θ`, so its downward shift is `H_θ + ∇λ`). -/
theorem exists_towerField_add_dirConst_eq (hL : Odd L) (k N : ℕ) [NeZero N]
    (A : LatticeLink (ι → ZMod N) ι → ℝ) (c : ι → ℝ) (ζ : TowerFluct ι L N k) :
    ∃ χ : (ι → ZMod (towerSize L N k)) → ℝ,
      towerField ι L k N (A + fun l ↦ c l.dir) ζ =
        towerField ι L k N A ζ + (fun l ↦ ((L : ℝ) ^ k)⁻¹ * c l.dir) +
          gradient (Pi.single · 1) χ := by
  obtain ⟨χ, hχ⟩ := exists_towerField_add_eq_of_curl_eq_zero hL k N A _ (curl_dirConst _ c) ζ
  rw [dirMean_dirConst] at hχ
  exact ⟨χ, hχ⟩

end Shift

/-! ### The transverse part of a link field -/

section Transverse

variable {M : ℕ} [NeZero M]

variable (ι M) in
/-- **The closed link fields** of the torus, in the Euclidean space of link fields. -/
def closedFields : Submodule ℝ (EuclideanSpace ℝ (LatticeLink (ι → ZMod M) ι)) :=
  LinearMap.ker ((curl (X := ι → ZMod M) (ι := ι) (Pi.single · 1)) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (LatticeLink (ι → ZMod M) ι → ℝ)).toLinearMap)

omit [Fintype ι] [NeZero M] in
theorem toLp_mem_closedFields_iff {A : LatticeLink (ι → ZMod M) ι → ℝ} :
    WithLp.toLp 2 A ∈ closedFields ι M ↔ curl (Pi.single · 1) A = 0 :=
  Iff.rfl

/-- **The transverse part** of a link field: its orthogonal projection onto the complement of the
closed fields, the coclosed fields of mean zero `V_t` of [TP1, §3.1]. -/
def transversePart (A : LatticeLink (ι → ZMod M) ι → ℝ) : LatticeLink (ι → ZMod M) ι → ℝ :=
  WithLp.ofLp ((closedFields ι M).orthogonal.starProjection (WithLp.toLp 2 A))

theorem continuous_transversePart :
    Continuous (transversePart (ι := ι) (M := M)) :=
  (PiLp.continuous_ofLp 2 _).comp (((closedFields ι M).orthogonal.starProjection).continuous.comp
    (PiLp.continuous_toLp 2 _))

/-- The field minus its transverse part is closed. -/
theorem curl_sub_transversePart (A : LatticeLink (ι → ZMod M) ι → ℝ) :
    curl (Pi.single · 1) (A - transversePart A) = 0 := by
  have h : A - transversePart A =
      WithLp.ofLp (Submodule.starProjection (closedFields ι M) (WithLp.toLp 2 A)) := by
    rw [transversePart, Submodule.starProjection_orthogonal_val (K := closedFields ι M),
      WithLp.ofLp_sub, WithLp.ofLp_toLp, sub_sub_cancel]
  rw [h]
  exact Submodule.starProjection_apply_mem (closedFields ι M) (WithLp.toLp 2 A)

/-- **The transverse part has the curvature of the field.** -/
theorem curl_transversePart (A : LatticeLink (ι → ZMod M) ι → ℝ) :
    curl (Pi.single · 1) (transversePart A) = curl (Pi.single · 1) A := by
  have h := curl_sub_transversePart A
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

/-- **The transverse part is orthogonal to the closed fields.** -/
theorem transversePart_dotProduct_eq_zero (A : LatticeLink (ι → ZMod M) ι → ℝ)
    {c : LatticeLink (ι → ZMod M) ι → ℝ} (hc : curl (Pi.single · 1) c = 0) :
    transversePart A ⬝ᵥ c = 0 := by
  have h := Submodule.inner_right_of_mem_orthogonal (toLp_mem_closedFields_iff.2 hc)
    (Submodule.starProjection_apply_mem (closedFields ι M).orthogonal (WithLp.toLp 2 A))
  rw [← WithLp.toLp_ofLp (p := 2)
      ((closedFields ι M).orthogonal.starProjection (WithLp.toLp 2 A)),
    EuclideanSpace.real_inner_toLp_toLp, dotProduct_comm] at h
  exact h

/-- **The transverse part has mean zero.** -/
theorem dirMean_transversePart (A : LatticeLink (ι → ZMod M) ι → ℝ) :
    dirMean (transversePart A) = 0 := by
  classical
  funext μ
  have h := transversePart_dotProduct_eq_zero A
    (curl_dirConst (Pi.single · 1) (Pi.single μ 1 : ι → ℝ))
  have hsum := dotProduct_dirConst_single (transversePart A) μ
  rw [dirMean, ← hsum, h, mul_zero, Pi.zero_apply]

/-- **The transverse part depends only on the curvature.** -/
theorem transversePart_eq_of_curl_eq {A A' : LatticeLink (ι → ZMod M) ι → ℝ}
    (h : curl (Pi.single · 1) A = curl (Pi.single · 1) A') :
    transversePart A = transversePart A' := by
  have hmem : WithLp.toLp 2 (A - A') ∈ closedFields ι M := by
    rw [toLp_mem_closedFields_iff, map_sub, h, sub_self]
  have h0 : (closedFields ι M).orthogonal.starProjection (WithLp.toLp 2 (A - A')) = 0 := by
    rw [Submodule.starProjection_orthogonal_val (K := closedFields ι M),
      (Submodule.starProjection_eq_self_iff (K := closedFields ι M)).2 hmem, sub_self]
  rw [WithLp.toLp_sub, map_sub, sub_eq_zero] at h0
  simp only [transversePart, h0]

/-- **A field is its transverse part plus its mean plus a gradient** ([TP1, eq:term-unit-Hodge]). -/
theorem exists_transversePart_eq (A : LatticeLink (ι → ZMod M) ι → ℝ) :
    ∃ φ : (ι → ZMod M) → ℝ, transversePart A =
      A - (fun l ↦ dirMean A l.dir) - gradient (Pi.single · 1) φ := by
  obtain ⟨φ, hφ⟩ := exists_eq_dirConst_add_gradient_of_curl_eq_zero (curl_sub_transversePart A)
  refine ⟨φ, ?_⟩
  have hm : dirMean (A - transversePart A) = dirMean A := by
    rw [dirMean_sub, dirMean_transversePart, sub_zero]
  rw [hm] at hφ
  funext l
  have h := congrFun hφ l
  simp only [Pi.sub_apply, Pi.add_apply] at h ⊢
  linarith

end Transverse

/-! ### The terminal field is transverse -/

section Terminal

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The closed fields are in the kernel of the coarse form.** -/
theorem lineCoarseForm_mulVec_eq_zero (k : ℕ) {v : LatticeLink (ι → ZMod N) ι → ℝ}
    (hv : curl (Pi.single · 1) v = 0) : lineCoarseForm L N k *ᵥ v = 0 := by
  have h : (lineCoarseForm L N k *ᵥ v) ⬝ᵥ (lineCoarseForm L N k *ᵥ v) = 0 := by
    rw [dotProduct_lineCoarseForm_mulVec, curl_lineLandauMinimizer_eq_zero k hv]
    simp
  exact dotProduct_self_eq_zero.1 h

/-- **The terminal field `A_* = S_* ξ` has mean zero**: `S_*` vanishes on the kernel of `Δ_k`,
which contains the constant fields. -/
theorem dirMean_towerTerminalRoot_mulVec (k : ℕ) (ξ : LatticeLink (ι → ZMod N) ι → ℝ) :
    dirMean (towerTerminalRoot ι L N k *ᵥ ξ) = 0 := by
  classical
  set Δ := lineCoarseForm (ι := ι) L N k
  set S := towerTerminalRoot ι L N k
  have hS : S = pseudoInvSqrt Δ := rfl
  have hsa : IsSelfAdjoint Δ := (posSemidef_lineCoarseForm (ι := ι) (L := L) (N := N) k).1
  have hcomm : S * Δ = Δ * S := by
    have h := (cfc_commute_cfc (fun t : ℝ ↦ if t = 0 then 0 else (√t)⁻¹) id Δ).eq
    rwa [cfc_id ℝ Δ hsa] at h
  have hSv : ∀ v, curl (Pi.single · 1) v = 0 → S *ᵥ v = 0 := by
    intro v hv
    have hΔv := lineCoarseForm_mulVec_eq_zero (L := L) k hv
    have hP : supportProjection Δ *ᵥ v = 0 := by
      rw [← pseudoInvSqrt_mul_mul_self (posSemidef_lineCoarseForm k), ← hS, Matrix.mul_assoc,
        ← hcomm, ← Matrix.mul_assoc, ← mulVec_mulVec, hΔv, mulVec_zero]
    rw [hS, ← pseudoInvSqrt_mul_supportProjection, ← mulVec_mulVec, ← hS, hP, mulVec_zero]
  funext μ
  set v : LatticeLink (ι → ZMod N) ι → ℝ := fun l ↦ (Pi.single μ 1 : ι → ℝ) l.dir
  have hv := hSv v (curl_dirConst _ _)
  have hsum : (S *ᵥ ξ) ⬝ᵥ v = ∑ z, (S *ᵥ ξ) ⟨z, μ⟩ := dotProduct_dirConst_single _ μ
  have h0 : (S *ᵥ ξ) ⬝ᵥ v = 0 := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hS, transpose_pseudoInvSqrt, ← hS,
      hv, zero_dotProduct]
  rw [dirMean, ← hsum, h0, mul_zero, Pi.zero_apply]

end Terminal

end LatticeGauge.Abelian
