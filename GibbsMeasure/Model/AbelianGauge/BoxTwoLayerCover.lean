/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalPolynomialNormalForm
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.FinsumTranspose

/-!
# Two-layer box integrands with a character are polynomials of the class `𝒫₁(c)`

QED3.tex 31a47c5:3420–3443 (the class `𝒫₁(c)` of the two-layer principle) and :3986–4024 (the
two-layer terms `φ_χ x.1` of the reduction of a curvature character). A two-layer box integrand at
the link plane `c = {x_μ = h + ½}` (`IsBoxTwoLayer`, coefficients on the slab links
`boxSlabLinks B μ h 1 D`, fields in the last thin layer of the plane `h` and the first thin layer of
the plane `h + 1`), multiplied by the character `φ_χ` of a plaquette exponent `χ` of `ℤ^{n+1}` whose
divergence `d*χ` lies on the same slab links, is on every torus injective on the box the unsigned
reading of a polynomial `∑_u b_u e^{i⟨δ_u, Â⟩} Ψ_u` in the class over which
`diag_two_layer_principle` quantifies at `(ν, t₀) = (μ, h)`: `d*δ_u = q 𝔮(Ψ_u)`, `δ_u` on the slab
links, the fields of `Ψ_u` at the two ends of the bonds crossing `c`.

* `AbelianGauge.val_thinLayer_inr_eq_zero_iff`, `val_thinLayer_inr_eq_last_iff`: the first thin
  layer in the direction `μ` is `r.left μ = -1 ∧ r.right 0 = μ`, the last `r.left μ = 1 ∧
  r.right 0 = μ` (the labels of the two layers).
* `AbelianGauge.crossingEnd_iff_thinLayer`: the first thin layer of the plane `h + 1` is exactly
  the set of type-`n + 1` neighbours (`chamberNeighbor … (Fin.last (n + 1))`) of the ends
  `(x; r)`, `x_μ = h`, `r.left μ = 1`, `r.right 0 = μ` (the converse of
  `exists_crossingEnd_of_thinLayer`).
* `AbelianGauge.exists_linkEquiv_of_mem_boxSlabLinks`: the slab links of `h, h + 1` are the
  links of the support class of `diag_two_layer_principle` at `(μ, h)`.
* `AbelianGauge.pairing_eq_finsum_mul_coboundary`, `pairing_coboundary_zero_eq_zero_of_codiff`,
  `char_boxPush_fieldStrength_eq_char`: for a finitely supported plaquette exponent `χ` of
  `ℤ^{n+1}` and `δ = d*χ`, `⟨δ, A⟩ = ⟨χ, dA⟩` (summation by parts, `finsum_coboundary_mul`), so
  `δ` is gauge invariant and at a lift `Â` of a configuration of a torus injective on the box
  `φ_χ(F) = e^{i⟨δ, Â⟩}`.
* `AbelianGauge.IsBoxTwoLayer.exists_char_smul_eq_polynomial`: the refinement of
  `exists_boxIntegrand_eq_polynomial` to two-layer box integrands times a character, keeping the
  slab-link supports of the exponents and the two-layer chamber labels of the monomials.
* `AbelianGauge.exists_isBoxTwoLayer_char_witness`: the hypotheses hold on `ℤ³` with a nonzero
  divergence `d*χ` (a spatial unit plaquette of the plane `x₀ = 0`).
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField ExteriorAlgebra Function

namespace AbelianGauge

/-! ### The labels of the two thin layers -/

section Labels

variable {n : ℕ}

/-- **The first thin layer in the direction `μ`** is the chamber label with `r.left μ = -1` and
`r.right 0 = μ` (the coordinate of modulus `v₁` is the `μ`-th one, negative). -/
theorem val_thinLayer_inr_eq_zero_iff (μ : Fin (n + 1)) (σ : SignedPerm (Fin (n + 1))) :
    (thinLayer μ (SemidirectProduct.inr σ) : ℕ) = 0 ↔ σ.left μ = -1 ∧ σ.right 0 = μ := by
  have hval := val_thinLayer μ (SemidirectProduct.inr σ)
  have hL : layerSign μ (SemidirectProduct.inr σ) = σ.left μ := rfl
  have hM : modulusIndex μ (SemidirectProduct.inr σ) = σ.right⁻¹ μ := rfl
  have hm : ((σ.right⁻¹ μ : Fin (n + 1)) : ℕ) < n + 1 := (σ.right⁻¹ μ).isLt
  rw [hL, hM] at hval
  constructor
  · intro h
    rw [h] at hval
    split_ifs at hval with hs
    · omega
    · have h0 : σ.right⁻¹ μ = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact ⟨(Int.units_eq_one_or _).resolve_left fun h' ↦ hs (by rw [h']; rfl),
        (Equiv.Perm.inv_eq_iff_eq.1 h0).symm⟩
  · rintro ⟨hs, hr⟩
    have h0 : σ.right⁻¹ μ = 0 := Equiv.Perm.inv_eq_iff_eq.2 hr.symm
    rw [hval, ite_eq_right (by simp [hs]), h0, Fin.val_zero]

/-- **The last thin layer in the direction `μ`** is the chamber label with `r.left μ = 1` and
`r.right 0 = μ`. -/
theorem val_thinLayer_inr_eq_last_iff (μ : Fin (n + 1)) (σ : SignedPerm (Fin (n + 1))) :
    (thinLayer μ (SemidirectProduct.inr σ) : ℕ) = 2 * n + 1 ↔ σ.left μ = 1 ∧ σ.right 0 = μ := by
  have hval := val_thinLayer μ (SemidirectProduct.inr σ)
  have hL : layerSign μ (SemidirectProduct.inr σ) = σ.left μ := rfl
  have hM : modulusIndex μ (SemidirectProduct.inr σ) = σ.right⁻¹ μ := rfl
  have hm : ((σ.right⁻¹ μ : Fin (n + 1)) : ℕ) < n + 1 := (σ.right⁻¹ μ).isLt
  rw [hL, hM] at hval
  constructor
  · intro h
    rw [h] at hval
    split_ifs at hval with hs
    · have h0 : σ.right⁻¹ μ = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact ⟨Units.ext hs, (Equiv.Perm.inv_eq_iff_eq.1 h0).symm⟩
    · omega
  · rintro ⟨hs, hr⟩
    have h0 : σ.right⁻¹ μ = 0 := Equiv.Perm.inv_eq_iff_eq.2 hr.symm
    rw [hval, ite_eq_left (by simp [hs]), h0, Fin.val_zero, Nat.sub_zero]

/-- **The first thin layer of the plane `h + 1` is the set of type-`n + 1` neighbours of the
crossing ends** (QED3.tex 31a47c5:3434–3440, `𝒳_{j+1,1}`): a chamber site `(y; σ)` has
`y_μ = h + 1` and thin layer `0` in the direction `μ` iff it is `chamberNeighbor … (x, r)
(Fin.last (n + 1))` for an end `(x; r)` with `x_μ = h`, `r.left μ = 1`, `r.right 0 = μ`. -/
theorem crossingEnd_iff_thinLayer {μ : Fin (n + 1)} {h : ℤ} {y : Fin (n + 1) → ℤ}
    {σ : SignedPerm (Fin (n + 1))} :
    (y μ = h + 1 ∧ (thinLayer μ (SemidirectProduct.inr σ) : ℕ) = 0) ↔
      ∃ (x : Fin (n + 1) → ℤ) (r : SignedPerm (Fin (n + 1))), x μ = h ∧ r.left μ = 1 ∧
        r.right 0 = μ ∧ (y, σ) = chamberNeighbor (AddMonoidHom.id _) (x, r) (Fin.last (n + 1)) := by
  constructor
  · intro hy
    obtain ⟨x, r, hx, hl, hr, hcase⟩ := exists_crossingEnd_of_thinLayer (.inr hy)
    refine ⟨x, r, hx, hl, hr, hcase.resolve_left fun he ↦ ?_⟩
    have h1 := congrArg (fun z : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)) ↦ z.1 μ) he
    simp only at h1
    have h2 := hy.1
    omega
  · rintro ⟨x, r, hx, hl, hr, he⟩
    have h1 : y = (chamberNeighbor (AddMonoidHom.id _) (x, r) (Fin.last (n + 1))).1 :=
      congrArg Prod.fst he
    have h2 : σ = (chamberNeighbor (AddMonoidHom.id _) (x, r) (Fin.last (n + 1))).2 :=
      congrArg Prod.snd he
    rw [chamberNeighbor_snd] at h2
    rw [chamberNeighbor_last_fst] at h1
    refine ⟨?_, (val_thinLayer_inr_eq_zero_iff μ σ).2 ⟨?_, ?_⟩⟩
    · rw [h1]
      simp only [hr, hl, AddMonoidHom.id_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Units.val_one, smul_eq_mul, mul_one, hx]
    · have h3 := left_mul_wallReflection_last_right r
      rw [hr, hl] at h3
      rw [h2]
      exact h3
    · rw [h2, right_mul_wallReflection_last_right, hr]

/-- **The slab links of the planes `h, h + 1` are in the support class of the two-layer
principle** at `(ν, t₀) = (μ, h)`: links of the planes `x_μ = h`, `x_μ = h + 1` transverse to `μ`,
and the links between them. -/
theorem exists_linkEquiv_of_mem_boxSlabLinks {B : Finset (Fin (n + 1) → ℤ)} {μ : Fin (n + 1)}
    {h : ℤ} {D : ℕ} {b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1}
    (hb : b ∈ boxSlabLinks B μ h 1 D) :
    ∃ (x : Fin (n + 1) → ℤ) (μ' : Fin (n + 1)), b = linkEquiv (x, μ') ∧
      ((x μ = h ∨ x μ = h + 1) ∧ μ' ≠ μ ∨ x μ = h ∧ μ' = μ) := by
  obtain ⟨⟨x, μ'⟩, rfl⟩ := linkEquiv.surjective b
  obtain ⟨h1, h2, h3, -⟩ := hb
  rw [Equiv.symm_apply_apply] at h3
  change h ≤ x μ at h1
  change x μ ≤ h + ((1 : ℕ) : ℤ) at h2
  change x μ = h + ((1 : ℕ) : ℤ) → μ' ≠ μ at h3
  refine ⟨x, μ', rfl, ?_⟩
  by_cases hμ : μ' = μ
  · exact .inr ⟨by by_contra hne; exact h3 (by omega) hμ, hμ⟩
  · exact .inl ⟨by omega, hμ⟩

end Labels

/-! ### The divergence of a plaquette exponent -/

section Divergence

variable {n : ℕ}

/-- **`⟨d*χ, A⟩ = ⟨χ, dA⟩` for a finitely supported plaquette exponent of `ℤ^{n+1}`**
(summation by parts, `finsum_coboundary_mul`): a link exponent `δ` with `δ = d*χ` pairs with every
link field `A` as `χ` pairs with its curl. -/
theorem pairing_eq_finsum_mul_coboundary
    {χ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ} (hχ : (support χ).Finite)
    {δ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℝ}
    (hδ : ∀ b, δ b = codiff (fun i ↦ Pi.single i 1) 1 χ b)
    (A : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    pairing δ A = ∑ᶠ σ, χ σ * coboundary (fun i ↦ Pi.single i 1) 1 A σ := by
  have hsub : support (fun b ↦ δ b * A b) ⊆ (δ.support : Set _) := fun b hb ↦
    Finsupp.mem_support_iff.2 fun h ↦ (mem_support.1 hb) (by rw [h, zero_mul])
  calc pairing δ A = ∑ b ∈ δ.support, δ b * A b := pairing_apply δ A
    _ = ∑ᶠ b, δ b * A b := (finsum_eq_sum_of_support_subset _ hsub).symm
    _ = ∑ᶠ b, A b * codiff (fun i ↦ Pi.single i 1) 1 χ b :=
        finsum_congr fun b ↦ by rw [hδ b, mul_comm]
    _ = ∑ᶠ σ, coboundary (fun i ↦ Pi.single i 1) 1 A σ * χ σ :=
        (finsum_coboundary_mul _ A hχ).symm
    _ = ∑ᶠ σ, χ σ * coboundary (fun i ↦ Pi.single i 1) 1 A σ :=
        finsum_congr fun σ ↦ mul_comm _ _

/-- **The divergence of a plaquette exponent is gauge invariant**: `⟨d*χ, dλ⟩ = ⟨χ, d dλ⟩ = 0`
for every real gauge `λ` (the gauge condition `d*δ = 0` of the class `𝒫`). -/
theorem pairing_coboundary_zero_eq_zero_of_codiff
    {χ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ} (hχ : (support χ).Finite)
    {δ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℝ}
    (hδ : ∀ b, δ b = codiff (fun i ↦ Pi.single i 1) 1 χ b)
    (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ) :
    pairing δ (coboundary (fun i ↦ Pi.single i 1) 0 l) = 0 := by
  have h0 : coboundary (fun i ↦ (Pi.single i 1 : Fin (n + 1) → ℤ)) 1
      (coboundary (fun i ↦ Pi.single i 1) 0 l) = 0 := coboundary_coboundary l
  rw [pairing_eq_finsum_mul_coboundary hχ hδ, h0]
  simp

/-- **A curvature character of the box at a lift is the character of its divergence**: on a torus
`p` injective on the box `B`, for a plaquette exponent `χ` of `ℤ^{n+1}` based in `B`, `δ = d*χ` and
a lift `Â` of the configuration `c` on `ℤ^{n+1}`, `φ_χ(F) = e^{i⟨δ, Â⟩}` (`F` the field strength of
`c`, `φ_χ` the character of the torus reading of `χ`). -/
theorem char_boxPush_fieldStrength_eq_char {X : Type*} [AddCommGroup X] [Finite X] [DecidableEq X]
    (p : (Fin (n + 1) → ℤ) →+ X) {B : Finset (Fin (n + 1) → ℤ)} (hp : Set.InjOn p B)
    {χ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ} (hχ : ∀ σ, χ σ ≠ 0 → σ.site ∈ B)
    {δ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℝ}
    (hδ : ∀ b, δ b = codiff (fun i ↦ Pi.single i 1) 1 χ b) {r : ℝ}
    {c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1}
    {Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hÂ : IsLiftOn p c Set.univ Set.univ Â) :
    char (Finsupp.equivFunOnFinite.symm (boxPush B p χ)) (fieldStrength _ r 1 c) = char δ Â := by
  have := Fintype.ofFinite X
  have key : pairing (Finsupp.equivFunOnFinite.symm (boxPush B p χ)) (fieldStrength _ r 1 c) =
      pairing δ Â := by
    rw [pairing_eq_finsum_mul_coboundary (finite_support_of_site_mem B.finite_toSet hχ) hδ,
      AbelianGauge.pairing_eq_sum, Finsupp.coe_equivFunOnFinite_symm,
      finsum_eq_sum_sum_of_site_mem (T := B)
        (g := fun σ ↦ χ σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ)
        fun σ hσ ↦ hχ σ (left_ne_zero_of_mul hσ)]
    refine (sum_boxPush hp χ (fun τ v ↦ v * fieldStrength _ r 1 c τ) fun τ ↦ zero_mul _).trans
      (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_)
    exact congrArg (χ ⟨x, I⟩ * ·) (hÂ.2 ⟨x, I⟩ (Set.mem_univ _)).symm
  rw [char_apply, char_apply, key]

/-- **The divergence of a finitely supported plaquette exponent is a finitely supported link
exponent** (`finite_support_codiff`). -/
theorem exists_finsupp_eq_codiff {χ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ}
    (hχ : (support χ).Finite) :
    ∃ δ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℝ,
      ∀ b, δ b = codiff (fun i ↦ Pi.single i 1) 1 χ b :=
  ⟨Finsupp.ofSupportFinite _ (finite_support_codiff (fun i ↦ (Pi.single i 1 : Fin (n + 1) → ℤ))
    hχ), fun b ↦ by rw [Finsupp.ofSupportFinite_coe]⟩

/-- **A family of finitely supported functions is a family of finitely supported maps.** -/
theorem exists_finsupp_coe_eq {ι α M : Type*} [Zero M] {f : ι → α → M}
    (hf : ∀ i, (support (f i)).Finite) : ∃ g : ι → α →₀ M, ∀ i, ⇑(g i) = f i :=
  ⟨fun i ↦ Finsupp.ofSupportFinite (f i) (hf i), fun _ ↦ Finsupp.ofSupportFinite_coe⟩

end Divergence

/-! ### Two-layer box integrands as polynomials of `𝒫₁(c)` -/

section TwoLayer

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

omit [DecidableEq s] in
/-- **The reading of the selected terms times a character**: on a torus injective on `B` (box
spinors ordered by their chamber spinors), for integer exponents `k_u` on links based in `B` and a
plaquette exponent `χ` based in `B` with `δ = d*χ`,
`φ_χ(F) ∑_u χ_{k_u} (a_u e_{S_u}) = ι_p(∑_u a_u e^{i⟨δ + q k_u, Â⟩} Ψ_u)`, `Ψ_u` the covering
generators of `S_u` (`sum_linkChar_smul_map_boxGen_eq_coverQuot`,
`char_boxPush_fieldStrength_eq_char`). -/
theorem char_smul_sum_linkChar_smul_map_boxGen_eq [LinearOrder (BoxSpinor B s)]
    (hord : ∀ a b : BoxSpinor B s, a ≤ b ↔ BoxSpinor.incl a ≤ BoxSpinor.incl b)
    {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] (p : (Fin (n + 1) → ℤ) →+ X)
    (hp : Set.InjOn p B) {q r : ℝ} (hrq : r * q = 2 * Real.pi) {m : ℕ}
    (k : Fin m → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℤ)
    (hk : ∀ u, ∀ b ∈ (k u).support, b.site ∈ B) (S : Fin m → Finset (BoxSpinor B s ×ₗ Fin 2))
    (a : Fin m → ℂ) {χ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ}
    (hχ : ∀ σ, χ σ ≠ 0 → σ.site ∈ B) {δ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℝ}
    (hδ : ∀ b, δ b = codiff (fun i ↦ Pi.single i 1) 1 χ b)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    char (Finsupp.equivFunOnFinite.symm (boxPush B p χ)) (fieldStrength _ r 1 c) •
        ∑ u, linkChar p r (boxPush B p ⇑(k u)) c • map (Function.ExtendByZero.linearMap ℂ ℂ
          (boxGen p)) (a u • (Pi.basisFun ℂ (BoxSpinor B s ×ₗ Fin 2)).ExteriorAlgebra (S u)) =
      coverQuot p (liftRead p (fun Â ↦ ∑ u, a u •
        (char (δ + q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (k u)) Â •
          (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
            (CoverGen n s →₀ ℂ)).ExteriorAlgebra
              ((S u).map ⟨boxCoverGen, boxCoverGen_injective⟩))) c) := by
  rw [sum_linkChar_smul_map_boxGen_eq_coverQuot hord p hp hrq k hk S a c,
    char_boxPush_fieldStrength_eq_char p hp hχ hδ (isLiftOn_epsilon p c)]
  simp only [liftRead]
  rw [← map_smul (coverQuot p), Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [char_add, BoundedContinuousFunction.coe_mul, Pi.mul_apply, mul_smul]
  exact smul_comm _ _ _

omit [Fintype s] [DecidableEq s] in
/-- **The box spinors ordered by their chamber spinors of `ℤ^{n+1}`** (`LinearOrder.lift'` along
the injective `BoxSpinor.incl`; the order of `map_extendByZero_boxGen_basis`). -/
theorem exists_linearOrder_boxSpinor_incl :
    ∃ _ : LinearOrder (BoxSpinor B s),
      ∀ a b : BoxSpinor B s, a ≤ b ↔ BoxSpinor.incl a ≤ BoxSpinor.incl b :=
  ⟨LinearOrder.lift' _ BoxSpinor.incl_injective, fun _ _ ↦ Iff.rfl⟩

omit [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The selected expansion of a two-layer box integrand, with finitely supported exponents**
(`exists_boxSelected_basis` on the slab links of `h, h + 1` at depth `D ≥ 1`): finitely many terms
`a_u χ_{k_u} e_{S_u}`, `k_u` finitely supported on the slab links, the fields of `S_u` in the two
thin layers of the link plane, `d*k_u = 𝔮(S_u)`, with the functional of the integrand on every
torus injective on `B`. -/
theorem exists_selected_finsupp_of_mem_boxFields [LinearOrder (BoxSpinor B s)] {r : ℝ}
    {μ : Fin (n + 1)} {h : ℤ} {D : ℕ} (hD : 1 ≤ D)
    {y : ExteriorAlgebra (BoxLinks n r (boxSlabLinks B μ h 1 D))
      (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r (boxSlabLinks B μ h 1 D))}
    (hy : y ∈ boxFields B s (boxSlabLinks B μ h 1 D) {q | (((ofLex q).1.1.1.1 μ = h ∧
        (thinLayer μ (SemidirectProduct.inr (ofLex q).1.1.2) : ℕ) = 2 * n + 1) ∨
      ((ofLex q).1.1.1.1 μ = h + 1 ∧
        (thinLayer μ (SemidirectProduct.inr (ofLex q).1.1.2) : ℕ) = 0)) ∧
      IsInnerIn B D (ofLex q).1.1.1.1}) :
    ∃ (m : ℕ) (k : Fin m → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℤ)
      (S : Fin m → Finset (BoxSpinor B s ×ₗ Fin 2)) (a : Fin m → ℂ),
      (∀ u, ∀ b ∈ (k u).support, b ∈ boxSlabLinks B μ h 1 D) ∧
      (∀ u, ∀ q ∈ S u, (((ofLex q).1.1.1.1 μ = h ∧
          (thinLayer μ (SemidirectProduct.inr (ofLex q).1.1.2) : ℕ) = 2 * n + 1) ∨
        ((ofLex q).1.1.1.1 μ = h + 1 ∧
          (thinLayer μ (SemidirectProduct.inr (ofLex q).1.1.2) : ℕ) = 0))) ∧
      (∀ u v, codiff (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 0 ⇑(k u)
          (vertexEquiv v) = boxCharge B (S u) v) ∧
      ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
        [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
        (τ : CubicalCell X (Fin (n + 1)) 1 → Circle), Set.InjOn p B → 0 < r →
        ∀ Φ : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ,
          Measurable (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
            Φ (fieldStrength _ r 1 c)) →
          (∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
            ‖Φ (fieldStrength _ r 1 c)‖ ≤ C) →
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
              boxIntegrand p (mapRingHom (BoxLinks n r (boxSlabLinks B μ h 1 D)).subtype y) c) =
            chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
              ∑ u, linkChar p r (boxPush B p ⇑(k u)) c •
                map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p))
                  (a u • (Pi.basisFun ℂ _).ExteriorAlgebra (S u))) := by
  have hΛ : ∀ b ∈ boxSlabLinks B μ h 1 D, IsInnerIn B 1 b.site := fun b hb ↦ hb.2.2.2.mono hD
  refine (exists_boxSelected_basis γ w ρ M hΛ hy).elim fun m hm ↦ hm.elim fun k hm ↦
    hm.elim fun S hm ↦ hm.elim fun a hm ↦ ?_
  have hkΛ : ∀ i b, k i b ≠ 0 → b ∈ boxSlabLinks B μ h 1 D := fun i b hb ↦ by
    by_contra h'
    exact hb (hm.1 i b h')
  have hfin : ∀ i, (support (k i)).Finite := fun i ↦
    ((finite_setOf_site_mem B.finite_toSet).subset fun b hb ↦ (hΛ b hb).mem).subset
      fun b hb ↦ hkΛ i b hb
  refine (exists_finsupp_coe_eq hfin).elim fun kf hkf ↦ ⟨m, kf, S, a, fun u b hb ↦
    hkΛ u b (by rw [← hkf u]; exact Finsupp.mem_support_iff.1 hb), fun u q hq ↦ (hm.2.1 u q hq).1,
    fun u v ↦ by rw [hkf u]; exact hm.2.2.1 u v, ?_⟩
  simp only [hkf]
  exact hm.2.2.2

/-- **The selected expansion times a character is the reading of a polynomial**: on a torus
injective on `B` where the box integrand `Y` has the functional of `∑_u a_u χ_{k_u} e_{S_u}`
against every bounded measurable bosonic factor, `Z[(Φ φ_χ)(F) Y] = Z[Φ(F) ι_p P]`,
`P = ∑_u a_u e^{i⟨δ + q k_u, Â⟩} Ψ_u`, `δ = d*χ` (`char_smul_sum_linkChar_smul_map_boxGen_eq`). -/
theorem chamberFunctional_char_smul_eq_of_selected [LinearOrder (BoxSpinor B s)]
    (hord : ∀ a b : BoxSpinor B s, a ≤ b ↔ BoxSpinor.incl a ≤ BoxSpinor.incl b)
    {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (hp : Set.InjOn p B) {q r : ℝ}
    (hrq : r * q = 2 * Real.pi)
    {Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)} {m : ℕ}
    (k : Fin m → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℤ)
    (hk : ∀ u, ∀ b ∈ (k u).support, b.site ∈ B) (S : Fin m → Finset (BoxSpinor B s ×ₗ Fin 2))
    (a : Fin m → ℂ)
    (hT : ∀ Φ : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ,
      Measurable (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
        Φ (fieldStrength _ r 1 c)) →
      (∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
        ‖Φ (fieldStrength _ r 1 c)‖ ≤ C) →
      chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) • boxIntegrand p Y c) =
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
          ∑ u, linkChar p r (boxPush B p ⇑(k u)) c •
            map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p))
              (a u • (Pi.basisFun ℂ _).ExteriorAlgebra (S u))))
    {χ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ} (hχ : ∀ σ, χ σ ≠ 0 → σ.site ∈ B)
    {δ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℝ}
    (hδ : ∀ b, δ b = codiff (fun i ↦ Pi.single i 1) 1 χ b)
    (Φ : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ)
    (hΦm : Measurable (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      Φ (fieldStrength _ r 1 c)))
    (hΦb : ∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      ‖Φ (fieldStrength _ r 1 c)‖ ≤ C) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ (Φ (fieldStrength _ r 1 c) *
        char (Finsupp.equivFunOnFinite.symm (boxPush B p χ)) (fieldStrength _ r 1 c)) •
        boxIntegrand p Y c) =
      chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
        coverQuot p (liftRead p (fun Â ↦ ∑ u, a u •
          (char (δ + q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (k u)) Â •
            (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
              (CoverGen n s →₀ ℂ)).ExteriorAlgebra
                ((S u).map ⟨boxCoverGen, boxCoverGen_injective⟩))) c)) := by
  obtain ⟨C, hC⟩ := hΦb
  have hm' : Measurable fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      Φ (fieldStrength _ r 1 c) *
        char (Finsupp.equivFunOnFinite.symm (boxPush B p χ)) (fieldStrength _ r 1 c) :=
    hΦm.mul ((char _).continuous.measurable.comp measurable_fieldStrength)
  have hb' : ∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      ‖Φ (fieldStrength _ r 1 c) *
        char (Finsupp.equivFunOnFinite.symm (boxPush B p χ)) (fieldStrength _ r 1 c)‖ ≤ C :=
    ⟨C, fun c ↦ by rw [norm_mul, norm_char_apply, mul_one]; exact hC c⟩
  refine (hT (fun F ↦ Φ F * char (Finsupp.equivFunOnFinite.symm (boxPush B p χ)) F) hm'
    hb').trans (congrArg (chamberFunctional p γ w ρ M τ r) (funext fun c ↦ ?_))
  rw [← char_smul_sum_linkChar_smul_map_boxGen_eq hord p hp hrq k hk S a hχ hδ c, mul_smul]

/-- **A two-layer box integrand times a character is a polynomial of the class `𝒫₁(c)`**
(QED3.tex 31a47c5:3420–3443 and :3986–4024; the refinement of `exists_boxIntegrand_eq_polynomial`
to `IsBoxTwoLayer`): let `Y` be a two-layer box integrand at the link plane `c = {x_μ = h + ½}` at
depth `D ≥ 1`, and `χ` a plaquette exponent of `ℤ^{n+1}` based in `B` whose divergence `d*χ` lies
on the slab links `boxSlabLinks B μ h 1 D` (for the reduction of a curvature character,
`χ = β + dU`, the second conjunct of `exists_charTwoLayer_forall_isometry_diagTorus`). Then there
are finitely many `b_u`, real link exponents `δ_u` and monomials `Ψ_u` with
* `d*δ_u = q 𝔮(Ψ_u)` (pairing form, every real gauge),
* `δ_u` on the slab links (`δ_u = d*χ + q k_u`, `k_u` the integer exponents of the gauge selection
  `exists_boxSelected_basis`, on the coefficient links of `Y`),
* every field of `Ψ_u` at an end `(x; r)` of a bond crossing `c` (`x_μ = h`, `r.left μ = 1`,
  `r.right 0 = μ`) or at its type-`n + 1` neighbour (`exists_crossingEnd_of_thinLayer`), over `B`,

such that on every torus `p` injective on `B`, in every background and against every bounded
measurable function `Φ` of the field strength,
`Z[(Φ φ_χ)(F) Y] = Z[Φ(F) ι_p(∑_u b_u e^{i⟨δ_u, Â⟩} Ψ_u)]` (unsigned reading
`coverQuot ∘ liftRead`). No enlargement of the box is needed. -/
theorem IsBoxTwoLayer.exists_char_smul_eq_polynomial
    {q r : ℝ} (hrq : r * q = 2 * Real.pi) {μ : Fin (n + 1)} {h : ℤ} {D : ℕ} (hD : 1 ≤ D)
    {Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    (hY : IsBoxTwoLayer B s μ h D Y)
    {χ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ} (hχ : ∀ σ, χ σ ≠ 0 → σ.site ∈ B)
    (hχδ : ∀ b, codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 χ b ≠ 0 →
      b ∈ boxSlabLinks B μ h 1 D) :
    ∃ (N : ℕ) (bY : Fin N → ℂ) (δ : Fin N → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℝ)
      (Ψ : Fin N → Finset (CoverGen n s)),
      (∀ u l, pairing (δ u) (coboundary (fun i ↦ Pi.single i 1) 0 l) =
        q * chargePairing l (Ψ u)) ∧
      (∀ u, ∀ b ∈ (δ u).support, b ∈ boxSlabLinks B μ h 1 D) ∧
      (∀ u, ∀ g ∈ Ψ u, ∃ (x : Fin (n + 1) → ℤ) (r' : SignedPerm (Fin (n + 1))) (α : s)
        (e : Fin 2), x μ = h ∧ r'.left μ = 1 ∧ r'.right 0 = μ ∧
          (g = toLex (((x, r'), α), e) ∨
            g = toLex ((chamberNeighbor (AddMonoidHom.id _) (x, r') (Fin.last (n + 1)), α), e))) ∧
      (∀ u, ∀ g ∈ Ψ u, (ofLex g).1.1.1 ∈ B) ∧
      ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
        [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
        (τ : CubicalCell X (Fin (n + 1)) 1 → Circle), Set.InjOn p B → 0 < r →
        ∀ Φ : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ,
          Measurable (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
            Φ (fieldStrength _ r 1 c)) →
          (∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
            ‖Φ (fieldStrength _ r 1 c)‖ ≤ C) →
          chamberFunctional p γ w ρ M τ r (fun c ↦ (Φ (fieldStrength _ r 1 c) *
              char (Finsupp.equivFunOnFinite.symm (boxPush B p χ)) (fieldStrength _ r 1 c)) •
              boxIntegrand p Y c) =
            chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
              coverQuot p (liftRead p (fun Â ↦ ∑ u, bY u • (char (δ u) Â •
                (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
                  (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψ u))) c)) := by
  classical
  obtain ⟨y, hy, rfl⟩ := hY
  refine (exists_linearOrder_boxSpinor_incl (B := B) (s := s)).elim fun _ hord ↦ ?_
  refine (exists_selected_finsupp_of_mem_boxFields γ w ρ M hD hy).elim fun m hm ↦
    hm.elim fun k hm ↦ hm.elim fun S hm ↦ hm.elim fun a hm ↦ ?_
  have hkin := hm.1
  have hχδ' : ∀ b, codiff (fun i ↦ (Pi.single i 1 : Fin (n + 1) → ℤ)) 1 χ b ≠ 0 →
      b ∈ boxSlabLinks B μ h 1 D := by
    simpa only [AddMonoidHom.id_apply] using hχδ
  refine (exists_finsupp_eq_codiff (finite_support_of_site_mem B.finite_toSet hχ)).elim
    fun δχ hδχ' ↦ ⟨m, a, fun u ↦ δχ + q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (k u),
      fun u ↦ (S u).map ⟨boxCoverGen, boxCoverGen_injective⟩, fun u l ↦ ?_, fun u b hb ↦ ?_,
      fun u g hg ↦ ?_, fun u g hg ↦ ?_, fun X _ _ _ _ p τ hp hr ↦
        chamberFunctional_char_smul_eq_of_selected γ w ρ M hord p τ hp hrq k
          (fun u b hb ↦ (hkin u b hb).2.2.2.mem) S a (hm.2.2.2 X p τ hp hr) hχ hδχ'⟩
  · rw [pairing_add_left, pairing_coboundary_zero_eq_zero_of_codiff
      (finite_support_of_site_mem B.finite_toSet hχ) hδχ' l, zero_add, pairing_smul_left,
      pairing_coboundary_eq_chargePairing_of_codiff (k := k u)
        (fun b hb ↦ (hkin u b hb).2.2.2.mono hD) (hm.2.2.1 u) l]
  · rcases Finset.mem_union.1 (Finsupp.support_add hb) with h1 | h1
    · exact hχδ' b fun h0 ↦ (Finsupp.mem_support_iff.1 h1) ((hδχ' b).trans h0)
    · have h2 := Finsupp.support_smul h1
      rw [Finsupp.mapRange.addMonoidHom_apply] at h2
      exact hkin u b (Finsupp.support_mapRange h2)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hg
    obtain ⟨x', r', hx', hl, hr', hcase⟩ := exists_crossingEnd_of_thinLayer (hm.2.1 u x hx)
    refine ⟨x', r', (ofLex x).1.2, (ofLex x).2, hx', hl, hr', ?_⟩
    simp only [Function.Embedding.coeFn_mk, boxCoverGen, BoxSpinor.incl]
    rcases hcase with h' | h'
    · exact .inl (by rw [h'])
    · exact .inr (by rw [h'])
  · obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hg
    exact (ofLex x).1.1.1.2

end TwoLayer

/-! ### A witness -/

/-- **The hypotheses of `IsBoxTwoLayer.exists_char_smul_eq_polynomial` hold with a nonzero
divergence**: on `ℤ²` (`n = 1`), for the box `[-3, 3]²`, the direction `μ = 0`, the plane `h = 0`
and the depth `D = 1`, the integrand `1` is a two-layer box integrand, and the unit plaquette
`σ₀ = (0; 0, 1)` between the planes `0` and `1` gives `χ = 1_{σ₀}` based in the box, `d*χ` on the
slab links and `d*χ = -1` at the link `0 → e₁`: the character exponent of the class is a nonzero
real link exponent. -/
theorem exists_isBoxTwoLayer_char_witness {s : Type*} [Fintype s]
    [LinearOrder (BoxSpinor (Fintype.piFinset fun _ : Fin (1 + 1) ↦ Finset.Icc (-3 : ℤ) 3) s)]
    (r : ℝ) :
    IsBoxTwoLayer (Fintype.piFinset fun _ : Fin (1 + 1) ↦ Finset.Icc (-3 : ℤ) 3) s 0 0 1
        (1 : ExteriorAlgebra (BoxCoeff 1 r)
          (BoxSpinor (Fintype.piFinset fun _ : Fin (1 + 1) ↦ Finset.Icc (-3 : ℤ) 3) s ×ₗ Fin 2 →
            BoxCoeff 1 r)) ∧
      (∀ σ, (Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) (1 : ℝ) :
        CubicalCell (Fin (1 + 1) → ℤ) (Fin (1 + 1)) 2 → ℝ) σ ≠ 0 →
          σ.site ∈ Fintype.piFinset fun _ : Fin (1 + 1) ↦ Finset.Icc (-3 : ℤ) 3) ∧
      (∀ b, codiff (fun ν ↦ (AddMonoidHom.id (Fin (1 + 1) → ℤ)) (Pi.single ν 1)) 1
        (Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) (1 : ℝ)) b ≠ 0 →
          b ∈ boxSlabLinks (Fintype.piFinset fun _ : Fin (1 + 1) ↦ Finset.Icc (-3 : ℤ) 3) 0 0 1
            1) ∧
      codiff (fun ν ↦ (AddMonoidHom.id (Fin (1 + 1) → ℤ)) (Pi.single ν 1)) 1
        (Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) (1 : ℝ)) (linkEquiv (0, 1)) = -1 := by
  classical
  have hd : codiff (fun ν ↦ (AddMonoidHom.id (Fin (1 + 1) → ℤ)) (Pi.single ν 1)) 1
      (Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) (1 : ℝ)) (linkEquiv (0, 1)) = -1 := by
    change totalCodiff (fun ν ↦ (AddMonoidHom.id (Fin (1 + 1) → ℤ)) (Pi.single ν 1))
      (extend 2 (Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) (1 : ℝ)))
        (0 : Fin (1 + 1) → ℤ) ({1} : Finset (Fin (1 + 1))) = -1
    rw [totalCodiff_apply,
      show (Finset.univ.filter fun j : Fin (1 + 1) ↦ j ∉ ({1} : Finset (Fin (1 + 1)))) = {0}
        from by decide, Finset.sum_singleton,
      extend_apply_of_card_eq _ _ (show ({0, 1} : Finset (Fin (1 + 1))).card = 2 from by decide),
      extend_apply_of_card_eq _ _ (show ({0, 1} : Finset (Fin (1 + 1))).card = 2 from by decide),
      Pi.single_eq_of_ne (by decide), Pi.single_apply, ite_eq_left (by decide)]
    simp
  have hσ : ∀ σ : CubicalCell (Fin (1 + 1) → ℤ) (Fin (1 + 1)) 2,
      (Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) (1 : ℝ) :
        CubicalCell (Fin (1 + 1) → ℤ) (Fin (1 + 1)) 2 → ℝ) σ ≠ 0 →
          σ = plaquetteEquiv (0, ⟨(0, 1), by decide⟩) := fun σ hσ ↦
    by_contra fun h ↦ hσ (Pi.single_eq_of_ne h _)
  have hin : ∀ x : Fin (1 + 1) → ℤ, (∀ i, |x i| ≤ 1) →
      IsInnerIn (Fintype.piFinset fun _ : Fin (1 + 1) ↦ Finset.Icc (-3 : ℤ) 3) 1 x :=
    fun x hx v hv ↦ by
      simp only [Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply]
      intro i
      have h1 := abs_le.1 (hx i)
      have h2 := abs_le.1 (hv i)
      push_cast at h2
      constructor <;> omega
  refine ⟨⟨1, Subalgebra.one_mem _, (map_one _).symm⟩, fun σ h ↦ ?_, fun b hb ↦ ?_, hd⟩
  · rw [hσ σ h]
    exact (hin 0 fun i ↦ by simp).mem
  · obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
    obtain ⟨c', hc', -, hsite⟩ := exists_ne_zero_of_codiff_one_apply_ne_zero hb
    rw [hσ c' hc'] at hsite
    rcases hsite with hs | ⟨j, hjν, -, hs⟩
    · change (0 : Fin (1 + 1) → ℤ) = x at hs
      subst hs
      refine ⟨le_refl _, ?_, fun h ↦ absurd h (by simp), hin 0 fun i ↦ by simp⟩
      change (0 : ℤ) ≤ 0 + ((1 : ℕ) : ℤ)
      simp
    · change (0 : Fin (1 + 1) → ℤ) = x - Pi.single j 1 at hs
      obtain rfl : x = Pi.single j 1 := sub_eq_zero.1 hs.symm
      refine ⟨?_, ?_, fun h ↦ ?_, hin _ fun i ↦ abs_single_le j i⟩
      · change (0 : ℤ) ≤ (Pi.single j 1 : Fin (1 + 1) → ℤ) 0
        rw [Pi.single_apply]
        split_ifs <;> norm_num
      · change (Pi.single j 1 : Fin (1 + 1) → ℤ) 0 ≤ 0 + ((1 : ℕ) : ℤ)
        rw [Pi.single_apply]
        split_ifs <;> norm_num
      · rw [Equiv.symm_apply_apply]
        change (Pi.single j 1 : Fin (1 + 1) → ℤ) 0 = 0 + ((1 : ℕ) : ℤ) at h
        rw [Pi.single_apply] at h
        split_ifs at h with hj0
        · exact fun hν ↦ hjν (hj0.symm.trans hν.symm)
        · norm_num at h

end AbelianGauge
