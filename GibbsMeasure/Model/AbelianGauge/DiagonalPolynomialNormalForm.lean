/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxArrayTilt
public import GibbsMeasure.Model.AbelianGauge.BoxReduction
public import GibbsMeasure.Model.AbelianGauge.DiagonalTwoLayerPolynomial

/-!
# The normal form of the gauge invariant polynomials and their a priori bound

QED3.tex 31a47c5:3720–3754 (eq:diag-polynomial-normal-form): "Move its fields upwards through all
thin layers below `𝒳_{j,6}` and downwards through those above `𝒳_{j+1,1}`. … We obtain, on every
sufficiently large torus and with every bounded bosonic factor, an equality
`Z_T[Φ P] = ∑_a b_a Z_T[Φ φ_{β_a} Y_a]`, `Y_a ∈ 𝒫₁(c)`. Here the `Y_a` can be chosen with integer
exponents `q j_a`."

The thin-layer recursion is the box recursion of `ℤ^{n+1}` (`exists_boxEquiv_twoLayer_of_slab`,
BoxReduction), exact on every torus injective on the box; this file reads the integrands of the
class `𝒫` in the box formalism and back.

* `AbelianGauge.boxCoverGen`, `map_extendByZero_boxGen_basis`: a box field is a generator of the
  covering lattice, and a basis monomial of box fields read on a torus is the quotient reading
  `coverQuot` of the basis monomial of its covering generators (when the box spinors are ordered by
  their chamber spinors of `ℤ^{n+1}`).
* `AbelianGauge.char_eq_boxChar_torusComap`: at a lift `Â` of a configuration, the character
  `e^{iq⟨k, Â⟩}` of an integer exponent `k` on the links of a box is the box character of `k`
  read on the pulled-back configuration.
* `pairing_coboundary_eq_chargePairing_of_codiff`: `d*k = 𝔮(S)` in pairing form on `ℤ^{n+1}`;
  `exists_crossingEnd_of_thinLayer`: the two thin layers at a link plane are the ends of the
  crossing bonds (the site format of `𝒫₁(c)` in `diag_two_layer_principle`).
* `exists_boxSelected_twoLayer`, `exists_normalForm_monomial`, `exists_normalForm_filled`: the
  normal form of a box integrand, of one integer monomial and of a filled polynomial, on every torus
  injective on the box with background `1` on its links.
* `exists_presentation_eq_one`: a presentation of the background trivial on a box.
* `AbelianGauge.exists_boxIntegrand_eq_polynomial`: every box integrand (coefficients in the link
  polynomials of `ℤ^{n+1}`, `BoxCoeff`) is, on every torus injective on a larger box `B'`, in every
  background and against every bounded measurable bosonic factor, a polynomial of the class `𝒫`
  with integer exponents over `B'` (`exists_finset_boxFields_eq_boxIntegrand`: finitely many
  coefficient links, the fields read over `B'` via `boxGenEnlarge`; the gauge selection
  `exists_boxSelected_basis`; `sum_linkChar_smul_map_boxGen_eq_coverQuot`).
* `AbelianGauge.boxApriori_diagTorus`: **[QED3, eq:diag-polynomial-apriori] for the box
  integrands on `D_i`** uniformly in `0 ≤ t ≤ 1` (the hypothesis `BoxApriori` of the LP1 reduction,
  discharged) for every sequence of covering presentations eventually trivial on finite sets
  (`exists_diagTorus_presentations`); `IsBoxSlab.exists_twoLayer_norm_sub_le_mul_diagTorus`: the
  LP1 reduction `|μ_i^t(Y) - μ_i^t(Y')| ≤ C' t` on `D_i` with no remaining hypothesis on the laws
  (box integrands, integer exponents; NOT the source statement at `𝒫`).
* `AbelianGauge.exists_polynomial_normalForm`: **[QED3, eq:diag-polynomial-normal-form]** on every
  torus injective on a box, for every presentation and every bounded measurable bosonic factor.
* `AbelianGauge.diag_polynomial_normalForm`: **[QED3, eq:diag-polynomial-normal-form] on the
  diagonal tori `D_i`**, for all large `i` (`injOn_mk_diagTorus`).
* `AbelianGauge.weylInsertion_sum_smul`, `exists_weylInsertion_eq_twoLayer`,
  `exists_isWeylInsertion_twoLayer_time`: the first identity `Y = G'_{X'_Y}` of
  eq:diag-two-layer-approximation (:3521–3523) for the two-layer polynomials, at a crossing
  placement and at the time link planes (`X'_Y = ∑_a b_a X_{1/8}(δ₀ a, δ₁ a, Υ_a)`).
* `AbelianGauge.twoLayer_coordinateBound`, `twoLayer_coordinateBound_monomial`: every
  `Y ∈ 𝒫₁(c)`, at every coordinate link plane, is the transport `π G'_{X'_Y}` of a primed
  insertion, an even local integrand of `π B♯` with the coordinate bound `2^{|S|/2} ‖X'_Y‖`.
* `AbelianGauge.boxObs_mono`, `boxObsEven_mono`, `exists_cube_superset`: box enlargement.
* `AbelianGauge.diag_polynomial_apriori`: **[QED3, eq:diag-polynomial-apriori]** (:3756–3768),
  from the normal form, the coordinate bounds and the reduction
  `diag_polynomial_apriori_of_normalForm` (DiagonalPolynomialApriori);
  `diag_polynomial_apriori_uniform`: the same bound uniformly for `0 ≤ t ≤ 1` (:3961–3965).

## The tilted law at its walls (QED3.tex 31a47c5:2718–2788)

* `AbelianGauge.bosonIns_arrayTilt_eq_mul_wallReflect`: **[QED3, eq:diag-wall-factorization]**
  (:2746–2760) at every wall `w` of every direction of the coarse cells of width `H = kh` of
  `D(a, b, 2m)` (any ratio `k ≥ 1`; `k = 1` gives every wall of the source's cells, at the frame
  offsets `(0, 0, -½)` or `(-1, 0, -½)`): `e^{tV} = Φ₊ · Θ_w Φ₊`, `Φ₊` the product of the coarse
  contents of the half period above the wall (`wallReflect_diagArrayCell`, the involution lemma
  `Finset.prod_univ_eq_mul_map_prod_filter`); `prod_diagArrayCell_mem_diagTorusCellClosure`,
  `isLocalIns_prod_diagArrayCell_diagHalfSlab` (and `antidiag`, `axisLink`): `Φ₊` lives in the
  open cells, hence in the open half-period slab, above the wall.
* `AbelianGauge.chamberFunctional_diagTorus_arrayTilt_diagReflectAutAt_mul_nonneg`,
  `…_antidiagReflectAut_mul_nonneg`, `…_axisLinkReflectAut_mul_nonneg`: **the positivity of
  [QED3, eq:diag-tilted-positive-form]** (:2765–2776, the form used at :4050–4057),
  `0 ≤ Z_D[e^{tV} · Θ x · x]` at the walls `0` of the three directions, for every even insertion
  `x` local in the open upper half-period slab; `…_arrayTilt_wallReflect_mul_nonneg_of_mem`: at
  every wall, for the products of insertions local in the cells above it. NOT the trace identity
  `eq:slab-adapted-reflection-form` (:1993–1996): the slab operators `𝔖[G]` of
  thm:slab-operators are not carrier objects; the positivity is proved from the Gram expansion
  (`ChamberMirror.chamberFunctional_reflectAut_mul_nonneg`).
* Untilted: `AffineSignedPerm.chamberFunctional_diagReflectAutAt_mul_nonneg`,
  `chamberFunctional_diagReflectAut_mul_nonneg` (the diagonal mirror on its open upper slabs),
  `AbelianGauge.chamberFunctional_diagTorus_frameReflect_mul_nonneg_of_mem`,
  `…_wallReflect_mul_nonneg_of_mem` (the positivity companions of the Cauchy–Schwarz inequalities
  of DiagonalTorusWallChessboard); `LatticeGauge.diagSlabCellsAt_subset_zero` (and sites,
  antidiagonal, coordinate): the open slabs lie in the open half-period slab.
* `AbelianGauge.wallLawWitness`: the frame hypotheses are jointly satisfiable with a nonzero tilt.
* The bosonic tilted law at the wall `ℓ₋ = 0` (QED3.tex 31a47c5:2781–2810, the finite-volume
  inputs of :4050–4057): `torusFold_eq_add_diagRefl` (the folded array splits as `H₊ + H₊ ∘ θ*`,
  `foldOn_coarseCopies_diagRefl`), `isReflectionPositive_tilted_chamberLaw_diagTorus` (the tilted
  curvature law of `D(a, b, 2m)` is reflection positive at `x₀ - x₁ = 0` on the upper cells,
  through `RandomField.IsReflectionPositive.tilted`),
  `measurePreserving_tilted_chamberLaw_diagTorus`
  (`torusFold_diagRefl`), and their periodic extensions to `ℤ³`
  (`isReflectionPositiveOn_map_periodicExtension_tilted_diagTorus`,
  `measurePreserving_map_periodicExtension_tilted_diagTorus`): the hypotheses `hRP`, `hinv` of
  `IsIteratedLimit.isReflectionPositive` (ComparisonState), which passes positivity and invariance
  through both limits, with the bounded Borel (`L²`) completion of `IsReflectionPositiveOn`.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField ExteriorAlgebra

namespace AbelianGauge

/-! ### The box fields as generators of the covering lattice -/

section Generators

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*}

/-- **The generator of the covering lattice of a box field**: the field `ψ_a` (`ψ̄_a`) of a
chamber spinor `a` over the box is the field `ψ_a` (`ψ̄_a`) of `ℤ^{n+1}`. -/
def boxCoverGen (q : BoxSpinor B s ×ₗ Fin 2) : CoverGen n s :=
  toLex ((ofLex q).1.incl, (ofLex q).2)

theorem boxCoverGen_injective : Function.Injective (boxCoverGen (B := B) (s := s)) := by
  intro q q' h
  have h' := congrArg ofLex h
  simp only [boxCoverGen, ofLex_toLex, Prod.mk.injEq, BoxSpinor.incl] at h'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
  exact ofLex.injective (Prod.ext (Prod.ext (Prod.ext (Subtype.ext h1) h2) h3) h4)

/-- The torus image of the covering generator of a box field is its box generator. -/
theorem coverGenImage_boxCoverGen {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
    (q : BoxSpinor B s ×ₗ Fin 2) : coverGenImage p (boxCoverGen q) = boxGen p q :=
  rfl

/-- **The covering generators of the box fields are in the order of the box fields** when the box
spinors are ordered by their chamber spinors of `ℤ^{n+1}`. -/
theorem strictMono_boxCoverGen
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
    [LinearOrder (BoxSpinor B s)]
    (hord : ∀ a b : BoxSpinor B s, a ≤ b ↔ BoxSpinor.incl a ≤ BoxSpinor.incl b) :
    StrictMono (boxCoverGen (B := B) (s := s)) := by
  have hlt : ∀ a b : BoxSpinor B s, a < b ↔ BoxSpinor.incl a < BoxSpinor.incl b := fun a b ↦ by
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hord, hord]
  intro q q' h
  obtain ⟨⟨a, i⟩, rfl⟩ := toLex.surjective q
  obtain ⟨⟨a', i'⟩, rfl⟩ := toLex.surjective q'
  simp only [boxCoverGen, ofLex_toLex, Prod.Lex.toLex_lt_toLex] at h ⊢
  rcases h with h | ⟨h1, h2⟩
  · exact .inl ((hlt a a').1 h)
  · exact .inr ⟨by rw [h1], h2⟩

variable {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype s] [DecidableEq s]

omit [DecidableEq X] [DecidableEq s] in
/-- **A basis monomial of box fields read on a torus is the quotient reading of the basis
monomial of their covering generators** (the box spinors ordered by their chamber spinors of
`ℤ^{n+1}`, the torus injective on the box). -/
theorem map_extendByZero_boxGen_basis
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
    [LinearOrder (BoxSpinor B s)]
    (hord : ∀ a b : BoxSpinor B s, a ≤ b ↔ BoxSpinor.incl a ≤ BoxSpinor.incl b)
    (p : (Fin (n + 1) → ℤ) →+ X) (hp : Set.InjOn p B) (S : Finset (BoxSpinor B s ×ₗ Fin 2)) :
    map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p)) ((Pi.basisFun ℂ _).ExteriorAlgebra S) =
      coverQuot p ((Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
        (CoverGen n s →₀ ℂ)).ExteriorAlgebra (S.map ⟨boxCoverGen, boxCoverGen_injective⟩)) := by
  classical
  have hsort : (S.map ⟨boxCoverGen, boxCoverGen_injective⟩).sort = S.sort.map boxCoverGen :=
    (StrictMonoOn.map_finsetSort (f := ⟨boxCoverGen, boxCoverGen_injective⟩) (s := S)
      ((strictMono_boxCoverGen hord).strictMonoOn _)).symm
  rw [map_basis_eq_prod_sort, coverQuot, map_basis_eq_prod_sort, hsort, List.map_map]
  congr 1
  refine List.map_congr_left fun q _ ↦ ?_
  simp only [Function.comp_apply, Pi.basisFun_apply, Finsupp.coe_basisSingleOne,
    LinearMap.coe_comp, LinearEquiv.coe_coe, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.linearEquivFunOnFinite_single]
  rw [extendByZero_single (boxGen_injective p hp)]
  rfl

end Generators

/-! ### Integer characters at a lift -/

section Character

variable {n : ℕ} {X : Type*} [AddCommGroup X] {r : ℝ}

/-- **The lift chosen by `liftRead`** is a lift. -/
theorem isLiftOn_epsilon (p : (Fin (n + 1) → ℤ) →+ X)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    IsLiftOn p c Set.univ Set.univ (Classical.epsilon (IsLiftOn p c Set.univ Set.univ)) :=
  Classical.epsilon_spec (exists_isLiftOn_univ (fun x _ ↦ map_add p x _) c)

/-- **A sum over the links based in a box** is a sum over any set of links based in the box off
which the summand vanishes. -/
theorem sum_boxLinks_eq {B : Finset (Fin (n + 1) → ℤ)} {M : Type*} [AddCommMonoid M]
    {f : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → M}
    {S : Finset (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)} (hS : ∀ b ∈ S, b.site ∈ B)
    (hf : ∀ b, b.site ∈ B → b ∉ S → f b = 0) :
    ∑ x ∈ B, ∑ I, f ⟨x, I⟩ = ∑ b ∈ S, f b := by
  classical
  have hinj : Set.InjOn (fun xi : (Fin (n + 1) → ℤ) × Set.powersetCard (Fin (n + 1)) 1 ↦
      (⟨xi.1, xi.2⟩ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1))
      ((B ×ˢ Finset.univ : Finset ((Fin (n + 1) → ℤ) × Set.powersetCard (Fin (n + 1)) 1)) :
        Set _) := fun xi _ xi' _ h ↦ by
    simp only [CubicalCell.mk.injEq] at h
    exact Prod.ext h.1 h.2
  rw [← Finset.sum_product' (f := fun x I ↦ f ⟨x, I⟩)]
  refine (Finset.sum_image (f := f) hinj).symm.trans ?_
  refine (Finset.sum_subset (fun b hb ↦ Finset.mem_image.2 ⟨(b.site, b.dirs),
    Finset.mem_product.2 ⟨hS b hb, Finset.mem_univ _⟩, rfl⟩) fun b hb hbS ↦ ?_).symm
  obtain ⟨xi, hxi, rfl⟩ := Finset.mem_image.1 hb
  exact hf _ (Finset.mem_product.1 hxi).1 hbS

/-- **The character of an integer exponent at a lift** (QED3.tex 31a47c5:3731, "integer exponents
`q j_a`"): for `r q = 2π`, an integer exponent `k` on links based in the box `B` and a lift `Â` of
the configuration `c`, `e^{iq⟨k, Â⟩}` is the box character of `k` on the pulled-back configuration
(`u_b = e^{iq Â_b}`, `AddCircle.toCircle_apply_mk`). -/
theorem char_eq_boxChar_torusComap (p : (Fin (n + 1) → ℤ) →+ X) {B : Finset (Fin (n + 1) → ℤ)}
    {q : ℝ} (hrq : r * q = 2 * Real.pi)
    {k : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℤ} (hk : ∀ b ∈ k.support, b.site ∈ B)
    {c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1}
    {Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hÂ : IsLiftOn p c Set.univ Set.univ Â) :
    char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) k) Â =
      boxChar B ⇑k (torusComap p c) := by
  have hr : r ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hrq
    exact Real.pi_pos.ne' (by linarith)
  have hq : 2 * Real.pi / r = q := by
    rw [div_eq_iff hr, ← hrq, mul_comm]
  have hlink : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1,
      ((linkField (torusComap p c) b : Circle) : ℂ) ^ k b =
        Complex.exp (((k b : ℝ) * (q * Â b) : ℝ) * Complex.I) := fun b ↦ by
    rw [linkField_comapConfig]
    change ((AddCircle.toCircle (phase _ r 1 c ⟨p b.site, b.dirs⟩) : Circle) : ℂ) ^ k b = _
    rw [← hÂ.1 b (Set.mem_univ b), AddCircle.toCircle_apply_mk, Circle.coe_exp, hq,
      ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [boxChar, char_apply]
  simp_rw [hlink, ← Complex.exp_sum]
  congr 1
  have hsum : ∑ x ∈ B, ∑ I, ((k ⟨x, I⟩ : ℝ) * (q * Â ⟨x, I⟩)) =
      ∑ b ∈ k.support, ((k b : ℝ) * (q * Â b)) :=
    sum_boxLinks_eq (f := fun b ↦ (k b : ℝ) * (q * Â b)) hk fun b _ hb ↦ by
      rw [Finsupp.notMem_support_iff.1 hb, Int.cast_zero, zero_mul]
  have hpair : pairing (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) k) Â =
      ∑ b ∈ k.support, ((k b : ℝ) * (q * Â b)) := by
    rw [pairing_smul_left, pairing_apply, Finset.mul_sum, Finsupp.mapRange.addMonoidHom_apply]
    refine (Finset.sum_subset Finsupp.support_mapRange fun b _ hb ↦ ?_).trans
      (Finset.sum_congr rfl fun b _ ↦ ?_)
    · rw [Finsupp.notMem_support_iff.1 hb, zero_mul, mul_zero]
    · rw [Finsupp.mapRange_apply, Int.coe_castAddHom]
      ring
  simp_rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum, hpair]

end Character

/-! ### Box integrands of integer characters and basis monomials -/

section Reading

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] {r : ℝ}

/-- **The box integrand of an integer character times a basis monomial**: for an integer exponent
`k` supported in `Λ` and box fields `S ⊆ Q`, there is a box integrand with coefficients in the links
of `Λ` generated by `Q` whose reading on every torus is `χ_k e_S`. -/
theorem exists_boxFields_boxChar_smul_basis [LinearOrder (BoxSpinor B s)]
    {Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)}
    {k : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ} (hk : k ∈ supportedIn Λ)
    {Q : Set (BoxSpinor B s ×ₗ Fin 2)} {S : Finset (BoxSpinor B s ×ₗ Fin 2)}
    (hS : ∀ q ∈ S, q ∈ Q) :
    ∃ y ∈ boxFields (r := r) B s Λ Q, ∀ (X : Type) [AddCommGroup X]
      (p : (Fin (n + 1) → ℤ) →+ X) (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1),
      boxIntegrand p (mapRingHom (BoxLinks n r Λ).subtype y) c =
        boxChar B k (torusComap p c) • map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p))
          ((Pi.basisFun ℂ _).ExteriorAlgebra S) := by
  classical
  have hm := boxChar_mem_linkPolynomialsOn (B := B) (r := r) hk
  refine ⟨(⟨⟨boxChar B k, linkPolynomialsOn_le (AddMonoidHom.id _) r Λ hm⟩, hm⟩ :
    BoxLinks n r Λ) • (Pi.basisFun (BoxLinks n r Λ) _).ExteriorAlgebra S,
    Subalgebra.smul_mem _ (basis_mem_adjoin _ fun q hq ↦ hS q hq) _, fun X _ p c ↦ ?_⟩
  rw [boxIntegrand, mapRingHom_smul, mapRingHom_basis, mapRingHom_smul, mapRingHom_basis,
    map_smul]
  rfl

variable {X : Type*} [AddCommGroup X] [Fintype X]

/-- **A presentation equal to `1` on the sites of a basis monomial reads it unsigned**:
`coverTwist p b e_Ψ = coverQuot p e_Ψ` when `b = 1` at the photon sites of the fields of `Ψ`. -/
theorem coverTwist_basis_eq_coverQuot
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
    (p : (Fin (n + 1) → ℤ) →+ X) {b : (Fin (n + 1) → ℤ) → Circle} {Ψ : Finset (CoverGen n s)}
    (hb : ∀ g ∈ Ψ, b (ofLex g).1.1.1 = 1) :
    coverTwist p b ((Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
      (CoverGen n s →₀ ℂ)).ExteriorAlgebra Ψ) = coverQuot p ((Finsupp.basisSingleOne :
        Module.Basis (CoverGen n s) ℂ (CoverGen n s →₀ ℂ)).ExteriorAlgebra Ψ) := by
  rw [coverTwist_apply, map_basis_eq_prod_smul _ (c := coverTwistWeight b) fun g ↦ by
    rw [Finsupp.coe_basisSingleOne, coverScale_single, one_mul, Finsupp.smul_single, smul_eq_mul,
      mul_one], Finset.prod_eq_one fun g hg ↦ by simp [coverTwistWeight, hb g hg], one_smul]

omit [Fintype X] in
/-- **A gauge of the torus trivializing a presentation on a set where the torus is injective**:
`b · (g ∘ p) = 1` on `V`. -/
theorem exists_mul_comp_eq_one (p : (Fin (n + 1) → ℤ) →+ X) {V : Set (Fin (n + 1) → ℤ)}
    (hp : Set.InjOn p V) (b : (Fin (n + 1) → ℤ) → Circle) :
    ∃ g : X → Circle, ∀ v ∈ V, b v * g (p v) = 1 := by
  classical
  refine ⟨fun x ↦ if h : ∃ v ∈ V, p v = x then (b h.choose)⁻¹ else 1, fun v hv ↦ ?_⟩
  have h : ∃ v' ∈ V, p v' = p v := ⟨v, hv, rfl⟩
  simp only [h, ↓reduceDIte]
  rw [hp h.choose_spec.1 hv h.choose_spec.2, mul_inv_cancel]

end Reading

/-! ### The divergence of an integer exponent on `ℤ^{n+1}` -/

section Charge

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*}

/-- **Translating a sum over a box**: if `f x ≠ 0` only when `x` and `x + e` lie in `B`, then
`∑_{v ∈ B} f (v - e) = ∑_{x ∈ B} f x`. -/
theorem sum_sub_eq_sum_of_mem {M : Type*} [AddCommMonoid M] (e : Fin (n + 1) → ℤ)
    {f : (Fin (n + 1) → ℤ) → M} (hf : ∀ x, f x ≠ 0 → x ∈ B ∧ x + e ∈ B) :
    ∑ v ∈ B, f (v - e) = ∑ x ∈ B, f x := by
  classical
  have hinj : Set.InjOn (fun v : Fin (n + 1) → ℤ ↦ v - e) (B : Set _) :=
    fun _ _ _ _ h ↦ sub_left_injective h
  refine (Finset.sum_image (f := f) hinj).symm.trans ?_
  refine (Finset.sum_subset (Finset.inter_subset_left (s₁ := B.image fun v ↦ v - e) (s₂ := B))
    fun x hx hx' ↦ ?_).symm.trans (Finset.sum_subset Finset.inter_subset_right fun x hx hx' ↦ ?_)
  · by_contra h
    exact hx' (Finset.mem_inter.2 ⟨hx, (hf x h).1⟩)
  · by_contra h
    exact hx' (Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨x + e, (hf x h).2, add_sub_cancel_right _ _⟩,
      hx⟩)

/-- **The pairing form of `d*k = 𝔮(S)`** on `ℤ^{n+1}`: for an integer exponent `k` supported on
links based at depth `1` in the box `B` whose divergence is the charge of the box monomial `S` at
every photon site, `⟨k, dλ⟩ = ⟨λ, 𝔮(S)⟩` for every real gauge `λ` (`codiff_zero_apply`, summation
by parts on the box). -/
theorem pairing_coboundary_eq_chargePairing_of_codiff
    {k : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℤ}
    (hk : ∀ b ∈ k.support, IsInnerIn B 1 b.site) {S : Finset (BoxSpinor B s ×ₗ Fin 2)}
    (hc : ∀ v, codiff (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 0 ⇑k
      (vertexEquiv v) = boxCharge B S v)
    (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ) :
    pairing (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) k)
        (coboundary (fun i ↦ Pi.single i 1) 0 l) =
      chargePairing l (S.map ⟨boxCoverGen, boxCoverGen_injective⟩) := by
  classical
  have hL : pairing (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) k)
      (coboundary (fun i ↦ Pi.single i 1) 0 l) = ∑ x ∈ B, ∑ μ,
        (k (linkEquiv (x, μ)) : ℝ) * (l (vertexEquiv (x + Pi.single μ 1)) - l (vertexEquiv x)) := by
    rw [pairing_apply, Finsupp.mapRange.addMonoidHom_apply]
    have h := sum_boxLinks_eq (B := B) (S := (Finsupp.mapRange (Int.castAddHom ℝ)
      (map_zero _) k).support) (f := fun b ↦ (Finsupp.mapRange (Int.castAddHom ℝ) (map_zero _) k b)
        * coboundary (fun i ↦ Pi.single i 1) 0 l b) (fun b hb ↦ (hk b
          (Finsupp.support_mapRange hb)).mem) fun b _ hb ↦ by
            rw [Finsupp.notMem_support_iff.1 hb, zero_mul]
    rw [← h]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← (Set.powersetCard.ofSingleton (α := Fin (n + 1))).sum_comp]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    change (Finsupp.mapRange (Int.castAddHom ℝ) (map_zero _) k (linkEquiv (x, μ))) *
      coboundary (fun i ↦ Pi.single i 1) 0 l (linkEquiv (x, μ)) = _
    rw [Finsupp.mapRange_apply, coboundary_zero_apply, Int.coe_castAddHom]
  have hsign : ∀ e : Fin 2, (![1, -1] e : ℝ) = ((if e = 0 then 1 else -1 : ℤ) : ℝ) := fun e ↦ by
    fin_cases e <;> simp
  have hR : chargePairing l (S.map ⟨boxCoverGen, boxCoverGen_injective⟩) =
      ∑ v ∈ B, (boxCharge B S v : ℝ) * l (vertexEquiv v) := by
    rw [chargePairing, Finset.sum_map]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : BoxSpinor B s ×ₗ Fin 2 ↦ (ofLex q).1.1.1.1)
      (t := B) fun q _ ↦ (ofLex q).1.1.1.2]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [boxCharge, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [← (Finset.mem_filter.1 hq).2]
    simp only [boxCoverGen, Function.Embedding.coeFn_mk, ofLex_toLex, BoxSpinor.incl, hsign]
  have hcod : ∀ v, (boxCharge B S v : ℝ) = ∑ μ, ((k (linkEquiv (v - Pi.single μ 1, μ)) : ℝ) -
      k (linkEquiv (v, μ))) := fun v ↦ by
    rw [← hc v, codiff_zero_apply]
    push_cast
    rfl
  rw [hL, hR]
  simp only [hcod, Finset.sum_mul, sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm, Finset.sum_comm (s := B)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  refine (sum_sub_eq_sum_of_mem (B := B) (Pi.single μ 1)
    (f := fun x ↦ (k (linkEquiv (x, μ)) : ℝ) * l (vertexEquiv (x + Pi.single μ 1)))
    fun x hx ↦ ?_).symm.trans (Finset.sum_congr rfl fun v _ ↦ by rw [sub_add_cancel])
  · have hx' : k (linkEquiv (x, μ)) ≠ 0 := fun h ↦ hx (by rw [h, Int.cast_zero, zero_mul])
    have hin := hk _ (Finsupp.mem_support_iff.2 hx')
    exact ⟨hin.mem, (hin.add (d := 0) (k := 1) (v := Pi.single μ 1) fun ν ↦ abs_single_le μ ν).mem⟩

end Charge

/-! ### The two thin layers at a link plane -/

section Sites

variable {n : ℕ}

/-- **The chamber sites of the two thin layers at a link plane are the ends of the crossing
bonds** (QED3.tex 31a47c5:3433–3440, `𝒳_{j,6}` and `𝒳_{j+1,1}`): a site of the last thin layer of
the plane `x_ν = t₀` is an end `(x; r)` with `r.left ν = 1`, `r.right 0 = ν` (the coordinate of
modulus `v₁` is the `ν`-th one, positive); a site of the first thin layer of the plane `t₀ + 1` is
the neighbour of type `n + 1` of such an end. -/
theorem exists_crossingEnd_of_thinLayer {ν : Fin (n + 1)} {t₀ : ℤ} {y : Fin (n + 1) → ℤ}
    {σ : SignedPerm (Fin (n + 1))}
    (h : (y ν = t₀ ∧ (thinLayer ν (SemidirectProduct.inr σ) : ℕ) = 2 * n + 1) ∨
      (y ν = t₀ + 1 ∧ (thinLayer ν (SemidirectProduct.inr σ) : ℕ) = 0)) :
    ∃ (x : Fin (n + 1) → ℤ) (r : SignedPerm (Fin (n + 1))), x ν = t₀ ∧ r.left ν = 1 ∧
      r.right 0 = ν ∧ ((y, σ) = (x, r) ∨
        (y, σ) = chamberNeighbor (AddMonoidHom.id _) (x, r) (Fin.last (n + 1))) := by
  have hval := val_thinLayer ν (SemidirectProduct.inr σ)
  have hL : layerSign ν (SemidirectProduct.inr σ) = σ.left ν := rfl
  have hM : modulusIndex ν (SemidirectProduct.inr σ) = σ.right⁻¹ ν := rfl
  have hm : ((σ.right⁻¹ ν : Fin (n + 1)) : ℕ) < n + 1 := (σ.right⁻¹ ν).isLt
  rcases h with ⟨hy, ht⟩ | ⟨hy, ht⟩
  · rw [ht] at hval
    split_ifs at hval with hs
    · rw [hM] at hval
      rw [hL] at hs
      have h0 : σ.right⁻¹ ν = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact ⟨y, σ, hy, Units.ext hs, (Equiv.Perm.inv_eq_iff_eq.1 h0).symm, .inl rfl⟩
    · rw [hM] at hval
      omega
  · rw [ht] at hval
    split_ifs at hval with hs
    · rw [hM] at hval
      omega
    · rw [hM] at hval
      rw [hL] at hs
      have h0 : σ.right⁻¹ ν = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      have hν : σ.right 0 = ν := (Equiv.Perm.inv_eq_iff_eq.1 h0).symm
      have hs' : σ.left ν = -1 := (Int.units_eq_one_or _).resolve_left fun h ↦ hs (by rw [h]; rfl)
      refine ⟨(chamberNeighbor (AddMonoidHom.id _) (y, σ) (Fin.last (n + 1))).1,
        (chamberNeighbor (AddMonoidHom.id _) (y, σ) (Fin.last (n + 1))).2, ?_, ?_, ?_,
        .inr (by rw [Prod.mk.eta, chamberNeighbor_chamberNeighbor])⟩
      · rw [chamberNeighbor_last_fst]
        simp only [hν, hs', AddMonoidHom.id_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
          Units.val_neg, Units.val_one, smul_eq_mul, mul_one, hy]
        ring
      · rw [chamberNeighbor_snd]
        have h1 := left_mul_wallReflection_last_right σ
        rw [hν, hs', neg_neg] at h1
        exact h1
      · rw [chamberNeighbor_snd, right_mul_wallReflection_last_right, hν]

end Sites

/-! ### The normal form of a box integrand -/

section BoxTerm

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle) {r : ℝ}
  [LinearOrder (BoxSpinor B s)]

/-- **The normal form of a box integrand of a slab** (QED3.tex 31a47c5:3720–3733, chosen once on
`ℤ^{n+1}`): when the coefficient links `Λ` are the links based at depth `1` in the box, a box
integrand of the slab `lo, …, lo + e₁ + 1 + e₂` at depth `8n + 6 + (e₁ + e₂)(4n + 4)` has finitely
many terms `aᵢ χ_{kᵢ} e_{Sᵢ}`, `kᵢ` supported in `Λ`, the fields of `Sᵢ` in the last thin layer of
the plane `j = lo + e₁` and the first thin layer of the plane `j + 1` at depth `1`, with
`d*kᵢ = 𝔮(Sᵢ)`, such that on every torus injective on the box whose background agrees with `τ₀` on
the links based in it, against every bounded measurable function of the field strength, the box
integrand has the functional of `∑ᵢ aᵢ χ_{kᵢ} e_{Sᵢ}` (`exists_boxEquiv_twoLayer_of_slab`, then the
gauge selection `exists_boxSelected_basis`). -/
theorem exists_boxSelected_twoLayer
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (μ : Fin (n + 1)) (lo : ℤ) (e₁ e₂ : ℕ)
    (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1))
    (hΛ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, IsInnerIn B 1 b.site → b ∈ Λ)
    (hΛ' : ∀ b ∈ Λ, IsInnerIn B 1 b.site)
    {y : ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ)}
    (hy : y ∈ boxFields B s Λ (boxSlabFields B s μ lo (e₁ + 1 + e₂)
      (1 + 8 * n + 5 + (e₁ + e₂) * (4 * n + 4)))) :
    ∃ (m : ℕ) (k : Fin m → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ)
      (S : Fin m → Finset (BoxSpinor B s ×ₗ Fin 2)) (a : Fin m → ℂ),
      (∀ i, k i ∈ supportedIn Λ) ∧
      (∀ i, ∀ q ∈ S i, (((ofLex q).1.1.1.1 μ = lo + e₁ ∧
          (thinLayer μ (SemidirectProduct.inr (ofLex q).1.1.2) : ℕ) = 2 * n + 1) ∨
        ((ofLex q).1.1.1.1 μ = lo + e₁ + 1 ∧
          (thinLayer μ (SemidirectProduct.inr (ofLex q).1.1.2) : ℕ) = 0)) ∧
        IsInnerIn B 1 (ofLex q).1.1.1.1) ∧
      (∀ i v, codiff (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 0 (k i)
          (vertexEquiv v) = boxCharge B (S i) v) ∧
      ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
        [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
        (τ : CubicalCell X (Fin (n + 1)) 1 → Circle), Set.InjOn p B →
        (∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site ∈ B →
          τ ⟨p b.site, b.dirs⟩ = τ₀ b) → 0 < r →
        ∀ Φ : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ,
          Measurable (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
            Φ (fieldStrength _ r 1 c)) →
          (∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
            ‖Φ (fieldStrength _ r 1 c)‖ ≤ C) →
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
              boxIntegrand p (mapRingHom (BoxLinks n r Λ).subtype y) c) =
            chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
              ∑ i, linkChar p r (boxPush B p (k i)) c •
                map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p))
                  (a i • (Pi.basisFun ℂ _).ExteriorAlgebra (S i))) :=
  (exists_boxEquiv_twoLayer_of_slab γ w ρ M τ₀ hγ hw hρ μ lo e₁ e₂ 1 Λ hΛ hy).elim
    fun _ hy' ↦ (exists_boxSelected_basis γ w ρ M hΛ' hy'.1).elim fun m h ↦ h.elim fun k h ↦
      h.elim fun S h ↦ h.elim fun a h ↦ ⟨m, k, S, a, h.1, h.2.1, h.2.2.1,
        fun X _ _ _ _ p τ hp hτ hr Φ hΦm hΦb ↦ (hy'.2 X p τ hp hτ hr
          (fun c ↦ Φ (fieldStrength _ r 1 c)) hΦm hΦb).trans
            (h.2.2.2 X p τ hp hr Φ hΦm hΦb)⟩

end BoxTerm

/-! ### The normal form of one monomial on every torus -/

section Monomial

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- A site at depth `1` in the box `∏ᵢ [aᵢ, bᵢ]` has `aᵢ + 1 ≤ xᵢ ≤ bᵢ - 1`. -/
theorem le_of_isInnerIn_Icc {a b x : Fin (n + 1) → ℤ} (hx : IsInnerIn (Finset.Icc a b) 1 x)
    (i : Fin (n + 1)) : a i + 1 ≤ x i ∧ x i + 1 ≤ b i := by
  have h1 := Finset.mem_Icc.1 (hx (Pi.single i 1) fun μ ↦ abs_single_le i μ)
  have h2 := Finset.mem_Icc.1 (hx (-Pi.single i 1) fun μ ↦ by
    rw [Pi.neg_apply, abs_neg]; exact abs_single_le i μ)
  have e1 := h1.2 i
  have e2 := h2.1 i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.single_eq_same] at e1 e2
  omega

omit [Fintype s] [DecidableEq s]
  [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The covering generators of a set of fields over a box are box fields.** -/
theorem exists_map_boxCoverGen_eq {B : Finset (Fin (n + 1) → ℤ)} {Ψ : Finset (CoverGen n s)}
    (hΨ : ∀ g ∈ Ψ, (ofLex g).1.1.1 ∈ B) :
    ∃ S : Finset (BoxSpinor B s ×ₗ Fin 2), S.map ⟨boxCoverGen, boxCoverGen_injective⟩ = Ψ := by
  classical
  refine ⟨Ψ.preimage boxCoverGen boxCoverGen_injective.injOn, Finset.ext fun g ↦ ?_⟩
  rw [Finset.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact Finset.mem_preimage.1 hq
  · intro hg
    obtain ⟨⟨⟨⟨x, σ⟩, α⟩, e⟩, rfl⟩ := toLex.surjective g
    exact ⟨toLex (((⟨x, hΨ _ hg⟩, σ), α), e), Finset.mem_preimage.2 hg, rfl⟩

/-- **The normal form of one integer monomial** (QED3.tex 31a47c5:3720–3754, at one monomial
`e^{iq⟨j₁, Â⟩} Ψ`, chosen once on `ℤ^{n+1}`): let the box `B = ∏ᵢ [aᵢ, bᵢ]` contain the slab
`lo, …, lo + e₁ + 1 + e₂` in the direction `ν` and the link plane `c = {x_ν = t₀ + ½}`,
`t₀ = lo + e₁`; let `j₁` be an integer exponent on links based at depth `1` in `B` and `Ψ` a set of
fields over the slab at depth `8n + 6 + (e₁ + e₂)(4n + 4)` in `B`. Then there are finitely many
`bᵢ`, curvature exponents `βᵢ` on the plaquettes of `B`, and polynomials
`Yᵢ = e^{iq⟨jᵢ, Â⟩} Ψᵢ ∈ 𝒫₁(c)` with integer exponents `q jᵢ` (`d*(q jᵢ) = q 𝔮(Ψᵢ)`; `jᵢ` on the
links of the planes `t₀`, `t₀ + 1` and between them; the fields of `Ψᵢ` at the ends of the bonds
crossing `c`), such that on every torus injective on `B` whose background is `1` on the links based
in `B`, against every bounded measurable function `Φ` of the field strength,
`Z[Φ e^{iq⟨j₁, Â⟩} Ψ] = ∑ᵢ bᵢ Z[Φ φ_{βᵢ} Yᵢ]` (unsigned reading `coverQuot`). Route = the print:
the thin-layer recursion (`exists_boxSelected_twoLayer`, which also selects the terms with
`d*k = 𝔮`), then the filling of each remaining exponent with paths in the two planes
(`exists_chargePairing_filling_of_subBox`, :3731–3754). -/
theorem exists_normalForm_monomial
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) {q r : ℝ} (hq : 0 < q) (hrq : r * q = 2 * Real.pi)
    (a b : Fin (n + 1) → ℤ) (ν : Fin (n + 1)) (lo : ℤ) (e₁ e₂ : ℕ)
    (hlo : a ν ≤ lo + e₁) (hhi : lo + e₁ + 1 ≤ b ν)
    {j₁ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℤ}
    (hj₁ : ∀ c ∈ j₁.support, IsInnerIn (Finset.Icc a b) 1 c.site)
    {Ψ : Finset (CoverGen n s)}
    (hΨ : ∀ g ∈ Ψ, lo ≤ (ofLex g).1.1.1 ν ∧ (ofLex g).1.1.1 ν ≤ lo + (e₁ + 1 + e₂ : ℕ) ∧
      IsInnerIn (Finset.Icc a b) (1 + 8 * n + 5 + (e₁ + e₂) * (4 * n + 4)) (ofLex g).1.1.1) :
    ∃ (m : ℕ) (coef : Fin m → ℂ)
      (β : Fin m → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ)
      (j : Fin m → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℤ)
      (Ψ' : Fin m → Finset (CoverGen n s)),
      (∀ i l, pairing (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j i))
        (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l (Ψ' i)) ∧
      (∀ i, ∀ c ∈ (j i).support, ∃ (x : Fin (n + 1) → ℤ) (μ : Fin (n + 1)),
        c = linkEquiv (x, μ) ∧
          ((x ν = lo + e₁ ∨ x ν = lo + e₁ + 1) ∧ μ ≠ ν ∨ x ν = lo + e₁ ∧ μ = ν)) ∧
      (∀ i, ∀ g ∈ Ψ' i, ∃ (x : Fin (n + 1) → ℤ) (r' : SignedPerm (Fin (n + 1))) (α : s)
        (e : Fin 2), x ν = lo + e₁ ∧ r'.left ν = 1 ∧ r'.right 0 = ν ∧
          (g = toLex (((x, r'), α), e) ∨
            g = toLex ((chamberNeighbor (AddMonoidHom.id _) (x, r') (Fin.last (n + 1)), α), e))) ∧
      (∀ i, ∀ g ∈ Ψ' i, (ofLex g).1.1.1 ∈ Finset.Icc a b) ∧
      (∀ i, ∀ c ∈ (j i).support, c.site ∈ Finset.Icc a b) ∧
      (∀ i, ∀ σ ∈ (β i).support, ∀ i', a i' ≤ σ.site i' ∧
        σ.site i' + (if i' ∈ (σ.dirs : Finset (Fin (n + 1))) then 1 else 0) ≤ b i') ∧
      ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
        [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X),
        Set.InjOn p (Finset.Icc a b) → ∀ τ : CubicalCell X (Fin (n + 1)) 1 → Circle,
        (∀ c : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, c.site ∈ Finset.Icc a b →
          τ ⟨p c.site, c.dirs⟩ = 1) →
        ∀ Φ : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ,
          Measurable (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
            Φ (fieldStrength _ r 1 c)) →
          (∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
            ‖Φ (fieldStrength _ r 1 c)‖ ≤ C) →
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
              coverQuot p (liftRead p (fun Â ↦
                char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j₁) Â •
                  (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
                    (CoverGen n s →₀ ℂ)).ExteriorAlgebra Ψ) c)) =
            ∑ i, coef i * chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
              coverQuot p (liftRead p (fun Â ↦
                char (β i) (coboundary (fun i ↦ Pi.single i 1) 1 Â) •
                  (char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j i)) Â •
                    (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
                      (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψ' i))) c)) := by
  classical
  have hincl : Function.Injective (BoxSpinor.incl (B := Finset.Icc a b) (s := s)) :=
    fun x y h ↦ by
      simp only [BoxSpinor.incl, Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext (Subtype.ext h.1.1) h.1.2) h.2
  let _ : LinearOrder (BoxSpinor (Finset.Icc a b) s) := LinearOrder.lift' _ hincl
  have hord : ∀ x y : BoxSpinor (Finset.Icc a b) s, x ≤ y ↔
      BoxSpinor.incl x ≤ BoxSpinor.incl y := fun _ _ ↦ Iff.rfl
  have hr : 0 < r := by
    by_contra h
    have : r * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hq.le
    linarith [Real.pi_pos]
  obtain ⟨S, hS⟩ := exists_map_boxCoverGen_eq (B := Finset.Icc a b)
    (Ψ := Ψ) fun g hg ↦ (hΨ g hg).2.2.mem
  have hk₁ : (⇑j₁) ∈ supportedIn {c : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 |
      IsInnerIn (Finset.Icc a b) 1 c.site} := fun c hc ↦ by
    by_contra h
    exact hc (hj₁ c (Finsupp.mem_support_iff.2 h))
  obtain ⟨y, hy, hyev⟩ := exists_boxFields_boxChar_smul_basis (r := r) hk₁
    (Q := boxSlabFields (Finset.Icc a b) s ν lo (e₁ + 1 + e₂)
      (1 + 8 * n + 5 + (e₁ + e₂) * (4 * n + 4))) (S := S) fun x hx ↦ by
        have h := hΨ _ (hS ▸ Finset.mem_map_of_mem _ hx)
        exact ⟨h.1, h.2.1, h.2.2⟩
  obtain ⟨m, k, S', coef, hk, hS', hc, hT⟩ := exists_boxSelected_twoLayer γ w ρ M (fun _ ↦ 1)
    hγ hw hρ ν lo e₁ e₂ {c | IsInnerIn (Finset.Icc a b) 1 c.site} (fun c hc ↦ hc)
    (fun c hc ↦ hc) hy
  have hkin : ∀ i c, k i c ≠ 0 → IsInnerIn (Finset.Icc a b) 1 c.site := fun i c h ↦ by
    by_contra h'
    exact h (hk i c h')
  have hfin : ∀ i, (Function.support (k i)).Finite := fun i ↦ by
    refine (((Finset.Icc a b ×ˢ (Finset.univ : Finset (Set.powersetCard (Fin (n + 1)) 1))).image
      fun xi ↦ (⟨xi.1, xi.2⟩ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)).finite_toSet).subset
        fun c hc ↦ ?_
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(c.site, c.dirs), Finset.mem_product.2
      ⟨(hkin i c hc).mem, Finset.mem_univ _⟩, rfl⟩)
  have hupd : ∀ i', a i' ≤ Function.update a ν (lo + e₁) i' ∧
      Function.update b ν (lo + e₁ + 1) i' ≤ b i' := fun i' ↦ by
    rcases eq_or_ne i' ν with rfl | h
    · simp only [Function.update_self]
      exact ⟨hlo, hhi⟩
    · simp only [Function.update_of_ne h, le_refl, and_self]
  choose jj ββ hjj hββ hjjl hA using fun i ↦ exists_chargePairing_filling_of_subBox a b
    (Function.update a ν (lo + e₁)) (Function.update b ν (lo + e₁ + 1)) (fun i' ↦ (hupd i').1)
    (fun i' ↦ (hupd i').2) hq.ne' (δ := q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ)
      (Finsupp.ofSupportFinite (k i) (hfin i)))
    (Ψ := (S' i).map ⟨boxCoverGen, boxCoverGen_injective⟩)
    (fun l ↦ by
      rw [pairing_smul_left, pairing_coboundary_eq_chargePairing_of_codiff
        (k := Finsupp.ofSupportFinite (k i) (hfin i)) (fun c hc ↦ hkin i c (by
          have h := Finsupp.mem_support_iff.1 hc
          rwa [Finsupp.ofSupportFinite_coe] at h))
        (fun v ↦ by rw [Finsupp.ofSupportFinite_coe]; exact hc i v) l])
    (fun c hc i' ↦ by
      have hc' : Finsupp.ofSupportFinite (k i) (hfin i) c ≠ 0 := by
        have h1 := Finsupp.support_smul hc
        rw [Finsupp.mapRange.addMonoidHom_apply] at h1
        exact Finsupp.mem_support_iff.1 (Finsupp.support_mapRange h1)
      rw [Finsupp.ofSupportFinite_coe] at hc'
      have h := le_of_isInnerIn_Icc (hkin i c hc') i'
      split_ifs <;> omega)
    (fun g hg i' ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hg
      have h := hS' i x hx
      have hin := Finset.mem_Icc.1 h.2.mem
      change Function.update a ν (lo + e₁) i' ≤ (ofLex x).1.1.1.1 i' ∧
        (ofLex x).1.1.1.1 i' ≤ Function.update b ν (lo + e₁ + 1) i'
      rcases eq_or_ne i' ν with rfl | hne
      · simp only [Function.update_self]
        rcases h.1 with h1 | h1 <;> omega
      · simp only [Function.update_of_ne hne]
        exact ⟨hin.1 i', hin.2 i'⟩)
  refine ⟨m, coef, ββ, jj, fun i ↦ (S' i).map ⟨boxCoverGen, boxCoverGen_injective⟩,
    fun i l ↦ by rw [pairing_smul_left, hjjl i l], fun i c hc ↦ ?_, fun i g hg ↦ ?_,
    fun i g hg ↦ ?_, fun i c hc ↦ ?_, hββ, ?_⟩
  · obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective c
    have h := hjj i _ hc ν
    have hdirs : ν ∈ (((linkEquiv (x, μ) : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1).dirs :
        Finset (Fin (n + 1)))) ↔ μ = ν := by
      simp [linkEquiv_apply, Set.powersetCard.val_ofCard, eq_comm]
    simp only [Function.update_self] at h
    refine ⟨x, μ, rfl, ?_⟩
    change lo + e₁ ≤ x ν ∧ x ν + _ ≤ lo + e₁ + 1 at h
    split_ifs at h with hd
    · exact .inr ⟨by omega, hdirs.1 hd⟩
    · exact .inl ⟨by omega, fun h' ↦ hd (hdirs.2 h')⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hg
    obtain ⟨x', r', hx', hl, hr', hcase⟩ := exists_crossingEnd_of_thinLayer (hS' i x hx).1
    refine ⟨x', r', (ofLex x).1.2, (ofLex x).2, hx', hl, hr', ?_⟩
    simp only [Function.Embedding.coeFn_mk, boxCoverGen, BoxSpinor.incl]
    rcases hcase with h | h
    · exact .inl (by rw [h])
    · exact .inr (by rw [h])
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hg
    exact (hS' i x hx).2.mem
  · refine Finset.mem_Icc.2 ⟨fun i' ↦ ((hupd i').1).trans (hjj i c hc i').1, fun i' ↦ ?_⟩
    have h := (hjj i c hc i').2.trans (hupd i').2
    change c.site i' ≤ b i'
    split_ifs at h <;> omega
  intro X _ _ _ _ p hp τ hτ Φ hΦm hΦb
  obtain ⟨C, hC⟩ := hΦb
  have hL : (fun c ↦ Φ (fieldStrength _ r 1 c) • coverQuot p (liftRead p (fun Â ↦
      char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j₁) Â •
        (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
          (CoverGen n s →₀ ℂ)).ExteriorAlgebra Ψ) c)) = fun c ↦ Φ (fieldStrength _ r 1 c) •
      boxIntegrand p (mapRingHom (BoxLinks n r {c | IsInnerIn (Finset.Icc a b) 1 c.site}).subtype
        y) c := by
    funext c
    rw [hyev X p c, map_extendByZero_boxGen_basis hord p hp S, hS]
    simp only [liftRead, map_smul]
    rw [char_eq_boxChar_torusComap p hrq (fun c hc ↦ (hj₁ c hc).mem) (isLiftOn_epsilon p c)]
  have hterm : ∀ i c, linkChar p r (boxPush (Finset.Icc a b) p (k i)) c •
      map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p))
        ((Pi.basisFun ℂ _).ExteriorAlgebra (S' i)) =
      coverQuot p (liftRead p (fun Â ↦ char (ββ i) (coboundary (fun i ↦ Pi.single i 1) 1 Â) •
        (char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (jj i)) Â •
          (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
            (CoverGen n s →₀ ℂ)).ExteriorAlgebra
              ((S' i).map ⟨boxCoverGen, boxCoverGen_injective⟩))) c) := by
    intro i c
    rw [linkChar_boxPush p hp, map_extendByZero_boxGen_basis hord p hp]
    simp only [liftRead, map_smul, smul_smul]
    congr 1
    have h1 := char_eq_boxChar_torusComap p hrq (k := Finsupp.ofSupportFinite (k i) (hfin i))
      (B := Finset.Icc a b) (fun c hc ↦ (hkin i c (by
        have h := Finsupp.mem_support_iff.1 hc
        rwa [Finsupp.ofSupportFinite_coe] at h)).mem) (isLiftOn_epsilon p c)
    rw [Finsupp.ofSupportFinite_coe] at h1
    rw [← h1, char_apply, char_apply, char_apply, hA i, ← Complex.exp_add, pairing_smul_left]
    congr 1
    push_cast
    ring
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin m)), Integrable (fun c ↦ berezin (Pi.basisFun ℂ _)
      (IsNilpotent.exp (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) *
        ((coef i * (Φ (fieldStrength _ r 1 c) * linkChar p r (boxPush (Finset.Icc a b) p (k i))
          c)) • map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p))
            ((Pi.basisFun ℂ _).ExteriorAlgebra (S' i))))) (maxwellMeasure p r) := fun i _ ↦
    integrable_berezin_smul p γ w ρ M τ hr (f := fun c ↦ coef i * (Φ (fieldStrength _ r 1 c) *
      linkChar p r (boxPush (Finset.Icc a b) p (k i)) c))
      (measurable_const.mul (hΦm.mul (measurable_linkChar p r _))) (C := ‖coef i‖ * (C * 1))
      (fun c ↦ by
        rw [norm_mul, norm_mul, norm_linkChar]
        gcongr
        exact hC c) _
  have hsum : (fun c ↦ Φ (fieldStrength _ r 1 c) • ∑ i, linkChar p r
      (boxPush (Finset.Icc a b) p (k i)) c • map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p))
        (coef i • (Pi.basisFun ℂ _).ExteriorAlgebra (S' i))) = fun c ↦ ∑ i ∈ Finset.univ,
      (coef i * (Φ (fieldStrength _ r 1 c) * linkChar p r (boxPush (Finset.Icc a b) p (k i)) c)) •
        map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p))
          ((Pi.basisFun ℂ _).ExteriorAlgebra (S' i)) := by
    funext c
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_smul, smul_smul]
    congr 1
    ring
  rw [hL, hT X p τ hp (fun c hc ↦ hτ c hc) hr Φ hΦm ⟨C, hC⟩, hsum,
    chamberFunctional_sum p γ w ρ M τ r Finset.univ _ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun c ↦ (coef i * (Φ (fieldStrength _ r 1 c) *
      linkChar p r (boxPush (Finset.Icc a b) p (k i)) c)) •
        map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p))
          ((Pi.basisFun ℂ _).ExteriorAlgebra (S' i))) = coef i • fun c ↦
      Φ (fieldStrength _ r 1 c) • coverQuot p (liftRead p (fun Â ↦
        char (ββ i) (coboundary (fun i ↦ Pi.single i 1) 1 Â) •
          (char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (jj i)) Â •
            (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
              (CoverGen n s →₀ ℂ)).ExteriorAlgebra
                ((S' i).map ⟨boxCoverGen, boxCoverGen_injective⟩))) c) := by
    funext c
    rw [Pi.smul_apply, ← hterm i c, mul_smul, mul_smul]
  rw [hfun, chamberFunctional_smul]

omit [DecidableEq s] [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The reading of an integer monomial**: on a torus injective on the box `B`, the unsigned
reading of `e^{iq⟨j, Â⟩} X` is `χ_{j} X` (the link character of the torus image of `j`). -/
theorem coverQuot_liftRead_char_smul {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    (p : (Fin (n + 1) → ℤ) →+ X) {B : Finset (Fin (n + 1) → ℤ)} (hp : Set.InjOn p B)
    {q r : ℝ} (hrq : r * q = 2 * Real.pi)
    {j : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℤ} (hj : ∀ c ∈ j.support, c.site ∈ B)
    (Y : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    coverQuot p (liftRead p (fun Â ↦
      char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j) Â • Y) c) =
      linkChar p r (boxPush B p ⇑j) c • coverQuot p Y := by
  simp only [liftRead, map_smul]
  rw [char_eq_boxChar_torusComap p hrq hj (isLiftOn_epsilon p c), ← linkChar_boxPush p hp]

/-- **The curvature character at the lift chosen by `liftRead`** is a function of the field
strength: `φ_β(dÂ) = φ_β(F ∘ p)`. -/
theorem char_coboundary_epsilon {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
    {r : ℝ} (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    char β (coboundary (fun i ↦ Pi.single i 1) 1
      (Classical.epsilon (IsLiftOn p c Set.univ Set.univ))) =
      char β (fun σ ↦ fieldStrength _ r 1 c ⟨p σ.site, σ.dirs⟩) := by
  congr 1
  funext σ
  exact (isLiftOn_epsilon p c).2 σ (Set.mem_univ σ)

/-- The curvature characters read through the field strength are measurable. -/
theorem measurable_char_fieldStrength {X : Type*} [AddCommGroup X] [Finite X]
    (p : (Fin (n + 1) → ℤ) →+ X) {r : ℝ}
    (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ) :
    Measurable fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      char β (fun σ ↦ fieldStrength _ r 1 c ⟨p σ.site, σ.dirs⟩) := by
  have hF : Measurable fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      fun σ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 ↦
        fieldStrength _ r 1 c ⟨p σ.site, σ.dirs⟩ :=
    Measurable.of_eval fun σ ↦ (measurable_pi_apply _).comp measurable_fieldStrength
  simp only [char_apply]
  exact Complex.measurable_exp.comp
    ((Complex.measurable_ofReal.comp ((measurable_pairing β).comp hF)).mul_const _)

/-- **The normal form of a filled polynomial** (QED3.tex 31a47c5:3720–3754 for
`P = ∑_u b_u φ_{β_u} e^{iq⟨j_u, Â⟩} Ψ_u`, the exponents already split as `δ_u = d*β_u + q j_u`):
with the box data of `exists_normalForm_monomial` for every monomial, there are finitely many
`b_k`, curvature exponents `β_k` on the plaquettes of the box and `Y_k = e^{iq⟨j_k, Â⟩} Ψ_k ∈ 𝒫₁(c)`
with `Z[Φ P] = ∑_k b_k Z[Φ φ_{β_k} Y_k]` on every torus injective on the box whose background is
`1` on the links based in it, for every bounded measurable function `Φ` of the field strength
(unsigned reading `coverQuot`; `exists_normalForm_monomial` for each monomial with the factor
`φ_{β_u}` moved into `Φ`). -/
theorem exists_normalForm_filled
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) {q r : ℝ} (hq : 0 < q) (hrq : r * q = 2 * Real.pi)
    (a b : Fin (n + 1) → ℤ) (ν : Fin (n + 1)) (lo : ℤ) (e₁ e₂ : ℕ)
    (hlo : a ν ≤ lo + e₁) (hhi : lo + e₁ + 1 ≤ b ν)
    {κ : Type*} (I : Finset κ) (bP : κ → ℂ)
    (β₁ : κ → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ)
    (j₁ : κ → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℤ)
    (Ψs : κ → Finset (CoverGen n s))
    (hβ₁ : ∀ u ∈ I, ∀ σ ∈ (β₁ u).support, ∀ i', a i' ≤ σ.site i' ∧
      σ.site i' + (if i' ∈ (σ.dirs : Finset (Fin (n + 1))) then 1 else 0) ≤ b i')
    (hj₁ : ∀ u ∈ I, ∀ c ∈ (j₁ u).support, IsInnerIn (Finset.Icc a b) 1 c.site)
    (hΨ : ∀ u ∈ I, ∀ g ∈ Ψs u, lo ≤ (ofLex g).1.1.1 ν ∧
      (ofLex g).1.1.1 ν ≤ lo + (e₁ + 1 + e₂ : ℕ) ∧
      IsInnerIn (Finset.Icc a b) (1 + 8 * n + 5 + (e₁ + e₂) * (4 * n + 4)) (ofLex g).1.1.1) :
    ∃ (N : ℕ) (bY : Fin N → ℂ)
      (β : Fin N → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ)
      (j : Fin N → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℤ)
      (Ψ : Fin N → Finset (CoverGen n s)),
      (∀ k l, pairing (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j k))
        (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l (Ψ k)) ∧
      (∀ k, ∀ c ∈ (j k).support, ∃ (x : Fin (n + 1) → ℤ) (μ : Fin (n + 1)),
        c = linkEquiv (x, μ) ∧
          ((x ν = lo + e₁ ∨ x ν = lo + e₁ + 1) ∧ μ ≠ ν ∨ x ν = lo + e₁ ∧ μ = ν)) ∧
      (∀ k, ∀ g ∈ Ψ k, ∃ (x : Fin (n + 1) → ℤ) (r' : SignedPerm (Fin (n + 1))) (α : s)
        (e : Fin 2), x ν = lo + e₁ ∧ r'.left ν = 1 ∧ r'.right 0 = ν ∧
          (g = toLex (((x, r'), α), e) ∨
            g = toLex ((chamberNeighbor (AddMonoidHom.id _) (x, r') (Fin.last (n + 1)), α), e))) ∧
      (∀ k, ∀ g ∈ Ψ k, (ofLex g).1.1.1 ∈ Finset.Icc a b) ∧
      (∀ k, ∀ c ∈ (j k).support, c.site ∈ Finset.Icc a b) ∧
      (∀ k, ∀ σ ∈ (β k).support, ∀ i', a i' ≤ σ.site i' ∧
        σ.site i' + (if i' ∈ (σ.dirs : Finset (Fin (n + 1))) then 1 else 0) ≤ b i') ∧
      ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
        [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X),
        Set.InjOn p (Finset.Icc a b) → ∀ τ : CubicalCell X (Fin (n + 1)) 1 → Circle,
        (∀ c : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, c.site ∈ Finset.Icc a b →
          τ ⟨p c.site, c.dirs⟩ = 1) →
        ∀ Φ : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ,
          Measurable (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
            Φ (fieldStrength _ r 1 c)) →
          (∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
            ‖Φ (fieldStrength _ r 1 c)‖ ≤ C) →
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
              coverQuot p (liftRead p (fun Â ↦ ∑ u ∈ I, bP u •
                (char (β₁ u) (coboundary (fun i ↦ Pi.single i 1) 1 Â) •
                  (char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j₁ u)) Â •
                    (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
                      (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψs u)))) c)) =
            ∑ k, bY k * chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
              coverQuot p (liftRead p (fun Â ↦
                char (β k) (coboundary (fun i ↦ Pi.single i 1) 1 Â) •
                  (char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j k)) Â •
                    (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
                      (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψ k))) c)) := by
  classical
  choose m coef β j Ψ' h1 h2 h3 h4 h5 h6 hT using fun u (hu : u ∈ I) ↦
    exists_normalForm_monomial γ w ρ M hγ hw hρ hq hrq a b ν lo e₁ e₂ hlo hhi (hj₁ u hu)
      (hΨ u hu)
  let e : (Σ u : I, Fin (m u.1 u.2)) ≃ Fin (Fintype.card (Σ u : I, Fin (m u.1 u.2))) :=
    Fintype.equivFin _
  refine ⟨Fintype.card (Σ u : I, Fin (m u.1 u.2)),
    fun k ↦ bP (e.symm k).1.1 * coef _ (e.symm k).1.2 (e.symm k).2,
    fun k ↦ β₁ (e.symm k).1.1 + β _ (e.symm k).1.2 (e.symm k).2,
    fun k ↦ j _ (e.symm k).1.2 (e.symm k).2, fun k ↦ Ψ' _ (e.symm k).1.2 (e.symm k).2,
    fun k ↦ h1 _ _ _, fun k ↦ h2 _ _ _, fun k ↦ h3 _ _ _, fun k ↦ h4 _ _ _, fun k ↦ h5 _ _ _,
    fun k σ hσ ↦ ?_, ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add hσ) with h | h
    · exact hβ₁ _ (e.symm k).1.2 σ h
    · exact h6 _ _ _ σ h
  intro X _ _ _ _ p hp τ hτ Φ hΦm hΦb
  obtain ⟨C, hC⟩ := hΦb
  have hr : 0 < r := by
    by_contra h
    have : r * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hq.le
    linarith [Real.pi_pos]
  have hLHS : (fun c ↦ Φ (fieldStrength _ r 1 c) • coverQuot p (liftRead p (fun Â ↦
      ∑ u ∈ I, bP u • (char (β₁ u) (coboundary (fun i ↦ Pi.single i 1) 1 Â) •
        (char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j₁ u)) Â •
          (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
            (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψs u)))) c)) = fun c ↦ ∑ u ∈ I,
      (bP u * (Φ (fieldStrength _ r 1 c) *
        char (β₁ u) (fun σ ↦ fieldStrength _ r 1 c ⟨p σ.site, σ.dirs⟩) *
          linkChar p r (boxPush (Finset.Icc a b) p ⇑(j₁ u)) c)) •
        coverQuot p ((Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
          (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψs u)) := by
    funext c
    simp only [liftRead, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [char_coboundary_epsilon p (β₁ u) c, char_eq_boxChar_torusComap p hrq
      (fun c hc ↦ (hj₁ u hu c hc).mem) (isLiftOn_epsilon p c), ← linkChar_boxPush p hp,
      smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  rw [hLHS, chamberFunctional_sum p γ w ρ M τ r I _ fun u _ ↦ integrable_berezin_smul p γ w ρ M τ hr
    (f := fun c ↦ bP u * (Φ (fieldStrength _ r 1 c) *
      char (β₁ u) (fun σ ↦ fieldStrength _ r 1 c ⟨p σ.site, σ.dirs⟩) *
        linkChar p r (boxPush (Finset.Icc a b) p ⇑(j₁ u)) c))
    (measurable_const.mul ((hΦm.mul (measurable_char_fieldStrength p _)).mul
      (measurable_linkChar p r _))) (C := ‖bP u‖ * (C * 1 * 1)) (fun c ↦ by
        rw [norm_mul, norm_mul, norm_mul, norm_char_apply, norm_linkChar]
        gcongr
        exact hC c) _]
  set F : (Σ u : I, Fin (m u.1 u.2)) → ℂ := fun x ↦ bP x.1.1 * coef x.1.1 x.1.2 x.2 *
    chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
      coverQuot p (liftRead p (fun Â ↦
        char (β₁ x.1.1 + β x.1.1 x.1.2 x.2) (coboundary (fun i ↦ Pi.single i 1) 1 Â) •
          (char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j x.1.1 x.1.2 x.2)) Â •
            (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
              (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψ' x.1.1 x.1.2 x.2))) c)) with hF
  refine (Finset.sum_coe_sort I _).symm.trans ((?_ : _ = ∑ x, F x).trans
    (Fintype.sum_equiv e F _ fun x ↦ congrArg F (e.symm_apply_apply x).symm))
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [hF]
  have h1 : (fun c ↦ (bP u.1 * (Φ (fieldStrength _ r 1 c) *
      char (β₁ u.1) (fun σ ↦ fieldStrength _ r 1 c ⟨p σ.site, σ.dirs⟩) *
        linkChar p r (boxPush (Finset.Icc a b) p ⇑(j₁ u.1)) c)) •
      coverQuot p ((Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
        (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψs u.1))) = bP u.1 • fun c ↦
      (Φ (fieldStrength _ r 1 c) *
        char (β₁ u.1) (fun σ ↦ fieldStrength _ r 1 c ⟨p σ.site, σ.dirs⟩)) •
        coverQuot p (liftRead p (fun Â ↦
          char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j₁ u.1)) Â •
            (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
              (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψs u.1)) c) := by
    funext c
    rw [Pi.smul_apply, coverQuot_liftRead_char_smul p hp hrq
      (fun c hc ↦ (hj₁ u.1 u.2 c hc).mem), smul_smul, smul_smul]
    congr 1
    ring
  rw [h1, chamberFunctional_smul, hT u.1 u.2 X p hp τ hτ
    (fun F ↦ Φ F * char (β₁ u.1) (fun σ ↦ F ⟨p σ.site, σ.dirs⟩))
    (hΦm.mul (measurable_char_fieldStrength p _)) ⟨C * 1, fun c ↦ by
      change ‖Φ (fieldStrength _ r 1 c) *
        char (β₁ u.1) (fun σ ↦ fieldStrength _ r 1 c ⟨p σ.site, σ.dirs⟩)‖ ≤ C * 1
      rw [norm_mul, norm_char_apply]
      gcongr
      exact hC c⟩, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc]
  congr 2
  funext c
  simp only [liftRead, map_smul, smul_smul, char_add, BoundedContinuousFunction.coe_mul,
    Pi.mul_apply]
  rw [char_coboundary_epsilon p (β₁ u.1) c]
  congr 1
  ring

omit [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- **A change of presentation trivial on a set where the torus is injective** ([QED3]
eq:reg-functional, QED3.tex 31a47c5 L795–797): for a presentation `(τ, b)` of the background and
a set `V` of photon sites on which `p` is injective, there is a presentation `(τ', b')` with
`b' = 1` on `V`, hence `τ' = 1` on the links with both ends in `V`, giving the same functional
(`exists_mul_comp_eq_one`, `chamberFunctional_coverTwist_mul_gauge`). -/
theorem exists_presentation_eq_one {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
    {V : Set (Fin (n + 1) → ℤ)} (hp : Set.InjOn p V)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (bt : (Fin (n + 1) → ℤ) → Circle)
    (hτ : ∀ y μ, τ (linkEquiv (p y, μ)) = (bt y)⁻¹ * bt (y + Pi.single μ 1)) :
    ∃ (τ' : CubicalCell X (Fin (n + 1)) 1 → Circle) (b' : (Fin (n + 1) → ℤ) → Circle),
      (∀ v ∈ V, b' v = 1) ∧
      (∀ y μ, y ∈ V → y + Pi.single μ 1 ∈ V → τ' (linkEquiv (p y, μ)) = 1) ∧
      ∀ (r : ℝ) (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
        ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)),
        chamberFunctional p γ w ρ M τ r (fun c ↦ coverTwist p bt (G c)) =
          chamberFunctional p γ w ρ M τ' r (fun c ↦ coverTwist p b' (G c)) := by
  obtain ⟨g, hg⟩ := exists_mul_comp_eq_one p hp bt
  refine ⟨τ * gaugeLinkField p g, fun v ↦ bt v * g (p v), hg, fun y μ hy hy' ↦ ?_,
    fun r G ↦ (chamberFunctional_coverTwist_mul_gauge p γ w ρ M τ bt g r G).symm⟩
  have e1 := hg y hy
  have e2 := hg _ hy'
  rw [map_add] at e2
  rw [Pi.mul_apply, hτ, gaugeLinkField_linkEquiv, eq_inv_of_mul_eq_one_right e1,
    eq_inv_of_mul_eq_one_right e2, inv_inv, mul_mul_mul_comm, inv_mul_cancel, mul_inv_cancel,
    one_mul]

/-- **A finite set of sites of `ℤ^{n+1}` is bounded.** -/
theorem exists_natAbs_le (T : Finset (Fin (n + 1) → ℤ)) :
    ∃ R : ℕ, ∀ x ∈ T, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R := by
  refine ⟨T.sup fun x ↦ Finset.univ.sup fun i ↦ (x i).natAbs, fun x hx i ↦ ?_⟩
  have h : (x i).natAbs ≤ T.sup fun x ↦ Finset.univ.sup fun i ↦ (x i).natAbs :=
    (Finset.le_sup (f := fun i ↦ (x i).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun x ↦ Finset.univ.sup fun i ↦ (x i).natAbs) hx)
  rcases Int.natAbs_eq (x i) with h' | h' <;> omega

/-- **[QED3, eq:diag-polynomial-normal-form] on every torus injective on a box** (QED3.tex
31a47c5:3720–3754): let `P = ∑_{u ∈ I} b_u e^{i⟨δ_u, Â⟩} Ψ_u ∈ 𝒫` (`d*δ_u = q 𝔮(Ψ_u)` in pairing
form, :3420–3425; `r q = 2π`, `q > 0`) and let `c = {x_ν = t₀ + ½}` be a coordinate link plane.
There are a box `B` of photon sites and finitely many `b_k`, curvature exponents `β_k` and
`Y_k = e^{iq⟨j_k, Â⟩} Ψ_k ∈ 𝒫₁(c)` with integer exponents `q j_k` (:3731: `d*(q j_k) = q 𝔮(Ψ_k)`;
`j_k` on the links of the planes `t₀`, `t₀ + 1` and between them; the fields of `Ψ_k` at the ends
`(x; r)`, `x_ν = t₀`, `r.left ν = 1`, `r.right 0 = ν`, of the bonds crossing `c` or at their
neighbours of type `n + 1`), all supported in `B`, such that on every torus `p` injective on `B`
("every sufficiently large torus"), for every presentation `(τ, b)` of its background and every
bounded measurable bosonic factor `Φ(F)`,
`Z[Φ P] = ∑_k b_k Z[Φ φ_{β_k} Y_k]` (eq:diag-polynomial-normal-form). Route = the print: the
filling `δ_u = d*β_u + q j_u` in the support box of `P` (`exists_chargePairing_filling_of_box`),
a presentation trivial on `B` (`exists_presentation_eq_one`), the thin-layer recursion through all
the planes of a slab containing the support and `c` with the gauge selection
(`exists_normalForm_filled`), and the filling of the remaining exponents with paths in the two
planes of `c` (:3731–3754). The source bosonic factors are functions of `F` (:3657). -/
theorem exists_polynomial_normalForm
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) {q r : ℝ} (hq : 0 < q) (hrq : r * q = 2 * Real.pi)
    {κ : Type*} (I : Finset κ) (bP : κ → ℂ)
    (δ : κ → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℝ)
    (Ψs : κ → Finset (CoverGen n s))
    (hgi : ∀ u ∈ I, ∀ l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ,
      pairing (δ u) (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l (Ψs u))
    (ν : Fin (n + 1)) (t₀ : ℤ) :
    ∃ (B : Finset (Fin (n + 1) → ℤ)) (N : ℕ) (bY : Fin N → ℂ)
      (β : Fin N → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ)
      (j : Fin N → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℤ)
      (Ψ : Fin N → Finset (CoverGen n s)),
      (∀ k l, pairing (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j k))
        (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l (Ψ k)) ∧
      (∀ k, ∀ c ∈ (j k).support, ∃ (x : Fin (n + 1) → ℤ) (μ : Fin (n + 1)),
        c = linkEquiv (x, μ) ∧ ((x ν = t₀ ∨ x ν = t₀ + 1) ∧ μ ≠ ν ∨ x ν = t₀ ∧ μ = ν)) ∧
      (∀ k, ∀ g ∈ Ψ k, ∃ (x : Fin (n + 1) → ℤ) (r' : SignedPerm (Fin (n + 1))) (α : s)
        (e : Fin 2), x ν = t₀ ∧ r'.left ν = 1 ∧ r'.right 0 = ν ∧
          (g = toLex (((x, r'), α), e) ∨
            g = toLex ((chamberNeighbor (AddMonoidHom.id _) (x, r') (Fin.last (n + 1)), α), e))) ∧
      (∀ k, ∀ g ∈ Ψ k, (ofLex g).1.1.1 ∈ B) ∧ (∀ k, ∀ c ∈ (j k).support, c.site ∈ B) ∧
      (∀ k, ∀ σ ∈ (β k).support, σ.site ∈ B) ∧
      ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
        [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X),
        Set.InjOn p B → ∀ (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)
          (bt : (Fin (n + 1) → ℤ) → Circle),
        (∀ y μ, τ (linkEquiv (p y, μ)) = (bt y)⁻¹ * bt (y + Pi.single μ 1)) →
        ∀ Φ : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ,
          Measurable (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
            Φ (fieldStrength _ r 1 c)) →
          (∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
            ‖Φ (fieldStrength _ r 1 c)‖ ≤ C) →
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
              coverTwist p bt (liftRead p (fun Â ↦ ∑ u ∈ I, bP u • (char (δ u) Â •
                (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
                  (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψs u))) c)) =
            ∑ k, bY k * chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
              coverTwist p bt (liftRead p (fun Â ↦
                char (β k) (coboundary (fun i ↦ Pi.single i 1) 1 Â) •
                  (char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j k)) Â •
                    (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
                      (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψ k))) c)) := by
  classical
  -- a bound for the support of `P`
  obtain ⟨R₀, hR₀⟩ := exists_natAbs_le (I.biUnion fun u ↦
    (δ u).support.image CubicalCell.site ∪ (Ψs u).image fun g ↦ (ofLex g).1.1.1)
  have hδR : ∀ u ∈ I, ∀ c ∈ (δ u).support, ∀ i, -(R₀ : ℤ) ≤ c.site i ∧ c.site i ≤ R₀ :=
    fun u hu c hc ↦ hR₀ _ (Finset.mem_biUnion.2 ⟨u, hu,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)⟩)
  have hΨR : ∀ u ∈ I, ∀ g ∈ Ψs u, ∀ i, -(R₀ : ℤ) ≤ (ofLex g).1.1.1 i ∧ (ofLex g).1.1.1 i ≤ R₀ :=
    fun u hu g hg ↦ hR₀ _ (Finset.mem_biUnion.2 ⟨u, hu,
      Finset.mem_union_right _ (Finset.mem_image_of_mem (fun g ↦ (ofLex g).1.1.1) hg)⟩)
  set R : ℕ := R₀ + t₀.natAbs + 1 with hRdef
  have ht₀ : -(R : ℤ) + 1 ≤ t₀ ∧ t₀ + 1 ≤ R := by
    rcases Int.natAbs_eq t₀ with h | h <;> omega
  set e₁ : ℕ := (t₀ + R).toNat with he₁
  set e₂ : ℕ := ((R : ℤ) - t₀ - 1).toNat with he₂
  have he₁' : (e₁ : ℤ) = t₀ + R := Int.toNat_of_nonneg (by omega)
  have he₂' : (e₂ : ℤ) = R - t₀ - 1 := Int.toNat_of_nonneg (by omega)
  set D : ℕ := 1 + 8 * n + 5 + (e₁ + e₂) * (4 * n + 4) with hD
  set a : Fin (n + 1) → ℤ := fun _ ↦ -(R : ℤ) - D - 1 with ha
  set b : Fin (n + 1) → ℤ := fun _ ↦ (R : ℤ) + D + 1 with hb
  -- the filling of the exponents of `P`
  choose! j₁ β₁ hj₁ hβ₁ hjl₁ hA₁ using fun u (hu : u ∈ I) ↦
    exists_chargePairing_filling_of_box (fun _ ↦ -(R : ℤ)) (fun _ ↦ (R : ℤ)) hq.ne' (hgi u hu)
      (fun c hc i ↦ by have := hδR u hu c hc i; split_ifs <;> omega)
      (fun g hg i ↦ by have := hΨR u hu g hg i; omega)
  obtain ⟨N, bY, β, j, Ψ, h1, h2, h3, h4, h5, h6, hT⟩ := exists_normalForm_filled γ w ρ M hγ hw hρ
    hq hrq a b ν (-(R : ℤ)) e₁ e₂ (by simp only [ha]; omega) (by simp only [hb]; omega) I bP β₁ j₁
    Ψs
    (fun u hu σ hσ i ↦ by have := hβ₁ u hu σ hσ i; simp only [ha, hb]; omega)
    (fun u hu c hc ↦ by
      intro v hv
      have h := hj₁ u hu c hc
      refine Finset.mem_Icc.2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
        have := h i <;> have := abs_le.1 (hv i) <;> simp only [ha, hb, Pi.add_apply] <;>
          split_ifs at * <;> omega)
    (fun u hu g hg ↦ by
      refine ⟨by have := hΨR u hu g hg ν; omega, by have := hΨR u hu g hg ν; push_cast; omega,
        fun v hv ↦ Finset.mem_Icc.2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩ <;>
        have := hΨR u hu g hg i <;> have := abs_le.1 (hv i) <;>
          simp only [ha, hb, Pi.add_apply] <;> omega)
  have ht₀' : -(R : ℤ) + e₁ = t₀ := by omega
  refine ⟨Finset.Icc (a - 1) (b + 1), N, bY, β, j, Ψ, h1, fun k c hc ↦ ?_, fun k g hg ↦ ?_,
    fun k g hg ↦ ?_, fun k c hc ↦ ?_, fun k σ hσ ↦ ?_, ?_⟩
  · obtain ⟨x, μ, hx, h⟩ := h2 k c hc
    exact ⟨x, μ, hx, by rw [← ht₀']; exact h⟩
  · obtain ⟨x, r', α, e, hx, h⟩ := h3 k g hg
    exact ⟨x, r', α, e, by rw [← ht₀']; exact hx, h⟩
  · have h := Finset.mem_Icc.1 (h4 k g hg)
    exact Finset.mem_Icc.2 ⟨fun i ↦ by
      have := h.1 i; simp only [Pi.sub_apply, Pi.one_apply, ha] at *; omega, fun i ↦ by
      have := h.2 i; simp only [Pi.add_apply, Pi.one_apply, hb] at *; omega⟩
  · have h := Finset.mem_Icc.1 (h5 k c hc)
    exact Finset.mem_Icc.2 ⟨fun i ↦ by
      have := h.1 i; simp only [Pi.sub_apply, Pi.one_apply, ha] at *; omega, fun i ↦ by
      have := h.2 i; simp only [Pi.add_apply, Pi.one_apply, hb] at *; omega⟩
  · exact Finset.mem_Icc.2 ⟨fun i ↦ by
      have := (h6 k σ hσ i).1; simp only [Pi.sub_apply, Pi.one_apply, ha] at *; omega, fun i ↦ by
      have := (h6 k σ hσ i).2; simp only [Pi.add_apply, Pi.one_apply, hb] at *
      split_ifs at this <;> omega⟩
  intro X _ _ _ _ p hp τ bt hτ Φ hΦm hΦb
  obtain ⟨τ', b', hb', hτ', hZ⟩ := exists_presentation_eq_one γ w ρ M p hp τ bt hτ
  have hsub : Finset.Icc a b ⊆ Finset.Icc (a - 1) (b + 1) :=
    Finset.Icc_subset_Icc (fun i ↦ by simp only [Pi.sub_apply, Pi.one_apply]; omega)
      (fun i ↦ by simp only [Pi.add_apply, Pi.one_apply]; omega)
  have hτ'' : ∀ c : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, c.site ∈ Finset.Icc a b →
      τ' ⟨p c.site, c.dirs⟩ = 1 := by
    intro c hc
    obtain ⟨⟨y, μ⟩, rfl⟩ := linkEquiv.surjective c
    have hy : a ≤ y ∧ y ≤ b := Finset.mem_Icc.1 hc
    refine hτ' y μ (Finset.mem_coe.2 (hsub hc)) (Finset.mem_coe.2 (Finset.mem_Icc.2
      ⟨fun i ↦ ?_, fun i ↦ ?_⟩))
    · have := hy.1 i
      have : (0 : ℤ) ≤ (Pi.single μ (1 : ℤ) : Fin (n + 1) → ℤ) i := by
        rcases eq_or_ne i μ with rfl | h <;> simp [*]
      simp only [Pi.sub_apply, Pi.one_apply, Pi.add_apply] at *
      omega
    · have := hy.2 i
      have : (Pi.single μ (1 : ℤ) : Fin (n + 1) → ℤ) i ≤ 1 := by
        rcases eq_or_ne i μ with rfl | h <;> simp [*]
      simp only [Pi.add_apply, Pi.one_apply] at *
      omega
  have hΨB : ∀ u ∈ I, ∀ g ∈ Ψs u, (ofLex g).1.1.1 ∈ Finset.Icc (a - 1) (b + 1) := by
    intro u hu g hg
    refine Finset.mem_Icc.2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have := hΨR u hu g hg i
      simp only [Pi.sub_apply, Pi.one_apply, ha]
      omega
    · have := hΨR u hu g hg i
      simp only [Pi.add_apply, Pi.one_apply, hb]
      omega
  have hchar : ∀ u ∈ I, ∀ Â, char (δ u) Â = char (β₁ u) (coboundary (fun i ↦ Pi.single i 1) 1 Â) *
      char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j₁ u)) Â := fun u hu Â ↦ by
    rw [char_apply, char_apply, char_apply, hA₁ u hu Â, ← Complex.exp_add, pairing_smul_left]
    congr 1
    push_cast
    ring
  have hL : (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      Φ (fieldStrength _ r 1 c) • coverTwist p bt (liftRead p (fun Â ↦
      ∑ u ∈ I, bP u • (char (δ u) Â • (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
        (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψs u))) c)) = fun c ↦ coverTwist p bt
      (Φ (fieldStrength _ r 1 c) • liftRead p (fun Â ↦ ∑ u ∈ I, bP u • (char (δ u) Â •
        (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
          (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψs u))) c) :=
    funext fun c ↦ (map_smul _ _ _).symm
  have hL' : (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      coverTwist p b' (Φ (fieldStrength _ r 1 c) • liftRead p (fun Â ↦
      ∑ u ∈ I, bP u • (char (δ u) Â • (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
        (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψs u))) c)) = fun c ↦ Φ (fieldStrength _ r 1 c) •
      coverQuot p (liftRead p (fun Â ↦ ∑ u ∈ I, bP u •
        (char (β₁ u) (coboundary (fun i ↦ Pi.single i 1) 1 Â) •
          (char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j₁ u)) Â •
            (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
              (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψs u)))) c) := by
    funext c
    simp only [liftRead, map_smul, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun u hu ↦ ?_)
    rw [hchar u hu, mul_smul, coverTwist_basis_eq_coverQuot p fun g hg ↦ hb' _ (hΨB u hu g hg)]
  rw [hL, hZ, hL', hT X p (hp.mono (Finset.coe_subset.2 hsub)) τ' hτ'' Φ hΦm hΦb]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (bY k * ·) ?_
  have hR : (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      Φ (fieldStrength _ r 1 c) • coverTwist p bt (liftRead p (fun Â ↦
      char (β k) (coboundary (fun i ↦ Pi.single i 1) 1 Â) •
        (char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j k)) Â •
          (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
            (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψ k))) c)) = fun c ↦ coverTwist p bt
      (Φ (fieldStrength _ r 1 c) • liftRead p (fun Â ↦
        char (β k) (coboundary (fun i ↦ Pi.single i 1) 1 Â) •
          (char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j k)) Â •
            (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
              (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψ k))) c) :=
    funext fun c ↦ (map_smul _ _ _).symm
  rw [hR, hZ]
  congr 1
  funext c
  simp only [liftRead, map_smul]
  rw [coverTwist_basis_eq_coverQuot p fun g hg ↦ hb' _ (Finset.mem_coe.2 (hsub (h4 k g hg)))]

end Monomial

/-! ### Box integrands as polynomials of the class `𝒫` -/

section BoxPolynomial

/-- **A change of the coefficient ring commutes with extending the generators by zero.** -/
theorem _root_.ExteriorAlgebra.mapRingHom_map_extendByZero {R S I J : Type*} [CommRing R]
    [CommRing S] (σ : R →+* S) (g : I → J) (x : ExteriorAlgebra R (I → R)) :
    mapRingHom σ (map (Function.ExtendByZero.linearMap R R g) x) =
      map (Function.ExtendByZero.linearMap S S g) (mapRingHom σ x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    rw [AlgHom.commutes, mapRingHom_algebraMap, mapRingHom_algebraMap, AlgHom.commutes]
  | ι v =>
    rw [map_apply_ι, mapRingHom_ι, mapRingHom_ι, map_apply_ι]
    congr 1
    funext j
    change σ (Function.extend g v 0 j) = Function.extend g (σ ∘ v) 0 j
    rw [Function.apply_extend σ g 0 j]
    congr 1
    funext k
    exact map_zero σ
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb, map_mul, map_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- **Extending by zero along two injections is extending along the composite.** -/
theorem _root_.Function.ExtendByZero.linearMap_linearMap {R I J K : Type*} [Semiring R]
    {g : I → J} {g' : J → K} (hg : Function.Injective g) (hg' : Function.Injective g')
    (v : I → R) :
    Function.ExtendByZero.linearMap R R g' (Function.ExtendByZero.linearMap R R g v) =
      Function.ExtendByZero.linearMap R R (g' ∘ g) v := by
  funext k
  change Function.extend g' (Function.extend g v 0) 0 k = Function.extend (g' ∘ g) v 0 k
  by_cases hk : ∃ j, g' j = k
  · obtain ⟨j, rfl⟩ := hk
    rw [hg'.extend_apply]
    by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hg.extend_apply]
      exact ((hg'.comp hg).extend_apply v 0 i).symm
    · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' (f := g' ∘ g) _ _ _
        fun ⟨i, hi⟩ ↦ hj ⟨i, hg' hi⟩]
      rfl
  · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' (f := g' ∘ g) _ _ _
      fun ⟨i, hi⟩ ↦ hk ⟨g i, hi⟩]

/-- **Every element of the Grassmann algebra over `R` has coefficients in one subring of a
directed covering family**: it is the image of an element over that subring. -/
theorem _root_.ExteriorAlgebra.exists_mapRingHom_subtype_eq {R I κ : Type*} [CommRing R]
    [Finite I] (S : κ → Subring R) (hdir : Directed (· ≤ ·) S) (hcov : ∀ f : R, ∃ i, f ∈ S i)
    (x : ExteriorAlgebra R (I → R)) :
    ∃ i, ∃ y : ExteriorAlgebra (S i) (I → S i), mapRingHom (S i).subtype y = x := by
  have hlift : ∀ i k (h : S i ≤ S k) (y : ExteriorAlgebra (S i) (I → S i)),
      mapRingHom (S k).subtype (mapRingHom (Subring.inclusion h) y) =
        mapRingHom (S i).subtype y := fun i k h y ↦
    (mapRingHom_mapRingHom _ _ y).trans (congrArg (fun σ ↦ mapRingHom σ y)
      (RingHom.ext fun z ↦ Subring.coe_inclusion h z))
  induction x using ExteriorAlgebra.induction with
  | algebraMap a =>
    obtain ⟨i, hi⟩ := hcov a
    exact ⟨i, algebraMap (S i) _ ⟨a, hi⟩, mapRingHom_algebraMap _ _⟩
  | ι v =>
    classical
    have := Fintype.ofFinite I
    choose iv hiv using fun q ↦ hcov (v q)
    have : Nonempty κ := ⟨(hcov 0).choose⟩
    obtain ⟨k, hk⟩ := hdir.finset_le (Finset.univ.image iv)
    refine ⟨k, ι (S k) fun q ↦ ⟨v q, hk _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
      (hiv q)⟩, ?_⟩
    rw [mapRingHom_ι]
    rfl
  | mul a b ha hb =>
    obtain ⟨i, y, rfl⟩ := ha
    obtain ⟨j, y', rfl⟩ := hb
    obtain ⟨k, hik, hjk⟩ := hdir i j
    exact ⟨k, mapRingHom (Subring.inclusion hik) y * mapRingHom (Subring.inclusion hjk) y', by
      rw [map_mul, hlift, hlift]⟩
  | add a b ha hb =>
    obtain ⟨i, y, rfl⟩ := ha
    obtain ⟨j, y', rfl⟩ := hb
    obtain ⟨k, hik, hjk⟩ := hdir i j
    exact ⟨k, mapRingHom (Subring.inclusion hik) y + mapRingHom (Subring.inclusion hjk) y', by
      rw [map_add, hlift, hlift]⟩

variable {n : ℕ}

/-- **A link polynomial depends on finitely many links**: every element of `linkPolynomials p r`
lies in the polynomials of the links of a finite set (`Algebra.adjoin_induction`). -/
theorem exists_finset_mem_linkPolynomialsOn {X : Type*} [AddCommGroup X]
    (p : (Fin (n + 1) → ℤ) →+ X) {r : ℝ}
    {f : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ} (hf : f ∈ linkPolynomials p r) :
    ∃ Λ : Finset (CubicalCell X (Fin (n + 1)) 1), f ∈ linkPolynomialsOn p r (Λ : Set _) := by
  classical
  refine Algebra.adjoin_induction (fun g hg ↦ ?_) (fun q ↦ ⟨∅, Subalgebra.algebraMap_mem _ q⟩)
    (fun g g' _ _ hg hg' ↦ ?_) (fun g g' _ _ hg hg' ↦ ?_) hf
  · rcases hg with ⟨z, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨∅, const_mem_linkPolynomialsOn p r _ z⟩
    · exact ⟨{b}, linkField_mem_linkPolynomialsOn p r
        (Finset.mem_coe.2 (Finset.mem_singleton_self b))⟩
    · exact ⟨{b}, linkField_inv_mem_linkPolynomialsOn p r
        (Finset.mem_coe.2 (Finset.mem_singleton_self b))⟩
  · obtain ⟨Λ, hΛ⟩ := hg
    obtain ⟨Λ', hΛ'⟩ := hg'
    exact ⟨Λ ∪ Λ', add_mem
      (linkPolynomialsOn_mono p r (Finset.coe_subset.2 Finset.subset_union_left) hΛ)
      (linkPolynomialsOn_mono p r (Finset.coe_subset.2 Finset.subset_union_right) hΛ')⟩
  · obtain ⟨Λ, hΛ⟩ := hg
    obtain ⟨Λ', hΛ'⟩ := hg'
    exact ⟨Λ ∪ Λ', mul_mem
      (linkPolynomialsOn_mono p r (Finset.coe_subset.2 Finset.subset_union_left) hΛ)
      (linkPolynomialsOn_mono p r (Finset.coe_subset.2 Finset.subset_union_right) hΛ')⟩

/-- The chamber spinor of `ℤ^{n+1}` determines the box spinor. -/
theorem BoxSpinor.incl_injective {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} :
    Function.Injective (BoxSpinor.incl (B := B) (s := s)) := by
  intro a b h
  simp only [BoxSpinor.incl, Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext (Subtype.ext h.1.1) h.1.2) h.2

/-- **A site of the cube of radius `R` lies at depth `1` in the cube of radius `R + 1`.** -/
theorem isInnerIn_Icc_of_abs_le {R : ℕ} {x : Fin (n + 1) → ℤ}
    (hx : ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R) :
    IsInnerIn (Finset.Icc (fun _ ↦ -((R : ℤ) + 1)) (fun _ ↦ (R : ℤ) + 1)) 1 x := by
  intro v hv
  refine Finset.mem_Icc.2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 := hx i
    have h2 := abs_le.1 (hv i)
    simp only [Pi.add_apply, Nat.cast_one] at h2 ⊢
    omega
  · have h1 := hx i
    have h2 := abs_le.1 (hv i)
    simp only [Pi.add_apply, Nat.cast_one] at h2 ⊢
    omega

/-- **A field over a box as a field over a larger box.** -/
def boxGenEnlarge {B B' : Finset (Fin (n + 1) → ℤ)} {s : Type*} (h : B ⊆ B')
    (q : BoxSpinor B s ×ₗ Fin 2) : BoxSpinor B' s ×ₗ Fin 2 :=
  toLex (((⟨(ofLex q).1.1.1.1, h (ofLex q).1.1.1.2⟩, (ofLex q).1.1.2), (ofLex q).1.2), (ofLex q).2)

theorem boxCoverGen_boxGenEnlarge {B B' : Finset (Fin (n + 1) → ℤ)} {s : Type*} (h : B ⊆ B')
    (q : BoxSpinor B s ×ₗ Fin 2) : boxCoverGen (boxGenEnlarge h q) = boxCoverGen q :=
  rfl

theorem boxGen_boxGenEnlarge {B B' : Finset (Fin (n + 1) → ℤ)} {s : Type*} (h : B ⊆ B')
    {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X) (q : BoxSpinor B s ×ₗ Fin 2) :
    boxGen p (boxGenEnlarge h q) = boxGen p q :=
  rfl

theorem boxGenEnlarge_injective {B B' : Finset (Fin (n + 1) → ℤ)} {s : Type*} (h : B ⊆ B') :
    Function.Injective (boxGenEnlarge (s := s) h) := fun q q' hq ↦
  boxCoverGen_injective ((boxCoverGen_boxGenEnlarge h q).symm.trans
    ((congrArg boxCoverGen hq).trans (boxCoverGen_boxGenEnlarge h q')))

variable {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

omit [Fintype s] [DecidableEq s]
  [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The fields of a box sent to a larger box read alike**: on a torus injective on `B' ⊇ B`, a box
integrand over `B` and its image over `B'` (`boxGenEnlarge`) have the same reading. -/
theorem boxIntegrand_mapRingHom_map_boxGenEnlarge {B' : Finset (Fin (n + 1) → ℤ)} (h : B ⊆ B')
    {r : ℝ} {Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)}
    (y : ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ))
    {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X) (hp : Set.InjOn p B')
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    boxIntegrand p (mapRingHom (BoxLinks n r Λ).subtype
        (map (Function.ExtendByZero.linearMap _ _ (boxGenEnlarge h)) y)) c =
      boxIntegrand p (mapRingHom (BoxLinks n r Λ).subtype y) c := by
  have hcomp : (Function.ExtendByZero.linearMap ℂ ℂ (boxGen (B := B') (s := s) p)).comp
      (Function.ExtendByZero.linearMap ℂ ℂ (boxGenEnlarge h)) =
        Function.ExtendByZero.linearMap ℂ ℂ (boxGen p) :=
    LinearMap.ext fun v ↦ (Function.ExtendByZero.linearMap_linearMap (boxGenEnlarge_injective h)
      (boxGen_injective p hp) v).trans (congrArg (fun g ↦ Function.ExtendByZero.linearMap ℂ ℂ g v)
        (funext (boxGen_boxGenEnlarge h p)))
  unfold boxIntegrand
  simp only [mapRingHom_mapRingHom, mapRingHom_map_extendByZero]
  exact ((AlgHom.comp_apply _ _ _).symm.trans (DFunLike.congr_fun (map_comp_map _ _) _)).trans
    (congrArg (fun f ↦ map f _) hcomp)

omit [Fintype s] [DecidableEq s]
  [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- **A box integrand has its coefficients in the polynomials of finitely many links**: it is the
image of a box integrand with coefficients in the links of a finite set `Λ`
(`exists_finset_mem_linkPolynomialsOn`, `ExteriorAlgebra.exists_mapRingHom_subtype_eq`). -/
theorem exists_finset_mapRingHom_boxLinks_eq [Finite s] {r : ℝ}
    (P : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) :
    ∃ (Λ : Finset (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1))
      (y : ExteriorAlgebra
        (BoxLinks n r (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)))
        (BoxSpinor B s ×ₗ Fin 2 →
          BoxLinks n r (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)))),
      P = mapRingHom (BoxLinks n r
        (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1))).subtype y := by
  have hdir : Directed (· ≤ ·) fun Λ : Finset (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1) ↦
      BoxLinks n r (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)) := fun Λ Λ' ↦
    ⟨Λ ∪ Λ', boxLinks_mono (Finset.coe_subset.2 Finset.subset_union_left),
      boxLinks_mono (Finset.coe_subset.2 Finset.subset_union_right)⟩
  have hcov : ∀ f : BoxCoeff n r, ∃ Λ : Finset (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1),
      f ∈ BoxLinks n r (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)) := fun f ↦
    (exists_finset_mem_linkPolynomialsOn (AddMonoidHom.id (Fin (n + 1) → ℤ)) f.2).imp
      fun _ h ↦ (mem_linkSubring _ r).2 h
  have := Fintype.ofFinite s
  exact (ExteriorAlgebra.exists_mapRingHom_subtype_eq _ hdir hcov P).imp fun _ h ↦
    h.imp fun _ hy ↦ hy.symm

omit [DecidableEq s] [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- **A box integrand read over a larger box**: a box integrand `P` over `B` has its coefficients
in the polynomials of the links of a finite set `Λ` (`exists_finset_mem_linkPolynomialsOn`,
`ExteriorAlgebra.exists_mapRingHom_subtype_eq`), and over every box `B' ⊇ B` the box integrand with
the same coefficients and the fields of `B` sent to `B'` reads as `P` on every torus injective on
`B'` (`ExteriorAlgebra.mapRingHom_map_extendByZero`,
`Function.ExtendByZero.linearMap_linearMap`). -/
theorem exists_finset_boxFields_eq_boxIntegrand {r : ℝ}
    (P : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) :
    ∃ Λ : Finset (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1),
      ∀ B' : Finset (Fin (n + 1) → ℤ), B ⊆ B' →
        ∃ y ∈ boxFields B' s (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)) Set.univ,
          ∀ (X : Type) [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X),
            Set.InjOn p B' → ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
              boxIntegrand p P c = boxIntegrand p (mapRingHom (BoxLinks n r
                (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1))).subtype y) c := by
  classical
  have key := exists_finset_mapRingHom_boxLinks_eq (B := B) (s := s) (r := r) P
  refine key.elim fun Λ h ↦ h.elim fun y hy ↦ ?_
  refine ⟨Λ, fun B' hBB' ↦ ?_⟩
  refine ⟨map (Function.ExtendByZero.linearMap _ _ (boxGenEnlarge hBB')) y,
    mem_adjoin_ι_basisFun_of_forall (fun _ ↦ Set.mem_univ _) _, fun X _ p hp c ↦ ?_⟩
  rewrite [hy]
  exact (boxIntegrand_mapRingHom_map_boxGenEnlarge hBB' y p hp c).symm

omit [DecidableEq s] in
/-- **Selected box terms as a polynomial of the class `𝒫`**: on a torus injective on the box `B'`
(box spinors ordered by their chamber spinors), for integer exponents `k_u` of finite support on
links based at depth `1` in `B'` and basis monomials `e_{S_u}` over `B'`,
`∑_u χ_{k_u} (a_u e_{S_u})` read on the torus is the unsigned reading of
`∑_u a_u e^{iq⟨k_u, Â⟩} Ψ_u`, `Ψ_u` the covering generators of `S_u` (`r q = 2π`). -/
theorem sum_linkChar_smul_map_boxGen_eq_coverQuot [LinearOrder (BoxSpinor B s)]
    (hord : ∀ a b : BoxSpinor B s, a ≤ b ↔ BoxSpinor.incl a ≤ BoxSpinor.incl b)
    {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] (p : (Fin (n + 1) → ℤ) →+ X)
    (hp : Set.InjOn p B) {q r : ℝ} (hrq : r * q = 2 * Real.pi) {m : ℕ}
    (k : Fin m → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℤ)
    (hk : ∀ u, ∀ b ∈ (k u).support, b.site ∈ B) (S : Fin m → Finset (BoxSpinor B s ×ₗ Fin 2))
    (a : Fin m → ℂ) (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    ∑ u, linkChar p r (boxPush B p ⇑(k u)) c • map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p))
        (a u • (Pi.basisFun ℂ (BoxSpinor B s ×ₗ Fin 2)).ExteriorAlgebra (S u)) =
      coverQuot p (liftRead p (fun Â ↦ ∑ u, a u •
        (char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (k u)) Â •
          (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
            (CoverGen n s →₀ ℂ)).ExteriorAlgebra
              ((S u).map ⟨boxCoverGen, boxCoverGen_injective⟩))) c) := by
  simp only [liftRead, map_sum, map_smul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_extendByZero_boxGen_basis hord p hp,
    char_eq_boxChar_torusComap p hrq (hk u) (isLiftOn_epsilon p c), ← linkChar_boxPush p hp,
    smul_comm]

/-- **Every box integrand is a polynomial of the class `𝒫` on every large torus** ([QED3] the class
`𝒫`, QED3.tex 31a47c5:3418–3431, with integer exponents; the gauge selection of :3420–3428): for a
box integrand `P` over `B` with coefficients in the link polynomials of `ℤ^{n+1}` there are a
finite box `B' ⊇ B` and `P' = ∑_u b_u e^{iq⟨j_u, Â⟩} Ψ_u ∈ 𝒫` (`d*(q j_u) = q 𝔮(Ψ_u)` in pairing
form) with exponents and fields over `B'` such that on every torus injective on `B'`, in every
background and against every bounded measurable function `Φ` of the field strength,
`Z[Φ P] = Z[Φ P']` (`P'` read by `coverQuot ∘ liftRead`). The coefficient links of `P` are
finitely many; `B'` contains them at depth `1`, `P` is read over `B'`
(`exists_finset_boxFields_eq_boxIntegrand`) and selected there (`exists_boxSelected_basis`,
`sum_linkChar_smul_map_boxGen_eq_coverQuot`). -/
theorem exists_boxIntegrand_eq_polynomial {q r : ℝ} (hrq : r * q = 2 * Real.pi)
    (P : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) :
    ∃ (B' : Finset (Fin (n + 1) → ℤ)) (N : ℕ) (bP : Fin N → ℂ)
      (j : Fin N → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℤ)
      (Ψ : Fin N → Finset (CoverGen n s)), B ⊆ B' ∧
      (∀ u l, pairing (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j u))
        (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l (Ψ u)) ∧
      (∀ u, ∀ c ∈ (j u).support, c.site ∈ B') ∧ (∀ u, ∀ g ∈ Ψ u, (ofLex g).1.1.1 ∈ B') ∧
      ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
        [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
        (τ : CubicalCell X (Fin (n + 1)) 1 → Circle), Set.InjOn p B' → 0 < r →
        ∀ Φ : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ,
          Measurable (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
            Φ (fieldStrength _ r 1 c)) →
          (∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
            ‖Φ (fieldStrength _ r 1 c)‖ ≤ C) →
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
              boxIntegrand p P c) =
            chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
              coverQuot p (liftRead p (fun Â ↦ ∑ u, bP u •
                (char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j u)) Â •
                  (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
                    (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψ u))) c)) := by
  classical
  obtain ⟨Λ, hΛP⟩ := exists_finset_boxFields_eq_boxIntegrand P
  obtain ⟨R, hR⟩ := exists_natAbs_le (B ∪ Λ.image CubicalCell.site)
  have hin : ∀ x ∈ B ∪ Λ.image CubicalCell.site,
      IsInnerIn (Finset.Icc (fun _ ↦ -((R : ℤ) + 1)) (fun _ ↦ (R : ℤ) + 1)) 1 x :=
    fun x hx ↦ isInnerIn_Icc_of_abs_le (hR x hx)
  obtain ⟨B', hB'⟩ : ∃ B' : Finset (Fin (n + 1) → ℤ),
      B' = Finset.Icc (fun _ ↦ -((R : ℤ) + 1)) (fun _ ↦ (R : ℤ) + 1) := ⟨_, rfl⟩
  rw [← hB'] at hin
  have hBB' : B ⊆ B' := fun x hx ↦ (hin x (Finset.mem_union_left _ hx)).mem
  have hΛin : ∀ b ∈ (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)),
      IsInnerIn B' 1 b.site :=
    fun b hb ↦ hin _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
  let _ : LinearOrder (BoxSpinor B' s) := LinearOrder.lift' _ BoxSpinor.incl_injective
  refine (hΛP B' hBB').elim fun y hy ↦ ?_
  have hyB := hy.1
  have hread := hy.2
  refine (exists_boxSelected_basis γ w ρ M hΛin hyB).elim fun m h ↦ h.elim fun k h ↦
    h.elim fun S h ↦ h.elim fun a h ↦ ?_
  have hk := h.1
  have hc := h.2.2.1
  have hT := h.2.2.2
  have hfin : ∀ u, (Function.support (k u)).Finite := fun u ↦
    (Finset.finite_toSet Λ).subset fun b hb ↦ by
      by_contra h
      exact hb (hk u b h)
  have hk' : ∀ u, ∀ b ∈ (Finsupp.ofSupportFinite (k u) (hfin u)).support,
      IsInnerIn B' 1 b.site := fun u b hb ↦ hΛin b (by
    by_contra h
    exact (Finsupp.mem_support_iff.1 hb) (by rw [Finsupp.ofSupportFinite_coe]; exact hk u b h))
  refine ⟨B', m, a, fun u ↦ Finsupp.ofSupportFinite (k u) (hfin u),
    fun u ↦ (S u).map ⟨boxCoverGen, boxCoverGen_injective⟩, hBB', fun u l ↦ ?_,
    fun u c hc ↦ (hk' u c hc).mem, fun u g hg ↦ ?_, ?_⟩
  · rw [pairing_smul_left, pairing_coboundary_eq_chargePairing_of_codiff (hk' u)
      (fun v ↦ by rw [Finsupp.ofSupportFinite_coe]; exact hc u v) l]
  · obtain ⟨q', -, rfl⟩ := Finset.mem_map.1 hg
    exact (ofLex q').1.1.1.2
  intro X _ _ _ _ p τ hp hr Φ hΦm hΦb
  have hsum := sum_linkChar_smul_map_boxGen_eq_coverQuot (fun _ _ ↦ Iff.rfl) p hp hrq
    (fun u ↦ Finsupp.ofSupportFinite (k u) (hfin u)) (fun u b hb ↦ (hk' u b hb).mem) S a
  simp only [Finsupp.ofSupportFinite_coe] at hsum
  refine (congrArg (chamberFunctional p γ w ρ M τ r) (funext fun c ↦
    congrArg (Φ (fieldStrength _ r 1 c) • ·) (hread X p hp c))).trans
      ((hT X p τ hp hr Φ hΦm hΦb).trans (congrArg (chamberFunctional p γ w ρ M τ r)
        (funext fun c ↦ congrArg (Φ (fieldStrength _ r 1 c) • ·) (hsum c))))

omit [DecidableEq s] [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- **A torus curvature character on the image of finitely many plaquettes, at the lift of
`liftRead`**: if the torus reading is injective on the plaquettes of `B₀` and `β` lives on their
image, `φ_β(F) = e^{i ∑_{σ ∈ B₀} β(p σ) (dÂ)_σ}` (`isLiftOn_epsilon`). -/
theorem char_fieldStrength_eq_exp_sum {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
    {r : ℝ} {B₀ : Finset (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2)}
    (hB₀ : Set.InjOn (RandomField.torusCell p 2)
      (B₀ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2)))
    {β : CubicalCell X (Fin (n + 1)) 2 →₀ ℝ}
    (hβ : (β.support : Set (CubicalCell X (Fin (n + 1)) 2)) ⊆
      RandomField.torusCell p 2 '' (B₀ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2)))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    char β (fieldStrength _ r 1 c) = Complex.exp ((∑ σ ∈ B₀,
      β (RandomField.torusCell p 2 σ) * coboundary (fun i ↦ Pi.single i 1) 1
        (Classical.epsilon (IsLiftOn p c Set.univ Set.univ)) σ : ℝ) * Complex.I) := by
  classical
  have key : pairing β (fieldStrength _ r 1 c) = ∑ σ ∈ B₀, β (RandomField.torusCell p 2 σ) *
      coboundary (fun i ↦ Pi.single i 1) 1 (Classical.epsilon (IsLiftOn p c Set.univ Set.univ))
        σ := by
    have hF : ∀ σ ∈ B₀, β (RandomField.torusCell p 2 σ) * coboundary (fun i ↦ Pi.single i 1) 1
        (Classical.epsilon (IsLiftOn p c Set.univ Set.univ)) σ =
          β (RandomField.torusCell p 2 σ) * fieldStrength _ r 1 c (RandomField.torusCell p 2 σ) :=
      fun σ _ ↦ congrArg _ ((isLiftOn_epsilon p c).2 σ (Set.mem_univ σ))
    rw [pairing_apply, Finset.sum_congr rfl hF]
    refine (Finset.sum_subset (fun σ' hσ' ↦ ?_) fun σ' _ hσ' ↦ ?_).trans
      (Finset.sum_image (f := fun σ' ↦ β σ' * fieldStrength _ r 1 c σ') hB₀)
    · obtain ⟨σ, hσ, rfl⟩ := hβ (Finset.mem_coe.2 hσ')
      exact Finset.mem_image_of_mem _ hσ
    · rw [Finsupp.notMem_support_iff.1 hσ', zero_mul]
  rw [char_apply, key]

omit [DecidableEq s] in
/-- **A presentation equal to `1` on the fields of a polynomial reads it unsigned**. -/
theorem coverTwist_sum_smul_char_smul_basis {X : Type*} [AddCommGroup X] [Fintype X]
    (p : (Fin (n + 1) → ℤ) →+ X) {bD : (Fin (n + 1) → ℤ) → Circle}
    {B' : Finset (Fin (n + 1) → ℤ)} (hbD : ∀ v ∈ B', bD v = 1) {N : ℕ} (bP : Fin N → ℂ)
    (δ : Fin N → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℝ)
    (Ψ : Fin N → Finset (CoverGen n s)) (hΨ : ∀ u, ∀ g ∈ Ψ u, (ofLex g).1.1.1 ∈ B')
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    coverTwist p bD (∑ u, bP u • (char (δ u) Â • (Finsupp.basisSingleOne :
      Module.Basis (CoverGen n s) ℂ (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψ u))) =
      coverQuot p (∑ u, bP u • (char (δ u) Â • (Finsupp.basisSingleOne :
        Module.Basis (CoverGen n s) ℂ (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψ u))) := by
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [coverTwist_basis_eq_coverQuot p fun g hg ↦ hbD _ (hΨ u g hg)]

omit [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The numerator of the a priori bound of a box integrand in a covering presentation**: on a
torus where the box integrand `P` has the functional of the polynomial `G` (unsigned reading)
against every bounded measurable bosonic factor, a presentation trivial on the fields of `G`
(`coverTwist_b G = coverQuot G`), a curvature character `φ_β` on the image of plaquettes `B₀` on
which the torus is injective and a bounded continuous `Φ₀`:
`Z[(Φ₀ φ_β)(F) P] = Z[Φ₀(F) coverTwist_b(e^{i⟨β, dÂ⟩} G)]` (`char_fieldStrength_eq_exp_sum`). -/
theorem chamberFunctional_mul_char_smul_boxIntegrand_eq {X : Type} [AddCommGroup X] [Fintype X]
    [DecidableEq X] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
    (p : (Fin (n + 1) → ℤ) →+ X) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}
    {P : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (hT : ∀ Φ : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ,
      Measurable (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
        Φ (fieldStrength _ r 1 c)) →
      (∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
        ‖Φ (fieldStrength _ r 1 c)‖ ≤ C) →
      chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
          boxIntegrand p P c) =
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
          coverQuot p (liftRead p G c)))
    {bD : (Fin (n + 1) → ℤ) → Circle} (hG : ∀ Â, coverTwist p bD (G Â) = coverQuot p (G Â))
    {B₀ : Finset (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2)}
    (hB₀ : Set.InjOn (RandomField.torusCell p 2)
      (B₀ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2)))
    {β : CubicalCell X (Fin (n + 1)) 2 →₀ ℝ}
    (hβ : (β.support : Set (CubicalCell X (Fin (n + 1)) 2)) ⊆
      RandomField.torusCell p 2 '' (B₀ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2)))
    (Φ₀ : BoundedContinuousFunction (CubicalCell X (Fin (n + 1)) 2 → ℝ) ℂ) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ (Φ₀ * char β : BoundedContinuousFunction
        (CubicalCell X (Fin (n + 1)) 2 → ℝ) ℂ) (fieldStrength _ r 1 c) • boxIntegrand p P c) =
      chamberFunctional p γ w ρ M τ r (fun c ↦ Φ₀ (fieldStrength _ r 1 c) •
        coverTwist p bD (liftRead p (fun Â ↦ Complex.exp ((∑ σ ∈ B₀,
          β (RandomField.torusCell p 2 σ) * coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) *
            Complex.I) • G Â) c)) := by
  rewrite [hT (⇑(Φ₀ * char β)) ((Φ₀ * char β).continuous.measurable.comp measurable_fieldStrength)
    ⟨‖Φ₀ * char β‖, fun c ↦ BoundedContinuousFunction.norm_coe_le_norm _ _⟩]
  refine congrArg (chamberFunctional p γ w ρ M τ r) (funext fun c ↦ ?_)
  simp only [liftRead]
  rw [map_smul, hG, BoundedContinuousFunction.coe_mul, Pi.mul_apply, mul_smul,
    char_fieldStrength_eq_exp_sum p hB₀ hβ c]

end BoxPolynomial

/-! ### The normal form on the diagonal tori `D_i` -/

section Diagonal

open Matrix

/-- **`D(k', 2k', 2k')` is injective on a set of sites at mutual distance `< k'`**: the
periods have a coordinate of modulus `≥ k'` (`mem_diagTorus`). -/
theorem injOn_mk_diagTorus {k' : ℕ} {B : Set (Fin 3 → ℤ)}
    (hB : ∀ x ∈ B, ∀ y ∈ B, ∀ i, |x i - y i| < k') :
    Set.InjOn (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
      B := by
  intro x hx y hy h
  have hm := (mem_diagTorus.1 ((QuotientAddGroup.eq).1 h))
  have h0 := hB x hx y hy 0
  have h1 := hB x hx y hy 1
  have h2 := hB x hx y hy 2
  simp only [Pi.add_apply, Pi.neg_apply] at hm
  push_cast at hm
  have e2 : -x 2 + y 2 = 0 := Int.eq_zero_of_abs_lt_dvd hm.2.2 (by
    rw [abs_lt] at h2 ⊢; constructor <;> linarith [h2.1, h2.2])
  have e0 : -x 0 + y 0 - (-x 1 + y 1) = 0 := Int.eq_zero_of_abs_lt_dvd hm.1 (by
    rw [abs_lt] at h0 h1 ⊢; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2])
  have e1 : -x 0 + y 0 + (-x 1 + y 1) = 0 := Int.eq_zero_of_abs_lt_dvd hm.2.1 (by
    rw [abs_lt] at h0 h1 ⊢; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2])
  funext i
  fin_cases i <;> simp <;> omega

open Classical in
/-- **[QED3, eq:diag-polynomial-normal-form] on the diagonal tori** (QED3.tex 31a47c5:3720–3754,
"on every sufficiently large torus and with every bounded bosonic factor"): for the chamber Dirac
data of `μ_i^t` (`γ_μ = σ_μ ⊕ -σ_μ`, `w ≠ 0`, `ρ² ≠ 1`, `r q = 2π`, `q > 0`), every
`P = ∑_{u ∈ I} b_u e^{i⟨δ_u, Â⟩} Ψ_u ∈ 𝒫` and every coordinate link plane `c = {x_ν = t₀ + ½}`,
there are finitely many `b_k`, curvature exponents `β_k` and `Y_k = e^{iq⟨j_k, Â⟩} Ψ_k ∈ 𝒫₁(c)`
with integer exponents (`exists_polynomial_normalForm`) such that, for every side sequence
`nᵢ → ∞`, for all large `i`, on `D_i = D(k', 2k', 2k')`, `nᵢ = 2k'`, for every presentation
`(τ, b)` of the background and every bounded measurable bosonic factor `Φ(F)`,
`Z_{D_i}[Φ P] = ∑_k b_k Z_{D_i}[Φ φ_{β_k} Y_k]`: `D_i` is injective on the box of the normal form
once `k'` exceeds its diameter (`injOn_mk_diagTorus`). -/
theorem diag_polynomial_normalForm
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] (w : Fin 4 → ℝ)
    (hw : ∀ i, w i ≠ 0) (ρ : ℝ) (hρ : ρ ^ 2 ≠ 1) (M : ℝ) {q r : ℝ} (hq : 0 < q)
    (hrq : r * q = 2 * Real.pi) {κ : Type*} (I : Finset κ) (bP : κ → ℂ)
    (δ : κ → CubicalCell (Fin 3 → ℤ) (Fin 3) 1 →₀ ℝ) (Ψs : κ → Finset (CoverGen 2 (Fin 2 ⊕ Fin 2)))
    (hgi : ∀ u ∈ I, ∀ l : CubicalCell (Fin 3 → ℤ) (Fin 3) 0 → ℝ,
      pairing (δ u) (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l (Ψs u))
    (ν : Fin 3) (t₀ : ℤ) :
    ∃ (N : ℕ) (bY : Fin N → ℂ) (β : Fin N → CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)
      (j : Fin N → CubicalCell (Fin 3 → ℤ) (Fin 3) 1 →₀ ℤ)
      (Ψ : Fin N → Finset (CoverGen 2 (Fin 2 ⊕ Fin 2))),
      (∀ k l, pairing (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j k))
        (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l (Ψ k)) ∧
      (∀ k, ∀ c ∈ (j k).support, ∃ (x : Fin 3 → ℤ) (μ : Fin 3),
        c = linkEquiv (x, μ) ∧ ((x ν = t₀ ∨ x ν = t₀ + 1) ∧ μ ≠ ν ∨ x ν = t₀ ∧ μ = ν)) ∧
      (∀ k, ∀ g ∈ Ψ k, ∃ (x : Fin 3 → ℤ) (r' : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2)
        (e : Fin 2), x ν = t₀ ∧ r'.left ν = 1 ∧ r'.right 0 = ν ∧
          (g = toLex (((x, r'), α), e) ∨
            g = toLex ((chamberNeighbor (AddMonoidHom.id _) (x, r') (Fin.last 3), α), e))) ∧
      ∀ {n : ℕ → ℕ}, Filter.Tendsto n Filter.atTop Filter.atTop →
      ∀ᶠ i in Filter.atTop, ∀ k' : ℕ, n i = 2 * k' →
      ∀ [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
        [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
        (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) (Fin 3) 1 → Circle) (bD : (Fin 3 → ℤ) → Circle),
        (∀ y μ, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) y, μ)) = (bD y)⁻¹ * bD (y + Pi.single μ 1)) →
        ∀ Φ : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) (Fin 3) 2 → ℝ) → ℂ,
          Measurable (fun c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' : ℤ)
            ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) (Pi.single μ 1)) r 1 ↦
              Φ (fieldStrength _ r 1 c)) →
          (∃ C, ∀ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' : ℤ)
            ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
              ‖Φ (fieldStrength _ r 1 c)‖ ≤ C) →
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ Φ (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk'
              (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD
                (liftRead (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
                  ((2 * k' : ℕ) : ℤ))) (fun Â ↦ ∑ u ∈ I, bP u • (char (δ u) Â •
                    (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
                      (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs u))) c)) =
            ∑ k, bY k * chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
              ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk'
                (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD
                  (liftRead (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
                    ((2 * k' : ℕ) : ℤ))) (fun Â ↦
                      char (β k) (coboundary (fun i ↦ Pi.single i 1) 1 Â) •
                        (char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j k)) Â •
                          (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
                            (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψ k))) c)) := by
  obtain ⟨B, N, bY, β, j, Ψ, h1, h2, h3, -, -, -, hT⟩ := exists_polynomial_normalForm
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hw hρ hq hrq I bP δ Ψs hgi ν t₀
  obtain ⟨R, hR⟩ := exists_natAbs_le B
  refine ⟨N, bY, β, j, Ψ, h1, h2, h3, fun {n} hn ↦ ?_⟩
  filter_upwards [hn.eventually (Filter.eventually_ge_atTop (2 * (2 * R + 1)))] with i hi
  intro k' hk' _ _ τ bD hτ Φ hΦm hΦb
  refine hT _ _ (injOn_mk_diagTorus fun x hx y hy l ↦ ?_) τ bD hτ Φ hΦm hΦb
  have hxl := hR x hx l
  have hyl := hR y hy l
  rw [abs_lt]
  constructor <;> omega

end Diagonal

/-! ### The two-layer polynomials as primed insertions and their coordinate bounds -/

section TwoLayerBound

open Matrix LatticeGauge

/-- **`X ↦ G_X` is linear on `𝔚(S, Λ)`** (`weylInsertion_add`, `weylInsertion_smul`): for
finitely many `X_a ∈ 𝔚(S, Λ)` and every heat parameter `t > 0`,
`G_{∑_a c_a X_a} = ∑_a c_a G_{X_a}`. -/
theorem weylInsertion_sum_smul {J S : Type*} [Fintype J] [Fintype S] [DecidableEq S]
    [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] (w : Fin 4 → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3)) (L : S → (Fin 2 → ℤ) × Fin 2) {t : ℝ}
    (ht : 0 < t) {κ : Type*} (T : Finset κ) (c : κ → ℂ)
    {X : κ → Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hX : ∀ a ∈ T, X a ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge
      fun σ ↦ linkEquiv (L σ)) :
    weylInsertion w ρ q t₀ yJ rJ L t (∑ a ∈ T, c a • X a) =
      ∑ a ∈ T, c a • weylInsertion w ρ q t₀ yJ rJ L t (X a) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h := weylInsertion_smul w ρ q t₀ yJ rJ L ht (zero_mem (localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge
      fun σ ↦ linkEquiv (L σ))) 0
    simpa using h
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, weylInsertion_add w ρ q t₀ yJ rJ L ht
      (SMulMemClass.smul_mem _ (hX a (Finset.mem_insert_self a T)))
      (sum_mem fun b hb ↦ SMulMemClass.smul_mem _ (hX b (Finset.mem_insert_of_mem hb))),
      weylInsertion_smul w ρ q t₀ yJ rJ L ht (hX a (Finset.mem_insert_self a T)),
      ih fun b hb ↦ hX b (Finset.mem_insert_of_mem hb)]

open Classical in
/-- **[QED3, eq:diag-two-layer-approximation], first identity `Y = G'_{X'_Y}`, at a crossing
placement** (QED3.tex 31a47c5:3433–3448, 3463–3498, 3517–3523): at the source crossing placement of
`diag_two_layer_matrix` (sites `(t₀, y_j; r_j)` with crossing labels, distinct, links `L σ` with
`L` injective), every polynomial `Y = ∑_{a ∈ I} b_a e^{i⟨δ_a, Â⟩} Ψ_a` with `d*δ_a = q 𝔮(Ψ_a)`
(pairing form), `δ_a` on the lower and upper copies of the links `L σ` and the temporal links at
`t₀`, and the fields of `Ψ_a` at the two ends of the bonds of the placement, is the primed insertion
`G'_{X'_Y}` (heat parameter `1/8`) of `X'_Y = ∑_a b_a X_{1/8}(δ₀ a, δ₁ a, Υ_a) ∈ 𝔚(S, Λ)`, `Υ_a`
the matrix of eq:diag-two-layer-matrix: `diag_two_layer_matrix` (grade `δ₀ a + δ₁ a`,
`diag_two_layer_matrix_mem_gaugeGrading`), `Y_a = G[k^0_a]` (`diag_two_layer_is_insertion`)
`= G'_{X_{1/8}}` (`weylInsertion_twoLayerOp_self`), and the linearity `weylInsertion_sum_smul`.
The source asks `0 < ρ < 1`; `|ρ| < 1` suffices. -/
theorem exists_weylInsertion_eq_twoLayer
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {J S : Type*}
    [Fintype J] [Fintype S] [DecidableEq S] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] {q : ℝ}
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (t₀ : ℤ) (yJ : J → Fin 2 → ℤ)
    (rJ : J → SignedPerm (Fin 3)) (L : S → (Fin 2 → ℤ) × Fin 2) (hl : ∀ j, (rJ j).left 0 = 1)
    (hr : ∀ j, (rJ j).right⁻¹ 0 = 0) (hJ : Function.Injective fun j ↦ (yJ j, rJ j))
    (hL : Function.Injective L) {κ : Type*} (I : Finset κ) (bY : κ → ℂ)
    (δ : κ → CubicalCell (Fin 3 → ℤ) (Fin 3) 1 →₀ ℝ)
    (Ψs : κ → Finset (CoverGen 2 (Fin 2 ⊕ Fin 2)))
    (hgi : ∀ a ∈ I, ∀ l : CubicalCell (Fin 3 → ℤ) (Fin 3) 0 → ℝ,
      pairing (δ a) (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l (Ψs a))
    (hδ : ∀ a ∈ I, ∀ b ∈ (δ a).support,
      (∃ σ, b = linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)) ∨
      (∃ σ, b = linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)) ∨
        ∃ y, b = linkEquiv (Fin.cons t₀ y, 0))
    (hΨ : ∀ a ∈ I, ∀ g ∈ Ψs a, ∃ j α e, g = toLex (((Fin.cons t₀ (yJ j), rJ j), α), e) ∨
      g = toLex ((chamberNeighbor (AddMonoidHom.id _) (Fin.cons t₀ (yJ j), rJ j)
        (Fin.last 3), α), e)) :
    ∃ X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S)),
      X ∈ localWeylAlgebra 0 q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1))
        ExteriorAlgebra.modeCharge (fun σ ↦ linkEquiv (L σ)) ∧
      (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ ∑ a ∈ I, bY a •
        (RandomField.char (δ a) Â • (Finsupp.basisSingleOne : Module.Basis
          (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra
            (Ψs a))) = weylInsertion w ρ q t₀ yJ rJ L (1 / 8) X := by
  have hterm : ∀ a ∈ I, ∃ X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S)),
      X ∈ localWeylAlgebra 0 q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1))
        ExteriorAlgebra.modeCharge (fun σ ↦ linkEquiv (L σ)) ∧
      (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ RandomField.char (δ a) Â •
        (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
          (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs a)) =
        weylInsertion w ρ q t₀ yJ rJ L (1 / 8) X := by
    intro a ha
    have hΨa : (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
        (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs a) ∈ Algebra.adjoin ℂ
          (ι ℂ '' {v | ∃ j α e,
            v = Finsupp.single (toLex (((Fin.cons t₀ (yJ j), rJ j), α), e) :
              CoverGen 2 (Fin 2 ⊕ Fin 2)) (1 : ℂ) ∨
            v = Finsupp.single (toLex ((chamberNeighbor (AddMonoidHom.id _)
              (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α), e) : CoverGen 2 (Fin 2 ⊕ Fin 2))
                (1 : ℂ)}) :=
      basis_exteriorAlgebra_mem_adjoin _ fun g hg ↦ by
        obtain ⟨j, α, e, hge⟩ := hΨ a ha g hg
        exact ⟨j, α, e, by rcases hge with rfl | rfl <;> simp⟩
    refine (diag_two_layer_matrix t₀ yJ rJ hl hr hJ (hw (Fin.last 3)) hρ hΨa).exists.elim
      fun Υ hΥ ↦ ?_
    have hgr := diag_two_layer_matrix_mem_gaugeGrading t₀ yJ rJ hl hr hJ (hw (Fin.last 3)) hρ q
      L (fun l ↦ (pairing_coboundary_twoLayer_const t₀ hL (hδ a ha) l).symm.trans
        (hgi a ha _)) hΥ
    refine ⟨_, twoLayerOp_mem_localWeylAlgebra q yJ L hgr (1 / 8) (by norm_num),
      funext fun Â ↦ ?_⟩
    rw [RandomField.char_apply, pairing_eq_twoLayer t₀ hL (hδ a ha) Â,
      diag_two_layer_is_insertion t₀ yJ rJ hl hr w ρ q L
        (WithLp.toLp 2 fun σ ↦ δ a (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)))
        (WithLp.toLp 2 fun σ ↦ δ a (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)))
        ((δ a).comapDomain _ (injective_linkEquiv_cons_zero t₀).injOn)
        (fun l ↦ (pairing_coboundary_twoLayer_lower t₀ hL (hδ a ha) l).symm.trans
          (hgi a ha _)) hΥ Â]
    exact congrFun (weylInsertion_twoLayerOp_self w ρ q t₀ yJ rJ L
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) _ _ Υ).symm Â
  choose! X hXm hXe using hterm
  refine ⟨∑ a ∈ I, bY a • X a, sum_mem fun a ha ↦ SMulMemClass.smul_mem _ (hXm a ha), ?_⟩
  rw [weylInsertion_sum_smul w ρ q t₀ yJ rJ L (by norm_num) I bY hXm]
  funext Â
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Pi.smul_apply, ← hXe a ha]

open Classical in
/-- **[QED3, eq:diag-two-layer-approximation], first identity `Y = G'_{X'_Y}`, at the time link
planes** (QED3.tex 31a47c5:3433–3448, 3463–3498, 3517–3523): every polynomial
`Y = ∑_{a ∈ I} b_a e^{i⟨δ_a, Â⟩} Ψ_a ∈ 𝒫₁(t₀ + ½)` (the hypotheses of
`diag_two_layer_principle_time`: `d*δ_a = q 𝔮(Ψ_a)` in pairing form, `δ_a` on the lower spatial,
upper spatial and temporal links of the two layers, the fields of `Ψ_a` at the two ends of bonds
crossing `t₀ + ½`) is the primed insertion `G'_{X'_Y}` (heat parameter `1/8`) of a local operator
`X'_Y ∈ 𝔚(S, Λ)` of a support type `(J, S)`, at the source crossing placement: a Weyl insertion
of norm `C = ‖X'_Y‖` with a cube `B♯ = cube z R` (`IsWeylInsertion`). Route = the print: the
placement of `diag_two_layer_principle_time`, the matrices `Υ_a` (eq:diag-two-layer-matrix,
`diag_two_layer_matrix`) of grade `δ₀ a + δ₁ a`, `Y_a = G[k^0_a]`
(eq:diag-two-layer-is-insertion) `= G'_{X_{1/8}(δ₀ a, δ₁ a, Υ_a)}`
(`weylInsertion_twoLayerOp_self`), and `X'_Y = ∑_a b_a X_{1/8}(δ₀ a, δ₁ a, Υ_a)`
(`weylInsertion_sum_smul`). The source asks `0 < ρ < 1`; `|ρ| < 1` suffices. -/
theorem exists_isWeylInsertion_twoLayer_time
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {q : ℝ}
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (t₀ : ℤ) {κ : Type}
    (I : Finset κ) (bY : κ → ℂ) (δ : κ → CubicalCell (Fin 3 → ℤ) (Fin 3) 1 →₀ ℝ)
    (Ψs : κ → Finset (CoverGen 2 (Fin 2 ⊕ Fin 2)))
    (hgi : ∀ a ∈ I, ∀ l : CubicalCell (Fin 3 → ℤ) (Fin 3) 0 → ℝ,
      pairing (δ a) (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l (Ψs a))
    (hδS : ∀ a ∈ I, ∀ b ∈ (δ a).support,
      (∃ (y : Fin 2 → ℤ) (μ : Fin 2), b = linkEquiv (Fin.cons t₀ y, μ.succ)) ∨
      (∃ (y : Fin 2 → ℤ) (μ : Fin 2), b = linkEquiv (Fin.cons (t₀ + 1) y, μ.succ)) ∨
      ∃ y : Fin 2 → ℤ, b = linkEquiv (Fin.cons t₀ y, 0))
    (hΨ : ∀ a ∈ I, ∀ g ∈ Ψs a, ∃ (y : Fin 2 → ℤ) (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2)
      (e : Fin 2), r.left 0 = 1 ∧ r.right⁻¹ 0 = 0 ∧
      (g = toLex (((Fin.cons t₀ y, r), α), e) ∨
        g = toLex ((chamberNeighbor (AddMonoidHom.id _) (Fin.cons t₀ y, r) (Fin.last 3), α),
          e))) :
    ∃ (J S : Type) (_ : Fintype J) (_ : Fintype S) (_ : DecidableEq S)
      (_ : LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))) (_ : Nonempty J) (C : ℝ)
      (z : Fin 3 → ℝ) (R : ℝ), IsWeylInsertion J S q w ρ (1 / 8) C z R
        (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ ∑ a ∈ I, bY a •
          (RandomField.char (δ a) Â • (Finsupp.basisSingleOne : Module.Basis
            (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra
              (Ψs a))) := by
  obtain ⟨Sf, hSf⟩ : ∃ Sf : Finset ((Fin 2 → ℤ) × Fin 2), ∀ a ∈ I, ∀ b ∈ (δ a).support,
      (∀ (y : Fin 2 → ℤ) (μ : Fin 2), b = linkEquiv (Fin.cons t₀ y, μ.succ) → (y, μ) ∈ Sf) ∧
      ∀ (y : Fin 2 → ℤ) (μ : Fin 2), b = linkEquiv (Fin.cons (t₀ + 1) y, μ.succ) → (y, μ) ∈ Sf :=
    ⟨I.biUnion fun a ↦ (δ a).support.preimage _ (injective_linkEquiv_cons_succ t₀).injOn ∪
      (δ a).support.preimage _ (injective_linkEquiv_cons_succ (t₀ + 1)).injOn,
      fun a ha b hb ↦ ⟨fun y μ h ↦ Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_union_left _
        (Finset.mem_preimage.2 (by subst h; exact hb))⟩,
      fun y μ h ↦ Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_union_right _
        (Finset.mem_preimage.2 (by subst h; exact hb))⟩⟩⟩
  obtain ⟨Λ, hΛ0, hΛS, hΛΨ⟩ : ∃ Λ : Finset (Fin 2 → ℤ), (0 : Fin 2 → ℤ) ∈ Λ ∧
      (∀ σ ∈ Sf, σ.1 ∈ Λ ∧ σ.1 + Pi.single σ.2 1 ∈ Λ) ∧
      ∀ a ∈ I, ∀ g ∈ Ψs a, Fin.tail (ofLex g).1.1.1 ∈ Λ :=
    ⟨insert 0 (Sf.image Prod.fst ∪ Sf.image (fun σ ↦ σ.1 + Pi.single σ.2 1) ∪
      I.biUnion fun a ↦ (Ψs a).image fun g ↦ Fin.tail (ofLex g).1.1.1),
      Finset.mem_insert_self _ _,
      fun σ hσ ↦ ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hσ))),
        Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hσ)))⟩,
      fun a ha g hg ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_image_of_mem _ hg⟩))⟩
  obtain ⟨Jf, hJf⟩ : ∃ Jf : Finset ((Fin 2 → ℤ) × SignedPerm (Fin 3)),
      ∀ p, p ∈ Jf ↔ p.1 ∈ Λ ∧ p.2.left 0 = 1 ∧ p.2.right⁻¹ 0 = 0 :=
    ⟨Λ ×ˢ Finset.univ.filter fun r : SignedPerm (Fin 3) ↦ r.left 0 = 1 ∧ r.right⁻¹ 0 = 0,
      fun p ↦ by simp⟩
  obtain ⟨_⟩ : Nonempty (LinearOrder (Jf × Fin 2 × (Fin 2 ⊕ Fin 2))) :=
    ⟨LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective⟩
  have : Nonempty Jf := ⟨⟨(0, 1), (hJf _).2 ⟨hΛ0, rfl, rfl⟩⟩⟩
  have hS : ∀ a ∈ I, ∀ b ∈ (δ a).support,
      (∃ σ : Sf, b = linkEquiv (Fin.cons t₀ (σ : (Fin 2 → ℤ) × Fin 2).1,
        (σ : (Fin 2 → ℤ) × Fin 2).2.succ)) ∨
      (∃ σ : Sf, b = linkEquiv (Fin.cons (t₀ + 1) (σ : (Fin 2 → ℤ) × Fin 2).1,
        (σ : (Fin 2 → ℤ) × Fin 2).2.succ)) ∨
      ∃ y : Fin 2 → ℤ, b = linkEquiv (Fin.cons t₀ y, 0) := fun a ha b hb ↦ by
    rcases hδS a ha b hb with ⟨y, μ, h⟩ | ⟨y, μ, h⟩ | ⟨y, h⟩
    · exact Or.inl ⟨⟨(y, μ), (hSf a ha b hb).1 y μ h⟩, h⟩
    · exact Or.inr (Or.inl ⟨⟨(y, μ), (hSf a ha b hb).2 y μ h⟩, h⟩)
    · exact Or.inr (Or.inr ⟨y, h⟩)
  obtain ⟨yJ, hyJ⟩ : ∃ yJ : Jf → Fin 2 → ℤ, yJ = fun j ↦ j.1.1 := ⟨_, rfl⟩
  obtain ⟨rJ, hrJ⟩ : ∃ rJ : Jf → SignedPerm (Fin 3), rJ = fun j ↦ j.1.2 := ⟨_, rfl⟩
  have hl : ∀ j, (rJ j).left 0 = 1 := fun j ↦ by rw [hrJ]; exact ((hJf _).1 j.2).2.1
  have hr' : ∀ j, (rJ j).right⁻¹ 0 = 0 := fun j ↦ by rw [hrJ]; exact ((hJf _).1 j.2).2.2
  have hJ : Function.Injective fun j ↦ (yJ j, rJ j) := fun j j' h ↦ Subtype.ext (by
    subst hyJ hrJ; exact h)
  have hΛ' : ∀ σ : Sf, (∃ j, yJ j = (σ : (Fin 2 → ℤ) × Fin 2).1) ∧
      ∃ j, yJ j = (σ : (Fin 2 → ℤ) × Fin 2).1 + Pi.single (σ : (Fin 2 → ℤ) × Fin 2).2 1 := by
    subst hyJ
    exact fun σ ↦ ⟨⟨⟨(σ.1.1, 1), (hJf _).2 ⟨(hΛS _ σ.2).1, rfl, rfl⟩⟩, rfl⟩,
      ⟨⟨(σ.1.1 + Pi.single σ.1.2 1, 1), (hJf _).2 ⟨(hΛS _ σ.2).2, rfl, rfl⟩⟩, rfl⟩⟩
  have hΨ' : ∀ a ∈ I, ∀ g ∈ Ψs a, ∃ j α e, g = toLex (((Fin.cons t₀ (yJ j), rJ j), α), e) ∨
      g = toLex ((chamberNeighbor (AddMonoidHom.id _) (Fin.cons t₀ (yJ j), rJ j)
        (Fin.last 3), α), e) := fun a ha g hg ↦ by
    obtain ⟨y, r', α, e, hl', hr'', hge⟩ := hΨ a ha g hg
    have hy : y ∈ Λ := by
      have hm := hΛΨ a ha g hg
      rcases hge with rfl | rfl
      · simpa using hm
      · simp only [ofLex_toLex] at hm
        rwa [chamberNeighbor_last_fst_cons t₀ y hl' hr'', Fin.tail_cons] at hm
    subst hyJ hrJ
    exact ⟨⟨(y, r'), (hJf _).2 ⟨hy, hl', hr''⟩⟩, α, e, hge⟩
  refine (exists_weylInsertion_eq_twoLayer hw hρ t₀ yJ rJ Subtype.val hl hr' hJ
    Subtype.val_injective I bY δ Ψs hgi hS hΨ').elim fun X hX ↦ ?_
  refine ⟨Jf, Sf, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ‖X‖, insBoxSharpCenter t₀ yJ, insBoxSharpRadius t₀ yJ, ?_⟩
  rw [hX.2]
  exact isWeylInsertion_weylInsertion w ρ t₀ yJ rJ hl hr' Subtype.val_injective hJ hΛ'
    (by norm_num) hX.1

open Classical in
/-- **The coordinate bound of the two-layer polynomials** (QED3.tex 31a47c5:3756, "apply the
coordinate bound to each `Y_a`"; :3433–3448, 3517–3523, 3554–3555 with
prop:diag-coordinate-insertions :3111–3115, 3213–3214): let `c = {x_ν = t₀ + ½}` be a coordinate
link plane and `Y = ∑_{a ∈ I} b_a e^{i⟨δ_a, Â⟩} Ψ_a ∈ 𝒫₁(c)` (the hypotheses of
`diag_two_layer_principle`).
Then `Y = π G'_{X'_Y}` is the transport, by a permutation `π` without signs with `π e₀ = e_ν` and
a unitary spin intertwiner `U` of `π`, of the primed insertion `G'_{X'_Y}` of a local operator
`X'_Y ∈ 𝔚(S, Λ)` at a time link plane (`IsWeylInsertion` of norm `C = ‖X'_Y‖` with cube
`B♯ = cube z R`, `exists_isWeylInsertion_twoLayer_time`); hence `Y ∈ 𝒢^{ev}(π B♯)` and `Y`
satisfies eq:diag-coordinate-bound in `π B♯` with `C_Y = 2^{|S|/2} ‖X'_Y‖`
(`IsWeylInsertion.coordinateBound_primed_obsIsometry`). Route = the transport of
`diag_two_layer_principle` (`obsIsometry_inr_sigma_char_smul`, `twoLayer_gauge_inr_inv`,
`twoLayer_support_inr_inv`, `twoLayer_sites_inr_inv`). The source's standing assumptions
`0 < ρ < 1` are used as `|ρ| < 1`. Witness: the hypotheses are those of
`diag_two_layer_principle`, discharged jointly in `diagTwoLayerPolynomialWitness`. -/
theorem twoLayer_coordinateBound
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {q r : ℝ}
    (hq : 0 < q) (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ}
    (hρ : |ρ| < 1) (M : ℝ) (ν : Fin 3) (t₀ : ℤ) {κ : Type} (I : Finset κ) (bY : κ → ℂ)
    (δ : κ → CubicalCell (Fin 3 → ℤ) (Fin 3) 1 →₀ ℝ)
    (Ψs : κ → Finset (CoverGen 2 (Fin 2 ⊕ Fin 2)))
    (hgi : ∀ a ∈ I, ∀ l : CubicalCell (Fin 3 → ℤ) (Fin 3) 0 → ℝ,
      pairing (δ a) (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l (Ψs a))
    (hδS : ∀ a ∈ I, ∀ b ∈ (δ a).support, ∃ (x : Fin 3 → ℤ) (μ : Fin 3), b = linkEquiv (x, μ) ∧
      ((x ν = t₀ ∨ x ν = t₀ + 1) ∧ μ ≠ ν ∨ x ν = t₀ ∧ μ = ν))
    (hΨ : ∀ a ∈ I, ∀ g ∈ Ψs a, ∃ (x : Fin 3 → ℤ) (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2)
      (e : Fin 2), x ν = t₀ ∧ r.left ν = 1 ∧ r.right 0 = ν ∧ (g = toLex (((x, r), α), e) ∨
        g = toLex ((chamberNeighbor (AddMonoidHom.id _) (x, r) (Fin.last 3), α), e))) :
    ∃ (J S : Type) (_ : Fintype J) (_ : Fintype S) (_ : DecidableEq S)
      (_ : LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))) (_ : Nonempty J) (C : ℝ)
      (z : Fin 3 → ℝ) (R : ℝ) (G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
        ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) (π : SignedPerm (Fin 3))
      (U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ),
      IsWeylInsertion J S q w ρ (1 / 8) C z R G ∧ π.left = 1 ∧ π.right 0 = ν ∧ U * Uᴴ = 1 ∧
      (∀ v, U * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * Uᴴ =
        spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (π • v)) ∧
      (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ ∑ a ∈ I, bY a •
        (RandomField.char (δ a) Â • (Finsupp.basisSingleOne : Module.Basis
          (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra
            (Ψs a))) = obsIsometry (SemidirectProduct.inr π) U Uᴴ G ∧
      (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ ∑ a ∈ I, bY a •
        (RandomField.char (δ a) Â • (Finsupp.basisSingleOne : Module.Basis
          (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra
            (Ψs a))) ∈ boxObsEven (Fin 2 ⊕ Fin 2) r (π • z) R ∧
      CoordinateBound r w ρ M (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ ∑ a ∈ I, bY a •
        (RandomField.char (δ a) Â • (Finsupp.basisSingleOne : Module.Basis
          (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra
            (Ψs a))) (π • z) R ((2 : ℝ) ^ ((Fintype.card S : ℝ) / 2) * C) := by
  have hr : 0 < r := by
    have h2π : 0 < r * q := by rw [hrq]; positivity
    exact pos_of_mul_pos_left h2π hq.le
  obtain ⟨π, hπl, hπr⟩ : ∃ π : SignedPerm (Fin 3), π.left = 1 ∧ π.right 0 = ν :=
    ⟨SemidirectProduct.inr (Equiv.swap 0 ν), rfl, Equiv.swap_apply_left 0 ν⟩
  obtain ⟨U, hUU, hU⟩ := exists_spinIntertwiner_unitary_pauli π
  obtain ⟨J, S, _, _, _, _, _, C, z, R, hG⟩ := exists_isWeylInsertion_twoLayer_time hw hρ t₀
    (I.sigma fun a ↦ ((Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
      (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra.repr (ExteriorAlgebra.map
        (coverIsometry (SemidirectProduct.inr π⁻¹) Uᴴ U)
        ((Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
          (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs a)))).support)
    (fun x ↦ bY x.1 * (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
      (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra.repr (ExteriorAlgebra.map
        (coverIsometry (SemidirectProduct.inr π⁻¹) Uᴴ U)
        ((Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
          (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs x.1))) x.2)
    (fun x ↦ Finsupp.equivMapDomain (cellEquiv (SemidirectProduct.inr π⁻¹) 1) (δ x.1))
    (fun x ↦ x.2)
    (fun x hx l ↦ twoLayer_gauge_inr_inv hπl Uᴴ U (hgi x.1 (Finset.mem_sigma.1 hx).1)
      (by rw [coverCoeff_eq_repr]; exact Finsupp.mem_support_iff.1 (Finset.mem_sigma.1 hx).2) l)
    (fun x hx b hb ↦ twoLayer_support_inr_inv hπl hπr (hδS x.1 (Finset.mem_sigma.1 hx).1) hb)
    (fun x hx ↦ twoLayer_sites_inr_inv hπl hπr Uᴴ U (hΨ x.1 (Finset.mem_sigma.1 hx).1)
      (by rw [coverCoeff_eq_repr]; exact Finsupp.mem_support_iff.1 (Finset.mem_sigma.1 hx).2))
  have hY := obsIsometry_inr_sigma_char_smul hπl hUU I bY δ Ψs
  refine ⟨J, S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, C, z,
    R, _, π, U, hG, hπl, hπr, hUU, hU, hY.symm, ?_, ?_⟩
  · rw [← hY]
    exact obsIsometry_inr_mem_boxObsEven (hG.mem_boxObsEven hq hrq (by norm_num)) π U Uᴴ
  · rw [← hY]
    exact hG.coordinateBound_primed_obsIsometry hq hr hrq (hw 0).le (hw 3).le hρ.le M π hUU hU

open Classical in
/-- **The coordinate bound of a term of the normal form** (QED3.tex 31a47c5:3756, "apply the
coordinate bound to each `Y_a`"): a monomial `Y = e^{iq⟨j, Â⟩} Ψ ∈ 𝒫₁(c)` with an integer
exponent `q j` in the format of `diag_polynomial_normalForm` (`d*(q j) = q 𝔮(Ψ)`, `j` on the links
of the planes `x_ν = t₀`, `t₀ + 1` and between them, the fields of `Ψ` at the two ends of the
bonds crossing `x_ν = t₀ + ½`) is an even local integrand of a cube with a coordinate bound there
(`twoLayer_coordinateBound` at the one-term polynomial; the proof takes the cube `π B♯` and the
constant `2^{|S|/2} ‖X'_Y‖`). -/
theorem twoLayer_coordinateBound_monomial
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {q r : ℝ}
    (hq : 0 < q) (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ}
    (hρ : |ρ| < 1) (M : ℝ) (ν : Fin 3) (t₀ : ℤ)
    (j : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 →₀ ℤ) (Ψ : Finset (CoverGen 2 (Fin 2 ⊕ Fin 2)))
    (hgi : ∀ l : CubicalCell (Fin 3 → ℤ) (Fin 3) 0 → ℝ,
      pairing (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j)
        (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l Ψ)
    (hj : ∀ c ∈ j.support, ∃ (x : Fin 3 → ℤ) (μ : Fin 3), c = linkEquiv (x, μ) ∧
      ((x ν = t₀ ∨ x ν = t₀ + 1) ∧ μ ≠ ν ∨ x ν = t₀ ∧ μ = ν))
    (hΨ : ∀ g ∈ Ψ, ∃ (x : Fin 3 → ℤ) (r' : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2)
      (e : Fin 2), x ν = t₀ ∧ r'.left ν = 1 ∧ r'.right 0 = ν ∧ (g = toLex (((x, r'), α), e) ∨
        g = toLex ((chamberNeighbor (AddMonoidHom.id _) (x, r') (Fin.last 3), α), e))) :
    ∃ (z : Fin 3 → ℝ) (R C : ℝ),
      (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦
        RandomField.char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j) Â •
          (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
            (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra Ψ) ∈
        boxObsEven (Fin 2 ⊕ Fin 2) r z R ∧
      CoordinateBound r w ρ M (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦
        RandomField.char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j) Â •
          (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
            (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra Ψ) z R C := by
  have key := twoLayer_coordinateBound hq hrq hw hρ M ν t₀ ({()} : Finset Unit) (fun _ ↦ 1)
    (fun _ ↦ q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j) (fun _ ↦ Ψ)
    (fun _ _ ↦ hgi) (fun _ _ b hb ↦ hj b (Finsupp.support_mapRange
      (f := ⇑(Int.castAddHom ℝ)) (hf := map_zero _) (Finsupp.support_smul hb))) (fun _ _ ↦ hΨ)
  have e : (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ ∑ a ∈ ({()} : Finset Unit),
      (fun _ ↦ (1 : ℂ)) a • (RandomField.char ((fun _ ↦ q •
        Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j) a) Â •
          (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
            (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra ((fun _ ↦ Ψ) a))) =
      fun Â ↦ RandomField.char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) j) Â •
        (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
          (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra Ψ :=
    funext fun Â ↦ by simp only [Finset.sum_singleton, one_smul]
  refine key.elim fun J hJ ↦ hJ.elim fun S hS ↦ ?_
  obtain ⟨_, _, _, _, _, C, z, R, G, π, U, -, -, -, -, -, -, hmem, hC⟩ := hS
  rw [e] at hmem hC
  exact ⟨_, _, _, hmem, hC⟩

/-- **`𝒢(B)` grows with the box**: an observable local in `cube y ρ` is local in every larger
cube (locality, support and measurability transfer; the growth bound holds with the exponent
`min ε ¼`, whose coefficient `½ - min ε ¼` is nonnegative, and the sum over the plaquettes of the
larger cube). -/
theorem boxObs_mono {n : ℕ} {s : Type*}
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}
    {y y' : Fin (n + 1) → ℝ} {ρ ρ' : ℝ} (h : cube y ρ ⊆ cube y' ρ') :
    boxObs s r y ρ ≤ boxObs s r y' ρ' := by
  rintro G ⟨hl, hs, hm, hg, C, ε, hC, hε, hb⟩
  have hfin : ∀ (y₀ : Fin (n + 1) → ℝ) (ρ₀ : ℝ), (cellsIn (cube y₀ ρ₀) (1 + 1) :
      Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1))).Finite := fun y₀ ρ₀ ↦ by
    rw [cellsIn_cube_eq_boxCells]
    exact finite_boxCells_coordFrame _ _ _
  refine ⟨fun Â Â' hA ↦ hl Â Â' fun b hb ↦ hA b (cellsIn_mono h 1 hb),
    fun Â Ψ ⟨g, hg', hgB⟩ ↦ hs Â Ψ ⟨g, hg', fun hx ↦ hgB fun z hz ↦ h (hx hz)⟩, hm, hg, C,
    min ε (1 / 4), hC, lt_min hε (by norm_num), fun Â Ψ ↦ ?_⟩
  refine (hb Â Ψ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
  have hS0 : 0 ≤ ∑ᶠ σ ∈ cellsIn (cube y ρ) (1 + 1),
      coboundary (fun i ↦ Pi.single i 1) 1 Â σ ^ 2 :=
    finsum_nonneg fun σ ↦ finsum_nonneg fun _ ↦ sq_nonneg _
  have hSS : ∑ᶠ σ ∈ cellsIn (cube y ρ) (1 + 1), coboundary (fun i ↦ Pi.single i 1) 1 Â σ ^ 2 ≤
      ∑ᶠ σ ∈ cellsIn (cube y' ρ') (1 + 1), coboundary (fun i ↦ Pi.single i 1) 1 Â σ ^ 2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (hfin y ρ),
      finsum_mem_eq_finite_toFinset_sum _ (hfin y' ρ')]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Set.Finite.toFinset_subset_toFinset.2 (cellsIn_mono h _)) fun _ _ _ ↦ sq_nonneg _
  have h1 : 1 / 2 - ε ≤ 1 / 2 - min ε (1 / 4) := by linarith [min_le_left ε (1 / 4)]
  have h2 : 0 ≤ 1 / 2 - min ε (1 / 4) := by linarith [min_le_right ε (1 / 4)]
  exact (mul_le_mul_of_nonneg_right h1 hS0).trans (mul_le_mul_of_nonneg_left hSS h2)

/-- **`𝒢^{ev}(B)` grows with the box** (`boxObs_mono`; evenness is pointwise). -/
theorem boxObsEven_mono {n : ℕ} {s : Type*}
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}
    {y y' : Fin (n + 1) → ℝ} {ρ ρ' : ℝ} (h : cube y ρ ⊆ cube y' ρ') :
    boxObsEven s r y ρ ≤ boxObsEven s r y' ρ' :=
  fun _ hG ↦ ⟨boxObs_mono h hG.1, hG.2⟩

/-- **One cube contains finitely many cubes and cells** (QED3.tex 31a47c5:3767–3768, "all
support boxes in the finite normal form and `B₀` fit in one fixed box"). -/
theorem exists_cube_superset {ι : Type*} [Finite ι] {N : ℕ}
    (z : Fin N → ι → ℝ) (R : Fin N → ℝ) {k : ℕ} (P : Finset (CubicalCell (ι → ℤ) ι k)) :
    ∃ R₀ : ℝ, (∀ a, cube (z a) (R a) ⊆ cube 0 R₀) ∧ ∀ σ ∈ P, cellSet σ ⊆ cube 0 R₀ := by
  obtain ⟨M₁, hM₁⟩ := (Set.finite_range fun p : Fin N × ι ↦ |z p.1 p.2| + R p.1).bddAbove
  obtain ⟨M₂, hM₂⟩ := (Set.finite_range fun p : P × ι ↦
    |((p.1 : CubicalCell (ι → ℤ) ι k).site p.2 : ℝ)| + 1).bddAbove
  refine ⟨max M₁ M₂, fun a x hx i ↦ ?_, fun σ hσ x hx i ↦ ?_⟩
  · have h1 := hM₁ ⟨(a, i), rfl⟩
    have h2 : |x i - z a i| ≤ R a := hx i
    have h3 := abs_sub_abs_le_abs_sub (x i) (z a i)
    change |x i - (0 : ι → ℝ) i| ≤ max M₁ M₂
    rw [Pi.zero_apply, sub_zero]
    linarith [le_max_left M₁ M₂]
  · have h1 := hM₂ ⟨(⟨σ, hσ⟩, i), rfl⟩
    have h2 : |x i| ≤ |(σ.site i : ℝ)| + 1 := by
      by_cases hi : i ∈ (σ.dirs : Finset ι)
      · obtain ⟨l, u⟩ := (hx i).1 hi
        rw [abs_le]
        constructor <;> linarith [neg_abs_le (σ.site i : ℝ), le_abs_self (σ.site i : ℝ)]
      · rw [(hx i).2 hi]
        linarith
    change |x i - (0 : ι → ℝ) i| ≤ max M₁ M₂
    rw [Pi.zero_apply, sub_zero]
    linarith [le_max_right M₁ M₂]

open Classical in
/-- **[QED3, eq:diag-polynomial-apriori]** (QED3.tex 31a47c5:3756–3768: "Apply the coordinate
bound to each `Y_a`, absorb the extra character and use amplification. For any fixed box `B₀`
there are constants `C_P`, `k_P` and a volume threshold with
`sup_{supp β ⊂ B₀} |μ_i^t(φ_β P)| ≤ C_P γ_{t,i}(k_P)`, `t ≥ 0`"): with the standing data of
thm:diag-amplification (`nᵢ → ∞`, `8 ∣ nᵢ` eventually, `𝒟` infinite, the fine width `h > 0` even
with `4h ∣ nᵢ` eventually) and the chamber data (`q > 0`, `r q = 2π`, `w > 0`, `|ρ| < 1`, `M`),
for every `P = ∑_{u ∈ I} b_u e^{i⟨δ_u, Â⟩} Ψ_u ∈ 𝒫` (`d*δ_u = q 𝔮(Ψ_u)` in pairing form,
:3420–3425) and every finite set `B₀` of plaquettes there are `C_P ≥ 0` and one cube
`B = cube z R ⊇ B₀` ("all support boxes in the finite normal form and `B₀` fit in one fixed box;
its radius determines `k_P`", :3767–3768) such that, for every choice `h''`, `k` of
eq:diag-coarse-widths at `R` (`k_P`; one exists, `exists_diagCoarseWidths`), there is a volume
threshold, quantified before the offset `A`, the tilt `O`, the exponent `β`, `t ≥ 0` and the
presentation `(τ, b)` of `D_i`, after which `|μ_i^t(φ_β P)| ≤ C_P γ_{t,i}(k)` for every real `β`
on `B₀` ("the size of `β` does not enter the bound", :3769). Route = the print: the normal form at
the link plane `x₀ = ½` (`diag_polynomial_normalForm`), the coordinate bound of each term
(`twoLayer_coordinateBound_monomial`), box enlargement (`CoordinateBound.mono`,
`boxObsEven_mono`, `exists_cube_superset`) and the reduction
`diag_polynomial_apriori_of_normalForm` (absorb the character, amplification). The proof takes
`C_P = ∑_k |b_k| C_k` with the constants `C_k = 2^{|S_k|/2} ‖X'_{Y_k}‖` of
`twoLayer_coordinateBound` (:3765); the printed formula is not a conjunct of the statement.
Witness: `polynomialAprioriWitness` (the hypotheses hold jointly). -/
theorem diag_polynomial_apriori
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) {q r : ℝ} (hq : 0 < q)
    (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1)
    (M : ℝ) {κ : Type*} (I : Finset κ) (bP : κ → ℂ)
    (δ : κ → CubicalCell (Fin 3 → ℤ) (Fin 3) 1 →₀ ℝ)
    (Ψs : κ → Finset (CoverGen 2 (Fin 2 ⊕ Fin 2)))
    (hgi : ∀ u ∈ I, ∀ l : CubicalCell (Fin 3 → ℤ) (Fin 3) 0 → ℝ,
      pairing (δ u) (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l (Ψs u))
    (B₀ : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))) :
    ∃ (C : ℝ) (z : Fin 3 → ℝ) (R : ℝ), 0 ≤ C ∧ (∀ σ ∈ B₀, cellSet σ ⊆ cube z R) ∧
    ∀ h'' k : ℕ, h ∣ h'' → 2 * R + 6 * h ≤ h'' → 16 * h'' ≤ k * h → h'' ∣ k * h →
      (∀ᶠ i in Filter.atTop, 4 * h'' ∣ n i) → (∀ᶠ i in Filter.atTop, 2 * (k * h) ∣ n i) →
      ∀ᶠ i in Filter.atTop, ∀ k' : ℕ, n i = 2 * k' → ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) →
      Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
        [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
        [Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])]
        (β : CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) → ℝ) (t : ℝ), 0 ≤ t →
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
                    (fun Â ↦ Complex.exp ((∑ σ ∈ B₀, β σ *
                      coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) * Complex.I) •
                      ∑ u ∈ I, bP u • (RandomField.char (δ u) Â •
                        (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
                          (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs u))) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ)))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1)‖ ≤
          C * Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
            (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 * (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
              cubicPressure pauli w ρ M r ![n i, n i, n i])) := by
  have hr : 0 < r := by
    have h2π : 0 < r * q := by rw [hrq]; positivity
    exact pos_of_mul_pos_left h2π hq.le
  have hρ2 : ρ ^ 2 ≠ 1 := ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne
  obtain ⟨N, bY, β, j, Ψ, h1, h2, h3, hT⟩ := diag_polynomial_normalForm w (fun i ↦ (hw i).ne')
    ρ hρ2 M hq hrq I bP δ Ψs hgi 0 0
  choose zk Rk Ck hYk hCk using fun k ↦ twoLayer_coordinateBound_monomial hq hrq hw hρ M 0 0
    (j k) (Ψ k) (h1 k) (h2 k) (h3 k)
  obtain ⟨R₀, hR₀, hP₀⟩ := exists_cube_superset zk Rk
    (B₀ ∪ Finset.univ.biUnion fun k ↦ (β k).support)
  refine ⟨∑ k, ‖bY k‖ * Ck k, 0, R₀, Finset.sum_nonneg fun k _ ↦
    mul_nonneg (norm_nonneg _) (hCk k).1, fun σ hσ ↦ hP₀ σ (Finset.mem_union_left _ hσ), ?_⟩
  intro h'' k hdiv hL h16 hdvd h4'' h2k
  filter_upwards [diag_polynomial_apriori_of_normalForm hn h8 h𝒟 hh heven h4 R₀ h'' k hdiv hL
    h16 hdvd h4'' h2k, hT hn] with i hi hTi
  intro k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh _ _ _ βo t ht τ bD hτ hbD
  exact hi k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ hρ M 0 Finset.univ bY
    (fun k ↦ (β k).support) (fun k ↦ β k) (fun k Â ↦
      RandomField.char (q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j k)) Â •
        (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
          (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψ k)) Ck
    (fun k _ ↦ boxObsEven_mono (hR₀ k) (hYk k)) (fun k _ ↦ (hCk k).mono (hR₀ k))
    (fun k _ σ hσ ↦ hP₀ σ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hσ⟩))) _ B₀
    (fun σ hσ ↦ hP₀ σ (Finset.mem_union_left _ hσ)) βo t ht τ bD hτ hbD
    (fun Φ hΦm hΦb ↦ hTi k' hk' τ bD hτ Φ hΦm hΦb)

open Classical in
/-- **[QED3, eq:diag-polynomial-apriori], uniformly in `0 ≤ t ≤ 1`** (QED3.tex 31a47c5:3961–3965,
"The a priori bound eq:diag-polynomial-apriori makes this `O(t)` uniformly for all large `i` and
`0 ≤ t ≤ 1`: each of the finitely many amplification factors is bounded once `Δ_i ≤ 1`"): with
the data and the constants `C_P`, `B = cube z R` of `diag_polynomial_apriori`, for every choice
`h''`, `k` of eq:diag-coarse-widths at `R` there is a volume threshold after which
`|μ_i^t(φ_β P)| ≤ C_P e^{2|O|₁k³ + h³k³/2}` for all `0 ≤ t ≤ 1`, every tilt `O` and every real `β`
on `B₀` (`Δ_i → 0`, the first clause of `diag_amplification`, gives `Δ_i ≤ 1` for all large `i`).
Witness: `polynomialAprioriWitness`. -/
theorem diag_polynomial_apriori_uniform
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) {q r : ℝ} (hq : 0 < q)
    (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1)
    (M : ℝ) {κ : Type*} (I : Finset κ) (bP : κ → ℂ)
    (δ : κ → CubicalCell (Fin 3 → ℤ) (Fin 3) 1 →₀ ℝ)
    (Ψs : κ → Finset (CoverGen 2 (Fin 2 ⊕ Fin 2)))
    (hgi : ∀ u ∈ I, ∀ l : CubicalCell (Fin 3 → ℤ) (Fin 3) 0 → ℝ,
      pairing (δ u) (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l (Ψs u))
    (B₀ : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))) :
    ∃ (C : ℝ) (z : Fin 3 → ℝ) (R : ℝ), 0 ≤ C ∧ (∀ σ ∈ B₀, cellSet σ ⊆ cube z R) ∧
    ∀ h'' k : ℕ, h ∣ h'' → 2 * R + 6 * h ≤ h'' → 16 * h'' ≤ k * h → h'' ∣ k * h →
      (∀ᶠ i in Filter.atTop, 4 * h'' ∣ n i) → (∀ᶠ i in Filter.atTop, 2 * (k * h) ∣ n i) →
      ∀ᶠ i in Filter.atTop, ∀ k' : ℕ, n i = 2 * k' → ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) →
      Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
        [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
        [Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])]
        (β : CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 →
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
                    (fun Â ↦ Complex.exp ((∑ σ ∈ B₀, β σ *
                      coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) * Complex.I) •
                      ∑ u ∈ I, bP u • (RandomField.char (δ u) Â •
                        (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
                          (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs u))) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ)))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1)‖ ≤
          C * Real.exp (2 * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
            (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3) := by
  have hr : 0 < r := by
    have h2π : 0 < r * q := by rw [hrq]; positivity
    exact pos_of_mul_pos_left h2π hq.le
  obtain ⟨C, z, R, hC, hB, hmain⟩ := diag_polynomial_apriori hn h8 h𝒟 hh heven h4 hq hrq hw hρ M I
    bP δ Ψs hgi B₀
  refine ⟨C, z, R, hC, hB, fun h'' k hdiv hL h16 hdvd h4'' h2k ↦ ?_⟩
  filter_upwards [hmain h'' k hdiv hL h16 hdvd h4'' h2k,
    ((diag_amplification hn h8 h𝒟 hh heven h4 R).1 r w ρ M hr hw hρ).eventually
      (Iic_mem_nhds zero_lt_one)] with i hi hΔ
  intro k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh _ _ _ β t ht ht1 τ bD hτ hbD
  refine (hi k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh β t ht τ bD hτ hbD).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (add_le_add ?_ ?_)) hC)
  · have hl : 0 ≤ 2 * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 :=
      mul_nonneg (mul_nonneg zero_le_two (AddMonoidAlgebra.l1Norm_nonneg cO)) (by positivity)
    calc 2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3
        = t * (2 * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3) := by ring
      _ ≤ 1 * (2 * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3) := mul_le_mul_of_nonneg_right ht1 hl
      _ = 2 * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 := one_mul _
  · exact (mul_le_mul_of_nonneg_left (Set.mem_Iic.1 hΔ) (by positivity)).trans_eq (mul_one _)

end TwoLayerBound

/-! ### The a priori bounds of the box integrands on `D_i` -/

section BoxApriori

open Matrix

open Classical in
/-- **[QED3, eq:diag-polynomial-apriori] for the box integrands on `D_i`, uniformly in
`0 ≤ t ≤ 1`** (QED3.tex 31a47c5:3756–3768 and :3961–3965; the hypothesis `BoxApriori` of the
LP1-formalism reduction `IsBoxSlab.exists_twoLayer_norm_sub_le_mul_arrayTilt`, discharged): with
the standing data of thm:diag-amplification and the chamber data, the half sides `k'ᵢ`
(`nᵢ = 2k'ᵢ` eventually), the tilt `O` of the base cell of an offset class `A`, every box `B`
and every sequence of covering presentations `(τᵢ, bᵢ)` of `D_i = D(k'ᵢ, 2k'ᵢ, 2k'ᵢ)` (characters
`-1`) eventually trivial on every finite set of sites, every box integrand `P` over `B` and every
finite set `B₀` of plaquettes have a bound `K` with `|μ_i^t(φ_β P)| ≤ K` for `0 ≤ t ≤ 1`, all large
`i` and every real exponent `β` on the torus image of `B₀`. The box integrand is a polynomial of
`𝒫` with integer exponents on every large torus (`exists_boxIntegrand_eq_polynomial`), read in
the presentation (`chamberFunctional_mul_char_smul_boxIntegrand_eq`) and bounded by
`diag_polynomial_apriori_uniform`. -/
theorem boxApriori_diagTorus {n k' : ℕ → ℕ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) {q r : ℝ} (hq : 0 < q)
    (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1)
    (M : ℝ) (hk' : ∀ᶠ i in Filter.atTop, n i = 2 * k' i) {A : Fin 3 → ℤ} (hA0 : Even (A 0))
    (hA1 : Even (A 1)) (hA2 : Odd (A 2))
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {rO : ℝ} {yO : Fin 3 → ℝ}
    (hOsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO)
    (hrOh : 8 * rO + 8 < h) (B : Finset (Fin 3 → ℤ))
    [∀ i, Fintype ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    [∀ i, LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2))]
    [∀ i, Fintype (torusWallGroup diagFrame A (2 * h)
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    (τ : ∀ i, CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) (Fin 3) 1 → Circle)
    (bD : ℕ → (Fin 3 → ℤ) → Circle)
    (hτ : ∀ᶠ i in Filter.atTop, ∀ y ν, τ i (linkEquiv (QuotientAddGroup.mk' (frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) y, ν)) =
        (bD i y)⁻¹ * bD i (y + Pi.single ν 1))
    (hbD : ∀ᶠ i in Filter.atTop, ∀ y,
      bD i (y + (k' i : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD i y ∧
      bD i (y + ((2 * k' i : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD i y ∧
      bD i (y + ((2 * k' i : ℕ) : ℤ) • Pi.single 2 1) = -bD i y)
    (hb1 : ∀ T : Finset (Fin 3 → ℤ), ∀ᶠ i in Filter.atTop, ∀ y ∈ T, bD i y = 1) :
    BoxApriori (B := B) (r := r) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (X := fun i ↦ (Fin 3 → ℤ) ⧸ frameLattice diagFrame
        ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])
      (fun i ↦ QuotientAddGroup.mk' (frameLattice diagFrame
        ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) τ
      (fun i ↦ arrayTilt diagFrame A (2 * h)
        ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO)
      (fun i ↦ boxIntegrand (QuotientAddGroup.mk' (frameLattice diagFrame
        ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))) := by
  intro P B₀
  have : Countable (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) := inferInstance
  let _ : Encodable (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    Encodable.ofCountable _
  let _ : LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  have hr : 0 < r := by
    have h2π : 0 < r * q := by rw [hrq]; positivity
    exact pos_of_mul_pos_left h2π hq.le
  have hP := exists_boxIntegrand_eq_polynomial (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
    hrq P
  refine hP.elim fun B' hP' ↦ hP'.elim fun N hP' ↦ hP'.elim fun bP hP' ↦ hP'.elim fun j hP' ↦
    hP'.elim fun Ψ hP' ↦ ?_
  have hgi := hP'.2.1
  have hΨB' := hP'.2.2.2.1
  have hT := hP'.2.2.2.2
  have hap := diag_polynomial_apriori_uniform hn h8 h𝒟 hh heven h4 hq hrq hw hρ M Finset.univ bP
    (fun u ↦ q • Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ) (j u)) Ψ
    (fun u _ l ↦ hgi u l) B₀
  refine hap.elim fun C hC' ↦ hC'.elim fun _ hC' ↦ hC'.elim fun R hC' ↦ ?_
  have hmain := hC'.2.2
  obtain ⟨h'', k, hdiv, hL, h16, hdvd, h4'', h2k, -⟩ := exists_diagCoarseWidths h𝒟 hh h4 R
  obtain ⟨Rb, hRb⟩ := exists_natAbs_le (B' ∪ B₀.image CubicalCell.site)
  refine ⟨C * Real.exp (2 * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
    (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3), ?_⟩
  have hbig : ∀ᶠ i in Filter.atTop, 2 * Rb + 1 ≤ k' i := by
    filter_upwards [hn.eventually (Filter.eventually_ge_atTop (2 * (2 * Rb + 1))), hk'] with i h1 h2
    omega
  filter_upwards [hmain h'' k hdiv hL h16 hdvd h4'' h2k, hk', hτ, hbD, hb1 B', hbig] with
    i hi hki hτi hbDi hb1i hRi
  intro t ht β hβ
  have hinj : Set.InjOn (QuotientAddGroup.mk' (diagTorus (k' i : ℤ) ((2 * k' i : ℕ) : ℤ)
      ((2 * k' i : ℕ) : ℤ))) ((B' ∪ B₀.image CubicalCell.site : Finset (Fin 3 → ℤ)) :
        Set (Fin 3 → ℤ)) :=
    injOn_mk_diagTorus fun x hx y hy l ↦ by
      have hxl := hRb x hx l
      have hyl := hRb y hy l
      rw [abs_lt]
      constructor <;> omega
  have hpB' : Set.InjOn (QuotientAddGroup.mk' (frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
      (B' : Set (Fin 3 → ℤ)) := hinj.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have hB₀ : Set.InjOn (RandomField.torusCell (QuotientAddGroup.mk' (frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) 2)
      (B₀ : Set (CubicalCell (Fin 3 → ℤ) (Fin 3) 2)) := fun σ hσ σ' hσ' he ↦ by
    have h1 := congrArg CubicalCell.site he
    have h2 := congrArg CubicalCell.dirs he
    exact CubicalCell.ext (hinj (Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hσ))) (Finset.mem_coe.2 (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hσ'))) h1) h2
  have e := chamberFunctional_mul_char_smul_boxIntegrand_eq
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
    (QuotientAddGroup.mk' (frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
    (τ i) (hT _ (QuotientAddGroup.mk' (frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) (τ i) hpB' hr)
    (bD := bD i) (coverTwist_sum_smul_char_smul_basis _ hb1i bP _ Ψ hΨB') hB₀ hβ
    (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
      (arrayTilt diagFrame A (2 * h)
        ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO)))
  let _ : Fintype ((Fin 3 → ℤ) ⧸
      diagTorus (k' i : ℤ) ((2 * k' i : ℕ) : ℤ) ((2 * k' i : ℕ) : ℤ)) :=
    inferInstanceAs (Fintype ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
  let _ : LinearOrder ((((Fin 3 → ℤ) ⧸
      diagTorus (k' i : ℤ) ((2 * k' i : ℕ) : ℤ) ((2 * k' i : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2)) :=
    inferInstanceAs (LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2)))
  have hb := hi (k' i) hki A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh
    (fun σ ↦ β (RandomField.torusCell (QuotientAddGroup.mk' (frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) 2 σ)) t ht.1 ht.2
    (τ i) (bD i) hτi hbDi
  rewrite [e]
  exact hb

/-- **The translated seam trivialization of `D(k', 2k', 2k')` is `1` near the origin**:
`diagTorusTrivialization k' (2k') k' (-v) y = 1` for `v = (k', 0, k')` and `|yᵢ| ≤ R`,
`2R + 1 ≤ k'` (the heights of `y + v` lie in the fundamental box). -/
theorem diagTorusTrivialization_neg_eq_one_of_abs_le {k' R : ℕ} (hk : 2 * R + 1 ≤ k')
    {y : Fin 3 → ℤ} (hy : ∀ i, -(R : ℤ) ≤ y i ∧ y i ≤ R) :
    diagTorusTrivialization k' (2 * k') k' (-![(k' : ℤ), 0, (k' : ℤ)]) y = 1 := by
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have hk' : 2 * (R : ℤ) + 1 ≤ k' := by exact_mod_cast hk
  have e0 : ((y - -![(k' : ℤ), 0, (k' : ℤ)]) 0 - (y - -![(k' : ℤ), 0, (k' : ℤ)]) 1) /
      ((2 * k' : ℕ) : ℤ) = 0 := by
    refine Int.ediv_eq_zero_of_lt ?_ ?_ <;>
      simp only [Pi.sub_apply, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        push_cast <;> linarith
  have e1 : ((y - -![(k' : ℤ), 0, (k' : ℤ)]) 0 + (y - -![(k' : ℤ), 0, (k' : ℤ)]) 1) /
      ((2 * (2 * k') : ℕ) : ℤ) = 0 := by
    refine Int.ediv_eq_zero_of_lt ?_ ?_ <;>
      simp only [Pi.sub_apply, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        push_cast <;> linarith
  have e2 : (y - -![(k' : ℤ), 0, (k' : ℤ)]) 2 / ((2 * k' : ℕ) : ℤ) = 0 := by
    refine Int.ediv_eq_zero_of_lt ?_ ?_ <;>
      simp only [Pi.sub_apply, Pi.neg_apply, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] <;> push_cast <;> linarith
  rw [diagTorusTrivialization, e0, e1, e2, add_zero, add_zero, _root_.zpow_zero]

/-- **Covering presentations of `D_i` trivial near the origin** (the witness of the presentation
hypotheses of `boxApriori_diagTorus` and `IsBoxSlab.exists_twoLayer_norm_sub_le_mul_diagTorus`):
for half sides `k'ᵢ → ∞`, the translated seam backgrounds `τ_v^* τ_D` (`v = (k'ᵢ, 0, k'ᵢ)`) of
`D(k'ᵢ, 2k'ᵢ, 2k'ᵢ)` with their trivializations `diagTorusTrivialization k'ᵢ (2k'ᵢ) k'ᵢ (-v)` are
covering presentations with the characters `-1`, eventually `1` on every finite set of sites. -/
theorem exists_diagTorus_presentations {k' : ℕ → ℕ}
    (hk : Filter.Tendsto k' Filter.atTop Filter.atTop) :
    ∃ (τ : ∀ i, CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
        ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) (Fin 3) 1 → Circle)
      (bD : ℕ → (Fin 3 → ℤ) → Circle),
      (∀ᶠ i in Filter.atTop, ∀ y ν, τ i (linkEquiv (QuotientAddGroup.mk' (frameLattice diagFrame
        ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) y, ν)) =
          (bD i y)⁻¹ * bD i (y + Pi.single ν 1)) ∧
      (∀ᶠ i in Filter.atTop, ∀ y,
        bD i (y + (k' i : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD i y ∧
        bD i (y + ((2 * k' i : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD i y ∧
        bD i (y + ((2 * k' i : ℕ) : ℤ) • Pi.single 2 1) = -bD i y) ∧
      ∀ T : Finset (Fin 3 → ℤ), ∀ᶠ i in Filter.atTop, ∀ y ∈ T, bD i y = 1 := by
  refine ⟨fun i ↦ pullbackLinkField (LatticeIsometry.translate
      (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' i : ℤ) ((2 * k' i : ℕ) : ℤ)
        ((2 * k' i : ℕ) : ℤ)) (Pi.single μ 1))
      (QuotientAddGroup.mk' (diagTorus (k' i : ℤ) ((2 * k' i : ℕ) : ℤ) ((2 * k' i : ℕ) : ℤ))
        ![(k' i : ℤ), 0, (k' i : ℤ)]))
      (diagTorusBackground (k' i) (2 * k' i) (2 * k' i) 1 1 1),
    fun i ↦ diagTorusTrivialization (k' i) (2 * k' i) (k' i) (-![(k' i : ℤ), 0, (k' i : ℤ)]),
    ?_, ?_, fun T ↦ ?_⟩
  · filter_upwards [hk.eventually (Filter.eventually_ge_atTop 1)] with i hi y ν
    have : NeZero (k' i) := ⟨by omega⟩
    have : NeZero (2 * k' i) := ⟨by omega⟩
    have e := pullbackLinkField_translate_diagTorusBackground_linkEquiv (k' i) (2 * k' i) (k' i)
      (-![(k' i : ℤ), 0, (k' i : ℤ)]) y ν
    rw [neg_neg] at e
    exact e
  · filter_upwards [hk.eventually (Filter.eventually_ge_atTop 1)] with i hi y
    have : NeZero (k' i) := ⟨by omega⟩
    have : NeZero (2 * k' i) := ⟨by omega⟩
    exact ⟨diagTorusTrivialization_add_diag _ _ _ _ y,
      diagTorusTrivialization_add_antidiag _ _ _ _ y, diagTorusTrivialization_add_axis _ _ _ _ y⟩
  · obtain ⟨R, hR⟩ := exists_natAbs_le T
    filter_upwards [hk.eventually (Filter.eventually_ge_atTop (2 * R + 1))] with i hi y hy
    exact diagTorusTrivialization_neg_eq_one_of_abs_le hi (hR y hy)

open Classical in
/-- **[QED3, thm:diag-polynomial-reduction] in the LP1 box formalism on `D_i`, with no remaining
hypothesis on the laws** (QED3.tex 31a47c5:3986–4024 for the box integrands; the LP1 reduction
`IsBoxSlab.exists_twoLayer_norm_sub_le_mul_arrayTilt` with its hypothesis `BoxApriori` discharged
by `boxApriori_diagTorus` and the background hypothesis from the presentations): with the standing
data, the tilt `O` of an offset class `A` and every sequence of covering presentations `(τᵢ, bᵢ)`
of `D_i = D(k'ᵢ, 2k'ᵢ, 2k'ᵢ)` eventually trivial on every finite set (witness
`exists_diagTorus_presentations`), a box integrand `Y` of a slab of planes reduces to a two-layer
box integrand `Y'` (the class `𝒫₁(c)` on `ℤ³`) with `|μ_i^t(Y) - μ_i^t(Y')| ≤ C' t` for
`0 ≤ t ≤ 1` and all large `i`. Reduction for box integrands (integer exponents, LP1's box
formalism), NOT the source statement at `𝒫` (real exponents; Divergences C10-DIAG-CONSUMERS). -/
theorem IsBoxSlab.exists_twoLayer_norm_sub_le_mul_diagTorus {n k' : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) {q r : ℝ} (hq : 0 < q)
    (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1)
    (M : ℝ) (hk' : ∀ᶠ i in Filter.atTop, n i = 2 * k' i) {A : Fin 3 → ℤ} (hA0 : Even (A 0))
    (hA1 : Even (A 1)) (hA2 : Odd (A 2))
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {rO : ℝ} {yO : Fin 3 → ℝ}
    (hOsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO)
    (hrOh : 8 * rO + 8 < h) {B : Finset (Fin 3 → ℤ)} [LinearOrder (BoxSpinor B (Fin 2 ⊕ Fin 2))]
    [∀ i, Fintype ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    [∀ i, LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2))]
    [∀ i, Fintype (torusWallGroup diagFrame A (2 * h)
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    (τ : ∀ i, CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) (Fin 3) 1 → Circle)
    (bD : ℕ → (Fin 3 → ℤ) → Circle)
    (hτ : ∀ᶠ i in Filter.atTop, ∀ y ν, τ i (linkEquiv (QuotientAddGroup.mk' (frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) y, ν)) =
        (bD i y)⁻¹ * bD i (y + Pi.single ν 1))
    (hbD : ∀ᶠ i in Filter.atTop, ∀ y,
      bD i (y + (k' i : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD i y ∧
      bD i (y + ((2 * k' i : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD i y ∧
      bD i (y + ((2 * k' i : ℕ) : ℤ) • Pi.single 2 1) = -bD i y)
    (hb1 : ∀ T : Finset (Fin 3 → ℤ), ∀ᶠ i in Filter.atTop, ∀ y ∈ T, bD i y = 1)
    {μ : Fin 3} {lo : ℤ} {ℓ : ℕ} (D d : ℕ) (hd : d + 1 ≤ ℓ)
    {Y : ExteriorAlgebra (BoxCoeff 2 r) (BoxSpinor B (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → BoxCoeff 2 r)}
    (hY : IsBoxSlab B (Fin 2 ⊕ Fin 2) μ lo ℓ (D + 8 * 2 + 5 + (ℓ - 1) * (4 * 2 + 7)) Y) :
    ∃ Y', IsBoxTwoLayer B (Fin 2 ⊕ Fin 2) μ (lo + d) D Y' ∧ ∃ C' : ℝ, ∀ᶠ i in Filter.atTop,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖tiltedValue (QuotientAddGroup.mk' (frameLattice diagFrame
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (τ i) r
            (arrayTilt diagFrame A (2 * h)
              ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) t
            (boxIntegrand (QuotientAddGroup.mk' (frameLattice diagFrame
              ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) Y) -
          tiltedValue (QuotientAddGroup.mk' (frameLattice diagFrame
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (τ i) r
            (arrayTilt diagFrame A (2 * h)
              ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) t
            (boxIntegrand (QuotientAddGroup.mk' (frameLattice diagFrame
              ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) Y')‖ ≤
          C' * t := by
  have hr : 0 < r := by
    have h2π : 0 < r * q := by rw [hrq]; positivity
    exact pos_of_mul_pos_left h2π hq.le
  obtain ⟨R, hR⟩ := exists_natAbs_le B
  have hap := boxApriori_diagTorus hn h8 h𝒟 hh heven h4 hq hrq hw hρ M hk' hA0 hA1 hA2 cO O hO
    hsupp hOsupp hrOh B τ bD hτ hbD hb1
  have hp : ∀ᶠ i in Filter.atTop, Set.InjOn (QuotientAddGroup.mk' (frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
        (B : Set (Fin 3 → ℤ)) := by
    filter_upwards [hn.eventually (Filter.eventually_ge_atTop (2 * (2 * R + 1))), hk'] with i h1 h2
    exact injOn_mk_diagTorus fun x hx y hy l ↦ by
      have hxl := hR x hx l
      have hyl := hR y hy l
      rw [abs_lt]
      constructor <;> omega
  have hτ' : ∀ᶠ i in Filter.atTop, ∀ b : CubicalCell (Fin 3 → ℤ) (Fin 3) 1, b.site ∈ B →
      τ i ⟨QuotientAddGroup.mk' (frameLattice diagFrame
        ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) b.site, b.dirs⟩ = 1 := by
    filter_upwards [hτ, hb1 (B ∪ Finset.univ.biUnion fun ν : Fin 3 ↦
      B.image fun y ↦ y + Pi.single ν 1)] with i hτi hbi b hb
    obtain ⟨⟨y, ν⟩, rfl⟩ := linkEquiv.surjective b
    have e := hτi y ν
    rw [hbi y (Finset.mem_union_left _ hb), hbi (y + Pi.single ν 1) (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨ν, Finset.mem_univ _, Finset.mem_image_of_mem _ hb⟩)), inv_one,
      one_mul] at e
    exact e
  exact IsBoxSlab.exists_twoLayer_norm_sub_le_mul_arrayTilt
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M 1
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) (fun i ↦ (hw i).ne')
    ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne (by norm_num) (nf := diagFrame) (A := A) (W := 2 * h)
    (per := fun i ↦ ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])
    cO τ hr hp hτ' hap D d hd hY

/-- **The side hypotheses of `boxApriori_diagTorus` hold at the witness sides** `nᵢ = 2^{i+6}`,
`k'ᵢ = 2^{i+5}`: `nᵢ = 2k'ᵢ` and `k'ᵢ → ∞`, so `exists_diagTorus_presentations` gives the
presentations (the standing data and the tilt hypotheses are those of `diag_polynomial_apriori`
and `diag_amplification`, witnessed jointly by `polynomialAprioriWitness` and
`diagAmplificationWitness`, DiagonalAmplificationWitness). -/
theorem diagTorusSideWitness : (∀ i : ℕ, 2 ^ (i + 6) = 2 * 2 ^ (i + 5)) ∧
    Filter.Tendsto (fun i : ℕ ↦ 2 ^ (i + 5)) Filter.atTop Filter.atTop :=
  ⟨fun i ↦ by ring, (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2)).comp
    (Filter.tendsto_add_atTop_nat 5)⟩

end BoxApriori


end AbelianGauge

/-! ### The tilted law at its walls (QED3.tex 31a47c5:2718–2788) -/

namespace AffineSignedPerm

open LatticeGauge AbelianGauge

section WallNonneg

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)]
  {τ σ : Fin (n + 1)} (hτσ : τ ≠ σ) {m : ℕ} [NeZero m]
  (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
  (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
  {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}
  {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

open Classical in
open scoped ComplexOrder in
/-- **Reflection positivity at the diagonal mirror `ℓ = 0` on its open upper slabs** (the
positivity companion of `norm_chamberFunctional_diagReflectAut_mul_sq_le`): for an even insertion
`x` local in the open slabs `0, …, N - 1` of width `h` (`m = N h`) and a background `τ₀` invariant
under the reflection, `0 ≤ Z(Θ x · x)` for the functional with background `τ₀ · diagCoordSeam`
(`ChamberMirror.chamberFunctional_reflectAut_mul_nonneg`; the diagonal mirror cuts no link). -/
theorem chamberFunctional_diagReflectAut_mul_nonneg {h N : ℕ} (hm : m = N * h)
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField
      (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).photon.toLatticeReflection τ₀ = τ₀)
    (hr : 0 < r) {x : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hx : IsLocalIns {c | ∃ j, j + 1 ≤ N ∧ c ∈ diagSlabCells hdvd h j}
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ diagSlabCells hdvd h j}
      {u | ∃ j, j + 1 ≤ N ∧ u ∈ diagSlabSites hdvd h j} x) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
        (fun c ↦ ((diagReflectAut hτσ hmem hdvd hγ hγγ x * x) c : _)) := by
  have hseam : τ₀ * diagCoordSeam τ σ hdvd =
      τ₀ * (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberMirror.seam *
        gaugeLinkField (QuotientAddGroup.mk' Γ) (diagLevelGauge hdvd fun z : ZMod (2 * m) ↦
          if z.val ≤ ((m + 0 : ℤ) : ZMod (2 * m)).val then (-1 : Circle) else 1) := by
    rw [MirrorHeight.diagCoordSeam_eq_seam_mul_diagLevelGauge hτσ m hmem hdvd 0, ← mul_assoc]
    rfl
  rw [hseam]
  refine (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberMirror
    |>.chamberFunctional_reflectAut_mul_nonneg hγ hγγ hw hρ M hτ₀
      (fun b hb ↦ (MirrorHeight.not_mem_cut_diagonalOf hτσ m hmem hdvd 0 b hb).elim) hr _
      (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun u hu ↦ ?_) (ε₁ := (-1)⁻¹) (by simp) (fun u hu ↦ ?_)
      (ε₂ := 1⁻¹) (by simp) (fun u hu ↦ ?_) (mul_one 1) (fun u hu ↦ ?_) (mul_one 1)
      (fun u hu ↦ ?_) hx
  · obtain ⟨j, hj, hc⟩ := hc
    exact mem_upper_of_mem_diagSlabCells hdvd hτσ hmem hm hj hc
  · obtain ⟨j, hj, hc⟩ := hc
    exact mem_upper_of_mem_diagSlabCells hdvd hτσ hmem hm hj hc
  · obtain ⟨j, hj, hu⟩ := hu
    exact mem_upper_of_mem_diagSlabSites hdvd hτσ hmem hm hj hu
  · obtain ⟨j, hj, hu⟩ := hu
    rw [levelGauge_seam_of_lt hdvd hm hj hu]
  · obtain ⟨j, hj, hu⟩ := hu
    rw [levelGauge_seam_of_ge hdvd hm (j := 2 * N - 1 - j) (by omega) (by omega)
      (mem_diagSlabSites_of_reflect hdvd hτσ hmem hm (by omega) hu)]
  · obtain ⟨j, hj, hu⟩ := hu
    exact gauge_diagonalOf_of_mem_diagSlabSites hτσ hmem hdvd hm (by omega) hu
  · obtain ⟨j, hj, hu⟩ := hu
    exact gauge_diagonalOf_of_mem_diagSlabSites hτσ hmem hdvd hm (j := 2 * N - 1 - j)
      (by omega) (mem_diagSlabSites_of_reflect hdvd hτσ hmem hm (by omega) hu)

open Classical in
open scoped ComplexOrder in
/-- **Reflection positivity at the diagonal mirror `ℓ = o` on the open upper slabs with walls at
`o + h ℤ`**, `o = -1` (`oddMinus`) or `o = 0` (the positivity companion of
`norm_chamberFunctional_diagReflectAutAt_mul_sq_le`): `0 ≤ Z(Θ x · x)` for an even insertion `x`
local in the open slabs `0, …, N - 1` (`m = N h`) and a background `τ₀` invariant under the
reflection, for the functional with background `τ₀ · diagCoordSeam`. -/
theorem chamberFunctional_diagReflectAutAt_mul_nonneg (oddMinus : Bool) {h N : ℕ}
    (hm : m = N * h) {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (MirrorHeight.diagonalOf hτσ m hmem hdvd
      (bif oddMinus then -1 else 0)).photon.toLatticeReflection τ₀ = τ₀)
    (hr : 0 < r) {x : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hx : IsLocalIns
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ diagSlabCellsAt hdvd (bif oddMinus then -1 else 0) h j}
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ diagSlabCellsAt hdvd (bif oddMinus then -1 else 0) h j}
      {u | ∃ j, j + 1 ≤ N ∧ u ∈ diagSlabSitesAt hdvd (bif oddMinus then -1 else 0) h j} x) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
        (fun c ↦ ((diagReflectAutAt hτσ hmem hdvd hγ hγγ (bif oddMinus then -1 else 0) x * x) c :
          _)) := by
  have hseam : τ₀ * diagCoordSeam τ σ hdvd =
      τ₀ * (MirrorHeight.diagonalOf hτσ m hmem hdvd
        (bif oddMinus then -1 else 0)).toChamberMirror.seam *
        gaugeLinkField (QuotientAddGroup.mk' Γ) (diagLevelGauge hdvd fun z : ZMod (2 * m) ↦
          if z.val ≤ ((m + (bif oddMinus then -1 else 0) : ℤ) : ZMod (2 * m)).val then
            (-1 : Circle) else 1) := by
    rw [MirrorHeight.diagCoordSeam_eq_seam_mul_diagLevelGauge hτσ m hmem hdvd
      (bif oddMinus then -1 else 0), ← mul_assoc]
    rfl
  rw [hseam]
  refine (MirrorHeight.diagonalOf hτσ m hmem hdvd (bif oddMinus then -1 else 0)).toChamberMirror
    |>.chamberFunctional_reflectAut_mul_nonneg hγ hγγ hw hρ M hτ₀
      (fun b hb ↦ (MirrorHeight.not_mem_cut_diagonalOf hτσ m hmem hdvd _ b hb).elim) hr _
      (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun u hu ↦ ?_) (ε₁ := (-1)⁻¹) (by simp) (fun u hu ↦ ?_)
      (ε₂ := 1⁻¹) (by simp) (fun u hu ↦ ?_) (mul_one 1) (fun u hu ↦ ?_) (mul_one 1)
      (fun u hu ↦ ?_) hx
  · obtain ⟨j, hj, hc⟩ := hc
    exact mem_upper_of_mem_diagSlabCellsAt hdvd hτσ hmem _ hm hj hc
  · obtain ⟨j, hj, hc⟩ := hc
    exact mem_upper_of_mem_diagSlabCellsAt hdvd hτσ hmem _ hm hj hc
  · obtain ⟨j, hj, hu⟩ := hu
    exact mem_upper_of_mem_diagSlabSitesAt hdvd hτσ hmem _ hm hj hu
  · obtain ⟨j, hj, hu⟩ := hu
    rw [levelGauge_seam_of_lt_of_mem_diagSlabSitesAt hdvd oddMinus hm hj hu]
  · obtain ⟨j, hj, hu⟩ := hu
    rw [levelGauge_seam_of_ge_of_mem_diagSlabSitesAt hdvd oddMinus hm (j := 2 * N - 1 - j)
      (by omega) (by omega) (mem_diagSlabSitesAt_of_reflect hdvd hτσ hmem _ hm (by omega) hu)]
  · obtain ⟨j, hj, hu⟩ := hu
    exact gauge_diagonalOf_of_mem_diagSlabSitesAt hdvd hτσ hmem _ hm (by omega) hu
  · obtain ⟨j, hj, hu⟩ := hu
    exact gauge_diagonalOf_of_mem_diagSlabSitesAt hdvd hτσ hmem _ hm (j := 2 * N - 1 - j)
      (by omega) (mem_diagSlabSitesAt_of_reflect hdvd hτσ hmem _ hm (by omega) hu)

end WallNonneg

end AffineSignedPerm

/-! ### The open half-period slabs -/

namespace LatticeGauge

section HalfSlab

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ μ : Fin (n + 1)} {m : ℕ}

/-- **An open diagonal slab with walls at `o + h ℤ` lies in the open slab `0` of width `N h`**
(the open half-period slab above `ℓ = o` for `m = N h`), cells. -/
theorem diagSlabCellsAt_subset_zero (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (o : ℤ)
    {h N j k : ℕ} (hj : j + 1 ≤ N) :
    (diagSlabCellsAt hdvd o h j : Set (CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) k)) ⊆
      diagSlabCellsAt hdvd o (N * h) 0 := by
  rintro c ⟨i, hi1, hih, hc⟩
  have hN : (j + 1) * h ≤ N * h := Nat.mul_le_mul_right h hj
  rw [Nat.succ_mul] at hN
  refine ⟨j * h + i, by omega, by omega, ?_⟩
  rw [hc, zero_mul, zero_add]

/-- **An open diagonal slab with walls at `o + h ℤ` lies in the open slab `0` of width `N h`**,
sites. -/
theorem diagSlabSitesAt_subset_zero (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (o : ℤ)
    {h N j : ℕ} (hj : j + 1 ≤ N) :
    diagSlabSitesAt (Γ := Γ) hdvd o h j ⊆ diagSlabSitesAt hdvd o (N * h) 0 := by
  rintro x ⟨i, hi1, hih, hx⟩
  have hN : (j + 1) * h ≤ N * h := Nat.mul_le_mul_right h hj
  rw [Nat.succ_mul] at hN
  exact ⟨j * h + i, by omega, by omega, by rw [hx, zero_mul, zero_add]⟩

/-- **An open antidiagonal slab lies in the open slab `0` of width `N h`**, cells. -/
theorem antidiagSlabCells_subset_zero (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ)
    {h N j k : ℕ} (hj : j + 1 ≤ N) :
    (antidiagSlabCells hadd h j : Set (CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) k)) ⊆
      antidiagSlabCells hadd (N * h) 0 := by
  rintro c ⟨i, hi1, hih, hc⟩
  have hN : (j + 1) * h ≤ N * h := Nat.mul_le_mul_right h hj
  rw [Nat.succ_mul] at hN
  exact ⟨j * h + i, by omega, by omega, by rw [hc, zero_mul, zero_add]⟩

/-- **An open antidiagonal slab lies in the open slab `0` of width `N h`**, sites. -/
theorem antidiagSlabSites_subset_zero (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ)
    {h N j : ℕ} (hj : j + 1 ≤ N) :
    antidiagSlabSites (Γ := Γ) hadd h j ⊆ antidiagSlabSites hadd (N * h) 0 := by
  rintro x ⟨i, hi1, hih, hx⟩
  have hN : (j + 1) * h ≤ N * h := Nat.mul_le_mul_right h hj
  rw [Nat.succ_mul] at hN
  exact ⟨j * h + i, by omega, by omega, by rw [hx, zero_mul, zero_add]⟩

/-- **A coordinate slab (between site planes, `site`, or link planes) lies in the slab `0` of
width `N h`**, cells. -/
theorem axisKindSlabCells_subset_zero (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ) (site : Bool)
    {h N j k : ℕ} (hj : j + 1 ≤ N) :
    (axisKindSlabCells hdvd site h j :
      Set (CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) k)) ⊆
      axisKindSlabCells hdvd site (N * h) 0 := by
  have hN : (j + 1) * h ≤ N * h := Nat.mul_le_mul_right h hj
  rw [Nat.succ_mul] at hN
  cases site
  · rintro c ⟨i, hih, hc⟩
    exact ⟨j * h + i, by omega, by rw [hc, zero_mul, zero_add]⟩
  · rintro c ⟨i, hi1, hih, hc⟩
    exact ⟨j * h + i, by omega, by omega, by rw [hc, zero_mul, zero_add]⟩

/-- **A coordinate slab lies in the slab `0` of width `N h`**, sites. -/
theorem axisKindSlabSites_subset_zero (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ) (site : Bool)
    {h N j : ℕ} (hj : j + 1 ≤ N) :
    axisKindSlabSites (Γ := Γ) hdvd site h j ⊆ axisKindSlabSites hdvd site (N * h) 0 := by
  have hN : (j + 1) * h ≤ N * h := Nat.mul_le_mul_right h hj
  rw [Nat.succ_mul] at hN
  cases site
  · rintro x ⟨i, hih, hx⟩
    exact ⟨j * h + i, by omega, by rw [hx, zero_mul, zero_add]⟩
  · rintro x ⟨i, hi1, hih, hx⟩
    exact ⟨j * h + i, by omega, by omega, by rw [hx, zero_mul, zero_add]⟩

end HalfSlab

end LatticeGauge

/-- **A product over a finite type split by an involution**: if `σ` is an involution exchanging
`P` and its complement and `θ (f i) = f (σ i)`, then `∏ f = (∏_P f) · θ (∏_P f)`. -/
theorem Finset.prod_univ_eq_mul_map_prod_filter {ι M F : Type*} [Fintype ι] [CommMonoid M]
    [FunLike F M M] [MonoidHomClass F M M] (θ : F) (f : ι → M) {σ : ι → ι}
    (hσ : Function.Involutive σ) (P : ι → Prop) [DecidablePred P] (hP : ∀ i, ¬P (σ i) ↔ P i)
    (hθ : ∀ i, θ (f i) = f (σ i)) :
    ∏ i, f i = (∏ i with P i, f i) * θ (∏ i with P i, f i) := by
  rw [map_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ P]
  congr 1
  refine Finset.prod_nbij' σ σ (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i _ ↦ hσ i) (fun i _ ↦ hσ i)
    fun i _ ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (hP (σ i)).1 (by rwa [hσ i])
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (hP i).2 hi
  · rw [hθ, hσ i]

namespace AbelianGauge

open LatticeGauge MirrorHeight

/-- `Φ · θΦ · (θx · x) = θ(Φx) · (Φx)` in a commutative monoid. -/
theorem mul_map_mul_map_mul_eq {M F : Type*} [CommMonoid M] [FunLike F M M]
    [MulHomClass F M M] (θ : F) (Φ x : M) :
    Φ * θ Φ * (θ x * x) = θ (Φ * x) * (Φ * x) := by
  rw [map_mul, mul_comm Φ (θ Φ), mul_mul_mul_comm]

/-! ### Reflection positivity at the walls `0` of the frame of `D(a, b, 2m)` -/

section WallZeroNonneg

variable {a b m : ℕ} {h : Fin 3 → ℕ} {site oddMinus : Bool} {N : Fin 3 → ℕ}
  {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

open Classical in
open scoped ComplexOrder in
/-- **Reflection positivity at the diagonal mirror `ℓ₋ = -1` (`oddMinus`) or `ℓ₋ = 0` of
`D(a, b, 2m)`** for the insertions local in the open upper slabs `0, …, K - 1` of width `g`
(`a = K g`; with `K = 1`, `g = a`, the open upper half-period slab): `0 ≤ Z(Θ x · x)`
(`chamberFunctional_diagReflectAutAt_mul_nonneg`, the background `τ_D` split off its diagonal
seam). -/
theorem chamberFunctional_diagTorus_diagReflectAutAt_mul_nonneg [NeZero a] [NeZero m]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
    {g K : ℕ} (ha : a = K * g) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (M : ℝ) (hr : 0 < r)
    {x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hx : IsLocalIns
      {c | ∃ j, j + 1 ≤ K ∧ c ∈ diagSlabCellsAt (dvd_sub_of_mem_diagTorus a b (2 * m))
        (bif oddMinus then -1 else 0) g j}
      {c | ∃ j, j + 1 ≤ K ∧ c ∈ diagSlabCellsAt (dvd_sub_of_mem_diagTorus a b (2 * m))
        (bif oddMinus then -1 else 0) g j}
      {u | ∃ j, j + 1 ≤ K ∧ u ∈ diagSlabSitesAt (dvd_sub_of_mem_diagTorus a b (2 * m))
        (bif oddMinus then -1 else 0) g j} x) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ ((diagReflectAutAt (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
          (dvd_sub_of_mem_diagTorus a b (2 * m)) hγ hγγ (bif oddMinus then -1 else 0) x * x) q :
            _)) := by
  rw [diagTorusBackground_eq_mul_diagCoordSeam, sub_self]
  exact chamberFunctional_diagReflectAutAt_mul_nonneg (by decide)
    (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m)) hγ hγγ oddMinus
    ha hw hρ M (reflectLinkField_diagTorusBackground a b (2 * m) _ 0 1 1 ⟨0, (add_zero 0).symm⟩) hr
    hx

open Classical in
open scoped ComplexOrder in
/-- **Reflection positivity at the diagonal mirror `ℓ₋ = 0` of `D(a, b, 2m)` for the insertions
local in its open upper diagonal slabs** (`a = K g`; `chamberFunctional_diagReflectAut_mul_nonneg`,
the background `τ_D` split off its diagonal seam). -/
theorem chamberFunctional_diagTorus_diagReflectAut_mul_nonneg_of_slab [NeZero a] [NeZero m]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
    {g K : ℕ} (ha : a = K * g) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (M : ℝ) (hr : 0 < r)
    {x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hx : IsLocalIns
      {c | ∃ j, j + 1 ≤ K ∧ c ∈ diagSlabCells (dvd_sub_of_mem_diagTorus a b (2 * m)) g j}
      {c | ∃ j, j + 1 ≤ K ∧ c ∈ diagSlabCells (dvd_sub_of_mem_diagTorus a b (2 * m)) g j}
      {u | ∃ j, j + 1 ≤ K ∧ u ∈ diagSlabSites (dvd_sub_of_mem_diagTorus a b (2 * m)) g j} x) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ ((diagReflectAut (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
          (dvd_sub_of_mem_diagTorus a b (2 * m)) hγ hγγ x * x) q : _)) := by
  rw [diagTorusBackground_eq_mul_diagCoordSeam, sub_self]
  exact chamberFunctional_diagReflectAut_mul_nonneg (by decide)
    (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m)) hγ hγγ ha hw
    hρ M (reflectLinkField_diagTorusBackground a b (2 * m) 0 0 1 1 ⟨0, (add_zero 0).symm⟩) hr hx

open Classical in
open scoped ComplexOrder in
/-- **Reflection positivity at the antidiagonal mirror `ℓ₊ = 0` of `D(a, b, 2m)`** for the
insertions local in its open upper antidiagonal slabs `0, …, K - 1` of width `g` (`b = K g`; with
`K = 1`, `g = b`, the open upper half-period slab): through the quarter turn
(`antidiagReflectAut_eq_mulAutConj`, `chamberFunctional_quarterTurnIns`) these are the open upper
diagonal slabs of `D(b, a, 2m)`
(`chamberFunctional_diagTorus_diagReflectAut_mul_nonneg_of_slab`). -/
theorem chamberFunctional_diagTorus_antidiagReflectAut_mul_nonneg [NeZero a] [NeZero b]
    [NeZero m] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
    {g K : ℕ} (hb : b = K * g) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (M : ℝ) (hr : 0 < r)
    {x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hx : IsLocalIns
      {c | ∃ j, j + 1 ≤ K ∧ c ∈ antidiagSlabCells (dvd_add_of_mem_diagTorus a b (2 * m)) g j}
      {c | ∃ j, j + 1 ≤ K ∧ c ∈ antidiagSlabCells (dvd_add_of_mem_diagTorus a b (2 * m)) g j}
      {u | ∃ j, j + 1 ≤ K ∧ u ∈ antidiagSlabSites (dvd_add_of_mem_diagTorus a b (2 * m)) g j}
      x) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ ((antidiagReflectAut a b (2 * m) s hγ hγγ r x * x) q : _)) := by
  let _ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ)) :=
    Fintype.ofEquiv _ (quarterTurn a b (2 * m)).toEquiv
  let _ : LinearOrder
      ((((Fin 3 → ℤ) ⧸ diagTorus b a ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hq : quarterTurnIns a b (2 * m) s hγγ r (antidiagReflectAut a b (2 * m) s hγ hγγ r x) =
      diagReflectAut (r := r) (by decide) (smul_diagonal_mem_diagTorus b a (2 * m))
        (dvd_sub_of_mem_diagTorus b a (2 * m)) hγ hγγ (quarterTurnIns a b (2 * m) s hγγ r x) := by
    rw [antidiagReflectAut_eq_mulAutConj, MeasureTheory.GibbsMeasure.mulAutConj_apply,
      MulEquiv.apply_symm_apply]
  rw [chamberFunctional_quarterTurnIns a b (2 * m) hγγ r w ρ M hr, map_mul, hq]
  exact chamberFunctional_diagTorus_diagReflectAut_mul_nonneg_of_slab (a := b) (b := a) hγ hγγ
    hb hw hρ M hr (isLocalIns_quarterTurnIns_of_antidiagSlab a b m hγγ hx)

open Classical in
open scoped ComplexOrder in
/-- **Reflection positivity at the wall `0` of each direction of the frame of `D(a, b, 2m)`** for
the products of insertions local in the cells above it (`κᵢ mod 2Nᵢ < Nᵢ`; the positivity
companion of `norm_chamberFunctional_diagTorus_frameReflect_mul_sq_le_of_mem`). -/
theorem chamberFunctional_diagTorus_frameReflect_mul_nonneg_of_mem [NeZero a] [NeZero b]
    [NeZero m] [∀ i, NeZero (N i)] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
    (ha : a = N 0 * h 0) (hb : b = N 1 * h 1) (hm : m = N 2 * h 2) {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) (i : Fin 3)
    {x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hx : x ∈ diagTorusCellClosure a b m h site oddMinus N s r fun κ ↦ (κ i : ZMod
        (2 * N i)).val < N i) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ ((diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i x * x) q : _)) := by
  fin_cases i
  · refine chamberFunctional_diagTorus_diagReflectAutAt_mul_nonneg hγ hγγ ha hw hρ M hr ?_
    refine isLocalIns_of_mem_closure ?_ hx
    rintro y' ⟨κ, hκ, hy'⟩
    exact hy'.mono (fun c hc ↦ by obtain ⟨⟨hA, -⟩, -⟩ := hc; exact ⟨_, hκ, hA⟩)
      (fun c hc ↦ by obtain ⟨⟨hA, -⟩, -⟩ := hc; exact ⟨_, hκ, hA⟩)
      (fun u hu ↦ by obtain ⟨⟨hA, -⟩, -⟩ := hu; exact ⟨_, hκ, hA⟩)
  · refine chamberFunctional_diagTorus_antidiagReflectAut_mul_nonneg hγ hγγ hb hw hρ M hr ?_
    refine isLocalIns_of_mem_closure ?_ hx
    rintro y' ⟨κ, hκ, hy'⟩
    exact hy'.mono (fun c hc ↦ by obtain ⟨⟨-, hB⟩, -⟩ := hc; exact ⟨_, hκ, hB⟩)
      (fun c hc ↦ by obtain ⟨⟨-, hB⟩, -⟩ := hc; exact ⟨_, hκ, hB⟩)
      (fun u hu ↦ by obtain ⟨⟨-, hB⟩, -⟩ := hu; exact ⟨_, hκ, hB⟩)
  · cases site
    · refine chamberFunctional_diagTorus_axisLinkReflectAut_mul_nonneg a b m hγ hγγ hm hw hρ M hr
        ?_
      refine isLocalIns_of_mem_closure ?_ hx
      rintro y' ⟨κ, hκ, hy'⟩
      exact hy'.mono (fun c hc ↦ by obtain ⟨-, hC⟩ := hc; exact ⟨_, hκ, hC⟩)
        (fun c hc ↦ by obtain ⟨-, hC⟩ := hc; exact ⟨_, hκ, hC⟩)
        (fun u hu ↦ by obtain ⟨-, hC⟩ := hu; exact ⟨_, hκ, hC⟩)
    · refine chamberFunctional_diagTorus_axisReflectAut_mul_nonneg a b m hγ hγγ hm hw hρ M hr ?_
      refine isLocalIns_of_mem_closure ?_ hx
      rintro y' ⟨κ, hκ, hy'⟩
      exact hy'.mono (fun c hc ↦ by obtain ⟨-, hC⟩ := hc; exact ⟨_, hκ, hC⟩)
        (fun c hc ↦ by obtain ⟨-, hC⟩ := hc; exact ⟨_, hκ, hC⟩)
        (fun u hu ↦ by obtain ⟨-, hC⟩ := hu; exact ⟨_, hκ, hC⟩)

end WallZeroNonneg

end AbelianGauge

namespace AbelianGauge

open LatticeGauge MirrorHeight

/-! ### Reflection positivity at every wall of the frame -/

section EveryWallNonneg

variable (a b m : ℕ) (h : Fin 3 → ℕ) {site oddMinus : Bool} (N : Fin 3 → ℕ)
  {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]

open Classical in
open scoped ComplexOrder in
/-- **Reflection positivity at every wall of each direction of the frame of `D(a, b, 2m)`** for
the products of insertions local in the cells above the wall `l` (`(κᵢ - l) mod 2Nᵢ < Nᵢ`; the
positivity companion of `norm_chamberFunctional_diagTorus_wallReflect_mul_sq_le_of_mem`): the
reflection in the wall `l` is `T_u Θ₀ⁱ T_{-u}`, `u = l vᵢ`, and the translation by whole slabs
keeps the functional of products of cell-local insertions
(`chamberFunctional_diagTorus_conj_mul_eq`)
and moves the cells above the wall `l` to those above the wall `0`. -/
theorem chamberFunctional_diagTorus_wallReflect_mul_nonneg_of_mem (ha : a = N 0 * h 0)
    (hb : b = N 1 * h 1) (hm : m = N 2 * h 2) {v k : Fin 3 → Fin 3 → ℤ}
    (hv : ∀ i, v i 0 - v i 1 = k i 0 * h 0 ∧ v i 0 + v i 1 = k i 1 * h 1 ∧ v i 2 = k i 2 * h 2)
    (hk : ∀ i, k i i = 1) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    (hr : 0 < r) (i : Fin 3) (l : ℕ)
    {x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hx : x ∈ diagTorusCellClosure a b m h site oddMinus N s r
      fun κ ↦ ((κ i - l : ℤ) : ZMod (2 * N i)).val < N i) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ ((MeasureTheory.GibbsMeasure.wallReflect (diagTorusFrameReflectOf a b m s r hγ hγγ
            site oddMinus i)
          (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v i) l x * x) q : _)) := by
  obtain ⟨h₀, h₁, h₂⟩ := hv i
  have hk₀ : (-(fun j ↦ (l : ℤ) * v i j)) 0 - (-(fun j ↦ (l : ℤ) * v i j)) 1 =
      (-((l : ℤ) • k i)) 0 * h 0 := by
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(l : ℤ)) * h₀
  have hk₁ : (-(fun j ↦ (l : ℤ) * v i j)) 0 + (-(fun j ↦ (l : ℤ) * v i j)) 1 =
      (-((l : ℤ) • k i)) 1 * h 1 := by
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(l : ℤ)) * h₁
  have hk₂ : (-(fun j ↦ (l : ℤ) * v i j)) 2 = (-((l : ℤ) • k i)) 2 * h 2 := by
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(l : ℤ)) * h₂
  have hmove : shiftAut (QuotientAddGroup.mk' _ (-(fun j ↦ (l : ℤ) * v i j))) x ∈
      diagTorusCellClosure a b m h site oddMinus N s r fun κ ↦ (κ i : ZMod
          (2 * N i)).val < N i := by
    refine shiftAut_mem_diagTorusCellClosure a b m h N r ha hb hm hk₀ hk₁ hk₂ ?_
    refine diagTorusCellClosure_mono (fun κ hκ ↦ ?_) hx
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hk, mul_one]
    rwa [← sub_eq_add_neg]
  have hdv₀ : (h 0 : ℤ) ∣ (fun j ↦ (l : ℤ) * v i j) 0 - (fun j ↦ (l : ℤ) * v i j) 1 :=
    ⟨l * k i 0, by linear_combination (l : ℤ) * h₀⟩
  have hdv₁ : (h 1 : ℤ) ∣ (fun j ↦ (l : ℤ) * v i j) 0 + (fun j ↦ (l : ℤ) * v i j) 1 :=
    ⟨l * k i 1, by linear_combination (l : ℤ) * h₁⟩
  have hdv₂ : (h 2 : ℤ) ∣ (fun j ↦ (l : ℤ) * v i j) 2 :=
    ⟨l * k i 2, by linear_combination (l : ℤ) * h₂⟩
  have hall := diagTorusCellClosure_mono (fun _ _ ↦ trivial) hmove
  have hΘ := wallReflect_diagTorusFrame_eq a b m r hγ hγγ (site := site) (oddMinus := oddMinus)
      (v := v) i l
  rw [chamberFunctional_diagTorus_conj_mul_eq a b m h N r hγ hγγ ha hb hm hr i hdv₀ hdv₁ hdv₂ hΘ
      hall hall]
  exact chamberFunctional_diagTorus_frameReflect_mul_nonneg_of_mem hγ hγγ ha hb hm hw hρ M hr i
    hmove

end EveryWallNonneg

/-! ### The tilted law at its walls -/

section WallLaw

variable {a b m : ℕ} {N : Fin 3 → ℕ} {h k : ℕ} {A : Fin 3 → ℤ} {oddMinus : Bool} {s : Type*}
  [Fintype s] [DecidableEq s] {r : ℝ}
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [Fintype (torusWallGroup diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)])]
  (hW : 2 * (h : ℤ) ≠ 0)
  (hp : ∀ i, (![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] : Fin 3 → ℤ) i =
    2 * (h : ℤ) * ((k * N i : ℕ) : ℤ))
  (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)) (t : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

open Classical in
/-- **The tilt is the product of its coarse contents**, indexed by `κ ∈ ∏ᵢ ℤ/2Nᵢ`
(`prod_diagArrayCell`). -/
theorem prod_zmod_diagArrayCell [∀ i, NeZero (N i)] :
    ∏ κ : (∀ i, ZMod (2 * N i)), diagArrayCell a b m N h k A oddMinus s r hW hp cO t κ =
      bosonIns s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
        (fun F ↦ NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
          (arrayTilt diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] 2 cO))
            F) := by
  rw [← prod_diagArrayCell hW hp cO t]
  exact (Fintype.prod_equiv (Equiv.piCongrRight fun i ↦ (ZMod.finEquiv (2 * N i)).toEquiv) _ _
    fun κ ↦ rfl).symm

open Classical in
/-- **The reflection in the wall `w` of the direction `c` moves the coarse contents** of the cell
`κ_c` to `2w - 1 - κ_c` (the wall copy from `κ_c` to its mirror, `diagArrayCell_wallCopy`). -/
theorem wallReflect_diagArrayCell [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]
    (hk : 0 < k) {H : ℕ} (hH : H = k * h)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) (c : Fin 3) (w : ℤ)
    (κ : ∀ i, ZMod (2 * N i)) :
    MeasureTheory.GibbsMeasure.wallReflect
        (diagTorusFrameReflectOf a b m s r hγ hγγ false oddMinus c)
        (diagTorusFrameReflectOne a b m s r hγ hγγ false oddMinus (coarseStep H) c) w
        (diagArrayCell a b m N h k A oddMinus s r hW hp cO t κ) =
      diagArrayCell a b m N h k A oddMinus s r hW hp cO t
        (Function.update κ c (2 * (w : ZMod (2 * N c)) - 1 - κ c)) := by
  have hκ : Function.update κ c ((((κ c).val : ℤ)) : ZMod (2 * N c)) = κ := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, Function.update_eq_self]
  have e := diagArrayCell_wallCopy (s := s) (r := r) hW hp cO t hγ hγγ hk hH hA hO c κ
    ((κ c).val : ℤ)
    (2 * w - 1 - ((κ c).val : ℤ))
  rw [hκ] at e
  rw [MeasureTheory.GibbsMeasure.wallReflect_eq_wallCopy _ _ w ((κ c).val : ℤ), e]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one, Int.cast_natCast,
    ZMod.natCast_zmod_val]

open Classical in
/-- **[QED3, eq:diag-wall-factorization] at every wall of the frame** (QED3.tex 31a47c5:2746–2760):
at the wall `w` of the direction `c` of the coarse cells of width `H = kh` of `D(a, b, 2m)`, the
tilt `e^{tV}` is `Φ₊ · Θ_w Φ₊`, `Φ₊` the product of the coarse contents of the cells of the half
period above the wall (`(κ_c - w) mod 2N_c < N_c`) and `Θ_w` the reflection in the wall. -/
theorem bosonIns_arrayTilt_eq_mul_wallReflect [NeZero a] [NeZero b] [NeZero m]
    [∀ i, NeZero (N i)] (hk : 0 < k) {H : ℕ} (hH : H = k * h)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) (c : Fin 3) (w : ℤ) :
    bosonIns s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
        (fun F ↦ NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
          (arrayTilt diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] 2 cO))
            F) =
      (∏ κ : (∀ i, ZMod (2 * N i)) with (κ c - (w : ZMod (2 * N c))).val < N c,
          diagArrayCell a b m N h k A oddMinus s r hW hp cO t κ) *
        MeasureTheory.GibbsMeasure.wallReflect
          (diagTorusFrameReflectOf a b m s r hγ hγγ false oddMinus c)
          (diagTorusFrameReflectOne a b m s r hγ hγγ false oddMinus (coarseStep H) c) w
          (∏ κ : (∀ i, ZMod (2 * N i)) with (κ c - (w : ZMod (2 * N c))).val < N c,
            diagArrayCell a b m N h k A oddMinus s r hW hp cO t κ) := by
  rw [← prod_zmod_diagArrayCell hW hp cO t]
  refine Finset.prod_univ_eq_mul_map_prod_filter
    (MeasureTheory.GibbsMeasure.wallReflect
      (diagTorusFrameReflectOf a b m s r hγ hγγ false oddMinus c)
      (diagTorusFrameReflectOne a b m s r hγ hγγ false oddMinus (coarseStep H) c) w)
    (fun κ ↦ diagArrayCell a b m N h k A oddMinus s r hW hp cO t κ)
    (σ := fun κ ↦ Function.update κ c (2 * (w : ZMod (2 * N c)) - 1 - κ c)) (fun κ ↦ ?_)
    (fun κ ↦ (κ c - (w : ZMod (2 * N c))).val < N c) (fun κ ↦ ?_)
    (fun κ ↦ wallReflect_diagArrayCell hW hp cO t hγ hγγ hk hH hA hO c w κ)
  · change Function.update (Function.update κ c (2 * (w : ZMod (2 * N c)) - 1 - κ c)) c
      (2 * (w : ZMod (2 * N c)) - 1 -
        Function.update κ c (2 * (w : ZMod (2 * N c)) - 1 - κ c) c) = κ
    rw [Function.update_idem, Function.update_self, sub_sub_cancel, Function.update_eq_self]
  · change ¬(Function.update κ c (2 * (w : ZMod (2 * N c)) - 1 - κ c) c -
      (w : ZMod (2 * N c))).val < N c ↔ (κ c - (w : ZMod (2 * N c))).val < N c
    rw [Function.update_self,
      show 2 * (w : ZMod (2 * N c)) - 1 - κ c - w = -1 - (κ c - w) by ring, ZMod.val_neg_one_sub]
    have := (κ c - (w : ZMod (2 * N c))).val_lt
    omega

open Classical in
/-- The coarse content of the cell `κ ∈ ∏ᵢ ℤ/2Nᵢ` is local in the open cell
`((κ₀).val, (κ₁).val, (κ₂).val)` (`diagTorusCellLocalOfWidth_diagArrayCell`). -/
theorem diagTorusCellLocalOfWidth_diagArrayCell_zmod [∀ i, NeZero (N i)] (hk : 0 < k) {H : ℕ}
    (hH : H = k * h) (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    (κ : ∀ i, ZMod (2 * N i)) :
    DiagTorusCellLocalOfWidth a b m ![H, H, H] false oddMinus s r (κ 0).val (κ 1).val (κ 2).val
      (diagArrayCell a b m N h k A oddMinus s r hW hp cO t κ) := by
  have h1 := diagTorusCellLocalOfWidth_diagArrayCell (s := s) (r := r) hW hp cO t hk hH ha hb hm
    hA hsupp
    (fun i ↦ (ZMod.finEquiv (2 * N i)).symm (κ i))
  have e (i : Fin 3) : (((ZMod.finEquiv (2 * N i)).symm (κ i) : Fin (2 * N i)) : ℕ) =
      (κ i).val := by
    conv_rhs => rw [← RingEquiv.apply_symm_apply (ZMod.finEquiv (2 * N i)) (κ i)]
    rw [finEquiv_eq_natCast, ZMod.val_natCast_of_lt (Fin.isLt _)]
  simp only [RingEquiv.apply_symm_apply, e] at h1
  exact h1

open Classical in
/-- The coarse content of `κ` is local in the open cell with the integer indices `(κᵢ).val`. -/
theorem diagTorusCellLocalAt_diagArrayCell [∀ i, NeZero (N i)] (hk : 0 < k) {H : ℕ}
    (hH : H = k * h) (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    (κ : ∀ i, ZMod (2 * N i)) :
    DiagTorusCellLocalAt a b m ![H, H, H] false oddMinus N s r (fun i ↦ ((κ i).val : ℤ))
      (diagArrayCell a b m N h k A oddMinus s r hW hp cO t κ) := by
  have e (i : Fin 3) : ((((κ i).val : ℤ) : ZMod (2 * N i))).val = (κ i).val := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  change DiagTorusCellLocalOfWidth a b m ![H, H, H] false oddMinus s r
    ((((κ 0).val : ℤ) : ZMod (2 * N 0)).val) ((((κ 1).val : ℤ) : ZMod (2 * N 1)).val)
    ((((κ 2).val : ℤ) : ZMod (2 * N 2)).val) _
  rw [e 0, e 1, e 2]
  exact diagTorusCellLocalOfWidth_diagArrayCell_zmod (s := s) (r := r) hW hp cO t hk hH ha hb hm hA
    hsupp κ

open Classical in
/-- **`Φ₊` lives in the cells above the wall**: the product of the coarse contents of the half
period above the wall `w` of the direction `c` is a product of insertions local in the open cells
with `(κ_c - w) mod 2N_c < N_c`. -/
theorem prod_diagArrayCell_mem_diagTorusCellClosure [∀ i, NeZero (N i)] (hk : 0 < k) {H : ℕ}
    (hH : H = k * h) (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    (c : Fin 3) (w : ℤ) :
    (∏ κ : (∀ i, ZMod (2 * N i)) with (κ c - (w : ZMod (2 * N c))).val < N c,
        diagArrayCell a b m N h k A oddMinus s r hW hp cO t κ) ∈
      diagTorusCellClosure a b m ![H, H, H] false oddMinus N s r
        fun κ ↦ ((κ c - w : ℤ) : ZMod (2 * N c)).val < N c := by
  refine Submonoid.prod_mem _ fun κ hκ ↦ mem_diagTorusCellClosure (κ := fun i ↦ ((κ i).val : ℤ))
    ?_ (diagTorusCellLocalAt_diagArrayCell (s := s) (r := r) hW hp cO t hk hH ha hb hm hA hsupp κ)
  have hκ' := (Finset.mem_filter.1 hκ).2
  change ((((κ c).val : ℤ) - w : ℤ) : ZMod (2 * N c)).val < N c
  rwa [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]

include hW hp in
open Classical in
open scoped ComplexOrder in
/-- **[QED3, eq:diag-tilted-positive-form], positivity, at every wall of the frame** (QED3.tex
31a47c5:2765–2776, as used at :4050–4057): with the tilt `e^{tV}` of the coarse cells of width
`H = kh` (any `k ≥ 1`; `k = 1` reaches every wall of the source's cells),
`0 ≤ Z_D[e^{tV} · Θ_l x · x]` at the wall `l` of each direction `c`, for the products `x` of even
insertions local in the open cells of the half period above the wall: `e^{tV} = Φ₊ Θ_l Φ₊`
(`bosonIns_arrayTilt_eq_mul_wallReflect`), so the numerator is `Z_D[Θ_l(Φ₊ x) · Φ₊ x]`
(`chamberFunctional_diagTorus_wallReflect_mul_nonneg_of_mem`). -/
theorem chamberFunctional_diagTorus_arrayTilt_wallReflect_mul_nonneg_of_mem [NeZero a]
    [NeZero b] [NeZero m] [∀ i, NeZero (N i)] (hk : 0 < k) {H : ℕ} (hH : H = k * h)
    (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) (c : Fin 3) (l : ℕ)
    {x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hx : x ∈ diagTorusCellClosure a b m ![H, H, H] false oddMinus N s r
      fun κ ↦ ((κ c - l : ℤ) : ZMod (2 * N c)).val < N c) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ ((bosonIns s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
          (fun F ↦ NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
            (arrayTilt diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] 2 cO))
              F) *
          (MeasureTheory.GibbsMeasure.wallReflect
            (diagTorusFrameReflectOf a b m s r hγ hγγ false oddMinus c)
            (diagTorusFrameReflectOne a b m s r hγ hγγ false oddMinus (coarseStep H) c) l x *
              x)) q : _)) := by
  rw [bosonIns_arrayTilt_eq_mul_wallReflect hW hp cO t hγ hγγ hk hH hA hO c l,
    mul_map_mul_map_mul_eq]
  exact chamberFunctional_diagTorus_wallReflect_mul_nonneg_of_mem a b m ![H, H, H] N r hγ hγγ ha
    hb hm (v := coarseStep H) (k := coarseStepIndex)
    (fun i ↦ by fin_cases i <;> simp [coarseStep, coarseStepIndex])
    (fun i ↦ by fin_cases i <;> rfl) hw hρ M hr c l
    (Submonoid.mul_mem _ (prod_diagArrayCell_mem_diagTorusCellClosure (s := s) (r := r) hW hp cO t
      hk hH ha hb hm hA
      hsupp c l) hx)

end WallLaw

end AbelianGauge

namespace AbelianGauge

open LatticeGauge MirrorHeight

section WallLawHalf

variable {a b m : ℕ} {N : Fin 3 → ℕ} {h k : ℕ} {A : Fin 3 → ℤ} {oddMinus : Bool} {s : Type*}
  [Fintype s] [DecidableEq s] {r : ℝ}
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [Fintype (torusWallGroup diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)])]
  (hW : 2 * (h : ℤ) ≠ 0)
  (hp : ∀ i, (![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] : Fin 3 → ℤ) i =
    2 * (h : ℤ) * ((k * N i : ℕ) : ℤ))
  (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)) (t : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

open Classical in
/-- **`Φ₊` at the wall `ℓ₋ = -1` (`oddMinus`) or `ℓ₋ = 0` is local in the open upper half-period
slab** `0 < ℓ₋ - o < a` (`a = N₀ H`). -/
theorem isLocalIns_prod_diagArrayCell_diagHalfSlab [∀ i, NeZero (N i)] (hk : 0 < k) {H : ℕ}
    (hH : H = k * h) (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) :
    IsLocalIns
      (diagSlabCellsAt (dvd_sub_of_mem_diagTorus a b (2 * m)) (bif oddMinus then -1 else 0) a 0)
      (diagSlabCellsAt (dvd_sub_of_mem_diagTorus a b (2 * m)) (bif oddMinus then -1 else 0) a 0)
      (diagSlabSitesAt (dvd_sub_of_mem_diagTorus a b (2 * m)) (bif oddMinus then -1 else 0) a 0)
      (∏ κ : (∀ i, ZMod (2 * N i)) with (κ 0 - ((0 : ℤ) : ZMod (2 * N 0))).val < N 0,
        diagArrayCell a b m N h k A oddMinus s r hW hp cO t κ) := by
  refine isLocalIns_prod_of_forall _ fun κ hκ ↦ ?_
  have hκ' : (κ 0).val + 1 ≤ N 0 := by
    have := (Finset.mem_filter.1 hκ).2
    rw [Int.cast_zero, sub_zero] at this
    omega
  have hC (k' : ℕ) := diagSlabCellsAt_subset_zero (Γ := diagTorus a b ((2 * m : ℕ) : ℤ))
    (dvd_sub_of_mem_diagTorus a b (2 * m)) (bif oddMinus then -1 else 0) (h := H) (k := k') hκ'
  have hS := diagSlabSitesAt_subset_zero (dvd_sub_of_mem_diagTorus a b (2 * m))
    (bif oddMinus then -1 else 0) (h := H) hκ'
  rw [← ha] at hS
  exact (diagTorusCellLocalOfWidth_diagArrayCell_zmod (s := s) (r := r) hW hp cO t hk hH ha hb hm
    hA hsupp κ).mono
    (fun c hc ↦ by have := hC 1; rw [← ha] at this; exact this hc.1.1)
    (fun c hc ↦ by have := hC (1 + 1); rw [← ha] at this; exact this hc.1.1)
    (by exact fun u hu ↦ hS hu.1.1)

open Classical in
/-- **`Φ₊` at the wall `ℓ₊ = 0` is local in the open upper half-period slab** `0 < ℓ₊ < b`
(`b = N₁ H`). -/
theorem isLocalIns_prod_diagArrayCell_antidiagHalfSlab [∀ i, NeZero (N i)] (hk : 0 < k)
    {H : ℕ} (hH : H = k * h) (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) :
    IsLocalIns (antidiagSlabCells (dvd_add_of_mem_diagTorus a b (2 * m)) b 0)
      (antidiagSlabCells (dvd_add_of_mem_diagTorus a b (2 * m)) b 0)
      (antidiagSlabSites (dvd_add_of_mem_diagTorus a b (2 * m)) b 0)
      (∏ κ : (∀ i, ZMod (2 * N i)) with (κ 1 - ((0 : ℤ) : ZMod (2 * N 1))).val < N 1,
        diagArrayCell a b m N h k A oddMinus s r hW hp cO t κ) := by
  refine isLocalIns_prod_of_forall _ fun κ hκ ↦ ?_
  have hκ' : (κ 1).val + 1 ≤ N 1 := by
    have := (Finset.mem_filter.1 hκ).2
    rw [Int.cast_zero, sub_zero] at this
    omega
  have hC (k' : ℕ) := antidiagSlabCells_subset_zero (Γ := diagTorus a b ((2 * m : ℕ) : ℤ))
    (dvd_add_of_mem_diagTorus a b (2 * m)) (h := H) (k := k') hκ'
  have hS := antidiagSlabSites_subset_zero (dvd_add_of_mem_diagTorus a b (2 * m)) (h := H) hκ'
  rw [← hb] at hS
  exact (diagTorusCellLocalOfWidth_diagArrayCell_zmod (s := s) (r := r) hW hp cO t hk hH ha hb hm
    hA hsupp κ).mono
    (fun c hc ↦ by have := hC 1; rw [← hb] at this; exact this hc.1.2)
    (fun c hc ↦ by have := hC (1 + 1); rw [← hb] at this; exact this hc.1.2)
    (by exact fun u hu ↦ hS hu.1.2)

open Classical in
/-- **`Φ₊` at the link plane `x₂ = -1/2` is local in the open upper half-period link slab**
`0 ≤ x₂ ≤ m - 1` (`m = N₂ H`). -/
theorem isLocalIns_prod_diagArrayCell_axisLinkHalfSlab [∀ i, NeZero (N i)] (hk : 0 < k)
    {H : ℕ} (hH : H = k * h) (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) :
    IsLocalIns (axisLinkSlabCells (dvd_two_of_mem_diagTorus a b (2 * m)) m 0)
      (axisLinkSlabCells (dvd_two_of_mem_diagTorus a b (2 * m)) m 0)
      (axisLinkSlabSites (dvd_two_of_mem_diagTorus a b (2 * m)) m 0)
      (∏ κ : (∀ i, ZMod (2 * N i)) with (κ 2 - ((0 : ℤ) : ZMod (2 * N 2))).val < N 2,
        diagArrayCell a b m N h k A oddMinus s r hW hp cO t κ) := by
  refine isLocalIns_prod_of_forall _ fun κ hκ ↦ ?_
  have hκ' : (κ 2).val + 1 ≤ N 2 := by
    have := (Finset.mem_filter.1 hκ).2
    rw [Int.cast_zero, sub_zero] at this
    omega
  have hC (k' : ℕ) := axisKindSlabCells_subset_zero (Γ := diagTorus a b ((2 * m : ℕ) : ℤ))
    (dvd_two_of_mem_diagTorus a b (2 * m)) false (h := H) (k := k') hκ'
  have hS := axisKindSlabSites_subset_zero (dvd_two_of_mem_diagTorus a b (2 * m)) false
    (h := H) hκ'
  rw [← hm] at hS
  exact (diagTorusCellLocalOfWidth_diagArrayCell_zmod (s := s) (r := r) hW hp cO t hk hH ha hb hm
    hA hsupp κ).mono
    (fun c hc ↦ by have := hC 1; rw [← hm] at this; exact this hc.2)
    (fun c hc ↦ by have := hC (1 + 1); rw [← hm] at this; exact this hc.2)
    (by exact fun u hu ↦ hS hu.2)

include hW hp in
open Classical in
open scoped ComplexOrder in
/-- **[QED3, eq:diag-tilted-positive-form], positivity, at the diagonal wall `ℓ₋ = 0`** (or
`ℓ₋ = -1`, `oddMinus`; QED3.tex 31a47c5:2765–2776, as used at :4050–4057): for every even
insertion `x` local in the open upper half-period slab `0 < ℓ₋ - o < a` of `D(a, b, 2m)`,
`0 ≤ Z_D[e^{tV} · Θ x · x]`, `Θ` the reflection in the wall. `e^{tV} = Φ₊ Θ Φ₊`
(`bosonIns_arrayTilt_eq_mul_wallReflect` at the wall `0`), `Φ₊ x` is local in the half-period
slab (`isLocalIns_prod_diagArrayCell_diagHalfSlab`), and the numerator is `Z_D[Θ(Φ₊x) · Φ₊x]`
(`chamberFunctional_diagTorus_diagReflectAutAt_mul_nonneg` with one slab of width `a`). -/
theorem chamberFunctional_diagTorus_arrayTilt_diagReflectAutAt_mul_nonneg [NeZero a]
    [NeZero b] [NeZero m] [∀ i, NeZero (N i)] (hk : 0 < k) {H : ℕ} (hH : H = k * h)
    (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    {x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hx : IsLocalIns
      (diagSlabCellsAt (dvd_sub_of_mem_diagTorus a b (2 * m)) (bif oddMinus then -1 else 0) a 0)
      (diagSlabCellsAt (dvd_sub_of_mem_diagTorus a b (2 * m)) (bif oddMinus then -1 else 0) a 0)
      (diagSlabSitesAt (dvd_sub_of_mem_diagTorus a b (2 * m)) (bif oddMinus then -1 else 0) a 0)
      x) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ ((bosonIns s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
          (fun F ↦ NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
            (arrayTilt diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] 2 cO))
              F) *
          (diagReflectAutAt (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
            (dvd_sub_of_mem_diagTorus a b (2 * m)) hγ hγγ (bif oddMinus then -1 else 0) x *
              x)) q : _)) := by
  have e := bosonIns_arrayTilt_eq_mul_wallReflect (s := s) (r := r) hW hp cO t hγ hγγ hk hH hA
    hO 0 0
  rw [MeasureTheory.GibbsMeasure.wallReflect_zero] at e
  rw [e, show diagTorusFrameReflectOf a b m s r hγ hγγ false oddMinus 0 =
      diagReflectAutAt (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) hγ hγγ (bif oddMinus then -1 else 0) from rfl,
    mul_map_mul_map_mul_eq]
  refine chamberFunctional_diagTorus_diagReflectAutAt_mul_nonneg hγ hγγ (g := a) (K := 1)
    (one_mul a).symm hw hρ M hr ?_
  refine ((isLocalIns_prod_diagArrayCell_diagHalfSlab (s := s) (r := r) hW hp cO t hk hH ha hb
    hm hA hsupp).mul hx).mono ?_ ?_ ?_
  all_goals exact Set.union_subset (fun c hc ↦ ⟨0, le_rfl, hc⟩) fun c hc ↦ ⟨0, le_rfl, hc⟩

include hW hp in
open Classical in
open scoped ComplexOrder in
/-- **[QED3, eq:diag-tilted-positive-form], positivity, at the antidiagonal wall `ℓ₊ = 0`**
(QED3.tex 31a47c5:2765–2776): for every even insertion `x` local in the open upper half-period
slab `0 < ℓ₊ < b` of `D(a, b, 2m)`, `0 ≤ Z_D[e^{tV} · Θ₊ x · x]`. -/
theorem chamberFunctional_diagTorus_arrayTilt_antidiagReflectAut_mul_nonneg [NeZero a]
    [NeZero b] [NeZero m] [∀ i, NeZero (N i)] (hk : 0 < k) {H : ℕ} (hH : H = k * h)
    (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    {x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hx : IsLocalIns (antidiagSlabCells (dvd_add_of_mem_diagTorus a b (2 * m)) b 0)
      (antidiagSlabCells (dvd_add_of_mem_diagTorus a b (2 * m)) b 0)
      (antidiagSlabSites (dvd_add_of_mem_diagTorus a b (2 * m)) b 0) x) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ ((bosonIns s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
          (fun F ↦ NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
            (arrayTilt diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] 2 cO))
              F) *
          (antidiagReflectAut a b (2 * m) s hγ hγγ r x * x)) q : _)) := by
  have e := bosonIns_arrayTilt_eq_mul_wallReflect (s := s) (r := r) hW hp cO t hγ hγγ hk hH hA
    hO 1 0
  rw [MeasureTheory.GibbsMeasure.wallReflect_zero] at e
  rw [e, show diagTorusFrameReflectOf a b m s r hγ hγγ false oddMinus 1 =
      antidiagReflectAut a b (2 * m) s hγ hγγ r from rfl, mul_map_mul_map_mul_eq]
  refine chamberFunctional_diagTorus_antidiagReflectAut_mul_nonneg hγ hγγ (g := b) (K := 1)
    (one_mul b).symm hw hρ M hr ?_
  refine ((isLocalIns_prod_diagArrayCell_antidiagHalfSlab (s := s) (r := r) hW hp cO t hk hH ha hb
    hm hA hsupp).mul hx).mono ?_ ?_ ?_
  all_goals exact Set.union_subset (fun c hc ↦ ⟨0, le_rfl, hc⟩) fun c hc ↦ ⟨0, le_rfl, hc⟩

include hW hp in
open Classical in
open scoped ComplexOrder in
/-- **[QED3, eq:diag-tilted-positive-form], positivity, at the link wall `x₂ = -1/2`**
(QED3.tex 31a47c5:2765–2776, `c₃ ∈ ℤ + ½`): for every even insertion `x` local in the open upper
half-period link slab `0 ≤ x₂ ≤ m - 1` of `D(a, b, 2m)`, `0 ≤ Z_D[e^{tV} · Θ₂ x · x]`. -/
theorem chamberFunctional_diagTorus_arrayTilt_axisLinkReflectAut_mul_nonneg [NeZero a]
    [NeZero b] [NeZero m] [∀ i, NeZero (N i)] (hk : 0 < k) {H : ℕ} (hH : H = k * h)
    (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![bif oddMinus then -2 else 0, 0, -1] : Fin 3 → ℤ) i - A i)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    {x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hx : IsLocalIns (axisLinkSlabCells (dvd_two_of_mem_diagTorus a b (2 * m)) m 0)
      (axisLinkSlabCells (dvd_two_of_mem_diagTorus a b (2 * m)) m 0)
      (axisLinkSlabSites (dvd_two_of_mem_diagTorus a b (2 * m)) m 0) x) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ ((bosonIns s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
          (fun F ↦ NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
            (arrayTilt diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] 2 cO))
              F) *
          (axisLinkReflectAut (m := m) (map_diagTorus_axisNeg a b (2 * m))
            (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ x *
              x)) q : _)) := by
  have e := bosonIns_arrayTilt_eq_mul_wallReflect (s := s) (r := r) hW hp cO t hγ hγγ hk hH hA
    hO 2 0
  rw [MeasureTheory.GibbsMeasure.wallReflect_zero] at e
  rw [e, show diagTorusFrameReflectOf a b m s r hγ hγγ false oddMinus 2 =
      axisLinkReflectAut (m := m) (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ from rfl,
    mul_map_mul_map_mul_eq]
  refine chamberFunctional_diagTorus_axisLinkReflectAut_mul_nonneg a b m hγ hγγ (h := m) (K := 1)
    (one_mul m).symm hw hρ M hr ?_
  refine ((isLocalIns_prod_diagArrayCell_axisLinkHalfSlab (s := s) (r := r) hW hp cO t hk hH ha hb
    hm hA hsupp).mul hx).mono ?_ ?_ ?_
  all_goals exact Set.union_subset (fun c hc ↦ ⟨0, le_rfl, hc⟩) fun c hc ↦ ⟨0, le_rfl, hc⟩

end WallLawHalf

end AbelianGauge

namespace AbelianGauge

/-- **The frame data of the wall law are satisfiable with a nonzero tilt** (the witness of the
hypotheses `hp`, `hA`, `ha`, `hb`, `hm`, `hsupp` of `bosonIns_arrayTilt_eq_mul_wallReflect` and
of the positivity theorems): `h = 32`, `k = 1`, `H = 32`, `A = (0, 0, -1)`, `oddMinus = false`,
`N = (2^i, 2^{i+1}, 2^i)` on `D(2^{i+5}, 2·2^{i+5}, 2·2^{i+5})` (the diagonal tori `D_i` of
`diagTorusSideWitness`), and the plaquette `p` of the `01`-plane at `(8, 0, 8)` in the base cell,
so `O = e^{iF_p}` (`cO = δ_{1_p}`) satisfies `hsupp`. -/
theorem wallLawWitness (i : ℕ) :
    (∀ j, (![2 * ((2 ^ (i + 5) : ℕ) : ℤ), 2 * ((2 * 2 ^ (i + 5) : ℕ) : ℤ),
        ((2 * 2 ^ (i + 5) : ℕ) : ℤ)] : Fin 3 → ℤ) j =
      2 * ((32 : ℕ) : ℤ) * ((1 * (![2 ^ i, 2 ^ (i + 1), 2 ^ i] : Fin 3 → ℕ) j : ℕ) : ℤ)) ∧
    (∀ j, 2 * ((32 : ℕ) : ℤ) ∣
      (![bif false then -2 else 0, 0, -1] : Fin 3 → ℤ) j - (![0, 0, -1] : Fin 3 → ℤ) j) ∧
    2 ^ (i + 5) = (![2 ^ i, 2 ^ (i + 1), 2 ^ i] : Fin 3 → ℕ) 0 * 32 ∧
    2 * 2 ^ (i + 5) = (![2 ^ i, 2 ^ (i + 1), 2 ^ i] : Fin 3 → ℕ) 1 * 32 ∧
    2 ^ (i + 5) = (![2 ^ i, 2 ^ (i + 1), 2 ^ i] : Fin 3 → ℕ) 2 * 32 ∧
    ∀ β ∈ (AddMonoidAlgebra.single (Finsupp.single
        (⟨![8, 0, 8], Set.powersetCard.ofCard (s := {0, 1}) rfl⟩ :
          CubicalCell (Fin 3 → ℤ) (Fin 3) 2) (1 : ℝ)) (1 : ℂ)).coeff.support,
      ∀ c ∈ β.support, c ∈ frameCell diagFrame ![0, 0, -1] (2 * ((32 : ℕ) : ℤ)) 0 2 := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, by simp [pow_add], by simp [pow_add]; ring, by simp [pow_add],
    fun β hβ c hc ↦ ?_⟩
  · fin_cases j <;> simp [pow_add] <;> ring
  · fin_cases j <;> simp
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.mem_support_single] at hβ
    rw [hβ.1, Finsupp.mem_support_single] at hc
    rw [hc.1]
    have h0 : (0 : Fin 3) ∈ ((⟨![8, 0, 8], Set.powersetCard.ofCard (s := {0, 1}) rfl⟩ :
        CubicalCell (Fin 3 → ℤ) (Fin 3) 2).dirs : Finset (Fin 3)) := by decide
    have h1 : (1 : Fin 3) ∈ ((⟨![8, 0, 8], Set.powersetCard.ofCard (s := {0, 1}) rfl⟩ :
        CubicalCell (Fin 3 → ℤ) (Fin 3) 2).dirs : Finset (Fin 3)) := by decide
    have h2 : (2 : Fin 3) ∉ ((⟨![8, 0, 8], Set.powersetCard.ofCard (s := {0, 1}) rfl⟩ :
        CubicalCell (Fin 3 → ℤ) (Fin 3) 2).dirs : Finset (Fin 3)) := by decide
    intro a
    fin_cases a <;> refine ⟨?_, ?_⟩ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cellMin_diagFrame_zero,
        cellMax_diagFrame_zero, cellMin_diagFrame_one, cellMax_diagFrame_one,
        cellMin_diagFrame_two, cellMax_diagFrame_two, h0, h1, h2, ite_true, ite_false] <;>
      simp

end AbelianGauge

namespace AbelianGauge

open LatticeGauge MirrorHeight

/-! ### The tilted curvature law of `D(a, b, 2m)` at the wall `ℓ₋ = 0` -/

section TiltedWallLaw

variable {a b m : ℕ} {N : Fin 3 → ℕ} {h k : ℕ} {A : Fin 3 → ℤ}
  [Fintype (torusWallGroup diagFrame A (2 * h) ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)])]
  (hW : 2 * (h : ℤ) ≠ 0)
  (hp : ∀ i, (![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] : Fin 3 → ℤ) i =
    2 * (h : ℤ) * ((k * N i : ℕ) : ℤ))
  (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))

/-- **The open half-period slab above `ℓ₋ = 0` consists of upper cells** of the diagonal mirror
`x₀ - x₁ = 0` of `ℤ³ ⧸ Γ` (`ℓ₋` of half period `m'`). -/
theorem diagSlabCellsAt_zero_subset_diagonalUpperCells {Γ : AddSubgroup (Fin 3 → ℤ)} {m' : ℕ}
    [NeZero m'] (hdvd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ 0 - γ 1) {l : ℕ} :
    (diagSlabCellsAt hdvd 0 m' 0 : Set (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) l)) ⊆
      diagonalUpperCells 0 1 0 hdvd l := by
  classical
  rintro c ⟨i, hi1, hih, hc⟩
  set tτ : ℕ := if (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0 with htτ
  set tσ : ℕ := if (1 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0 with htσ
  have hv : (diagCoord 0 1 0 hdvd c.site).val = i + tσ := by
    rw [hc, zero_mul, zero_add]
    exact ZMod.val_natCast_of_lt (by omega)
  refine ⟨by rw [hv]; omega, fun h1 ↦ ?_, fun h0 ↦ ?_, fun h0 h1 ↦ ?_⟩
  · rw [hv]; omega
  · have : tτ = 1 := by simp [htτ, h0]
    rw [hv]; omega
  · have : tτ = 0 := by simp [htτ, h0]
    have : tσ = 0 := by simp [htσ, h1]
    rw [hv]; omega

include hW in
open Classical in
/-- **The reflection in the wall `ℓ₋ = 0` moves the parts of the folded array**:
`foldOn (copies in κ) (θ* u) = foldOn (copies in κ[0 := -1 - κ₀]) u`, `θ` the reflection
`x ↦ (x₁, x₀, x₂)` of `D(a, b, 2m)` (a wall element of the cells with `A₀ ≡ 0 mod 2h`). -/
theorem foldOn_coarseCopies_diagRefl [∀ i, NeZero (N i)] (hk : 0 < k)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![0, 0, -1] : Fin 3 → ℤ) i - A i) (κ : ∀ i, ZMod (2 * N i))
    (u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) 2 → ℝ) :
    foldOn 2 cO (coarseCopies (A := A) exists_ne_zero_diagFrame hW hp
        (fun i ↦ ((![0, 0, -1] : Fin 3 → ℤ) i - A i) / (2 * h)) κ)
        (pullback (R := ℝ) (diagRefl 0 1 0 fun _ h ↦ comp_swap_mem_of_dvd
          (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m)) h)
          (Equiv.swap 0 1) 1 (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin 3 → Fin 3 → ℤ)) 2 u) =
      foldOn 2 cO (coarseCopies (A := A) exists_ne_zero_diagFrame hW hp
        (fun i ↦ ((![0, 0, -1] : Fin 3 → ℤ) i - A i) / (2 * h))
          (Function.update κ 0 (-1 - κ 0))) u := by
  have hθ : IsWallElement diagFrame A (2 * h)
      (dirs (ofIsometry (Equiv.swap 0 1) 1 (Pi.single 0 0 - Pi.single 1 0)))
      (signs (ofIsometry (Equiv.swap 0 1) 1 (Pi.single 0 0 - Pi.single 1 0)))
      (translationPart (ofIsometry (Equiv.swap 0 1) 1 (Pi.single 0 0 - Pi.single 1 0)))
      ![-1, 1, 1] ![2 * (((![0, 0, -1] : Fin 3 → ℤ) 0 - A 0) / (2 * h)), 0, 0] := by
    rw [dirs_ofIsometry, signs_ofIsometry, translationPart_ofIsometry]
    refine isWallElement_diagonalPlane ?_
    have := d_eq_of_dvd hA 0
    simp at this ⊢
    linarith
  have hu : pullback (R := ℝ) (diagRefl 0 1 0 fun _ h ↦ comp_swap_mem_of_dvd
      (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m)) h)
      (Equiv.swap 0 1) 1 (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin 3 → Fin 3 → ℤ)) 2 u =
      torusAct 2 (QuotientGroup.mk ⟨ofIsometry (Equiv.swap 0 1) 1 (Pi.single 0 0 - Pi.single 1 0),
        mem_wallGroup_iff.2 ⟨_, _, hθ⟩⟩ : torusWallGroup diagFrame A (2 * h)
          ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)]) u := by
    refine (pullback_eq_torusPull (Γ := diagTorus a b ((2 * m : ℕ) : ℤ)) _
      (fun _ hv ↦ smul_mem_frameLattice (mem_wallGroup_iff.2 ⟨_, _, hθ⟩) hv) (fun y ↦ ?_)
      (dirs_ofIsometry _ _ _).symm (signs_ofIsometry _ _ _).symm 2 u).trans rfl
    rw [diagRefl_mk, ofIsometry_smul, isometry_apply]
    congr 1
    funext i
    fin_cases i <;> simp [signedPerm_apply, Equiv.swap_apply_def]
  have hS : (coarseCopies (A := A) exists_ne_zero_diagFrame hW hp
      (fun i ↦ ((![0, 0, -1] : Fin 3 → ℤ) i - A i) / (2 * h)) κ).map
      (Equiv.mulLeft (QuotientGroup.mk ⟨ofIsometry (Equiv.swap 0 1) 1
        (Pi.single 0 0 - Pi.single 1 0), mem_wallGroup_iff.2 ⟨_, _, hθ⟩⟩ :
          torusWallGroup diagFrame A (2 * h)
            ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)])).toEmbedding =
      coarseCopies (A := A) exists_ne_zero_diagFrame hW hp
        (fun i ↦ ((![0, 0, -1] : Fin 3 → ℤ) i - A i) / (2 * h))
          (Function.update κ 0 (-1 - κ 0)) := by
    rw [map_mulLeft_coarseCopies (A := A) exists_ne_zero_diagFrame hW hp _ hk _ hθ
      (μ := 0) (fun i ↦ by fin_cases i <;> simp) κ]
    congr 1
    funext i
    fin_cases i <;> simp [layerImage_one, layerImage_neg_one, Function.update]
    all_goals ring
  rw [hu]
  exact (foldOn_torusAct 2 cO _ _ u).trans (congrArg (fun S ↦ foldOn 2 cO S u) hS)

/-- The reflection `κ₀ ↦ -1 - κ₀` of the coarse indices is an involution. -/
theorem update_neg_one_sub_update {N : Fin 3 → ℕ} (κ : ∀ i, ZMod (2 * N i)) :
    Function.update (Function.update κ 0 (-1 - κ 0)) 0
      (-1 - Function.update κ 0 (-1 - κ 0) 0) = κ := by
  rw [Function.update_idem, Function.update_self, sub_sub_cancel, Function.update_eq_self]

include hW in
open Classical in
/-- **The folded array is the sum of its coarse parts**, `V = ∑_κ foldOn (copies in κ)`. -/
theorem torusFold_eq_sum_foldOn [∀ i, NeZero (N i)]
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) 2 → ℝ) :
    ((torusFold A (2 * h) 2 O u : ℝ) : ℂ) = ∑ κ : (∀ i, ZMod (2 * N i)),
      foldOn 2 cO (coarseCopies (A := A) exists_ne_zero_diagFrame hW hp
        (fun i ↦ ((![0, 0, -1] : Fin 3 → ℤ) i - A i) / (2 * h)) κ) u := by
  refine ((lift_arrayTilt_eq_torusFold 2 cO hO u).symm.trans
    (lift_arrayTilt_eq_sum_foldOn (torusCoarseIndex (A := A) exists_ne_zero_diagFrame hW hp
      (fun i ↦ ((![0, 0, -1] : Fin 3 → ℤ) i - A i) / (2 * h))) 2 cO u)).trans
    (Finset.sum_congr rfl fun κ _ ↦ congrArg (fun S ↦ foldOn 2 cO S u) ?_)
  rw [coarseCopies]
  congr

include hW in
open Classical in
/-- **The folded array splits at the wall `ℓ₋ = 0`** (the scalar form of
eq:diag-wall-factorization, QED3.tex 31a47c5:2758–2760): `V = H₊ + H₊ ∘ θ*`,
`H₊ = Re ∑_{κ₀ < N₀} foldOn (copies in κ)` the part of the array in the half period above the
wall. -/
theorem torusFold_eq_add_diagRefl [∀ i, NeZero (N i)] (hk : 0 < k)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![0, 0, -1] : Fin 3 → ℤ) i - A i)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) 2 → ℝ) :
    torusFold A (2 * h) 2 O u =
      (∑ κ : (∀ i, ZMod (2 * N i)) with (κ 0).val < N 0,
        foldOn 2 cO (coarseCopies (A := A) exists_ne_zero_diagFrame hW hp
          (fun i ↦ ((![0, 0, -1] : Fin 3 → ℤ) i - A i) / (2 * h)) κ) u).re +
      (∑ κ : (∀ i, ZMod (2 * N i)) with (κ 0).val < N 0,
        foldOn 2 cO (coarseCopies (A := A) exists_ne_zero_diagFrame hW hp
          (fun i ↦ ((![0, 0, -1] : Fin 3 → ℤ) i - A i) / (2 * h)) κ)
          (pullback (R := ℝ) (diagRefl 0 1 0 fun _ h ↦ comp_swap_mem_of_dvd
            (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m)) h)
            (Equiv.swap 0 1) 1 (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin 3 → Fin 3 → ℤ))
              2 u)).re := by
  have hlow : ∑ κ : (∀ i, ZMod (2 * N i)) with ¬(κ 0).val < N 0,
      foldOn 2 cO (coarseCopies (A := A) exists_ne_zero_diagFrame hW hp
        (fun i ↦ ((![0, 0, -1] : Fin 3 → ℤ) i - A i) / (2 * h)) κ) u =
      ∑ κ : (∀ i, ZMod (2 * N i)) with (κ 0).val < N 0,
        foldOn 2 cO (coarseCopies (A := A) exists_ne_zero_diagFrame hW hp
          (fun i ↦ ((![0, 0, -1] : Fin 3 → ℤ) i - A i) / (2 * h)) κ)
          (pullback (R := ℝ) (diagRefl 0 1 0 fun _ h ↦ comp_swap_mem_of_dvd
            (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m)) h)
            (Equiv.swap 0 1) 1 (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin 3 → Fin 3 → ℤ))
              2 u) := by
    have hσ := update_neg_one_sub_update (N := N)
    refine Finset.sum_nbij' (fun κ ↦ Function.update κ 0 (-1 - κ 0))
      (fun κ ↦ Function.update κ 0 (-1 - κ 0)) (fun κ hκ ↦ ?_) (fun κ hκ ↦ ?_)
      (fun κ _ ↦ hσ κ) (fun κ _ ↦ hσ κ) fun κ _ ↦ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ ⊢
      rw [Function.update_self, ZMod.val_neg_one_sub]
      have := (κ 0).val_lt
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ ⊢
      rw [Function.update_self, ZMod.val_neg_one_sub]
      have := (κ 0).val_lt
      omega
    · rw [foldOn_coarseCopies_diagRefl hW hp cO hk hA, hσ]
  rw [← Complex.ofReal_re (torusFold A (2 * h) 2 O u), torusFold_eq_sum_foldOn hW hp cO hO u,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun κ : (∀ i, ZMod (2 * N i)) ↦
      (κ 0).val < N 0), hlow, Complex.add_re]

include hW hp in
open Classical in
/-- **The folded array is invariant under the wall reflection `x ↦ (x₁, x₀, x₂)`.** -/
theorem torusFold_diagRefl [∀ i, NeZero (N i)] (hk : 0 < k)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![0, 0, -1] : Fin 3 → ℤ) i - A i)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) 2 → ℝ) :
    torusFold A (2 * h) 2 O (pullback (R := ℝ) (diagRefl 0 1 0 fun _ h ↦ comp_swap_mem_of_dvd
      (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m)) h)
      (Equiv.swap 0 1) 1 (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin 3 → Fin 3 → ℤ)) 2 u) =
      torusFold A (2 * h) 2 O u := by
  have hσ : Function.Involutive fun κ : (∀ i, ZMod (2 * N i)) ↦ Function.update κ 0 (-1 - κ 0) :=
    update_neg_one_sub_update
  apply Complex.ofReal_injective
  rw [torusFold_eq_sum_foldOn hW hp cO hO, torusFold_eq_sum_foldOn hW hp cO hO]
  simp_rw [foldOn_coarseCopies_diagRefl hW hp cO hk hA]
  exact Fintype.sum_equiv hσ.toPerm _ _ fun κ ↦ rfl

include hW hp in
open Classical in
/-- **[QED3, eq:diag-tilted-positive-form] for the tilted curvature law of `D(a, b, 2m)` at the
wall `ℓ₋ = 0`** (QED3.tex 31a47c5:2765–2776, the bosonic form used at :4050–4057 and
:2789–2810): the field-strength law of `chamberLaw` with the antiperiodic background, tilted by
`t V`, `V` the whole-torus array of a real `O` in the base cell of the cells with `A₀ ≡ 0`,
`A₁ ≡ 0`, `A₂ ≡ -1 mod 2h`, is reflection positive at the mirror `x₀ - x₁ = 0` on the observables of
the upper cells. `V = H₊ + H₊ ∘ θ*` (`torusFold_eq_add_diagRefl`) with `H₊` bounded and local in
the open half-period slab above the wall, so `RandomField.IsReflectionPositive.tilted` applies to
the reflection positivity of the untilted law
(`isReflectionPositiveOn_chamberLaw_diagTorusBackground`). -/
theorem isReflectionPositive_tilted_chamberLaw_diagTorus [NeZero a] [NeZero b] [NeZero m]
    [∀ i, NeZero (N i)] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
    {s : Type*} [Fintype s] [DecidableEq s] {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r) (hk : 0 < k)
    {H : ℕ} (hH : H = k * h) (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![0, 0, -1] : Fin 3 → ℤ) i - A i)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) (t : ℝ) :
    RandomField.IsReflectionPositive
      (((chamberLaw (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) σ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r).map (fieldStrength _ r 1)).tilted
          fun F ↦ t * torusFold A (2 * h) 2 O F)
      (pullback (R := ℝ) (diagRefl 0 1 0 fun _ h ↦ comp_swap_mem_of_dvd
          (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m)) h)
        (Equiv.swap 0 1) 1 (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin 3 → Fin 3 → ℤ)) 2)
      (diagonalUpperCells 0 1 0 (dvd_sub_of_mem_diagTorus a b (2 * m)) 2) := by
  have := isProbabilityMeasure_chamberLaw (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
    σ w ρ M (diagTorusBackground a b (2 * m) 1 1 1) hr hσσ (fun i ↦ (hw i).ne')
    ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne
  have hRP0 : RandomField.IsReflectionPositive
      ((chamberLaw (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) σ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r).map (fieldStrength _ r 1))
      (pullback (R := ℝ) (diagRefl 0 1 0 fun _ h ↦ comp_swap_mem_of_dvd
          (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m)) h)
        (Equiv.swap 0 1) 1 (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin 3 → Fin 3 → ℤ)) 2)
      (diagonalUpperCells 0 1 0 (dvd_sub_of_mem_diagTorus a b (2 * m)) 2) := fun Λ hΛ ↦
    (isReflectionPositiveOn_chamberLaw_diagTorusBackground a b (2 * m) 0 1 1 1 odd_one hσ hσσ
      (fun i ↦ (hw i).le) hρ.le M hr).mono hΛ
  set Hup : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) 2 → ℝ) → ℝ :=
    fun u ↦ (∑ κ : (∀ i, ZMod (2 * N i)) with (κ 0).val < N 0,
      foldOn 2 cO (coarseCopies (A := A) exists_ne_zero_diagFrame hW hp
        (fun i ↦ ((![0, 0, -1] : Fin 3 → ℤ) i - A i) / (2 * h)) κ) u).re with hHup
  set Λ₀ : Finset (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) 2) :=
    Finset.univ.filter fun c ↦ c ∈ diagSlabCellsAt (dvd_sub_of_mem_diagTorus a b (2 * m)) 0 a 0
  have hΛ₀ : (Λ₀ : Set _) ⊆ diagonalUpperCells 0 1 0 (dvd_sub_of_mem_diagTorus a b (2 * m)) 2 :=
    fun c hc ↦ diagSlabCellsAt_zero_subset_diagonalUpperCells _ (Finset.mem_filter.1 hc).2
  have hW0 : 0 < 2 * (h : ℤ) := lt_of_le_of_ne (by positivity) (Ne.symm hW)
  have hK0 : (0 : ℤ) < ((k : ℕ) : ℤ) := by exact_mod_cast hk
  have hdep : DependsOn Hup (Λ₀ : Set _) := by
    intro u u' huu
    simp only [hHup]
    congr 1
    refine Finset.sum_congr rfl fun κ hκ ↦ foldOn_congr 2 cO _ fun g hg β hβ c hc ↦ huu _ ?_
    have hκ' := (Finset.mem_filter.1 hκ).2
    have hgκ := (mem_coarseCopies _ _ _ _).1 hg
    have hc' := mem_frameCell_coarse exists_ne_zero_diagFrame hW0 hK0 hA g (hsupp β hβ c hc)
    rw [show ((k : ℕ) : ℤ) * (2 * (h : ℤ)) = 2 * (H : ℤ) by rw [hH]; push_cast; ring] at hc'
    have hcell := torusCell_mem_diagTorusCellCellsOfWidth (site := false) (oddMinus := false)
      ha hb hm (j := fun i ↦ (κ i).val) (fun i ↦ ?_) hc'
    · have hsub := diagSlabCellsAt_subset_zero (Γ := diagTorus a b ((2 * m : ℕ) : ℤ))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) 0 (h := H) (k := 2) (Nat.succ_le_of_lt hκ')
      rw [← ha] at hsub
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub hcell.1.1⟩
    · have e := congrFun ((torusCoarseIndex_mk exists_ne_zero_diagFrame hW hp _ hk g).symm.trans
        hgκ) i
      rw [ZMod.natCast_zmod_val]
      exact e
  have hcont : Continuous Hup :=
    Complex.continuous_re.comp (continuous_finsetSum _ fun κ _ ↦ continuous_foldOn 2 cO _)
  have hmeas : Measurable[cylinderEvents (Λ₀ : Set _)] fun F ↦ t * Hup F :=
    (measurable_const.mul hcont.measurable).cylinderEvents_of_dependsOn
      (hdep.comp (fun x ↦ t * x))
  have hbd : ∀ F, |t * Hup F| ≤ |t| * ∑ κ : (∀ i, ZMod (2 * N i)) with (κ 0).val < N 0,
      (coarseCopies (A := A) exists_ne_zero_diagFrame hW hp
        (fun i ↦ ((![0, 0, -1] : Fin 3 → ℤ) i - A i) / (2 * h)) κ).card *
          AddMonoidAlgebra.l1Norm cO := fun F ↦ by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun κ _ ↦ norm_foldOn_le 2 cO _ F))
  refine hRP0.tilted hΛ₀ hmeas hbd (ae_of_all _ fun F ↦ ?_)
  simp only [hHup]
  rw [torusFold_eq_add_diagRefl hW hp cO hk hA hO F, mul_add]

include hW hp in
open Classical in
/-- **The tilted curvature law of `D(a, b, 2m)` is invariant under the wall reflection
`x ↦ (x₁, x₀, x₂)`** (QED3.tex 31a47c5:2781–2785; the untilted law is invariant,
`measurePreserving_chamberLaw_diagTorusBackground`, and so is the folded array,
`torusFold_torusAct`). -/
theorem measurePreserving_tilted_chamberLaw_diagTorus [NeZero a] [NeZero b] [NeZero m]
    [∀ i, NeZero (N i)] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
    {s : Type*} [Fintype s] [DecidableEq s] {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ} {ρ : ℝ}
    (M : ℝ) {r : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![0, 0, -1] : Fin 3 → ℤ) i - A i)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) (t : ℝ) :
    MeasurePreserving
      (pullback (R := ℝ) (diagRefl 0 1 0 fun _ h ↦ comp_swap_mem_of_dvd
          (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m)) h)
        (Equiv.swap 0 1) 1 (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin 3 → Fin 3 → ℤ)) 2)
      (((chamberLaw (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) σ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r).map (fieldStrength _ r 1)).tilted
          fun F ↦ t * torusFold A (2 * h) 2 O F)
      (((chamberLaw (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) σ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r).map (fieldStrength _ r 1)).tilted
          fun F ↦ t * torusFold A (2 * h) 2 O F) := by
  refine (measurePreserving_chamberLaw_diagTorusBackground a b (2 * m) 0 1 1 1 odd_one hσ hσσ M
    hr).tilted (measurable_const.mul ?_) fun F ↦ ?_
  · have hc : Continuous fun F : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))
        (Fin 3) 2 → ℝ ↦ torusFold A (2 * h) 2 O F :=
      (Complex.continuous_re.comp (BoundedContinuousFunction.continuous
        (AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
          ![2 * (a : ℤ), 2 * (b : ℤ), ((2 * m : ℕ) : ℤ)] 2 cO)))).congr fun F ↦
        (congrArg Complex.re (lift_arrayTilt_eq_torusFold 2 cO hO F)).trans (Complex.ofReal_re _)
    exact hc.measurable
  · rw [torusFold_diagRefl hW hp cO hk hA hO F]

include hW hp in
open Classical in
/-- **The extended tilted law of `D(a, b, 2m)` is reflection positive at the lattice mirror
`x₀ - x₁ = 0`** on every finite set `Λ` of plaquettes of `ℤ³` whose torus image lies in the upper
cells (the D_i form of QED3.tex 31a47c5:2789–2810: positivity of the bosonic tilted law for local
bounded Borel tests, before the volume limit; `IsReflectionPositiveOn.map_periodicExtension`). -/
theorem isReflectionPositiveOn_map_periodicExtension_tilted_diagTorus [NeZero a] [NeZero b]
    [NeZero m] [∀ i, NeZero (N i)] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
    {s : Type*} [Fintype s] [DecidableEq s] {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r) (hk : 0 < k)
    {H : ℕ} (hH : H = k * h) (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![0, 0, -1] : Fin 3 → ℤ) i - A i)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) (t : ℝ)
    (Λ : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) 2))
    (hΛ : RandomField.torusCell (QuotientAddGroup.mk (s := diagTorus a b ((2 * m : ℕ) : ℤ))) 2 ''
      Λ ⊆
      diagonalUpperCells 0 1 0 (dvd_sub_of_mem_diagTorus a b (2 * m)) 2) :
    RandomField.IsReflectionPositiveOn
      ((((chamberLaw (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) σ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r).map (fieldStrength _ r 1)).tilted
          fun F ↦ t * torusFold A (2 * h) 2 O F).map
        (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus a b ((2 * m : ℕ) : ℤ)))
          2))
      (pullback (R := ℝ) (LatticeReflection.diagonalPlane (by decide : (0 : Fin 3) ≠ 1) 0).toFun
        (Equiv.swap 0 1) 1 (unitStep (Fin 3)) 2) Λ := by
  have hRP := isReflectionPositive_tilted_chamberLaw_diagTorus hW hp cO hσ hσσ hw hρ M hr hk hH ha
    hb hm hA hsupp hO t (Λ.image (RandomField.torusCell
      (QuotientAddGroup.mk (s := diagTorus a b ((2 * m : ℕ) : ℤ))) 2))
    (by rw [Finset.coe_image]; exact hΛ)
  rw [Finset.coe_image] at hRP
  exact RandomField.IsReflectionPositiveOn.map_periodicExtension
    (e' := QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin 3 → Fin 3 → ℤ))
    (fun x j ↦ by simp [QuotientAddGroup.mk_add])
    (fun x ↦ mk_diagonal (by decide) 0 (fun _ h ↦ comp_swap_mem_of_dvd
      (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m)) h) x)
    ((LatticeReflection.diagonalPlane (by decide : (0 : Fin 3) ≠ 1) 0).continuous_pullback
      2).measurable hRP

include hW hp in
open Classical in
/-- **The extended tilted law of `D(a, b, 2m)` is invariant under the lattice mirror
`x₀ - x₁ = 0`** (`MeasurePreserving.map_periodicExtension`). -/
theorem measurePreserving_map_periodicExtension_tilted_diagTorus [NeZero a] [NeZero b] [NeZero m]
    [∀ i, NeZero (N i)] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
    {s : Type*} [Fintype s] [DecidableEq s] {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ} {ρ : ℝ}
    (M : ℝ) {r : ℝ} (hr : 0 < r) (hk : 0 < k)
    (hA : ∀ i, 2 * (h : ℤ) ∣ (![0, 0, -1] : Fin 3 → ℤ) i - A i)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) (t : ℝ) :
    MeasurePreserving
      (pullback (R := ℝ) (LatticeReflection.diagonalPlane (by decide : (0 : Fin 3) ≠ 1) 0).toFun
        (Equiv.swap 0 1) 1 (unitStep (Fin 3)) 2)
      ((((chamberLaw (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) σ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r).map (fieldStrength _ r 1)).tilted
          fun F ↦ t * torusFold A (2 * h) 2 O F).map
        (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus a b ((2 * m : ℕ) : ℤ)))
          2))
      ((((chamberLaw (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) σ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r).map (fieldStrength _ r 1)).tilted
          fun F ↦ t * torusFold A (2 * h) 2 O F).map
        (RandomField.periodicExtension (QuotientAddGroup.mk (s := diagTorus a b ((2 * m : ℕ) : ℤ)))
          2)) :=
  RandomField.MeasurePreserving.map_periodicExtension
    (e' := QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin 3 → Fin 3 → ℤ))
    (fun x j ↦ by simp [QuotientAddGroup.mk_add])
    (fun x ↦ mk_diagonal (by decide) 0 (fun _ h ↦ comp_swap_mem_of_dvd
      (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m)) h) x)
    ((LatticeReflection.diagonalPlane (by decide : (0 : Fin 3) ≠ 1) 0).continuous_pullback
      2).measurable
    (measurePreserving_tilted_chamberLaw_diagTorus hW hp cO hσ hσσ M hr hk hA hO t)

end TiltedWallLaw

end AbelianGauge
