/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChainAdjustment
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Activity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Reblocking
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ShortestChainImage
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ExtendByZero

/-!
# Extraction and adjustment along the common lift

[CV1, Proposition 5.1 and §5.4]: on an admissible covering polymer `X̃`, the local Grassmann
algebra of each torus `i` is identified with the free algebra on the covering generators over
`X̃`, "up to the antiperiodic signs". Here this identification is the algebra map `map f` of a
linear map `f` of generator spaces sending each covering generator to a signed torus generator,
`f (e_g) = c_g e_{λ g}` with `λ` injective. Two local elements agree on the common lift when both
are images of one covering element; then [CV1, eq:rgcov-local-agreement] holds for every pair of
tori with such maps.

The local operations of the extraction and the adjustment commute with these maps:

* `map_gen_of_single`, `pairCoeff_map_of_single` (`a(λ p, λ q) = c_p c_q a(p, q)`),
  `constCoeff_map` (the constant coefficient is unchanged);
* `map_comp_chainHom_of_single`, `map_adjust_of_single` (**[CV1,
  eq:rgcov-adjustment-intertwining]**, `ι Θ_{X̃} = Θ_{X} ι`): when the shortest-chain images
  correspond (`f (img g) = c_g img' (λ g)`) and the selected monomials correspond, the adjustment
  commutes with the identification;
* `map_diagBilin_of_single`: the diagonal bilinear `∫_X ψ̄ᵀ A ψ` is carried to the torus one when
  the sites over the polymers correspond and the signs of `ψ̄` and `ψ` at a site cancel;
* `massCoeff_eq_of_single`, `vacuumCoeff_eq_of_map`: the extracted coefficients of the images
  are those of the covering element (with the antiperiodic signs `σ` absorbing the signs `c`);
* `map_remainder_of_single`: the normalized remainder commutes with the identification;
* `adjustFamily_remainderFamily_eq_map` (**the natural remainder agrees on flat polymers**, the
  `(R𝓔)^{nat}` entry of [CV1, eq:rgcov-reblocked-comparison]): at a torus polymer whose family
  values at the connection and at zero are images of covering elements, `(R𝓔)^{nat}` is the image
  of an element computed from the covering data alone, so two tori sharing those data agree;
* `reblockFamily_eq_map_sum`: the reblocked family over a common index set of polymers is the
  image of the sum of the covering summands (with eq:rgcov-scaling-intertwining as the
  per-summand hypothesis).

* `sum_faceChains_image`, `chainLength_image`, `sum_shortestChains_image` ([CV1, Proposition
  5.1]: pairs keep their shortest paths): along a map of cubes injective on `X` and preserving
  adjacency both ways there, the face chains inside `κ X` are the images of those inside `X`;
* `map_chainOf_image`, `map_meanImage_of_single`, `map_chainImg_of_single` (the shortest-chain
  images `himg` of `map_adjust_of_single`): `f (Θ_X g) = c_g Θ_{κ X} (λ g)` when the sites, cubes,
  centres, transports, Hölder weights and legs correspond and the signs are site signs absorbed
  by the polymer signs over `X` (`IsChainPair.fst_mem_sitesOver`, `IsChainPair.snd_mem_sitesOver`:
  the chain pairs lie over `X`).

The concrete covering data on the carrier's generators (`ActivityLeg`) are in `CoverLegs.lean`;
the covering chain images and `himg` at the chamber chain images in `CoverChainImage.lean`.

## References

* [CV1] *Cover agreement and common tuning* (`CVM1.tex`), Proposition 5.1 (lines 1418–1505),
  eq:rgcov-local-agreement (line 1515), §5.4 (eq:rgcov-adjustment-intertwining, line 1899, and the
  extraction comparison, lines 1950–1964).
* [RN1] *Relevant extraction and contraction of local interactions*, eq:rg-local-extractions,
  eq:rg-normalized-remainder, eq:rg-adjustment-definition.
-/

@[expose] public section

open Finset ExteriorAlgebra

namespace AbelianGauge.Extraction

variable {G G' : Type*} [Finite G] [LinearOrder G] [Finite G'] [LinearOrder G']
  {g : G → G'} {f : (G → ℂ) →ₗ[ℂ] (G' → ℂ)} {c : G → ℂ}

omit [Finite G] [Finite G'] in
/-- A signed generator map sends a generator to a multiple of a generator. -/
theorem map_gen_of_single (hf : ∀ i, f (Pi.single i 1) = c i • Pi.single (g i) 1) (p : G) :
    map f (gen p) = c p • gen (g p) := by
  rw [gen, map_apply_ι, hf, map_smul]

/-- **The constant coefficient is unchanged** by any map of the generators. -/
theorem constCoeff_map (f : (G → ℂ) →ₗ[ℂ] (G' → ℂ)) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    constCoeff (map f x) = constCoeff x := by
  rw [constCoeff_apply, constCoeff_apply, repr_empty_eq_algebraMapInv,
    repr_empty_eq_algebraMapInv, algebraMapInv_map]

/-- **The pair coefficients along a signed injection**: `a(λ p, λ q)(map f x) = c_p c_q a(p, q)(x)`
for `p ≠ q`. -/
theorem pairCoeff_map_of_single (hg : Function.Injective g)
    (hf : ∀ i, f (Pi.single i 1) = c i • Pi.single (g i) 1) {p q : G} (hpq : p ≠ q)
    (x : ExteriorAlgebra ℂ (G → ℂ)) :
    pairCoeff (g p) (g q) (map f x) = c p * c q * pairCoeff p q x := by
  set s : ℂ := if p < q then 1 else -1 with hsdef
  set s' : ℂ := if g p < g q then 1 else -1 with hs'def
  have hs : s * s = 1 := by by_cases h : p < q <;> simp [s, h]
  have hs' : s' * s' = 1 := by by_cases h : g p < g q <;> simp [s', h]
  have he : (Pi.basisFun ℂ G).ExteriorAlgebra {p, q} = s • (gen p * gen q) := by
    rw [gen_mul_gen hpq, smul_smul, hs, one_smul]
  have hmap : ({p, q} : Finset G).map ⟨g, hg⟩ = {g p, g q} := by simp [Finset.map_insert]
  have hu : map f ((Pi.basisFun ℂ G).ExteriorAlgebra {p, q}) =
      (s * c p * c q * s') •
        (Pi.basisFun ℂ G').ExteriorAlgebra (({p, q} : Finset G).map ⟨g, hg⟩) := by
    rw [he, map_smul, map_mul, map_gen_of_single hf, map_gen_of_single hf, smul_mul_smul_comm,
      gen_mul_gen (hg.ne hpq), hmap, smul_smul, smul_smul]
    congr 1
    ring
  rw [pairCoeff_apply, pairCoeff_apply, ← hmap, repr_map_of_single hg hf hu]
  linear_combination (c p * c q * s * (Pi.basisFun ℂ G).ExteriorAlgebra.repr x {p, q}) * hs'

section Adjust

variable [Fintype G] [Fintype G']

omit [Finite G'] in
/-- **The chain homomorphisms intertwine** when the generator images correspond:
`f (img g) = c_g img' (λ g)` gives `map f ∘ Θ = Θ' ∘ map f`. -/
theorem map_comp_chainHom_of_single (hf : ∀ i, f (Pi.single i 1) = c i • Pi.single (g i) 1)
    {img : G → G → ℂ} {img' : G' → G' → ℂ} (himg : ∀ i, f (img i) = c i • img' (g i)) :
    (map f).comp (chainHom img) = (chainHom img').comp (map f) := by
  refine ExteriorAlgebra.hom_ext ((Pi.basisFun ℂ G).ext fun i ↦ ?_)
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    Pi.basisFun_apply, AlgHom.comp_apply]
  rw [← gen, chainHom_gen, map_apply_ι, himg, map_smul, map_gen_of_single hf, map_smul,
    chainHom_gen]

/-- **The adjustment commutes with the identification** ([CV1, eq:rgcov-adjustment-intertwining],
`ι Θ_{X̃} = Θ_X ι`): for corresponding generator images and corresponding selections of
monomials, `map f (adjust img p x) = adjust img' p' (map f x)`. -/
theorem map_adjust_of_single (hg : Function.Injective g)
    (hf : ∀ i, f (Pi.single i 1) = c i • Pi.single (g i) 1) {img : G → G → ℂ}
    {img' : G' → G' → ℂ} (himg : ∀ i, f (img i) = c i • img' (g i)) {p : Finset G → Prop}
    [DecidablePred p] {p' : Finset G' → Prop} [DecidablePred p']
    (hp : ∀ S, p' (S.map ⟨g, hg⟩) ↔ p S) (x : ExteriorAlgebra ℂ (G → ℂ)) :
    map f (adjust img p x) = adjust img' p' (map f x) := by
  rw [adjust, adjust, map_add, map_sub, map_coeffRestrict_of_single hg hf hp,
    ← AlgHom.comp_apply, map_comp_chainHom_of_single hf himg, AlgHom.comp_apply,
    map_coeffRestrict_of_single hg hf hp]

end Adjust


/-! ### The local extraction along the common lift -/

section Extract

variable {C C' V V' s : Type*} [DecidableEq C] [DecidableEq C'] [Fintype V] [Fintype V']
  [Fintype s] {cube : V → C} {cube' : V' → C'}
  {ψ ψb : V × s → G} {ψ' ψb' : V' × s → G'} {e : V → V'} {X : Finset C} {X' : Finset C'}

/-- **The volumes of corresponding polymers are equal.** -/
theorem polymerVolume_eq_of_bijOn
    (he : Set.BijOn e (sitesOver cube X : Set V) (sitesOver cube' X' : Set V')) (ν : ℝ) :
    polymerVolume cube' ν X' = polymerVolume cube ν X := by
  rw [polymerVolume, polymerVolume, card_nbij e (fun x hx ↦ he.mapsTo hx) he.injOn he.surjOn]

omit [Finite G] [Finite G'] in
/-- **The diagonal bilinear along the common lift**: when the sites over the polymers correspond,
the generators of a site go to those of its image, and the signs of `ψ̄` and `ψ` at a site cancel,
`map f (∫_{X̃} ψ̄ᵀ A ψ) = ∫_X ψ̄ᵀ A ψ`. -/
theorem map_diagBilin_of_single (hf : ∀ i, f (Pi.single i 1) = c i • Pi.single (g i) 1)
    (he : Set.BijOn e (sitesOver cube X : Set V) (sitesOver cube' X' : Set V'))
    (hψ : ∀ x β, ψ' (e x, β) = g (ψ (x, β))) (hψb : ∀ x β, ψb' (e x, β) = g (ψb (x, β)))
    (hc : ∀ x ∈ sitesOver cube X, ∀ β β', c (ψb (x, β)) * c (ψ (x, β')) = 1) (ν : ℝ)
    (A : Matrix s s ℂ) : map f (diagBilin cube ψ ψb ν A X) = diagBilin cube' ψ' ψb' ν A X' := by
  rw [diagBilin, diagBilin, map_sum]
  refine sum_nbij e (fun x hx ↦ he.mapsTo hx) he.injOn he.surjOn fun x hx ↦ ?_
  simp only [map_sum, map_smul, map_mul, map_gen_of_single hf, smul_mul_smul_comm, hc x hx,
    one_smul, hψ, hψb]

omit [Fintype s] in
/-- **The mass coefficients along the common lift**: for a torus element `E₀ X' = map f (E₀ X)`,
corresponding sites and generators, and the antiperiodic signs `σ'` absorbing the signs `c`,
the extracted mass matrices are equal. -/
theorem massCoeff_eq_of_single (hg : Function.Injective g)
    (hf : ∀ i, f (Pi.single i 1) = c i • Pi.single (g i) 1)
    (he : Set.BijOn e (sitesOver cube X : Set V) (sitesOver cube' X' : Set V'))
    (hψ : ∀ x β, ψ' (e x, β) = g (ψ (x, β))) (hψb : ∀ x β, ψb' (e x, β) = g (ψb (x, β)))
    (hdisj : ∀ a b, ψb a ≠ ψ b) (ν : ℝ) {σ : Finset C → V → ℂ} {σ' : Finset C' → V' → ℂ}
    (hσ : ∀ x ∈ sitesOver cube X, ∀ x' ∈ sitesOver cube X, ∀ β β',
      σ' X' (e x) * σ' X' (e x') * (c (ψb (x, β)) * c (ψ (x', β'))) = σ X x * σ X x')
    {E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)} {E₀' : Finset C' → ExteriorAlgebra ℂ (G' → ℂ)}
    (hE : E₀' X' = map f (E₀ X)) :
    massCoeff cube' ψ' ψb' ν σ' E₀' X' = massCoeff cube ψ ψb ν σ E₀ X := by
  ext β β'
  simp only [massCoeff, Matrix.of_apply, polymerVolume_eq_of_bijOn he]
  congr 1
  symm
  refine sum_nbij e (fun x hx ↦ he.mapsTo hx) he.injOn he.surjOn fun x hx ↦ ?_
  refine sum_nbij e (fun x hx ↦ he.mapsTo hx) he.injOn he.surjOn fun x' hx' ↦ ?_
  rw [hE, hψ, hψb, pairCoeff_map_of_single hg hf (hdisj _ _), ← hσ x hx x' hx' β β']
  ring

/-- **The vacuum coefficients along the common lift** are equal. -/
theorem vacuumCoeff_eq_of_map
    (he : Set.BijOn e (sitesOver cube X : Set V) (sitesOver cube' X' : Set V')) (ν : ℝ)
    {E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)} {E₀' : Finset C' → ExteriorAlgebra ℂ (G' → ℂ)}
    (f : (G → ℂ) →ₗ[ℂ] (G' → ℂ)) (hE : E₀' X' = map f (E₀ X)) :
    vacuumCoeff cube' ν E₀' X' = vacuumCoeff cube ν E₀ X := by
  rw [vacuumCoeff, vacuumCoeff, hE, constCoeff_map, polymerVolume_eq_of_bijOn he]

/-- **The normalized remainder commutes with the common lift** ([CV1, §5.4]: "subtracting the
common constant and mass forms preserves local agreement"): for corresponding polymers (both small
or both large) with corresponding sites, generators and signs, and `E₀ X' = map f (E₀ X)`,
`R F(X') = map f (R F(X))` at the image `F' = map f F`. -/
theorem map_remainder_of_single (hg : Function.Injective g)
    (hf : ∀ i, f (Pi.single i 1) = c i • Pi.single (g i) 1)
    (he : Set.BijOn e (sitesOver cube X : Set V) (sitesOver cube' X' : Set V'))
    (hψ : ∀ x β, ψ' (e x, β) = g (ψ (x, β))) (hψb : ∀ x β, ψb' (e x, β) = g (ψb (x, β)))
    (hdisj : ∀ a b, ψb a ≠ ψ b)
    (hc : ∀ x ∈ sitesOver cube X, ∀ β β', c (ψb (x, β)) * c (ψ (x, β')) = 1)
    {𝒮 : Finset (Finset C)} {𝒮' : Finset (Finset C')} (h𝒮 : X' ∈ 𝒮' ↔ X ∈ 𝒮) (ν : ℝ)
    {σ : Finset C → V → ℂ} {σ' : Finset C' → V' → ℂ}
    (hσ : ∀ x ∈ sitesOver cube X, ∀ x' ∈ sitesOver cube X, ∀ β β',
      σ' X' (e x) * σ' X' (e x') * (c (ψb (x, β)) * c (ψ (x', β'))) = σ X x * σ X x')
    {E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)} {E₀' : Finset C' → ExteriorAlgebra ℂ (G' → ℂ)}
    (hE : E₀' X' = map f (E₀ X)) (F : ExteriorAlgebra ℂ (G → ℂ)) :
    map f (remainder cube ψ ψb 𝒮 ν σ E₀ X F) =
      remainder cube' ψ' ψb' 𝒮' ν σ' E₀' X' (map f F) := by
  by_cases hX : X ∈ 𝒮
  · simp only [remainder, hX, h𝒮.2 hX, ↓reduceIte]
    rw [map_sub, map_sub, map_smul, map_one, map_diagBilin_of_single hf he hψ hψb hc,
      vacuumCoeff_eq_of_map he ν f hE, polymerVolume_eq_of_bijOn he,
      massCoeff_eq_of_single hg hf he hψ hψb hdisj ν hσ hE]
  · have hX' : X' ∉ 𝒮' := fun h ↦ hX (h𝒮.1 h)
    simp only [remainder, hX, hX', ↓reduceIte]

end Extract


/-! ### The natural remainder of a family along the common lift -/

section Family

variable {C C' V V' s D : Type*} [DecidableEq C] [DecidableEq C'] [Fintype V] [Fintype V']
  [Fintype s] [Fintype G] [Fintype G'] {cube : V → C} {cube' : V' → C'} {ψ ψb : V × s → G}
  {ψ' ψb' : V' × s → G'} {e : V → V'} {X : Finset C} {X' : Finset C'}

/-- **The natural remainder along the common lift** ([CV1, §5.4]: extraction and adjustment
preserve local agreement): if a torus family `E'` and its value at zero are, at the polymer `X'`,
the images `map f x`, `map f x₀` of covering elements over `X`, and the sites, generators, signs,
smallness and shortest-chain images correspond, then `(R E')^{nat}(X') = map f` of the natural
remainder computed from `x`, `x₀` and the covering data alone. -/
theorem adjustFamily_remainderFamily_eq_map (hg : Function.Injective g)
    (hf : ∀ i, f (Pi.single i 1) = c i • Pi.single (g i) 1)
    (he : Set.BijOn e (sitesOver cube X : Set V) (sitesOver cube' X' : Set V'))
    (hψ : ∀ x β, ψ' (e x, β) = g (ψ (x, β))) (hψb : ∀ x β, ψb' (e x, β) = g (ψb (x, β)))
    (hdisj : ∀ a b, ψb a ≠ ψ b)
    (hc : ∀ x ∈ sitesOver cube X, ∀ β β', c (ψb (x, β)) * c (ψ (x, β')) = 1)
    {𝒮 : Finset (Finset C)} {𝒮' : Finset (Finset C')} (h𝒮 : X' ∈ 𝒮' ↔ X ∈ 𝒮) (ν : ℝ)
    {σ : Finset C → V → ℂ} {σ' : Finset C' → V' → ℂ}
    (hσ : ∀ x ∈ sitesOver cube X, ∀ x' ∈ sitesOver cube X, ∀ β β',
      σ' X' (e x) * σ' X' (e x') * (c (ψb (x, β)) * c (ψ (x', β'))) = σ X x * σ X x')
    {p : Finset G → Prop} [DecidablePred p] {p' : Finset G' → Prop} [DecidablePred p']
    (hp : ∀ S, p' (S.map ⟨g, hg⟩) ↔ p S) {img : G → G → ℂ}
    {img' : Finset C' → D → G' → G' → ℂ} {ζ₀ ζ : D}
    (himg : X' ∈ 𝒮' → ∀ i, f (img i) = c i • img' X' ζ (g i))
    {E' : Finset C' → D → ExteriorAlgebra ℂ (G' → ℂ)} {x x₀ : ExteriorAlgebra ℂ (G → ℂ)}
    (hE : E' X' ζ = map f x) (hE₀ : E' X' ζ₀ = map f x₀) :
    adjustFamily p' 𝒮' img' (remainderFamily cube' ψ' ψb' 𝒮' ν σ' ζ₀ E') X' ζ =
      map f (if X ∈ 𝒮 then adjust img p (remainder cube ψ ψb 𝒮 ν σ (fun _ ↦ x₀) X x)
        else remainder cube ψ ψb 𝒮 ν σ (fun _ ↦ x₀) X x) := by
  have hR : remainderFamily cube' ψ' ψb' 𝒮' ν σ' ζ₀ E' X' ζ =
      map f (remainder cube ψ ψb 𝒮 ν σ (fun _ ↦ x₀) X x) := by
    rw [remainderFamily, hE, map_remainder_of_single hg hf he hψ hψb hdisj hc h𝒮 ν hσ
      (E₀' := fun Y ↦ E' Y ζ₀) (E₀ := fun _ ↦ x₀) hE₀]
  by_cases hX : X ∈ 𝒮
  · simp only [adjustFamily, h𝒮.2 hX, hX, ↓reduceIte, hR]
    exact (map_adjust_of_single hg hf (himg (h𝒮.2 hX)) hp _).symm
  · have hX' : X' ∉ 𝒮' := fun h ↦ hX (h𝒮.1 h)
    simp only [adjustFamily, hX, hX', ↓reduceIte, hR]


/-- **The reblocked family along the common lift** ([CV1, eq:rgcov-reblocked-comparison] with
eq:rgcov-scaling-intertwining): if the polymers `X` of class `Y` are indexed bijectively by `K`
(the common reblocking index set) and each scaled summand is the image `map f' (z k)` of a
covering element, the reblocked family at `Y` is the image of `∑ₖ z k`. Two tori with the same
covering elements `z` therefore have agreeing reblocked families. -/
theorem reblockFamily_eq_map_sum {H C₀ C₁ D₀ D₁ J J' K : Type*} [DecidableEq C₁] [LinearOrder J]
    [Fintype K] (𝒳 : Finset (Finset C₀)) (cls : Finset C₀ → Finset C₁)
    (fL : (H → ℂ) →ₗ[ℂ] (J → ℂ)) (scale : D₁ → D₀)
    (E : Finset C₀ → D₀ → ExteriorAlgebra ℂ (H → ℂ)) (Y : Finset C₁) (ζ : D₁)
    (f' : (J' → ℂ) →ₗ[ℂ] (J → ℂ)) (lift : K → Finset C₀)
    (hK : Set.BijOn lift Set.univ ↑(𝒳.filter fun X ↦ cls X = Y))
    (z : K → ExteriorAlgebra ℂ (J' → ℂ)) (hz : ∀ k, map fL (E (lift k) (scale ζ)) = map f' (z k)) :
    reblockFamily 𝒳 cls fL scale E Y ζ = map f' (∑ k, z k) := by
  rw [reblockFamily, map_sum]
  symm
  refine sum_nbij lift (fun k _ ↦ hK.mapsTo (Set.mem_univ k)) (hK.injOn.mono fun _ _ ↦ trivial)
    (by simpa using hK.surjOn) fun k _ ↦ (hz k).symm

end Family


/-! ### The chain images along the common lift -/

section Chains

variable {C C' : Type*} [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
  {Gc : SimpleGraph C} [DecidableRel Gc.Adj] {Gc' : SimpleGraph C'} [DecidableRel Gc'.Adj]
  {κ : C → C'} {X : Finset C} {a b : C}

/-- **Face chains along an embedding of the polymer** ([CV1, Proposition 5.1]: pairs keep their
shortest paths): when `κ` is injective on `X` and preserves adjacency in both directions there,
the face chains inside `κ X` from `κ a` to `κ b` are the images of those inside `X`. -/
theorem sum_faceChains_image {M : Type*} [AddCommMonoid M] (hκ : Set.InjOn κ X)
    (hadj : ∀ x ∈ X, ∀ y ∈ X, Gc'.Adj (κ x) (κ y) ↔ Gc.Adj x y) (ha : a ∈ X) (hb : b ∈ X)
    (n : ℕ) (F : (Fin (n + 1) → C') → M) :
    ∑ f ∈ faceChains Gc' (X.image κ) (κ a) (κ b) n, F f =
      ∑ f ∈ faceChains Gc X a b n, F (κ ∘ f) := by
  symm
  refine sum_nbij (κ ∘ ·) (fun f hf ↦ ?_) (fun f hf g hg h ↦ ?_) (fun f' hf' ↦ ?_)
    fun _ _ ↦ rfl
  · obtain ⟨h0, hn, hX, hf⟩ := mem_faceChains.1 hf
    exact mem_faceChains.2 ⟨by simp [h0], by simp [hn], fun i ↦ mem_image_of_mem κ (hX i),
      fun i ↦ (hadj _ (hX _) _ (hX _)).2 (hf i)⟩
  · obtain ⟨-, -, hfX, -⟩ := mem_faceChains.1 (mem_coe.1 hf)
    obtain ⟨-, -, hgX, -⟩ := mem_faceChains.1 (mem_coe.1 hg)
    exact funext fun i ↦ hκ (hfX i) (hgX i) (congrFun h i)
  · obtain ⟨h0, hn, hX, hf'⟩ := mem_faceChains.1 (mem_coe.1 hf')
    choose g hgX hg using fun i ↦ mem_image.1 (hX i)
    refine ⟨g, mem_coe.2 (mem_faceChains.2 ⟨hκ (hgX 0) ha (by rw [hg, h0]),
      hκ (hgX _) hb (by rw [hg, hn]), hgX, fun i ↦ (hadj _ (hgX _) _ (hgX _)).1 ?_⟩),
      funext fun i ↦ hg i⟩
    rw [hg, hg]
    exact hf' i

/-- **The shortest chain length is unchanged** along an embedding of the polymer. -/
theorem chainLength_image (hκ : Set.InjOn κ X)
    (hadj : ∀ x ∈ X, ∀ y ∈ X, Gc'.Adj (κ x) (κ y) ↔ Gc.Adj x y) (ha : a ∈ X) (hb : b ∈ X) :
    chainLength Gc' (X.image κ) (κ a) (κ b) = chainLength Gc X a b := by
  have h (n : ℕ) : (faceChains Gc' (X.image κ) (κ a) (κ b) n).Nonempty ↔
      (faceChains Gc X a b n).Nonempty := by
    rw [← card_pos, ← card_pos, card_eq_sum_ones, card_eq_sum_ones,
      sum_faceChains_image hκ hadj ha hb n fun _ ↦ 1]
  simp only [chainLength, h]

/-- **The shortest chains along an embedding of the polymer** are the images of the shortest
chains inside `X`. -/
theorem sum_shortestChains_image {M : Type*} [AddCommMonoid M] (hκ : Set.InjOn κ X)
    (hadj : ∀ x ∈ X, ∀ y ∈ X, Gc'.Adj (κ x) (κ y) ↔ Gc.Adj x y) (ha : a ∈ X) (hb : b ∈ X)
    (F : ∀ n, (Fin (n + 1) → C') → M) :
    ∑ f ∈ shortestChains Gc' (X.image κ) (κ a) (κ b), F _ f =
      ∑ f ∈ shortestChains Gc X a b, F _ (κ ∘ f) := by
  have key (n m : ℕ) (h : n = m) : ∑ f ∈ faceChains Gc' (X.image κ) (κ a) (κ b) n, F n f =
      ∑ f ∈ faceChains Gc' (X.image κ) (κ a) (κ b) m, F m f := by
    subst h
    rfl
  rw [shortestChains, shortestChains, key _ _ (chainLength_image hκ hadj ha hb),
    sum_faceChains_image hκ hadj ha hb]

theorem card_shortestChains_image (hκ : Set.InjOn κ X)
    (hadj : ∀ x ∈ X, ∀ y ∈ X, Gc'.Adj (κ x) (κ y) ↔ Gc.Adj x y) (ha : a ∈ X) (hb : b ∈ X) :
    #(shortestChains Gc' (X.image κ) (κ a) (κ b)) = #(shortestChains Gc X a b) := by
  rw [card_eq_sum_ones, card_eq_sum_ones]
  exact sum_shortestChains_image hκ hadj ha hb fun _ _ ↦ 1

omit [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] in
/-- The points of a face chain along a map of the sites and cubes compatible with the centres. -/
theorem chainPoint_comp {V V' : Type*} {e : V → V'} {ctr : C → V → V} {ctr' : C' → V' → V'}
    {n : ℕ} {f : Fin (n + 1) → C} (hctr : ∀ i v, e (ctr (f i) v) = ctr' (κ (f i)) (e v))
    (v v' : V) (i : ℕ) :
    e (chainPoint ctr f v v' i) = chainPoint ctr' (κ ∘ f) (e v) (e v') i := by
  unfold chainPoint
  split_ifs <;> simp [hctr]

end Chains

section ChainImages

variable {C C' V V' G G' : Type*} [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
  [DecidableEq V] [DecidableEq V'] [DecidableEq G] [DecidableEq G'] {Gc : SimpleGraph C}
  [DecidableRel Gc.Adj] {Gc' : SimpleGraph C'} [DecidableRel Gc'.Adj] {κ : C → C'} {X : Finset C}
  {e : V → V'} {lam : G → G'} {f : (G → ℂ) →ₗ[ℂ] (G' → ℂ)} {c : G → ℂ} {ctr : C → V → V}
  {ctr' : C' → V' → V'}

omit [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] in
/-- **A chain image along the common lift**: for a signed generator map, an injective map of
the sites compatible with the centres, and steps whose transports, Hölder weights, legs and signs
correspond, `f` sends the chain image to the chain image of the mapped chain. -/
theorem map_chainOf_image (hf : ∀ i, f (Pi.single i 1) = c i • Pi.single (lam i) 1)
    (he : Function.Injective e) {n : ℕ} {fc : Fin (n + 1) → C}
    (hctr : ∀ i v, e (ctr (fc i) v) = ctr' (κ (fc i)) (e v)) {v v' : V} {sg : V → ℂ}
    {sg' : V' → ℂ} {tr : V → V → ℂ} {tr' : V' → V' → ℂ} {dα : V → V → ℝ} {dα' : V' → V' → ℝ}
    {leg : V → V → G} {leg' : V' → V' → G'} {l : G} {l' : G'} {P : V → V → Prop}
    (hP : ∀ i < n + 2, P (chainPoint ctr fc v v' i) (chainPoint ctr fc v v' (i + 1)))
    (hpair : ∀ p q, P p q → p ≠ q → tr' (e p) (e q) = tr p q ∧ dα' (e p) (e q) = dα p q ∧
      lam (leg p q) = leg' (e p) (e q) ∧ sg p * c (leg p q) = sg' (e p))
    (hl : lam l = l') (hsgl : sg v' * c l = sg' (e v')) :
    f (chainOf sg tr dα leg l ctr fc v v').image =
      (chainOf sg' tr' dα' leg' l' ctr' (κ ∘ fc) (e v) (e v')).image := by
  have hpt (i : ℕ) (hi : i ≤ n + 2) :
      (chainOf sg' tr' dα' leg' l' ctr' (κ ∘ fc) (e v) (e v')).partialTransport i =
        (chainOf sg tr dα leg l ctr fc v v').partialTransport i := by
    refine prod_congr rfl fun j hj ↦ ?_
    have hj' : j < n + 2 := (mem_range.1 hj).trans_le hi
    simp only [chainOf]
    rw [← chainPoint_comp hctr, ← chainPoint_comp hctr]
    simp only [he.eq_iff]
    split_ifs with h
    · rfl
    · exact (hpair _ _ (hP j hj') h).1
  simp only [TransportChain.image, chainOf_length, map_sub, map_smul, map_sum]
  rw [hpt _ le_rfl]
  congr 1
  · simp only [chainOf, map_smul, hf, smul_smul, hl, hsgl]
  · refine sum_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.1 hi
    rw [hpt i hi'.le]
    simp only [chainOf]
    rw [← chainPoint_comp hctr, ← chainPoint_comp hctr]
    simp only [he.eq_iff]
    split_ifs with h
    · simp
    · obtain ⟨-, hd, hleg, hsg⟩ := hpair _ _ (hP i hi') h
      simp only [hd, map_smul, hf, hleg, ← hsg, mul_smul]

variable {cube : V → C} {cube' : V' → C'}

/-- **The mean of the chain images along the common lift**: under an embedding of the polymer,
compatible cubes and centres, and corresponding chain pairs and endpoint legs, `f` sends the mean
image at `v` to `c₀` times the mean image at `e v`, where `sg v = c₀ sg' (e v)`. -/
theorem map_meanImage_of_single (hf : ∀ i, f (Pi.single i 1) = c i • Pi.single (lam i) 1)
    (he : Function.Injective e) (hκ : Set.InjOn κ X)
    (hadj : ∀ x ∈ X, ∀ y ∈ X, Gc'.Adj (κ x) (κ y) ↔ Gc.Adj x y)
    (hcube : ∀ v, cube' (e v) = κ (cube v)) (hctr : ∀ x ∈ X, ∀ v, e (ctr x v) = ctr' (κ x) (e v))
    {S : Finset V} (hS : ∀ v' ∈ S, cube v' ∈ X) {v : V} (hv : cube v ∈ X) {sg : V → ℂ}
    {sg' : V' → ℂ} {tr : V → V → ℂ} {tr' : V' → V' → ℂ} {dα : V → V → ℝ} {dα' : V' → V' → ℝ}
    {leg : V → V → G} {leg' : V' → V' → G'} {gen : V → G} {gen' : V' → G'}
    (hpair : ∀ p q, IsChainPair Gc cube ctr X p q → p ≠ q → tr' (e p) (e q) = tr p q ∧
      dα' (e p) (e q) = dα p q ∧ lam (leg p q) = leg' (e p) (e q) ∧ sg p * c (leg p q) = sg' (e p))
    (hgen : ∀ v' ∈ S, lam (gen v') = gen' (e v') ∧ sg v' * c (gen v') = sg' (e v')) {c₀ : ℂ}
    (hsg : sg v = c₀ * sg' (e v)) :
    f (meanImage Gc cube ctr X S sg tr dα leg gen v) =
      c₀ • meanImage Gc' cube' ctr' (X.image κ) (S.image e) sg' tr' dα' leg' gen' (e v) := by
  have hinner : ∀ v' ∈ S,
      f (((shortestChains Gc X (cube v) (cube v')).card : ℂ)⁻¹ •
        ∑ fc ∈ shortestChains Gc X (cube v) (cube v'),
          (chainOf sg tr dα leg (gen v') ctr fc v v').image) =
      ((shortestChains Gc' (X.image κ) (cube' (e v)) (cube' (e v'))).card : ℂ)⁻¹ •
        ∑ fc ∈ shortestChains Gc' (X.image κ) (cube' (e v)) (cube' (e v')),
          (chainOf sg' tr' dα' leg' (gen' (e v')) ctr' fc (e v) (e v')).image := by
    intro v' hv'
    rw [hcube, hcube, card_shortestChains_image hκ hadj hv (hS v' hv'),
      sum_shortestChains_image hκ hadj hv (hS v' hv')
        (fun _ fc ↦ (chainOf sg' tr' dα' leg' (gen' (e v')) ctr' fc (e v) (e v')).image),
      map_smul, map_sum]
    congr 1
    refine sum_congr rfl fun fc hfc ↦ ?_
    have hfcX := (mem_faceChains.1 hfc).2.2.1
    exact map_chainOf_image hf he (fun i w ↦ hctr _ (hfcX i) w) (P := IsChainPair Gc cube ctr X)
      (fun i hi ↦ isChainPair_chainPoint hfc hi) hpair (hgen v' hv').1 (hgen v' hv').2
  rw [meanImage, meanImage, map_smul, map_smul, map_sum, card_image_of_injective _ he,
    sum_image fun x _ y _ h ↦ he h, hsg, mul_smul]
  rw [sum_congr rfl hinner]

end ChainImages

section ChainImg

variable {C C' V V' G G' s D D' : Type*} [Fintype C] [DecidableEq C] [Fintype C']
  [DecidableEq C'] [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype s]
  [DecidableEq G] [DecidableEq G'] {Gc : SimpleGraph C} [DecidableRel Gc.Adj]
  {Gc' : SimpleGraph C'} [DecidableRel Gc'.Adj]
  {κ : C → C'} {X : Finset C} {e : V → V'} {lam : G → G'} {f : (G → ℂ) →ₗ[ℂ] (G' → ℂ)}
  {c : G → ℂ} {cube : V → C} {cube' : V' → C'} {ctr : C → V → V} {ctr' : C' → V' → V'}
  {ψ ψb : V × s → G} {ψ' ψb' : V' × s → G'} {χ χb : V × V × s → G} {χ' χb' : V' × V' × s → G'}
  {u : D → V → V → ℂ} {u' : D' → V' → V' → ℂ} {dα : V → V → ℝ} {dα' : V' → V' → ℝ}
  {σ : Finset C → V → ℂ} {σ' : Finset C' → V' → ℂ} {τ : V → ℂ}

omit [Fintype C] [DecidableEq V] in
/-- The points of a chain pair lie over `X` when the centres of a cube lie in that cube. -/
theorem IsChainPair.fst_mem_sitesOver {Gc : SimpleGraph C} {X : Finset C} {p q : V}
    (hctrX : ∀ x ∈ X, ∀ w, cube (ctr x w) = x) (h : IsChainPair Gc cube ctr X p q) :
    p ∈ sitesOver cube X := by
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rcases h with ⟨hp, -⟩ | ⟨c, hc, -, -, -, w, rfl, -⟩ | ⟨hq, w, rfl⟩
  · exact hp
  · rwa [hctrX c hc]
  · rwa [hctrX _ hq]

omit [Fintype C] [DecidableEq V] in
theorem IsChainPair.snd_mem_sitesOver {Gc : SimpleGraph C} {X : Finset C} {p q : V}
    (hctrX : ∀ x ∈ X, ∀ w, cube (ctr x w) = x) (h : IsChainPair Gc cube ctr X p q) :
    q ∈ sitesOver cube X := by
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rcases h with ⟨hp, rfl⟩ | ⟨-, -, c', hc', -, w, -, rfl⟩ | ⟨hq, -⟩
  · rwa [hctrX _ hp]
  · rwa [hctrX c' hc']
  · exact hq

/-- **The chain homomorphism along the common lift** ([CV1, Proposition 5.1 and
eq:rgcov-adjustment-intertwining], the shortest-chain images `himg` of
`map_adjust_of_single`): if the polymer embeds (`κ` injective on `X`, adjacency preserved both
ways), the sites embed compatibly with cubes, centres and legs (the centres of a cube lie in it),
the sites over `κ X` are the images of those over `X`, the chain pairs keep their transports,
Hölder weights and legs, and the generator signs are the site signs `τ` (`τ² = 1`) absorbed by the
polymer signs over `X` (`σ' (κ X) (e a) = σ X a τ a`), then `f (Θ g) = c_g Θ' (λ g)` for every
generator. -/
theorem map_chainImg_of_single (hg : Function.Injective lam)
    (hf : ∀ i, f (Pi.single i 1) = c i • Pi.single (lam i) 1) (he : Function.Injective e)
    (hκ : Set.InjOn κ X) (hadj : ∀ x ∈ X, ∀ y ∈ X, Gc'.Adj (κ x) (κ y) ↔ Gc.Adj x y)
    (hcube : ∀ v, cube' (e v) = κ (cube v)) (hctr : ∀ x ∈ X, ∀ v, e (ctr x v) = ctr' (κ x) (e v))
    (hsites : sitesOver cube' (X.image κ) = (sitesOver cube X).image e)
    (hψi : Function.Injective ψ) (hψbi : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b)
    (hψi' : Function.Injective ψ') (hψbi' : Function.Injective ψb')
    (hdisj' : ∀ a b, ψb' a ≠ ψ' b) (hψ : ∀ v β, ψ' (e v, β) = lam (ψ (v, β)))
    (hψb : ∀ v β, ψb' (e v, β) = lam (ψb (v, β))) (hτ : ∀ a, τ a * τ a = 1)
    (hcψ : ∀ v β, c (ψ (v, β)) = τ v) (hcψb : ∀ v β, c (ψb (v, β)) = τ v)
    (hctrX : ∀ x ∈ X, ∀ w, cube (ctr x w) = x)
    (hσ : ∀ a ∈ sitesOver cube X, σ' (X.image κ) (e a) = σ X a * τ a) {ζ : D} {ζ' : D'}
    (hpair : ∀ p q, IsChainPair Gc cube ctr X p q → p ≠ q →
      u' ζ' (e p) (e q) = u ζ p q ∧ dα' (e p) (e q) = dα p q ∧
      ∀ β, lam (χ (p, q, β)) = χ' (e p, e q, β) ∧ lam (χb (p, q, β)) = χb' (e p, e q, β) ∧
        c (χ (p, q, β)) = τ p ∧ c (χb (p, q, β)) = τ p) (g : G) :
    f (chainImg Gc cube ctr ψ ψb χ χb u dα σ X ζ g) =
      c g • chainImg Gc' cube' ctr' ψ' ψb' χ' χb' u' dα' σ' (X.image κ) ζ' (lam g) := by
  have hsg {a : V} (ha : a ∈ sitesOver cube X) : σ X a = τ a * σ' (X.image κ) (e a) := by
    rw [hσ a ha, mul_left_comm, hτ, mul_one]
  have hmem {v : V} (hv : v ∈ sitesOver cube X) : e v ∈ sitesOver cube' (X.image κ) := by
    rw [hsites]
    exact mem_image_of_mem e hv
  rcases chainImg_cases (cube := cube) (ψ := ψ) (ψb := ψb) X g with
    ⟨v, hv, β, rfl⟩ | ⟨v, hv, β, rfl⟩ | h
  · rw [chainImg_ψ hψi ζ hv β, ← hψ v β, chainImg_ψ hψi' ζ' (hmem hv) β, hsites, hcψ]
    exact map_meanImage_of_single hf he hκ hadj hcube hctr
      (fun v' hv' ↦ cube_mem_of_mem_sitesOver hv') (cube_mem_of_mem_sitesOver hv)
      (fun p q hpq hne ↦ by
        obtain ⟨hu, hd, hl⟩ := hpair p q hpq hne
        exact ⟨hu, hd, (hl β).1, by
          rw [(hl β).2.2.1, hσ p (hpq.fst_mem_sitesOver hctrX)]⟩)
      (fun v' hv' ↦ ⟨(hψ v' β).symm, by rw [hcψ, hσ v' hv']⟩) (hsg hv)
  · rw [chainImg_ψb hψbi hdisj ζ hv β, ← hψb v β, chainImg_ψb hψbi' hdisj' ζ' (hmem hv) β,
      hsites, hcψb]
    exact map_meanImage_of_single hf he hκ hadj hcube hctr
      (fun v' hv' ↦ cube_mem_of_mem_sitesOver hv') (cube_mem_of_mem_sitesOver hv)
      (fun p q hpq hne ↦ by
        obtain ⟨hu, hd, hl⟩ := hpair p q hpq hne
        exact ⟨by simp only [hu], hd, (hl β).2.1, by
          rw [(hl β).2.2.2, hσ p (hpq.fst_mem_sitesOver hctrX)]⟩)
      (fun v' hv' ↦ ⟨(hψb v' β).symm, by rw [hcψb, hσ v' hv']⟩) (hsg hv)
  · rw [chainImg_of_forall ζ h, hf, chainImg_of_forall ζ' fun a ha ↦ ?_]
    rw [hsites] at ha
    obtain ⟨v, hv, hva⟩ := mem_image.1 ha
    obtain ⟨a₁, a₂⟩ := a
    simp only at hva
    subst hva
    exact ⟨by rw [hψ v a₂]; exact hg.ne (h (v, a₂) hv).1,
      by rw [hψb v a₂]; exact hg.ne (h (v, a₂) hv).2⟩

end ChainImg

end AbelianGauge.Extraction
