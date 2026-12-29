/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepRealityTops

/-!
# The local Gaussian data and the fluctuation term of a step under conjugation

YM3_main.tex @5d883a6, the conjugation rule of the local Gaussian data `(𝐂, 𝚪)` of a step
(II-38-15, L37569–37579) on the simple domain (L42403–42418: "Products, bilinear transposes,
compressions and inverses preserve this rule. The connected coefficient sum uses the same subsets
and signs; the mesh resolvent products use scalar cutoffs and the same integration variable.
Hence both coefficient families, their absolutely convergent parameter series, and finally `𝐂`
and `𝚪` have the required conjugation rule. Complex conjugation is the identical calculation with
the antilinear map `A ↦ A^*` and conjugated parameters"):

* `integral_map_starRingEnd_matrix`: the Bochner integral of matrices (`L²` operator norm)
  commutes with entrywise conjugation (integrable or not);
* `decoupledSum_map_conj`: the decoupled sums `∑_i ∏_{Δ ∈ X(i)} s(Δ) c_i` (L37559–37568) at
  conjugated parameters, when the coefficients with a nonvanishing monomial are conjugated
  ("Terms whose parameter monomial vanishes are omitted", L37568);
* `localGaussianOn_map_conj`: `(𝐂, 𝚪)` of (II-38-15) at conjugated forms are the conjugates
  (compressions, products with the real projection `E₀`, the native inverse);
* `stringResolvent_map_conj`, `stringRoot_map_conj`, `localStringRoot_map_conj`: the string
  products `g_ω^μ` and roots `r_ω = π⁻¹ ∫_0^∞ μ^{-1/2} g_ω^μ dμ` (II-37-69, L38034–38060) at real
  cutoffs and conjugated local coefficients;
* `meshCutoffMatrix_map_conj`: the cutoffs `h_□` are real;
* `completedParameters_conj`, `subset_of_prod_completedParameters_ne_zero`: `s̄` (L37571–37573)
  commutes with conjugation, and a surviving monomial has its domain in `R`;
* `ConstructionData.stringCoefficient_stepPair_tripleConj_of_mem_simpleDomain` and
  `ConstructionData.localGaussian_tripleConj_of_mem_simpleDomain`: on
  `𝒬_{k+1}(X; b₀, b₁, c₀)` (the hypotheses of `grainForm_stepPair_tripleConj_of_mem_simpleDomain`)
  the strings with hull in `X` are conjugation real, and the local Gaussian data on `R = X` at
  `P^𝔠` and conjugated parameters are the conjugates of those at `P`, for every `Z₀` with
  `Z₀^♯ ⊂ X` (the source's standing condition, L37571).

The fluctuation term of the real step through its Gaussian integrals (II-53-23, L41578–41582;
"They pass through every integral. The same argument proves translation covariance and
conjugation, using the real covariant tents", L41741–41745), with the potentials read only on
the tested field ball (II-19-29, L35726–35728):

* `gaussianIntegral_map_conj`, `density_map_conj`, `conditioningIntegral_map_conj`:
  `I(Ō, 0)`, `Θ_{C̄,Γ̄}` and `𝔍(C̄, Γ̄)[F̄]` are the conjugates (II-19-65, II-19-83);
  `iteratedDeriv_conj`, `SimpleGraph.localClusterInsertion_conj` (real cluster coefficients);
* `activityTerm_conj`, `mayerIntegrandOn_conj`, `mayerIntegrand_conj`,
  `mayerIntegrand_conj_of_cutoff`, `mayerActivity_conj_of_cutoff`,
  `insertionIntegrand_conj_of_cutoff`, `insertionActivity_conj_of_cutoff`,
  `localInsertion_conj_of_cutoff` (II-19-29/30/33/34): conjugated Gaussian data at real
  parameters and potentials conjugated on the real fields of the tested ball give the conjugate
  activities and cluster sums;
* `activityDensity_conj`, `refinedDensity_conj`, `integral_refinedDensity_conj`,
  `cutoffBondTerm_conj` (II-20-79, II-20-87), `interpolatedPotential_conj_of_ball` (II-20-95),
  `bondDerivative_conj_of_eventually`, `interactionPathTerm_conj_of_cutoff`,
  `fluctuationBondTerm_conj_of_cutoff`, `fluctuationSiteTerm_conj_of_cutoff` (II-20-115,
  II-53-23);
* `restrictToRegion_tripleConj`: `(P^𝔠)|_Y = (P|_Y)^𝔠`;
* `ConstructionData.realFluctuationAt_tripleConj_of_mem_simpleDomain`: on `𝒬_{k+1}(X; b₀, b₁,
  c₀)`, `𝐅[𝕍′](X, P^𝔠, z) = conj 𝐅[𝕍′](X, P, z)` once the Jacobian, gauge, action and fourth
  potentials of the domains `Y ∈ 𝒟_k`, `Y^♯ ⊂ X`, are conjugate at the restrictions of `P^𝔠` and
  `P` on the real fields of norm `< R`, `R > max 0 𝔟(t)` (the conjugation identities of the local
  input, II-53-12, L41478–41481; owed: II-41-71, II-41-79 and the fourth-potential theorem).
-/

@[expose] public section

open Finset MeasureTheory
open scoped ComplexConjugate

namespace LatticeGauge.LargeField

/-! ### Conjugation of matrix sums and integrals -/

open scoped Matrix.Norms.L2Operator in
/-- **The integral of matrices commutes with entrywise conjugation** (`L²` operator norm): the
conjugation is a real-linear, conjugate-semilinear isometric involution, so it commutes with the
Bochner integral of an integrable family (`integral_comp_commSL`) and preserves non-integrability
(both sides `0`). -/
theorem integral_map_starRingEnd_matrix {X I : Type*} [MeasurableSpace X] {μ : Measure X}
    [Fintype I] [DecidableEq I] (φ : X → Matrix I I ℂ) :
    ∫ x, (φ x).map (starRingEnd ℂ) ∂μ = (∫ x, φ x ∂μ).map (starRingEnd ℂ) := by
  have : CompleteSpace (Matrix I I ℂ) := FiniteDimensional.complete ℂ (Matrix I I ℂ)
  let L : Matrix I I ℂ →SL[starRingEnd ℂ] Matrix I I ℂ :=
    { toFun := fun A ↦ A.map (starRingEnd ℂ)
      map_add' := fun A B ↦ Matrix.map_add _ (map_add _) A B
      map_smul' := fun c A ↦ by ext; simp
      cont := continuous_id.matrix_map Complex.continuous_conj }
  have hL : ∀ A, L A = A.map (starRingEnd ℂ) := fun _ ↦ rfl
  by_cases hφ : Integrable φ μ
  · simp only [← hL]
    exact L.integral_comp_commSL
      (fun r x ↦ by rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]) hφ
  · have h2 : ¬ Integrable (fun x ↦ (φ x).map (starRingEnd ℂ)) μ := fun h ↦ hφ (by
      have h' := L.integrable_comp h
      have e : (fun x ↦ L ((φ x).map (starRingEnd ℂ))) = φ := by
        funext x
        ext i j
        simp [hL]
      rwa [e] at h')
    rw [integral_undef hφ, integral_undef h2, Matrix.map_zero _ (map_zero _)]

/-- **The decoupled sums at conjugated parameters** (L37559–37568: `𝖠(s; p)`, `r(s; p)`; "Terms
whose parameter monomial vanishes are omitted"): if every coefficient with a nonvanishing
monomial `∏_{Δ ∈ X(i)} s(Δ)` is conjugated, `c′_i = conj c_i`, then
`∑_i ∏_{Δ ∈ X(i)} s̄(Δ) c′_i = conj (∑_i ∏_{Δ ∈ X(i)} s(Δ) c_i)` (the `tsum` commutes with the
conjugation, `Function.LeftInverse.map_tsum`). -/
theorem decoupledSum_map_conj {Δ F I : Type*} (X : F → Finset Δ) {c c' : F → Matrix I I ℂ}
    (s : Δ → ℂ) (h : ∀ i, ∏ q ∈ X i, s q ≠ 0 → c' i = (c i).map (starRingEnd ℂ)) :
    decoupledSum X c' (fun q ↦ conj (s q)) = (decoupledSum X c s).map (starRingEnd ℂ) := by
  let g : Matrix I I ℂ →+ Matrix I I ℂ := (starRingEnd ℂ).toAddMonoidHom.mapMatrix
  have hg : ∀ A, g A = A.map (starRingEnd ℂ) := fun _ ↦ rfl
  have hc : Continuous g := continuous_id.matrix_map Complex.continuous_conj
  have hinv : Function.LeftInverse g g := fun A ↦ by ext; simp [hg]
  rw [decoupledSum, decoupledSum, ← hg, Function.LeftInverse.map_tsum _ hc hc hinv]
  refine tsum_congr fun i ↦ ?_
  rw [hg]
  by_cases hp : ∏ q ∈ X i, s q = 0
  · have hp' : ∏ q ∈ X i, conj (s q) = 0 := by rw [← map_prod, hp, map_zero]
    rw [hp, hp', zero_smul, zero_smul, Matrix.map_zero _ (map_zero _)]
  · rw [h i hp]
    ext a b
    simp [map_prod]

section Local

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The local Gaussian operators at conjugated forms** (II-38-15, L37574–37579; "Products,
bilinear transposes, compressions and inverses preserve this rule", L42407–42408):
`(𝐂, 𝚪)` at `(A^*, r^*)` (entrywise conjugates) are the entrywise conjugates of `(𝐂, 𝚪)` at
`(A, r)` — the compression, the products with the real projection `E₀` and the native inverse
(`Matrix.map_starRingEnd_nonsing_inv`) commute with the conjugation. -/
theorem localGaussianOn_map_conj (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
    (A r : Matrix (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ) ℂ)
    (Z₀ : Region ι D.L N K D.M k) (R : Region ι D.L N K D.M (k + 1)) :
    localGaussianOn D N K k (A.map (starRingEnd ℂ)) (r.map (starRingEnd ℂ)) Z₀ R =
      ⟨(localGaussianOn D N K k A r Z₀ R).covariance.map (starRingEnd ℂ),
        (localGaussianOn D N K k A r Z₀ R).coupling.map (starRingEnd ℂ)⟩ := by
  have hE : ∀ E : Matrix (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ) ℂ,
      (∀ i j, conj (E i j) = E i j) → E.map (starRingEnd ℂ) = E :=
    fun E hE ↦ by ext i j; exact hE i j
  simp only [localGaussianOn]
  congr 1
  · rw [Matrix.submatrix_map, Matrix.map_starRingEnd_nonsing_inv]
  · rw [← Matrix.submatrix_map, Matrix.map_mul, Matrix.map_mul]
    congr 3
    refine (hE _ fun i j ↦ ?_).symm
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs <;> simp

/-! ### The resolvent strings -/

section Strings

variable {Q G I : Type*} [Fintype I] [DecidableEq I]

/-- **The local resolvent at a conjugated coefficient** (L38038–38044): `(μ + E_□ a^* E_□)⁻¹` is
the conjugate of `(μ + E_□ a E_□)⁻¹` for real `μ` (compression and native inverse). -/
theorem compressedResolvent_map_conj (W : Finset I) (a : Matrix I I ℂ) (μ : ℝ) :
    compressedResolvent W (a.map (starRingEnd ℂ)) μ =
      (compressedResolvent W a μ).map (starRingEnd ℂ) := by
  have key : ((μ : ℂ) • (1 : Matrix W W ℂ) +
      (a.map (starRingEnd ℂ)).submatrix Subtype.val Subtype.val)⁻¹ =
      (((μ : ℂ) • (1 : Matrix W W ℂ) + a.submatrix Subtype.val Subtype.val)⁻¹).map
        (starRingEnd ℂ) := by
    rw [Matrix.map_starRingEnd_nonsing_inv]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  ext i j
  simp only [compressedResolvent, Matrix.of_apply, Matrix.map_apply]
  split_ifs with hi hj
  · rw [key, Matrix.map_apply]
  · simp
  · simp

/-- **The commutator at a conjugated coefficient and a real cutoff** (L38045–38047):
`k_{□,S}[a_S^*] = conj k_{□,S}[a_S]` when `h_□` is real (the projections `1_Y`, `E_□` are real). -/
theorem stringCommutator_map_conj (Y W : Finset I) {h : Matrix I I ℂ}
    (hh : h.map (starRingEnd ℂ) = h) (aS : Matrix I I ℂ) (inside : Prop) [Decidable inside] :
    stringCommutator Y W h (aS.map (starRingEnd ℂ)) inside =
      (stringCommutator Y W h aS inside).map (starRingEnd ℂ) := by
  have hd : ∀ T : Finset I, (starRingEnd ℂ).mapMatrix
      (Matrix.diagonal fun i ↦ if i ∈ T then (1 : ℂ) else 0) =
      Matrix.diagonal fun i ↦ if i ∈ T then 1 else 0 := fun T ↦ by
    rw [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
    congr 1
    funext i
    split_ifs <;> simp
  have hh' : (starRingEnd ℂ).mapMatrix h = h := hh
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, stringCommutator, stringCommutator,
    map_mul, map_mul, map_sub, map_mul, hd, hd, hh']
  split_ifs
  · rw [map_mul, hh']
  · rw [map_zero]

/-- **The string product at conjugated data** (II-37-69, L38057–38059): `g_ω^μ` at real cutoffs,
conjugated local resolvents and conjugated commutators along `ω` is the conjugate. -/
theorem stringResolvent_map_conj (h : Q → Matrix I I ℂ) {g g' : ℝ → Q → Matrix I I ℂ}
    {k k' : Q → Finset G → Matrix I I ℂ} (μ : ℝ) (ω : ResolventString Q G)
    (hh : ∀ q, (h q).map (starRingEnd ℂ) = h q)
    (hg₀ : g' μ ω.1 = (g μ ω.1).map (starRingEnd ℂ))
    (hg : ∀ p ∈ ω.2, g' μ p.2 = (g μ p.2).map (starRingEnd ℂ))
    (hk : ∀ p ∈ ω.2, k' p.2 p.1 = (k p.2 p.1).map (starRingEnd ℂ)) :
    stringResolvent h g' k' μ ω = (stringResolvent h g k μ ω).map (starRingEnd ℂ) := by
  have hh' : ∀ q, (starRingEnd ℂ).mapMatrix (h q) = h q := hh
  have hl : (starRingEnd ℂ).mapMatrix
      (ω.2.map fun p ↦ -(k p.2 p.1 * g μ p.2 * h p.2)).prod =
      (ω.2.map fun p ↦ -(k' p.2 p.1 * g' μ p.2 * h p.2)).prod := by
    rw [map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun p hp ↦ ?_)
    rw [Function.comp_apply, map_neg, map_mul, map_mul, hh', RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, ← hg p hp, ← hk p hp]
  rw [← RingHom.mapMatrix_apply, stringResolvent, stringResolvent, map_mul, map_mul, map_mul, hl,
    hh', RingHom.mapMatrix_apply, ← hg₀]

open scoped Matrix.Norms.L2Operator in
/-- **The string root at conjugated data** (II-37-69, L38059–38060; "the mesh resolvent products
use scalar cutoffs and the same integration variable", L42409–42411): `r_ω = π⁻¹ ∫_0^∞ μ^{-1/2}
g_ω^μ dμ` at real cutoffs and conjugated resolvents and commutators is the conjugate
(`integral_map_starRingEnd_matrix`). -/
theorem stringRoot_map_conj (h : Q → Matrix I I ℂ) {g g' : ℝ → Q → Matrix I I ℂ}
    {k k' : Q → Finset G → Matrix I I ℂ} (ω : ResolventString Q G)
    (hh : ∀ q, (h q).map (starRingEnd ℂ) = h q)
    (hg₀ : ∀ μ, g' μ ω.1 = (g μ ω.1).map (starRingEnd ℂ))
    (hg : ∀ μ, ∀ p ∈ ω.2, g' μ p.2 = (g μ p.2).map (starRingEnd ℂ))
    (hk : ∀ p ∈ ω.2, k' p.2 p.1 = (k p.2 p.1).map (starRingEnd ℂ)) :
    stringRoot h g' k' ω = (stringRoot h g k ω).map (starRingEnd ℂ) := by
  have hint : ∀ μ : ℝ, ((μ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • stringResolvent h g' k' μ ω =
      (((μ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • stringResolvent h g k μ ω).map (starRingEnd ℂ) := by
    intro μ
    rw [stringResolvent_map_conj h μ ω hh (hg₀ μ) (hg μ) hk]
    ext i j
    simp
  rw [stringRoot, stringRoot]
  simp only [hint]
  rw [integral_map_starRingEnd_matrix]
  ext i j
  simp

/-- **The string root of conjugated local coefficients** (L38034–38060): `localStringRoot` at real
cutoffs and coefficients `a′_S = conj a_S` for every `S` of the full partial sum with
`S^∼ ⊆ □^{∼2}` at a cube `□` of `ω`, and for the regions `S_i` of `ω`, is the conjugate. -/
theorem localStringRoot_map_conj (Y : Finset I) (W : Q → Finset I) (h : Q → Matrix I I ℂ)
    {a a' : Finset G → Matrix I I ℂ} (full : Finset (Finset G)) (inside : Finset G → Q → Prop)
    [∀ S q, Decidable (inside S q)] (ω : ResolventString Q G)
    (hh : ∀ q, (h q).map (starRingEnd ℂ) = h q)
    (ha : ∀ S ∈ full, (inside S ω.1 ∨ ∃ p ∈ ω.2, inside S p.2) →
      a' S = (a S).map (starRingEnd ℂ))
    (ha' : ∀ p ∈ ω.2, a' p.1 = (a p.1).map (starRingEnd ℂ)) :
    localStringRoot Y W h a' full inside ω =
      (localStringRoot Y W h a full inside ω).map (starRingEnd ℂ) := by
  have hsum : ∀ q, (∀ S ∈ full, inside S q → a' S = (a S).map (starRingEnd ℂ)) →
      ∑ S ∈ full with inside S q, a' S = (∑ S ∈ full with inside S q, a S).map (starRingEnd ℂ) := by
    intro q hq
    rw [← RingHom.mapMatrix_apply, map_sum]
    exact Finset.sum_congr rfl fun S hS ↦ (Finset.mem_filter.1 hS).elim fun h1 h2 ↦ hq S h1 h2
  refine stringRoot_map_conj h ω hh (fun μ ↦ ?_) (fun μ p hp ↦ ?_) (fun p hp ↦ ?_)
  · rw [hsum ω.1 fun S hS hi ↦ ha S hS (Or.inl hi), compressedResolvent_map_conj]
  · rw [hsum p.2 fun S hS hi ↦ ha S hS (Or.inr ⟨p, hp, hi⟩), compressedResolvent_map_conj]
  · rw [ha' p hp, stringCommutator_map_conj Y (W p.2) (hh p.2)]

end Strings

/-! ### The completed parameters -/

section Parameters

variable {L N K M k : ℕ}

/-- **The completed parameters commute with conjugation** (L37571–37573): `s̄` takes the real
values `1` on `Z₀^♯` and `0` off `R`. -/
theorem completedParameters_conj (Z₀ : Region ι L N K M k) (R : Region ι L N K M (k + 1))
    (s : Cubes ι L N K M (k + 1) → ℂ) :
    completedParameters L N K M k Z₀ R (fun q ↦ conj (s q)) =
      fun q ↦ conj (completedParameters L N K M k Z₀ R s q) := by
  funext q
  simp only [completedParameters]
  split_ifs <;> simp

/-- **A surviving monomial has its domain in `R`** ("Terms whose parameter monomial vanishes are
omitted", L37568): if `Z₀^♯ ⊂ R` (L37571) and `∏_{Δ ∈ T} s̄(Δ) ≠ 0`, then `T ⊆ R`. -/
theorem subset_of_prod_completedParameters_ne_zero {Z₀ : Region ι L N K M k}
    {R : Region ι L N K M (k + 1)} (hZ : sharpRegion L N K M k Z₀ ⊆ R)
    (s : Cubes ι L N K M (k + 1) → ℂ) {T : Region ι L N K M (k + 1)}
    (h : ∏ q ∈ T, completedParameters L N K M k Z₀ R s q ≠ 0) : T ⊆ R := by
  intro q hq
  by_contra hqR
  exact Finset.prod_ne_zero_iff.1 h q hq (completedParameters_of_notMem s hZ hqR)

end Parameters

end Local

/-! ### The local Gaussian data on the simple domain -/

section Geometry

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]

/-- The bare sites of a region of cubes are monotone in the region. -/
theorem regionSites_mono {s j : ℕ} {Z Z' : Region ι L N K s j} (h : Z ⊆ Z') :
    regionSites L N K s j Z ⊆ regionSites L N K s j Z' := by
  classical
  intro x hx
  rw [regionSites, Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, cubeSites_mono _ _ (Finset.coe_subset.2 h) hx.2⟩

omit [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **A figure whose coarse hull lies in `X` lies in the sites of `X`** (L37561–37562: the domain
`X(·)` of a coefficient is the coarse cube hull of its figure). -/
theorem mem_domainSites_of_coarseHull_subset {M k : ℕ} {F : Finset (BareSite ι L N K)}
    {X : Region ι L N K M (k + 1)} (hF : coarseHull L N K M k F ⊆ X) {x : BareSite ι L N K}
    (hx : x ∈ F) : x ∈ LatticeGauge.domainSites (towerSize L N K) M L (k + 1) X :=
  hF (Finset.mem_image_of_mem _ hx)

/-- **The mesh cutoffs are real** (L37964–37970): `h_□` is the diagonal operator of a real
cutoff. -/
theorem meshCutoffMatrix_map_conj {n κ : Type*} [DecidableEq κ] (D : ConstructionData ι n)
    [NeZero D.L] (N K k : ℕ) [NeZero N]
    (q : Cubes ι D.L N K D.h k) :
    (meshCutoffMatrix (κ := κ) D N K k q).map (starRingEnd ℂ) = meshCutoffMatrix D N K k q := by
  rw [meshCutoffMatrix, Matrix.diagonal_map (map_zero _)]
  simp only [Complex.conj_ofReal]

end Geometry

namespace ConstructionData

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (D : ConstructionData ι (Fin 2)) [NeZero D.L]
  {N K : ℕ} [NeZero N]

/-- **The string coefficients are conjugation real on the simple domain** (II-37-69,
L38034–38060; L42409–42413: "the mesh resolvent products use scalar cutoffs and the same
integration variable. Hence both coefficient families … have the required conjugation rule"):
under the hypotheses of `grainForm_stepPair_tripleConj_of_mem_simpleDomain`, a string `ω` whose
hull `X(ω)` lies in `X` has `r_ω(p_k(P^𝔠)) = conj r_ω(p_k(P))` entrywise — every connected
coefficient it reads (`S^∼ ⊆ □^{∼2}` at a cube `□` of `ω`, and the regions `S_i` of `ω`) has its
enlargement in the figure `F_ω`, hence its sites in `X`
(`connectedForm_stepPair_tripleConj_of_mem_simpleDomain`); the cutoffs are real. -/
theorem stringCoefficient_stepPair_tripleConj_of_mem_simpleDomain {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hLo : Odd D.L) (hd : Fintype.card ι = 3) (hL : 2 ≤ D.L) (hN : 3 ≤ N)
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
    {o Bcg a b₀ b₁ c₀ aw : ℝ} (ho : 0 ≤ o) (hB : 0 ≤ Bcg) {k : ℕ} (hk : k < K)
    (ha : 0 < a) (ha₁ : a ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (ha₂ : a ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hac : a ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haς : a ≤ pivotChartRadius (Fintype.card ι) D.L /
      (2 * plainAverageConstant (Fintype.card ι) D.L + 8 * Real.pi))
    (hb₀ : b₀ ≤ a) (hb₁ : b₁ ≤ a) (h12 : 12 * (D.𝔐 : ℝ) ≤ o * D.L * D.M)
    (hY : o * D.L * D.M * Bcg * b₀ ≤ aw) (hb₁w : b₁ ≤ aw) (haw : aw ≤ 1 / 8)
    (hawc : aw ≤ flatAveragingRadius (Fintype.card ι) D.L / (2 * D.L))
    (hR : D.L ^ 2 ≤ D.L ^ D.r₁' * D.𝔐) {X : Region ι D.L N K D.M (k + 1)}
    {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D o Bcg N K (k + 1)
      (LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X) b₀ b₁ c₀)
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)]
    {ω : ResolventString (Cubes ι D.L N K D.h k) (Cubes ι D.L N K D.w k)}
    (hω : stringHull D N K k ω ⊆ X) :
    stringCoefficient D N K k β (stepPair D k (tripleConj P)) ω =
      (stringCoefficient D N K k β (stepPair D k P) ω).map (starRingEnd ℂ) := by
  have hF : ∀ x ∈ stringFigure D N K k ω,
      x ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X :=
    fun x hx ↦ mem_domainSites_of_coarseHull_subset hω hx
  have hcf : ∀ S : Region ι D.L N K D.w k,
      regionSites D.L N K D.w k (touchRegion D.L N K D.w k S) ⊆ stringFigure D N K k ω →
      connectedForm D N K k β (stepPair D k (tripleConj P)) S =
        (connectedForm D N K k β (stepPair D k P) S).map (starRingEnd ℂ) := fun S hS ↦
    D.connectedForm_stepPair_tripleConj_of_mem_simpleDomain hLo hd hL hN β ho hB hk ha ha₁ ha₂
      hac haς hb₀ hb₁ h12 hY hb₁w haw hawc hR hP fun x hx ↦
        hF x (hS (regionSites_mono (subset_touchRegion S) hx))
  unfold stringCoefficient
  refine localStringRoot_map_conj _ _ _ _ _ ω (meshCutoffMatrix_map_conj D N K k)
    (fun S _ hS ↦ hcf S ?_) (fun p hp ↦ hcf p.1 ?_)
  · rcases hS with hS | ⟨p, hp, hS⟩
    · refine hS.trans fun x hx ↦ ?_
      unfold stringFigure
      exact Finset.mem_union_left _ hx
    · refine hS.trans fun x hx ↦ ?_
      unfold stringFigure
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨p, List.mem_toFinset.2 hp, Finset.mem_union_left _ hx⟩)
  · intro x hx
    unfold stringFigure
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨p, List.mem_toFinset.2 hp, Finset.mem_union_right _ hx⟩)

/-- **The local Gaussian data are conjugation real on the simple domain** (II-38-15,
L37569–37579; L42403–42418: "Hence both coefficient families, their absolutely convergent
parameter series, and finally `𝐂` and `𝚪` have the required conjugation rule. Complex
conjugation is the identical calculation with the antilinear map `A ↦ A^*` and conjugated
parameters"): under the hypotheses of `grainForm_stepPair_tripleConj_of_mem_simpleDomain`, for
every level-`k` region `Z₀` with `Z₀^♯ ⊂ X` (L37571) and every parameter `s`, the local Gaussian
data on `R = X` at `P^𝔠` and `s̄ = conj s` are the entrywise conjugates of those at `P` and `s`:
only coefficients whose hull lies in `X` survive the completed parameters
(`subset_of_prod_completedParameters_ne_zero`), and those are conjugation real
(`connectedForm_stepPair_tripleConj_of_mem_simpleDomain`,
`stringCoefficient_stepPair_tripleConj_of_mem_simpleDomain`). -/
theorem localGaussian_tripleConj_of_mem_simpleDomain {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hLo : Odd D.L) (hd : Fintype.card ι = 3) (hL : 2 ≤ D.L) (hN : 3 ≤ N)
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
    {o Bcg a b₀ b₁ c₀ aw : ℝ} (ho : 0 ≤ o) (hB : 0 ≤ Bcg) {k : ℕ} (hk : k < K)
    (ha : 0 < a) (ha₁ : a ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (ha₂ : a ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hac : a ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haς : a ≤ pivotChartRadius (Fintype.card ι) D.L /
      (2 * plainAverageConstant (Fintype.card ι) D.L + 8 * Real.pi))
    (hb₀ : b₀ ≤ a) (hb₁ : b₁ ≤ a) (h12 : 12 * (D.𝔐 : ℝ) ≤ o * D.L * D.M)
    (hY : o * D.L * D.M * Bcg * b₀ ≤ aw) (hb₁w : b₁ ≤ aw) (haw : aw ≤ 1 / 8)
    (hawc : aw ≤ flatAveragingRadius (Fintype.card ι) D.L / (2 * D.L))
    (hR : D.L ^ 2 ≤ D.L ^ D.r₁' * D.𝔐) {X : Region ι D.L N K D.M (k + 1)}
    {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D o Bcg N K (k + 1)
      (LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X) b₀ b₁ c₀)
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)] (Z₀ : Region ι D.L N K D.M k)
    (hZ : sharpRegion D.L N K D.M k Z₀ ⊆ X) (s : Cubes ι D.L N K D.M (k + 1) → ℂ) :
    localGaussian D N K k β X Z₀ (tripleConj P) (fun q ↦ conj (s q)) =
      ⟨(localGaussian D N K k β X Z₀ P s).covariance.map (starRingEnd ℂ),
        (localGaussian D N K k β X Z₀ P s).coupling.map (starRingEnd ℂ)⟩ := by
  have hA := decoupledSum_map_conj (grainHull D N K k)
    (c := connectedForm D N K k β (stepPair D k P))
    (c' := connectedForm D N K k β (stepPair D k (tripleConj P)))
    (completedParameters D.L N K D.M k Z₀ X s) fun S hS ↦
      D.connectedForm_stepPair_tripleConj_of_mem_simpleDomain hLo hd hL hN β ho hB hk ha ha₁ ha₂
        hac haς hb₀ hb₁ h12 hY hb₁w haw hawc hR hP fun x hx ↦
          mem_domainSites_of_coarseHull_subset
            (subset_of_prod_completedParameters_ne_zero hZ s hS)
            (regionSites_mono (subset_touchRegion S) hx)
  have hr := decoupledSum_map_conj (stringHull D N K k)
    (c := stringCoefficient D N K k β (stepPair D k P))
    (c' := stringCoefficient D N K k β (stepPair D k (tripleConj P)))
    (completedParameters D.L N K D.M k Z₀ X s) fun ω hω ↦
      D.stringCoefficient_stepPair_tripleConj_of_mem_simpleDomain hLo hd hL hN β ho hB hk ha ha₁
        ha₂ hac haς hb₀ hb₁ h12 hY hb₁w haw hawc hR hP
        (subset_of_prod_completedParameters_ne_zero hZ s hω)
  rw [localGaussian, localGaussian, localGaussianOfCoefficients, localGaussianOfCoefficients,
    completedParameters_conj, hA, hr, localGaussianOn_map_conj]

end ConstructionData

/-! ### The Gaussian integrals under conjugation -/

section Integrals

open Matrix

/-- `conj (1/2) = 1/2`. -/
theorem conj_half : conj (1 / 2 : ℂ) = 1 / 2 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]

/-- `conj (u ⬝ᵥ O v) = ū ⬝ᵥ Ō v̄` (entrywise conjugates). -/
theorem dotProduct_conj_map_mulVec_conj {T T' : Type*} [Fintype T] [Fintype T'] (u : T → ℂ)
    (O : Matrix T T' ℂ) (v : T' → ℂ) :
    (fun i ↦ conj (u i)) ⬝ᵥ O.map (starRingEnd ℂ) *ᵥ (fun i ↦ conj (v i)) =
      conj (u ⬝ᵥ O *ᵥ v) := by
  simp [dotProduct, mulVec, map_sum]

/-- `Ō v̄ = conj (O v)` (entrywise conjugates). -/
theorem map_mulVec_conj {T T' : Type*} [Fintype T'] (O : Matrix T T' ℂ) (v : T' → ℂ) :
    O.map (starRingEnd ℂ) *ᵥ (fun i ↦ conj (v i)) = fun i ↦ conj ((O *ᵥ v) i) := by
  funext i
  simp [mulVec, dotProduct, map_sum]

/-- **The Gaussian integral of the conjugate matrix** (YM3_main L35165–35170):
`I(Ō, 0) = conj I(O, 0)` (the real field `B` is fixed by the conjugation; `integral_conj`). -/
theorem gaussianIntegral_map_conj {T : Type*} [Fintype T] (O : Matrix T T ℂ) :
    gaussianIntegral (O.map (starRingEnd ℂ)) 0 = conj (gaussianIntegral O 0) := by
  rw [gaussianIntegral_zero, gaussianIntegral_zero, ← integral_conj]
  congr 1
  funext B
  have hB : (fun i ↦ conj ((Complex.ofReal ∘ B) i)) = Complex.ofReal ∘ B :=
    funext fun i ↦ Complex.conj_ofReal _
  rw [← Complex.exp_conj, map_mul, ← dotProduct_conj_map_mulVec_conj, hB, map_neg, conj_half]

/-- **The conditional Gaussian density of the conjugate data** (YM3_main (II-19-83),
L35200–35207): `Θ_{C̄,Γ̄}(X, B) = conj Θ_{C,Γ}(X, B)` at real `X, B`. -/
theorem density_map_conj {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (G : ConditionalGaussianData I J) (X : J → ℝ) (B : I → ℝ) :
    ConditionalGaussianData.density
        ⟨G.covariance.map (starRingEnd ℂ), G.coupling.map (starRingEnd ℂ)⟩ X B =
      conj (G.density X B) := by
  have hX : (fun i ↦ conj ((Complex.ofReal ∘ X) i)) = Complex.ofReal ∘ X :=
    funext fun i ↦ Complex.conj_ofReal _
  have hB : (fun i ↦ conj ((Complex.ofReal ∘ B) i)) = Complex.ofReal ∘ B :=
    funext fun i ↦ Complex.conj_ofReal _
  have hΓ : G.coupling.map (starRingEnd ℂ) *ᵥ (Complex.ofReal ∘ X) =
      fun i ↦ conj ((G.coupling *ᵥ (Complex.ofReal ∘ X)) i) := by
    rw [← map_mulVec_conj, hX]
  have h1 : conj ((Complex.ofReal ∘ X) ⬝ᵥ (Complex.ofReal ∘ X)) =
      (Complex.ofReal ∘ X) ⬝ᵥ (Complex.ofReal ∘ X) := by
    simp [dotProduct, map_sum]
  have h2 : conj ((Complex.ofReal ∘ B) ⬝ᵥ G.covariance⁻¹ *ᵥ (Complex.ofReal ∘ B)) =
      (Complex.ofReal ∘ B) ⬝ᵥ (G.covariance.map (starRingEnd ℂ))⁻¹ *ᵥ (Complex.ofReal ∘ B) := by
    rw [← Matrix.map_starRingEnd_nonsing_inv, ← dotProduct_conj_map_mulVec_conj, hB]
  have h3 : conj ((Complex.ofReal ∘ B) ⬝ᵥ G.coupling *ᵥ (Complex.ofReal ∘ X)) =
      (Complex.ofReal ∘ B) ⬝ᵥ G.coupling.map (starRingEnd ℂ) *ᵥ (Complex.ofReal ∘ X) := by
    rw [← dotProduct_conj_map_mulVec_conj, hB, hX]
  have h4 : conj ((G.coupling *ᵥ (Complex.ofReal ∘ X)) ⬝ᵥ
      G.covariance *ᵥ (G.coupling *ᵥ (Complex.ofReal ∘ X))) =
      (G.coupling.map (starRingEnd ℂ) *ᵥ (Complex.ofReal ∘ X)) ⬝ᵥ
        G.covariance.map (starRingEnd ℂ) *ᵥ
          (G.coupling.map (starRingEnd ℂ) *ᵥ (Complex.ofReal ∘ X)) := by
    rw [← dotProduct_conj_map_mulVec_conj, hΓ]
  simp only [ConditionalGaussianData.density]
  rw [map_mul, map_mul, map_inv₀, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj,
    ← gaussianIntegral_map_conj, Matrix.map_starRingEnd_nonsing_inv]
  congr 2
  simp only [map_sub, map_mul, map_neg, conj_half, h1, h2, h3, h4]

/-- **The conditioning integral of the conjugate data** (YM3_main L35209–35211):
`𝔍(C̄, Γ̄)[F̄] = conj 𝔍(C, Γ)[F]` (`integral_conj` twice; no integrability needed). -/
theorem conditioningIntegral_map_conj {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (G : ConditionalGaussianData I J) (F : (I → ℝ) → ℂ) :
    ConditionalGaussianData.conditioningIntegral
        ⟨G.covariance.map (starRingEnd ℂ), G.coupling.map (starRingEnd ℂ)⟩ (fun B ↦ conj (F B)) =
      conj (G.conditioningIntegral F) := by
  have h : ∀ X B, ConditionalGaussianData.density
      ⟨G.covariance.map (starRingEnd ℂ), G.coupling.map (starRingEnd ℂ)⟩ X B * conj (F B) =
      conj (G.density X B * F B) := fun X B ↦ by rw [density_map_conj, map_mul]
  simp only [ConditionalGaussianData.conditioningIntegral, h, integral_conj]

/-- **The `m`-th derivative of the conjugate of a function of a real variable** is the conjugate
of its `m`-th derivative (`deriv.star`). -/
theorem iteratedDeriv_conj (f : ℝ → ℂ) (m : ℕ) :
    iteratedDeriv m (fun x ↦ conj (f x)) = fun x ↦ conj (iteratedDeriv m f x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    simp only [starRingEnd_apply]
    exact deriv.star

end Integrals

/-- **Cluster sums with one insertion of conjugated activities** (YM3_main (II-19-34),
L36366–36375): the coefficients `φᵀ(X)/(n-1)!` are real, so conjugating the activity and the
inserted activity on `Λ` conjugates `E′(Y)` (`Complex.conj_tsum`). -/
theorem _root_.SimpleGraph.localClusterInsertion_conj {α B : Type*} [DecidableEq B]
    (G : SimpleGraph α) (supp : α → Finset B) {w w' v v' : α → ℂ} (Λ : Finset α) (Y : Finset B)
    (hw : ∀ x ∈ Λ, w' x = conj (w x)) (hv : ∀ x ∈ Λ, v' x = conj (v x)) :
    G.localClusterInsertion supp w' v' Λ Y = conj (G.localClusterInsertion supp w v Λ Y) := by
  unfold SimpleGraph.localClusterInsertion
  rw [Complex.conj_tsum]
  refine tsum_congr fun m ↦ ?_
  unfold SimpleGraph.localClusterInsertionTerm
  rw [smul_eq_mul, smul_eq_mul, map_mul, map_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun X hX ↦ ?_
    have hXΛ : ∀ i, X i ∈ Λ := fun i ↦ Fintype.mem_piFinset.1 (Finset.mem_filter.1 hX).1 i
    rw [map_mul, map_mul, map_prod, hv _ (hXΛ 0)]
    congr 1
    · simp
    · exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ hw _ (hXΛ _))

/-! ### The Mayer activities under conjugation -/

section Mayer

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {O n κ : Type*} [Fintype n] [DecidableEq n]
  [Fintype κ] [DecidableEq κ] (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
  {J : Type*} [Fintype J]

open scoped ENNReal Matrix.Norms.L2Operator

omit [Fintype n] [DecidableEq n] in
/-- **The decoupling finite difference at conjugate Gaussian data** (II-19-30, L35731–35741):
if the Gaussian data at `Z₀` and real parameters are conjugated and `F′ = conj F`, then
`T′(γ, ι) = conj T(γ, ι)` (the indicator parameters `𝟏_{𝒦′}` are real). -/
theorem activityTerm_conj
    {G G' : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J}
    (γ : Region ι D.L N K D.M (k + 1)) (Z₀ : Region ι D.L N K D.M k)
    {F F' : (NonpivotIncidentCoord κ D N K k Z₀ → ℝ) → ℂ}
    (hG : ∀ s : Cubes ι D.L N K D.M (k + 1) → ℂ, (∀ q, conj (s q) = s q) →
      G' Z₀ s = ⟨(G Z₀ s).covariance.map (starRingEnd ℂ), (G Z₀ s).coupling.map (starRingEnd ℂ)⟩)
    (hF : ∀ B, F' B = conj (F B)) :
    activityTerm D N K k G' γ Z₀ F' = conj (activityTerm D N K k G γ Z₀ F) := by
  classical
  have hF' : F' = fun B ↦ conj (F B) := funext hF
  unfold activityTerm
  rw [map_sum]
  refine Finset.sum_congr rfl fun K' _ ↦ ?_
  rw [map_mul, hG (fun Δ ↦ if Δ ∈ K' then 1 else 0) (fun q ↦ by split_ifs <;> simp), hF',
    conditioningIntegral_map_conj]
  simp

omit [DecidableEq κ] in
/-- **A tested integrand of a conjugated factor** (II-19-29, L35721–35728): the tests read only
the real field, so `Φ′ = conj Φ` where the tests pass gives the conjugate integrand. -/
theorem mayerIntegrandOn_conj (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ≥0∞)
    (t : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ)
    (Z₀ Yv : Region ι D.L N K D.M k)
    (e : Finset (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι))
    {Φ Φ' : (NonpivotIncidentCoord κ D N K k Z₀ → ℝ) → ℂ}
    (B : NonpivotIncidentCoord κ D N K k Z₀ → ℝ)
    (hΦ : SmallTest D N K k b 𝔟 t Z₀ B (nonpivotIncidentLinks D.L N K D.M k Yv) ∧
      LargeTest D N K k b 𝔟 t Z₀ B e → Φ' B = conj (Φ B)) :
    mayerIntegrandOn D N K k b 𝔟 t Z₀ Yv e Φ' B =
      conj (mayerIntegrandOn D N K k b 𝔟 t Z₀ Yv e Φ B) := by
  unfold mayerIntegrandOn
  split_ifs with h
  · simp [hΦ h]
  · simp

omit [DecidableEq κ] in
/-- **The Mayer integrand of conjugated potentials** (II-19-29, L35721–35726): if every vertex
potential is conjugated on real fields, `F′_ι = conj F_ι` (the restricted fields are real). -/
theorem mayerIntegrand_conj (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ≥0∞)
    (t : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ)
    (valued : O → Prop) [DecidablePred valued]
    {V V' : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ}
    (i : MayerIndex ι D.L N K D.M k O)
    (hV : ∀ v ∈ i.1, ∀ B : NonpivotCoord κ D N K k v.1 → ℂ, (∀ c, conj (B c) = B c) →
      V' v.2 v.1 B = conj (V v.2 v.1 B))
    (B : NonpivotIncidentCoord κ D N K k (mayerSupport D.L N K D.M k i) → ℝ) :
    mayerIntegrand D N K k b 𝔟 t valued V' i B =
      conj (mayerIntegrand D N K k b 𝔟 t valued V i B) := by
  unfold mayerIntegrand
  refine mayerIntegrandOn_conj D N K k b 𝔟 t _ _ _ B fun _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [hV v hv (restrictCoord D N K k (mayerSupport D.L N K D.M k i) v.1 B)
    (fun c ↦ Complex.conj_ofReal _), map_sub, map_one, ← Complex.exp_conj]

omit [DecidableEq κ] in
/-- **The Mayer integrand of potentials conjugated on the tested ball** (II-19-29,
L35704–35728; "The function is defined to be zero when its small-field test vanishes, so no
potential is evaluated outside its domain"): at the threshold `𝔟` and the unit bond parameters,
if every vertex potential of sort `Σ_v` is conjugated on the real fields of norm `< R`,
`R > max 0 𝔟`, and every other one on all real fields, then `F′_ι = conj F_ι`
(`norm_coordinateField_restrictCoord_le`). -/
theorem mayerIntegrand_conj_of_cutoff (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (𝔟 R : ℝ) (hR : max 0 𝔟 < R) (valued : O → Prop) [DecidablePred valued]
    {V V' : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ}
    (i : MayerIndex ι D.L N K D.M k O)
    (hV : ∀ v ∈ i.1, ∀ B : NonpivotCoord κ D N K k v.1 → ℂ,
      (valued v.2 → ‖coordinateField D N K k b v.1 B‖ < R) → (∀ c, conj (B c) = B c) →
      V' v.2 v.1 B = conj (V v.2 v.1 B))
    (B : NonpivotIncidentCoord κ D N K k (mayerSupport D.L N K D.M k i) → ℝ) :
    mayerIntegrand D N K k b (ENNReal.ofReal 𝔟) (fun _ ↦ 1) valued V' i B =
      conj (mayerIntegrand D N K k b (ENNReal.ofReal 𝔟) (fun _ ↦ 1) valued V i B) := by
  unfold mayerIntegrand
  refine mayerIntegrandOn_conj D N K k b _ _ _ _ _ B fun h ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hn : valued v.2 → ‖coordinateField D N K k b v.1
      (restrictCoord D N K k (mayerSupport D.L N K D.M k i) v.1 B)‖ < R := fun ho ↦ by
    have hY : v.1 ⊆ testedRegion valued i.1 := fun q hq ↦
      Finset.mem_biUnion.2 ⟨v, Finset.mem_filter.2 ⟨hv, ho⟩, hq⟩
    exact (norm_coordinateField_restrictCoord_le D N K k b 𝔟 _ _ B
      (smallTest_mono_region D N K k b _ _ _ B hY h.1)).trans_lt hR
  rw [hV v hv _ hn (fun c ↦ Complex.conj_ofReal _), map_sub, map_one, ← Complex.exp_conj]

/-- **The Mayer activity of conjugated data on the tested ball** (II-19-30, L35734–35741): for
a polymer `γ ⊂ A`, if the potentials of the domains `Y ∈ 𝒟_k` with `Y^♯ ⊂ A` are conjugated on
the real fields of norm `< R` (all real fields for the sort `Σ_q`) and the Gaussian data of the
regions `Z₀` with `Z₀^♯ ⊂ A` at real parameters are conjugated, `𝗓′(γ) = conj 𝗓(γ)` (the indices
of `𝓘(γ)` have `Z_∘^♯ ⊂ γ` and admissible vertex domains). -/
theorem mayerActivity_conj_of_cutoff [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)]
    [Fintype O] (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 R : ℝ)
    (hR : max 0 𝔟 < R) (valued : O → Prop) [DecidablePred valued]
    {V V' : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ}
    {G G' : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J}
    (A γ : Region ι D.L N K D.M (k + 1)) (hγ : γ ⊆ A)
    (hV : ∀ o Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ A → (valued o → ‖coordinateField D N K k b Y B‖ < R) →
      (∀ c, conj (B c) = B c) → V' o Y B = conj (V o Y B))
    (hG : ∀ Z₀, sharpRegion D.L N K D.M k Z₀ ⊆ A → ∀ s : Cubes ι D.L N K D.M (k + 1) → ℂ,
      (∀ q, conj (s q) = s q) →
      G' Z₀ s = ⟨(G Z₀ s).covariance.map (starRingEnd ℂ), (G Z₀ s).coupling.map (starRingEnd ℂ)⟩) :
    mayerActivity D N K k b (ENNReal.ofReal 𝔟) (fun _ ↦ 1) valued V' G' A γ =
      conj (mayerActivity D N K k b (ENNReal.ofReal 𝔟) (fun _ ↦ 1) valued V G A γ) := by
  classical
  unfold mayerActivity
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mayerIndices, Finset.mem_filter] at hi
  exact activityTerm_conj D N K k γ _ (hG _ (hi.2.2.trans hγ)) fun B ↦
    mayerIntegrand_conj_of_cutoff D N K k b 𝔟 R hR valued i
      (fun v hv B' hn hB' ↦ hV v.2 v.1 B' (hi.2.1.2.1 v hv).1 (hi.2.1.2.1 v hv).2 hn hB') B

omit [DecidableEq κ] in
/-- **The integrand with an insertion of data conjugated on the tested ball** (II-19-33,
L36343–36360): the valued vertices and a valued insertion are read only after their tests. -/
theorem insertionIntegrand_conj_of_cutoff
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 R : ℝ) (hR : max 0 𝔟 < R)
    (valued : O → Prop) [DecidablePred valued]
    {V V' : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ}
    (valuedW : Prop)
    {W W' : (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ}
    (i : InsertionIndex ι D.L N K D.M k O)
    (hV : ∀ v ∈ i.1.1, ∀ B : NonpivotCoord κ D N K k v.1 → ℂ,
      (valued v.2 → ‖coordinateField D N K k b v.1 B‖ < R) → (∀ c, conj (B c) = B c) →
      V' v.2 v.1 B = conj (V v.2 v.1 B))
    (hW : ∀ B : NonpivotCoord κ D N K k i.2 → ℂ,
      (valuedW → ‖coordinateField D N K k b i.2 B‖ < R) → (∀ c, conj (B c) = B c) →
      W' i.2 B = conj (W i.2 B))
    (B : NonpivotIncidentCoord κ D N K k (insertionSupport D N K k i) → ℝ) :
    insertionIntegrand D N K k b (ENNReal.ofReal 𝔟) (fun _ ↦ 1) valued V' valuedW W' i B =
      conj (insertionIntegrand D N K k b (ENNReal.ofReal 𝔟) (fun _ ↦ 1) valued V valuedW W
        i B) := by
  unfold insertionIntegrand
  refine mayerIntegrandOn_conj D N K k b _ _ _ _ _ B fun h ↦ ?_
  have hnW : valuedW → ‖coordinateField D N K k b i.2
      (restrictCoord D N K k (insertionSupport D N K k i) i.2 B)‖ < R := fun hw ↦ by
    have hY : i.2 ⊆ insertionTestedRegion D N K k valued valuedW i := by
      simp only [insertionTestedRegion, ite_eq_left hw]
      exact Finset.subset_union_right
    exact (norm_coordinateField_restrictCoord_le D N K k b 𝔟 _ _ B
      (smallTest_mono_region D N K k b _ _ _ B hY h.1)).trans_lt hR
  rw [map_mul, map_prod, hW _ hnW (fun c ↦ Complex.conj_ofReal _)]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hn : valued v.2 → ‖coordinateField D N K k b v.1
      (restrictCoord D N K k (insertionSupport D N K k i) v.1 B)‖ < R := fun ho ↦ by
    have hY : v.1 ⊆ insertionTestedRegion D N K k valued valuedW i := fun q hq ↦
      Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨v, Finset.mem_filter.2 ⟨hv, ho⟩, hq⟩)
    exact (norm_coordinateField_restrictCoord_le D N K k b 𝔟 _ _ B
      (smallTest_mono_region D N K k b _ _ _ B hY h.1)).trans_lt hR
  rw [hV v hv _ hn (fun c ↦ Complex.conj_ofReal _), map_sub, map_one, ← Complex.exp_conj]

/-- **The inserted activity of data conjugated on the tested ball** (L36360–36364), for a
polymer `γ ⊂ A`. -/
theorem insertionActivity_conj_of_cutoff [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)]
    [Fintype O] (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 R : ℝ)
    (hR : max 0 𝔟 < R) (valued : O → Prop) [DecidablePred valued]
    {V V' : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ}
    (valuedW : Prop)
    {W W' : (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ}
    {G G' : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J}
    (A γ : Region ι D.L N K D.M (k + 1)) (hγ : γ ⊆ A)
    (hV : ∀ o Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ A → (valued o → ‖coordinateField D N K k b Y B‖ < R) →
      (∀ c, conj (B c) = B c) → V' o Y B = conj (V o Y B))
    (hW : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ A → (valuedW → ‖coordinateField D N K k b Y B‖ < R) →
      (∀ c, conj (B c) = B c) → W' Y B = conj (W Y B))
    (hG : ∀ Z₀, sharpRegion D.L N K D.M k Z₀ ⊆ A → ∀ s : Cubes ι D.L N K D.M (k + 1) → ℂ,
      (∀ q, conj (s q) = s q) →
      G' Z₀ s = ⟨(G Z₀ s).covariance.map (starRingEnd ℂ), (G Z₀ s).coupling.map (starRingEnd ℂ)⟩) :
    insertionActivity D N K k b (ENNReal.ofReal 𝔟) (fun _ ↦ 1) valued V' valuedW W' G' A γ =
      conj (insertionActivity D N K k b (ENNReal.ofReal 𝔟) (fun _ ↦ 1) valued V valuedW W G
        A γ) := by
  classical
  unfold insertionActivity
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [insertionIndices, Finset.mem_filter] at hi
  exact activityTerm_conj D N K k γ _ (hG _ (hi.2.2.trans hγ)) fun B ↦
    insertionIntegrand_conj_of_cutoff D N K k b 𝔟 R hR valued valuedW i
      (fun v hv B' hn hB' ↦ hV v.2 v.1 B' (hi.2.1.1 v hv).1 (hi.2.1.1 v hv).2 hn hB')
      (fun B' hn hB' ↦ hW i.2 B' hi.2.1.2.1 hi.2.1.2.2.1 hn hB') B

/-- **The cluster sum with one insertion of data conjugated on the tested ball** (II-19-34,
L36366–36375) on the big region `A`: the polymers of `A` lie in `A`. -/
theorem localInsertion_conj_of_cutoff [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)]
    [Fintype O] (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 R : ℝ)
    (hR : max 0 𝔟 < R) (valued : O → Prop) [DecidablePred valued]
    {V V' : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ}
    (valuedW : Prop)
    {W W' : (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ}
    {G G' : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J}
    (A X : Region ι D.L N K D.M (k + 1))
    (hV : ∀ o Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ A → (valued o → ‖coordinateField D N K k b Y B‖ < R) →
      (∀ c, conj (B c) = B c) → V' o Y B = conj (V o Y B))
    (hW : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ A → (valuedW → ‖coordinateField D N K k b Y B‖ < R) →
      (∀ c, conj (B c) = B c) → W' Y B = conj (W Y B))
    (hG : ∀ Z₀, sharpRegion D.L N K D.M k Z₀ ⊆ A → ∀ s : Cubes ι D.L N K D.M (k + 1) → ℂ,
      (∀ q, conj (s q) = s q) →
      G' Z₀ s = ⟨(G Z₀ s).covariance.map (starRingEnd ℂ), (G Z₀ s).coupling.map (starRingEnd ℂ)⟩) :
    localInsertion D N K k b (ENNReal.ofReal 𝔟) (fun _ ↦ 1) valued V' valuedW W' G' A X =
      conj (localInsertion D N K k b (ENNReal.ofReal 𝔟) (fun _ ↦ 1) valued V valuedW W G A X) := by
  classical
  have hA : ∀ γ ∈ domainPolymers D N K k A, γ ⊆ A := fun γ hγ ↦ by
    rw [domainPolymers, Finset.mem_filter, Finset.mem_powerset] at hγ
    exact hγ.1
  exact SimpleGraph.localClusterInsertion_conj _ _ _ _
    (fun γ hγ ↦ mayerActivity_conj_of_cutoff D N K k b 𝔟 R hR valued A γ (hA γ hγ) hV hG)
    (fun γ hγ ↦ insertionActivity_conj_of_cutoff D N K k b 𝔟 R hR valued valuedW A γ (hA γ hγ)
      hV hW hG)

end Mayer

/-! ### The fluctuation contribution under conjugation -/

section Fluctuation

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {O n κ : Type*} [Fintype n] [DecidableEq n]
  [Fintype κ] [DecidableEq κ] (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
  {J : Type*} [Fintype J]

open scoped ENNReal Matrix.Norms.L2Operator

omit [Fintype n] [DecidableEq n] in
/-- **The finite-difference density of conjugate Gaussian data** (proof of II-20-87,
L36848–36854): `g′^γ(Z₀; 𝕏, B) = conj g^γ(Z₀; 𝕏, B)` at real `𝕏, B`. -/
theorem activityDensity_conj
    {G G' : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J}
    (γ : Region ι D.L N K D.M (k + 1)) (Z₀ : Region ι D.L N K D.M k)
    (hG : ∀ s : Cubes ι D.L N K D.M (k + 1) → ℂ, (∀ q, conj (s q) = s q) →
      G' Z₀ s = ⟨(G Z₀ s).covariance.map (starRingEnd ℂ), (G Z₀ s).coupling.map (starRingEnd ℂ)⟩)
    (X : J → ℝ) (B : NonpivotIncidentCoord κ D N K k Z₀ → ℝ) :
    activityDensity D N K k G' γ Z₀ X B = conj (activityDensity D N K k G γ Z₀ X B) := by
  classical
  unfold activityDensity
  rw [map_sum]
  refine Finset.sum_congr rfl fun K' _ ↦ ?_
  rw [map_mul, hG (fun Δ ↦ if Δ ∈ K' then 1 else 0) (fun q ↦ by split_ifs <;> simp),
    density_map_conj]
  simp

/-- **The refined density of conjugate data** (proof of II-20-87, L36848–36856): the cluster
coefficient `ρ^T/m!` is real. -/
theorem refinedDensity_conj (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ)
    {V V' : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ}
    {G G' : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J}
    {m : ℕ} (γs : Fin m → Region ι D.L N K D.M (k + 1))
    (ιs : Fin m → MayerIndex ι D.L N K D.M k O) (ω : RefinedSpace κ D N K k J ιs)
    (hV : ∀ i, ∀ v ∈ (ιs i).1, ∀ B : NonpivotCoord κ D N K k v.1 → ℂ,
      (∀ c, conj (B c) = B c) → V' v.2 v.1 B = conj (V v.2 v.1 B))
    (hG : ∀ i, ∀ s : Cubes ι D.L N K D.M (k + 1) → ℂ, (∀ q, conj (s q) = s q) →
      G' (mayerSupport D.L N K D.M k (ιs i)) s =
        ⟨(G (mayerSupport D.L N K D.M k (ιs i)) s).covariance.map (starRingEnd ℂ),
          (G (mayerSupport D.L N K D.M k (ιs i)) s).coupling.map (starRingEnd ℂ)⟩) :
    refinedDensity D N K k b 𝔟 V' G' γs ιs ω = conj (refinedDensity D N K k b 𝔟 V G γs ιs ω) := by
  unfold refinedDensity
  rw [map_mul, map_mul, map_prod, map_inv₀, map_natCast, map_intCast]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [map_mul, activityDensity_conj D N K k (γs i) _ (hG i),
    mayerIntegrand_conj D N K k b _ _ _ (ιs i) (hV i)]

omit [Fintype ι] [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] [NeZero D.L]
  [NeZero N] in
/-- The polymers of a big region lie in it (II-19-31, L35752–35756). -/
theorem subset_of_mem_domainPolymers [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)]
    {R γ : Region ι D.L N K D.M (k + 1)} (hγ : γ ∈ domainPolymers D N K k R) : γ ⊆ R := by
  classical
  rw [domainPolymers, Finset.mem_filter, Finset.mem_powerset] at hγ
  exact hγ.1

omit [Fintype n] [DecidableEq n] [DecidableEq κ] in
/-- The indices of `𝓘(γ)` are admissible with `Z_∘^♯ ⊂ γ` (II-19-30, L35731–35733). -/
theorem mem_mayerIndices_iff [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] [Fintype O]
    (valued : O → Prop) [DecidablePred valued] {R γ : Region ι D.L N K D.M (k + 1)}
    {i : MayerIndex ι D.L N K D.M k O} :
    i ∈ mayerIndices D N K k valued R γ ↔ MayerIndexAdmissible D N K k valued R i ∧
      sharpRegion D.L N K D.M k (mayerSupport D.L N K D.M k i) ⊆ γ := by
  classical
  rw [mayerIndices, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

/-- **One refined integral of conjugate data** (proof of II-20-87, L36840–36856): for polymers
`γ_i ⊂ R` and indices `ι_i ∈ 𝓘(γ_i)`, `∫ d′_α 𝟏{θ′^b ≤ θ^b} = conj ∫ d_α 𝟏{θ′^b ≤ θ^b}`. -/
theorem integral_refinedDensity_conj
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ)
    {V V' : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ}
    {G G' : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J}
    (R : Region ι D.L N K D.M (k + 1))
    (c : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι) {m : ℕ}
    (γs : Fin m → Region ι D.L N K D.M (k + 1)) (ιs : Fin m → MayerIndex ι D.L N K D.M k O)
    (hγ : ∀ i, γs i ⊆ R)
    (hι : ∀ i, MayerIndexAdmissible D N K k (fun _ : O ↦ False) R (ιs i) ∧
      sharpRegion D.L N K D.M k (mayerSupport D.L N K D.M k (ιs i)) ⊆ γs i)
    (hV : ∀ o Y, sharpRegion D.L N K D.M k Y ⊆ R → ∀ B : NonpivotCoord κ D N K k Y → ℂ,
      (∀ c, conj (B c) = B c) → V' o Y B = conj (V o Y B))
    (hG : ∀ Z₀, sharpRegion D.L N K D.M k Z₀ ⊆ R → ∀ s : Cubes ι D.L N K D.M (k + 1) → ℂ,
      (∀ q, conj (s q) = s q) →
      G' Z₀ s = ⟨(G Z₀ s).covariance.map (starRingEnd ℂ), (G Z₀ s).coupling.map (starRingEnd ℂ)⟩) :
    ∫ ω : RefinedSpace κ D N K k J ιs, refinedDensity D N K k b 𝔟 V' G' γs ιs ω *
        (if otherRatio D N K k b 𝔟 ιs ω c ≤ leadingRatio D N K k b 𝔟 ιs ω c then 1 else 0) =
      conj (∫ ω : RefinedSpace κ D N K k J ιs, refinedDensity D N K k b 𝔟 V G γs ιs ω *
        (if otherRatio D N K k b 𝔟 ιs ω c ≤ leadingRatio D N K k b 𝔟 ιs ω c then 1 else 0)) := by
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  beta_reduce
  rw [map_mul, refinedDensity_conj D N K k b 𝔟 γs ιs ω
    (fun i v hv B hB ↦ hV v.2 v.1 ((hι i).1.2.1 v hv).2 B hB)
    (fun i ↦ hG _ ((hι i).2.trans (hγ i)))]
  congr 1
  split_ifs <;> simp

/-- **The sharp-cutoff difference of conjugate data** (II-20-79, L36840–36846): if the
potentials of the domains `Y` with `Y^♯ ⊂ R` are conjugated on real fields and the Gaussian data
of the regions `Z₀` with `Z₀^♯ ⊂ R` at real parameters are conjugated, `E′^χ(X, b) = conj
E^χ(X, b)` (the ratios and their order read only the real field). -/
theorem cutoffBondTerm_conj [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] [Fintype O]
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 : ℝ)
    {V V' : O → (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ}
    {G G' : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J}
    (R X : Region ι D.L N K D.M (k + 1))
    (c : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι)
    (hV : ∀ o Y, sharpRegion D.L N K D.M k Y ⊆ R → ∀ B : NonpivotCoord κ D N K k Y → ℂ,
      (∀ c, conj (B c) = B c) → V' o Y B = conj (V o Y B))
    (hG : ∀ Z₀, sharpRegion D.L N K D.M k Z₀ ⊆ R → ∀ s : Cubes ι D.L N K D.M (k + 1) → ℂ,
      (∀ q, conj (s q) = s q) →
      G' Z₀ s = ⟨(G Z₀ s).covariance.map (starRingEnd ℂ), (G Z₀ s).coupling.map (starRingEnd ℂ)⟩) :
    cutoffBondTerm D N K k b 𝔟 V' G' R X c = conj (cutoffBondTerm D N K k b 𝔟 V G R X c) := by
  classical
  unfold cutoffBondTerm
  rw [Complex.conj_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun γs hγs ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun ιs hιs ↦ ?_
  exact integral_refinedDensity_conj D N K k b 𝔟 R c γs ιs
    (fun i ↦ subset_of_mem_domainPolymers D N K k
      (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hγs).1 i))
    (fun i ↦ (mem_mayerIndices_iff D N K k _).1
      (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hιs).1 i)) hV hG

omit [DecidableEq κ] in
/-- **The interpolated interaction of potentials conjugated on a ball** (II-20-95,
L36931–36938): for real `τ`, real bond parameters `𝐰`, a real field `B` with
`‖𝐰·B‖ < R`, if `𝕍^J, 𝕍^G, 𝕍^A` of `Y` are conjugated on the real fields of norm `< R`,
`𝕍′^int_𝐰(Y; B) = conj 𝕍^int_𝐰(Y; B)`: the fields `σ 𝐰·B`, `σ ∈ [0, 1]`, lie in the ball, so
the `ε`-germ at `0` of `[𝕍^G + τ𝕍^A](Y; σ 𝐰·B + ε B)` is conjugated
(`Filter.EventuallyEq.iteratedDeriv_eq`, `iteratedDeriv_conj`). -/
theorem interpolatedPotential_conj_of_ball
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (R : ℝ) {τ : ℂ} (hτ : conj τ = τ)
    {VJ VG VA VJ' VG' VA' : (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ}
    (w : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ) (Y : Region ι D.L N K D.M k)
    {B : NonpivotCoord κ D N K k Y → ℂ} (hB : ∀ c, conj (B c) = B c)
    (hw : ‖coordinateField D N K k b Y (scaleCoord D N K k Y w B)‖ < R)
    (hJ : ∀ B', ‖coordinateField D N K k b Y B'‖ < R → (∀ c, conj (B' c) = B' c) →
      VJ' Y B' = conj (VJ Y B'))
    (hG : ∀ B', ‖coordinateField D N K k b Y B'‖ < R → (∀ c, conj (B' c) = B' c) →
      VG' Y B' = conj (VG Y B'))
    (hA : ∀ B', ‖coordinateField D N K k b Y B'‖ < R → (∀ c, conj (B' c) = B' c) →
      VA' Y B' = conj (VA Y B')) :
    interpolatedPotential D N K k τ VJ' VG' VA' w Y B =
      conj (interpolatedPotential D N K k τ VJ VG VA w Y B) := by
  have hsc : ∀ c, conj (scaleCoord D N K k Y w B c) = scaleCoord D N K k Y w B c := fun c ↦ by
    simp [scaleCoord, hB c]
  have hs : ∀ σ ε : ℝ, ∀ c, conj (((σ : ℂ) • scaleCoord D N K k Y w B + (ε : ℂ) • B) c) =
      ((σ : ℂ) • scaleCoord D N K k Y w B + (ε : ℂ) • B) c := fun σ ε c ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, Complex.conj_ofReal,
      hsc c, hB c]
  have key : ∀ f f' : ℝ → ℂ, f' =ᶠ[nhds 0] (fun ε ↦ conj (f ε)) →
      iteratedDeriv 2 f' 0 = conj (iteratedDeriv 2 f 0) := fun f f' h ↦ by
    rw [h.iteratedDeriv_eq, iteratedDeriv_conj]
  unfold interpolatedPotential
  rw [map_add, hJ _ hw hsc, ← intervalIntegral.intervalIntegral_conj]
  congr 1
  refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
  have hσ1 : |σ| ≤ 1 := by
    rw [Set.uIcc_of_le zero_le_one] at hσ
    exact abs_le.2 ⟨by linarith [hσ.1], hσ.2⟩
  have h0 : ‖coordinateField D N K k b Y
      ((σ : ℂ) • scaleCoord D N K k Y w B + ((0 : ℝ) : ℂ) • B)‖ < R := by
    rw [Complex.ofReal_zero, zero_smul, add_zero, map_smul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hσ1).trans_lt hw
  have hc : ContinuousAt (fun ε : ℝ ↦ coordinateField D N K k b Y
      ((σ : ℂ) • scaleCoord D N K k Y w B + (ε : ℂ) • B)) 0 :=
    ((coordinateField D N K k b Y).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.smul continuous_const))).continuousAt
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  refine key _ _ ?_
  filter_upwards [hc.norm.eventually (gt_mem_nhds h0)] with ε hε
  rw [map_add, map_mul, hτ, hG _ hε (hs σ ε), hA _ hε (hs σ ε)]

omit [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] in
/-- **The bond derivative of families conjugated near the diagonal** (L36941–36946): if
`𝕍′_𝐰(Y; B) = conj 𝕍_𝐰(Y; B)` for `𝐰 = (v, …, s, …, v)` with `s` near `v`, the
`v_b`-derivatives agree up to conjugation (`Filter.EventuallyEq.deriv_eq`, `deriv.star`). -/
theorem bondDerivative_conj_of_eventually
    {P P' : (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ) →
      (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ}
    (v : ℝ) (c : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι)
    (Y : Region ι D.L N K D.M k) (B : NonpivotCoord κ D N K k Y → ℂ)
    (h : (fun s : ℝ ↦ P' (Function.update (fun _ ↦ v) c s) Y B) =ᶠ[nhds v]
      fun s ↦ conj (P (Function.update (fun _ ↦ v) c s) Y B)) :
    bondDerivative D N K k P' v c Y B = conj (bondDerivative D N K k P v c Y B) := by
  unfold bondDerivative
  rw [h.deriv_eq]
  simp only [starRingEnd_apply]
  exact deriv.star

/-- **The interaction path term of data conjugated on the tested ball** (II-20-115,
L41569–41572): for real `τ` and `R > max 0 𝔟`, if `𝕍^q` of the domains `Y` with `Y^♯ ⊂ X` is
conjugated on all real fields, `𝕍^J, 𝕍^G, 𝕍^A, 𝕍′` of the domains `Y ∈ 𝒟_k` with `Y^♯ ⊂ X` on the
real fields of norm `< R`, and the Gaussian data of the regions `Z₀` with `Z₀^♯ ⊂ X` at real
parameters are conjugated, then `E′^•(X, b) = conj E^•(X, b)`: every interpolation parameter
`v ∈ [0, 1]`, the insertion and its bond derivative read the potentials inside the ball
(`intervalIntegral_conj`, `localInsertion_conj_of_cutoff`). -/
theorem interactionPathTerm_conj_of_cutoff [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)]
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 R : ℝ) (hR : max 0 𝔟 < R)
    {τ : ℂ} (hτ : conj τ = τ)
    {Vq VJ VG VA V' Vq' VJ' VG' VA' V'' :
      (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ}
    {G G' : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J}
    (X : Region ι D.L N K D.M (k + 1)) (c : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι)
    (hq : ∀ Y, sharpRegion D.L N K D.M k Y ⊆ X → ∀ B : NonpivotCoord κ D N K k Y → ℂ,
      (∀ c, conj (B c) = B c) → Vq' Y B = conj (Vq Y B))
    (hJ : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k b Y B‖ < R →
      (∀ c, conj (B c) = B c) → VJ' Y B = conj (VJ Y B))
    (hGp : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k b Y B‖ < R →
      (∀ c, conj (B c) = B c) → VG' Y B = conj (VG Y B))
    (hA : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k b Y B‖ < R →
      (∀ c, conj (B c) = B c) → VA' Y B = conj (VA Y B))
    (h4 : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k b Y B‖ < R →
      (∀ c, conj (B c) = B c) → V'' Y B = conj (V' Y B))
    (hG : ∀ Z₀, sharpRegion D.L N K D.M k Z₀ ⊆ X → ∀ s : Cubes ι D.L N K D.M (k + 1) → ℂ,
      (∀ q, conj (s q) = s q) →
      G' Z₀ s = ⟨(G Z₀ s).covariance.map (starRingEnd ℂ), (G Z₀ s).coupling.map (starRingEnd ℂ)⟩) :
    interactionPathTerm D N K k b (ENNReal.ofReal 𝔟) τ Vq' VJ' VG' VA' V'' G' X c =
      conj (interactionPathTerm D N K k b (ENNReal.ofReal 𝔟) τ Vq VJ VG VA V' G X c) := by
  unfold interactionPathTerm
  rw [← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun v hv ↦ ?_
  have hv1 : |v| ≤ 1 := by
    rw [Set.uIcc_of_le zero_le_one] at hv
    exact abs_le.2 ⟨by linarith [hv.1], hv.2⟩
  have hdiag : ∀ Y (B : NonpivotCoord κ D N K k Y → ℂ), ‖coordinateField D N K k b Y B‖ < R →
      ‖coordinateField D N K k b Y (scaleCoord D N K k Y (fun _ ↦ v) B)‖ < R := fun Y B hB ↦ by
    rw [scaleCoord_const, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv1).trans_lt hB
  have hreal : ∀ Y (w : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι → ℝ)
      (B : NonpivotCoord κ D N K k Y → ℂ), (∀ c, conj (B c) = B c) →
      ∀ c, conj (scaleCoord D N K k Y w B c) = scaleCoord D N K k Y w B c :=
    fun Y w B hB c ↦ by simp [scaleCoord, hB c]
  refine localInsertion_conj_of_cutoff D N K k b 𝔟 R hR _ True X X
    (fun o Y B hY hYX hB hBr ↦ ?_) (fun Y B hY hYX hB hBr ↦ ?_) hG
  · cases o with
    | quadratic => exact hq Y hYX B hBr
    | interaction =>
      exact interpolatedPotential_conj_of_ball D N K k b R hτ _ Y hBr (hdiag Y B (hB trivial))
        (fun B' h1 h2 ↦ hJ Y B' hY hYX h1 h2) (fun B' h1 h2 ↦ hGp Y B' hY hYX h1 h2)
        (fun B' h1 h2 ↦ hA Y B' hY hYX h1 h2)
    | fourth => exact h4 Y _ hY hYX (hdiag Y B (hB trivial)) (hreal Y _ B hBr)
  · have hn : ‖coordinateField D N K k b Y
        (scaleCoord D N K k Y (Function.update (fun _ ↦ v) c v) B)‖ < R := by
      rw [Function.update_eq_self]
      exact hdiag Y B (hB trivial)
    have hc : ContinuousAt (fun s : ℝ ↦ coordinateField D N K k b Y
        (scaleCoord D N K k Y (Function.update (fun _ ↦ v) c s) B)) v :=
      ((coordinateField D N K k b Y).continuous.comp
        ((continuous_scaleCoord D N K k Y B).comp
          (continuous_const.update c continuous_id))).continuousAt
    rw [map_add, bondDerivative_conj_of_eventually D N K k
        (P := interpolatedPotential D N K k τ VJ VG VA)
        (P' := interpolatedPotential D N K k τ VJ' VG' VA') v c Y B ?_,
      bondDerivative_conj_of_eventually D N K k
        (P := fun w Y B ↦ V' Y (scaleCoord D N K k Y w B))
        (P' := fun w Y B ↦ V'' Y (scaleCoord D N K k Y w B)) v c Y B ?_]
    · filter_upwards [hc.norm.eventually (gt_mem_nhds hn)] with s hs
      exact h4 Y _ hY hYX hs (hreal Y _ B hBr)
    · filter_upwards [hc.norm.eventually (gt_mem_nhds hn)] with s hs
      exact interpolatedPotential_conj_of_ball D N K k b R hτ _ Y hBr hs
        (fun B' h1 h2 ↦ hJ Y B' hY hYX h1 h2) (fun B' h1 h2 ↦ hGp Y B' hY hYX h1 h2)
        (fun B' h1 h2 ↦ hA Y B' hY hYX h1 h2)

/-- **The bond term of the fluctuation contribution of data conjugated on the tested ball**
(II-20-115, II-53-23). -/
theorem fluctuationBondTerm_conj_of_cutoff [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)]
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 R : ℝ) (hR : max 0 𝔟 < R)
    {τ : ℂ} (hτ : conj τ = τ)
    {Vq VJ VG VA V' Vq' VJ' VG' VA' V'' :
      (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ}
    {G G' : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J}
    (X : Region ι D.L N K D.M (k + 1)) (c : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι)
    (hq : ∀ Y, sharpRegion D.L N K D.M k Y ⊆ X → ∀ B : NonpivotCoord κ D N K k Y → ℂ,
      (∀ c, conj (B c) = B c) → Vq' Y B = conj (Vq Y B))
    (hJ : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k b Y B‖ < R →
      (∀ c, conj (B c) = B c) → VJ' Y B = conj (VJ Y B))
    (hGp : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k b Y B‖ < R →
      (∀ c, conj (B c) = B c) → VG' Y B = conj (VG Y B))
    (hA : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k b Y B‖ < R →
      (∀ c, conj (B c) = B c) → VA' Y B = conj (VA Y B))
    (h4 : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k b Y B‖ < R →
      (∀ c, conj (B c) = B c) → V'' Y B = conj (V' Y B))
    (hG : ∀ Z₀, sharpRegion D.L N K D.M k Z₀ ⊆ X → ∀ s : Cubes ι D.L N K D.M (k + 1) → ℂ,
      (∀ q, conj (s q) = s q) →
      G' Z₀ s = ⟨(G Z₀ s).covariance.map (starRingEnd ℂ), (G Z₀ s).coupling.map (starRingEnd ℂ)⟩) :
    fluctuationBondTerm D N K k b 𝔟 τ Vq' VJ' VG' VA' V'' G' X c =
      conj (fluctuationBondTerm D N K k b 𝔟 τ Vq VJ VG VA V' G X c) := by
  unfold fluctuationBondTerm
  rw [map_add, cutoffBondTerm_conj D N K k b 𝔟 X X c (fun _ Y hY B hB ↦ hq Y hY B hB) hG,
    interactionPathTerm_conj_of_cutoff D N K k b 𝔟 R hR hτ X c hq hJ hGp hA h4 hG]

/-- **The site term of the fluctuation contribution of data conjugated on the tested ball**
(II-53-23, L41578–41582; "They pass through every integral. The same argument proves
translation covariance and conjugation, using the real covariant tents", L41741–41745): the
tents `h_z(b)` are real. -/
theorem fluctuationSiteTerm_conj_of_cutoff [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)]
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔟 R : ℝ) (hR : max 0 𝔟 < R)
    {τ : ℂ} (hτ : conj τ = τ)
    {Vq VJ VG VA V' Vq' VJ' VG' VA' V'' :
      (Y : Region ι D.L N K D.M k) → (NonpivotCoord κ D N K k Y → ℂ) → ℂ}
    {G G' : (Z₀ : Region ι D.L N K D.M k) → (Cubes ι D.L N K D.M (k + 1) → ℂ) →
      ConditionalGaussianData (NonpivotIncidentCoord κ D N K k Z₀) J}
    (X : Region ι D.L N K D.M (k + 1)) (z : ι → ZMod (towerSize D.L N (K - (k + 1))))
    (hq : ∀ Y, sharpRegion D.L N K D.M k Y ⊆ X → ∀ B : NonpivotCoord κ D N K k Y → ℂ,
      (∀ c, conj (B c) = B c) → Vq' Y B = conj (Vq Y B))
    (hJ : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k b Y B‖ < R →
      (∀ c, conj (B c) = B c) → VJ' Y B = conj (VJ Y B))
    (hGp : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k b Y B‖ < R →
      (∀ c, conj (B c) = B c) → VG' Y B = conj (VG Y B))
    (hA : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k b Y B‖ < R →
      (∀ c, conj (B c) = B c) → VA' Y B = conj (VA Y B))
    (h4 : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k b Y B‖ < R →
      (∀ c, conj (B c) = B c) → V'' Y B = conj (V' Y B))
    (hG : ∀ Z₀, sharpRegion D.L N K D.M k Z₀ ⊆ X → ∀ s : Cubes ι D.L N K D.M (k + 1) → ℂ,
      (∀ q, conj (s q) = s q) →
      G' Z₀ s = ⟨(G Z₀ s).covariance.map (starRingEnd ℂ), (G Z₀ s).coupling.map (starRingEnd ℂ)⟩) :
    fluctuationSiteTerm D N K k b 𝔟 τ Vq' VJ' VG' VA' V'' G' X z =
      conj (fluctuationSiteTerm D N K k b 𝔟 τ Vq VJ VG VA V' G X z) := by
  unfold fluctuationSiteTerm
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal,
    fluctuationBondTerm_conj_of_cutoff D N K k b 𝔟 R hR hτ X c hq hJ hGp hA h4 hG]

end Fluctuation

/-! ### The fluctuation term of the real step under conjugation -/

/-- **Restriction commutes with the conjugation of triples** (II-16-16, L37219–37223; L37136):
`(P^𝔠)|_Y = (P|_Y)^𝔠` — the scale factors `λ`, `λ³` are real. -/
theorem restrictToRegion_tripleConj {ι n : Type*} [LinearOrder ι] [Fintype n]
    [DecidableEq n] (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ)
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K)) :
    restrictToRegion D N K k Y (tripleConj P) = tripleConj (restrictToRegion D N K k Y P) := by
  classical
  simp only [restrictToRegion, restrictTriple, tripleConj]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> funext l <;> apply Subtype.ext <;> dsimp only <;>
    split_ifs <;> simp [star_smul]

namespace ConstructionData

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (D : ConstructionData ι (Fin 2)) [NeZero D.L]
  {N K : ℕ} [NeZero N]

open scoped Matrix.Norms.L2Operator in
/-- **The fluctuation term of the real step is conjugation real on the simple domain, given the
conjugation of its four potentials on the tested field ball** (II-53-23, L41578–41582; "They
pass through every integral. The same argument proves translation covariance and conjugation,
using the real covariant tents", L41741–41745; the Gaussian data, L42403–42418; "Translation
covariance and conjugation identities are imposed when their corresponding conclusions are used",
II-53-12, L41478–41481): under the hypotheses of `localGaussian_tripleConj_of_mem_simpleDomain`
and for `R > max 0 𝔟(t)`, if the Jacobian, gauge, action and fourth potentials of every domain
`Y ∈ 𝒟_k` with `Y^♯ ⊂ X`, read at the restrictions of `P^𝔠` and `P`, are conjugate on the real
fields of norm `< R` (`V(B^*) = conj V(B)`, L41747–41749; owed: II-41-71, II-41-79 and the
fourth-potential theorem), then `𝐅[𝕍′](X, P^𝔠, z) = conj 𝐅[𝕍′](X, P, z)`: the site term, the
cutoff difference, the interaction path, every cluster sum, Mayer activity, finite difference and
Gaussian integral pass to the conjugate (`fluctuationSiteTerm_conj_of_cutoff`), the Gaussian
data at real parameters being conjugate (`localGaussian_tripleConj_of_mem_simpleDomain`);
`𝕍^q = 0` and `τ = 1` are real. -/
theorem realFluctuationAt_tripleConj_of_mem_simpleDomain {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hLo : Odd D.L) (hd : Fintype.card ι = 3) (hL : 2 ≤ D.L) (hN : 3 ≤ N)
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
    {o Bcg a b₀ b₁ c₀ aw : ℝ} (ho : 0 ≤ o) (hB : 0 ≤ Bcg) {k : ℕ} (hk : k < K)
    (ha : 0 < a) (ha₁ : a ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (ha₂ : a ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hac : a ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haς : a ≤ pivotChartRadius (Fintype.card ι) D.L /
      (2 * plainAverageConstant (Fintype.card ι) D.L + 8 * Real.pi))
    (hb₀ : b₀ ≤ a) (hb₁ : b₁ ≤ a) (h12 : 12 * (D.𝔐 : ℝ) ≤ o * D.L * D.M)
    (hY : o * D.L * D.M * Bcg * b₀ ≤ aw) (hb₁w : b₁ ≤ aw) (haw : aw ≤ 1 / 8)
    (hawc : aw ≤ flatAveragingRadius (Fintype.card ι) D.L / (2 * D.L))
    (hR : D.L ^ 2 ≤ D.L ^ D.r₁' * D.𝔐) {X : Region ι D.L N K D.M (k + 1)}
    {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D o Bcg N K (k + 1)
      (LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X) b₀ b₁ c₀)
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)]
    [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] (t R : ℝ)
    (hRt : max 0 (stepThreshold D t) < R) (𝔥 : ShiftFamily ι (Fin 2) D N K k)
    (V' : (Y : Region ι D.L N K D.M k) → Triple ι (Fin 2) (BareSite ι D.L N K) →
      (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (z : ι → ZMod (towerSize D.L N (K - (k + 1))))
    (hJ : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k β Y B‖ < R →
      (∀ c, conj (B c) = B c) →
      jacobianPotential D N K k t β Y (restrictToRegion D N K k Y (tripleConj P)) B =
        conj (jacobianPotential D N K k t β Y (restrictToRegion D N K k Y P) B))
    (hG : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k β Y B‖ < R →
      (∀ c, conj (B c) = B c) →
      gaugePotential D N K k t β Y (restrictToRegion D N K k Y (tripleConj P)) B =
        conj (gaugePotential D N K k t β Y (restrictToRegion D N K k Y P) B))
    (hA : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k β Y B‖ < R →
      (∀ c, conj (B c) = B c) →
      actionPotentialAt D N K k t β 𝔥 Y (restrictToRegion D N K k Y (tripleConj P)) B =
        conj (actionPotentialAt D N K k t β 𝔥 Y (restrictToRegion D N K k Y P) B))
    (h4 : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k β Y B‖ < R →
      (∀ c, conj (B c) = B c) →
      V' Y (restrictToRegion D N K k Y (tripleConj P)) B =
        conj (V' Y (restrictToRegion D N K k Y P) B)) :
    realFluctuationAt D N K k t β 𝔥 V' X z (tripleConj P) =
      conj (realFluctuationAt D N K k t β 𝔥 V' X z P) := by
  unfold realFluctuationAt
  refine fluctuationSiteTerm_conj_of_cutoff D N K k β (stepThreshold D t) R hRt (map_one _) X z
    (fun _ _ _ _ ↦ (map_zero _).symm) hJ hG hA h4 fun Z₀ hZ s hs ↦ ?_
  have h := D.localGaussian_tripleConj_of_mem_simpleDomain hLo hd hL hN β ho hB hk ha ha₁ ha₂
    hac haς hb₀ hb₁ h12 hY hb₁w haw hawc hR hP Z₀ hZ s
  rwa [show (fun q ↦ conj (s q)) = s from funext hs] at h

omit [Fintype ι] [LinearOrder ι] [NeZero D.L] in
/-- **The box-gauge bound from the normalizer's radii** (II-44-10, L38427–38433):
`0 ≤ b₀ ≤ α_N = a_N / max {1, 𝔬 L M B^{(cg)}}` and `a_N ≤ a_w` give
`𝔬 L M B^{(cg)} b₀ ≤ a_w`. -/
theorem boxGauge_mul_le_of_normalizerRadius {b₀ aw : ℝ} (ho : 0 ≤ D.boxRatio)
    (hB : 0 ≤ D.cubeGaugeBound) (hb₀0 : 0 ≤ b₀) (hb₀N : b₀ ≤ D.normalizerCurvatureRadius)
    (hNw : D.normalizerRadius ≤ aw) :
    D.boxRatio * D.L * D.M * D.cubeGaugeBound * b₀ ≤ aw := by
  have hm : 0 ≤ D.boxRatio * D.L * D.M * D.cubeGaugeBound := by positivity
  have hmax : 0 < max 1 (D.boxRatio * D.L * D.M * D.cubeGaugeBound) :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have hN0 : 0 ≤ D.normalizerRadius := by
    have h := hb₀0.trans hb₀N
    rw [normalizerCurvatureRadius, le_div_iff₀ hmax, zero_mul] at h
    exact h
  refine le_trans ?_ hNw
  calc D.boxRatio * D.L * D.M * D.cubeGaugeBound * b₀
      ≤ D.boxRatio * D.L * D.M * D.cubeGaugeBound * D.normalizerCurvatureRadius :=
        mul_le_mul_of_nonneg_left hb₀N hm
    _ ≤ max 1 (D.boxRatio * D.L * D.M * D.cubeGaugeBound) * D.normalizerCurvatureRadius :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hN0 hmax.le)
    _ = D.normalizerRadius := by rw [normalizerCurvatureRadius, mul_div_cancel₀ _ hmax.ne']

open scoped Matrix.Norms.L2Operator in
/-- **The fluctuation term of the real step is conjugation real on the normalizer's simple
domain, given the conjugation of its potentials on the tested ball** (II-53-23; II-44-10,
L38427–38433): `realFluctuationAt_tripleConj_of_mem_simpleDomain` at the construction's
`𝔬, B^{(cg)}`, with `0 ≤ b₀ ≤ α_N`, `b₁ ≤ a_N ≤ a_w ≤ min {1/8, c_av/(2L)}`, `b₀, b₁ ≤ a ≤ a_P°`,
`12 𝔐 ≤ 𝔬 L M` and `R₁ 𝔐 ≥ L²` (the constants of
`normalizerPointed_succ_tripleConj_of_normalizerRadius`). -/
theorem realFluctuationAt_tripleConj_of_normalizerRadius {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hLo : Odd D.L) (hd : Fintype.card ι = 3) (hL : 2 ≤ D.L) (hN : 3 ≤ N)
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
    {a b₀ b₁ c₀ aw : ℝ} (ho : 0 ≤ D.boxRatio) (hB : 0 ≤ D.cubeGaugeBound) {k : ℕ} (hk : k < K)
    (ha : 0 < a) (ha₁ : a ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (ha₂ : a ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hac : a ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haς : a ≤ pivotChartRadius (Fintype.card ι) D.L /
      (2 * plainAverageConstant (Fintype.card ι) D.L + 8 * Real.pi))
    (hb₀ : b₀ ≤ a) (hb₁ : b₁ ≤ a) (hb₀0 : 0 ≤ b₀) (hb₀N : b₀ ≤ D.normalizerCurvatureRadius)
    (hb₁N : b₁ ≤ D.normalizerRadius) (hNw : D.normalizerRadius ≤ aw) (haw : aw ≤ 1 / 8)
    (hawc : aw ≤ flatAveragingRadius (Fintype.card ι) D.L / (2 * D.L))
    (h12 : 12 * (D.𝔐 : ℝ) ≤ D.boxRatio * D.L * D.M) (hR : D.L ^ 2 ≤ D.L ^ D.r₁' * D.𝔐)
    {X : Region ι D.L N K D.M (k + 1)} {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D D.boxRatio D.cubeGaugeBound N K (k + 1)
      (LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X) b₀ b₁ c₀)
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)]
    [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] (t R : ℝ)
    (hRt : max 0 (stepThreshold D t) < R) (𝔥 : ShiftFamily ι (Fin 2) D N K k)
    (V' : (Y : Region ι D.L N K D.M k) → Triple ι (Fin 2) (BareSite ι D.L N K) →
      (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (z : ι → ZMod (towerSize D.L N (K - (k + 1))))
    (hJ : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k β Y B‖ < R →
      (∀ c, conj (B c) = B c) →
      jacobianPotential D N K k t β Y (restrictToRegion D N K k Y (tripleConj P)) B =
        conj (jacobianPotential D N K k t β Y (restrictToRegion D N K k Y P) B))
    (hG : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k β Y B‖ < R →
      (∀ c, conj (B c) = B c) →
      gaugePotential D N K k t β Y (restrictToRegion D N K k Y (tripleConj P)) B =
        conj (gaugePotential D N K k t β Y (restrictToRegion D N K k Y P) B))
    (hA : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k β Y B‖ < R →
      (∀ c, conj (B c) = B c) →
      actionPotentialAt D N K k t β 𝔥 Y (restrictToRegion D N K k Y (tripleConj P)) B =
        conj (actionPotentialAt D N K k t β 𝔥 Y (restrictToRegion D N K k Y P) B))
    (h4 : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k β Y B‖ < R →
      (∀ c, conj (B c) = B c) →
      V' Y (restrictToRegion D N K k Y (tripleConj P)) B =
        conj (V' Y (restrictToRegion D N K k Y P) B)) :
    realFluctuationAt D N K k t β 𝔥 V' X z (tripleConj P) =
      conj (realFluctuationAt D N K k t β 𝔥 V' X z P) :=
  D.realFluctuationAt_tripleConj_of_mem_simpleDomain hLo hd hL hN β ho hB hk ha ha₁ ha₂ hac haς
    hb₀ hb₁ h12 (D.boxGauge_mul_le_of_normalizerRadius ho hB hb₀0 hb₀N hNw) (hb₁N.trans hNw)
    haw hawc hR hP t R hRt 𝔥 V' z hJ hG hA h4


end ConstructionData

end LatticeGauge.LargeField
