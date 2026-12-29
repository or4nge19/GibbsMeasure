/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenCells
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenGlobalRpow
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberTracelessLeaf

/-!
# The Green function of the `1`-forms of a domain on the leaf's torus

The bounds of `G = (Δ_a↾Ω₀)⁻¹` of `MultiscaleDomainGreenBound`, `MultiscaleDomainGreenCells` and
`MultiscaleDomainGreenGlobalRpow` (T. Bałaban, CMP 99 (1985), 389, (3.42) entries 1–2 and (3.47)
entries 1–2, p. 397–398) read on the torus `(ℤ/2L^p)^ι` at the levels `k` with
`volumeFloor L y + k ≤ p`: the domains, the field and `Ω₀` are cast to the tower of depth `k` over
`(ℤ/2L^{p-k})^ι`, and the constants, chosen from `L` alone, are met by the letters of the order.

* `lt_dist_image_castSite_of_forall_not_mem`, `norm_plaquetteHolonomy_castLink_sub_one_le_of_mem`:
  the separation of `Ω₀` and (3.35) on its plaquettes read through the cast;
* `BalabanParameters.torusGuards_of_volumeFloor_add_le`: the size guards at those levels;
* `EventuallyChosenAt.of_three_le_of_le_pow_m₁'`: constants of `L ≥ 3`, met along the order;
* `exists_eventuallyChosenAt_norm_inv_torusHessianMatrixOn_add_le_of_volumeFloor` ((3.42) 1–2), its
  cells form and (3.47) 1–2 (`…_add_mulVec_le_of_volumeFloor`, `…_add_le_rpow_of_volumeFloor`).

The rows `Q` are those of the block-sum average `towerBlockSumAverage` of the tower of depth `k`
at the cast field, as in the bounds read.
-/

@[expose] public section

open Finset Matrix Filter
open scoped ComplexOrder

namespace LatticeGauge

open LargeField Multiscale

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- **The separation of a domain from a set reads through the cast** along `a = b`: if the sites
off `S` are farther than `ϱ` from `T`, the same holds for the cast sets. -/
theorem lt_dist_image_castSite_of_forall_not_mem {ι : Type*} [Fintype ι] [LinearOrder ι]
    {a b : ℕ} (h : a = b) {S T : Finset (ι → ZMod a)} {ϱ : ℝ}
    (hsep : ∀ x ∉ S, ∀ y ∈ T, ϱ <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod a))).dist x y :
        ℝ)) :
    ∀ x ∉ S.image (castSite ι a b), ∀ y ∈ T.image (castSite ι a b), ϱ <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod b))).dist x y :
        ℝ) := by
  subst h
  have he : castSite ι a a = id := funext (castSite_self a)
  simpa only [he, Finset.image_id] using hsep

/-- **(3.35) on the plaquettes of a domain reads through the cast** along `a = b`: if every
plaquette with all its links meeting `S` is within `ε ℓ(p)⁻²` of `1` for the domains `Ω`, the same
holds for the field read on `(ℤ/b)^ι`, the cast of `S` and the cast domains. -/
theorem norm_plaquetteHolonomy_castLink_sub_one_le_of_mem {ι A : Type*} [Fintype ι]
    [LinearOrder ι] [CStarAlgebra A] {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod a)) (S : Finset (ι → ZMod a))
    (U : LatticeLink (ι → ZMod a) ι → unitary A) {ε : ℝ}
    (hU : ∀ q ∈ (univ.filter fun q : LatticePlaquette (ι → ZMod a) ι ↦
        ∀ l ∈ pathLinks (Pi.single · 1) q.site (squareWord q),
          l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
      ‖((plaquetteHolonomy (Pi.single · 1) U q : unitary A) : A) - 1‖ ≤
        ε / layerScale L k Ω q.site ^ 2) :
    ∀ q ∈ (univ.filter fun q : LatticePlaquette (ι → ZMod b) ι ↦
        ∀ l ∈ pathLinks (Pi.single · 1) q.site (squareWord q),
          l.site ∈ S.image (castSite ι a b) ∨
            l.site + Pi.single l.dir 1 ∈ S.image (castSite ι a b)),
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ U (castLink b a l)) q : unitary A) : A) -
        1‖ ≤ ε / layerScale L k (fun j ↦ (Ω j).image (castSite ι a b)) q.site ^ 2 := by
  subst h
  have he : castSite ι a a = id := funext (castSite_self a)
  simpa only [castLink_self, he, Finset.image_id] using hU

/-- **The size guards of the domain Green bounds at the leaf's levels**: at a level `k` read by the
representation (`volumeFloor L y + k ≤ p`), with `m'₁ ≤ m'` and `m'₁ ≤ r'₁`, constants `ϱ₀`, `ν₀`
and a dimension `d` whose bound is at most `L^{m'₁}` are met by the base `N' = 2L^{p-k}` of the
tower of depth `k`, by a separation `ϱ ≥ L^{r'₁}`, and `α ≤ ε₁` when `L² α ≤ εᵥ ≤ ε₁`. -/
theorem BalabanParameters.torusGuards_of_volumeFloor_add_le (𝔭 : BalabanParameters) (d : ℕ)
    {L p k N' ν₀ : ℕ} {y ϱ ϱ₀ α εᵥ ε₁ : ℝ} (hL : 2 ≤ L) (hN' : towerSize L 2 (p - k) = N')
    (hfl : 𝔭.volumeFloor L y + k ≤ p) (hm : 𝔭.m₁' ≤ 𝔭.m') (hr : 𝔭.m₁' ≤ 𝔭.r₁')
    (hD : max (max ϱ₀ (ν₀ : ℝ))
      ((2 * ((2 * d + 3) * L + 1) + 2 * (8 * d + 6 + 1) + 4 : ℕ) : ℝ) ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ))
    (hϱ : (L : ℝ) ^ 𝔭.r₁' ≤ ϱ) (hα : 0 ≤ α) (hαε : (L : ℝ) ^ 2 * α ≤ εᵥ) (he : εᵥ ≤ ε₁) :
    2 * ((2 * d + 3) * L + 1) ≤ L * N' ∧ 2 * (8 * d + 6 + 1) ≤ N' ∧ ν₀ ≤ N' ∧
      4 * L ^ k ≤ towerSize L N' k ∧ ϱ₀ ≤ ϱ ∧ α ≤ ε₁ ∧
      towerSize L 2 p = towerSize L N' k := by
  subst hN'
  have hp := 𝔭.add_le_of_volumeFloor_add_le hfl
  have hkp : k ≤ p := by omega
  have hN : L ^ 𝔭.m₁' ≤ towerSize L 2 (p - k) := by
    rw [towerSize_eq]
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans
      (Nat.le_mul_of_pos_right _ (by norm_num))
  have hG : 2 * ((2 * d + 3) * L + 1) + 2 * (8 * d + 6 + 1) + 4 ≤ L ^ 𝔭.m₁' := by
    exact_mod_cast (le_max_right _ _).trans hD
  have hν : ν₀ ≤ L ^ 𝔭.m₁' := by
    exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hD
  have hϱ₀ : ϱ₀ ≤ ϱ := by
    refine ((le_max_left _ _).trans (le_max_left _ _)).trans (hD.trans ?_)
    rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ L)) hr).trans hϱ
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  refine ⟨?_, by omega, by omega, ?_, hϱ₀, ?_, (towerSize_towerSize_sub hkp).symm⟩
  · calc 2 * ((2 * d + 3) * L + 1) ≤ towerSize L 2 (p - k) := by omega
      _ ≤ L * towerSize L 2 (p - k) := Nat.le_mul_of_pos_left _ (by omega)
  · rw [towerSize_eq k]
    calc 4 * L ^ k = L ^ k * 4 := mul_comm _ _
      _ ≤ L ^ k * towerSize L 2 (p - k) := Nat.mul_le_mul_left _ (by omega)
  · exact (le_mul_of_one_le_left hα hL1).trans (hαε.trans he)

/-- **Constants chosen from `L ≥ 3` alone, at the letters chosen after them**: if for every
`L ≥ 3` there are a bound `D` and a smallness `e > 0` such that `R` holds at every parameter tuple
with `D ≤ L^{m'₁}`, `m'₁ ≤ m'`, `m'₁ ≤ r'₁` and class constant `εᵥ ≤ e`, then `R` holds far
enough along the order with the class constant (`EventuallyChosenAt.of_le_pow_m₁'` and
`EventuallyChosen.m₁'_le_r₁'`). -/
theorem EventuallyChosenAt.of_three_le_of_le_pow_m₁' {R : ℕ → BalabanParameters → ℝ → ℝ → Prop}
    (hR : ∀ L, 3 ≤ L → ∃ D e : ℝ, 0 < e ∧ ∀ (𝔭 : BalabanParameters) (εᵥ γ : ℝ),
      D ≤ ((L ^ 𝔭.m₁' : ℕ) : ℝ) → 𝔭.m₁' ≤ 𝔭.m' → 𝔭.m₁' ≤ 𝔭.r₁' → εᵥ ≤ e → R L 𝔭 εᵥ γ) :
    EventuallyChosenAt R := by
  have h3 : EventuallyChosenAt fun L _ _ _ ↦ 3 ≤ L := by
    refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦
      Eventually.of_forall fun _ ↦ ?_
    refine Eventually.of_forall fun _ ↦ ?_
    filter_upwards [eventually_ge_atTop 3] with L hL
    intro _
    iterate 16 refine Eventually.of_forall fun _ ↦ ?_
    exact hL
  refine ((EventuallyChosenAt.of_eventuallyChosen EventuallyChosen.m₁'_le_r₁').and
    (EventuallyChosenAt.of_le_pow_m₁' (B := fun L ↦ 3 ≤ L)
      (R := fun L 𝔭 εᵥ γ ↦ 𝔭.m₁' ≤ 𝔭.r₁' → R L 𝔭 εᵥ γ) h3 fun L hL ↦ ?_)).mono
    fun _ _ _ _ h ↦ h.2 h.1
  obtain ⟨D, e, he, H⟩ := hR L hL
  exact ⟨D, e, he, fun 𝔭 εᵥ γ hD hm he' hr ↦ H 𝔭 εᵥ γ hD hm hr he'⟩

section Domain

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

open scoped Matrix.Norms.L2Operator in
/-- **The first two inequalities of (3.42) on the leaf's torus**
(`exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le` at the leaf's levels): there
are `C, μ` chosen from `L` alone such that, far enough along the order with the class constant,
at a level `k` read by the representation (`volumeFloor L y + k ≤ p`), for a multiscale geometry `Ω`
of depth `k` of `(ℤ/2L^p)^ι` separated by `ϱ L^j`, `ϱ ≥ R₁ = L^{r'₁}`, a field `U` and a domain
`S ⊇ Ω 1` separated from `Ω 1` by `ϱ` whose plaquettes are within `α ℓ(p)⁻²` of `1`,
`L² α ≤ εᵥ`, the value and covariant gradient bounds of `G J` hold at the cast data `Ω'`, `U'`,
`S'` of the tower of depth `k` over `N' = 2L^{p-k}`, with the rows `Q` of that tower's average. -/
theorem exists_eventuallyChosenAt_norm_inv_torusHessianMatrixOn_add_le_of_volumeFloor
    [Nonempty ι] [Nonempty κ] {a : ℝ} (ha : 0 < a) :
    ∃ C μ : ℕ → ℝ, EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ 0 ≤ C L ∧ 0 < μ L ∧ ∀ [NeZero L],
      ∀ (p k N' : ℕ) [NeZero N'] (y : ℝ), towerSize L 2 (p - k) = N' →
      𝔭.volumeFloor L y + k ≤ p →
      ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L 2 p))) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ ν, ν ∈ o) →
      ∀ ϱ : ℝ, (L : ℝ) ^ 𝔭.r₁' ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun ν : ι ↦
          (Pi.single ν 1 : ι → ZMod (towerSize L 2 p)))).dist x y : ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L 2 p)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L 2 p)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun ν : ι ↦
        (Pi.single ν 1 : ι → ZMod (towerSize L 2 p)))).dist x y : ℝ)) →
      ∀ α : ℝ, 0 ≤ α → (L : ℝ) ^ 2 * α ≤ εᵥ →
      (∀ q ∈ (univ.filter fun q : LatticePlaquette (ι → ZMod (towerSize L 2 p)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) q.site (squareWord q),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U q : unitary A) : A) - 1‖ ≤
          α / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (ι → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite ι (towerSize L 2 p) (towerSize L N' k))
      let U' : LatticeLink (ι → ZMod (towerSize L N' k)) ι → unitary A :=
        fun l ↦ U (castLink (towerSize L N' k) (towerSize L 2 p) l)
      let S' : Finset (ι → ZMod (towerSize L N' k)) :=
        S.image (castSite ι (towerSize L 2 p) (towerSize L N' k))
      ∀ Q : Matrix (LevelBond S' L k Ω' × κ) (((ι → ZMod (towerSize L N' k)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r s ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b k) (levelBasis b (k - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U' (k - r.1.1.1.1))
            (⟨towerIndex L N' k (k - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨s.1.1, s.1.2⟩, s.2) :
              ℝ) : ℂ))) →
      ∀ c : ι → ZMod (towerSize L N' k), layerCorner L k Ω' c = c →
      ∀ J : BondOn S' κ → ℂ, (∀ i, J i ≠ 0 → layerCorner L k Ω' i.1.1.1 = c) →
      ∀ M₀ : ℝ, (∀ s, ‖euclideanField (Function.extend
          (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ) J 0) s‖ ≤ M₀) →
      ∀ (x : ι → ZMod (towerSize L N' k)) (ν : ι),
      ‖euclideanField (Function.extend
          (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ)
          (((torusHessianMatrixOn b τᵣ
              (univ.filter fun q : LatticePlaquette (ι → ZMod (towerSize L N' k)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) q.site (squareWord q),
                  l.site ∈ S' ∨ l.site + Pi.single l.dir 1 ∈ S') U' +
            (torusDiffMatrix (𝒰 U')).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N' k)) × κ // x.1 ∈ S'} → _) *
              multiscaleLandauProjection S' L k Ω' (𝒰 U')
                (cellKernelMatrix L k Ω' (fun c z ↦ gaugeAverageKernel L N' k F k Ω' U' c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U')).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S' L k Ω' × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ)
            (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ))⁻¹ *ᵥ
            J) 0) (x, ν)‖ ≤
        C L * M₀ * layerScale L k Ω' x ^ 2 *
          Real.exp (-(μ L / 4 * layerDist (SimpleGraph.addCayley (Set.range fun ν : ι ↦
            (Pi.single ν 1 : ι → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'
            (layerCorner L k Ω' x) c)) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (𝒰 U') *ᵥ fun s ↦ Function.extend
          (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ)
          (((torusHessianMatrixOn b τᵣ
              (univ.filter fun q : LatticePlaquette (ι → ZMod (towerSize L N' k)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) q.site (squareWord q),
                  l.site ∈ S' ∨ l.site + Pi.single l.dir 1 ∈ S') U' +
            (torusDiffMatrix (𝒰 U')).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N' k)) × κ // x.1 ∈ S'} → _) *
              multiscaleLandauProjection S' L k Ω' (𝒰 U')
                (cellKernelMatrix L k Ω' (fun c z ↦ gaugeAverageKernel L N' k F k Ω' U' c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U')).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S' L k Ω' × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ)
            (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ))⁻¹ *ᵥ
            J) 0 ((s.1, ν), s.2)) (x, μ')‖ ≤
        C L * M₀ * layerScale L k Ω' x *
          Real.exp (-(μ L / 4 * layerDist (SimpleGraph.addCayley (Set.range fun ν : ι ↦
            (Pi.single ν 1 : ι → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'
            (layerCorner L k Ω' x) c)) := by
  classical
  have H0 := fun (L : ℕ) (hL : 3 ≤ L) ↦
    haveI : NeZero L := ⟨by omega⟩
    exists_norm_euclideanField_extend_inv_torusHessianMatrixOn_add_le b τ htr hb (ι := ι)
      (κ := κ) hL ha
  choose! C μ hC hμ ϱ₀ ε₁ ν₀ hε₁ H using H0
  refine ⟨C, μ, EventuallyChosenAt.of_three_le_of_le_pow_m₁' fun L hL ↦
    ⟨max (max (ϱ₀ L) (ν₀ L : ℝ)) ((2 * ((2 * Fintype.card ι + 3) * L + 1) +
      2 * (8 * Fintype.card ι + 6 + 1) + 4 : ℕ) : ℝ), ε₁ L, hε₁ L hL,
      fun 𝔭 εᵥ _ hD hm hr he ↦ ⟨hC L hL, hμ L hL, ?_⟩⟩⟩
  intro _ p k N' _ y hN' hfl Ω o hgeom ho ho' ϱ hϱ hsep F hF U S hS hsepS α hα hαε hU Ω' U' S'
    Q hQ
  obtain ⟨g1, g2, g3, g4, g5, g6, hT⟩ := 𝔭.torusGuards_of_volumeFloor_add_le (Fintype.card ι)
    (by omega) hN' hfl hm hr hD hϱ hα hαε he
  exact H L hL N' k g1 g2 g3 k Ω' o le_rfl (hgeom.image_castSite hT) g4 ho ho' ϱ g5
    (lt_dist_image_castSite_of_lt_dist hT hsep) F hF U' S' (image_subset_image hS)
    (lt_dist_image_castSite_of_forall_not_mem hT hsepS)
    (norm_plaquetteHolonomy_castLink_sub_one_le_of_mem hT L k Ω S U (ε := ε₁ L)
      fun q hq ↦ (hU q hq).trans (div_le_div_of_nonneg_right g6 (sq_nonneg _))) Q hQ

open scoped Matrix.Norms.L2Operator in
/-- **The Green function of the `1`-forms of `Ω₀` between cell-weighted sup norms on the leaf's
torus** (`exists_norm_extend_inv_torusHessianMatrixOn_add_mulVec_le_of_cells` at the leaf's
levels, with the hypotheses of
`exists_eventuallyChosenAt_norm_inv_torusHessianMatrixOn_add_le_of_volumeFloor`): for every
`p₁` there are `C, rmax` chosen from `L` alone such that, far enough along the order with the class
constant, `‖f(z, ν)‖ ≤ B ℓ(z)^t e^{-r₁ D(r(z), c)}` gives
`‖(T f)(x, ν)‖ ≤ C B ℓ(x)^{t+2} e^{-r₀ D(r(x), c)}` for `|t| ≤ p₁`, `0 ≤ r₀ ≤ min rmax r₁`, at the
cast data of the tower of depth `k` over `N' = 2L^{p-k}`. -/
theorem exists_eventuallyChosenAt_norm_inv_torusHessianMatrixOn_add_mulVec_le_of_volumeFloor
    [Nonempty ι] [Nonempty κ] {a : ℝ} (ha : 0 < a) (p₁ : ℕ) :
    ∃ C rmax : ℕ → ℝ, EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ 0 ≤ C L ∧ 0 < rmax L ∧ ∀ [NeZero L],
      ∀ (p k N' : ℕ) [NeZero N'] (y : ℝ), towerSize L 2 (p - k) = N' →
      𝔭.volumeFloor L y + k ≤ p →
      ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L 2 p))) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ ν, ν ∈ o) →
      ∀ ϱ : ℝ, (L : ℝ) ^ 𝔭.r₁' ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun ν : ι ↦
          (Pi.single ν 1 : ι → ZMod (towerSize L 2 p)))).dist x y : ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L 2 p)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L 2 p)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun ν : ι ↦
        (Pi.single ν 1 : ι → ZMod (towerSize L 2 p)))).dist x y : ℝ)) →
      ∀ α : ℝ, 0 ≤ α → (L : ℝ) ^ 2 * α ≤ εᵥ →
      (∀ q ∈ (univ.filter fun q : LatticePlaquette (ι → ZMod (towerSize L 2 p)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) q.site (squareWord q),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U q : unitary A) : A) - 1‖ ≤
          α / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (ι → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite ι (towerSize L 2 p) (towerSize L N' k))
      let U' : LatticeLink (ι → ZMod (towerSize L N' k)) ι → unitary A :=
        fun l ↦ U (castLink (towerSize L N' k) (towerSize L 2 p) l)
      let S' : Finset (ι → ZMod (towerSize L N' k)) :=
        S.image (castSite ι (towerSize L 2 p) (towerSize L N' k))
      ∀ Q : Matrix (LevelBond S' L k Ω' × κ) (((ι → ZMod (towerSize L N' k)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r s ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b k) (levelBasis b (k - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U' (k - r.1.1.1.1))
            (⟨towerIndex L N' k (k - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨s.1.1, s.1.2⟩, s.2) :
              ℝ) : ℂ))) →
      ∀ t : ℤ, |t| ≤ p₁ → ∀ r₀ : ℝ, 0 ≤ r₀ → r₀ ≤ rmax L →
      ∀ c : ι → ZMod (towerSize L N' k),
      ∀ T : Matrix (BondOn S' κ) (BondOn S' κ) ℂ, T = ((torusHessianMatrixOn b τᵣ
              (univ.filter fun q : LatticePlaquette (ι → ZMod (towerSize L N' k)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) q.site (squareWord q),
                  l.site ∈ S' ∨ l.site + Pi.single l.dir 1 ∈ S') U' +
            (torusDiffMatrix (𝒰 U')).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N' k)) × κ // x.1 ∈ S'} → _) *
              multiscaleLandauProjection S' L k Ω' (𝒰 U')
                (cellKernelMatrix L k Ω' (fun c z ↦ gaugeAverageKernel L N' k F k Ω' U' c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U')).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S' L k Ω' × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ)
            (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ))⁻¹ →
      ∀ (f : BondOn S' κ → ℂ) (B r₁ : ℝ), r₀ ≤ r₁ →
      (∀ (z : ι → ZMod (towerSize L N' k)) (ν : ι), ‖euclideanField (Function.extend
        (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ) f 0) (z, ν)‖ ≤
          B * layerScale L k Ω' z ^ t *
            Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun ν : ι ↦
              (Pi.single ν 1 : ι → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'
              (layerCorner L k Ω' z) c))) →
      ∀ (x : ι → ZMod (towerSize L N' k)) (ν : ι), ‖euclideanField (Function.extend
        (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ) (T *ᵥ f) 0)
          (x, ν)‖ ≤
        C L * B * layerScale L k Ω' x ^ (t + 2) *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun ν : ι ↦
              (Pi.single ν 1 : ι → ZMod (towerSize L N' k)))) (L : ℝ) k Ω'
              (layerCorner L k Ω' x) c)) := by
  classical
  have H0 := fun (L : ℕ) (hL : 3 ≤ L) ↦
    haveI : NeZero L := ⟨by omega⟩
    exists_norm_extend_inv_torusHessianMatrixOn_add_mulVec_le_of_cells b τ htr hb (ι := ι)
      (κ := κ) hL ha p₁
  choose! C rmax hC hr₀ ϱ₀ ε₁ ν₀ hε₁ H using H0
  refine ⟨C, rmax, EventuallyChosenAt.of_three_le_of_le_pow_m₁' fun L hL ↦
    ⟨max (max (ϱ₀ L) (ν₀ L : ℝ)) ((2 * ((2 * Fintype.card ι + 3) * L + 1) +
      2 * (8 * Fintype.card ι + 6 + 1) + 4 : ℕ) : ℝ), ε₁ L, hε₁ L hL,
      fun 𝔭 εᵥ _ hD hm hr he ↦ ⟨hC L hL, hr₀ L hL, ?_⟩⟩⟩
  intro _ p k N' _ y hN' hfl Ω o hgeom ho ho' ϱ hϱ hsep F hF U S hS hsepS α hα hαε hU Ω' U' S'
    Q hQ
  obtain ⟨g1, g2, g3, g4, g5, g6, hT⟩ := 𝔭.torusGuards_of_volumeFloor_add_le (Fintype.card ι)
    (by omega) hN' hfl hm hr hD hϱ hα hαε he
  exact H L hL N' k g1 g2 g3 k Ω' o le_rfl (hgeom.image_castSite hT) g4 ho ho' ϱ g5
    (lt_dist_image_castSite_of_lt_dist hT hsep) F hF U' S' (image_subset_image hS)
    (lt_dist_image_castSite_of_forall_not_mem hT hsepS)
    (norm_plaquetteHolonomy_castLink_sub_one_le_of_mem hT L k Ω S U (ε := ε₁ L)
      fun q hq ↦ (hU q hq).trans (div_le_div_of_nonneg_right g6 (sq_nonneg _))) Q hQ

open scoped Matrix.Norms.L2Operator in
/-- **The first two inequalities of (3.47) on the leaf's torus, for `γ` in a compact set**
(`exists_norm_extend_inv_torusHessianMatrixOn_add_le_rpow` at the leaf's levels, with the
hypotheses of
`exists_eventuallyChosenAt_norm_inv_torusHessianMatrixOn_add_le_of_volumeFloor`): for every
`γ₁` there are `B₀, B₁` chosen from `L` alone such that, far enough along the order with the class
constant, for `|γ| ≤ γ₁`, `‖λ(x, ν)‖ ≤ F₀ ℓ(x)^γ` gives `‖(G λ)(x, ν)‖ ≤ B₀ F₀ ℓ(x)^{2+γ}` and
`‖(∇_U (G λ)_ν)(x, μ')‖ ≤ B₁ F₀ ℓ(x)^{1+γ}` at the cast data of the tower of depth `k` over
`N' = 2L^{p-k}`. -/
theorem exists_eventuallyChosenAt_norm_inv_torusHessianMatrixOn_add_le_rpow_of_volumeFloor
    [Nonempty ι] [Nonempty κ] {a : ℝ} (ha : 0 < a) (γ₁ : ℝ) :
    ∃ B₀ B₁ : ℕ → ℝ, EventuallyChosenAt fun L 𝔭 εᵥ _ ↦ 0 ≤ B₀ L ∧ 0 ≤ B₁ L ∧ ∀ [NeZero L],
      ∀ (p k N' : ℕ) [NeZero N'] (y : ℝ), towerSize L 2 (p - k) = N' →
      𝔭.volumeFloor L y + k ≤ p →
      ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L 2 p))) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ ν, ν ∈ o) →
      ∀ ϱ : ℝ, (L : ℝ) ^ 𝔭.r₁' ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun ν : ι ↦
          (Pi.single ν 1 : ι → ZMod (towerSize L 2 p)))).dist x y : ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L 2 p)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L 2 p)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun ν : ι ↦
        (Pi.single ν 1 : ι → ZMod (towerSize L 2 p)))).dist x y : ℝ)) →
      ∀ α : ℝ, 0 ≤ α → (L : ℝ) ^ 2 * α ≤ εᵥ →
      (∀ q ∈ (univ.filter fun q : LatticePlaquette (ι → ZMod (towerSize L 2 p)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) q.site (squareWord q),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U q : unitary A) : A) - 1‖ ≤
          α / layerScale L k Ω q.site ^ 2) →
      let Ω' : ℕ → Finset (ι → ZMod (towerSize L N' k)) :=
        fun j ↦ (Ω j).image (castSite ι (towerSize L 2 p) (towerSize L N' k))
      let U' : LatticeLink (ι → ZMod (towerSize L N' k)) ι → unitary A :=
        fun l ↦ U (castLink (towerSize L N' k) (towerSize L 2 p) l)
      let S' : Finset (ι → ZMod (towerSize L N' k)) :=
        S.image (castSite ι (towerSize L 2 p) (towerSize L N' k))
      ∀ Q : Matrix (LevelBond S' L k Ω' × κ) (((ι → ZMod (towerSize L N' k)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r s ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b k) (levelBasis b (k - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U' (k - r.1.1.1.1))
            (⟨towerIndex L N' k (k - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨s.1.1, s.1.2⟩, s.2) :
              ℝ) : ℂ))) →
      ∀ γ : ℝ, |γ| ≤ γ₁ → ∀ (J : BondOn S' κ → ℂ) (F₀ : ℝ), 0 ≤ F₀ →
      (∀ (x : ι → ZMod (towerSize L N' k)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ) J 0) (x, ν)‖ ≤
        F₀ * layerScale L k Ω' x ^ γ) →
      ∀ (x : ι → ZMod (towerSize L N' k)) (ν : ι),
      ‖euclideanField (Function.extend
          (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ)
          (((torusHessianMatrixOn b τᵣ
              (univ.filter fun q : LatticePlaquette (ι → ZMod (towerSize L N' k)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) q.site (squareWord q),
                  l.site ∈ S' ∨ l.site + Pi.single l.dir 1 ∈ S') U' +
            (torusDiffMatrix (𝒰 U')).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N' k)) × κ // x.1 ∈ S'} → _) *
              multiscaleLandauProjection S' L k Ω' (𝒰 U')
                (cellKernelMatrix L k Ω' (fun c z ↦ gaugeAverageKernel L N' k F k Ω' U' c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U')).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S' L k Ω' × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ)
            (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ))⁻¹ *ᵥ
            J) 0) (x, ν)‖ ≤
        B₀ L * F₀ * layerScale L k Ω' x ^ (2 + γ) ∧
      ∀ μ' : ι, ‖euclideanField (torusDiffMatrix (𝒰 U') *ᵥ fun s ↦ Function.extend
          (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ)
          (((torusHessianMatrixOn b τᵣ
              (univ.filter fun q : LatticePlaquette (ι → ZMod (towerSize L N' k)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) q.site (squareWord q),
                  l.site ∈ S' ∨ l.site + Pi.single l.dir 1 ∈ S') U' +
            (torusDiffMatrix (𝒰 U')).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N' k)) × κ // x.1 ∈ S'} → _) *
              multiscaleLandauProjection S' L k Ω' (𝒰 U')
                (cellKernelMatrix L k Ω' (fun c z ↦ gaugeAverageKernel L N' k F k Ω' U' c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U')).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S' L k Ω' × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ)
            (Subtype.val : BondOn S' κ → ((ι → ZMod (towerSize L N' k)) × ι) × κ))⁻¹ *ᵥ
            J) 0 ((s.1, ν), s.2)) (x, μ')‖ ≤
        B₁ L * F₀ * layerScale L k Ω' x ^ (1 + γ) := by
  classical
  have H0 := fun (L : ℕ) (hL : 3 ≤ L) ↦
    haveI : NeZero L := ⟨by omega⟩
    exists_norm_extend_inv_torusHessianMatrixOn_add_le_rpow b τ htr hb (ι := ι)
      (κ := κ) hL ha γ₁
  choose! B₀ B₁ ϱ₀ ε₁ ν₀ hB₀ hB₁ hε₁ H using H0
  refine ⟨B₀, B₁, EventuallyChosenAt.of_three_le_of_le_pow_m₁' fun L hL ↦
    ⟨max (max (ϱ₀ L) (ν₀ L : ℝ)) ((2 * ((2 * Fintype.card ι + 3) * L + 1) +
      2 * (8 * Fintype.card ι + 6 + 1) + 4 : ℕ) : ℝ), ε₁ L, hε₁ L hL,
      fun 𝔭 εᵥ _ hD hm hr he ↦ ⟨hB₀ L hL, hB₁ L hL, ?_⟩⟩⟩
  intro _ p k N' _ y hN' hfl Ω o hgeom ho ho' ϱ hϱ hsep F hF U S hS hsepS α hα hαε hU Ω' U' S'
    Q hQ
  obtain ⟨g1, g2, g3, g4, g5, g6, hT⟩ := 𝔭.torusGuards_of_volumeFloor_add_le (Fintype.card ι)
    (by omega) hN' hfl hm hr hD hϱ hα hαε he
  exact H L hL N' k g1 g2 g3 k Ω' o le_rfl (hgeom.image_castSite hT) g4 ho ho' ϱ g5
    (lt_dist_image_castSite_of_lt_dist hT hsep) F hF U' S' (image_subset_image hS)
    (lt_dist_image_castSite_of_forall_not_mem hT hsepS)
    (norm_plaquetteHolonomy_castLink_sub_one_le_of_mem hT L k Ω S U (ε := ε₁ L)
      fun q hq ↦ (hU q hq).trans (div_le_div_of_nonneg_right g6 (sq_nonneg _))) Q hQ

end Domain

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.lt_dist_image_castSite_of_forall_not_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.lt_dist_image_castSite_of_forall_not_mem

/-- info:
'LatticeGauge.norm_plaquetteHolonomy_castLink_sub_one_le_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_plaquetteHolonomy_castLink_sub_one_le_of_mem

/-- info:
'LatticeGauge.BalabanParameters.torusGuards_of_volumeFloor_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.BalabanParameters.torusGuards_of_volumeFloor_add_le

/-- info:
'LatticeGauge.EventuallyChosenAt.of_three_le_of_le_pow_m₁''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.EventuallyChosenAt.of_three_le_of_le_pow_m₁'

/-- info:
'LatticeGauge.exists_eventuallyChosenAt_norm_inv_torusHessianMatrixOn_add_le_of_volumeFloor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_eventuallyChosenAt_norm_inv_torusHessianMatrixOn_add_le_of_volumeFloor

/-- info:
'LatticeGauge.exists_eventuallyChosenAt_norm_inv_torusHessianMatrixOn_add_mulVec_le_of_volumeFloor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_eventuallyChosenAt_norm_inv_torusHessianMatrixOn_add_mulVec_le_of_volumeFloor

/-- info:
'LatticeGauge.exists_eventuallyChosenAt_norm_inv_torusHessianMatrixOn_add_le_rpow_of_volumeFloor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_eventuallyChosenAt_norm_inv_torusHessianMatrixOn_add_le_rpow_of_volumeFloor
