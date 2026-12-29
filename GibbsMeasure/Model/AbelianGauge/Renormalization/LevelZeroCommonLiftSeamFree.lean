/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCommonLiftShift
public import GibbsMeasure.Model.ChamberDirac.LevelZeroCoverCovariance
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FermionCoverLevelZeroProducts
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverChainImage

/-!
# The seam gauge and the seam-free rows of the level-zero comparison

Two pieces of QED3.tex 31a47c5, proof of thm:rgcov-step-comparison at `k = 0` (l.13195: "first
compare a connection pair with its global pullback"; l.13258–13274: the supported-row lemma
identifies `H_0`, `Γ_0` at the rows used by the fields, "the diagonal multiplier vanishes outside
`U_i`"), on two level-zero tori `(ℤ/N_i)³`, `N_i = M K_i`, with a set `B` of covering sites on which
the reduction is injective and which contains the sites over the cubes within one of `Ỹ`.

* `OddCover.cubeIndex_latticeProj`, `OddCover.latticeCoarse_mem_of_injOn_of_cubeIndex_mem`: a
  site of a set `S` with injective reduction, containing the sites over `Ỹ`, whose cube reduces
  into the reduction of `Ỹ` lies over `Ỹ`.
* `seamPotential`, `seam_equivCubicalCell_eq_gradient_seamPotential`,
  `circleExp_mul_seamPotential`: the seam `A_χ = seam α` is the gradient of
  `Λ(y) = ∑_ν α_ν ⌊ỹ_ν / N⌋` (the lift `ỹ` in a set `R` on which the reduction is injective) on
  the links with both end points in `R`, and at the antiperiodic character `α = π / q`,
  `e^{i q Λ(pr w)}` is the antiperiodic sign of `w ∈ R`.
* `AffineSignedPerm.levelZeroCovariance_latticeProj_eq_of_cover`: the entries of `Γ_0` at two
  covering spinors over a covering polymer agree on the two tori
  (`submatrix_levelZeroCovariance_coverSpinor_eq_of_cover`, tori written `N_i` with `M K_i = N_i`).
* `OddCover.prod_levelZeroCubes_latticeProj_eq`, `OddCover.levelZeroDiagonal_latticeProj_eq`,
  `OddCover.levelZeroDiagonal_mul_levelZeroCovariance_latticeProj_eq`: the entries of `H_0` and of
  `H_0 Γ_0` at the reductions of two sites of `B` agree on the two tori, for parameters vanishing
  off the reductions of `P` and agreeing along the lift (`prod_levelZeroCubes_torusReduce`; the
  entries over a cube outside `P` vanish on both tori).

NARROWER THAN THE PRINT: the level-zero step only. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix AffineSignedPerm

namespace AbelianGauge

open Extraction

namespace OddCover

/-! ### Covering sites over a polymer -/

/-- **Two covering sites closer than `N` in every coordinate with equal reductions are equal.** -/
theorem eq_of_latticeProj_eq_of_abs_sub_lt {N : ℕ} {z z' : Fin 3 → ℤ}
    (h : ∀ μ, |z μ - z' μ| < N) (he : latticeProj N z = latticeProj N z') : z = z' := by
  funext μ
  have h1 : ((z μ : ℤ) : ZMod N) = ((z' μ : ℤ) : ZMod N) := congrFun he μ
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have h0 := Int.eq_zero_of_abs_lt_dvd ⟨k, hk⟩ (by rw [abs_sub_comm]; exact h μ)
  linarith

/-- **A set of covering sites of coordinate spread below `N` reduces injectively.** -/
theorem injOn_latticeProj_of_abs_sub_lt {N : ℕ} {S : Set (Fin 3 → ℤ)}
    (h : ∀ z ∈ S, ∀ z' ∈ S, ∀ μ, |z μ - z' μ| < N) : Set.InjOn (latticeProj N) S :=
  fun z hz z' hz' he ↦ eq_of_latticeProj_eq_of_abs_sub_lt (h z hz z' hz') he

/-- **The cube of a reduced covering site is the reduction of its cube.** -/
theorem cubeIndex_latticeProj {M K N : ℕ} [NeZero M] [NeZero K] (hN : M * K = N)
    (z : Fin 3 → ℤ) : cubeIndex M K (latticeProj N z) = latticeProj K (latticeCoarse M z) := by
  subst hN
  exact torusCoarse_latticeProj z

/-- **Membership in a reduced set passes to a divisor side.** -/
theorem latticeProj_mem_image_of_dvd {K₁ K₂ : ℕ} (h : K₁ ∣ K₂) {P : Finset (Fin 3 → ℤ)}
    {y : Fin 3 → ℤ} (hy : latticeProj K₂ y ∈ P.image (latticeProj K₂)) :
    latticeProj K₁ y ∈ P.image (latticeProj K₁) := by
  obtain ⟨p, hp, hpy⟩ := mem_image.1 hy
  refine mem_image.2 ⟨p, hp, ?_⟩
  rw [← torusReduce_latticeProj h, hpy, torusReduce_latticeProj h]

/-- PREMISES, said first: the reduction to `(ℤ/n)³`, `n = s_c K`, is injective on a set `S` of
sites that contains `z` and the sites over the cubes of `Ỹ`.
**Common-lift separation of the cubes** (QED3.tex 31a47c5 l.13206–13210, "Their membership
indicators agree by common-lift separation"): if the cube of the reduction of `z` is the reduction
of a cube of `Ỹ`, the cube of `z` is in `Ỹ`. -/
theorem latticeCoarse_mem_of_injOn_of_cubeIndex_mem {n sc K : ℕ} [NeZero n] [NeZero sc]
    [NeZero K] (hN : sc * K = n) {Yt : Finset (Fin 3 → ℤ)} {S : Set (Fin 3 → ℤ)}
    (hS : Set.InjOn (latticeProj n) S) (hYS : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ S)
    {z : Fin 3 → ℤ} (hz : z ∈ S)
    (h : cubeIndex sc K (latticeProj n z) ∈ Yt.image (latticeProj K)) :
    latticeCoarse sc z ∈ Yt := by
  obtain ⟨y, hy, hyz⟩ := mem_image.1 h
  obtain ⟨z₀, hz₀, hz₀z⟩ := exists_latticeCoarse_eq_of_cubeIndex hN hyz.symm
  rw [← hS (hYS z₀ (by rw [hz₀]; exact hy)) hz hz₀z, hz₀]
  exact hy

end OddCover

open OddCover

/-! ### The seam as a gradient on a set of covering sites -/

/-- **The seam potential along a section of the reduction** (QED3.tex 31a47c5 l.6428–6431: the
character of the torus is carried by the seam connection `A_χ = seam α`): the real potential
`Λ(y) = ∑_ν α_ν ⌊ỹ_ν / N⌋` at the lift `ỹ = invFunOn` of `y` into a set `R` of covering sites (any
point off the reduction of `R`). On the links with both end points in `R` its gradient is the seam
(`seam_equivCubicalCell_eq_gradient_seamPotential`). -/
def seamPotential (N : ℕ) (R : Set (Fin 3 → ℤ)) (α : Set.powersetCard (Fin 3) 1 → ℝ)
    (y : Fin 3 → ZMod N) : ℝ :=
  ∑ ν, α (Set.powersetCard.ofSingleton ν) *
    ((Function.invFunOn (latticeProj N) R y ν / (N : ℤ) : ℤ) : ℝ)

/-- **On the links with both end points in `R` the seam is the gradient of the seam potential**
(`seam_linkEquiv_latticeProj_eq_sub`; the lifts of the two end points are the end points, the
reduction being injective on `R`). -/
theorem seam_equivCubicalCell_eq_gradient_seamPotential {N : ℕ} [NeZero N]
    {R : Set (Fin 3 → ℤ)} (hR : Set.InjOn (latticeProj N) R)
    (α : Set.powersetCard (Fin 3) 1 → ℝ) {z : Fin 3 → ℤ} (hz : z ∈ R) (μ : Fin 3)
    (hzμ : z + Pi.single μ 1 ∈ R) :
    CubicalCochain.seam (n := fun _ ↦ N) α (LatticeLink.equivCubicalCell ⟨latticeProj N z, μ⟩) =
      gradient (Pi.single · 1) (seamPotential N R α) ⟨latticeProj N z, μ⟩ := by
  have he : (⟨latticeProj N z, μ⟩ : LatticeLink (Fin 3 → ZMod N) (Fin 3)).target
      (Pi.single · 1) = latticeProj N (z + Pi.single μ 1) := by
    rw [latticeProj_add, latticeProj_single]
    rfl
  rw [LatticeLink.equivCubicalCell_apply]
  dsimp only
  rw [seam_linkEquiv_latticeProj_eq_sub, gradient_apply, he]
  simp only [seamPotential]
  rw [hR.leftInvOn_invFunOn hzμ, hR.leftInvOn_invFunOn hz]

/-- **At the antiperiodic character the gauge phase of the seam potential is the antiperiodic
sign** (QED3.tex 31a47c5 l.947–948): at `α = π / q`, `q ≠ 0`, for `w ∈ R`,
`e^{i q Λ(pr w)} = (-1)^{∑_μ ⌊w_μ / N⌋}` (`latticeFermionSign`). -/
theorem circleExp_mul_seamPotential {N : ℕ} {R : Set (Fin 3 → ℤ)}
    (hR : Set.InjOn (latticeProj N) R) {q : ℝ} (hq : q ≠ 0) {w : Fin 3 → ℤ} (hw : w ∈ R) :
    (Circle.exp (q * seamPotential N R (fun _ ↦ Real.pi / q) (latticeProj N w)) : ℂ) =
      latticeFermionSign N w := by
  have hq' : q * (Real.pi / q) = Real.pi := by field_simp
  have hΛ : q * seamPotential N R (fun _ ↦ Real.pi / q) (latticeProj N w) =
      Real.pi * ((∑ μ, w μ / (N : ℤ) : ℤ) : ℝ) := by
    simp only [seamPotential]
    rw [hR.leftInvOn_invFunOn hw, ← Finset.mul_sum, Int.cast_sum, ← mul_assoc, hq']
  rw [hΛ, Circle.coe_exp, latticeFermionSign]
  have hx : ((Real.pi * ((∑ μ, w μ / (N : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I =
      ((∑ μ, w μ / (N : ℤ) : ℤ) : ℂ) * (Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hx, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rcases Int.even_or_odd (∑ μ, w μ / (N : ℤ)) with h | h
  · rw [h.neg_one_zpow, Int.negOnePow_even _ h]
    simp
  · rw [h.neg_one_zpow, Int.negOnePow_odd _ h]
    simp

end AbelianGauge

namespace AffineSignedPerm

open AbelianGauge.OddCover

/-! ### The covariance at two covering spinors -/

/-- **A covering site over a covering polymer is the site of a covering spinor**: its cube lies in
`X`, its offset in the cube is its residue. -/
theorem exists_coverSpinor_eq {sc : ℕ} [NeZero sc] {s : Type*} {X : Finset (Fin 3 → ℤ)}
    {z : Fin 3 → ℤ} (hz : latticeCoarse sc z ∈ X) (g : SignedPerm (Fin 3)) (b : s) :
    ∃ u : CoverSpinor X sc s, ∀ K, coverSpinor sc K u = ((latticeProj (sc * K) z, g), b) := by
  have hs : (0 : ℤ) < sc := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne sc)
  have hr : ∀ ν, (z ν % sc).toNat < sc := fun ν ↦ by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg (Int.emod_nonneg _ hs.ne')]
    exact Int.emod_lt_of_pos _ hs
  refine ⟨(⟨latticeCoarse sc z, hz⟩, fun ν ↦ ⟨(z ν % sc).toNat, hr ν⟩, g, b), fun K ↦ ?_⟩
  refine Prod.ext (Prod.ext (funext fun ν ↦ ?_) rfl) rfl
  simp only [coverSpinor, coverSpinorSite, latticeCoarse, ZMod.torusCast_apply, latticeProj]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hs.ne'), Int.mul_ediv_add_emod]

/-- **The entries of `Γ_0` at two covering spinors over a covering polymer agree on two tori**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13258–13266 and l.13271–13274 at zero):
the entrywise form of `submatrix_levelZeroCovariance_coverSpinor_eq_of_cover` at the reductions of
two covering sites over `X`, on tori of sides `N_i` with `s_c K_i = N_i`. -/
theorem levelZeroCovariance_latticeProj_eq_of_cover {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {ℓ sc K₁ K₂ N₁ N₂ : ℕ} [NeZero ℓ]
    [NeZero sc] [NeZero K₁] [NeZero K₂] [NeZero N₁] [NeZero N₂] (hNK₁ : sc * K₁ = N₁)
    (hNK₂ : sc * K₂ = N₂) (hL : Odd ℓ) (hdvd : ℓ ∣ sc) (hodd : Odd (sc / ℓ)) (hsc : 4 * ℓ < sc)
    (hN3₁ : 3 * sc + ℓ ≤ N₁) (hN3₂ : 3 * sc + ℓ ≤ N₂) {B₁ B₂ : Type*} [DecidableEq B₁]
    [DecidableEq B₂] {β₁ : (Fin 3 → ZMod N₁) → B₁} {β₂ : (Fin 3 → ZMod N₂) → B₂}
    (hβ₁ : IsTorusBlocks ℓ β₁) (hβ₂ : IsTorusBlocks ℓ β₂) (M : ℝ) (Γ : Matrix s s ℂ)
    (bL q : ℝ) {X : Finset (Fin 3 → ℤ)} (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    {C₁ : CubicalCell (Fin 3 → ZMod N₁) (Fin 3) 1 → ℂ}
    {C₂ : CubicalCell (Fin 3 → ZMod N₂) (Fin 3) 1 → ℂ}
    (hC : ∀ z : Fin 3 → ℤ, (∃ c ∈ X, ∀ μ, |latticeCoarse sc z μ - c μ| ≤ 1) → ∀ μ,
      C₁ (linkEquiv (latticeProj N₁ z, μ)) = C₂ (linkEquiv (latticeProj N₂ z, μ)))
    {t₁ : (Fin 3 → ZMod K₁) → ℂ} {t₂ : (Fin 3 → ZMod K₂) → ℂ}
    (ht₁ : ∀ a, a ∉ X.image (latticeProj K₁) → t₁ a = 0)
    (ht₂ : ∀ a, a ∉ X.image (latticeProj K₂) → t₂ a = 0)
    (ht : ∀ c ∈ X, t₁ (latticeProj K₁ c) = t₂ (latticeProj K₂ c)) {z z' : Fin 3 → ℤ}
    (hz : latticeCoarse sc z ∈ X) (hz' : latticeCoarse sc z' ∈ X) (g g' : SignedPerm (Fin 3))
    (b b' : s) :
    levelZeroCovariance γ w ρ (ZMod.torusCast N₁) β₁ ℓ M Γ bL sc (expLinkC q C₁)
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast N₁) ℓ 1 ZMod.torusLift) C₁) cubeNeighbours
        t₁ ((latticeProj N₁ z, g), b) ((latticeProj N₁ z', g'), b') =
      levelZeroCovariance γ w ρ (ZMod.torusCast N₂) β₂ ℓ M Γ bL sc (expLinkC q C₂)
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast N₂) ℓ 1 ZMod.torusLift) C₂) cubeNeighbours
        t₂ ((latticeProj N₂ z, g), b) ((latticeProj N₂ z', g'), b') := by
  subst hNK₁ hNK₂
  have key := submatrix_levelZeroCovariance_coverSpinor_eq_of_cover γ w ρ hL hdvd hodd hsc hN3₁
    hN3₂ hβ₁ hβ₂ M Γ bL q hX₁ hX₂ (fun z hz μ ↦ hC z hz μ) ht₁ ht₂ ht
  obtain ⟨u, hu⟩ := exists_coverSpinor_eq (s := s) hz g b
  obtain ⟨u', hu'⟩ := exists_coverSpinor_eq (s := s) hz' g' b'
  have h := congrFun (congrFun key u) u'
  simp only [submatrix_apply] at h
  rwa [hu K₁, hu K₂, hu' K₁, hu' K₂] at h

end AffineSignedPerm

namespace AbelianGauge.OddCover

open Extraction

/-! ### `H_0` and `H_0 Γ_0` at two reductions of sites of `B` -/

/-- **The products of `H_0` at the reductions of a covering site over `P` agree on two tori**
(QED3.tex 31a47c5 l.13050–13051 and l.13271–13274 at `k = 0`): for parameters `t_i` vanishing off
the reductions of `P` and agreeing along the lift, with the reduction to `(ℤ/K₁)³` separating the
cubes within one of `P` from the other cubes of `P`, `∏_{□ ∈ Cub(pr₂ a)} t₂ = ∏_{□ ∈ Cub(pr₁ a)} t₁`
for a site `a` over `P` (`prod_levelZeroCubes_torusReduce` at the pullback `t₁ ∘ reduce`, which
agrees with `t₂` on the closed set `pr₂ P`, `prod_levelZeroCubes_congr`). -/
theorem prod_levelZeroCubes_latticeProj_eq {M K₁ K₂ N₁ N₂ L : ℕ} [NeZero M] [NeZero K₁]
    [NeZero K₂] [NeZero N₁] [NeZero N₂] (hN₁ : M * K₁ = N₁) (hN₂ : M * K₂ = N₂) (hN : N₁ ∣ N₂)
    (hK : K₁ ∣ K₂) (hLM : 4 * L + 1 ≤ M) (hK₁ : K₁ ≠ 1) {P : Finset (Fin 3 → ℤ)}
    (hP : ∀ p ∈ P, ∀ p' ∈ P, ∀ y : Fin 3 → ℤ, (∀ μ, |y μ - p μ| ≤ 1) →
      latticeProj K₁ y = latticeProj K₁ p' → y = p')
    {t₁ : (Fin 3 → ZMod K₁) → ℂ} {t₂ : (Fin 3 → ZMod K₂) → ℂ}
    (ht₁ : ∀ a, a ∉ P.image (latticeProj K₁) → t₁ a = 0)
    (ht₂ : ∀ a, a ∉ P.image (latticeProj K₂) → t₂ a = 0)
    (ht : ∀ p ∈ P, t₁ (latticeProj K₁ p) = t₂ (latticeProj K₂ p))
    {a : Fin 3 → ℤ} (ha : latticeCoarse M a ∈ P) :
    ∏ c ∈ levelZeroCubes M K₂ L (latticeProj N₂ a), t₂ c =
      ∏ c ∈ levelZeroCubes M K₁ L (latticeProj N₁ a), t₁ c := by
  rw [← torusReduce_latticeProj hN a,
    ← prod_levelZeroCubes_torusReduce hN₂ hN₁ hN hK hLM hK₁ t₁ (latticeProj N₂ a)]
  have hnb : ∀ p : Fin 3 → ℤ, ∀ c', (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K₂)).Adj
      (latticeProj K₂ p) c' →
      ∃ y : Fin 3 → ℤ, (∀ μ, |y μ - p μ| ≤ 1) ∧ latticeProj K₂ y = c' := by
    intro p c' hadj
    obtain ⟨-, i, hi | hi⟩ := SimpleGraph.cubeWallGraph_adj_iff.1 hadj
    · refine ⟨p + Pi.single i 1, fun μ ↦ ?_, by rw [latticeProj_add, latticeProj_single, hi]⟩
      by_cases h : μ = i
      · subst h
        simp
      · simp [h]
    · refine ⟨p - Pi.single i 1, fun μ ↦ ?_, ?_⟩
      · by_cases h : μ = i
        · subst h
          simp
        · simp [h]
      · rw [eq_sub_of_add_eq hi.symm]
        funext μ
        by_cases h : μ = i
        · subst h
          simp [latticeProj]
        · simp [latticeProj, h]
  refine prod_levelZeroCubes_congr hN₂ (Y := P.image (latticeProj K₂))
    (fun c hc c' hadj hne ↦ ?_) (fun c hc ↦ ?_) ⟨latticeProj K₂ (latticeCoarse M a),
      mem_inter.2 ⟨?_, mem_image_of_mem _ ha⟩⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
    obtain ⟨y, hy, rfl⟩ := hnb p c' hadj
    rcases hne with hne | hne
    · by_contra hy'
      exact hne (ht₂ _ hy')
    · rw [torusReduce_latticeProj hK] at hne
      by_contra hy'
      refine hne (ht₁ _ fun hmem ↦ hy' ?_)
      obtain ⟨p', hp', hp'y⟩ := mem_image.1 hmem
      rw [hP p hp p' hp' y hy hp'y.symm]
      exact mem_image_of_mem _ hp'
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
    rw [torusReduce_latticeProj hK]
    exact (ht p hp).symm
  · rw [← cubeIndex_latticeProj hN₂]
    exact cubeIndex_mem_levelZeroCubes M K₂ L _

/-- **Off `P` the cubes of a site of `B` are inactive on both tori**: a site `x ∈ B` not over `P`
has its cube outside the reductions of `P` on both tori
(`latticeCoarse_mem_of_injOn_of_cubeIndex_mem` at `S = B`; on the top torus through the
reduction to the smaller one). -/
theorem cubeIndex_latticeProj_notMem_image {M K₁ K₂ N₁ N₂ : ℕ} [NeZero M] [NeZero K₁]
    [NeZero K₂] [NeZero N₁] (hN₁ : M * K₁ = N₁) (hN₂ : M * K₂ = N₂) (hK : K₁ ∣ K₂)
    {Yt B P : Finset (Fin 3 → ℤ)} (hPY : P ⊆ Yt)
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B) {x : Fin 3 → ℤ}
    (hx : x ∈ B) (hxP : latticeCoarse M x ∉ P) :
    cubeIndex M K₁ (latticeProj N₁ x) ∉ P.image (latticeProj K₁) ∧
      cubeIndex M K₂ (latticeProj N₂ x) ∉ P.image (latticeProj K₂) := by
  have hPB : ∀ z, latticeCoarse M z ∈ P → z ∈ (B : Set (Fin 3 → ℤ)) := fun z hz ↦
    mem_coe.2 (hBY z _ (hPY hz) fun μ ↦ by rw [sub_self, abs_zero]; exact zero_le_one)
  refine ⟨fun h ↦ hxP (latticeCoarse_mem_of_injOn_of_cubeIndex_mem hN₁ hB hPB (mem_coe.2 hx) h),
    fun h ↦ hxP (latticeCoarse_mem_of_injOn_of_cubeIndex_mem hN₁ hB hPB (mem_coe.2 hx) ?_)⟩
  rw [cubeIndex_latticeProj hN₂] at h
  rw [cubeIndex_latticeProj hN₁]
  exact latticeProj_mem_image_of_dvd hK h

/-- **The entries of `H_0` at the reductions of two sites of `B` agree on two tori** (QED3.tex
31a47c5 l.13271–13274 at `k = 0`: the diagonal multiplier vanishes outside `U_i`): over `P` by
`prod_levelZeroCubes_latticeProj_eq` (the reduction is injective on `B`), off `P` both entries
vanish (`cubeIndex_latticeProj_notMem_image`). -/
theorem levelZeroDiagonal_latticeProj_eq {M K₁ K₂ N₁ N₂ L : ℕ} [NeZero M] [NeZero K₁]
    [NeZero K₂] [NeZero N₁] [NeZero N₂] (hN₁ : M * K₁ = N₁) (hN₂ : M * K₂ = N₂) (hN : N₁ ∣ N₂)
    (hK : K₁ ∣ K₂) (hLM : 4 * L + 1 ≤ M) (hK₁ : K₁ ≠ 1) {s : Type*} [DecidableEq s]
    {Yt B P : Finset (Fin 3 → ℤ)} (hPY : P ⊆ Yt)
    (hP : ∀ p ∈ P, ∀ p' ∈ P, ∀ y : Fin 3 → ℤ, (∀ μ, |y μ - p μ| ≤ 1) →
      latticeProj K₁ y = latticeProj K₁ p' → y = p')
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B)
    {t₁ : (Fin 3 → ZMod K₁) → ℂ} {t₂ : (Fin 3 → ZMod K₂) → ℂ}
    (ht₁ : ∀ a, a ∉ P.image (latticeProj K₁) → t₁ a = 0)
    (ht₂ : ∀ a, a ∉ P.image (latticeProj K₂) → t₂ a = 0)
    (ht : ∀ p ∈ P, t₁ (latticeProj K₁ p) = t₂ (latticeProj K₂ p)) {a z : Fin 3 → ℤ}
    (ha : a ∈ B) (hz : z ∈ B) (g g' : SignedPerm (Fin 3)) (b b' : s) :
    levelZeroDiagonal (s := s) M K₂ L t₂ ((latticeProj N₂ a, g), b) ((latticeProj N₂ z, g'), b') =
      levelZeroDiagonal (s := s) M K₁ L t₁ ((latticeProj N₁ a, g), b)
        ((latticeProj N₁ z, g'), b') := by
  by_cases haP : latticeCoarse M a ∈ P
  · have hB₂ : Set.InjOn (latticeProj N₂) (B : Set (Fin 3 → ℤ)) := injOn_latticeProj_of_dvd hN hB
    have hiff : (((latticeProj N₂ a, g), b) : ((Fin 3 → ZMod N₂) × SignedPerm (Fin 3)) × s) =
        ((latticeProj N₂ z, g'), b') ↔
        (((latticeProj N₁ a, g), b) : ((Fin 3 → ZMod N₁) × SignedPerm (Fin 3)) × s) =
          ((latticeProj N₁ z, g'), b') := by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, rfl⟩, rfl⟩
        exact ⟨⟨by rw [hB₂ (mem_coe.2 ha) (mem_coe.2 hz) h1], rfl⟩, rfl⟩
      · rintro ⟨⟨h1, rfl⟩, rfl⟩
        exact ⟨⟨by rw [hB (mem_coe.2 ha) (mem_coe.2 hz) h1], rfl⟩, rfl⟩
    simp only [levelZeroDiagonal, diagonal_apply]
    exact if_ctx_congr hiff
      (fun _ ↦ prod_levelZeroCubes_latticeProj_eq hN₁ hN₂ hN hK hLM hK₁ hP ht₁ ht₂ ht haP)
      fun _ ↦ rfl
  · have h0 := cubeIndex_latticeProj_notMem_image hN₁ hN₂ hK hPY hB hBY ha haP
    rw [levelZeroDiagonal_apply_eq_zero (cubeIndex_mem_levelZeroCubes M K₂ L _) (ht₂ _ h0.2),
      levelZeroDiagonal_apply_eq_zero (cubeIndex_mem_levelZeroCubes M K₁ L _) (ht₁ _ h0.1)]

/-- **The entries of `H_0 Γ_0` at the reductions of two sites of `B` agree on two tori** (QED3.tex
31a47c5, proof of thm:rgcov-step-comparison l.13258–13266 and l.13271–13274 at `k = 0`): over `P`
by `prod_levelZeroCubes_latticeProj_eq` and `levelZeroCovariance_latticeProj_eq_of_cover` (the
link fields and phases agree along the cube neighbourhood of `P`); a row off `P` has `H_0 = 0`, a
column off `P` is a vanishing column of `Γ_0` (`levelZeroCovariance_apply_eq_zero_of_col`), on both
tori. -/
theorem levelZeroDiagonal_mul_levelZeroCovariance_latticeProj_eq {s : Type*} [DecidableEq s]
    [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {ℓ M K₁ K₂ N₁ N₂ L : ℕ}
    [NeZero ℓ] [NeZero M] [NeZero K₁] [NeZero K₂] [NeZero N₁] [NeZero N₂] (hN₁ : M * K₁ = N₁)
    (hN₂ : M * K₂ = N₂) (hN : N₁ ∣ N₂) (hK : K₁ ∣ K₂) (hLM : 4 * L + 1 ≤ M) (hK₁ : K₁ ≠ 1)
    (hℓ : Odd ℓ) (hdvd : ℓ ∣ M) (hodd : Odd (M / ℓ)) (hsc : 4 * ℓ < M) (hN3₁ : 3 * M + ℓ ≤ N₁)
    (hN3₂ : 3 * M + ℓ ≤ N₂) {B₁ B₂ : Type*} [DecidableEq B₁] [DecidableEq B₂]
    {β₁ : (Fin 3 → ZMod N₁) → B₁} {β₂ : (Fin 3 → ZMod N₂) → B₂} (hβ₁ : IsTorusBlocks ℓ β₁)
    (hβ₂ : IsTorusBlocks ℓ β₂) (m : ℝ) (Γ : Matrix s s ℂ) (bL q : ℝ)
    {Yt B P : Finset (Fin 3 → ℤ)} (hPY : P ⊆ Yt)
    (hP₁ : ∀ c ∈ P, ∀ c' ∈ P, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hP₂ : ∀ c ∈ P, ∀ c' ∈ P, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    (hP : ∀ p ∈ P, ∀ p' ∈ P, ∀ y : Fin 3 → ℤ, (∀ μ, |y μ - p μ| ≤ 1) →
      latticeProj K₁ y = latticeProj K₁ p' → y = p')
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B)
    {C₁ : CubicalCell (Fin 3 → ZMod N₁) (Fin 3) 1 → ℂ}
    {C₂ : CubicalCell (Fin 3 → ZMod N₂) (Fin 3) 1 → ℂ}
    (hC : ∀ z : Fin 3 → ℤ, (∃ c ∈ P, ∀ μ, |latticeCoarse M z μ - c μ| ≤ 1) → ∀ μ,
      C₁ (linkEquiv (latticeProj N₁ z, μ)) = C₂ (linkEquiv (latticeProj N₂ z, μ)))
    {t₁ : (Fin 3 → ZMod K₁) → ℂ} {t₂ : (Fin 3 → ZMod K₂) → ℂ}
    (ht₁ : ∀ a, a ∉ P.image (latticeProj K₁) → t₁ a = 0)
    (ht₂ : ∀ a, a ∉ P.image (latticeProj K₂) → t₂ a = 0)
    (ht : ∀ p ∈ P, t₁ (latticeProj K₁ p) = t₂ (latticeProj K₂ p)) {a z : Fin 3 → ℤ}
    (ha : a ∈ B) (hz : z ∈ B) (g g' : SignedPerm (Fin 3)) (b b' : s) :
    (levelZeroDiagonal (n := 2) (N := N₂) (s := s) M K₂ L t₂ *
      levelZeroCovariance γ w ρ (ZMod.torusCast N₂) β₂ ℓ
        m Γ bL M (expLinkC q C₂) (expPhaseC q (nestedPhaseMap (ZMod.torusCast N₂) ℓ 1
          ZMod.torusLift) C₂) cubeNeighbours t₂) ((latticeProj N₂ a, g), b)
        ((latticeProj N₂ z, g'), b') =
      (levelZeroDiagonal (n := 2) (N := N₁) (s := s) M K₁ L t₁ *
        levelZeroCovariance γ w ρ (ZMod.torusCast N₁) β₁
        ℓ m Γ bL M (expLinkC q C₁) (expPhaseC q (nestedPhaseMap (ZMod.torusCast N₁) ℓ 1
          ZMod.torusLift) C₁) cubeNeighbours t₁) ((latticeProj N₁ a, g), b)
        ((latticeProj N₁ z, g'), b') := by
  have hM : 0 < M := NeZero.pos M
  simp only [levelZeroDiagonal, diagonal_mul]
  by_cases haP : latticeCoarse M a ∈ P
  · by_cases hzP : latticeCoarse M z ∈ P
    · rw [prod_levelZeroCubes_latticeProj_eq hN₁ hN₂ hN hK hLM hK₁ hP ht₁ ht₂ ht haP,
        levelZeroCovariance_latticeProj_eq_of_cover γ w ρ hN₁ hN₂ hℓ hdvd hodd hsc hN3₁ hN3₂ hβ₁
          hβ₂ m Γ bL q hP₁ hP₂ hC ht₁ ht₂ ht haP hzP g g' b b']
    · have h0 := cubeIndex_latticeProj_notMem_image hN₁ hN₂ hK hPY hB hBY hz hzP
      rw [levelZeroCovariance_apply_eq_zero_of_col γ w ρ (ZMod.torusCast N₂) β₂ ℓ m Γ bL M _ _
          cubeNeighbours t₂ ((latticeProj N₂ a, g), b) ((latticeProj N₂ z, g'), b')
          fun k hk ↦ ⟨_, cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hN₂ hM hk,
            ht₂ _ h0.2⟩,
        levelZeroCovariance_apply_eq_zero_of_col γ w ρ (ZMod.torusCast N₁) β₁ ℓ m Γ bL M _ _
          cubeNeighbours t₁ ((latticeProj N₁ a, g), b) ((latticeProj N₁ z, g'), b')
          fun k hk ↦ ⟨_, cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hN₁ hM hk,
            ht₁ _ h0.1⟩, mul_zero, mul_zero]
  · have h0 := cubeIndex_latticeProj_notMem_image hN₁ hN₂ hK hPY hB hBY ha haP
    rw [prod_eq_zero (cubeIndex_mem_levelZeroCubes M K₂ L _) (ht₂ _ h0.2),
      prod_eq_zero (cubeIndex_mem_levelZeroCubes M K₁ L _) (ht₁ _ h0.1), zero_mul, zero_mul]

end AbelianGauge.OddCover
