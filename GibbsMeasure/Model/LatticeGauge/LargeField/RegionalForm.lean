/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.Normalizer
public import GibbsMeasure.Model.LatticeGauge.LargeField.FluctuationForm
public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundSystem
public import GibbsMeasure.Model.LatticeGauge.LargeField.SeparatedTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalizedHessian
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PauliTracelessBasis

/-!
# The regional fluctuation forms of a step and the Gaussian normalizer

YM3_main.tex (upstream `5d883a6`) constructs the fluctuation form "anew on each regional tower"
(L37660–37700): for a region `Y` the form `𝖠_Y` is the form `T = 𝖢ᵀ (G_V^{(2)} + Δ_k) 𝖢`
(eq:cv-form, L31375–31405) of the maximal separated tower `Ω_•(Y)` (L37666–37670), "not the
restriction of the whole-torus form" (L38443–38444). This file defines that form at a step
`k → k + 1` of the tower of depth `K` and, at the coarse regions, the Gaussian normalizer.

* `readAtPreviousLevel L P`, `pairAtPreviousLevel L P`: the level-`k` reading (II-38-12,
  L37526–37531) `(U, A′, J) ↦ (U, L⁻¹ A′, L^{-d} J)` of a level-`(k + 1)` triple, and of its pair
  `(𝐔, 𝐉) ↦ (𝐔, L^{-d} 𝐉)` (the source's `L^{-3}` at `d = 3`, L38433–38435);
  `triplePair_readAtPreviousLevel`: the pair of the reading is the reading of the pair.
* `blockIncidentLinks L N Θ'`: `𝔛(Θ)`, `Θ = B(Θ′)` (L31320–31327), the fine bonds with an end
  point in the blocks of the coarse sites `Θ′`; its nonpivot subtype is `𝔛̌(Θ)`.
* `topRowExtension R χ`: the extension `𝖩` of a field on `χ = 𝔛(Θ)` to the rows of `𝐁`, onto the
  top rows (carrier level `0`, `ξ_c = 𝖺(c) = 1`) and zero elsewhere (L31376–31378).
* `restrictedSecondCorrection L N V χ`: `𝖣_V^{(2)}` read on `χ` (zero extension in, restriction
  out), the second-order input of `𝖤^{(2)}[j₁]` (L31379–31385).
* `regionalSites`, `regionalCoarseSites`: the bare region `Ω₀(Y) = Y` read on the depth-`k` tower
  over the level-`k` torus, on which YM3-D's `maximalTower` is the shorter sequence
  `(Ω_n(Y))_{n ≤ k}`, and the coarse sites `Θ′` of its stage `Ω_{k+1}(Y) = ⋃_{y ∈ Θ′} Δ(y)`
  (the `𝔯₁` stage `k + 1`, L31292–31298); that union is the stage
  (`mem_ruleTower_iff_mem_regionalCoarseSites`), and the bonds of `𝔛(Θ)` are interior top rows of
  the maximal tower (`castLink_mem_reducedRows_zero`, L31376–31378).
* `regionalCorrection`: `Δ_k` (eq:cv-form) at Lane B's `backgroundSystem` of the shorter sequence
  at the pair, `𝖩` and `𝖣_V^{(2)}`; `regionalForm`: `T_Y = 𝖢ᵀ (G_V^{(2)} + Δ_k) 𝖢` on `𝔛̌(Θ)`
  (`fluctuationFormOn`, L31394–31400); `regionalFormMatrix`: its kernel in a colour basis on the
  level-`k` bonds, extended by zero (positive bonds, counting measure and `½ tr`, L37460–37462).
  Witnesses: the kernel vanishes at every pivot (`regionalFormMatrix_levelPivotLink`) and for the
  empty region (`regionalFormMatrix_empty`); the source's colour basis, the Pauli basis, is
  orthonormal for `½ tr` (`colourPairing_colourVector_pauliTracelessBasis`, L42730–42735).
* `normalizerForm`, `normalizerBond`, `normalizerPointed`: the actual form `𝖠_Y` of the maximal
  tower over a coarse region `Y` at the level-`k` reading of the pair (L38433–38444), and at it the
  bond terms `N(X, b; P)` (II-44-18) and the pointed normalizer `N^{(t)}` (II-44-21), with the
  clearance `r_N` and the centre `c_N = ½(B_a + γ/2)`; `normalizerPointed_vacuum`,
  `sum_normalizerPointed`.

The form is total (native `fderiv`, `Ring.inverse`). Its source domain (the background admissible
on the regional tower, L37671–37695; the inverses of `backgroundSystem`) is separate; the locality
of `𝖠_Y` in `P|_Y`, the midpoint estimate at it and Proposition II-44-37 are owed theorems.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-! ### The level-`k` reading -/

section Reading

variable {X : Type*}

omit [LinearOrder ι] in
variable (L : ℕ) in
/-- **The level-`k` reading of a level-`(k + 1)` triple** (II-38-12, L37526–37531):
`(U, A′, J) ↦ (U, L⁻¹ A′, L^{-d} J)`, the configuration unchanged, the potential and the current
rescaled to level-`k` units (the source's `L^{-3}` at `d = #ι = 3`; rs113 §5.2
`readAtPreviousLevel`). -/
noncomputable def readAtPreviousLevel (P : Triple ι n X) : Triple ι n X :=
  (P.1, (L : ℂ)⁻¹ • P.2.1, ((L : ℂ) ^ Fintype.card ι)⁻¹ • P.2.2)

omit [LinearOrder ι] in
variable (L : ℕ) in
/-- **The level-`k` reading of a level-`(k + 1)` pair** (II-38-12; L38433–38435: "the current is
`L^{-3} J_P`"): `(𝐔, 𝐉) ↦ (𝐔, L^{-d} 𝐉)`. -/
noncomputable def pairAtPreviousLevel (P : Pair ι n X) : Pair ι n X :=
  (P.1, ((L : ℂ) ^ Fintype.card ι)⁻¹ • P.2)

omit [LinearOrder ι] in
/-- **The pair of the reading is the reading of the pair** (II-38-12):
`𝐩_{η_k}(U, L⁻¹ A′, L^{-d} J) = (e^{i η_{k+1} A′} U, L^{-d} J)`, since `η_k L⁻¹ = η_{k+1}`. -/
theorem triplePair_readAtPreviousLevel [AddCommGroup X] (L k : ℕ) (P : Triple ι n X) :
    triplePair (levelSpacing L k) (readAtPreviousLevel L P) =
      pairAtPreviousLevel L (triplePair (levelSpacing L (k + 1)) P) := by
  have hη : ((levelSpacing L k : ℝ) : ℂ) * (L : ℂ)⁻¹ = ((levelSpacing L (k + 1) : ℝ) : ℂ) := by
    simp only [levelSpacing, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_mul, pow_succ, mul_inv]
  refine Prod.ext (funext fun l ↦ ?_) rfl
  simp only [triplePair, readAtPreviousLevel, pairAtPreviousLevel, twistedField]
  congr 2
  rw [Pi.smul_apply, Submodule.coe_smul, smul_comm Complex.I, smul_smul, hη]

end Reading

/-! ### The one-step bond sets, the top-row extension and the second-order correction -/

section OneStep

variable {L N : ℕ} [NeZero L] [NeZero N]

variable (L N) in
/-- **The fine bonds incident to the blocks of `Θ′`**, `𝔛(Θ)`, `Θ = B(Θ′)` (L31320–31327): the
positive links of `(ℤ/LN)^ι` with an end point in a block `B(y)`, `y ∈ Θ′` (the carrier's blocks
`torusBlockIndex`, centred at `torusBlockCenter`). Its nonpivot subtype is `𝔛̌(Θ)`: a pivot
`b₀(c)` with an end point in `Θ` has `c ∈ Γ′` (L31331–31333). -/
def blockIncidentLinks (Θ' : Finset (ι → ZMod N)) : Finset (LatticeLink (ι → ZMod (L * N)) ι) :=
  univ.filter fun b ↦ torusBlockIndex L N b.site ∈ Θ' ∨
    torusBlockIndex L N (b.site + Pi.single b.dir 1) ∈ Θ'

theorem mem_blockIncidentLinks {Θ' : Finset (ι → ZMod N)}
    {b : LatticeLink (ι → ZMod (L * N)) ι} :
    b ∈ blockIncidentLinks L N Θ' ↔ torusBlockIndex L N b.site ∈ Θ' ∨
      torusBlockIndex L N (b.site + Pi.single b.dir 1) ∈ Θ' := by
  simp [blockIncidentLinks]

@[simp]
theorem blockIncidentLinks_empty :
    blockIncidentLinks (ι := ι) L N ∅ = ∅ := by
  simp [blockIncidentLinks]

variable (n) in
/-- **The extension `𝖩` to the top rows** (L31376–31378): a field on a set `χ` of links of
`(ℤ/a)^ι` is placed on the rows of carrier level `0` (YM3's top rows, `ξ_c = 𝖺(c) = 1`) of a row
family `R`, at the row read through `castLink`, and `0` on the other rows. -/
noncomputable def topRowExtension {L' N' K' a : ℕ} (R : RowFamily ι L' N' K')
    (χ : Finset (LatticeLink (ι → ZMod a) ι)) :
    (↥χ → tracelessSubmodule n) →ₗ[ℂ] RowField n R :=
  LinearMap.pi fun c ↦ if h : (c.1 : ℕ) = 0 ∧ castLink _ a c.2.1 ∈ χ then
    LinearMap.proj (R := ℂ) (φ := fun _ : ↥χ ↦ tracelessSubmodule n) ⟨_, h.2⟩ else 0

omit [DecidableEq n] in
theorem topRowExtension_apply {L' N' K' a : ℕ} (R : RowFamily ι L' N' K')
    (χ : Finset (LatticeLink (ι → ZMod a) ι)) (B : ↥χ → tracelessSubmodule n)
    (c : RowIndex R) :
    topRowExtension n R χ B c =
      if h : (c.1 : ℕ) = 0 ∧ castLink _ a c.2.1 ∈ χ then B ⟨_, h.2⟩ else 0 := by
  simp only [topRowExtension, LinearMap.pi_apply]
  split_ifs <;> rfl

variable (L N) in
/-- **The second-order pivot correction read on `χ`** (L31379–31385): `(B₁, B₂) ↦
(𝖣_V^{(2)}(χᵀ B₁, χᵀ B₂))|_χ`, `χᵀ` the extension by zero, the bilinear map `𝖣^{(2)}` of
`fluctuationCorrection` at `χ = 𝔛(Θ)`. -/
noncomputable def restrictedSecondCorrection
    (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (χ : Finset (LatticeLink (ι → ZMod (L * N)) ι)) :
    (↥χ → tracelessSubmodule n) →ₗ[ℂ] (↥χ → tracelessSubmodule n) →ₗ[ℂ]
      ↥χ → tracelessSubmodule n :=
  let E : (↥χ → tracelessSubmodule n) →ₗ[ℂ] Form ι n (ι → ZMod (L * N)) :=
    LinearMap.pi fun b ↦ if h : b ∈ χ then
      LinearMap.proj (R := ℂ) (φ := fun _ : ↥χ ↦ tracelessSubmodule n) ⟨b, h⟩ else 0
  ((pivotSecondCorrection L N V).toLinearMap₁₂.compl₁₂ E E).compr₂
    (LinearMap.funLeft ℂ (tracelessSubmodule n) Subtype.val)

end OneStep

/-! ### The regional tower, its correction and its form -/

section Regional

variable {L N K : ℕ} [NeZero L] [NeZero N]

variable (L N K) in
/-- **The bare region read on the regional tower** (L37666–37667, `Ω₀(Y) = Y`): a set `Ξ` of bare
sites of the depth-`K` tower read through `castSite` on the bare torus `towerSize L N′ k` of the
depth-`k` tower above the level-`k` torus `N′ = towerSize L N (K - k)` (the same torus,
`towerSize_add`), on which the regional towers of the step `k → k + 1` live. -/
noncomputable def regionalSites (k : ℕ) (Ξ : Finset (BareSite ι L N K)) :
    Finset (BareSite ι L (towerSize L N (K - k)) k) :=
  Ξ.image (castSite ι _ _)

variable (L N K) in
/-- **The coarse sites of the last stage of the regional tower** `Θ′` (L31292–31298): the
level-`(k + 1)` sites `y` of `Ω_{k+1}(Y) = ⋃_{y ∈ Θ′} Δ(y)`, the stage `k + 1` of the `𝔯₁` tower
(`ruleTower`) of `Ω₀(Y)` (the level-`(k + 1)` `𝔐`-cubes in `Ω_k(Y)` at distance `> R₁ 𝔐` from its
complement, L37666–37670), read on the coarse torus `towerSize L N (K - (k + 1))` by
`x ↦ ⌊x / L^{k+1}⌋`. The shorter sequence `(Ω_n(Y))_{n ≤ k}` is YM3-D's `maximalTower`, the same
tower truncated after depth `k`. -/
noncomputable def regionalCoarseSites (k 𝔐 R₁ : ℕ) (Ξ : Finset (BareSite ι L N K)) :
    Finset (ι → ZMod (towerSize L N (K - (k + 1)))) :=
  (ruleTower TowerRule.one L 𝔐 R₁ 0 0 (regionalSites L N K k Ξ) (k + 1)).image
    fun x μ ↦ (((x μ).val / L ^ (k + 1) : ℕ) : ZMod (towerSize L N (K - (k + 1))))

/-- **Witness: the empty region has no coarse sites.** -/
@[simp]
theorem regionalCoarseSites_empty (k 𝔐 R₁ : ℕ) :
    regionalCoarseSites L N K k 𝔐 R₁ (∅ : Finset (BareSite ι L N K)) = ∅ := by
  simp [regionalCoarseSites, regionalSites, ruleTower_succ_empty]

/-- **The coarse sites `Θ′` cover the last stage** (L31292–31298, `Ω_{k+1} = ⋃_{y ∈ Θ′} Δ(y)`):
for `k < K`, a bare site `x` of the regional torus lies in the `𝔯₁` stage `k + 1` of the tower of
`Ω₀(Ξ)` iff its coarse site `⌊x / L^{k+1}⌋` lies in `Θ′` (`regionalCoarseSites`). -/
theorem mem_ruleTower_iff_mem_regionalCoarseSites {k : ℕ} (hk : k < K) (𝔐 R₁ : ℕ)
    (Ξ : Finset (BareSite ι L N K)) (x : BareSite ι L (towerSize L N (K - k)) k) :
    x ∈ ruleTower TowerRule.one L 𝔐 R₁ 0 0 (regionalSites L N K k Ξ) (k + 1) ↔
      (fun μ ↦ (((x μ).val / L ^ (k + 1) : ℕ) : ZMod (towerSize L N (K - (k + 1))))) ∈
        regionalCoarseSites L N K k 𝔐 R₁ Ξ := by
  have hlt (y : BareSite ι L (towerSize L N (K - k)) k) (μ : ι) :
      (y μ).val / L ^ (k + 1) < towerSize L N (K - (k + 1)) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (Nat.pos_of_neZero L) _)]
    have hy : (y μ).val < L ^ k * (L ^ (K - k) * N) :=
      (ZMod.val_lt (y μ)).trans_eq (by rw [towerSize_eq, towerSize_eq])
    refine hy.trans_eq ?_
    rw [towerSize_eq, show K - k = K - (k + 1) + 1 by omega, pow_succ]
    ring
  constructor
  · exact fun hx ↦ mem_image_of_mem _ hx
  · intro hx
    obtain ⟨x', hx', he⟩ := mem_image.1 hx
    have hb (μ : ι) : (x μ).val / L ^ (k + 1) = (x' μ).val / L ^ (k + 1) := by
      have e := congrFun he μ
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt x' μ),
        Nat.mod_eq_of_lt (hlt x μ)] at e
      exact e.symm
    -- the stage is a union of blocks of side `L^{k+1}` (YM3-D's `mem_ruleTower_succ_of_div_eq`
    -- at `s = 1` in `SeparatedTower`, not yet in this branch)
    have hc (μ : ι) : (x μ).val / (TowerRule.one.cubeSide 𝔐 0 * L ^ (0 + k + 1)) =
        (x' μ).val / (TowerRule.one.cubeSide 𝔐 0 * L ^ (0 + k + 1)) := by
      rw [zero_add, mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hb μ]
    obtain ⟨hd, hy⟩ := mem_ruleTower_succ.1 hx'
    exact mem_ruleTower_succ.2 ⟨hd, fun y hyx ↦ hy y fun μ ↦ (hyx μ).trans (hc μ)⟩

/-- **The bonds of `𝔛(Θ)` are interior top rows** (L31376–31378: "These are interior top rows"; the
R6-1 (c) reading of `𝖩`): for `k < K` and `R₁ 𝔐 ≥ 1`, every fine bond with an end point in a block
of `Θ′` is, read on the level-`0` torus of the regional tower, a reduced row of carrier level `0`
of the maximal tower over `Ω₀(Ξ)`. The corner of the block of that end point lies in the `𝔯₁` stage
`k + 1` (`mem_ruleTower_iff_mem_regionalCoarseSites`); the corner of the other end point is at
distance `L^k` from it, hence in `Ω_k` by the admission `R₁ 𝔐 L^k + 1 < d`; both have layer `k`
and lie in `Ω₀`, and no site has a larger layer. So `topRowExtension` drops no bond of `𝔛(Θ)`. -/
theorem castLink_mem_reducedRows_zero {k : ℕ} (hk : k < K) {𝔐 R₁ : ℕ} (hR : 1 ≤ R₁ * 𝔐)
    (Ξ : Finset (BareSite ι L N K))
    {b : LatticeLink (ι → ZMod (L * towerSize L N (K - (k + 1)))) ι}
    (hb : b ∈ blockIncidentLinks L (towerSize L N (K - (k + 1)))
      (regionalCoarseSites L N K k 𝔐 R₁ Ξ)) :
    castLink _ (towerSize L (towerSize L N (K - k)) 0) b ∈
      reducedRows L (towerSize L N (K - k)) k
        (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ)) 0 := by
  classical
  have hN : towerSize L N (K - k) = L * towerSize L N (K - (k + 1)) := towerSize_sub_eq_mul L N hk
  have hΩt (t : ℕ) (ht : t ≤ k) :
      maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ) t =
        ruleTower TowerRule.one L 𝔐 R₁ 0 0 (regionalSites L N K k Ξ) t := by
    simp [maximalTower, truncatedDomains, ht]
  have hR0 (t : ℕ) : ruleTower TowerRule.one L 𝔐 R₁ 0 0 (regionalSites L N K k Ξ) t ⊆
      ruleTower TowerRule.one L 𝔐 R₁ 0 0 (regionalSites L N K k Ξ) 0 := by
    induction t with
    | zero => exact subset_rfl
    | succ t ih => exact (ruleTower_succ_subset TowerRule.one L 𝔐 R₁ 0 0 _ t).trans ih
  -- the level-0 site of the link and its bare corner
  have hT : towerSize L (towerSize L N (K - k)) k = L ^ k * towerSize L N (K - k) := towerSize_eq k
  have hT1 : towerSize L (towerSize L N (K - k)) k = L ^ (k + 1) * towerSize L N (K - (k + 1)) := by
    rw [hT, hN, pow_succ, mul_assoc]
  have hLk : 0 < L ^ k := pow_pos (Nat.pos_of_neZero L) k
  -- reading a natural coordinate at levels `k` and `k + 1`
  have hread (a : ℕ) : ((((a : ZMod (towerSize L (towerSize L N (K - k)) k)).val / L ^ k : ℕ) :
      ZMod (towerSize L (towerSize L N (K - k)) 0))) = ((a / L ^ k : ℕ) : ZMod _) := by
    rw [ZMod.val_natCast, hT, Nat.mod_mul_right_div_self, towerSize_zero, ZMod.natCast_mod]
  have hread1 (a : ℕ) : ((((a : ZMod (towerSize L (towerSize L N (K - k)) k)).val / L ^ (k + 1) :
      ℕ) : ZMod (towerSize L N (K - (k + 1))))) = ((a / L ^ (k + 1) : ℕ) : ZMod _) := by
    rw [ZMod.val_natCast, hT1, Nat.mod_mul_right_div_self, ZMod.natCast_mod]
  -- the bare corners of the two end points
  let v : ι → ℕ := fun μ ↦ (b.site μ).val
  let δ : ι → ℕ := fun μ ↦ if μ = b.dir then 1 else 0
  let zs : ι → ZMod (towerSize L (towerSize L N (K - k)) k) := fun μ ↦ ((v μ * L ^ k : ℕ) : ZMod _)
  let zt : ι → ZMod (towerSize L (towerSize L N (K - k)) k) :=
    fun μ ↦ (((v μ + δ μ) * L ^ k : ℕ) : ZMod _)
  have hsite : towerIndex L (towerSize L N (K - k)) k 0 zs =
      (castLink _ (towerSize L (towerSize L N (K - k)) 0) b).site := by
    funext μ
    simp only [towerIndex, Nat.sub_zero, zs]
    rw [hread, Nat.mul_div_cancel _ hLk]
    simp only [castLink, castSite, v]
    rw [ZMod.cast_eq_val]
  have htarget : towerIndex L (towerSize L N (K - k)) k 0 zt =
      (castLink _ (towerSize L (towerSize L N (K - k)) 0) b).site + Pi.single b.dir 1 := by
    funext μ
    simp only [towerIndex, Nat.sub_zero, zt]
    rw [hread, Nat.mul_div_cancel _ hLk, Nat.cast_add]
    simp only [castLink, castSite, Pi.add_apply]
    rw [ZMod.cast_eq_val]
    congr 1
    simp only [δ, Pi.single_apply]
    split_ifs
    · exact Nat.cast_one
    · exact Nat.cast_zero
  -- their coarse sites are the blocks of the end points of `b`
  have hcs : (fun μ ↦ (((zs μ).val / L ^ (k + 1) : ℕ) : ZMod (towerSize L N (K - (k + 1))))) =
      torusBlockIndex L _ b.site := by
    funext μ
    simp only [zs]
    rw [hread1, pow_succ', Nat.mul_div_mul_right _ _ hLk]
    rfl
  have hct : (fun μ ↦ (((zt μ).val / L ^ (k + 1) : ℕ) : ZMod (towerSize L N (K - (k + 1))))) =
      torusBlockIndex L _ (b.site + Pi.single b.dir 1) := by
    funext μ
    simp only [zt]
    rw [hread1, pow_succ', Nat.mul_div_mul_right _ _ hLk]
    have hv : b.site μ + (Pi.single b.dir 1 : ι → ZMod (L * towerSize L N (K - (k + 1)))) μ =
        ((v μ + δ μ : ℕ) : ZMod (L * towerSize L N (K - (k + 1)))) := by
      simp only [Nat.cast_add, v, ZMod.natCast_zmod_val]
      congr 1
      simp only [δ, Pi.single_apply]
      split_ifs
      · exact Nat.cast_one.symm
      · exact Nat.cast_zero.symm
    simp only [torusBlockIndex, Pi.add_apply]
    rw [hv, ZMod.val_natCast, Nat.mod_mul_right_div_self, ZMod.natCast_mod]
  -- the two corners are neighbours at distance `L^k`
  have hdist : ZMod.torusSupDist zs zt ≤ L ^ k := by
    refine ZMod.torusSupDist_le_iff.2 fun μ ↦ ?_
    have he : ((-((δ μ * L ^ k : ℕ) : ℤ) : ℤ) :
        ZMod (towerSize L (towerSize L N (K - k)) k)) = zs μ - zt μ := by
      simp only [zs, zt]
      push_cast
      ring
    refine (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq he).trans ?_
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    have h1 : δ μ ≤ 1 := by
      simp only [δ]
      split_ifs <;> omega
    calc δ μ * L ^ k ≤ 1 * L ^ k := Nat.mul_le_mul_right _ h1
      _ = L ^ k := one_mul _
  -- a site of the stage `k + 1` and its neighbours lie in the stage `k`
  have hstage (z z' : ι → ZMod (towerSize L (towerSize L N (K - k)) k))
      (hz : z ∈ ruleTower TowerRule.one L 𝔐 R₁ 0 0 (regionalSites L N K k Ξ) (k + 1))
      (hd : ZMod.torusSupDist z z' ≤ L ^ k) :
      z ∈ ruleTower TowerRule.one L 𝔐 R₁ 0 0 (regionalSites L N K k Ξ) k ∧
        z' ∈ ruleTower TowerRule.one L 𝔐 R₁ 0 0 (regionalSites L N K k Ξ) k := by
    obtain ⟨_, hy⟩ := mem_ruleTower_succ.1 hz
    obtain ⟨hzk, hadm⟩ := hy z fun _ ↦ rfl
    refine ⟨hzk, ?_⟩
    by_contra hz'
    have h1 := hadm z' hz'
    change R₁ * 𝔐 * L ^ (0 + k) + 1 < ZMod.torusSupDist z z' at h1
    rw [zero_add] at h1
    have h2 : L ^ k ≤ R₁ * 𝔐 * L ^ k := Nat.le_mul_of_pos_left _ hR
    omega
  have hboth : zs ∈ ruleTower TowerRule.one L 𝔐 R₁ 0 0 (regionalSites L N K k Ξ) k ∧
      zt ∈ ruleTower TowerRule.one L 𝔐 R₁ 0 0 (regionalSites L N K k Ξ) k := by
    rcases mem_blockIncidentLinks.1 hb with h | h
    · rw [← hcs] at h
      exact hstage zs zt ((mem_ruleTower_iff_mem_regionalCoarseSites hk 𝔐 R₁ Ξ zs).2 h) hdist
    · rw [← hct] at h
      exact (hstage zt zs ((mem_ruleTower_iff_mem_regionalCoarseSites hk 𝔐 R₁ Ξ zt).2 h)
        (by rwa [ZMod.torusSupDist_comm])).symm
  have hlayer (z : ι → ZMod (towerSize L (towerSize L N (K - k)) k))
      (hz : z ∈ ruleTower TowerRule.one L 𝔐 R₁ 0 0 (regionalSites L N K k Ξ) k) :
      Multiscale.layer k
        (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ)) z = k := by
    unfold Multiscale.layer
    exact Nat.findGreatest_eq (by rw [hΩt k le_rfl]; exact hz)
  have h0 (z : ι → ZMod (towerSize L (towerSize L N (K - k)) k))
      (hz : z ∈ ruleTower TowerRule.one L 𝔐 R₁ 0 0 (regionalSites L N K k Ξ) k) :
      z ∈ maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ) 0 := by
    rw [hΩt 0 (Nat.zero_le _)]
    exact hR0 k hz
  have hinner (y : ι → ZMod (towerSize L (towerSize L N (K - k)) 0)) :
      y ∉ levelInnerSites L (towerSize L N (K - k)) k
        (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ)) 0 := by
    intro h
    obtain ⟨x, hx, -⟩ := mem_image.1 h
    have h1 := (mem_filter.1 hx).2
    have h2 := Multiscale.layer_le k
      (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ)) x
    omega
  refine mem_reducedRows.2 ⟨mem_retainedBonds.2 ⟨Or.inl ?_, hinner _, hinner _⟩,
    mem_image.2 ⟨zs, h0 zs hboth.1, hsite⟩, mem_image.2 ⟨zt, h0 zt hboth.2, htarget.trans rfl⟩⟩
  refine mem_image.2 ⟨zs, mem_filter.2 ⟨h0 zs hboth.1, ?_⟩, hsite⟩
  rw [hlayer zs hboth.1]
  rfl

variable (L N K) in
/-- **The block field of a pair at the step** `V = 𝓜^k 𝐔` (L31335–31336) on the fine torus of the
step: the complex iterate `complexLevelAverage` of the configuration of `P` (through `castLink`),
read by `stepField`; `pairPivotTerm` is `pivotNormalizerTerm` at it (`pairPivotTerm_eq`). -/
noncomputable def pairStepField (k : ℕ) (P : Pair ι n (BareSite ι L N K)) :
    LatticeLink (ι → ZMod (L * towerSize L N (K - (k + 1)))) ι → (Matrix n n ℂ)ˣ :=
  stepField L N K k (complexLevelAverage L N (K - k) k fun l ↦ P.1 (castLink _ _ l))

omit [NeZero L] [NeZero N] in
theorem pairPivotTerm_eq (k : ℕ) (P : Pair ι n (BareSite ι L N K)) :
    pairPivotTerm L N K k P =
      pivotNormalizerTerm L (towerSize L N (K - (k + 1))) (pairStepField L N K k P) :=
  rfl

variable (L N K) in
/-- **The fluctuation part of the regional tower** `Δ_k = 𝖩ᵀ (Q 𝖦₁ Qᵀ)⁻¹ 𝖩 - 1 - 𝖤^{(2)}[j_{1*}]`
(eq:cv-form, L31387–31393) of the maximal separated tower over the bare region `Ξ`
(L37666–37670): `fluctuationCorrection` at Lane B's `backgroundSystem` (`Q`, `𝖦₁`, `j_{1*}`) of the
shorter sequence `(Ω_n(Ξ))_{n ≤ k}` (`maximalTower` at `N′ = towerSize L N (K - k)`, the
construction's `𝔐`, `R₁`) at the pair `P` read on its bare torus, the extension `𝖩` to its top rows
(`reducedRows` of carrier level `0`) and `𝖣_V^{(2)}` at `V = 𝓜^k 𝐔` read on `χ = 𝔛(Θ)`,
`Θ′ = regionalCoarseSites`. -/
noncomputable def regionalCorrection (k 𝔐 R₁ : ℕ) (Ξ : Finset (BareSite ι L N K))
    (P : Pair ι n (BareSite ι L N K)) :
    Module.End ℂ (↥(blockIncidentLinks L (towerSize L N (K - (k + 1)))
      (regionalCoarseSites L N K k 𝔐 R₁ Ξ)) → tracelessSubmodule n) :=
  fluctuationCorrection
    (backgroundSystem L (towerSize L N (K - k)) k
      (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ))
      (fun l ↦ P.1 (castLink _ _ l), fun l ↦ P.2 (castLink _ _ l)))
    (topRowExtension n (reducedRows L (towerSize L N (K - k)) k
      (maximalTower L 𝔐 R₁ (towerSize L N (K - k)) k (regionalSites L N K k Ξ))) _)
    (restrictedSecondCorrection L _ (pairStepField L N K k P) _)

variable (L N K) in
/-- **The regional fluctuation form** `T_Y = 𝖢ᵀ (G_V^{(2)} + Δ_k) 𝖢` (L31394–31400) of the maximal
tower over `Ξ`: `fluctuationFormOn` at `V = 𝓜^k 𝐔`, the coarse sites `Θ′`, `χ = 𝔛(Θ)`, the
fluctuation part `regionalCorrection` and the domain `𝔛̌(Θ)`, the nonpivot bonds of `χ`
("For `𝖸 = Y` … `𝖢 = 𝖢_V χ_𝖸ᵀ`", L31394–31396). -/
noncomputable def regionalForm (k 𝔐 R₁ : ℕ) (Ξ : Finset (BareSite ι L N K))
    (P : Pair ι n (BareSite ι L N K)) :
    LinearMap.BilinForm ℂ (↥((blockIncidentLinks L (towerSize L N (K - (k + 1)))
      (regionalCoarseSites L N K k 𝔐 R₁ Ξ)).subtype (· ∉ pivotLinks L _)) →
        tracelessSubmodule n) :=
  fluctuationFormOn L _ (pairStepField L N K k P) (regionalCoarseSites L N K k 𝔐 R₁ Ξ)
    (blockIncidentLinks L _ (regionalCoarseSites L N K k 𝔐 R₁ Ξ))
    (regionalCorrection L N K k 𝔐 R₁ Ξ P)
    ((blockIncidentLinks L _ (regionalCoarseSites L N K k 𝔐 R₁ Ξ)).subtype (· ∉ pivotLinks L _))

variable (L N K) in
/-- **The kernel of the regional form in a colour basis** (positive bonds, counting measure and
the pairing `½ tr`, L37460–37462): at level-`k` bonds `b`, `b′` and colours `a`, `a′`,
`T_Y(t_a δ_b, t_{a′} δ_{b′})`, `t_a` the real colour basis `β` embedded complex-linearly
(`colourVector`), the bonds read on the fine torus of the step (`castLink`); zero unless both
bonds lie in `𝔛̌(Θ)` (the extension by zero; `regionalFormMatrix_levelPivotLink`). The basis is an
input (rs113 §9.1: its normalised-trace orthonormality is a separate condition; the source's
wrapper supplies the Pauli basis). -/
noncomputable def regionalFormMatrix (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (k 𝔐 R₁ : ℕ) (Ξ : Finset (BareSite ι L N K)) (P : Pair ι n (BareSite ι L N K)) :
    Matrix (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) ℂ := fun i j ↦
  regionalForm L N K k 𝔐 R₁ Ξ P
    (fun y ↦ if y.1.1 = castLink _ _ i.1 then colourVector β i.2 else 0)
    (fun y ↦ if y.1.1 = castLink _ _ j.1 then colourVector β j.2 else 0)

/-- **The kernel vanishes at the pivots** (`k < K`): the pivot `b₀(c)` of a coarse link is not a
coordinate of `𝔛̌(Θ)` (L31318–31327: the pivots are eliminated, `𝖢_V` sets them). -/
theorem regionalFormMatrix_levelPivotLink {k : ℕ} (hk : k < K)
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔐 R₁ : ℕ)
    (Ξ : Finset (BareSite ι L N K)) (P : Pair ι n (BareSite ι L N K))
    (c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι) (a : κ)
    (j : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) :
    regionalFormMatrix L N K β k 𝔐 R₁ Ξ P (levelPivotLink L N K k c, a) j = 0 := by
  have hc : castLink _ (L * towerSize L N (K - (k + 1))) (levelPivotLink L N K k c) =
      pivotLink L _ c := by
    rw [levelPivotLink_eq_castLink]
    exact castLink_castLink (towerSize_sub_eq_mul L N hk).symm _
  have h0 : (fun y : ↥((blockIncidentLinks L (towerSize L N (K - (k + 1)))
      (regionalCoarseSites L N K k 𝔐 R₁ Ξ)).subtype (· ∉ pivotLinks L _)) ↦
      if y.1.1 = castLink _ _ (levelPivotLink L N K k c) then colourVector β a else 0) = 0 := by
    funext y
    rw [hc]
    have hy : y.1.1 ≠ pivotLink L _ c := fun h ↦ y.1.2 (mem_pivotLinks.2 ⟨c, h.symm⟩)
    exact ite_eq_right hy
  unfold regionalFormMatrix
  dsimp only
  rw [h0]
  exact LinearMap.map_zero₂ _ _

/-- **Witness: the empty region has the zero kernel** (`Θ′ = ∅`, so `𝔛(Θ) = ∅`). -/
theorem regionalFormMatrix_empty (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (k 𝔐 R₁ : ℕ) (P : Pair ι n (BareSite ι L N K)) :
    regionalFormMatrix L N K β k 𝔐 R₁ ∅ P = 0 := by
  funext i j
  have h0 (v : ↥((blockIncidentLinks L (towerSize L N (K - (k + 1)))
      (regionalCoarseSites L N K k 𝔐 R₁ (∅ : Finset (BareSite ι L N K)))).subtype
        (· ∉ pivotLinks L _)) → tracelessSubmodule n) : v = 0 :=
    funext fun y ↦ absurd y.2 (by simp)
  refine (congrArg₂ (fun v w ↦ regionalForm L N K k 𝔐 R₁ ∅ P v w) (h0 _) (h0 _)).trans ?_
  exact LinearMap.map_zero₂ _ _

end Regional

/-- **The source's colour basis is orthonormal for `½ tr`** (rs113 §9.1; L42730–42735:
`½ Tr(t_a t_b) = δ_ab`): at two colours the Pauli basis `σ₁, σ₂, σ₃` (`Matrix.pauliTracelessBasis`)
embedded complex-linearly (`colourVector`) satisfies `⟨t_a, t_{a′}⟩ = δ_{a a′}` for the colour
pairing `⟨X, Y⟩ = ½ tr (XY)` (`colourPairing`). At it `regionalFormMatrix` is the matrix of the
form for an orthonormal basis; the condition is a property of the basis input, witnessed here. -/
theorem colourPairing_colourVector_pauliTracelessBasis (a a' : Fin 3) :
    colourPairing (Fin 2) (colourVector Matrix.pauliTracelessBasis a : Matrix (Fin 2) (Fin 2) ℂ)
      (colourVector Matrix.pauliTracelessBasis a' : Matrix (Fin 2) (Fin 2) ℂ) =
        if a = a' then 1 else 0 := by
  have h (b : Fin 3) : (colourVector Matrix.pauliTracelessBasis b : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.pauli b := Matrix.coe_pauliTracelessBasis b
  rw [colourPairing_apply, h, h, Matrix.trace_pauli_mul_pauli]
  split_ifs <;> norm_num

/-! ### The Gaussian normalizer at the actual forms -/

section Normalizer

variable [Fintype κ] [DecidableEq κ]

/-- **The actual normalizer forms** `𝖠_Y` (II-44, L38433–38444): at the step `k → k + 1`, for a
coarse region `Y` (level `k + 1`, cubes of side `L M` in level-`k` units), the kernel
`regionalFormMatrix` of the form of the maximal tower over `Y` ("the actual form for the maximal
tower over `Y`, not the restriction of the whole-torus form"; `Ω₀(Y)` the bare sites of the cubes
of `Y`, `domainSites`; the construction's `𝔐` and `R₁ = L^{r₁'}`) at the level-`k` reading of the
pair (`pairAtPreviousLevel`: "the current is `L^{-3} J_P`"), in the colour basis `β`. -/
noncomputable def normalizerForm (D : ConstructionData ι n) [NeZero D.L] (N K : ℕ) [NeZero N]
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (k : ℕ)
    (P : Pair ι n (BareSite ι D.L N K)) (Y : Region ι D.L N K D.M (k + 1)) :
    Matrix (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι × κ) ℂ := by
  classical
  exact regionalFormMatrix D.L N K β k D.𝔐 (D.L ^ D.r₁')
    (univ.filter (· ∈ domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))
    (pairAtPreviousLevel D.L P)

/-- **The normalizer bond terms** `N(X, b; P)` (II-44-18, L38573–38579) at the actual forms:
`normalizerBondOn` at the clearance `r_N`, the centre `c_N = ½(B_a + γ/2)` (L38506–38507),
`B_a = max{γ, 2√2 C_a c_lat(δ_a/2)}` (L37909–37913; the flat gap `γ` and the constants `C_a`, `δ_a`
of Proposition II-30-49 are inputs, Divergences R5-1), the forms `normalizerForm` and the pivot
terms `z_c(P)`. -/
noncomputable def normalizerBond (D : ConstructionData ι n) [NeZero D.L] (N K : ℕ) [NeZero N]
    (γ Ca δa : ℝ) (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (k : ℕ)
    (X : Region ι D.L N K D.M (k + 1)) (b : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι)
    (P : Pair ι n (BareSite ι D.L N K)) : ℂ :=
  normalizerBondOn D.L N K D.M k D.normalizerClearance
    (normalizerCentre γ (resolventCoefficientBound ι γ Ca δa)) (normalizerForm D N K β k) X b P

/-- **The pointed normalizer** `N^{(t)}(X, P, z) = ∑_b h_z(b) N(X, b; P)` (II-44-21,
L38455–38459) of every level at the actual forms (rs113 §9 Lane C export `normalizerPointed`):
`normalizerPointedOn` at `r_N`, `c_N` and `normalizerForm`; the coupling slot is not read
(L42300–42307). -/
noncomputable def normalizerPointed (D : ConstructionData ι n) [NeZero D.L] (N K : ℕ) [NeZero N]
    (γ Ca δa : ℝ) (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) :
    Pointed ι n D.L N K D.M :=
  normalizerPointedOn D.L N K D.M D.normalizerClearance
    (normalizerCentre γ (resolventCoefficientBound ι γ Ca δa)) fun k ↦ normalizerForm D N K β k

/-- The pointed normalizer at level `k + 1` is the tent pointing of the bond terms. -/
theorem normalizerPointed_succ (D : ConstructionData ι n) [NeZero D.L] (N K : ℕ) [NeZero N]
    (γ Ca δa : ℝ) (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (k : ℕ)
    (X : Region ι D.L N K D.M (k + 1)) (z : ι → ZMod (towerSize D.L N (K - (k + 1)))) (g : ℝ)
    (P : Pair ι n (BareSite ι D.L N K)) :
    normalizerPointed D N K γ Ca δa β (k + 1) X z g P =
      tentPointed D.L N K k (fun b ↦ normalizerBond D N K γ Ca δa β k X b P) z :=
  rfl

/-- **The bond terms vanish at `P₀ = (𝟏, 0)`** (II-44-37). -/
theorem normalizerBond_vacuum (D : ConstructionData ι n) [NeZero D.L] (N K : ℕ) [NeZero N]
    (γ Ca δa : ℝ) (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (k : ℕ)
    (X : Region ι D.L N K D.M (k + 1)) (b : LatticeLink (ι → ZMod (towerSize D.L N (K - k))) ι) :
    normalizerBond D N K γ Ca δa β k X b (1, 0) = 0 :=
  normalizerBondOn_vacuum X b

/-- **The pointed normalizer vanishes at `P₀`** (II-44-37). -/
theorem normalizerPointed_vacuum (D : ConstructionData ι n) [NeZero D.L] (N K : ℕ) [NeZero N]
    (γ Ca δa : ℝ) (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (j : ℕ)
    (X : Region ι D.L N K D.M j) (z : ι → ZMod (towerSize D.L N (K - j))) (g : ℝ) :
    normalizerPointed D N K γ Ca δa β j X z g (1, 0) = 0 :=
  normalizerPointedOn_vacuum j X z g

/-- **The pointed normalizer sums to the bond terms** (partition of unity of the tents,
II-20-13). -/
theorem sum_normalizerPointed (D : ConstructionData ι n) [NeZero D.L] (N K : ℕ) [NeZero N]
    (γ Ca δa : ℝ) (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (k : ℕ)
    (X : Region ι D.L N K D.M (k + 1)) (g : ℝ) (P : Pair ι n (BareSite ι D.L N K)) :
    ∑ z, normalizerPointed D N K γ Ca δa β (k + 1) X z g P =
      ∑ b, normalizerBond D N K γ Ca δa β k X b P :=
  sum_normalizerPointedOn k X g P

end Normalizer

end LatticeGauge.LargeField
