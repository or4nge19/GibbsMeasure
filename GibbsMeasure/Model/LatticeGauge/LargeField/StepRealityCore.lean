/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepRealityStep
public import GibbsMeasure.Model.LatticeGauge.LargeField.ComplexTowerCurvature
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Complex.ArgDet
public import GibbsMeasure.Model.LatticeGauge.LargeField.NormalizerGauge

/-!
# The pivot terms of the normalizer on the simple domain

YM3_main.tex @5d883a6, the domain and branch check of the pivot contribution in the proof of
Proposition II-44-37 (L38535–38568: "Its domain and branch require a check … `|1 - T| ≤ 1/2`
places the eigenvalues of `T` in the disk `|z - 1| ≤ 1/2`. Each has argument at most `π/6`, so
their product has argument at most `π/2` and avoids the negative real axis"), read through the
chart hypothesis of (II-41-62) (L38914–38934) at the radius `a_P°` of
eq:potential-background-radius:

* `mem_complexBlockAverageDomain_of_gaugeTransform_eq_on`: a field with a unitary gauge
  `V^h = e^{iã}` on the double block of `c`, `sup |ã| ≤ r_*`, lies in `𝒪′_c`;
* `abs_arg_det_pivotCoefficient_le_of_gaugeTransform`: at such a field with `sup |ã| ≤ ς_{0,c}`,
  `|arg det (L m_c(V))| ≤ π/2` (`G = SU(2)`, `d = 3`, odd `L`): `L m_c(V)` is `L m_c(e^{iã})`
  between two adjoint actions of determinant one (YM3-C's `det_tracelessConj_unitary`, "Their
  adjoint matrices have determinant one", L38558–38559), and `|1 - L³ m_c(e^{iã})| ≤ 1/2`
  (`norm_one_sub_pow_smul_pivotCoefficient_le_averageLogRadius`, `mul_pivotChartRadius_le`);
* `castSite_torusCast_mem_of_towerIndex`: the box hypothesis of `levelBlockField_eq_expUnit_mul`
  at a bond whose end points have their bare blocks in the region;
* `ConstructionData.pivotDomain_of_covered`: at a coarse bond `c` whose end points have their bare
  blocks in `Ξ` and a triple of `𝒬_{k+1}(Ξ; a, a, c₀)`, `0 < a ≤ a_P°`: the complex iterate
  `𝓜^k 𝐔` is defined at the bonds read by the block average on `c`, `V = 𝓜^k 𝐔 ∈ 𝒪′_c`, and
  `|arg det (L m_c(V))| ≤ π/2` — the source domain of the pivot term `z_c(P)` (L38533);
* `site_mem_or_of_regionalRead`, `exists_towerIndex_eq_torusSupDist_le`,
  `mem_of_towerIndex_eq_of_mem_regionalCoarseSites`: a coarse link read by the regional form of the
  maximal tower over `Y` (its double block or its pivot meets `𝔛(Θ)`, or `c₋ ∈ Θ′`) has an end point
  in `Θ′`, and the bare sites over both of its end points lie in `Y` (the admission of the `𝔯₁`
  stage `k + 1` at distance `L^{k+1} ≤ R₁ 𝔐 L^k`, L37666–37670);
* `ConstructionData.regionalRead_domain`: at such a link the complex iterate is defined at the
  bonds read by the block average and `𝓜^k 𝐔 ∈ 𝒪′_c` on `𝒬_{k+1}(X; b₀, b₁, c₀)`, `Y ⊆ X`;
* `ConstructionData.normalizerPointed_succ_tripleConj_of_mem_simpleDomain`: the conjugation
  reality of the pointed normalizer (II-44-37) on `𝒬_{k+1}(X; b₀, b₁, c₀)`, `b₀, b₁ ≤ a ≤ a_P°`,
  `R₁ 𝔐 ≥ L`, from two local domains of the maximal towers over the regions `S_N(b) ⊆ Y ⊆ X`
  alone (`hdom`: the complex iterates at the tops and the physical constraint near `0`): the pivot
  premises and the coarse-link premise of `normalizerPointed_succ_tripleConj_of_domain` are PROVED;
  `regionalLocalMaps_vacuum` witnesses `hdom`.
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace LatticeGauge.LargeField

section Pivot

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **A field with a unitary gauge `V^h = e^{iã}` on the double block of `c` lies in `𝒪′_c`**
(L38826–38829, `sup |ã| ≤ r_*`): `e^{iã} ∈ 𝒪′_c` (`oneStepChart_bounds`), the domain is gauge
invariant (`mem_complexBlockAverageDomain_gaugeTransform_iff`) and reads only the double block
(`mem_complexBlockAverageDomain_congr`). -/
theorem mem_complexBlockAverageDomain_of_gaugeTransform_eq_on {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] (h : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ))
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {ã : Form ι n (ι → ZMod (L * N))}
    {c : LatticeLink (ι → ZMod N) ι}
    (hVh : ∀ l ∈ doubleBlockLinks L N c, gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V l =
        expField (fun l ↦ (ã l : Matrix n n ℂ)) l)
    (hã : ‖ã‖ ≤ averageLogRadius (Fintype.card ι) L) :
    V ∈ complexBlockAverageDomain (Matrix n n ℂ) L N c := by
  set V' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
    (Unitary.toUnits ∘ h)⁻¹ (expField fun l ↦ (ã l : Matrix n n ℂ)) with hV'
  have hV'h : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Unitary.toUnits ∘ h) V' = expField fun l ↦ (ã l : Matrix n n ℂ) := by
    have := gaugeTransform_inv_gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)⁻¹
        (expField fun l ↦ (ã l : Matrix n n ℂ))
    rwa [inv_inv] at this
  have hVV' : ∀ l ∈ doubleBlockLinks L N c, V l = V' l := fun l hl ↦ by
    have e := hVh l hl
    rw [gaugeTransform_apply] at e
    rw [hV', gaugeTransform_apply, ← e]
    simp only [Pi.inv_apply]
    group
  have hE := (oneStepChart_bounds (B := 0) hã
    (by rw [_root_.norm_zero]; exact (averageLogRadius_pos _ L).le) c).2.1
  rw [mem_complexBlockAverageDomain_congr fun l h₁ h₂ ↦ hVV' l (mem_doubleBlockLinks.2 ⟨h₁, h₂⟩),
    ← mem_complexBlockAverageDomain_gaugeTransform_iff h, hV'h]
  exact hE

/-- **The pivot determinant at a gauged chart field has argument at most `π/2`** (YM3 L38549–38565,
`G = SU(2)`, `d = 3`, odd `L`): if `V^h = e^{iã}` on the double block of `c` with
`sup |ã| ≤ ς_{0,c}`, then `L m_c(V) = Ad(h(c₋)⋆) L m_c(e^{iã}) Ad(h(b₀(c)₋))`
(`pivotCoefficient_of_gaugeTransform_eq_on`), the adjoint actions have determinant one
(`det_tracelessConj_unitary`), `T = L³ m_c(e^{iã})` has `|1 - T| ≤ 1/2`
(`norm_one_sub_pow_smul_pivotCoefficient_le_averageLogRadius`, `mul_pivotChartRadius_le`), so its
three eigenvalues have argument at most `arcsin (1/2) = π/6` and
`|arg det (L m_c(V))| = |arg det T| ≤ π/2` (`ContinuousLinearMap.abs_arg_det_le_of_norm_sub_one_le`,
`det (L m_c) = L⁻⁶ det T`). -/
theorem abs_arg_det_pivotCoefficient_le_of_gaugeTransform (hL : Odd L) (hd : Fintype.card ι = 3)
    (c : LatticeLink (ι → ZMod N) ι)
    {V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix (Fin 2) (Fin 2) ℂ)ˣ}
    (hloc : ∃ (h : (ι → ZMod (L * N)) → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (ã : Form ι (Fin 2) (ι → ZMod (L * N))), ‖ã‖ ≤ pivotChartRadius (Fintype.card ι) L ∧
        ∀ l ∈ doubleBlockLinks L N c, gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) V l =
            expField (fun l ↦ (ã l : Matrix (Fin 2) (Fin 2) ℂ)) l) :
    |(LinearMap.det ((L : ℂ) • (pivotCoefficient L N V c :
      Module.End ℂ (tracelessSubmodule (Fin 2))))).arg| ≤ Real.pi / 2 := by
  obtain ⟨h, ã, hã, hVh⟩ := hloc
  have hr0 := averageLogRadius_pos (Fintype.card ι) L
  have hςr : pivotChartRadius (Fintype.card ι) L ≤ averageLogRadius (Fintype.card ι) L :=
    (pivotChartRadius_le _ L).trans (by linarith)
  set E := expField fun l ↦ (ã l : Matrix (Fin 2) (Fin 2) ℂ) with hE
  set u₁ := h (torusBlockCenter L N c.site)
  set u₂ := h (pivotLink L N c).site
  have hm : (L : ℂ) • (pivotCoefficient L N V c : Module.End ℂ (tracelessSubmodule (Fin 2))) =
      tracelessConj (Fin 2) (star (u₁ : Matrix (Fin 2) (Fin 2) ℂ)) ∘ₗ
        ((L : ℂ) • (pivotCoefficient L N E c : Module.End ℂ (tracelessSubmodule (Fin 2)))) ∘ₗ
          tracelessConj (Fin 2) (u₂ : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine LinearMap.ext fun D ↦ ?_
    rw [LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      pivotCoefficient_of_gaugeTransform_eq_on h hVh (hã.trans hςr) D, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, map_smul]
  have hu₁ : LinearMap.det (tracelessConj (Fin 2) (star (u₁ : Matrix (Fin 2) (Fin 2) ℂ))) = 1 := by
    have := det_tracelessConj_unitary (star u₁)
    rwa [Unitary.coe_star] at this
  have hu₂ : LinearMap.det (tracelessConj (Fin 2) (u₂ : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
    exact det_tracelessConj_unitary u₂
  rw [hm, LinearMap.det_comp, LinearMap.det_comp, hu₁, hu₂, one_mul, mul_one]
  -- `T = L³ m_c(e^{iã})` is within `1/2` of `1`
  set S : tracelessSubmodule (Fin 2) →L[ℂ] tracelessSubmodule (Fin 2) :=
    ((L : ℂ) ^ Fintype.card ι) • pivotCoefficient L N E c with hS
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hS1 : ‖S - 1‖ ≤ 1 / 2 := by
    refine (norm_sub_rev S 1).trans_le ?_
    exact (norm_one_sub_pow_smul_pivotCoefficient_le_averageLogRadius hL c
      (hã.trans (pivotChartRadius_le _ L))).trans
        ((mul_le_mul_of_nonneg_left hã (by positivity)).trans (mul_pivotChartRadius_le _ L))
  have hfin : Module.finrank ℂ (tracelessSubmodule (Fin 2)) = 3 := by
    rw [finrank_tracelessSubmodule]
    simp
  have hasin : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  have hargS := ContinuousLinearMap.abs_arg_det_le_of_norm_sub_one_le hS1 (by norm_num)
  rw [hfin, hasin] at hargS
  -- `L m_c = L⁻² T`
  have hLS : (L : ℂ) • (pivotCoefficient L N E c : Module.End ℂ (tracelessSubmodule (Fin 2))) =
      ((L : ℂ) ^ 2)⁻¹ • (S : Module.End ℂ (tracelessSubmodule (Fin 2))) := by
    have hc : ((L : ℂ) ^ 2)⁻¹ * (L : ℂ) ^ 3 = L := by
      rw [show (L : ℂ) ^ 3 = (L : ℂ) ^ 2 * L by ring, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero 2 hL0), one_mul]
    rw [hS, ContinuousLinearMap.toLinearMap_smul, smul_smul, hd, hc]
  have hpos : (0 : ℝ) < (((L : ℝ) ^ 2)⁻¹) ^ 3 := by
    have : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
    positivity
  have hcast : (((L : ℂ) ^ 2)⁻¹) ^ 3 = (((((L : ℝ) ^ 2)⁻¹) ^ 3 : ℝ) : ℂ) := by push_cast; rfl
  rw [hLS, LinearMap.det_smul, hfin, hcast, Complex.arg_real_mul _ hpos]
  refine hargS.trans (le_of_eq ?_)
  push_cast
  ring

end Pivot

section Box

variable {ι : Type*} [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The box hypothesis of `levelBlockField_eq_expUnit_mul` at a bond whose end points have their
bare blocks in `Ξ`** (L38799–38800): every point of the integer box of the pair of blocks
`B^k(b₋) ∪ B^k(b₊)`, read on the bare torus, lies over `b₋` or over `b₊`
(`towerIndex_torusCast_eq_or_of_mem_box`). -/
theorem castSite_torusCast_mem_of_towerIndex {K k : ℕ} (hk : k ≤ K)
    {Ξ : Set (ι → ZMod (towerSize L N K))}
    {b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι}
    (hb : ∀ x, towerIndex L N K (K - k) x = b.site ∨
      towerIndex L N K (K - k) x = b.site + Pi.single b.dir 1 → x ∈ Ξ) :
    ∀ x ∈ integerBox (blockBoxLow (L ^ k) b.site) (blockBoxHigh (L ^ k) b.site b.dir (L ^ k)),
      castSite ι _ (towerSize L N K) (ZMod.torusCast (towerSize L N (K - k + k)) x) ∈ Ξ := by
  intro x hx
  have hT : towerSize L N (K - k + k) = towerSize L N K := congrArg (towerSize L N) (by omega)
  rw [castSite_torusCast_eq hT rfl]
  exact hb _ (towerIndex_torusCast_eq_or_of_mem_box (k := K) (i := K - k) (by omega)
    (by rw [show K - (K - k) = k by omega]; exact hx))

end Box

/-! ### The coarse links read by a regional form are covered by its region -/

section RegionalRead

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- `castSite` between two tori of the same size is injective. -/
theorem castSite_injective_of_eq {a b : ℕ} (h : a = b) : Function.Injective (castSite ι a b) := by
  subst h
  intro x y hxy
  rwa [castSite_self, castSite_self] at hxy

omit [LinearOrder ι] [NeZero L] [NeZero N] in
/-- `castSite` between two tori of the same size preserves the sup-norm torus distance. -/
theorem torusSupDist_castSite_of_eq {a b : ℕ} (h : a = b) (x y : ι → ZMod a) :
    ZMod.torusSupDist (castSite ι a b x) (castSite ι a b y) = ZMod.torusSupDist x y := by
  subst h
  rw [castSite_self, castSite_self]

omit [NeZero L] [NeZero N] in
/-- **A shift by `s` along one direction moves a point by at most `s`** in the sup-norm torus
distance. -/
theorem torusSupDist_add_single_natCast_le {T : ℕ} [NeZero T] (x : ι → ZMod T) (μ : ι)
    (s : ℕ) : ZMod.torusSupDist (x + Pi.single μ (s : ZMod T)) x ≤ s := by
  classical
  refine ZMod.torusSupDist_le_iff.2 fun ν ↦ ?_
  refine (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq
    (k := if ν = μ then (s : ℤ) else 0) ?_).trans ?_
  · by_cases h : ν = μ
    · subst h
      simp
    · simp [h]
  · split_ifs <;> simp

omit [NeZero N] in
/-- **A coarse link read by a regional form has an end point in `Θ′`** (L31320–31333): if its
double block meets the fine bonds incident to the blocks of `Θ′`, or its pivot does (odd `L`), or
`c₋ ∈ Θ′`, then `c₋ ∈ Θ′` or `c₊ ∈ Θ′` (`mem_doubleBlockLinks`, `torusBlockIndex_pivotLink_site`,
`torusBlockIndex_pivotLink_end`). -/
theorem site_mem_or_of_regionalRead (hL : Odd L) {P : ℕ} [NeZero P]
    {Θ' : Finset (ι → ZMod P)} {c : LatticeLink (ι → ZMod P) ι}
    (h : (∃ l ∈ doubleBlockLinks L P c, l ∈ blockIncidentLinks L P Θ') ∨
      pivotLink L P c ∈ blockIncidentLinks L P Θ' ∨ c.site ∈ Θ') :
    c.site ∈ Θ' ∨ c.site + Pi.single c.dir 1 ∈ Θ' := by
  rcases h with ⟨l, hl, hl'⟩ | h | h
  · obtain ⟨h₁, h₂⟩ := mem_doubleBlockLinks.1 hl
    rcases mem_blockIncidentLinks.1 hl' with h | h
    · rcases h₁ with e | e <;> rw [e] at h
      · exact Or.inl h
      · exact Or.inr h
    · rcases h₂ with e | e <;> rw [e] at h
      · exact Or.inl h
      · exact Or.inr h
  · rcases mem_blockIncidentLinks.1 h with h | h
    · rw [(torusBlockIndex_pivotLink_site hL c).1] at h
      exact Or.inl h
    · rw [show (pivotLink L P c).dir = c.dir from rfl, (torusBlockIndex_pivotLink_end hL c).1] at h
      exact Or.inr h
  · exact Or.inl h

/-- **A bare point over a neighbouring coarse site at distance `L^{k+1}`**: for `k < K`, if the bare
site `x` lies over `θ′` and `θ′ ∈ {θ, θ + e_μ}` or `θ = θ′ + e_μ`, then `x ∓ L^{k+1} e_μ` (or `x`)
lies over `θ`, at sup-norm torus distance at most `L^{k+1}` from `x`
(`towerIndex_add_single_pow`). -/
theorem exists_towerIndex_eq_torusSupDist_le {k : ℕ} (hk : k < K)
    {θ θ' : ι → ZMod (towerSize L N (K - (k + 1)))} {μ : ι}
    (hθ' : θ' = θ ∨ θ' = θ + Pi.single μ 1 ∨ θ = θ' + Pi.single μ 1)
    {x : BareSite ι L N K} (hx : towerIndex L N K (K - (k + 1)) x = θ') :
    ∃ x₁ : BareSite ι L N K, towerIndex L N K (K - (k + 1)) x₁ = θ ∧
      ZMod.torusSupDist x₁ x ≤ L ^ (k + 1) := by
  have hK : K - (K - (k + 1)) = k + 1 := by omega
  have hshift (y : BareSite ι L N K) :
      towerIndex L N K (K - (k + 1))
          (y + Pi.single μ ((L ^ (k + 1) : ℕ) : ZMod (towerSize L N K))) =
        towerIndex L N K (K - (k + 1)) y + Pi.single μ 1 := by
    have e := towerIndex_add_single_pow (L := L) (N := N) (k := K) (i := K - (k + 1))
      (by omega) y μ
    rwa [hK] at e
  rcases hθ' with rfl | rfl | h
  · exact ⟨x, hx, by simp⟩
  · have e := hshift (x - Pi.single μ ((L ^ (k + 1) : ℕ) : ZMod (towerSize L N K)))
    rw [sub_add_cancel, hx] at e
    have hd := torusSupDist_add_single_natCast_le
      (x - Pi.single μ ((L ^ (k + 1) : ℕ) : ZMod (towerSize L N K))) μ (L ^ (k + 1))
    rw [sub_add_cancel, ZMod.torusSupDist_comm] at hd
    exact ⟨_, (add_right_cancel e).symm, hd⟩
  · have e := hshift x
    rw [hx, ← h] at e
    exact ⟨_, e, torusSupDist_add_single_natCast_le x μ (L ^ (k + 1))⟩

/-- **The bare sites over the end points of a coarse link with an end point in `Θ′` lie in the
region** (L37666–37670; L31292–31298): for `k < K`, `R₁ 𝔐 ≥ L` and a region `Ξ` of bare sites, if
`θ ∈ Θ′` (`regionalCoarseSites`) and `θ′ ∈ {θ, θ + e_μ}` or `θ = θ′ + e_μ`, every bare site `x`
over `θ′` lies in `Ξ`. The point `x₁ = x ∓ L^{k+1} e_μ` lies over `θ`, hence its regional reading in
the `𝔯₁` stage `k + 1` (`mem_ruleTower_iff_mem_regionalCoarseSites`); `x` is at distance at most
`L^{k+1} ≤ R₁ 𝔐 L^k` from it, so the admission of that stage puts `x` in `Ω_k ⊆ Ω₀ = Ξ`. -/
theorem mem_of_towerIndex_eq_of_mem_regionalCoarseSites {k : ℕ} (hk : k < K) {𝔐 R₁ : ℕ}
    (hR : L ≤ R₁ * 𝔐) (Ξ : Finset (BareSite ι L N K))
    {θ θ' : ι → ZMod (towerSize L N (K - (k + 1)))}
    (hθ : θ ∈ regionalCoarseSites L N K k 𝔐 R₁ Ξ) {μ : ι}
    (hθ' : θ' = θ ∨ θ' = θ + Pi.single μ 1 ∨ θ = θ' + Pi.single μ 1)
    {x : BareSite ι L N K} (hx : towerIndex L N K (K - (k + 1)) x = θ') : x ∈ Ξ := by
  classical
  have hTT : towerSize L N K = towerSize L (towerSize L N (K - k)) k :=
    (congrArg (towerSize L N) (by omega)).trans (towerSize_add L N (K - k) k)
  have hK : K - (K - (k + 1)) = k + 1 := by omega
  have hread (y : BareSite ι L N K) :
      (fun μ ↦ ((((castSite ι _ (towerSize L (towerSize L N (K - k)) k) y) μ).val /
        L ^ (k + 1) : ℕ) : ZMod (towerSize L N (K - (k + 1))))) =
          towerIndex L N K (K - (k + 1)) y := by
    funext ν
    rw [val_castSite_of_eq hTT]
    change _ = (((y ν).val / L ^ (K - (K - (k + 1))) : ℕ) : ZMod (towerSize L N (K - (k + 1))))
    rw [hK]
  -- a bare point over `θ` at distance at most `L^{k+1}` from `x`
  obtain ⟨x₁, hx₁, hd⟩ := exists_towerIndex_eq_torusSupDist_le hk hθ' hx
  -- the regional reading of `x₁` lies in the stage `k + 1`
  have hw₁ : castSite ι _ (towerSize L (towerSize L N (K - k)) k) x₁ ∈
      ruleTower TowerRule.one L 𝔐 R₁ 0 0 (regionalSites L N K k Ξ) (k + 1) := by
    rw [mem_ruleTower_iff_mem_regionalCoarseSites hk, hread, hx₁]
    exact hθ
  -- the regional reading of `x` lies in `Ω_k`
  have hw : castSite ι _ (towerSize L (towerSize L N (K - k)) k) x ∈
      ruleTower TowerRule.one L 𝔐 R₁ 0 0 (regionalSites L N K k Ξ) k := by
    by_contra hnot
    have hadm := ((mem_ruleTower_succ.1 hw₁).2 _ fun _ ↦ rfl).2 _ hnot
    simp only [TowerRule.Admits, zero_add] at hadm
    rw [torusSupDist_castSite_of_eq hTT] at hadm
    have hLk : L ^ (k + 1) ≤ R₁ * 𝔐 * L ^ k := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hR
    omega
  have hsub (t : ℕ) : ruleTower TowerRule.one L 𝔐 R₁ 0 0 (regionalSites L N K k Ξ) t ⊆
      regionalSites L N K k Ξ := by
    induction t with
    | zero => exact subset_rfl
    | succ t ih => exact (ruleTower_succ_subset TowerRule.one L 𝔐 R₁ 0 0 _ t).trans ih
  obtain ⟨x'', hx'', he⟩ := Finset.mem_image.1 (hsub k hw)
  rwa [castSite_injective_of_eq hTT he] at hx''

end RegionalRead

namespace ConstructionData

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (D : ConstructionData ι (Fin 2)) [NeZero D.L]
  {N K : ℕ} [NeZero N]

/-- **The complex iterate is defined at the bonds read by the block average on a covered coarse
bond** (YM3 (II-41-62), parts 1–2, L38919–38927, at the domain of the pivot term, L38533–38545;
three directions, `G = SU(2)`, `L ≥ 2`, `N ≥ 3`, `k < K`): for `P ∈ 𝒬_{k+1}(Ξ; b₀, b₁, c₀)` with
`b₀ ≤ a_plain`, `b₁ ≤ c_plain` and a coarse bond `c` whose end points have their bare blocks in
`Ξ`, the bare field `𝐔 = e^{iη_{k+1}A′} U` is in the domain of the `k`-fold complex average at
every bond `l` read by the block average on `c` (`levelBlockField_eq_expUnit_mul`; the end points
of `l` lie in the blocks of `c₋`, `c₊`, `torusBlockIndex_mem_of_mem_blockAverageReadLinks`). -/
theorem complexLevelAverageDefined_of_mem_blockAverageReadLinks (hN : 3 ≤ N)
    (hd : Fintype.card ι = 3) (hL : 2 ≤ D.L) {o Bcg b₀ b₁ c₀ : ℝ} {k : ℕ} (hk : k < K)
    {Ξ : Set (BareSite ι D.L N K)}
    (hb₀ : b₀ ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (hb₁ : b₁ ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D o Bcg N K (k + 1) Ξ b₀ b₁ c₀)
    {c : LatticeLink (ι → ZMod (towerSize D.L N (K - (k + 1)))) ι}
    (hc : ∀ x, towerIndex D.L N K (K - (k + 1)) x = c.site ∨
      towerIndex D.L N K (K - (k + 1)) x = c.site + Pi.single c.dir 1 → x ∈ Ξ)
    {l : LatticeLink (ι → ZMod (D.L * towerSize D.L N (K - (k + 1)))) ι}
    (hl : l ∈ blockAverageReadLinks D.L (towerSize D.L N (K - (k + 1))) c) :
    complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) D.L N (K - k) k
      (fun l ↦ bareField (Fin 2) D.L k P (castLink _ (towerSize D.L N K) l))
      (castLink _ (towerSize D.L N (K - k)) l) := by
  have ha : K - k = K - (k + 1) + 1 := by omega
  obtain ⟨h₁, h₂⟩ := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl
  have hidx (y : ι → ZMod (D.L * towerSize D.L N (K - (k + 1)))) :
      towerIndex D.L N (K - k) (K - (k + 1)) (castSite ι _ (towerSize D.L N (K - k)) y) =
        torusBlockIndex D.L (towerSize D.L N (K - (k + 1))) y := by
    rw [towerIndex_castSite_succ ha le_rfl, towerIndex_self]
  refine (levelBlockField_eq_expUnit_mul D hN hd (by simp) hL hk.le hb₀ hb₁ hP
    (castSite_torusCast_mem_of_towerIndex hk.le fun x hx ↦ hc x ?_)).1
  rw [← towerIndex_towerIndex (k := K) (j := K - k) (i := K - (k + 1)) (by omega) (by omega)]
  rcases hx with hx | hx <;> rw [hx]
  · rw [show (castLink _ (towerSize D.L N (K - k)) l).site =
      castSite ι _ (towerSize D.L N (K - k)) l.site from rfl, hidx]
    exact h₁
  · rw [show (castLink _ (towerSize D.L N (K - k)) l).site + Pi.single
        (castLink _ (towerSize D.L N (K - k)) l).dir 1 =
      castSite ι _ (towerSize D.L N (K - k)) (l.site + Pi.single l.dir 1) from
        (castSite_add_single hk _ _).symm, hidx]
    exact h₂

/-- **The source domain of the pivot term at a covered coarse bond** (YM3_main.tex @5d883a6,
L38533–38568, the domain and branch check of `z_c(P) = -Log det (L m_c(𝓜^k 𝐔))` in the proof of
II-44-37, read through the chart hypothesis of (II-41-62), L38914–38934; `G = SU(2)`, three
directions, odd `L ≥ 2`, `N ≥ 3`, `k < K`): for `0 < a` below the four radii of
eq:potential-background-radius (L38915–38918, `a_P°`), `P ∈ 𝒬_{k+1}(Ξ; b₀, b₁, c₀)` with
`b₀, b₁ ≤ a`, and a coarse bond `c` whose end points have their bare blocks in `Ξ`: the complex
iterate `𝓜^k 𝐔` is defined at every bond read by the block average on `c`, `V = 𝓜^k 𝐔` lies in
`𝒪′_c`, and `|arg det (L m_c(V))| ≤ π/2` ("their product has argument at most `π/2` and avoids the
negative real axis", L38564–38565). -/
theorem pivotDomain_of_covered (hLo : Odd D.L) (hd : Fintype.card ι = 3) (hL : 2 ≤ D.L)
    (hN : 3 ≤ N) {o Bcg a b₀ b₁ c₀ : ℝ} (ho : 0 ≤ o) (hB : 0 ≤ Bcg) {k : ℕ} (hk : k < K)
    {Ξ : Set (BareSite ι D.L N K)} (ha : 0 < a)
    (ha₁ : a ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (ha₂ : a ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hac : a ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haς : a ≤ pivotChartRadius (Fintype.card ι) D.L /
      (2 * plainAverageConstant (Fintype.card ι) D.L + 8 * Real.pi))
    (hb₀ : b₀ ≤ a) (hb₁ : b₁ ≤ a) {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D o Bcg N K (k + 1) Ξ b₀ b₁ c₀)
    {c : LatticeLink (ι → ZMod (towerSize D.L N (K - (k + 1)))) ι}
    (hc : ∀ x, towerIndex D.L N K (K - (k + 1)) x = c.site ∨
      towerIndex D.L N K (K - (k + 1)) x = c.site + Pi.single c.dir 1 → x ∈ Ξ) :
    (∀ l ∈ blockAverageReadLinks D.L (towerSize D.L N (K - (k + 1))) c,
        complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) D.L N (K - k) k
          (fun l ↦ bareField (Fin 2) D.L k P (castLink _ (towerSize D.L N K) l))
          (castLink _ (towerSize D.L N (K - k)) l)) ∧
      stepBlockField (Fin 2) D.L N K k P ∈ complexBlockAverageDomain (Matrix (Fin 2) (Fin 2) ℂ)
        D.L (towerSize D.L N (K - (k + 1))) c ∧
      |(LinearMap.det ((D.L : ℂ) • (pivotCoefficient D.L _ (stepBlockField (Fin 2) D.L N K k P) c :
        Module.End ℂ (tracelessSubmodule (Fin 2))))).arg| ≤ Real.pi / 2 := by
  have hP' : P ∈ simpleDomain D o Bcg N K (k + 1) Ξ a a c₀ :=
    simpleDomain_mono ho hB le_rfl hb₀ hb₁ le_rfl hP
  obtain ⟨h, ã, hã, hςr, hVh⟩ := D.exists_gaugeTransform_stepBlockField_eq_expField_of_covered hd
    hL hN hk ha ha₁ ha₂ hac haς hP' hc
  have hr0 := averageLogRadius_pos (Fintype.card ι) D.L
  have hςr' : pivotChartRadius (Fintype.card ι) D.L ≤ averageLogRadius (Fintype.card ι) D.L :=
    (pivotChartRadius_le _ D.L).trans (by linarith)
  exact ⟨fun l hl ↦ D.complexLevelAverageDefined_of_mem_blockAverageReadLinks hN hd hL hk
      (hb₀.trans ha₁) (hb₁.trans ha₂) hP hc hl,
    mem_complexBlockAverageDomain_of_gaugeTransform_eq_on h hVh ((hã.trans hςr).trans hςr'),
    abs_arg_det_pivotCoefficient_le_of_gaugeTransform hLo hd c ⟨h, ã, hã.trans hςr, hVh⟩⟩

open Classical in
/-- **The coarse links read by a regional form are in the source domain of the step** (II-44-37,
L38493–38500: "The simple-domain bounds … put the level-`k` pair in `𝒫_{h,*}(Y)` for every nonempty
coarse `Y ⊂ X` … The all-meet construction … defines `𝖠_Y` from the data on `Y` itself"; `d = 3`,
odd `L ≥ 2`, `G = SU(2)`, `N ≥ 3`, `k < K`, `R₁ 𝔐 ≥ L`): for `P ∈ 𝒬_{k+1}(X; b₀, b₁, c₀)`,
`b₀, b₁ ≤ a ≤ a_P°`, a bare region `Ξ` inside `X` (the normalizer's `Y ⊆ X`, L38453–38457, or a
grain region of the Gaussian structure, L37666–37698) and a coarse link `c` read by the regional
form of the maximal tower over `Ξ` (its double block meets `𝔛(Θ)`, its pivot is in `𝔛(Θ)`, or
`c₋ ∈ Θ′`), the complex iterate is defined at the bonds read by the block average on `c` and
`𝓜^k 𝐔 ∈ 𝒪′_c`: the end points of `c` have their bare blocks in `Ξ` (`site_mem_or_of_regionalRead`,
`mem_of_towerIndex_eq_of_mem_regionalCoarseSites`), so `pivotDomain_of_covered` applies. -/
theorem regionalRead_domain (hLo : Odd D.L) (hd : Fintype.card ι = 3) (hL : 2 ≤ D.L)
    (hN : 3 ≤ N) {o Bcg a b₀ b₁ c₀ : ℝ} (ho : 0 ≤ o) (hB : 0 ≤ Bcg) {k : ℕ} (hk : k < K)
    (ha : 0 < a) (ha₁ : a ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (ha₂ : a ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hac : a ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haς : a ≤ pivotChartRadius (Fintype.card ι) D.L /
      (2 * plainAverageConstant (Fintype.card ι) D.L + 8 * Real.pi))
    (hb₀ : b₀ ≤ a) (hb₁ : b₁ ≤ a) (hR : D.L ≤ D.L ^ D.r₁' * D.𝔐)
    {X : Region ι D.L N K D.M (k + 1)} {Ξ : Finset (BareSite ι D.L N K)}
    (hΞ : ∀ x ∈ Ξ, x ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X)
    {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D o Bcg N K (k + 1)
      (LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X) b₀ b₁ c₀)
    {c : LatticeLink (ι → ZMod (towerSize D.L N (K - (k + 1)))) ι}
    (hc : (∃ l ∈ doubleBlockLinks D.L _ c, l ∈ blockIncidentLinks D.L
          (towerSize D.L N (K - (k + 1))) (regionalCoarseSites D.L N K k D.𝔐 (D.L ^ D.r₁')
            Ξ)) ∨
        pivotLink D.L _ c ∈ blockIncidentLinks D.L (towerSize D.L N (K - (k + 1)))
          (regionalCoarseSites D.L N K k D.𝔐 (D.L ^ D.r₁')
            Ξ) ∨
        c.site ∈ regionalCoarseSites D.L N K k D.𝔐 (D.L ^ D.r₁')
          Ξ) :
    (∀ l ∈ blockAverageReadLinks D.L (towerSize D.L N (K - (k + 1))) c,
        complexLevelAverageDefined (Matrix (Fin 2) (Fin 2) ℂ) D.L N (K - k) k
          (fun l ↦ bareField (Fin 2) D.L k P (castLink _ (towerSize D.L N K) l))
          (castLink _ (towerSize D.L N (K - k)) l)) ∧
      stepBlockField (Fin 2) D.L N K k P ∈ complexBlockAverageDomain
        (Matrix (Fin 2) (Fin 2) ℂ) D.L (towerSize D.L N (K - (k + 1))) c := by
  have hcov : ∀ x, towerIndex D.L N K (K - (k + 1)) x = c.site ∨
      towerIndex D.L N K (K - (k + 1)) x = c.site + Pi.single c.dir 1 →
        x ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X := by
    intro x hx
    have hY : x ∈ Ξ := by
      rcases site_mem_or_of_regionalRead hLo hc with hθ | hθ <;> rcases hx with h | h
      · exact mem_of_towerIndex_eq_of_mem_regionalCoarseSites hk hR _ hθ (μ := c.dir)
          (Or.inl h) rfl
      · exact mem_of_towerIndex_eq_of_mem_regionalCoarseSites hk hR _ hθ (μ := c.dir)
          (Or.inr (Or.inl h)) rfl
      · exact mem_of_towerIndex_eq_of_mem_regionalCoarseSites hk hR _ hθ (μ := c.dir)
          (Or.inr (Or.inr (by rw [h]))) rfl
      · exact mem_of_towerIndex_eq_of_mem_regionalCoarseSites hk hR _ hθ (μ := c.dir)
          (Or.inl h) rfl
    exact hΞ x hY
  have h := D.pivotDomain_of_covered hLo hd hL hN ho hB hk ha ha₁ ha₂ hac haς hb₀ hb₁ hP hcov
  exact ⟨h.1, h.2.1⟩

open Classical in
/-- **The pointed normalizer at the pairs of `P^𝔠` and `P` is conjugation real on the simple
domain where the regional forms are defined** (II-44-21, II-44-37 at a general pair, L38453–38457,
L38529–38531, L38573–38579; `d = 3`, odd `L ≥ 2`, `G = SU(2)`, `N ≥ 3`, `k < K`):
`normalizerPointed_succ_tripleConj_of_domain` with its pivot premises PROVED on
`𝒬_{k+1}(X; b₀, b₁, c₀)`, `b₀, b₁ ≤ a ≤ a_P°` (`pivotDomain_of_covered`: a pivot `c` of `X`,
`X = X(c)`, has its end points in cubes of `X`, `covered_of_cubeIndex_mem`). The core
`𝒰°_{k+1}(X; α₀, α₁, α₀)` lies in this simple domain (`analyticCoreTriple_subset_simpleDomain`;
(II-127-27), L42377–42381, at eq:actual-step-radii, L42237–42239, `ā = α`, L43730–43733, and
`a_P ≤ a_P°`, L39105–39107). The coarse-link premise is PROVED (`regionalRead_domain`, at
`R₁ ≥ L`, L2222–2223, so `R₁ 𝔐 ≥ L`). The remaining premise `hdom` is the existence of two of the
local maps of the maximal towers over the regions `S_N(b) ⊆ Y ⊆ X` (L19288–19290, L38493–38500):
the complex iterates at the tops (the ordered scalar mean `Q′`) and the physical constraint near
`0` (`Q`). -/
theorem normalizerPointed_succ_tripleConj_of_mem_simpleDomain {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hLo : Odd D.L) (hd : Fintype.card ι = 3) (hL : 2 ≤ D.L) (hN : 3 ≤ N)
    (γ Ca δa : ℝ) (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin 2)))
    {o Bcg a b₀ b₁ c₀ : ℝ} (ho : 0 ≤ o) (hB : 0 ≤ Bcg) {k : ℕ} (hk : k < K) (ha : 0 < a)
    (ha₁ : a ≤ plainAverageCurvatureRadius (Fintype.card ι) D.L)
    (ha₂ : a ≤ plainAveragePerturbationRadius (Fintype.card ι) D.L)
    (hac : a ≤ iteratedCurvatureRadius (Fintype.card ι) D.L)
    (haς : a ≤ pivotChartRadius (Fintype.card ι) D.L /
      (2 * plainAverageConstant (Fintype.card ι) D.L + 8 * Real.pi))
    (hb₀ : b₀ ≤ a) (hb₁ : b₁ ≤ a) (X : Region ι D.L N K D.M (k + 1))
    (z : ι → ZMod (towerSize D.L N (K - (k + 1)))) (g : ℝ)
    {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P ∈ simpleDomain D o Bcg N K (k + 1)
      (LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) X) b₀ b₁ c₀)
    (hR : D.L ≤ D.L ^ D.r₁' * D.𝔐)
    (hdom : ∀ b ∉ levelPivotLinks D.L N K k, ∀ Y ⊆ X,
      normalizerNeighbourhood D.L N K D.M k D.normalizerClearance b ⊆ Y →
      (∀ y : TopIndex ι D.L (towerSize D.L N (K - k)) k
          (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k (regionalSites D.L N K k
            (Finset.univ.filter
              (· ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) Y)))), ∃ μ : ι,
        finestComplexAverageDefined D.L (towerSize D.L N (K - k)) k y.1
          (fun l ↦ bareField (Fin 2) D.L k P (castLink _ (towerSize D.L N K) l)) ⟨y.2.1, μ⟩) ∧
      (∀ᶠ A in 𝓝 (0 : ↥(innerBonds (Pi.single · 1)
          (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k (regionalSites D.L N K k
            (Finset.univ.filter
              (· ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))) 0)) →
            tracelessSubmodule (Fin 2)),
        physicalConstraintDefined D.L (towerSize D.L N (K - k)) k
          (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k (regionalSites D.L N K k
            (Finset.univ.filter
              (· ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))))
          (fun l ↦ bareField (Fin 2) D.L k P (castLink _ (towerSize D.L N K) l)) A)) :
    normalizerPointed D N K γ Ca δa β (k + 1) X z g
        (triplePair (levelSpacing D.L (k + 1)) (tripleConj P)) =
      conj (normalizerPointed D N K γ Ca δa β (k + 1) X z g
        (triplePair (levelSpacing D.L (k + 1)) P)) := by
  have h₀ (c : LatticeLink (ι → ZMod (towerSize D.L N (K - (k + 1)))) ι)
      (hc : X = linkCubes D.L N K D.M (k + 1) c) :
      cubeIndex D.M (cubeCount (towerSize D.L N K) D.M D.L (k + 1)) c.site ∈ X := by
    rw [hc]
    exact Finset.mem_insert_self _ _
  have h₁ (c : LatticeLink (ι → ZMod (towerSize D.L N (K - (k + 1)))) ι)
      (hc : X = linkCubes D.L N K D.M (k + 1) c) :
      cubeIndex D.M (cubeCount (towerSize D.L N K) D.M D.L (k + 1))
        (c.site + Pi.single c.dir 1) ∈ X := by
    rw [hc]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hpiv := fun (c : LatticeLink (ι → ZMod (towerSize D.L N (K - (k + 1)))) ι)
      (hc : X = linkCubes D.L N K D.M (k + 1) c) ↦
    D.pivotDomain_of_covered hLo hd hL hN ho hB hk ha ha₁ ha₂ hac haς hb₀ hb₁ hP
      (D.covered_of_cubeIndex_mem hk (h₀ c hc) (h₁ c hc))
  refine normalizerPointed_succ_tripleConj_of_domain D N K γ Ca δa β hLo hd k X z g _
    (fun b hb Y hYX hNb ↦ ⟨(hdom b hb Y hYX hNb).1, (hdom b hb Y hYX hNb).2,
      fun c hc ↦ D.regionalRead_domain hLo hd hL hN ho hB hk ha ha₁ ha₂ hac haς hb₀ hb₁ hR
        (Ξ := Finset.univ.filter
          (· ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))
        (fun _ hx ↦ cubeSites_mono _ _ (Finset.coe_subset.2 hYX) (Finset.mem_filter.1 hx).2) hP
        hc⟩)
    (fun c hc ↦ (hpiv c hc).1) (fun c hc ↦ (hpiv c hc).2.1) fun c hc h ↦ ?_
  have h' : (LinearMap.det ((D.L : ℂ) • (pivotCoefficient D.L _
      (stepBlockField (Fin 2) D.L N K k P) c : Module.End ℂ (tracelessSubmodule (Fin 2))))).arg =
        Real.pi := h
  have := (hpiv c hc).2.2
  rw [h', abs_of_pos Real.pi_pos] at this
  linarith [Real.pi_pos]

open Classical in
/-- **Witness of the domain premise `hdom`** of
`normalizerPointed_succ_tripleConj_of_mem_simpleDomain`: at the vacuum triple `(1, 0, 0)` the bare
field is `1` (`bareField_vacuum`), whose complex iterates are defined at every link
(`finestComplexAverageDefined_one`) and whose physical constraint is defined near `0`
(`eventually_physicalConstraintDefined_one`, `L ≥ 2`). -/
theorem regionalLocalMaps_vacuum [Nonempty ι] (hL : 2 ≤ D.L) {k : ℕ}
    (X : Region ι D.L N K D.M (k + 1)) {P : Triple ι (Fin 2) (BareSite ι D.L N K)}
    (hP : P = (1, 0, 0)) :
    ∀ b ∉ levelPivotLinks D.L N K k, ∀ Y ⊆ X,
      normalizerNeighbourhood D.L N K D.M k D.normalizerClearance b ⊆ Y →
      (∀ y : TopIndex ι D.L (towerSize D.L N (K - k)) k
          (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k (regionalSites D.L N K k
            (Finset.univ.filter
              (· ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) Y)))), ∃ μ : ι,
        finestComplexAverageDefined D.L (towerSize D.L N (K - k)) k y.1
          (fun l ↦ bareField (Fin 2) D.L k P (castLink _ (towerSize D.L N K) l)) ⟨y.2.1, μ⟩) ∧
      (∀ᶠ A in 𝓝 (0 : ↥(innerBonds (Pi.single · 1)
          (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k (regionalSites D.L N K k
            (Finset.univ.filter
              (· ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))) 0)) →
            tracelessSubmodule (Fin 2)),
        physicalConstraintDefined D.L (towerSize D.L N (K - k)) k
          (maximalTower D.L D.𝔐 (D.L ^ D.r₁') (towerSize D.L N (K - k)) k (regionalSites D.L N K k
            (Finset.univ.filter
              (· ∈ LatticeGauge.domainSites (towerSize D.L N K) D.M D.L (k + 1) Y))))
          (fun l ↦ bareField (Fin 2) D.L k P (castLink _ (towerSize D.L N K) l)) A) := by
  subst hP
  have h1 (a : ℕ) : (fun l : LatticeLink (ι → ZMod a) ι ↦
      bareField (Fin 2) D.L k ((1, 0, 0) : Triple ι (Fin 2) (BareSite ι D.L N K))
        (castLink a (towerSize D.L N K) l)) = 1 := funext fun l ↦ by
    rw [bareField_vacuum]
    rfl
  intro b _ Y _ _
  refine ⟨fun y ↦ ⟨Classical.arbitrary ι, ?_⟩, ?_⟩
  · rw [h1]
    exact finestComplexAverageDefined_one _ _
  · rw [h1]
    exact eventually_physicalConstraintDefined_one _ _ _ hL _

end ConstructionData

end LatticeGauge.LargeField
