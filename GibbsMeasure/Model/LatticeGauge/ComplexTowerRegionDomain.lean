/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRegionRelative
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCritical
public import GibbsMeasure.Model.LatticeGauge.TowerAxialSlice
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocal

/-!
# The regions of a link of a domain sequence (AVG-X (b), part 4)

T. Bałaban, CMP 99 (1985), 75, (1.3)–(1.6), (1.12)–(1.13): a link `b` of level `i < K` with an end
point `z` in `Λ_{K-i}` (`levelSites`) carries the datum `levelLogC A L N K Z i b`, which reads the
fine field in the cone of `b`. The cut tower of `ComplexTowerRegion` needs regions `Rg j`,
`i ≤ j ≤ K`, closed under the reading of one step. This file gives them for the domain sequences,
in the units of the finest torus.

* `domainRegion L N K i z R₀`: the sites `y` of level `j` (`i ≤ j ≤ K`) whose iterated block centre
  `levelEmbedN L N K j y` lies within `ρ_j = R₀ L^{K-i} + (R + 2) ∑_{i ≤ t < j} L^{K-1-t}` of
  `levelEmbedN L N K i z`, `R = coarsePlaquetteRadius ι L`. The radius grows by the reading
  radius of one step at each level (`mem_domainRegion_succ`: the regions are closed under one
  step, the hypothesis of `exists_regionLevelLogC_le`), and stays within
  `(R₀ + (R + 2)/(L - 1)) L^{K-i}` at the finest level (`torusDist_le_of_mem_domainRegion_top`).
* `torusDist_levelEmbed_le`: the iterated block centres from level `j` are `L^{K-j}`-Lipschitz;
  with `levelEmbedN_succ_torusBlockCenter` (`TowerAxialSlice`) this gives the closure.
* `mem_domain_of_torusDist_levelEmbedN_le`: **the cone lies in the next domain**. For a domain
  sequence with separation `ϱ`, the finest sites within `D L^{K-i}` of the iterated block centre of
  a site of `Λ_{K-i}` lie in `Ω_{K-i-1}` once `D L ≤ ϱ` (`IsDomainSequence.separated` with
  `dist_le_torusDist`).

**The separation.** `(R₀ + (R + 2)/(L - 1) + 2) L ≤ ϱ` is CMP 99 (1.4) with `ϱ = R M₁`,
`R` "a sufficiently large positive integer": some separation is needed
(`exists_isDomainSequence_mem_levelReadLinks_not_meets`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] {L N : ℕ} [NeZero L] [NeZero N]

/-! ### The iterated block centres -/

section Embed

/-- **The iterated block centres from level `j` are `L^{K-j}`-Lipschitz** for the `ℓ¹` torus
distance. -/
theorem torusDist_levelEmbed_le (K : ℕ) :
    ∀ (j : Fin (K + 1)) (y y' : ι → ZMod (towerSize L N j)),
      torusDist (levelEmbed L N K j y) (levelEmbed L N K j y') ≤
        (L : ℝ) ^ (K - j : ℕ) * torusDist y y' := by
  induction K with
  | zero =>
    intro j y y'
    obtain rfl : j = Fin.last 0 := Fin.ext (Nat.lt_one_iff.1 j.isLt)
    have e0 : 0 - ((Fin.last 0 : Fin (0 + 1)) : ℕ) = 0 := Nat.sub_self 0
    rw [levelEmbed_last_apply, levelEmbed_last_apply, e0, pow_zero, one_mul]
  | succ K ih =>
    intro j
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro y y'
      have e0 : K + 1 - ((Fin.last (K + 1) : Fin (K + 1 + 1)) : ℕ) = 0 := Nat.sub_self _
      rw [levelEmbed_last_apply, levelEmbed_last_apply, e0, pow_zero, one_mul]
    · intro y y'
      rw [levelEmbed_castSucc_apply, levelEmbed_castSucc_apply]
      have h1 := torusDist_torusBlockCenter_le (L := L) (N := towerSize L N K)
        (levelEmbed L N K j' y) (levelEmbed L N K j' y')
      have h2 := ih j' y y'
      have e : K + 1 - ((j'.castSucc : Fin (K + 2)) : ℕ) = (K - j') + 1 := by
        rw [Fin.val_castSucc]
        have := j'.isLt
        omega
      rw [e, pow_succ]
      calc _ ≤ L * torusDist (levelEmbed L N K j' y) (levelEmbed L N K j' y') := h1
        _ ≤ L * ((L : ℝ) ^ (K - j' : ℕ) * torusDist y y') :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg L)
        _ = _ := by ring

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem levelEmbedN_of_le {K j : ℕ} (hj : j ≤ K) (y : ι → ZMod (towerSize L N j)) :
    levelEmbedN L N K j y = levelEmbed L N K ⟨j, Nat.lt_succ_of_le hj⟩ y := by
  unfold levelEmbedN
  exact dite_eq_left (Nat.lt_succ_of_le hj)

/-- The iterated block centres from level `j ≤ K` in `ℕ`-indexed form. -/
theorem torusDist_levelEmbedN_le {K j : ℕ} (hj : j ≤ K) (y y' : ι → ZMod (towerSize L N j)) :
    torusDist (levelEmbedN L N K j y) (levelEmbedN L N K j y') ≤
      (L : ℝ) ^ (K - j : ℕ) * torusDist y y' := by
  rw [levelEmbedN_of_le hj, levelEmbedN_of_le hj]
  exact torusDist_levelEmbed_le K ⟨j, Nat.lt_succ_of_le hj⟩ y y'

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem levelEmbedN_self {K : ℕ} (y : ι → ZMod (towerSize L N K)) :
    levelEmbedN L N K K y = y := by
  rw [levelEmbedN_of_le le_rfl]
  exact levelEmbed_last_apply K y

end Embed

/-! ### The regions -/

section Region

variable (ι L) in
/-- The radius of the region of level `j`: `R₀ L^{K-i} + (R + 2) ∑_{i ≤ t < j} L^{K-1-t}`,
`R = coarsePlaquetteRadius ι L`. -/
noncomputable def domainRegionRadius (K i : ℕ) (R₀ : ℝ) (j : ℕ) : ℝ :=
  R₀ * (L : ℝ) ^ (K - i) +
    (coarsePlaquetteRadius ι L + 2) * ∑ t ∈ Ico i j, (L : ℝ) ^ (K - 1 - t)

variable (L N) in
/-- **The regions of a site `z` of level `i`**: the sites `y` of level `j`, `i ≤ j ≤ K`, whose
iterated block centre lies within `domainRegionRadius` of that of `z`, in the finest torus. -/
def domainRegion (K i : ℕ) (z : ι → ZMod (towerSize L N i)) (R₀ : ℝ) (j : ℕ) :
    Set (ι → ZMod (towerSize L N j)) :=
  {y | i ≤ j ∧ j ≤ K ∧ torusDist (levelEmbedN L N K j y) (levelEmbedN L N K i z) ≤
    domainRegionRadius ι L K i R₀ j}

omit [NeZero L] [NeZero N] in
/-- The site `z` lies in its region of level `i`. -/
theorem mem_domainRegion_self {K i : ℕ} (hi : i ≤ K) (z : ι → ZMod (towerSize L N i)) {R₀ : ℝ}
    (hR₀ : 0 ≤ R₀) : z ∈ domainRegion L N K i z R₀ i := by
  refine ⟨le_rfl, hi, ?_⟩
  rw [torusDist_self, domainRegionRadius, Ico_self, sum_empty, mul_zero, add_zero]
  positivity

/-- A site at distance at most `1` from `z` lies in the region of level `i` of `z` if `1 ≤ R₀`. -/
theorem mem_domainRegion_of_torusDist_le_one {K i : ℕ} (hi : i ≤ K)
    {z y : ι → ZMod (towerSize L N i)} (hy : torusDist y z ≤ 1) {R₀ : ℝ} (hR₀ : 1 ≤ R₀) :
    y ∈ domainRegion L N K i z R₀ i := by
  refine ⟨le_rfl, hi, (torusDist_levelEmbedN_le hi y z).trans ?_⟩
  rw [domainRegionRadius, Ico_self, sum_empty, mul_zero, add_zero]
  have hL : (0 : ℝ) ≤ (L : ℝ) ^ (K - i) := by positivity
  calc (L : ℝ) ^ (K - i) * torusDist y z ≤ (L : ℝ) ^ (K - i) * 1 :=
        mul_le_mul_of_nonneg_left hy hL
    _ ≤ R₀ * (L : ℝ) ^ (K - i) := by nlinarith

/-- **The regions are closed under one step**: the sites of level `j + 1` within `R + 2` of the
block centre of a site of the region of level `j < K` lie in the region of level `j + 1`. -/
theorem mem_domainRegion_succ {K i : ℕ} (z : ι → ZMod (towerSize L N i)) (R₀ : ℝ) {j : ℕ}
    (hj : j < K) {x : ι → ZMod (towerSize L N j)} (hx : x ∈ domainRegion L N K i z R₀ j)
    (y : ι → ZMod (towerSize L N (j + 1)))
    (hy : torusDist y (torusBlockCenter L (towerSize L N j) x) ≤ coarsePlaquetteRadius ι L + 2) :
    y ∈ domainRegion L N K i z R₀ (j + 1) := by
  obtain ⟨hij, -, hdx⟩ := hx
  refine ⟨by omega, by omega, ?_⟩
  have h1 := torusDist_levelEmbedN_le (L := L) (N := N) (K := K) (by omega : j + 1 ≤ K) y
    (torusBlockCenter L (towerSize L N j) x)
  rw [levelEmbedN_succ_torusBlockCenter hj] at h1
  have h2 := torusDist_triangle (levelEmbedN L N K (j + 1) y) (levelEmbedN L N K j x)
    (levelEmbedN L N K i z)
  have hsum : ∑ t ∈ Ico i (j + 1), (L : ℝ) ^ (K - 1 - t) =
      ∑ t ∈ Ico i j, (L : ℝ) ^ (K - 1 - t) + (L : ℝ) ^ (K - 1 - j) := sum_Ico_succ_top hij _
  have hexp : K - (j + 1) = K - 1 - j := by omega
  have hLp : (0 : ℝ) ≤ (L : ℝ) ^ (K - (j + 1)) := by positivity
  have h3 : (L : ℝ) ^ (K - (j + 1)) * torusDist y (torusBlockCenter L (towerSize L N j) x) ≤
      (L : ℝ) ^ (K - 1 - j) * (coarsePlaquetteRadius ι L + 2) := by
    rw [hexp] at hLp ⊢
    exact mul_le_mul_of_nonneg_left hy hLp
  rw [domainRegionRadius] at hdx ⊢
  rw [hsum]
  nlinarith

omit [NeZero L] [NeZero N] in
/-- **The region of the finest level stays within a uniform multiple of `L^{K-i}`**: for `L ≥ 2`,
`ρ_K ≤ (R₀ + (R + 2) / (L - 1)) L^{K-i}`. -/
theorem domainRegionRadius_top_le (hL : 2 ≤ L) {K i : ℕ} (hi : i ≤ K) (R₀ : ℝ) :
    domainRegionRadius ι L K i R₀ K ≤
      (R₀ + (coarsePlaquetteRadius ι L + 2) / (L - 1)) * (L : ℝ) ^ (K - i) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hsum : ∑ t ∈ Ico i K, (L : ℝ) ^ (K - 1 - t) = ∑ s ∈ range (K - i), (L : ℝ) ^ s := by
    rw [← Nat.Ico_zero_eq_range]
    refine sum_nbij' (fun t ↦ K - 1 - t) (fun s ↦ K - 1 - s) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_Ico] at ht ⊢
      omega
    · intro s hs
      simp only [mem_Ico] at hs ⊢
      omega
    · intro t ht
      simp only [mem_Ico] at ht
      omega
    · intro s hs
      simp only [mem_Ico] at hs
      omega
    · intro t _
      rfl
  have hgeom : (∑ s ∈ range (K - i), (L : ℝ) ^ s) * (L - 1) = (L : ℝ) ^ (K - i) - 1 :=
    geom_sum_mul _ _
  have hle : ∑ s ∈ range (K - i), (L : ℝ) ^ s ≤ (L : ℝ) ^ (K - i) / (L - 1) := by
    rw [le_div_iff₀ (by linarith), hgeom]
    linarith
  rw [domainRegionRadius, hsum]
  have hR : (0 : ℝ) ≤ coarsePlaquetteRadius ι L + 2 := by positivity
  calc R₀ * (L : ℝ) ^ (K - i) + (coarsePlaquetteRadius ι L + 2) * ∑ s ∈ range (K - i), (L : ℝ) ^ s
      ≤ R₀ * (L : ℝ) ^ (K - i) + (coarsePlaquetteRadius ι L + 2) * ((L : ℝ) ^ (K - i) / (L - 1)) :=
        by gcongr
    _ = _ := by ring

omit [NeZero L] [NeZero N] in
/-- The sites of the region of the finest level are within `ρ_K` of the iterated block centre of
`z`. -/
theorem torusDist_le_of_mem_domainRegion_top {K i : ℕ} {z : ι → ZMod (towerSize L N i)}
    {R₀ : ℝ} {y : ι → ZMod (towerSize L N K)} (hy : y ∈ domainRegion L N K i z R₀ K) :
    torusDist y (levelEmbedN L N K i z) ≤ domainRegionRadius ι L K i R₀ K := by
  have h := hy.2.2
  rwa [levelEmbedN_self] at h

end Region

/-! ### The cone lies in the next domain -/

section Domain

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

variable [LinearOrder ι] {M : ℕ} {ϱ : ℝ}

/-- **The iterated block centre of a site of `Λ_{K-i}` lies in `Ω_{K-i}`.** -/
theorem levelEmbedN_mem_of_mem_levelSites {K : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) {i : ℕ} (hi : i ≤ K) {z : ι → ZMod (towerSize L N i)}
    (hz : z ∈ levelSites L N K Ω i) : levelEmbedN L N K i z ∈ Ω (K - i) := by
  have hzz : towerIndex L N K i (levelEmbedN L N K i z) = z := towerIndex_levelEmbedN hi z
  have h := (mem_levelSites_towerIndex_iff hΩ hi (levelEmbedN L N K i z)).1 (by rw [hzz]; exact hz)
  exact (hΩ.mem_iff_le_layer (by omega) h.1).2 h.2.ge

/-- **The cone lies in the next domain**: for a domain sequence with separation `ϱ`, `i < K`, a
site `z` of `Λ_{K-i}` and `D L ≤ ϱ`, every finest site within `D L^{K-i}` of the iterated block
centre of `z` lies in `Ω_{K-i-1}`. -/
theorem mem_domain_of_torusDist_levelEmbedN_le {K : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω) {i : ℕ}
    (hi : i < K) {z : ι → ZMod (towerSize L N i)} (hz : z ∈ levelSites L N K Ω i) {D : ℝ}
    (hD : D * L ≤ ϱ) {y : ι → ZMod (towerSize L N K)}
    (hy : torusDist y (levelEmbedN L N K i z) ≤ D * (L : ℝ) ^ (K - i)) :
    y ∈ Ω (K - i - 1) := by
  have hzΩ := levelEmbedN_mem_of_mem_levelSites hΩ hi.le hz
  by_contra hyΩ
  have hK : K - i - 1 + 1 = K - i := by omega
  have hsep := hΩ.separated (K - i - 1) (by omega) y hyΩ (levelEmbedN L N K i z)
    (by rw [hK]; exact hzΩ)
  have hd := Multiscale.dist_le_torusDist (ι := ι) (n := towerSize L N K) y
    (levelEmbedN L N K i z)
  have hpow : (L : ℝ) ^ (K - i) = L * (L : ℝ) ^ (K - i - 1) := by
    rw [← pow_succ', hK]
  have hLp : (0 : ℝ) ≤ (L : ℝ) ^ (K - i - 1) := by positivity
  have : D * (L : ℝ) ^ (K - i) ≤ ϱ * (L : ℝ) ^ (K - i - 1) := by
    rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hD hLp
  linarith

end Domain

/-! ### The relative average on a domain sequence -/

section Relative

variable [LinearOrder ι] {M : ℕ} {ϱ : ℝ}

omit [NeZero N] in
/-- **The layered spacing on `Ω_j`**: a site of `Ω_j` has layer at least `j`, so its spacing
`L^{-layer}` is at most `L^{-j}`. -/
theorem levelSpacing_layer_le {K : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) {j : ℕ} (hj : j ≤ K) {x : ι → ZMod (towerSize L N K)}
    (hx : x ∈ Ω j) : levelSpacing L (Multiscale.layer K Ω x) ≤ levelSpacing L j := by
  have hx0 : x ∈ Ω 0 := hΩ.antitone_le (Nat.zero_le j) hj hx
  have hle : j ≤ Multiscale.layer K Ω x := (hΩ.mem_iff_le_layer hj hx0).1 hx
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  rw [levelSpacing, levelSpacing]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL1 hle)

omit [Fintype ι] [LinearOrder ι] [NeZero N] in
/-- One level coarser, the spacing is `L` times larger. -/
theorem levelSpacing_eq_mul_succ (j : ℕ) : levelSpacing L j = L * levelSpacing L (j + 1) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [levelSpacing, levelSpacing, pow_succ, mul_inv, ← mul_assoc, mul_comm (L : ℝ),
    mul_assoc, mul_inv_cancel₀ hL, mul_one]

variable {A : Type*} [CStarAlgebra A]

variable (A L) in
/-- **AVG-X on a domain sequence** (CMP 99 (1985), 75, (1.20) on the domains (1.3)–(1.6); CMP 98
Proposition 4): there are `r > 0` and `C`, depending on `d`, `L ≥ 2` and `A` only, such that for a
domain sequence with separation `(2 + (R + 2)/(L - 1)) L ≤ ϱ`, a link `b` of level `m < K` with an
end point in `Λ_{K-m}`, and a background `Z₀` and a field `W` bounded in the **layered** norms on
`Ω_{K-m-1}` (links and curls at the sites of layer `j` at most `r L^{-j}`, `r L^{-2j}`, resp.
`s L^{-j}`, `s L^{-2j}`, `s ≤ r`), the relative average of level `m` at `b` vanishes at `0`, is
analytic in the relative field, `‖Q(Z₀, W) b‖ ≤ C s` and `‖Q(Z₀, W) b - Q(Z₀, ·)′(0) W b‖ ≤ C s²`
(the units of level `m`). The cone of `b` lies in `Ω_{K-m-1}` (`domainRegion`,
`mem_domain_of_torusDist_levelEmbedN_le`), where the layered norms are constant-scale norms at the
spacing `L^{-(K-m)}` up to the factor `L` (`levelSpacing_layer_le`), and
`exists_relativeLevelLogC_region` applies with `σ = 1`. -/
theorem exists_relativeLevelLogC_domain (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N] (K M : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      (2 + (coarsePlaquetteRadius ι L + 2) / (L - 1)) * L ≤ ϱ →
      ∀ m : Fin (K + 1), (m : ℕ) < K →
      ∀ b : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        (b.site ∈ levelSites L N K Ω m ∨ b.site + Pi.single b.dir 1 ∈ levelSites L N K Ω m) →
      ∀ (Z₀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (s : ℝ), 0 < s → s ≤ r →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, l.site ∈ Ω (K - m - 1) →
        ‖Z₀ l‖ ≤ r * levelSpacing L (Multiscale.layer K Ω l.site)) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, p.site ∈ Ω (K - m - 1) →
        ‖curlC (Pi.single · 1) Z₀ p‖ ≤ r * levelSpacing L (Multiscale.layer K Ω p.site) ^ 2) →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, l.site ∈ Ω (K - m - 1) →
        ‖W l‖ ≤ s * levelSpacing L (Multiscale.layer K Ω l.site)) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, p.site ∈ Ω (K - m - 1) →
        ‖curlC (Pi.single · 1) W p‖ ≤ s * levelSpacing L (Multiscale.layer K Ω p.site) ^ 2) →
      relativeLevelLogC A L N K Z₀ 0 m b = 0 ∧
      AnalyticAt ℂ (fun W' ↦ relativeLevelLogC A L N K Z₀ W' m b) W ∧
      ‖relativeLevelLogC A L N K Z₀ W m b‖ ≤ C * s ∧
      ‖relativeLevelLogC A L N K Z₀ W m b -
        fderiv ℂ (fun W' ↦ relativeLevelLogC A L N K Z₀ W' m b) 0 W‖ ≤ C * s ^ 2 := by
  obtain ⟨rB, hrB, CB, hCB, hB⟩ := exists_relativeLevelLogC_region (ι := ι) A L hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hL0 : (0 : ℝ) < L := by linarith
  refine ⟨rB / L ^ 2, by positivity, CB * L ^ 4, by positivity,
    fun N _ K M ϱ Ω hΩ hN hϱ m hmK b hb Z₀ W s hs0 hsr hZl hZc hWl hWc ↦ ?_⟩
  -- the site of `Λ_{K-m}` and its regions
  obtain ⟨z, hz, hbz⟩ : ∃ z ∈ levelSites L N K Ω m, torusDist b.site z ≤ 1 := by
    rcases hb with h | h
    · exact ⟨b.site, h, by rw [torusDist_self]; norm_num⟩
    · exact ⟨_, h, torusDist_add_single_le b.site b.dir⟩
  obtain ⟨Rg, hRg⟩ : ∃ Rg : (j : ℕ) → Set (ι → ZMod (towerSize L N j)),
      Rg = domainRegion L N K m z 1 := ⟨_, rfl⟩
  have hRgm : b.site ∈ Rg m := hRg ▸ mem_domainRegion_of_torusDist_le_one (by omega) hbz le_rfl
  have hclos (j : ℕ) (_ : (m : ℕ) ≤ j) (hj : j < K) (x : ι → ZMod (towerSize L N j))
      (hx : x ∈ Rg j) (y : ι → ZMod (towerSize L N (j + 1)))
      (hy : torusDist y (torusBlockCenter L (towerSize L N j) x) ≤
        coarsePlaquetteRadius ι L + 2) : y ∈ Rg (j + 1) := by
    rw [hRg] at hx ⊢
    exact mem_domainRegion_succ z 1 hj hx y hy
  -- the spacing of the fine field
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = levelSpacing L (K - m) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη, levelSpacing]; positivity
  have hσ : (L : ℝ) ^ (K - m : ℕ) * η = 1 := by
    rw [hη, levelSpacing, mul_inv_cancel₀ (by positivity)]
  -- the cone lies in `Ω_{K-m-1}`
  have hcone (y w : ι → ZMod (towerSize L N K)) (hw : w ∈ Rg K) (hyw : torusDist y w ≤ 1) :
      y ∈ Ω (K - m - 1) := by
    rw [hRg] at hw
    have h1 := torusDist_le_of_mem_domainRegion_top hw
    have h2 := domainRegionRadius_top_le (ι := ι) hL (by omega : (m : ℕ) ≤ K) 1
    have h3 := torusDist_triangle y w (levelEmbedN L N K m z)
    have hp : (1 : ℝ) ≤ (L : ℝ) ^ (K - m) := one_le_pow₀ hL1
    refine mem_domain_of_torusDist_levelEmbedN_le hΩ hmK hz hϱ ?_
    have hc : 0 ≤ (coarsePlaquetteRadius ι L + 2 : ℝ) / (L - 1) := by
      have : (0 : ℝ) < L - 1 := by
        have : (2 : ℝ) ≤ L := by exact_mod_cast hL
        linarith
      positivity
    nlinarith
  -- the layered spacing on the cone
  have hlay (x : ι → ZMod (towerSize L N K)) (hx : x ∈ Ω (K - m - 1)) :
      levelSpacing L (Multiscale.layer K Ω x) ≤ L * η := by
    refine (levelSpacing_layer_le hΩ (by omega) hx).trans (le_of_eq ?_)
    rw [hη, levelSpacing_eq_mul_succ (L := L) (K - m - 1)]
    congr 3
    omega
  have hlay0 (x : ι → ZMod (towerSize L N K)) :
      0 ≤ levelSpacing L (Multiscale.layer K Ω x) := by rw [levelSpacing]; positivity
  have hS (l : LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (hl : l ∈ regionLinks (towerSize L N K) (Rg K)) : l.site ∈ Ω (K - m - 1) := by
    rcases hl with h | ⟨ν, h⟩
    · exact hcone l.site l.site h (by rw [torusDist_self]; norm_num)
    · refine hcone l.site _ h ?_
      have := torusDist_add_single_le (l.site - Pi.single ν 1) ν
      rw [sub_add_cancel, torusDist_comm] at this
      exact this
  have hP (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) (hp : p.site ∈ Rg K) :
      p.site ∈ Ω (K - m - 1) := hcone p.site p.site hp (by rw [torusDist_self]; norm_num)
  have hLL : (L : ℝ) ≤ L ^ 2 := by nlinarith
  have hrL : rB / L ^ 2 * L ≤ rB := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hLL hrB.le]
  have hrL2 : rB / L ^ 2 * L ^ 2 = rB := div_mul_cancel₀ _ (by positivity)
  -- the hypotheses of the region theorem
  have hZl' (l : LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (hl : l ∈ regionLinks (towerSize L N K) (Rg K)) : ‖Z₀ l‖ ≤ η * rB := by
    have h1 := hZl l (hS l hl)
    have h2 := mul_le_mul_of_nonneg_left (hlay l.site (hS l hl)) (by positivity : 0 ≤ rB / L ^ 2)
    nlinarith
  have hZc' (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) (hp : p.site ∈ Rg K) :
      ‖curlC (Pi.single · 1) Z₀ p‖ ≤ η ^ 2 * rB := by
    have h1 := hZc p (hP p hp)
    have h2 := pow_le_pow_left₀ (hlay0 p.site) (hlay p.site (hP p hp)) 2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ rB / L ^ 2)
    calc _ ≤ rB / L ^ 2 * levelSpacing L (Multiscale.layer K Ω p.site) ^ 2 := h1
      _ ≤ rB / L ^ 2 * (L * η) ^ 2 := h3
      _ = η ^ 2 * (rB / L ^ 2 * L ^ 2) := by ring
      _ = η ^ 2 * rB := by rw [hrL2]
  have hWl' (l : LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (hl : l ∈ regionLinks (towerSize L N K) (Rg K)) : ‖W l‖ ≤ η * (s * L ^ 2) := by
    have h1 := hWl l (hS l hl)
    have h2 := mul_le_mul_of_nonneg_left (hlay l.site (hS l hl)) hs0.le
    have h3 : s * (L * η) ≤ η * (s * L ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hLL (mul_nonneg hs0.le hη0.le)]
    linarith
  have hWc' (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) (hp : p.site ∈ Rg K) :
      ‖curlC (Pi.single · 1) W p‖ ≤ η ^ 2 * (s * L ^ 2) := by
    have h1 := hWc p (hP p hp)
    have h2 := pow_le_pow_left₀ (hlay0 p.site) (hlay p.site (hP p hp)) 2
    have h3 := mul_le_mul_of_nonneg_left h2 hs0.le
    calc _ ≤ s * levelSpacing L (Multiscale.layer K Ω p.site) ^ 2 := h1
      _ ≤ s * (L * η) ^ 2 := h3
      _ = η ^ 2 * (s * L ^ 2) := by ring
  have hs' : s * L ^ 2 ≤ rB := by
    have := mul_le_mul_of_nonneg_right hsr (by positivity : (0 : ℝ) ≤ L ^ 2)
    rwa [hrL2] at this
  obtain ⟨h0, han, h1, h2⟩ := hB N Rg hN K m ⟨b.site, hRgm⟩ hclos η hη0 hσ.le Z₀ W (s * L ^ 2)
    (by positivity) hs' hZl' hZc' hWl' hWc' b hRgm
  rw [hσ] at h1 h2
  have hL24 : (L : ℝ) ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  refine ⟨h0, han, h1.trans ?_, h2.trans (le_of_eq (by ring))⟩
  have := mul_le_mul_of_nonneg_left hL24 (mul_nonneg hCB hs0.le)
  linarith

end Relative

end LatticeGauge
