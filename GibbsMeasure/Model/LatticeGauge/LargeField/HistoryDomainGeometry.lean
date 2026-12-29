/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryEventCovariance

/-!
# The geometry of the history domains and the covariance of the history events

`YM3/YM3_main.tex` (upstream `5d883a6`), eq:history-first-domain, eq:history-step-domain
(L33677–33694) and §history-tests-proof (L33877–33912): the small-field domains of a history are
nested with margins — `Ω_{t+1}ᶜ ⊇ Ŷ^{∼8}` with `Ŷ` the `𝒫_{t+1}`-hull of `Z_t ⊇ (Ω_tᶜ)^{∼2}`, so a
site of `Ω_{t+1}` is more than `8 W_{t+1}` (bare units: `8 M Ř_{t+1} L^{t+1}`) from `Ω_tᶜ`, and the
first collar `Ω_0^◇ = Ω_1^∼` adds one cell of `𝒫_1`.

* `coarseCell_mem_cubeNbhd_of_torusSupDist_le`: sites within `a` cell sides lie in cells within `a`
  cells.
* `historyRegions_snd`, `historyRegions_fst_subset_snd` (`Ω_tᶜ ⊆ Z_t`, `cubeNbhd_two_subset_creation
  Stage`), `lt_torusSupDist_of_mem_domainSites_succ` (eq:history-step-domain: the margin
  `8 M Ř_{t+1} L^{t+1}`), `lt_torusSupDist_of_mem_domainSites_zero` (the first collar).
* `isSeparatedTower_collaredDomains`: **the collared label of every step is a separated tower**
  (YM3 L2253–2257 with `𝔐`, `R₁`), at the admitted constants and the standing assumption that the
  cells of `𝒫_t` tile the torus (eq:history-standing, L33561–33564).
* `collaredGeometry`: the inner-bond premises `hblk`, `hP`, `hS` of
  `gaugeTransform_mem_outcomeEvent_iff` at every collared label — "a site within `2L` of `Ω_t`
  lies in `Λ_k` [...] Consequently the bare blocks needed for the level-`k` averages on `𝔛_0` lie
  in `Ω_0^◇`" (L33896–33901).
* `historyEvent_residualGauge_iff`: **the premise `hE` of (II-5-73)** — the history events are
  invariant under the residual gauges (L33937–33950) — PROVED, at the admitted constants, the
  I-3-37 instance at `ω_M` and `M Ř_t L^t ∣ L^K N`; `sum_historyComplexMeasure_eq_of_domainCheck_
  fin_two`: (II-5-73) at `SU(2)`, `d ≤ 3`, with the domain check `hdom` as its only open premise.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (x : ℕ → ℝ) (N K : ℕ) [NeZero D.L] [NeZero N]

/-! ### Cells and distances -/

omit [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- **Sites within `a` cell sides lie in cells within `a` cells**
(`cubeIndex_image_cubeNbhd_subset`), when the cells of `𝒫_t` tile the bare torus. -/
theorem coarseCell_mem_cubeNbhd_of_torusSupDist_le {t : ℕ}
    (hn : D.M * D.cellLength x t * D.L ^ t ∣ towerSize D.L N K) {y z : BareSite ι D.L N K}
    {a : ℕ} (hyz : ZMod.torusSupDist y z ≤ a * (D.M * D.cellLength x t * D.L ^ t)) :
    D.coarseCell x (towerSize D.L N K) t y ∈
      cubeNbhd a {D.coarseCell x (towerSize D.L N K) t z} := by
  have hL : 0 < D.L := Nat.pos_of_ne_zero (NeZero.ne D.L)
  have hℓ : 0 < D.M * D.cellLength x t * D.L ^ t := by
    rw [cellLength_eq_pow, M_eq]
    positivity
  have hm : towerSize D.L N K = D.M * D.cellLength x t * D.L ^ t *
      cubeCount (towerSize D.L N K) (D.M * D.cellLength x t) D.L t := by
    unfold cubeCount
    exact (Nat.mul_div_cancel' hn).symm
  have h1 := mem_cubeNbhd_singleton_of_torusSupDist_le hyz
  have h2 := cubeIndex_image_cubeNbhd_subset (ι := ι) hℓ hm _ {z} ⟨y, h1, rfl⟩
  rw [Set.image_singleton] at h2
  refine cubeNbhd_mono_left ?_ _ h2
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hℓ).2 ?_)
  have : a * (D.M * D.cellLength x t * D.L ^ t) + (D.M * D.cellLength x t * D.L ^ t) - 1 <
      (a + 1) * (D.M * D.cellLength x t * D.L ^ t) := by
    rw [add_mul, one_mul]
    omega
  calc _ ≤ a * (D.M * D.cellLength x t * D.L ^ t) + (D.M * D.cellLength x t * D.L ^ t) - 1 := by
        omega
    _ < _ := this

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- **The coarse cells are unions of cubes of every side dividing their side.** -/
theorem coarseCell_eq_of_div_eq {n' t d : ℕ} (hd : d ∣ D.M * D.cellLength x t * D.L ^ t)
    {y z : ι → ZMod n'} (h : ∀ μ, (y μ).val / d = (z μ).val / d) :
    D.coarseCell x n' t y = D.coarseCell x n' t z := by
  obtain ⟨c, hc⟩ := hd
  funext μ
  simp only [coarseCell, physicalCell, cubeIndex]
  rw [hc, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h μ]

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- **The cell of a bare site is the cell of its site of level `t`** (`topCell` reads the sites of
level `t = k + 1` in cells of side `M Ř_t`). -/
theorem coarseCell_eq_topCell_towerIndex {k : ℕ} (hk : k < K) (z : BareSite ι D.L N K) :
    D.coarseCell x (towerSize D.L N K) (k + 1) z =
      D.topCell x N K k (towerIndex D.L N K (K - (k + 1)) z) := by
  have htow : towerIndex (ι := ι) D.L N K (K - (k + 1)) =
      cubeIndex (D.L ^ (k + 1)) (towerSize D.L N (K - (k + 1))) := by
    funext y μ
    simp only [towerIndex, cubeIndex, Nat.sub_sub_self (Nat.succ_le_of_lt hk)]
  have hm : towerSize D.L N K ≤ D.L ^ (k + 1) * towerSize D.L N (K - (k + 1)) := le_of_eq (by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add,
      Nat.add_sub_cancel' (Nat.succ_le_of_lt hk)])
  rw [htow, topCell, cubeIndex_cubeIndex hm]
  simp only [coarseCell, physicalCell]
  congr 1
  ring

/-! ### The regions of a history -/

omit [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- The output of step `m + 1` is the exploration of its own small-field complement. -/
theorem historyRegions_snd (h : D.HistoryRecord x N K) (m : ℕ) :
    (D.historyRegions x N K h m).2 =
      D.stepOutput x N K m (D.historyRegions x N K h m).1 (h.outcome m) := by
  cases m <;> rfl

omit [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- **`Ω_tᶜ ⊆ Z_t`** (II-4-27: `Z_t ⊇ (Ω_tᶜ)^{∼2}`, `cubeNbhd_two_subset_creationStage`). -/
theorem historyRegions_fst_subset_snd (h : D.HistoryRecord x N K) (m : ℕ) :
    (D.historyRegions x N K h m).1 ⊆ (D.historyRegions x N K h m).2 := by
  rw [D.historyRegions_snd x N K h m, stepOutput_eq_creationStage]
  exact (subset_cubeNbhd 2 _).trans
    (cubeNbhd_two_subset_creationStage (fun _ ↦ subset_rfl) _ _ _ _)

omit [Fintype n] [DecidableEq n] in
/-- **The margin of consecutive history domains** (YM3_main.tex eq:history-step-domain,
L33680–33694: `Ω_{t+1}ᶜ ⊇ Ŷ^{∼8}`, `Ŷ` the `𝒫_{t+1}`-hull of `Z_t ⊇ Ω_tᶜ`): a site of `Ω_{t+1}`
is more than `8 M Ř_{t+1} L^{t+1}` from every site outside `Ω_t` (`t = m + 1`), when the cells of
`𝒫_{t+1}` tile the bare torus. -/
theorem lt_torusSupDist_of_mem_domainSites_succ {m : ℕ}
    (hn : D.M * D.cellLength x (m + 2) * D.L ^ (m + 2) ∣ towerSize D.L N K)
    (h : D.HistoryRecord x N K) {y z : BareSite ι D.L N K}
    (hy : y ∈ D.domainSites x N K h (m + 1)) (hz : z ∉ D.domainSites x N K h m) :
    8 * (D.M * D.cellLength x (m + 2) * D.L ^ (m + 2)) < ZMod.torusSupDist y z := by
  by_contra hle
  have h1 := D.coarseCell_mem_cubeNbhd_of_torusSupDist_le x N K hn (not_lt.1 hle)
  have hz' : D.coarseCell x (towerSize D.L N K) (m + 1) z ∈ (D.historyRegions x N K h m).1 := by
    by_contra hc
    exact hz hc
  have hzY : D.coarseCell x (towerSize D.L N K) (m + 2) z ∈
      D.incomingCells x N K m (D.historyRegions x N K h m).2 :=
    ⟨z, D.historyRegions_fst_subset_snd x N K h m hz', rfl⟩
  refine hy ?_
  change D.coarseCell x (towerSize D.L N K) (m + 1 + 1) y ∈ (D.historyRegions x N K h (m + 1)).1
  change D.coarseCell x (towerSize D.L N K) (m + 2) y ∈
    (D.outcomeStep x N K (m + 1) ∅ (h.outcome (m + 1))).complementOf
      (D.incomingCells x N K m (D.historyRegions x N K h m).2)
  exact Or.inr (cubeNbhd_mono 8 (Set.singleton_subset_iff.2 hzY) h1)

omit [Fintype n] [DecidableEq n] in
/-- **The first collar** `Ω_0^◇ = Ω_1^∼` (II-10-32, L33685–33690): a site of `Ω_1` is more than one
cell side `M Ř_1 L` from every site outside `Ω_0^◇`. -/
theorem lt_torusSupDist_of_mem_domainSites_zero
    (hn : D.M * D.cellLength x 1 * D.L ^ 1 ∣ towerSize D.L N K) (h : D.HistoryRecord x N K)
    (i : ℕ) {y z : BareSite ι D.L N K} (hy : y ∈ D.domainSites x N K h 0)
    (hz : z ∉ D.collaredDomains x N K h i 0) :
    D.M * D.cellLength x 1 * D.L ^ 1 < ZMod.torusSupDist y z := by
  by_contra hle
  have h1 := D.coarseCell_mem_cubeNbhd_of_torusSupDist_le x N K hn (a := 1)
    (y := z) (z := y) (by rw [ZMod.torusSupDist_comm, one_mul]; exact not_lt.1 hle)
  refine hz ?_
  simp only [collaredDomains, siteFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact cubeNbhd_mono 1 (Set.singleton_subset_iff.2
    (show D.coarseCell x (towerSize D.L N K) (0 + 1) y ∈ D.historyDomain x N K h 0 from hy)) h1

/-! ### The collared labels are separated towers -/

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- `𝔐 ∣ M` under the admission (`𝔐′ ≤ m₁′`, `M ≥ L⁴ M₁`). -/
theorem 𝔐_dvd_M (hD : D.HistoryAdmission) : D.𝔐 ∣ D.M := by
  rw [𝔐_eq, M_eq]
  have hL : 1 < D.L := by linarith [hD.thirteen_le_L]
  have h2 : D.L ^ (4 + D.m₁') ≤ D.L ^ D.m' := by
    rw [pow_add, ← M_eq]
    exact hD.M₁_le_M
  have h1 := D.𝔐'_le_m₁' hD
  exact pow_dvd_pow D.L (by have := (Nat.pow_le_pow_iff_right hL).1 h2; omega)

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- `R₁ 𝔐 L^s + 1 ≤ M L^s` under the admission (`R₁ 𝔐 ≤ M₁ < M`). -/
theorem R₁𝔐_mul_pow_add_one_le (hD : D.HistoryAdmission) (s : ℕ) :
    D.L ^ D.r₁' * D.𝔐 * D.L ^ s + 1 ≤ D.M * D.L ^ s := by
  have hL : 2 ≤ D.L := by linarith [hD.thirteen_le_L]
  have h1 := hD.R₁𝔐_le_M₁
  have h2 := hD.M₁_le_M
  have h4 : 2 ≤ D.L ^ 4 := le_trans hL (Nat.le_self_pow (by norm_num) _)
  have hp : 0 < D.L ^ D.m₁' := pow_pos (by omega) _
  have hs : 1 ≤ D.L ^ s := Nat.one_le_pow _ _ (by omega)
  have h3 : D.L ^ D.r₁' * D.𝔐 + 1 ≤ D.M := by nlinarith
  calc D.L ^ D.r₁' * D.𝔐 * D.L ^ s + 1 ≤ (D.L ^ D.r₁' * D.𝔐 + 1) * D.L ^ s := by nlinarith
    _ ≤ D.M * D.L ^ s := Nat.mul_le_mul_right _ h3

omit [Fintype n] [DecidableEq n] in
/-- **The collared label of a step is a separated tower** (YM3 L2253–2257, with `𝔐` and
`R₁ = L^{r₁′}`): its members are unions of `𝔐 L^t`-cubes (the cells of `𝒫_t` and of `𝒫_1`), nested,
and a site of a member is more than `R₁ 𝔐 L^t + 1` from the complement of the previous one
(`lt_torusSupDist_of_mem_domainSites_succ`, `lt_torusSupDist_of_mem_domainSites_zero`); at the
admitted constants and `M Ř_{t+1} L^{t+1} ∣ L^K N` for `t ≤ i`. -/
theorem isSeparatedTower_collaredDomains (hD : D.HistoryAdmission) {i : ℕ}
    (hn : ∀ t ≤ i, D.M * D.cellLength x (t + 1) * D.L ^ (t + 1) ∣ towerSize D.L N K)
    (h : D.HistoryRecord x N K) :
    IsSeparatedTower ι (towerSize D.L N K) D.L D.𝔐 (D.L ^ D.r₁') 0 K
      (D.collaredDomains x N K h i) := by
  have hL : 1 ≤ D.L := by linarith [hD.thirteen_le_L]
  have hRs : ∀ s, 1 ≤ D.cellLength x s := fun s ↦ by
    rw [cellLength_eq_pow]; exact Nat.one_le_pow _ _ (by omega)
  have hmargin : ∀ t < K, ∀ y ∈ D.collaredDomains x N K h i (t + 1),
      ∀ z ∉ D.collaredDomains x N K h i t,
        D.L ^ D.r₁' * D.𝔐 * D.L ^ (0 + t) + 1 < ZMod.torusSupDist y z := by
    intro t _ y hy z hz
    rcases t with _ | m
    · simp only [collaredDomains, Nat.zero_le, ↓reduceIte, siteFinset, Finset.mem_filter,
        Finset.mem_univ, true_and] at hy
      have hM : D.M ≤ D.M * D.cellLength x 1 * D.L ^ 1 := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by have := hRs 1; omega) (by positivity))
      have key : D.L ^ D.r₁' * D.𝔐 * D.L ^ (0 + 0) + 1 ≤ D.M * D.cellLength x 1 * D.L ^ 1 := by
        have h0 := D.R₁𝔐_mul_pow_add_one_le hD 0
        simp only [pow_zero, mul_one] at h0
        rw [zero_add, pow_zero, mul_one]
        exact h0.trans hM
      exact lt_of_le_of_lt key (D.lt_torusSupDist_of_mem_domainSites_zero x N K
        (hn 0 (Nat.zero_le _)) h i hy hz)
    · by_cases hmi : m + 1 ≤ i
      · simp only [collaredDomains, hmi, ↓reduceIte, siteFinset, Finset.mem_filter,
          Finset.mem_univ, true_and] at hy
        have hz' : z ∉ D.domainSites x N K h m := fun hzm ↦ hz (by
          simp only [collaredDomains, (by omega : m ≤ i), ↓reduceIte, siteFinset,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact hzm)
        refine lt_of_le_of_lt ?_ (D.lt_torusSupDist_of_mem_domainSites_succ x N K
          (hn (m + 1) hmi) h hy hz')
        have h1 := D.R₁𝔐_mul_pow_add_one_le hD (m + 1)
        rw [zero_add]
        refine h1.trans ?_
        have h2 : D.M * D.L ^ (m + 1) ≤ D.M * D.cellLength x (m + 2) * D.L ^ (m + 2) := by
          rw [show m + 2 = m + 1 + 1 by ring, pow_succ]
          have := hRs (m + 1 + 1)
          calc D.M * D.L ^ (m + 1) ≤ D.M * D.L ^ (m + 1) * (D.cellLength x (m + 1 + 1) * D.L) :=
                Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
            _ = _ := by ring
        omega
      · simp [collaredDomains, hmi] at hy
  have hnest : ∀ t < K, D.collaredDomains x N K h i (t + 1) ⊆ D.collaredDomains x N K h i t := by
    intro t ht y hy
    by_contra hz
    have := hmargin t ht y hy y hz
    rw [ZMod.torusSupDist_self] at this
    omega
  have hdvd : ∀ m ≤ i, D.𝔐 * D.L ^ (m + 1) ∣ D.M * D.cellLength x (m + 1) * D.L ^ (m + 1) :=
    fun m _ ↦ mul_dvd_mul_right (dvd_mul_of_dvd_left (D.𝔐_dvd_M hD) _) _
  refine ⟨hnest, fun t _ ↦ ?_, hmargin⟩
  rcases t with _ | m
  · refine ⟨fun y hy z hz ↦ ?_, fun hd ↦ absurd (dvd_trans (by simpa using
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (D.𝔐_dvd_M hD) _) _ :
        D.𝔐 ∣ D.M * D.cellLength x 1 * D.L ^ 1)) (hn 0 (Nat.zero_le _))) hd⟩
    simp only [collaredDomains, siteFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_preimage] at hy ⊢
    rw [show D.coarseCell x (towerSize D.L N K) 1 z = D.coarseCell x (towerSize D.L N K) 1 y from
      D.coarseCell_eq_of_div_eq x (d := D.𝔐)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (D.𝔐_dvd_M hD) _) _)
        (fun μ ↦ by simpa using hz μ)]
    exact hy
  · by_cases hmi : m ≤ i
    · refine ⟨fun y hy z hz ↦ ?_, fun hd ↦ absurd ((hdvd m hmi).trans (hn m hmi)) (by
        simpa using hd)⟩
      simp only [collaredDomains, hmi, ↓reduceIte, siteFinset, Finset.mem_filter,
        Finset.mem_univ, true_and] at hy ⊢
      change D.coarseCell x (towerSize D.L N K) (m + 1) z ∈ D.historyDomain x N K h m
      rw [D.coarseCell_eq_of_div_eq x (hdvd m hmi) (fun μ ↦ by simpa using hz μ)]
      exact hy
    · refine ⟨fun y hy ↦ by simp [collaredDomains, hmi] at hy, fun _ ↦ ?_⟩
      simp [collaredDomains, hmi]

/-! ### The inner-bond premises of the collared labels -/

omit [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- A bare site is within `L^{K-m}` of the centre of its block of level `m`. -/
theorem torusSupDist_levelEmbedN_towerIndex_le {m : ℕ} (hm : m ≤ K) (w : BareSite ι D.L N K) :
    ZMod.torusSupDist w (levelEmbedN D.L N K m (towerIndex D.L N K m w)) ≤ D.L ^ (K - m) := by
  rw [ZMod.torusSupDist_le_iff]
  intro μ
  have h : towerIndex D.L N K m (levelEmbedN D.L N K m (towerIndex D.L N K m w)) μ =
      towerIndex D.L N K m w μ + ((0 : ℕ) : ZMod (towerSize D.L N m)) := by
    rw [towerIndex_levelEmbedN hm, Nat.cast_zero, add_zero]
  simpa using natAbs_valMinAbs_sub_le_of_towerIndex hm μ 0 h

omit [Fintype n] [DecidableEq n] in
/-- The centres of the two end points of a bond of level `m` are within `2 L^{K-m}`. -/
theorem torusSupDist_levelEmbedN_le_of_mem_linkEnds {m : ℕ} (hm : m ≤ K)
    {b : LatticeLink (ι → ZMod (towerSize D.L N m)) ι} {u u' : ι → ZMod (towerSize D.L N m)}
    (hu : u ∈ linkEnds b) (hu' : u' ∈ linkEnds b) :
    ZMod.torusSupDist (levelEmbedN D.L N K m u) (levelEmbedN D.L N K m u') ≤
      2 * D.L ^ (K - m) := by
  simp only [linkEnds, Finset.mem_insert, Finset.mem_singleton] at hu hu'
  rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl
  · simp [ZMod.torusSupDist_self]
  · exact D.torusSupDist_levelEmbedN_add_single_le N K hm _ _
  · rw [ZMod.torusSupDist_comm]
    exact D.torusSupDist_levelEmbedN_add_single_le N K hm _ _
  · simp [ZMod.torusSupDist_self]

omit [Fintype n] [DecidableEq n] in
/-- **The inner-bond premises of the collared label of every step** (YM3_main.tex L33896–33901:
"a site within `2L` of `Ω_t` lies in `Λ_k` [...] Consequently the bare blocks needed for the
level-`k` averages on `𝔛_0` lie in `Ω_0^◇`"): the reduced rows have their two-block links inner
(`mem_innerBonds_of_isSeparatedTower`, `isSeparatedTower_collaredDomains`), the blocks of the top
sites of `Ω_t` lie in `Ω_t ⊆ Ω_0^◇` (`coarseCell_eq_topCell_towerIndex`), and the bare blocks of
the end points of a bond incident to `Ω_t` are within `3 L^k < R₁ 𝔐 L^k` of `Ω_t`, hence in
`Ω_k`; at the admitted constants and `M Ř_{t+1} L^{t+1} ∣ L^K N` for `t ≤ i`. -/
theorem collaredGeometry (hD : D.HistoryAdmission) {i : ℕ} (hiK : i < K)
    (hn : ∀ t ≤ i, D.M * D.cellLength x (t + 1) * D.L ^ (t + 1) ∣ towerSize D.L N K)
    (h : D.HistoryRecord x N K) :
    (∀ (r : Fin (K + 1)) (c : ↥(reducedRows D.L N K (D.collaredDomains x N K h i) r))
        (l : LatticeLink (BareSite ι D.L N K) ι),
        (towerIndex D.L N K r l.site = c.1.site ∨
          towerIndex D.L N K r l.site = c.1.site + Pi.single c.1.dir 1) →
        (towerIndex D.L N K r (l.site + Pi.single l.dir 1) = c.1.site ∨
          towerIndex D.L N K r (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
        l ∈ innerBonds (Pi.single · 1) (D.collaredDomains x N K h i 0)) ∧
    (∀ y, D.topCell x N K i y ∈ D.historyDomain x N K h i →
        ∀ l : LatticeLink (BareSite ι D.L N K) ι,
        towerIndex D.L N K (K - (i + 1)) l.site = y →
        towerIndex D.L N K (K - (i + 1)) (l.site + Pi.single l.dir 1) = y →
        l ∈ innerBonds (Pi.single · 1) (D.collaredDomains x N K h i 0)) ∧
    (∀ b ∈ incidentLinks (D.levelCell x N K i ⁻¹' D.historyDomain x N K h i),
        ∀ l : LatticeLink (BareSite ι D.L N K) ι,
        (towerIndex D.L N K (K - i) l.site = b.site ∨
          towerIndex D.L N K (K - i) l.site = b.site + Pi.single b.dir 1) →
        (towerIndex D.L N K (K - i) (l.site + Pi.single l.dir 1) = b.site ∨
          towerIndex D.L N K (K - i) (l.site + Pi.single l.dir 1) =
            b.site + Pi.single b.dir 1) →
        l ∈ innerBonds (Pi.single · 1) (D.collaredDomains x N K h i 0)) := by
  have hsep := D.isSeparatedTower_collaredDomains x N K hD hn h
  have hL : 2 ≤ D.L := by linarith [hD.thirteen_le_L]
  have hR : 2 * D.L ≤ D.L ^ D.r₁' * D.𝔐 := by
    have := hD.sq_le_R₁𝔐
    nlinarith
  have hsub : ∀ t ≤ K, ∀ z ∈ D.collaredDomains x N K h i t,
      z ∈ D.collaredDomains x N K h i 0 := by
    intro t ht
    induction t with
    | zero => exact fun z hz ↦ hz
    | succ t ih => exact fun z hz ↦ ih (by omega) z (hsep.1 t (by omega) hz)
  have htop : ∀ z : BareSite ι D.L N K,
      D.topCell x N K i (towerIndex D.L N K (K - (i + 1)) z) ∈ D.historyDomain x N K h i →
      z ∈ D.collaredDomains x N K h i 0 := by
    intro z hz
    refine hsub (i + 1) (by omega) z ?_
    simp only [collaredDomains, le_refl, ↓reduceIte, siteFinset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    change D.coarseCell x (towerSize D.L N K) (i + 1) z ∈ D.historyDomain x N K h i
    rw [D.coarseCell_eq_topCell_towerIndex x N K hiK]
    exact hz
  refine ⟨mem_innerBonds_of_isSeparatedTower hsep hR, fun y hy l h1 h2 ↦ ?_,
    fun b hb l h1 h2 ↦ ?_⟩
  · exact (mem_innerBonds _).2 ⟨htop _ (h1 ▸ hy), htop _ (h2 ▸ hy)⟩
  · obtain ⟨y, hy, hyY⟩ := hb
    have hc : levelEmbedN D.L N K (K - i) y ∈ D.collaredDomains x N K h i (i + 1) := by
      simp only [collaredDomains, le_refl, ↓reduceIte, siteFinset, Finset.mem_filter,
        Finset.mem_univ, true_and]
      change D.coarseCell x (towerSize D.L N K) (i + 1) (levelEmbedN D.L N K (K - i) y) ∈
        D.historyDomain x N K h i
      rw [D.coarseCell_levelEmbedN x N K hiK.le y]
      exact hyY
    have hw : ∀ w : BareSite ι D.L N K, (towerIndex D.L N K (K - i) w = b.site ∨
        towerIndex D.L N K (K - i) w = b.site + Pi.single b.dir 1) →
        w ∈ D.collaredDomains x N K h i 0 := by
      intro w hw'
      refine hsub i hiK.le w ?_
      by_contra hwi
      have hm := hsep.2.2 i hiK _ hc w hwi
      have hu : towerIndex D.L N K (K - i) w ∈ linkEnds b := by
        simp only [linkEnds, Finset.mem_insert, Finset.mem_singleton]
        exact hw'
      have h3 := ZMod.torusSupDist_triangle (levelEmbedN D.L N K (K - i) y)
        (levelEmbedN D.L N K (K - i) (towerIndex D.L N K (K - i) w)) w
      have h4 := D.torusSupDist_levelEmbedN_le_of_mem_linkEnds N K (Nat.sub_le K i) hy hu
      have h5 := D.torusSupDist_levelEmbedN_towerIndex_le N K (Nat.sub_le K i) w
      rw [ZMod.torusSupDist_comm] at h5
      rw [Nat.sub_sub_self hiK.le] at h4 h5
      have h6 : 4 * D.L ^ i ≤ D.L ^ D.r₁' * D.𝔐 * D.L ^ (0 + i) := by
        rw [zero_add]
        have : 4 ≤ D.L ^ D.r₁' * D.𝔐 := by nlinarith
        exact Nat.mul_le_mul_right _ this
      omega
    exact (mem_innerBonds _).2 ⟨hw _ h1, hw _ h2⟩

/-! ### The covariance of the history events -/

/-- **The premise `hE` of (II-5-73)** (YM3_main.tex L33937–33950, "All outcome tests of step
`t ≤ n` are therefore invariant"): for every `j < k`, every `h′ ∈ ℋ_j`, every residual gauge of
step `j + 1` and every bare field, `U^r ∈ 𝟏_{h′} ↔ U ∈ 𝟏_{h′}` — PROVED
(`historyEvent_residualGauge_iff_of_collaredGeometry`, `collaredGeometry`), at the admitted
constants, the I-3-37 instance at `ω_M` (`hT`) and the standing assumption that the cells of
`𝒫_{i+1}` tile the torus for `i < k` (eq:history-standing, L33561–33564). -/
theorem historyEvent_residualGauge_iff (hD : D.HistoryAdmission)
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) {k : ℕ} (hk : k ≤ K)
    (hn : ∀ i < k, D.M * D.cellLength x (i + 1) * D.L ^ (i + 1) ∣ towerSize D.L N K) :
    ∀ j < k, ∀ h' : D.HistoryRecord x N K, D.IsHistory x N K j h' →
      ∀ (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
        (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
          Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n D.L N K),
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (D.residualGauge N K j P v) U ∈ D.historyEvent x N K h' j ↔
        U ∈ D.historyEvent x N K h' j :=
  D.historyEvent_residualGauge_iff_of_collaredGeometry x N K hD hT hk hn
    fun _ hj h' _ i hi ↦ D.collaredGeometry x N K hD (by omega)
      (fun t ht ↦ hn t (by omega)) h'

end ConstructionData

namespace ConstructionData

/-- **The premise `hE` of (II-5-73) at `SU(2)`, `d ≤ 3`** (YM3_main.tex L33937–33950; `G = SU(2)`,
L463): `historyEvent_residualGauge_iff` with the I-3-37 instance at `ω_M` discharged
(`isLieMeanThreshold_meanThreshold_fin_two`). -/
theorem historyEvent_residualGauge_iff_fin_two {ι : Type*} [Fintype ι] [LinearOrder ι]
    (D : ConstructionData ι (Fin 2)) (x : ℕ → ℝ) (N K : ℕ) [NeZero D.L] [NeZero N]
    (hd : Fintype.card ι ≤ 3) (hD : D.HistoryAdmission) {k : ℕ} (hk : k ≤ K)
    (hn : ∀ i < k, D.M * D.cellLength x (i + 1) * D.L ^ (i + 1) ∣ towerSize D.L N K) :
    ∀ j < k, ∀ h' : D.HistoryRecord x N K, D.IsHistory x N K j h' →
      ∀ (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
        (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
          Matrix.specialUnitaryGroup (Fin 2) ℂ) (U : LevelField ι (Fin 2) D.L N K),
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (D.residualGauge N K j P v) U ∈ D.historyEvent x N K h' j ↔
        U ∈ D.historyEvent x N K h' j :=
  D.historyEvent_residualGauge_iff x N K hD (isLieMeanThreshold_meanThreshold_fin_two hd) hk hn

open Classical in
/-- **(II-5-73) at `SU(2)`, `d ≤ 3`, reduced to the domain check** (YM3_main.tex (II-5-73),
L33857–33866): `sum_historyComplexMeasure_eq_of_historyEvent_fin_two` with its premise `hE` PROVED
(`historyEvent_residualGauge_iff_fin_two`); the only open premise is `hdom` (the domain check,
L34082–34093, through II-5-41 = I-10-97 and I-10-101, whose constant `c₂^SO` carries the source's
hypothesis `ε_j ≤ c₂^SO`; Divergences YM3-HIST-GEOMETRY). **Reduction** of (II-5-73), not the
source statement. -/
theorem sum_historyComplexMeasure_eq_of_domainCheck_fin_two {ι : Type*} [Fintype ι]
    [LinearOrder ι] (D : ConstructionData ι (Fin 2)) (x : ℕ → ℝ) (N K : ℕ) [NeZero D.L]
    [NeZero N] (hd : Fintype.card ι ≤ 3) (hD : D.HistoryAdmission) {k : ℕ} (hk : k ≤ K)
    (hx : ∀ i < k, 1 < x i)
    (hn : ∀ i < k, D.M * D.cellLength x (i + 1) * D.L ^ (i + 1) ∣ towerSize D.L N K)
    (hfin : ∀ j ≤ k, {h : D.HistoryRecord x N K | D.IsHistory x N K j h}.Finite)
    (hdom : ∀ j < k, ∀ h : D.HistoryRecord x N K, D.IsHistory x N K (j + 1) h →
      ∀ U ∈ D.historyEvent x N K h j, U ∈ D.plaquettePartEvent x N K (h.stepPart j) j →
      ∀ y ∈ noncentralSites D.L (towerSize D.L N (K - (j + 1))) (D.gaugeSites x N K h j),
        HasUniqueGroupMean (blockContours D.L (towerSize D.L N (K - (j + 1)))
          (stepField D.L N K j (D.blockField N K j U)) y))
    (ς : LevelField ι (Fin 2) D.L N K → ℂ) (hςm : Measurable ς) (hςb : ∃ C, ∀ U, ‖ς U‖ ≤ C)
    (hςu : ∀ (u : BareSite ι D.L N K → Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (U : LevelField ι (Fin 2) D.L N K),
      ς (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = ς U) :
    ∑ h ∈ (hfin k le_rfl).toFinset, D.historyComplexMeasure x N K h k ς =
      ((Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦
        specialUnitaryHaar (Fin 2)).withDensityᵥ ς).map (D.blockField N K k) :=
  D.sum_historyComplexMeasure_eq_of_historyEvent_fin_two x N K hd hD hk hx hn hfin
    (D.historyEvent_residualGauge_iff_fin_two x N K hd hD hk hn) hdom ς hςm hςb hςu

end ConstructionData

end LatticeGauge.LargeField
