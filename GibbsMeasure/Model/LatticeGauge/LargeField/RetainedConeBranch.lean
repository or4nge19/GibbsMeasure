/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.RowLoopBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerCoverNaturality
public import GibbsMeasure.Model.LatticeGauge.LargeField.SeamDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassIteration

/-!
# Small loops on the cone of a retained bond

For a domain sequence of separation `ϱ ≥ 2 d L` and a retained bond `b` of level `i < K` (of layer
`j = K - i`), the computation of the average on `b` reads the finest field only over the two
blocks of the end points of `b`, which lie in `Ω_{j-1}`. A field whose plaquettes are within
`e L^{-2λ(p)}` of `1`, `λ(p)` the layer of the plaquette, therefore has, at every level `ℓ > i`,
its averaged plaquettes over those two blocks within `2 e L^{-2(ℓ-i-1)}` of `1` (CMP 98
Proposition 2 on the cone), and every loop of every row over them within `(2 (d + 1) L)² 2 e` of
`1`.

* `mem_of_towerIndex_mem_pair_of_mem_retainedBonds`: the two blocks of `b` lie in `Ω_{j-1}`;
* `exists_norm_plaquetteHolonomy_finestAverage_sub_one_le_of_mem_retainedBonds`: CMP 98
  Proposition 2 over the two blocks, along the profile;
* `exists_norm_pathHolonomy_blockLoopWord_finestAverage_sub_one_le_of_mem_retainedBonds`: the
  loops of every row over the two blocks.
-/

@[expose] public section

open Finset

namespace LatticeGauge

open LargeField Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **The two blocks of a retained bond lie in the previous domain** (CMP 99 (1985), 75, (1.4)):
on a domain sequence of separation `ϱ ≥ 2 d L`, for a retained bond `b` of level `i < K` (of layer
`j = K - i`), every finest site whose site of level `i` is an end point of `b` lies in
`Ω_{j-1}`. -/
theorem mem_of_towerIndex_mem_pair_of_mem_retainedBonds (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ) {i : Fin (K + 1)} (hi1 : (i : ℕ) + 1 ≤ K)
    {b : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hb : b ∈ retainedBonds L N K Ω i)
    {x : ι → ZMod (towerSize L N K)}
    (hx : towerIndex L N K i x = b.site ∨ towerIndex L N K i x = b.site + Pi.single b.dir 1) :
    x ∈ Ω (K - i - 1) := by
  have hL := NeZero.pos L
  have hidx : torusBlockIndex L (towerSize L N i) (towerIndex L N K ((i : ℕ) + 1) x) =
      towerIndex L N K i x := by
    rw [← LargeField.towerIndex_towerIndex (by omega : (i : ℕ) ≤ i + 1) hi1 x,
      towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl, towerIndex_self]
  obtain ⟨a, ha, haΩ⟩ : ∃ a, (a = b.site ∨ a = b.site + Pi.single b.dir 1) ∧
      a ∈ (Ω (K - i)).image (towerIndex L N K i) := by
    rcases (mem_retainedBonds.1 hb).1 with h | h
    · exact ⟨b.site, Or.inl rfl, mem_image_of_mem_levelSites hΩ h⟩
    · exact ⟨b.site + Pi.single b.dir 1, Or.inr rfl, mem_image_of_mem_levelSites hΩ h⟩
  obtain ⟨δ, hδ, hδa⟩ : ∃ δ : ι → ℤ, (∀ ν, |δ ν| ≤ 1) ∧
      a = torusBlockIndex L (towerSize L N i) (towerIndex L N K ((i : ℕ) + 1) x) +
        fun ν ↦ (δ ν : ZMod (towerSize L N i)) := by
    rw [hidx]
    rcases ha with rfl | rfl <;> rcases hx with hx | hx
    · exact ⟨0, fun ν ↦ by simp, by rw [hx]; funext ν; simp⟩
    · refine ⟨Pi.single b.dir (-1), fun ν ↦ ?_, ?_⟩
      · by_cases hν : ν = b.dir <;> simp [hν]
      · rw [hx]
        funext ν
        by_cases hν : ν = b.dir <;> simp [Pi.single_apply, hν]
    · refine ⟨Pi.single b.dir 1, fun ν ↦ ?_, ?_⟩
      · by_cases hν : ν = b.dir <;> simp [hν]
      · rw [hx]
        funext ν
        by_cases hν : ν = b.dir <;> simp [Pi.single_apply, hν]
    · exact ⟨0, fun ν ↦ by simp, by rw [hx]; funext ν; simp⟩
  have hcorner := towerCorner_mem_of_eq_torusBlockIndex_add hΩ hϱ hi1 haΩ hδ hδa
  have e : K - (i : ℕ) - 1 = K - ((i : ℕ) + 1) := by omega
  rw [e] at hcorner ⊢
  refine hΩ.mem_of_blockCorner_eq hL (Nat.sub_le _ _) ?_ hcorner
  rw [← towerIndex_eq_iff hi1, towerIndex_towerCorner hi1]

section Profile

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- The curvature bound on a plaquette cone needs only the minimum side of the
averaging rule. Lift the plaquette to period three times as large, where the four
corners separate. Reduction takes its entire read cone into the original cone. -/
theorem IsBlockAverage.exists_norm_plaquetteHolonomy_finestAverage_le_of_cone {M₀ : ℕ}
    (hL : 2 ≤ L)
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N] (K i₀ : ℕ), i₀ ≤ K →
      M₀ ≤ towerSize L N i₀ →
      ∀ (U : LevelField ι n L N K) (α₀ : ℝ), 0 ≤ α₀ → C₀ * α₀ ≤ 1 / 3 → 2 * α₀ ≤ ϖ₀ →
      ∀ p₀ : LatticePlaquette (ι → ZMod (towerSize L N i₀)) ι,
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∀ x ∈ q.corners (Pi.single · 1), towerIndex L N K i₀ x ∈ p₀.corners (Pi.single · 1)) →
          ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ α₀ / (L : ℝ) ^ (2 * (K - i₀))) →
      ‖((plaquetteHolonomy (Pi.single · 1)
          (fun b ↦ finestAverage L N i₀ U b fun j (V : LevelField ι n L N (j + 1)) ↦
            𝓐 (towerSize L N j) V) p₀ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ α₀ + 2 * C₀ * α₀ ^ 2 ∧
        α₀ + 2 * C₀ * α₀ ^ 2 ≤ 2 * α₀ := by
  obtain ⟨C, w, hC, hw, H⟩ :=
    h𝓐.exists_norm_plaquetteHolonomy_finestAverage_sub_one_le_two_mul hL
  refine ⟨C, w, hC, hw, ?_⟩
  intro N _ K i hiK hm U α₀ hα0 hCα hϖα p hfine
  -- Lift just this plaquette. The four corners may coincide after reduction.
  have hd : N ∣ 3 * N := dvd_mul_left _ _
  let π := fun j ↦ torusReduce ι (towerSize_dvd_towerSize (L := L) hd j)
  have h3 : 3 ≤ towerSize L (3 * N) i :=
    le_towerSize_of_le (i₀ := 0) (Nat.le_mul_of_pos_right _ (NeZero.pos N)) (Nat.zero_le _)
  obtain ⟨y, hy⟩ := Multiscale.exists_torusReduce_eq (towerSize_dvd_towerSize hd i) p.site
  let p' : LatticePlaquette (ι → ZMod (towerSize L (3 * N) i)) ι :=
    ⟨y, p.dir1, p.dir2, p.dir1_lt_dir2⟩
  have hp' : (⟨π i p'.site, p'.dir1, p'.dir2, p'.dir1_lt_dir2⟩ :
      LatticePlaquette (ι → ZMod (towerSize L N i)) ι) = p := by
    change (⟨π i y, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : LatticePlaquette _ ι) = p
    rw [show π i y = p.site from hy]
  have hc := (LatticePlaquette.corners_subset_preimage_iff (π i) (torusReduce_single _)
    p' (p.corners (Pi.single · 1))).2 (by rw [hp'])
  have key := H (3 * N) K i hiK
    (le_trans hm (by
      rw [towerSize_eq, towerSize_eq]
      exact Nat.mul_le_mul_left _ (by omega))) h3
    (fun l ↦ U ⟨π K l.site, l.dir⟩) α₀ hα0 hCα hϖα p'
    fun q hq ↦ by
      rw [plaquetteHolonomy_comp_map (π K) (torusReduce_single _) U q]
      apply hfine
      apply (LatticePlaquette.corners_subset_preimage_iff (π K) (torusReduce_single _) q
        (towerIndex L N K i ⁻¹' p.corners (Pi.single · 1))).1
      intro x hx
      change towerIndex L N K i (π K x) ∈ p.corners (Pi.single · 1)
      rw [show towerIndex L N K i (π K x) = π i (towerIndex L (3 * N) K i x) from
        (torusReduce_towerIndex hd hiK x).symm]
      exact hc (hq x hx)
  have hav := h𝓐.finestAverage_comp_torusReduce hd hm U le_rfl hiK
  rw [hav, plaquetteHolonomy_comp_map (π i) (torusReduce_single _)
    (fun b ↦ finestAverage L N i U b fun j ↦ 𝓐 (towerSize L N j)) p', hp'] at key
  exact key

open scoped Matrix.Norms.L2Operator in
/-- **CMP 98 Proposition 2 on the two blocks of a retained bond** (T. Bałaban, CMP 98 (1985), 17,
(54) with the locality remark after it, along the profile `e L^{-2λ}` of the regularity class):
there are `C₀ ≥ 0`, `ϖ₀ > 0` (those of (51) for the double-contour average, chosen before the
torus) such that on a domain sequence of separation `ϱ ≥ 2 d L`, if
every finest plaquette `q` of `U` is within `e L^{-2λ(q)}` of `1` (`λ` the layer, `C₀ e ≤ 1/3`,
`2 e ≤ ϖ₀`), then for a retained bond `b` of level `i` and every level `ℓ ∈ (i, K]`, every
plaquette of the average on level `ℓ` with its corners over the end points of `b` is within
`2 e L^{-2(ℓ-i-1)}` of `1`. -/
theorem exists_norm_plaquetteHolonomy_finestAverage_sub_one_le_of_mem_retainedBonds
    (hL : 2 ≤ L) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N] (K M : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ (U : LevelField ι n L N K) (e : ℝ), 0 ≤ e → C₀ * e ≤ 1 / 3 → 2 * e ≤ ϖ₀ →
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ e * levelSpacing L (plaquetteLayer (Pi.single · 1) K Ω q) ^ 2) →
      ∀ (i : Fin (K + 1)) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι),
        b ∈ retainedBonds L N K Ω i → ∀ ℓ, (i : ℕ) < ℓ → ℓ ≤ K →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N ℓ)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N ℓ i x = b.site ∨
          towerIndex L N ℓ i x = b.site + Pi.single b.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) (fun c ↦ finestAverage L N ℓ U c) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          2 * (e / (L : ℝ) ^ (2 * (ℓ - i - 1))) := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, H⟩ :=
    (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := ι) (n := n)
      (L := L)).exists_norm_plaquetteHolonomy_finestAverage_le_of_cone hL
  refine ⟨C₀, ϖ₀, hC₀, hϖ₀,
    fun N _ K M ϱ Ω hΩ hϱ U e he hCe hϖe hU i b hb ℓ hiℓ hℓK p hp ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  set α₀ : ℝ := e / (L : ℝ) ^ (2 * (ℓ - i - 1)) with hα₀
  have hα0 : 0 ≤ α₀ := by positivity
  have hαe : α₀ ≤ e := div_le_self he (one_le_pow₀ hL1)
  have hCα : C₀ * α₀ ≤ 1 / 3 := (mul_le_mul_of_nonneg_left hαe hC₀).trans hCe
  have hϖα : 2 * α₀ ≤ ϖ₀ := by linarith
  have hexp : 2 * (ℓ - i - 1) + 2 * (K - ℓ) = (K - i - 1) * 2 := by omega
  have heq : e * levelSpacing L (K - i - 1) ^ 2 = α₀ / (L : ℝ) ^ (2 * (K - ℓ)) := by
    rw [levelSpacing, hα₀, div_div, ← pow_add, hexp, pow_mul, inv_pow, div_eq_mul_inv]
  have hfine : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∀ x ∈ q.corners (Pi.single · 1), towerIndex L N K ℓ x ∈ p.corners (Pi.single · 1)) →
        ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ α₀ / (L : ℝ) ^ (2 * (K - ℓ)) := by
    intro q hq
    have hq0 := hq q.site ⟨⟨q.site, q.dir1⟩, LatticePlaquette.mem_links.2 (Or.inl rfl),
      Or.inl rfl⟩
    have hpair := hp _ hq0
    rw [LargeField.towerIndex_towerIndex hiℓ.le hℓK] at hpair
    have hsite : q.site ∈ Ω (K - i - 1) :=
      mem_of_towerIndex_mem_pair_of_mem_retainedBonds hΩ hϱ (by omega) hb hpair
    have hlay : K - i - 1 ≤ plaquetteLayer (Pi.single · 1) K Ω q :=
      le_plaquetteLayer_of_mem _ (by omega) (Or.inl hsite)
    have hls : levelSpacing L (plaquetteLayer (Pi.single · 1) K Ω q) ≤
        levelSpacing L (K - i - 1) := levelSpacing_anti (by omega) hlay
    have hls0 := (levelSpacing_pos (NeZero.pos L) (plaquetteLayer (Pi.single · 1) K Ω q)).le
    calc _ ≤ e * levelSpacing L (plaquetteLayer (Pi.single · 1) K Ω q) ^ 2 := hU q
      _ ≤ e * levelSpacing L (K - i - 1) ^ 2 := by gcongr
      _ = _ := heq
  have hh := H N K ℓ hℓK NeZero.one_le U α₀ hα0 hCα hϖα p hfine
  exact hh.1.trans hh.2

open scoped Matrix.Norms.L2Operator in
/-- **The branch condition on the cone of a retained bond** (manuscript branch.tex:85–87, "the
branch condition for every active row and all its dependencies"): with the constants of
`exists_norm_plaquetteHolonomy_finestAverage_sub_one_le_of_mem_retainedBonds`, for a retained bond
`b` of level `i`, every level `ℓ ∈ [i, K)` and every link `c` of level `ℓ` with both end points
over the end points of `b`, every loop of the row of `c`, at the average of level `ℓ + 1`, is
within `(2 (d + 1) L)² 2 e` of `1` (`norm_pathHolonomy_blockLoopWord_sub_one_le_of_twoBlocks`). -/
theorem exists_norm_pathHolonomy_blockLoopWord_finestAverage_sub_one_le_of_mem_retainedBonds
    (hL : 2 ≤ L) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N] (K M : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ (U : LevelField ι n L N K) (e : ℝ), 0 ≤ e → C₀ * e ≤ 1 / 3 → 2 * e ≤ ϖ₀ →
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ e * levelSpacing L (plaquetteLayer (Pi.single · 1) K Ω q) ^ 2) →
      ∀ (i : Fin (K + 1)) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι),
        b ∈ retainedBonds L N K Ω i → ∀ ℓ, (i : ℕ) ≤ ℓ → ℓ < K →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N ℓ)) ι,
        (towerIndex L N ℓ i c.site = b.site ∨
          towerIndex L N ℓ i c.site = b.site + Pi.single b.dir 1) →
        (towerIndex L N ℓ i (c.site + Pi.single c.dir 1) = b.site ∨
          towerIndex L N ℓ i (c.site + Pi.single c.dir 1) = b.site + Pi.single b.dir 1) →
      ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1)
          (toUnitaryField (L := L) (N := towerSize L N ℓ)
            fun l ↦ finestAverage L N (ℓ + 1) U l)
          (torusBlockCenter L (towerSize L N ℓ) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * (2 * e) := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, H⟩ :=
    exists_norm_plaquetteHolonomy_finestAverage_sub_one_le_of_mem_retainedBonds (ι := ι)
      (n := n) hL
  refine ⟨C₀, ϖ₀, hC₀, hϖ₀,
    fun N _ K M ϱ Ω hΩ hϱ U e he hCe hϖe hU i b hb ℓ hiℓ hℓK c hc hc' t ht ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  refine norm_pathHolonomy_blockLoopWord_sub_one_le_of_twoBlocks (M := towerSize L N ℓ) _ c
    (δ := 2 * e) (by positivity) (fun p hp ↦ ?_) ht
  have key : ∀ (V : LatticeLink (ι → ZMod (L * towerSize L N ℓ)) ι →
      Matrix.specialUnitaryGroup n ℂ) (q : LatticePlaquette (ι → ZMod (L * towerSize L N ℓ)) ι),
      ((plaquetteHolonomy (Pi.single · 1) (toUnitaryField V) q : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) =
      ((plaquetteHolonomy (Pi.single · 1) V q : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) := fun V q ↦ by
    rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy,
      pathHolonomy_toUnitaryField]
    rfl
  have hcoe := key (fun l ↦ finestAverage L N (ℓ + 1) U l) p
  have hpb : ∀ x ∈ p.corners (Pi.single · 1), towerIndex L N (ℓ + 1) i x = b.site ∨
      towerIndex L N (ℓ + 1) i x = b.site + Pi.single b.dir 1 := by
    intro x hx
    have hxe := towerIndex_succ_eq_towerIndex_torusBlockIndex (L := L) (N := N) hiℓ x
    rw [hxe]
    rcases hp x hx with h' | h' <;> rw [h']
    exacts [hc, hc']
  have h := H N K M ϱ Ω hΩ hϱ U e he hCe hϖe hU i b hb (ℓ + 1) (by omega) (by omega) p hpb
  refine (le_of_eq (congrArg (fun z ↦ ‖z - 1‖) hcoe)).trans (h.trans ?_)
  have : e / (L : ℝ) ^ (2 * (ℓ + 1 - i - 1)) ≤ e := div_le_self he (one_le_pow₀ hL1)
  linarith

open scoped Matrix.Norms.L2Operator in
/-- For any prescribed loop radius, one plaquette threshold works simultaneously on every
retained cone, independently of the depth, the torus and the domain sequence. -/
theorem exists_norm_pathHolonomy_blockLoopWord_finestAverage_sub_one_lt_of_mem_retainedBonds
    (hL : 2 ≤ L) {r : ℝ} (hr : 0 < r) :
    ∃ e₀ > 0, ∀ (N : ℕ) [NeZero N] (K M : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ (U : LevelField ι n L N K) (e : ℝ), 0 ≤ e → e ≤ e₀ →
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ e * levelSpacing L (plaquetteLayer (Pi.single · 1) K Ω q) ^ 2) →
      ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      ∀ ℓ, (i : ℕ) ≤ ℓ → ℓ < K →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N ℓ)) ι,
        (towerIndex L N ℓ i c.site = b.1.site ∨
          towerIndex L N ℓ i c.site = b.1.site + Pi.single b.1.dir 1) →
        (towerIndex L N ℓ i (c.site + Pi.single c.dir 1) = b.1.site ∨
          towerIndex L N ℓ i (c.site + Pi.single c.dir 1) = b.1.site + Pi.single b.1.dir 1) →
      ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1)
          (toUnitaryField (L := L) (N := towerSize L N ℓ)
            fun l ↦ finestAverage L N (ℓ + 1) U l)
          (torusBlockCenter L (towerSize L N ℓ) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < r := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, H⟩ :=
    exists_norm_pathHolonomy_blockLoopWord_finestAverage_sub_one_le_of_mem_retainedBonds
      (ι := ι) (n := n) hL
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hpos : 0 < min (1 / (3 * (C₀ + 1))) (min (ϖ₀ / 2) (r / (4 * (R + 1)))) :=
    lt_min (div_pos one_pos (by linarith)) (lt_min (half_pos hϖ₀) (div_pos hr (by linarith)))
  refine ⟨_, hpos, fun N _ K M ϱ Ω hΩ hϱ U e he he₀ hU ↦ ?_⟩
  have he₁ : e ≤ 1 / (3 * (C₀ + 1)) := he₀.trans (min_le_left _ _)
  have he₂ : e ≤ ϖ₀ / 2 := he₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he₃ : e ≤ r / (4 * (R + 1)) := he₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCe : C₀ * e ≤ 1 / 3 := by
    rw [le_div_iff₀ (by linarith)] at he₁
    nlinarith
  have hϖe : 2 * e ≤ ϖ₀ := by linarith
  have hRe : R * (2 * e) < r := by
    rw [le_div_iff₀ (by linarith)] at he₃
    nlinarith
  intro i b ℓ hiℓ hℓK c hc1 hc2 t ht
  have h := H N K M ϱ Ω hΩ hϱ U e he hCe hϖe hU i b.1 b.2 ℓ hiℓ hℓK c hc1 hc2 t ht
  rw [← hR] at h
  exact h.trans_lt hRe

end Profile

end LatticeGauge


/-! ### Axiom guards -/

namespace LatticeGauge

/-- info:
'LatticeGauge.mem_of_towerIndex_mem_pair_of_mem_retainedBonds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_of_towerIndex_mem_pair_of_mem_retainedBonds

/-- info:
'LatticeGauge.exists_norm_plaquetteHolonomy_finestAverage_sub_one_le_of_mem_retainedBonds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_plaquetteHolonomy_finestAverage_sub_one_le_of_mem_retainedBonds

/-- info:
'LatticeGauge.exists_norm_pathHolonomy_blockLoopWord_finestAverage_sub_one_le_of_mem_retainedBonds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_pathHolonomy_blockLoopWord_finestAverage_sub_one_le_of_mem_retainedBonds

/-- info:
'LatticeGauge.exists_norm_pathHolonomy_blockLoopWord_finestAverage_sub_one_lt_of_mem_retainedBonds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_pathHolonomy_blockLoopWord_finestAverage_sub_one_lt_of_mem_retainedBonds

end LatticeGauge
