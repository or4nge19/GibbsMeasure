/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CorrectedDatumInverse
public import GibbsMeasure.Model.LatticeGauge.CorrectedDatumIdentification
public import GibbsMeasure.Model.LatticeGauge.TowerGaugeFixing
public import GibbsMeasure.Model.LatticeGauge.TowerAxialSlice
public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRegionDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCritical

/-!
# Equal new averages give gauge-equivalent averages: the data of a chart point

T. Bałaban, CMP 98 (1985), 17, (89)–(91), (105); CMP 99 (1985), 75 (CMP 99a), (1.30)–(1.32) and
Sect. G; CMP 102 (1985), 277 (CMP 102b), §F, F.md:93 ("we get an open set of configurations
`A′` … and the above equalities"). The new averages of a field `W` at a background `U` are its
root averages transformed by the inverse of the normaliser `a_i(W)` (`towerNewNormalizer`,
`towerNewAverage_eq_gaugeTransform`), `a_i(z) = a_{i+1}(c(z)) exp (i θ(z))` with `θ(z)` read on the
contours of the block of `z` from the new averages of level `i + 1` (`stepNewGauge`).

* `levelFieldN_eq_gaugeTransform_of_towerNewAverage_eq`: **two fields with the same new average on
  a link of level `i` have root averages related there by the gauge function
  `G_i = a_i(W₁) a_i(W)⁻¹`** (no branch, no gauge condition).
* `stepNewGauge_congr`, `towerNewNormalizer_mul_inv_of_stepNewGauge_eq`: **consistency across the
  levels**: if the new averages of level `i + 1` of the two fields have the same transports along
  the contours of the block of `z`, then `G_i(z) = G_{i+1}(c(z))`, `c(z)` the centre of that block
  (the mechanism of the entering case of CMP 99a (1.31): there `θ(z)` is the normaliser `n(b₋)` of
  the data).
* `levelFieldN_gaugeTransform_eq_of_towerNewAverage_eq`: if the new averages of `W` and `W₁` agree
  on every retained bond and a gauge transformation `w` of the finest torus equals `G_i` at the
  embedded end points of the retained bonds of every level `i`, then the gauge transform of `W`
  by `w` has the root averages of `W₁` on every retained bond.
* `exists_gaugeTransform_levelFieldN_eq_of_towerNewAverage_eq`
  (with `levelEmbedN_succ_torusBlockCenter`, `TowerAxialSlice`):
  **the data clause of the chart**: for a contour choice and a domain sequence separated by
  `ϱ ≥ 2 d L`, such a `w` exists — explicitly `G_i` at the site of `Λ_{K-i}` of the block of a
  site of `Ω₀` of layer `K - i`, and `1` off `Ω₀`: the end points of the retained bonds are, level
  by level, sites of the `Λ` or entering sites whose block lies in the next `Λ`
  (`mem_levelSites_or_forall_of_mem_retainedBonds`), and at an entering site the contours of the
  block run on retained bonds of the next level, where the new averages agree. Witnesses:
  `exists_towerNewAverage_eq_ne` (one link, `W ≠ W₁`), `exists_towerNewAverage_eq_ne_of_retained`
  (a domain sequence `Ω_j = {0}` on one level, every retained bond, `W ≠ W₁`).

**Use (CMP 102b §F, at `U₀ = 1`).** With `W = exp (i (A′ - H D(A′)))` on the linear fibre
`{L^j η Q_j A′ = B}` and `W₁` the relative field of the critical configuration, Proposition 3
((49), `exists_linearizingChange_towerFlatVariationalH`) makes the charts `Q_{K-i}(1, ·)` of the
two fields equal on the retained bonds, hence (on the branch of the logarithm) their new
averages; the gauge transform of `W` by `w` then has the root averages of the critical
configuration on the retained bonds. Owed for the chart (Divergences CMP102b-P4-C4): the passage
from equal charts `Q_{K-i}(1, ·)` (`towerNewCoordC`) to equal unitary new averages on the branch,
the `SU(n)` data `mixedData` from the `U(n)` averages `levelFieldN` on small fields, the class and
the differentiability of the chart, and the Landau coordinate of the critical configuration itself
(CMP 99a Theorem 2 at the cube, (152)–(153)). This route needs no axial gauge and no uniqueness
of the gauge transformation of CMP 99a Sect. G (G.md:33, "This gauge transformation is determined
uniquely", not proved there), and it holds for every contour choice, in particular for
`contourFamily` of Proposition 3 (an ALTERNATIVE PROOF of the data clause of the openness claimed
at F.md:93).
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N K : ℕ}
  (F : (ι → ℤ) → Finset (List (ι × Bool)))
  (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)

/-- **The correction of the new average reads the transports along the contours of the block**
(CMP 98 (105)): fields with the same transports along the contours `F n` from the centre of the
block of `z`, `n` over the offsets of the block, have the same correction `θ(z)`. -/
theorem stepNewGauge_congr {M : ℕ} (V₀ V V₁ : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (z : ι → ZMod M)
    (h : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ =
        pathHolonomy (Pi.single · 1) V₁ (torusBlockCenter L M z) Γ) :
    stepNewGauge F L M V₀ V z = stepNewGauge F L M V₀ V₁ z := by
  unfold stepNewGauge relativeLogAverage
  refine congrArg (fun x ↦ selfAdjointPartL ℝ A (-(I • x))) ?_
  exact contourAverage_congr fun n hn Γ hΓ ↦ by rw [h n hn Γ hΓ]

/-- **Consistency of the normaliser quotients across the levels** (CMP 98 (89)–(91); the entering
case of CMP 99a (1.31)): if the corrections `θ(z)` of the two fields agree at a site `z` of a level
`i < K`, then `a_i(W₁)(z) a_i(W)(z)⁻¹ = a_{i+1}(W₁)(c(z)) a_{i+1}(W)(c(z))⁻¹`, `c(z)` the centre of
the block of `z`. -/
theorem towerNewNormalizer_mul_inv_of_stepNewGauge_eq
    (W W₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i < K)
    (z : ι → ZMod (towerSize L N i))
    (h : stepNewGauge F L (towerSize L N i) (levelFieldN A L N K U (i + 1))
        (towerNewAverage F U W (i + 1)) z =
      stepNewGauge F L (towerSize L N i) (levelFieldN A L N K U (i + 1))
        (towerNewAverage F U W₁ (i + 1)) z) :
    towerNewNormalizer F U W₁ i z * (towerNewNormalizer F U W i z)⁻¹ =
      towerNewNormalizer F U W₁ (i + 1) (torusBlockCenter L (towerSize L N i) z) *
        (towerNewNormalizer F U W (i + 1) (torusBlockCenter L (towerSize L N i) z))⁻¹ := by
  rw [towerNewNormalizer_of_lt F U W hi, towerNewNormalizer_of_lt F U W₁ hi, h]
  group

/-- **Witness of the hypothesis of `levelFieldN_eq_gaugeTransform_of_towerNewAverage_eq` with
`W ≠ W₁`**: on the finest level (`i = K`, where the new average is the field itself), with
`A = ℂ`, two directions `μ ≠ ν`, `W = 1` and `W₁` equal to `e^{i t} ≠ 1` on the links of
direction `ν` and to `1` on the others: they have the same new average on the link `(0, μ)` and
differ. -/
theorem exists_towerNewAverage_eq_ne {μ ν : ι} (hμν : μ ≠ ν)
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary ℂ) :
    ∃ W W₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary ℂ,
      towerNewAverage F U W K ⟨0, μ⟩ = towerNewAverage F U W₁ K ⟨0, μ⟩ ∧ W ≠ W₁ := by
  set w : unitary ℂ := selfAdjoint.expUnitary ((1 : ℝ) • (1 : selfAdjoint ℂ)) with hw
  have hwim : (w : ℂ).im = Real.sin 1 := by
    simp [hw, selfAdjoint.expUnitary_coe, ← Complex.exp_eq_exp_ℂ, Complex.exp_im]
  have hwne : w ≠ 1 := by
    intro h
    have h0 : (w : ℂ).im = 0 := by rw [h]; simp
    exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne'
      (hwim.symm.trans h0)
  refine ⟨1, fun l ↦ if l.dir = ν then w else 1, ?_, fun h ↦ hwne ?_⟩
  · rw [towerNewAverage_of_le F U _ le_rfl, towerNewAverage_of_le F U _ le_rfl,
      levelFieldN_self, levelFieldN_self]
    simp [hμν]
  · have := congrFun h ⟨0, ν⟩
    simpa using this.symm

variable [NeZero L] [NeZero N]

/-- **Witness of the hypotheses of `exists_gaugeTransform_levelFieldN_eq_of_towerNewAverage_eq`
with `W ≠ W₁`**: one level (`K = 0`), cubes of side `1`, `Ω_j = {0}` (a domain sequence at every
separation), `A = ℂ`, a torus of side `N ≥ 3`: the retained bonds are links meeting `0`, and
`W = 1`, `W₁ = e^{i}` on the link `(e_μ, μ)` (which does not meet `0`) and `1` elsewhere, have the
same new averages on every retained bond and differ. -/
theorem exists_towerNewAverage_eq_ne_of_retained [Nonempty ι] (hN : 3 ≤ N)
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N 0)) ι → unitary ℂ) :
    (∀ ϱ : ℝ, IsDomainSequence L N 0 1 ϱ
      (fun _ ↦ ({0} : Finset (ι → ZMod (towerSize L N 0))))) ∧
    ∃ W W₁ : LatticeLink (ι → ZMod (towerSize L N 0)) ι → unitary ℂ,
      (∀ (i : Fin (0 + 1)) (b : ↥(retainedBonds L N 0
          (fun _ ↦ ({0} : Finset (ι → ZMod (towerSize L N 0)))) i)),
        towerNewAverage F U W i b.1 = towerNewAverage F U W₁ i b.1) ∧ W ≠ W₁ := by
  obtain ⟨μ⟩ := ‹Nonempty ι›
  set w : unitary ℂ := selfAdjoint.expUnitary ((1 : ℝ) • (1 : selfAdjoint ℂ)) with hw
  have hwim : (w : ℂ).im = Real.sin 1 := by
    simp [hw, selfAdjoint.expUnitary_coe, ← Complex.exp_eq_exp_ℂ, Complex.exp_im]
  have hwne : w ≠ 1 := by
    intro h
    have h0 : (w : ℂ).im = 0 := by rw [h]; simp
    exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne'
      (hwim.symm.trans h0)
  have hne : ∀ m : ℕ, 0 < m → m < 3 → ((m : ℕ) : ZMod (towerSize L N 0)) ≠ 0 := by
    intro m hm hm3 h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by simp only [towerSize_zero]; omega)]
      at this
    omega
  set e : ι → ZMod (towerSize L N 0) := Pi.single μ 1 with he
  have heμ : e μ = 1 := by rw [he, Pi.single_eq_same]
  have he0 : e ≠ 0 := fun h ↦ hne 1 one_pos (by norm_num) (by
    have := congrFun h μ
    rw [heμ, Pi.zero_apply] at this
    rw [Nat.cast_one]
    exact this)
  have hee : e + e ≠ 0 := fun h ↦ hne 2 two_pos (by norm_num) (by
    have := congrFun h μ
    rw [Pi.add_apply, heμ, Pi.zero_apply] at this
    rw [Nat.cast_ofNat, ← this]
    norm_num)
  refine ⟨fun ϱ ↦ ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero _), fun j hj x y hxy hx ↦ ?_,
    fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩, 1,
    fun l ↦ if l = (⟨e, μ⟩ : LatticeLink (ι → ZMod (towerSize L N 0)) ι) then w else 1, ?_, ?_⟩
  · obtain rfl : j = 0 := by omega
    have hxy' : x = y := funext fun ν ↦ ZMod.val_injective _ (by simpa using hxy ν)
    rw [← hxy']
    exact hx
  · intro i b
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rw [towerNewAverage_of_le F U _ (Nat.zero_le _), towerNewAverage_of_le F U _ (Nat.zero_le _)]
    change levelFieldN ℂ L N 0 1 0 b.1 = levelFieldN ℂ L N 0 _ 0 b.1
    rw [levelFieldN_self, levelFieldN_self]
    have hsites : ∀ z, z ∈ levelSites L N 0
        (fun _ ↦ ({0} : Finset (ι → ZMod (towerSize L N 0)))) 0 → z = 0 := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      rw [Finset.mem_singleton.1 (Finset.mem_filter.1 hx).1]
      exact towerIndex_self 0
    have hb : b.1 ≠ ⟨e, μ⟩ := by
      intro h
      rcases (mem_retainedBonds.1 b.2).1 with h₁ | h₁
      · exact he0 (by rw [h] at h₁; exact hsites _ h₁)
      · exact hee (by rw [h] at h₁; exact hsites _ h₁)
    simp only [hb, ↓reduceIte, Pi.one_apply]
  · intro h
    have := congrFun h ⟨e, μ⟩
    simp only [Pi.one_apply, ↓reduceIte] at this
    exact hwne this.symm

/-- **Equal new averages give gauge-related root averages** (CMP 98 (89)–(91)): if two fields `W`,
`W₁` of the finest torus have the same new average on a link `b` of level `i` at the background
`U`, their root averages there are related by the quotient of the normalisers,
`Ū^{K-i}(W₁)_b = G(b₋) Ū^{K-i}(W)_b G(b₊)⁻¹`, `G = a_i(W₁) a_i(W)⁻¹`. -/
theorem levelFieldN_eq_gaugeTransform_of_towerNewAverage_eq
    (W W₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ)
    (b : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (h : towerNewAverage F U W i b = towerNewAverage F U W₁ i b) :
    levelFieldN A L N K W₁ i b =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (towerNewNormalizer F U W₁ i * (towerNewNormalizer F U W i)⁻¹)
        (levelFieldN A L N K W i) b := by
  rw [towerNewAverage_eq_gaugeTransform, towerNewAverage_eq_gaugeTransform,
    gaugeTransform_apply, gaugeTransform_apply] at h
  rw [gaugeTransform_apply]
  simp only [Pi.mul_apply, Pi.inv_apply, inv_inv] at h ⊢
  set x := towerNewNormalizer F U W i b.site
  set y := towerNewNormalizer F U W i (b.target (Pi.single · 1))
  set x₁ := towerNewNormalizer F U W₁ i b.site
  set y₁ := towerNewNormalizer F U W₁ i (b.target (Pi.single · 1))
  set R := levelFieldN A L N K W i b
  set R₁ := levelFieldN A L N K W₁ i b
  have h' : R₁ = x₁ * (x⁻¹ * R * y) * y₁⁻¹ := by
    rw [h]
    group
  rw [h']
  group

/-- **The data clause of the chart, a REDUCTION to the gauge function `w`** (CMP 102b F.md:93; CMP
99a (1.30)–(1.32)): if `W` and `W₁` have the same new averages on every retained bond of the
domain sequence `Ω` and the gauge transformation `w` of the finest torus is
`G_i = a_i(W₁) a_i(W)⁻¹` at the embedded end points of the retained bonds of every level `i`, then
the gauge transform of `W` by `w` has the root averages of `W₁` on every retained bond. The
existence of `w` is owed (see the module documentation). -/
theorem levelFieldN_gaugeTransform_eq_of_towerNewAverage_eq
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (W W₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (w : (ι → ZMod (towerSize L N K)) → unitary A)
    (hN : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      towerNewAverage F U W i b.1 = towerNewAverage F U W₁ i b.1)
    (hw : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) (z : ι → ZMod (towerSize L N i)),
      (z = b.1.site ∨ z = b.1.target (Pi.single · 1)) →
        w (levelEmbedN L N K i z) =
          towerNewNormalizer F U W₁ i z * (towerNewNormalizer F U W i z)⁻¹)
    (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) :
    levelFieldN A L N K
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w W) i b.1 =
      levelFieldN A L N K W₁ i b.1 := by
  have hi : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  rw [levelFieldN_gaugeTransform w W hi, gaugeTransform_apply, levelGaugeN_eq w hi,
    levelGaugeN_eq w hi, hw i b _ (Or.inl rfl), hw i b _ (Or.inr rfl),
    levelFieldN_eq_gaugeTransform_of_towerNewAverage_eq F U W W₁ i b.1 (hN i b),
    gaugeTransform_apply]
  simp only [Pi.mul_apply, Pi.inv_apply]

/-- **The data clause of the chart** (CMP 102b F.md:93; CMP 99a (1.30)–(1.32), Sect. G; CMP 98
(89)–(91), (105)): for a contour choice `F`, a domain sequence `Ω` separated by `ϱ ≥ 2 d L` and two
fields `W`, `W₁` of the finest torus with the same new averages at the background `U` on every
retained bond, there is a gauge transformation `w` of the finest torus such that the gauge
transform of `W` by `w` has the root averages of `W₁` on every retained bond. The gauge function
is explicit: on the block of a site of `Λ_{K-i}` it is `G_i = a_i(W₁) a_i(W)⁻¹` at that site, and
`1` off `Ω₀`; at an entering end point (CMP 99a (1.31), second case) the correction of the step is
read on retained bonds of the next level only, so `G_i` agrees with `G_{i+1}` at the centre of the
block (`towerNewNormalizer_mul_inv_of_stepNewGauge_eq`). No axial gauge and no uniqueness
statement enter. -/
theorem exists_gaugeTransform_levelFieldN_eq_of_towerNewAverage_eq (hF : IsContourChoice F)
    {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    (W W₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (hN : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      towerNewAverage F U W i b.1 = towerNewAverage F U W₁ i b.1) :
    ∃ w : (ι → ZMod (towerSize L N K)) → unitary A,
      ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        levelFieldN A L N K
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w W) i b.1 =
          levelFieldN A L N K W₁ i b.1 := by
  set G : (j : ℕ) → (ι → ZMod (towerSize L N j)) → unitary A :=
    fun j z ↦ towerNewNormalizer F U W₁ j z * (towerNewNormalizer F U W j z)⁻¹ with hG
  set w : (ι → ZMod (towerSize L N K)) → unitary A := fun x ↦
    if x ∈ Ω 0 then G (K - Multiscale.layer K Ω x) (towerIndex L N K (K - Multiscale.layer K Ω x) x)
    else 1 with hw
  have key (x : ι → ZMod (towerSize L N K)) :
      ∀ j (hj : j = K - Multiscale.layer K Ω x),
        G j (towerIndex L N K j x) =
          G (K - Multiscale.layer K Ω x) (towerIndex L N K (K - Multiscale.layer K Ω x) x) := by
    rintro j rfl
    rfl
  -- the value at the embedded sites of the `Λ`
  have hint : ∀ j ≤ K, ∀ z ∈ levelSites L N K Ω j, w (levelEmbedN L N K j z) = G j z := by
    intro j hj z hz
    have ht : towerIndex L N K j (levelEmbedN L N K j z) = z := towerIndex_levelEmbedN hj z
    have hx := (mem_levelSites_towerIndex_iff hΩ hj (levelEmbedN L N K j z)).1
      (by rw [ht]; exact hz)
    have e : j = K - Multiscale.layer K Ω (levelEmbedN L N K j z) := by omega
    simp only [hw, hx.1, ↓reduceIte]
    rw [← key _ j e, ht]
  refine ⟨w, levelFieldN_gaugeTransform_eq_of_towerNewAverage_eq F U Ω W W₁ w hN ?_⟩
  intro i b z hz
  have hiK : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  by_cases hzs : z ∈ levelSites L N K Ω i
  · exact hint i hiK z hzs
  rcases Nat.lt_or_ge (i : ℕ) K with hlt | hge
  · rcases mem_levelSites_or_forall_of_mem_retainedBonds hΩ hϱ hlt b.2 z hz with h | hblk
    · exact absurd h hzs
    set c := torusBlockCenter L (towerSize L N i) z with hc
    have hcz : towerIndex L N ((i : ℕ) + 1) i c = z :=
      (towerIndex_succ_self_eq_torusBlockIndex (L := L) (N := N) (i : ℕ) c).trans
        (torusBlockIndex_torusBlockCenter z)
    have hcs : c ∈ levelSites L N K Ω ((i : ℕ) + 1) := hblk c hcz
    rw [← levelEmbedN_succ_torusBlockCenter hlt z, ← hc, hint _ hlt c hcs]
    refine (towerNewNormalizer_mul_inv_of_stepNewGauge_eq F U W W₁ hlt z ?_).symm
    refine stepNewGauge_congr F _ _ _ z fun n hn Γ hΓ ↦ pathHolonomy_congr fun l hl ↦ ?_
    obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 ((hF n).2 hΓ)
    obtain ⟨h₁, h₂⟩ := torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hn) hl
    have hK1 : (i : ℕ) + 1 < K + 1 := by omega
    have hs : l.site ∈ levelSites L N K Ω ((i : ℕ) + 1) :=
      hblk _ ((towerIndex_succ_self_eq_torusBlockIndex _ _).trans h₁)
    have ht : l.target (Pi.single · 1) ∈ levelSites L N K Ω ((i : ℕ) + 1) :=
      hblk _ ((towerIndex_succ_self_eq_torusBlockIndex _ _).trans h₂)
    have hmem : l ∈ retainedBonds L N K Ω (⟨(i : ℕ) + 1, hK1⟩ : Fin (K + 1)) :=
      mem_retainedBonds.2 ⟨Or.inl hs, notMem_levelInnerSites_of_mem_levelSites hΩ hlt hs,
        notMem_levelInnerSites_of_mem_levelSites hΩ hlt ht⟩
    exact hN ⟨(i : ℕ) + 1, hK1⟩ ⟨l, hmem⟩
  · -- the finest level: the normalisers are `1`, and an end point outside `Λ_0` is outside `Ω₀`
    have hiK' : (i : ℕ) = K := le_antisymm hiK hge
    have hG1 : towerNewNormalizer F U W₁ i z * (towerNewNormalizer F U W i z)⁻¹ = 1 := by
      simp only [towerNewNormalizer_of_le F U _ hge, Pi.one_apply, inv_one, mul_one]
    rw [hG1]
    have hout : levelEmbedN L N K i z ∉ Ω 0 := by
      intro h0
      have ht : towerIndex L N K i (levelEmbedN L N K i z) = z := towerIndex_levelEmbedN hiK z
      rcases Nat.eq_zero_or_pos (Multiscale.layer K Ω (levelEmbedN L N K i z)) with hl | hl
      · exact hzs (ht ▸ (mem_levelSites_towerIndex_iff hΩ hiK _).2 ⟨h0, by omega⟩)
      · have hin := (mem_levelInnerSites_towerIndex_iff hΩ hiK _).2 ⟨h0, by omega⟩
        rw [ht] at hin
        obtain ⟨-, h₁, h₂⟩ := mem_retainedBonds.1 b.2
        rcases hz with rfl | rfl
        · exact h₁ hin
        · exact h₂ hin
    simp only [hw, hout, ↓reduceIte]

end LatticeGauge
