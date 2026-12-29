/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.CellBackground
public import GibbsMeasure.Model.LatticeGauge.BlockSumMajorantTower
public import GibbsMeasure.Model.LatticeGauge.CornerBox
public import GibbsMeasure.Model.LatticeGauge.Bianchi
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.UniformReality
public import GibbsMeasure.Model.LatticeGauge.ComplexTowerSpecialUnitary

/-!
# Lifts through the block averages near the flat field

The fibre input **E2** of CMP 102b Theorem 1 on a region (a field of the small-field set with
prescribed data; Divergences Q9 (h); in the source's induction it is the `U₀` of (14),
`…LargeField.MinimalOrbit`) near the flat field, at a fixed torus: every coarse field near `1` is
the average of a fine field near `1`, and such a fine field is small.

* `Matrix.specialUnitaryGroup.nhds_one_le_map_expI`, `nhds_one_le_map_pi_expI`: the exponential
  `X ↦ exp (i X)` of `𝔰𝔲(n)` is open at `0`, also on finite products (the exponential chart
  `eventually_exists_expChart`).
* `nhds_one_le_map_torusSpecialUnitaryBlockAverageMap`: **one averaging step is open at the flat
  field**, `𝓝 1 ≤ map M (𝓝 1)`: a coarse field `exp (i b)` with `b` small is the average of
  `exp (i G (b, 0))` with `G (b, 0)` in any prescribed ball (the inverse chart
  `exists_chartInverse` of `LargeField/BlockAverageChart.lean`, inverse function theorem).
* `exists_uniform_torusSpecialUnitaryBlockAverageMap_eq`: **one averaging step is onto a ball
  uniform in the volume**: every Hermitian traceless coarse `b` with `‖b‖ < ε` is the `SU(n)`
  average of `exp (i E Y)`, `(Y, μ)` the background of `b` (`ε`, `C` depending on `d`, `L`, `n`).
* `nhds_one_le_map_levelAverage`, `nhds_one_le_map_finestAverage`: the same for `M^k` and for the
  averages `finestAverage` of a finest field (composition of maps open at `1`).
* `preimage_domainRegularSet_mem_nhds_one`: for thresholds `ε_j, εl_j > 0` the small-field set on
  a region is a neighbourhood of `1` (it is open, `isOpen_domainRegularSet`).
* `image_finestAverage_preimage_domainRegularSet_mem_nhds_one`: **E2 near the flat field**, every
  coarse field near `1` is the average of a field of the small-field set;
  `exists_mem_nhds_one_forall_exists_finestAverage_eq`: on a set `B` of coarse links, every coarse
  field whose gauge transform is near `1` on `B` agrees on `B` with the average of a field of the
  small-field set on the whole torus.
* `exists_pos_forall_exists_gaugeTransform_mem_of_cornerBox`: **the coarse axial gauge of a box**,
  small plaquettes in a box of side `ℓ ≤ M` force a gauge transform near `1` on its links
  (`nhds_one_hasBasis_norm_sub_one_lt`: the norm balls are a basis at `1` in `SU(n)`);
  `exists_pos_forall_exists_finestAverage_eq_of_cornerBox`: **E2 on a box of coarse links**, a
  coarse field with small plaquettes in the box agrees on its links with the average of a field
  of the small-field set.
* `gaugeBlockLift`: **the block lift `Q^{s*}U`** of a field of level `m` (CMP 119 (1.3)), whose
  mixed data are the data of the local background of CMP 119 (2.16) on every level;
  `plaquetteHolonomy_gaugeBlockLift`: its plaquettes are `1` or a plaquette of level `m`;
  `norm_current_le_of_meets` (in `LargeField/BalabanDomains`): the current is bounded by the
  plaquettes through its link;
  `gaugeBlockLift_mem_preimage_domainRegularSet`: **E2 at the block lift**, `Q^{s*}U` is small on
  `X`
  when the plaquettes of level `m` over `X` are within `δ`, `δ < ε_j L^{-2j}` and
  `4 |ι| δ < εl_j L^{-3j}` at the layers `j ≤ k`.
* `gaugeBlockLift_succ`: the block lift is the iterated face-constant extension;
  `finestAverage_gaugeBlockLift`: **its averages are the block lift at the lower level**,
  `M^{K-i} Q^{s*}_{K←m} = Q^{s*}_{i←m}` (`finestAverage_gaugeBlockLift_self`:
  `M^{K-m} Q^{s*} = id`);
  `mixedData_eq_mixedData_gaugeBlockLift_iff`: **the layer split**, a field has the data of
  `Q^{s*}U` iff its average on each level `i` is `Q^{s*}_{i←m} U` on the retained bonds.
* `norm_plaquetteHolonomy_sub_one_le_five_mul_of_mem_closure`: **the glue cube**, a field of
  the closed constraint set has `|W(∂p) - 1| ≤ 5 δ` on every plaquette whose translate along a
  third direction lies in `Ω₁`, for `ε_j L^{-2j} ≤ δ` at `j ≥ 1` (the Bianchi identity
  `norm_squareHolonomy_sub_one_le_bianchi`); `norm_plaquetteHolonomy_sub_one_le_five_mul_of_
  mixedData_eq`: so do the data on `Ω₀ ∖ Ω₁` (`apply_eq_of_mixedData_eq_of_layer_eq_zero`);
  `notMem_closure_preimage_domainRegularSet_of_mixedData_eq_gaugeBlockLift`: **E2 at the constant
  thresholds `(ε₀, ε₀)` has no solution** when the block lift has such a plaquette with
  `|Q^{s*}U(∂p) - 1| > 5 ε₀ L^{-2}`, a window below `ε₀` for `L ≥ 3`
  (`five_mul_levelSpacing_one_sq_lt_one`).

The neighbourhoods and `δ` of the first lifts depend on the volume (those of the inverse function
theorem); they match the averages of one level `m`, the block lift matches the data of every
level, at a `δ` uniform in the volume but not in the depth; the background lift of one step
is uniform in the volume, with links within `2 C ‖b‖` of `1`. Not in this file (Divergences
Q9 (h)): the volume- and depth-uniform lift with the bounds `|W(∂p) - 1| ≤ C ε₀′ η²`,
`|J(W)| ≤ C ε₀′` (CMP 102b (7)–(10): the smoothness (9) of the one-step background and the
iteration over the levels), for `U` regular rather than near `1`.
-/

@[expose] public section

open Filter Topology Metric Set
open scoped Matrix.Norms.L2Operator

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

@[simp]
theorem expI_zero : expI (0 : tracelessSelfAdjoint n) = 1 :=
  Subtype.ext (by simp)

/-- **The exponential of `𝔰𝔲(n)` is open at `0`**: every neighbourhood of `0` is sent onto a
neighbourhood of `1` (an exponential chart, `eventually_exists_expChart`). -/
theorem nhds_one_le_map_expI :
    𝓝 (1 : specialUnitaryGroup n ℂ) ≤ Filter.map expI (𝓝 (0 : tracelessSelfAdjoint n)) := by
  have : ProperSpace (tracelessSelfAdjoint n) := FiniteDimensional.proper ℝ _
  obtain ⟨r, ⟨e, -, htgt, -, hsymm, -⟩, hr⟩ :=
    ((eventually_exists_expChart (MeasureTheory.Measure.haar :
      MeasureTheory.Measure (specialUnitaryGroup n ℂ))
      (MeasureTheory.Measure.addHaar :
        MeasureTheory.Measure (tracelessSelfAdjoint n))).and self_mem_nhdsWithin).exists
  have hes : (e.symm : tracelessSelfAdjoint n → specialUnitaryGroup n ℂ) = expI :=
    funext fun X ↦ Subtype.ext (hsymm X)
  have h0 : (0 : tracelessSelfAdjoint n) ∈ e.target := by
    rw [htgt]
    exact mem_ball_self hr
  have h1 : e.symm 0 = 1 := by rw [hes, expI_zero]
  have hsrc : (1 : specialUnitaryGroup n ℂ) ∈ e.source := h1 ▸ e.map_target h0
  have he1 : e 1 = 0 := by rw [← h1, e.right_inv h0]
  have h := e.symm_map_nhds_eq hsrc
  rw [he1, hes] at h
  exact h.ge

/-- **The exponential of `𝔰𝔲(n)`-valued fields on a finite set is open at `0`.** -/
theorem nhds_one_le_map_pi_expI {Y : Type*} [Finite Y] :
    𝓝 (1 : Y → specialUnitaryGroup n ℂ) ≤
      Filter.map (fun (X : Y → tracelessSelfAdjoint n) y ↦ expI (X y)) (𝓝 0) := by
  have := Fintype.ofFinite Y
  refine le_map fun s hs ↦ ?_
  obtain ⟨a, ha, has⟩ := Metric.mem_nhds_iff.1 hs
  have himg : expI '' ball (0 : tracelessSelfAdjoint n) a ∈ 𝓝 (1 : specialUnitaryGroup n ℂ) :=
    nhds_one_le_map_expI (image_mem_map (ball_mem_nhds 0 ha))
  refine mem_of_superset (set_pi_mem_nhds Set.finite_univ fun y _ ↦ himg) fun V hV ↦ ?_
  choose X hX hXV using fun y ↦ hV y (mem_univ y)
  refine ⟨X, has ?_, funext hXV⟩
  rw [mem_ball_zero_iff, pi_norm_lt_iff ha]
  exact fun y ↦ mem_ball_zero_iff.1 (hX y)

/-- **The norm balls about `1` are a basis of the neighbourhoods of `1` in `SU(n)`** (the norm of
`Matrix n n ℂ`; `SU(n)` carries the subspace topology). -/
theorem nhds_one_hasBasis_norm_sub_one_lt :
    (𝓝 (1 : specialUnitaryGroup n ℂ)).HasBasis (fun D : ℝ ↦ 0 < D)
      fun D ↦ {g | ‖(g : Matrix n n ℂ) - 1‖ < D} := by
  rw [nhds_subtype]
  convert (Metric.nhds_basis_ball (x := ((1 : specialUnitaryGroup n ℂ) : Matrix n n ℂ))).comap
    ((↑) : specialUnitaryGroup n ℂ → Matrix n n ℂ) using 2 with D
  ext g
  simp [dist_eq_norm]

end Matrix.specialUnitaryGroup

namespace LatticeGauge

open Matrix.specialUnitaryGroup

section OneStep

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **One averaging step is open at the flat field**: every coarse field near `1` is the block
average of a fine field near `1` (CMP 102b Theorem 1, existence near the flat field, one step;
the inverse chart `exists_chartInverse`). -/
theorem nhds_one_le_map_torusSpecialUnitaryBlockAverageMap :
    𝓝 (1 : LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ) ≤
      map (torusSpecialUnitaryBlockAverageMap L N) (𝓝 1) := by
  set o : List ι := (Finset.univ : Finset ι).sort (· ≤ ·)
  have ho : o.Nodup := Finset.sort_nodup _ _
  have ho' : ∀ μ, μ ∈ o := fun μ ↦ (Finset.mem_sort _).2 (Finset.mem_univ μ)
  refine le_map fun t ht ↦ ?_
  have hc : Continuous fun (X : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.tracelessSelfAdjoint n) l ↦ expI (X l) :=
    continuous_pi fun l ↦ continuous_expI.comp (continuous_apply l)
  have h0 : (fun l ↦ expI ((0 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.tracelessSelfAdjoint n) l)) = 1 := funext fun _ ↦ expI_zero
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1
    (hc.continuousAt.preimage_mem_nhds (h0 ▸ ht))
  have : ProperSpace (Matrix.tracelessSelfAdjoint n) := FiniteDimensional.proper ℝ _
  obtain ⟨G, a, ε, -, ha, -, hε, -, hG, -⟩ := exists_chartInverse (n := n) (L := L) (N := N)
    ho ho' (MeasureTheory.Measure.addHaar :
      MeasureTheory.Measure (Matrix.tracelessSelfAdjoint n)) hr one_pos
  refine mem_of_superset (nhds_one_le_map_pi_expI (image_mem_map (ball_mem_nhds 0 ha)))
    fun V ⟨b, hb, hbV⟩ ↦ ?_
  obtain ⟨hGr, hGM⟩ := hG (b, 0) (Set.mk_mem_prod hb (mem_ball_self hε))
  exact ⟨_, hrt hGr, hGM.trans hbV⟩

omit [Fintype ι] in
/-- **The axial gauge of a box brings a field with small plaquettes near `1`** (the coarse
axial gauge of a box; the gauge reduction of CMP 102b Theorem 1 from a regular field to one near
the flat field): for every neighbourhood `O` of `1` in `SU(n)` there is `δ > 0` such that every
`SU(n)` field on the torus `(ℤ/M)^ι` whose plaquettes in the box of side `ℓ ≤ M` with corner `c`
are within `δ` of `1` has a gauge transform with every link of the box in `O`
(`exists_cornerBoxAxialGauge`, built in `SU(n)`, and the bound `d ℓ δ` of
`norm_sub_one_le_of_cornerBoxTransport_eq_one`). -/
theorem exists_pos_forall_exists_gaugeTransform_mem_of_cornerBox [Finite ι] {M : ℕ} [NeZero M]
    {ℓ : ℕ} (hℓ : ℓ ≤ M) (c : ι → ZMod M) {O : Set (Matrix.specialUnitaryGroup n ℂ)}
    (hO : O ∈ 𝓝 1) :
    ∃ δ > 0, ∀ U : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ,
      (∀ p : LatticePlaquette (ι → ZMod M) ι, p.InCornerBox c ℓ →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) →
      ∃ w : (ι → ZMod M) → Matrix.specialUnitaryGroup n ℂ, ∀ (i : ι → Fin ℓ) (μ : ι),
        (i μ : ℕ) + 1 < ℓ →
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U
          ⟨cornerBoxSite c i, μ⟩ ∈ O := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨D, hD, hDO⟩ := nhds_one_hasBasis_norm_sub_one_lt.mem_iff.1 hO
  have hd : (0 : ℝ) < Fintype.card ι * ℓ + 1 := by positivity
  refine ⟨D / (Fintype.card ι * ℓ + 1), div_pos hD hd, fun U hU ↦ ?_⟩
  have hnd : (Finset.univ : Finset ι).toList.Nodup := Finset.nodup_toList _
  have hmem (μ : ι) : μ ∈ (Finset.univ : Finset ι).toList :=
    Finset.mem_toList.2 (Finset.mem_univ μ)
  obtain ⟨w, -, hw⟩ := exists_cornerBoxAxialGauge hnd hmem hℓ c U
  set V := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U
  have hT (i : ι → Fin ℓ) :
      cornerBoxTransport (Finset.univ : Finset ι).toList (toUnitary ∘ V) c i = 1 := by
    rw [cornerBoxTransport, ← map_pathHolonomy]
    have h := hw i
    rw [cornerBoxTransport] at h
    rw [h, map_one]
  have hV : toUnitary ∘ V = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (toUnitary ∘ w) (toUnitary ∘ U) := by
    funext l
    simp [V, gaugeTransform_apply]
  have hUV (p : LatticePlaquette (ι → ZMod M) ι) (hp : p.InCornerBox c ℓ) :
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitary ∘ V) p : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ ≤ D / (Fintype.card ι * ℓ + 1) := by
    rw [hV, norm_plaquetteHolonomy_gaugeTransform_sub_one, plaquetteHolonomy_eq_pathHolonomy,
      ← map_pathHolonomy, coe_toUnitary, ← plaquetteHolonomy_eq_pathHolonomy]
    exact hU p hp
  refine ⟨w, fun i μ hiμ ↦ hDO ?_⟩
  have h := norm_sub_one_le_of_cornerBoxTransport_eq_one hnd hmem hUV
    (div_pos hD hd).le hT i hiμ
  simp only [Function.comp_apply, coe_toUnitary] at h
  refine h.trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ hd]
  nlinarith

variable {o : List ι} in
/-- **One averaging step is onto a ball uniform in the volume, by the background field** (E2
slice 2b; T. Bałaban, CMP 102 (1985), the background field of Theorem 1 for one step, gauge group
`SU(n)`): there are `ε > 0` and `C ≥ 0`, depending on `d`, `L` and `n` only, such that on every
torus `(ℤ/LN)^ι` with `2 (2 (d + 1) L + 1) ≤ L N`, every Hermitian traceless coarse field `b`
with `‖b‖ < ε` is the `SU(n)` average of `W = exp (i E Y)`: `x = (Y, μ)` is the background of `b`
(`exists_uniform_specialUnitaryBackgroundField_star`: `‖x‖ ≤ C ‖b‖`, `x` solves
`IsSpecialUnitaryBackgroundFieldEq` for `b`, `E Y` Hermitian and traceless), the average is
`exists_torusSpecialUnitaryBlockAverageMap_specialUnitaryField_of_le`, and every link of `W` is
within `2 C ‖b‖` of `1`. -/
theorem exists_uniform_torusSpecialUnitaryBlockAverageMap_eq (L : ℕ) [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N],
      2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N →
      ∀ (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) (hb : fieldStar b = b)
        (htb : b ∈ tracelessFields n _), ‖b‖ < ε →
        ∃ (x : (Abelian.AxialLink L N o → Matrix n n ℂ) ×
            (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ))
          (hx : fieldStar (axialEmbed (Matrix n n ℂ) L N o x.1) =
            axialEmbed (Matrix n n ℂ) L N o x.1)
          (htx : axialEmbed (Matrix n n ℂ) L N o x.1 ∈ tracelessFields n _),
          IsSpecialUnitaryBackgroundFieldEq n L N o b x ∧ ‖x‖ ≤ C * ‖b‖ ∧
          torusSpecialUnitaryBlockAverageMap L N
              (specialUnitaryField (axialEmbed (Matrix n n ℂ) L N o x.1) hx htx) =
            specialUnitaryField b hb htb ∧
          ∀ l, ‖((specialUnitaryField (axialEmbed (Matrix n n ℂ) L N o x.1) hx htx l :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ 2 * C * ‖b‖ := by
  obtain ⟨ε, r, C, hε, hr, hC, hξ⟩ :=
    exists_uniform_specialUnitaryBackgroundField_star (n := n) L ho ho'
  obtain ⟨R, hR, hM⟩ :=
    exists_torusSpecialUnitaryBlockAverageMap_specialUnitaryField_of_le (ι := ι) n L
  set K : ℝ := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) with hK
  set s : ℝ := min (min R (1 / 4)) (1 / (8 * Fintype.card n * K ^ 2 + 1)) with hs
  have hs0 : 0 < s := lt_min (lt_min hR (by norm_num)) (by positivity)
  refine ⟨min ε (s / (C + 1)), C, lt_min hε (by positivity), hC, fun N _ hLN b hb htb hbε ↦ ?_⟩
  obtain ⟨ξ, -, hξb⟩ := hξ N
  obtain ⟨h₁, -, h₃⟩ := hξb b (mem_ball_zero_iff.2 (hbε.trans_le (min_le_left _ _)))
  obtain ⟨t₁, -, heq, -, hst⟩ := h₃ htb
  obtain ⟨hY, -⟩ := hst hb
  set x := ξ b with hxdef
  have hx : fieldStar (axialEmbed (Matrix n n ℂ) L N o x.1) =
      axialEmbed (Matrix n n ℂ) L N o x.1 := by
    rw [← axialEmbed_fieldStar, hY]
  have htx := axialEmbed_mem_tracelessFields (L := L) (N := N) (o := o) t₁
  have hC1 : 0 < C + 1 := by linarith
  have hCb : C * ‖b‖ < s := by
    calc C * ‖b‖ ≤ (C + 1) * ‖b‖ := by nlinarith [norm_nonneg b]
      _ < (C + 1) * (s / (C + 1)) := by gcongr; exact hbε.trans_le (min_le_right _ _)
      _ = s := by field_simp
  have hZl (l : LatticeLink (ι → ZMod (L * N)) ι) :
      ‖axialEmbed (Matrix n n ℂ) L N o x.1 l‖ ≤ C * ‖b‖ :=
    (norm_le_pi_norm _ l).trans ((norm_axialEmbed_le _).trans ((norm_fst_le _).trans h₁))
  have hs₁ : s ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have hs₂ : s ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hs₃ : s ≤ 1 / (8 * Fintype.card n * K ^ 2 + 1) := min_le_right _ _
  have hCb0 : 0 ≤ C * ‖b‖ := by positivity
  have hp := norm_plaquetteHolonomy_expField_sub_one_le (Pi.single · 1) hZl hCb0
    (by linarith)
  have hn : (Fintype.card n : ℝ) * (K ^ 2 * (8 * (C * ‖b‖))) < 2 := by
    have hK0 : 0 ≤ (Fintype.card n : ℝ) * K ^ 2 := by positivity
    have h8 : 8 * (Fintype.card n * K ^ 2) * (C * ‖b‖) < 1 := by
      calc 8 * (Fintype.card n * K ^ 2) * (C * ‖b‖)
          ≤ 8 * (Fintype.card n * K ^ 2) * (1 / (8 * Fintype.card n * K ^ 2 + 1)) := by
            gcongr; exact hCb.le.trans hs₃
        _ < 1 := by
            rw [mul_one_div, div_lt_one (by positivity)]
            linarith
    nlinarith
  obtain ⟨hZ', htr', hav⟩ := hM N _ hx htx (8 * (C * ‖b‖)) (by positivity) hLN hn
    (fun l ↦ (hZl l).trans (hCb.le.trans hs₁)) hp
  refine ⟨x, hx, htx, heq, h₁, hav.trans ?_, fun l ↦ ?_⟩
  · funext c
    refine Subtype.ext ?_
    simp only [coe_specialUnitaryField, heq.1]
  · rw [coe_specialUnitaryField]
    have hI : ‖Complex.I • axialEmbed (Matrix n n ℂ) L N o x.1 l‖ ≤ C * ‖b‖ := by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact hZl l
    calc _ ≤ 2 * ‖Complex.I • axialEmbed (Matrix n n ℂ) L N o x.1 l‖ :=
          NormedSpace.norm_exp_sub_one_le_two_mul (hI.trans (by linarith))
      _ ≤ 2 * C * ‖b‖ := by linarith

end OneStep

namespace LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

/-- **`M^k` is open at the flat field.** -/
theorem nhds_one_le_map_levelAverage (m k : ℕ) :
    𝓝 (1 : LevelField ι n L N m) ≤ map (levelAverage L N m k) (𝓝 1) := by
  induction k with
  | zero => exact fun _ hs ↦ hs
  | succ k ih =>
    calc 𝓝 1 ≤ map (levelAverage L N m k) (𝓝 1) := ih
      _ ≤ map (levelAverage L N m k)
          (map (torusSpecialUnitaryBlockAverageMap L (towerSize L N (m + k))) (𝓝 1)) :=
        map_mono nhds_one_le_map_torusSpecialUnitaryBlockAverageMap
      _ = map (levelAverage L N m (k + 1)) (𝓝 1) := map_map

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem nhds_one_le_map_cast {a b : ℕ} (h : a = b) :
    𝓝 (1 : LevelField ι n L N b) ≤ map (cast (congrArg (LevelField ι n L N) h)) (𝓝 1) := by
  subst h
  exact fun _ hs ↦ hs

/-- **The averages of a finest field are open at the flat field**: on every level `m ≤ K`, a
field near `1` is the average of a finest field near `1`. -/
theorem nhds_one_le_map_finestAverage {m : ℕ} (hm : m ≤ K) :
    𝓝 (1 : LevelField ι n L N m) ≤ map (finestAverage (K := K) L N m) (𝓝 1) := by
  have hf : finestAverage (ι := ι) (n := n) (K := K) L N m = levelAverage L N m (K - m) ∘
      cast (congrArg (LevelField ι n L N) (Nat.add_sub_cancel' hm).symm) := by
    funext U
    simp only [finestAverage, hm, ↓reduceDIte, Function.comp_apply]
  rw [hf, ← map_map]
  exact (nhds_one_le_map_levelAverage m (K - m)).trans (map_mono
    (nhds_one_le_map_cast (Nat.add_sub_cancel' hm).symm))

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- The distance of a plaquette holonomy to `1` is continuous in the finest field. -/
theorem continuous_norm_plaquetteHolonomy_sub_one
    (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
    Continuous fun U : LevelField ι n L N K ↦
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ := by
  have hT : Continuous (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K)) :=
    continuous_pi fun l ↦
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous.comp (continuous_apply l)
  simp only [plaquetteHolonomy_eq_pathHolonomy]
  exact ((continuous_subtype_val.comp ((continuous_pathHolonomy
    (G := unitary (Matrix n n ℂ))
    (e := fun x : ι ↦ (Pi.single x 1 : ι → ZMod (towerSize L N K))) p.site
    (plaquetteWord p)).comp hT)).sub continuous_const).norm

/-- For thresholds `ε_j, εl_j > 0` at the layers `j ≤ k` the small-field set on a region is a
neighbourhood of the flat field (it is open, `isOpen_domainRegularSet`). -/
theorem preimage_domainRegularSet_mem_nhds_one {ε εl : ℕ → ℝ}
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ) (X : Set (ι → ZMod (towerSize L N K)))
    (hε : ∀ j ≤ k, 0 < ε j) (hεl : ∀ j ≤ k, 0 < εl j) :
    ((domainRegularSet (Pi.single · 1)
        (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L ε εl Ω k X).preimage
        toUnitaryLevelField) ∈ 𝓝 1 := by
  have hT : Continuous (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K)) :=
    continuous_pi fun l ↦
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary.continuous.comp (continuous_apply l)
  have hO := isOpen_domainRegularSet (X := ι → ZMod (towerSize L N K)) (A := Matrix n n ℂ)
    (Pi.single · 1) (S := current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1)
    (fun l ↦ continuous_current (Matrix.tracelessPartCLM n) 1 l) L ε εl Ω k X
  exact (hO.preimage hT).mem_nhds
    (one_mem_preimage_domainRegularSet (fun l ↦ current_one _ _ l) Ω k X hε hεl)

/-- **E2 near the flat field** (a field of the small-field set with prescribed data; CMP 102b
Theorem 1 near the flat field): for thresholds `ε_j, εl_j > 0` at the layers
`j ≤ k` and `m ≤ K`, every field of level `m` near `1` is the average `finestAverage m W` of a
finest field `W` of the small-field set on the region `X`. -/
theorem image_finestAverage_preimage_domainRegularSet_mem_nhds_one {ε εl : ℕ → ℝ}
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ)
    (X : Set (ι → ZMod (towerSize L N K))) (hε : ∀ j ≤ k, 0 < ε j) (hεl : ∀ j ≤ k, 0 < εl j)
    {m : ℕ} (hm : m ≤ K) :
    finestAverage L N m ''
        ((domainRegularSet (Pi.single · 1)
            (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L ε εl Ω k X).preimage
            toUnitaryLevelField) ∈ 𝓝 1 :=
  nhds_one_le_map_finestAverage hm
    (image_mem_map (preimage_domainRegularSet_mem_nhds_one Ω k X hε hεl))

/-- **E2 on a set of coarse links, up to a gauge transformation**: for thresholds `ε_j, εl_j > 0`
at the layers `j ≤ k` and `m ≤ K` there is a neighbourhood `O` of `1` in `SU(n)` such that, on
every set `B` of links of level `m`, every field `U` of level `m` with a gauge transform in `O`
on `B` agrees on `B` with the average of a finest field of the small-field set on the whole
torus. -/
theorem exists_mem_nhds_one_forall_exists_finestAverage_eq {ε εl : ℕ → ℝ}
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ) (hε : ∀ j ≤ k, 0 < ε j)
    (hεl : ∀ j ≤ k, 0 < εl j) {m : ℕ} (hm : m ≤ K) :
    ∃ O ∈ 𝓝 (1 : Matrix.specialUnitaryGroup n ℂ),
      ∀ (B : Set (LatticeLink (ι → ZMod (towerSize L N m)) ι))
        (w : (ι → ZMod (towerSize L N m)) → Matrix.specialUnitaryGroup n ℂ)
        (U : LevelField ι n L N m),
        (∀ b ∈ B, gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U b ∈
          O) →
        ∃ W ∈ ((domainRegularSet (Pi.single · 1)
            (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L ε εl Ω k
            Set.univ).preimage toUnitaryLevelField), ∀ b ∈
            B, finestAverage L N m W b = U b := by
  classical
  have hS := image_finestAverage_preimage_domainRegularSet_mem_nhds_one (n := n) Ω k univ hε hεl hm
  rw [nhds_pi, Filter.mem_pi] at hS
  obtain ⟨I, -, t, ht, hts⟩ := hS
  refine ⟨⋂ b, t b, Filter.iInter_mem.2 ht, fun B w U hU ↦ ?_⟩
  set V : LevelField ι n L N m := fun b ↦
    if b ∈ B then gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U b
    else 1
  obtain ⟨W', hW', hW'V⟩ := hts (show V ∈ I.pi t from fun b _ ↦ by
    by_cases hb : b ∈ B
    · simpa only [V, hb, ↓reduceIte] using mem_iInter.1 (hU b hb) b
    · simpa only [V, hb, ↓reduceIte, Pi.one_apply] using mem_of_mem_nhds (ht b))
  have hlift : (w⁻¹ ∘ towerIndex L N K m) ∘ towerLift L N K m = w⁻¹ := by
    funext z
    simp only [Function.comp_apply]
    rw [towerLift_eq_levelEmbed hm]
    exact congrArg _ (towerIndex_levelEmbed K ⟨m, Nat.lt_succ_of_le hm⟩ z)
  refine ⟨gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
    (w⁻¹ ∘ towerIndex L N K m) W', (gaugeTransform_mem_preimage_domainRegularSet_iff
      (norm_current_gaugeTransform (Matrix.tracelessPartCLM n) 1
        Matrix.tracelessPartCLM_unitary_conj) _ W').2 hW',
    fun b hb ↦ ?_⟩
  refine (congrFun (finestAverage_gaugeTransform hm _ _) b).trans ?_
  rw [hlift, show (fun b ↦ finestAverage L N m W' b) = V from hW'V]
  have hVb : V b = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w U b := by
    simp only [V, hb, ↓reduceIte]
  rw [gaugeTransform_apply, hVb, ← gaugeTransform_apply LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) w⁻¹ (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) w U), gaugeTransform_inv_gaugeTransform]

/-- **E2 on a box of coarse links** (a field of the small-field set with prescribed data on the
coarse links of a box; CMP 119 (2.16), the local background on `□~⁴`): for
thresholds `ε_j, εl_j > 0` at the layers `j ≤ k`, `m ≤ K` and a box of side `ℓ ≤ L^m N` with corner
`c` on the torus of level `m`, there is `δ > 0` such that every field `U` of level `m` whose
plaquettes in the box are within `δ` of `1` agrees on the links of the box with the average
`finestAverage m W` of a finest field `W` of the small-field set on the whole torus. The coarse
axial gauge of the box (`exists_pos_forall_exists_gaugeTransform_mem_of_cornerBox`) feeds
`exists_mem_nhds_one_forall_exists_finestAverage_eq`; `δ` depends on the volume. -/
theorem exists_pos_forall_exists_finestAverage_eq_of_cornerBox {ε εl : ℕ → ℝ}
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ) (hε : ∀ j ≤ k, 0 < ε j)
    (hεl : ∀ j ≤ k, 0 < εl j) {m : ℕ} (hm : m ≤ K) {ℓ : ℕ}
    (hℓ : ℓ ≤ towerSize L N m) (c : ι → ZMod (towerSize L N m)) :
    ∃ δ > 0, ∀ U : LevelField ι n L N m,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N m)) ι, p.InCornerBox c ℓ →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ δ) →
      ∃ W ∈ ((domainRegularSet (Pi.single · 1)
          (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L ε εl Ω k
          Set.univ).preimage toUnitaryLevelField), ∀ (i :
          ι → Fin ℓ) (μ : ι), (i μ : ℕ) + 1 < ℓ →
        finestAverage L N m W ⟨cornerBoxSite c i, μ⟩ = U ⟨cornerBoxSite c i, μ⟩ := by
  obtain ⟨O, hO, hlift⟩ := exists_mem_nhds_one_forall_exists_finestAverage_eq (n := n) Ω k hε hεl hm
  obtain ⟨δ, hδ, hgauge⟩ := exists_pos_forall_exists_gaugeTransform_mem_of_cornerBox hℓ c hO
  refine ⟨δ, hδ, fun U hU ↦ ?_⟩
  obtain ⟨w, hw⟩ := hgauge U hU
  obtain ⟨W, hW, hWU⟩ := hlift {b | ∃ (i : ι → Fin ℓ) (μ : ι), (i μ : ℕ) + 1 < ℓ ∧
    b = ⟨cornerBoxSite c i, μ⟩} w U (by
      rintro b ⟨i, μ, h, rfl⟩
      exact hw i μ h)
  exact ⟨W, hW, fun i μ h ↦ hWU _ ⟨i, μ, h, rfl⟩⟩

/-! ### The block lift `Q^{s*}` -/

section BlockLift

omit [NeZero L] [NeZero N] in
variable (L N K) in
/-- **The block lift `Q^{s*}U`** of a field of level `m` to the finest level `K` (CMP 119 (1.3),
with the `(K - m)`-blocks of (2.16); (4.5.3) of CMP 119's ref. [18]): `1` on the links inside a
block of level `m`, `U(c, μ)` on the links from the block of `c` to the next block along `μ`.
Its mixed data `M^·(Q^{s*}U)` are the data of the local background of CMP 119 (2.16). -/
def gaugeBlockLift {G : Type*} [One G] (m : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N m)) ι → G) :
    LatticeLink (ι → ZMod (towerSize L N K)) ι → G :=
  fun b ↦ if towerIndex L N K m (b.site + Pi.single b.dir 1) = towerIndex L N K m b.site then 1
    else U ⟨towerIndex L N K m b.site, b.dir⟩

omit [NeZero L] [NeZero N] in
/-- The block lift of the flat field is flat. -/
theorem gaugeBlockLift_one {G : Type*} [One G] (m : ℕ) :
    gaugeBlockLift L N K m (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → G) = 1 := by
  funext b
  simp [gaugeBlockLift]

omit [NeZero L] [NeZero N] in
/-- The block lift commutes with `SU(n) → U(n)`. -/
theorem toUnitaryLevelField_gaugeBlockLift (m : ℕ) (U : LevelField ι n L N m) :
    toUnitaryLevelField (gaugeBlockLift L N K m U) =
      gaugeBlockLift L N K m (toUnitaryLevelField U) := by
  funext b
  simp only [toUnitaryLevelField, gaugeBlockLift]
  split_ifs <;> simp

/-- **The plaquettes of the block lift** are `1`, except those leaving their block of level `m`
along both directions, whose holonomy is that of the plaquette of level `m` at their block: the
lift concentrates the curvature of `U` at the block corners. -/
theorem plaquetteHolonomy_gaugeBlockLift {G : Type*} [Group G] {m : ℕ} (hm : m ≤ K)
    (U : LatticeLink (ι → ZMod (towerSize L N m)) ι → G)
    (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
    plaquetteHolonomy (Pi.single · 1) (gaugeBlockLift L N K m U) p = 1 ∨
      plaquetteHolonomy (Pi.single · 1) (gaugeBlockLift L N K m U) p =
        plaquetteHolonomy (Pi.single · 1) U
          ⟨towerIndex L N K m p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ := by
  obtain ⟨y, μ, ν, hμν⟩ := p
  have h1 := towerIndex_add_single_add_single_eq_iff (L := L) (N := N) (k := K) m y hμν.ne'
  have h2 := towerIndex_add_single_add_single_eq_iff (L := L) (N := N) (k := K) m y hμν.ne
  simp only [plaquetteHolonomy, squareHolonomy, gaugeBlockLift, h1, h2]
  by_cases hμ : towerIndex L N K m (y + Pi.single μ 1) = towerIndex L N K m y <;>
    by_cases hν : towerIndex L N K m (y + Pi.single ν 1) = towerIndex L N K m y
  · simp [hμ, hν]
  · simp [hμ, hν]
  · simp [hμ, hν]
  · right
    simp only [hμ, hν, ↓reduceIte]
    rw [(towerIndex_add_single_eq_or hm y μ).resolve_left hμ,
      (towerIndex_add_single_eq_or hm y ν).resolve_left hν]

/-- **The plaquettes of the block lift are as close to `1` as those of the field**: each is `1`
or the plaquette of level `m` at its block (`plaquetteHolonomy_gaugeBlockLift`). -/
theorem norm_plaquetteHolonomy_gaugeBlockLift_sub_one_le {m : ℕ} (hm : m ≤ K)
    (U : LevelField ι n L N m) (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField (gaugeBlockLift L N K m U)) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U)
          ⟨towerIndex L N K m p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ := by
  rw [toUnitaryLevelField_gaugeBlockLift]
  rcases plaquetteHolonomy_gaugeBlockLift hm (toUnitaryLevelField U) p with h | h
  · rw [h]
    simp
  · exact (congrArg (fun g : unitary (Matrix n n ℂ) ↦ ‖(g : Matrix n n ℂ) - 1‖) h).le

/-- **E2 at the block lift, near the flat data** (CMP 119 (2.16): the data `M^·(Q^{s*}U)` of the
local background `U_{k,□}` are the mixed data of a field small on the region): if the plaquettes
of level `m` at the blocks of the finest plaquettes meeting `X` are within `δ ≥ 0` of `1`, with
`δ < ε_j L^{-2j}` and `4 |ι| δ < εl_j L^{-3j}` at the layers `j ≤ k`, then the block lift
`Q^{s*}U` (`gaugeBlockLift`) lies in `domainRegularSet ε εl Ω k X`: a field of the
small-field set with the data `mixedData Ω (Q^{s*}U)` (the base `U₀ = V₀` of CMP 102b A.md:30
at one level). The current at a link meeting `X` reads only the plaquettes through the link
(`norm_current_le_of_meets`), which meet `X`: no plaquette beyond those meeting `X` is read. The
bound is uniform in the torus but not in the depth `k`: the lift puts the curvature of a
plaquette of level `m` on one finest plaquette (`plaquetteHolonomy_gaugeBlockLift`). The lift
with the smooth bounds `|W(∂p) - 1| ≤ C ε₀′ η²` of CMP 102b (7)–(10), for `U` regular, is owed
(Divergences Q9 (h)). -/
theorem gaugeBlockLift_mem_preimage_domainRegularSet {m : ℕ} (hm : m ≤ K)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ) (X : Set (ι → ZMod (towerSize L N K)))
    {ε εl : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hδε : ∀ j ≤ k, δ < ε j * levelSpacing L j ^ 2)
    (hδεl : ∀ j ≤ k, 4 * Fintype.card ι * δ < εl j * levelSpacing L j ^ 3)
    (U : LevelField ι n L N m)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, p.Meets (Pi.single · 1) X →
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U)
          ⟨towerIndex L N K m p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ) :
    gaugeBlockLift L N K m U ∈
        ((domainRegularSet (Pi.single · 1)
            (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L ε εl Ω k X).preimage
            toUnitaryLevelField) := by
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  refine ⟨fun p hp ↦ ((norm_plaquetteHolonomy_gaugeBlockLift_sub_one_le hm U p).trans
      (hU p hp)).trans_lt (hδε _ (plaquetteLayer_le (Pi.single · 1) k Ω p)), fun l hl ↦ ?_⟩
  have hJ := norm_current_le_of_meets (Pi.single · 1) (Matrix.tracelessPartCLM n) one_pos hδ
    (toUnitaryLevelField (gaugeBlockLift L N K m U)) l fun p hp₁ hp₂ ↦
      (norm_plaquetteHolonomy_gaugeBlockLift_sub_one_le hm U p).trans (hU p (hl.elim
        (fun h ↦ hp₁.mono (Set.singleton_subset_iff.2 h))
        fun h ↦ hp₂.mono (Set.singleton_subset_iff.2 h)))
  have hπ := Matrix.norm_tracelessPartCLM_le n
  rw [one_pow, inv_one, one_mul] at hJ
  refine hJ.trans_lt ?_
  calc (Fintype.card ι : ℝ) * (2 * (‖Matrix.tracelessPartCLM n‖ * δ))
      ≤ Fintype.card ι * (2 * (2 * δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hπ hδ) zero_le_two) hc
    _ = 4 * Fintype.card ι * δ := by ring
    _ < εl (linkLayer (Pi.single · 1) k Ω l) *
        levelSpacing L (linkLayer (Pi.single · 1) k Ω l) ^ 3 :=
        hδεl _ (linkLayer_le (Pi.single · 1) k Ω l)

/-! ### The averages of the block lift -/

/-- **The block lift is the iterated face-constant extension**: one more level of `Q^{s*}`
is the face-constant extension (CMP 102b (11), `faceExtension`) of the lift one level up. -/
theorem gaugeBlockLift_succ {m j : ℕ} (hm : m ≤ j) (U : LevelField ι n L N m) :
    gaugeBlockLift L N (j + 1) m U =
      faceExtension L (towerSize L N j) (gaugeBlockLift L N j m U) := by
  funext b
  have hz : torusBlockIndex L (towerSize L N j) (b.site + Pi.single b.dir 1) =
      torusBlockIndex L (towerSize L N j) b.site +
        if (b.site b.dir).val % L = L - 1 then Pi.single b.dir 1 else 0 :=
    torusBlockIndex_add_single (L := L) (M := towerSize L N j) b.site b.dir
  have key : torusBlockIndex L (towerSize L N j) (b.site + Pi.single b.dir 1) ≠
      torusBlockIndex L (towerSize L N j) b.site →
      torusBlockIndex L (towerSize L N j) (b.site + Pi.single b.dir 1) =
        torusBlockIndex L (towerSize L N j) b.site + Pi.single b.dir 1 := by
    intro h
    rw [hz]
    split_ifs with hc
    · rfl
    · exact absurd (by simpa [hc] using hz) h
  simp only [gaugeBlockLift, faceExtension, towerIndex_succ_eq_towerIndex_torusBlockIndex hm]
  split_ifs with hA hB hC hB hC
  · rfl
  · rfl
  · exact absurd ((congrArg (towerIndex L N j m) (key hB)).symm.trans hA) hC
  · exact absurd (congrArg (towerIndex L N j m) hB) hA
  · exact absurd ((congrArg (towerIndex L N j m) (key hB)).trans hC) hA
  · rfl

/-- **The averages of the block lift are the block lift at the lower level**:
`M^{K-i} Q^{s*}_{K←m} U = Q^{s*}_{i←m} U` for `m ≤ i ≤ K`, on tori of at least two blocks
per direction (each step averages a face-constant extension exactly,
`torusSpecialUnitaryBlockAverageMap_faceExtension`). -/
theorem finestAverage_gaugeBlockLift {m i : ℕ} (hmi : m ≤ i) (hiK : i ≤ K)
    (hN : 2 ≤ towerSize L N i) (U : LevelField ι n L N m) :
    finestAverage L N i (gaugeBlockLift L N K m U) = gaugeBlockLift L N i m U := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hiK
  induction d generalizing i with
  | zero => exact finestAverage_self _
  | succ d ih =>
    have hN' : 2 ≤ towerSize L N (i + 1) :=
      hN.trans (by rw [towerSize_succ]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L))
    rw [finestAverage_succ (by omega), show i + (d + 1) = i + 1 + d by omega,
      ih (by omega) hN' (by omega), gaugeBlockLift_succ hmi,
      torusSpecialUnitaryBlockAverageMap_faceExtension hN]

/-- The block lift to the same level is the identity, on tori of side at least `2`. -/
theorem gaugeBlockLift_self {m : ℕ} (hN : 2 ≤ towerSize L N m) (U : LevelField ι n L N m) :
    gaugeBlockLift L N m m U = U := by
  funext b
  simp [gaugeBlockLift, pi_single_ne_zero hN]

/-- **`Q^{s*}` is a right inverse of the averages** (CMP 119 (1.3)): `M^{K-m} Q^{s*} U = U`, on
tori of at least two blocks per direction. -/
theorem finestAverage_gaugeBlockLift_self {m : ℕ} (hmK : m ≤ K) (hN : 2 ≤ towerSize L N m)
    (U : LevelField ι n L N m) : finestAverage L N m (gaugeBlockLift L N K m U) = U := by
  rw [finestAverage_gaugeBlockLift le_rfl hmK hN, gaugeBlockLift_self (by omega)]

/-- **The retained bonds of `K - m` steps lie on the levels `≥ m`**: for domains empty beyond
`K - m`, every site has layer at most `K - m`, so the levels `i < m` retain no bond. -/
theorem le_of_mem_retainedBonds {m : ℕ} (hmK : m ≤ K)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : ∀ j, K - m < j → Ω j = ∅)
    {i : Fin (K + 1)} {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : b ∈ retainedBonds L N K Ω i) : m ≤ i := by
  have hlay (x : ι → ZMod (towerSize L N K)) : Multiscale.layer K Ω x ≤ K - m := by
    by_contra h
    have hx : x ∈ Ω (Multiscale.layer K Ω x) :=
      Nat.findGreatest_of_ne_zero (m := Multiscale.layer K Ω x) rfl (by omega)
    rw [hΩ _ (by omega)] at hx
    exact Finset.notMem_empty x hx
  have hi := Nat.le_of_lt_succ i.2
  obtain ⟨h, -⟩ := mem_retainedBonds.1 hb
  obtain ⟨x, hx, -⟩ | ⟨x, hx, -⟩ := h.imp Finset.mem_image.1 Finset.mem_image.1 <;>
  · have := hlay x
    rw [(Finset.mem_filter.1 hx).2] at this
    omega

/-- **The data of the block lift, level by level** (the layer split of E2): for domains of
`K - m` steps, a finest field `W` has the mixed data of `Q^{s*}U` iff on every level `i` its
average agrees with `Q^{s*}_{i←m} U` on the retained bonds; on the finest level (`i = K`,
`finestAverage_self`) this is `W = Q^{s*}U` on the bonds of `Ω₀ ∖ Ω₁`, on the levels `i < K` a
condition on the averages only. -/
theorem mixedData_eq_mixedData_gaugeBlockLift_iff {m : ℕ} (hmK : m ≤ K)
    (hN : 2 ≤ towerSize L N m) {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : ∀ j, K - m < j → Ω j = ∅) (U : LevelField ι n L N m) (W : LevelField ι n L N K) :
    mixedData Ω W = mixedData Ω (gaugeBlockLift L N K m U) ↔
      ∀ (i : Fin (K + 1)), ∀ b ∈ retainedBonds L N K Ω i,
        finestAverage L N i W b = gaugeBlockLift L N i m U b := by
  have key (i : Fin (K + 1)) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι)
      (hb : b ∈ retainedBonds L N K Ω i) :
      finestAverage L N i (gaugeBlockLift L N K m U) b = gaugeBlockLift L N i m U b := by
    have hmi := le_of_mem_retainedBonds hmK hΩ hb
    have hN' : 2 ≤ towerSize L N i := by
      rw [towerSize_eq] at hN ⊢
      exact hN.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (NeZero.pos L) hmi))
    exact congrFun (finestAverage_gaugeBlockLift hmi (Nat.le_of_lt_succ i.2) hN' U) b
  constructor
  · intro h i b hb
    rw [← key i b hb]
    exact congrFun (congrFun h i) ⟨b, hb⟩
  · intro h
    funext i b
    exact (h i b b.2).trans (key i b b.2).symm

/-! ### The glue cube

At the boundary of `Ω₁` the data fix the finest field on the links of `Ω₀ ∖ Ω₁`, while the faces
reaching `Ω₁` are bounded at the spacing `L^{-1}` of the first layer. The Bianchi identity on a
cube with one face in `Ω₀ ∖ Ω₁` and the opposite face in `Ω₁` bounds the curvature of the data at
the glue by five times that threshold. -/

omit [NeZero L] [NeZero N] in
/-- **The closed constraint set bounds the plaquettes**: a field of the closure of
`domainRegularSet ε εl Ω k X` has `|W(∂p) - 1| ≤ ε_j η_j²` on every plaquette `p` meeting `X`,
`j` the layer of `p`. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_mem_closure {ε εl : ℕ → ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {k : ℕ} {X : Set (ι → ZMod (towerSize L N K))}
    {W : LevelField ι n L N K} (hW : W ∈ closure (((domainRegularSet (Pi.single · 1)
        (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L ε εl Ω k X).preimage
            toUnitaryLevelField)))
    {p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι} (hp : p.Meets (Pi.single · 1) X) :
    ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
      ε (plaquetteLayer (Pi.single · 1) k Ω p) *
        levelSpacing L (plaquetteLayer (Pi.single · 1) k Ω p) ^ 2 :=
  closure_minimal (s :=
      ((domainRegularSet (Pi.single · 1)
          (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L ε εl Ω k X).preimage
          toUnitaryLevelField)) (fun _ hV ↦ (hV.1
      p hp).le)
    (isClosed_le (continuous_norm_plaquetteHolonomy_sub_one p) continuous_const) hW

omit [NeZero L] [NeZero N] in
/-- **The closed constraint set bounds the squares reaching `Ω₁`**: if `ε_j η_j² ≤ δ` at the
layers `1 ≤ j ≤ k`, a field of the closure has `|W(∂s) - 1| ≤ δ` on every square `s` at `y`
spanned by `α ≠ β` (either orientation) with its corners in `X` and its far corner in `Ω₁`. -/
theorem norm_squareHolonomy_sub_one_le_of_mem_closure {ε εl : ℕ → ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {k : ℕ} {X : Set (ι → ZMod (towerSize L N K))}
    {W : LevelField ι n L N K} (hW : W ∈ closure (((domainRegularSet (Pi.single · 1)
        (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L ε εl Ω k X).preimage
            toUnitaryLevelField))) (hk : 1 ≤ k)
    {δ : ℝ} (hδ : ∀ j, 1 ≤ j → j ≤ k → ε j * levelSpacing L j ^ 2 ≤ δ)
    {y : ι → ZMod (towerSize L N K)} {α β : ι} (hαβ : α ≠ β)
    (hX : ({y, y + Pi.single α 1, y + Pi.single β 1, y + Pi.single α 1 + Pi.single β 1} :
      Set _) ⊆ X) (hΩ : y + Pi.single α 1 + Pi.single β 1 ∈ Ω 1) :
    ‖((squareHolonomy (Pi.single · 1) (toUnitaryLevelField W) y α β :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ := by
  have key (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
      (hpX : ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set _) ⊆ X)
      (hpΩ : p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ Ω 1) :
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ :=
    (norm_plaquetteHolonomy_sub_one_le_of_mem_closure hW
      (Or.inl (hpX (Set.mem_insert _ _)))).trans (hδ _
      (le_max_of_le_right (le_max_of_le_right (Nat.le_findGreatest hk hpΩ)))
      (plaquetteLayer_le _ _ _ _))
  rcases hαβ.lt_or_gt with h | h
  · exact key ⟨y, α, β, h⟩ hX hΩ
  · rw [squareHolonomy_swap _ _ _ β α, CStarRing.norm_coe_unitary_inv_sub_one]
    refine key ⟨y, β, α, h⟩ ?_ ?_
    · rwa [add_right_comm y (Pi.single β 1), Set.insert_comm (y + Pi.single β 1)]
    · rwa [add_right_comm y (Pi.single β 1)]

omit [NeZero L] [NeZero N] in
/-- **The glue cube** (`norm_squareHolonomy_sub_one_le_bianchi` at `∂Ω₁`): if `ε_j η_j² ≤ δ` at
the layers `1 ≤ j ≤ k`, a field of the closure of the small-field set has `|W(∂p) - 1| ≤ 5 δ` on
every plaquette `p` whose translate `p + e_κ` along a third direction `κ` has its corners in
`Ω₁`, the eight corners of the cube in `X`, whatever the layer of `p`: the five other faces of the
cube reach `Ω₁`. -/
theorem norm_plaquetteHolonomy_sub_one_le_five_mul_of_mem_closure {ε εl : ℕ → ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {k : ℕ} {X : Set (ι → ZMod (towerSize L N K))}
    {W : LevelField ι n L N K} (hW : W ∈ closure (((domainRegularSet (Pi.single · 1)
        (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L ε εl Ω k X).preimage
            toUnitaryLevelField))) (hk : 1 ≤ k)
    {δ : ℝ} (hδ : ∀ j, 1 ≤ j → j ≤ k → ε j * levelSpacing L j ^ 2 ≤ δ)
    (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) {κ : ι} (hκ₁ : κ ≠ p.dir1)
    (hκ₂ : κ ≠ p.dir2)
    (hX : ∀ y ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set _), y ∈ X ∧ y + Pi.single κ 1 ∈ X)
    (hΩ : ∀ y ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set _), y + Pi.single κ 1 ∈ Ω 1) :
    ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ 5 * δ := by
  obtain ⟨x, μ, ν, hμν⟩ := p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at hX hΩ
  obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, ⟨h2, h2'⟩, ⟨h3, h3'⟩⟩ := hX
  obtain ⟨g0, g1, g2, g3⟩ := hΩ
  have key (y : ι → ZMod (towerSize L N K)) (α β : ι) (h : α ≠ β)
      (hyX : ({y, y + Pi.single α 1, y + Pi.single β 1, y + Pi.single α 1 + Pi.single β 1} :
        Set _) ⊆ X) (hyΩ : y + Pi.single α 1 + Pi.single β 1 ∈ Ω 1) :=
    norm_squareHolonomy_sub_one_le_of_mem_closure hW hk hδ h hyX hyΩ
  refine (norm_squareHolonomy_sub_one_le_bianchi _ _ x μ ν κ).trans (le_of_le_of_eq
    (add_le_add (add_le_add (add_le_add (add_le_add (key _ _ _ hκ₁.symm ?_ ?_)
      (key _ _ _ hκ₂.symm ?_ ?_)) (key _ _ _ hμν.ne ?_ ?_)) (key _ _ _ hκ₁.symm ?_ ?_))
      (key _ _ _ hκ₂.symm ?_ ?_)) (by ring))
  all_goals first
    | (intro z hz
       simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
       rcases hz with rfl | rfl | rfl | rfl <;>
         simp only [add_comm, add_left_comm] at * <;> assumption)
    | (simp only [add_comm, add_left_comm] at *; assumption)

/-- **The data freeze the field on the links of `Ω₀ ∖ Ω₁`** (CMP 102b (3) at `j = 0`; the general
form of `apply_eq_of_mixedData_eq`, without a domain sequence or `Ω₀ = univ`): a link from a site
of `Ω₀` of layer `0` to a site of layer `0` is a retained bond of the finest level, so two finest
fields with the same mixed data agree on it. -/
theorem apply_eq_of_mixedData_eq_of_layer_eq_zero {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {U U' : LevelField ι n L N K} (h : mixedData Ω U = mixedData Ω U')
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι} (hl : l.site ∈ Ω 0)
    (hl₀ : Multiscale.layer K Ω l.site = 0)
    (hl₁ : Multiscale.layer K Ω (l.target (Pi.single · 1)) = 0) : U l = U' l := by
  have hnin {x : ι → ZMod (towerSize L N K)} (hx : Multiscale.layer K Ω x = 0) :
      x ∉ levelInnerSites L N K Ω (Fin.last K) := by
    intro hin
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hin
    change Multiscale.layer K Ω (towerIndex L N K K y) = 0 at hx
    rw [towerIndex_self] at hx
    have := (Finset.mem_filter.1 hy).2
    simp only [Fin.val_last, Nat.sub_self, hx] at this
    omega
  have hmem : l ∈ retainedBonds L N K Ω (Fin.last K) := by
    rw [mem_retainedBonds]
    refine ⟨Or.inl (Finset.mem_image.2 ⟨l.site, Finset.mem_filter.2
      ⟨hl, by simp [hl₀]⟩, towerIndex_self _⟩), hnin hl₀, hnin hl₁⟩
  have h' := congrFun (congrFun h (Fin.last K)) ⟨l, hmem⟩
  change finestAverage L N K U l = finestAverage L N K U' l at h'
  rwa [finestAverage_self_apply, finestAverage_self_apply] at h'

/-- **The data at the glue are as flat as the five faces inside `Ω₁`**: if `ε_j η_j² ≤ δ` at the
layers `1 ≤ j ≤ K` and a field `W` of the closure of the small-field set has the mixed data of
`V`, then `|V(∂p) - 1| ≤ 5 δ` on every plaquette `p` of `Ω₀ ∖ Ω₁` (corners in `Ω₀` of layer `0`)
whose translate along a third direction `κ` has its corners in `Ω₁`, the cube in `X`: the links
of `p` are data (`apply_eq_of_mixedData_eq_of_layer_eq_zero`), so `W(∂p) = V(∂p)`, and the glue
cube bounds `W(∂p)`. -/
theorem norm_plaquetteHolonomy_sub_one_le_five_mul_of_mixedData_eq {ε εl : ℕ → ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {X : Set (ι → ZMod (towerSize L N K))}
    {W V : LevelField ι n L N K} (hW : W ∈ closure (((domainRegularSet (Pi.single · 1)
        (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L ε εl Ω K X).preimage
            toUnitaryLevelField)))
    (hWV : mixedData Ω W = mixedData Ω V) (hK : 1 ≤ K)
    {δ : ℝ} (hδ : ∀ j, 1 ≤ j → j ≤ K → ε j * levelSpacing L j ^ 2 ≤ δ)
    (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) {κ : ι} (hκ₁ : κ ≠ p.dir1)
    (hκ₂ : κ ≠ p.dir2)
    (hp : ∀ y ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set _),
      y ∈ Ω 0 ∧ Multiscale.layer K Ω y = 0 ∧ y ∈ X ∧ y + Pi.single κ 1 ∈ X ∧
        y + Pi.single κ 1 ∈ Ω 1) :
    ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField V) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ 5 * δ := by
  have hlink : plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField V) p =
      plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p := by
    refine plaquetteHolonomy_congr_of_links fun l hl ↦ ?_
    have hc : l.site ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
        p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set _) ∧
        l.target (Pi.single · 1) ∈ ({p.site, p.site + Pi.single p.dir1 1,
          p.site + Pi.single p.dir2 1, p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} :
          Set _) := by
      rcases LatticePlaquette.mem_links.1 hl with rfl | rfl | rfl | rfl <;>
        simp [LatticeLink.target, add_right_comm]
    simp only [toUnitaryLevelField]
    rw [apply_eq_of_mixedData_eq_of_layer_eq_zero hWV.symm (hp _ hc.1).1 (hp _ hc.1).2.1
      (hp _ hc.2).2.1]
  rw [hlink]
  exact norm_plaquetteHolonomy_sub_one_le_five_mul_of_mem_closure hW hK hδ p hκ₁ hκ₂
    (fun y hy ↦ ⟨(hp y hy).2.2.1, (hp y hy).2.2.2.1⟩) fun y hy ↦ (hp y hy).2.2.2.2

/-- **E2 at the constant thresholds fails at a curved glue cube** (Divergences Q9, W94 r25
note). At the constant pair `(ε₀, ε₀)` of CMP 102b (2) (the thresholds of
`IsCellBackground` in lgt), if the block lift `Q^{s*}U` has a plaquette `p` of `Ω₀ ∖ Ω₁` with
`|Q^{s*}U(∂p) - 1| > 5 ε₀ L^{-2}` and the translate of `p` along a third direction lies in
`Ω₁` (the cube in `X`), then no field of the closed constraint set
`closure (domainRegularSet (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω K X)` has the data of `Q^{s*}U`;
in particular E2 has no solution and no minimal configuration of the open problem exists. At a
block corner `Q^{s*}U(∂p)` is the plaquette of level `m` at the block
(`plaquetteHolonomy_gaugeBlockLift`). For `L ≥ 3` the window `(5 ε₀ L^{-2}, ε₀]` is nonempty
(`five_mul_levelSpacing_one_sq_lt_one`): regularity of `U` at `ε₀` does not give E2, which needs
`|U(∂q) - 1| ≤ 5 ε₀ L^{-2}` at the glue. -/
theorem notMem_closure_preimage_domainRegularSet_of_mixedData_eq_gaugeBlockLift {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {X : Set (ι → ZMod (towerSize L N K))} (hK : 1 ≤ K) {m : ℕ} (U : LevelField ι n L N m)
    (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) {κ : ι} (hκ₁ : κ ≠ p.dir1)
    (hκ₂ : κ ≠ p.dir2)
    (hp : ∀ y ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set _),
      y ∈ Ω 0 ∧ Multiscale.layer K Ω y = 0 ∧ y ∈ X ∧ y + Pi.single κ 1 ∈ X ∧
        y + Pi.single κ 1 ∈ Ω 1)
    (hU : 5 * ε₀ * levelSpacing L 1 ^ 2 <
      ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField (gaugeBlockLift L N K m U)) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖)
    {W : LevelField ι n L N K} (hW : mixedData Ω W = mixedData Ω (gaugeBlockLift L N K m U)) :
    W ∉ closure (((domainRegularSet (Pi.single · 1)
        (current (Pi.single · 1) (Matrix.tracelessPartCLM n) 1) L (fun _ ↦ ε₀) (fun
        _ ↦ ε₀) Ω K X).preimage toUnitaryLevelField)) := by
  intro hcl
  have hη := levelSpacing_pos (NeZero.pos L)
  have h := norm_plaquetteHolonomy_sub_one_le_five_mul_of_mixedData_eq hcl hW hK
    (δ := ε₀ * levelSpacing L 1 ^ 2) (fun j hj _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hη j).le (levelSpacing_anti (NeZero.pos L) hj) 2) hε₀) p hκ₁ hκ₂ hp
  linarith

omit [NeZero L] in
/-- For `L ≥ 3`, `5 L^{-2} < 1`: the window `(5 ε₀ L^{-2}, ε₀]` of
`notMem_closure_preimage_domainRegularSet_of_mixedData_eq_gaugeBlockLift` is nonempty for `ε₀ > 0`.
-/
theorem five_mul_levelSpacing_one_sq_lt_one (hL : 3 ≤ L) : 5 * levelSpacing L 1 ^ 2 < 1 := by
  have h3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  unfold levelSpacing
  rw [pow_one, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
  nlinarith

end BlockLift

end LargeField

end LatticeGauge
