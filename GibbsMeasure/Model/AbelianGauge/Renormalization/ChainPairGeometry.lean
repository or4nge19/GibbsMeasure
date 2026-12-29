/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PairTransport
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallPolymerGeometry
public import GibbsMeasure.Model.LatticeGauge.AbsoluteContinuity
public import GibbsMeasure.Model.LatticeGauge.Abelian.MeanScale

/-!
# The geometry of the chain pairs

The chain pairs of a polymer `X` (`IsChainPair`: a site and the centre of its cube, the centres of
two face-adjacent cubes, a centre and a site of the last cube) lie in one cube of `X` or in two
face-adjacent ones. On the torus of sites `(ℤ/s K)^ι` with the cubes the blocks of side `s`
(`torusCoarse s K`, or its composite with the relabelling `siteCast`):

* `valMinAbs_siteCast_apply_sub`, `offsetBound_comp_siteCast`, `torusCoarse_siteCast_offsetBound`,
  `torusCoarse_siteCast_surjective`: the offset bound and the surjectivity of the block map
  survive the relabelling `siteCast` (`hcb`, `hsurj` of `exists_centre_hgeom`).
* `sum_natAbs_torusOffset_le_of_isChainPair` ([RN1, eq:rg-chain-length], per pair): a chain pair
  has offset of `ℓ¹` length at most `#ι (2 s - 1)`.
* `torusCoarse_of_mem_offsetBox`, `torusCoarse_site_of_mem_pathLinks` ([RN1, §2.2]: the six
  paths of an admissible pair stay in `X`): for `K ≥ 5`, the box between two sites of the same
  cube or of two face-adjacent cubes, hence both ends of every link of the six coordinate-order
  paths between them, lie in one of these cubes.
* `nearLinks R`: the bonds with an end point within `R` steps of a site over `X` (RN1's bonds at
  distance at most one from `X` at `R = n`, mesh `1/n`); `nearLinks_mono`,
  `exists_natAbs_valMinAbs_le_of_mem_nearLinks` (the base point is within `R + 1` steps);
  `mem_nearLinks_of_isChainPair`: the six-path links of a chain pair are among them at every `R`.
* `norm_pairTransport_chainPair_le`, `pairTransport_chainPair_gauge`: the premises `hu` of
  `weightedCoeffNorm_ι_chainImg_le` (with `t₀ = |q| #ι (2 s - 1) ε`) and of
  `gaugeSubst_chainImg` (for a gauge transformation on `nearLinks`) for the transport
  `U_{𝒜 + 𝒞}` of the chain pairs.

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §2.1–2.2 (`U_B`, admissible pairs), §3.2 (the chain pairs and their transports).
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian EuclideanSpace SimpleGraph

namespace AbelianGauge.Extraction

variable {ι : Type*}

/-! ### The relabelling `siteCast` -/

section Cast

/-- **`siteCast` keeps the periodic offsets.** -/
theorem valMinAbs_siteCast_apply_sub {T T' : ℕ} (h : T = T') (y y' : ι → ZMod T) (σ : ι) :
    (siteCast h y σ - siteCast h y' σ).valMinAbs = (y σ - y' σ).valMinAbs := by
  subst h
  simp [siteCast_rfl]

/-- **The offset bound of a block map survives the relabelling** `siteCast`. -/
theorem offsetBound_comp_siteCast {T T' K : ℕ} (h : T = T') (cb : (ι → ZMod T') → ι → ZMod K)
    {s : ℕ}
    (hcb : ∀ y y' σ, (((y σ - y' σ).valMinAbs.natAbs : ℕ) : ℝ) ≤
      s * (((cb y σ - cb y' σ).valMinAbs.natAbs : ℕ) : ℝ) + (s - 1)) :
    ∀ y y' σ, (((y σ - y' σ).valMinAbs.natAbs : ℕ) : ℝ) ≤
      s * (((cb (siteCast h y) σ - cb (siteCast h y') σ).valMinAbs.natAbs : ℕ) : ℝ) +
        (s - 1) := by
  subst h
  simpa [siteCast_rfl] using hcb

/-- **The blocks of side `s` read through `siteCast`** satisfy the offset bound. -/
theorem torusCoarse_siteCast_offsetBound {T s K : ℕ} [NeZero s] [NeZero K] (h : T = s * K) :
    ∀ y y' σ, (((y σ - y' σ).valMinAbs.natAbs : ℕ) : ℝ) ≤
      s * (((torusCoarse s K (siteCast (ι := ι) h y) σ -
        torusCoarse s K (siteCast h y') σ).valMinAbs.natAbs : ℕ) : ℝ) + (s - 1) :=
  offsetBound_comp_siteCast h (torusCoarse s K) fun y y' σ ↦
    natAbs_valMinAbs_sub_le_torusCoarse y y' σ

theorem torusCoarse_siteCast_surjective {T s K : ℕ} [NeZero s] [NeZero K] (h : T = s * K) :
    Function.Surjective fun y : ι → ZMod T ↦ torusCoarse s K (siteCast h y) :=
  torusCoarse_surjective.comp (siteCast h).surjective

end Cast

/-! ### The chain pairs -/

section Pairs

variable [Fintype ι] [DecidableEq ι] {V C : Type*} [Fintype C] [DecidableEq C]

omit [Fintype ι] [DecidableEq ι] [Fintype C] [DecidableEq C] in
/-- **A chain pair lies in one cube of `X` or in two face-adjacent ones.** -/
theorem IsChainPair.cube_mem_and {Gc : SimpleGraph C} {cube : V → C} {ctr : C → V → V}
    (hctr : ∀ c w, cube (ctr c w) = c) {X : Finset C} {a b : V}
    (h : IsChainPair Gc cube ctr X a b) :
    cube a ∈ X ∧ cube b ∈ X ∧ (cube a = cube b ∨ Gc.Adj (cube a) (cube b)) := by
  rcases h with ⟨ha, rfl⟩ | ⟨c, hc, c', hc', hadj, w, rfl, rfl⟩ | ⟨hb, w, rfl⟩
  · exact ⟨ha, by rwa [hctr], Or.inl (hctr _ _).symm⟩
  · exact ⟨by rwa [hctr], by rwa [hctr], Or.inr (by rwa [hctr, hctr])⟩
  · exact ⟨by rwa [hctr], hb, Or.inl (hctr _ _)⟩

omit [Fintype ι] in
/-- **Equal or face-adjacent cubes differ by at most one in each direction.** -/
theorem natAbs_valMinAbs_sub_le_one {K : ℕ} [NeZero K] {x y : ι → ZMod K}
    (h : x = y ∨ (cubeWallGraph ι (ZMod K)).Adj x y) (σ : ι) :
    (y σ - x σ).valMinAbs.natAbs ≤ 1 := by
  rcases h with rfl | h
  · simp
  · obtain ⟨-, i, hi⟩ := cubeWallGraph_adj_iff.1 h
    have hk : ∃ k : ℤ, k.natAbs ≤ 1 ∧ ((k : ℤ) : ZMod K) = y σ - x σ := by
      rcases hi with rfl | rfl
      · refine ⟨if σ = i then 1 else 0, by split_ifs <;> simp, ?_⟩
        by_cases hσ : σ = i
        · subst hσ
          simp
        · simp [hσ]
      · refine ⟨if σ = i then -1 else 0, by split_ifs <;> simp, ?_⟩
        by_cases hσ : σ = i
        · subst hσ
          simp
        · simp [hσ]
    obtain ⟨k, hk1, hk⟩ := hk
    exact (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq hk).trans hk1

/-- **The offset of a chain pair** ([RN1, eq:rg-chain-length], per pair): if the cube of a chain
site is the block `cb` of its photon site `pos` and the centres lie in their cubes, the offset of a
chain pair has `ℓ¹` length at most `#ι (2 s - 1)`. -/
theorem sum_natAbs_torusOffset_le_of_isChainPair {T K : ℕ} [NeZero K]
    (cb : (ι → ZMod T) → ι → ZMod K) {s : ℕ}
    (hcb : ∀ y y' σ, (((y σ - y' σ).valMinAbs.natAbs : ℕ) : ℝ) ≤
      s * (((cb y σ - cb y' σ).valMinAbs.natAbs : ℕ) : ℝ) + (s - 1))
    {pos : V → ι → ZMod T} {cube : V → ι → ZMod K} (hcube : ∀ v, cube v = cb (pos v))
    {ctr : (ι → ZMod K) → V → V} (hctr : ∀ c w, cube (ctr c w) = c) {X : Finset (ι → ZMod K)}
    {a b : V} (h : IsChainPair (cubeWallGraph ι (ZMod K)) cube ctr X a b) :
    (((∑ σ, (torusOffset (pos a) (pos b) σ).natAbs : ℕ)) : ℝ) ≤
      Fintype.card ι * (2 * s - 1) := by
  obtain ⟨-, -, hab⟩ := h.cube_mem_and hctr
  rw [hcube, hcube] at hab
  push_cast
  calc ∑ σ, (((torusOffset (pos a) (pos b) σ).natAbs : ℕ) : ℝ)
      ≤ ∑ _σ : ι, (2 * s - 1 : ℝ) := sum_le_sum fun σ _ ↦ by
        have h1 := hcb (pos b) (pos a) σ
        have h2 : (((cb (pos b) σ - cb (pos a) σ).valMinAbs.natAbs : ℕ) : ℝ) ≤ 1 := by
          exact_mod_cast natAbs_valMinAbs_sub_le_one hab σ
        have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        simp only [torusOffset]
        nlinarith
    _ = Fintype.card ι * (2 * s - 1) := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- An integer congruent to `d` modulo `K` and within `K` of it is `d`. -/
theorem int_eq_of_intCast_eq {K : ℕ} {D d : ℤ} (h : ((D : ℤ) : ZMod K) = ((d : ℤ) : ZMod K))
    (hD : |D - d| < K) : D = d := by
  have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub d D K).1 h.symm
  exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hdvd hD)

omit [Fintype ι] in
/-- **The box between two sites of one cube or of two face-adjacent cubes** stays in these cubes:
for `K ≥ 5`, a site `x + q` with `q` between `0` and `torusOffset x x'` in every coordinate lies in
the block of `x` or in that of `x'`. -/
theorem torusCoarse_of_mem_offsetBox {s K : ℕ} [NeZero s] [NeZero K] (hK : 5 ≤ K)
    {x x' : ι → ZMod (s * K)}
    (hxx' : torusCoarse s K x = torusCoarse s K x' ∨
      (cubeWallGraph ι (ZMod K)).Adj (torusCoarse s K x) (torusCoarse s K x'))
    {q : ι → ℤ}
    (hq : ∀ κ, min 0 (torusOffset x x' κ) ≤ q κ ∧ q κ ≤ max 0 (torusOffset x x' κ))
    {y : ι → ZMod (s * K)} (hy : y = x + fun κ ↦ ((q κ : ℤ) : ZMod (s * K))) :
    torusCoarse s K y = torusCoarse s K x ∨ torusCoarse s K y = torusCoarse s K x' := by
  set m := torusOffset x x' with hm
  set A : ι → ℤ := fun κ ↦ ((x κ).val : ℤ) with hA
  have hs0 : (0 : ℤ) < s := by exact_mod_cast NeZero.pos s
  have hx : x = fun κ ↦ ((A κ : ℤ) : ZMod (s * K)) := funext fun κ ↦ by simp [hA]
  have hx' : x' = fun κ ↦ ((A κ + m κ : ℤ) : ZMod (s * K)) := funext fun κ ↦ by
    simp [hA, hm, torusOffset, ZMod.coe_valMinAbs]
  have hl' : y = fun κ ↦ ((A κ + q κ : ℤ) : ZMod (s * K)) := by
    rw [hy]
    funext κ
    simp [hA]
  have cx : torusCoarse s K x = fun κ ↦ ((A κ / s : ℤ) : ZMod K) := by
    rw [hx, torusCoarse_intCast]
  have cx' : torusCoarse s K x' = fun κ ↦ (((A κ + m κ) / s : ℤ) : ZMod K) := by
    rw [hx', torusCoarse_intCast]
  have cl : torusCoarse s K y = fun κ ↦ (((A κ + q κ) / s : ℤ) : ZMod K) := by
    rw [hl', torusCoarse_intCast]
  -- the integer block offsets
  set D : ι → ℤ := fun κ ↦ (A κ + m κ) / s - A κ / s with hD
  set E : ι → ℤ := fun κ ↦ (A κ + q κ) / s - A κ / s with hE
  have hdiv (a : ℤ) : s * (a / s) ≤ a ∧ a < s * (a / s) + s := by
    have h1 := Int.emod_add_mul_ediv a s
    have h2 := Int.emod_nonneg a hs0.ne'
    have h3 := Int.emod_lt_of_pos a hs0
    constructor <;> linarith
  have hmK : ∀ κ, |m κ| * 2 ≤ s * K := fun κ ↦ by
    have h := ZMod.natAbs_valMinAbs_le (x' κ - x κ)
    have h' : (m κ).natAbs * 2 ≤ s * K := by
      simp only [hm, torusOffset]
      omega
    have h'' : (((m κ).natAbs : ℕ) : ℤ) * 2 ≤ ((s * K : ℕ) : ℤ) := by exact_mod_cast h'
    rw [Int.natCast_natAbs] at h''
    exact_mod_cast h''
  -- `D` is the torus block offset, in `{-1, 0, 1}`
  have hDd : ∀ κ, ∃ d : ℤ, |d| ≤ 1 ∧ D κ = d ∧
      (torusCoarse s K x κ = torusCoarse s K x' κ → d = 0) := by
    intro κ
    have hcast : ((D κ : ℤ) : ZMod K) = torusCoarse s K x' κ - torusCoarse s K x κ := by
      rw [cx, cx']
      simp only [hD]
      push_cast
      ring
    have hval := natAbs_valMinAbs_sub_le_one hxx' κ
    set d := (torusCoarse s K x' κ - torusCoarse s K x κ).valMinAbs with hd
    have hd1 : |d| ≤ 1 := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hval
    have hcd : ((d : ℤ) : ZMod K) = torusCoarse s K x' κ - torusCoarse s K x κ := by
      rw [hd, ZMod.coe_valMinAbs]
    have hbound : |D κ - d| < K := by
      obtain ⟨h1, h2⟩ := hdiv (A κ + m κ)
      obtain ⟨h3, h4⟩ := hdiv (A κ)
      have hm := hmK κ
      have hm1 := le_abs_self (m κ)
      have hm2 := neg_abs_le (m κ)
      have hup : (s : ℤ) * (2 * D κ) < s * (K + 2) := by
        simp only [hD]
        linarith
      have hlo : (s : ℤ) * (-(K + 2)) < s * (2 * D κ) := by
        simp only [hD]
        linarith
      have hup' := lt_of_mul_lt_mul_left hup hs0.le
      have hlo' := lt_of_mul_lt_mul_left hlo hs0.le
      have hd' := abs_le.1 hd1
      have hK' : (5 : ℤ) ≤ K := by exact_mod_cast hK
      rw [abs_lt]
      constructor <;> omega
    refine ⟨d, hd1, int_eq_of_intCast_eq (hcast.trans hcd.symm) hbound, fun he ↦ ?_⟩
    rw [hd, he, sub_self, ZMod.valMinAbs_zero]
  -- `E` lies between `0` and `D`
  have hEd : ∀ κ, E κ = 0 ∨ E κ = D κ := by
    intro κ
    obtain ⟨d, hd1, hDκ, -⟩ := hDd κ
    obtain ⟨hq1, hq2⟩ := hq κ
    have hd' := abs_le.1 hd1
    have hmono : ∀ {a b : ℤ}, a ≤ b → a / s ≤ b / s := fun h ↦ Int.ediv_le_ediv hs0 h
    simp only [hE, hD] at hDκ ⊢
    rcases le_total 0 (m κ) with h0 | h0
    · have a1 : 0 ≤ q κ := by simpa [min_eq_left h0] using hq1
      have a2 : q κ ≤ m κ := by simpa [max_eq_right h0] using hq2
      have b1 := hmono (show A κ ≤ A κ + q κ by linarith)
      have b2 := hmono (show A κ + q κ ≤ A κ + m κ by linarith)
      generalize A κ / s = u1 at *
      generalize (A κ + q κ) / s = u2 at *
      generalize (A κ + m κ) / s = u3 at *
      omega
    · have a1 : m κ ≤ q κ := by simpa [min_eq_right h0] using hq1
      have a2 : q κ ≤ 0 := by simpa [max_eq_left h0] using hq2
      have b1 := hmono (show A κ + q κ ≤ A κ by linarith)
      have b2 := hmono (show A κ + m κ ≤ A κ + q κ by linarith)
      generalize A κ / s = u1 at *
      generalize (A κ + q κ) / s = u2 at *
      generalize (A κ + m κ) / s = u3 at *
      omega
  -- assemble the coordinates
  have hcl : ∀ κ, torusCoarse s K y κ =
      torusCoarse s K x κ + ((E κ : ℤ) : ZMod K) := fun κ ↦ by
    rw [cl, cx]
    simp only [hE]
    push_cast
    ring
  have hcx' : ∀ κ, torusCoarse s K x' κ = torusCoarse s K x κ + ((D κ : ℤ) : ZMod K) :=
    fun κ ↦ by
      rw [cx', cx]
      simp only [hD]
      push_cast
      ring
  by_cases hall : ∀ κ, E κ = 0
  · exact Or.inl (funext fun κ ↦ by rw [hcl, hall κ, Int.cast_zero, add_zero])
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    refine Or.inr (funext fun κ ↦ ?_)
    rw [hcl, hcx']
    by_cases hκi : κ = i
    · subst hκi
      rcases hEd κ with h0 | h0
      · exact absurd h0 hi
      · rw [h0]
    · -- outside the direction of `i` the cubes agree
      have hDi : D i ≠ 0 := by
        rcases hEd i with h0 | h0
        · exact absurd h0 hi
        · exact h0 ▸ hi
      have hxi : torusCoarse s K x i ≠ torusCoarse s K x' i := by
        intro he
        obtain ⟨d, -, hDd', h0⟩ := hDd i
        exact hDi (hDd'.trans (h0 he))
      have hxκ : torusCoarse s K x κ = torusCoarse s K x' κ := by
        rcases hxx' with he | hadj
        · rw [he]
        · obtain ⟨-, j, hj⟩ := cubeWallGraph_adj_iff.1 hadj
          have hji : j = i := by
            by_contra hji
            apply hxi
            rcases hj with hj | hj
            · rw [← hj]
              simp [Ne.symm hji]
            · rw [hj]
              simp [Ne.symm hji]
          subst hji
          rcases hj with hj | hj
          · rw [← hj]
            simp [hκi]
          · rw [hj]
            simp [hκi]
      obtain ⟨d, -, hDκ, h0⟩ := hDd κ
      rcases hEd κ with hE0 | hE0
      · rw [hE0, hDκ, h0 hxκ]
      · rw [hE0]

/-- **The six paths between two sites of one cube or of two face-adjacent cubes** stay in these
cubes ([RN1, §2.2]): for `K ≥ 5`, every link of a coordinate-order path from `x` with the offset
`torusOffset x x'` starts and ends in the block of `x` or in that of `x'`. -/
theorem torusCoarse_site_of_mem_pathLinks {s K : ℕ} [NeZero s] [NeZero K] (hK : 5 ≤ K)
    {x x' : ι → ZMod (s * K)}
    (hxx' : torusCoarse s K x = torusCoarse s K x' ∨
      (cubeWallGraph ι (ZMod K)).Adj (torusCoarse s K x) (torusCoarse s K x'))
    {w : List (ι × Bool)} (hw : w ∈ contourFamily (torusOffset x x'))
    {l : LatticeLink (ι → ZMod (s * K)) ι} (hl : l ∈ pathLinks (Pi.single · 1) x w) :
    (torusCoarse s K l.site = torusCoarse s K x ∨
        torusCoarse s K l.site = torusCoarse s K x') ∧
      (torusCoarse s K (l.site + Pi.single l.dir 1) = torusCoarse s K x ∨
        torusCoarse s K (l.site + Pi.single l.dir 1) = torusCoarse s K x') := by
  obtain ⟨q, hq, hq1, hsite⟩ := exists_eq_of_mem_pathLinks_of_mem_contourFamily hw hl
  rw [sum_zsmul_single_one] at hsite
  refine ⟨torusCoarse_of_mem_offsetBox hK hxx' hq hsite, torusCoarse_of_mem_offsetBox hK hxx'
    (q := q + Pi.single l.dir 1) (fun κ ↦ ?_) ?_⟩
  · obtain ⟨h1, h2⟩ := hq κ
    by_cases hκ : κ = l.dir
    · subst hκ
      simp only [Pi.add_apply, Pi.single_eq_same]
      exact ⟨by omega, hq1⟩
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hκ, add_zero]
      exact ⟨h1, h2⟩
  · rw [hsite, add_assoc]
    congr 1
    funext κ
    by_cases hκ : κ = l.dir
    · subst hκ
      simp
    · simp [Pi.single_eq_of_ne hκ]

/-- **The bonds near a polymer at radius `R`**: the bonds with an end point within sup distance
`R` lattice steps (shortest lift) of a site over `X`. [RN1, §2.2] states the local gauge
requirement on the "bonds at distance at most one from `X`", a bond being that close when it has
an end point at distance at most one (RNM1.tex:515–522, :1146, :1392); distances are between
photon sites (RNM1.tex:342). At mesh `η_k = n⁻¹` (`IsLocallyRegular n`) RN1's distance one is
`R = n`. -/
def nearLinks {T K : ℕ} (R : ℕ) (cb : (ι → ZMod T) → ι → ZMod K) (X : Finset (ι → ZMod K)) :
    Set (LatticeLink (ι → ZMod T) ι) :=
  {l | ∃ y, cb y ∈ X ∧ ((∀ σ, (l.site σ - y σ).valMinAbs.natAbs ≤ R) ∨
    ∀ σ, (l.target (Pi.single · 1) σ - y σ).valMinAbs.natAbs ≤ R)}

omit [Fintype ι] [DecidableEq C] [Fintype C] in
/-- The bonds near a polymer increase with the radius. -/
theorem nearLinks_mono {T K R R' : ℕ} (h : R ≤ R') (cb : (ι → ZMod T) → ι → ZMod K)
    (X : Finset (ι → ZMod K)) : nearLinks R cb X ⊆ nearLinks R' cb X := by
  rintro l ⟨y, hy, hl | hl⟩
  · exact ⟨y, hy, Or.inl fun σ ↦ (hl σ).trans h⟩
  · exact ⟨y, hy, Or.inr fun σ ↦ (hl σ).trans h⟩

omit [Fintype ι] [DecidableEq C] [Fintype C] in
/-- A bond based at a site over `X` is near `X` at every radius. -/
theorem mem_nearLinks_of_cb_mem {T K : ℕ} (R : ℕ) {cb : (ι → ZMod T) → ι → ZMod K}
    {X : Finset (ι → ZMod K)} {l : LatticeLink (ι → ZMod T) ι} (hl : cb l.site ∈ X) :
    l ∈ nearLinks R cb X :=
  ⟨l.site, hl, Or.inl fun σ ↦ by simp⟩

omit [Fintype ι] [DecidableEq C] [Fintype C] in
/-- **The base point of a bond near `X`** is within `R + 1` steps of a site over `X`. -/
theorem exists_natAbs_valMinAbs_le_of_mem_nearLinks {T K R : ℕ} [NeZero T]
    {cb : (ι → ZMod T) → ι → ZMod K} {X : Finset (ι → ZMod K)} {l : LatticeLink (ι → ZMod T) ι}
    (hl : l ∈ nearLinks R cb X) :
    ∃ y, cb y ∈ X ∧ ∀ σ, (l.site σ - y σ).valMinAbs.natAbs ≤ R + 1 := by
  obtain ⟨y, hy, hl | hl⟩ := hl
  · exact ⟨y, hy, fun σ ↦ (hl σ).trans (Nat.le_succ R)⟩
  · refine ⟨y, hy, fun σ ↦ ?_⟩
    have h := ZMod.natAbs_valMinAbs_add_le
      (l.site σ + (Pi.single l.dir 1 : ι → ZMod T) σ - y σ) (-(Pi.single l.dir 1 : ι → ZMod T) σ)
    have h1 : (-(Pi.single l.dir 1 : ι → ZMod T) σ).valMinAbs.natAbs ≤ 1 := by
      rw [ZMod.natAbs_valMinAbs_neg]
      rcases eq_or_ne σ l.dir with rfl | hσ
      · rw [Pi.single_eq_same, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one_eq_one_mod]
        exact (min_le_left _ _).trans (Nat.mod_le _ _)
      · simp [Pi.single_eq_of_ne hσ]
    have e : l.site σ + (Pi.single l.dir 1 : ι → ZMod T) σ - y σ +
        -(Pi.single l.dir 1 : ι → ZMod T) σ = l.site σ - y σ := by ring
    simp only [LatticeLink.target, Pi.add_apply] at hl
    rw [e] at h
    exact (h.trans (Int.natAbs_add_le _ _)).trans (add_le_add (hl σ) h1)

omit [Fintype ι] [DecidableEq C] [Fintype C] in
/-- The base point of a bond near `X` is within `R + 1` steps of a site over `X` (real form, the
premise `hnear` of `exists_centre_hgeom`). -/
theorem abs_valMinAbs_le_of_mem_nearLinks {T K R : ℕ} [NeZero T]
    {cb : (ι → ZMod T) → ι → ZMod K} {X : Finset (ι → ZMod K)} {l : LatticeLink (ι → ZMod T) ι}
    (hl : l ∈ nearLinks R cb X) :
    ∃ y, cb y ∈ X ∧ ∀ σ, |(((l.site σ - y σ).valMinAbs : ℤ) : ℝ)| ≤ R + 1 := by
  obtain ⟨y, hy, h⟩ := exists_natAbs_valMinAbs_le_of_mem_nearLinks hl
  refine ⟨y, hy, fun σ ↦ ?_⟩
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h σ

/-- **The six-path links of a chain pair are near `X`** ([RN1, §2.2, §3.2]) at every radius: for
`K ≥ 5`, with the cube of a chain site the block of its photon site and the centres in their
cubes, these links are based over `X`. -/
theorem mem_nearLinks_of_isChainPair {s K : ℕ} [NeZero s] [NeZero K] (R : ℕ) (hK : 5 ≤ K)
    {pos : V → ι → ZMod (s * K)} {cube : V → ι → ZMod K}
    (hcube : ∀ v, cube v = torusCoarse s K (pos v)) {ctr : (ι → ZMod K) → V → V}
    (hctr : ∀ c w, cube (ctr c w) = c) {X : Finset (ι → ZMod K)} {a b : V}
    (h : IsChainPair (cubeWallGraph ι (ZMod K)) cube ctr X a b) :
    ∀ w ∈ contourFamily (torusOffset (pos a) (pos b)),
      ∀ l ∈ pathLinks (Pi.single · 1) (pos a) w, l ∈ nearLinks R (torusCoarse s K) X := by
  intro w hw l hl
  obtain ⟨ha, hb, hab⟩ := h.cube_mem_and hctr
  rw [hcube] at ha hb hab
  rw [hcube] at hab
  refine mem_nearLinks_of_cb_mem R ?_
  rcases (torusCoarse_site_of_mem_pathLinks hK hab hw hl).1 with he | he <;> rw [he]
  · exact ha
  · exact hb

/-- **`hu` of `weightedCoeffNorm_ι_chainImg_le` for the transport of the chain pairs**: if
`|Im (𝒜 + 𝒞)| ≤ ε`, the transport `U_{𝒜 + 𝒞}` of a chain pair and its inverse are at most
`e^{|q| #ι (2 s - 1) ε}`. -/
theorem norm_pairTransport_chainPair_le {T K : ℕ} [NeZero K] (cb : (ι → ZMod T) → ι → ZMod K)
    {s : ℕ}
    (hcb : ∀ y y' σ, (((y σ - y' σ).valMinAbs.natAbs : ℕ) : ℝ) ≤
      s * (((cb y σ - cb y' σ).valMinAbs.natAbs : ℕ) : ℝ) + (s - 1))
    {pos : V → ι → ZMod T} {cube : V → ι → ZMod K} (hcube : ∀ v, cube v = cb (pos v))
    {ctr : (ι → ZMod K) → V → V} (hctr : ∀ c w, cube (ctr c w) = c) {X : Finset (ι → ZMod K)}
    (q : ℝ) {ζ : (LatticeLink (ι → ZMod T) ι → ℂ) × (LatticeLink (ι → ZMod T) ι → ℂ)} {ε : ℝ}
    (hε : 0 ≤ ε) (hB : ∀ l, |(ζ.1 l + ζ.2 l).im| ≤ ε) {a b : V}
    (h : IsChainPair (cubeWallGraph ι (ZMod K)) cube ctr X a b) :
    ‖pairTransport q (ζ.1 + ζ.2) (pos a) (pos b)‖ ≤
        Real.exp (|q| * (Fintype.card ι * (2 * s - 1)) * ε) ∧
      ‖(pairTransport q (ζ.1 + ζ.2) (pos a) (pos b))⁻¹‖ ≤
        Real.exp (|q| * (Fintype.card ι * (2 * s - 1)) * ε) :=
  norm_pairTransport_total_le hε hB
    (sum_natAbs_torusOffset_le_of_isChainPair cb hcb hcube hctr h)

/-- **`hu` of `gaugeSubst_chainImg` for the transport of the chain pairs**: if
`ζ₁ = (𝒜 - ∇λ, 𝒞 - ∇λ')` on the bonds near `X`, the transport of a chain pair changes by
`e^{i q (Λ(a) - Λ(b))}`, `Λ = λ + λ'`. -/
theorem pairTransport_chainPair_gauge {s K : ℕ} [NeZero s] [NeZero K] (R : ℕ) (hK : 5 ≤ K)
    {pos : V → ι → ZMod (s * K)} {cube : V → ι → ZMod K}
    (hcube : ∀ v, cube v = torusCoarse s K (pos v)) {ctr : (ι → ZMod K) → V → V}
    (hctr : ∀ c w, cube (ctr c w) = c) {X : Finset (ι → ZMod K)} (q : ℝ)
    {ζ ζ₁ : (LatticeLink (ι → ZMod (s * K)) ι → ℂ) × (LatticeLink (ι → ZMod (s * K)) ι → ℂ)}
    (lam lam' : (ι → ZMod (s * K)) → ℝ)
    (h₁ : ∀ l ∈ nearLinks R (torusCoarse s K) X,
      ζ₁.1 l = ζ.1 l - (gradient (Pi.single · 1) lam l : ℂ))
    (h₂ : ∀ l ∈ nearLinks R (torusCoarse s K) X,
      ζ₁.2 l = ζ.2 l - (gradient (Pi.single · 1) lam' l : ℂ)) {a b : V}
    (h : IsChainPair (cubeWallGraph ι (ZMod K)) cube ctr X a b) :
    pairTransport q (ζ₁.1 + ζ₁.2) (pos a) (pos b) =
      Complex.exp (Complex.I * q * ((((lam + lam') (pos a) : ℝ) : ℂ) -
        (((lam + lam') (pos b) : ℝ) : ℂ))) * pairTransport q (ζ.1 + ζ.2) (pos a) (pos b) := by
  have hmem := mem_nearLinks_of_isChainPair R hK hcube hctr h
  rw [pairTransport_total_gauge q lam lam' (fun w hw l hl ↦ h₁ l (hmem w hw l hl))
    (fun w hw l hl ↦ h₂ l (hmem w hw l hl))]

end Pairs

end AbelianGauge.Extraction
