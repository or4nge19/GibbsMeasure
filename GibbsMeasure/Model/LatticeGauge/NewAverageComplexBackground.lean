/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexLocalGauge
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexAxialBall
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexCurlBallLogs
public import GibbsMeasure.Model.LatticeGauge.CornerBoxExtensionC
public import GibbsMeasure.Model.LatticeGauge.AxialCutoffLog
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerSlice

/-!
# The continued source chart at every background with small plaquettes

T. Bałaban, CMP 98 (1985), 17, proof of Proposition 1 (the axial gauge `V₀ = V^{v₀}`); CMP 99
(1985), 389, (1.7)–(1.8), (1.17)–(1.18), (1.23)–(1.26), (1.32) (`|∇_{U₀} A|`); CMP 102 (1985), 255,
(189): the continued source chart `towerNewCoordC` on a link `c` of level `i` at a unitary
background `U` whose plaquettes are all within `ε₁ η²` of `1` is computed, up to the conjugation
`Ad(g_i(c₋))⁻¹`, at the background `exp (i Z₀)` of the curl-aware ball (`Z₀ = axialCutoffLog U y R`,
the cut-off axial logarithm from a fine site `y` of the block of `c₋`, `R = 2 d L^{K-i}`) and the
field `Ŷ = E (Ad(g) Z)`, `g` the axial frames from `y` and `E` the additive axial extension from the
box of side `6 R + 2` about `y` (`cornerBoxExtensionC`, cut-off `torusCutoff R (2 R) y`). The read
region of the chart lies in the axial ball (`torusDist_le_two_mul_of_mem_towerBlockPairLinks`),
the logarithms read at `(exp (i Z₀), Ŷ)` are in the ball of conjugation covariance of `log`
(`exists_towerNewCoordC_curlBall_logs`), and `Ŷ` lies in the flat curl-aware ball whenever `Z` lies
in the **covariant** curl-aware ball at `U` (`covariantCurlScaling`, CMP 99a (1.32)).

* `cornerBox_supp_torusCutoff`: the cut-off `torusCutoff W r y` is supported one step inside the
  box of side `2 (r + W) + 2` with corner `y - (r + W)` (two steps from its upper faces).
* `torusDist_le_of_val_sub_le`: a site of that box is within `d (r + W + 1)` of `y`.
* `norm_curlC_frameConjC_baseFrame_le`: the flat curl of `Ad(g) Z`, `g` the axial frames, is at
  most the covariant curl of `Z` at `U` plus `30 δ s` where the links of the axial gauge are
  within `δ` of `1` (`norm_curlC_sub_covariantCurlC_le`, `covariantCurlC_gaugeTransform`).
* `torusDist_le_of_inCornerBox`, `norm_ofFun_cornerBoxExtensionC_frameConjC_le`: the extension of
  `Ad(g) Z` lies in the flat curl-aware ball of radius `32 d ρ` when `Z` lies in the covariant one
  of radius `ρ` (constants ours); `axialTorus_le`: the torus side bounds (`N ≥ N₀`, ours).
* `exists_towerNewCoordC_eq_unitaryConj_smallPlaquettes`: on each link the chart is `Ad(u)` of the
  chart of AVG-X at `(exp (i Z₀), E Z)`, `E` linear.
* `exists_towerNewCoordC_covariantCurlBall` (**brief item (d)**): the widened theorem — every
  background with plaquettes within `ε₁ η²` of `1`, fields in the covariant curl-aware ball
  (`exists_towerNewCoordC_curlBall` is kept).
-/

@[expose] public section

open Complex NormedSpace
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-! ### The cut-off in a box -/

section Box

variable {n : ℕ} [NeZero n]

omit [Fintype ι] [LinearOrder ι] in
/-- The offset `(x ν - (y ν - m)).val` of a site whose coordinate `ν` is within `m - 1` of `y`
(and `2 m < n`) is `(x ν - y ν).valMinAbs + m`. -/
theorem val_sub_sub_eq_of_natAbs_le {m : ℕ} (hn : 2 * m ≤ n) (y x : ι → ZMod n) (ν : ι)
    (h : (x ν - y ν).valMinAbs.natAbs + 1 ≤ m) :
    ((x ν - (y ν - (m : ZMod n))).val : ℤ) = (x ν - y ν).valMinAbs + m := by
  set v := (x ν - y ν).valMinAbs with hv
  have hk0 : 0 ≤ v + m := by omega
  have e : x ν - (y ν - (m : ZMod n)) = ((v + m : ℤ) : ZMod n) := by
    push_cast
    rw [hv, ZMod.coe_valMinAbs]
    ring
  rw [e, ZMod.val_intCast, Int.emod_eq_of_lt hk0 (by omega)]

omit [LinearOrder ι] in
/-- **The cut-off is supported one step inside the box** of side `2 (r + W) + 2` with corner
`c = y - (r + W)` (two steps from its upper faces), for `W ≥ 1` and `2 (r + W) + 2 ≤ n`. -/
theorem cornerBox_supp_torusCutoff {W r : ℕ} (hW : 1 ≤ W) (hn : 2 * (r + W) + 2 ≤ n)
    {y c : ι → ZMod n} (hc : ∀ ν, c ν = y ν - ((r + W : ℕ) : ZMod n)) (x : ι → ZMod n)
    (hx : torusCutoff W r y x ≠ 0) (ν : ι) :
    1 ≤ (x ν - c ν).val ∧ (x ν - c ν).val + 2 < 2 * (r + W) + 2 := by
  have hcν : (x ν - y ν).valMinAbs.natAbs ≤ r + (W - 1) := by
    by_contra h
    push Not at h
    exact hx (Finset.prod_eq_zero (Finset.mem_univ ν) (smoothWindow_eq_zero h))
  have e := val_sub_sub_eq_of_natAbs_le (m := r + W) (by omega) y x ν (by omega)
  rw [← hc] at e
  constructor <;> omega

omit [LinearOrder ι] in
/-- **A site of the box** of side `2 m + 2` with corner `c = y - m` is within `d (m + 1)` of
`y`. -/
theorem torusDist_le_of_val_sub_le {m : ℕ} {y c : ι → ZMod n}
    (hc : ∀ ν, c ν = y ν - (m : ZMod n)) (x : ι → ZMod n)
    (hx : ∀ ν, (x ν - c ν).val ≤ 2 * m + 1) :
    torusDist x y ≤ Fintype.card ι * ((m : ℝ) + 1) := by
  rw [torusDist]
  calc ∑ ν, ((x ν - y ν).valMinAbs.natAbs : ℝ) ≤ ∑ _ν : ι, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun ν _ ↦ by
          set k := (x ν - c ν).val with hk
          have e : (((k : ℤ) - m : ℤ) : ZMod n) = x ν - y ν := by
            push_cast
            rw [hk, ZMod.natCast_zmod_val, hc]
            ring
          have h1 := natAbs_valMinAbs_le_of_intCast_eq e
          have h2 := hx ν
          have h3 : ((k : ℤ) - m).natAbs ≤ m + 1 := by omega
          exact_mod_cast h1.trans h3
    _ = Fintype.card ι * ((m : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The base sites of the links of a plaquette of the box** of side `2 m + 2` with corner
`c = y - m` (`2 m + 2 ≤ n`) are within `d (m + 1)` of `y`. -/
theorem torusDist_le_of_inCornerBox {m : ℕ} (hn : 2 * m + 2 ≤ n) {y c : ι → ZMod n}
    (hc : ∀ ν, c ν = y ν - (m : ZMod n)) {p : LatticePlaquette (ι → ZMod n) ι}
    (hp : p.InCornerBox c (2 * m + 2)) :
    torusDist p.site y ≤ Fintype.card ι * ((m : ℝ) + 1) ∧
      torusDist (p.site + Pi.single p.dir1 1) y ≤ Fintype.card ι * ((m : ℝ) + 1) ∧
      torusDist (p.site + Pi.single p.dir2 1) y ≤ Fintype.card ι * ((m : ℝ) + 1) := by
  obtain ⟨j, hj, h1, h2⟩ := hp
  have hoff (ν : ι) : (p.site ν - c ν).val = j ν := by
    rw [← hj]
    simp only [cornerBoxSite, add_sub_cancel_left]
    exact ZMod.val_natCast_of_lt ((j ν).2.trans_le hn)
  have hle (ν : ι) : (j ν : ℕ) ≤ 2 * m + 1 := by
    have := (j ν).2
    omega
  have hstep (μ : ι) (hμ : (j μ : ℕ) + 1 < 2 * m + 2) :
      torusDist (p.site + Pi.single μ 1) y ≤ Fintype.card ι * ((m : ℝ) + 1) := by
    refine torusDist_le_of_val_sub_le hc _ fun ν ↦ ?_
    by_cases hν : ν = μ
    · subst hν
      rw [val_add_single_sub_self _ _ _ (by rw [hoff]; omega), hoff]
      omega
    · rw [add_single_sub_of_ne _ _ hν, hoff]
      exact hle ν
  exact ⟨torusDist_le_of_val_sub_le hc _ fun ν ↦ (hoff ν).trans_le (hle ν), hstep _ h1,
    hstep _ h2⟩

end Box

/-! ### The flat curl after the axial gauge -/

/-- **The flat curl of the field after the axial gauge**: if the four links of `p` in the axial
gauge `baseAxial U y` are within `δ` of `1` and the links of `Z` are at most `s`, the flat curl of
`Ad(g) Z`, `g = baseFrame U y`, is at most `‖h^U_{∂p}(Z)‖ + 30 δ s`, `h^U` the covariant curl at
`U` (`norm_curlC_sub_covariantCurlC_le`, `covariantCurlC_gaugeTransform`). -/
theorem norm_curlC_frameConjC_baseFrame_le {M : ℕ} [NeZero M]
    (U : LatticeLink (ι → ZMod M) ι → unitary A) (y : ι → ZMod M)
    (Z : LatticeLink (ι → ZMod M) ι → A) (p : LatticePlaquette (ι → ZMod M) ι) {δ s : ℝ}
    (hs : ∀ l, ‖Z l‖ ≤ s)
    (h₁ : ‖((baseAxial U y ⟨p.site, p.dir1⟩ : unitary A) : A) - 1‖ ≤ δ)
    (h₂ : ‖((baseAxial U y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ : unitary A) : A) - 1‖ ≤ δ)
    (h₃ : ‖((baseAxial U y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ : unitary A) : A) - 1‖ ≤ δ)
    (h₄ : ‖((baseAxial U y ⟨p.site, p.dir2⟩ : unitary A) : A) - 1‖ ≤ δ) :
    ‖curlC (Pi.single · 1) (frameConjC (baseFrame U y) Z) p‖ ≤
      ‖covariantCurlC (Pi.single · 1) U Z p‖ + 30 * δ * s := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h₁
  have key := norm_curlC_sub_covariantCurlC_le (baseAxial U y) (frameConjC (baseFrame U y) Z) p
    h₁ h₂ h₃ h₄
  have hcov : covariantCurlC (Pi.single · 1) (baseAxial U y) (frameConjC (baseFrame U y) Z) p =
      unitaryConj (baseFrame U y p.site) (covariantCurlC (Pi.single · 1) U Z p) :=
    covariantCurlC_gaugeTransform _ U (baseFrame U y) Z p
  rw [hcov] at key
  have hc : curlC (Pi.single · 1) (frameConjC (baseFrame U y) Z) p =
      frameConjC (baseFrame U y) Z ⟨p.site, p.dir1⟩ +
        frameConjC (baseFrame U y) Z ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
        frameConjC (baseFrame U y) Z ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ -
        frameConjC (baseFrame U y) Z ⟨p.site, p.dir2⟩ := by
    simp only [curlC, curl_apply]
  have hf (l : LatticeLink (ι → ZMod M) ι) : ‖frameConjC (baseFrame U y) Z l‖ ≤ s := by
    rw [frameConjC_apply, norm_unitaryConj_apply]
    exact hs l
  rw [hc]
  have e2 := hf ⟨p.site + Pi.single p.dir1 1, p.dir2⟩
  have e3 := hf ⟨p.site + Pi.single p.dir2 1, p.dir1⟩
  have e4 := hf ⟨p.site, p.dir2⟩
  calc _ ≤ ‖covariantCurlC (Pi.single · 1) U Z p‖ +
        10 * δ * (‖frameConjC (baseFrame U y) Z ⟨p.site + Pi.single p.dir1 1, p.dir2⟩‖ +
          ‖frameConjC (baseFrame U y) Z ⟨p.site + Pi.single p.dir2 1, p.dir1⟩‖ +
          ‖frameConjC (baseFrame U y) Z ⟨p.site, p.dir2⟩‖) := by
        have := norm_le_insert' (frameConjC (baseFrame U y) Z ⟨p.site, p.dir1⟩ +
          frameConjC (baseFrame U y) Z ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
          frameConjC (baseFrame U y) Z ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ -
          frameConjC (baseFrame U y) Z ⟨p.site, p.dir2⟩)
          (unitaryConj (baseFrame U y p.site) (covariantCurlC (Pi.single · 1) U Z p))
        rw [norm_unitaryConj_apply] at this
        linarith
    _ ≤ _ := by nlinarith

/-! ### The extension of the field after the axial gauge -/

/-- **The extension of the field after the axial gauge lies in the flat curl-aware ball**: for the
box of side `6 R + 2` about `y` (corner `y - 3 R`) and the cut-off `torusCutoff R (2 R) y`, if
all plaquettes of `U` are within `ε₁ η²` of `1`, `30 ε₁ R' η ≤ 1` with `R' = d (3 R + 1)`, and the
links and covariant curls of `Z` at `U` are at most `ρ η` and `ρ η²` (the covariant curl-aware ball
of CMP 99a (1.32)), then `E (Ad(g) Z)` has curl-aware norm at most `32 d ρ` (constants ours). -/
theorem norm_ofFun_cornerBoxExtensionC_frameConjC_le {M : ℕ} [NeZero M] {η ρ ε₁ : ℝ}
    (hη : 0 < η) {U : LatticeLink (ι → ZMod M) ι → unitary A} (y : ι → ZMod M) {R : ℕ}
    (hR : 1 ≤ R) (hMℓ : 2 * (2 * R + R) + 2 ≤ M)
    (hMR : 2 * (Fintype.card ι * (2 * R + R + 1) + 1) ≤ M)
    (hp : ∀ p : LatticePlaquette (ι → ZMod M) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ ε₁ * η ^ 2)
    (hε₁ : 0 ≤ ε₁)
    (hRη : ((Fintype.card ι * (2 * R + R + 1) : ℕ) : ℝ) * η * (30 * ε₁) ≤ 1) (hρ : 0 ≤ ρ)
    (Z : LatticeLink (ι → ZMod M) ι → A) (hZl : ∀ l, ‖Z l‖ ≤ ρ * η)
    (hZc : ∀ p, ‖covariantCurlC (Pi.single · 1) U Z p‖ ≤ ρ * η ^ 2) :
    ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A M η hη)
      (cornerBoxExtensionC (Finset.univ : Finset ι).toList
        (fun ν ↦ y ν - ((2 * R + R : ℕ) : ZMod M)) (fun z ↦ torusCutoff R (2 * R) y z)
        (frameConjC (baseFrame U y) Z))‖ ≤ 32 * Fintype.card ι * ρ := by
  set d : ℕ := Fintype.card ι with hd
  set c₀ : ι → ZMod M := fun ν ↦ y ν - ((2 * R + R : ℕ) : ZMod M) with hc₀
  set χ : (ι → ZMod M) → ℝ := fun z ↦ torusCutoff R (2 * R) y z with hχ
  set R' : ℕ := d * (2 * R + R + 1) with hR'
  have hc : ∀ ν, c₀ ν = y ν - ((2 * R + R : ℕ) : ZMod M) := fun _ ↦ rfl
  have ho : (Finset.univ : Finset ι).toList.Nodup := Finset.nodup_toList _
  have ho' : ∀ μ, μ ∈ (Finset.univ : Finset ι).toList := fun μ ↦ by simp
  have hℓ : 2 * (2 * R + R) + 2 ≤ M := hMℓ
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hχ0 : ∀ x, 0 ≤ χ x := fun x ↦ torusCutoff_nonneg _ _ _ _
  have hχ1 : ∀ x, χ x ≤ 1 := fun x ↦ torusCutoff_le_one (by omega) _ _ _
  have hκ : ∀ x μ, |χ (x + Pi.single μ 1) - χ x| ≤ (R : ℝ)⁻¹ :=
    fun x μ ↦ abs_torusCutoff_add_single_sub_le (by omega) _ _ _ _
  have hsupp : ∀ x, χ x ≠ 0 → ∀ ν, 1 ≤ (x ν - c₀ ν).val ∧
      (x ν - c₀ ν).val + 2 < 2 * (2 * R + R) + 2 :=
    fun x hx ν ↦ cornerBox_supp_torusCutoff hR hℓ hc x hx ν
  have hs : ∀ l, ‖frameConjC (baseFrame U y) Z l‖ ≤ ρ * η := fun l ↦ by
    rw [frameConjC_apply, norm_unitaryConj_apply]
    exact hZl l
  have hρη : 0 ≤ ρ * η := mul_nonneg hρ hη.le
  have hρη2 : 0 ≤ ρ * η ^ 2 := by positivity
  -- the flat curls of `Ad(g) Z` on the plaquettes of the box
  have hbox : ∀ p : LatticePlaquette (ι → ZMod M) ι, p.InCornerBox c₀ (2 * (2 * R + R) + 2) →
      ‖curlC (Pi.single · 1) (frameConjC (baseFrame U y) Z) p‖ ≤ 2 * (ρ * η ^ 2) := by
    intro p hpb
    obtain ⟨t₁, t₂, t₃⟩ := torusDist_le_of_inCornerBox hℓ hc hpb
    have hcast : (d : ℝ) * (((2 * R + R : ℕ) : ℝ) + 1) = ((R' : ℕ) : ℝ) := by
      rw [hR']; push_cast; ring
    have hδ : 0 ≤ ε₁ * η ^ 2 := by positivity
    have hpR : ∀ q : LatticePlaquette (ι → ZMod M) ι, torusDist q.site y ≤ R' + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) U q : unitary A) : A) - 1‖ ≤ ε₁ * η ^ 2 :=
      fun q _ ↦ hp q
    have hb (l : LatticeLink (ι → ZMod M) ι) (hl : torusDist l.site y ≤ R') :
        ‖((baseAxial U y l : unitary A) : A) - 1‖ ≤ R' * (ε₁ * η ^ 2) :=
      norm_baseAxial_sub_one_le_of_le hδ y hMR hpR l hl
    have key := norm_curlC_frameConjC_baseFrame_le U y Z p hZl
      (hb ⟨p.site, p.dir1⟩ (t₁.trans_eq hcast)) (hb ⟨p.site + Pi.single p.dir1 1, p.dir2⟩
        (t₂.trans_eq hcast)) (hb ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ (t₃.trans_eq hcast))
      (hb ⟨p.site, p.dir2⟩ (t₁.trans_eq hcast))
    refine key.trans ?_
    have e : 30 * ((R' : ℝ) * (ε₁ * η ^ 2)) * (ρ * η) =
        ((R' : ℝ) * η * (30 * ε₁)) * (ρ * η ^ 2) := by ring
    have h2 : ((R' : ℝ) * η * (30 * ε₁)) * (ρ * η ^ 2) ≤ ρ * η ^ 2 :=
      mul_le_of_le_one_left hρη2 hRη
    linarith [hZc p]
  rw [CurlNorm.norm_le_iff (by positivity)]
  refine ⟨fun l ↦ ?_, fun p ↦ ?_⟩
  · rw [ScaledSup.toFun_ofFun]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Fintype.card_pos_iff.2 ⟨l.dir⟩
    refine (norm_cornerBoxExtensionC_le ho hℓ hχ0 hχ1 hκ hsupp hρη hs l).trans ?_
    change ρ * η + (R : ℝ)⁻¹ * (d * ((2 * (2 * R + R) + 2 : ℕ) : ℝ) * (ρ * η)) ≤
      32 * d * ρ * η
    have h8 : (R : ℝ)⁻¹ * ((2 * (2 * R + R) + 2 : ℕ) : ℝ) ≤ 8 := by
      rw [inv_mul_le_iff₀ hR0]
      push_cast
      have : (1 : ℝ) ≤ R := by exact_mod_cast hR
      linarith
    have e : (R : ℝ)⁻¹ * (d * ((2 * (2 * R + R) + 2 : ℕ) : ℝ) * (ρ * η)) =
        ((R : ℝ)⁻¹ * ((2 * (2 * R + R) + 2 : ℕ) : ℝ)) * (d * (ρ * η)) := by ring
    rw [e]
    have h0 : 0 ≤ (d : ℝ) * (ρ * η) := by positivity
    have := mul_le_mul_of_nonneg_right h8 h0
    nlinarith
  · rw [ScaledSup.toFun_ofFun]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Fintype.card_pos_iff.2 ⟨p.dir1⟩
    refine (norm_curlC_cornerBoxExtensionC_le ho ho' hℓ hχ0 hχ1 hκ hsupp
      (by positivity : (0 : ℝ) ≤ 2 * (ρ * η ^ 2)) hbox p).trans ?_
    change 2 * (ρ * η ^ 2) + 2 * (R : ℝ)⁻¹ * (((d : ℝ) - 1) *
      ((2 * (2 * R + R) + 2 : ℕ) : ℝ) * (2 * (ρ * η ^ 2))) ≤ 32 * d * ρ * η ^ 2
    have h8 : (R : ℝ)⁻¹ * ((2 * (2 * R + R) + 2 : ℕ) : ℝ) ≤ 8 := by
      rw [inv_mul_le_iff₀ hR0]
      push_cast
      have : (1 : ℝ) ≤ R := by exact_mod_cast hR
      linarith
    have e : 2 * (R : ℝ)⁻¹ * (((d : ℝ) - 1) * ((2 * (2 * R + R) + 2 : ℕ) : ℝ) *
        (2 * (ρ * η ^ 2))) = ((R : ℝ)⁻¹ * ((2 * (2 * R + R) + 2 : ℕ) : ℝ)) *
          (4 * ((d : ℝ) - 1) * (ρ * η ^ 2)) := by ring
    rw [e]
    have h0 : 0 ≤ 4 * ((d : ℝ) - 1) * (ρ * η ^ 2) := by
      have : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
      positivity
    have := mul_le_mul_of_nonneg_right h8 h0
    nlinarith


/-- The torus side bounds of the axial construction on a link of level `i` (`P = L^{K-i}`,
`R = 2 d P`), from `P N ≤ M` and `N ≥ 12 d² + 2 d + 4`. -/
theorem axialTorus_le {d P N M c : ℕ} (hP : 1 ≤ P) (hMP : P * N ≤ M)
    (hN : 12 * d ^ 2 + 2 * d + 4 + c ≤ N) :
    2 * ((d * (3 * (2 * d * P)) + 1) + 1) ≤ M ∧ 2 * (2 * d * P + 1) ≤ M ∧
      2 * (2 * (2 * d * P) + 2 * d * P) + 2 ≤ M ∧
      2 * (d * (2 * (2 * d * P) + 2 * d * P + 1) + 1) ≤ M := by
  have hNP : (12 * d ^ 2 + 2 * d + 4 + c) * P ≤ N * P := Nat.mul_le_mul_right P hN
  have hdP : d ≤ d * P := Nat.le_mul_of_pos_right d hP
  have hMN : N * P ≤ M := by rw [mul_comm]; exact hMP
  have hd2 : d * P ≤ d ^ 2 * P := Nat.mul_le_mul_right P (Nat.le_self_pow two_ne_zero d)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-! ### The chart on a link through the axial gauge -/

section Chart

variable {L : ℕ} [NeZero L]

variable (A L) in
/-- **The continued source chart on a link through the axial gauge** (CMP 98 (1985), 17, proof
of Proposition 1; CMP 99 (1985), 389, (1.17)–(1.18), (1.23)–(1.26)): there is `r_b > 0` such that
for every `0 < r' ≤ r_b` there are `ρ > 0`, `ε₁ > 0` and `N₀` (depending on `d`, `L ≥ 2`, `A` and
`r'`; ours) with the following property. For every choice of contours, volume `N ≥ N₀`, depth
`K`, fine spacing `η` with `L^K η ≤ 1`, unitary background `U` whose plaquettes are all within
`ε₁ η²` of `1`, level `i ≤ K` and link `c` of level `i`, there are a unitary `u`, a Hermitian
background `Z₀` of the curl-aware ball of radius `r'` and a `ℂ`-linear map `E` of the fine fields
such that for every field `Z` of the covariant curl-aware ball of radius `ρ` at `U` (links at most
`ρ η`, covariant curls at most `ρ η²`), `E Z` lies in the curl-aware ball of radius `r'` and
`Q_{K-i}(U, Z)_c = Ad(u) Q_{K-i}(exp (i Z₀), E Z)_c`. Here `Z₀ = axialCutoffLog U y (2 d L^{K-i})`,
`E = cornerBoxExtensionC ∘ Ad(g)`, `g` the axial frames from a fine site `y` of the block of
`c₋`, and `u = g_i(c₋)⁻¹` (`towerNewCoordC_eq_unitaryConj_of_eqOn`,
`exists_towerNewCoordC_curlBall_logs`). -/
theorem exists_towerNewCoordC_eq_unitaryConj_smallPlaquettes [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) :
    ∃ rb > 0, ∀ r' : ℝ, 0 < r' → r' ≤ rb → ∃ ρ > 0, ∃ ε₁ > 0, ∃ N₀ : ℕ,
    ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (N K : ℕ) [NeZero N] (η : ℝ) (hη : 0 < η), N₀ ≤ N → (L : ℝ) ^ K * η ≤ 1 →
    ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ ε₁ * η ^ 2) →
    ∀ i ≤ K, ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ∃ (u : unitary A) (Z₀ : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη))
        (hZ₀ : fieldStar (ScaledSup.toFun Z₀) = ScaledSup.toFun Z₀)
        (E : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →ₗ[ℂ]
          LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
        ‖Z₀‖ ≤ r' ∧
        ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, (∀ l, ‖Z l‖ ≤ ρ * η) →
          (∀ p, ‖covariantCurlC (Pi.single · 1) U Z p‖ ≤ ρ * η ^ 2) →
          ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A (towerSize L N K) η hη) (E Z)‖ ≤ r' ∧
          towerNewCoordC F U i Z c =
            unitaryConj u (towerNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) i (E Z) c) := by
  obtain ⟨ρc, hρc, Cc, hCc, hlog⟩ := exists_localLog_conj (A := A)
  obtain ⟨rb, hrb, Hb⟩ := exists_towerNewCoordC_curlBall_logs (ι := ι) A L hL hρc
  refine ⟨rb, hrb, fun r' hr' hr'b ↦ ?_⟩
  set d : ℕ := Fintype.card ι with hd
  set Λ : ℝ := 6 * (d : ℝ) ^ 2 + 1 with hΛ
  set C₀ : ℝ := π / 2 * Λ + 1 + π * (3 * d + 1) + 3 * π ^ 2 * Λ ^ 2 with hC₀
  set ε₁ : ℝ := min (min (1 / (2 * π * Λ + 1)) (r' / (C₀ + 1)))
    (min (1 / (30 * ((d : ℝ) * (6 * d + 1)) + 1)) (1 / (2 * (d : ℝ) + 1))) with hε₁
  set ρ : ℝ := r' / (32 * (d : ℝ) + 1) with hρ
  set N₀ : ℕ := 12 * d ^ 2 + 2 * d + 4 + 2 * (coarsePlaquetteRadius ι L + 1) with hN₀
  have hpi : 0 < π := Real.pi_pos
  have hΛ0 : 0 < Λ := by positivity
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hε₁0 : 0 < ε₁ := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hε₁a : 2 * π * Λ * ε₁ ≤ 1 := by
    have h : ε₁ ≤ 1 / (2 * π * Λ + 1) := (min_le_left _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    have e : ε₁ * (2 * π * Λ + 1) = 2 * π * Λ * ε₁ + ε₁ := by ring
    linarith only [h, e, hε₁0]
  have hε₁b : ε₁ * (C₀ + 1) ≤ r' := by
    have h : ε₁ ≤ r' / (C₀ + 1) := (min_le_left _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h
  have hε₁c : 30 * ((d : ℝ) * (6 * d + 1)) * ε₁ ≤ 1 := by
    have h : ε₁ ≤ 1 / (30 * ((d : ℝ) * (6 * d + 1)) + 1) :=
      (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    have e : ε₁ * (30 * ((d : ℝ) * (6 * d + 1)) + 1) =
        30 * ((d : ℝ) * (6 * d + 1)) * ε₁ + ε₁ := by ring
    linarith only [h, e, hε₁0]
  have hε₁d : (2 * (d : ℝ) + 1) * ε₁ ≤ 1 := by
    have h : ε₁ ≤ 1 / (2 * (d : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h]
  have hε₁1 : ε₁ ≤ 1 :=
    (le_mul_of_one_le_left hε₁0.le (by linarith [Nat.cast_nonneg (α := ℝ) d])).trans hε₁d
  refine ⟨ρ, by positivity, ε₁, hε₁0, N₀, fun F hF N K _ η hη hN hσ U hU i hi c ↦ ?_⟩
  have hd1 : 1 ≤ d := Fintype.card_pos_iff.2 ⟨c.dir⟩
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hη1 : η ≤ 1 := (le_mul_of_one_le_left hη.le (one_le_pow₀ hL1)).trans hσ
  set P : ℕ := L ^ (K - i) with hP
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (NeZero.pos L)
  have hPη : (P : ℝ) * η ≤ 1 := by
    rw [hP, Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.sub_le K i)) hη.le).trans hσ
  set R : ℕ := 2 * d * P with hR
  have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hMP : P * N ≤ towerSize L N K := by
    rw [towerSize_eq]
    exact Nat.mul_le_mul_right N (Nat.pow_le_pow_right (NeZero.pos L) (Nat.sub_le K i))
  obtain ⟨hM1, hM2, hMℓ, hMR⟩ := axialTorus_le hP1 hMP hN
  have hNL : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N := by
    have h1 : N ≤ L * N := Nat.le_mul_of_pos_left N (NeZero.pos L)
    omega
  obtain ⟨y, hy⟩ := exists_towerIndex_eq (L := L) (N := N) hi c.site
  have hδ : 0 ≤ ε₁ * η ^ 2 := by positivity
  have hΛR : ((d * (3 * R) + 1 : ℕ) : ℝ) * η ≤ Λ := by
    have e : ((d * (3 * R) + 1 : ℕ) : ℝ) * η = 6 * (d : ℝ) ^ 2 * ((P : ℝ) * η) + η := by
      rw [hR]; push_cast; ring
    have h : 6 * (d : ℝ) ^ 2 * ((P : ℝ) * η) ≤ 6 * (d : ℝ) ^ 2 :=
      mul_le_of_le_one_right (by positivity) hPη
    rw [e, hΛ]
    linarith only [h, hη1]
  have hZ₀r : ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A (towerSize L N K) η hη)
      (axialCutoffLog U y R)‖ ≤ r' := by
    refine (norm_ofFun_axialCutoffLog_le hη hη1 hε₁0.le y hR1 hM1 hΛR hε₁a
      fun p _ ↦ hU p).trans ?_
    have h3 : 3 * π ^ 2 * Λ ^ 2 * ε₁ ≤ 3 * π ^ 2 * Λ ^ 2 :=
      mul_le_of_le_one_right (by positivity) hε₁1
    have : ε₁ * (π / 2 * Λ + 1 + π * (3 * d + 1) + 3 * π ^ 2 * Λ ^ 2 * ε₁) ≤ ε₁ * (C₀ + 1) :=
      mul_le_mul_of_nonneg_left (by rw [hC₀]; linarith) hε₁0.le
    exact this.trans hε₁b
  have hRη : ((d * (2 * R + R + 1) : ℕ) : ℝ) * η * (30 * ε₁) ≤ 1 := by
    have e : ((d * (2 * R + R + 1) : ℕ) : ℝ) * η =
        (d : ℝ) * (6 * d * ((P : ℝ) * η) + η) := by
      rw [hR]; push_cast; ring
    have h1 : (d : ℝ) * (6 * d * ((P : ℝ) * η) + η) ≤ (d : ℝ) * (6 * d + 1) := by
      have h6 : 6 * (d : ℝ) * ((P : ℝ) * η) ≤ 6 * d :=
        mul_le_of_le_one_right (by positivity) hPη
      exact mul_le_mul_of_nonneg_left (by linarith only [h6, hη1]) (Nat.cast_nonneg d)
    rw [e]
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 30 * ε₁ by positivity)
    have e2 : (d : ℝ) * (6 * d + 1) * (30 * ε₁) = 30 * ((d : ℝ) * (6 * d + 1)) * ε₁ := by ring
    linarith only [h2, e2, hε₁c]
  refine ⟨(levelGaugeN A L N K (baseFrame U y) i c.site)⁻¹,
    ScaledSup.ofFun _ (axialCutoffLog U y R), fieldStar_axialCutoffLog U y R,
    (cornerBoxExtensionC (Finset.univ : Finset ι).toList
      (fun ν ↦ y ν - ((2 * R + R : ℕ) : ZMod (towerSize L N K)))
      (fun z ↦ torusCutoff R (2 * R) y z)).comp (frameConjC (baseFrame U y)), hZ₀r,
    fun Z hZl hZc ↦ ?_⟩
  have hYr : ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A (towerSize L N K) η hη)
      (cornerBoxExtensionC (Finset.univ : Finset ι).toList
        (fun ν ↦ y ν - ((2 * R + R : ℕ) : ZMod (towerSize L N K)))
        (fun z ↦ torusCutoff R (2 * R) y z) (frameConjC (baseFrame U y) Z))‖ ≤ r' := by
    refine (norm_ofFun_cornerBoxExtensionC_frameConjC_le hη y hR1 hMℓ hMR hU hε₁0.le hRη
      (by positivity) Z hZl hZc).trans ?_
    rw [hρ, mul_div_assoc', div_le_iff₀ (by positivity)]
    have e : r' * (32 * (d : ℝ) + 1) = 32 * d * r' + r' := by ring
    linarith only [e, hr']
  refine ⟨hYr, ?_⟩
  obtain ⟨hloops, hq⟩ := Hb F hF N K η hη hNL hσ _ (fieldStar_axialCutoffLog U y R)
    (hZ₀r.trans hr'b) _ (hYr.trans hr'b)
  refine towerNewCoordC_eq_unitaryConj_of_eqOn F (fun a ha u hu ↦ (hlog a ha).2.2 u hu) hF U
    (unitaryField (axialCutoffLog U y R) (fieldStar_axialCutoffLog U y R)) Z
    (cornerBoxExtensionC (Finset.univ : Finset ι).toList
      (fun ν ↦ y ν - ((2 * R + R : ℕ) : ZMod (towerSize L N K)))
      (fun z ↦ torusCutoff R (2 * R) y z) (frameConjC (baseFrame U y) Z))
    (baseFrame U y) hi c (fun l hl ↦ ?_) (fun l hl ↦ ?_)
    (fun j hj c' _ ↦ ⟨(hloops j hj c').1, fun z _ n hn Γ hΓ ↦ (hloops j hj c').2 z n hn Γ hΓ⟩)
    (hq i hi c)
  · have hlR := (torusDist_le_two_mul_of_mem_towerBlockPairLinks hi c hy hl).1
    have hb := norm_baseAxial_sub_one_le_of_le hδ y hM2 (fun q _ ↦ hU q) l hlR
    refine (unitaryField_axialCutoffLog_of_le U y hR1 hlR (hb.trans_lt ?_)).symm
    have e : (R : ℝ) * (ε₁ * η ^ 2) = 2 * (d : ℝ) * ((P : ℝ) * η) * η * ε₁ := by
      rw [hR]; push_cast; ring
    rw [e]
    have h1 : 2 * (d : ℝ) * ((P : ℝ) * η) * η * ε₁ ≤ 2 * (d : ℝ) * ε₁ := by
      have hPη2 : ((P : ℝ) * η) * η ≤ 1 := by
        have := mul_le_mul hPη hη1 hη.le zero_le_one
        linarith
      have : 2 * (d : ℝ) * ε₁ * (((P : ℝ) * η) * η) ≤ 2 * (d : ℝ) * ε₁ :=
        mul_le_of_le_one_right (by positivity) hPη2
      linarith
    linarith
  · obtain ⟨h1, h2⟩ := torusDist_le_two_mul_of_mem_towerBlockPairLinks hi c hy hl
    have hone {z : ι → ZMod (towerSize L N K)} (hz : torusDist z y ≤ (R : ℝ)) :
        torusCutoff R (2 * R) y z = 1 := by
      refine torusCutoff_eq_one (by omega) ?_
      rw [torusDist_comm]
      have : ((R - 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.sub_le R 1
      push_cast
      linarith
    exact (cornerBoxExtensionC_apply_of_eq_one _ _ _ (hone h1) (hone h2)).symm

variable (A L) in
/-- **The continued source chart at every background with small plaquettes, on the covariant
curl-aware ball** (brief item (d); rs103 §9 (1); CMP 98 (89)–(91), (120)–(122), Propositions 1, 4
and 7; CMP 99 (1985), 389, (1.7)–(1.8), (1.32), (3.13); CMP 102 (1985), 255, (189)): there are
`r > 0`, `M`, `ε₁ > 0` and `N₀`, depending on `d`, `L ≥ 2` and `A` only, such that for every
choice of contours, every volume `N ≥ N₀`, every depth `K`, every fine spacing `η` with
`L^K η ≤ 1`, every unitary background `U` whose plaquettes are all within `ε₁ η²` of `1` and every
level `i ≤ K`: the continuation `towerNewCoordC` of `Q_{K-i}(U, ·)` vanishes at `0`, and at every
field `Z` of the **covariant** curl-aware ball of radius `r` at `U` (`covariantCurlScaling`, the
norm `|∇_{U} A|` of CMP 99a (1.32)) it is holomorphic at `Z` with links at most `L^{K-i} η M`.

Proof: on each link `c` the chart is `Ad(u)` of the chart of AVG-X at the background
`exp (i Z₀)` and the field `E Z` (`exists_towerNewCoordC_eq_unitaryConj_smallPlaquettes`), with
`E` linear; the identity holds on the ball of radius `2 r`, a neighbourhood of `Z`.

NOT the source statement: the background class is every `U` whose plaquettes are all within
`ε₁ η²` of `1` (CMP 99a (1.8) at the finest scale on the whole torus), a subclass of the source's
multiscale class `𝔘_k({Ω_j}, α₀)` (CMP 99a (1.7)–(1.9), plaquettes within `α₀ η² (L^j η)⁻²` on
`Ω_j` only); the constants `r`, `M`, `ε₁`, `N₀` are ours (existential, the source's `α₀` is not
identified), and the volume bound `N ≥ N₀ (d, L)` is ours (the source torus is large).
`exists_towerNewCoordC_curlBall` (the AVG-X ball) is kept. -/
theorem exists_towerNewCoordC_covariantCurlBall [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ M ≥ 0, ∃ ε₁ > 0, ∃ N₀ : ℕ,
    ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (N K : ℕ) [NeZero N] (η : ℝ) (hη : 0 < η), N₀ ≤ N → (L : ℝ) ^ K * η ≤ 1 →
    ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ ε₁ * η ^ 2) →
    ∀ i ≤ K, towerNewCoordC F U i 0 = 0 ∧
      ∀ Z : ScaledSup (covariantCurlScaling (A := A) (Pi.single · 1) U (fun _ ↦ η)
        fun _ ↦ hη), ‖Z‖ ≤ r →
        AnalyticAt ℂ (towerNewCoordC F U i) (ScaledSup.toFun Z) ∧
        ∀ c, ‖towerNewCoordC F U i (ScaledSup.toFun Z) c‖ ≤ (L : ℝ) ^ (K - i) * η * M := by
  obtain ⟨rb, hrb, H4⟩ := exists_towerNewCoordC_eq_unitaryConj_smallPlaquettes (ι := ι) A L hL
  obtain ⟨rA, hrA, MA, hMA, HA⟩ := exists_towerNewCoordC_curlBall (ι := ι) A L hL
  obtain ⟨ρ, hρ, ε₁, hε₁, N₀, H⟩ := H4 (min rb rA) (lt_min hrb hrA) (min_le_left _ _)
  refine ⟨ρ / 2, by positivity, MA, hMA, ε₁, hε₁, N₀ + 2 * (coarsePlaquetteRadius ι L + 1),
    fun F hF N K _ η hη hN hσ U hU i hi ↦ ?_⟩
  have hNL : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N := by
    have h1 : N ≤ L * N := Nat.le_mul_of_pos_left N (NeZero.pos L)
    omega
  have hN₀ : N₀ ≤ N := by omega
  have key := H F hF N K η hη hN₀ hσ U hU i hi
  have hrA' : min rb rA ≤ rA := min_le_right _ _
  have hρη : 0 ≤ ρ * η := by positivity
  have hρη2 : 0 ≤ ρ * η ^ 2 := by positivity
  have hcov0 (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      covariantCurlC (Pi.single · 1) U (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) p =
        0 := by
    rw [← covariantCurlLinear_apply, map_zero]
    rfl
  refine ⟨funext fun c ↦ ?_, fun Z hZ ↦ ?_⟩
  · obtain ⟨u, Z₀, hZ₀, E, hZ₀r, hE⟩ := key c
    have h := (hE 0 (fun l ↦ by simpa using hρη) (fun p ↦ by rw [hcov0, norm_zero]; exact hρη2)).2
    have h0 := (HA F hF N K η hη hNL hσ Z₀ hZ₀ (hZ₀r.trans hrA') i hi 0
      (by rw [norm_zero]; exact hrA.le)).1
    rw [h, E.map_zero]
    have h0c := congrFun h0 c
    rw [Pi.zero_apply] at h0c
    rw [h0c, map_zero, Pi.zero_apply]
  obtain ⟨hZl₀, hZc₀⟩ := (CovariantCurlNorm.norm_le_iff (by positivity)).1 hZ
  have hZl (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      ‖ScaledSup.toFun Z l‖ ≤ ρ / 2 * η := hZl₀ l
  have hZc (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖covariantCurlC (Pi.single · 1) U (ScaledSup.toFun Z) p‖ ≤ ρ / 2 * η ^ 2 := hZc₀ p
  have hρη' : 0 < ρ * η := by positivity
  have hρη2' : 0 < ρ * η ^ 2 := by positivity
  have hl2 : ρ / 2 * η < ρ * η := by linarith
  have hp2 : ρ / 2 * η ^ 2 < ρ * η ^ 2 := by linarith
  have hZl' (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      ‖ScaledSup.toFun Z l‖ ≤ ρ * η := (hZl l).trans hl2.le
  have hZc' (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖covariantCurlC (Pi.single · 1) U (ScaledSup.toFun Z) p‖ ≤ ρ * η ^ 2 :=
    (hZc p).trans hp2.le
  refine ⟨analyticAt_pi_iff.2 fun c ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨u, Z₀, hZ₀, E, hZ₀r, hE⟩ := key c
    -- the identity holds on a neighbourhood of `Z`
    have hevl : ∀ᶠ Z' in nhds (ScaledSup.toFun Z), ∀ l, ‖Z' l‖ ≤ ρ * η := by
      refine Filter.eventually_all.2 fun l ↦ ?_
      have hc : Continuous fun Z' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦ ‖Z' l‖ :=
        (continuous_apply l).norm
      have hlt : ‖ScaledSup.toFun Z l‖ < ρ * η := (hZl l).trans_lt hl2
      exact (hc.continuousAt.eventually_lt continuousAt_const hlt).mono fun _ h ↦ h.le
    have hevp : ∀ᶠ Z' in nhds (ScaledSup.toFun Z),
        ∀ p, ‖covariantCurlC (Pi.single · 1) U Z' p‖ ≤ ρ * η ^ 2 := by
      refine Filter.eventually_all.2 fun p ↦ ?_
      have hlin : Continuous fun Z' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
          covariantCurlLinear (A := A) (Pi.single · 1) U Z' p :=
        (continuous_apply p).comp (LinearMap.continuous_of_finiteDimensional _)
      have hc : Continuous fun Z' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
          ‖covariantCurlC (Pi.single · 1) U Z' p‖ := hlin.norm
      have hlt : ‖covariantCurlC (Pi.single · 1) U (ScaledSup.toFun Z) p‖ < ρ * η ^ 2 :=
        (hZc p).trans_lt hp2
      exact (hc.continuousAt.eventually_lt continuousAt_const hlt).mono fun _ h ↦ h.le
    have hEq : (fun Z' ↦ unitaryConj u (towerNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀)
        i (E Z') c)) =ᶠ[nhds (ScaledSup.toFun Z)] fun Z' ↦ towerNewCoordC F U i Z' c :=
      (hevl.and hevp).mono fun Z' h ↦ ((hE Z' h.1 h.2).2).symm
    refine AnalyticAt.congr ?_ hEq
    have hEZ := (hE (ScaledSup.toFun Z) hZl' hZc').1
    have hAn := (HA F hF N K η hη hNL hσ Z₀ hZ₀ (hZ₀r.trans hrA') i hi _
      (hEZ.trans hrA')).2.1
    have hAnc : AnalyticAt ℂ
        (fun Y ↦ towerNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) i Y c)
        (E (ScaledSup.toFun Z)) := analyticAt_pi_iff.1 hAn c
    have hEan : AnalyticAt ℂ E (ScaledSup.toFun Z) :=
      (LinearMap.toContinuousLinearMap E).analyticAt _
    have hcomp : AnalyticAt ℂ
        (fun Z' ↦ towerNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) i (E Z') c)
        (ScaledSup.toFun Z) := hAnc.comp hEan
    simp only [unitaryConj_apply]
    exact (analyticAt_const.mul hcomp).mul analyticAt_const
  · obtain ⟨u, Z₀, hZ₀, E, hZ₀r, hE⟩ := key c
    obtain ⟨hEZ, h⟩ := hE (ScaledSup.toFun Z) hZl' hZc'
    rw [h, norm_unitaryConj_apply]
    exact (HA F hF N K η hη hNL hσ Z₀ hZ₀ (hZ₀r.trans hrA') i hi _ (hEZ.trans hrA')).2.2 c

end Chart

end LatticeGauge
