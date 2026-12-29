/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CombGaugeUnits
public import GibbsMeasure.Model.LatticeGauge.LargeField.OctetCombDatum
public import GibbsMeasure.Model.LatticeGauge.LargeField.OctetWindow

/-!
# The comb bound of the octet datum

YM3_main.tex @5d883a6, verification of (eq:octet-comb-datum) (L40343–40356): "In comb gauge the
first-direction bonds are trivial […]. Each remaining bond is consequently a product of at most
`2N` plaquette variables or their inverses. If their distance from `I` is `ε ≤ 1/100`, the product
is at distance at most `e^{(200/99) N ε} - 1` from `I`. Hence `|W - I| ≤ 30 (M/L) α₀ η_n`."

* `octetComb_numeric_le`: the arithmetic of the bound;
* `torusCast_mem_octetWindow_of_mem_integerBox`, `exists_lift_of_mem_octetWindow`,
  `exists_lift_octetCombBase`: in the chart of the base cube `q` (label `Q`, side
  `S = M L^{k-1}`), the integer box `[Q S - 5 S, Q S + 7 S - 1]` reduces into `Z = □^{∼5}`, a bond
  of `Z` lifts into the box with its end point, and the comb base lifts to `y` with
  `S < 2 (y - Q S) < 3 S`;
* `norm_octetCombField_sub_one_le`: **the comb bound** `|W - I| ≤ 30 (M/L) α₀ η_k` at
  `W = 𝐔^g = octetCombField` on every bond of `Z` (both end points in `Z`), for
  `𝐔 = e^{iη_k A′} U` with `|∂𝐔 - 1| < α₀ η_k²` on the plaquettes on `Z` and `|A′| < α₁` on the
  bonds meeting `Z` (the curvature inequality of (iii) and clause (ii) of II-16-12 on `Z`), under
  the smallness `(LM)³ (α₀ + α₁) ≤ 1/1000` (the source's `(LM)^3 (α₀ + α₁) ≤ a_□`, L40330, at
  `a_□ = 1/1000`) and the torus condition `13 M L^{k-1} ≤ L^K N` (from the source's torus side
  `≥ C_L M`, `C_L ≥ 8L`, L38761). The exchanged plaquettes are conjugated by transports along
  prefixes of the comb (`norm_gaugeTransform_combGauge_units_sub_one_le`), of norm at most
  `e^{η α₁}` per bond; `_of_mem_octetWindowDomain`: the same on the window domain.

The constant: at most `13 S` exchanges, each within `(1 + 0.05) α₀ η²/(1 - α₀ η²)` of `1`, give
about `14 (M/L) α₀ η`, below the printed `30 (M/L) α₀ η`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- **The arithmetic of the comb bound** (L40350–40356): with `c = M/L`, `c (α₀ + α₁) ≤ 1/1000`,
`α₀ η² ≤ 1/1000`, `0 < η ≤ 1`, a comb of at most `39 c/(2η)` bonds and at most `13 c/η` exchanges,
`(1 + e^{2 Γ η α₁} α₀η²/(1 - α₀η²))^S - 1 ≤ 30 c α₀ η`. -/
theorem octetComb_numeric_le {c η α₀ α₁ : ℝ} {Γ S : ℕ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hη : 0 < η) (hη1 : η ≤ 1) (hc : 0 ≤ c) (hsm : c * (α₀ + α₁) ≤ 1 / 1000)
    (hδ : α₀ * η ^ 2 ≤ 1 / 1000) (hΓ : (Γ : ℝ) * η ≤ 39 / 2 * c) (hS : (S : ℝ) * η ≤ 13 * c) :
    (1 + Real.exp (η * α₁) ^ (2 * Γ) * (α₀ * η ^ 2 / (1 - α₀ * η ^ 2))) ^ S - 1 ≤
      30 * c * α₀ * η := by
  have hcα₁ : c * α₁ ≤ 1 / 1000 := by nlinarith
  have hcα₀ : c * α₀ ≤ 1 / 1000 := by nlinarith
  have hcα₀0 : 0 ≤ c * α₀ := mul_nonneg hc hα₀.le
  have hδ0 : 0 < α₀ * η ^ 2 := by positivity
  have hE : Real.exp (η * α₁) ^ (2 * Γ) ≤ 105 / 100 := by
    rw [← Real.exp_nat_mul]
    have h1 : ((2 * Γ : ℕ) : ℝ) * (η * α₁) ≤ 39 / 1000 := by
      have := mul_le_mul_of_nonneg_right hΓ hα₁.le
      push_cast
      nlinarith
    calc Real.exp (((2 * Γ : ℕ) : ℝ) * (η * α₁)) ≤ Real.exp (39 / 1000) := Real.exp_le_exp.2 h1
      _ ≤ 1 / (1 - 39 / 1000) :=
          (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).le
      _ ≤ 105 / 100 := by norm_num
  have hδ' : α₀ * η ^ 2 / (1 - α₀ * η ^ 2) ≤ 1000 / 999 * (α₀ * η ^ 2) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hE0 : 0 ≤ Real.exp (η * α₁) ^ (2 * Γ) := pow_nonneg (Real.exp_pos _).le _
  have hq0 : 0 ≤ α₀ * η ^ 2 / (1 - α₀ * η ^ 2) := div_nonneg hδ0.le (by linarith)
  obtain ⟨t, htd⟩ : ∃ t, t = Real.exp (η * α₁) ^ (2 * Γ) * (α₀ * η ^ 2 / (1 - α₀ * η ^ 2)) :=
    ⟨_, rfl⟩
  rw [← htd]
  have ht0 : 0 ≤ t := htd ▸ mul_nonneg hE0 hq0
  have ht : t ≤ 105 / 100 * (1000 / 999 * (α₀ * η ^ 2)) :=
    htd ▸ mul_le_mul hE hδ' hq0 (by norm_num)
  have hpow : (1 + t) ^ S ≤ Real.exp (S * t) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) S
  obtain ⟨x, hxd⟩ : ∃ x, x = 13 * (105 / 100) * (1000 / 999) * (c * α₀) * η := ⟨_, rfl⟩
  have hSt : (S : ℝ) * t ≤ x := by
    have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
    calc (S : ℝ) * t ≤ S * (105 / 100 * (1000 / 999 * (α₀ * η ^ 2))) :=
          mul_le_mul_of_nonneg_left ht hS0
      _ = ((S : ℝ) * η) * (105 / 100 * (1000 / 999) * α₀ * η) := by ring
      _ ≤ (13 * c) * (105 / 100 * (1000 / 999) * α₀ * η) :=
          mul_le_mul_of_nonneg_right hS (by positivity)
      _ = x := by rw [hxd]; ring
  have hx0 : 0 ≤ x := by rw [hxd]; positivity
  have hx1 : x ≤ 1 / 50 := by
    rw [hxd]
    have : c * α₀ * η ≤ 1 / 1000 := by nlinarith
    nlinarith
  have hexp : Real.exp x ≤ 1 / (1 - x) := Real.exp_bound_div_one_sub_of_interval hx0 (by linarith)
  have hfin : 1 / (1 - x) - 1 ≤ 50 / 49 * x := by
    rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
    nlinarith
  calc (1 + t) ^ S - 1 ≤ Real.exp (S * t) - 1 := by linarith
    _ ≤ Real.exp x - 1 := by linarith [Real.exp_le_exp.2 hSt]
    _ ≤ 50 / 49 * x := by linarith
    _ ≤ 30 * c * α₀ * η := by rw [hxd]; nlinarith

/-! ### The window `Z = □^{∼5}` in the chart of the base cube -/

section Window

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N]

/-- **The integer box of the window reduces into `Z = □^{∼5}`**: with `Q` the label of the base
cube `q` and `S = M L^{k-1}` the side of the cubes of `π_{k-1}`, every `z ∈ ℤ^ι` with
`Q S - 5 S ≤ z ≤ Q S + 7 S - 1` reduces into `Z`
(`mem_domainSites_iterate_touchRegion_cubeOctet_iff`). -/
theorem torusCast_mem_octetWindow_of_mem_integerBox {k : ℕ} (hM : 0 < M)
    (hs : M * L ^ (k - 1) ∣ towerSize L N K) (q : Cubes ι L N K M (k - 1)) {S : ℤ}
    (hS : ((M * L ^ (k - 1) : ℕ) : ℤ) = S) {z : ι → ℤ}
    (hz : z ∈ integerBox (fun μ ↦ ((q μ).val : ℤ) * S - 5 * S)
      (fun μ ↦ ((q μ).val : ℤ) * S + 7 * S - 1)) :
    ZMod.torusCast (towerSize L N K) z ∈ domainSites (towerSize L N K) M L (k - 1)
      ((touchRegion L N K M (k - 1))^[5] (cubeOctet L N K M k q)) := by
  refine (mem_domainSites_iterate_touchRegion_cubeOctet_iff hM hs 5 q _).2 fun ν ↦
    ⟨z ν - ((q ν).val : ℤ) * S, ?_, ?_, ?_⟩
  · rw [hS]
    have := (hz ν).1
    simp only [Nat.cast_ofNat] at this ⊢
    omega
  · rw [hS]
    have := (hz ν).2
    simp only [Nat.cast_ofNat] at this ⊢
    omega
  · rw [ZMod.torusCast_apply, hS]
    congr 1
    ring

/-- **A bond of `Z = □^{∼5}` in the chart of the base cube** (torus side at least `13 S`): a bond
with both end points in `Z` lifts to `m ∈ ℤ^ι` with `m` and `m + e_ν` in the integer box
`[Q S - 5 S, Q S + 7 S - 1]`. -/
theorem exists_lift_of_mem_octetWindow {k : ℕ} (hM : 0 < M)
    (hs : M * L ^ (k - 1) ∣ towerSize L N K) (h13 : 13 * (M * L ^ (k - 1)) ≤ towerSize L N K)
    (q : Cubes ι L N K M (k - 1)) {S : ℤ} (hS : ((M * L ^ (k - 1) : ℕ) : ℤ) = S)
    {x : BareSite ι L N K} {ν : ι}
    (hx : x ∈ domainSites (towerSize L N K) M L (k - 1)
      ((touchRegion L N K M (k - 1))^[5] (cubeOctet L N K M k q)))
    (hx' : x + Pi.single ν 1 ∈ domainSites (towerSize L N K) M L (k - 1)
      ((touchRegion L N K M (k - 1))^[5] (cubeOctet L N K M k q))) :
    ∃ m : ι → ℤ, ZMod.torusCast (towerSize L N K) m = x ∧
      m ∈ integerBox (fun μ ↦ ((q μ).val : ℤ) * S - 5 * S)
        (fun μ ↦ ((q μ).val : ℤ) * S + 7 * S - 1) ∧
      m + Pi.single ν 1 ∈ integerBox (fun μ ↦ ((q μ).val : ℤ) * S - 5 * S)
        (fun μ ↦ ((q μ).val : ℤ) * S + 7 * S - 1) := by
  classical
  have hS0 : 0 < S := by
    rw [← hS]
    exact_mod_cast Nat.mul_pos hM (pow_pos (NeZero.pos L) _)
  have h13' : 13 * S ≤ (towerSize L N K : ℤ) := by
    rw [← hS]
    exact_mod_cast h13
  have h1 := (mem_domainSites_iterate_touchRegion_cubeOctet_iff hM hs 5 q x).1 hx
  have h2 := (mem_domainSites_iterate_touchRegion_cubeOctet_iff hM hs 5 q _).1 hx'
  rw [hS] at h1 h2
  simp only [Nat.cast_ofNat] at h1 h2
  choose w hw using h1
  obtain ⟨w', hw'1, hw'2, hw'3⟩ := h2 ν
  have hwν : w ν + 1 = w' := by
    have e : ((((q ν).val : ℤ) * S + (w ν + 1) : ℤ) : ZMod (towerSize L N K)) =
        ((((q ν).val : ℤ) * S + w' : ℤ) : ZMod (towerSize L N K)) := by
      rw [← hw'3, Pi.add_apply, Pi.single_eq_same, (hw ν).2.2]
      push_cast
      ring
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
    have hlt : ((((q ν).val : ℤ) * S + w' - (((q ν).val : ℤ) * S + (w ν + 1))).natAbs : ℤ) <
        (towerSize L N K : ℤ) := by
      rw [Int.natCast_natAbs, abs_lt]
      have := (hw ν).1
      have := (hw ν).2.1
      constructor <;> omega
    have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      rw [Int.natAbs_natCast]
      exact_mod_cast hlt)
    omega
  refine ⟨fun μ ↦ ((q μ).val : ℤ) * S + w μ, funext fun μ ↦ ?_, fun μ ↦ ?_, fun μ ↦ ?_⟩
  · rw [ZMod.torusCast_apply]
    exact ((hw μ).2.2).symm
  · have := (hw μ).1
    have := (hw μ).2.1
    dsimp only
    omega
  · by_cases h : μ = ν
    · subst h
      simp only [Pi.add_apply, Pi.single_eq_same]
      have := (hw μ).1
      omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
      have := (hw μ).1
      have := (hw μ).2.1
      omega

omit [Fintype ι] [LinearOrder ι] in
/-- **The comb base in the chart of the base cube**: `y₀` lifts to `y ∈ ℤ^ι` with
`S < 2 (y_μ - Q_μ S) < 3 S` (`exists_octetCombBase_apply_eq`). -/
theorem exists_lift_octetCombBase {k : ℕ} (hk : k ≤ K) (hLs : 2 * L ^ k ≤ M * L ^ (k - 1))
    (q : Cubes ι L N K M (k - 1)) {S : ℤ} (hS : ((M * L ^ (k - 1) : ℕ) : ℤ) = S) :
    ∃ y : ι → ℤ, ZMod.torusCast (towerSize L N K) y = octetCombBase L N K M k q ∧
      ∀ μ, S < 2 * (y μ - ((q μ).val : ℤ) * S) ∧ 2 * (y μ - ((q μ).val : ℤ) * S) < 3 * S := by
  choose u hu using exists_octetCombBase_apply_eq (N := N) hk hLs q
  refine ⟨fun μ ↦ ((q μ).val : ℤ) * S + u μ, funext fun μ ↦ ?_, fun μ ↦ ?_⟩
  · rw [ZMod.torusCast_apply, (hu μ).2.2, hS]
  · dsimp only
    rw [add_sub_cancel_left, ← hS]
    exact ⟨(hu μ).1, (hu μ).2.1⟩

end Window

/-! ### The comb bound -/

section Comb

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]

/-- **The comb bound of the octet datum** (YM3_main.tex @5d883a6, L40343–40356:
"`|W - I| ≤ 30 (M/L) α₀ η_n`"; three directions, `L ≥ 2`, the standing conditions `M = L^{m'}`,
`m' ≥ 2`, `1 ≤ k ≤ K`, the cubes of `π_{k-1}` dividing the torus): for the comb-gauged field
`W = 𝐔^g` (`octetCombField`, comb order `oc` of all directions without repetition) of
`𝐔 = e^{iη_k A′} U`, if `|∂𝐔 - 1| < α₀ η_k²` on the plaquettes on `Z = □^{∼5}` and `|A′| < α₁`
on the bonds meeting `Z` (the curvature inequality of (iii) and clause (ii) of the simple bounds on
`Z`), with `(LM)³ (α₀ + α₁) ≤ 1/1000` (the source's `(LM)³ (α₀ + α₁) ≤ a_□`, L40330, at
`a_□ = 1/1000`) and a torus of side at least `13 M L^{k-1}` (the source's side `≥ C_L M`,
`C_L ≥ 8L`, L38761), then `|W(b) - I| ≤ 30 (M/L) α₀ η_k` at every bond `b` of `Z`. -/
theorem norm_octetCombField_sub_one_le (D : ConstructionData ι n) [NeZero D.L] {oc : List ι}
    (hoc : oc.Nodup) (hoc' : ∀ μ, μ ∈ oc) {N K k : ℕ} [NeZero N] (hd : Fintype.card ι = 3)
    (hk1 : 1 ≤ k) (hk : k ≤ K) (hL : 2 ≤ D.L) (hm : 2 ≤ D.m')
    (hs : D.M * D.L ^ (k - 1) ∣ towerSize D.L N K)
    (h13 : 13 * (D.M * D.L ^ (k - 1)) ≤ towerSize D.L N K) (q : Cubes ι D.L N K D.M (k - 1))
    {P : Triple ι n (BareSite ι D.L N K)} {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hsmall : ((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁) ≤ 1 / 1000)
    (hcurv : PlaquettesNearOne (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q)))
      (α₀ * levelSpacing D.L k ^ 2) (triplePair (levelSpacing D.L k) P).1)
    (hA : ∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) →
        ‖((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)‖ < α₁)
    {l : LatticeLink (BareSite ι D.L N K) ι}
    (hl : l.site ∈ domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q)))
    (hl' : l.site + Pi.single l.dir 1 ∈ domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) :
    ‖((octetCombField D oc N K k q (triplePair (levelSpacing D.L k) P).1 l :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
      30 * ((D.M : ℝ) / D.L) * α₀ * levelSpacing D.L k := by
  classical
  obtain ⟨x, ν⟩ := l
  dsimp only at hl hl'
  have hM0 : 0 < D.M := pow_pos (NeZero.pos D.L) _
  have hLs : 2 * D.L ^ k ≤ D.M * D.L ^ (k - 1) := by
    rw [ConstructionData.M_eq, ← pow_add]
    calc 2 * D.L ^ k ≤ D.L * D.L ^ k := Nat.mul_le_mul_right _ hL
      _ = D.L ^ (k + 1) := (pow_succ' _ _).symm
      _ ≤ D.L ^ (D.m' + (k - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨S, hS⟩ : ∃ S : ℤ, ((D.M * D.L ^ (k - 1) : ℕ) : ℤ) = S := ⟨_, rfl⟩
  have hS0 : 0 < S := by
    rw [← hS]
    exact_mod_cast Nat.mul_pos hM0 (pow_pos (NeZero.pos D.L) _)
  have h13' : 13 * S ≤ (towerSize D.L N K : ℤ) := by
    rw [← hS]
    exact_mod_cast h13
  obtain ⟨m, hmx, hm₀, hm₁⟩ := exists_lift_of_mem_octetWindow hM0 hs h13 q hS hl hl'
  obtain ⟨y, hy, hyu⟩ := exists_lift_octetCombBase hk hLs q hS
  subst hmx
  obtain ⟨o₁, o₂, rfl⟩ := List.append_of_mem (hoc' ν)
  set Z := domainSites (towerSize D.L N K) D.M D.L (k - 1)
    ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q)) with hZ
  set η := levelSpacing D.L k with hη
  set W := (triplePair η P).1 with hWd
  have hbox : ∀ z ∈ integerBox (fun μ ↦ ((q μ).val : ℤ) * S - 5 * S)
      (fun μ ↦ ((q μ).val : ℤ) * S + 7 * S - 1), ZMod.torusCast (towerSize D.L N K) z ∈ Z :=
    fun z hz ↦ torusCast_mem_octetWindow_of_mem_integerBox hM0 hs q hS hz
  have hy₀ : y ∈ integerBox (fun μ ↦ ((q μ).val : ℤ) * S - 5 * S)
      (fun μ ↦ ((q μ).val : ℤ) * S + 7 * S - 1) := fun μ ↦ by
    have := hyu μ
    dsimp only
    omega
  have hK : ∀ μ, 2 * ((((q μ).val : ℤ) * S + 7 * S - 1) - y μ) < (towerSize D.L N K : ℤ) ∧
      2 * (y μ - (((q μ).val : ℤ) * S - 5 * S)) < (towerSize D.L N K : ℤ) := fun μ ↦ by
    have := hyu μ
    omega
  have hη0 : 0 < η := levelSpacing_pos (NeZero.pos D.L) k
  have hδ0 : 0 ≤ α₀ * η ^ 2 := by positivity
  have hδ0' : 0 ≤ α₀ * η ^ 2 := hδ0
  -- the real constants
  have hL1 : (1 : ℝ) ≤ D.L := by exact_mod_cast (by omega : 1 ≤ D.L)
  have hM1 : (1 : ℝ) ≤ D.M := by exact_mod_cast hM0
  have hη1 : η ≤ 1 := by
    rw [hη, levelSpacing]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have hLM1 : (1 : ℝ) ≤ ((D.L : ℝ) * D.M) ^ 3 :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hL1 hM1)
  have hLM : (D.M : ℝ) / D.L ≤ ((D.L : ℝ) * D.M) ^ 3 := by
    have h1 : (D.M : ℝ) / D.L ≤ D.M := div_le_self (by positivity) hL1
    have h3 : (D.M : ℝ) ≤ D.L * D.M := le_mul_of_one_le_left (by positivity) hL1
    have h4 : (D.L : ℝ) * D.M ≤ ((D.L : ℝ) * D.M) ^ 3 := by
      calc (D.L : ℝ) * D.M = ((D.L : ℝ) * D.M) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hL1 hM1) (by norm_num)
    exact h1.trans (h3.trans h4)
  have hc0 : 0 ≤ (D.M : ℝ) / D.L := by positivity
  have hsm : (D.M : ℝ) / D.L * (α₀ + α₁) ≤ 1 / 1000 :=
    (mul_le_mul_of_nonneg_right hLM (by positivity)).trans hsmall
  have hδ : α₀ * η ^ 2 ≤ 1 / 1000 := by
    have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ hη0.le hη1
    calc α₀ * η ^ 2 ≤ α₀ * 1 := mul_le_mul_of_nonneg_left hη2 hα₀.le
      _ = α₀ := mul_one _
      _ ≤ ((D.L : ℝ) * D.M) ^ 3 * α₀ := le_mul_of_one_le_left hα₀.le hLM1
      _ ≤ ((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 1 / 1000 := hsmall
  have hsη : ((D.M * D.L ^ (k - 1) : ℕ) : ℝ) * η = (D.M : ℝ) / D.L := by
    have hpow : (D.L : ℝ) ^ k = (D.L : ℝ) ^ (k - 1) * D.L := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    rw [hη, levelSpacing, Nat.cast_mul, Nat.cast_pow, hpow]
    field_simp
  -- the comb displacements
  have hdisp : ∀ μ, 2 * (m μ - y μ).natAbs < 13 * (D.M * D.L ^ (k - 1)) := by
    intro μ
    have h1 := hm₀ μ
    have h2 := hyu μ
    dsimp only at h1
    generalize D.M * D.L ^ (k - 1) = s at hS
    subst hS
    omega
  have hΓ : ((axialWord (o₁ ++ ν :: o₂) (m - y)).length : ℝ) * η ≤
      39 / 2 * ((D.M : ℝ) / D.L) := by
    have hlen := length_axialWord_le hoc (L := 13 * (D.M * D.L ^ (k - 1)) / 2) (n := m - y)
      fun μ ↦ by
        have := hdisp μ
        rw [Pi.sub_apply]
        omega
    rw [hd] at hlen
    have h2 : 2 * (axialWord (o₁ ++ ν :: o₂) (m - y)).length ≤ 39 * (D.M * D.L ^ (k - 1)) := by
      omega
    have h2' : (2 : ℝ) * ((axialWord (o₁ ++ ν :: o₂) (m - y)).length : ℝ) ≤
        39 * ((D.M * D.L ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast h2
    calc ((axialWord (o₁ ++ ν :: o₂) (m - y)).length : ℝ) * η
        ≤ 39 / 2 * ((D.M * D.L ^ (k - 1) : ℕ) : ℝ) * η :=
          mul_le_mul_of_nonneg_right (by linarith) hη0.le
      _ = 39 / 2 * ((D.M : ℝ) / D.L) := by rw [mul_assoc, hsη]
  have hSs : (((o₂.map fun μ ↦ (m μ - y μ).natAbs).sum : ℕ) : ℝ) * η ≤
      13 * ((D.M : ℝ) / D.L) := by
    have hlen₂ : o₂.length ≤ 2 := by
      have := hoc.length_le_card
      rw [hd, List.length_append, List.length_cons] at this
      omega
    have hsum := List.sum_le_length_nsmul (o₂.map fun μ ↦ (m μ - y μ).natAbs)
      (13 * (D.M * D.L ^ (k - 1)) / 2) fun t ht ↦ by
        obtain ⟨μ, -, rfl⟩ := List.mem_map.1 ht
        have := hdisp μ
        omega
    rw [List.length_map, smul_eq_mul] at hsum
    have h2 : (o₂.map fun μ ↦ (m μ - y μ).natAbs).sum ≤ 13 * (D.M * D.L ^ (k - 1)) :=
      calc (o₂.map fun μ ↦ (m μ - y μ).natAbs).sum ≤ o₂.length * (13 * (D.M * D.L ^ (k - 1)) / 2) :=
            hsum
        _ ≤ 2 * (13 * (D.M * D.L ^ (k - 1)) / 2) := Nat.mul_le_mul_right _ hlen₂
        _ ≤ 13 * (D.M * D.L ^ (k - 1)) := Nat.mul_div_le _ 2
    have h2' : (((o₂.map fun μ ↦ (m μ - y μ).natAbs).sum : ℕ) : ℝ) ≤
        13 * ((D.M * D.L ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast h2
    calc (((o₂.map fun μ ↦ (m μ - y μ).natAbs).sum : ℕ) : ℝ) * η
        ≤ 13 * ((D.M * D.L ^ (k - 1) : ℕ) : ℝ) * η := mul_le_mul_of_nonneg_right h2' hη0.le
      _ = 13 * ((D.M : ℝ) / D.L) := by rw [mul_assoc, hsη]
  -- the hypotheses of the comb estimate on the box
  have hW : ∀ p : LatticePlaquette (ι → ℤ) ι,
      p.site ∈ integerBox (fun μ ↦ ((q μ).val : ℤ) * S - 5 * S)
        (fun μ ↦ ((q μ).val : ℤ) * S + 7 * S - 1) →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox
        (fun μ ↦ ((q μ).val : ℤ) * S - 5 * S) (fun μ ↦ ((q μ).val : ℤ) * S + 7 * S - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) W
          ⟨ZMod.torusCast (towerSize D.L N K) p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ :
            (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ α₀ * η ^ 2 :=
    fun p hp hp' ↦ (hcurv _ (isOn_torusCast_of_mem_integerBox hbox hp hp')).le
  have hlam : ∀ l' : LatticeLink (ι → ℤ) ι,
      l'.site ∈ integerBox (fun μ ↦ ((q μ).val : ℤ) * S - 5 * S)
        (fun μ ↦ ((q μ).val : ℤ) * S + 7 * S - 1) →
      l'.site + Pi.single l'.dir 1 ∈ integerBox (fun μ ↦ ((q μ).val : ℤ) * S - 5 * S)
        (fun μ ↦ ((q μ).val : ℤ) * S + 7 * S - 1) →
        ‖((W ⟨ZMod.torusCast (towerSize D.L N K) l'.site, l'.dir⟩ : (Matrix n n ℂ)ˣ) :
          Matrix n n ℂ)‖ ≤ Real.exp (η * α₁) ∧
        ‖(((W ⟨ZMod.torusCast (towerSize D.L N K) l'.site, l'.dir⟩)⁻¹ : (Matrix n n ℂ)ˣ) :
          Matrix n n ℂ)‖ ≤ Real.exp (η * α₁) := by
    intro l' hl₁ _
    have hmeet : (⟨ZMod.torusCast (towerSize D.L N K) l'.site, l'.dir⟩ :
        LatticeLink (BareSite ι D.L N K) ι).Meets (Pi.single · 1) Z := Or.inl (hbox _ hl₁)
    have h := norm_twistedField_le η (fun l ↦ ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ))
      (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l))
      ⟨ZMod.torusCast (towerSize D.L N K) l'.site, l'.dir⟩
    have hle : Real.exp (|η| * ‖((P.2.1 ⟨ZMod.torusCast (towerSize D.L N K) l'.site, l'.dir⟩ :
        tracelessSubmodule n) : Matrix n n ℂ)‖) ≤ Real.exp (η * α₁) := by
      rw [abs_of_pos hη0]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hA _ hmeet).le hη0.le)
    exact ⟨h.1.trans hle, h.2.trans hle⟩
  have key := norm_gaugeTransform_combGauge_units_sub_one_le (K := towerSize D.L N K) hoc hoc'
    (W := W) (δ := α₀ * η ^ 2) (lam := Real.exp (η * α₁)) hW hδ0' (by linarith) hlam
    (Real.one_le_exp (by positivity)) hy₀ hK hm₀ hm₁
  have e : octetCombField D (o₁ ++ ν :: o₂) N K k q W ⟨ZMod.torusCast (towerSize D.L N K) m, ν⟩ =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (combGauge (o₁ ++ ν :: o₂) (ZMod.torusCast (towerSize D.L N K) y) W) W
          ⟨ZMod.torusCast (towerSize D.L N K) m, ν⟩ := by
    rw [hy]
    rfl
  rw [e]
  exact key.trans (octetComb_numeric_le hα₀ hα₁ hη0 hη1 hc0 hsm hδ hΓ hSs)

/-- **The comb bound on the window domain** (L40312–40356): for `P = (U, A′)` in the window
domain on `Z = □^{∼5}` with radii `(α₀, α₁)` (`octetWindowDomain`), under the hypotheses of
`norm_octetCombField_sub_one_le`, `|W(b) - I| ≤ 30 (M/L) α₀ η_k` at every bond `b` of `Z`. -/
theorem norm_octetCombField_sub_one_le_of_mem_octetWindowDomain (D : ConstructionData ι n)
    [NeZero D.L] {oc : List ι} (hoc : oc.Nodup) (hoc' : ∀ μ, μ ∈ oc) {aorb : ℝ} {N K k : ℕ}
    [NeZero N] {A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i}
    (hd : Fintype.card ι = 3) (hk1 : 1 ≤ k) (hk : k ≤ K) (hL : 2 ≤ D.L) (hm : 2 ≤ D.m')
    (hs : D.M * D.L ^ (k - 1) ∣ towerSize D.L N K)
    (h13 : 13 * (D.M * D.L ^ (k - 1)) ≤ towerSize D.L N K) (q : Cubes ι D.L N K D.M (k - 1))
    {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hsmall : ((D.L : ℝ) * D.M) ^ 3 * (α₀ + α₁) ≤ 1 / 1000)
    {P : RealConfig ι n (BareSite ι D.L N K) × Form ι n (BareSite ι D.L N K)}
    (hP : P ∈ octetWindowDomain D oc aorb N K A k q α₀ α₁)
    {l : LatticeLink (BareSite ι D.L N K) ι}
    (hl : l.site ∈ domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q)))
    (hl' : l.site + Pi.single l.dir 1 ∈ domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) :
    ‖((octetCombField D oc N K k q (triplePair (levelSpacing D.L k) (P.1, P.2, 0)).1 l :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
      30 * ((D.M : ℝ) / D.L) * α₀ * levelSpacing D.L k :=
  norm_octetCombField_sub_one_le D hoc hoc' hd hk1 hk hL hm hs h13 q hα₀ hα₁ hsmall
    (P := (P.1, P.2, 0)) hP.2.2.2.1 (fun l hl ↦ hP.2.2.1.1 l hl) hl hl'

end Comb

end LatticeGauge.LargeField
