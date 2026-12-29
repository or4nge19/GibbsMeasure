/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Systems of radii, the octet radius system and the inner-substitution parameters

YM3_main.tex (upstream `5d883a6`): Definition II-48-4 (II-48-5, II-48-7; L40569–40590), the octet
radius system (II-48-20, L40592–40606), the parameter conditions (I-93-95) and (I-93-101) of
Proposition prop:inner-substitution (L40417–40430), and their verification in the proof of
Proposition II-49-44 (L40783–40794).

* A system of radii of height `k` is `a : Fin 2 → ℕ → ℝ`, read at `1 ≤ j ≤ k + 1`
  (`a 0 j = a_{0,j}`, `a 1 j = a_{1,j}`).
* `radiiOutput`, `radiiGrowth`, `radiiShift`: `ā_i = (1 + β_s) a_{i,k+1}`,
  `ϱ_j = max_i ā_i / a_{i,j}`, `s_𝔞 = δ(𝗍) / a_{0,k+1}` (II-48-5), at a given `δ(𝗍) = g 𝔟(𝗍)`.
* `IsAdmissibleRadii`: admissibility (II-48-7) for `a⋆, s⋆, c_♮, c_sh`; the radii are positive
  (II-48-4: "radii"); witness `isAdmissibleRadii_witness`.
* `octetRadii`: the octet system of height `k - 1` (II-48-20): `a^{oc}_{i,k} = b_i^{oc}/(1 + β_s)`,
  `a^{oc}_{i,j} = min{a_{i,j}, b_i^{oc}}`, `b_i^{oc} = θ_{oc} a_{i,k+1}`.
* `radiiOutput_octetRadii`, `isAdmissibleRadii_octetRadii`: **the claims of II-48-20** — the
  output radii are `b_i^{oc}`, and the system is admissible with `s⋆` replaced by
  `(1 + β_s) s⋆ / θ_{oc}`; `one_le_radiiGrowth_octetRadii`, `radiiGrowth_octetRadii_le`:
  `1 ≤ ϱ^{oc}_j ≤ ϱ_j`; `radiiGrowth_sq_mul_inv_pow_lt_one`: `ϱ_j² L^{j-k} < 1` (`L ≥ 13`).
* `innerSubstitutionSup`, `IsInnerSubstitutionSequence`: `Θ_s = sup_{ν ≥ 1} t_ν L^{-sν}` and the
  conditions (I-93-95); `isInnerSubstitutionSequence_octet`: **`t_ν = (6/5)√(1 + ν)` is admitted**
  for `L ≥ 13`, `0 < β_s ≤ 1/5` (L40785–40788: its suprema are attained at `ν = 1`).
* `octetRadii_innerSubstitution`: **the octet radius system verifies (I-93-101)** at
  `A_i = b_i^{oc}/(1 + 2β_s)`, `a_i = a^{oc}_{i,j}`, `ν = k - j` (L40783–40789), for
  `a⋆ ≤ a^♭` and `c_sh ≥ 2 B₃² K`.

Not here: Proposition prop:inner-substitution itself (I-93-103/105) and the remaining clauses of
II-49-44 (lgt Divergences YM3-STEP-PROGRAMME, YM3-C r12 rows).
-/

@[expose] public section

namespace LatticeGauge.LargeField

/-! ### Systems of radii -/

/-- **The output radii** `ā_i = (1 + β_s) a_{i,k+1}` of a system of radii of height `k`
(II-48-5, L40574). -/
def radiiOutput (βs : ℝ) (k : ℕ) (a : Fin 2 → ℕ → ℝ) (i : Fin 2) : ℝ :=
  (1 + βs) * a i (k + 1)

/-- **The growth ratios** `ϱ_j = max_i ā_i / a_{i,j}` (II-48-5, L40575). -/
noncomputable def radiiGrowth (βs : ℝ) (k : ℕ) (a : Fin 2 → ℕ → ℝ) (j : ℕ) : ℝ :=
  max (radiiOutput βs k a 0 / a 0 j) (radiiOutput βs k a 1 / a 1 j)

/-- **The small factor** `s_𝔞 = δ(𝗍) / a_{0,k+1}` (II-48-5, L40576), at `δ = δ(𝗍) = g 𝔟(𝗍)`
(L39116). -/
noncomputable def radiiShift (δ : ℝ) (k : ℕ) (a : Fin 2 → ℕ → ℝ) : ℝ :=
  δ / a 0 (k + 1)

/-- **An admissible system of radii of height `k`** (Definition II-48-4, (II-48-7),
L40569–40590) for `a⋆, s⋆, c_♮, c_sh` and the cube side `M`: positive radii `a_{i,j}`,
`1 ≤ j ≤ k + 1`; `ā₀ + ā₁ ≤ a⋆`; the shape `c_sh M a_{0,j} < a_{1,j}`, `a_{1,j}² ≤ c_♮ a_{0,j}`
(`1 ≤ j ≤ k + 1`); the slow growth `a_{i,k+1} ≤ (1 + β_s) √(k + 2 - j) a_{i,j}` and
`a_{i,j} ≤ ā_i` (`j ≤ k`, void at height zero); `s_𝔞 ≤ s⋆`. -/
def IsAdmissibleRadii (βs δ aStar sStar cNat cSh M : ℝ) (k : ℕ) (a : Fin 2 → ℕ → ℝ) : Prop :=
  (∀ i j, 1 ≤ j → j ≤ k + 1 → 0 < a i j) ∧
    radiiOutput βs k a 0 + radiiOutput βs k a 1 ≤ aStar ∧
    (∀ j, 1 ≤ j → j ≤ k + 1 → cSh * M * a 0 j < a 1 j ∧ a 1 j ^ 2 ≤ cNat * a 0 j) ∧
    (∀ i j, 1 ≤ j → j ≤ k →
      a i (k + 1) ≤ (1 + βs) * √((k + 2 - j : ℕ) : ℝ) * a i j ∧ a i j ≤ radiiOutput βs k a i) ∧
    radiiShift δ k a ≤ sStar

/-- **Witness**: the system `a_{0,1} = 1`, `a_{1,1} = 2` of height zero is admissible for
`β_s = δ = s⋆ = 0`, `a⋆ = 3`, `c_♮ = 4`, `c_sh = M = 1`. -/
theorem isAdmissibleRadii_witness :
    IsAdmissibleRadii 0 0 3 0 4 1 1 0 fun i _ ↦ if i = 0 then 1 else 2 := by
  refine ⟨fun i j _ _ ↦ by dsimp only; split_ifs <;> norm_num, by norm_num [radiiOutput],
    fun j _ _ ↦ by norm_num, fun i j h1 h2 ↦ absurd h2 (by omega), by norm_num [radiiShift]⟩

/-! ### The octet radius system -/

/-- **The octet radius system** of height `k - 1` (II-48-20, L40594–40597):
`b_i^{oc} = θ_{oc} a_{i,k+1}`, `a^{oc}_{i,k} = b_i^{oc}/(1 + β_s)` and
`a^{oc}_{i,j} = min{a_{i,j}, b_i^{oc}}` for `j < k`. -/
noncomputable def octetRadii (βs θ : ℝ) (k : ℕ) (a : Fin 2 → ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  fun i j ↦ if j = k then θ * a i (k + 1) / (1 + βs) else min (a i j) (θ * a i (k + 1))

/-- **The output radii of the octet system are `b_i^{oc}`** (II-48-20, L40598). -/
theorem radiiOutput_octetRadii {βs θ : ℝ} (hβ : 0 < βs) {k : ℕ} (hk : 1 ≤ k)
    (a : Fin 2 → ℕ → ℝ) (i : Fin 2) :
    radiiOutput βs (k - 1) (octetRadii βs θ k a) i = θ * a i (k + 1) := by
  have h1 : (1 : ℝ) + βs ≠ 0 := by positivity
  simp only [radiiOutput, octetRadii, Nat.sub_add_cancel hk, ↓reduceIte]
  field_simp

/-- The top radii of the octet system: `a^{oc}_{i,k} = (θ_{oc}/(1 + β_s)) a_{i,k+1}`. -/
theorem octetRadii_self (βs θ : ℝ) (k : ℕ) (a : Fin 2 → ℕ → ℝ) (i : Fin 2) :
    octetRadii βs θ k a i k = θ / (1 + βs) * a i (k + 1) := by
  simp only [octetRadii, ↓reduceIte]
  ring

/-- The lower radii of the octet system: `a^{oc}_{i,j} = min{a_{i,j}, b_i^{oc}}`, `j ≠ k`. -/
theorem octetRadii_of_ne {βs θ : ℝ} {k j : ℕ} (h : j ≠ k) (a : Fin 2 → ℕ → ℝ) (i : Fin 2) :
    octetRadii βs θ k a i j = min (a i j) (θ * a i (k + 1)) := by
  simp only [octetRadii, h, ↓reduceIte]

/-- **The octet system is admissible** (II-48-20, L40598–40606): for `0 < β_s`,
`0 < θ_{oc} < 1` with `(3/2) θ_{oc}² < 1` and height `k ≥ 1`, an admissible system of height `k`
gives an admissible octet system of height `k - 1` with `s⋆` replaced by
`(1 + β_s) s⋆ / θ_{oc}`: a common contraction and minima preserve the shape; for slow growth with
the minimum `a_{i,j}` one uses `θ_{oc}² (k + 2 - j)/(k + 1 - j) < 1`, otherwise the output
bound. -/
theorem isAdmissibleRadii_octetRadii {βs δ aStar sStar cNat cSh M θ : ℝ} (hβ : 0 < βs)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθ : 3 / 2 * θ ^ 2 < 1) {k : ℕ} (hk : 1 ≤ k)
    {a : Fin 2 → ℕ → ℝ} (ha : IsAdmissibleRadii βs δ aStar sStar cNat cSh M k a) :
    IsAdmissibleRadii βs δ aStar ((1 + βs) * sStar / θ) cNat cSh M (k - 1)
      (octetRadii βs θ k a) := by
  obtain ⟨hpos, hsum, hshape, hslow, hshift⟩ := ha
  have hβ1 : (0 : ℝ) < 1 + βs := by linarith
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have htop : ∀ i, 0 < a i (k + 1) := fun i ↦ hpos i (k + 1) (by omega) le_rfl
  have hc0 : 0 < θ / (1 + βs) := div_pos hθ0 hβ1
  have hc1 : θ / (1 + βs) ≤ 1 := (div_le_one hβ1).2 (by linarith)
  obtain ⟨hs1, hs2⟩ := hshape (k + 1) (by omega) le_rfl
  have hcn : 0 ≤ cNat * a 0 (k + 1) := (sq_nonneg _).trans hs2
  refine ⟨fun i j hj hjk ↦ ?_, ?_, fun j hj hjk ↦ ?_, fun i j hj hjk ↦ ?_, ?_⟩
  · by_cases h : j = k
    · rw [h, octetRadii_self]
      exact mul_pos hc0 (htop i)
    · rw [octetRadii_of_ne h]
      exact lt_min (hpos i j hj (by omega)) (mul_pos hθ0 (htop i))
  · rw [radiiOutput_octetRadii hβ hk, radiiOutput_octetRadii hβ hk]
    simp only [radiiOutput] at hsum
    nlinarith [htop 0, htop 1]
  · by_cases h : j = k
    · rw [h, octetRadii_self, octetRadii_self]
      refine ⟨?_, ?_⟩
      · calc cSh * M * (θ / (1 + βs) * a 0 (k + 1)) = θ / (1 + βs) * (cSh * M * a 0 (k + 1)) := by
              ring
          _ < θ / (1 + βs) * a 1 (k + 1) := mul_lt_mul_of_pos_left hs1 hc0
      · calc (θ / (1 + βs) * a 1 (k + 1)) ^ 2 = (θ / (1 + βs)) ^ 2 * a 1 (k + 1) ^ 2 := by ring
          _ ≤ (θ / (1 + βs)) ^ 2 * (cNat * a 0 (k + 1)) :=
              mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
          _ ≤ θ / (1 + βs) * (cNat * a 0 (k + 1)) :=
              mul_le_mul_of_nonneg_right (by nlinarith) hcn
          _ = cNat * (θ / (1 + βs) * a 0 (k + 1)) := by ring
    · rw [octetRadii_of_ne h, octetRadii_of_ne h]
      obtain ⟨hj1, hj2⟩ := hshape j hj (by omega)
      have hx0 := hpos 0 j hj (by omega)
      have hx1 := hpos 1 j hj (by omega)
      have hy0 := mul_pos hθ0 (htop 0)
      have hy1 := mul_pos hθ0 (htop 1)
      refine ⟨?_, ?_⟩
      · rcases le_total 0 (cSh * M) with hcM | hcM
        · refine lt_min ?_ ?_
          · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) hcM) hj1
          · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) hcM) ?_
            calc cSh * M * (θ * a 0 (k + 1)) = θ * (cSh * M * a 0 (k + 1)) := by ring
              _ < θ * a 1 (k + 1) := mul_lt_mul_of_pos_left hs1 hθ0
        · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hcM (le_min hx0.le hy0.le))
            (lt_min hx1 hy1)
      · rcases min_choice (a 0 j) (θ * a 0 (k + 1)) with hm | hm <;> rw [hm]
        · exact (pow_le_pow_left₀ (le_min hx1.le hy1.le) (min_le_left _ _) 2).trans hj2
        · calc min (a 1 j) (θ * a 1 (k + 1)) ^ 2 ≤ (θ * a 1 (k + 1)) ^ 2 :=
                pow_le_pow_left₀ (le_min hx1.le hy1.le) (min_le_right _ _) 2
            _ = θ ^ 2 * a 1 (k + 1) ^ 2 := by ring
            _ ≤ θ ^ 2 * (cNat * a 0 (k + 1)) := mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)
            _ ≤ θ * (cNat * a 0 (k + 1)) := mul_le_mul_of_nonneg_right (by nlinarith) hcn
            _ = cNat * (θ * a 0 (k + 1)) := by ring
  · have hjk' : j ≠ k := by omega
    rw [hk1, octetRadii_self, octetRadii_of_ne hjk', radiiOutput_octetRadii hβ hk]
    obtain ⟨hg1, -⟩ := hslow i j hj (by omega)
    have hxi := hpos i j hj (by omega)
    have hyi := mul_pos hθ0 (htop i)
    refine ⟨?_, min_le_right _ _⟩
    have hm2 : (2 : ℝ) ≤ ((k - 1 + 2 - j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ k - 1 + 2 - j)
    have hsq1 : 1 ≤ √((k - 1 + 2 - j : ℕ) : ℝ) := Real.one_le_sqrt.2 (by linarith)
    have hm1 : ((k + 2 - j : ℕ) : ℝ) = ((k - 1 + 2 - j : ℕ) : ℝ) + 1 := by
      rw [show k + 2 - j = (k - 1 + 2 - j) + 1 by omega, Nat.cast_succ]
    rcases min_choice (a i j) (θ * a i (k + 1)) with hm | hm <;> rw [hm]
    · -- `θ √(m + 1) ≤ √m` for `m ≥ 2`
      have hθm : θ * √(((k - 1 + 2 - j : ℕ) : ℝ) + 1) ≤ √((k - 1 + 2 - j : ℕ) : ℝ) := by
        rw [show θ * √(((k - 1 + 2 - j : ℕ) : ℝ) + 1) =
            √(θ ^ 2 * (((k - 1 + 2 - j : ℕ) : ℝ) + 1)) by
          rw [Real.sqrt_mul (sq_nonneg θ), Real.sqrt_sq hθ0.le]]
        exact Real.sqrt_le_sqrt (by nlinarith)
      rw [hm1] at hg1
      calc θ / (1 + βs) * a i (k + 1) ≤ θ / (1 + βs) *
            ((1 + βs) * √(((k - 1 + 2 - j : ℕ) : ℝ) + 1) * a i j) :=
            mul_le_mul_of_nonneg_left hg1 hc0.le
        _ = θ * √(((k - 1 + 2 - j : ℕ) : ℝ) + 1) * a i j := by field_simp
        _ ≤ √((k - 1 + 2 - j : ℕ) : ℝ) * a i j := mul_le_mul_of_nonneg_right hθm hxi.le
        _ ≤ (1 + βs) * √((k - 1 + 2 - j : ℕ) : ℝ) * a i j := by
            nlinarith [mul_nonneg (mul_nonneg hβ.le (Real.sqrt_nonneg ((k - 1 + 2 - j : ℕ) : ℝ)))
              hxi.le]
    · calc θ / (1 + βs) * a i (k + 1) ≤ θ * a i (k + 1) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hβ1]
            nlinarith
        _ ≤ (1 + βs) * √((k - 1 + 2 - j : ℕ) : ℝ) * (θ * a i (k + 1)) := by
            have : 1 ≤ (1 + βs) * √((k - 1 + 2 - j : ℕ) : ℝ) := by nlinarith
            nlinarith
  · simp only [radiiShift, hk1, octetRadii_self] at hshift ⊢
    have h0 := htop 0
    rw [div_le_iff₀ (mul_pos hc0 h0)]
    rw [div_le_iff₀ h0] at hshift
    calc δ ≤ sStar * a 0 (k + 1) := hshift
      _ = (1 + βs) * sStar / θ * (θ / (1 + βs) * a 0 (k + 1)) := by field_simp

/-- **`ϱ^{oc}_j ≥ 1`** (II-48-20, L40605) for `1 ≤ j < k`. -/
theorem one_le_radiiGrowth_octetRadii {βs δ aStar sStar cNat cSh M θ : ℝ} (hβ : 0 < βs)
    (hθ0 : 0 < θ) {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hjk : j < k) {a : Fin 2 → ℕ → ℝ}
    (ha : IsAdmissibleRadii βs δ aStar sStar cNat cSh M k a) :
    1 ≤ radiiGrowth βs (k - 1) (octetRadii βs θ k a) j := by
  have h0 := ha.1 0 j hj (by omega)
  have ht := mul_pos hθ0 (ha.1 0 (k + 1) (by omega) le_rfl)
  rw [radiiGrowth, radiiOutput_octetRadii hβ hk, octetRadii_of_ne (by omega)]
  exact le_max_of_le_left ((one_le_div (lt_min h0 ht)).2 (min_le_right _ _))

/-- **`ϱ^{oc}_j ≤ ϱ_j`** (II-48-20, L40605) for `1 ≤ j < k` and `θ_{oc} < 1`. -/
theorem radiiGrowth_octetRadii_le {βs δ aStar sStar cNat cSh M θ : ℝ} (hβ : 0 < βs)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hjk : j < k)
    {a : Fin 2 → ℕ → ℝ} (ha : IsAdmissibleRadii βs δ aStar sStar cNat cSh M k a) :
    radiiGrowth βs (k - 1) (octetRadii βs θ k a) j ≤ radiiGrowth βs k a j := by
  have key : ∀ i, θ * a i (k + 1) / octetRadii βs θ k a i j ≤ radiiOutput βs k a i / a i j := by
    intro i
    have hx := ha.1 i j hj (by omega)
    have hy := mul_pos hθ0 (ha.1 i (k + 1) (by omega) le_rfl)
    have hle := (ha.2.2.2.1 i j hj (by omega)).2
    rw [octetRadii_of_ne (by omega)]
    rcases min_choice (a i j) (θ * a i (k + 1)) with hm | hm <;> rw [hm]
    · simp only [radiiOutput] at hle ⊢
      exact div_le_div_of_nonneg_right (by nlinarith) hx.le
    · rw [div_self hy.ne']
      exact (one_le_div hx).2 hle
  rw [radiiGrowth, radiiOutput_octetRadii hβ hk, radiiOutput_octetRadii hβ hk]
  exact max_le_max (key 0) (key 1)

/-- `(6/5)⁴ (ν + 2) < 13^ν` for `ν ≥ 1`. -/
theorem growth_bound_lt_pow (ν : ℕ) (hν : 1 ≤ ν) : (6 / 5 : ℝ) ^ 4 * (ν + 2) < 13 ^ ν := by
  induction ν, hν using Nat.le_induction with
  | base => norm_num
  | succ ν hν ih =>
    push_cast
    have h : (1 : ℝ) ≤ ν := by exact_mod_cast hν
    have h13 : (0 : ℝ) < 13 ^ ν := pow_pos (by norm_num) ν
    rw [pow_succ (13 : ℝ) ν]
    nlinarith

/-- **`ϱ_j² L^{j-k} < 1`** for `1 ≤ j < k` (II-48-20, L40605–40606: "`ϱ_j² ≤ (6/5)⁴ (k + 2 - j)`
and `L ≥ 13`"), for an admissible system with `0 < β_s ≤ 1/5`. -/
theorem radiiGrowth_sq_mul_inv_pow_lt_one {βs δ aStar sStar cNat cSh M : ℝ} (hβ : 0 < βs)
    (hβ5 : βs ≤ 1 / 5) {L : ℝ} (hL : 13 ≤ L) {k j : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    {a : Fin 2 → ℕ → ℝ} (ha : IsAdmissibleRadii βs δ aStar sStar cNat cSh M k a) :
    radiiGrowth βs k a j ^ 2 * (L ^ (k - j))⁻¹ < 1 := by
  set n : ℝ := ((k + 2 - j : ℕ) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hβ1 : (0 : ℝ) < 1 + βs := by linarith
  have key : ∀ i, radiiOutput βs k a i / a i j ≤ (1 + βs) ^ 2 * √n := by
    intro i
    have hx := ha.1 i j hj (by omega)
    have hg := (ha.2.2.2.1 i j hj (by omega)).1
    rw [div_le_iff₀ hx, radiiOutput]
    nlinarith
  have hpos : 0 ≤ radiiGrowth βs k a j := by
    refine le_max_of_le_left (div_nonneg ?_ (ha.1 0 j hj (by omega)).le)
    exact mul_nonneg hβ1.le (ha.1 0 (k + 1) (by omega) le_rfl).le
  have hg : radiiGrowth βs k a j ≤ (1 + βs) ^ 2 * √n := max_le (key 0) (key 1)
  have hsq : radiiGrowth βs k a j ^ 2 ≤ (6 / 5) ^ 4 * n := by
    calc radiiGrowth βs k a j ^ 2 ≤ ((1 + βs) ^ 2 * √n) ^ 2 := pow_le_pow_left₀ hpos hg 2
      _ = (1 + βs) ^ 4 * n := by rw [mul_pow, Real.sq_sqrt hn0]; ring
      _ ≤ (6 / 5) ^ 4 * n :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβ1.le (by linarith) 4) hn0
  have hν : n = ((k - j : ℕ) : ℝ) + 2 := by
    rw [hn, show k + 2 - j = (k - j) + 2 by omega]
    push_cast
    ring
  have hLp : (0 : ℝ) < L ^ (k - j) := pow_pos (by linarith) _
  have h13 : (13 : ℝ) ^ (k - j) ≤ L ^ (k - j) := pow_le_pow_left₀ (by norm_num) hL _
  rw [mul_inv_lt_iff₀ hLp, one_mul]
  calc radiiGrowth βs k a j ^ 2 ≤ (6 / 5) ^ 4 * n := hsq
    _ < 13 ^ (k - j) := by rw [hν]; exact growth_bound_lt_pow (k - j) (by omega)
    _ ≤ L ^ (k - j) := h13

/-! ### The parameters of the inner substitution -/

/-- **The suprema** `Θ_s = sup_{ν ≥ 1} t_ν L^{-sν}` of (I-93-95) (L40418), indexed from `ν = 1`
(`ν + 1`, `ν : ℕ`). -/
noncomputable def innerSubstitutionSup (t : ℕ → ℝ) (L : ℝ) (s : ℕ) : ℝ :=
  ⨆ ν : ℕ, t (ν + 1) / L ^ (s * (ν + 1))

/-- **The conditions (I-93-95)** on a sequence `t_ν > 0`, `ν ≥ 1` (L40417–40424):
`Θ₁ ≤ 1`, `(1 + 10β_s)Θ₂ + β_s/4 + 1/1000 ≤ 1/8` and
`(1 + 3β_s)Θ₃ + 5β_sΘ₂ + β_s/8 + 1/500 ≤ 1/16`. -/
def IsInnerSubstitutionSequence (βs L : ℝ) (t : ℕ → ℝ) : Prop :=
  (∀ ν, 1 ≤ ν → 0 < t ν) ∧ innerSubstitutionSup t L 1 ≤ 1 ∧
    (1 + 10 * βs) * innerSubstitutionSup t L 2 + βs / 4 + 1 / 1000 ≤ 1 / 8 ∧
    (1 + 3 * βs) * innerSubstitutionSup t L 3 + 5 * βs * innerSubstitutionSup t L 2 + βs / 8 +
      1 / 500 ≤ 1 / 16

/-- `2 + ν ≤ 2 L^{2sν}` for `L ≥ 2`, `s ≥ 1`. -/
theorem two_add_le_two_mul_pow {L : ℝ} (hL : 2 ≤ L) {s : ℕ} (hs : 1 ≤ s) (ν : ℕ) :
    2 + (ν : ℝ) ≤ 2 * L ^ (2 * s * ν) := by
  have h3 : ∀ m : ℕ, 2 + (m : ℝ) ≤ 2 * 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      push_cast
      rw [pow_succ]
      linarith [one_le_pow₀ (M₀ := ℝ) (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
  have h2 : (2 : ℝ) ^ ν ≤ L ^ (2 * s * ν) := by
    rw [pow_mul]
    refine pow_le_pow_left₀ (by norm_num) ?_ ν
    calc (2 : ℝ) ≤ L := hL
      _ = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ (2 * s) := pow_le_pow_right₀ (by linarith) (by omega)
  linarith [h3 ν]

/-- **The suprema of `t_ν = (6/5)√(1 + ν)` are attained at `ν = 1`** (L40786–40787):
`Θ_s = (6/5)√2 L^{-s}` for `L ≥ 2`, `s ≥ 1`. -/
theorem innerSubstitutionSup_octet {L : ℝ} (hL : 2 ≤ L) {s : ℕ} (hs : 1 ≤ s) :
    innerSubstitutionSup (fun ν ↦ 6 / 5 * √(1 + (ν : ℝ))) L s = 6 / 5 * √2 / L ^ s := by
  have hL0 : 0 < L := by linarith
  have hb : ∀ ν : ℕ, 6 / 5 * √(1 + ((ν + 1 : ℕ) : ℝ)) / L ^ (s * (ν + 1)) ≤
      6 / 5 * √2 / L ^ s := by
    intro ν
    have hp : 0 < L ^ s := pow_pos hL0 s
    have hq : 0 < L ^ (s * ν) := pow_pos hL0 _
    rw [show s * (ν + 1) = s + s * ν by ring, pow_add, div_le_div_iff₀ (mul_pos hp hq) hp]
    have hsq : √(1 + ((ν + 1 : ℕ) : ℝ)) ≤ √2 * L ^ (s * ν) := by
      rw [show √2 * L ^ (s * ν) = √(2 * (L ^ (s * ν)) ^ 2) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hq.le]]
      refine Real.sqrt_le_sqrt ?_
      have := two_add_le_two_mul_pow hL hs ν
      rw [← pow_mul, show s * ν * 2 = 2 * s * ν by ring]
      push_cast
      linarith
    nlinarith [Real.sqrt_nonneg (1 + ((ν + 1 : ℕ) : ℝ))]
  refine le_antisymm (ciSup_le hb) ?_
  refine le_trans (le_of_eq ?_) (le_ciSup ⟨_, Set.forall_mem_range.2 hb⟩ 0)
  norm_num

/-- **`t_ν = (6/5)√(1 + ν)` is admitted in (I-93-95)** for `L ≥ 13`, `0 ≤ β_s ≤ 1/5`
(II-49-44 proof, L40785–40788: "its three suprema are attained at `ν = 1`, and at `L = 13`,
`β_s = 1/5` the last two left sides of (I-93-95) are less than `0.082` and `0.039`"). -/
theorem isInnerSubstitutionSequence_octet {βs L : ℝ} (hβ : 0 ≤ βs) (hβ5 : βs ≤ 1 / 5)
    (hL : 13 ≤ L) : IsInnerSubstitutionSequence βs L fun ν ↦ 6 / 5 * √(1 + (ν : ℝ)) := by
  have h2 : (2 : ℝ) ≤ L := by linarith
  have hsq : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsq0 := Real.sqrt_nonneg 2
  have hΘ : ∀ s : ℕ, 1 ≤ s → innerSubstitutionSup (fun ν ↦ 6 / 5 * √(1 + (ν : ℝ))) L s ≤
      9 / 5 / 13 ^ s ∧ 0 ≤ innerSubstitutionSup (fun ν ↦ 6 / 5 * √(1 + (ν : ℝ))) L s := by
    intro s hs
    rw [innerSubstitutionSup_octet h2 hs]
    have hp : (13 : ℝ) ^ s ≤ L ^ s := pow_le_pow_left₀ (by norm_num) hL s
    have hp0 : (0 : ℝ) < 13 ^ s := pow_pos (by norm_num) s
    refine ⟨?_, by positivity⟩
    calc 6 / 5 * √2 / L ^ s ≤ 9 / 5 / L ^ s := by gcongr; linarith
      _ ≤ 9 / 5 / 13 ^ s := by gcongr
  obtain ⟨h1, -⟩ := hΘ 1 le_rfl
  obtain ⟨h2u, h2l⟩ := hΘ 2 (by norm_num)
  obtain ⟨h3u, h3l⟩ := hΘ 3 (by norm_num)
  norm_num at h1 h2u h3u
  refine ⟨fun ν _ ↦ by positivity, by linarith, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- **The octet radius system verifies (I-93-101)** (II-49-44 proof, L40783–40789: "Apply
prop:inner-substitution with `A_i = b_i^{oc}/(1 + 2β_s)`, `a_i = a^{oc}_{i,j}`, `n = k` …
The octet radius system verifies (I-93-101)"): for an admissible system of height `k` with
`a⋆ ≤ a^♭`, `c_sh ≥ 2 B₃² K` and `M ≥ 0`, and `1 ≤ j < k`, `ν = k - j`, the four conditions
`A₀ + A₁ ≤ a^♭`, `a₀ + a₁ ≤ a^♭`, `2 B₃² K M a₀ < a₁` and `A₀ ≤ t_ν a₀`,
`t_ν = (6/5)√(1 + ν)`. -/
theorem octetRadii_innerSubstitution {βs δ aStar sStar cNat cSh M θ aFlat B₃ Kt : ℝ}
    (hβ : 0 < βs) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθ : 3 / 2 * θ ^ 2 < 1) {k j : ℕ} (hj : 1 ≤ j)
    (hjk : j < k) {a : Fin 2 → ℕ → ℝ} (ha : IsAdmissibleRadii βs δ aStar sStar cNat cSh M k a)
    (hM : 0 ≤ M) (hflat : aStar ≤ aFlat) (hsh : 2 * B₃ ^ 2 * Kt ≤ cSh) :
    θ * a 0 (k + 1) / (1 + 2 * βs) + θ * a 1 (k + 1) / (1 + 2 * βs) ≤ aFlat ∧
      octetRadii βs θ k a 0 j + octetRadii βs θ k a 1 j ≤ aFlat ∧
      2 * B₃ ^ 2 * Kt * M * octetRadii βs θ k a 0 j < octetRadii βs θ k a 1 j ∧
      θ * a 0 (k + 1) / (1 + 2 * βs) ≤
        6 / 5 * √(1 + ((k - j : ℕ) : ℝ)) * octetRadii βs θ k a 0 j := by
  have hoc := isAdmissibleRadii_octetRadii hβ hθ0 hθ1 hθ (by omega : 1 ≤ k) ha
  have hsum := ha.2.1
  simp only [radiiOutput] at hsum
  have ht0 := ha.1 0 (k + 1) (by omega) le_rfl
  have ht1 := ha.1 1 (k + 1) (by omega) le_rfl
  have hx0 := ha.1 0 j hj (by omega)
  have hβ2 : (0 : ℝ) < 1 + 2 * βs := by linarith
  have hjne : j ≠ k := by omega
  have hA : ∀ i, θ * a i (k + 1) / (1 + 2 * βs) ≤ θ * a i (k + 1) := fun i ↦
    div_le_self (mul_pos hθ0 (ha.1 i (k + 1) (by omega) le_rfl)).le (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hA 0
    have := hA 1
    nlinarith
  · rw [octetRadii_of_ne hjne, octetRadii_of_ne hjne]
    have := min_le_right (a 0 j) (θ * a 0 (k + 1))
    have := min_le_right (a 1 j) (θ * a 1 (k + 1))
    nlinarith
  · obtain ⟨hs, -⟩ := hoc.2.2.1 j hj (by omega)
    have hp := (hoc.1 0 j hj (by omega)).le
    calc 2 * B₃ ^ 2 * Kt * M * octetRadii βs θ k a 0 j ≤ cSh * M * octetRadii βs θ k a 0 j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsh hM) hp
      _ < octetRadii βs θ k a 1 j := hs
  · have ht : (1 : ℝ) ≤ 6 / 5 * √(1 + ((k - j : ℕ) : ℝ)) := by
      have : (1 : ℝ) ≤ √(1 + ((k - j : ℕ) : ℝ)) :=
        Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) (k - j)])
      linarith
    rw [octetRadii_of_ne hjne]
    rcases min_choice (a 0 j) (θ * a 0 (k + 1)) with hm | hm <;> rw [hm]
    · -- `θ √(ν + 2) ≤ √(ν + 1)` for `ν ≥ 1`
      have hν : (1 : ℝ) ≤ ((k - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - j)
      have hg := (ha.2.2.2.1 0 j hj (by omega)).1
      rw [show k + 2 - j = (k - j) + 2 by omega] at hg
      push_cast at hg
      have hθν : θ * √(((k - j : ℕ) : ℝ) + 2) ≤ √(1 + ((k - j : ℕ) : ℝ)) := by
        rw [show θ * √(((k - j : ℕ) : ℝ) + 2) = √(θ ^ 2 * (((k - j : ℕ) : ℝ) + 2)) by
          rw [Real.sqrt_mul (sq_nonneg θ), Real.sqrt_sq hθ0.le]]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hs0 := Real.sqrt_nonneg (1 + ((k - j : ℕ) : ℝ))
      have hs2 := Real.sqrt_nonneg (((k - j : ℕ) : ℝ) + 2)
      calc θ * a 0 (k + 1) / (1 + 2 * βs) ≤ θ * a 0 (k + 1) / (1 + βs) :=
            div_le_div_of_nonneg_left (mul_pos hθ0 ht0).le (by linarith) (by linarith)
        _ ≤ θ * ((1 + βs) * √(((k - j : ℕ) : ℝ) + 2) * a 0 j) / (1 + βs) := by
            gcongr
        _ = θ * √(((k - j : ℕ) : ℝ) + 2) * a 0 j := by field_simp
        _ ≤ √(1 + ((k - j : ℕ) : ℝ)) * a 0 j := mul_le_mul_of_nonneg_right hθν hx0.le
        _ ≤ 6 / 5 * √(1 + ((k - j : ℕ) : ℝ)) * a 0 j := by nlinarith
    · calc θ * a 0 (k + 1) / (1 + 2 * βs) ≤ θ * a 0 (k + 1) := hA 0
        _ ≤ 6 / 5 * √(1 + ((k - j : ℕ) : ℝ)) * (θ * a 0 (k + 1)) :=
            le_mul_of_one_le_left (mul_pos hθ0 ht0).le ht

end LatticeGauge.LargeField
