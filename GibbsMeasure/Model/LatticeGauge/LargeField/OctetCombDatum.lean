/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.OctetLocality
public import GibbsMeasure.Model.LatticeGauge.ComplexTransport
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpLipschitz
public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist

/-!
# The condition number of the octet comb gauge

YM3_main.tex (upstream `5d883a6`), (eq:octet-comb-datum) (L40329–40340) and its verification
(L40343–40348): for `𝐔 = e^{iη_n A′} U` with the simple bounds `(α₀, α₁)` on `Z = □^{∼5}`, the
comb gauge `g(x) = 𝐔(Γ_{y₀,x})` and `v = g⁻¹` satisfy `|v(x)| |v(x)⁻¹| < e^{K_□ M α₁}`,
`K_□ = 5 C_Q`. "In bare units write the side of `Z` as `N`, so `N η_n = 12M/L`. A comb has at most
`3N` edges. Comparing its product with the real comb gives `𝗄(g) ≤ e^{72(M/L)α₁}`."

* `two_mul_natAbs_valMinAbs_sub_octetCombBase_lt`: for `x ∈ Z` the comb displacement of least
  absolute value is less than `13 s / 2` in every coordinate, `s = M L^{k-1}` the side of the
  cubes of `π_{k-1}` (`x = Q s + w`, `-5s ≤ w < 7s`, `y₀ = Q s + u`, `s < 2u < 3s`).
* `meets_of_mem_pathLinks_octetComb`: every bond of the comb `Γ_{y₀,x}`, `x ∈ Z`, meets `Z` (on
  a torus of at most twelve cubes `Z` is the torus; otherwise the comb's bonds are inner,
  `isInnerLink_of_mem_pathLinks_octetComb`).
* `norm_octetCombGauge_le`: if the bonds meeting `Z` and their inverses have norm at most
  `K₀ ≥ 1`, then `|g(x)|, |g(x)⁻¹| ≤ K₀^{d ⌊13s/2⌋}`.
* `norm_twistedField_le`: `|e^{iηA′} U|, |(e^{iηA′} U)⁻¹| ≤ e^{η |A′|}` for unitary `U`.
* `norm_mul_norm_inv_octetCombGauge_le`: **the condition number of the comb gauge**,
  `|g(x)| |g(x)⁻¹| ≤ e^{13 d (M/L) α₁}` for `|A′| < α₁` on the bonds meeting `Z` (`d` directions;
  `39 ≤ 72` at `d = 3`, the printed `𝗄(g) ≤ e^{72(M/L)α₁}`).
* `norm_inv_mul_norm_octetCombGauge_lt`: **the third clause of (eq:octet-comb-datum)**,
  `|v(x)| |v(x)⁻¹| < e^{K_□ M α₁}` with `K_□ = 5 C_Q`, `C_Q ≥ 8` (I-27-78), `d = 3`, `L ≥ 2`,
  `α₁ > 0`, at every bare site `x` of `Z`.

Only clause (ii) of the simple domain on `Z` (`|A′| < α₁` on the bonds meeting `Z`) is used. The
second clause of (eq:octet-comb-datum), `|V - I| < K_□ M α₀`, is `norm_octetRow_sub_one_lt`
(OctetCombAverage), from the bound `|W - I| ≤ 30 (M/L) α₀ η_n` (`norm_octetCombField_sub_one_le`,
OctetCombBound) and Proposition I-27-78. The first clause, `M_{𝐁^□_n}(𝐔) = V^v`, is
`finestComplexAverage_octetRow_eq_gaugeTransform` (OctetCombAverage: the complex comb gauge
`g = g' u`, `u` the real comb, `g'` near the identity), `v(y₀) = I` is
`octetCombGauge_octetCombBase`, and the display is `octetCombDatum_of_mem_octetWindowDomain`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-! ### The comb from the comb base -/

section Comb

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N]

/-- **The comb displacement is less than `13 s / 2`** (L40343–40344): for cubes of side
`s = M L^{k-1}` dividing the torus and `2 L^k ≤ s`, the displacement `x - y₀` of least absolute
value of a site `x` of `□^{∼5}` from the comb base has `2 |x_μ - y₀_μ| < 13 s` in every
coordinate (`x = Q s + w`, `-5s ≤ w < 7s`, `y₀ = Q s + u`, `s < 2u < 3s`; the periodic absolute
value is at most that of the representative `w - u`). -/
theorem two_mul_natAbs_valMinAbs_sub_octetCombBase_lt {k : ℕ} (hk : k ≤ K) (hM : 0 < M)
    (hLs : 2 * L ^ k ≤ M * L ^ (k - 1)) (hs : M * L ^ (k - 1) ∣ towerSize L N K)
    (q : Cubes ι L N K M (k - 1)) {x : BareSite ι L N K}
    (hx : x ∈ domainSites (towerSize L N K) M L (k - 1)
      ((touchRegion L N K M (k - 1))^[5] (cubeOctet L N K M k q))) (μ : ι) :
    2 * (x μ - octetCombBase L N K M k q μ).valMinAbs.natAbs < 13 * (M * L ^ (k - 1)) := by
  obtain ⟨w, hw1, hw2, hw3⟩ :=
    (mem_domainSites_iterate_touchRegion_cubeOctet_iff hM hs 5 q x).1 hx μ
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_octetCombBase_apply_eq (N := N) hk hLs q μ
  have hcast : ((w - u : ℤ) : ZMod (towerSize L N K)) = x μ - octetCombBase L N K M k q μ := by
    rw [hw3, hu3]
    push_cast
    ring
  have h := ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq hcast
  simp only [Nat.cast_ofNat] at hw1 hw2
  generalize M * L ^ (k - 1) = S at hw1 hw2 hu1 hu2 ⊢
  omega

/-- **The comb meets `Z`** (L40322–40327): every bond of the comb `Γ_{y₀,x}` from the comb base to
a site `x` of `Z = □^{∼5}` meets `Z` (for cubes of side `s = M L^{k-1}` dividing the torus,
`2 L^k ≤ s` and a comb order without repetition). With at most twelve cubes per side `Z` is the
torus; otherwise the comb's bonds are inner bonds of `Z`. -/
theorem meets_of_mem_pathLinks_octetComb {k : ℕ} (hk : k ≤ K) (hM : 0 < M)
    (hLs : 2 * L ^ k ≤ M * L ^ (k - 1)) (hs : M * L ^ (k - 1) ∣ towerSize L N K) {oc : List ι}
    (hoc : oc.Nodup) (q : Cubes ι L N K M (k - 1)) {x : BareSite ι L N K}
    (hx : x ∈ domainSites (towerSize L N K) M L (k - 1)
      ((touchRegion L N K M (k - 1))^[5] (cubeOctet L N K M k q)))
    {l : LatticeLink (BareSite ι L N K) ι}
    (hl : l ∈ pathLinks (Pi.single · 1) (octetCombBase L N K M k q)
      (axialWord oc fun μ ↦ (x μ - octetCombBase L N K M k q μ).valMinAbs)) :
    l.Meets (Pi.single · 1) (domainSites (towerSize L N K) M L (k - 1)
      ((touchRegion L N K M (k - 1))^[5] (cubeOctet L N K M k q))) := by
  by_cases h13 : 13 * (M * L ^ (k - 1)) ≤ towerSize L N K
  · exact Or.inl (isInnerLink_of_mem_pathLinks_octetComb hk hM hLs hs h13 hoc q hx hl).1
  · have hTs := towerSize_eq_cubeCount_mul (L := L) (N := N) (K := K) (M := M) (k := k) hs
    have h12 : cubeCount (towerSize L N K) M L (k - 1) ≤ 12 := by
      by_contra hc
      exact h13 (hTs ▸ Nat.mul_le_mul_right _ (by omega))
    exact Or.inl (mem_domainSites_iterate_touchRegion_cubeOctet_of_cubeCount_le hM hs h12 q _)

end Comb

/-! ### The norm of the comb gauge -/

section Gauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **The norm of the comb gauge** (L40343–40344): if the bonds meeting `Z = □^{∼5}` and their
inverses have norm at most `K₀ ≥ 1`, then for `x ∈ Z` the comb gauge `g(x) = 𝐔(Γ_{y₀,x})` and its
inverse have norm at most `K₀^{d ⌊13s/2⌋}`, `s = M L^{k-1}`, `d` the number of directions
(standing conditions `L ≥ 2`, `M = L^{m'}` with `m' ≥ 2`; a comb order without repetition; the
cubes of `π_{k-1}` partition the torus). -/
theorem norm_octetCombGauge_le (D : ConstructionData ι n) [NeZero D.L] {oc : List ι}
    (hoc : oc.Nodup) {N K k : ℕ} [NeZero N] (hk : k ≤ K) (hL : 2 ≤ D.L) (hm : 2 ≤ D.m')
    (hs : D.M * D.L ^ (k - 1) ∣ towerSize D.L N K) (q : Cubes ι D.L N K D.M (k - 1))
    {U : LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ} {K₀ : ℝ} (hK₀ : 1 ≤ K₀)
    (hU : ∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) →
        ‖((U l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤ K₀ ∧
          ‖(((U l)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤ K₀)
    {x : BareSite ι D.L N K}
    (hx : x ∈ domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) :
    ‖((octetCombGauge D oc N K k q U x : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        K₀ ^ (Fintype.card ι * (13 * (D.M * D.L ^ (k - 1)) / 2)) ∧
      ‖(((octetCombGauge D oc N K k q U x)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        K₀ ^ (Fintype.card ι * (13 * (D.M * D.L ^ (k - 1)) / 2)) := by
  classical
  have hM0 : 0 < D.M := pow_pos (NeZero.pos D.L) _
  have hLs : 2 * D.L ^ k ≤ D.M * D.L ^ (k - 1) := by
    rw [ConstructionData.M_eq, ← pow_add]
    calc 2 * D.L ^ k ≤ D.L * D.L ^ k := Nat.mul_le_mul_right _ hL
      _ = D.L ^ (k + 1) := (pow_succ' _ _).symm
      _ ≤ D.L ^ (D.m' + (k - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  set Z := domainSites (towerSize D.L N K) D.M D.L (k - 1)
    ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q)) with hZ
  set U' : LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ :=
    fun l ↦ if l.Meets (Pi.single · 1) Z then U l else 1 with hU'
  have hK' : ∀ l, ‖((U' l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤ K₀ ∧
      ‖(((U' l)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤ K₀ := by
    intro l
    by_cases hl : l.Meets (Pi.single · 1) Z
    · have e : U' l = U l := ite_eq_left hl
      rw [e]
      exact hU l hl
    · have e : U' l = 1 := ite_eq_right hl
      rw [e, inv_one, Units.val_one]
      exact ⟨norm_one_le_one.trans hK₀, norm_one_le_one.trans hK₀⟩
  have hcongr : octetCombGauge D oc N K k q U x = octetCombGauge D oc N K k q U' x := by
    unfold octetCombGauge
    refine pathHolonomy_congr fun l hl ↦ ?_
    have hm : l.Meets (Pi.single · 1) Z :=
      meets_of_mem_pathLinks_octetComb hk hM0 hLs hs hoc q hx hl
    exact (ite_eq_left hm).symm
  have hlen : (axialWord oc fun μ ↦ (x μ - octetCombBase D.L N K D.M k q μ).valMinAbs).length ≤
      Fintype.card ι * (13 * (D.M * D.L ^ (k - 1)) / 2) := by
    refine length_axialWord_le hoc fun ν ↦ ?_
    have h := two_mul_natAbs_valMinAbs_sub_octetCombBase_lt hk hM0 hLs hs q hx ν
    omega
  obtain ⟨h1, h2⟩ := norm_pathHolonomy_units_le hK₀ hK' (octetCombBase D.L N K D.M k q)
    (axialWord oc fun μ ↦ (x μ - octetCombBase D.L N K D.M k q μ).valMinAbs)
  have hpow := pow_le_pow_right₀ hK₀ hlen
  rw [hcongr]
  exact ⟨h1.trans hpow, h2.trans hpow⟩

omit [Fintype ι] [LinearOrder ι] in
/-- **The links of `e^{iηA′} U` near the identity**: for a unitary `U(l)`,
`|e^{iηA′(l)} U(l)|` and `|(e^{iηA′(l)} U(l))⁻¹|` are at most `e^{|η| |A′(l)|}`. -/
theorem norm_twistedField_le [Nonempty n] {X : Type*} (η : ℝ)
    (A' : LatticeLink X ι → Matrix n n ℂ) (U : LatticeLink X ι → unitary (Matrix n n ℂ))
    (l : LatticeLink X ι) :
    ‖((twistedField η A' U l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤ Real.exp (|η| * ‖A' l‖) ∧
      ‖(((twistedField η A' U l)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        Real.exp (|η| * ‖A' l‖) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hn : ‖(η : ℂ) • Complex.I • A' l‖ = |η| * ‖A' l‖ := by
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hU1 : ‖((U l : unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ = 1 := CStarRing.norm_coe_unitary _
  have hU2 : ‖(star (U l : Matrix n n ℂ))‖ = 1 := by rw [norm_star, hU1]
  have hE1 := NormedSpace.norm_exp_le_exp_norm norm_one_le_one ((η : ℂ) • Complex.I • A' l)
  have hE2 := NormedSpace.norm_exp_le_exp_norm norm_one_le_one (-((η : ℂ) • Complex.I • A' l))
  rw [hn] at hE1
  rw [norm_neg, hn] at hE2
  constructor
  · simp only [twistedField, Units.val_mul, coe_expUnit, Unitary.val_toUnits_apply]
    calc _ ≤ ‖NormedSpace.exp ((η : ℂ) • Complex.I • A' l)‖ *
          ‖((U l : unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ := norm_mul_le _ _
      _ ≤ Real.exp (|η| * ‖A' l‖) := by rw [hU1, mul_one]; exact hE1
  · simp only [twistedField, mul_inv_rev, Units.val_mul, coe_expUnit_inv]
    rw [show (((Unitary.toUnits (U l))⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
      star (U l : Matrix n n ℂ) by
        rw [Unitary.val_inv_toUnits_apply, ← Unitary.star_eq_inv, Unitary.coe_star]]
    calc _ ≤ ‖star (U l : Matrix n n ℂ)‖ *
          ‖NormedSpace.exp (-((η : ℂ) • Complex.I • A' l))‖ := norm_mul_le _ _
      _ ≤ Real.exp (|η| * ‖A' l‖) := by rw [hU2, one_mul]; exact hE2

/-- **The condition number of the comb gauge** (L40343–40344: "A comb has at most `3N` edges.
Comparing its product with the real comb gives `𝗄(g) ≤ e^{72(M/L)α₁}`", `N η_n = 12M/L`): for
`1 ≤ k ≤ K`, the pair `𝐔 = e^{iη_k A′} U` of a triple whose perturbation satisfies `|A′| < α₁` on
the bonds meeting `Z = □^{∼5}` (clause (ii) of the simple domain on `Z`) and `x ∈ Z`,
`|g(x)| |g(x)⁻¹| ≤ e^{13 d (M/L) α₁}` (`d` directions; `13 · 3 = 39 ≤ 72` at `d = 3`): every bond
of the comb meets `Z`, has norm at most `e^{η_k α₁}`, and the comb has fewer than `13 d s/2`
bonds, `η_k s = M/L`. -/
theorem norm_mul_norm_inv_octetCombGauge_le [Nonempty n] (D : ConstructionData ι n)
    [NeZero D.L] {oc : List ι} (hoc : oc.Nodup) {N K k : ℕ} [NeZero N] (hk1 : 1 ≤ k)
    (hk : k ≤ K) (hL : 2 ≤ D.L) (hm : 2 ≤ D.m') (hs : D.M * D.L ^ (k - 1) ∣ towerSize D.L N K)
    (q : Cubes ι D.L N K D.M (k - 1)) {P : Triple ι n (BareSite ι D.L N K)} {α₁ : ℝ}
    (hα₁ : 0 < α₁)
    (hP : ∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) →
        ‖((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)‖ < α₁)
    {x : BareSite ι D.L N K}
    (hx : x ∈ domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) :
    ‖((octetCombGauge D oc N K k q (triplePair (levelSpacing D.L k) P).1 x :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ *
      ‖(((octetCombGauge D oc N K k q (triplePair (levelSpacing D.L k) P).1 x)⁻¹ :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
      Real.exp (13 * Fintype.card ι * ((D.M : ℝ) / D.L) * α₁) := by
  have hL0 : (0 : ℝ) < D.L := by exact_mod_cast NeZero.pos D.L
  have hη0 : 0 < levelSpacing D.L k := levelSpacing_pos (NeZero.pos D.L) k
  have hK1 : 1 ≤ Real.exp (levelSpacing D.L k * α₁) := Real.one_le_exp (by positivity)
  have hU : ∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) →
        ‖(((triplePair (levelSpacing D.L k) P).1 l : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
            Real.exp (levelSpacing D.L k * α₁) ∧
          ‖((((triplePair (levelSpacing D.L k) P).1 l)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
            Real.exp (levelSpacing D.L k * α₁) := by
    intro l hl
    have h := norm_twistedField_le (levelSpacing D.L k)
      (fun l ↦ ((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ))
      (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (P.1 l)) l
    have hle : Real.exp (|levelSpacing D.L k| *
        ‖((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)‖) ≤
          Real.exp (levelSpacing D.L k * α₁) := by
      rw [abs_of_pos hη0]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hP l hl).le hη0.le)
    exact ⟨h.1.trans hle, h.2.trans hle⟩
  obtain ⟨h1, h2⟩ := norm_octetCombGauge_le D hoc hk hL hm hs q hK1 hU hx
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_
  rw [← pow_add, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  set s := D.M * D.L ^ (k - 1) with hs_def
  have hηs : levelSpacing D.L k * (s : ℝ) = (D.M : ℝ) / D.L := by
    have hpow : (D.L : ℝ) ^ k = (D.L : ℝ) ^ (k - 1) * D.L := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    rw [levelSpacing, hs_def, Nat.cast_mul, Nat.cast_pow, hpow]
    field_simp
  have hm2 : Fintype.card ι * (13 * s / 2) + Fintype.card ι * (13 * s / 2) ≤
      Fintype.card ι * 13 * s := by
    have h := Nat.div_mul_le_self (13 * s) 2
    calc Fintype.card ι * (13 * s / 2) + Fintype.card ι * (13 * s / 2) =
          Fintype.card ι * (13 * s / 2 * 2) := by ring
      _ ≤ Fintype.card ι * (13 * s) := Nat.mul_le_mul_left _ h
      _ = Fintype.card ι * 13 * s := by ring
  have hm2' : ((Fintype.card ι * (13 * s / 2) + Fintype.card ι * (13 * s / 2) : ℕ) : ℝ) ≤
      (Fintype.card ι : ℝ) * 13 * s := by exact_mod_cast hm2
  calc ((Fintype.card ι * (13 * s / 2) + Fintype.card ι * (13 * s / 2) : ℕ) : ℝ) *
        (levelSpacing D.L k * α₁) ≤ (Fintype.card ι : ℝ) * 13 * s * (levelSpacing D.L k * α₁) :=
        mul_le_mul_of_nonneg_right hm2' (by positivity)
    _ = 13 * Fintype.card ι * (levelSpacing D.L k * (s : ℝ)) * α₁ := by ring
    _ = 13 * Fintype.card ι * ((D.M : ℝ) / D.L) * α₁ := by rw [hηs]

/-- **The third clause of (eq:octet-comb-datum)** (L40335–40339): for `v = g⁻¹`,
`|v(x)| |v(x)⁻¹| < e^{K_□ M α₁}` with `K_□ = 5 C_Q` and `C_Q ≥ 8` (I-27-78, L38787), at every bare
site `x` of `Z = □^{∼5}`, for `d = 3`, `L ≥ 2`, the standing conditions, `1 ≤ k ≤ K`, positive
`α₁` and `|A′| < α₁` on the bonds meeting `Z` (clause (ii) of the simple bounds on `Z`); from
`norm_mul_norm_inv_octetCombGauge_le`, `39 M α₁ / L < 40 M α₁ ≤ K_□ M α₁`. -/
theorem norm_inv_mul_norm_octetCombGauge_lt [Nonempty n] (D : ConstructionData ι n)
    [NeZero D.L] {oc : List ι} (hoc : oc.Nodup) {N K k : ℕ} [NeZero N] (hd : Fintype.card ι = 3)
    (hk1 : 1 ≤ k) (hk : k ≤ K) (hL : 2 ≤ D.L) (hm : 2 ≤ D.m')
    (hs : D.M * D.L ^ (k - 1) ∣ towerSize D.L N K) (q : Cubes ι D.L N K D.M (k - 1))
    {P : Triple ι n (BareSite ι D.L N K)} {α₁ CQ : ℝ} (hα₁ : 0 < α₁) (hCQ : 8 ≤ CQ)
    (hP : ∀ l, l.Meets (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) →
        ‖((P.2.1 l : tracelessSubmodule n) : Matrix n n ℂ)‖ < α₁)
    {x : BareSite ι D.L N K}
    (hx : x ∈ domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) :
    ‖(((octetCombGauge D oc N K k q (triplePair (levelSpacing D.L k) P).1 x)⁻¹ :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ *
      ‖((((octetCombGauge D oc N K k q (triplePair (levelSpacing D.L k) P).1 x)⁻¹)⁻¹ :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ < Real.exp (5 * CQ * D.M * α₁) := by
  have h := norm_mul_norm_inv_octetCombGauge_le D hoc hk1 hk hL hm hs q hα₁ hP hx
  rw [inv_inv, mul_comm]
  refine h.trans_lt (Real.exp_lt_exp.2 ?_)
  have hL2 : (2 : ℝ) ≤ D.L := by exact_mod_cast hL
  have hM0 : (0 : ℝ) < D.M := by exact_mod_cast pow_pos (NeZero.pos D.L) _
  have hML : (D.M : ℝ) / D.L ≤ D.M / 2 := div_le_div_of_nonneg_left hM0.le (by norm_num) hL2
  rw [hd]
  push_cast
  nlinarith [mul_pos hM0 hα₁, mul_le_mul_of_nonneg_right hML hα₁.le]

end Gauge

end LatticeGauge.LargeField
