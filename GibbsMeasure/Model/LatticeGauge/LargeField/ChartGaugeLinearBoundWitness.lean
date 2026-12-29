/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import GibbsMeasure.Model.LatticeGauge.BackgroundField
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeLinearBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeProperties
public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialReturnCounterexample
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartOfChart

/-!
# Witnesses of the gauge bounds of CMP 99a (1.72)–(1.74) at a field with non-zero logarithms

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

**What is not shown, said first.** The datum is ABELIAN (`A = ℂ`, two directions, blocks of side
`L = 3`). On each level the field does not depend on the site and is `1` on the links of the
direction `1`: it shows no curvature and no dependence on the site. The regular background is not
reached (`W₀ = 1`). (1.71) is not proved: its hypothesis form is shown at the datum. The field
averages of CMP 98 (90)–(91) are not composed: the level fields are displayed directly.

The datum, for every `t` with `0 < t < δ` and `t < 1` (`δ` the carrier's radius on which the local
logarithm inverts the exponential, `exists_localLog_exp_eq_of_norm_lt`, named by choice), every
`N` and every depth `K ≥ 1`: the background `1` on every level; on level `i` the field
`exp (i t 3⁻ⁱ)` on the links of the direction `0` and `1` on the others. Along the axial word in
the order `[0, 1]` of an offset `q` of a block of level `m` the relative contour variable is
`exp (i q₀ λₘ)`, `λₘ = t 3^{−(m+1)}` (`coe_pathHolonomy_dirZero_mul_inv_eq`); its logarithm
`i q₀ λₘ` has norm at most `λₘ = (t/3)(1/3)ᵐ` and is NON-ZERO at `q = e₀`. By CMP 98 (108) the
relative transport of the level `k + 1` along `e₀` is that variable, which is not `1`, so the
level is NOT the constant `1` (`chartGaugeLevel_succ_ne_one`).

* `existsUnique_determination_and_norm_le_of_geometric_witness`: a witness of
  `existsUnique_determination_and_norm_le_of_geometric` at `a = t/3`, `ρ = 1/3`.
* `norm_chartGaugeLevel_sub_one_le_sixteen_mul_witness`: a witness of the statement with the
  print's letters at `d = 2`, `B₁ = 1`, `α₀ = 0`, `α₁ = t/24` (`4dB₁(α₀ + α₁) = t/3`).
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

/-! ### Lemmas of the datum -/

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the complex numbers: `exp (i s) ≠ 1` for `0 < s < 2π`. -/
theorem exp_I_mul_ofReal_ne_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 2 * Real.pi) :
    NormedSpace.exp (Complex.I * (s : ℂ)) ≠ 1 := by
  intro h
  have h' : Complex.exp (Complex.I * s) = 1 := (congrFun Complex.exp_eq_exp_ℂ _).trans h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h'
  have him : s = (n : ℝ) * (2 * Real.pi) := by
    have h2 := congrArg Complex.im hn
    simpa using h2
  rcases le_or_gt n 0 with hn0 | hn0
  · have h0 : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
    nlinarith [Real.pi_pos]
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith [Real.pi_pos]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the ABELIAN datum. **The relative contour variable of a field along one direction**: for
the field `exp (i s)` on the links of the direction `0` of `(ℤ/M)²` and `1` on the others, at the
background `1`, the relative contour variable along the axial word of `q` in the order `[0, 1]` is
`exp (q₀ i s)`. -/
theorem coe_pathHolonomy_dirZero_mul_inv_eq (s : ℝ) {M : ℕ} (x : Fin 2 → ZMod M)
    (q : Fin 2 → ℤ) :
    ((pathHolonomy (X := Fin 2 → ZMod M) (Pi.single · 1)
        (fun l : LatticeLink (Fin 2 → ZMod M) (Fin 2) ↦
          if l.dir = 0 then
            selfAdjoint.expUnitary
              ⟨(s : ℂ), Complex.conj_ofReal s⟩
          else 1)
        x (axialWord [0, 1] q) *
      (pathHolonomy (X := Fin 2 → ZMod M) (Pi.single · 1)
        (fun _ : LatticeLink (Fin 2 → ZMod M) (Fin 2) ↦ (1 : unitary ℂ))
        x (axialWord [0, 1] q))⁻¹ : unitary ℂ) : ℂ) =
      NormedSpace.exp ((q 0 : ℂ) * (Complex.I * s)) := by
  have hΓ : axialWord [0, 1] q ∈ contourFamily q :=
    mem_contourFamily.2 ⟨[0, 1], by decide, by decide, rfl⟩
  have hd : pathEnd (Pi.single · 1 : Fin 2 → Fin 2 → ℤ) 0 (axialWord [0, 1] q) 0 = q 0 := by
    rw [pathEnd_of_mem_contourFamily hΓ, sum_zsmul_single_one, zero_add]
    rfl
  have h1 : pathHolonomy (X := Fin 2 → ZMod M) (Pi.single · 1)
      (fun l : LatticeLink (Fin 2 → ZMod M) (Fin 2) ↦
        if l.dir = 0 then
          selfAdjoint.expUnitary
            ⟨(s : ℂ), Complex.conj_ofReal s⟩
        else 1)
      x (axialWord [0, 1] q) =
      selfAdjoint.expUnitary
        ⟨(s : ℂ), Complex.conj_ofReal s⟩ ^ q 0 := by
    rw [← hd]
    exact pathHolonomy_ite_dir (Pi.single · (1 : ZMod M)) (0 : Fin 2) _ x (axialWord [0, 1] q)
  have h0 : pathHolonomy (X := Fin 2 → ZMod M) (Pi.single · 1)
      (fun _ : LatticeLink (Fin 2 → ZMod M) (Fin 2) ↦ (1 : unitary ℂ)) x (axialWord [0, 1] q) =
      1 :=
    pathHolonomy_one (Pi.single · (1 : ZMod M)) x (axialWord [0, 1] q)
  have hE : ((selfAdjoint.expUnitary
      ⟨(s : ℂ), Complex.conj_ofReal s⟩ :
        unitary ℂ) : ℂ) = Complex.exp (Complex.I * s) := by
    rw [selfAdjoint.expUnitary_coe]
    exact (congrFun Complex.exp_eq_exp_ℂ (Complex.I * s)).symm
  rw [h1, h0, inv_one, mul_one, Unitary.coe_zpow, hE, ← Complex.exp_int_mul]
  exact congrFun Complex.exp_eq_exp_ℂ _

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the datum: on the offsets of a block of side `3`, `|q₀| ≤ 1`, so
`‖q₀ (i s)‖ ≤ s` for `s ≥ 0`. -/
theorem norm_intCast_mul_I_mul_ofReal_le {s : ℝ} (hs : 0 ≤ s) {q : Fin 2 → ℤ}
    (hq : q ∈ blockOffsets (ι := Fin 2) 3) : ‖(q 0 : ℂ) * (Complex.I * (s : ℂ))‖ ≤ s := by
  obtain ⟨h1, h2⟩ := (mem_blockOffsets.1 hq) 0
  have hq0 : |((q 0 : ℤ) : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor
    · have h : (-1 : ℤ) ≤ q 0 := by omega
      exact_mod_cast h
    · have h : q 0 ≤ 1 := by omega
      exact_mod_cast h
  rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hs, one_mul]
  calc |((q 0 : ℤ) : ℝ)| * s ≤ 1 * s := mul_le_mul_of_nonneg_right hq0 hs
    _ = s := one_mul s

/-! ### The levels are not `1` where a relative contour variable is not `1` -/

section Generic

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N : ℕ} [NeZero L]
  [NeZero N] (o : List ι)
  {W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family `W₀` of unitary level fields; the tier names its use. At the
average of CMP 98 (one axial word per offset), at which CMP 99a Theorem 4 is stated. **A level of
the formula CMP 98 (106) is not `1` where a relative contour variable is not `1`**: by (108)
(`relTransport_chartGaugeLevel`, PDF p. 33) the relative transport of the level `k + 1` from the
centre of a block `z` of level `k` along the axial word of an offset `q` is the relative contour
variable `W(Γ) W₀(Γ)⁻¹`; the relative transports of the constant `1` are `1`. -/
theorem chartGaugeLevel_succ_ne_one (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (k : ℕ)
    (z : ι → ZMod (towerSize L N k)) {q : ι → ℤ} (hq : q ∈ blockOffsets (ι := ι) L)
    (hr : pathHolonomy (X := ι → ZMod (L * towerSize L N k)) (Pi.single · 1) (W (k + 1))
          (torusBlockCenter L (towerSize L N k) z) (axialWord o q) *
        (pathHolonomy (X := ι → ZMod (L * towerSize L N k)) (Pi.single · 1) (W₀ (k + 1))
          (torusBlockCenter L (towerSize L N k) z) (axialWord o q))⁻¹ ≠ 1) :
    chartGaugeLevel A L N o W₀ W (k + 1) ≠ 1 := by
  intro h
  apply hr
  have h108 := relTransport_chartGaugeLevel (W₀ := W₀) (W := W) o ho ho' k z hq
  have h1 : relTransport (X := ι → ZMod (L * towerSize L N k)) (Pi.single · 1)
      (Unitary.toUnits ∘ W₀ (k + 1)) (1 : (ι → ZMod (L * towerSize L N k)) → Aˣ)
      (torusBlockCenter L (towerSize L N k) z) (axialWord o q) = 1 := by
    simp [relTransport]
  have key : relTransport (X := ι → ZMod (L * towerSize L N k)) (Pi.single · 1)
      (Unitary.toUnits ∘ W₀ (k + 1)) (chartGaugeLevel A L N o W₀ W (k + 1))
      (torusBlockCenter L (towerSize L N k) z) (axialWord o q) = 1 := by
    rw [h]
    exact h1
  exact Unitary.toUnits_injective ((h108.symm.trans key).trans (map_one Unitary.toUnits).symm)

end Generic

/-! ### The witnesses -/

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
Said first: the datum is ABELIAN (`A = ℂ`) and SITE-INDEPENDENT (on each level the field is the same
at every site and `1` on the links of the direction `1`, so it has no curvature); (1.71) is shown AT
THE DATUM, in its form `λₘ ≤ a ρᵐ`, as a conjunct, not in general. Not shown either: the regular
background (`W₀ = 1`) and the field averages of CMP 98 (90)–(91) (the level fields are displayed
directly). A WITNESS (form (i)) of `existsUnique_determination_and_norm_le_of_geometric`
(ChartGaugeProperties), which has no existential constant: the radius `δ` of the local logarithm is
the carrier's (`exists_localLog_exp_eq_of_norm_lt`), named by choice, and serves only to compute the
logarithms of the datum. For every `0 < t < δ` with `t < 1`, every `N` (a binder, `N ≠ 0`) and every
depth `K ≥ 1`, at the displayed datum (`ι = Fin 2`, `L = 3`, the word `[0, 1]`; `W₀ = 1`; on level
`i` the field `exp (i t 3⁻ⁱ)` on the links of the direction `0` and `1` on the others;
`λₘ = t (1/3)^{m+1}`, `a = t/3`, `ρ = 1/3`; `r` the relative contour variables) every hypothesis of
the theorem holds, as a conjunct and in the theorem's order; the logarithm along `e₀` is `i λₘ`, and
`λₘ ≠ 0`; the conclusion holds; its bound `exp (2 e^{t/3} (t/3)/(1 − 1/3)) − 1` is positive, and the
level `K` of the formula is NOT `1`, so the left side of the bound on level `K` is not `0` at some
site. -/
theorem existsUnique_determination_and_norm_le_of_geometric_witness :
    let δ : ℝ := Classical.choose (exists_localLog_exp_eq_of_norm_lt (A := ℂ))
    0 < δ ∧ (∀ y : ℂ, ‖y‖ < δ → localLog ℂ ℂ (NormedSpace.exp y) = y) ∧
    ∀ t : ℝ, 0 < t → t < δ → t < 1 → ∀ (N : ℕ) [NeZero N] (K : ℕ), 1 ≤ K →
      let W₀ : (i : ℕ) → LatticeLink (Fin 2 → ZMod (towerSize 3 N i)) (Fin 2) → unitary ℂ :=
        fun _ _ ↦ 1
      let W : (i : ℕ) → LatticeLink (Fin 2 → ZMod (towerSize 3 N i)) (Fin 2) → unitary ℂ :=
        fun i l ↦ if l.dir = 0 then
          selfAdjoint.expUnitary ⟨((t * (1 / 3 : ℝ) ^ i : ℝ) : ℂ),
            Complex.conj_ofReal _⟩
          else 1
      let lam : ℕ → ℝ := fun m ↦ t * (1 / 3 : ℝ) ^ (m + 1)
      let r : (m : ℕ) → (Fin 2 → ZMod (towerSize 3 N m)) → (Fin 2 → ℤ) → unitary ℂ :=
        fun m z q ↦
          pathHolonomy (X := Fin 2 → ZMod (3 * towerSize 3 N m)) (Pi.single · 1) (W (m + 1))
              (torusBlockCenter 3 (towerSize 3 N m) z) (axialWord [0, 1] q) *
            (pathHolonomy (X := Fin 2 → ZMod (3 * towerSize 3 N m)) (Pi.single · 1)
              (W₀ (m + 1)) (torusBlockCenter 3 (towerSize 3 N m) z) (axialWord [0, 1] q))⁻¹
      ([0, 1] : List (Fin 2)).Nodup ∧ (∀ μ : Fin 2, μ ∈ [0, 1]) ∧ (0 : ℝ) ≤ 1 / 3 ∧
      (1 / 3 : ℝ) < 1 ∧ (∀ m, 0 ≤ lam m) ∧ (∀ m, lam m ≤ t / 3 * (1 / 3 : ℝ) ^ m) ∧
      (∀ m z q, r m z q =
        pathHolonomy (X := Fin 2 → ZMod (3 * towerSize 3 N m)) (Pi.single · 1) (W (m + 1))
            (torusBlockCenter 3 (towerSize 3 N m) z) (axialWord [0, 1] q) *
          (pathHolonomy (X := Fin 2 → ZMod (3 * towerSize 3 N m)) (Pi.single · 1)
            (W₀ (m + 1)) (torusBlockCenter 3 (towerSize 3 N m) z) (axialWord [0, 1] q))⁻¹) ∧
      (∀ m z, ∀ q ∈ blockOffsets (ι := Fin 2) 3,
        NormedSpace.exp (localLog ℂ ℂ (r m z q : ℂ)) = r m z q) ∧
      (∀ m z, ∀ q ∈ blockOffsets (ι := Fin 2) 3, ‖localLog ℂ ℂ (r m z q : ℂ)‖ ≤ lam m) ∧
      (∀ m z, localLog ℂ ℂ (r m z (Pi.single 0 1) : ℂ) = Complex.I * (lam m : ℂ)) ∧
      (∀ m, lam m ≠ 0) ∧
      (∃! v : (Fin 2 → ZMod (towerSize 3 N K)) → ℂˣ,
        (finestGaugeTransformAverage (fun q ↦ {axialWord [0, 1] q}) 3 N K
            (fun j ↦ Unitary.toUnits ∘ W₀ j) 0 v = 1 ∧
          ∀ i, i < K → ∀ z : Fin 2 → ZMod (towerSize 3 N i),
            ∀ q ∈ blockOffsets (ι := Fin 2) 3,
              relTransport (X := Fin 2 → ZMod (3 * towerSize 3 N i)) (Pi.single · 1)
                  (Unitary.toUnits ∘ W₀ (i + 1))
                  (finestGaugeTransformAverage (fun q ↦ {axialWord [0, 1] q}) 3 N K
                    (fun j ↦ Unitary.toUnits ∘ W₀ j) (i + 1) v)
                  (torusBlockCenter 3 (towerSize 3 N i) z) (axialWord [0, 1] q) =
                Unitary.toUnits (r i z q)) ∧
          ∀ i, i ≤ K → ∀ x : Fin 2 → ZMod (towerSize 3 N i),
            ‖(finestGaugeTransformAverage (fun q ↦ {axialWord [0, 1] q}) 3 N K
                (fun j ↦ Unitary.toUnits ∘ W₀ j) i v x : ℂ) - 1‖ ≤
              Real.exp (2 * Real.exp (t / 3) * (t / 3) / (1 - 1 / 3)) - 1) ∧
      0 < Real.exp (2 * Real.exp (t / 3) * (t / 3) / (1 - 1 / 3)) - 1 ∧
      chartGaugeLevel ℂ 3 N [0, 1] W₀ W K ≠ 1 := by
  intro δ
  obtain ⟨hδ0, hδ'⟩ := Classical.choose_spec (exists_localLog_exp_eq_of_norm_lt (A := ℂ))
  refine ⟨hδ0, hδ', ?_⟩
  intro t ht0 htδ ht1 N _ K hK W₀ W lam r
  have hlampos : ∀ m, 0 < lam m := fun m ↦ mul_pos ht0 (pow_pos (by norm_num) _)
  have hlamt : ∀ m, lam m ≤ t := fun m ↦
    mul_le_of_le_one_right ht0.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hc : ∀ m z q, ((r m z q : unitary ℂ) : ℂ) =
      NormedSpace.exp ((q 0 : ℂ) * (Complex.I * (lam m : ℂ))) := fun m z q ↦
    coe_pathHolonomy_dirZero_mul_inv_eq (lam m) (M := 3 * towerSize 3 N m)
      (torusBlockCenter 3 (towerSize 3 N m) z) q
  have hlog : ∀ m z, ∀ q ∈ blockOffsets (ι := Fin 2) 3,
      localLog ℂ ℂ ((r m z q : unitary ℂ) : ℂ) = (q 0 : ℂ) * (Complex.I * (lam m : ℂ)) := by
    intro m z q hq
    rw [hc m z q]
    exact hδ' _ ((norm_intCast_mul_I_mul_ofReal_le (hlampos m).le hq).trans_lt
      ((hlamt m).trans_lt htδ))
  have hq1 : (Pi.single 0 1 : Fin 2 → ℤ) ∈ blockOffsets (ι := Fin 2) 3 := by
    refine mem_blockOffsets.2 fun μ ↦ ?_
    fin_cases μ <;> simp
  have hlog1 : ∀ m z, localLog ℂ ℂ ((r m z (Pi.single 0 1) : unitary ℂ) : ℂ) =
      Complex.I * (lam m : ℂ) := by
    intro m z
    rw [hlog m z _ hq1]
    simp
  have hne : ∀ m z, r m z (Pi.single 0 1) ≠ 1 := by
    intro m z h
    have h3 : ((r m z (Pi.single 0 1) : unitary ℂ) : ℂ) =
        NormedSpace.exp (Complex.I * (lam m : ℂ)) := by
      rw [hc m z (Pi.single 0 1)]
      congr 1
      simp
    rw [h] at h3
    exact exp_I_mul_ofReal_ne_one (hlampos m)
      (by linarith [hlamt m, Real.two_le_pi]) h3.symm
  have hgauge : chartGaugeLevel ℂ 3 N [0, 1] W₀ W K ≠ 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    exact chartGaugeLevel_succ_ne_one (A := ℂ) (L := 3) (N := N) (W₀ := W₀) (W := W) [0, 1]
      (by decide) (by decide) k 0 hq1 (hne k 0)
  have hexp : ∀ m z, ∀ q ∈ blockOffsets (ι := Fin 2) 3,
      NormedSpace.exp (localLog ℂ ℂ (r m z q : ℂ)) = r m z q := by
    intro m z q hq
    rw [hlog m z q hq]
    exact (hc m z q).symm
  have hlam : ∀ m z, ∀ q ∈ blockOffsets (ι := Fin 2) 3, ‖localLog ℂ ℂ (r m z q : ℂ)‖ ≤ lam m := by
    intro m z q hq
    rw [hlog m z q hq]
    exact norm_intCast_mul_I_mul_ofReal_le (hlampos m).le hq
  have h171 : ∀ m, lam m ≤ t / 3 * (1 / 3 : ℝ) ^ m := fun m ↦ le_of_eq (by
    change t * (1 / 3 : ℝ) ^ (m + 1) = t / 3 * (1 / 3 : ℝ) ^ m
    ring)
  have hb : 0 < 2 * Real.exp (t / 3) * (t / 3) / (1 - 1 / 3) :=
    div_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (by linarith)) (by norm_num)
  refine ⟨by decide, by decide, by norm_num, by norm_num, fun m ↦ (hlampos m).le, h171,
    fun _ _ _ ↦ rfl, hexp, hlam, hlog1, fun m ↦ (hlampos m).ne', ?_, ?_, hgauge⟩
  · exact existsUnique_determination_and_norm_le_of_geometric (A := ℂ) (L := 3) (N := N)
      (W₀ := W₀) (W := W) [0, 1] (by decide) (by decide) K (lam := lam) (a := t / 3)
      (ρ := 1 / 3) (by norm_num) (by norm_num) (fun m ↦ (hlampos m).le) h171 r
      (fun _ _ _ ↦ rfl) hexp hlam
  · linarith [Real.add_one_lt_exp hb.ne']

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
Said first: the datum is ABELIAN (`A = ℂ`) and SITE-INDEPENDENT (on each level the field is the same
at every site and `1` on the links of the direction `1`, so it has no curvature); (1.71) is shown AT
THE DATUM, with its printed constant and exponent, as a conjunct, not in general. Not shown either:
the regular background (`W₀ = 1`), the field averages of CMP 98 (90)–(91) (the level fields are
displayed directly) and the print's constants for a non-abelian field. A WITNESS (form (i)) of
`norm_chartGaugeLevel_sub_one_le_sixteen_mul` (the statement with the print's letters,
ChartGaugeLinearBound), which has no existential constant: the radius `δ` of the local logarithm is
the carrier's (`exists_localLog_exp_eq_of_norm_lt`), named by choice. For every `0 < t < δ` with
`t < 1`, every `N` (a binder, `N ≠ 0`) and every depth `K ≥ 1`, at the displayed datum of
`existsUnique_determination_and_norm_le_of_geometric_witness` with the print's letters `d = 2`,
`B₁ = 1`, `α₀ = 0`, `α₁ = t/24` (`4dB₁(α₀ + α₁) = t/3`), every hypothesis of the theorem holds, as a
conjunct and in the theorem's order; the logarithm along `e₀` is `i t (1/3)^{m+1} ≠ 0`; the
conclusion holds; its constant `16dB₁(α₀ + α₁) = 4t/3` is positive, and the gauge `u₁` (the level
`K`) is NOT `1`, so the left side of (1.72) is not `0` at some site. -/
theorem norm_chartGaugeLevel_sub_one_le_sixteen_mul_witness :
    let δ : ℝ := Classical.choose (exists_localLog_exp_eq_of_norm_lt (A := ℂ))
    0 < δ ∧ (∀ y : ℂ, ‖y‖ < δ → localLog ℂ ℂ (NormedSpace.exp y) = y) ∧
    ∀ t : ℝ, 0 < t → t < δ → t < 1 → ∀ (N : ℕ) [NeZero N] (K : ℕ), 1 ≤ K →
      let W₀ : (i : ℕ) → LatticeLink (Fin 2 → ZMod (towerSize 3 N i)) (Fin 2) → unitary ℂ :=
        fun _ _ ↦ 1
      let W : (i : ℕ) → LatticeLink (Fin 2 → ZMod (towerSize 3 N i)) (Fin 2) → unitary ℂ :=
        fun i l ↦ if l.dir = 0 then
          selfAdjoint.expUnitary ⟨((t * (1 / 3 : ℝ) ^ i : ℝ) : ℂ),
            Complex.conj_ofReal _⟩
          else 1
      let r : (m : ℕ) → (Fin 2 → ZMod (towerSize 3 N m)) → (Fin 2 → ℤ) → unitary ℂ :=
        fun m z q ↦
          pathHolonomy (X := Fin 2 → ZMod (3 * towerSize 3 N m)) (Pi.single · 1) (W (m + 1))
              (torusBlockCenter 3 (towerSize 3 N m) z) (axialWord [0, 1] q) *
            (pathHolonomy (X := Fin 2 → ZMod (3 * towerSize 3 N m)) (Pi.single · 1)
              (W₀ (m + 1)) (torusBlockCenter 3 (towerSize 3 N m) z) (axialWord [0, 1] q))⁻¹
      let d : ℝ := 2
      let B₁ : ℝ := 1
      let α₀ : ℝ := 0
      let α₁ : ℝ := t / 24
      ([0, 1] : List (Fin 2)).Nodup ∧ (∀ μ : Fin 2, μ ∈ [0, 1]) ∧ 0 ≤ d ∧ 0 ≤ B₁ ∧ 0 ≤ α₀ ∧
      0 ≤ α₁ ∧ (2 : ℕ) ≤ 3 ∧ 4 * d * B₁ * (α₀ + α₁) < δ ∧
      (∀ m z q, r m z q =
        pathHolonomy (X := Fin 2 → ZMod (3 * towerSize 3 N m)) (Pi.single · 1) (W (m + 1))
            (torusBlockCenter 3 (towerSize 3 N m) z) (axialWord [0, 1] q) *
          (pathHolonomy (X := Fin 2 → ZMod (3 * towerSize 3 N m)) (Pi.single · 1)
            (W₀ (m + 1)) (torusBlockCenter 3 (towerSize 3 N m) z) (axialWord [0, 1] q))⁻¹) ∧
      (∀ m < K, ∀ z, ∀ q ∈ blockOffsets (ι := Fin 2) 3,
        NormedSpace.exp (localLog ℂ ℂ (r m z q : ℂ)) = r m z q ∧
          ‖localLog ℂ ℂ (r m z q : ℂ)‖ ≤
            4 * d * B₁ * (α₀ + α₁) * ((3 : ℕ) : ℝ) ^ (((K - 1 - m : ℕ) : ℤ) + 1 - K)) ∧
      (∀ m z, localLog ℂ ℂ (r m z (Pi.single 0 1) : ℂ) =
        Complex.I * ((t * (1 / 3 : ℝ) ^ (m + 1) : ℝ) : ℂ)) ∧
      ((∀ x, ((chartGaugeLevel ℂ 3 N [0, 1] W₀ W K x : ℂˣ) : ℂ) ∈ unitary ℂ) ∧
        (∀ x, ‖((chartGaugeLevel ℂ 3 N [0, 1] W₀ W K x : ℂˣ) : ℂ) - 1‖ ≤
          8 * d * B₁ * (α₀ + α₁) * (1 / (1 - ((3 : ℕ) : ℝ)⁻¹))) ∧
        8 * d * B₁ * (α₀ + α₁) * (1 / (1 - ((3 : ℕ) : ℝ)⁻¹)) ≤ 16 * d * B₁ * (α₀ + α₁) ∧
        (∀ i ≤ K, ∀ x : Fin 2 → ZMod (towerSize 3 N i),
          ‖((finestGaugeTransformAverage (fun q ↦ {axialWord [0, 1] q}) 3 N K
              (fun j ↦ Unitary.toUnits ∘ W₀ j) i (chartGaugeLevel ℂ 3 N [0, 1] W₀ W K) x :
                ℂˣ) : ℂ) - 1‖ ≤
            16 * d * B₁ * (α₀ + α₁)) ∧
        (∀ i < K, ∀ z : Fin 2 → ZMod (towerSize 3 N i), ∀ q ∈ blockOffsets (ι := Fin 2) 3,
          ‖(relTransport (X := Fin 2 → ZMod (3 * towerSize 3 N i)) (Pi.single · 1)
              (Unitary.toUnits ∘ W₀ (i + 1))
              (finestGaugeTransformAverage (fun q ↦ {axialWord [0, 1] q}) 3 N K
                (fun j ↦ Unitary.toUnits ∘ W₀ j) (i + 1) (chartGaugeLevel ℂ 3 N [0, 1] W₀ W K))
              (torusBlockCenter 3 (towerSize 3 N i) z) (axialWord [0, 1] q) : ℂ) - 1‖ ≤
            4 * d * B₁ * (α₀ + α₁) * ((3 : ℕ) : ℝ) ^ (((K - 1 - i : ℕ) : ℤ) + 1 - K)) ∧
        (∀ (u' : (Fin 2 → ZMod (towerSize 3 N K)) → ℂˣ) (x : Fin 2 → ZMod (towerSize 3 N K)),
          ‖((u' x * chartGaugeLevel ℂ 3 N [0, 1] W₀ W K x : ℂˣ) : ℂ) - 1‖ ≤
              16 * d * B₁ * (α₀ + α₁) →
            ‖((u' x : ℂˣ) : ℂ) - 1‖ ≤ 32 * d * B₁ * (α₀ + α₁))) ∧
      0 < 16 * d * B₁ * (α₀ + α₁) ∧ chartGaugeLevel ℂ 3 N [0, 1] W₀ W K ≠ 1 := by
  intro δ
  obtain ⟨hδ0, hδ'⟩ := Classical.choose_spec (exists_localLog_exp_eq_of_norm_lt (A := ℂ))
  refine ⟨hδ0, hδ', ?_⟩
  intro t ht0 htδ ht1 N _ K hK W₀ W r d B₁ α₀ α₁
  have hpos : ∀ m, 0 < t * (1 / 3 : ℝ) ^ (m + 1) := fun m ↦ mul_pos ht0 (pow_pos (by norm_num) _)
  have hle : ∀ m, t * (1 / 3 : ℝ) ^ (m + 1) ≤ t := fun m ↦
    mul_le_of_le_one_right ht0.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hc : ∀ m z q, ((r m z q : unitary ℂ) : ℂ) =
      NormedSpace.exp ((q 0 : ℂ) * (Complex.I * ((t * (1 / 3 : ℝ) ^ (m + 1) : ℝ) : ℂ))) :=
    fun m z q ↦ coe_pathHolonomy_dirZero_mul_inv_eq (t * (1 / 3 : ℝ) ^ (m + 1))
      (M := 3 * towerSize 3 N m) (torusBlockCenter 3 (towerSize 3 N m) z) q
  have hlog : ∀ m z, ∀ q ∈ blockOffsets (ι := Fin 2) 3,
      localLog ℂ ℂ ((r m z q : unitary ℂ) : ℂ) =
        (q 0 : ℂ) * (Complex.I * ((t * (1 / 3 : ℝ) ^ (m + 1) : ℝ) : ℂ)) := by
    intro m z q hq
    rw [hc m z q]
    exact hδ' _ ((norm_intCast_mul_I_mul_ofReal_le (hpos m).le hq).trans_lt
      ((hle m).trans_lt htδ))
  have hq1 : (Pi.single 0 1 : Fin 2 → ℤ) ∈ blockOffsets (ι := Fin 2) 3 := by
    refine mem_blockOffsets.2 fun μ ↦ ?_
    fin_cases μ <;> simp
  have hlog1 : ∀ m z, localLog ℂ ℂ ((r m z (Pi.single 0 1) : unitary ℂ) : ℂ) =
      Complex.I * ((t * (1 / 3 : ℝ) ^ (m + 1) : ℝ) : ℂ) := by
    intro m z
    rw [hlog m z _ hq1]
    simp
  have hne : ∀ m z, r m z (Pi.single 0 1) ≠ 1 := by
    intro m z h
    have h3 : ((r m z (Pi.single 0 1) : unitary ℂ) : ℂ) =
        NormedSpace.exp (Complex.I * ((t * (1 / 3 : ℝ) ^ (m + 1) : ℝ) : ℂ)) := by
      rw [hc m z (Pi.single 0 1)]
      congr 1
      simp
    rw [h] at h3
    exact exp_I_mul_ofReal_ne_one (hpos m)
      (by linarith [hle m, Real.two_le_pi]) h3.symm
  have hgauge : chartGaugeLevel ℂ 3 N [0, 1] W₀ W K ≠ 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    exact chartGaugeLevel_succ_ne_one (A := ℂ) (L := 3) (N := N) (W₀ := W₀) (W := W) [0, 1]
      (by decide) (by decide) k 0 hq1 (hne k 0)
  have hd : 0 ≤ d := by
    change (0 : ℝ) ≤ 2
    norm_num
  have hB : 0 ≤ B₁ := by
    change (0 : ℝ) ≤ 1
    norm_num
  have hα0 : 0 ≤ α₀ := le_refl (0 : ℝ)
  have hα1 : 0 ≤ α₁ := by
    change (0 : ℝ) ≤ t / 24
    linarith
  have hsmall : 4 * d * B₁ * (α₀ + α₁) < δ := by
    change 4 * (2 : ℝ) * 1 * (0 + t / 24) < δ
    linarith
  have h171 : ∀ m < K, ∀ z, ∀ q ∈ blockOffsets (ι := Fin 2) 3,
      NormedSpace.exp (localLog ℂ ℂ (r m z q : ℂ)) = r m z q ∧
        ‖localLog ℂ ℂ (r m z q : ℂ)‖ ≤
          4 * d * B₁ * (α₀ + α₁) * ((3 : ℕ) : ℝ) ^ (((K - 1 - m : ℕ) : ℤ) + 1 - K) := by
    intro m hm z q hq
    refine ⟨?_, ?_⟩
    · rw [hlog m z q hq]
      exact (hc m z q).symm
    · rw [hlog m z q hq]
      refine (norm_intCast_mul_I_mul_ofReal_le (hpos m).le hq).trans (le_of_eq ?_)
      have h : (((K - 1 - m : ℕ) : ℤ) + 1 - K) = -(m : ℤ) := by omega
      rw [h, zpow_neg, zpow_natCast, ← inv_pow]
      change t * (1 / 3 : ℝ) ^ (m + 1) = 4 * 2 * 1 * (0 + t / 24) * ((3 : ℕ) : ℝ)⁻¹ ^ m
      push_cast
      ring
  have h16 : 0 < 16 * d * B₁ * (α₀ + α₁) := by
    change (0 : ℝ) < 16 * 2 * 1 * (0 + t / 24)
    linarith
  refine ⟨by decide, by decide, hd, hB, hα0, hα1, by norm_num, hsmall, fun _ _ _ ↦ rfl, h171,
    hlog1, ?_, h16, hgauge⟩
  exact norm_chartGaugeLevel_sub_one_le_sixteen_mul (A := ℂ) (L := 3) (N := N) (W₀ := W₀)
    (W := W) [0, 1] (by decide) (by decide) K hδ' (d := d) (B₁ := B₁) (α₀ := α₀) (α₁ := α₁) hd
    hB hα0 hα1 (by norm_num) hsmall r (fun _ _ _ ↦ rfl) h171

end LatticeGauge
