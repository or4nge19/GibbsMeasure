/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopLegFirstRowsPhoton

/-!
# The pair transports along a mark of the stop

QED3.tex 31a47c5 prop:interacting-local-insertions, proof l.17631-17635: the derivative of a Hölder
leg has the term `(∂_B δ_{α,A}) H_*`, "bounded by `4 d_X^{1-α} ε_B |H_* v(x')|`, and vanishes unless
the pair is within `M` of `P_B`". Along a mark, `u ↦ u v + A` with a real copy `v`, the transport
`U(u) = e^{i q τ(u v + A)}` of a pair has the derivative `i q τ(v) U`; the paths of the pair stay
between its endpoints, so the derivative vanishes unless a path link carries `v`.

* `AbelianGauge.Extraction.hasDerivAt_pairTransport_smul_add`: the derivative along a line.
* `AbelianGauge.Extraction.torusSupDist_le_of_mem_pathLinks`: the sites of the paths of a pair
  are within the pair's sup distance of both endpoints.
* `AbelianGauge.norm_transportDeriv_le_and_norm_pairTransport_le`: at the Hölder pairs of the stop,
  the derivative of the transport is at most `4 ε D` on the short pairs and `4 M ε D` on the long
  ones, and vanishes unless the block of the first (short) or second (long) point lies in `P⁺`; the
  transport of a long pair is at most `4/3` (the premises `hU₁s`, `hUl`, `hU₁l` of
  `sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd`).
* `AbelianGauge.exists_hasDerivAt_fineMaps_and_insertion_le_of_mark`: along a mark, at a spin
  family with bounded hop rows, the fine operator and the block maps have derivatives, and the
  insertion `F_B` and `∂_B Q'` are local to the blocks of the support of the copy (the premises
  `hR`, `hA`, `hA'`, `hFB`, `hQ'B` of the leg chain).

## References

* QED3.tex 31a47c5: l.17406-17414, l.17610-17618, l.17631-17642.
* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §2.1 (`U_B`, `τ B`) and §3.2 (the transport bound).
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge.Extraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- **The transport along a line of connections** ([RN1, §2.1]): along `u ↦ u v + A` the
transport `U(u) = e^{i q τ(u v + A)}` of a pair has the derivative `i q τ(v) U(z)` at `z`. -/
theorem hasDerivAt_pairTransport_smul_add (q : ℝ) (v A : LatticeLink (ι → ZMod m) ι → ℂ)
    (c c' : ι → ZMod m) (z : ℂ) :
    HasDerivAt (fun u : ℂ ↦ pairTransport q (u • v + A) c c')
      (Complex.I * q *
          (contourSumₗ (Pi.single · (1 : ZMod m)) c (torusOffset c c')).complexExtend v *
        pairTransport q (z • v + A) c c') z := by
  set T := (contourSumₗ (Pi.single · (1 : ZMod m)) c (torusOffset c c')).complexExtend with hT
  have e : ∀ u : ℂ, pairTransport q (u • v + A) c c' =
      Complex.exp (Complex.I * q * (u * T v + T A)) := fun u ↦ by
    rw [pairTransport, ← hT, map_add, map_smul, smul_eq_mul]
  have h1 : HasDerivAt (fun u : ℂ ↦ Complex.I * q * (u * T v + T A)) (Complex.I * q * T v) z := by
    have h := (((hasDerivAt_id z).mul_const (T v)).add_const (T A)).const_mul
      (Complex.I * (q : ℂ))
    simpa only [id_eq, one_mul] using h
  refine (h1.cexp.congr_of_eventuallyEq (Filter.Eventually.of_forall e)).congr_deriv ?_
  rw [e z]
  ring

/-- **The paths of a pair stay between its endpoints**: every link of every coordinate-order path
from `c` with the offset `torusOffset c c'` is based at a site within the sup distance `d(c, c')`
of both `c` and `c'`. -/
theorem torusSupDist_le_of_mem_pathLinks [NeZero m] {c c' : ι → ZMod m} {w : List (ι × Bool)}
    (hw : w ∈ contourFamily (torusOffset c c')) {l : LatticeLink (ι → ZMod m) ι}
    (hl : l ∈ pathLinks (Pi.single · (1 : ZMod m)) c w) :
    ZMod.torusSupDist l.site c ≤ ZMod.torusSupDist c c' ∧
      ZMod.torusSupDist l.site c' ≤ ZMod.torusSupDist c c' := by
  obtain ⟨t, ht, -, hsite⟩ := exists_eq_of_mem_pathLinks_of_mem_contourFamily hw hl
  have hs : ∀ μ, l.site μ = c μ + ((t μ : ℤ) : ZMod m) := fun μ ↦ by
    rw [hsite]
    simp [Finset.sum_apply, Pi.single_apply]
  have hn : ∀ μ, (torusOffset c c' μ).natAbs ≤ ZMod.torusSupDist c c' := fun μ ↦ by
    rw [torusOffset, ← neg_sub, ZMod.natAbs_valMinAbs_neg]
    exact ZMod.natAbs_valMinAbs_le_torusSupDist c c' μ
  refine ⟨ZMod.torusSupDist_le_iff.2 fun μ ↦ ?_, ZMod.torusSupDist_le_iff.2 fun μ ↦ ?_⟩
  · have h1 : ((t μ : ℤ) : ZMod m) = l.site μ - c μ := by
      rw [hs μ]
      ring
    have key : |t μ| ≤ |torusOffset c c' μ| := abs_le.2
      ⟨(le_min (neg_nonpos.2 (abs_nonneg _)) (neg_abs_le _)).trans (ht μ).1,
        (ht μ).2.trans (max_le (abs_nonneg _) (le_abs_self _))⟩
    have key' : ((t μ).natAbs : ℤ) ≤ ((torusOffset c c' μ).natAbs : ℤ) := by
      rw [Int.natCast_natAbs, Int.natCast_natAbs]
      exact key
    exact (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq h1).trans
      ((Int.ofNat_le.1 key').trans (hn μ))
  · have h1 : ((t μ - torusOffset c c' μ : ℤ) : ZMod m) = l.site μ - c' μ := by
      rw [hs μ]
      push_cast
      rw [torusOffset, ZMod.coe_valMinAbs]
      ring
    have key : |t μ - torusOffset c c' μ| ≤ |torusOffset c c' μ| := by
      have h := ht μ
      rcases le_total 0 (torusOffset c c' μ) with hn0 | hn0
      · rw [min_eq_left hn0, max_eq_right hn0] at h
        rw [abs_of_nonneg hn0, abs_le]
        constructor <;> linarith [h.1, h.2]
      · rw [min_eq_right hn0, max_eq_left hn0] at h
        rw [abs_of_nonpos hn0, abs_le]
        constructor <;> linarith [h.1, h.2]
    have key' : ((t μ - torusOffset c c' μ).natAbs : ℤ) ≤ ((torusOffset c c' μ).natAbs : ℤ) := by
      rw [Int.natCast_natAbs, Int.natCast_natAbs]
      exact key
    exact (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq h1).trans
      ((Int.ofNat_le.1 key').trans (hn μ))

end AbelianGauge.Extraction

open ChamberDirac AffineSignedPerm CubicalCell AbelianGauge.Extraction

namespace AbelianGauge

/-- **The transport of a Hölder pair along a mark of the stop** (QED3.tex 31a47c5 proof of
prop:interacting-local-insertions, l.17631-17642: `(∂_B δ_{α,A}) H_*` is bounded by
`4 d_X^{1-α} ε_B |H_* v(x')|` and vanishes unless the pair is within `M` of `P_B`; the long-pair
phase bound l.17398-17404). On the torus `(ℤ/L^k N')³` with the Hölder pairs at sup distance at most
`s_c`, a real copy `v` with `|v| ≤ M_v`, a set `P⁺` containing every unit block `z'` with
`L^k d(z, z') ≤ s_c + L^k` for the block `z` of the base site of a link of the support of `v` (the
print's enlargement of `P_B` to `P_B⁺`), `0 ≤ α ≤ 1`, a connection `z v + A` with
`|Im| ≤ θ₁` on every link, `|q| 3 s_c θ₁ ≤ 1/4` and `s_c ≤ M L^k`: the derivative
`i q τ(v) U(z)` of the transport (`AbelianGauge.Extraction.hasDerivAt_pairTransport_smul_add`) is at
most `4 ε D` on a short pair (sup distance at most `L^k`) and `4 M ε D` on a long one,
`ε = L^k |q| M_v`, `D = (max(d, 1)/L^k)^α`, and vanishes unless the block of the first (short) or of
the second (long) point lies in `P⁺`; the transport of a long pair is at most `4/3`. The factor
`d_X^{1-α}` of the print's bound (l.17631-17642) is not kept, as the print's next lines do not
keep it; the constant `C_H` is unchanged. -/
theorem norm_transportDeriv_le_and_norm_pairTransport_le {L : ℕ} [NeZero L] (k N' : ℕ)
    [NeZero N'] [NeZero (L ^ k * N')] {sc : ℕ} {q α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (v : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ) {Mv : ℝ}
    (hv : ∀ l, |v l| ≤ Mv) {P' : Finset (Fin 3 → ZMod N')}
    (hP' : ∀ l, v l ≠ 0 → ∀ z', L ^ k * ZMod.torusSupDist (torusBlockIndex (L ^ k) N' l.site) z' ≤
      sc + L ^ k → z' ∈ P')
    (A : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) (z : ℂ) {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁)
    (hB : ∀ l, |((z • (fun l ↦ (v l : ℂ)) + A) l).im| ≤ θ₁) (hq : |q| * (3 * sc * θ₁) ≤ 1 / 4)
    {M : ℝ} (hM : (sc : ℝ) ≤ M * (L : ℝ) ^ k) :
    (∀ x : HolderPair (L ^ k * N') sc, ZMod.torusSupDist x.1.1.1 x.1.2.1 ≤ L ^ k →
      ‖Complex.I * q * (contourSumₗ (Pi.single · (1 : ZMod (L ^ k * N'))) x.1.1.1
          (torusOffset x.1.1.1 x.1.2.1)).complexExtend (fun l ↦ (v l : ℂ)) *
        Extraction.pairTransport q (z • (fun l ↦ (v l : ℂ)) + A) x.1.1.1 x.1.2.1‖ ≤
      4 * ((L : ℝ) ^ k * |q| * Mv) *
        (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / (L ^ k : ℕ)) ^ α *
        (if torusBlockIndex (L ^ k) N' x.1.1.1 ∈ P' then 1 else 0)) ∧
    (∀ x : HolderPair (L ^ k * N') sc, ¬ ZMod.torusSupDist x.1.1.1 x.1.2.1 ≤ L ^ k →
      ‖Extraction.pairTransport q (z • (fun l ↦ (v l : ℂ)) + A) x.1.1.1 x.1.2.1‖ ≤ 4 / 3) ∧
    (∀ x : HolderPair (L ^ k * N') sc, ¬ ZMod.torusSupDist x.1.1.1 x.1.2.1 ≤ L ^ k →
      ‖Complex.I * q * (contourSumₗ (Pi.single · (1 : ZMod (L ^ k * N'))) x.1.1.1
          (torusOffset x.1.1.1 x.1.2.1)).complexExtend (fun l ↦ (v l : ℂ)) *
        Extraction.pairTransport q (z • (fun l ↦ (v l : ℂ)) + A) x.1.1.1 x.1.2.1‖ ≤
      4 * M * ((L : ℝ) ^ k * |q| * Mv) *
        (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / (L ^ k : ℕ)) ^ α *
        (if torusBlockIndex (L ^ k) N' x.1.2.1 ∈ P' then 1 else 0)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos hL0 k
  have hLk1 : (1 : ℝ) ≤ (L : ℝ) ^ k := by
    have h : 1 ≤ L ^ k := Nat.one_le_iff_ne_zero.2 (pow_ne_zero k (NeZero.ne L))
    exact_mod_cast h
  have hLkn : ((L ^ k : ℕ) : ℝ) = (L : ℝ) ^ k := Nat.cast_pow L k
  have hLk' : (L : ℝ) ^ k ≠ 0 := hLk.ne'
  have hMv : 0 ≤ Mv := (abs_nonneg _).trans (hv ⟨0, 0⟩)
  have hε0 : 0 ≤ (L : ℝ) ^ k * |q| * Mv := mul_nonneg (mul_nonneg hLk.le (abs_nonneg q)) hMv
  have hM0 : 0 ≤ M := by
    have h : 0 ≤ M * (L : ℝ) ^ k := (Nat.cast_nonneg sc).trans hM
    exact nonneg_of_mul_nonneg_left h hLk
  -- the contour average of the copy and the transport
  have hτ : ∀ x : HolderPair (L ^ k * N') sc,
      ‖(contourSumₗ (Pi.single · (1 : ZMod (L ^ k * N'))) x.1.1.1
          (torusOffset x.1.1.1 x.1.2.1)).complexExtend (fun l ↦ (v l : ℂ))‖ ≤
        3 * (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) * Mv := fun x ↦ by
    have h := norm_complexExtend_contourSumₗ_le (Pi.single · (1 : ZMod (L ^ k * N'))) x.1.1.1
      (torusOffset x.1.1.1 x.1.2.1) (D := fun l ↦ (v l : ℂ)) hMv (fun w _ l _ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact hv l)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hMv)
    have hnat : ∑ ν, (torusOffset x.1.1.1 x.1.2.1 ν).natAbs ≤
        3 * ZMod.torusSupDist x.1.1.1 x.1.2.1 := by
      calc ∑ ν, (torusOffset x.1.1.1 x.1.2.1 ν).natAbs ≤
            ∑ _ν : Fin 3, ZMod.torusSupDist x.1.1.1 x.1.2.1 :=
            Finset.sum_le_sum fun ν _ ↦ by
              rw [torusOffset, ← neg_sub, ZMod.natAbs_valMinAbs_neg]
              exact ZMod.natAbs_valMinAbs_le_torusSupDist _ _ ν
        _ = 3 * ZMod.torusSupDist x.1.1.1 x.1.2.1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact_mod_cast hnat
  have hU : ∀ x : HolderPair (L ^ k * N') sc,
      ‖Extraction.pairTransport q (z • (fun l ↦ (v l : ℂ)) + A) x.1.1.1 x.1.2.1‖ ≤ 4 / 3 :=
    fun x ↦ by
      have hnat : ∑ ν, (torusOffset x.1.1.1 x.1.2.1 ν).natAbs ≤ 3 * sc := by
        calc ∑ ν, (torusOffset x.1.1.1 x.1.2.1 ν).natAbs ≤ ∑ _ν : Fin 3, sc :=
              Finset.sum_le_sum fun ν _ ↦ by
                rw [torusOffset, ← neg_sub, ZMod.natAbs_valMinAbs_neg]
                exact (ZMod.natAbs_valMinAbs_le_torusSupDist _ _ ν).trans x.2.2
          _ = 3 * sc := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hℓ : ((∑ ν, (torusOffset x.1.1.1 x.1.2.1 ν).natAbs : ℕ) : ℝ) ≤ 3 * (sc : ℝ) := by
        exact_mod_cast hnat
      refine (Extraction.norm_pairTransport_le hθ₁ hB hℓ).trans ?_
      exact (Real.exp_le_exp.2 (le_of_eq_of_le (by ring) hq)).trans exp_one_div_four_le
  -- a nonzero contour average puts both blocks in `P⁺`
  have hb : ∀ y y' : Fin 3 → ZMod (L ^ k * N'), L ^ k * ZMod.torusSupDist
      (torusBlockIndex (L ^ k) N' y) (torusBlockIndex (L ^ k) N' y') ≤
        ZMod.torusSupDist y y' + L ^ k := fun y y' ↦
    EuclideanSpace.mul_torusSupDist_torusCoarse_le y y'
  have hsupp : ∀ x : HolderPair (L ^ k * N') sc,
      (contourSumₗ (Pi.single · (1 : ZMod (L ^ k * N'))) x.1.1.1
        (torusOffset x.1.1.1 x.1.2.1)).complexExtend (fun l ↦ (v l : ℂ)) ≠ 0 →
      torusBlockIndex (L ^ k) N' x.1.1.1 ∈ P' ∧ torusBlockIndex (L ^ k) N' x.1.2.1 ∈ P' := by
    intro x hx
    obtain ⟨w, hw, l, hl, hvl⟩ : ∃ w ∈ contourFamily (torusOffset x.1.1.1 x.1.2.1),
        ∃ l ∈ pathLinks (Pi.single · (1 : ZMod (L ^ k * N'))) x.1.1.1 w, v l ≠ 0 := by
      by_contra hcon
      apply hx
      have h := norm_complexExtend_contourSumₗ_le (Pi.single · (1 : ZMod (L ^ k * N'))) x.1.1.1
        (torusOffset x.1.1.1 x.1.2.1) (D := fun l ↦ (v l : ℂ)) le_rfl (fun w hw l hl ↦ by
          have hv0 : v l = 0 := by
            by_contra hne
            exact hcon ⟨w, hw, l, hl, hne⟩
          rw [hv0, Complex.ofReal_zero, norm_zero])
      rw [mul_zero] at h
      exact norm_le_zero_iff.1 h
    obtain ⟨h1, h2⟩ := Extraction.torusSupDist_le_of_mem_pathLinks hw hl
    have hd : ZMod.torusSupDist x.1.1.1 x.1.2.1 ≤ sc := x.2.2
    exact ⟨hP' l hvl _ ((hb l.site x.1.1.1).trans (Nat.add_le_add_right (h1.trans hd) _)),
      hP' l hvl _ ((hb l.site x.1.2.1).trans (Nat.add_le_add_right (h2.trans hd) _))⟩
  -- the derivative is at most `4 |q| M_v d`
  have hbase : ∀ x : HolderPair (L ^ k * N') sc,
      ‖Complex.I * q * (contourSumₗ (Pi.single · (1 : ZMod (L ^ k * N'))) x.1.1.1
          (torusOffset x.1.1.1 x.1.2.1)).complexExtend (fun l ↦ (v l : ℂ)) *
        Extraction.pairTransport q (z • (fun l ↦ (v l : ℂ)) + A) x.1.1.1 x.1.2.1‖ ≤
      4 * |q| * Mv * (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) := fun x ↦ by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have h3 : 0 ≤ 3 * (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) * Mv :=
      mul_nonneg (by positivity) hMv
    calc |q| * ‖(contourSumₗ (Pi.single · (1 : ZMod (L ^ k * N'))) x.1.1.1
            (torusOffset x.1.1.1 x.1.2.1)).complexExtend (fun l ↦ (v l : ℂ))‖ *
          ‖Extraction.pairTransport q (z • (fun l ↦ (v l : ℂ)) + A) x.1.1.1 x.1.2.1‖ ≤
          |q| * (3 * (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) * Mv) * (4 / 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hτ x) (abs_nonneg q)) (hU x) (norm_nonneg _)
            (mul_nonneg (abs_nonneg q) h3)
      _ = 4 * |q| * Mv * (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) := by ring
  have hD0 : ∀ x : HolderPair (L ^ k * N') sc,
      0 ≤ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / (L ^ k : ℕ)) ^ α := fun x ↦
    Real.rpow_nonneg (div_nonneg (le_max_of_le_right zero_le_one) (Nat.cast_nonneg _)) _
  refine ⟨fun x hs ↦ ?_, fun x _ ↦ hU x, fun x hl ↦ ?_⟩
  · by_cases h0 : (contourSumₗ (Pi.single · (1 : ZMod (L ^ k * N'))) x.1.1.1
        (torusOffset x.1.1.1 x.1.2.1)).complexExtend (fun l ↦ (v l : ℂ)) = 0
    · rw [h0, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hε0) (hD0 x))
        (by split_ifs <;> norm_num)
    rw [ite_eq_left (hsupp x h0).1, mul_one]
    -- the short pair: `d ≤ L^k (max(d, 1)/L^k)^α`
    set dd : ℝ := (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) with hdd
    have hdL : dd ≤ (L : ℝ) ^ k := by
      rw [hdd]
      have h : ((ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℕ) : ℝ) ≤ ((L ^ k : ℕ) : ℝ) :=
        by exact_mod_cast hs
      rw [hLkn] at h
      exact h
    have hm1 : max dd 1 ≤ (L : ℝ) ^ k := max_le hdL hLk1
    have hr0 : 0 < max dd 1 / (L ^ k : ℕ) := by
      rw [hLkn]
      exact div_pos (lt_max_of_lt_right one_pos) hLk
    have hr1 : max dd 1 / (L ^ k : ℕ) ≤ 1 := by
      rw [hLkn, div_le_one hLk]
      exact hm1
    have hrα : max dd 1 / (L ^ k : ℕ) ≤ (max dd 1 / (L ^ k : ℕ)) ^ α := by
      have h := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hα1
      rwa [Real.rpow_one] at h
    have hdD : dd ≤ (L : ℝ) ^ k * (max dd 1 / (L ^ k : ℕ)) ^ α := by
      have e : (L : ℝ) ^ k * (max dd 1 / (L ^ k : ℕ)) = max dd 1 := by
        rw [hLkn]
        field_simp
      calc dd ≤ max dd 1 := le_max_left _ _
        _ = (L : ℝ) ^ k * (max dd 1 / (L ^ k : ℕ)) := e.symm
        _ ≤ (L : ℝ) ^ k * (max dd 1 / (L ^ k : ℕ)) ^ α :=
            mul_le_mul_of_nonneg_left hrα hLk.le
    refine (hbase x).trans ?_
    calc 4 * |q| * Mv * dd ≤ 4 * |q| * Mv * ((L : ℝ) ^ k * (max dd 1 / (L ^ k : ℕ)) ^ α) :=
          mul_le_mul_of_nonneg_left hdD (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg q)) hMv)
      _ = 4 * ((L : ℝ) ^ k * |q| * Mv) * (max dd 1 / (L ^ k : ℕ)) ^ α := by ring
  · by_cases h0 : (contourSumₗ (Pi.single · (1 : ZMod (L ^ k * N'))) x.1.1.1
        (torusOffset x.1.1.1 x.1.2.1)).complexExtend (fun l ↦ (v l : ℂ)) = 0
    · rw [h0, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) hε0) (hD0 x))
        (by split_ifs <;> norm_num)
    rw [ite_eq_left (hsupp x h0).2, mul_one]
    -- the long pair: `D ≥ 1` and `d ≤ s_c ≤ M L^k`
    set dd : ℝ := (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) with hdd
    have hdsc : dd ≤ (sc : ℝ) := by
      rw [hdd]
      exact_mod_cast x.2.2
    have hLd : (L : ℝ) ^ k ≤ dd := by
      rw [hdd]
      have h : ((L ^ k : ℕ) : ℝ) ≤ ((ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℕ) : ℝ) :=
        by exact_mod_cast (not_le.1 hl).le
      rw [hLkn] at h
      exact h
    have hD1 : 1 ≤ (max dd 1 / (L ^ k : ℕ)) ^ α := by
      refine Real.one_le_rpow ?_ hα0
      rw [hLkn, one_le_div hLk]
      exact hLd.trans (le_max_left _ _)
    refine (hbase x).trans ?_
    calc 4 * |q| * Mv * dd ≤ 4 * |q| * Mv * (M * (L : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (hdsc.trans hM)
            (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg q)) hMv)
      _ = 4 * M * ((L : ℝ) ^ k * |q| * Mv) * 1 := by ring
      _ ≤ 4 * M * ((L : ℝ) ^ k * |q| * Mv) * (max dd 1 / (L ^ k : ℕ)) ^ α :=
          mul_le_mul_of_nonneg_left hD1 (mul_nonneg (mul_nonneg (by norm_num) hM0) hε0)

/-- **The fine data of one leg datum along a mark of the stop** (QED3.tex 31a47c5
prop:interacting-local-insertions, the local insertion l.17466 and the proof l.17592-17598; the
marks l.17155-17158, l.17347-17349): on the torus `(ℤ/L^k N')³` at the level-`k` chamber data with
a spin family `γ` whose photon hop rows are at most `3 (ρ + 1)` (`chamberGamma`, and `-γᵀ` for the
barred legs), `0 ≤ ρ ≤ 1`, `0 ≤ b ≤ 1`, along the line `u ↦ B(u) = u v + A` of a real copy `v`
with `|v| ≤ M_v` whose support has the unit blocks of both ends of its links in `P`, at a point `z`
with `|q Im B(z)| ≤ θ₁` and `L^k θ₁ ≤ 1/4`: the fine operator `η⁻¹ ∑ᵢ Δᵢ(e^{i q B(u)}) + μ`,
`η = L^{-k}` (the operator of `meanFieldC`), and the block average and the block lift of the phases
`e^{i q τ_k B(u)}` have derivatives `R₁`, `Q₁`, `Q'₁` at `z`; with `ε = L^k |q| M_v` the insertion
`F_B = R₁ + b (Q'₁ Q + Q' Q₁)` has `|F_B|(y, y') ≤ ε (15 [y = y'] + 8 [y ~ y'])` on `P × P` and
vanishes elsewhere (`~` the face neighbours), and `|Q'₁|(y, y') ≤ (9/4) ε [y = y' ∈ P]` (the
premises `hR`, `hA`, `hA'`, `hFB`, `hQ'B` of
`sum_norm_repr_legDeriv_le_of_terminalFieldMaps_shortPairs_nearSnd`). Proof:
`blockMajorant_terminalFineMapsDeriv_coarseCurve_le` along the line, as in
`exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le`. -/
theorem exists_hasDerivAt_fineMaps_and_insertion_le_of_mark {L : ℕ} [NeZero L] (hLo : Odd L)
    (k N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')]
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (μ : ℝ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hhop : ∀ (r : SignedPerm (Fin 3)) (a : Fin 2 ⊕ Fin 2),
      ∑ a', ‖bondHopping γ (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ r (Fin.last 3) a a'‖ ≤
        3 * (ρ + 1))
    (q : ℝ) (v : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ) {Mv : ℝ}
    (hv : ∀ l, |v l| ≤ Mv) {P : Finset (Fin 3 → ZMod N')}
    (hP : ∀ l, v l ≠ 0 → torusBlockIndex (L ^ k) N' l.site ∈ P ∧
      torusBlockIndex (L ^ k) N' (l.site + Pi.single l.dir 1) ∈ P)
    (A : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) (z : ℂ) {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁)
    (hB : ∀ l, |q * ((z • (fun l ↦ (v l : ℂ)) + A) l).im| ≤ θ₁) (hθ : (L : ℝ) ^ k * θ₁ ≤ 1 / 4) :
    ∃ (R₁ : Matrix (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
        (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ)
      (A₁ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2))
        (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ)
      (A'₁ : Matrix (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
        ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ),
      HasDerivAt (fun u : ℂ ↦ ((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ •
        ∑ i, bondDifferenceC (ZMod.torusCast (L ^ k * N')) γ ![6, 6 * √2, 6 * √2, 6] ρ
          (linkPhaseC q (u • (fun l ↦ (v l : ℂ)) + A)) i + (μ : ℂ) • 1) R₁ z ∧
      HasDerivAt (fun u : ℂ ↦ blockAverageUnits (s := Fin 2 ⊕ Fin 2)
        (fun x : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦
          torusBlockIndex (L ^ k) N' x.1)
        (fun x ↦ chamberSitePhase L k q (u • (fun l ↦ (v l : ℂ)) + A) x.1)) A₁ z ∧
      HasDerivAt (fun u : ℂ ↦ blockLiftUnits (s := Fin 2 ⊕ Fin 2)
        (fun x : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦
          torusBlockIndex (L ^ k) N' x.1)
        (fun x ↦ chamberSitePhase L k q (u • (fun l ↦ (v l : ℂ)) + A) x.1)) A'₁ z ∧
      (∀ y y', blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' a.1.1)
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' a.1.1)
        (terminalFineMapsDeriv b
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
            (fun x : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦
              torusBlockIndex (L ^ k) N' x.1)
            (fun x ↦ chamberSitePhase L k q (z • (fun l ↦ (v l : ℂ)) + A) x.1))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
            (fun x : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦
              torusBlockIndex (L ^ k) N' x.1)
            (fun x ↦ chamberSitePhase L k q (z • (fun l ↦ (v l : ℂ)) + A) x.1)) R₁ A₁ A'₁) y y' ≤
        (L : ℝ) ^ k * |q| * Mv * ((if y = y' then 15 else 0) +
          (if ∃ ν, y' = y + Pi.single ν 1 ∨ y = y' + Pi.single ν 1 then 8 else 0)) *
          (if y ∈ P ∧ y' ∈ P then 1 else 0)) ∧
      ∀ y y', blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' a.1.1) Prod.fst A'₁ y y' ≤
        9 / 4 * ((L : ℝ) ^ k * |q| * Mv) * (if y = y' ∧ y' ∈ P then 1 else 0) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos hL0 k
  have hLk1 : (1 : ℝ) ≤ (L : ℝ) ^ k := by
    have h : 1 ≤ L ^ k := Nat.one_le_iff_ne_zero.2 (pow_ne_zero k (NeZero.ne L))
    exact_mod_cast h
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) k))
  have hMv : 0 ≤ Mv := (abs_nonneg _).trans (hv ⟨0, 0⟩)
  have hε : 0 ≤ (L : ℝ) ^ k * |q| * Mv := mul_nonneg (mul_nonneg hLk.le (abs_nonneg q)) hMv
  have hθ1 : θ₁ ≤ 1 / 4 := (le_mul_of_one_le_left hθ₁ hLk1).trans hθ
  have h𝔦0 : 0 ≤ (L : ℝ) ^ k * θ₁ := mul_nonneg hLk.le hθ₁
  -- the line in its exponential form
  obtain ⟨cv, hz', hcv⟩ : ∃ cv : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ,
      (∀ u : ℂ, linkPhaseC q (u • (fun l ↦ (v l : ℂ)) + A) =
        fun l ↦ linkPhaseC q A l * Complex.exp (u * cv l)) ∧
      cv = fun l ↦ Complex.I * q * (v (LatticeLink.equivCubicalCell.symm l) : ℂ) :=
    ⟨_, fun u ↦ linkPhaseC_smul_add q _ A u, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : (Fin 3 → ZMod (L ^ k * N')) → ℂ, d = fun x ↦ Complex.I * q *
      nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ (v (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1) := ⟨_, rfl⟩
  obtain ⟨U, hψ', hU⟩ : ∃ U : ℂ → (Fin 3 → ZMod (L ^ k * N')) → ℂˣ,
      (∀ u : ℂ, chamberSitePhase L k q (u • (fun l ↦ (v l : ℂ)) + A) =
        chamberSitePhase L k q A * U u) ∧ ∀ r x, (U r x : ℂ) = Complex.exp (r * d x) :=
    ⟨fun r x ↦ Units.mk0 (Complex.exp (r * d x)) (Complex.exp_ne_zero _),
      fun u ↦ by rw [chamberSitePhase_smul_add L k q _ A u, hd], fun r x ↦ rfl⟩
  -- the bounds at `z`
  have hzb : ∀ x, ‖bondPhaseC (ZMod.torusCast (L ^ k * N'))
      (linkPhaseC q (z • (fun l ↦ (v l : ℂ)) + A)) x (Fin.last 3)‖ ≤ Real.exp (1 / 4) := by
    intro x
    unfold bondPhaseC
    split_ifs
    · exact (norm_exp_I_mul_le_and_inv_le ((hB _).trans hθ1)).1
    · exact (norm_exp_I_mul_le_and_inv_le ((hB _).trans hθ1)).2
    · rw [norm_one]
      exact Real.one_le_exp (by norm_num)
  have hψb : ∀ x, ‖(chamberSitePhase L k q (z • (fun l ↦ (v l : ℂ)) + A) x : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * θ₁) / 2) ∧
      ‖(((chamberSitePhase L k q (z • (fun l ↦ (v l : ℂ)) + A) x)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * θ₁) / 2) := by
    intro x
    have hP' := norm_expPhaseC_nestedPhaseMap_le (ZMod.torusCast (L ^ k * N')) L k
      ZMod.torusLift hLo h𝔦0
      (fun b ↦ (z • (fun l ↦ (v l : ℂ)) + A) (LatticeLink.equivCubicalCell.symm b))
      (fun l ↦ by
        rw [Real.norm_eq_abs]
        refine (hB _).trans (le_of_eq ?_)
        rw [eq_div_iff hLk.ne']
        ring) (x, 1)
    refine ⟨hP'.1.trans_eq ?_, hP'.2.trans_eq ?_⟩ <;> congr 1 <;> push_cast <;> ring
  rw [hψ' z] at hψb
  rw [hz' z] at hzb
  have hηε : ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * Mv) = |q| * Mv := by
    push_cast
    field_simp
  have hcb : ∀ l, ‖Complex.I * q * (v (LatticeLink.equivCubicalCell.symm l) : ℂ)‖ ≤ |q| * Mv :=
    fun l ↦ by
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact mul_le_mul_of_nonneg_left (hv _) (abs_nonneg _)
  have hcε : ∀ x, ‖bondChargeC (ZMod.torusCast (L ^ k * N')) cv x (Fin.last 3)‖ ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * Mv) := fun x ↦ by
    rw [hηε, hcv]
    unfold bondChargeC
    split_ifs with h1 h2
    · exact hcb _
    · rw [norm_neg]
      exact hcb _
    · exact absurd rfl h1
  have hcP : ∀ x, bondChargeC (ZMod.torusCast (L ^ k * N')) cv x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) N' x.1 ∈ P ∧ torusBlockIndex (L ^ k) N'
        (chamberNeighbor (ZMod.torusCast (L ^ k * N')) x (Fin.last 3)).1 ∈ P := fun x hx ↦ by
    rw [hcv] at hx
    simpa only [siteCast_rfl] using bondChargeC_ne_zero_mem_of_support L k N' q v
      (fun l hl ↦ by simpa only [siteCast_rfl] using hP l hl) x hx
  have hdP : ∀ x : Fin 3 → ZMod (L ^ k * N'), ‖d x‖ ≤
      3 / 2 * ((L : ℝ) ^ k * |q| * Mv) * (if torusBlockIndex (L ^ k) N' x ∈ P then 1 else 0) :=
    fun x ↦ by
      have hJ := norm_nestedPhaseMap_le_of_support hLo k N' v hv
        (fun l hl ↦ by simpa only [siteCast_rfl] using (hP l hl).1) x
      simp only [siteCast_rfl] at hJ
      rw [hd]
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
      calc _ ≤ |q| * (3 / 2 * ((L : ℝ) ^ k * Mv) *
            (if torusBlockIndex (L ^ k) N' x ∈ P then 1 else 0)) :=
            mul_le_mul_of_nonneg_left hJ (abs_nonneg _)
        _ = _ := by ring
  have hθh : Real.exp (1 / 4) * (3 * (ρ + 1)) ≤ 8 := by
    have h43 := exp_one_div_four_le
    nlinarith [mul_nonneg (sub_nonneg.2 h43) (by linarith : (0 : ℝ) ≤ 3 * (ρ + 1))]
  have h32 := ChamberDirac.exp_three_mul_div_two_le hθ
  -- the derivatives
  have hR : HasDerivAt (fun u : ℂ ↦ ((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ •
      chamberDiracC (ZMod.torusCast (L ^ k * N')) γ ![6, 6 * √2, 6 * √2, 6] ρ
        (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + ((L ^ k : ℕ) : ℝ)⁻¹ * μ)
        (fun l ↦ linkPhaseC q A l * Complex.exp (u * cv l)))
      (((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ • chamberDiracDerivC (ZMod.torusCast (L ^ k * N')) γ
        ![6, 6 * √2, 6 * √2, 6] ρ (fun l ↦ linkPhaseC q A l * Complex.exp (z * cv l)) cv) z := by
    open scoped Matrix.Norms.Elementwise in
    exact (hasDerivAt_chamberDiracC_mul_exp (ZMod.torusCast (L ^ k * N')) γ
      ![6, 6 * √2, 6 * √2, 6] ρ _ (linkPhaseC q A) cv z).const_smul
      (((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹)
  have hA := hasDerivAt_blockAverageUnits_mul_exp (s := Fin 2 ⊕ Fin 2)
    (fun x : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ torusBlockIndex (L ^ k) N' x.1)
    (fun x ↦ chamberSitePhase L k q A x.1) (u := fun r x ↦ U r x.1) (fun x ↦ d x.1)
    (fun r x ↦ hU r x.1) z
  have hA' := hasDerivAt_blockLiftUnits_mul_exp (s := Fin 2 ⊕ Fin 2)
    (fun x : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ torusBlockIndex (L ^ k) N' x.1)
    (fun x ↦ chamberSitePhase L k q A x.1) (u := fun r x ↦ U r x.1) (fun x ↦ d x.1)
    (fun r x ↦ hU r x.1) z
  have e : ∀ u : ℂ, (fun x : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦
      chamberSitePhase L k q (u • (fun l ↦ (v l : ℂ)) + A) x.1) =
      (fun x ↦ chamberSitePhase L k q A x.1) * (fun x ↦ U u x.1) := fun u ↦ by
    funext x
    simp only [hψ' u, Pi.mul_apply]
  have h1 : HasDerivAt (fun u : ℂ ↦ ((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ •
      ∑ i, bondDifferenceC (ZMod.torusCast (L ^ k * N')) γ ![6, 6 * √2, 6 * √2, 6] ρ
        (linkPhaseC q (u • (fun l ↦ (v l : ℂ)) + A)) i + (μ : ℂ) • 1)
      (((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ • chamberDiracDerivC (ZMod.torusCast (L ^ k * N')) γ
        ![6, 6 * √2, 6 * √2, 6] ρ (fun l ↦ linkPhaseC q A l * Complex.exp (z * cv l)) cv) z := by
    open scoped Matrix.Norms.Elementwise in
    exact hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
      beta_reduce
      rw [smul_chamberDiracC_eq_add (ZMod.torusCast (L ^ k * N')) γ ![6, 6 * √2, 6 * √2, 6] ρ
        sum_smul_bondDirection_standard hη.ne' μ, hz' u])
  have h2 : HasDerivAt (fun u : ℂ ↦ blockAverageUnits (s := Fin 2 ⊕ Fin 2)
      (fun x : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ torusBlockIndex (L ^ k) N' x.1)
      (fun x ↦ chamberSitePhase L k q (u • (fun l ↦ (v l : ℂ)) + A) x.1))
      (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
        (fun x : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ torusBlockIndex (L ^ k) N' x.1)
        ((fun x ↦ chamberSitePhase L k q A x.1) * (fun x ↦ U z x.1)) *
        diagonal fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          d a.1.1) z := by
    open scoped Matrix.Norms.Elementwise in
    exact hA.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp only [e u])
  have h3 : HasDerivAt (fun u : ℂ ↦ blockLiftUnits (s := Fin 2 ⊕ Fin 2)
      (fun x : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ torusBlockIndex (L ^ k) N' x.1)
      (fun x ↦ chamberSitePhase L k q (u • (fun l ↦ (v l : ℂ)) + A) x.1))
      (-((diagonal fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) ×
          (Fin 2 ⊕ Fin 2) ↦ d a.1.1) *
        blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun x : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦
            torusBlockIndex (L ^ k) N' x.1)
          ((fun x ↦ chamberSitePhase L k q A x.1) * (fun x ↦ U z x.1)))) z := by
    open scoped Matrix.Norms.Elementwise in
    exact hA'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp only [e u])
  refine ⟨_, _, _, h1, h2, h3, fun y y' ↦ ?_, fun y y' ↦ ?_⟩
  · rw [e z]
    exact blockMajorant_terminalFineMapsDeriv_coarseCurve_le (ZMod.torusCast (L ^ k * N')) γ
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' x)
      (η := ((L ^ k : ℕ) : ℝ)⁻¹) hη hb0 hb1
      (nbr := fun y y' : Fin 3 → ZMod N' ↦ ∃ ν, y' = y + Pi.single ν 1 ∨ y = y' + Pi.single ν 1)
      (fun x ↦ by
        simpa only [siteCast_rfl] using
          torusBlockIndex_chamberNeighbor_last (fun ν ↦ ZMod.torusCast_single _ ν) x)
      (zt := fun l ↦ linkPhaseC q A l * Complex.exp (z * cv l)) (c := cv) (P := P)
      (ε := (L : ℝ) ^ k * |q| * Mv) (θ := Real.exp (1 / 4)) (h := 3 * (ρ + 1))
      (𝔦 := (L : ℝ) ^ k * θ₁) hε (Real.exp_pos _).le (by positivity) hθh hθ hcP hcε hhop
      (fun x _ ↦ hzb x) (chamberSitePhase L k q A * U z) (fun x ↦ (hψb x).1)
      (fun x ↦ (hψb x).2) d hdP y y'
  · rw [blockMajorant_neg]
    have h' := blockMajorant_diagonal_mul_blockLiftUnits_le
      (fun x : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ torusBlockIndex (L ^ k) N' x.1)
      ((fun x ↦ chamberSitePhase L k q A x.1) * (fun x ↦ U z x.1)) (fun x ↦ d x.1)
      (by norm_num) (by positivity : 0 ≤ 3 / 2 * ((L : ℝ) ^ k * |q| * Mv))
      (fun x ↦ ((hψb x.1).2).trans h32) (fun x ↦ hdP x.1) y y' (s := Fin 2 ⊕ Fin 2)
    calc _ ≤ 3 / 2 * (3 / 2 * ((L : ℝ) ^ k * |q| * Mv)) *
          (if y = y' ∧ y ∈ P then 1 else 0) := h'
      _ = _ := by
          by_cases hzy : y = y'
          · subst hzy
            ring
          · simp [hzy]

end AbelianGauge

/-- info:
'AbelianGauge.Extraction.hasDerivAt_pairTransport_smul_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.hasDerivAt_pairTransport_smul_add

/-- info:
'AbelianGauge.Extraction.torusSupDist_le_of_mem_pathLinks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.torusSupDist_le_of_mem_pathLinks

/-- info:
'AbelianGauge.norm_transportDeriv_le_and_norm_pairTransport_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.norm_transportDeriv_le_and_norm_pairTransport_le

/-- info:
'AbelianGauge.exists_hasDerivAt_fineMaps_and_insertion_le_of_mark'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_hasDerivAt_fineMaps_and_insertion_le_of_mark
