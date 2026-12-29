/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedPairJunction
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScaleNextClass

/-!
# The estimate (J) at the junctions where the two classes have one top torus

QED3_supplement.tex 4c4750b, Proposition 6.3 (d) (l.4957–4964; proof Step 7, l.5114–5127) at
the native pair `chamberTunedPair`, in the case `Jr = 1` of l.5115–5119: the top torus
`R = R_top(e; h)` of the class `I_h`, `h = L^i`, is the top torus `R_top(e; Lh)` of the class
`I_{Lh}` (`r_K = L r_{K+1}`). The flow of `(m_b; τ)` on `R` under the scheme of `Lh` is then the
top flow of the class `I_{Lh}` itself, so the premises of
`eventually_exists_chargeCeiling_chamberTunedPair_junction_of_lowerFlow` are the native
statements of that class (its tuned flow, slope one, the reading), read in the letters of the
class `I_h` through the identities of `StoppingScaleNextClass`. This file owns:

* `towerReading_pi_congr`: the tower reading at the constant antiperiodic field and the
  normalised constant mode does not change when the charge, the block side, the radii and the
  level charge are replaced by equal ones (the two schemes name one number, l.4940–4946);
* `eventually_exists_chargeCeiling_chamberTunedPair_junction_of_top`: (J) at every junction
  with `r_K = L r_{K+1}`, with no premise on the flows.

The other case, `r_K = r_{K+1}` (`Jr = L`), reads the flow at the projected photon family on the
reference torus of the class `I_{Lh}`; it is not treated here. Nothing here is a claim about a
mass gap.

## References

* QED3_supplement.tex 4c4750b: Proposition 6.3 l.4927–4965, proof Step 7 l.5114–5127.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- **The tower reading at the constant antiperiodic field under equal data**
(QED3_supplement.tex 4c4750b l.4940–4946: the number `𝗓_k` "depends on `(e, N, R, k, t)` alone";
two schemes that name the same charge, torus and radii name the same number): the reading at
the field `e_k Ω ℓ_k = π` and the normalised constant mode of `u = (1, 0, 0, 0)` on the torus of
side `L (L^n S)` is unchanged when the charge `q`, the block side `S`, the radii `q_b` and the
level charge `e_k` are replaced by equal ones. The sides enter the types of the field and of the
mode, which is why the statement is not a rewriting. -/
theorem towerReading_pi_congr (L : ℕ) [NeZero L]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ : ℝ) {q q' : ℝ} (hq : q = q')
    (μ : ℝ) (εv : ℂ) (mIn : ℝ) (j n : ℕ) {S S' : ℕ} [NeZero S] [NeZero S'] (hS : S = S')
    {qb qb' : Fin (j + 1) → ℝ} (hqb : qb = qb') {ek ek' : ℝ} (hek : ek = ek') :
    towerReading L bE ρ q (fun _ ↦ Real.pi / q) μ εv mIn j (L * (L ^ n * S)) qb
        (towerCurlScale L (Fin 3) (j + 1) • fun _ ↦ Real.pi / (ek * (L * (L ^ n * S) : ℕ)))
        (((L * (L ^ n * S)) : ℝ) ^ (-(3 / 2 : ℝ)) •
          towerConstantMode (L * (L ^ n * S)) (fun _ ↦ Real.pi) (Pi.single (Sum.inl 0) 1)) =
      towerReading L bE ρ q' (fun _ ↦ Real.pi / q') μ εv mIn j (L * (L ^ n * S')) qb'
        (towerCurlScale L (Fin 3) (j + 1) • fun _ ↦ Real.pi / (ek' * (L * (L ^ n * S') : ℕ)))
        (((L * (L ^ n * S')) : ℝ) ^ (-(3 / 2 : ℝ)) •
          towerConstantMode (L * (L ^ n * S')) (fun _ ↦ Real.pi) (Pi.single (Sum.inl 0) 1)) := by
  subst hq hS hqb hek
  rfl

/-- NO PREMISE ON THE FLOWS. HYPOTHESIS, said first: `i_0(v) = i_0(v') + 1` for
`v = -log(e L^{i/2})`, `v' = -log(e L^{(i+1)/2})`, that is `r_K = L r_{K+1}`: the top torus of the
class `I_{L^i}` is the top torus of the class `I_{L^{i+1}}` (`Jr = 1`; the other case of
`top_or_reference_sub_half_log` is `Jr = L`). WEAKER than the print in the frame of
`eventually_exists_chargeCeiling_chamberTunedPair_massLink` (an existential threshold on the
block exponent `n`, an existential ceiling on `e L^{(i+1)/2}`, the step maps truncated, the
extractions real parts); `N + i ≥ 3` stands for `N ≥ N_min`.

**(J) at the junctions with one top torus** (QED3_supplement.tex 4c4750b, Proposition 6.3 (d),
l.4957–4964; proof Step 7, l.5114–5127, in the case `R = R_top(e; Lh)`): for `x ∈ I_{L^i}` with
`x - m_b ≤ (w_⋆/a_⋆)/2`, `m_b = L^{-(i+1)}`, `φ(x) - φ(m_b) ≥ -(w_⋆/a_⋆)/6`. Proof:
`eventually_exists_chargeCeiling_chamberTunedPair_junction_of_lowerFlow` at the masses `u_b(τ)`
of the top flow of `(m_b; τ)` of the class `I_{L^{i+1}}`, in the letters
`(T_b, N + i + 1, v - (log L)/2)`: its tuned flow is in the windows `w_k/8` and slope one holds
against it (`eventually_exists_chargeCeiling_chamberTunedPair_slope_one`), its reading is
`exists_chargeCeiling_re_towerReading_pi_eq_of_window`, and the letters of the two classes name
the same stop, charges and sides (`stopLevel_sub_half_log`,
`depthLogCharge_sub_half_log_succ_sub`, `chamberFlowSide_succ_cutoff`), hence the same reading
number (`towerReading_eq_of_add_eq`, `towerReading_pi_congr`). -/
theorem eventually_exists_chargeCeiling_chamberTunedPair_junction_of_top
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (κd : ℝ) (hκd1 : 7 * decay₀ + 7 ≤ κd) (hκd2 : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) (hεα : 1 - ε < α) (p0 : ℝ) (hp0 : 1 ≤ p0) :
    ∀ᶠ n in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → ∀ N i : ℕ,
      e * Real.sqrt ((L : ℝ) ^ (i + 1)) ≤ ē → 3 ≤ N + i →
      depthSizeExp L 2 (-Real.log (e * Real.sqrt ((L : ℝ) ^ i))) 0 =
        depthSizeExp L 2 (-Real.log (e * Real.sqrt ((L : ℝ) ^ (i + 1)))) 0 + 1 →
      let v : ℝ := -Real.log (e * Real.sqrt ((L : ℝ) ^ i))
      let s : ℕ := stopDepth L n 2 (n + depthSizeExp L 2 v 0) v
      let es : ℝ := Real.exp (-depthLogCharge L v s)
      let φ : ℝ → ℝ := fun x ↦
        x + (L : ℝ) ^ N * (chamberTunedPair ρ L n 2 ε α κd bE x p0 N e).1
      ∀ x, ((L : ℝ) ^ (i + 1))⁻¹ < x → x ≤ ((L : ℝ) ^ i)⁻¹ →
        x - ((L : ℝ) ^ (i + 1))⁻¹ ≤ es ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s / (L : ℝ) ^ i / 2 →
        -(es ^ (3 / 4 - 8 * ε) * (L : ℝ) ^ s / (L : ℝ) ^ i / 6) ≤
          φ x - φ ((L : ℝ) ^ (i + 1))⁻¹ := by
  have hL1n : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL1n
  have hL0 : (0 : ℝ) < L := by linarith
  have hpow : ∀ j : ℕ, (0 : ℝ) < (L : ℝ) ^ j := fun j ↦ pow_pos hL0 j
  have hc0 : (0 : ℝ) ≤ 61 * (sizeConst * count₀) := by linarith [one_le_sizeConst_mul_count₀]
  obtain ⟨ēc, hēc, hcl⟩ := exists_chargeCeiling_massLink hε hε1
  filter_upwards [eventually_exists_chargeCeiling_chamberTunedPair_junction_of_lowerFlow hρ hρ1 L
      hL hLfl hα0 hα1 bE hbE κd hκd1 hκd2 ε hε hε1 hεα p0 hp0 2 le_rfl,
    eventually_exists_chargeCeiling_chamberTunedPair_slope_one hρ hρ1.le L hL hLfl hα0 hα1 bE hbE
      κd hκd1 hκd2 ε hε hε1 hεα p0 hp0 2 le_rfl,
    exists_chargeCeiling_re_towerReading_pi_eq_of_window hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1
      hκd2 ε hε hε1 hεα p0] with n HJ HT HD
  obtain ⟨ē₁, hē₁, HJ⟩ := HJ
  obtain ⟨ē₂, hē₂, HT⟩ := HT
  obtain ⟨ē₃, hē₃, HD⟩ := HD
  obtain ⟨ē₄, hē₄, hsc⟩ :=
    exists_chargeCeiling_scaleSmallness_of_three_le hL1n hε (r := 2) le_rfl hc0 hē₃
  refine ⟨min (min ē₁ ē₂) (min ē₄ ēc), lt_min (lt_min hē₁ hē₂) (lt_min hē₄ hēc),
    fun e he N i hei h3 hJr ↦ ?_⟩
  have hc1 := hei.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc2 := hei.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc4 := hei.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcc := hei.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmono : e * Real.sqrt ((L : ℝ) ^ i) ≤ e * Real.sqrt ((L : ℝ) ^ (i + 1)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (pow_le_pow_right₀ hL1.le (Nat.le_succ i))) he.le
  have hqb : 0 < e * Real.sqrt ((L : ℝ) ^ (i + 1)) := mul_pos he (Real.sqrt_pos.2 (hpow _))
  have h13 : e * Real.sqrt ((L : ℝ) ^ (i + 1)) ≤ 1 / 3 := (hcl _ hqb hcc).1
  have H' := HJ e he N i (hmono.trans hc1) h3
  dsimp only at H' ⊢
  obtain ⟨vc, hvc⟩ : ∃ vc : ℝ, vc = -Real.log (e * Real.sqrt ((L : ℝ) ^ i)) := ⟨_, rfl⟩
  rw [← hvc] at H' hJr ⊢
  rw [neg_log_mul_sqrt_pow_succ (NeZero.pos L) he i, ← hvc] at hJr
  obtain ⟨Tb, hTb⟩ : ∃ Tb : ℕ, Tb = n + depthSizeExp L 2 (vc - Real.log L / 2) 0 := ⟨_, rfl⟩
  have hTc : n + depthSizeExp L 2 vc 0 = Tb + 1 := by rw [hJr, hTb, add_assoc]
  rw [hTc] at H' ⊢
  intro x hx1 hx2 hxs
  -- the junction point in its own class
  have hmb0 : (0 : ℝ) < ((L : ℝ) ^ (i + 1))⁻¹ := inv_pos.2 (hpow _)
  have hmb1 : ((L : ℝ) ^ (i + 1 + 1))⁻¹ < ((L : ℝ) ^ (i + 1))⁻¹ := by
    rw [inv_lt_inv₀ (hpow _) (hpow _)]
    exact pow_lt_pow_right₀ hL1 (Nat.lt_succ_self _)
  have hmble : ((L : ℝ) ^ (i + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1.le)
  have hclsb : (Int.log L (((L : ℝ) ^ (i + 1))⁻¹)⁻¹).toNat = i + 1 :=
    toNat_intLog_inv_eq_of_mem_class hL1n hmb1 le_rfl
  have hsqb : e * √(L ^ (Int.log L (((L : ℝ) ^ (i + 1))⁻¹)⁻¹).toNat : ℕ) =
      e * Real.sqrt ((L : ℝ) ^ (i + 1)) := by
    rw [hclsb, Nat.cast_pow]
  have hvb : vc - Real.log L / 2 = -Real.log (e * Real.sqrt ((L : ℝ) ^ (i + 1))) := by
    rw [neg_log_mul_sqrt_pow_succ (NeZero.pos L) he i, ← hvc]
  -- the frames of the two schemes
  have hsqc : e * √((L ^ i : ℕ) : ℝ) ≤ ē₄ := by
    rw [Nat.cast_pow]
    exact hmono.trans hc4
  have hsqb' : e * √((L ^ (i + 1) : ℕ) : ℝ) ≤ ē₄ := by
    rw [Nat.cast_pow]
    exact hc4
  obtain ⟨-, hvc15, hscc, -, hTic, hsdc, -⟩ := hsc n i N e he hsqc h3 vc (Tb + 1) (N + i)
    (fun j ↦ Real.exp (-depthLogCharge L vc (N + i - j))) (by rw [hvc, Nat.cast_pow])
    (Or.inl hTc.symm) rfl rfl
  obtain ⟨-, hvb15, hscb, h31b, hTib, hsdb, hstopb⟩ := hsc n (i + 1) N e he hsqb'
    (by omega) (vc - Real.log L / 2) Tb (N + i + 1)
    (fun j ↦ Real.exp (-depthLogCharge L (vc - Real.log L / 2) (N + i + 1 - j)))
    (by rw [hvb, Nat.cast_pow]) (Or.inl hTb) (by omega) rfl
  have hvc0 : (0 : ℝ) < vc := by linarith
  have hvb1 : (1 : ℝ) ≤ vc - Real.log L / 2 := by linarith
  have hE2 : stopLevel L n 2 Tb (N + i + 1) (vc - Real.log L / 2) =
      stopLevel L n 2 (Tb + 1) (N + i) vc := stopLevel_sub_half_log hL1n hvc0 hscc hTic hsdc
  have hteq := (stopLevel_eq hL1n hvc0 hscc hTic hsdc).1
  have htK : stopLevel L n 2 (Tb + 1) (N + i) vc ≤ N + i := by omega
  have hKs : N + i - stopLevel L n 2 (Tb + 1) (N + i) vc = stopDepth L n 2 (Tb + 1) vc := by
    omega
  have hE1 : ∀ j, j ≤ N + i → depthLogCharge L (vc - Real.log L / 2) (N + i + 1 - j) =
      depthLogCharge L vc (N + i - j) := fun j hj ↦ depthLogCharge_sub_half_log_succ_sub L vc hj
  have hNN : ((L : ℝ) ^ N)⁻¹ * (L : ℝ) ^ N = 1 := inv_mul_cancel₀ (hpow N).ne'
  -- the tuned flow of the lower class, in its own letters
  have HXb := HT (e * Real.sqrt ((L : ℝ) ^ (i + 1))) hqb hc2 h13 ((L : ℝ) ^ (i + 1))⁻¹ hmb0 hmble
    N e he hsqb.le (by rw [hclsb]; omega) (vc - Real.log L / 2) Tb (N + i + 1)
    (by rw [hsqb, hvb]) hTb (by rw [hclsb]; omega)
  obtain ⟨ub, hub⟩ : ∃ ub : ℝ → ℕ → ℝ, ∀ τ k, ub τ k =
      (chamberFlowPairProduced ρ L n Tb (N + i + 1) (vc - Real.log L / 2) ε α κd bE
        ((L : ℝ) ^ (i + 1))⁻¹ p0 ((τ - ((L : ℝ) ^ (i + 1))⁻¹) * ((L : ℝ) ^ N)⁻¹) k).1 :=
    ⟨fun τ k ↦ (chamberFlowPairProduced ρ L n Tb (N + i + 1) (vc - Real.log L / 2) ε α κd bE
      ((L : ℝ) ^ (i + 1))⁻¹ p0 ((τ - ((L : ℝ) ^ (i + 1))⁻¹) * ((L : ℝ) ^ N)⁻¹) k).1,
      fun _ _ ↦ rfl⟩
  have hφb : (((L : ℝ) ^ (i + 1))⁻¹ + (L : ℝ) ^ N *
      (chamberTunedPair ρ L n 2 ε α κd bE ((L : ℝ) ^ (i + 1))⁻¹ p0 N e).1 -
        ((L : ℝ) ^ (i + 1))⁻¹) * ((L : ℝ) ^ N)⁻¹ =
      (chamberTunedPair ρ L n 2 ε α κd bE ((L : ℝ) ^ (i + 1))⁻¹ p0 N e).1 := by
    rw [add_sub_cancel_left, mul_comm, ← mul_assoc, inv_mul_cancel₀ (hpow N).ne', one_mul]
  have hubt : ∀ k, ub (((L : ℝ) ^ (i + 1))⁻¹ + (L : ℝ) ^ N *
      (chamberTunedPair ρ L n 2 ε α κd bE ((L : ℝ) ^ (i + 1))⁻¹ p0 N e).1) k =
      (chamberFlowPairProduced ρ L n Tb (N + i + 1) (vc - Real.log L / 2) ε α κd bE
        ((L : ℝ) ^ (i + 1))⁻¹ p0
        (chamberTunedPair ρ L n 2 ε α κd bE ((L : ℝ) ^ (i + 1))⁻¹ p0 N e).1 k).1 := fun k ↦ by
    rw [hub, hφb]
  refine H' ub ?_ ?_ ?_ ?_ x hx1 hx2 hxs
  · intro τ
    rw [hub]
    change (τ - ((L : ℝ) ^ (i + 1))⁻¹) * ((L : ℝ) ^ N)⁻¹ = _
    rw [pow_zero, one_mul]
  · intro τ k hk1 hkt hwin
    have hkK : k ≤ N + i := hkt.trans htK
    obtain ⟨ξ, hξ, hre⟩ := HD 2 Tb (N + i + 1) (vc - Real.log L / 2) ((L : ℝ) ^ (i + 1))⁻¹ hvb1
      le_rfl hscb h31b hTib hsdb hmb0 hstopb (k - 1) (by rw [hE2]; omega)
      ((τ - ((L : ℝ) ^ (i + 1))⁻¹) * ((L : ℝ) ^ N)⁻¹) (fun j hj ↦ by
        rw [hE1 j (by omega), ← hub]
        exact hwin j (by omega))
    have hk : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    rw [hk, hE1 k hkK] at hξ
    refine ⟨ξ, hξ, ?_⟩
    have hdm : depthMass L ((L : ℝ) ^ (i + 1))⁻¹ (N + i + 1) =
        ((L : ℝ) ^ (i + 1))⁻¹ * ((L : ℝ) ^ N)⁻¹ := by
      have h := depthMass_eq_bareMass L hmb0 hmble N
      rw [hclsb] at h
      rw [show N + i + 1 = N + (i + 1) by omega, h, zpow_neg, zpow_natCast]
    have hB := towerReading_pi_congr L bE ρ
      (q := Real.exp (-depthLogCharge L (vc - Real.log L / 2) (N + i + 1)))
      (q' := Real.exp (-depthLogCharge L vc (N + i)))
      (by rw [depthLogCharge_sub_half_log_succ]) ((L : ℝ) ^ N)⁻¹ ((0 : ℝ) : ℂ)
      ((τ - 1) * ((L : ℝ) ^ N)⁻¹) (k - 1) n
      (S := chamberFlowSide L n Tb (N + i + 1) (k - 1 + 1))
      (S' := chamberFlowSide L n (Tb + 1) (N + i) (k - 1 + 1))
      (chamberFlowSide_succ_cutoff L n Tb (by omega))
      (qb := fun j : Fin (k - 1 + 1) ↦
        depthLogCharge L (vc - Real.log L / 2) (N + i + 1 - (k - 1 - (j : ℕ))) ^ p0)
      (qb' := fun j : Fin (k - 1 + 1) ↦ depthLogCharge L vc (N + i - (k - 1 - (j : ℕ))) ^ p0)
      (funext fun j ↦ by rw [hE1 _ (by omega)])
      (ek := Real.exp (-depthLogCharge L (vc - Real.log L / 2) (N + i + 1 - (k - 1 + 1))))
      (ek' := Real.exp (-depthLogCharge L vc (N + i - (k - 1 + 1))))
      (by rw [hE1 _ (by omega)])
    refine (congrArg Complex.re ((towerReading_eq_of_add_eq L bE ρ _ _ _ _ _ hρ.le
      (depthMass_pos hL1n hmb0 _) (inv_pos.2 (hpow N)) (by rw [hdm]; ring) ((0 : ℝ) : ℂ)
      _ _ _ _ _).trans hB)).symm.trans (hre.trans ?_)
    rw [hk, hub, ite_eq_right (by omega : ¬k = 0), hdm,
      show (L : ℝ) ^ k * (((L : ℝ) ^ (i + 1))⁻¹ * ((L : ℝ) ^ N)⁻¹) =
        ((L : ℝ) ^ (i + 1))⁻¹ * ((L : ℝ) ^ k * ((L : ℝ) ^ N)⁻¹) by ring]
  · intro τ hwin
    obtain ⟨θ, hθ1, hθ2⟩ := HXb.2.2.2.2.2 ((τ - ((L : ℝ) ^ (i + 1))⁻¹) * ((L : ℝ) ^ N)⁻¹)
      (fun j hj ↦ by
        rw [hE2] at hj
        rw [hE1 j (by omega), ← hub]
        exact hwin j hj)
      (stopLevel L n 2 (Tb + 1) (N + i) vc) (le_of_eq hE2.symm)
    rw [hE1 _ htK, hKs] at hθ2
    refine ⟨θ, hθ2, ?_⟩
    rw [hubt, hub, hθ1]
    linear_combination ((L : ℝ) ^ (stopLevel L n 2 (Tb + 1) (N + i) vc) * (1 + θ) *
      (chamberTunedPair ρ L n 2 ε α κd bE ((L : ℝ) ^ (i + 1))⁻¹ p0 N e).1) * hNN
  · rw [hubt]
    have h8 := HXb.2.1 (stopLevel L n 2 (Tb + 1) (N + i) vc) (le_of_eq hE2.symm)
    rw [hE1 _ htK] at h8
    linarith

end AbelianGauge
