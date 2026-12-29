/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LandauCubeEnergy
public import GibbsMeasure.Model.ChamberDirac.WeightedCubePartition
public import GibbsMeasure.Model.ChamberDirac.WilsonPerturbation
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # The Wilson multiplier of the common Landau field -/

@[expose] public section

noncomputable section

open Finset Function Matrix AffineSignedPerm LatticeGauge


/-- Effect of the ceiling in the side of the good cubes. -/
theorem Real.pow_two_mul_natCeil_logb_le {L v p : ℝ} (hL : 1 < L) (hv : 1 ≤ v) (hp : 0 ≤ p) :
    L ^ (2 * ⌈2 * p * Real.logb L v⌉₊) ≤ L ^ 2 * v ^ (4 * p) := by
  have h0 := zero_lt_one.trans hL
  have hv0 := zero_lt_one.trans_le hv
  have hceil := Nat.ceil_lt_add_one
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp) (Real.logb_nonneg hL hv))
  rw [← Real.rpow_natCast L]
  calc
    _ ≤ L ^ (2 * (2 * p * Real.logb L v + 1)) := by
      apply Real.rpow_le_rpow_of_exponent_le hL.le
      push_cast; linarith
    _ = _ := by
      rw [show 2 * (2 * p * Real.logb L v + 1) = 2 + Real.logb L v * (4 * p) by ring,
        Real.rpow_add h0, Real.rpow_two, Real.rpow_mul h0.le, Real.rpow_logb h0 hL.ne' hv0]

/-- The polynomial factor in Step 5 vanishes after multiplying by the squared lattice
charge, uniformly along every family whose logarithmic charge tends to infinity. -/
theorem tendsto_sq_charge_mul_log_rpow {α : Type*} {l : Filter α} {v : α → ℝ}
    (hv : Filter.Tendsto v l Filter.atTop) (p : ℝ) :
    Filter.Tendsto (fun x ↦ Real.exp (-(v x)) ^ 2 * v x ^ p) l (nhds 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p 2 (by norm_num)).comp hv
  apply h.congr
  intro x
  dsimp only [Function.comp_apply]
  rw [mul_comm, sq, ← Real.exp_add]
  congr 2; ring


/-- The squared phase bound times the squared cube side has order
`4 R² q² L⁴ v^(10p)`, including the ceiling in the side length. -/
theorem Real.sq_mul_cubeSide_sq_le {L v p : ℝ} (hL : 1 < L) (hv : 1 ≤ v) (hp : 0 ≤ p)
    (R q : ℝ) :
    (2 * R * v ^ p * |q|) ^ 2 * (L ^ (2 * ⌈2 * p * Real.logb L v⌉₊)) ^ 2 ≤
      4 * R ^ 2 * q ^ 2 * L ^ 4 * v ^ (10 * p) := by
  have hv0 := zero_lt_one.trans_le hv
  have hcut := Real.pow_two_mul_natCeil_logb_le hL hv hp
  have hs : v ^ (10 * p) = (v ^ p * v ^ (4 * p)) ^ 2 := by
    rw [← Real.rpow_add hv0, ← Real.rpow_two, ← Real.rpow_mul hv0.le]
    congr 1; ring
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcut 2)
    (sq_nonneg _)).trans_eq
  rw [hs]
  simp only [mul_pow, sq_abs]
  ring

namespace AbelianGauge

/-- Along the physical charge family, the source's numerical Step 5 absorption criterion
and the actual cube-side criterion both hold eventually, together with the low-scale cutoff. -/
theorem eventually_towerLandau_absorption {L : ℕ} (hL : 1 < L) (vK : ℝ) {p C₅ C : ℝ}
    (hC₅ : 0 ≤ C₅) (hC : 0 ≤ C) (R : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop,
      let v := depthLogCharge L vK k
      let q := Real.exp (-v)
      let J := ⌈2 * p * Real.logb L v⌉₊
      1 ≤ v ∧ 2 * J ≤ k ∧
        64 * C₅ * C * R ^ 2 * (L : ℝ) ^ 4 * q ^ 2 * v ^ (10 * p) ≤ 1 ∧
        16 * C₅ * C * (2 * R * v ^ p * |q|) ^ 2 * ((L : ℝ) ^ (2 * J)) ^ 2 ≤ 1 := by
  have hv := AbelianGauge.tendsto_depthLogCharge_atTop hL vK
  have h := tendsto_sq_charge_mul_log_rpow hv (10 * p)
  let K := 64 * C₅ * C * R ^ 2 * (L : ℝ) ^ 4
  have hzero : Filter.Tendsto (fun k ↦ K * (Real.exp (-(depthLogCharge L vK k)) ^ 2 *
      depthLogCharge L vK k ^ (10 * p))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using h.const_mul K
  have hsmall := (hzero.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)).mono (fun _ h ↦ h.le)
  by_cases hp : 0 < p
  · have hcut := eventually_two_mul_cubeCutoff_le_depth hL vK hp
    filter_upwards [hv.eventually_ge_atTop 1, hcut, hsmall] with k hvk hJ hbound
    let v := depthLogCharge L vK k
    let q := Real.exp (-v)
    let J := ⌈2 * p * Real.logb L v⌉₊
    change K * (q ^ 2 * v ^ (10 * p)) ≤ 1 at hbound
    refine ⟨hvk, hJ.2, (by simpa only [mul_assoc, K] using hbound), ?_⟩
    have hc := Real.sq_mul_cubeSide_sq_le (L := (L : ℝ)) (by exact_mod_cast hL) hvk hp.le R q
    have hc' := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 16 * C₅ * C)
    calc
      _ = (16 * C₅ * C) * ((2 * R * v ^ p * |q|) ^ 2 * ((L : ℝ) ^ (2 * J)) ^ 2) := by ring
      _ ≤ _ := hc'
      _ = K * (q ^ 2 * v ^ (10 * p)) := by dsimp only [K]; ring
      _ ≤ 1 := hbound
  · let K' := 64 * C₅ * C * R ^ 2
    have hz : Filter.Tendsto (fun k ↦ K' * (Real.exp (-(depthLogCharge L vK k)) ^ 2 *
        depthLogCharge L vK k ^ (2 * p))) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_sq_charge_mul_log_rpow hv (2 * p)).const_mul K'
    filter_upwards [hv.eventually_ge_atTop 1, hsmall,
      hz.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with k hvk hbig hbound
    let v := depthLogCharge L vK k
    let q := Real.exp (-v)
    have hJ : ⌈2 * p * Real.logb L v⌉₊ = 0 := Nat.ceil_eq_zero.2
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt hp))
        (Real.logb_nonneg (by exact_mod_cast hL) hvk))
    dsimp only
    change K * (q ^ 2 * v ^ (10 * p)) ≤ 1 at hbig
    change K' * (q ^ 2 * v ^ (2 * p)) < 1 at hbound
    refine ⟨hvk, (by rw [hJ]; omega), (by simpa only [mul_assoc, K] using hbig), ?_⟩
    rw [hJ, Nat.mul_zero, pow_zero, one_pow, mul_one]
    have he : v ^ (2 * p) = (v ^ p) ^ 2 := by
      rw [mul_comm (2 : ℝ), Real.rpow_mul (zero_le_one.trans hvk), Real.rpow_two]
    rw [he] at hbound
    exact (le_of_eq (by dsimp only [K']; simp only [mul_pow, sq_abs]; ring)).trans hbound.le


end AbelianGauge

/-- Chord deficit of a flat link perturbed by a sum of two real photon fields. -/
theorem norm_circle_mul_exp_add_sub_le (z : Circle) (a h : ℝ) :
    ‖((z * Circle.exp (a + h) : Circle) : ℂ) - z‖ ≤
      ‖Complex.exp (Complex.I * a) - 1‖ + |h| := by
  let u := Circle.exp a
  let w := Circle.exp h
  have hid : (↑z : ℂ) * ((u : ℂ) * w) - z =
      (z : ℂ) * ((u : ℂ) * ((w : ℂ) - 1) + ((u : ℂ) - 1)) := by ring
  rw [Circle.exp_add, Circle.coe_mul, Circle.coe_mul, hid, norm_mul, Circle.norm_coe, one_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Circle.norm_coe, one_mul, add_comm]
  apply add_le_add
  · simp only [u, Circle.coe_exp, mul_comm (a : ℂ), le_refl]
  · simpa only [w, Circle.coe_exp, mul_comm (h : ℂ), Real.norm_eq_abs] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := h))

namespace LatticeGauge.Abelian

/-- Positive-radius coordinate boxes intersect the Landau good event in a neighborhood
of the zero field, including every low-scale constraint and every translated cube. -/
theorem towerBox_inter_towerLandauGood_mem_nhds_zero {κ : Type*} [Fintype κ]
    (L : ℕ) [NeZero L] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    (k N : ℕ) [NeZero N] (J ℓ : ℕ) (hJ : J ≤ k) (hℓ : 0 < ℓ)
    (qb : Fin k → ℝ) (hq : ∀ i, 0 < qb i) {R : ℝ} (hR : 0 < R) :
    towerBox (Fin 3) L k N qb ∩ towerLandauGood L b k N J ℓ hJ R ∈ nhds 0 := by
  let Z := TowerBasisIndex (Fin 3) L κ N k → ℝ
  have nle (f : Z → ℝ) {a : ℝ} (hf : Continuous f) (h₀ : f 0 < a) :
      {z | f z ≤ a} ∈ nhds (0 : Z) :=
    Filter.mem_of_superset ((isOpen_lt hf continuous_const).mem_nhds h₀) (fun _ h ↦ le_of_lt h)
  apply Filter.inter_mem
  · change ∀ᶠ z : Z in nhds 0, ∀ c, c ∈ Set.univ → z c ∈ Set.Icc (-qb c.1) (qb c.1)
    apply Filter.eventually_all.2
    intro c
    have hm : Set.Icc (-qb c.1) (qb c.1) ∈ nhds (0 : ℝ) :=
      Icc_mem_nhds (neg_neg_of_pos (hq _)) (hq _)
    have hc : ∀ᶠ z : Z in nhds 0, z c ∈ Set.Icc (-qb c.1) (qb c.1) :=
      (continuous_apply c).continuousAt.preimage_mem_nhds hm
    exact hc.mono fun _ h _ ↦ h
  · simp only [towerLandauGood, Set.ofPred_forall]
    apply Filter.iInter_mem.2
    intro j
    apply Filter.iInter_mem.2
    intro x
    apply nle
    · dsimp only [Matrix.mulVec, dotProduct]; fun_prop
    · have hLn : 0 < L := NeZero.pos L
      have hpos : (0 : ℝ) < ((L ^ (j : ℕ) : ℕ) : ℝ)⁻¹ * (16 * R ^ 2 * (ℓ : ℝ) ^ 3) := by
        positivity
      refine lt_of_eq_of_lt ?_ hpos
      apply sum_eq_zero
      intro l _
      simp [Matrix.mulVec, dotProduct, Z]

/-- A native one-level tower mode has a nontrivial link phase on the good event even
inside an arbitrarily small coordinate box, at every nonzero real charge. -/
theorem exists_phase_ne_one_of_mem_towerBox_inter_landauGood {κ : Type*} [Fintype κ]
    (L : ℕ) [NeZero L] (hL : Odd L) (h3 : 3 ≤ L)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (u : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N) (ℓ : ℕ) (hℓ : 0 < ℓ)
    {B R q : ℝ} (hB : 0 < B) (hR : 0 < R) (hq : q ≠ 0) :
    ∃ z ∈ towerBox (Fin 3) L 1 N (fun _ ↦ B) ∩ towerLandauGood L b 1 N 1 ℓ le_rfl R,
      ∃ l, Circle.exp (q * ∑ j, towerLandauLayer L b 1 N j z l) ≠ 1 := by
  classical
  let j : Fin 1 := 0
  let u' : (Fin 3 → ZMod (towerSize L N j.rev)) × κ ⊕ NoncentralFace (Fin 3) L
    (towerSize L N j.rev) := u
  let e : TowerBasisIndex (Fin 3) L κ N 1 → ℝ := Pi.single ⟨j.rev, u'⟩ 1
  let K := landauFluctuationKernel (L ^ (j : ℕ)) L (towerSize L N j.rev) j b
  obtain ⟨x, hx⟩ := (physical_weakenedFluctuation_eq_and_columns_ne_zero (n := L ^ (j : ℕ))
    (N := towerSize L N j.rev) (M := L) (K := towerSize L N j.rev)
    (M' := 1) (K' := 1) (j := (j : ℕ))
    hL rfl (by simp [j]; omega) hN b).2 u'
  have hu (t : ℝ) : (fun v ↦ (t • e) ⟨j.rev, v⟩) = Pi.single u' t := by
    funext v
    by_cases hv : v = u'
    · subst v; simp [e]
    · have hh : (⟨j.rev, v⟩ : TowerBasisIndex (Fin 3) L κ N 1) ≠ ⟨j.rev, u'⟩ :=
        fun h ↦ hv (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
      simp [e, Pi.single_eq_of_ne hv, Pi.single_eq_of_ne hh]
  let hside := pow_mul_towerSize_rev L N 1 j
  let l := linkCast hside x
  have he (t : ℝ) :
      (∑ i, towerLandauLayer L b 1 N i (t • e) (l.site, l.dir)) = t * K x u' := by
    rw [Fin.sum_univ_one, towerLandauLayer, show (0 : Fin 1) = j from rfl, hu]
    change linkTransport hside (fun y ↦ (Real.sqrt ((L ^ (j : ℕ) : ℕ) : ℝ))⁻¹ *
      (K *ᵥ Pi.single u' t) y) (linkCast hside x) = _
    have tr {n m : ℕ} (h : n = m) (A : LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ) (x) :
        linkTransport h A (linkCast h x) = A x := by
      subst m; simp [linkTransport_self, linkCast, siteCast_rfl, LatticeLink.congr]
    rw [tr, Matrix.mulVec_single]
    simp only [j, Fin.val_zero, pow_zero, Nat.cast_one, Real.sqrt_one, inv_one, one_mul]
    change K x u' * t = t * K x u'
    exact mul_comm _ _
  have hh := towerBox_inter_towerLandauGood_mem_nhds_zero L b 1 N 1 ℓ le_rfl hℓ
    (fun _ ↦ B) (fun _ ↦ hB) hR
  have ht0 : Continuous (fun t : ℝ ↦ t • e) := by fun_prop
  have ht : Filter.Tendsto (fun t : ℝ ↦ t • e) (nhds 0) (nhds 0) := by
    simpa only [ContinuousAt, zero_smul] using ht0.continuousAt (x := 0)
  have hc0 : Continuous (fun t : ℝ ↦ q * (t * K x u')) := by fun_prop
  have hc : Filter.Tendsto (fun t : ℝ ↦ q * (t * K x u')) (nhds 0) (nhds 0) := by
    simpa only [ContinuousAt, zero_mul, mul_zero] using hc0.continuousAt (x := 0)
  have hb : ∀ᶠ t : ℝ in nhds 0, t • e ∈ _ := ht hh
  have ho : ∀ᶠ t : ℝ in nhds 0, q * (t * K x u') ∈ Set.Ioo (-1) 1 :=
    hc (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
  have hne : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨t, hmem, hsmall, hpos⟩ := ((hb.filter_mono nhdsWithin_le_nhds).and
    ((ho.filter_mono nhdsWithin_le_nhds).and hne)).exists
  refine ⟨t • e, hmem, (l.site, l.dir), ?_⟩
  rw [he]
  intro H
  have hi := Circle.exp_injOn_Icc (a := -1) (b := 1) (by linarith [Real.pi_gt_three])
  exact mul_ne_zero hq (mul_ne_zero (ne_of_gt hpos) hx)
    (hi ⟨hsmall.1.le, hsmall.2.le⟩ (by constructor <;> norm_num) (H.trans Circle.exp_zero.symm))

/-- All fluctuation layers summed on the common fine torus, at every sample in the native
coordinate box and every fine bond. The bound uses only its largest coordinate radius. -/
theorem abs_sum_towerLandauLayer_le_of_mem_towerBox {κ : Type*} [Fintype κ]
    (L M : ℕ) [NeZero L] [NeZero M] (hL : Odd L) (h4 : 4 ≤ L)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N]
    (hN : ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ N = M * t)
    (qb : Fin k → ℝ) {z : TowerBasisIndex (Fin 3) L κ N k → ℝ}
    (hz : z ∈ towerBox (Fin 3) L k N qb) {V : ℝ} (hV : 0 ≤ V) (hq : ∀ i, qb i ≤ V)
    (l : (Fin 3 → ZMod (towerSize L N k)) × Fin 3) :
    |∑ j, towerLandauLayer L b k N j z l| ≤
      2 * (lineFluctuationRowSup (Fin 3) L M b).toReal * V := by
  let R := (lineFluctuationRowSup (Fin 3) L M b).toReal
  let sides := {m : ℕ+ | ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ (m : ℕ) = M * t}
  let N₀ : ℕ+ := ⟨N, NeZero.pos _⟩
  have hS : N₀ ∈ sides := hN
  obtain ⟨t, ht, h13, he⟩ := hN
  have h2 : 2 ≤ N := by
    rw [he]; exact (by omega : 2 ≤ t).trans (Nat.le_mul_of_pos_left _ (NeZero.pos M))
  obtain ⟨hr, -, hR, -⟩ := isLUB_landauSchurSums_pos L hL (by omega) b hS h2
  have eR : sSup (landauRowSums L b sides) = R :=
    (lineFluctuationRowSup_toReal_eq_sSup hL (by omega) M b).symm
  rw [eR] at hr hR
  have hsqrt : 2 ≤ Real.sqrt (L : ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).2
    (by norm_num; exact_mod_cast h4)
  have hr' : (Real.sqrt (L : ℝ))⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hsqrt
  have htail := sum_abs_layers_tail_le (k := k) 0 (inv_nonneg.2 (Real.sqrt_nonneg _)) hr'
    (mul_nonneg hR.le hV) (V := 1) (by simp) (fun j ↦ towerLandauLayer L b k N j z l) (by
      intro j _
      simp only [mul_one]
      apply abs_towerLandauLayer_le_of_mem_towerBox L b k N j qb hz hV (hq j.rev)
      intro y
      let m : ℕ+ := ⟨towerSize L N j.rev, NeZero.pos _⟩
      have hm : m ∈ sides := by
        refine ⟨L ^ (j.rev : ℕ) * t, hL.pow.mul ht,
          h13.trans (Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos L) _)), ?_⟩
        change towerSize L N j.rev = _
        rw [towerSize_eq, he]; ring
      exact hr.1 ⟨j, m, hm, y, rfl⟩)
  simp only [Nat.zero_le, filter_true] at htail
  exact (abs_sum_le_sum_abs ..).trans (htail.trans_eq (by ring))

/-- The Wilson multiplier on the source good event, summed over all chamber sites of the
fine torus, for a spinor of arbitrary finite dimension and any magnetic connection. -/
theorem sum_phase_mul_sq_towerLandau_le_of_good {κ σ : Type*} [Fintype κ]
    [Fintype σ] [DecidableEq σ]
    (L M : ℕ) [NeZero L] [NeZero M] (hL : Odd L) (h4 : 4 ≤ L)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N]
    (hN : ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ N = M * t)
    (qb : Fin k → ℝ) {z : TowerBasisIndex (Fin 3) L κ N k → ℝ}
    (hz : z ∈ towerBox (Fin 3) L k N qb) {v p : ℝ} (hv : 0 < v) (hq : ∀ i, qb i ≤ v ^ p)
    (hcut : 2 * ⌈2 * p * Real.logb L v⌉₊ ≤ k) (q : ℝ)
    (u : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1 → Circle)
    (f : ((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × σ → ℂ)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) :
    let R := (lineFluctuationRowSup (Fin 3) L M b).toReal
    let J := ⌈2 * p * Real.logb L v⌉₊
    let ℓ := L ^ (2 * J)
    let proj := ZMod.torusCast (towerSize L N k) (ι := Fin 3)
    let A := fun l ↦ ∑ j, towerLandauLayer L b k N j z l
    let τ := fun y ↦ ‖Complex.exp (Complex.I * ((q * A (bondLinkCoord proj y) : ℝ) : ℂ)) - 1‖ ^ 2
    let C := 1 / (8 * (min (w (Fin.last 3)) (internalGap w) / (6 * (3 : ℝ)))) + (internalGap w)⁻¹
    z ∈ towerLandauGood L b k N J ℓ (by omega) R →
      (∑ x, τ x * (∑ α, ‖f (x, α)‖ ^ 2)) ≤
        134 * R ^ 2 * q ^ 2 * (∑ x, ∑ α, ‖f (x, α)‖ ^ 2) +
          2 * (2 * R * v ^ p * |q|) ^ 2 * (C * ℓ ^ 2 * chamberEnergy proj u w f) := by
  intro R J ℓ proj A τ C hgood
  have hA := abs_sum_towerLandauLayer_le_of_mem_towerBox L M hL h4 b k N hN qb hz
    (Real.rpow_nonneg hv.le p) hq
  have hT (x) : τ x ≤ (2 * R * v ^ p * |q|) ^ 2 := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := q * A (bondLinkCoord proj x))
    rw [Real.norm_eq_abs, abs_mul] at h
    exact pow_le_pow_left₀ (norm_nonneg _) (h.trans ((mul_le_mul_of_nonneg_left
      (hA _) (abs_nonneg q)).trans_eq (mul_comm ..))) 2
  have hdvd : ℓ ∣ towerSize L N k := by
    rw [towerSize_eq]; exact (pow_dvd_pow L hcut).trans (dvd_mul_right _ N)
  have h := sum_mul_sq_norm_le_chamberEnergy_of_cube_mean hdvd proj (ZMod.torusCast_single _) u hw f
    τ (A := 67 * R ^ 2 * q ^ 2) (fun _ ↦ sq_nonneg _) hT (fun x ↦
      (sum_sq_towerLandau_and_phase_le_of_good L M hL h4 b k N hN qb hz hv hq hcut
        q x hgood).2)
  convert h using 2 <;> ring


/-- The good-event Wilson estimate of Proposition 6.2, Step 5, for arbitrary spinor and
character. The connection is the common Landau sum plus the terminal perturbation. -/
theorem mass_add_wilsonEnergy_le_of_towerLandauGood {κ σ : Type*} [Fintype κ]
    [Fintype σ] [DecidableEq σ]
    (L M : ℕ) [NeZero L] [NeZero M] (hL : Odd L) (h4 : 4 ≤ L)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N]
    (hN : ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ N = M * t)
    (qb : Fin k → ℝ) {z : TowerBasisIndex (Fin 3) L κ N k → ℝ}
    (hz : z ∈ towerBox (Fin 3) L k N qb) {v p : ℝ} (hv : 0 < v) (hq : ∀ i, qb i ≤ v ^ p)
    (hcut : 2 * ⌈2 * p * Real.logb L v⌉₊ ≤ k) (q : ℝ)
    (φ : Fin 3 → ℝ) (a : (Fin 3 → ZMod (towerSize L N k)) × Fin 3 → ℝ)
    (ha : ∀ l, |q * a l| ≤ ((L : ℝ) ^ k)⁻¹)
    {γ : Fin 3 → Matrix σ σ ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (μ : ℝ)
    (f : ((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × σ → ℂ) :
    let w := (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
    let c := freeCoercivityConst w ρ
    let C₅ := 108 / c + 6
    let R := (lineFluctuationRowSup (Fin 3) L M b).toReal
    let proj := ZMod.torusCast (towerSize L N k) (ι := Fin 3)
    let A := fun l ↦ ∑ j, towerLandauLayer L b k N j z l
    let u := fun b ↦ constantLink φ b * Circle.exp (q * (A (CubicalCell.linkEquiv.symm b) +
      a (CubicalCell.linkEquiv.symm b)))
    let D := chamberDirac proj γ w ρ (ρ / 2 * ∑ i, w i + μ) u
    let J := ⌈2 * p * Real.logb L v⌉₊
    let ℓ := L ^ (2 * J)
    let C := 1 / (8 * (min (w (Fin.last 3)) (internalGap w) / (6 * (3 : ℝ)))) + (internalGap w)⁻¹
    let β := μ + 6 * ρ / c * μ ^ 2 + 4 * ρ * C₅ * ((L : ℝ) ^ k)⁻¹ ^ 2 +
      540 * ρ * C₅ * R ^ 2 * q ^ 2
    z ∈ towerLandauGood L b k N J ℓ (by omega) R →
      16 * C₅ * C * (2 * R * v ^ p * |q|) ^ 2 * ℓ ^ 2 ≤ 1 →
      μ * (∑ y, ‖f y‖ ^ 2) + ρ / 2 * chamberEnergy proj u w f ≤
        6 * ρ / c * (∑ y, ‖(D *ᵥ f) y‖ ^ 2) + β * ∑ y, ‖f y‖ ^ 2 := by
  intro w c C₅ R proj A u D J ℓ C β hgood habs
  let F := fun x ↦ ∑ α, ‖f (x, α)‖ ^ 2
  let Z := ∑ x, F x
  let X := chamberEnergy proj u w f
  let τ := fun y ↦ ‖Complex.exp (Complex.I * ((q * A (bondLinkCoord proj y) : ℝ) : ℂ)) - 1‖ ^ 2
  let Q := ∑ x, τ x * F x
  let d := ((L : ℝ) ^ k)⁻¹
  let T := (2 * R * v ^ p * |q|) ^ 2
  let P := ∑ y, ‖(D *ᵥ f) y‖ ^ 2
  have hZ : ∑ y, ‖f y‖ ^ 2 = Z := Fintype.sum_prod_type _
  have hZ0 : 0 ≤ Z := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc : 0 < c := freeCoercivityConst_pos hρ standardWeights_pos
  have hC₅ : 0 ≤ C₅ := by dsimp [C₅]; positivity
  have h67 := sum_phase_mul_sq_towerLandau_le_of_good L M hL h4 b k N hN qb hz hv hq hcut q u f
    standardWeights_pos hgood
  change Q ≤ 134 * R ^ 2 * q ^ 2 * Z + 2 * T * (C * ℓ ^ 2 * X) at h67
  let τ' := fun x ↦ ‖(u (CubicalCell.linkEquiv (bondLinkCoord proj x)) : ℂ) -
    constantLink φ (CubicalCell.linkEquiv (bondLinkCoord proj x))‖ ^ 2
  have hτ' (x) : τ' x ≤ 2 * τ x + 2 * d ^ 2 := by
    let l := bondLinkCoord proj x
    have h := norm_circle_mul_exp_add_sub_le (constantLink φ (CubicalCell.linkEquiv l))
      (q * A l) (q * a l)
    have hn : ‖(u (CubicalCell.linkEquiv l) : ℂ) - constantLink φ (CubicalCell.linkEquiv l)‖ ≤
        ‖Complex.exp (Complex.I * ((q * A l : ℝ) : ℂ)) - 1‖ + d := by
      dsimp only [u]; rw [Equiv.symm_apply_apply, mul_add]; exact h.trans (by gcongr; exact ha _)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    let m := ‖Complex.exp (Complex.I * ((q * A l : ℝ) : ℂ)) - 1‖
    apply h2.trans
    change (m + d) ^ 2 ≤ 2 * m ^ 2 + 2 * d ^ 2
    nlinarith [sq_nonneg (m - d)]
  have hsum : ∑ x, τ' x * F x ≤ 2 * Q + 2 * d ^ 2 * Z := by
    simp only [Q, Z, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ ↦ (mul_le_mul_of_nonneg_right (hτ' x)
      (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (by ring)
  have hE := chamberEnergy_le_massive_response_add_link_sub proj (ZMod.torusCast_single _) u φ hγ
    hγγ sum_smul_bondDirection_standard standardWeights_pos hρ μ f
  dsimp only at hE
  rw [hZ] at hE
  change X ≤ 6 / c * (P + μ ^ 2 * Z) +
    (6 / c * (|(6 : ℝ)| / 2 * (|ρ| + 1)) ^ 2 + 6) * ∑ x, τ' x * F x at hE
  have hh : (|(6 : ℝ)| / 2 * (|ρ| + 1)) ^ 2 ≤ 36 := by
    rw [abs_of_pos hρ, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    nlinarith [mul_nonneg (sub_nonneg.2 hρ') (by linarith : 0 ≤ ρ + 3)]
  have hcoef : 6 / c * (|(6 : ℝ)| / 2 * (|ρ| + 1)) ^ 2 + 6 ≤ 2 * C₅ := by
    have h := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 6 / c)
    dsimp only [C₅]
    ring_nf at h ⊢
    linarith only [h]
  have hWE := hE.trans (add_le_add_right (mul_le_mul hcoef hsum
    (sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _))
    (by positivity)) _)
  have hX : 0 ≤ X := by
    dsimp [X, chamberEnergy]; exact sum_nonneg fun i _ ↦
      mul_nonneg (div_nonneg (standardWeights_pos i).le (by norm_num))
        (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hab := mul_le_mul_of_nonneg_right habs hX
  have hmul := mul_le_mul_of_nonneg_left h67 (by positivity : 0 ≤ 4 * C₅)
  have hX' : X ≤ 12 / c * (P + μ ^ 2 * Z) + (8 * C₅ * d ^ 2 + 1072 * C₅ * R ^ 2 * q ^ 2) * Z := by
    change 16 * C₅ * C * T * ℓ ^ 2 * X ≤ 1 * X at hab
    ring_nf at hWE hmul hab ⊢
    linarith only [hWE, hmul, hab]
  rw [hZ]
  change μ * Z + ρ / 2 * X ≤ 6 * ρ / c * P + β * Z
  have h := mul_le_mul_of_nonneg_left hX' (by positivity : 0 ≤ ρ / 2)
  change μ * Z + ρ / 2 * X ≤ 6 * ρ / c * P +
    (μ + 6 * ρ / c * μ ^ 2 + 4 * ρ * C₅ * d ^ 2 + 540 * ρ * C₅ * R ^ 2 * q ^ 2) * Z
  have hnon := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hρ.le hC₅)
    (sq_nonneg R)) (sq_nonneg q)) hZ0
  ring_nf at h hnon ⊢
  linarith only [h, hnon]

end LatticeGauge.Abelian

/-- info: 'LatticeGauge.Abelian.sum_phase_mul_sq_towerLandau_le_of_good'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.sum_phase_mul_sq_towerLandau_le_of_good

/-- info: 'Real.pow_two_mul_natCeil_logb_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Real.pow_two_mul_natCeil_logb_le

/-- info: 'tendsto_sq_charge_mul_log_rpow'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_sq_charge_mul_log_rpow

/-- info: 'norm_circle_mul_exp_add_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_circle_mul_exp_add_sub_le

/-- info: 'LatticeGauge.Abelian.mass_add_wilsonEnergy_le_of_towerLandauGood'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.mass_add_wilsonEnergy_le_of_towerLandauGood

/-- info: 'LatticeGauge.Abelian.abs_sum_towerLandauLayer_le_of_mem_towerBox'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.abs_sum_towerLandauLayer_le_of_mem_towerBox

/-- info: 'Real.sq_mul_cubeSide_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Real.sq_mul_cubeSide_sq_le

/-- info: 'AbelianGauge.eventually_towerLandau_absorption'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_towerLandau_absorption

/-- info: 'LatticeGauge.Abelian.towerBox_inter_towerLandauGood_mem_nhds_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.towerBox_inter_towerLandauGood_mem_nhds_zero

/-- info: 'LatticeGauge.Abelian.exists_phase_ne_one_of_mem_towerBox_inter_landauGood'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.exists_phase_ne_one_of_mem_towerBox_inter_landauGood
