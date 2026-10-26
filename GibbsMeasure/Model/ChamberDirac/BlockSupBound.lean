/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockInverse
public import GibbsMeasure.Model.ChamberDirac.BlockedHolder
public import GibbsMeasure.Model.ChamberDirac.BlockMeanNorm
public import GibbsMeasure.Model.ChamberDirac.TerminalTorus

/-!
# Uniform pointwise bounds with arbitrary torus holonomy

The weighted inverse bound and the covering-lattice interior estimate give pointwise bounds
for block-supported sources. The source block volume cancels the smoothing factor, leaving
constants independent of the mesh, volume, and constant connection.
-/

@[expose] public section

noncomputable section

open Function Matrix Finset Real LatticeGauge
open scoped Matrix.Norms.L2Operator

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]

/-- The mesh-scaled block inverse maps a source supported on one block to a pointwise
exponentially decaying field, uniformly in the mesh, volume, and arbitrary real connection. -/
theorem exists_norm_blockTorusOperator_inv_mulVec_le
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hn : 1 ≤ n) (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {bl bu : ℝ} (hbl : 0 < bl) :
    ∃ a > 0, ∃ C ≥ 0, ∀ (ℓ J : ℕ) [NeZero ℓ] [NeZero J]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (θ : Fin (n + 1) → ℝ) (μ b : ℝ), 0 ≤ μ → μ ≤ 1 → bl ≤ b → b ≤ bu →
      ∀ ψ : (Fin (n + 1) → ZMod (ℓ * J)) → ℝ,
      (∀ x ν, |ψ (x + Pi.single ν 1) - ψ x| ≤ a / ℓ) →
      ∀ (e : Fin (n + 1) → ZMod J)
      (f : ((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) × s → ℂ),
      (∀ z, torusBlockIndex ℓ J z.1.1 ≠ e → f z = 0) →
      ∀ S : ℝ, (∀ z, Real.exp (ψ z.1.1) * ‖f z‖ ≤ S) →
      ∀ x, ‖((blockTorusOperator p γ w ρ μ b θ)⁻¹ *ᵥ f) x‖ ≤
        C * Real.exp (-ψ x.1.1) * S := by
  obtain ⟨a₀, ha₀, K, hK, hweighted⟩ :=
    exists_l2_opNorm_exp_conj_blockTorusOperator_inv_le (bu := bu) hγ hγγ hw hρ hw0 hbl
  obtain ⟨Cint, hCint, hint⟩ :=
    exists_norm_le_interior_constant_mul_comp γ w ρ hn hγ hγγ hw hρ hw0
  let a := min a₀ 1
  have ha : 0 < a := lt_min ha₀ one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  let O : ℝ := Fintype.card (SignedPerm (Fin (n + 1)))
  let sS : ℝ := Fintype.card s
  have hO : 0 ≤ O := Nat.cast_nonneg _
  have hsS : 0 ≤ sS := Nat.cast_nonneg _
  let CA := 2 * K * √(32 ^ (n + 1) * O * sS)
  let KH := Real.exp (n + 1) + 8 * |bu| * K * √sS * Real.exp (2 * (n + 1))
  let KB := Real.exp (n + 1) * (2 * K * √(O * sS))
  let CB := Cint * (1 / 4 * KH + 8 ^ (((n : ℝ) + 1) / 2) * KB)
  have hCA : 0 ≤ CA := by positivity
  have hKH : 0 ≤ KH := by positivity
  have hKB : 0 ≤ KB := by positivity
  have hCB : 0 ≤ CB := by positivity
  refine ⟨a, ha, CA + CB, by positivity, fun ℓ J _ _ p hp θ μ b hμ hμ1 hb hb' ψ hψ
    e f hf S hS x ↦ ?_⟩
  let β := torusBlockIndex (ι := Fin (n + 1)) ℓ J
  have hβ := exists_photonCube_torusBlockIndex hp
  let chart := ZMod.fineEquiv ℓ J (Fin (n + 1)) (SignedPerm (Fin (n + 1)))
  let φ := fun z ↦ cellPhaseCircle ℓ θ (chart z).2
  let P := blockMean (s := s) (fun z ↦ β z.1) φ
  let T := blockTorusOperator p γ w ρ μ b θ
  let D := chamberDirac p γ w ρ (μ / ℓ + ρ / 2 * ∑ i, w i)
    (constantLink fun ν ↦ θ ν / ℓ)
  let v := T⁻¹ *ᵥ f
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_neZero ℓ
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast Nat.pos_of_neZero ℓ
  have hb0 : 0 ≤ b := hbl.le.trans hb
  have hbabs : |b| ≤ |bu| := by rw [abs_of_nonneg hb0]; exact hb'.trans (le_abs_self _)
  have hℓc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  have hT : T = (ℓ : ℂ) • D + (b : ℂ) • P := by
    dsimp only [T, D]
    rw [add_comm (μ / ℓ), chamberDirac_add_smul_one]
    simp only [blockTorusOperator, smul_add, smul_smul, Complex.ofReal_div,
      Complex.ofReal_natCast, P, φ, β, chart, cellPhase_ofReal, blockMean]
    congr 2
    congr 1
    field_simp
  have hu : IsUnit T := isUnit_blockTorusOperator p hp hγ hγγ hw hρ hw0 hμ
    (hbl.trans_le hb) θ
  have hTv : T *ᵥ v = f := by
    dsimp only [v]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu), one_mulVec]
  have hDv : D *ᵥ v = (ℓ : ℂ)⁻¹ • (f - (b : ℂ) • (P *ᵥ v)) := by
    have heq : (ℓ : ℂ) • (D *ᵥ v) = f - (b : ℂ) • (P *ᵥ v) := by
      rw [hT, add_mulVec, smul_mulVec, smul_mulVec] at hTv
      exact eq_sub_of_add_eq hTv
    rw [← heq, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (NeZero.ne ℓ)), one_smul]
  let δ := a / (ℓ : ℝ)
  have hδ0 : 0 ≤ δ := by positivity
  have hδℓ : δ * ℓ = a := by dsimp [δ]; field_simp
  have hψp : ∀ z ν, |ψ (z + p (Pi.single ν 1)) - ψ z| ≤ δ := by simpa [hp] using hψ
  have hLip := abs_sub_le_mul_sum_abs_of_step p hψp
  have hψall : ∀ z z', |ψ z - ψ z'| ≤ a₀ / ℓ * torusDist z z' := fun z z' ↦
    (abs_sub_le_mul_torusDist_of_step hp hψ z' z).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_left _ _)
        hℓ.le) (torusDist_nonneg' _ _))
  have hblock : ∀ z z', β z = β z' → |ψ z - ψ z'| ≤ a * (n + 1) := by
    intro z z' hzz'
    obtain ⟨k₀, -, hk⟩ := hβ z
    have hz : z ∈ photonCube p k₀ ℓ := by rw [← hk]; simp
    have hz' : z' ∈ photonCube p k₀ ℓ := by
      rw [← hk]
      exact mem_filter.mpr ⟨mem_univ _, hzz'.symm⟩
    obtain ⟨u, hu, hus⟩ := exists_eq_add_of_mem_photonCube p hz hz'
    rw [abs_sub_comm, hu]
    calc |ψ (z + p u) - ψ z| ≤ δ * ∑ ν, |(u ν : ℝ)| := hLip z u
      _ ≤ δ * ((n + 1) * ℓ) := mul_le_mul_of_nonneg_left hus hδ0
      _ = a * (n + 1) := by rw [← hδℓ]; ring
  let E := diagonal (fun z : ((Fin (n + 1) → ZMod (ℓ * J)) ×
    SignedPerm (Fin (n + 1))) × s ↦ (Real.exp (ψ z.1.1) : ℂ))
  let E' := diagonal (fun z : ((Fin (n + 1) → ZMod (ℓ * J)) ×
    SignedPerm (Fin (n + 1))) × s ↦ (Real.exp (-ψ z.1.1) : ℂ))
  have hEE : E' * E = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext z
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  have hW : √(∑ z, ‖(E *ᵥ v) z‖ ^ 2) ≤ K * √(∑ z, ‖(E *ᵥ f) z‖ ^ 2) := by
    have heq : (E * T⁻¹ * E') *ᵥ (E *ᵥ f) = E *ᵥ v := by
      simp only [mulVec_mulVec, Matrix.mul_assoc, hEE, Matrix.mul_one, v]
    have hnorm := hweighted ℓ J p hp θ μ b hμ hb hb' ψ hψall
    have hh := sqrt_sum_norm_mulVec_sq_le (E * T⁻¹ * E') (E *ᵥ f)
    rw [heq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg _))
  set W := √(∑ z, ‖(E *ᵥ v) z‖ ^ 2) with hWdef
  have hEn : ∀ (g : ((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) × s → ℂ) z,
      ‖(E *ᵥ g) z‖ = Real.exp (ψ z.1.1) * ‖g z‖ := fun g z ↦ by
    rw [show E = _ from rfl, mulVec_diagonal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hWpt : ∀ z, Real.exp (ψ z.1.1) * ‖v z‖ ≤ W := fun z ↦ by
    rw [← hEn]
    exact (Real.le_sqrt (norm_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)).2
      (single_le_sum (f := fun z ↦ ‖(E *ᵥ v) z‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ z))
  have hvpt : ∀ z, ‖v z‖ ≤ Real.exp (-ψ z.1.1) * W := fun z ↦ by
    calc ‖v z‖ = Real.exp (-ψ z.1.1) * (Real.exp (ψ z.1.1) * ‖v z‖) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-ψ z.1.1) * W := mul_le_mul_of_nonneg_left (hWpt z) (Real.exp_pos _).le
  have hWset : ∀ (T : Finset (((Fin (n + 1) → ZMod (ℓ * J)) ×
      SignedPerm (Fin (n + 1))) × s)) (τ : ℝ),
      (∀ z ∈ T, τ ≤ ψ z.1.1) → √(∑ z ∈ T, ‖v z‖ ^ 2) ≤ Real.exp (-τ) * W := by
    intro T τ hT
    rw [hWdef, ← Real.sqrt_sq (Real.exp_pos (-τ)).le, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_sum]
    calc ∑ z ∈ T, ‖v z‖ ^ 2 ≤ ∑ z ∈ T, Real.exp (-τ) ^ 2 * ‖(E *ᵥ v) z‖ ^ 2 :=
          sum_le_sum fun z hz ↦ by
            rw [hEn, mul_pow, ← mul_assoc, ← mul_pow, ← Real.exp_add]
            have h1 : 1 ≤ Real.exp (-τ + ψ z.1.1) := Real.one_le_exp (by linarith [hT z hz])
            exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h1)
      _ ≤ ∑ z, Real.exp (-τ) ^ 2 * ‖(E *ᵥ v) z‖ ^ 2 :=
          sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
  -- the source
  have hS0 : 0 ≤ S := le_trans (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (hS x)
  have hcard₁ : ∀ x₀ : Fin (n + 1) → ZMod (ℓ * J),
      #({x' | β x' = β x₀} : Finset _) = ℓ ^ (n + 1) := fun x₀ ↦ by
    obtain ⟨k₀, hinj, hk⟩ := hβ x₀
    rw [hk, card_photonCube p hinj]
  set src : Finset (((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) × s) :=
    {z | β z.1.1 = e} with hsrcdef
  have hsrc : (#src : ℝ) ≤ (ℓ : ℝ) ^ (n + 1) * O * sS := by
    rw [hsrcdef, card_filter_chamber_fst_fst (fun x ↦ β x = e)]
    push_cast
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hO) hsS
    by_cases he : ∃ x₀, β x₀ = e
    · obtain ⟨x₀, rfl⟩ := he
      exact_mod_cast (hcard₁ x₀).le
    · have h0 : ({x | β x = e} : Finset (Fin (n + 1) → ZMod (ℓ * J))) = ∅ := by
        ext x'
        simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun h ↦ he ⟨x', h⟩
      rw [h0, card_empty, Nat.cast_zero]
      positivity
  have hfz : ∀ z, ‖(E *ᵥ f) z‖ ^ 2 ≤ S ^ 2 := fun z ↦ by
    rw [hEn]
    exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (hS z) 2
  have hfsum : ∑ z, ‖(E *ᵥ f) z‖ ^ 2 ≤ (ℓ : ℝ) ^ (n + 1) * O * sS * S ^ 2 := by
    have h1 : ∑ z, ‖(E *ᵥ f) z‖ ^ 2 = ∑ z ∈ src, ‖(E *ᵥ f) z‖ ^ 2 := by
      refine (sum_subset (subset_univ _) fun z _ hz ↦ ?_).symm
      have hz' : β z.1.1 ≠ e := by simpa [hsrcdef] using hz
      rw [hEn, hf z hz', norm_zero, mul_zero]
      norm_num
    have h2 : ∑ z ∈ src, ‖(E *ᵥ f) z‖ ^ 2 ≤ ∑ _z ∈ src, S ^ 2 := sum_le_sum fun z _ ↦ hfz z
    rw [h1]
    refine h2.trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hsrc (sq_nonneg _)
  have hWS : W ≤ 2 * (ℓ * K) * (√((ℓ : ℝ) ^ (n + 1) * O * sS) * (S / ℓ)) := by
    calc W ≤ K * √(∑ z, ‖(E *ᵥ f) z‖ ^ 2) := hW
      _ ≤ K * (√((ℓ : ℝ) ^ (n + 1) * O * sS) * S) := by
          gcongr
          exact (Real.sqrt_le_sqrt hfsum).trans_eq (by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hS0])
      _ ≤ 2 * (ℓ * K) * (√((ℓ : ℝ) ^ (n + 1) * O * sS) * (S / ℓ)) := by
          field_simp
          nlinarith [mul_nonneg hK.le (mul_nonneg (Real.sqrt_nonneg
            ((ℓ : ℝ) ^ (n + 1) * O * sS)) hS0)]
  have hE0 : 0 < Real.exp (-ψ x.1.1) := Real.exp_pos _
  by_cases hsmall : ℓ < 32
  · have hpow : (ℓ : ℝ) ^ (n + 1) ≤ 32 ^ (n + 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hsmall.le) _
    calc ‖v x‖ ≤ Real.exp (-ψ x.1.1) * W := hvpt x
      _ ≤ Real.exp (-ψ x.1.1) *
          (2 * (ℓ * K) * (√((ℓ : ℝ) ^ (n + 1) * O * sS) * (S / ℓ))) :=
            mul_le_mul_of_nonneg_left hWS hE0.le
      _ ≤ Real.exp (-ψ x.1.1) *
          (2 * (ℓ * K) * (√(32 ^ (n + 1) * O * sS) * (S / ℓ))) := by gcongr
      _ = CA * Real.exp (-ψ x.1.1) * S := by dsimp [CA]; field_simp
      _ ≤ (CA + CB) * Real.exp (-ψ x.1.1) * S := by gcongr; linarith
  have hℓ32 : 32 ≤ ℓ := by omega
  let r : ℕ := ℓ / 4
  have hr8 : 8 ≤ r := by dsimp [r]; omega
  have hr2 : 2 * (r + 2) < ℓ := by dsimp [r]; omega
  have hrR : ((r + 2 : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast (by dsimp [r]; omega : r + 2 ≤ ℓ)
  have hrℓ : (r : ℝ) ≤ ℓ := by exact_mod_cast (by dsimp [r]; omega : r ≤ ℓ)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr4 : (r : ℝ) ≤ 1 * ℓ / 4 := by
    rw [one_mul, le_div_iff₀ (by norm_num)]
    exact_mod_cast (by dsimp [r]; omega : r * 4 ≤ ℓ)
  have hℓ8 : (ℓ : ℝ) ≤ 8 * r := by exact_mod_cast (by dsimp [r]; omega : ℓ ≤ 8 * r)
  have hNℓ : ℓ ≤ ℓ * J := Nat.le_mul_of_pos_right ℓ (Nat.pos_of_neZero J)
  let c₀ : Fin (n + 1) → ℤ := fun i ↦ ((x.1.1 i).val : ℤ)
  have hc₀ : p c₀ = x.1.1 := by
    rw [apply_eq_intCast_of_single hp]
    funext i
    simp [c₀]
  have hψz : ∀ (z : Fin (n + 1) → ℤ) (R : ℝ), ‖z - c₀‖ ≤ R → R ≤ ℓ →
      ψ x.1.1 - (n + 1) ≤ ψ (p z) := by
    intro z R hz hRℓ
    have h1 : p z = x.1.1 + p (z - c₀) := by rw [map_sub, hc₀]; abel
    have h2 : ∑ μ, |(((z - c₀) μ : ℤ) : ℝ)| ≤ (n + 1) * R := by
      calc ∑ μ, |(((z - c₀) μ : ℤ) : ℝ)| ≤ ∑ _μ : Fin (n + 1), R := sum_le_sum fun μ _ ↦ by
            have := norm_le_pi_norm (z - c₀) μ
            rw [Int.norm_eq_abs] at this
            exact this.trans hz
        _ = (n + 1) * R := by simp
    have h3 := hLip x.1.1 (z - c₀)
    rw [← h1] at h3
    have hR0 : 0 ≤ R := (norm_nonneg _).trans hz
    have h4 : δ * ∑ μ, |(((z - c₀) μ : ℤ) : ℝ)| ≤ n + 1 := by
      calc δ * ∑ μ, |(((z - c₀) μ : ℤ) : ℝ)| ≤ δ * ((n + 1) * ℓ) :=
            mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hRℓ
              (by positivity))) hδ0
        _ = a * (n + 1) := by rw [← hδℓ]; ring
        _ ≤ n + 1 := mul_le_of_le_one_left (by positivity) ha1
    have := (abs_le.1 h3).1
    linarith
  have hOpos : 0 < O := Nat.cast_pos.2 Fintype.card_pos
  set N₁ : ℝ := (ℓ : ℝ) ^ (n + 1) * O with hN₁def
  have hN₁ : 0 < N₁ := by positivity
  have hcard : ∀ t : Fin (n + 1) → ZMod (ℓ * J),
      (#({v' : (Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1)) | β v'.1 = β t} :
        Finset _) : ℝ) = N₁ := fun t ↦ by
    rw [card_filter_chamber_fst (fun x' ↦ β x' = β t), Nat.cast_mul, hcard₁ t]
    push_cast
    rfl
  let Ex := Real.exp (-ψ x.1.1)
  have hEx : 0 < Ex := Real.exp_pos _
  let H := Real.exp (n + 1) * Ex * (S / ℓ) + 4 * (|bu| / ℓ) * √(N₁⁻¹) *
    (Real.exp (2 * (n + 1)) * Ex * W)
  have hH : ∀ y : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s,
      ‖y.1.1 - c₀‖ < r → ‖(D *ᵥ v) ((p y.1.1, y.1.2), y.2)‖ ≤ H := by
    intro y hy
    let t : ((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) × s :=
      ((p y.1.1, y.1.2), y.2)
    have hψt : ψ x.1.1 - (n + 1) ≤ ψ t.1.1 := hψz y.1.1 r hy.le hrℓ
    have hft : ‖f t‖ ≤ Real.exp (n + 1) * Ex * S := by
      calc ‖f t‖ = Real.exp (-ψ t.1.1) * (Real.exp (ψ t.1.1) * ‖f t‖) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-ψ t.1.1) * S := mul_le_mul_of_nonneg_left (hS t) (Real.exp_pos _).le
        _ ≤ Real.exp (n + 1 + -ψ x.1.1) * S :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hS0
        _ = Real.exp (n + 1) * Ex * S := by rw [Real.exp_add]
    have hP : ‖(P *ᵥ v) t‖ ≤ √(N₁⁻¹) * (Real.exp (2 * (n + 1)) * Ex * W) := by
      refine (norm_blockMean_mulVec_apply_le (s := s)
        (V := (Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1)))
        (B := Fin (n + 1) → ZMod J) (fun z ↦ β z.1) φ v t).trans ?_
      rw [hcard t.1.1]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have hweight : ∀ z ∈ ({z | β z.1.1 = β t.1.1} :
          Finset (((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) × s)),
          ψ x.1.1 - 2 * (n + 1) ≤ ψ z.1.1 := by
        intro z hz
        simp only [mem_filter, mem_univ, true_and] at hz
        have h1 := (abs_le.1 (hblock _ _ hz)).1
        have h2 : a * (n + 1) ≤ n + 1 := mul_le_of_le_one_left (by positivity) ha1
        linarith
      have hlocal := hWset _ _ hweight
      calc _ ≤ Real.exp (-(ψ x.1.1 - 2 * (n + 1))) * W := hlocal
        _ = Real.exp (2 * (n + 1)) * Ex * W := by
          dsimp only [Ex]
          rw [← Real.exp_add]
          ring_nf
    rw [hDv, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have hres : ‖(f - (b : ℂ) • (P *ᵥ v)) t‖ ≤ ‖f t‖ + |bu| * ‖(P *ᵥ v) t‖ := by
      refine (norm_sub_le _ _).trans ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
    calc (ℓ : ℝ)⁻¹ * ‖(f - (b : ℂ) • (P *ᵥ v)) t‖
        ≤ (ℓ : ℝ)⁻¹ * (Real.exp (n + 1) * Ex * S +
          |bu| * (√(N₁⁻¹) * (Real.exp (2 * (n + 1)) * Ex * W))) := by
            gcongr
            exact hres.trans (add_le_add hft (mul_le_mul_of_nonneg_left hP (abs_nonneg _)))
      _ ≤ H := by
          dsimp [H]
          rw [div_eq_mul_inv, div_eq_mul_inv]
          have hnonneg : 0 ≤ (ℓ : ℝ)⁻¹ * |bu| * √(N₁⁻¹) *
              (Real.exp (2 * (n + 1)) * Ex * W) := by positivity
          nlinarith only [hnonneg]
  have hbox : √(∑ z ∈ chamberBox s c₀ (r + 2), ‖v ((p z.1.1, z.1.2), z.2)‖ ^ 2) ≤
      Real.exp (n + 1) * Ex * W := by
    set lift : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s →
        ((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) × s :=
      fun z ↦ ((p z.1.1, z.1.2), z.2) with hliftdef
    have hinj : Set.InjOn lift (chamberBox s c₀ (r + 2)) := by
      intro z hz z' hz' hzz
      simp only [hliftdef, Prod.mk.injEq] at hzz
      obtain ⟨⟨h1, h2⟩, h3⟩ := hzz
      have hb1 := mem_chamberBox.1 hz
      have hb2 := mem_chamberBox.1 hz'
      have hzz1 : z.1.1 = z'.1.1 := by
        funext i
        have hi : ((z.1.1 i : ℤ) : ZMod (ℓ * J)) = ((z'.1.1 i : ℤ) : ZMod (ℓ * J)) := by
          have := congrFun h1 i
          rwa [apply_eq_intCast_of_single hp, apply_eq_intCast_of_single hp] at this
        have hdvd : ((ℓ * J : ℕ) : ℤ) ∣ z.1.1 i - z'.1.1 i :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ (ℓ * J)).1 (by push_cast; rw [hi, sub_self])
        have a1 := norm_le_pi_norm (z.1.1 - c₀) i
        have a2 := norm_le_pi_norm (z'.1.1 - c₀) i
        rw [Int.norm_eq_abs] at a1 a2
        have b1 : |(z.1.1 - c₀) i| ≤ ((r + 2 : ℕ) : ℤ) := by
          exact_mod_cast a1.trans hb1
        have b2 : |(z'.1.1 - c₀) i| ≤ ((r + 2 : ℕ) : ℤ) := by
          exact_mod_cast a2.trans hb2
        simp only [Pi.sub_apply] at b1 b2
        have habs : |z.1.1 i - z'.1.1 i| < (ℓ * J : ℕ) := by
          rw [abs_lt]
          obtain ⟨b1l, b1u⟩ := abs_le.1 b1
          obtain ⟨b2l, b2u⟩ := abs_le.1 b2
          push_cast at b1l b1u b2l b2u
          constructor <;> omega
        exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hdvd habs)
      exact Prod.ext (Prod.ext hzz1 h2) h3
    have hsum : ∑ z ∈ chamberBox s c₀ (r + 2), ‖v ((p z.1.1, z.1.2), z.2)‖ ^ 2 =
        ∑ z' ∈ (chamberBox s c₀ (r + 2)).image lift, ‖v z'‖ ^ 2 :=
      (sum_image (f := fun z' ↦ ‖v z'‖ ^ 2) hinj).symm
    rw [hsum]
    refine (hWset _ (ψ x.1.1 - (n + 1)) fun z' hz' ↦ ?_).trans (le_of_eq ?_)
    · obtain ⟨z, hz, rfl⟩ := mem_image.1 hz'
      exact hψz z.1.1 _ (mem_chamberBox.1 hz) hrR
    · rw [show Ex = _ from rfl, ← Real.exp_add]
      ring_nf
  obtain ⟨hHb, hBb⟩ := cover_bound_arith hℓ hOpos (abs_nonneg bu) hEx.le
    (Real.exp_pos _).le (Real.exp_pos _).le (rfl : H = _) hWS hbox
  have hI := hint p (fun ν ↦ θ ν / ℓ) (μ / ℓ) (div_nonneg hμ hℓ.le)
    ((div_le_one hℓ).mpr (hμ1.trans hℓ1)) c₀ r hr8 v H hH ((c₀, x.1.2), x.2)
    (by simp only [sub_self, norm_zero]; positivity)
  simp only [hc₀] at hI
  have hsum := mul_add_rpow_neg_mul_le (n := n) hrpos hℓ.le hr4 hℓ8 hKH hKB
    hEx.le (div_nonneg hS0 hℓ.le) hHb hBb
  calc ‖v x‖ ≤ Cint * (r * H + (r : ℝ) ^ (-((n : ℝ) + 1) / 2) *
        √(∑ z ∈ chamberBox s c₀ (r + 2), ‖v ((p z.1.1, z.1.2), z.2)‖ ^ 2)) := hI
    _ ≤ Cint * ((1 / 4 * KH + 8 ^ (((n : ℝ) + 1) / 2) * KB) * ℓ * Ex * (S / ℓ)) :=
        mul_le_mul_of_nonneg_left hsum hCint
    _ = CB * Ex * S := by dsimp [CB]; field_simp
    _ ≤ (CA + CB) * Ex * S := by gcongr; linarith

/-- The exponentially weighted row norm of the physical inverse is bounded independently of
both torus sizes and of the constant connection, including arbitrary holonomy. -/
theorem exists_weightedRowNorm_blockTorusOperator_inv_le
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hn : 1 ≤ n) (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {bl bu : ℝ} (hbl : 0 < bl) :
    ∃ a > 0, ∃ C ≥ 0, ∀ (ℓ J : ℕ) [NeZero ℓ] [NeZero J]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (θ : Fin (n + 1) → ℝ) (μ b : ℝ), 0 ≤ μ → μ ≤ 1 → bl ≤ b → b ≤ bu →
      (weightedRowNorm (expWeight (a / ℓ)
        (fun x y : ((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 y.1.1)) (blockTorusOperator p γ w ρ μ b θ)⁻¹ : ℝ) ≤ C := by
  obtain ⟨a₀, ha₀, K, hK, hsup⟩ :=
    exists_norm_blockTorusOperator_inv_mulVec_le (bu := bu) hn hγ hγγ hw hρ hw0 hbl
  refine ⟨min a₀ 1 / 2, by positivity,
    K * Real.exp (2 * (n + 1)) * (8 / min a₀ 1) ^ (n + 1), by positivity, ?_⟩
  intro ℓ J _ _ p hp θ μ b hμ hμ1 hb hb'
  have h := weightedRowNorm_le_of_norm_mulVec_le hp 1 ℓ
    (exists_photonCube_torusBlockIndex hp) (fun x ↦ x.1.1)
    (blockTorusOperator p γ w ρ μ b θ)⁻¹ ha₀ hK (by
      simpa only [Nat.cast_one, one_mul] using hsup ℓ J p hp θ μ b hμ hμ1 hb hb')
  simpa only [Nat.cast_one, mul_one] using h

/-- Summing the block decay gives a uniform weighted block-majorant bound for the physical
inverse. This is the norm used to perturb the connection in a complex disc. -/
theorem exists_blockMajorantNorm_blockTorusOperator_inv_le
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hn : 1 ≤ n) (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {bl bu : ℝ} (hbl : 0 < bl) :
    ∃ a > 0, ∃ K ≥ 1, ∀ (ℓ J : ℕ) [NeZero ℓ] [NeZero J]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod (ℓ * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (θ : Fin (n + 1) → ℝ) (μ b : ℝ), 0 ≤ μ → μ ≤ 1 → bl ≤ b → b ≤ bu →
      (blockMajorantNorm (expWeight a torusDist)
        (fun x : ((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) × s ↦
          torusBlockIndex ℓ J x.1.1) (fun x ↦ torusBlockIndex ℓ J x.1.1)
        (blockTorusOperator p γ w ρ μ b θ)⁻¹ : ℝ) ≤ K := by
  obtain ⟨a, ha, C, hC, hrow⟩ :=
    exists_weightedRowNorm_blockTorusOperator_inv_le (bu := bu) hn hγ hγγ hw hρ hw0 hbl
  let K := C * Real.exp (a * (n + 1)) * (2 / (1 - Real.exp (-(a / 2)))) ^ (n + 1)
  refine ⟨a / 2, by positivity, max 1 K, le_max_left _ _, ?_⟩
  intro ℓ J _ _ p hp θ μ b hμ hμ1 hb hb'
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast NeZero.pos ℓ
  have hN := hrow ℓ J p hp θ μ b hμ hμ1 hb hb'
  have hdecay (y y') := blockMajorant_le_of_weightedRowNorm_expWeight_le
    (p := fun x : ((Fin (n + 1) → ZMod (ℓ * J)) × SignedPerm (Fin (n + 1))) × s ↦
      torusBlockIndex ℓ J x.1.1) (q := fun x ↦ torusBlockIndex ℓ J x.1.1)
    (div_nonneg ha.le hℓ.le) (ℓ := (ℓ : ℝ)) (D := (n + 1) * (ℓ - 1)) (dY := torusDist)
    (fun x x' ↦ by simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
      Abelian.mul_torusDist_torusBlockIndex_le x.1.1 x'.1.1) hN y y'
  have hα : a / ℓ * ℓ = a := div_mul_cancel₀ _ hℓ.ne'
  have hexp : Real.exp (a / ℓ * ((n + 1) * (ℓ - 1))) ≤ Real.exp (a * (n + 1)) := by
    apply Real.exp_le_exp.mpr
    have heq : a / ℓ * ((n + 1) * (ℓ - 1)) = a * (n + 1) - a * (n + 1) / ℓ := by
      field_simp
    rw [heq]
    exact sub_le_self _ (by positivity)
  simp only [hα] at hdecay
  have hnorm := blockMajorantNorm_expWeight_torusDist_le
    (b := a / 2) (by linarith : a / 2 < a)
    (by positivity : 0 ≤ C * Real.exp (a * (n + 1)))
    (fun y y' ↦ (hdecay y y').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp hC) (Real.exp_nonneg _)))
  have hhalf : a - a / 2 = a / 2 := by ring
  simp only [hhalf, Fintype.card_fin] at hnorm
  exact hnorm.trans (le_max_right 1 K)

end AffineSignedPerm
