/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwistStrip
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionScaling
public import GibbsMeasure.Model.ChamberDirac.TerminalDisc
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockSchurTest
public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLocalGaugeLinear
public import GibbsMeasure.Model.LatticeGauge.FaceExtension
public import GibbsMeasure.Model.ChamberDirac.Symbol
public import GibbsMeasure.Model.ChamberDirac.FreeCoercivity
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli

/-!
# The derivative of the coarse twisted operator on the complex strip

QED3.tex 31a47c5, proof of `prop:term-block-twist` (L14757–14761), the input
`‖∂_{θ_ν} D_k(c_θ)‖_op ≤ 2C_K'/ℓ` at `C_K' = 1328 𝒮²`, `𝒮 = C^F (24/γ^F)³` (L17440, L17678), and
the general estimates it is assembled from:

* `Matrix.l2_opNorm_le_sqrt_mul_blockMajorantNorm`: for blocks of at most `c` rows,
  `‖O‖_op ≤ √c ‖O‖_w` for weights at least one (Schur: rows `‖O‖_w`, columns `c ‖O‖_w`); at
  `c = 4` and `w = 1` this is the operator clause `‖O‖_op ≤ 2‖O‖_0` of
  (eq:interacting-matrix-norms) (L17374–17380; the trace-norm clause is not stated here).
* `LatticeGauge.sum_exp_neg_mul_torusSupDist_le` (the lattice sum, L17443–17447):
  `∑_{y'} e^{-γ d(y, y')} ≤ (12/γ)³` on every torus `(ℤ/M)³` with the periodic sup distance, for
  `0 < γ ≤ 6` (in `d` dimensions `(4d/γ)^d` for `γ ≤ 2d`).
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac
open scoped NNReal

/-! ### The operator clause of (eq:interacting-matrix-norms) -/

namespace Matrix

variable {Y m n 𝕜 : Type*} [Fintype Y] [DecidableEq Y] [Fintype m] [Fintype n] [RCLike 𝕜]
  [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- **The `ℓ²` operator norm is at most `√c` times the block majorant norm** when every row block
has at most `c` rows and the weights are at least one: the rows of `O` sum to at most `‖O‖_w`
(`sum_norm_le_blockMajorantNorm`), its columns to at most `c ‖O‖_w` (each entry of a block is at
most the block majorant), and the Schur test gives `‖O‖ ≤ √(‖O‖_w · c ‖O‖_w)`. For coarse spinors
with four components ([TP1] (interacting-matrix-norms), QED3.tex 31a47c5 L17374–17380, the
operator clause) this is `‖O‖_op ≤ 2 ‖O‖_0`. -/
theorem l2_opNorm_le_sqrt_mul_blockMajorantNorm {w : Y → Y → ℝ≥0} (hw : ∀ y y', 1 ≤ w y y')
    {p : m → Y} {q : n → Y} {c : ℕ} (hp : ∀ y, #{a | p a = y} ≤ c) (O : Matrix m n 𝕜) :
    ‖O‖ ≤ √c * (blockMajorantNorm w p q O : ℝ) := by
  set N : ℝ := (blockMajorantNorm w p q O : ℝ) with hN
  have hN0 : 0 ≤ N := NNReal.coe_nonneg _
  have hrow : ∀ a, ∑ b, ‖O a b‖ ≤ N := fun a ↦ sum_norm_le_blockMajorantNorm hw O a
  have hcol : ∀ b, ∑ a, ‖O a b‖ ≤ c * N := fun b ↦ by
    have hent : ∀ a, ‖O a b‖ ≤ blockMajorant p q O (p a) (q b) := fun a ↦
      (single_le_sum (f := fun b' ↦ ‖O a b'‖) (s := univ.filter fun b' ↦ q b' = q b)
        (fun _ _ ↦ norm_nonneg _) (mem_filter.2 ⟨mem_univ b, rfl⟩)).trans
        (sum_norm_le_blockMajorant p q O (a := a) rfl (q b))
    calc ∑ a, ‖O a b‖
        = ∑ y, ∑ a ∈ univ.filter (fun a ↦ p a = y), ‖O a b‖ :=
          (sum_fiberwise_of_maps_to (fun a _ ↦ mem_univ (p a)) _).symm
      _ ≤ ∑ y, (c : ℝ) * blockMajorant p q O y (q b) := sum_le_sum fun y _ ↦ by
          calc ∑ a ∈ univ.filter (fun a ↦ p a = y), ‖O a b‖
              ≤ ∑ a ∈ univ.filter (fun a ↦ p a = y), blockMajorant p q O y (q b) :=
                sum_le_sum fun a ha ↦ by
                  rw [← (mem_filter.1 ha).2]
                  exact hent a
            _ = #{a | p a = y} * blockMajorant p q O y (q b) := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ c * blockMajorant p q O y (q b) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hp y)
                  (blockMajorant_nonneg _ _ _ _ _)
      _ = c * ∑ y, blockMajorant p q O y (q b) := by rw [mul_sum]
      _ ≤ c * N := mul_le_mul_of_nonneg_left
          (sum_blockMajorant_le_blockMajorantNorm' hw O (q b)) (Nat.cast_nonneg _)
  refine (l2_opNorm_le_sqrt_mul_of_row_col_sum_le hN0 (by positivity) hrow hcol).trans
    (le_of_eq ?_)
  rw [show N * (c * N) = c * N ^ 2 by ring, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq hN0]

end Matrix

/-! ### The lattice sum -/

namespace LatticeGauge

/-- `(1 + e^{-a}) / (1 - e^{-a}) ≤ 4 / a` for `0 < a ≤ 2` (from `≤ 1 + 2/a`). -/
theorem one_add_exp_neg_div_one_sub_exp_neg_le_four_div {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) :
    (1 + Real.exp (-a)) / (1 - Real.exp (-a)) ≤ 4 / a := by
  refine (Abelian.one_add_exp_neg_div_one_sub_exp_neg_le ha).trans ?_
  have h : 1 ≤ 2 / a := by rw [le_div_iff₀ ha]; linarith
  linarith [show 4 / a = 2 / a + 2 / a by ring]

/-- **The lattice sum** (QED3.tex 31a47c5 L17443–17447, in `d` dimensions): on every torus
`(ℤ/M)^d`, `∑_{y'} e^{-γ d(y, y')} ≤ (4d/γ)^d` for `0 < γ ≤ 2d`, `d` the periodic sup distance:
`e^{-γ|z|_∞} ≤ e^{-γ|z|_1/d}` and the one-dimensional sum `(1 + e^{-a})/(1 - e^{-a}) ≤ 4/a` at
`a = γ/d ≤ 2`. -/
theorem sum_exp_neg_mul_torusSupDist_le_pow {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : ℕ} [NeZero M] (x : ι → ZMod M) {γ : ℝ} (hγ : 0 < γ)
    (hγd : γ ≤ 2 * Fintype.card ι) :
    ∑ y, Real.exp (-(γ * (ZMod.torusSupDist x y : ℝ))) ≤
      (4 * Fintype.card ι / γ) ^ Fintype.card ι := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set a : ℝ := γ / Fintype.card ι with ha
  have ha0 : 0 < a := div_pos hγ hd
  have ha2 : a ≤ 2 := by rw [ha, div_le_iff₀ hd]; linarith
  have hle : ∀ y, Real.exp (-(γ * (ZMod.torusSupDist x y : ℝ))) ≤
      Real.exp (-(a * torusDist x y)) := fun y ↦ by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have hsum : torusDist x y ≤ Fintype.card ι * (ZMod.torusSupDist x y : ℝ) := by
      calc torusDist x y = ∑ ν, ((x ν - y ν).valMinAbs.natAbs : ℝ) := rfl
        _ ≤ ∑ _ν : ι, (ZMod.torusSupDist x y : ℝ) := sum_le_sum fun ν _ ↦ by
            exact_mod_cast ZMod.natAbs_valMinAbs_le_torusSupDist x y ν
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    calc a * torusDist x y ≤ a * (Fintype.card ι * (ZMod.torusSupDist x y : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum ha0.le
      _ = γ * (ZMod.torusSupDist x y : ℝ) := by rw [ha]; field_simp
  have h1 := sum_exp_neg_mul_torusDist_le_one_add_div x ha0
  have hq0 : 0 ≤ (1 + Real.exp (-a)) / (1 - Real.exp (-a)) := by
    have : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    exact div_nonneg (by positivity) (by linarith)
  calc ∑ y, Real.exp (-(γ * (ZMod.torusSupDist x y : ℝ)))
      ≤ ∑ y, Real.exp (-(a * torusDist x y)) := sum_le_sum fun y _ ↦ hle y
    _ ≤ ((1 + Real.exp (-a)) / (1 - Real.exp (-a))) ^ Fintype.card ι := h1
    _ ≤ (4 / a) ^ Fintype.card ι :=
        pow_le_pow_left₀ hq0 (one_add_exp_neg_div_one_sub_exp_neg_le_four_div ha0 ha2) _
    _ = (4 * Fintype.card ι / γ) ^ Fintype.card ι := by
        rw [ha]
        congr 1
        field_simp

/-- **The lattice sum** `∑_{y'} e^{-γ d(y, y')} ≤ (12/γ)³`, `0 < γ ≤ 6` (QED3.tex 31a47c5
L17443–17447): on every torus `(ℤ/M)³` with the periodic sup distance. -/
theorem sum_exp_neg_mul_torusSupDist_le {M : ℕ} [NeZero M] (x : Fin 3 → ZMod M) {γ : ℝ}
    (hγ : 0 < γ) (hγ6 : γ ≤ 6) :
    ∑ y, Real.exp (-(γ * (ZMod.torusSupDist x y : ℝ))) ≤ (12 / γ) ^ 3 := by
  have h := sum_exp_neg_mul_torusSupDist_le_pow x hγ
    (by simp only [Fintype.card_fin, Nat.cast_ofNat]; linarith)
  simp only [Fintype.card_fin] at h
  refine h.trans (le_of_eq ?_)
  norm_num

end LatticeGauge

/-! ### The physical coarse operator along an exponential curve -/

namespace AffineSignedPerm

section Curve

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ)

omit [Fintype X] [Fintype s] in
/-- The chamber Dirac derivative is linear in the charge direction. -/
theorem chamberDiracDerivC_smul (z c : CubicalCell X (Fin (n + 1)) 1 → ℂ) (κ : ℂ) :
    chamberDiracDerivC p γ w ρ z (κ • c) = κ • chamberDiracDerivC p γ w ρ z c := by
  simp only [chamberDiracDerivC, bondChargeC_smul, smul_neg, Finset.smul_sum,
    smul_hoppingMatrix, smul_smul]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
  congr 1
  funext x
  rw [mul_left_comm]

omit [Fintype X] [Fintype s] in
/-- **The physical fine operator is the mesh-scaled chamber operator**:
`η⁻¹ 𝒟_{ρ/2 ∑ w + η μ}(z) = η⁻¹ ∑ᵢ Δᵢ(z) + μ` for balanced weights and `η ≠ 0`. -/
theorem smul_chamberDiracC_eq_add (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) {η : ℝ}
    (hη : η ≠ 0) (μ : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    ((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ) z =
      (η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1 := by
  rw [chamberDiracC_eq_sum_bondDifferenceC_add_mass p γ w ρ (η * μ) z hw, smul_add, smul_smul,
    Complex.ofReal_mul, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hη)]

variable {B : Type*} [DecidableEq B] [Fintype B] (β : X → B) (η b μ : ℝ)

/-- The physical blocked operator in the chamber-operator form. -/
theorem blockedOperatorC_eq_terminalFineMaps (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hη : η ≠ 0) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) :
    blockedOperatorC p γ w ρ β η b μ z ψ =
      terminalFineMaps (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ) z)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1)) b := by
  rw [blockedOperatorC, smul_chamberDiracC_eq_add p γ w ρ hw hη μ z]

/-- The physical coarse operator in the chamber-operator form. -/
theorem coarseOperatorC_eq_terminalCoarseMaps (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hη : η ≠ 0) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) :
    coarseOperatorC p γ w ρ β η b μ z ψ =
      terminalCoarseMaps (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ) z)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1)) b := by
  rw [coarseOperatorC, smul_chamberDiracC_eq_add p γ w ρ hw hη μ z]

/-- **[TP1] (interacting-enlarged-derivative) for the physical coarse operator** (QED3.tex
31a47c5 L17703–17716, the weighted clause, every unit block in `P_B`): along the curve
`u ↦ (z e^{u c}, ψ e^{u d})` of link fields and site phases, if at `t` the photon charges have
`|c| ≤ ε_c ≤ η ε` (so the mesh-scaled Dirac derivative `η⁻¹ ∂𝒟` has charges at most `ε`), the
charged bond phases `|z e^{tc}| ≤ θ`, photon hop rows `≤ h` with `θ h ≤ 8`, phases
`|ψ e^{td}|^{±1} ≤ e^{3𝔦/2}` with `𝔦 ≤ 1/4`, `|d| ≤ (3/2) ε`, `0 ≤ b ≤ 1`, and the physical
blocked operator is invertible with `‖F⁻¹‖_w ≤ 2𝒮`, `𝒮 ≥ 1`, then the physical coarse operator
`D_k = coarseOperatorC` has a derivative `D'` at `t` with `‖D'‖_w ≤ 1328 𝒮² ε = C_K' ε`. Unlike
`ChamberDirac.blockMajorantNorm_deriv_terminalCoarseMaps_chamberDiracC_le` this keeps the mesh
factor `η⁻¹` of the fine operator out of the hop rows, so `θ h ≤ 8` is the unit-lattice
condition. -/
theorem exists_hasDerivAt_coarseOperatorC_and_blockMajorantNorm_le
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hη : 0 < η) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {nbr : B → B → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β (chamberNeighbor p x (Fin.last (n + 1))).1 = β x.1 ∨
        nbr (β x.1) (β (chamberNeighbor p x (Fin.last (n + 1))).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : B → B → ℝ≥0} (hwd : ∀ y, ω y y ≤ 1) (hwm : ∀ i j k, ω i k ≤ ω i j * ω j k)
    (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1)
    {z c : CubicalCell X (Fin (n + 1)) 1 → ℂ} {ε εc θ h 𝔦 : ℝ}
    (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hθh : θ * h ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ εc) (hεc : εc ≤ η * ε)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (ψ : X → ℂˣ) {U : ℂ → X → ℂˣ} (d : X → ℂ) (hU : ∀ r x, (U r x : ℂ) = Complex.exp (r * d x))
    (hd : ∀ x, ‖d x‖ ≤ 3 / 2 * ε) (t : ℂ)
    (hz : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p (fun l ↦ z l * Complex.exp (t * c l)) x (Fin.last (n + 1))‖ ≤ θ)
    (hψ : ∀ x, ‖((ψ * U t) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ x, ‖((((ψ * U t) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2)) {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮)
    (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (t * c l))
      (ψ * U t)).det)
    (hS : (blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a ↦ β a.1.1) (blockedOperatorC p γ w ρ β η b μ
        (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U t))⁻¹ : ℝ) ≤ 2 * 𝒮) :
    ∃ D' : Matrix (B × s) (B × s) ℂ, HasDerivAt (fun u ↦ coarseOperatorC p γ w ρ β η b μ
        (fun l ↦ z l * Complex.exp (u * c l)) (ψ * U u)) D' t ∧
      (blockMajorantNorm ω Prod.fst Prod.fst D' : ℝ) ≤ 1328 * 𝒮 ^ 2 * ε := by
  set M : ℝ := ρ / 2 * ∑ i, w i + η * μ with hM
  set ψ' : X × SignedPerm (Fin (n + 1)) → ℂˣ := fun v ↦ ψ v.1 with hψ'def
  set U' : ℂ → X × SignedPerm (Fin (n + 1)) → ℂˣ := fun r v ↦ U r v.1 with hU'def
  set β' : X × SignedPerm (Fin (n + 1)) → B := fun v ↦ β v.1 with hβ'
  have hU' : ∀ r v, (U' r v : ℂ) = Complex.exp (r * d v.1) := fun r v ↦ hU r v.1
  have hR : HasDerivAt
      (fun u ↦ ((η : ℂ)⁻¹) • chamberDiracC p γ w ρ M (fun l ↦ z l * Complex.exp (u * c l)))
      (((η : ℂ)⁻¹) • chamberDiracDerivC p γ w ρ (fun l ↦ z l * Complex.exp (t * c l)) c) t := by
    open scoped Matrix.Norms.Elementwise in
    exact (hasDerivAt_chamberDiracC_mul_exp p γ w ρ M z c t).const_smul ((η : ℂ)⁻¹)
  have hQ := hasDerivAt_blockAverageUnits_mul_exp (s := s) β' ψ' (fun v ↦ d v.1) hU' t
  have hQ' := hasDerivAt_blockLiftUnits_mul_exp (s := s) β' ψ' (fun v ↦ d v.1) hU' t
  have hFt : IsUnit (terminalFineMaps
      (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ M (fun l ↦ z l * Complex.exp (t * c l)))
      (blockAverageUnits (s := s) β' (ψ' * U' t)) (blockLiftUnits (s := s) β' (ψ' * U' t))
      b).det := by
    have e := blockedOperatorC_eq_terminalFineMaps p γ w ρ β η b μ hw hη.ne'
      (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U t)
    rw [e] at hF
    exact hF
  have hder := hasDerivAt_terminalCoarseMaps (b := b) hR hQ hQ' hFt
  have hfun : ∀ u : ℂ, coarseOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (u * c l))
      (ψ * U u) = terminalCoarseMaps
        (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ M (fun l ↦ z l * Complex.exp (u * c l)))
        (blockAverageUnits (s := s) β' (ψ' * U' u)) (blockLiftUnits (s := s) β' (ψ' * U' u))
        b := fun u ↦
    coarseOperatorC_eq_terminalCoarseMaps p γ w ρ β η b μ hw hη.ne' _ _
  refine ⟨terminalCoarseMapsDeriv b
    (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ M (fun l ↦ z l * Complex.exp (t * c l)))
    (blockAverageUnits (s := s) β' (ψ' * U' t)) (blockLiftUnits (s := s) β' (ψ' * U' t))
    (((η : ℂ)⁻¹) • chamberDiracDerivC p γ w ρ (fun l ↦ z l * Complex.exp (t * c l)) c)
    (blockAverageUnits (s := s) β' (ψ' * U' t) *
      diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1)
    (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) *
      blockLiftUnits (s := s) β' (ψ' * U' t))), ?_, ?_⟩
  · open scoped Matrix.Norms.Elementwise in
    exact hder.congr_of_eventuallyEq (Filter.Eventually.of_forall hfun)
  have h32 := ChamberDirac.exp_three_mul_div_two_le h𝔦
  have hψ32 : ∀ v, ‖((ψ' * U' t) v : ℂ)‖ ≤ 3 / 2 := fun v ↦ (hψ v.1).trans h32
  have hψ32' : ∀ v, ‖((((ψ' * U' t) v)⁻¹ : ℂˣ) : ℂ)‖ ≤ 3 / 2 := fun v ↦ (hψ' v.1).trans h32
  have hdP : ∀ v : X × SignedPerm (Fin (n + 1)), ‖d v.1‖ ≤
      3 / 2 * ε * (if β' v ∈ (univ : Finset B) then 1 else 0) := fun v ↦ by
    simpa only [mem_univ, ite_true, mul_one] using hd v.1
  have hSt : (blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a ↦ β a.1.1) (terminalPropagatorMaps
        (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ M (fun l ↦ z l * Complex.exp (t * c l)))
        (blockAverageUnits (s := s) β' (ψ' * U' t)) (blockLiftUnits (s := s) β' (ψ' * U' t))
        b) : ℝ) ≤ 2 * 𝒮 := by
    have e := blockedOperatorC_eq_terminalFineMaps p γ w ρ β η b μ hw hη.ne'
      (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U t)
    rw [e] at hS
    exact hS
  have hηinv : ‖((η : ℂ)⁻¹)‖ = η⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hη.le]
  have hcε' : ∀ x, ‖bondChargeC p (((η : ℂ)⁻¹) • c) x (Fin.last (n + 1))‖ ≤ ε := fun x ↦ by
    rw [bondChargeC_smul, norm_mul, hηinv]
    calc η⁻¹ * ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ η⁻¹ * (η * ε) :=
          mul_le_mul_of_nonneg_left ((hcε x).trans hεc) (inv_nonneg.2 hη.le)
      _ = ε := by field_simp
  have hz' : ∀ x, bondChargeC p (((η : ℂ)⁻¹) • c) x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p (fun l ↦ z l * Complex.exp (t * c l)) x (Fin.last (n + 1))‖ ≤ θ :=
    fun x hx ↦ hz x fun h0 ↦ hx (by rw [bondChargeC_smul, h0, mul_zero])
  have hpt := ChamberDirac.blockMajorant_terminalFineMapsDeriv_le
    (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) Prod.fst hb0 hb1 hε
    (nbr := nbr) (P := univ)
    (R₁ := ((η : ℂ)⁻¹) • chamberDiracDerivC p γ w ρ (fun l ↦ z l * Complex.exp (t * c l)) c)
    (Q := blockAverageUnits (s := s) β' (ψ' * U' t))
    (Q' := blockLiftUnits (s := s) β' (ψ' * U' t))
    (Q₁ := blockAverageUnits (s := s) β' (ψ' * U' t) *
      diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1)
    (Q'₁ := -((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) *
      blockLiftUnits (s := s) β' (ψ' * U' t)))
    (fun z' z'' ↦ ?_) (fun y z' ↦ ?_) (fun z' y ↦ ?_) (fun y z' ↦ ?_) (fun z' y ↦ ?_)
  · have hQn := blockMajorantNorm_blockAverageUnits_le (s := s) β' hwd (ψ' * U' t)
      (by norm_num) hψ32
    have hQn' := blockMajorantNorm_blockLiftUnits_le (s := s) β' hwd (ψ' * U' t)
      (by norm_num) hψ32'
    have hQ₁n := blockMajorantNorm_blockAverageUnits_mul_diagonal_le (s := s) β' hwd
      (ψ' * U' t) (fun v ↦ d v.1) (by norm_num) (by positivity : 0 ≤ 3 / 2 * ε) hψ32 hdP
    have hQ'₁n := blockMajorantNorm_neg_diagonal_mul_blockLiftUnits_le (s := s) β' hwd
      (ψ' * U' t) (fun v ↦ d v.1) (by norm_num) (by positivity : 0 ≤ 3 / 2 * ε) hψ32' hdP
    have h94 : 3 / 2 * (3 / 2 * ε) = 9 / 4 * ε := by ring
    rw [h94] at hQ₁n hQ'₁n
    exact ChamberDirac.blockMajorantNorm_terminalCoarseMapsDeriv_le
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) Prod.fst hwm hb0 hb1 h𝒮 hε hSt
      (ChamberDirac.blockMajorantNorm_le_of_local
        (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
        hnbr6 hnbr6' hwd hwn hε fun y y' ↦
        (hpt y y').trans (mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num)))
      hQn hQn' hQ₁n hQ'₁n
  · rw [← chamberDiracDerivC_smul]
    refine (blockMajorant_chamberDiracDerivC_le p γ w ρ β hnbr hε hθ hh
      (fun x _ ↦ ⟨mem_univ _, mem_univ _⟩) hcε' hz' hhop z' z'').trans ?_
    have hind : (0 : ℝ) ≤ if (z' = z'' ∨ nbr z' z'') ∧ z' ∈ (univ : Finset B) ∧
        z'' ∈ (univ : Finset B) then 1 else 0 := by
      split_ifs <;> norm_num
    calc θ * ε * h * (if (z' = z'' ∨ nbr z' z'') ∧ z' ∈ (univ : Finset B) ∧
          z'' ∈ (univ : Finset B) then 1 else 0)
        = θ * h * (ε * (if (z' = z'' ∨ nbr z' z'') ∧ z' ∈ (univ : Finset B) ∧
          z'' ∈ (univ : Finset B) then 1 else 0)) := by ring
      _ ≤ 8 * (ε * (if (z' = z'' ∨ nbr z' z'') ∧ z' ∈ (univ : Finset B) ∧
          z'' ∈ (univ : Finset B) then 1 else 0)) :=
          mul_le_mul_of_nonneg_right hθh (mul_nonneg hε hind)
      _ = _ := by ring
  · exact blockMajorant_blockAverageUnits_le β' (ψ' * U' t) (by norm_num) hψ32 y z'
  · exact blockMajorant_blockLiftUnits_le β' (ψ' * U' t) (by norm_num) hψ32' z' y
  · have h' := blockMajorant_blockAverageUnits_mul_diagonal_le β' (ψ' * U' t)
      (fun v ↦ d v.1) (by norm_num) (by positivity : 0 ≤ 3 / 2 * ε) hψ32 hdP y z' (s := s)
    calc _ ≤ 3 / 2 * (3 / 2 * ε) * (if y = z' ∧ y ∈ (univ : Finset B) then 1 else 0) := h'
      _ = _ := by ring
  · rw [blockMajorant_neg]
    have h' := blockMajorant_diagonal_mul_blockLiftUnits_le β' (ψ' * U' t)
      (fun v ↦ d v.1) (by norm_num) (by positivity : 0 ≤ 3 / 2 * ε) hψ32' hdP z' y (s := s)
    calc _ ≤ 3 / 2 * (3 / 2 * ε) * (if z' = y ∧ z' ∈ (univ : Finset B) then 1 else 0) := h'
      _ = _ := by
          by_cases hzy : z' = y
          · subst hzy
            ring
          · simp [hzy]

/-- **[TP1] (interacting-enlarged-inverse) for the physical blocked operator** (QED3.tex 31a47c5
L17687–17696, the Neumann enlargement): along the segment `u ∈ [0, 1]` of the curve
`u ↦ (z e^{u c}, ψ e^{u d})`, with photon charges `|c| ≤ ε_c`, `η |d| ≤ (3/2) ε_c`, the local
bounds of `exists_hasDerivAt_coarseOperatorC_and_blockMajorantNorm_le` on the segment, `0 ≤ b ≤ 1`,
if at `u = 0` the physical blocked operator `F` is invertible with `‖F⁻¹‖_w ≤ 𝒮` and
`146 ε_c 𝒮 ≤ η / 2` (the source's `146 c_τ 𝒮 ≤ 1/2` at `ε_c = η c_τ`), then at every
`T ∈ [0, 1]` it is invertible with `‖F⁻¹‖_w ≤ 2 𝒮`. In unscaled units this is
`ChamberDirac.isUnit_det_and_blockMajorantNorm_terminalPropagatorMaps_chamberDiracC_le` at the
penalty `η b` and the inverse bound `𝒮 / η`. -/
theorem isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hη : 0 < η) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {nbr : B → B → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β (chamberNeighbor p x (Fin.last (n + 1))).1 = β x.1 ∨
        nbr (β x.1) (β (chamberNeighbor p x (Fin.last (n + 1))).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : B → B → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y') (hwd : ∀ y, ω y y ≤ 1)
    (hwm : ∀ i j k, ω i k ≤ ω i j * ω j k) (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1)
    {z c : CubicalCell X (Fin (n + 1)) 1 → ℂ} {εc θ h 𝔦 : ℝ}
    (hεc : 0 ≤ εc) (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hθh : θ * h ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ εc)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (ψ : X → ℂˣ) {U : ℂ → X → ℂˣ} (d : X → ℂ) (hU : ∀ r x, (U r x : ℂ) = Complex.exp (r * d x))
    (hd : ∀ x, η * ‖d x‖ ≤ 3 / 2 * εc)
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p (fun l ↦ z l * Complex.exp (t * c l)) x (Fin.last (n + 1))‖ ≤ θ)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖((ψ * U t) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((((ψ * U t) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2)) {𝒮 : ℝ} (h𝒮 : 0 ≤ 𝒮)
    (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ z ψ).det)
    (hS : (blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a ↦ β a.1.1) (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ : ℝ) ≤ 𝒮)
    (hsmall : 146 * εc * 𝒮 ≤ η / 2) {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) :
    IsUnit (blockedOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (T * c l))
      (ψ * U T)).det ∧
    (blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a ↦ β a.1.1) (blockedOperatorC p γ w ρ β η b μ
        (fun l ↦ z l * Complex.exp (T * c l)) (ψ * U T))⁻¹ : ℝ) ≤ 2 * 𝒮 := by
  set M : ℝ := ρ / 2 * ∑ i, w i + η * μ with hM
  set ψ' : X × SignedPerm (Fin (n + 1)) → ℂˣ := fun v ↦ ψ v.1 with hψ'def
  set U' : ℂ → X × SignedPerm (Fin (n + 1)) → ℂˣ := fun r v ↦ U r v.1 with hU'def
  have hU' : ∀ r v, (U' r v : ℂ) = Complex.exp (r * d v.1) := fun r v ↦ hU r v.1
  have hU0 : ψ * U 0 = ψ := funext fun x ↦ Units.ext (by simp [hU])
  have hη0 : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
  have hdet : ∀ (A : Matrix ((X × SignedPerm (Fin (n + 1))) × s)
      ((X × SignedPerm (Fin (n + 1))) × s) ℂ), IsUnit (((η : ℂ)⁻¹) • A).det ↔ IsUnit A.det :=
    fun A ↦ by
      rw [det_smul, IsUnit.mul_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(isUnit_iff_ne_zero.2 (inv_ne_zero hη0)).pow _, h⟩⟩
  have hF0 := hF
  rw [blockedOperatorC_eq_smul_terminalFineMaps p γ w ρ β η b μ z ψ hw hη.ne', hdet] at hF0
  have hS0 := hS
  rw [blockMajorantNorm_inv_blockedOperatorC p γ w ρ β η b μ z ψ hw hη ω] at hS0
  have hS0' : blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a ↦ β a.1.1) (terminalPropagatorMaps (chamberDiracC p γ w ρ M z)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (ψ' * U' 0))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (ψ' * U' 0)) (η * b)) ≤ (𝒮 / η).toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_nonneg h𝒮 hη.le), le_div_iff₀ hη]
    have e : ψ' * U' 0 = fun v ↦ ψ v.1 := funext fun v ↦ congrFun hU0 v.1
    rw [e, mul_comm]
    exact hS0
  have hF0' : IsUnit (terminalFineMaps (chamberDiracC p γ w ρ M z)
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (ψ' * U' 0))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (ψ' * U' 0))
      (η * b)).det := by
    have e : ψ' * U' 0 = fun v ↦ ψ v.1 := funext fun v ↦ congrFun hU0 v.1
    rw [e]
    exact hF0
  have hd' : ∀ v : X × SignedPerm (Fin (n + 1)), η * b * ‖d v.1‖ ≤
      3 / 2 * εc * (if β v.1 ∈ (univ : Finset B) then 1 else 0) := fun v ↦ by
    simp only [mem_univ, ite_true, mul_one]
    calc η * b * ‖d v.1‖ ≤ η * 1 * ‖d v.1‖ := by gcongr
      _ = η * ‖d v.1‖ := by ring
      _ ≤ _ := hd v.1
  have hsmall' : 146 * εc * ((𝒮 / η).toNNReal : ℝ) ≤ 1 / 2 := by
    rw [Real.coe_toNNReal _ (div_nonneg h𝒮 hη.le)]
    calc 146 * εc * (𝒮 / η) = (146 * εc * 𝒮) / η := by ring
      _ ≤ (η / 2) / η := div_le_div_of_nonneg_right hsmall hη.le
      _ = 1 / 2 := by field_simp
  obtain ⟨hFT, hST⟩ := isUnit_det_and_blockMajorantNorm_terminalPropagatorMaps_chamberDiracC_le
    p γ w ρ M β hnbr hnbr6 hnbr6' hw1 hwd hwm hwn (P := univ) hεc hθ hh hθh h𝔦
    (mul_nonneg hη.le hb0) (fun x _ ↦ ⟨mem_univ _, mem_univ _⟩) hcε hhop ψ' hz
    (fun v ↦ d v.1) hU' (fun t ht v ↦ hψ t ht v.1) (fun t ht v ↦ hψ' t ht v.1) hd' hF0' hS0'
    hsmall' hT
  constructor
  · rw [blockedOperatorC_eq_smul_terminalFineMaps p γ w ρ β η b μ _ _ hw hη.ne', hdet]
    exact hFT
  · rw [blockMajorantNorm_inv_blockedOperatorC p γ w ρ β η b μ _ _ hw hη ω]
    have hST' := NNReal.coe_le_coe.2 hST
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (div_nonneg h𝒮 hη.le)] at hST'
    calc η * (blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
          (fun a ↦ β a.1.1) (terminalPropagatorMaps (chamberDiracC p γ w ρ M
            (fun l ↦ z l * Complex.exp (T * c l)))
          (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (ψ' * U' T))
          (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (ψ' * U' T)) (η * b)) : ℝ) ≤ η * (2 * (𝒮 / η)) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hST') hη.le
      _ = 2 * 𝒮 := by field_simp

end Curve

end AffineSignedPerm

/-! ### The twist along affine complex directions -/

namespace AffineSignedPerm

open CubicalCell LatticeGauge AbelianGauge

section TwistCurve

variable {n L k J : ℕ}

/-- **The constant link field along an affine twist** `θ₀ + T θ₁`: the link field of `θ₀` times
`e^{T c}`, `c = i θ₁_ν / N` on the links of direction `ν`. -/
theorem constantLinkC_add_smul {X : Type*} (N : ℂ) (θ₀ θ₁ : Fin (n + 1) → ℂ) (T : ℂ) :
    constantLinkC (X := X) (fun μ ↦ (θ₀ + T • θ₁) μ / N) =
      fun l ↦ constantLinkC (fun μ ↦ θ₀ μ / N) l *
        Complex.exp (T * (θ₁ (linkEquiv.symm l).2 / N * Complex.I)) := by
  funext l
  simp only [constantLinkC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Complex.exp_add]
  congr 1
  ring

/-- **The twisted block phase along an affine twist** `θ₀ + T θ₁`: the phase of `θ₀` times
`e^{T d}`, `d(x) = i ∑_ν θ₁_ν off_ν(x) / N`. -/
theorem twistBlockPhase_add_smul (θ₀ θ₁ : Fin (n + 1) → ℂ) (T : ℂ) :
    twistBlockPhase L k J (θ₀ + T • θ₁) = twistBlockPhase L k J θ₀ * fun x ↦
      Units.mk0 (Complex.exp (T * ((∑ ν, θ₁ ν / ((L ^ k * J : ℕ) : ℂ) *
        (blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℂ)) * Complex.I)))
        (Complex.exp_ne_zero _) := by
  funext x
  refine Units.ext ?_
  simp only [twistBlockPhase, Pi.mul_apply, Units.val_mul, Units.val_mk0, ← Complex.exp_add,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ν _ ↦ by ring

/-- **The photon charges of a constant twist direction** `c = i θ₁_ν / N` are at most
`max_ν |θ₁_ν| / N`. -/
theorem norm_bondChargeC_twist_le {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
    {N : ℕ} {θ₁ : Fin (n + 1) → ℂ} {r : ℝ} (hr : ∀ μ, ‖θ₁ μ‖ ≤ r)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    ‖bondChargeC p (fun l ↦ θ₁ (linkEquiv.symm l).2 / (N : ℂ) * Complex.I) x i‖ ≤ r / N := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  have hterm : ∀ μ, ‖θ₁ μ / (N : ℂ) * Complex.I‖ ≤ r / N := fun μ ↦ by
    rw [norm_mul, Complex.norm_I, mul_one, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hr μ) (Nat.cast_nonneg _)
  unfold bondChargeC
  split_ifs
  · exact hterm _
  · rw [norm_neg]
    exact hterm _
  · rw [norm_zero]
    positivity

/-- **The phase direction of a constant twist** `d(x) = i ∑_ν θ₁_ν off_ν(x) / N` is at most
`(n + 1) max_ν |θ₁_ν| / (2J)` for odd `L` (`|off_ν| ≤ ⌊L^k/2⌋`). -/
theorem norm_twistPhaseCharge_le [NeZero J] (hL : Odd L) {θ₁ : Fin (n + 1) → ℂ} {r : ℝ}
    (hr : ∀ μ, ‖θ₁ μ‖ ≤ r) (x : Fin (n + 1) → ZMod (L ^ k * J)) :
    ‖(∑ ν, θ₁ ν / ((L ^ k * J : ℕ) : ℂ) *
      (blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℂ)) * Complex.I‖ ≤
      (n + 1) * r / (2 * J) := by
  have hJ : (0 : ℝ) < J := by exact_mod_cast NeZero.pos J
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (Odd.pos hL) k
  have hN : ((L ^ k * J : ℕ) : ℝ) = ((L ^ k : ℕ) : ℝ) * J := by push_cast; ring
  have hterm : ∀ ν, ‖θ₁ ν / ((L ^ k * J : ℕ) : ℂ) *
      (blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℂ)‖ ≤ r / (2 * J) := fun ν ↦ by
    have ho : |(blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℝ)| ≤
        ((L ^ k : ℕ) : ℝ) / 2 := by
      have h := abs_blockOffset_le (hL.pow (n := k)) (fun ν ↦ ((x ν).val : ℤ)) ν
      have h2 : ((L ^ k / 2 : ℕ) : ℝ) ≤ ((L ^ k : ℕ) : ℝ) / 2 := by
        rw [le_div_iff₀ two_pos]
        exact_mod_cast Nat.div_mul_le_self _ 2
      rw [← Int.cast_abs]
      exact (Int.cast_le.2 h).trans (by exact_mod_cast h2)
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_intCast, hN]
    calc ‖θ₁ ν‖ / (((L ^ k : ℕ) : ℝ) * J) *
          |(blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℝ)|
        ≤ r / (((L ^ k : ℕ) : ℝ) * J) * (((L ^ k : ℕ) : ℝ) / 2) :=
          mul_le_mul (div_le_div_of_nonneg_right (hr ν) (by positivity)) ho (abs_nonneg _)
            (div_nonneg ((norm_nonneg _).trans (hr 0)) (by positivity))
      _ = r / (2 * J) := by field_simp
  rw [norm_mul, Complex.norm_I, mul_one]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ ν, ‖θ₁ ν / ((L ^ k * J : ℕ) : ℂ) *
        (blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℂ)‖
      ≤ ∑ _ν : Fin (n + 1), r / (2 * J) := Finset.sum_le_sum fun ν _ ↦ hterm ν
    _ = (n + 1) * r / (2 * J) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **The bond phases of a constant complex twist** are at most `e^{t/N}` for `|Im θ_ν| ≤ t`. -/
theorem norm_bondPhaseC_constantLinkC_le {X : Type*} [AddCommGroup X]
    (p : (Fin (n + 1) → ℤ) →+ X) {N : ℕ} {θ : Fin (n + 1) → ℂ} {t : ℝ}
    (ht : ∀ μ, |(θ μ).im| ≤ t) (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    ‖bondPhaseC p (constantLinkC (fun μ ↦ θ μ / (N : ℂ))) x i‖ ≤ Real.exp (t / N) := by
  have ht0 : 0 ≤ t := (abs_nonneg _).trans (ht 0)
  have hb : ∀ μ, |(θ μ / (N : ℂ)).im| ≤ t / N := fun μ ↦ by
    rw [Complex.div_natCast_im, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (ht μ) (Nat.cast_nonneg _)
  have hz : ∀ l : CubicalCell X (Fin (n + 1)) 1,
      ‖constantLinkC (fun μ ↦ θ μ / (N : ℂ)) l‖ ≤ Real.exp (t / N) ∧
        ‖(constantLinkC (fun μ ↦ θ μ / (N : ℂ)) l)⁻¹‖ ≤ Real.exp (t / N) := fun l ↦ by
    obtain ⟨⟨y, ν⟩, rfl⟩ := linkEquiv.surjective l
    rw [constantLinkC_linkEquiv, norm_inv, Complex.norm_exp, Complex.mul_I_re, ← Real.exp_neg,
      neg_neg]
    exact ⟨Real.exp_le_exp.2 ((neg_le_abs _).trans (hb ν)),
      Real.exp_le_exp.2 ((le_abs_self _).trans (hb ν))⟩
  unfold bondPhaseC
  split_ifs
  · exact (hz _).1
  · exact (hz _).2
  · simpa using Real.one_le_exp (div_nonneg ht0 (Nat.cast_nonneg _))

end TwistCurve

/-! ### The unit-block geometry of the torus and the photon hop rows -/

section Geometry

variable {J : ℕ} [NeZero J]

/-- **A unit site has at most six face neighbours** `z ± e_μ` on the torus `(ℤ/J)³`. -/
theorem card_filter_faceNeighbour_le (z : Fin 3 → ZMod J) :
    #{z' | ∃ μ, z' = z + Pi.single μ 1 ∨ z = z' + Pi.single μ 1} ≤ 6 := by
  calc #{z' | ∃ μ, z' = z + Pi.single μ 1 ∨ z = z' + Pi.single μ 1}
      ≤ #((univ : Finset (Fin 3 × Bool)).image fun q ↦
          if q.2 then z + Pi.single q.1 1 else z - Pi.single q.1 1) := by
        refine card_le_card fun z' hz' ↦ ?_
        obtain ⟨μ, h | h⟩ := (mem_filter.1 hz').2
        · exact mem_image.2 ⟨(μ, true), mem_univ _, by simp [h]⟩
        · exact mem_image.2 ⟨(μ, false), mem_univ _, by simp [h]⟩
    _ ≤ #(univ : Finset (Fin 3 × Bool)) := card_image_le
    _ = 6 := by simp

/-- **A unit site is a face neighbour of at most six sites** (the column count). -/
theorem card_filter_faceNeighbour_le' (z' : Fin 3 → ZMod J) :
    #{z | ∃ μ, z' = z + Pi.single μ 1 ∨ z = z' + Pi.single μ 1} ≤ 6 := by
  calc #{z | ∃ μ, z' = z + Pi.single μ 1 ∨ z = z' + Pi.single μ 1}
      ≤ #((univ : Finset (Fin 3 × Bool)).image fun q ↦
          if q.2 then z' + Pi.single q.1 1 else z' - Pi.single q.1 1) := by
        refine card_le_card fun z hz ↦ ?_
        obtain ⟨μ, h | h⟩ := (mem_filter.1 hz).2
        · exact mem_image.2 ⟨(μ, false), mem_univ _, by simp [h]⟩
        · exact mem_image.2 ⟨(μ, true), mem_univ _, by simp [h]⟩
    _ ≤ #(univ : Finset (Fin 3 × Bool)) := card_image_le
    _ = 6 := by simp

/-- **Face neighbours are at periodic sup distance at most one.** -/
theorem torusSupDist_le_one_of_faceNeighbour {z z' : Fin 3 → ZMod J}
    (h : ∃ μ, z' = z + Pi.single μ 1 ∨ z = z' + Pi.single μ 1) :
    ZMod.torusSupDist z z' ≤ 1 := by
  obtain ⟨μ, h⟩ := h
  refine ZMod.torusSupDist_le_iff.2 fun ν ↦ ?_
  set e : ℤ := (Pi.single μ (1 : ℤ) : Fin 3 → ℤ) ν with he
  have hs : ((e : ℤ) : ZMod J) = (Pi.single μ (1 : ZMod J) : Fin 3 → ZMod J) ν := by
    by_cases hν : ν = μ
    · subst hν
      simp [he]
    · simp [he, Pi.single_eq_of_ne hν]
  have hs1 : e.natAbs ≤ 1 := by
    by_cases hν : ν = μ
    · subst hν
      simp [he]
    · simp [he, Pi.single_eq_of_ne hν]
  rcases h with rfl | rfl
  · refine (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq (k := -e) ?_).trans
      (by rw [Int.natAbs_neg]; exact hs1)
    rw [Int.cast_neg, hs, Pi.add_apply, sub_add_cancel_left]
  · refine (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq (k := e) ?_).trans hs1
    rw [hs, Pi.add_apply, add_sub_cancel_left]

/-- **The photon bond joins equal or face-neighbouring unit blocks** of the torus blocks of side
`ℓ` (unit vectors to unit vectors under `p`). -/
theorem torusBlockIndex_chamberNeighbor_last {ℓ : ℕ} [NeZero ℓ]
    {p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (ℓ * J))} (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1)
    (x : (Fin 3 → ZMod (ℓ * J)) × SignedPerm (Fin 3)) :
    torusBlockIndex ℓ J (chamberNeighbor p x (Fin.last 3)).1 = torusBlockIndex ℓ J x.1 ∨
      ∃ μ, torusBlockIndex ℓ J (chamberNeighbor p x (Fin.last 3)).1 =
          torusBlockIndex ℓ J x.1 + Pi.single μ 1 ∨
        torusBlockIndex ℓ J x.1 =
          torusBlockIndex ℓ J (chamberNeighbor p x (Fin.last 3)).1 + Pi.single μ 1 := by
  rw [chamberNeighbor_last_fst, hp]
  rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with hs | hs <;> rw [hs]
  · rw [Units.val_one, one_smul, torusBlockIndex_add_single]
    split_ifs
    · exact Or.inr ⟨x.2.right 0, Or.inl rfl⟩
    · exact Or.inl (add_zero _)
  · rw [Units.val_neg, Units.val_one, neg_smul, one_smul, ← sub_eq_add_neg]
    have h := torusBlockIndex_add_single (L := ℓ) (M := J) (x.1 - Pi.single (x.2.right 0) 1)
      (x.2.right 0)
    rw [sub_add_cancel] at h
    split_ifs at h
    · exact Or.inr ⟨x.2.right 0, Or.inr h⟩
    · exact Or.inl (by rw [h, add_zero])

end Geometry

/-! ### The photon hop rows at the doubled Pauli spins -/

section HopRows

/-- The rows of `c • 1 - d • G` are at most `‖c‖ + ‖d‖` times the rows of `G`. -/
theorem _root_.Matrix.sum_norm_smul_one_sub_smul_apply_le {s : Type*} [DecidableEq s]
    [Fintype s] (G : Matrix s s ℂ) (c d : ℂ) (a : s) :
    ∑ b, ‖(c • (1 : Matrix s s ℂ) - d • G) a b‖ ≤ ‖c‖ + ‖d‖ * ∑ b, ‖G a b‖ := by
  calc ∑ b, ‖(c • (1 : Matrix s s ℂ) - d • G) a b‖
      ≤ ∑ b, (‖(c • (1 : Matrix s s ℂ)) a b‖ + ‖d‖ * ‖G a b‖) := sum_le_sum fun b _ ↦ by
        rw [Matrix.sub_apply, Matrix.smul_apply d G, smul_eq_mul, ← norm_mul]
        exact norm_sub_le _ _
    _ = ‖c‖ + ‖d‖ * ∑ b, ‖G a b‖ := by
        rw [sum_add_distrib, ← mul_sum]
        congr 1
        simp [Matrix.one_apply, apply_ite]

/-- **The photon hop rows of a spin family with rows of `ℓ¹` norm at most one**:
`∑_β |w(x, x^{(n+1)})_{αβ}| ≤ (|w_{n+1}|/2)(|ρ| + 1)`, since the photon bond direction is a signed
unit vector (`bondDirection_last`). -/
theorem sum_norm_bondHopping_last_le_of_rows {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
    {γ : Fin (n + 1) → Matrix s s ℂ} (hrow : ∀ μ a, ∑ b, ‖γ μ a b‖ ≤ 1) (w : Fin (n + 2) → ℝ)
    (ρ : ℝ) (r : SignedPerm (Fin (n + 1))) (a : s) :
    ∑ b, ‖bondHopping γ w ρ r (Fin.last (n + 1)) a b‖ ≤
      |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) := by
  have hsum : ∑ ν, (bondDirection r (Fin.last (n + 1)) ν : ℂ) • γ ν =
      (((r.left (r.right 0) : ℤ) : ℝ) : ℂ) • γ (r.right 0) := by
    rw [bondDirection_last, Finset.sum_eq_single (r.right 0)]
    · simp
    · intro ν _ hν
      simp [Pi.single_eq_of_ne hν]
    · simp
  have hσ : ‖((((r.left (r.right 0) : ℤ) : ℝ) : ℂ))‖ = 1 := by
    rcases Int.units_eq_one_or (r.left (r.right 0)) with h | h <;> simp [h]
  have e : ∀ b, ‖bondHopping γ w ρ r (Fin.last (n + 1)) a b‖ =
      |w (Fin.last (n + 1))| / 2 * ‖((ρ : ℂ) • (1 : Matrix s s ℂ) -
        (((r.left (r.right 0) : ℤ) : ℝ) : ℂ) • γ (r.right 0)) a b‖ := fun b ↦ by
    rw [bondHopping, hsum, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_two]
  rw [Finset.sum_congr rfl fun b _ ↦ e b, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Matrix.sum_norm_smul_one_sub_smul_apply_le _ _ _ a).trans ?_)
    (by positivity)
  rw [hσ, one_mul, Complex.norm_real, Real.norm_eq_abs]
  linarith [hrow (r.right 0) a]

/-- The rows of the doubled Pauli matrices `diag(σ_μ, -σ_μ)` have `ℓ¹` norm one. -/
theorem sum_norm_fromBlocks_pauli_apply (μ : Fin 3) (a : Fin 2 ⊕ Fin 2) :
    ∑ b, ‖(fromBlocks (pauli μ) 0 0 (-pauli μ)) a b‖ = 1 := by
  rcases a with a | a <;> fin_cases μ <;> fin_cases a <;>
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, pauli]

/-- The rows of `-diag(σ_μ, -σ_μ)ᵀ` have `ℓ¹` norm one. -/
theorem sum_norm_neg_transpose_fromBlocks_pauli_apply (μ : Fin 3) (a : Fin 2 ⊕ Fin 2) :
    ∑ b, ‖(-(fromBlocks (pauli μ) 0 0 (-pauli μ))ᵀ) a b‖ = 1 := by
  rcases a with a | a <;> fin_cases μ <;> fin_cases a <;>
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, pauli]

end HopRows

section TwistDeriv

variable {L k J : ℕ} [NeZero L] [NeZero J] {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))) (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ b μ : ℝ)

/-- **[TP1] (interacting-enlarged-inverse) at the complex twists** (QED3.tex 31a47c5
L14745–14753 with L17687–17696): on the strip `|Im θ_μ| ≤ c_τ J`, if at every real twist the
physical fine block operator is invertible with `‖F⁻¹‖_w ≤ 𝒮` (the source's
`‖S_*(A)‖_{γ^F/2} ≤ 𝒮` on `𝒲`, L17440–17447), `146 c_τ 𝒮 ≤ 1/2`, `c_τ ≤ 1/4`,
`e^{c_τ} h ≤ 8` for the photon hop rows `h`, `0 ≤ b ≤ 1`, odd `L`, and the unit-block geometry
(the photon bond joins equal or neighbouring blocks, at most six neighbours, weights `≥ 1`,
`≤ 1` on the diagonal, submultiplicative, `≤ e` across a neighbour), then `F(c_θ)` is invertible
with `‖F(c_θ)⁻¹‖_w ≤ 2𝒮`: the Neumann enlargement along `T ↦ Re θ + T i Im θ`, whose photon
charges are at most `c_τ J / N = η c_τ`
(`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment`). -/
theorem isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_le
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hL : Odd L)
    {nbr : (Fin 3 → ZMod J) → (Fin 3 → ZMod J) → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : (Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3),
      torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 =
          torusBlockIndex (L ^ k) J x.1 ∨
        nbr (torusBlockIndex (L ^ k) J x.1)
          (torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : (Fin 3 → ZMod J) → (Fin 3 → ZMod J) → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y')
    (hwd : ∀ y, ω y y ≤ 1) (hwm : ∀ i j k, ω i k ≤ ω i j * ω j k)
    (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1)
    {h cτ 𝒮 : ℝ} (hh : 0 ≤ h)
    (hhop : ∀ (r : SignedPerm (Fin 3)) (α : s), ∑ α', ‖bondHopping γ w ρ r (Fin.last 3) α α'‖ ≤ h)
    (hcτ : 0 < cτ) (hcτ4 : cτ ≤ 1 / 4) (hθh : Real.exp cτ * h ≤ 8) (h𝒮 : 0 ≤ 𝒮)
    (hsmall : 146 * cτ * 𝒮 ≤ 1 / 2)
    (hF₀ : ∀ θ : Fin 3 → ℝ, IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J)
      ((L ^ k : ℕ) : ℝ)⁻¹ b μ (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
      (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ))).det)
    (hS₀ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm ω
      (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s ↦
        torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
      (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
        (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
        (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)))⁻¹ : ℝ) ≤ 𝒮)
    {θ : Fin 3 → ℂ} (hθ : ∀ μ, |(θ μ).im| ≤ cτ * J) :
    IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
      (constantLinkC fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) (twistBlockPhase L k J θ)).det ∧
    (blockMajorantNorm ω
      (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s ↦
        torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
      (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
        (constantLinkC fun ν ↦ θ ν / ((L ^ k * J : ℕ) : ℂ)) (twistBlockPhase L k J θ))⁻¹ : ℝ) ≤
      2 * 𝒮 := by
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (Odd.pos hL) k
  have hJ : (0 : ℝ) < J := by exact_mod_cast NeZero.pos J
  have hN : ((L ^ k * J : ℕ) : ℝ) = ((L ^ k : ℕ) : ℝ) * J := by push_cast; ring
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := inv_pos.2 hLk
  have hLk1 : (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos (Odd.pos hL) k).ne'
  set θr : Fin 3 → ℂ := fun μ ↦ ((θ μ).re : ℂ) with hθr
  set θi : Fin 3 → ℂ := fun μ ↦ ((θ μ).im : ℂ) * Complex.I with hθi
  have hθ1 : θr + (1 : ℂ) • θi = θ := funext fun μ ↦ by
    simp only [hθr, hθi, Pi.add_apply, one_smul, Complex.re_add_im]
  have hθin : ∀ μ, ‖θi μ‖ ≤ cτ * J := fun μ ↦ by
    simp only [hθi, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hθ μ
  have himT : ∀ T ∈ Set.Icc (0 : ℝ) 1, ∀ μ, |((θr + (T : ℂ) • θi) μ).im| ≤ cτ * J :=
    fun T hT μ ↦ by
      have e : ((θr + (T : ℂ) • θi) μ).im = T * (θ μ).im := by
        simp [hθr, hθi]
      rw [e, abs_mul, abs_of_nonneg hT.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hT.2).trans (hθ μ)
  have hJN : cτ * J / ((L ^ k * J : ℕ) : ℝ) = ((L ^ k : ℕ) : ℝ)⁻¹ * cτ := by
    rw [hN]
    field_simp
  have hexp : Real.exp (cτ * J / ((L ^ k * J : ℕ) : ℝ)) ≤ Real.exp cτ := by
    rw [hJN]
    exact Real.exp_le_exp.2 (mul_le_of_le_one_left hcτ.le (inv_le_one_of_one_le₀ hLk1))
  have hph : ((2 : ℕ) + 1 : ℝ) * (cτ * J) / (2 * J) = 3 * cτ / 2 := by
    field_simp
    norm_num
  have hseg := isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment p γ w ρ
    (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ hw hη hb0 hb1 hnbr hnbr6 hnbr6' hw1 hwd
    hwm hwn (z := constantLinkC fun ν ↦ θr ν / ((L ^ k * J : ℕ) : ℂ))
    (c := fun l ↦ θi (linkEquiv.symm l).2 / ((L ^ k * J : ℕ) : ℂ) * Complex.I)
    (εc := cτ * J / ((L ^ k * J : ℕ) : ℝ)) (θ := Real.exp cτ) (𝔦 := cτ) (by positivity)
    (Real.exp_pos _).le hh hθh hcτ4 (fun x ↦ norm_bondChargeC_twist_le p hθin x _) hhop
    (twistBlockPhase L k J θr) (U := fun T x ↦ Units.mk0 (Complex.exp (T * ((∑ ν,
      θi ν / ((L ^ k * J : ℕ) : ℂ) * (blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℂ)) *
        Complex.I))) (Complex.exp_ne_zero _))
    (fun x ↦ (∑ ν, θi ν / ((L ^ k * J : ℕ) : ℂ) *
      (blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℂ)) * Complex.I) (fun r x ↦ rfl)
    (fun x ↦ ?_) (fun T hT x _ ↦ ?_) (fun T hT x ↦ ?_) (fun T hT x ↦ ?_) h𝒮
    (hF₀ fun μ ↦ (θ μ).re) (hS₀ fun μ ↦ (θ μ).re) ?_ (T := 1) ⟨zero_le_one, le_rfl⟩
  · beta_reduce at hseg
    simp only [Complex.ofReal_one] at hseg
    rw [← twistBlockPhase_add_smul θr θi 1, ← constantLinkC_add_smul _ θr θi 1, hθ1] at hseg
    exact hseg
  · have hd := norm_twistPhaseCharge_le (k := k) (J := J) hL hθin x
    rw [hph] at hd
    calc ((L ^ k : ℕ) : ℝ)⁻¹ * ‖(∑ ν, θi ν / ((L ^ k * J : ℕ) : ℂ) *
          (blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℂ)) * Complex.I‖
        ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * (3 * cτ / 2) := mul_le_mul_of_nonneg_left hd hη.le
      _ = 3 / 2 * (cτ * J / ((L ^ k * J : ℕ) : ℝ)) := by rw [hJN]; ring
  · rw [← constantLinkC_add_smul _ θr θi (T : ℂ)]
    exact (norm_bondPhaseC_constantLinkC_le p (himT T hT) x _).trans hexp
  · rw [← twistBlockPhase_add_smul θr θi (T : ℂ)]
    have h1 := (norm_twistBlockPhase_le (k := k) (J := J) hL (himT T hT) x).1
    rwa [hph] at h1
  · rw [← twistBlockPhase_add_smul θr θi (T : ℂ)]
    have h1 := (norm_twistBlockPhase_le (k := k) (J := J) hL (himT T hT) x).2
    rwa [hph] at h1
  · rw [hJN]
    nlinarith

/-- **[TP1] (interacting-enlarged-derivative) in the twist direction** (QED3.tex 31a47c5
L14757–14760, "the direction `∂_{θ_ν} c_θ` has `ε_B = 1/ℓ`", with L17703–17716): in the
setting of `isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_le` with `𝒮 ≥ 1`, at
every twist with `|Im θ_μ| ≤ c_τ J` the coarse twisted operator `D_k(c_θ)` has a partial
derivative `D'` in `θ_ν` with `‖D'‖_w ≤ C_K' / J`, `C_K' = 1328 𝒮²`: the photon charges of the
direction are `1/N = η / J` and its phase direction is at most `3/(2J)`
(`exists_hasDerivAt_coarseOperatorC_and_blockMajorantNorm_le`). -/
theorem exists_hasDerivAt_twistCoarseOperatorC_update_and_le
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hL : Odd L)
    {nbr : (Fin 3 → ZMod J) → (Fin 3 → ZMod J) → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : (Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3),
      torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 =
          torusBlockIndex (L ^ k) J x.1 ∨
        nbr (torusBlockIndex (L ^ k) J x.1)
          (torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : (Fin 3 → ZMod J) → (Fin 3 → ZMod J) → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y')
    (hwd : ∀ y, ω y y ≤ 1) (hwm : ∀ i j k, ω i k ≤ ω i j * ω j k)
    (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1)
    {h cτ 𝒮 : ℝ} (hh : 0 ≤ h)
    (hhop : ∀ (r : SignedPerm (Fin 3)) (α : s), ∑ α', ‖bondHopping γ w ρ r (Fin.last 3) α α'‖ ≤ h)
    (hcτ : 0 < cτ) (hcτ4 : cτ ≤ 1 / 4) (hθh : Real.exp cτ * h ≤ 8) (h𝒮 : 1 ≤ 𝒮)
    (hsmall : 146 * cτ * 𝒮 ≤ 1 / 2)
    (hF₀ : ∀ θ : Fin 3 → ℝ, IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J)
      ((L ^ k : ℕ) : ℝ)⁻¹ b μ (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
      (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ))).det)
    (hS₀ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm ω
      (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s ↦
        torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
      (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
        (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
        (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)))⁻¹ : ℝ) ≤ 𝒮)
    (ν : Fin 3) {θ : Fin 3 → ℂ} (hθ : ∀ μ, |(θ μ).im| ≤ cτ * J) :
    ∃ D' : Matrix ((Fin 3 → ZMod J) × s) ((Fin 3 → ZMod J) × s) ℂ,
      HasDerivAt (fun t ↦ twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ
        (Function.update θ ν t)) D' (θ ν) ∧
      (blockMajorantNorm ω Prod.fst Prod.fst D' : ℝ) ≤ enlargedDerivConst 𝒮 * (1 / J) := by
  obtain ⟨hF, hS⟩ := isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_le p γ w ρ b μ
    hw hb0 hb1 hL hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hh hhop hcτ hcτ4 hθh (by linarith) hsmall
    hF₀ hS₀ hθ
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (Odd.pos hL) k
  have hJ : (0 : ℝ) < J := by exact_mod_cast NeZero.pos J
  have hN : ((L ^ k * J : ℕ) : ℝ) = ((L ^ k : ℕ) : ℝ) * J := by push_cast; ring
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := inv_pos.2 hLk
  have hLk1 : (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos (Odd.pos hL) k).ne'
  have hexp : Real.exp (cτ * J / ((L ^ k * J : ℕ) : ℝ)) ≤ Real.exp cτ := by
    rw [hN, show cτ * J / (((L ^ k : ℕ) : ℝ) * J) = ((L ^ k : ℕ) : ℝ)⁻¹ * cτ by field_simp]
    exact Real.exp_le_exp.2 (mul_le_of_le_one_left hcτ.le (inv_le_one_of_one_le₀ hLk1))
  have hph : ((2 : ℕ) + 1 : ℝ) * (cτ * J) / (2 * J) = 3 * cτ / 2 := by
    field_simp
    norm_num
  set θ0 : Fin 3 → ℂ := Function.update θ ν 0 with hθ0
  set e : Fin 3 → ℂ := Pi.single ν 1 with he
  have hupd : ∀ t : ℂ, θ0 + t • e = Function.update θ ν t := fun t ↦ funext fun μ ↦ by
    by_cases hμ : μ = ν
    · subst hμ
      simp [hθ0, he]
    · simp [hθ0, he, Function.update_of_ne hμ, Pi.single_eq_of_ne hμ]
  have hθν : θ0 + (θ ν) • e = θ := by rw [hupd, Function.update_eq_self]
  have hen : ∀ μ, ‖e μ‖ ≤ 1 := fun μ ↦ by
    by_cases hμ : μ = ν
    · subst hμ
      simp [he]
    · simp [he, Pi.single_eq_of_ne hμ]
  have key := exists_hasDerivAt_coarseOperatorC_and_blockMajorantNorm_le p γ w ρ
    (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ hw hη hb0 hb1 hnbr hnbr6 hnbr6' hwd hwm
    hwn (z := constantLinkC fun μ' ↦ θ0 μ' / ((L ^ k * J : ℕ) : ℂ))
    (c := fun l ↦ e (linkEquiv.symm l).2 / ((L ^ k * J : ℕ) : ℂ) * Complex.I)
    (ε := 1 / J) (εc := 1 / ((L ^ k * J : ℕ) : ℝ)) (θ := Real.exp cτ) (𝔦 := cτ)
    (by positivity) (Real.exp_pos _).le hh hθh hcτ4 (fun x ↦ norm_bondChargeC_twist_le p hen x _)
    (le_of_eq ?_) hhop (twistBlockPhase L k J θ0) (U := fun T x ↦ Units.mk0 (Complex.exp (T *
      ((∑ μ', e μ' / ((L ^ k * J : ℕ) : ℂ) *
        (blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) μ' : ℂ)) * Complex.I)))
      (Complex.exp_ne_zero _))
    (fun x ↦ (∑ μ', e μ' / ((L ^ k * J : ℕ) : ℂ) *
      (blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) μ' : ℂ)) * Complex.I) (fun r x ↦ rfl)
    (fun x ↦ ?_) (θ ν) (fun x _ ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) h𝒮 ?_ ?_
  · obtain ⟨D', hD', hbd⟩ := key
    refine ⟨D', ?_, by simpa only [enlargedDerivConst] using hbd⟩
    open scoped Matrix.Norms.Elementwise in
    refine hD'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [twistCoarseOperatorC]
    rw [← hupd t, constantLinkC_add_smul, twistBlockPhase_add_smul]
  · rw [hN]
    field_simp
  · have hd := norm_twistPhaseCharge_le (k := k) (J := J) hL hen x
    refine hd.trans (le_of_eq ?_)
    field_simp
    norm_num
  · rw [← constantLinkC_add_smul _ θ0 e (θ ν), hθν]
    exact (norm_bondPhaseC_constantLinkC_le p hθ x _).trans hexp
  · rw [← twistBlockPhase_add_smul θ0 e (θ ν), hθν]
    have h1 := (norm_twistBlockPhase_le (k := k) (J := J) hL hθ x).1
    rwa [hph] at h1
  · rw [← twistBlockPhase_add_smul θ0 e (θ ν), hθν]
    have h1 := (norm_twistBlockPhase_le (k := k) (J := J) hL hθ x).2
    rwa [hph] at h1
  · rw [← constantLinkC_add_smul _ θ0 e (θ ν), ← twistBlockPhase_add_smul θ0 e (θ ν), hθν]
    exact hF
  · rw [← constantLinkC_add_smul _ θ0 e (θ ν), ← twistBlockPhase_add_smul θ0 e (θ ν), hθν]
    exact hS

open scoped Matrix.Norms.L2Operator in
/-- **The derivative bound of `prop:term-block-twist`** `‖∂_{θ_ν} D_k(c_θ)‖_op ≤ 2C_K'/ℓ`,
`ℓ = J`, `C_K' = 1328 𝒮²` (QED3.tex 31a47c5 L14757–14761: eq:interacting-matrix-norms and
eq:interacting-enlarged-derivative at `ε_B = 1/ℓ`), for four-component coarse spinors, in the
setting of `exists_hasDerivAt_twistCoarseOperatorC_update_and_le`: `‖O‖_op ≤ 2‖O‖_0 ≤ 2‖O‖_w`
(`Matrix.l2_opNorm_le_sqrt_mul_blockMajorantNorm`). A reduction to the reference bound `hS₀` at
the real twists (the source's `‖S_*‖_{γ^F/2} ≤ 𝒮` on `𝒲`, from eq:interacting-terminal-input
and the lattice sum) and to the unit-block geometry. -/
theorem norm_deriv_twistCoarseOperatorC_le
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hL : Odd L)
    {nbr : (Fin 3 → ZMod J) → (Fin 3 → ZMod J) → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : (Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3),
      torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 =
          torusBlockIndex (L ^ k) J x.1 ∨
        nbr (torusBlockIndex (L ^ k) J x.1)
          (torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : (Fin 3 → ZMod J) → (Fin 3 → ZMod J) → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y')
    (hwd : ∀ y, ω y y ≤ 1) (hwm : ∀ i j k, ω i k ≤ ω i j * ω j k)
    (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1)
    {h cτ 𝒮 : ℝ} (hh : 0 ≤ h)
    (hhop : ∀ (r : SignedPerm (Fin 3)) (α : s), ∑ α', ‖bondHopping γ w ρ r (Fin.last 3) α α'‖ ≤ h)
    (hcτ : 0 < cτ) (hcτ4 : cτ ≤ 1 / 4) (hθh : Real.exp cτ * h ≤ 8) (h𝒮 : 1 ≤ 𝒮)
    (hsmall : 146 * cτ * 𝒮 ≤ 1 / 2)
    (hF₀ : ∀ θ : Fin 3 → ℝ, IsUnit (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J)
      ((L ^ k : ℕ) : ℝ)⁻¹ b μ (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
      (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ))).det)
    (hS₀ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm ω
      (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s ↦
        torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
      (blockedOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
        (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
        (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)))⁻¹ : ℝ) ≤ 𝒮)
    (hs4 : Fintype.card s = 4) (ν : Fin 3) {θ : Fin 3 → ℂ} (hθ : ∀ μ, |(θ μ).im| ≤ cτ * J) :
    ‖Matrix.of fun a c ↦ deriv (fun z ↦ twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ
      (Function.update θ ν z) a c) (θ ν)‖ ≤ 2 * enlargedDerivConst 𝒮 / J := by
  obtain ⟨D', hD', hbd⟩ := exists_hasDerivAt_twistCoarseOperatorC_update_and_le p γ w ρ b μ hw
    hb0 hb1 hL hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hh hhop hcτ hcτ4 hθh h𝒮 hsmall hF₀ hS₀ ν hθ
  have hent : (Matrix.of fun a c ↦ deriv (fun z ↦ twistCoarseOperatorC p γ w ρ
      ((L ^ k : ℕ) : ℝ)⁻¹ b μ (Function.update θ ν z) a c) (θ ν)) = D' := by
    ext a c
    rw [Matrix.of_apply]
    exact ((hasDerivAt_pi.1 ((hasDerivAt_pi.1 hD') a)) c).deriv
  rw [hent]
  have hfib : ∀ y : Fin 3 → ZMod J, #{a : (Fin 3 → ZMod J) × s | a.1 = y} ≤ 4 := fun y ↦ by
    rw [← hs4, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn Prod.snd (fun a _ ↦ Finset.mem_univ _) ?_
    intro a ha a' ha' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ha'
    exact Prod.ext (ha.trans ha'.symm) heq
  refine (Matrix.l2_opNorm_le_sqrt_mul_blockMajorantNorm hw1 (q := Prod.fst) hfib D').trans ?_
  have h2 : √((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2]
  calc 2 * (blockMajorantNorm ω Prod.fst Prod.fst D' : ℝ) ≤
        2 * (enlargedDerivConst 𝒮 * (1 / J)) := by linarith
    _ = 2 * enlargedDerivConst 𝒮 / J := by ring

end TwistDeriv

end AffineSignedPerm

/-! ### The printed radius and the reference bound from the terminal input -/

namespace AbelianGauge

/-- **The radius of the enlarged domain** `c_τ = min{1/8, μ₋/48, (292 𝒮)⁻¹}` (QED3.tex 31a47c5
L17677). -/
def enlargedRadiusConst (μm 𝒮 : ℝ) : ℝ :=
  min (1 / 8) (min (μm / 48) (292 * 𝒮)⁻¹)

/-- `c_τ > 0`, `c_τ ≤ 1/8`, `c_τ ≤ μ₋/48` and `146 c_τ 𝒮 ≤ 1/2` for `μ₋ > 0`, `𝒮 > 0`
(QED3.tex 31a47c5 L17677, L17694). -/
theorem enlargedRadiusConst_bounds {μm 𝒮 : ℝ} (hμm : 0 < μm) (h𝒮 : 0 < 𝒮) :
    0 < enlargedRadiusConst μm 𝒮 ∧ enlargedRadiusConst μm 𝒮 ≤ 1 / 8 ∧
      enlargedRadiusConst μm 𝒮 ≤ μm / 48 ∧ 146 * enlargedRadiusConst μm 𝒮 * 𝒮 ≤ 1 / 2 := by
  unfold enlargedRadiusConst
  refine ⟨lt_min (by norm_num) (lt_min (by positivity) (by positivity)), min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  have h : min (1 / 8) (min (μm / 48) (292 * 𝒮)⁻¹) ≤ (292 * 𝒮)⁻¹ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h' : 146 * min (1 / 8) (min (μm / 48) (292 * 𝒮)⁻¹) * 𝒮 ≤ 146 * (292 * 𝒮)⁻¹ * 𝒮 := by
    gcongr
  refine h'.trans (le_of_eq ?_)
  field_simp
  norm_num

/-- **The reference bound from the terminal input** (QED3.tex 31a47c5 L17440–17447): if the
block majorant of `S` decays as `|S|(y, y') ≤ C^F e^{-γ^F d(y, y')}` on the unit torus
`(ℤ/J)³` with the periodic sup distance (eq:interacting-terminal-input), `0 < γ^F ≤ 12` and
`C^F ≥ 0`, then `‖S‖_{γ^F/2} ≤ C^F (24/γ^F)³ = 𝒮` (the lattice sum
`LatticeGauge.sum_exp_neg_mul_torusSupDist_le` at rate `γ^F/2`). -/
theorem blockMajorantNorm_le_responseScaleConst {m n R : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup R] {J : ℕ} [NeZero J] {p : m → Fin 3 → ZMod J}
    {q : n → Fin 3 → ZMod J} {S : Matrix m n R} {CF γF : ℝ} (hγF : 0 < γF) (hγF12 : γF ≤ 12)
    (hCF : 0 ≤ CF)
    (hS : ∀ y y', blockMajorant p q S y y' ≤
      CF * Real.exp (-(γF * (ZMod.torusSupDist y y' : ℝ)))) :
    (blockMajorantNorm (expWeight (γF / 2) fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) p q S :
      ℝ) ≤ responseScaleConst CF γF := by
  have hκ : 0 ≤ (24 / γF) ^ 3 := by positivity
  have hhalf : γF - γF / 2 = γF / 2 := by ring
  have h24 : (12 / (γF / 2)) ^ 3 = (24 / γF) ^ 3 := by
    congr 1
    field_simp
    norm_num
  have hrow : ∀ y : Fin 3 → ZMod J, ∑ y', Real.exp (-((γF - γF / 2) *
      (ZMod.torusSupDist y y' : ℝ))) ≤ ((24 / γF) ^ 3).toNNReal := fun y ↦ by
    rw [Real.coe_toNNReal _ hκ, hhalf, ← h24]
    exact LatticeGauge.sum_exp_neg_mul_torusSupDist_le y (by positivity) (by linarith)
  have hcol : ∀ y' : Fin 3 → ZMod J, ∑ y, Real.exp (-((γF - γF / 2) *
      (ZMod.torusSupDist y y' : ℝ))) ≤ ((24 / γF) ^ 3).toNNReal := fun y' ↦ by
    simpa only [ZMod.torusSupDist_comm _ y'] using hrow y'
  have h := blockMajorantNorm_expWeight_le_of_le (c := CF.toNNReal) (a := γF) (b := γF / 2)
    (fun y y' ↦ by rw [Real.coe_toNNReal _ hCF]; exact hS y y') hrow hcol
  have h' := NNReal.coe_le_coe.2 h
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hCF, Real.coe_toNNReal _ hκ] at h'
  exact h'

end AbelianGauge

/-! ### `prop:term-block-twist` at the source's chamber data -/

namespace AffineSignedPerm

open CubicalCell LatticeGauge AbelianGauge

section Source

variable {L k J : ℕ} [NeZero L] [NeZero J] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J)))

/-- BASE POINT: `twistCoarseOperatorC 0` is the PERIODIC operator; the print's D_k is antiperiodic
(l.949, l.9056–9058, l.14568–14570); READING, not compiled: the print's D_k(c_θ) is this operator at
θ+π𝟙; this statement bounds the print's R^tw_{θ−π𝟙}/R^tw_{−π𝟙}; the print's ratio is
`abs_log_twistCoarseRatio_antiperiodic_le_of_terminalInput` (2C_D).
**`prop:term-block-twist`, the coarse twist bound, at the source's chamber data, as a reduction
to the terminal input at the real twists** (QED3.tex 31a47c5 L14742–14794): Pauli spins doubled to
`γ_μ = diag(σ_μ, -σ_μ)`, the standard weights `(6, 6√2, 6√2, 6)` and `ρ = 1/2` (L732–733,
L949–951), odd `L > 1`, `k ≥ 1`, the running penalty `b = (1 - L⁻¹)/(1 - L⁻ᵏ)`, mesh `L⁻ᵏ`,
`0 < μ₋ ≤ μ ≤ 1`, `0 < γ^F ≤ 1` and `𝒮 = C^F (24/γ^F)³ ≥ 1` (L17440), at the printed
`c_τ = min{1/8, μ₋/48, (292𝒮)⁻¹}` (L17677), `C_K' = 1328 𝒮²` (L17678),
`g₁ = b₋⁻¹ + 4/μ₋`, `b₋ = 1 - L⁻¹` (L14721–14725) and `C_D = 128 g₁ C_K'/(1 - e^{-c_τ})³`
(L14794): if at every real twist the physical fine propagator `S_*(c_θ) = F(c_θ)⁻¹` satisfies
eq:interacting-terminal-input `|S_*|(y, y') ≤ C^F e^{-γ^F d(y, y')}` (unit blocks, periodic sup
distance, L17409–17413), then for real `θ`, `|log (det D_k(c_θ) / det D_k(0))| ≤ C_D J² e^{-c_τ J}`.
Proved here: `‖∂_{θ_ν} D_k(c_θ)‖_op ≤ 2C_K'/J` on the strip (`norm_deriv_twistCoarseOperatorC_le`:
Neumann enlargement, derivative majorants at `ε_B = 1/J`, eq:interacting-matrix-norms), the
lattice sum, the unit-block geometry, the photon hop rows `9/2` (so `√(h h') = 9/2 ≤ 12`), the
smallness conditions from the printed `c_τ`, and the inputs of
`abs_log_det_twistCoarseOperatorC_div_le_twistDetConst`. NOT the source statement: the terminal
input `hS` (eq:global-propagator-bounds at `y = ∞`, the calibration of `C^F`, `γ^F`, `a'`) is a
hypothesis (Divergences QED3-ORDERED-CALIBRATION). -/
theorem abs_log_det_twistCoarseOperatorC_div_le_of_terminalInput (hL : 1 < L) (hLodd : Odd L)
    (hk : 1 ≤ k) (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1) {μ μm : ℝ} (hμm : 0 < μm)
    (hμmμ : μm ≤ μ) (hμ1 : μ ≤ 1) {CF γF : ℝ} (hγF : 0 < γF) (hγF1 : γF ≤ 1)
    (h𝒮 : 1 ≤ responseScaleConst CF γF)
    (hS : ∀ (θ : Fin 3 → ℝ) (y y' : Fin 3 → ZMod J), blockMajorant
      (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
      (blockedOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k) J)
        ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
        (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)))⁻¹ y y' ≤
        CF * Real.exp (-(γF * (ZMod.torusSupDist y y' : ℝ))))
    (θ : Fin 3 → ℝ) :
    |Real.log ((twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ (fun i ↦ (θ i : ℂ))).det.re /
      (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ 0).det.re)| ≤
      twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) (enlargedDerivConst (responseScaleConst CF γF))
        (enlargedRadiusConst μm (responseScaleConst CF γF)) * (J : ℝ) ^ 2 *
        Real.exp (-(enlargedRadiusConst μm (responseScaleConst CF γF) * J)) := by
  have h𝒮0 : 0 < responseScaleConst CF γF := by linarith
  obtain ⟨hcτ0, hcτ8, hcτμ, hcτ𝒮⟩ := enlargedRadiusConst_bounds hμm h𝒮0
  have hμ : 0 < μ := hμm.trans_le hμmμ
  have hCF : 0 ≤ CF := by
    have h24 : (0 : ℝ) < (24 / γF) ^ 3 := by positivity
    rw [responseScaleConst] at h𝒮0
    exact (pos_of_mul_pos_left h𝒮0 h24.le).le
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hinv : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hinv1 : (L : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL1
  have hpow1 : ((L : ℝ)⁻¹) ^ k < 1 := pow_lt_one₀ hinv.le hinv1 (by omega)
  have hpow0 : 0 ≤ ((L : ℝ)⁻¹) ^ k := pow_nonneg hinv.le k
  have hpow : ((L : ℝ)⁻¹) ^ k ≤ (L : ℝ)⁻¹ := pow_le_of_le_one hinv.le hinv1.le (by omega)
  have hb0 : 0 ≤ (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k) :=
    div_nonneg (by linarith) (by linarith)
  have hb1 : (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hbm : 1 - (L : ℝ)⁻¹ ≤ (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < L) k
  have hLk1 : (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos (by omega : 0 < L) k).ne'
  have hΓh : ∀ ν, (fromBlocks (pauli ν) 0 0 (-pauli ν)).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hw3 : |(![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (Fin.last 3)| / 2 *
      (|(1 / 2 : ℝ)| + 1) = 9 / 2 := by
    norm_num [Fin.last]
  have hhop : ∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2), ∑ α',
      ‖bondHopping (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) r (Fin.last 3) α α'‖ ≤ 9 / 2 :=
    fun r α ↦ (sum_norm_bondHopping_last_le_of_rows
      (fun μ a ↦ (sum_norm_fromBlocks_pauli_apply μ a).le) _ _ r α).trans hw3.le
  have hhop' : ∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2), ∑ α',
      ‖bondHopping (fun ν ↦ -(fromBlocks (pauli ν) 0 0 (-pauli ν))ᵀ)
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) r (Fin.last 3) α α'‖ ≤ 9 / 2 :=
    fun r α ↦ (sum_norm_bondHopping_last_le_of_rows
      (fun μ a ↦ (sum_norm_neg_transpose_fromBlocks_pauli_apply μ a).le) _ _ r α).trans hw3.le
  have hH : √((9 / 2 : ℝ) * (9 / 2)) = 9 / 2 := Real.sqrt_mul_self (by norm_num)
  obtain ⟨hsR, hsm, hph⟩ := twistSmallness_of_le (M := ((L ^ k : ℕ) : ℝ))
    (H := √((9 / 2 : ℝ) * (9 / 2))) hLk1 hb0 hb1 (Real.sqrt_nonneg _) hμ hcτ0 hcτ8
    (by rw [hH]; nlinarith)
  have hg1 : ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k))⁻¹ + 4 / μ ≤
      (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm :=
    add_le_add (inv_anti₀ (by linarith) hbm) (div_le_div_of_nonneg_left (by norm_num) hμm hμmμ)
  have hexp8 : Real.exp (enlargedRadiusConst μm (responseScaleConst CF γF)) * (9 / 2) ≤ 8 := by
    have h := Real.abs_exp_sub_one_le (x := enlargedRadiusConst μm (responseScaleConst CF γF))
      (by rw [abs_of_pos hcτ0]; linarith)
    rw [abs_of_pos hcτ0] at h
    have h' := le_abs_self (Real.exp (enlargedRadiusConst μm (responseScaleConst CF γF)) - 1)
    nlinarith
  have hF₀ : ∀ θ' : Fin 3 → ℝ, IsUnit (blockedOperatorC p
      (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
      (1 / 2) (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹
      ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
      (constantLinkC fun ν ↦ (θ' ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
      (twistBlockPhase L k J fun ν ↦ (θ' ν : ℂ))).det := fun θ' ↦
    isUnit_det_blockedOperatorC_twist p _ _ _ _ _ μ hΓh (by norm_num)
      (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard (inv_pos.2 hLk) hb0
      hLodd (θ := fun ν ↦ (θ' ν : ℂ)) (t := 0) (fun ν ↦ by simp) (by norm_num) (by norm_num)
      hhop hhop' (by simpa using hμ)
  have hS₀ : ∀ θ' : Fin 3 → ℝ, (blockMajorantNorm
      (expWeight (γF / 2) fun y y' : Fin 3 → ZMod J ↦ (ZMod.torusSupDist y y' : ℝ))
      (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
      (blockedOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k) J)
        ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (constantLinkC fun ν ↦ (θ' ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
        (twistBlockPhase L k J fun ν ↦ (θ' ν : ℂ)))⁻¹ : ℝ) ≤ responseScaleConst CF γF :=
    fun θ' ↦ blockMajorantNorm_le_responseScaleConst hγF (by linarith) hCF (hS θ')
  have hw1 : ∀ y y' : Fin 3 → ZMod J,
      1 ≤ expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y y' :=
    fun y y' ↦ one_le_expWeight (by positivity) (Nat.cast_nonneg _)
  have hwd : ∀ y : Fin 3 → ZMod J,
      expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) y y ≤ 1 := fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, ZMod.torusSupDist_self]
    simp
  have hwm : ∀ i j l : Fin 3 → ZMod J,
      expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) i l ≤
        expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) i j *
          expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) j l :=
    expWeight_le_mul (by positivity) fun x y z ↦ by
      exact_mod_cast ZMod.torusSupDist_triangle x y z
  have hwn : ∀ z z' : Fin 3 → ZMod J, (∃ μ, z' = z + Pi.single μ 1 ∨ z = z' + Pi.single μ 1) →
      (expWeight (γF / 2) (fun y y' ↦ (ZMod.torusSupDist y y' : ℝ)) z z' : ℝ) ≤
        Real.exp 1 := fun z z' h ↦ by
    rw [coe_expWeight]
    refine Real.exp_le_exp.2 ?_
    have h1 : (ZMod.torusSupDist z z' : ℝ) ≤ 1 := by
      exact_mod_cast torusSupDist_le_one_of_faceNeighbour h
    have h0 : (0 : ℝ) ≤ ZMod.torusSupDist z z' := Nat.cast_nonneg _
    nlinarith
  refine abs_log_det_twistCoarseOperatorC_div_le_twistDetConst p isHermitian_pauli
    pauli_mul_add_pauli_mul sum_smul_bondDirection_standard (by norm_num) standardWeights_pos hL
    hLodd hk hp hμ hμ1 (Fintype.card_fin 2) hcτ0 (by norm_num) (by norm_num) hhop hhop' hsR hsm
    hph hg1 (fun ν θ' hθ' ↦ ?_) θ
  exact norm_deriv_twistCoarseOperatorC_le p _ _ _ _ μ sum_smul_bondDirection_standard hb0 hb1
    hLodd (nbr := fun z z' ↦ ∃ μ, z' = z + Pi.single μ 1 ∨ z = z' + Pi.single μ 1)
    (torusBlockIndex_chamberNeighbor_last hp) card_filter_faceNeighbour_le
    card_filter_faceNeighbour_le' hw1 hwd hwm hwn (by norm_num) hhop hcτ0 (by linarith) hexp8 h𝒮
    hcτ𝒮 hF₀ hS₀ (by simp) ν fun μ' ↦ (hθ' μ').le

end Source

end AffineSignedPerm
