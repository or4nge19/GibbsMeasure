/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PrimitiveRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedPrimitivePolymer
public import GibbsMeasure.Model.LatticeGauge.RegularClass
public import GibbsMeasure.Model.ChamberDirac.WeakenedHolderGauge
public import GibbsMeasure.Model.ChamberDirac.WeakenedFamiliesGauge

/-!
# The first contour family on the local Dirac primitives

NLM1 Proposition 5.4, the bound on `G₁(s, X) = C_{r₁} ⟨Ψ̄, M_k(X, B + t Z) Ψ⟩` from the polymer
family `M_k(X, ·)` of local Dirac primitives (W111's identification: `X ↦ Z` the identity,
`X' = cubeNeighbours`, `AbelianGauge.Polymer.sum_blockMajorant_le_exp_neg_size`):

* `Matrix.sum_norm_apply_le_sum_blockMajorant`: a row sum is at most the sum of the block
  majorants of its block row; `Matrix.sum_norm_apply_le_mul_of_blockMajorant_le` (kernel
  summation): a block majorant `K e^{-ϑ d}` gives rows at most `K c_γ`, `c_γ` bounding the rows
  of `e^{-ϑ d}`.
* `cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero`: a site in the support of the
  partition function `h_k` of the cube `k` lies in one of the cubes around `k`.
* `weightedCoeffNorm_gaussianForm_diracPrimitive_sub_le`: if along the disc `|t| < r₁` the entries
  of `M(X)(t)` are holomorphic, the block majorants obey the walk bound
  `|M(Z)(t)|(y, y') ≤ K e^{-κ_w #Z} e^{-ϑ d_Y(y, y')}` (`exists_weakenedFamiliesC_spec` with the
  weakening radius `r = e^{κ_w}`, `κ_w = κ + κ₀ + 3`), a nonzero entry forces a connected `X`, and
  rows live over the unit blocks of the cubes of `X` (at most `M³` per cube, `|s| ≤ 4` spins), then
  `‖G₁(X)‖ ≤ e^{1/4 - 5ε} e^{-κ d_M(X)}` under
  `16 c_X c_γ C_w C_T² M³ e^{ε/2} ≤ 1`, `C_w = K e^{-κ_w}`.
* `weightedCoeffNorm_gaussianForm_weakenedDiracPrimitive_sub_le`: that bound for NLM1's local Dirac
  primitives `M_k(X, A t)` at the source's coarse phases `U_{A t}` (`M = R⁻¹ M̂ R` in the moving
  frame `R = diag(U_{A t})`, the frame factor `ρ_c²` in `C_w`).

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex`), §5.2 (eq:rgnl-G1) and §5.3
  (eq:rgnl-M-bound, Proposition 5.4).
-/

@[expose] public section

noncomputable section

open Finset Matrix Metric ExteriorAlgebra
open scoped NNReal

/-- **A row sum is at most the sum of the block majorants of its block row.** -/
theorem Matrix.sum_norm_apply_le_sum_blockMajorant {m n' Y R : Type*} [Fintype m] [Fintype n']
    [Fintype Y] [DecidableEq Y] [SeminormedAddCommGroup R] {p : m → Y} {q : n' → Y}
    (A : Matrix m n' R) (a : m) :
    ∑ b, ‖A a b‖ ≤ ∑ y', blockMajorant p q A (p a) y' := by
  rw [← Finset.sum_fiberwise Finset.univ q (fun b ↦ ‖A a b‖)]
  refine Finset.sum_le_sum fun y' _ ↦ ?_
  unfold blockMajorant
  have ha : a ∈ univ.filter (fun a' ↦ p a' = p a) := by simp
  have h2 := le_sup (f := fun a' ↦ ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a' b‖₊) ha
  have e : (∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖ : ℝ) =
      ((∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖₊ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sum]
    simp only [coe_nnnorm]
  rw [e]
  exact_mod_cast h2

/-- **Kernel summation**: if the block majorant of `A` is at most `K e^{-ϑ d(y, y')}`, `0 ≤ K`, and
the rows of `e^{-ϑ d}` are at most `c_γ`, the rows of `A` are at most `K c_γ`. -/
theorem Matrix.sum_norm_apply_le_mul_of_blockMajorant_le {m n' Y R : Type*} [Fintype m]
    [Fintype n'] [Fintype Y] [DecidableEq Y] [SeminormedAddCommGroup R] {p : m → Y} {q : n' → Y}
    {A : Matrix m n' R} {K ϑ cγ : ℝ} {d : Y → Y → ℝ} (hK : 0 ≤ K)
    (hA : ∀ y y', blockMajorant p q A y y' ≤ K * Real.exp (-(ϑ * d y y')))
    (hcγ : ∀ y, ∑ y', Real.exp (-(ϑ * d y y')) ≤ cγ) (a : m) :
    ∑ b, ‖A a b‖ ≤ K * cγ :=
  (Matrix.sum_norm_apply_le_sum_blockMajorant A a).trans <|
    (sum_le_sum fun y' _ ↦ hA _ y').trans <| by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hcγ _) hK

namespace LatticeGauge

open AffineSignedPerm

/-- **The support of a partition function lies in the cubes around its cube**: if
`h_k(x) ≠ 0` (`cosCubePartition`, cubes of side `s`, `s N = n`), the cube of `x` is one of
the `3^d` cubes around `k`. -/
theorem cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {n s N : ℕ} [NeZero n] [NeZero N] (hn : s * N = n) (hs : 0 < s)
    {k : ι → ZMod N} {x : ι → ZMod n} (h : cosCubePartition s k x ≠ 0) :
    cubeIndex s N x ∈ cubeNeighbours k := by
  rw [cubeNeighbours, Fintype.mem_piFinset]
  intro μ
  refine val_div_mem_of_circleDist_add_lt hn hs ?_
  have hlt := lt_of_cosCubePartition_ne_zero s hs k h μ
  have h2 : ((s / 2 : ℕ) : ℝ) ≤ s / 2 := by
    rw [le_div_iff₀ two_pos]
    exact_mod_cast Nat.div_mul_le_self s 2
  have h3 : ((circleDist (x μ - (cubeCorner s n (k μ) + ((s / 2 : ℕ) : ZMod n))) + s / 2 : ℕ) :
      ℝ) < 2 * s := by
    push_cast
    linarith
  exact_mod_cast h3

/-- **Unit blocks inside the cubes** (witness of `cube ∘ β₁ = cubeIndex` in
`weightedCoeffNorm_gaussianForm_weakenedDiracPrimitive_sub_le`): on the torus
`(ℤ/ℓ J)^ι`, the cube of side `M` of the unit block of side `ℓ` of `x` is the cube of side `M ℓ`
of `x`. -/
theorem cubeIndex_torusBlockIndex {ι : Type*} {ℓ J K Mc : ℕ} [NeZero ℓ] [NeZero J]
    (x : ι → ZMod (ℓ * J)) :
    cubeIndex Mc K (torusBlockIndex ℓ J x) = cubeIndex (Mc * ℓ) K x := by
  funext μ
  simp only [cubeIndex, torusBlockIndex]
  have hlt : (x μ).val / ℓ < J :=
    (Nat.div_lt_iff_lt_mul (NeZero.pos ℓ)).2 ((ZMod.val_lt (x μ)).trans_eq (mul_comm ℓ J))
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.div_div_eq_div_mul, mul_comm ℓ Mc]

/-- **`M^d` unit sites per cube** (witness of the count `≤ M³` of
`weightedCoeffNorm_gaussianForm_weakenedDiracPrimitive_sub_le`): a cube of side `M` of the
torus `(ℤ/M K)^ι` has at most `M^d` sites. -/
theorem card_filter_cubeIndex_eq_le {ι : Type*} [Fintype ι] [DecidableEq ι] {Mc K : ℕ}
    [NeZero (Mc * K)] (c : ι → ZMod K) :
    #(univ.filter fun y : ι → ZMod (Mc * K) ↦ cubeIndex Mc K y = c) ≤ Mc ^ Fintype.card ι := by
  classical
  have hsub : (univ.filter fun y : ι → ZMod (Mc * K) ↦ cubeIndex Mc K y = c) ⊆
      Fintype.piFinset fun μ ↦ univ.filter fun t : ZMod (Mc * K) ↦
        (((t.val / Mc : ℕ)) : ZMod K) = c μ := by
    intro y hy
    rw [mem_filter] at hy
    rw [Fintype.mem_piFinset]
    intro μ
    rw [mem_filter]
    exact ⟨mem_univ _, congrFun hy.2 μ⟩
  have h1 : ∀ μ, #(univ.filter fun t : ZMod (Mc * K) ↦ (((t.val / Mc : ℕ)) : ZMod K) = c μ) ≤
      Mc := by
    intro μ
    refine (card_le_card_of_injOn (fun t ↦ t.val % Mc) (fun t _ ↦ ?_) ?_).trans (card_range Mc).le
    · rcases Nat.eq_zero_or_pos Mc with h0 | h0
      · exact absurd (NeZero.ne (Mc * K)) (by simp [h0])
      · exact mem_range.2 (Nat.mod_lt _ h0)
    · intro t ht t' ht' he
      have hK : ∀ u : ZMod (Mc * K), u.val / Mc < K := fun u ↦ by
        rcases Nat.eq_zero_or_pos Mc with h0 | h0
        · exact absurd (NeZero.ne (Mc * K)) (by simp [h0])
        · exact (Nat.div_lt_iff_lt_mul h0).2 ((ZMod.val_lt u).trans_eq (mul_comm Mc K))
      have hq : t.val / Mc = t'.val / Mc := by
        have e1 := (mem_filter.1 ht).2
        have e2 := (mem_filter.1 ht').2
        have e3 : ((t.val / Mc : ℕ) : ZMod K) = ((t'.val / Mc : ℕ) : ZMod K) := e1.trans e2.symm
        have hv := congrArg ZMod.val e3
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hK t),
          Nat.mod_eq_of_lt (hK t')] at hv
      apply ZMod.val_injective
      simp only at he
      rw [← Nat.div_add_mod t.val Mc, ← Nat.div_add_mod t'.val Mc, hq, he]
  calc #(univ.filter fun y : ι → ZMod (Mc * K) ↦ cubeIndex Mc K y = c)
      ≤ #(Fintype.piFinset fun μ ↦ univ.filter fun t : ZMod (Mc * K) ↦
          (((t.val / Mc : ℕ)) : ZMod K) = c μ) := card_le_card hsub
    _ = ∏ μ, #(univ.filter fun t : ZMod (Mc * K) ↦ (((t.val / Mc : ℕ)) : ZMod K) = c μ) :=
        Fintype.card_piFinset _
    _ ≤ ∏ _μ : ι, Mc := prod_le_prod fun μ _ ↦ h1 μ
    _ = Mc ^ Fintype.card ι := by rw [prod_const, card_univ]

end LatticeGauge

namespace AbelianGauge.Polymer

variable {K : ℕ} {Y s : Type*} [Fintype Y] [DecidableEq Y] [Fintype s]

/-- **The rows of a polymer primitive** (NLM1's derivation of eq:rgnl-M-bound): from the walk
bound `|M(Z)|(y, y') ≤ K r^{-#Z} e^{-ϑ d_Y(y, y')}` of the block majorants and
`∑_{y'} e^{-ϑ d_Y(y, y')} ≤ c_γ`, every row of `M(X)`, `X` connected, has sum at most
`K r⁻¹ c_γ e^{-(log r) d_M(X)}`. -/
theorem sum_norm_apply_le_exp_neg_size {Mk : Finset (Fin 3 → ZMod K) → Matrix (Y × s) (Y × s) ℂ}
    {Kc ϑ r cγ : ℝ} {dY : Y → Y → ℝ} (hK : 0 ≤ Kc) (hr : 1 ≤ r)
    (hM : ∀ (Z : Finset (Fin 3 → ZMod K)) y y', blockMajorant Prod.fst Prod.fst (Mk Z) y y' ≤
      Kc / r ^ Z.card * Real.exp (-(ϑ * dY y y')))
    (hcγ : ∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ) {X : Finset (Fin 3 → ZMod K)}
    (hX : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected) (i : Y × s) :
    ∑ j, ‖Mk X i j‖ ≤ Kc * r⁻¹ * Real.exp (-Real.log r * size K X) * cγ :=
  (Matrix.sum_norm_apply_le_sum_blockMajorant (p := Prod.fst) (q := Prod.fst) _ i).trans
    (sum_blockMajorant_le_exp_neg_size hK hr hM hcγ hX i.1)

omit [DecidableEq Y] in
/-- **The rows over the cubes of `X`**: at most `|s| M³ |X|` chamber labels, `|s| ≤ 4`. -/
theorem card_filter_cube_mem_le (cube : Y → Fin 3 → ZMod K) {M : ℝ} (hM : 0 ≤ M)
    (hcube : ∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) (hs4 : Fintype.card s ≤ 4)
    (X : Finset (Fin 3 → ZMod K)) :
    (#(univ.filter fun i : Y × s ↦ cube i.1 ∈ X) : ℝ) ≤ 4 * M ^ 3 * X.card := by
  have e : (univ.filter fun i : Y × s ↦ cube i.1 ∈ X) =
      (univ.filter fun y ↦ cube y ∈ X) ×ˢ (univ : Finset s) := by
    ext ⟨y, σ⟩
    simp
  have hY : (#(univ.filter fun y ↦ cube y ∈ X) : ℝ) ≤ X.card * M ^ 3 := by
    rw [card_eq_sum_card_fiberwise (s := univ.filter fun y ↦ cube y ∈ X) (f := cube) (t := X)
      fun y hy ↦ (mem_filter.1 hy).2]
    push_cast
    calc ∑ c ∈ X, (#((univ.filter fun y ↦ cube y ∈ X).filter fun y ↦ cube y = c) : ℝ)
        ≤ ∑ _c ∈ X, M ^ 3 := sum_le_sum fun c _ ↦ le_trans (by
          exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))) (hcube c)
      _ = X.card * M ^ 3 := by rw [sum_const, nsmul_eq_mul]
  rw [e, card_product, card_univ, Nat.cast_mul]
  have hs : (Fintype.card s : ℝ) ≤ 4 := by exact_mod_cast hs4
  have hM3 : 0 ≤ M ^ 3 := pow_nonneg hM 3
  nlinarith [Nat.cast_nonneg (α := ℝ) X.card, Nat.cast_nonneg (α := ℝ) (Fintype.card s),
    Nat.cast_nonneg (α := ℝ) #(univ.filter fun y ↦ cube y ∈ X)]

/-- **The bound on `G₁` from the polymer primitives** (NLM1 Proposition 5.4, eq:rgnl-M-bound and
the contour bound): for a family `t ↦ M(·)(t)` of polymer primitives on the disc `|t| < r₁`,
with holomorphic entries of `M(X)`, block majorants obeying the walk bound
`|M(Z)(t)|(y, y') ≤ K e^{-κ_w #Z} e^{-ϑ d_Y(y, y')}` (`κ_w = κ + κ₀ + 3`), a connected `X` as
soon as an entry of `M(X)(t)` is nonzero, and rows over the unit blocks of the cubes of `X` (at
most `M³` per cube, `|s| ≤ 4`), the contour difference of the Dirac form has weighted norm
`‖G₁(X)‖ ≤ e^{1/4 - 5ε} e^{-κ d_M(X)}` for `Ψ` of weight `C_T h_{k,1}`, under
`16 c_X c_γ C_w C_T² M³ e^{ε/2} ≤ 1` with `C_w = K e^{-κ_w}`. -/
theorem weightedCoeffNorm_gaussianForm_diracPrimitive_sub_le [LinearOrder (Y × s)]
    (Mt : ℂ → Finset (Fin 3 → ZMod K) → Matrix (Y × s) (Y × s) ℂ)
    {wt : (Y × s) ×ₗ Fin 2 → ℝ} (hwt : 0 ≤ wt) {e ε M CT Kc ϑ cγ κ κ₀ : ℝ}
    {dY : Y → Y → ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200) (hM : 1 ≤ M)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) (hw : ∀ q, wt q ≤ CT * e ^ (-1 / 4 : ℝ))
    (cube : Y → Fin 3 → ZMod K) (hcube : ∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3)
    (hs4 : Fintype.card s ≤ 4) (hK : 0 ≤ Kc) (hκ : 0 ≤ κ) (hκ₀ : 0 ≤ κ₀)
    (hMaj : ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ (Z : Finset (Fin 3 → ZMod K)) y y',
      blockMajorant Prod.fst Prod.fst (Mt t Z) y y' ≤
        Kc / Real.exp (κ + κ₀ + 3) ^ Z.card * Real.exp (-(ϑ * dY y y')))
    (hcγ : ∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ) (X : Finset (Fin 3 → ZMod K))
    (hd : ∀ i j, DifferentiableOn ℂ (fun t ↦ Mt t X i j) (ball 0 (contourRadius₁ e ε)))
    (hconn : ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ i j, Mt t X i j ≠ 0 →
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
    (hsupp : ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), ∀ i j, Mt t X i j ≠ 0 → cube i.1 ∈ X)
    (hG₁ : 16 * (sizeConst * cγ * (Kc * (Real.exp (κ + κ₀ + 3))⁻¹)) * CT ^ 2 * M ^ 3 *
      e ^ (ε / 2) ≤ 1) :
    weightedCoeffNorm (Pi.basisFun ℂ ((Y × s) ×ₗ Fin 2)) wt
        (gaussianForm (Mt 1 X) - gaussianForm (Mt 0 X)) ≤
      e ^ (1 / 4 - 5 * ε) * Real.exp (-(κ * size K X)) := by
  obtain ⟨h88, -, h41, -, -⟩ := contourRadii_le he he1 hε hε' hM hsmall
  have hr1 : 1 < contourRadius₁ e ε := by linarith
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (contourRadius₁ e ε) := mem_ball_self (by linarith)
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) (contourRadius₁ e ε) := by
    rw [mem_ball_zero_iff, norm_one]
    exact hr1
  have hRHS : 0 ≤ e ^ (1 / 4 - 5 * ε) * Real.exp (-(κ * size K X)) :=
    mul_nonneg (Real.rpow_pos_of_pos he _).le (Real.exp_pos _).le
  by_cases hX : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected
  swap
  · have hz : ∀ t ∈ ball (0 : ℂ) (contourRadius₁ e ε), Mt t X = 0 := fun t ht ↦
      Matrix.ext fun i j ↦ by_contra fun hne ↦ hX (hconn t ht i j hne)
    rw [hz 1 h1, hz 0 h0, sub_self, weightedCoeffNorm_zero]
    exact hRHS
  rcases isEmpty_or_nonempty Y with hY | hY
  · have hE : Mt 1 X = Mt 0 X := Matrix.ext fun i ↦ (IsEmpty.false i.1).elim
    rw [hE, sub_self, weightedCoeffNorm_zero]
    exact hRHS
  have hcγ0 : 0 ≤ cγ := (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans
    (hcγ (Classical.arbitrary Y))
  set r := Real.exp (κ + κ₀ + 3) with hrdef
  have hr : 1 ≤ r := Real.one_le_exp (by linarith)
  have hlog : Real.log r = κ + κ₀ + 3 := Real.log_exp _
  refine weightedCoeffNorm_gaussianForm_sub_le_contourRadius₁ (fun t ↦ Mt t X) hwt he he1 hε hε'
    hM hsmall hw hd (univ.filter fun i : Y × s ↦ cube i.1 ∈ X) (fun t ht i hi j ↦ ?_)
    (fun t ht i _ ↦ ?_) (card_filter_cube_mem_le cube (by linarith) hcube hs4 X)
    (card_le_sizeConst_mul_exp_size hX) (by norm_num [sizeConst])
    (mul_nonneg hcγ0 (mul_nonneg hK (inv_nonneg.2 (by linarith)))) hκ₀ (size_nonneg X) hG₁
  · by_contra hne
    exact hi (mem_filter.2 ⟨mem_univ _, hsupp t ht i j hne⟩)
  · refine (sum_norm_apply_le_exp_neg_size hK hr (hMaj t ht) hcγ hX i).trans (le_of_eq ?_)
    rw [hlog]
    ring_nf

section RowSupport

open AffineSignedPerm LatticeGauge

/-- **The rows and columns of a polymer primitive lie over its polymer** (the polymer-sum form of
the coarse `M(X)`, NLM1's count of `4 M³ |X|_M` rows): at the parameter cubes
`X'_k = cubeNeighbours k` (`s_c K = N`) and with unit blocks inside the cubes
(`cube ∘ β₁ = cubeIndex`), a nonzero entry `M(X)(y, y')` has both unit blocks over `X`. -/
theorem cube_mem_of_weakenedDiracPrimitive_apply_ne_zero {n : ℕ} {s : Type*} [DecidableEq s]
    [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ}
    [NeZero N] [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
    [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
    (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (sc : ℕ)
    (Γ : Matrix s s ℂ) (π : B₁ → Bc)
    (ψL : B₁ → ℂˣ) (a b : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (hNK : sc * K = N)
    (hsc : 0 < sc) (cube : B₁ → Fin (n + 1) → ZMod K)
    (hcube : ∀ x, cube (β₁ x) = cubeIndex sc K x) {X : Finset (Fin (n + 1) → ZMod K)}
    {y y' : B₁ × s}
    (h : weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ X y
      y' ≠ 0) :
    cube y.1 ∈ X ∧ cube y'.1 ∈ X := by
  obtain ⟨⟨x, hx, k, hk, hpart⟩, ⟨x', hx', k', hk', hpart'⟩⟩ :=
    exists_cosCubePartition_ne_zero_of_weakenedDiracPrimitive_apply_ne_zero γ w ρ p L ℓ₁ β₁ M sc Γ
      cubeNeighbours π ψL a b z ψ h
  refine ⟨?_, ?_⟩
  · rw [← hx, hcube x]
    exact hk (cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hNK hsc hpart)
  · rw [← hx', hcube x']
    exact hk' (cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hNK hsc hpart')

end RowSupport

section Concrete

open AffineSignedPerm LatticeGauge CubicalCell Function

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (2 + 1) → Matrix s s ℂ) (w : Fin (2 + 2) → ℝ) (ρ : ℝ)

/-- **NLM1's bound on `G₁` for the local Dirac primitives** (Proposition 5.4,
`‖G₁(s, X)‖ ≤ e^{1/4 - 5ε} e^{-κ d_M(X)}`): in three dimensions, at constants with
`WeakenedHolderGaugeBounds` (holomorphy, bounds and Hölder rows at Hölder exponent `α`; the one set
of `G₁`, `G₂`, `G₃` and `J_k^#`, `exists_weakenedFamiliesC_holder_spec_of_gauge`), the parametrix
cubes being the `M`-cubes (`X' = cubeNeighbours`, side `s_c`, `s_c K = N`) and a weakening
radius `r ≥ e^{κ_w}`, `κ_w = κ + κ₀ + 3` (the polydisc of the parameters; `r^{-#Z} ≤ e^{-κ_w #Z}`):
for a curve `t ↦ A t` holomorphic on the disc `|t| < r₁`
and within `θ₁` of a real reference `A₀` that is within `θ₀` of the local gauges
(`IsSplitGaugeRegular.exists_cellReference` on the contour of Proposition 5.1), unit blocks
inside the `M`-cubes (`cube ∘ β₁ = cubeIndex`, at most `M³` per cube, `|s| ≤ 4`) and
`∑_{y'} e^{-ϑ d_Y(y, y')} ≤ c_γ`, every polymer `X` has
`‖⟨Ψ̄, M(X)(A 1) Ψ⟩ - ⟨Ψ̄, M(X)(A 0) Ψ⟩‖ ≤ e^{1/4 - 5ε} e^{-κ d_M(X)}` under
`16 c_X c_γ C_w C_T² M³ e^{ε/2} ≤ 1`, `C_w = ρ_c² K_M e^{-κ_w}` with `K_M` the constant of the
walk bound (with the factor `r^{27}`). The primitives are at the source's fine and coarse phases
`e^{iqτ_f A}`, `e^{iqτ_c A}` (`U_A`) with `τ = τ_f + τ_c ∘ β₁` the transported map satisfying the
conditions of `WeakenedHolderGaugeBounds`, `τ_c` real of length `Λ_c`
(`AffineSignedPerm.coarseTransportMap_frame_conditions` at the source data): `M = R⁻¹ M̂ R`,
`R = diag(e^{iqτ_c A})` (`weakenedDiracPrimitive_coarsePhase`), and the frame factor
`ρ_c = e^{|q| Λ_c θ₁}` bounds `R^{±1}` (`norm_expPhaseC_le_and_norm_inv_le`), so the block majorants
gain `ρ_c²`. At `τ_c = 0`, `Λ_c = 0` the primitives are at coarse phases `1`. -/
theorem weightedCoeffNorm_gaussianForm_weakenedDiracPrimitive_sub_le {B B₁ Bc : Type*}
    [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] [LinearOrder (B₁ × s)]
    {L : ℕ} [NeZero L] {b κ α ϑ' C' CV' CC' : ℝ} (hC' : 0 ≤ C')
    (hbd : WeakenedHolderGaugeBounds γ w ρ B B₁ Bc L b κ α ϑ' C' CV' CC') :
      ∀ (N : ℕ) [NeZero N] (p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (2 + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (2 + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s)
          (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤ b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') → 0 ≤ a * b' → κ / ℓ₁ ≤ a * b' →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ π : B₁ → Bc, (∀ ψ : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) → ℂˣ,
        blockLiftUnits (s := s) (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦
          β₁ v.1) ψ * blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin (2 + 1) → ZMod N) ×
            SignedPerm (Fin (2 + 1)) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ (q : ℝ) (τ : (CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ) →ₗ[ℂ]
        ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) → ℂ))
        (ctr : (Fin (2 + 1) → ZMod N) → Fin (2 + 1) → ZMod N) (Λ : ℝ), 1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin (2 + 1) → ZMod N) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
          p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (τf : (CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ) →ₗ[ℂ]
          ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) → ℂ))
        (τc : (CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ)) (Λc : ℝ),
      (∀ A v, τ A v = τf A v + τc A (β₁ v.1)) →
      (∀ (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ) j (ε : ℝ),
        (∀ c, ‖A c‖ ≤ ε) → ‖τc A j‖ ≤ Λc * ε) →
      ∀ (A₀ : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℝ)
        (ν : (Fin (2 + 1) → ZMod K) → (Fin (2 + 1) → ZMod N) → ℝ) (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      CV' * (|q| * ((ℓ₁ + Λ) * θ₀)) * C' ≤ 1 / 2 →
      2 * |q| * (Λ * θ₁) ≤ 1 →
      ∀ (κd κ₀ : ℝ), 0 ≤ κd → 0 ≤ κ₀ → ∀ r : ℝ, Real.exp (κd + κ₀ + 3) ≤ r →
      ∀ eb : ℝ, (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ eb) → |a * b'| ≤ eb →
      2 * (Real.exp (ϑ' / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 *
          (|ρ| + 1)))) + 4 * eb * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ' * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁)))))) *
        (2 * (C' * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (2 + 3) * r ^ 27 * (CC' / sc + (Real.exp (ϑ' / ℓ₁) *
          (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1)))) +
          4 * eb * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ' * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁))))))) * (C' * ℓ₁) ≤
        1 / 2 →
      ∀ (dY : B₁ → B₁ → ℝ) (D : ℝ), (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ R : ℝ, (∀ z z', π z = π z' → dY z z' ≤ R) →
      ∀ cγ : ℝ, (∀ y, ∑ y', Real.exp (-(ϑ' * dY y y')) ≤ cγ) →
      ∀ cube : B₁ → Fin 3 → ZMod K, (∀ x, cube (β₁ x) = cubeIndex sc K x) →
      ∀ {ek ε M CT : ℝ} {wt : (B₁ × s) ×ₗ Fin 2 → ℝ}, 0 ≤ wt → 0 < ek → ek ≤ 1 → 0 ≤ ε →
      ε ≤ 1 / 200 → 1 ≤ M → 88 * M ^ 3 * ek ^ (1 / 4 - 6 * ε) ≤ 1 →
      (∀ i, wt i ≤ CT * ek ^ (-1 / 4 : ℝ)) →
      (∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) → Fintype.card s ≤ 4 →
      16 * (sizeConst * cγ * (Real.exp (|q| * (Λc * θ₁)) ^ 2 * (|a| * b' ^ 2 *
          (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) *
          (2 ^ (2 + 4) * r ^ 27 * (C' * ℓ₁))) * Real.exp (ϑ' / ℓ₁ * D)) *
          (Real.exp (κd + κ₀ + 3))⁻¹)) * CT ^ 2 * M ^ 3 * ek ^ (ε / 2) ≤ 1 →
      ∀ A : ℂ → CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ,
      (∀ l, DifferentiableOn ℂ (fun t ↦ A t l) (ball 0 (contourRadius₁ ek ε))) →
      (∀ t ∈ ball (0 : ℂ) (contourRadius₁ ek ε), ∀ l, ‖A t l - A₀ l‖ ≤ θ₁) →
      ∀ X : Finset (Fin 3 → ZMod K),
      weightedCoeffNorm (Pi.basisFun ℂ ((B₁ × s) ×ₗ Fin 2)) wt
          (gaussianForm (weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
            cubeNeighbours π (expPhaseC q τc (A 1)) a b'
            (expLinkC q (A 1)) (expPhaseC q τf (A 1)) X) -
          gaussianForm (weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
            cubeNeighbours π (expPhaseC q τc (A 0)) a b'
            (expLinkC q (A 0)) (expPhaseC q τf (A 0)) X)) ≤
        ek ^ (1 / 4 - 5 * ε) * Real.exp (-(κd * size K X)) := by
  unfold WeakenedHolderGaugeBounds at hbd
  intro N _ p hp ℓ₁ _ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy
    hcy hdi hfi hci m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc π hQPQ q τ ctr Λ hΛ hctr hτd hτr hτb
      τf τc Λc hfr hτcr hτcb A₀ ν θ₀ θ₁
    hθ₀ hA₀ h1' h2 κd κ₀ hκd hκ₀ r hrκ eb hey hei h3' h4' dY D hd htri R hπ cγ hcγ cube
    hcubeβ ek ε M CT wt hwt hek hek1 hε hε' hM hsmall hwt' hcube hs4 hG₁ A hAd hAU X
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  have hnest : ∀ x x', β₁ x = β₁ x' → β x = β x' := fun _ _ h ↦ hβt.nest hβ₁t h
  have hr : 1 ≤ r := (Real.one_le_exp (by linarith)).trans hrκ
  have hX' : ∀ k : Fin (2 + 1) → ZMod K, #(cubeNeighbours k) ≤ 27 := fun k ↦
    (card_cubeNeighbours_le k).trans (by simp)
  have hspec := hbd N p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi
    hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc (Fin (2 + 1) → ZMod K) cubeNeighbours 27 hX' _ hr π
      hQPQ q τ
    ctr Λ hΛ hctr hτd hτr hτb A₀ ν θ₀ θ₁ hθ₀ hA₀ h1' h2 eb hey hei h3' h4' dY D hd htri R hπ
  have hholo := (hspec.2 _ isOpen_ball A hAd hAU).1
  have hsc0 : 0 < sc := by omega
  -- the source primitives are the transported ones in the moving frame `R = diag(U_A)`
  have hφ : ∀ B : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ,
      (fun v ↦ expPhaseC q τf B v * expPhaseC q τc B (β₁ v.1)) = expPhaseC q τ B := fun B ↦ by
    funext v
    ext
    simp only [Units.val_mul, coe_expPhaseC, hfr, mul_add, Complex.exp_add]
  have hMf : ∀ t, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
        cubeNeighbours π (expPhaseC q τc (A t)) a b' (expLinkC q (A t)) (expPhaseC q τf (A t)) X =
      diagonal (fun e : B₁ × s ↦ (((expPhaseC q τc (A t) e.1)⁻¹ : ℂˣ) : ℂ)) *
        weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1
          a b' (expLinkC q (A t)) (expPhaseC q τ (A t)) X *
        diagonal (fun e : B₁ × s ↦ (expPhaseC q τc (A t) e.1 : ℂ)) := fun t ↦ by
    rw [← hφ]
    exact weakenedDiracPrimitive_coarsePhase γ w ρ p L ℓ₁ β₁ _ sc Γ cubeNeighbours π _ a b' _ _ hp X
  have hent : ∀ (u v : B₁ × s → ℂ) (Mx : Matrix (B₁ × s) (B₁ × s) ℂ) (i j : B₁ × s),
      (diagonal u * Mx * diagonal v) i j = u i * Mx i j * v j := fun u v Mx i j ↦ by
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  -- the frame factor `|R^{±1}| ≤ e^{|q| Λ_c θ₁}`
  have hρ : ∀ t ∈ ball (0 : ℂ) (contourRadius₁ ek ε), ∀ e : B₁,
      ‖(expPhaseC q τc (A t) e : ℂ)‖ ≤ Real.exp (|q| * (Λc * θ₁)) ∧
        ‖(((expPhaseC q τc (A t) e)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (|q| * (Λc * θ₁)) := fun t ht e ↦
    norm_expPhaseC_le_and_norm_inv_le q τc (A₀ := A₀) (hτcr A₀)
      (fun j ↦ by rw [← Pi.sub_apply, ← map_sub]; exact hτcb _ j θ₁ (hAU t ht)) e
  have hρ0 : 0 ≤ Real.exp (|q| * (Λc * θ₁)) := (Real.exp_pos _).le
  rw [hMf 1, hMf 0]
  refine weightedCoeffNorm_gaussianForm_diracPrimitive_sub_le
    (fun t Z ↦ diagonal (fun e : B₁ × s ↦ (((expPhaseC q τc (A t) e.1)⁻¹ : ℂˣ) : ℂ)) *
      weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1
        a b' (expLinkC q (A t)) (expPhaseC q τ (A t)) Z *
      diagonal (fun e : B₁ × s ↦ (expPhaseC q τc (A t) e.1 : ℂ))) hwt hek hek1 hε hε' hM hsmall
    hwt' cube hcube hs4 (by positivity) hκd hκ₀ (fun t ht Z y y' ↦ ?_) hcγ X (fun i j ↦ ?_)
    (fun t ht i j hne ↦ ?_) (fun t ht i j hne ↦ ?_) hG₁
  · have hold : blockMajorant Prod.fst Prod.fst (weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁
        (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC q (A t))
          (expPhaseC q τ (A t)) Z) y y' ≤
        |a| * b' ^ 2 * (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) *
          (2 ^ (2 + 4) * r ^ 27 * (C' * ℓ₁))) * Real.exp (ϑ' / ℓ₁ * D) /
          Real.exp (κd + κ₀ + 3) ^ Z.card * Real.exp (-(ϑ' * dY y y')) := by
      refine ((hspec.1 (A t) (hAU t ht)).2.1 Z y y').trans ?_
      have hp : 0 < Real.exp (κd + κ₀ + 3) ^ Z.card := pow_pos (Real.exp_pos _) _
      have hpr : Real.exp (κd + κ₀ + 3) ^ Z.card ≤ r ^ Z.card :=
        pow_le_pow_left₀ (Real.exp_pos _).le hrκ _
      have hK : 0 ≤ |a| * b' ^ 2 * (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) *
          (2 ^ (2 + 4) * r ^ 27 * (C' * ℓ₁))) * Real.exp (ϑ' / ℓ₁ * D) := by
        have := zero_le_one.trans hr
        positivity
      calc |a| * b' ^ 2 * (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) *
            (2 ^ (2 + 4) * r ^ 27 * (C' * ℓ₁) / r ^ Z.card)) * Real.exp (ϑ' / ℓ₁ * D) *
            Real.exp (-(ϑ' * dY y y'))
          = |a| * b' ^ 2 * (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) *
            (2 ^ (2 + 4) * r ^ 27 * (C' * ℓ₁))) * Real.exp (ϑ' / ℓ₁ * D) / r ^ Z.card *
            Real.exp (-(ϑ' * dY y y')) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hK hp hpr)
            (Real.exp_pos _).le
    refine (blockMajorant_mul_diagonal_le _ _ _ hρ0 (fun e _ ↦ (hρ t ht e.1).1)).trans ?_
    refine (mul_le_mul_of_nonneg_left (blockMajorant_diagonal_mul_le _ _ _ hρ0
      (fun e _ ↦ (hρ t ht e.1).2)) hρ0).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hold hρ0) hρ0).trans
      (le_of_eq ?_)
    ring
  · exact ((((differentiableOn_coe_inv_expPhaseC_apply q τc hAd i.1).mul (hholo X i j)).mul
      (differentiableOn_coe_expPhaseC_apply q τc hAd j.1))).congr fun t _ ↦ hent _ _ _ i j
  · have hne' : weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours
        π 1 a b' (expLinkC q (A t)) (expPhaseC q τ (A t)) X i j ≠ 0 := fun h ↦
      hne ((hent _ _ _ i j).trans (by rw [h, mul_zero, zero_mul]))
    exact connected_of_weakenedDiracPrimitive_apply_ne_zero γ w ρ p L ℓ₁ β₁ _ sc Γ π _ a b'
      _ _ hNK hsc0 (R := L * ℓ₁)
      (fun d e h ↦ torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero γ w ρ _ hp
        (Nat.pos_of_ne_zero (NeZero.ne _))
        (torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero hp hβ hnest Γ π hQPQ _) h)
        (by omega)
      hne'
  · have hne' : weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours
        π 1 a b' (expLinkC q (A t)) (expPhaseC q τ (A t)) X i j ≠ 0 := fun h ↦
      hne ((hent _ _ _ i j).trans (by rw [h, mul_zero, zero_mul]))
    exact (cube_mem_of_weakenedDiracPrimitive_apply_ne_zero γ w ρ p L ℓ₁ β₁ _ sc Γ π _ a b'
      _ _ hNK hsc0 cube hcubeβ hne').1

end Concrete

end AbelianGauge.Polymer
