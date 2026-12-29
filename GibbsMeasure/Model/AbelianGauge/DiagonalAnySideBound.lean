/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalAnySideFinal
public import GibbsMeasure.Specification.RandomField.DiagTorusIndex

/-!
# The partition comparison of the any-side chessboard at every size

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`
(eq:sides-partition-comparison, L4566–4578): the closed chain of the three folds
(`integral_photonFermionWeight_cubicProjHom_anySide_le_rpow_torusFold`), the uniform ceilings
`Z_𝕋[1] ≤ e^{f̄ |𝕋|}` of the exceptional tori (`integral_photonFermionWeight_le_exp`, with
`|D(a, b, c)| = 2abc`, `nat_card_quotient_diagTorus`), `le_exp_mul_rpow_of_three_steps` and the
exceptional volume give, for even `h ≥ 4`, `a = (k + 1) h`, `2a ≤ n`:

  `Z_{C(n)}[e^{t ∑_κ O(τ_{v(κ)} F̃)}] ≤ e^{f̄ (n³ - V^reg)} (Z_{D_m}[e^{t O^fold}])^{R/𝒩}`,

`V^reg = (m - h)²(2m - h)/2`, `m = 2a`, `R = |𝒦^reg|`, `𝒩` the cells of `D_m` — the inequality of
`hchess` at every side `n`.

* `AbelianGauge.integral_photonFermionWeight_cubicProjHom_anySide_le_exp_mul_rpow` (witness at
  `C(73)`, `h = 18`, `k = 1`).

The case `h = 2` and the eventual form of `hchess` are the remaining steps (lane C10, r116).
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField LatticeGauge

namespace AbelianGauge

open Matrix (pauli)

open Classical in
/-- **The partition comparison of the any-side chessboard at every size** ([LP1]
`prop:fold-any-side`, eq:sides-partition-comparison L4566–4578): for even `h ≥ 4`,
`a = (k + 1) h`, `2a ≤ n`, `w > 0`, `|ρ| < 1`, `r > 0` and every real character expression `O` in
the base cell `frameCell diagFrame (0, 0, -1) (2h) 0`,
`Z_{C(n)}[e^{t ∑_{κ ∈ 𝒦^reg} O(τ_{v(κ)} F̃)}] ≤ e^{f̄ (n³ - (m - h)²(2m - h)/2)} X₃^{R/𝒩}`,
`m = 2a`, `X₃ = Z_{D_m}[e^{t O^fold}]`, `R = |𝒦^reg| = (2k + 1)(4k + 3)(2k + 1)`,
`𝒩 = 16 (k + 1)³` the cells of `D_m`: the closed chain of the three folds, the ceilings of the
exceptional tori `D'((k+1)(n - (2k+1)h), n, n)`, `D(a, (4k+4)(n - (4k+3)h/2), n)`,
`D(a, 2a, (2k+2)(n - (2k+1)h))` and the exceptional volume (`le_exp_mul_rpow_of_three_steps`). -/
theorem integral_photonFermionWeight_cubicProjHom_anySide_le_exp_mul_rpow {h k a n : ℕ}
    [NeZero n]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ))]
    [Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
      ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)])]
    (hh : Even h) (h4 : 4 ≤ h) (ha : a = (k + 1) * h) (hn : 2 * a ≤ n) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r)
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * (h : ℤ)) 0 2) (t : ℝ) :
    ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ n) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ n) pauli w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ n) 1) c *
        Real.exp (t * ∑ κ : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)),
          O (translateField (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (h / 2) μ) 2
            (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ n) 2
              (fieldStrength _ r 1 c)))) ≤
      Real.exp (pressureCeiling w ρ M r * ((n : ℝ) ^ 3 -
          (((2 * a : ℕ) : ℝ) - h) ^ 2 * (2 * ((2 * a : ℕ) : ℝ) - h) / 2)) *
        (∫ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (a : ℤ)
            ((2 * a : ℕ) : ℤ) ((2 * a : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
            ((2 * a : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground a (2 * a) (2 * a) 1 1 1) c *
          Real.exp (t * torusFold ![0, 0, -1] (2 * (h : ℤ)) 2 O (fieldStrength _ r 1 c))) ^
        ((Fintype.card (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) : ℝ) /
          Fintype.card (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
            ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)])) := by
  obtain ⟨q, hq⟩ := hh
  have hq2 : h / 2 = q := by omega
  have ha0 : 0 < a := by
    rw [ha]
    exact Nat.mul_pos k.succ_pos (by omega)
  obtain ⟨s, hs⟩ : ∃ s, n = 2 * a + s := ⟨n - 2 * a, by omega⟩
  have hmul : 2 * a = (2 * k + 2) * h := by
    rw [ha]
    ring
  have hlt1 : (2 * k + 1) * h < n := by
    have e : (2 * k + 2) * h = (2 * k + 1) * h + h := by ring
    omega
  have hlt2 : (2 * (2 * k + 1) + 1) * (h / 2) < n := by
    have e : (2 * k + 2) * h = (2 * (2 * k + 1) + 1) * q + q := by rw [hq]; ring
    rw [hq2]
    omega
  have hle1 := hlt1.le
  have hle2 := hlt2.le
  have hp1 : 0 < (k + 1) * (n - (2 * k + 1) * h) :=
    Nat.mul_pos k.succ_pos (Nat.sub_pos_of_lt hlt1)
  have hp2 : 0 < (2 * (2 * k + 1) + 2) * (n - (2 * (2 * k + 1) + 1) * (h / 2)) :=
    Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hlt2)
  have hp3 : 0 < (2 * k + 2) * (n - (2 * k + 1) * h) :=
    Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hlt1)
  have hfin : ∀ {A B C : ℕ}, 0 < A → 0 < B → 0 < C →
      Finite ((Fin 3 → ℤ) ⧸ diagTorus (A : ℤ) (B : ℤ) (C : ℤ)) := fun hA hB hC ↦ by
    have : NeZero (2 * _ * _ * _) :=
      ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA.ne') hB.ne') hC.ne'⟩
    exact finite_quotient_of_cubicTorus_le (cubicTorus_le_diagTorus _ _ _)
  have := hfin hp1 (Nat.pos_of_ne_zero (NeZero.ne n)) (Nat.pos_of_ne_zero (NeZero.ne n))
  let _ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus (((k + 1) * (n - (2 * k + 1) * h) : ℕ) : ℤ)
    (n : ℤ) (n : ℤ)) := Fintype.ofFinite _
  have := hfin ha0 hp2 (Nat.pos_of_ne_zero (NeZero.ne n))
  let _ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (((2 * (2 * k + 1) + 2) *
    (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) : ℤ) (n : ℤ)) := Fintype.ofFinite _
  have := hfin ha0 (by omega : 0 < 2 * a) hp3
  let _ : Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
    (((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) : ℤ)) := Fintype.ofFinite _
  have hH : 0 < |M| + (1 + |ρ|) / 2 * ∑ i, |w i| :=
    add_pos_of_nonneg_of_pos (abs_nonneg M) (mul_pos (by positivity)
      (Finset.sum_pos (fun i _ ↦ abs_pos.2 (hw i).ne') Finset.univ_nonempty))
  have key := integral_photonFermionWeight_cubicProjHom_anySide_le_rpow_torusFold
    ⟨q, hq⟩ h4 ha hn hr hw hρ M hO hsupp t
  have c₁ := integral_photonFermionWeight_le_exp (QuotientAddGroup.mk' (diagTorus
    (((k + 1) * (n - (2 * k + 1) * h) : ℕ) : ℤ) (n : ℤ) (n : ℤ))) w ρ M
    (diagTorusBackground ((k + 1) * (n - (2 * k + 1) * h)) n n 1 0 1) hr hH
  have c₂ := integral_photonFermionWeight_le_exp (QuotientAddGroup.mk' (diagTorus (a : ℤ)
    (((2 * (2 * k + 1) + 2) * (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) : ℤ) (n : ℤ))) w ρ M
    (diagTorusBackground a ((2 * (2 * k + 1) + 2) * (n - (2 * (2 * k + 1) + 1) * (h / 2))) n
      1 1 1) hr hH
  have c₃ := integral_photonFermionWeight_le_exp (QuotientAddGroup.mk' (diagTorus (a : ℤ)
    ((2 * a : ℕ) : ℤ) (((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) : ℤ))) w ρ M
    (diagTorusBackground a (2 * a) ((2 * k + 2) * (n - (2 * k + 1) * h)) 1 1 1) hr hH
  refine (le_exp_mul_rpow_of_three_steps (k₁ := ((k + 1 : ℕ) : ℝ))
    (k₂ := ((2 * k + 1 + 1 : ℕ) : ℝ)) (k₃ := ((k + 1 : ℕ) : ℝ)) (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith) ?_ ?_ ?_ ?_ ?_ ?_ key le_rfl le_rfl
    c₁ c₂ c₃).trans (le_of_eq ?_)
  · exact mul_nonneg (Real.rpow_nonneg (integral_nonneg fun c ↦
      photonFermionWeight_nonneg _ _ _ _ _ _ c) _) (Real.rpow_nonneg (mul_nonneg
        (Real.rpow_nonneg (integral_nonneg fun c ↦ photonFermionWeight_nonneg _ _ _ _ _ _ c) _)
        (Real.rpow_nonneg (integral_nonneg fun c ↦ mul_nonneg
          (photonFermionWeight_nonneg _ _ _ _ _ _ c) (Real.exp_pos _).le) _)) _)
  · exact mul_nonneg
      (Real.rpow_nonneg (integral_nonneg fun c ↦ photonFermionWeight_nonneg _ _ _ _ _ _ c) _)
      (Real.rpow_nonneg (integral_nonneg fun c ↦ mul_nonneg
        (photonFermionWeight_nonneg _ _ _ _ _ _ c) (Real.exp_pos _).le) _)
  · exact integral_nonneg fun c ↦ mul_nonneg (photonFermionWeight_nonneg _ _ _ _ _ _ c)
      (Real.exp_pos _).le
  · exact integral_nonneg fun c ↦ photonFermionWeight_nonneg _ _ _ _ _ _ c
  · exact integral_nonneg fun c ↦ photonFermionWeight_nonneg _ _ _ _ _ _ c
  · exact integral_nonneg fun c ↦ photonFermionWeight_nonneg _ _ _ _ _ _ c
  have e1 : (Fintype.card ((Fin 3 → ℤ) ⧸ diagTorus (((k + 1) * (n - (2 * k + 1) * h) : ℕ) : ℤ)
      (n : ℤ) (n : ℤ)) : ℝ) = 2 * ((k + 1) * (n - (2 * k + 1) * h) : ℕ) * n * n := by
    rw [Fintype.card_eq_nat_card, nat_card_quotient_diagTorus hp1
      (Nat.pos_of_ne_zero (NeZero.ne n)) (Nat.pos_of_ne_zero (NeZero.ne n))]
    push_cast
    ring
  have e2 : (Fintype.card ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (((2 * (2 * k + 1) + 2) *
      (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) : ℤ) (n : ℤ)) : ℝ) =
      2 * a * ((2 * (2 * k + 1) + 2) * (n - (2 * (2 * k + 1) + 1) * (h / 2)) : ℕ) * n := by
    rw [Fintype.card_eq_nat_card, nat_card_quotient_diagTorus ha0 hp2
      (Nat.pos_of_ne_zero (NeZero.ne n))]
    push_cast
    ring
  have e3 : (Fintype.card ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ)
      (((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) : ℤ)) : ℝ) =
      2 * a * (2 * a : ℕ) * ((2 * k + 2) * (n - (2 * k + 1) * h) : ℕ) := by
    rw [Fintype.card_eq_nat_card, nat_card_quotient_diagTorus ha0 (by omega) hp3]
    push_cast
    ring
  have eR : (Fintype.card (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 1)) : ℝ) =
      (2 * k + 1) * (4 * k + 3) * (2 * k + 1) := by
    rw [Fintype.card_eq_nat_card, Nat.card_pi, Fin.prod_univ_three]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast
    ring
  have eN : (Fintype.card (torusWallGroup diagFrame ![0, 0, -1] (2 * (h : ℤ))
      ![2 * (a : ℤ), 2 * ((2 * a : ℕ) : ℤ), ((2 * a : ℕ) : ℤ)]) : ℝ) = 16 * (k + 1) ^ 3 := by
    rw [Fintype.card_eq_nat_card, nat_card_torusWallGroup_diagTorus (A := ![0, 0, -1])
      (by simp) (by simp) (w := (h : ℤ)) (by omega) (c := ![k + 1, 2 * (k + 1), k + 1])
      (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> simp [ha] <;> ring),
      Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast
    ring
  rw [e1, e2, e3, eR, eN, hq2]
  have hs1 : ((n - (2 * k + 1) * h : ℕ) : ℝ) = n - (2 * k + 1) * h := by
    rw [Nat.cast_sub hle1]
    push_cast
    ring
  have hs2 : ((n - (2 * (2 * k + 1) + 1) * q : ℕ) : ℝ) = n - (2 * (2 * k + 1) + 1) * q := by
    rw [Nat.cast_sub (by rw [← hq2]; exact hle2)]
    push_cast
    ring
  have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
  refine congrArg₂ (· * ·) (congrArg Real.exp (congrArg (pressureCeiling w ρ M r * ·) ?_))
    (congrArg (_ ^ ·) ?_)
  · push_cast [hs1, hs2]
    rw [hs, ha, hq]
    push_cast
    field_simp
    ring
  · push_cast
    field_simp
    ring

open Classical in
/-- **The partition comparison of the any-side chessboard at the printed scale** (`h = 18`,
`k = 1`, `a = 36`, `n = 73`, `D_m = D(36, 72, 72)`), for every real character expression in the base
cell. -/
theorem integral_photonFermionWeight_cubicProjHom_seventyThree_anySide_le_exp_mul_rpow
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus ((36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ))]
    [Fintype (torusWallGroup diagFrame ![0, 0, -1] (2 * ((18 : ℕ) : ℤ))
      ![2 * ((36 : ℕ) : ℤ), 2 * ((2 * 36 : ℕ) : ℤ), ((2 * 36 : ℕ) : ℤ)])]
    {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r)
    {cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ)}
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support,
      c ∈ frameCell diagFrame ![0, 0, -1] (2 * ((18 : ℕ) : ℤ)) 0 2) (t : ℝ) :
    ∫ c : Configuration (fun μ ↦ cubicProjHom (fun _ : Fin 3 ↦ 73) (Pi.single μ 1)) r 1,
        photonFermionWeight (cubicProjHom fun _ : Fin 3 ↦ 73) pauli w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ 73) 1) c *
        Real.exp (t * ∑ κ : (∀ μ, Fin (2 * (![1, 2 * 1 + 1, 1] : Fin 3 → ℕ) μ + 1)),
          O (translateField (∑ μ, ((κ μ : ℕ) : ℤ) • diagFrameStep (18 / 2) μ) 2
            (periodicExtension (cubicProjHom fun _ : Fin 3 ↦ 73) 2
              (fieldStrength _ r 1 c)))) ≤
      Real.exp (pressureCeiling w ρ M r * (((73 : ℕ) : ℝ) ^ 3 -
          (((2 * 36 : ℕ) : ℝ) - ((18 : ℕ) : ℝ)) ^ 2 *
            (2 * ((2 * 36 : ℕ) : ℝ) - ((18 : ℕ) : ℝ)) / 2)) *
        (∫ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ)
            ((2 * 36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
          photonFermionWeight (QuotientAddGroup.mk' (diagTorus ((36 : ℕ) : ℤ) ((2 * 36 : ℕ) : ℤ)
            ((2 * 36 : ℕ) : ℤ))) pauli w ρ M (diagTorusBackground 36 (2 * 36) (2 * 36) 1 1 1) c *
          Real.exp (t * torusFold ![0, 0, -1] (2 * ((18 : ℕ) : ℤ)) 2 O (fieldStrength _ r 1 c))) ^
        ((Fintype.card (∀ μ, Fin (2 * (![1, 2 * 1 + 1, 1] : Fin 3 → ℕ) μ + 1)) : ℝ) /
          Fintype.card (torusWallGroup diagFrame ![0, 0, -1] (2 * ((18 : ℕ) : ℤ))
            ![2 * ((36 : ℕ) : ℤ), 2 * ((2 * 36 : ℕ) : ℤ), ((2 * 36 : ℕ) : ℤ)])) :=
  integral_photonFermionWeight_cubicProjHom_anySide_le_exp_mul_rpow (h := 18) (k := 1) (a := 36)
    (n := 73) ⟨9, rfl⟩ (by norm_num) (by norm_num) (by norm_num) hw hρ M hr hO hsupp t

end AbelianGauge
