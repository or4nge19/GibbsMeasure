/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionProductTowerSecondOrder
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLogRegular

/-!
# CMP 98 (212)–(214) at a gauge that is not the unit

T. Bałaban, CMP 98 (1985), §F, (212)–(214), p. 50 of the print (read as an image): on every level
`j` of the tower of Proposition 10 the logarithm of the quotient `ũ′ʲ` of the averages of
`u′ u₁` and of `u₁` is the linear average `Q′_j λ` of the generator `λ` of `u′`, up to a term
`C′_j` with `|C′_j| = O((α₃ α₄ + α₄²) L^j η)`.

* `exists_norm_localLog_levelGaugeAverage_mul_inv_sub_finestGaugeAverageLinear_le`: the statement
  on every level, uniformly in the depth and the volume.

The proof is the induction on the depth of `exists_levelGaugeAverage_mul_inv_le_secondOrder`,
with the same invariants, carrying the error. At one step, (209)–(211) for the gauge function of
the level (`exists_norm_localLog_gaugeTransformAverage_mul_inv_sub_gaugeAverageLinear_localLog_le`)
bounds the difference between the generator of the first average and the linear average of the
generator; the linear averages of the coarser levels do not increase the supremum
(`norm_finestGaugeAverageLinear_apply_le`); the errors `E L^l η` of the steps sum to `E S_m`.

**Weaker than the print, said first.** The background is small through its plaquettes (`η² b`),
not through (52); `u₁` is unitary-valued (in the print `G`-valued); `≤` in place of `<`; the
whole torus; the constants are existential; the generator is read from the gauge function,
`λ = −i log u′`, where the print starts from `λ` ((207)); the spacing is positive.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L : ℕ} [NeZero L]

variable (A) in
/-- WEAKER THAN THE PRINT, said first: the background is small through its plaquettes (`η² b`),
not through (52); `u₁` is unitary-valued (in the print `G`-valued); `≤` in place of `<`; the
whole torus; the constants are existential; the generator is read from the gauge function,
`λ = −i log u′`, where the print starts from `λ` ((207)); `η > 0`.

**CMP 98 (212)–(214) at a gauge `u₁` that is not the unit** (p. 50 of the print, read as an
image): for `L ≥ 2` there are `a₀, b₀, α₀ > 0` and `C ≥ 0`, depending on `d`, `L` and the algebra
only, such that for every choice of contours, every volume with `2 ((2 d + 3) L + 1) ≤ L N`,
every depth `k` and every spacing `η > 0` with `L^k η ≤ 1`: if the plaquettes of the unitary
field `U` are within `η² b` of `1` (`b ≤ b₀`), `u′` has gauge gradient at most `η a` and values
within `a` of `1` (`a ≤ a₀`; CMP 98 (176)–(177)), and `u₁` is unitary-valued in the set
`Λ_k(U, α)` (`α ≤ α₀`; CMP 98 (166)–(167)), then on every level `j`, with `m = k - j` steps
above it, the quotient `ũ′ʲ` of the levels of `u′ u₁` and of `u₁` has

  `‖−i log ũ′ʲ(x) − (Q′_m λ)(x)‖ ≤ C a (a + α) L^m η`, `λ = −i log u′`,

where `Q′_m = q(U^{(j+1)}) ∘ ⋯ ∘ q(U^{(k)})` is the composition of the linear averages of (212)
at the averaged fields of the levels: `finestGaugeAverageLinear` at backgrounds `V` with
`V j = levelField … j` on the levels `j ≤ k` (`levelFieldN_val` gives such a `V`). This is the
print's (213) with the bound (214) of `C′_j`. BINDERS: `a₀, b₀, α₀, C` before the contours, the
volume, the depth, the fields, the backgrounds `V`, `η`, `a`, `b`, `α`. -/
theorem exists_norm_localLog_levelGaugeAverage_mul_inv_sub_finestGaugeAverageLinear_le
    (hL : 2 ≤ L) :
    ∃ a₀ > 0, ∃ b₀ > 0, ∃ α₀ > 0, ∃ C ≥ 0,
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
        (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)
        (u' u₁ : (ι → ZMod (towerSize L N k)) → Aˣ) (η a b α : ℝ),
        2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 0 < η → (L : ℝ) ^ k * η ≤ 1 →
        0 ≤ a → a ≤ a₀ → 0 ≤ b → b ≤ b₀ → 0 ≤ α → α ≤ α₀ →
        (∀ j : Fin (k + 1), V j = Unitary.toUnits ∘ levelField A L N k U j) →
        (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ η ^ 2 * b) →
        GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ U) u' (η * a) → GaugeValueLE u' a →
        (∀ x, ((u₁ x : Aˣ) : A) ∈ unitary A) → IsGaugeAverageClass A F L N k U u₁ α η →
        ∀ (j : Fin (k + 1)) (x : ι → ZMod (towerSize L N j)),
          ‖-(I • localLog ℂ A ((levelGaugeAverage A F L N k U (fun y ↦ u' y * u₁ y) j x *
              (levelGaugeAverage A F L N k U u₁ j x)⁻¹ : Aˣ) : A)) -
            finestGaugeAverageLinear F L N k V j (fun y ↦ -(I • localLog ℂ A (u' y : A))) x‖ ≤
          C * a * (a + α) * ((L : ℝ) ^ (k - (j : ℕ)) * η) := by
  obtain ⟨a₂, ha₂, b₂, hb₂, α₂, hα₂, Cg, hCg, Cs, hCs, hstep⟩ :=
    exists_gaugeTowerStep_mul_secondOrder (ι := ι) A L
  obtain ⟨b₁, hb₁, κb, hκb, hbg⟩ := exists_plaquetteTowerStep (ι := ι) A L
  obtain ⟨a₃, ha₃, b₃, hb₃, α₃, hα₃, C₃, hC₃, hone⟩ :=
    exists_norm_localLog_gaugeTransformAverage_mul_inv_sub_gaugeAverageLinear_localLog_le
      (ι := ι) A L hL
  have hCg' : 0 ≤ Cg := hCg
  have hCs' : 0 ≤ Cs := hCs
  have hκb' : 0 ≤ κb := hκb
  have hC₃' : 0 ≤ C₃ := hC₃
  obtain ⟨am, ham⟩ : ∃ am : ℝ, am = min a₂ a₃ := ⟨_, rfl⟩
  have ham0 : 0 < am := by rw [ham]; exact lt_min ha₂ ha₃
  have ham₂ : am ≤ a₂ := by rw [ham]; exact min_le_left _ _
  have ham₃ : am ≤ a₃ := by rw [ham]; exact min_le_right _ _
  obtain ⟨bm, hbm⟩ : ∃ bm : ℝ, bm = min (min b₂ b₁) b₃ := ⟨_, rfl⟩
  have hbm0 : 0 < bm := by rw [hbm]; exact lt_min (lt_min hb₂ hb₁) hb₃
  have hbm₂ : bm ≤ b₂ := by rw [hbm]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hbm₁ : bm ≤ b₁ := by rw [hbm]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hbm₃ : bm ≤ b₃ := by rw [hbm]; exact min_le_right _ _
  obtain ⟨αm, hαm⟩ : ∃ αm : ℝ, αm = min α₂ α₃ := ⟨_, rfl⟩
  have hαm0 : 0 < αm := by rw [hαm]; exact lt_min hα₂ hα₃
  have hαm₂ : αm ≤ α₂ := by rw [hαm]; exact min_le_left _ _
  have hαm₃ : αm ≤ α₃ := by rw [hαm]; exact min_le_right _ _
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 1 + 2 * Cs := ⟨_, rfl⟩
  have hσ1 : 1 ≤ σ := by rw [hσ]; linarith
  have hσ0 : 0 < σ := by linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.exp κb := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; exact Real.exp_pos _
  -- the thresholds
  obtain ⟨Ma, hMa⟩ : ∃ Ma : ℝ, Ma = 2 * σ / am + 4 * Cg / (1 / 3) + 1 := ⟨_, rfl⟩
  have t₁ : 0 ≤ 2 * σ / am := by positivity
  have t₂ : 0 ≤ 4 * Cg / (1 / 3 : ℝ) := by positivity
  have hMa0 : 0 < Ma := by rw [hMa]; linarith
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = Ma⁻¹ := ⟨_, rfl⟩
  have ha₀0 : 0 < a₀ := by rw [ha₀]; exact inv_pos.2 hMa0
  have hMa_le {c t : ℝ} (ht : 0 < t) (hc : c / t ≤ Ma) : c * a₀ ≤ t := by
    rw [ha₀]; exact mul_inv_le_of_div_le ht hMa0 hc
  have ha₀σ : 2 * σ * a₀ ≤ am := hMa_le ham0 (by rw [hMa]; linarith)
  have ha₀C : 4 * Cg * a₀ ≤ 1 / 3 := hMa_le (by norm_num) (by rw [hMa]; linarith)
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℝ, Mb = B / bm + Cg * (2 + σ) * B / (1 / 3) + 1 := ⟨_, rfl⟩
  have t₃ : 0 ≤ B / bm := by positivity
  have t₄ : 0 ≤ Cg * (2 + σ) * B / (1 / 3 : ℝ) := by positivity
  have hMb0 : 0 < Mb := by rw [hMb]; linarith
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = Mb⁻¹ := ⟨_, rfl⟩
  have hb₀0 : 0 < b₀ := by rw [hb₀]; exact inv_pos.2 hMb0
  have hMb_le {c t : ℝ} (ht : 0 < t) (hc : c / t ≤ Mb) : c * b₀ ≤ t := by
    rw [hb₀]; exact mul_inv_le_of_div_le ht hMb0 hc
  have hb₀B : B * b₀ ≤ bm := hMb_le hbm0 (by rw [hMb]; linarith)
  have hb₀C : Cg * (2 + σ) * B * b₀ ≤ 1 / 3 := hMb_le (by norm_num) (by rw [hMb]; linarith)
  obtain ⟨Mα, hMα⟩ : ∃ Mα : ℝ, Mα = 1 / αm + 2 * Cg / (1 / 3) + 1 := ⟨_, rfl⟩
  have t₅ : 0 ≤ 1 / αm := by positivity
  have t₆ : 0 ≤ 2 * Cg / (1 / 3 : ℝ) := by positivity
  have hMα0 : 0 < Mα := by rw [hMα]; linarith
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ℝ, α₀ = Mα⁻¹ := ⟨_, rfl⟩
  have hα₀0 : 0 < α₀ := by rw [hα₀]; exact inv_pos.2 hMα0
  have hMα_le {c t : ℝ} (ht : 0 < t) (hc : c / t ≤ Mα) : c * α₀ ≤ t := by
    rw [hα₀]; exact mul_inv_le_of_div_le ht hMα0 hc
  have hα₀2 : 1 * α₀ ≤ αm := hMα_le hαm0 (by rw [hMα]; linarith)
  have hα₀C : 2 * Cg * α₀ ≤ 1 / 3 := hMα_le (by norm_num) (by rw [hMα]; linarith)
  rw [one_mul] at hα₀2
  refine ⟨a₀, ha₀0, b₀, hb₀0, α₀, hα₀0, C₃ * L * (2 + σ) ^ 2, by positivity, ?_⟩
  intro F hF N _ k U V u' u₁ η a b α hN hη0 hη1 ha0 ha hb0 hb hα0 hα hV hp hW hv hu₁ hcl
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hL0 : (0 : ℝ) < L := by linarith
  have hNs (N' : ℕ) (h : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N') :
      2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N' := by
    have : 2 * (Fintype.card ι + 1) * L ≤ (2 * Fintype.card ι + 3) * L :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  -- the outer smallness
  have h2σ : 2 * σ * a ≤ am := (mul_le_mul_of_nonneg_left ha (by positivity)).trans ha₀σ
  have hσa' : 0 ≤ σ * a := mul_nonneg hσ0.le ha0
  have ha2 : 2 * a ≤ am := by
    have : 2 * a * 1 ≤ 2 * a * σ := mul_le_mul_of_nonneg_left hσ1 (by positivity)
    linarith
  have hσa : σ * a ≤ am := by linarith
  have hBb : B * b ≤ bm := (mul_le_mul_of_nonneg_left hb hB0.le).trans hb₀B
  have hαm' : α ≤ αm := hα.trans hα₀2
  have hsmall : 4 * Cg * a + Cg * (2 + σ) * B * b + 2 * Cg * α ≤ 1 := by
    have h1 : 4 * Cg * a ≤ 4 * Cg * a₀ := mul_le_mul_of_nonneg_left ha (by positivity)
    have h2 : Cg * (2 + σ) * B * b ≤ Cg * (2 + σ) * B * b₀ :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have h3 : 2 * Cg * α ≤ 2 * Cg * α₀ := mul_le_mul_of_nonneg_left hα (by positivity)
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Cg * a * (4 * a + (2 + σ) * B * b + 2 * α) := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hκa : κ ≤ a := by
    have e : κ = a * (4 * Cg * a + Cg * (2 + σ) * B * b + 2 * Cg * α) := by rw [hκ]; ring
    rw [e]
    exact (mul_le_mul_of_nonneg_left hsmall ha0).trans_eq (mul_one a)
  -- the error of one step, `E η′`
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = C₃ * L * (2 + σ) ^ 2 * a * (a + α) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  -- the finest level: `ũ′ = u′` and the linear average is the identity
  have hlast : ∀ (m : ℕ) (U' : LatticeLink (ι → ZMod (towerSize L N m)) ι → unitary A)
      (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)
      (w' w₁ v : (ι → ZMod (towerSize L N m)) → Aˣ) (η' : ℝ),
      (∀ x, v x = w' x * w₁ x) → 0 ≤ η' →
      ∀ x : ι → ZMod (towerSize L N ((Fin.last m : Fin (m + 1)) : ℕ)),
        ‖-(I • localLog ℂ A ((levelGaugeAverage A F L N m U' v (Fin.last m) x *
            (levelGaugeAverage A F L N m U' w₁ (Fin.last m) x)⁻¹ : Aˣ) : A)) -
          finestGaugeAverageLinear F L N m V ((Fin.last m : Fin (m + 1)) : ℕ)
            (fun y ↦ -(I • localLog ℂ A (w' y : A))) x‖ ≤
        E * towerSpacingSum L (m - ((Fin.last m : Fin (m + 1)) : ℕ)) η' := by
    intro m U' V w' w₁ v η' hvw hη0' x
    have e0 : finestGaugeAverageLinear F L N m V ((Fin.last m : Fin (m + 1)) : ℕ) =
        ContinuousLinearMap.id ℂ _ := finestGaugeAverageLinear_self V
    have e1 : -(I • localLog ℂ A ((levelGaugeAverage A F L N m U' v (Fin.last m) x *
          (levelGaugeAverage A F L N m U' w₁ (Fin.last m) x)⁻¹ : Aˣ) : A)) -
        finestGaugeAverageLinear F L N m V ((Fin.last m : Fin (m + 1)) : ℕ)
          (fun y ↦ -(I • localLog ℂ A (w' y : A))) x = 0 := by
      rw [levelGaugeAverage_last, levelGaugeAverage_last, hvw, mul_inv_cancel_right, e0]
      exact sub_self _
    rw [e1, norm_zero]
    exact mul_nonneg hE0 (towerSpacingSum_nonneg L _ hη0')
  -- the induction on the depth, with the increments `κ η′`, `C_s (2 a) η′` and the error `E η′`
  have key : ∀ (m : ℕ) (U' : LatticeLink (ι → ZMod (towerSize L N m)) ι → unitary A)
      (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)
      (w' w₁ v : (ι → ZMod (towerSize L N m)) → Aˣ) (η' a' s' b' : ℝ),
      (∀ x, v x = w' x * w₁ x) → 0 < η' → (L : ℝ) ^ m * η' ≤ 1 → 0 ≤ a' → 0 ≤ s' → 0 ≤ b' →
      a' + κ * towerSpacingSum L m η' ≤ 2 * a →
      s' + Cs * (2 * a) * towerSpacingSum L m η' ≤ σ * a →
      b' * Real.exp (κb * towerSpacingSum L m η') ≤ B * b →
      (∀ j : Fin (m + 1), V j = Unitary.toUnits ∘ levelField A L N m U' j) →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U' p : unitary A) : A) - 1‖ ≤ η' ^ 2 * b') →
      GaugeGradientLE (Pi.single · 1) (Unitary.toUnits ∘ U') w' (η' * a') → GaugeValueLE w' s' →
      (∀ x, ((w₁ x : Aˣ) : A) ∈ unitary A) → IsGaugeAverageClass A F L N m U' w₁ α η' →
      ∀ (j : Fin (m + 1)) (x : ι → ZMod (towerSize L N j)),
        ‖-(I • localLog ℂ A ((levelGaugeAverage A F L N m U' v j x *
            (levelGaugeAverage A F L N m U' w₁ j x)⁻¹ : Aˣ) : A)) -
          finestGaugeAverageLinear F L N m V j (fun y ↦ -(I • localLog ℂ A (w' y : A))) x‖ ≤
        E * towerSpacingSum L (m - (j : ℕ)) η' := by
    intro m
    induction m with
    | zero =>
      intro U' V w' w₁ v η' a' s' b' hvw hη0' _ _ _ _ _ _ _ _ _ _ _ _ _ j
      refine Fin.lastCases ?_ (fun i ↦ i.elim0) j
      exact hlast 0 U' V w' w₁ v η' hvw hη0'.le
    | succ m ih =>
      intro U' V w' w₁ v η' a' s' b' hvw hη0' hη1' ha0' hs0' hb0' ha' hs' hb' hV' hp' hW' hv' hw₁
        hcl' j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · exact hlast (m + 1) U' V w' w₁ v η' hvw hη0'.le
      · obtain rfl : v = fun x ↦ w' x * w₁ x := funext hvw
        intro x
        obtain ⟨-, hctr, hcl''⟩ := (isGaugeAverageClass_succ_iff m U' w₁ α η').1 hcl'
        have hS := towerSpacingSum_succ L m η'
        have hSk := towerSpacingSum_nonneg L (m + 1) hη0'.le
        have hLk : (L : ℝ) * η' ≤ 1 := by
          have h1 : (L : ℝ) ≤ (L : ℝ) ^ (m + 1) := by
            calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (L : ℝ) ^ (m + 1) := pow_le_pow_right₀ hL1 (by omega)
          exact (mul_le_mul_of_nonneg_right h1 hη0'.le).trans hη1'
        have hη1'' : η' ≤ 1 := (le_mul_of_one_le_left hη0'.le hL1).trans hLk
        have haa : a' ≤ 2 * a := by
          have := mul_nonneg hκ0 hSk
          linarith
        have hss : s' ≤ σ * a := by
          have := mul_nonneg (mul_nonneg hCs' (mul_nonneg zero_le_two ha0)) hSk
          linarith
        have hbb : b' ≤ B * b :=
          (le_mul_of_one_le_right hb0' (Real.one_le_exp (mul_nonneg hκb' hSk))).trans hb'
        have hN' : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N m :=
          hN.trans (Nat.mul_le_mul_left L (le_towerSize m))
        obtain ⟨hg, hvl, hu⟩ := hstep F hF (towerSize L N m) U' w' w₁ η' a' s' b' α (hNs _ hN')
          hη0'.le hLk ha0' (haa.trans (ha2.trans ham₂)) hs0' (hss.trans (hσa.trans ham₂)) hb0'
          (hbb.trans (hBb.trans hbm₂)) hα0 (hαm'.trans hαm₂) hp' hW' hv' hw₁ hctr
        have hpb := hbg (towerSize L N m) U' η' b' hN' hη0'.le hη1'' hb0'
          (hbb.trans (hBb.trans hbm₁)) hp'
        -- one step of the logarithm: (209)–(211) for the gauge function of the level
        have h1s := hone F hF (towerSize L N m) U' w' w₁ η' a' s' b' α hN' hη0' hLk ha0'
          (haa.trans (ha2.trans ham₃)) hs0' (hss.trans (hσa.trans ham₃)) hb0'
          (hbb.trans (hBb.trans hbm₃)) hα0 (hαm'.trans hαm₃) hp' hW' hv' hw₁ hctr
        have p1 : a' + s' ≤ (2 + σ) * a := by linarith
        have p2 : a' + s' + α * η' ≤ (2 + σ) * (a + α) := by
          have h1 : α * η' ≤ α := mul_le_of_le_one_right hα0 hη1''
          have h2 : 0 ≤ (1 + σ) * α := by positivity
          linarith
        have p3 : (a' + s') * (a' + s' + α * η') ≤ (2 + σ) * a * ((2 + σ) * (a + α)) :=
          mul_le_mul p1 p2 (by positivity) (by positivity)
        have p4 := mul_le_mul_of_nonneg_left p3 (by positivity : 0 ≤ C₃ * (L * η'))
        have hEstep : C₃ * (L * η') * (a' + s') * (a' + s' + α * η') ≤ E * η' := by
          rw [hE]
          linear_combination p4
        have h1W := fun z ↦ (h1s z).trans hEstep
        -- the increments of the step within `κ η′` and `C_s (2 a) η′`
        have q1 : a' ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ ha0' haa 2
        have q2 : (a' + s') * b' ≤ (2 * a + σ * a) * (B * b) :=
          mul_le_mul (add_le_add haa hss) hbb hb0' (by positivity)
        have q3 : α * a' ≤ α * (2 * a) := mul_le_mul_of_nonneg_left haa hα0
        have q : a' ^ 2 + (a' + s') * b' + α * a' ≤ a * (4 * a + (2 + σ) * B * b + 2 * α) := by
          linear_combination q1 + q2 + q3
        have hq : Cg * η' * (a' ^ 2 + (a' + s') * b' + α * a') ≤ κ * η' := by
          have := mul_le_mul_of_nonneg_left q (mul_nonneg hCg' hη0'.le)
          rw [hκ]
          linear_combination this
        have hinc : L * η' * (a' + Cg * η' * (a' ^ 2 + (a' + s') * b' + α * a')) ≤
            L * η' * (a' + κ * η') :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hq) (by positivity)
        have hincv : s' + Cs * η' * a' ≤ s' + Cs * (2 * a) * η' := by
          have := mul_le_mul_of_nonneg_left haa (mul_nonneg hCs' hη0'.le)
          linear_combination this
        -- the induction hypothesis on the averaged data
        have hIH := ih (torusBlockAverageMap L (towerSize L N m) U') V
          (fun z ↦ gaugeTransformAverage F L (towerSize L N m) (Unitary.toUnits ∘ U')
              (fun x ↦ w' x * w₁ x) z *
            (gaugeTransformAverage F L (towerSize L N m) (Unitary.toUnits ∘ U') w₁ z)⁻¹)
          (gaugeTransformAverage F L (towerSize L N m) (Unitary.toUnits ∘ U') w₁)
          (gaugeTransformAverage F L (towerSize L N m) (Unitary.toUnits ∘ U')
            (fun x ↦ w' x * w₁ x))
          (L * η') (a' + κ * η') (s' + Cs * (2 * a) * η') (b' * Real.exp (κb * η'))
          (fun x ↦ (inv_mul_cancel_right _ _).symm) (mul_pos hL0 hη0')
          (by rw [← mul_assoc, ← pow_succ]; exact hη1') (by positivity) (by positivity)
          (by positivity) (by rw [hS] at ha'; linarith) (by rw [hS] at hs'; linarith)
          (by
            rw [hS, mul_add, Real.exp_add] at hb'
            rw [mul_assoc]
            exact hb')
          (fun j ↦ (hV' j.castSucc).trans
            (congrArg (Unitary.toUnits ∘ ·) (levelField_succ_castSucc m U' j)))
          hpb (fun c ↦ ⟨(hg c).1.trans hinc, (hg c).2.trans hinc⟩) (hvl.mono hincv) hu hcl'' i
        -- the linear averages of the coarser levels do not increase the supremum
        have hVu : ∀ j, j ≤ m → ∀ l, ((V j l : Aˣ) : A) ∈ unitary A := fun j hj l ↦ by
          have h : V j l = Unitary.toUnits (levelField A L N (m + 1) U' ⟨j, by omega⟩ l) :=
            congrFun (hV' ⟨j, by omega⟩) l
          rw [h]
          exact (levelField A L N (m + 1) U' ⟨j, by omega⟩ l).prop
        have hi : (i : ℕ) ≤ m := by
          have := i.isLt
          omega
        have hcontr : ∀ (f g : (ι → ZMod (towerSize L N m)) → A) (r : ℝ),
            (∀ z, ‖f z - g z‖ ≤ r) → ∀ y : ι → ZMod (towerSize L N (i : ℕ)),
              ‖finestGaugeAverageLinear F L N m V (i : ℕ) f y -
                finestGaugeAverageLinear F L N m V (i : ℕ) g y‖ ≤ r := by
          intro f g r hfg y
          have e : finestGaugeAverageLinear F L N m V (i : ℕ) f y -
              finestGaugeAverageLinear F L N m V (i : ℕ) g y =
              finestGaugeAverageLinear F L N m V (i : ℕ) (f - g) y :=
            (congrFun (map_sub (finestGaugeAverageLinear F L N m V (i : ℕ)) f g) y).symm
          rw [e]
          exact norm_finestGaugeAverageLinear_apply_le hF hVu hi hfg y
        have h2 := hcontr _ _ _ h1W x
        -- the linear average of the finest step innermost
        have hVm : V (m + 1) = Unitary.toUnits ∘ U' := by
          have h := hV' (Fin.last (m + 1))
          rw [levelField_last] at h
          exact h
        have hQ : finestGaugeAverageLinear F L N (m + 1) V
            ((Fin.castSucc i : Fin (m + 1 + 1)) : ℕ) =
            (finestGaugeAverageLinear F L N m V (i : ℕ)).comp
              (gaugeAverageLinear F L (towerSize L N m) (Unitary.toUnits ∘ U')) := by
          have h := finestGaugeAverageLinear_succ_finest (F := F) V hi
          rw [hVm] at h
          exact h
        have hm : m + 1 - ((Fin.castSucc i : Fin (m + 1 + 1)) : ℕ) = m - (i : ℕ) + 1 := by
          rw [Fin.val_castSucc]
          omega
        have hsum : E * towerSpacingSum L (m - (i : ℕ)) (L * η') + E * η' =
            E * towerSpacingSum L (m + 1 - ((Fin.castSucc i : Fin (m + 1 + 1)) : ℕ)) η' := by
          rw [hm, towerSpacingSum_succ]
          ring
        have hgoal := (add_le_add (hIH x) h2).trans (le_of_eq hsum)
        rw [levelGaugeAverage_succ_castSucc, levelGaugeAverage_succ_castSucc, hQ]
        exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans hgoal
  -- the smallness along the tower at the print's scale
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hS1 : towerSpacingSum L k η ≤ 1 := by
    refine (towerSpacingSum_le hL k hη0.le).trans ?_
    rw [div_le_one (by linarith)]
    linarith
  intro j x
  have hkey := key k U V u' u₁ (fun y ↦ u' y * u₁ y) η a a b (fun _ ↦ rfl) hη0 hη1 ha0 ha0 hb0
    (by
      have := mul_le_of_le_one_right hκ0 hS1
      linarith)
    (by
      have := mul_le_of_le_one_right (mul_nonneg hCs' (mul_nonneg zero_le_two ha0)) hS1
      have e : σ * a = a + Cs * (2 * a) := by rw [hσ]; ring
      rw [e]
      linarith)
    (by
      have h₁ : Real.exp (κb * towerSpacingSum L k η) ≤ Real.exp κb := by
        gcongr
        exact mul_le_of_le_one_right hκb' hS1
      calc b * Real.exp (κb * towerSpacingSum L k η) ≤ b * Real.exp κb :=
            mul_le_mul_of_nonneg_left h₁ hb0
        _ = B * b := by rw [hB, mul_comm])
    hV hp hW hv hu₁ hcl j x
  have hSle : towerSpacingSum L (k - (j : ℕ)) η ≤ (L : ℝ) ^ (k - (j : ℕ)) * η := by
    refine (towerSpacingSum_le hL (k - (j : ℕ)) hη0.le).trans ?_
    have hpos : 0 ≤ (L : ℝ) ^ (k - (j : ℕ)) * η := by positivity
    exact div_le_self hpos (by linarith)
  subst hE
  exact hkey.trans (mul_le_mul_of_nonneg_left hSle hE0)

end LatticeGauge
