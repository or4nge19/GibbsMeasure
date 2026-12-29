/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LocalConstantRemoval
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeGaugeIdentity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLiftedCube

/-!
# The local bound of the probe gain at the chamber determinant term

WEAKER than the print, said first: the chamber statement is a REDUCTION on two premises, named
first in its docstring: eq:interacting-determinant-input (QED3.tex 31a47c5 l.17951–17955,
`|E_j^d(X, A)| ≤ C_d M³ e^{-(κ+1) d_M(X)}`; at the chamber term, real characters:
`exists_chargeCeiling_norm_chamberDeterminantTerm_le`), asked only on the sup-norm
ball `L^k |A|_∞ < e^{-1+ε}` (a weaker premise than on `G̃_j`), and eq:interacting-probe-derivative
(compiled as a reduction in `ProbeLevelBounds`); the smallness `L^k |t B_j|_∞ < e^{-1+ε}` of the
probe (the print's `a(t)^{[j]} ∈ 𝔛_j`, l.17926–17934) is a hypothesis; the charge ceiling and the
two fermion thresholds are the existential constants of the carrier's analyticity and gauge
identity theorems.

The proof of eq:interacting-P-probe-gain (l.18260–18316), assembled at one level and one polymer:
the lifted cube (`liftedCube_gradient_and_abs_restrict_sub_le`, l.18264–18283), the gauge identity
at `z = t` (`exists_chargeCeiling_chamberDeterminantTerm_smul_restrict_sub_gradient`,
l.18285–18298), evenness (`chamberDeterminantTerm_neg`), analyticity
(`exists_chargeCeiling_differentiableAt_chamberDeterminantTerm`), the maximum principle and its
arithmetic (`norm_le_localConstantRemoval`, l.18300–18313) give
eq:interacting-local-constant-removal
`|E_j^det(X, t B_j)| ≤ 18 C_d M⁵ C_β² (d + 3)² e^{-(κ+1)d} |t|² e_j^{-2ε} a_j⁴ a_*^{-3}`; and
"when `∂B_j = 0`, `B_X = 0` and this contribution vanishes" (l.18314–18316).

* `LatticeGauge.exists_cubeIndex_eq`: every cube of side `s` of `(ℤ/n)^ι`, `n = s N`, has a site.
* `AbelianGauge.norm_ite_ofReal_sub_ofReal`: the norm of a restricted real difference.
* `AbelianGauge.norm_sub_le_localConstantRemoval_of_gauge`: the generic step, for any even
  function on complex link fields, differentiable and bounded on the ball, with a gauge identity.
* `AbelianGauge.exists_chargeCeiling_norm_chamberDeterminantTerm_sub_le_localConstantRemoval`:
  eq:interacting-local-constant-removal at the chamber determinant term (REDUCTION).
* `AbelianGauge.exists_chargeCeiling_chamberDeterminantTerm_smul_eq_of_firstDifference_eq`: the
  case `∂B_j = 0` (a theorem: no premise beyond the data).
* `AbelianGauge.two_mul_cubeSide_mul_size_singleton_lt`: the lift condition at a single cube.
-/

@[expose] public section

noncomputable section

open Finset Metric SimpleGraph EuclideanSpace

namespace LatticeGauge

/-- **Every cube has a site**: on `(ℤ/n)^ι`, `n = s N`, the corner `s a` lies in the cube `a`. -/
theorem exists_cubeIndex_eq {ι : Type*} {s N n : ℕ} [NeZero s] [NeZero N] (hn : s * N = n)
    (a : ι → ZMod N) : ∃ x : ι → ZMod n, cubeIndex s N x = a := by
  subst hn
  refine ⟨fun ν ↦ (((a ν).val * s : ℕ) : ZMod (s * N)), funext fun ν ↦ ?_⟩
  have hs := NeZero.pos s
  have hlt : (a ν).val * s < s * N := by
    have h1 := ZMod.val_lt (a ν)
    nlinarith
  simp only [cubeIndex, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ hs,
    ZMod.natCast_zmod_val]

end LatticeGauge

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm

/-- The norm of a restricted difference of real values, read in `ℂ`. -/
theorem norm_ite_ofReal_sub_ofReal (P : Prop) [Decidable P] (a b : ℝ) :
    ‖(if P then (a : ℂ) - (b : ℂ) else 0)‖ = |if P then a - b else 0| := by
  split_ifs
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  · simp

/-- **The local constant removal from a gauge identity** (QED3.tex 31a47c5 l.18285–18313), for
any function `E` on complex link fields that is even and bounded by `C_d M³ e^{-(κ+1)d}` on the
ball `c |A|_∞ < e^{-1+ε}` and complex differentiable along the line `z ↦ z Y` there: if the
restricted difference `Y = B_X` obeys `c |Y|_∞ ≤ 3 M (d + 3) G` (the lifted cube,
`G = |∂B_j|_∞`), `A₀ = t B_j` lies in the ball, `E(A₀) = E(t Y)` whenever `t Y` lies in the
ball (the gauge identity at `z = t`), and `e G ≤ a_j² a_*^{-3/2} C_β`
(eq:interacting-probe-derivative), then
`|E(A₀) - E(0)| ≤ 18 C_d M⁵ C_β² (d + 3)² e^{-(κ+1)d} |t|² e^{-2ε} a_j⁴ a_*^{-3}`. -/
theorem norm_sub_le_localConstantRemoval_of_gauge {ι : Type*}
    {E : (ι → ℂ) → ℂ} {c Cd M d κ G e ε aj as Cβ : ℝ} {Y A₀ : ι → ℂ}
    (hBd : ∀ A : ι → ℂ, (∀ l, c * ‖A l‖ < e ^ (-1 + ε)) →
      ‖E A‖ ≤ Cd * M ^ 3 * Real.exp (-(κ + 1) * d))
    (hDiff : ∀ w : ℂ, (∀ l, c * ‖w * Y l‖ < e ^ (-1 + ε)) →
      DifferentiableAt ℂ (fun z : ℂ ↦ E (fun l ↦ z * Y l)) w)
    (hEven : ∀ A, E (-A) = E A) (hder : e * G ≤ aj ^ 2 * as ^ (-(3 / 2 : ℝ)) * Cβ)
    (hCd : 0 ≤ Cd) (hM : 0 < M) (hd : 0 ≤ d) (hG : 0 < G) (he : 0 < e) (has : 0 ≤ as)
    (hY : ∀ l, c * ‖Y l‖ ≤ 3 * (M * (d + 3)) * G)
    (hA₀ : ∀ l, c * ‖A₀ l‖ < e ^ (-1 + ε)) {t : ℂ}
    (hgauge : (∀ l, c * ‖t * Y l‖ < e ^ (-1 + ε)) → E A₀ = E (fun l ↦ t * Y l)) :
    ‖E A₀ - E 0‖ ≤ 18 * Cd * M ^ 5 * Cβ ^ 2 * (d + 3) ^ 2 * Real.exp (-(κ + 1) * d) *
      ‖t‖ ^ 2 * e ^ (-2 * ε) * aj ^ 4 * as ^ (-3 : ℝ) := by
  have hr : 0 < e ^ (-1 + ε) := Real.rpow_pos_of_pos he _
  have hK : 0 < 3 * (M * (d + 3)) * G :=
    mul_pos (mul_pos (by norm_num) (mul_pos hM (by linarith))) hG
  have hsmall : ∀ w : ℂ, ‖w‖ < e ^ (-1 + ε) / (3 * (M * (d + 3)) * G) →
      ∀ l, c * ‖w * Y l‖ < e ^ (-1 + ε) := by
    intro w hw l
    rw [norm_mul, show c * (‖w‖ * ‖Y l‖) = ‖w‖ * (c * ‖Y l‖) by ring]
    calc ‖w‖ * (c * ‖Y l‖) ≤ ‖w‖ * (3 * (M * (d + 3)) * G) :=
          mul_le_mul_of_nonneg_left (hY l) (norm_nonneg w)
      _ < e ^ (-1 + ε) / (3 * (M * (d + 3)) * G) * (3 * (M * (d + 3)) * G) :=
          mul_lt_mul_of_pos_right hw hK
      _ = e ^ (-1 + ε) := div_mul_cancel₀ _ hK.ne'
  have h0 : ∀ l, c * ‖(0 : ι → ℂ) l‖ < e ^ (-1 + ε) := fun l ↦ by simpa using hr
  have hE0 : ‖E 0‖ ≤ Cd * M ^ 3 * Real.exp (-(κ + 1) * d) := hBd 0 h0
  refine norm_le_localConstantRemoval (f := fun w ↦ E (fun l ↦ w * Y l) - E 0)
    (g := E A₀ - E 0) (fun ht ↦ congrArg (· - E 0) (hgauge (hsmall t ht))) ?_ ?_ ?_ ?_ ?_
    hder hCd hM hd hG he has
  · intro w hw
    have hw' : ‖w‖ < e ^ (-1 + ε) / (3 * (M * (d + 3)) * G) := mem_ball_zero_iff.1 hw
    exact ((hDiff w (hsmall w hw')).sub (differentiableAt_const (E 0))).differentiableWithinAt
  · intro w _
    have hneg : (fun l ↦ -w * Y l) = -(fun l ↦ w * Y l) := by
      funext l
      simp only [Pi.neg_apply, neg_mul]
    change E (fun l ↦ -w * Y l) - E 0 = E (fun l ↦ w * Y l) - E 0
    rw [hneg, hEven]
  · have hz : (fun l ↦ (0 : ℂ) * Y l) = 0 := funext fun l ↦ zero_mul _
    change E (fun l ↦ 0 * Y l) - E 0 = 0
    rw [hz, sub_self]
  · intro w hw
    have hw' : ‖w‖ < e ^ (-1 + ε) / (3 * (M * (d + 3)) * G) := mem_ball_zero_iff.1 hw
    calc ‖E (fun l ↦ w * Y l) - E 0‖ ≤ ‖E (fun l ↦ w * Y l)‖ + ‖E 0‖ := norm_sub_le _ _
      _ ≤ Cd * M ^ 3 * Real.exp (-(κ + 1) * d) + Cd * M ^ 3 * Real.exp (-(κ + 1) * d) :=
          add_le_add (hBd _ (hsmall w hw')) hE0
      _ = 2 * Cd * M ^ 3 * Real.exp (-(κ + 1) * d) := by ring
  · calc ‖E A₀ - E 0‖ ≤ ‖E A₀‖ + ‖E 0‖ := norm_sub_le _ _
      _ ≤ Cd * M ^ 3 * Real.exp (-(κ + 1) * d) + Cd * M ^ 3 * Real.exp (-(κ + 1) * d) :=
          add_le_add (hBd _ hA₀) hE0
      _ = 2 * Cd * M ^ 3 * Real.exp (-(κ + 1) * d) := by ring


/-- **eq:interacting-local-constant-removal at the chamber determinant term** (QED3.tex 31a47c5
l.18260–18313), REDUCTION. PREMISES, named first: eq:interacting-determinant-input on the ball
(`‖E_k^d(X, A)‖ ≤ C_d M³ e^{-(κ+1) d_M(X)}` whenever `L^k |A|_∞ < e^{-1+ε}`, l.17951–17955), and
eq:interacting-probe-derivative in the form `e (L^{2k} G) ≤ a_j² a_*^{-3/2} C_β`
(`mul_sqrt_mul_abs_rescaledProbe_sub_le`). With the constants of the analyticity and gauge
identity theorems of the carrier, at every level `k` of the step data, for a wall-connected
polymer `X` with the printed lift condition `2 s_X < ℓ_k` (`s_X = L^k M (d_M(X) + 3)`,
`ℓ_k = L^k L M K'` in sites), a real probe `B` with lattice first differences at most `G > 0`, and
`t` with `L^k |t B|_∞ < e^{-1+ε}`:
`|E_k^d(X, t B) - E_k^d(X, 0)| ≤ 18 C_d M⁵ C_β² (d + 3)² e^{-(κ+1)d} |t|² e^{-2ε} a_j⁴ a_*^{-3}`.
Proof: the lifted cube around a site of `X`, the gauge identity at `z = t`, evenness and
analyticity of `E_k^d(X, ·)`, and `norm_sub_le_localConstantRemoval_of_gauge`. -/
theorem exists_chargeCeiling_norm_chamberDeterminantTerm_sub_le_localConstantRemoval {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a₁ : ℝ, 0 ≤ a₁ ∧ ∃ a₂ : ℝ, 0 ≤ a₂ ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a₁ 2 ≤ (M : ℝ) →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a₂ 2 ≤ (M : ℝ) → Odd K' → 13 ≤ K' →
      ∀ (k : ℕ) (m : ℝ), 0 ≤ m → m ≤ 1 / (L ^ k : ℕ) → ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * e * αχ I) ^ 2 = 1) →
      ∀ X : Finset (Fin 3 → ZMod (L * K')),
      ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected →
      ∀ Cd κ : ℝ,
      (∀ A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
        (∀ l, ((L ^ k : ℕ) : ℝ) * ‖A l‖ < e ^ (-1 + ε)) →
        ‖chamberDeterminantTerm ρ L M K' k m e αχ X A‖ ≤
          Cd * (M : ℝ) ^ 3 * Real.exp (-(κ + 1) * Polymer.size (L * K') X)) →
      0 ≤ Cd →
      2 * (((L ^ k * M : ℕ) : ℝ) * (Polymer.size (L * K') X + 3)) <
        ((L ^ k * (L * (M * K')) : ℕ) : ℝ) →
      ∀ (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℝ) (G : ℝ),
      (∀ (μ ν : Fin 3) (x : Fin 3 → ZMod (L ^ k * (L * (M * K')))),
        |B ⟨x + Pi.single ν 1, μ⟩ - B ⟨x, μ⟩| ≤ G) → 0 < G →
      ∀ aj as Cβ : ℝ, e * (((L ^ k : ℕ) : ℝ) ^ 2 * G) ≤ aj ^ 2 * as ^ (-(3 / 2 : ℝ)) * Cβ →
      0 ≤ as →
      ∀ t : ℂ, (∀ l, ((L ^ k : ℕ) : ℝ) * ‖t * (B l : ℂ)‖ < e ^ (-1 + ε)) →
      ‖chamberDeterminantTerm ρ L M K' k m e αχ X (t • fun l ↦ (B l : ℂ)) -
          chamberDeterminantTerm ρ L M K' k m e αχ X 0‖ ≤
        18 * Cd * (M : ℝ) ^ 5 * Cβ ^ 2 * (Polymer.size (L * K') X + 3) ^ 2 *
          Real.exp (-(κ + 1) * Polymer.size (L * K') X) * ‖t‖ ^ 2 * e ^ (-2 * ε) * aj ^ 4 *
          as ^ (-3 : ℝ) := by
  obtain ⟨a₁, ha₁, ē₁, hē₁, HD⟩ :=
    exists_chargeCeiling_differentiableAt_chamberDeterminantTerm hρ hρ1 L hL hL5 hε hαh0 hαh1
  obtain ⟨a₂, ha₂, ē₂, hē₂, HG⟩ :=
    exists_chargeCeiling_chamberDeterminantTerm_smul_restrict_sub_gradient hρ hρ1 L hL hL5 hε
      hαh0 hαh1
  refine ⟨a₁, ha₁, a₂, ha₂, min ē₁ ē₂, lt_min hē₁ hē₂, fun M K' _ _ hLM hoddM h4 hthr₁ hthr₂
    hoddK h13 k m hm0 hm1 e he he₀ αχ hχ X hX Cd κ hdet hCd hlift B G hB hG0 aj as Cβ hder has
    t ht ↦ ?_⟩
  have hr : (0 : ℝ) < e ^ (-1 + ε) := Real.rpow_pos_of_pos he _
  have hn : L ^ k * M * (L * K') = L ^ k * (L * (M * K')) := by ring
  obtain ⟨⟨a, haX⟩⟩ := hX.nonempty
  obtain ⟨c₀, hc₀⟩ := LatticeGauge.exists_cubeIndex_eq hn a
  have hc₀X : cubeIndex (L ^ k * M) (L * K') c₀ ∈ X := by
    rw [hc₀]
    exact haX
  have hS4 := (liftedCube_gradient_and_abs_restrict_sub_le hn hX hc₀X hlift hB).2
  have hY : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3),
      ((L ^ k : ℕ) : ℝ) * ‖(if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then (B l : ℂ) -
        (gradient (Pi.single · 1) (fun c ↦ ∑ ν, B ⟨c₀, ν⟩ * ((c ν - c₀ ν).valMinAbs : ℝ)) l :
          ℂ) else 0)‖ ≤
        3 * ((M : ℝ) * (Polymer.size (L * K') X + 3)) * (((L ^ k : ℕ) : ℝ) ^ 2 * G) := by
    intro l
    rw [norm_ite_ofReal_sub_ofReal]
    calc ((L ^ k : ℕ) : ℝ) * |(if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then B l -
          gradient (Pi.single · 1) (fun c ↦ ∑ ν, B ⟨c₀, ν⟩ * ((c ν - c₀ ν).valMinAbs : ℝ)) l
          else 0)| ≤ ((L ^ k : ℕ) : ℝ) * (3 * (((L ^ k * M : ℕ) : ℝ) *
            (Polymer.size (L * K') X + 3)) * G) :=
          mul_le_mul_of_nonneg_left (hS4 l) (Nat.cast_nonneg _)
      _ = 3 * ((M : ℝ) * (Polymer.size (L * K') X + 3)) * (((L ^ k : ℕ) : ℝ) ^ 2 * G) := by
          push_cast
          ring
  have hG' : 0 < ((L ^ k : ℕ) : ℝ) ^ 2 * G :=
    mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos _)) 2) hG0
  have hA₀ : ∀ l, ((L ^ k : ℕ) : ℝ) * ‖(t • fun l ↦ (B l : ℂ)) l‖ < e ^ (-1 + ε) :=
    fun l ↦ by simpa only [Pi.smul_apply, smul_eq_mul] using ht l
  have h0 : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3),
      ((L ^ k : ℕ) : ℝ) * ‖if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then t * (B l : ℂ)
        else 0‖ < e ^ (-1 + ε) := fun l ↦ by
    split_ifs
    · exact ht l
    · simpa using hr
  exact norm_sub_le_localConstantRemoval_of_gauge
    (E := chamberDeterminantTerm ρ L M K' k m e αχ X) (c := ((L ^ k : ℕ) : ℝ))
    (G := ((L ^ k : ℕ) : ℝ) ^ 2 * G) (t := t) (A₀ := t • fun l ↦ (B l : ℂ))
    (Y := fun l ↦ if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then (B l : ℂ) -
      (gradient (Pi.single · 1) (fun c ↦ ∑ ν, B ⟨c₀, ν⟩ * ((c ν - c₀ ν).valMinAbs : ℝ)) l : ℂ)
      else 0)
    hdet
    (fun w hw ↦ by
      have hinner : DifferentiableAt ℂ (fun z : ℂ ↦
          fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) ↦
          z * (if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then (B l : ℂ) -
            (gradient (Pi.single · 1)
              (fun c ↦ ∑ ν, B ⟨c₀, ν⟩ * ((c ν - c₀ ν).valMinAbs : ℝ)) l : ℂ) else 0)) w :=
        differentiableAt_pi.2 fun l ↦ differentiableAt_id.mul_const _
      have hmem : IsLocallyGaugeBounded (L ^ k) (L * (M * K')) M ((5 * M : ℕ) : ℝ)
          (e ^ (-1 + ε)) (fun l ↦ w * (if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then
            (B l : ℂ) - (gradient (Pi.single · 1)
              (fun c ↦ ∑ ν, B ⟨c₀, ν⟩ * ((c ν - c₀ ν).valMinAbs : ℝ)) l : ℂ) else 0)) :=
        ⟨0, _, (zero_add _).symm, fun _ ↦ by simp, fun l ↦ (hw l).le,
          fun _ ↦ ⟨0, fun _ _ _ _ ↦ (show _ = (0 : ℝ) by simp).trans_le hr.le⟩⟩
      have hc := (HD M K' hLM hoddM h4 hthr₁ hoddK h13 k m hm0 hm1 e he
        (he₀.trans (min_le_left _ _)) _ hmem αχ hχ X hX).comp w hinner
      exact hc)
    (fun A ↦ chamberDeterminantTerm_neg k m e αχ X A) hder hCd (Nat.cast_pos.2 (NeZero.pos M))
    (Polymer.size_nonneg X) hG' he has hY hA₀
    (fun hsm ↦ HG M K' hLM hoddM h4 hthr₂ hoddK h13 k m hm0 hm1 e he
      (he₀.trans (min_le_right _ _)) αχ hχ X hX (fun l ↦ (B l : ℂ))
      (fun c ↦ ∑ ν, B ⟨c₀, ν⟩ * ((c ν - c₀ ν).valMinAbs : ℝ)) t h0 hsm)

/-- **The case `∂B_j = 0`** (QED3.tex 31a47c5 l.18314–18316, "When `∂B_j = 0`, `B_X = 0` and this
contribution vanishes"): with the constants of the carrier's gauge identity, at every level `k` of
the step data, for a wall-connected polymer `X` with the printed lift condition `2 s_X < ℓ_k`, a
real probe `B` with vanishing lattice first differences, and `t` with `L^k |t B|_∞ < e^{-1+ε}`:
`E_k^d(X, t B) = E_k^d(X, 0)`. No premise beyond the data. -/
theorem exists_chargeCeiling_chamberDeterminantTerm_smul_eq_of_firstDifference_eq {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ (M : ℝ) → Odd K' → 13 ≤ K' →
      ∀ (k : ℕ) (m : ℝ), 0 ≤ m → m ≤ 1 / (L ^ k : ℕ) → ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * e * αχ I) ^ 2 = 1) →
      ∀ X : Finset (Fin 3 → ZMod (L * K')),
      ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected →
      2 * (((L ^ k * M : ℕ) : ℝ) * (Polymer.size (L * K') X + 3)) <
        ((L ^ k * (L * (M * K')) : ℕ) : ℝ) →
      ∀ B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℝ,
      (∀ (μ ν : Fin 3) (x : Fin 3 → ZMod (L ^ k * (L * (M * K')))),
        B ⟨x + Pi.single ν 1, μ⟩ = B ⟨x, μ⟩) →
      ∀ t : ℂ, (∀ l, ((L ^ k : ℕ) : ℝ) * ‖t * (B l : ℂ)‖ < e ^ (-1 + ε)) →
      chamberDeterminantTerm ρ L M K' k m e αχ X (t • fun l ↦ (B l : ℂ)) =
        chamberDeterminantTerm ρ L M K' k m e αχ X 0 := by
  obtain ⟨a', ha', ē₀, hē₀, HG⟩ :=
    exists_chargeCeiling_chamberDeterminantTerm_smul_restrict_sub_gradient hρ hρ1 L hL hL5 hε
      hαh0 hαh1
  refine ⟨a', ha', ē₀, hē₀, fun M K' _ _ hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he he₀ αχ hχ
    X hX hlift B hB t ht ↦ ?_⟩
  have hr : (0 : ℝ) < e ^ (-1 + ε) := Real.rpow_pos_of_pos he _
  have hn : L ^ k * M * (L * K') = L ^ k * (L * (M * K')) := by ring
  obtain ⟨⟨a, haX⟩⟩ := hX.nonempty
  obtain ⟨c₀, hc₀⟩ := LatticeGauge.exists_cubeIndex_eq hn a
  have hc₀X : cubeIndex (L ^ k * M) (L * K') c₀ ∈ X := by
    rw [hc₀]
    exact haX
  have hB0 : ∀ (μ ν : Fin 3) (x : Fin 3 → ZMod (L ^ k * (L * (M * K')))),
      |B ⟨x + Pi.single ν 1, μ⟩ - B ⟨x, μ⟩| ≤ 0 := fun μ ν x ↦ by
    rw [hB, sub_self, abs_zero]
  have hS4 := (liftedCube_gradient_and_abs_restrict_sub_le hn hX hc₀X hlift hB0).2
  have hY : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3),
      (if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then (B l : ℂ) -
        (gradient (Pi.single · 1) (fun c ↦ ∑ ν, B ⟨c₀, ν⟩ * ((c ν - c₀ ν).valMinAbs : ℝ)) l :
          ℂ) else 0) = 0 := by
    intro l
    have h := hS4 l
    rw [mul_zero] at h
    rw [← norm_eq_zero, norm_ite_ofReal_sub_ofReal]
    exact le_antisymm h (abs_nonneg _)
  have h0 : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3),
      ((L ^ k : ℕ) : ℝ) * ‖if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then t * (B l : ℂ)
        else 0‖ < e ^ (-1 + ε) := fun l ↦ by
    split_ifs
    · exact ht l
    · simpa using hr
  have ht' : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3),
      ((L ^ k : ℕ) : ℝ) * ‖t * (if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then (B l : ℂ) -
        (gradient (Pi.single · 1) (fun c ↦ ∑ ν, B ⟨c₀, ν⟩ * ((c ν - c₀ ν).valMinAbs : ℝ)) l :
          ℂ) else 0)‖ < e ^ (-1 + ε) := fun l ↦ by
    rw [hY l, mul_zero, norm_zero, mul_zero]
    exact hr
  have hz : (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) ↦ t *
      (if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then (B l : ℂ) -
        (gradient (Pi.single · 1) (fun c ↦ ∑ ν, B ⟨c₀, ν⟩ * ((c ν - c₀ ν).valMinAbs : ℝ)) l :
          ℂ) else 0)) = 0 := funext fun l ↦ by
    rw [hY l, mul_zero, Pi.zero_apply]
  exact (HG M K' hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he he₀ αχ hχ X hX
    (fun l ↦ (B l : ℂ)) (fun c ↦ ∑ ν, B ⟨c₀, ν⟩ * ((c ν - c₀ ν).valMinAbs : ℝ)) t h0 ht').trans
    (congrArg (chamberDeterminantTerm ρ L M K' k m e αχ X) hz)

/-- **The lift condition holds at a single cube**: for `L ≥ 5`, `K' ≥ 13` and every level `k`, the
polymer `{a}` (size `d_M = 0`) obeys `2 s_X < ℓ_k`, i.e. `6 L^k M < L^k L M K'`. -/
theorem two_mul_cubeSide_mul_size_singleton_lt (L M K' k : ℕ) [NeZero L] [NeZero M] [NeZero K']
    (hL : 5 ≤ L) (h13 : 13 ≤ K') (a : Fin 3 → ZMod (L * K')) :
    2 * (((L ^ k * M : ℕ) : ℝ) * (Polymer.size (L * K') {a} + 3)) <
      ((L ^ k * (L * (M * K')) : ℕ) : ℝ) := by
  have hX : ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (({a} : Finset (Fin 3 → ZMod (L * K'))) : Set (Fin 3 → ZMod (L * K')))).Connected := by
    rw [Finset.coe_singleton, SimpleGraph.induce_singleton_eq_top]
    exact SimpleGraph.connected_top
  have hsize : Polymer.size (L * K') ({a} : Finset (Fin 3 → ZMod (L * K'))) = 0 :=
    le_antisymm (by simpa using Polymer.size_le_card_sub_one hX) (Polymer.size_nonneg _)
  rw [hsize]
  have hP : (0 : ℝ) < (L : ℝ) ^ k * M :=
    mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k) (Nat.cast_pos.2 (NeZero.pos M))
  have h65 : (65 : ℝ) ≤ (L : ℝ) * K' := by
    have h : 65 ≤ L * K' := le_trans (by norm_num) (Nat.mul_le_mul hL h13)
    exact_mod_cast h
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h65 hP.le]

end AbelianGauge
