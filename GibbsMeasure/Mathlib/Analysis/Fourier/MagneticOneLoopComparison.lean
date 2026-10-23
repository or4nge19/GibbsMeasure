/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticAveragingRegulator

/-!
# The comparison of the averaging regulator with another admissible regulator

Bałaban's conditional covariance `𝒢_B = G - G Q† 𝖬 Q G`, `G = (H + W_B)⁻¹_⋆`, splits the trace
against a vertex `O` into the regulated half-trace of Bałaban's infrared term and a block-mass
term (`traceCell_sub_star_split`, `averagingCovariance`). Combined with the admissibility of the
averaging regulator, the block-mass bound and the change of regulator:

* `norm_add_sum_regulatedTrace_averaging_le`: **the comparison remainder of the one-loop drift**
  ([CA] (one-loop-drift-3)). If `X = -∑_q ½ Tr_□ (𝒢_B ⋆ O)₂` (the bare-trace identity) and `W'_q`
  is admissible, then `|X + ∑_q τ_q[W'_q]| ≤ |S| (C_reg + C_S) h F²`.

Its hypotheses are the natural bounds of `H`, `O`, `D` ([CA] Lemma background-generators), the
averaging bounds and lower bounds WB-1 to WB-5 of the assumption register (T. Bałaban, CMP 95
(1984), 17, Proposition 1.1, (1.42)–(1.45), (1.99)–(1.101); CMP 98 (1985), 17, (139), (143);
Poincaré on the unit cubes), the admissibility of `W'` and the bare-trace identity for `X`.
`periodic_averagingRegulator`, `smooth_averagingRegulator`: the regularity of `W_B`.

## References

* [CA] *Theorem 0: complete account*, §10.6, Theorem (one-loop drift), Proposition (bare-trace),
  Proposition (admissible regulator and bounded block-mass term).
-/

@[expose] public section

open Complex Finset MeasureTheory
open scoped ContDiff Matrix

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Periodic

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {θ : ι → ι → ℝ}

omit [Fintype ι] in
theorem Jet.periodic_const (P : A) : (Jet.const P : Jet ι A).Periodic :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem periodic_landauGreen {D Dd Q' Q'd : Jet ι A} (hD : D.Periodic) (hDd : Dd.Periodic)
    (hQ' : Q'.Periodic) (hQ'd : Q'd.Periodic) (p : A) :
    (landauGreen θ D Dd Q' Q'd p).Periodic :=
  (((hDd.star hD).add (hQ'd.star hQ')).add (Jet.periodic_const _)).starInv

theorem periodic_landauMass {G' Q' Q'd : Jet ι A} (hG' : G'.Periodic) (hQ' : Q'.Periodic)
    (hQ'd : Q'd.Periodic) (p' : A) : (landauMass θ G' Q' Q'd p').Periodic :=
  ((((hQ'.star hG').star hG').star hQ'd).add (Jet.periodic_const _)).starInv

theorem periodic_averagingRegulator {Q Qd D Dd Q' Q'd : Jet ι A} (hQ : Q.Periodic)
    (hQd : Qd.Periodic) (hD : D.Periodic) (hDd : Dd.Periodic) (hQ' : Q'.Periodic)
    (hQ'd : Q'd.Periodic) (p p' : A) :
    (averagingRegulator θ Q Qd D Dd Q' Q'd p p').Periodic := by
  have hG := periodic_landauGreen (θ := θ) hD hDd hQ' hQ'd p
  have hM := periodic_landauMass (θ := θ) hG hQ' hQ'd p'
  exact (hQd.star hQ).sub (((hD.star hG).star hQ'd).star (((hM.star hQ').star hG).star hDd))

end Periodic

end MagneticSymbol

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Smooth

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {θ : ι → ι → ℝ}

theorem smooth_averagingRegulator {Q Qd D Dd Q' Q'd : Jet ι A} (hQ : Q.Smooth)
    (hQd : Qd.Smooth) (hD : D.Smooth) (hDd : Dd.Smooth) (hQ' : Q'.Smooth) (hQ'd : Q'd.Smooth)
    {p p' : A} (hu : ∀ κ, IsUnit ((star θ Dd D + star θ Q'd Q' + Jet.const (1 - p)).c₀ κ))
    (hu' : ∀ κ, IsUnit ((star θ (star θ (star θ Q' (landauGreen θ D Dd Q' Q'd p))
      (landauGreen θ D Dd Q' Q'd p)) Q'd + Jet.const (1 - p')).c₀ κ)) :
    (averagingRegulator θ Q Qd D Dd Q' Q'd p p').Smooth := by
  have hG : (landauGreen θ D Dd Q' Q'd p).Smooth :=
    (((hDd.star hD).add (hQ'd.star hQ')).add (Jet.smooth_const _)).starInv hu
  have hM : (landauMass θ (landauGreen θ D Dd Q' Q'd p) Q' Q'd p').Smooth :=
    ((((hQ'.star hG).star hG).star hQ'd).add (Jet.smooth_const _)).starInv hu'
  exact (hQd.star hQ).sub (((hD.star hG).star hQ'd).star (((hM.star hQ').star hG).star hDd))

end Smooth

section Split

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {θ : ι → ι → ℝ}

/-- **The split of the trace against Bałaban's conditional covariance**
`𝒢_B = G - G Q† 𝖬 Q G` ([CA] (representation-covariance-1), proof of Proposition bare-trace):
`Tr_□ (𝒢_B ⋆ O)₂ = Tr_□ (G ⋆ O)₂ - Tr_□ (𝖬 ⋆ Q G O G Q†)₂`, by associativity and the
cyclicity of the trace per cell. -/
theorem traceCell_sub_star_split (hθ : ∀ a b, θ b a = -θ a b)
    {G Q Qd Mb O : Jet ι (Matrix n n ℂ)} (hG : G.Smooth) (hQ : Q.Smooth) (hQd : Qd.Smooth)
    (hMb : Mb.Smooth) (hO : O.Smooth) (hGp : G.Periodic) (hQp : Q.Periodic)
    (hQdp : Qd.Periodic) (hMbp : Mb.Periodic) (hOp : O.Periodic) :
    traceCell (star θ (G - star θ (star θ (star θ (star θ G Qd) Mb) Q) G) O).c₂ =
      traceCell (star θ G O).c₂ -
        traceCell (star θ Mb (star θ (star θ (star θ (star θ Q G) O) G) Qd)).c₂ := by
  set P := star θ G Qd
  have hP : P.Smooth := hG.star hQd
  have hPp : P.Periodic := hGp.star hQdp
  set Z := star θ (star θ (star θ P Mb) Q) G
  have hZ : Z.Smooth := ((hP.star hMb).star hQ).star hG
  rw [sub_star hG hZ]
  have e : (star θ G O - star θ Z O).c₂ = fun κ ↦ (star θ G O).c₂ κ - (star θ Z O).c₂ κ :=
    rfl
  rw [e, traceCell_sub (hG.star hO).2.2.continuous (hZ.star hO).2.2.continuous]
  congr 1
  have h1 : star θ Z O = star θ P (star θ Mb (star θ Q (star θ G O))) := by
    rw [star_assoc ((hP.star hMb).star hQ) hG hO, star_assoc (hP.star hMb) hQ (hG.star hO),
      star_assoc hP hMb (hQ.star (hG.star hO))]
  have hY : (star θ Mb (star θ Q (star θ G O))).Smooth := hMb.star (hQ.star (hG.star hO))
  have hYp : (star θ Mb (star θ Q (star θ G O))).Periodic :=
    hMbp.star (hQp.star (hGp.star hOp))
  rw [h1, traceCell_star_comm hθ hP hY hPp hYp, star_assoc hMb (hQ.star (hG.star hO)) hP,
    ← star_assoc hQ hG hO, ← star_assoc ((hQ.star hG).star hO) hG hQd]

end Split

end MagneticSymbol

namespace MagneticSymbol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Comparison

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- **Bałaban's conditional covariance** `𝒢_B = G - G Q† 𝖬 Q G`, with `G = (H + W)⁻¹_⋆` and
`𝖬 = (Q G Q† + 1 - p_k)⁻¹_⋆` ([CA] (representation-covariance-1); `W` is Bałaban's infrared
term, `averagingRegulator`). -/
noncomputable def averagingCovariance (θ : ι → ι → ℝ) (H W Q Qd : Jet ι A) (pk : A) :
    Jet ι A :=
  starInv θ (H + W) - star θ (star θ (star θ (star θ (starInv θ (H + W)) Qd)
    (starInv θ (star θ (star θ Q (starInv θ (H + W))) Qd + Jet.const (1 - pk)))) Q)
      (starInv θ (H + W))

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The comparison of the averaging regulator with an admissible regulator** ([CA] Theorem
one-loop-drift, (one-loop-drift-3): the remainder `C_cmp`). Over a finite set of sectors `q`,
let `X = -∑_q ½ Tr_□ (𝒢_B ⋆ O)₂` be the trace of the bare one-loop numbers against Bałaban's
conditional covariance (the bare-trace identity), and let `W'_q` be admissible. Suppose:
* the natural bounds of the background `H`, the vertex `O` and the gauge map `D` (Lemma
  background-generators);
* the bounds of the averagings `Q`, `Q'` (WB-4: CMP 98 (139), (143));
* the lower bounds WB-5 (`hG'`), WB-2 (`hM'`), WB-1 (`hcoer`) and WB-3 (`h7`) (CMP 95
  Proposition 1.1, (1.42)–(1.45), (1.99)–(1.101), Poincaré on the unit cubes).
Then `|X + ∑_q τ_q[W'_q]| ≤ |S| (C_reg + C_S) h F²`, with
`C_reg = regulatorConst d (min γ'' γ₀) (max C_v' C_v) (max C₁' C₁) C_H` and
`C_S = blockMassConst`: the admissibility of Bałaban's `W_B` (`isNatAdmissible_averagingRegulator`),
the block-mass bound (`norm_blockMassTrace_le`), the split of the trace against `𝒢_B`
(`traceCell_sub_star_split`) and the change of regulator (`norm_add_sum_regulatedTrace_le_nat`). -/
theorem norm_add_sum_regulatedTrace_averaging_le {S : Type*} [Fintype S]
    {θ : S → ι → ι → ℝ} (hθ : ∀ q a b, θ q b a = -θ q a b) {F : ℝ} (hF : 0 ≤ F)
    (hθF : ∀ q a b, |θ q a b| ≤ F) {J Ji Js Jsi : S → (ι → ℝ) → Matrix n n ℂ}
    (hJ : ∀ q κ, J q κ * Ji q κ = 1) (hJ' : ∀ q κ, Ji q κ * J q κ = 1)
    (hJh : ∀ q κ, (J q κ).IsHermitian) (hJic : ∀ q, Continuous (Ji q))
    (hJi : ∀ q κ, ‖Ji q κ‖ ≤ 1) (hJs : ∀ q κ, Js q κ * Jsi q κ = 1)
    (hJs' : ∀ q κ, Jsi q κ * Js q κ = 1) (hJsh : ∀ q κ, (Js q κ).IsHermitian)
    (hJsi : ∀ q κ, ‖Jsi q κ‖ ≤ 1) {H O W' Q Qd D Dd Q' Q'd : S → Jet ι (Matrix n n ℂ)}
    (hHs : ∀ q, (H q).Smooth) (hOs : ∀ q, (O q).Smooth) (hW's : ∀ q, (W' q).Smooth)
    (hQs : ∀ q, (Q q).Smooth) (hQds : ∀ q, (Qd q).Smooth) (hDs : ∀ q, (D q).Smooth)
    (hDds : ∀ q, (Dd q).Smooth) (hQ's : ∀ q, (Q' q).Smooth) (hQ'ds : ∀ q, (Q'd q).Smooth)
    (hHp : ∀ q, (H q).Periodic) (hOp : ∀ q, (O q).Periodic) (hW'p : ∀ q, (W' q).Periodic)
    (hQp : ∀ q, (Q q).Periodic) (hQdp : ∀ q, (Qd q).Periodic) (hDp : ∀ q, (D q).Periodic)
    (hDdp : ∀ q, (Dd q).Periodic) (hQ'p : ∀ q, (Q' q).Periodic)
    (hQ'dp : ∀ q, (Q'd q).Periodic) {p p' pk : Matrix n n ℂ} (hp : ‖1 - p‖ ≤ 1)
    (hp' : ‖1 - p'‖ ≤ 1) (hpk : ‖1 - pk‖ ≤ 1)
    {CH h CQ CD γ' γ₄ γ₀ γ₇ γ'' Cv' C₁' : ℝ} (hγ' : 0 < γ') (hγ₄ : 0 < γ₄) (hγ₀ : 0 < γ₀)
    (hγ₇ : 0 < γ₇) (hγ'' : 0 < γ'')
    (hH : ∀ q, (H q).SandwichBounded (Ji q) (Ji q) F CH)
    (hO : ∀ q, (O q).SandwichBounded (Ji q) (Ji q) F (CH * h))
    (hD : ∀ q, (D q).SandwichBounded (Ji q) 1 F CD)
    (hDd : ∀ q, (Dd q).SandwichBounded 1 (Ji q) F CD)
    (hDJ : ∀ q, (D q).SandwichBounded 1 (Jsi q) F CD)
    (hDdJ : ∀ q, (Dd q).SandwichBounded (Jsi q) 1 F CD)
    (hQ : ∀ q, (Q q).SandwichBounded 1 1 F CQ) (hQd : ∀ q, (Qd q).SandwichBounded 1 1 F CQ)
    (hQ' : ∀ q, (Q' q).SandwichBounded 1 1 F CQ)
    (hQ'd : ∀ q, (Q'd q).SandwichBounded 1 1 F CQ)
    (hG' : ∀ q κ (v : n → ℂ), γ' * RCLike.re (Star.star (Js q κ *ᵥ v) ⬝ᵥ (Js q κ *ᵥ v)) ≤
      RCLike.re (Star.star v ⬝ᵥ ((star (θ q) (Dd q) (D q) + star (θ q) (Q'd q) (Q' q) +
        Jet.const (1 - p)).c₀ κ *ᵥ v)))
    (hM' : ∀ q κ (v : n → ℂ), γ₄ * RCLike.re (Star.star v ⬝ᵥ v) ≤
      RCLike.re (Star.star v ⬝ᵥ ((star (θ q) (star (θ q) (star (θ q) (Q' q)
        (landauGreen (θ q) (D q) (Dd q) (Q' q) (Q'd q) p))
        (landauGreen (θ q) (D q) (Dd q) (Q' q) (Q'd q) p)) (Q'd q) +
          Jet.const (1 - p')).c₀ κ *ᵥ v)))
    (hcoer : ∀ q κ (v : n → ℂ), γ₀ * RCLike.re (Star.star (J q κ *ᵥ v) ⬝ᵥ (J q κ *ᵥ v)) ≤
      RCLike.re (Star.star v ⬝ᵥ (((H q).c₀ κ + (averagingRegulator (θ q) (Q q) (Qd q) (D q)
        (Dd q) (Q' q) (Q'd q) p p').c₀ κ) *ᵥ v)))
    (h7 : ∀ q κ (v : n → ℂ), γ₇ * RCLike.re (Star.star v ⬝ᵥ v) ≤
      RCLike.re (Star.star v ⬝ᵥ ((star (θ q) (star (θ q) (Q q) (starInv (θ q) (H q +
        averagingRegulator (θ q) (Q q) (Qd q) (D q) (Dd q) (Q' q) (Q'd q) p p'))) (Qd q) +
          Jet.const (1 - pk)).c₀ κ *ᵥ v)))
    (hQpk : ∀ q, (Q q).IsLeftProj pk) (hQdpk : ∀ q, (Qd q).IsRightProj pk)
    (hQ'dp' : ∀ q, (Q'd q).IsRightProj p')
    (hW' : ∀ q, IsNatAdmissible (J q) (Ji q) F γ'' Cv' C₁' (H q) (W' q)) {X : ℂ}
    (hX : X = -∑ q, (1 / 2 : ℂ) * traceCell (star (θ q) (averagingCovariance (θ q) (H q)
      (averagingRegulator (θ q) (Q q) (Qd q) (D q) (Dd q) (Q' q) (Q'd q) p p') (Q q) (Qd q) pk)
        (O q)).c₂) :
    ‖X + ∑ q, regulatedTrace (θ q) (H q) (O q) (W' q)‖ ≤
      Fintype.card S * ((regulatorConst (Fintype.card ι) (min γ'' γ₀)
        (max Cv' (averagingConst (Fintype.card ι) CQ CD γ' γ₄))
        (max C₁' ((Matrix.traceNorm pk + Matrix.traceNorm p') *
          averagingConst (Fintype.card ι) CQ CD γ' γ₄)) CH +
        blockMassConst (Fintype.card ι) CH (averagingConst (Fintype.card ι) CQ CD γ' γ₄) CQ γ₀ γ₇
          (Matrix.traceNorm pk)) * h * F ^ 2) := by
  set WB : S → Jet ι (Matrix n n ℂ) := fun q ↦
    averagingRegulator (θ q) (Q q) (Qd q) (D q) (Dd q) (Q' q) (Q'd q) p p' with hWB_def
  have hone : ∀ κ : ι → ℝ, ‖(fun _ ↦ (1 : Matrix n n ℂ)) κ‖ ≤ 1 := fun _ ↦
    Matrix.l2_opNorm_one_le
  have hWB (q : S) := isNatAdmissible_averagingRegulator (hθF q) hF (hJi q) (hJic q) (hJs q)
    (hJs' q) (hJsh q) (hJsi q) (hQs q) (hQds q) (hDs q) (hDds q) (hQ's q) (hQ'ds q) hp hp' hγ'
    hγ₄ (hQ q) (hQd q) (hQ' q) (hQ'd q) (hD q) (hDd q) (hDJ q) (hDdJ q) (hG' q) (hM' q)
    (hcoer q) (hQdpk q) (hQ'dp' q)
  have hWBs (q : S) : (WB q).Smooth := by
    refine smooth_averagingRegulator (hQs q) (hQds q) (hDs q) (hDds q) (hQ's q) (hQ'ds q)
      (fun κ ↦ ?_) (fun κ ↦ ?_)
    · exact Matrix.isUnit_of_mul_re_dotProduct_mulVec_le
        ⟨⟨Js q κ, Jsi q κ, hJs q κ, hJs' q κ⟩, rfl⟩ hγ' (hG' q κ)
    · exact Matrix.isUnit_of_mul_re_dotProduct_le hγ₄ (hM' q κ)
  have hWBp (q : S) : (WB q).Periodic :=
    periodic_averagingRegulator (hQp q) (hQdp q) (hDp q) (hDdp q) (hQ'p q) (hQ'dp q) p p'
  have hQJ (q : S) : (Q q).SandwichBounded (fun _ ↦ 1) (Ji q) F CQ :=
    ((hQ q).mul_left_right hone (hJi q)).congr_weights (fun κ ↦ by simp) (fun κ ↦ by simp)
  have hQdJ (q : S) : (Qd q).SandwichBounded (Ji q) (fun _ ↦ 1) F CQ :=
    ((hQd q).mul_left_right (hJi q) hone).congr_weights (fun κ ↦ by simp) (fun κ ↦ by simp)
  have hB (q : S) := norm_blockMassTrace_le (hθF q) hF (hJ q) (hJ' q) (hJh q) (hHs q) (hOs q)
    (hWBs q) (hQs q) (hQds q) hpk hγ₀ hγ₇ (hWB q) (hH q) (hO q) (hQJ q) (hQdJ q) (h7 q)
    (hQpk q)
  refine norm_add_sum_regulatedTrace_le_nat hθ hF hθF hJ hJ' hJh hJic hHs hOs hWBs hW's hHp hOp
    hWBp hW'p hγ₀ hγ'' hH hO hWB hW' hB ?_
  rw [hX, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  obtain ⟨hu, -⟩ := (hWB q).isUnit_and_sandwichBound (hJ q) (hJ' q) (hJh q) hγ₀
  have hG : (starInv (θ q) (H q + WB q)).Smooth := ((hHs q).add (hWBs q)).starInv hu
  have hGp : (starInv (θ q) (H q + WB q)).Periodic := ((hHp q).add (hWBp q)).starInv
  have hMu (κ : ι → ℝ) := Matrix.isUnit_of_mul_re_dotProduct_le hγ₇ (h7 q κ)
  have hMb := ((((hQs q).star hG).star (hQds q)).add (Jet.smooth_const _)).starInv
    (θ := θ q) hMu
  have hMbp : (starInv (θ q) (star (θ q) (star (θ q) (Q q) (starInv (θ q) (H q + WB q)))
      (Qd q) + Jet.const (1 - pk))).Periodic :=
    ((((hQp q).star hGp).star (hQdp q)).add (Jet.periodic_const _)).starInv
  rw [averagingCovariance, traceCell_sub_star_split (hθ q) hG (hQs q) (hQds q) hMb (hOs q) hGp
    (hQp q) (hQdp q) hMbp (hOp q), regulatedTrace]
  ring

end Comparison

end MagneticSymbol
