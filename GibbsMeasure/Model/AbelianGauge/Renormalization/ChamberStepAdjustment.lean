/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepActivity

/-!
# The adjustment does not change the evaluated activity of the step

The adjustment step of the proof of `thm:rgnl-current-step` (QED3.tex 31a47c5 l.12817–12821):
"On inserted fields adjustment changes no value: `ev R𝓔(X) = ev (R𝓔)^nat(X)`. The equality is
the telescoping reconstruction identity for a small polymer and the definition for a large one."
Here `ev` inserts the outgoing fields: the block scaling `S_L` of the level-`k` legs
(`chamberLegScaling`) followed by the level-`k + 1` evaluation `pairMap (evalMatrix H δ)
(evalMatrix H̄ δ̄)` of `chamberStepInteraction`, whose pair legs carry the covariant Hölder
quotients `δ = chamberPairQuotient` of the level-`k + 1` transports.

* `pairMap_evalMatrix_holderQuotient_single_fst`,
  `pairMap_evalMatrix_holderQuotient_single_fst_bar`: the evaluated fields obey the Hölder
  relation of their quotients, `ψ(a) = U(a, b) ψ(b) - D(a, b) χ(a, b)` (the definition of
  `Matrix.holderQuotient`, l.10622–10629).
* `rpow_neg_one_mul_div_pow_succ_rpow`, `pairMap_chamberPairQuotient_single`,
  `map_chamberLegScaling_holder` (unbarred `i = 0` and barred `i = 1`): through the block scaling
  (`ψ ↦ L⁻¹ ψ`, `χ ↦ L^{-1-α} χ`, the level-`k` weight `d^α` at mesh `L^{-k}` against the
  level-`k + 1` weight at mesh `L^{-k-1}`) these are the Hölder relations `hH`, `hHb` of
  `map_ι_chainImg` at the chain transports `u σ σ` of the level-`k` chain images, whenever the
  level-`k + 1` transport of the scaled pair is `u σ(a) σ(b)`.
* `map_adjustFamily_chamberChainImg`: hence `ev (R𝓔)^nat(X) = ev R𝓔(X)` for every connected
  polymer `X` and every family (`map_adjustFamily`, `map_ι_chainImg`). REDUCTION on the transport
  identity `hU`: on the distinct chain pairs `(a, b)` of a small `X`, the level-`k + 1` transport
  `U_{B'}(a, b)` is `U_ζ(a, b) σ_X(a) σ_X(b)` (at the step: the scaling `q' = L^{1/2} q` of
  `connectionScale` and the antiperiodic seam, `U_{A_χ}(a, b) = σ_X(a) σ_X(b)`, route step B5).
  Witness of `hU` and `σ² = 1`: `pairTransport_chainPair_witness` (any connection, the same
  charge and torus on both levels, signs `1`; the antiperiodic instance is the owed identity).

## References

* QED3.tex 31a47c5: l.12817–12821 (proof of thm:rgnl-current-step); eq:rg-adjustment-definition
  l.9410–9419 and the chain images l.9371–9407; the Hölder quotients l.10622–10629.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm SimpleGraph

namespace AbelianGauge.Extraction

section Holder

variable {W Q V s : Type*} [Fintype W] [DecidableEq W] [Fintype s] [DecidableEq s] [Fintype Q]
  [Finite V] [LinearOrder V] [LinearOrder ((W × s) ⊕ (Q × s))]

/-- **The Hölder relation of the evaluated fields** (QED3.tex 31a47c5 l.10622–10629, the
quotient `χ = δ_{α,B} ψ`): for the evaluation `pairMap (evalMatrix H δ) M̄` with
`δ = holderQuotient fst snd D U`, the image of `ψ(fst p, β)` is `U p` times that of
`ψ(snd p, β)` minus `D p` times that of `χ(p, β)`. -/
theorem pairMap_evalMatrix_holderQuotient_single_fst (H : Matrix (W × s) V ℂ)
    (fst snd : Q → W) (D : Q → ℝ) (U : Q → ℂ) (M : Matrix V ((W × s) ⊕ (Q × s)) ℂ) (p : Q)
    (β : s) (hD : (D p : ℂ) ≠ 0) :
    pairMap (evalMatrix H (Matrix.holderQuotient (s := s) fst snd D U)) M
        (Pi.single (toLex (Sum.inl (fst p, β), 0)) 1) =
      U p • pairMap (evalMatrix H (Matrix.holderQuotient (s := s) fst snd D U)) M
          (Pi.single (toLex (Sum.inl (snd p, β), 0)) 1) -
        (D p : ℂ) • pairMap (evalMatrix H (Matrix.holderQuotient (s := s) fst snd D U)) M
          (Pi.single (toLex (Sum.inr (p, β), 0)) 1) := by
  have := Fintype.ofFinite V
  rw [pairMap_single_zero, pairMap_single_zero, pairMap_single_zero, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [smul_smul, smul_smul, ← sub_smul, evalMatrix_apply_inl, evalMatrix_apply_inl,
    evalMatrix_apply_inr, ← Matrix.mul_apply, Matrix.holderQuotient_mul_apply]
  have e : (RCLike.ofReal (D p) : ℂ) = ((D p : ℝ) : ℂ) := rfl
  dsimp only
  simp only [e]
  congr 1
  field_simp
  ring

/-- **The barred Hölder relation of the evaluated fields**: the same relation for the barred
evaluation `pairMap M (evalMatrix H̄ δ̄)` at the barred generators. -/
theorem pairMap_evalMatrix_holderQuotient_single_fst_bar (H : Matrix (W × s) V ℂ)
    (fst snd : Q → W) (D : Q → ℝ) (U : Q → ℂ) (M : Matrix V ((W × s) ⊕ (Q × s)) ℂ) (p : Q)
    (β : s) (hD : (D p : ℂ) ≠ 0) :
    pairMap M (evalMatrix H (Matrix.holderQuotient (s := s) fst snd D U))
        (Pi.single (toLex (Sum.inl (fst p, β), 1)) 1) =
      U p • pairMap M (evalMatrix H (Matrix.holderQuotient (s := s) fst snd D U))
          (Pi.single (toLex (Sum.inl (snd p, β), 1)) 1) -
        (D p : ℂ) • pairMap M (evalMatrix H (Matrix.holderQuotient (s := s) fst snd D U))
          (Pi.single (toLex (Sum.inr (p, β), 1)) 1) := by
  have := Fintype.ofFinite V
  rw [pairMap_single_one, pairMap_single_one, pairMap_single_one, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [smul_smul, smul_smul, ← sub_smul, evalMatrix_apply_inl, evalMatrix_apply_inl,
    evalMatrix_apply_inr, ← Matrix.mul_apply, Matrix.holderQuotient_mul_apply]
  have e : (RCLike.ofReal (D p) : ℂ) = ((D p : ℝ) : ℂ) := rfl
  dsimp only
  simp only [e]
  congr 1
  field_simp
  ring

end Holder

section Chamber

/-- **The Hölder weights of two levels** (QED3.tex 31a47c5 l.10863–10866 with l.10622–10629):
the level-`k` weight `d^α` at mesh `L^{-k}` times the scaling `L^{-1-α}` of a pair leg is the
scaling `L^{-1}` of an ordinary leg times the level-`k + 1` weight at mesh `L^{-k-1}`. -/
theorem rpow_neg_one_mul_div_pow_succ_rpow (L : ℕ) [NeZero L] (k : ℕ) {m : ℝ} (hm : 0 ≤ m)
    (α : ℝ) :
    (L : ℝ) ^ (-1 : ℝ) * (m / ((L ^ (k + 1) : ℕ) : ℝ)) ^ α =
      (m / ((L ^ k : ℕ) : ℝ)) ^ α * (L : ℝ) ^ (-1 - α) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  rw [Nat.cast_pow, Nat.cast_pow, pow_succ, ← div_div,
    Real.div_rpow (div_nonneg hm (pow_nonneg hL.le k)) hL.le, Real.rpow_sub hL]
  ring

variable {T K sc sc' : ℕ} [NeZero T] [NeZero K] [NeZero sc]
  [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] [LinearOrder (ActivityLeg T sc' (Fin 2 ⊕ Fin 2))]
  {V : Type*} [Finite V] [LinearOrder V]

/-- **The level-`k + 1` Hölder relation of a pair leg** (QED3.tex 31a47c5 l.10622–10629, at
`chamberPairQuotient`): `ψ(a) = U_{B'}(a, b) ψ(b) - d_{k+1}(a, b)^α χ(a, b)`, unbarred and barred
(the barred quotient is at `-B'`, its transport `U_{B'}(a, b)⁻¹`). -/
theorem pairMap_chamberPairQuotient_single (L : ℕ) [NeZero L] (k : ℕ)
    (H Hb : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) V ℂ) (q' α : ℝ)
    (B' : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (p : HolderPair T sc') (β : Fin 2 ⊕ Fin 2)
    (i : Fin 2) :
    pairMap (evalMatrix H (chamberPairQuotient L (k + 1) sc' q' α B'))
        (evalMatrix Hb (chamberPairQuotient L (k + 1) sc' q' α (-B')))
        (Pi.single (toLex (Sum.inl (p.1.1, β), i)) 1) =
      (if i = 0 then pairTransport q' B' p.1.1.1 p.1.2.1
        else (pairTransport q' B' p.1.1.1 p.1.2.1)⁻¹) •
        pairMap (evalMatrix H (chamberPairQuotient L (k + 1) sc' q' α B'))
          (evalMatrix Hb (chamberPairQuotient L (k + 1) sc' q' α (-B')))
          (Pi.single (toLex (Sum.inl (p.1.2, β), i)) 1) -
      (((max (ZMod.torusSupDist p.1.1.1 p.1.2.1 : ℝ) 1 / ((L ^ (k + 1) : ℕ) : ℝ)) ^ α : ℝ) : ℂ) •
        pairMap (evalMatrix H (chamberPairQuotient L (k + 1) sc' q' α B'))
          (evalMatrix Hb (chamberPairQuotient L (k + 1) sc' q' α (-B')))
          (Pi.single (toLex (Sum.inr (p, β), i)) 1) := by
  have hD : (((max (ZMod.torusSupDist p.1.1.1 p.1.2.1 : ℝ) 1 /
      ((L ^ (k + 1) : ℕ) : ℝ)) ^ α : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (div_pos (lt_max_of_lt_right one_pos)
      (Nat.cast_pos.2 (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _))) _).ne'
  fin_cases i
  · exact pairMap_evalMatrix_holderQuotient_single_fst H (fun x : HolderPair T sc' ↦ x.1.1)
      (fun x ↦ x.1.2) (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 /
        ((L ^ (k + 1) : ℕ) : ℝ)) ^ α) (fun x ↦ pairTransport q' B' x.1.1.1 x.1.2.1) _ p β hD
  · have h := pairMap_evalMatrix_holderQuotient_single_fst_bar Hb
      (fun x : HolderPair T sc' ↦ x.1.1) (fun x ↦ x.1.2)
      (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ((L ^ (k + 1) : ℕ) : ℝ)) ^ α)
      (fun x ↦ pairTransport q' (-B') x.1.1.1 x.1.2.1)
      (evalMatrix H (chamberPairQuotient L (k + 1) sc' q' α B')) p β hD
    rw [pairTransport_neg_eq_inv] at h
    exact h

/-- **The Hölder relations `hH`, `hHb` of the chain images at the step's evaluation**
(QED3.tex 31a47c5 l.12817–12821, l.9397–9407 "the chain images satisfy the Hölder relations"):
for the evaluation `ev = pairMap (evalMatrix H δ) (evalMatrix H̄ δ̄) ∘ S_L` (level-`k + 1`
quotients `δ`, `δ̄` of `B'`, the block scaling `S_L` of `chamberLegScaling`) and a distinct chain
pair `(a, b)` of `X` (`torusSupDist_le_of_isChainPair`),
`ev ψ(a) = U' ev ψ(b) - d_k(a, b)^α ev χ(a, b)` with the level-`k` weight `d_k^α` (mesh
`L^{-k}`) and the level-`k + 1` transport `U'` of the scaled pair, unbarred (`i = 0`, `U'`) and
barred (`i = 1`, `U'⁻¹`). -/
theorem map_chamberLegScaling_holder (L : ℕ) [NeZero L] (k : ℕ) (hT : sc * K = T)
    (hsc : sc ≤ sc') (H Hb : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) V ℂ) (q' α : ℝ)
    (B' : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) {X : Finset (Fin 3 → ZMod K)}
    {a b : ChamberSite T} (hab : a ≠ b)
    (hc : IsChainPair (cubeWallGraph (Fin 3) (ZMod K)) (fun v ↦ cubeIndex sc K v.1)
      (cubeCentreSite hT) X a b) (β : Fin 2 ⊕ Fin 2) (i : Fin 2) :
    map (pairMap (evalMatrix H (chamberPairQuotient L (k + 1) sc' q' α B'))
        (evalMatrix Hb (chamberPairQuotient L (k + 1) sc' q' α (-B'))))
        (map (chamberLegScaling rfl hsc (L : ℝ) α) (gen (toLex (Sum.inl (a, β), i)))) =
      (if i = 0 then pairTransport q' B' a.1 b.1 else (pairTransport q' B' a.1 b.1)⁻¹) •
        map (pairMap (evalMatrix H (chamberPairQuotient L (k + 1) sc' q' α B'))
          (evalMatrix Hb (chamberPairQuotient L (k + 1) sc' q' α (-B'))))
          (map (chamberLegScaling rfl hsc (L : ℝ) α) (gen (toLex (Sum.inl (b, β), i)))) -
      (((max (ZMod.torusSupDist a.1 b.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α : ℝ) : ℂ) •
        map (pairMap (evalMatrix H (chamberPairQuotient L (k + 1) sc' q' α B'))
          (evalMatrix Hb (chamberPairQuotient L (k + 1) sc' q' α (-B'))))
          (map (chamberLegScaling rfl hsc (L : ℝ) α) (gen (pairGen i (a, b, β)))) := by
  have hd := torusSupDist_le_of_isChainPair hT hc
  have hp : (HolderPair.ofSites (sc := sc) a b).1 = (a, b) := HolderPair.ofSites_of_ne hab hd
  obtain ⟨p', hs, hp'⟩ : ∃ p' : HolderPair T sc', scaleLeg rfl hsc
      (Sum.inr (HolderPair.ofSites (sc := sc) a b, β) : ActivityLeg T sc (Fin 2 ⊕ Fin 2)) =
        Sum.inr (p', β) ∧ p'.1 = (a, b) := by
    refine ⟨_, rfl, ?_⟩
    simp only [siteCast_rfl, Prod.mk.eta, hp]
  have hev : ∀ g : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      map (pairMap (evalMatrix H (chamberPairQuotient L (k + 1) sc' q' α B'))
        (evalMatrix Hb (chamberPairQuotient L (k + 1) sc' q' α (-B'))))
        (map (chamberLegScaling rfl hsc (L : ℝ) α) (gen g)) =
      (((if (ofLex g).1.isRight then (L : ℝ) ^ (-1 - α) else (L : ℝ) ^ (-1 : ℝ)) : ℝ) : ℂ) •
        ι ℂ (pairMap (evalMatrix H (chamberPairQuotient L (k + 1) sc' q' α B'))
          (evalMatrix Hb (chamberPairQuotient L (k + 1) sc' q' α (-B')))
          (Pi.single (toLex (scaleLeg rfl hsc (ofLex g).1, (ofLex g).2)) 1)) := fun g ↦ by
    rw [gen, map_apply_ι, chamberLegScaling_single, map_smul, map_smul, map_apply_ι]
  have hrel := pairMap_chamberPairQuotient_single L k H Hb q' α B' p' β i
  simp only [hp'] at hrel
  rw [hev, hev, hev, pairGen]
  simp only [ofLex_toLex, Sum.isRight_inl, Sum.isRight_inr, ite_true, hs]
  simp only [Bool.false_eq_true, ite_false, scaleLeg, Sum.map_inl, siteCast_rfl, Prod.mk.eta]
  rw [hrel, map_sub, map_smul, map_smul, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
    mul_comm (((L : ℝ) ^ (-1 : ℝ) : ℝ) : ℂ) (if i = 0 then _ else _), ← Complex.ofReal_mul,
    ← Complex.ofReal_mul,
    rpow_neg_one_mul_div_pow_succ_rpow L k ((zero_le_one).trans (le_max_right _ _)) α]

omit [LinearOrder (ActivityLeg T sc' (Fin 2 ⊕ Fin 2))] in
/-- **The adjustment changes no evaluated value at the step** (QED3.tex 31a47c5 l.12817–12821:
"On inserted fields adjustment changes no value: `ev R𝓔(X) = ev (R𝓔)^nat(X)`"): for the
evaluation `ev = pairMap (evalMatrix H δ) (evalMatrix H̄ δ̄) ∘ S_L` of the level-`k + 1` density
(quotients of `B'` on the torus `T'`, block scaling `chamberLegScaling hT' hsc L α`), every family
`E`, selector `P`, small polymers `𝒮`, extraction signs `σ` with `σ² = 1` and every connected
polymer `X`, the adjusted family `adjustFamily P 𝒮 (chamberChainImg …) E` (lane C9's chain images
at level `k`, mesh `L^{-k}`, transports `U_ζ = pairTransport q (ζ.1 + ζ.2)`) has the evaluation of
`E` (`map_adjustFamily`, `map_ι_chainImg` with `map_chamberLegScaling_holder`); on a large
polymer this is the definition. REDUCTION on `hU`: for a small `X`, on its distinct chain pairs
the level-`k + 1` transport of `B'` is `U_ζ σ_X σ_X` (owed at the step data: the charge scaling of
`connectionScale` and the antiperiodic seam `U_{A_χ} = σ_X σ_X`, route step B5). -/
theorem map_adjustFamily_chamberChainImg (L : ℕ) [NeZero L] (k : ℕ) {T' : ℕ} [NeZero T']
    [LinearOrder (ActivityLeg T' sc' (Fin 2 ⊕ Fin 2))] (hT : sc * K = T) (hT' : T = T')
    (hsc : sc ≤ sc') (H Hb : Matrix (ChamberSite T' × (Fin 2 ⊕ Fin 2)) V ℂ) (q q' α : ℝ)
    (B' : LatticeLink (Fin 3 → ZMod T') (Fin 3) → ℂ)
    (σ : Finset (Fin 3 → ZMod K) → ChamberSite T → ℂ) (hσ : ∀ X a, σ X a * σ X a = 1)
    (P : Finset (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → Prop) [DecidablePred P]
    (𝒮 : Finset (Finset (Fin 3 → ZMod K)))
    (E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    {X : Finset (Fin 3 → ZMod K)} (hX : X ∈ connectedPolymers K)
    (ζ : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))
    (hU : X ∈ 𝒮 → ∀ a b : ChamberSite T, a ≠ b →
      IsChainPair (cubeWallGraph (Fin 3) (ZMod K)) (fun v ↦ cubeIndex sc K v.1)
        (cubeCentreSite hT) X a b →
      pairTransport q' B' (siteCast hT' a.1) (siteCast hT' b.1) =
        pairTransport q (ζ.1 + ζ.2) a.1 b.1 * (σ X a * σ X b)) :
    map (pairMap (evalMatrix H (chamberPairQuotient L (k + 1) sc' q' α B'))
        (evalMatrix Hb (chamberPairQuotient L (k + 1) sc' q' α (-B'))))
        (map (chamberLegScaling hT' hsc (L : ℝ) α)
          (adjustFamily P 𝒮 (fun X ζ ↦ chamberChainImg hT (L ^ k) q α σ X ζ) E X ζ)) =
      map (pairMap (evalMatrix H (chamberPairQuotient L (k + 1) sc' q' α B'))
          (evalMatrix Hb (chamberPairQuotient L (k + 1) sc' q' α (-B'))))
        (map (chamberLegScaling hT' hsc (L : ℝ) α) (E X ζ)) := by
  subst hT'
  simp only [siteCast_rfl] at hU
  have hX' := mem_connectedPolymers.1 hX
  have key := map_adjustFamily P (𝒮 := 𝒮)
    (img := fun X ζ ↦ chamberChainImg hT (L ^ k) q α σ X ζ) E X ζ
    ((map (pairMap (evalMatrix H (chamberPairQuotient L (k + 1) sc' q' α B'))
        (evalMatrix Hb (chamberPairQuotient L (k + 1) sc' q' α (-B'))))).comp
      (map (chamberLegScaling rfl hsc (L : ℝ) α))) fun hXS g ↦ by
    refine map_ι_chainImg _ ?_ ?_ ?_ hX' (hσ X) ζ ?_ ?_ g
    · intro x y hxy
      simpa using hxy
    · intro x y hxy
      simpa using hxy
    · intro x y hxy
      simp at hxy
    · intro β a b hab hc
      have h := map_chamberLegScaling_holder L k hT hsc H Hb q' α B' hab hc β 0
      simp only [Fin.isValue, ↓reduceIte] at h
      rw [hU hXS a b hab hc] at h
      exact h
    · intro β a b hab hc
      have h := map_chamberLegScaling_holder L k hT hsc H Hb q' α B' hab hc β 1
      have hσσ : (σ X a * σ X b)⁻¹ = σ X a * σ X b := inv_eq_of_mul_eq_one_right (by
        linear_combination (σ X b * σ X b) * hσ X a + hσ X b)
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at h
      rw [hU hXS a b hab hc, mul_inv, hσσ] at h
      exact h
  exact key

omit [NeZero T] [NeZero K] in
/-- **Witness of the premises of `map_adjustFamily_chamberChainImg`** (every connection `ζ`, every
charge, every polymer): at `T' = T`, `q' = q`, `B' = ζ.1 + ζ.2` and the signs `σ = 1` the
transport identity `hU` holds on every pair, and `σ² = 1`. (At the step the signs are the
antiperiodic `polymerLiftSign` and `B'` carries the seam: that instance is the owed transport
identity.) -/
theorem pairTransport_chainPair_witness (q : ℝ) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))
    (a b : ChamberSite T) :
    pairTransport q (ζ.1 + ζ.2) (siteCast rfl a.1) (siteCast rfl b.1) =
        pairTransport q (ζ.1 + ζ.2) a.1 b.1 *
          ((fun (_ : Finset (Fin 3 → ZMod K)) (_ : ChamberSite T) ↦ (1 : ℂ)) X a *
            (fun (_ : Finset (Fin 3 → ZMod K)) (_ : ChamberSite T) ↦ (1 : ℂ)) X b) ∧
      ∀ (Y : Finset (Fin 3 → ZMod K)) (c : ChamberSite T),
        (fun (_ : Finset (Fin 3 → ZMod K)) (_ : ChamberSite T) ↦ (1 : ℂ)) Y c *
          (fun (_ : Finset (Fin 3 → ZMod K)) (_ : ChamberSite T) ↦ (1 : ℂ)) Y c = 1 := by
  refine ⟨?_, fun _ _ ↦ mul_one 1⟩
  rw [siteCast_rfl, siteCast_rfl, mul_one, mul_one]

end Chamber

end AbelianGauge.Extraction
