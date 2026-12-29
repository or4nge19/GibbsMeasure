/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepRelabel
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepSeam
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepInverse

/-!
# The evaluation of the step is the outgoing evaluation after the block scaling

Route step B6c of the proof of `thm:rgnl-current-step` (QED3.tex 31a47c5 l.12831–12832: "Finally
`ev = ev' S_L`, where `ev'` inserts the outgoing fields"). Here `ev` sends the old generators of the
level-`k` activities to the scaled fine fields `ψ^{0,#}` of the outgoing inserted fields
(prop:rg-step-density-identity l.10717–10722, l.12761–12762), `S_L = chamberLegScaling` is the
block scaling of the generators (`ψ ↦ L⁻¹ ψ'`, `χ ↦ L^{-1-α} χ'`) and `ev'` is the level-`k + 1`
evaluation of the output density: the field maps `H_{k+1}(B')`, `H̄_{k+1}(B')` and the Hölder
quotients of `B'` at the charge `L^{1/2} q` on the output torus.

* `evalMatrix_chamberPairQuotient_scaleLeg`: on one torus, if the transports agree, the column of
  the level-`k + 1` evaluation at the scaled leg times the scaling of the leg is `L⁻¹` times the
  column of the level-`k` evaluation (the weight `(d / L^{k+1})^α` is `L^{-α} (d / L^k)^α`).
* `pairMap_evalMatrix_chamberPairQuotient_comp_chamberLegScaling`: the generic identity
  `ev' ∘ S_L = L⁻¹ ev` for field maps relabelled along `T = T'` and transports that agree on
  every pair.
* `pairTransport_chamberStep`: at the data of the step the transports of
  `B' = H_{k+1}^ph A' + 𝒞' + A_{χ'}` at `L^{1/2} q` are those of `𝒯 + A_χ` at `q` on every pair
  (no sign; `pairTransport_chamberStep_chainPair` is the seam-signed statement on chain pairs).
* `pairMap_evalMatrix_meanFieldC_comp_chamberLegScaling_chamberStep`: the chamber instance, with
  the relabelling of route step A4 (`meanFieldC_step`, `barMeanFieldC_step`).
* `inr_comp_pairMap_terminalFieldMaps_comp_pairMap_evalMatrix_chamberStep`,
  `map_map_pairMap_evalMatrix_chamberStep`: the composition with the mean substitution `Ψ^c` of
  the step (`map_meanSubstitution_stepInteraction_chamber`): on the level-`k` activity legs,
  `Ψ^c ∘ ev_k(𝒯 + A_χ) = inr ∘ ev' ∘ S_L`, where `F_∞` and `K_k` are invertible.
* `exists_chargeCeiling_inr_comp_pairMap_terminalFieldMaps_comp_pairMap_evalMatrix_chamberStep`:
  the same with the invertibility proved (route step A3c) below one charge ceiling and one cube
  threshold.

## References

* QED3.tex 31a47c5: l.12831–12836 (proof of thm:rgnl-current-step); prop:rg-step-density-identity
  l.10707–10763; the Hölder quotients l.10622–10629; the scalings l.10863–10874.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction

section Generic

/-- **The columns of the two evaluations at a leg and at its scaled leg** (QED3.tex 31a47c5
l.12831–12832 with the Hölder quotients l.10622–10629 and the scalings l.10863–10874): on one
torus, if the level-`k + 1` transports at `q'` of `B'` are the level-`k` transports at `q` of `B`
on every pair, then the column of the level-`k + 1` evaluation at the scaled leg of `l`, times the
scaling `L⁻¹` (ordinary leg) or `L^{-1-α}` (pair leg), is `L⁻¹` times the column of the level-`k`
evaluation at `l`. -/
theorem evalMatrix_chamberPairQuotient_scaleLeg (L : ℕ) [NeZero L] (k : ℕ) {T sc sc' : ℕ}
    [NeZero T] (hsc : sc ≤ sc') {V : Type*} (H : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) V ℂ)
    (q q' α : ℝ) (B B' : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (hU : ∀ a b, pairTransport q' B' a b = pairTransport q B a b)
    (l : ActivityLeg T sc (Fin 2 ⊕ Fin 2)) (v : V) :
    (((if l.isRight then (L : ℝ) ^ (-1 - α) else (L : ℝ) ^ (-1 : ℝ)) : ℝ) : ℂ) *
        evalMatrix H (chamberPairQuotient L (k + 1) sc' q' α B') v (scaleLeg rfl hsc l) =
      (L : ℂ)⁻¹ * evalMatrix H (chamberPairQuotient L k sc q α B) v l := by
  rcases l with ⟨x, β⟩ | ⟨p, β⟩
  · simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false, scaleLeg, Sum.map_inl,
      siteCast_rfl, Prod.mk.eta, evalMatrix_apply_inl]
    rw [Real.rpow_neg_one, Complex.ofReal_inv, Complex.ofReal_natCast]
  · obtain ⟨p', hs, hp'⟩ : ∃ p' : HolderPair T sc', scaleLeg rfl hsc
        (Sum.inr (p, β) : ActivityLeg T sc (Fin 2 ⊕ Fin 2)) = Sum.inr (p', β) ∧ p'.1 = p.1 :=
      ⟨_, rfl, by simp only [siteCast_rfl, Prod.mk.eta]⟩
    have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    have hm : (0 : ℝ) < max (ZMod.torusSupDist p.1.1.1 p.1.2.1 : ℝ) 1 :=
      lt_max_of_lt_right one_pos
    have hD : (0 : ℝ) < (max (ZMod.torusSupDist p.1.1.1 p.1.2.1 : ℝ) 1 /
        ((L ^ k : ℕ) : ℝ)) ^ α :=
      Real.rpow_pos_of_pos (div_pos hm (Nat.cast_pos.2 (pow_pos hL k))) α
    have hD' : (0 : ℝ) < (max (ZMod.torusSupDist p.1.1.1 p.1.2.1 : ℝ) 1 /
        ((L ^ (k + 1) : ℕ) : ℝ)) ^ α :=
      Real.rpow_pos_of_pos (div_pos hm (Nat.cast_pos.2 (pow_pos hL (k + 1)))) α
    have hr : (L : ℝ) ^ (-1 - α) / (max (ZMod.torusSupDist p.1.1.1 p.1.2.1 : ℝ) 1 /
        ((L ^ (k + 1) : ℕ) : ℝ)) ^ α =
        (L : ℝ)⁻¹ / (max (ZMod.torusSupDist p.1.1.1 p.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α := by
      rw [div_eq_div_iff hD'.ne' hD.ne', ← Real.rpow_neg_one,
        rpow_neg_one_mul_div_pow_succ_rpow L k hm.le α]
      ring
    have hrc : (((L : ℝ) ^ (-1 - α) : ℝ) : ℂ) / (((max (ZMod.torusSupDist p.1.1.1 p.1.2.1 : ℝ) 1 /
        ((L ^ (k + 1) : ℕ) : ℝ)) ^ α : ℝ) : ℂ) =
        (L : ℂ)⁻¹ / (((max (ZMod.torusSupDist p.1.1.1 p.1.2.1 : ℝ) 1 /
          ((L ^ k : ℕ) : ℝ)) ^ α : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, hr, Complex.ofReal_div, Complex.ofReal_inv,
        Complex.ofReal_natCast]
    have key : ∀ X : ℂ, (((L : ℝ) ^ (-1 - α) : ℝ) : ℂ) * (X /
        (((max (ZMod.torusSupDist p.1.1.1 p.1.2.1 : ℝ) 1 / ((L ^ (k + 1) : ℕ) : ℝ)) ^ α : ℝ) :
          ℂ)) =
        (L : ℂ)⁻¹ * (X / (((max (ZMod.torusSupDist p.1.1.1 p.1.2.1 : ℝ) 1 /
          ((L ^ k : ℕ) : ℝ)) ^ α : ℝ) : ℂ)) := fun X ↦ by
      rw [mul_div_assoc', ← div_mul_eq_mul_div, hrc, div_mul_eq_mul_div, mul_div_assoc']
    rw [hs]
    simp only [Sum.isRight_inr, ite_true, evalMatrix_apply_inr]
    rw [← Matrix.mul_apply, ← Matrix.mul_apply]
    simp only [chamberPairQuotient]
    rw [Matrix.holderQuotient_mul_apply, Matrix.holderQuotient_mul_apply]
    simp only [hp', hU]
    exact key _

/-- **Route step B6c, generic: the step's evaluation is the outgoing evaluation after the block
scaling** (QED3.tex 31a47c5 l.12831–12832: "Finally `ev = ev' S_L`, where `ev'` inserts the
outgoing fields"): for `T = T'`, field maps `H'`, `H̄'` of the torus `T'` that are `H`, `H̄`
relabelled, and transports of `B'` at `q'` that are those of `B` at `q` on every pair, the
level-`k + 1` evaluation `pairMap (evalMatrix H' δ_{k+1}(B')) (evalMatrix H̄' δ_{k+1}(-B'))` after
the block scaling `S_L` (`chamberLegScaling`) is `L⁻¹` times the level-`k` evaluation
`pairMap (evalMatrix H δ_k(B)) (evalMatrix H̄ δ_k(-B))` (Hölder quotients `chamberPairQuotient`).
Its hypotheses hold at the data of the step:
`pairMap_evalMatrix_meanFieldC_comp_chamberLegScaling_chamberStep`. -/
theorem pairMap_evalMatrix_chamberPairQuotient_comp_chamberLegScaling (L : ℕ) [NeZero L]
    (k : ℕ) {T T' sc sc' : ℕ} [NeZero T] [NeZero T']
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T' sc' (Fin 2 ⊕ Fin 2))] {V : Type*} [Finite V] [LinearOrder V]
    (hT : T = T') (hsc : sc ≤ sc') (H Hb : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) V ℂ)
    (H' Hb' : Matrix (ChamberSite T' × (Fin 2 ⊕ Fin 2)) V ℂ)
    (hH : H' = H.submatrix (fun a ↦ ((siteCast hT.symm a.1.1, a.1.2), a.2)) id)
    (hHb : Hb' = Hb.submatrix (fun a ↦ ((siteCast hT.symm a.1.1, a.1.2), a.2)) id)
    (q q' α : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (B' : LatticeLink (Fin 3 → ZMod T') (Fin 3) → ℂ)
    (hU : ∀ a b : Fin 3 → ZMod T,
      pairTransport q' B' (siteCast hT a) (siteCast hT b) = pairTransport q B a b) :
    pairMap (evalMatrix H' (chamberPairQuotient L (k + 1) sc' q' α B'))
        (evalMatrix Hb' (chamberPairQuotient L (k + 1) sc' q' α (-B'))) ∘ₗ
        chamberLegScaling hT hsc (L : ℝ) α =
      (L : ℂ)⁻¹ • pairMap (evalMatrix H (chamberPairQuotient L k sc q α B))
        (evalMatrix Hb (chamberPairQuotient L k sc q α (-B))) := by
  have := Fintype.ofFinite V
  subst T'
  subst H'
  subst Hb'
  simp only [siteCast_rfl] at hU
  have hs : ∀ {n : ℕ} (G : Matrix (ChamberSite n × (Fin 2 ⊕ Fin 2)) V ℂ) (e : n = n),
      G.submatrix (fun a : ChamberSite n × (Fin 2 ⊕ Fin 2) ↦
        ((siteCast e a.1.1, a.1.2), a.2)) id = G := fun G e ↦ by
    ext a v
    simp only [submatrix_apply, siteCast_rfl, id, Prod.mk.eta]
  have hUb : ∀ a b, pairTransport q' (-B') a b = pairTransport q (-B) a b := fun a b ↦ by
    rw [pairTransport_neg_eq_inv, pairTransport_neg_eq_inv, hU]
  rw [hs, hs]
  refine Module.Basis.ext (Pi.basisFun ℂ _) fun g ↦ ?_
  obtain ⟨⟨l, i⟩, rfl⟩ := toLex.surjective g
  rw [Pi.basisFun_apply, LinearMap.comp_apply, chamberLegScaling_single, map_smul,
    LinearMap.smul_apply]
  simp only [ofLex_toLex]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, pairMap_single_zero, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    congr 1
    exact evalMatrix_chamberPairQuotient_scaleLeg L k hsc H q q' α B B' hU l v
  · simp only [Fin.mk_one, Fin.isValue, pairMap_single_one, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    congr 1
    exact evalMatrix_chamberPairQuotient_scaleLeg L k hsc Hb q q' α (-B) (-B') hUb l v

end Generic

section Step

variable (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]

/-- **The transports of the step on every pair** (the data of the level-`k + 1` density,
QED3.tex 31a47c5 l.10444–10454, eq:rg-connection-scaling): the transports of
`B' = H_{k+1}^ph A' + 𝒞' + A_{χ'}` (`χ' = L^{-1/2} α_χ`) at the charge `L^{1/2} q` on the output
torus `(ℤ/L L^k N)³`, at the relabelled sites, are those of
`𝒯 + A_χ = L^{1/2} H_{k+1}^ph A' + 𝒞'_L + A_χ` at the charge `q` on `(ℤ/L^k (L N))³`, for every
pair of sites (no sign: the seam enters through the scaled character). -/
theorem pairTransport_chamberStep (hT : L ^ k * (L * N) = L * L ^ k * N)
    (hT' : L * L ^ k * N = L ^ (k + 1) * N) (h : L ^ k * (L * N) = L ^ (k + 1) * N) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ)
    (a b : Fin 3 → ZMod (L ^ k * (L * N))) :
    pairTransport ((L : ℝ) ^ (1 / 2 : ℝ) * q)
        (chamberPhotonField L (k + 1) N hT' A' + C' +
          chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))
        (siteCast hT a) (siteCast hT b) =
      pairTransport q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
        (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ) a b := by
  rw [show (connectionScale L (L ^ k) N (C', 0)).1 =
      (connectionScale L (L ^ k) N (chamberPhotonField L (k + 1) N hT' A', C')).2 from rfl,
    pairTransport_add ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (k + 1) N hT' A' + C'),
    pairTransport_add q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
      (connectionScale L (L ^ k) N (chamberPhotonField L (k + 1) N hT' A', C')).2),
    pairTransport_chamberSeamField_scale L hT q αχ a b,
    ← pairTransport_connectionScale L (L ^ k) N hT q (chamberPhotonField L (k + 1) N hT' A') C'
      a b,
    connectionScale_chamberPhotonField_fst L k N hT' h A' C']

/-- **Route step B6c at the data of the step** (QED3.tex 31a47c5 l.12831–12832 with
eq:rg-step-induced-fields l.10481–10486 and the scalings l.10863–10874): the level-`k + 1`
evaluation of the output density (field maps `H_{k+1}`, `H̄_{k+1}` on `(ℤ/L L^k N)³` at the charge
`L^{1/2} q` and `B' = H_{k+1}^ph A' + 𝒞' + A_{χ'}`, Hölder quotients of `±B'`) after the block
scaling `S_L` is `L⁻¹` times the evaluation of the level-`k` legs at the level-`k + 1` field maps of
`𝒯 + A_χ` on `(ℤ/L^k (L N))³` at the charge `q` with the level-`k` Hölder quotients of
`±(𝒯 + A_χ)` — the evaluation that the mean substitution of the step produces
(`map_meanSubstitution_stepInteraction_chamber`). Any Clifford family, weights, mesh, penalty,
mass and cutoffs `sc ≤ sc'`; no further hypothesis. -/
theorem pairMap_evalMatrix_meanFieldC_comp_chamberLegScaling_chamberStep {sc sc' : ℕ}
    [LinearOrder (ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * N) sc' (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    (hT : L ^ k * (L * N) = L * L ^ k * N) (hsc : sc ≤ sc')
    (hT' : L * L ^ k * N = L ^ (k + 1) * N) (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ η b μ q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ) :
    pairMap (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L * L ^ k * N)) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast hT' x)) η b μ
          (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (k + 1) N hT' A' + C' +
            chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
          (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
            (chamberPhotonField L (k + 1) N hT' A' + C' +
              chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))))
          (chamberPairQuotient L (k + 1) sc' ((L : ℝ) ^ (1 / 2 : ℝ) * q) α
            (chamberPhotonField L (k + 1) N hT' A' + C' +
              chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L * L ^ k * N)) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast hT' x)) η b μ
          (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (k + 1) N hT' A' + C' +
            chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
          (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
            (chamberPhotonField L (k + 1) N hT' A' + C' +
              chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))))
          (chamberPairQuotient L (k + 1) sc' ((L : ℝ) ^ (1 / 2 : ℝ) * q) α
            (-(chamberPhotonField L (k + 1) N hT' A' + C' +
              chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))))) ∘ₗ
        chamberLegScaling hT hsc (L : ℝ) α =
      (L : ℂ)⁻¹ • pairMap (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w
          ρ (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h x)) η b μ
          (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
            (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ))
          (chamberSitePhase L (k + 1) q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' + (connectionScale L (L ^ k) N (C', 0)).1 +
              chamberSeamField (L ^ k * (L * N)) αχ)))
          (chamberPairQuotient L k sc q α ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' + (connectionScale L (L ^ k) N (C', 0)).1 +
              chamberSeamField (L ^ k * (L * N)) αχ)))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w
          ρ (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h x)) η b μ
          (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
            (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ))
          (chamberSitePhase L (k + 1) q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' + (connectionScale L (L ^ k) N (C', 0)).1 +
              chamberSeamField (L ^ k * (L * N)) αχ)))
          (chamberPairQuotient L k sc q α (-((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' + (connectionScale L (L ^ k) N (C', 0)).1 +
              chamberSeamField (L ^ k * (L * N)) αχ)))) := by
  have hH := meanFieldC_step L k N (k + 1) hT' h hT.symm γ w ρ η b μ q αχ A' C'
  have hHb := barMeanFieldC_step L k N (k + 1) hT' h hT.symm γ w ρ η b μ q αχ A' C'
  exact pairMap_evalMatrix_chamberPairQuotient_comp_chamberLegScaling L k hT hsc _ _ _ _ hH hHb
    q _ α _ _ (pairTransport_chamberStep L k N hT hT' h q αχ A' C')

/-- **Route step B6c, the composition: the step's evaluation of the activity legs is
`ev' ∘ S_L`** (QED3.tex 31a47c5 l.12831–12832 "Finally `ev = ev' S_L`", with l.12761–12762 "Let
`ev` send old generators to `ψ^{0,#}`" and the means of l.10839–10846): at
`B = 𝒯 + A_χ = L^{1/2} H_{k+1}^ph A' + 𝒞'_L + A_χ`, the mean substitution `Ψ^c` of the step
(`Ψ ↦ L⁻¹ (H^c)ᵀ Ψ'`, `Ψ̄ ↦ L⁻¹ (H̄^c)ᵀ Ψ̄'` into the outgoing generators) after the level-`k`
evaluation `pairMap (evalMatrix H_k(B) δ_k(B)) (evalMatrix H̄_k(B) δ_k(-B))` of the activity legs
is the outgoing insertion `inr` after the level-`k + 1` evaluation `ev'` of the output density
(`H_{k+1}`, `H̄_{k+1}` at `B' = H_{k+1}^ph A' + 𝒞' + A_{χ'}`, charge `L^{1/2} q`, mesh
`L^{-k-1}`, penalty `b_{k+1}`, mass `L μ`) after the block scaling `S_L`, where `F_∞(B)` and
`K_k(B)` are invertible (`map_meanSubstitution_stepInteraction_chamber` and
`pairMap_evalMatrix_meanFieldC_comp_chamberLegScaling_chamberStep`). The premises `hF`, `hK`
hold below one charge ceiling:
`exists_chargeCeiling_inr_comp_pairMap_terminalFieldMaps_comp_pairMap_evalMatrix_chamberStep`. -/
theorem inr_comp_pairMap_terminalFieldMaps_comp_pairMap_evalMatrix_chamberStep {sc sc' : ℕ}
    [LinearOrder (ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * N) sc' (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))] (hL : 1 < L) (hk : 1 ≤ k)
    (hT : L ^ k * (L * N) = L * L ^ k * N) (hsc : sc ≤ sc')
    (hT' : L * L ^ k * N = L ^ (k + 1) * N) (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ μ q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
      (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ)
    (B' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ)
    (hB' : B' = chamberPhotonField L (k + 1) N hT' A' + C' +
      chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))
    (hF : IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)).det)
    (hK : IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
      (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
        (chamberBlockPhase L k N q B))
      (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
      (1 / (L : ℝ))).det) :
    (LinearMap.inr ℂ (((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
          (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ∘ₗ
        ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
            (chamberBlockPhase L k N q B))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
            (chamberBlockPhase L k N q B))
          (1 / (L : ℝ)))ᵀ
          (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))ᵀ
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) fun e ↦
            (chamberBlockPhase L k N q B e)⁻¹)
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) fun e ↦
            (chamberBlockPhase L k N q B e)⁻¹)
          (1 / (L : ℝ)))ᵀ)) ∘ₗ
      pairMap (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
          (chamberPairQuotient L k sc q α B))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
          (chamberPairQuotient L k sc q α (-B))) =
      LinearMap.inr ℂ (((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
          (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ∘ₗ
        (pairMap (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L * L ^ k * N)) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast hT' x))
            ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) (L * μ)
            (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) B')
            (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) B'))
            (chamberPairQuotient L (k + 1) sc' ((L : ℝ) ^ (1 / 2 : ℝ) * q) α B'))
          (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L * L ^ k * N)) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast hT' x))
            ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) (L * μ)
            (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) B')
            (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) B'))
            (chamberPairQuotient L (k + 1) sc' ((L : ℝ) ^ (1 / 2 : ℝ) * q) α (-B'))) ∘ₗ
          chamberLegScaling hT hsc (L : ℝ) α) := by
  rw [inr_comp_smul_pairMap_comp_pairMap, transpose_mul_evalMatrix, transpose_mul_evalMatrix,
    meanFieldC_mul_terminalFieldMaps_chamber L k N hL hk rfl h γ w ρ μ q B hF hK,
    barMeanFieldC_mul_terminalFieldMaps_chamber L k N hL hk rfl h γ w ρ μ q B hF hK]
  subst hB hB'
  rw [pairMap_evalMatrix_meanFieldC_comp_chamberLegScaling_chamberStep L k N hT hsc hT' h γ w ρ
    ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) (L * μ) q α αχ A' C']

end Step

/-- **Route step B6c, CLOSED in the frame of the step** (QED3.tex 31a47c5 l.12831–12832, with the
invertibility of l.10593–10619): for a Hermitian Clifford family `γ`, balanced positive weights
`w`, `ρ > 0`, odd `L` with `L^{3/4} ≥ 8/3`, `0 < ε ≤ 1/200`, `0 ≤ α < 1` and the block basis there
are a charge ceiling `ē₀ > 0` and a cube threshold `M₀` such that for every charge `0 < q ≤ ē₀`,
level `k ≥ 1`, cube side `M ≥ 9` (`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`), `K' ≥ 13`,
`A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}` at the charge `L^{1/2} q`, character `α_χ`, mass `μ ∈ [0, 1]` and
cutoffs `sc ≤ sc'`, the step's evaluation of the activity legs at `𝒯 + A_χ` followed by the mean
substitution `Ψ^c` is `inr ∘ ev' ∘ S_L`: the composition
`inr_comp_pairMap_terminalFieldMaps_comp_pairMap_evalMatrix_chamberStep` with its premises
`hF`, `hK` from `exists_chargeCeiling_isUnit_det_chamberStep` (route step A3c). The hypotheses
are those of the box frame; witness of the frame in the printed regime:
`exists_chamberStepIntegrableOn_data`. -/
theorem exists_chargeCeiling_inr_comp_pairMap_terminalFieldMaps_comp_pairMap_evalMatrix_chamberStep
    {γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hw0 : ∀ i, 0 < w i) {ρ : ℝ} (hρ : 0 < ρ)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → 9 ≤ M → 13 ≤ K' → L ∣ M →
      Odd (M / L) → 4 * L < M → M₀ ≤ M →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ), 0 ≤ μ → μ ≤ 1 →
      ∀ (sc sc' : ℕ) [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) sc' (Fin 2 ⊕ Fin 2))]
        [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
        (hT : L ^ k * (L * (M * K')) = L * L ^ k * (M * K')) (hsc : sc ≤ sc')
        (hT' : L * L ^ k * (M * K') = L ^ (k + 1) * (M * K'))
        (h : L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K'))
        (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K') h A' +
          (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
            chamberSeamField (L ^ k * (L * (M * K'))) αχ →
      ∀ B' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        B' = chamberPhotonField L (k + 1) (M * K') hT' A' + C' +
          chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ) →
      (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
            (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ∘ₗ
          ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (M * K')))) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B))
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B))
            (1 / (L : ℝ)))ᵀ
            (ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (M * K')))) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B))ᵀ
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K')) fun e ↦
              (chamberBlockPhase L k (M * K') q B e)⁻¹)
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K')) fun e ↦
              (chamberBlockPhase L k (M * K') q B e)⁻¹)
            (1 / (L : ℝ)))ᵀ)) ∘ₗ
        pairMap (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) γ w
            ρ (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B))
            (chamberPairQuotient L k sc q α B))
          (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) γ w
            ρ (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B))
            (chamberPairQuotient L k sc q α (-B))) =
        LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
            (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ∘ₗ
          (pairMap (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L * L ^ k * (M * K'))) γ
              w ρ (fun x ↦ torusBlockIndex (L ^ (k + 1)) (M * K') (siteCast hT' x))
              ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) (L * μ)
              (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) B')
              (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) B'))
              (chamberPairQuotient L (k + 1) sc' ((L : ℝ) ^ (1 / 2 : ℝ) * q) α B'))
            (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L * L ^ k * (M * K'))) γ
              w ρ (fun x ↦ torusBlockIndex (L ^ (k + 1)) (M * K') (siteCast hT' x))
              ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) (L * μ)
              (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) B')
              (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) B'))
              (chamberPairQuotient L (k + 1) sc' ((L : ℝ) ^ (1 / 2 : ℝ) * q) α (-B'))) ∘ₗ
            chamberLegScaling hT hsc (L : ℝ) α) := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ := exists_chargeCeiling_isUnit_det_chamberStep hγ hγγ hw hw0 hρ L hL
    hL38 hε hε' hα0 hα1 bE
  have h1L : 1 < L := by
    have := three_le_of_odd_of_le_rpow hL hL38
    omega
  refine ⟨ē₀, hē₀, M₀, fun q hq hqē M k K' _ _ hk hM hK' hLM hodd h4 hM₀ A' hA' C' hC' αχ μ hμ0
    hμ1 sc sc' _ _ _ _ hT hsc hT' h B hB B' hB' ↦ ?_⟩
  obtain ⟨hF, hK⟩ := H q hq hqē M k K' hk hM hK' hLM hodd h4 hM₀ A' hA' C' hC' αχ μ hμ0 hμ1
  subst hB hB'
  exact inr_comp_pairMap_terminalFieldMaps_comp_pairMap_evalMatrix_chamberStep L k (M * K') h1L hk
    hT hsc hT' h γ w ρ μ q α αχ A' C' _ rfl _ rfl hF hK

end AbelianGauge
