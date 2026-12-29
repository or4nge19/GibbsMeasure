/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ActivityContractionFst
public import GibbsMeasure.Model.AbelianGauge.Renormalization.HolomorphicContraction
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMembership
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Constants

/-!
# The contraction of the normalized activity on `K_k` at the chamber objects: the norm

READING / OPEN: [RN1, prop:rg-activity-contraction] (QED3.tex
31a47c5 l.10013–10035) is printed for `𝓔 ∈ K_k^{x,ℂ}`; the flow uses it on the one-connection
spaces `K_k` (eq:rgfl-window-estimates l.13552–13579) through l.10034–10035, l.8673–8678 and
l.13546, which cover restrictions of pair activities only. Here the statement on `K_k` is the pair
proof read at one connection
(`activityNorm_reblockFamily_adjustFamily_remainderFamily_apply_zero_le`, ActivityContractionFst),
applied to the first-connection lift `(𝒜, 𝒞) ↦ E(𝒜)` of `E ∈ K_k`.

* `extendFamily_fst_mem_activitySpace`,
  `IsGaugeCovariantSingle.isGaugeCovariantFst_extendFamily_fst`, `extendFamily_fst_neg_eq`: the
  lift lies in the pair activity space (reading the bonds meeting its polymer on the domain) with
  at most the norm of `E`, satisfies the gauge requirement at zero
  second gauge and the charge requirement;
* `activityNorm_chamberContraction_apply_zero_le`: the chamber instance of the norm half under the
  gauge requirement at zero second gauge (`IsGaugeCovariantFst`);
* `activityNorm_restrictFamily_chamberContraction_extendFamily_fst_le` and its window form
  `activityNorm_restrictFamily_chamberContraction_extendFamily_fst_div_le`: for `E ∈ K_k^ℂ`
  (`chamberSingleActivitySpace`, RN1's radius `L M` at both levels) the family
  `Y, 𝒜' ↦ 𝓛 (R E)^{nat}(Y; 𝒜', 0)` on `R̃_{k+1}` has `‖·‖_{k+1} ≤ c_fl L^{-1/4+3ε/2} ‖E‖_k`,
  `c_fl = 61 c_rb` (eq:rg-contraction-norm), and the window form eq:rg-contraction-window;
* `exists_chamberContraction_extendFamily_fst_premises`: a joint instance (witness) of every
  hypothesis, with a NONZERO member of `K_k` at every level.

The clauses of `K_{k+1}` for the output are not stated here.

## References

* RN1, now §RG of `QED3.tex` (31a47c5), prop:rg-activity-contraction and its proof; §RGFL.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AbelianGauge.Polymer
  EuclideanSpace SimpleGraph

namespace AbelianGauge.Extraction

/-! ### The first-connection lift of a one-connection family -/

section Lift

/-- **The first-connection lift lies in the pair activity space** (the analytic, locality, norm and
read clauses; [RN1, §2.2], QED3.tex 31a47c5 l.8673–8678 read backwards): for `E` in the analytic
local space over an open domain `dom₀` of first connections, and a domain `dom` of pairs whose first
components lie in `dom₀`, the family `(𝒜, 𝒞) ↦ E(𝒜)` (extended by zero) is analytic on `dom`,
local, of norm at most `‖E‖` on `dom`, and reads on `dom` only what `E` reads (`hrd`). -/
theorem extendFamily_fst_mem_activitySpace {C G D₁ D₂ : Type*} [Fintype G] [LinearOrder G]
    [NormedAddCommGroup D₁] [NormedSpace ℂ D₁] [NormedAddCommGroup D₂] [NormedSpace ℂ D₂]
    {w : G → NNReal} {κ : ℝ} {d : Finset C → ℝ} {legs : Finset C → Set G} {dom₀ : Set D₁}
    (hO : IsOpen dom₀) {dom : Set (D₁ × D₂)} (hdom : ∀ ζ ∈ dom, ζ.1 ∈ dom₀)
    {rd₀ : Finset C → D₁ → D₁ → Prop} {rd : Finset C → D₁ × D₂ → D₁ × D₂ → Prop}
    (hrd : ∀ X ζ ζ', rd X ζ ζ' → rd₀ X ζ.1 ζ'.1) {E : Finset C → dom₀ → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : E ∈ holomorphicActivitySpace w κ d dom₀ legs fun X A A' ↦ rd₀ X A A') :
    (fun X ζ ↦ extendFamily dom₀ E X ζ.1) ∈ activitySpace w κ d dom dom legs
        (fun X ζ ζ' ↦ ζ ∈ dom ∧ ζ' ∈ dom ∧ rd X ζ ζ') ∧
      activityNorm (fun g ↦ (w g : ℝ)) κ d dom (fun X ζ ↦ extendFamily dom₀ E X ζ.1) ≤
        activityNorm (fun g ↦ (w g : ℝ)) κ d Set.univ E := by
  obtain ⟨han, hloc, -, hnorm, hread⟩ := hE
  have hle : activityNorm (fun g ↦ (w g : ℝ)) κ d dom (fun X ζ ↦ extendFamily dom₀ E X ζ.1) ≤
      activityNorm (fun g ↦ (w g : ℝ)) κ d Set.univ E :=
    (activityNorm_restrictFamily (dom := dom) fun X ζ ↦ extendFamily dom₀ E X ζ.1).symm.trans_le
      (activityNorm_restrictFamily_extendFamily_fst_le E)
  have hmaps : Set.MapsTo Prod.fst dom (interior dom₀) := fun ζ hζ ↦ by
    rw [hO.interior_eq]
    exact hdom ζ hζ
  refine ⟨mem_activitySpace.2 ⟨⟨fun X S ↦ (han X S).comp differentiableOn_fst hmaps,
    fun X ζ ↦ ?_⟩, hle.trans_lt hnorm, fun X ζ ζ' h ↦ ?_⟩, hle⟩
  · change extendFamily dom₀ E X ζ.1 ∈ _
    by_cases hA : ζ.1 ∈ dom₀
    · rw [extendFamily_apply_of_mem _ hA]
      exact hloc X _
    · rw [extendFamily_apply_of_notMem _ hA]
      exact zero_mem _
  · obtain ⟨h, h', hr⟩ := h
    change extendFamily dom₀ E X ζ.1 = extendFamily dom₀ E X ζ'.1
    rw [extendFamily_apply_of_mem _ (hdom ζ h), extendFamily_apply_of_mem _ (hdom ζ' h')]
    exact hread X _ _ (hrd X ζ ζ' hr)

/-- **The first-connection lift has the gauge requirement at zero second gauge**
(`IsGaugeCovariantFst`; [RN1, §2.2], QED3.tex 31a47c5 l.8656–8664 at `λ' = 0`): the requirement of
the one-connection family (`IsGaugeCovariantSingle`, l.8673–8678) at the first components. The
full pair requirement fails for the lift (a gauge of the second connection alone moves nothing). -/
theorem IsGaugeCovariantSingle.isGaugeCovariantFst_extendFamily_fst {ι C G T : Type*}
    [Finite G] [LinearOrder G] [AddCommGroup T] {e : ι → T} {q : ℝ} {sgn : G → ℤˣ}
    {site : G → T} {near : Finset C → Set (LatticeLink T ι)} {dom₀ : Set (LatticeLink T ι → ℂ)}
    {dom : Set ((LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ))} (hdom : ∀ ζ ∈ dom, ζ.1 ∈ dom₀)
    {E : Finset C → dom₀ → ExteriorAlgebra ℂ (G → ℂ)}
    (hG : IsGaugeCovariantSingle e q sgn site near dom₀ (extendFamily dom₀ E)) :
    IsGaugeCovariantFst e q sgn site near dom (fun X ζ ↦ extendFamily dom₀ E X ζ.1) :=
  fun X lam p hp p₁ hp₁ h₁ _ ↦ hG X lam p.1 (hdom p hp) p₁.1 (hdom p₁ hp₁) h₁

/-- **The first-connection lift is charge conjugate** in the form of the contraction's hypothesis
`𝓔(X; -ζ) = Cg 𝓔(X; ζ)`: from `Cg E(X; -𝒜) = E(X; 𝒜)` on a symmetric domain `dom₀`. -/
theorem extendFamily_fst_neg_eq {C G D₁ D₂ : Type*} [Finite G] [LinearOrder G] [AddCommGroup D₁]
    [AddCommGroup D₂] {cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {dom₀ : Set D₁} {dom : Set (D₁ × D₂)}
    (hdom : ∀ ζ ∈ dom, ζ.1 ∈ dom₀) (hneg : ∀ A ∈ dom₀, -A ∈ dom₀)
    {E : Finset C → dom₀ → ExteriorAlgebra ℂ (G → ℂ)}
    (hC : IsChargeConjugate cg dom₀ (extendFamily dom₀ E)) (X : Finset C) {ζ : D₁ × D₂}
    (hζ : ζ ∈ dom) :
    extendFamily dom₀ E X (-ζ).1 = map cg (extendFamily dom₀ E X ζ.1) := by
  rw [Prod.fst_neg, ← hC X (-ζ.1) (hneg _ (hdom ζ hζ)), neg_neg]

end Lift

/-! ### The chamber instance at one connection -/

section Contraction

variable {s : Type*} [Fintype s] {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nu]
  [NeZero Nc] [LinearOrder (ActivityLeg (n * (L * Nu)) (n * M) s)]
  [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)]

/-- **The norm half of [RN1, prop:rg-activity-contraction] at the chamber generators, read at one
connection** (the twin of `activityNorm_reblockFamily_adjustFamily_remainderFamily_chamber_le` with
the gauge requirement at zero second gauge; READING / OPEN: the print states the
contraction for pairs, QED3.tex 31a47c5 l.10013–10033, and the one-connection form is the pair
proof read at `𝒞 = 0`): under RN1's eq:rg-adjustment-charge-condition,
eq:rg-contraction-parameters and eq:rg-contraction-polymer-parameters (the hypotheses of the
pair statement), for `𝓔` in the pair activity space with `‖𝓔‖_k ≤ B`, gauge covariant at zero
second gauge (`IsGaugeCovariantFst`; the chain images are, `gaugeSubst_chamberChainImg` at
`λ' = 0`) and charge conjugate, the one-connection family `Y, 𝒜 ↦ 𝓛 (R𝓔)^{nat}(Y; 𝒜, 0)` on
`R̃_{k+1}` has `‖·‖_{k+1} ≤ c_fl L^{-1/4+3ε/2} B`, `c_fl = 61 c_X K₀` (eq:rg-contraction-norm). -/
theorem activityNorm_chamberContraction_apply_zero_le (hn : Odd n)
    {ε α e : ℝ} (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) (hα : 1 - ε < α) (hα1 : α < 1)
    (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) (he : 0 < e) (he4 : e ^ ε ≤ 1 / 4)
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1)
    (h9 : 9 * M * (L : ℝ) ^ ε * e ^ (2 * ε) ≤ 1)
    (h90 : 90 * sizeConst * L * M * e ^ ε ≤ 1) (hMN : M * Nc = Nu)
    (hN : 13 * L ^ 2 * M ≤ L * Nu) {R₀ R' : ℝ} (hR₀ : 4 * L * M + 7 ≤ R₀)
    (hR₀N : 2 * ((M / 2 : ℕ) + R₀ + 1) ≤ ((L * Nu : ℕ) : ℝ))
    (hR' : ((M / 2 : ℕ) + R₀) / L + 1 ≤ R') (hNu : 2 * (((M / 2 : ℕ) + R₀) / L + 1) ≤ Nu)
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc)))}
    (h𝒳 : ∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * Nc))).induce
      (X : Set (Fin 3 → ZMod (L * Nc)))).Connected)
    {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {ν : ℝ}
    (hν : 0 < ν) {σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ}
    (hσ : ∀ X v, σ X v = 1 ∨ σ X v = -1)
    {U : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))}
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    {rd} (h𝓔 : 𝓔 ∈ activitySpace (fun g ↦ (activityLegWeight (e ^ (-1 / 4 : ℝ))
        (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size (L * Nc)) U
      (connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
      (activityLegs ((Int.castAddHom (ZMod (n * (L * Nu)))).compLeft (Fin 3)) (n * M) (L * Nc))
      rd)
    (hDU : connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
      (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ⊆ U)
    (hG : IsGaugeCovariantFst (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks n (cubeIndex (n * M) (L * Nc)))
      (connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
        (ofLex g).1) κ (size (L * Nc))
      (connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔 ≤ ENNReal.ofReal B)
    (Cc : (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)
    (hCc : ∀ X ∈ 𝒳.filter (fun X ↦ size (L * Nc) X ≤ L),
      ∀ ζ ∈ connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε))
        (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
      𝓔 X (-ζ) = map Cc (𝓔 X ζ)) :
    activityNorm (fun j : ActivityLeg (L * n * Nu) (L * n * M) s ×ₗ Fin 2 ↦
        activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1) κ (size Nc)
        (gaugeDomain (ι := Fin 3) (L * n) Nu M R' α (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε)))
        (fun Y A ↦ chamberContraction hMN e α ν σ 𝒳 𝓔 Y (A, 0)) ≤
      ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 3 * ε / 2) * B) := by
  unfold chamberContraction
  have hT : n * M * (L * Nc) = n * (L * Nu) := by rw [← hMN]; ring
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hK : 5 ≤ L * Nc := by
    have h' : L * M * (13 * L) ≤ L * M * Nc := by
      calc L * M * (13 * L) = 13 * L ^ 2 * M := by ring
        _ ≤ L * Nu := hN
        _ = L * M * Nc := by rw [← hMN]; ring
    have h13 := Nat.le_of_mul_le_mul_left h' (Nat.mul_pos (NeZero.pos L) (NeZero.pos M))
    have hNc := Nat.le_mul_of_pos_left Nc (NeZero.pos L)
    have := NeZero.one_le (n := L)
    omega
  have hL4 : 4 ≤ L := by
    have h1 : (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400) ≤ (L : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    rw [Real.rpow_one] at h1
    have : (4 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hd0 : 0 ≤ decay₀ := by
    unfold decay₀
    have := Real.log_nonneg (show (1 : ℝ) ≤ 72 by norm_num)
    positivity
  have h14 : 0 < e ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos he _
  have h24 : 0 ≤ e ^ (-1 / 4 + ε) := (Real.rpow_pos_of_pos he _).le
  have hw : ∀ g : ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2,
      ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ) =
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 :=
    fun g ↦ Real.coe_toNNReal _ (activityLegWeight_nonneg h14.le h24 _)
  have hp : ∀ μ, (Int.castAddHom (ZMod (n * (L * Nu)))).compLeft (Fin 3) (Pi.single μ 1) =
      Pi.single μ 1 := fun μ ↦ by
    funext ν
    by_cases hν : ν = μ
    · subst hν
      simp
    · simp [Pi.single_eq_of_ne hν]
  have hS : ∀ X ∈ 𝒳.filter (fun X ↦ size (L * Nc) X ≤ L), ((cubeWallGraph (Fin 3)
      (ZMod (L * Nc))).induce (X : Set (Fin 3 → ZMod (L * Nc)))).Connected ∧
        size (L * Nc) X ≤ L := fun X hX ↦ ⟨h𝒳 X (mem_filter.1 hX).1, (mem_filter.1 hX).2⟩
  have hκ' : decay₀ + 1 ≤ κ := by linarith
  have hLκ' : κ ≤ L * (κ - decay₀ - 2) := by
    have h5 : (0 : ℝ) ≤ L * (5 * decay₀ + 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  refine activityNorm_reblockFamily_adjustFamily_remainderFamily_apply_zero_le (Fintype.card_fin 3)
    hn hε
    hεbar hα.le hα1.le he hL h160 h9 (NeZero.pos M) hN hR₀ hR₀N hR' hNu h𝒳
    (fun X hX hS ↦ le_of_lt (not_le.1 fun h ↦ hS (mem_filter.2 ⟨hX, h⟩))) hκ' hLκ'
    (legGen_injective 0) (legGen_injective 1) legGen_one_ne_zero
    (fun g ↦ (ofLex g).1.isRight) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun g hg ↦ exists_ordinaryGen_of_isRight_eq_false hg) (h := e ^ (-1 / 4 : ℝ))
    (fun _ ↦ hw _) (fun _ ↦ hw _) Prod.fst (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩) hν hσ
    (fun X hX ↦ sitesOver_nonempty hT (by
      obtain ⟨⟨x, hx⟩⟩ := (hS X hX).1.nonempty
      exact ⟨x, hx⟩)) h𝓔 hDU hG hB0 (by simp only [hw]; exact hB) Cc hCc
    (fun X _ a ↦ ⟨toLex_inl_mem_activityLegs_iff _ X a 0, toLex_inl_mem_activityLegs_iff _ X a 1⟩)
    (fun X _ g g' ↦ differentiableOn_chamberChainImg_apply hT n e α σ X U g g')
    (fun X _ ζ g hg g' h ↦
      mem_activityLegs_of_chamberChainImg_apply_ne_zero hK hT _ n e α σ X ζ hg h)
    (fun X hX ζ hζ g ↦ by
      simp only [hw]
      exact weightedCoeffNorm_ι_chamberChainImg_le hT he hε.le (by linarith) he4 (by linarith)
        hα1.le hL1 h90 σ (fun v ↦ by rcases hσ X v with h | h <;> simp [h]) (hS X hX).1
        (hS X hX).2 hζ g)
    (fun X _ lam _ _ _ _ h₁ h₂ g ↦ by
      have h := gaugeSubst_chamberChainImg n hK hT n e α σ lam 0 h₁
        (fun l hl ↦ by rw [h₂ l hl]; simp) g
      rwa [add_zero] at h)
    _ _ (fun X hX v hv β ↦ ordinaryProj_chamberChainImg_ψ hT n e α σ (hS X hX).1 hv β)
    (fun X hX v hv β ↦ ordinaryProj_chamberChainImg_ψb hT n e α σ (hS X hX).1 hv β)
    (fun X hX ↦ exists_centre_hgeom_cubeIndex hMN (NeZero.pos M) hL4 (hS X hX).1 (hS X hX).2
      (fun l hl ↦ abs_valMinAbs_le_of_mem_nearLinks hl)
      (fun g hg ↦ exists_near_legSite_of_mem_activityLegs hp hg))
    (fun j ↦ activityLegWeight_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (by positivity) _) _)
    (fun g ↦ by
      rw [hw]
      exact (weightedCoeffNorm_ι_chamberLegScaling _ _ (L := (L : ℝ)) (by positivity) he g).le)

end Contraction

/-! ### The contraction on `K_k` -/

/-- **The relative contraction in `ℝ≥0∞`** ([RN1, eq:rg-contraction-window]; the `ℝ≥0∞` form of
`div_window_le_of_le_contraction`): for the weights `w_j = e_j^{1/4-7ε}`, `e_{k+1} = L^{1/2} e_k`,
`x ≤ c L^{-1/4+3ε/2} A` with `A < ∞` gives `x / w_{k+1} ≤ c L^{-3/8+11ε/2} A / w_k`. -/
theorem div_window_le_of_le_ofReal_mul {x A : ENNReal} {c L e ε : ℝ} (hc : 0 ≤ c) (hL : 1 ≤ L)
    (he : 0 < e) (hε : 0 ≤ ε) (hA : A ≠ ⊤)
    (hx : x ≤ ENNReal.ofReal (c * L ^ (-(1 / 4 : ℝ) + 3 * ε / 2)) * A) :
    x / ENNReal.ofReal ((L ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 7 * ε)) ≤
      ENNReal.ofReal (c * L ^ (-(3 / 8 : ℝ) + 11 * ε / 2)) *
        (A / ENNReal.ofReal (e ^ (1 / 4 - 7 * ε))) := by
  have hc' : 0 ≤ c * L ^ (-(1 / 4 : ℝ) + 3 * ε / 2) :=
    mul_nonneg hc (Real.rpow_nonneg (by linarith) _)
  have hc'' : 0 ≤ c * L ^ (-(3 / 8 : ℝ) + 11 * ε / 2) :=
    mul_nonneg hc (Real.rpow_nonneg (by linarith) _)
  have hxA : ENNReal.ofReal (c * L ^ (-(1 / 4 : ℝ) + 3 * ε / 2)) * A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA
  have hxt : x ≠ ⊤ := ne_top_of_le_ne_top hxA hx
  have hreal : x.toReal ≤ c * L ^ (-(1 / 4 : ℝ) + 3 * ε / 2) * A.toReal := by
    have h := ENNReal.toReal_mono hxA hx
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc'] at h
  have hw := div_window_le_of_le_contraction hc hL he hε ENNReal.toReal_nonneg hreal
  have he' : 0 < L ^ (1 / 2 : ℝ) * e := mul_pos (Real.rpow_pos_of_pos (by linarith) _) he
  rw [← ENNReal.ofReal_toReal hxt, ← ENNReal.ofReal_toReal hA,
    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos he' _),
    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos he _), ← ENNReal.ofReal_mul hc'']
  exact ENNReal.ofReal_le_ofReal hw

section OneConnection

variable {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nu] [NeZero Nc]
  [LinearOrder (ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2))]
  [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) (Fin 2 ⊕ Fin 2))]

/-- **[RN1, eq:rg-contraction-norm] on `K_k`, at the chamber objects and RN1's radii** (READING /
OPEN: the print states the bound on `K_k^{x,ℂ}`, QED3.tex 31a47c5 l.10025–10028; here
the pair proof read at one connection): under the hypotheses of the pair statement on RN1's domains
(`R̃_k` of radius `L M` at both levels, as `norm_chamberContraction_le_of_radius`), for
`E ∈ K_k^ℂ` (`chamberSingleActivitySpace`) the family `Y, 𝒜' ↦ 𝓛 (R E)^{nat}(Y; 𝒜', 0)` of the
first-connection lift `(𝒜, 𝒞) ↦ E(𝒜)` (extended by zero), restricted to `R̃_{k+1}`, has
`‖·‖_{k+1} ≤ c_fl L^{-1/4+3ε/2} ‖E‖_k`, `c_fl = 61 c_X K₀`. The contraction reads the lift only at
`0` and at `ζ_L`, in the smaller domain of radius `4 L M + 7` (`connectionScale_mem`); there the
lift lies in the pair activity space with at most the norm of `E`, is gauge covariant at zero
second gauge and charge conjugate (`extendFamily_fst_mem_activitySpace`,
`IsGaugeCovariantSingle.isGaugeCovariantFst_extendFamily_fst`, `extendFamily_fst_neg_eq`), and
`activityNorm_chamberContraction_apply_zero_le` applies. -/
theorem activityNorm_restrictFamily_chamberContraction_extendFamily_fst_le (hn : Odd n)
    {ε α e : ℝ} (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) (hα : 1 - ε < α) (hα1 : α < 1)
    (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) (he : 0 < e) (he4 : e ^ ε ≤ 1 / 4)
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1)
    (h9 : 9 * M * (L : ℝ) ^ ε * e ^ (2 * ε) ≤ 1)
    (h90 : 90 * sizeConst * L * M * e ^ ε ≤ 1) (hMN : M * Nc = Nu)
    (hN : 13 * L ^ 2 * M ≤ L * Nu)
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc)))}
    (h𝒳 : ∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * Nc))).induce
      (X : Set (Fin 3 → ZMod (L * Nc)))).Connected)
    {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {ν : ℝ}
    (hν : 0 < ν) {σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ}
    (hσ : ∀ X v, σ X v = 1 ∨ σ X v = -1)
    {E : Finset (Fin 3 → ZMod (L * Nc)) →
      gaugeDomain (ι := Fin 3) n (L * Nu) M ((L : ℝ) * M) α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace n (L * Nu) M (L * Nc) e ε α κ ((L : ℝ) * M)) :
    activityNorm (fun j : ActivityLeg (L * n * Nu) (L * n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1) κ (size Nc) Set.univ
      (restrictFamily (gaugeDomain (ι := Fin 3) (L * n) Nu M ((L : ℝ) * M) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
        (fun Y A ↦ chamberContraction hMN e α ν σ 𝒳 (fun X ζ ↦ extendFamily _ E X ζ.1) Y
          (A, 0))) ≤
      ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 3 * ε / 2)) *
        activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
          κ (size (L * Nc)) Set.univ E := by
  have hα0 : 0 ≤ α := by linarith
  have hL2400 := le_of_le_rpow_large hL
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.one_le
  have hNR : (13 : ℝ) * L ^ 2 * M ≤ L * Nu := by exact_mod_cast hN
  have hM2 : ((M / 2 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.div_le_self M 2
  have hM20 : (0 : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hLM : (L : ℝ) ≤ L * M := le_mul_of_one_le_right (by linarith) hM1
  have hR' : ((M / 2 : ℕ) + (4 * L * M + 7 : ℝ)) / L + 1 ≤ (L : ℝ) * M := by
    rw [div_add_one (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  have h13 : (13 : ℝ) * L * M ≤ Nu := by
    have h := hNR
    have hL0 : (0 : ℝ) < L := by linarith
    nlinarith
  have hR₀N : 2 * ((M / 2 : ℕ) + (4 * L * M + 7 : ℝ) + 1) ≤ ((L * Nu : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hNu : 2 * (((M / 2 : ℕ) + (4 * L * M + 7 : ℝ)) / L + 1) ≤ Nu := by nlinarith
  have hw : ∀ (c : ℝ), 0 < c → ∀ {T sc : ℕ} (ξ : ActivityLeg T sc (Fin 2 ⊕ Fin 2)),
      ((activityLegWeight (c ^ (-1 / 4 : ℝ)) (c ^ (-1 / 4 + ε)) ξ).toNNReal : ℝ) =
        activityLegWeight (c ^ (-1 / 4 : ℝ)) (c ^ (-1 / 4 + ε)) ξ := fun c hc _ _ ξ ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_pos_of_pos hc _).le
      (Real.rpow_pos_of_pos hc _).le _)
  have hc : 0 ≤ 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 3 * ε / 2) := by
    unfold sizeConst count₀
    positivity
  rw [mem_chamberSingleActivitySpace_iff] at hE
  obtain ⟨h1, h2, h3, -, -⟩ := hE
  revert E
  rw [connectionThreshold_one e, connectionThreshold_two e, connectionThreshold_three e,
    connectionThreshold_one ((L : ℝ) ^ (1 / 2 : ℝ) * e),
    connectionThreshold_two ((L : ℝ) ^ (1 / 2 : ℝ) * e),
    connectionThreshold_three ((L : ℝ) ^ (1 / 2 : ℝ) * e)]
  intro E h1 h2 h3
  have hsub := connectionDomain_anti_radius (ι := Fin 3) (n := n) (N := L * Nu) (M := M)
    (θ := α) (θ₁ := e ^ (-3 / 4 + ε)) (θ₂ := e ^ (-3 / 4 + 2 * ε)) (θ₃ := e ^ (-3 / 4 + 3 * ε))
    (t₁ := e ^ (-1 + 2 * ε)) (t₂ := e ^ (-1 + 3 * ε))
    (show (L : ℝ) * M ≤ 4 * L * M + 7 by nlinarith)
  have hfst : ∀ ζ ∈ connectionDomain (ι := Fin 3) n (L * Nu) M (4 * L * M + 7) α
      (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)),
      ζ.1 ∈ gaugeDomain (ι := Fin 3) n (L * Nu) M ((L : ℝ) * M) α (e ^ (-3 / 4 + ε))
        (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) := fun ζ hζ ↦ (Set.mem_prod.1 (hsub hζ)).1
  obtain ⟨hlift, hle⟩ := extendFamily_fst_mem_activitySpace
    (isOpen_splitGaugeDomain (ι := Fin 3) (n := n) (N := L * Nu) (M := M) (R := (L : ℝ) * M) hα0)
    hfst (rd₀ := fun X B B' ↦ ∀ l : LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3),
      l.Meets (Pi.single · 1) (cubeIndex (n * M) (L * Nc) ⁻¹' (X : Set (Fin 3 → ZMod (L * Nc)))) →
        B l = B' l)
    (rd := AgreeOnMeets (cubeIndex (n * M) (L * Nc))) (fun X ζ ζ' h l hl ↦ (h l hl).1) h1
  have hfinE : activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
      (ofLex g).1) κ (size (L * Nc)) Set.univ E < ⊤ := by
    simpa only [hw e he] using h1.2.2.2.1
  have hB : activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
      (ofLex g).1) κ (size (L * Nc)) (connectionDomain (ι := Fin 3) n (L * Nu) M (4 * L * M + 7) α
        (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) (fun X ζ ↦ extendFamily _ E X ζ.1) ≤
      ENNReal.ofReal (activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ))
        (e ^ (-1 / 4 + ε)) (ofLex g).1) κ (size (L * Nc)) Set.univ E).toReal := by
    rw [ENNReal.ofReal_toReal hfinE.ne]
    simpa only [hw e he] using hle
  have key := activityNorm_chamberContraction_apply_zero_le hn hε hεbar hα hα1 hL he he4 h160 h9
    h90 hMN hN le_rfl hR₀N hR' hNu h𝒳 hκ hLκ hν hσ hlift subset_rfl
    (IsGaugeCovariantSingle.isGaugeCovariantFst_extendFamily_fst hfst h2) ENNReal.toReal_nonneg hB
    (chamberChargeConj (Complex.I • chamberGamma 1))
    (fun X _ ζ hζ ↦ extendFamily_fst_neg_eq hfst (fun A hA ↦ neg_mem_gaugeDomain hA) h3 X hζ)
  rw [activityNorm_restrictFamily]
  refine key.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal hfinE.ne]

/-- **[RN1, eq:rg-contraction-window] on `K_k`** (READING / OPEN, the pair proof at one connection;
QED3.tex 31a47c5 l.10029–10032 and the proof's last paragraph, l.10183–10186): under the hypotheses
of `activityNorm_restrictFamily_chamberContraction_extendFamily_fst_le`, for the activity windows
`w_j^E = e_j^{1/4-7ε}`, `e_{k+1} = L^{1/2} e`,
`‖𝓛 (R E)^{nat}‖_{k+1} / w_{k+1}^E ≤ c_fl L^{-3/8+11ε/2} ‖E‖_k / w_k^E`. -/
theorem activityNorm_restrictFamily_chamberContraction_extendFamily_fst_div_le (hn : Odd n)
    {ε α e : ℝ} (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) (hα : 1 - ε < α) (hα1 : α < 1)
    (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) (he : 0 < e) (he4 : e ^ ε ≤ 1 / 4)
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1)
    (h9 : 9 * M * (L : ℝ) ^ ε * e ^ (2 * ε) ≤ 1)
    (h90 : 90 * sizeConst * L * M * e ^ ε ≤ 1) (hMN : M * Nc = Nu)
    (hN : 13 * L ^ 2 * M ≤ L * Nu)
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc)))}
    (h𝒳 : ∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * Nc))).induce
      (X : Set (Fin 3 → ZMod (L * Nc)))).Connected)
    {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {ν : ℝ}
    (hν : 0 < ν) {σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ}
    (hσ : ∀ X v, σ X v = 1 ∨ σ X v = -1)
    {E : Finset (Fin 3 → ZMod (L * Nc)) →
      gaugeDomain (ι := Fin 3) n (L * Nu) M ((L : ℝ) * M) α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace n (L * Nu) M (L * Nc) e ε α κ ((L : ℝ) * M)) :
    activityNorm (fun j : ActivityLeg (L * n * Nu) (L * n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1) κ (size Nc) Set.univ
      (restrictFamily (gaugeDomain (ι := Fin 3) (L * n) Nu M ((L : ℝ) * M) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
        (fun Y A ↦ chamberContraction hMN e α ν σ 𝒳 (fun X ζ ↦ extendFamily _ E X ζ.1) Y
          (A, 0))) / ENNReal.ofReal (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 7 * ε)) ≤
      ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 11 * ε / 2)) *
        (activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
          (ofLex g).1) κ (size (L * Nc)) Set.univ E / ENNReal.ofReal (e ^ (1 / 4 - 7 * ε))) := by
  have hL1 : (1 : ℝ) ≤ L := by linarith [le_of_le_rpow_large hL]
  have hc₀ : 0 ≤ 61 * (sizeConst * count₀) := by
    unfold sizeConst count₀
    positivity
  have hfin : activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
      (ofLex g).1) κ (size (L * Nc)) Set.univ E < ⊤ := by
    have h := (mem_chamberSingleActivitySpace_iff.1 hE).1.2.2.2.1
    have hw : ∀ g : ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ) =
          activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
      Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_pos_of_pos he _).le
        (Real.rpow_pos_of_pos he _).le _)
    simpa only [hw] using h
  have h := activityNorm_restrictFamily_chamberContraction_extendFamily_fst_le hn hε hεbar hα hα1
    hL he he4 h160 h9 h90 hMN hN h𝒳 hκ hLκ hν hσ hE
  exact div_window_le_of_le_ofReal_mul hc₀ hL1 he hε.le hfin.ne h

end OneConnection

/-! ### A joint instance -/

section Witness

/-- **RN1's charge conditions hold for a small charge** (witness of
eq:rg-adjustment-charge-condition in the form of
`activityNorm_restrictFamily_chamberContraction_extendFamily_fst_le` at `M = 1`): for `L ≥ 1` and
`0 < ε ≤ 1/2` the charge `e = t^{1/ε}`, `t = (160 L² + 4869 L + 4)⁻¹`, satisfies `e^ε ≤ 1/4`,
`160 L^{1+3ε/2} e^ε ≤ 1`, `9 L^ε e^{2ε} ≤ 1` and `90 c_X L e^ε ≤ 1`. -/
theorem exists_charge_contraction_conditions {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ e : ℝ, 0 < e ∧ e ^ ε ≤ 1 / 4 ∧
      160 * L ^ (1 + 3 * ε / 2) * ((1 : ℕ) : ℝ) * e ^ ε ≤ 1 ∧
      9 * ((1 : ℕ) : ℝ) * L ^ ε * e ^ (2 * ε) ≤ 1 ∧
      90 * sizeConst * L * ((1 : ℕ) : ℝ) * e ^ ε ≤ 1 := by
  set c : ℝ := 160 * L ^ 2 + 4869 * L + 4 with hc
  have hc4 : 4 ≤ c := by nlinarith [hc, sq_nonneg L]
  have hc0 : 0 < c := by linarith
  have ht0 : 0 < c⁻¹ := inv_pos.2 hc0
  have ht1 : c⁻¹ ≤ 1 / 4 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hc4
  have hct : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0.ne'
  have he1 : (c⁻¹ ^ (1 / ε)) ^ ε = c⁻¹ := by
    rw [← Real.rpow_mul ht0.le, one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one]
  have he2 : (c⁻¹ ^ (1 / ε)) ^ (2 * ε) = c⁻¹ ^ 2 := by
    have h2 : 1 / ε * (2 * ε) = 2 := by
      rw [one_div, ← mul_assoc, mul_comm ε⁻¹ 2, mul_assoc, inv_mul_cancel₀ hε.ne', mul_one]
    rw [← Real.rpow_mul ht0.le, h2, Real.rpow_two]
  have hX : ∀ X : ℝ, X ≤ c → X * c⁻¹ ≤ 1 := fun X hX ↦
    (mul_le_mul_of_nonneg_right hX ht0.le).trans_eq hct
  refine ⟨c⁻¹ ^ (1 / ε), Real.rpow_pos_of_pos ht0 _, ?_, ?_, ?_, ?_⟩
  · rw [he1]
    exact ht1
  · rw [he1, Nat.cast_one, mul_one]
    refine hX _ ?_
    have h := Real.rpow_le_rpow_of_exponent_le hL (show 1 + 3 * ε / 2 ≤ (2 : ℝ) by linarith)
    rw [Real.rpow_two] at h
    nlinarith [hc]
  · rw [he2, Nat.cast_one, mul_one]
    have hLε : L ^ ε ≤ L := by
      have h := Real.rpow_le_rpow_of_exponent_le hL (hε1.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
      rwa [Real.rpow_one] at h
    have ht2 : c⁻¹ ^ 2 ≤ c⁻¹ := by
      rw [sq]
      exact mul_le_of_le_one_left ht0.le (ht1.trans (by norm_num))
    calc 9 * L ^ ε * c⁻¹ ^ 2 ≤ 9 * L * c⁻¹ :=
          mul_le_mul (by linarith) ht2 (by positivity) (by linarith)
      _ ≤ 1 := hX _ (by nlinarith [hc])
  · rw [he1, Nat.cast_one, mul_one]
    refine hX _ ?_
    unfold sizeConst
    nlinarith [hc]

/-- **A joint instance of the contraction on `K_k`** (witness that its hypotheses are not void: the
lift of a NONZERO member of `K_k`): for every `0 < ε ≤ 1/200` and `1 - ε < α < 1` there are an odd
`L` with RN1's large-`L` condition (`exists_odd_baseScale`), the rate `κ = 7 κ₀ + 7` with
eq:rg-contraction-polymer-parameters, a charge `e > 0` with eq:rg-adjustment-charge-condition at
`M = 1` and the torus sides `N_u = N_c = 13 L` (`13 L² M ≤ L N_u`), such that at every level `k`
(scale `n = L^k`, odd) and radius `B > 0` a NONZERO `E ∈ K_k^ℂ` with `‖E‖_k ≤ B` exists whose
first-connection lift `(𝒜, 𝒞) ↦ E(𝒜)` satisfies, on `R̃_k × 𝔛_k` of radius `4 L M + 7`, the
premises of `activityNorm_chamberContraction_apply_zero_le` jointly: it lies in the pair activity
space (reading the bonds meeting its polymer on the domain), has norm at most `B`, is gauge
covariant at zero second gauge and charge conjugate for `𝖢 = iγ₂`. Its radius conditions follow
from `L`, `M`, `N_u` (see the proof of
`activityNorm_restrictFamily_chamberContraction_extendFamily_fst_le`). -/
theorem exists_chamberContraction_extendFamily_fst_premises {ε α : ℝ} (hε : 0 < ε)
    (hεbar : ε ≤ 1 / 200) (hα : 1 - ε < α) :
    ∃ (L : ℕ) (_ : NeZero L), Odd L ∧ 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400) ∧
    ∃ κ : ℝ, 7 * decay₀ + 7 ≤ κ ∧ κ ≤ L * (κ - 6 * decay₀ - 4) - 1 ∧
    ∃ e : ℝ, 0 < e ∧ e ^ ε ≤ 1 / 4 ∧
      160 * (L : ℝ) ^ (1 + 3 * ε / 2) * ((1 : ℕ) : ℝ) * e ^ ε ≤ 1 ∧
      9 * ((1 : ℕ) : ℝ) * (L : ℝ) ^ ε * e ^ (2 * ε) ≤ 1 ∧
      90 * sizeConst * L * ((1 : ℕ) : ℝ) * e ^ ε ≤ 1 ∧ 1 * (13 * L) = 13 * L ∧
      13 * L ^ 2 * 1 ≤ L * (13 * L) ∧
    ∀ (k : ℕ) [LinearOrder (ActivityLeg (L ^ k * (L * (13 * L))) (L ^ k * 1) (Fin 2 ⊕ Fin 2))]
      {B : ℝ}, 0 < B →
    ∃ E ∈ chamberSingleActivitySpace (L ^ k) (L * (13 * L)) 1 (L * (13 * L)) e ε α
        (7 * decay₀ + 7) ((L : ℝ) * (1 : ℕ)), E ≠ 0 ∧
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
        (7 * decay₀ + 7) (size (L * (13 * L))) Set.univ E ≤ ENNReal.ofReal B ∧
      (fun X ζ ↦ extendFamily _ E X ζ.1) ∈ activitySpace (fun g ↦ (activityLegWeight
          (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) (7 * decay₀ + 7)
        (size (L * (13 * L)))
        (connectionDomain (ι := Fin 3) (L ^ k) (L * (13 * L)) 1 (4 * L * ((1 : ℕ) : ℝ) + 7) α
          (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε)))
        (connectionDomain (ι := Fin 3) (L ^ k) (L * (13 * L)) 1 (4 * L * ((1 : ℕ) : ℝ) + 7) α
          (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε)))
        (activityLegs ((Int.castAddHom (ZMod (L ^ k * (L * (13 * L))))).compLeft (Fin 3))
          (L ^ k * 1) (L * (13 * L)))
        (fun X ζ ζ' ↦ ζ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (13 * L)) 1
            (4 * L * ((1 : ℕ) : ℝ) + 7) α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
            (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ∧
          ζ' ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (13 * L)) 1
            (4 * L * ((1 : ℕ) : ℝ) + 7) α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
            (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ∧
          AgreeOnMeets (cubeIndex (L ^ k * 1) (L * (13 * L))) X ζ ζ') ∧
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
        (7 * decay₀ + 7) (size (L * (13 * L)))
        (connectionDomain (ι := Fin 3) (L ^ k) (L * (13 * L)) 1 (4 * L * ((1 : ℕ) : ℝ) + 7) α
          (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε))) (fun X ζ ↦ extendFamily _ E X ζ.1) ≤ ENNReal.ofReal B ∧
      IsGaugeCovariantFst (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ legSite (ofLex g).1) (nearLinks (L ^ k) (cubeIndex (L ^ k * 1) (L * (13 * L))))
        (connectionDomain (ι := Fin 3) (L ^ k) (L * (13 * L)) 1 (4 * L * ((1 : ℕ) : ℝ) + 7) α
          (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε))) (fun X ζ ↦ extendFamily _ E X ζ.1) ∧
      ∀ X, ∀ ζ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (13 * L)) 1
          (4 * L * ((1 : ℕ) : ℝ) + 7) α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
          (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
        extendFamily _ E X (-ζ).1 =
          map (chamberChargeConj (Complex.I • chamberGamma 1)) (extendFamily _ E X ζ.1) := by
  obtain ⟨L, hLo, hL5, hlarge, -, hLκ, -⟩ :=
    exists_odd_baseScale (κ := 7 * orderedKappaZero + 7) le_rfl
  have : NeZero L := ⟨by omega⟩
  have hk0 : orderedKappaZero = decay₀ := rfl
  have hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400) := by
    have h : (1 : ℝ) / 8 - 3 * orderedEpsilon / 2 = 1 / 8 - 3 / 400 := by
      norm_num [orderedEpsilon]
    rw [← h]
    exact hlarge
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  obtain ⟨e, he, he4, h160, h9, h90⟩ :=
    exists_charge_contraction_conditions hL1 hε (hεbar.trans (by norm_num))
  rw [hk0] at hLκ
  refine ⟨L, inferInstance, hLo, hL, 7 * decay₀ + 7, le_rfl, hLκ, e, he, he4, h160, h9, h90,
    one_mul _, le_of_eq (by ring), fun k _ B hB ↦ ?_⟩
  have hα0 : 0 ≤ α := by linarith
  obtain ⟨E, hE, hE0, hEB, -⟩ := exists_ne_zero_mem_chamberSingleActivitySpace_activityNorm_le
    (n := L ^ k) (N := L * (13 * L)) (M := 1) (K := L * (13 * L)) (one_mul _) hLo.pow odd_one
    (ε := ε) (α := α) (κ := 7 * decay₀ + 7) (R₀ := (L : ℝ) * (1 : ℕ)) he hB
  obtain ⟨h1, h2, h3, -, -⟩ := mem_chamberSingleActivitySpace_iff.1 hE
  have hsub := connectionDomain_anti_radius (ι := Fin 3) (n := L ^ k) (N := L * (13 * L))
    (M := 1) (θ := α) (θ₁ := e ^ (-3 / 4 + ε)) (θ₂ := e ^ (-3 / 4 + 2 * ε))
    (θ₃ := e ^ (-3 / 4 + 3 * ε)) (t₁ := e ^ (-1 + 2 * ε)) (t₂ := e ^ (-1 + 3 * ε))
    (show (L : ℝ) * ((1 : ℕ) : ℝ) ≤ 4 * L * ((1 : ℕ) : ℝ) + 7 by push_cast; linarith)
  have hfst : ∀ ζ ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * (13 * L)) 1
      (4 * L * ((1 : ℕ) : ℝ) + 7) α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
      (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
      ζ.1 ∈ gaugeDomain (ι := Fin 3) (L ^ k) (L * (13 * L)) 1 ((L : ℝ) * (1 : ℕ)) α
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) := by
    intro ζ hζ
    rw [connectionThreshold_one, connectionThreshold_two, connectionThreshold_three]
    exact (Set.mem_prod.1 (hsub hζ)).1
  have hw : ∀ g : ActivityLeg (L ^ k * (L * (13 * L))) (L ^ k * 1) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ) =
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_pos_of_pos he _).le
      (Real.rpow_pos_of_pos he _).le _)
  obtain ⟨hlift, hle⟩ := extendFamily_fst_mem_activitySpace
    (isOpen_splitGaugeDomain (ι := Fin 3) (n := L ^ k) (N := L * (13 * L)) (M := 1)
      (R := (L : ℝ) * (1 : ℕ)) hα0)
    hfst (rd₀ := fun X B B' ↦ ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (13 * L)))) (Fin 3),
      l.Meets (Pi.single · 1)
        (cubeIndex (L ^ k * 1) (L * (13 * L)) ⁻¹' (X : Set (Fin 3 → ZMod (L * (13 * L))))) →
        B l = B' l)
    (rd := AgreeOnMeets (cubeIndex (L ^ k * 1) (L * (13 * L)))) (fun X ζ ζ' h l hl ↦ (h l hl).1)
    h1
  refine ⟨E, hE, hE0, hEB, hlift, ?_,
    IsGaugeCovariantSingle.isGaugeCovariantFst_extendFamily_fst hfst h2,
    fun X ζ hζ ↦ extendFamily_fst_neg_eq hfst (fun A hA ↦ neg_mem_gaugeDomain hA) h3 X hζ⟩
  simp only [hw] at hle
  exact hle.trans hEB

end Witness

end AbelianGauge.Extraction
