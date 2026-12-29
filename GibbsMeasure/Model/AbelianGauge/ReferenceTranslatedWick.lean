/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceProductBound
public import GibbsMeasure.Model.AbelianGauge.ChamberExtension

/-!
# Translated Wick products on the even reference cells

[QED3] eq:transfer-translated-Wick (QED3.tex 31a47c5 L19873–19879): "every finite set
`Y ⊂ (R*/L)ℤ³` of points incongruent modulo `Rℤ³` satisfies
`|E ∏_{y ∈ Y} W_m(F♯(τ_y f^η); v_η, c_m)| ≤ u_m^{|Y|}`". The cells of the reference tori have
width `pη/2`, `pη = R*/L`; on the even cells `2k` the wall copy of the cell is the translation
by `pηk` (rs109 §8.4), so a translation family is a family of distinct even cells.

* `translateForm_translateForm`: `τ_a τ_b β = τ_{a + b} β`;
* `referenceCellForm_two_mul_cell`: the copy of the placed probe in the even cell `2k` is the
  translate `τ_{pηk + v} β`;
* `abs_integral_prod_probeWick_translate_le`: **reduction of eq:transfer-translated-Wick** to
  [VT] Theorem A (9) (`abs_integral_prod_probeWick_le`) on the carrier's all-flux cubic law of side
  `R L p`, for every finite set of translations `pηk`, `k ∈ {0, …, RL - 1}³` (a complete set of
  representatives modulo the period `RLpη`), the empty family included;
* `periodizedSample_translateForm`, `periodizedSample_translateForm_of_proj_eq_zero`: the
  periodized sample of `τ_{ηw} g` is the torus translate by `w mod m`; periods act trivially;
* `abs_integral_prod_probeWick_translate_incongruent_le`: every finite family `y` of points
  `pηy` incongruent modulo the torus (`y` injective modulo `RL`), by periodicity;
* `cubicChamberFieldLaw_eq_cubicFieldLaw`, `chamberExtensionLaw_eq_map_cubicFieldLaw`,
  `tsum_plaquetteSample_mul_periodicExtension`: the consumer's cochain law (the law under lgt's
  `chamberFieldLaw = stepLaw η chamberExtensionLaw`) is the periodic extension of the all-flux
  law, and the cell pairing `∑_c g_[η](c) ũ(c)` of the extension is the periodized pairing;
* `abs_integral_prod_probeWick_chamberExtensionLaw_le`: the translated-Wick clause on
  `chamberExtensionLaw … N`, `2N = RLp`, for every incongruent family, at the cell pairings.
  NOT the source statement: `F♯` (lgt `stepField`) and `cellAverage η f^η = plaquetteSample`
  are lgt objects, owed there (Divergences QED3-RG-LEAF).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain Finset Real
open scoped ContDiff
open RandomField (pairing)

namespace AbelianGauge

/-- Translations compose: `τ_a τ_b β = τ_{a + b} β`. -/
theorem translateForm_translateForm (a b : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    translateForm a (translateForm b β) = translateForm (a + b) β := by
  funext μ ν y
  simp only [translateForm, sub_sub, add_comm a b]

/-- **The even cells are translations** ([VT] L482–488 at even indices): the copy in the cell
`2k` (cells of side `pη/2`) of the probe placed at `v` is `τ_{pηk + v} β`. -/
theorem referenceCellForm_two_mul_cell (p : ℕ) (η : ℝ) (v : ProbeSpace)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (k : Fin 3 → ℕ) :
    referenceCellForm p η v β (fun i ↦ 2 * k i) =
      translateForm (latticePoint η (fun i ↦ ((k i * p : ℕ) : ℤ)) + v) β := by
  have hl : ∀ μ (γ : Fin 3 → Fin 3 → ProbeSpace → ℝ), wallLayer p (η / 2) (fun i ↦ 2 * k i) μ γ =
      translateForm (latticePoint η (Pi.single μ ((k μ * p : ℕ) : ℤ))) γ := by
    intro μ γ
    unfold wallLayer
    rw [ite_eq_left (show Even (2 * k μ) from even_two_mul _)]
    congr 1
    funext i
    by_cases hi : i = μ
    · subst hi
      simp only [latticePoint, Pi.single_eq_same]
      push_cast
      ring
    · simp [latticePoint, Pi.single_eq_of_ne hi]
  simp only [referenceCellForm, wallForm, hl, translateForm_translateForm]
  congr 1
  funext i
  fin_cases i <;> simp [latticePoint]

/-- **Reduction of [QED3] eq:transfer-translated-Wick to [VT] Theorem A (9)**
(QED3.tex 31a47c5 L19873–19879; rs109 §8.4): under the hypotheses of
`abs_integral_prod_probeWick_le`, for every finite set `Y` of `k ∈ {0, …, RL - 1}³`, the Wick
probes of the translates `τ_{pηk + v} β` (`v = ηx` the placement) on the all-flux cubic law of
side `R L p` obey `|E ∏_{k ∈ Y} W(X_k)| ≤ u^{|Y|}`; `Y = ∅` is included. NOT the source
statement (arbitrary incongruent families, the source's `E_{N,T}` and `F♯`; Divergences
QED3-RG-LEAF). -/
theorem abs_integral_prod_probeWick_translate_le (p : ℕ) [NeZero p] (hpo : Odd p) (hp3 : 3 ≤ p)
    {L R : ℕ} [NeZero L] [NeZero R] (hL : 5 ≤ L) (hLR : L ≤ R) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (μ : ℝ) {q e : ℝ} (hq : 0 < q) (he : 0 < e)
    (he3 : e ≤ 1 / 3)
    (hW3 : 6 * (8 * (L : ℝ) ^ 3) * (q ^ 2 * (L * p : ℕ)) * Real.log (1 / e) ≤ π ^ 2) (c : ℝ)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    {r : ℝ} (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η)
    (x : ProbeLattice)
    (hcell : ∀ i, r + 2 * η < z i + latticePoint η x i ∧
      2 * (z i + latticePoint η x i + r + 3 * η) ≤ η * p)
    {k : ℕ} (hk : k = 2 ∨ k = 4) (Y : Finset (Fin 3 → Fin (R * L))) :
    |∫ F, ∏ y ∈ Y, (e⁻¹ ^ k * scaledHermite k (latticeVariance η β)
        (pairing (periodizedSample (fun _ ↦ R * L * p) η (probeTest η
          (translateForm (latticePoint η (fun i ↦ (((y i : ℕ) * p : ℕ) : ℤ)) +
            latticePoint η x) β))) F) - c)
          ∂cubicFieldLaw (R * L * p) w ρ μ q| ≤
      referenceWickBound (L * p) p L w ρ μ q η e c (latticePoint η x) β k ^ Y.card := by
  let emb : (Fin 3 → Fin (R * L)) ↪ (∀ _ : Fin 3, Fin (2 * (R * L))) :=
    ⟨fun y i ↦ ⟨2 * (y i : ℕ), by have := (y i).2; linarith⟩, fun y y' h ↦ by
      funext i
      have := congrFun h i
      simp only [Fin.mk.injEq] at this
      exact Fin.ext (by omega)⟩
  have hs : ∀ y : Fin 3 → Fin (R * L),
      referenceCellSample (R * L * p) p η (latticePoint η x) β (fun i ↦ ((emb y i : Fin _) : ℕ)) =
        periodizedSample (fun _ ↦ R * L * p) η (probeTest η
          (translateForm (latticePoint η (fun i ↦ (((y i : ℕ) * p : ℕ) : ℤ)) +
            latticePoint η x) β)) := fun y ↦ by
    rw [referenceCellSample]
    congr 2
    exact referenceCellForm_two_mul_cell p η _ β (fun i ↦ (y i : ℕ))
  have h := abs_integral_prod_probeWick_le p hpo hp3 hL hLR hw hρ μ hq he he3 hW3 c hβ hsupp hη
    x hcell hk (Y.map emb)
  simp only [Finset.card_map, Finset.prod_map, hs] at h
  exact h

/-! ### Periodicity of the periodized sample -/

/-- **Translation of the periodized sample**: the periodized plaquette sample of `τ_{ηw} g` is
the torus translate, by the image of `w`, of the periodized sample of `g`. -/
theorem periodizedSample_translateForm (m : Fin 3 → ℕ) (η : ℝ)
    (g : Fin 3 → Fin 3 → ProbeSpace → ℝ) (w : ProbeLattice) :
    periodizedSample m η (translateForm (latticePoint η w) g) =
      (periodizedSample m η g).mapDomain (cellTranslate (cubicProjHom m w)) := by
  have hinj : ∀ v : ProbeLattice, Function.Injective (cellTranslate (ι := Fin 3) (k := 2) v) :=
    fun v c c' h ↦ by
      simpa only [cellTranslate_neg_cellTranslate] using congrArg (cellTranslate (-v)) h
  have hpt : plaquetteSample η (translateForm (latticePoint η w) g) =
      plaquetteSample η g ∘ cellTranslate (-w) := funext fun c ↦ by
    rw [plaquetteSample_translateForm, Function.comp_apply]
    exact congrArg _ (CubicalCell.ext (sub_eq_add_neg _ _) rfl)
  by_cases h : (Function.support (plaquetteSample η g)).Finite
  · have h' : (Function.support
        (plaquetteSample η (translateForm (latticePoint η w) g))).Finite := by
      rw [hpt, Function.support_comp_eq_preimage]
      exact h.preimage (hinj _).injOn
    have hof : Finsupp.ofSupportFinite _ h' =
        (Finsupp.ofSupportFinite _ h).mapDomain (cellTranslate w) := by
      ext c
      conv_rhs => rw [← cellTranslate_cellTranslate_neg w c]
      rw [Finsupp.mapDomain_apply_of_injective (hinj w), Finsupp.ofSupportFinite_coe,
        Finsupp.ofSupportFinite_coe, hpt, Function.comp_apply]
    rw [periodizedSample_eq h', periodizedSample_eq h, hof, ← Finsupp.mapDomain_comp,
      ← Finsupp.mapDomain_comp]
    congr 1
    funext c
    exact CubicalCell.ext (map_add _ _ _) rfl
  · have h' : ¬ (Function.support
        (plaquetteSample η (translateForm (latticePoint η w) g))).Finite := fun h' ↦ h <| by
      have he : plaquetteSample η g =
          plaquetteSample η (translateForm (latticePoint η w) g) ∘ cellTranslate w := by
        rw [hpt]
        funext c
        simp only [Function.comp_apply, cellTranslate_neg_cellTranslate]
      rw [he, Function.support_comp_eq_preimage]
      exact h'.preimage (hinj _).injOn
    simp only [periodizedSample, h, h', dite_false, Finsupp.mapDomain_zero]

/-- **Periodicity of the periodized sample**: translating by a period of the torus (a lattice
vector `w ≡ 0` modulo the sides `m`) leaves the periodized sample unchanged. -/
theorem periodizedSample_translateForm_of_proj_eq_zero {m : Fin 3 → ℕ} (η : ℝ)
    (g : Fin 3 → Fin 3 → ProbeSpace → ℝ) {w : ProbeLattice} (hw : cubicProjHom m w = 0) :
    periodizedSample m η (translateForm (latticePoint η w) g) = periodizedSample m η g := by
  have h0 : (cellTranslate (0 : ∀ i, ZMod (m i)) :
      CubicalCell (∀ i, ZMod (m i)) (Fin 3) 2 → CubicalCell (∀ i, ZMod (m i)) (Fin 3) 2) = id :=
    funext cellTranslate_zero
  rw [periodizedSample_translateForm, hw, h0, Finsupp.mapDomain_id]

/-! ### Arbitrary incongruent families -/

/-- **[QED3] eq:transfer-translated-Wick for every finite family incongruent modulo the torus**,
on the carrier's all-flux law (QED3.tex 31a47c5 L19872–19879): for every finite family
`y : ι → ℤ³` whose points are pairwise incongruent modulo `RL` (the translations
`(R*/L) y = pη y` are incongruent modulo the side `R L p η` of the torus), the Wick probes of
`τ_{pηy + v} β` obey `|E ∏_a W(X_a)| ≤ u^{|ι|}`. Each translate is reduced to its representative
in `{0, …, RL - 1}³` by the periodicity of the periodized sample
(`periodizedSample_translateForm_of_proj_eq_zero`); then `abs_integral_prod_probeWick_translate_le`.
NOT the source statement: the source's `E_{N,T}` and `F♯` are the lgt step-field law
(`abs_integral_prod_probeWick_chamberExtensionLaw_le` gives the cochain form; Divergences
QED3-RG-LEAF). -/
theorem abs_integral_prod_probeWick_translate_incongruent_le (p : ℕ) [NeZero p] (hpo : Odd p)
    (hp3 : 3 ≤ p) {L R : ℕ} [NeZero L] [NeZero R] (hL : 5 ≤ L) (hLR : L ≤ R) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (μ : ℝ) {q e : ℝ} (hq : 0 < q) (he : 0 < e)
    (he3 : e ≤ 1 / 3)
    (hW3 : 6 * (8 * (L : ℝ) ^ 3) * (q ^ 2 * (L * p : ℕ)) * Real.log (1 / e) ≤ π ^ 2) (c : ℝ)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    {r : ℝ} (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η)
    (x : ProbeLattice)
    (hcell : ∀ i, r + 2 * η < z i + latticePoint η x i ∧
      2 * (z i + latticePoint η x i + r + 3 * η) ≤ η * p)
    {k : ℕ} (hk : k = 2 ∨ k = 4) {ι : Type*} [Fintype ι] (y : ι → ProbeLattice)
    (hy : Function.Injective fun a ↦ cubicProjHom (fun _ : Fin 3 ↦ R * L) (y a)) :
    |∫ F, ∏ a, (e⁻¹ ^ k * scaledHermite k (latticeVariance η β)
        (pairing (periodizedSample (fun _ ↦ R * L * p) η (probeTest η
          (translateForm (latticePoint η (fun i ↦ y a i * p) + latticePoint η x) β))) F) - c)
          ∂cubicFieldLaw (R * L * p) w ρ μ q| ≤
      referenceWickBound (L * p) p L w ρ μ q η e c (latticePoint η x) β k ^ Fintype.card ι := by
  classical
  let rep : ProbeLattice → Fin 3 → Fin (R * L) := fun v i ↦
    ⟨(v i : ZMod (R * L)).val, ZMod.val_lt _⟩
  have hrep : ∀ v i, ((rep v i : ℕ) : ZMod (R * L)) = (v i : ZMod (R * L)) :=
    fun v i ↦ ZMod.natCast_zmod_val _
  have hs : ∀ v : ProbeLattice,
      periodizedSample (fun _ ↦ R * L * p) η (probeTest η
        (translateForm (latticePoint η (fun i ↦ v i * p) + latticePoint η x) β)) =
      periodizedSample (fun _ ↦ R * L * p) η (probeTest η
        (translateForm (latticePoint η (fun i ↦ (((rep v i : ℕ) * p : ℕ) : ℤ)) +
          latticePoint η x) β)) := fun v ↦ by
    have hsplit : latticePoint η (fun i ↦ v i * p) + latticePoint η x =
        latticePoint η (fun i ↦ (v i - (rep v i : ℕ)) * p) +
          (latticePoint η (fun i ↦ (((rep v i : ℕ) * p : ℕ) : ℤ)) + latticePoint η x) := by
      ext i
      simp only [Pi.add_apply, latticePoint]
      push_cast
      ring
    rw [hsplit, ← translateForm_translateForm, probeTest_translateForm,
      periodizedSample_translateForm_of_proj_eq_zero]
    funext i
    rw [cubicProjHom_apply, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hd : ((R * L : ℕ) : ℤ) ∣ v i - (rep v i : ℕ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by push_cast; rw [hrep, sub_self])
    have := mul_dvd_mul_right hd (p : ℤ)
    push_cast at this ⊢
    exact this
  have hinj : Function.Injective fun a ↦ rep (y a) := fun a a' h ↦ hy <| funext fun i ↦ by
    have := congrFun h i
    simp only [rep, Fin.mk.injEq] at this
    change (y a i : ZMod (R * L)) = (y a' i : ZMod (R * L))
    exact ZMod.val_injective _ this
  have h := abs_integral_prod_probeWick_translate_le p hpo hp3 hL hLR hw hρ μ hq he he3 hW3 c hβ
    hsupp hη x hcell hk (Finset.univ.map ⟨fun a ↦ rep (y a), hinj⟩)
  simp only [Finset.card_map, Finset.card_univ, Finset.prod_map,
    Function.Embedding.coeFn_mk] at h
  simp only [hs]
  exact h

/-! ### The consumer's cochain law -/

/-- The chamber field law of the antiperiodic cubic torus `(ℤ/2N)³` at the diagonal parameter
`μ + (ρ/2) ∑ᵢ wᵢ` and the period `2π/q` is the all-flux law `cubicFieldLaw (2N)`. -/
theorem cubicChamberFieldLaw_eq_cubicFieldLaw (w : Fin 4 → ℝ) (ρ μ q : ℝ) (N : ℕ) [NeZero N] :
    cubicChamberFieldLaw w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q) N =
      cubicFieldLaw (2 * N) w ρ μ q :=
  rfl

/-- **The cochain law of lgt's `chamberFieldLaw`** (`chamberFieldLaw w ρ μ q η N = stepLaw η
(chamberExtensionLaw w ρ (μ + (ρ/2)∑ᵢwᵢ) (2π/q) N)`) is the periodic extension to the
plaquettes of `ℤ³` of the all-flux law `cubicFieldLaw (2N)`. -/
theorem chamberExtensionLaw_eq_map_cubicFieldLaw (w : Fin 4 → ℝ) (ρ μ q : ℝ) (N : ℕ)
    [NeZero N] :
    chamberExtensionLaw w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q) N =
      (cubicFieldLaw (2 * N) w ρ μ q).map
        (RandomField.periodicExtension (cubicProjHom fun _ : Fin 3 ↦ 2 * N) 2) :=
  rfl

/-- **The cell pairing of a periodic extension** (QED3.tex 31a47c5 eq:cells-observable
L16206–16208 and eq:limit-step-pairing L20159, cochain side): for a two-form whose plaquette
sample is finitely supported, `∑_c g_[η](c) ũ(c) = ⟨g_per, u⟩` for the periodic extension `ũ`
of a torus cochain `u`. -/
theorem tsum_plaquetteSample_mul_periodicExtension {m : Fin 3 → ℕ} {η : ℝ}
    {g : Fin 3 → Fin 3 → ProbeSpace → ℝ} (h : (Function.support (plaquetteSample η g)).Finite)
    (u : CubicalCell (∀ i, ZMod (m i)) (Fin 3) 2 → ℝ) :
    ∑' c, plaquetteSample η g c * RandomField.periodicExtension (cubicProjHom m) 2 u c =
      pairing (periodizedSample m η g) u := by
  rw [periodizedSample_eq h, ← RandomField.pairing_periodicExtension, RandomField.pairing_apply,
    tsum_eq_sum (s := (Finsupp.ofSupportFinite _ h).support) fun c hc ↦ ?_]
  · rfl
  · rw [Finsupp.mem_support_iff, Finsupp.ofSupportFinite_coe, not_not] at hc
    rw [hc, zero_mul]

/-- **[QED3] eq:transfer-translated-Wick on the consumer's cochain law** (QED3.tex 31a47c5
L19872–19879): on the periodic extension `chamberExtensionLaw … N` of the all-flux law of the
cutoff torus `(ℤ/2N)³`, `2N = R L p` (the source's `n = 8hL^{T+N}` at `R = 8L^{T - T*}`), every
finite family `y` incongruent modulo `RL` has `|E ∏_a W(⟨(τ_{pηy_a + v} f^η)_[η], u⟩)| ≤ u^{|ι|}`,
the cell pairing `∑_c (τ f^η)_[η](c) u(c)` being the cochain form of `F♯(τ_y f^η)`
(eq:limit-step-pairing, eq:cells-observable). NOT the source statement: lgt's
`chamberFieldLaw = stepLaw η chamberExtensionLaw` carries `F♯`; `stepField_apply` and the
identification `cellAverage η f^η = plaquetteSample η (probeTest η β)` are owed in lgt
(Divergences QED3-RG-LEAF). -/
theorem abs_integral_prod_probeWick_chamberExtensionLaw_le (p : ℕ) [NeZero p] (hpo : Odd p)
    (hp3 : 3 ≤ p) {L R : ℕ} [NeZero L] [NeZero R] (hL : 5 ≤ L) (hLR : L ≤ R) {N : ℕ} [NeZero N]
    (hN : 2 * N = R * L * p) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (μ : ℝ) {q e : ℝ} (hq : 0 < q) (he : 0 < e)
    (he3 : e ≤ 1 / 3)
    (hW3 : 6 * (8 * (L : ℝ) ^ 3) * (q ^ 2 * (L * p : ℕ)) * Real.log (1 / e) ≤ π ^ 2) (c : ℝ)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    {r : ℝ} (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η)
    (x : ProbeLattice)
    (hcell : ∀ i, r + 2 * η < z i + latticePoint η x i ∧
      2 * (z i + latticePoint η x i + r + 3 * η) ≤ η * p)
    {k : ℕ} (hk : k = 2 ∨ k = 4) {ι : Type*} [Fintype ι] (y : ι → ProbeLattice)
    (hy : Function.Injective fun a ↦ cubicProjHom (fun _ : Fin 3 ↦ R * L) (y a)) :
    |∫ u, ∏ a, (e⁻¹ ^ k * scaledHermite k (latticeVariance η β)
        (∑' σ, plaquetteSample η (probeTest η
          (translateForm (latticePoint η (fun i ↦ y a i * p) + latticePoint η x) β)) σ * u σ) -
          c) ∂chamberExtensionLaw w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q) N| ≤
      referenceWickBound (L * p) p L w ρ μ q η e c (latticePoint η x) β k ^ Fintype.card ι := by
  have hfin : ∀ a, (Function.support (plaquetteSample η (probeTest η
      (translateForm (latticePoint η (fun i ↦ y a i * p) + latticePoint η x) β)))).Finite :=
    fun a ↦ by
      have hs := translateForm_support hsupp
        (latticePoint η (fun i ↦ y a i * p) + latticePoint η x)
      refine finite_support_plaquetteSample
        (z := z + (latticePoint η (fun i ↦ y a i * p) + latticePoint η x)) (r := r + η)
        (fun μ ν y' hy' ↦ ?_) hη
      by_contra hfar
      exact hy' (probeTest_eq_zero_of_far hs hη.le μ ν (lt_of_not_ge hfar))
  have key : ∀ (n : ℕ) [NeZero n], n = R * L * p →
      |∫ F, ∏ a, (e⁻¹ ^ k * scaledHermite k (latticeVariance η β)
        (pairing (periodizedSample (fun _ ↦ n) η (probeTest η
          (translateForm (latticePoint η (fun i ↦ y a i * p) + latticePoint η x) β))) F) - c)
          ∂cubicFieldLaw n w ρ μ q| ≤
      referenceWickBound (L * p) p L w ρ μ q η e c (latticePoint η x) β k ^ Fintype.card ι := by
    rintro n _ rfl
    exact abs_integral_prod_probeWick_translate_incongruent_le p hpo hp3 hL hLR hw hρ μ hq he
      he3 hW3 c hβ hsupp hη x hcell hk y hy
  have hmeas : Measurable fun u : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ ↦
      ∏ a, (e⁻¹ ^ k * scaledHermite k (latticeVariance η β)
        (∑' σ, plaquetteSample η (probeTest η
          (translateForm (latticePoint η (fun i ↦ y a i * p) + latticePoint η x) β)) σ * u σ) -
          c) := by
    refine Finset.measurable_prod _ fun a _ ↦ ?_
    have hsum : (fun u : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ ↦ ∑' σ, plaquetteSample η
        (probeTest η (translateForm (latticePoint η (fun i ↦ y a i * p) + latticePoint η x) β))
          σ * u σ) = fun u ↦ ∑ σ ∈ (hfin a).toFinset, plaquetteSample η (probeTest η
            (translateForm (latticePoint η (fun i ↦ y a i * p) + latticePoint η x) β)) σ * u σ :=
      funext fun u ↦ tsum_eq_sum fun σ hσ ↦ by
        rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hσ
        rw [hσ, zero_mul]
    have hm : Measurable fun u : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ ↦ ∑' σ, plaquetteSample η
        (probeTest η (translateForm (latticePoint η (fun i ↦ y a i * p) + latticePoint η x) β))
          σ * u σ := by
      rw [hsum]
      exact Finset.measurable_sum _ fun σ _ ↦ measurable_const.mul (measurable_pi_apply σ)
    exact (measurable_const.mul ((continuous_scaledHermite k _).measurable.comp hm)).sub
      measurable_const
  rw [chamberExtensionLaw_eq_map_cubicFieldLaw,
    integral_map (RandomField.measurable_periodicExtension _ 2).aemeasurable
      hmeas.aestronglyMeasurable]
  simp only [tsum_plaquetteSample_mul_periodicExtension (hfin _)]
  exact key (2 * N) hN

end AbelianGauge
