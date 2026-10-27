/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerComplement
public import GibbsMeasure.Model.AbelianGauge.ZeroFluxGaussianDomination

/-!
# The photon tower complement under the zero-flux law

The zero-flux curvature law `μ̄` of the chamber law (`zeroFluxLaw`, mapped by the field strength)
lives on the cubical plaquette fields of the torus `(ℤ/M)^{n+1}`; the photon tower lives on the
lattice plaquettes. The relabelling `plaquetteRelabel` (a linear isometry of the Euclidean
spaces) carries the exact curvatures of the cochain complex onto those of the curl
(`map_exactCurvatures_plaquetteRelabel`), so Gaussian domination of `μ̄` on the exact curvatures
([TP1] `eq:interacting-zero-flux-Gaussian`, `lintegral_exp_pairing_map_zeroFluxLaw_le`) holds for
the relabelled law (`lintegral_exp_inner_map_zeroFluxLaw_le`), and the large-field complement of
the photon tower follows (`zeroFlux_tower_complement_le`, [TP1] Proposition 3.2,
`μ̄(𝔊ᶜ) ≤ ε₃`, in lattice units); at the [TP1] thresholds it is
`μ̄(𝔊ᶜ) ≤ 2 d N^d e^{-v^{p₀}/2} + 2 #P e^{-s²/2}`, that is `6 ℓ_*³ (e^{-p_{0,*}/2} + e^{-s²/2})` at
`d = 3` (`zeroFlux_tower_complement_le_threshold`).

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), Proposition 2.1 and Proposition 3.2 `prop:term-complement`.
-/

@[expose] public section

noncomputable section

open MeasureTheory LatticeGauge LatticeGauge.Abelian CubicalCochain
open scoped RealInnerProductSpace

namespace AbelianGauge

variable {n : ℕ}

variable (n) in
/-- **The plaquette relabelling** from the cubical plaquettes to the lattice plaquettes of
`(ℤ/M)^{n+1}`, a linear isometry of the Euclidean spaces of plaquette fields. -/
def plaquetteRelabel (M : ℕ) [NeZero M] :
    EuclideanSpace ℝ (CubicalCell (Fin (n + 1) → ZMod M) (Fin (n + 1)) 2) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (LatticePlaquette (Fin (n + 1) → ZMod M) (Fin (n + 1))) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ LatticePlaquette.equivCubicalCell.symm

theorem plaquetteRelabel_apply {M : ℕ} [NeZero M]
    (F : EuclideanSpace ℝ (CubicalCell (Fin (n + 1) → ZMod M) (Fin (n + 1)) 2))
    (p : LatticePlaquette (Fin (n + 1) → ZMod M) (Fin (n + 1))) :
    plaquetteRelabel n M F p = F (LatticePlaquette.equivCubicalCell p) := by
  simp [plaquetteRelabel, Equiv.piCongrLeft']

theorem plaquetteRelabel_symm_apply {M : ℕ} [NeZero M]
    (G : EuclideanSpace ℝ (LatticePlaquette (Fin (n + 1) → ZMod M) (Fin (n + 1))))
    (σ : CubicalCell (Fin (n + 1) → ZMod M) (Fin (n + 1)) 2) :
    (plaquetteRelabel n M).symm G σ = G (LatticePlaquette.equivCubicalCell.symm σ) := by
  simp [plaquetteRelabel, Equiv.piCongrLeft']

/-- **The relabelling carries the exact curvatures onto the exact curvatures.** -/
theorem map_exactCurvatures_plaquetteRelabel (M : ℕ) [NeZero M] :
    (exactCurvatures (fun _ : Fin (n + 1) ↦ M)).map
        (plaquetteRelabel n M).toLinearEquiv.toLinearMap =
      exactCurvatureSpace (Fin (n + 1)) M := by
  ext G
  constructor
  · rintro ⟨_, ⟨_, ⟨A, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨A ∘ LatticeLink.equivCubicalCell, rfl⟩, ?_⟩
    ext p
    change curl (Pi.single · 1) (A ∘ LatticeLink.equivCubicalCell) p =
      plaquetteRelabel n M (WithLp.toLp 2 _) p
    rw [plaquetteRelabel_apply, curl_apply_eq_coboundary]
    simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  · rintro ⟨_, ⟨A, rfl⟩, rfl⟩
    refine ⟨WithLp.toLp 2 (CubicalCochain.coboundary
      (fun i ↦ (Pi.single i 1 : Fin (n + 1) → ZMod M)) 1
        (A ∘ LatticeLink.equivCubicalCell.symm)), ⟨_, ⟨_, rfl⟩, rfl⟩, ?_⟩
    ext p
    change plaquetteRelabel n M (WithLp.toLp 2 _) p = curl (Pi.single · 1) A p
    rw [plaquetteRelabel_apply, curl_apply_eq_coboundary]

/-- The relabelled pairing is the cochain pairing with the relabelled field. -/
theorem inner_plaquetteRelabel_eq_pairing {M : ℕ} [NeZero M]
    (G : EuclideanSpace ℝ (LatticePlaquette (Fin (n + 1) → ZMod M) (Fin (n + 1))))
    (F : CubicalCell (Fin (n + 1) → ZMod M) (Fin (n + 1)) 2 → ℝ) :
    ⟪G, plaquetteRelabel n M (WithLp.toLp 2 F)⟫ =
      RandomField.pairing (Finsupp.equivFunOnFinite.symm ((plaquetteRelabel n M).symm G).ofLp)
        F := by
  rw [← (plaquetteRelabel n M).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, RandomField.pairing_apply, star_trivial]
  rw [Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ by
    simp only [Finsupp.mem_support_iff, not_not] at hσ
    rw [hσ, zero_mul]]
  simp only [dotProduct, Finsupp.coe_equivFunOnFinite_symm, mul_comm]

variable {m : ℕ} [NeZero m] {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}

/-- **Gaussian domination of the relabelled zero-flux law on the exact curvatures**
([TP1] `eq:interacting-zero-flux-Gaussian`). -/
theorem lintegral_exp_inner_map_zeroFluxLaw_le
    {σ : Fin (n + 1) → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| < 1) (Mch : ℝ) (hr : 0 < r) {l : List (Fin (n + 1))} (hl : l.Nodup)
    (hk : n + 1 < 2 + l.length) (hm : ∀ μ ∈ l, 2 ≤ m)
    (G : EuclideanSpace ℝ (LatticePlaquette (Fin (n + 1) → ZMod m) (Fin (n + 1)))) :
    ∫⁻ F, ENNReal.ofReal (Real.exp ⟪G, F⟫)
        ∂(((zeroFluxLaw (m := fun _ ↦ m) σ w ρ Mch r).map
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ ↦ m) (Pi.single ν 1)) r 1)).map
            fun F ↦ plaquetteRelabel n m (WithLp.toLp 2 F)) ≤
      ENNReal.ofReal (Real.exp
        (‖(exactCurvatureSpace (Fin (n + 1)) m).starProjection G‖ ^ 2 / 2)) := by
  have hmeas : Measurable fun F : CubicalCell (Fin (n + 1) → ZMod m) (Fin (n + 1)) 2 → ℝ ↦
      plaquetteRelabel n m (WithLp.toLp 2 F) :=
    ((plaquetteRelabel n m).continuous.comp (PiLp.continuous_toLp 2 _)).measurable
  have hf : Measurable fun F : EuclideanSpace ℝ
      (LatticePlaquette (Fin (n + 1) → ZMod m) (Fin (n + 1))) ↦
      ENNReal.ofReal (Real.exp ⟪G, F⟫) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (continuous_const.inner continuous_id).measurable)
  rw [lintegral_map hf hmeas]
  simp only [inner_plaquetteRelabel_eq_pairing]
  refine (lintegral_exp_pairing_map_zeroFluxLaw_le (m := fun _ ↦ m) hσ hσσ hw hw0 hwl hρ Mch hr
    hl hk hm _).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq ?_)))
  rw [← map_exactCurvatures_plaquetteRelabel m, Submodule.starProjection_map_apply,
    LinearIsometryEquiv.norm_map]
  simp only [Finsupp.coe_equivFunOnFinite_symm, WithLp.toLp_ofLp]
  ring

/-- **The large-field complement of the photon tower under the zero-flux law** ([TP1]
Proposition 3.2, `μ̄(𝔊ᶜ) ≤ ε₃`, in lattice units): on the fine torus `(ℤ/L^k N)^{n+1}`, the
zero-flux curvature law gives the event that a fluctuation coordinate of level `i` exceeds `qᵢ`
or a plaquette of the terminal field has curvature above `t` the probability at most
`∑_{i, l} 2 e^{-qᵢ²/2} + 2 #P e^{-t²/(2 c_k²)}`. -/
theorem zeroFlux_tower_complement_le {L : ℕ} [NeZero L] (hL : Odd L) (k N : ℕ) [NeZero N]
    {σ : Fin (n + 1) → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| < 1) (Mch : ℝ) (hr : 0 < r) {l : List (Fin (n + 1))} (hl : l.Nodup)
    (hk : n + 1 < 2 + l.length) (hm : ∀ μ ∈ l, 2 ≤ torusSize L N k)
    (q : Fin k → ℝ) (hq : ∀ i, 0 ≤ q i) {t : ℝ} (ht : 0 ≤ t) :
    ((zeroFluxLaw (m := fun _ ↦ torusSize L N k) σ w ρ Mch r).map
        (fieldStrength (fun ν ↦ cubicProjHom (fun _ ↦ torusSize L N k) (Pi.single ν 1)) r 1))
      {F | (∃ (i : Fin k) (l : LatticeLink (Fin (n + 1) → ZMod (torusSize L N (i + 1)))
            (Fin (n + 1))), q i < |(towerCoordOf (Fin (n + 1)) L k N
              (plaquetteRelabel n _ (WithLp.toLp 2 F))) (.inr ⟨i, l⟩)|) ∨
          ∃ p, t < |curl (Pi.single · 1) (towerTerminalField (Fin (n + 1)) L k N
            (towerCoordOf (Fin (n + 1)) L k N (plaquetteRelabel n _ (WithLp.toLp 2 F)))) p|} ≤
      ∑ i : Fin k, ∑ _l : LatticeLink (Fin (n + 1) → ZMod (torusSize L N (i + 1))) (Fin (n + 1)),
          ENNReal.ofReal (2 * Real.exp (-q i ^ 2 / 2)) +
        Fintype.card (LatticePlaquette (Fin (n + 1) → ZMod N) (Fin (n + 1))) *
          ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * towerCurlScale L (Fin (n + 1)) k ^ 2))) := by
  have hmeas : Measurable fun F : CubicalCell (Fin (n + 1) → ZMod (torusSize L N k))
      (Fin (n + 1)) 2 → ℝ ↦ plaquetteRelabel n (torusSize L N k) (WithLp.toLp 2 F) :=
    ((plaquetteRelabel n _).continuous.comp (PiLp.continuous_toLp 2 _)).measurable
  set S := {G : EuclideanSpace ℝ (LatticePlaquette (Fin (n + 1) → ZMod (torusSize L N k))
      (Fin (n + 1))) | (∃ (i : Fin k) (l : LatticeLink (Fin (n + 1) → ZMod (torusSize L N (i + 1)))
        (Fin (n + 1))), q i < |(towerCoordOf (Fin (n + 1)) L k N G) (.inr ⟨i, l⟩)|) ∨
      ∃ p, t < |curl (Pi.single · 1) (towerTerminalField (Fin (n + 1)) L k N
        (towerCoordOf (Fin (n + 1)) L k N G)) p|}
  exact (Measure.le_map_apply hmeas.aemeasurable S).trans
    (tower_complement_le_of_lintegral_exp_le k N hL
      (lintegral_exp_inner_map_zeroFluxLaw_le hσ hσσ hw hw0 hwl hρ Mch hr hl hk hm) q hq ht)

/-- At `d = 3` the torus `(ℤ/M)³` has `3 M³` plaquettes. -/
theorem card_latticePlaquette_fin_three (M : ℕ) [NeZero M] :
    Fintype.card (LatticePlaquette (Fin 3 → ZMod M) (Fin 3)) = 3 * M ^ 3 := by
  rw [Fintype.card_congr LatticePlaquette.equivProd, Fintype.card_prod, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, mul_comm]
  rfl

/-- **The large-field complement at the [TP1] thresholds** ([TP1] Proposition 3.2,
`μ̄(𝔊ᶜ) ≤ ε₃`): with the threshold `qᵢ = (v + (i + 1) log L / 2)^{p₀}` for the fluctuation
coordinates of level `i` and `c_k s` for the terminal curvature (`s` in [TP1] units), `v ≥ 1`,
`p₀ v^{p₀-1} ≥ 28`, `L ≥ 2` and `d = n + 1 ≤ 6`, the zero-flux curvature law gives
`μ̄(𝔊ᶜ) ≤ 2 d N^d e^{-v^{p₀}/2} + 2 #P e^{-s²/2}`. At `d = 3`, `#P = 3 N³`
(`card_latticePlaquette_fin_three`), so the bound is `6 ℓ_*³ (e^{-p_{0,*}/2} + e^{-s²/2})` with
`ℓ_* = N`, `p_{0,*} = v^{p₀}`. -/
theorem zeroFlux_tower_complement_le_threshold {L : ℕ} [NeZero L] (hL : Odd L) (hL2 : 2 ≤ L)
    (hn : n + 1 ≤ 6) (k N : ℕ) [NeZero N]
    {σ : Fin (n + 1) → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| < 1) (Mch : ℝ) (hr : 0 < r) {l : List (Fin (n + 1))} (hl : l.Nodup)
    (hk : n + 1 < 2 + l.length) (hm : ∀ μ ∈ l, 2 ≤ torusSize L N k)
    {v : ℝ} (hv : 1 ≤ v) {p₀ : ℕ} (h28 : 28 ≤ p₀ * v ^ (p₀ - 1))
    {s' : ℝ} (hs' : 0 ≤ s') :
    ((zeroFluxLaw (m := fun _ ↦ torusSize L N k) σ w ρ Mch r).map
        (fieldStrength (fun ν ↦ cubicProjHom (fun _ ↦ torusSize L N k) (Pi.single ν 1)) r 1))
      {F | (∃ (i : Fin k) (l : LatticeLink (Fin (n + 1) → ZMod (torusSize L N (i + 1)))
            (Fin (n + 1))), (v + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀ <
              |(towerCoordOf (Fin (n + 1)) L k N
                (plaquetteRelabel n _ (WithLp.toLp 2 F))) (.inr ⟨i, l⟩)|) ∨
          ∃ p, towerCurlScale L (Fin (n + 1)) k * s' <
            |curl (Pi.single · 1) (towerTerminalField (Fin (n + 1)) L k N
              (towerCoordOf (Fin (n + 1)) L k N (plaquetteRelabel n _ (WithLp.toLp 2 F)))) p|} ≤
      ENNReal.ofReal (2 * (n + 1) * N ^ (n + 1) * Real.exp (-v ^ p₀ / 2)) +
        Fintype.card (LatticePlaquette (Fin (n + 1) → ZMod N) (Fin (n + 1))) *
          ENNReal.ofReal (2 * Real.exp (-s' ^ 2 / 2)) := by
  have hc := towerCurlScale_pos (L := L) (ι := Fin (n + 1)) k
  have hq : ∀ i : Fin k, 0 ≤ (v + ((i : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀ := fun i ↦ by
    have : (0 : ℝ) ≤ Real.log L := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    positivity
  refine (zeroFlux_tower_complement_le hL k N hσ hσσ hw hw0 hwl hρ Mch hr hl hk hm _ hq
    (mul_nonneg hc.le hs')).trans (add_le_add ?_ (le_of_eq ?_))
  · have h := sum_card_mul_exp_towerThreshold_le (ι := Fin (n + 1)) hL2
      (by rw [Fintype.card_fin]; exact hn) k N hv h28
    rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  · congr 3
    field_simp

end AbelianGauge
