/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalSmallFieldMass

/-!
# The small-field observables of the photon tower in printed units, and the gauge clause

QED3.tex 31a47c5 thm:term-density (l.14140–14163): eq:term-Borel-observable (l.14153–14158) in the
print's units, and the clause "if `A, A + dλ ∈ Dom_k`, with `λ` real, their terminal functions
agree" (l.14151–14152), at the iterated box density `towerFineDensity` (the right side of
eq:term-iterated-density; its identification with the terminal function `Y_*^x` is owed).

* `towerFineDensity_add_gradient`: `Y(A + ∇λ) = Y(A)` for every terminal field and every real `λ`
  (a coarse gradient adds a fine gradient, `exists_towerField_add_gradient_eq`, and the fine weight
  is gauge invariant, `fineWeight_add_gradient`).
* `inv_smul_mem_terminalSmall_iff`: the terminal small-field set scales with the field.
* `setIntegral_towerGood_fineWeight_eq_printedUnits`: eq:term-Borel-observable with the print's
  terminal field `A_* = c_k⁻¹ A_*^car` (`c_k = L^{k/2}` at `d = 3`, l.13852–13858), its law `m_*`,
  the threshold `p_*`, the harmonic twist `H_θ = θ/(qN')` and `c_θ = θ/(e_* ℓ_*)`, `e_* = q c_k`
  (forced by `L^{-k/2} c_θ = H_θ`, l.14039–14042), from `setIntegral_towerGood_fineWeight_eq`
  (lattice units) by the change of variables `A ↦ c_k⁻¹ A`.

## References

* QED3.tex 31a47c5 §subsec:term-photon-tower l.13832–14042, thm:term-density l.14140–14163.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]

/-- **The gauge clause of thm:term-density** (QED3.tex 31a47c5 l.14151–14152: "if `A, A + dλ ∈
Dom_k`, with `λ` real, their terminal functions agree") at the iterated box density: for every
terminal field `A` and every real `λ` on the terminal torus, `Y(A + ∇λ) = Y(A)`. Weaker than the
print, first: `Y` is the right side of eq:term-iterated-density (`towerFineDensity`); its
identification with `Y_*^x(A; 𝒞_*)` is the owed instance of eq:term-iterated-density. Stronger:
every terminal field, no domain `Dom_k`, every external `a`. -/
theorem towerFineDensity_add_gradient {n : ℕ} (hL : Odd L) (k N : ℕ) [NeZero N]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin (n + 1)) L)) (qb : Fin k → ℝ)
    (εv q M m : ℝ) (a : LatticeLink (Fin (n + 1) → ZMod (towerSize L N k)) (Fin (n + 1)) → ℂ)
    (A : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℝ)
    (φ : (Fin (n + 1) → ZMod N) → ℝ) :
    towerFineDensity L γ w ρ b k N qb εv q M m a (A + gradient (Pi.single · 1) φ) =
      towerFineDensity L γ w ρ b k N qb εv q M m a A := by
  unfold towerFineDensity
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  obtain ⟨χ, hχ⟩ := exists_towerField_add_gradient_eq hL k N A φ
    (fun i l ↦ towerFluctOfBasis (Fin (n + 1)) L b k N z ⟨i, l⟩)
  have hT : towerFieldOfBasis (Fin (n + 1)) L b k N (A + gradient (Pi.single · 1) φ) z =
      towerFieldOfBasis (Fin (n + 1)) L b k N A z + gradient (Pi.single · 1) χ := hχ
  dsimp only
  rw [hT]
  have key : (fun l ↦ (((towerFieldOfBasis (Fin (n + 1)) L b k N A z +
      gradient (Pi.single · 1) χ) l : ℝ) : ℂ)) + a =
      ((fun l ↦ ((towerFieldOfBasis (Fin (n + 1)) L b k N A z l : ℝ) : ℂ)) + a) +
        fun l ↦ ((gradient (fun ν ↦ ZMod.torusCast (towerSize L N k) (Pi.single ν 1)) χ l : ℝ) :
          ℂ) := by
    rw [show (fun ν : Fin (n + 1) ↦ ZMod.torusCast (towerSize L N k) (Pi.single ν 1)) =
        (Pi.single · 1) from funext fun ν ↦ ZMod.torusCast_single _ ν]
    funext l
    simp only [Pi.add_apply]
    push_cast
    ring
  rw [key, fineWeight_add_gradient]

/-- **The terminal small-field set scales**: for `c > 0`, `c⁻¹ A` has curvature at most `t` on
every plaquette iff `A` has curvature at most `c t`. -/
theorem inv_smul_mem_terminalSmall_iff {N : ℕ} {c : ℝ} (hc : 0 < c) (t : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    c⁻¹ • A ∈ terminalSmall (Fin 3) N t ↔ A ∈ terminalSmall (Fin 3) N (c * t) := by
  change (∀ p, |Abelian.curl (Pi.single · 1) (c⁻¹ • A) p| ≤ t) ↔
    ∀ p, |Abelian.curl (Pi.single · 1) A p| ≤ c * t
  refine forall_congr' fun p ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hc, inv_mul_le_iff₀ hc]

/-- **eq:term-Borel-observable in printed units** (QED3.tex 31a47c5 l.14153–14158, with the units
of l.13852–13858, `B^{[j]} = L^{j/2} B(L^j ·)`, and l.14039–14042, `L^{-k/2} c_θ = H_θ`): with the
terminal field of the print `A_* = c_k⁻¹ A_*^car` (`c_k = towerCurlScale = L^{k/2}` at `d = 3`,
`A_*^car = towerTerminalField` the carrier's terminal field in lattice units), its law
`m_* = (A ↦ c_k⁻¹ A)_* m_*^car`, the threshold `p_*` of `χ_* = 1[‖dA‖_∞ ≤ p_*]`, the harmonic twist
`H_θ = θ/(qN')` and `c_θ = θ/(e_* ℓ_*)` with `e_* = q c_k`, `ℓ_* = N`: for every bounded measurable
`Φ`, `ν^{θ,a}(1_𝔊 Φ(A_*)) = ∫ dm_*(A) Φ(A) χ_*(A) Y(c_k (A + c_θ))`. Weaker than the print, first:
`Y = towerFineDensity` is the right side of eq:term-iterated-density (its identification with the
terminal function `Y_*^x` is owed), read in printed units as `A ↦ Y(c_k A)`; the fine weight is the
carrier's `fineWeight` (periodic normalisation; the print's antiperiodic one is
`(D₀^tow / D₀^ap) fineWeight(· + a_ap)`, `smallFieldMass_antiperiodic_bounds`). -/
theorem setIntegral_towerGood_fineWeight_eq_printedUnits (hL : Odd L) (k N : ℕ) [NeZero N]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (qb : Fin k → ℝ) (p : ℝ)
    (Φ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ) (hΦ : Measurable Φ) {CΦ : ℝ}
    (hΦC : ∀ A, ‖Φ A‖ ≤ CΦ) (εv q M m : ℝ)
    (a : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℂ) (θ : Fin 3 → ℝ) :
    ∫ F in towerGood (Fin 3) L b k N qb (towerCurlScale L (Fin 3) k * p),
        Φ ((towerCurlScale L (Fin 3) k)⁻¹ •
          towerTerminalField (Fin 3) L k N (towerCoordOf (Fin 3) L k N F)) *
          fineWeight (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N F l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) + a)
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) =
      ∫ A in terminalSmall (Fin 3) N p,
        Φ A * towerFineDensity L γ w ρ b k N qb εv q M m a (towerCurlScale L (Fin 3) k •
          (A + fun l ↦ θ l.dir / (q * towerCurlScale L (Fin 3) k * N)))
        ∂((towerTerminalLaw (Fin 3) L k N).map fun A ↦ (towerCurlScale L (Fin 3) k)⁻¹ • A) := by
  have hc := towerCurlScale_pos (L := L) (ι := Fin 3) k
  have hN' : ((towerSize L N k : ℕ) : ℝ) = (L : ℝ) ^ k * N := by
    rw [towerSize_eq]
    push_cast
    ring
  have hB := setIntegral_towerGood_fineWeight_eq γ w ρ b hL k N qb
    (towerCurlScale L (Fin 3) k * p) (fun A _ ↦ Φ ((towerCurlScale L (Fin 3) k)⁻¹ • A))
    ((hΦ.comp (measurable_const_smul _)).comp measurable_fst) (fun A _ ↦ hΦC _) εv q M m a
    (fun μ ↦ θ μ / (q * N))
  simp only [integral_const_mul, ← towerFineDensity.eq_1] at hB
  have hS : MeasurableSet (terminalSmall (Fin 3) N p) :=
    (isClosed_terminalSmall (ι := Fin 3) N p).measurableSet
  have hmeas : Measurable fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      (towerCurlScale L (Fin 3) k)⁻¹ • A := measurable_const_smul _
  have hpre : (fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      (towerCurlScale L (Fin 3) k)⁻¹ • A) ⁻¹' terminalSmall (Fin 3) N p =
      terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p) :=
    Set.ext fun A ↦ inv_smul_mem_terminalSmall_iff hc p A
  have hg : AEStronglyMeasurable (fun A ↦ Φ A * towerFineDensity L γ w ρ b k N qb εv q M m a
      (towerCurlScale L (Fin 3) k • (A + fun l ↦ θ l.dir / (q * towerCurlScale L (Fin 3) k * N))))
      ((towerTerminalLaw (Fin 3) L k N).map fun A ↦ (towerCurlScale L (Fin 3) k)⁻¹ • A) :=
    (hΦ.mul ((continuous_towerFineDensity γ w ρ b k N qb εv q M m a).comp
      ((continuous_const_smul _).comp (continuous_id.add continuous_const))).measurable)
      |>.aestronglyMeasurable
  rw [setIntegral_map hS hg hmeas.aemeasurable, hpre]
  refine Eq.trans ?_ (hB.trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun F ↦ ?_)
    have harg : (fun l ↦ ((towerTransversePotential (Fin 3) L k N F l +
        θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) =
        fun l ↦ ((towerTransversePotential (Fin 3) L k N F l +
          ((L : ℝ) ^ k)⁻¹ * (θ l.dir / (q * N)) : ℝ) : ℂ) := by
      funext l
      congr 2
      rw [hN', inv_mul_eq_div, div_div]
      ring
    dsimp only
    rw [harg]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
    have hcc : towerCurlScale L (Fin 3) k * (towerCurlScale L (Fin 3) k)⁻¹ = 1 :=
      mul_inv_cancel₀ hc.ne'
    have harg : A + (fun l ↦ θ l.dir / (q * N)) = towerCurlScale L (Fin 3) k •
        ((towerCurlScale L (Fin 3) k)⁻¹ • A +
          fun l ↦ θ l.dir / (q * towerCurlScale L (Fin 3) k * N)) := by
      rw [smul_add, smul_inv_smul₀ hc.ne']
      congr 1
      funext l
      rw [Pi.smul_apply, smul_eq_mul]
      calc θ l.dir / (q * N) =
          towerCurlScale L (Fin 3) k * (towerCurlScale L (Fin 3) k)⁻¹ * (θ l.dir / (q * N)) := by
            rw [hcc, one_mul]
        _ = _ := by ring
    dsimp only
    rw [harg]

end AbelianGauge
