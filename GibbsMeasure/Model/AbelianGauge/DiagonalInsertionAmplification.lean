/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalNumerator

/-!
# The amplified bound of the local operator insertions

The proof of [QED3, prop:diag-two-layer-principle] (QED3.tex 31a47c5:3569–3572) reads
thm:diag-amplification (`AbelianGauge.diag_amplification`, :3315–3328) at the insertions `G_X` of
the local operators: "for a fixed support, `o_i^t(X) = μ_i^t(G_X)` is a unital linear functional
on the local operator algebra with `|o_i^t(X)| ≤ γ‖X‖`, where `γ = γ_{t,i}(k)`". The insertion
`G_X` of `X ∈ 𝔚(S, Λ)` (`IsWeylInsertion` at the heat parameter `1/4`, :3018–3021) is an even
local integrand of its cube `B♯` (`IsWeylInsertion.mem_boxObsEven`) with the coordinate bound
`‖X‖` there (prop:diag-coordinate-insertions, :3111, `IsWeylInsertion.coordinateBound`).

* `AbelianGauge.obsIsometry_inr_mem_boxObsEven`: the transport by a signed permutation `π`
  carries `𝒢^{ev}(B)` into `𝒢^{ev}(π B)`.
* `AbelianGauge.diag_amplification_weylInsertion`: `|μ_i^t(π G_X)| ≤ ‖X‖ γ_{t,i}(k)` for every
  choice of the widths of eq:diag-coarse-widths at the radius of `B♯`, eventually in `i`
  uniformly in the operator, its location, the transport `π G_X` to the time direction `π e₀`
  (any signed permutation `π`, any unitary spin intertwiner; :3213–3214) and the remaining data.
  Witness:
  `diagAmplificationWitness_weyl` (DiagonalAmplificationWitness), at the electric heat operator
  `e^{-|E_S|²}` of one link.

The bound `|o_i^t(X)| ≤ γ‖X‖` is the hypothesis of the near-Hermitian estimate
eq:diag-near-hermitian (:3573–3586); that estimate, with the unitality and the linearity of
`X ↦ μ_i^t(G_X)` it uses, is `diag_near_hermitian` (DiagonalNearHermitian: `G_X` is
`weylInsertion`, the insertion of the continuous kernel of `X`). The exponential moments
eq:diag-tilted-domination (:3383–3401) are `diag_tilted_domination` (DiagonalTiltedDomination:
thm:diag-amplification at the coordinate bound `e^{‖β‖²/2}` of `e^{⟨β, F⟩}`, from Gaussian
domination of the coordinate tori); their coordinate tail, tightness on `Ω` and
eq:diag-limit-domination (:3402–3414) are `diag_tilted_tail`, `diag_tilted_tight`,
`diag_tilted_weakLimit` and `diag_limit_domination` there. Owed: the normal form
eq:diag-polynomial-normal-form behind the a priori bound eq:diag-polynomial-apriori with `k_P`
(:3755–3772; the reduction is in DiagonalPolynomialApriori).

## References

* [QED3] `QED3/QED3.tex` (31a47c5), §subsec:diag-amplification (thm:diag-amplification), the
  proof of prop:diag-two-layer-principle.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge RandomField

namespace AbelianGauge

/-- **The transport by a signed permutation keeps an even local integrand of a box** `B` in
`𝒢^{ev}(π B)` (`obsIsometry_mem_boxObsEven` at `g = π`, written with the linear action of `π`). -/
theorem obsIsometry_inr_mem_boxObsEven {n : ℕ} {s : Type*} [Fintype s]
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}
    {y : Fin (n + 1) → ℝ} {R : ℝ} {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ boxObsEven s r y R)
    (π : SignedPerm (Fin (n + 1))) (S S' : Matrix s s ℂ) :
    obsIsometry (SemidirectProduct.inr π) S S' G ∈ boxObsEven s r (π • y) R := by
  have h := obsIsometry_mem_boxObsEven hG (SemidirectProduct.inr π) S S'
  rwa [AffineSignedPerm.inr_smul] at h

open Classical in
/-- **The amplified bound of the local operator insertions** (QED3.tex 31a47c5:3569–3572, proof of
prop:diag-two-layer-principle: "for a fixed support, `o_i^t(X) = μ_i^t(G_X)` is a unital linear
functional on the local operator algebra with `|o_i^t(X)| ≤ γ‖X‖`, where `γ = γ_{t,i}(k)`"):
`diag_amplification` at the insertions `G_X` of the local operators `X ∈ 𝔚(S, Λ)` of a fixed
support type `(J, S)`, with the cube `B♯ = cube z R` (`IsWeylInsertion` at the heat parameter
`1/4`: `‖X‖ = C`). With the standing data of `diag_amplification` (`nᵢ`, `h`, the radius `R`), for
every choice `h''`, `k` of eq:diag-coarse-widths at `R` there is a threshold, quantified before
the offsets `A`, the tilt `O`, the charge `q` (`r q = 2π`, :560), the weights `w > 0`, `|ρ| < 1`,
the mass `M`, the location `z`, the insertion, `t ≥ 0` and the presentation, after which
`|μ_i^t(G_X)| ≤ ‖X‖ γ_{t,i}(k)`. The same bound holds for the insertion `π G_X` of time
direction `π e₀` (:3213–3214, "for insertions in another time direction use an
orientation-preserving coordinate permutation"): its transport by every signed permutation `π`
with every unitary spin intertwiner `U` (`obsIsometry`, an even local integrand of `π B♯` with
the coordinate bound `‖X‖` there, `IsWeylInsertion.coordinateBound_obsIsometry`); `π = 1`,
`U = 1` is `G_X` itself. The instance arguments are those of `diag_amplification`; the order of
the cover generators of `ℤ³` it also takes is built in the proof (the bound does not mention
it). -/
theorem diag_amplification_weylInsertion {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) (R : ℝ) (J S : Type) [Fintype J]
    [Fintype S] [DecidableEq S] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] [Nonempty J] :
    ∀ h'' k : ℕ, h ∣ h'' → 2 * R + 6 * h ≤ h'' → 16 * h'' ≤ k * h → h'' ∣ k * h →
      (∀ᶠ i in Filter.atTop, 4 * h'' ∣ n i) → (∀ᶠ i in Filter.atTop, 2 * (k * h) ∣ n i) →
      ∀ᶠ i in Filter.atTop, ∀ k' : ℕ, n i = 2 * k' → ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) →
      Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ q : ℝ, 0 < q → ∀ r : ℝ, r * q = 2 * Real.pi → ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) →
      ∀ ρ : ℝ, |ρ| < 1 → ∀ M : ℝ,
      ∀ [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
        [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
        [Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])]
        (z : Fin 3 → ℝ) (G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
          ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) (C : ℝ),
        IsWeylInsertion J S q w ρ (1 / 4) C z R G →
        ∀ (π : SignedPerm (Fin 3)) (U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), U * Uᴴ = 1 →
        (∀ v, U * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * Uᴴ =
          spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (π • v)) →
        ∀ t : ℝ, 0 ≤ t →
        ∀ (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) (Fin 3) 1 → Circle) (bD : (Fin 3 → ℤ) → Circle),
        (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1)) →
        (∀ y, bD (y + (k' : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • Pi.single 2 1) = -bD y) →
        ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                      (obsIsometry (SemidirectProduct.inr π) U Uᴴ G) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1)‖ ≤
          C * Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
            (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 * (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
              cubicPressure pauli w ρ M r ![n i, n i, n i])) := by
  intro h'' k hdiv hL h16 hdvd h4'' h2k
  filter_upwards [(diag_amplification hn h8 h𝒟 hh heven h4 R).2.2 h'' k hdiv hL h16 hdvd h4''
    h2k] with i hi
  intro k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ hρ M _ _ _ z G C hG
    π U hUU hU t ht τ bD hτ hbD
  have hr : 0 < r := by
    have h2π : 0 < r * q := by rw [hrq]; positivity
    exact pos_of_mul_pos_left h2π hq.le
  let _ : LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
      (@Encodable.encode_injective _ (Encodable.ofCountable _))
  exact hi k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ hρ M (π • z)
    (obsIsometry (SemidirectProduct.inr π) U Uᴴ G) C
    (obsIsometry_inr_mem_boxObsEven (hG.mem_boxObsEven hq hrq (by norm_num)) π U Uᴴ)
    (hG.coordinateBound_obsIsometry hq hr hrq (hw 0).le (hw 3).le hρ.le M π hUU hU) t ht τ bD hτ
    hbD

end AbelianGauge
