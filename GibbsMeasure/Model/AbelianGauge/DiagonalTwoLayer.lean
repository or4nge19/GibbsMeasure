/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalNearHermitian
public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylKernel.TwoLayer

/-!
# The two-layer principle: the finite-volume error and the limit

QED3.tex 31a47c5:3588–3600 (proof of prop:diag-two-layer-principle): "Apply
eq:diag-near-hermitian to `X_{Y,ε}` and use eq:diag-two-layer-approximation for `Y` and its
reflection. The amplification theorem controls the two errors and gives
`|μ_i^t(Θ_cY) - \overline{μ_i^t(Y)}| ≤ 4√(γ² - 1)‖X_{Y,ε}‖ + 2 · 2^{|S|/2} γ ξ_Y(ε)`."

Every functional statement here is made for the insertions of every time direction `π e₀`: the
transports `π G` of the first-coordinate insertions by a signed permutation `π` with a unitary
spin intertwiner `U` (`obsIsometry`; QED3.tex 31a47c5:3213–3214, :3554–3555, "coordinate
permutations give the same assertions at every coordinate link plane"); `π = 1`, `U = 1` is the
first-coordinate statement.

* `AbelianGauge.diag_amplification_weylInsertion_primed`: thm:diag-amplification at the primed
  insertions `G'_X` (heat parameter `1/8`) with the primed coordinate bound `2^{|S|/2}‖X‖`
  (prop:diag-coordinate-insertions, :3111–3112): `|μ_i^t(G'_X)| ≤ 2^{|S|/2}‖X‖ γ_{t,i}(k)`.
* `AbelianGauge.chamberFunctional_add_of_mem_boxObsEven`: the tilted functional is additive on the
  even local integrands of a box embedded in the torus.
* `Complex.norm_add_sub_conj_add_le`, `AbelianGauge.norm_twoLayerInsertion_sub_conj_le`: the
  combination of the near-Hermitian estimate with the two primed error bounds.
* `AbelianGauge.diag_two_layer_finite_error_weylInsertion`: **reduction of
  eq:diag-two-layer-finite-error to eq:diag-two-layer-approximation** (NOT the source statement):
  at `D_i`, for all `X, Z ∈ 𝔚(S, Λ)`,
  `|μ_i^t(G_{X^*} + G'_{Z^*}) - \overline{μ_i^t(G_X + G'_Z)}| ≤ 4√(γ² - 1)‖X‖ + 2 · 2^{|S|/2} γ‖Z‖`.
  At `X = X_{Y,ε}`, `Z = X'_Y - P_ε X'_Y P_ε` (`ξ_Y(ε) = ‖Z‖`) this is the printed display once
  `Y = G_X + G'_Z` (eq:diag-two-layer-approximation, :3517–3523) and `Θ_cY = G_{X^*} + G'_{Z^*}`
  (its reflection, :3544–3555). Witness: `diagTwoLayerFiniteErrorWitness`
  (DiagonalAmplificationWitness).
* `AbelianGauge.weylInsertion_eq_sum`, `weylInsertion_twoLayerOp_self` (eq:diag-two-layer-kernel,
  `G[k^0] = G'_{X'}`), `weylInsertion_twoLayerOp_eq` (`G_{X_{1/4-ε}} = G'_{P_ε X' P_ε}`),
  `weylInsertion_twoLayerOp_eq_add`, `obsReflect_weylInsertion` (`Θ_c G_X = G_{X^*}`),
  `twoLayerOp_mem_localWeylAlgebra`, `twoLayerOp_sub_heat_mem_localWeylAlgebra`,
  `coverLatticeInsKernel_twoLayer_eq_add`, `obsReflect_coverLatticeInsKernel_twoLayer`:
  eq:diag-two-layer-approximation and its reflection at `Y = G[k^0]`, for the two-layer
  operators `X'_Y = X_{1/8}`, `X_{Y,ε} = X_{1/4-ε}` of `Lp.twoLayerOp` (WeylKernel.TwoLayer)
  and a finite Fock matrix `Υ` of grade `δ₀ + δ₁`.
* `AbelianGauge.diag_two_layer_finite_error_kernel`: **reduction of
  eq:diag-two-layer-finite-error to eq:diag-two-layer-matrix and
  eq:diag-two-layer-is-insertion**: the printed display at `Y = G[k^0]`.
* `AbelianGauge.exists_pos_twoLayer_epsilon`, `exists_pos_twoLayer_gamma`,
  `exists_pos_eventually_twoLayer_exponent_le`: the choices of `ε`, of the amplification factor
  and of the tilt threshold.
* `AbelianGauge.diag_two_layer_principle_kernel`: **reduction of prop:diag-two-layer-principle
  to eq:diag-two-layer-matrix and eq:diag-two-layer-is-insertion** at `Y = G[k^0]` and the time
  link plane: for every `η > 0` there is `t₁ > 0` with `|μ_i^t(Θ_cY) - \overline{μ_i^t(Y)}| ≤ η`
  for large `i`, uniformly in `t ∈ [0, t₁)` and the presentation.
* `AbelianGauge.norm_sum_smul_sub_conj_le`, `diag_two_layer_principle_kernel_sum`: the finite
  sums (:3607–3608): the same limit for every finite linear combination `∑_a b_a G[k^0_a]` at one
  placement. `Y = G[k_Y^0]` for the monomials of `Y ∈ 𝒫₁(c)` is `diag_two_layer_is_insertion`
  (DiagonalTwoLayerMatrix); the source statement is `diag_two_layer_principle`
  (DiagonalTwoLayerPolynomial).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge RandomField
open scoped ComplexConjugate

/-- `|(a₁ + b₁) - \overline{(a₂ + b₂)}| ≤ |a₁ - \overline{a₂}| + |b₁| + |b₂|`. -/
theorem Complex.norm_add_sub_conj_add_le (a₁ b₁ a₂ b₂ : ℂ) :
    ‖a₁ + b₁ - conj (a₂ + b₂)‖ ≤ ‖a₁ - conj a₂‖ + ‖b₁‖ + ‖b₂‖ := by
  have h : a₁ + b₁ - conj (a₂ + b₂) = (a₁ - conj a₂) + (b₁ - conj b₂) := by
    rw [map_add]
    ring
  rw [h, add_assoc]
  refine (norm_add_le _ _).trans ((add_le_add_iff_left _).2 ((norm_sub_le _ _).trans_eq ?_))
  rw [Complex.norm_conj]

namespace AbelianGauge

open Classical in
/-- **The amplified bound of the primed local operator insertions** (QED3.tex 31a47c5:3588–3591,
"the amplification theorem controls the two errors"): `diag_amplification` at the insertions
`G'_X = G[k_X^{(1/8)}]` (`IsWeylInsertion` at the heat parameter `1/8`) of the local operators
`X ∈ 𝔚(S, Λ)` of a fixed support type `(J, S)`, with the cube `B♯ = cube z R` and the primed
coordinate bound `2^{|S|/2}‖X‖` there (prop:diag-coordinate-insertions, :3111–3112,
`IsWeylInsertion.coordinateBound_primed`): with the data, the binder order and the threshold of
`diag_amplification_weylInsertion`, `|μ_i^t(G'_X)| ≤ 2^{|S|/2}‖X‖ γ_{t,i}(k)`. -/
theorem diag_amplification_weylInsertion_primed {n : ℕ → ℕ}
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
        IsWeylInsertion J S q w ρ (1 / 8) C z R G →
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
          (2 : ℝ) ^ ((Fintype.card S : ℝ) / 2) * C *
            Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
              (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 *
                (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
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
    (obsIsometry (SemidirectProduct.inr π) U Uᴴ G) ((2 : ℝ) ^ ((Fintype.card S : ℝ) / 2) * C)
    (obsIsometry_inr_mem_boxObsEven (hG.mem_boxObsEven hq hrq (by norm_num)) π U Uᴴ)
    (hG.coordinateBound_primed_obsIsometry hq hr hrq (hw 0).le (hw 3).le hρ.le M π hUU hU) t ht τ
    bD hτ hbD

section Functional

variable {J S : Type*} [Fintype J] [Fintype S] [DecidableEq S]
  [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] [Nonempty J]
  {T : Type*} [AddCommGroup T] [DecidableEq T] [Fintype T]
  [LinearOrder ((T × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  (p : (Fin 3 → ℤ) →+ T) (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
  (w : Fin 4 → ℝ) (ρ M : ℝ) (τ : CubicalCell T (Fin 3) 1 → Circle) (q : ℝ) {r : ℝ}
  (b : (Fin 3 → ℤ) → Circle) (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
  (L : S → (Fin 2 → ℤ) × Fin 2) (Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)
  (π : SignedPerm (Fin 3)) (U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)

omit [Fintype J] [Fintype S] [DecidableEq S] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))]
  [Nonempty J] in
/-- **The tilted functional is additive on the even local integrands of an embedded box**
(`chamberFunctional_add`, `integrable_berezin_smul_coverTwist_liftRead`), for a bounded
measurable bosonic factor `Φ`. -/
theorem chamberFunctional_add_of_mem_boxObsEven (hr : 0 < r) {y : Fin 3 → ℝ} {R : ℝ}
    {G₁ G₂ : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (h₁ : G₁ ∈ boxObsEven (Fin 2 ⊕ Fin 2) r y R) (h₂ : G₂ ∈ boxObsEven (Fin 2 ⊕ Fin 2) r y R)
    (hE : Embeds p.ker (cube y R)) (hΦ : Measurable Φ) {K : ℝ} (hK : ∀ c, ‖Φ c‖ ≤ K) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b (liftRead p (G₁ + G₂) c)) =
      chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b (liftRead p G₁ c)) +
      chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b (liftRead p G₂ c)) := by
  have hsplit : (fun c ↦ Φ c • coverTwist p b (liftRead p (G₁ + G₂) c)) =
      (fun c ↦ Φ c • coverTwist p b (liftRead p G₁ c)) +
        (fun c ↦ Φ c • coverTwist p b (liftRead p G₂ c)) := funext fun c ↦ by
    simp only [liftRead, Pi.add_apply, map_add, smul_add]
  rw [hsplit]
  exact chamberFunctional_add p γ w ρ M τ r
    (integrable_berezin_smul_coverTwist_liftRead p γ w ρ M τ hr b h₁ hE hΦ hK)
    (integrable_berezin_smul_coverTwist_liftRead p γ w ρ M τ hr b h₂ hE hΦ hK)

/-- **The two-layer error from the near-Hermitian estimate and the primed bounds**: for
`Y, Z ∈ 𝔚(S, Λ)` at the source crossing placement, `B♯` embedded in the torus, a bounded
measurable bosonic factor `Φ` and `o(G) = Z[Φ G] / Z[Φ]`: if
`|o(G_{Y^*}) - \overline{o(G_Y)}| ≤ a` and `|o(G'_{Z^*})|, |o(G'_Z)| ≤ e` (`G` at the heat
parameter `1/4`, `G'` at `1/8`), then
`|o(G_{Y^*} + G'_{Z^*}) - \overline{o(G_Y + G'_Z)}| ≤ a + 2e`
(`chamberFunctional_add_of_mem_boxObsEven`, `Complex.norm_add_sub_conj_add_le`). -/
theorem norm_twoLayerInsertion_sub_conj_le (hq : 0 < q) (hr : 0 < r)
    (hrq : r * q = 2 * Real.pi) (hl : ∀ j, (rJ j).left 0 = 1) (hr' : ∀ j, (rJ j).right⁻¹ 0 = 0)
    (hL : Function.Injective L) (hJ : Function.Injective fun j ↦ (yJ j, rJ j))
    (hΛ : ∀ σ, (∃ j, yJ j = (L σ).1) ∧ ∃ j, yJ j = (L σ).1 + Pi.single (L σ).2 1)
    (hE : Embeds p.ker (cube (π • insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ)))
    (hΦ : Measurable Φ) {K : ℝ} (hK : ∀ c, ‖Φ c‖ ≤ K)
    {Y Z : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hY : Y ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge
      (fun σ ↦ linkEquiv (L σ)))
    (hZ : Z ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge
      (fun σ ↦ linkEquiv (L σ))) {a e : ℝ}
    (ha : ‖chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
          (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) (star Y))) c)) /
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • 1) -
      conj (chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
          (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) Y)) c)) /
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • 1))‖ ≤ a)
    (he₁ : ‖chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
          (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                (weylInsertion w ρ q t₀ yJ rJ L (1 / 8) (star Z))) c)) /
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • 1)‖ ≤ e)
    (he₂ : ‖chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
          (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                (weylInsertion w ρ q t₀ yJ rJ L (1 / 8) Z)) c)) /
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • 1)‖ ≤ e) :
    ‖chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
          (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) (star Y) +
            weylInsertion w ρ q t₀ yJ rJ L (1 / 8) (star Z))) c)) /
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • 1) -
      conj (chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
          (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) Y +
            weylInsertion w ρ q t₀ yJ rJ L (1 / 8) Z)) c)) /
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • 1))‖ ≤ a + 2 * e := by
  have hm : ∀ {s : ℝ}, 0 < s → ∀ {V : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
      2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}, V ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge
      (fun σ ↦ linkEquiv (L σ)) → obsIsometry (SemidirectProduct.inr π) U Uᴴ
        (weylInsertion w ρ q t₀ yJ rJ L s V) ∈ boxObsEven (Fin 2 ⊕ Fin 2) r
          (π • insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ) := fun hs _ hV ↦
    obsIsometry_inr_mem_boxObsEven ((isWeylInsertion_weylInsertion w ρ t₀ yJ rJ hl hr' hL hJ hΛ hs
      hV).mem_boxObsEven hq hrq hs) π U Uᴴ
  have hs₁ := map_add (obsIsometry (SemidirectProduct.inr π) U Uᴴ)
    (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) (star Y))
    (weylInsertion w ρ q t₀ yJ rJ L (1 / 8) (star Z))
  have hs₂ := map_add (obsIsometry (SemidirectProduct.inr π) U Uᴴ)
    (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) Y) (weylInsertion w ρ q t₀ yJ rJ L (1 / 8) Z)
  rw [hs₁, hs₂, chamberFunctional_add_of_mem_boxObsEven p γ w ρ M τ b Φ hr
      (hm (by norm_num) (star_mem hY)) (hm (by norm_num) (star_mem hZ)) hE hΦ hK,
    chamberFunctional_add_of_mem_boxObsEven p γ w ρ M τ b Φ hr (hm (by norm_num) hY)
      (hm (by norm_num) hZ) hE hΦ hK, add_div, add_div]
  refine (Complex.norm_add_sub_conj_add_le _ _ _ _).trans ?_
  linarith

omit [Fintype J] [Fintype S] [DecidableEq S] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))]
  [Nonempty J] in
/-- **Finite sums in the two-layer principle** (QED3.tex 31a47c5:3607–3608, "Finite sums … give
the stated result"): for a semilinear `Θ`, finitely many `G_a` with `G_a, Θ G_a ∈ 𝒢^{ev}(B)`, `B`
embedded in the torus, a bounded measurable bosonic factor `Φ` and `o(G) = Z[Φ G] / Z[Φ]`: if
`|o(Θ G_a) - \overline{o(G_a)}| ≤ e` for every `a`, then
`|o(Θ ∑_a b_a G_a) - \overline{o(∑_a b_a G_a)}| ≤ (∑_a |b_a|) e`
(`chamberFunctional_smul_coverTwist_liftRead_sum`, `chamberFunctional_smul`). -/
theorem norm_sum_smul_sub_conj_le (hr : 0 < r) {y : Fin 3 → ℝ} {R : ℝ}
    (hE : Embeds p.ker (cube y R)) (hΦ : Measurable Φ) {K : ℝ} (hK : ∀ c, ‖Φ c‖ ≤ K)
    (Θ : ((CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) →ₛₗ[starRingEnd ℂ]
      ((CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
        ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)))
    {ι : Type*} (I : Finset ι) (bY : ι → ℂ)
    {G : ι → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hG : ∀ a ∈ I, obsIsometry (SemidirectProduct.inr π) U Uᴴ (G a) ∈
      boxObsEven (Fin 2 ⊕ Fin 2) r y R)
    (hΘG : ∀ a ∈ I, obsIsometry (SemidirectProduct.inr π) U Uᴴ (Θ (G a)) ∈
      boxObsEven (Fin 2 ⊕ Fin 2) r y R) {e : ℝ}
    (he : ∀ a ∈ I, ‖chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
          (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                (Θ (G a))) c)) / chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • 1) -
        conj (chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
          (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                (G a)) c)) / chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • 1))‖ ≤ e) :
    ‖chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
          (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                (Θ (fun Â ↦ ∑ a ∈ I, bY a • G a Â))) c)) /
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • 1) -
      conj (chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
          (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                (fun Â ↦ ∑ a ∈ I, bY a • G a Â)) c)) /
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • 1))‖ ≤ (∑ a ∈ I, ‖bY a‖) * e := by
  have hlin : ∀ (c : ι → ℂ) (H : ι → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)),
      (∀ a ∈ I, H a ∈ boxObsEven (Fin 2 ⊕ Fin 2) r y R) →
      chamberFunctional p γ w ρ M τ r (fun c' ↦ Φ c' • coverTwist p b
          (liftRead p (fun Â ↦ ∑ a ∈ I, c a • H a Â) c')) /
        chamberFunctional p γ w ρ M τ r (fun c' ↦ Φ c' • 1) =
      ∑ a ∈ I, c a * (chamberFunctional p γ w ρ M τ r (fun c' ↦ Φ c' • coverTwist p b
          (liftRead p (H a) c')) / chamberFunctional p γ w ρ M τ r (fun c' ↦ Φ c' • 1)) := by
    intro c H hH
    have h := chamberFunctional_smul_coverTwist_liftRead_sum p γ w ρ M τ hr b I
      (G := fun a ↦ c a • H a) (fun a ha ↦ Submodule.smul_mem _ _ (hH a ha)) hE hΦ hK
    have h' : ∀ a, chamberFunctional p γ w ρ M τ r (fun c' ↦ Φ c' • coverTwist p b
        (liftRead p (c a • H a) c')) = c a * chamberFunctional p γ w ρ M τ r
          (fun c' ↦ Φ c' • coverTwist p b (liftRead p (H a) c')) := fun a ↦ by
      have : (fun c' ↦ Φ c' • coverTwist p b (liftRead p (c a • H a) c')) =
          c a • fun c' ↦ Φ c' • coverTwist p b (liftRead p (H a) c') := funext fun c' ↦ by
        simp only [liftRead, Pi.smul_apply, map_smul, smul_comm (Φ c')]
      rw [this, chamberFunctional_smul]
    simp only [Pi.smul_apply] at h
    rw [h, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [h' a, mul_div_assoc]
  have hΘ : Θ (fun Â ↦ ∑ a ∈ I, bY a • G a Â) =
      fun Â ↦ ∑ a ∈ I, (starRingEnd ℂ) (bY a) • Θ (G a) Â := by
    have h1 : (fun Â ↦ ∑ a ∈ I, bY a • G a Â) = ∑ a ∈ I, bY a • G a := by
      funext Â
      simp only [Finset.sum_apply, Pi.smul_apply]
    rw [h1, map_sum]
    funext Â
    simp only [Finset.sum_apply, map_smulₛₗ, Pi.smul_apply]
  have hT : ∀ (c : ι → ℂ) (H : ι → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)),
      obsIsometry (SemidirectProduct.inr π) U Uᴴ (fun Â ↦ ∑ a ∈ I, c a • H a Â) =
        fun Â ↦ ∑ a ∈ I, c a • obsIsometry (SemidirectProduct.inr π) U Uᴴ (H a) Â := by
    intro c H
    have h1 : (fun Â ↦ ∑ a ∈ I, c a • H a Â) = ∑ a ∈ I, c a • H a := by
      funext Â
      simp only [Finset.sum_apply, Pi.smul_apply]
    rw [h1, map_sum]
    funext Â
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply]
  rw [hΘ, hT, hT, hlin _ _ hΘG, hlin _ _ hG, map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
  rw [map_mul, ← mul_sub, norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (he a ha) (norm_nonneg _)

end Functional

open Classical in
/-- **Reduction of [QED3, eq:diag-two-layer-finite-error] to eq:diag-two-layer-approximation**
(QED3.tex 31a47c5:3588–3600, NOT the source statement): with the standing data, the threshold and
the binder order of `diag_near_hermitian` (`nᵢ`, `h`, the radius `R`, a support type `(J, S)`,
every choice `h''`, `k` of eq:diag-coarse-widths at `R`, then eventually in `i` uniformly in the
offsets, the tilt, `q`, `w`, `ρ`, `M`, the placement with cube `B♯` of radius `R`, `t ≥ 0` and
the presentation), every `X, Z ∈ 𝔚(S, Λ)` have
`|μ_i^t(G_{X^*} + G'_{Z^*}) - \overline{μ_i^t(G_X + G'_Z)}| ≤ 4√(γ² - 1)‖X‖ + 2 · 2^{|S|/2} γ ‖Z‖`,
`μ_i^t(G) = Z_{D_i}[e^{tV_i} G] / Z_{D_i}[e^{tV_i}]`, `G_X`, `G'_Z` the insertions at the heat
parameters `1/4`, `1/8` (`weylInsertion`) and `γ = γ_{t,i}(k)`. Route = the print:
eq:diag-near-hermitian at `X` (`diag_near_hermitian`), the amplification theorem at the two
errors `G'_{Z^*}`, `G'_Z` with the primed coordinate bound
(`diag_amplification_weylInsertion_primed`, `‖Z^*‖ = ‖Z‖`), and the linearity of `μ_i^t` on
`𝒢^{ev}(B♯)` (`norm_twoLayerInsertion_sub_conj_le`). At `X = X_{Y,ε}` and `Z = X'_Y - P_ε X'_Y P_ε`
(`ξ_Y(ε) = ‖Z‖`, eq:diag-two-layer-error) the left side is `|μ_i^t(Θ_cY) - \overline{μ_i^t(Y)}|`
once `Y = G_X + G'_Z` (eq:diag-two-layer-approximation) and `Θ_cY = G_{X^*} + G'_{Z^*}`
(`X_{Θ_cY,ε} = X_{Y,ε}^*`, `X'_{Θ_cY} = (X'_Y)^*`, :3544–3555); at `Y = G[k^0]` those identities
are `coverLatticeInsKernel_twoLayer_eq_add` and `obsReflect_coverLatticeInsKernel_twoLayer`, and
the display there is `diag_two_layer_finite_error_kernel`; `Y = G[k_Y^0]` for `Y ∈ 𝒫₁(c)` is owed
(Divergences row C10-DIAG-CONSUMERS). -/
theorem diag_two_layer_finite_error_weylInsertion {n : ℕ → ℕ}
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
        (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
        (L : S → (Fin 2 → ℤ) × Fin 2),
        (∀ j, (rJ j).left 0 = 1) → (∀ j, (rJ j).right⁻¹ 0 = 0) → Function.Injective L →
        Function.Injective (fun j ↦ (yJ j, rJ j)) →
        (∀ σ, (∃ j, yJ j = (L σ).1) ∧ ∃ j, yJ j = (L σ).1 + Pi.single (L σ).2 1) →
        insBoxSharpRadius t₀ yJ = R →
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
        ∀ X ∈ localWeylAlgebra 0 q
          (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1))
          ExteriorAlgebra.modeCharge (fun σ ↦ linkEquiv (L σ)),
        ∀ Z ∈ localWeylAlgebra 0 q
          (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1))
          ExteriorAlgebra.modeCharge (fun σ ↦ linkEquiv (L σ)),
        ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                      (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                        (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) (star X) +
                        weylInsertion w ρ q t₀ yJ rJ L (1 / 8) (star Z))) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1) -
          conj (chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                      (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                        (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) X +
                        weylInsertion w ρ q t₀ yJ rJ L (1 / 8) Z)) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1))‖ ≤
          4 * √(Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
            (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 * (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
              cubicPressure pauli w ρ M r ![n i, n i, n i])) ^ 2 - 1) * ‖X‖ +
            2 * (2 : ℝ) ^ ((Fintype.card S : ℝ) / 2) *
              Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
                (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 *
                  (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
                    cubicPressure pauli w ρ M r ![n i, n i, n i])) * ‖Z‖ := by
  intro h'' k hdiv hL h16 hdvd h4'' h2k
  filter_upwards [diag_near_hermitian hn h8 h𝒟 hh heven h4 R J S h'' k hdiv hL h16 hdvd h4'' h2k,
    diag_amplification_weylInsertion_primed hn h8 h𝒟 hh heven h4 R J S h'' k hdiv hL h16 hdvd
      h4'' h2k, hn.eventually_gt_atTop ⌈4 * R + 4⌉₊] with i hi hi' hi''
  intro k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ hρ M _ _ _ t₀ yJ rJ
    L hl hr' hLi hJ hΛ hR π U hUU hU t ht τ bD hτ hbD X hX Z hZ
  have hr : 0 < r := by
    have h2π : 0 < r * q := by rw [hrq]; positivity
    exact pos_of_mul_pos_left h2π hq.le
  let _ : LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
      (@Encodable.encode_injective _ (Encodable.ofCountable _))
  have hR0 : 0 ≤ R := hR ▸ insBoxSharpRadius_nonneg t₀ yJ
  have hk'R : 2 * R + 2 < (k' : ℝ) := by
    have h1 : ((⌈4 * R + 4⌉₊ : ℕ) : ℝ) < n i := by exact_mod_cast hi''
    have h2 : 4 * R + 4 ≤ ((⌈4 * R + 4⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h3 : (n i : ℝ) = 2 * k' := by exact_mod_cast hk'
    linarith
  have hE := embeds_cube_diagTorus (k' := k') hR0 hk'R (π • insBoxSharpCenter t₀ yJ)
  rw [← hR] at hE
  have : Finite ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)]) :=
    (inferInstance : Finite ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
      ((2 * k' : ℕ) : ℤ)))
  have hΦ : Measurable fun c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' : ℤ)
      ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) (Pi.single μ 1)) r 1 ↦
      NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
        (arrayTilt diagFrame A (2 * h) ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ),
          ((2 * k' : ℕ) : ℤ)] 2 cO)) (fieldStrength _ r 1 c) := by
    exact (BoundedContinuousFunction.continuous _).measurable.comp measurable_fieldStrength
  have ha := hi k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ hρ M t₀ yJ
    rJ L hl hr' hLi hJ hΛ hR π U hUU hU t ht τ bD hτ hbD X hX
  have he₁ := hi' k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ hρ M
    (insBoxSharpCenter t₀ yJ) (weylInsertion w ρ q t₀ yJ rJ L (1 / 8) (star Z)) ‖star Z‖
    (hR ▸ isWeylInsertion_weylInsertion w ρ t₀ yJ rJ hl hr' hLi hJ hΛ (by norm_num)
      (star_mem hZ)) π U hUU hU t ht τ bD hτ hbD
  have he₂ := hi' k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ hρ M
    (insBoxSharpCenter t₀ yJ) (weylInsertion w ρ q t₀ yJ rJ L (1 / 8) Z) ‖Z‖
    (hR ▸ isWeylInsertion_weylInsertion w ρ t₀ yJ rJ hl hr' hLi hJ hΛ (by norm_num) hZ) π U hUU hU
    t ht τ bD hτ hbD
  have hs : ‖star Z‖ = ‖Z‖ := norm_star Z
  rw [hs] at he₁
  refine (norm_twoLayerInsertion_sub_conj_le _ _ w ρ M τ q bD t₀ yJ rJ L
    (fun c ↦ NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
      (arrayTilt diagFrame A (2 * h) ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ),
        ((2 * k' : ℕ) : ℤ)] 2 cO)) (fieldStrength _ r 1 c)) π U
    hq hr hrq hl hr' hLi hJ hΛ hE hΦ (fun c ↦ BoundedContinuousFunction.norm_coe_le_norm _ _) hX
    hZ ha he₁ he₂).trans_eq ?_
  ring

section TwoLayerInsertion

open scoped BoundedContinuousFunction

variable {J S : Type*} [Fintype J] [Fintype S] [DecidableEq S]
  [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))]
  (w : Fin 4 → ℝ) (ρ q : ℝ) (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
  (L : S → (Fin 2 → ℤ) × Fin 2)

/-- **`G_X` from a Gaussian presentation** (QED3.tex 31a47c5:3011–3021): for any finite Gaussian
presentation of `X` and `t > 0`, `G_X` is the covering insertion of the sum of the regularized
kernels (`Lp.weylKernel_eq_sum`). -/
theorem weylInsertion_eq_sum {κ : Type*} [Fintype κ] {t : ℝ} (ht : 0 < t) {Q : κ → Matrix S S ℝ}
    (hQ : ∀ j, (Q j).PosSemidef) (lam : κ → S → ℂ) (c : κ → ℂ) (δ : κ → EuclideanSpace ℝ S)
    (Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
    (u : κ → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))))
    (hu : ∀ j ξ, u j ξ = (c j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Υ j)
    {X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hX : X = ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j)) :
    weylInsertion w ρ q t₀ yJ rJ L t X = coverLatticeInsKernel
      (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3) hadamardUnitaryDouble
      (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
      w ρ q t₀ L yJ
      (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
        (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
        (Lp.regularizedKernel t (Q j) (lam j) (c j) (δ j) (Υ j)
          (WithLp.toLp 2 A) (WithLp.toLp 2 B))) :=
  congrArg (coverLatticeInsKernel _ _ _ _ w ρ q t₀ L yJ) (funext fun A ↦ funext fun B ↦ by
    rw [Lp.weylKernel_eq_sum ht hQ lam c δ Υ u hu hX, map_sum])

/-- **`G[k^0]` is the insertion of `X_t` at its own heat parameter** (eq:diag-two-layer-kernel,
QED3.tex 31a47c5:3476–3479; at `t = 1/8` the first identity `Y = G'_{X'_Y}` of
eq:diag-two-layer-approximation, :3521–3523, for `Y = G[k^0]`): for a finite Fock matrix `Υ`,
`G_t[X_t] = G[k^0]`, `k^0(A', A) = e^{i⟪δ₁, A'⟫ + i⟪δ₀, A⟫} ∏_{b ∈ S} g₁(A'(b) - A(b)) Υ`
(`Lp.weylKernel_twoLayerOp_self`). -/
theorem weylInsertion_twoLayerOp_self {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 4)
    (δ₀ δ₁ : EuclideanSpace ℝ S)
    (Υ : Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ) :
    weylInsertion w ρ q t₀ yJ rJ L t (Lp.twoLayerOp _ t ht' δ₀ δ₁ ((@Matrix.toEuclideanCLM ℂ
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
        (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))) Υ)) =
      coverLatticeInsKernel (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3)
        hadamardUnitaryDouble
        (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
        w ρ q t₀ L yJ
        (fun A' A : S → ℝ ↦ (Complex.exp ((inner ℝ δ₁ (WithLp.toLp 2 A') : ℂ) * Complex.I +
          (inner ℝ δ₀ (WithLp.toLp 2 A) : ℂ) * Complex.I) *
          ((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (A' σ - A σ) : ℝ) : ℂ)) • Υ) := by
  refine congrArg (coverLatticeInsKernel _ _ _ _ w ρ q t₀ L yJ)
    (funext fun A' ↦ funext fun A ↦ ?_)
  rw [Lp.weylKernel_twoLayerOp_self ht ht', map_smul, StarAlgEquiv.symm_apply_apply]
  rfl

/-- **`k^{(t)}_{X_s}` depends only on `s - t`** at the insertion level: `G_t[X_s] = G_{t'}[X_{s'}]`
for `s - t = s' - t'` (`Lp.weylKernel_twoLayerOp_eq`); at `t = 1/4`, `t' = 1/8` this is
`G_{X_{Y,ε}} = G'_{X_{1/8-ε}} = G'_{P_ε X'_Y P_ε}` (QED3.tex 31a47c5:3521–3527). -/
theorem weylInsertion_twoLayerOp_eq {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') {s s' : ℝ}
    (hs : s < 1 / 4) (hs' : s' < 1 / 4) (h : s - t = s' - t') (δ₀ δ₁ : EuclideanSpace ℝ S)
    (Υ : EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) :
    weylInsertion w ρ q t₀ yJ rJ L t (Lp.twoLayerOp _ s hs δ₀ δ₁ Υ) =
      weylInsertion w ρ q t₀ yJ rJ L t' (Lp.twoLayerOp _ s' hs' δ₀ δ₁ Υ) := by
  unfold weylInsertion
  rw [Lp.weylKernel_twoLayerOp_eq ht ht' hs hs' h]

/-- **[QED3, eq:diag-two-layer-approximation], third line, at the operators `X_s`** (QED3.tex
31a47c5:3521–3527, "the last identities use the equal continuous insertion kernels"): for a Fock
operator `Υ` of grade `δ₀ + δ₁` and `ε > 0`,
`G'_{X'} = G_{X_{1/4-ε}} + G'_{X' - P_ε X' P_ε}`, `X' = X_{1/8}`, `P_ε = H_ε`. -/
theorem weylInsertion_twoLayerOp_eq_add {δ₀ δ₁ : EuclideanSpace ℝ S}
    {Υ : EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))}
    (hΥ : Υ ∈ gaugeGrading (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦
      vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge)
      (linkCoboundary 0 (fun σ ↦ linkEquiv (L σ))).toAddMonoidHom (δ₀ + δ₁))
    {ε : ℝ} (hε : 0 < ε) :
    weylInsertion w ρ q t₀ yJ rJ L (1 / 8) (Lp.twoLayerOp _ (1 / 8) (by norm_num) δ₀ δ₁ Υ) =
      weylInsertion w ρ q t₀ yJ rJ L (1 / 4)
          (Lp.twoLayerOp _ (1 / 4 - ε) (by linarith) δ₀ δ₁ Υ) +
        weylInsertion w ρ q t₀ yJ rJ L (1 / 8) (Lp.twoLayerOp _ (1 / 8) (by norm_num) δ₀ δ₁ Υ -
          Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ ε hε.le) *
            Lp.twoLayerOp _ (1 / 8) (by norm_num) δ₀ δ₁ Υ *
              Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ ε hε.le)) := by
  have hmem : ∀ (s : ℝ) (hs : s < 1 / 4), Lp.twoLayerOp _ s hs δ₀ δ₁ Υ ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge
      (fun σ ↦ linkEquiv (L σ)) := fun s hs ↦ Lp.twoLayerOp_mem_subalgebra _ s hs δ₀ δ₁ hΥ
  rw [Lp.heat_mul_twoLayerOp_mul_heat, weylInsertion_twoLayerOp_eq w ρ q t₀ yJ rJ L
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 8) (by linarith) (by linarith)
    (by ring : (1 / 4 - ε) - 1 / 4 = (1 / 8 - ε) - 1 / 8) δ₀ δ₁ Υ,
    ← weylInsertion_add w ρ q t₀ yJ rJ L (by norm_num) (hmem _ _)
      (sub_mem (hmem _ _) (hmem _ _)), add_sub_cancel]

/-- **`Θ_c G_X = G_{X*}`** (QED3.tex 31a47c5:3045–3053, eq:diag-insertion-reflection) for the
insertion `G_X` of `X ∈ 𝔚(S, Λ)` at the source crossing placement and every heat parameter
`t > 0` (`obsReflect_timeMirror_coverLatticeInsKernel_localWeyl`), `Θ_c` the Grassmann
reflection with `γ₀` at the link plane `t₀ + ½`. -/
theorem obsReflect_weylInsertion {t : ℝ} (ht : 0 < t) (hl : ∀ j, (rJ j).left 0 = 1)
    (hr : ∀ j, (rJ j).right⁻¹ 0 = 0)
    {X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hx : X ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge
      (fun σ ↦ linkEquiv (L σ))) :
    obsReflect (mirrorReflection (Pi.single (0 : Fin 3) 1)
        (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1))
        (fromBlocks (pauli 0) 0 0 (-pauli 0)) (weylInsertion w ρ q t₀ yJ rJ L t X) =
      weylInsertion w ρ q t₀ yJ rJ L t (star X) := by
  obtain ⟨n, δ, Q, lam, a, Υ, u, hQ, -, -, hu, hX⟩ := Lp.exists_eq_sum_weyl_mul_gaussian hx
  obtain ⟨n', δ', Q', lam', a', Υ', u', hQ', -, -, hu', hX'⟩ :=
    Lp.exists_eq_sum_weyl_mul_gaussian (star_mem hx)
  rw [weylInsertion_eq_sum w ρ q t₀ yJ rJ L ht hQ lam a δ Υ u hu hX,
    weylInsertion_eq_sum w ρ q t₀ yJ rJ L ht hQ' lam' a' δ' Υ' u' hu' hX']
  exact (obsReflect_timeMirror_coverLatticeInsKernel_localWeyl _ _ w ρ t₀ yJ L ht hx hQ hu hX
    hQ' hu' hX').2.2 fun j ↦ timeMirror_chamberSite_eq_chamberNeighbor_last t₀ (yJ j) (hl j)
      (hr j)

omit [DecidableEq S] in
/-- `X_s ∈ 𝔚(S, Λ)` for a Fock operator `Υ` of grade `δ₀ + δ₁` (QED3.tex 31a47c5:3513–3516). -/
theorem twoLayerOp_mem_localWeylAlgebra {δ₀ δ₁ : EuclideanSpace ℝ S}
    {Υ : EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))}
    (hΥ : Υ ∈ gaugeGrading (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦
      vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge)
      (linkCoboundary 0 (fun σ ↦ linkEquiv (L σ))).toAddMonoidHom (δ₀ + δ₁))
    (s : ℝ) (hs : s < 1 / 4) :
    Lp.twoLayerOp _ s hs δ₀ δ₁ Υ ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge
      (fun σ ↦ linkEquiv (L σ)) :=
  Lp.twoLayerOp_mem_subalgebra _ s hs δ₀ δ₁ hΥ

omit [DecidableEq S] in
/-- `X'_Y - P_ε X'_Y P_ε ∈ 𝔚(S, Λ)` (`P_ε X'_Y P_ε = X_{1/8-ε}`). -/
theorem twoLayerOp_sub_heat_mem_localWeylAlgebra {δ₀ δ₁ : EuclideanSpace ℝ S}
    {Υ : EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))}
    (hΥ : Υ ∈ gaugeGrading (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦
      vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge)
      (linkCoboundary 0 (fun σ ↦ linkEquiv (L σ))).toAddMonoidHom (δ₀ + δ₁))
    {ε : ℝ} (hε : 0 < ε) :
    Lp.twoLayerOp _ (1 / 8) (by norm_num) δ₀ δ₁ Υ -
        Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ ε hε.le) *
          Lp.twoLayerOp _ (1 / 8) (by norm_num) δ₀ δ₁ Υ *
            Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ ε hε.le) ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge
      (fun σ ↦ linkEquiv (L σ)) := by
  rw [Lp.heat_mul_twoLayerOp_mul_heat]
  exact sub_mem (twoLayerOp_mem_localWeylAlgebra q yJ L hΥ _ _)
    (twoLayerOp_mem_localWeylAlgebra q yJ L hΥ _ _)

/-- **[QED3, eq:diag-two-layer-approximation] at `Y = G[k^0]`** (QED3.tex 31a47c5:3521–3527):
for a finite Fock matrix `Υ` of grade `δ₀ + δ₁` and `ε > 0`, `G[k^0] = G_X + G'_Z` with
`X = X_{1/4-ε}`, `Z = X' - P_ε X' P_ε`, `X' = X_{1/8}` (`weylInsertion_twoLayerOp_self`,
`weylInsertion_twoLayerOp_eq_add`); `X`, `Z` are named so that the statement types them on the
source operator space. -/
theorem coverLatticeInsKernel_twoLayer_eq_add {δ₀ δ₁ : EuclideanSpace ℝ S}
    {Υ : Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ}
    (hΥ : (@Matrix.toEuclideanCLM ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance
      inferInstance (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
        (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))) Υ ∈
      gaugeGrading (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1))
        ExteriorAlgebra.modeCharge)
        (linkCoboundary 0 (fun σ ↦ linkEquiv (L σ))).toAddMonoidHom (δ₀ + δ₁))
    {ε : ℝ} (hε : 0 < ε) {X Z : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hX : X = Lp.twoLayerOp _ (1 / 4 - ε) (by linarith) δ₀ δ₁
      (@Matrix.toEuclideanCLM ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance
        inferInstance (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance)) Υ))
    (hZ : Z = Lp.twoLayerOp _ (1 / 8) (by norm_num) δ₀ δ₁
      (@Matrix.toEuclideanCLM ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance
        inferInstance (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance)) Υ) -
      Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ ε hε.le) *
        Lp.twoLayerOp _ (1 / 8) (by norm_num)
        δ₀ δ₁ (@Matrix.toEuclideanCLM ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance
        inferInstance (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance)) Υ) *
        Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ ε hε.le)) :
    coverLatticeInsKernel (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3)
        hadamardUnitaryDouble
        (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
        w ρ q t₀ L yJ
        (fun A' A : S → ℝ ↦ (Complex.exp ((inner ℝ δ₁ (WithLp.toLp 2 A') : ℂ) * Complex.I +
          (inner ℝ δ₀ (WithLp.toLp 2 A) : ℂ) * Complex.I) *
          ((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (A' σ - A σ) : ℝ) : ℂ)) • Υ) =
      weylInsertion w ρ q t₀ yJ rJ L (1 / 4) X + weylInsertion w ρ q t₀ yJ rJ L (1 / 8) Z := by
  subst hX hZ
  exact (weylInsertion_twoLayerOp_self w ρ q t₀ yJ rJ L (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num) δ₀ δ₁ Υ).symm.trans (weylInsertion_twoLayerOp_eq_add w ρ q t₀ yJ rJ L hΥ hε)

/-- **The reflection of `Y = G[k^0]`** (QED3.tex 31a47c5:3544–3555): with `X`, `Z` as in
`coverLatticeInsKernel_twoLayer_eq_add`, `Θ_c G[k^0] = G_{X^*} + G'_{Z^*}`
(`obsReflect_weylInsertion`). -/
theorem obsReflect_coverLatticeInsKernel_twoLayer (hl : ∀ j, (rJ j).left 0 = 1)
    (hr : ∀ j, (rJ j).right⁻¹ 0 = 0) {δ₀ δ₁ : EuclideanSpace ℝ S}
    {Υ : Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ}
    (hΥ : (@Matrix.toEuclideanCLM ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance
      inferInstance (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
        (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))) Υ ∈
      gaugeGrading (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1))
        ExteriorAlgebra.modeCharge)
        (linkCoboundary 0 (fun σ ↦ linkEquiv (L σ))).toAddMonoidHom (δ₀ + δ₁))
    {ε : ℝ} (hε : 0 < ε) {X Z : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hX : X = Lp.twoLayerOp _ (1 / 4 - ε) (by linarith) δ₀ δ₁
      (@Matrix.toEuclideanCLM ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance
        inferInstance (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance)) Υ))
    (hZ : Z = Lp.twoLayerOp _ (1 / 8) (by norm_num) δ₀ δ₁
      (@Matrix.toEuclideanCLM ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance
        inferInstance (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance)) Υ) -
      Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ ε hε.le) *
        Lp.twoLayerOp _ (1 / 8) (by norm_num)
        δ₀ δ₁ (@Matrix.toEuclideanCLM ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance
        inferInstance (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance)) Υ) *
        Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ ε hε.le)) :
    obsReflect (mirrorReflection (Pi.single (0 : Fin 3) 1)
        (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1))
        (fromBlocks (pauli 0) 0 0 (-pauli 0)) (coverLatticeInsKernel
        (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3) hadamardUnitaryDouble
        (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
        w ρ q t₀ L yJ
        (fun A' A : S → ℝ ↦ (Complex.exp ((inner ℝ δ₁ (WithLp.toLp 2 A') : ℂ) * Complex.I +
          (inner ℝ δ₀ (WithLp.toLp 2 A) : ℂ) * Complex.I) *
          ((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (A' σ - A σ) : ℝ) : ℂ)) • Υ)) =
      weylInsertion w ρ q t₀ yJ rJ L (1 / 4) (star X) +
        weylInsertion w ρ q t₀ yJ rJ L (1 / 8) (star Z) := by
  rw [coverLatticeInsKernel_twoLayer_eq_add w ρ q t₀ yJ rJ L hΥ hε hX hZ, map_add]
  subst hX hZ
  exact congrArg₂ (· + ·)
    (obsReflect_weylInsertion w ρ q t₀ yJ rJ L (by norm_num : (0 : ℝ) < 1 / 4) hl hr
      (twoLayerOp_mem_localWeylAlgebra q yJ L hΥ (1 / 4 - ε) (by linarith)))
    (obsReflect_weylInsertion w ρ q t₀ yJ rJ L (by norm_num : (0 : ℝ) < 1 / 8) hl hr
      (twoLayerOp_sub_heat_mem_localWeylAlgebra q yJ L hΥ hε))

end TwoLayerInsertion


/-! ### The limits of the two-layer principle -/

/-- The choice of `ε` in the proof of prop:diag-two-layer-principle (QED3.tex 31a47c5:3604–3607):
for `η > 0`, `C ≥ 0`, `P > 0` there is `ε > 0` with `2Pγ(εC) ≤ η/2` whenever `γ ≤ 2`. -/
theorem exists_pos_twoLayer_epsilon {η C P : ℝ} (hη : 0 < η) (hC : 0 ≤ C) (hP : 0 < P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ γ : ℝ, γ ≤ 2 → 2 * P * γ * (ε * C) ≤ η / 2 := by
  have hC1 : 0 < C + 1 := by linarith
  have hP0 : P ≠ 0 := hP.ne'
  have hC10 : C + 1 ≠ 0 := hC1.ne'
  refine ⟨η / (8 * P * (C + 1)), by positivity, fun γ hγ ↦ ?_⟩
  have h0 : 0 ≤ 2 * P * (η / (8 * P * (C + 1)) * C) := by positivity
  have h1 : 2 * P * γ * (η / (8 * P * (C + 1)) * C) ≤
      2 * P * 2 * (η / (8 * P * (C + 1)) * C) := by
    have := mul_le_mul_of_nonneg_left hγ h0
    linarith
  have h2 : 2 * P * 2 * (η / (8 * P * (C + 1)) * C) = η / 2 * (C / (C + 1)) := by
    field_simp
    ring
  rw [h2] at h1
  exact h1.trans (mul_le_of_le_one_right (by linarith) ((div_le_one hC1).2 (by linarith)))

/-- The choice of the amplification factor in the proof of prop:diag-two-layer-principle: for
`η > 0` and `N ≥ 0` there is `ℓ > 0` with `4√(e^{2x} - 1) N ≤ η/2` and `e^x ≤ 2` for `x ≤ ℓ`. -/
theorem exists_pos_twoLayer_gamma {η N : ℝ} (hη : 0 < η) (hN : 0 ≤ N) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ x : ℝ, x ≤ ℓ →
      4 * √(Real.exp x ^ 2 - 1) * N ≤ η / 2 ∧ Real.exp x ≤ 2 := by
  have hN1 : 0 < N + 1 := by linarith
  have hN10 : N + 1 ≠ 0 := hN1.ne'
  have he0 : 0 < η / (8 * (N + 1)) := by positivity
  have hlog : 0 < Real.log (1 + (η / (8 * (N + 1))) ^ 2) := Real.log_pos (by nlinarith)
  refine ⟨min (Real.log (1 + (η / (8 * (N + 1))) ^ 2) / 2) (Real.log 2),
    lt_min (by linarith) (Real.log_pos one_lt_two), fun x hx ↦ ⟨?_, ?_⟩⟩
  · have hx1 : x + x ≤ Real.log (1 + (η / (8 * (N + 1))) ^ 2) := by
      linarith [min_le_left (Real.log (1 + (η / (8 * (N + 1))) ^ 2) / 2) (Real.log 2)]
    have h1 : Real.exp x ^ 2 ≤ 1 + (η / (8 * (N + 1))) ^ 2 := by
      rw [sq, ← Real.exp_add]
      exact (Real.exp_le_exp.2 hx1).trans_eq (Real.exp_log (by positivity))
    have h2 : √(Real.exp x ^ 2 - 1) ≤ η / (8 * (N + 1)) :=
      (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq he0.le)
    have h3 : 4 * (η / (8 * (N + 1))) * N = η / 2 * (N / (N + 1)) := by
      field_simp
      ring
    calc 4 * √(Real.exp x ^ 2 - 1) * N ≤ 4 * (η / (8 * (N + 1))) * N := by gcongr
      _ = η / 2 * (N / (N + 1)) := h3
      _ ≤ η / 2 := mul_le_of_le_one_right (by linarith) ((div_le_one hN1).2 (by linarith))
  · exact (Real.exp_le_exp.2 (hx.trans (min_le_right _ _))).trans_eq (Real.exp_log two_pos)

/-- The choice of the tilt threshold in the proof of prop:diag-two-layer-principle: if `Δᵢ → 0`
and `ℓ > 0`, `a, c ≥ 0`, there is `t₁ > 0` with `2tac + bΔᵢ ≤ ℓ` for all `t ∈ [0, t₁)` and all
large `i`. -/
theorem exists_pos_eventually_twoLayer_exponent_le {Δ : ℕ → ℝ}
    (hΔ : Filter.Tendsto Δ Filter.atTop (nhds 0)) {ℓ : ℝ} (hℓ : 0 < ℓ) {a c : ℝ} (ha : 0 ≤ a)
    (hc : 0 ≤ c) (b : ℝ) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ᶠ i in Filter.atTop, ∀ t : ℝ, 0 ≤ t → t < t₁ →
      2 * t * a * c + b * Δ i ≤ ℓ := by
  have hac : 0 ≤ a * c := mul_nonneg ha hc
  have hac1 : 0 < a * c + 1 := by linarith
  have hac10 : a * c + 1 ≠ 0 := hac1.ne'
  refine ⟨ℓ / (4 * (a * c + 1)), by positivity, ?_⟩
  have hbΔ : Filter.Tendsto (fun i ↦ b * Δ i) Filter.atTop (nhds 0) := by
    simpa using hΔ.const_mul b
  filter_upwards [hbΔ.eventually (gt_mem_nhds (half_pos hℓ))] with i hi t ht ht'
  have h1 : t * (a * c) ≤ ℓ / (4 * (a * c + 1)) * (a * c) :=
    mul_le_mul_of_nonneg_right ht'.le hac
  have h2 : ℓ / (4 * (a * c + 1)) * (a * c) = ℓ / 4 * (a * c / (a * c + 1)) := by
    field_simp
  have h3 : ℓ / 4 * (a * c / (a * c + 1)) ≤ ℓ / 4 :=
    mul_le_of_le_one_right (by linarith) ((div_le_one hac1).2 (by linarith))
  have h4 : 2 * t * a * c = 2 * (t * (a * c)) := by ring
  rw [h4]
  linarith

open Classical in
/-- **Reduction of [QED3, eq:diag-two-layer-finite-error] to eq:diag-two-layer-matrix and
eq:diag-two-layer-is-insertion** (QED3.tex 31a47c5:3588–3600): the printed display at
`Y = G[k^0]`, `k^0(A', A) = e^{i⟪δ₁, A'⟫ + i⟪δ₀, A⟫} ∏_{b ∈ S} g₁(A'(b) - A(b)) Υ`
(eq:diag-two-layer-kernel) for a finite Fock matrix `Υ` of grade `δ₀ + δ₁` (the charge condition
of :3513–3516): with the standing data, threshold and binder order of `diag_near_hermitian`, for
every `ε > 0`,
`|μ_i^t(Θ_cY) - \overline{μ_i^t(Y)}| ≤ 4√(γ² - 1)‖X_{Y,ε}‖ + 2 · 2^{|S|/2} γ ξ_Y(ε)`,
`X_{Y,ε} = X_{1/4-ε}`, `ξ_Y(ε) = ‖X'_Y - P_ε X'_Y P_ε‖`, `X'_Y = X_{1/8}`
(`Lp.twoLayerOp`, eq:diag-two-layer-prime, eq:diag-two-layer-epsilon), `Θ_c` the Grassmann
reflection at the link plane `t₀ + ½` (`obsReflect` with `γ₀`), `γ = γ_{t,i}(k)`. Route = the
print: `Y = G'_{X'_Y}`
(`weylInsertion_twoLayerOp_self`), `Y = G_{X_{Y,ε}} + G'_{X'_Y - P_ε X'_Y P_ε}`
(`weylInsertion_twoLayerOp_eq_add`), `Θ_cY = G_{X_{Y,ε}^*} + G'_{(X'_Y - P_ε X'_Y P_ε)^*}`
(`obsReflect_weylInsertion`), then `diag_two_layer_finite_error_weylInsertion`. For
`Y ∈ 𝒫₁(c)` this is the source statement once `Y = G[k_Y^0]` with `Υ = Υ_Y` of grade `δ₀ + δ₁`
(eq:diag-two-layer-matrix, eq:diag-two-layer-is-insertion, :3463–3498); those are owed
(Divergences row C10-DIAG-CONSUMERS). -/
theorem diag_two_layer_finite_error_kernel {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) (R : ℝ) (J S : Type) [Fintype J]
    [Fintype S] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] [Nonempty J] :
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
        (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
        (L : S → (Fin 2 → ℤ) × Fin 2),
        (∀ j, (rJ j).left 0 = 1) → (∀ j, (rJ j).right⁻¹ 0 = 0) → Function.Injective L →
        Function.Injective (fun j ↦ (yJ j, rJ j)) →
        (∀ σ, (∃ j, yJ j = (L σ).1) ∧ ∃ j, yJ j = (L σ).1 + Pi.single (L σ).2 1) →
        insBoxSharpRadius t₀ yJ = R →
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
        ∀ (δ₀ δ₁ : EuclideanSpace ℝ S) (Υ : Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
          (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ),
        (@Matrix.toEuclideanCLM ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance
          inferInstance (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
            (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))) Υ ∈
          gaugeGrading (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1))
            ExteriorAlgebra.modeCharge)
            (linkCoboundary 0 (fun σ ↦ linkEquiv (L σ))).toAddMonoidHom (δ₀ + δ₁) →
        ∀ ε : ℝ, ∀ hε : 0 < ε,
        ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                      (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                        (obsReflect (mirrorReflection (Pi.single (0 : Fin 3) 1)
                        (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1))
                        (fromBlocks (pauli 0) 0 0 (-pauli 0))
                      (coverLatticeInsKernel (fun j ↦ (Fin.cons t₀ (yJ j), rJ j))
                        (fun _ ↦ Fin.last 3) hadamardUnitaryDouble
                        (Sum.elim (fun k ↦ if k = 0 then 1 else -1)
                          (fun k ↦ if k = 0 then -1 else 1)) w ρ q t₀ L yJ
                        (fun B' B : S → ℝ ↦ (Complex.exp
                          ((inner ℝ δ₁ (WithLp.toLp 2 B') : ℂ) * Complex.I +
                            (inner ℝ δ₀ (WithLp.toLp 2 B) : ℂ) * Complex.I) *
                          ((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (B' σ - B σ) : ℝ) : ℂ)) •
                          Υ)))) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1) -
          conj (chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                      (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                        (coverLatticeInsKernel (fun j ↦ (Fin.cons t₀ (yJ j), rJ j))
                        (fun _ ↦ Fin.last 3) hadamardUnitaryDouble
                        (Sum.elim (fun k ↦ if k = 0 then 1 else -1)
                          (fun k ↦ if k = 0 then -1 else 1)) w ρ q t₀ L yJ
                        (fun B' B : S → ℝ ↦ (Complex.exp
                          ((inner ℝ δ₁ (WithLp.toLp 2 B') : ℂ) * Complex.I +
                            (inner ℝ δ₀ (WithLp.toLp 2 B) : ℂ) * Complex.I) *
                          ((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (B' σ - B σ) : ℝ) : ℂ)) •
                          Υ))) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1))‖ ≤
          4 * √(Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
            (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 * (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
              cubicPressure pauli w ρ M r ![n i, n i, n i])) ^ 2 - 1) *
              ‖Lp.twoLayerOp _ (1 / 4 - ε) (by linarith) δ₀ δ₁ (@Matrix.toEuclideanCLM ℂ
                (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
                (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
                  (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance)) Υ)‖ +
            2 * (2 : ℝ) ^ ((Fintype.card S : ℝ) / 2) *
              Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
                (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 *
                  (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
                    cubicPressure pauli w ρ M r ![n i, n i, n i])) *
                  ‖Lp.twoLayerOp _ (1 / 8) (by norm_num) δ₀ δ₁ (@Matrix.toEuclideanCLM ℂ
                    (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
                    (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
                      (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance)) Υ) -
                    Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ ε hε.le) *
                      Lp.twoLayerOp _ (1 / 8) (by norm_num) δ₀ δ₁ (@Matrix.toEuclideanCLM ℂ
                        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
                        (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
                          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
                            inferInstance)) Υ) *
                      Lp.fourierMultiplierStarAlgHom _ (Lp.heatSymbol _ ε hε.le)‖ := by
  intro h'' k hdiv hL h16 hdvd h4'' h2k
  filter_upwards [diag_two_layer_finite_error_weylInsertion hn h8 h𝒟 hh heven h4 R J S h'' k hdiv
    hL h16 hdvd h4'' h2k] with i hi
  intro k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ hρ M _ _ _ t₀ yJ rJ
    L hl hr' hLi hJ hΛ hR π U hUU hU t ht τ bD hτ hbD δ₀ δ₁ Υ hΥ ε hε
  have key := hi k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ hρ M t₀ yJ
    rJ L hl hr' hLi hJ hΛ hR π U hUU hU t ht τ bD hτ hbD _
    (twoLayerOp_mem_localWeylAlgebra q yJ L hΥ (1 / 4 - ε) (by linarith)) _
    (twoLayerOp_sub_heat_mem_localWeylAlgebra q yJ L hΥ hε)
  have h1 := coverLatticeInsKernel_twoLayer_eq_add w ρ q t₀ yJ rJ L hΥ hε rfl rfl
  have h2 := obsReflect_coverLatticeInsKernel_twoLayer w ρ q t₀ yJ rJ L hl hr' hΥ hε rfl rfl
  rw [← h1] at key
  simp only [← h2] at key
  exact key

open Classical in
/-- **Reduction of [QED3, prop:diag-two-layer-principle] to eq:diag-two-layer-matrix and
eq:diag-two-layer-is-insertion** (QED3.tex 31a47c5:3557–3608), at the time link plane `t₀ + ½`
and at `Y = G[k^0]` for a finite Fock matrix `Υ` of grade `δ₀ + δ₁`
(`diag_two_layer_finite_error_kernel`): with the standing data of `diag_near_hermitian`, for
every choice `h''`, `k` of eq:diag-coarse-widths at the radius `R` of `B♯`, every offset `A`,
tilt `O`, `q`, `r`, `w`, `ρ`, `M` and placement, for every `η > 0` there is `t₁ > 0` such that,
for all large `i`, uniformly in `t ∈ [0, t₁)` and in the covering presentation `(τ, b)` of
`D_i`, `|μ_i^t(Θ_cY) - \overline{μ_i^t(Y)}| ≤ η`. For every choice of presentations this gives
the printed `lim_{t↓0} limsup_{i→∞} |μ_i^t(Θ_cY) - \overline{μ_i^t(Y)}| = 0`
(eq:diag-two-layer-principle). Route = the print: fix `ε` with `2 · 2^{|S|/2} · 2 C_Y ε ≤ η/2`
(`Lp.exists_norm_twoLayerOp_sub_heat_le`, eq:diag-two-layer-error), then `γ_{t,i}(k) → 1` as
`i → ∞`, `t ↓ 0` (`Δᵢ → 0`, the first clause of `diag_amplification`). The statement is made for
the transports `π Y` to every time direction `π e₀` (`obsIsometry`, :3213–3214, :3554–3555;
`π = 1` is the time link plane itself). `Y = G[k_Y^0]` for `Y ∈ 𝒫₁(c)` is
`diag_two_layer_is_insertion`; the finite sums are `diag_two_layer_principle_kernel_sum`; the
source statement is `diag_two_layer_principle` (DiagonalTwoLayerPolynomial). -/
theorem diag_two_layer_principle_kernel {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) (R : ℝ) (J S : Type) [Fintype J]
    [Fintype S] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] [Nonempty J] :
    ∀ h'' k : ℕ, h ∣ h'' → 2 * R + 6 * h ≤ h'' → 16 * h'' ≤ k * h → h'' ∣ k * h →
      (∀ᶠ i in Filter.atTop, 4 * h'' ∣ n i) → (∀ᶠ i in Filter.atTop, 2 * (k * h) ∣ n i) →
      ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) → Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ q : ℝ, 0 < q → ∀ r : ℝ, r * q = 2 * Real.pi → ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) →
      ∀ ρ : ℝ, |ρ| < 1 → ∀ M : ℝ,
      ∀ (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
        (L : S → (Fin 2 → ℤ) × Fin 2),
        (∀ j, (rJ j).left 0 = 1) → (∀ j, (rJ j).right⁻¹ 0 = 0) → Function.Injective L →
        Function.Injective (fun j ↦ (yJ j, rJ j)) →
        (∀ σ, (∃ j, yJ j = (L σ).1) ∧ ∃ j, yJ j = (L σ).1 + Pi.single (L σ).2 1) →
        insBoxSharpRadius t₀ yJ = R →
        ∀ (π : SignedPerm (Fin 3)) (U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), U * Uᴴ = 1 →
        (∀ v, U * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * Uᴴ =
          spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (π • v)) →
        ∀ (δ₀ δ₁ : EuclideanSpace ℝ S) (Υ : Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
          (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ),
        (@Matrix.toEuclideanCLM ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance
          inferInstance (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
            (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))) Υ ∈
          gaugeGrading (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1))
            ExteriorAlgebra.modeCharge)
            (linkCoboundary 0 (fun σ ↦ linkEquiv (L σ))).toAddMonoidHom (δ₀ + δ₁) →
        ∀ η : ℝ, 0 < η → ∃ t₁ : ℝ, 0 < t₁ ∧
        ∀ᶠ i in Filter.atTop, ∀ k' : ℕ, n i = 2 * k' →
        ∀ [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
          [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
          [Fintype (torusWallGroup diagFrame A (2 * h)
            ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])],
        ∀ t : ℝ, 0 ≤ t → t < t₁ →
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
                      (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                        (obsReflect (mirrorReflection (Pi.single (0 : Fin 3) 1)
                        (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1))
                        (fromBlocks (pauli 0) 0 0 (-pauli 0))
                      (coverLatticeInsKernel (fun j ↦ (Fin.cons t₀ (yJ j), rJ j))
                        (fun _ ↦ Fin.last 3) hadamardUnitaryDouble
                        (Sum.elim (fun k ↦ if k = 0 then 1 else -1)
                          (fun k ↦ if k = 0 then -1 else 1)) w ρ q t₀ L yJ
                        (fun B' B : S → ℝ ↦ (Complex.exp
                          ((inner ℝ δ₁ (WithLp.toLp 2 B') : ℂ) * Complex.I +
                            (inner ℝ δ₀ (WithLp.toLp 2 B) : ℂ) * Complex.I) *
                          ((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (B' σ - B σ) : ℝ) : ℂ)) •
                          Υ)))) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1) -
          conj (chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                      (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                        (coverLatticeInsKernel (fun j ↦ (Fin.cons t₀ (yJ j), rJ j))
                        (fun _ ↦ Fin.last 3) hadamardUnitaryDouble
                        (Sum.elim (fun k ↦ if k = 0 then 1 else -1)
                          (fun k ↦ if k = 0 then -1 else 1)) w ρ q t₀ L yJ
                        (fun B' B : S → ℝ ↦ (Complex.exp
                          ((inner ℝ δ₁ (WithLp.toLp 2 B') : ℂ) * Complex.I +
                            (inner ℝ δ₀ (WithLp.toLp 2 B) : ℂ) * Complex.I) *
                          ((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (B' σ - B σ) : ℝ) : ℂ)) •
                          Υ))) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1))‖ ≤ η := by
  intro h'' k hdiv hL h16 hdvd h4'' h2k A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq
    w hw ρ hρ M t₀ yJ rJ L hl hr' hLi hJ hΛ hR π U hUU hU δ₀ δ₁ Υ hΥ η hη
  have hr : 0 < r := by
    have h2π : 0 < r * q := by rw [hrq]; positivity
    exact pos_of_mul_pos_left h2π hq.le
  obtain ⟨C, hC0, hCb⟩ := Lp.exists_norm_twoLayerOp_sub_heat_le (1 / 8) (by norm_num) δ₀ δ₁
    ((@Matrix.toEuclideanCLM ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
      (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
        (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))) Υ)
  have hP : (0 : ℝ) < (2 : ℝ) ^ ((Fintype.card S : ℝ) / 2) := by positivity
  obtain ⟨ε, hε, hεb⟩ := exists_pos_twoLayer_epsilon hη hC0 hP
  obtain ⟨ℓ, hℓ, hℓb⟩ := exists_pos_twoLayer_gamma hη (norm_nonneg (Lp.twoLayerOp _ (1 / 4 - ε)
    (by linarith) δ₀ δ₁ ((@Matrix.toEuclideanCLM ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
      inferInstance inferInstance (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
        (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))) Υ)))
  obtain ⟨t₁, ht₁, hev⟩ := exists_pos_eventually_twoLayer_exponent_le
    ((diag_amplification hn h8 h𝒟 hh heven h4 R).1 r w ρ M hr hw hρ) hℓ
    (AddMonoidAlgebra.l1Norm_nonneg cO) (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3)
    ((h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3)
  refine ⟨t₁, ht₁, ?_⟩
  filter_upwards [hev, diag_two_layer_finite_error_kernel hn h8 h𝒟 hh heven h4 R J S h'' k hdiv
    hL h16 hdvd h4'' h2k] with i hi he
  intro k' hk' _ _ _ t ht ht' τ bD hτ hbD
  have key := he k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ hρ M t₀ yJ
    rJ L hl hr' hLi hJ hΛ hR π U hUU hU t ht τ bD hτ hbD δ₀ δ₁ Υ hΥ ε hε
  have hx := hℓb _ (hi t ht ht')
  refine key.trans ((add_le_add hx.1 ((mul_le_mul_of_nonneg_left (hCb ε hε.le)
    (by positivity)).trans (hεb _ hx.2))).trans_eq (add_halves η))


open Classical in
/-- **Reduction of [QED3, prop:diag-two-layer-principle] to eq:diag-two-layer-matrix and
eq:diag-two-layer-is-insertion, with the finite sums** (QED3.tex 31a47c5:3557–3608, "Finite sums
… give the stated result"): `diag_two_layer_principle_kernel` for every finite linear combination
`Y = ∑_{a ∈ I} b_a G[k^0_a]` of insertions at one placement, `k^0_a` the kernel of
eq:diag-two-layer-kernel at `(δ₀ a, δ₁ a, Υ a)` with `Υ a` of grade `δ₀ a + δ₁ a`: for every
`η > 0` there is `t₁ > 0` with `|μ_i^t(Θ_cY) - \overline{μ_i^t(Y)}| ≤ η` for all large `i`,
uniformly in `t ∈ [0, t₁)` and the presentation (`norm_sum_smul_sub_conj_le`: `Θ_c` is
antilinear and `μ_i^t` linear on `𝒢^{ev}(π B♯)`); for the transports `π Y` as in
`diag_two_layer_principle_kernel`. The expansion of `Y ∈ 𝒫₁(c)` into such terms is
`diag_two_layer_principle_monomial_sum` (DiagonalTwoLayerMatrix); the source statement is
`diag_two_layer_principle` (DiagonalTwoLayerPolynomial). -/
theorem diag_two_layer_principle_kernel_sum {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) (R : ℝ) (J S : Type) [Fintype J]
    [Fintype S] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] [Nonempty J] :
    ∀ h'' k : ℕ, h ∣ h'' → 2 * R + 6 * h ≤ h'' → 16 * h'' ≤ k * h → h'' ∣ k * h →
      (∀ᶠ i in Filter.atTop, 4 * h'' ∣ n i) → (∀ᶠ i in Filter.atTop, 2 * (k * h) ∣ n i) →
      ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) → Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ q : ℝ, 0 < q → ∀ r : ℝ, r * q = 2 * Real.pi → ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) →
      ∀ ρ : ℝ, |ρ| < 1 → ∀ M : ℝ,
      ∀ (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
        (L : S → (Fin 2 → ℤ) × Fin 2),
        (∀ j, (rJ j).left 0 = 1) → (∀ j, (rJ j).right⁻¹ 0 = 0) → Function.Injective L →
        Function.Injective (fun j ↦ (yJ j, rJ j)) →
        (∀ σ, (∃ j, yJ j = (L σ).1) ∧ ∃ j, yJ j = (L σ).1 + Pi.single (L σ).2 1) →
        insBoxSharpRadius t₀ yJ = R →
        ∀ (π : SignedPerm (Fin 3)) (U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), U * Uᴴ = 1 →
        (∀ v, U * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * Uᴴ =
          spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (π • v)) →
        ∀ {ι : Type} (I : Finset ι) (bY : ι → ℂ) (δ₀ δ₁ : ι → EuclideanSpace ℝ S)
          (Υ : ι → Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
            (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ),
        (∀ a ∈ I, (@Matrix.toEuclideanCLM ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance
          inferInstance (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
            (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))) (Υ a) ∈
          gaugeGrading (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1))
            ExteriorAlgebra.modeCharge)
            (linkCoboundary 0 (fun σ ↦ linkEquiv (L σ))).toAddMonoidHom (δ₀ a + δ₁ a)) →
        ∀ η : ℝ, 0 < η → ∃ t₁ : ℝ, 0 < t₁ ∧
        ∀ᶠ i in Filter.atTop, ∀ k' : ℕ, n i = 2 * k' →
        ∀ [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
          [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
          [Fintype (torusWallGroup diagFrame A (2 * h)
            ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])],
        ∀ t : ℝ, 0 ≤ t → t < t₁ →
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
                      (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                        (obsReflect (mirrorReflection (Pi.single (0 : Fin 3) 1)
                        (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1))
                        (fromBlocks (pauli 0) 0 0 (-pauli 0))
                      (fun Â ↦ ∑ a ∈ I, bY a • coverLatticeInsKernel
                        (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3)
                        hadamardUnitaryDouble
                        (Sum.elim (fun k ↦ if k = 0 then 1 else -1)
                          (fun k ↦ if k = 0 then -1 else 1)) w ρ q t₀ L yJ
                        (fun B' B : S → ℝ ↦ (Complex.exp
                          ((inner ℝ (δ₁ a) (WithLp.toLp 2 B') : ℂ) * Complex.I +
                            (inner ℝ (δ₀ a) (WithLp.toLp 2 B) : ℂ) * Complex.I) *
                          ((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (B' σ - B σ) : ℝ) : ℂ)) •
                          Υ a) Â))) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1) -
          conj (chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                      (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                        (fun Â ↦ ∑ a ∈ I, bY a • coverLatticeInsKernel
                        (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3)
                        hadamardUnitaryDouble
                        (Sum.elim (fun k ↦ if k = 0 then 1 else -1)
                          (fun k ↦ if k = 0 then -1 else 1)) w ρ q t₀ L yJ
                        (fun B' B : S → ℝ ↦ (Complex.exp
                          ((inner ℝ (δ₁ a) (WithLp.toLp 2 B') : ℂ) * Complex.I +
                            (inner ℝ (δ₀ a) (WithLp.toLp 2 B) : ℂ) * Complex.I) *
                          ((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (B' σ - B σ) : ℝ) : ℂ)) •
                          Υ a) Â)) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1))‖ ≤ η := by
  intro h'' k hdiv hL h16 hdvd h4'' h2k A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq
    w hw ρ hρ M t₀ yJ rJ L hl hr' hLi hJ hΛ hR π U hUU hU ι I bY δ₀ δ₁ Υ hΥ η hη
  have hr : 0 < r := by
    have h2π : 0 < r * q := by rw [hrq]; positivity
    exact pos_of_mul_pos_left h2π hq.le
  have hB0 : 0 < ∑ a ∈ I, ‖bY a‖ + 1 := by positivity
  choose t₁ ht₁ hev using fun a : I ↦ diag_two_layer_principle_kernel hn h8 h𝒟 hh heven h4 R J S
    h'' k hdiv hL h16 hdvd h4'' h2k A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ
    hρ M t₀ yJ rJ L hl hr' hLi hJ hΛ hR π U hUU hU (δ₀ a) (δ₁ a) (Υ a) (hΥ a a.2) _
    (div_pos hη hB0)
  obtain ⟨τ₀, hτ₀, hτ₀le⟩ : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ a, τ₀ ≤ t₁ a := by
    rcases isEmpty_or_nonempty I with hI | hI
    · exact ⟨1, one_pos, fun a ↦ (IsEmpty.false a).elim⟩
    · obtain ⟨a₀, ha₀⟩ := Finite.exists_min t₁
      exact ⟨t₁ a₀, ht₁ a₀, ha₀⟩
  refine ⟨τ₀, hτ₀, ?_⟩
  filter_upwards [Filter.eventually_all.2 hev, hn.eventually_gt_atTop ⌈4 * R + 4⌉₊] with i hi hi'
  intro k' hk' _ _ _ t ht ht' τ bD hτ hbD
  let _ : LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
      (@Encodable.encode_injective _ (Encodable.ofCountable _))
  have hR0 : 0 ≤ R := hR ▸ insBoxSharpRadius_nonneg t₀ yJ
  have hk'R : 2 * R + 2 < (k' : ℝ) := by
    have h1 : ((⌈4 * R + 4⌉₊ : ℕ) : ℝ) < n i := by exact_mod_cast hi'
    have h2 : 4 * R + 4 ≤ ((⌈4 * R + 4⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h3 : (n i : ℝ) = 2 * k' := by exact_mod_cast hk'
    linarith
  have hE := embeds_cube_diagTorus (k' := k') hR0 hk'R (π • insBoxSharpCenter t₀ yJ)
  rw [← hR] at hE
  have : Finite ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)]) :=
    (inferInstance : Finite ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
      ((2 * k' : ℕ) : ℤ)))
  have hΦ : Measurable fun c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' : ℤ)
      ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) (Pi.single μ 1)) r 1 ↦
      NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
        (arrayTilt diagFrame A (2 * h) ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ),
          ((2 * k' : ℕ) : ℤ)] 2 cO)) (fieldStrength _ r 1 c) := by
    exact (BoundedContinuousFunction.continuous _).measurable.comp measurable_fieldStrength
  refine le_trans (b := (∑ a ∈ I, ‖bY a‖) * (η / (∑ a ∈ I, ‖bY a‖ + 1))) ?_ ?_
  swap
  · rw [mul_div_assoc', div_le_iff₀ hB0]
    nlinarith [Finset.sum_nonneg fun a (_ : a ∈ I) ↦ norm_nonneg (bY a)]
  refine norm_sum_smul_sub_conj_le _ _ w ρ M τ bD
    (fun c ↦ NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
      (arrayTilt diagFrame A (2 * h) ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ),
        ((2 * k' : ℕ) : ℤ)] 2 cO)) (fieldStrength _ r 1 c)) π U
    hr hE hΦ (fun c ↦ BoundedContinuousFunction.norm_coe_le_norm _ _)
    (obsReflect (mirrorReflection (Pi.single (0 : Fin 3) 1)
      (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1)) (fromBlocks (pauli 0) 0 0 (-pauli 0)))
    I bY (fun a ha ↦ ?_) (fun a ha ↦ ?_) (fun a ha ↦ ?_)
  · rw [← weylInsertion_twoLayerOp_self w ρ q t₀ yJ rJ L (by norm_num : (0 : ℝ) < 1 / 8)
      (by norm_num) (δ₀ a) (δ₁ a) (Υ a)]
    exact obsIsometry_inr_mem_boxObsEven ((isWeylInsertion_weylInsertion w ρ t₀ yJ rJ hl hr' hLi hJ
      hΛ (by norm_num) (twoLayerOp_mem_localWeylAlgebra q yJ L (hΥ a ha) _ _)).mem_boxObsEven hq hrq
        (by norm_num)) π U Uᴴ
  · rw [obsReflect_coverLatticeInsKernel_twoLayer w ρ q t₀ yJ rJ L hl hr' (hΥ a ha)
      (by norm_num : (0 : ℝ) < 1 / 16) rfl rfl, map_add]
    refine add_mem ?_ ?_
    · exact obsIsometry_inr_mem_boxObsEven ((isWeylInsertion_weylInsertion w ρ t₀ yJ rJ hl hr' hLi
        hJ hΛ (by norm_num) (star_mem (twoLayerOp_mem_localWeylAlgebra q yJ L (hΥ a ha) _
          _))).mem_boxObsEven hq hrq (by norm_num)) π U Uᴴ
    · exact obsIsometry_inr_mem_boxObsEven ((isWeylInsertion_weylInsertion w ρ t₀ yJ rJ hl hr' hLi
        hJ hΛ (by norm_num) (star_mem (twoLayerOp_sub_heat_mem_localWeylAlgebra q yJ L (hΥ a ha)
          (by norm_num : (0 : ℝ) < 1 / 16)))).mem_boxObsEven hq hrq (by norm_num)) π U Uᴴ
  · exact hi ⟨a, ha⟩ k' hk' t ht (ht'.trans_le (hτ₀le ⟨a, ha⟩)) τ bD hτ hbD

end AbelianGauge
