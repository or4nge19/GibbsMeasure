/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalTwoLayerPolynomial
public import GibbsMeasure.Model.AbelianGauge.SiteConjugation

/-!
# The two-layer principle for the linear transport by the cut reflection

[QED3, prop:diag-two-layer-principle] (QED3.tex 31a47c5:3420–3443) is stated with the antilinear
Grassmann reflection `Θ_c` in a coordinate link plane `c` and the conjugate `conj μ(Y)`
(`diag_two_layer_principle`). At the cut reflection `θ_c` the antilinear reflection is the on-site
reflection after a LINEAR transport: `Θ_{g, J} = Θ_{1, γ₅} ∘ ℓ_{g, S, S'}` with `S = γ₅ J`,
`S' = J γ₅` (`obsReflect_eq_obsReflect_one_obsIsometry`, from
`obsReflect_mul_eq_obsReflect_obsIsometry` at `m = 1`), and `(S, S')` is a linear spin intertwiner
of the mirror, `S S' = 1`, `S γ_v S' = γ_{r v}` (`mul_spinMatrix_unitNormal_spinIntertwiner`;
at the cut `spinIntertwiner_mirror_single_pauli`), i.e. an admissible pair for the transported
reduction `exists_charTwoLayer_forall_isometry_diagTorus`. On a torus the on-site reflection of the
cover is the on-site conjugation `siteConj γ₅` (`coverTwist_liftRead_obsReflect_one`), which
conjugates the tilted functional (`tiltedValue_siteConj`). Hence `μ(Θ_{g, J} F) = conj μ(ℓ_g F)`
exactly (`tiltedValue_obsReflect_eq_star_obsIsometry`), and the two-layer principle is equivalently
a statement on the linear transport with no conjugate (`diag_two_layer_principle_linear`).

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), L1156–1167, L3420–3443.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge RandomField
open scoped ComplexConjugate

namespace AbelianGauge

open ExteriorAlgebra

/-! ### The reflection as the on-site reflection after a linear transport -/

section Factor

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]

/-- **The reflection is the on-site reflection after the linear transport**: for a Hermitian `J`
and a Hermitian involution `γ₅`, `Θ_{g, J} F = Θ_{1, γ₅}(ℓ_{g, S, S'} F)` with `S = γ₅ J`,
`S' = J γ₅` (`obsReflect_mul_eq_obsReflect_obsIsometry` at `m = 1`, whose hypotheses
`γ₅ S'ᴴ = J = Sᴴ γ₅` hold). -/
theorem obsReflect_eq_obsReflect_one_obsIsometry (g : AffineSignedPerm (Fin (n + 1)))
    {J γ₅ : Matrix s s ℂ} (hJ : J.IsHermitian) (h₅ : γ₅.IsHermitian) (h₅₅ : γ₅ * γ₅ = 1)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    obsReflect g J F = obsReflect 1 γ₅ (obsIsometry g (γ₅ * J) (J * γ₅) F) := by
  have h₁ : γ₅ * (J * γ₅)ᴴ = J := by
    rw [conjTranspose_mul, h₅.eq, hJ.eq, ← Matrix.mul_assoc, h₅₅, Matrix.one_mul]
  have h₂ : (γ₅ * J)ᴴ * γ₅ = J := by
    rw [conjTranspose_mul, h₅.eq, hJ.eq, Matrix.mul_assoc, h₅₅, Matrix.mul_one]
  have h := obsReflect_mul_eq_obsReflect_obsIsometry 1 g h₁ h₂ F
  rwa [one_mul] at h

end Factor

/-! ### The spin intertwiner of the factorization -/

section Intertwiner

variable {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s] {γ : Fin (n + 1) → Matrix s s ℂ}

/-- **The chirality times the spin matrix of a mirror is a linear spin intertwiner of the
mirror**: for a Clifford family `γ` with a chirality `γ₅` (`γ₅² = 1`, `γ₅ γ_μ γ₅ = -γ_μ`) and a
mirror normal `m`, `S = γ₅ J`, `S' = J γ₅` (`J = γ_{m̂}`) have `S S' = 1` and
`S γ_v S' = γ_{r_m v}`: the hypotheses of the transported reduction
(`exists_charTwoLayer_forall_isometry_diagTorus`) at any `g` with linear part `r_m`. -/
theorem mul_spinMatrix_unitNormal_spinIntertwiner
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {γ₅ : Matrix s s ℂ}
    (h₅₅ : γ₅ * γ₅ = 1) (hanti : ∀ μ, γ₅ * γ μ * γ₅ = -γ μ) {m : Fin (n + 1) → ℤ}
    (hm : m ⬝ᵥ m ∣ 2) :
    γ₅ * spinMatrix γ (unitNormal m) * (spinMatrix γ (unitNormal m) * γ₅) = 1 ∧
      ∀ v, γ₅ * spinMatrix γ (unitNormal m) * spinMatrix γ v *
          (spinMatrix γ (unitNormal m) * γ₅) =
        spinMatrix γ (SignedPerm.reflection m hm • v) := by
  have hJJ := spinMatrix_mul_self_of_dotProduct hγγ (unitNormal_dotProduct_self hm)
  have h5v : ∀ v, γ₅ * spinMatrix γ v * γ₅ = -spinMatrix γ v := fun v ↦ by
    simp only [spinMatrix, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Finset.sum_neg_distrib, ← smul_neg]
    exact Finset.sum_congr rfl fun μ _ ↦ congrArg _ (hanti μ)
  refine ⟨?_, fun v ↦ ?_⟩
  · calc γ₅ * spinMatrix γ (unitNormal m) * (spinMatrix γ (unitNormal m) * γ₅) =
          γ₅ * (spinMatrix γ (unitNormal m) * spinMatrix γ (unitNormal m)) * γ₅ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hJJ, Matrix.mul_one, h₅₅]
  · have h := spinMatrix_mul_spinMatrix_mul hγγ (unitNormal_dotProduct_self hm) v
    rw [← reflection_smul_eq hm] at h
    calc γ₅ * spinMatrix γ (unitNormal m) * spinMatrix γ v * (spinMatrix γ (unitNormal m) * γ₅) =
          γ₅ * (spinMatrix γ (unitNormal m) * spinMatrix γ v * spinMatrix γ (unitNormal m)) *
            γ₅ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_neg, Matrix.neg_mul, h5v, neg_neg]

/-- **The spin intertwiner at a coordinate cut**: for the Pauli doubling `γ_μ = diag(σ_μ, -σ_μ)`,
`γ₅ = (0 1; 1 0)` and the coordinate mirror `θ = x_ν ↦ a - x_ν`, `S = γ₅ γ_ν`, `S' = γ_ν γ₅`
satisfy `S S' = 1` and `S γ_v S' = γ_{θ.right v}`. -/
theorem spinIntertwiner_mirror_single_pauli (ν : Fin 3) (a : ℤ) :
    fromBlocks 0 1 1 0 * fromBlocks (pauli ν) 0 0 (-pauli ν) *
        (fromBlocks (pauli ν) 0 0 (-pauli ν) * fromBlocks 0 1 1 0) = 1 ∧
      ∀ v, fromBlocks 0 1 1 0 * fromBlocks (pauli ν) 0 0 (-pauli ν) *
          spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v *
          (fromBlocks (pauli ν) 0 0 (-pauli ν) * fromBlocks 0 1 1 0) =
        spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ((mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) a).right •
            v) := by
  have h := mul_spinMatrix_unitNormal_spinIntertwiner pauliDouble_anticomm
    fromBlocks_zero_one_one_zero_mul_self
    (fun μ ↦ fromBlocks_zero_one_one_zero_mul_fromBlocks_neg_mul (pauli μ))
    (m := Pi.single ν 1) (by simp [dotProduct, Pi.single_apply])
  rw [unitNormal_single_one, spinMatrix_single, Complex.ofReal_one, one_smul] at h
  exact h

end Intertwiner

/-! ### The on-site reflection on a torus -/

section OnSite

variable {n : ℕ} {s X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype s]
  [DecidableEq s]

/-- **On a torus the on-site reflection of the cover is the on-site conjugation**: for every
covering trivialization `b` and every observable `F` of the cover,
`ι_{p, b}(Θ_{1, J} F)(c) = siteConj J (ι_{p, b} F (c))` (the weights `b(v)`, `b(v)⁻¹` of `ψ`, `ψ̄`
are exchanged and conjugated, `map_coverScale_coverReflect`; the quotient intertwines the
reflections at the identity reflection of `X`, `coverQuot_coverReflect`). -/
theorem coverTwist_liftRead_obsReflect_one (p : (Fin (n + 1) → ℤ) →+ X)
    (b : (Fin (n + 1) → ℤ) → Circle) (J : Matrix s s ℂ)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) {r : ℝ}
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    coverTwist p b (liftRead p (obsReflect 1 J F) c) =
      siteConj J (coverTwist p b (liftRead p F c)) := by
  let θ₁ : LatticeReflection fun μ ↦ p (Pi.single μ 1) :=
    ⟨id, Equiv.refl _, 1, fun x i ↦ by simp, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hp : ∀ v, p ((1 : AffineSignedPerm (Fin (n + 1))) • v) = θ₁.toFun (p v) := fun v ↦ by
    rw [one_smul]
    rfl
  have hR : (1 : AffineSignedPerm (Fin (n + 1))).right = θ₁.signedPerm := rfl
  have hθ : chamberReflect θ₁ = id := funext fun x ↦ Prod.ext rfl (one_mul x.2)
  have hs : ∀ z : Circle, star (z : ℂ) = (z : ℂ)⁻¹ := fun z ↦ by
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj, starRingEnd_apply]
  have hs' : ∀ z : Circle, star ((z : ℂ)⁻¹) = z := fun z ↦ by
    rw [← Circle.coe_inv, hs, Circle.coe_inv, inv_inv]
  have h10 : ¬(1 : Fin 2) = 0 := by decide
  have hw : ∀ q β, coverTwistWeight b (coverReflGen 1 q β) =
      star (coverTwistWeight (s := s) b q) := by
    intro q β
    obtain ⟨⟨⟨⟨v, σ⟩, α⟩, i⟩, rfl⟩ := toLex.surjective q
    have hv : (1 : AffineSignedPerm (Fin (n + 1))) • v = v := one_smul _ v
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have e : (0 : Fin 2).rev = 1 := rfl
      simp only [coverTwistWeight, coverReflGen, ofLex_toLex, hv, e, h10, ↓reduceIte, hs]
    · have e : (1 : Fin 2).rev = 0 := rfl
      simp only [coverTwistWeight, coverReflGen, ofLex_toLex, hv, e, h10, ↓reduceIte, hs']
  have h1 : liftRead p (obsReflect 1 J F) c = coverReflect 1 J (liftRead p F c) := by
    rw [liftRead, liftRead, obsReflect_apply, fieldPull_one]
  rw [h1, coverTwist_apply, coverTwist_apply, map_coverScale_coverReflect 1 J hw,
    coverQuot_coverReflect p θ₁ hp hR, hθ, siteConj_apply]

end OnSite

/-! ### The tilted functional of a reflected observable -/

section Tilted

variable {n : ℕ} {s X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype s]
  [DecidableEq s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

/-- **The tilted functional of a reflected observable is the conjugate of that of the linear
transport**: for a Hermitian family `γ` with a Hermitian chirality `γ₅`, a Hermitian `J`, every
lattice isometry `g`, covering trivialization `b`, real character tilt and observable `F`,
`μ^t(ι_{p, b} Θ_{g, J} F) = conj μ^t(ι_{p, b} ℓ_{g, γ₅ J, J γ₅} F)`. No evenness of the tilt and
no symmetry of the torus or of the law is used. -/
theorem tiltedValue_obsReflect_eq_star_obsIsometry (p : (Fin (n + 1) → ℤ) →+ X)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian) {γ₅ : Matrix s s ℂ}
    (h₅ : γ₅.IsHermitian) (h₅₅ : γ₅ * γ₅ = 1) (hanti : ∀ μ, γ₅ * γ μ * γ₅ = -γ μ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (r : ℝ)
    (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ))
    {V : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℝ}
    (hV : ∀ F, AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV F = V F) (t : ℝ)
    (g : AffineSignedPerm (Fin (n + 1))) {J : Matrix s s ℂ} (hJ : J.IsHermitian)
    (b : (Fin (n + 1) → ℤ) → Circle)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    tiltedValue p γ w ρ M τ r cV t (fun c ↦ coverTwist p b (liftRead p (obsReflect g J F) c)) =
      starRingEnd ℂ (tiltedValue p γ w ρ M τ r cV t
        (fun c ↦ coverTwist p b (liftRead p (obsIsometry g (γ₅ * J) (J * γ₅) F) c))) := by
  have e : (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      coverTwist p b (liftRead p (obsReflect g J F) c)) = fun c ↦ siteConj γ₅
        (coverTwist p b (liftRead p (obsIsometry g (γ₅ * J) (J * γ₅) F) c)) :=
    funext fun c ↦ by
      rw [obsReflect_eq_obsReflect_one_obsIsometry g hJ h₅ h₅₅,
        coverTwist_liftRead_obsReflect_one]
  rw [e]
  exact tiltedValue_siteConj p hγ h₅₅ hanti w ρ M τ r cV hV t _

/-- **A bound on the reflected deviation is the same bound on the linear deviation**: from
`‖μ^t(Θ_{g, J} F) - conj μ^t(F)‖ ≤ η` follows `‖μ^t(ℓ_{g, γ₅ J, J γ₅} F) - μ^t(F)‖ ≤ η`
(`tiltedValue_obsReflect_eq_star_obsIsometry`; the conjugation is an isometry). -/
theorem norm_tiltedValue_obsIsometry_sub_le_of_obsReflect (p : (Fin (n + 1) → ℤ) →+ X)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian) {γ₅ : Matrix s s ℂ}
    (h₅ : γ₅.IsHermitian) (h₅₅ : γ₅ * γ₅ = 1) (hanti : ∀ μ, γ₅ * γ μ * γ₅ = -γ μ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (r : ℝ)
    (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ))
    {V : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℝ}
    (hV : ∀ F, AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV F = V F) (t : ℝ)
    (g : AffineSignedPerm (Fin (n + 1))) {J : Matrix s s ℂ} (hJ : J.IsHermitian)
    (b : (Fin (n + 1) → ℤ) → Circle)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) {η : ℝ}
    (h : ‖tiltedValue p γ w ρ M τ r cV t
        (fun c ↦ coverTwist p b (liftRead p (obsReflect g J F) c)) -
      starRingEnd ℂ (tiltedValue p γ w ρ M τ r cV t
        (fun c ↦ coverTwist p b (liftRead p F c)))‖ ≤ η) :
    ‖tiltedValue p γ w ρ M τ r cV t
        (fun c ↦ coverTwist p b (liftRead p (obsIsometry g (γ₅ * J) (J * γ₅) F) c)) -
      tiltedValue p γ w ρ M τ r cV t (fun c ↦ coverTwist p b (liftRead p F c))‖ ≤ η := by
  rw [tiltedValue_obsReflect_eq_star_obsIsometry p hγ h₅ h₅₅ hanti w ρ M τ r cV hV t g hJ b F,
    ← map_sub, Complex.norm_conj] at h
  exact h

end Tilted

/-! ### The two-layer principle for the linear transport -/

open Classical in
/-- **[QED3, prop:diag-two-layer-principle] for the linear transport** (QED3.tex 31a47c5:3420–3443,
with the hypotheses of `diag_two_layer_principle` verbatim): for every `η > 0` there is `t₁ > 0`
such that, for all large `i`, uniformly in `t ∈ [0, t₁)` and in the covering presentation
`(τ, bD)` of `D_i`, `|μ_i^t(ℓ_{θ_c} Y) - μ_i^t(Y)| ≤ η`, `ℓ_{θ_c} = obsIsometry θ_c S S'` the
LINEAR transport by the cut reflection `θ_c : x_ν ↦ 2t₀ + 1 - x_ν` with the spin intertwiner
`S = γ₅ γ_ν`, `S' = γ_ν γ₅` (`spinIntertwiner_mirror_single_pauli`), no conjugate. Equivalent to the
printed form by `tiltedValue_obsReflect_eq_star_obsIsometry` (`μ(Θ_c Y) = conj μ(ℓ_{θ_c} Y)`
exactly); this direction is derived from `diag_two_layer_principle`. -/
theorem diag_two_layer_principle_linear {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i)
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] :
      ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) → Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ q : ℝ, 0 < q → ∀ r : ℝ, r * q = 2 * Real.pi → ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) →
      ∀ ρ : ℝ, |ρ| < 1 → ∀ M : ℝ,
      ∀ (ν : Fin 3) (t₀ : ℤ) {ι : Type} (I : Finset ι) (bY : ι → ℂ)
        (δ : ι → CubicalCell (Fin 3 → ℤ) (Fin 3) 1 →₀ ℝ)
        (Ψs : ι → Finset (CoverGen 2 (Fin 2 ⊕ Fin 2))),
        (∀ a ∈ I, ∀ l : CubicalCell (Fin 3 → ℤ) (Fin 3) 0 → ℝ,
          pairing (δ a) (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l (Ψs a)) →
        (∀ a ∈ I, ∀ b ∈ (δ a).support, ∃ (x : Fin 3 → ℤ) (μ : Fin 3), b = linkEquiv (x, μ) ∧
          ((x ν = t₀ ∨ x ν = t₀ + 1) ∧ μ ≠ ν ∨ x ν = t₀ ∧ μ = ν)) →
        (∀ a ∈ I, ∀ g ∈ Ψs a, ∃ (x : Fin 3 → ℤ) (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2)
          (e : Fin 2), x ν = t₀ ∧ r.left ν = 1 ∧ r.right 0 = ν ∧ (g = toLex (((x, r), α), e) ∨
            g = toLex ((chamberNeighbor (AddMonoidHom.id _) (x, r) (Fin.last 3), α), e))) →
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
        ‖tiltedValue (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (arrayTilt diagFrame A (2 * h)
              ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO) t
            (fun c ↦ coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
              ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                  (obsIsometry (mirrorReflection (Pi.single ν 1)
                    (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1))
                    (fromBlocks 0 1 1 0 * fromBlocks (pauli ν) 0 0 (-pauli ν))
                    (fromBlocks (pauli ν) 0 0 (-pauli ν) * fromBlocks 0 1 1 0)
                    (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ ∑ a ∈ I, bY a •
                      (RandomField.char (δ a) Â •
                        (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
                          (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs a)))) c)) -
          tiltedValue (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (arrayTilt diagFrame A (2 * h)
              ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO) t
            (fun c ↦ coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
              ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                  (fun Â : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ ↦ ∑ a ∈ I, bY a •
                    (RandomField.char (δ a) Â •
                      (Finsupp.basisSingleOne : Module.Basis (CoverGen 2 (Fin 2 ⊕ Fin 2)) ℂ
                        (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)).ExteriorAlgebra (Ψs a))) c))‖ ≤
          η := by
  intro A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ hρ M ν t₀ κ I bY δ Ψs
    hgi hδS hΨ η hη
  obtain ⟨t₁, ht₁, key⟩ := diag_two_layer_principle hn h8 h𝒟 hh heven h4 A hA0 hA1 hA2 cO O hO
    hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ hρ M ν t₀ I bY δ Ψs hgi hδS hΨ η hη
  refine ⟨t₁, ht₁, ?_⟩
  filter_upwards [key] with i hi
  intro k' hk' _ _ _ t ht ht' τ bD hτ hbD
  exact norm_tiltedValue_obsIsometry_sub_le_of_obsReflect _
    (fun μ ↦ isHermitian_fromBlocks_pauli μ)
    (isHermitian_zero.fromBlocks (by simp) isHermitian_zero)
    fromBlocks_zero_one_one_zero_mul_self
    (fun μ ↦ fromBlocks_zero_one_one_zero_mul_fromBlocks_neg_mul (pauli μ)) w ρ M τ r _
    (lift_arrayTilt_eq_torusFold 2 cO hO) t _ (isHermitian_fromBlocks_pauli ν) bD _
    (hi k' hk' t ht ht' τ bD hτ hbD)

end AbelianGauge
