/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.Bloch
public import GibbsMeasure.Model.ChamberDirac.FreeCoercivity

/-!
# The Bloch decomposition of the free chamber operator on a torus

On the discrete torus `X = (ℤ/M)^(n+1)` (any quotient map `p` sending the unit vectors to the unit
vectors) with a constant link field `e^{i φ_μ}` (`constantLink`, a flat `U(1)` connection), the
chamber operator commutes with the translations of the photon sites. Its Bloch coefficients at the
momenta `P ∈ (ℤ/M)^(n+1)`,

  `f̂_P (g, α) = ∑_x \bar e_P(x) f ((x, g), α)`,

are the Bloch coefficients `ZMod.blochCoeff` of the torus with fibre `SignedPerm × s`, read on the
one-site quotient `Unit × SignedPerm` on which the fibre operator acts. They turn the operator into
the free symbol at the momentum `φ + 2π P / M` (`blochMomentum`):
`(𝒟 f)^_P = 𝒟_m(φ + 2πP/M) f̂_P` (`blochCoeff_chamberDirac_mulVec`), and likewise the bond
transports and the chamber energy (`pow_mul_chamberEnergy_eq_sum_blochCoeff`). With Parseval
(`sum_sum_norm_blochCoeff_sq`) the fibre bounds pass to the torus.

## Main results

* `blochCoeff_hoppingMatrix_mulVec`: the Bloch coefficients of a hop of type `i` with blocks
  depending only on the linear part.
* `blochCoeff_chamberDirac_mulVec`, `blochCoeff_bondTransport_mulVec`.
* `sum_sum_norm_blochCoeff_sq`: `∑_P ‖f̂_P‖² = M^(n+1) ‖f‖²`.
* `pow_mul_chamberEnergy_eq_sum_blochCoeff`: `M^(n+1) (f, 𝓛 f) = ∑_P (f̂_P, 𝓛(q_P) f̂_P)`.
* `freeCoercivityConst_mul_chamberEnergy_le_sum_norm_chamberDirac_mulVec_sq`: **FBM1
  Proposition 2.4 (free-coercivity) on the torus**, `‖𝒟 f‖² ≥ c_b (f, 𝓛 f)` for the free chamber
  operator with any constant link field and mass `m ≥ 0`, at FBM1's `c_b = freeCoercivityConst w ρ`,
  independent of `M`, `φ` and `m`; `exists_pos_mul_chamberEnergy_le_sum_norm_chamberDirac_mulVec_sq`
  is the printed existential form.

## References

* FBM1: *Chamber fermion locality and local integration*, §2.3, Proposition 2.4: "Fourier
  decomposition gives the assertion for all characters on the torus".
-/

@[expose] public section

open Finset Function Matrix

namespace AffineSignedPerm

variable {n M : ℕ} [NeZero M] {s : Type*}

/-- The **Bloch coefficient** `f̂_P (g, α) = ∑_x \bar e_P(x) f ((x, g), α)` of a chamber field on
the torus `(ℤ/M)^(n+1)` at the momentum `P`: the Bloch coefficient `ZMod.blochCoeff` of the torus
with the fibre `SignedPerm × s`, a field on the one-site quotient `Unit × SignedPerm`, the sites
of the fibre operator `chamberDirac 0`. -/
noncomputable def blochCoeff (P : Fin (n + 1) → ZMod M)
    (f : ((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s → ℂ) :
    (Unit × SignedPerm (Fin (n + 1))) × s → ℂ :=
  fun a ↦ ZMod.blochCoeff (f ∘ (Equiv.prodAssoc _ _ _).symm) P (a.1.2, a.2)

theorem blochCoeff_apply (P : Fin (n + 1) → ZMod M)
    (f : ((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s → ℂ)
    (a : (Unit × SignedPerm (Fin (n + 1))) × s) :
    blochCoeff P f a = ∑ x, star (ZMod.torusChar M P x) * f ((x, a.1.2), a.2) :=
  rfl

/-- The **momentum of the fibre** `P` under the constant link field `e^{i φ}`: `φ + 2π P / M`. -/
noncomputable def blochMomentum (φ : Fin (n + 1) → ℝ) (P : Fin (n + 1) → ZMod M) :
    Fin (n + 1) → ℝ :=
  fun μ ↦ φ μ + 2 * Real.pi * ((P μ).val : ℝ) / M

theorem blochCoeff_add (P : Fin (n + 1) → ZMod M)
    (f f' : ((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s → ℂ) :
    blochCoeff P (f + f') = blochCoeff P f + blochCoeff P f' := by
  funext a
  exact congrFun (ZMod.blochCoeff_add _ _ P) (a.1.2, a.2)

theorem blochCoeff_sub (P : Fin (n + 1) → ZMod M)
    (f f' : ((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s → ℂ) :
    blochCoeff P (f - f') = blochCoeff P f - blochCoeff P f' := by
  funext a
  exact congrFun (ZMod.blochCoeff_sub _ _ P) (a.1.2, a.2)

theorem blochCoeff_smul (P : Fin (n + 1) → ZMod M) (c : ℂ)
    (f : ((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s → ℂ) :
    blochCoeff P (c • f) = c • blochCoeff P f := by
  funext a
  exact congrFun (ZMod.blochCoeff_smul c _ P) (a.1.2, a.2)

theorem blochCoeff_sum {ι : Type*} (t : Finset ι) (P : Fin (n + 1) → ZMod M)
    (f : ι → ((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s → ℂ) :
    blochCoeff P (∑ i ∈ t, f i) = ∑ i ∈ t, blochCoeff P (f i) := by
  have h : (∑ i ∈ t, f i) ∘ (Equiv.prodAssoc _ _ _).symm =
      ∑ i ∈ t, f i ∘ (Equiv.prodAssoc _ _ _).symm := by
    funext y
    simp only [Function.comp_apply, Finset.sum_apply]
  funext a
  simp only [blochCoeff, h, ZMod.blochCoeff_sum, Finset.sum_apply]

variable [Fintype s]

/-- **Parseval for the Bloch coefficients**: `∑_P ‖f̂_P‖² = M^(n+1) ‖f‖²`
(`ZMod.sum_sum_norm_blochCoeff_sq` with the fibre `SignedPerm × s`). -/
theorem sum_sum_norm_blochCoeff_sq
    (f : ((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s → ℂ) :
    ∑ P, ∑ a, ‖blochCoeff P f a‖ ^ 2 = (M : ℝ) ^ (n + 1) * ∑ a, ‖f a‖ ^ 2 := by
  have h := ZMod.sum_sum_norm_blochCoeff_sq (f ∘ (Equiv.prodAssoc _ _ _).symm)
  rw [Fintype.card_fin] at h
  simp only [Function.comp_apply] at h
  rw [Equiv.sum_comp (Equiv.prodAssoc _ _ _).symm (fun a ↦ ‖f a‖ ^ 2)] at h
  rw [← h]
  refine sum_congr rfl fun P _ ↦ ?_
  exact Fintype.sum_equiv ((Equiv.punitProd _).prodCongr (Equiv.refl s)) _ _ fun _ ↦ rfl

/-! ### The character of a bond of type `n + 1` -/

theorem coe_zmod_one (a : ZMod M) :
    ((AddChar.zmod M a 1 : Circle) : ℂ) =
      Complex.exp ((2 * Real.pi * (a.val : ℝ) / M : ℝ) * Complex.I) := by
  have ha : a = (((a.val : ℤ)) : ZMod M) := by simp
  have h1 : (1 : ZMod M) = ((1 : ℤ) : ZMod M) := by simp
  rw [ha, h1, AddChar.zmod_intCast, Circle.coe_exp]
  congr 2
  push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id_eq, mul_one]
  ring

/-- `e_P(σ e_μ) = e^{i σ 2π P_μ / M}`. -/
theorem torusChar_zsmul_single (P : Fin (n + 1) → ZMod M) (μ : Fin (n + 1)) (σ : ℤˣ) :
    ZMod.torusChar M P ((σ : ℤ) • Pi.single μ (1 : ZMod M)) =
      Complex.exp ((((σ : ℤ) : ℝ) * (2 * Real.pi * ((P μ).val : ℝ) / M) : ℝ) * Complex.I) := by
  have h1 : ZMod.torusChar M P (Pi.single μ 1) =
      Complex.exp ((2 * Real.pi * ((P μ).val : ℝ) / M : ℝ) * Complex.I) := by
    have := ZMod.torusChar_add_single P 0 μ
    rw [zero_add, ZMod.torusChar_zero_right, one_mul, coe_zmod_one] at this
    exact this
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp [h1]
  · have h2 := ZMod.torusChar_add_right P (-Pi.single μ 1) (Pi.single μ 1)
    rw [neg_add_cancel, ZMod.torusChar_zero_right, h1] at h2
    have h3 : ZMod.torusChar M P (-Pi.single μ 1) =
        Complex.exp (-((2 * Real.pi * ((P μ).val : ℝ) / M : ℝ) * Complex.I)) := by
      rw [Complex.exp_neg]
      exact eq_inv_of_mul_eq_one_left h2.symm
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, h3, Int.cast_neg,
      Int.cast_one, Complex.ofReal_neg, neg_mul, one_mul]

/-- The bond phases of a constant link field depend only on the linear part. -/
theorem bondPhase_constantLink {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
    (φ : Fin (n + 1) → ℝ) (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhase p (constantLink φ) x i =
      bondPhase (0 : (Fin (n + 1) → ℤ) →+ Unit) (constantLink φ) ((), x.2) i := by
  simp only [bondPhase, constantLink_linkEquiv]

/-! ### The Bloch coefficients of the hops -/

variable [DecidableEq s]

/-- The photon step of a bond: `x^{(i)} = (x + p (g • t_i), g sᵢ)`. -/
theorem chamberNeighbor_eq {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    chamberNeighbor p x i =
      (x.1 + p (x.2 • translationPart (wallReflection i)), x.2 * (wallReflection i).right) :=
  rfl

/-- **The phase of a hop in the fibre `P`**: the bond phase of the constant link field times the
character of the photon step is the bond phase of the momentum `φ + 2π P / M`. -/
theorem coe_bondPhase_blochMomentum {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod M)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (φ : Fin (n + 1) → ℝ)
    (P : Fin (n + 1) → ZMod M) (g : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    (bondPhase (0 : (Fin (n + 1) → ℤ) →+ Unit) (constantLink (blochMomentum φ P)) ((), g) i : ℂ) =
      (bondPhase (0 : (Fin (n + 1) → ℤ) →+ Unit) (constantLink φ) ((), g) i : ℂ) *
        ZMod.torusChar M P (p (g • translationPart (wallReflection i))) := by
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    have hstep : p (g • translationPart (wallReflection (Fin.last (n + 1)))) =
        ((g.left (g.right 0) : ℤˣ) : ℤ) • Pi.single (g.right 0) (1 : ZMod M) := by
      have e1 : g • translationPart (wallReflection (Fin.last (n + 1))) =
          ((g.left (g.right 0) : ℤˣ) : ℤ) • (Pi.single (g.right 0) 1 : Fin (n + 1) → ℤ) := by
        rw [translationPart_wallReflection, ite_eq_left rfl, SignedPerm.smul_single,
          Units.smul_def]
        funext j
        by_cases hj : j = g.right 0
        · subst hj
          simp
        · simp [hj]
      rw [e1, map_zsmul, hp]
    rw [hstep, torusChar_zsmul_single, coe_bondPhase_constantLink, coe_bondPhase_constantLink,
      ← Complex.exp_add]
    congr 1
    simp only [blochMomentum]
    push_cast
    ring
  · have h0 : translationPart (wallReflection i) = 0 := by
      rw [translationPart_wallReflection, ite_eq_right hi]
    simp [bondPhase, hi, h0, ZMod.torusChar_zero_right]

omit [DecidableEq s] in
/-- **The Bloch coefficients of a hop of type `i`** with blocks depending only on the linear
part: the hop of the constant link field `e^{iφ}` becomes, in the fibre `P`, the hop of the
momentum link field at `φ + 2πP/M`. -/
theorem blochCoeff_hoppingMatrix_mulVec
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod M)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (φ : Fin (n + 1) → ℝ) (B : SignedPerm (Fin (n + 1)) → Matrix s s ℂ) (i : Fin (n + 2))
    (P : Fin (n + 1) → ZMod M)
    (f : ((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s → ℂ) :
    blochCoeff P (hoppingMatrix (chamberNeighbor p · i)
        (fun x ↦ (bondPhase p (constantLink φ) x i : ℂ) • B x.2) *ᵥ f) =
      hoppingMatrix (chamberNeighbor (0 : (Fin (n + 1) → ℤ) →+ Unit) · i)
        (fun x ↦ (bondPhase 0 (constantLink (blochMomentum φ P)) x i : ℂ) • B x.2) *ᵥ
          blochCoeff P f := by
  funext ⟨⟨u, g⟩, α⟩
  obtain rfl : u = () := rfl
  set c : ℂ := (bondPhase (0 : (Fin (n + 1) → ℤ) →+ Unit) (constantLink φ) ((), g) i : ℂ)
  set δ := p (g • translationPart (wallReflection i))
  set g' := g * (wallReflection i).right
  have key : ∀ x, (hoppingMatrix (chamberNeighbor p · i)
      (fun x ↦ (bondPhase p (constantLink φ) x i : ℂ) • B x.2) *ᵥ f) ((x, g), α) =
      c * (B g *ᵥ fun β ↦ f ((x + δ, g'), β)) α := fun x ↦ by
    rw [hoppingMatrix_mulVec_apply, bondPhase_constantLink p φ (x, g) i, smul_mulVec,
      Pi.smul_apply, smul_eq_mul]
    rfl
  have hR : (hoppingMatrix (chamberNeighbor (0 : (Fin (n + 1) → ℤ) →+ Unit) · i)
      (fun x ↦ (bondPhase 0 (constantLink (blochMomentum φ P)) x i : ℂ) • B x.2) *ᵥ
        blochCoeff P f) (((), g), α) =
      c * ZMod.torusChar M P δ * (B g *ᵥ fun β ↦ blochCoeff P f (((), g'), β)) α := by
    rw [hoppingMatrix_mulVec_apply, coe_bondPhase_blochMomentum hp, smul_mulVec,
      Pi.smul_apply, smul_eq_mul]
    rfl
  have hL : blochCoeff P (hoppingMatrix (chamberNeighbor p · i)
      (fun x ↦ (bondPhase p (constantLink φ) x i : ℂ) • B x.2) *ᵥ f) (((), g), α) =
      c * (B g *ᵥ ∑ x, star (ZMod.torusChar M P x) • fun β ↦ f ((x + δ, g'), β)) α := by
    simp only [blochCoeff_apply, key, mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    exact sum_congr rfl fun x _ ↦ by ring
  have hsum : (∑ x, star (ZMod.torusChar M P x) • fun β ↦ f ((x + δ, g'), β)) =
      ZMod.torusChar M P δ • fun β ↦ blochCoeff P f (((), g'), β) := by
    funext β
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact ZMod.sum_star_torusChar_mul_add P (fun x ↦ f ((x, g'), β)) δ
  rw [hR, hL, hsum, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The Bloch decomposition of the chamber operator**: `(𝒟 f)^_P = 𝒟(φ + 2πP/M) f̂_P` for the
constant link field `e^{iφ}`, on the one-site quotient. -/
theorem blochCoeff_chamberDirac_mulVec
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod M)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M' : ℝ) (φ : Fin (n + 1) → ℝ)
    (P : Fin (n + 1) → ZMod M)
    (f : ((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s → ℂ) :
    blochCoeff P (chamberDirac p γ w ρ M' (constantLink φ) *ᵥ f) =
      chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ M' (constantLink (blochMomentum φ P)) *ᵥ
        blochCoeff P f := by
  simp only [chamberDirac, sub_mulVec, smul_mulVec, one_mulVec, sum_mulVec, blochCoeff_sub,
    blochCoeff_smul, blochCoeff_sum]
  congr 1
  exact sum_congr rfl fun i _ ↦ blochCoeff_hoppingMatrix_mulVec hp φ
    (fun g ↦ bondHopping γ w ρ g i) i P f

/-- The Bloch coefficients of the bond transports. -/
theorem blochCoeff_bondTransport_mulVec
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod M)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (φ : Fin (n + 1) → ℝ) (i : Fin (n + 2)) (P : Fin (n + 1) → ZMod M)
    (f : ((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s → ℂ) :
    blochCoeff P (bondTransport p (constantLink φ) i *ᵥ f) =
      bondTransport (0 : (Fin (n + 1) → ℤ) →+ Unit) (constantLink (blochMomentum φ P)) i *ᵥ
        blochCoeff P f :=
  blochCoeff_hoppingMatrix_mulVec hp φ (fun _ ↦ 1) i P f

/-- **The chamber energy in the Bloch decomposition**:
`M^(n+1) (f, 𝓛 f) = ∑_P (f̂_P, 𝓛(φ + 2πP/M) f̂_P)`. -/
theorem pow_mul_chamberEnergy_eq_sum_blochCoeff
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod M)} (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (w : Fin (n + 2) → ℝ) (φ : Fin (n + 1) → ℝ)
    (f : ((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s → ℂ) :
    (M : ℝ) ^ (n + 1) * chamberEnergy p (constantLink φ) w f =
      ∑ P, chamberEnergy (0 : (Fin (n + 1) → ℤ) →+ Unit) (constantLink (blochMomentum φ P)) w
        (blochCoeff P f) := by
  have hT : ∀ (i : Fin (n + 2)) (P : Fin (n + 1) → ZMod M),
      blochCoeff P ((1 - bondTransport p (constantLink φ) i) *ᵥ f) =
        (1 - bondTransport (0 : (Fin (n + 1) → ℤ) →+ Unit)
          (constantLink (blochMomentum φ P)) i) *ᵥ blochCoeff P f := fun i P ↦ by
    rw [sub_mulVec, one_mulVec, blochCoeff_sub, blochCoeff_bondTransport_mulVec hp, sub_mulVec,
      one_mulVec]
  calc (M : ℝ) ^ (n + 1) * chamberEnergy p (constantLink φ) w f
      = ∑ i, w i / 2 * ((M : ℝ) ^ (n + 1) *
          ∑ a, ‖((1 - bondTransport p (constantLink φ) i) *ᵥ f) a‖ ^ 2) := by
        rw [chamberEnergy, Finset.mul_sum]
        exact sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i, ∑ P, w i / 2 * ∑ a, ‖((1 - bondTransport (0 : (Fin (n + 1) → ℤ) →+ Unit)
          (constantLink (blochMomentum φ P)) i) *ᵥ blochCoeff P f) a‖ ^ 2 := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← sum_sum_norm_blochCoeff_sq, Finset.mul_sum]
        exact sum_congr rfl fun P _ ↦ by rw [hT]
    _ = _ := Finset.sum_comm

/-- **FBM1 Proposition 2.4 (free-coercivity) on the torus, at FBM1's constant**: on every torus
`(ℤ/M)^(n+1)`, for every constant link field `e^{iφ}` (every twist) and mass `m ≥ 0`,
`c_b (f, 𝓛 f) ≤ ‖𝒟 f‖²`, `𝒟` the chamber operator of lattice mass `m` and
`c_b = freeCoercivityConst w ρ` (FBM1's `(3 A₁² + (30 + 24√2) A₂²)⁻¹` for the standard weights,
`freeCoercivityConst_standard`), independent of `M`, `φ` and `m`. In FBM1's units
(`D₀ = a⁻¹ 𝒟`, measure `a³/|O|`) this is `‖D₀ f‖² ≥ c_b a⁻² (f, 𝓛₀ f)`. -/
theorem freeCoercivityConst_mul_chamberEnergy_le_sum_norm_chamberDirac_mulVec_sq
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) {m : ℝ}
    (hm : 0 ≤ m) (M' : ℕ) [NeZero M'] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod M'))
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (φ : Fin (n + 1) → ℝ)
    (f : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s → ℂ) :
    freeCoercivityConst w ρ * chamberEnergy p (constantLink φ) w f ≤
      ∑ a, ‖(chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) (constantLink φ) *ᵥ f) a‖ ^ 2 := by
  have hM : (0 : ℝ) < (M' : ℝ) ^ (n + 1) := by
    have : (0 : ℝ) < M' := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M'))
    positivity
  refine le_of_mul_le_mul_left ?_ hM
  rw [mul_left_comm, pow_mul_chamberEnergy_eq_sum_blochCoeff hp w φ f,
    ← sum_sum_norm_blochCoeff_sq, Finset.mul_sum]
  refine sum_le_sum fun P _ ↦ ?_
  rw [blochCoeff_chamberDirac_mulVec hp]
  exact freeCoercivityConst_mul_chamberEnergy_le_sum_norm_chamberSymbol_mulVec_sq hγ hγγ hw hρ
    hw0 hm (blochMomentum φ P) (blochCoeff P f)

/-- **FBM1 Proposition 2.4 (free-coercivity) on the torus, as printed**: there is `c_b > 0`,
depending only on the dimension, the weights and `ρ`, such that on every torus `(ℤ/M)^(n+1)`, for
every constant link field `e^{iφ}` and mass `m ≥ 0`, `c_b (f, 𝓛 f) ≤ ‖𝒟 f‖²`; `c_b` is
`freeCoercivityConst w ρ`
(`freeCoercivityConst_mul_chamberEnergy_le_sum_norm_chamberDirac_mulVec_sq`). -/
theorem exists_pos_mul_chamberEnergy_le_sum_norm_chamberDirac_mulVec_sq
    {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C > 0, ∀ m : ℝ, 0 ≤ m → ∀ (M' : ℕ) [NeZero M']
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod M')),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (φ : Fin (n + 1) → ℝ)
      (f : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s → ℂ),
      C * chamberEnergy p (constantLink φ) w f ≤
        ∑ a, ‖(chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) (constantLink φ) *ᵥ f) a‖ ^ 2 :=
  ⟨freeCoercivityConst w ρ, freeCoercivityConst_pos hρ hw0, fun _ hm M' _ p hp φ f ↦
    freeCoercivityConst_mul_chamberEnergy_le_sum_norm_chamberDirac_mulVec_sq hγ hγγ hw hρ hw0 hm
      M' p hp φ f⟩

end AffineSignedPerm
