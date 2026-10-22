/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SectorHessian
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticKernel

/-!
# The Wilson Hessian on a constant curvature background

On `ℤ^ι` let `f` be a real antisymmetric matrix (a constant curvature) and `t₀ = diag τ` a
diagonal generator. The **constant curvature background** in the symmetric gauge is
`U_f(x, μ) = exp (i a(x, μ) t₀)`, `a(x, μ) = ½ f(x, e_μ)` (`symGauge`, `curvatureField`): every
plaquette in the plane `(μ, ν)` has holonomy `exp (i f_{μν} t₀)`
(`plaquetteHolonomy_curvatureField`).

* `backgroundGenerators_squareWord`: the background generators of a plaquette, any background.
* `neg_reTrace_plaquette_curvatureField`: **the Hessian of a plaquette at `U_f` splits into charged
  sectors**: `-re tr (f''_p(0) U_f(∂p)) = ∑_{j,k} sectorForm (ρ_{jk}) (w^{jk})`, with the sector
  amplitudes `w^{jk}_a` (`plaquetteAmplitude`): the entries `(j, k)` of the four link variables of
  `p`, multiplied by the transport phases of charge `q = τ_j - τ_k`, and
  `ρ_{jk} = (e^{iτ_j f_{μν}} + e^{-iτ_k f_{μν}})/2` (`sectorPhase`), which equals
  `cos(½(τ_j + τ_k) f_{μν}) e^{iq f_{μν}/2}`.
-/

@[expose] public section

open Complex Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The background generators of a plaquette -/

section Generators

variable {X A : Type*} [CStarAlgebra A] [AddGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)

theorem unitaryConj_I_smul (u : unitary A) (z : A) :
    unitaryConj u (I • z) = I • unitaryConj u z := by
  simp only [unitaryConj_apply, smul_mul_assoc, mul_smul_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- **The background generators of the boundary of a square**: for the word
`(μ, +), (ν, +), (μ, -), (ν, -)` from `x`, `zₐ = i Xₐ` with `X₀ = Y(x,μ)`,
`X₁ = Ad(W₁) Y(x+e_μ,ν)`, `X₂ = -Ad(W₁ W₂ W₃⁻¹) Y(x+e_ν, μ)`, `X₃ = -Ad(W₁ W₂ W₃⁻¹ W₄⁻¹) Y(x,ν)`,
`W₁ = W(x,μ)`, `W₂ = W(x+e_μ,ν)`, `W₃ = W(x+e_ν,μ)`, `W₄ = W(x,ν)`. -/
theorem backgroundGenerators_squareWord (Y : LatticeLink X ι → selfAdjoint A) (x : X)
    (μ ν : ι) :
    backgroundGenerators e W Y x [(μ, true), (ν, true), (μ, false), (ν, false)] =
      [I • (Y ⟨x, μ⟩ : A), I • unitaryConj (W ⟨x, μ⟩) (Y ⟨x + e μ, ν⟩ : A),
        I • -unitaryConj (W ⟨x, μ⟩) (unitaryConj (W ⟨x + e μ, ν⟩)
          (unitaryConj (W ⟨x + e μ + e ν - e μ, μ⟩)⁻¹ (Y ⟨x + e μ + e ν - e μ, μ⟩ : A))),
        I • -unitaryConj (W ⟨x, μ⟩) (unitaryConj (W ⟨x + e μ, ν⟩)
          (unitaryConj (W ⟨x + e μ + e ν - e μ, μ⟩)⁻¹
            (unitaryConj (W ⟨x + e μ + e ν - e μ - e ν, ν⟩)⁻¹
              (Y ⟨x + e μ + e ν - e μ - e ν, ν⟩ : A))))] := by
  simp only [backgroundGenerators, stepTarget, ↓reduceIte, Bool.false_eq_true, List.map_cons,
    List.map_nil, stepTransportDeriv, stepTransport, unitaryConj_I_smul, map_neg]

end Generators

/-! ### The constant curvature background -/

/-- The unit vectors of `ℤ^ι`. -/
def unitVec (μ : ι) : ι → ℤ :=
  Pi.single μ 1

/-- **The symmetric gauge** of the constant curvature `f`: `a(x, μ) = ½ f(x, e_μ)`. -/
noncomputable def symGauge (f : ι → ι → ℝ) (l : LatticeLink (ι → ℤ) ι) : ℝ :=
  MagneticKernel.intPhase f l.site (unitVec l.dir) / 2

/-- **The constant curvature background** `U_f(l) = exp (i a(l) t₀) = diag (e^{i a(l) τ_k})`, for
the diagonal generator `t₀ = diag τ`. -/
noncomputable def curvatureField (τ : n → ℝ) (f : ι → ι → ℝ) :
    LatticeLink (ι → ℤ) ι → unitary (Matrix n n ℂ) :=
  fun l ↦ diagPhase fun k ↦ symGauge f l * τ k

theorem intPhase_unitVec (f : ι → ι → ℝ) (μ ν : ι) :
    MagneticKernel.intPhase f (unitVec μ) (unitVec ν) = f μ ν := by
  simp [MagneticKernel.intPhase_apply, unitVec, Pi.single_apply]

/-- The phases of the four links of a plaquette add up to the flux: `a₁ + a₂ - a₃ - a₄ = f_{μν}`,
and `a₁ + a₂ - a₃ = a₄ + f_{μν}`. -/
theorem symGauge_square (f : ι → ι → ℝ) (hf : ∀ a b, f b a = -f a b) (x : ι → ℤ) (μ ν : ι) :
    symGauge f ⟨x, μ⟩ + symGauge f ⟨x + unitVec μ, ν⟩ - symGauge f ⟨x + unitVec ν, μ⟩ =
      symGauge f ⟨x, ν⟩ + f μ ν := by
  simp only [symGauge, map_add, AddMonoidHom.add_apply, intPhase_unitVec, hf ν μ]
  ring

/-- **The plaquette holonomy of the constant curvature background**:
`U_f(∂p) = exp (i f_{μν} t₀)`. -/
theorem plaquetteHolonomy_curvatureField [LinearOrder ι] (τ : n → ℝ) (f : ι → ι → ℝ)
    (hf : ∀ a b, f b a = -f a b) (p : LatticePlaquette (ι → ℤ) ι) :
    plaquetteHolonomy unitVec (curvatureField τ f) p =
      diagPhase fun k ↦ f p.dir1 p.dir2 * τ k := by
  rw [plaquetteHolonomy, squareHolonomy]
  simp only [curvatureField, diagPhase_inv, diagPhase_mul]
  congr 1
  funext k
  simp only [Pi.add_apply, Pi.neg_apply]
  have := symGauge_square f hf p.site p.dir1 p.dir2
  linear_combination τ k * this

/-! ### The sectors of a plaquette -/

section Sectors

variable [LinearOrder ι]

/-- **The sector amplitudes of a plaquette** at `U_f`: for the sector `(j, k)`, charge
`q = τ_j - τ_k`, the entries `(j, k)` of `Y(x,μ)`, `e^{iq a(x,μ)} Y(x+e_μ,ν)`,
`-e^{iq (a(x,ν) + f_{μν})} Y(x+e_ν,μ)`, `-e^{iq f_{μν}} Y(x,ν)`. -/
noncomputable def plaquetteAmplitude (τ : n → ℝ) (f : ι → ι → ℝ)
    (Y : LatticeLink (ι → ℤ) ι → selfAdjoint (Matrix n n ℂ)) (p : LatticePlaquette (ι → ℤ) ι)
    (j k : n) : Fin 4 → ℂ :=
  ![(Y ⟨p.site, p.dir1⟩ : Matrix n n ℂ) j k,
    exp (I * (((τ j - τ k) * symGauge f ⟨p.site, p.dir1⟩ : ℝ) : ℂ)) *
      (Y ⟨p.site + unitVec p.dir1, p.dir2⟩ : Matrix n n ℂ) j k,
    -(exp (I * (((τ j - τ k) * (symGauge f ⟨p.site, p.dir2⟩ + f p.dir1 p.dir2) : ℝ) : ℂ)) *
      (Y ⟨p.site + unitVec p.dir2, p.dir1⟩ : Matrix n n ℂ) j k),
    -(exp (I * (((τ j - τ k) * f p.dir1 p.dir2 : ℝ) : ℂ)) *
      (Y ⟨p.site, p.dir2⟩ : Matrix n n ℂ) j k)]

/-- **The sector phase** `ρ_{jk} = (e^{iτ_j f_{μν}} + e^{-iτ_k f_{μν}})/2` of a plaquette. -/
noncomputable def sectorPhase (τ : n → ℝ) (f : ι → ι → ℝ) (p : LatticePlaquette (ι → ℤ) ι)
    (j k : n) : ℂ :=
  (exp (I * ((τ j * f p.dir1 p.dir2 : ℝ) : ℂ)) + exp (-(I * ((τ k * f p.dir1 p.dir2 : ℝ) : ℂ)))) /
    2

theorem isSelfAdjoint_unitaryConj {A : Type*} [CStarAlgebra A] (u : unitary A) {a : A}
    (ha : IsSelfAdjoint a) : IsSelfAdjoint (unitaryConj u a) := by
  rw [unitaryConj_apply]
  exact ha.conjugate _

omit [Fintype n] [DecidableEq n] in
theorem conjTranspose_eq_of_isSelfAdjoint {M : Matrix n n ℂ} (h : IsSelfAdjoint M) : Mᴴ = M := by
  rw [← star_eq_conjTranspose]
  exact h.star_eq

/-- **The Hessian of a plaquette at the constant curvature background splits into charged
sectors**: `-re tr (f''_p(0) U_f(∂p)) = ∑_{j,k} sectorForm ρ_{jk} w^{jk}`, for the sector phases
`ρ_{jk}` (`sectorPhase`) and amplitudes `w^{jk}` (`plaquetteAmplitude`). -/
theorem neg_reTrace_plaquette_curvatureField (τ : n → ℝ) (f : ι → ι → ℝ)
    (hf : ∀ a b, f b a = -f a b) (Y : LatticeLink (ι → ℤ) ι → selfAdjoint (Matrix n n ℂ))
    (p : LatticePlaquette (ι → ℤ) ι) :
    -reTrace n (List.expProdDeriv₂ (backgroundGenerators unitVec (curvatureField τ f) Y p.site
        (squareWord p)) * ((plaquetteHolonomy unitVec (curvatureField τ f) p : unitary _) :
          Matrix n n ℂ)) =
      ∑ j, ∑ k, sectorForm (sectorPhase τ f p j k) (plaquetteAmplitude τ f Y p j k) := by
  obtain ⟨x, μ, ν, hμν⟩ := p
  have hl₃ : x + unitVec μ + unitVec ν - unitVec μ = x + unitVec ν := by abel
  have hl₄ : x + unitVec μ + unitVec ν - unitVec μ - unitVec ν = x := by abel
  set W := curvatureField τ f
  set X : Fin 4 → Matrix n n ℂ := ![(Y ⟨x, μ⟩ : Matrix n n ℂ),
    unitaryConj (W ⟨x, μ⟩) (Y ⟨x + unitVec μ, ν⟩ : Matrix n n ℂ),
    -unitaryConj (W ⟨x, μ⟩) (unitaryConj (W ⟨x + unitVec μ, ν⟩)
      (unitaryConj (W ⟨x + unitVec ν, μ⟩)⁻¹ (Y ⟨x + unitVec ν, μ⟩ : Matrix n n ℂ))),
    -unitaryConj (W ⟨x, μ⟩) (unitaryConj (W ⟨x + unitVec μ, ν⟩)
      (unitaryConj (W ⟨x + unitVec ν, μ⟩)⁻¹
        (unitaryConj (W ⟨x, ν⟩)⁻¹ (Y ⟨x, ν⟩ : Matrix n n ℂ))))] with hX
  have hsa (a : Fin 4) : (X a)ᴴ = X a := by
    refine conjTranspose_eq_of_isSelfAdjoint ?_
    have hY (l : LatticeLink (ι → ℤ) ι) : IsSelfAdjoint (Y l : Matrix n n ℂ) := (Y l).2
    fin_cases a <;> simp only [hX, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val]
    · exact hY _
    · exact isSelfAdjoint_unitaryConj _ (hY _)
    · exact (isSelfAdjoint_unitaryConj _ (isSelfAdjoint_unitaryConj _
        (isSelfAdjoint_unitaryConj _ (hY _)))).neg
    · exact (isSelfAdjoint_unitaryConj _ (isSelfAdjoint_unitaryConj _
        (isSelfAdjoint_unitaryConj _ (isSelfAdjoint_unitaryConj _ (hY _))))).neg
  have hgen : backgroundGenerators unitVec W Y x (squareWord ⟨x, μ, ν, hμν⟩) =
      [I • X 0, I • X 1, I • X 2, I • X 3] := by
    rw [squareWord, backgroundGenerators_squareWord]
    simp only [hl₃, add_sub_cancel_right, hX]
    rfl
  rw [hgen, plaquetteHolonomy_curvatureField τ f hf, coe_diagPhase, neg_reTrace_expProdDeriv₂ X hsa,
    sum_sector_symm X hsa]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hρ : (exp (((f μ ν * τ j : ℝ) : ℂ) * I) + conj (exp (((f μ ν * τ k : ℝ) : ℂ) * I))) / 2 =
      sectorPhase τ f ⟨x, μ, ν, hμν⟩ j k := by
    simp only [sectorPhase]
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 3
    · ring_nf
    · ring_nf
  have hsq : (symGauge f ⟨x, μ⟩ : ℂ) + symGauge f ⟨x + unitVec μ, ν⟩ -
      symGauge f ⟨x + unitVec ν, μ⟩ = symGauge f ⟨x, ν⟩ + f μ ν := by
    exact_mod_cast symGauge_square f hf x μ ν
  have hw : (fun a ↦ X a j k) = plaquetteAmplitude τ f Y ⟨x, μ, ν, hμν⟩ j k := by
    funext a
    fin_cases a <;> simp only [hX, plaquetteAmplitude, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.neg_apply, W, curvatureField, diagPhase_inv, unitaryConj_diagPhase_apply,
      Pi.neg_apply]
    · rw [mul_comm I]
      congr 2
      push_cast
      ring
    · rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 3
      push_cast
      linear_combination (I * ((τ j : ℂ) - τ k)) * hsq
    · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 3
      push_cast
      linear_combination (I * ((τ j : ℂ) - τ k)) * hsq
  rw [hρ, hw]

end Sectors

/-! ### The sectors as magnetic monomials -/

section Monomials

/-- The row vector `α e_μᵀ`. -/
def rowVec (μ : ι) (α : ℂ) : Matrix Unit ι ℂ :=
  fun _ ν ↦ if ν = μ then α else 0

theorem rowVec_mulVec (μ : ι) (α : ℂ) (v : ι → ℂ) (u : Unit) :
    (rowVec μ α *ᵥ v) u = α * v μ := by
  simp [rowVec, Matrix.mulVec, dotProduct]

/-- **The magnetic phase of charge `q`**: `θ(x, y) = (q/2) f(x, y)`. -/
noncomputable def chargePhase (q : ℝ) (f : ι → ι → ℝ) : (ι → ℤ) →+ (ι → ℤ) →+ ℝ :=
  MagneticKernel.intPhase fun a b ↦ q / 2 * f a b

omit [DecidableEq ι] in
theorem chargePhase_self {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (q : ℝ) (x : ι → ℤ) :
    chargePhase q f x x = 0 :=
  MagneticKernel.intPhase_self _ (fun a b ↦ by rw [hf]; ring) x

theorem chargePhase_add_unitVec {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (q : ℝ)
    (x : ι → ℤ) (μ : ι) : chargePhase q f x (x + unitVec μ) = q * symGauge f ⟨x, μ⟩ := by
  rw [map_add, chargePhase_self hf, zero_add, chargePhase, symGauge]
  simp only [MagneticKernel.intPhase_apply, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- The shifts `0, -e_μ, -e_ν, 0` of the four links of a plaquette. -/
def plaquetteShift (μ ν : ι) : Fin 4 → ι → ℤ :=
  ![0, -unitVec μ, -unitVec ν, 0]

/-- The rows `e_μ, e_ν, -e^{iqf_{μν}} e_μ, -e^{iqf_{μν}} e_ν` of the four links of a plaquette. -/
noncomputable def plaquetteRow (q : ℝ) (f : ι → ι → ℝ) (μ ν : ι) : Fin 4 → Matrix Unit ι ℂ :=
  ![rowVec μ 1, rowVec ν 1, rowVec μ (-exp (I * ((q * f μ ν : ℝ) : ℂ))),
    rowVec ν (-exp (I * ((q * f μ ν : ℝ) : ℂ)))]

/-- The field of the sector `(j, k)`: `c(x)_μ = Y(x, μ)_{jk}`. -/
def sectorField (Y : LatticeLink (ι → ℤ) ι → selfAdjoint (Matrix n n ℂ)) (j k : n) :
    (ι → ℤ) → ι → ℂ :=
  fun x μ ↦ (Y ⟨x, μ⟩ : Matrix n n ℂ) j k

omit [Fintype n] [DecidableEq n] in
/-- **The sector amplitudes are magnetic monomials** of the sector field, for the phase of charge
`τ_j - τ_k`. -/
theorem plaquetteAmplitude_eq_mono [LinearOrder ι] (τ : n → ℝ) {f : ι → ι → ℝ}
    (hf : ∀ a b, f b a = -f a b) (Y : LatticeLink (ι → ℤ) ι → selfAdjoint (Matrix n n ℂ))
    (x : ι → ℤ) {μ ν : ι} (hμν : μ < ν) (j k : n) (a : Fin 4) :
    plaquetteAmplitude τ f Y ⟨x, μ, ν, hμν⟩ j k a =
      MagneticKernel.mono (chargePhase (τ j - τ k) f) (plaquetteShift μ ν a)
        (plaquetteRow (τ j - τ k) f μ ν a) (sectorField Y j k) x () := by
  fin_cases a <;> simp only [plaquetteAmplitude, plaquetteShift, plaquetteRow, MagneticKernel.mono,
    Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
    Fin.reduceFinMk, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, rowVec_mulVec, sub_zero,
    sub_neg_eq_add, sectorField, MagneticKernel.phase, chargePhase_self hf,
    chargePhase_add_unitVec hf]
  · simp
  · rw [one_mul, mul_comm I]
  · have hexp : exp (I * (((τ j - τ k) * (symGauge f ⟨x, ν⟩ + f μ ν) : ℝ) : ℂ)) =
        exp ((((τ j - τ k) * symGauge f ⟨x, ν⟩ : ℝ) : ℂ) * I) *
          exp (I * (((τ j - τ k) * f μ ν : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  · rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, neg_mul]

omit [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] in
theorem finite_support_sectorField {Y : LatticeLink (ι → ℤ) ι → selfAdjoint (Matrix n n ℂ)}
    (hY : (Function.support Y).Finite) (j k : n) :
    (Function.support (sectorField Y j k)).Finite := by
  refine (hY.image LatticeLink.site).subset fun x hx ↦ ?_
  by_contra h
  apply hx
  funext μ
  have : Y ⟨x, μ⟩ = 0 := by
    by_contra hne
    exact h ⟨⟨x, μ⟩, hne, rfl⟩
  simp [sectorField, this]

variable (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)

omit [DecidableEq ι] in
/-- **The sum over sites of a sector form of monomials** is the real part of a pairing:
`∑_x sectorForm ρ (w(x)) = Re (ρ ∑_{a,b} c_{ab} ⟪c, M_{ab} c⟫)`,
`M_{ab} = mono (v_a - v_b) (e^{iθ(-v_b,v_a)} A_bᴴ A_a)`, for the amplitudes
`w_a = mono v_a A_a c` of a finitely supported field. -/
theorem tsum_sectorForm_mono (hθ : ∀ x, θ x x = 0) {c : (ι → ℤ) → ι → ℂ}
    (hc : (Function.support c).Finite) (ρ : ℂ) (v : Fin 4 → ι → ℤ)
    (A : Fin 4 → Matrix Unit ι ℂ) :
    ∑' x, sectorForm ρ (fun a ↦ MagneticKernel.mono θ (v a) (A a) c x ()) =
      (ρ * ∑ a, ∑ b, (pairCoeff a b : ℂ) * MagneticKernel.pairing c
        (MagneticKernel.mono θ (v a - v b)
          (MagneticKernel.phase θ (-v b) (v a) • ((A b)ᴴ * A a)) c)).re := by
  set w : Fin 4 → (ι → ℤ) → ℂ := fun a x ↦ MagneticKernel.mono θ (v a) (A a) c x ()
  have hw (a b : Fin 4) : Summable fun x ↦ w a x * conj (w b x) := by
    refine summable_of_hasFiniteSupport ((MagneticKernel.finite_support_mono (θ := θ) hc (v a)
      (A a)).subset fun x hx h ↦ hx ?_)
    simp [w, h]
  have hpair (a b : Fin 4) : ∑' x, w a x * conj (w b x) = MagneticKernel.pairing c
      (MagneticKernel.mono θ (v a - v b)
        (MagneticKernel.phase θ (-v b) (v a) • ((A b)ᴴ * A a)) c) := by
    rw [← MagneticKernel.pairing_mono_mono hθ]
    unfold MagneticKernel.pairing
    refine tsum_congr fun x ↦ ?_
    simp only [w, dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.star_apply,
      RCLike.star_def]
    ring
  have hsum : Summable fun x ↦ ρ * ∑ a, ∑ b, (pairCoeff a b : ℂ) * (w a x * conj (w b x)) :=
    (summable_sum fun a _ ↦ summable_sum fun b _ ↦ (hw a b).mul_left _).mul_left _
  simp only [sectorForm]
  rw [← Complex.re_tsum hsum, tsum_mul_left, Summable.tsum_finsetSum fun a _ ↦
    summable_sum fun b _ ↦ (hw a b).mul_left _]
  congr 2
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Summable.tsum_finsetSum fun b _ ↦ (hw a b).mul_left _]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [tsum_mul_left, hpair]

end Monomials

end LatticeGauge
