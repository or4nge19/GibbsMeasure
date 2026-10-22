/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundGauge

/-!
# The background Feynman operator at constant curvature

At the constant curvature background `U_f` (`curvatureField`) the Feynman-gauge form
`feynmanForm` (the carrier's Hessian `backgroundHessian` plus the gauge-fixing form) splits into
charged sectors `(j, k)`, of charge `q = τ_j - τ_k` and mean charge `c = (τ_j + τ_k)/2`. In each
sector it is the real quadratic form of a finite sum of magnetic monomials (`feynmanKernel`),
and the Hermitian part of its symbol is `gluonSymbol q c f`:

* `sum_eq_sum_tsum_plane`: a finite sum over plaquettes is the sum over the planes `μ < ν` of
  the sums over the sites.
* `backgroundHessian_curvatureField`: **the Hessian at `U_f` is `∑_{j,k} ∑_{μ<ν} Re ⟪c_{jk},
  K_{μν} c_{jk}⟫`** for the plane operators `planeKernel` of phase `planePhase q c f_{μν}`.
* `feynmanForm_curvatureField`: **the Feynman-gauge form at `U_f` is
  `∑_{j,k} Re ⟪c_{jk}, F_{jk} c_{jk}⟫`**, `F_{jk} = feynmanKernel (τ_j - τ_k) ((τ_j + τ_k)/2) f`.
* `hermPart_feynmanKernelSymbol`: **the Hermitian part of the symbol of `F` is `gluonSymbol`**
  (`hermPart_planeKernelSymbol`, `gaugeKernelSymbol_chargePhase`,
  `sum_planeBlock_add_gaugeBlock`).

The symbol of `F` is the sum of the symbols `MagneticKernel.monoSymbol` of its monomials. The
identification of the logarithmic determinant of the operator on `ℓ²(ℤ⁴)` with the symbol
calculus of `MagneticDeterminant` is not formalised here.
-/

@[expose] public section

open Complex Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

/-! ### Plaquettes by planes -/

omit [Fintype ι] [DecidableEq ι] in
theorem LatticePlaquette.eq_mk {X : Type*} {p : LatticePlaquette X ι} {μ ν : ι}
    (h₁ : p.dir1 = μ) (h₂ : p.dir2 = ν) (h : μ < ν) : p = ⟨p.site, μ, ν, h⟩ := by
  obtain ⟨x, μ', ν', h'⟩ := p
  subst h₁ h₂
  rfl

omit [DecidableEq ι] in
/-- **A finite sum over plaquettes is a sum over the planes of sums over the sites**, for a
function vanishing off the finite set. -/
theorem sum_eq_sum_tsum_plane {X : Type*} (P : Finset (LatticePlaquette X ι))
    (F : LatticePlaquette X ι → ℝ) (hF : ∀ p ∉ P, F p = 0) :
    ∑ p ∈ P, F p = ∑ μ, ∑ ν, if h : μ < ν then ∑' x, F ⟨x, μ, ν, h⟩ else 0 := by
  classical
  rw [← Finset.sum_fiberwise P (fun p ↦ (p.dir1, p.dir2)) F, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs with h
  · set Q := P.filter fun p ↦ (p.dir1, p.dir2) = (μ, ν)
    have hQ (p : LatticePlaquette X ι) (hp : p ∈ Q) : p = ⟨p.site, μ, ν, h⟩ := by
      have := (Finset.mem_filter.1 hp).2
      simp only [Prod.mk.injEq] at this
      exact LatticePlaquette.eq_mk this.1 this.2 h
    rw [tsum_eq_sum (s := Q.image LatticePlaquette.site)]
    · rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun p hp ↦ congrArg F (hQ p hp)
      · intro p hp p' hp' hpp'
        rw [hQ p hp, hQ p' hp', hpp']
    · intro x hx
      refine hF _ fun hmem ↦ hx (Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨hmem, rfl⟩, rfl⟩)
  · refine Finset.sum_eq_zero fun p hp ↦ absurd ?_ h
    have := (Finset.mem_filter.1 hp).2
    simp only [Prod.mk.injEq] at this
    exact this.1 ▸ this.2 ▸ p.dir1_lt_dir2

/-! ### The plane operators -/

/-- **The phase of the plane operator** `cos(c F) e^{iqF/2}` (`sectorPhase_eq`). -/
noncomputable def planePhase (q c F : ℝ) : ℂ :=
  (Real.cos (c * F) : ℂ) * exp (((q * F / 2 : ℝ) : ℂ) * I)

/-- **The plane operator** `K = ρ ∑_{a,b} c_{ab} mono (v_a - v_b) (e^{iθ(-v_b, v_a)} A_bᴴ A_a)`;
its symbol is `planeKernelSymbol`. -/
noncomputable def planeKernel (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (ρ : ℂ) (v : Fin 4 → ι → ℤ)
    (A : Fin 4 → Matrix Unit ι ℂ) (c : (ι → ℤ) → ι → ℂ) : (ι → ℤ) → ι → ℂ :=
  ∑ a, ∑ b, (ρ * pairCoeff a b) • MagneticKernel.mono θ (v a - v b)
    (MagneticKernel.phase θ (-v b) (v a) • ((A b)ᴴ * A a)) c

omit [DecidableEq ι] [LinearOrder ι] in
theorem pairing_planeKernel (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (ρ : ℂ) (v : Fin 4 → ι → ℤ)
    (A : Fin 4 → Matrix Unit ι ℂ) {c : (ι → ℤ) → ι → ℂ} (hc : (Function.support c).Finite) :
    MagneticKernel.pairing c (planeKernel θ ρ v A c) =
      ρ * ∑ a, ∑ b, (pairCoeff a b : ℂ) * MagneticKernel.pairing c
        (MagneticKernel.mono θ (v a - v b)
          (MagneticKernel.phase θ (-v b) (v a) • ((A b)ᴴ * A a)) c) := by
  rw [planeKernel, MagneticKernel.pairing_sum hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [MagneticKernel.pairing_sum hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [MagneticKernel.pairing_smul]
  ring

/-- **The Hessian at the constant curvature background is a sum over the charged sectors and
the planes of the quadratic forms of the plane operators**, for a finitely supported `Y` and `P`
containing every plaquette with a link in the support of `Y`. -/
theorem backgroundHessian_curvatureField {n : Type*} [Fintype n] [DecidableEq n] (τ : n → ℝ)
    {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b)
    {Y : LatticeLink (ι → ℤ) ι → selfAdjoint (Matrix n n ℂ)} (hY : (Function.support Y).Finite)
    (P : Finset (LatticePlaquette (ι → ℤ) ι))
    (hP : ∀ p ∉ P, Y ⟨p.site, p.dir1⟩ = 0 ∧ Y ⟨p.site + unitVec p.dir1, p.dir2⟩ = 0 ∧
      Y ⟨p.site + unitVec p.dir2, p.dir1⟩ = 0 ∧ Y ⟨p.site, p.dir2⟩ = 0) :
    backgroundHessian unitVec (curvatureField τ f) (reTrace n) P Y =
      ∑ j, ∑ k, ∑ μ, ∑ ν ∈ Finset.univ.filter (μ < ·),
        (MagneticKernel.pairing (sectorField Y j k)
          (planeKernel (chargePhase (τ j - τ k) f)
            (planePhase (τ j - τ k) ((τ j + τ k) / 2) (f μ ν)) (plaquetteShift μ ν)
            (plaquetteRow (τ j - τ k) f μ ν) (sectorField Y j k))).re := by
  rw [backgroundHessian_eq]
  simp_rw [neg_reTrace_plaquette_curvatureField τ f hf Y]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_eq_sum_tsum_plane P _ fun p hp ↦ ?_]
  · refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    split_ifs with h
    · have hamp (x : ι → ℤ) : plaquetteAmplitude τ f Y ⟨x, μ, ν, h⟩ j k = fun a ↦
          MagneticKernel.mono (chargePhase (τ j - τ k) f) (plaquetteShift μ ν a)
            (plaquetteRow (τ j - τ k) f μ ν a) (sectorField Y j k) x () :=
        funext (plaquetteAmplitude_eq_mono τ hf Y x h j k)
      simp_rw [sectorPhase_eq, hamp]
      rw [tsum_sectorForm_mono _ (chargePhase_self hf _) (finite_support_sectorField hY j k),
        pairing_planeKernel _ _ _ _ (finite_support_sectorField hY j k)]
      rfl
    · rfl
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hP p hp
    have hamp : plaquetteAmplitude τ f Y p j k = 0 := by
      funext a
      fin_cases a <;> simp [plaquetteAmplitude, h₁, h₂, h₃, h₄]
    simp [hamp, sectorForm]

/-! ### The Feynman operator of a sector -/

/-- **The Feynman operator of a sector** of charge `q` and mean charge `c`: the plane operators
of the planes `μ < ν` plus the gauge-fixing operator. -/
noncomputable def feynmanKernel (q c : ℝ) (f : ι → ι → ℝ) (C : (ι → ℤ) → ι → ℂ) :
    (ι → ℤ) → ι → ℂ :=
  ∑ μ, ∑ ν ∈ Finset.univ.filter (μ < ·), planeKernel (chargePhase q f) (planePhase q c (f μ ν))
    (plaquetteShift μ ν) (plaquetteRow q f μ ν) C + gaugeKernel (chargePhase q f) C

/-- **The symbol of the Feynman operator of a sector**: the sum of the symbols of its monomials. -/
noncomputable def feynmanKernelSymbol (q c : ℝ) (f : ι → ι → ℝ) (κ : ι → ℝ) : Matrix ι ι ℂ :=
  ∑ μ, ∑ ν ∈ Finset.univ.filter (μ < ·), planeKernelSymbol (chargePhase q f)
    (planePhase q c (f μ ν)) (plaquetteShift μ ν) (plaquetteRow q f μ ν) κ +
      gaugeKernelSymbol (chargePhase q f) κ

/-- **The Feynman-gauge form at the constant curvature background is a sum over the charged
sectors of the quadratic forms of the Feynman operators.** -/
theorem feynmanForm_curvatureField {n : Type*} [Fintype n] [DecidableEq n] (τ : n → ℝ)
    {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b)
    {Y : LatticeLink (ι → ℤ) ι → selfAdjoint (Matrix n n ℂ)} (hY : (Function.support Y).Finite)
    (P : Finset (LatticePlaquette (ι → ℤ) ι))
    (hP : ∀ p ∉ P, Y ⟨p.site, p.dir1⟩ = 0 ∧ Y ⟨p.site + unitVec p.dir1, p.dir2⟩ = 0 ∧
      Y ⟨p.site + unitVec p.dir2, p.dir1⟩ = 0 ∧ Y ⟨p.site, p.dir2⟩ = 0)
    (S : Finset (ι → ℤ))
    (hS : ∀ x ∉ S, backgroundDivergence unitVec (curvatureField τ f) Y x = 0) :
    feynmanForm unitVec (curvatureField τ f) (reTrace n) P S Y =
      ∑ j, ∑ k, (MagneticKernel.pairing (sectorField Y j k)
        (feynmanKernel (τ j - τ k) ((τ j + τ k) / 2) f (sectorField Y j k))).re := by
  rw [feynmanForm, backgroundHessian_curvatureField τ hf hY P hP,
    gaugeFixingForm_curvatureField τ hf hY S hS, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc := finite_support_sectorField hY j k
  rw [feynmanKernel, MagneticKernel.pairing_add hc, Complex.add_re,
    MagneticKernel.pairing_sum hc, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [MagneticKernel.pairing_sum hc, Complex.re_sum]

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] in
theorem hermPart_add (M N : Matrix ι ι ℂ) : hermPart (M + N) = hermPart M + hermPart N := by
  simp only [hermPart, conjTranspose_add, ← smul_add]
  congr 1
  abel

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] in
theorem hermPart_sum {β : Type*} (s : Finset β) (M : β → Matrix ι ι ℂ) :
    hermPart (∑ i ∈ s, M i) = ∑ i ∈ s, hermPart (M i) := by
  simp only [hermPart, conjTranspose_sum, ← Finset.smul_sum, ← Finset.sum_add_distrib]

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] in
/-- The gauge-fixing block is Hermitian. -/
theorem hermPart_gaugeBlock (q : ℝ) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (κ : ι → ℝ) :
    hermPart (gaugeBlock q f κ) = gaugeBlock q f κ := by
  ext ρ σ
  simp only [hermPart, Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, gaugeBlock,
    offGaugeTerm, hf σ ρ, smul_eq_mul, RCLike.star_def]
  simp only [← Complex.exp_conj, map_mul, map_add, map_sub, map_one, map_inv₀, map_div₀,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, Complex.ofReal_sub, mul_neg,
    neg_mul, neg_neg, sub_mul, Complex.exp_sub, Complex.exp_neg, neg_div]
  field_simp
  ring

/-- **The Hermitian part of the symbol of the Feynman operator of a sector is `gluonSymbol`.** -/
theorem hermPart_feynmanKernelSymbol (q c : ℝ) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b)
    (κ : ι → ℝ) : hermPart (feynmanKernelSymbol q c f κ) = gluonSymbol q c f κ := by
  rw [feynmanKernelSymbol, hermPart_add, hermPart_sum, gaugeKernelSymbol_chargePhase,
    hermPart_gaugeBlock q hf, ← sum_planeBlock_add_gaugeBlock q c hf κ]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [hermPart_sum]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  exact hermPart_planeKernelSymbol q c hf (Finset.mem_filter.1 hν).2.ne κ

end LatticeGauge
