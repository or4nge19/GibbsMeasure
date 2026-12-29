/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxShift

/-!
# A real shift of a plane past a box integrand that does not read it

QED3.tex 31a47c5:3804–3870 (eq:diag-contour-identity) for a REAL shift `u` of one coordinate
plane: if the box integrand `y` reads no link of the support of `u`, the contour shift leaves
`y` unchanged (`P^{(u)} = P`) and multiplies it by the fermion shift factor `V_u`,
`Z[Φ(F) y] = e^{‖du‖²/2} Z[Φ(F - i du) e^{i⟨du, F⟩} V_u y]`, on every torus injective on the box
and for every factor `Φ` entire and bounded on tubes. A curvature character `φ_β` rides inside
`Φ`: `φ_β(F - i du) = e^{⟨β, du⟩} φ_β(F)`, so the passenger exponent becomes `β + du`. This is the
step that moves the REAL link exponent `d*β` of a curvature character plane by plane
(eq:diag-outer-polynomial with `Ψ = 1`), the box formalism's integer shifts being `u = (2π/r) κ`.

* `AbelianGauge.boxIntegrand_eq_sum_linkChar_of_mem`: the pointwise character expansion of a box
  integrand with coefficients in the links of `Λ`, with exponents supported in `Λ`.
* `AbelianGauge.sum_boxPush_mul_boxPush_eq_zero`: torus readings of box cochains with disjoint
  supports have zero pairing.
* `AbelianGauge.chamberFunctional_boxIntegrand_realShift`: the real shift of one plane.
-/

@[expose] public section

noncomputable section

open CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm MeasureTheory

namespace AbelianGauge

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle) {r : ℝ}

omit [DecidableEq s] in
/-- **The pointwise character expansion of a box integrand reading the links of `Λ`**: on every
torus injective on the box, `y = ∑ᵢ χ_{kᵢ} Ψᵢ` at every configuration, `kᵢ` supported in `Λ`. -/
theorem boxIntegrand_eq_sum_linkChar_of_mem
    {Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)} (hΛ : ∀ b ∈ Λ, b.site ∈ B)
    {Q : Set (BoxSpinor B s ×ₗ Fin 2)}
    {y : ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ)}
    (hy : y ∈ boxFields B s Λ Q) :
    ∃ (N : ℕ) (k : Fin N → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ)
      (Ψ : Fin N → ExteriorAlgebra ℂ (BoxSpinor B s ×ₗ Fin 2 → ℂ)),
      (∀ i, k i ∈ supportedIn Λ) ∧
      ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X] (p : (Fin (n + 1) → ℤ) →+ X),
        Set.InjOn p B → ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
          boxIntegrand p (mapRingHom (BoxLinks n r Λ).subtype y) c =
            ∑ i, linkChar p r (boxPush B p (k i)) c •
              map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p)) (Ψ i) := by
  classical
  have hK : ∀ f : BoxLinks n r Λ, (fun c ↦ ((coeffEval (AddMonoidHom.id _) r (BoxCoeff n r)
      c).comp (BoxLinks n r Λ).subtype) f) ∈
        Submodule.span ℂ (boxChar B '' (supportedIn Λ : Set _)) := fun f ↦
    mem_span_boxChar hΛ ((mem_linkSubring _ r).1 f.2)
  have hexp := exists_mapRingHom_eq_sum_char (I := BoxSpinor B s ×ₗ Fin 2)
    (R₀ := BoxLinks n r Λ) (boxChar (r := r) B) boxChar_zero boxChar_add
    (fun c ↦ (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) c).comp
      (BoxLinks n r Λ).subtype) (supportedIn Λ) hK (Q := Q) (y := y) hy
  refine hexp.elim fun N h ↦ h.elim fun k h ↦ h.elim fun Ψ h ↦
    ⟨N, k, Ψ, h.1, fun X _ _ _ p hp c ↦ ?_⟩
  rw [boxIntegrand, mapRingHom_mapRingHom, h.2.2 (torusComap p c), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, ← linkChar_boxPush p hp]

omit [Fintype s] [DecidableEq s] in
/-- **Torus readings of box cochains with disjoint supports have zero pairing.** -/
theorem sum_boxPush_mul_boxPush_eq_zero {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    {p : (Fin (n + 1) → ℤ) →+ X} (hp : Set.InjOn p B)
    (k : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ)
    (u : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) (h : ∀ b, k b ≠ 0 → u b = 0) :
    ∑ b, ((boxPush B p k b : ℤ) : ℝ) * boxPush B p u b = 0 := by
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hb : ∃ x ∈ B, p x = b.site
  · obtain ⟨x, hx, hxb⟩ := hb
    rw [boxPush_apply_of_mem hp k hx b hxb.symm, boxPush_apply_of_mem hp u hx b hxb.symm]
    by_cases hk : k ⟨x, b.dirs⟩ = 0
    · simp [hk]
    · simp [h _ hk]
  · push Not at hb
    simp [boxPush_apply_of_forall u hb]

omit [Fintype s] [DecidableEq s] in
/-- The scalar bookkeeping of a real shift: `∑ᵢ Φ (a e) (V χᵢ Ψᵢ) = a ((Φ e) (V ∑ᵢ χᵢ Ψᵢ))`. -/
theorem sum_smul_smul_mul_smul {ι A : Type*} [Ring A] [Algebra ℂ A] (S : Finset ι) (a e Φ : ℂ)
    (V : A) (χ : ι → ℂ) (Ψ : ι → A) :
    ∑ i ∈ S, Φ • ((a * e) • (V * (χ i • Ψ i))) = a • ((Φ * e) • (V * ∑ i ∈ S, χ i • Ψ i)) := by
  rw [Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, smul_smul]
  congr 1
  ring

/-- **A real shift of one plane past a box integrand that does not read it** (QED3.tex
31a47c5:3804–3870, eq:diag-contour-identity with `P^{(u)} = P`, eq:diag-outer-polynomial): for a
real cochain `u` on the spatial links of the plane `x_μ = m`, deep in the box, and a box integrand
`y` whose coefficients read only links of `Λ` where `u = 0`, on every torus injective on the box
(background agreeing with `τ₀` on its links) and for every `Φ` entire and bounded on tubes,
`Z[Φ(F) y] = e^{‖du‖²/2} Z[Φ(F - i du) e^{i⟨du, F⟩} V_u y]`, `V_u` the box fermion shift factor
`boxShiftExp` (with `q = 2π/r`). -/
theorem chamberFunctional_boxIntegrand_realShift [LinearOrder (BoxSpinor B s)] (hn : 0 < n)
    {Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)} (hΛ : ∀ b ∈ Λ, b.site ∈ B)
    {Q : Set (BoxSpinor B s ×ₗ Fin 2)}
    {y : ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ)}
    (hy : y ∈ boxFields B s Λ Q) {μ : Fin (n + 1)} {m : ℤ}
    {Λu : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)}
    {u : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ} (hΛu : ∀ b ∉ Λu, u b = 0)
    (hu : ∀ b, u b ≠ 0 → b.site μ = m ∧ (linkEquiv.symm b).2 ≠ μ ∧ IsInnerIn B 2 b.site)
    (hdisj : ∀ b ∈ Λ, u b = 0)
    {X : Type} [AddCommGroup X] [Fintype X] [DecidableEq X]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] {p : (Fin (n + 1) → ℤ) →+ X}
    {τ : CubicalCell X (Fin (n + 1)) 1 → Circle} (hp : Set.InjOn p B)
    (hτ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site ∈ B →
      τ ⟨p b.site, b.dirs⟩ = τ₀ b) (hr : 0 < r)
    {Φ : (CubicalCell X (Fin (n + 1)) 2 → ℂ) → ℂ} (hΦ : Differentiable ℂ Φ)
    (hΦb : ∀ κ : ℝ, ∃ C, ∀ F : CubicalCell X (Fin (n + 1)) 2 → ℂ, (∀ σ, |(F σ).im| ≤ κ) →
      ‖Φ F‖ ≤ C) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ)) •
        boxIntegrand p (mapRingHom (BoxLinks n r Λ).subtype y) c) =
      (Real.exp ((∑ σ, coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p u) σ ^ 2) / 2) :
          ℂ) *
        chamberFunctional p γ w ρ M τ r (fun c ↦
          (Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ) -
              ((coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p u) σ : ℝ) : ℂ) *
                Complex.I) *
            Complex.exp (Complex.I * ∑ σ, ((coboundary (fun ν ↦ p (Pi.single ν 1)) 1
              (boxPush B p u) σ : ℝ) : ℂ) * (fieldStrength _ r 1 c σ : ℂ))) •
          boxIntegrand p (mapRingHom (BoxLinks n r Λu).subtype
            (boxShiftExp γ w ρ τ₀ r (B := B) (2 * Real.pi / r) hΛu) *
              mapRingHom (BoxLinks n r Λ).subtype y) c) := by
  classical
  refine (boxIntegrand_eq_sum_linkChar_of_mem hΛ hy).elim fun N h ↦ h.elim fun k h ↦
    h.elim fun Ψ h ↦ ?_
  have hpt := h.2 X p hp
  -- the electric plaquettes of the shifted links
  refine (⟨_, rfl⟩ : ∃ S : Finset (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1),
      S = ((B ×ˢ (Finset.univ : Finset (Fin (n + 1)))).image linkEquiv).filter
        (fun b ↦ b.site μ = m ∧ (linkEquiv.symm b).2 ≠ μ ∧ IsInnerIn B 1 b.site)).elim
    fun S hSdef ↦ ?_
  have hS : ∀ b ∈ S, (linkEquiv.symm b).2 ≠ μ ∧ IsInnerIn B 1 b.site := fun b hb ↦ by
    rw [hSdef] at hb
    exact ⟨(Finset.mem_filter.1 hb).2.2.1, (Finset.mem_filter.1 hb).2.2.2⟩
  have hS' : ∀ b ∈ S, ∀ b' ∈ S, b'.site ≠ b.site + Pi.single μ 1 := fun b hb b' hb' h' ↦ by
    rw [hSdef] at hb hb'
    have h1 := (Finset.mem_filter.1 hb).2.1
    have h2 := (Finset.mem_filter.1 hb').2.1
    have h3 := congrFun h' μ
    simp only [Pi.add_apply, Pi.single_eq_same] at h3
    omega
  refine (exists_plaquette_boxLinks (p := p) hp hn μ S hS hS').elim fun σS h' ↦
    h'.elim fun sS hσS ↦ ?_
  have hu' : ∀ b ∉ S.image (fun b ↦ (⟨p b.site, b.dirs⟩ : CubicalCell X (Fin (n + 1)) 1)),
      boxPush B p u b = 0 := by
    intro b hb
    by_contra hne
    obtain ⟨x, hx, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hxB, hxb⟩ := Finset.mem_filter.1 hx
    obtain ⟨hh, hdir, hin⟩ := hu _ hxne
    refine hb (Finset.mem_image.2 ⟨⟨x, b.dirs⟩, ?_, CubicalCell.ext hxb rfl⟩)
    rw [hSdef]
    exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨linkEquiv.symm ⟨x, b.dirs⟩,
      Finset.mem_product.2 ⟨hxB, Finset.mem_univ _⟩, linkEquiv.apply_symm_apply _⟩, hh, hdir,
        hin.mono (by norm_num)⟩
  have key := chamberFunctional_outer p γ w ρ M τ hr (fun i ↦ boxPush B p (k i))
    (fun i ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p)) (Ψ i)) (fun _ ↦ σS)
    (fun _ ↦ sS) (fun _ ↦ hσS.1) (fun _ ↦ hσS.2) (fun _ ↦ boxPush B p u) (fun _ ↦ hu') hΦ hΦb
  -- each outer polynomial is `e^{‖du‖²/2} e^{i⟨du, F⟩} V_u χ Ψ`: no exponent of `y` meets `u`
  have hoP (i : Fin N) (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      outerPolynomial p γ w ρ τ (boxPush B p (k i))
        (map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p)) (Ψ i)) (boxPush B p u) c =
      ((Real.exp ((∑ σ, coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p u) σ ^ 2) / 2) :
          ℂ) * Complex.exp (Complex.I * ∑ σ, ((coboundary (fun ν ↦ p (Pi.single ν 1)) 1
            (boxPush B p u) σ : ℝ) : ℂ) * (fieldStrength _ r 1 c σ : ℂ))) •
        (IsNilpotent.exp (-gaussianForm (shiftMatrix p γ w ρ
          (fun b ↦ (((τ * linkField c) b : Circle) : ℂ))
            (shiftField (2 * Real.pi / r) (boxPush B p u)))) *
          (linkChar p r (boxPush B p (k i)) c •
            map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p)) (Ψ i))) := by
    rw [outerPolynomial, sum_boxPush_mul_boxPush_eq_zero hp (k i) u fun b hb ↦
      hdisj b (by by_contra h'; exact hb (h.1 i b h')), mul_zero, add_zero]
  have hV (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      boxIntegrand p (mapRingHom (BoxLinks n r Λu).subtype
          (boxShiftExp γ w ρ τ₀ r (B := B) (2 * Real.pi / r) hΛu) *
            mapRingHom (BoxLinks n r Λ).subtype y) c =
        IsNilpotent.exp (-gaussianForm (shiftMatrix p γ w ρ
          (fun b ↦ (((τ * linkField c) b : Circle) : ℂ))
            (shiftField (2 * Real.pi / r) (boxPush B p u)))) *
          ∑ i, linkChar p r (boxPush B p (k i)) c •
            map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p)) (Ψ i) := by
    exact (boxIntegrand_mul p _ _ c).trans (congrArg₂ (· * ·)
      (boxIntegrand_boxShiftExp γ w ρ hp hτ (2 * Real.pi / r) hΛu (fun b hb ↦ (hu b hb).2.2) c)
      (hpt c))
  have hint (i : Fin N) : Integrable (fun c ↦ berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
      (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) *
        (Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ) -
          ((coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p u) σ : ℝ) : ℂ) *
            Complex.I) • outerPolynomial p γ w ρ τ (boxPush B p (k i))
              (map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p)) (Ψ i)) (boxPush B p u) c)))
        (maxwellMeasure p r) := by
    obtain ⟨C, hC⟩ := exists_norm_comp_sub_mul_I_le hΦb
      (coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p u)) 0
    have hm : Measurable fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
        Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ) -
          ((coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p u) σ : ℝ) : ℂ) * Complex.I) :=
      (differentiable_comp_sub_mul_I hΦ _).continuous.measurable.comp
        (measurable_fieldStrength_complex p)
    have heq : (fun c ↦ berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
        (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) *
          (Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ) -
            ((coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p u) σ : ℝ) : ℂ) *
              Complex.I) • outerPolynomial p γ w ρ τ (boxPush B p (k i))
                (map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p)) (Ψ i)) (boxPush B p u) c))) =
        fun c ↦ Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ) -
          ((coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p u) σ : ℝ) : ℂ) * Complex.I) *
            berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
              (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) *
                outerPolynomial p γ w ρ τ (boxPush B p (k i))
                  (map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p)) (Ψ i)) (boxPush B p u) c) :=
      funext fun c ↦ by rw [mul_smul_comm, map_smul, smul_eq_mul]
    rw [heq]
    exact (integrable_berezin_outerPolynomial p γ w ρ M τ hr _ _ _).bdd_mul
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun c ↦ hC _ fun σ ↦ by simp)
  have hsum : (fun c ↦ ∑ i, Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ) -
      ((coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p u) σ : ℝ) : ℂ) * Complex.I) •
        outerPolynomial p γ w ρ τ (boxPush B p (k i))
          (map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p)) (Ψ i)) (boxPush B p u) c) =
      (Real.exp ((∑ σ, coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p u) σ ^ 2) / 2) :
          ℂ) • fun c ↦
          (Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ) -
              ((coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p u) σ : ℝ) : ℂ) *
                Complex.I) *
            Complex.exp (Complex.I * ∑ σ, ((coboundary (fun ν ↦ p (Pi.single ν 1)) 1
              (boxPush B p u) σ : ℝ) : ℂ) * (fieldStrength _ r 1 c σ : ℂ))) •
          boxIntegrand p (mapRingHom (BoxLinks n r Λu).subtype
            (boxShiftExp γ w ρ τ₀ r (B := B) (2 * Real.pi / r) hΛu) *
              mapRingHom (BoxLinks n r Λ).subtype y) c := by
    funext c
    rw [Pi.smul_apply, hV c]
    exact (Finset.sum_congr rfl fun i _ ↦ congrArg (HSMul.hSMul _) (hoP i c)).trans
      (sum_smul_smul_mul_smul _ _ _ _ _ _ _)
  refine ((congrArg (chamberFunctional p γ w ρ M τ r) (funext fun c ↦ by rw [hpt c])).trans
    key).trans ?_
  refine (chamberFunctional_sum p γ w ρ M τ r Finset.univ (fun i c ↦
    Φ (fun σ ↦ (fieldStrength _ r 1 c σ : ℂ) -
      ((coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p u) σ : ℝ) : ℂ) * Complex.I) •
        outerPolynomial p γ w ρ τ (boxPush B p (k i))
          (map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p)) (Ψ i)) (boxPush B p u) c)
    fun i _ ↦ hint i).symm.trans ?_
  exact (congrArg (chamberFunctional p γ w ρ M τ r) hsum).trans
    (chamberFunctional_smul p γ w ρ M τ r _ _)

end AbelianGauge
