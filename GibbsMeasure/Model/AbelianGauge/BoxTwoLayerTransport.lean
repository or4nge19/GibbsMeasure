/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxTwoLayerCover
public import GibbsMeasure.Model.AbelianGauge.BoxCharacterIsometry

/-!
# The two-layer terms of a reduced curvature character on the cover, transported

QED3.tex 31a47c5:3986–4024 and :4076–4084: the terms `φ_χ x.1` of the reduction
`Y_P = K ∑_x e^{⟨χ, dₓ⟩} φ_χ x.1` of a curvature character (`exists_charTwoLayer_forall_isometry`,
`χ = β + dU`) are, on every torus injective on the box and for every covering trivialization `b`
equal to `1` on the box, the cover readings `ι_{p, b} P_x` of polynomials `P_x` in the class over
which the two-layer principle quantifies; transported by a lattice isometry `g` with a linear spin
intertwiner `(S, S')` they are the cover readings of the LINEAR transports `ℓ_{g, S, S'} P_x`.
This is the box→cover step of the linear route to the reflection identity of the curvature
characters (the input of `diag_two_layer_principle_linear`).

* `AbelianGauge.site_mem_of_coboundary_ne_zero`, `boxCharExp_eq_boxPush`: the reduced exponent
  read on a torus injective on the box is the torus reading of the plaquette exponent `β + dU`.
* `AbelianGauge.sum_char_smul_basis_add_mul_coboundary`: a polynomial of the class `𝒫`
  (`d*δ_a = q 𝔮(Ψ_a)`, `r q = 2π`) is invariant under the integer gauges `Â ↦ Â + r dl`.
* `AbelianGauge.coverTwist_liftRead_obsIsometry_eq_isometryPull`: for an observable invariant under
  the integer gauges, the cover reading of `ℓ_{g, S, S'} F` on `p` is the transport
  (`isometryPull`) of the cover reading of `F` on the reflected torus with the trivialization
  `b ∘ g` (`coverTwist_liftRead_obsIsometry` with the integer-gauge invariance in place of
  `boxObs`).
* `AbelianGauge.exists_twoLayerTerm_eq_cover`: the statement, on every torus and for every `g`.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm RandomField ExteriorAlgebra Function

namespace AbelianGauge

/-! ### The reduced exponent on a torus -/

section Exponent

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)}

/-- **The curl of a link cochain based at depth `1` in the box is based in the box.** -/
theorem site_mem_of_coboundary_ne_zero {R : Type*} [CommRing R]
    {U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → R}
    (hU : ∀ b, U b ≠ 0 → IsInnerIn B 1 b.site) {σ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2}
    (hσ : coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 U σ ≠ 0) :
    σ.site ∈ B := by
  obtain ⟨⟨y, ⟨μ, ν⟩, h⟩, rfl⟩ := plaquetteEquiv.surjective σ
  rw [coboundary_one_apply _ _ h] at hσ
  change y ∈ B
  by_contra hy
  apply hσ
  have h0 : ∀ z ν', (∀ i, |y i - z i| ≤ 1) → U (linkEquiv (z, ν')) = 0 := fun z ν' hz ↦ by
    by_contra hne
    have hm := (hU _ hne) (y - z) fun i ↦ by simpa using hz i
    exact hy (by simpa using hm)
  rw [h0 y μ (fun i ↦ by simp), h0 y ν (fun i ↦ by simp),
    h0 _ ν (fun i ↦ by simpa using abs_single_le μ i),
    h0 _ μ (fun i ↦ by simpa using abs_single_le ν i)]
  ring

variable {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]

/-- **The reduced exponent read on a torus injective on the box** is the torus reading of the
plaquette exponent `β + dU` of `ℤ^{n+1}` (`coboundary_boxPush`). -/
theorem boxCharExp_eq_boxPush (p : (Fin (n + 1) → ℤ) →+ X) (hp : Set.InjOn p B)
    (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ)
    {U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hU : ∀ b, U b ≠ 0 → IsInnerIn B 1 b.site) :
    boxCharExp B p β U = Finsupp.equivFunOnFinite.symm (boxPush B p
      (β + coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 U)) := by
  rw [boxCharExp, boxPush_add]
  congr 1
  funext σ
  rw [Pi.add_apply, coboundary_boxPush hp hU σ]

end Exponent

/-! ### The integer gauges and the linear transport -/

section Gauge

variable {n : ℕ} {s : Type*} [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]

/-- **A polynomial of the class `𝒫` is invariant under the integer gauges**: for `r q = 2π` and
`d*δ_a = q 𝔮(Ψ_a)` (pairing form), `Y(Â + r dl) = Y(Â)` for every integer gauge `l` (the phase
`e^{i r ⟨δ_a, dl⟩} = e^{2πi ⟨l, 𝔮(Ψ_a)⟩} = 1`). -/
theorem sum_char_smul_basis_add_mul_coboundary {q r : ℝ} (hrq : r * q = 2 * Real.pi) {ι : Type*}
    (I : Finset ι) (bY : ι → ℂ) (δ : ι → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℝ)
    (Ψs : ι → Finset (CoverGen n s))
    (hgi : ∀ a ∈ I, ∀ l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ,
      pairing (δ a) (coboundary (fun i ↦ Pi.single i 1) 0 l) = q * chargePairing l (Ψs a))
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℤ) :
    ∑ a ∈ I, bY a • (char (δ a) (Â + fun b ↦ r * coboundary (fun i ↦ Pi.single i 1) 0 l b) •
      (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
        (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψs a)) =
      ∑ a ∈ I, bY a • (char (δ a) Â • (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
        (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψs a)) := by
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hs : ∀ i : Fin 2, ((![1, -1] i : ℤ) : ℝ) = ![1, -1] i := fun i ↦ by
    fin_cases i <;> simp
  set N : ℤ := ∑ g ∈ Ψs a, ![1, -1] (ofLex g).2 * l (vertexEquiv (ofLex g).1.1.1) with hN
  have hl' : coboundary (fun i ↦ Pi.single i 1) 0 (fun v ↦ (l v : ℝ)) =
      fun b ↦ ((coboundary (fun i ↦ Pi.single i 1) 0 l b : ℤ) : ℝ) :=
    coboundary_map (Int.castRingHom ℝ) l
  have hch : chargePairing (fun v ↦ (l v : ℝ)) (Ψs a) = (N : ℝ) := by
    rw [chargePairing, hN]
    push_cast
    simp only [hs]
  have hpair : pairing (δ a) (fun b ↦ r * ((coboundary (fun i ↦ Pi.single i 1) 0 l b : ℤ) : ℝ)) =
      2 * Real.pi * (N : ℝ) := by
    have e : (fun b ↦ r * ((coboundary (fun i ↦ Pi.single i 1) 0 l b : ℤ) : ℝ)) =
        r • coboundary (fun i ↦ Pi.single i 1) 0 (fun v ↦ (l v : ℝ)) := by
      rw [hl']
      rfl
    rw [e, pairing_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum]
    rw [← pairing_apply, hgi a ha, ← mul_assoc, hrq, hch]
  have hadd : pairing (δ a)
      (Â + fun b ↦ r * ((coboundary (fun i ↦ Pi.single i 1) 0 l b : ℤ) : ℝ)) =
      pairing (δ a) Â +
        pairing (δ a) (fun b ↦ r * ((coboundary (fun i ↦ Pi.single i 1) 0 l b : ℤ) : ℝ)) := by
    simp only [pairing_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hexp : Complex.exp (((2 * Real.pi * (N : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show (((2 * Real.pi * (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      (N : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I N
  rw [char_apply, char_apply, hadd, hpair, Complex.ofReal_add, add_mul, Complex.exp_add, hexp,
    mul_one]

variable {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype s]

omit [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The cover reading of a linear transport is the transported cover reading**: for an
observable `F` of the cover invariant under the integer gauges `Â ↦ Â + r dl`, on the torus `p`,
`ι_{p, b}(ℓ_{g, S, S'} F) = isometryPull g S S' (ι_{p ∘ R, b ∘ g} F)`, the reading on the
reflected torus transported by `g` (`coverTwist_liftRead_obsIsometry` at the torus isometry of `g`,
with the integer-gauge invariance of `F` in place of `F ∈ boxObs`). -/
theorem coverTwist_liftRead_obsIsometry_eq_isometryPull (p : (Fin (n + 1) → ℤ) →+ X)
    (g : AffineSignedPerm (Fin (n + 1))) {r : ℝ} (hr : r ≠ 0)
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (hF : ∀ Â (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℤ),
      F (Â + fun b ↦ r * coboundary (fun i ↦ Pi.single i 1) 0 l b) = F Â)
    (S S' : Matrix s s ℂ) (b : (Fin (n + 1) → ℤ) → Circle) :
    (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      coverTwist p b (liftRead p (obsIsometry g S S' F) c)) =
      isometryPull r p g S S' (fun c ↦ coverTwist (reflectedTorus p g) (fun v ↦ b (g • v))
        (liftRead (reflectedTorus p g) F c)) := by
  funext c
  have h1 : liftRead p (obsIsometry g S S' F) c = ExteriorAlgebra.map (coverIsometry g S S')
      (F (fieldPull g 1 (Classical.epsilon (IsLiftOn p c Set.univ Set.univ)))) := rfl
  rw [isometryPull, h1, liftRead_eq hr hF ((isLiftOn_epsilon p c).pullbackConfig_fieldPull
    (torusIsometry p g) (torusIsometry_apply p g) rfl rfl),
    coverTwist_map_coverIsometry (torusIsometry p g) (torusIsometry_apply p g)
      (signedPerm_torusIsometry p g)]

end Gauge

/-! ### The two-layer terms on the cover -/

section Terms

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **The two-layer terms of a reduced curvature character are cover readings of polynomials of
`𝒫₁(c)`, on every torus and transported by every lattice isometry** (QED3.tex 31a47c5:3420–3443,
3986–4024, 4076–4084): let `x.1 = Y` be a two-layer box integrand at the link plane
`c = {x_μ = h + ½}` at depth `D ≥ 1` and `χ = β + dU` a reduced exponent with `β`, `dU` based in
the box (`U` at depth `1`) and `d*χ` on the slab links of `h, h + 1` (the data of
`exists_charTwoLayer_forall_isometry`, `h = lo + 1 + d`). There is `P = ∑_u b_u e^{i⟨δ_u, Â⟩} Ψ_u`
meeting the three hypotheses of `diag_two_layer_principle` at `(ν, t₀) = (μ, h)` (gauge
`d*δ_u = q 𝔮(Ψ_u)`, supports, crossing ends), with fields over `B`, such that
* on every torus `p` injective on `B`, for every covering trivialization `b` equal to `1` on `B`,
  every background, real tilt and `t`: `μ^t(φ_χ Y) = μ^t(ι_{p, b} P)`;
* for every lattice isometry `g` with a linear spin intertwiner `(S, S')` (`S S' = 1`,
  `S γ_v S' = γ_{g.right v}`), on every torus `p` injective on `g B`, for every `b` equal to `1` on
  `g B`: `μ^t((φ_χ Y)^g) = μ^t(ι_{p, b}(ℓ_{g, S, S'} P))`, `(·)^g = isometryPull r p g S S'` the
  transport of the term read on the reflected torus (`tiltedValue_pullback`,
  `coverTwist_liftRead_obsIsometry_eq_isometryPull`).
The torus and the trivialization are arbitrary: on `D_i` this applies to every covering
presentation eventually trivial on finite sets (`exists_diagTorus_presentations`). -/
theorem exists_twoLayerTerm_eq_cover {q r : ℝ}
    (hrq : r * q = 2 * Real.pi) (hr : 0 < r) {μ : Fin (n + 1)} {h : ℤ} {D D' : ℕ} (hD : 1 ≤ D)
    (hDD' : D ≤ D') {β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ}
    {U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hβ : ∀ σ, β σ ≠ 0 → σ.site ∈ B) (hU : ∀ b, U b ≠ 0 → IsInnerIn B 1 b.site)
    (hδ : ∀ b, codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
      (β + coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 U) b ≠ 0 →
        b ∈ boxSlabLinks B μ h 1 D')
    {Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    (hY : IsBoxTwoLayer B s μ h D Y) :
    ∃ (N : ℕ) (bY : Fin N → ℂ) (δ : Fin N → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 →₀ ℝ)
      (Ψ : Fin N → Finset (CoverGen n s)),
      (∀ u l, pairing (δ u) (coboundary (fun i ↦ Pi.single i 1) 0 l) =
        q * chargePairing l (Ψ u)) ∧
      (∀ u, ∀ b ∈ (δ u).support, ∃ (x : Fin (n + 1) → ℤ) (μ' : Fin (n + 1)),
        b = linkEquiv (x, μ') ∧ ((x μ = h ∨ x μ = h + 1) ∧ μ' ≠ μ ∨ x μ = h ∧ μ' = μ)) ∧
      (∀ u, ∀ g ∈ Ψ u, ∃ (x : Fin (n + 1) → ℤ) (r' : SignedPerm (Fin (n + 1))) (α : s)
        (e : Fin 2), x μ = h ∧ r'.left μ = 1 ∧ r'.right 0 = μ ∧
          (g = toLex (((x, r'), α), e) ∨
            g = toLex ((chamberNeighbor (AddMonoidHom.id _) (x, r') (Fin.last (n + 1)), α), e))) ∧
      (∀ u, ∀ g ∈ Ψ u, (ofLex g).1.1.1 ∈ B) ∧
      (∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
        [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
        (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)
        (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ)) (t : ℝ)
        (b : (Fin (n + 1) → ℤ) → Circle), Set.InjOn p B → (∀ v ∈ B, b v = 1) →
        tiltedValue p γ w ρ M τ r cV t (fun c ↦
            char (boxCharExp B p β U) (fieldStrength _ r 1 c) • boxIntegrand p Y c) =
          tiltedValue p γ w ρ M τ r cV t (fun c ↦ coverTwist p b (liftRead p (fun Â ↦
            ∑ u, bY u • (char (δ u) Â • (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
              (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψ u))) c))) ∧
      ∀ (g : AffineSignedPerm (Fin (n + 1))) {S S' : Matrix s s ℂ}, S * S' = 1 →
        (∀ v, S * spinMatrix γ v * S' = spinMatrix γ (g.right • v)) →
        ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
          [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
          (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)
          (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ)) (t : ℝ)
          (b : (Fin (n + 1) → ℤ) → Circle),
          Set.InjOn p ((g • ·) '' (B : Set (Fin (n + 1) → ℤ))) → (∀ v ∈ B, b (g • v) = 1) →
          tiltedValue p γ w ρ M τ r cV t (isometryPull r p g S S' (fun c ↦
              char (boxCharExp B (reflectedTorus p g) β U) (fieldStrength _ r 1 c) •
                boxIntegrand (reflectedTorus p g) Y c)) =
            tiltedValue p γ w ρ M τ r cV t (fun c ↦ coverTwist p b (liftRead p
              (obsIsometry g S S' (fun Â ↦ ∑ u, bY u • (char (δ u) Â •
                (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
                  (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψ u)))) c)) := by
  classical
  have hχ : ∀ σ, (β + coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
      1 U) σ ≠ 0 → σ.site ∈ B := fun σ hσ ↦ by
    by_cases h0 : β σ = 0
    · rw [Pi.add_apply, h0, zero_add] at hσ
      exact site_mem_of_coboundary_ne_zero hU hσ
    · exact hβ σ h0
  refine (hY.exists_char_smul_eq_polynomial γ w ρ M hrq hD hχ fun b hb ↦
    boxSlabLinks_mono hDD' (hδ b hb)).elim fun N h ↦ h.elim fun bY h ↦ h.elim fun δ h ↦
      h.elim fun Ψ h ↦ ?_
  have hgi := h.1
  have hsupp := h.2.1
  have hlab := h.2.2.1
  have hsite := h.2.2.2.1
  have hT := h.2.2.2.2
  have hfirst : ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
      [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
      (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)
      (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ)) (t : ℝ)
      (b : (Fin (n + 1) → ℤ) → Circle), Set.InjOn p B → (∀ v ∈ B, b v = 1) →
      tiltedValue p γ w ρ M τ r cV t (fun c ↦
          char (boxCharExp B p β U) (fieldStrength _ r 1 c) • boxIntegrand p Y c) =
        tiltedValue p γ w ρ M τ r cV t (fun c ↦ coverTwist p b (liftRead p (fun Â ↦
          ∑ u, bY u • (char (δ u) Â • (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
            (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψ u))) c)) := by
    intro X _ _ _ _ p τ cV t b hp hb
    have hE := hT X p τ hp hr
      (fun F ↦ NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cV) F)
      ((NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
        cV)).continuous.measurable.comp measurable_fieldStrength)
      ⟨_, fun c ↦ BoundedContinuousFunction.norm_coe_le_norm _ _⟩
    unfold tiltedValue
    congr 1
    rw [boxCharExp_eq_boxPush p hp β hU]
    refine (congrArg (chamberFunctional p γ w ρ M τ r) (funext fun c ↦ ?_)).trans
      (hE.trans (congrArg (chamberFunctional p γ w ρ M τ r) (funext fun c ↦ ?_)))
    · rw [smul_smul]
    · simp only [liftRead]
      rw [coverTwist_sum_smul_char_smul_basis p hb bY δ Ψ hsite]
  refine ⟨N, bY, δ, Ψ, hgi, fun u b hb ↦ exists_linkEquiv_of_mem_boxSlabLinks (hsupp u b hb),
    hlab, hsite, hfirst, ?_⟩
  intro g S S' hSS' hS X _ _ _ _ p τ cV t b hp hb
  have hS' : ∀ v, S * spinMatrix γ v * S' =
      spinMatrix γ ((torusIsometry p g).signedPerm • v) := fun v ↦ by
    rw [signedPerm_torusIsometry]
    exact hS v
  have e1 := (torusIsometry p g).tiltedValue_pullback w ρ M τ hr hSS' hS' cV t
    (fun c ↦ char (boxCharExp B (reflectedTorus p g) β U) (fieldStrength _ r 1 c) •
      boxIntegrand (reflectedTorus p g) Y c)
  have e2 := (torusIsometry p g).tiltedValue_pullback w ρ M τ hr hSS' hS' cV t
    (fun c ↦ coverTwist (reflectedTorus p g) (fun v ↦ b (g • v))
      (liftRead (reflectedTorus p g) (fun Â ↦ ∑ u, bY u • (char (δ u) Â •
        (Finsupp.basisSingleOne : Module.Basis (CoverGen n s) ℂ
          (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψ u))) c))
  have e3 := coverTwist_liftRead_obsIsometry_eq_isometryPull p g hr.ne'
    (F := fun Â ↦ ∑ u, bY u • (char (δ u) Â • (Finsupp.basisSingleOne :
      Module.Basis (CoverGen n s) ℂ (CoverGen n s →₀ ℂ)).ExteriorAlgebra (Ψ u)))
    (fun Â l ↦ sum_char_smul_basis_add_mul_coboundary hrq Finset.univ bY δ Ψ
      (fun u _ l ↦ hgi u l) Â l) S S' b
  rw [e3]
  exact e1.symm.trans ((hfirst X (reflectedTorus p g) (pullbackLinkField (torusIsometry p g) τ)
    ((torusIsometry p g).tiltPull 2 cV) t (fun v ↦ b (g • v)) (injOn_reflectedTorus hp) hb).trans
      e2)

end Terms

/-! ### A witness at the reduction of a plaquette character -/

open Matrix in
/-- **The two-layer terms on the cover are not void**: on `ℤ³` (normal direction `0`), for the
Pauli doubling and every box `B` containing the cube `[-28, 28]³` (e.g. that cube), the unit
exponent `β` of the plaquette `(0; 0, 1)` meets the hypothesis on `β` of the exact expansion
`exists_chamberFunctional_char_eq_sum_twoLayer` at `lo = 0`, `d = N₂ = 0`, `D = 1`; its link
cochain `U` and its two-layer terms `L` meet every hypothesis of `exists_twoLayerTerm_eq_cover` at
`(μ, h) = (0, 1)`, `D = 1`, `D' = 22`, and the real shift is NONZERO, `U ≠ 0` (`d*β = -1` at the
link `0 → e₁` of the plane `0`, outside the slab of the planes `1, 2`, as in
`exists_charTwoLayer_witness_three`). -/
theorem exists_twoLayerTerm_witness {r : ℝ} {B : Finset (Fin (2 + 1) → ℤ)}
    (hB : ∀ x : Fin (2 + 1) → ℤ, (∀ i, |x i| ≤ 28) → x ∈ B)
    [LinearOrder (BoxSpinor B (Fin 2 ⊕ Fin 2))] {w : Fin 4 → ℝ} (hw : ∀ i, w i ≠ 0) {ρ : ℝ}
    (hρ : ρ ^ 2 ≠ 1) (M : ℝ) :
    ∃ (U : CubicalCell (Fin (2 + 1) → ℤ) (Fin (2 + 1)) 1 → ℝ)
      (L : List (ExteriorAlgebra (BoxCoeff 2 r)
          (BoxSpinor B (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → BoxCoeff 2 r) ×
        (CubicalCell (Fin (2 + 1) → ℤ) (Fin (2 + 1)) 1 → ℤ))),
      U ≠ 0 ∧
      (∀ σ, (Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) (1 : ℝ) :
        CubicalCell (Fin (2 + 1) → ℤ) (Fin (2 + 1)) 2 → ℝ) σ ≠ 0 → σ.site ∈ B) ∧
      (∀ b, U b ≠ 0 → IsInnerIn B 1 b.site) ∧
      (∀ b, codiff (fun ν ↦ (AddMonoidHom.id (Fin (2 + 1) → ℤ)) (Pi.single ν 1)) 1
        (Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) (1 : ℝ) +
          coboundary (fun ν ↦ (AddMonoidHom.id (Fin (2 + 1) → ℤ)) (Pi.single ν 1)) 1 U) b ≠ 0 →
            b ∈ boxSlabLinks B 0 1 1 22) ∧
      ∀ x ∈ L, IsBoxTwoLayer B (Fin 2 ⊕ Fin 2) 0 1 1 x.1 := by
  have hd : codiff (fun ν ↦ (AddMonoidHom.id (Fin (2 + 1) → ℤ)) (Pi.single ν 1)) 1
      (Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) (1 : ℝ)) (linkEquiv (0, 1)) = -1 := by
    change totalCodiff (fun ν ↦ (AddMonoidHom.id (Fin (2 + 1) → ℤ)) (Pi.single ν 1))
      (extend 2 (Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) (1 : ℝ)))
        (0 : Fin (2 + 1) → ℤ) ({1} : Finset (Fin (2 + 1))) = -1
    rw [totalCodiff_apply,
      show (Finset.univ.filter fun j : Fin (2 + 1) ↦ j ∉ ({1} : Finset (Fin (2 + 1)))) = {0, 2}
        from by decide, Finset.sum_pair (by decide),
      extend_apply_of_card_eq _ _ (show ({0, 1} : Finset (Fin (2 + 1))).card = 2 from by decide),
      extend_apply_of_card_eq _ _ (show ({0, 1} : Finset (Fin (2 + 1))).card = 2 from by decide),
      extend_apply_of_card_eq _ _ (show ({2, 1} : Finset (Fin (2 + 1))).card = 2 from by decide),
      extend_apply_of_card_eq _ _ (show ({2, 1} : Finset (Fin (2 + 1))).card = 2 from by decide)]
    simp only [Pi.single_apply]
    rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide)]
    simp
  have hβ : ∀ σ, (Pi.single (plaquetteEquiv (0, ⟨(0, 1), by decide⟩)) (1 : ℝ) :
      CubicalCell (Fin (2 + 1) → ℤ) (Fin (2 + 1)) 2 → ℝ) σ ≠ 0 → (0 : ℤ) ≤ σ.site 0 ∧
        σ.site 0 ≤ 0 + ((0 + 1 : ℕ) : ℤ) + (0 : ℕ) + 1 ∧
        IsInnerIn B (1 + 8 * 2 + 4 + (0 + 0) * (4 * 2 + 7) + 2 * (0 + 1 + 0) + 4) σ.site :=
    fun σ hσ ↦ by
      have hσ' : σ = plaquetteEquiv (0, ⟨(0, 1), by decide⟩) :=
        by_contra fun h ↦ hσ (Pi.single_eq_of_ne h _)
      subst hσ'
      refine ⟨le_rfl, by simp, fun v hv ↦ hB _ fun i ↦ ?_⟩
      have hv' := abs_le.1 ((hv i).trans_eq (by norm_num : ((1 + 8 * 2 + 4 + (0 + 0) *
        (4 * 2 + 7) + 2 * (0 + 1 + 0) + 4 : ℕ) : ℤ) = 27))
      change |(0 : Fin (2 + 1) → ℤ) i + v i| ≤ 28
      rw [Pi.zero_apply, zero_add, abs_le]
      constructor <;> linarith [hv'.1, hv'.2]
  refine (exists_chamberFunctional_char_eq_sum_twoLayer (r := r)
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M 1
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hw hρ (by norm_num) 0 0 0 0 1 hβ).elim
      fun U h ↦ h.elim fun L h ↦ ?_
  have hU := h.1
  have hδ := h.2.1
  have hL2 := h.2.2.1
  have e1 : (0 : ℤ) + ((0 + 1 : ℕ) : ℤ) = 1 := by norm_num
  have e2 : (0 : ℤ) + 1 + ((0 : ℕ) : ℤ) = 1 := by norm_num
  refine ⟨U, L, fun hU0 ↦ ?_, fun σ hσ ↦ (hβ σ hσ).2.2.mem, fun b hb ↦ ?_, fun b hb ↦ ?_,
    fun x hx ↦ ?_⟩
  · subst hU0
    have h1 := hδ (linkEquiv (0, 1)) (by simp only [map_zero, add_zero]; rw [hd]; norm_num)
    have h2 := h1.1
    rw [e1] at h2
    simp at h2
  · exact (hU b hb).2.2.2.mono (by norm_num)
  · have h1 := hδ b hb
    rw [e1] at h1
    exact h1
  · have h1 := hL2 x hx
    rw [e2] at h1
    exact h1

end AbelianGauge
