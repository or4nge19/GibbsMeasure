/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabChamber
public import GibbsMeasure.Model.SlabDiracInsertion
public import GibbsMeasure.Model.AbelianGauge.SourceShift

/-!
# Kernel insertions in the slice-transfer weight

The slice determinant `det_chamberDirac_eq_sliceTransferWeight` writes the chamber determinant in
the link field of a configuration `c` (with the slab background) as the slice-transfer weight
`tr ∏ᵢ (𝔑̂(s_{e i + τ})⋆ D(θ_{e i}) 𝔑̂(s_{e i}))`. With kernel insertions `G[kᵢ]` at the link planes
(in the orientation of [LP1], the transfer trace of `SlabDiracInsertion` with `x` on the lower
half-slabs), the diagonal `D(θ)` at the link plane of every slab is replaced by the
localized kernel matrix `(U Kᵢ U⁻¹) ⊗_{Λᵢ} diag φ(θ_{e i})`: the slice-transfer weight with
link-plane matrices `sliceInsTransferWeight`.

The insertions read the temporal potentials `aᵢ` whose gauge phases are those of the fermion link
field: lifts of the temporal phases of `c`, shifted by `r/2` at the seam time `t₀`. A slab without
an insertion need not exist among the placements of [LP1, eq:diag-coordinate-bound] (disjoint boxes
may be spatially separated and occupy every link plane), so the seam background enters the seam
insertion as the potential shift of `modePhase_add_eq_neg`.

## Main results

* `berezin_mul_chamberInsKernel_eq_sliceInsTransferWeight`: the chamber Berezin integral in the
  link field of `c` with kernel insertions at the link planes, the localized kernel matrices
  `linkInsMatrix` with the mode phases `slabModePhase` of the temporal phases of `c`.
* `temporalPhase_eq_of_linkField_eq_slabBackground`, `exists_linkField_eq_slabBackground`: the
  slab background as a flat configuration `β`, the fermions seeing `c + β`.
* `liftRead_latticeInsKernel_eq_sectorEquiv`: on `∏ ℤ/mᵢ` the insertion is read at the
  representative `A` of the σ₀-unfolded slice `[A, s(w)]` when `s(w)` vanishes over the box (the
  free column; witness `cellSection_apply_of_ne`), the measurable path variables of [LP1].
* `coe_siteEval_eq_temporalPhase_add`: the insertions read at `c + β` satisfy the true-phase
  hypothesis `ha`; `siteEval_seam_shift`: in the intended instance the shift is constant, so the
  kernel argument `A + d a` is LP1's `Â_j + d_s â_j`.
* `insStepMatrix`: the insertion step matrix `g₁(E_S)⁻¹ ((U k(A + dā + E, A + dā) U⁻¹) ⊗_Λ
  diag φ(θ))` at a link plane, with measurable entries (`measurable_insStepMatrix_apply`) and below
  a Gaussian in the electric field (`exists_sum_norm_exp_mul_insStepMatrix_le`, [LP1,
  eq:diag-insertion-growth]).
* `integral_exp_mul_berezin_liftRead_eq_integral`: the Maxwell-weighted chamber Berezin integral
  with a curvature character `e^{i⟨β, F⟩}` (`cexp_sum_mul_fieldStrength_eq_prod`) and the
  insertions `G[kₜ]` read at the fermion configuration is the path integral with the insertion
  step matrices, slab by slab; on `∏ ℤ/mᵢ` the σ₀-unfolded lifts satisfy its lift
  hypotheses (`sectorRep_add_configurationSlice_isLift`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §5.1 eq:slab-slice-determinant, §7.3 (proof of prop:diag-coordinate-insertions),
  eq:diag-mixed-trace.
-/

@[expose] public section

open Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge


variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y]
  [Fintype Y] {n : ℕ} (τ : T) (e' : Fin n → Y) {r : ℝ} {s : Type*} [Fintype s] [DecidableEq s]

/-- **The chamber Berezin integral with kernel insertions in the link field of a configuration**
([LP1, proof of prop:diag-coordinate-insertions], the Grassmann part of eq:diag-mixed-trace): for
`γ₀ = diag(ev)`, `ev = ±1`, a Hermitian Clifford family, nonnegative crossing weights, `|ρ| ≤ 1`,
times `e i` decreasing by `τ` and `r q = 2π`, insert at the link plane of every slab `e i` the
kernel `G[kᵢ]` of [LP1] on the crossings from the lower half-slab sites `cᵢⱼ`, read at temporal
potentials `aᵢ` lifting the temporal phases of `c` (shifted by `r/2` at the seam time `t₀`). Then
`∫ e^{G(𝒟)} ∏ᵢ G[kᵢ] = (∏ᵢ g₁ᵢ⁻¹) sliceInsTransferWeight (𝔑̂) (s) ((U Kᵢ U⁻¹) ⊗_{Λᵢ} diag φᵢ)`
(`linkInsMatrix`), `φᵢ` the mode phases of the temporal phases of `c` at `e i` (the phases
`linkPhase (linkField c) (e i)`, `linkPhase_linkField`), `Kᵢ = fockMap (kᵢ(A'ᵢ, Aᵢ + d aᵢ) φᵢ)`,
`U = diag(∏ i·ev)`. -/
theorem berezin_mul_chamberInsKernel_eq_sliceInsTransferWeight [Fintype T] {k : ℕ}
    (e : Fin (k + 2) ≃ T) (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (c : Configuration (timeSteps τ e') r 1)
    [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] {q : ℝ} (hrq : r * q = 2 * Real.pi)
    {ε : s → ℤˣ} (hε : ∀ σ, ((ε σ : ℤ) : ℝ) = ev σ)
    {J S P : Fin (k + 2) → Type*} [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i × Fin 2 × s)]
    [∀ i, Fintype (S i)] [∀ i, AddCommGroup (P i)]
    (cl : ∀ i, J i ↪ SlabLabel n Y) (hc : ∀ i j, (cl i j).2.1.right⁻¹ 0 = 0)
    (t : ∀ i, P i →+ (J i → ℝ)) (d : ∀ i, P i →+ (S i → ℝ))
    (kr : ∀ i, (S i → ℝ) → (S i → ℝ) →
      Matrix (Finset (J i × Fin 2 × s)) (Finset (J i × Fin 2 × s)) ℂ)
    (hkr : ∀ i A' A I I', kr i A' A I I' ≠ 0 → Even (I'.card + I.card))
    (A' A : ∀ i, S i → ℝ) (a : ∀ i, P i)
    (ha : ∀ i j, ((t i (a i) j : ℝ) : AddCircle r) =
      temporalPhase τ e' r (e i) c (vertexEquiv (cl i j).1) +
        if e i = t₀ then ((r / 2 : ℝ) : AddCircle r) else 0) :
    berezin (Pi.basisFun ℂ _)
        (IsNilpotent.exp (gaussianForm
            (chamberDirac (timeHom τ e') γ w ρ M (slabBackground bgs t₀ * linkField c))) *
          (List.ofFn fun i ↦ chamberInsKernel (timeHom τ e')
            (fun j ↦ lowerChamber (e i) (cl i j)) (fun _ ↦ Fin.last (n + 1)) 1 ε w ρ q (t i)
              (d i) (kr i) (A' i) (A i) (a i)).prod) =
      (∏ i, (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1
          (A' i σ - A i σ - d i (a i) σ))⁻¹ : ℝ) : ℂ)) *
        sliceInsTransferWeight τ e' r e (slabMatrix τ e' γ w ρ M ev bgs)
          (fun t ↦ configurationSlice τ e' r 1 t c) fun i ↦
            linkInsMatrix ev (cl i) (kr i (A' i) (A i + d i (a i)))
              (slabModePhase s (temporalPhase τ e' r (e i) c)) := by
  set u := slabBackground bgs t₀ * linkField c
  have hr : r ≠ 0 := by
    rintro rfl
    simp only [zero_mul] at hrq
    exact Real.pi_ne_zero (by linarith)
  have hqr : 2 * Real.pi / r = q := by
    field_simp
    linarith
  have hφ (i : Fin (k + 2)) (m : SlabIndex s n Y ×ₗ Fin 2) :
      linkPhase u (e i) m =
        (if i = e.symm t₀ then -1 else 1) * slabModePhase s (temporalPhase τ e' r (e i) c) m := by
    simp only [u, linkPhase_slabBackground_mul, linkPhase_linkField, ← e.eq_symm_apply]
  have hexp (x : ℝ) : ((AddCircle.toCircle (x : AddCircle r) : Circle) : ℂ) =
      Complex.exp (Complex.I * ((q * x : ℝ) : ℂ)) := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, hqr]
    push_cast
    ring_nf
  have hu (i : Fin (k + 2)) (j : J i) :
      ((bondPhase (timeHom τ e') u (lowerChamber (e i) (cl i j)) (Fin.last (n + 1)) :
        Circle) : ℂ) = Complex.exp (Complex.I * ((q * t i (a i) j : ℝ) : ℂ)) := by
    rw [bondPhase_lowerChamber_last τ e' u (e i) (hc i j), ← hexp, ha, AddCircle.toCircle_add]
    simp only [u, Pi.mul_apply, slabBackground_linkEquiv_zero, linkField_linkEquiv_zero]
    split_ifs with h
    · push_cast
      rw [hexp, show q * (r / 2) = Real.pi by linear_combination hrq / 2, mul_comm Complex.I,
        Complex.exp_pi_mul_I]
      ring
    · simp
  have hB (t' : T) : lowerBlock τ e' γ w ρ M u t' =
      spatialBlock τ e' γ w ρ M (bgs * linkField (configurationSlice τ e' r 1 t' c)) := by
    rw [lowerBlock_eq_spatialBlock]
    congr 1
    funext b
    obtain ⟨⟨y, j⟩, rfl⟩ := linkEquiv.surjective b
    simp only [u, Pi.mul_apply, spatialCell_linkEquiv, slabBackground_linkEquiv_succ,
      ← linkField_spatialCell]
  have hτ (i : Fin (k + 2)) : e ((finRotate (k + 2)).symm i) = e i + τ := by
    have := he ((finRotate (k + 2)).symm i)
    rwa [Equiv.apply_symm_apply, eq_comm] at this
  rw [berezin_exp_gaussianForm_chamberDirac_mul_chamberInsKernel_lowerChamber_eq_trace τ e e' u γ
    w ρ M he hγ hγγ hγ0 hev hw0 hwl hρ (fun i ↦ slabModePhase s (temporalPhase τ e' r (e i) c))
    (e.symm t₀) hφ hε cl hc q t d kr hkr A' A a hu, sliceInsTransferWeight]
  refine congrArg _ (congrArg trace (congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))))
  rw [hB, hB, hτ]
  rfl

/-! ### The fermion configuration of the slab background and the reading of the insertions -/

omit [DecidableEq Y] [Fintype Y] in
/-- **The temporal phases of a flat configuration with the slab link field** (the fermion
background of `slabBackground`): `r/2` at the seam time `t₀`, `0` at the other times. -/
theorem temporalPhase_eq_of_linkField_eq_slabBackground (hr : r ≠ 0)
    {bgs : CubicalCell Y (Fin n) 1 → Circle} {t₀ : T} {β : Configuration (timeSteps τ e') r 1}
    (hβ : linkField β = slabBackground bgs t₀) (t : T) (v : CubicalCell Y (Fin n) 0) :
    temporalPhase τ e' r t β v = if t = t₀ then ((r / 2 : ℝ) : AddCircle r) else 0 := by
  obtain ⟨y, rfl⟩ := vertexEquiv.surjective v
  refine AddCircle.injective_toCircle hr ?_
  have h := congrFun hβ (linkEquiv ((t, y), 0))
  rw [linkField_linkEquiv_zero, slabBackground_linkEquiv_zero] at h
  rw [h]
  split_ifs
  · refine Subtype.ext ?_
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp,
      show 2 * Real.pi / r * (r / 2) = Real.pi by field_simp, Complex.exp_pi_mul_I]
    simp
  · simp

omit [DecidableEq Y] [Fintype Y] in
/-- A closed spatial potential constructs a flat configuration with its spatial link field
and the temporal seam. The spatial field is retained in the slab background. -/
theorem exists_linkField_eq_slabBackground_of_coboundary_eq_zero
    (hr : r ≠ 0) (t₀ : T) (A_s : CubicalCell Y (Fin n) 1 → ℝ)
    (hA_s : coboundary e' 1 A_s = 0) :
    ∃ β : Configuration (timeSteps τ e') r 1, fieldStrength (timeSteps τ e') r 1 β = 0 ∧
      linkField β = slabBackground (fun b ↦ AddCircle.toCircle (A_s b : AddCircle r)) t₀ := by
  obtain ⟨β, hF, hs, ht⟩ := exists_seam_configuration_of_coboundary_eq_zero τ e' r t₀ A_s hA_s
  refine ⟨β, hF, funext fun b ↦ ?_⟩
  obtain ⟨⟨⟨t, y⟩, j⟩, rfl⟩ := linkEquiv.surjective b
  induction j using Fin.cases with
  | zero =>
    rw [linkField_linkEquiv_zero, slabBackground_linkEquiv_zero, ht]
    split_ifs
    · refine Subtype.ext ?_
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp,
        show 2 * Real.pi / r * (r / 2) = Real.pi by field_simp, Complex.exp_pi_mul_I]
      simp
    · simp
  | succ j =>
    rw [slabBackground_linkEquiv_succ, ← spatialCell_linkEquiv, linkField_spatialCell,
      linkField, hs]

omit [DecidableEq Y] [Fintype Y] in
/-- The zero spatial potential gives the flat configuration of the temporal slab seam. -/
theorem exists_linkField_eq_slabBackground (hr : r ≠ 0) (t₀ : T) :
    ∃ β : Configuration (timeSteps τ e') r 1, fieldStrength (timeSteps τ e') r 1 β = 0 ∧
      linkField β = slabBackground 1 t₀ := by
  have h := exists_linkField_eq_slabBackground_of_coboundary_eq_zero
    (τ := τ) (e' := e') hr t₀ 0 (map_zero _)
  have hbg : (fun b : CubicalCell Y (Fin n) 1 ↦
      AddCircle.toCircle ((0 : CubicalCell Y (Fin n) 1 → ℝ) b : AddCircle r)) = 1 := by
    ext b
    simp
  rw [hbg] at h
  exact h

omit [DecidableEq Y] [Fintype Y] in
/-- **The insertions read at the fermion configuration satisfy the true-phase condition**
(the hypothesis `ha` of `berezin_mul_chamberInsKernel_eq_sliceInsTransferWeight`): if `ā₀` lifts
the temporal phases of `c + β` at the time `t' τ`, `β` flat with the slab link field
(`liftRead_latticeInsKernel_eq`), and the crossing site `cⱼ` lies over `∑ᵢ (yⱼ)ᵢ e'ᵢ`, then the
temporal potential read at `yⱼ` is the temporal phase of `c` at `cⱼ`, shifted by `r/2` at the
seam time `t₀`. -/
theorem coe_siteEval_eq_temporalPhase_add (hr : r ≠ 0) {bgs : CubicalCell Y (Fin n) 1 → Circle}
    {t₀ : T} {β : Configuration (timeSteps τ e') r 1} (hβ : linkField β = slabBackground bgs t₀)
    (c : Configuration (timeSteps τ e') r 1) (t' : ℤ) {ā₀ : CubicalCell Y (Fin n) 0 → ℝ}
    (ha : ∀ v, (ā₀ v : AddCircle r) = temporalPhase τ e' r (t' • τ) (c + β) v) {J : Type*}
    (yJ : J → Fin n → ℤ) (cl : J → SlabLabel n Y)
    (hcl : ∀ j, (cl j).1 = Fintype.linearCombination ℤ e' (yJ j)) (j : J) :
    ((siteEval yJ (fun y ↦ ā₀ (vertexEquiv (Fintype.linearCombination ℤ e' y))) j : ℝ) :
        AddCircle r) =
      temporalPhase τ e' r (t' • τ) c (vertexEquiv (cl j).1) +
        if t' • τ = t₀ then ((r / 2 : ℝ) : AddCircle r) else 0 := by
  rw [← temporalPhase_eq_of_linkField_eq_slabBackground τ e' hr hβ (t' • τ)
    (vertexEquiv (cl j).1), hcl]
  change ((ā₀ (vertexEquiv (Fintype.linearCombination ℤ e' (yJ j))) : ℝ) : AddCircle r) = _
  rw [ha]
  simp only [temporalPhase, temporalSlice, map_add, Pi.add_apply]

omit [DecidableEq Y] [Fintype Y] in
/-- **In the intended instance the seam shift of the insertion potentials is constant** (the
witness of the hypothesis `ha` of `berezin_mul_chamberInsKernel_eq_sliceInsTransferWeight` read
as in [LP1]): with `ā₀` lifting the temporal phases of the photon configuration `c` at `t' τ`, the
potentials `a = ā₀ ∘ φ + r/2 · [t' τ = t₀]` satisfy `ha`, and `a` differs from `ā₀ ∘ φ` by a
constant, so the kernel argument `A + d a` is `A + d (ā₀ ∘ φ)`: [LP1]'s
`k(Â_{j+1}, Â_j + d_s â_j)`. -/
theorem siteEval_seam_shift (c : Configuration (timeSteps τ e') r 1) (t' : ℤ) (t₀ : T)
    {ā₀ : CubicalCell Y (Fin n) 0 → ℝ}
    (ha : ∀ v, (ā₀ v : AddCircle r) = temporalPhase τ e' r (t' • τ) c v) {J S : Type*}
    (yJ : J → Fin n → ℤ) (cl : J → SlabLabel n Y)
    (hcl : ∀ j, (cl j).1 = Fintype.linearCombination ℤ e' (yJ j))
    (L : S → (Fin n → ℤ) × Fin n) :
    let a : (Fin n → ℤ) → ℝ := fun y ↦ ā₀ (vertexEquiv (Fintype.linearCombination ℤ e' y)) +
      if t' • τ = t₀ then r / 2 else 0
    (∀ j, ((siteEval yJ a j : ℝ) : AddCircle r) =
        temporalPhase τ e' r (t' • τ) c (vertexEquiv (cl j).1) +
          if t' • τ = t₀ then ((r / 2 : ℝ) : AddCircle r) else 0) ∧
      linkGradient L a =
        linkGradient L fun y ↦ ā₀ (vertexEquiv (Fintype.linearCombination ℤ e' y)) := by
  intro a
  refine ⟨fun j ↦ ?_, ?_⟩
  · change ((ā₀ (vertexEquiv (Fintype.linearCombination ℤ e' (yJ j))) +
      (if t' • τ = t₀ then r / 2 else 0) : ℝ) : AddCircle r) = _
    rw [AddCircle.coe_add, ha, hcl]
    split_ifs <;> simp
  · funext σ
    simp only [linkGradient, AddMonoidHom.coe_mk, ZeroHom.coe_mk, a]
    ring

/-! ### The insertion step matrices -/

omit [DecidableEq Y] [Fintype Y] in
/-- **The gradient of the temporal potentials at the sites `∑ᵢ yᵢ e'ᵢ` is their coboundary**
on the links `(∑ᵢ yᵢ e'ᵢ, μ)`. -/
theorem linkGradient_eq_coboundary {S : Type*} (L : S → (Fin n → ℤ) × Fin n)
    (ā : CubicalCell Y (Fin n) 0 → ℝ) :
    linkGradient L (fun y ↦ ā (vertexEquiv (Fintype.linearCombination ℤ e' y))) =
      fun σ ↦ coboundary e' 0 ā (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2)) := by
  funext σ
  simp only [linkGradient, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coboundary_zero_apply, map_add,
    Fintype.linearCombination_apply_single, one_smul]

variable (s) in
/-- **The insertion step matrix** at a link plane ([LP1, proof of
prop:diag-coordinate-insertions]): for a lift `A` of the lower slice, a lift `ā` of the temporal
potentials, the temporal phases `θ` and the electric field `E` of the step, the localized kernel
matrix (`linkInsMatrix`) of `k(A + d ā + E, A + d ā)` on the links `L` of the box, with the mode
phases of `θ`, times `∏_{b ∈ S} g₁(E(b))⁻¹` (removing the electric Gaussian on the box links). -/
noncomputable def insStepMatrix (ev : s → ℝ) {J S : Type*} [Fintype J]
    [LinearOrder (J × Fin 2 × s)] [Fintype S] (cl : J ↪ SlabLabel n Y)
    (L : S → (Fin n → ℤ) × Fin n)
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ)
    (A : CubicalCell Y (Fin n) 1 → ℝ) (ā : CubicalCell Y (Fin n) 0 → ℝ)
    (θ : CubicalCell Y (Fin n) 0 → AddCircle r) (E : CubicalCell Y (Fin n) 1 → ℝ) :
    Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ :=
  (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1
      (E (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2))))⁻¹ : ℝ) : ℂ) •
    linkInsMatrix ev cl
      (k (fun σ ↦ (A + coboundary e' 0 ā + E)
          (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2)))
        (fun σ ↦ (A + coboundary e' 0 ā)
          (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2))))
      (slabModePhase s θ)

variable (s) in
/-- **The link-plane matrix of an insertion slab** ([LP1, proof of
prop:diag-coordinate-insertions]) at the lower slice `x`, the temporal gauge parameters `α` and
the upper slice `x'`: the fibre density, at the electric step `x' - x - [dα, 0]`, of the electric
Gaussian with the electric character of `β`, `e^{-‖E‖²/2} e^{i⟨β, E⟩}` (the factor
`e^{i⟨β_j, A' - A⟩}` of the curvature character, the Bloch twist of `blochGaussian`), times the
insertion step matrix at the lift `Ā(x)` of the lower slice, the lifts `⌊[α] + b⌋ ∈ [0, r)` of the
shifted temporal phases and the phases `[α]`. -/
noncomputable def insLinkMatrix [Fact (0 < r)] (ev : s → ℝ) {J S : Type*} [Fintype J]
    [LinearOrder (J × Fin 2 × s)] [Fintype S] (cl : J ↪ SlabLabel n Y)
    (L : S → (Fin n → ℤ) × Fin n)
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ)
    (Ā : Configuration e' r 1 → CubicalCell Y (Fin n) 1 → ℝ)
    (b : CubicalCell Y (Fin n) 0 → AddCircle r) (β : CubicalCell Y (Fin n) 1 → ℝ)
    (x : Configuration e' r 1) (α : CubicalCell Y (Fin n) 0 → ℝ) (x' : Configuration e' r 1) :
    Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ :=
  Matrix.of fun l l' ↦ cfibreDensity e' r 1
    (fun E ↦ (Real.exp (-(∑ σ, E σ ^ 2) / 2) : ℂ) *
      Complex.exp ((∑ σ, β σ * E σ : ℝ) * Complex.I) * insStepMatrix e' s ev cl L k (Ā x)
      (fun v ↦ (AddCircle.equivIco r 0 ((α v : AddCircle r) + b v) : ℝ))
      (fun v ↦ (α v : AddCircle r)) E l l')
    (x' - x - realShift e' r 1 (coboundary e' 0 α))

omit [DecidableEq Y] [DecidableEq s] in
/-- **The entries of the insertion step matrices are measurable** in measurable lifts, phases
and electric fields, for a kernel with measurable entries. -/
theorem measurable_insStepMatrix_apply {α : Type*} [MeasurableSpace α] (ev : s → ℝ)
    {J S : Type*} [Fintype J] [LinearOrder (J × Fin 2 × s)] [Fintype S] (cl : J ↪ SlabLabel n Y)
    (L : S → (Fin n → ℤ) × Fin n)
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hk : ∀ a b, Measurable (Function.uncurry fun A' A ↦ k A' A a b))
    {A : α → CubicalCell Y (Fin n) 1 → ℝ} (hA : Measurable A)
    {ā : α → CubicalCell Y (Fin n) 0 → ℝ} (hā : Measurable ā)
    {θ : α → CubicalCell Y (Fin n) 0 → AddCircle r} (hθ : Measurable θ)
    {E : α → CubicalCell Y (Fin n) 1 → ℝ} (hE : Measurable E)
    (l l' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    Measurable fun x ↦ insStepMatrix e' s ev cl L k (A x) (ā x) (θ x) (E x) l l' := by
  have hd (b : CubicalCell Y (Fin n) 1) : Measurable fun x ↦ coboundary e' 0 (ā x) b := by
    obtain ⟨⟨y, μ⟩, rfl⟩ := linkEquiv.surjective b
    simp only [coboundary_zero_apply]
    exact ((measurable_pi_apply _).comp hā).sub ((measurable_pi_apply _).comp hā)
  let ℓ : S → CubicalCell Y (Fin n) 1 := fun σ ↦
    linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2)
  let X : α → (S → ℝ) × (S → ℝ) := fun x ↦
    (fun σ ↦ (A x + coboundary e' 0 (ā x) + E x) (ℓ σ), fun σ ↦ (A x + coboundary e' 0 (ā x)) (ℓ σ))
  have hX : Measurable X :=
    (measurable_pi_iff.2 fun σ ↦ (((measurable_pi_apply _).comp hA).add (hd _)).add
      ((measurable_pi_apply _).comp hE)).prodMk
      (measurable_pi_iff.2 fun σ ↦ ((measurable_pi_apply _).comp hA).add (hd _))
  have hK (a b) : Measurable fun x ↦ k (X x).1 (X x).2 a b := (hk a b).comp hX
  have hg : Measurable fun x ↦ (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (E x (ℓ σ)))⁻¹ :
      ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Finset.measurable_prod _ fun σ _ ↦
      (ProbabilityTheory.measurable_gaussianPDFReal 0 1).comp
        ((measurable_pi_apply _).comp hE)).inv
  simp only [insStepMatrix, Matrix.smul_apply, smul_eq_mul]
  exact hg.mul (measurable_linkInsMatrix_apply ev cl hK
    (fun m ↦ (measurable_slabModePhase m).comp hθ) l l')

omit [DecidableEq Y] [DecidableEq s] in
/-- **The crossing-mode phases of a temporal potential are its link-plane mode phases**: for
`r q = 2π` and crossings from the sites `(c j).1 = ∑ᵢ yⱼᵢ e'ᵢ`, the phase `e^{iq𝔮 a(yⱼ)}` of the
crossing mode `(j, g, σ)` is the mode phase `u([a])` of its link-plane mode. -/
theorem modePhase_siteEval_eq_slabModePhase {q : ℝ} (hrq : r * q = 2 * Real.pi) {J : Type*}
    (cl : J ↪ SlabLabel n Y) (yJ : J → Fin n → ℤ)
    (hcl : ∀ j, (cl j).1 = Fintype.linearCombination ℤ e' (yJ j))
    (a : CubicalCell Y (Fin n) 0 → ℝ) (m : J × Fin 2 × s) :
    modePhase q (siteEval yJ) (fun y ↦ a (vertexEquiv (Fintype.linearCombination ℤ e' y))) m =
      slabModePhase s (fun v ↦ (a v : AddCircle r)) (revLinkModeEmb cl m) := by
  have hr : r ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hrq
    exact Real.pi_ne_zero (by linarith)
  have hq : q = 2 * Real.pi / r := by rw [eq_div_iff hr, mul_comm]; exact hrq
  obtain ⟨j, g, σ⟩ := m
  change _ = slabModePhase s _ (toLex (slabLabel.symm (cl j, σ), Fin.rev g))
  have hrev0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have hrev1 : Fin.rev (1 : Fin 2) = 0 := rfl
  simp only [modePhase, siteEval, LinearMap.toAddMonoidHom_coe, LinearMap.funLeft_apply, ← hcl,
    slabModePhase, ofLex_toLex, Equiv.apply_symm_apply,
    AddCircle.toCircle_apply_mk, modeCharge]
  obtain rfl | rfl : g = 0 ∨ g = 1 := by fin_cases g <;> simp
  · simp only [hrev0, one_ne_zero, ↓reduceIte, zpow_one, Circle.coe_exp, hq]
    congr 1
    push_cast
    ring
  · simp only [hrev1, one_ne_zero, ↓reduceIte, _root_.zpow_neg_one, Circle.coe_inv,
      Circle.coe_exp, ← Complex.exp_neg, hq]
    congr 1
    push_cast
    ring

omit [DecidableEq Y] [DecidableEq s] in
/-- **Gauge covariance of the insertion step matrix**: for a kernel covariant under the temporal
gauge transformations (`hk`, [LP1, eq:diag-kernel-conditions]), shifting the lift of the
temporal potentials by `a` and their phases by its class multiplies the step matrix on the left
by the diagonal mode phases of `[a]`: `Φ(A, ā + a, θ + [a], E) = D(u([a])) Φ(A, ā, θ, E)`. -/
theorem insStepMatrix_add (ev : s → ℝ) {q : ℝ} (hrq : r * q = 2 * Real.pi) {J S : Type*}
    [Fintype J] [LinearOrder (J × Fin 2 × s)] [Fintype S] (cl : J ↪ SlabLabel n Y)
    (yJ : J → Fin n → ℤ) (hcl : ∀ j, (cl j).1 = Fintype.linearCombination ℤ e' (yJ j))
    (L : S → (Fin n → ℤ) × Fin n)
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hk : ∀ A' A a, k (A' + linkGradient L a) (A + linkGradient L a) *
      fockWeight (modePhase q (siteEval yJ) a) = fockWeight (modePhase q (siteEval yJ) a) * k A' A)
    (A : CubicalCell Y (Fin n) 1 → ℝ) (ā a : CubicalCell Y (Fin n) 0 → ℝ)
    (θ : CubicalCell Y (Fin n) 0 → AddCircle r) (E : CubicalCell Y (Fin n) 1 → ℝ) :
    insStepMatrix e' s ev cl L k A (ā + a) (θ + fun v ↦ (a v : AddCircle r)) E =
      fockWeight (slabModePhase s fun v ↦ (a v : AddCircle r)) *
        insStepMatrix e' s ev cl L k A ā θ E := by
  set a' : (Fin n → ℤ) → ℝ := fun y ↦ a (vertexEquiv (Fintype.linearCombination ℤ e' y))
    with ha'
  have hg (X : CubicalCell Y (Fin n) 1 → ℝ) : (fun σ ↦ (X + coboundary e' 0 (ā + a))
      (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2))) =
      (fun σ ↦ (X + coboundary e' 0 ā)
        (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2))) + linkGradient L a' := by
    rw [ha', linkGradient_eq_coboundary e' L a]
    funext σ
    simp only [map_add, Pi.add_apply]
    ring
  have hg' : (fun σ ↦ (A + coboundary e' 0 (ā + a) + E)
      (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2))) =
      (fun σ ↦ (A + coboundary e' 0 ā + E)
        (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2))) + linkGradient L a' := by
    rw [ha', linkGradient_eq_coboundary e' L a]
    funext σ
    simp only [map_add, Pi.add_apply]
    ring
  have hb : modePhase q (siteEval yJ) a' =
      fun m ↦ slabModePhase s (fun v ↦ (a v : AddCircle r)) (revLinkModeEmb cl m) :=
    funext (modePhase_siteEval_eq_slabModePhase e' hrq cl yJ hcl a)
  have hK := hk (fun σ ↦ (A + coboundary e' 0 ā + E)
    (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2))) (fun σ ↦ (A + coboundary e' 0 ā)
      (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2))) a'
  rw [hb] at hK
  simp only [insStepMatrix]
  rw [hg', hg A, Matrix.mul_smul, slabModePhase_add, mul_comm (slabModePhase s θ),
    linkInsMatrix_mul_eq_fockWeight_mul ev cl _ _ hK]

omit [DecidableEq Y] [Fintype Y] in
/-- The inverse standard Gaussian density: `g₁(x)⁻¹ = √(2π) e^{x²/2}`. -/
theorem inv_gaussianPDFReal_zero_one (x : ℝ) :
    (ProbabilityTheory.gaussianPDFReal 0 1 x)⁻¹ = √(2 * Real.pi) * Real.exp (x ^ 2 / 2) := by
  simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_inv,
    inv_inv, ← Real.exp_neg]
  ring_nf

omit [DecidableEq Y] [DecidableEq s] in
/-- **The insertion step matrices are below a Gaussian in the electric field**
([LP1, eq:diag-insertion-growth]): for a kernel with `‖k(A', A)_{a b}‖ ≤ C e^{-ε |A' - A|²}`,
`ε > 0` (eq:diag-kernel-conditions), box links `σ ↦ (∑ᵢ (L σ).1ᵢ e'ᵢ, (L σ).2)` injective and
spins `|ev| ≤ 1`, `∑_{l, l'} ‖e^{-‖E‖²/2} (insStepMatrix …)_{l l'}‖ ≤ C' e^{-ε' ‖E‖²}`,
`ε' = min ε (1/2) / 2`, uniformly in the lifts and the phases. -/
theorem exists_sum_norm_exp_mul_insStepMatrix_le {ev : s → ℝ} (hev : ∀ σ, |ev σ| ≤ 1)
    {J S : Type*} [Fintype J] [LinearOrder (J × Fin 2 × s)] [Fintype S] (cl : J ↪ SlabLabel n Y)
    {L : S → (Fin n → ℤ) × Fin n} (hL : Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2) : CubicalCell Y (Fin n) 1))
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    {C ε : ℝ} (hε : 0 < ε)
    (hk : ∀ A' A a b, ‖k A' A a b‖ ≤ C * Real.exp (-(ε * ∑ σ, (A' σ - A σ) ^ 2))) :
    ∃ C', 0 ≤ C' ∧ ∀ A ā (θ : CubicalCell Y (Fin n) 0 → AddCircle r) E,
      ∑ l, ∑ l', ‖(Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) *
        insStepMatrix e' s ev cl L k A ā θ E l l'‖ ≤
          C' * Real.exp (-(min ε (1 / 2) / 2 * ∑ b, E b ^ 2)) := by
  set ℓ : S → CubicalCell Y (Fin n) 1 := fun σ ↦
    linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2) with hℓ
  have hC : 0 ≤ C := le_of_mul_le_mul_right (by
    rw [zero_mul]; exact (norm_nonneg _).trans (hk 0 0 ∅ ∅)) (Real.exp_pos _)
  set ε₁ := min ε (1 / 2) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε (by norm_num)
  set NL := (Fintype.card (Finset (SlabIndex s n Y ×ₗ Fin 2)) : ℝ)
  set NK := (Fintype.card (Finset (J × Fin 2 × s)) : ℝ)
  set c₀ := √(2 * Real.pi) ^ Fintype.card S with hc₀
  refine ⟨NL * NL * (NK * NK * (C * c₀)), by positivity, fun A ā θ E ↦ ?_⟩
  set G := Real.exp (-(∑ b, E b ^ 2) / 2) with hG
  set g := (∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (E (ℓ σ)))⁻¹ with hgdef
  have hg : g = √(2 * Real.pi) ^ Fintype.card S * Real.exp ((∑ σ, E (ℓ σ) ^ 2) / 2) := by
    rw [hgdef, ← Finset.prod_inv_distrib, Finset.prod_congr rfl fun σ _ ↦
      inv_gaussianPDFReal_zero_one _, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Finset.sum_div, Real.exp_sum]
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  -- the kernel decays in the electric field on the box links
  have hK (a b) : ‖k (fun σ ↦ (A + coboundary e' 0 ā + E) (ℓ σ))
      (fun σ ↦ (A + coboundary e' 0 ā) (ℓ σ)) a b‖ ≤
        C * Real.exp (-(ε * ∑ σ, E (ℓ σ) ^ 2)) :=
    (hk _ _ a b).trans_eq (by simp only [Pi.add_apply, add_sub_cancel_left])
  have hentry (l l') : ‖(G : ℂ) * insStepMatrix e' s ev cl L k A ā θ E l l'‖ ≤
      G * g * (NK * NK * (C * Real.exp (-(ε * ∑ σ, E (ℓ σ) ^ 2)))) := by
    rw [insStepMatrix, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_mul,
      Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_of_nonneg hg0, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_linkInsMatrix_apply_le hev cl _
      (fun m ↦ (norm_slabModePhase θ m).le) l l').trans ?_) (by positivity)
    refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hK a b).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NK]
    ring
  -- the Gaussian bound of the exponents
  have hsub : ∑ σ, E (ℓ σ) ^ 2 ≤ ∑ b, E b ^ 2 := by
    rw [show ∑ σ, E (ℓ σ) ^ 2 = ∑ b ∈ Finset.univ.map ⟨ℓ, hL⟩, E b ^ 2 by
      rw [Finset.sum_map]; rfl]
    exact Finset.sum_le_univ_sum_of_nonneg fun b ↦ sq_nonneg _
  have hcore : G * g * Real.exp (-(ε * ∑ σ, E (ℓ σ) ^ 2)) ≤
      c₀ * Real.exp (-(ε₁ / 2 * ∑ b, E b ^ 2)) := by
    rw [hc₀, hg, hG, show Real.exp (-(∑ b, E b ^ 2) / 2) *
        (√(2 * Real.pi) ^ Fintype.card S * Real.exp ((∑ σ, E (ℓ σ) ^ 2) / 2)) *
        Real.exp (-(ε * ∑ σ, E (ℓ σ) ^ 2)) = √(2 * Real.pi) ^ Fintype.card S *
          Real.exp (-(∑ b, E b ^ 2) / 2 + (∑ σ, E (ℓ σ) ^ 2) / 2 +
            -(ε * ∑ σ, E (ℓ σ) ^ 2)) by rw [Real.exp_add, Real.exp_add]; ring]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have hx0 : 0 ≤ ∑ σ, E (ℓ σ) ^ 2 := Finset.sum_nonneg fun σ _ ↦ sq_nonneg _
    have h1 : ε₁ ≤ ε := min_le_left _ _
    have h2 : ε₁ ≤ 1 / 2 := min_le_right _ _
    nlinarith [mul_nonneg (sub_nonneg.2 h1) hx0, mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hsub),
      mul_nonneg hε₁0.le (hx0.trans hsub)]
  calc ∑ l, ∑ l', ‖(G : ℂ) * insStepMatrix e' s ev cl L k A ā θ E l l'‖
      ≤ ∑ _l : Finset (SlabIndex s n Y ×ₗ Fin 2), ∑ _l' : Finset (SlabIndex s n Y ×ₗ Fin 2),
          G * g * (NK * NK * (C * Real.exp (-(ε * ∑ σ, E (ℓ σ) ^ 2)))) :=
        Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun l' _ ↦ hentry l l'
    _ = NL * NL * (NK * NK * (C * (G * g * Real.exp (-(ε * ∑ σ, E (ℓ σ) ^ 2))))) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NL]
        ring
    _ ≤ NL * NL * (NK * NK * (C * (c₀ * Real.exp (-(ε₁ / 2 * ∑ b, E b ^ 2))))) := by
        gcongr
    _ = _ := by ring

omit [DecidableEq T] [DecidableEq Y] in
/-- **The curvature character in time slices** ([LP1, proof of prop:diag-coordinate-insertions]:
the curvature character separates into electric factors and magnetic unitaries): `e^{i⟨β, F⟩}` is
the product of the magnetic characters `e^{i⟨β^mag_t, F(s_t)⟩}` of the slices and of the electric
characters `e^{i⟨β^el_t, F^el_t⟩}` of the slabs. -/
theorem cexp_sum_mul_fieldStrength_eq_prod [Fintype T]
    (β : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) (c : Configuration (timeSteps τ e') r 1) :
    Complex.exp ((∑ σ, β σ * fieldStrength (timeSteps τ e') r 1 c σ : ℝ) * Complex.I) =
      (∏ t, Complex.exp ((∑ σ, spatialSlice t β σ *
        fieldStrength e' r 1 (configurationSlice τ e' r 1 t c) σ : ℝ) * Complex.I)) *
      ∏ t, Complex.exp ((∑ b, temporalSlice t β b *
        temporalSlice t (fieldStrength (timeSteps τ e') r 1 c) b : ℝ) * Complex.I) := by
  rw [← Finset.prod_mul_distrib]
  simp only [← Complex.exp_add, ← Complex.exp_sum]
  refine congrArg Complex.exp ?_
  rw [sum_plaquette_eq (fun σ ↦ β σ * fieldStrength (timeSteps τ e') r 1 c σ)]
  push_cast
  simp only [Finset.sum_mul, add_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [fieldStrength_configurationSlice]
  rfl

open MeasureTheory in
/-- **The chamber functional with kernel insertions at the link planes and a curvature character
as a path integral** (the first step of the reduction of [LP1, eq:diag-mixed-trace],
`integral_exp_mul_berezin_liftRead_eq_trace`): with the slab background (the flat fermion
configuration `β₀`),
the insertions `G[kₜ]` of `liftRead_latticeInsKernel_eq` read at `c + β₀` at the link plane of
every slab `t = t'ₜ τ` (boxes `[lo, hi]`, spatial plaquettes over `Hₜ`), and measurable lifts
`Āₜ` of the slices of `c + β₀` with curvature `F(cₜ)` on `Hₜ` (the σ₀-unfolded slices on a torus,
`sectorRep`), the Maxwell-weighted chamber Berezin integral is the path integral of
`integral_exp_mul_sliceInsTransferWeight_eq_integral_of_le` with the step matrices `insStepMatrix`
at the lift `Āₜ(sₜ)` and the lifts `ā` (`AddCircle.equivIco`) of the temporal phases of `c + β₀`,
i.e. with the link-plane matrices `insLinkMatrix` of the slabs. The curvature character
`e^{i⟨β, F⟩}` ([LP1, eq:diag-coordinate-bound]) separates into the electric characters of the
link-plane matrices and the magnetic characters `e^{i⟨β^mag_t, F(s_t)⟩}` of the lower slices
(`cexp_sum_mul_fieldStrength_eq_prod`). The kernels are parity preserving,
gauge covariant and below `C e^{-ε |A' - A|²}`
(eq:diag-kernel-conditions), with measurable entries; the box links are injective. -/
theorem integral_exp_mul_berezin_liftRead_eq_integral [Fintype T] [Fact (0 < r)] {k : ℕ}
    (e : Fin (k + 2) ≃ T) (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] {q : ℝ} (hrq : r * q = 2 * Real.pi)
    {ε : s → ℤˣ} (hε : ∀ σ, ((ε σ : ℤ) : ℝ) = ev σ) {β₀ : Configuration (timeSteps τ e') r 1}
    (hβ₀ : fieldStrength (timeSteps τ e') r 1 β₀ = 0) (hβ₀s : linkField β₀ = slabBackground bgs t₀)
    {J S : T → Type*} [∀ t, Fintype (J t)] [∀ t, LinearOrder (J t × Fin 2 × s)]
    [∀ t, Fintype (S t)] (cl : ∀ t, J t ↪ SlabLabel n Y) (hc : ∀ t j, (cl t j).2.1.right⁻¹ 0 = 0)
    (yJ : ∀ t, J t → Fin n → ℤ)
    (hcl : ∀ t j, (cl t j).1 = Fintype.linearCombination ℤ e' (yJ t j))
    (L : ∀ t, S t → (Fin n → ℤ) × Fin n) (hL : ∀ t, Function.Injective fun σ ↦
      (linkEquiv (Fintype.linearCombination ℤ e' (L t σ).1, (L t σ).2) : CubicalCell Y (Fin n) 1))
    (kr : ∀ t, (S t → ℝ) → (S t → ℝ) →
      Matrix (Finset (J t × Fin 2 × s)) (Finset (J t × Fin 2 × s)) ℂ)
    (hkr : ∀ t A' A I I', kr t A' A I I' ≠ 0 → Even (I'.card + I.card))
    (hk : ∀ t A' A a, kr t (A' + linkGradient (L t) a) (A + linkGradient (L t) a) *
      fockWeight (modePhase q (siteEval (yJ t)) a) =
        fockWeight (modePhase q (siteEval (yJ t)) a) * kr t A' A)
    (hkm : ∀ t a b, Measurable (Function.uncurry fun A' A ↦ kr t A' A a b)) {C ε' : ℝ}
    (hε' : 0 < ε')
    (hkb : ∀ t A' A a b, ‖kr t A' A a b‖ ≤ C * Real.exp (-(ε' * ∑ σ, (A' σ - A σ) ^ 2)))
    (t' : T → ℤ) (ht' : ∀ t, t' t • τ = t) {lo hi : T → Fin (n + 1) → ℤ}
    (hlo : ∀ t, lo t 0 = 2 * t' t - 1) (hhi : ∀ t, hi t 0 = 2 * t' t + 3)
    {H : T → Set (CubicalCell Y (Fin n) 2)}
    (hH : ∀ t, ∀ σ ∈ boxCells coordFrame (fun i ↦ lo t i.succ) (fun i ↦ hi t i.succ) 2,
      (⟨Fintype.linearCombination ℤ e' σ.site, σ.dirs⟩ : CubicalCell Y (Fin n) 2) ∈ H t)
    (hS : ∀ t σ, linkEquiv (Fin.cons (t' t + 1) (L t σ).1, (L t σ).2.succ) ∈
        boxCells coordFrame (lo t) (hi t) 1 ∧
      linkEquiv (Fin.cons (t' t) (L t σ).1, (L t σ).2.succ) ∈ boxCells coordFrame (lo t) (hi t) 1 ∧
      linkEquiv (Fin.cons (t' t) (L t σ).1, 0) ∈ boxCells coordFrame (lo t) (hi t) 1 ∧
      linkEquiv (Fin.cons (t' t) ((L t σ).1 + Pi.single (L t σ).2 1), 0) ∈
        boxCells coordFrame (lo t) (hi t) 1)
    (hJ : ∀ t j, linkEquiv (Fin.cons (t' t) (yJ t j), 0) ∈ boxCells coordFrame (lo t) (hi t) 1)
    {Ā : T → Configuration e' r 1 → CubicalCell Y (Fin n) 1 → ℝ} (hĀm : ∀ t, Measurable (Ā t))
    (hĀ : ∀ t x b, (Ā t x b : AddCircle r) =
      phase e' r 1 (x + configurationSlice τ e' r 1 t β₀) b)
    (hĀF : ∀ t x, ∀ σ ∈ H t, coboundary e' 1 (Ā t x) σ = fieldStrength e' r 1 x σ)
    (β : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) :
    ∫ c : Configuration (timeSteps τ e') r 1,
      (Real.exp (-(∑ σ, fieldStrength (timeSteps τ e') r 1 c σ ^ 2) / 2) : ℂ) *
        Complex.exp ((∑ σ, β σ * fieldStrength (timeSteps τ e') r 1 c σ : ℝ) * Complex.I) *
        berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm
            (chamberDirac (timeHom τ e') γ w ρ M (slabBackground bgs t₀ * linkField c))) *
          (List.ofFn fun i ↦ liftRead (timeHom τ e') (latticeInsKernel (timeHom τ e')
            (fun j ↦ lowerChamber (e i) (cl (e i) j)) (fun _ ↦ Fin.last (n + 1)) 1 ε w ρ q
              (t' (e i)) (L (e i)) (yJ (e i)) (kr (e i))) (c + β₀)).prod) =
      ∫ p, ((∏ t, Real.exp (-(∑ σ, fieldStrength e' r 1 (p.1 t) σ ^ 2) / 2) : ℝ) : ℂ) *
        sliceInsTransferWeight τ e' r e (slabMatrix τ e' γ w ρ M ev bgs) p.1
          (fun i ↦ Complex.exp ((∑ σ, spatialSlice (e i) β σ *
              fieldStrength e' r 1 (p.1 (e i)) σ : ℝ) * Complex.I) •
            insLinkMatrix e' s ev (cl (e i)) (L (e i)) (kr (e i)) (Ā (e i))
              (temporalPhase τ e' r (e i) β₀) (temporalSlice (e i) β) (p.1 (e i))
              (fun v ↦ p.2 (e i, v)) (p.1 (e i + τ)))
        ∂((Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r 1))).prod
          (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)) := by
  simp only [insLinkMatrix]
  have hr : 0 < r := Fact.out
  let lift : T → (CubicalCell Y (Fin n) 0 → AddCircle r) → CubicalCell Y (Fin n) 0 → ℝ :=
    fun t θ v ↦ (AddCircle.equivIco r 0 (θ v + temporalPhase τ e' r t β₀ v) : ℝ)
  -- the magnetic character of the lower slice and the electric character of the step
  let u : T → Configuration e' r 1 → ℂ := fun t x ↦
    Complex.exp ((∑ σ, spatialSlice t β σ * fieldStrength e' r 1 x σ : ℝ) * Complex.I)
  let χ : T → (CubicalCell Y (Fin n) 1 → ℝ) → ℂ := fun t E ↦
    Complex.exp ((∑ b, temporalSlice t β b * E b : ℝ) * Complex.I)
  let Φ : T → ((Configuration e' r 1 × Configuration e' r 1) ×
      (CubicalCell Y (Fin n) 0 → AddCircle r)) → (CubicalCell Y (Fin n) 1 → ℝ) →
        Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ :=
    fun t z E ↦ (u t z.1.1 * χ t E) •
      insStepMatrix e' s ev (cl t) (L t) (kr t) (Ā t z.1.1) (lift t z.2) z.2 E
  have h0s (t : T) : spatialSlice t (0 : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) = 0 := rfl
  have h0t (t : T) : temporalSlice t (0 : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) = 0 := rfl
  have hev1 (σ : s) : |ev σ| ≤ 1 := by rcases hev σ with h | h <;> simp [h]
  choose C' hC'0 hC' using fun t ↦ exists_sum_norm_exp_mul_insStepMatrix_le e' (r := r) hev1
    (cl t) (hL t) hε' (hkb t)
  obtain ⟨CN, hCN⟩ := exists_norm_slabMatrix_le τ e' (r := r) γ w ρ M ev bgs
  have hΦm (t : T) (l l') : Measurable (Function.uncurry fun z E ↦ Φ t z E l l') := by
    have hu : Measurable fun p : ((Configuration e' r 1 × Configuration e' r 1) ×
        (CubicalCell Y (Fin n) 0 → AddCircle r)) × (CubicalCell Y (Fin n) 1 → ℝ) ↦
          u t p.1.1.1 :=
      Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (Finset.measurable_sum _
        fun σ _ ↦ measurable_const.mul ((measurable_pi_apply σ).comp
          (measurable_fieldStrength.comp (measurable_fst.comp (measurable_fst.comp
            measurable_fst)))))).mul_const _)
    have hχ : Measurable fun p : ((Configuration e' r 1 × Configuration e' r 1) ×
        (CubicalCell Y (Fin n) 0 → AddCircle r)) × (CubicalCell Y (Fin n) 1 → ℝ) ↦ χ t p.2 :=
      (by fun_prop : Continuous fun E : CubicalCell Y (Fin n) 1 → ℝ ↦
        Complex.exp ((∑ b, temporalSlice t β b * E b : ℝ) * Complex.I)).measurable.comp
          measurable_snd
    exact (hu.mul hχ).mul (measurable_insStepMatrix_apply e' ev (cl t) (L t) (hkm t)
      ((hĀm t).comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
      (measurable_pi_iff.2 fun v ↦ measurable_subtype_coe.comp
        ((AddCircle.measurableEquivIco r 0).measurable.comp
          (((measurable_pi_apply v).comp (measurable_snd.comp measurable_fst)).add_const _)))
      (measurable_snd.comp measurable_fst) measurable_snd l l')
  have hdom (t : T) (z : (Configuration e' r 1 × Configuration e' r 1) ×
      (CubicalCell Y (Fin n) 0 → AddCircle r)) (E : CubicalCell Y (Fin n) 1 → ℝ) :
      ∑ l, ∑ l', ‖(Real.exp (-(∑ b, (E b + temporalSlice t
        (0 : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) b) ^ 2) / 2) : ℂ) * Φ t z E l l'‖ ≤
        (∑ t, C' t) * Real.exp (-(min ε' (1 / 2) / 2 * ∑ b, E b ^ 2)) := by
    have h (l l') : ‖(Real.exp (-(∑ b, (E b + temporalSlice t
        (0 : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℝ) b) ^ 2) / 2) : ℂ) * Φ t z E l l'‖ =
        ‖(Real.exp (-(∑ b, E b ^ 2) / 2) : ℂ) * insStepMatrix e' s ev (cl t) (L t) (kr t)
          (Ā t z.1.1) (lift t z.2) z.2 E l l'‖ := by
      simp only [Φ, u, χ, h0t, Pi.zero_apply, add_zero, Matrix.smul_apply, smul_eq_mul,
        norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    simp only [h]
    exact (hC' t (Ā t z.1.1) (lift t z.2) z.2 E).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun t _ ↦ hC'0 t) (Finset.mem_univ t)) (Real.exp_pos _).le)
  have key := integral_exp_mul_sliceInsTransferWeight_eq_integral_of_le (τ := τ) hr e
    (fun I I' ↦ measurable_slabMatrix_apply τ e' γ w ρ M ev bgs I I') hCN 0 hΦm
    (Finset.sum_nonneg fun t _ ↦ hC'0 t) (by positivity : (0 : ℝ) < min ε' (1 / 2) / 2) hdom
  simp only [Φ, u, χ, lift, h0s, h0t, Pi.zero_apply, add_zero] at key
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_))
    (key.trans (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)))
  swap
  · -- the magnetic characters leave the fibre densities
    refine congrArg (_ * ·) (congrArg _ (funext fun i ↦ ?_))
    ext l l'
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← cfibreDensity_const_mul hr.ne']
    congr 1
    funext E
    ring
  -- the curvature character is the product of the slab characters
  beta_reduce
  rw [sliceInsTransferWeight_smul, mul_assoc]
  refine congrArg (_ * ·) (congrArg₂ (· * ·) ?_ ?_)
  · rw [cexp_sum_mul_fieldStrength_eq_prod τ e' β c, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm
  -- the insertions read at the lifts of the slices and of the temporal phases
  let Ā₀ : Fin (k + 2) → CubicalCell Y (Fin n) 1 → ℝ :=
    fun i ↦ Ā (e i) (configurationSlice τ e' r 1 (e i) c)
  let ā₀ : Fin (k + 2) → CubicalCell Y (Fin n) 0 → ℝ :=
    fun i ↦ lift (e i) (temporalPhase τ e' r (e i) c)
  have hā (i : Fin (k + 2)) (v : CubicalCell Y (Fin n) 0) :
      (ā₀ i v : AddCircle r) = temporalPhase τ e' r (t' (e i) • τ) (c + β₀) v := by
    rw [ht']
    simp only [ā₀, lift, AddCircle.coe_equivIco, temporalPhase, temporalSlice, map_add,
      Pi.add_apply]
  have hins (i : Fin (k + 2)) : liftRead (timeHom τ e') (latticeInsKernel (timeHom τ e')
      (fun j ↦ lowerChamber (e i) (cl (e i) j)) (fun _ ↦ Fin.last (n + 1)) 1 ε w ρ q
        (t' (e i)) (L (e i)) (yJ (e i)) (kr (e i))) (c + β₀) =
      chamberInsKernel (timeHom τ e') (fun j ↦ lowerChamber (e i) (cl (e i) j))
        (fun _ ↦ Fin.last (n + 1)) 1 ε w ρ q (siteEval (yJ (e i))) (linkGradient (L (e i)))
        (kr (e i)) (fun σ ↦ (Ā₀ i + coboundary e' 0 (ā₀ i) +
          temporalSlice (e i) (fieldStrength (timeSteps τ e') r 1 c))
            (linkEquiv (Fintype.linearCombination ℤ e' (L (e i) σ).1, (L (e i) σ).2)))
        (fun σ ↦ Ā₀ i (linkEquiv (Fintype.linearCombination ℤ e' (L (e i) σ).1, (L (e i) σ).2)))
        (fun y ↦ ā₀ i (vertexEquiv (Fintype.linearCombination ℤ e' y))) := by
    have h := liftRead_latticeInsKernel_eq (p := timeHom τ e')
      (x := fun j ↦ lowerChamber (e i) (cl (e i) j)) (b := fun _ ↦ Fin.last (n + 1)) hr.ne' 1 ε
      w ρ hrq (t' (e i)) (L (e i)) (yJ (e i)) (hk (e i)) c β₀ hβ₀ (Ā₀ := Ā₀ i) (ā₀ := ā₀ i)
      (fun b ↦ by rw [ht', map_add]; exact hĀ (e i) _ b) (hā i)
      (fun σ hσ ↦ by rw [ht']; exact hĀF (e i) _ σ hσ) (hlo (e i)) (hhi (e i)) (hH (e i))
      (hS (e i)) (hJ (e i))
    rwa [ht'] at h
  have ha (i : Fin (k + 2)) (j : J (e i)) :
      ((siteEval (yJ (e i)) (fun y ↦ ā₀ i (vertexEquiv (Fintype.linearCombination ℤ e' y))) j :
        ℝ) : AddCircle r) = temporalPhase τ e' r (e i) c (vertexEquiv (cl (e i) j).1) +
          if e i = t₀ then ((r / 2 : ℝ) : AddCircle r) else 0 := by
    have h := coe_siteEval_eq_temporalPhase_add τ e' hr.ne' hβ₀s c (t' (e i)) (hā i) (yJ (e i))
      (cl (e i)) (hcl (e i)) j
    rwa [ht'] at h
  simp only [hins]
  refine (berezin_mul_chamberInsKernel_eq_sliceInsTransferWeight τ e' e he hγ hγγ hγ0 hev hw0
    hwl hρ M bgs t₀ c hrq hε (fun i ↦ cl (e i)) (fun i ↦ hc (e i))
    (fun i ↦ siteEval (yJ (e i))) (fun i ↦ linkGradient (L (e i))) (fun i ↦ kr (e i))
    (fun i ↦ hkr (e i)) _ _ _ ha).trans ?_
  rw [← sliceInsTransferWeight_smul]
  refine congrArg _ (funext fun i ↦ ?_)
  simp only [insStepMatrix, linkGradient_eq_coboundary]
  congr 2
  refine congrArg (·⁻¹) (Finset.prod_congr rfl fun σ _ ↦ congrArg _ ?_)
  simp only [Pi.add_apply]
  ring

section Sector

variable {m : Fin n → ℕ} [∀ i, NeZero (m i)]
  (sec : (Set.powersetCard (Fin n) 2 → ℤ) →+ cocycles ℤ (torusSteps m) 2)
  (hsec : ∀ w, periods 0 ((sec w : cocycles ℤ (torusSteps m) 2) :
    CubicalCell (∀ i, ZMod (m i)) (Fin n) 2 → ℤ) = w)

omit [DecidableEq T] in
/-- **The insertion read at the σ₀-unfolded lift** ([LP1, proof of
prop:diag-coordinate-insertions]: the unfolded path variables are local lifts, so "gauge
invariance allows the insertion to be read directly at the path variables"): on the torus
`∏ ℤ/mᵢ`, if the slice of the fermion configuration `c + β` at `t₀ τ` is the split configuration
`[A, s(w)]` and the section cocycle `s(w)` vanishes on the plaquettes `H` over the box (the free
column), then `G[k]` on `c + β` is `chamberInsKernel` at the representative `A`. -/
theorem liftRead_latticeInsKernel_eq_sectorEquiv {X : Type*} [AddCommGroup X] [DecidableEq X]
    {p : (Fin (n + 1) → ℤ) →+ X} {J : Type*} [Fintype J] [LinearOrder (J × Fin 2 × s)]
    {x : J → X × SignedPerm (Fin (n + 1))} {b : J → Fin (n + 2)} {S : Type*} [Fintype S]
    (hr : r ≠ 0) (V : Matrix s s ℂ) (ε : s → ℤˣ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {q : ℝ}
    (hrq : r * q = 2 * Real.pi) (t₀ : ℤ) (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hk : ∀ A' A a, k (A' + linkGradient L a) (A + linkGradient L a) *
      fockWeight (modePhase q (siteEval yJ) a) = fockWeight (modePhase q (siteEval yJ) a) * k A' A)
    (c β : Configuration (timeSteps τ (torusSteps m)) r 1)
    (hβ : fieldStrength (timeSteps τ (torusSteps m)) r 1 β = 0)
    {wf : Set.powersetCard (Fin n) 2 → ℤ} {A : CubicalCell (∀ i, ZMod (m i)) (Fin n) 1 → ℝ}
    (hcA : sectorEquiv sec hsec (wf, (A : ClosedShiftQuotient (torusSteps m) r 1)) =
      configurationSlice τ (torusSteps m) r 1 (t₀ • τ) (c + β))
    {ā₀ : CubicalCell (∀ i, ZMod (m i)) (Fin n) 0 → ℝ}
    (ha : ∀ v, (ā₀ v : AddCircle r) = temporalPhase τ (torusSteps m) r (t₀ • τ) (c + β) v)
    {H : Set (CubicalCell (∀ i, ZMod (m i)) (Fin n) 2)}
    (hsH : ∀ σ ∈ H, ((sec wf : cocycles ℤ (torusSteps m) 2) :
      CubicalCell (∀ i, ZMod (m i)) (Fin n) 2 → ℤ) σ = 0)
    {lo hi : Fin (n + 1) → ℤ} (hlo : lo 0 = 2 * t₀ - 1) (hhi : hi 0 = 2 * t₀ + 3)
    (hH : ∀ σ ∈ boxCells coordFrame (fun i ↦ lo i.succ) (fun i ↦ hi i.succ) 2,
      (⟨Fintype.linearCombination ℤ (torusSteps m) σ.site, σ.dirs⟩ :
        CubicalCell (∀ i, ZMod (m i)) (Fin n) 2) ∈ H)
    (hS : ∀ σ, linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ) ∈ boxCells coordFrame lo hi 1 ∧
      linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ) ∈ boxCells coordFrame lo hi 1 ∧
      linkEquiv (Fin.cons t₀ (L σ).1, 0) ∈ boxCells coordFrame lo hi 1 ∧
      linkEquiv (Fin.cons t₀ ((L σ).1 + Pi.single (L σ).2 1), 0) ∈ boxCells coordFrame lo hi 1)
    (hJ : ∀ j, linkEquiv (Fin.cons t₀ (yJ j), 0) ∈ boxCells coordFrame lo hi 1) :
    liftRead (timeHom τ (torusSteps m)) (latticeInsKernel p x b V ε w ρ q t₀ L yJ k) (c + β) =
      chamberInsKernel p x b V ε w ρ q (siteEval yJ) (linkGradient L) k
        (fun σ ↦ (A + coboundary (torusSteps m) 0 ā₀ +
          temporalSlice (t₀ • τ) (fieldStrength (timeSteps τ (torusSteps m)) r 1 c))
            (linkEquiv (Fintype.linearCombination ℤ (torusSteps m) (L σ).1, (L σ).2)))
        (fun σ ↦ A (linkEquiv (Fintype.linearCombination ℤ (torusSteps m) (L σ).1, (L σ).2)))
        (fun y ↦ ā₀ (vertexEquiv (Fintype.linearCombination ℤ (torusSteps m) y))) := by
  refine liftRead_latticeInsKernel_eq hr V ε w ρ hrq t₀ L yJ hk c β hβ (fun b' ↦ ?_) ha
    (fun σ hσ ↦ ?_) hlo hhi hH hS hJ
  · rw [← hcA, sectorEquiv_apply_mk, phase_mk]
  · have hF := fieldStrength_sectorEquiv (r := r) sec hsec wf A
    rw [hcA, fieldStrength_configurationSlice, map_add, hβ, add_zero,
      ← fieldStrength_configurationSlice] at hF
    have h2 := congrFun hF σ
    simp only [Pi.add_apply, hsH σ hσ, Int.cast_zero, mul_zero, add_zero] at h2
    exact h2.symm

/-- **The σ₀-unfolded representative lifts the phases** of the configuration. -/
theorem coe_sectorRep_apply (c : Configuration (torusSteps m) r 1)
    (b : CubicalCell (∀ i, ZMod (m i)) (Fin n) 1) :
    (sectorRep r sec hsec c b : AddCircle r) = phase (torusSteps m) r 1 c b := by
  have hc := (sectorEquiv sec hsec).apply_symm_apply c
  rw [sectorEquiv_symm_eq_sectorRep, sectorEquiv_apply_mk] at hc
  conv_rhs => rw [← hc, phase_mk]

/-- **Off the support of the sections the σ₀-unfolded representative carries the curvature of
the configuration** (`F = d A + r s(w)`, `fieldStrength_sectorEquiv`). -/
theorem coboundary_sectorRep_apply (c : Configuration (torusSteps m) r 1)
    {σ : CubicalCell (∀ i, ZMod (m i)) (Fin n) 2}
    (hσ : ∀ w, ((sec w : cocycles ℤ (torusSteps m) 2) :
      CubicalCell (∀ i, ZMod (m i)) (Fin n) 2 → ℤ) σ = 0) :
    coboundary (torusSteps m) 1 (sectorRep r sec hsec c) σ =
      fieldStrength (torusSteps m) r 1 c σ := by
  have hc := (sectorEquiv sec hsec).apply_symm_apply c
  rw [sectorEquiv_symm_eq_sectorRep] at hc
  have h := congrFun (fieldStrength_sectorEquiv (r := r) sec hsec
    (periods 0 ((boxRep (torusSteps m) r 1 c).2 : CubicalCell (∀ i, ZMod (m i)) (Fin n) 2 → ℤ))
    (sectorRep r sec hsec c)) σ
  rw [hc] at h
  rw [h]
  simp [hσ]

omit [DecidableEq T] in
/-- **The σ₀-unfolded lifts satisfy the lift hypotheses** `hĀm`, `hĀ`, `hĀF` of
`integral_exp_mul_berezin_liftRead_eq_integral` on `∏ ℤ/mᵢ` (the witness): for a flat `β₀` and
sections vanishing over `H` (the free column), `Āₜ(x) = sectorRep (x + β₀ₜ)` is measurable, lifts
the phases of `x + β₀ₜ` and has the curvature of `x` on `H`. -/
theorem sectorRep_add_configurationSlice_isLift (hr : r ≠ 0)
    {β₀ : Configuration (timeSteps τ (torusSteps m)) r 1}
    (hβ₀ : fieldStrength (timeSteps τ (torusSteps m)) r 1 β₀ = 0) (t : T)
    {H : Set (CubicalCell (∀ i, ZMod (m i)) (Fin n) 2)}
    (hsH : ∀ w, ∀ σ ∈ H, ((sec w : cocycles ℤ (torusSteps m) 2) :
      CubicalCell (∀ i, ZMod (m i)) (Fin n) 2 → ℤ) σ = 0) :
    Measurable (fun x ↦ sectorRep r sec hsec (x + configurationSlice τ (torusSteps m) r 1 t β₀)) ∧
      (∀ x b, (sectorRep r sec hsec (x + configurationSlice τ (torusSteps m) r 1 t β₀) b :
        AddCircle r) =
          phase (torusSteps m) r 1 (x + configurationSlice τ (torusSteps m) r 1 t β₀) b) ∧
      ∀ x, ∀ σ ∈ H, coboundary (torusSteps m) 1
        (sectorRep r sec hsec (x + configurationSlice τ (torusSteps m) r 1 t β₀)) σ =
          fieldStrength (torusSteps m) r 1 x σ := by
  refine ⟨?_, fun x b ↦ coe_sectorRep_apply sec hsec _ b, fun x σ hσ ↦ ?_⟩
  · have h := measurable_add_mk (e := torusSteps m) (r := r) (k := 1)
      (Quotient.out (configurationSlice τ (torusSteps m) r 1 t β₀))
    rw [QuotientAddGroup.out_eq'] at h
    exact (measurable_sectorRep sec hsec hr).comp h
  · rw [coboundary_sectorRep_apply sec hsec _ fun w ↦ hsH w σ hσ, map_add,
      fieldStrength_configurationSlice, hβ₀]
    simp [spatialSlice]

end Sector

end AbelianGauge
