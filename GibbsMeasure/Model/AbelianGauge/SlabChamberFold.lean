/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabChamber
public import GibbsMeasure.Model.AbelianGauge.SlabLayer

/-!
# Reflection-symmetric chamber slab integrands and the fold inequality of the chamber functional

The slab integrands `chamberSlabIntegrand` of the chamber functional carry the Maxwell weight of
the lower mirror and the site-plane crossing weights at the lower end, the antiperiodic seam at
one slab and the closing parity at the last. The slab fermion matrices of even elements conserve
the parity, so the seam cancels the closing parity in the trace
(`trace_prod_chamberSlabIntegrand_seam`); splitting the Maxwell weights of the mirrors and the
site-plane weights in halves between the two adjacent slabs leaves the trace unchanged
(`trace_prod_chamberSlabIntegrand_eq_sym`). The resulting **reflection-symmetric slab integrand**

`G♯(D) = e^{-‖F(x')‖²/4} e^{-‖F(x)‖²/4} e^{-‖F^el‖²/2} 𝔑̂[e^{G(B(x')⋆)} Y_u] φ 𝔑̂[e^{G(B(x))} Y_l]`

(`chamberSymSlabIntegrand`, with the weighted slab fermion matrices `𝔑̂ = ω^{1/2} 𝔑 ω'^{1/2}`)
is carried by the reflection of the slab to the symmetric integrand with the reflected
insertions exchanged, `Θ G♯[Y_u, Y_l] = G♯[Θ Y_l, Θ Y_u]`
(`reflectIntegrand_chamberSymSlabIntegrand`, [LP] `eq:slab-operator-rules` and
`eq:slab-matrix-adjoint` for the chamber functional). Hence the
chamber functional with half-slab insertions is the slab trace of uniform symmetric integrands
(`chamberFunctional_halfSlab_eq_integral_trace_sym`), and the layered slab Hölder inequality gives
the fold inequality of the chamber functional in the time direction
(`norm_chamberFunctional_halfSlab_pow_le_prod_fold`, [LP] `eq:slab-fold-holder`): for fixed even
insertions in `2N + 2` layers of `H` slabs,

`|Z_𝕋[𝔊]|^{2N+2} ≤ ∏ᵢ |Z_𝕋[fold_i 𝔊]|`,

`fold_i 𝔊` the insertions of the layer `i` copied to every layer, reflected in the even ones
(`foldInsertionU`, `foldInsertionL`).

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 `eq:slab-matrix-adjoint`, `eq:slab-operator-rules`, `eq:slab-trace`, Proposition
  `prop:slab-fold-holder`; §5.1 the weighted matrices `\widehat N`.
-/

@[expose] public section

open Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [DecidableEq Y]
  [Fintype T] [Fintype Y] {n : ℕ} (τ : T) (e' : Fin n → Y) {r : ℝ} {s : Type*} [Fintype s]
  [DecidableEq s] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)]

/-! ### The seam cancels the closing parity -/

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- The closing parity commutes with the slab integrands of even insertions. -/
theorem commute_fockParity_chamberSlabIntegrand (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (σ : ℂ) {Yu Yl : SlabData e' r 0 → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)}
    {D : SlabData e' r 0}
    (hYu : Yu D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    (hYl : Yl D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))) :
    Commute fockParity (chamberSlabIntegrand τ e' s γ w ρ M ev bgs σ 1 Yu Yl D) := by
  refine Commute.smul_right ?_ _
  refine ((commute_fockParity_slabFermionMatrix
    (Subalgebra.mul_mem _ (exp_gaussianForm_mem_even _) hYu)).mul_right
      (commute_fockParity_fockWeight _)).mul_right (((commute_fockParity_slabFermionMatrix
        (Subalgebra.mul_mem _ (exp_gaussianForm_mem_even _) hYl)).mul_right
          (commute_fockParity_fockWeight _)).mul_right (Commute.one_right _))

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The seam sign and the closing parity as powers of the parity**: for even insertions,
the slab integrand with the seam sign `-1` and the closing factor `P` is `P^a` times the slab
integrand without them. -/
theorem chamberSlabIntegrand_ite (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (b b' : Prop) [Decidable b]
    [Decidable b'] {Yu Yl : SlabData e' r 0 → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)}
    {D : SlabData e' r 0}
    (hYu : Yu D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    (hYl : Yl D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))) :
    chamberSlabIntegrand τ e' s γ w ρ M ev bgs (if b then -1 else 1)
        (if b' then fockParity else 1) Yu Yl D =
      fockParity ^ ((if b then 1 else 0) + (if b' then 1 else 0)) *
        chamberSlabIntegrand τ e' s γ w ρ M ev bgs 1 1 Yu Yl D := by
  have key : ∀ {M' : Type _} [Monoid M'] (P U W L S : M') (a b : ℕ), Commute P U → Commute P W →
      Commute P L → Commute P S →
      U * (P ^ a * W) * (L * S * P ^ b) = P ^ a * P ^ b * (U * W * (L * S * 1)) := by
    intro M' _ P U W L S a b hU hW hL hS
    have h1 : U * P ^ a = P ^ a * U := ((hU.pow_left a).eq).symm
    have hX : Commute (P ^ b) (U * (W * (L * S))) :=
      (hU.mul_right (hW.mul_right (hL.mul_right hS))).pow_left b
    calc U * (P ^ a * W) * (L * S * P ^ b) = U * P ^ a * (W * (L * S)) * P ^ b := by
          simp only [mul_assoc]
      _ = P ^ a * (U * (W * (L * S)) * P ^ b) := by rw [h1]; simp only [mul_assoc]
      _ = P ^ a * (P ^ b * (U * (W * (L * S)))) := by rw [hX.eq]
      _ = P ^ a * P ^ b * (U * W * (L * S * 1)) := by simp only [mul_assoc, mul_one]
  have hσ : fockWeight (fun m ↦ (linkWeight w ρ ev m : ℂ) *
      ((if b then -1 else 1) * slabModePhase s (D.2.1 0) m)) =
        fockParity ^ (if b then 1 else 0) * fockWeight (fun m ↦ (linkWeight w ρ ev m : ℂ) *
          (1 * slabModePhase s (D.2.1 0) m)) := by
    have hs : (fockParity : Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2))
        (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ) ^ (if b then 1 else 0) =
          fockWeight (fun _ ↦ if b then (-1 : ℂ) else 1) := by
      split_ifs
      · rw [pow_one, fockWeight_neg_one]
      · rw [pow_zero, fockWeight_one]
    rw [hs, fockWeight_mul]
    congr 1
    funext m
    simp only [Pi.mul_apply]
    split_ifs <;> ring
  have hP : (if b' then fockParity else 1 : Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2))
      (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ) = fockParity ^ (if b' then 1 else 0) := by
    split_ifs <;> simp
  rw [chamberSlabIntegrand, chamberSlabIntegrand, hσ, hP, Matrix.mul_smul, pow_add,
    key _ _ _ _ _ _ _ (commute_fockParity_slabFermionMatrix
      (Subalgebra.mul_mem _ (exp_gaussianForm_mem_even _) hYu))
      (commute_fockParity_fockWeight _) (commute_fockParity_slabFermionMatrix
        (Subalgebra.mul_mem _ (exp_gaussianForm_mem_even _) hYl))
      (commute_fockParity_fockWeight _)]

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The seam cancels the closing parity** in the trace of the slab integrands with even
insertions: the slab fermion matrices of even elements conserve the parity. -/
theorem trace_prod_chamberSlabIntegrand_seam {k : ℕ} (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (i₀ : Fin (k + 2))
    (Yu Yl : Fin (k + 2) → SlabData e' r 0 → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (D : Fin (k + 2) → SlabData e' r 0)
    (hYu : ∀ i, Yu i (D i) ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    (hYl : ∀ i, Yl i (D i) ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))) :
    trace (List.ofFn fun i ↦ chamberSlabIntegrand τ e' s γ w ρ M ev bgs
        (if i = i₀ then -1 else 1) (if i = Fin.last (k + 1) then fockParity else 1)
        (Yu i) (Yl i) (D i)).prod =
      trace (List.ofFn fun i ↦ chamberSlabIntegrand τ e' s γ w ρ M ev bgs 1 1
        (Yu i) (Yl i) (D i)).prod := by
  have hite (i : Fin (k + 2)) := chamberSlabIntegrand_ite τ e' γ w ρ M ev bgs (i = i₀)
    (i = Fin.last (k + 1)) (hYu i) (hYl i)
  simp only [hite]
  rw [List.prod_ofFn_pow_mul _ _ fun i ↦
    commute_fockParity_chamberSlabIntegrand τ e' γ w ρ M ev bgs 1 (hYu i) (hYl i)]
  have h2 : ∑ i : Fin (k + 2), ((if i = i₀ then 1 else 0) +
      (if i = Fin.last (k + 1) then 1 else 0)) = 2 := by
    simp [Finset.sum_add_distrib]
  rw [h2, pow_two, fockParity_mul_self, Matrix.one_mul]

/-! ### The reflection-symmetric slab integrand -/

variable (s) in
/-- **The matrix part of the reflection-symmetric slab integrand**, as a function of the link
fields of the upper and lower slices and the temporal phases: the weighted slab fermion matrices
`𝔑̂ = ω^{1/2} 𝔑 ω'^{1/2}` of the upper and lower half-slabs (site-plane weights at the mirrors,
link-plane weights at the time links) around the phases of the time links. -/
noncomputable def chamberSymSlabMatrix (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (Yu Yl : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (z : (CubicalCell Y (Fin n) 1 → Circle) × (CubicalCell Y (Fin n) 1 → Circle) ×
      (CubicalCell Y (Fin n) 0 → AddCircle r)) :
    Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ :=
  weightedSlabFermionMatrix (siteWeight w ρ ev) (linkWeight w ρ ev)
      (IsNilpotent.exp (gaussianForm (spatialBlock τ e' γ w ρ M z.1)ᴴ) * Yu) *
    fockWeight (fun m ↦ slabModePhase s z.2.2 m) *
    weightedSlabFermionMatrix (linkWeight w ρ ev) (siteWeight w ρ ev)
      (IsNilpotent.exp (gaussianForm (spatialBlock τ e' γ w ρ M z.2.1)) * Yl)

variable (s) in
/-- **The reflection-symmetric slab integrand of the chamber functional** for slabs of one step:
the Maxwell weights of the two mirror slices split in halves, the Maxwell weight of the electric
field, and the matrix part `chamberSymSlabMatrix` at the link fields of the slices and the
temporal phases, with the insertions `Yu D`, `Yl D` of the upper and lower half-slabs. -/
noncomputable def chamberSymSlabIntegrand (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (Yu Yl : SlabData e' r 0 → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (D : SlabData e' r 0) :
    Matrix (Finset (SlabIndex s n Y ×ₗ Fin 2)) (Finset (SlabIndex s n Y ×ₗ Fin 2)) ℂ :=
  ((Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 1) q ^ 2) / 4) *
      Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4) *
      Real.exp (-(∑ b, D.2.2 0 b ^ 2) / 2) : ℝ) : ℂ) •
    chamberSymSlabMatrix τ e' s γ w ρ M ev (Yu D) (Yl D)
      (bgs * linkField (D.1 1), bgs * linkField (D.1 0), D.2.1 0)

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- The matrix part of the symmetric slab integrand is the matrix part of the slab integrand
with the site-plane weights split at its two ends. -/
theorem chamberSymSlabMatrix_eq {w : Fin (n + 2) → ℝ} (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) {ev : s → ℝ} (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    (γ : Fin (n + 1) → Matrix s s ℂ) (M : ℝ)
    (Yu Yl : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (z : (CubicalCell Y (Fin n) 1 → Circle) × (CubicalCell Y (Fin n) 1 → Circle) ×
      (CubicalCell Y (Fin n) 0 → AddCircle r)) :
    chamberSymSlabMatrix τ e' s γ w ρ M ev Yu Yl z =
      fockWeight (fun m ↦ (√(siteWeight w ρ ev m) : ℂ)) *
        (slabFermionMatrix (IsNilpotent.exp (gaussianForm (spatialBlock τ e' γ w ρ M z.1)ᴴ) *
            Yu) *
          fockWeight (fun m ↦ (linkWeight w ρ ev m : ℂ) * (1 * slabModePhase s z.2.2 m)) *
          slabFermionMatrix (IsNilpotent.exp (gaussianForm (spatialBlock τ e' γ w ρ M z.2.1)) *
            Yl)) *
        fockWeight (fun m ↦ (√(siteWeight w ρ ev m) : ℂ)) := by
  have hl : fockWeight (fun m ↦ (√(linkWeight w ρ ev m) : ℂ)) *
      fockWeight (fun m ↦ slabModePhase s z.2.2 m) *
      fockWeight (fun m ↦ (√(linkWeight w ρ ev m) : ℂ)) =
      fockWeight (fun m ↦ (linkWeight w ρ ev m : ℂ) * (1 * slabModePhase s z.2.2 m)) := by
    rw [fockWeight_mul, fockWeight_mul]
    congr 1
    funext m
    simp only [Pi.mul_apply]
    have h := Real.mul_self_sqrt (linkWeight_nonneg hwl hρ hev m)
    calc (√(linkWeight w ρ ev m) : ℂ) * slabModePhase s z.2.2 m * √(linkWeight w ρ ev m) =
        ((√(linkWeight w ρ ev m) * √(linkWeight w ρ ev m) : ℝ) : ℂ) *
          slabModePhase s z.2.2 m := by push_cast; ring
      _ = _ := by rw [h]; ring
  simp only [chamberSymSlabMatrix, weightedSlabFermionMatrix, ← hl]
  simp only [Matrix.mul_assoc]

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The symmetric slab integrands have the trace of the slab integrands**: around a cycle of
slabs of one step whose mirrors match, `(D (i + 1)).1 1 = (D i).1 0`, the halves of the Maxwell
weights of the mirrors and of the site-plane weights recombine. -/
theorem trace_prod_chamberSlabIntegrand_eq_sym {k : ℕ} {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0)
    (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ} (hρ : |ρ| ≤ 1) {ev : s → ℝ}
    (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1) (γ : Fin (n + 1) → Matrix s s ℂ) (M : ℝ)
    (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (Yu Yl : Fin (k + 2) → SlabData e' r 0 → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (D : Fin (k + 2) → SlabData e' r 0)
    (hD : ∀ i, (D (finRotate (k + 2) i)).1 1 = (D i).1 0) :
    trace (List.ofFn fun i ↦ chamberSlabIntegrand τ e' s γ w ρ M ev bgs 1 1
        (Yu i) (Yl i) (D i)).prod =
      trace (List.ofFn fun i ↦ chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs
        (Yu i) (Yl i) (D i)).prod := by
  set S := fockWeight (fun m : SlabIndex s n Y ×ₗ Fin 2 ↦ (√(siteWeight w ρ ev m) : ℂ))
  have hSS : S * S = fockWeight (fun m ↦ (siteWeight w ρ ev m : ℂ)) :=
    fockWeight_sqrt_mul_self (siteWeight_nonneg hw0 hρ hev)
  set X := fun i ↦ slabFermionMatrix (IsNilpotent.exp (gaussianForm
      (spatialBlock τ e' γ w ρ M (bgs * linkField ((D i).1 1)))ᴴ) * Yu i (D i)) *
    fockWeight (fun m ↦ (linkWeight w ρ ev m : ℂ) * (1 * slabModePhase s ((D i).2.1 0) m)) *
    slabFermionMatrix (IsNilpotent.exp (gaussianForm
      (spatialBlock τ e' γ w ρ M (bgs * linkField ((D i).1 0)))) * Yl i (D i))
  set g : Configuration e' r 1 → ℝ := fun x ↦ Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 4)
  set h : SlabData e' r 0 → ℝ := fun D ↦ Real.exp (-(∑ b, D.2.2 0 b ^ 2) / 2)
  have hl (i : Fin (k + 2)) : chamberSlabIntegrand τ e' s γ w ρ M ev bgs 1 1 (Yu i) (Yl i) (D i) =
      ((g ((D i).1 0) * g ((D i).1 0) * h (D i) : ℝ) : ℂ) • (X i * (S * S)) := by
    rw [hSS]
    simp only [chamberSlabIntegrand, X, g, h, Matrix.mul_one, Matrix.mul_assoc]
    congr 2
    simp only [← Real.exp_add]
    congr 1
    ring
  have hr (i : Fin (k + 2)) : chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs (Yu i) (Yl i) (D i) =
      ((g ((D i).1 1) * g ((D i).1 0) * h (D i) : ℝ) : ℂ) • (S * X i * S) := by
    simp only [chamberSymSlabIntegrand, chamberSymSlabMatrix_eq τ e' hwl hρ hev, X, g, h, S]
  simp only [hl, hr, List.prod_ofFn_smul, trace_smul]
  rw [trace_list_ofFn_prod_mul_mul]
  congr 1
  have hg : ∏ i, ((g ((D i).1 1) : ℝ) : ℂ) = ∏ i, ((g ((D i).1 0) : ℝ) : ℂ) := by
    rw [← Fintype.prod_equiv (finRotate (k + 2))
      (fun i ↦ ((g ((D (finRotate (k + 2) i)).1 1) : ℝ) : ℂ))
      (fun i ↦ ((g ((D i).1 1) : ℝ) : ℂ)) fun _ ↦ rfl]
    simp only [hD]
  simp only [Complex.ofReal_mul, Finset.prod_mul_distrib, hg]

omit [DecidableEq T] [DecidableEq Y] [Fintype T] [Fintype Y] [DecidableEq s]
  [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- The mirrors of consecutive slabs of one step match: the upper slice of the slab below is
the lower slice of the slab. -/
theorem restrictSlab_oneStepTimes_finRotate {k : ℕ} {e : Fin (k + 2) ≃ T}
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) (x : Configuration (timeSteps τ e') r 1)
    (i : Fin (k + 2)) :
    (restrictSlab τ e' r (oneStepTimes e) (finRotate (k + 2) i) (sliceData τ e' r x)).1 1 =
      (restrictSlab τ e' r (oneStepTimes e) i (sliceData τ e' r x)).1 0 := by
  rw [restrictSlab_oneStepTimes, restrictSlab_oneStepTimes]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [he]

open MeasureTheory in
/-- **The chamber functional with half-slab insertions as the slab trace of the symmetric slab
integrands** ([LP] `eq:slab-trace`): the seam cancels the closing parity and the weights of the
mirrors split between the adjacent slabs, so every slab carries the same symmetric integrand
`chamberSymSlabIntegrand` with its insertions. -/
theorem chamberFunctional_halfSlab_eq_integral_trace_sym {k : ℕ} (e : Fin (k + 2) ≃ T)
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (Yu Yl : Fin (k + 2) → SlabData e' r 0 → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (hYu : ∀ i D,
      Yu i D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    (hYl : ∀ i D,
      Yl i D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))) :
    chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs t₀) r (fun c ↦
      (List.ofFn fun j ↦ ExteriorAlgebra.map (halfSlabEmb τ e ev j) (pairBlocks
        (fun i ↦ Yu i (restrictSlab τ e' r (oneStepTimes e) i (sliceData τ e' r
          (configurationCongr r 1 (fun_timeHom_single τ e') c))))
        (fun i ↦ Yl i (restrictSlab τ e' r (oneStepTimes e) i (sliceData τ e' r
          (configurationCongr r 1 (fun_timeHom_single τ e') c)))) j)).prod) =
      ∫ x : Configuration (timeSteps τ e') r 1, trace (List.ofFn fun i ↦
        chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs (Yu i) (Yl i)
          (restrictSlab τ e' r (oneStepTimes e) i (sliceData τ e' r x))).prod := by
  rw [chamberFunctional_eq_integral, ← integral_configurationCongr (fun_timeHom_single τ e')]
  refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
  dsimp only
  refine Eq.trans ?_ ((exp_mul_berezin_exp_chamberDirac_mul_eq_trace τ e' e he hγ hγγ hγ0 hev w
    ρ M bgs t₀ Yu Yl hYu hYl (configurationCongr r 1 (fun_timeHom_single τ e') c)).trans
      ((trace_prod_chamberSlabIntegrand_seam τ e' γ w ρ M ev bgs (e.symm t₀) Yu Yl
        (fun i ↦ restrictSlab τ e' r (oneStepTimes e) i (sliceData τ e' r
          (configurationCongr r 1 (fun_timeHom_single τ e') c))) (fun i ↦ hYu i _)
        fun i ↦ hYl i _).trans
        (trace_prod_chamberSlabIntegrand_eq_sym τ e' hw0 hwl hρ hev γ M bgs Yu Yl _
          (restrictSlab_oneStepTimes_finRotate τ e' he
            (configurationCongr r 1 (fun_timeHom_single τ e') c)))))
  rw [fieldStrength_configurationCongr, linkField_configurationCongr]

/-! ### The reflection rule -/

omit [AddCommGroup Y] [DecidableEq Y] [Fintype T] [DecidableEq s]
  [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
theorem conj_slabModePhase (θ : CubicalCell Y (Fin n) 0 → AddCircle r)
    (m : SlabIndex s n Y ×ₗ Fin 2) :
    (starRingEnd ℂ) (slabModePhase s (-θ) m) = slabModePhase s θ m := by
  simp only [slabModePhase, Pi.neg_apply, AddCircle.toCircle_neg, _root_.inv_zpow,
    Circle.coe_inv_eq_conj, Complex.conj_conj]

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
theorem conjTranspose_fockWeight {κ : Type*} [LinearOrder κ] (c : κ ×ₗ Fin 2 → ℂ) :
    (fockWeight c)ᴴ = fockWeight fun m ↦ star (c m) := by
  simp [fockWeight, diagonal_conjTranspose, star_prod]

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The adjoint of a weighted slab fermion matrix** ([LP] `eq:slab-matrix-adjoint`):
`𝔑̂_{ω ω'}[e^{G(A)} x]ᴴ = 𝔑̂_{ω' ω}[e^{G(Aᴴ)} Θ x]`, `Θ x = reverse (pairConj x)`. -/
theorem conjTranspose_weightedSlabFermionMatrix_exp_mul {κ : Type*} [Fintype κ] [LinearOrder κ]
    (ω ω' : κ ×ₗ Fin 2 → ℝ) (A : Matrix κ κ ℂ) (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    (weightedSlabFermionMatrix ω ω' (IsNilpotent.exp (gaussianForm A) * x))ᴴ =
      weightedSlabFermionMatrix ω' ω (IsNilpotent.exp (gaussianForm Aᴴ) *
        CliffordAlgebra.reverse (mapSemilinear pairConj x)) := by
  simp only [weightedSlabFermionMatrix, conjTranspose_mul, conjTranspose_fockWeight,
    ← slabFermionMatrix_exp_gaussianForm_conjTranspose_mul, Complex.star_def, Complex.conj_ofReal,
    Matrix.mul_assoc]

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The reflection rule of the symmetric slab integrand** ([LP] `eq:slab-operator-rules`,
`eq:slab-matrix-adjoint`): the reflected symmetric slab integrand is the symmetric slab integrand
with the reflected insertions `Θ Y = reverse (pairConj Y)` of the reflected data, the lower one
in the upper half-slab and the upper one in the lower half-slab. -/
theorem reflectIntegrand_chamberSymSlabIntegrand (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (Yu Yl : SlabData e' r 0 → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)) :
    reflectIntegrand (chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs Yu Yl) =
      chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs
        (fun D ↦ CliffordAlgebra.reverse (mapSemilinear pairConj (Yl (reflectSlabData D))))
        (fun D ↦ CliffordAlgebra.reverse (mapSemilinear pairConj (Yu (reflectSlabData D)))) := by
  funext D
  simp only [reflectIntegrand, chamberSymSlabIntegrand, chamberSymSlabMatrix,
    conjTranspose_smul, conjTranspose_mul, conjTranspose_weightedSlabFermionMatrix_exp_mul,
    conjTranspose_conjTranspose, conjTranspose_fockWeight, Complex.star_def, Complex.conj_ofReal]
  have h0 : (reflectSlabData D).1 0 = D.1 1 := rfl
  have h1 : (reflectSlabData D).1 1 = D.1 0 := rfl
  have hθ : (reflectSlabData D).2.1 0 = -D.2.1 0 := rfl
  have hE : (reflectSlabData D).2.2 0 = -D.2.2 0 := rfl
  rw [h0, h1, hθ, hE]
  simp only [conj_slabModePhase, Pi.neg_apply, neg_sq, Matrix.mul_assoc]
  congr 2
  ring

/-! ### Fixed insertions: measurability and the Hilbert–Schmidt bound -/

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
theorem continuous_chamberSymSlabMatrix (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (ev : s → ℝ) (Yu Yl : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)) :
    Continuous (chamberSymSlabMatrix (r := r) τ e' s γ w ρ M ev Yu Yl) := by
  have hB : Continuous fun v : CubicalCell Y (Fin n) 1 → Circle ↦ spatialBlock τ e' γ w ρ M v :=
    ((continuous_chamberDirac (timeHom τ e') γ w ρ M).comp
      continuous_extendSpatial).matrix_submatrix _ _
  have hphase : ∀ m, Continuous fun θ : CubicalCell Y (Fin n) 0 → AddCircle r ↦
      slabModePhase s θ m := fun m ↦ by
    unfold slabModePhase
    exact continuous_subtype_val.comp ((continuous_zpow (G := Circle) _).comp
      (AddCircle.continuous_toCircle.comp (continuous_apply _)))
  have h1 : Continuous fun z : (CubicalCell Y (Fin n) 1 → Circle) ×
      (CubicalCell Y (Fin n) 1 → Circle) × (CubicalCell Y (Fin n) 0 → AddCircle r) ↦
      slabFermionMatrix (IsNilpotent.exp (gaussianForm (spatialBlock τ e' γ w ρ M z.1)ᴴ) * Yu) :=
    continuous_pi fun I ↦ continuous_pi fun I' ↦ (continuous_slabFermionMatrix_exp_mul Yu I I').comp
      ((hB.comp continuous_fst).matrix_conjTranspose)
  have h2 : Continuous fun z : (CubicalCell Y (Fin n) 1 → Circle) ×
      (CubicalCell Y (Fin n) 1 → Circle) × (CubicalCell Y (Fin n) 0 → AddCircle r) ↦
      slabFermionMatrix (IsNilpotent.exp (gaussianForm (spatialBlock τ e' γ w ρ M z.2.1)) * Yl) :=
    continuous_pi fun I ↦ continuous_pi fun I' ↦ (continuous_slabFermionMatrix_exp_mul Yl I I').comp
      (hB.comp continuous_snd.fst)
  have h3 : Continuous fun z : (CubicalCell Y (Fin n) 1 → Circle) ×
      (CubicalCell Y (Fin n) 1 → Circle) × (CubicalCell Y (Fin n) 0 → AddCircle r) ↦
      fockWeight (fun m ↦ slabModePhase s z.2.2 m) :=
    (continuous_pi fun I ↦ continuous_finsetProd _ fun m _ ↦
      (hphase m).comp continuous_snd.snd).matrix_diagonal
  exact (((continuous_const.matrix_mul h1).matrix_mul continuous_const).matrix_mul h3).matrix_mul
    ((continuous_const.matrix_mul h2).matrix_mul continuous_const)

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- The matrix part of the symmetric slab integrand with fixed insertions is bounded: the link
fields and the temporal phases range over compact tori. -/
theorem exists_norm_chamberSymSlabMatrix_le (hr : 0 < r) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ)
    (Yu Yl : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)) :
    ∃ K, ∀ z I I', ‖chamberSymSlabMatrix (r := r) τ e' s γ w ρ M ev Yu Yl z I I'‖ ≤ K := by
  have : Fact (0 < r) := ⟨hr⟩
  set G := fun z : (CubicalCell Y (Fin n) 1 → Circle) × (CubicalCell Y (Fin n) 1 → Circle) ×
      (CubicalCell Y (Fin n) 0 → AddCircle r) ↦ fun p :
        Finset (SlabIndex s n Y ×ₗ Fin 2) × Finset (SlabIndex s n Y ×ₗ Fin 2) ↦
      chamberSymSlabMatrix (r := r) τ e' s γ w ρ M ev Yu Yl z p.1 p.2
  have hG : Continuous G := continuous_pi fun p ↦
    ((continuous_apply p.2).comp (continuous_apply p.1)).comp
      (continuous_chamberSymSlabMatrix τ e' γ w ρ M ev Yu Yl)
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  exact ⟨K, fun z I I' ↦ (norm_le_pi_norm (G z) (I, I')).trans (hK _ (Set.mem_univ _))⟩

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The symmetric slab integrand with fixed insertions has measurable entries.** -/
theorem measurable_chamberSymSlabIntegrand_const (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (Yu Yl : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    Measurable fun D : SlabData e' r 0 ↦ chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs
      (fun _ ↦ Yu) (fun _ ↦ Yl) D I I' := by
  have hF (m : Fin (0 + 2)) (c : ℝ) : Measurable fun D : SlabData e' r 0 ↦
      Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 m) q ^ 2) / c) :=
    Real.measurable_exp.comp ((Finset.measurable_sum (s := Finset.univ)
      (f := fun q (D : SlabData e' r 0) ↦ fieldStrength e' r 1 (D.1 m) q ^ 2)
      fun q _ ↦ ((measurable_pi_apply q).comp (measurable_fieldStrength.comp
        ((measurable_pi_apply m).comp measurable_fst))).pow_const 2).neg.div_const c)
  have hE : Measurable fun D : SlabData e' r 0 ↦ Real.exp (-(∑ b, D.2.2 0 b ^ 2) / 2) :=
    Real.measurable_exp.comp ((Finset.measurable_sum (s := Finset.univ)
      (f := fun b (D : SlabData e' r 0) ↦ D.2.2 0 b ^ 2)
      fun b _ ↦ ((measurable_pi_apply b).comp ((measurable_pi_apply 0).comp
        measurable_snd.snd)).pow_const 2).neg.div_const 2)
  have hlink : ∀ m : Fin (0 + 2), Measurable fun D : SlabData e' r 0 ↦ bgs * linkField (D.1 m) :=
    fun m ↦ (measurable_comp_linkField (e := e') (r := r)
      (continuous_const.mul continuous_id)).comp ((measurable_pi_apply m).comp measurable_fst)
  have htriple : Measurable fun D : SlabData e' r 0 ↦
      (bgs * linkField (D.1 1), bgs * linkField (D.1 0), D.2.1 0) :=
    (hlink 1).prodMk ((hlink 0).prodMk ((measurable_pi_apply 0).comp measurable_snd.fst))
  have hΦ : Measurable fun z : (CubicalCell Y (Fin n) 1 → Circle) ×
      (CubicalCell Y (Fin n) 1 → Circle) × (CubicalCell Y (Fin n) 0 → AddCircle r) ↦
      chamberSymSlabMatrix τ e' s γ w ρ M ev Yu Yl z I I' :=
    (((continuous_apply I').comp (continuous_apply I)).comp
      (continuous_chamberSymSlabMatrix τ e' γ w ρ M ev Yu Yl)).measurable
  change Measurable fun D : SlabData e' r 0 ↦ ((Real.exp _ * Real.exp _ * Real.exp _ : ℝ) : ℂ) *
    chamberSymSlabMatrix τ e' s γ w ρ M ev Yu Yl
      (bgs * linkField (D.1 1), bgs * linkField (D.1 0), D.2.1 0) I I'
  exact (Complex.measurable_ofReal.comp (((hF 1 4).mul (hF 0 4)).mul hE)).mul (hΦ.comp htriple)

omit [Fintype T] [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] in
/-- **The symmetric slab integrand with fixed insertions is Gaussian dominated**:
`‖G♯(D)_{I I'}‖ ≤ K e^{-‖F(x)‖²/4} e^{-‖F^el‖²/2}`, `x` the lower slice. -/
theorem enorm_chamberSymSlabIntegrand_const_le (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (ev : s → ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle)
    (Yu Yl : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)) {K : ℝ}
    (hK : ∀ z I I', ‖chamberSymSlabMatrix (r := r) τ e' s γ w ρ M ev Yu Yl z I I'‖ ≤ K)
    (D : SlabData e' r 0) (I I' : Finset (SlabIndex s n Y ×ₗ Fin 2)) :
    ‖chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs (fun _ ↦ Yu) (fun _ ↦ Yl) D I I'‖ₑ ≤
      ENNReal.ofReal K *
        ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4)) *
        ENNReal.ofReal (Real.exp (-(∑ b, D.2.2 0 b ^ 2) / 2)) := by
  have h1 : Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 1) q ^ 2) / 4) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by norm_num))
  change ‖(((Real.exp _ * Real.exp _ * Real.exp _ : ℝ) : ℂ) • chamberSymSlabMatrix τ e' s γ w ρ M
    ev Yu Yl (bgs * linkField (D.1 1), bgs * linkField (D.1 0), D.2.1 0)) I I'‖ₑ ≤ _
  rw [Matrix.smul_apply, smul_eq_mul, enorm_mul, enorm_complex_ofReal,
    abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (Real.exp_pos _).le), ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le
        (Real.exp_pos _).le), ENNReal.ofReal_mul (Real.exp_pos _).le]
  calc ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 1) q ^ 2) / 4)) *
        ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4)) *
        ENNReal.ofReal (Real.exp (-(∑ b, D.2.2 0 b ^ 2) / 2)) *
        ‖chamberSymSlabMatrix τ e' s γ w ρ M ev Yu Yl
          (bgs * linkField (D.1 1), bgs * linkField (D.1 0), D.2.1 0) I I'‖ₑ
      ≤ 1 * ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4)) *
        ENNReal.ofReal (Real.exp (-(∑ b, D.2.2 0 b ^ 2) / 2)) * ENNReal.ofReal K := by
        gcongr
        · exact ENNReal.ofReal_le_one.2 h1
        · rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hK _ _ _)
    _ = _ := by ring

/-! ### The fold inequality of the chamber functional -/

section Fold

variable {κ : Type*} {m N H : ℕ}

/-- The reflection `Θ x = reverse (pairConj x)` of a half-slab insertion preserves evenness. -/
theorem reverse_mapSemilinear_pairConj_mem_even {x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ))) :
    CliffordAlgebra.reverse (mapSemilinear pairConj x) ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)) := by
  have h := mapSemilinear_mem_even pairConj hx
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at h ⊢
  exact (CliffordAlgebra.reverse_mem_evenOdd_iff _).2 h

/-- **The upper insertions of the fold of the layer `i`** of `2N + 2` layers of `H` slabs: in the
slab `l` of an even layer the reflected lower insertion of the slab `H - 1 - l` of the layer `i`,
in the slab `l` of an odd layer the upper insertion of the slab `l` of the layer `i`. -/
noncomputable def foldInsertionU (hm : m + 2 = (2 * N + 2) * H) (i : Fin (2 * N + 2))
    (Yu Yl : Fin (m + 2) → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (i' : Fin (m + 2)) :
    ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ) :=
  if ((slabLayer hm i').1 : ℕ) % 2 = 0 then
    CliffordAlgebra.reverse (mapSemilinear pairConj (Yl (layerSlab hm i (slabLayer hm i').2.rev)))
  else Yu (layerSlab hm i (slabLayer hm i').2)

/-- **The lower insertions of the fold of the layer `i`**: in an even layer the reflected upper
insertion of the mirror slab of the layer `i`, in an odd layer the lower insertion. -/
noncomputable def foldInsertionL (hm : m + 2 = (2 * N + 2) * H) (i : Fin (2 * N + 2))
    (Yu Yl : Fin (m + 2) → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (i' : Fin (m + 2)) :
    ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ) :=
  if ((slabLayer hm i').1 : ℕ) % 2 = 0 then
    CliffordAlgebra.reverse (mapSemilinear pairConj (Yu (layerSlab hm i (slabLayer hm i').2.rev)))
  else Yl (layerSlab hm i (slabLayer hm i').2)

theorem foldInsertionU_mem_even (hm : m + 2 = (2 * N + 2) * H) (i : Fin (2 * N + 2))
    {Yu Yl : Fin (m + 2) → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hYu : ∀ i, Yu i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)))
    (hYl : ∀ i, Yl i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)))
    (i' : Fin (m + 2)) :
    foldInsertionU hm i Yu Yl i' ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)) := by
  unfold foldInsertionU
  split_ifs
  · exact reverse_mapSemilinear_pairConj_mem_even (hYl _)
  · exact hYu _

theorem foldInsertionL_mem_even (hm : m + 2 = (2 * N + 2) * H) (i : Fin (2 * N + 2))
    {Yu Yl : Fin (m + 2) → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hYu : ∀ i, Yu i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)))
    (hYl : ∀ i, Yl i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)))
    (i' : Fin (m + 2)) :
    foldInsertionL hm i Yu Yl i' ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)) := by
  unfold foldInsertionL
  split_ifs
  · exact reverse_mapSemilinear_pairConj_mem_even (hYu _)
  · exact hYl _

end Fold

open MeasureTheory in
/-- **The fold inequality of the chamber functional** ([LP] `eq:slab-fold-holder`, the time
direction, for the chamber functional with fixed half-slab insertions): with `m + 2 = (2N + 2) H`
slabs of one step grouped into `2N + 2` layers of `H` slabs, and even insertions `Yu`, `Yl`,

`|Z_𝕋[Yu, Yl]|^{2N+2} ≤ ∏ᵢ |Z_𝕋[fold_i (Yu, Yl)]|`,

the fold of the layer `i` carrying its insertions in the odd layers and their reflections
`Θ` (upper and lower exchanged, slabs in the reverse order) in the even layers
(`foldInsertionU`, `foldInsertionL`). -/
theorem norm_chamberFunctional_halfSlab_pow_le_prod_fold (hr : 0 < r) {m N H : ℕ}
    (hm : m + 2 = (2 * N + 2) * H) (e : Fin (m + 2) ≃ T)
    (he : ∀ i, e (finRotate (m + 2) i) + τ = e i) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) (bgs : CubicalCell Y (Fin n) 1 → Circle) (t₀ : T)
    (Yu Yl : Fin (m + 2) → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
    (hYu : ∀ i, Yu i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    (hYl : ∀ i, Yl i ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
    [MeasurableSpace (Finset (SlabIndex s n Y ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n Y ×ₗ Fin 2))] :
    ‖chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs t₀) r (fun _ ↦
      (List.ofFn fun j ↦ ExteriorAlgebra.map (halfSlabEmb τ e ev j) (pairBlocks Yu Yl j)).prod)‖ ^
        (2 * (N + 1)) ≤
      ∏ i, ‖chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs t₀) r (fun _ ↦
        (List.ofFn fun j ↦ ExteriorAlgebra.map (halfSlabEmb τ e ev j)
          (pairBlocks (foldInsertionU hm i Yu Yl) (foldInsertionL hm i Yu Yl) j)).prod)‖ := by
  have hZ (Yu' Yl' : Fin (m + 2) → ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))
      (hu : ∀ i, Yu' i ∈
        CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)))
      (hl : ∀ i, Yl' i ∈
        CliffordAlgebra.even (0 : QuadraticForm ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ))) :
      chamberFunctional (timeHom τ e') γ w ρ M (slabBackground bgs t₀) r (fun _ ↦
        (List.ofFn fun j ↦ ExteriorAlgebra.map (halfSlabEmb τ e ev j)
          (pairBlocks Yu' Yl' j)).prod) =
        ∫ x : Configuration (timeSteps τ e') r 1, trace (List.ofFn fun j ↦ (List.ofFn fun l ↦
          chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs (fun _ ↦ Yu' (layerSlab hm j l))
            (fun _ ↦ Yl' (layerSlab hm j l)) (restrictSlab τ e' r (oneStepTimes e)
              (layerSlab hm j l) (sliceData τ e' r x))).prod).prod := by
    refine (chamberFunctional_halfSlab_eq_integral_trace_sym τ e' e he hγ hγγ hγ0 hev hw0 hwl hρ
      M bgs t₀ (fun i _ ↦ Yu' i) (fun i _ ↦ Yl' i) (fun i _ ↦ hu i) fun i _ ↦ hl i).trans ?_
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact congrArg trace (list_prod_ofFn_layerSlab hm _)
  have hG (Yu' Yl' : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)) (I I') :=
    measurable_chamberSymSlabIntegrand_const τ e' (r := r) γ w ρ M ev bgs Yu' Yl' I I'
  have h2 (Yu' Yl' : ExteriorAlgebra ℂ (SlabIndex s n Y ×ₗ Fin 2 → ℂ)) :
      ∫⁻ p, slabAbsKernel (chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs (fun _ ↦ Yu')
        (fun _ ↦ Yl')) p ^ 2 ∂((sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2))).prod
          (sliceMeasure e' r 1 (Finset (SlabIndex s n Y ×ₗ Fin 2)))) ≠ ⊤ := by
    obtain ⟨K, hK⟩ := exists_norm_chamberSymSlabMatrix_le τ e' (r := r) hr γ w ρ M ev Yu' Yl'
    exact lintegral_slabAbsKernel_sq_ne_top hr ENNReal.ofReal_ne_top fun D I' I ↦
      enorm_chamberSymSlabIntegrand_const_le τ e' γ w ρ M ev bgs Yu' Yl' hK D I' I
  have he₂ : ∀ j, oneStepTimes e (finRotate (m + 2) j, Fin.last 0) + τ = oneStepTimes e (j, 0) :=
    fun j ↦ he j
  rw [hZ Yu Yl hYu hYl]
  refine (norm_integral_trace_layer_pow_le_prod_foldLayer (τ := τ) hr hm (fun _ l ↦ l.elim0) he₂
    (G := fun j l ↦ chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs (fun _ ↦ Yu (layerSlab hm j l))
      (fun _ ↦ Yl (layerSlab hm j l))) (fun j l ↦ hG _ _) fun j l ↦ h2 _ _).trans
    (le_of_eq (Finset.prod_congr rfl fun i _ ↦ ?_))
  rw [hZ _ _ (foldInsertionU_mem_even hm i hYu hYl) (foldInsertionL_mem_even hm i hYu hYl)]
  have hfold (j : Fin (2 * N + 2)) (l : Fin H) :
      foldLayer (fun l ↦ chamberSymSlabIntegrand τ e' (r := r) s γ w ρ M ev bgs
        (fun _ ↦ Yu (layerSlab hm i l)) (fun _ ↦ Yl (layerSlab hm i l))) j l =
        chamberSymSlabIntegrand τ e' s γ w ρ M ev bgs
          (fun _ ↦ foldInsertionU hm i Yu Yl (layerSlab hm j l))
          (fun _ ↦ foldInsertionL hm i Yu Yl (layerSlab hm j l)) := by
    simp only [foldLayer, foldInsertionU, foldInsertionL, slabLayer_layerSlab]
    split_ifs
    · exact reflectIntegrand_chamberSymSlabIntegrand τ e' γ w ρ M ev bgs _ _
    · rfl
  simp only [hfold]

end AbelianGauge
