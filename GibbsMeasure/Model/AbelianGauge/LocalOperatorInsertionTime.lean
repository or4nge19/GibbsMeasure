/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylKernel.Adjoint
public import GibbsMeasure.Model.AbelianGauge.LocalOperatorInsertionBox
public import GibbsMeasure.Model.SlabDirac

/-!
# Time reflection of the local operator insertions: `Θ_c G_X = G_{X*}`

The time mirror `g : x₀ ↦ 2t₀ + 1 - x₀` at the link plane `c = t₀ + ½` acts on the
covering insertion `G[k]` of `QED3/QED3.tex` (31a47c5):2954–2969 by the existing image
operation `obsReflect g γ₀` (`γ₀ = diag(σ₀, -σ₀)`, the original doubled Pauli matrix of
:742–746). This file proves eq:diag-insertion-reflection (:3045–3053) on the covering lattice:

* `timeMirror_chamberSite_eq_chamberNeighbor_last`: the mirror sends a crossing chamber site
  `(t₀, y; r)` (`r.left 0 = 1`, `r.right⁻¹ 0 = 0`) to its neighbour of type `n + 1` across the
  plane (the placements of `coverLatticeInsKernel` used by the slice trace).
* `pullback_timeMirror_spatial`, `pullback_timeMirror_temporal`: the two slices exchange and the
  temporal potential changes sign.
* `reflection_timeMirror_coverLatticeInsKernel`: for a gauge covariant kernel,
  `Θ_c G[k] = G[k*]`, `k*(A', A) = k(A, A')ᴴ`, at the same placement, for every spin frame `V`
  diagonalizing a Hermitian `J`; `obsReflect_timeMirror_coverLatticeInsKernel` is the instance at
  the source frame `H ⊕ H` and the actual image operation.
* `obsReflect_timeMirror_coverLatticeInsKernel_localWeyl`: for `X ∈ 𝔚(S, Λ)`, the time
  reflection of `G_X` (any Gaussian presentation of `X`) is `G_{X*}` (any Gaussian presentation
  of `X*`), with
  `X* ∈ 𝔚(S, Λ)` and `‖X*‖ = ‖X‖`, at every heat parameter `t > 0` (`t = 1/4`: `G_X`;
  `t = 1/8`: `G'_X`). The kernel identity `k_{X*}(A', A) = k_X(A, A')*` is
  `MeasureTheory.Lp.sum_regularizedKernel_eq_adjoint_of_star_eq`.
* `timeMirror_coverLatticeInsKernel_localWeyl_mem_boxObsEven`: the box transforms with the
  reflected insertion (covariance only).

The membership `G_X ∈ 𝒢^{ev}(B^♯)` (QED3.tex 31a47c5:2979–3009) is
`coverLatticeInsKernel_localWeyl_mem_boxObsEven_sharp` (`LocalOperatorInsertionLocal`). The
coordinate permutations and prop:diag-coordinate-insertions (:3109–3116) are not proved here
(owed, Divergences row C10-P5).
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Matrix ExteriorAlgebra AffineSignedPerm CubicalCell CubicalCochain
open scoped BoundedContinuousFunction

namespace AffineSignedPerm

variable {n : ℕ}

/-- The linear part of a coordinate mirror `x_μ ↦ c - x_μ` is the sign flip of `e_μ`. -/
theorem right_mirrorReflection_single {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι)
    (c : ℤ) :
    (mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c).right =
      SemidirectProduct.inl (Pi.mulSingle μ (-1)) :=
  SignedPerm.reflection_single μ (by simp [dotProduct, Pi.single_apply])

/-- The time mirror `x₀ ↦ c - x₀` on a site written in time and spatial coordinates. -/
theorem timeMirror_smul_cons (c t : ℤ) (y : Fin n → ℤ) :
    mirrorReflection (Pi.single (0 : Fin (n + 1)) 1) (by simp [dotProduct, Pi.single_apply])
        c • (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℤ) t y) =
      Fin.cons (α := fun _ : Fin (n + 1) ↦ ℤ) (c - t) y := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [mirrorReflection_single_smul_apply]
  · simp [mirrorReflection_single_smul_apply, Fin.succ_ne_zero]

/-- **The time mirror at `t₀ + ½` exchanges the ends of a crossing bond**: it sends the
chamber site `(t₀, y; r)` with `r.left 0 = 1` and `r.right⁻¹ 0 = 0` to its neighbour of type
`n + 1`. -/
theorem timeMirror_chamberSite_eq_chamberNeighbor_last (t₀ : ℤ) (y : Fin n → ℤ)
    {r : SignedPerm (Fin (n + 1))} (hl : r.left 0 = 1) (hr : r.right⁻¹ 0 = 0) :
    let g := mirrorReflection (Pi.single (0 : Fin (n + 1)) 1)
      (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1)
    (g • (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℤ) t₀ y), g.right * r) =
      chamberNeighbor (AddMonoidHom.id _) (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℤ) t₀ y, r)
        (Fin.last (n + 1)) := by
  intro g
  have h0 : r.right 0 = 0 := (Equiv.Perm.inv_eq_iff_eq.1 hr).symm
  refine Prod.ext ?_ ?_
  · rw [chamberNeighbor_last_fst]
    dsimp only
    rw [h0, hl, timeMirror_smul_cons]
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero, AddMonoidHom.id_apply, Units.val_one, one_smul, Pi.add_apply,
        Pi.single_eq_same]
      ring
    · simp [Fin.succ_ne_zero]
  · rw [snd_chamberNeighbor_of_crossing (AddMonoidHom.id _) (Or.inr ⟨rfl, hr⟩)]
    dsimp only [g]
    rw [right_mirrorReflection_single]
    rfl

/-- The time mirror is an involution on the chamber sites. -/
theorem timeMirror_chamberSite_involutive (c : ℤ)
    (z : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) :
    let g := mirrorReflection (Pi.single (0 : Fin (n + 1)) 1)
      (by simp [dotProduct, Pi.single_apply]) c
    (g • (g • z.1), g.right * (g.right * z.2)) = z := by
  intro g
  have hg : g * g = 1 := mirrorReflection_mul_self _ c
  refine Prod.ext ?_ ?_
  · rw [← mul_smul, hg, one_smul]
  · rw [← mul_assoc, ← SemidirectProduct.mul_right, hg, SemidirectProduct.one_right, one_mul]

end AffineSignedPerm

namespace AbelianGauge

variable {n : ℕ}

/-- **The time mirror exchanges the two slices**: the spatial potentials at time `t` pull back
to those at time `c - t`, with their orientation. -/
theorem pullback_timeMirror_spatial (c t : ℤ)
    (A : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) (y : Fin n → ℤ) (i : Fin n) :
    let g := mirrorReflection (Pi.single (0 : Fin (n + 1)) 1)
      (by simp [dotProduct, Pi.single_apply]) c
    pullback (fun x ↦ g • x) (Equiv.refl _) (fun i ↦ if i = 0 then -1 else 1)
        (fun i ↦ Pi.single i 1) 1 A
          (linkEquiv (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℤ) t y, i.succ)) =
      A (linkEquiv (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℤ) (c - t) y, i.succ)) := by
  intro g
  dsimp only [g]
  rw [pullback_mirrorReflection_single_linkEquiv]
  simp only [Fin.succ_ne_zero, ite_false, one_mul, sub_zero]
  rw [timeMirror_smul_cons]

/-- **The time mirror reverses the temporal links**: the temporal potential of the link from
`(t, y)` pulls back to minus that of the link from `(c - t - 1, y)`. -/
theorem pullback_timeMirror_temporal (c t : ℤ)
    (A : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) (y : Fin n → ℤ) :
    let g := mirrorReflection (Pi.single (0 : Fin (n + 1)) 1)
      (by simp [dotProduct, Pi.single_apply]) c
    pullback (fun x ↦ g • x) (Equiv.refl _) (fun i ↦ if i = 0 then -1 else 1)
        (fun i ↦ Pi.single i 1) 1 A
          (linkEquiv (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℤ) t y, 0)) =
      -A (linkEquiv (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℤ) (c - t - 1) y, 0)) := by
  intro g
  dsimp only [g]
  rw [pullback_mirrorReflection_single_linkEquiv]
  simp only [ite_true, neg_mul, one_mul]
  have e : (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℤ) (c - t) y - Pi.single 0 1 :
      Fin (n + 1) → ℤ) = Fin.cons (α := fun _ : Fin (n + 1) ↦ ℤ) (c - t - 1) y := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simp [Fin.succ_ne_zero]
  rw [timeMirror_smul_cons, e]

section Insertion

variable {J s S : Type*} [Fintype J] [Fintype s] [DecidableEq s] [Fintype S]
  [LinearOrder (J × Fin 2 × s)]

/-- **`Θ_c G[k] = G[k*]` on the covering lattice** (QED3.tex 31a47c5:3045–3053, the kernel
form of eq:diag-insertion-reflection): let `g` be the time mirror at the link plane `t₀ + ½` and
let the placement cross that plane (`θ xⱼ` is the neighbour `x'ⱼ` of type `bⱼ`). For a Hermitian
spin matrix `J` with `J V = V diag(ε)` and a gauge covariant kernel `k`, the Grassmann reflection
of `G[k]` at the mirrored potential is `G[k*]`, `k*(A', A) = k(A, A')ᴴ`, at the same placement:
the two slices exchange, the temporal potential changes sign, and covariance moves the gauge
phase to the other side of the kernel. -/
theorem reflection_timeMirror_coverLatticeInsKernel
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (b : J → Fin (n + 2))
    {Jn V : Matrix s s ℂ} {ε : s → ℤˣ} (hJ : Jnᴴ = Jn)
    (hJV : Jn * V = V * diagonal (fun k ↦ ((ε k : ℤ) : ℂ))) (w : Fin (n + 2) → ℝ) (ρ q : ℝ)
    (t₀ : ℤ) (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hk : ∀ A' A a, k (A' + linkGradient L a) (A + linkGradient L a) *
        fockWeight (modePhase q (siteEval yJ) a) =
      fockWeight (modePhase q (siteEval yJ) a) * k A' A)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    let g := mirrorReflection (Pi.single (0 : Fin (n + 1)) 1)
      (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1)
    let θ := fun z : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)) ↦ (g • z.1, g.right * z.2)
    (∀ j, θ (x j) = chamberNeighbor (AddMonoidHom.id _) (x j) (b j)) →
    reflection (Finsupp.pairReflection θ Jn)
        (coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k
          (pullback (fun z ↦ g • z) (Equiv.refl _) (fun i ↦ if i = 0 then -1 else 1)
            (fun i ↦ Pi.single i 1) 1 Â)) =
      coverLatticeInsKernel x b V ε w ρ q t₀ L yJ (fun A' A ↦ (k A A')ᴴ) Â := by
  intro g θ hx
  have hup (j : J) : θ (chamberNeighbor (AddMonoidHom.id _) (x j) (b j)) = x j := by
    rw [← hx j]
    exact timeMirror_chamberSite_involutive (2 * t₀ + 1) (x j)
  have hA₁ : (fun σ ↦ pullback (fun z ↦ g • z) (Equiv.refl _)
      (fun i ↦ if i = 0 then -1 else 1) (fun i ↦ Pi.single i 1) 1 Â
        (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ))) =
      fun σ ↦ Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)) := by
    funext σ
    rw [pullback_timeMirror_spatial, show 2 * t₀ + 1 - (t₀ + 1) = t₀ by ring]
  have hA₀ : (fun σ ↦ pullback (fun z ↦ g • z) (Equiv.refl _)
      (fun i ↦ if i = 0 then -1 else 1) (fun i ↦ Pi.single i 1) 1 Â
        (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ))) =
      fun σ ↦ Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)) := by
    funext σ
    rw [pullback_timeMirror_spatial, show 2 * t₀ + 1 - t₀ = t₀ + 1 by ring]
  have ha : (fun y ↦ pullback (fun z ↦ g • z) (Equiv.refl _)
      (fun i ↦ if i = 0 then -1 else 1) (fun i ↦ Pi.single i 1) 1 Â
        (linkEquiv (Fin.cons t₀ y, 0))) = -fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0)) := by
    funext y
    rw [pullback_timeMirror_temporal, show 2 * t₀ + 1 - t₀ - 1 = t₀ by ring]
    rfl
  unfold coverLatticeInsKernel
  rw [hA₁, hA₀, ha]
  refine reflection_crossingInsKernel (Finsupp.pairReflection θ Jn) ?_ ?_ _
    (modePhase_neg q _) (star_modePhase_mul_modePhase q _) (linkGradient L) hk _ _ _
  · intro i
    refine reflection_loMode (Finsupp.pairReflection θ Jn) hJ hJV (fun j α ↦ ?_)
      (fun j α ↦ ?_) i
    · rw [Finsupp.pairReflection_single_zero, hx j]
    · rw [Finsupp.pairReflection_single_one, hx j]
  · intro i
    refine reflection_upMode (Finsupp.pairReflection θ Jn) hJ hJV (fun j α ↦ ?_)
      (fun j α ↦ ?_) i
    · rw [Finsupp.pairReflection_single_zero, hup j]
    · rw [Finsupp.pairReflection_single_one, hup j]

end Insertion

/-- **The source time eigenframe**: the doubled Hadamard frame diagonalizes the original
`γ₀ = diag(σ₀, -σ₀)` with the crossing eigenvalues `ε` of the insertions. -/
theorem fromBlocks_pauli_zero_mul_hadamardUnitaryDouble :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    fromBlocks (pauli 0) 0 0 (-pauli 0) * (hadamardUnitaryDouble : Matrix _ _ ℂ) =
      (hadamardUnitaryDouble : Matrix _ _ ℂ) * diagonal (fun k ↦ ((ε k : ℤ) : ℂ)) := by
  intro ε
  rw [fromBlocks_pauli_mul_hadamardUnitaryDouble, pauliFrame_zero]
  congr 1
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [pauli, ε]

section Source

variable {J S : Type*} [Fintype J] [Fintype S] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))]

/-- **`Θ_c G[k] = G[k*]` for the image operation of the cover** (QED3.tex 31a47c5:3045–3053):
at the original doubled Pauli matrix `γ₀ = diag(σ₀, -σ₀)` and the source crossing frame
`H ⊕ H`, the image `obsReflect g γ₀` of the covering insertion under the time mirror `g` at the
link plane `t₀ + ½` is the covering insertion of `k*(A', A) = k(A, A')ᴴ` at the same placement,
for every gauge covariant kernel and every placement crossing the plane. -/
theorem obsReflect_timeMirror_coverLatticeInsKernel
    (x : J → (Fin 3 → ℤ) × SignedPerm (Fin 3)) (b : J → Fin 4) (w : Fin 4 → ℝ) (ρ q : ℝ)
    (t₀ : ℤ) (L : S → (Fin 2 → ℤ) × Fin 2) (yJ : J → Fin 2 → ℤ)
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ}
    (hk : ∀ A' A a, k (A' + linkGradient L a) (A + linkGradient L a) *
        fockWeight (modePhase q (siteEval yJ) a) =
      fockWeight (modePhase q (siteEval yJ) a) * k A' A) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let g := mirrorReflection (Pi.single (0 : Fin 3) 1)
      (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1)
    (∀ j, (g • (x j).1, g.right * (x j).2) =
      chamberNeighbor (AddMonoidHom.id _) (x j) (b j)) →
    obsReflect g (fromBlocks (pauli 0) 0 0 (-pauli 0))
        (coverLatticeInsKernel x b hadamardUnitaryDouble ε w ρ q t₀ L yJ k) =
      coverLatticeInsKernel x b hadamardUnitaryDouble ε w ρ q t₀ L yJ
        (fun A' A ↦ (k A A')ᴴ) := by
  intro ε g hx
  funext Â
  rw [obsReflect_mirrorReflection_single_apply]
  exact reflection_timeMirror_coverLatticeInsKernel (n := 2) x b
    (isHermitian_fromBlocks_pauli 0).eq fromBlocks_pauli_zero_mul_hadamardUnitaryDouble w ρ q t₀
    L yJ hk Â hx

/-- `Θ_c G[k] = G[k']` whenever `k'(A', A) = k(A, A')ᴴ` (the form of
`obsReflect_timeMirror_coverLatticeInsKernel` used with a second presentation of the kernel). -/
theorem obsReflect_timeMirror_coverLatticeInsKernel_of_conjTranspose
    (x : J → (Fin 3 → ℤ) × SignedPerm (Fin 3)) (b : J → Fin 4) (w : Fin 4 → ℝ) (ρ q : ℝ)
    (t₀ : ℤ) (L : S → (Fin 2 → ℤ) × Fin 2) (yJ : J → Fin 2 → ℤ)
    {k k' : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ}
    (hk : ∀ A' A a, k (A' + linkGradient L a) (A + linkGradient L a) *
        fockWeight (modePhase q (siteEval yJ) a) =
      fockWeight (modePhase q (siteEval yJ) a) * k A' A)
    (hk' : ∀ A' A, (k A A')ᴴ = k' A' A) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let g := mirrorReflection (Pi.single (0 : Fin 3) 1)
      (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1)
    (∀ j, (g • (x j).1, g.right * (x j).2) =
      chamberNeighbor (AddMonoidHom.id _) (x j) (b j)) →
    obsReflect g (fromBlocks (pauli 0) 0 0 (-pauli 0))
        (coverLatticeInsKernel x b hadamardUnitaryDouble ε w ρ q t₀ L yJ k) =
      coverLatticeInsKernel x b hadamardUnitaryDouble ε w ρ q t₀ L yJ k' := by
  have e : (fun A' A ↦ (k A A')ᴴ) = k' := funext fun A' ↦ funext fun A ↦ hk' A' A
  subst e
  exact obsReflect_timeMirror_coverLatticeInsKernel x b w ρ q t₀ L yJ hk

end Source

section LocalWeyl

variable {J S : Type*} [Fintype J] [Fintype S] [DecidableEq S]
  [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))]

/-- **Gauge covariance of the regularized kernel sum** of a graded Gaussian presentation, in the
matrix coordinates of the covering insertion: the first identity of eq:diag-kernel-conditions
(QED3.tex 31a47c5:2973–2974; covariance argument :3035–3037). -/
theorem sum_regularizedKernel_linkGradient_mul_fockWeight_modePhase {κ : Type*} [Fintype κ]
    {q : ℝ} (yJ : J → Fin 2 → ℤ) (L : S → (Fin 2 → ℤ) × Fin 2) (δ : κ → EuclideanSpace ℝ S)
    (Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))
    (hΥ : ∀ j, Υ j ∈ gaugeGrading
      (fockGauge q (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge)
      (linkCoboundary 0 fun σ ↦ linkEquiv (L σ)).toAddMonoidHom (δ j))
    (t : ℝ) (Q : κ → Matrix S S ℝ) (lam : κ → S → ℂ) (cc : κ → ℂ) (A' A : S → ℝ)
    (a : (Fin 2 → ℤ) → ℝ) :
    (∑ j, (@Matrix.toEuclideanCLM ℂ
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
        (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
        (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
          (WithLp.toLp 2 (A' + linkGradient L a)) (WithLp.toLp 2 (A + linkGradient L a)))) *
        fockWeight (modePhase q (siteEval yJ) a) =
      fockWeight (modePhase q (siteEval yJ) a) *
        ∑ j, (@Matrix.toEuclideanCLM ℂ
          (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
          (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
            (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
          (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
            (WithLp.toLp 2 A') (WithLp.toLp 2 A)) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := regularizedKernel_linkGradient_mul_fockWeight_modePhase (hΥ j) t (Q j) (lam j)
    (cc j) (WithLp.toLp 2 A') (WithLp.toLp 2 A) a
  rw [WithLp.toLp_add, WithLp.toLp_add]
  exact h

/-- **The kernel of `G_{X*}` is the adjoint kernel** (QED3.tex 31a47c5:3045–3049), in the
matrix coordinates of the covering insertion: for Gaussian presentations of `X` and of `X*`, the
regularized kernel sum of the presentation of `X*` at `(A', A)` is the conjugate transpose of the
regularized kernel sum of the presentation of `X` at `(A, A')`, at every heat parameter `t > 0`. -/
theorem sum_regularizedKernel_conjTranspose_eq_of_star_eq {κ κ' : Type*} [Fintype κ]
    [Fintype κ'] {t : ℝ} (ht : 0 < t)
    {δ : κ → EuclideanSpace ℝ S} {Q : κ → Matrix S S ℝ} {lam : κ → S → ℂ} {cc : κ → ℂ}
    {Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))}
    {u : κ → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))}
    (hQ : ∀ j, (Q j).PosSemidef)
    (hu : ∀ j ξ, u j ξ = (cc j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Υ j)
    {δ' : κ' → EuclideanSpace ℝ S} {Q' : κ' → Matrix S S ℝ} {lam' : κ' → S → ℂ} {cc' : κ' → ℂ}
    {Υ' : κ' → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))}
    {u' : κ' → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))}
    (hQ' : ∀ j, (Q' j).PosSemidef)
    (hu' : ∀ j ξ, u' j ξ = (cc' j * EuclideanSpace.scaledGaussian (Q' j) (lam' j) ξ) • Υ' j)
    (h : star (∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j)) =
      ∑ j, Lp.weyl _ (δ' j) * Lp.fourierMultiplierStarAlgHom _ (u' j)) (A' A : S → ℝ) :
    (∑ j, (@Matrix.toEuclideanCLM ℂ
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
        (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
        (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
          (WithLp.toLp 2 A) (WithLp.toLp 2 A')))ᴴ =
      ∑ j, (@Matrix.toEuclideanCLM ℂ
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
        (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
        (Lp.regularizedKernel t (Q' j) (lam' j) (cc' j) (δ' j) (Υ' j)
          (WithLp.toLp 2 A') (WithLp.toLp 2 A)) := by
  rw [← map_sum, ← map_sum, Lp.sum_regularizedKernel_eq_adjoint_of_star_eq ht hQ lam cc δ Υ u
    hu hQ' lam' cc' δ' Υ' u' hu' h (WithLp.toLp 2 A') (WithLp.toLp 2 A),
    Matrix.toEuclideanCLM_symm_adjoint]

/-- **Gauge covariance of the kernel of `G_X` for every presentation of `X ∈ 𝔚(S, Λ)`**
(eq:diag-kernel-conditions, QED3.tex 31a47c5:2973–2974; covariance argument :3035–3037): the
regularized kernel sum of an arbitrary Gaussian presentation equals that of a graded presentation
(`MeasureTheory.Lp.sum_regularizedKernel_eq_of_sum_eq`), which is covariant. -/
theorem sum_regularizedKernel_linkGradient_mul_fockWeight_modePhase_of_mem_localWeylAlgebra
    {κ : Type*} [Fintype κ] {q : ℝ} (yJ : J → Fin 2 → ℤ) (L : S → (Fin 2 → ℤ) × Fin 2)
    {t : ℝ} (ht : 0 < t)
    {X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hx : X ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge
      fun σ ↦ linkEquiv (L σ))
    {δ : κ → EuclideanSpace ℝ S} {Q : κ → Matrix S S ℝ} {lam : κ → S → ℂ} {cc : κ → ℂ}
    {Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))}
    {u : κ → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))}
    (hQ : ∀ j, (Q j).PosSemidef)
    (hu : ∀ j ξ, u j ξ = (cc j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Υ j)
    (hX : X = ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j))
    (A' A : S → ℝ) (a : (Fin 2 → ℤ) → ℝ) :
    (∑ j, (@Matrix.toEuclideanCLM ℂ
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
        (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
        (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
          (WithLp.toLp 2 (A' + linkGradient L a)) (WithLp.toLp 2 (A + linkGradient L a)))) *
        fockWeight (modePhase q (siteEval yJ) a) =
      fockWeight (modePhase q (siteEval yJ) a) *
        ∑ j, (@Matrix.toEuclideanCLM ℂ
          (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
          (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
            (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
          (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
            (WithLp.toLp 2 A') (WithLp.toLp 2 A)) := by
  obtain ⟨n, δ₀, Q₀, lam₀, a₀, M₀, u₀, hQ₀, -, hM₀, hu₀, hX₀⟩ :=
    exists_sum_weyl_mul_gaussian_hasIntegerCharge hx
  have hk (B B' : S → ℝ) :
      ∑ j, (@Matrix.toEuclideanCLM ℂ
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
        (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
        (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
          (WithLp.toLp 2 B) (WithLp.toLp 2 B')) =
      ∑ j, (@Matrix.toEuclideanCLM ℂ
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
        (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
        (Lp.regularizedKernel t (Q₀ j) (lam₀ j) (a₀ j) (δ₀ j)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (M₀ j)) (WithLp.toLp 2 B) (WithLp.toLp 2 B')) := by
    rw [← map_sum, ← map_sum, Lp.sum_regularizedKernel_eq_of_sum_eq ht hQ lam cc δ Υ u hu hQ₀
      lam₀ a₀ δ₀ _ u₀ hu₀ (hX.symm.trans hX₀)]
  rw [hk, hk]
  exact sum_regularizedKernel_linkGradient_mul_fockWeight_modePhase yJ L δ₀ _ hM₀ t Q₀ lam₀
    a₀ A' A a

/-- **`Θ_c G_X = G_{X*}` with `X* ∈ 𝔚` and `‖X*‖ = ‖X‖`** (QED3.tex 31a47c5:3045–3053,
eq:diag-insertion-reflection, on the covering lattice). Let `X ∈ 𝔚(S, Λ)` and let the insertions
be built from the regularized kernels at heat parameter `t > 0` of an arbitrary Gaussian
presentation of `X` and of an arbitrary Gaussian presentation of `X* = star X`. Then
`X* ∈ 𝔚(S, Λ)`, `‖X*‖ = ‖X‖`, and for every placement crossing the link plane `t₀ + ½` the image
of the covering insertion `G_X` under the time mirror at that plane (`obsReflect` with the
original `γ₀ = diag(σ₀, -σ₀)`) is the covering insertion `G_{X*}` at the same placement. For
`t = 1/4` these are `G_X`, `G_{X*}`; for `t = 1/8` they are `G'_X`, `G'_{X*}`. -/
theorem obsReflect_timeMirror_coverLatticeInsKernel_localWeyl {κ κ' : Type*}
    [Fintype κ] [Fintype κ'] {q : ℝ}
    (x : J → (Fin 3 → ℤ) × SignedPerm (Fin 3)) (b : J → Fin 4) (w : Fin 4 → ℝ) (ρ : ℝ)
    (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (L : S → (Fin 2 → ℤ) × Fin 2) {t : ℝ} (ht : 0 < t)
    {X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hx : X ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge
      fun σ ↦ linkEquiv (L σ))
    {δ : κ → EuclideanSpace ℝ S} {Q : κ → Matrix S S ℝ} {lam : κ → S → ℂ} {cc : κ → ℂ}
    {Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))}
    {u : κ → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))}
    (hQ : ∀ j, (Q j).PosSemidef)
    (hu : ∀ j ξ, u j ξ = (cc j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Υ j)
    (hX : X = ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j))
    {δ' : κ' → EuclideanSpace ℝ S} {Q' : κ' → Matrix S S ℝ} {lam' : κ' → S → ℂ}
    {cc' : κ' → ℂ} {Υ' : κ' → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))}
    {u' : κ' → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))}
    (hQ' : ∀ j, (Q' j).PosSemidef)
    (hu' : ∀ j ξ, u' j ξ = (cc' j * EuclideanSpace.scaledGaussian (Q' j) (lam' j) ξ) • Υ' j)
    (hX' : star X = ∑ j, Lp.weyl _ (δ' j) * Lp.fourierMultiplierStarAlgHom _ (u' j)) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let g := mirrorReflection (Pi.single (0 : Fin 3) 1)
      (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1)
    star X ∈ localWeylAlgebra 0 q
        (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge
        (fun σ ↦ linkEquiv (L σ)) ∧
      ‖star X‖ = ‖X‖ ∧
      ((∀ j, (g • (x j).1, g.right * (x j).2) =
          chamberNeighbor (AddMonoidHom.id _) (x j) (b j)) →
        obsReflect g (fromBlocks (pauli 0) 0 0 (-pauli 0))
            (coverLatticeInsKernel x b hadamardUnitaryDouble ε w ρ q t₀ L yJ
              (fun A B : S → ℝ ↦
                ∑ j, (@Matrix.toEuclideanCLM ℂ
                  (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
                  (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
                    (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
                  (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
                    (WithLp.toLp 2 A) (WithLp.toLp 2 B)))) =
          coverLatticeInsKernel x b hadamardUnitaryDouble ε w ρ q t₀ L yJ
            (fun A B : S → ℝ ↦
              ∑ j, (@Matrix.toEuclideanCLM ℂ
                (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
                (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
                  (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
                (Lp.regularizedKernel t (Q' j) (lam' j) (cc' j) (δ' j) (Υ' j)
                  (WithLp.toLp 2 A) (WithLp.toLp 2 B)))) := by
  intro ε g
  refine ⟨star_mem hx, norm_star X, fun hxc ↦ ?_⟩
  exact obsReflect_timeMirror_coverLatticeInsKernel_of_conjTranspose (k := fun A B : S → ℝ ↦
      ∑ j, (@Matrix.toEuclideanCLM ℂ
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
        (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
        (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
          (WithLp.toLp 2 A) (WithLp.toLp 2 B))) (k' := fun A B : S → ℝ ↦
      ∑ j, (@Matrix.toEuclideanCLM ℂ
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
        (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
        (Lp.regularizedKernel t (Q' j) (lam' j) (cc' j) (δ' j) (Υ' j)
          (WithLp.toLp 2 A) (WithLp.toLp 2 B))) x b w ρ q t₀ L yJ
    (sum_regularizedKernel_linkGradient_mul_fockWeight_modePhase_of_mem_localWeylAlgebra yJ L
      ht hx hQ hu hX)
    (sum_regularizedKernel_conjTranspose_eq_of_star_eq ht hQ hu hQ' hu'
      ((congrArg star hX).symm.trans hX')) hxc

/-- **The box transforms with the time-reflected insertion** (QED3.tex 31a47c5:3045–3053,
3081–3082): if the covering insertion `G_X` is an even local observable of the cube
`B = cube y R`, then `G_{X*}` at the same placement crossing the plane `t₀ + ½` is an even local
observable of the mirror image `g B`. Covariance only; the membership `G_X ∈ 𝒢^{ev}(B^♯)`
(QED3.tex 31a47c5:2979–3009) is `coverLatticeInsKernel_localWeyl_mem_boxObsEven_sharp`. -/
theorem timeMirror_coverLatticeInsKernel_localWeyl_mem_boxObsEven {κ κ' : Type*}
    [Fintype κ] [Fintype κ']
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {q : ℝ}
    (x : J → (Fin 3 → ℤ) × SignedPerm (Fin 3)) (b : J → Fin 4) (w : Fin 4 → ℝ) (ρ : ℝ)
    (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (L : S → (Fin 2 → ℤ) × Fin 2) {t : ℝ} (ht : 0 < t)
    {X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hx : X ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) modeCharge
      fun σ ↦ linkEquiv (L σ))
    {δ : κ → EuclideanSpace ℝ S} {Q : κ → Matrix S S ℝ} {lam : κ → S → ℂ} {cc : κ → ℂ}
    {Υ : κ → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))}
    {u : κ → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))}
    (hQ : ∀ j, (Q j).PosSemidef)
    (hu : ∀ j ξ, u j ξ = (cc j * EuclideanSpace.scaledGaussian (Q j) (lam j) ξ) • Υ j)
    (hX : X = ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j))
    {δ' : κ' → EuclideanSpace ℝ S} {Q' : κ' → Matrix S S ℝ} {lam' : κ' → S → ℂ}
    {cc' : κ' → ℂ} {Υ' : κ' → EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
      EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))}
    {u' : κ' → EuclideanSpace ℝ S →ᵇ
      (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) →L[ℂ]
        EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))))}
    (hQ' : ∀ j, (Q' j).PosSemidef)
    (hu' : ∀ j ξ, u' j ξ = (cc' j * EuclideanSpace.scaledGaussian (Q' j) (lam' j) ξ) • Υ' j)
    (hX' : star X = ∑ j, Lp.weyl _ (δ' j) * Lp.fourierMultiplierStarAlgHom _ (u' j))
    {r R : ℝ} {y : Fin 3 → ℝ} :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    let g := mirrorReflection (Pi.single (0 : Fin 3) 1)
      (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1)
    (∀ j, (g • (x j).1, g.right * (x j).2) =
      chamberNeighbor (AddMonoidHom.id _) (x j) (b j)) →
    coverLatticeInsKernel x b hadamardUnitaryDouble ε w ρ q t₀ L yJ
          (fun A B : S → ℝ ↦
            ∑ j, (@Matrix.toEuclideanCLM ℂ
              (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
              (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
                (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
              (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
                (WithLp.toLp 2 A) (WithLp.toLp 2 B))) ∈
        boxObsEven (Fin 2 ⊕ Fin 2) r y R →
      coverLatticeInsKernel x b hadamardUnitaryDouble ε w ρ q t₀ L yJ
        (fun A B : S → ℝ ↦
          ∑ j, (@Matrix.toEuclideanCLM ℂ
            (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
            (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
              (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
            (Lp.regularizedKernel t (Q' j) (lam' j) (cc' j) (δ' j) (Υ' j)
              (WithLp.toLp 2 A) (WithLp.toLp 2 B))) ∈
        boxObsEven (Fin 2 ⊕ Fin 2) r (g • y) R := by
  intro ε g hxc hG
  rw [← (obsReflect_timeMirror_coverLatticeInsKernel_localWeyl x b w ρ t₀ yJ L ht hx hQ hu hX
    hQ' hu' hX').2.2 hxc]
  exact obsReflect_mem_boxObsEven hG g _

end LocalWeyl

end AbelianGauge
