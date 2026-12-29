/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabLift
public import GibbsMeasure.Model.AbelianGauge.CrossingInsertion
public import GibbsMeasure.Mathlib.Algebra.Group.Fin.Tuple
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.VertexIndicator

/-!
# The inserted kernel on `ℤ^{n+1}` and its value on a torus

The insertion `G[k]` of [LP1, eq:diag-kernel-insertion] at the link plane `t₀ + 1/2` is a function
of the real potentials `Â` of the infinite lattice `ℤ^{n+1} = ℤ × ℤⁿ` ("its definition uses the
infinite lattice and is independent of a torus"): `chamberInsKernel` at the potentials of `Â` on
the links `(yₛ, iₛ)` of a finite family `S` at the times `t₀ + 1` and `t₀`, and at the temporal
potentials `a(y) = Â([t₀, t₀ + 1] × y)`, whose gradient `a(yₛ + e_{iₛ}) - a(yₛ)` on `S` and values
`a(y_j)` at the crossing bonds enter the kernel (`latticeInsKernel`).

For a gauge covariant kernel ([LP1, eq:diag-kernel-conditions]) and `r q = 2π`, `G[k]` is invariant
under the integer gauge transformations `Â ↦ Â + r d λ` of `ℤ^{n+1}`
(`latticeInsKernel_add_mul_coboundary`): the phases `u(r λ)` of the crossing modes are `1`
(`modePhase_eq_one`), and the covariance moves `d (r λ)` through the kernel
(`ExteriorAlgebra.insKernel_add_add_sub`). It reads only the links of a box containing its links
(`latticeInsKernel_congr`). Its value on a configuration of a torus is therefore its value at any
lift (`liftRead`), and at the path variables of the time slab `[t₀, t₀ + 1]`
(`liftRead_latticeInsKernel_eq`, [LP1, proof of prop:diag-coordinate-insertions]: "gauge
invariance therefore allows the insertion to be read directly at the path variables").

On a torus with a fermion boundary character the insertion is read at the configuration `c + β`
the fermions see, `β` the flat background (LPM1 l.980–1012: [LP1] realizes the character on the
covering, so a box across the seam reads its crossing fields with the sign `χ`; the factor
`u(â_j)` of LPM1 l.3036–3040 reads the fermion temporal potential). Off the seam this is the
photon reading (`liftRead_add_eq_of_phase_eq_zero`); on the seam plane the crossing phases change
sign (`liftRead_latticeInsKernel_add_eq_seam`, at the seam configuration
`exists_seam_configuration`).

## Main definitions

* `AbelianGauge.latticeInsKernel`: `G[k]` as a function of the potentials of `ℤ^{n+1}`.

## Main results

* `ExteriorAlgebra.modePhase_add`, `ExteriorAlgebra.modePhase_eq_one`.
* `AbelianGauge.latticeInsKernel_add_mul_coboundary`, `AbelianGauge.latticeInsKernel_congr`.
* `ExteriorAlgebra.modePhase_add_eq_neg`: the seam background `-1` as the potential shift `r/2`.
* `AbelianGauge.liftRead_latticeInsKernel_eq` (the reading at the fermion configuration `c + β`),
  `AbelianGauge.chamberInsKernel_add_closedShift_eq` (the value at the path variables is well
  defined on the slice quotient `ℝ^{Σ¹}/Γ_s`).
* `AbelianGauge.liftRead_latticeInsKernel_add_eq_seam`, `AbelianGauge.exists_seam_configuration`:
  the seam reading differs from the photon reading by the sign of every crossing phase.
* `AbelianGauge.heatKernel_covariant`: the witness of the covariance hypothesis.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §3.3 (eq:reg-adapted-torus, eq:reg-second-reflection), §4.1, §7.2
  (eq:diag-kernel-insertion, eq:diag-kernel-conditions, proof of prop:diag-coordinate-insertions).
-/

@[expose] public section

noncomputable section

open CubicalCochain CubicalCell Set AffineSignedPerm ExteriorAlgebra Matrix

/-! ### The phases of integer gauge transformations -/

namespace ExteriorAlgebra

variable {s P J : Type*} [AddCommGroup P]

theorem modePhase_add (q : ℝ) (t : P →+ (J → ℝ)) (a a' : P) (i : J × Fin 2 × s) :
    modePhase q t (a + a') i = modePhase q t a i * modePhase q t a' i := by
  simp only [modePhase, map_add, Pi.add_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The phases of an integer gauge parameter are trivial**: if `t(a) ∈ r ℤ` and `r q = 2π`, then
`e^{iq𝔮 t_j(a)} = 1`. -/
theorem modePhase_eq_one {q r : ℝ} (hrq : r * q = 2 * Real.pi) {t : P →+ (J → ℝ)} {a : P}
    (ha : ∀ j, ∃ m : ℤ, t a j = r * m) : modePhase q t a = (1 : J × Fin 2 × s → ℂ) := by
  funext i
  obtain ⟨m, hm⟩ := ha i.1
  rw [modePhase, hm, Pi.one_apply]
  have h : Complex.I * ((q * (modeCharge i : ℝ) * (r * m) : ℝ) : ℂ) =
      ((modeCharge i * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hrq' : (r : ℂ) * q = 2 * Real.pi := by exact_mod_cast hrq
    push_cast
    linear_combination (Complex.I * (modeCharge i : ℂ) * m) * hrq'
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-- **The antiperiodic background as a potential shift**: if the temporal potentials of `c` are
`r/2` at every crossing bond and `r q = 2π`, the phases of `a + c` are the negatives of those of
`a`: the seam background `-1` of the link field is read by the same `modePhase`. -/
theorem modePhase_add_eq_neg {q r : ℝ} (hrq : r * q = 2 * Real.pi) (t : P →+ (J → ℝ)) {c : P}
    (hc : ∀ j, t c j = r / 2) (a : P) (i : J × Fin 2 × s) :
    modePhase q t (a + c) i = -modePhase q t a i := by
  have hc' : modePhase q t c i = -1 := by
    rw [modePhase, hc, show q * (modeCharge i : ℝ) * (r / 2) = (modeCharge i : ℝ) * (r * q / 2) by
      ring, hrq, show (2 * Real.pi / 2 : ℝ) = Real.pi by ring]
    unfold modeCharge
    split_ifs <;>
    simp only [Int.cast_one, Int.cast_neg, one_mul, Complex.ofReal_neg, neg_mul,
      mul_comm Complex.I, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [modePhase_add, hc', mul_neg_one]

/-- **The inserted kernel as a cut element** (the cuts of `berezin_cutMatrix_mul_cycle`): `G[k]` on
the modes `lo`, `up` is `g₁(F^el)⁻¹ ∑_{s,t} T s t ᵗ(∏_{m ∈ t} Θ ζ_m) ∏_{m ∈ s} ζ_m · e^{S^×}`,
`T = ω^{1/2} k(A', A + d a) u(a) ω^{1/2}`, the products ordered. -/
theorem crossingInsKernel_eq_sum_reverse_mul {N : Type*} [AddCommGroup N] [Module ℂ N]
    {I : Type*} [Fintype I] [LinearOrder I] {S : Type*} [Fintype S] (lo up : I → N) (ω : I → ℝ)
    (φ : P → I → ℂ) (d : P →+ (S → ℝ))
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset I) (Finset I) ℂ) (A' A : S → ℝ) (a : P) :
    crossingInsKernel lo up ω φ d k A' A a =
      (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (A' σ - A σ - d a σ))⁻¹ : ℝ) : ℂ) •
        ((∑ s', ∑ t', (fockWeight (fun i ↦ (√(ω i) : ℂ)) * k A' (A + d a) * fockWeight (φ a) *
            fockWeight (fun i ↦ (√(ω i) : ℂ))) s' t' • (CliffordAlgebra.reverse
              ((t'.sort.map fun m ↦ ι ℂ (lo m)).prod) * (s'.sort.map fun m ↦ ι ℂ (up m)).prod)) *
          map (modeEmb lo up) (IsNilpotent.exp
            (-crossingSum (Pi.basisFun ℂ (I ⊕ₗ I)) fun i ↦ (ω i : ℂ) * φ a i))) := by
  rw [crossingInsKernel, insKernel, map_smul, map_mul, ins_eq_sum_reverse_mul modeSwap_basisFun_inr]
  congr 2
  simp only [map_sum, map_smul, map_mul, map_reverse, map_list_prod, List.map_map]
  refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun t' _ ↦ ?_
  simp only [Function.comp_def, map_apply_ι, modeEmb_basisFun, ofLex_toLex, Sum.elim_inl,
    Sum.elim_inr]
  rfl

end ExteriorAlgebra

namespace AbelianGauge

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] {s : Type*}
  [Fintype s] [DecidableEq s] (p : (Fin (n + 1) → ℤ) →+ X) {J : Type*} [Fintype J]
  [LinearOrder (J × Fin 2 × s)] (x : J → X × SignedPerm (Fin (n + 1))) (b : J → Fin (n + 2))
  {S : Type*} [Fintype S]

/-! ### The inserted kernel on `ℤ^{n+1}` -/

/-- The temporal potentials at the sites `y_j` of the crossing bonds. -/
def siteEval (yJ : J → Fin n → ℤ) : ((Fin n → ℤ) → ℝ) →+ (J → ℝ) :=
  (LinearMap.funLeft ℝ ℝ yJ).toAddMonoidHom

/-- The gradient `a(yₛ + e_{iₛ}) - a(yₛ)` of the temporal potentials on the links `(yₛ, iₛ)`. -/
def linkGradient (L : S → (Fin n → ℤ) × Fin n) : ((Fin n → ℤ) → ℝ) →+ (S → ℝ) where
  toFun a σ := a ((L σ).1 + Pi.single (L σ).2 1) - a (L σ).1
  map_zero' := by funext σ; simp
  map_add' a a' := by funext σ; simp only [Pi.add_apply]; ring

/-- **The inserted kernel `G[k]` on `ℤ^{n+1}`** ([LP1, eq:diag-kernel-insertion]) at the link plane
`t₀ + 1/2`: `chamberInsKernel` at the potentials `Â` of the links `(yₛ, iₛ)` of `S` at the times
`t₀ + 1` and `t₀` and at the temporal potentials `a(y) = Â([t₀, t₀ + 1] × y)`, the temporal
potentials of the crossing bonds read at the sites `y_j`. -/
def latticeInsKernel (V : Matrix s s ℂ) (ε : s → ℤˣ) (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  chamberInsKernel p x b V ε w ρ q (siteEval yJ) (linkGradient L) k
    (fun σ ↦ Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)))
    (fun σ ↦ Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)))
    (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0)))

variable {p x b}

/-- **`G[k]` is invariant under the integer gauge transformations of `ℤ^{n+1}`** ([LP1, §7.2]):
for a gauge covariant kernel and `r q = 2π`, `G[k](Â + r d λ) = G[k](Â)`. -/
theorem latticeInsKernel_add_mul_coboundary (V : Matrix s s ℂ) (ε : s → ℤˣ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {q r : ℝ} (hrq : r * q = 2 * Real.pi) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hk : ∀ A' A a, k (A' + linkGradient L a) (A + linkGradient L a) *
      fockWeight (modePhase q (siteEval yJ) a) = fockWeight (modePhase q (siteEval yJ) a) * k A' A)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℤ) :
    latticeInsKernel p x b V ε w ρ q t₀ L yJ k
        (Â + fun c ↦ r * coboundary (fun i ↦ Pi.single i 1) 0 l c) =
      latticeInsKernel p x b V ε w ρ q t₀ L yJ k Â := by
  set g : (Fin n → ℤ) → ℝ := fun y ↦ r * l (vertexEquiv (Fin.cons t₀ y)) with hg
  set g' : (Fin n → ℤ) → ℝ := fun y ↦ r * l (vertexEquiv (Fin.cons (t₀ + 1) y)) with hg'
  have hint : ∀ h : (Fin n → ℤ) → ℤ, ∀ j, ∃ m : ℤ,
      siteEval yJ (fun y ↦ r * h y) j = r * m := fun h j ↦ ⟨h (yJ j), rfl⟩
  have hφg' : (modePhase q (siteEval yJ) g' : J × Fin 2 × s → ℂ) = 1 :=
    modePhase_eq_one hrq (hint fun y ↦ l (vertexEquiv (Fin.cons (t₀ + 1) y)))
  have hφg : (modePhase q (siteEval yJ) (-g) : J × Fin 2 × s → ℂ) = 1 := by
    refine modePhase_eq_one hrq fun j ↦ ⟨-l (vertexEquiv (Fin.cons t₀ (yJ j))), ?_⟩
    simp [siteEval, hg, LinearMap.funLeft_apply]
  have hφ : ∀ a, (modePhase q (siteEval yJ) (a + g' - g) : J × Fin 2 × s → ℂ) =
      modePhase q (siteEval yJ) a := by
    intro a
    funext i
    rw [sub_eq_add_neg, modePhase_add, modePhase_add, hφg', hφg]
    simp
  have hA' : (fun σ ↦ (Â + fun c ↦ r * coboundary (fun i ↦ Pi.single i 1) 0 l c)
      (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ))) =
      (fun σ ↦ Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ))) + linkGradient L g' := by
    funext σ
    simp only [Pi.add_apply, coboundary_zero_apply, Fin.cons_add_single_succ, linkGradient,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, hg']
    push_cast
    ring
  have hA : (fun σ ↦ (Â + fun c ↦ r * coboundary (fun i ↦ Pi.single i 1) 0 l c)
      (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ))) =
      (fun σ ↦ Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ))) + linkGradient L g := by
    funext σ
    simp only [Pi.add_apply, coboundary_zero_apply, Fin.cons_add_single_succ, linkGradient,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, hg]
    push_cast
    ring
  have ha : (fun y ↦ (Â + fun c ↦ r * coboundary (fun i ↦ Pi.single i 1) 0 l c)
      (linkEquiv (Fin.cons t₀ y, 0))) =
      (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) + g' - g := by
    funext y
    simp only [Pi.add_apply, Pi.sub_apply, coboundary_zero_apply, Fin.cons_add_single_zero, hg,
      hg']
    push_cast
    ring
  rw [latticeInsKernel, latticeInsKernel, hA', hA, ha]
  exact congrArg (ExteriorAlgebra.map _) (insKernel_add_add_sub _ _ hk hφg' hφ _ _ _)

/-- **`G[k]` reads only its links**: the links of `S` at the times `t₀`, `t₀ + 1` and the
temporal links over the ends of `S` and over the crossing sites. -/
theorem latticeInsKernel_congr (V : Matrix s s ℂ) (ε : s → ℤˣ) (w : Fin (n + 2) → ℝ) (ρ q : ℝ)
    (t₀ : ℤ) (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ)
    {Â Â' : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hS : ∀ σ, Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)) =
        Â' (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)) ∧
      Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)) =
        Â' (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)) ∧
      Â (linkEquiv (Fin.cons t₀ (L σ).1, 0)) = Â' (linkEquiv (Fin.cons t₀ (L σ).1, 0)) ∧
      Â (linkEquiv (Fin.cons t₀ ((L σ).1 + Pi.single (L σ).2 1), 0)) =
        Â' (linkEquiv (Fin.cons t₀ ((L σ).1 + Pi.single (L σ).2 1), 0)))
    (hJ : ∀ j, Â (linkEquiv (Fin.cons t₀ (yJ j), 0)) = Â' (linkEquiv (Fin.cons t₀ (yJ j), 0))) :
    latticeInsKernel p x b V ε w ρ q t₀ L yJ k Â =
      latticeInsKernel p x b V ε w ρ q t₀ L yJ k Â' := by
  have h1 : (fun σ ↦ Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ))) =
      fun σ ↦ Â' (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)) := funext fun σ ↦ (hS σ).1
  have h2 : (fun σ ↦ Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ))) =
      fun σ ↦ Â' (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)) := funext fun σ ↦ (hS σ).2.1
  have hd : linkGradient L (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) =
      linkGradient L (fun y ↦ Â' (linkEquiv (Fin.cons t₀ y, 0))) := by
    funext σ
    simp only [linkGradient, AddMonoidHom.coe_mk, ZeroHom.coe_mk, (hS σ).2.2.1, (hS σ).2.2.2]
  have hφ : (modePhase q (siteEval yJ) (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) :
      J × Fin 2 × s → ℂ) =
      modePhase q (siteEval yJ) (fun y ↦ Â' (linkEquiv (Fin.cons t₀ y, 0))) := by
    have : siteEval yJ (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) =
        siteEval yJ (fun y ↦ Â' (linkEquiv (Fin.cons t₀ y, 0))) := funext fun j ↦ hJ j
    funext i
    simp only [modePhase, this]
  rw [latticeInsKernel, latticeInsKernel, h1, h2]
  exact congrArg (ExteriorAlgebra.map _) (insKernel_congr _ _ _ _ _ hd hφ)

omit [DecidableEq s] in
/-- **The heat kernel is gauge covariant** (the witness of the covariance hypothesis
[LP1, eq:diag-kernel-conditions]): `k(A', A) = ∏ g₁(A' - A) · 1`, the kernel of `G₁ = 1`. -/
theorem heatKernel_covariant (q : ℝ) (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    (A' A : S → ℝ) (a : (Fin n → ℤ) → ℝ) :
    (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1
        ((A' + linkGradient L a) σ - (A + linkGradient L a) σ) : ℝ) : ℂ) •
          (1 : Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ)) *
        fockWeight (modePhase q (siteEval yJ) a) =
      fockWeight (modePhase q (siteEval yJ) a) *
        (((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (A' σ - A σ) : ℝ) : ℂ) • 1) := by
  simp only [Pi.add_apply, add_sub_add_right_eq_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]

/-! ### The insertion on a torus, read at the fermion link field -/

/-- **The insertion read at the path variables of a time slab, in the fermion link field**
([LP1, proof of prop:diag-coordinate-insertions]: "the unfolded path variables are genuine local
lifts … gauge invariance therefore allows the insertion to be read directly at the path
variables"). The fermions of a torus with a boundary character see the link field of `c + β`,
`β` a flat background (`linkField_add`). [LP1] realizes the character on the covering
(LPM1 l.980–1012, eq:reg-second-reflection): a box across the seam reads its crossing fields with
the sign `χ`, and the factor `u(â_j)` of the insertion (LPM1 l.3036–3040) reads the temporal
potential the fermions see. So `G[k]` is read at `c + β`: with `Ā₀`, `ā₀` carrying the phases of
the spatial and of the temporal links of `c + β` at the time `t₀ τ`, `d Ā₀` the magnetic curvature
of `c` on the plaquettes `H`, and a box of the slab `[t₀, t₀ + 1] × ℤⁿ` containing the links read
by `G[k]` with its spatial plaquettes over `H`, the value of `G[k]` on `c + β` is
`chamberInsKernel` at `A' = (Ā₀ + d ā₀ + F^el_{t₀}) ∘ φ`, `A = Ā₀ ∘ φ` on `S` and `a = ā₀ ∘ φ`,
`φ y = ∑ᵢ yᵢ e'ᵢ`. Off the seam this is the photon reading (`β = 0`,
`liftRead_add_eq_of_phase_eq_zero`); across it the crossing phases change sign
(`liftRead_latticeInsKernel_add_eq_seam`). -/
theorem liftRead_latticeInsKernel_eq {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] {τ : T}
    {e' : Fin n → Y} {r : ℝ} (hr : r ≠ 0) (V : Matrix s s ℂ) (ε : s → ℤˣ) (w : Fin (n + 2) → ℝ)
    (ρ : ℝ) {q : ℝ} (hrq : r * q = 2 * Real.pi) (t₀ : ℤ) (L : S → (Fin n → ℤ) × Fin n)
    (yJ : J → Fin n → ℤ)
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hk : ∀ A' A a, k (A' + linkGradient L a) (A + linkGradient L a) *
      fockWeight (modePhase q (siteEval yJ) a) = fockWeight (modePhase q (siteEval yJ) a) * k A' A)
    (c β : Configuration (timeSteps τ e') r 1) (hβ : fieldStrength (timeSteps τ e') r 1 β = 0)
    {Ā₀ : CubicalCell Y (Fin n) 1 → ℝ} {ā₀ : CubicalCell Y (Fin n) 0 → ℝ}
    (hA : ∀ b, (Ā₀ b : AddCircle r) =
      phase e' r 1 (configurationSlice τ e' r 1 (t₀ • τ) (c + β)) b)
    (ha : ∀ v, (ā₀ v : AddCircle r) = temporalPhase τ e' r (t₀ • τ) (c + β) v)
    {H : Set (CubicalCell Y (Fin n) 2)}
    (hF : ∀ σ ∈ H, coboundary e' 1 Ā₀ σ =
      fieldStrength e' r 1 (configurationSlice τ e' r 1 (t₀ • τ) c) σ)
    {lo hi : Fin (n + 1) → ℤ} (hlo : lo 0 = 2 * t₀ - 1) (hhi : hi 0 = 2 * t₀ + 3)
    (hH : ∀ σ ∈ boxCells coordFrame (fun i ↦ lo i.succ) (fun i ↦ hi i.succ) 2,
      (⟨Fintype.linearCombination ℤ e' σ.site, σ.dirs⟩ : CubicalCell Y (Fin n) 2) ∈ H)
    (hS : ∀ σ, linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ) ∈ boxCells coordFrame lo hi 1 ∧
      linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ) ∈ boxCells coordFrame lo hi 1 ∧
      linkEquiv (Fin.cons t₀ (L σ).1, 0) ∈ boxCells coordFrame lo hi 1 ∧
      linkEquiv (Fin.cons t₀ ((L σ).1 + Pi.single (L σ).2 1), 0) ∈ boxCells coordFrame lo hi 1)
    (hJ : ∀ j, linkEquiv (Fin.cons t₀ (yJ j), 0) ∈ boxCells coordFrame lo hi 1) :
    liftRead (timeHom τ e') (latticeInsKernel p x b V ε w ρ q t₀ L yJ k) (c + β) =
      chamberInsKernel p x b V ε w ρ q (siteEval yJ) (linkGradient L) k
        (fun σ ↦ (Ā₀ + coboundary e' 0 ā₀ +
          temporalSlice (t₀ • τ) (fieldStrength (timeSteps τ e') r 1 c))
            (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2)))
        (fun σ ↦ Ā₀ (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2)))
        (fun y ↦ ā₀ (vertexEquiv (Fintype.linearCombination ℤ e' y))) := by
  have hFβ : fieldStrength (timeSteps τ e') r 1 (c + β) = fieldStrength (timeSteps τ e') r 1 c := by
    rw [map_add, hβ, add_zero]
  have hF' : ∀ σ ∈ H, coboundary e' 1 Ā₀ σ =
      fieldStrength e' r 1 (configurationSlice τ e' r 1 (t₀ • τ) (c + β)) σ := fun σ hσ ↦ by
    rw [fieldStrength_configurationSlice, hFβ, ← fieldStrength_configurationSlice]
    exact hF σ hσ
  have hφ : ∀ (z : Fin (n + 1) → ℤ) i,
      timeHom τ e' (z + Pi.single i 1) = timeHom τ e' z + timeSteps τ e' i :=
    fun z i ↦ by rw [map_add, timeHom_single]
  rw [liftRead_eq_of_isLiftOn_boxCells hr hφ
    (latticeInsKernel_add_mul_coboundary V ε w ρ hrq t₀ L yJ hk)
    (fun Â Â' h ↦ latticeInsKernel_congr V ε w ρ q t₀ L yJ k
      (fun σ ↦ ⟨h _ (hS σ).1, h _ (hS σ).2.1, h _ (hS σ).2.2.1, h _ (hS σ).2.2.2⟩)
      (fun j ↦ h _ (hJ j)))
    (isLiftOn_slabCochain (c + β) t₀ hA ha hF' hlo hhi hH), latticeInsKernel, ← hFβ]
  simp only [tailCell_linkEquiv_succ, tailCell_linkEquiv_zero, slabCochain_spatialCell,
    slabCochain_temporalCell, ite_true, show ¬(t₀ + 1 = t₀) by omega, ite_false]
  rfl

/-- **The inserted kernel is well defined on the slice quotient** ([LP1, proof of
prop:diag-coordinate-insertions]: the kernels are `Γ_s`-periodized): shifting the representative
`Ā₀` of the slice by a closed shift `r γ`, `γ` a closed integer cochain of `Y`, does not change the
value of `G[k]` at the path variables. Both are the value of `G[k]` on `c + β`. -/
theorem chamberInsKernel_add_closedShift_eq {T Y : Type*} [AddCommGroup T] [AddCommGroup Y]
    {τ : T} {e' : Fin n → Y} {r : ℝ} (hr : r ≠ 0) (V : Matrix s s ℂ) (ε : s → ℤˣ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {q : ℝ} (hrq : r * q = 2 * Real.pi) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hk : ∀ A' A a, k (A' + linkGradient L a) (A + linkGradient L a) *
      fockWeight (modePhase q (siteEval yJ) a) = fockWeight (modePhase q (siteEval yJ) a) * k A' A)
    (c β : Configuration (timeSteps τ e') r 1) (hβ : fieldStrength (timeSteps τ e') r 1 β = 0)
    {Ā₀ : CubicalCell Y (Fin n) 1 → ℝ} {ā₀ : CubicalCell Y (Fin n) 0 → ℝ}
    (hA : ∀ b, (Ā₀ b : AddCircle r) =
      phase e' r 1 (configurationSlice τ e' r 1 (t₀ • τ) (c + β)) b)
    (ha : ∀ v, (ā₀ v : AddCircle r) = temporalPhase τ e' r (t₀ • τ) (c + β) v)
    {H : Set (CubicalCell Y (Fin n) 2)}
    (hF : ∀ σ ∈ H, coboundary e' 1 Ā₀ σ =
      fieldStrength e' r 1 (configurationSlice τ e' r 1 (t₀ • τ) c) σ)
    {lo hi : Fin (n + 1) → ℤ} (hlo : lo 0 = 2 * t₀ - 1) (hhi : hi 0 = 2 * t₀ + 3)
    (hH : ∀ σ ∈ boxCells coordFrame (fun i ↦ lo i.succ) (fun i ↦ hi i.succ) 2,
      (⟨Fintype.linearCombination ℤ e' σ.site, σ.dirs⟩ : CubicalCell Y (Fin n) 2) ∈ H)
    (hS : ∀ σ, linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ) ∈ boxCells coordFrame lo hi 1 ∧
      linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ) ∈ boxCells coordFrame lo hi 1 ∧
      linkEquiv (Fin.cons t₀ (L σ).1, 0) ∈ boxCells coordFrame lo hi 1 ∧
      linkEquiv (Fin.cons t₀ ((L σ).1 + Pi.single (L σ).2 1), 0) ∈ boxCells coordFrame lo hi 1)
    (hJ : ∀ j, linkEquiv (Fin.cons t₀ (yJ j), 0) ∈ boxCells coordFrame lo hi 1)
    {γ : CubicalCell Y (Fin n) 1 → ℤ} (hγ : coboundary e' 1 γ = 0) :
    chamberInsKernel p x b V ε w ρ q (siteEval yJ) (linkGradient L) k
        (fun σ ↦ ((Ā₀ + fun b ↦ r * γ b) + coboundary e' 0 ā₀ +
          temporalSlice (t₀ • τ) (fieldStrength (timeSteps τ e') r 1 c))
            (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2)))
        (fun σ ↦ (Ā₀ + fun b ↦ r * γ b)
          (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2)))
        (fun y ↦ ā₀ (vertexEquiv (Fintype.linearCombination ℤ e' y))) =
      chamberInsKernel p x b V ε w ρ q (siteEval yJ) (linkGradient L) k
        (fun σ ↦ (Ā₀ + coboundary e' 0 ā₀ +
          temporalSlice (t₀ • τ) (fieldStrength (timeSteps τ e') r 1 c))
            (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2)))
        (fun σ ↦ Ā₀ (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2)))
        (fun y ↦ ā₀ (vertexEquiv (Fintype.linearCombination ℤ e' y))) := by
  have hA' : ∀ b, (((Ā₀ + fun b ↦ r * γ b) b : ℝ) : AddCircle r) =
      phase e' r 1 (configurationSlice τ e' r 1 (t₀ • τ) (c + β)) b := fun b ↦ by
    rw [Pi.add_apply, AddCircle.coe_add, coe_mul_intCast_eq_zero, add_zero, hA b]
  have hF' : ∀ σ ∈ H, coboundary e' 1 (Ā₀ + fun b ↦ r * γ b) σ =
      fieldStrength e' r 1 (configurationSlice τ e' r 1 (t₀ • τ) c) σ := fun σ hσ ↦ by
    rw [map_add, Pi.add_apply, coboundary_mul_intCast, hγ, hF σ hσ]
    simp
  rw [← liftRead_latticeInsKernel_eq hr V ε w ρ hrq t₀ L yJ hk c β hβ hA' ha hF' hlo hhi hH hS hJ,
    liftRead_latticeInsKernel_eq hr V ε w ρ hrq t₀ L yJ hk c β hβ hA ha hF hlo hhi hH hS hJ]

/-- **The seam reading differs from the photon reading by the sign of every crossing phase**
(the witness that the reading at the fermion link field is not the photon reading, LPM1
l.980–1012, l.3036–3040): if the flat background `β` has no phases on the slice at `t₀ τ` and the
temporal phases `r/2` at `t₀ τ` (the seam plane, `exists_seam_configuration`), then with lifts
`Ā₀`, `ā₀` of the photon configuration `c`, the reading of `G[k]` at `c + β` is `chamberInsKernel`
at the temporal potential `ā₀ + r/2`, the photon reading is at `ā₀`, and every crossing phase
`u(â_j)` of the first is minus that of the second. -/
theorem liftRead_latticeInsKernel_add_eq_seam {T Y : Type*} [AddCommGroup T] [AddCommGroup Y]
    {τ : T} {e' : Fin n → Y} {r : ℝ} (hr : r ≠ 0) (V : Matrix s s ℂ) (ε : s → ℤˣ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {q : ℝ} (hrq : r * q = 2 * Real.pi) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hk : ∀ A' A a, k (A' + linkGradient L a) (A + linkGradient L a) *
      fockWeight (modePhase q (siteEval yJ) a) = fockWeight (modePhase q (siteEval yJ) a) * k A' A)
    (c β : Configuration (timeSteps τ e') r 1) (hβ : fieldStrength (timeSteps τ e') r 1 β = 0)
    (hβs : ∀ b, phase e' r 1 (configurationSlice τ e' r 1 (t₀ • τ) β) b = 0)
    (hβt : ∀ v, temporalPhase τ e' r (t₀ • τ) β v = ((r / 2 : ℝ) : AddCircle r))
    {Ā₀ : CubicalCell Y (Fin n) 1 → ℝ} {ā₀ : CubicalCell Y (Fin n) 0 → ℝ}
    (hA : ∀ b, (Ā₀ b : AddCircle r) = phase e' r 1 (configurationSlice τ e' r 1 (t₀ • τ) c) b)
    (ha : ∀ v, (ā₀ v : AddCircle r) = temporalPhase τ e' r (t₀ • τ) c v)
    {H : Set (CubicalCell Y (Fin n) 2)}
    (hF : ∀ σ ∈ H, coboundary e' 1 Ā₀ σ =
      fieldStrength e' r 1 (configurationSlice τ e' r 1 (t₀ • τ) c) σ)
    {lo hi : Fin (n + 1) → ℤ} (hlo : lo 0 = 2 * t₀ - 1) (hhi : hi 0 = 2 * t₀ + 3)
    (hH : ∀ σ ∈ boxCells coordFrame (fun i ↦ lo i.succ) (fun i ↦ hi i.succ) 2,
      (⟨Fintype.linearCombination ℤ e' σ.site, σ.dirs⟩ : CubicalCell Y (Fin n) 2) ∈ H)
    (hS : ∀ σ, linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ) ∈ boxCells coordFrame lo hi 1 ∧
      linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ) ∈ boxCells coordFrame lo hi 1 ∧
      linkEquiv (Fin.cons t₀ (L σ).1, 0) ∈ boxCells coordFrame lo hi 1 ∧
      linkEquiv (Fin.cons t₀ ((L σ).1 + Pi.single (L σ).2 1), 0) ∈ boxCells coordFrame lo hi 1)
    (hJ : ∀ j, linkEquiv (Fin.cons t₀ (yJ j), 0) ∈ boxCells coordFrame lo hi 1) :
    let A' : S → ℝ := fun σ ↦ (Ā₀ + coboundary e' 0 ā₀ +
      temporalSlice (t₀ • τ) (fieldStrength (timeSteps τ e') r 1 c))
        (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2))
    let A : S → ℝ := fun σ ↦ Ā₀ (linkEquiv (Fintype.linearCombination ℤ e' (L σ).1, (L σ).2))
    let a : (Fin n → ℤ) → ℝ := fun y ↦ ā₀ (vertexEquiv (Fintype.linearCombination ℤ e' y))
    liftRead (timeHom τ e') (latticeInsKernel p x b V ε w ρ q t₀ L yJ k) (c + β) =
        chamberInsKernel p x b V ε w ρ q (siteEval yJ) (linkGradient L) k A' A
          (a + fun _ ↦ r / 2) ∧
      liftRead (timeHom τ e') (latticeInsKernel p x b V ε w ρ q t₀ L yJ k) c =
        chamberInsKernel p x b V ε w ρ q (siteEval yJ) (linkGradient L) k A' A a ∧
      ∀ i : J × Fin 2 × s,
        modePhase q (siteEval yJ) (a + fun _ ↦ r / 2) i = -modePhase q (siteEval yJ) a i := by
  intro A' A a
  have hβ₀ : fieldStrength (timeSteps τ e') r 1 (0 : Configuration (timeSteps τ e') r 1) = 0 :=
    map_zero _
  have hA₁ : ∀ b, (Ā₀ b : AddCircle r) =
      phase e' r 1 (configurationSlice τ e' r 1 (t₀ • τ) (c + β)) b := fun b ↦ by
    rw [map_add, map_add, Pi.add_apply, hβs, add_zero, hA b]
  have ha₁ : ∀ v, ((ā₀ v + r / 2 : ℝ) : AddCircle r) =
      temporalPhase τ e' r (t₀ • τ) (c + β) v := fun v ↦ by
    have h : temporalPhase τ e' r (t₀ • τ) (c + β) v =
        temporalPhase τ e' r (t₀ • τ) c v + temporalPhase τ e' r (t₀ • τ) β v := by
      simp only [temporalPhase, temporalSlice, map_add, Pi.add_apply]
    rw [h, ← ha v, hβt v, AddCircle.coe_add]
  have hd : coboundary e' 0 (fun v ↦ ā₀ v + r / 2) = coboundary e' 0 ā₀ := by
    rw [show (fun v ↦ ā₀ v + r / 2) = ā₀ + fun _ ↦ r / 2 from rfl, map_add,
      coboundary_zero_const, add_zero]
  refine ⟨?_, ?_, fun i ↦ modePhase_add_eq_neg hrq (siteEval yJ) (fun _ ↦ rfl) a i⟩
  · have h := liftRead_latticeInsKernel_eq (p := p) (x := x) (b := b) (ā₀ := fun v ↦ ā₀ v + r / 2)
      hr V ε w ρ hrq t₀ L yJ hk c β hβ hA₁ ha₁ hF hlo hhi hH hS hJ
    rw [hd] at h
    exact h
  · have h := liftRead_latticeInsKernel_eq (p := p) (x := x) (b := b) hr V ε w ρ hrq t₀ L yJ hk c
      0 hβ₀ (fun b ↦ by rw [add_zero]; exact hA b) (fun v ↦ by rw [add_zero]; exact ha v) hF hlo
      hhi hH hS hJ
    rw [add_zero] at h
    exact h

/-- A closed spatial potential and a temporal seam give a flat configuration on `T × Y`.
The construction retains the spatial phases and has temporal phase `r/2` at the seam. -/
theorem exists_seam_configuration_of_coboundary_eq_zero {T Y : Type*}
    [AddCommGroup T] [AddCommGroup Y] [DecidableEq T]
    (τ : T) (e' : Fin n → Y) (r : ℝ) (t_s : T)
    (A_s : CubicalCell Y (Fin n) 1 → ℝ) (hA_s : coboundary e' 1 A_s = 0) :
    ∃ β : Configuration (timeSteps τ e') r 1, fieldStrength (timeSteps τ e') r 1 β = 0 ∧
      (∀ t b, phase e' r 1 (configurationSlice τ e' r 1 t β) b = (A_s b : AddCircle r)) ∧
      ∀ t v, temporalPhase τ e' r t β v = if t = t_s then ((r / 2 : ℝ) : AddCircle r) else 0 := by
  set A : CubicalCell (T × Y) (Fin (n + 1)) 1 → ℝ :=
    (realSliceEquiv (T := T) (Y := Y) (n := n)).symm
      ((fun p ↦ A_s p.2), fun p ↦ if p.1 = t_s then r / 2 else 0)
    with hA
  refine ⟨((A, (0 : cocycles ℤ (timeSteps τ e') (1 + 1))) : Configuration (timeSteps τ e') r 1),
    ?_, fun t b ↦ ?_, fun t v ↦ ?_⟩
  · rw [fieldStrength_mk]
    funext σ
    simp only [Pi.add_apply, ZeroMemClass.coe_zero, Pi.zero_apply, Int.cast_zero, mul_zero,
      add_zero]
    obtain ⟨⟨t, σ'⟩ | ⟨t, b'⟩, rfl⟩ := cellEquiv.surjective σ
    · change coboundary (timeSteps τ e') 1 A (spatialCell t σ') = 0
      rw [coboundary_spatialCell, hA, spatialSlice_realSliceEquiv_symm]
      exact congrFun hA_s σ'
    · change coboundary (timeSteps τ e') 1 A (temporalCell t b') = 0
      rw [coboundary_temporalCell, hA, spatialSlice_realSliceEquiv_symm,
        spatialSlice_realSliceEquiv_symm, temporalSlice_realSliceEquiv_symm]
      dsimp only
      have hc : coboundary e' 0 (fun _ : CubicalCell Y (Fin n) 0 ↦ if t = t_s then r / 2 else 0) =
          0 := coboundary_zero_const e' _
      rw [hc]
      simp
  · rw [phase_configurationSlice, phase_mk]
    change ((A (spatialCell t b) : ℝ) : AddCircle r) = (A_s b : AddCircle r)
    rw [hA, realSliceEquiv_symm_apply_spatialCell]
  · rw [temporalPhase, phase_mk]
    change ((A (temporalCell t v) : ℝ) : AddCircle r) = _
    rw [hA, realSliceEquiv_symm_apply_temporalCell]
    split_ifs with h <;> simp [h]

/-- The zero spatial potential gives a flat configuration with only the temporal seam. -/
theorem exists_seam_configuration {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T]
    (τ : T) (e' : Fin n → Y) (r : ℝ) (t_s : T) :
    ∃ β : Configuration (timeSteps τ e') r 1, fieldStrength (timeSteps τ e') r 1 β = 0 ∧
      (∀ t b, phase e' r 1 (configurationSlice τ e' r 1 t β) b = 0) ∧
      ∀ t v, temporalPhase τ e' r t β v = if t = t_s then ((r / 2 : ℝ) : AddCircle r) else 0 := by
  simpa only [Pi.zero_apply, AddCircle.coe_zero] using
    exists_seam_configuration_of_coboundary_eq_zero τ e' r t_s 0 (map_zero _)

end AbelianGauge
