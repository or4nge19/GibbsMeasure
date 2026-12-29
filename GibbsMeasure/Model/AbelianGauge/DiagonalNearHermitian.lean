/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalPolynomialApriori
public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylKernel.Operator
public import GibbsMeasure.Specification.ApproximateReflection

/-!
# The insertion functional of the local operators is nearly Hermitian

QED3.tex 31a47c5:3569–3586 (proof of prop:diag-two-layer-principle): "For a fixed support,
`o_i^t(X) = μ_i^t(G_X)` is a unital linear functional on the local operator algebra with
`|o_i^t(X)| ≤ γ‖X‖`, where `γ = γ_{t,i}(k)`. A unital functional this close in norm to one is
nearly Hermitian. … `|o_i^t(X^*) - \overline{o_i^t(X)}| ≤ 4√(γ² - 1)‖X‖`."

* `ExteriorAlgebra.insKernel_add_kernel`, `…_smul_kernel`, `ExteriorAlgebra.crossingInsKernel_…`,
  `AbelianGauge.coverLatticeInsKernel_add_kernel`, `…_smul_kernel`: the inserted kernel `G[k]` is
  linear in `k`.
* `AbelianGauge.weylInsertion`: **the insertion `G_X`** of an operator `X` at the source crossing
  placement (QED3.tex 31a47c5:3011–3021), the covering insertion of its continuous kernel
  `k_X^{(t)}` (`MeasureTheory.Lp.weylKernel`); `isWeylInsertion_weylInsertion`: for
  `X ∈ 𝔚(S, Λ)` it is a Weyl insertion of norm `‖X‖` with cube `B♯`;
  `weylInsertion_add`, `weylInsertion_smul`: `X ↦ G_X` is linear on `𝔚(S, Λ)`;
  `weylInsertion_one`: `G_1 = 1` at the heat parameter `1/4`.
* `StarSubalgebra.norm_apply_star_sub_conj_le`: a unital function on a star subalgebra of a
  C*-algebra, linear there and of norm at most `g` there, is Hermitian up to `4√(g² - 1)`
  (`LinearMap.norm_apply_star_sub_conj_le` on the subalgebra).
* `AbelianGauge.chamberFunctional_weylInsertion_add`, `…_smul`, `…_one`: for a bounded measurable
  bosonic factor `Φ` and a torus in which `B♯` embeds, `Y ↦ Z[Φ G_Y]` is linear on `𝔚(S, Λ)` and
  `Z[Φ G_1] = Z[Φ]`; `AbelianGauge.norm_tiltedInsertion_star_sub_conj_le`: the reduction — a
  bound `|o(Y)| ≤ g‖Y‖` of `o(Y) = Z[Φ G_Y] / Z[Φ]` on `𝔚(S, Λ)`, `Z[Φ] ≠ 0`, gives
  `|o(Y^*) - \overline{o(Y)}| ≤ 4√(g² - 1)‖Y‖`.
* `AbelianGauge.insBoxSharpRadius_nonneg`, `AbelianGauge.embeds_cube_diagTorus` (cubes of radius
  `R` embed in `D(k', 2k', 2k')` once `2R + 2 < k'`),
  `AbelianGauge.chamberFunctional_diagTorus_arrayTilt_exp_pos` (`Z_{D_i}[e^{tV_i}] > 0` in every
  covering presentation).
* `AbelianGauge.obsIsometry_one_eq_one`: the transport fixes the unit observable.
* `AbelianGauge.diag_near_hermitian`: **[QED3, eq:diag-near-hermitian]** at `D_i`, with
  `γ = γ_{t,i}(k)` from `diag_amplification_weylInsertion`, for the insertions `π G_X` of every
  time direction `π e₀` (:3213–3214; `π = 1` is `G_X`). Witness:
  `diagNearHermitianWitness` (DiagonalAmplificationWitness).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge RandomField
open scoped ComplexConjugate ComplexOrder

namespace ExteriorAlgebra

section Kernel

variable {𝕜 M I : Type*} [RCLike 𝕜] [AddCommGroup M] [Module 𝕜 M] [LinearOrder I] [Fintype I]
  [Module ℚ (ExteriorAlgebra 𝕜 M)] (b : Module.Basis (I ⊕ₗ I) 𝕜 M) (f : M →ₛₗ[starRingEnd 𝕜] M)
  {S P : Type*} [Fintype S] [AddCommGroup P]

/-- The inserted kernel is additive in the kernel. -/
theorem insKernel_add_kernel (ω : I → ℝ) (φ : P → I → 𝕜) (d : P →+ (S → ℝ))
    (k k' : (S → ℝ) → (S → ℝ) → Matrix (Finset I) (Finset I) 𝕜) (A' A : S → ℝ) (a : P) :
    insKernel b f ω φ d (k + k') A' A a =
      insKernel b f ω φ d k A' A a + insKernel b f ω φ d k' A' A a := by
  simp only [insKernel, Pi.add_apply, Matrix.mul_add, ins_add, add_mul, smul_add]

/-- The inserted kernel is homogeneous in the kernel. -/
theorem insKernel_smul_kernel (ω : I → ℝ) (φ : P → I → 𝕜) (d : P →+ (S → ℝ)) (c : 𝕜)
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset I) (Finset I) 𝕜) (A' A : S → ℝ) (a : P) :
    insKernel b f ω φ d (c • k) A' A a = c • insKernel b f ω φ d k A' A a := by
  simp only [insKernel, Pi.smul_apply, Matrix.mul_smul, ins_smul, smul_mul_assoc]
  exact smul_comm _ _ _

variable {b f} in
/-- **Diagonal Fock kernels insert to crossing exponentials**: for `k(A', A) = g(A', A) · ∏ v`
(`fockWeight v`), `G[k](A', A, a) = (∏_{b ∈ S} g₁(A'_b - A_b - (d a)_b))⁻¹ g(A', A + d a) ·
exp (∑ᵢ ωᵢ φᵢ(a) (vᵢ - 1) Θ(ζᵢ) ζᵢ)`. The diagonal weights combine to `fockWeight (ω φ(a) v)`,
whose insertion is `exp (∑ᵢ ωᵢ φᵢ(a) vᵢ Θ(ζᵢ) ζᵢ)` (`ins_fockWeight_eq_exp_crossingSum`); the
crossing sums are central, so the product with `e^{-S^×(a)}` is the exponential of the
difference. At `v = 1` this is `insKernel_smul_one`. -/
theorem insKernel_smul_fockWeight
    (hf : ∀ i, f (b (toLex (Sum.inr i))) = b (toLex (Sum.inl i))) {ω : I → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (φ : P → I → 𝕜) (d : P →+ (S → ℝ)) (g : (S → ℝ) → (S → ℝ) → 𝕜)
    (v : I → 𝕜) (A' A : S → ℝ) (a : P) :
    insKernel b f ω φ d (fun A' A ↦ g A' A • fockWeight v) A' A a =
      ((((∏ s, ProbabilityTheory.gaussianPDFReal 0 1 (A' s - A s - d a s))⁻¹ : ℝ) : 𝕜) *
        g A' (A + d a)) •
        IsNilpotent.exp (crossingSum b fun i ↦ (ω i : 𝕜) * φ a i * (v i - 1)) := by
  have hD : fockWeight (fun i ↦ (√(ω i) : 𝕜)) * fockWeight v * fockWeight (φ a) *
      fockWeight (fun i ↦ (√(ω i) : 𝕜)) = fockWeight fun i ↦ (ω i : 𝕜) * φ a i * v i := by
    rw [fockWeight_mul, fockWeight_mul, fockWeight_mul]
    congr 1
    ext i
    have h := congrArg (fun x : ℝ ↦ (x : 𝕜)) (Real.mul_self_sqrt (hω i))
    simp only [RCLike.ofReal_mul] at h
    simp only [Pi.mul_apply]
    linear_combination (v i * φ a i) * h
  have hz := quadratic_mem_center (R := 𝕜) Finset.univ (fun i ↦ (ω i : 𝕜) * φ a i * v i)
    (fun i ↦ b (toLex (Sum.inl i))) (fun i ↦ b (toLex (Sum.inr i)))
  have hc : Commute (crossingSum b fun i ↦ (ω i : 𝕜) * φ a i * v i)
      (-crossingSum b fun i ↦ (ω i : 𝕜) * φ a i) :=
    (Subalgebra.mem_center_iff.1 hz _).symm
  have hn₁ : IsNilpotent (crossingSum b fun i ↦ (ω i : 𝕜) * φ a i * v i) :=
    isNilpotent_sum_smul_ι_mul_ι _ _ _ _
  have hn₂ : IsNilpotent (crossingSum b fun i ↦ (ω i : 𝕜) * φ a i) :=
    isNilpotent_sum_smul_ι_mul_ι _ _ _ _
  have hsum : (crossingSum b fun i ↦ (ω i : 𝕜) * φ a i * v i) +
      -crossingSum b (fun i ↦ (ω i : 𝕜) * φ a i) =
      crossingSum b fun i ↦ (ω i : 𝕜) * φ a i * (v i - 1) := by
    simp only [crossingSum, quadratic, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← neg_smul, ← add_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring
  rw [insKernel, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hD, ins_smul,
    ins_fockWeight_eq_exp_crossingSum hf, smul_mul_assoc,
    ← IsNilpotent.exp_add_of_commute hc hn₁ hn₂.neg, hsum, smul_smul]

end Kernel

section Crossing

variable {N : Type*} [AddCommGroup N] [Module ℂ N] {I : Type*} [Fintype I] [LinearOrder I]
  {S P : Type*} [Fintype S] [AddCommGroup P]

/-- The inserted kernel on the crossing modes is additive in the kernel. -/
theorem crossingInsKernel_add_kernel (lo up : I → N) (ω : I → ℝ) (φ : P → I → ℂ)
    (d : P →+ (S → ℝ)) (k k' : (S → ℝ) → (S → ℝ) → Matrix (Finset I) (Finset I) ℂ)
    (A' A : S → ℝ) (a : P) :
    crossingInsKernel lo up ω φ d (k + k') A' A a =
      crossingInsKernel lo up ω φ d k A' A a + crossingInsKernel lo up ω φ d k' A' A a := by
  rw [crossingInsKernel, crossingInsKernel, crossingInsKernel, insKernel_add_kernel, map_add]

/-- The inserted kernel on the crossing modes is homogeneous in the kernel. -/
theorem crossingInsKernel_smul_kernel (lo up : I → N) (ω : I → ℝ) (φ : P → I → ℂ)
    (d : P →+ (S → ℝ)) (c : ℂ) (k : (S → ℝ) → (S → ℝ) → Matrix (Finset I) (Finset I) ℂ)
    (A' A : S → ℝ) (a : P) :
    crossingInsKernel lo up ω φ d (c • k) A' A a = c • crossingInsKernel lo up ω φ d k A' A a := by
  rw [crossingInsKernel, crossingInsKernel, insKernel_smul_kernel, map_smul]

/-- **Diagonal Fock kernels insert to crossing exponentials on the crossing modes**
(`insKernel_smul_fockWeight`): `G[g · ∏ v](A', A, a) = (∏_{b ∈ S} g₁(A'_b - A_b - (d a)_b))⁻¹ ·
g(A', A + d a) · exp (∑ᵢ ωᵢ φᵢ(a) (vᵢ - 1) ι(Θ ζᵢ) ι(ζᵢ))`. -/
theorem crossingInsKernel_smul_fockWeight [Module ℚ (ExteriorAlgebra ℂ N)] (lo up : I → N)
    {ω : I → ℝ} (hω : ∀ i, 0 ≤ ω i) (φ : P → I → ℂ) (d : P →+ (S → ℝ))
    (g : (S → ℝ) → (S → ℝ) → ℂ) (v : I → ℂ) (A' A : S → ℝ) (a : P) :
    crossingInsKernel lo up ω φ d (fun A' A ↦ g A' A • fockWeight v) A' A a =
      ((((∏ s, ProbabilityTheory.gaussianPDFReal 0 1 (A' s - A s - d a s))⁻¹ : ℝ) : ℂ) *
        g A' (A + d a)) • IsNilpotent.exp (∑ i, ((ω i : ℂ) * φ a i * (v i - 1)) •
          (ι ℂ (lo i) * ι ℂ (up i))) := by
  have hnil : IsNilpotent (crossingSum (Pi.basisFun ℂ (I ⊕ₗ I))
      fun i ↦ (ω i : ℂ) * φ a i * (v i - 1)) := isNilpotent_sum_smul_ι_mul_ι _ _ _ _
  rw [crossingInsKernel, insKernel_smul_fockWeight (b := Pi.basisFun ℂ (I ⊕ₗ I))
    (f := modeSwap) modeSwap_basisFun_inr hω, map_smul, ← map_modeEmb_crossingSum]
  exact congrArg _ (IsNilpotent.map_exp hnil (map (modeEmb lo up)))

end Crossing

end ExteriorAlgebra

namespace AbelianGauge

section Cover

variable {n : ℕ} {s J S : Type*} [Fintype s] [Fintype J] [Fintype S] [LinearOrder (J × Fin 2 × s)]

/-- The covering insertion is additive in the kernel. -/
theorem coverLatticeInsKernel_add_kernel (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) (V : Matrix s s ℂ) (ε : s → ℤˣ) (w : Fin (n + 2) → ℝ) (ρ q : ℝ)
    (t₀ : ℤ) (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    (k k' : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    coverLatticeInsKernel x b V ε w ρ q t₀ L yJ (k + k') Â =
      coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â +
        coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k' Â := by
  unfold coverLatticeInsKernel
  exact ExteriorAlgebra.crossingInsKernel_add_kernel _ _ _ _ _ _ _ _ _ _

/-- The covering insertion is homogeneous in the kernel. -/
theorem coverLatticeInsKernel_smul_kernel
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) (V : Matrix s s ℂ) (ε : s → ℤˣ) (w : Fin (n + 2) → ℝ) (ρ q : ℝ)
    (t₀ : ℤ) (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ) (c : ℂ)
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    coverLatticeInsKernel x b V ε w ρ q t₀ L yJ (c • k) Â =
      c • coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â := by
  unfold coverLatticeInsKernel
  exact ExteriorAlgebra.crossingInsKernel_smul_kernel _ _ _ _ _ _ _ _ _ _

/-- **Diagonal Fock kernels insert to crossing exponentials on the covering lattice**
(`crossingInsKernel_smul_fockWeight`, `coverLatticeInsKernel_smul_one`): the insertion of
`g · ∏ v` is the insertion of the scalar kernel `g · 1` times
`exp (∑ᵢ ωᵢ e^{iq𝔮(i) a(y_j)} (vᵢ - 1) Θζᵢ ζᵢ)`, `a(y) = Â([t₀, t₀ + 1] × y)` the temporal
potentials, `ωᵢ` the crossing weights and `Θζᵢ`, `ζᵢ` the covering crossing modes (`loMode`,
`upMode`). -/
theorem coverLatticeInsKernel_smul_fockWeight
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) (V : Matrix s s ℂ) (ε : s → ℤˣ)
    {w : Fin (n + 2) → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (q : ℝ) (t₀ : ℤ) (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    (g : (S → ℝ) → (S → ℝ) → ℂ) (v : J × Fin 2 × s → ℂ)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    coverLatticeInsKernel x b V ε w ρ q t₀ L yJ
        (fun A' A ↦ g A' A • ExteriorAlgebra.fockWeight v) Â =
      coverLatticeInsKernel x b V ε w ρ q t₀ L yJ (fun A' A ↦ g A' A • 1) Â *
        IsNilpotent.exp (∑ i, ((ExteriorAlgebra.modeWeight (fun j ↦ w (b j)) ρ ε i : ℂ) *
          ExteriorAlgebra.modePhase q (siteEval yJ) (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) i *
            (v i - 1)) •
          (ExteriorAlgebra.ι ℂ (ExteriorAlgebra.loMode V ε
              (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
              (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1) i) *
            ExteriorAlgebra.ι ℂ (ExteriorAlgebra.upMode V
              (fun j α ↦ Finsupp.single
                (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), 0)) 1)
              (fun j α ↦ Finsupp.single
                (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), 1)) 1) i))) := by
  unfold coverLatticeInsKernel
  rw [ExteriorAlgebra.crossingInsKernel_smul_fockWeight _ _
      (modeWeight_nonneg (fun j ↦ hw (b j)) hρ ε),
    ExteriorAlgebra.crossingInsKernel_smul_one _ _ (modeWeight_nonneg (fun j ↦ hw (b j)) hρ ε),
    smul_one_mul]

end Cover

section Insertion

variable {J S : Type*} [Fintype J] [Fintype S] [DecidableEq S]
  [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))]

/-- **The insertion `G_X` of an operator** (QED3.tex 31a47c5:3011–3021): the covering insertion of
the continuous kernel `k_X^{(t)}` of `X` (`MeasureTheory.Lp.weylKernel`) at the source crossing
placement — crossing sites `(t₀, y_j; r_j)` with bonds of type `3`, the Hadamard crossing frame,
the source crossing signs, the links `L` — at the heat parameter `t` (`t = 1/4`: `G_X`;
`t = 1/8`: `G'_X`). -/
def weylInsertion (w : Fin 4 → ℝ) (ρ q : ℝ) (t₀ : ℤ) (yJ : J → Fin 2 → ℤ)
    (rJ : J → SignedPerm (Fin 3)) (L : S → (Fin 2 → ℤ) × Fin 2) (t : ℝ)
    (X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))) :
    (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ) :=
  coverLatticeInsKernel (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3)
    hadamardUnitaryDouble
    (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
    w ρ q t₀ L yJ
    (fun A B : S → ℝ ↦ (@Matrix.toEuclideanCLM ℂ
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
      (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
        (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
      (Lp.weylKernel _ t X (WithLp.toLp 2 A) (WithLp.toLp 2 B)))

/-- **`G_X` is a Weyl insertion of norm `‖X‖`** (QED3.tex 31a47c5:3018–3021): for `X ∈ 𝔚(S, Λ)`
at the source crossing placement, the insertion of its continuous kernel at heat parameter
`t > 0` is the covering insertion of any of its Gaussian presentations
(`MeasureTheory.Lp.weylKernel_eq_sum`, `isWeylInsertion_coverLatticeInsKernel`). -/
theorem isWeylInsertion_weylInsertion [Nonempty J] {q : ℝ} (w : Fin 4 → ℝ) (ρ : ℝ) (t₀ : ℤ)
    (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
    (hl : ∀ j, (rJ j).left 0 = 1) (hr : ∀ j, (rJ j).right⁻¹ 0 = 0)
    {L : S → (Fin 2 → ℤ) × Fin 2} (hL : Function.Injective L)
    (hJ : Function.Injective fun j ↦ (yJ j, rJ j))
    (hΛ : ∀ σ, (∃ j, yJ j = (L σ).1) ∧ ∃ j, yJ j = (L σ).1 + Pi.single (L σ).2 1)
    {t : ℝ} (ht : 0 < t)
    {X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hx : X ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge
      fun σ ↦ linkEquiv (L σ)) :
    IsWeylInsertion J S q w ρ t ‖X‖ (insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ)
      (weylInsertion w ρ q t₀ yJ rJ L t X) := by
  obtain ⟨n, δ, Q, lam, a, Υ, u, hQ, -, -, hu, hX⟩ := Lp.exists_eq_sum_weyl_mul_gaussian hx
  have key := isWeylInsertion_coverLatticeInsKernel w ρ t₀ yJ rJ hl hr hL hJ hΛ ht hx hQ hu hX
  have hG : weylInsertion w ρ q t₀ yJ rJ L t X = coverLatticeInsKernel
      (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3) hadamardUnitaryDouble
      (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
      w ρ q t₀ L yJ
      (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
        (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
        (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
          (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
        (Lp.regularizedKernel t (Q j) (lam j) (a j) (δ j) (Υ j)
          (WithLp.toLp 2 A) (WithLp.toLp 2 B))) :=
    congrArg (coverLatticeInsKernel _ _ _ _ w ρ q t₀ L yJ) (funext fun A ↦ funext fun B ↦ by
      rw [Lp.weylKernel_eq_sum ht hQ lam a δ Υ u hu hX, map_sum])
  rw [hG]
  exact key

variable (w : Fin 4 → ℝ) (ρ q : ℝ) (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
  (L : S → (Fin 2 → ℤ) × Fin 2)

/-- **`X ↦ G_X` is additive on `𝔚(S, Λ)`** (`MeasureTheory.Lp.weylKernel_add`). -/
theorem weylInsertion_add {t : ℝ} (ht : 0 < t)
    {X Y : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hX : X ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge
      fun σ ↦ linkEquiv (L σ))
    (hY : Y ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge
      fun σ ↦ linkEquiv (L σ)) :
    weylInsertion w ρ q t₀ yJ rJ L t (X + Y) =
      weylInsertion w ρ q t₀ yJ rJ L t X + weylInsertion w ρ q t₀ yJ rJ L t Y := by
  funext Â
  rw [Pi.add_apply, weylInsertion, weylInsertion, weylInsertion,
    ← coverLatticeInsKernel_add_kernel]
  refine congrArg (fun k ↦ coverLatticeInsKernel _ _ _ _ w ρ q t₀ L yJ k Â)
    (funext fun A ↦ funext fun B ↦ ?_)
  rw [Pi.add_apply, Pi.add_apply, Lp.weylKernel_add ht hX hY, map_add]

/-- **`X ↦ G_X` is homogeneous on `𝔚(S, Λ)`** (`MeasureTheory.Lp.weylKernel_smul`). -/
theorem weylInsertion_smul {t : ℝ} (ht : 0 < t)
    {X : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hX : X ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge
      fun σ ↦ linkEquiv (L σ)) (c : ℂ) :
    weylInsertion w ρ q t₀ yJ rJ L t (c • X) = c • weylInsertion w ρ q t₀ yJ rJ L t X := by
  funext Â
  rw [Pi.smul_apply, weylInsertion, weylInsertion, ← coverLatticeInsKernel_smul_kernel]
  refine congrArg (fun k ↦ coverLatticeInsKernel _ _ _ _ w ρ q t₀ L yJ k Â)
    (funext fun A ↦ funext fun B ↦ ?_)
  rw [Pi.smul_apply, Pi.smul_apply, Lp.weylKernel_smul ht hX c, map_smul]

/-- **`G_1 = 1`** (QED3.tex 31a47c5:3018–3021 at `X = 1`, [LP1, §7.2]): the kernel of the identity
at the heat parameter `1/4` is the heat kernel `∏ g₁(A' - A) · 1` (`weylKernel_one`,
`Matrix.gaussianKernel_half_one`), which inserts `1` (`coverLatticeInsKernel_heat`). -/
theorem weylInsertion_one {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    weylInsertion w ρ q t₀ yJ rJ L (1 / 4) 1 = 1 := by
  have hk : (fun A B : S → ℝ ↦ (@Matrix.toEuclideanCLM ℂ
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
      (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
        (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
      (Lp.weylKernel _ (1 / 4) 1 (WithLp.toLp 2 A) (WithLp.toLp 2 B))) =
      fun A' A ↦ ((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (A' σ - A σ) : ℝ) : ℂ) • 1 := by
    funext A B
    have h2 : (2 * (1 / 4) : ℝ) • (1 : Matrix S S ℝ) + 0 = (1 / 2 : ℝ) • 1 := by
      rw [add_zero]
      norm_num
    rw [Lp.weylKernel_one (by norm_num), Lp.regularizedKernel, h2]
    have hlam : (0 : S → ℂ) - (2 * ((1 / 4 : ℝ) : ℂ)) •
        (Complex.ofReal ∘ (0 : EuclideanSpace ℝ S).ofLp) = 0 := by
      funext x
      simp
    have hx : (WithLp.toLp 2 A - WithLp.toLp 2 B : EuclideanSpace ℝ S).ofLp = A - B := rfl
    simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, Complex.ofReal_one, mul_one]
    rw [hlam, hx, Matrix.gaussianKernel_half_one, map_smul, map_one]
    rfl
  funext Â
  rw [Pi.one_apply, weylInsertion, hk]
  exact coverLatticeInsKernel_heat _ _ _ _ hw hρ _ _ _ _ Â

end Insertion


/-- The cube `B♯` has a nonnegative radius. -/
theorem insBoxSharpRadius_nonneg {n : ℕ} {J' : Type*} [Fintype J'] [Nonempty J'] (t₀ : ℤ)
    (yJ : J' → Fin n → ℤ) : 0 ≤ insBoxSharpRadius t₀ yJ :=
  mul_nonneg zero_le_two ((div_nonneg (sub_nonneg.2 (insBoxLo_le_insBoxHi t₀ yJ 0))
    zero_le_two).trans (Finset.le_sup' (fun μ : Fin (n + 1) ↦
      (insBoxHi t₀ yJ μ - insBoxLo t₀ yJ μ) / 2) (Finset.mem_univ 0)))

/-- **A unital functional on a star subalgebra, linear on it and of norm at most `g` there, is
Hermitian up to `4 √(g² - 1)`** (`LinearMap.norm_apply_star_sub_conj_le` on the subalgebra, a
C*-algebra). -/
theorem _root_.StarSubalgebra.norm_apply_star_sub_conj_le {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [StarRing B] [CStarRing B] [StarModule ℂ B] (A : StarSubalgebra ℂ B)
    {f : B → ℂ} (hadd : ∀ x ∈ A, ∀ y ∈ A, f (x + y) = f x + f y)
    (hsmul : ∀ x ∈ A, ∀ c : ℂ, f (c • x) = c * f x) (h1 : f 1 = 1) {g : ℝ}
    (hg : ∀ x ∈ A, ‖f x‖ ≤ g * ‖x‖) {x : B} (hx : x ∈ A) :
    ‖f (star x) - conj (f x)‖ ≤ 4 * √(g ^ 2 - 1) * ‖x‖ :=
  LinearMap.norm_apply_star_sub_conj_le (A := A) (o :=
    { toFun := fun y ↦ f y.1
      map_add' := fun y z ↦ hadd y.1 y.2 z.1 z.2
      map_smul' := fun c y ↦ hsmul y.1 y.2 c }) h1 (fun y ↦ hg y.1 y.2) ⟨x, hx⟩

/-- **The transport fixes the unit observable** `1`. -/
theorem obsIsometry_one_eq_one {n : ℕ} {s : Type*} [Fintype s]
    (g : AffineSignedPerm (Fin (n + 1))) (S S' : Matrix s s ℂ) :
    obsIsometry g S S' (1 : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) = 1 :=
  funext fun Â ↦ by rw [obsIsometry_apply, Pi.one_apply, map_one, Pi.one_apply]

section Functional

variable {J S : Type*} [Fintype J] [Fintype S] [DecidableEq S]
  [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] [Nonempty J]
  {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  [LinearOrder ((X × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  (p : (Fin 3 → ℤ) →+ X) (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
  (w : Fin 4 → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin 3) 1 → Circle) (q : ℝ) {r : ℝ}
  (b : (Fin 3 → ℤ) → Circle) (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
  (L : S → (Fin 2 → ℤ) × Fin 2) (Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)
  (π : SignedPerm (Fin 3)) (U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)

/-- **The tilted functional of the insertions is additive on `𝔚(S, Λ)`** (`weylInsertion_add`,
`chamberFunctional_add`, integrable by `integrable_berezin_smul_coverTwist_liftRead` at the cube
`B♯`, which embeds in the torus), for a bounded measurable bosonic factor `Φ`; likewise for the
transports `π G_Y` (`obsIsometry`, a linear map) with `π B♯` embedded. -/
theorem chamberFunctional_weylInsertion_add (hq : 0 < q) (hr : 0 < r) (hrq : r * q = 2 * Real.pi)
    (hl : ∀ j, (rJ j).left 0 = 1) (hr' : ∀ j, (rJ j).right⁻¹ 0 = 0)
    (hL : Function.Injective L) (hJ : Function.Injective fun j ↦ (yJ j, rJ j))
    (hΛ : ∀ σ, (∃ j, yJ j = (L σ).1) ∧ ∃ j, yJ j = (L σ).1 + Pi.single (L σ).2 1)
    (hE : Embeds p.ker (cube (π • insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ)))
    (hΦ : Measurable Φ) {K : ℝ} (hK : ∀ c, ‖Φ c‖ ≤ K)
    {Y₁ Y₂ : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (h₁ : Y₁ ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge
      (fun σ ↦ linkEquiv (L σ)))
    (h₂ : Y₂ ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge
      (fun σ ↦ linkEquiv (L σ))) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
        (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
              (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) (Y₁ + Y₂))) c)) =
      chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
        (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
              (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) Y₁)) c)) +
      chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
        (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
              (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) Y₂)) c)) := by
  have hsplit : (fun c ↦ Φ c • coverTwist p b (liftRead p
      (obsIsometry (SemidirectProduct.inr π) U Uᴴ
        (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) (Y₁ + Y₂))) c)) =
      (fun c ↦ Φ c • coverTwist p b (liftRead p
        (obsIsometry (SemidirectProduct.inr π) U Uᴴ
          (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) Y₁)) c)) +
      (fun c ↦ Φ c • coverTwist p b (liftRead p
        (obsIsometry (SemidirectProduct.inr π) U Uᴴ
          (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) Y₂)) c)) := funext fun c ↦ by
    rw [weylInsertion_add w ρ q t₀ yJ rJ L (by norm_num) h₁ h₂]
    simp only [liftRead, Pi.add_apply, map_add, smul_add]
  rw [hsplit]
  exact chamberFunctional_add p γ w ρ M τ r
    (integrable_berezin_smul_coverTwist_liftRead p γ w ρ M τ hr b
      (obsIsometry_inr_mem_boxObsEven ((isWeylInsertion_weylInsertion w ρ t₀ yJ rJ hl hr' hL hJ hΛ
        (by norm_num) h₁).mem_boxObsEven hq hrq (by norm_num)) π U Uᴴ) hE hΦ hK)
    (integrable_berezin_smul_coverTwist_liftRead p γ w ρ M τ hr b
      (obsIsometry_inr_mem_boxObsEven ((isWeylInsertion_weylInsertion w ρ t₀ yJ rJ hl hr' hL hJ hΛ
        (by norm_num) h₂).mem_boxObsEven hq hrq (by norm_num)) π U Uᴴ) hE hΦ hK)

omit [Nonempty J] [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] in
/-- **The tilted functional of the insertions is homogeneous on `𝔚(S, Λ)`**
(`weylInsertion_smul`, `chamberFunctional_smul`). -/
theorem chamberFunctional_weylInsertion_smul
    {Y : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hY : Y ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge
      (fun σ ↦ linkEquiv (L σ))) (a : ℂ) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
        (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
              (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) (a • Y))) c)) =
      a * chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
        (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
              (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) Y)) c)) := by
  have hs : (fun c ↦ Φ c • coverTwist p b (liftRead p
      (obsIsometry (SemidirectProduct.inr π) U Uᴴ
        (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) (a • Y))) c)) =
      a • (fun c ↦ Φ c • coverTwist p b (liftRead p
        (obsIsometry (SemidirectProduct.inr π) U Uᴴ
          (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) Y)) c)) := funext fun c ↦ by
    rw [weylInsertion_smul w ρ q t₀ yJ rJ L (by norm_num) hY a]
    simp only [liftRead, Pi.smul_apply, map_smul, smul_comm (Φ c) a]
  rw [hs]
  exact chamberFunctional_smul p γ w ρ M τ r a _

omit [Nonempty J] [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] in
/-- **The tilted functional of the insertion of `1` is the normalization** (`weylInsertion_one`:
`G_1 = 1`), for `w ≥ 0`, `|ρ| ≤ 1`, and of its transport (`π 1 = 1`). -/
theorem chamberFunctional_weylInsertion_one (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
        (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
              (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) 1)) c)) =
      chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • 1) := by
  have h1 : (fun c ↦ Φ c • coverTwist p b (liftRead p
      (obsIsometry (SemidirectProduct.inr π) U Uᴴ
        (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) 1)) c)) = fun c ↦ Φ c • 1 := funext fun c ↦ by
    rw [weylInsertion_one q t₀ yJ rJ L hw hρ, obsIsometry_one_eq_one]
    simp only [liftRead, Pi.one_apply, map_one]
  rw [h1]

/-- **Reduction of eq:diag-near-hermitian to the amplified bound** (QED3.tex 31a47c5:3569–3586;
a lemma, the source statement is `diag_near_hermitian`): for a bounded measurable bosonic factor
`Φ`, a torus in which the cube `B♯` of the placement embeds, a nonzero normalization `Z[Φ]` and
`w ≥ 0`, `|ρ| ≤ 1`, the functional `o(Y) = Z[Φ G_Y] / Z[Φ]` of the insertions `G_Y`
(`weylInsertion` at the heat parameter `1/4`) is linear and unital on `𝔚(S, Λ)`
(`chamberFunctional_weylInsertion_add`, `…_smul`, `…_one`); so a bound `|o(Y)| ≤ g‖Y‖` there
gives `|o(Y^*) - \overline{o(Y)}| ≤ 4√(g² - 1)‖Y‖`
(`StarSubalgebra.norm_apply_star_sub_conj_le`); the same for `o(Y) = Z[Φ (π G_Y)] / Z[Φ]`, the
transport of the insertions by a signed permutation `π` (`obsIsometry`, any spin matrix `U`),
with `π B♯` embedded. -/
theorem norm_tiltedInsertion_star_sub_conj_le (hq : 0 < q) (hr : 0 < r)
    (hrq : r * q = 2 * Real.pi) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (hl : ∀ j, (rJ j).left 0 = 1) (hr' : ∀ j, (rJ j).right⁻¹ 0 = 0)
    (hL : Function.Injective L) (hJ : Function.Injective fun j ↦ (yJ j, rJ j))
    (hΛ : ∀ σ, (∃ j, yJ j = (L σ).1) ∧ ∃ j, yJ j = (L σ).1 + Pi.single (L σ).2 1)
    (hE : Embeds p.ker (cube (π • insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ)))
    (hΦ : Measurable Φ) {K : ℝ} (hK : ∀ c, ‖Φ c‖ ≤ K)
    (hZ : chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • 1) ≠ 0) {g : ℝ}
    (hg : ∀ Y ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge
      (fun σ ↦ linkEquiv (L σ)),
      ‖chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
          (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) Y)) c)) /
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • 1)‖ ≤ g * ‖Y‖)
    {Y : Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
      (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S))}
    (hY : Y ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1)) ExteriorAlgebra.modeCharge
      (fun σ ↦ linkEquiv (L σ))) :
    ‖chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
          (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) (star Y))) c)) /
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • 1) -
      conj (chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
          (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) Y)) c)) /
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • 1))‖ ≤ 4 * √(g ^ 2 - 1) * ‖Y‖ :=
  StarSubalgebra.norm_apply_star_sub_conj_le _
    (f := fun Y ↦ chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
      (liftRead p (obsIsometry (SemidirectProduct.inr π) U Uᴴ
            (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) Y)) c)) /
        chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • 1))
    (fun Y₁ h₁ Y₂ h₂ ↦ by
      rw [chamberFunctional_weylInsertion_add p γ w ρ M τ q b t₀ yJ rJ L Φ π U hq hr hrq hl hr' hL
        hJ hΛ hE hΦ hK h₁ h₂, add_div])
    (fun Y₁ h₁ a ↦ by
      rw [chamberFunctional_weylInsertion_smul p γ w ρ M τ q b t₀ yJ rJ L Φ π U h₁
        a, mul_div_assoc])
    (by
      rw [chamberFunctional_weylInsertion_one p γ w ρ M τ q b t₀ yJ rJ L Φ π U hw
        hρ, div_self hZ])
    hg hY

end Functional

open Classical in
/-- **The array-tilted partition function of `D(k', 2k', 2k')` is positive in every covering
presentation** (`chamberFunctional_exp_pos` with `|V| ≤ N |O|₁`, `norm_lift_arrayTilt_le`; the
presentation `τ` is arbitrary, `chamberFunctional_arrayTilt_exp_pos` is `τ = τ_D`). -/
theorem chamberFunctional_diagTorus_arrayTilt_exp_pos {k' h : ℕ} {A : Fin 3 → ℤ}
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
      ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [Fintype (torusWallGroup diagFrame A (2 * h)
      ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])]
    {r : ℝ} (hr : 0 < r) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ)
    (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
      ((2 * k' : ℕ) : ℤ)) (Fin 3) 1 → Circle)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) {t : ℝ} (ht : 0 ≤ t) :
    0 < chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
        ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
      (fun c ↦ NormedSpace.exp ((t : ℂ) •
        AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
          ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
          (fieldStrength _ r 1 c) • 1) :=
  chamberFunctional_exp_pos (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
    ((2 * k' : ℕ) : ℤ))) w ρ M τ isHermitian_pauli hr pauli_mul_add_pauli_mul
    (fun i ↦ (hw i).ne') ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne
    (arrayTilt diagFrame A (2 * h) ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2
      cO) (lift_arrayTilt_eq_torusFold 2 cO hO) (K := Fintype.card (torusWallGroup diagFrame A
        (2 * h) ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)]) *
          AddMonoidAlgebra.l1Norm cO)
    (fun F ↦ by
      have hF := norm_lift_arrayTilt_le (nf := diagFrame) (A := A) (W := 2 * h)
        (p := ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)]) 2 cO F
      have e := lift_arrayTilt_eq_torusFold (nf := diagFrame) (A := A) (W := 2 * h)
        (p := ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)]) 2 cO hO F
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      exact (congrArg (‖·‖) e).symm.trans_le hF) ht

/-- **The cube `B♯` embeds in `D_i` once `2R + 2 < k'`** (`D(k', 2k', 2k') = adaptedTorus k'`,
`embeds_cube_adaptedTorus`), at every centre. -/
theorem embeds_cube_diagTorus {k' : ℕ} {R : ℝ} (hR0 : 0 ≤ R) (hR : 2 * R + 2 < k')
    (z : Fin 3 → ℝ) :
    Embeds (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
      ((2 * k' : ℕ) : ℤ))).ker (cube z R) := by
  rw [QuotientAddGroup.ker_mk']
  have e : diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ) = adaptedTorus (k' : ℤ) := by
    simp [adaptedTorus]
  rw [e]
  exact embeds_cube_adaptedTorus hR0 (by exact_mod_cast hR) z

open Classical in
/-- **[QED3, eq:diag-near-hermitian]** (QED3.tex 31a47c5:3569–3586, proof of
prop:diag-two-layer-principle: "For a fixed support, `o_i^t(X) = μ_i^t(G_X)` is a unital linear
functional on the local operator algebra with `|o_i^t(X)| ≤ γ‖X‖`, where `γ = γ_{t,i}(k)`. … yields
`|o_i^t(X^*) - \overline{o_i^t(X)}| ≤ 4√(γ² - 1)‖X‖`"): with the standing data of
`diag_amplification` (`nᵢ`, `h`, the radius `R`) and a support type `(J, S)`, for every choice
`h''`, `k` of eq:diag-coarse-widths at `R` there is a threshold, quantified before the offsets
`A`, the tilt `O`, the charge `q` (`r q = 2π`), `w > 0`, `|ρ| < 1`, `M`, the source crossing
placement (`t₀`, `y_j`, `r_j`, the links `L`, with cube `B♯` of radius `R`), `t ≥ 0`, the
presentation `(τ, b)` of `D_i` with the characters `-1` and the operator, after which every
`X ∈ 𝔚(S, Λ)` has `|o_i^t(X^*) - \overline{o_i^t(X)}| ≤ 4√(γ² - 1)‖X‖` for
`o_i^t(X) = Z_{D_i}[e^{tV_i} G_X] / Z_{D_i}[e^{tV_i}]` (`weylInsertion` at the heat parameter
`1/4`) and `γ = γ_{t,i}(k) = e^{2t|O|₁k³ + (h³/2) k³ Δᵢ}`; the same holds for the insertions
`π G_X` of the time direction `π e₀` (`obsIsometry`, every signed permutation `π` with a unitary
spin intertwiner `U`, :3213–3214, "for insertions in another time direction use an
orientation-preserving coordinate permutation"; `π = 1`, `U = 1` is `G_X`). Route: the amplified
bound `diag_amplification_weylInsertion` at `π G_X` (`isWeylInsertion_weylInsertion`), `π B♯`
embeds in
`D_i = adaptedTorus (nᵢ/2)` for large `i` (`embeds_cube_adaptedTorus`), `Z_{D_i}[e^{tV_i}] > 0`
(`chamberFunctional_exp_pos`), and `norm_tiltedInsertion_star_sub_conj_le`. -/
theorem diag_near_hermitian {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) (R : ℝ) (J S : Type) [Fintype J]
    [Fintype S] [DecidableEq S] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] [Nonempty J] :
    ∀ h'' k : ℕ, h ∣ h'' → 2 * R + 6 * h ≤ h'' → 16 * h'' ≤ k * h → h'' ∣ k * h →
      (∀ᶠ i in Filter.atTop, 4 * h'' ∣ n i) → (∀ᶠ i in Filter.atTop, 2 * (k * h) ∣ n i) →
      ∀ᶠ i in Filter.atTop, ∀ k' : ℕ, n i = 2 * k' → ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) →
      Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ q : ℝ, 0 < q → ∀ r : ℝ, r * q = 2 * Real.pi → ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) →
      ∀ ρ : ℝ, |ρ| < 1 → ∀ M : ℝ,
      ∀ [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
        [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
        [Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])]
        (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3))
        (L : S → (Fin 2 → ℤ) × Fin 2),
        (∀ j, (rJ j).left 0 = 1) → (∀ j, (rJ j).right⁻¹ 0 = 0) → Function.Injective L →
        Function.Injective (fun j ↦ (yJ j, rJ j)) →
        (∀ σ, (∃ j, yJ j = (L σ).1) ∧ ∃ j, yJ j = (L σ).1 + Pi.single (L σ).2 1) →
        insBoxSharpRadius t₀ yJ = R →
        ∀ (π : SignedPerm (Fin 3)) (U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), U * Uᴴ = 1 →
        (∀ v, U * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * Uᴴ =
          spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (π • v)) →
        ∀ t : ℝ, 0 ≤ t →
        ∀ (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) (Fin 3) 1 → Circle) (bD : (Fin 3 → ℤ) → Circle),
        (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1)) →
        (∀ y, bD (y + (k' : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • Pi.single 2 1) = -bD y) →
        ∀ X ∈ localWeylAlgebra 0 q
          (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ m.1))
          ExteriorAlgebra.modeCharge (fun σ ↦ linkEquiv (L σ)),
        ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                      (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                        (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) (star X))) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1) -
          conj (chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                      (obsIsometry (SemidirectProduct.inr π) U Uᴴ
                        (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) X)) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1))‖ ≤
          4 * √(Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
            (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 * (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
              cubicPressure pauli w ρ M r ![n i, n i, n i])) ^ 2 - 1) * ‖X‖ := by
  intro h'' k hdiv hL h16 hdvd h4'' h2k
  filter_upwards [diag_amplification_weylInsertion hn h8 h𝒟 hh heven h4 R J S h'' k hdiv hL h16
    hdvd h4'' h2k, hn.eventually_gt_atTop ⌈4 * R + 4⌉₊] with i hi hi'
  intro k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ hρ M _ _ _ t₀ yJ rJ
    L hl hr' hLi hJ hΛ hR π U hUU hU t ht τ bD hτ hbD X hX
  have hr : 0 < r := by
    have h2π : 0 < r * q := by rw [hrq]; positivity
    exact pos_of_mul_pos_left h2π hq.le
  let _ : LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
      (@Encodable.encode_injective _ (Encodable.ofCountable _))
  have hR0 : 0 ≤ R := hR ▸ insBoxSharpRadius_nonneg t₀ yJ
  have hk'R : 2 * R + 2 < (k' : ℝ) := by
    have h1 : ((⌈4 * R + 4⌉₊ : ℕ) : ℝ) < n i := by exact_mod_cast hi'
    have h2 : 4 * R + 4 ≤ ((⌈4 * R + 4⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h3 : (n i : ℝ) = 2 * k' := by exact_mod_cast hk'
    linarith
  have hE := embeds_cube_diagTorus (k' := k') hR0 hk'R (π • insBoxSharpCenter t₀ yJ)
  rw [← hR] at hE
  have hZ := chamberFunctional_diagTorus_arrayTilt_exp_pos (A := A) (h := h) hr hw hρ M τ cO hO ht
  have : Finite ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)]) :=
    (inferInstance : Finite ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
      ((2 * k' : ℕ) : ℤ)))
  have hΦ : Measurable fun c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' : ℤ)
      ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) (Pi.single μ 1)) r 1 ↦
      NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
        (arrayTilt diagFrame A (2 * h) ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ),
          ((2 * k' : ℕ) : ℤ)] 2 cO)) (fieldStrength _ r 1 c) := by
    exact (BoundedContinuousFunction.continuous _).measurable.comp measurable_fieldStrength
  refine norm_tiltedInsertion_star_sub_conj_le _ _ w ρ M τ q bD t₀ yJ rJ L
    (fun c ↦ NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
      (arrayTilt diagFrame A (2 * h) ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ),
        ((2 * k' : ℕ) : ℤ)] 2 cO)) (fieldStrength _ r 1 c)) π U
    hq hr hrq (fun i ↦ (hw i).le) hρ.le hl hr' hLi hJ hΛ hE hΦ
    (fun c ↦ BoundedContinuousFunction.norm_coe_le_norm _ _) hZ.ne' (fun Y hY ↦ ?_) hX
  have key := hi k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ hρ M
    (insBoxSharpCenter t₀ yJ) (weylInsertion w ρ q t₀ yJ rJ L (1 / 4) Y) ‖Y‖
    (hR ▸ isWeylInsertion_weylInsertion w ρ t₀ yJ rJ hl hr' hLi hJ hΛ (by norm_num) hY) π U hUU hU
    t ht τ bD hτ hbD
  exact key.trans_eq (mul_comm _ _)

end AbelianGauge
