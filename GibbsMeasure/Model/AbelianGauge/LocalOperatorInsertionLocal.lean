/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CoverInsertionLocal
public import GibbsMeasure.Model.AbelianGauge.LocalOperatorInsertionTime
public import GibbsMeasure.Model.AbelianGauge.SliceRegularizedFamily

/-!
# The local operator insertions `G_X` are even local observables

For `X ∈ 𝔚(S, Λ)` the covering insertion `G_X = G[k_X^{(t)}]` (any Gaussian presentation of `X`,
every heat parameter `t > 0`; `t = 1/4`: `G_X`, `t = 1/8`: `G'_X`) at the source crossing placement
(`QED3/QED3.tex` (31a47c5):2954–2969: lower chamber sites `(t₀, y_j; r_j)` with `r_j.left 0 = 1`,
`r_j.right⁻¹ 0 = 0`, bonds of type `n + 1`) is an even local observable of every box containing its
support data (QED3.tex 31a47c5:2979–3009): `coverLatticeInsKernel_localWeyl_mem_boxObsEven`, and of
the canonical cube `B^♯(c, S, Λ)` when `Λ = {y_j}` contains the endpoints of `S`:
`coverLatticeInsKernel_localWeyl_mem_boxObsEven_sharp`. The
kernel conditions eq:diag-kernel-conditions (gauge covariance, Gaussian decay), parity and Borel
entries are those of the regularized kernels of a graded presentation
(`exists_regularizedKernels_localWeylFamily`), transported to the given presentation by
`MeasureTheory.Lp.sum_regularizedKernel_eq_of_sum_eq`.

The cube `B^♯` is covariant under coordinate translations and reflections (QED3.tex
31a47c5:2982–2983): at the translated, spatially reflected and time-reflected data of the image
theorems it is the image cube (`insBoxSharp_translate`, `insBoxSharp_mirror`,
`insBoxSharp_timeMirror`; centre moved by the motion, half-width unchanged).
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Matrix ExteriorAlgebra AffineSignedPerm CubicalCell CubicalCochain
open scoped BoundedContinuousFunction

namespace AbelianGauge

variable {J S : Type*} [Fintype J] [Fintype S] [DecidableEq S]
  [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]

/-- **`G_X ∈ 𝒢^{ev}(B)`** (QED3.tex 31a47c5:2979–3009, with eq:diag-insertion-growth): for
`X ∈ 𝔚(S, Λ)` with an arbitrary Gaussian presentation, heat parameter `t > 0` and `r q = 2π`, the
covering insertion `G_X` at the source crossing placement over the sites `y_j` (lower sites
`(t₀, y_j; r_j)`, `r_j.left 0 = 1`, `r_j.right⁻¹ 0 = 0`, bonds of type `3`) is an even local
observable of every box `cube y R` containing the links of `S` at both times, the temporal links and
plaquettes over `S`, the temporal links over the `y_j` and the unit cubes of both crossing sites,
for an injective family `L` of links (`S` a set of links). -/
theorem coverLatticeInsKernel_localWeyl_mem_boxObsEven {κ : Type*} [Fintype κ] {r q : ℝ}
    (hrq : r * q = 2 * Real.pi) (rJ : J → SignedPerm (Fin 3)) (hl : ∀ j, (rJ j).left 0 = 1)
    (hr : ∀ j, (rJ j).right⁻¹ 0 = 0) (w : Fin 4 → ℝ) (ρ : ℝ) (t₀ : ℤ)
    {L : S → (Fin 2 → ℤ) × Fin 2} (hL : Function.Injective L) (yJ : J → Fin 2 → ℤ)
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
    {y : Fin 3 → ℝ} {R : ℝ}
    (hS : ∀ σ, linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ) ∈ cellsIn (cube y R) 1 ∧
      linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ) ∈ cellsIn (cube y R) 1 ∧
      linkEquiv (Fin.cons t₀ (L σ).1, 0) ∈ cellsIn (cube y R) 1 ∧
      linkEquiv (Fin.cons t₀ ((L σ).1 + Pi.single (L σ).2 1), 0) ∈ cellsIn (cube y R) 1 ∧
      plaquetteEquiv (Fin.cons t₀ (L σ).1, ⟨(0, (L σ).2.succ), Fin.succ_pos _⟩) ∈
        cellsIn (cube y R) (1 + 1))
    (hJ : ∀ j, linkEquiv (Fin.cons t₀ (yJ j), 0) ∈ cellsIn (cube y R) 1)
    (hsite : ∀ j, cube (intVec (Fin.cons t₀ (yJ j) : Fin 3 → ℤ)) (1 / 2) ⊆ cube y R ∧
      cube (intVec (Fin.cons (t₀ + 1) (yJ j) : Fin 3 → ℤ)) (1 / 2) ⊆ cube y R) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    coverLatticeInsKernel (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3)
        hadamardUnitaryDouble ε w ρ q t₀ L yJ
        (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
          (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
          (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
            (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
          (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
            (WithLp.toLp 2 A) (WithLp.toLp 2 B))) ∈
      boxObsEven (Fin 2 ⊕ Fin 2) r y R := by
  intro ε
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hrq
    exact Real.pi_pos.ne' (by linarith)
  obtain ⟨kr, ⟨count, δ₀, Q₀, lam₀, c₀, M₀, u₀, hQ₀, -, -, hu₀, hX₀, hkr⟩, C, εk, hεk, hkb,
    hkm, hpar, hcov⟩ := exists_regularizedKernels_localWeylFamily (α := Unit)
      (J := fun _ ↦ J) (S := fun _ ↦ S) (spin := Fin 2 ⊕ Fin 2) hq0 (fun _ ↦ yJ) (fun _ ↦ L)
      (fun _ ↦ t) (fun _ ↦ ht) (fun _ ↦ X) (fun _ ↦ hx)
  have hkk : (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
      (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
        (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
      (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
        (WithLp.toLp 2 A) (WithLp.toLp 2 B))) = kr () := by
    funext A B
    rw [hkr, ← map_sum, ← map_sum, Lp.sum_regularizedKernel_eq_of_sum_eq ht hQ lam cc δ Υ u hu
      (hQ₀ ()) (lam₀ ()) (c₀ ()) (δ₀ ()) _ (u₀ ()) (hu₀ ()) (hX.symm.trans (hX₀ ()))]
  rw [hkk]
  have hnb (j : J) : (chamberNeighbor (AddMonoidHom.id _) (Fin.cons t₀ (yJ j), rJ j)
      (Fin.last 3)).1 = Fin.cons (t₀ + 1) (yJ j) := by
    have h := congrArg Prod.fst
      (timeMirror_chamberSite_eq_chamberNeighbor_last t₀ (yJ j) (hl j) (hr j))
    dsimp only at h
    rw [← h, timeMirror_smul_cons, show 2 * t₀ + 1 - t₀ = t₀ + 1 by ring]
  have hpar' : ∀ (A' A : S → ℝ) (I K : Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))),
      kr () A' A I K ≠ 0 → Even (I.card + K.card) := fun A' A I K h ↦ by
    rw [add_comm]
    exact hpar () A' A I K h
  have hsite' : ∀ j (α : Fin 2 ⊕ Fin 2),
      ((Fin.cons t₀ (yJ j), rJ j), α) ∈ boxSites (cube y R) ∧
        (chamberNeighbor (AddMonoidHom.id _) (Fin.cons t₀ (yJ j), rJ j) (Fin.last 3), α) ∈
          boxSites (cube y R) := fun j α ↦ by
    refine ⟨(hsite j).1, ?_⟩
    change cube (intVec (chamberNeighbor (AddMonoidHom.id _) (Fin.cons t₀ (yJ j), rJ j)
      (Fin.last 3)).1) (1 / 2) ⊆ cube y R
    rw [hnb j]
    exact (hsite j).2
  refine coverLatticeInsKernel_mem_boxObsEven (n := 2) (s := Fin 2 ⊕ Fin 2) (J := J) (S := S)
    (k := kr ()) (C := C ()) (y := y) (R := R) hrq
    (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3) hadamardUnitaryDouble ε w ρ t₀ hL
    yJ (hcov ()) hεk (hkb ()) hpar' (fun I K ↦ hkm () I K) (fun _ ↦ rfl) hnb hS hJ hsite'

/-- **`G_X ∈ 𝒢^{ev}(B^♯(c, S, Λ))`** (QED3.tex 31a47c5:2977–3009): for `X ∈ 𝔚(S, Λ)` with an
arbitrary Gaussian presentation, heat parameter `t > 0` and `r q = 2π`, the covering insertion
`G_X` at the source crossing placement over a nonempty family of sites `Λ = {y_j}` containing the
endpoints of the links of `S` (an injective family) is an even local observable of the canonical
cube `B^♯`: twice the largest half-width of the smallest box containing the unit cubes centred at
`(t₀, y_j)`, `(t₀ + 1, y_j)` (`insBoxSharpCenter`, `insBoxSharpRadius`), which contains the two
copies of `S` and the temporal links over `Λ` (`insertion_cells_mem_insBoxSharp`). -/
theorem coverLatticeInsKernel_localWeyl_mem_boxObsEven_sharp [Nonempty J] {κ : Type*}
    [Fintype κ] {r q : ℝ}
    (hrq : r * q = 2 * Real.pi) (rJ : J → SignedPerm (Fin 3)) (hl : ∀ j, (rJ j).left 0 = 1)
    (hr : ∀ j, (rJ j).right⁻¹ 0 = 0) (w : Fin 4 → ℝ) (ρ : ℝ) (t₀ : ℤ)
    {L : S → (Fin 2 → ℤ) × Fin 2} (hL : Function.Injective L) (yJ : J → Fin 2 → ℤ)
    (hΛ : ∀ σ, (∃ j, yJ j = (L σ).1) ∧ ∃ j, yJ j = (L σ).1 + Pi.single (L σ).2 1)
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
    (hX : X = ∑ j, Lp.weyl _ (δ j) * Lp.fourierMultiplierStarAlgHom _ (u j)) :
    let ε : (Fin 2 ⊕ Fin 2) → ℤˣ := Sum.elim
      (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1)
    coverLatticeInsKernel (fun j ↦ (Fin.cons t₀ (yJ j), rJ j)) (fun _ ↦ Fin.last 3)
        hadamardUnitaryDouble ε w ρ q t₀ L yJ
        (fun A B : S → ℝ ↦ ∑ j, (@Matrix.toEuclideanCLM ℂ
          (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) inferInstance inferInstance
          (@Finset.decidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2))
            (@LinearOrder.toDecidableEq (J × Fin 2 × (Fin 2 ⊕ Fin 2)) inferInstance))).symm
          (Lp.regularizedKernel t (Q j) (lam j) (cc j) (δ j) (Υ j)
            (WithLp.toLp 2 A) (WithLp.toLp 2 B))) ∈
      boxObsEven (Fin 2 ⊕ Fin 2) r (insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ) := by
  have hcells := insertion_cells_mem_insBoxSharp t₀ yJ L hΛ
  exact coverLatticeInsKernel_localWeyl_mem_boxObsEven (y := insBoxSharpCenter t₀ yJ)
    (R := insBoxSharpRadius t₀ yJ) hrq rJ hl hr w ρ t₀ hL yJ ht hx hQ hu hX hcells.1 hcells.2
    fun j ↦ ⟨cube_subset_insBoxSharp t₀ yJ j (Or.inl rfl),
      cube_subset_insBoxSharp t₀ yJ j (Or.inr rfl)⟩

end AbelianGauge

/-! ### Covariance of `B^♯` -/

namespace AbelianGauge

section SharpCovariance

variable {n : ℕ} {J' : Type*} [Fintype J'] [Nonempty J']

/-- A translate of the values translates the infimum. -/
theorem inf'_add_const_eq {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) (c : ℝ) :
    s.inf' hs (fun j ↦ f j + c) = s.inf' hs f + c := by
  obtain ⟨j₁, hj₁, h₁⟩ := Finset.exists_mem_eq_inf' hs fun j ↦ f j + c
  obtain ⟨j₂, hj₂, h₂⟩ := Finset.exists_mem_eq_inf' hs f
  have a1 := Finset.inf'_le (fun j ↦ f j + c) hj₂
  have a2 := Finset.inf'_le f hj₁
  rw [h₁] at a1 ⊢
  rw [h₂] at a2 ⊢
  linarith

/-- `x ↦ c - x` carries the supremum to the infimum. -/
theorem inf'_const_sub_eq {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) (c : ℝ) :
    s.inf' hs (fun j ↦ c - f j) = c - s.sup' hs f := by
  obtain ⟨j₁, hj₁, h₁⟩ := Finset.exists_mem_eq_inf' hs fun j ↦ c - f j
  obtain ⟨j₂, hj₂, h₂⟩ := Finset.exists_mem_eq_sup' hs f
  have a1 := Finset.inf'_le (fun j ↦ c - f j) hj₂
  have a2 := Finset.le_sup' f hj₁
  rw [h₁] at a1 ⊢
  rw [h₂] at a2 ⊢
  linarith

/-- `x ↦ c - x` carries the infimum to the supremum. -/
theorem sup'_const_sub_eq {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) (c : ℝ) :
    s.sup' hs (fun j ↦ c - f j) = c - s.inf' hs f := by
  obtain ⟨j₁, hj₁, h₁⟩ := Finset.exists_mem_eq_sup' hs fun j ↦ c - f j
  obtain ⟨j₂, hj₂, h₂⟩ := Finset.exists_mem_eq_inf' hs f
  have a1 := Finset.le_sup' (fun j ↦ c - f j) hj₂
  have a2 := Finset.inf'_le f hj₁
  rw [h₁] at a1 ⊢
  rw [h₂] at a2 ⊢
  linarith

theorem insBoxLo_translate (t₀ : ℤ) (yJ : J' → Fin n → ℤ) (v : Fin (n + 1) → ℤ)
    (μ : Fin (n + 1)) :
    insBoxLo (t₀ + v 0) (fun j ↦ yJ j + Fin.tail v) μ = insBoxLo t₀ yJ μ + v μ := by
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · simp only [insBoxLo, Fin.cons_zero]
    push_cast
    ring
  · simp only [insBoxLo, Fin.cons_succ, Pi.add_apply, Fin.tail, Int.cast_add]
    rw [inf'_add_const_eq _ _ (fun j ↦ (yJ j i : ℝ))]
    ring

theorem insBoxHi_translate (t₀ : ℤ) (yJ : J' → Fin n → ℤ) (v : Fin (n + 1) → ℤ)
    (μ : Fin (n + 1)) :
    insBoxHi (t₀ + v 0) (fun j ↦ yJ j + Fin.tail v) μ = insBoxHi t₀ yJ μ + v μ := by
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · simp only [insBoxHi, Fin.cons_zero]
    push_cast
    ring
  · simp only [insBoxHi, Fin.cons_succ, Pi.add_apply, Fin.tail, Int.cast_add]
    rw [← Finset.sup'_add]
    ring

/-- **`B^♯` is covariant under translations** (QED3.tex 31a47c5:2982–2983, "this choice is
covariant under coordinate translations and reflections"): at the data translated by `v` (time
`t₀ + v₀`, crossing sites `y_j + v_s`, the translated placement of
`obsTranslate_coverLatticeInsKernel_localWeyl`) the cube `B^♯` is the translate by `v`. -/
theorem insBoxSharp_translate (t₀ : ℤ) (yJ : J' → Fin n → ℤ) (v : Fin (n + 1) → ℤ) :
    insBoxSharpCenter (t₀ + v 0) (fun j ↦ yJ j + Fin.tail v) =
        insBoxSharpCenter t₀ yJ + intVec v ∧
      insBoxSharpRadius (t₀ + v 0) (fun j ↦ yJ j + Fin.tail v) = insBoxSharpRadius t₀ yJ := by
  refine ⟨funext fun μ ↦ ?_, ?_⟩
  · simp only [insBoxSharpCenter, insBoxLo_translate, insBoxHi_translate, Pi.add_apply, intVec]
    ring
  · simp only [insBoxSharpRadius, insBoxLo_translate, insBoxHi_translate, add_sub_add_right_eq_sub]

theorem insBoxLo_mirror (t₀ : ℤ) (yJ : J' → Fin n → ℤ) (i₀ : Fin n) (c : ℤ) (μ : Fin (n + 1)) :
    insBoxLo t₀ (fun j ↦ mirrorReflection (Pi.single i₀ 1)
        (by simp [dotProduct, Pi.single_apply]) c • yJ j) μ =
      if μ = i₀.succ then c - insBoxHi t₀ yJ μ else insBoxLo t₀ yJ μ := by
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · simp [insBoxLo, (Fin.succ_ne_zero i₀).symm]
  · by_cases hi : i = i₀
    · subst hi
      simp only [insBoxLo, insBoxHi, Fin.cons_succ, mirrorReflection_single_smul_apply,
        ite_true, Int.cast_sub, Int.cast_id]
      rw [inf'_const_sub_eq _ _ (fun j ↦ (yJ j i : ℝ))]
      ring
    · simp [insBoxLo, mirrorReflection_single_smul_apply, hi]

theorem insBoxHi_mirror (t₀ : ℤ) (yJ : J' → Fin n → ℤ) (i₀ : Fin n) (c : ℤ) (μ : Fin (n + 1)) :
    insBoxHi t₀ (fun j ↦ mirrorReflection (Pi.single i₀ 1)
        (by simp [dotProduct, Pi.single_apply]) c • yJ j) μ =
      if μ = i₀.succ then c - insBoxLo t₀ yJ μ else insBoxHi t₀ yJ μ := by
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · simp [insBoxHi, (Fin.succ_ne_zero i₀).symm]
  · by_cases hi : i = i₀
    · subst hi
      simp only [insBoxLo, insBoxHi, Fin.cons_succ, mirrorReflection_single_smul_apply,
        ite_true, Int.cast_sub, Int.cast_id]
      rw [sup'_const_sub_eq _ _ (fun j ↦ (yJ j i : ℝ))]
      ring
    · simp [insBoxHi, mirrorReflection_single_smul_apply, hi]

/-- **`B^♯` is covariant under the spatial reflections** (QED3.tex 31a47c5:2982–2983): at the
crossing sites reflected by the mirror `y_ν ↦ c - y_ν` (the reflected placement of
`obsReflect_coverLatticeInsKernel_localWeyl`), the cube `B^♯` is the image of `B^♯` under the
mirror `x_{ν+1} ↦ c - x_{ν+1}` of the cover. -/
theorem insBoxSharp_mirror (t₀ : ℤ) (yJ : J' → Fin n → ℤ) (i₀ : Fin n) (c : ℤ) :
    insBoxSharpCenter t₀ (fun j ↦ mirrorReflection (Pi.single i₀ 1)
        (by simp [dotProduct, Pi.single_apply]) c • yJ j) =
        mirrorReflection (Pi.single i₀.succ 1) (by simp [dotProduct, Pi.single_apply]) c •
          insBoxSharpCenter t₀ yJ ∧
      insBoxSharpRadius t₀ (fun j ↦ mirrorReflection (Pi.single i₀ 1)
        (by simp [dotProduct, Pi.single_apply]) c • yJ j) = insBoxSharpRadius t₀ yJ := by
  refine ⟨funext fun μ ↦ ?_, ?_⟩
  · rw [mirrorReflection_single_smul_apply]
    simp only [insBoxSharpCenter, insBoxLo_mirror, insBoxHi_mirror]
    split_ifs <;> ring
  · simp only [insBoxSharpRadius]
    congr 2
    funext μ
    rw [insBoxLo_mirror, insBoxHi_mirror]
    split_ifs <;> ring

theorem insBoxLo_timeMirror (t₀ : ℤ) (yJ : J' → Fin n → ℤ) (c : ℤ) (μ : Fin (n + 1)) :
    insBoxLo (c - t₀ - 1) yJ μ = if μ = 0 then c - insBoxHi t₀ yJ μ else insBoxLo t₀ yJ μ := by
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · simp only [insBoxLo, insBoxHi, Fin.cons_zero, ite_true]
    push_cast
    ring
  · simp [insBoxLo, Fin.succ_ne_zero]

theorem insBoxHi_timeMirror (t₀ : ℤ) (yJ : J' → Fin n → ℤ) (c : ℤ) (μ : Fin (n + 1)) :
    insBoxHi (c - t₀ - 1) yJ μ = if μ = 0 then c - insBoxLo t₀ yJ μ else insBoxHi t₀ yJ μ := by
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · simp only [insBoxLo, insBoxHi, Fin.cons_zero, ite_true]
    push_cast
    ring
  · simp [insBoxHi, Fin.succ_ne_zero]

/-- **`B^♯` is covariant under the time reflections** (QED3.tex 31a47c5:2982–2983): the mirror
`x₀ ↦ c - x₀` carries the crossing plane `t₀ + ½` to `(c - t₀ - 1) + ½`, and `B^♯` at time
`c - t₀ - 1` is the image of `B^♯` at time `t₀`. At `c = 2t₀ + 1` (the plane of the insertion,
`obsReflect_timeMirror_coverLatticeInsKernel_localWeyl`) the cube is invariant. -/
theorem insBoxSharp_timeMirror (t₀ : ℤ) (yJ : J' → Fin n → ℤ) (c : ℤ) :
    insBoxSharpCenter (c - t₀ - 1) yJ =
        mirrorReflection (Pi.single (0 : Fin (n + 1)) 1) (by simp [dotProduct, Pi.single_apply])
          c • insBoxSharpCenter t₀ yJ ∧
      insBoxSharpRadius (c - t₀ - 1) yJ = insBoxSharpRadius t₀ yJ := by
  refine ⟨funext fun μ ↦ ?_, ?_⟩
  · rw [mirrorReflection_single_smul_apply]
    simp only [insBoxSharpCenter, insBoxLo_timeMirror, insBoxHi_timeMirror]
    split_ifs <;> ring
  · simp only [insBoxSharpRadius]
    congr 2
    funext μ
    rw [insBoxLo_timeMirror, insBoxHi_timeMirror]
    split_ifs <;> ring

end SharpCovariance

end AbelianGauge
