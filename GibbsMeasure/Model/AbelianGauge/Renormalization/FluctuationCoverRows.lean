/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PeriodizeSupport
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationCover

/-!
# The projected weakened fluctuation field and its supported rows

QED3.tex 31a47c5 defines the kernel of a parameter family of the projected system on the smaller
torus as the restriction of `Õ(s) = O₂(p^* s)` to the character subspace, with the signed image
kernel eq:rgcov-signed-image-kernel (l.12961–12967; at the photon character `χ = 1` it is
`periodize σ π 1 O₂(p^* s)`), and prop:rgcov-supported-rows (l.13114–13124) compares a row of a
projected kernel supported in an admissible `Ỹ` with the covering row at the single-copy
parameters. For the weakened fluctuation field `𝒵(s, s')` (`weakenedFluctuation`):

* `periodize_weakenedFluctuation_comp_torusReduce` (odd `n ≠ 1`) and
  `periodize_weakenedFluctuation_comp_torusReduce_of_eq_one` (`n = 1`): the projected kernel of
  `𝒵(p^* s, p^* s')` is the composite of the projected factors, at every pair of parameters and
  every pair of sections ("products preserve this identity", l.12946);
* `periodize_weakenedFluctuation_apply_eq_of_supported`: REDUCTION — a row of the projected
  kernel whose lifted row is the same at the pullback and at the single-copy parameters, and whose
  nonzero columns there lie in a set on which the reduction of the fluctuation indices is
  injective, is the covering row at the single-copy parameters at the lifts (l.13149–13155);
* `periodize_weakenedLineMinimizer_mul_apply_eq_of_supported`: the same for the composite of the
  projected factors (odd `n ≠ 1`).

NOT stated here: the geometric content of prop:rgcov-supported-rows — that rows supported in
`Ỹ^{~j}` have their columns in `Ỹ^{~(j+2L)}`, that the single-copy and the pullback parameters
agree on the component of the row, the separation of the period copies — nor the polymer
families and the fermion rows. The photon kernels do not depend on the connections, so the
connection clause of the lemma is empty for them.

* `exists_sections_periodize_weakenedFluctuation_cover_witness`: the hypotheses of the first
  identity hold jointly at a cover of degree three.
-/

@[expose] public section

open Finset Function Matrix AffineSignedPerm

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {n M K₁ K₁' M' K₂ K₂' : ℕ} [NeZero n] [NeZero K₁']
  [NeZero K₂']

/-- **The projected weakened fluctuation field is the composite of the projected factors**
(QED3.tex 31a47c5 l.12961–12967 at `O = 𝒵(s, s')`, `χ = 1`, with l.12946, "products preserve this
identity"): for odd `n ≠ 1`, `periodize σ₁ ρ 1 𝒵(p^* s, p^* s') = H̃(s) (C E)_N C̃(s')`,
`H̃(s) = periodize σ₁ π 1 H(p^* s)`, `C̃(s') = periodize σ₂ ρ 1 C^{1/2}(p^* s')`, `ρ` the
reduction of the fluctuation indices, at any sections `σ₁`, `σ₂`. WEAKER THAN THE PRINT: nothing;
odd `n`, `M`, `K₁'`, `L`, `M'`, `K₂'` are the odd tori of l.12926. STRONGER: every `K₁ ∣ K₁'`,
`K₂ ∣ K₂'`. -/
theorem periodize_weakenedFluctuation_comp_torusReduce (hn1 : n ≠ 1) (hN₁ : M * K₁ = L * N)
    (hP₁ : M * K₁' = L * P) (hn : Odd n) (hM : Odd M) (hK₁' : Odd K₁') (hK₁ : K₁ ∣ K₁')
    (hN₂ : M' * K₂ = N) (hP₂ : M' * K₂' = P) (hL : Odd L) (hM' : Odd M') (hK₂' : Odd K₂')
    (hK₂ : K₂ ∣ K₂') (h : N ∣ P) (k : ℕ) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (s : (ι → ZMod K₁) → ℂ) (s' : (ι → ZMod K₂) → ℂ)
    (σ₁ : LatticeLink (ι → ZMod (n * (L * N))) ι → LatticeLink (ι → ZMod (n * (L * P))) ι)
    (hσ₁ : ∀ l, (⟨torusReduce ι (mul_dvd_mul_left n (mul_dvd_mul_left L h)) (σ₁ l).site,
      (σ₁ l).dir⟩ : LatticeLink (ι → ZMod (n * (L * N))) ι) = l)
    (σ₂ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → (ι → ZMod P) × κ ⊕ NoncentralFace ι L P)
    (hσ₂ : ∀ Υ, sliceIndexReduce κ hL h (σ₂ Υ) = Υ) :
    periodize σ₁ (sliceIndexReduce κ hL h) 1
        (weakenedFluctuation n L M K₁' M' K₂' k b (fun x ↦ s (torusReduce ι hK₁ x))
          (fun x ↦ s' (torusReduce ι hK₂ x))) =
      periodize σ₁ (fun t : LatticeLink (ι → ZMod (L * P)) ι ↦
          (⟨torusReduce ι (mul_dvd_mul_left L h) t.site, t.dir⟩ :
            LatticeLink (ι → ZMod (L * N)) ι)) 1
          (weakenedLineMinimizer n M K₁' (fun x ↦ s (torusReduce ι hK₁ x))) *
        (sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *
        periodize σ₂ (sliceIndexReduce κ hL h) 1
          (weakenedSliceCovarianceRoot L M' K₂' k b (fun x ↦ s' (torusReduce ι hK₂ x))) := by
  refine periodize_eq_of_mulVec_comp σ₁
    (fun l : LatticeLink (ι → ZMod (n * (L * P))) ι ↦
      (⟨torusReduce ι (mul_dvd_mul_left n (mul_dvd_mul_left L h)) l.site, l.dir⟩ :
        LatticeLink (ι → ZMod (n * (L * N))) ι)) hσ₁ (sliceIndexReduce κ hL h) fun ζ ↦ ?_
  exact weakenedFluctuation_mulVec_comp_sliceIndexReduce hn1 hN₁ hP₁ hn hM hK₁' hK₁ hN₂ hP₂ hL
    hM' hK₂' hK₂ h k b s s' σ₁ hσ₁ σ₂ hσ₂ ζ

/-- **The projected level-zero weakened fluctuation field is the composite of the projected
factors** (QED3.tex 31a47c5 l.12961–12967 at `O = 𝒵(s, s')`, `χ = 1`, with l.12946): at the side
`n = 1`, `periodize σ₁ ρ 1 𝒵(p^* s, p^* s') = H̃_0(s) (C E)_N C̃(s')`,
`H̃_0(s) = periodize σ₁ π 1 (H_0(p^* s) H_1)`. WEAKER THAN THE PRINT: nothing; odd `M`, `L`, `M'`,
`K₂'` are the odd tori of l.12926. STRONGER: every `K₁ ∣ K₁'`, `K₂ ∣ K₂'`. -/
theorem periodize_weakenedFluctuation_comp_torusReduce_of_eq_one (hn1 : n = 1)
    (hN₁ : M * K₁ = L * N) (hP₁ : M * K₁' = L * P) (hM : Odd M) (hK₁ : K₁ ∣ K₁')
    (hN₂ : M' * K₂ = N) (hP₂ : M' * K₂' = P) (hL : Odd L) (hM' : Odd M') (hK₂' : Odd K₂')
    (hK₂ : K₂ ∣ K₂') (h : N ∣ P) (k : ℕ) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (s : (ι → ZMod K₁) → ℂ) (s' : (ι → ZMod K₂) → ℂ)
    (σ₁ : LatticeLink (ι → ZMod (n * (L * N))) ι → LatticeLink (ι → ZMod (n * (L * P))) ι)
    (hσ₁ : ∀ l, (⟨torusReduce ι (mul_dvd_mul_left n (mul_dvd_mul_left L h)) (σ₁ l).site,
      (σ₁ l).dir⟩ : LatticeLink (ι → ZMod (n * (L * N))) ι) = l)
    (σ₂ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → (ι → ZMod P) × κ ⊕ NoncentralFace ι L P)
    (hσ₂ : ∀ Υ, sliceIndexReduce κ hL h (σ₂ Υ) = Υ) :
    periodize σ₁ (sliceIndexReduce κ hL h) 1
        (weakenedFluctuation n L M K₁' M' K₂' k b (fun x ↦ s (torusReduce ι hK₁ x))
          (fun x ↦ s' (torusReduce ι hK₂ x))) =
      periodize σ₁ (fun t : LatticeLink (ι → ZMod (L * P)) ι ↦
          (⟨torusReduce ι (mul_dvd_mul_left L h) t.site, t.dir⟩ :
            LatticeLink (ι → ZMod (L * N)) ι)) 1
          (weakenedDiagonal (N := n * (L * P)) (n * M) K₁' (fun x ↦ s (torusReduce ι hK₁ x)) *
            (LinearMap.toMatrix' (lineLandauMinimizer n (L * P) 1) :
              Matrix (LatticeLink (ι → ZMod (n * (L * P))) ι) (LatticeLink (ι → ZMod (L * P)) ι)
                ℝ).map ((↑) : ℝ → ℂ) :
            Matrix (LatticeLink (ι → ZMod (n * (L * P))) ι) (LatticeLink (ι → ZMod (L * P)) ι)
              ℂ) *
        (sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *
        periodize σ₂ (sliceIndexReduce κ hL h) 1
          (weakenedSliceCovarianceRoot L M' K₂' k b (fun x ↦ s' (torusReduce ι hK₂ x))) := by
  refine periodize_eq_of_mulVec_comp σ₁
    (fun l : LatticeLink (ι → ZMod (n * (L * P))) ι ↦
      (⟨torusReduce ι (mul_dvd_mul_left n (mul_dvd_mul_left L h)) l.site, l.dir⟩ :
        LatticeLink (ι → ZMod (n * (L * N))) ι)) hσ₁ (sliceIndexReduce κ hL h) fun ζ ↦ ?_
  exact weakenedFluctuation_mulVec_comp_sliceIndexReduce_of_eq_one hn1 hN₁ hP₁ hM hK₁ hN₂ hP₂ hL
    hM' hK₂' hK₂ h k b s s' σ₁ hσ₁ σ₂ hσ₂ ζ

/-- **REDUCTION (premises first: the lifted row of the cover's field is the same at the
parameters `s₀, s₀'` and at `s₁, s₁'`, `hrow` — for `n ≠ 1` the conclusion of
`weakenedFluctuation_apply_congr_of_params` at the cover; the nonzero columns of that row at
`s₁, s₁'` lie in `S`, `hS`; the reduction `ρ` of the fluctuation indices is injective on `S`,
`hinj`). A supported row of the projected field is the covering row** (QED3.tex 31a47c5
prop:rgcov-supported-rows l.13118–13120, "At corresponding connections it is the same covering
row", by l.13149–13155: the two parameter families agree in the row's component, "so their top
rows coincide", and "separation leaves only the original column, with sign one"): for `Υ ∈ S`,
`periodize σ₁ ρ 1 𝒵(s₀, s₀') (l, ρ Υ) = 𝒵(s₁, s₁')(σ₁ l, Υ)`. WEAKER THAN THE PRINT: the three
premises are the geometric content of the lemma and are not derived here (at `s₀ = p^* s` and
`s₁` the single-copy parameters of an admissible `Ỹ` they are the print's claims). -/
theorem periodize_weakenedFluctuation_apply_eq_of_supported (hL : Odd L) (h : N ∣ P) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) {s₀ s₁ : (ι → ZMod K₁') → ℂ}
    {s₀' s₁' : (ι → ZMod K₂') → ℂ}
    (σ₁ : LatticeLink (ι → ZMod (n * (L * N))) ι → LatticeLink (ι → ZMod (n * (L * P))) ι)
    (l : LatticeLink (ι → ZMod (n * (L * N))) ι)
    (hrow : ∀ Υ, weakenedFluctuation n L M K₁' M' K₂' k b s₀ s₀' (σ₁ l) Υ =
      weakenedFluctuation n L M K₁' M' K₂' k b s₁ s₁' (σ₁ l) Υ)
    {S : Set ((ι → ZMod P) × κ ⊕ NoncentralFace ι L P)}
    (hS : ∀ Υ, weakenedFluctuation n L M K₁' M' K₂' k b s₁ s₁' (σ₁ l) Υ ≠ 0 → Υ ∈ S)
    (hinj : Set.InjOn (sliceIndexReduce κ hL h) S)
    {Υ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P} (hΥ : Υ ∈ S) :
    periodize σ₁ (sliceIndexReduce κ hL h) 1 (weakenedFluctuation n L M K₁' M' K₂' k b s₀ s₀') l
        (sliceIndexReduce κ hL h Υ) =
      weakenedFluctuation n L M K₁' M' K₂' k b s₁ s₁' (σ₁ l) Υ := by
  rw [periodize_apply_eq_of_injOn σ₁ (sliceIndexReduce κ hL h) 1 hrow hS hinj hΥ, Pi.one_apply,
    one_mul]

/-- **REDUCTION (premises first: `hrow`, `hS`, `hinj` of
`periodize_weakenedFluctuation_apply_eq_of_supported` at the pulled-back parameters
`s₀ = p^* s`, `s₀' = p^* s'`). A supported row of the composite of the projected factors is the
covering row** (QED3.tex 31a47c5 l.13118–13120 with l.12961–12967): for odd `n ≠ 1` and `Υ ∈ S`,
`(H̃(s) (C E)_N C̃(s')) (l, ρ Υ) = 𝒵(s₁, s₁')(σ₁ l, Υ)`. WEAKER THAN THE PRINT: the three premises
are the geometric content of prop:rgcov-supported-rows and are not derived here. -/
theorem periodize_weakenedLineMinimizer_mul_apply_eq_of_supported (hn1 : n ≠ 1)
    (hN₁ : M * K₁ = L * N) (hP₁ : M * K₁' = L * P) (hn : Odd n) (hM : Odd M) (hK₁' : Odd K₁')
    (hK₁ : K₁ ∣ K₁') (hN₂ : M' * K₂ = N) (hP₂ : M' * K₂' = P) (hL : Odd L) (hM' : Odd M')
    (hK₂' : Odd K₂') (hK₂ : K₂ ∣ K₂') (h : N ∣ P) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (s : (ι → ZMod K₁) → ℂ)
    (s' : (ι → ZMod K₂) → ℂ) {s₁ : (ι → ZMod K₁') → ℂ} {s₁' : (ι → ZMod K₂') → ℂ}
    (σ₁ : LatticeLink (ι → ZMod (n * (L * N))) ι → LatticeLink (ι → ZMod (n * (L * P))) ι)
    (hσ₁ : ∀ l, (⟨torusReduce ι (mul_dvd_mul_left n (mul_dvd_mul_left L h)) (σ₁ l).site,
      (σ₁ l).dir⟩ : LatticeLink (ι → ZMod (n * (L * N))) ι) = l)
    (σ₂ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → (ι → ZMod P) × κ ⊕ NoncentralFace ι L P)
    (hσ₂ : ∀ Υ, sliceIndexReduce κ hL h (σ₂ Υ) = Υ) (l : LatticeLink (ι → ZMod (n * (L * N))) ι)
    (hrow : ∀ Υ, weakenedFluctuation n L M K₁' M' K₂' k b (fun x ↦ s (torusReduce ι hK₁ x))
        (fun x ↦ s' (torusReduce ι hK₂ x)) (σ₁ l) Υ =
      weakenedFluctuation n L M K₁' M' K₂' k b s₁ s₁' (σ₁ l) Υ)
    {S : Set ((ι → ZMod P) × κ ⊕ NoncentralFace ι L P)}
    (hS : ∀ Υ, weakenedFluctuation n L M K₁' M' K₂' k b s₁ s₁' (σ₁ l) Υ ≠ 0 → Υ ∈ S)
    (hinj : Set.InjOn (sliceIndexReduce κ hL h) S)
    {Υ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P} (hΥ : Υ ∈ S) :
    (periodize σ₁ (fun t : LatticeLink (ι → ZMod (L * P)) ι ↦
          (⟨torusReduce ι (mul_dvd_mul_left L h) t.site, t.dir⟩ :
            LatticeLink (ι → ZMod (L * N)) ι)) 1
          (weakenedLineMinimizer n M K₁' (fun x ↦ s (torusReduce ι hK₁ x))) *
        (sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *
        periodize σ₂ (sliceIndexReduce κ hL h) 1
          (weakenedSliceCovarianceRoot L M' K₂' k b (fun x ↦ s' (torusReduce ι hK₂ x)))) l
        (sliceIndexReduce κ hL h Υ) =
      weakenedFluctuation n L M K₁' M' K₂' k b s₁ s₁' (σ₁ l) Υ := by
  rw [← periodize_weakenedFluctuation_comp_torusReduce hn1 hN₁ hP₁ hn hM hK₁' hK₁ hN₂ hP₂ hL hM'
    hK₂' hK₂ h k b s s' σ₁ hσ₁ σ₂ hσ₂]
  exact periodize_weakenedFluctuation_apply_eq_of_supported hL h k b σ₁ l hrow hS hinj hΥ

omit [DecidableEq κ] in
/-- **Witness: the hypotheses of the projected composite hold jointly at a cover of degree
three** (QED3.tex 31a47c5 l.12961–12967): `ι = Fin 2`, side `n = 3`, blocks of side `L = 3`,
`M = M' = 3`, the smaller torus `N = 3` with `K₁ = 3`, `K₂ = 1`, the cover `P = 9` with
`K₁' = 9`, `K₂' = 3`, every level `k` and every basis `b` of `ker τ_0`: there are sections `σ₁`,
`σ₂` at which the projected field is the composite of the projected factors at every pair of
parameters. It does NOT show: the premises `hrow`, `hS`, `hinj` of the supported-row reductions
at any datum (the geometric content of prop:rgcov-supported-rows), that the projected kernels at
`s ≠ 1` equal, or differ from, the smaller torus's own families, or any value of an entry. -/
theorem exists_sections_periodize_weakenedFluctuation_cover_witness [DecidableEq κ] (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 2) 3)) :
    ∃ σ₁ : LatticeLink (Fin 2 → ZMod (3 * (3 * 3))) (Fin 2) →
        LatticeLink (Fin 2 → ZMod (3 * (3 * 9))) (Fin 2),
    ∃ σ₂ : (Fin 2 → ZMod 3) × κ ⊕ NoncentralFace (Fin 2) 3 3 →
        (Fin 2 → ZMod 9) × κ ⊕ NoncentralFace (Fin 2) 3 9,
      ∀ (s : (Fin 2 → ZMod 3) → ℂ) (s' : (Fin 2 → ZMod 1) → ℂ),
        periodize σ₁ (sliceIndexReduce κ (⟨1, rfl⟩ : Odd 3) (⟨3, rfl⟩ : (3 : ℕ) ∣ 9)) 1
            (weakenedFluctuation 3 3 3 9 3 3 k b
              (fun x ↦ s (torusReduce (Fin 2) (⟨3, rfl⟩ : (3 : ℕ) ∣ 9) x))
              (fun x ↦ s' (torusReduce (Fin 2) (one_dvd 3) x))) =
          periodize σ₁ (fun t : LatticeLink (Fin 2 → ZMod (3 * 9)) (Fin 2) ↦
              (⟨torusReduce (Fin 2) (mul_dvd_mul_left 3 (⟨3, rfl⟩ : (3 : ℕ) ∣ 9)) t.site,
                t.dir⟩ : LatticeLink (Fin 2 → ZMod (3 * 3)) (Fin 2))) 1
              (weakenedLineMinimizer 3 3 9
                (fun x ↦ s (torusReduce (Fin 2) (⟨3, rfl⟩ : (3 : ℕ) ∣ 9) x))) *
            (sliceCoordinate (Fin 2) 3 3 * sliceBasis 3 b).map ((↑) : ℝ → ℂ) *
            periodize σ₂ (sliceIndexReduce κ (⟨1, rfl⟩ : Odd 3) (⟨3, rfl⟩ : (3 : ℕ) ∣ 9)) 1
              (weakenedSliceCovarianceRoot 3 3 3 k b
                (fun x ↦ s' (torusReduce (Fin 2) (one_dvd 3) x))) := by
  have hd : (3 : ℕ) ∣ 9 := ⟨3, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (Fin 2 → ZMod (3 * (3 * 3))) → (Fin 2 → ZMod (3 * (3 * 9))),
      ∀ x, torusReduce (Fin 2) (mul_dvd_mul_left 3 (mul_dvd_mul_left 3 hd)) (g x) = x :=
    ⟨Function.surjInv (torusReduce_surjective (mul_dvd_mul_left 3 (mul_dvd_mul_left 3 hd))),
      Function.surjInv_eq _⟩
  have hs₂ := sliceIndexReduce_surjective (ι := Fin 2) (κ := κ) (⟨1, rfl⟩ : Odd 3) hd
  exact ⟨fun l ↦ ⟨g l.site, l.dir⟩, Function.surjInv hs₂, fun s s' ↦
    periodize_weakenedFluctuation_comp_torusReduce (L := 3) (N := 3) (P := 9) (n := 3) (M := 3)
      (K₁ := 3) (K₁' := 9) (M' := 3) (K₂ := 1) (K₂' := 3) (by decide) rfl rfl ⟨1, rfl⟩
      ⟨1, rfl⟩ ⟨4, rfl⟩ hd rfl rfl ⟨1, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩ (one_dvd 3) hd k b s s'
      (fun l ↦ ⟨g l.site, l.dir⟩) (fun l ↦ LatticeLink.ext (hg l.site) rfl)
      (Function.surjInv hs₂) (Function.surjInv_eq hs₂)⟩

end LatticeGauge.Abelian
