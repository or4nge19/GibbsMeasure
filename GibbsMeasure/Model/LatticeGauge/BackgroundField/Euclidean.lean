/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Hypercubic

/-!
# Lattice Euclidean covariance of the vacuum polarisation tensor

T. Bałaban, *Renormalization group approach to lattice gauge field theories I*, CMP 109 (1987),
(1.21), second line: `Π(r b + s, r b′ + s) = Π(b, b′)`, with the orientation signs, for the
symmetries of the coarse lattice.

**The lattice symmetries.** The maps `x ↦ r x + s` of the coarse torus `(ℤ/N)^ι`, `r` a signed
permutation of the axes and `s` a translation, are the affine signed permutations
`g : AffineSignedPerm ι` (`g • x = s + r x`, `r = g.right`, `s` the translation part). They act on
the coarse links by `linkMap`; the image of a link under `g` is the translate by `s` of its image
under `r` (`linkMap_affineSignedPerm`).

**Theorem** (`IsBackgroundFieldChart.polarization_affineSignedPerm`). Let `E` be a functional of
the fine field, analytic at `0`, invariant near `0` under the fine translation by `L s`, and on the
Hermitian fields near `0` invariant under `r` (odd `L`, or `r` a permutation; `r` acting about the
centre of the block `0`) and under the gauge transformations equal to `1` at the block centres.
Then the polarisation tensor of `b ↦ E (Z b)`, `Z` the background field of a chart, satisfies
`Π(g c, ± a; g c′, ± a′) = Π(c, a; c′, a′)`, `-` on a link whose direction `r` reverses. These are
the hypotheses of `IsBackgroundFieldChart.polarization_shift` for `s` and of
`IsBackgroundFieldChart.polarization_latticeIsometry` for `r`, and the proof composes the two.

**The colour form** (`IsBackgroundFieldChart.coeff_signedPerm_of_polarization_eq_mul_trace`). For
`G ⊆ U(n)`, `IsBackgroundFieldChart.exists_polarization_eq_mul_trace_sub` gives
`Π(x, μ, a; x′, ν, b) = π_{μν}(x - x′) tr (a b)` on traceless `b`. For `n ≥ 2` every such `π` is
hypercubic covariant: with `σ = r.right` and the signs `s_μ = r.left (σ μ)`,
`π_{σμ σν}(r y - ε_μ e_{σμ} + ε_ν e_{σν}) = s_μ s_ν π_{μν}(y)`, `ε_μ = 1` if `s_μ = -1` and `0`
otherwise. The shifts appear because a link of reversed direction is carried by the link ending at
the image of its base point; `π` depends only on the differences, so the translations add nothing.
The hypothesis `n ≥ 2` supplies the traceless colour `b = E_{ii} - E_{jj}` with `tr (b b) = 2`,
which determines `π` from `Π`; for `n = 1` the only traceless colour is `0`.
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

variable {ι : Type*}

/-! ### The links under a lattice symmetry -/

section Link

variable [DecidableEq ι] {R : Type*} [Ring R]

/-- **The image of a link under `x ↦ r x + s` is the translate by `s` of its image under `r`.** -/
theorem linkMap_affineSignedPerm (g : AffineSignedPerm ι) (c : LatticeLink (ι → R) ι) :
    linkMap (fun i ↦ (Pi.single i 1 : ι → R)) (MulAction.toPerm g) g.right.right
        (fun i ↦ g.right.left (g.right.right i)) c =
      ⟨(linkMap (fun i ↦ (Pi.single i 1 : ι → R))
          (MulAction.toPerm (SemidirectProduct.inr g.right : AffineSignedPerm ι)) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c).site +
          fun i ↦ (AffineSignedPerm.translationPart g i : R),
        (linkMap (fun i ↦ (Pi.single i 1 : ι → R))
          (MulAction.toPerm (SemidirectProduct.inr g.right : AffineSignedPerm ι)) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c).dir⟩ := by
  simp only [linkMap_apply, edgeLink, MulAction.toPerm_apply, AffineSignedPerm.inr_smul]
  simp only [AffineSignedPerm.smul_def]
  split_ifs <;> congr 1
  · exact add_comm _ _
  · exact (add_sub_assoc _ _ _).trans (add_comm _ _)

/-- **The image of a link under a signed permutation `r`**: the link at the image of its base
point along the image direction, moved back one step along that direction when `r` reverses it. -/
theorem linkMap_inr (r : SignedPerm ι) (c : LatticeLink (ι → R) ι) :
    linkMap (fun i ↦ (Pi.single i 1 : ι → R))
        (MulAction.toPerm (SemidirectProduct.inr r : AffineSignedPerm ι)) r.right
        (fun i ↦ r.left (r.right i)) c =
      ⟨r • c.site - if r.left (r.right c.dir) = 1 then 0 else Pi.single (r.right c.dir) 1,
        r.right c.dir⟩ := by
  simp only [linkMap_apply, edgeLink, MulAction.toPerm_apply, AffineSignedPerm.inr_smul]
  split_ifs <;> simp

end Link

/-! ### The polarisation tensor under the lattice symmetries -/

section Polarization

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}
  {A : Type*} [CStarAlgebra A] {τ : A →L[ℂ] ℂ}
  {ψ : (LatticeLink (ι → ZMod N) ι → A) →
    axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}

open scoped ComplexOrder in
/-- **The vacuum polarisation tensor is covariant under the lattice symmetries `x ↦ r x + s`**
(T. Bałaban, CMP 109 (1987), (1.21), second line). Let `g` be an affine signed permutation of the
coarse torus, `r = g.right` (odd `L`, or `r` a permutation of the axes) and `s` its translation
part. Let `E` be a functional of the fine field, analytic at `0`, invariant near `0` under the
fine translation by `L s`, and on the Hermitian fields near `0` invariant under `r` (about the
centre of the block `0`, `-Z` on the reversed links) and under the gauge transformations equal to
`1` at the block centres. Then the polarisation tensor of `b ↦ E (Z b)` satisfies
`Π(g c, ± a; g c′, ± a′) = Π(c, a; c′, a′)`, the sign `-` on a link whose direction `r` reverses
(`g c` the link carrying the image of the coarse link `c`). -/
theorem IsBackgroundFieldChart.polarization_affineSignedPerm [FiniteDimensional ℂ A]
    (hψ : IsBackgroundFieldChart A L N o τ ψ) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hpos : ∀ a : A, 0 ≤ τ (a * star a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) (g : AffineSignedPerm ι)
    (hr : Odd L ∨ ∀ i, g.right.left i = 1) {E : (LatticeLink (ι → ZMod (L * N)) ι → A) → ℂ}
    (hE : AnalyticAt ℂ E 0)
    (hEs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      E (fieldShift (fineShift L N fun i ↦ (AffineSignedPerm.translationPart g i : ZMod N)) Z) =
        E Z)
    (hEr : ∀ᶠ Z in 𝓝 0, fieldStar Z = Z →
      E (latticeIsometryCLM (ZMod (L * N)) A (blockSignedPerm L g.right) Z) = E Z)
    (hEg : ∀ᶠ p in 𝓝 ((0, 0) : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
        (LatticeLink (ι → ZMod (L * N)) ι → A)),
      ∀ (h₁ : fieldStar p.1 = p.1) (h₂ : fieldStar p.2 = p.2) (u : (ι → ZMod (L * N)) → unitary A),
        (∀ z, u (torusBlockCenter L N z) = 1) →
        unitaryField p.2 h₂ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (unitaryField p.1 h₁) → E p.2 = E p.1)
    (c c' : LatticeLink (ι → ZMod N) ι) (a a' : A) :
    polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A))
        (linkMap (fun i ↦ (Pi.single i 1 : ι → ZMod N)) (MulAction.toPerm g) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c)
        (if g.right.left (g.right.right c.dir) = 1 then a else -a)
        (linkMap (fun i ↦ (Pi.single i 1 : ι → ZMod N)) (MulAction.toPerm g) g.right.right
          (fun i ↦ g.right.left (g.right.right i)) c')
        (if g.right.left (g.right.right c'.dir) = 1 then a' else -a') =
      polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) c a c' a' := by
  rw [linkMap_affineSignedPerm, linkMap_affineSignedPerm]
  refine Eq.trans ?_
    (hψ.polarization_latticeIsometry ho ho' hτ hpos hfaith g.right hr hE hEr hEg c c' a a')
  refine ((hψ.polarization_shift hE _ hEs _ _ _ _).symm.trans ?_)
  simp only [add_sub_cancel_right]

end Polarization

/-! ### The colour form -/

section Colour

open scoped Matrix.Norms.L2Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ}
  [NeZero L] [NeZero N] {o : List ι} {τ : Matrix n n ℂ →L[ℂ] ℂ}
  {ψ : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) →
    axialFields (Matrix n n ℂ) L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)}

/-- **The coefficient of the vacuum polarisation tensor is hypercubic covariant** (CMP 109 (1.21),
second line, in the colour form). For `G ⊆ U(n)`, `n ≥ 2`, let `π_{μν}(x)` represent the
polarisation tensor of `b ↦ E (Z b)` on traceless colours,
`Π(x, μ, a; x′, ν, b) = π_{μν}(x - x′) tr (a b)` (such `π` exist by
`IsBackgroundFieldChart.exists_polarization_eq_mul_trace_sub`). If `E` satisfies the hypotheses of
`IsBackgroundFieldChart.polarization_latticeIsometry` for the signed permutation `r`, then with
`σ = r.right` and the signs `s_μ = r.left (σ μ)`,
`π_{σμ σν}(r y - ε_μ e_{σμ} + ε_ν e_{σν}) = s_μ s_ν π_{μν}(y)`, `ε_μ = 1` if `s_μ = -1` and `0`
otherwise. -/
theorem IsBackgroundFieldChart.coeff_signedPerm_of_polarization_eq_mul_trace
    (hψ : IsBackgroundFieldChart (Matrix n n ℂ) L N o τ ψ) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hpos : ∀ a : Matrix n n ℂ, 0 ≤ τ (a * star a))
    (hfaith : ∀ a : Matrix n n ℂ, τ (a * star a) = 0 → a = 0) (hn : 1 < Fintype.card n)
    (r : SignedPerm ι) (hr : Odd L ∨ ∀ i, r.left i = 1)
    {E : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) → ℂ} (hE : AnalyticAt ℂ E 0)
    (hEr : ∀ᶠ Z in 𝓝 0, fieldStar Z = Z →
      E (latticeIsometryCLM (ZMod (L * N)) (Matrix n n ℂ) (blockSignedPerm L r) Z) = E Z)
    (hEg : ∀ᶠ p in 𝓝 ((0, 0) : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ×
        (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)),
      ∀ (h₁ : fieldStar p.1 = p.1) (h₂ : fieldStar p.2 = p.2)
        (u : (ι → ZMod (L * N)) → unitary (Matrix n n ℂ)),
        (∀ z, u (torusBlockCenter L N z) = 1) →
        unitaryField p.2 h₂ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (unitaryField p.1 h₁) → E p.2 = E p.1)
    {π : (ι → ZMod N) → ι → ι → ℂ}
    (hπ : ∀ (x x' : ι → ZMod N) (μ ν : ι) (a b : Matrix n n ℂ), b.trace = 0 →
      polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
        ⟨x, μ⟩ a ⟨x', ν⟩ b = π (x - x') μ ν * (a * b).trace)
    (y : ι → ZMod N) (μ ν : ι) :
    π (r • y - (if r.left (r.right μ) = 1 then 0 else Pi.single (r.right μ) 1) +
        (if r.left (r.right ν) = 1 then 0 else Pi.single (r.right ν) 1)) (r.right μ) (r.right ν) =
      (((r.left (r.right μ) * r.left (r.right ν) : ℤˣ) : ℤ) : ℂ) * π y μ ν := by
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card hn
  set b : Matrix n n ℂ := Matrix.single i i 1 - Matrix.single j j 1 with hb
  have hb0 : b.trace = 0 := by simp [hb, Matrix.trace_sub]
  have hbb : (b * b).trace = 2 := by
    simp only [hb, sub_mul, mul_sub, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      Matrix.trace_sub, Matrix.trace_single_eq_same, Matrix.trace_zero]
    norm_num
  have hsmul (t : ℤˣ) : (if t = 1 then b else -b) = ((t : ℤ) : ℂ) • b := by
    rcases Int.units_eq_one_or t with rfl | rfl <;> simp
  have htr : ((((r.left (r.right ν) : ℤˣ) : ℤ) : ℂ) • b).trace = 0 := by
    rw [Matrix.trace_smul, hb0, smul_zero]
  have key := hψ.polarization_latticeIsometry ho ho' hτ hpos hfaith r hr hE hEr hEg ⟨y, μ⟩ ⟨0, ν⟩
    b b
  simp only [linkMap_inr, smul_zero, zero_sub, hsmul] at key
  rw [hπ _ _ _ _ _ _ hb0, hπ _ _ _ _ _ _ htr, smul_mul_smul_comm, Matrix.trace_smul, hbb,
    smul_eq_mul, sub_neg_eq_add, sub_zero] at key
  have hu : (((r.left (r.right μ) : ℤˣ) : ℤ) : ℂ) * ((r.left (r.right ν) : ℤˣ) : ℤ) *
      ((((r.left (r.right μ) : ℤˣ) : ℤ) : ℂ) * ((r.left (r.right ν) : ℤˣ) : ℤ)) = 1 := by
    have h := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℂ))
      (Int.units_mul_self (r.left (r.right μ) * r.left (r.right ν)))
    simpa only [Units.val_mul, Int.cast_mul, Units.val_one, Int.cast_one] using h
  push_cast
  linear_combination ((((r.left (r.right μ) : ℤˣ) : ℤ) : ℂ) * ((r.left (r.right ν) : ℤˣ) : ℤ) / 2) *
    key - π (r • y - (if r.left (r.right μ) = 1 then 0 else Pi.single (r.right μ) 1) +
      (if r.left (r.right ν) = 1 then 0 else Pi.single (r.right ν) 1)) (r.right μ) (r.right ν) * hu

end Colour

end LatticeGauge
