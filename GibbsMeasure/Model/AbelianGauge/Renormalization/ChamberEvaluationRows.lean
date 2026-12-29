/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LocalSubstitution
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DensityIdentity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityLocality
public import GibbsMeasure.Model.AbelianGauge.SplitGram

/-!
# The evaluated rows of the local substitution

QED3.tex 31a47c5 l.10918–10928 ("If an evaluation has `χ = δ_{α,B} ψ` and the barred relation on
these boundary pairs, then eq:rg-reconstruction-local-identity turns
eq:rg-step-local-substitution into `T_k(B) ψ` and `T̄_k(B) ψ̄`. If in addition `ψ = H_k(B) Φ` and
`ψ̄ = H̄_k(B) Φ̄`, the left-inverse identity gives `Φ` and `Φ̄` over `Y`"), in matrix form, for any
rows and any evaluation of the old legs. This is the row identity behind route step B2's
`ev_1 sub_{Y,B} = ev_f` (l.12789–12794).

* `AbelianGauge.sum_holderPair_lastBond_eq`: the boundary pairs `(x, x^{(3)})` of the substitution
  rows (`substitutionRows`) are indexed by the chamber sites, when each is a Hölder pair.
* `AbelianGauge.fromCols_zero_evalMatrix_mul_transpose_substitutionRows_apply_inl`: the
  evaluation `R = fromCols 0 (evalMatrix H δ)` of the old legs (ordinary legs `H`, pair legs
  `δ H`) of the substituted unit generator `a` is the row `a` of `(T₁ + T₂ Hol) H`, when the rows
  of `δ` at the boundary pairs are those of `Hol` (the print's `χ = δ_{α,B} ψ`).
* `AbelianGauge.pairMap_localSubstitutionMap_eq_of_mul_eq_one`: if moreover the rows recover the
  field maps, `(T₁ + T₂ Hol) H = 1` and its barred form, then on the span of the unit generators of
  `U` and the old legs, `R (sub v) = U v + R v` with the unit readings `U = fromCols 1 0`.
* `AbelianGauge.pairMap_add_pairMap_apply`: pair substitutions add.

## References

* QED3.tex 31a47c5: l.9064–9086 (the two rows and the local identity), l.10888–10928 (the local
  substitution), l.12789–12794.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra AffineSignedPerm

namespace AbelianGauge

open Extraction

/-- **Pair substitutions add**: `pairMap P Q v + pairMap P' Q' v = pairMap (P + P') (Q + Q') v`. -/
theorem pairMap_add_pairMap_apply {κ κ' : Type*} [Fintype κ] (P Q P' Q' : Matrix κ' κ ℂ)
    (v : κ ×ₗ Fin 2 → ℂ) : pairMap P Q v + pairMap P' Q' v = pairMap (P + P') (Q + Q') v := by
  ext q
  obtain ⟨⟨k, c⟩, rfl⟩ := toLex.surjective q
  fin_cases c
  · simp [pairMap_apply_toLex_zero, add_mul, Finset.sum_add_distrib]
  · simp [pairMap_apply_toLex_one, add_mul, Finset.sum_add_distrib]

variable {N sc : ℕ} [NeZero N] {s B₁ : Type*} [Fintype s] [DecidableEq s] [Fintype B₁]
  [DecidableEq B₁] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))

omit [DecidableEq s] in
/-- **The boundary pairs of the last bond are indexed by the chamber sites**: if every
`(x, x^{(3)})` is a Hölder pair (`hpair`), a sum over the pair legs `(π, σ)` restricted to the
pairs `π = (x, x^{(3)})` (the pair columns of `substitutionRows`) is the sum over the sites
`(x, σ)`. -/
theorem sum_holderPair_lastBond_eq
    (hpair : ∀ x : ChamberSite N, x ≠ chamberNeighbor p x (Fin.last 3) ∧
      ZMod.torusSupDist x.1 (chamberNeighbor p x (Fin.last 3)).1 ≤ sc)
    (f : ChamberSite N × s → ℂ) (g : HolderPair N sc × s → ℂ) :
    ∑ π : HolderPair N sc × s, g π *
        (if π.1.1.2 = chamberNeighbor p π.1.1.1 (Fin.last 3) then f (π.1.1.1, π.2) else 0) =
      ∑ y : ChamberSite N × s, f y *
        g ((⟨(y.1, chamberNeighbor p y.1 (Fin.last 3)), hpair y.1⟩ : HolderPair N sc), y.2) := by
  let P : ChamberSite N × s ↪ HolderPair N sc × s :=
    ⟨fun y ↦ ((⟨(y.1, chamberNeighbor p y.1 (Fin.last 3)), hpair y.1⟩ : HolderPair N sc), y.2),
      fun y y' h ↦ by
        have h1 := congrArg (fun π : HolderPair N sc × s ↦ π.1.1.1) h
        have h2 := congrArg Prod.snd h
        exact Prod.ext h1 h2⟩
  have hP : (univ.filter fun π : HolderPair N sc × s ↦
      π.1.1.2 = chamberNeighbor p π.1.1.1 (Fin.last 3)) = univ.map P := by
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro h
      exact ⟨(π.1.1.1, π.2), Prod.ext (Subtype.ext (Prod.ext rfl h.symm)) rfl⟩
    · rintro ⟨y, rfl⟩
      rfl
  calc ∑ π : HolderPair N sc × s, g π *
          (if π.1.1.2 = chamberNeighbor p π.1.1.1 (Fin.last 3) then f (π.1.1.1, π.2) else 0)
      = ∑ π ∈ univ.filter (fun π : HolderPair N sc × s ↦
          π.1.1.2 = chamberNeighbor p π.1.1.1 (Fin.last 3)), g π * f (π.1.1.1, π.2) := by
        rw [sum_filter]
        simp only [mul_ite, mul_zero]
    _ = ∑ y : ChamberSite N × s, g (P y) * f ((P y).1.1.1, (P y).2) := by
        rw [hP, sum_map]
    _ = _ := sum_congr rfl fun y _ ↦ mul_comm _ _

omit [DecidableEq s] [DecidableEq B₁] in
/-- **The evaluated substituted unit generator** ([NL1, eq:rg-step-local-substitution] under
evaluation, QED3.tex 31a47c5 l.10918–10928): for the evaluation `R = fromCols 0 (evalMatrix H δ)`
of the old legs (ordinary legs `H`, pair legs `δ H`), the substitution rows `T₁` (ordinary legs)
and `T₂` (boundary pairs `(x, x^{(3)})`) of the unit label `a` evaluate to the row `a` of
`(T₁ + T₂ Hol) H`, when the rows of `δ` at the boundary pairs are the rows of `Hol` (`hδ`: the
print's `χ = δ_{α,B} ψ` on these pairs). -/
theorem fromCols_zero_evalMatrix_mul_transpose_substitutionRows_apply_inl
    (T₁ T₂ : Matrix (B₁ × s) (ChamberSite N × s) ℂ) (H : Matrix (ChamberSite N × s) (B₁ × s) ℂ)
    (δ : Matrix (HolderPair N sc × s) (ChamberSite N × s) ℂ)
    (Hol : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ)
    (hpair : ∀ x : ChamberSite N, x ≠ chamberNeighbor p x (Fin.last 3) ∧
      ZMod.torusSupDist x.1 (chamberNeighbor p x (Fin.last 3)).1 ≤ sc)
    (hδ : ∀ y : ChamberSite N × s,
      δ ((⟨(y.1, chamberNeighbor p y.1 (Fin.last 3)), hpair y.1⟩ : HolderPair N sc), y.2) = Hol y)
    (i a : B₁ × s) :
    (fromCols (0 : Matrix (B₁ × s) (B₁ × s) ℂ) (evalMatrix H δ) *
        (substitutionRows (sc := sc) p T₁ T₂)ᵀ) i (Sum.inl a) = ((T₁ + T₂ * Hol) * H) a i := by
  have hL : (fromCols (0 : Matrix (B₁ × s) (B₁ × s) ℂ) (evalMatrix H δ) *
        (substitutionRows (sc := sc) p T₁ T₂)ᵀ) i (Sum.inl a) =
      ∑ c, H c i * T₁ a c + ∑ π : HolderPair N sc × s, (δ * H) π i *
        (if π.1.1.2 = chamberNeighbor p π.1.1.1 (Fin.last 3) then T₂ a (π.1.1.1, π.2) else 0) := by
    simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_sum_type, fromCols_apply_inl,
      fromCols_apply_inr, Matrix.zero_apply, zero_mul, sum_const_zero, zero_add, substitutionRows,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, evalMatrix_apply_inl, evalMatrix_apply_inr]
  have h2 := sum_holderPair_lastBond_eq p hpair (T₂ a) (fun π ↦ (δ * H) π i)
  beta_reduce at h2
  have hR : ((T₁ + T₂ * Hol) * H) a i = ∑ c, T₁ a c * H c i + ∑ y, T₂ a y * (Hol * H) y i := by
    rw [Matrix.add_mul, Matrix.mul_assoc]
    simp only [Matrix.add_apply, Matrix.mul_apply]
  rw [hL, h2, hR]
  congr 1
  · exact sum_congr rfl fun c _ ↦ mul_comm _ _
  · exact sum_congr rfl fun y _ ↦ by rw [Matrix.mul_apply, Matrix.mul_apply, hδ y]

/-- **The row identity of the evaluated local substitution** (QED3.tex 31a47c5 l.10918–10928 and
l.12789–12794, "on the `Ψ` generators from `T_k(B) H_k(B) = 1` and on the old generators from
their definition"): let the substitution `sub = localSubstitutionMap p U T₁ T₂ T̄₁ T̄₂` replace the
unit labels `U`, and let `R = fromCols 0 (evalMatrix H δ)`, `R̄ = fromCols 0 (evalMatrix H̄ δ̄)`
evaluate the old legs. If the rows of `δ`, `δ̄` at the boundary pairs `(x, x^{(3)})` are those of
`Hol`, `Hol̄` and the rows recover the field maps, `(T₁ + T₂ Hol) H = 1` and
`(T̄₁ + T̄₂ Hol̄) H̄ = 1`, then on the span of generators at `A` (unit labels of `U` and old
legs), `pairMap R R̄ (sub v) = pairMap U U v + pairMap R R̄ v` with the unit readings
`U = fromCols 1 0`. -/
theorem pairMap_localSubstitutionMap_eq_of_mul_eq_one [LinearOrder (FirstLeg N sc s B₁)]
    (U : Finset (B₁ × s))
    (T₁ T₂ T₁b T₂b : Matrix (B₁ × s) (ChamberSite N × s) ℂ)
    (H Hb : Matrix (ChamberSite N × s) (B₁ × s) ℂ)
    (δ δb : Matrix (HolderPair N sc × s) (ChamberSite N × s) ℂ)
    (Hol Holb : Matrix (ChamberSite N × s) (ChamberSite N × s) ℂ)
    (hpair : ∀ x : ChamberSite N, x ≠ chamberNeighbor p x (Fin.last 3) ∧
      ZMod.torusSupDist x.1 (chamberNeighbor p x (Fin.last 3)).1 ≤ sc)
    (hδ : ∀ y : ChamberSite N × s,
      δ ((⟨(y.1, chamberNeighbor p y.1 (Fin.last 3)), hpair y.1⟩ : HolderPair N sc), y.2) = Hol y)
    (hδb : ∀ y : ChamberSite N × s,
      δb ((⟨(y.1, chamberNeighbor p y.1 (Fin.last 3)), hpair y.1⟩ : HolderPair N sc), y.2) =
        Holb y)
    (hTH : (T₁ + T₂ * Hol) * H = 1) (hTHb : (T₁b + T₂b * Holb) * Hb = 1)
    {A : Set (FirstLeg N sc s B₁)} (hA : ∀ a, Sum.inl a ∈ A → a ∈ U)
    {v : FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ} (hv : v ∈ supportSpan ℂ A) :
    pairMap (fromCols (0 : Matrix (B₁ × s) (B₁ × s) ℂ) (evalMatrix H δ))
        (fromCols (0 : Matrix (B₁ × s) (B₁ × s) ℂ) (evalMatrix Hb δb))
        (localSubstitutionMap p U T₁ T₂ T₁b T₂b v) =
      pairMap (fromCols (1 : Matrix (B₁ × s) (B₁ × s) ℂ) 0)
          (fromCols (1 : Matrix (B₁ × s) (B₁ × s) ℂ) 0) v +
        pairMap (fromCols (0 : Matrix (B₁ × s) (B₁ × s) ℂ) (evalMatrix H δ))
          (fromCols (0 : Matrix (B₁ × s) (B₁ × s) ℂ) (evalMatrix Hb δb)) v := by
  let _ : LinearOrder (B₁ × s) := LinearOrder.lift' _ (Fintype.equivFin _).injective
  rw [localSubstitutionMap, ← LinearMap.comp_apply, pairMap_comp_pairMap,
    pairMap_add_pairMap_apply]
  refine pairMap_congr_of_mem_supportSpan (fun j hj i ↦ ?_) (fun j hj i ↦ ?_) hv
  · rw [mul_substRows_apply]
    rcases j with a | l
    · have ha : (Sum.inl a : FirstLeg N sc s B₁) ∈ U.map Function.Embedding.inl :=
        mem_map_of_mem Function.Embedding.inl (hA a hj)
      rw [ite_eq_left ha, fromCols_zero_evalMatrix_mul_transpose_substitutionRows_apply_inl p T₁ T₂
        H δ Hol hpair hδ, hTH, Matrix.add_apply, fromCols_apply_inl, fromCols_apply_inl,
        Matrix.zero_apply, add_zero, Matrix.one_apply, Matrix.one_apply]
      simp only [eq_comm]
    · have hl : (Sum.inr l : FirstLeg N sc s B₁) ∉ U.map Function.Embedding.inl := by simp
      simp only [ite_eq_right hl, Matrix.add_apply, fromCols_apply_inr, Matrix.zero_apply,
        zero_add]
  · rw [mul_substRows_apply]
    rcases j with a | l
    · have ha : (Sum.inl a : FirstLeg N sc s B₁) ∈ U.map Function.Embedding.inl :=
        mem_map_of_mem Function.Embedding.inl (hA a hj)
      rw [ite_eq_left ha, fromCols_zero_evalMatrix_mul_transpose_substitutionRows_apply_inl p T₁b
        T₂b Hb δb Holb hpair hδb, hTHb, Matrix.add_apply, fromCols_apply_inl, fromCols_apply_inl,
        Matrix.zero_apply, add_zero, Matrix.one_apply, Matrix.one_apply]
      simp only [eq_comm]
    · have hl : (Sum.inr l : FirstLeg N sc s B₁) ∉ U.map Function.Embedding.inl := by simp
      simp only [ite_eq_right hl, Matrix.add_apply, fromCols_apply_inr, Matrix.zero_apply,
        zero_add]

end AbelianGauge
