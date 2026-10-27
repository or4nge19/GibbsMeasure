/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BoxLoop

/-!
# The fixed-exterior tree gauge of a box

Research note RS11 `solution.md` Lemma 3.3 (the relative tree gauge of the fixed-exterior box of
the large-field operation). On an integer box of `ℤ^ι`, a **frame family** assigns to every site
`x` a word `tw x` from a root `r` to `x` with its vertices in the box and length at most `R`
(`IsBoxPathFamily`). The frame of a field `U` is the transport along these words
(`pathFrame`), and the gauge transform of `U` by its frame carries, on a link `⟨x, μ⟩` of the box,
the transport around the closed path `tw x`, `⟨x, μ⟩`, `(tw (x + e μ))⁻¹`
(`gaugeTransform_pathFrame_apply`). By the cubical loop estimate
(`norm_pathHolonomy_sub_one_le_of_mem_integerBox`) it is within `(2 R + 1)² δ` of `1` if every
plaquette of the box is within `δ` of `1` (`norm_gaugeTransform_pathFrame_sub_one_le`).

**The relative gauge** (RS11 Lemma 3.3, `exists_fixedExterior_frame`). Let `F` be the fixed
sites, with the words of the sites of `F` inside `F` (`IsFixedCompatible`), and let `V`, `V⁰`
agree on the links with both ends in `F`. Then the frames of `V` and `V⁰` agree on `F`, the
transformation `h = g_{V⁰}⁻¹ g_V` is `1` on `F`, and after the common frame `g_{V⁰}` the fields
`h V` and `V⁰` satisfy `‖(h V)(e) V⁰(e)⁻¹ - 1‖ ≤ (2 R + 1)² (δ + δ₀)` on every link of the box.

**Trees** (`IsBoxTree`: the family is closed under prefixes). The frame gauge is `1` on the steps
of the words (`stepTransport_gaugeTransform_pathFrame_of_isBoxTree`), and a gauge transformation
equal to `1` at the root between two fields that are `1` on these steps is `1` on the box
(`eq_one_of_stepTransport_eq_one`): the representative is unique.

The constant `(2 R + 1)²` is that of the carrier's rearrangement bound; RS11 uses the binomial
`C(2 R + 1, 2)`. Which family of words the physical box uses, with the collar `F` of
CMP 122 (1989) 175, (1.75)–(1.77), is the geometric leaf `BoxLiftAndCollar` of RS11 Definition
3.1; it is not stated here.
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [LinearOrder ι] [CStarAlgebra A]

section Words

omit [LinearOrder ι] in
/-- The prefixes of the reversed path, read from the end of the path, end where the
corresponding prefixes of the path end. -/
theorem pathEnd_take_invRev {X : Type*} [AddCommGroup X] (e : ι → X) (x : X)
    (w : List (ι × Bool)) {j : ℕ} (hj : j ≤ w.length) :
    pathEnd e (pathEnd e x w) ((FreeGroup.invRev w).take j) =
      pathEnd e x (w.take (w.length - j)) := by
  obtain ⟨t, d, ht, hd, htd⟩ : ∃ t d, t = w.take (w.length - j) ∧ d = w.drop (w.length - j) ∧
      t ++ d = w := ⟨_, _, rfl, rfl, List.take_append_drop _ _⟩
  have hdl : d.length = j := by rw [hd]; simp; omega
  have hinv : (FreeGroup.invRev w).take j = FreeGroup.invRev d := by
    rw [← htd, FreeGroup.invRev_append,
      List.take_append_of_le_length (by simp [FreeGroup.invRev_length, hdl]),
      List.take_of_length_le (by simp [FreeGroup.invRev_length, hdl])]
  rw [hinv, ← ht]
  calc pathEnd e (pathEnd e x w) (FreeGroup.invRev d)
      = pathEnd e (pathEnd e (pathEnd e x t) d) (FreeGroup.invRev d) := by
        rw [← htd, pathEnd_append]
    _ = pathEnd e x t := pathEnd_invRev (e := e) _ _

omit [LinearOrder ι] in
/-- **The vertices of a closed loop** `u`, a step `s`, `v⁻¹` from `r`: if `u` ends at `x`, `v` at
`y`, the step goes from `x` to `y`, and the vertices of `u` and `v` lie in `B`, so do the
vertices of the loop. -/
theorem pathEnd_take_loop_mem {X : Type*} [AddCommGroup X] (e : ι → X) {B : Set X} {r x y : X}
    {u v : List (ι × Bool)} {s : ι × Bool} (hu : pathEnd e r u = x) (hv : pathEnd e r v = y)
    (hs : stepTarget e x s = y) (huB : ∀ k ≤ u.length, pathEnd e r (u.take k) ∈ B)
    (hvB : ∀ k ≤ v.length, pathEnd e r (v.take k) ∈ B) :
    ∀ k ≤ (u ++ [s] ++ FreeGroup.invRev v).length,
      pathEnd e r ((u ++ [s] ++ FreeGroup.invRev v).take k) ∈ B := by
  intro k hk
  rcases le_or_gt k u.length with hk1 | hk1
  · rw [List.append_assoc, List.take_append_of_le_length hk1]
    exact huB k hk1
  · have hlen : (u ++ [s]).length = u.length + 1 := by simp
    have hk2 : k - (u.length + 1) ≤ v.length := by
      simp only [List.length_append, List.length_singleton, FreeGroup.invRev_length] at hk
      omega
    rw [List.take_append, List.take_of_length_le (by rw [hlen]; omega), hlen, pathEnd_append,
      pathEnd_append, hu]
    have hstep : pathEnd e x [s] = y := hs
    rw [hstep, ← hv, pathEnd_take_invRev e r v hk2]
    exact hvB _ (Nat.sub_le _ _)

end Words

variable {a b : ι → ℤ}

/-- **A frame family of a box**: from the root `r`, a word `tw x` to every site `x` of the box,
ending at `x`, with its vertices in the box and length at most `R`. -/
structure IsBoxPathFamily (a b r : ι → ℤ) (tw : (ι → ℤ) → List (ι × Bool)) (R : ℕ) : Prop where
  end_eq : ∀ x ∈ integerBox a b, pathEnd (Pi.single · 1) r (tw x) = x
  mem : ∀ x ∈ integerBox a b, ∀ k ≤ (tw x).length,
    pathEnd (Pi.single · 1) r ((tw x).take k) ∈ integerBox a b
  length_le : ∀ x ∈ integerBox a b, (tw x).length ≤ R

/-- **The frame of a field** along a family of words from the root. -/
def pathFrame (r : ι → ℤ) (tw : (ι → ℤ) → List (ι × Bool))
    (U : LatticeLink (ι → ℤ) ι → unitary A) : (ι → ℤ) → unitary A :=
  fun x ↦ pathHolonomy (Pi.single · 1) U r (tw x)

variable {r : ι → ℤ} {tw : (ι → ℤ) → List (ι × Bool)} {R : ℕ}

/-- **The frame gauge on a link** of the box is the transport around the closed path made of the
word to its source, the link and the reversed word to its target. -/
theorem gaugeTransform_pathFrame_apply (hT : IsBoxPathFamily a b r tw R)
    (U : LatticeLink (ι → ℤ) ι → unitary A) {l : LatticeLink (ι → ℤ) ι}
    (hl : l.site ∈ integerBox a b) (hl' : l.site + Pi.single l.dir 1 ∈ integerBox a b) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (pathFrame r tw U) U l =
      pathHolonomy (Pi.single · 1) U r
        (tw l.site ++ [(l.dir, true)] ++ FreeGroup.invRev (tw (l.site + Pi.single l.dir 1))) := by
  have h1 := hT.end_eq _ hl
  have h2 := hT.end_eq _ hl'
  have h4 : pathHolonomy (Pi.single · 1) U (l.site + Pi.single l.dir 1)
      (FreeGroup.invRev (tw (l.site + Pi.single l.dir 1))) =
      (pathHolonomy (Pi.single · 1) U r (tw (l.site + Pi.single l.dir 1)))⁻¹ := by
    have h := pathHolonomy_invRev (e := fun μ ↦ Pi.single μ (1 : ℤ)) (U := U) r
      (tw (l.site + Pi.single l.dir 1))
    rwa [h2] at h
  have h3 : pathEnd (Pi.single · 1) l.site [(l.dir, true)] = l.site + Pi.single l.dir 1 := by
    simp [pathEnd, stepTarget]
  rw [pathHolonomy_append, pathHolonomy_append, pathEnd_append, h1, h3, h4]
  simp [pathFrame, gaugeTransform_apply, LatticeLink.target, stepTransport]

/-- **The frame gauge is small on the links of the box** (the loop half of RS11 Lemma 3.3): if
every plaquette with its corners in the box is within `δ` of `1`, every link of the box is within
`(2 R + 1)² δ` of `1` after the frame gauge. -/
theorem norm_gaugeTransform_pathFrame_sub_one_le (hab : a ≤ b) (hT : IsBoxPathFamily a b r tw R)
    {U : LatticeLink (ι → ℤ) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    {l : LatticeLink (ι → ℤ) ι} (hl : l.site ∈ integerBox a b)
    (hl' : l.site + Pi.single l.dir 1 ∈ integerBox a b) :
    ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (pathFrame r tw U) U
        l : unitary A) : A) - 1‖ ≤ ((2 * R + 1 : ℕ) : ℝ) ^ 2 * δ := by
  have h1 := hT.end_eq _ hl
  have h2 := hT.end_eq _ hl'
  have h3 : stepTarget (Pi.single · 1) l.site (l.dir, true) = l.site + Pi.single l.dir 1 := by
    simp [stepTarget]
  have hclosed : pathEnd (Pi.single · 1) r
      (tw l.site ++ [(l.dir, true)] ++ FreeGroup.invRev (tw (l.site + Pi.single l.dir 1))) = r := by
    rw [pathEnd_append, pathEnd_append, h1]
    have h3' : pathEnd (Pi.single · 1) l.site [(l.dir, true)] = l.site + Pi.single l.dir 1 := h3
    rw [h3']
    have h5 := pathEnd_invRev (e := fun μ : ι ↦ (Pi.single μ (1 : ℤ) : ι → ℤ)) r
      (tw (l.site + Pi.single l.dir 1))
    rwa [h2] at h5
  have hlen : (tw l.site ++ [(l.dir, true)] ++
      FreeGroup.invRev (tw (l.site + Pi.single l.dir 1))).length ≤ 2 * R + 1 := by
    have := hT.length_le _ hl
    have := hT.length_le _ hl'
    simp only [List.length_append, List.length_singleton, FreeGroup.invRev_length]
    omega
  have hw := pathEnd_take_loop_mem (fun μ ↦ Pi.single μ (1 : ℤ)) h1 h2 h3 (hT.mem _ hl)
    (hT.mem _ hl')
  rw [gaugeTransform_pathFrame_apply hT U hl hl']
  refine (norm_pathHolonomy_sub_one_le_of_mem_integerBox hab hδ hU hw hclosed).trans ?_
  gcongr

/-! ### The relative gauge -/

/-- **The words of the fixed sites stay fixed**: the vertices of the word of every site of `F`
lie in `F`. -/
def IsFixedCompatible (F : Set (ι → ℤ)) (r : ι → ℤ) (tw : (ι → ℤ) → List (ι × Bool)) : Prop :=
  ∀ x ∈ F, ∀ k ≤ (tw x).length, pathEnd (Pi.single · 1) r ((tw x).take k) ∈ F

/-- Two fields equal on the links with both ends in `F` have the same transport along a path whose
vertices lie in `F`. -/
theorem pathHolonomy_congr_of_mem {F : Set (ι → ℤ)} {V V' : LatticeLink (ι → ℤ) ι → unitary A}
    (hVV : ∀ l : LatticeLink (ι → ℤ) ι, l.site ∈ F → l.site + Pi.single l.dir 1 ∈ F → V l = V' l)
    {x : ι → ℤ} {w : List (ι × Bool)}
    (hw : ∀ k ≤ w.length, pathEnd (Pi.single · 1) x (w.take k) ∈ F) :
    pathHolonomy (Pi.single · 1) V x w = pathHolonomy (Pi.single · 1) V' x w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    have h0 : x ∈ F := by simpa using hw 0 (Nat.zero_le _)
    have h1 : stepTarget (Pi.single · 1) x s ∈ F := by
      simpa [pathEnd_cons] using hw 1 (by simp)
    rw [pathHolonomy_cons, pathHolonomy_cons, ih fun k hk ↦ by
      simpa [pathEnd_cons] using hw (k + 1) (by simpa using hk)]
    congr 1
    obtain ⟨μ, _ | _⟩ := s
    · simp only [stepTarget, Bool.false_eq_true, ↓reduceIte] at h1
      simp only [stepTransport, Bool.false_eq_true, ↓reduceIte]
      rw [hVV _ h1 (by simpa using h0)]
    · simp only [stepTarget, ↓reduceIte] at h1
      simp only [stepTransport, ↓reduceIte]
      rw [hVV _ h0 h1]

/-- **The relative gauge** (RS11 Lemma 3.3): for a frame family compatible with the fixed sites
`F`, and fields `V`, `V⁰` equal on the links with both ends in `F` with plaquettes in the box
within `δ`, `δ₀` of `1`, the transformation `h = g_{V⁰}⁻¹ g_V` is `1` on `F`, the frame gauge
of `V` is the common frame `g_{V⁰}` after `h`, and on every link of the box
`‖(g_V V)(e) ((g_{V⁰} V⁰)(e))⁻¹ - 1‖ ≤ (2 R + 1)² (δ + δ₀)`. -/
theorem exists_fixedExterior_frame (hab : a ≤ b) (hT : IsBoxPathFamily a b r tw R)
    {F : Set (ι → ℤ)} (hF : IsFixedCompatible F r tw) {V V₀ : LatticeLink (ι → ℤ) ι → unitary A}
    (hVV : ∀ l : LatticeLink (ι → ℤ) ι, l.site ∈ F → l.site + Pi.single l.dir 1 ∈ F → V l = V₀ l)
    {δ δ₀ : ℝ} (hδ : 0 ≤ δ) (hδ₀ : 0 ≤ δ₀)
    (hV : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ)
    (hV₀ : ∀ p : LatticePlaquette (ι → ℤ) ι, p.site ∈ integerBox a b →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b →
        ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ δ₀) :
    ∃ h : (ι → ℤ) → unitary A, (∀ x ∈ F, h x = 1) ∧
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (pathFrame r tw V₀)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (pathFrame r tw V)
          V ∧
      ∀ l : LatticeLink (ι → ℤ) ι, l.site ∈ integerBox a b →
        l.site + Pi.single l.dir 1 ∈ integerBox a b →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (pathFrame r tw V) V l *
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (pathFrame r tw V₀) V₀ l)⁻¹ : unitary A) : A) - 1‖ ≤
          ((2 * R + 1 : ℕ) : ℝ) ^ 2 * (δ + δ₀) := by
  refine ⟨(pathFrame r tw V₀)⁻¹ * pathFrame r tw V, fun x hx ↦ ?_, ?_, fun l hl hl' ↦ ?_⟩
  · simp only [Pi.mul_apply, Pi.inv_apply, pathFrame]
    rw [pathHolonomy_congr_of_mem hVV (hF x hx), inv_mul_cancel]
  · rw [← gaugeTransform_mul, mul_inv_cancel_left]
  · have h1 := norm_gaugeTransform_pathFrame_sub_one_le hab hT hδ hV hl hl'
    have h2 := norm_gaugeTransform_pathFrame_sub_one_le hab hT hδ₀ hV₀ hl hl'
    have h := CStarRing.norm_coe_unitary_mul_mul_sub_one_le
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (pathFrame r tw V) V l)
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (pathFrame r tw V₀) V₀ l)⁻¹ 1
    rw [mul_one, OneMemClass.coe_one, sub_self, norm_zero, add_zero,
      CStarRing.norm_coe_unitary_inv_sub_one] at h
    refine h.trans ?_
    rw [mul_add]
    exact add_le_add h1 h2

/-! ### Trees: normalisation and uniqueness -/

/-- **A frame tree of a box**: a frame family closed under prefixes, the word of the end of a
prefix of a word being that prefix. -/
structure IsBoxTree (a b r : ι → ℤ) (tw : (ι → ℤ) → List (ι × Bool)) (R : ℕ) : Prop
    extends IsBoxPathFamily a b r tw R where
  prefix_closed : ∀ x ∈ integerBox a b, ∀ k ≤ (tw x).length,
    tw (pathEnd (Pi.single · 1) r ((tw x).take k)) = (tw x).take k

/-- **The frame gauge is `1` on the steps of the tree** (`U^{g_U} = 1` on `T₀`). -/
theorem stepTransport_gaugeTransform_pathFrame_of_isBoxTree (hT : IsBoxTree a b r tw R)
    (U : LatticeLink (ι → ℤ) ι → unitary A) {x : ι → ℤ} (hx : x ∈ integerBox a b) {k : ℕ}
    (hk : k < (tw x).length) :
    stepTransport (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (pathFrame r tw U) U)
        (pathEnd (Pi.single · 1) r ((tw x).take k)) ((tw x)[k]) = 1 := by
  rw [stepTransport_gaugeTransform]
  have hk1 : k + 1 ≤ (tw x).length := hk
  have htake : (tw x).take (k + 1) = (tw x).take k ++ [(tw x)[k]] :=
    List.take_succ_eq_append_getElem hk
  have hend : stepTarget (Pi.single · 1) (pathEnd (Pi.single · 1) r ((tw x).take k)) ((tw x)[k]) =
      pathEnd (Pi.single · 1) r ((tw x).take (k + 1)) := by
    rw [htake, pathEnd_append]
    rfl
  rw [hend]
  simp only [pathFrame]
  rw [hT.prefix_closed x hx k hk.le, hT.prefix_closed x hx (k + 1) hk1, htake,
    pathHolonomy_append, pathHolonomy_singleton, mul_inv_cancel]

/-- **Uniqueness of the tree representative**: a gauge transformation equal to `1` at the root
between two fields that are `1` on the steps of the words is `1` on the box. -/
theorem eq_one_of_stepTransport_eq_one (hT : IsBoxPathFamily a b r tw R)
    {U : LatticeLink (ι → ℤ) ι → unitary A} {u : (ι → ℤ) → unitary A} (hur : u r = 1)
    (hU : ∀ x ∈ integerBox a b, ∀ k (hk : k < (tw x).length),
      stepTransport (Pi.single · 1) U (pathEnd (Pi.single · 1) r ((tw x).take k)) ((tw x)[k]) = 1)
    (huU : ∀ x ∈ integerBox a b, ∀ k (hk : k < (tw x).length),
      stepTransport (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
        (pathEnd (Pi.single · 1) r ((tw x).take k)) ((tw x)[k]) = 1)
    {x : ι → ℤ} (hx : x ∈ integerBox a b) : u x = 1 := by
  have key : ∀ k ≤ (tw x).length, u (pathEnd (Pi.single · 1) r ((tw x).take k)) = 1 := by
    intro k
    induction k with
    | zero => intro _; simpa using hur
    | succ k ih =>
      intro hk
      have hk' : k < (tw x).length := hk
      have h := huU x hx k hk'
      rw [stepTransport_gaugeTransform, hU x hx k hk', ih hk'.le] at h
      simp only [one_mul, inv_eq_one] at h
      rwa [List.take_succ_eq_append_getElem hk', pathEnd_append]
  have h := key _ le_rfl
  rwa [List.take_length, hT.end_eq x hx] at h

end LatticeGauge
