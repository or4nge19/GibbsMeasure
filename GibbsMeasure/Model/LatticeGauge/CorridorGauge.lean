/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TreeGauge
public import GibbsMeasure.Model.LatticeGauge.LatticeWalk
public import GibbsMeasure.Model.LatticeGauge.CornerBox
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.HasseEnvelope
public import GibbsMeasure.Mathlib.Data.ZMod.TorusLift

/-!
# The tree gauge of a rooted forest of `ℤ^ι` on the torus

Let `A ⊆ ℤ^ι` be a set on which the reduction `π = ZMod.torusCast N` to the torus `(ℤ/N)^ι` is
injective (a box of sides `< N`: `ZMod.injOn_torusCast_Icc`), `r ∈ A`, and let a parent map and a
rank on `A` make every site `x ≠ r` of `A` adjacent to its parent in `A`, of smaller rank (the
corridor tree of a box with box holes, `SimpleGraph.exists_corridorTree_hasse_pi_int`, Codex rs44
§6.2). The forest link of `x` is the torus link `stepLink (π x) s` of the lattice step `s` from
`x` to its parent (unique: `stepTarget_single_injective`).

**Theorem** (`integral_eq_integral_treeGauge_torusCast`; the tree gauge `δ_{T₀}` of T. Bałaban,
CMP 122 (1989) 175, p. 196, for any rooted forest; rs44 §7). For a bi-invariant probability `ν` and
every observable `F` of the torus field invariant under the gauge transformations equal to `1`
at `π r` and off `π A`, `∫ F dν^L = ∫ F(U with every forest link set to 1) dν^L`. A case of
`integral_eq_integral_treeGauge`: the torus forest has parent `π ∘ parent`, rank `rank` and
roots `π r` and the sites off `π A`; the lattice step to the parent is a torus step
(`torusCast_stepTarget`).

**The frame of the tree** (`exists_pathFrame_rootWord_torusCast`, rs44 §7). The root words
(`rootWord`) read on the torus give, for every field, a frame (`pathFrame`) equal to `1` at `π r`
and off `π A` after which every forest link carries `1`: a group identity. Along links within `δ`
of `1` it is within `K δ` of `1` for root paths of length `≤ K`
(`norm_pathFrame_rootWord_sub_one_le`, rs44 (7.1)); on any other link it carries the transport
around the fundamental loop (`gaugeTransform_pathFrame_rootWord_torusCast`, the reduction of rs44
(7.2) to a plaquette filling of that loop; the filling-area bound is owed, Codex rs64).

**The corridor gauge** (`exists_integral_eq_integral_corridorGauge`): for a box `P` of sides
`< N` with the separated box holes of rs44 (6.1), the corridor tree of `P ∖ ⋃ H_i` with its
length and piece bounds is such a forest, rooted at the corner `a`. This is the reconstruction
(rs44 §6.2) of the gauge fixing on a domain with several holes: the printed contour family of
CMP 122 pp. 195–196 does not extend to several holes (`IslandTree` §PocketCounterexample), so
this is not labelled as Bałaban's statement.

**The envelope gauge** (`exists_integral_eq_integral_envelopeGauge`): with the holes `H_i` inside
separated envelopes `D_i` (`SimpleGraph.exists_envelopeTree_hasse_pi_int`, rs44 §6.5), one tree
on `P ∖ ⋃ H_i`, with root paths of length `≤ (d + 1) D` and `≤ (d + 1) (2 d n + 1) + d + 2`
straight pieces (Codex rs66 (4.2), (3.2); stronger than (6.7)), gives the tree gauge on
`P ∖ ⋃ H_i'` for every family of boxes `H_i ⊆ H_i' ⊆ E₁(D_i)` (6.6): the consistency of the gauge
fixing under independent enlargements of the holes inside their envelopes.
-/

@[expose] public section

open MeasureTheory SimpleGraph Function

namespace ZMod

/-- **Reduction mod `N` is injective on a box of sides `< N`.** -/
theorem injOn_torusCast_Icc {ι : Type*} {N : ℕ} {a b : ι → ℤ} (h : ∀ ν, b ν - a ν < N) :
    Set.InjOn (torusCast N) (Set.Icc a b) := fun x hx y hy hxy ↦ funext fun ν ↦ by
  have hdvd : (N : ℤ) ∣ y ν - x ν :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hxy ν)
  have h1 : a ν ≤ x ν := hx.1 ν
  have h2 : x ν ≤ b ν := hx.2 ν
  have h3 : a ν ≤ y ν := hy.1 ν
  have h4 : y ν ≤ b ν := hy.2 ν
  have h5 := h ν
  have := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩)
  omega

end ZMod

namespace LatticeGauge

variable {ι G E : Type*} [Group G]

/-- **Reduction mod `N` maps a lattice step of `ℤ^ι` to the same step of the torus.** -/
theorem torusCast_stepTarget [DecidableEq ι] (N : ℕ) (x : ι → ℤ) (s : ι × Bool) :
    ZMod.torusCast N (stepTarget (Pi.single · 1) x s) =
      stepTarget (Pi.single · 1) (ZMod.torusCast N x) s := by
  obtain ⟨μ, _ | _⟩ := s <;> simp [stepTarget, map_add, map_sub, ZMod.torusCast_single]

/-- **Reduction mod `N` maps the end of a path of `ℤ^ι` to the end of the same path of the
torus.** -/
theorem torusCast_pathEnd [DecidableEq ι] (N : ℕ) (x : ι → ℤ) (w : List (ι × Bool)) :
    ZMod.torusCast N (pathEnd (Pi.single · 1) x w) =
      pathEnd (Pi.single · 1) (ZMod.torusCast N x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih => rw [pathEnd_cons, pathEnd_cons, ih, torusCast_stepTarget]

/-- **The frame of a rooted tree of `ℤ^ι` on the torus** (Codex rs44 §7: `v(x) = U(Γ_x)` and
`U^v(x, parent x) = 1`; the frame of the tree gauge `δ_{T₀}` of T. Bałaban, CMP 122 (1989) 175,
p. 196). Let the reduction `π` to `(ℤ/N)^ι` be injective on `A`, and let every `x ∈ A` have
a path of length `≤ K` to `r` in `A` through the vertices `parent^[j] x`, with `parent x ∈ A`
for `x ≠ r`. The root words read on the torus, `Γ (π x) = rootWord r parent x` and `[]` off
`π A`, have length `≤ K` and give for every field `U` the frame `pathFrame (π r) Γ U`: it is `1`
at `π r` and off `π A`, and after it the torus link of the step from every `x ≠ r` of `A` to its
parent carries `1` (the links set to `1` by `integral_eq_integral_treeGauge_torusCast`). A group
identity, with no smallness; with `norm_pathHolonomy_sub_one_le` the length bound gives the first
inequality of rs44 (7.1). -/
theorem exists_pathFrame_rootWord_torusCast [DecidableEq ι] {N : ℕ} {A : Set (ι → ℤ)}
    (hA : Set.InjOn (ZMod.torusCast N) A) {r : ι → ℤ} {parent : (ι → ℤ) → ι → ℤ}
    (hpar : ∀ x ∈ A, x ≠ r → parent x ∈ A) {K : ℕ}
    (hpath : ∀ x ∈ A, ∃ p : (hasse (ι → ℤ)).Walk x r, p.IsPath ∧
      (∀ j, p.getVert j = parent^[j] x) ∧ (∀ v ∈ p.support, v ∈ A) ∧ p.length ≤ K) :
    ∃ Γ : (ι → ZMod N) → List (ι × Bool),
      (∀ x ∈ A, Γ (ZMod.torusCast N x) = rootWord r parent x) ∧
      (∀ t ∉ ZMod.torusCast N '' A, Γ t = []) ∧ (∀ t, (Γ t).length ≤ K) ∧
      ∀ U : LatticeLink (ι → ZMod N) ι → G,
        pathFrame (Pi.single · 1) (ZMod.torusCast N r) Γ U (ZMod.torusCast N r) = 1 ∧
        (∀ t ∉ ZMod.torusCast N '' A, pathFrame (Pi.single · 1) (ZMod.torusCast N r) Γ U t = 1) ∧
        ∀ x ∈ A, x ≠ r → ∀ s, stepTarget (Pi.single · 1) x s = parent x →
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (pathFrame (Pi.single · 1) (ZMod.torusCast N r) Γ U) U
            (stepLink (Pi.single · 1) (ZMod.torusCast N x) s) = 1 := by
  classical
  set π := ZMod.torusCast (ι := ι) N
  obtain ⟨Γ, hΓ, hΓ'⟩ : ∃ Γ : (ι → ZMod N) → List (ι × Bool),
      (∀ x ∈ A, Γ (π x) = rootWord r parent x) ∧ ∀ t ∉ π '' A, Γ t = [] :=
    ⟨fun t ↦ if h : ∃ x, x ∈ A ∧ π x = t then rootWord r parent h.choose else [],
      fun x hx ↦ by
        have h : ∃ y, y ∈ A ∧ π y = π x := ⟨x, hx, rfl⟩
        beta_reduce
        rw [dite_eq_left h, hA h.choose_spec.1 hx h.choose_spec.2],
      fun t ht ↦ dite_eq_right fun ⟨x, hx, hxt⟩ ↦ ht ⟨x, hx, hxt⟩⟩
  refine ⟨Γ, hΓ, hΓ', fun t ↦ ?_, fun U ↦ ⟨?_, fun t ht ↦ ?_, fun x hx hxr s hs ↦ ?_⟩⟩
  · by_cases ht : t ∈ π '' A
    · obtain ⟨x, hx, rfl⟩ := ht
      obtain ⟨p, hp, hget, -, hK⟩ := hpath x hx
      rw [hΓ x hx, length_rootWord hp hget]
      exact hK
    · rw [hΓ' t ht]
      exact Nat.zero_le _
  · by_cases hr : r ∈ A
    · simp only [pathFrame, hΓ r hr, rootWord_self, pathHolonomy_nil]
    · have hr' : π r ∉ π '' A := fun ⟨x, hx, _⟩ ↦ hr <| by
        obtain ⟨p, -, -, hps, -⟩ := hpath x hx
        exact hps _ p.end_mem_support
      simp only [pathFrame, hΓ' _ hr', pathHolonomy_nil]
  · simp only [pathFrame, hΓ' t ht, pathHolonomy_nil]
  obtain ⟨p, hp, hget, -⟩ := hpath x hx
  obtain ⟨q, hq, hgetq, -⟩ := hpath (parent x) (hpar x hx hxr)
  have ht : stepTarget (Pi.single · 1) (π x) s = π (parent x) := by
    rw [← torusCast_stepTarget, hs]
  have hend : pathEnd (Pi.single · 1) (π r) (rootWord r parent (parent x)) = π (parent x) := by
    rw [← torusCast_pathEnd, pathEnd_rootWord hq hgetq]
  -- the frame at `x` is the frame at its parent times the transport back along the step
  have hux : pathFrame (Pi.single · 1) (π r) Γ U (π x) =
      pathFrame (Pi.single · 1) (π r) Γ U (π (parent x)) *
        (stepTransport (Pi.single · 1) U (π x) s)⁻¹ := by
    rw [← stepTransport_stepTarget_not U (π x) s, ht]
    simp only [pathFrame, hΓ x hx, hΓ _ (hpar x hx hxr), rootWord_eq_append hxr hp hget hs,
      pathHolonomy_append, hend, pathHolonomy_singleton]
  have hst : stepTransport (Pi.single · 1)
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (pathFrame (Pi.single · 1) (π r) Γ U) U) (π x) s = 1 := by
    rw [stepTransport_gaugeTransform, ht, hux, inv_mul_cancel_right, mul_inv_cancel]
  obtain ⟨μ, _ | _⟩ := s
  · simp only [stepTransport, stepLink, Bool.false_eq_true, ↓reduceIte, inv_eq_one] at hst ⊢
    exact hst
  · simpa [stepTransport, stepLink] using hst

/-- **The frame of a rooted tree is near `1` along links near `1`** (Codex rs44 (7.1),
`‖U(Γ_x) - 1‖ ≤ |Γ_x| sup_{e ∈ Γ_x} ‖U(e) - 1‖`, for the frame of
`exists_pathFrame_rootWord_torusCast`): if the root path of `x` has length at most `K` and every
torus link traversed by the root word of `x` is within `δ` of `1`, the frame at `π x` is within
`K δ` of `1`. At the hull-forest tree (`exists_integral_eq_integral_envelopeGauge_hullForest`)
the root paths have length at most `(d + 1)(m - 1)`. -/
theorem norm_pathFrame_rootWord_sub_one_le {A : Type*} [CStarAlgebra A] [DecidableEq ι] {N : ℕ}
    {r x : ι → ℤ} {parent : (ι → ℤ) → ι → ℤ} {p : (hasse (ι → ℤ)).Walk x r} (hp : p.IsPath)
    (hget : ∀ j, p.getVert j = parent^[j] x) {K : ℕ} (hK : p.length ≤ K)
    {Γ : (ι → ZMod N) → List (ι × Bool)} (hΓ : Γ (ZMod.torusCast N x) = rootWord r parent x)
    {U : LatticeLink (ι → ZMod N) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ l ∈ pathLinks (Pi.single · 1) (ZMod.torusCast N r) (rootWord r parent x),
      ‖((U l : unitary A) : A) - 1‖ ≤ δ) :
    ‖((pathFrame (Pi.single · 1) (ZMod.torusCast N r) Γ U (ZMod.torusCast N x) : unitary A) :
      A) - 1‖ ≤ K * δ := by
  have h := norm_pathHolonomy_sub_one_le hU
  rw [length_rootWord hp hget] at h
  simp only [pathFrame, hΓ]
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hK) hδ)

/-- **After the frame of a rooted tree, a link carries the transport around its fundamental
loop** (Codex rs44 §7, before (7.2): `U^v(x, z) = U(Γ_x · (x, z) · Γ_z⁻¹)`): for sites `x`, `z =
x + e_μ` with root paths, the frame gauge of `U` on the torus link `⟨π x, μ⟩` is the transport
from `π r` along the root word of `x`, the link and the reversed root word of `z`. This is the
reduction of rs44 (7.2) for the non-tree links to a plaquette filling of the fundamental loop:
`‖U^v(e) - 1‖ ≤ F sup_p ‖U(∂p) - 1‖` for a filling by `F` plaquettes. The printed bound
`F ≤ 6 D_h²` (CMP 122 (1989) 355, p. 382, line 787 of the local extraction) is false
(`LargeField.LastAnnulusCounterexample.not_forall_norm_gaugeTransform_annulusFrame_sub_one_lt`,
Codex rs73); the corrected `F ≤ 3 D²` on actual nested boxes is proved for their shell tree
(`LatticeGauge.exists_wordHomotopy_annulusWord_loop`, `LargeField/ShellFilling`); for the
corridor trees of several holes here only the links across a selected cell interface are filled
(`LatticeGauge.exists_wordHomotopy_corridorParent_loop_of_ne`, `CorridorFilling`, rs67 (3.1)),
and in dimension four the links of one envelope's shell `D_i ∖ H_i`, `≤ 3 D²`
(`LatticeGauge.exists_wordHomotopy_envelopeParent_loop_of_mem`, `LargeField/EnvelopeFilling`);
the other corridor and corridor/envelope links are owed (Divergences m16-par), and for non-box
(e.g. solid-torus)
components the printed local argument has a gap (Codex rs79; Divergences RS44-FILLING). -/
theorem gaugeTransform_pathFrame_rootWord_torusCast [DecidableEq ι] {N : ℕ} {r x z : ι → ℤ}
    {parent : (ι → ℤ) → ι → ℤ} {p : (hasse (ι → ℤ)).Walk x r} (hp : p.IsPath)
    (hget : ∀ j, p.getVert j = parent^[j] x) {q : (hasse (ι → ℤ)).Walk z r} (hq : q.IsPath)
    (hgetq : ∀ j, q.getVert j = parent^[j] z) {Γ : (ι → ZMod N) → List (ι × Bool)}
    (hΓx : Γ (ZMod.torusCast N x) = rootWord r parent x)
    (hΓz : Γ (ZMod.torusCast N z) = rootWord r parent z) {μ : ι} (hz : z = x + Pi.single μ 1)
    (U : LatticeLink (ι → ZMod N) ι → G) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (pathFrame (Pi.single · 1) (ZMod.torusCast N r) Γ U) U ⟨ZMod.torusCast N x, μ⟩ =
      pathHolonomy (Pi.single · 1) U (ZMod.torusCast N r)
        (rootWord r parent x ++ [(μ, true)] ++ FreeGroup.invRev (rootWord r parent z)) := by
  have hzt : ZMod.torusCast N x + Pi.single μ 1 = ZMod.torusCast N z := by
    rw [hz, map_add, ZMod.torusCast_single]
  have h1 : pathEnd (Pi.single · 1) (ZMod.torusCast N r) (Γ (ZMod.torusCast N x)) =
      ZMod.torusCast N x := by
    rw [hΓx, ← torusCast_pathEnd, pathEnd_rootWord hp hget]
  have h2 : pathEnd (Pi.single · 1) (ZMod.torusCast N r)
      (Γ (ZMod.torusCast N x + Pi.single μ 1)) = ZMod.torusCast N x + Pi.single μ 1 := by
    rw [hzt, hΓz, ← torusCast_pathEnd, pathEnd_rootWord hq hgetq]
  rw [gaugeTransform_pathFrame_apply (l := ⟨ZMod.torusCast N x, μ⟩) U h1 h2]
  dsimp only
  rw [hzt, hΓx, hΓz]

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Classical in
/-- **The tree gauge of a rooted forest of `ℤ^ι` on the torus** (the tree gauge `δ_{T₀}` of
CMP 122 (1989) 175, p. 196, for any rooted forest; rs44 §7). Let the reduction `π` to `(ℤ/N)^ι`
be injective on `A`, `r ∈ A`, and let every `x ≠ r` of `A` be adjacent to its parent in `A`, of
smaller rank. For every
strongly measurable `F` invariant under the gauge transformations equal to `1` at `π r` and off
`π A`, integrating `F` against the product prior equals integrating it with the torus link of the
step from every `x ≠ r` of `A` to its parent set to `1`. -/
theorem integral_eq_integral_treeGauge_torusCast [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N]
    {A : Set (ι → ℤ)} (hA : Set.InjOn (ZMod.torusCast N) A) {r : ι → ℤ} (hr : r ∈ A)
    (parent : (ι → ℤ) → ι → ℤ) (rank : (ι → ℤ) → ℕ)
    (htree : ∀ x ∈ A, x ≠ r →
      parent x ∈ A ∧ (hasse (ι → ℤ)).Adj x (parent x) ∧ rank (parent x) < rank x)
    {F : (LatticeLink (ι → ZMod N) ι → G) → E} (hF : StronglyMeasurable F)
    (hFu : ∀ u : (ι → ZMod N) → G, u (ZMod.torusCast N r) = 1 →
      (∀ t ∉ ZMod.torusCast N '' A, u t = 1) → ∀ U,
      F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = F U) :
    ∫ U, F U ∂(Measure.pi fun _ ↦ ν) =
      ∫ U, F (fun l ↦ if ∃ x ∈ A, x ≠ r ∧ ∃ s, stepTarget (Pi.single · 1) x s = parent x ∧
          l = stepLink (Pi.single · 1) (ZMod.torusCast N x) s then 1 else U l)
        ∂(Measure.pi fun _ ↦ ν) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- `ℤ^ι` is a point: there is no forest link
    congr 1
    funext U
    congr 1
    funext l
    exact (ite_eq_right fun ⟨x, _, hxr, _⟩ ↦ hxr (Subsingleton.elim x r)).symm
  set π := ZMod.torusCast (ι := ι) N
  -- the preimage in `A` of a site of `π A`
  have hpre : ∀ y ∈ A, ∀ h : ∃ x, x ∈ A ∧ π x = π y, h.choose = y := fun y hy h ↦
    hA h.choose_spec.1 hy h.choose_spec.2
  obtain ⟨parent', hparent'⟩ : ∃ parent' : (ι → ZMod N) → ι → ZMod N, ∀ y ∈ A,
      parent' (π y) = π (parent y) :=
    ⟨fun t ↦ if h : ∃ x, x ∈ A ∧ π x = t then π (parent h.choose) else t, fun y hy ↦ by
      beta_reduce
      rw [dite_eq_left ⟨y, hy, rfl⟩, hpre y hy]⟩
  obtain ⟨rank', hrank'⟩ : ∃ rank' : (ι → ZMod N) → ℕ, ∀ y ∈ A, rank' (π y) = rank y :=
    ⟨fun t ↦ if h : ∃ x, x ∈ A ∧ π x = t then rank h.choose else 0, fun y hy ↦ by
      beta_reduce
      rw [dite_eq_left ⟨y, hy, rfl⟩, hpre y hy]⟩
  have hstep : ∀ x ∈ A, x ≠ r → ∃ s, stepTarget (Pi.single · 1) x s = parent x :=
    fun x hx hxr ↦ exists_stepTarget_eq_of_hasse_adj (htree x hx hxr).2.1
  choose! st hst using hstep
  obtain ⟨link, hlink₁, hlink₂⟩ : ∃ link : (ι → ZMod N) → Option (LatticeLink (ι → ZMod N) ι),
      (∀ y ∈ A, y ≠ r → link (π y) = some (stepLink (Pi.single · 1) (π y) (st y))) ∧
      ∀ t, (∀ y ∈ A, y ≠ r → π y ≠ t) → link t = none :=
    ⟨fun t ↦ if h : ∃ x, x ∈ A ∧ x ≠ r ∧ π x = t then
        some (stepLink (Pi.single · 1) t (st h.choose)) else none,
      fun y hy hyr ↦ by
        have h : ∃ x, x ∈ A ∧ x ≠ r ∧ π x = π y := ⟨y, hy, hyr, rfl⟩
        beta_reduce
        rw [dite_eq_left h, hA h.choose_spec.1 hy h.choose_spec.2.2],
      fun t ht ↦ dite_eq_right fun ⟨x, hx, hxr, hxt⟩ ↦ ht x hx hxr hxt⟩
  have hlink : ∀ t l, link t = some l →
      (LatticeLink.site l = parent' t ∧ LatticeLink.target (Pi.single · 1) l = t ∨
        LatticeLink.site l = t ∧ LatticeLink.target (Pi.single · 1) l = parent' t) ∧
      rank' (parent' t) < rank' t := by
    intro t l htl
    obtain ⟨y, hy, hyr, rfl⟩ : ∃ y ∈ A, y ≠ r ∧ π y = t := by
      by_contra! h
      rw [hlink₂ t h] at htl
      exact Option.some_ne_none _ htl.symm
    rw [hlink₁ y hy hyr, Option.some_inj] at htl
    subst htl
    obtain ⟨hpA, -, hlt⟩ := htree y hy hyr
    refine ⟨?_, by rw [hparent' y hy, hrank' _ hpA, hrank' y hy]; exact hlt⟩
    have hT : stepTarget (Pi.single · 1) (π y) (st y) = parent' (π y) := by
      rw [hparent' y hy, ← hst y hy hyr, torusCast_stepTarget]
    rw [← hT]
    obtain ⟨μ, _ | _⟩ := st y
    · left; simp [stepLink, stepTarget]
    · right; simp [stepLink, stepTarget]
  rw [integral_eq_integral_treeGauge LatticeLink.site (LatticeLink.target (Pi.single · 1)) ν
    parent' link rank' hlink hF fun u hu ↦ hFu u (hu _ (by
      refine hlink₂ _ fun y hy hyr h ↦ hyr (hA hy hr h)))
      fun t ht ↦ hu t (hlink₂ t fun y hy _ h ↦ ht ⟨y, hy, h⟩)]
  congr 1
  funext U
  congr 1
  funext l
  by_cases hl : ∃ t, link t = some l
  · obtain ⟨t, ht⟩ := hl
    obtain ⟨y, hy, hyr, rfl⟩ : ∃ y ∈ A, y ≠ r ∧ π y = t := by
      by_contra! h
      rw [hlink₂ t h] at ht
      exact Option.some_ne_none _ ht.symm
    rw [hlink₁ y hy hyr, Option.some_inj] at ht
    rw [ite_eq_left ⟨π y, by rw [hlink₁ y hy hyr, ht]⟩,
      ite_eq_left ⟨y, hy, hyr, st y, hst y hy hyr, ht.symm⟩]
  · rw [ite_eq_right hl, ite_eq_right]
    rintro ⟨y, hy, hyr, s, hs, rfl⟩
    refine hl ⟨π y, ?_⟩
    rw [hlink₁ y hy hyr, stepTarget_single_injective y ((hst y hy hyr).trans hs.symm)]

open scoped Classical in
/-- **The corridor gauge on the torus** (reconstruction, Codex rs44 §6.2, §7, of the gauge fixing
`δ_{T₀}` of CMP 122 (1989) 175, p. 196, on a fixed domain with several holes). Let `P = [a, b]`
have sides `≤ D < N` and carry the holes `H_i` of `SimpleGraph.exists_corridorTree_hasse_pi_int`,
`A = P ∖ ⋃ H_i`. There is a rooted tree on `A` (parent and rank, root `a`; the canonical corridor
tree, every step a unit step down) whose root paths are paths in `A` of length `≤ d D` with at
most `(d + 1) (2 d n + 1)` straight pieces (rs66 §3), such that for every strongly measurable `F`
of the torus field invariant under the gauge transformations equal to `1` at `π a` and off `π A`,
integrating `F` against the product prior equals integrating it with the torus links of the tree
set to `1`. -/
theorem exists_integral_eq_integral_corridorGauge [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] {a b : ι → ℤ} {D : ℕ} (hD : ∀ ν, b ν - a ν ≤ D)
    (hDN : D < N) {lo hi : κ → ι → ℤ} (hne : ∀ i, lo i ≤ hi i)
    (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y) :
    ∃ (parent : (ι → ℤ) → ι → ℤ) (rank : (ι → ℤ) → ℕ),
      (∀ x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i), x ≠ a →
        parent x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) ∧
          (hasse (ι → ℤ)).Adj x (parent x) ∧ rank (parent x) < rank x) ∧
      (∀ x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i),
        ∃ p : (hasse (ι → ℤ)).Walk x a, p.IsPath ∧ (∀ j, p.getVert j = parent^[j] x) ∧
          (∀ w ∈ p.support, w ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)) ∧
          p.length ≤ Fintype.card ι * D ∧
          ((p.darts.map fun e ↦ e.snd - e.fst).destutter (· ≠ ·)).length ≤
            (Fintype.card ι + 1) * (2 * Fintype.card ι * Fintype.card κ + 1)) ∧
      ∀ {F : (LatticeLink (ι → ZMod N) ι → G) → E}, StronglyMeasurable F →
        (∀ u : (ι → ZMod N) → G, u (ZMod.torusCast N a) = 1 →
          (∀ t ∉ ZMod.torusCast N '' (Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i)), u t = 1) →
          ∀ U, F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
            F U) →
        ∫ U, F U ∂(Measure.pi fun _ ↦ ν) =
          ∫ U, F (fun l ↦ if ∃ x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i), x ≠ a ∧
              ∃ s, stepTarget (Pi.single · 1) x s = parent x ∧
                l = stepLink (Pi.single · 1) (ZMod.torusCast N x) s then 1 else U l)
            ∂(Measure.pi fun _ ↦ ν) := by
  obtain ⟨parent, -, htree₀, hx⟩ := SimpleGraph.exists_corridorTree_hasse_pi_int hne hP hsep
  have htree : ∀ x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i), x ≠ a →
      parent x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo i) (hi i) ∧ (hasse (ι → ℤ)).Adj x (parent x) ∧
        (fun x ↦ ∑ ν, (x ν - a ν).toNat) (parent x) < (fun x ↦ ∑ ν, (x ν - a ν).toNat) x :=
    fun x hxA hxa ↦ by
      obtain ⟨h1, h2, h3⟩ := htree₀ x hxA hxa
      have := SimpleGraph.sum_toNat_sub_add_one_of_adj_of_le h2 h3 h1.1.1
      exact ⟨h1, h2, by dsimp only; omega⟩
  refine ⟨parent, fun x ↦ ∑ ν, (x ν - a ν).toNat, htree, fun x hxA ↦ ?_, fun {F} hF hFu ↦ ?_⟩
  · obtain ⟨p, hp, hpl, hpv, hps, hpp⟩ := hx x hxA
    exact ⟨p, hp, hpv, hps, hpl.trans (SimpleGraph.sum_toNat_sub_le_card_mul hD hxA.1), hpp⟩
  by_cases hab : a ≤ b
  · exact integral_eq_integral_treeGauge_torusCast ν
      ((ZMod.injOn_torusCast_Icc fun μ ↦ (hD μ).trans_lt (by exact_mod_cast hDN)).mono
        Set.sdiff_subset) (SimpleGraph.left_mem_Icc_sdiff_iUnion_Icc hab hne hP) parent
      (fun x ↦ ∑ ν, (x ν - a ν).toNat) htree hF hFu
  · congr 1
    funext U
    congr 1
    funext l
    exact (ite_eq_right fun ⟨x, hx, _⟩ ↦ hab (hx.1.1.trans hx.1.2)).symm

open scoped Classical in
/-- **The envelope gauge on the torus, for every enlargement of the holes** (single-mesh
reconstruction, Codex rs44 §6.5–§7, after the gauge fixing `δ_{T₀}` of CMP 122 (1989) 175, p. 196,
with the consistency under independent enlargements (6.6); NOT the source statement, Codex RV4).
Let `P = [a, b]` have sides `≤ D < N` and carry the envelopes `D_i` and holes `H_i` of
`SimpleGraph.exists_envelopeTree_hasse_pi_int`.
There is one rooted tree (parent and rank, root `a`) on `P ∖ ⋃ H_i` whose root paths have length
at most `(d + 1) D` and at most `(d + 1) (2 d n + 1) + d + 2` straight pieces (rs66 (4.2), (3.2),
stronger than (6.7)) such that, for every family of boxes `H_i ⊆ H_i' ⊆ E₁(D_i)`, `A' = P ∖ ⋃ H_i'`,
and every strongly measurable `F` of the torus field invariant under the gauge transformations equal
to `1` at `π a` and off `π A'`, integrating `F` against the product prior equals integrating it with
the torus links of the tree on `A'` set to `1`. -/
theorem exists_integral_eq_integral_envelopeGauge [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {N : ℕ} [NeZero N] {κ : Type*} [Fintype κ] {a b : ι → ℤ} {D : ℕ} (hD : ∀ ν, b ν - a ν ≤ D)
    (hDN : D < N) {lo hi lo' hi' : κ → ι → ℤ} (hne : ∀ i, lo i ≤ hi i)
    (hP : ∀ i, Set.Icc (lo i - 1) (hi i + 1) ⊆ Set.Icc a b)
    (hsep : ∀ i l, i ≠ l →
      ∀ x ∈ Set.Icc (lo i) (hi i), ∀ y ∈ Set.Icc (lo l) (hi l), 2 ≤ Dist.dist x y)
    (hne' : ∀ i, lo' i ≤ hi' i)
    (hH : ∀ i, Set.Icc (lo' i) (hi' i) ⊆ Set.Icc (lo i + 1) (hi i - 1)) :
    ∃ (parent : (ι → ℤ) → ι → ℤ) (rank : (ι → ℤ) → ℕ),
      (∀ x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo' i) (hi' i), x ≠ a →
        parent x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo' i) (hi' i) ∧
          (hasse (ι → ℤ)).Adj x (parent x) ∧ rank (parent x) < rank x) ∧
      (∀ x ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo' i) (hi' i),
        ∃ p : (hasse (ι → ℤ)).Walk x a, p.IsPath ∧ (∀ j, p.getVert j = parent^[j] x) ∧
          (∀ w ∈ p.support, w ∈ Set.Icc a b \ ⋃ i, Set.Icc (lo' i) (hi' i)) ∧
          p.length ≤ (Fintype.card ι + 1) * D ∧
          ((p.darts.map fun e ↦ e.snd - e.fst).destutter (· ≠ ·)).length ≤
            (Fintype.card ι + 1) * (2 * Fintype.card ι * Fintype.card κ + 1) +
              Fintype.card ι + 2) ∧
      ∀ H : κ → Set (ι → ℤ), (∀ i, ∃ l h, H i = Set.Icc l h) →
        (∀ i, Set.Icc (lo' i) (hi' i) ⊆ H i) → (∀ i, H i ⊆ Set.Icc (lo i + 1) (hi i - 1)) →
        ∀ {F : (LatticeLink (ι → ZMod N) ι → G) → E}, StronglyMeasurable F →
        (∀ u : (ι → ZMod N) → G, u (ZMod.torusCast N a) = 1 →
          (∀ t ∉ ZMod.torusCast N '' (Set.Icc a b \ ⋃ i, H i), u t = 1) →
          ∀ U, F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
            F U) →
        ∫ U, F U ∂(Measure.pi fun _ ↦ ν) =
          ∫ U, F (fun l ↦ if ∃ x ∈ Set.Icc a b \ ⋃ i, H i, x ≠ a ∧
              ∃ s, stepTarget (Pi.single · 1) x s = parent x ∧
                l = stepLink (Pi.single · 1) (ZMod.torusCast N x) s then 1 else U l)
            ∂(Measure.pi fun _ ↦ ν) := by
  obtain ⟨parent, rank, -, -, htree, hcons, hx⟩ :=
    SimpleGraph.exists_envelopeTree_hasse_pi_int hD hne hP hsep hne' hH
  refine ⟨parent, rank, htree, fun x hxA ↦ ?_, fun H hbox hHH hHE {F} hF hFu ↦ ?_⟩
  · obtain ⟨hr, p, hp, hpl, hpv, hps, hpp⟩ := hx x hxA
    exact ⟨p, hp, hpv, hps, hpl.trans hr, hpp⟩
  have hsub : Set.Icc a b \ ⋃ i, H i ⊆ Set.Icc a b \ ⋃ i, Set.Icc (lo' i) (hi' i) :=
    Set.sdiff_subset_sdiff_right (Set.iUnion_mono hHH)
  by_cases hab : a ≤ b
  · have haH : a ∈ Set.Icc a b \ ⋃ i, H i := by
      refine ⟨⟨le_rfl, hab⟩, fun hU ↦ ?_⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hU
      obtain ⟨μ⟩ := (inferInstance : Nonempty ι)
      have h1 : a μ ≤ (lo i - 1) μ := (hP i ⟨le_rfl, sub_one_le_add_one (hne i)⟩).1 μ
      have h2 : (lo i + 1) μ ≤ a μ := (hHE i hi).1 μ
      simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply] at h1 h2
      omega
    exact integral_eq_integral_treeGauge_torusCast ν
      ((ZMod.injOn_torusCast_Icc fun μ ↦ (hD μ).trans_lt (by exact_mod_cast hDN)).mono
        Set.sdiff_subset) haH parent rank
      (fun x hx hxa ↦ ⟨hcons H hbox hHH hHE x hx hxa, (htree x (hsub hx) hxa).2⟩) hF hFu
  · congr 1
    funext U
    congr 1
    funext l
    exact (ite_eq_right fun ⟨x, hx, _⟩ ↦ hab (hx.1.1.trans hx.1.2)).symm

end LatticeGauge
