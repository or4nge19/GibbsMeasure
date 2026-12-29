/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BoxTreeGauge
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Walks of the nearest-neighbour graph of `ℤ^ι` as lattice words; frames of native trees

The nearest-neighbour graph of `ℤ^ι` is Mathlib's `SimpleGraph.hasse (ι → ℤ)` for the pointwise
order (`SimpleGraph.hasse_pi_int_adj`); an adjacent pair is joined by one lattice step
(`stepTarget_adjStep`). A walk of any graph `T` mapped into it by a homomorphism
`f : T →g hasse (ι → ℤ)` (a subgraph of an induced graph on a set of sites, a spanning tree of
it, …) is encoded by the word of its steps (`walkWord`): the word has the length of the walk
(`length_walkWord`), its prefixes are the words of the prefixes of the walk (`take_walkWord`), and
its prefix of length `k` ends at the image of the `k`-th vertex (`pathEnd_take_walkWord`). The word
is an encoding of the walk, not a second graph.

**Frames of trees** (T. Bałaban, CMP 122 (1989) 175, p. 196, the gauge fixing `δ_{T₀}`; Codex rs44
§7). Let `T` be a tree (`SimpleGraph.IsTree`) with root `r`. A gauge transformation `u` equal, at
the image of every vertex `y`, to the transport of `U` along the word of the path of `T` from `r`
to `y` is a frame of the tree: after `u` every step of every path of `T` from the root carries `1`
(`stepTransport_gaugeTransform_walkWord_eq_one`). On a tree, such a frame exists when `f` is
injective (`exists_treeFrame`): there is one path from the root to each vertex. The identity is a
group identity, with no smallness assumption. On a set of sites inducing a connected subgraph,
Mathlib's spanning tree gives complete gauge fixing, anchored at the root (`exists_isTree_frame`).

**Root words of a parent map** (rs44 §7, the paths `Γ_x`). For a parent map on `ℤ^ι`,
`rootWord r parent x` is the word, read from the root `r`, of the path of the nearest-neighbour
graph from `x` to `r` through the vertices `parent^[j] x` (unique: `SimpleGraph.Walk.ext_getVert`),
and `[]` if there is none. It has the length of the path (`length_rootWord`), ends at `x`
(`pathEnd_rootWord`), is empty at the root (`rootWord_self`), and the root word of a child is that
of its parent followed by the step back (`rootWord_eq_append`). Its frame on the torus is
`exists_pathFrame_rootWord_torusCast`.
-/

@[expose] public section

open SimpleGraph

namespace LatticeGauge

variable {ι G : Type*} [DecidableEq ι] [Group G]

omit [DecidableEq ι] in
/-- The integer box `∏_μ [a μ, b μ]` is Mathlib's order interval `Set.Icc a b` of the pointwise
order, the box of `SimpleGraph.exists_walk_hasse_pi_int_length_le_of_holes` (rs44 (6.1)). -/
theorem integerBox_eq_Icc (a b : ι → ℤ) : integerBox a b = Set.Icc a b := by
  ext x
  exact ⟨fun h ↦ ⟨fun μ ↦ (h μ).1, fun μ ↦ (h μ).2⟩, fun h μ ↦ ⟨h.1 μ, h.2 μ⟩⟩

/-- Adjacent sites of `ℤ^ι` are joined by one lattice step. -/
theorem exists_stepTarget_eq_of_hasse_adj {x y : ι → ℤ}
    (h : (hasse (ι → ℤ)).Adj x y) :
    ∃ s : ι × Bool, stepTarget (Pi.single · 1) x s = y := by
  obtain ⟨μ, h | h⟩ := (hasse_pi_int_adj x y).1 h
  · exact ⟨(μ, true), by simpa [stepTarget] using h⟩
  · exact ⟨(μ, false), by simp [stepTarget, ← h]⟩

/-- **The lattice step** from `x` to an adjacent site `y` of `ℤ^ι`. -/
noncomputable def adjStep {x y : ι → ℤ} (h : (hasse (ι → ℤ)).Adj x y) : ι × Bool :=
  (exists_stepTarget_eq_of_hasse_adj h).choose

theorem stepTarget_adjStep {x y : ι → ℤ} (h : (hasse (ι → ℤ)).Adj x y) :
    stepTarget (Pi.single · 1) x (adjStep h) = y :=
  (exists_stepTarget_eq_of_hasse_adj h).choose_spec

/-- **The lattice steps from a site of `ℤ^ι` reach distinct sites.** -/
theorem stepTarget_single_injective (x : ι → ℤ) :
    Function.Injective (stepTarget (Pi.single · 1) x) := by
  rintro ⟨μ, b⟩ ⟨μ', b'⟩ h
  have hμ := congrFun h μ
  by_cases hm : μ' = μ
  · subst hm
    cases b <;> cases b' <;> simp_all [stepTarget] <;> omega
  · have hne : (Pi.single μ 1 : ι → ℤ) ≠ Pi.single μ' 1 := fun h' ↦ by
      have := congrFun h' μ
      rw [Pi.single_eq_same, Pi.single_eq_of_ne fun h'' ↦ hm h''.symm] at this
      exact one_ne_zero this
    cases b <;> cases b' <;> simp_all [stepTarget]

variable {V : Type*} {T : SimpleGraph V} (f : T →g hasse (ι → ℤ))

/-- **The word of a walk**: the lattice steps of the image of the walk under `f`. -/
noncomputable def walkWord : {x y : V} → T.Walk x y → List (ι × Bool)
  | _, _, .nil => []
  | _, _, .cons h p => adjStep (f.map_adj h) :: walkWord p

@[simp]
theorem walkWord_nil (x : V) : walkWord f (Walk.nil : T.Walk x x) = [] :=
  rfl

@[simp]
theorem walkWord_cons {x y z : V} (h : T.Adj x y) (p : T.Walk y z) :
    walkWord f (Walk.cons h p) = adjStep (f.map_adj h) :: walkWord f p :=
  rfl

@[simp]
theorem walkWord_copy {x y x' y' : V} (p : T.Walk x y) (hx : x = x') (hy : y = y') :
    walkWord f (p.copy hx hy) = walkWord f p := by
  subst hx hy
  rfl

@[simp]
theorem length_walkWord {x y : V} (p : T.Walk x y) : (walkWord f p).length = p.length := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [ih]

/-- The word of a concatenation of walks is the concatenation of their words. -/
theorem walkWord_append {x y z : V} (p : T.Walk x y) (q : T.Walk y z) :
    walkWord f (p.append q) = walkWord f p ++ walkWord f q := by
  induction p with
  | nil => rfl
  | cons h p ih => rw [Walk.cons_append, walkWord_cons, walkWord_cons, ih, List.cons_append]

/-- The word of a walk ends at the image of the end of the walk. -/
theorem pathEnd_walkWord {x y : V} (p : T.Walk x y) :
    pathEnd (Pi.single · 1) (f x) (walkWord f p) = f y := by
  induction p with
  | nil => rfl
  | cons h p ih => rw [walkWord_cons, pathEnd_cons, stepTarget_adjStep, ih]

/-- The prefixes of the word of a walk are the words of the prefixes of the walk. -/
theorem take_walkWord {x y : V} (p : T.Walk x y) (k : ℕ) :
    (walkWord f p).take k = walkWord f (p.take k) := by
  induction p generalizing k with
  | nil => cases k <;> rfl
  | cons h p ih =>
    cases k with
    | zero => simp [Walk.take_zero]
    | succ k => rw [walkWord_cons, List.take_succ_cons, ih]; rfl

/-- The prefix of length `k` of the word of a walk ends at the image of its `k`-th vertex. -/
theorem pathEnd_take_walkWord {x y : V} (p : T.Walk x y) (k : ℕ) :
    pathEnd (Pi.single · 1) (f x) ((walkWord f p).take k) = f (p.getVert k) := by
  rw [take_walkWord, pathEnd_walkWord]

/-- **The frame of a tree is `1` on its root paths** (CMP 122 (1989) 175, p. 196; rs44 §7): if
`u` is, at the image of every vertex `y`, the transport of `U` along the word of every path of `T`
from the root `r` to `y`, then after `u` every step of every path of `T` from `r` carries `1`.
On a tree such a `u` exists (`exists_treeFrame`). -/
theorem stepTransport_gaugeTransform_walkWord_eq_one {r x : V}
    {p : T.Walk r x} (hp : p.IsPath) (U : LatticeLink (ι → ℤ) ι → G) {u : (ι → ℤ) → G}
    (hu : ∀ y (q : T.Walk r y), q.IsPath →
      u (f y) = pathHolonomy (Pi.single · 1) U (f r) (walkWord f q))
    {k : ℕ} (hk : k < (walkWord f p).length) :
    stepTransport (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
        (f (p.getVert k)) (walkWord f p)[k] = 1 := by
  have h := stepTransport_gaugeTransform_eq_one_of_pathHolonomy_take U (f r) (walkWord f p)
    (u := u) (fun j _ ↦ by
      rw [pathEnd_take_walkWord, hu _ _ (hp.take j), take_walkWord]) hk
  rwa [pathEnd_take_walkWord] at h

/-- Two paths of a tree from `r` to the same vertex have the same word. -/
theorem walkWord_eq_of_isPath (hT : T.IsTree) {r y y' : V} (hy : y = y') {q : T.Walk r y}
    {q' : T.Walk r y'} (hq : q.IsPath) (hq' : q'.IsPath) : walkWord f q = walkWord f q' := by
  subst hy
  rw [(hT.existsUnique_path r y).unique hq hq']

/-- **A frame of a rooted tree exists** when `f` is injective: the frame (`pathFrame`) of the
words of the paths from the root, read at the image of each vertex and `[]` off the image. -/
theorem exists_treeFrame (hf : Function.Injective f) (hT : T.IsTree) (r : V)
    (U : LatticeLink (ι → ℤ) ι → G) :
    ∃ u : (ι → ℤ) → G, ∀ y (q : T.Walk r y), q.IsPath →
      u (f y) = pathHolonomy (Pi.single · 1) U (f r) (walkWord f q) := by
  classical
  refine ⟨pathFrame (Pi.single · 1) (f r) (fun z ↦ if h : ∃ y, f y = z then
    walkWord f (hT.existsUnique_path r h.choose).exists.choose else []) U, fun y q hq ↦ ?_⟩
  have h : ∃ y', f y' = f y := ⟨y, rfl⟩
  simp only [pathFrame]
  rw [dite_eq_left h, walkWord_eq_of_isPath f hT (hf h.choose_spec)
    (hT.existsUnique_path r h.choose).exists.choose_spec hq]


omit [DecidableEq ι] in
/-- The inclusion of a subgraph of the graph induced on a set of sites is injective. -/
theorem injective_comp_ofLE_induce {A : Set (ι → ℤ)} {T : SimpleGraph A}
    (h : T ≤ (hasse (ι → ℤ)).induce A) :
    Function.Injective ((Embedding.induce A).toHom.comp (Hom.ofLE h)) :=
  fun _ _ h ↦ Subtype.ext h

/-- **Complete gauge fixing on a connected set of sites** (rs44 §6.1, the tree on a fixed domain,
without a length bound): if the nearest-neighbour graph induced on `A` is connected, it has a
spanning tree `T` (`SimpleGraph.Connected.exists_isTree_le`), and every field has a frame of `T`
equal to `1` at the root `r`, after which every step of every path of `T` from `r` carries `1`. -/
theorem exists_isTree_frame {A : Set (ι → ℤ)} (hA : ((hasse (ι → ℤ)).induce A).Connected)
    (r : A) (U : LatticeLink (ι → ℤ) ι → G) :
    ∃ (T : SimpleGraph A) (hT : T ≤ (hasse (ι → ℤ)).induce A), T.IsTree ∧
      ∃ u : (ι → ℤ) → G, u r = 1 ∧ ∀ x (p : T.Walk r x), p.IsPath → ∀ k
        (hk : k < (walkWord ((Embedding.induce A).toHom.comp (Hom.ofLE hT)) p).length),
        stepTransport (Pi.single · 1)
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
          (p.getVert k) (walkWord ((Embedding.induce A).toHom.comp (Hom.ofLE hT)) p)[k] = 1 := by
  obtain ⟨T, hT, hTt⟩ := hA.exists_isTree_le
  obtain ⟨u, hu⟩ := exists_treeFrame _ (injective_comp_ofLE_induce hT) hTt r U
  exact ⟨T, hT, hTt, u, hu r Walk.nil Walk.IsPath.nil,
    fun x p hp k hk ↦ stepTransport_gaugeTransform_walkWord_eq_one _ hp U hu hk⟩


/-! ### The root words of a parent map -/

section RootWord

open scoped Classical in
/-- **The root word of a parent map** (Codex rs44 §7, the word of the path `Γ_x`): the word,
read from the root `r`, of the path of the nearest-neighbour graph of `ℤ^ι` from `x` to `r`
through the vertices `parent^[j] x`, and `[]` if there is no such path. Such a path is unique
(`SimpleGraph.Walk.ext_getVert`), so this is the word of every one of them (`rootWord_eq`). -/
noncomputable def rootWord (r : ι → ℤ) (parent : (ι → ℤ) → ι → ℤ) (x : ι → ℤ) :
    List (ι × Bool) :=
  if h : ∃ p : (hasse (ι → ℤ)).Walk x r, p.IsPath ∧ ∀ j, p.getVert j = parent^[j] x then
    walkWord Hom.id h.choose.reverse
  else []

variable {r : ι → ℤ} {parent : (ι → ℤ) → ι → ℤ} {x : ι → ℤ}

/-- **The root word is the word of the reversed root path.** -/
theorem rootWord_eq {p : (hasse (ι → ℤ)).Walk x r} (hp : p.IsPath)
    (hpar : ∀ j, p.getVert j = parent^[j] x) :
    rootWord r parent x = walkWord Hom.id p.reverse := by
  have h : ∃ p : (hasse (ι → ℤ)).Walk x r, p.IsPath ∧ ∀ j, p.getVert j = parent^[j] x :=
    ⟨p, hp, hpar⟩
  rw [rootWord, dite_eq_left h,
    Walk.ext_getVert fun j ↦ (h.choose_spec.2 j).trans (hpar j).symm]

/-- The root word of the root is empty. -/
@[simp]
theorem rootWord_self (r : ι → ℤ) (parent : (ι → ℤ) → ι → ℤ) : rootWord r parent r = [] := by
  rw [rootWord]
  split_ifs with h
  · rw [(Walk.isPath_iff_nil.1 h.choose_spec.1).eq_nil]
    rfl
  · rfl

/-- The root word has the length of the root path. -/
theorem length_rootWord {p : (hasse (ι → ℤ)).Walk x r} (hp : p.IsPath)
    (hpar : ∀ j, p.getVert j = parent^[j] x) : (rootWord r parent x).length = p.length := by
  rw [rootWord_eq hp hpar, length_walkWord, Walk.length_reverse]

/-- The root word ends at its site. -/
theorem pathEnd_rootWord {p : (hasse (ι → ℤ)).Walk x r} (hp : p.IsPath)
    (hpar : ∀ j, p.getVert j = parent^[j] x) :
    pathEnd (Pi.single · 1) r (rootWord r parent x) = x := by
  rw [rootWord_eq hp hpar]
  exact pathEnd_walkWord Hom.id p.reverse

/-- **The root word of a child** is the root word of its parent followed by the step back from
the parent: `Γ_x = Γ_{parent x} · (parent x, x)`, for any step `s` from `x` to `parent x`. -/
theorem rootWord_eq_append (hxr : x ≠ r) {p : (hasse (ι → ℤ)).Walk x r} (hp : p.IsPath)
    (hpar : ∀ j, p.getVert j = parent^[j] x) {s : ι × Bool}
    (hs : stepTarget (Pi.single · 1) x s = parent x) :
    rootWord r parent x = rootWord r parent (parent x) ++ [(s.1, !s.2)] := by
  cases p with
  | nil => exact absurd rfl hxr
  | @cons _ y _ h q =>
    have hy : y = parent x := by
      have h1 := hpar (0 + 1)
      rwa [Walk.getVert_cons_succ, Walk.getVert_zero, Function.iterate_succ_apply,
        Function.iterate_zero_apply] at h1
    subst hy
    have hq : ∀ j, q.getVert j = parent^[j] (parent x) := fun j ↦ by
      have h1 := hpar (j + 1)
      rwa [Walk.getVert_cons_succ, Function.iterate_succ_apply] at h1
    have h2 : stepTarget (Pi.single · 1) (parent x) (adjStep (Hom.id.map_adj h.symm)) = x :=
      stepTarget_adjStep _
    have hstep : adjStep (Hom.id.map_adj h.symm) = (s.1, !s.2) :=
      stepTarget_single_injective (parent x) (h2.trans (by rw [← hs, stepTarget_stepTarget_not]))
    rw [rootWord_eq hp hpar, rootWord_eq hp.of_cons hq, Walk.reverse_cons, walkWord_append,
      walkWord_cons, walkWord_nil, hstep]

end RootWord

end LatticeGauge
