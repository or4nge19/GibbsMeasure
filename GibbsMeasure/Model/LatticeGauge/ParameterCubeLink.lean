/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ParameterCube
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.CubeWallGraph

/-!
# Linked parameter cubes and the connectivity of the cubes met by a path

MBM1 §5 and NLM1 prop:rgnl-finite-locality: "for each photon parameter kind, take components
linked by shared lattice sites". On the torus `(ℤ/n)^ι` with the parameter cubes of half-side `s`
about the cube centres `s c + ⌊s/2⌋`, `c ∈ (ℤ/K)^ι`, `n = s K` (`InParamCube`):

* `LatticeGauge.paramLinkGraph`: two parameter cubes are linked when they share a site;
* `LatticeGauge.exists_inParamCube_add_single`: two neighbouring sites lie in a common parameter
  cube;
* `LatticeGauge.preconnected_induce_paramCubesMeeting`: the parameter cubes met by a set of sites
  on which the face graph of the sites is preconnected form a linked-preconnected set;
* `LatticeGauge.preconnected_induce_straightSegment`, `preconnected_induce_rectilinearPath`: the
  straight segments and the rectilinear paths are preconnected for the face graph of the sites,
  and the path runs from `p` (`mem_rectilinearPath_self`) to `p + w`
  (`add_mem_rectilinearPath`).

These give the component restriction of the weakened photon kernels
(`Abelian/LineWeakenedLink`): a weakening product over the cubes met by a path only reads the
parameters of the linked component of its first cube.

## References

* MBM1 (*Maxwell block analysis*), §5, the weakened families and their component restriction.
* NLM1 (*The nonlinear renormalization step*), §5.2, Proposition 5.3 `prop:rgnl-finite-locality`.
-/

@[expose] public section

open Finset Function

namespace LatticeGauge

section Link

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n s K : ℕ}

variable (ι n s K) in
/-- **The link graph of the parameter cubes** (MBM1 §5, NLM1 prop:rgnl-finite-locality): two
parameter cubes of half-side `s` are linked when they share a site of `(ℤ/n)^ι`. -/
def paramLinkGraph : SimpleGraph (ι → ZMod K) where
  Adj c c' := c ≠ c' ∧ ∃ x : ι → ZMod n, InParamCube s c x ∧ InParamCube s c' x
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hx ↦ ⟨hx.2, hx.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- **A site and its successor lie in the parameter cube of the lower corner**: on `ℤ/n`,
`n = s K`, the corner `⌊v / s⌋` is within `s` of `v` and of `v + 1`. -/
theorem circleDist_add_sub_cubeCorner_le [NeZero n] (hn : s * K = n) (hs : 0 < s) (v : ZMod n)
    {t : ℕ} (ht : t ≤ 1) :
    circleDist (v + (t : ZMod n) - cubeCorner s n (((v.val / s : ℕ) : ZMod K))) ≤ s := by
  have hK : v.val / s < K :=
    (Nat.div_lt_iff_lt_mul hs).2 (by rw [mul_comm, hn]; exact ZMod.val_lt v)
  have hc : cubeCorner s n (((v.val / s : ℕ) : ZMod K)) = ((s * (v.val / s) : ℕ) : ZMod n) := by
    rw [cubeCorner, ZMod.val_natCast, Nat.mod_eq_of_lt hK]
  have hv : v = ((s * (v.val / s) + v.val % s : ℕ) : ZMod n) := by
    rw [Nat.div_add_mod, ZMod.natCast_zmod_val]
  have hr : v.val % s < s := Nat.mod_lt _ hs
  rw [hc]
  generalize v.val / s = a at hv
  generalize v.val % s = r at hv hr
  rw [hv]
  have h : ((((r + t : ℕ) : ℤ)) : ZMod n) =
      ((s * a + r : ℕ) : ZMod n) + (t : ZMod n) - ((s * a : ℕ) : ZMod n) := by
    push_cast
    ring
  have := natAbs_valMinAbs_le_of_intCast_eq h
  rw [circleDist]
  omega

omit [Fintype ι] in
/-- **Neighbouring sites share a parameter cube**: `x` and `x + e_μ` lie in the parameter cube of
`⌊(x - ⌊s/2⌋) / s⌋`. -/
theorem exists_inParamCube_add_single [NeZero n] (hn : s * K = n) (hs : 0 < s)
    (x : ι → ZMod n) (μ : ι) :
    ∃ c : ι → ZMod K, InParamCube s c x ∧ InParamCube s c (x + Pi.single μ 1) := by
  set h₀ : ZMod n := ((s / 2 : ℕ) : ZMod n)
  refine ⟨fun ν ↦ (((x ν - h₀).val / s : ℕ) : ZMod K), inParamCube_iff_sub.2 fun ν ↦ ?_,
    inParamCube_iff_sub.2 fun ν ↦ ?_⟩
  · simpa using circleDist_add_sub_cubeCorner_le (K := K) hn hs (x ν - h₀) (t := 0) (by omega)
  · by_cases hν : ν = μ
    · subst hν
      have h := circleDist_add_sub_cubeCorner_le (K := K) hn hs (x ν - h₀) (t := 1) le_rfl
      rw [Nat.cast_one, sub_add_eq_add_sub] at h
      simpa using h
    · simpa [hν] using
        circleDist_add_sub_cubeCorner_le (K := K) hn hs (x ν - h₀) (t := 0) (by omega)

omit [Fintype ι] in
/-- **Sites adjacent in the face graph share a parameter cube.** -/
theorem exists_inParamCube_of_adj [NeZero n] (hn : s * K = n) (hs : 0 < s) {x x' : ι → ZMod n}
    (h : (SimpleGraph.cubeWallGraph ι (ZMod n)).Adj x x') :
    ∃ c : ι → ZMod K, InParamCube s c x ∧ InParamCube s c x' := by
  obtain ⟨-, μ, hμ | hμ⟩ := SimpleGraph.cubeWallGraph_adj_iff.1 h
  · rw [← hμ]
    exact exists_inParamCube_add_single hn hs x μ
  · rw [hμ]
    obtain ⟨c, h1, h2⟩ := exists_inParamCube_add_single (K := K) hn hs x' μ
    exact ⟨c, h2, h1⟩

/-- **The parameter cubes met by a connected set of sites are linked-connected**: if the face
graph of the sites is preconnected on `S`, the link graph is preconnected on the parameter cubes
meeting `S`. -/
theorem preconnected_induce_paramCubesMeeting [NeZero n] [NeZero K] (hn : s * K = n)
    (hs : 0 < s) {S : Finset (ι → ZMod n)}
    (hS : ((SimpleGraph.cubeWallGraph ι (ZMod n)).induce (S : Set (ι → ZMod n))).Preconnected) :
    ((paramLinkGraph ι n s K).induce
      (paramCubesMeeting s K S : Set (ι → ZMod K))).Preconnected := by
  set T : Set (ι → ZMod K) := (paramCubesMeeting s K S : Set (ι → ZMod K))
  set H := (paramLinkGraph ι n s K).induce T
  have hshare : ∀ (a a' : T) (x : ι → ZMod n), InParamCube s a.1 x → InParamCube s a'.1 x →
      H.Reachable a a' := by
    intro a a' x ha ha'
    by_cases haa : a = a'
    · rw [haa]
    · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.2
        ⟨fun h ↦ haa (Subtype.ext h), x, ha, ha'⟩)
  have hwalk : ∀ (u v : (S : Set (ι → ZMod n)))
      (_ : ((SimpleGraph.cubeWallGraph ι (ZMod n)).induce (S : Set (ι → ZMod n))).Walk u v)
      (a a' : T), InParamCube s a.1 u.1 → InParamCube s a'.1 v.1 → H.Reachable a a' := by
    intro u v w
    induction w with
    | nil => exact fun a a' ha ha' ↦ hshare a a' _ ha ha'
    | @cons u y v hadj _ ih =>
      intro a a' ha ha'
      obtain ⟨c, hcu, hcy⟩ := exists_inParamCube_of_adj (K := K) hn hs
        (SimpleGraph.induce_adj.1 hadj)
      have hcT : c ∈ T := mem_paramCubesMeeting.2 ⟨y.1, y.2, hcy⟩
      exact (hshare a ⟨c, hcT⟩ u.1 ha hcu).trans (ih ⟨c, hcT⟩ a' hcy ha')
  intro a a'
  obtain ⟨x, hx, hax⟩ := mem_paramCubesMeeting.1 (show a.1 ∈ paramCubesMeeting s K S from a.2)
  obtain ⟨x', hx', hax'⟩ :=
    mem_paramCubesMeeting.1 (show a'.1 ∈ paramCubesMeeting s K S from a'.2)
  obtain ⟨w⟩ := hS ⟨x, hx⟩ ⟨x', hx'⟩
  exact hwalk _ _ w a a' hax hax'

end Link

section Path

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [Fintype ι] in
/-- A site and its successor along `μ` are reachable inside any set containing both. -/
theorem reachable_induce_add_single {S : Set (ι → ZMod n)} {x : ι → ZMod n} (μ : ι) (hx : x ∈ S)
    (hx' : x + Pi.single μ 1 ∈ S) :
    ((SimpleGraph.cubeWallGraph ι (ZMod n)).induce S).Reachable ⟨x, hx⟩
      ⟨x + Pi.single μ 1, hx'⟩ := by
  by_cases h : x = x + Pi.single μ 1
  · have e : (⟨x + Pi.single μ 1, hx'⟩ : S) = ⟨x, hx⟩ := Subtype.ext h.symm
    rw [e]
  · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.2
      (SimpleGraph.cubeWallGraph_adj_iff.2 ⟨h, μ, Or.inl rfl⟩))

theorem add_single_mem_straightSegment {y : ι → ZMod n} {μ : ι} {t j : ℤ} (h0 : min 0 t ≤ j)
    (h1 : j ≤ max 0 t) : y + Pi.single μ (j : ZMod n) ∈ straightSegment y μ t :=
  mem_image.2 ⟨j, mem_Icc.2 ⟨h0, h1⟩, rfl⟩

theorem mem_straightSegment_self (y : ι → ZMod n) (μ : ι) (t : ℤ) : y ∈ straightSegment y μ t := by
  simpa using add_single_mem_straightSegment (y := y) (μ := μ) (t := t) (j := 0) (min_le_left _ _)
    (le_max_left _ _)

theorem add_mem_straightSegment (y : ι → ZMod n) (μ : ι) (t : ℤ) :
    y + Pi.single μ (t : ZMod n) ∈ straightSegment y μ t :=
  add_single_mem_straightSegment (min_le_right _ _) (le_max_right _ _)

/-- **A straight segment is connected for the face graph of the sites.** -/
theorem preconnected_induce_straightSegment (y : ι → ZMod n) (μ : ι) (t : ℤ) :
    ((SimpleGraph.cubeWallGraph ι (ZMod n)).induce
      (straightSegment y μ t : Set (ι → ZMod n))).Preconnected := by
  set S : Set (ι → ZMod n) := (straightSegment y μ t : Set (ι → ZMod n))
  set H := (SimpleGraph.cubeWallGraph ι (ZMod n)).induce S
  have hmem : ∀ j : ℤ, min 0 t ≤ j → j ≤ max 0 t → y + Pi.single μ (j : ZMod n) ∈ S :=
    fun j h0 h1 ↦ add_single_mem_straightSegment h0 h1
  have hy : y ∈ S := mem_straightSegment_self y μ t
  have hstep : ∀ j : ℤ, ∀ (hj : y + Pi.single μ (j : ZMod n) ∈ S)
      (hj' : y + Pi.single μ ((j + 1 : ℤ) : ZMod n) ∈ S), H.Reachable ⟨_, hj⟩ ⟨_, hj'⟩ := by
    intro j hj hj'
    have e : y + Pi.single μ ((j + 1 : ℤ) : ZMod n) =
        y + Pi.single μ (j : ZMod n) + Pi.single μ 1 := by
      rw [add_assoc, ← Pi.single_add]
      push_cast
      rfl
    have h := reachable_induce_add_single μ hj (e ▸ hj')
    have e' : (⟨_, e ▸ hj'⟩ : S) = ⟨_, hj'⟩ := Subtype.ext e.symm
    rwa [e'] at h
  have hup : ∀ j : ℤ, 0 ≤ j → j ≤ max 0 t → ∀ h : y + Pi.single μ (j : ZMod n) ∈ S,
      H.Reachable ⟨y, hy⟩ ⟨_, h⟩ := by
    intro j hj0
    induction j, hj0 using Int.leInduction with
    | base =>
      intro _ h
      have e : (⟨_, h⟩ : S) = ⟨y, hy⟩ := Subtype.ext (by simp)
      rw [e]
    | succ j hj0 ih =>
      intro h1 h
      have hj : y + Pi.single μ (j : ZMod n) ∈ S := hmem j (by omega) (by omega)
      exact (ih (by omega) hj).trans (hstep j hj h)
  have hdown : ∀ j : ℤ, j ≤ 0 → min 0 t ≤ j → ∀ h : y + Pi.single μ (j : ZMod n) ∈ S,
      H.Reachable ⟨y, hy⟩ ⟨_, h⟩ := by
    intro j hj0
    induction j, hj0 using Int.leInductionDown with
    | base =>
      intro _ h
      have e : (⟨_, h⟩ : S) = ⟨y, hy⟩ := Subtype.ext (by simp)
      rw [e]
    | pred j hj0 ih =>
      intro h0 h
      have hj : y + Pi.single μ (j : ZMod n) ∈ S := hmem j (by omega) (by omega)
      have hj1 : y + Pi.single μ (((j - 1 : ℤ) + 1 : ℤ) : ZMod n) ∈ S := by simpa using hj
      have hs := hstep (j - 1) h hj1
      have e : (⟨_, hj1⟩ : S) = ⟨_, hj⟩ :=
        Subtype.ext (congrArg (fun k : ℤ ↦ y + Pi.single μ (k : ZMod n)) (sub_add_cancel j 1))
      rw [e] at hs
      exact (ih (by omega) hj).trans hs.symm
  have hall : ∀ v : S, H.Reachable ⟨y, hy⟩ v := by
    rintro ⟨v, hv⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.1 (show v ∈ straightSegment y μ t from hv)
    rw [mem_Icc] at hj
    rcases le_total 0 j with h | h
    · exact hup j h hj.2 hv
    · exact hdown j h hj.1 hv
  exact fun u v ↦ (hall u).symm.trans (hall v)

end Path

section RectilinearPath

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ}

omit [Fintype ι] in
theorem pathCorner_eq_self {p : ι → ZMod n} {w : ι → ℤ} {μ : ι} (h : ∀ ν, ¬ ν < μ) :
    pathCorner p w μ = p := by
  funext ν
  simp [pathCorner, h ν]

omit [Fintype ι] in
/-- **Consecutive corners of a rectilinear path**: if `ν` is the largest direction before `μ`, the
corner before the segment along `μ` is the end of the segment along `ν`. -/
theorem pathCorner_eq_add_single {p : ι → ZMod n} {w : ι → ℤ} {ν μ : ι} (hνμ : ν < μ)
    (hmax : ∀ κ < μ, κ ≤ ν) :
    pathCorner p w μ = pathCorner p w ν + Pi.single ν (w ν : ZMod n) := by
  funext κ
  simp only [pathCorner, Pi.add_apply, Pi.single_apply]
  by_cases h1 : κ < μ
  · rcases (hmax κ h1).lt_or_eq with h3 | h3
    · simp [h1, h3, h3.ne]
    · subst h3
      simp [h1]
  · have h2 : ¬ κ < ν := fun h ↦ h1 (h.trans hνμ)
    have h3 : κ ≠ ν := fun h ↦ h1 (h ▸ hνμ)
    simp [h1, h2, h3]

theorem straightSegment_subset_rectilinearPath (p : ι → ZMod n) (w : ι → ℤ) (μ : ι) :
    straightSegment (pathCorner p w μ) μ (w μ) ⊆ rectilinearPath p w :=
  fun _ hx ↦ mem_biUnion.2 ⟨μ, mem_univ _, hx⟩

/-- **A rectilinear path starts at `p`.** -/
theorem mem_rectilinearPath_self [Nonempty ι] (p : ι → ZMod n) (w : ι → ℤ) :
    p ∈ rectilinearPath p w := by
  set μ := univ.min' (univ_nonempty (α := ι))
  have hμ : ∀ ν, ¬ ν < μ := fun ν h ↦ not_lt.2 (min'_le _ _ (mem_univ ν)) h
  refine straightSegment_subset_rectilinearPath p w μ ?_
  rw [pathCorner_eq_self hμ]
  exact mem_straightSegment_self p μ (w μ)

/-- **A rectilinear path ends at `p + w`.** -/
theorem add_mem_rectilinearPath [Nonempty ι] (p : ι → ZMod n) (w : ι → ℤ) :
    p + (fun ν ↦ (w ν : ZMod n)) ∈ rectilinearPath p w := by
  set μ := univ.max' (univ_nonempty (α := ι))
  have hμ : ∀ ν, ν ≤ μ := fun ν ↦ le_max' _ _ (mem_univ ν)
  refine straightSegment_subset_rectilinearPath p w μ ?_
  have e : p + (fun ν ↦ (w ν : ZMod n)) = pathCorner p w μ + Pi.single μ (w μ : ZMod n) := by
    funext κ
    simp only [pathCorner, Pi.add_apply, Pi.single_apply]
    rcases (hμ κ).lt_or_eq with h | h
    · simp [h, h.ne]
    · subst h
      simp
  rw [e]
  exact add_mem_straightSegment _ μ (w μ)

/-- **A rectilinear path is connected for the face graph of the sites.** -/
theorem preconnected_induce_rectilinearPath (p : ι → ZMod n) (w : ι → ℤ) :
    ((SimpleGraph.cubeWallGraph ι (ZMod n)).induce
      (rectilinearPath p w : Set (ι → ZMod n))).Preconnected := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rintro ⟨u, hu⟩
    have : rectilinearPath p w = ∅ := by simp [rectilinearPath]
    simp [this] at hu
  set P : Set (ι → ZMod n) := (rectilinearPath p w : Set (ι → ZMod n))
  set H := (SimpleGraph.cubeWallGraph ι (ZMod n)).induce P
  have hp : p ∈ P := mem_rectilinearPath_self p w
  have hseg : ∀ μ (a b : ι → ZMod n) (ha : a ∈ straightSegment (pathCorner p w μ) μ (w μ))
      (hb : b ∈ straightSegment (pathCorner p w μ) μ (w μ)),
      H.Reachable ⟨a, straightSegment_subset_rectilinearPath p w μ ha⟩
        ⟨b, straightSegment_subset_rectilinearPath p w μ hb⟩ := fun μ a b ha hb ↦
    (preconnected_induce_straightSegment (pathCorner p w μ) μ (w μ) ⟨a, ha⟩ ⟨b, hb⟩).map
      (SimpleGraph.induceHomOfLE _ (by
        intro x hx
        exact straightSegment_subset_rectilinearPath p w μ hx)).toHom
  have hcorner : ∀ μ, H.Reachable ⟨p, hp⟩ ⟨pathCorner p w μ,
      straightSegment_subset_rectilinearPath p w μ (mem_straightSegment_self _ μ _)⟩ := by
    intro μ
    induction μ using WellFoundedLT.induction with
    | _ μ ih =>
      by_cases h : ∃ ν, ν < μ
      · have hne : (univ.filter (· < μ)).Nonempty := by
          obtain ⟨ν, hν⟩ := h
          exact ⟨ν, mem_filter.2 ⟨mem_univ _, hν⟩⟩
        set ν := (univ.filter (· < μ)).max' hne
        have hνμ : ν < μ := (mem_filter.1 (max'_mem _ hne)).2
        have hmax : ∀ κ < μ, κ ≤ ν := fun κ hκ ↦
          le_max' (univ.filter (· < μ)) κ (mem_filter.2 ⟨mem_univ _, hκ⟩)
        have hend := hseg ν _ _ (mem_straightSegment_self (pathCorner p w ν) ν (w ν))
          (add_mem_straightSegment (pathCorner p w ν) ν (w ν))
        have e : (⟨pathCorner p w ν + Pi.single ν (w ν : ZMod n),
            straightSegment_subset_rectilinearPath p w ν (add_mem_straightSegment _ ν _)⟩ : P) =
            ⟨pathCorner p w μ, straightSegment_subset_rectilinearPath p w μ
              (mem_straightSegment_self _ μ _)⟩ :=
          Subtype.ext (pathCorner_eq_add_single hνμ hmax).symm
        rw [e] at hend
        exact (ih ν hνμ).trans hend
      · push Not at h
        have e : (⟨pathCorner p w μ, straightSegment_subset_rectilinearPath p w μ
            (mem_straightSegment_self _ μ _)⟩ : P) = ⟨p, hp⟩ :=
          Subtype.ext (pathCorner_eq_self fun ν ↦ not_lt.2 (h ν))
        rw [e]
  have hall : ∀ v : P, H.Reachable ⟨p, hp⟩ v := by
    rintro ⟨v, hv⟩
    obtain ⟨μ, -, hμ⟩ := mem_biUnion.1 (show v ∈ rectilinearPath p w from hv)
    exact (hcorner μ).trans (hseg μ _ _ (mem_straightSegment_self _ μ _) hμ)
  exact fun u v ↦ (hall u).symm.trans (hall v)

end RectilinearPath

end LatticeGauge
