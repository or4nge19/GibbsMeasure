/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroProjectedVertex
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakeningCellsLift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantZeroFlat
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationRecovery
public import GibbsMeasure.Mathlib.Algebra.Module.FunLeftSingle
public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDistReduce

/-!
# The lift data of the level-zero comparison from the flat common lift

The common lift of QED3.tex 31a47c5, prop:rgcov-common-lifts (l.13070–13088: "to lift an index,
place one support point in the chosen lift; each other point has its prescribed representative
there"), as maps between the smaller torus `T` and the top torus `T + 1`, built from a finite set
`Ỹ` of covering cubes and a finite set `B` of covering sites on which the reduction to `T` is
injective (the data of `Extraction.AgreeOnFlat`).

* `OddCover.copyLift`: the section of the reduction `(ℤ/K)³ → (ℤ/K₁)³` lifting the reduction of
  `Ỹ` into its copy; it is injective on the whole torus and is the identity of the lift on `Ỹ`
  (`OddCover.copyLift_latticeProj`). At the cubes (`Ỹ`) it is the cube map `f`, at the sites
  (`B`) the site map of `e`.
* `Polymer.paramCopyLift`: the section of the reduction of the weakening parameters lifting the
  parameters with their cells in the reduction of `Ỹ` to the unique lift with its cells in the
  copy (`Polymer.eq_of_weakeningCells_subset_image`); its cells are the cube lifts of the cells
  (`Polymer.weakeningCells_paramCopyLift`).
* `Extraction.copySign`, `Extraction.copyLegMap`, `Extraction.copySpinorMap`,
  `Extraction.copyAlgMap`: the signed generator map `Φ`, the pullback along the reduction of the
  legs weighted by `σ_T σ_{T+1}` of the `B`-lift of the first site (the antiperiodic signs of
  `coverGenMap`) and zero off the copy; `Extraction.copyAlgMap_map_inr` (`Φ ∘ map inr =
  map inr ∘ φ`), `Extraction.copyLegMap_gen_inl`, `Extraction.copyLegMap_gen_pairGen`.
* `map_levelZeroFirstFamily_projectedFluctuationFamily_image_copyLift` and
  `map_levelZeroLocalInteraction_copyLift`: the first-family input `hV` and the mass input `hI`
  of `map_levelZeroFiniteActivity_image` (proof of thm:rgcov-step-comparison l.13245–13288 at
  `k = 0`) at these lifts, with no lift premise: the remaining hypotheses are the admissible
  span of `Ỹ` (flat polymers, l.13060–13068), the injectivity of the reduction on `B` with the
  sites over the cubes within one of `Ỹ` in `B`, and the agreement of the photon coordinates
  over the copy (the common photon field, l.13271–13274).

NOT HERE, PROVED IN LATER FILES: the geometry of the localizations (`h𝒳`, `hP₀`, `hP` of
`map_levelZeroFiniteActivity_image`) is `Extraction.filter_connectedPolymers_image_copyLift`,
`Extraction.filter_weakeningCells_subset_image_copyLift` and
`Extraction.filter_powerset_image_paramCopyLift` (`LevelZeroCommonLiftActivity`); the shift input
`hW` (the rows of `W_0^#` at the two seams) is proved at the chamber data through its column form,
`copySpinorMap_pairMap_levelZeroFluctuationField_chamber` (`LevelZeroCommonLiftColumns`); the
finite activity at the chamber is
`map_levelZeroFiniteActivity_projectedFluctuationFamily_copyLift_chamber` (same file), and its
passage to the local terms of the two logarithms is
`copyAlgMap_val_liftContinuous_levelZeroFiniteActivity_chamber` (`LevelZeroCommonLiftLocalTerm`).
NARROWER THAN THE PRINT: the photon family only.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace LatticeGauge

/-- **The corner of a cube reduces to the corner of the reduced cube**: for `K ∣ K'`, the
reduction modulo `s K` of the corner `s a` of the cube `a` of `(ℤ/K')` is the corner of the
reduction of `a`. -/
theorem castHom_cubeCorner {s K K' : ℕ} [NeZero K'] (hK : K ∣ K') (a : ZMod K') :
    ZMod.castHom (mul_dvd_mul_left s hK) (ZMod (s * K)) (cubeCorner s (s * K') a) =
      cubeCorner s (s * K) (ZMod.castHom hK (ZMod K) a) := by
  simp only [cubeCorner]
  rw [map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast,
    ZMod.natCast_eq_natCast_iff', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]

end LatticeGauge

namespace AbelianGauge

namespace OddCover

/-! ### The lift of a torus into the copy of a finite covering set -/

/-- **The lift into the copy of `Ỹ`** (QED3.tex 31a47c5 prop:rgcov-common-lifts l.13070–13088):
the section `invFunOn` of the reduction `(ℤ/K)³ → (ℤ/K₁)³`, `K₁ ∣ K`, on the points that lie in
the copy `pr_K Ỹ` whenever their reduction lies in `pr_{K₁} Ỹ`. -/
noncomputable def copyLift {K₁ K : ℕ} (hK : K₁ ∣ K) (Yt : Finset (Fin 3 → ℤ)) :
    (Fin 3 → ZMod K₁) → Fin 3 → ZMod K :=
  Function.invFunOn (torusReduce (Fin 3) hK)
    {c | torusReduce (Fin 3) hK c ∈ Yt.image (latticeProj K₁) → c ∈ Yt.image (latticeProj K)}

theorem exists_mem_copyLift_set {K₁ K : ℕ} [NeZero K₁] (hK : K₁ ∣ K) (Yt : Finset (Fin 3 → ℤ))
    (c : Fin 3 → ZMod K₁) :
    ∃ a ∈ {c | torusReduce (Fin 3) hK c ∈ Yt.image (latticeProj K₁) →
      c ∈ Yt.image (latticeProj K)}, torusReduce (Fin 3) hK a = c := by
  by_cases hc : c ∈ Yt.image (latticeProj K₁)
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hc
    refine ⟨latticeProj K y, ?_, torusReduce_latticeProj hK y⟩
    intro _
    exact mem_image_of_mem _ hy
  · obtain ⟨a, ha⟩ := torusReduce_surjective hK c
    refine ⟨a, ?_, ha⟩
    intro h'
    rw [ha] at h'
    exact absurd h' hc

/-- **The lift is a section that lands in the copy**: its reduction is the identity, and it maps
the reduction of `Ỹ` into the copy of `Ỹ`. -/
theorem copyLift_spec {K₁ K : ℕ} [NeZero K₁] (hK : K₁ ∣ K) (Yt : Finset (Fin 3 → ℤ))
    (c : Fin 3 → ZMod K₁) :
    torusReduce (Fin 3) hK (copyLift hK Yt c) = c ∧
      (c ∈ Yt.image (latticeProj K₁) → copyLift hK Yt c ∈ Yt.image (latticeProj K)) := by
  have h := Function.invFunOn_pos (exists_mem_copyLift_set hK Yt c)
  have h2 : torusReduce (Fin 3) hK (copyLift hK Yt c) = c := h.2
  have h1 : torusReduce (Fin 3) hK (copyLift hK Yt c) ∈ Yt.image (latticeProj K₁) →
      copyLift hK Yt c ∈ Yt.image (latticeProj K) := h.1
  exact ⟨h2, fun hc ↦ h1 (by rw [h2]; exact hc)⟩

theorem torusReduce_copyLift {K₁ K : ℕ} [NeZero K₁] (hK : K₁ ∣ K) (Yt : Finset (Fin 3 → ℤ))
    (c : Fin 3 → ZMod K₁) : torusReduce (Fin 3) hK (copyLift hK Yt c) = c :=
  (copyLift_spec hK Yt c).1

/-- **The lift is injective on the whole torus** (it is a section of the reduction). -/
theorem copyLift_injective {K₁ K : ℕ} [NeZero K₁] (hK : K₁ ∣ K) (Yt : Finset (Fin 3 → ℤ)) :
    Function.Injective (copyLift hK Yt) :=
  Function.LeftInverse.injective (torusReduce_copyLift hK Yt)

/-- **The reduction is injective on the copy** of a set on which the reduction to `(ℤ/K₁)³` is
injective. -/
theorem injOn_torusReduce_image_latticeProj {K₁ K : ℕ} (hK : K₁ ∣ K) {Yt : Finset (Fin 3 → ℤ)}
    (hinj : Set.InjOn (latticeProj K₁) (Yt : Set (Fin 3 → ℤ))) :
    Set.InjOn (torusReduce (Fin 3) hK) (Yt.image (latticeProj K) : Set (Fin 3 → ZMod K)) := by
  intro a ha b hb hab
  obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_coe.1 ha)
  obtain ⟨y', hy', rfl⟩ := mem_image.1 (mem_coe.1 hb)
  rw [torusReduce_latticeProj, torusReduce_latticeProj] at hab
  rw [hinj (mem_coe.2 hy) (mem_coe.2 hy') hab]

/-- **The lift is the identity of the common lift on `Ỹ`**: `pr_{K₁} y ↦ pr_K y`. -/
theorem copyLift_latticeProj {K₁ K : ℕ} [NeZero K₁] (hK : K₁ ∣ K) {Yt : Finset (Fin 3 → ℤ)}
    (hinj : Set.InjOn (latticeProj K₁) (Yt : Set (Fin 3 → ℤ))) {y : Fin 3 → ℤ} (hy : y ∈ Yt) :
    copyLift hK Yt (latticeProj K₁ y) = latticeProj K y := by
  obtain ⟨h1, h2⟩ := copyLift_spec hK Yt (latticeProj K₁ y)
  refine injOn_torusReduce_image_latticeProj hK hinj (mem_coe.2 (h2 (mem_image_of_mem _ hy)))
    (mem_coe.2 (mem_image_of_mem _ hy)) ?_
  rw [h1, torusReduce_latticeProj]

/-- **A point of the copy is the lift of its reduction.** -/
theorem eq_copyLift_of_mem {K₁ K : ℕ} [NeZero K₁] (hK : K₁ ∣ K) {Yt : Finset (Fin 3 → ℤ)}
    (hinj : Set.InjOn (latticeProj K₁) (Yt : Set (Fin 3 → ℤ))) {a : Fin 3 → ZMod K}
    (ha : a ∈ Yt.image (latticeProj K)) : a = copyLift hK Yt (torusReduce (Fin 3) hK a) := by
  obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
  rw [torusReduce_latticeProj, copyLift_latticeProj hK hinj hy]

/-- **A set of span less than `K₁` reduces injectively** to `(ℤ/K₁)³`. -/
theorem injOn_latticeProj_of_span {K₁ : ℕ} {Yt : Finset (Fin 3 → ℤ)}
    (hspan : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, y μ - y' μ < K₁) :
    Set.InjOn (latticeProj K₁) (Yt : Set (Fin 3 → ℤ)) := by
  intro y hy y' hy' h
  funext μ
  have h1 : ((y μ : ℤ) : ZMod K₁) = ((y' μ : ℤ) : ZMod K₁) := congrFun h μ
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have ha := hspan y (mem_coe.1 hy) y' (mem_coe.1 hy') μ
  have hb := hspan y' (mem_coe.1 hy') y (mem_coe.1 hy) μ
  have h0 := Int.eq_zero_of_abs_lt_dvd ⟨k, hk⟩ (abs_lt.2 ⟨by linarith, by linarith⟩)
  linarith

/-- The admissible span of `Ỹ` (margin `2L + 1` below `L K'`) gives injectivity on the cubes. -/
theorem injOn_latticeProj_of_admissible {L K' : ℕ} {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ)) :
    Set.InjOn (latticeProj (L * K')) (Yt : Set (Fin 3 → ℤ)) :=
  injOn_latticeProj_of_span fun y hy y' hy' μ ↦ by
    have h1 := hadm y hy y' hy' μ
    have h0 : (0 : ℤ) ≤ ((2 * L + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
    linarith

/-- The reduction to a divisor-side torus is injective where the reduction to a smaller one is. -/
theorem injOn_latticeProj_of_dvd {N₁ N₂ : ℕ} (hN : N₁ ∣ N₂) {B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ))) :
    Set.InjOn (latticeProj N₂) (B : Set (Fin 3 → ℤ)) := fun z hz z' hz' h ↦
  hB hz hz' (by rw [← torusReduce_latticeProj hN, h, torusReduce_latticeProj hN])

end OddCover

namespace Polymer

open OddCover

/-! ### The lift of the weakening parameters into the copy -/

/-- The home cell of a photon reconstruction parameter is its label. -/
theorem weakeningHome_inl_inl {n K L : ℕ} [NeZero n] (c : Fin 3 → ZMod n) :
    weakeningHome L (Sum.inl (Sum.inl c) :
      ((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n)) = c := by
  funext μ
  simp [weakeningHome, cubeCorner]

/-- **The home cell of a reduced parameter is the reduction of the home cell.** -/
theorem torusReduce_weakeningHome {L K K' : ℕ} [NeZero L] [NeZero K] [NeZero K'] (hK : K ∣ K')
    (q : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))) :
    torusReduce (Fin 3) (mul_dvd_mul_left L hK) (weakeningHome L q) =
      weakeningHome L (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L hK))
        (torusReduce (Fin 3) hK)) (torusReduce (Fin 3) (mul_dvd_mul_left L hK)) q) := by
  rcases q with (c | c) | c
  · simp only [Sum.map_inl, weakeningHome_inl_inl]
  · funext μ
    simp only [weakeningHome, Sum.map_inl, Sum.map_inr, torusReduce_apply, map_add,
      map_natCast]
    rw [castHom_cubeCorner hK]
  · rfl

/-- **Every cell of a reduced parameter is the reduction of a cell of the parameter** (the
reverse of `torusReduce_mem_weakeningCells`), for `n ∣ n'`, `K ∣ K'` and `L K = n`. -/
theorem exists_mem_weakeningCells_torusReduce_eq {n n' K K' L : ℕ} [NeZero n] [NeZero n']
    [NeZero K'] (hn : n ∣ n') (hK : K ∣ K') (hLK : L * K = n)
    {q : ((Fin 3 → ZMod n') ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod n')} {d : Fin 3 → ZMod n}
    (hd : d ∈ weakeningCells L (Sum.map (Sum.map (torusReduce (Fin 3) hn)
      (torusReduce (Fin 3) hK)) (torusReduce (Fin 3) hn) q)) :
    ∃ u ∈ weakeningCells L q, torusReduce (Fin 3) hn u = d := by
  rcases q with (c | c) | c
  · simp only [weakeningCells, Sum.map_inl, mem_filter, mem_univ, true_and] at hd
    obtain ⟨u, hu, hu'⟩ := OddCover.exists_torusReduce_eq_of_inParamCube_torusReduce hn hn
      (one_mul n) hd
    exact ⟨u, by simpa only [weakeningCells, mem_filter, mem_univ, true_and] using hu', hu⟩
  · simp only [weakeningCells, Sum.map_inl, Sum.map_inr, mem_filter, mem_univ, true_and] at hd
    obtain ⟨u, hu, hu'⟩ := OddCover.exists_torusReduce_eq_of_inParamCube_torusReduce hn hK hLK hd
    exact ⟨u, by simpa only [weakeningCells, mem_filter, mem_univ, true_and] using hu', hu⟩
  · simp only [weakeningCells, Sum.map_inr, mem_singleton] at hd
    exact ⟨c, mem_singleton_self c, hd.symm⟩

/-- **The lift of the weakening parameters into the copy of `Ỹ`** (QED3.tex 31a47c5
prop:rgcov-common-lifts l.13070–13088, "linked parameter cubes"): the section `invFunOn` of the
reduction of the labels on the parameters whose cells lie in the copy `pr_{L K''} Ỹ` whenever the
cells of their reduction lie in `pr_{L K'} Ỹ`. -/
noncomputable def paramCopyLift (L : ℕ) {K' K'' : ℕ} [NeZero L] [NeZero K'] [NeZero K'']
    (h : K' ∣ K'') (Yt : Finset (Fin 3 → ℤ)) :
    ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')) →
      ((Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'')) ⊕ (Fin 3 → ZMod (L * K'')) :=
  Function.invFunOn (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
      (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)))
    {q | weakeningCells L (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
        (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) q) ⊆
          Yt.image (latticeProj (L * K')) →
      weakeningCells L q ⊆ Yt.image (latticeProj (L * K''))}

theorem exists_mem_paramCopyLift_set {L K' K'' : ℕ} [NeZero L] [NeZero K'] [NeZero K'']
    (h : K' ∣ K'') {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    (b : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))) :
    ∃ q ∈ {q | weakeningCells L (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
        (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) q) ⊆
          Yt.image (latticeProj (L * K')) →
      weakeningCells L q ⊆ Yt.image (latticeProj (L * K''))},
      Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h)) (torusReduce (Fin 3) h))
        (torusReduce (Fin 3) (mul_dvd_mul_left L h)) q = b := by
  by_cases hb : weakeningCells L b ⊆ Yt.image (latticeProj (L * K'))
  · obtain ⟨y, hy, hyb⟩ := mem_image.1 (hb (weakeningHome_mem_weakeningCells b))
    have hd : torusReduce (Fin 3) (mul_dvd_mul_left L h) (latticeProj (L * K'') y) ∈
        weakeningCells L b := by
      rw [torusReduce_latticeProj, hyb]
      exact weakeningHome_mem_weakeningCells b
    obtain ⟨q, hq, hu⟩ := exists_torusReduce_eq_mem_weakeningCells (mul_dvd_mul_left L h) h rfl
      rfl hd
    refine ⟨q, ?_, hq⟩
    intro _
    refine weakeningCells_subset_image_latticeProj_of_adj h hadm ?_ hu (mem_image_of_mem _ hy)
      (Or.inl rfl)
    rw [hq]
    exact hb
  · obtain ⟨q, hq⟩ := ((torusReduce_surjective (mul_dvd_mul_left L h)).sumMap
      (torusReduce_surjective h)).sumMap (torusReduce_surjective (mul_dvd_mul_left L h)) b
    refine ⟨q, ?_, hq⟩
    intro h'
    rw [hq] at h'
    exact absurd h' hb

/-- **The parameter lift is a section that lands in the copy**: the reduction of the lift of `b` is
`b`, and when the cells of `b` lie in the reduction of `Ỹ` the cells of its lift lie in the copy. -/
theorem paramCopyLift_spec {L K' K'' : ℕ} [NeZero L] [NeZero K'] [NeZero K''] (h : K' ∣ K'')
    {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    (b : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))) :
    Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h)) (torusReduce (Fin 3) h))
        (torusReduce (Fin 3) (mul_dvd_mul_left L h)) (paramCopyLift L h Yt b) = b ∧
      (weakeningCells L b ⊆ Yt.image (latticeProj (L * K')) →
        weakeningCells L (paramCopyLift L h Yt b) ⊆ Yt.image (latticeProj (L * K''))) := by
  have hp := Function.invFunOn_pos (exists_mem_paramCopyLift_set h hadm b)
  have h2 : Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
      (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h))
        (paramCopyLift L h Yt b) = b := hp.2
  have h1 : weakeningCells L (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
      (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h))
        (paramCopyLift L h Yt b)) ⊆ Yt.image (latticeProj (L * K')) →
      weakeningCells L (paramCopyLift L h Yt b) ⊆ Yt.image (latticeProj (L * K'')) := hp.1
  exact ⟨h2, fun hb ↦ h1 (by rw [h2]; exact hb)⟩

/-- **The parameter lift is injective on all parameters** (it is a section of the reduction). -/
theorem paramCopyLift_injective {L K' K'' : ℕ} [NeZero L] [NeZero K'] [NeZero K'']
    (h : K' ∣ K'') {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ)) :
    Function.Injective (paramCopyLift L h Yt) :=
  Function.LeftInverse.injective fun b ↦ (paramCopyLift_spec h hadm b).1

/-- **One lift with its cells in the copy** (QED3.tex 31a47c5 l.13077–13080, "a different period
would contradict this separation"): two parameters of the top torus with their cells in the copy
of `Ỹ` and the same reduction are equal; their home cells lie in the copy with one reduction
(`torusReduce_weakeningHome`), and the home cell determines the parameter within its kind
(`LatticeGauge.cubeCorner_add_injective`). -/
theorem eq_of_weakeningCells_subset_image {L K' K'' : ℕ} [NeZero L] [NeZero K'] [NeZero K'']
    (h : K' ∣ K'') {Yt : Finset (Fin 3 → ℤ)}
    (hinj : Set.InjOn (latticeProj (L * K')) (Yt : Set (Fin 3 → ℤ)))
    {q q' : ((Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'')) ⊕ (Fin 3 → ZMod (L * K''))}
    (hq : weakeningCells L q ⊆ Yt.image (latticeProj (L * K'')))
    (hq' : weakeningCells L q' ⊆ Yt.image (latticeProj (L * K'')))
    (he : Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h)) (torusReduce (Fin 3) h))
        (torusReduce (Fin 3) (mul_dvd_mul_left L h)) q =
      Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h)) (torusReduce (Fin 3) h))
        (torusReduce (Fin 3) (mul_dvd_mul_left L h)) q') : q = q' := by
  have hh : weakeningHome L q = weakeningHome L q' :=
    injOn_torusReduce_image_latticeProj (mul_dvd_mul_left L h) hinj
      (mem_coe.2 (hq (weakeningHome_mem_weakeningCells q)))
      (mem_coe.2 (hq' (weakeningHome_mem_weakeningCells q')))
      (by rw [torusReduce_weakeningHome h, torusReduce_weakeningHome h, he])
  rcases q with (c | c) | c <;> rcases q' with (c' | c') | c' <;>
    simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at he
  · rw [weakeningHome_inl_inl, weakeningHome_inl_inl] at hh
    rw [hh]
  · simp only [weakeningHome] at hh
    rw [cubeCorner_add_injective (K := K'') rfl (Nat.pos_of_ne_zero (NeZero.ne L)) hh]
  · simp only [weakeningHome] at hh
    rw [hh]

/-- **The cells of the lift of a parameter are the cube lifts of its cells**, for a parameter with
its cells in the reduction of `Ỹ`. -/
theorem weakeningCells_paramCopyLift {L K' K'' : ℕ} [NeZero L] [NeZero K'] [NeZero K'']
    (h : K' ∣ K'') {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    {c : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))}
    (hc : weakeningCells L c ⊆ Yt.image (latticeProj (L * K'))) :
    weakeningCells L (paramCopyLift L h Yt c) =
      (weakeningCells L c).image (copyLift (mul_dvd_mul_left L h) Yt) := by
  have hinj := injOn_latticeProj_of_admissible hadm
  obtain ⟨hr, hC⟩ := paramCopyLift_spec h hadm c
  have hgC := hC hc
  ext u
  rw [mem_image]
  constructor
  · intro hu
    have h1 := torusReduce_mem_weakeningCells (mul_dvd_mul_left L h) h rfl hu
    rw [hr] at h1
    exact ⟨_, h1, (eq_copyLift_of_mem (mul_dvd_mul_left L h) hinj (hgC hu)).symm⟩
  · rintro ⟨d, hd, rfl⟩
    rw [← hr] at hd
    obtain ⟨u, hu, hud⟩ := exists_mem_weakeningCells_torusReduce_eq (mul_dvd_mul_left L h) h rfl
      hd
    rw [← hud, ← eq_copyLift_of_mem (mul_dvd_mul_left L h) hinj (hgC hu)]
    exact hu

end Polymer

namespace Extraction

open OddCover

/-! ### The signed generator map of the common lift -/

/-- **The sign of a site of the copy** ([CV1, Proposition 5.1], the antiperiodic signs of
`coverGenMap` on the two tori): `σ_{N₁}(z) σ_{N₂}(z)` at the reduction to `(ℤ/N₂)³` of a site `z`
of `B`, and `0` off the copy of `B`. -/
noncomputable def copySign (N₁ N₂ : ℕ) (B : Finset (Fin 3 → ℤ)) (y : Fin 3 → ZMod N₂) : ℂ :=
  if y ∈ B.image (latticeProj N₂) then
    latticeFermionSign N₁ (Function.invFunOn (latticeProj N₂) (B : Set (Fin 3 → ℤ)) y) *
      latticeFermionSign N₂ (Function.invFunOn (latticeProj N₂) (B : Set (Fin 3 → ℤ)) y)
  else 0

theorem mem_of_copySign_ne_zero {N₁ N₂ : ℕ} {B : Finset (Fin 3 → ℤ)} {y : Fin 3 → ZMod N₂}
    (h : copySign N₁ N₂ B y ≠ 0) : y ∈ B.image (latticeProj N₂) := by
  by_contra hy
  exact h (by rw [copySign, ite_eq_right hy])

/-- The sign of a site of the copy squares to one. -/
theorem copySign_mul_self {N₁ N₂ : ℕ} {B : Finset (Fin 3 → ℤ)} {y : Fin 3 → ZMod N₂}
    (hy : y ∈ B.image (latticeProj N₂)) : copySign N₁ N₂ B y * copySign N₁ N₂ B y = 1 := by
  rw [copySign, ite_eq_left hy, mul_mul_mul_comm, latticeFermionSign_mul_self,
    latticeFermionSign_mul_self, mul_one]

/-- **The sign of the reduction of a site of `B`** is `σ_{N₁}(z) σ_{N₂}(z)`. -/
theorem copySign_latticeProj {N₁ N₂ : ℕ} {B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj N₂) (B : Set (Fin 3 → ℤ))) {z : Fin 3 → ℤ} (hz : z ∈ B) :
    copySign N₁ N₂ B (latticeProj N₂ z) = latticeFermionSign N₁ z * latticeFermionSign N₂ z := by
  have hinv : Function.invFunOn (latticeProj N₂) (B : Set (Fin 3 → ℤ)) (latticeProj N₂ z) = z :=
    hB (Function.invFunOn_apply_mem (f := latticeProj N₂) (mem_coe.2 hz)) (mem_coe.2 hz)
      (Function.invFunOn_apply_eq (f := latticeProj N₂) (mem_coe.2 hz))
  rw [copySign, ite_eq_left (mem_image_of_mem (latticeProj N₂) hz), hinv]

/-- **The signed generator map on the activity legs** (the torus-to-torus form of `ι_{X̃}` of
[CV1, Proposition 5.1]): the pullback along the reduction of the legs (sites reduced, labels,
spins and bars kept, a Hölder pair reduced through `HolderPair.ofSites`), weighted by the sign of
the first site (`copySign`, zero off the copy of `B`). -/
noncomputable def copyLegMap {N₁ N₂ : ℕ} (hN : N₁ ∣ N₂) (B : Finset (Fin 3 → ℤ)) (sc : ℕ)
    (s : Type*) : (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (ActivityLeg N₂ sc s ×ₗ Fin 2 → ℂ) :=
  LinearMap.mulLeft ℂ (fun g : ActivityLeg N₂ sc s ×ₗ Fin 2 ↦
      Sum.elim (fun a ↦ copySign N₁ N₂ B a.1.1) (fun p ↦ copySign N₁ N₂ B p.1.1.1.1)
        (ofLex g).1) ∘ₗ
    LinearMap.funLeft ℂ ℂ (fun g : ActivityLeg N₂ sc s ×ₗ Fin 2 ↦
      toLex (Sum.map (fun a : ChamberSite N₂ × s ↦ ((torusReduce (Fin 3) hN a.1.1, a.1.2), a.2))
        (fun p : HolderPair N₂ sc × s ↦
          (HolderPair.ofSites (sc := sc) (torusReduce (Fin 3) hN p.1.1.1.1, p.1.1.1.2)
            (torusReduce (Fin 3) hN p.1.1.2.1, p.1.1.2.2), p.2)) (ofLex g).1, (ofLex g).2))

/-- **The signed generator map on the chamber spinors**: the pullback along the reduction of the
sites, weighted by `copySign`. -/
noncomputable def copySpinorMap {N₁ N₂ : ℕ} (hN : N₁ ∣ N₂) (B : Finset (Fin 3 → ℤ))
    (s : Type*) :
    ((ChamberSite N₁ × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] ((ChamberSite N₂ × s) ×ₗ Fin 2 → ℂ) :=
  LinearMap.mulLeft ℂ (fun g : (ChamberSite N₂ × s) ×ₗ Fin 2 ↦
      copySign N₁ N₂ B (ofLex g).1.1.1) ∘ₗ
    LinearMap.funLeft ℂ ℂ (fun g : (ChamberSite N₂ × s) ×ₗ Fin 2 ↦
      toLex (((torusReduce (Fin 3) hN (ofLex g).1.1.1, (ofLex g).1.1.2), (ofLex g).1.2),
        (ofLex g).2))

/-- **The signed generator map `Φ`** on the fluctuation and old generators. -/
noncomputable def copyAlgMap {N₁ N₂ : ℕ} (hN : N₁ ∣ N₂) (B : Finset (Fin 3 → ℤ)) (sc : ℕ)
    (s : Type*) :
    ExteriorAlgebra ℂ (((ChamberSite N₁ × s) ×ₗ Fin 2 → ℂ) × (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ))
      →ₐ[ℂ] ExteriorAlgebra ℂ
        (((ChamberSite N₂ × s) ×ₗ Fin 2 → ℂ) × (ActivityLeg N₂ sc s ×ₗ Fin 2 → ℂ)) :=
  ExteriorAlgebra.map ((copySpinorMap hN B s).prodMap (copyLegMap hN B sc s))

/-- **`Φ ∘ map inr = map inr ∘ φ`**: on the old generators `Φ` is `φ = map copyLegMap`. -/
theorem copyAlgMap_map_inr {N₁ N₂ : ℕ} (hN : N₁ ∣ N₂) (B : Finset (Fin 3 → ℤ)) (sc : ℕ)
    (s : Type*)
    (a : ExteriorAlgebra ℂ (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ)) :
    copyAlgMap hN B sc s (map (LinearMap.inr ℂ ((ChamberSite N₁ × s) ×ₗ Fin 2 → ℂ) _) a) =
      map (LinearMap.inr ℂ ((ChamberSite N₂ × s) ×ₗ Fin 2 → ℂ) _)
        (map (copyLegMap hN B sc s) a) := by
  have h : (copySpinorMap hN B s).prodMap (copyLegMap hN B sc s) ∘ₗ
      LinearMap.inr ℂ ((ChamberSite N₁ × s) ×ₗ Fin 2 → ℂ) (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ) =
      LinearMap.inr ℂ ((ChamberSite N₂ × s) ×ₗ Fin 2 → ℂ) (ActivityLeg N₂ sc s ×ₗ Fin 2 → ℂ) ∘ₗ
        copyLegMap hN B sc s :=
    LinearMap.ext fun v ↦ by simp
  have h2 : (copyAlgMap hN B sc s).comp
      (map (LinearMap.inr ℂ ((ChamberSite N₁ × s) ×ₗ Fin 2 → ℂ)
        (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ))) =
      (map (LinearMap.inr ℂ ((ChamberSite N₂ × s) ×ₗ Fin 2 → ℂ)
        (ActivityLeg N₂ sc s ×ₗ Fin 2 → ℂ))).comp (map (copyLegMap hN B sc s)) := by
    rw [copyAlgMap, ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map, h]
  exact AlgHom.congr_fun h2 a

/-- The reduction of a neighbour of a chamber site is the neighbour of the reduction. -/
theorem torusReduce_chamberNeighbor {N₁ N₂ : ℕ} (hN : N₁ ∣ N₂) (y : Fin 3 → ZMod N₂)
    (l : SignedPerm (Fin 3)) (i : Fin 4) :
    ((torusReduce (Fin 3) hN (chamberNeighbor (ZMod.torusCast N₂) (y, l) i).1,
        (chamberNeighbor (ZMod.torusCast N₂) (y, l) i).2) : ChamberSite N₁) =
      chamberNeighbor (ZMod.torusCast N₁) (torusReduce (Fin 3) hN y, l) i := by
  refine Prod.ext ?_ rfl
  funext ν
  simp only [chamberNeighbor, chamberAct, map_add, Pi.add_apply, torusReduce_apply,
    ZMod.torusCast_apply, map_intCast]

/-- **The signed generator map on an ordinary leg** ([CV1, Proposition 5.1]): the generator
`e_{(x, β), b}` of the smaller torus goes to `σ e_{(e x, β), b}`, `e x` the lift of the site with
the same chamber label and `σ = copySign` at `e x` (the antiperiodic signs on the copy of `B`, zero
off it). -/
theorem copyLegMap_gen_inl {N₁ N₂ sc : ℕ} [NeZero N₁] [NeZero N₂] (hN : N₁ ∣ N₂)
    {B : Finset (Fin 3 → ℤ)} (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    {s : Type*} [LinearOrder (ActivityLeg N₁ sc s)] [LinearOrder (ActivityLeg N₂ sc s)]
    (x : ChamberSite N₁) (β : s) (b : Fin 2) :
    map (copyLegMap hN B sc s) (gen (toLex (Sum.inl (x, β), b) : ActivityLeg N₁ sc s ×ₗ Fin 2)) =
      copySign N₁ N₂ B (copyLift hN B x.1) •
        gen (toLex (Sum.inl ((copyLift hN B x.1, x.2), β), b) : ActivityLeg N₂ sc s ×ₗ Fin 2) := by
  simp only [gen]
  rw [ExteriorAlgebra.map_apply_ι, ← map_smul]
  congr 1
  refine LinearMap.mulLeft_comp_funLeft_single _ _ ?_ ?_ ?_
  · simp only [ofLex_toLex, Sum.map_inl, torusReduce_copyLift, Prod.mk.eta]
  · rfl
  · intro g hg hρ
    obtain ⟨⟨l, b'⟩, rfl⟩ := toLex.surjective g
    rcases l with ⟨y, β'⟩ | ⟨p, β'⟩
    · simp only [ofLex_toLex, Sum.elim_inl] at hg
      simp only [ofLex_toLex, Sum.map_inl, toLex_inj, Prod.mk.injEq, Sum.inl.injEq] at hρ
      obtain ⟨⟨h1, rfl⟩, rfl⟩ := hρ
      have hx1 := congrArg Prod.fst h1
      have hx2 := congrArg Prod.snd h1
      have hy : y = (copyLift hN B x.1, x.2) :=
        Prod.ext ((eq_copyLift_of_mem hN hB (mem_of_copySign_ne_zero hg)).trans
          (congrArg (copyLift hN B) hx1)) hx2
      rw [hy]
    · simp only [ofLex_toLex, Sum.map_inr, toLex_inj, Prod.mk.injEq, reduceCtorEq, false_and]
        at hρ

/-- **The signed generator map on the type-`3` pair leg**: the pair generator of `(x, x^{(3)})`
goes to `σ` times the pair generator of `(e x, (e x)^{(3)})`, `σ = copySign` at `e x`, for tori of
side at least `3` and pairs at sup distance at most `s_c`, `1 ≤ s_c`, `2 s_c < N₁` (the second
point of a pair with its first point on the copy is the unique lift of its reduction near the first,
`ZMod.eq_of_torusSupDist_lt_of_castHom_eq`). -/
theorem copyLegMap_gen_pairGen {N₁ N₂ sc : ℕ} [NeZero N₁] [NeZero N₂] (hN : N₁ ∣ N₂)
    {B : Finset (Fin 3 → ℤ)} (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    {s : Type*} [LinearOrder (ActivityLeg N₁ sc s)] [LinearOrder (ActivityLeg N₂ sc s)]
    (h3 : 3 ≤ N₁) (hsc : 1 ≤ sc) (hsc' : 2 * sc < N₁)
    (x : ChamberSite N₁) (β : s) (b : Fin 2) :
    map (copyLegMap hN B sc s) (gen (pairGen (sc := sc) b
        (x, chamberNeighbor (ZMod.torusCast N₁) x (Fin.last 3), β))) =
      copySign N₁ N₂ B (copyLift hN B x.1) • gen (pairGen (sc := sc) b
        ((copyLift hN B x.1, x.2),
          chamberNeighbor (ZMod.torusCast N₂) (copyLift hN B x.1, x.2) (Fin.last 3), β)) := by
  have h3' : 3 ≤ N₂ := h3.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N₂)) hN)
  have hp₁ := HolderPair.ofSites_of_ne (sc := sc) (ne_chamberNeighbor_last (ZMod.torusCast N₁) x)
    ((torusSupDist_chamberNeighbor_last_le_one h3 x).trans hsc)
  have hp₂ := HolderPair.ofSites_of_ne (sc := sc)
    (ne_chamberNeighbor_last (ZMod.torusCast N₂) (copyLift hN B x.1, x.2))
    ((torusSupDist_chamberNeighbor_last_le_one h3' (copyLift hN B x.1, x.2)).trans hsc)
  have hn : ((torusReduce (Fin 3) hN (chamberNeighbor (ZMod.torusCast N₂)
      (copyLift hN B x.1, x.2) (Fin.last 3)).1,
      (chamberNeighbor (ZMod.torusCast N₂) (copyLift hN B x.1, x.2) (Fin.last 3)).2) :
        ChamberSite N₁) = chamberNeighbor (ZMod.torusCast N₁) x (Fin.last 3) := by
    rw [torusReduce_chamberNeighbor, torusReduce_copyLift]
  simp only [gen]
  rw [ExteriorAlgebra.map_apply_ι, ← map_smul]
  congr 1
  refine LinearMap.mulLeft_comp_funLeft_single _ _ ?_ ?_ ?_
  · simp only [pairGen, ofLex_toLex, Sum.map_inr, hp₂, hn, torusReduce_copyLift, Prod.mk.eta]
  · simp only [pairGen, ofLex_toLex, Sum.elim_inr, HolderPair.ofSites_fst]
  · intro g hg hρ
    obtain ⟨⟨l, b'⟩, rfl⟩ := toLex.surjective g
    rcases l with ⟨v, β'⟩ | ⟨q, β'⟩
    · simp only [pairGen, ofLex_toLex, Sum.map_inl, toLex_inj, Prod.mk.injEq, reduceCtorEq,
        false_and] at hρ
    · simp only [ofLex_toLex, Sum.elim_inr] at hg
      simp only [pairGen, ofLex_toLex, Sum.map_inr, toLex_inj, Prod.mk.injEq, Sum.inr.injEq]
        at hρ
      obtain ⟨⟨hq, rfl⟩, rfl⟩ := hρ
      have hmem : q.1.1.1 ∈ B.image (latticeProj N₂) := mem_of_copySign_ne_zero hg
      have ha : ((torusReduce (Fin 3) hN q.1.1.1, q.1.1.2) : ChamberSite N₁) = x := by
        simpa only [HolderPair.ofSites_fst] using congrArg (fun r : HolderPair N₁ sc ↦ r.1.1) hq
      have hd : ZMod.torusSupDist q.1.1.1 q.1.2.1 ≤ sc := q.2.2
      have hd₁ : ZMod.torusSupDist (torusReduce (Fin 3) hN q.1.1.1)
          (torusReduce (Fin 3) hN q.1.2.1) ≤ sc :=
        (ZMod.torusSupDist_castHom_le hN q.1.1.1 q.1.2.1).trans hd
      have hne : ((torusReduce (Fin 3) hN q.1.1.1, q.1.1.2) : ChamberSite N₁) ≠
          (torusReduce (Fin 3) hN q.1.2.1, q.1.2.2) := by
        intro he
        have hf := congrArg Prod.fst he
        have hs := congrArg Prod.snd he
        have he1 : q.1.1.1 = q.1.2.1 :=
          ZMod.eq_of_torusSupDist_lt_of_castHom_eq hN (hd.trans_lt (by omega))
            fun μ ↦ congrFun hf μ
        exact q.2.1 (Prod.ext he1 hs)
      have ha' : ((torusReduce (Fin 3) hN q.1.2.1, q.1.2.2) : ChamberSite N₁) =
          chamberNeighbor (ZMod.torusCast N₁) x (Fin.last 3) := by
        have h1 := congrArg (fun r : HolderPair N₁ sc ↦ r.1.2) hq
        simp only [HolderPair.ofSites_of_ne hne hd₁, hp₁] at h1
        exact h1
      have ha1 := congrArg Prod.fst ha
      have ha2 := congrArg Prod.snd ha
      have hb := ha'.trans hn.symm
      have hb1 := congrArg Prod.fst hb
      have hb2 := congrArg Prod.snd hb
      have hy₁ : q.1.1.1 = copyLift hN B x.1 :=
        (eq_copyLift_of_mem hN hB hmem).trans (congrArg (copyLift hN B) ha1)
      have hy' : q.1.2.1 = (chamberNeighbor (ZMod.torusCast N₂) (copyLift hN B x.1, x.2)
          (Fin.last 3)).1 := by
        refine ZMod.eq_of_torusSupDist_lt_of_castHom_eq hN ?_
          fun μ ↦ congrFun hb1 μ
        calc ZMod.torusSupDist q.1.2.1 (chamberNeighbor (ZMod.torusCast N₂)
              (copyLift hN B x.1, x.2) (Fin.last 3)).1
            ≤ ZMod.torusSupDist q.1.2.1 q.1.1.1 + ZMod.torusSupDist q.1.1.1
              (chamberNeighbor (ZMod.torusCast N₂) (copyLift hN B x.1, x.2) (Fin.last 3)).1 :=
              ZMod.torusSupDist_triangle _ _ _
          _ ≤ sc + 1 := by
              refine add_le_add (by rw [ZMod.torusSupDist_comm]; exact hd) ?_
              rw [hy₁]
              exact torusSupDist_chamberNeighbor_last_le_one h3' (copyLift hN B x.1, x.2)
          _ < N₁ := by omega
      have hq1 : q.1 = ((copyLift hN B x.1, x.2), chamberNeighbor (ZMod.torusCast N₂)
          (copyLift hN B x.1, x.2) (Fin.last 3)) :=
        Prod.ext (Prod.ext hy₁ ha2) (Prod.ext hy' hb2)
      have hqe : q = HolderPair.ofSites (sc := sc) (copyLift hN B x.1, x.2)
          (chamberNeighbor (ZMod.torusCast N₂) (copyLift hN B x.1, x.2) (Fin.last 3)) :=
        Subtype.ext (hq1.trans hp₂.symm)
      subst hqe
      rfl

/-! ### The site fibres of the lifts -/

/-- **The cube of the lift of a site is the lift of its cube** (the site fibres of the common
lift, l.13077–13080): for a site of the smaller torus over the reduction of `Ỹ`, it is the
reduction of a site of `B`, and the cube of its lift into the copy of `B` is the cube lift of
its cube. -/
theorem cubeIndex_copyLift {M K₁ K₂ N₁ N₂ : ℕ} [NeZero M] [NeZero K₁] [NeZero K₂] [NeZero N₁]
    (hN₁ : M * K₁ = N₁) (hN₂ : M * K₂ = N₂) (hN : N₁ ∣ N₂) (hK : K₁ ∣ K₂)
    {Yt B : Finset (Fin 3 → ℤ)} (hinj : Set.InjOn (latticeProj K₁) (Yt : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B)
    {x : Fin 3 → ZMod N₁} (hx : cubeIndex M K₁ x ∈ Yt.image (latticeProj K₁)) :
    x ∈ B.image (latticeProj N₁) ∧
      cubeIndex M K₂ (copyLift hN B x) = copyLift hK Yt (cubeIndex M K₁ x) := by
  obtain ⟨y, hy, hyx⟩ := mem_image.1 hx
  obtain ⟨z, hz, hzx⟩ := exists_latticeCoarse_eq_of_cubeIndex hN₁ hyx.symm
  have hzB : z ∈ B := hBY z y hy fun μ ↦ by rw [hz, sub_self, abs_zero]; exact zero_le_one
  refine ⟨by rw [← hzx]; exact mem_image_of_mem _ hzB, ?_⟩
  rw [← hyx, copyLift_latticeProj hK hinj hy, ← hzx, copyLift_latticeProj hN hB hzB]
  subst hN₂
  rw [← hz]
  exact torusCoarse_latticeProj z

/-- **The sites over the cube lift of `X` are the lifts of the sites over `X`** (the site-fibre
hypothesis of `map_levelZeroFirstFamily_image` and `map_levelZeroLocalInteraction_image`), for
`X` in the reduction of `Ỹ`. -/
theorem filter_cubeIndex_image_copyLift {M K₁ K₂ N₁ N₂ : ℕ} [NeZero M] [NeZero K₁] [NeZero K₂]
    [NeZero N₁] [NeZero N₂] (hN₁ : M * K₁ = N₁) (hN₂ : M * K₂ = N₂) (hN : N₁ ∣ N₂)
    (hK : K₁ ∣ K₂) {Yt B : Finset (Fin 3 → ℤ)}
    (hinj : Set.InjOn (latticeProj K₁) (Yt : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B)
    {X : Finset (Fin 3 → ZMod K₁)} (hX : X ⊆ Yt.image (latticeProj K₁)) :
    ({x | cubeIndex M K₂ x.1 ∈ X.image (copyLift hK Yt)} : Finset (ChamberSite N₂)) =
      ({x | cubeIndex M K₁ x.1 ∈ X} : Finset (ChamberSite N₁)).image
        fun x ↦ (copyLift hN B x.1, x.2) := by
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨c, hcX, hc⟩
    have hcube : cubeIndex M K₁ (torusReduce (Fin 3) hN y.1) = c := by
      rw [cubeIndex_torusReduce hN hK hN₁, ← hc, torusReduce_copyLift]
    have hyB : y.1 ∈ B.image (latticeProj N₂) := by
      obtain ⟨y₀, hy₀, hy₀c⟩ := mem_image.1 ((copyLift_spec hK Yt c).2 (hX hcX))
      obtain ⟨z, hz, hzy⟩ := exists_latticeCoarse_eq_of_cubeIndex hN₂ (hc.symm.trans hy₀c.symm)
      exact mem_image.2 ⟨z, hBY z y₀ hy₀ fun μ ↦ by rw [hz, sub_self, abs_zero]; exact zero_le_one,
        hzy⟩
    refine ⟨(torusReduce (Fin 3) hN y.1, y.2), by rw [hcube]; exact hcX, ?_⟩
    exact Prod.ext (eq_copyLift_of_mem hN hB hyB).symm rfl
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, ((cubeIndex_copyLift hN₁ hN₂ hN hK hinj hB hBY (hX hx)).2).symm⟩

end Extraction

open Extraction OddCover Polymer Localization

/-! ### The first-family and mass inputs with no lift premise -/

/-- **The first families at a localization vertex and at its lift into the copy, with the lift
data constructed** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13271–13274 at
`k = 0`, at the indicator vertices of eq:rgnl-finite-difference l.11435–11441 and the common
parameter values of prop:rgcov-supported-rows l.13114–13116): let `Ỹ ⊆ ℤ³` span with margin
`2L + 1` below `L K'`, let `B` be a set of covering sites on which the reduction to the smaller
torus is injective and which contains the sites over the cubes within one of `Ỹ`, let the
parameters of `P₀ ∪ Q` have their cells and the cubes `X` lie in the reduction of `Ỹ`, and let the
photon coordinates agree over the copy. Then `map (copyLegMap …)` carries the first families of
the projection at `vertex P₀ + ∑_{j ∈ Q} e_j` to the first families of the top family at the
cube lift of `X` and at the vertex of the parameter lifts (`copyLift`, `paramCopyLift`). This is
`map_levelZeroFirstFamily_projectedFluctuationFamily_image_vertex` with every lift premise
proved; the cube side `s_c` of the legs is `M`. -/
theorem map_levelZeroFirstFamily_projectedFluctuationFamily_image_copyLift {L M K' K'' : ℕ}
    [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] (hL : Odd L) (hM : Odd M) (hK'' : Odd K'')
    (h : K' ∣ K'') (hLM : L ∣ M) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {sc : ℕ} (hsc : sc = M)
    {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K''))) sc s)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ q : ℝ)
    (z₁ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (z₂ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') → ℝ)
    {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    {B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B)
    (hz : ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ,
        cubeIndex M (L * K'') x ∈ Yt.image (latticeProj (L * K''))) →
      z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) = z₂ Υ)
    (P₀ Q : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))))
    (hP : ∀ c ∈ P₀ ∪ Q, weakeningCells L c ⊆ Yt.image (latticeProj (L * K')))
    {X : Finset (Fin 3 → ZMod (L * K'))} (hX : X ⊆ Yt.image (latticeProj (L * K'))) (i : Fin 3) :
    map (copyLegMap (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) B
        sc s)
      (levelZeroFirstFamily (sc := sc) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K')))) q
        (projectedFluctuationFamily hL h
          (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) z₁) i X
        (vertex P₀ + ∑ j ∈ Q, Pi.single j 1)) =
      levelZeroFirstFamily (sc := sc) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) q
        (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE z₂) i
        (X.image (copyLift (mul_dvd_mul_left L h) Yt))
        (vertex (P₀.image (paramCopyLift L h Yt)) +
          ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j 1) := by
  subst sc
  have hinj := injOn_latticeProj_of_admissible hadm
  have hN : L ^ 0 * (L * (M * K')) ∣ L ^ 0 * (L * (M * K'')) :=
    mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L (mul_dvd_mul_left M h))
  have hN₁ : M * (L * K') = L ^ 0 * (L * (M * K')) := by ring
  have hN₂ : M * (L * K'') = L ^ 0 * (L * (M * K'')) := by ring
  have hc : ∀ x ∈ ({x | cubeIndex M (L * K') x.1 ∈ X} :
      Finset (ChamberSite (L ^ 0 * (L * (M * K'))))),
      x.1 ∈ B.image (latticeProj (L ^ 0 * (L * (M * K')))) ∧
        cubeIndex M (L * K'') (copyLift hN B x.1) =
          copyLift (mul_dvd_mul_left L h) Yt (cubeIndex M (L * K') x.1) :=
    fun x hx ↦ cubeIndex_copyLift hN₁ hN₂ hN (mul_dvd_mul_left L h) hinj hB hBY
      (hX (mem_filter.1 hx).2)
  have hsize : ∀ x ∈ ({x | cubeIndex M (L * K') x.1 ∈ X} :
      Finset (ChamberSite (L ^ 0 * (L * (M * K'))))),
      3 ≤ L ^ 0 * (L * (M * K')) ∧ 2 * M < L ^ 0 * (L * (M * K')) := by
    intro x hx
    obtain ⟨y, hy, -⟩ := mem_image.1 (hX (mem_filter.1 hx).2)
    have h1 := hadm y hy y hy 0
    have h2 : ((2 * L + 2 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ) := by
      push_cast at h1 ⊢
      linarith
    have h2' : 2 * L + 2 ≤ L * K' := by exact_mod_cast h2
    have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    have h4 : 4 ≤ L * K' := by linarith
    have hm : M * 4 ≤ M * (L * K') := Nat.mul_le_mul_left M h4
    have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
    rw [← hN₁]
    constructor <;> linarith
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  refine map_levelZeroFirstFamily_projectedFluctuationFamily_image_vertex hL hM hK'' h hLM bE γ w
    ρ q z₁ z₂ hadm P₀ Q (paramCopyLift_injective h hadm) hP
    (fun c _ ↦ (paramCopyLift_spec h hadm c).1)
    (fun c hc' ↦ (paramCopyLift_spec h hadm c).2 (hP c hc'))
    (fun q' hq' hm ↦ eq_of_weakeningCells_subset_image h hinj hq'
      ((paramCopyLift_spec h hadm _).2 (hP _ hm)) (paramCopyLift_spec h hadm _).1.symm)
    hz _ (copyLift_injective (mul_dvd_mul_left L h) Yt) (fun x ↦ (copyLift hN B x.1, x.2))
    (fun x ↦ copySign (L ^ 0 * (L * (M * K'))) (L ^ 0 * (L * (M * K''))) B (copyLift hN B x.1))
    (fun x ↦ copySign (L ^ 0 * (L * (M * K'))) (L ^ 0 * (L * (M * K''))) B (copyLift hN B x.1))
    X i
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x _ y _ hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    exact Prod.ext (copyLift_injective hN B h1) h2
  · exact filter_cubeIndex_image_copyLift hN₁ hN₂ hN (mul_dvd_mul_left L h) hinj hB hBY hX
  · exact fun x hx ↦ copySign_mul_self ((copyLift_spec hN B x.1).2 (hc x hx).1)
  · exact fun x _ β ↦ copyLegMap_gen_inl hN hB x β 0
  · exact fun x _ β ↦ copyLegMap_gen_inl hN hB x β 1
  · exact fun x hx β ↦ copyLegMap_gen_pairGen hN hB (hsize x hx).1 hM1 (hsize x hx).2 x
      β 0
  · exact fun x hx β ↦ copyLegMap_gen_pairGen hN hB (hsize x hx).1 hM1 (hsize x hx).2 x
      β 1
  · exact fun x _ ↦ ⟨torusReduce_copyLift hN B x.1, rfl⟩
  · intro x hx
    have h1 := (copyLift_spec (mul_dvd_mul_left L h) Yt _).2 (hX (mem_filter.1 hx).2)
    rw [← (hc x hx).2] at h1
    exact h1

/-- **The level-zero local terms along the constructed lifts** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13222–13224 and l.13271–13274 at `k = 0`): for cubes of side `M`
(`s_c = M`, `M K_i = N_i`), the reduction of `Ỹ` injective, the reduction to the smaller torus
injective on `B` and the sites over the cubes within one of `Ỹ` in `B`, the signed generator map
`copyAlgMap` carries the local term `-[X = □] m' ⟨ψ̄, ψ⟩_□` of every `X` in the reduction of `Ỹ`
to the local term of its cube lift. This is `map_levelZeroLocalInteraction_image` with every lift
premise proved. -/
theorem map_levelZeroLocalInteraction_copyLift {M K₁ K₂ N₁ N₂ sc : ℕ} [NeZero M] [NeZero K₁]
    [NeZero K₂] [NeZero N₁] [NeZero N₂] (hsc : sc = M) (hN₁ : M * K₁ = N₁) (hN₂ : M * K₂ = N₂)
    (hN : N₁ ∣ N₂) (hK : K₁ ∣ K₂) {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder (ActivityLeg N₁ sc s)] [LinearOrder (ActivityLeg N₂ sc s)]
    {Yt B : Finset (Fin 3 → ℤ)} (hinj : Set.InjOn (latticeProj K₁) (Yt : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse M z μ - y μ| ≤ 1) → z ∈ B) (m' : ℂ)
    {X : Finset (Fin 3 → ZMod K₁)} (hX : X ⊆ Yt.image (latticeProj K₁)) :
    copyAlgMap hN B sc s (map (LinearMap.inr ℂ ((ChamberSite N₁ × s) ×ₗ Fin 2 → ℂ) _)
        (localInteraction (fun x : ChamberSite N₁ ↦ cubeIndex sc K₁ x.1)
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N₁ sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X)) =
      map (LinearMap.inr ℂ ((ChamberSite N₂ × s) ×ₗ Fin 2 → ℂ) _)
        (localInteraction (fun x : ChamberSite N₂ ↦ cubeIndex sc K₂ x.1)
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N₂ sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 (X.image (copyLift hK Yt))) := by
  subst sc
  have hc : ∀ x ∈ sitesOver (fun x : ChamberSite N₁ ↦ cubeIndex M K₁ x.1) X,
      x.1 ∈ B.image (latticeProj N₁) ∧
        cubeIndex M K₂ (copyLift hN B x.1) = copyLift hK Yt (cubeIndex M K₁ x.1) :=
    fun x hx ↦ cubeIndex_copyLift hN₁ hN₂ hN hK hinj hB hBY (hX (mem_filter.1 hx).2)
  refine map_levelZeroLocalInteraction_image (copyAlgMap hN B M s) _
    (copyAlgMap_map_inr hN B M s) (copyLift_injective hK Yt) (fun x ↦ (copyLift hN B x.1, x.2))
    (fun x ↦ copySign N₁ N₂ B (copyLift hN B x.1))
    (fun x ↦ copySign N₁ N₂ B (copyLift hN B x.1)) m' X ?_ ?_ ?_ ?_ ?_
  · intro x _ y _ hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    exact Prod.ext (copyLift_injective hN B h1) h2
  · exact filter_cubeIndex_image_copyLift hN₁ hN₂ hN hK hinj hB hBY hX
  · exact fun x hx ↦ copySign_mul_self ((copyLift_spec hN B x.1).2 (hc x hx).1)
  · exact fun x _ β ↦ copyLegMap_gen_inl hN hB x β 0
  · exact fun x _ β ↦ copyLegMap_gen_inl hN hB x β 1

end AbelianGauge
