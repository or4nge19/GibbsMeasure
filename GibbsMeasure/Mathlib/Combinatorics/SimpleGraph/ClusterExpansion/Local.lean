/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Series

/-!
# Localization of the cluster series, and polymers with a size

Polymers `x : α` carry supports `supp x : Finset B` (cubes, walls, blocks, …). Grouping the
clusters of a finite family `Λ` by the union `⋃ᵢ supp (X i)` of their supports splits the cluster
series into **local terms**

`G.localClusterSum supp w Λ Y = ∑ₙ (n!)⁻¹ ∑_{X ∈ Λⁿ, ⋃ᵢ supp (X i) = Y} φᵀ(X) ∏ᵢ w (X i)`

(Bałaban's `𝐄^{(k+1)}(Y)`, CMP 116 (2.13)). The activities lie in a commutative complex Banach
algebra `𝔸` (`ℂ`, or the even Grassmann elements with a submultiplicative norm); every bound uses
only `‖x y‖ ≤ ‖x‖ ‖y‖` and `‖1‖ = 1` (`norm_clusterCoeff_mul_prod_le`).

* `SimpleGraph.KoteckyPreissCriterion.tsum_clusterTerm_eq_sum_localClusterSum`: under the
  criterion, `∑ₙ clusterTerm n = ∑_{Y ⊆ ⋃_{x ∈ Λ} supp x} localClusterSum Y`;
* `SimpleGraph.localClusterSum_congr`: `localClusterSum Y` only depends on the activities of the
  polymers of `Λ` supported in `Y`;
* `SimpleGraph.KoteckyPreissCriterion.sum_norm_localClusterSum_mul_exp_le`: **the weighted local
  bound**: if a weight `g ≥ 0` on supports is subadditive along connected clusters up to `c` per
  polymer, `g (⋃ supp) ≤ ∑ g (supp (X i)) + c n` for `n + 1` polymers, and the criterion holds
  for `κ x = κ₀ x e^{g (supp x) + c}` with `‖w‖ ≤ κ₀`, then for every `b`,
  `∑_{Y ∋ b} ‖localClusterSum Y‖ e^{g Y} ≤ ∑_{x ∈ Λ, b ∈ supp x} κ x e^{a x}`.

**Polymers with a size** (`d : Finset B → ℝ`): if incompatible polymers have overlapping
supports and

* (G1) `#supp x ≤ c₁ (1 + d (supp x))`,
* (G2) `∑_{x ∈ s, b ∈ supp x} e^{-κ₀ d (supp x)} ≤ K₀` for every block `b` and finite family `s`,
* (G3) `d (⋃ᵢ supp (X i)) ≤ ∑ᵢ d (supp (X i)) + c n` for connected clusters of `n + 1` polymers,

`‖w x‖ ≤ ε e^{-κ d (supp x)}`, `κ ≥ κ' + κ₀ + c₁` and `A := ε K₀ e^{c₁ + κ' c} ≤ 1`, then the
criterion holds with `a x = A #supp x` (`SimpleGraph.KoteckyPreissCriterion.of_size`) and
`∑_{Y ∋ b} ‖localClusterSum Y‖ e^{κ' d Y} ≤ A e^{-κ' c}`
(`SimpleGraph.sum_norm_localClusterSum_mul_exp_le_of_size`): the shape of CMP 116 (2.39)–(2.41)
with the corrections of [CA] II (d2), (d3).

## Provenance

Ported from scottnarmstrong/balaban-lean (Apache 2.0, Scott Armstrong),
`Balaban/Polymer/{Local,Sized,Size}.lean` at `7721834` (`Pterm` ↦ `localClusterTerm`, `PY` ↦
`localClusterSum`, `pe_PY_bound` ↦ `sum_norm_localClusterSum_mul_exp_le`, `kp_of_entropy` ↦
`KoteckyPreissCriterion.of_entropy`, `pe_size` ↦ `KoteckyPreissCriterion.of_size` and
`sum_norm_localClusterSum_mul_exp_le_of_size`). Generalizations: polymers form an arbitrary type
with a locally finite incompatibility graph whose edges join polymers with overlapping supports
(the origin: a finite type, incompatibility = overlap); the entropy bound (G2) is asked of every
finite family (so that it is the conclusion of a domain count such as
`SimpleGraph.sum_exp_neg_mul_le_of_card_le`); (G3) is asked of connected clusters only.
-/

@[expose] public section

noncomputable section

open Finset

/-- **Telescoping a product**: if `‖a i‖, ‖b i‖ ≤ κ i` and `‖a i - b i‖ ≤ η κ i` on `s`, then
`‖∏_{i ∈ s} a i - ∏_{i ∈ s} b i‖ ≤ #s η ∏_{i ∈ s} κ i`. -/
theorem Finset.norm_prod_sub_prod_le {ι 𝔸 : Type*} [NormedCommRing 𝔸] [NormOneClass 𝔸]
    (s : Finset ι) {a b : ι → 𝔸} {κ : ι → ℝ} {η : ℝ} (hη : 0 ≤ η) (ha : ∀ i ∈ s, ‖a i‖ ≤ κ i)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ κ i) (hab : ∀ i ∈ s, ‖a i - b i‖ ≤ η * κ i) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ s.card * η * ∏ i ∈ s, κ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have ha' : ∀ i ∈ s, ‖a i‖ ≤ κ i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, ‖b i‖ ≤ κ i := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hκj : 0 ≤ κ j := (norm_nonneg _).trans (ha j (Finset.mem_insert_self j s))
    have hκs : 0 ≤ ∏ i ∈ s, κ i :=
      Finset.prod_nonneg fun i hi => (norm_nonneg _).trans (ha' i hi)
    have hbs : ‖∏ i ∈ s, b i‖ ≤ ∏ i ∈ s, κ i := (Finset.norm_prod_le _ _).trans
      (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) hb')
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj,
      Finset.card_insert_of_notMem hj]
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [e]
    calc ‖a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i‖
        ≤ ‖a j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ + ‖a j - b j‖ * ‖∏ i ∈ s, b i‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ κ j * (s.card * η * ∏ i ∈ s, κ i) + η * κ j * ∏ i ∈ s, κ i :=
          add_le_add (mul_le_mul (ha j (Finset.mem_insert_self j s)) (ih ha' hb'
            fun i hi => hab i (Finset.mem_insert_of_mem hi)) (norm_nonneg _) hκj)
            (mul_le_mul (hab j (Finset.mem_insert_self j s)) hbs (norm_nonneg _)
              (mul_nonneg hη hκj))
      _ = ((s.card + 1 : ℕ) : ℝ) * η * (κ j * ∏ i ∈ s, κ i) := by push_cast; ring

namespace SimpleGraph

variable {α B : Type*} [DecidableEq B] (G : SimpleGraph α) (supp : α → Finset B)

/-- The clusters of order `n` of `Λ` whose supports cover exactly `Y`, for activities in a
commutative complex algebra `𝔸`. -/
def localClusterTerm {𝔸 : Type*} [CommRing 𝔸] [Algebra ℂ 𝔸] (w : α → 𝔸) (Λ : Finset α)
    (Y : Finset B) (n : ℕ) : 𝔸 :=
  (n.factorial : ℂ)⁻¹ • ∑ X ∈ (Fintype.piFinset fun _ : Fin n => Λ).filter
    (fun X => Finset.univ.biUnion (fun i => supp (X i)) = Y),
      (G.clusterCoeff X : 𝔸) * ∏ i, w (X i)

theorem localClusterTerm_eq_mul (w : α → ℂ) (Λ : Finset α) (Y : Finset B) (n : ℕ) :
    G.localClusterTerm supp w Λ Y n = (n.factorial : ℂ)⁻¹ * ∑ X ∈ (Fintype.piFinset
      fun _ : Fin n => Λ).filter (fun X => Finset.univ.biUnion (fun i => supp (X i)) = Y),
        (G.clusterCoeff X : ℂ) * ∏ i, w (X i) :=
  rfl

/-- The **absolute local term**: `(n!)⁻¹ ∑_{X ∈ Λⁿ, ⋃ᵢ supp (X i) = Y} |φᵀ(X)| ∏ᵢ κ (X i)`, the
majorant of the local term of order `n` for activities bounded by `κ`
(`norm_localClusterTerm_le_abs`). -/
def localClusterTermAbs (κ : α → ℝ) (Λ : Finset α) (Y : Finset B) (n : ℕ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * ∑ X ∈ (Fintype.piFinset fun _ : Fin n => Λ).filter
    (fun X => Finset.univ.biUnion (fun i => supp (X i)) = Y),
      |(G.clusterCoeff X : ℝ)| * ∏ i, κ (X i)

/-- **Homogeneity**: the local term of order `n` is homogeneous of degree `n` in the
activities. -/
theorem localClusterTerm_smul {𝔸 : Type*} [CommRing 𝔸] [Algebra ℂ 𝔸] (r : ℂ) (w : α → 𝔸)
    (Λ : Finset α) (Y : Finset B) (n : ℕ) :
    G.localClusterTerm supp (fun x => r • w x) Λ Y n = r ^ n • G.localClusterTerm supp w Λ Y n := by
  unfold localClusterTerm
  rw [smul_comm (r ^ n) ((n.factorial : ℂ)⁻¹), Finset.smul_sum (r := r ^ n)]
  refine congrArg (fun z : 𝔸 => (n.factorial : ℂ)⁻¹ • z) (Finset.sum_congr rfl fun X _ => ?_)
  simp only [Algebra.smul_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, map_pow]
  ring

/-- The **local term** `P(Y)` of the cluster series: the clusters of `Λ` whose supports cover
exactly `Y`. -/
def localClusterSum {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] (w : α → 𝔸)
    (Λ : Finset α) (Y : Finset B) : 𝔸 :=
  ∑' n, G.localClusterTerm supp w Λ Y n

theorem clusterTerm_eq_sum_localClusterTerm {𝔸 : Type*} [CommRing 𝔸] [Algebra ℂ 𝔸] (w : α → 𝔸)
    (Λ : Finset α) (n : ℕ) :
    G.clusterTerm w Λ n =
      ∑ Y ∈ (Λ.biUnion supp).powerset, G.localClusterTerm supp w Λ Y n := by
  unfold clusterTerm localClusterTerm
  rw [← Finset.smul_sum]
  congr 1
  refine (Finset.sum_fiberwise_of_maps_to (fun X hX => ?_) _).symm
  rw [Finset.mem_powerset]
  intro b hb
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hb
  exact Finset.mem_biUnion.mpr ⟨X i, Fintype.mem_piFinset.mp hX i, hi⟩

/-- Locality: `P(Y)` only depends on the activities of the polymers of `Λ` supported in `Y`. -/
theorem localClusterSum_congr {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
    {w w' : α → 𝔸} {Λ : Finset α} (Y : Finset B)
    (hww : ∀ x ∈ Λ, supp x ⊆ Y → w x = w' x) :
    G.localClusterSum supp w Λ Y = G.localClusterSum supp w' Λ Y := by
  unfold localClusterSum
  refine tsum_congr (fun n => ?_)
  unfold localClusterTerm
  congr 1
  refine Finset.sum_congr rfl (fun X hX => ?_)
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hX
  congr 1
  refine Finset.prod_congr rfl (fun i _ => hww _ (hX.1 i) ?_)
  rw [← hX.2]
  exact Finset.subset_biUnion_of_mem (fun i => supp (X i)) (Finset.mem_univ i)

/-- The norm of an integer in a normed complex algebra with `‖1‖ = 1`. -/
theorem _root_.norm_intCast_eq_abs_of_normedAlgebra {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [NormOneClass 𝔸] (k : ℤ) : ‖(k : 𝔸)‖ = |(k : ℝ)| := by
  rw [← map_intCast (algebraMap ℂ 𝔸), norm_algebraMap', Complex.norm_intCast]

/-- A cluster coefficient times a product of activities is bounded by `|φᵀ| ∏ κ`. -/
theorem norm_clusterCoeff_mul_prod_le {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [NormOneClass 𝔸] {κ : α → ℝ} {w : α → 𝔸} (hw : ∀ x, ‖w x‖ ≤ κ x) {n : ℕ} (X : Fin n → α) :
    ‖(G.clusterCoeff X : 𝔸) * ∏ i, w (X i)‖ ≤ |(G.clusterCoeff X : ℝ)| * ∏ i, κ (X i) := by
  refine (norm_mul_le _ _).trans ?_
  rw [norm_intCast_eq_abs_of_normedAlgebra]
  exact mul_le_mul_of_nonneg_left ((Finset.norm_prod_le _ _).trans
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hw _))) (abs_nonneg _)

variable {G} [DecidableEq α]

theorem norm_localClusterTerm_le {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [NormOneClass 𝔸] {κ : α → ℝ} {w : α → 𝔸} (hw : ∀ x, ‖w x‖ ≤ κ x)
    (Λ : Finset α) (Y : Finset B) (n : ℕ) :
    ‖G.localClusterTerm supp w Λ Y n‖ ≤ G.clusterWeight κ Λ Λ n := by
  unfold localClusterTerm clusterWeight
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ X ∈ (Fintype.piFinset fun _ : Fin n => Λ).filter
          (fun X => Finset.univ.biUnion (fun i => supp (X i)) = Y),
        ‖(G.clusterCoeff X : 𝔸) * ∏ i, w (X i)‖
      ≤ ∑ X ∈ Fintype.piFinset (fun _ : Fin n => Λ), |(G.clusterCoeff X : ℝ)| * ∏ i, κ (X i) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun X _ _ => mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ =>
            (norm_nonneg _).trans (hw _))) |>.trans' (Finset.sum_le_sum fun X _ => ?_)
        exact norm_clusterCoeff_mul_prod_le G hw X
    _ = ∑ X ∈ (Fintype.piFinset fun _ : Fin n => Λ).filter (fun X => ∃ i, X i ∈ Λ),
          |(G.clusterCoeff X : ℝ)| * ∏ i, κ (X i) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun X hX => ?_
        rcases n with _ | n
        · simp [clusterCoeff_of_isEmpty]
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨0, Fintype.mem_piFinset.mp hX 0⟩)]

omit [DecidableEq α] in
theorem localClusterTermAbs_nonneg {κ : α → ℝ} {Λ : Finset α} (hκ : ∀ x ∈ Λ, 0 ≤ κ x)
    (Y : Finset B) (n : ℕ) : 0 ≤ G.localClusterTermAbs supp κ Λ Y n := by
  unfold localClusterTermAbs
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun X hX => mul_nonneg (abs_nonneg _)
    (Finset.prod_nonneg fun i _ => hκ _ ?_))
  exact Fintype.mem_piFinset.1 (Finset.mem_filter.1 hX).1 i

omit [DecidableEq α] in
/-- The absolute local term is homogeneous of degree `n` in the majorant. -/
theorem localClusterTermAbs_const_mul (r : ℝ) (κ : α → ℝ) (Λ : Finset α) (Y : Finset B)
    (n : ℕ) :
    G.localClusterTermAbs supp (fun x => r * κ x) Λ Y n =
      r ^ n * G.localClusterTermAbs supp κ Λ Y n := by
  unfold localClusterTermAbs
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

omit [DecidableEq α] in
/-- The absolute local term of a smaller majorant is smaller. -/
theorem localClusterTermAbs_mono {κ κ' : α → ℝ} {Λ : Finset α} (hκ : ∀ x ∈ Λ, 0 ≤ κ x)
    (hκκ' : ∀ x ∈ Λ, κ x ≤ κ' x) (Y : Finset B) (n : ℕ) :
    G.localClusterTermAbs supp κ Λ Y n ≤ G.localClusterTermAbs supp κ' Λ Y n := by
  unfold localClusterTermAbs
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun X hX => ?_) (by positivity)
  have hX' := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hX).1
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => hκ _ (hX' i))
    fun i _ => hκκ' _ (hX' i)) (abs_nonneg _)

/-- The absolute local term is at most the cluster weight. -/
theorem localClusterTermAbs_le_clusterWeight {κ : α → ℝ} {Λ : Finset α}
    (hκ : ∀ x ∈ Λ, 0 ≤ κ x) (Y : Finset B) (n : ℕ) :
    G.localClusterTermAbs supp κ Λ Y n ≤ G.clusterWeight κ Λ Λ n := by
  unfold localClusterTermAbs clusterWeight
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun X hX _ =>
    mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ =>
      hκ _ (Fintype.mem_piFinset.1 hX i))).trans (le_of_eq ?_)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun X hX => ?_
  rcases n with _ | n
  · simp [clusterCoeff_of_isEmpty]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨0, Fintype.mem_piFinset.mp hX 0⟩)]

omit [DecidableEq α] in
/-- **The absolute local term bounds the local term.** -/
theorem norm_localClusterTerm_le_abs {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [NormOneClass 𝔸] {κ : α → ℝ} {w : α → 𝔸} {Λ : Finset α} (hw : ∀ x ∈ Λ, ‖w x‖ ≤ κ x)
    (Y : Finset B) (n : ℕ) :
    ‖G.localClusterTerm supp w Λ Y n‖ ≤ G.localClusterTermAbs supp κ Λ Y n := by
  unfold localClusterTerm localClusterTermAbs
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun X hX => ?_))
    (by positivity)
  have hX' := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hX).1
  refine (norm_mul_le _ _).trans ?_
  rw [norm_intCast_eq_abs_of_normedAlgebra]
  exact mul_le_mul_of_nonneg_left ((Finset.norm_prod_le _ _).trans
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hw _ (hX' i))) (abs_nonneg _)

omit [DecidableEq α] in
/-- **The local term is Lipschitz in the activities**: if `‖w x‖, ‖w' x‖ ≤ κ x` and
`‖w x - w' x‖ ≤ η κ x` on `Λ`, then `‖P_n(w) - P_n(w')‖ ≤ n η P_n^{abs}(κ)`. -/
theorem norm_localClusterTerm_sub_le_abs {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [NormOneClass 𝔸] {κ : α → ℝ} {w w' : α → 𝔸} {Λ : Finset α} {η : ℝ} (hη : 0 ≤ η)
    (hw : ∀ x ∈ Λ, ‖w x‖ ≤ κ x) (hw' : ∀ x ∈ Λ, ‖w' x‖ ≤ κ x)
    (hww : ∀ x ∈ Λ, ‖w x - w' x‖ ≤ η * κ x) (Y : Finset B) (n : ℕ) :
    ‖G.localClusterTerm supp w Λ Y n - G.localClusterTerm supp w' Λ Y n‖ ≤
      n * η * G.localClusterTermAbs supp κ Λ Y n := by
  unfold localClusterTerm localClusterTermAbs
  rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv, Complex.norm_natCast,
    mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun X hX => ?_))
    (by positivity)
  have hX' := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hX).1
  rw [← mul_sub]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_intCast_eq_abs_of_normedAlgebra]
  have h := Finset.norm_prod_sub_prod_le Finset.univ hη (fun i _ => hw _ (hX' i))
    (fun i _ => hw' _ (hX' i)) (fun i _ => hww _ (hX' i))
  rw [Finset.card_univ, Fintype.card_fin] at h
  calc |(G.clusterCoeff X : ℝ)| * ‖∏ i, w (X i) - ∏ i, w' (X i)‖
      ≤ |(G.clusterCoeff X : ℝ)| * (n * η * ∏ i, κ (X i)) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = n * η * (|(G.clusterCoeff X : ℝ)| * ∏ i, κ (X i)) := by ring

variable [G.LocallyFinite]

namespace KoteckyPreissCriterion

variable {κ a : α → ℝ} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸]
  {w : α → 𝔸}

theorem summable_localClusterTerm (h : G.KoteckyPreissCriterion κ a)
    (hw : ∀ x, ‖w x‖ ≤ κ x) (Λ : Finset α) (Y : Finset B) :
    Summable (fun n => ‖G.localClusterTerm supp w Λ Y n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_localClusterTerm_le supp hw Λ Y)
    (h.summable_clusterWeight (fun x => (norm_nonneg _).trans (hw x)) Λ Λ)

/-- **The local decomposition** of the cluster series. -/
theorem tsum_clusterTerm_eq_sum_localClusterSum [CompleteSpace 𝔸]
    (h : G.KoteckyPreissCriterion κ a)
    (hw : ∀ x, ‖w x‖ ≤ κ x) (Λ : Finset α) :
    ∑' n, G.clusterTerm w Λ n =
      ∑ Y ∈ (Λ.biUnion supp).powerset, G.localClusterSum supp w Λ Y := by
  unfold localClusterSum
  simp_rw [clusterTerm_eq_sum_localClusterTerm G supp]
  exact Summable.tsum_finsetSum
    (fun Y _ => (h.summable_localClusterTerm supp hw Λ Y).of_norm)

/-- **The weighted local bound for the absolute local terms** (CMP 116 (2.39)–(2.40)): with a
weight `g ≥ 0` on supports, subadditive along connected clusters up to `c ≥ 0` per added polymer,
and the criterion for `κ x = κ₀ x e^{g (supp x) + c}`, `κ₀ ≥ 0`, the absolute local series
containing a block `b` satisfy
`∑_{Y ∋ b} (∑ₙ P_n^{abs}(Y)) e^{g Y} ≤ ∑_{x ∈ Λ, b ∈ supp x} κ x e^{a x}`, where
`P_n^{abs}(Y) = localClusterTermAbs κ₀ Y n`. -/
theorem sum_tsum_localClusterTermAbs_mul_exp_le {κ₀ : α → ℝ} (g : Finset B → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hg : ∀ Y, 0 ≤ g Y)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (G.clusterGraph X).Connected →
      g (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, g (supp (X i)) + c * n)
    (hκ : ∀ x, κ x = κ₀ x * Real.exp (g (supp x) + c)) (h : G.KoteckyPreissCriterion κ a)
    (hκ₀ : ∀ x, 0 ≤ κ₀ x) (Λ : Finset α) (b : B) :
    ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
        (∑' n, G.localClusterTermAbs supp κ₀ Λ Y n) * Real.exp (g Y) ≤
      ∑ x ∈ Λ with b ∈ supp x, κ x * Real.exp (a x) := by
  have hκκ₀ : ∀ x, κ₀ x ≤ κ x := fun x => by
    rw [hκ x]
    exact le_mul_of_one_le_right (hκ₀ x) (Real.one_le_exp (add_nonneg (hg _) hc))
  have hκ0 : ∀ x, 0 ≤ κ x := fun x => (hκ₀ x).trans (hκκ₀ x)
  set s := Λ.filter (fun x => b ∈ supp x) with hs
  have hsum : ∀ Y : Finset B, Summable (fun n => G.localClusterTermAbs supp κ₀ Λ Y n) :=
    fun Y => Summable.of_nonneg_of_le (fun n => localClusterTermAbs_nonneg supp
      (fun x _ => hκ₀ x) Y n) (fun n => (localClusterTermAbs_mono supp (fun x _ => hκ₀ x)
        (fun x _ => hκκ₀ x) Y n).trans (localClusterTermAbs_le_clusterWeight supp
          (fun x _ => hκ0 x) Y n)) (h.summable_clusterWeight hκ0 Λ Λ)
  -- a single cluster
  have hterm : ∀ {n : ℕ} (X : Fin n → α),
      (|(G.clusterCoeff X : ℝ)| * ∏ i, κ₀ (X i)) *
          Real.exp (g (Finset.univ.biUnion fun i => supp (X i))) ≤
        |(G.clusterCoeff X : ℝ)| * ∏ i, κ (X i) := by
    intro n X
    by_cases hconn : (G.clusterGraph X).Connected
    · rcases n with _ | n
      · exact absurd hconn fun h => h.nonempty.elim Fin.elim0
      have h1 := hG3 n X hconn
      have hprod : ∏ i, κ (X i) =
          (∏ i, κ₀ (X i)) * Real.exp (∑ i, g (supp (X i)) + c * (n + 1)) := by
        simp_rw [hκ, Finset.prod_mul_distrib]
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.sum_add_distrib]
        simp
        ring
      rw [hprod]
      have hexp : Real.exp (g (Finset.univ.biUnion fun i => supp (X i))) ≤
          Real.exp (∑ i, g (supp (X i)) + c * (n + 1)) :=
        Real.exp_le_exp.mpr (by nlinarith [hc])
      have ha := abs_nonneg (G.clusterCoeff X : ℝ)
      calc (|(G.clusterCoeff X : ℝ)| * ∏ i, κ₀ (X i)) *
            Real.exp (g (Finset.univ.biUnion fun i => supp (X i)))
          ≤ (|(G.clusterCoeff X : ℝ)| * ∏ i, κ₀ (X i)) *
              Real.exp (∑ i, g (supp (X i)) + c * (n + 1)) :=
            mul_le_mul_of_nonneg_left hexp
              (mul_nonneg ha (Finset.prod_nonneg (fun i _ => hκ₀ _)))
        _ = _ := by ring
    · rw [clusterCoeff_eq_zero_of_not_connected G hconn]
      simp
  -- the bound at a fixed order
  have hn : ∀ n, ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
      G.localClusterTermAbs supp κ₀ Λ Y n * Real.exp (g Y) ≤ G.clusterWeight κ Λ s n := by
    intro n
    have hfact : (0 : ℝ) ≤ (n.factorial : ℝ)⁻¹ := by positivity
    unfold clusterWeight
    calc ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
          G.localClusterTermAbs supp κ₀ Λ Y n * Real.exp (g Y)
        ≤ ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y, (n.factorial : ℝ)⁻¹ *
            ∑ X ∈ ((Fintype.piFinset fun _ : Fin n => Λ).filter
              (fun X => Finset.univ.biUnion (fun i => supp (X i)) = Y)),
              |(G.clusterCoeff X : ℝ)| * ∏ i, κ (X i) := by
          refine Finset.sum_le_sum (fun Y _ => ?_)
          unfold localClusterTermAbs
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hfact
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum (fun X hX => ?_)
          rw [Finset.mem_filter] at hX
          rw [← hX.2]
          exact hterm X
      _ = (n.factorial : ℝ)⁻¹ * ∑ X ∈ (Fintype.piFinset fun _ : Fin n => Λ).filter
            (fun X => b ∈ Finset.univ.biUnion (fun i => supp (X i))),
              |(G.clusterCoeff X : ℝ)| * ∏ i, κ (X i) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_fiberwise_of_maps_to
            (s := (Fintype.piFinset fun _ : Fin n => Λ).filter
              (fun X => b ∈ Finset.univ.biUnion (fun i => supp (X i))))
            (t := (Λ.biUnion supp).powerset.filter (fun Y => b ∈ Y))
            (g := fun X => Finset.univ.biUnion (fun i => supp (X i))) (fun X hX => ?_)]
          · refine Finset.sum_congr rfl fun Y hY => ?_
            have hbY := (Finset.mem_filter.mp hY).2
            rw [Finset.filter_filter]
            refine Finset.sum_congr (Finset.filter_congr fun X _ => ?_) fun _ _ => rfl
            exact ⟨fun h => ⟨h ▸ hbY, h⟩, fun h => h.2⟩
          · rw [Finset.mem_filter] at hX ⊢
            refine ⟨?_, hX.2⟩
            rw [Finset.mem_powerset]
            intro b' hb'
            obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hb'
            exact Finset.mem_biUnion.mpr ⟨X i, Fintype.mem_piFinset.mp hX.1 i, hi⟩
      _ = (n.factorial : ℝ)⁻¹ * ∑ X ∈ (Fintype.piFinset fun _ : Fin n => Λ).filter
            (fun X => ∃ i, X i ∈ s), |(G.clusterCoeff X : ℝ)| * ∏ i, κ (X i) := by
          congr 1
          refine Finset.sum_congr (Finset.filter_congr fun X hX => ?_) fun _ _ => rfl
          rw [Fintype.mem_piFinset] at hX
          simp [hs, hX]
  calc ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
        (∑' n, G.localClusterTermAbs supp κ₀ Λ Y n) * Real.exp (g Y)
      = ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
          ∑' n, G.localClusterTermAbs supp κ₀ Λ Y n * Real.exp (g Y) :=
        Finset.sum_congr rfl fun Y _ => (tsum_mul_right).symm
    _ = ∑' n, ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
          G.localClusterTermAbs supp κ₀ Λ Y n * Real.exp (g Y) :=
        (Summable.tsum_finsetSum (fun Y _ => (hsum Y).mul_right _)).symm
    _ ≤ ∑' n, G.clusterWeight κ Λ s n :=
        Summable.tsum_le_tsum hn (summable_sum (fun Y _ => (hsum Y).mul_right _))
          (h.summable_clusterWeight hκ0 Λ s)
    _ ≤ ∑ v ∈ Λ with v ∈ s, κ v * Real.exp (a v) := h.tsum_clusterWeight_le hκ0 Λ s
    _ = ∑ x ∈ Λ with b ∈ supp x, κ x * Real.exp (a x) := by
        congr 1
        ext x
        simp [hs]

/-- **The weighted local bound, absolutely** (CMP 116 (2.39)–(2.40)): with a weight `g ≥ 0` on
supports, subadditive along connected clusters up to `c ≥ 0` per added polymer, and the criterion
for the majorant `κ x = κ₀ x e^{g (supp x) + c}` of the activities, the local series containing a
block `b` satisfy `∑_{Y ∋ b} (∑ₙ ‖P_n(Y)‖) e^{g Y} ≤ ∑_{x ∈ Λ, b ∈ supp x} κ x e^{a x}`, where
`P_n(Y) = localClusterTerm Y n`. -/
theorem sum_tsum_norm_localClusterTerm_mul_exp_le {κ₀ : α → ℝ} (g : Finset B → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hg : ∀ Y, 0 ≤ g Y)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (G.clusterGraph X).Connected →
      g (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, g (supp (X i)) + c * n)
    (hκ : ∀ x, κ x = κ₀ x * Real.exp (g (supp x) + c)) (h : G.KoteckyPreissCriterion κ a)
    (hw : ∀ x, ‖w x‖ ≤ κ₀ x) (Λ : Finset α) (b : B) :
    ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y, (∑' n, ‖G.localClusterTerm supp w Λ Y n‖) *
        Real.exp (g Y) ≤
      ∑ x ∈ Λ with b ∈ supp x, κ x * Real.exp (a x) := by
  have hκ₀ : ∀ x, 0 ≤ κ₀ x := fun x => (norm_nonneg _).trans (hw x)
  have hwκ : ∀ x, ‖w x‖ ≤ κ x := fun x => by
    rw [hκ x]
    exact (hw x).trans (le_mul_of_one_le_right (hκ₀ x) (Real.one_le_exp (add_nonneg (hg _) hc)))
  have hκ0 : ∀ x, 0 ≤ κ x := fun x => (norm_nonneg _).trans (hwκ x)
  refine le_trans (Finset.sum_le_sum fun Y _ => mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    (sum_tsum_localClusterTermAbs_mul_exp_le supp g hc hg hG3 hκ h hκ₀ Λ b)
  refine Summable.tsum_le_tsum (fun n => norm_localClusterTerm_le_abs supp (fun x _ => hw x) Y n)
    (h.summable_localClusterTerm supp hwκ Λ Y) ?_
  exact Summable.of_nonneg_of_le (fun n => localClusterTermAbs_nonneg supp (fun x _ => hκ₀ x) Y n)
    (fun n => (localClusterTermAbs_mono supp (fun x _ => hκ₀ x) (fun x _ => by
      rw [hκ x]; exact le_mul_of_one_le_right (hκ₀ x) (Real.one_le_exp (add_nonneg (hg _) hc)))
        Y n).trans (localClusterTermAbs_le_clusterWeight supp (fun x _ => hκ0 x) Y n))
    (h.summable_clusterWeight hκ0 Λ Λ)

/-- **The weighted local bound** (CMP 116 (2.39)–(2.40)): under the hypotheses of
`sum_tsum_norm_localClusterTerm_mul_exp_le`, the local terms containing a block `b` satisfy
`∑_{Y ∋ b} ‖P(Y)‖ e^{g Y} ≤ ∑_{x ∈ Λ, b ∈ supp x} κ x e^{a x}`. -/
theorem sum_norm_localClusterSum_mul_exp_le {κ₀ : α → ℝ} (g : Finset B → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hg : ∀ Y, 0 ≤ g Y)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (G.clusterGraph X).Connected →
      g (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, g (supp (X i)) + c * n)
    (hκ : ∀ x, κ x = κ₀ x * Real.exp (g (supp x) + c)) (h : G.KoteckyPreissCriterion κ a)
    (hw : ∀ x, ‖w x‖ ≤ κ₀ x) (Λ : Finset α) (b : B) :
    ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y, ‖G.localClusterSum supp w Λ Y‖ *
        Real.exp (g Y) ≤
      ∑ x ∈ Λ with b ∈ supp x, κ x * Real.exp (a x) := by
  have hwκ : ∀ x, ‖w x‖ ≤ κ x := fun x => by
    rw [hκ x]
    exact (le_mul_of_one_le_right ((norm_nonneg _).trans (hw x))
      (Real.one_le_exp (add_nonneg (hg _) hc))).trans' (hw x)
  refine le_trans (Finset.sum_le_sum fun Y _ => mul_le_mul_of_nonneg_right
    (norm_tsum_le_tsum_norm (h.summable_localClusterTerm supp hwκ Λ Y)) (Real.exp_pos _).le)
    (sum_tsum_norm_localClusterTerm_mul_exp_le supp g hc hg hG3 hκ h hw Λ b)

/-- **The Kotecký–Preiss criterion from a weighted entropy bound.** Let every block `b` carry a
budget `ω b`. If incompatible polymers have overlapping supports and, for every block `b` and
finite family `s`, `∑_{x ∈ s, b ∈ supp x} W x e^{a x} ≤ ω b` with `a x = ∑_{b ∈ supp x} ω b`, then
the criterion holds for `W` with the budget `a`. The constant budget `ω b = A` is
`KoteckyPreissCriterion.of_entropy`; a block standing for a whole region (a contracted large-field
region) carries a budget of its own. -/
theorem of_weightedEntropy (hne : ∀ x, (supp x).Nonempty)
    (hG : ∀ x y, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (ω : B → ℝ) (W : α → ℝ)
    (hW : ∀ x, 0 ≤ W x)
    (hent : ∀ (b : B) (s : Finset α),
      ∑ x ∈ s with b ∈ supp x, W x * Real.exp (∑ b' ∈ supp x, ω b') ≤ ω b) :
    G.KoteckyPreissCriterion W (fun x => ∑ b ∈ supp x, ω b) where
  budget_nonneg x := by
    refine Finset.sum_nonneg fun b hb => ?_
    have h1 := hent b {x}
    simp only [Finset.filter_singleton, hb, ↓reduceIte, Finset.sum_singleton] at h1
    exact le_trans (mul_nonneg (hW x) (Real.exp_pos _).le) h1
  neighborhood_budget v := by
    set N := G.closedNeighborFinset v
    calc ∑ u ∈ N, |W u| * Real.exp (∑ b' ∈ supp u, ω b')
        ≤ ∑ u ∈ N, ∑ b ∈ supp v,
            (if b ∈ supp u then W u * Real.exp (∑ b' ∈ supp u, ω b') else 0) := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          rw [abs_of_nonneg (hW u)]
          obtain ⟨b, hbv, hbu⟩ : ∃ b, b ∈ supp v ∧ b ∈ supp u := by
            have hov : ¬ Disjoint (supp v) (supp u) := by
              rcases (G.mem_closedNeighborFinset v).mp hu with rfl | hadj
              · exact Finset.not_disjoint_iff_nonempty_inter.mpr (by simpa using hne u)
              · exact hG v u hadj
            obtain ⟨b, hb⟩ := Finset.not_disjoint_iff.mp hov
            exact ⟨b, hb.1, hb.2⟩
          calc W u * Real.exp (∑ b' ∈ supp u, ω b')
              = (if b ∈ supp u then W u * Real.exp (∑ b' ∈ supp u, ω b') else 0) := by
                rw [ite_eq_left_of_eq_true _ _ (eq_true hbu)]
            _ ≤ _ := Finset.single_le_sum (f := fun b => (if b ∈ supp u then
                W u * Real.exp (∑ b' ∈ supp u, ω b') else 0))
                (fun _ _ => by
                  split_ifs
                  · exact mul_nonneg (hW _) (Real.exp_pos _).le
                  · exact le_rfl) hbv
      _ = ∑ b ∈ supp v, ∑ u ∈ N with b ∈ supp u, W u * Real.exp (∑ b' ∈ supp u, ω b') := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => (Finset.sum_filter _ _).symm
      _ ≤ ∑ b ∈ supp v, ω b := Finset.sum_le_sum (fun b _ => hent b N)

omit [DecidableEq α] [DecidableEq B] in
/-- The constant block budget `A` gives the budget `A #supp x`. -/
theorem sum_const_budget (A : ℝ) (x : α) : ∑ _b ∈ supp x, A = A * (supp x).card := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **The Kotecký–Preiss criterion from an entropy bound.** If incompatible polymers have
overlapping supports and, for every block `b` and finite family `s`,
`∑_{x ∈ s, b ∈ supp x} W x e^{A #supp x} ≤ A`, then the criterion holds for `W` with
`a x = A #supp x`: the weighted criterion `of_weightedEntropy` with the constant budget `A`. -/
theorem of_entropy (hne : ∀ x, (supp x).Nonempty)
    (hG : ∀ x y, G.Adj x y → ¬ Disjoint (supp x) (supp y)) {A : ℝ} (W : α → ℝ)
    (hW : ∀ x, 0 ≤ W x)
    (hent : ∀ (b : B) (s : Finset α),
      ∑ x ∈ s with b ∈ supp x, W x * Real.exp (A * (supp x).card) ≤ A) :
    G.KoteckyPreissCriterion W (fun x => A * (supp x).card) := by
  have h := of_weightedEntropy supp hne hG (fun _ => A) W hW fun b s => by
    simpa only [sum_const_budget] using hent b s
  simp only [sum_const_budget] at h
  exact h

end KoteckyPreissCriterion

/-! ### Polymers with a size -/

section Size

variable (d : Finset B → ℝ) {ε κ κ' κ₀ K₀ c c₁ : ℝ}

/-- The majorant `ε e^{-κ d} e^{κ' (d + c)}` of the activities of polymers with a size. -/
def sizeMajorant (ε κ κ' c : ℝ) (x : α) : ℝ :=
  ε * Real.exp (-κ * d (supp x)) * Real.exp (κ' * (d (supp x) + c))

omit [DecidableEq B] [DecidableEq α] [G.LocallyFinite] in
theorem sizeMajorant_nonneg (hε : 0 ≤ ε) (x : α) : 0 ≤ sizeMajorant supp d ε κ κ' c x := by
  unfold sizeMajorant; positivity

omit [DecidableEq α] [G.LocallyFinite] in
/-- **The entropy estimate for polymers with a size, with a budget per polymer**: let
`A = ε K₀ e^{θ + κ' c}`, let the polymers of `s` containing the block `b` satisfy
`A #supp x ≤ θ (1 + d (supp x))`, let (G2) `∑_{x ∈ s, b ∈ supp x} e^{-κ₀ d (supp x)} ≤ K₀` hold, and
`κ ≥ κ' + κ₀ + θ`. Then `∑_{x ∈ s, b ∈ supp x} sizeMajorant x e^{A #supp x} ≤ A`. -/
theorem sum_sizeMajorant_mul_exp_le_of_forall {θ : ℝ} (hε : 0 ≤ ε) (hd : ∀ Y, 0 ≤ d Y) {b : B}
    {s : Finset α}
    (hθ : ∀ x ∈ s, b ∈ supp x →
      ε * K₀ * Real.exp (θ + κ' * c) * (supp x).card ≤ θ * (1 + d (supp x)))
    (hG2 : ∑ x ∈ s with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀) (hκ : κ' + κ₀ + θ ≤ κ) :
    ∑ x ∈ s with b ∈ supp x, sizeMajorant supp d ε κ κ' c x *
      Real.exp ((ε * K₀ * Real.exp (θ + κ' * c)) * (supp x).card) ≤
        ε * K₀ * Real.exp (θ + κ' * c) := by
  set A : ℝ := ε * K₀ * Real.exp (θ + κ' * c) with hAdef
  have hterm : ∀ x ∈ s, b ∈ supp x →
      sizeMajorant supp d ε κ κ' c x * Real.exp (A * (supp x).card) ≤
        ε * Real.exp (θ + κ' * c) * Real.exp (-κ₀ * d (supp x)) := by
    intro x hxs hbx
    have h1 := hθ x hxs hbx
    have h2 := mul_nonneg (sub_nonneg.2 hκ) (hd (supp x))
    calc sizeMajorant supp d ε κ κ' c x * Real.exp (A * (supp x).card)
        = ε * Real.exp (-κ * d (supp x) + κ' * (d (supp x) + c) + A * (supp x).card) := by
          unfold sizeMajorant
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ ε * Real.exp ((θ + κ' * c) + (-κ₀ * d (supp x))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hε
          nlinarith
      _ = _ := by rw [Real.exp_add]; ring
  calc ∑ x ∈ s with b ∈ supp x, sizeMajorant supp d ε κ κ' c x * Real.exp (A * (supp x).card)
      ≤ ∑ x ∈ s with b ∈ supp x, ε * Real.exp (θ + κ' * c) * Real.exp (-κ₀ * d (supp x)) :=
        Finset.sum_le_sum fun x hx =>
          hterm x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
    _ = ε * Real.exp (θ + κ' * c) * ∑ x ∈ s with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) := by
        rw [Finset.mul_sum]
    _ ≤ ε * Real.exp (θ + κ' * c) * K₀ := mul_le_mul_of_nonneg_left hG2 (by positivity)
    _ = A := by rw [hAdef]; ring

omit [DecidableEq α] [G.LocallyFinite] in
/-- The entropy estimate behind the size corollary: under (G1), (G2), `κ ≥ κ' + κ₀ + c₁` and
`A := ε K₀ e^{c₁ + κ' c} ≤ 1`, every finite family satisfies
`∑_{x ∈ s, b ∈ supp x} sizeMajorant x e^{A #supp x} ≤ A`. -/
theorem sum_sizeMajorant_mul_exp_le (hε : 0 ≤ ε) (hd : ∀ Y, 0 ≤ d Y)
    (hG1 : ∀ x, ((supp x).card : ℝ) ≤ c₁ * (1 + d (supp x)))
    (hG2 : ∀ (b : B) (s : Finset α), ∑ x ∈ s with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀)
    (hκ : κ' + κ₀ + c₁ ≤ κ) (hA : ε * K₀ * Real.exp (c₁ + κ' * c) ≤ 1) (b : B)
    (s : Finset α) :
    ∑ x ∈ s with b ∈ supp x, sizeMajorant supp d ε κ κ' c x *
      Real.exp ((ε * K₀ * Real.exp (c₁ + κ' * c)) * (supp x).card) ≤
        ε * K₀ * Real.exp (c₁ + κ' * c) :=
  sum_sizeMajorant_mul_exp_le_of_forall supp d hε hd
    (fun x _ _ => (mul_le_of_le_one_left (Nat.cast_nonneg _) hA).trans (hG1 x)) (hG2 b s) hκ

omit [DecidableEq α] [G.LocallyFinite] in
/-- **The entropy estimate with a small budget**: as `sum_sizeMajorant_mul_exp_le`, with the loss
`c₁` in the decay rate replaced by any `θ ≥ A c₁`, `A = ε K₀ e^{θ + κ' c}`. For small activities
`A c₁ ≪ 1`, so the decay rate loses `κ₀ + θ` instead of `κ₀ + c₁`. -/
theorem sum_sizeMajorant_mul_exp_le_of_mul_le {θ : ℝ} (hε : 0 ≤ ε) (hK₀ : 0 ≤ K₀)
    (hd : ∀ Y, 0 ≤ d Y) {b : B} {s : Finset α}
    (hG1 : ∀ x ∈ s, b ∈ supp x → ((supp x).card : ℝ) ≤ c₁ * (1 + d (supp x)))
    (hG2 : ∑ x ∈ s with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀) (hκ : κ' + κ₀ + θ ≤ κ)
    (hθ : ε * K₀ * Real.exp (θ + κ' * c) * c₁ ≤ θ) :
    ∑ x ∈ s with b ∈ supp x, sizeMajorant supp d ε κ κ' c x *
      Real.exp ((ε * K₀ * Real.exp (θ + κ' * c)) * (supp x).card) ≤
        ε * K₀ * Real.exp (θ + κ' * c) := by
  refine sum_sizeMajorant_mul_exp_le_of_forall supp d hε hd (fun x hx hb => ?_) hG2 hκ
  have hA0 : 0 ≤ ε * K₀ * Real.exp (θ + κ' * c) := by positivity
  calc ε * K₀ * Real.exp (θ + κ' * c) * (supp x).card
      ≤ ε * K₀ * Real.exp (θ + κ' * c) * (c₁ * (1 + d (supp x))) :=
        mul_le_mul_of_nonneg_left (hG1 x hx hb) hA0
    _ = ε * K₀ * Real.exp (θ + κ' * c) * c₁ * (1 + d (supp x)) := by ring
    _ ≤ θ * (1 + d (supp x)) := mul_le_mul_of_nonneg_right hθ (by linarith [hd (supp x)])

/-- **Polymers with a size satisfy the Kotecký–Preiss criterion** (balaban-lean PE-L): under
(G1), (G2), `κ ≥ κ' + κ₀ + c₁` and `A = ε K₀ e^{c₁ + κ' c} ≤ 1`, with overlapping supports for
incompatible polymers, the criterion holds for `sizeMajorant` and `a x = A #supp x`. -/
theorem KoteckyPreissCriterion.of_size (hne : ∀ x, (supp x).Nonempty)
    (hG : ∀ x y, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε) (hd : ∀ Y, 0 ≤ d Y)
    (hG1 : ∀ x, ((supp x).card : ℝ) ≤ c₁ * (1 + d (supp x)))
    (hG2 : ∀ (b : B) (s : Finset α), ∑ x ∈ s with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀)
    (hκ : κ' + κ₀ + c₁ ≤ κ) (hA : ε * K₀ * Real.exp (c₁ + κ' * c) ≤ 1) :
    G.KoteckyPreissCriterion (sizeMajorant supp d ε κ κ' c)
      (fun x => ε * K₀ * Real.exp (c₁ + κ' * c) * (supp x).card) :=
  KoteckyPreissCriterion.of_entropy supp hne hG _ (sizeMajorant_nonneg supp d hε)
    (sum_sizeMajorant_mul_exp_le supp d hε hd hG1 hG2 hκ hA)

omit [DecidableEq α] in
/-- **The absolute local terms of polymers with a size, from the weighted entropy estimate**: if
`∑_{x ∈ s, b ∈ supp x} sizeMajorant x e^{∑_{b′ ∈ supp x} ω b′} ≤ ω b` for every block `b` and
finite family `s`, then under (G3) the absolute local series of the majorant
`ε e^{-κ d (supp x)}` containing a block `b` satisfy
`∑_{Y ∋ b} (∑ₙ P_n^{abs}(Y)) e^{κ' d Y} ≤ ω b e^{-κ' c}`. -/
theorem sum_tsum_localClusterTermAbs_mul_exp_le_of_weightedEntropy
    (hne : ∀ x, (supp x).Nonempty)
    (hG : ∀ x y, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε) (hκ' : 0 ≤ κ')
    (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n) (ω : B → ℝ)
    (hent : ∀ (b : B) (s : Finset α), ∑ x ∈ s with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (∑ b' ∈ supp x, ω b') ≤ ω b)
    (Λ : Finset α) (b : B) :
    ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
        (∑' n, G.localClusterTermAbs supp (fun x => ε * Real.exp (-κ * d (supp x))) Λ Y n) *
          Real.exp (κ' * d Y) ≤
      ω b * Real.exp (-(κ' * c)) := by
  classical
  have hKP := KoteckyPreissCriterion.of_weightedEntropy supp hne hG ω _
    (sizeMajorant_nonneg supp d hε)
    hent
  set g : Finset B → ℝ := fun Y => κ' * (d Y + c) with hg
  have hg0 : ∀ Y, 0 ≤ g Y := fun Y => by have := hd Y; positivity
  have hG3' : ∀ (n : ℕ) (X : Fin (n + 1) → α), (G.clusterGraph X).Connected →
      g (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, g (supp (X i)) + 0 * n := by
    intro n X hX
    have h1 := hG3 n X hX
    simp only [hg, zero_mul, add_zero, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith
  have hmaj : ∀ x, sizeMajorant supp d ε κ κ' c x =
      ε * Real.exp (-κ * d (supp x)) * Real.exp (g (supp x) + 0) := fun x => by
    simp [sizeMajorant, hg]
  have hbound := KoteckyPreissCriterion.sum_tsum_localClusterTermAbs_mul_exp_le supp g le_rfl hg0
    hG3' hmaj hKP (fun x => by positivity) Λ b
  have hle : ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
      (∑' n, G.localClusterTermAbs supp (fun x => ε * Real.exp (-κ * d (supp x))) Λ Y n) *
        Real.exp (g Y) ≤ ω b := hbound.trans (hent b Λ)
  have e : ∀ Y : Finset B, Real.exp (g Y) = Real.exp (κ' * d Y) * Real.exp (κ' * c) :=
    fun Y => by rw [hg, ← Real.exp_add]; congr 1; ring
  have hc' : 0 < Real.exp (κ' * c) := Real.exp_pos _
  have : ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
      (∑' n, G.localClusterTermAbs supp (fun x => ε * Real.exp (-κ * d (supp x))) Λ Y n) *
        Real.exp (g Y) =
      (∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
        (∑' n, G.localClusterTermAbs supp (fun x => ε * Real.exp (-κ * d (supp x))) Λ Y n) *
          Real.exp (κ' * d Y)) * Real.exp (κ' * c) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun Y _ => by rw [e Y]; ring)
  rw [this] at hle
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hc']
  exact hle

omit [DecidableEq α] in
/-- **The absolute local terms of polymers with a size, from the entropy estimate**: if
`∑_{x ∈ s, b ∈ supp x} sizeMajorant x e^{A #supp x} ≤ A` for every block `b` and finite family `s`
(as given by `sum_sizeMajorant_mul_exp_le` or `sum_sizeMajorant_mul_exp_le_of_mul_le`), then under
(G3) the absolute local series of the majorant `ε e^{-κ d (supp x)}` containing a block `b` satisfy
`∑_{Y ∋ b} (∑ₙ P_n^{abs}(Y)) e^{κ' d Y} ≤ A e^{-κ' c}`. -/
theorem sum_tsum_localClusterTermAbs_mul_exp_le_of_entropy (hne : ∀ x, (supp x).Nonempty)
    (hG : ∀ x y, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε) (hκ' : 0 ≤ κ')
    (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n) {A : ℝ}
    (hent : ∀ (b : B) (s : Finset α),
      ∑ x ∈ s with b ∈ supp x, sizeMajorant supp d ε κ κ' c x * Real.exp (A * (supp x).card) ≤ A)
    (Λ : Finset α) (b : B) :
    ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
        (∑' n, G.localClusterTermAbs supp (fun x => ε * Real.exp (-κ * d (supp x))) Λ Y n) *
          Real.exp (κ' * d Y) ≤
      A * Real.exp (-(κ' * c)) :=
  sum_tsum_localClusterTermAbs_mul_exp_le_of_weightedEntropy supp d hne hG hε hκ' hc hd hG3
    (fun _ => A)
    (fun b s => by simpa only [KoteckyPreissCriterion.sum_const_budget] using hent b s) Λ b

omit [DecidableEq α] in
/-- **The localized cluster expansion for polymers with a size, from the weighted entropy
estimate, absolutely**: under the weighted entropy estimate, (G3) and
`‖w x‖ ≤ ε e^{-κ d (supp x)}`, the local series containing a block `b` satisfy
`∑_{Y ∋ b} (∑ₙ ‖P_n(Y)‖) e^{κ' d Y} ≤ ω b e^{-κ' c}`. -/
theorem sum_tsum_norm_localClusterTerm_mul_exp_le_of_weightedEntropy
    (hne : ∀ x, (supp x).Nonempty)
    (hG : ∀ x y, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε) (hκ' : 0 ≤ κ')
    (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n) (ω : B → ℝ)
    (hent : ∀ (b : B) (s : Finset α), ∑ x ∈ s with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (∑ b' ∈ supp x, ω b') ≤ ω b)
    {𝔸 : Type*}
    [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] {w : α → 𝔸}
    (hw : ∀ x, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) (Λ : Finset α) (b : B) :
    ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
        (∑' n, ‖G.localClusterTerm supp w Λ Y n‖) * Real.exp (κ' * d Y) ≤
      ω b * Real.exp (-(κ' * c)) := by
  classical
  have hKP := KoteckyPreissCriterion.of_weightedEntropy supp hne hG ω _
    (sizeMajorant_nonneg supp d hε)
    hent
  have hm : ∀ x, ε * Real.exp (-κ * d (supp x)) ≤ sizeMajorant supp d ε κ κ' c x := fun x =>
    le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg hκ' (add_nonneg (hd _) hc)))
  have hwκ : ∀ x, ‖w x‖ ≤ sizeMajorant supp d ε κ κ' c x := fun x => (hw x).trans (hm x)
  refine le_trans (Finset.sum_le_sum fun Y _ => mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    (sum_tsum_localClusterTermAbs_mul_exp_le_of_weightedEntropy supp d hne hG hε hκ' hc hd hG3
      ω hent Λ b)
  refine Summable.tsum_le_tsum (fun n => norm_localClusterTerm_le_abs supp (fun x _ => hw x) Y n)
    (hKP.summable_localClusterTerm supp hwκ Λ Y) ?_
  exact Summable.of_nonneg_of_le (fun n => localClusterTermAbs_nonneg supp
    (fun x _ => by positivity) Y n) (fun n => (localClusterTermAbs_mono supp
      (fun x _ => by positivity) (fun x _ => hm x) Y n).trans
        (localClusterTermAbs_le_clusterWeight supp (fun x _ => sizeMajorant_nonneg supp d hε x)
          Y n)) (hKP.summable_clusterWeight (sizeMajorant_nonneg supp d hε) Λ Λ)

omit [DecidableEq α] in
/-- **The localized cluster expansion for polymers with a size, from the entropy estimate,
absolutely**: if `∑_{x ∈ s, b ∈ supp x} sizeMajorant x e^{A #supp x} ≤ A` for every block `b` and
finite family `s` (as given by `sum_sizeMajorant_mul_exp_le` or
`sum_sizeMajorant_mul_exp_le_of_mul_le`), then under (G3) and `‖w x‖ ≤ ε e^{-κ d (supp x)}` the
local series containing a block `b` satisfy `∑_{Y ∋ b} (∑ₙ ‖P_n(Y)‖) e^{κ' d Y} ≤ A e^{-κ' c}`. -/
theorem sum_tsum_norm_localClusterTerm_mul_exp_le_of_entropy (hne : ∀ x, (supp x).Nonempty)
    (hG : ∀ x y, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε) (hκ' : 0 ≤ κ')
    (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n) {A : ℝ}
    (hent : ∀ (b : B) (s : Finset α),
      ∑ x ∈ s with b ∈ supp x, sizeMajorant supp d ε κ κ' c x * Real.exp (A * (supp x).card) ≤ A)
    {𝔸 : Type*}
    [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] {w : α → 𝔸}
    (hw : ∀ x, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) (Λ : Finset α) (b : B) :
    ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
        (∑' n, ‖G.localClusterTerm supp w Λ Y n‖) * Real.exp (κ' * d Y) ≤
      A * Real.exp (-(κ' * c)) :=
  sum_tsum_norm_localClusterTerm_mul_exp_le_of_weightedEntropy supp d hne hG hε hκ' hc hd hG3
    (fun _ => A)
    (fun b s => by simpa only [KoteckyPreissCriterion.sum_const_budget] using hent b s) hw Λ b

omit [DecidableEq α] in
/-- **The localized cluster expansion for polymers with a size, from the weighted entropy
estimate**: under the hypotheses of
`sum_tsum_norm_localClusterTerm_mul_exp_le_of_weightedEntropy`, the local terms containing a block
`b` satisfy `∑_{Y ∋ b} ‖P(Y)‖ e^{κ' d Y} ≤ ω b e^{-κ' c}`. -/
theorem sum_norm_localClusterSum_mul_exp_le_of_weightedEntropy
    (hne : ∀ x, (supp x).Nonempty)
    (hG : ∀ x y, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε) (hκ' : 0 ≤ κ')
    (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n) (ω : B → ℝ)
    (hent : ∀ (b : B) (s : Finset α), ∑ x ∈ s with b ∈ supp x,
      sizeMajorant supp d ε κ κ' c x * Real.exp (∑ b' ∈ supp x, ω b') ≤ ω b)
    {𝔸 : Type*}
    [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] {w : α → 𝔸}
    (hw : ∀ x, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) (Λ : Finset α) (b : B) :
    ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
        ‖G.localClusterSum supp w Λ Y‖ * Real.exp (κ' * d Y) ≤
      ω b * Real.exp (-(κ' * c)) := by
  classical
  have hKP := KoteckyPreissCriterion.of_weightedEntropy supp hne hG ω _
    (sizeMajorant_nonneg supp d hε)
    hent
  have hwκ : ∀ x, ‖w x‖ ≤ sizeMajorant supp d ε κ κ' c x := fun x =>
    (hw x).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg hκ' (add_nonneg (hd _) hc))))
  exact le_trans (Finset.sum_le_sum fun Y _ => mul_le_mul_of_nonneg_right
    (norm_tsum_le_tsum_norm (hKP.summable_localClusterTerm supp hwκ Λ Y)) (Real.exp_pos _).le)
    (sum_tsum_norm_localClusterTerm_mul_exp_le_of_weightedEntropy supp d hne hG hε hκ' hc hd
      hG3 ω hent hw Λ b)

omit [DecidableEq α] in
/-- **The localized cluster expansion for polymers with a size, from the entropy estimate**: under
the hypotheses of `sum_tsum_norm_localClusterTerm_mul_exp_le_of_entropy`, the local terms
containing a block `b` satisfy `∑_{Y ∋ b} ‖P(Y)‖ e^{κ' d Y} ≤ A e^{-κ' c}`. -/
theorem sum_norm_localClusterSum_mul_exp_le_of_entropy (hne : ∀ x, (supp x).Nonempty)
    (hG : ∀ x y, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε) (hκ' : 0 ≤ κ')
    (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n) {A : ℝ}
    (hent : ∀ (b : B) (s : Finset α),
      ∑ x ∈ s with b ∈ supp x, sizeMajorant supp d ε κ κ' c x * Real.exp (A * (supp x).card) ≤ A)
    {𝔸 : Type*}
    [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] {w : α → 𝔸}
    (hw : ∀ x, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) (Λ : Finset α) (b : B) :
    ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
        ‖G.localClusterSum supp w Λ Y‖ * Real.exp (κ' * d Y) ≤
      A * Real.exp (-(κ' * c)) :=
  sum_norm_localClusterSum_mul_exp_le_of_weightedEntropy supp d hne hG hε hκ' hc hd hG3
    (fun _ => A)
    (fun b s => by simpa only [KoteckyPreissCriterion.sum_const_budget] using hent b s) hw Λ b

omit [DecidableEq α] in
/-- **The localized cluster expansion for polymers with a size** (balaban-lean `pe_size`; the
shape of CMP 116 (2.39)–(2.41)): under (G1)–(G3) and `‖w x‖ ≤ ε e^{-κ d (supp x)}`, the local
terms containing a block `b` satisfy `∑_{Y ∋ b} ‖P(Y)‖ e^{κ' d Y} ≤ A e^{-κ' c}`,
`A = ε K₀ e^{c₁ + κ' c}`. The criterion of `KoteckyPreissCriterion.of_size` gives the rest:
`Z_Λ = exp (∑_Y P(Y))` (`KoteckyPreissCriterion.indepPartitionFunction_eq_exp`,
`KoteckyPreissCriterion.tsum_clusterTerm_eq_sum_localClusterSum`). -/
theorem sum_norm_localClusterSum_mul_exp_le_of_size (hne : ∀ x, (supp x).Nonempty)
    (hG : ∀ x y, G.Adj x y → ¬ Disjoint (supp x) (supp y)) (hε : 0 ≤ ε) (hκ' : 0 ≤ κ')
    (hc : 0 ≤ c) (hd : ∀ Y, 0 ≤ d Y)
    (hG1 : ∀ x, ((supp x).card : ℝ) ≤ c₁ * (1 + d (supp x)))
    (hG2 : ∀ (b : B) (s : Finset α), ∑ x ∈ s with b ∈ supp x, Real.exp (-κ₀ * d (supp x)) ≤ K₀)
    (hG3 : ∀ (n : ℕ) (X : Fin (n + 1) → α), (G.clusterGraph X).Connected →
      d (Finset.univ.biUnion fun i => supp (X i)) ≤ ∑ i, d (supp (X i)) + c * n)
    (hκ : κ' + κ₀ + c₁ ≤ κ) (hA : ε * K₀ * Real.exp (c₁ + κ' * c) ≤ 1) {𝔸 : Type*}
    [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [NormOneClass 𝔸] {w : α → 𝔸}
    (hw : ∀ x, ‖w x‖ ≤ ε * Real.exp (-κ * d (supp x))) (Λ : Finset α) (b : B) :
    ∑ Y ∈ (Λ.biUnion supp).powerset with b ∈ Y,
        ‖G.localClusterSum supp w Λ Y‖ * Real.exp (κ' * d Y) ≤
      ε * K₀ * Real.exp (c₁ + κ' * c) * Real.exp (-(κ' * c)) :=
  sum_norm_localClusterSum_mul_exp_le_of_entropy supp d hne hG hε hκ' hc hd hG3
    (sum_sizeMajorant_mul_exp_le supp d hε hd hG1 hG2 hκ hA) hw Λ b

end Size

end SimpleGraph
