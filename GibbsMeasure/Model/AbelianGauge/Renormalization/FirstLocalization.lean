/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LocalizationResummation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FiniteActivity
public import GibbsMeasure.Model.LatticeGauge.ParameterCubeCells

/-!
# The geometry and resummation of the first localization

NLM1 §5.1 (eq:rgnl-interpolation, eq:rgnl-localization, Lemma 5.2) for the first localization, in
which all weakening parameter kinds occur. The polymers are wall-connected sets of partition
`M`-cubes of the torus `(ℤ/n)³`. A parameter `q` meets the `M`-cubes `N q`; `P₀(X)` is the set of
parameters whose cubes lie in `X` (the parameter cubes contained in `X`), and the block set of
`(X, P)` is `Y'(X, P) = X ∪ ⋃_{q ∈ P} N q` (the `M`-cubes meeting `X` or a cube of `P₀(X) ∪ P`).

* `AbelianGauge.Polymer.weakeningCells`: the cubes met by the parameters of the three kinds
  `π_M`, `π_{LM}` (photon, MBM1 §5) and `π_k` (fermion, FBM1 §4.1); `#N q ≤ (2 L + 1)³`
  (`card_weakeningCells_le`), one parameter of each kind per home cube
  (`card_filter_weakeningHome_eq_le`), each `N q` nonempty and wall-connected;
* `AbelianGauge.Polymer.norm_localize_weakeningCells_le`: Lemma 5.2 for the first localization
  (`norm_localize_cells_le`) with `N_c = (2 L + 1)³` and `c_p = 3` ("at most `3 |Y|_M` parameter
  cubes are contained in `Y`"), under NLM1's radius condition `R - 1 ≥ e^{(2L+1)³ κ + log 6 c_X}`;
* `AbelianGauge.Polymer.interpolate_weakeningCells_eq_zero_of_not_connected`: the disconnected
  interpolated terms vanish for a family which only reads the parameters of the components
  attached to `X` (`Localization.interpolate_eq_zero_of_not_connected_cells` with `X' = X`);
* `AbelianGauge.Polymer.weightedCoeffNorm_firstActivity_le` (eq:rgnl-E3-bound from its inputs):
  for even first families `Gᵢ` with coefficients separately holomorphic on the polydisc and
  `‖∑ᵢ Gᵢ(s, X)‖_w ≤ B₀ e^{-κ' d_M(X)}`, and substitutions `sub_{Y,B}` that do not increase the
  norm from `w` to `w'` (`ExteriorAlgebra.weightedCoeffNorm_map_pairMap_substRows_le`),
  `‖E_{≤3}(Y)‖_{w'} ≤ 4 c_X K₀ B₀ e^{-(κ' - κ₀ - 1) d_M(Y)}`; at `B₀ = 2 e^{1/4 - 5ε}`
  (`AbelianGauge.sum_G₁_G₂_G₃_le`) and `κ' = κ` this is `8 c_X K₀ e^{1/4 - 5ε} e^{-a₁ d_M(Y)}`.

## References

* NLM1 (*The nonlinear renormalization step*), §5.1, Lemma 5.2 `lem:rgnl-resummation`, and §5.2,
  prop:rgnl-finite-locality.
* MBM1 (*Maxwell block analysis*), §5: the parameter cubes `π_M`, `π_{LM}`.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace Localization LatticeGauge

namespace AbelianGauge.Polymer

variable {n : ℕ} [NeZero n]

/-! ### The three parameter kinds of the first localization -/

variable {K L : ℕ}

variable (L) in
/-- **The cubes met by a weakening parameter** (NLM1 §5.1, the parameter kinds of the first
localization on the torus `(ℤ/n)³` of `M`-cubes): a photon reconstruction cube of `π_M` (half-side
`M` about the centre of the `M`-cube `c`) meets the cubes within one step of `c`; a photon
square-root cube of `π_{LM}` (half-side `L M` about the centre `L M c + ⌊L M/2⌋`, `n = L K`) meets
the cubes within `L` steps of the cube `L c + ⌊L/2⌋`
(`LatticeGauge.image_cubeIndex_filter_inParamCube`, `L` odd); a fermion partition cube of `π_k` is
one cube. -/
def weakeningCells : ((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n) →
    Finset (Fin 3 → ZMod n)
  | .inl (.inl c) => {x | InParamCube 1 c x}
  | .inl (.inr c) => {x | InParamCube L c x}
  | .inr c => {c}

variable (L) in
/-- The home cube of a weakening parameter: the cube of its centre (`c`, `L c + ⌊L/2⌋`, or the
partition cube itself). -/
def weakeningHome : ((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n) → Fin 3 → ZMod n
  | .inl (.inl c) => fun μ ↦ cubeCorner 1 n (c μ) + ((1 / 2 : ℕ) : ZMod n)
  | .inl (.inr c) => fun μ ↦ cubeCorner L n (c μ) + ((L / 2 : ℕ) : ZMod n)
  | .inr c => c

/-- **A weakening parameter meets at most `(2 L + 1)³` cubes** (`N_c` of NLM1 Lemma 5.2). -/
theorem card_weakeningCells_le (hL : 0 < L) :
    ∀ q : ((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n),
      #(weakeningCells L q) ≤ (2 * L + 1) ^ 3
  | .inl (.inl c) => (card_filter_inParamCube_le 1 c).trans (by
      rw [Fintype.card_fin]
      exact Nat.pow_le_pow_left (by omega) 3)
  | .inl (.inr c) => (card_filter_inParamCube_le (n := n) L c).trans (by rw [Fintype.card_fin])
  | .inr c => by
      rw [weakeningCells, card_singleton]
      exact Nat.one_le_pow _ _ (by omega)

theorem weakeningHome_mem_weakeningCells :
    ∀ q : ((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n),
      weakeningHome L q ∈ weakeningCells L q
  | .inl (.inl c) => mem_filter.2 ⟨mem_univ _, inParamCube_cubeCorner_add 1 c⟩
  | .inl (.inr c) => mem_filter.2 ⟨mem_univ _, inParamCube_cubeCorner_add L c⟩
  | .inr c => mem_singleton_self c

theorem weakeningCells_nonempty (q : ((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n)) :
    (weakeningCells L q).Nonempty :=
  ⟨_, weakeningHome_mem_weakeningCells q⟩

/-- **The cubes met by a weakening parameter are wall-connected.** -/
theorem preconnected_induce_weakeningCells :
    ∀ q : ((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n),
      ((cubeWallGraph (Fin 3) (ZMod n)).induce
        (weakeningCells L q : Set (Fin 3 → ZMod n))).Preconnected
  | .inl (.inl c) => preconnected_induce_filter_inParamCube 1 c
  | .inl (.inr c) => preconnected_induce_filter_inParamCube L c
  | .inr c => by
      rintro ⟨u, hu⟩ ⟨v, hv⟩
      simp only [weakeningCells, coe_singleton, Set.mem_singleton_iff] at hu hv
      subst hu hv
      rfl

/-- **One parameter of each kind per home cube** (NLM1 Lemma 5.2: "at most `3 |Y|_M` parameter
cubes are contained in `Y`"), for `n = L K`. -/
theorem card_filter_weakeningHome_eq_le [NeZero K] (hL : 0 < L) (hn : L * K = n)
    (x : Fin 3 → ZMod n) :
    #({q | weakeningHome L q = x} :
      Finset (((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n))) ≤ 3 := by
  classical
  have hone : ∀ {α : Type} [Fintype α] (f : α → Fin 3 → ZMod n), Function.Injective f →
      #({a | f a = x} : Finset α) ≤ 1 := fun f hf ↦
    card_le_one.2 fun a ha b hb ↦ hf ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  have hsub : ({q | weakeningHome L q = x} :
      Finset (((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n))) ⊆
      (({c | (fun μ ↦ cubeCorner 1 n (c μ) + ((1 / 2 : ℕ) : ZMod n)) = x} :
          Finset (Fin 3 → ZMod n)).map
          (Function.Embedding.inl.trans Function.Embedding.inl) ∪
        ({c | (fun μ ↦ cubeCorner L n (c μ) + ((L / 2 : ℕ) : ZMod n)) = x} :
          Finset (Fin 3 → ZMod K)).map
          (Function.Embedding.inr.trans Function.Embedding.inl)) ∪
        ({c | c = x} : Finset (Fin 3 → ZMod n)).map Function.Embedding.inr := by
    rintro ((c | c) | c) hq
    · simpa [weakeningHome] using (mem_filter.1 hq).2
    · simpa [weakeningHome] using (mem_filter.1 hq).2
    · simpa [weakeningHome] using ((mem_filter.1 hq).2).symm
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have h1 := hone _ (cubeCorner_add_injective (K := n) (one_mul n) one_pos)
  have h2 := hone _ (cubeCorner_add_injective (K := K) hn hL)
  have h3 := hone _ (Function.injective_id (α := Fin 3 → ZMod n))
  have h12 := card_union_le
    (({c | (fun μ ↦ cubeCorner 1 n (c μ) + ((1 / 2 : ℕ) : ZMod n)) = x} :
          Finset (Fin 3 → ZMod n)).map
      (Function.Embedding.inl.trans (Function.Embedding.inl (β := Fin 3 → ZMod n))))
    (({c | (fun μ ↦ cubeCorner L n (c μ) + ((L / 2 : ℕ) : ZMod n)) = x} :
          Finset (Fin 3 → ZMod K)).map
      (Function.Embedding.inr.trans (Function.Embedding.inl (β := Fin 3 → ZMod n))))
  rw [card_map, card_map] at h12
  rw [card_map]
  simp only [id] at h3
  omega

/-- **NLM1 Lemma 5.2 for the first localization** (eq:rgnl-resummation-bound with all parameter
kinds, `N_c = (2 L + 1)³`, `c_p = 3`): with `P₀(X)` the parameters whose cubes lie in `X` and
`Y'(X, P) = X ∪ ⋃_{q ∈ P} N q`, a family separately holomorphic on the polydisc of radius `R` with
`‖G(s, X)‖ ≤ B₀ e^{-κ' d_M(X)}` there, `κ₀ ≤ κ' ≤ κ` and NLM1's radius condition (Theorem A
(iii)) `R - 1 ≥ e^{(2L+1)³ κ + log (6 c_X)}` has, on every wall-connected `Y`,
`‖Loc G (Y)‖ ≤ 4 c_X K₀ B₀ e^{-(κ' - κ₀ - 1) d_M(Y)}`. -/
theorem norm_localize_weakeningCells_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NeZero K] (hL : 0 < L) (hn : L * K = n) (𝒳 : Finset (Finset (Fin 3 → ZMod n)))
    (h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧
      ((cubeWallGraph (Fin 3) (ZMod n)).induce (X : Set (Fin 3 → ZMod n))).Connected)
    (G : Finset (Fin 3 → ZMod n) →
      ((((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n)) → ℂ) → E) {R : ℝ}
    (hGd : ∀ X ∈ 𝒳, ∀ z ∈ Set.univ.pi (fun _ ↦ Metric.ball (0 : ℂ) R), ∀ i,
      DifferentiableOn ℂ (fun t ↦ G X (Function.update z i t)) (Metric.ball 0 R))
    {B₀ κ' κ : ℝ} (hB₀ : 0 ≤ B₀)
    (hG : ∀ X ∈ 𝒳, ∀ z ∈ Set.univ.pi (fun _ ↦ Metric.ball (0 : ℂ) R),
      ‖G X z‖ ≤ B₀ * Real.exp (-κ' * (torusFreeTreeLength n X).toReal))
    (hκ : decay₀ ≤ κ') (hκ' : κ' ≤ κ)
    (hR' : Real.exp ((2 * L + 1) ^ 3 * κ + Real.log (6 * sizeConst)) ≤ R - 1)
    (Y : Finset (Fin 3 → ZMod n))
    (hY : ((cubeWallGraph (Fin 3) (ZMod n)).induce (Y : Set (Fin 3 → ZMod n))).Connected) :
    ‖∑ X ∈ 𝒳, ∑ P ∈ (univ \ ({q | weakeningCells L q ⊆ X} : Finset _)).powerset with
        X ∪ P.biUnion (weakeningCells L) = Y,
        interpolate ({q | weakeningCells L q ⊆ X} : Finset _) P (G X)‖ ≤
      4 * sizeConst * count₀ * B₀ *
        Real.exp (-(κ' - decay₀ - 1) * (torusFreeTreeLength n Y).toReal) :=
  norm_localize_cells_le 𝒳 h𝒳 (weakeningCells L) (card_weakeningCells_le hL) (weakeningHome L)
    weakeningHome_mem_weakeningCells (by norm_num) (card_filter_weakeningHome_eq_le hL hn) G
    hGd hB₀ hG hκ hκ' (by convert hR' using 2; push_cast; ring_nf) Y hY

/-- **The disconnected interpolated terms of the first localization vanish** (the component
argument of NLM1 prop:rgnl-finite-locality, with `P₀(X)` the parameters whose cubes lie in `X`):
if `Y'(X, P) = X ∪ ⋃_{q ∈ P} N q` is not wall-connected and the family `F` only reads the
parameters of the components attached to `X` (it agrees at `t`, `t'` equal on a set `Y` of
parameters that is closed under stepping to active parameters meeting a common cube and contains
the active parameters meeting `X`), then `T_P F = 0`. Links by overlapping cells only; the print
links the fermion kind by face adjacency (QED3.tex 31a47c5 l.11607–11609); not usable for families
with fermion rows; see `interpolate_weakeningCells_eq_zero_of_not_connected_adj` (review RV112,
E1). -/
theorem interpolate_weakeningCells_eq_zero_of_not_connected {E : Type*} [AddCommGroup E]
    [NeZero K] {X : Finset (Fin 3 → ZMod n)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod n)).induce (X : Set (Fin 3 → ZMod n))).Connected)
    {P : Finset (((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n))}
    (hXP : ¬ ((cubeWallGraph (Fin 3) (ZMod n)).induce
      ((X ∪ P.biUnion (weakeningCells L) : Finset (Fin 3 → ZMod n)) :
        Set (Fin 3 → ZMod n))).Connected)
    {F : ((((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n)) → ℂ) → E}
    (hF : ∀ (Y : Finset (((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n)))
      (t t' : (((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n)) → ℂ),
      (∀ q ∈ Y, ∀ q', (weakeningCells L q ∩ weakeningCells L q').Nonempty →
        t q' ≠ 0 ∨ t' q' ≠ 0 → q' ∈ Y) →
      (∀ q ∈ Y, t q = t' q) →
      (∀ q, t q ≠ 0 ∨ t' q ≠ 0 → (weakeningCells L q ∩ X).Nonempty → q ∈ Y) → F t = F t') :
    interpolate ({q | weakeningCells L q ⊆ X} : Finset _) P F = 0 := by
  classical
  refine interpolate_eq_zero_of_not_connected_cells preconnected_induce_weakeningCells hX
    (fun q hq ↦ ?_) ?_ hF
  · rw [inter_eq_left.2 (mem_filter.1 hq).2]
    exact weakeningCells_nonempty q
  · have e : X ∪ (({q | weakeningCells L q ⊆ X} : Finset _) ∪ P).biUnion (weakeningCells L) =
        X ∪ P.biUnion (weakeningCells L) := by
      rw [union_biUnion, ← union_assoc, union_eq_left.2 (biUnion_subset.2 fun q hq ↦
        (mem_filter.1 hq).2)]
    rwa [e]

open ExteriorAlgebra in
/-- **The bound on `E_{≤3}` from its inputs** (NLM1 Proposition 5.4, eq:rgnl-E3-bound). Let the
first families `Gᵢ(s, X)`, `i ∈ T` (`G₁, G₂, G₃`), be even with coefficients separately
holomorphic on the polydisc of radius `R` of the weakening parameters, and
`‖∑ᵢ Gᵢ(s, X)‖_w ≤ B₀ e^{-κ' d_M(X)}` there; let the substitutions `sub_{Y,B}` not increase the
norm from `w` to `w'`. Then on every wall-connected `Y` the first activity
`E_{≤3}(Y) = ∑ᵢ sub_{Y,B} Loc Gᵢ (Y)` has
`‖E_{≤3}(Y)‖_{w'} ≤ 4 c_X K₀ B₀ e^{-(κ' - κ₀ - 1) d_M(Y)}`, provided `κ₀ ≤ κ' ≤ κ` and NLM1's
radius condition `R - 1 ≥ e^{(2L+1)³ κ + log (6 c_X)}`. -/
theorem weightedCoeffNorm_firstActivity_le {I T : Type*} [Fintype I] [LinearOrder I]
    [Fintype T] [NeZero K] (hL : 0 < L) (hn : L * K = n) {w w' : I ×ₗ Fin 2 → ℝ}
    [Fact (∀ q, 0 < w q)] (𝒳 : Finset (Finset (Fin 3 → ZMod n)))
    (h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧
      ((cubeWallGraph (Fin 3) (ZMod n)).induce (X : Set (Fin 3 → ZMod n))).Connected)
    (G : T → Finset (Fin 3 → ZMod n) →
      ((((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n)) → ℂ) →
        ExteriorAlgebra ℂ (I ×ₗ Fin 2 → ℂ))
    (hGe : ∀ i X s, G i X s ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (I ×ₗ Fin 2 → ℂ)))
    {R : ℝ}
    (hGd : ∀ i, ∀ X ∈ 𝒳, ∀ S, ∀ z ∈ Set.univ.pi (fun _ ↦ Metric.ball (0 : ℂ) R), ∀ p,
      DifferentiableOn ℂ (fun t ↦ (Pi.basisFun ℂ (I ×ₗ Fin 2)).ExteriorAlgebra.repr
        (G i X (Function.update z p t)) S) (Metric.ball 0 R))
    {B₀ κ' : ℝ} (hB₀ : 0 ≤ B₀)
    (hG : ∀ X ∈ 𝒳, ∀ s ∈ Set.univ.pi (fun _ ↦ Metric.ball (0 : ℂ) R),
      weightedCoeffNorm (Pi.basisFun ℂ (I ×ₗ Fin 2)) w (∑ i, G i X s) ≤
        B₀ * Real.exp (-κ' * (torusFreeTreeLength n X).toReal))
    (sub : Finset (Fin 3 → ZMod n) →
      ExteriorAlgebra ℂ (I ×ₗ Fin 2 → ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ (I ×ₗ Fin 2 → ℂ))
    (hsub : ∀ Y x, weightedCoeffNorm (Pi.basisFun ℂ (I ×ₗ Fin 2)) w' (sub Y x) ≤
      weightedCoeffNorm (Pi.basisFun ℂ (I ×ₗ Fin 2)) w x)
    (hκ : decay₀ ≤ κ') {κ : ℝ} (hκ' : κ' ≤ κ)
    (hR' : Real.exp ((2 * L + 1) ^ 3 * κ + Real.log (6 * sizeConst)) ≤ R - 1)
    (Y : Finset (Fin 3 → ZMod n))
    (hY : ((cubeWallGraph (Fin 3) (ZMod n)).induce (Y : Set (Fin 3 → ZMod n))).Connected) :
    weightedCoeffNorm (Pi.basisFun ℂ (I ×ₗ Fin 2)) w'
        (firstActivity 𝒳 (fun X ↦ ({q | weakeningCells L q ⊆ X} : Finset _))
          (fun X P ↦ X ∪ P.biUnion (weakeningCells L)) sub G Y) ≤
      4 * sizeConst * count₀ * B₀ *
        Real.exp (-(κ' - decay₀ - 1) * (torusFreeTreeLength n Y).toReal) := by
  classical
  set b := Pi.basisFun ℂ (I ×ₗ Fin 2)
  set e : Finset (Fin 3 → ZMod n) →
      ((((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n)) → ℂ) →
        ExteriorAlgebra ℂ (I ×ₗ Fin 2 → ℂ) := fun X s ↦ ∑ i, G i X s
  have heven : ∀ X s, e X s ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (I ×ₗ Fin 2 → ℂ)) :=
    fun X s ↦ sum_mem fun i _ ↦ hGe i X s
  set G' : Finset (Fin 3 → ZMod n) →
      ((((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n)) → ℂ) → WeightedEven b w :=
    fun X s ↦ ⟨e X s, heven X s⟩
  have hval : ∀ X s, WeightedEven.val b w (G' X s) = e X s := fun _ _ ↦ rfl
  have hGd' : ∀ X ∈ 𝒳, ∀ z ∈ Set.univ.pi (fun _ ↦ Metric.ball (0 : ℂ) R), ∀ p,
      DifferentiableOn ℂ (fun t ↦ G' X (Function.update z p t)) (Metric.ball 0 R) := by
    intro X hX z hz p
    refine WeightedEven.differentiableOn_of_repr b w fun S ↦ ?_
    simp only [hval, e, map_sum, Finsupp.finsetSum_apply]
    exact DifferentiableOn.fun_sum fun i _ ↦ hGd i X hX S z hz p
  have hG' : ∀ X ∈ 𝒳, ∀ z ∈ Set.univ.pi (fun _ ↦ Metric.ball (0 : ℂ) R),
      ‖G' X z‖ ≤ B₀ * Real.exp (-κ' * (torusFreeTreeLength n X).toReal) := by
    intro X hX z hz
    rw [WeightedEven.norm_def, hval]
    exact hG X hX z hz
  have hmain := norm_localize_weakeningCells_le hL hn 𝒳 h𝒳 G' hGd' hB₀ hG' hκ hκ' hR' Y hY
  have hfa : firstActivity 𝒳 (fun X ↦ ({q | weakeningCells L q ⊆ X} : Finset _))
      (fun X P ↦ X ∪ P.biUnion (weakeningCells L)) sub G Y =
      sub Y (localize 𝒳 (fun X ↦ ({q | weakeningCells L q ⊆ X} : Finset _))
        (fun X P ↦ X ∪ P.biUnion (weakeningCells L)) e Y) := by
    simp only [firstActivity, e]
    rw [localize_sum, map_sum]
  have hsum : WeightedEven.val b w (∑ X ∈ 𝒳, ∑ P ∈ (univ \ ({q | weakeningCells L q ⊆ X} :
      Finset _)).powerset with X ∪ P.biUnion (weakeningCells L) = Y,
        interpolate ({q | weakeningCells L q ⊆ X} : Finset _) P (G' X)) =
      localize 𝒳 (fun X ↦ ({q | weakeningCells L q ⊆ X} : Finset _))
        (fun X P ↦ X ∪ P.biUnion (weakeningCells L)) e Y := by
    simp only [localize, map_sum]
    refine sum_congr rfl fun X _ ↦ sum_congr rfl fun P _ ↦ ?_
    exact map_interpolate (WeightedEven.val b w).toAddMonoidHom _ P (G' X)
  rw [hfa]
  refine (hsub Y _).trans ?_
  rw [← hsum, ← WeightedEven.norm_def]
  exact hmain

end AbelianGauge.Polymer
