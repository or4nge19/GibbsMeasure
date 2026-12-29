/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingShift
public import GibbsMeasure.Model.LatticeGauge.LargeField.PieceCells
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLog.ExpMul
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary

/-!
# The natural regular-pair class and the small potential of a natural cube

`YM3/YM3_main.tex` @5d883a6: the class `𝔓_t^♮((Ω_n); α_0, α_1, γ_0)` of def:natural-regular-pair
(L20629–20666) on the bare torus `(ℤ/L^K N)^ι` (`BareSite`), with regions `Ω : ℕ → Finset` of
bare sites (`Ω n` the source's `Ω_n`), the natural cubes `𝖰_n^♮` of `PieceCells`
(`LevelBox.IsNatural`), the bare spacing `ξ = L^{-t}` and `ξ_n = L^n ξ` (`levelSpacing L t`,
`levelSpacing L (t - n)`, the units of `localResponseMaps`: `ξ_t = 1`); and the small potential
of the proof of lem:regular-local-inverse (eq:regular-piece-potential, L21319–21362).

* `IsNaturalRegularDecomposition n 𝔐 Ω W t α₀ α₁ γ₀ U A' P`: the decomposition `𝐔 = e^{iξA'} U`
  on the inner bare bonds of a region `W` (`twistedField`) with conditions (i)–(iv) at every level
  `m ≤ t`, read on `W` as the **local natural class** `𝔓_t^♮((Ω_n); α₀, α₁, γ₀)↾W` (L30737–30760);
  `naturalRegularPairs 𝔐 Ω W t α₀ α₁ γ₀`: the class, the pairs with such a decomposition. At
  `W = Ω₀` it is the class of def:natural-regular-pair. Witnesses:
  `one_zero_mem_naturalRegularPairs` (`W` the torus) and `pureGaugePair_mem_naturalRegularPairs`
  (a pure gauge on the inner bonds of any region `W`, `1` elsewhere: a pair of the local class
  which need not lie in the class of any larger region, `pureGaugePair`).
* `regularPiecePotential ξ V = (iξ)⁻¹ log V` (series logarithm): the potential `𝐀_κ` of a gauged
  field `V = 𝐔^u` (data). `regularPiecePotential_spec`: if `V = e^X e^Y` with `X, Y` traceless,
  `‖X‖ + ‖Y‖ ≤ 1/8`, then `e^{iξ𝐀} = V`, `𝐀` is traceless and `ξ‖𝐀‖ ≤ 2(‖X‖ + ‖Y‖)`.
* `exists_regularPiecePotential_of_isNatural`: **the sup clause of eq:regular-piece-potential on
  a natural cube**: for a decomposition in the class with `α₀ + α₁ ≤ 1/8` and a natural cube `q`
  of level `m`, a unitary gauge `u` and a traceless potential `𝐀` with `𝐔^u = e^{iξ𝐀}` on the
  inner bonds of `q` and `ξ_m |𝐀| ≤ 2(α₀ + α₁)` (the source's
  `Z = e^{iξA''} e^{iξA_0}`, `A'' = Ad(u) A'`, `ξ_n|𝐀_κ| ≤ 2(α_0 + α_1)`, L21336–21346).
* `rowGaugeDatum_of_isNatural`: **the per-row gauge datum of I-87-84** (L26797–26806) at a row `c`
  whose double block lies in a natural cube of level `m ≥ n(c) - 1`: a unitary gauge with
  `𝐔^u = e^{iηA'}` on `𝖣(c)`, `η = ξ/ξ_c`, `‖A'‖ ≤ 2L(α₀ + α₁)` — the premise `hgauge` of
  `rowConstraint_apply_eq_flat` (FlatAveragingRows) once `2L(α₀ + α₁) < c_av`.
* `topLinkCube`, `mem_sites_topLinkCube`, `constantFrame_rowGaugeDatum`: on the constant frame of
  the shift (L39373–39377) the double block of every row lies in a natural cube of the top level,
  so a pair of `𝔓_k^♮↾W` satisfies the premise `hgauge` of `constantFrame_averaging_estimates`
  and of the shift estimates (FlatAveragingShift, FlatAveragingTranspose,
  FlatAveragingTransposeVariation) at every row whose cube lies in `W`;
  `add_le_and_two_mul_mul_add_lt_of_le`: the printed `a_nl` (L26791–26795) gives the smallness
  premises.

Readings (labelled): (a) "a `G`-valued gauge `u` on its bare sites, and a real one-form `A` on its
inner bonds" — `u` is a map on all bare sites and `A` a field on all links, read on the sites
and inner bonds of the box `□` (`latticeBox`); `A` takes values in `𝔰𝔲(n)` in the convention
`U = e^{iξA}` (`Matrix.tracelessSelfAdjoint`); (b) the levels `n ≤ t` of the source; a site of
`𝓛_n = Ω_n ∖ Ω_{n+1}` is `x ∈ Ω n ∧ x ∉ Ω (n + 1)` (as `IsNatural`); (c) the covariant difference
of (iii) is YM3's `covariantDifference` (L19254–19262) at the real field `U`, imposed when its three
bonds are inner bonds of `W` (`GradCellOnLinks`); (d) the pair is read on the inner bonds of `W`
only; (e) the local class (L30737–30760) replaces `Ω₀` by `W`, `𝓛_n` by `𝓛_n ∩ W` and `𝖰_n^♮` by
the natural cubes `q ⊂ W`: a plaquette with corners in `W` has its base point in `W`, a bond or a
covariant difference on inner bonds of `W` is based in `W`, so `𝓛_n ∩ W` needs no separate clause;
the region `W ⊂ Ω₀` of the source is not part of the definition (the theorems that need it say
so).

Not here (lgt Divergences YM3-STEP-PROGRAMME [FLAT-AVERAGING]): the difference clause of
eq:regular-piece-potential (`ξ_{n+1}^2 |∇^ξ 𝐀_κ| ≤ 8L²(α_0 + α_1)`), the pieces `κ^{[2]}` and
lem:piece-geometry with lem:sharp-row-neighborhood (the natural cube of each row of a general
frame; on the constant frame it is `topLinkCube`).
-/

@[expose] public section

open Complex NormedSpace Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

section Class

variable {L N K : ℕ} [NeZero L] [NeZero N]

variable (n) in
/-- **A natural regular decomposition on a region** (def:natural-regular-pair, YM3 L20629–20666,
read on a region `W` as the local natural class `𝔓_t^♮((Ω_n); α₀, α₁, γ₀)↾W`, L30737–30760) of
a pair `P = (𝐔, 𝐉)` on the inner bare bonds of `W`: `𝐔 = e^{iξA'} U` there (`twistedField`),
`U` `SU(n)`-valued, `A'` `𝔰𝔩(n, ℂ)`-valued, such that at every level `m ≤ t`, with `ξ = L^{-t}`
and `ξ_m = L^m ξ`:
(i) a bare plaquette with corners in `W` and base point in `𝓛_m` has
  `|∂U(p) - I|, |∂𝐔(p) - I| < α₀ ξ² ξ_m⁻²`;
(ii) each natural cube `q ∈ 𝖰_m^♮` with `q ⊂ W` lies in a cubic box `q ⊂ □ ⊂ W` carrying an
  `SU(n)`-valued gauge `u` and a real one-form `A` with `U^u = e^{iξA}`, `ξ_m|A| ≤ α₀`,
  `ξ_m²|∇^ξ A| ≤ α₀` on its inner bonds (the ordinary first difference);
(iii) a positive inner bond `b` of `W` with `b₋ ∈ 𝓛_m` has `ξ_m |A'(b)| < α₁`, and a covariant
  difference based at `x ∈ 𝓛_m` whose three bonds are inner bonds of `W` has
  `ξ_m² |∇^U_μ A'_ν(x)| < α₁`;
(iv) a positive inner bond `b` of `W` with `b₋ ∈ 𝓛_m` has `|𝐉(b)| < γ₀ ξ_m⁻³`.
At `W = Ω₀` these are conditions (i)–(iv) of def:natural-regular-pair. -/
def IsNaturalRegularDecomposition (𝔐 : ℕ) (Ω : ℕ → Finset (BareSite ι L N K))
    (W : Finset (BareSite ι L N K)) (t : ℕ) (α₀ α₁ γ₀ : ℝ) (U : RealConfig ι n (BareSite ι L N K))
    (A' : Form ι n (BareSite ι L N K)) (P : Pair ι n (BareSite ι L N K)) : Prop :=
  (∀ b ∈ innerBonds (Pi.single · 1) W, P.1 b = twistedField (levelSpacing L t)
    (fun l ↦ (A' l : Matrix n n ℂ)) (fun l ↦ Matrix.specialUnitaryGroup.toUnitary (U l)) b) ∧
  ∀ m ≤ t,
    (∀ p : LatticePlaquette (BareSite ι L N K) ι, p.corners (Pi.single · 1) ⊆ ↑W →
      p.site ∈ Ω m → p.site ∉ Ω (m + 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ < α₀ * levelSpacing L t ^ 2 / levelSpacing L (t - m) ^ 2 ∧
      ‖((plaquetteHolonomy (Pi.single · 1) P.1 p : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ <
        α₀ * levelSpacing L t ^ 2 / levelSpacing L (t - m) ^ 2) ∧
    (∀ q : LevelBox ι L N K 𝔐, q.level = m → q.IsNatural Ω t → q.sites ⊆ ↑W →
      ∃ (x₀ : BareSite ι L N K) (s : ℕ), q.sites ⊆ latticeBox (Pi.single · 1) x₀ s ∧
        latticeBox (Pi.single · 1) x₀ s ⊆ ↑W ∧
        ∃ (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ)
          (A : LatticeLink (BareSite ι L N K) ι → Matrix.tracelessSelfAdjoint n),
          ∀ l : LatticeLink (BareSite ι L N K) ι,
            l.IsInner (Pi.single · 1) (latticeBox (Pi.single · 1) x₀ s) →
            ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
                Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
              exp (I • ((levelSpacing L t : ℂ) • (A l : Matrix n n ℂ))) ∧
            levelSpacing L (t - m) * ‖(A l : Matrix n n ℂ)‖ ≤ α₀ ∧
            ∀ ν : ι, (⟨l.site + Pi.single ν 1, l.dir⟩ : LatticeLink (BareSite ι L N K) ι).IsInner
                (Pi.single · 1) (latticeBox (Pi.single · 1) x₀ s) →
              levelSpacing L (t - m) ^ 2 * ‖latticeGrad (Pi.single · 1) (levelSpacing L t)
                (fun l ↦ (A l : Matrix n n ℂ)) ν l‖ ≤ α₀) ∧
    (∀ b ∈ innerBonds (Pi.single · 1) W, b.site ∈ Ω m → b.site ∉ Ω (m + 1) →
      levelSpacing L (t - m) * ‖(A' b : Matrix n n ℂ)‖ < α₁) ∧
    (∀ (x : BareSite ι L N K) (μ ν : ι), x ∈ Ω m → x ∉ Ω (m + 1) →
      GradCellOnLinks (Pi.single · 1) (· ∈ innerBonds (Pi.single · 1) W) ⟨x, ν⟩ μ →
      levelSpacing L (t - m) ^ 2 * ‖(covariantDifference n (Pi.single · 1) (levelSpacing L t)
        (fun l ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U l))) μ ⟨x, ν⟩ A' :
          Matrix n n ℂ)‖ < α₁) ∧
    ∀ b ∈ innerBonds (Pi.single · 1) W, b.site ∈ Ω m → b.site ∉ Ω (m + 1) →
      ‖P.2 b‖ < γ₀ / levelSpacing L (t - m) ^ 3

variable (n) in
/-- **The local natural class** `𝔓_t^♮((Ω_n); α₀, α₁, γ₀)↾W` (YM3 L30737–30760; at `W = Ω₀`
the class `𝔓_t^♮((Ω_n); α₀, α₁, γ₀)` of def:natural-regular-pair, L20634–20666): the pairs
`(𝐔, 𝐉)` on the inner bare bonds of `W` with a natural regular decomposition `𝐔 = e^{iξA'} U` on
`W` (`IsNaturalRegularDecomposition`). The real factor and its gauge witnesses need not extend
beyond `W`. -/
def naturalRegularPairs (𝔐 : ℕ) (Ω : ℕ → Finset (BareSite ι L N K))
    (W : Finset (BareSite ι L N K)) (t : ℕ) (α₀ α₁ γ₀ : ℝ) : Set (Pair ι n (BareSite ι L N K)) :=
  {P | ∃ (U : RealConfig ι n (BareSite ι L N K)) (A' : Form ι n (BareSite ι L N K)),
    IsNaturalRegularDecomposition n 𝔐 Ω W t α₀ α₁ γ₀ U A' P}

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- On the torus `(ℤ/T)^ι` the box of side `T - 1` at `0` is every site. -/
theorem latticeBox_zero_eq_univ [DecidableEq ι] [Fintype ι] {T : ℕ} [NeZero T] :
    latticeBox (Pi.single · 1) (0 : ι → ZMod T) (T - 1) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ⟨fun i ↦ (x i).val, fun i ↦ ?_, ?_⟩
  · have := ZMod.val_lt (x i)
    change (x i).val ≤ T - 1
    omega
  · funext j
    rw [zero_add, Finset.sum_apply, Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [Pi.smul_apply]
      dsimp only
      rw [Pi.single_eq_of_ne hij.symm, smul_zero]) (fun h ↦ absurd (mem_univ j) h), Pi.smul_apply]
    dsimp only
    rw [Pi.single_eq_same, nsmul_one, ZMod.natCast_zmod_val]

/-- **Witness of the class**: on the region `W = 𝕋` (the torus), the trivial pair `(1, 0)` (with
`U = 1`, `A' = 0`) lies in `𝔓_t^♮` at all positive constants. -/
theorem one_zero_mem_naturalRegularPairs (𝔐 : ℕ) (Ω : ℕ → Finset (BareSite ι L N K))
    {W : Finset (BareSite ι L N K)} (t : ℕ) (hW : W = univ) {α₀ α₁ γ₀ : ℝ} (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (hγ₀ : 0 < γ₀) :
    ((1, 0) : Pair ι n (BareSite ι L N K)) ∈ naturalRegularPairs n 𝔐 Ω W t α₀ α₁ γ₀ := by
  have hξ (j : ℕ) : 0 < levelSpacing L j := levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j
  have hbound (m : ℕ) : 0 < α₀ * levelSpacing L t ^ 2 / levelSpacing L (t - m) ^ 2 := by
    have := hξ t
    have := hξ (t - m)
    positivity
  refine ⟨1, 0, fun b _ ↦ ?_, fun m _ ↦ ⟨fun p _ _ _ ↦ ?_, fun q _ _ _ ↦ ?_, fun b _ _ _ ↦ ?_,
    fun x μ ν _ _ _ ↦ ?_, fun b _ _ _ ↦ ?_⟩⟩
  · have h0 : (fun l : LatticeLink (BareSite ι L N K) ι ↦
        (((0 : Form ι n (BareSite ι L N K)) l : tracelessSubmodule n) : Matrix n n ℂ)) = 0 := rfl
    rw [h0, twistedField_zero]
    exact Units.ext (by simp)
  · simp only [plaquetteHolonomy, squareHolonomy, Pi.one_apply, mul_one, inv_one,
      OneMemClass.coe_one, sub_self, norm_zero, Units.val_one]
    exact ⟨hbound m, hbound m⟩
  · refine ⟨0, towerSize L N K - 1, by rw [latticeBox_zero_eq_univ]; exact Set.subset_univ _,
      by rw [latticeBox_zero_eq_univ, hW, coe_univ], 1, 0, fun l _ ↦ ⟨?_, ?_, fun ν _ ↦ ?_⟩⟩
    · simp [gaugeTransform_apply]
    · simp [hα₀.le]
    · simp [latticeGrad_apply, hα₀.le]
  · simp [hα₁]
  · simp [covariantDifference, hα₁]
  · have := hξ (t - m)
    simp only [Pi.zero_apply, norm_zero]
    positivity

end Class

section Box

variable {L N K : ℕ} [NeZero L] [NeZero N]

omit [LinearOrder ι] in
/-- **The coordinates of a lattice box on the torus**: for `S < T`, a site `x` of `(ℤ/T)^ι` lies in
the box of side `S` at `x₀` iff every coordinate of `x - x₀` has residue at most `S`. -/
theorem mem_latticeBox_iff_val [DecidableEq ι] {T S : ℕ} [NeZero T] (hS : S < T)
    (x₀ x : ι → ZMod T) :
    x ∈ latticeBox (Pi.single · 1) x₀ S ↔ ∀ ν, (x ν - x₀ ν).val ≤ S := by
  have hsum : ∀ (t : ι → ℕ) (ν : ι),
      (∑ i, t i • (Pi.single i 1 : ι → ZMod T)) ν = (t ν : ZMod T) := fun t ν ↦ by
    simp [Finset.sum_apply, Pi.single_apply]
  constructor
  · rintro ⟨t, ht, rfl⟩ ν
    rw [Pi.add_apply, hsum, add_sub_cancel_left, ZMod.val_natCast,
      Nat.mod_eq_of_lt ((ht ν).trans_lt hS)]
    exact ht ν
  · intro h
    refine ⟨fun ν ↦ (x ν - x₀ ν).val, h, funext fun ν ↦ ?_⟩
    rw [Pi.add_apply, hsum, ZMod.natCast_zmod_val, add_sub_cancel]

omit [LinearOrder ι] in
/-- **A box of side `S < T` on the torus `(ℤ/T)^ι` is injective.** -/
theorem isInjectiveBox_of_lt [DecidableEq ι] {T S : ℕ} (hS : S < T)
    (x₀ : ι → ZMod T) : IsInjectiveBox (Pi.single · 1) x₀ S := by
  intro t t' h
  funext ν
  have hsum : ∀ t : ι → Fin (S + 1),
      (∑ i, ((t i : ℕ) • (Pi.single i 1 : ι → ZMod T))) ν = ((t ν : ℕ) : ZMod T) :=
    fun t ↦ by simp [Finset.sum_apply, Pi.single_apply]
  have hν := congrFun h ν
  simp only [Pi.add_apply, add_right_inj] at hν
  rw [hsum, hsum] at hν
  have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hν
  rw [Nat.mod_eq_of_lt ((t ν).2.trans_le hS), Nat.mod_eq_of_lt ((t' ν).2.trans_le hS)] at h1
  exact Fin.ext h1

/-- **The residue arithmetic of a cube of cubes**: on `ℤ/(C s)` with `0 < s`, `σ ≤ C`, the cube
index `⌊z/s⌋` of `z` lies within `σ` cubes of `c` iff `z` lies within `σ s` sites of `c s`. -/
theorem val_cubeIndex_sub_lt_iff {C s σ T : ℕ} [NeZero C] (hT : C * s = T) (hs : 0 < s)
    (z : ZMod T) (c : ZMod C) :
    ((((z.val / s : ℕ)) : ZMod C) - c).val < σ ↔ (z - ((c.val * s : ℕ) : ZMod T)).val < σ * s := by
  subst hT
  have hC : 0 < C := Nat.pos_of_ne_zero (NeZero.ne C)
  have : NeZero (C * s) := ⟨(Nat.mul_pos hC hs).ne'⟩
  have hz := ZMod.val_lt z
  have hc := ZMod.val_lt c
  set a := z.val / s
  set r := z.val % s
  have hzr : z.val = a * s + r := (Nat.div_add_mod' _ _).symm
  have hr : r < s := Nat.mod_lt _ hs
  have ha : a < C := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hz (Nat.mul_comm C s))
  -- the left residue
  have hL : (((a : ℕ) : ZMod C) - c).val = (a + (C - c.val)) % C := by
    have e : ((a : ℕ) : ZMod C) - c = (((a + (C - c.val)) : ℕ) : ZMod C) := by
      rw [Nat.cast_add, Nat.cast_sub hc.le, ZMod.natCast_self, ZMod.natCast_zmod_val]
      ring
    rw [e, ZMod.val_natCast]
  -- the right residue
  have hR : (z - ((c.val * s : ℕ) : ZMod (C * s))).val = (a + (C - c.val)) % C * s + r := by
    have hCs : ((C : ZMod (C * s)) * (s : ZMod (C * s))) = 0 := by
      exact_mod_cast ZMod.natCast_self (C * s)
    have e : z - ((c.val * s : ℕ) : ZMod (C * s)) =
        ((((a + (C - c.val)) * s + r) : ℕ) : ZMod (C * s)) := by
      have hz' : z = ((a * s + r : ℕ) : ZMod (C * s)) := by
        rw [← hzr, ZMod.natCast_zmod_val]
      rw [hz']
      push_cast [Nat.cast_sub hc.le]
      linear_combination -hCs
    rw [e, ZMod.val_natCast]
    set q := a + (C - c.val)
    have hq : q * s + r = (q % C * s + r) + C * s * (q / C) := by
      calc q * s + r = (q % C + C * (q / C)) * s + r := by rw [Nat.mod_add_div q C]
        _ = _ := by ring
    have hm : q % C < C := Nat.mod_lt _ hC
    have hlt : q % C * s + r < C * s := by
      have : (q % C + 1) * s ≤ C * s := Nat.mul_le_mul_right _ hm
      nlinarith
    rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hL, hR]
  constructor
  · intro h
    have : ((a + (C - c.val)) % C + 1) * s ≤ σ * s := Nat.mul_le_mul_right _ h
    nlinarith
  · intro h
    by_contra hge
    have : σ * s ≤ (a + (C - c.val)) % C * s := Nat.mul_le_mul_right _ (not_lt.1 hge)
    omega

/-- **A cube of `𝔐`-cubes is a lattice box** when the `𝔐`-cubes of its level tile the torus
(`𝔐 L^m ∣ L^K N`): a cube of `1 ≤ σ ≤ C` cubes per direction with corner `c` is the injective
box of side `σ 𝔐 L^m - 1` at the site `c · 𝔐 L^m`. -/
theorem LevelBox.sites_eq_latticeBox {𝔐 : ℕ}
    (q : LevelBox ι L N K 𝔐) (hdvd : 𝔐 * L ^ q.level ∣ towerSize L N K) (h𝔐 : 0 < 𝔐)
    (h1 : 1 ≤ q.side) (hC : q.side ≤ cubeCount (towerSize L N K) 𝔐 L q.level) :
    q.sites = latticeBox (Pi.single · 1) (fun ν ↦ (((q.corner ν).val * (𝔐 * L ^ q.level) : ℕ) :
        ZMod (towerSize L N K))) (q.side * (𝔐 * L ^ q.level) - 1) ∧
      IsInjectiveBox (Pi.single · 1) (fun ν ↦ (((q.corner ν).val * (𝔐 * L ^ q.level) : ℕ) :
        ZMod (towerSize L N K))) (q.side * (𝔐 * L ^ q.level) - 1) := by
  have hs : 0 < 𝔐 * L ^ q.level := Nat.mul_pos h𝔐 (pow_pos (NeZero.pos L) _)
  have hT : cubeCount (towerSize L N K) 𝔐 L q.level * (𝔐 * L ^ q.level) = towerSize L N K :=
    Nat.div_mul_cancel hdvd
  have : NeZero (cubeCount (towerSize L N K) 𝔐 L q.level) := ⟨by omega⟩
  have h0 : 0 < q.side * (𝔐 * L ^ q.level) := Nat.mul_pos (by omega) hs
  have hle : q.side * (𝔐 * L ^ q.level) ≤ towerSize L N K :=
    (Nat.mul_le_mul_right _ hC).trans hT.le
  have hlt : q.side * (𝔐 * L ^ q.level) - 1 < towerSize L N K := by omega
  refine ⟨Set.ext fun x ↦ ?_, isInjectiveBox_of_lt hlt _⟩
  rw [mem_latticeBox_iff_val hlt]
  change (∀ μ, ((((x μ).val / (𝔐 * L ^ q.level) : ℕ) : ZMod (cubeCount (towerSize L N K) 𝔐 L
    q.level)) - q.corner μ).val < q.side) ↔ _
  refine forall_congr' fun μ ↦ ?_
  rw [val_cubeIndex_sub_lt_iff hT hs]
  omega

end Box

section PureGauge

variable {L N K : ℕ} [NeZero L] [NeZero N]

variable (n) in
open Classical in
/-- **The pure gauge pair of a region** (data of the witness of the local class): the pure gauge
`𝐔(b) = g(b₋) g(b₊)⁻¹` of `g : 𝕋 → SU(n)` on the inner bonds of `W`, `1` on the other links, and
`𝐉 = 0`. Off the inner bonds of `W` it is not a gauge of the flat field in general: a plaquette
with exactly one inner bond of `W` carries the holonomy `g(b₋) g(b₊)⁻¹`. -/
noncomputable def pureGaugePair (W : Finset (BareSite ι L N K))
    (g : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ) : Pair ι n (BareSite ι L N K) :=
  (fun l ↦ if l ∈ innerBonds (Pi.single · 1) W then
      Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g 1 l)) else 1, 0)

/-- **The links of a plaquette with corners in `W` are inner bonds of `W`.** -/
theorem mem_innerBonds_of_corners_subset {W : Finset (BareSite ι L N K)}
    {p : LatticePlaquette (BareSite ι L N K) ι} (hp : p.corners (Pi.single · 1) ⊆ ↑W)
    {l : LatticeLink (BareSite ι L N K) ι} (hl : l ∈ p.links (Pi.single · 1)) :
    l ∈ innerBonds (Pi.single · 1) W :=
  (mem_innerBonds _).2 ⟨hp ⟨l, hl, Or.inl rfl⟩, hp ⟨l, hl, Or.inr rfl⟩⟩

omit [NeZero L] [NeZero N] in
/-- **The holonomy of a plaquette reads its four links.** -/
theorem plaquetteHolonomy_congr_of_mem_links {G : Type*} [Group G]
    {V V' : LatticeLink (BareSite ι L N K) ι → G} {p : LatticePlaquette (BareSite ι L N K) ι}
    (h : ∀ l ∈ p.links (Pi.single · 1), V l = V' l) :
    plaquetteHolonomy (Pi.single · 1) V p = plaquetteHolonomy (Pi.single · 1) V' p := by
  simp only [plaquetteHolonomy, squareHolonomy]
  rw [h _ (by simp [LatticePlaquette.mem_links]), h _ (by simp [LatticePlaquette.mem_links]),
    h _ (by simp [LatticePlaquette.mem_links]), h _ (by simp [LatticePlaquette.mem_links])]

/-- **Witness of the local class at a pure gauge**: when the `𝔐`-cubes of every level `m ≤ t` tile
the torus (`𝔐 L^m ∣ L^K N`, `𝔐 ≥ 1`), the pure gauge pair of any region `W` and any
`g : 𝕋 → SU(n)` lies in `𝔓_t^♮((Ω_n); α₀, α₁, γ₀)↾W` at all positive constants, with `U` the pure
gauge and `A' = 0`: its curvature vanishes on the inner plaquettes of `W`, and on every natural
cube `q ⊂ W` (a lattice box, `LevelBox.sites_eq_latticeBox`) the gauge `g⁻¹` makes `U` trivial. -/
theorem pureGaugePair_mem_naturalRegularPairs (𝔐 : ℕ) (Ω : ℕ → Finset (BareSite ι L N K))
    (W : Finset (BareSite ι L N K)) (t : ℕ)
    (g : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ) (h𝔐 : 0 < 𝔐)
    (hdvd : ∀ m ≤ t, 𝔐 * L ^ m ∣ towerSize L N K) {α₀ α₁ γ₀ : ℝ} (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (hγ₀ : 0 < γ₀) :
    pureGaugePair n W g ∈ naturalRegularPairs n 𝔐 Ω W t α₀ α₁ γ₀ := by
  classical
  have hξ (j : ℕ) : 0 < levelSpacing L j := levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j
  have hbound (m : ℕ) : 0 < α₀ * levelSpacing L t ^ 2 / levelSpacing L (t - m) ^ 2 := by
    have := hξ t
    have := hξ (t - m)
    positivity
  set U : RealConfig ι n (BareSite ι L N K) :=
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g 1 with hU
  have hflat : ∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1 := fun p ↦
    plaquetteHolonomy_gaugeTransform_one g p
  have hP1 : ∀ b ∈ innerBonds (Pi.single · 1) W, (pureGaugePair n W g).1 b =
      Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (U b)) := fun b hb ↦ by
    simp only [pureGaugePair, hb, ite_true, hU]
  have h0 : (fun l : LatticeLink (BareSite ι L N K) ι ↦
      (((0 : Form ι n (BareSite ι L N K)) l : tracelessSubmodule n) : Matrix n n ℂ)) = 0 := rfl
  refine ⟨U, 0, fun b hb ↦ ?_, fun m hm ↦ ⟨fun p hp _ _ ↦ ?_, fun q hq hqn hqW ↦ ?_,
    fun b _ _ _ ↦ ?_, fun x μ ν _ _ _ ↦ ?_, fun b _ _ _ ↦ ?_⟩⟩
  · rw [hP1 b hb, h0, twistedField_zero]
    rfl
  · have hP : plaquetteHolonomy (Pi.single · 1) (pureGaugePair n W g).1 p =
        Unitary.toUnits.comp Matrix.specialUnitaryGroup.toUnitary
          (plaquetteHolonomy (Pi.single · 1) U p) := by
      rw [map_plaquetteHolonomy]
      exact plaquetteHolonomy_congr_of_mem_links fun l hl ↦
        hP1 l (mem_innerBonds_of_corners_subset hp hl)
    rw [hP, hflat, map_one, Units.val_one, sub_self, norm_zero, OneMemClass.coe_one, sub_self,
      norm_zero]
    exact ⟨hbound m, hbound m⟩
  · obtain ⟨hlev, h1, -, hC, -⟩ := hqn
    obtain ⟨hbox, -⟩ := q.sites_eq_latticeBox (hdvd _ (hq ▸ hlev)) h𝔐 h1 hC
    refine ⟨_, _, hbox.le, hbox ▸ hqW, g⁻¹, 0, fun l _ ↦ ⟨?_, ?_, fun ν _ ↦ ?_⟩⟩
    · simp [hU, gaugeTransform_apply]
    · simp [hα₀.le]
    · simp [latticeGrad_apply, hα₀.le]
  · simp [hα₁]
  · simp [covariantDifference, hα₁]
  · have := hξ (t - m)
    simp only [pureGaugePair, Pi.zero_apply, norm_zero]
    positivity

end PureGauge

section Potential

variable {X : Type*}

variable (n) in
/-- **The potential of a gauged field** `𝐀 = (iξ)⁻¹ log V` (eq:regular-piece-potential, YM3
L21340–21346: "The series logarithm defines the traceless field `𝐀_κ = (iξ)^{-1} log Z`" at
`Z = 𝐔^u`): the series logarithm `seriesLog ℂ` of every link variable, divided by `iξ`. -/
noncomputable def regularPiecePotential (ξ : ℝ) (V : LatticeLink X ι → (Matrix n n ℂ)ˣ) :
    LatticeLink X ι → Matrix n n ℂ :=
  fun l ↦ ((ξ : ℂ)⁻¹ * -I) • seriesLog ℂ (V l : Matrix n n ℂ)

omit [Fintype ι] [LinearOrder ι] in
/-- **The potential of a product of two small traceless exponentials** (YM3 L21340–21346): if
`V(l) = e^{Z₁} e^{Z₂}` with `Z₁, Z₂` traceless and `‖Z₁‖ + ‖Z₂‖ ≤ 1/8`, then `e^{iξ𝐀(l)} = V(l)`,
`𝐀(l)` is traceless and `ξ ‖𝐀(l)‖ ≤ 2 (‖Z₁‖ + ‖Z₂‖)` (`#n ≤ 3`). -/
theorem regularPiecePotential_spec (hn : Fintype.card n < 4) {ξ : ℝ} (hξ : 0 < ξ)
    (V : LatticeLink X ι → (Matrix n n ℂ)ˣ) (l : LatticeLink X ι) {Z₁ Z₂ : Matrix n n ℂ}
    (h₁ : Z₁.trace = 0) (h₂ : Z₂.trace = 0) (hs : ‖Z₁‖ + ‖Z₂‖ ≤ 1 / 8)
    (hV : (V l : Matrix n n ℂ) = exp Z₁ * exp Z₂) :
    exp (I • ((ξ : ℂ) • regularPiecePotential n ξ V l)) = V l ∧
      regularPiecePotential n ξ V l ∈ tracelessSubmodule n ∧
      ξ * ‖regularPiecePotential n ξ V l‖ ≤ 2 * (‖Z₁‖ + ‖Z₂‖) := by
  obtain ⟨-, hexp, hW⟩ := norm_seriesLog_exp_mul_exp_le hs
  have hξ' : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ.ne'
  have hc : I * ((ξ : ℂ) * ((ξ : ℂ)⁻¹ * -I)) = 1 := by
    rw [← mul_assoc (ξ : ℂ), mul_inv_cancel₀ hξ', one_mul, mul_neg, I_mul_I, neg_neg]
  have hI : I • ((ξ : ℂ) • regularPiecePotential n ξ V l) =
      seriesLog ℂ (V l : Matrix n n ℂ) := by
    simp only [regularPiecePotential, smul_smul, hc, one_smul]
  have hn3 : (Fintype.card n : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 hn
  have hs0 : 0 ≤ ‖Z₁‖ + ‖Z₂‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have htr := Matrix.trace_seriesLog_exp_mul_exp h₁ h₂ hs
    (by nlinarith [Real.pi_gt_three, mul_le_mul hn3 hs (by positivity) (by norm_num)])
  refine ⟨by rw [hI, hV, hexp], ?_, ?_⟩
  · change regularPiecePotential n ξ V l ∈ LinearMap.ker (Matrix.traceLinearMap n ℂ ℂ)
    rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply, regularPiecePotential, Matrix.trace_smul,
      hV, htr, smul_zero]
  · have e : regularPiecePotential n ξ V l = ((ξ : ℂ)⁻¹ * -I) • seriesLog ℂ (exp Z₁ * exp Z₂) := by
      rw [regularPiecePotential, hV]
    rw [e, norm_smul, norm_mul, norm_inv, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hξ, ← mul_assoc, mul_inv_cancel₀ hξ.ne', one_mul]
    exact hW

end Potential

section Gauge

variable {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The small potential of a natural cube** (the sup clause of eq:regular-piece-potential, YM3
L21319–21346, on a natural cube in place of the piece `κ^{[2]}`): for a natural regular
decomposition `𝐔 = e^{iξA'} U` on a region `W` with `0 < α₀, α₁`, `α₀ + α₁ ≤ 1/8`
(`Ω_{t+1} = ∅`) and a natural cube `q ⊂ W` of level `m`, the real gauge `u` of (ii) on a box
`q ⊂ □ ⊂ W` (`U^u = e^{iξA_0}`) writes
`𝐔^u = e^{iξ A''} e^{iξ A_0}`, `A'' = Ad(u) A'`, and `𝐀 = (iξ)⁻¹ log 𝐔^u`
(`regularPiecePotential`) has `𝐔^u = e^{iξ𝐀}` on the inner bonds of `q` and
`ξ_m |𝐀| ≤ 2(α₀ + α₁)` (`𝐀 = 0` off them; `#n ≤ 3`). The bonds of `q` have layer `m` or
`m + 1`, so (iii) gives `ξ_m |A'| < α₁`. -/
theorem exists_regularPiecePotential_of_isNatural (hn : Fintype.card n < 4) {𝔐 : ℕ}
    {Ω : ℕ → Finset (BareSite ι L N K)} {W : Finset (BareSite ι L N K)} {t : ℕ} {α₀ α₁ γ₀ : ℝ}
    {U : RealConfig ι n (BareSite ι L N K)} {A' : Form ι n (BareSite ι L N K)}
    {P : Pair ι n (BareSite ι L N K)}
    (hP : IsNaturalRegularDecomposition n 𝔐 Ω W t α₀ α₁ γ₀ U A' P) (hΩ : Ω (t + 1) = ∅)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα : α₀ + α₁ ≤ 1 / 8) {q : LevelBox ι L N K 𝔐}
    (hq : q.IsNatural Ω t) (hqW : q.sites ⊆ ↑W) :
    ∃ (u : BareSite ι L N K → unitary (Matrix n n ℂ)) (Apot : Form ι n (BareSite ι L N K)),
      (∀ l : LatticeLink (BareSite ι L N K) ι, l.IsInner (Pi.single · 1) q.sites →
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (Unitary.toUnits ∘ u) P.1 l =
          expField (fun l ↦ ((levelSpacing L t • Apot) l : Matrix n n ℂ)) l) ∧
      ∀ l, levelSpacing L (t - q.level) * ‖Apot l‖ ≤ 2 * (α₀ + α₁) := by
  classical
  obtain ⟨hdec, hlev⟩ := hP
  obtain ⟨-, hbox, hA'b, -, -⟩ := hlev q.level hq.1
  obtain ⟨x₀, s, hqs, hsΩ, u, A, hA⟩ := hbox q rfl hq hqW
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hξ : 0 < levelSpacing L t := levelSpacing_pos hL1 t
  have hξm : 0 < levelSpacing L (t - q.level) := levelSpacing_pos hL1 _
  have hξle : levelSpacing L t ≤ levelSpacing L (t - q.level) :=
    levelSpacing_anti hL1 (Nat.sub_le _ _)
  set V : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ :=
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary ∘ u)) P.1 with hV
  have hlink : ∀ l : LatticeLink (BareSite ι L N K) ι, l.IsInner (Pi.single · 1) q.sites →
      ∃ Z₁ Z₂ : Matrix n n ℂ, Z₁.trace = 0 ∧ Z₂.trace = 0 ∧
        (V l : Matrix n n ℂ) = exp Z₁ * exp Z₂ ∧
        levelSpacing L (t - q.level) * (‖Z₁‖ + ‖Z₂‖) ≤ levelSpacing L t * (α₀ + α₁) := by
    intro l hl
    have hlB : l.IsInner (Pi.single · 1) (latticeBox (Pi.single · 1) x₀ s) :=
      ⟨hqs hl.1, hqs hl.2⟩
    have hlΩ : l ∈ innerBonds (Pi.single · 1) W :=
      (mem_innerBonds _).2 ⟨hsΩ hlB.1, hsΩ hlB.2⟩
    obtain ⟨hAeq, hAb, -⟩ := hA l hlB
    have hA'l : levelSpacing L (t - q.level) * ‖(A' l : Matrix n n ℂ)‖ < α₁ := by
      rcases hq.2.2.2.2 l.site hl.1 with h | h
      · exact hA'b l hlΩ h.1 h.2
      · have hm1 : q.level + 1 ≤ t := by
          by_contra hc
          have ht : q.level = t := le_antisymm hq.1 (by omega)
          have h1 := h.1
          rw [ht, hΩ] at h1
          exact absurd h1 (Finset.notMem_empty _)
        obtain ⟨-, -, hA'b1, -, -⟩ := hlev (q.level + 1) hm1
        have hle : levelSpacing L (t - q.level) ≤ levelSpacing L (t - (q.level + 1)) :=
          levelSpacing_anti hL1 (by omega)
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
          (hA'b1 l hlΩ h.1 h.2)
    set a : unitary (Matrix n n ℂ) := Matrix.specialUnitaryGroup.toUnitary (u l.site) with ha
    set B : Matrix n n ℂ := (levelSpacing L t : ℂ) • I • (A' l : Matrix n n ℂ) with hB
    have htrA' : (A' l : Matrix n n ℂ).trace = 0 := LinearMap.mem_ker.1 (A' l).2
    have htrA : (A l : Matrix n n ℂ).trace = 0 := (A l).2.2
    refine ⟨(a : Matrix n n ℂ) * B * star (a : Matrix n n ℂ),
      I • ((levelSpacing L t : ℂ) • (A l : Matrix n n ℂ)), ?_, ?_, ?_, ?_⟩
    · rw [Matrix.trace_mul_comm, ← mul_assoc, Unitary.star_mul_self_of_mem a.2, one_mul, hB,
        Matrix.trace_smul, Matrix.trace_smul, htrA', smul_zero, smul_zero]
    · rw [Matrix.trace_smul, Matrix.trace_smul, htrA, smul_zero, smul_zero]
    · have hP1 : (P.1 l : Matrix n n ℂ) = exp B * (U l : Matrix n n ℂ) := by
        rw [hdec l hlΩ]
        simp [twistedField, hB]
      have hgt : ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
            (u l.site : Matrix n n ℂ) * (U l : Matrix n n ℂ) *
              star (u (l.site + Pi.single l.dir 1) : Matrix n n ℂ) := rfl
      have hVl : (V l : Matrix n n ℂ) = (a : Matrix n n ℂ) * (P.1 l : Matrix n n ℂ) *
          star (u (l.site + Pi.single l.dir 1) : Matrix n n ℂ) := rfl
      have hconj : exp ((a : Matrix n n ℂ) * B * star (a : Matrix n n ℂ)) =
          (a : Matrix n n ℂ) * exp B * star (a : Matrix n n ℂ) := by
        let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
        exact exp_units_conj (Unitary.toUnits a) B
      rw [hVl, hP1, hconj, ← hAeq, hgt]
      have hsa : star (a : Matrix n n ℂ) * (a : Matrix n n ℂ) = 1 :=
        Unitary.star_mul_self_of_mem a.2
      simp only [ha, Matrix.specialUnitaryGroup.coe_toUnitary] at hsa ⊢
      calc (u l.site : Matrix n n ℂ) * (exp B * (U l : Matrix n n ℂ)) *
            star (u (l.site + Pi.single l.dir 1) : Matrix n n ℂ)
          = (u l.site : Matrix n n ℂ) * exp B * (star (u l.site : Matrix n n ℂ) *
              (u l.site : Matrix n n ℂ)) * (U l : Matrix n n ℂ) *
                star (u (l.site + Pi.single l.dir 1) : Matrix n n ℂ) := by
            rw [hsa]; simp only [mul_one, Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    · have hnB : ‖(a : Matrix n n ℂ) * B * star (a : Matrix n n ℂ)‖ =
          levelSpacing L t * ‖(A' l : Matrix n n ℂ)‖ := by
        rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, hB,
          norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hξ]
      have hnA : ‖I • ((levelSpacing L t : ℂ) • (A l : Matrix n n ℂ))‖ =
          levelSpacing L t * ‖(A l : Matrix n n ℂ)‖ := by
        rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hξ]
      rw [hnB, hnA]
      nlinarith [hA'l, hAb, hξ]
  have hspec : ∀ l : LatticeLink (BareSite ι L N K) ι, l.IsInner (Pi.single · 1) q.sites →
      exp (I • ((levelSpacing L t : ℂ) • regularPiecePotential n (levelSpacing L t) V l)) =
          V l ∧ regularPiecePotential n (levelSpacing L t) V l ∈ tracelessSubmodule n ∧
        levelSpacing L (t - q.level) * ‖regularPiecePotential n (levelSpacing L t) V l‖ ≤
          2 * (α₀ + α₁) := by
    intro l hl
    obtain ⟨Z₁, Z₂, h₁, h₂, hVZ, hb⟩ := hlink l hl
    have hs0 : 0 ≤ ‖Z₁‖ + ‖Z₂‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hs : ‖Z₁‖ + ‖Z₂‖ ≤ α₀ + α₁ := by
      by_contra hc
      nlinarith [mul_lt_mul_of_pos_left (not_le.1 hc) hξm]
    obtain ⟨e1, e2, e3⟩ := regularPiecePotential_spec hn hξ V l h₁ h₂ (hs.trans hα) hVZ
    refine ⟨e1, e2, ?_⟩
    have key : levelSpacing L t * (levelSpacing L (t - q.level) *
        ‖regularPiecePotential n (levelSpacing L t) V l‖) ≤ levelSpacing L t * (2 * (α₀ + α₁)) := by
      calc levelSpacing L t * (levelSpacing L (t - q.level) *
            ‖regularPiecePotential n (levelSpacing L t) V l‖)
          = levelSpacing L (t - q.level) * (levelSpacing L t *
              ‖regularPiecePotential n (levelSpacing L t) V l‖) := by ring
        _ ≤ levelSpacing L (t - q.level) * (2 * (‖Z₁‖ + ‖Z₂‖)) :=
            mul_le_mul_of_nonneg_left e3 hξm.le
        _ ≤ levelSpacing L t * (2 * (α₀ + α₁)) := by nlinarith [hb]
    exact le_of_mul_le_mul_left key hξ
  set Apot : Form ι n (BareSite ι L N K) := fun l ↦
    if h : l.IsInner (Pi.single · 1) q.sites then
      ⟨regularPiecePotential n (levelSpacing L t) V l, (hspec l h).2.1⟩ else 0 with hApot
  have hpos : ∀ l (h : l.IsInner (Pi.single · 1) q.sites),
      Apot l = ⟨regularPiecePotential n (levelSpacing L t) V l, (hspec l h).2.1⟩ :=
    fun l h ↦ dite_eq_left_of_eq_true (eq_true h)
  have hneg : ∀ l, ¬ l.IsInner (Pi.single · 1) q.sites → Apot l = 0 :=
    fun l h ↦ dite_eq_right_of_eq_false (eq_false h)
  refine ⟨Matrix.specialUnitaryGroup.toUnitary ∘ u, Apot, fun l hl ↦ ?_, fun l ↦ ?_⟩
  · apply Units.ext
    rw [coe_expField, Pi.smul_apply, hpos l hl, real_smul_traceless_eq, Submodule.coe_smul]
    exact (hspec l hl).1.symm
  · by_cases h : l.IsInner (Pi.single · 1) q.sites
    · rw [hpos l h]
      exact (hspec l h).2.2
    · rw [hneg l h, norm_zero, mul_zero]
      linarith

end Gauge

section Rows

variable {L N K : ℕ} [NeZero L] [NeZero N]

/-- **Reduction of the per-row gauge datum of I-87-84 to a natural cube around the row** (YM3
L26797–26806: "For a row of positive level choose a covering regular piece and fix its unitary
gauge `u` from lem:regular-local-inverse. By eq:regular-piece-potential, `𝐔^u = e^{iξ𝐀_κ}`,
`ξ_c sup_{𝖯_c} |𝐀_κ| ≤ …`"): for a pair of the local class `𝔓_K^♮↾W` (`0 < α₀, α₁`,
`α₀ + α₁ ≤ 1/8`, `Ω_{K+1} = ∅`) and a row `c` whose double block `𝖣(c)` (read through `castLink`)
consists of inner bonds of a natural cube `q ⊂ W` of level `m` with `n(c) ≤ m + 1`, the double
block carries a unitary
gauge with `𝐔^u = e^{iηA'}`, `η = ξ/ξ_c`, `A' = ξ_c 𝐀`, `‖A'‖ ≤ 2L(α₀ + α₁)` (`#n ≤ 3`): the
premise `hgauge` of `rowConstraint_apply_eq_flat` at the row. The natural cube of every row is
lem:piece-geometry (owed for general frames; the constant frame is
`constantFrame_rowGaugeDatum`). -/
theorem rowGaugeDatum_of_isNatural (hn : Fintype.card n < 4) {𝔐 : ℕ}
    {Ω : ℕ → Finset (BareSite ι L N K)} {W : Finset (BareSite ι L N K)} {α₀ α₁ γ₀ : ℝ}
    {P : Pair ι n (BareSite ι L N K)} (hP : P ∈ naturalRegularPairs n 𝔐 Ω W K α₀ α₁ γ₀)
    (hΩ : Ω (K + 1) = ∅) (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (hα : α₀ + α₁ ≤ 1 / 8) {ρ : ℝ} (hρ : 2 * L * (α₀ + α₁) < ρ)
    (c : RowIndex (reducedRows L N K Ω)) (q : LevelBox ι L N K 𝔐) (hq : q.IsNatural Ω K)
    (hqW : q.sites ⊆ ↑W) (hcq : K - c.1 ≤ q.level + 1)
    (hsites : ∀ l ∈ determiningLinks L N c.1 (K - c.1) c.2.1,
      (castLink _ (towerSize L N K) l).IsInner (Pi.single · 1) q.sites) :
    ∃ u : (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) → unitary (Matrix n n ℂ),
    ∃ A' : Form ι n (ι → ZMod (towerSize L N (c.1 + (K - c.1)))),
      ‖A'‖ < ρ ∧ ∀ l ∈ determiningLinks L N c.1 (K - c.1) c.2.1,
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ u) (fun l ↦ P.1 (castLink _ (towerSize L N K) l)) l =
        expField (fun l ↦ ((((L : ℝ) ^ (K - c.1))⁻¹ • A') l : Matrix n n ℂ)) l := by
  obtain ⟨U, A', hdec⟩ := hP
  obtain ⟨u, Apot, heq, hbd⟩ :=
    exists_regularPiecePotential_of_isNatural hn hdec hΩ hα₀ hα₁ hα hq hqW
  have hcK : (c.1 : ℕ) ≤ K := Nat.le_of_lt_succ c.1.2
  have hab : towerSize L N (c.1 + (K - c.1)) = towerSize L N K := by
    rw [Nat.add_sub_cancel' hcK]
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hcs : ∀ (x : ι → ZMod (towerSize L N (c.1 + (K - c.1)))) (μ : ι),
      castSite ι _ (towerSize L N K) (x + Pi.single μ 1) =
        castSite ι _ (towerSize L N K) x + Pi.single μ 1 := by
    intro x μ
    generalize towerSize L N (c.1 + (K - c.1)) = a at x hab
    subst hab
    simp
  have hξc : levelSpacing L c.1 ≤ L * levelSpacing L (K - q.level) := by
    rw [levelSpacing_eq_mul_succ]
    exact mul_le_mul_of_nonneg_left (levelSpacing_anti hL1 (by omega)) (by positivity)
  refine ⟨u ∘ castSite ι _ (towerSize L N K),
    fun l ↦ levelSpacing L c.1 • Apot (castLink _ (towerSize L N K) l), ?_, fun l hl ↦ ?_⟩
  · refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_) hρ
    rw [norm_smul, Real.norm_of_nonneg (levelSpacing_nonneg L _)]
    calc levelSpacing L c.1 * ‖Apot (castLink _ (towerSize L N K) l)‖
        ≤ L * levelSpacing L (K - q.level) * ‖Apot (castLink _ (towerSize L N K) l)‖ :=
          mul_le_mul_of_nonneg_right hξc (norm_nonneg _)
      _ = L * (levelSpacing L (K - q.level) * ‖Apot (castLink _ (towerSize L N K) l)‖) := by
          ring
      _ ≤ L * (2 * (α₀ + α₁)) := mul_le_mul_of_nonneg_left (hbd _) (by positivity)
      _ = 2 * L * (α₀ + α₁) := by ring
  · have h1 := heq _ (hsites l hl)
    have e2 : (((((L : ℝ) ^ (K - c.1))⁻¹ • fun l ↦
          levelSpacing L c.1 • Apot (castLink _ (towerSize L N K) l)) l :
            tracelessSubmodule n) : Matrix n n ℂ) =
        ((levelSpacing L K • Apot) (castLink _ (towerSize L N K) l) : Matrix n n ℂ) := by
      rw [Pi.smul_apply, Pi.smul_apply, smul_smul, mul_comm, ← levelSpacing_eq_mul hcK]
    simp only [expField, e2]
    simp only [expField, gaugeTransform_apply, Function.comp_apply, LatticeLink.target] at h1 ⊢
    rw [hcs]
    exact h1

/-- **The natural cube of a coarse link at the top level** `k`: the cube of `𝔐`-cubes of level
`k` with corner the `𝔐`-cube of the block of `z` and side `min 2 C` (`C` the number of
`𝔐`-cubes per direction), which contains the double block of every coarse link at `z`
(`mem_sites_topLinkCube`). -/
def topLinkCube (𝔐 k : ℕ) {M : ℕ} (z : ι → ZMod M) : LevelBox ι L N k 𝔐 :=
  ⟨k, fun ν ↦ (((z ν).val / 𝔐 : ℕ) : ZMod (cubeCount (towerSize L N k) 𝔐 L k)),
    min 2 (cubeCount (towerSize L N k) 𝔐 L k)⟩

omit [Fintype ι] in
/-- **The double block of a coarse link lies in its top-level natural cube**: a bare site of the
depth-`k` tower whose block is `z` or `z + e_μ` lies in `topLinkCube 𝔐 k z` (`𝔐 ≥ 1` cubes per
direction, the last one possibly partial). -/
theorem mem_sites_topLinkCube (𝔐 : ℕ) [NeZero (cubeCount (towerSize L N K) 𝔐 L K)]
    (z : ι → ZMod (towerSize L N 0)) (μ : ι) (x : ι → ZMod (towerSize L N K))
    (hx : towerIndex L N K 0 x = z ∨ towerIndex L N K 0 x = z + Pi.single μ 1) :
    x ∈ (topLinkCube (L := L) (N := N) 𝔐 K z).sites := by
  have hC : 1 ≤ cubeCount (towerSize L N K) 𝔐 L K :=
    Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hCN : cubeCount (towerSize L N K) 𝔐 L K = N / 𝔐 := by
    have hp : 0 < L ^ K := pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) K
    rw [cubeCount, towerSize_eq, mul_comm 𝔐, Nat.mul_div_mul_left _ _ hp]
  have h01 : ∀ d : ZMod (cubeCount (towerSize L N K) 𝔐 L K), (d = 0 ∨ d = 1) →
      d.val < min 2 (cubeCount (towerSize L N K) 𝔐 L K) := by
    generalize cubeCount (towerSize L N K) 𝔐 L K = C at hC ⊢
    have : NeZero C := ⟨by omega⟩
    rintro d (rfl | rfl)
    · rw [ZMod.val_zero]
      omega
    · rcases Nat.lt_or_ge C 2 with h | h
      · exact (ZMod.val_lt _).trans_le (by omega)
      · have : Fact (1 < C) := ⟨by omega⟩
        rw [ZMod.val_one]
        omega
  -- the block coordinate of `x` and its cube
  have hj (ν : ι) : (x ν).val / (𝔐 * L ^ K) = (towerIndex L N K 0 x ν).val / 𝔐 := by
    rw [val_towerIndex (Nat.zero_le K), Nat.sub_zero, Nat.div_div_eq_div_mul, mul_comm 𝔐]
  change ∀ ν, ((((x ν).val / (𝔐 * L ^ K) : ℕ) : ZMod (cubeCount (towerSize L N K) 𝔐 L K)) -
    (((z ν).val / 𝔐 : ℕ) : ZMod (cubeCount (towerSize L N K) 𝔐 L K))).val <
      min 2 (cubeCount (towerSize L N K) 𝔐 L K)
  intro ν
  rw [hj ν]
  refine h01 _ ?_
  have hsame (h : towerIndex L N K 0 x ν = z ν) :
      (((towerIndex L N K 0 x ν).val / 𝔐 : ℕ) : ZMod (cubeCount (towerSize L N K) 𝔐 L K)) -
        (((z ν).val / 𝔐 : ℕ) : ZMod (cubeCount (towerSize L N K) 𝔐 L K)) = 0 := by
    rw [h, sub_self]
  rcases hx with h | h
  · exact Or.inl (hsame (congrFun h ν))
  by_cases hν : ν = μ
  · subst hν
    -- `j ≡ v + 1 (mod N)` with `j, v < N`
    have hz : towerIndex L N K 0 x ν = z ν + 1 := by
      rw [h, Pi.add_apply, Pi.single_eq_same]
    set j := (towerIndex L N K 0 x ν).val with hjdef
    set v := (z ν).val with hvdef
    have hjN : j < N := ZMod.val_lt _
    have hvN : v < N := ZMod.val_lt _
    have hmod : j % N = (v + 1) % N := by
      have e : ((j : ℕ) : ZMod (towerSize L N 0)) = ((v + 1 : ℕ) : ZMod (towerSize L N 0)) := by
        rw [Nat.cast_add, Nat.cast_one, hjdef, hvdef, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val, hz]
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rw [Nat.mod_eq_of_lt hjN] at hmod
    have hsucc : (v + 1) / 𝔐 = v / 𝔐 + if 𝔐 ∣ v + 1 then 1 else 0 := Nat.succ_div
    rcases Nat.lt_or_ge (v + 1) N with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod
      rw [hmod, hsucc]
      split_ifs <;> push_cast <;> simp
    · have hvN' : v + 1 = N := by omega
      rw [hvN', Nat.mod_self] at hmod
      rw [hmod, Nat.zero_div, Nat.cast_zero, zero_sub]
      have hC' : ((v / 𝔐 : ℕ) : ZMod (cubeCount (towerSize L N K) 𝔐 L K)) +
          (((if 𝔐 ∣ v + 1 then 1 else 0 : ℕ)) : ZMod (cubeCount (towerSize L N K) 𝔐 L K)) = 0 := by
        rw [← Nat.cast_add, ← hsucc, hvN', ← hCN, ZMod.natCast_self]
      rw [neg_eq_of_add_eq_zero_right hC']
      split_ifs <;> simp
  · exact Or.inl (hsame (by rw [h, Pi.add_apply, Pi.single_eq_of_ne hν, add_zero]))

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- A bare site lies in the box of its own cube of `𝒞_m`. -/
theorem mem_box_sites_ofSite {𝔐 m : ℕ} (x : BareSite ι L N K) :
    x ∈ (CubeLabel.ofSite L N K 𝔐 m x).box.sites := by
  intro μ
  change (cubeIndex (𝔐 * L ^ m) (cubeCount (towerSize L N K) 𝔐 L m) x μ -
    cubeIndex (𝔐 * L ^ m) (cubeCount (towerSize L N K) 𝔐 L m) x μ).val < 1
  rw [sub_self, ZMod.val_zero]
  exact Nat.one_pos

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The box of a cube of `𝒞_m` has a site** when `𝒞_m` has a cube (`cubeCount ≠ 0`): the site
`c · 𝔐 L^m` lies in the box of `c`. -/
theorem box_sites_nonempty {𝔐 : ℕ} (κ : CubeLabel ι L N K 𝔐)
    [NeZero (cubeCount (towerSize L N K) 𝔐 L κ.level)] : κ.box.sites.Nonempty := by
  have hC : 0 < cubeCount (towerSize L N K) 𝔐 L κ.level := Nat.pos_of_ne_zero (NeZero.ne _)
  have hs : 0 < 𝔐 * L ^ κ.level := by
    rcases Nat.eq_zero_or_pos (𝔐 * L ^ κ.level) with h | h
    · simp [cubeCount, h] at hC
    · exact h
  refine ⟨fun ν ↦ (((κ.cube ν).val * (𝔐 * L ^ κ.level) : ℕ) : ZMod (towerSize L N K)),
    fun μ ↦ ?_⟩
  have hlt : (κ.cube μ).val * (𝔐 * L ^ κ.level) < towerSize L N K := by
    have h1 : (κ.cube μ).val + 1 ≤ cubeCount (towerSize L N K) 𝔐 L κ.level := ZMod.val_lt _
    have h2 : cubeCount (towerSize L N K) 𝔐 L κ.level * (𝔐 * L ^ κ.level) ≤ towerSize L N K :=
      Nat.div_mul_le_self _ _
    nlinarith
  change ((((((κ.cube μ).val * (𝔐 * L ^ κ.level) : ℕ) : ZMod (towerSize L N K)).val /
    (𝔐 * L ^ κ.level) : ℕ) : ZMod (cubeCount (towerSize L N K) 𝔐 L κ.level)) - κ.cube μ).val < 1
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel _ hs, ZMod.natCast_zmod_val,
    sub_self, ZMod.val_zero]
  exact Nat.one_pos

/-- **The pieces of the constant frame have the top level** (YM3 L39373–39377 with the regular
pieces of L20741–20748): on the constant frame of height `k` the layers are `𝓛_m = ∅` (`m < k`),
`𝓛_k = 𝕋`, and no cube is a buffer cube (`Ω_m = 𝕋` for `m ≤ k`), so a piece has size `k` and is
not a buffer piece. -/
theorem level_eq_and_not_isBufferPiece_constantFrame {𝔐 k : ℕ}
    [NeZero (cubeCount (towerSize L N k) 𝔐 L k)] {κ : CubeLabel ι L N k 𝔐}
    (hκ : κ.IsPiece (constantFrame ι L N k) k) :
    κ.level = k ∧ ¬ κ.IsBufferPiece (constantFrame ι L N k) k := by
  have hCk : 0 < cubeCount (towerSize L N k) 𝔐 L k := Nat.pos_of_ne_zero (NeZero.ne _)
  have hsk : 0 < 𝔐 * L ^ k := by
    rcases Nat.eq_zero_or_pos (𝔐 * L ^ k) with h | h
    · simp [cubeCount, h] at hCk
    · exact h
  have hsm : 0 < 𝔐 * L ^ κ.level :=
    Nat.mul_pos (Nat.pos_of_mul_pos_right hsk) (pow_pos (NeZero.pos L) _)
  have : NeZero (cubeCount (towerSize L N k) 𝔐 L κ.level) := ⟨by
    have hle : 𝔐 * L ^ κ.level ≤ 𝔐 * L ^ k :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (NeZero.pos L) hκ.1)
    have : towerSize L N k / (𝔐 * L ^ k) ≤ towerSize L N k / (𝔐 * L ^ κ.level) :=
      Nat.div_le_div_left hle hsm
    change towerSize L N k / (𝔐 * L ^ κ.level) ≠ 0
    change 0 < towerSize L N k / (𝔐 * L ^ k) at hCk
    omega⟩
  obtain ⟨x, hx⟩ := box_sites_nonempty κ
  have hnb : ∀ y, ¬ (CubeLabel.ofSite L N k 𝔐 (κ.level + 1) y).IsBuffer (constantFrame ι L N k) k :=
    fun y ⟨_, h2, _, _, _, z, hz, _⟩ ↦ hz (by simp [constantFrame, h2])
  refine ⟨?_, fun hb ↦ hnb x (hb.2 x hx)⟩
  rcases hκ.2 x hx with h | h
  · have h1 := (h.1 x (mem_box_sites_ofSite x)).2
    have := hκ.1
    by_contra hne
    have h3 : (CubeLabel.ofSite L N k 𝔐 κ.level x).level + 1 ≤ k := by
      change κ.level + 1 ≤ k
      omega
    exact h1 (by simp [constantFrame, h3])
  · exact absurd h (hnb x)

/-- **The cubes of the cells of the constant frame have the top level**: every cube of the cell
`X(κ)` or of the doubled cell `X^{(2)}(κ)` of a piece of the constant frame of height `k` has
level `k` (L30690–30702: `{κ^{[1]}}` for a regular deep piece, the bare cubes for a boundary
piece, which has size `0 = k`). -/
theorem level_eq_of_mem_pieceCells_constantFrame {𝔐 k : ℕ}
    [NeZero (cubeCount (towerSize L N k) 𝔐 L k)] {κ : CubeLabel ι L N k 𝔐}
    (hκ : κ.IsPiece (constantFrame ι L N k) k) {X : Set (LevelBox ι L N k 𝔐)}
    (hX : X ∈ ({pieceCell (constantFrame ι L N k) k κ, pieceCell₂ (constantFrame ι L N k) k κ} :
      Set (Set (LevelBox ι L N k 𝔐)))) {q : LevelBox ι L N k 𝔐} (hq : q ∈ X) : q.level = k := by
  classical
  have hcell : ∀ κ' : CubeLabel ι L N k 𝔐, κ'.IsPiece (constantFrame ι L N k) k →
      ∀ q ∈ pieceCell (constantFrame ι L N k) k κ', q.level = k := by
    intro κ' hκ' q hq
    obtain ⟨hl, hnb⟩ := level_eq_and_not_isBufferPiece_constantFrame hκ'
    unfold pieceCell at hq
    split_ifs at hq with hb
    · exact hq.1.trans (hb.2.1.symm.trans hl)
    · rw [Set.mem_singleton_iff] at hq
      rw [hq]
      exact hl
  rcases hX with rfl | rfl
  · exact hcell κ hκ q hq
  · obtain ⟨κ', hκ', hq'⟩ := Set.mem_iUnion₂.1 hq
    exact hcell κ' hκ'.1 q hq'

/-- **The widening arithmetic of the margin**: in `ℤ/C`, if `y` is within `1` cube of a corner
`o`, so is `p`, and `p` lies in the cube `q` widened by `2`, then `y` lies in `q` widened by `5`. -/
theorem val_sub_widen_lt {C σ : ℕ} [NeZero C] {y o p q : ZMod C} (hy : (y - o).val < 2)
    (hp : (p - o).val < 2) (hpq : (p - (q - ((2 : ℕ) : ZMod C))).val < σ + 2 * 2) :
    (y - (q - ((5 : ℕ) : ZMod C))).val < σ + 2 * 5 := by
  have e : y - (q - ((5 : ℕ) : ZMod C)) =
      (y - o) + (p - (q - ((2 : ℕ) : ZMod C))) + (((3 : ℕ) : ZMod C) - (p - o)) := by
    push_cast
    ring
  have h3 : (((3 : ℕ) : ZMod C) - (p - o)).val ≤ 3 := by
    have hδ : p - o = (((p - o).val : ℕ) : ZMod C) := (ZMod.natCast_zmod_val _).symm
    interval_cases h : (p - o).val
    · rw [hδ, Nat.cast_zero, sub_zero, ZMod.val_natCast]
      exact Nat.mod_le _ _
    · rw [hδ, ← Nat.cast_sub (by norm_num), ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by norm_num)
  rw [e]
  calc _ ≤ ((y - o) + (p - (q - ((2 : ℕ) : ZMod C)))).val +
        (((3 : ℕ) : ZMod C) - (p - o)).val := ZMod.val_add_le _ _
    _ ≤ (y - o).val + (p - (q - ((2 : ℕ) : ZMod C))).val +
        (((3 : ℕ) : ZMod C) - (p - o)).val := by gcongr; exact ZMod.val_add_le _ _
    _ < σ + 2 * 5 := by omega

open Classical in
/-- **The rows over `Y²(𝖸)` of the constant frame have their natural cube in `W = ⋃ 𝖸`** (the
local margin of prop:decoupled-local-propagators, YM3 L32862–32878, at the constant frame of the
shift, L39373–39377): the top `y_c` of a row over `Y²(𝖸)` lies within `2𝔐` of a cube `q` of a
cell `X` of a piece with `𝖯(X) ⊂ 𝖸` (`responseTops`); every cube of `X` has level `k`
(`level_eq_of_mem_pieceCells_constantFrame`), the two `𝔐`-cubes per direction of
`topLinkCube 𝔐 k c₋` lie in `q` widened by `5`, inside the hull `X^⊞`, and every site of the hull
lies in a partition cube of `𝖸`, hence in `W = responseSites`. -/
theorem topLinkCube_sites_subset_responseSites {𝔐 w k : ℕ}
    [NeZero (cubeCount (towerSize L N k) 𝔐 L k)] [NeZero (cubeCount (towerSize L N k) w L k)]
    {Yp : Set (ι → ZMod (cubeCount (towerSize L N k) w L k))}
    (c : RowIndex (reducedRows L N k (constantFrame ι L N k)))
    (hc : IsRowOver (constantFrame ι L N k) (responseTops 𝔐 (constantFrame ι L N k) k w Yp 2) c) :
    (topLinkCube (L := L) (N := N) 𝔐 k c.2.1.site).sites ⊆
      ↑(responseSites (constantFrame ι L N k) w Yp) := by
  obtain ⟨hmem, κ, hκ, X, hX, hXY, q, hqX, hp⟩ := hc
  obtain ⟨m, qc, σ⟩ := q
  have hm : m = k := level_eq_of_mem_pieceCells_constantFrame hκ hX hqX
  subst hm
  -- the hull lies in `W`
  have hW : ∀ x ∈ (LevelBox.widen 5 (⟨m, qc, σ⟩ : LevelBox ι L N m 𝔐)).sites,
      x ∈ responseSites (constantFrame ι L N m) w Yp := by
    intro x hx
    unfold responseSites
    refine Finset.mem_filter.2 ⟨by simp [constantFrame], hXY (Finset.mem_coe.2 ?_)⟩
    simp only [partitionCubes, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, rfl, x, Set.mem_biUnion hqX hx, by rw [ZMod.torusSupDist_self]; exact zero_le_one⟩
  -- the top of the row lies in the cube of `c₋`
  have hrow : ∀ (i : ℕ), i = 0 → ∀ (z z₀ : ι → ZMod (towerSize L N i)) (μ : ι),
      (z = z₀ ∨ z = z₀ + Pi.single μ 1) →
      levelEmbedN L N m i z ∈ (topLinkCube (L := L) (N := N) 𝔐 m z₀).sites := by
    intro i hi z z₀ μ h
    subst hi
    exact mem_sites_topLinkCube 𝔐 z₀ μ _ (by rw [towerIndex_levelEmbedN (Nat.zero_le m)]; exact h)
  have hpT := hrow _ (reducedRows_constantFrame_level c) (rowSite (constantFrame ι L N m) c)
    c.2.1.site c.2.1.dir (by unfold rowSite; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl])
  intro y hy
  refine hW y fun μ ↦ ?_
  have h2 : ∀ a : ZMod (cubeCount (towerSize L N m) 𝔐 L m),
      a.val < min 2 (cubeCount (towerSize L N m) 𝔐 L m) → a.val < 2 :=
    fun a h ↦ h.trans_le (min_le_left _ _)
  have hp' : ∀ μ, (cubeIndex (𝔐 * L ^ m) (cubeCount (towerSize L N m) 𝔐 L m)
      (levelEmbedN L N m (c.1 : ℕ) (rowSite (constantFrame ι L N m) c)) μ -
        (qc μ - ((2 : ℕ) : ZMod (cubeCount (towerSize L N m) 𝔐 L m)))).val < σ + 2 * 2 := hp
  exact val_sub_widen_lt (C := cubeCount (towerSize L N m) 𝔐 L m) (h2 _ (hy μ)) (h2 _ (hpT μ))
    (hp' μ)

/-- **The per-row gauge datum on the constant frame** (reduction of I-87-84 at the shift's frame,
L39373–39377, to the local class `𝔓_k^♮↾W`): for a pair of `𝔓_k^♮(constant frame; α₀, α₁, γ₀)↾W`
with `0 < α₀, α₁`, `α₀ + α₁ ≤ 1/8` and `2L(α₀ + α₁) < ρ`, a row of the constant frame of height
`k` (carrier level `0`) whose natural cube `topLinkCube 𝔐 k c₋` of the top level lies in `W` has
a unitary gauge of its double block with `𝐔^u = e^{iηA'}`, `‖A'‖ < ρ`: the premise `hgauge` of
`constantFrame_averaging_estimates` and of the shift estimates at `ρ = c_av` (`#n ≤ 3`). The double
block lies in that cube (`mem_sites_topLinkCube`); the rows over `Y²(𝖸)` have their cube in
`W = ⋃ 𝖸` (`topLinkCube_sites_subset_responseSites`). -/
theorem constantFrame_rowGaugeDatum (hn : Fintype.card n < 4) {𝔐 k : ℕ}
    [NeZero (cubeCount (towerSize L N k) 𝔐 L k)] {W : Finset (BareSite ι L N k)} {α₀ α₁ γ₀ : ℝ}
    {P : Pair ι n (BareSite ι L N k)}
    (hP : P ∈ naturalRegularPairs n 𝔐 (constantFrame ι L N k) W k α₀ α₁ γ₀) (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (hα : α₀ + α₁ ≤ 1 / 8) {ρ : ℝ} (hρ : 2 * L * (α₀ + α₁) < ρ)
    (c : RowIndex (reducedRows L N k (constantFrame ι L N k)))
    (hW : (topLinkCube (L := L) (N := N) 𝔐 k c.2.1.site).sites ⊆ ↑W) :
    ∃ u : (ι → ZMod (towerSize L N (c.1 + (k - c.1)))) → unitary (Matrix n n ℂ),
    ∃ A' : Form ι n (ι → ZMod (towerSize L N (c.1 + (k - c.1)))),
      ‖A'‖ < ρ ∧ ∀ l ∈ determiningLinks L N c.1 (k - c.1) c.2.1,
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ u) (fun l ↦ P.1 (castLink _ (towerSize L N k) l)) l =
        expField (fun l ↦ ((((L : ℝ) ^ (k - c.1))⁻¹ • A') l : Matrix n n ℂ)) l := by
  have h0 : (c.1 : ℕ) = 0 := reducedRows_constantFrame_level c
  have hΩ : constantFrame ι L N k (k + 1) = ∅ := by simp [constantFrame]
  have hC : 1 ≤ cubeCount (towerSize L N k) 𝔐 L k := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hnat : (topLinkCube (L := L) (N := N) 𝔐 k c.2.1.site).IsNatural
      (constantFrame ι L N k) k :=
    ⟨le_rfl, le_min (by norm_num) hC, (min_le_left _ _).trans (by norm_num), min_le_right _ _,
      fun x _ ↦ Or.inl ⟨by simp [constantFrame, topLinkCube], by simp [constantFrame, topLinkCube]⟩⟩
  -- the cast sites of the double block lie in the cube
  have hmem : ∀ (m j : ℕ), m = 0 → j = k → ∀ (z : ι → ZMod (towerSize L N m)) (μ : ι)
      (x : ι → ZMod (towerSize L N j)),
      (towerIndex L N j m x = z ∨ towerIndex L N j m x = z + Pi.single μ 1) →
      castSite ι (towerSize L N j) (towerSize L N k) x ∈
        (topLinkCube (L := L) (N := N) 𝔐 k z).sites := by
    intro m j hm hj z μ x hx
    subst hm hj
    rw [castSite_self]
    exact mem_sites_topLinkCube 𝔐 z μ x hx
  have hj : (c.1 : ℕ) + (k - c.1) = k := Nat.add_sub_cancel' (Nat.le_of_lt_succ c.1.2)
  have hcs : ∀ (x : ι → ZMod (towerSize L N (c.1 + (k - c.1)))) (μ : ι),
      castSite ι _ (towerSize L N k) (x + Pi.single μ 1) =
        castSite ι _ (towerSize L N k) x + Pi.single μ 1 := by
    intro x μ
    have hab : towerSize L N (c.1 + (k - c.1)) = towerSize L N k := by rw [hj]
    generalize towerSize L N (c.1 + (k - c.1)) = a at x hab
    subst hab
    simp
  refine rowGaugeDatum_of_isNatural hn hP hΩ hα₀ hα₁ hα hρ c _ hnat hW
    (by simp only [topLinkCube]; omega) fun l hl ↦
      ⟨hmem _ _ h0 hj c.2.1.site c.2.1.dir l.site hl.1, ?_⟩
  change castSite ι _ (towerSize L N k) l.site + Pi.single l.dir 1 ∈ _
  rw [← hcs]
  exact hmem _ _ h0 hj c.2.1.site c.2.1.dir _ hl.2

/-- **The smallness of the printed `a_nl`** (YM3 L26791–26795: `a_nl = min {a_reg, 1/16,
c_av/(64L²), 1/(2L²)}`): constants `α₀, α₁ ≤ min {1/16, c/(64L²)}` satisfy the premises
`α₀ + α₁ ≤ 1/8` and `2L(α₀ + α₁) < c` of `rowGaugeDatum_of_isNatural` and
`constantFrame_rowGaugeDatum` (at `c = c_av`; the source's
`8L²(α_0 + α_1) ≤ c_av/4`, L26803). -/
theorem add_le_and_two_mul_mul_add_lt_of_le {L : ℕ} (hL : 1 ≤ L) {c α₀ α₁ : ℝ} (hc : 0 < c)
    (h₀ : α₀ ≤ min (1 / 16) (c / (64 * (L : ℝ) ^ 2)))
    (h₁ : α₁ ≤ min (1 / 16) (c / (64 * (L : ℝ) ^ 2))) :
    α₀ + α₁ ≤ 1 / 8 ∧ 2 * L * (α₀ + α₁) < c := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have h₀' := h₀.trans (min_le_left _ _)
  have h₁' := h₁.trans (min_le_left _ _)
  refine ⟨by linarith, ?_⟩
  have h2 : α₀ + α₁ ≤ c / (32 * (L : ℝ) ^ 2) := by
    have e : c / (32 * (L : ℝ) ^ 2) = c / (64 * (L : ℝ) ^ 2) + c / (64 * (L : ℝ) ^ 2) := by
      field_simp
      ring
    rw [e]
    exact add_le_add (h₀.trans (min_le_right _ _)) (h₁.trans (min_le_right _ _))
  calc 2 * L * (α₀ + α₁) ≤ 2 * L * (c / (32 * (L : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = c / (16 * L) := by field_simp; ring
    _ < c := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith

end Rows

end LatticeGauge.LargeField
