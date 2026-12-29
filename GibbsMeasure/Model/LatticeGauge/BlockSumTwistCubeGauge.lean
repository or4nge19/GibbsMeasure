/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistPlaquette
public import GibbsMeasure.Model.LatticeGauge.GaugeAverageLocality
public import GibbsMeasure.Model.LatticeGauge.SmallField
public import GibbsMeasure.Model.LatticeGauge.TowerStepOnto

/-!
# CMP 99b (3.81) at a background with a gauge per cube

Said first: the objects are the carrier's normalised block-sum averages over the block average
(0.4) of T. Bałaban, CMP 109 (1987), with the contour family (a READING of `Q_j(U)` of CMP 98
(1985), 17, and of the averaged backgrounds `Ū^n`), on HERMITIAN fields. THE CUBE: CMP 99b (3.35)
(extract A.md:289, PDF p. 396) gives, for every cube `□` of its class, a gauge `u` on `□` with
`U^u = e^{iηA}` and `|A|`, `|∇^η A|` small ON `□`. Here the cube of the link `c` is a family `S`
of links of the levels, closed under the read sets of the block average
(`blockAverageReadLinks`), that contains the cone of `c`, the links read by its loops and the
plaquette balls of the row bound; on its fine links `u · U₀ = exp (i Z₀)`. WEAKER than (3.35):
`Z₀` is a field of the WHOLE torus in the curl-aware ball (the extension of the field of the cube
to the torus with these bounds is not compiled); the gradient is the plain lattice curl; that a
cube of side `O(1) M L^j η` of (3.35) contains the family `S` of `c` is not derived here. The
perturbation `Y'` is, on `S`, the field `Ad(u⁻¹) Y''` with `Y''` in the curl-aware ball (the
print's (3.37) with the covariant gradient, A.md:303, read in the gauge of the cube).

* `gaugeTransform_levelFieldN_apply_eq_of_eqOn`: if `u · U = V` on the fine links of a
  read-closed family `S`, the averaged fields of `U`, gauge transformed by `ū_j`, are those of `V`
  on `S j` (one statement for a cone and for a cube);
* `norm_plaquetteHolonomy_sub_one_eq_of_gaugeTransform_eqOn`,
  `norm_plaquetteHolonomy_levelFieldN_sub_one_eq_of_eqOn`,
  `norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_eq_of_eqOn`,
  `norm_levelFieldN_sub_eq_of_eqOn`, `gaugeTransform_twistField_apply_eq_of_eq`: the plaquettes,
  the loops and the moves of the levels are read on `S` and are gauge invariant in norm;
* `exists_levelFieldN_loops_lt_and_twistField_sub_le`: at `exp (i Z₀)` on the curl-aware ball the
  loops of every level are near `1` and the moves of `exp (i Y'') exp (i Z₀)` are at most
  `C_B s L^{K-m} η` (the bound on `B_n`, B.md:317, at the level fields);
* `exists_norm_levelFieldN_twistField_sub_le_of_cubeGauge`: the bound on `B_n` per cube;
* `exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_cubeGauge`: CMP 99b (3.81) at
  `exp (i Y') U₀` with a gauge per cube, no plaquette premise.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Transfer

omit [Fintype ι] in
/-- **The plaquettes are read on the links of the plaquette and are gauge invariant in norm**: if
`v · U = V` on a set of links containing those of `p`, then `‖U(∂p) - 1‖ = ‖V(∂p) - 1‖`. -/
theorem norm_plaquetteHolonomy_sub_one_eq_of_gaugeTransform_eqOn {M : ℕ}
    (v : (ι → ZMod M) → unitary A) {U V : LatticeLink (ι → ZMod M) ι → unitary A}
    {R : Set (LatticeLink (ι → ZMod M) ι)}
    (h : ∀ l ∈ R, gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v U l =
      V l) (p : LatticePlaquette (ι → ZMod M) ι)
    (hp : ∀ l ∈ pathLinks (Pi.single · 1) p.site (plaquetteWord p), l ∈ R) :
    ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ =
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ := by
  rw [← norm_plaquetteHolonomy_gaugeTransform_sub_one v U p, plaquetteHolonomy_eq_pathHolonomy,
    plaquetteHolonomy_eq_pathHolonomy, pathHolonomy_congr fun l hl ↦ h l (hp l hl)]

omit [Fintype ι] in
/-- **The twisted field in the gauge of the cube**: if `u · U = V` at the link `l` and
`Y(l) = Ad(u(x)⁻¹) Y''(l)`, `x` the site of `l`, then `u · (exp (i Y) U) = exp (i Y'') V` at `l`
(`twistField_gaugeTransform`). -/
theorem gaugeTransform_twistField_apply_eq_of_eq {M : ℕ} (u : (ι → ZMod M) → unitary A)
    {U V : LatticeLink (ι → ZMod M) ι → unitary A}
    {Y Y'' : LatticeLink (ι → ZMod M) ι → selfAdjoint A} (l : LatticeLink (ι → ZMod M) ι)
    (hU : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l = V l)
    (hY : Y l = frameConjInv u Y'' l) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u (twistField U Y) l =
      twistField V Y'' l := by
  calc gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u (twistField U Y) l
        = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
            (twistField U (frameConjInv u Y'')) l := by
          simp only [gaugeTransform_apply, twistField, hY]
    _ = twistField (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
          Y'' l := by rw [twistField_gaugeTransform]
    _ = twistField V Y'' l := by simp only [twistField, hU]

variable {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The averaged fields of a field gauge equivalent to `V` on a read-closed family** (the read
sets `blockAverageReadLinks` of the links of `S j` lie in `S (j + 1)`): if `u · U = V` on the fine
links of `S K`, then on the links of `S j`, `j ≤ K`, the averaged field of level `j` of `U`
transformed by the restricted gauge `ū_j` is that of `V` (`levelFieldN_gaugeTransform`,
`levelFieldN_apply_congr`). A cone and a cube are both such families. -/
theorem gaugeTransform_levelFieldN_apply_eq_of_eqOn
    {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)}
    (hS : ∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1))
    (u : (ι → ZMod (towerSize L N K)) → unitary A)
    {U V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (h : ∀ l ∈ S K, gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l =
      V l) {j : ℕ} (hj : j ≤ K) (l : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hl : l ∈ S j) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (levelGaugeN A L N K u j)
        (levelFieldN A L N K U j) l = levelFieldN A L N K V j l := by
  rw [← levelFieldN_gaugeTransform u U hj]
  exact levelFieldN_apply_congr hS h hj l hl

/-- **The plaquettes of the levels on a read-closed family** are those of `V` in norm, for a
plaquette of level `j` whose links lie in `S j`. -/
theorem norm_plaquetteHolonomy_levelFieldN_sub_one_eq_of_eqOn
    {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)}
    (hS : ∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1))
    (u : (ι → ZMod (towerSize L N K)) → unitary A)
    {U V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (h : ∀ l ∈ S K, gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l =
      V l) {j : ℕ} (hj : j ≤ K) (p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι)
    (hp : ∀ l ∈ pathLinks (Pi.single · 1) p.site (plaquetteWord p), l ∈ S j) :
    ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p : unitary A) : A) - 1‖ =
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K V j) p : unitary A) : A) - 1‖ :=
  norm_plaquetteHolonomy_sub_one_eq_of_gaugeTransform_eqOn (levelGaugeN A L N K u j)
    (fun l hl ↦ gaugeTransform_levelFieldN_apply_eq_of_eqOn hS u h hj l hl) p hp

/-- **The loops of the double-contour average on a read-closed family**: for a link `c'` of
level `n < K` in `S n`, the loops of its block average at the level `n + 1` of `U` are those of
`V` in norm (they are read links of `c'`, and a gauge conjugates a closed loop). -/
theorem norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_eq_of_eqOn
    {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)}
    (hS : ∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1))
    (u : (ι → ZMod (towerSize L N K)) → unitary A)
    {U V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (h : ∀ l ∈ S K, gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l =
      V l) {n : ℕ} (hn : n < K) (c' : LatticeLink (ι → ZMod (towerSize L N n)) ι)
    (hc' : c' ∈ S n) {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)}
    (ht : t ∈ loopIndex L) :
    ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (n + 1))
        (torusBlockCenter L (towerSize L N n) c'.site) (blockLoopWord L c'.dir t.2.1 t.2.2) :
          unitary A) : A) - 1‖ =
      ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K V (n + 1))
        (torusBlockCenter L (towerSize L N n) c'.site) (blockLoopWord L c'.dir t.2.1 t.2.2) :
          unitary A) : A) - 1‖ := by
  have hc : pathHolonomy (Pi.single · 1)
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (levelGaugeN A L N K u (n + 1)) (levelFieldN A L N K U (n + 1)))
      (torusBlockCenter L (towerSize L N n) c'.site) (blockLoopWord L c'.dir t.2.1 t.2.2) =
        pathHolonomy (Pi.single · 1) (levelFieldN A L N K V (n + 1))
          (torusBlockCenter L (towerSize L N n) c'.site) (blockLoopWord L c'.dir t.2.1 t.2.2) :=
    pathHolonomy_congr fun l hl ↦ gaugeTransform_levelFieldN_apply_eq_of_eqOn hS u h hn l
      (hS n hn c' hc' l (Or.inr ⟨t, ht, hl⟩))
  rw [← hc]
  exact (norm_pathHolonomy_blockLoopWord_gaugeTransform_sub_one _ _ _ c'.dir ht).symm

/-- **The moves of the levels on a read-closed family are gauge invariant**: if `u · U = V` and
`u · U' = V'` on the fine links of `S K`, then on a link `l ∈ S j`,
`‖Ū'^j(l) - Ū^j(l)‖ = ‖V̄'^j(l) - V̄^j(l)‖`. -/
theorem norm_levelFieldN_sub_eq_of_eqOn
    {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)}
    (hS : ∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1))
    (u : (ι → ZMod (towerSize L N K)) → unitary A)
    {U U' V V' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (h : ∀ l ∈ S K, gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l =
      V l)
    (h' : ∀ l ∈ S K, gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U' l =
      V' l) {j : ℕ} (hj : j ≤ K) (l : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (hl : l ∈ S j) :
    ‖((levelFieldN A L N K U' j l : unitary A) : A) - levelFieldN A L N K U j l‖ =
      ‖((levelFieldN A L N K V' j l : unitary A) : A) - levelFieldN A L N K V j l‖ := by
  rw [← gaugeTransform_levelFieldN_apply_eq_of_eqOn hS u h' hj l hl,
    ← gaugeTransform_levelFieldN_apply_eq_of_eqOn hS u h hj l hl, gaugeTransform_apply,
    gaugeTransform_apply]
  have e : ((levelGaugeN A L N K u j l.site * levelFieldN A L N K U' j l *
      (levelGaugeN A L N K u j (l.target (Pi.single · 1)))⁻¹ : unitary A) : A) -
      ((levelGaugeN A L N K u j l.site * levelFieldN A L N K U j l *
        (levelGaugeN A L N K u j (l.target (Pi.single · 1)))⁻¹ : unitary A) : A) =
      (levelGaugeN A L N K u j l.site : A) *
        (((levelFieldN A L N K U' j l : unitary A) : A) - levelFieldN A L N K U j l) *
        (((levelGaugeN A L N K u j (l.target (Pi.single · 1)))⁻¹ : unitary A) : A) := by
    simp only [Submonoid.coe_mul]
    noncomm_ring
  rw [e, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

end Transfer

section Cube

variable {L : ℕ} [NeZero L]

variable (L) in
/-- Said first: the carrier's `levelFieldN` (a READING of `Ū^n`), Hermitian fields, the
curl-aware ball of the whole torus in one gauge (CMP 99b (3.35), A.md:289, PDF p. 396, per cube;
(3.37), A.md:303, both inequalities, the second as the plain curl), `L^K η ≤ 1`.

**The loops and the moves of the levels at `exp (i Z₀)`**: for every `ρ' > 0` there are `r > 0`
and `C_B ≥ 0` (of `d`, `L`, the colour algebra and `ρ'`), chosen before the volume, the depth,
the spacing and the fields, such that for `Z₀` in the ball of radius `r` and `Y` in the ball of
radius `s ≤ r` every loop of the double-contour average at every level of `exp (i Z₀)` is within
`ρ'` of `1`, and `‖Ū^m(exp (i Y) exp (i Z₀))(l) - Ū^m(exp (i Z₀))(l)‖ ≤ C_B s L^{K-m} η` on every
link `l` of every level `m ≤ K` (the print's `|B_n| < O(1) α₁ Lⁿ ξ`, extract B.md:317, PDF
p. 17). -/
theorem exists_levelFieldN_loops_lt_and_twistField_sub_le (hL : 2 ≤ L) {ρ' : ℝ}
    (hρ' : 0 < ρ') :
    ∃ r > 0, ∃ CB ≥ 0, ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (Z₀ Y : FineField ι A L N K) (s : ℝ), 0 < s → s ≤ r →
      (∀ l, ‖(Z₀ l : A)‖ ≤ η * r) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p‖ ≤ η ^ 2 * r) →
      (∀ l, ‖(Y l : A)‖ ≤ η * s) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y l : A)) p‖ ≤ η ^ 2 * s) →
      (∀ n, n < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι, ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1)
          (levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) (n + 1))
          (torusBlockCenter L (towerSize L N n) c'.site) (blockLoopWord L c'.dir t.2.1 t.2.2) :
            unitary A) : A) - 1‖ < ρ') ∧
      ∀ m, m ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        ‖((levelFieldN A L N K (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y) m l :
          unitary A) : A) - levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) m l‖ ≤
          CB * s * ((L : ℝ) ^ (K - m) * η) := by
  obtain ⟨rb, hrb, CB, hCB, HB⟩ := exists_levelCoord_eq_relativeLevelLogC_and_norm_le
    (ι := ι) (A := A) L hL
  obtain ⟨τ, hτ, hτρ⟩ := exists_pos_lt_of_continuous
    (f := fun τ : ℝ ↦ Real.exp ((2 * Fintype.card ι * L + 2 * L) * τ) - 1) (by fun_prop)
    (by simp) hρ'
  obtain ⟨ra, hra, Ha⟩ := exists_levelFieldN_twistField_eq_unitaryField_levelLogC (ι := ι)
    (A := A) L hL hτ
  refine ⟨min rb ra, lt_min hrb hra, CB, hCB,
    fun N _ hN K η hη hσ Z₀ Y s hs hsr hZl hZc hYl hYc ↦ ⟨?_, ?_⟩⟩
  · have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    have hHa := Ha N hN K η hη hσ Z₀ Y
      (fun l ↦ (hZl l).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hη.le))
      (fun p ↦ (hZc p).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg η)))
      (fun l ↦ (hYl l).trans (mul_le_mul_of_nonneg_left (hsr.trans (min_le_right _ _)) hη.le))
      (fun p ↦ (hYc p).trans
        (mul_le_mul_of_nonneg_left (hsr.trans (min_le_right _ _)) (sq_nonneg η)))
    have hW : ∀ j, 0 ≤ j → j ≤ K → Unitary.toUnits ∘
        levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) j =
          expField (levelLogCN A L N K (fun l ↦ (Z₀ l : A)) j) := by
      intro j _ hj
      obtain ⟨-, -, ⟨h₀, e₀⟩, -⟩ := hHa j hj
      rw [e₀, toUnits_comp_unitaryField, levelLogCN, dite_eq_left (Nat.lt_succ_of_le hj)]
    have hbd : ∀ j, 0 ≤ j → j ≤ K → ∀ l, ‖levelLogCN A L N K (fun l ↦ (Z₀ l : A)) j l‖ ≤ τ := by
      intro j _ hj l
      rw [levelLogCN, dite_eq_left (Nat.lt_succ_of_le hj)]
      refine ((hHa j hj).1 l).trans ?_
      have hσj : (L : ℝ) ^ (K - j) * η ≤ 1 :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.sub_le K j)) hη.le).trans hσ
      have := mul_le_mul_of_nonneg_right hσj hτ.le
      linarith
    intro n hn c' t ht
    exact norm_loop_sub_one_lt_of_toUnits_levelFieldN_eq (fun l ↦ selfAdjoint.expUnitary (Z₀ l))
      (levelLogCN A L N K (fun l ↦ (Z₀ l : A))) hτ.le hW hbd hτρ n (Nat.zero_le n) hn c' t ht
  · intro m hm l
    have hB := HB N hN K η hη hσ Z₀ Y s hs (hsr.trans (min_le_left _ _))
      (fun l ↦ (hZl l).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hη.le))
      (fun p ↦ (hZc p).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg η)))
      hYl hYc m hm l
    exact (levelFieldN_twistField_apply_eq_and_norm_sub_le _ m Y l hB.2.2).2.trans hB.2.1

variable (L) in
/-- Said first: the objects are the carrier's averages over the block average (0.4) of CMP 109 (a
READING), on HERMITIAN fields. THEOREMS, certified on their statements and binders. THE CUBE of CMP
99b (3.35) (PDF p. 396) is READ as a family `S` of links of the levels, closed under the reads of
the block average, on whose fine links `u · U₀ = exp (i Z₀)`; in the (3.81) form it contains the
cone of the link, the links of the next level of the cone and the plaquette balls of the row bound.
NOT (3.35), said first: (i) `Z₀` and `Y″` are fields of the WHOLE torus in the curl-aware ball,
where (3.35) bounds the field of the cube on the cube only; the extension is not compiled; (ii) that
a cube of the class (a union of big blocks of side `O(1) M L^j η`, `O(1) ≥ 10`, inside two layers)
contains such a family is not derived; (iii) the plain curl stands for the gradient of (3.35) and
for the covariant gradient of (3.37), and both inequalities of (3.37) are asked; (iv) the smallness
is `r ε₀`, not the print's `O(1) M α₀`. `r`, `C`, `C_B` are bound after the dimension type, the
algebra and `L` only.

Said first: the carrier's `levelFieldN` (a READING of `Ū^n`), Hermitian fields. THE CUBE, said
first: a family `S` of links of the levels closed under the read sets of the block average, on
whose fine links `u · U₀ = exp (i Z₀)` and `Y' = Ad(u⁻¹) Y''`; `Z₀` and `Y''` are fields of the
WHOLE torus in the curl-aware ball (CMP 99b (3.35), A.md:289, PDF p. 396, bounds the field of the
cube on the cube only; the extension is not compiled), the gradient the plain lattice curl, both
inequalities of (3.37) (A.md:303; the print's bound asks the first only, B.md:317, PDF p. 406).

**The bound on `B_n` per cube** (CMP 99b, B.md:317, `|B_n| < O(1) α₁ Lⁿ ξ`, at a background with
a gauge per cube): for `L ≥ 2` there are `r > 0` and `C_B ≥ 0`, chosen before the volume, the
depth, the spacing, the background, the cube and the fields, such that on every link `l ∈ S m`,
`m ≤ K`, `‖Ū^m(exp (i Y') U₀)(l) - Ū^m(U₀)(l)‖ ≤ C_B s L^{K-m} η`. -/
theorem exists_norm_levelFieldN_twistField_sub_le_of_cubeGauge (hL : 2 ≤ L) :
    ∃ r > 0, ∃ CB ≥ 0, ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Y' : FineField ι A L N K)
        (S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι))
        (u : (ι → ZMod (towerSize L N K)) → unitary A) (Z₀ Y'' : FineField ι A L N K) (s : ℝ),
      0 < s → s ≤ r →
      (∀ l, ‖(Z₀ l : A)‖ ≤ η * r) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p‖ ≤ η ^ 2 * r) →
      (∀ l, ‖(Y'' l : A)‖ ≤ η * s) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y'' l : A)) p‖ ≤ η ^ 2 * s) →
      (∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1)) →
      (∀ l ∈ S K, gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U₀ l =
        selfAdjoint.expUnitary (Z₀ l)) →
      (∀ l ∈ S K, Y' l = frameConjInv u Y'' l) →
      ∀ m, m ≤ K → ∀ l ∈ S m,
        ‖((levelFieldN A L N K (twistField U₀ Y') m l : unitary A) : A) -
            levelFieldN A L N K U₀ m l‖ ≤ CB * s * ((L : ℝ) ^ (K - m) * η) := by
  obtain ⟨r, hr, CB, hCB, HP⟩ := exists_levelFieldN_loops_lt_and_twistField_sub_le (ι := ι)
    (A := A) L hL one_pos
  refine ⟨r, hr, CB, hCB, fun N _ hN K η hη hσ U₀ Y' S u Z₀ Y'' s hs hsr hZl hZc hYl hYc hS hU₀
    hY' m hm l hl ↦ ?_⟩
  rw [norm_levelFieldN_sub_eq_of_eqOn hS u hU₀ (fun l' hl' ↦
    gaugeTransform_twistField_apply_eq_of_eq (V := fun l ↦ selfAdjoint.expUnitary (Z₀ l)) u l'
      (hU₀ l' hl') (hY' l' hl')) hm l hl]
  exact (HP N hN K η hη hσ Z₀ Y'' s hs hsr hZl hZc hYl hYc).2 m hm l

variable (L) in
/-- Said first: the objects are the carrier's averages over the block average (0.4) of CMP 109 (a
READING), on HERMITIAN fields. THEOREMS, certified on their statements and binders. THE CUBE of CMP
99b (3.35) (PDF p. 396) is READ as a family `S` of links of the levels, closed under the reads of
the block average, on whose fine links `u · U₀ = exp (i Z₀)`; in the (3.81) form it contains the
cone of the link, the links of the next level of the cone and the plaquette balls of the row bound.
NOT (3.35), said first: (i) `Z₀` and `Y″` are fields of the WHOLE torus in the curl-aware ball,
where (3.35) bounds the field of the cube on the cube only; the extension is not compiled; (ii) that
a cube of the class (a union of big blocks of side `O(1) M L^j η`, `O(1) ≥ 10`, inside two layers)
contains such a family is not derived; (iii) the plain curl stands for the gradient of (3.35) and
for the covariant gradient of (3.37), and both inequalities of (3.37) are asked; (iv) the smallness
is `r ε₀`, not the print's `O(1) M α₀`. `r`, `C`, `C_B` are bound after the dimension type, the
algebra and `L` only.

Said first: the objects are the carrier's normalised block-sum averages over the block average
(0.4) of CMP 109 (a READING of the print's `Q_j(U)` and `Ū^n`), on HERMITIAN fields. THE CUBE,
said first: for the link `c`, a family `S` of links of the levels closed under the read sets of
the block average that contains the cone of `c` at every level, the links of level `n + 1` of the
cone, and the links of the plaquettes of the balls of the row bound around the corners; on its
fine links `u · U₀ = exp (i Z₀)` and `Y' = Ad(u⁻¹) Y''`. WEAKER than (3.35) (A.md:289, PDF p. 396):
`Z₀`, `Y''` are fields of the WHOLE torus in the curl-aware ball of radius `r ε₀` (the extension
of the field of the cube is not compiled), the gradient is the plain curl, both inequalities of
(3.37) (A.md:303; B.md:317 asks the first only, PDF p. 406); that a cube of (3.35) contains `S` is
not derived here. What stays a hypothesis besides: the layer hypotheses on the corners,
`L^K η ≤ 1`, the volume. The constants are of `d`, `L` and the colour algebra; `K₀ = 1 + E`.

**CMP 99b (3.81) at a background with a gauge per cube** (extract B.md:339, PDF p. 406): for
`L ≥ 2` there are `r > 0`, `C ≥ 0`, `C_B ≥ 0`, chosen before `ε₀`, `E`, the volume, the depth,
the spacing, the background, `Y'`, `i`, `c`, the layers, the cube, the fields of the cube, `s`
and `Y`, such that `‖P_i(exp (i Y') U₀) Y (c) - P_i(U₀) Y (c)‖` is at most
`(2 d)² (1 + E)² C L^{d-1} α Q_{K-i}''‖Y‖(c)`, `α = C_B s η L^{K-i}`. The plaquette bounds of the
averaged backgrounds and of the twisted field, the loops and the bound on `B_n` are discharged on
`S` (gauge invariance and locality of the levels). -/
theorem exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_cubeGauge
    (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∃ CB ≥ 0, ∀ ε₀ E : ℝ, 0 < ε₀ →
      432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
      2 * ε₀ < stepCompareRadius ι A L → 2 * stepMajorantConst ι A L * ε₀ ≤ E →
      8 * Fintype.card ι * E ≤ (L : ℝ) ^ 4 →
      ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Y' : FineField ι A L N K)
        {i : ℕ}, i ≤ K → ∀ (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (k : ℕ → ℕ)
        (Ω : (n : ℕ) → ℕ → Finset (ι → ZMod (towerSize L N n))) (kf : ℕ)
        (Ωf : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι))
        (u : (ι → ZMod (towerSize L N K)) → unitary A) (Z₀ Y'' : FineField ι A L N K) (s : ℝ),
      0 < s → s ≤ r * ε₀ →
      (∀ l, ‖(Z₀ l : A)‖ ≤ η * (r * ε₀)) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p‖ ≤ η ^ 2 * (r * ε₀)) →
      (∀ l, ‖(Y'' l : A)‖ ≤ η * s) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y'' l : A)) p‖ ≤ η ^ 2 * s) →
      (∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1)) →
      (∀ l ∈ S K, gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U₀ l =
        selfAdjoint.expUnitary (Z₀ l)) →
      (∀ l ∈ S K, Y' l = frameConjInv u Y'' l) →
      (∀ n ∈ Finset.Ico i K, k n ≤ n ∧
        n - Multiscale.layer (k n) (Ω n) (towerCorner L N n i c.site) ≤ i ∧
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N n)) ι,
          torusDist p.site (towerCorner L N n i c.site) ≤
            (((Fintype.card ι + 1 : ℕ) : ℝ) + (5 * Fintype.card ι + 5) * L + 2) *
              Multiscale.layerScale L (k n) (Ω n) (towerCorner L N n i c.site) →
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (plaquetteWord p), l ∈ S n) →
      kf ≤ K →
      (∀ n ∈ Finset.Ico i K, ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι,
        towerIndex L N n i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        towerIndex L N n i (c'.site + Pi.single c'.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        c' ∈ S n ∧ ∀ l : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
        torusBlockIndex L (towerSize L N n) l.site ∈
          ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
        torusBlockIndex L (towerSize L N n) (l.site + Pi.single l.dir 1) ∈
          ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
        l ∈ S (n + 1) ∧ K - Multiscale.layer kf Ωf (towerCorner L N K (n + 1) l.site) ≤ n + 1 ∧
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          torusDist p.site (towerCorner L N K (n + 1) l.site) ≤
            (((Fintype.card ι + 1 : ℕ) : ℝ) + (5 * Fintype.card ι + 5) * L + 2) *
              Multiscale.layerScale L kf Ωf (towerCorner L N K (n + 1) l.site) →
          ∀ l' ∈ pathLinks (Pi.single · 1) p.site (plaquetteWord p), l' ∈ S K) →
      ∀ Y : FineField ι A L N K,
        ‖(towerBlockSumAverageNormalized contourFamily (twistField U₀ Y') i Y c : A) -
            towerBlockSumAverageNormalized contourFamily U₀ i Y c‖ ≤
          (2 * Fintype.card ι) ^ 2 * (1 + E) ^ 2 * C *
            ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) * (CB * s * (η * (L : ℝ) ^ (K - i))) *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
              blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) := by
  obtain ⟨rt, Ct, hrt, hCt, T⟩ :=
    exists_norm_towerBlockSumAverageNormalized_sub_le_of_loops_local (ι := ι) (A := A) L hL
  obtain ⟨rp, hrp, CB, hCB, HP⟩ := exists_levelFieldN_loops_lt_and_twistField_sub_le (ι := ι)
    (A := A) L hL hrt
  obtain ⟨r₂, hr₂, H₂⟩ := exists_norm_plaquetteHolonomy_twistField_expUnitary_sub_one_le (ι := ι) A
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (min rp r₂) (min (rt / (CB + 1)) (1 / 16)) := ⟨_, rfl⟩
  have hrt' : 0 < rt / (CB + 1) := div_pos hrt (by positivity)
  have hρ0 : 0 < ρ := hρdef ▸ lt_min (lt_min hrp hr₂) (lt_min hrt' (by norm_num))
  have hρp : ρ ≤ rp := hρdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hρ₂ : ρ ≤ r₂ := hρdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hρt : ρ ≤ rt / (CB + 1) := hρdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hρ16 : ρ ≤ 1 / 16 := hρdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, hρ0, Ct, hCt, CB, hCB, fun ε₀ E hε₀ hκ hsc hE hdE N _ hN hN' K η hη hσ U₀ Y' i hiK
    c k Ω kf Ωf S u Z₀ Y'' s hs hsr hZl hZc hYl hYc hS hU₀ hY' hb hkf hc Y ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) < L := by linarith
  have hLK : (0 : ℝ) < (L : ℝ) ^ K := pow_pos hL0 K
  have hη1 : η ≤ 1 := le_trans (le_mul_of_one_le_left hη.le (one_le_pow₀ hL1)) hσ
  have hηK : η ≤ ((L : ℝ) ^ K)⁻¹ :=
    calc η = ((L : ℝ) ^ K)⁻¹ * ((L : ℝ) ^ K * η) := by
          rw [← mul_assoc, inv_mul_cancel₀ hLK.ne', one_mul]
      _ ≤ ((L : ℝ) ^ K)⁻¹ * 1 := mul_le_mul_of_nonneg_left hσ (inv_nonneg.2 hLK.le)
      _ = ((L : ℝ) ^ K)⁻¹ := mul_one _
  have hη2 : η ^ 2 ≤ (((L : ℝ) ^ K)⁻¹) ^ 2 := pow_le_pow_left₀ hη.le hηK 2
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hκ1 : 1 ≤ π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := by
    have h1 : (1 : ℝ) ≤ π * (Fintype.card ι + 1) := by nlinarith [Real.two_le_pi]
    exact one_le_mul_of_one_le_of_one_le h1 (by linarith)
  have hκ2 : 1 ≤ (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 := one_le_pow₀ hκ1
  have hε₀1 : ε₀ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hκ2 hε₀.le]
  have hρε : ρ * ε₀ ≤ ρ := mul_le_of_le_one_right hρ0.le hε₀1
  have hρε0 : 0 ≤ ρ * ε₀ := mul_nonneg hρ0.le hε₀.le
  have hρεp : ρ * ε₀ ≤ rp := hρε.trans hρp
  have hρε₂ : ρ * ε₀ ≤ r₂ := hρε.trans hρ₂
  have hρε16 : ρ * ε₀ ≤ 1 / 16 := hρε.trans hρ16
  have h4ρ : 4 * (ρ * ε₀) ≤ ε₀ := by nlinarith [mul_le_mul_of_nonneg_right hρ16 hε₀.le]
  have hκ' : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * (2 * (ρ * ε₀)) ≤
      1 / 3 :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hκ
  -- the ideal pair `exp (i Z₀)`, `exp (i Y'') exp (i Z₀)`
  have hZl' : ∀ l, ‖(Z₀ l : A)‖ ≤ η * rp :=
    fun l ↦ (hZl l).trans (mul_le_mul_of_nonneg_left hρεp hη.le)
  have hZc' : ∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p‖ ≤ η ^ 2 * rp :=
    fun p ↦ (hZc p).trans (mul_le_mul_of_nonneg_left hρεp (sq_nonneg η))
  obtain ⟨hloop, hmove⟩ := HP N hN K η hη hσ Z₀ Y'' s hs (hsr.trans hρεp) hZl' hZc' hYl hYc
  have hP1 : ∀ n, n ≤ K → ∀ (k' : ℕ) (Ω' : ℕ → Finset (ι → ZMod (towerSize L N n)))
      (x : ι → ZMod (towerSize L N n)), k' ≤ n →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N n)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
        (levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) n) p : unitary A) : A) -
          1‖ ≤ ε₀ / Multiscale.layerScale L k' Ω' x ^ 2 := by
    intro n hn k' Ω' x hk' p
    refine le_div_layerScale_sq_of_le_mul (by omega) Ω' x hk' hε₀.le ?_
    refine (norm_plaquetteHolonomy_levelFieldN_expUnitary_sub_one_le hL hN' hη hσ hρε0 hρε16
      hκ' Z₀ hZl hZc hn p).trans ?_
    exact mul_le_mul_of_nonneg_right h4ρ (sq_nonneg _)
  have hP2 : ∀ (x : ι → ZMod (towerSize L N K))
      (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι),
      ‖((plaquetteHolonomy (Pi.single · 1)
        (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y'') p : unitary A) : A) - 1‖ ≤
        ε₀ / Multiscale.layerScale L kf Ωf x ^ 2 := by
    intro x p
    refine le_div_layerScale_sq_of_le_mul (by omega) Ωf x hkf hε₀.le ?_
    have h := H₂ (towerSize L N K) η hη.le hη1 Z₀ Y'' (ρ * ε₀) hρε0 hρε₂ hZl hZc
      (fun l ↦ (hYl l).trans (mul_le_mul_of_nonneg_left hsr hη.le))
      (fun p ↦ (hYc p).trans (mul_le_mul_of_nonneg_left hsr (sq_nonneg η))) p
    refine h.trans ?_
    calc η ^ 2 * (4 * (ρ * ε₀)) ≤ (((L : ℝ) ^ K)⁻¹) ^ 2 * ε₀ :=
          mul_le_mul hη2 h4ρ (by linarith) (sq_nonneg _)
      _ = ε₀ * (((L : ℝ) ^ K)⁻¹) ^ 2 := mul_comm _ _
  -- the twisted field in the gauge of the cube
  have hU₁ : ∀ l ∈ S K, gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
      (twistField U₀ Y') l = twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y'' l :=
    fun l hl ↦ gaugeTransform_twistField_apply_eq_of_eq u l (hU₀ l hl) (hY' l hl)
  -- the constants
  have hηi : η * (L : ℝ) ^ (K - i) ≤ 1 :=
    calc η * (L : ℝ) ^ (K - i) ≤ η * (L : ℝ) ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (Nat.sub_le K i)) hη.le
      _ = (L : ℝ) ^ K * η := mul_comm _ _
      _ ≤ 1 := hσ
  have hsρ : s ≤ ρ := hsr.trans hρε
  have hCs : CB * s ≤ rt :=
    calc CB * s ≤ CB * (rt / (CB + 1)) := mul_le_mul_of_nonneg_left (hsρ.trans hρt) hCB
      _ ≤ (CB + 1) * (rt / (CB + 1)) := mul_le_mul_of_nonneg_right (by linarith) hrt'.le
      _ = rt := by field_simp
  have hα0 : 0 ≤ CB * s * (η * (L : ℝ) ^ (K - i)) := by positivity
  have hαr : CB * s * (η * (L : ℝ) ^ (K - i)) ≤ rt :=
    calc CB * s * (η * (L : ℝ) ^ (K - i)) ≤ CB * s * 1 :=
          mul_le_mul_of_nonneg_left hηi (mul_nonneg hCB hs.le)
      _ = CB * s := mul_one _
      _ ≤ rt := hCs
  have hp : (L : ℝ) ^ (K - i) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  exact T N K U₀ (twistField U₀ Y') hiK Y
    (show (0 : ℝ) ≤ 1 + E by
      linarith [le_trans (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (stepMajorantConst_nonneg (ι := ι) (A := A) L)) hε₀.le) hE]) hα0 hαr c
    (fun n hn c' h₁ h₂ t ht ↦ (norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_eq_of_eqOn hS u
      hU₀ (Finset.mem_Ico.1 hn).2 c' (hc n hn c' h₁ h₂).1 ht).trans_le
        (hloop n (Finset.mem_Ico.1 hn).2 c' t ht).le)
    (fun n hn c' h₁ h₂ l h₃ h₄ ↦ by
      rw [norm_levelFieldN_sub_eq_of_eqOn hS u hU₀ hU₁ (Finset.mem_Ico.1 hn).2 l
        ((hc n hn c' h₁ h₂).2 l h₃ h₄).1]
      refine (hmove (n + 1) (Finset.mem_Ico.1 hn).2 l).trans (le_of_eq ?_)
      rw [eq_mul_inv_iff_mul_eq₀ hp]
      ring)
    (fun n hn Z ↦ norm_towerBlockSumAverageNormalized_le_one_add_of_layer hL hN' (hb n hn).1
      (Ω n) (levelFieldN A L N K U₀ n) hε₀.le hκ hsc hE hdE (Finset.mem_Ico.1 hn).1 c
      (hb n hn).2.1 (fun p hp ↦ (norm_plaquetteHolonomy_levelFieldN_sub_one_eq_of_eqOn hS u hU₀
        (Finset.mem_Ico.1 hn).2.le p ((hb n hn).2.2 p hp)).trans_le
          (hP1 n (Finset.mem_Ico.1 hn).2.le (k n) (Ω n) _ (hb n hn).1 p)) Z)
    (fun n hn c' h₁ h₂ l h₃ h₄ ↦ norm_towerBlockSumAverageNormalized_le_one_add_of_layer hL hN'
      hkf Ωf (twistField U₀ Y') hε₀.le hκ hsc hE hdE (Finset.mem_Ico.1 hn).2 l
      ((hc n hn c' h₁ h₂).2 l h₃ h₄).2.1 (fun p hp ↦
        (norm_plaquetteHolonomy_sub_one_eq_of_gaugeTransform_eqOn u hU₁ p
          (((hc n hn c' h₁ h₂).2 l h₃ h₄).2.2 p hp)).trans_le (hP2 _ p)) Y)

end Cube

end LatticeGauge
