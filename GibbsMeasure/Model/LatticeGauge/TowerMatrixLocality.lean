/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumStep
public import GibbsMeasure.Model.LatticeGauge.BlockSumMajorantTower
public import GibbsMeasure.Model.LatticeGauge.TowerGaugeCovariance
public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianBounds
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerCentraliser
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerMagnetic

/-!
# Locality of the matrices of the Gaussian tower

The step matrices `q_j(U)` of the Gaussian tower of a background `U` (`gaussianStepMatrix`, the
matrices of the one-step linearised averages `stepAverageDeriv` in the bases `levelBasis b`) and
their products `Q_k(U) = q_{k-1}(U) ⋯ q_0(U)` (`Matrix.towerConstraint`) are local, at every
background:

* `stepAverageDeriv_single_apply_eq_zero`: on the torus `(ℤ/(L L^n N))^ι` of the level `n + 1`,
  the one-step linearised average of the elementary field `δ_l x` vanishes on a link `c` of the
  level `n` unless both ends of `l` have their sites of level `n` (`towerIndex`) at the ends of
  `c` (`stepAverageDeriv_apply_eq_zero`, `torusBlockIndex_towerIndex_succ`);
* `exists_levelCast_single`: the transport `levelCast` along `m = n + 1` carries an elementary
  field to the elementary field of a link whose ends have the same sites of level `n`;
* `gaussianStepMatrix_apply_eq_zero`: the entry of `q_j(U)` between a coordinate `c` of the level
  `K - (j + 1)` and a coordinate `l` of the level `K - j` is `0` unless both ends of the link of
  `l` have their sites of level `K - (j + 1)` at the ends of the link of `c`;
* `towerConstraint_gaussianStepMatrix_apply_eq_zero`: the entry of `Q_k(U)`, `k ≤ K`, between a
  coordinate `c` of the level `K - k` and a coordinate `y` of the finest level is `0` unless both
  ends of the link of `y` have their sites of level `K - k` at the ends of the link of `c`
  (induction on `k` through `Matrix.towerConstraint_succ'`, `Q_{k+1} = q_k Q_k`, and the nesting
  of the levels `LargeField.towerIndex_towerIndex`);
* `transpose_towerSlice_mul_self_apply_eq_zero`: the entry of `Sᵀ S`, `S` the composed slice of the
  axial slices (`Matrix.towerSlice`), between two coordinates of the finest level is `0` unless
  the sites of level `K - k` of their links lie in one pair `{s, s + e_μ}` (the Gram forms of the
  axial slices are diagonal, `exists_transpose_levelAxialSlice_mul_self_eq_diagonal`);
* `towerHessianMatrix_apply_eq_zero`: the entry of the Hessian matrix of the tower at zero
  multipliers between two coordinates is `0` unless their links lie in one plaquette of `P`: the
  increments of a plaquette read its four links, so the Hessian of the plaquette action has no
  mixed term between fields that no plaquette reads together
  (`curlIncrements_congr_of_plaquetteLinks`, `backgroundHessian_add_of_plaquetteLinks`,
  `BackgroundHessianBounds`; `dotProduct_towerHessianMatrix_mulVec`, polarization, symmetry of
  the second derivative);
* `backgroundHessian_congr_of_plaquetteLinks`, `towerHessianMatrix_apply_congr`: **locality in the
  background**: the Hessian of the plaquette action at a background reads the background only on
  the plaquettes on whose links the field does not vanish, so the entry of the Hessian matrix of
  the tower at zero multipliers between two coordinates is the same at two backgrounds that agree
  on the four links of every plaquette of `P` containing the link of one of the two coordinates;
* `towerIndex_piBlockEquiv_symm`: the site `e (L^k z + r)` of the chart of the blocks
  (`ZMod.piBlockEquiv`) has the site `z` on the torus of the level `K - k`.
* `eq_zero_or_eq_one_or_eq_neg_one_of_fromBlocks_blockChart_ne_zero`: **the range of the column of
  the saddle matrix in the chart of the blocks**: for `A = Matrix n n ℂ` and a cyclic `τ`, at every
  background, the entry of `Ξ = E Σ Eᴴ`, `Σ = [[H + Sᵀ S, Qᵀ], [-Q, 0]]`, between the indices of
  the chart at the sites `u` and `0` of the level `K - k` is `0` unless every coordinate of `u` is
  `0`, `1` or `-1`: the column has range `1` in the chart, for every `k ≤ K`.
* `abs_le_one_of_mapDomain_valMinAbs_blockChart_ne_zero`: **the centred column of a charge sector
  block is carried by the unit box**: the column of the phased sector block of
  `det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize_valMinAbs`, unwrapped
  at the centred representatives `v_a = (u a).valMinAbs`, vanishes unless `|v_a| ≤ 1` for every
  `a`: the hypothesis of `MagneticKernel.torusFold_eq_apply_valMinAbs` at `R = 1`, so on the torus
  of side `N' = L^{K-k} N ≥ 3` the fold of the centred column is its value at the centred
  representative.

At a background whose loops are near `1` the composed constraint is the matrix of the linearised
average of the level `K - k` (`exists_towerConstraint_gaussianStepMatrix`); the statements here are
about the matrix products and ask nothing of the background.
-/

@[expose] public section

namespace LatticeGauge

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

omit [Fintype κ] [DecidableEq κ] in
/-- **A one-step linearised average reads an elementary field only at the ends of its link**: for
a link `l` of the fine torus `(ℤ/(L L^n N))^ι` (the torus of the level `n + 1`), `q(W) (δ_l x) (c)`
is `0` unless both ends of `l` have their sites of level `n` (`towerIndex`) at the ends of the
link `c` of level `n` (`stepAverageDeriv_apply_eq_zero`, `torusBlockIndex_towerIndex_succ`). -/
theorem stepAverageDeriv_single_apply_eq_zero {n : ℕ}
    (W : LatticeLink (ι → ZMod (L * towerSize L N n)) ι → unitary A)
    (l : LatticeLink (ι → ZMod (L * towerSize L N n)) ι) (x : selfAdjoint A)
    (c : LatticeLink (ι → ZMod (towerSize L N n)) ι)
    (hl : towerIndex L N (n + 1) n l.site ∉
        ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N n))) ∨
      towerIndex L N (n + 1) n (l.site + Pi.single l.dir 1) ∉
        ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N n)))) :
    stepAverageDeriv L (towerSize L N n) W (Pi.single l x) c = 0 := by
  have e0 : ∀ y : ι → ZMod (towerSize L N (n + 1)),
      torusBlockIndex L (towerSize L N n) y = towerIndex L N (n + 1) n y := fun y ↦
    (congrArg (torusBlockIndex L (towerSize L N n))
      (towerIndex_self (L := L) (N := N) (k := n + 1) y)).symm.trans
      (torusBlockIndex_towerIndex_succ (L := L) (N := N) (le_refl (n + 1)) y)
  refine stepAverageDeriv_apply_eq_zero fun l' h1 h2 ↦ ?_
  rcases eq_or_ne l' l with rfl | hne
  · exfalso
    rcases hl with hl | hl
    · exact hl (e0 l'.site ▸ h1)
    · exact hl (e0 (l'.site + Pi.single l'.dir 1) ▸ h2)
  · exact Pi.single_eq_of_ne (M := fun _ ↦ selfAdjoint A) hne x

omit [Fintype κ] [DecidableEq κ] [NeZero L] [NeZero N] in
/-- **An elementary field transported along `m = n + 1`** (`levelCast`) is the elementary field of
a link of the torus `(ℤ/(L L^n N))^ι` whose two ends have the same sites of level `n`. -/
theorem exists_levelCast_single {m n : ℕ} (h : m = n + 1)
    (l : LatticeLink (ι → ZMod (towerSize L N m)) ι) (x : selfAdjoint A) :
    ∃ l' : LatticeLink (ι → ZMod (L * towerSize L N n)) ι,
      levelCast ι A L N h (Pi.single l x) = Pi.single l' x ∧
      towerIndex L N m n l.site = towerIndex L N (n + 1) n l'.site ∧
      towerIndex L N m n (l.site + Pi.single l.dir 1) =
        towerIndex L N (n + 1) n (l'.site + Pi.single l'.dir 1) := by
  subst h
  exact ⟨l, rfl, rfl, rfl⟩

/-- **Locality of a step matrix of the Gaussian tower**: at every background `U`, the entry of
`q_j(U)` (`gaussianStepMatrix`) between a coordinate `c` of the level `K - (j + 1)` and a
coordinate `l` of the level `K - j` is `0` unless both ends of the link of `l` have their sites of
the level `K - (j + 1)` at the ends of the link of `c` (`stepAverageDeriv_single_apply_eq_zero`,
`exists_levelCast_single`). -/
theorem gaussianStepMatrix_apply_eq_zero (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (c : levelCoordIndex ι κ L N (K - (j + 1))) (l : levelCoordIndex ι κ L N (K - j))
    (hl : towerIndex L N (K - j) (K - (j + 1)) l.1.site ∉
        ({c.1.site, c.1.site + Pi.single c.1.dir 1} :
          Finset (ι → ZMod (towerSize L N (K - (j + 1))))) ∨
      towerIndex L N (K - j) (K - (j + 1)) (l.1.site + Pi.single l.1.dir 1) ∉
        ({c.1.site, c.1.site + Pi.single c.1.dir 1} :
          Finset (ι → ZMod (towerSize L N (K - (j + 1)))))) :
    gaussianStepMatrix b U j c l = 0 := by
  unfold gaussianStepMatrix
  split_ifs with hj
  · obtain ⟨l', hcast, h1, h2⟩ := exists_levelCast_single (L := L) (N := N) (A := A)
      (by omega : K - j = K - (j + 1) + 1) l.1 (b l.2)
    have hb : levelBasis b (K - j) l = Pi.single l.1 (b l.2) := by simp [levelBasis]
    have H := stepAverageDeriv_single_apply_eq_zero
      (levelFieldN A L N K U (K - (j + 1) + 1)) l' (b l.2) c.1 (by rw [← h1, ← h2]; exact hl)
    have key : stepAverageDeriv L (towerSize L N (K - (j + 1)))
        (levelFieldN A L N K U (K - (j + 1) + 1))
        (levelCast ι A L N (by omega : K - j = K - (j + 1) + 1) (levelBasis b (K - j) l)) c.1 = 0 :=
      (congrArg (fun X : LatticeLink (ι → ZMod (L * towerSize L N (K - (j + 1)))) ι →
          selfAdjoint A ↦ stepAverageDeriv L (towerSize L N (K - (j + 1)))
            (levelFieldN A L N K U (K - (j + 1) + 1)) X c.1)
        ((congrArg (levelCast ι A L N (by omega : K - j = K - (j + 1) + 1)) hb).trans
          hcast)).trans H
    rw [LinearMap.toMatrix_apply, levelBasis_repr_apply]
    change b.repr (stepAverageDeriv L (towerSize L N (K - (j + 1)))
        (levelFieldN A L N K U (K - (j + 1) + 1))
        (levelCast ι A L N (by omega : K - j = K - (j + 1) + 1) (levelBasis b (K - j) l)) c.1)
      c.2 = 0
    rw [key]
    simp
  · rfl

/-- **Locality of the composed constraint of the Gaussian tower**: at every background `U` and for
`k ≤ K`, the entry of `Q_k(U) = q_{k-1}(U) ⋯ q_0(U)`
(`Matrix.towerConstraint (gaussianStepMatrix b U) k`) between a coordinate `c` of the level `K - k`
and a coordinate `y` of the finest level is `0` unless both ends of the link of `y` have their
sites of level `K - k` at the ends of the link of `c` (`gaussianStepMatrix_apply_eq_zero`,
`Matrix.towerConstraint_succ'`, `LargeField.towerIndex_towerIndex`). -/
theorem towerConstraint_gaussianStepMatrix_apply_eq_zero (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {k : ℕ} (hk : k ≤ K)
    (c : levelCoordIndex ι κ L N (K - k)) (y : levelCoordIndex ι κ L N (K - 0))
    (hy : towerIndex L N (K - 0) (K - k) y.1.site ∉
        ({c.1.site, c.1.site + Pi.single c.1.dir 1} : Finset (ι → ZMod (towerSize L N (K - k)))) ∨
      towerIndex L N (K - 0) (K - k) (y.1.site + Pi.single y.1.dir 1) ∉
        ({c.1.site, c.1.site + Pi.single c.1.dir 1} :
          Finset (ι → ZMod (towerSize L N (K - k))))) :
    Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b U) k c y = 0 := by
  suffices H : ∀ m, m ≤ K → ∀ c : levelCoordIndex ι κ L N (K - m),
      Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) m c y ≠ 0 →
      towerIndex L N (K - 0) (K - m) y.1.site ∈
          ({c.1.site, c.1.site + Pi.single c.1.dir 1} :
            Finset (ι → ZMod (towerSize L N (K - m)))) ∧
        towerIndex L N (K - 0) (K - m) (y.1.site + Pi.single y.1.dir 1) ∈
          ({c.1.site, c.1.site + Pi.single c.1.dir 1} :
            Finset (ι → ZMod (towerSize L N (K - m)))) by
    by_contra hne
    rcases hy with h | h
    · exact h (H k hk c hne).1
    · exact h (H k hk c hne).2
  intro m
  induction m with
  | zero =>
    intro _ c hc
    rw [Matrix.towerConstraint_zero, Matrix.one_apply] at hc
    split_ifs at hc with hcy
    · subst hcy
      rw [towerIndex_self, towerIndex_self]
      exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    · exact absurd rfl hc
  | succ m ih =>
    intro hm c hc
    rw [Matrix.towerConstraint_succ', Matrix.mul_apply] at hc
    obtain ⟨c', -, hc'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have h2 := ih (by omega) c' (right_ne_zero_of_mul hc')
    have hs : ¬ (towerIndex L N (K - m) (K - (m + 1)) c'.1.site ∉
          ({c.1.site, c.1.site + Pi.single c.1.dir 1} :
            Finset (ι → ZMod (towerSize L N (K - (m + 1))))) ∨
        towerIndex L N (K - m) (K - (m + 1)) (c'.1.site + Pi.single c'.1.dir 1) ∉
          ({c.1.site, c.1.site + Pi.single c.1.dir 1} :
            Finset (ι → ZMod (towerSize L N (K - (m + 1)))))) :=
      fun h ↦ left_ne_zero_of_mul hc' (gaussianStepMatrix_apply_eq_zero b U c c' h)
    rw [not_or, not_not, not_not] at hs
    have key : ∀ x : ι → ZMod (towerSize L N (K - 0)),
        towerIndex L N (K - 0) (K - m) x ∈
          ({c'.1.site, c'.1.site + Pi.single c'.1.dir 1} :
            Finset (ι → ZMod (towerSize L N (K - m)))) →
        towerIndex L N (K - 0) (K - (m + 1)) x ∈
          ({c.1.site, c.1.site + Pi.single c.1.dir 1} :
            Finset (ι → ZMod (towerSize L N (K - (m + 1))))) := by
      intro x hx
      rw [← LargeField.towerIndex_towerIndex (by omega : K - (m + 1) ≤ K - m)
        (by omega : K - m ≤ K - 0) x]
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h]
        exact hs.1
      · rw [Finset.mem_singleton.1 h]
        exact hs.2
    exact ⟨key _ h2.1, key _ h2.2⟩

end LatticeGauge

namespace LatticeGauge

variable {ι : Type*} {L N : ℕ} [NeZero L] [NeZero N]

/-- **The site of level `K - k` of a site of the chart of the blocks is its block**: for `k ≤ K` and
a ring isomorphism `e : ℤ/(L^k L^{K-k} N) ≅ ℤ/(L^K N)`, the site `e (L^k z + r)` of the finest
torus (`ZMod.piBlockEquiv`) has the site `z` on the torus of the level `K - k` (`towerIndex`):
`⌊(L^k z̃ + r̃) / L^k⌋ = z̃` for the representatives `0 ≤ z̃ < L^{K-k} N`, `0 ≤ r̃ < L^k`. -/
theorem towerIndex_piBlockEquiv_symm {K k : ℕ} (hk : k ≤ K)
    (e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)))
    (z : ι → ZMod (towerSize L N (K - k))) (r : ι → ZMod (L ^ k)) :
    towerIndex L N (K - 0) (K - k)
      (fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm (z, r) a)) = z := by
  funext a
  have hL : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hr : (r a).val < L ^ k := ZMod.val_lt (r a)
  have hz : (z a).val < towerSize L N (K - k) := ZMod.val_lt (z a)
  have h2 : towerSize L N (K - 0) = L ^ k * towerSize L N (K - k) := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.sub_zero, Nat.add_sub_cancel' hk]
  have hlt : L ^ k * (z a).val + (r a).val < towerSize L N (K - 0) := by
    rw [h2]
    calc L ^ k * (z a).val + (r a).val < L ^ k * (z a).val + L ^ k := Nat.add_lt_add_left hr _
      _ = L ^ k * ((z a).val + 1) := by ring
      _ ≤ L ^ k * towerSize L N (K - k) := Nat.mul_le_mul_left _ hz
  simp only [towerIndex, ZMod.piBlockEquiv_symm_apply, ZMod.blockEquiv, Equiv.coe_fn_symm_mk,
    map_natCast]
  rw [ZMod.val_natCast_of_lt hlt, show K - 0 - (K - k) = k by omega, Nat.mul_add_div hL,
    Nat.div_eq_of_lt hr, add_zero, ZMod.natCast_zmod_val]

section TowerHessian

variable {A κ : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {K : ℕ}

omit [Fintype κ] [DecidableEq κ] in
/-- **Locality of the Hessian matrix of the tower at zero multipliers**: the entry of
`towerHessianMatrix b τ P U m 0` between the coordinates `i` and `j` is `0` unless the links of
`i` and of `j` are both among the four links of one plaquette of `P`
(`dotProduct_towerHessianMatrix_mulVec`, `backgroundHessian_add_of_plaquetteLinks`, and the
symmetry of the second derivative of the analytic plaquette action). -/
theorem towerHessianMatrix_apply_eq_zero [Finite κ] (b : Module.Basis κ ℝ (selfAdjoint A))
    (τ : A →L[ℝ] ℝ) (htr : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (m : ℕ)
    (i j : levelCoordIndex ι κ L N K)
    (hij : ∀ p ∈ P,
      i.1 ∉ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), ⟨p.site, p.dir2⟩,
        ⟨p.site + Pi.single p.dir1 1, p.dir2⟩, ⟨p.site + Pi.single p.dir2 1, p.dir1⟩] ∨
      j.1 ∉ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), ⟨p.site, p.dir2⟩,
        ⟨p.site + Pi.single p.dir1 1, p.dir2⟩, ⟨p.site + Pi.single p.dir2 1, p.dir1⟩]) :
    towerHessianMatrix b τ P U m 0 i j = 0 := by
  classical
  have := Fintype.ofFinite κ
  have hsymm : towerHessianMatrix b τ P U m 0 j i = towerHessianMatrix b τ P U m 0 i j := by
    have hf : towerLagrangian τ P U m 0 =
        fun Y ↦ plaquetteAction (Pi.single · 1) τ P (twistField U Y) := by
      funext Y
      simp [towerLagrangian]
    have hs := (analyticAt_plaquetteAction_twistField (Pi.single · 1) τ P U 0).contDiffAt
      |>.isSymmSndFDerivAt_of_omega
    simp only [towerHessianMatrix, Matrix.of_apply, hf]
    exact hs _ _
  have hbasis : ∀ c : levelCoordIndex ι κ L N K,
      (levelBasis b K).equivFun.symm (Pi.single c 1) = Pi.single c.1 (b c.2) := fun c ↦ by
    simp [levelBasis]
  have hcond : ∀ p ∈ P,
      (∀ l ∈ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), ⟨p.site, p.dir2⟩,
        ⟨p.site + Pi.single p.dir1 1, p.dir2⟩, ⟨p.site + Pi.single p.dir2 1, p.dir1⟩],
          (Pi.single i.1 (b i.2) :
            LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) l = 0) ∨
      (∀ l ∈ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), ⟨p.site, p.dir2⟩,
        ⟨p.site + Pi.single p.dir1 1, p.dir2⟩, ⟨p.site + Pi.single p.dir2 1, p.dir1⟩],
          (Pi.single j.1 (b j.2) :
            LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) l = 0) := by
    intro p hp
    rcases hij p hp with h | h
    · exact Or.inl fun l hl ↦
        Pi.single_eq_of_ne (M := fun _ ↦ selfAdjoint A) (fun e : l = i.1 ↦ h (e ▸ hl)) _
    · exact Or.inr fun l hl ↦
        Pi.single_eq_of_ne (M := fun _ ↦ selfAdjoint A) (fun e : l = j.1 ↦ h (e ▸ hl)) _
  have hadd := backgroundHessian_add_of_plaquetteLinks (Pi.single · 1) U τ htr P _ _ hcond
  have e1 := dotProduct_towerHessianMatrix_mulVec b τ P U m (Pi.single i 1 + Pi.single j 1)
  have e2 := dotProduct_towerHessianMatrix_mulVec b τ P U m (Pi.single i 1)
  have e3 := dotProduct_towerHessianMatrix_mulVec b τ P U m (Pi.single j 1)
  rw [map_add, hbasis, hbasis, hadd, ← hbasis i, ← hbasis j, ← e2, ← e3] at e1
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, Matrix.mulVec_single_one,
    single_dotProduct, Matrix.col_apply, one_mul] at e1
  linarith [hsymm, e1]

omit [Fintype ι] in
/-- **The Hessian at a background reads the background on the plaquettes the field meets**: if
two backgrounds `W`, `W'` agree on the four links of every plaquette of `P` on one of whose links
the field `Y` does not vanish, the Hessians of the plaquette action at `W` and at `W'` agree at
`Y` (`backgroundHessian_eq_sum_curlIncrements`: the term of a plaquette reads the background on
its links, `curlIncrements`, `plaquetteHolonomy`; it vanishes when `Y` vanishes on its links,
`curlIncrements_congr_of_plaquetteLinks`). -/
theorem backgroundHessian_congr_of_plaquetteLinks {X : Type*} [AddCommGroup X] (e : ι → X)
    (τ : A →L[ℝ] ℝ) (htr : ∀ a b, τ (a * b) = τ (b * a)) (P : Finset (LatticePlaquette X ι))
    {W W' : LatticeLink X ι → unitary A} (Y : LatticeLink X ι → selfAdjoint A)
    (h : ∀ p ∈ P, (∃ l ∈ [(⟨p.site, p.dir1⟩ : LatticeLink X ι), ⟨p.site, p.dir2⟩,
      ⟨p.site + e p.dir1, p.dir2⟩, ⟨p.site + e p.dir2, p.dir1⟩], Y l ≠ 0) →
      ∀ l ∈ [(⟨p.site, p.dir1⟩ : LatticeLink X ι), ⟨p.site, p.dir2⟩,
        ⟨p.site + e p.dir1, p.dir2⟩, ⟨p.site + e p.dir2, p.dir1⟩], W l = W' l) :
    backgroundHessian e W τ P Y = backgroundHessian e W' τ P Y := by
  rw [backgroundHessian_eq_sum_curlIncrements e W τ htr,
    backgroundHessian_eq_sum_curlIncrements e W' τ htr]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  by_cases hY : ∃ l ∈ [(⟨p.site, p.dir1⟩ : LatticeLink X ι), ⟨p.site, p.dir2⟩,
      ⟨p.site + e p.dir1, p.dir2⟩, ⟨p.site + e p.dir2, p.dir1⟩], Y l ≠ 0
  · have hW := h p hp hY
    have h1 : curlIncrements e W Y p = curlIncrements e W' Y p := by
      simp only [curlIncrements, hW ⟨p.site, p.dir1⟩ (by simp), hW ⟨p.site, p.dir2⟩ (by simp)]
    have h2 : plaquetteHolonomy e W p = plaquetteHolonomy e W' p := by
      simp only [plaquetteHolonomy, squareHolonomy]
      rw [hW ⟨p.site, p.dir1⟩ (by simp), hW ⟨p.site + e p.dir1, p.dir2⟩ (by simp),
        hW ⟨p.site + e p.dir2, p.dir1⟩ (by simp), hW ⟨p.site, p.dir2⟩ (by simp)]
    rw [h1, h2]
  · have hY' : ∀ l ∈ [(⟨p.site, p.dir1⟩ : LatticeLink X ι), ⟨p.site, p.dir2⟩,
        ⟨p.site + e p.dir1, p.dir2⟩, ⟨p.site + e p.dir2, p.dir1⟩], Y l = 0 :=
      fun l hl ↦ not_not.1 fun h ↦ hY ⟨l, hl, h⟩
    have h0 := curlIncrements_congr_of_plaquetteLinks e W (Z := 0) p fun l hl ↦ hY' l hl
    have h0' := curlIncrements_congr_of_plaquetteLinks e W' (Z := 0) p fun l hl ↦ hY' l hl
    rw [h0, h0']
    simp [curlIncrements, List.expProdDeriv₂]

omit [Fintype κ] [DecidableEq κ] in
/-- **Locality in the background of the Hessian matrix of the tower at zero multipliers**: if two
backgrounds `U`, `U'` agree on the four links of every plaquette of `P` that contains the link of
the coordinate `i` or the link of the coordinate `j`, the entries of
`towerHessianMatrix b τ P U m 0` and `towerHessianMatrix b τ P U' m 0` between `i` and `j` agree
(the entry is the polarization of the form `dotProduct_towerHessianMatrix_mulVec` of the
symmetric Hessian, `backgroundHessian_congr_of_plaquetteLinks` at fields carried by the two
links). -/
theorem towerHessianMatrix_apply_congr [Finite κ] (b : Module.Basis κ ℝ (selfAdjoint A))
    (τ : A →L[ℝ] ℝ) (htr : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    (U U' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (m : ℕ)
    (i j : levelCoordIndex ι κ L N K)
    (hUU : ∀ p ∈ P,
      (i.1 ∈ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), ⟨p.site, p.dir2⟩,
        ⟨p.site + Pi.single p.dir1 1, p.dir2⟩, ⟨p.site + Pi.single p.dir2 1, p.dir1⟩] ∨
      j.1 ∈ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), ⟨p.site, p.dir2⟩,
        ⟨p.site + Pi.single p.dir1 1, p.dir2⟩, ⟨p.site + Pi.single p.dir2 1, p.dir1⟩]) →
      ∀ l ∈ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), ⟨p.site, p.dir2⟩,
        ⟨p.site + Pi.single p.dir1 1, p.dir2⟩, ⟨p.site + Pi.single p.dir2 1, p.dir1⟩],
        U l = U' l) :
    towerHessianMatrix b τ P U m 0 i j = towerHessianMatrix b τ P U' m 0 i j := by
  classical
  have := Fintype.ofFinite κ
  have hsymm : ∀ V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      towerHessianMatrix b τ P V m 0 j i = towerHessianMatrix b τ P V m 0 i j := by
    intro V
    have hf : towerLagrangian τ P V m 0 =
        fun Y ↦ plaquetteAction (Pi.single · 1) τ P (twistField V Y) := by
      funext Y
      simp [towerLagrangian]
    have hs := (analyticAt_plaquetteAction_twistField (Pi.single · 1) τ P V 0).contDiffAt
      |>.isSymmSndFDerivAt_of_omega
    simp only [towerHessianMatrix, Matrix.of_apply, hf]
    exact hs _ _
  have hbasis : ∀ c : levelCoordIndex ι κ L N K,
      (levelBasis b K).equivFun.symm (Pi.single c 1) = Pi.single c.1 (b c.2) := fun c ↦ by
    simp [levelBasis]
  have key : ∀ V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      2 * towerHessianMatrix b τ P V m 0 i j =
        backgroundHessian (Pi.single · 1) V τ P (Pi.single i.1 (b i.2) + Pi.single j.1 (b j.2)) -
          backgroundHessian (Pi.single · 1) V τ P (Pi.single i.1 (b i.2)) -
          backgroundHessian (Pi.single · 1) V τ P (Pi.single j.1 (b j.2)) := by
    intro V
    have e1 := dotProduct_towerHessianMatrix_mulVec b τ P V m (Pi.single i 1 + Pi.single j 1)
    have e2 := dotProduct_towerHessianMatrix_mulVec b τ P V m (Pi.single i 1)
    have e3 := dotProduct_towerHessianMatrix_mulVec b τ P V m (Pi.single j 1)
    rw [map_add, hbasis, hbasis] at e1
    rw [hbasis] at e2 e3
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, Matrix.mulVec_single_one,
      single_dotProduct, Matrix.col_apply, one_mul] at e1 e2 e3
    linarith [hsymm V]
  have hc : ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      (∀ l, l ≠ i.1 → l ≠ j.1 → Y l = 0) →
      backgroundHessian (Pi.single · 1) U τ P Y = backgroundHessian (Pi.single · 1) U' τ P Y := by
    intro Y hY
    refine backgroundHessian_congr_of_plaquetteLinks (Pi.single · 1) τ htr P Y
      fun p hp ⟨l, hl, hl0⟩ ↦ hUU p hp ?_
    by_contra hn
    exact hl0 (hY l (fun h ↦ hn (Or.inl (h ▸ hl))) (fun h ↦ hn (Or.inr (h ▸ hl))))
  have s1 : ∀ l, l ≠ i.1 → l ≠ j.1 → (Pi.single i.1 (b i.2) + Pi.single j.1 (b j.2) :
      LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) l = 0 := fun l h1 h2 ↦ by
    simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
  have s2 : ∀ l, l ≠ i.1 → l ≠ j.1 → (Pi.single i.1 (b i.2) :
      LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) l = 0 := fun l h1 _ ↦ by
    simp [Pi.single_eq_of_ne h1]
  have s3 : ∀ l, l ≠ i.1 → l ≠ j.1 → (Pi.single j.1 (b j.2) :
      LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) l = 0 := fun l _ h2 ↦ by
    simp [Pi.single_eq_of_ne h2]
  have hk := key U
  have hk' := key U'
  rw [hc _ s1, hc _ s2, hc _ s3] at hk
  linarith

end TowerHessian

section TowerSliceForm

variable {A κ : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {K : ℕ}

open scoped Matrix in
/-- **Locality of the form of the composed slice of the tower**: for the composed slice
`S = (σ₀; σ₁ Q₁; …; σ_k Q_k)` of the axial slices (`Matrix.towerSlice`, `levelAxialSlice`) at a
background `U` and `k ≤ K`, the entry of `Sᵀ S` between two coordinates `y`, `y'` of the finest
level is `0` unless the sites of level `K - k` of the links of `y` and of `y'` lie in one pair
`{s, s + e_μ}` (`Matrix.transpose_towerSlice_mul_self`; the Gram forms of the axial slices are
diagonal, `exists_transpose_levelAxialSlice_mul_self_eq_diagonal`;
`towerConstraint_gaussianStepMatrix_apply_eq_zero`). -/
theorem transpose_towerSlice_mul_self_apply_eq_zero (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (o : List ι) {k : ℕ}
    (hk : k ≤ K) (y y' : levelCoordIndex ι κ L N (K - 0))
    (h : ∀ (s : ι → ZMod (towerSize L N (K - k))) (μ : ι),
      towerIndex L N (K - 0) (K - k) y.1.site ∉
          ({s, s + Pi.single μ 1} : Finset (ι → ZMod (towerSize L N (K - k)))) ∨
        towerIndex L N (K - 0) (K - k) y'.1.site ∉
          ({s, s + Pi.single μ 1} : Finset (ι → ZMod (towerSize L N (K - k))))) :
    ((Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) (gaussianStepMatrix b U)
        (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k)ᵀ *
      Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j)) (gaussianStepMatrix b U)
        (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k)
      y y' = 0 := by
  have hne : y ≠ y' := by
    rintro rfl
    rcases h (towerIndex L N (K - 0) (K - k) y.1.site) y.1.dir with h' | h' <;>
      exact h' (Finset.mem_insert_self _ _)
  rw [Matrix.transpose_towerSlice_mul_self, Matrix.towerPullback_eq_sum, Matrix.add_apply,
    Matrix.sum_apply]
  obtain ⟨w₀, hw₀⟩ := exists_transpose_levelAxialSlice_mul_self_eq_diagonal (ι := ι) (κ := κ)
    (L := L) (N := N) (K := K) o k 0
  rw [hw₀, Matrix.diagonal_apply_ne _ hne, zero_add]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hdk : d + 1 ≤ k := Finset.mem_range.1 hd
  obtain ⟨w, hw⟩ := exists_transpose_levelAxialSlice_mul_self_eq_diagonal (ι := ι) (κ := κ)
    (L := L) (N := N) (K := K) o k (d + 1)
  beta_reduce
  rw [hw, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  have hpair : ∀ x : ι → ZMod (towerSize L N (K - 0)),
      towerIndex L N (K - 0) (K - (d + 1)) x ∈
          ({c.1.site, c.1.site + Pi.single c.1.dir 1} :
            Finset (ι → ZMod (towerSize L N (K - (d + 1))))) →
        towerIndex L N (K - 0) (K - k) x ∈
          ({towerIndex L N (K - (d + 1)) (K - k) c.1.site,
            towerIndex L N (K - (d + 1)) (K - k) c.1.site + Pi.single c.1.dir 1} :
            Finset (ι → ZMod (towerSize L N (K - k)))) := by
    intro x hx
    rw [← LargeField.towerIndex_towerIndex (by omega : K - k ≤ K - (d + 1))
      (by omega : K - (d + 1) ≤ K - 0) x]
    rcases Finset.mem_insert.1 hx with hx | hx
    · rw [hx]
      exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.1 hx]
      rcases towerIndex_add_single_eq_or (L := L) (N := N) (by omega : K - k ≤ K - (d + 1))
          c.1.site c.1.dir with h' | h'
      · rw [h']
        exact Finset.mem_insert_self _ _
      · rw [h']
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  by_cases h1 : towerIndex L N (K - 0) (K - (d + 1)) y.1.site ∈
      ({c.1.site, c.1.site + Pi.single c.1.dir 1} :
        Finset (ι → ZMod (towerSize L N (K - (d + 1)))))
  · by_cases h2 : towerIndex L N (K - 0) (K - (d + 1)) y'.1.site ∈
        ({c.1.site, c.1.site + Pi.single c.1.dir 1} :
          Finset (ι → ZMod (towerSize L N (K - (d + 1)))))
    · exfalso
      rcases h (towerIndex L N (K - (d + 1)) (K - k) c.1.site) c.1.dir with h' | h'
      · exact h' (hpair _ h1)
      · exact h' (hpair _ h2)
    · rw [towerConstraint_gaussianStepMatrix_apply_eq_zero b U (by omega) c y' (Or.inl h2),
        mul_zero]
  · rw [towerConstraint_gaussianStepMatrix_apply_eq_zero b U (by omega) c y (Or.inl h1),
      zero_mul, zero_mul]

end TowerSliceForm

end LatticeGauge

namespace LatticeGauge

open scoped Matrix.Norms.L2Operator

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

open Matrix in
/-- **The range of the column of the saddle matrix in the chart of the blocks**: at every
background `U`, for a cyclic `τ`, the axial slices of `o`, `k ≤ K` and a ring isomorphism
`e : ℤ/(L^k L^{K-k} N) ≅ ℤ/(L^K N)`, let `Ξ = E Σ Eᴴ` be the saddle matrix
`Σ = [[A + Sᵀ S, Qᵀ], [-Q, 0]]` (Hessian matrix at zero multipliers, composed slice, composed
constraint) in the coordinates of the entries, and `x` the chart of the blocks (fine links
`(e (L^k z + r), μ)` and multipliers `(z, μ)` over the sites `z` of the level `K - k`). If the
entry of `Ξ` between `x (u, i)` and `x (0, j)` is not `0`, every coordinate of `u` is `0`, `1` or
`-1` (`towerIndex_piBlockEquiv_symm`, `towerHessianMatrix_apply_eq_zero`,
`transpose_towerSlice_mul_self_apply_eq_zero`, `towerConstraint_gaussianStepMatrix_apply_eq_zero`;
`E` is diagonal in the links). -/
theorem eq_zero_or_eq_one_or_eq_neg_one_of_fromBlocks_blockChart_ne_zero
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) (o : List ι)
    {k : ℕ} (hk : k ≤ K) {P : Type*} (π : P → n × n) :
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b U) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b U)
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ U k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
    ∀ x, x = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × P) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, π α.2.2) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, π α.2.2)) α.2.1) →
    ∀ (u : ι → ZMod (towerSize L N (K - k))) (i j : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) × P),
      (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ)
        (x (u, i)) (x (0, j)) ≠ 0 →
      ∀ a, u a = 0 ∨ u a = 1 ∨ u a = -1 := by
  intro Q hQ S hS R hR E₀ hE₀ E₁ hE₁ e x hx u i j hne a
  by_contra hca
  apply hne
  have hE : ∀ (α : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
        LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0) ⊕ levelCoordIndex ι κ L N (K - k)),
      Sum.map Prod.fst Prod.fst y ≠ Sum.map Prod.fst Prod.fst α →
        Matrix.fromBlocks E₀ 0 0 E₁ α y = 0 := by
    intro α y hy
    rcases α with α | α <;> rcases y with y | y
    · rw [Matrix.fromBlocks_apply₁₁, hE₀, Matrix.of_apply, ite_eq_right]
      exact fun h ↦ hy (by simp [h])
    · rfl
    · rfl
    · rw [Matrix.fromBlocks_apply₂₂, hE₁, Matrix.of_apply, ite_eq_right]
      exact fun h ↦ hy (by simp [h])
  have hconj : ∀ α β, (∀ y y', Sum.map Prod.fst Prod.fst y = Sum.map Prod.fst Prod.fst α →
      Sum.map Prod.fst Prod.fst y' = Sum.map Prod.fst Prod.fst β → R y y' = 0) →
      (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) α β = 0 := by
    intro α β hR'
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y' _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Matrix.map_apply]
    by_cases h1 : Sum.map Prod.fst Prod.fst y = Sum.map Prod.fst Prod.fst α
    · by_cases h2 : Sum.map Prod.fst Prod.fst y' = Sum.map Prod.fst Prod.fst β
      · rw [hR' y y' h1 h2, map_zero, mul_zero, zero_mul]
      · rw [hE β y' h2, star_zero, mul_zero]
    · rw [hE α y h1, zero_mul, zero_mul]
  have hδ : ∀ μ : ι, (Pi.single μ (1 : ZMod (towerSize L N (K - k))) : ι → _) a = 0 ∨
      (Pi.single μ (1 : ZMod (towerSize L N (K - k))) : ι → _) a = 1 := by
    intro μ
    by_cases h : a = μ
    · subst h
      right
      simp
    · left
      simp [h]
  have hcoord : ∀ s δ₁ δ₂ : ι → ZMod (towerSize L N (K - k)),
      (δ₁ a = 0 ∨ δ₁ a = 1) → (δ₂ a = 0 ∨ δ₂ a = 1) → u = s + δ₁ →
        (0 : ι → ZMod (towerSize L N (K - k))) = s + δ₂ → False := by
    intro s δ₁ δ₂ h1 h2 hu h0
    have e1 := congrFun hu a
    have e0 := congrFun h0 a
    simp only [Pi.add_apply, Pi.zero_apply] at e1 e0
    have hua : u a = δ₁ a - δ₂ a := by linear_combination e1 - e0
    apply hca
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [hua, h1, h2] <;> simp
  have hpair : ∀ (s v : ι → ZMod (towerSize L N (K - k))) (μ : ι),
      v ∈ ({s, s + Pi.single μ 1} : Finset (ι → ZMod (towerSize L N (K - k)))) →
        ∃ δ : ι → ZMod (towerSize L N (K - k)), (δ a = 0 ∨ δ a = 1) ∧ v = s + δ := by
    intro s v μ hv
    rcases Finset.mem_insert.1 hv with h | h
    · exact ⟨0, Or.inl rfl, by rw [h, add_zero]⟩
    · exact ⟨Pi.single μ 1, hδ μ, Finset.mem_singleton.1 h⟩
  have hplaq : ∀ (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      l ∈ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ⟨p.site, p.dir2⟩, ⟨p.site + Pi.single p.dir1 1, p.dir2⟩,
        ⟨p.site + Pi.single p.dir2 1, p.dir1⟩] →
      ∃ δ : ι → ZMod (towerSize L N (K - k)), (δ a = 0 ∨ δ a = 1) ∧
        towerIndex L N K (K - k) l.site = towerIndex L N K (K - k) p.site + δ := by
    intro p l hl
    have hs : ∀ μ : ι, ∃ δ : ι → ZMod (towerSize L N (K - k)), (δ a = 0 ∨ δ a = 1) ∧
        towerIndex L N K (K - k) (p.site + Pi.single μ 1) =
          towerIndex L N K (K - k) p.site + δ := by
      intro μ
      rcases towerIndex_add_single_eq_or (L := L) (N := N) (by omega : K - k ≤ K) p.site μ
        with h | h
      · exact ⟨0, Or.inl rfl, by rw [h, add_zero]⟩
      · exact ⟨Pi.single μ 1, hδ μ, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨0, Or.inl rfl, (add_zero _).symm⟩
    · exact ⟨0, Or.inl rfl, (add_zero _).symm⟩
    · exact hs p.dir1
    · exact hs p.dir2
  have hsite : ∀ (z : ι → ZMod (towerSize L N (K - k))) (r : ι → ZMod (L ^ k)),
      towerIndex L N (K - 0) (K - k)
        (fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm (z, r) a)) = z :=
    fun z r ↦ towerIndex_piBlockEquiv_symm hk e z r
  subst hx
  rcases i with ⟨f | μ, p⟩ <;> rcases j with ⟨f' | μ', p'⟩
  · refine hconj _ _ fun y y' hy hy' ↦ ?_
    rcases y with y | y <;> rcases y' with y' | y' <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.inl.injEq,
        reduceCtorEq] at hy hy'
    rw [hR, Matrix.fromBlocks_apply₁₁, Matrix.add_apply]
    have hu : towerIndex L N (K - 0) (K - k) y.1.site = u := by rw [hy]; exact hsite u f.1
    have h0 : towerIndex L N (K - 0) (K - k) y'.1.site = 0 := by rw [hy']; exact hsite 0 f'.1
    have hu' : towerIndex L N K (K - k) y.1.site = u := hu
    have h0' : towerIndex L N K (K - k) y'.1.site = 0 := h0
    have hH : ∀ q ∈ (Finset.univ : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι)),
        y.1 ∉ [(⟨q.site, q.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), ⟨q.site, q.dir2⟩,
          ⟨q.site + Pi.single q.dir1 1, q.dir2⟩, ⟨q.site + Pi.single q.dir2 1, q.dir1⟩] ∨
        y'.1 ∉ [(⟨q.site, q.dir1⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), ⟨q.site, q.dir2⟩,
          ⟨q.site + Pi.single q.dir1 1, q.dir2⟩, ⟨q.site + Pi.single q.dir2 1, q.dir1⟩] := by
      intro q _
      by_contra hb
      rw [not_or, not_not, not_not] at hb
      obtain ⟨δ₁, hδ₁, e₁⟩ := hplaq q y.1 hb.1
      obtain ⟨δ₂, hδ₂, e₂⟩ := hplaq q y'.1 hb.2
      exact hcoord _ δ₁ δ₂ hδ₁ hδ₂ (hu' ▸ e₁) (h0' ▸ e₂)
    have hSl : ∀ (s₀ : ι → ZMod (towerSize L N (K - k))) (ν : ι),
        towerIndex L N (K - 0) (K - k) y.1.site ∉
            ({s₀, s₀ + Pi.single ν 1} : Finset (ι → ZMod (towerSize L N (K - k)))) ∨
          towerIndex L N (K - 0) (K - k) y'.1.site ∉
            ({s₀, s₀ + Pi.single ν 1} : Finset (ι → ZMod (towerSize L N (K - k)))) := by
      intro s₀ ν
      by_contra hb
      rw [not_or, not_not, not_not] at hb
      obtain ⟨δ₁, hδ₁, e₁⟩ := hpair s₀ _ ν hb.1
      obtain ⟨δ₂, hδ₂, e₂⟩ := hpair s₀ _ ν hb.2
      exact hcoord s₀ δ₁ δ₂ hδ₁ hδ₂ (hu ▸ e₁) (h0 ▸ e₂)
    rw [towerHessianMatrix_apply_eq_zero b τ hτ Finset.univ U k y y' hH, hS,
      transpose_towerSlice_mul_self_apply_eq_zero b U o hk y y' hSl, add_zero]
  · refine hconj _ _ fun y y' hy hy' ↦ ?_
    rcases y with y | y <;> rcases y' with y' | y' <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq] at hy hy'
    rw [hR, Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply, hQ]
    have hu : towerIndex L N (K - 0) (K - k) y.1.site = u := by rw [hy]; exact hsite u f.1
    refine towerConstraint_gaussianStepMatrix_apply_eq_zero b U hk y' y (Or.inl fun hm ↦ ?_)
    rw [hu, hy'] at hm
    obtain ⟨δ, hδ', e'⟩ := hpair _ _ μ' hm
    exact hcoord 0 δ 0 hδ' (Or.inl rfl) e' (add_zero _).symm
  · refine hconj _ _ fun y y' hy hy' ↦ ?_
    rcases y with y | y <;> rcases y' with y' | y' <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq] at hy hy'
    rw [hR, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, hQ]
    have h0 : towerIndex L N (K - 0) (K - k) y'.1.site = 0 := by rw [hy']; exact hsite 0 f'.1
    rw [towerConstraint_gaussianStepMatrix_apply_eq_zero b U hk y y' (Or.inl fun hm ↦ ?_),
      neg_zero]
    rw [h0, hy] at hm
    obtain ⟨δ, hδ', e'⟩ := hpair _ _ μ hm
    exact hcoord u 0 δ (Or.inl rfl) hδ' (add_zero _).symm e'
  · refine hconj _ _ fun y y' hy hy' ↦ ?_
    rcases y with y | y <;> rcases y' with y' | y' <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inr,
        Sum.inr.injEq, reduceCtorEq] at hy hy'
    rw [hR, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]

open Matrix in
/-- **The centred column of a charge sector block is carried by the unit box**: at every
background `U`, for the sector block `M` of the charge `q₀ = d p₀.1 - d p₀.2` in the chart of the
blocks (the entries of `Ξ = E Σ Eᴴ` at the indices `x α`, `x β`, multiplied by the unit phases
of `-(q₀ s θ).flip` at `L^k` times the lifted sites, as in
`det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize_valMinAbs`), the column
unwrapped at the centred representatives `v_a = (u a).valMinAbs` vanishes at every `v` with a
coordinate `|v a| > 1`. This is the hypothesis of `MagneticKernel.torusFold_eq_apply_valMinAbs`
at `R = 1`: on the torus of side `N' = L^{K-k} N ≥ 3` the fold of the centred column is its value
at the centred representative (`eq_zero_or_eq_one_or_eq_neg_one_of_fromBlocks_blockChart_ne_zero`;
the phases do not move the support). -/
theorem abs_le_one_of_mapDomain_valMinAbs_blockChart_ne_zero
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) (o : List ι)
    {k : ℕ} (hk : k ≤ K) (d : n → ℝ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (s : ℝ) (p₀ : n × n) :
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b U) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b U)
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ U k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ e : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
    ∀ ρ, ρ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
        (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N K (K - k) 0)) g.1) →
    ∀ x, x = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
      Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
          (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
            (α.1, f.1) a), f.2⟩, α.2.2.1) :
            LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
              LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)))
        (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ M, M = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
        (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ α.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
        (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ)
          (x α) (x β) *
        MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ β.2)
          (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) →
    ∀ v : ι → ℤ,
      (Finsupp.mapDomain (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
          (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ M (u, i) (0, j))) v ≠ 0 →
      ∀ a, |v a| ≤ 1 := by
  intro Q hQ S hS R hR E₀ hE₀ E₁ hE₁ e ρ _ x hx M hM v hv a
  classical
  have hval : ∀ y : ZMod (towerSize L N (K - k)), y = 0 ∨ y = 1 ∨ y = -1 →
      |y.valMinAbs| ≤ 1 := by
    have h1 : (1 : ZMod (towerSize L N (K - k))).valMinAbs.natAbs ≤ 1 := by
      rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one_eq_one_mod]
      exact (min_le_left _ _).trans (Nat.mod_le 1 _)
    rintro y (rfl | rfl | rfl)
    · simp [ZMod.valMinAbs_zero]
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    · rw [Int.abs_eq_natAbs, ZMod.natAbs_valMinAbs_neg]
      exact_mod_cast h1
  have hv' : v ∈ (Finsupp.mapDomain
      (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
      (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ M (u, i) (0, j))).support :=
    Finsupp.mem_support_iff.2 hv
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hv')
  rw [Finsupp.mem_support_iff, Finsupp.coe_equivFunOnFinite_symm] at hu
  have hij : ∃ i j, M (u, i) (0, j) ≠ 0 := by
    by_contra hc
    simp only [ne_eq, not_exists, not_not] at hc
    exact hu (Matrix.ext fun i j ↦ by simp [hc i j])
  obtain ⟨i, j, hij⟩ := hij
  have hΞ : (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
      (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) (x (u, i)) (x (0, j)) ≠ 0 := by
    intro h0
    apply hij
    rw [hM, Matrix.of_apply, h0, mul_zero, zero_mul]
  exact hval _ (eq_zero_or_eq_one_or_eq_neg_one_of_fromBlocks_blockChart_ne_zero b hτ U o hk
    Subtype.val Q hQ S hS R hR E₀ hE₀ E₁ hE₁ e x hx u i j hΞ a)

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.stepAverageDeriv_single_apply_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepAverageDeriv_single_apply_eq_zero

/-- info:
'LatticeGauge.exists_levelCast_single' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_levelCast_single

/-- info:
'LatticeGauge.gaussianStepMatrix_apply_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.gaussianStepMatrix_apply_eq_zero

/-- info:
'LatticeGauge.towerConstraint_gaussianStepMatrix_apply_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerConstraint_gaussianStepMatrix_apply_eq_zero

/-- info:
'LatticeGauge.towerIndex_piBlockEquiv_symm' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerIndex_piBlockEquiv_symm

/-- info:
'LatticeGauge.towerHessianMatrix_apply_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerHessianMatrix_apply_eq_zero

/-- info:
'LatticeGauge.transpose_towerSlice_mul_self_apply_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.transpose_towerSlice_mul_self_apply_eq_zero

/-- info:
'LatticeGauge.eq_zero_or_eq_one_or_eq_neg_one_of_fromBlocks_blockChart_ne_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eq_zero_or_eq_one_or_eq_neg_one_of_fromBlocks_blockChart_ne_zero

/-- info:
'LatticeGauge.abs_le_one_of_mapDomain_valMinAbs_blockChart_ne_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.abs_le_one_of_mapDomain_valMinAbs_blockChart_ne_zero

/-- info:
'LatticeGauge.backgroundHessian_congr_of_plaquetteLinks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.backgroundHessian_congr_of_plaquetteLinks

/-- info:
'LatticeGauge.towerHessianMatrix_apply_congr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerHessianMatrix_apply_congr
