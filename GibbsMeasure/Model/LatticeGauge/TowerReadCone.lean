/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistCubeGauge
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowChain

/-!
# The moves of the levels on the cone of a row, in a gauge of the cone

Said first: the carrier's averaged fields `levelFieldN` over the block average (0.4) of
T. Bałaban, CMP 109 (1987), with its contour family (a READING of the averages `Ū^n` of CMP 98
(1985), 17, and of `Ũ′ⁿ` of CMP 99b (1985), p. 406), on HERMITIAN fields; no printed counterpart
as a statement.

The cone of a link `c` of level `j` is the family of links of the levels `m ≥ j` both of whose
end points have their sites of level `j` at the ends of `c` (the two blocks of `c`); it is closed
under the reading of the block average (`towerIndex_mem_of_mem_blockAverageReadLinks`). If a
gauge `u` takes `U` to `V` on the fine links of the cone, and the perturbation `Y` is `Ad(u⁻¹) Y''`
there, then on every link of the cone the move `‖Ū^m(exp (i Y) U) - Ū^m(U)‖` is the move
`‖Ū^m(exp (i Y'') V) - Ū^m(V)‖` (`norm_levelFieldN_sub_eq_of_eqOn`,
`gaugeTransform_twistField_apply_eq_of_eq`): the gauge covariance of the averages and of the twist,
the invariance of the norm under unitary multiplication, and the locality of the averages.

* `norm_levelFieldN_twistField_sub_eq_of_cone`
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable {L N K : ℕ} [NeZero L] [NeZero N]

/-- Said first: the carrier's averaged fields (a READING of `Ū^n` and `Ũ′ⁿ`), Hermitian fields;
the gauge and the two fields are asked on the fine links of the cone of `c` only.

**The moves of the levels on the cone of a row are read in a gauge of the cone**: let `c` be a
link of level `j`, `u` a gauge with `u · U = V` on every fine link both of whose end points have
their sites of level `j` at the ends of `c`, and `Y = Ad(u⁻¹) Y''` on those links. Then for every
level `m ∈ [j, K]` and every link `b` of level `m` of the cone of `c`,
`‖Ū^m(exp (i Y) U)(b) - Ū^m(U)(b)‖ = ‖Ū^m(exp (i Y'') V)(b) - Ū^m(V)(b)‖`. -/
theorem norm_levelFieldN_twistField_sub_eq_of_cone {j : ℕ}
    (c : LatticeLink (ι → ZMod (towerSize L N j)) ι)
    (u : (ι → ZMod (towerSize L N K)) → unitary A)
    {U V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      towerIndex L N K j l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N K j (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l = V l)
    (Y Y'' : FineField ι A L N K)
    (hY : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      towerIndex L N K j l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N K j (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      Y l = frameConjInv u Y'' l)
    {m : ℕ} (hjm : j ≤ m) (hmK : m ≤ K) (b : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (hb1 : towerIndex L N m j b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _))
    (hb2 : towerIndex L N m j (b.site + Pi.single b.dir 1) ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset _)) :
    ‖((levelFieldN A L N K (twistField U Y) m b : unitary A) : A) -
        levelFieldN A L N K U m b‖ =
      ‖((levelFieldN A L N K (twistField V Y'') m b : unitary A) : A) -
        levelFieldN A L N K V m b‖ :=
  norm_levelFieldN_sub_eq_of_eqOn (S := fun ℓ ↦ {c'' | j ≤ ℓ ∧
      towerIndex L N ℓ j c''.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
      towerIndex L N ℓ j (c''.site + Pi.single c''.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _)})
    (fun _ _ _ hc'' _ hl ↦ ⟨Nat.le_succ_of_le hc''.1,
      towerIndex_mem_of_mem_blockAverageReadLinks hc''.1 c hc''.2.1 hc''.2.2 hl⟩)
    u (fun l hl ↦ h l hl.2.1 hl.2.2)
    (fun l hl ↦ gaugeTransform_twistField_apply_eq_of_eq u l (h l hl.2.1 hl.2.2)
      (hY l hl.2.1 hl.2.2))
    hmK b ⟨hjm, hb1, hb2⟩

end LatticeGauge
