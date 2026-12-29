/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningLocality
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBondRows

/-!
# The rows of the straightened average read only the double block of their bond

T. Bałaban, CMP 98 (1985), 17, p. 24 after (43), p. 31 after (91), p. 34: the `k`-th order average
on `c` and its composed form (89)–(91) involve only the bonds in `B^k(c₋) ∪ B^k(c₊)`; CMP 109
(1987), 249, (0.3), (0.11)–(0.12), for the average through the averaged contour variables. Here for
the rows of the linear average on the bonds of the levels (one link: `StraighteningLocality`).

* `levelBond_fderiv_straightenedIterate_block_eq_zero_of_not_mem`: the blocks of the rows vanish
  off the links with both end points in the double block (the print's statement);
* `levelBond_fderiv_straightenedIterate_block_eq_zero_of_lt_dist`: the field `read` of
  `IsLevelBondRows` for these rows, at the radius `d + 1`.
* `levelBond_mulVec_apply_eq_fderiv_straightenedIterate`: the rows act on a vector by the
  derivative on the form of its coordinates (`sum_mul_repr_apply_single_mul`).
-/

@[expose] public section

open Finset

namespace LatticeGauge.Multiscale

open scoped Matrix.Norms.L2Operator

open LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {κ : Type*}

/-- **The rows of the straightened average on the bonds of the levels read only the double block
of their bond** (the locality of CMP 98, p. 24 after (43), p. 31 after (91), at the average of
CMP 109, (0.11)–(0.12), for the linear rows): the row of `Q`
at `c = (j, y, μ)` is `s c` times the `b`-coordinates of the derivative at `0` of
`a ↦ 𝒬_j(U; a)(c')`, `c'` the link of level `K - j` at the block of `y`; its block at a fine link
`x` is `0` unless both end points of `x` lie in the blocks of the end points of `c'`. -/
theorem levelBond_fderiv_straightenedIterate_block_eq_zero_of_not_mem {L N K k : ℕ} [NeZero L]
    [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (b : Module.Basis κ ℂ (tracelessSubmodule n))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (s : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun
      (r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ s r.1 * b.repr (fderiv ℂ (fun a ↦
        straightenedIterate L N (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (r.1.1.1.1 : ℕ))) U) a
            ⟨towerIndex L N K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
        (Pi.single (castLink (towerSize L N K)
          (towerSize L N (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ))))) ⟨p.1.1, p.1.2⟩)
            (b p.2))) r.2)
    (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
    (x : (ι → ZMod (towerSize L N K)) × ι)
    (hx : ¬ ((towerIndex L N K (K - (c.1.1.1 : ℕ)) x.1 =
          towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 ∨
        towerIndex L N K (K - (c.1.1.1 : ℕ)) x.1 =
          towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 + Pi.single c.1.2 1) ∧
      (towerIndex L N K (K - (c.1.1.1 : ℕ)) (x.1 + Pi.single x.2 1) =
          towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 ∨
        towerIndex L N K (K - (c.1.1.1 : ℕ)) (x.1 + Pi.single x.2 1) =
          towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 + Pi.single c.1.2 1))) :
    (Matrix.of fun i h : κ ↦ Q (c, i) (x, h)) = 0 := by
  subst hQ
  ext i h
  have hv : ∀ l ∈ determiningLinks L N (K - (c.1.1.1 : ℕ)) (K - (K - (c.1.1.1 : ℕ)))
      (⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩ :
        LatticeLink (ι → ZMod (towerSize L N (K - (c.1.1.1 : ℕ)))) ι),
      (Pi.single (castLink (towerSize L N K)
        (towerSize L N (K - (c.1.1.1 : ℕ) + (K - (K - (c.1.1.1 : ℕ))))) ⟨x.1, x.2⟩) (b h) :
          Form ι n (ι → ZMod (towerSize L N (K - (c.1.1.1 : ℕ) + (K - (K - (c.1.1.1 : ℕ))))))) l =
        0 := by
    intro l hl
    refine Pi.single_eq_of_ne (fun he ↦ hx ?_) _
    rw [he] at hl
    exact (castLink_mem_determiningLinks_iff (Nat.sub_le K _) _ ⟨x.1, x.2⟩).1 hl
  simp only [Matrix.of_apply, Matrix.zero_apply]
  rw [fderiv_straightenedIterate_apply_eq_zero_of_determiningLinks _ _ _ _ _ _ hv]
  simp

/-- **The field `read` of `IsLevelBondRows` for the rows of the straightened average** at the
radius `d + 1`: the ball form, weaker than the double block of
`levelBond_fderiv_straightenedIterate_block_eq_zero_of_not_mem` (the print's statement). -/
theorem levelBond_fderiv_straightenedIterate_block_eq_zero_of_lt_dist {L N K k : ℕ} [NeZero L]
    [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (b : Module.Basis κ ℂ (tracelessSubmodule n))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (s : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun
      (r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ s r.1 * b.repr (fderiv ℂ (fun a ↦
        straightenedIterate L N (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (r.1.1.1.1 : ℕ))) U) a
            ⟨towerIndex L N K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
        (Pi.single (castLink (towerSize L N K)
          (towerSize L N (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ))))) ⟨p.1.1, p.1.2⟩)
            (b p.2))) r.2) :
    ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (x : (ι → ZMod (towerSize L N K)) × ι),
      ((Fintype.card ι + 1 : ℕ) : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) →
      (Matrix.of fun i i' : κ ↦ Q (c, i) (x, i')) = 0 := by
  intro c x hx
  refine levelBond_fderiv_straightenedIterate_block_eq_zero_of_not_mem b U s Q hQ c x ?_
  rintro ⟨hx1, -⟩
  have hd := dist_le_of_towerIndex_mem_pair (L := L) (N := N) (Nat.sub_le K (c.1.1.1 : ℕ)) hx1
    (Or.inl rfl : towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 =
        towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 ∨
      towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 =
        towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2 + Pi.single c.1.2 1)
  have hpow : L ^ (K - (K - (c.1.1.1 : ℕ))) ≤ L ^ (c.1.1.1 : ℕ) :=
    Nat.pow_le_pow_right (NeZero.pos L) (by omega)
  have h3 : ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) ≤
        ((Fintype.card ι + 1 : ℕ) : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) := by
    exact_mod_cast hd.trans (Nat.mul_le_mul_left _ hpow)
  exact absurd hx (not_lt.2 h3)

/-- **A row of coordinates of a linear map on the single forms acts by the map**: for bases `b`
of `V` and `b'` of `W`, a continuous linear map `T` on `X → V`, a reindexing `e : Y ≃ X` and a
scalar `s`, `∑_{(y, h)} s (b'.repr (T (single (e y) (b h))) i) v (y, h)` is
`s (b'.repr (T w)) i` for the form `w x = ∑_h v (e⁻¹ x, h) b h`. -/
theorem sum_mul_repr_apply_single_mul {X Y κ' V W : Type*} [Fintype Y] [Fintype κ]
    [DecidableEq X] [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
    [NormedSpace ℂ W] (b : Module.Basis κ ℂ V) (b' : Module.Basis κ' ℂ W)
    (T : (X → V) →L[ℂ] W) (e : Y ≃ X) (s : ℂ) (v : Y × κ → ℂ) (i : κ') :
    ∑ p : Y × κ, s * b'.repr (T (Pi.single (e p.1) (b p.2))) i * v p =
      s * b'.repr (T (fun x ↦ ∑ h, v (e.symm x, h) • b h)) i := by
  have hx : (fun x ↦ ∑ h, v (e.symm x, h) • b h) =
      ∑ p : Y × κ, v p • Pi.single (e p.1) (b p.2) := by
    funext x
    rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single (e.symm x)]
    · refine Finset.sum_congr rfl fun h _ ↦ ?_
      dsimp only
      rw [Pi.smul_apply, Equiv.apply_symm_apply, Pi.single_eq_same]
    · intro y _ hy
      refine Finset.sum_eq_zero fun h _ ↦ ?_
      dsimp only
      rw [Pi.smul_apply, Pi.single_eq_of_ne (fun hxy ↦ hy (by rw [hxy, e.symm_apply_apply])),
        smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hx, map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  ring

open scoped _root_.Matrix in
/-- **The rows of the straightened average act by its derivative on one link** (the row-action
form of the rows of `levelBond_fderiv_straightenedIterate_block_eq_zero_of_not_mem`): `(Q v)(c, i)`
is `s c` times the `i`-th `b`-coordinate of the derivative at `0` of `a ↦ 𝒬_j(U; a)(c')` applied to
the form `l ↦ ∑_h v(l, h) b h`, read on the links of level `K`. -/
theorem levelBond_mulVec_apply_eq_fderiv_straightenedIterate [Fintype κ] {L N K k : ℕ}
    [NeZero L] [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (b : Module.Basis κ ℂ (tracelessSubmodule n))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (s : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun
      (r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ s r.1 * b.repr (fderiv ℂ (fun a ↦
        straightenedIterate L N (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (r.1.1.1.1 : ℕ))) U) a
            ⟨towerIndex L N K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
        (Pi.single (castLink (towerSize L N K)
          (towerSize L N (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ))))) ⟨p.1.1, p.1.2⟩)
            (b p.2))) r.2)
    (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
    (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω) (i : κ) :
    (Q *ᵥ v) (c, i) = s c * b.repr (fderiv ℂ (fun a ↦
        straightenedIterate L N (K - (c.1.1.1 : ℕ)) (K - (K - (c.1.1.1 : ℕ)))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (c.1.1.1 : ℕ))) U) a
            ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) 0
        (fun l ↦ ∑ h, v (((castLink
          (towerSize L N (K - (c.1.1.1 : ℕ) + (K - (K - (c.1.1.1 : ℕ))))) (towerSize L N K)
            l).site, l.dir), h) • b h)) i := by
  subst hQ
  have he : towerSize L N K = towerSize L N (K - (c.1.1.1 : ℕ) + (K - (K - (c.1.1.1 : ℕ)))) := by
    rw [Nat.add_sub_cancel' (Nat.sub_le K _)]
  let e : (ι → ZMod (towerSize L N K)) × ι ≃
      LatticeLink (ι → ZMod (towerSize L N (K - (c.1.1.1 : ℕ) + (K - (K - (c.1.1.1 : ℕ)))))) ι :=
    { toFun := fun y ↦ castLink _ _ ⟨y.1, y.2⟩
      invFun := fun l ↦ ((castLink _ (towerSize L N K) l).site, l.dir)
      left_inv := fun y ↦ by
        have h := castLink_castLink he (⟨y.1, y.2⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι)
        exact Prod.ext (congrArg LatticeLink.site h) rfl
      right_inv := fun l ↦ castLink_castLink he.symm l }
  exact sum_mul_repr_apply_single_mul b b _ e (s c) v i

/-- The rows of the straightened average on the `SU(r)` fields of `(ℤ/n)⁴` with the row scale
`L^{4j}` have the field `read` at the radius `5`. Exercises: (i) premise satisfiability only (the
defining equation of `Q` by `rfl`, at every field). -/
example {r L N K k : ℕ} [NeZero L] [NeZero N] {Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))}
    (b : Module.Basis κ ℂ (tracelessSubmodule (Fin r)))
    (U : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4) →
      Matrix.specialUnitaryGroup (Fin r) ℂ)
    (c : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω)
    (x : (Fin 4 → ZMod (towerSize L N K)) × Fin 4)
    (hx : ((Fintype.card (Fin 4) + 1 : ℕ) : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) <
      ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
        (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ)) :
    (Matrix.of fun i i' : κ ↦ (Matrix.of fun
      (q : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω × κ)
      (p : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ↦
        (L : ℂ) ^ (4 * (q.1.1.1.1 : ℕ)) * b.repr (fderiv ℂ (fun a ↦
          straightenedIterate L N (K - (q.1.1.1.1 : ℕ)) (K - (K - (q.1.1.1.1 : ℕ)))
            (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (q.1.1.1.1 : ℕ)))
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin r)) ∘ U)) a
            ⟨towerIndex L N K (K - (q.1.1.1.1 : ℕ)) q.1.1.1.2, q.1.1.2⟩) 0
          (Pi.single (castLink (towerSize L N K)
            (towerSize L N (K - (q.1.1.1.1 : ℕ) + (K - (K - (q.1.1.1.1 : ℕ))))) ⟨p.1.1, p.1.2⟩)
              (b p.2))) q.2) (c, i) (x, i')) = 0 :=
  levelBond_fderiv_straightenedIterate_block_eq_zero_of_lt_dist b
    (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin r)) ∘ U)
    (fun c ↦ (L : ℂ) ^ (4 * (c.1.1.1 : ℕ))) _ rfl c x hx

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.levelBond_fderiv_straightenedIterate_block_eq_zero_of_not_mem' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.levelBond_fderiv_straightenedIterate_block_eq_zero_of_not_mem

/-- info:
'LatticeGauge.Multiscale.levelBond_fderiv_straightenedIterate_block_eq_zero_of_lt_dist' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.levelBond_fderiv_straightenedIterate_block_eq_zero_of_lt_dist

/-- info:
'LatticeGauge.Multiscale.sum_mul_repr_apply_single_mul' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_mul_repr_apply_single_mul

/-- info:
'LatticeGauge.Multiscale.levelBond_mulVec_apply_eq_fderiv_straightenedIterate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.levelBond_mulVec_apply_eq_fderiv_straightenedIterate
