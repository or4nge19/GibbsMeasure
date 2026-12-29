/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusCopies
public import GibbsMeasure.Model.AbelianGauge.AdmissibleReflect
public import GibbsMeasure.Model.AbelianGauge.DiagonalPlusWallOffsets

/-!
# The folds across `ℓ₋` as gauged products of a placed insertion and its copy

The dictionary between the observables of the fold Hölder inequality across `ℓ₋`
(`norm_chamberFunctional_cubicTorus_diagMinus_sq_le`, the operation `C(n) → D'(n/2, n, n)` of
[QED3] `eq:slab-three-untwistings`, QED3.tex 31a47c5 L2133–2141) and the source's copies
`G^{[κ']}` (L2025–2030): each fold `Ψ_l` is the gauge transformation, by `-1` on the levels
`ℓ₋ ≡ 0, 1 (mod 2a)`, of the product of a placed slab insertion and its reflection in the diagonal
mirror `ℓ₋ = 2b + 1 + ε` of `D(a, p, c)`; the observable `Φ` of `C(n)` is the same gauge of the
product of the two placed slab insertions.

* **The seam of the levels `0, 1` of `ℓ₋` on the cylinder** (`diagCoord_planeProj_diagMinus`,
  `diagSeam_planeProj_diagMinus`): `x₀ - x₁ mod 2a` of `π x` is `h(x) mod 2a`, on every torus
  `ℤ³ ⧸ Γ` with `2a ∣ γ₀ - γ₁` containing the cross-section.
* **The seam on a slab** (`diagSeam_eq_one_diagMinus`, `diagSeam_eq_planeSeamGauge_diagMinus`):
  for a slab `[o, H]` read at `t`, `1 ≤ h(t) + o`, `h(t) + H ≤ 2a`, the seam is `1` on the open
  slab; for `2 ≤ h(t) + o`, `h(t) + H = 2a + 1` it is `planeSeamGauge hS (H - 1)` on the closed
  slab.
* **The seam on a placed insertion** (`gaugeAut_apply_diagMinus_of_lt`,
  `coe_gaugeAut_apply_diagMinus_of_last`; `coe_gaugeAut_apply_of_extendByZero`): the gauge fixes an
  insertion of the first kind supported in the open slab, and on the second kind it is the
  diagonal substitution by `planeSeamGauge hS (H - 1)`.
* **The seam as a translation of the background** (`diagSeamGauge_neg_two_eq_neg`,
  `diagCoordSeam_mul_gaugeLinkField_diagSeam`,
  `diagTorusBackground_prime_mul_gaugeLinkField_diagSeam`,
  `cubicDiagBackground_mul_gaugeLinkField_diagSeam`): `R₋ · dg = τ_u^* R₋` for `ℓ₋(u) = -2`
  (`a ≥ 2`), so `τ_{D'} · dg` and the gauged background `R₋ · R₃` of `C(n)` are the translates
  by `u = e₁ - e₀`; hence `Z_τ[g · G] = Z_{τ_u^* τ}[G]` for both
  (`chamberFunctional_diagTorusBackground_prime_gaugeAut_diagSeam`,
  `chamberFunctional_cubicDiagBackground_gaugeAut_diagSeam`).
* **The mirror maps cells to cells** (`mapsTo_realCell_ofIsometry_swap_diagMinus`): the reflection
  in a wall `x₀ - x₁ = k` of the open cells maps `Q_κ` into `Q_{(j - 1 - κ₀, κ₁, κ₂)}`.
* **The copies of a product of cells** (`diagReflectAutAt_prod_quotRead`): the diagonal reflection
  of `∏ ι F_i` is `∏ ι (Θ_g F_i)` (`coe_reflectAut_eq_quotRead_obsReflect`).
* **The fold of a slab as a family of cells** (`obsReflect_update_rev_mem_admissible_diagMinus`,
  `prod_apply_eq_mul_diagMinusFold`): the copies of the cells of the first slab across the wall
  between the slabs are admissible in the mirror cells, and the product over the brick of the
  family (the cells of the first slab, their copies above) is `∏ ι F_κ · ∏ ι (Θ_g F_κ)`
  (`ite_mem_admissible_diagMinusFold`); with the reflection of the product
  (`mul_diagReflectAutAt_eq_prod_diagMinusFold`), `Y · Θ_k Y` of the product `Y` of the cells of
  the first slab is the product over the brick of the folded family.
* **The folds of `D'` as gauged products** (`coe_gaugeAut_mul_diagReflectAutAt_apply_diagMinus`,
  `coe_gaugeAut_diagReflectAutAt_mul_apply_diagMinus`; `coe_diagReflectAutAt_apply_of_readSlab`):
  for `G` placing `f` on the first slab `[0, 2b + ε]` at `[e₁]`, `f` supported in the open slab,
  `g · (G · Θ G)` is the fold `Ψ₀` of `norm_chamberFunctional_cubicTorus_diagMinus_sq_le` at
  `J = γ_{m̂}` (`Θ = diagReflectAutAt (2b + 1 + ε)`); for `G` placing `f` on the second slab
  `[ε, 2b + 2ε]` at `[e₁] + b m`, `g · (Θ G · G)` is `Ψ₁`. The support hypothesis is witnessed by
  `exists_slabLayers_diagMinus` (fermion fields off the walls of the slabs).
* **The observable of `C(n)` as a gauged product**
  (`coe_gaugeAut_mul_apply_cubicTorus_diagMinus`): for `G₀`, `G₁` placing `f₀`, `f₁` on the two
  slabs of the chain on `C(2k)`, `f₀` supported in the open slab, `g · (G₀ · G₁)` is the
  observable `Φ` of `norm_chamberFunctional_cubicTorus_diagMinus_sq_le`.

## References

* [QED3] QED3.tex 31a47c5, §4.3, `prop:slab-fold-holder` (L1950–1988), `eq:slab-cells`
  (L2018–2030), the proof of `thm:slab-chessboard` (L2081–2084), `eq:slab-three-untwistings`
  (L2133–2141).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
  LatticeGauge

namespace AbelianGauge

/-! ### The seam of the levels `0, 1` of `ℓ₋` -/

section MinusSeam

variable {Γ S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ)
  {a : ℕ} (hdvd : ∀ γ ∈ Γ, (2 * a : ℤ) ∣ γ 0 - γ 1)

/-- **The diagonal coordinate read on the cylinder along `ℓ₋` is the height**: `x₀ - x₁ mod 2a`
of `π x` is `h(x) mod 2a`. -/
theorem diagCoord_planeProj_diagMinus (x : PlaneCylinder S) :
    diagCoord 0 1 0 hdvd (planeProj hSΓ x) = ((planeHeight hS x : ℤ) : ZMod (2 * a)) := by
  obtain ⟨y, rfl⟩ : ∃ y, planeCylinderHom S y = x := QuotientAddGroup.mk_surjective x
  rw [planeProj_planeCylinderHom, diagCoord_mk, planeHeight_planeCylinderHom_diagMinus hS,
    sub_zero]

/-- **The gauge `-1` on the levels `ℓ₋ ≡ 0, 1 (mod 2a)` read on the cylinder**: at `π x` it is
`-1` iff `2a ∣ h(x)` or `2a ∣ h(x) - 1` (`diagCoord_planeProj_diagMinus`). -/
theorem diagSeam_planeProj_diagMinus (x : PlaneCylinder S) :
    diagLevelGauge hdvd (fun z ↦ if z = 0 ∨ z = 1 then (-1 : Circle) else 1)
        (planeProj hSΓ x) =
      if (2 * a : ℤ) ∣ planeHeight hS x ∨ (2 * a : ℤ) ∣ planeHeight hS x - 1 then -1 else 1 := by
  have e1 : ((planeHeight hS x : ℤ) : ZMod (2 * a)) = 0 ↔ (2 * a : ℤ) ∣ planeHeight hS x := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  have e2 : ((planeHeight hS x : ℤ) : ZMod (2 * a)) = 1 ↔
      (2 * a : ℤ) ∣ planeHeight hS x - 1 := by
    rw [← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  simp only [diagLevelGauge]
  rw [diagCoord_planeProj_diagMinus hS hSΓ hdvd]
  exact if_congr (or_congr e1 e2) rfl rfl

/-- **Off the levels `0, 1` the seam is trivial on an open slab**: for `1 ≤ h(t) + o`,
`h(t) + H ≤ 2a` and `o < h(x) < H`, the gauge `-1` on `h ≡ 0, 1 (mod 2a)` at `x + t` is `1`. -/
theorem diagSeam_eq_one_diagMinus {o H : ℤ} {t x : PlaneCylinder S}
    (ho : 1 ≤ planeHeight hS t + o) (hH : planeHeight hS t + H ≤ 2 * a)
    (hx0 : o < planeHeight hS x) (hx1 : planeHeight hS x < H) :
    (if (2 * a : ℤ) ∣ planeHeight hS (x + t) ∨ (2 * a : ℤ) ∣ planeHeight hS (x + t) - 1 then
      (-1 : Circle) else 1) = 1 := by
  rw [map_add]
  refine ite_eq_right fun h ↦ ?_
  rcases h with h | h
  · exact absurd (Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) h) (by omega)
  · exact absurd (Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) h) (by omega)

/-- **On a last slab the seam is the seam gauge from `H - 1`**: for `2 ≤ h(t) + o`,
`h(t) + H = 2a + 1` and `o ≤ h(x) ≤ H`, the gauge `-1` on `h ≡ 0, 1 (mod 2a)` at `x + t` is
`planeSeamGauge hS (H - 1) x` (the levels `2a`, `2a + 1` are the relative heights `H - 1`, `H`). -/
theorem diagSeam_eq_planeSeamGauge_diagMinus {o H : ℤ} {t x : PlaneCylinder S}
    (ho : 2 ≤ planeHeight hS t + o) (hH : planeHeight hS t + H = 2 * a + 1)
    (hx0 : o ≤ planeHeight hS x) (hx1 : planeHeight hS x ≤ H) :
    (if (2 * a : ℤ) ∣ planeHeight hS (x + t) ∨ (2 * a : ℤ) ∣ planeHeight hS (x + t) - 1 then
      (-1 : Circle) else 1) = planeSeamGauge hS (H - 1) x := by
  rw [map_add]
  unfold planeSeamGauge
  have e0 : (2 * a : ℤ) ∣ planeHeight hS x + planeHeight hS t ↔ planeHeight hS x = H - 1 := by
    constructor
    · intro h
      have h' : (2 * a : ℤ) ∣ planeHeight hS x + planeHeight hS t - 2 * a := dvd_sub h dvd_rfl
      have := Int.eq_zero_of_abs_lt_dvd h' (abs_lt.2 ⟨by omega, by omega⟩)
      omega
    · intro h
      exact ⟨1, by omega⟩
  have e1 : (2 * a : ℤ) ∣ planeHeight hS x + planeHeight hS t - 1 ↔ planeHeight hS x = H := by
    constructor
    · intro h
      have h' : (2 * a : ℤ) ∣ planeHeight hS x + planeHeight hS t - 1 - 2 * a :=
        dvd_sub h dvd_rfl
      have := Int.eq_zero_of_abs_lt_dvd h' (abs_lt.2 ⟨by omega, by omega⟩)
      omega
    · intro h
      exact ⟨1, by omega⟩
  refine if_congr ?_ rfl rfl
  rw [e0, e1]
  omega

end MinusSeam

/-! ### The seam on the placed slab insertions along `ℓ₋` -/

section MinusSeamPlaced

variable {Γ S : AddSubgroup (Fin 3 → ℤ)} [Fintype ((Fin 3 → ℤ) ⧸ Γ)]
  (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ) {a : ℕ}
  (hdvd : ∀ γ ∈ Γ, (2 * a : ℤ) ∣ γ 0 - γ 1) [DecidableEq (PlaneCylinder S)] {Sp : Type*}
  [Fintype Sp] [DecidableEq Sp] [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × Sp)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × Sp)] {r : ℝ}

omit [DecidableEq (PlaneCylinder S)] [DecidableEq Sp] in
/-- **The seam fixes an insertion placed off its levels**: if `G c` is `Y` of the block `[o, H]`
placed at `t` (injectively), `Y` supported in the open slab, `1 ≤ h(t) + o` and `h(t) + H ≤ 2a`,
then `(g · G) c = G c`, `g = -1` on `ℓ₋ ≡ 0, 1 (mod 2a)` (`coe_gaugeAut_apply_of_extendByZero`,
`map_pairMap_diagonal_eq_self_of_mem_supportAlg`). -/
theorem gaugeAut_apply_diagMinus_of_lt {o H : ℤ}
    [Finite (chainBlockSite (planeHeight hS) diagMinusNormal Sp o H)] {t : PlaneCylinder S}
    (ho : 1 ≤ planeHeight hS t + o) (hH : planeHeight hS t + H ≤ 2 * a)
    (ht : Set.InjOn (chamberProj (planeProj hSΓ) t)
      (stdChamberBlock (planeHeight hS) diagMinusNormal o H))
    {Y : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal Sp o H ×ₗ Fin 2 → ℂ)}
    (hY : Y ∈ supportAlg ℂ {y : chainBlockSite (planeHeight hS) diagMinusNormal Sp o H |
      o < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < H})
    {G : ConfigEven Sp (QuotientAddGroup.mk' Γ) r}
    {c : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1}
    (hG : (G c : ExteriorAlgebra ℂ _) = ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
      (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp o H ↦
        (chamberProj (planeProj hSΓ) t y.1.1, y.1.2))) Y) :
    gaugeAut Sp (QuotientAddGroup.mk' Γ) r
        (diagLevelGauge hdvd fun z ↦ if z = 0 ∨ z = 1 then (-1 : Circle) else 1) G c = G c := by
  let _ : Fintype (chainBlockSite (planeHeight hS) diagMinusNormal Sp o H) := Fintype.ofFinite _
  refine Subtype.ext ?_
  rw [coe_gaugeAut_apply_of_extendByZero (injective_chamberProj_of_injOn (s := Sp) _ _ ht) _ hG,
    hG]
  refine congrArg _ ((congrArg (fun φ ↦ ExteriorAlgebra.map φ Y)
    (diagSubst_eq_pairMap_of_mul_self (fun y ↦ ?_))).trans
      (map_pairMap_diagonal_eq_self_of_mem_supportAlg (A := {y : chainBlockSite (planeHeight hS)
        diagMinusNormal Sp o H | o < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < H})
        (fun y hy ↦ ?_) hY))
  · simp only [diagLevelGauge]
    split_ifs <;> simp
  · obtain ⟨hy0, hy1⟩ := hy
    have e : diagLevelGauge hdvd (fun z ↦ if z = 0 ∨ z = 1 then (-1 : Circle) else 1)
        (planeProj hSΓ (y.1.1.1 + t)) = 1 :=
      (diagSeam_planeProj_diagMinus hS hSΓ hdvd _).trans
        (diagSeam_eq_one_diagMinus hS ho hH hy0 hy1)
    exact (congrArg (fun w : Circle ↦ ((w⁻¹ : Circle) : ℂ)) e).trans (by simp)

/-- **On a last slab the seam is the seam gauge from `H - 1`**: if `G c` is `Y` of the block
`[o, H]` placed at `t` (injectively), `2 ≤ h(t) + o` and `h(t) + H = 2a + 1`, then `(g · G) c`
is `Y` with its fields multiplied by `planeSeamGauge hS (H - 1)`, placed at `t`
(`coe_gaugeAut_apply_of_extendByZero`, `diagSeam_eq_planeSeamGauge_diagMinus`). -/
theorem coe_gaugeAut_apply_diagMinus_of_last {o H : ℤ}
    [Fintype (chainBlockSite (planeHeight hS) diagMinusNormal Sp o H)] {t : PlaneCylinder S}
    (ho : 2 ≤ planeHeight hS t + o) (hH : planeHeight hS t + H = 2 * a + 1)
    (ht : Set.InjOn (chamberProj (planeProj hSΓ) t)
      (stdChamberBlock (planeHeight hS) diagMinusNormal o H))
    {Y : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal Sp o H ×ₗ Fin 2 → ℂ)}
    {G : ConfigEven Sp (QuotientAddGroup.mk' Γ) r}
    {c : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1}
    (hG : (G c : ExteriorAlgebra ℂ _) = ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
      (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp o H ↦
        (chamberProj (planeProj hSΓ) t y.1.1, y.1.2))) Y) :
    (gaugeAut Sp (QuotientAddGroup.mk' Γ) r
        (diagLevelGauge hdvd fun z ↦ if z = 0 ∨ z = 1 then (-1 : Circle) else 1) G c :
          ExteriorAlgebra ℂ _) =
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp o H ↦
          (chamberProj (planeProj hSΓ) t y.1.1, y.1.2)))
        (ExteriorAlgebra.map (pairMap
          (diagonal fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp o H ↦
            (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ))
          (diagonal fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp o H ↦
            (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ))) Y) := by
  rw [coe_gaugeAut_apply_of_extendByZero (injective_chamberProj_of_injOn (s := Sp) _ _ ht) _ hG]
  refine congrArg _ (congrArg (fun φ ↦ ExteriorAlgebra.map φ Y)
    ((diagSubst_eq_pairMap_of_mul_self (fun y ↦ ?_)).trans ?_))
  · simp only [diagLevelGauge]
    split_ifs <;> simp
  · have e (y : chainBlockSite (planeHeight hS) diagMinusNormal Sp o H) :
        (((diagLevelGauge hdvd (fun z ↦ if z = 0 ∨ z = 1 then (-1 : Circle) else 1)
          (planeProj hSΓ (y.1.1.1 + t)))⁻¹ : Circle) : ℂ) =
            (planeSeamGauge hS (H - 1) y.1.1.1 : ℂ) := by
      have hk : 2 * o < 2 * planeHeight hS y.1.1.1 + leadSign (y.1.1.2⁻¹ • diagMinusNormal) ∧
          2 * planeHeight hS y.1.1.1 + leadSign (y.1.1.2⁻¹ • diagMinusNormal) < 2 * H := y.2
      have hy : o ≤ planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 ≤ H := by
        rcases leadSign_inv_smul_eq_one_or diagMinusNormal_dvd_two y.1.1.2 with h | h <;> omega
      rw [diagSeam_planeProj_diagMinus hS hSΓ hdvd,
        diagSeam_eq_planeSeamGauge_diagMinus hS ho hH hy.1 hy.2]
      rcases planeSeamGauge_eq_one_or hS (H - 1) y.1.1.1 with h | h <;> rw [h] <;> simp
    congr 1 <;> congr 1 <;> first | exact Subsingleton.elim _ _ | exact funext e

end MinusSeamPlaced

/-! ### The seam of the levels `0, 1` of `ℓ₋` as a translation of the background -/

section MinusSeamBackground

/-- **The level gauge of the levels `2, …, 2m - 1` is minus the seam of the levels `0, 1`**: on
`ℤ/2m`, `m ≥ 2`, `2m ≤ k + val(-2)` iff `k ∉ {0, 1}`. -/
theorem diagSeamGauge_neg_two_eq_neg {m : ℕ} (hm : 2 ≤ m) (z : ZMod (2 * m)) :
    (if 2 * m ≤ z.val + ((-2 : ℤ) : ZMod (2 * m)).val then (-1 : Circle) else 1) =
      -(if z = 0 ∨ z = 1 then (-1 : Circle) else 1) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have : Fact (1 < 2 * m) := ⟨by omega⟩
  have hv : ((-2 : ℤ) : ZMod (2 * m)).val = 2 * m - 2 := by
    have h := ZMod.val_intCast (n := 2 * m) (-2)
    have h2 : (-2 : ℤ) % ((2 * m : ℕ) : ℤ) = ((2 * m : ℕ) : ℤ) - 2 := by
      rw [show (-2 : ℤ) = (((2 * m : ℕ) : ℤ) - 2) + ((2 * m : ℕ) : ℤ) * (-1) by ring,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have hk : z = 0 ∨ z = 1 ↔ z.val < 2 := by
    constructor
    · rintro (rfl | rfl)
      · simp
      · rw [ZMod.val_one]; omega
    · intro h
      have h' : z = ((z.val : ℕ) : ZMod (2 * m)) := (ZMod.natCast_zmod_val z).symm
      rcases (by omega : z.val = 0 ∨ z.val = 1) with h0 | h1
      · exact Or.inl (by rw [h', h0, Nat.cast_zero])
      · exact Or.inr (by rw [h', h1, Nat.cast_one])
  rw [hv]
  by_cases h : z.val < 2
  · rw [ite_eq_right (by omega), ite_eq_left (hk.2 h), neg_neg]
  · rw [ite_eq_left (by omega), ite_eq_right (fun h' ↦ h (hk.1 h'))]

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ : Fin (n + 1)} {m : ℕ}

/-- **The seam of the levels `0, 1` of `x_τ - x_σ` moves the diagonal seam by a translation `u`
with `u_τ - u_σ = -2`**: `R · dg = τ_u^* R`, `g = -1` on `x_τ - x_σ ≡ 0, 1 (mod 2m)`, `m ≥ 2`
(`pullbackLinkField_translate_diagCoordSeam_eq`, whose gauge is `-g`; a global sign drops out of
`dg`). -/
theorem diagCoordSeam_mul_gaugeLinkField_diagSeam (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
    (hτσ : τ ≠ σ) (hm : 2 ≤ m) {u : Fin (n + 1) → ℤ} (hu : u τ - u σ = -2) :
    diagCoordSeam τ σ hdvd * gaugeLinkField (QuotientAddGroup.mk' Γ)
        (diagLevelGauge hdvd fun z ↦ if z = 0 ∨ z = 1 then (-1 : Circle) else 1) =
      pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ u)) (diagCoordSeam τ σ hdvd) := by
  have : NeZero m := ⟨by omega⟩
  rw [pullbackLinkField_translate_diagCoordSeam_eq hdvd hτσ u, hu]
  congr 1
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [gaugeLinkField_linkEquiv, gaugeLinkField_linkEquiv]
  simp only [diagLevelGauge, diagSeamGauge_neg_two_eq_neg hm, inv_neg, neg_mul_neg]

/-- **The seam of the levels `0, 1` of `ℓ₋` moves the background of `D'(a, p, c)` by a
translation**: for `a ≥ 2`, `τ_{D'} · dg = τ_u^* τ_{D'}`, `u = e₁ - e₀` (`ℓ₋(u) = -2`), `g = -1`
on `ℓ₋ ≡ 0, 1 (mod 2a)` (`diagCoordSeam_mul_gaugeLinkField_diagSeam`; the transverse seam is
invariant). -/
theorem diagTorusBackground_prime_mul_gaugeLinkField_diagSeam (a p c : ℕ) [NeZero c]
    (ha : 2 ≤ a) :
    diagTorusBackground a p c 1 0 1 * gaugeLinkField (QuotientAddGroup.mk' (diagTorus a p c))
        (diagLevelGauge (dvd_sub_of_mem_diagTorus a p c)
          fun z ↦ if z = 0 ∨ z = 1 then (-1 : Circle) else 1) =
      pullbackLinkField (p := QuotientAddGroup.mk' (diagTorus a p c))
        (p' := QuotientAddGroup.mk' (diagTorus a p c))
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' (diagTorus a p c) ![-1, 1, 0]))
        (diagTorusBackground a p c 1 0 1) := by
  simp only [diagTorusBackground, zpow_one, zpow_zero, mul_one]
  rw [pullbackLinkField_mul, ← diagCoordSeam_mul_gaugeLinkField_diagSeam
      (dvd_sub_of_mem_diagTorus a p c) (by decide) ha (u := ![-1, 1, 0]) (by simp),
    pullbackLinkField_translate_axisCoordSeam_of_eq_zero (dvd_two_of_mem_diagTorus a p c)
      (u := ![-1, 1, 0]) (by simp)]
  ac_rfl

/-- **The seam of the levels `0, 1` of `ℓ₋` moves the gauged background of `C(n)` by a
translation**: for `n = 2k`, `k ≥ 2`, `τ' · dg = τ_u^* τ'`, `τ' = R₋ · R₃` the background of
`norm_chamberFunctional_cubicTorus_diagMinus_sq_le`, `u = e₁ - e₀`, `g = -1` on
`ℓ₋ ≡ 0, 1 (mod n)`. -/
theorem cubicDiagBackground_mul_gaugeLinkField_diagSeam {n k : ℕ} [NeZero n] (hn : n = 2 * k)
    (hk : 2 ≤ k) :
    diagCoordSeam 0 1 (cubicTorus_dvd_sub hn) * axisCoordSeam 2 (cubicTorus_dvd n 2) *
        gaugeLinkField (QuotientAddGroup.mk' (cubicTorus (n : ℤ)))
          (diagLevelGauge (cubicTorus_dvd_sub hn)
            fun z ↦ if z = 0 ∨ z = 1 then (-1 : Circle) else 1) =
      pullbackLinkField (p := QuotientAddGroup.mk' (cubicTorus (n : ℤ)))
        (p' := QuotientAddGroup.mk' (cubicTorus (n : ℤ)))
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' (cubicTorus (n : ℤ)) ![-1, 1, 0]))
        (diagCoordSeam 0 1 (cubicTorus_dvd_sub hn) * axisCoordSeam 2 (cubicTorus_dvd n 2)) := by
  rw [pullbackLinkField_mul, ← diagCoordSeam_mul_gaugeLinkField_diagSeam (cubicTorus_dvd_sub hn)
      (by decide) hk (u := ![-1, 1, 0]) (by simp),
    pullbackLinkField_translate_axisCoordSeam_of_eq_zero (cubicTorus_dvd n 2)
      (u := ![-1, 1, 0]) (by simp)]
  ac_rfl

end MinusSeamBackground

/-! ### The seam gauge of the folds moved into the background -/

section MinusSeamFunctional

variable {Sp : Type*} [Fintype Sp] [DecidableEq Sp] {r : ℝ} {γ : Fin 3 → Matrix Sp Sp ℂ}

/-- **The seam gauge of the folds of `D'` is a translation of the background**: for `a ≥ 2`,
`Z_{τ_{D'}}[g · G] = Z_{τ_u^* τ_{D'}}[G]`, `g = -1` on `ℓ₋ ≡ 0, 1 (mod 2a)`, `u = e₁ - e₀`
(`chamberFunctional_gaugeAut`, `diagTorusBackground_prime_mul_gaugeLinkField_diagSeam`). -/
theorem chamberFunctional_diagTorusBackground_prime_gaugeAut_diagSeam (a p c : ℕ) [NeZero a]
    [NeZero c] (ha : 2 ≤ a) [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a p c)]
    [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus a p c)]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a p c) × SignedPerm (Fin 3)) × Sp)]
    (w : Fin 4 → ℝ) (ρ M : ℝ) (G : ConfigEven Sp (QuotientAddGroup.mk' (diagTorus a p c)) r) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a p c)) γ w ρ M
        (diagTorusBackground a p c 1 0 1) r (fun q ↦
          (gaugeAut Sp (QuotientAddGroup.mk' (diagTorus a p c)) r
            (diagLevelGauge (dvd_sub_of_mem_diagTorus a p c)
              fun z ↦ if z = 0 ∨ z = 1 then (-1 : Circle) else 1) G q : ExteriorAlgebra ℂ _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a p c)) γ w ρ M
        (pullbackLinkField (p := QuotientAddGroup.mk' (diagTorus a p c))
          (p' := QuotientAddGroup.mk' (diagTorus a p c))
          (LatticeIsometry.translate _ (QuotientAddGroup.mk' (diagTorus a p c) ![-1, 1, 0]))
          (diagTorusBackground a p c 1 0 1)) r (fun q ↦ (G q : ExteriorAlgebra ℂ _)) := by
  rw [← diagTorusBackground_prime_mul_gaugeLinkField_diagSeam a p c ha, chamberFunctional_gaugeAut]

/-- **The seam gauge of the observable of `C(n)` is a translation of the background**: for
`n = 2k`, `k ≥ 2`, `Z_{τ'}[g · G] = Z_{τ_u^* τ'}[G]`, `τ' = R₋ · R₃` the background of
`norm_chamberFunctional_cubicTorus_diagMinus_sq_le`, `g = -1` on `ℓ₋ ≡ 0, 1 (mod n)`,
`u = e₁ - e₀` (`chamberFunctional_gaugeAut`,
`cubicDiagBackground_mul_gaugeLinkField_diagSeam`). -/
theorem chamberFunctional_cubicDiagBackground_gaugeAut_diagSeam {n k : ℕ} [NeZero n]
    (hn : n = 2 * k) (hk : 2 ≤ k) [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))]
    [DecidableEq ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) × SignedPerm (Fin 3)) × Sp)]
    (w : Fin 4 → ℝ) (ρ M : ℝ) (G : ConfigEven Sp (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) r) :
    chamberFunctional (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) γ w ρ M
        (diagCoordSeam 0 1 (cubicTorus_dvd_sub hn) * axisCoordSeam 2 (cubicTorus_dvd n 2)) r
        (fun q ↦ (gaugeAut Sp (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) r
          (diagLevelGauge (cubicTorus_dvd_sub hn)
            fun z ↦ if z = 0 ∨ z = 1 then (-1 : Circle) else 1) G q : ExteriorAlgebra ℂ _)) =
      chamberFunctional (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) γ w ρ M
        (pullbackLinkField (p := QuotientAddGroup.mk' (cubicTorus (n : ℤ)))
          (p' := QuotientAddGroup.mk' (cubicTorus (n : ℤ)))
          (LatticeIsometry.translate _ (QuotientAddGroup.mk' (cubicTorus (n : ℤ)) ![-1, 1, 0]))
          (diagCoordSeam 0 1 (cubicTorus_dvd_sub hn) * axisCoordSeam 2 (cubicTorus_dvd n 2))) r
        (fun q ↦ (G q : ExteriorAlgebra ℂ _)) := by
  rw [← cubicDiagBackground_mul_gaugeLinkField_diagSeam hn hk, chamberFunctional_gaugeAut]

end MinusSeamFunctional

/-! ### The reflection of the cells of a slab across `ℓ₋` -/

section MinusReflectCells

/-- **The diagonal mirror through a wall maps the open cells to open cells**: for the reflection
`g = (x ↦ x ∘ (0 1) + k (e₀ - e₁))` in `x₀ - x₁ = k`, `2k = O₀ + W j` (a wall of the cells of
width `W`), `g Q_κ ⊆ Q_{κ'}`, `κ' = (j - 1 - κ₀, κ₁, κ₂)` (`isWallElement_diagonalPlane`,
`IsWallElement.mapsTo_realCell`). -/
theorem mapsTo_realCell_ofIsometry_swap_diagMinus {O : Fin 3 → ℤ} {W k j : ℤ}
    (hj : 2 * k = O 0 + W * j) (κ : Fin 3 → ℤ) :
    Set.MapsTo ((ofIsometry (Equiv.swap (0 : Fin 3) 1) 1 (k • (Pi.single 0 1 - Pi.single 1 1)) :
        AffineSignedPerm (Fin 3)) • ·) (realCell diagFrame O W κ)
      (realCell diagFrame O W ![2 * j - 1 - κ 0, κ 1, κ 2]) := by
  have h := isWallElement_diagonalPlane (A := O) (W := W) hj
  have hv : (Pi.single 0 k - Pi.single 1 k : Fin 3 → ℤ) = k • (Pi.single 0 1 - Pi.single 1 1) := by
    funext i
    fin_cases i <;> simp
  rw [hv] at h
  have key := IsWallElement.mapsTo_realCell
    (g := ofIsometry (Equiv.swap (0 : Fin 3) 1) 1 (k • (Pi.single 0 1 - Pi.single 1 1)))
    (by rw [dirs_ofIsometry, signs_ofIsometry, translationPart_ofIsometry]; exact h) κ
  have hκ : (fun a ↦ layerImage (![-1, 1, 1] a) (![2 * j, 0, 0] a) (κ a)) =
      ![2 * j - 1 - κ 0, κ 1, κ 2] := by
    funext a
    fin_cases a
    · simp [layerImage, show (-1 : ℤˣ) ≠ 1 by decide]
    · simp [layerImage]
    · simp [layerImage]
  rwa [hκ] at key

end MinusReflectCells

/-! ### The diagonal reflection of a product of evaluated cell insertions -/

section MinusReflectProd

variable {a p c : ℕ} [NeZero a] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (p : ℤ) (c : ℤ))]
  {Sp : Type*} [Fintype Sp] [DecidableEq Sp]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × Sp)] {r : ℝ}
  {γ : Fin 3 → Matrix Sp Sp ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

open Classical in
/-- **The diagonal reflection of an evaluated admissible product is the evaluated reflected
product** (the copy `G^{[κ']}` of QED3.tex 31a47c5 L2025–2030 in the mirror `x₀ - x₁ = k` of
`D(a, p, c)`): for `F ∈ 𝒜(U)`, `Θ_k ι F = ι (Θ_g F)`, `g = (x ↦ x ∘ (0 1) + k (e₀ - e₁))`,
`J = γ_{m̂}`, `m = e₀ - e₁` (`coe_reflectAut_eq_quotRead_obsReflect`,
`mk'_smul_ofIsometry_swap_eq_diagonalOf`). -/
theorem diagReflectAutAt_quotRead (hr : r ≠ 0) (k : ℤ) {U : Set (Fin 3 → ℝ)}
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 Sp →₀ ℂ)}
    (hF : F ∈ admissible Sp r ⊥ U) :
    diagReflectAutAt (Γ := diagTorus (a : ℤ) (p : ℤ) (c : ℤ)) (m := a) (by decide)
        (smul_diagonal_mem_diagTorus a p c) (dvd_sub_of_mem_diagTorus a p c) (r := r) hγ hγγ k
        (fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ))) r F q,
          quotRead_mem_even hF _ q⟩) =
      fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ))) r
        (obsReflect (ofIsometry (Equiv.swap (0 : Fin 3) 1) 1 (k • (Pi.single 0 1 - Pi.single 1 1)))
          (spinMatrix γ (unitNormal diagMinusNormal)) F) q,
        quotRead_mem_even (obsReflect_mem_admissible hF _ _) _ q⟩ := by
  refine funext fun q ↦ Subtype.ext ?_
  have hJ : unitNormal diagMinusNormal = unitNormal (MirrorHeight.diagonalOf
      (by decide : (0 : Fin 3) ≠ 1) a (smul_diagonal_mem_diagTorus a p c)
        (dvd_sub_of_mem_diagTorus a p c) k).toChamberSplit.normal :=
    congrArg unitNormal diagMinusNormal_eq_single_add_single_neg_one
  rw [hJ]
  exact coe_reflectAut_eq_quotRead_obsReflect
    (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ)))
    (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a (smul_diagonal_mem_diagTorus a p c)
      (dvd_sub_of_mem_diagTorus a p c) k).toChamberSplit.refl
    (mk'_smul_ofIsometry_swap_eq_diagonalOf (by decide) a (smul_diagonal_mem_diagTorus a p c)
      (dvd_sub_of_mem_diagTorus a p c) k) rfl hr hF
    (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a (smul_diagonal_mem_diagTorus a p c)
      (dvd_sub_of_mem_diagTorus a p c) k).toChamberSplit.normal_dvd hγ hγγ
    (G := fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ))) r F q,
      quotRead_mem_even hF _ q⟩) (fun _ ↦ rfl) q

open Classical in
/-- **The diagonal reflection of a product of evaluated admissible products is the product of the
evaluated reflected products** (the copies `G^{[κ']}` of QED3.tex 31a47c5 L2025–2030 in the
mirror `x₀ - x₁ = k` of `D(a, p, c)`): for `F_i ∈ 𝒜(U_i)`, `Θ_k ∏_i ι F_i = ∏_i ι (Θ_g F_i)`,
`g = (x ↦ x ∘ (0 1) + k (e₀ - e₁))`, `J = γ_{m̂}`, `m = e₀ - e₁` (`diagReflectAutAt_quotRead`). -/
theorem diagReflectAutAt_prod_quotRead (hr : r ≠ 0) (k : ℤ) {ι : Type*} (t : Finset ι)
    {U : ι → Set (Fin 3 → ℝ)}
    {F : ι → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 Sp →₀ ℂ)}
    (hF : ∀ i, F i ∈ admissible Sp r ⊥ (U i)) :
    diagReflectAutAt (Γ := diagTorus (a : ℤ) (p : ℤ) (c : ℤ)) (m := a) (by decide)
        (smul_diagonal_mem_diagTorus a p c) (dvd_sub_of_mem_diagTorus a p c) (r := r) hγ hγγ k
        (∏ i ∈ t, fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ))) r
          (F i) q, quotRead_mem_even (hF i) _ q⟩) =
      ∏ i ∈ t, fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ))) r
        (obsReflect (ofIsometry (Equiv.swap (0 : Fin 3) 1) 1 (k • (Pi.single 0 1 - Pi.single 1 1)))
          (spinMatrix γ (unitNormal diagMinusNormal)) (F i)) q,
        quotRead_mem_even (obsReflect_mem_admissible (hF i) _ _) _ q⟩ :=
  (map_prod _ _ _).trans (Finset.prod_congr rfl fun i _ ↦ diagReflectAutAt_quotRead hγ hγγ hr k
    (hF i))

end MinusReflectProd

/-! ### The fold of the first slab as one family of cells of `D'` -/

section MinusFoldCells

variable {Sp : Type*} [Fintype Sp] [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × Sp)] {r : ℝ}

/-- **The copy of a cell of the first slab across the wall between the slabs is admissible in the
mirror cell**: for the cells `Q_κ` of width `W` at doubled offsets `O`, the brick
`0 ≤ κ₀ < 2N₀ + 2`, and the mirror `x₀ - x₁ = k` through the wall `2k = O₀ + 2W (N₀ + 1)`, the
reflection `Θ_g F` of `F ∈ 𝒜(Q_{κ̄})`, `κ̄ = (2N₀ + 1 - κ₀, κ₁, κ₂)`, lies in `𝒜(Q_κ)`
(`obsReflect_mem_admissible_of_mapsTo`, `mapsTo_realCell_ofIsometry_swap_diagMinus`). -/
theorem obsReflect_update_rev_mem_admissible_diagMinus {N : Fin 3 → ℕ} {O : Fin 3 → ℤ} {W : ℕ}
    {k : ℤ} (hk : 2 * k = O 0 + 2 * (W : ℤ) * (N 0 + 1))
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 Sp →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible Sp r ⊥
      (realCell diagFrame O (2 * (W : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    (J : Matrix Sp Sp ℂ) (κ : ∀ μ, Fin (2 * N μ + 2)) :
    obsReflect (ofIsometry (Equiv.swap (0 : Fin 3) 1) 1 (k • (Pi.single 0 1 - Pi.single 1 1))) J
        (F (Function.update κ 0 (κ 0).rev)) ∈ admissible Sp r ⊥
      (realCell diagFrame O (2 * (W : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)) := by
  refine obsReflect_mem_admissible_of_mapsTo (hF _) ?_ J
  have h := mapsTo_realCell_ofIsometry_swap_diagMinus (O := O) (W := 2 * (W : ℤ)) (k := k)
    (j := N 0 + 1) (by linear_combination hk)
    (fun μ ↦ ((Function.update κ 0 (κ 0).rev μ : ℕ) : ℤ))
  convert h using 2
  have h0 := (κ 0).isLt
  funext μ
  fin_cases μ
  · simp
    omega
  · simp
  · simp

/-- **The folded family of the first slab is admissible cell by cell**: `F_κ` on the layers
`κ₀ ≤ N₀` and the copy `Θ_g F_{κ̄}` above lie in `𝒜(Q_κ)`
(`obsReflect_update_rev_mem_admissible_diagMinus`). -/
theorem ite_mem_admissible_diagMinusFold {N : Fin 3 → ℕ} {O : Fin 3 → ℤ} {W : ℕ} {k : ℤ}
    (hk : 2 * k = O 0 + 2 * (W : ℤ) * (N 0 + 1))
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 Sp →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible Sp r ⊥
      (realCell diagFrame O (2 * (W : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    (J : Matrix Sp Sp ℂ) (κ : ∀ μ, Fin (2 * N μ + 2)) :
    (if (κ 0 : ℕ) ≤ N 0 then F κ else
      obsReflect (ofIsometry (Equiv.swap (0 : Fin 3) 1) 1 (k • (Pi.single 0 1 - Pi.single 1 1))) J
        (F (Function.update κ 0 (κ 0).rev))) ∈ admissible Sp r ⊥
      (realCell diagFrame O (2 * (W : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)) := by
  split_ifs
  exacts [hF κ, obsReflect_update_rev_mem_admissible_diagMinus hk hF J κ]

open Classical in
/-- **The fold of the first slab across `ℓ₋` is one product over the cells of the brick** (the
array "obtained by retaining one layer and reflecting it throughout the straightened torus",
QED3.tex 31a47c5 L2082–2084, as a family of cells): for the brick `0 ≤ κ₀ < 2N₀ + 2` and the
mirror `x₀ - x₁ = k` through the wall `2k = O₀ + 2W (N₀ + 1)`, the family `F'` equal to `F` on the
layers `κ₀ ≤ N₀` and to the copy `Θ_g F_{κ̄}` (`κ̄₀ = 2N₀ + 1 - κ₀`) above, evaluated at `q`, has
product `∏_{κ₀ ≤ N₀} ι F_κ · ∏_{κ₀ ≤ N₀} ι (Θ_g F_κ)` (`prod_eq_prod_halfLayer`,
`obsReflect_update_rev_mem_admissible_diagMinus` for the class of `F'`). -/
theorem prod_apply_eq_mul_diagMinusFold {X : Type*} [AddCommGroup X] [Fintype X]
    {π : (Fin 3 → ℤ) →+ X} {N : Fin 3 → ℕ} {O : Fin 3 → ℤ} {W : ℕ} {k : ℤ}
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 Sp →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible Sp r ⊥
      (realCell diagFrame O (2 * (W : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ)))
    (J : Matrix Sp Sp ℂ) {G : (∀ μ, Fin (2 * N μ + 2)) → ConfigEven Sp π r}
    (hG : ∀ κ q, (G κ q : ExteriorAlgebra ℂ _) = quotRead π r (if (κ 0 : ℕ) ≤ N 0 then F κ else
      obsReflect (ofIsometry (Equiv.swap (0 : Fin 3) 1) 1 (k • (Pi.single 0 1 - Pi.single 1 1))) J
        (F (Function.update κ 0 (κ 0).rev))) q)
    (q : Configuration (fun μ ↦ π (Pi.single μ 1)) r 1) :
    (∏ κ, G κ) q =
      (∏ x : Fin (N 0 + 1) × (∀ i : Fin 2, Fin (2 * N ((0 : Fin 3).succAbove i) + 2)),
        ⟨quotRead π r (F (Fin.insertNth 0 (halfLayer 0 x.1) x.2)) q,
          quotRead_mem_even (hF _) π q⟩) *
      ∏ x : Fin (N 0 + 1) × (∀ i : Fin 2, Fin (2 * N ((0 : Fin 3).succAbove i) + 2)),
        ⟨quotRead π r (obsReflect (ofIsometry (Equiv.swap (0 : Fin 3) 1) 1
          (k • (Pi.single 0 1 - Pi.single 1 1))) J (F (Fin.insertNth 0 (halfLayer 0 x.1) x.2))) q,
          quotRead_mem_even (obsReflect_mem_admissible (hF _) _ _) π q⟩ := by
  rw [Finset.prod_apply, prod_eq_prod_halfLayer 0, Fin.prod_univ_two]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun x _ ↦ Subtype.ext ?_) ?_
  · have hc : ((Fin.insertNth 0 (halfLayer 0 x.1) x.2 : ∀ μ, Fin (2 * N μ + 2)) 0 : ℕ) ≤ N 0 := by
      rw [Fin.insertNth_apply_same, halfLayer_val]
      have := x.1.isLt
      simp only [Fin.val_zero, mul_zero, zero_add]
      omega
    rw [hG]
    simp only [hc, ↓reduceIte]
  · refine Fintype.prod_equiv (Fin.revPerm.prodCongr (Equiv.refl _)) _ _ fun x ↦ Subtype.ext ?_
    have hc : ¬ ((Fin.insertNth 0 (halfLayer 1 x.1) x.2 : ∀ μ, Fin (2 * N μ + 2)) 0 : ℕ) ≤
        N 0 := by
      rw [Fin.insertNth_apply_same, halfLayer_val]
      simp only [Fin.val_one, mul_one]
      omega
    have he : Function.update (Fin.insertNth 0 (halfLayer 1 x.1) x.2 : ∀ μ, Fin (2 * N μ + 2)) 0
        ((Fin.insertNth 0 (halfLayer 1 x.1) x.2 : ∀ μ, Fin (2 * N μ + 2)) 0).rev =
        Fin.insertNth 0 (halfLayer 0 x.1.rev) x.2 := by
      rw [Fin.insertNth_apply_same, Fin.update_insertNth]
      congr 1
      ext
      rw [Fin.val_rev, halfLayer_val, halfLayer_val, Fin.val_rev]
      have := x.1.isLt
      simp only [Fin.val_zero, Fin.val_one, mul_zero, mul_one, zero_add]
      omega
    rw [hG]
    simp only [hc, ↓reduceIte, he]
    rfl

end MinusFoldCells

/-! ### The fold of the first slab as a product over the brick -/

section MinusFoldBrick

variable {a p c : ℕ} [NeZero a] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (p : ℤ) (c : ℤ))]
  {Sp : Type*} [Fintype Sp] [DecidableEq Sp]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × Sp)] {r : ℝ}
  {γ : Fin 3 → Matrix Sp Sp ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

open Classical in
/-- **The fold of the first slab across `ℓ₋` is the product over the brick of the folded family**
(the array of one slab "reflected throughout the straightened torus", QED3.tex 31a47c5
L2082–2084, with the copies `G^{[κ']}` of L2025–2030): on `D(a, p, c)`, for the brick
`0 ≤ κ₀ < 2N₀ + 2` of cells `Q_κ` of width `W` at doubled offsets `O`, the mirror `x₀ - x₁ = k`
through the wall `2k = O₀ + 2W (N₀ + 1)` and `F_κ ∈ 𝒜(Q_κ)`, the product `Y` of the evaluated
cells of the first slab (`κ₀ ≤ N₀`) times its reflection `Θ_k Y` (`diagReflectAutAt`,
`J = γ_{m̂}`) is the product over the brick of the evaluated folded family (`F_κ` for
`κ₀ ≤ N₀`, the copy `Θ_g F_{κ̄}` above), which lies in `𝒜(Q_κ)` cell by cell
(`ite_mem_admissible_diagMinusFold`; `diagReflectAutAt_prod_quotRead`,
`prod_apply_eq_mul_diagMinusFold`). -/
theorem mul_diagReflectAutAt_eq_prod_diagMinusFold (hr : r ≠ 0) {N : Fin 3 → ℕ}
    {O : Fin 3 → ℤ} {W : ℕ} {k : ℤ} (hk : 2 * k = O 0 + 2 * (W : ℤ) * (N 0 + 1))
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 Sp →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible Sp r ⊥
      (realCell diagFrame O (2 * (W : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
    (∏ x : Fin (N 0 + 1) × (∀ i : Fin 2, Fin (2 * N ((0 : Fin 3).succAbove i) + 2)),
        fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ))) r
          (F (Fin.insertNth 0 (halfLayer 0 x.1) x.2)) q, quotRead_mem_even (hF _) _ q⟩) *
      diagReflectAutAt (Γ := diagTorus (a : ℤ) (p : ℤ) (c : ℤ)) (m := a) (by decide)
        (smul_diagonal_mem_diagTorus a p c) (dvd_sub_of_mem_diagTorus a p c) (r := r) hγ hγγ k
        (∏ x : Fin (N 0 + 1) × (∀ i : Fin 2, Fin (2 * N ((0 : Fin 3).succAbove i) + 2)),
          fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ))) r
            (F (Fin.insertNth 0 (halfLayer 0 x.1) x.2)) q, quotRead_mem_even (hF _) _ q⟩) =
      ∏ κ, fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ))) r
        (if (κ 0 : ℕ) ≤ N 0 then F κ else
          obsReflect (ofIsometry (Equiv.swap (0 : Fin 3) 1) 1
            (k • (Pi.single 0 1 - Pi.single 1 1))) (spinMatrix γ (unitNormal diagMinusNormal))
            (F (Function.update κ 0 (κ 0).rev))) q,
        quotRead_mem_even (ite_mem_admissible_diagMinusFold hk hF _ κ) _ q⟩ := by
  funext q
  rw [Pi.mul_apply, diagReflectAutAt_prod_quotRead hγ hγγ hr k Finset.univ
      (F := fun x : Fin (N 0 + 1) × (∀ i : Fin 2, Fin (2 * N ((0 : Fin 3).succAbove i) + 2)) ↦
        F (Fin.insertNth 0 (halfLayer 0 x.1) x.2)) (fun _ ↦ hF _),
    Finset.prod_apply, Finset.prod_apply]
  exact (prod_apply_eq_mul_diagMinusFold hF _ (fun _ _ ↦ rfl) q).symm

end MinusFoldBrick

/-! ### The placements of the two slabs on `D(a, p, c)` -/

section MinusInjTorus

variable {a p c : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (p : ℤ) (c : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0)
  (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)

include hSec in
/-- **The placements of the two slabs of the chain along `ℓ₋` on `D(a, p, c)` are injective**
(`injOn_chamberProj_diagMinus` closed by the period `a e₋ = (2b + ε) m`, `d = 0`). -/
theorem injOn_chamberProj_diagTorus_diagMinus {b ε : ℤ} (hb : 2 ≤ b) (hε : 0 ≤ ε)
    (ha : (a : ℤ) = 2 * b + ε) (x₀ : PlaneCylinder S) (l : Fin (0 + 2)) :
    Set.InjOn (chamberProj (planeProj (le_of_isSection hSec)) (diagMinusChain x₀ b ε 0 l.castSucc))
      (stdChamberBlock (planeHeight hS) diagMinusNormal (twoClassOfs ε (twoClass l.castSucc))
        (chainHeight (h := planeHeight hS) (diagMinusChain x₀ b ε 0) l +
          twoClassOfs ε (twoClass l.succ))) :=
  injOn_chamberProj_diagMinus hS (le_of_isSection hSec) x₀ hb hε (map_zero _)
    (fun v hv h0 ↦ (hSec v).2 ⟨hv, h0⟩) (g := ![(a : ℤ), -a, 0])
    (mem_diagTorus.2 ⟨⟨1, by simp; ring⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩)
    (fun γ hγ ↦ by
      rw [diagMinusNormal_dotProduct, diagMinusNormal_dotProduct]
      simpa [two_mul, sub_neg_eq_add] using (mem_diagTorus.1 hγ).1)
    (by
      rw [add_zero, ← map_zsmul]
      congr 1
      funext i
      fin_cases i <;> simp [diagMinusNormal] <;> omega) l

/-- **The mirror point of the reverse fold**: from `[e₁] + b m` (height `1 + 2b`), the reflection in
the plane `j = b + ε` read at the mirror `x₁ - x₂ = 2b + 1 + ε` lands at `[e₁]`. -/
theorem planeRefl_single_zero_add_diagMinus_reverse (b ε : ℤ) :
    (planeRefl diagMinusNormal_dvd_two hS).toFun
        (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal) +
      ((2 * b + 1 + ε) - (b + ε)) • planeCylinderHom S diagMinusNormal =
      planeCylinderHom S (Pi.single 0 1) := by
  rw [planeRefl_toFun_eq_sub, map_add, planeHeight_single_diagMinus,
    planeHeight_zsmul_diagMinusNormal, show diagMinusNormal 0 = 1 from rfl,
    show 2 * b + 1 + ε - (b + ε) = b + 1 by ring]
  module

include hSec in
/-- The placements of the two slabs of the chain at `[e₁]` on `D(a, p, c)` in the forms of the
slab blocks `[0, H₀]`, `[ε, H₁]` (`injOn_chamberProj_diagTorus_diagMinus`). -/
theorem injOn_chamberProj_diagTorus_diagMinus_slabs {b ε H₀ H₁ : ℤ} (hb : 2 ≤ b) (hε : 0 ≤ ε)
    (ha : (a : ℤ) = 2 * b + ε) (hoH : twoClassOfs ε 0 + H₁ = 2 * (b + ε))
    (hHo : H₀ + twoClassOfs ε 1 = 2 * (b + ε)) :
    Set.InjOn (chamberProj (planeProj (le_of_isSection hSec))
        (planeCylinderHom S (Pi.single 0 1)))
        (stdChamberBlock (planeHeight hS) diagMinusNormal (twoClassOfs ε 0) H₀) ∧
      Set.InjOn (chamberProj (planeProj (le_of_isSection hSec))
        (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal))
        (stdChamberBlock (planeHeight hS) diagMinusNormal (twoClassOfs ε 1) H₁) := by
  have hH₀ : H₀ = 2 * b + ε := by have h := hHo; change H₀ + ε = _ at h; omega
  have hH₁ : H₁ = 2 * (b + ε) := by have h := hoH; change 0 + H₁ = _ at h; omega
  have hinj := injOn_chamberProj_diagTorus_diagMinus hSec hS hb hε ha
    (planeCylinderHom S (Pi.single 0 1))
  refine ⟨?_, ?_⟩
  · have h := hinj 0
    rw [chainHeight_diagMinusChain_zero] at h
    rw [show H₀ = 2 * b + twoClassOfs ε (twoClass (0 : Fin (0 + 2)).succ) from hH₀]
    exact h
  · have h := hinj 1
    rw [chainHeight_diagMinusChain_one hS _ _ _ (map_zero _)] at h
    rw [show H₁ = 2 * (b + ε) + twoClassOfs ε (twoClass (1 : Fin (0 + 2)).succ) from
      hH₁.trans (add_zero _).symm]
    exact h

end MinusInjTorus

/-! ### The folds of `D(a, p, c)` across `ℓ₋` as gauged products of copies -/

section MinusArray

variable {a p c : ℕ} [NeZero a] {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (p : ℤ) (c : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0)
  (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (p : ℤ) (c : ℤ))] (r : ℝ)
  [DecidableEq (PlaneCylinder S)] {Sp : Type*} [Fintype Sp] [DecidableEq Sp]
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × Sp)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal Sp o H)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (p : ℤ) (c : ℤ)) × SignedPerm (Fin 3)) × Sp)]
  {γ : Fin 3 → Matrix Sp Sp ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  {b ε H₀ H₁ : ℤ} (hb : 2 ≤ b) (hε : 0 ≤ ε) (ha : (a : ℤ) = 2 * b + ε)
  (hoH : twoClassOfs ε 0 + H₁ = 2 * (b + ε)) (hHo : H₀ + twoClassOfs ε 1 = 2 * (b + ε))

open Classical in
include hSec hb hε ha in
/-- **The fold `Ψ₀` across `ℓ₋` is the seam gauge of a placed insertion times its copy** (the
array of one slab "reflected throughout the straightened torus", QED3.tex 31a47c5 L2082–2084, with
the copy `G^{[κ']}` of L2025–2030 in the mirror `ℓ₋ = 2b + 1 + ε` of `D(a, p, c)`): for
`a = 2b + ε`, `b ≥ 2`, `ε ≥ 0`, and `G` placing `f` on the first slab `[0, H₀]` of the two-class
chain at `[e₁]`, `f` supported in the open slab, `g · (G · Θ G)` is `f` placed at `[e₁]` times
`Θ_J (f ∘ μ)` with the seam gauge `planeSeamGauge hS (H₁ - 1)` placed on the second slab at
`[e₁] + b m` — the fold `Ψ₀` of `norm_chamberFunctional_cubicTorus_diagMinus_sq_le` (`J = γ_{m̂}`,
`diagonal (normalSign m)` at `γ = normalGamma m`, `spinMatrix_normalGamma`), `g = -1` on
`ℓ₋ ≡ 0, 1 (mod 2a)` (`coe_diagReflectAutAt_apply_of_readSlab`,
`gaugeAut_apply_diagMinus_of_lt`, `coe_gaugeAut_apply_diagMinus_of_last`). -/
theorem coe_gaugeAut_mul_diagReflectAutAt_apply_diagMinus
    {f : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (twoClassOfs ε 0)
      H₀ → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal Sp
        (twoClassOfs ε 0) H₀ ×ₗ Fin 2 → ℂ)}
    (hf : ∀ D, f D ∈ supportAlg ℂ {y : chainBlockSite (planeHeight hS) diagMinusNormal Sp
      (twoClassOfs ε 0) H₀ | twoClassOfs ε 0 < planeHeight hS y.1.1.1 ∧
        planeHeight hS y.1.1.1 < H₀})
    {G : ConfigEven Sp (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ))) r}
    (hG : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (p : ℤ) (c : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ)))
        (Pi.single i 1)) (1 + 1)),
      (G ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ)
        (c : ℤ))) (Pi.single i 1)) r 1) : ExteriorAlgebra ℂ _) =
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp (twoClassOfs ε 0)
            H₀ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1)) y.1.1, y.1.2)))
          (f (readSlab (planeProj (le_of_isSection hSec))
            (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
            (planeCylinderHom S (Pi.single 0 1)) (twoClassOfs ε 0) H₀
            (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (p : ℤ) (c : ℤ)) (Fin 3)
              (1 + 1) → ℤ)))))
    (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (p : ℤ) (c : ℤ)) (Fin 3) 1 → ℝ)
    (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ)))
      (Pi.single i 1)) (1 + 1)) :
    (gaugeAut Sp (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ))) r
        (diagLevelGauge (dvd_sub_of_mem_diagTorus a p c)
          fun w ↦ if w = 0 ∨ w = 1 then (-1 : Circle) else 1)
        (G * diagReflectAutAt (Γ := diagTorus (a : ℤ) (p : ℤ) (c : ℤ)) (m := a) (by decide)
          (smul_diagonal_mem_diagTorus a p c) (dvd_sub_of_mem_diagTorus a p c) (r := r) hγ hγγ
          (2 * b + 1 + ε) G)
        ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ)
          (c : ℤ))) (Pi.single i 1)) r 1) : ExteriorAlgebra ℂ _) =
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp (twoClassOfs ε 0)
            H₀ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1)) y.1.1, y.1.2)))
          (f (readSlab (planeProj (le_of_isSection hSec))
            (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
            (planeCylinderHom S (Pi.single 0 1)) (twoClassOfs ε 0) H₀
            (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (p : ℤ) (c : ℤ)) (Fin 3)
              (1 + 1) → ℤ)))) *
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp (twoClassOfs ε 1)
            H₁ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal) y.1.1,
                y.1.2)))
          (ExteriorAlgebra.map (pairMap
            (diagonal fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) y.1.1.1 : ℂ))
            (diagonal fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) y.1.1.1 : ℂ)))
            (slabReflectIns diagMinusNormal_dvd_two
              (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
              (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) Sp
              (spinMatrix γ (unitNormal diagMinusNormal)) hoH ((add_comm _ H₀).trans hHo)
              (f (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
                (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo
                (readSlab (planeProj (le_of_isSection hSec))
                  (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
                  (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal)
                  (twoClassOfs ε 1) H₁
                  (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (p : ℤ) (c : ℤ)) (Fin 3)
                    (1 + 1) → ℤ))))))) := by
  have hH₀ : H₀ = 2 * b + ε := by have h := hHo; change H₀ + ε = _ at h; omega
  have hH₁ : H₁ = 2 * (b + ε) := by have h := hoH; change 0 + H₁ = _ at h; omega
  have hs : planeHeight hS (planeCylinderHom S (Pi.single 0 1)) = 1 :=
    planeHeight_single_diagMinus hS 0
  have hs' : planeHeight hS (planeCylinderHom S (Pi.single 0 1) +
      b • planeCylinderHom S diagMinusNormal) = 1 + 2 * b := by
    rw [map_add, hs, planeHeight_zsmul_diagMinusNormal]
  have hinj := injOn_chamberProj_diagTorus_diagMinus_slabs hSec hS hb hε ha hoH hHo
  have hΘ := coe_diagReflectAutAt_apply_of_readSlab hSec hS hfin r hγ hγγ (δ := 0)
    (j := b + ε) (k := 2 * b + 1 + ε) hoH hHo (planeRefl_single_zero_add_diagMinus hS b ε)
    hinj.1 (f := f) (G := G) hG A z
  rw [map_mul, Pi.mul_apply, Subalgebra.coe_mul,
    gaugeAut_apply_diagMinus_of_lt hS (le_of_isSection hSec)
      (dvd_sub_of_mem_diagTorus a p c) (by rw [hs]; change (1 : ℤ) ≤ 1 + 0; omega)
      (by rw [hs]; omega) hinj.1 (hf _) (hG A z),
    coe_gaugeAut_apply_diagMinus_of_last hS (le_of_isSection hSec)
      (dvd_sub_of_mem_diagTorus a p c) (by rw [hs']; change (2 : ℤ) ≤ 1 + 2 * b + ε; omega)
      (by rw [hs']; omega) hinj.2 hΘ, hG A z]

open Classical in
include hSec hb hε ha in
/-- **The fold `Ψ₁` across `ℓ₋` is the seam gauge of the copy of a placed insertion times the
insertion** (the reverse of `coe_gaugeAut_mul_diagReflectAutAt_apply_diagMinus`): for `G` placing
`f` on the second slab `[ε, H₁]` of the two-class chain at `[e₁] + b m`, `f` supported in the open
slab, `g · (Θ G · G)` is `Θ_J (f ∘ μ)` placed at `[e₁]` times `f` with the seam gauge
`planeSeamGauge hS (H₁ - 1)` placed at `[e₁] + b m` — the fold `Ψ₁` of
`norm_chamberFunctional_cubicTorus_diagMinus_sq_le` (`J = γ_{m̂}`), `g = -1` on
`ℓ₋ ≡ 0, 1 (mod 2a)`, `Θ = diagReflectAutAt (2b + 1 + ε)`
(`planeRefl_single_zero_add_diagMinus_reverse`, `slabReflectIns_mem_supportAlg`). -/
theorem coe_gaugeAut_diagReflectAutAt_mul_apply_diagMinus
    {f : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (twoClassOfs ε 1)
      H₁ → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal Sp
        (twoClassOfs ε 1) H₁ ×ₗ Fin 2 → ℂ)}
    (hf : ∀ D, f D ∈ supportAlg ℂ {y : chainBlockSite (planeHeight hS) diagMinusNormal Sp
      (twoClassOfs ε 1) H₁ | twoClassOfs ε 1 < planeHeight hS y.1.1.1 ∧
        planeHeight hS y.1.1.1 < H₁})
    {G : ConfigEven Sp (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ))) r}
    (hG : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (p : ℤ) (c : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ)))
        (Pi.single i 1)) (1 + 1)),
      (G ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ)
        (c : ℤ))) (Pi.single i 1)) r 1) : ExteriorAlgebra ℂ _) =
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp (twoClassOfs ε 1)
            H₁ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal) y.1.1,
                y.1.2)))
          (f (readSlab (planeProj (le_of_isSection hSec))
            (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
            (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal)
            (twoClassOfs ε 1) H₁
            (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (p : ℤ) (c : ℤ)) (Fin 3)
              (1 + 1) → ℤ)))))
    (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (p : ℤ) (c : ℤ)) (Fin 3) 1 → ℝ)
    (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ)))
      (Pi.single i 1)) (1 + 1)) :
    (gaugeAut Sp (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ) (c : ℤ))) r
        (diagLevelGauge (dvd_sub_of_mem_diagTorus a p c)
          fun w ↦ if w = 0 ∨ w = 1 then (-1 : Circle) else 1)
        (diagReflectAutAt (Γ := diagTorus (a : ℤ) (p : ℤ) (c : ℤ)) (m := a) (by decide)
          (smul_diagonal_mem_diagTorus a p c) (dvd_sub_of_mem_diagTorus a p c) (r := r) hγ hγγ
          (2 * b + 1 + ε) G * G)
        ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk' (diagTorus (a : ℤ) (p : ℤ)
          (c : ℤ))) (Pi.single i 1)) r 1) : ExteriorAlgebra ℂ _) =
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp (twoClassOfs ε 0)
            H₀ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1)) y.1.1, y.1.2)))
          (slabReflectIns diagMinusNormal_dvd_two
            (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
            (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) Sp
            (spinMatrix γ (unitNormal diagMinusNormal)) ((add_comm _ H₀).trans hHo) hoH
            (f (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
              (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
              ((add_comm _ H₀).trans hHo) ((add_comm H₁ _).trans hoH)
              (readSlab (planeProj (le_of_isSection hSec))
                (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
                (planeCylinderHom S (Pi.single 0 1)) (twoClassOfs ε 0) H₀
                (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (p : ℤ) (c : ℤ)) (Fin 3)
                  (1 + 1) → ℤ)))))) *
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp (twoClassOfs ε 1)
            H₁ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal) y.1.1,
                y.1.2)))
          (ExteriorAlgebra.map (pairMap
            (diagonal fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) y.1.1.1 : ℂ))
            (diagonal fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) y.1.1.1 : ℂ)))
            (f (readSlab (planeProj (le_of_isSection hSec))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal)
              (twoClassOfs ε 1) H₁
              (A, (z : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (p : ℤ) (c : ℤ)) (Fin 3)
                (1 + 1) → ℤ))))) := by
  have hH₀ : H₀ = 2 * b + ε := by have h := hHo; change H₀ + ε = _ at h; omega
  have hH₁ : H₁ = 2 * (b + ε) := by have h := hoH; change 0 + H₁ = _ at h; omega
  have hs : planeHeight hS (planeCylinderHom S (Pi.single 0 1)) = 1 :=
    planeHeight_single_diagMinus hS 0
  have hs' : planeHeight hS (planeCylinderHom S (Pi.single 0 1) +
      b • planeCylinderHom S diagMinusNormal) = 1 + 2 * b := by
    rw [map_add, hs, planeHeight_zsmul_diagMinusNormal]
  have hinj := injOn_chamberProj_diagTorus_diagMinus_slabs hSec hS hb hε ha hoH hHo
  have hΘ := coe_diagReflectAutAt_apply_of_readSlab hSec hS hfin r hγ hγγ (δ := 0)
    (j := b + ε) (k := 2 * b + 1 + ε) ((add_comm _ H₀).trans hHo) ((add_comm H₁ _).trans hoH)
    (planeRefl_single_zero_add_diagMinus_reverse hS b ε) hinj.2 (f := f) (G := G) hG A z
  have hΘs : ∀ D, slabReflectIns diagMinusNormal_dvd_two
      (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
      (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) Sp
      (spinMatrix γ (unitNormal diagMinusNormal)) ((add_comm _ H₀).trans hHo) hoH (f D) ∈
        supportAlg ℂ {y : chainBlockSite (planeHeight hS) diagMinusNormal Sp (twoClassOfs ε 0) H₀ |
          twoClassOfs ε 0 < planeHeight hS y.1.1.1 ∧ planeHeight hS y.1.1.1 < H₀} := fun D ↦
    slabReflectIns_mem_supportAlg diagMinusNormal_dvd_two
      (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
      (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) Sp _
      ((add_comm _ H₀).trans hHo) hoH
      (U := {z | twoClassOfs ε 1 < planeHeight hS z.1 ∧ planeHeight hS z.1 < H₁})
      (U' := {z | twoClassOfs ε 0 < planeHeight hS z.1 ∧ planeHeight hS z.1 < H₀})
      (fun z hz ↦ by
        obtain ⟨h1, h2⟩ := hz
        change twoClassOfs ε 0 <
            planeHeight hS ((planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)).toFun z.1) ∧
          planeHeight hS ((planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)).toFun z.1) < H₀
        rw [planeHeight_planeSlabRefl]
        change ε < _ at h1
        change (0 : ℤ) < _ ∧ _
        omega) (hf D)
  rw [map_mul, Pi.mul_apply, Subalgebra.coe_mul,
    gaugeAut_apply_diagMinus_of_lt hS (le_of_isSection hSec)
      (dvd_sub_of_mem_diagTorus a p c) (by rw [hs]; change (1 : ℤ) ≤ 1 + 0; omega)
      (by rw [hs]; omega) hinj.1 (hΘs _) hΘ,
    coe_gaugeAut_apply_diagMinus_of_last hS (le_of_isSection hSec)
      (dvd_sub_of_mem_diagTorus a p c) (by rw [hs']; change (2 : ℤ) ≤ 1 + 2 * b + ε; omega)
      (by rw [hs']; omega) hinj.2 (hG A z), hΘ]

end MinusArray

/-! ### The observable of `C(2k)` across `ℓ₋` as a gauged product -/

section MinusCubic

variable {n k : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ cubicTorus (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0)
  (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))] (r : ℝ) [DecidableEq (PlaneCylinder S)]
  {Sp : Type*} [Fintype Sp] [DecidableEq Sp]
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × Sp)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal Sp o H)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) × SignedPerm (Fin 3)) × Sp)]
  {b ε H₀ H₁ : ℤ} (hb : 2 ≤ b) (hε : 0 ≤ ε) (hk : (k : ℤ) = 2 * b + ε)
  (hoH : twoClassOfs ε 0 + H₁ = 2 * (b + ε)) (hHo : H₀ + twoClassOfs ε 1 = 2 * (b + ε))

omit [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))] [DecidableEq (PlaneCylinder S)] in
include hSec hb hε hk hoH hHo in
/-- **The placements of the two slabs of the chain at `[e₁]` on `C(2k)` are injective**
(`n = 2k`, `k = 2b + ε`, `b ≥ 2`, `ε ≥ 0`; `injOn_chamberProj_diagMinus` closed by
`n e₁ = k m + k e₊`), in the forms of the slab blocks `[0, H₀]`, `[ε, H₁]`. -/
theorem injOn_chamberProj_cubicTorus_diagMinus_slabs (hn : n = 2 * k) :
    Set.InjOn (chamberProj (planeProj (le_of_isSection hSec))
        (planeCylinderHom S (Pi.single 0 1)))
        (stdChamberBlock (planeHeight hS) diagMinusNormal (twoClassOfs ε 0) H₀) ∧
      Set.InjOn (chamberProj (planeProj (le_of_isSection hSec))
        (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal))
        (stdChamberBlock (planeHeight hS) diagMinusNormal (twoClassOfs ε 1) H₁) := by
  have hnk : (n : ℤ) = 2 * (k : ℤ) := by rw [hn]; push_cast; ring
  have hH₀ : H₀ = 2 * b + ε := by have h := hHo; change H₀ + ε = _ at h; omega
  have hH₁ : H₁ = 2 * (b + ε) := by have h := hoH; change 0 + H₁ = _ at h; omega
  have hd : planeHeight hS (planeCylinderHom S ![(k : ℤ), k, 0]) = 0 := by
    rw [planeHeight_planeCylinderHom_diagMinus]
    simp
  have hclC := closing_cubicTorus_diagMinus (k : ℤ)
  rw [← hnk] at hclC
  have hgC : planeCylinderHom S ![(n : ℤ), 0, 0] =
      (2 * b + ε) • planeCylinderHom S diagMinusNormal + planeCylinderHom S ![(k : ℤ), k, 0] := by
    rw [← map_zsmul, ← map_add]
    congr 1
    funext i
    fin_cases i <;> simp [diagMinusNormal] <;> omega
  have hinj := injOn_chamberProj_diagMinus hS (le_of_isSection hSec)
    (planeCylinderHom S (Pi.single 0 1)) hb hε hd (fun v hv h0 ↦ (hSec v).2 ⟨hv, h0⟩)
    hclC.1 hclC.2 hgC
  refine ⟨?_, ?_⟩
  · have h := hinj 0
    rw [chainHeight_diagMinusChain_zero] at h
    rw [show H₀ = 2 * b + twoClassOfs ε (twoClass (0 : Fin (0 + 2)).succ) from hH₀]
    exact h
  · have h := hinj 1
    rw [chainHeight_diagMinusChain_one hS _ _ _ hd] at h
    rw [show H₁ = 2 * (b + ε) + twoClassOfs ε (twoClass (1 : Fin (0 + 2)).succ) from
      hH₁.trans (add_zero _).symm]
    exact h

include hSec hb hε hk hoH hHo in
/-- **The observable of `C(2k)` across `ℓ₋` is the seam gauge of the product of the two placed
slab insertions** (the observable `Φ` of `norm_chamberFunctional_cubicTorus_diagMinus_sq_le`): for
`n = 2k`, `k = 2b + ε`, `b ≥ 2`, `ε ≥ 0`, `G₀` placing `f₀` on the first slab `[0, H₀]` of the
two-class chain at `[e₁]` (`f₀` supported in the open slab) and `G₁` placing `f₁` on the second
slab `[ε, H₁]` at `[e₁] + b m`, `g · (G₀ · G₁)` is `f₀` placed at `[e₁]` times `f₁` with the seam
gauge `planeSeamGauge hS (H₁ - 1)` placed at `[e₁] + b m`, `g = -1` on `ℓ₋ ≡ 0, 1 (mod n)`
(`gaugeAut_apply_diagMinus_of_lt`, `coe_gaugeAut_apply_diagMinus_of_last`; the placements are
injective on `C(2k)` closed by `n e₁ = k m + k e₊`, `injOn_chamberProj_diagMinus`). -/
theorem coe_gaugeAut_mul_apply_cubicTorus_diagMinus (hn : n = 2 * k)
    {f₀ : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (twoClassOfs ε 0) H₀ → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
        Sp (twoClassOfs ε 0) H₀ ×ₗ Fin 2 → ℂ)}
    (hf₀ : ∀ D, f₀ D ∈ supportAlg ℂ {y : chainBlockSite (planeHeight hS) diagMinusNormal Sp
      (twoClassOfs ε 0) H₀ | twoClassOfs ε 0 < planeHeight hS y.1.1.1 ∧
        planeHeight hS y.1.1.1 < H₀})
    {f₁ : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      (twoClassOfs ε 1) H₁ → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
        Sp (twoClassOfs ε 1) H₁ ×ₗ Fin 2 → ℂ)}
    {G₀ G₁ : ConfigEven Sp (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) r}
    (hG₀ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (Pi.single i 1))
        (1 + 1)),
      (G₀ ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ)))
        (Pi.single i 1)) r 1) : ExteriorAlgebra ℂ _) =
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp (twoClassOfs ε 0)
            H₀ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1)) y.1.1, y.1.2)))
          (f₀ (readSlab (planeProj (le_of_isSection hSec))
            (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
            (planeCylinderHom S (Pi.single 0 1)) (twoClassOfs ε 0) H₀ (A, z))))
    (hG₁ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (Pi.single i 1))
        (1 + 1)),
      (G₁ ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ)))
        (Pi.single i 1)) r 1) : ExteriorAlgebra ℂ _) =
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp (twoClassOfs ε 1)
            H₁ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal) y.1.1,
                y.1.2)))
          (f₁ (readSlab (planeProj (le_of_isSection hSec))
            (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
            (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal)
            (twoClassOfs ε 1) H₁ (A, z))))
    (A : CubicalCell ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) (Fin 3) 1 → ℝ)
    (z : cocycles ℤ (fun i ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (Pi.single i 1))
      (1 + 1)) :
    (gaugeAut Sp (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) r
        (diagLevelGauge (cubicTorus_dvd_sub hn)
          fun w ↦ if w = 0 ∨ w = 1 then (-1 : Circle) else 1) (G₀ * G₁)
        ((A, z) : Configuration (fun i ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ)))
          (Pi.single i 1)) r 1) : ExteriorAlgebra ℂ _) =
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp (twoClassOfs ε 0)
            H₀ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1)) y.1.1, y.1.2)))
          (f₀ (readSlab (planeProj (le_of_isSection hSec))
            (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
            (planeCylinderHom S (Pi.single 0 1)) (twoClassOfs ε 0) H₀ (A, z))) *
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp (twoClassOfs ε 1)
            H₁ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal) y.1.1,
                y.1.2)))
          (ExteriorAlgebra.map (pairMap
            (diagonal fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) y.1.1.1 : ℂ))
            (diagonal fun y : chainBlockSite (planeHeight hS) diagMinusNormal Sp
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) y.1.1.1 : ℂ)))
            (f₁ (readSlab (planeProj (le_of_isSection hSec))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal)
              (twoClassOfs ε 1) H₁ (A, z)))) := by
  have hs : planeHeight hS (planeCylinderHom S (Pi.single 0 1)) = 1 :=
    planeHeight_single_diagMinus hS 0
  have hs' : planeHeight hS (planeCylinderHom S (Pi.single 0 1) +
      b • planeCylinderHom S diagMinusNormal) = 1 + 2 * b := by
    rw [map_add, hs, planeHeight_zsmul_diagMinusNormal]
  have hH₀ : H₀ = 2 * b + ε := by have h := hHo; change H₀ + ε = _ at h; omega
  have hH₁ : H₁ = 2 * (b + ε) := by have h := hoH; change 0 + H₁ = _ at h; omega
  have hinj := injOn_chamberProj_cubicTorus_diagMinus_slabs hSec hS hb hε hk hoH hHo hn
  rw [map_mul, Pi.mul_apply, Subalgebra.coe_mul,
    gaugeAut_apply_diagMinus_of_lt hS (le_of_isSection hSec)
      (cubicTorus_dvd_sub hn) (by rw [hs]; change (1 : ℤ) ≤ 1 + 0; omega)
      (by rw [hs]; omega) hinj.1 (hf₀ _) (hG₀ A z),
    coe_gaugeAut_apply_diagMinus_of_last hS (le_of_isSection hSec)
      (cubicTorus_dvd_sub hn) (by rw [hs']; change (2 : ℤ) ≤ 1 + 2 * b + ε; omega)
      (by rw [hs']; omega) hinj.2 (hG₁ A z), hG₀ A z]

end MinusCubic

/-! ### Moving a diagonal mirror by a translation -/

section MinusMirrorShift

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)]
  {τ σ : Fin (n + 1)} (hτσ : τ ≠ σ) {m : ℕ} [NeZero m]
  (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
  (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

open Classical in
/-- **Moving a diagonal mirror by a translation** ([QED3] QED3.tex 31a47c5 L2005: `θ_{c'} =
τ_v θ_c`): the reflection of the even insertions in `x_τ - x_σ = k + d` is the reflection in
`x_τ - x_σ = k` followed by the translation by `d (e_τ - e_σ)` (the diagonal analog of
`MirrorHeight.cubicCoord_reflectAut_add`; `reflect_eq_reflect_pullbackConfig_translate`,
`LatticeReflection.grassmannReflect_eq_map_siteRelabel_grassmannReflect`). -/
theorem _root_.AffineSignedPerm.diagReflectAutAt_add (k d : ℤ) :
    diagReflectAutAt hτσ hmem hdvd (r := r) hγ hγγ (k + d) =
      shiftAut (QuotientAddGroup.mk' Γ (d • (Pi.single τ 1 - Pi.single σ 1))) *
        diagReflectAutAt hτσ hmem hdvd (r := r) hγ hγγ k := by
  have hto (x : (Fin (n + 1) → ℤ) ⧸ Γ) :
      (MirrorHeight.diagonalOf hτσ m hmem hdvd (k + d)).toChamberSplit.refl.toFun x =
        (MirrorHeight.diagonalOf hτσ m hmem hdvd k).toChamberSplit.refl.toFun x +
          QuotientAddGroup.mk' Γ (d • (Pi.single τ 1 - Pi.single σ 1)) := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective Γ x
    rw [← mk'_smul_ofIsometry_swap_eq_diagonalOf, ← mk'_smul_ofIsometry_swap_eq_diagonalOf,
      ← map_add]
    refine congrArg _ (funext fun i ↦ ?_)
    simp only [ofIsometry_smul, isometry_apply, Pi.add_apply, add_smul]
    ring
  have hP (y : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) :
      chamberReflect (MirrorHeight.diagonalOf hτσ m hmem hdvd (k + d)).toChamberSplit.refl y =
        siteShift (QuotientAddGroup.mk' Γ (d • (Pi.single τ 1 - Pi.single σ 1)))
          (chamberReflect (MirrorHeight.diagonalOf hτσ m hmem hdvd k).toChamberSplit.refl y) := by
    rw [siteShift_apply]
    exact Prod.ext (hto y.1) rfl
  refine MulEquiv.ext fun G ↦ funext fun x ↦ Subtype.ext ?_
  simp only [MulAut.mul_apply, LatticeReflection.reflectAut_apply, shiftAut_apply,
    LatticeReflection.reflectFun, shiftFun]
  rw [reflect_eq_reflect_pullbackConfig_translate hto rfl rfl,
    LatticeReflection.grassmannReflect_eq_map_siteRelabel_grassmannReflect _ γ hP]
  rfl

end MinusMirrorShift

/-! ### The wall reflections of `ℓ₋` of the frame as diagonal mirrors -/

section MinusFrameWall

variable (a b m : ℕ) {site oddMinus : Bool} {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))] [NeZero a] [NeZero b] [NeZero m]

omit [NeZero b] [NeZero m] in
open Classical in
/-- **A diagonal mirror of `D(a, b, 2m)` moves the translations through it**:
`Θ_k T_y = T_{R y} Θ_k`, `R y = (y₁, y₀, y₂)`
(`LatticeReflection.reflectAut_mul_shiftAut_mul_reflectAut`, `signedPerm_diagonalOf_smul`). -/
theorem diagReflectAutAt_mul_shiftAut_diagTorus (k : ℤ) (y : Fin 3 → ℤ) :
    diagReflectAutAt (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) (r := r) hγ hγγ k *
        shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) y) =
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) ![y 1, y 0, y 2]) *
        diagReflectAutAt (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
          (dvd_sub_of_mem_diagTorus a b (2 * m)) (r := r) hγ hγγ k := by
  have h3 := LatticeReflection.reflectAut_mul_shiftAut_mul_reflectAut
    (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
      (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
        k).toChamberSplit.refl (r := r) (s := s)
    (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
      (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
        k).toChamberSplit.normal_dvd hγ hγγ y
  rw [signedPerm_diagonalOf_smul] at h3
  have h2 := LatticeReflection.reflectAut_mul_self (r := r) (s := s)
    (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
      (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
        k).toChamberSplit.refl
    (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
      (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
        k).toChamberSplit.normal_dvd hγ hγγ
  rw [← h3, mul_assoc, h2, mul_one]

open Classical in
/-- **The two wall reflections of `ℓ₋` of the frame compose to a translation by two widths**: for
`v₀₀ - v₀₁ = H`, `Θ₀ Θ₁ = T_{-H (e₀ - e₁)}` (`Θ₁ = T_{H (e₀ - e₁)} Θ₀`,
`diagTorusFrameReflectOne_eq_shiftAut_mul`; `diagReflectAutAt_mul_shiftAut_diagTorus`). -/
theorem diagTorusFrameReflect_zero_mul_reflectOne (v : Fin 3 → Fin 3 → ℤ) {H : ℤ}
    (hv : v 0 0 - v 0 1 = H) :
    diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 0 *
        diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 0 =
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        ((-H) • (Pi.single 0 1 - Pi.single 1 1))) := by
  have hΘ : diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 0 =
      diagReflectAutAt (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) (r := r) hγ hγγ
        (bif oddMinus then -1 else 0) := rfl
  have hv3 : (![(![![v 0 0 - v 0 1, v 0 1 - v 0 0, 0], ![v 0 0 + v 0 1, v 0 0 + v 0 1, 0],
      ![0, 0, 2 * v 0 2]] : Fin 3 → Fin 3 → ℤ) 0 1, (![![v 0 0 - v 0 1, v 0 1 - v 0 0, 0],
        ![v 0 0 + v 0 1, v 0 0 + v 0 1, 0], ![0, 0, 2 * v 0 2]] : Fin 3 → Fin 3 → ℤ) 0 0,
      (![![v 0 0 - v 0 1, v 0 1 - v 0 0, 0], ![v 0 0 + v 0 1, v 0 0 + v 0 1, 0],
        ![0, 0, 2 * v 0 2]] : Fin 3 → Fin 3 → ℤ) 0 2] : Fin 3 → ℤ) =
      (-H) • (Pi.single 0 1 - Pi.single 1 1) := by
    funext j
    fin_cases j <;> simp [← hv]
  rw [diagTorusFrameReflectOne_eq_shiftAut_mul (site := site) (oddMinus := oddMinus)
      a b m r hγ hγγ v 0, ← mul_assoc, hΘ, diagReflectAutAt_mul_shiftAut_diagTorus, mul_assoc,
    ← hΘ, diagTorusFrameReflectOf_mul_self a b m r hγ hγγ (site := site) (oddMinus := oddMinus) 0,
    mul_one, hv3]

open Classical in
/-- **The wall reflections of `ℓ₋` of the frame are diagonal mirrors**: for `v₀₀ - v₀₁ = H`, the
reflection in the wall `w` of the frame of `D(a, b, 2m)` (walls `ℓ₋ = o₋ + H j`, `o₋ = -1`
(`oddMinus`) or `0`) is the mirror `x₀ - x₁ = o₋ + w H`
(`MeasureTheory.GibbsMeasure.wallReflect`, `diagTorusFrameReflect_zero_mul_reflectOne`,
`AffineSignedPerm.diagReflectAutAt_add`). -/
theorem wallReflect_diagTorusFrame_zero (v : Fin 3 → Fin 3 → ℤ) {H : ℤ}
    (hv : v 0 0 - v 0 1 = H) (w : ℤ) :
    MeasureTheory.GibbsMeasure.wallReflect
        (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 0)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 0) w =
      diagReflectAutAt (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) (r := r) hγ hγγ
        ((bif oddMinus then -1 else 0) + w * H) := by
  have hΘ : diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 0 =
      diagReflectAutAt (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) (r := r) hγ hγγ
        (bif oddMinus then -1 else 0) := rfl
  rw [MeasureTheory.GibbsMeasure.wallReflect,
    diagTorusFrameReflect_zero_mul_reflectOne a b m r hγ hγγ v hv, ← shiftAut_zsmul,
    ← map_zsmul, smul_smul, neg_mul_neg, AffineSignedPerm.diagReflectAutAt_add, hΘ]

open Classical in
/-- **The wall reflections of `ℓ₋` of the frame, conjugated by a translation, are diagonal
mirrors** (the copies `G^{[κ']}` of QED3.tex 31a47c5 L2023–2030 in the direction `ℓ₋`): for
`v₀₀ - v₀₁ = H` (the translation `V₀` moves the walls of `ℓ₋` by `H`), the reflection in the wall
`w` of the frame of `D(a, b, 2m)`, conjugated by `T_{-x}`, is the mirror
`x₀ - x₁ = o₋ + w H + x₀ - x₁` (`wallReflect_diagTorusFrame_zero`,
`diagReflectAutAt_mul_shiftAut_diagTorus`, `AffineSignedPerm.diagReflectAutAt_add`). -/
theorem conj_wallReflect_diagTorusFrame_zero (v : Fin 3 → Fin 3 → ℤ) {H : ℤ}
    (hv : v 0 0 - v 0 1 = H) (x : Fin 3 → ℤ) (w : ℤ) :
    (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-x)))⁻¹ *
        MeasureTheory.GibbsMeasure.wallReflect
          (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 0)
          (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 0) w *
        shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-x)) =
      diagReflectAutAt (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) (r := r) hγ hγγ
        ((bif oddMinus then -1 else 0) + w * H + (x 0 - x 1)) := by
  have hv3 : x + ![(-x) 1, (-x) 0, (-x) 2] = (x 0 - x 1) • (Pi.single 0 1 - Pi.single 1 1) := by
    funext j
    fin_cases j <;> simp <;> ring
  rw [wallReflect_diagTorusFrame_zero a b m r hγ hγγ v hv, shiftAut_inv_mk a b m r (-x),
    neg_neg, mul_assoc, diagReflectAutAt_mul_shiftAut_diagTorus, ← mul_assoc, shiftAut_mul,
    ← (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))).map_add, hv3,
    AffineSignedPerm.diagReflectAutAt_add (k := (bif oddMinus then -1 else 0) + w * H)
      (d := x 0 - x 1)]

end MinusFrameWall

/-! ### The fold of a mirror copy across `ℓ₋` -/

section MinusFoldCopy

open MeasureTheory.GibbsMeasure (cellMove)

variable (a b m : ℕ) {site oddMinus : Bool} {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))] [NeZero a] [NeZero b] [NeZero m]

open Classical in
/-- **The mirror copy across `ℓ₋` is the conjugated move of the frame**: the reflection in
`x₀ - x₁ = o₋ + w H + x₀ - x₁` is the conjugated wall copy from the layer `j` to its mirror
`κ₀ = 2w - 1 - j`, the move of the cell `κ[0 ↦ j]` to the cell `κ`
(`conj_wallReflect_diagTorusFrame_zero`, `MeasureTheory.GibbsMeasure.wallReflect_eq_wallCopy`,
`MeasureTheory.GibbsMeasure.wallCopy_self` in the other directions). -/
theorem diagReflectAutAt_eq_cellMove_conj_wallCopy {N : Fin 3 → ℕ} (v : Fin 3 → Fin 3 → ℤ)
    {H : ℤ} (hv : v 0 0 - v 0 1 = H) (x : Fin 3 → ℤ) {w : ℤ} (κ : ∀ μ, Fin (2 * N μ + 2))
    (j : Fin (2 * N 0 + 2)) (hj : ((κ 0 : ℕ) : ℤ) = 2 * w - 1 - (j : ℕ))
    (y : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
    diagReflectAutAt (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) (r := r) hγ hγγ
        ((bif oddMinus then -1 else 0) + w * H + (x 0 - x 1)) y =
      cellMove (fun c j i z ↦
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-x))).symm
          (MeasureTheory.GibbsMeasure.wallCopy
            (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ)
            ((i : ℕ) : ℤ)
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-x)) z)))
        (Function.update κ 0 j) y κ := by
  rw [← conj_wallReflect_diagTorusFrame_zero (site := site) (oddMinus := oddMinus) a b m r hγ hγγ
      v hv x w,
    MeasureTheory.GibbsMeasure.wallReflect_eq_wallCopy _ _ w ((j : ℕ) : ℤ), ← hj]
  simp [cellMove, Fin.foldl_succ, MeasureTheory.GibbsMeasure.wallCopy_self, MulAut.inv_apply]

open Classical in
/-- **The fold of the mirror copy across `ℓ₋` is the fold of the original** ([QED3] QED3.tex
31a47c5 L2025–2041: exactly one element of the reflection group carries a cell to another, so
`Fold_𝕋 G^{[κ]} = Fold_𝕋 G`): the conjugated folds from the cell `κ` of the reflection of `y` in
`x₀ - x₁ = o₋ + w H + x₀ - x₁` are the conjugated folds of `y` from the cell `κ[0 ↦ j]`,
`κ₀ = 2w - 1 - j` (`diagReflectAutAt_eq_cellMove_conj_wallCopy`,
`MeasureTheory.GibbsMeasure.map_cellMove_conj`, `cellMove_cellMove_wallCopy_diagTorusFrame`). -/
theorem cellMove_conj_wallCopy_diagReflectAutAt {N : Fin 3 → ℕ} (v : Fin 3 → Fin 3 → ℤ)
    {H : ℤ} (hv : v 0 0 - v 0 1 = H) (x : Fin 3 → ℤ) {w : ℤ} (κ κ' : ∀ μ, Fin (2 * N μ + 2))
    (j : Fin (2 * N 0 + 2)) (hj : ((κ 0 : ℕ) : ℤ) = 2 * w - 1 - (j : ℕ))
    (y : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
    cellMove (fun c j i z ↦
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-x))).symm
          (MeasureTheory.GibbsMeasure.wallCopy
            (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ)
            ((i : ℕ) : ℤ)
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-x)) z))) κ
        (diagReflectAutAt (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
          (dvd_sub_of_mem_diagTorus a b (2 * m)) (r := r) hγ hγγ
          ((bif oddMinus then -1 else 0) + w * H + (x 0 - x 1)) y) κ' =
      cellMove (fun c j i z ↦
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-x))).symm
          (MeasureTheory.GibbsMeasure.wallCopy
            (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ)
            ((i : ℕ) : ℤ)
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-x)) z)))
        (Function.update κ 0 j) y κ' := by
  rw [diagReflectAutAt_eq_cellMove_conj_wallCopy (site := site) (oddMinus := oddMinus) a b m r hγ
    hγγ v hv x κ j hj y]
  refine (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-x))).injective ?_
  have hθ := fun (κ₀ κ₁ : ∀ μ, Fin (2 * N μ + 2))
      (g : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) ↦
    MeasureTheory.GibbsMeasure.map_cellMove_conj
      (fun c (j i : Fin (2 * N c + 2)) z ↦ MeasureTheory.GibbsMeasure.wallCopy
        (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ)
        ((i : ℕ) : ℤ) z)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-x))) κ₀ κ₁ g
  rw [hθ, hθ, hθ]
  exact cellMove_cellMove_wallCopy_diagTorusFrame (site := site) (oddMinus := oddMinus)
    (N := fun μ ↦ N μ + 1) a b m r hγ hγγ v _ κ κ' _

end MinusFoldCopy

/-! ### The fold of one slab across `ℓ₋` on `D'(n/2, n, n)` -/

section MinusPrimeFold

open MeasureTheory.GibbsMeasure (cellMove)
open Matrix (fromBlocks fromBlocks_neg_anticomm pauli pauli_mul_add_pauli_mul)

/-- **A product over the brick of a folded family is the square of the product over the first
slab**: if `G κ = Y κ` on the layers `κ₀ ≤ N₀`, `G κ = T (Y κ̄)` above, `κ̄ = κ[0 ↦ 2N₀ + 1 - κ₀]`,
and `Φ κ (T y) = Φ κ̄ y` there, then `∏_κ Φ κ (G κ) = (∏_{κ₀ ≤ N₀} Φ κ (Y κ))²`
(`prod_eq_prod_halfLayer`, `Fin.revPerm`). -/
theorem prod_eq_sq_prod_halfLayer_of_rev {A M : Type*} [CommMonoid M] {N : Fin 3 → ℕ}
    (Φ : (∀ μ, Fin (2 * N μ + 2)) → A → M) (T : A → A) (G Y : (∀ μ, Fin (2 * N μ + 2)) → A)
    (h0 : ∀ κ, (κ 0 : ℕ) ≤ N 0 → G κ = Y κ)
    (h1 : ∀ κ, ¬ (κ 0 : ℕ) ≤ N 0 → G κ = T (Y (Function.update κ 0 (κ 0).rev)))
    (hT : ∀ κ y, ¬ (κ 0 : ℕ) ≤ N 0 → Φ κ (T y) = Φ (Function.update κ 0 (κ 0).rev) y) :
    ∏ κ, Φ κ (G κ) =
      (∏ x : Fin (N 0 + 1) × (∀ i : Fin 2, Fin (2 * N ((0 : Fin 3).succAbove i) + 2)),
        Φ (Fin.insertNth 0 (halfLayer 0 x.1) x.2) (Y (Fin.insertNth 0 (halfLayer 0 x.1) x.2))) ^
        2 := by
  rw [prod_eq_prod_halfLayer 0 (fun κ ↦ Φ κ (G κ)), Fin.prod_univ_two, sq]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun x _ ↦ ?_) ?_
  · have hc : ((Fin.insertNth 0 (halfLayer 0 x.1) x.2 : ∀ μ, Fin (2 * N μ + 2)) 0 : ℕ) ≤ N 0 := by
      rw [Fin.insertNth_apply_same, halfLayer_val]
      have := x.1.isLt
      simp only [Fin.val_zero, mul_zero, zero_add]
      omega
    rw [h0 _ hc]
  · refine Fintype.prod_equiv (Fin.revPerm.prodCongr (Equiv.refl _)) _ _ fun x ↦ ?_
    have hc : ¬ ((Fin.insertNth 0 (halfLayer 1 x.1) x.2 : ∀ μ, Fin (2 * N μ + 2)) 0 : ℕ) ≤
        N 0 := by
      rw [Fin.insertNth_apply_same, halfLayer_val]
      simp only [Fin.val_one, mul_one]
      omega
    have he : Function.update (Fin.insertNth 0 (halfLayer 1 x.1) x.2 : ∀ μ, Fin (2 * N μ + 2)) 0
        ((Fin.insertNth 0 (halfLayer 1 x.1) x.2 : ∀ μ, Fin (2 * N μ + 2)) 0).rev =
        Fin.insertNth 0 (halfLayer 0 x.1.rev) x.2 := by
      rw [Fin.insertNth_apply_same, Fin.update_insertNth]
      congr 1
      ext
      rw [Fin.val_rev, halfLayer_val, halfLayer_val, Fin.val_rev]
      have := x.1.isLt
      simp only [Fin.val_zero, Fin.val_one, mul_zero, mul_one, zero_add]
      omega
    rw [h1 _ hc, hT _ _ hc, he]
    rfl

variable {site oddMinus : Bool}

open Classical in
/-- **The folds of the copies across the wall `ℓ₋ = m + 1` are the folds of the originals**: for
the cells of width `h` at the doubled offsets `O = (2, O₁, O₂)` of the kind `(site, oddMinus)`
moved by `u`, `m = (k + 1) h`, the mirror `ℓ₋ = m + 1` between the two slabs is the wall `k + 1`
of the frame conjugated by `T_{-(u + e)}`, so the conjugated folds from the cell `κ` of
`Θ_{m + 1} y` are those of `y` from `κ̄ = κ[0 ↦ 2k + 1 - κ₀]`
(`cellMove_conj_wallCopy_diagReflectAutAt`). -/
theorem prod_cellMove_conj_wallCopy_diagReflectAutAt_succ {m H k : ℕ} (hm : m = (k + 1) * H)
    [NeZero m] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))]
    (r : ℝ) (u : Fin 3 → ℤ) {O : Fin 3 → ℤ} (hO : ∀ i, O i =
        ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i + 2 * dotInt (diagFrame i)
        u) (hO₀ : O 0 = 2) (κ : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2))
    (y : ConfigEven (Fin 2 ⊕ Fin 2)
      (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r) :
    ∏ κ', cellMove (fun c j i x ↦
        (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ)) (-(u +
              (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))).symm
        (MeasureTheory.GibbsMeasure.wallCopy
          (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
            (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
          (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r
            isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
            ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
          ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
          (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
            ((2 * m : ℕ) : ℤ)) (-(u +
                (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))) x))) κ
      (diagReflectAutAt (Γ := diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (m := m)
        (by decide) (smul_diagonal_mem_diagTorus m (2 * m) (2 * m))
        (dvd_sub_of_mem_diagTorus m (2 * m) (2 * m)) (r := r) isHermitian_fromBlocks_pauli
        (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) ((m : ℤ) + 1) y) κ' =
      ∏ κ', cellMove (fun c j i x ↦
        (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ)) (-(u +
              (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))).symm
        (MeasureTheory.GibbsMeasure.wallCopy
          (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
            (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
          (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r
            isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
            ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
          ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
          (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
            ((2 * m : ℕ) : ℤ)) (-(u +
                (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))) x)))
        (Function.update κ 0 (κ 0).rev) y κ' := by
  have hw' : ((m : ℤ) + 1) = (bif oddMinus then -1 else 0) + ((k : ℤ) + 1) * (H : ℤ) +
      ((u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)) 0 -
        (u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)) 1) := by
    have h := hO 0
    rw [hO₀] at h
    rw [hm]
    push_cast
    cases oddMinus <;> simp [dotInt_diagFrame_zero] at h ⊢ <;> linarith
  rw [hw']
  exact Finset.prod_congr rfl fun κ' _ ↦ cellMove_conj_wallCopy_diagReflectAutAt
    (site := site) (oddMinus := oddMinus) m (2 * m) m r isHermitian_fromBlocks_pauli
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) (H := (H : ℤ)) (w := (k : ℤ) + 1) _
    (by simp) _ κ κ' (κ 0).rev
    (by have := (κ 0).isLt; rw [Fin.val_rev]; simp only [Matrix.cons_val_zero] at *; omega) y

open Classical in
open scoped ComplexOrder in
/-- **The fold of one slab across `ℓ₋` on `D'(n/2, n, n)`: the source's chessboard bound of the
array of one slab** (a step of the proof of [QED3, eq:slab-chessboard-diagonal], QED3.tex
31a47c5 L2081–2084: the array "obtained by retaining one layer and reflecting it throughout the
straightened torus", with the copies `G^{[κ']}` of L2025–2030, for the operation
`C(n) → D'(n/2, n, n)` along `ℓ₋` of L2133–2141; reduction, the cubic source corollary is in
`DiagonalMinusChessboard`): for `n = 2m`, `m = (k + 1) h`, the
open cells `Q_κ` of width `h` at the admissible doubled offsets `O = (2, O₁, O₂)` of the kind
`(site, oddMinus)` moved by `u`, the brick of `eq:slab-chessboard-diagonal` and `F_κ ∈ 𝒜(Q_κ)`,
the product `Y` of the evaluated cells of the first slab (`κ₀ ≤ k`) and its reflection `Θ Y` in
the wall `ℓ₋ = m + 1` between the slabs satisfy

  `|Z_{D'}[Y · Θ Y]| ≤ (∏_{κ₀ ≤ k} ‖G_κ‖_{D(n/2, n, n)})²`,

on the backgrounds of `norm_chamberFunctional_diagTorusPrime_translate_le_prod_wallCopy` (the
left side `τ_{-u}^* τ_{D'}`): `Y · Θ Y` is the product over the brick of the folded family
(`mul_diagReflectAutAt_eq_prod_diagMinusFold`, admissible cell by cell), bounded by the chessboard
estimate at `D'` (`norm_chamberFunctional_diagTorusPrime_translate_le_prod_wallCopy`), and the
fold of each copy `Θ G_{κ̄}` is the fold of `G_{κ̄}` (`diagReflectAutAt_quotRead`,
`cellMove_conj_wallCopy_diagReflectAutAt`, `prod_eq_sq_prod_halfLayer_of_rev`). -/
theorem norm_chamberFunctional_diagTorusPrime_mul_diagReflectAutAt_le {m H k : ℕ}
    (hH : 0 < H) (hm : m = (k + 1) * H) (hm1 : 1 < m) [NeZero m]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))] (r : ℝ)
    [Fact (0 < r)]
    [LinearOrder ((PlaneCylinder (planeSection (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) diagPlusNormal) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (u : Fin 3 → ℤ)
    {O : Fin 3 → ℤ} (hO : ∀ i, O i =
        ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i + 2 * dotInt (diagFrame i)
        u) (hO₀ : O 0 = 2)
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
    ((‖chamberFunctional (QuotientAddGroup.mk'
          (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
            ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (-u)))
          (diagTorusBackground m (2 * m) (2 * m) 1 0 1)) r
        (fun q ↦ (((∏ x : Fin ((![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 + 1) ×
            (∀ i : Fin 2, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
            fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ))) r (F (Fin.insertNth 0 (halfLayer 0 x.1) x.2)) q,
              quotRead_mem_even (hF _) _ q⟩ : ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
                (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r) *
          diagReflectAutAt (Γ := diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (m := m)
            (by decide) (smul_diagonal_mem_diagTorus m (2 * m) (2 * m))
            (dvd_sub_of_mem_diagTorus m (2 * m) (2 * m)) (r := r) isHermitian_fromBlocks_pauli
            (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) ((m : ℤ) + 1)
            (∏ x : Fin ((![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 + 1) ×
              (∀ i : Fin 2,
                Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
              fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ))) r (F (Fin.insertNth 0 (halfLayer 0 x.1) x.2)) q,
                quotRead_mem_even (hF _) _ q⟩)) q : _))‖ : ℝ) : ℂ) ≤
      (∏ x : Fin ((![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 + 1) ×
          (∀ i : Fin 2, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
        chamberFunctional (QuotientAddGroup.mk'
              (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
            (pullbackLinkField (LatticeIsometry.translate
              (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
              (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
                (-(u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))))
              (diagTorusBackground m (2 * m) (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
            (fun c j i x ↦
              (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ)) (-(u +
                    (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))).symm
              (MeasureTheory.GibbsMeasure.wallCopy
                (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                  (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
                (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r
                  isHermitian_fromBlocks_pauli
                      (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
                  ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
                ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
                (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                  ((2 * m : ℕ) : ℤ)) (-(u +
                      (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))) x)))
              (Fin.insertNth 0 (halfLayer 0 x.1) x.2 :
                ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2))
              (fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ))) r (F (Fin.insertNth 0 (halfLayer 0 x.1) x.2)) q,
                quotRead_mem_even (hF _) _ q⟩) κ') q : _)) ^
          (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ))) ^ 2 := by
  have hr : (0 : ℝ) < r := Fact.out
  have hk : 2 * ((m : ℤ) + 1) =
      O 0 + 2 * (H : ℤ) * ((![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 + 1) := by
    rw [hO₀, hm]
    push_cast
    ring
  rw [mul_diagReflectAutAt_eq_prod_diagMinusFold isHermitian_fromBlocks_pauli
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hr.ne' hk hF]
  refine (norm_chamberFunctional_diagTorusPrime_translate_le_prod_wallCopy (site := site)
      (oddMinus := oddMinus) hH hm hm1 r hw hρ M u hO
      (ite_mem_admissible_diagMinusFold hk hF
        (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal diagMinusNormal)))
      (fun κ q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ))) r (if (κ 0 : ℕ) ≤ (![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 then F κ else
          obsReflect (ofIsometry (Equiv.swap (0 : Fin 3) 1) 1
            (((m : ℤ) + 1) • (Pi.single 0 1 - Pi.single 1 1)))
            (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (unitNormal diagMinusNormal))
            (F (Function.update κ 0 (κ 0).rev))) q,
        quotRead_mem_even (ite_mem_admissible_diagMinusFold hk hF _ κ) _ q⟩)
      (fun _ _ ↦ rfl)).trans_eq ?_
  refine prod_eq_sq_prod_halfLayer_of_rev (fun κ y ↦ chamberFunctional (QuotientAddGroup.mk'
      (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
      (pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
        (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
          (-(u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))))
        (diagTorusBackground m (2 * m) (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
      (fun c j i x ↦
        (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ)) (-(u +
              (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))).symm
        (MeasureTheory.GibbsMeasure.wallCopy
          (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
            (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
          (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r
            isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
            ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
          ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
          (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
            ((2 * m : ℕ) : ℤ)) (-(u +
                (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))) x))) κ y κ')
        q : _)) ^ (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)))
    (diagReflectAutAt (Γ := diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (m := m)
      (by decide) (smul_diagonal_mem_diagTorus m (2 * m) (2 * m))
      (dvd_sub_of_mem_diagTorus m (2 * m) (2 * m)) (r := r) isHermitian_fromBlocks_pauli
      (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) ((m : ℤ) + 1))
    (fun κ q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ))) r (if (κ 0 : ℕ) ≤ (![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 then F κ else
        obsReflect (ofIsometry (Equiv.swap (0 : Fin 3) 1) 1
          (((m : ℤ) + 1) • (Pi.single 0 1 - Pi.single 1 1)))
          (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            (unitNormal diagMinusNormal))
          (F (Function.update κ 0 (κ 0).rev))) q,
      quotRead_mem_even (ite_mem_admissible_diagMinusFold hk hF _ κ) _ q⟩)
    (fun κ q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ))) r (F κ) q, quotRead_mem_even (hF _) _ q⟩)
    (fun κ hc ↦ funext fun q ↦ Subtype.ext (by simp only [hc, ↓reduceIte]))
    (fun κ hc ↦ (funext fun q ↦ Subtype.ext (by simp only [hc, ↓reduceIte])).trans
      (diagReflectAutAt_quotRead isHermitian_fromBlocks_pauli
        (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hr.ne' _ (hF _)).symm)
    (fun κ y _ ↦ by
      rw [prod_cellMove_conj_wallCopy_diagReflectAutAt_succ (site := site) (oddMinus := oddMinus)
        hm r u hO hO₀ κ y])

/-- **The second slab is the reflection of the first slab of the reflected family**:
`κ[0 ↦ (2N₀ + 1 - (N₀ + 1) - i)] = κ[0 ↦ (N₀ + 1) + i]` read on the layers (`halfLayer`). -/
theorem update_insertNth_halfLayer_zero_rev {N : Fin 3 → ℕ} (i : Fin (N 0 + 1))
    (x : ∀ j : Fin 2, Fin (2 * N ((0 : Fin 3).succAbove j) + 2)) :
    Function.update (Fin.insertNth 0 (halfLayer 0 i.rev) x : ∀ μ, Fin (2 * N μ + 2)) 0
        ((Fin.insertNth 0 (halfLayer 0 i.rev) x : ∀ μ, Fin (2 * N μ + 2)) 0).rev =
      Fin.insertNth 0 (halfLayer 1 i) x := by
  rw [Fin.insertNth_apply_same, Fin.update_insertNth]
  congr 1
  ext
  rw [Fin.val_rev, halfLayer_val, halfLayer_val, Fin.val_rev]
  have := i.isLt
  simp only [Fin.val_zero, Fin.val_one, mul_zero, mul_one, zero_add]
  omega

/-- **The first slab of a reflected family against the second slab of the family**: if
`G κ = T (Y κ̄)`, `κ̄ = κ[0 ↦ 2N₀ + 1 - κ₀]`, and `Φ κ (T y) = Φ κ̄ y`, then
`∏_{κ₀ ≤ N₀} Φ κ (G κ) = ∏_{κ₀ > N₀} Φ κ (Y κ)` (`update_insertNth_halfLayer_zero_rev`,
`Fin.revPerm`). -/
theorem prod_halfLayer_zero_eq_prod_halfLayer_one_of_rev {A M : Type*} [CommMonoid M]
    {N : Fin 3 → ℕ} (Φ : (∀ μ, Fin (2 * N μ + 2)) → A → M) (T : A → A)
    (G Y : (∀ μ, Fin (2 * N μ + 2)) → A)
    (h1 : ∀ κ, G κ = T (Y (Function.update κ 0 (κ 0).rev)))
    (hT : ∀ κ y, Φ κ (T y) = Φ (Function.update κ 0 (κ 0).rev) y) :
    ∏ x : Fin (N 0 + 1) × (∀ i : Fin 2, Fin (2 * N ((0 : Fin 3).succAbove i) + 2)),
        Φ (Fin.insertNth 0 (halfLayer 0 x.1) x.2) (G (Fin.insertNth 0 (halfLayer 0 x.1) x.2)) =
      ∏ x : Fin (N 0 + 1) × (∀ i : Fin 2, Fin (2 * N ((0 : Fin 3).succAbove i) + 2)),
        Φ (Fin.insertNth 0 (halfLayer 1 x.1) x.2) (Y (Fin.insertNth 0 (halfLayer 1 x.1) x.2)) := by
  refine Fintype.prod_equiv (Fin.revPerm.prodCongr (Equiv.refl _)) _ _ fun x ↦ ?_
  have he := update_insertNth_halfLayer_zero_rev (N := N) x.1.rev x.2
  rw [Fin.rev_rev] at he
  rw [h1, hT, he]
  rfl

open Classical in
open scoped ComplexOrder in
/-- **The reverse fold across `ℓ₋` on `D'(n/2, n, n)`: the source's chessboard bound of the array
of the second slab** (the reverse of
`norm_chamberFunctional_diagTorusPrime_mul_diagReflectAutAt_le`, for the fold `Ψ₁` of
`norm_chamberFunctional_cubicTorus_diagMinus_sq_le`; reduction, the cubic source corollary is in
`DiagonalMinusChessboard`): with the data of
`norm_chamberFunctional_diagTorusPrime_mul_diagReflectAutAt_le`, the product `G₁` of the
evaluated cells of the second slab (`κ₀ > k`) satisfies

  `|Z_{D'}[Θ G₁ · G₁]| ≤ (∏_{κ₀ > k} ‖G_κ‖_{D(n/2, n, n)})²`:

`Θ G₁` is the product of the first slab of the reflected family `Θ_g F_{κ̄}`
(`diagReflectAutAt_prod_quotRead`, admissible by
`obsReflect_update_rev_mem_admissible_diagMinus`), `G₁ = Θ (Θ G₁)`, and the fold of each copy is
the fold of its original (`prod_cellMove_conj_wallCopy_diagReflectAutAt_succ`). -/
theorem norm_chamberFunctional_diagTorusPrime_diagReflectAutAt_mul_le {m H k : ℕ}
    (hH : 0 < H) (hm : m = (k + 1) * H) (hm1 : 1 < m) [NeZero m]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))] (r : ℝ)
    [Fact (0 < r)]
    [LinearOrder ((PlaneCylinder (planeSection (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) diagPlusNormal) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (u : Fin 3 → ℤ)
    {O : Fin 3 → ℤ} (hO : ∀ i, O i =
        ![bif oddMinus then 0 else -2, 2, bif site then 0 else -1] i + 2 * dotInt (diagFrame i)
        u) (hO₀ : O 0 = 2)
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame O (2 * (H : ℤ)) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
    ((‖chamberFunctional (QuotientAddGroup.mk'
          (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
            ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (-u)))
          (diagTorusBackground m (2 * m) (2 * m) 1 0 1)) r
        (fun q ↦ ((diagReflectAutAt (Γ := diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
            (m := m)
            (by decide) (smul_diagonal_mem_diagTorus m (2 * m) (2 * m))
            (dvd_sub_of_mem_diagTorus m (2 * m) (2 * m)) (r := r) isHermitian_fromBlocks_pauli
            (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) ((m : ℤ) + 1)
            (∏ x : Fin ((![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 + 1) ×
              (∀ i : Fin 2,
                Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
              fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ))) r (F (Fin.insertNth 0 (halfLayer 1 x.1) x.2)) q,
                quotRead_mem_even (hF _) _ q⟩ : ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
                  (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r) * (∏ x : Fin
                      ((![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 + 1) ×
              (∀ i : Fin 2,
                Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
              fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ))) r (F (Fin.insertNth 0 (halfLayer 1 x.1) x.2)) q,
                quotRead_mem_even (hF _) _ q⟩ : ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
                  (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r)) q : _))‖ : ℝ) : ℂ) ≤
      (∏ x : Fin ((![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 + 1) ×
          (∀ i : Fin 2, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
        chamberFunctional (QuotientAddGroup.mk'
              (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
            (pullbackLinkField (LatticeIsometry.translate
              (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
              (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
                (-(u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))))
              (diagTorusBackground m (2 * m) (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
            (fun c j i x ↦
              (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ)) (-(u +
                    (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))).symm
              (MeasureTheory.GibbsMeasure.wallCopy
                (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                  (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
                (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r
                  isHermitian_fromBlocks_pauli
                      (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
                  ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
                ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
                (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                  ((2 * m : ℕ) : ℤ)) (-(u +
                      (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))) x)))
              (Fin.insertNth 0 (halfLayer 1 x.1) x.2 :
                ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2))
              (fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ))) r (F (Fin.insertNth 0 (halfLayer 1 x.1) x.2)) q,
                quotRead_mem_even (hF _) _ q⟩) κ') q : _)) ^
          (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ))) ^ 2 := by
  have hr : (0 : ℝ) < r := Fact.out
  have hk : 2 * ((m : ℤ) + 1) =
      O 0 + 2 * (H : ℤ) * ((![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 + 1) := by
    rw [hO₀, hm]
    push_cast
    ring
  have hF' := obsReflect_update_rev_mem_admissible_diagMinus hk hF (spinMatrix (fun μ ↦ fromBlocks
      (pauli μ) 0 0 (-pauli μ)) (unitNormal diagMinusNormal))
  -- `Θ G₁` is the first slab of the reflected family
  have hY : diagReflectAutAt (Γ := diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (m := m)
            (by decide) (smul_diagonal_mem_diagTorus m (2 * m) (2 * m))
            (dvd_sub_of_mem_diagTorus m (2 * m) (2 * m)) (r := r) isHermitian_fromBlocks_pauli
            (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) ((m : ℤ) + 1) (∏ x : Fin
                ((![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 + 1) ×
              (∀ i : Fin 2,
                Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
              fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ))) r (F (Fin.insertNth 0 (halfLayer 1 x.1) x.2)) q,
                quotRead_mem_even (hF _) _ q⟩ : ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
                  (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r) =
      ∏ x : Fin ((![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 + 1) ×
        (∀ i : Fin 2, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
        fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
          ((2 * m : ℕ) : ℤ))) r (obsReflect (ofIsometry (Equiv.swap (0 : Fin 3) 1) 1
            (((m : ℤ) + 1) • (Pi.single 0 1 - Pi.single 1 1))) (spinMatrix (fun μ ↦ fromBlocks
                (pauli μ) 0 0 (-pauli μ)) (unitNormal diagMinusNormal))
            (F (Function.update (Fin.insertNth 0 (halfLayer 0 x.1) x.2 :
              ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) 0
              ((Fin.insertNth 0 (halfLayer 0 x.1) x.2 :
                ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) 0).rev))) q,
          quotRead_mem_even (hF' _) _ q⟩ := by
    rw [diagReflectAutAt_prod_quotRead isHermitian_fromBlocks_pauli
      (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hr.ne' _ Finset.univ (fun _ ↦ hF _)]
    refine Fintype.prod_equiv (Fin.revPerm.prodCongr (Equiv.refl _)) _ _ fun x ↦ ?_
    refine funext fun q ↦ Subtype.ext ?_
    change _ = quotRead _ r (obsReflect _ _ (F (Function.update (Fin.insertNth 0
      (halfLayer 0 x.1.rev) x.2 : ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) 0
      ((Fin.insertNth 0 (halfLayer 0 x.1.rev) x.2 :
        ∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) 0).rev))) q
    rw [update_insertNth_halfLayer_zero_rev]
  have hinv : diagReflectAutAt (Γ := diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (m := m)
            (by decide) (smul_diagonal_mem_diagTorus m (2 * m) (2 * m))
            (dvd_sub_of_mem_diagTorus m (2 * m) (2 * m)) (r := r) isHermitian_fromBlocks_pauli
            (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) ((m : ℤ) + 1) (diagReflectAutAt
                (Γ := diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (m := m)
            (by decide) (smul_diagonal_mem_diagTorus m (2 * m) (2 * m))
            (dvd_sub_of_mem_diagTorus m (2 * m) (2 * m)) (r := r) isHermitian_fromBlocks_pauli
            (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) ((m : ℤ) + 1) (∏ x : Fin
                ((![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 + 1) ×
              (∀ i : Fin 2,
                Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
              fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ))) r (F (Fin.insertNth 0 (halfLayer 1 x.1) x.2)) q,
                quotRead_mem_even (hF _) _ q⟩ : ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
                  (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r)) = (∏ x : Fin
                      ((![k, 2 * k + 1, k] : Fin 3 → ℕ) 0 + 1) ×
              (∀ i : Fin 2,
                Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) ((0 : Fin 3).succAbove i) + 2)),
              fun q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ))) r (F (Fin.insertNth 0 (halfLayer 1 x.1) x.2)) q,
                quotRead_mem_even (hF _) _ q⟩ : ConfigEven (Fin 2 ⊕ Fin 2) (QuotientAddGroup.mk'
                  (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r) := by
    rw [← MulAut.mul_apply, LatticeReflection.reflectAut_mul_self _ (ChamberSplit.normal_dvd _)
      isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul),
      MulAut.one_apply]
  have hG := hinv.symm
  rw [hY] at hG
  rw [hY, hG]
  refine (norm_chamberFunctional_diagTorusPrime_mul_diagReflectAutAt_le (site := site)
    (oddMinus := oddMinus) hH hm hm1 r hw hρ M u hO hO₀ hF').trans_eq
    (congrArg (· ^ 2) (prod_halfLayer_zero_eq_prod_halfLayer_one_of_rev
      (fun κ y ↦ chamberFunctional (QuotientAddGroup.mk'
        (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
            ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
            (-(u + (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))))
          (diagTorusBackground m (2 * m) (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
        (fun c j i x ↦
          (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
            ((2 * m : ℕ) : ℤ)) (-(u +
                (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ))))).symm
          (MeasureTheory.GibbsMeasure.wallCopy
            (diagTorusFrameReflectOf m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
              (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus c)
            (diagTorusFrameReflectOne m (2 * m) m (Fin 2 ⊕ Fin 2) r
              isHermitian_fromBlocks_pauli
                  (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) site oddMinus
              ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
            ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
            (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (-(u +
                  (bif oddMinus then Pi.single 0 1 else Pi.single 1 1 : Fin 3 → ℤ)))) x))) κ y κ')
          q : _)) ^ (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)))
      (diagReflectAutAt (Γ := diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) (m := m)
        (by decide) (smul_diagonal_mem_diagTorus m (2 * m) (2 * m))
        (dvd_sub_of_mem_diagTorus m (2 * m) (2 * m)) (r := r) isHermitian_fromBlocks_pauli
        (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) ((m : ℤ) + 1))
      (fun κ q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ))) r (obsReflect (ofIsometry (Equiv.swap (0 : Fin 3) 1) 1
          (((m : ℤ) + 1) • (Pi.single 0 1 - Pi.single 1 1)))
          (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal diagMinusNormal))
          (F (Function.update κ 0 (κ 0).rev))) q, quotRead_mem_even (hF' _) _ q⟩)
      (fun κ q ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
        ((2 * m : ℕ) : ℤ))) r (F κ) q, quotRead_mem_even (hF _) _ q⟩)
      (fun κ ↦ (diagReflectAutAt_quotRead isHermitian_fromBlocks_pauli
        (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) hr.ne' _ (hF _)).symm)
      (fun κ y ↦ by
        rw [prod_cellMove_conj_wallCopy_diagReflectAutAt_succ (site := site)
          (oddMinus := oddMinus) hm r u hO hO₀ κ y])))

end MinusPrimeFold

/-! ### The fold Hölder inequality across `ℓ₋` in the Pauli frame -/

section MinusPauli

open Matrix (fromBlocks pauli)
open scoped Kronecker

variable {n k : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (k : ℤ) (n : ℤ) (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ))]
  (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq (PlaneCylinder S)]
  (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) o H)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ)) × SignedPerm (Fin 3)) ×
    (Fin 2 ⊕ Fin 2))]
  {b ε : ℤ} {H₀ H₁ : ℤ}
  (hH₀ : H₀ = planeHeight hS (b • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 1)
  (hg₀ : twoClassOfs ε 0 < H₀)
  (hH₁ : H₁ = planeHeight hS ((b + ε) • planeCylinderHom S diagMinusNormal) + twoClassOfs ε 0)
  (hg₁ : twoClassOfs ε 1 < H₁)
  (hoH : twoClassOfs ε 0 + H₁ = 2 * (b + ε)) (hHo : H₀ + twoClassOfs ε 1 = 2 * (b + ε))

include hSec hH₀ hg₀ hH₁ hg₁ in
/-- **The fold Hölder inequality across `ℓ₋` for `C(n) → D'(n/2, n, n)` in the Pauli frame**
(reduction of the second line of [QED3] `prop:slab-fold-holder`, QED3.tex 31a47c5 L1950–1988, for
the operation `C(n) → D'(n/2, n, n)` along `ℓ₋` of `eq:slab-three-untwistings`, L2133–2141, to
insertions `F₀`, `F₁` of the two slabs of the two-class chain, with the source's spin matrices
`γ_μ = diag(σ_μ, -σ_μ)` (L744) and the reflection `Θ` of `eq:reg-grassmann-reflection` at
`γ_{m̂}`; the cubic source corollary is in `DiagonalMinusChessboard`): with
the data of `norm_chamberFunctional_cubicTorus_diagMinus_sq_le` and the folds `Ψ₀`, `Ψ₁` by `Θ`
(`slabReflectIns` at `γ_{m̂}`), `‖Z_{C(n)}[Φ]‖² ≤ ‖Z_{D'}[Ψ₀]‖ ‖Z_{D'}[Ψ₁]‖`. The rotation
`ℓ_{V ⊕ V}` of the spinor generators, `V` the eigenframe of `σ · m̂`
(`chamberFunctional_normalGamma`), carries the three functionals to the eigenframe block by block
(`ExteriorAlgebra.map_pairMap_one_kronecker_map_extendByZero`,
`injOn_chamberProj_cubicTorus_diagMinus_slabs`, `injOn_chamberProj_diagTorus_diagMinus_slabs`),
commutes with the seam gauge (`ExteriorAlgebra.map_pairMap_one_kronecker_map_pairMap_diagonal`)
and carries `Θ` to the reflection of the diagonal signs (`diagonal_normalSign_eq`,
`slabReflectIns_map_pairMap`); the slab Gaussian dominations pass through the rotation
(`ExteriorAlgebra.exists_norm_repr_semilinearMap_mul_le`). -/
theorem norm_chamberFunctional_cubicTorus_diagMinus_sq_le_pauli
    [Fintype ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))] [DecidableEq ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (hSΛ : S ≤ cubicTorus (n : ℤ)) (hn : n = 2 * k) (hb : 2 ≤ b) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hk : (k : ℤ) = 2 * b + ε) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {F₀ : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (twoClassOfs ε 0)
      H₀ → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 0) H₀ ×ₗ Fin 2 → ℂ)}
    {F₁ : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (twoClassOfs ε 1)
      H₁ → ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
        (twoClassOfs ε 1) H₁ ×ₗ Fin 2 → ℂ)}
    (hF₀m : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0) H₀ ×ₗ Fin 2)).ExteriorAlgebra.repr
        (F₀ D) K)
    (hF₁m : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS)
      diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1) H₁ ×ₗ Fin 2)).ExteriorAlgebra.repr
        (F₁ D) K)
    {κ CF : ℝ} (hκ : 0 < κ) (hCF : 0 ≤ CF)
    (hF₀ : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0) H₀ ×ₗ Fin 2)).ExteriorAlgebra.repr (F₀ D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) D ≤
        CF * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ
          (b • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 1) D)
    (hF₁ : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) diagMinusNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1) H₁ ×ₗ Fin 2)).ExteriorAlgebra.repr (F₁ D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          ((b + ε) • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 0) D ≤
        CF * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ
          ((b + ε) • planeCylinderHom S diagMinusNormal) (twoClassOfs ε 0) D)
    {Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ cubicTorus (n : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ))) (Pi.single μ 1))
        (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' (cubicTorus (n : ℤ)))
        (Pi.single μ 1)) r 1) =
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 0) H₀ ↦ (chamberProj (planeProj hSΛ)
              (planeCylinderHom S (Pi.single 0 1)) y.1.1, y.1.2)))
          (F₀ (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
            (planeCylinderHom S (Pi.single 0 1)) (twoClassOfs ε 0) H₀ (A, z))) *
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 1) H₁ ↦ (chamberProj (planeProj hSΛ)
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal) y.1.1,
                y.1.2)))
          (ExteriorAlgebra.map (pairMap
            (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))
            (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ)))
            (F₁ (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal)
              (twoClassOfs ε 1) H₁ (A, z)))))
    {Ψ₀ : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
      (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ)
        (n : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    (hΨ₀ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) (1 + 1)),
      Ψ₀ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ)
        (n : ℤ))) (Pi.single μ 1)) r 1) =
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 0) H₀ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1)) y.1.1, y.1.2)))
          (F₀ (readSlab (planeProj (le_of_isSection hSec))
            (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
            (planeCylinderHom S (Pi.single 0 1)) (twoClassOfs ε 0) H₀ (A, z))) *
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 1) H₁ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal) y.1.1,
                y.1.2)))
          (ExteriorAlgebra.map (pairMap
            (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))
            (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ)))
            (slabReflectIns diagMinusNormal_dvd_two
              (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
              (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (Fin 2 ⊕ Fin 2)
              (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
                (unitNormal diagMinusNormal)) hoH ((add_comm _ H₀).trans hHo)
              (F₀ (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
                (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) hoH hHo
                (readSlab (planeProj (le_of_isSection hSec))
                  (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
                  (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal)
                  (twoClassOfs ε 1) H₁ (A, z)))))))
    {Ψ₁ : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
      (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ)
        (n : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    (hΨ₁ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k : ℤ) (n : ℤ) (n : ℤ)) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
        (Pi.single μ 1)) (1 + 1)),
      Ψ₁ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ)
        (n : ℤ))) (Pi.single μ 1)) r 1) =
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 0) H₀ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1)) y.1.1, y.1.2)))
          (slabReflectIns diagMinusNormal_dvd_two
            (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
            (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (Fin 2 ⊕ Fin 2)
            (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
                (unitNormal diagMinusNormal)) ((add_comm _ H₀).trans hHo) hoH
            (F₁ (slabMirrorVar (planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) r
              (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
              ((add_comm _ H₀).trans hHo) ((add_comm H₁ _).trans hoH)
              (readSlab (planeProj (le_of_isSection hSec))
                (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
                (planeCylinderHom S (Pi.single 0 1)) (twoClassOfs ε 0) H₀ (A, z))))) *
        ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun y : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
            (twoClassOfs ε 1) H₁ ↦ (chamberProj (planeProj (le_of_isSection hSec))
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal) y.1.1,
                y.1.2)))
          (ExteriorAlgebra.map (pairMap
            (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ))
            (diagonal fun z : chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁ ↦ (planeSeamGauge hS (H₁ - 1) z.1.1.1 : ℂ)))
            (F₁ (readSlab (planeProj (le_of_isSection hSec))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              (planeCylinderHom S (Pi.single 0 1) + b • planeCylinderHom S diagMinusNormal)
              (twoClassOfs ε 1) H₁ (A, z))))) :
    ‖chamberFunctional (QuotientAddGroup.mk' (cubicTorus (n : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagCoordSeam 0 1 (cubicTorus_dvd_sub hn) * axisCoordSeam 2 (cubicTorus_dvd n 2)) r
        Φ‖ ^ 2 ≤
      ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (diagTorusBackground k n n 1 0 1) r Ψ₀‖ *
        ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k : ℤ) (n : ℤ) (n : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (diagTorusBackground k n n 1 0 1) r Ψ₁‖ := by
  have hSecC : ∀ v, v ∈ S ↔ v ∈ cubicTorus (n : ℤ) ∧ diagMinusNormal ⬝ᵥ v = 0 := fun v ↦ by
    have hnk : (n : ℤ) = 2 * (k : ℤ) := by rw [hn]; push_cast; ring
    have h1 := isSection_diagTorus_diagMinus (k : ℤ) v
    rw [mem_planeSection, ← hnk] at h1
    exact (hSec v).trans h1.symm
  have hinjC := injOn_chamberProj_cubicTorus_diagMinus_slabs hSecC hS hb hε hk hoH hHo hn
  have hinjD := injOn_chamberProj_diagTorus_diagMinus_slabs hSec hS hb hε hk hoH hHo
  -- the rotation carries the reflection at `γ_{m̂}` to the reflection of the diagonal signs
  have hΘ₀ : ∀ x, slabReflectIns diagMinusNormal_dvd_two
        (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
        (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (Fin 2 ⊕ Fin 2)
      (diagonal (normalSign diagMinusNormal)) hoH ((add_comm _ H₀).trans hHo)
      ((ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0)
            H₀) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 0) H₀) ℂ)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0)
            H₀) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 0) H₀) ℂ))) x) =
      (ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1)
            H₁) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁) ℂ)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1)
            H₁) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁) ℂ))) (slabReflectIns diagMinusNormal_dvd_two
        (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
        (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (Fin 2 ⊕ Fin 2)
        (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal diagMinusNormal))
        hoH ((add_comm _ H₀).trans hHo) x) := fun x ↦ by
    rw [diagonal_normalSign_eq]
    exact slabReflectIns_map_pairMap _ _ _ _ _ _ _ _ x
  have hΘ₁ : ∀ x, slabReflectIns diagMinusNormal_dvd_two
        (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
        (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (Fin 2 ⊕ Fin 2)
      (diagonal (normalSign diagMinusNormal)) ((add_comm _ H₀).trans hHo) hoH
      ((ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1)
            H₁) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁) ℂ)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1)
            H₁) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁) ℂ))) x) =
      (ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0)
            H₀) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 0) H₀) ℂ)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0)
            H₀) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 0) H₀) ℂ))) (slabReflectIns diagMinusNormal_dvd_two
        (signedPerm_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε))
        (planeHeight_planeSlabRefl diagMinusNormal_dvd_two hS (b + ε)) (Fin 2 ⊕ Fin 2)
        (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal diagMinusNormal))
        ((add_comm _ H₀).trans hHo) hoH x) := fun x ↦ by
    rw [diagonal_normalSign_eq]
    exact slabReflectIns_map_pairMap _ _ _ _ _ _ _ _ x
  -- the rotation of the spinor generators carries the three functionals to the eigenframe
  rw [← chamberFunctional_normalGamma diagMinusNormal _ w ρ M _ r Φ,
    ← chamberFunctional_normalGamma diagMinusNormal _ w ρ M _ r Ψ₀,
    ← chamberFunctional_normalGamma diagMinusNormal _ w ρ M _ r Ψ₁]
  refine (exists_norm_repr_semilinearMap_mul_le (ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0)
            H₀) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 0) H₀) ℂ)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0)
            H₀) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 0) H₀) ℂ))).toLinearMap).elim fun C₀ hC₀ ↦ ?_
  refine (exists_norm_repr_semilinearMap_mul_le (ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1)
            H₁) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁) ℂ)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1)
            H₁) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁) ℂ))).toLinearMap).elim fun C₁ hC₁ ↦ ?_
  refine norm_chamberFunctional_cubicTorus_diagMinus_sq_le hSec hS hfin r w ρ M hH₀ hg₀ hH₁ hg₁
    hoH hHo hSΛ hn hb hε hε1 hk hr hw hρ (F₀ := fun D ↦ (ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0)
            H₀) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 0) H₀) ℂ)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0)
            H₀) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 0) H₀) ℂ))) (F₀ D))
    (F₁ := fun D ↦ (ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1)
            H₁) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁) ℂ)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1)
            H₁) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁) ℂ))) (F₁ D))
    (fun K ↦ measurable_repr_semilinearMap measurable_id (ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0)
            H₀) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 0) H₀) ℂ)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 0)
            H₀) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 0) H₀) ℂ))).toLinearMap (hF₀m) K)
    (fun K ↦ measurable_repr_semilinearMap measurable_id (ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1)
            H₁) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁) ℂ)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (unitaryDouble (spinFrame isHermitian_pauli (unitNormal diagMinusNormal)) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix Subtype.val Subtype.val :
          Matrix (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2) (twoClassOfs ε 1)
            H₁) (chainBlockSite (planeHeight hS) diagMinusNormal (Fin 2 ⊕ Fin 2)
              (twoClassOfs ε 1) H₁) ℂ))).toLinearMap (hF₁m) K)
    hκ (CF := (C₀ + C₁) * CF) (mul_nonneg (add_nonneg hC₀.1 hC₁.1) hCF)
    (fun D K ↦ (hC₀.2 (F₀ D) (slabWeight_nonneg (r := r) _ D) (hF₀ D) K).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hC₁.1) hCF) (slabGauss_nonneg _ D)))
    (fun D K ↦ (hC₁.2 (F₁ D) (slabWeight_nonneg (r := r) _ D) (hF₁ D) K).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC₀.1) hCF) (slabGauss_nonneg _ D)))
    (fun A z ↦ ?_) (fun A z ↦ ?_) (fun A z ↦ ?_)
  · refine (congrArg _ (hΦ A z)).trans ?_
    rw [map_mul, ← kroneckerMap_transpose, transpose_one,
      map_pairMap_one_kronecker_map_extendByZero hinjC.1,
      map_pairMap_one_kronecker_map_extendByZero hinjC.2,
      map_pairMap_one_kronecker_map_pairMap_diagonal (fun z z' h ↦ by rw [h])]
  · refine (congrArg _ (hΨ₀ A z)).trans ?_
    rw [map_mul, ← kroneckerMap_transpose, transpose_one,
      map_pairMap_one_kronecker_map_extendByZero hinjD.1,
      map_pairMap_one_kronecker_map_extendByZero hinjD.2,
      map_pairMap_one_kronecker_map_pairMap_diagonal (fun z z' h ↦ by rw [h]), ← hΘ₀]
  · refine (congrArg _ (hΨ₁ A z)).trans ?_
    rw [map_mul, ← kroneckerMap_transpose, transpose_one,
      map_pairMap_one_kronecker_map_extendByZero hinjD.1,
      map_pairMap_one_kronecker_map_extendByZero hinjD.2,
      map_pairMap_one_kronecker_map_pairMap_diagonal (fun z z' h ↦ by rw [h]), ← hΘ₁]

end MinusPauli

end AbelianGauge
