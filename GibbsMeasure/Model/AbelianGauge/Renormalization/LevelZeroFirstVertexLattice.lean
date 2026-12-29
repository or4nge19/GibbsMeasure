/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationShiftLattice

/-!
# The lattice line of the first-vertex symmetries at level zero

QED3.tex 31a47c5, prop:rg-step-first-vertex (l.11018–11053), the lattice line of
eq:rg-step-first-vertex-symmetries (l.11033: `a_g 𝒱_0(g Z, g □) = 𝒱_0(Z, □)`), proof
l.11082–11088: "For lattice symmetry use `g⁻¹(x^{(3)}) = (g⁻¹x)^{(3)}` and
`S⁻¹ M_3(x) S = M_3(g⁻¹x)` for the spin lift `S`. Each half transforms separately, and
reindexing maps `g□ × O_cub` onto `□ × O_cub` with the same measure." Checked against the
carrier's `firstVertex` (R/DensityStep): the neighbour of type `3` commutes with every lattice
symmetry, reflections included (`chamberNeighbor_chamberSiteAct`); the pair legs `(x, x^{(3)})`
have the photon site of `x`, so the sign `ε_g(x)` of the antiperiodic torus enters squared; the
hopping intertwiner is RN1's `S M_3(x) S' = M_3(g̃ x)` with `S' = S⁻¹`, and it fixes the barred
spin matrix of `a_g̃` to `Sᵀ` (RN1's `(S⁻¹)ᵀ` is `Sᵀ` up to `S S' = 1`); the bond phases of the
moved field `g Z` at `g̃ x` are those of `Z` at `x` (`bondPhaseC_expLinkC_pullback`,
`pullback_connectionAct`).

* `Extraction.map_sum_smul_gen_mul_gen`: a site–spin substitution of a spin bilinear
  `Σ c_{αβ} e_{f α} e_{g β}` (the order-keeping companion of `map_sum_smul_gen_mul_gen_of_swap`).
* `AffineSignedPerm.map_firstVertex_of_siteSpin`: the lattice line for any generator families,
  site map `e`, signs `ε₁ ε₀ = 1` and spin matrices with `M₁ᵀ M_3(x) M₀ = M_3(e x)`.
* `Extraction.chamberLatticeSubst_single_inl`,
  `Extraction.chamberLatticeSubst_pairGen_chamberNeighbor`: RN1's `a_g` on the ordinary legs and on
  the pair legs `(x, x^{(3)})` of the vertex.
* `map_chamberLatticeSubst_firstVertex`: **the lattice line of
  eq:rg-step-first-vertex-symmetries** at the chamber data and the level-zero generators, for every
  affine signed permutation `g`, signs `ε² = 1` and spin intertwiner of the hopping blocks; every
  complex bond field `Z` and set of chamber sites.
* `filter_cubeIndex_mem_finsetCongr`, `map_chamberLatticeSubst_levelZeroFirstFamily`: the level-zero
  first families `G_i` (l.11559–11561), the cubes moving by `g_K`, under the photon premise
  `Z'(σ') = g Z((σ ∘ ψ)')`; `map_chamberLatticeSubst_levelZeroFirstFamily_blockSymm` at the block
  symmetries `g = blockSymm s r b`, `g_K = blockSymm 1 r b`.
* `exists_levelZeroFirstFamily_boxSignedPerm`: at the step data, the photon premise discharged by
  the box map of the source's reflection eigenbasis
  (`exists_weakenedBasisFluctuation_boxSignedPerm_hZ`).
* `exists_firstVertexLatticeData`: the hypotheses at a REFLECTION `x₃ ↦ -x₃` (`r = (1, 1, -1)`,
  spin lift `γ₃γ₅ ∈` RN1's spin group).

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
* [RN1] *Relevant extraction and contraction of local interactions*, §2.2.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix ChamberDirac AffineSignedPerm
open scoped Kronecker

namespace AbelianGauge.Extraction

section Bilinear

variable {G s : Type*} [LinearOrder G] [Fintype s]

/-- **A site–spin substitution of a spin bilinear** (the companion of
`map_sum_smul_gen_mul_gen_of_swap` keeping the order of the two families): if
`a e_{f α} = Σ_γ ε K_{αγ} e_{f' γ}` and `a e_{g β} = Σ_δ ε' K'_{βδ} e_{g' δ}`, then `map a`
carries `Σ_{αβ} c_{αβ} e_{f α} e_{g β}` to `Σ_{αβ} (ε ε' Kᵀ c K')_{αβ} e_{f' α} e_{g' β}`. -/
theorem map_sum_smul_gen_mul_gen (a : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (ε ε' : ℂ) (K K' : Matrix s s ℂ)
    {f g f' g' : s → G}
    (hf : ∀ α, a (Pi.single (f α) 1) = ∑ γ, (ε * K α γ) • Pi.single (f' γ) 1)
    (hg : ∀ β, a (Pi.single (g β) 1) = ∑ δ, (ε' * K' β δ) • Pi.single (g' δ) 1)
    (c : s → s → ℂ) :
    map a (∑ α, ∑ β, c α β • (gen (f α) * gen (g β))) =
      ∑ α, ∑ β, ((ε * ε') • (Kᵀ * Matrix.of c * K')) α β • (gen (f' α) * gen (g' β)) := by
  have hm : ∀ {u u' : s → G} {e : ℂ} {K₀ : Matrix s s ℂ},
      (∀ α, a (Pi.single (u α) 1) = ∑ γ, (e * K₀ α γ) • Pi.single (u' γ) 1) →
      ∀ α, map a (gen (u α)) = ∑ γ, (e * K₀ α γ) • gen (u' γ) := fun hu α ↦ by
    simp only [gen, map_apply_ι, hu, map_sum, map_smul]
  have hre : ∀ F : s → s → s → s → ExteriorAlgebra ℂ (G → ℂ),
      ∑ α, ∑ β, ∑ γ, ∑ δ, F α β γ δ = ∑ γ, ∑ δ, ∑ β, ∑ α, F α β γ δ := fun F ↦
    calc ∑ α, ∑ β, ∑ γ, ∑ δ, F α β γ δ = ∑ α, ∑ γ, ∑ δ, ∑ β, F α β γ δ :=
          Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm.trans
            (Finset.sum_congr rfl fun γ _ ↦ Finset.sum_comm)
      _ = ∑ γ, ∑ δ, ∑ α, ∑ β, F α β γ δ := Finset.sum_comm.trans
            (Finset.sum_congr rfl fun γ _ ↦ Finset.sum_comm)
      _ = ∑ γ, ∑ δ, ∑ β, ∑ α, F α β γ δ :=
          Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ Finset.sum_comm
  simp only [map_sum, map_smul, map_mul, hm hf, hm hg, Finset.sum_mul_sum, smul_mul_smul_comm,
    Finset.smul_sum, smul_smul]
  simp only [Matrix.smul_apply, Matrix.mul_apply, transpose_apply, Matrix.of_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
  refine (hre _).trans (Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦
    Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_)
  congr 1
  ring

end Bilinear

end AbelianGauge.Extraction

namespace AffineSignedPerm

open AbelianGauge.Extraction

section VertexLattice

variable {n : ℕ} {X : Type*} [AddCommGroup X] {s : Type*} [DecidableEq s] [Fintype s]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {G : Type*} [LinearOrder G] (ψ ψb χ χb : (X × SignedPerm (Fin (n + 1))) × s → G)

/-- **The lattice line of the first-vertex symmetries for any generator families** (reduction of
eq:rg-step-first-vertex-symmetries, QED3.tex 31a47c5 l.11033, proof l.11082–11088, to the site
map, the signs and the spin matrices): if a linear map `a` of the generators moves the unbarred
generators `ψ, χ` of the site `x` to those of `e x` by `ε₀(x) M₀`, the barred ones `ψ̄, χ̄` by
`ε₁(x) M₁` with `ε₁ ε₀ = 1`, the neighbour of the last bond commutes with `e`, the hopping blocks
satisfy `M₁ᵀ M_l(x) M₀ = M_l(e x)` and the bond phases of `z'` at `e x` are those of `z` at `x`,
then `map a` carries `𝒱(z, S_x)` to `𝒱(z', e S_x)`: each half transforms separately
(`map_sum_smul_gen_mul_gen`) and the sum over the sites is reindexed. -/
theorem map_firstVertex_of_siteSpin (a : (G → ℂ) →ₗ[ℂ] (G → ℂ))
    (e : X × SignedPerm (Fin (n + 1)) ≃ X × SignedPerm (Fin (n + 1)))
    {ε₀ ε₁ : X × SignedPerm (Fin (n + 1)) → ℂ} {M₀ M₁ : Matrix s s ℂ}
    (hψ : ∀ x β, a (Pi.single (ψ (x, β)) 1) = ∑ δ, (ε₀ x * M₀ β δ) • Pi.single (ψ (e x, δ)) 1)
    (hχ : ∀ x β, a (Pi.single (χ (x, β)) 1) = ∑ δ, (ε₀ x * M₀ β δ) • Pi.single (χ (e x, δ)) 1)
    (hψb : ∀ x α, a (Pi.single (ψb (x, α)) 1) =
      ∑ δ, (ε₁ x * M₁ α δ) • Pi.single (ψb (e x, δ)) 1)
    (hχb : ∀ x α, a (Pi.single (χb (x, α)) 1) =
      ∑ δ, (ε₁ x * M₁ α δ) • Pi.single (χb (e x, δ)) 1)
    (hε : ∀ x, ε₁ x * ε₀ x = 1)
    (hnb : ∀ x, chamberNeighbor p (e x) (Fin.last (n + 1)) =
      e (chamberNeighbor p x (Fin.last (n + 1))))
    (hh : ∀ x, M₁ᵀ * bondHopping γ w ρ x.2 (Fin.last (n + 1)) * M₀ =
      bondHopping γ w ρ (e x).2 (Fin.last (n + 1)))
    (ν : ℂ) {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ x, bondPhaseC p z' (e x) (Fin.last (n + 1)) = bondPhaseC p z x (Fin.last (n + 1)))
    (Sx : Finset (X × SignedPerm (Fin (n + 1)))) :
    map a (firstVertex p γ w ρ ψ ψb χ χb ν z Sx) =
      firstVertex p γ w ρ ψ ψb χ χb ν z' (Sx.map e.toEmbedding) := by
  have hc : ∀ (x : X × SignedPerm (Fin (n + 1))) (r r' : SignedPerm (Fin (n + 1))) (c : ℂ),
      M₁ᵀ * bondHopping γ w ρ r (Fin.last (n + 1)) * M₀ =
        bondHopping γ w ρ r' (Fin.last (n + 1)) →
      (ε₁ x * ε₀ x) • (M₁ᵀ *
          Matrix.of (fun α β ↦ bondHopping γ w ρ r (Fin.last (n + 1)) α β * c) * M₀) =
        Matrix.of fun α β ↦ bondHopping γ w ρ r' (Fin.last (n + 1)) α β * c := by
    intro x r r' c h
    have e2 : (Matrix.of fun α β ↦ bondHopping γ w ρ r (Fin.last (n + 1)) α β * c) =
        c • bondHopping γ w ρ r (Fin.last (n + 1)) := by
      ext α β
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rw [hε x, one_smul, e2, Matrix.mul_smul, Matrix.smul_mul, h]
    ext α β
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  unfold firstVertex
  rw [map_smul, map_sum, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Equiv.coe_toEmbedding, mul_add, add_mul, smul_add, Finset.sum_add_distrib, map_add]
  rw [map_sum_smul_gen_mul_gen a (ε₁ x) (ε₀ x) M₁ M₀ (hψb x) (hψ x),
    map_sum_smul_gen_mul_gen a (ε₁ x) (ε₀ x) M₁ M₀ (hψb x) (hχ x),
    map_sum_smul_gen_mul_gen a (ε₁ x) (ε₀ x) M₁ M₀ (hψb x) (hψ x),
    map_sum_smul_gen_mul_gen a (ε₁ x) (ε₀ x) M₁ M₀ (hχb x) (hψ x),
    hc x x.2 (e x).2 _ (hh x),
    hc x (chamberNeighbor p x (Fin.last (n + 1))).2
      (e (chamberNeighbor p x (Fin.last (n + 1)))).2 _ (hh _),
    hnb x, hz x, hz (chamberNeighbor p x (Fin.last (n + 1)))]
  simp only [Matrix.of_apply]

end VertexLattice

end AffineSignedPerm

namespace AbelianGauge.Extraction

section LevelZeroLegs

variable {N sc : ℕ} {s : Type*} [Fintype s] [NeZero N] [LinearOrder (ActivityLeg N sc s)]

/-- **RN1's lattice substitution on an ordinary leg**:
`e_{(x, β; ω)} ↦ ε(x) Σ_δ (M ω)_{βδ} e_{(g̃ x, δ; ω)}` (`chamberLatticeSubst_single`). -/
theorem chamberLatticeSubst_single_inl (g : AffineSignedPerm (Fin 3))
    (ε : (Fin 3 → ZMod N) → ℂ) (M : Fin 2 → Matrix s s ℂ) (ω : Fin 2) (x : ChamberSite N)
    (β : s) :
    chamberLatticeSubst g ε M (Pi.single (toLex (Sum.inl (x, β), ω)) 1) =
      ∑ δ, (ε x.1 * M ω β δ) • (Pi.single (toLex (Sum.inl (chamberSiteAct g x, δ), ω)) 1 :
        ActivityLeg N sc s ×ₗ Fin 2 → ℂ) :=
  chamberLatticeSubst_single g ε M (Sum.inl (x, β)) ω

/-- **RN1's lattice substitution on a pair leg of the last bond** (the Hölder legs `χ, χ̄` of the
first vertex, QED3.tex 31a47c5 l.11082–11083): the pair `(x, x^{(3)})` moves to
`(g̃ x, (g̃ x)^{(3)})` for EVERY lattice symmetry, reflections included (`holderPairAct_ofSites`,
`chamberNeighbor_chamberSiteAct`), with the sign of its first photon site `x`. -/
theorem chamberLatticeSubst_pairGen_chamberNeighbor (g : AffineSignedPerm (Fin 3))
    (ε : (Fin 3 → ZMod N) → ℂ) (M : Fin 2 → Matrix s s ℂ) (ω : Fin 2) (x : ChamberSite N)
    (β : s) :
    chamberLatticeSubst g ε M (Pi.single (pairGen (sc := sc) ω
        (x, chamberNeighbor (ZMod.torusCast N) x (Fin.last 3), β)) 1) =
      ∑ δ, (ε x.1 * M ω β δ) • (Pi.single (pairGen (sc := sc) ω (chamberSiteAct g x,
        chamberNeighbor (ZMod.torusCast N) (chamberSiteAct g x) (Fin.last 3), δ)) 1 :
          ActivityLeg N sc s ×ₗ Fin 2 → ℂ) := by
  have h1 : legSite (Sum.inr (HolderPair.ofSites (sc := sc) x
      (chamberNeighbor (ZMod.torusCast N) x (Fin.last 3)), β) : ActivityLeg N sc s) = x.1 := by
    simp only [legSite, Sum.elim_inr, HolderPair.ofSites_fst]
  have h := chamberLatticeSubst_single g ε M (Sum.inr (HolderPair.ofSites (sc := sc) x
    (chamberNeighbor (ZMod.torusCast N) x (Fin.last 3)), β)) ω
  rw [h1] at h
  refine h.trans (Finset.sum_congr rfl fun δ _ ↦ ?_)
  have h2 : legRespin (legAct g (Sum.inr (HolderPair.ofSites (sc := sc) x
      (chamberNeighbor (ZMod.torusCast N) x (Fin.last 3)), β) : ActivityLeg N sc s)) δ =
      Sum.inr (HolderPair.ofSites (chamberSiteAct g x)
        (chamberSiteAct g (chamberNeighbor (ZMod.torusCast N) x (Fin.last 3))), δ) := by
    rw [← holderPairAct_ofSites]
    rfl
  rw [h2, chamberNeighbor_chamberSiteAct]
  rfl

end LevelZeroLegs

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction OddCover

section LevelZeroVertexLattice

variable {N sc : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

/-- **[NL1, eq:rg-step-first-vertex-symmetries, `a_g 𝒱_0(g Z, g □) = 𝒱_0(Z, □)`]** (QED3.tex
31a47c5 l.11033, proof l.11082–11088, for the vertex `𝒱_0` of eq:rg-step-first-vertex,
l.10998–11007, at the level-zero generators: ordinary legs `ψ, ψ̄`, Hölder legs `χ, χ̄` of the
pairs `(x, x^{(3)})`): for EVERY affine signed permutation `g` of the torus (reflections
included), signs `ε` with `ε² = 1` (e.g. the antiperiodic signs `latticeSymmetrySign`) and a spin
intertwiner `S M_l(r') S' = M_l(r r')` of the hopping blocks (`r` the signed permutation of `g`),
RN1's substitution `a_g = chamberLatticeSubst g ε ![S', Sᵀ]` carries the vertex of the link field
of `Z` over the sites `S_x` to the vertex of the link field of `g Z` (RN1's `connectionAct`) over
`g̃ S_x`, at every site measure. No relation `S S' = 1` and no condition on `Γ` is used. -/
theorem map_chamberLatticeSubst_firstVertex [LinearOrder (ActivityLeg N sc s)]
    (g : AffineSignedPerm (Fin 3)) {ε : (Fin 3 → ZMod N) → ℂ} (hε : ∀ c, ε c * ε c = 1)
    {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ} {S S' : Matrix s s ℂ}
    (hB : ∀ r' i, bondHopping γ w ρ (g.right * r') i = S * bondHopping γ w ρ r' i * S')
    (q : ℝ) (ν : ℂ) (Zl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (Sx : Finset (ChamberSite N)) :
    map (chamberLatticeSubst g ε ![S', Sᵀ])
        (firstVertex (ZMod.torusCast N) γ w ρ
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1))
          (fun a ↦ pairGen (sc := sc) 0
            (a.1, chamberNeighbor (ZMod.torusCast N) a.1 (Fin.last 3), a.2))
          (fun a ↦ pairGen (sc := sc) 1
            (a.1, chamberNeighbor (ZMod.torusCast N) a.1 (Fin.last 3), a.2)) ν
          (expLinkC q fun c ↦ Zl (LatticeLink.equivCubicalCell.symm c)) Sx) =
      firstVertex (ZMod.torusCast N) γ w ρ
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1))
          (fun a ↦ pairGen (sc := sc) 0
            (a.1, chamberNeighbor (ZMod.torusCast N) a.1 (Fin.last 3), a.2))
          (fun a ↦ pairGen (sc := sc) 1
            (a.1, chamberNeighbor (ZMod.torusCast N) a.1 (Fin.last 3), a.2)) ν
          (expLinkC q fun c ↦ connectionAct g Zl (LatticeLink.equivCubicalCell.symm c))
          (Sx.map (chamberSiteAct g).toEmbedding) := by
  have hp := ZMod.torusCast_single (ι := Fin 3) N
  have hRr := signedPerm_toLatticeIsometry g hp
  refine map_firstVertex_of_siteSpin (ZMod.torusCast N) γ w ρ
    (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
    (fun a ↦ toLex (Sum.inl a, 1))
    (fun a ↦ pairGen (sc := sc) 0 (a.1, chamberNeighbor (ZMod.torusCast N) a.1 (Fin.last 3), a.2))
    (fun a ↦ pairGen (sc := sc) 1 (a.1, chamberNeighbor (ZMod.torusCast N) a.1 (Fin.last 3), a.2))
    (chamberLatticeSubst g ε ![S', Sᵀ]) (chamberSiteAct g)
    (ε₀ := fun x ↦ ε x.1) (ε₁ := fun x ↦ ε x.1) (M₀ := S') (M₁ := Sᵀ)
    (fun x β ↦ chamberLatticeSubst_single_inl g ε _ 0 x β)
    (fun x β ↦ chamberLatticeSubst_pairGen_chamberNeighbor g ε _ 0 x β)
    (fun x α ↦ chamberLatticeSubst_single_inl g ε _ 1 x α)
    (fun x α ↦ chamberLatticeSubst_pairGen_chamberNeighbor g ε _ 1 x α)
    (fun x ↦ hε x.1) (fun x ↦ chamberNeighbor_chamberSiteAct g x)
    (fun x ↦ by rw [transpose_transpose]; exact (hB x.2 _).symm) ν
    (z := expLinkC q fun c ↦ Zl (LatticeLink.equivCubicalCell.symm c))
    (z' := expLinkC q fun c ↦ connectionAct g Zl (LatticeLink.equivCubicalCell.symm c))
    (fun x ↦ ?_) Sx
  have h := bondPhaseC_expLinkC_pullback (g.toLatticeIsometry hp) q
    (fun c ↦ connectionAct g Zl (LatticeLink.equivCubicalCell.symm c)) x (Fin.last 3)
  rw [hRr, pullback_connectionAct] at h
  exact h

/-- **The chamber sites over the moved cubes** (QED3.tex 31a47c5 l.11087–11088, "reindexing
maps `g□ × O_cub` onto `□ × O_cub`"): if the cube labels move by `φ` under `g`,
`cubeIndex (g y) = φ (cubeIndex y)`, the chamber sites over `φ X` are `g̃` of those over `X`. -/
theorem filter_cubeIndex_mem_finsetCongr {K : ℕ} (g : AffineSignedPerm (Fin 3))
    (φ : (Fin 3 → ZMod K) ≃ (Fin 3 → ZMod K))
    (hcube : ∀ y : Fin 3 → ZMod N, cubeIndex sc K (g • y) = φ (cubeIndex sc K y))
    (X : Finset (Fin 3 → ZMod K)) :
    ({x | cubeIndex sc K x.1 ∈ φ.finsetCongr X} : Finset (ChamberSite N)) =
      ({x | cubeIndex sc K x.1 ∈ X} : Finset (ChamberSite N)).map
        (chamberSiteAct g).toEmbedding := by
  ext y
  obtain ⟨x, rfl⟩ := (chamberSiteAct (N := N) g).surjective y
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.finsetCongr_apply,
    Finset.mem_map_equiv, chamberSiteAct_apply, hcube, Equiv.symm_apply_apply]

/-- **The lattice line of the level-zero first families** (QED3.tex 31a47c5 l.11559–11561,
`G₁(s, □) = 𝒱_0(Z(s'), □)`, `G₂ = G₃ = 0`, on the lattice line of eq:rgnl-lattice-symmetry,
l.12258–12259, at `k = 0`; the premise `hG` of `finiteActivity_finsetCongr`): if the cube labels
move by `φ` under `g` and the photon fields satisfy `Z'(σ') = g Z((σ ∘ ψ)')` at the photon
parameters (the box map of `exists_weakenedBasisFluctuation_boxSignedPerm_hZ`), then
`G_i(φ X, σ; Z') = a_g G_i(X, σ ∘ ψ; Z)` for `a_g = chamberLatticeSubst g ε ![S', Sᵀ]`, every
`i`, polymer `X` and parameter `σ` (`map_chamberLatticeSubst_firstVertex`,
`filter_cubeIndex_mem_finsetCongr`). -/
theorem map_chamberLatticeSubst_levelZeroFirstFamily [LinearOrder (ActivityLeg N sc s)]
    {K K' : ℕ} (g : AffineSignedPerm (Fin 3)) (φ : (Fin 3 → ZMod K) ≃ (Fin 3 → ZMod K))
    (hcube : ∀ y : Fin 3 → ZMod N, cubeIndex sc K (g • y) = φ (cubeIndex sc K y))
    {ε : (Fin 3 → ZMod N) → ℂ} (hε : ∀ c, ε c * ε c = 1) {γ : Fin 3 → Matrix s s ℂ}
    {w : Fin 4 → ℝ} {ρ : ℝ} {S S' : Matrix s s ℂ}
    (hB : ∀ r' i, bondHopping γ w ρ (g.right * r') i = S * bondHopping γ w ρ r' i * S')
    (q : ℝ) {Zf Zf' : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ}
    {ψ : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K) ≃
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)}
    (hZ : ∀ σ : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K) → ℂ,
      Zf' (fun j ↦ σ (.inl j)) = connectionAct g (Zf fun j ↦ σ (ψ (.inl j))))
    (i : Fin 3) (X : Finset (Fin 3 → ZMod K))
    (σ : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K) → ℂ) :
    levelZeroFirstFamily (sc := sc) γ w ρ (ZMod.torusCast N) q Zf' i (φ.finsetCongr X) σ =
      map (chamberLatticeSubst g ε ![S', Sᵀ])
        (levelZeroFirstFamily (sc := sc) γ w ρ (ZMod.torusCast N) q Zf i X (σ ∘ ψ)) := by
  have hS := filter_cubeIndex_mem_finsetCongr (N := N) g φ hcube X
  have hc : (φ.finsetCongr X).card = X.card := by rw [Equiv.finsetCongr_apply, card_map]
  fin_cases i
  · by_cases hX : X.card = 1
    · simp only [levelZeroFirstFamily, Fin.zero_eta, Matrix.cons_val_zero, hc, hX, ↓reduceIte]
      rw [hS, hZ σ]
      exact (map_chamberLatticeSubst_firstVertex g hε hB q _ _ _).symm
    · simp [levelZeroFirstFamily, hX]
  · simp [levelZeroFirstFamily]
  · simp [levelZeroFirstFamily]

/-- **The level-zero first families under the block symmetries** (the instance of
`map_chamberLatticeSubst_levelZeroFirstFamily` at FBM1's cubes of odd side `s`, `s K = N`):
`g = blockSymm s r b` moves the cube labels by `g_K = blockSymm 1 r b`
(`cubeIndex_blockSymm_smul`), and RN1's substitution carries the antiperiodic signs
`ε_g = latticeSymmetrySign`. -/
theorem map_chamberLatticeSubst_levelZeroFirstFamily_blockSymm [LinearOrder (ActivityLeg N sc s)]
    {K K' : ℕ} [NeZero K] (hsc : Odd sc) (hNK : sc * K = N) (r : SignedPerm (Fin 3))
    (b : Fin 3 → ℤ) {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ} {S S' : Matrix s s ℂ}
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (q : ℝ) {Zf Zf' : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ}
    {ψ : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K) ≃
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)}
    (hZ : ∀ σ : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K) → ℂ,
      Zf' (fun j ↦ σ (.inl j)) = connectionAct (blockSymm sc r b) (Zf fun j ↦ σ (ψ (.inl j))))
    (i : Fin 3) (X : Finset (Fin 3 → ZMod K))
    (σ : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K) → ℂ) :
    levelZeroFirstFamily (sc := sc) γ w ρ (ZMod.torusCast N) q Zf' i
        ((MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r b)).finsetCongr X) σ =
      map (chamberLatticeSubst (blockSymm sc r b) (latticeSymmetrySign N (blockSymm sc r b))
          ![S', Sᵀ])
        (levelZeroFirstFamily (sc := sc) γ w ρ (ZMod.torusCast N) q Zf i X (σ ∘ ψ)) := by
  have : NeZero sc := ⟨hsc.pos.ne'⟩
  exact map_chamberLatticeSubst_levelZeroFirstFamily (blockSymm sc r b)
    (MulAction.toPerm (blockSymm 1 r b)) (fun y ↦ cubeIndex_blockSymm_smul hsc hNK r b y)
    (latticeSymmetrySign_mul_self N _) (fun r' i ↦ by rw [blockSymm_right]; exact hB r' i) q hZ
    i X σ

end LevelZeroVertexLattice

section LevelZeroBox

variable {L M K K' : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s]

/-- **The level-zero first families under the photon box map** (the lattice line of the first
families with the box measure, QED3.tex 31a47c5 l.12312–12317, "the photon box measure is
invariant", at `k = 0`): at the step data (FBM1's cubes of side `L^0 M` on the level-zero torus
`(ℤ/L^0 L M K')³`, `M K = L M K'`, odd `L, M, K, K'`), for a coordinate sign change `r`, a symmetry
`blockSymm M r a_H = blockSymm (M L) r a_R` of the level-one cubes, the source's reflection
eigenbasis `b` and a spin intertwiner of the hopping blocks, there are basis signs `t` such that,
with the box map `σ_g` of the signed slice permutation, for every box point `z` and every
relabelling `ψ` of the weakening parameters acting on the photon parameters by `(g_H, g_R)`,
`G_i(g_K X, σ; Z(σ_g z)) = a_g G_i(X, σ ∘ ψ; Z(z))`, `a_g = chamberLatticeSubst g ε_g ![S', Sᵀ]`,
`g = blockSymm (L^0 M) r a_H` (`exists_weakenedBasisFluctuation_boxSignedPerm_hZ`,
`map_chamberLatticeSubst_levelZeroFirstFamily_blockSymm`). -/
theorem exists_levelZeroFirstFamily_boxSignedPerm
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) s)]
    (hN : M * K = L * (M * K')) (hL : Odd L) (hM : Odd M) (hK : Odd K) (hK' : Odd K')
    {r : SignedPerm (Fin 3)} (hr : r.right = 1) (aH aR : Fin 3 → ℤ)
    (hG : blockSymm M r aH = blockSymm (M * L) r aR) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b)
    {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ} {S S' : Matrix s s ℂ}
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S') (q : ℝ) :
    ∃ t : κb → ℤˣ, ∀ (p₀ : ℝ) (z : (Fin 3 → ZMod (M * K')) × κb ⊕
        NoncentralFace (Fin 3) L (M * K') → Set.Icc (-p₀) p₀)
      (ψ : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K) ≃
        ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)),
      (∀ j, ψ (Sum.inl j) =
        Sum.inl (Sum.map (blockSymm 1 r aH • ·) (blockSymm 1 r aR • ·) j)) →
      ∀ (i : Fin 3) (X : Finset (Fin 3 → ZMod K))
        (σ : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K) → ℂ),
      levelZeroFirstFamily (sc := L ^ 0 * M) γ w ρ (ZMod.torusCast _) q
          (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b (fun Υ ↦
            (ProbabilityTheory.boxSignedPerm
              (sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
                r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right
              (fun Υ' ↦ (sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR +
                (fun _ ↦ ((M / 2 : ℕ) : ℤ)) - r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).left
                  ((sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR +
                    (fun _ ↦ ((M / 2 : ℕ) : ℤ)) - r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ'))
              p₀ z Υ : ℝ)))
          i ((MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r aH)).finsetCongr X)
          σ =
        ExteriorAlgebra.map (chamberLatticeSubst (blockSymm (L ^ 0 * M) r aH)
            (latticeSymmetrySign (L ^ 0 * (L * (M * K'))) (blockSymm (L ^ 0 * M) r aH))
            ![S', Sᵀ])
          (levelZeroFirstFamily (sc := L ^ 0 * M) γ w ρ (ZMod.torusCast _) q
            (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun Υ ↦ (z Υ : ℝ)) i X (σ ∘ ψ)) := by
  obtain ⟨t, ht⟩ := exists_weakenedBasisFluctuation_boxSignedPerm_hZ (n := L ^ 0) hN rfl
    (by simp) hL hM hK hM hK' hr aH aR hG 0 hb (Fin 3 → ZMod K)
  refine ⟨t, fun p₀ z ψ hψ i X σ ↦ ?_⟩
  have hsc : Odd (L ^ 0 * M) := by simpa using hM
  have hNK : L ^ 0 * M * K = L ^ 0 * (L * (M * K')) := by rw [Nat.mul_assoc, hN]
  exact map_chamberLatticeSubst_levelZeroFirstFamily_blockSymm hsc hNK r aH hB q
    (fun σ' ↦ ht p₀ z ψ hψ σ') i X σ

end LevelZeroBox

section Witness

/-- **Witness for the lattice line of the first vertex at a reflection** (the case `r₃ = -1` of
QED3.tex 31a47c5 l.11082–11083): the reflection `x₃ ↦ -x₃` (`r = (1, 1, -1)`, `r.right = 1`, an
element of RN1's group of coordinate sign changes, l.8625–8626, which is NOT a rotation) has the
spin lift `S = γ₃γ₅ ∈` RN1's spin group with `S⁻¹ = S' = γ₅γ₃`, `S γ_μ S' = r_μ γ_μ`, hence the
hopping intertwiner `hB` at every weight and `ρ` (`bondHopping_mul_eq_of_conj_eq`), and every
block symmetry `blockSymm 25 r b` with this `r` (any translation `b`) is not the identity. The
remaining hypotheses of `exists_levelZeroFirstFamily_boxSignedPerm` at `L = 5`, `M = 25`,
`K = 65`, `K' = 13`: odd data, `M K = L M K'`, a level-one symmetry
`blockSymm M r a_H = blockSymm (M L) r a_R` at the translation `a_R = e₁` (`blockSymm_mul_eq`) and
the source's reflection eigenbasis (`exists_isReflectionEigenbasis`). -/
theorem exists_firstVertexLatticeData :
    ∃ r : SignedPerm (Fin 3), r.right = 1 ∧ r.left 0 = 1 ∧ r.left 1 = 1 ∧ r.left 2 = -1 ∧
      (∃ U ∈ chamberSpinGroup,
        (U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) = chamberGamma 2 * chamberGammaFive ∧
        ((U⁻¹ : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) = chamberGammaFive * chamberGamma 2) ∧
      chamberGamma 2 * chamberGammaFive * (chamberGammaFive * chamberGamma 2) = 1 ∧
      (∀ μ, chamberGamma 2 * chamberGammaFive * chamberGamma μ *
        (chamberGammaFive * chamberGamma 2) = ((r.left μ : ℤ) : ℂ) • chamberGamma μ) ∧
      (∀ (w : Fin 4 → ℝ) (ρ : ℝ) (r' : SignedPerm (Fin 3)) (i : Fin 4),
        bondHopping chamberGamma w ρ (r * r') i =
          chamberGamma 2 * chamberGammaFive * bondHopping chamberGamma w ρ r' i *
            (chamberGammaFive * chamberGamma 2)) ∧
      (∀ b : Fin 3 → ℤ, blockSymm 25 r b ≠ 1) ∧
      Odd 5 ∧ Odd 25 ∧ Odd 65 ∧ Odd 13 ∧ 25 * 65 = 5 * (25 * 13) ∧
      (∃ aH : Fin 3 → ℤ, blockSymm 25 r aH = blockSymm (25 * 5) r (Pi.single 0 1)) ∧
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) 5))) ℝ
        (blockAxialKernel (Fin 3) 5), IsReflectionEigenbasis b := by
  let r : SignedPerm (Fin 3) := ⟨fun μ ↦ if μ = 2 then -1 else 1, 1⟩
  have h5 : ∀ μ, chamberGammaFive * (chamberGamma μ * chamberGammaFive) = -chamberGamma μ :=
    fun μ ↦ by
      rw [← Matrix.mul_assoc, chamberGammaFive_mul_chamberGamma, Matrix.neg_mul, Matrix.mul_assoc,
        chamberGammaFive_mul_self, Matrix.mul_one]
  have key : ∀ μ, chamberGamma 2 * chamberGammaFive * chamberGamma μ *
      (chamberGammaFive * chamberGamma 2) = -(chamberGamma 2 * chamberGamma μ * chamberGamma 2) :=
    fun μ ↦ by
      calc _ = chamberGamma 2 * (chamberGammaFive * (chamberGamma μ * chamberGammaFive)) *
            chamberGamma 2 := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h5, Matrix.mul_neg, Matrix.neg_mul]
  have hSr : ∀ μ, chamberGamma 2 * chamberGammaFive * chamberGamma μ *
      (chamberGammaFive * chamberGamma 2) = ((r.left μ : ℤ) : ℂ) • chamberGamma μ := by
    intro μ
    rw [key]
    by_cases h : μ = 2
    · subst h
      simp [r, chamberGamma_mul_self]
    · have h' : (2 : Fin 3) ≠ μ := fun h0 ↦ h h0.symm
      rw [chamberGamma_mul_chamberGamma_of_ne h', Matrix.neg_mul, Matrix.mul_assoc,
        chamberGamma_mul_self, Matrix.mul_one, neg_neg]
      simp [r, h]
  have hS : chamberGamma 2 * chamberGammaFive * (chamberGammaFive * chamberGamma 2) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc chamberGammaFive, chamberGammaFive_mul_self,
      Matrix.one_mul, chamberGamma_mul_self]
  have hr1 : r ≠ 1 := fun h ↦ by
    have h1 := congrArg (fun g : SignedPerm (Fin 3) ↦ g.left 2) h
    simp only [r, SemidirectProduct.one_left, Pi.one_apply] at h1
    exact absurd h1 (by decide)
  refine ⟨r, rfl, by simp [r], by simp [r], by simp [r], ⟨⟨chamberGamma 2, chamberGamma 2,
      chamberGamma_mul_self 2, chamberGamma_mul_self 2⟩ * ⟨chamberGammaFive, chamberGammaFive,
      chamberGammaFive_mul_self, chamberGammaFive_mul_self⟩,
      Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl ⟨2, rfl⟩))
        (Subgroup.subset_closure (Or.inr rfl)), rfl, rfl⟩, hS, hSr,
    fun w ρ r' i ↦ bondHopping_mul_eq_of_conj_eq rfl hSr hS w ρ r' i, fun b h ↦ hr1 ?_,
    ⟨2, by norm_num⟩, ⟨12, by norm_num⟩, ⟨32, by norm_num⟩, ⟨6, by norm_num⟩, by norm_num,
    ⟨_, by
      rw [show (25 : ℕ) * 5 = 5 * 25 by norm_num]
      exact (blockSymm_mul_eq ⟨12, by norm_num⟩ ⟨2, by norm_num⟩ r (Pi.single 0 1)).symm⟩,
    exists_isReflectionEigenbasis ⟨2, by norm_num⟩⟩
  have := congrArg SemidirectProduct.right h
  rwa [blockSymm_right, SemidirectProduct.one_right] at this

end Witness

end AbelianGauge
