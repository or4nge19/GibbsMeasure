/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantTermMembership
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFlatAgreement
public import GibbsMeasure.Model.AbelianGauge.QuasiPeriodic
public import GibbsMeasure.Mathlib.Data.ZMod.IntEdiv

/-!
# The level-zero determinant term on flat polymers

The determinant entry of QED3.tex 31a47c5, proof of thm:rgcov-step-comparison at `k = 0`
(l.13195: "first compare a connection pair with its global pullback"; l.13233–13244: at zero the
traces `Tr[F_0 S_{0,y}(X,B)]`, `Tr[γ_5 S_{0,y}(X,B)]` use only `X`, the determinant integrals
agree, "as do their four-term symmetrization and subtractions"), at the step's boundary character
(the seam connection `A_χ = seam α`; the fermions are antiperiodic, l.947–948, l.6428–6431).

* `OddCover.exists_latticeCoarse_eq_of_cubeIndex`: a site of the torus `(ℤ/n)^ι`, `n = s K`, whose
  cube is the reduction of a covering cube `y` is the reduction of a site of `y`;
  `OddCover.exists_latticeProj_eq_of_cubeIndex_mem_image`: so the sites of the cubes of the
  reduction of a covering polymer `X`, with their forward neighbours, lift into its cube
  neighbourhood (the sites over the cubes within one of `X`).
* `seam_linkEquiv_latticeProj_eq_sub`: on the covering lattice the seam is exact, the gradient of
  the real potential `∑_ν α_ν ⌊y_ν / N⌋` (`Int.add_one_ediv_eq_ite`).
* `chamberLocalDeterminant_zero_add_seam_of_injOn`: at a polymer whose sites lift injectively
  `Ẽ₀(X, C + A_χ) = Ẽ₀(X, C)` (a real gauge on the links read,
  `chamberLocalDeterminant_gauge_of_cubeIndex`);
  `chamberDeterminantTerm_zero_eq_symmetrizedTerm_of_injOn`: there `E^d₀` is the four-term
  symmetrisation of the seam-free `Ẽ₀`.
* `chamberDeterminantTerm_zero_eq_of_chamberLocalDeterminant_eq`: on two tori, the terms `E^d₀` at
  the reductions of a covering polymer agree at link fields agreeing over its cube neighbourhood
  whenever the seam-free terms `Ẽ₀` agree there at all complex connections.
* `Extraction.agreeOnFlat_algebraMap_determinantShift`: scalar determinant shifts
  `δE^det(X; 𝒜, 𝒞) = E^d(X, 𝒜 + 𝒞) - E^d(X, 𝒞)` agree on flat polymers when their local terms
  agree at the reductions of flat polymers at link fields agreeing on the links meeting `B`.

Not here: the agreement of the seam-free terms `Ẽ₀` of two tori (the volume independence of the
level-zero term at a flat polymer).
-/

@[expose] public section

noncomputable section

open Finset Function CubicalCell CubicalCochain LatticeGauge LatticeGauge.Abelian
  AffineSignedPerm EuclideanSpace SimpleGraph

namespace AbelianGauge

open Extraction OddCover

namespace OddCover

variable {ι : Type*}

/-- **A site of a reduced cube is the reduction of a site of the covering cube**: on the torus
`(ℤ/n)^ι` with `n = s K` (cubes of side `s`, `K` per side), a site whose cube is the reduction of
a cube `y` of the covering lattice is the reduction of a site of `y` (the cube form of
`exists_latticeCoarse_eq`). -/
theorem exists_latticeCoarse_eq_of_cubeIndex {n sc K : ℕ} [NeZero n] [NeZero sc]
    (hNK : sc * K = n) {x : ι → ZMod n} {y : ι → ℤ}
    (hxy : cubeIndex sc K x = latticeProj K y) :
    ∃ z, latticeCoarse sc z = y ∧ latticeProj n z = x := by
  have hs : (0 : ℤ) < sc := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne sc)
  have hn : ((n : ℕ) : ℤ) = (sc : ℤ) * K := by exact_mod_cast hNK.symm
  refine ⟨fun μ ↦ sc * y μ + ((x μ).val % sc : ℕ), funext fun μ ↦ ?_, funext fun μ ↦ ?_⟩
  · have hlt : ((x μ).val % sc : ℕ) < sc := Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne sc))
    simp only [latticeCoarse]
    rw [Int.add_comm, Int.add_mul_ediv_left _ _ hs.ne', Int.ediv_eq_zero_of_lt (by positivity)
      (by exact_mod_cast hlt), zero_add]
  · have hμ := congrFun hxy μ
    simp only [cubeIndex, latticeProj] at hμ
    have hμ' : ((((x μ).val / sc : ℕ) : ℤ) : ZMod K) = (y μ : ZMod K) := by exact_mod_cast hμ
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hμ'
    simp only [latticeProj]
    conv_rhs => rw [← ZMod.natCast_zmod_val (x μ), ← Int.cast_natCast ((x μ).val)]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, hn]
    refine ⟨-k, ?_⟩
    have hv : ((x μ).val : ℤ) =
        sc * (((x μ).val / sc : ℕ) : ℤ) + (((x μ).val % sc : ℕ) : ℤ) := by
      have := Nat.div_add_mod (x μ).val sc
      exact_mod_cast this.symm
    push_cast at hk hv ⊢
    linear_combination hv - (sc : ℤ) * hk

/-- **The cubes of a reduced polymer lift into its cube neighbourhood**: on the torus `(ℤ/n)³`,
`n = s K`, every site whose cube is the reduction of a cube of a covering polymer `X` is the
reduction of a site `z` over a cube within one of `X`, and so is every forward neighbour
`z + e_μ` (`exists_latticeCoarse_eq_of_cubeIndex`, `Int.add_one_ediv_eq_ite`). -/
theorem exists_latticeProj_eq_of_cubeIndex_mem_image {n sc K : ℕ} [NeZero n] [NeZero sc]
    (hNK : sc * K = n) {X : Finset (Fin 3 → ℤ)} {x : Fin 3 → ZMod n}
    (hx : cubeIndex sc K x ∈ X.image (latticeProj K)) :
    ∃ z ∈ {z : Fin 3 → ℤ | ∃ y ∈ X, ∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1},
      latticeProj n z = x ∧ ∀ μ, z + Pi.single μ 1 ∈
        {z : Fin 3 → ℤ | ∃ y ∈ X, ∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1} := by
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 hx
  obtain ⟨z, hz, hzx⟩ := exists_latticeCoarse_eq_of_cubeIndex hNK hyx.symm
  refine ⟨z, ⟨y, hy, fun μ ↦ by rw [hz, sub_self, abs_zero]; exact zero_le_one⟩, hzx,
    fun μ ↦ ⟨y, hy, fun ν ↦ ?_⟩⟩
  have hzν : z ν / (sc : ℤ) = y ν := congrFun hz ν
  by_cases h : ν = μ
  · subst h
    simp only [latticeCoarse, Pi.add_apply, Pi.single_eq_same]
    rw [Int.add_one_ediv_eq_ite (m := sc), hzν]
    split_ifs <;> simp
  · simp only [latticeCoarse, Pi.add_apply, Pi.single_eq_of_ne h, add_zero, hzν, sub_self,
      abs_zero, zero_le_one]

end OddCover

/-! ### The seam on the covering lattice -/

/-- **The seam is exact on the covering lattice** (QED3.tex 31a47c5 l.6428–6431: the character of
the torus is carried by the seam connection `A_χ = seam α`): the seam on the reduction of a
covering link `⟨y, μ⟩` to the torus `(ℤ/N)³` is the gradient of the real potential
`λ(y) = ∑_ν α_ν ⌊y_ν / N⌋`, since `⌊(y_μ + 1) / N⌋ - ⌊y_μ / N⌋ = 1` exactly when
`y_μ ≡ -1 (mod N)` (`Int.add_one_ediv_eq_ite`). -/
theorem seam_linkEquiv_latticeProj_eq_sub {N : ℕ} [NeZero N]
    (α : Set.powersetCard (Fin 3) 1 → ℝ) (y : Fin 3 → ℤ) (μ : Fin 3) :
    seam (n := fun _ ↦ N) α (linkEquiv (latticeProj N y, μ)) =
      (∑ ν, α (Set.powersetCard.ofSingleton ν) *
          (((y + Pi.single μ 1 : Fin 3 → ℤ) ν / (N : ℤ) : ℤ) : ℝ)) -
        ∑ ν, α (Set.powersetCard.ofSingleton ν) * ((y ν / (N : ℤ) : ℤ) : ℝ) := by
  rw [CubicalCochain.seam_linkEquiv, ← Finset.sum_sub_distrib, Finset.sum_eq_single μ
    (fun ν _ hν ↦ by rw [Pi.add_apply, Pi.single_eq_of_ne hν, add_zero, sub_self])
    (fun h ↦ absurd (Finset.mem_univ μ) h)]
  simp only [latticeProj, Pi.add_apply, Pi.single_eq_same]
  rw [Int.add_one_ediv_eq_ite (m := N) (y μ)]
  split_ifs <;> push_cast <;> simp_all [mul_add]

/-! ### The seam at a polymer whose sites lift injectively -/

section Seam

variable {ρ : ℝ} {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **At a polymer whose sites lift injectively, `Ẽ₀` does not see the seam** (QED3.tex 31a47c5,
proof of thm:rgcov-step-comparison l.13195; `prop:local-determinant-expansion`, "depending only on
bonds meeting `X`" and gauge invariance, l.8283, l.8294): if the reduction to the level-zero torus
is injective on a set `R` of covering sites containing a lift `y` of every site of a cube of `X`
together with its forward neighbours `y + e_μ`, then `Ẽ₀(X, C + A_χ) = Ẽ₀(X, C)` for every
complex connection `C` and every seam connection `A_χ = seam α`: on the links read the seam is the
gradient of `∑_ν α_ν ⌊y_ν / N⌋` along the section of the reduction on `R`
(`seam_linkEquiv_latticeProj_eq_sub`), a real gauge
(`chamberLocalDeterminant_gauge_of_cubeIndex`). Hypotheses: odd `L` and the window conditions. -/
theorem chamberLocalDeterminant_zero_add_seam_of_injOn (hL : Odd L) (hLM : L ∣ M)
    (hoddM : Odd (M / L)) (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K')) (m q : ℝ)
    (X : Finset (Fin 3 → ZMod (L * K'))) (α : Set.powersetCard (Fin 3) 1 → ℝ)
    {R : Set (Fin 3 → ℤ)} (hR : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) R)
    (hXR : ∀ x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))), cubeIndex (L ^ 0 * M) (L * K') x ∈ X →
      ∃ y ∈ R, latticeProj (L ^ 0 * (L * (M * K'))) y = x ∧ ∀ μ, y + Pi.single μ 1 ∈ R)
    (C : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) :
    chamberLocalDeterminant ρ L M K' 0 m q X
        (C + fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) α b : ℝ) : ℂ)) =
      chamberLocalDeterminant ρ L M K' 0 m q X C := by
  classical
  have hlam : ∀ y ∈ R, Function.invFunOn (latticeProj (L ^ 0 * (L * (M * K')))) R
      (latticeProj (L ^ 0 * (L * (M * K'))) y) = y := fun y hy ↦ hR.leftInvOn_invFunOn hy
  symm
  refine chamberLocalDeterminant_gauge_of_cubeIndex (B := C + fun b ↦
      ((seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) α b : ℝ) : ℂ)) (B' := C)
    hL hLM hoddM h4 h3 0 m q X
    (fun x ↦ ∑ ν, α (Set.powersetCard.ofSingleton ν) *
      ((Function.invFunOn (latticeProj (L ^ 0 * (L * (M * K')))) R x ν /
        ((L ^ 0 * (L * (M * K')) : ℕ) : ℤ) : ℤ) : ℝ)) fun x μ hx ↦ ?_
  obtain ⟨y, hy, rfl, hy1⟩ := hXR x hx
  have he : latticeProj (L ^ 0 * (L * (M * K'))) y + Pi.single μ 1 =
      latticeProj (L ^ 0 * (L * (M * K'))) (y + Pi.single μ 1) := by
    rw [latticeProj_add, latticeProj_single]
  simp only [Pi.add_apply]
  rw [he, hlam _ (hy1 μ), hlam y hy, seam_linkEquiv_latticeProj_eq_sub]
  push_cast
  ring

/-- **At such a polymer `E^d₀` is the symmetrisation of the seam-free `Ẽ₀`** (QED3.tex 31a47c5
eq:local-determinant-definition l.8268–8271 at the character): under the hypotheses of
`chamberLocalDeterminant_zero_add_seam_of_injOn`,
`E^d₀(X, A) = ¼ (Ẽ₀(X, A) + Ẽ₀(X, -A) + conj Ẽ₀(X, Ā) + conj Ẽ₀(X, -Ā))` with no seam. -/
theorem chamberDeterminantTerm_zero_eq_symmetrizedTerm_of_injOn (hL : Odd L) (hLM : L ∣ M)
    (hoddM : Odd (M / L)) (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K')) (m q : ℝ)
    (X : Finset (Fin 3 → ZMod (L * K'))) (α : Set.powersetCard (Fin 3) 1 → ℝ)
    {R : Set (Fin 3 → ℤ)} (hR : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K')))) R)
    (hXR : ∀ x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))), cubeIndex (L ^ 0 * M) (L * K') x ∈ X →
      ∃ y ∈ R, latticeProj (L ^ 0 * (L * (M * K'))) y = x ∧ ∀ μ, y + Pi.single μ 1 ∈ R)
    (A : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) :
    chamberDeterminantTerm ρ L M K' 0 m q α X A =
      symmetrizedTerm (chamberLocalDeterminant ρ L M K' 0 m q X)
        fun b ↦ A (LatticeLink.equivCubicalCell.symm b) := by
  unfold chamberDeterminantTerm
  exact congrArg (fun e ↦ symmetrizedTerm e fun b ↦ A (LatticeLink.equivCubicalCell.symm b))
    (funext fun B ↦ chamberLocalDeterminant_zero_add_seam_of_injOn hL hLM hoddM h4 h3 m q X α hR
      hXR B)

/-- **`E^d₀` agrees on flat polymers when `Ẽ₀` does** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13242–13244: "the determinant integrals agree, as do their four-term
symmetrization"): for a covering polymer `X` of cubes of side `M` whose cube neighbourhood `R`
(the sites over the cubes within one of `X`) reduces injectively to the level-zero tori with
`L K'₁` and `L K'₂` cubes per side, if the seam-free terms `Ẽ₀` at the reductions of `X` agree at
any two complex connections agreeing on the reductions of the links based in `R`, then the terms
`E^d₀` at the seam connection `A_χ = seam α` agree at any two link fields agreeing there
(`chamberDeterminantTerm_zero_eq_symmetrizedTerm_of_injOn`; the agreement passes to `-A`, `Ā`,
`-Ā`). -/
theorem chamberDeterminantTerm_zero_eq_of_chamberLocalDeterminant_eq (hL : Odd L) (hLM : L ∣ M)
    (hoddM : Odd (M / L)) (h4 : 4 * L < M) {K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂]
    (h3₁ : 3 * M + L ≤ L * (M * K₁)) (h3₂ : 3 * M + L ≤ L * (M * K₂)) (m q : ℝ)
    (α : Set.powersetCard (Fin 3) 1 → ℝ) (X : Finset (Fin 3 → ℤ))
    (hR₁ : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K₁))))
      {z | ∃ y ∈ X, ∀ μ, |latticeCoarse (L ^ 0 * M) z μ - y μ| ≤ 1})
    (hR₂ : Set.InjOn (latticeProj (L ^ 0 * (L * (M * K₂))))
      {z | ∃ y ∈ X, ∀ μ, |latticeCoarse (L ^ 0 * M) z μ - y μ| ≤ 1})
    (hE : ∀ (C₁ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K₁)))) (Fin 3) 1 → ℂ)
        (C₂ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K₂)))) (Fin 3) 1 → ℂ),
        (∀ z ∈ {z | ∃ y ∈ X, ∀ μ, |latticeCoarse (L ^ 0 * M) z μ - y μ| ≤ 1}, ∀ μ,
          C₁ (linkEquiv (latticeProj (L ^ 0 * (L * (M * K₁))) z, μ)) =
            C₂ (linkEquiv (latticeProj (L ^ 0 * (L * (M * K₂))) z, μ))) →
        chamberLocalDeterminant ρ L M K₁ 0 m q (X.image (latticeProj (L * K₁))) C₁ =
          chamberLocalDeterminant ρ L M K₂ 0 m q (X.image (latticeProj (L * K₂))) C₂)
    {A₁ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K₁)))) (Fin 3) → ℂ}
    {A₂ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K₂)))) (Fin 3) → ℂ}
    (hA : ∀ z ∈ {z | ∃ y ∈ X, ∀ μ, |latticeCoarse (L ^ 0 * M) z μ - y μ| ≤ 1}, ∀ μ,
      A₁ ⟨latticeProj (L ^ 0 * (L * (M * K₁))) z, μ⟩ =
        A₂ ⟨latticeProj (L ^ 0 * (L * (M * K₂))) z, μ⟩) :
    chamberDeterminantTerm ρ L M K₁ 0 m q α (X.image (latticeProj (L * K₁))) A₁ =
      chamberDeterminantTerm ρ L M K₂ 0 m q α (X.image (latticeProj (L * K₂))) A₂ := by
  have hNK : ∀ K : ℕ, L ^ 0 * M * (L * K) = L ^ 0 * (L * (M * K)) := fun K ↦ by ring
  have hcell : ∀ {N : ℕ} (x : Fin 3 → ZMod N) (μ : Fin 3),
      LatticeLink.equivCubicalCell.symm (linkEquiv (x, μ)) =
        (⟨x, μ⟩ : LatticeLink (Fin 3 → ZMod N) (Fin 3)) :=
    fun x μ ↦ (Equiv.symm_apply_eq _).2 rfl
  rw [chamberDeterminantTerm_zero_eq_symmetrizedTerm_of_injOn hL hLM hoddM h4 h3₁ m q _ α hR₁
      (fun x hx ↦ exists_latticeProj_eq_of_cubeIndex_mem_image (hNK K₁) hx),
    chamberDeterminantTerm_zero_eq_symmetrizedTerm_of_injOn hL hLM hoddM h4 h3₂ m q _ α hR₂
      (fun x hx ↦ exists_latticeProj_eq_of_cubeIndex_mem_image (hNK K₂) hx)]
  simp only [symmetrizedTerm]
  congr 1 <;> refine hE _ _ fun z hz μ ↦ ?_ <;>
    simp only [Pi.neg_apply, Pi.star_apply, hcell, hA z hz μ]

end Seam

namespace Extraction

/-- **Scalar determinant shifts agree on flat polymers when their local terms do** (QED3.tex
31a47c5, proof of thm:rgcov-step-comparison l.13242–13244, "subtractions at `𝒞` or zero"; the
agreement of l.13095–13097 at a scalar family): if two local determinant families `E^d_i` take
equal values at the reductions of every flat covering polymer `X` at any two link fields agreeing
on the reductions of the links meeting a set `B` as in `AgreeOnFlat`, the scalar activities
`δE^det(X; 𝒜, 𝒞) = E^d(X, 𝒜 + 𝒞) - E^d(X, 𝒞)` agree on flat polymers at every two connection
domains; the common covering element is the scalar itself (`AlgHom.commutes`). -/
theorem agreeOnFlat_algebraMap_determinantShift (sc r : ℕ) {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁]
    [NeZero N₂] {s : Type*}
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ))}
    {Ed₁ : Finset (Fin 3 → ZMod K₁) → (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ) → ℂ}
    {Ed₂ : Finset (Fin 3 → ZMod K₂) → (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ) → ℂ}
    (h : ∀ X : Finset (Fin 3 → ℤ),
      ((cubeWallGraph (Fin 3) ℤ).induce (X : Set (Fin 3 → ℤ))).Connected →
      (∀ x ∈ X, ∀ y ∈ X, ∀ μ, |x μ - y μ| + (r : ℤ) < (K₁ : ℤ) ∧
        |x μ - y μ| + (r : ℤ) < (K₂ : ℤ)) →
      ∀ B : Finset (Fin 3 → ℤ), Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)) →
        Set.InjOn (latticeProj N₂) (B : Set (Fin 3 → ℤ)) →
        (∀ z, ∀ y ∈ X, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B) →
        ∀ (A₁ : LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℂ)
          (A₂ : LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℂ),
          (∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3),
            l.Meets (Pi.single · 1) (B : Set (Fin 3 → ℤ)) →
              A₁ (linkLatticeProj N₁ l) = A₂ (linkLatticeProj N₂ l)) →
          Ed₁ (X.image (latticeProj K₁)) A₁ = Ed₂ (X.image (latticeProj K₂)) A₂) :
    AgreeOnFlat sc r (s := s)
      (fun X (ζ : dom₁) ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ))
        (determinantShift Ed₁ X ζ.1))
      (fun X (ζ : dom₂) ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg N₂ sc s ×ₗ Fin 2 → ℂ))
        (determinantShift Ed₂ X ζ.1)) := by
  intro X hX hfl B hB₁ hB₂ hBX ζ₁ ζ₂ hζ
  refine ⟨algebraMap ℂ _ (determinantShift Ed₁ (X.image (latticeProj K₁)) ζ₁.1),
    (AlgHom.commutes _ _).symm, Eq.trans ?_ (AlgHom.commutes _ _).symm⟩
  dsimp only
  congr 1
  simp only [determinantShift]
  rw [h X hX hfl B hB₁ hB₂ hBX (ζ₁.1.1 + ζ₁.1.2) (ζ₂.1.1 + ζ₂.1.2) fun l hl ↦ by
      rw [Pi.add_apply, Pi.add_apply, (hζ l hl).1, (hζ l hl).2],
    h X hX hfl B hB₁ hB₂ hBX ζ₁.1.2 ζ₂.1.2 fun l hl ↦ (hζ l hl).2]

end Extraction

end AbelianGauge
