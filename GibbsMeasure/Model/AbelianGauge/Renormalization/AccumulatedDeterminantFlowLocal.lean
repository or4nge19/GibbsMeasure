/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedPolymerBound
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantTermMembership
public import GibbsMeasure.Model.AbelianGauge.Renormalization.NormalizedMembership
public import GibbsMeasure.Model.AbelianGauge.Renormalization.AccumulatedDeterminantLocal

/-!
# Locality of the accumulated determinant activities along the flow

QED3.tex 31a47c5 l.17963–17967: "`𝔓_j(X, ·)` … depends only on bonds meeting `X`. To see
locality under reblocking, a bond meeting `X` has, after division by `L`, an endpoint in `Y`
whenever `X̄^L = LY`." The components of the mixed logarithm use it at the stop level
(l.18997–18998: "The component of a determinant activity is zero unless `X` meets every `P_c`").

* `cubeIndex_siteCast_eq_siteCast_cubeIndex`: the cube of a relabelled site is the relabelled cube.
* `cube_site_linkCongr_siteCast_symm_mem_image`: a link based in a cube of `X` is read, after the
  change of scale, at a site whose cube lies in the class of `X`.
* `connectionScale_fst_apply_eq_of_cubeIndex`: two connections that agree on the links based over
  the class of `X` scale to connections that agree on the links based in the cubes of `X`.
* `Extraction.accumulatedDeterminant_congr_of_local_of_le`: the locality of the accumulated
  family with every per-level hypothesis asked only below a level `k`.
* `accumulatedDeterminant_flow_congr_of_cubeIndex`: at the level family of the flow, `𝔓_j(X, ·)`
  for `j ≤ k` reads only the links based in the cubes of `X`.
* `accumulatedDeterminant_flow_add_eq_of_cubeIndex`: adding a field that vanishes on the links
  based in the cubes of `X` does not change `𝔓_j(X, ·)`.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section Cast

variable {ι : Type*}

/-- **The cube of a relabelled site is the relabelled cube** (the identification of equal tori,
equal cube sides and equal coarse sides): for `T = T'`, `s = s'` and `K = K'`,
`cubeIndex s' K' (siteCast e x) = siteCast hK (cubeIndex s K x)`. -/
theorem cubeIndex_siteCast_eq_siteCast_cubeIndex {T T' s s' K K' : ℕ} (e : T = T')
    (hs : s = s') (hK : K = K') (x : ι → ZMod T) :
    cubeIndex s' K' (siteCast e x) = siteCast hK (cubeIndex s K x) := by
  subst e hs hK
  rw [siteCast_rfl, siteCast_rfl]

/-- **A link based in a cube of `X` is read, after the change of scale, at a site whose cube lies
in the class of `X`** (QED3.tex 31a47c5 l.17965–17967, for the links based in `X`; the based-link
form of `Extraction.meets_linkCongr_siteCast_symm`): if the cubes of the relabelled sites are the
classes of the cubes, `cube' ((siteCast h)⁻¹ y) = cls (cube y)`, then a link `l` with
`cube l.site ∈ X` is read at a site whose cube lies in `X.image cls`. -/
theorem cube_site_linkCongr_siteCast_symm_mem_image [Fintype ι] {M M' K K' : ℕ}
    (h : M = M') {cube : (ι → ZMod M') → ι → ZMod K} {cube' : (ι → ZMod M) → ι → ZMod K'}
    {cls : (ι → ZMod K) → ι → ZMod K'} (hc : ∀ y, cube' ((siteCast h).symm y) = cls (cube y))
    {X : Finset (ι → ZMod K)} {l : LatticeLink (ι → ZMod M') ι} (hl : cube l.site ∈ X) :
    cube' ((LatticeLink.congr (siteCast h) (Equiv.refl ι)).symm l).site ∈ X.image cls := by
  subst h
  simp only [siteCast_symm_rfl] at hc
  rw [linkCongr_siteCast_symm_rfl, hc]
  exact mem_image_of_mem cls hl

end Cast

section Scale

variable {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nu]

/-- **Two connections that agree on the links based over the class of `X` scale to connections
that agree on the links based in the cubes of `X`** (QED3.tex 31a47c5 l.17965–17967, "a bond
meeting `X` has, after division by `L`, an endpoint in `Y` whenever `X̄^L = LY`", for the links
based in `X`; the based-link form of `Extraction.agreeOnMeets_connectionScale`): with
`M N_c = N_u`, if `ζ.1 = ζ'.1` on the links whose base lies in a cube of side `L n M` of
`X.image (torusCoarse L N_c)`, then `(ζ_L).1 l = (ζ'_L).1 l` for every link `l` based in a cube
of side `n M` of `X`. -/
theorem connectionScale_fst_apply_eq_of_cubeIndex (hMN : M * Nc = Nu)
    {X : Finset (Fin 3 → ZMod (L * Nc))}
    {ζ ζ' : (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ)}
    (h : ∀ l, cubeIndex (L * n * M) Nc l.site ∈ X.image (torusCoarse L Nc) → ζ.1 l = ζ'.1 l)
    (l : LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3))
    (hl : cubeIndex (n * M) (L * Nc) l.site ∈ X) :
    (connectionScale L n Nu ζ).1 l = (connectionScale L n Nu ζ').1 l := by
  have h₁ := h _ (cube_site_linkCongr_siteCast_symm_mem_image (by ring)
    (cubeIndex_siteCast_symm hMN (by ring)) hl)
  simp only [connectionScale, h₁]

end Scale

namespace Extraction

variable {C A : ℕ → Type*} [∀ j, DecidableEq (C j)] [∀ j, NormedAddCommGroup (A j)]

/-- **The accumulated activities are local, with hypotheses below a level `k`** (QED3.tex
31a47c5 l.17964–17967): `accumulatedDeterminant_congr_of_local` with every per-level hypothesis
asked only at the levels `j < k` and only for the polymers of `𝒳_j`: if there `E_j^d(X, ·)` takes
equal values at connections related by `agree j X`, and the scaling carries
`agree (j + 1) (cls_j X)` to `agree j X`, then `𝔓_j(Y, ·)` takes equal values at connections
related by `agree j Y`, for every `j ≤ k`. -/
theorem accumulatedDeterminant_congr_of_local_of_le (𝒳 : ∀ j, Finset (Finset (C j)))
    (cls : ∀ j, Finset (C j) → Finset (C (j + 1))) (scale : ∀ j, A (j + 1) → A j)
    (Ed : ∀ j, Finset (C j) → A j → ℂ) (agree : ∀ j, Finset (C j) → A j → A j → Prop) (k : ℕ)
    (hEd : ∀ j < k, ∀ X ∈ 𝒳 j, ∀ c c', agree j X c c' → Ed j X c = Ed j X c')
    (hscale : ∀ j < k, ∀ X ∈ 𝒳 j, ∀ c c', agree (j + 1) (cls j X) c c' →
      agree j X (scale j c) (scale j c')) :
    ∀ j ≤ k, ∀ Y c c', agree j Y c c' →
      accumulatedDeterminant 𝒳 cls scale Ed j Y c =
        accumulatedDeterminant 𝒳 cls scale Ed j Y c' := by
  intro j hj
  induction j with
  | zero => exact fun _ _ _ _ ↦ rfl
  | succ j ih =>
    intro Y c c' h
    have hjk : j < k := hj
    rw [accumulatedDeterminant_succ]
    refine sum_congr rfl fun X hX ↦ ?_
    have hX𝒳 := (mem_filter.1 hX).1
    have hX' : agree j X (scale j c) (scale j c') := by
      refine hscale j hjk X hX𝒳 c c' ?_
      rw [(mem_filter.1 hX).2]
      exact h
    rw [ih hjk.le X _ _ hX']
    simp only [externalDeterminant]
    rw [hEd j hjk X hX𝒳 _ _ hX']

end Extraction

section FlowLocal

/-- Label RV133-g. LOCALITY OF 𝔓_j IN THE CARRIER'S CUBES. QED3.tex 31a47c5 l.17964–17967 ('depends
only on bonds meeting X … a bond meeting X has, after division by L, an endpoint in Y whenever X̄^L
= LY'): 𝔓_j(X, A) = 𝔓_j(X, A′) when A = A′ on every link whose BASE site lies in a cube of X, at
every level j ≤ k of the flow. In the carrier's cornered cubes (cubeIndex: corners on the multiples
of L^j M) a link based in X has an endpoint in X, so this implies the dependence on the bonds
meeting X in those cubes and is stronger there. The print's M-cubes are centred (l.7211–7212): a
link based in a cornered cube and a bond meeting a centred cube are different sets of bonds,
compared only through the carrier's cube convention. No hypothesis on the masses, charges or
characters.

**Locality of `𝔓_j` along the flow** (QED3.tex 31a47c5 l.17963–17967 at the level family
eq:interacting-P-recursion l.17957–17962), a THEOREM: no premise is another statement's
conclusion. STRONGER than the print, said first: the print's `𝔓_j(X, ·)` "depends only on bonds
meeting `X`"; here it depends only on the links BASED in the cubes of `X`
(`cubeIndex (L^j M) (L K'_j)`). On the sides `K'_j = chamberFlowSide L m T K j` below the stop,
cube side `M = L^m` with the window `L ∣ M`, `M / L` odd, `4 L < M`, odd `L ≥ 5`, every level
`j ≤ k`, polymer `X`, masses, charges and characters: if `A = A'` on every link based in a cube
of `X`, then `𝔓_j(X, A) = 𝔓_j(X, A')`. Proof:
`Extraction.accumulatedDeterminant_congr_of_local_of_le`
with `chamberDeterminantTerm_congr_of_cubeIndex` at every level `j < k` (`3 M + L ≤ L M K'_j` from
`K'_j ≥ 13`, derived from the side data) and the transport of agreement through the scaling: a
link based in a cube of `X` is read at level `j + 1` at a site whose cube is
`siteCast (torusCoarse L K'_j (cube))` (`cubeIndex_siteCast_symm`,
`cubeIndex_siteCast_eq_siteCast_cubeIndex`), a cube of the class `X̄^L / L`. -/
theorem accumulatedDeterminant_flow_congr_of_cubeIndex {ρ : ℝ} (L m T K : ℕ) [NeZero L]
    (hL : Odd L) (hL5 : 5 ≤ L) (hLM : L ∣ L ^ m) (hoddM : Odd (L ^ m / L)) (h4 : 4 * L < L ^ m)
    (k : ℕ) (hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) (mj ej : ℕ → ℝ)
    (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) :
    ∀ j ≤ k, ∀ (X : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K j)))
      (A A' : LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
        (Fin 3) → ℂ),
      (∀ l, cubeIndex (L ^ j * L ^ m) (L * chamberFlowSide L m T K j) l.site ∈ X →
        A l = A' l) →
      accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
            (ej j) (αχ j))
          j X A =
      accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
            (ej j) (αχ j))
          j X A' := by
  have hside : ∀ j < k, chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) :=
    fun j hj ↦ chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2
  have hK13 : ∀ j < k, 13 ≤ chamberFlowSide L m T K j := by
    intro j hj
    have h1 := (hlev j hj).1
    have h2 := (hlev j hj).2
    unfold chamberFlowSide
    calc 13 ≤ L ^ 2 := by nlinarith
      _ ≤ L ^ (T + (K - j) - m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  refine Extraction.accumulatedDeterminant_congr_of_local_of_le
    (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
    (A := fun j ↦ LatticeLink
      (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
    _ _ _ _ (fun j X c c' ↦ ∀ l, cubeIndex (L ^ j * L ^ m) (L * chamberFlowSide L m T K j)
      l.site ∈ X → c l = c' l) k ?hEd ?hscale
  case hEd =>
    intro j hj X _ c c' h
    have h3 : 3 * L ^ m + L ≤ L * (L ^ m * chamberFlowSide L m T K j) :=
      three_mul_add_le_mul_mul_of_thirteen_le (by omega)
        (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (NeZero.ne L))) (hK13 j hj)
    exact chamberDeterminantTerm_congr_of_cubeIndex (ρ := ρ) hL hLM hoddM h4 h3 j (mj j) (ej j)
      (αχ j) X (A := c') (A' := c) h
  case hscale =>
    intro j hj X _ c c' h
    simp only [dite_eq_left (hside j hj)] at h ⊢
    intro l hl
    have key : ∀ l' : LatticeLink
        (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3),
        cubeIndex (L * L ^ j * L ^ m) (chamberFlowSide L m T K j) l'.site ∈
          X.image (torusCoarse L (chamberFlowSide L m T K j)) →
        c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) (hside j hj)))
          (Equiv.refl (Fin 3)) l') =
        c' (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) (hside j hj)))
          (Equiv.refl (Fin 3)) l') := by
      intro l' hl'
      refine h _ ?_
      change cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1))
        (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) (hside j hj)) l'.site) ∈ _
      rw [cubeIndex_siteCast_eq_siteCast_cubeIndex
        (outputSide_eq_of_eq_mul L j (L ^ m) (hside j hj))
        (show L * L ^ j * L ^ m = L ^ (j + 1) * L ^ m by ring) (hside j hj)]
      exact Finset.mem_map.2 ⟨_, hl', rfl⟩
    exact connectionScale_fst_apply_eq_of_cubeIndex (n := L ^ j) (L := L) (M := L ^ m)
      (Nc := chamberFlowSide L m T K j) (Nu := L ^ m * chamberFlowSide L m T K j) rfl key l hl

/-- **A field that vanishes on the links based in the cubes of `X` does not change `𝔓_j(X, ·)`**
(QED3.tex 31a47c5 l.17963–17967, the form used at l.18997–18998: a copy absent from the links
read by `X` leaves the activity unchanged), a THEOREM:
`accumulatedDeterminant_flow_congr_of_cubeIndex`
at `A + B` and `A`. -/
theorem accumulatedDeterminant_flow_add_eq_of_cubeIndex {ρ : ℝ} (L m T K : ℕ) [NeZero L]
    (hL : Odd L) (hL5 : 5 ≤ L) (hLM : L ∣ L ^ m) (hoddM : Odd (L ^ m / L)) (h4 : 4 * L < L ^ m)
    (k : ℕ) (hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) (mj ej : ℕ → ℝ)
    (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) :
    ∀ j ≤ k, ∀ (X : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K j)))
      (A B : LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
        (Fin 3) → ℂ),
      (∀ l, cubeIndex (L ^ j * L ^ m) (L * chamberFlowSide L m T K j) l.site ∈ X →
        B l = 0) →
      accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
            (ej j) (αχ j))
          j X (A + B) =
      accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
            (ej j) (αχ j))
          j X A :=
  fun j hj X A B hB ↦ accumulatedDeterminant_flow_congr_of_cubeIndex (ρ := ρ) L m T K hL hL5 hLM
    hoddM h4 k hlev mj ej αχ j hj X (A + B) A fun l hl ↦ by
      rw [Pi.add_apply, hB l hl, add_zero]

end FlowLocal

end AbelianGauge
