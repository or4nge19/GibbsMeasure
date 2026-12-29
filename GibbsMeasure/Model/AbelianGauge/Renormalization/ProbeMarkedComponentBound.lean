/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.AccumulatedDeterminantFlowLocal
public import GibbsMeasure.Mathlib.Algebra.BigOperators.PowersetComponents

/-!
# The components of at least two cells of the accumulated determinant at the marked field

QED3.tex 31a47c5, proof of prop:interacting-mixed-logarithm (l.18991–19007): for the determinant
part `∑_X 𝔓_*(X, 𝒞(t))` of the normalized logarithm, "The component of a determinant activity is
zero unless `X` meets every `P_c`, `c ∈ S`. Such a polymer has `d_M(X) ≥ d_sep/M - 2 ≥ 1`. Use
eq:interacting-P-bound, sum the polymers anchored at one of at most `p_β` cubes, and keep
`e^{-2 d_M(X)}` from `κ - κ₀ ≥ 2`. Its total contribution is at most
`2^{|S|} 2 exp(4) C_d M³ K_pol p_β e^{-ϑ₀ d_sep}`." The components are those of l.18949–18963,
`f_S(t) = ∑_{T ⊆ S} (-1)^{|S \ T|} f(t^T)`; at `f(t^C) = ∑_X 𝔓_k(X, ∑_{c ∈ C} t_c ĉ_c)` the cubes
`P_c` are the cubes of the stop polymers that contain an endpoint of a link where `ĉ_c ≠ 0`
(l.17271–17273).

* `sum_powerset_zsmul_sum_eq_sum_filter_of_eq_zero`: a component of a sum over polymers is the sum
  over the polymers whose own component does not vanish.
* `sum_powerset_zsmul_sum_accumulatedDeterminant_flow_eq_sum_meets`: the component with variable
  set `S` of `C ↦ ∑_X 𝔓_k(X, ∑_{c ∈ C} t_c ĉ_c)` is the sum over the polymers that meet every
  `P_c`, `c ∈ S`, of their own components.
* `exists_fermionThreshold_norm_component_accumulatedDeterminant_le`: the bound of that component
  by `2^{|S|} 2 C_d M³ ∑_{X meets every P_c} e^{-κ d_M(X)}`, and by the printed
  `2^{|S|} 2 e⁴ C_d M³ K_pol p_β e^{-ϑ₀ d_sep}` under the geometric bound of the polymer sum.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section ComponentBound

/-- **A component of a sum over polymers is the sum over the polymers whose own component does
not vanish** (QED3.tex 31a47c5 l.18997–18998 with the components of l.18949–18963): in an
additive group, if for every `X ∈ 𝒫` outside `p` the component
`∑_{C ⊆ S} (-1)^{|S \ C|} • f X C` vanishes, then the component of `C ↦ ∑_{X ∈ 𝒫} f X C` is the sum
over `X ∈ 𝒫` with `p X` of those components. -/
theorem sum_powerset_zsmul_sum_eq_sum_filter_of_eq_zero {ι α M : Type*} [AddCommGroup M]
    [DecidableEq α] (Ps : Finset ι) (S : Finset α) (f : ι → Finset α → M) (p : ι → Prop)
    [DecidablePred p]
    (h : ∀ X ∈ Ps, ¬p X → ∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • f X C = 0) :
    ∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • ∑ X ∈ Ps, f X C =
      ∑ X ∈ Ps with p X, ∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • f X C := by
  rw [sum_filter_of_ne fun X hX hne ↦ of_not_not fun hp ↦ hne (h X hX hp)]
  simp only [smul_sum]
  exact sum_comm

/-- **The component of the accumulated determinant at the marked field is a sum over the polymers
that meet every copy** (QED3.tex 31a47c5 l.18997–18998: "The component of a determinant activity
is zero unless `X` meets every `P_c`, `c ∈ S`", with the components of l.18949–18963 and locality
l.17963–17967), a THEOREM: no premise is another statement's conclusion. For real link fields
`ĉ_c` on the stop torus (the print's `ĉ_c` are the cell copies, l.17143–17158; here any real
fields), complex marks `t` and a finite set `S` of cells, on the sides of the flow below the stop
with the window of `accumulatedDeterminant_flow_congr_of_cubeIndex`: the component with variable
set `S` of `C ↦ ∑_{X ∈ 𝒫_k} 𝔓_k(X, ∑_{c ∈ C} t_c ĉ_c)` equals the sum, over the polymers
`X ∈ 𝒫_k` that meet every `P_c`, `c ∈ S`, of the component of `C ↦ 𝔓_k(X, ∑_{c ∈ C} t_c ĉ_c)`,
where `P_c` is the set of the cubes (`cubeIndex (L^k M) (L K'_k)`) containing an endpoint of a link
with `ĉ_c ≠ 0` (l.17271–17273 at the cubes of the stop polymers). Proof: a polymer that misses
`P_c` reads no link where `t_c ĉ_c ≠ 0` (`accumulatedDeterminant_flow_add_eq_of_cubeIndex`), so
its own component vanishes (`Finset.sum_powerset_neg_one_pow_card_sdiff_zsmul_eq_zero`). -/
theorem sum_powerset_zsmul_sum_accumulatedDeterminant_flow_eq_sum_meets {ρ : ℝ} (L m T K : ℕ)
    [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) (hLM : L ∣ L ^ m) (hoddM : Odd (L ^ m / L))
    (h4 : 4 * L < L ^ m) (k : ℕ) (hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)))
    (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
    (ĉ : (Fin 3 → ℕ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ)
    (t : (Fin 3 → ℕ) → ℂ) (S : Finset (Fin 3 → ℕ)) :
    ∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) •
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
          k X (fun l ↦ ∑ c ∈ C, t c * (ĉ c l : ℂ)) =
    ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k) with
        ∀ c ∈ S, ¬Disjoint X 
          (((univ : Finset (Fin 3 →
              ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
            ∃ μ, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
              (cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m T K k))),
      ∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) •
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
          k X (fun l ↦ ∑ c ∈ C, t c * (ĉ c l : ℂ)) := by
  refine sum_powerset_zsmul_sum_eq_sum_filter_of_eq_zero _ S _ _ fun X _ hp ↦ ?_
  obtain ⟨c, hc⟩ := not_forall.1 hp
  obtain ⟨hcS, hd⟩ := not_imp.1 hc
  have hdisj := not_not.1 hd
  refine Finset.sum_powerset_neg_one_pow_card_sdiff_zsmul_eq_zero hcS fun C hC ↦ ?_
  have hcC : c ∉ C := fun h ↦ notMem_erase c S (hC h)
  have hfield : (fun l ↦ ∑ c' ∈ insert c C, t c' * (ĉ c' l : ℂ)) =
      (fun l ↦ ∑ c' ∈ C, t c' * (ĉ c' l : ℂ)) + fun l ↦ t c * (ĉ c l : ℂ) := by
    funext l
    rw [Pi.add_apply, sum_insert hcC]
    exact add_comm _ _
  have hB : ∀ l, cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m T K k) l.site ∈ X →
      t c * (ĉ c l : ℂ) = 0 := fun l hl ↦ by
    by_contra hne
    have hne' : ĉ c l ≠ 0 := fun h0 ↦ hne (by rw [h0, Complex.ofReal_zero, mul_zero])
    exact Finset.disjoint_left.1 hdisj hl
      (mem_image.2 ⟨l.site, mem_filter.2 ⟨mem_univ _, l.dir, Or.inl hne'⟩, rfl⟩)
  have key := accumulatedDeterminant_flow_add_eq_of_cubeIndex (ρ := ρ) L m T K hL hL5 hLM hoddM
    h4 k hlev mj ej αχ k le_rfl X (fun l ↦ ∑ c' ∈ C, t c' * (ĉ c' l : ℂ))
    (fun l ↦ t c * (ĉ c l : ℂ)) hB
  rw [← hfield] at key
  exact key

/-- **The components of at least two cells of the accumulated determinant at the marked field**
(QED3.tex 31a47c5 l.18997–19007 in the proof of prop:interacting-mixed-logarithm, the determinant
part of `𝒢_S`; the components l.18949–18963), a REDUCTION. PREMISES, named first: (T7a) every
polymer of `𝒫_k` that meets every `P_c`, `c ∈ S`, has `d_M(X) ≥ 1` (the print: "Such a polymer has
`d_M(X) ≥ d_sep/M - 2 ≥ 1`", l.18999–19000, from `d_sep ≥ 6M + 8`); for the second conclusion also
(T7b) `∑_{X meets every P_c} e^{-κ d_M(X)} ≤ e⁴ K_pol p_β e^{-ϑ₀ d_sep}` (l.19001–19004: the
polymers anchored at one of at most `p_β` cubes, `e^{-2 d_M(X)}` kept from `κ - κ₀ ≥ 2`). WEAKER
than the print, said first: the geometric factor is a premise (not derived from the placement and
`d_sep`); then as `exists_fermionThreshold_norm_accumulatedDeterminant_markedField_le` (sup balls,
real characters (the rate `κ` before the ceiling `ē₀` is the print's order, l.20877–20880,
l.21146–21148), the existential `a` and `ē₀`, `‖t_c‖ ≤ τ` on `F` with
`τ √h C_β < e_*^{3ε}`, `e_* ≤ 1`, `ε ≤ 1`, one bound `B`, `η ≤ 1`). For `S ⊆ F` and `G(C) = ∑_{X ∈
𝒫_k} 𝔓_k(X, ∑_{c ∈ C} t_c ĉ_c)` with the cell copies `ĉ_c` at an admitted placement: (i) `‖G_S‖ ≤
2^{|S|} 2 C_d M³ ∑_{X meets every P_c} e^{-κ d_M(X)}`; (ii) under (T7b), `‖G_S‖ ≤ 2^{|S|} 2 e⁴ C_d
M³ K_pol p_β e^{-ϑ₀ d_sep}` (l.19005–19007, `K_pol = count₀`). SENTENCE TABLE (l.18997–19007):
l.18997–18998 "zero unless `X` meets every `P_c`" =
`sum_powerset_zsmul_sum_accumulatedDeterminant_flow_eq_sum_meets` (THEOREM); l.18999–19000 "`d_M(X)
≥ d_sep/M - 2 ≥ 1`" = (T7a) PREMISE; l.19001 "Use eq:interacting-P-bound" =
`exists_fermionThreshold_norm_accumulatedDeterminant_markedField_le` at every `C ⊆ S` (THEOREM); the
factor `2^{|S|}` = `Finset.norm_sum_powerset_neg_one_pow_card_sdiff_zsmul_le` (THEOREM);
l.19001–19004 anchors, `p_β`, `e^{-2 d_M}`, `κ - κ₀ ≥ 2` = (T7b) PREMISE; l.19005–19007 the total =
conclusion (ii). BINDER ORDER: as
`exists_fermionThreshold_norm_accumulatedDeterminant_markedField_le` up to `∀ τ h e e_*` and the
level charges; then `∀ ĉ` with the equation of the copies; `∀ t`; `∀ S ⊆ F`; (T7a); `∀ G` with its
equation; in (ii) `∀ p_β ϑ₀ d_sep` and (T7b): `a` and `ē₀` are uniform in the cells, the marks, the
placement, the torus, the levels and `S`. -/
theorem exists_fermionThreshold_norm_component_accumulatedDeterminant_le {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
        Real.exp (-(L * (κ - Polymer.decay₀ - 1) - κ)) ≤ 1 / 2 →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ τ h e es : ℝ, 0 ≤ τ → 0 < e → 0 < es → es ≤ 1 → es ≤ e * √h →
      η * ((L ^ k : ℕ) : ℝ) ≤ h →
      τ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) < es ^ (3 * ε) →
      (∀ j < k, ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      ∀ ĉ : (Fin 3 → ℕ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
          ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ t : (Fin 3 → ℕ) → ℂ, (∀ c ∈ F, ‖t c‖ ≤ τ) →
      ∀ S : Finset (Fin 3 → ℕ), S ⊆ F →
      (∀ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        (∀ c ∈ S, ¬Disjoint X 
          (((univ : Finset (Fin 3 →
              ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
            ∃ μ, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
              (cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m T K k)))) →
        1 ≤ Polymer.size (L * chamberFlowSide L m T K k) X) →
      ∀ G : Finset (Fin 3 → ℕ) → ℂ,
      (∀ C, G C = ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
          k X (fun l ↦ ∑ c ∈ C, t c * (ĉ c l : ℂ))) →
      ‖∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • G C‖ ≤
        2 ^ #S * (2 * (Cd * ((L ^ m : ℕ) : ℝ) ^ 3) *
          ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k) with
            ∀ c ∈ S, ¬Disjoint X 
          (((univ : Finset (Fin 3 →
              ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
            ∃ μ, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
              (cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m T K k))),
            Real.exp (-(κ * Polymer.size (L * chamberFlowSide L m T K k) X))) ∧
      ∀ pβ ϑ₀ dsep : ℝ,
        ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k) with
            ∀ c ∈ S, ¬Disjoint X 
          (((univ : Finset (Fin 3 →
              ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
            ∃ μ, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
              (cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m T K k))),
            Real.exp (-(κ * Polymer.size (L * chamberFlowSide L m T K k) X)) ≤
          Real.exp 4 * count₀ * pβ * Real.exp (-(ϑ₀ * dsep)) →
        ‖∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • G C‖ ≤
          2 ^ #S * 2 * Real.exp 4 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ * pβ *
            Real.exp (-(ϑ₀ * dsep)) := by
  obtain ⟨a, ha, H⟩ := exists_fermionThreshold_norm_accumulatedDeterminant_markedField_le hρ hρ1
    L hL hL5 hε hε1 hαh0 hαh1
  refine ⟨a, ha, fun κ hκL hrate ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκL hrate
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd
    β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0 hes1 hesh hah
    hpoly hej ĉ hĉ t ht S hSF hT7 G hG ↦ ?_⟩
  have hB2 : 0 ≤ Cd * ((L ^ m : ℕ) : ℝ) ^ 3 := by
    rw [hCd]
    exact mul_nonneg (determinantCalibConst_nonneg _ _ (Nat.cast_nonneg _)) (by positivity)
  have hfC : ∀ C : Finset (Fin 3 → ℕ), (fun l ↦ ∑ c ∈ C, t c * (ĉ c l : ℂ)) =
      fun l ↦ ∑ c ∈ C, t c * ((e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) :=
    fun C ↦ funext fun l ↦ by simp only [hĉ]
  have hG' : ∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • G C =
      ∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) •
        ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
          k X (fun l ↦ ∑ c ∈ C, t c * (ĉ c l : ℂ)) :=
    sum_congr rfl fun C _ ↦ by rw [hG C]
  have hi : ‖∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • G C‖ ≤
      2 ^ #S * (2 * (Cd * ((L ^ m : ℕ) : ℝ) ^ 3) *
        ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k) with
          ∀ c ∈ S, ¬Disjoint X 
          (((univ : Finset (Fin 3 →
              ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
            ∃ μ, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
              (cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m T K k))),
          Real.exp (-(κ * Polymer.size (L * chamberFlowSide L m T K k) X))) := by
    rw [hG', sum_powerset_zsmul_sum_accumulatedDeterminant_flow_eq_sum_meets (ρ := ρ) L m T K hL
      hL5 hLM hoddM h4 k hlev mj ej αχ ĉ t S]
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun X hX ↦ ?_
    obtain ⟨hX𝒫, hpX⟩ := mem_filter.1 hX
    refine Finset.norm_sum_powerset_neg_one_pow_card_sdiff_zsmul_le _ S fun C hC ↦ ?_
    rw [hfC C]
    exact H CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd β z η r B hη
      hη1 hr hB hβ hβz hB₁ hB₂ p v hp hadm C (fun c hc ↦ hF c (hSF (hC hc))) τ h e es hτ he hes0
      hes1 hesh hah hpoly hej t (fun c hc ↦ ht c (hSF (hC hc))) X (hT7 X hX𝒫 hpX)
  refine ⟨hi, fun pβ ϑ₀ dsep hT7b ↦ hi.trans ?_⟩
  have h2 : (0 : ℝ) ≤ 2 ^ #S := by positivity
  calc 2 ^ #S * (2 * (Cd * ((L ^ m : ℕ) : ℝ) ^ 3) *
        ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k) with
          ∀ c ∈ S, ¬Disjoint X 
          (((univ : Finset (Fin 3 →
              ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))).filter fun x ↦
            ∃ μ, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
              (cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m T K k))),
          Real.exp (-(κ * Polymer.size (L * chamberFlowSide L m T K k) X))) ≤
        2 ^ #S * (2 * (Cd * ((L ^ m : ℕ) : ℝ) ^ 3) *
          (Real.exp 4 * count₀ * pβ * Real.exp (-(ϑ₀ * dsep)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT7b
        (mul_nonneg (by norm_num) hB2)) h2
    _ = 2 ^ #S * 2 * Real.exp 4 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ * pβ *
          Real.exp (-(ϑ₀ * dsep)) := by ring

end ComponentBound

end AbelianGauge
