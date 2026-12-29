/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxTwoLayerTransport
public import GibbsMeasure.Model.AbelianGauge.DiagonalTwoLayerLinear

/-!
# The approximate reflection identity of a curvature character on the diagonal tori

QED3.tex 31a47c5:4076–4084 (the proof of eq:diag-character-reflection): "Apply
thm:diag-polynomial-reduction to `P` and its reflection, and prop:diag-two-layer-principle to each
two-layer term". At a curvature character `P = φ_β` and a coordinate cut reflection `θ_c` of the
link plane `x_μ = t₀ + ½`, on `D_i` with the tilted laws: for every `η > 0` there is `t₁ > 0` with
`|μᵢᵗ(φ_β^{θ_c}) - μᵢᵗ(φ_β^1)| ≤ (C_θ + C₁) t + η` for `0 ≤ t < t₁` and all large `i`
(`φ_β^g = isometryPull r pᵢ g S S' (boxCurvatureChar r B (pᵢ ∘ R_g) β)`, the LINEAR transport with
the spin intertwiner of the mirror; at `g = 1` the transport of the untransported character).

* `boxPush_apply_eq_boxPush_id`, `coboundary_mul_boxPush_apply`: a box cochain and the curl of a
  real shift read on a torus injective near the box are read on `ℤ^{n+1}`.
* `boxCharWeight`, `boxCharTermWeight`, `sum_coboundary_boxPush_sq`,
  `sum_boxPush_mul_coboundary_boxPush`, `sum_boxPush_add_mul_coboundary_intShift`: the weights
  `K = e^{‖dU‖²/2 + ⟨β, dU⟩}` and `e^{⟨χ, dₓ⟩}` of the two-layer reduction `Y_P` do not depend on
  the torus (for tori injective on the box and its unit neighbourhood).
* `tiltedValue_isometryPull_boxCharTwoLayer`,
  `tiltedValue_isometryPull_boxCharTwoLayer_eq_weight`: the transported reduction is the
  weighted sum of the transported terms, with the torus-independent weights.
* `exists_pos_norm_tiltedValue_twoLayerTerm_mirror_sub_le`: per two-layer term, the cover
  readings (`exists_twoLayerTerm_eq_cover` at `θ_c` and at `1`) and the two-layer principle for the
  linear transport (`diag_two_layer_principle_linear`).
* `exists_norm_tiltedValue_mirror_boxCurvatureChar_sub_le`: the statement on `D_i`.

A REDUCTION at the curvature characters (`Ψ = 1`): the source statement at the full class `𝒫`
(real `δ_a` with fermions) stays OPEN (Divergences C10-DIAG-CONSUMERS).
-/

@[expose] public section

noncomputable section

open Finset CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm MeasureTheory Matrix

namespace AbelianGauge

/-! ### The weights of the reduction do not depend on the torus -/

section Weights

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {X : Type*} [AddCommGroup X] [DecidableEq X]
  {p : (Fin (n + 1) → ℤ) →+ X}

/-- **A box cochain read on a torus near the box is read on `ℤ^{n+1}`**: if `p` is injective on a
set `B₁ ⊇ B` containing the site `z`, the torus value at a cell based at `p z` is the value of the
restriction of the cochain to `B` at the cell based at `z`. -/
theorem boxPush_apply_eq_boxPush_id {R : Type*} [AddCommMonoid R] {k : ℕ}
    {B₁ : Set (Fin (n + 1) → ℤ)} (hp : Set.InjOn p B₁) (hB : (B : Set (Fin (n + 1) → ℤ)) ⊆ B₁)
    {z : Fin (n + 1) → ℤ} (hz : z ∈ B₁)
    (f : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k → R) (c : CubicalCell X (Fin (n + 1)) k)
    (hc : c.site = p z) :
    boxPush B p f c = boxPush B (AddMonoidHom.id (Fin (n + 1) → ℤ)) f ⟨z, c.dirs⟩ := by
  unfold boxPush
  refine Finset.sum_congr (Finset.filter_congr fun x hx ↦ ?_) fun _ _ ↦ rfl
  rw [hc]
  exact ⟨fun h ↦ hp (hB hx) hz h, fun h ↦ congrArg p h⟩

/-- **A real multiple of an integer box cochain read on a torus near the box.** -/
theorem mul_boxPush_apply_mk (a : ℝ) {B₁ : Set (Fin (n + 1) → ℤ)} (hp : Set.InjOn p B₁)
    (hB : (B : Set (Fin (n + 1) → ℤ)) ⊆ B₁) {z : Fin (n + 1) → ℤ} (hz : z ∈ B₁)
    (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ)
    (D : Set.powersetCard (Fin (n + 1)) 1) :
    a * ((boxPush B p κ ⟨p z, D⟩ : ℤ) : ℝ) =
      a * ((boxPush B (AddMonoidHom.id (Fin (n + 1) → ℤ)) κ ⟨z, D⟩ : ℤ) : ℝ) := by
  rw [boxPush_apply_eq_boxPush_id hp hB hz κ (c := ⟨p z, D⟩) rfl]

/-- **The curl of a real shift read on a torus near the box is read on `ℤ^{n+1}`**: for `p`
injective on a set `B₁` containing the unit neighbourhood of `B`, at a plaquette based at `p x`,
`x ∈ B`, the curl of `a κ_X` (`a = 2π/r` for the shifts `intShift r κ_X`) is the curl on
`ℤ^{n+1}` of `a` times the restriction of `κ` to `B` (`coboundary_comp_addMonoidHom`,
`coboundary_eq_of_eq_on_faces`). -/
theorem coboundary_mul_boxPush_apply (a : ℝ) {B₁ : Set (Fin (n + 1) → ℤ)}
    (hp : Set.InjOn p B₁)
    (hB₁ : ∀ x ∈ B, ∀ v : Fin (n + 1) → ℤ, (∀ μ, |v μ| ≤ 1) → x + v ∈ B₁)
    (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) {x : Fin (n + 1) → ℤ} (hx : x ∈ B)
    (I : Set.powersetCard (Fin (n + 1)) 2) :
    coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (fun b ↦ a * ((boxPush B p κ b : ℤ) : ℝ))
        ⟨p x, I⟩ =
      coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
        (fun b ↦ a * ((boxPush B (AddMonoidHom.id (Fin (n + 1) → ℤ)) κ b : ℤ) : ℝ)) ⟨x, I⟩ := by
  have hB : (B : Set (Fin (n + 1) → ℤ)) ⊆ B₁ := fun y hy ↦ by
    simpa using hB₁ y hy 0 fun _ ↦ by simp
  have e := congrFun (coboundary_comp_addMonoidHom p
    (e := fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
    (e' := fun ν ↦ p (Pi.single ν 1)) (fun _ ↦ rfl) (k := 1)
      (fun b ↦ a * ((boxPush B p κ b : ℤ) : ℝ)))
      (⟨x, I⟩ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2)
  refine e.symm.trans (coboundary_eq_of_eq_on_faces fun j b ↦ ?_)
  have hz : ((⟨x, I⟩ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2).face
      (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) j b).site ∈ B₁ := by
    rw [face_site]
    rcases b with _ | _
    · simpa using hB₁ x hx 0 fun _ ↦ by simp
    · simpa using hB₁ x hx _ (abs_single_le (j : Fin (n + 1)))
  exact mul_boxPush_apply_mk a hp hB hz κ _

variable [Fintype X]

/-- **`‖dU‖²` read on a torus injective on the box is read on `ℤ^{n+1}`** (`U` at depth `1`). -/
theorem sum_coboundary_boxPush_sq (hp : Set.InjOn p B)
    {U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hU : ∀ b, U b ≠ 0 → IsInnerIn B 1 b.site) :
    ∑ σ, coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ ^ 2 =
      ∑ x ∈ B, ∑ I, coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
        U ⟨x, I⟩ ^ 2 := by
  simp only [coboundary_boxPush hp hU]
  exact sum_boxPush hp _ (fun _ v ↦ v ^ 2) fun _ ↦ by ring

/-- **`⟨β, dU⟩` read on a torus injective on the box is read on `ℤ^{n+1}`.** -/
theorem sum_boxPush_mul_coboundary_boxPush (hp : Set.InjOn p B)
    (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ)
    {U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hU : ∀ b, U b ≠ 0 → IsInnerIn B 1 b.site) :
    ∑ σ, boxPush B p β σ * coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ =
      ∑ x ∈ B, ∑ I, β ⟨x, I⟩ *
        coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 U ⟨x, I⟩ := by
  simp only [coboundary_boxPush hp hU]
  refine (sum_boxPush hp β (fun c v ↦ v * boxPush B p
    (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 U) c)
      fun _ ↦ zero_mul _).trans (Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl
        fun I _ ↦ congrArg (_ * ·) (boxPush_apply_of_mem hp _ hx _ rfl))

/-- **`⟨χ, dₓ⟩` read on a torus injective near the box is read on `ℤ^{n+1}`**: for `p` injective
on a set `B₁` containing the unit neighbourhood of `B`, `χ = β + dU` (`U` at depth `1`) and an
integer link cochain `κ`, `∑_σ χ_X(σ) d((2π/r) κ_X)(σ)` is the sum over the cells based in `B` of
`χ` times the curl of `(2π/r)` times the restriction of `κ` to `B`. -/
theorem sum_boxPush_add_mul_coboundary_intShift {r : ℝ} {B₁ : Set (Fin (n + 1) → ℤ)}
    (hp : Set.InjOn p B₁)
    (hB₁ : ∀ x ∈ B, ∀ v : Fin (n + 1) → ℤ, (∀ μ, |v μ| ≤ 1) → x + v ∈ B₁)
    (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ)
    {U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hU : ∀ b, U b ≠ 0 → IsInnerIn B 1 b.site)
    (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) :
    ∑ σ, (boxPush B p β σ + coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ) *
        coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (intShift r (boxPush B p κ)) σ =
      ∑ x ∈ B, ∑ I, (β ⟨x, I⟩ +
        coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 U ⟨x, I⟩) *
          coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
            (fun b ↦ 2 * Real.pi / r *
              ((boxPush B (AddMonoidHom.id (Fin (n + 1) → ℤ)) κ b : ℤ) : ℝ)) ⟨x, I⟩ := by
  have hpB : Set.InjOn p B := hp.mono fun y hy ↦ by simpa using hB₁ y hy 0 fun _ ↦ by simp
  have e : ∀ σ, boxPush B p β σ + coboundary (fun ν ↦ p (Pi.single ν 1)) 1 (boxPush B p U) σ =
      boxPush B p (β + coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
        (Pi.single ν 1)) 1 U) σ := fun σ ↦ by
    rw [coboundary_boxPush hpB hU σ, boxPush_add]
    rfl
  simp only [e]
  exact (sum_boxPush hpB _ (fun c v ↦ v * coboundary (fun ν ↦ p (Pi.single ν 1)) 1
    (intShift r (boxPush B p κ)) c) fun _ ↦ zero_mul _).trans (Finset.sum_congr rfl
      fun x hx ↦ Finset.sum_congr rfl fun I _ ↦
        congrArg (_ * ·) (coboundary_mul_boxPush_apply (2 * Real.pi / r) hp hB₁ κ hx I))

omit [DecidableEq X] [Fintype X] in
variable (B) in
/-- **The weight `K = e^{‖dU‖²/2 + ⟨β, dU⟩}` of the two-layer reduction of a curvature character**
on `ℤ^{n+1}` through the box: its value on every torus injective on the box
(`tiltedValue_isometryPull_boxCharTwoLayer_eq_weight`). -/
def boxCharWeight (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ)
    (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) : ℝ :=
  Real.exp ((∑ x ∈ B, ∑ I, coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
    (Pi.single ν 1)) 1 U ⟨x, I⟩ ^ 2) / 2 + ∑ x ∈ B, ∑ I, β ⟨x, I⟩ *
      coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 U ⟨x, I⟩)

omit [DecidableEq X] [Fintype X] in
variable (B) in
/-- **The weight `e^{⟨χ, dₓ⟩}` of a two-layer term** with integer link cochain `κ`
(`χ = β + dU`, `dₓ = d((2π/r) κ)`), on `ℤ^{n+1}` through the box: its value on every torus
injective on the unit neighbourhood of the box. -/
def boxCharTermWeight (r : ℝ) (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ)
    (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) : ℝ :=
  Real.exp (∑ x ∈ B, ∑ I, (β ⟨x, I⟩ +
    coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 U ⟨x, I⟩) *
      coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
        (fun b ↦ 2 * Real.pi / r *
          ((boxPush B (AddMonoidHom.id (Fin (n + 1) → ℤ)) κ b : ℤ) : ℝ)) ⟨x, I⟩)

omit [DecidableEq X] [Fintype X] in
/-- **A finite set containing the unit neighbourhood of a box.** -/
theorem exists_finset_add_mem (B : Finset (Fin (n + 1) → ℤ)) :
    ∃ B₁ : Finset (Fin (n + 1) → ℤ),
      ∀ x ∈ B, ∀ v : Fin (n + 1) → ℤ, (∀ μ, |v μ| ≤ 1) → x + v ∈ B₁ :=
  ⟨(B ×ˢ Fintype.piFinset fun _ ↦ Finset.Icc (-1 : ℤ) 1).image fun z ↦ z.1 + z.2,
    fun x hx v hv ↦ Finset.mem_image.2 ⟨(x, v), Finset.mem_product.2 ⟨hx,
      Fintype.mem_piFinset.2 fun μ ↦ Finset.mem_Icc.2 (abs_le.1 (hv μ))⟩, rfl⟩⟩

end Weights

/-! ### The transported reduction as a weighted sum of transported terms -/

section Expansion

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {r : ℝ}
  {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

/-- **The transported reduction is the weighted sum of the transported terms**: for every lattice
isometry `g` with a linear spin intertwiner `(S, S')`, on every torus `p`,
`μ^t((Y_P)^g) = K ∑ₓ e^{⟨χ, dₓ⟩} μ^t((φ_χ x.1)^g)` with the weights read on the reflected torus
(`tiltedValue_pullback`, `tiltedValue_boxCharTwoLayer`, `tiltedValue_pullback` per term). -/
theorem tiltedValue_isometryPull_boxCharTwoLayer (p : (Fin (n + 1) → ℤ) →+ X)
    (g : AffineSignedPerm (Fin (n + 1))) {S S' : Matrix s s ℂ} (hSS' : S * S' = 1)
    (hS : ∀ v, S * spinMatrix γ v * S' = spinMatrix γ (g.right • v))
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (hr : 0 < r)
    (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ)) (t : ℝ)
    (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ)
    (U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    (L : List (ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) ×
      (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ))) :
    tiltedValue p γ w ρ M τ r cV t
        (isometryPull r p g S S' (boxCharTwoLayer r B (reflectedTorus p g) β U L)) =
      (Real.exp ((∑ σ, coboundary (fun ν ↦ reflectedTorus p g (Pi.single ν 1)) 1
          (boxPush B (reflectedTorus p g) U) σ ^ 2) / 2 +
        ∑ σ, boxPush B (reflectedTorus p g) β σ * coboundary
          (fun ν ↦ reflectedTorus p g (Pi.single ν 1)) 1 (boxPush B (reflectedTorus p g) U) σ) :
            ℂ) *
      (L.map fun x ↦ (Real.exp (∑ σ, (boxPush B (reflectedTorus p g) β σ +
        coboundary (fun ν ↦ reflectedTorus p g (Pi.single ν 1)) 1
          (boxPush B (reflectedTorus p g) U) σ) *
            coboundary (fun ν ↦ reflectedTorus p g (Pi.single ν 1)) 1
              (intShift r (boxPush B (reflectedTorus p g) x.2)) σ) : ℂ) *
        tiltedValue p γ w ρ M τ r cV t (isometryPull r p g S S' (fun c ↦
          RandomField.char (boxCharExp B (reflectedTorus p g) β U) (fieldStrength _ r 1 c) •
            boxIntegrand (reflectedTorus p g) x.1 c))).sum := by
  have hS' : ∀ v, S * spinMatrix γ v * S' =
      spinMatrix γ ((torusIsometry p g).signedPerm • v) := fun v ↦ by
    rw [signedPerm_torusIsometry]
    exact hS v
  refine ((torusIsometry p g).tiltedValue_pullback w ρ M τ hr hSS' hS' cV t
    (boxCharTwoLayer r B (reflectedTorus p g) β U L)).symm.trans
      ((tiltedValue_boxCharTwoLayer γ w ρ M (reflectedTorus p g) _ hr _ t β U L).trans
        (congrArg (_ * ·) (congrArg List.sum (List.map_congr_left fun x _ ↦
          congrArg (_ * ·) ?_))))
  exact (torusIsometry p g).tiltedValue_pullback w ρ M τ hr hSS' hS' cV t _

/-- **The transported reduction with the torus-independent weights**: on a torus whose reflected
torus by `g` is injective on a set `B₁` containing the unit neighbourhood of the box, for `U` at
depth `1`, `μ^t((Y_P)^g) = K ∑ₓ e^{⟨χ, dₓ⟩} μ^t((φ_χ x.1)^g)` with `K = boxCharWeight B β U` and
`e^{⟨χ, dₓ⟩} = boxCharTermWeight B r β U x.2` (the same at every `g` and on every such torus). -/
theorem tiltedValue_isometryPull_boxCharTwoLayer_eq_weight (p : (Fin (n + 1) → ℤ) →+ X)
    (g : AffineSignedPerm (Fin (n + 1))) {S S' : Matrix s s ℂ} (hSS' : S * S' = 1)
    (hS : ∀ v, S * spinMatrix γ v * S' = spinMatrix γ (g.right • v))
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (hr : 0 < r)
    (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ)) (t : ℝ)
    {B₁ : Set (Fin (n + 1) → ℤ)} (hp : Set.InjOn (reflectedTorus p g) B₁)
    (hB₁ : ∀ x ∈ B, ∀ v : Fin (n + 1) → ℤ, (∀ μ, |v μ| ≤ 1) → x + v ∈ B₁)
    (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 → ℝ)
    {U : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hU : ∀ b, U b ≠ 0 → IsInnerIn B 1 b.site)
    (L : List (ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) ×
      (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ))) :
    tiltedValue p γ w ρ M τ r cV t
        (isometryPull r p g S S' (boxCharTwoLayer r B (reflectedTorus p g) β U L)) =
      (boxCharWeight B β U : ℂ) * (L.map fun x ↦ (boxCharTermWeight B r β U x.2 : ℂ) *
        tiltedValue p γ w ρ M τ r cV t (isometryPull r p g S S' (fun c ↦
          RandomField.char (boxCharExp B (reflectedTorus p g) β U) (fieldStrength _ r 1 c) •
            boxIntegrand (reflectedTorus p g) x.1 c))).sum := by
  have hpB : Set.InjOn (reflectedTorus p g) B :=
    hp.mono fun y hy ↦ by simpa using hB₁ y hy 0 fun _ ↦ by simp
  refine (tiltedValue_isometryPull_boxCharTwoLayer γ w ρ M p g hSS' hS τ hr cV t β U L).trans
    (congrArg₂ (· * ·) ?_ (congrArg List.sum (List.map_congr_left fun x _ ↦
      congrArg (· * _) ?_)))
  · rw [boxCharWeight, sum_coboundary_boxPush_sq hpB hU,
      sum_boxPush_mul_coboundary_boxPush hpB β hU]
  · rw [boxCharTermWeight, sum_boxPush_add_mul_coboundary_intShift hp hB₁ β hU x.2]

end Expansion

/-! ### Finitely many terms -/

section Finite

/-- **Finitely many eventual small-tilt statements hold together**: from `t₁ₓ > 0` for each `x`
of a list, `t₁ = min t₁ₓ > 0` serves all of them, eventually in `i`. -/
theorem exists_pos_eventually_forall_mem_list {ι : Type*} (L : List ι) {Q : ι → ℕ → ℝ → Prop}
    (h : ∀ x ∈ L, ∃ t₁ : ℝ, 0 < t₁ ∧
      ∀ᶠ i in Filter.atTop, ∀ t : ℝ, 0 ≤ t → t < t₁ → Q x i t) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ᶠ i in Filter.atTop, ∀ x ∈ L, ∀ t : ℝ, 0 ≤ t → t < t₁ → Q x i t := by
  induction L with
  | nil => exact ⟨1, one_pos, Filter.Eventually.of_forall fun _ x hx ↦ by simp at hx⟩
  | cons y L ih =>
    obtain ⟨s, hs, hy⟩ := h y List.mem_cons_self
    obtain ⟨s', hs', hL⟩ := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    refine ⟨min s s', lt_min hs hs', ?_⟩
    filter_upwards [hy, hL] with i hi hi' x hx t ht ht'
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hi t ht (ht'.trans_le (min_le_left _ _))
    · exact hi' x hx t ht (ht'.trans_le (min_le_right _ _))

/-- **The weighted difference of two weighted sums**:
`‖K ∑ₓ aₓ Tₓ - K ∑ₓ aₓ T'ₓ‖ ≤ ‖K‖ (∑ₓ ‖aₓ‖) ε` when every `‖Tₓ - T'ₓ‖ ≤ ε`. -/
theorem norm_mul_list_sum_sub_le {ι : Type*} (L : List ι) (K : ℂ) (a T T' : ι → ℂ) {ε : ℝ}
    (h : ∀ x ∈ L, ‖T x - T' x‖ ≤ ε) :
    ‖K * (L.map fun x ↦ a x * T x).sum - K * (L.map fun x ↦ a x * T' x).sum‖ ≤
      ‖K‖ * (L.map fun x ↦ ‖a x‖).sum * ε := by
  rw [← mul_sub, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_list_sum_map_sub_le L _ _ (fun x ↦ ‖a x‖ * ε)
    fun x hx ↦ ?_).trans_eq (List.sum_map_mul_right _ _ _)) (norm_nonneg _)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (h x hx) (norm_nonneg _)

/-- `X (η / (X + 1)) ≤ η` for `X, η ≥ 0`. -/
theorem mul_div_add_one_le {X η : ℝ} (hX : 0 ≤ X) (hη : 0 ≤ η) : X * (η / (X + 1)) ≤ η := by
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  nlinarith

/-- **Three steps**: `‖a - d‖ ≤ x + y + z` from `‖a - b‖ ≤ x`, `‖b - c‖ ≤ y`, `‖d - c‖ ≤ z`. -/
theorem norm_sub_le_of_le_of_le_of_le {E : Type*} [SeminormedAddCommGroup E] {a b c d : E}
    {x y z : ℝ} (h₁ : ‖a - b‖ ≤ x) (h₂ : ‖b - c‖ ≤ y) (h₃ : ‖d - c‖ ≤ z) :
    ‖a - d‖ ≤ x + y + z :=
  (norm_sub_le_norm_sub_add_norm_sub a c d).trans (add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub a b c).trans (add_le_add h₁ h₂))
    ((norm_sub_rev c d).trans_le h₃))

end Finite

/-! ### Per two-layer term: the two-layer principle on the cover readings -/

section Term

open Classical in
/-- **The two-layer principle at a two-layer term of a reduced curvature character, on `D_i`**
(QED3.tex 31a47c5:3420–3443 and :4076–4084): with the standing data of
`exists_charTwoLayer_forall_isometry_diagTorus` (every sequence of covering presentations
`(τᵢ, bᵢ)` of `D_i` eventually trivial on finite sets), for a two-layer box integrand `Y` at the
link plane `x_μ = t₀ + ½`, depth `D ≥ 1`, and a reduced exponent `χ = β + dU` with `d*χ` on the
slab links of `t₀, t₀ + 1`: for every `η > 0` there is `t₁ > 0` such that for all large `i` and
`0 ≤ t < t₁`, `|μᵢᵗ((φ_χ Y)^{θ_c}) - μᵢᵗ((φ_χ Y)^1)| ≤ η`, `θ_c = mirrorReflection e_μ (2t₀ + 1)`
with the spin intertwiner `S = γ₅ γ_μ`, `S' = γ_μ γ₅` (`spinIntertwiner_mirror_single_pauli`). Both
transports are cover readings of `ℓ_{θ_c} P` and `P`, `P ∈ 𝒫₁(c)` (`exists_twoLayerTerm_eq_cover`,
`obsIsometry_one_one`), compared by `diag_two_layer_principle_linear`. `t₁` depends on `η` and on
the data (`Y`, `β`, `U`, the tilt, the chamber data), not on `i` nor on the presentations. -/
theorem exists_pos_norm_tiltedValue_twoLayerTerm_mirror_sub_le {n k' : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) {q r : ℝ} (hq : 0 < q)
    (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1)
    (M : ℝ) (hk' : ∀ᶠ i in Filter.atTop, n i = 2 * k' i) {A : Fin 3 → ℤ} (hA0 : Even (A 0))
    (hA1 : Even (A 1)) (hA2 : Odd (A 2))
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {rO : ℝ} {yO : Fin 3 → ℝ}
    (hOsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO)
    (hrOh : 8 * rO + 8 < h) {B : Finset (Fin 3 → ℤ)}
    [∀ i, Fintype ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    [∀ i, LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2))]
    [∀ i, Fintype (torusWallGroup diagFrame A (2 * h)
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    (τ : ∀ i, CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) (Fin 3) 1 → Circle)
    (bD : ℕ → (Fin 3 → ℤ) → Circle)
    (hτ : ∀ᶠ i in Filter.atTop, ∀ y ν, τ i (linkEquiv (QuotientAddGroup.mk' (frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) y, ν)) =
        (bD i y)⁻¹ * bD i (y + Pi.single ν 1))
    (hbD : ∀ᶠ i in Filter.atTop, ∀ y,
      bD i (y + (k' i : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD i y ∧
      bD i (y + ((2 * k' i : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD i y ∧
      bD i (y + ((2 * k' i : ℕ) : ℤ) • Pi.single 2 1) = -bD i y)
    (hb1 : ∀ T : Finset (Fin 3 → ℤ), ∀ᶠ i in Filter.atTop, ∀ y ∈ T, bD i y = 1)
    {μ : Fin 3} {t₀ : ℤ} {D D' : ℕ} (hD : 1 ≤ D) (hDD' : D ≤ D')
    {β : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ} {U : CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ}
    (hβ : ∀ σ, β σ ≠ 0 → σ.site ∈ B) (hU : ∀ b, U b ≠ 0 → IsInnerIn B 1 b.site)
    (hδ : ∀ b, codiff (fun ν ↦ (AddMonoidHom.id (Fin 3 → ℤ)) (Pi.single ν 1)) 1
      (β + coboundary (fun ν ↦ (AddMonoidHom.id (Fin 3 → ℤ)) (Pi.single ν 1)) 1 U) b ≠ 0 →
        b ∈ boxSlabLinks B μ t₀ 1 D')
    {Y : ExteriorAlgebra (BoxCoeff 2 r) (BoxSpinor B (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → BoxCoeff 2 r)}
    (hY : IsBoxTwoLayer B (Fin 2 ⊕ Fin 2) μ t₀ D Y) {η : ℝ} (hη : 0 < η) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ᶠ i in Filter.atTop, ∀ t : ℝ, 0 ≤ t → t < t₁ →
      ‖tiltedValue (QuotientAddGroup.mk' (frameLattice diagFrame
          ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (τ i) r
          (arrayTilt diagFrame A (2 * h)
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) t
          (isometryPull r (QuotientAddGroup.mk' (frameLattice diagFrame
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
            (mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply])
              (2 * t₀ + 1))
            (fromBlocks 0 1 1 0 * fromBlocks (pauli μ) 0 0 (-pauli μ))
            (fromBlocks (pauli μ) 0 0 (-pauli μ) * fromBlocks 0 1 1 0) (fun c ↦
              RandomField.char (boxCharExp B (reflectedTorus (QuotientAddGroup.mk'
                (frameLattice diagFrame ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ),
                  ((2 * k' i : ℕ) : ℤ)])) (mirrorReflection (Pi.single μ 1)
                    (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1))) β U)
                (fieldStrength _ r 1 c) •
              boxIntegrand (reflectedTorus (QuotientAddGroup.mk' (frameLattice diagFrame
                ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
                (mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply])
                  (2 * t₀ + 1))) Y c)) -
        tiltedValue (QuotientAddGroup.mk' (frameLattice diagFrame
          ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (τ i) r
          (arrayTilt diagFrame A (2 * h)
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) t
          (isometryPull r (QuotientAddGroup.mk' (frameLattice diagFrame
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) 1 1 1 (fun c ↦
              RandomField.char (boxCharExp B (reflectedTorus (QuotientAddGroup.mk'
                (frameLattice diagFrame ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ),
                  ((2 * k' i : ℕ) : ℤ)])) 1) β U) (fieldStrength _ r 1 c) •
              boxIntegrand (reflectedTorus (QuotientAddGroup.mk' (frameLattice diagFrame
                ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) 1) Y c))‖ ≤
        η := by
  have hr : 0 < r := by
    have h2π : 0 < r * q := by rw [hrq]; positivity
    exact pos_of_mul_pos_left h2π hq.le
  let _ : LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
      (@Encodable.encode_injective _ (Encodable.ofCountable _))
  obtain ⟨hSS', hS⟩ := spinIntertwiner_mirror_single_pauli μ (2 * t₀ + 1)
  refine (exists_twoLayerTerm_eq_cover (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M hrq hr
    hD hDD' hβ hU hδ hY).elim fun N hN ↦ hN.elim fun bY hN ↦ hN.elim fun δ hN ↦
      hN.elim fun Ψ hN ↦ ?_
  have hgi := hN.1
  have hsl := hN.2.1
  have hlab := hN.2.2.1
  have hcov := hN.2.2.2.2.2
  obtain ⟨t₁, ht₁, key⟩ := diag_two_layer_principle_linear hn h8 h𝒟 hh heven h4 A hA0 hA1 hA2 cO
    O hO hsupp rO yO hOsupp hrOh q hq r hrq w hw ρ hρ M μ t₀ Finset.univ bY δ Ψ
    (fun a _ l ↦ hgi a l) (fun a _ b hb ↦ hsl a b hb) (fun a _ g hg ↦ hlab a g hg) η hη
  refine ⟨t₁, ht₁, ?_⟩
  filter_upwards [key, hk', hτ, hbD, hb1 (B.image ((mirrorReflection (Pi.single μ 1)
      (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1)) • ·)), hb1 B,
    eventually_injOn_mk_diagTorus hn hk' ((Finset.finite_toSet B).image
      ((mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) (2 * t₀ + 1)) •
        ·)),
    eventually_injOn_mk_diagTorus hn hk' ((Finset.finite_toSet B).image
      ((1 : AffineSignedPerm (Fin 3)) • ·))] with i hi hki hτi hbDi hbθ hb1i hpθ hp1
  intro t ht ht'
  have eθ := hcov _ hSS' hS _ (QuotientAddGroup.mk' (frameLattice diagFrame
    ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) (τ i)
    (arrayTilt diagFrame A (2 * h)
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) t (bD i) hpθ
    fun v hv ↦ hbθ _ (Finset.mem_image_of_mem _ hv)
  have e1 := hcov 1 (Matrix.mul_one (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ))
    (fun v ↦ by simp) _ (QuotientAddGroup.mk' (frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) (τ i)
    (arrayTilt diagFrame A (2 * h)
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) t (bD i) hp1
    fun v hv ↦ by rw [one_smul]; exact hb1i v hv
  rw [obsIsometry_one_one] at e1
  let _ : Fintype ((Fin 3 → ℤ) ⧸
      diagTorus (k' i : ℤ) ((2 * k' i : ℕ) : ℤ) ((2 * k' i : ℕ) : ℤ)) :=
    inferInstanceAs (Fintype ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
  let _ : LinearOrder ((((Fin 3 → ℤ) ⧸
      diagTorus (k' i : ℤ) ((2 * k' i : ℕ) : ℤ) ((2 * k' i : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2)) :=
    inferInstanceAs (LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2)))
  have hb := hi (k' i) hki t ht ht' (τ i) (bD i) hτi hbDi
  rw [eθ, e1]
  exact hb

end Term

/-! ### The approximate reflection identity on `D_i` -/

section Diagonal

open Classical in
/-- **[QED3, eq:diag-character-reflection], the approximation on `D_i` at a curvature character**
(QED3.tex 31a47c5:4076–4084: "Apply thm:diag-polynomial-reduction to `P` and its reflection, and
prop:diag-two-layer-principle to each two-layer term"): with the standing data of
`exists_charTwoLayer_forall_isometry_diagTorus` (the tilt `O` of an offset class `A`, every
sequence of covering presentations `(τᵢ, bᵢ)` of `D_i` eventually trivial on finite sets) and a
plaquette exponent `β` on the planes `lo, …, lo + d + N₂ + 2` deep enough in the box `B` at a depth
`D ≥ 1`, there is `C` such that for every `η > 0` there is `t₁ > 0` with, for all large `i` and
`0 ≤ t < t₁`,
`|μᵢᵗ(φ_β^{θ_c}) - μᵢᵗ(φ_β^1)| ≤ C t + η`, `θ_c = mirrorReflection e_μ (2t₀ + 1)` the reflection in
the link plane `x_μ = t₀ + ½`, `t₀ = lo + 1 + d`, with its spin intertwiner `S = γ₅ γ_μ`,
`S' = γ_μ γ₅`, and `φ_β^g = isometryPull r pᵢ g S S' (boxCurvatureChar r B (pᵢ ∘ R_g) β)` (at
`g = 1` with `S = S' = 1`: by `eventually_integral_char_fieldPull_eq_tiltedValue_of_tilted_family`
it is the character integral `∫ φ_β dμ` itself, `fieldPull_one`).
Proof: the reduction `|μᵢᵗ(φ_β^g) - μᵢᵗ(Y_P^g)| ≤ C_g t` at `g = θ_c` and at `g = 1` with ONE
`(U, L)`; the expansion of `Y_P^g` with the torus-independent weights `K`, `e^{⟨χ, dₓ⟩}`
(`tiltedValue_isometryPull_boxCharTwoLayer_eq_weight`); per term the two-layer principle for the
linear transport at `η' = η / (|K| ∑ₓ |e^{⟨χ, dₓ⟩}| + 1)`. `C = C_θ + C₁` depends on `β`, `B`,
`lo`, `d`, `N₂`, `D`, `r`, the tilt `cO`, the chamber data and the presentations, not on `η`, `t`
nor `i`; `t₁ ≤ 1` depends in addition on `η`, not on `t` nor `i`. A REDUCTION at the curvature
characters (`Ψ = 1`), not the source statement at the class `𝒫`. -/
theorem exists_norm_tiltedValue_mirror_boxCurvatureChar_sub_le {n k' : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) {q r : ℝ} (hq : 0 < q)
    (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1)
    (M : ℝ) (hk' : ∀ᶠ i in Filter.atTop, n i = 2 * k' i) {A : Fin 3 → ℤ} (hA0 : Even (A 0))
    (hA1 : Even (A 1)) (hA2 : Odd (A 2))
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
    (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (hO : ∀ F, AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cO F = O F)
    (hsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2)
    {rO : ℝ} {yO : Fin 3 → ℝ}
    (hOsupp : ∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO)
    (hrOh : 8 * rO + 8 < h) {B : Finset (Fin 3 → ℤ)}
    [∀ i, Fintype ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    [∀ i, LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) × SignedPerm (Fin 3)) ×
        (Fin 2 ⊕ Fin 2))]
    [∀ i, Fintype (torusWallGroup diagFrame A (2 * h)
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])]
    (τ : ∀ i, CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) (Fin 3) 1 → Circle)
    (bD : ℕ → (Fin 3 → ℤ) → Circle)
    (hτ : ∀ᶠ i in Filter.atTop, ∀ y ν, τ i (linkEquiv (QuotientAddGroup.mk' (frameLattice diagFrame
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]) y, ν)) =
        (bD i y)⁻¹ * bD i (y + Pi.single ν 1))
    (hbD : ∀ᶠ i in Filter.atTop, ∀ y,
      bD i (y + (k' i : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD i y ∧
      bD i (y + ((2 * k' i : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD i y ∧
      bD i (y + ((2 * k' i : ℕ) : ℤ) • Pi.single 2 1) = -bD i y)
    (hb1 : ∀ T : Finset (Fin 3 → ℤ), ∀ᶠ i in Filter.atTop, ∀ y ∈ T, bD i y = 1)
    (μ : Fin 3) (lo : ℤ) (d N₂ D : ℕ) (hD : 1 ≤ D) {β : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ}
    (hβ : ∀ σ, β σ ≠ 0 → lo ≤ σ.site μ ∧ σ.site μ ≤ lo + (d + 1 : ℕ) + N₂ + 1 ∧
      IsInnerIn B (D + 8 * 2 + 4 + (d + N₂) * (4 * 2 + 7) + 2 * (d + 1 + N₂) + 4) σ.site) :
    ∃ C : ℝ, ∀ η : ℝ, 0 < η → ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ 1 ∧
      ∀ᶠ i in Filter.atTop, ∀ t : ℝ, 0 ≤ t → t < t₁ →
      ‖tiltedValue (QuotientAddGroup.mk' (frameLattice diagFrame
          ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (τ i) r
          (arrayTilt diagFrame A (2 * h)
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) t
          (isometryPull r (QuotientAddGroup.mk' (frameLattice diagFrame
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
            (mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply])
              (2 * (lo + 1 + d) + 1))
            (fromBlocks 0 1 1 0 * fromBlocks (pauli μ) 0 0 (-pauli μ))
            (fromBlocks (pauli μ) 0 0 (-pauli μ) * fromBlocks 0 1 1 0)
            (boxCurvatureChar r B (reflectedTorus (QuotientAddGroup.mk' (frameLattice diagFrame
              ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
              (mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply])
                (2 * (lo + 1 + d) + 1))) β)) -
        tiltedValue (QuotientAddGroup.mk' (frameLattice diagFrame
          ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)]))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (τ i) r
          (arrayTilt diagFrame A (2 * h)
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) t
          (isometryPull r (QuotientAddGroup.mk' (frameLattice diagFrame
            ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) 1 1 1
            (boxCurvatureChar r B (reflectedTorus (QuotientAddGroup.mk' (frameLattice diagFrame
              ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) 1) β))‖ ≤
        C * t + η := by
  have hr : 0 < r := by
    have h2π : 0 < r * q := by rw [hrq]; positivity
    exact pos_of_mul_pos_left h2π hq.le
  let _ : LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
      (@Encodable.encode_injective _ (Encodable.ofCountable _))
  let _ : LinearOrder (BoxSpinor B (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' BoxSpinor.incl BoxSpinor.incl_injective
  obtain ⟨hSS', hS⟩ := spinIntertwiner_mirror_single_pauli μ (2 * (lo + 1 + d) + 1)
  obtain ⟨U, L, hU, hδ, hL2, hY⟩ := exists_charTwoLayer_forall_isometry_diagTorus hn h8 h𝒟 hh
    heven h4 hq hrq hw hρ M hk' hA0 hA1 hA2 cO O hO hsupp hOsupp hrOh τ bD hτ hbD hb1 μ lo d N₂
    D hβ
  obtain ⟨Cθ, hCθ⟩ := hY _ hSS' hS
  obtain ⟨C₁, hC₁⟩ := hY 1 (Matrix.mul_one (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ))
    fun v ↦ by simp
  obtain ⟨B₁, hB₁⟩ := exists_finset_add_mem B
  have hU1 : ∀ b, U b ≠ 0 → IsInnerIn B 1 b.site := fun b hb ↦ (hU b hb).2.2.2.mono (by omega)
  have hβB : ∀ σ, β σ ≠ 0 → σ.site ∈ B := fun σ hσ ↦ (hβ σ hσ).2.2.mem
  have e₀ : lo + ((d + 1 : ℕ) : ℤ) = lo + 1 + d := by push_cast; ring
  rw [e₀] at hδ
  refine ⟨Cθ + C₁, fun η hη ↦ ?_⟩
  have hX : 0 ≤ ‖(boxCharWeight B β U : ℂ)‖ *
      (L.map fun x ↦ ‖(boxCharTermWeight B r β U x.2 : ℂ)‖).sum :=
    mul_nonneg (norm_nonneg _) (List.sum_nonneg fun z hz ↦ by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hz
      exact norm_nonneg _)
  obtain ⟨t₁, ht₁, hall⟩ := exists_pos_eventually_forall_mem_list L fun x hx ↦
    exists_pos_norm_tiltedValue_twoLayerTerm_mirror_sub_le hn h8 h𝒟 hh heven h4 hq hrq hw hρ M
      hk' hA0 hA1 hA2 cO O hO hsupp hOsupp hrOh τ bD hτ hbD hb1 hD
      (D' := D + 8 * 2 + 4 + (d + N₂) * (4 * 2 + 7) + 1) (by omega) hβB hU1 hδ (hL2 x hx)
      (div_pos hη (by linarith : (0 : ℝ) < ‖(boxCharWeight B β U : ℂ)‖ *
        (L.map fun x ↦ ‖(boxCharTermWeight B r β U x.2 : ℂ)‖).sum + 1))
  refine ⟨min t₁ 1, lt_min ht₁ one_pos, min_le_right _ _, ?_⟩
  filter_upwards [hall, hCθ, hC₁, eventually_injOn_mk_diagTorus hn hk'
      ((Finset.finite_toSet B₁).image ((mirrorReflection (Pi.single μ 1)
        (by simp [dotProduct, Pi.single_apply]) (2 * (lo + 1 + d) + 1)) • ·)),
    eventually_injOn_mk_diagTorus hn hk' ((Finset.finite_toSet B₁).image
      ((1 : AffineSignedPerm (Fin 3)) • ·))] with i hi hiθ hi1 hpθ hp1
  intro t ht ht'
  have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht, ht'.le.trans (min_le_right _ _)⟩
  have eθ := tiltedValue_isometryPull_boxCharTwoLayer_eq_weight
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (QuotientAddGroup.mk' (frameLattice
      diagFrame ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) _ hSS' hS
    (τ i) hr (arrayTilt diagFrame A (2 * h)
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) t
    (injOn_reflectedTorus hpθ) hB₁ β hU1 L
  have e1 := tiltedValue_isometryPull_boxCharTwoLayer_eq_weight
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (QuotientAddGroup.mk' (frameLattice
      diagFrame ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)])) 1
    (Matrix.mul_one (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)) (fun v ↦ by simp)
    (τ i) hr (arrayTilt diagFrame A (2 * h)
      ![2 * (k' i : ℤ), 2 * ((2 * k' i : ℕ) : ℤ), ((2 * k' i : ℕ) : ℤ)] 2 cO) t
    (injOn_reflectedTorus hp1) hB₁ β hU1 L
  have hmid := (congrArg₂ (fun a b : ℂ ↦ ‖a - b‖) eθ e1).trans_le
    ((norm_mul_list_sum_sub_le L (boxCharWeight B β U : ℂ)
      (fun x ↦ (boxCharTermWeight B r β U x.2 : ℂ)) _ _ fun x hx ↦
        hi x hx t ht (ht'.trans_le (min_le_left _ _))).trans (mul_div_add_one_le hX hη.le))
  exact (norm_sub_le_of_le_of_le_of_le (hiθ t htI) hmid (hi1 t htI)).trans_eq (by ring)

end Diagonal

end AbelianGauge
