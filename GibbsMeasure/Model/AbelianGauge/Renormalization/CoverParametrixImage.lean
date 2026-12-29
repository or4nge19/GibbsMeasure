/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.ChartImage
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverParametrix
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverShell

/-!
# The local pieces of the walk expansion at the image level of an odd cover

Theorem F of the step design (coordinator ruling 35 item 2, ruling 36 item 6), the single
factor at the IMAGE level: the sum of the pieces `h_k S_k h_k` of the cover `(ℤ/J N)^{n+1}` over
the lifts `k` of a corner `k₁` of the smaller torus is the `fermionSign`-weighted image
(`Matrix.IsWeightedImage` along `chamberProj`) of the piece of the smaller torus at `k₁`. It is
the form that composes (`IsWeightedImage.mul`, `.sum`): the walk products and the polymer parts
are sums of products of such factors.

* `OddCover.chartSite_add_deckShift`: the chart of the deck translate `k + N w` of a corner is
  the deck translate of its chart.
* `OddCover.eq_of_chartSite_eq`, `OddCover.exists_siteProj_eq_chartSite_eq`: a site of the cover
  over the chart of `k₁` lies in the chart of exactly one lift of `k₁`.
* `AffineSignedPerm.exists_eq_some_of_perturbedParametrixPiece_apply_ne_zero`: a piece lives on
  the image of its chart.
* `OddCover.isWeightedImage_sum_perturbedParametrixPiece`: REDUCTION (premises `hR`, `hF` first,
  at every lift, with the antiperiodic sign as the gauge): the image identity.
* `OddCover.isWeightedImage_sum_perturbedParametrixPiece_pullback`: the premises hold at the
  sign-conjugated periodic pullback of any operator and any auxiliary operators (a witness at a
  non-trivial gauge).

Not compiled here (owed for theorem F): the defects (their rows reach one range of the operator
beyond the cutoff), the walk products, the polymer parts (a `tsum` over walks, which needs the
summability of the walk expansion), and the premises `hR`, `hF` at the chain's operators
(`penalizedOperatorC` at the signed pullback data and `chartPenalizedOperatorC`).

## References

* QED3.tex 31a47c5 prop:rgcov-projected-system (l.12941–13054), the exact intertwining
  (l.12941–12952) and the polymer families `Õ(X) = ∑_{p X' = X} O₂(X')` (l.12965–12972).
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge CubicalCell Parametrix

namespace AffineSignedPerm

variable {n N K : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

/-- **A piece lives on the image of its chart**: a nonzero entry of `h_k S_k h_k` has its row and
its column over the chamber of the chart of `k`. -/
theorem exists_eq_some_of_perturbedParametrixPiece_apply_ne_zero (L ℓ₁ : ℕ) [NeZero L]
    [NeZero ℓ₁] (J sc : ℕ)
    (R : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (k : Fin (n + 1) → ZMod K)
    {a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : perturbedParametrixPiece L ℓ₁ J sc R F' k a b ≠ 0) :
    (∃ x, cornerChart (s := s) (N := N) (L * ℓ₁) J sc k x = some a) ∧
      ∃ y, cornerChart (s := s) (N := N) (L * ℓ₁) J sc k y = some b := by
  refine exists_eq_some_of_chartInverse_apply_ne_zero _
    (perturbedLocalOperator L ℓ₁ J sc R F' k) fun h0 ↦ h ?_
  simp only [perturbedParametrixPiece, cutoffMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, h0,
    mul_zero, zero_mul]

end AffineSignedPerm

namespace AbelianGauge.OddCover

open AffineSignedPerm

variable {n : ℕ} {J N K : ℕ} [NeZero J] [NeZero N] [NeZero K]

omit [NeZero J] [NeZero N] [NeZero K] in
/-- `sc (X mod J K) ≡ sc X` modulo `J N` when `sc K = N`. -/
theorem natCast_mul_mod_mul (sc : ℕ) (hN : sc * K = N) (X : ℕ) :
    ((sc * (X % (J * K)) : ℕ) : ZMod (J * N)) = ((sc * X : ℕ) : ZMod (J * N)) := by
  have h : sc * X = sc * (X % (J * K)) + J * N * (X / (J * K)) := by
    conv_lhs => rw [← Nat.mod_add_div X (J * K)]
    rw [← hN]
    ring
  rw [h, Nat.cast_add, Nat.cast_mul (J * N), ZMod.natCast_self, zero_mul, add_zero]

omit [NeZero N] in
/-- **The corner centre of a deck translate**: for `sc K = N`, `sc (x + K w)` is `sc x + N w`
on `ℤ/J N`. -/
theorem natCast_mul_val_add_deckShift (sc : ℕ) (hN : sc * K = N) (x : ZMod (J * K))
    (w : ZMod J) :
    ((sc * (x + ((K * w.val : ℕ) : ZMod (J * K))).val : ℕ) : ZMod (J * N)) =
      ((sc * x.val : ℕ) : ZMod (J * N)) + ((N * w.val : ℕ) : ZMod (J * N)) := by
  have hlt : K * w.val < J * K := by
    have := w.val_lt
    have := NeZero.pos K
    nlinarith
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, natCast_mul_mod_mul sc hN,
    mul_add, ← mul_assoc, hN, Nat.cast_add]

omit [NeZero N] in
/-- **The chart of a deck translate is the deck translate of the chart**: for `sc K = N` and a
block side `a ∣ N`, `z_{k + K w} + d(y) = z_k + d(y) + N w` on `(ℤ/J N)^{n+1}`. -/
theorem chartSite_add_deckShift {a : ℕ} (Jc sc : ℕ) (hN : sc * K = N) (ha : a ∣ N)
    (k : Fin (n + 1) → ZMod (J * K)) (w : Fin (n + 1) → ZMod J)
    (y : Fin (n + 1) → ZMod (chartSide a Jc)) :
    chartSite (ZMod.torusCast (J * N)) a Jc sc (k + deckShift J K w) y =
      chartSite (ZMod.torusCast (J * N)) a Jc sc k y + deckShift J N w := by
  have hoff : chartOffset a Jc sc (k + deckShift J K w) = chartOffset a Jc sc k := by
    refine chartOffset_eq_of_mod_eq fun ν ↦ ?_
    rw [← chartResidue_siteProj hN ha (k + deckShift J K w) ν, siteProj_add_deckShift,
      chartResidue_siteProj hN ha k ν]
  unfold chartSite
  rw [hoff]
  funext μ
  simp only [Pi.add_apply, ZMod.torusCast_apply, deckShift, Int.cast_add, Int.cast_natCast,
    Nat.cast_add]
  rw [natCast_mul_val_add_deckShift sc hN]
  ring

omit [NeZero J] [NeZero N] in
theorem deckShift_zero : deckShift (ι := Fin (n + 1)) J N 0 = 0 := by
  funext μ
  simp [deckShift]

/-- **A site of the cover lies in the chart of at most one lift of a corner** (at a fixed chart
coordinate): for `sc K = N` and `a ∣ N`, two corners with the same projection and the same chart
site at `y` are equal. -/
theorem eq_of_chartSite_eq {a : ℕ} (Jc sc : ℕ) (hN : sc * K = N) (ha : a ∣ N)
    {k k' : Fin (n + 1) → ZMod (J * K)} (hk : siteProj J K k = siteProj J K k')
    {y : Fin (n + 1) → ZMod (chartSide a Jc)}
    (h : chartSite (ZMod.torusCast (J * N)) a Jc sc k y =
      chartSite (ZMod.torusCast (J * N)) a Jc sc k' y) :
    k = k' := by
  obtain ⟨w, rfl⟩ := exists_eq_add_deckShift J K hk
  rw [chartSite_add_deckShift Jc sc hN ha] at h
  have h' : deckShift J N w = 0 := by simpa using h
  have hw : w = 0 := deckShift_injective J N (h'.trans deckShift_zero.symm)
  rw [hw, deckShift_zero, add_zero]

/-- **A site of the cover over the chart of `k₁` lies in the chart of a lift of `k₁`**: for
`sc K = N` and `a ∣ N`, if `p z = z_{k₁} + d(y)` then `z = z_k + d(y)` for a corner `k` of the
cover with `p k = k₁`. -/
theorem exists_siteProj_eq_chartSite_eq {a : ℕ} (Jc sc : ℕ) (hN : sc * K = N) (ha : a ∣ N)
    (k₁ : Fin (n + 1) → ZMod K) (y : Fin (n + 1) → ZMod (chartSide a Jc))
    {z : Fin (n + 1) → ZMod (J * N)}
    (hz : siteProj J N z = chartSite (ZMod.torusCast N) a Jc sc k₁ y) :
    ∃ k, siteProj J K k = k₁ ∧ chartSite (ZMod.torusCast (J * N)) a Jc sc k y = z := by
  have hk₀ : siteProj J K (minimalLift J K k₁) = k₁ := siteProj_minimalLift J K k₁
  have hp : siteProj J N z =
      siteProj J N (chartSite (ZMod.torusCast (J * N)) a Jc sc (minimalLift J K k₁) y) := by
    rw [hz, siteProj_chartSite Jc sc hN ha, hk₀]
  obtain ⟨w, hw⟩ := exists_eq_add_deckShift J N hp
  exact ⟨minimalLift J K k₁ + deckShift J K w, by rw [siteProj_add_deckShift, hk₀],
    by rw [chartSite_add_deckShift Jc sc hN ha, hw]⟩

omit [NeZero J] [NeZero N] in
/-- The antiperiodic sign is real. -/
theorem star_fermionSign {ι : Type*} [Fintype ι] (x : ι → ZMod (J * N)) :
    star (fermionSign J N x) = fermionSign J N x := by
  simp [fermionSign]

/-- **Label RV118-g.** REDUCTION on hR, hF (at every lift, the antiperiodic sign as the gauge);
THEOREM F IS NOT IN THE PRINT (ALTERNATIVE PROOF, label RV115-i). Single factor only: the sum over
the lifts of a corner of the pieces h_k S_k h_k of the cover is the fermionSign-weighted image of
the piece of the smaller torus, for charts embedded in the smaller torus (2 L ℓ₁ (J_c + 1) ≤ N). NOT
COMPILED: hR, hF at the chain's operators (hR across the fold is open), the defects, the walk
products (with the vanishing of the products over non-adjacent lifts), the polymer parts and their
summability. The witness is at the sign-conjugated periodic pullback of an arbitrary operator: not a
local operator of the cover and not the chain's. Ruling 35 item 2 (a) is not met by this statement.

**Theorem F, single factor at the image level** (REDUCTION, premises first: `hR`, `hF` of
`perturbedParametrixPiece_cover_apply_eq` at EVERY lift `k` of the corner `k₁`, with the
antiperiodic sign `fermionSignCircle` as the gauge): for `sc K = N`, the block side `L ℓ₁ ∣ N`
and the charts embedded in the smaller torus (`2 L ℓ₁ (J_c + 1) ≤ N`), the sum of the pieces
`h_k S_k h_k` of the cover over the lifts of `k₁` is the `fermionSign`-weighted image of the piece
of the smaller torus at `k₁`: `∑_{p t = j} (∑_{p k = k₁} P₂ k)(a, t) σ(t) = σ(a) P₁ k₁ (p a, j)`.
Every site of the cover over the chart of `k₁` lies in the chart of exactly one lift
(`exists_siteProj_eq_chartSite_eq`, `eq_of_chartSite_eq`); the sign gauge is absorbed by
`σ² = 1`. The premises at the chain's operators are not proved here. -/
theorem isWeightedImage_sum_perturbedParametrixPiece {s : Type*} [DecidableEq s] [Fintype s]
    {L ℓ₁ Jc sc : ℕ} [NeZero L] [NeZero ℓ₁] (hN : sc * K = N) (ha : L * ℓ₁ ∣ N)
    (hside : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N)
    {R₁ : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {R₂ : (Fin (n + 1) → ZMod (J * K)) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₁ : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₂ : Matrix (((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (k₁ : Fin (n + 1) → ZMod K)
    (hR : ∀ k, siteProj J K k = k₁ → R₂ k = (gaugeDiag (n := n) (s := s)
        (fermionSignCircle ∘
          (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘ chartFold (L * ℓ₁) Jc)))ᴴ *
          R₁ k₁ * gaugeDiag (n := n) (s := s)
        (fermionSignCircle ∘
          (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘ chartFold (L * ℓ₁) Jc)))
    (hF : ∀ k, siteProj J K k = k₁ → ∀ x ∈ chartRows s N (L * ℓ₁) Jc sc k₁, ∀ y,
      y.1.1 ∈ chartWindow N (L * ℓ₁) Jc →
      F₂ (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) x)
          (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) y) =
        star (fermionSignCircle (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k x.1.1) :
            ℂ) *
          F₁ (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc k₁) x)
            (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc k₁) y) *
          fermionSignCircle (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k y.1.1)) :
    IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (∑ k ∈ univ.filter (fun k ↦ siteProj J K k = k₁),
        perturbedParametrixPiece L ℓ₁ Jc sc R₂ F₂ k)
      (perturbedParametrixPiece L ℓ₁ Jc sc R₁ F₁ k₁) := by
  have hJN : 2 * (L * ℓ₁ * (Jc + 1)) ≤ J * N :=
    hside.trans (Nat.le_mul_of_pos_left N (NeZero.pos J))
  have hW : ∀ y : Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc),
      y ∈ chartWindow N (L * ℓ₁) Jc ↔ y ∈ chartWindow (J * N) (L * ℓ₁) Jc :=
    fun y ↦ mem_chartWindow_iff_of_le (n := n) (J := Jc) hside hJN y
  have hproj : ∀ k : Fin (n + 1) → ZMod (J * K),
      ∀ z : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s,
      chamberProj J N (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) z) =
        chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc (siteProj J K k)) z :=
    fun k z ↦ by simp only [chartIndex, chamberProj, siteProj_chartSite Jc sc hN ha]
  refine IsWeightedImage.sum_of_charts _
    (fun k ↦ cornerChart (s := s) (N := J * N) (L * ℓ₁) Jc sc k)
    (cornerChart (s := s) (N := N) (L * ℓ₁) Jc sc k₁) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k hk x a hx
    obtain ⟨hxW, rfl⟩ := chartPEquiv_eq_some_iff.1 hx
    rw [hproj, (Finset.mem_filter.1 hk).2]
    exact chartPEquiv_apply_of_mem ((hW _).2 hxW)
  · intro k _ x i hx
    obtain ⟨hxW, -⟩ := chartPEquiv_eq_some_iff.1 hx
    exact ⟨_, chartPEquiv_apply_of_mem ((hW _).1 hxW)⟩
  · intro x a hx
    obtain ⟨hxW, hxa⟩ := chartPEquiv_eq_some_iff.1 hx
    simp only [chartIndex, chamberProj, Prod.mk.injEq] at hxa
    obtain ⟨⟨h1, h2⟩, h3⟩ := hxa
    obtain ⟨k, hk, hkz⟩ := exists_siteProj_eq_chartSite_eq Jc sc hN ha k₁ x.1.1 h1.symm
    refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩,
      chartPEquiv_eq_some_iff.2 ⟨(hW _).1 hxW, ?_⟩⟩
    simp only [chartIndex, hkz, h2, h3, Prod.mk.eta]
  · intro k hk k' hk' x a hx hx'
    obtain ⟨-, hxa⟩ := chartPEquiv_eq_some_iff.1 hx
    obtain ⟨-, hxa'⟩ := chartPEquiv_eq_some_iff.1 hx'
    have h := congrArg (fun i ↦ i.1.1) (hxa.trans hxa'.symm)
    simp only [chartIndex] at h
    exact eq_of_chartSite_eq Jc sc hN ha
      (((Finset.mem_filter.1 hk).2).trans ((Finset.mem_filter.1 hk').2).symm) h
  · intro k _ a b h
    exact exists_eq_some_of_perturbedParametrixPiece_apply_ne_zero L ℓ₁ Jc sc R₂ F₂ k h
  · intro i j h
    exact exists_eq_some_of_perturbedParametrixPiece_apply_ne_zero L ℓ₁ Jc sc R₁ F₁ k₁ h
  · intro k hk x y a b hx hy
    have hk' := (Finset.mem_filter.1 hk).2
    subst hk'
    obtain ⟨hxW, rfl⟩ := chartPEquiv_eq_some_iff.1 hx
    obtain ⟨hyW, rfl⟩ := chartPEquiv_eq_some_iff.1 hy
    rw [hproj, hproj, perturbedParametrixPiece_cover_apply_eq hN ha hside fermionSignCircle k
      (hR k rfl) (hF k rfl) ((hW _).2 hxW) ((hW _).2 hyW)]
    simp only [chartIndex, coe_fermionSignCircle, star_fermionSign]
    have key : ∀ u v P : ℂ, v * v = 1 → u * P * v * v = u * P := fun u v P hv ↦ by
      rw [mul_assoc (u * P), hv, mul_one]
    exact key _ _ _ (fermionSign_mul_self _)

/-- **Witness of the premises at a non-trivial gauge**: for every operator `F₁` of the smaller
torus and all auxiliary operators `R₁`, the sign-conjugated periodic pullback
`F₂(a, b) = σ(a) F₁(p a, p b) σ(b)` and the gauge-conjugated auxiliary operators
`R₂ k = D_kᴴ R₁(p k) D_k` (`D_k` the folded antiperiodic sign of the chart of `k`) satisfy `hR`
and `hF` of `isWeightedImage_sum_perturbedParametrixPiece` at every lift, so the sum of their
pieces over the lifts of `k₁` is the weighted image of the piece of `F₁` at `k₁`. NOT the chain's
operators: at the chain's data the cover's operator is the penalized operator at the signed
pullback of the link field, for which `hF` is owed. -/
theorem isWeightedImage_sum_perturbedParametrixPiece_pullback {s : Type*} [DecidableEq s]
    [Fintype s] {L ℓ₁ Jc sc : ℕ} [NeZero L] [NeZero ℓ₁] (hN : sc * K = N) (ha : L * ℓ₁ ∣ N)
    (hside : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N)
    (R₁ : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F₁ : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (k₁ : Fin (n + 1) → ZMod K) :
    IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (∑ k ∈ univ.filter (fun k ↦ siteProj J K k = k₁),
        perturbedParametrixPiece L ℓ₁ Jc sc
          (fun k : Fin (n + 1) → ZMod (J * K) ↦ (gaugeDiag (n := n) (s := s) (fermionSignCircle ∘
              (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘ chartFold (L * ℓ₁) Jc)))ᴴ *
            R₁ (siteProj J K k) * gaugeDiag (n := n) (s := s) (fermionSignCircle ∘
              (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘ chartFold (L * ℓ₁) Jc)))
          (Matrix.of fun a b : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s ↦
            fermionSign J N a.1.1 * F₁ (chamberProj J N a) (chamberProj J N b) *
              fermionSign J N b.1.1) k)
      (perturbedParametrixPiece L ℓ₁ Jc sc R₁ F₁ k₁) :=
  isWeightedImage_sum_perturbedParametrixPiece hN ha hside k₁ (fun k hk ↦ by simp only [hk])
    fun k hk x _ y _ ↦ by
      subst hk
      simp only [Matrix.of_apply, coe_fermionSignCircle, star_fermionSign, chartIndex,
        chamberProj, siteProj_chartSite Jc sc hN ha]

end AbelianGauge.OddCover
