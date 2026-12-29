/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceCellResponse
public import GibbsMeasure.Model.LatticeGauge.Abelian.MeanScale

/-!
# The box containment of the probe gain

P-b of eq:interacting-P-probe-gain (QED3.tex 31a47c5): "Supporting bond endpoints lie in
`a_*^{-1}(v + Q_β)`" (l.17230–17231; the enlargement l.17214–17216), used for the support number
(l.17271–17284) and for the
cube count of the proof (eq:interacting-probe-cube-count, l.18252–18259: "The buffered support
cube yields").

WEAKER than the print, said first: the box is a FORWARD box of `w` sites per coordinate on the
torus (`(x_ν - z_ν).val ≤ w`, the premise form of `card_probeCubes_le`), not the centred cube
`a_*^{-1}(v + Q_β)`; at the carrier's source the side is `w = ⌊2R/η⌋ + 1`, `R = r + 3η/2`
(the support lemma's enlargement), with `w η ≤ 2r + 4η`; the containment is proved for the
periodized bond source of ONE copy (`periodizedSource`) of a two-form supported in a sup-norm
cube; the cell copies and the identification of the stop probe `ĉ` with a multiple of that
source are not used here (the stop-level statements take the box of `ĉ` as their premise).

* `exists_probeSource_ne_zero_of_periodizedSource_ne_zero`: a supporting bond of the periodized
  source is the image of a supporting bond of the covering source.
* `exists_cubicProjHom_eq_abs_sub_le_of_periodizedSource_ne_zero`: its base site lifts to a
  lattice site `y` with `|η y_i - z_i| ≤ r + 3η/2`.
* `ZMod.val_intCast_sub_intCast_le`: `(y - c : ZMod n).val ≤ d` for integers `0 ≤ y - c ≤ d`.
* `val_sub_ceil_le_of_periodizedSource_ne_zero`, `forall_val_sub_le_of_mul_periodizedSource`:
  P-b at the stop for every multiple `κ S` of the source, in the premise form of the cube count.
* `cast_floor_add_one_mul_le`, `cast_div_pow_mul_le_of_mul_le`: `w η ≤ 2r + 4η`, and
  `w / (L^k M) ≤ D / (M a_*)` when `a_* = η L^k` and `w η ≤ D` (the print's buffer
  `D_β^buf = D_β + 4` absorbs the enlargement).
* `forall_val_sub_siteCast_symm_le`, `cast_div_pow_mul_le_of_mul_pow_eq`: P-b at level `j` from
  P-b at the stop, for `B_j = L^{(k-j)/2} ĉ` read through `siteCast` and `a_j L^{k-j} = a_*`.
* `exists_ne_zero_support_le`: a nonzero two-form with the support hypothesis.

The search (2026-11-17, `git grep -n -E` with `(theorem|lemma|def|abbrev|instance|structure|class)
+[^ ]*<fragment>`, tested on the qualified `IsWeightedImage.isUnit`; carrier): the fragments
`periodizedSource_ne_zero`, `support_periodizedSource`, `periodizedSource_support`: 0 hits.
-/

@[expose] public section

noncomputable section

open CubicalCochain LatticeGauge LatticeGauge.Abelian

namespace ZMod

/-- **The residue of a nonnegative difference of integers is at most the difference**:
`0 ≤ y - c ≤ d` gives `((y : ZMod n) - c).val ≤ d`. -/
theorem val_intCast_sub_intCast_le {n : ℕ} {y c : ℤ} {d : ℕ} (hc : c ≤ y) (hd : y - c ≤ d) :
    ((y : ZMod n) - (c : ZMod n)).val ≤ d := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = y - c := ⟨(y - c).toNat, Int.toNat_of_nonneg (by omega)⟩
  have h1 : (y : ZMod n) - (c : ZMod n) = ((t : ℕ) : ZMod n) := by
    rw [← Int.cast_sub, ← ht, Int.cast_natCast]
  rw [h1, ZMod.val_natCast]
  exact (Nat.mod_le _ _).trans (by omega)

end ZMod

namespace AbelianGauge

section Source

/-- **A supporting bond of the periodized source comes from a supporting bond of the covering
source**: `periodizedSource m η g b ≠ 0` gives a lattice bond `a` with `probeSource η g a ≠ 0`
whose torus image is `b` (the `mapDomain` of a finitely supported function). -/
theorem exists_probeSource_ne_zero_of_periodizedSource_ne_zero {m : Fin 3 → ℕ} {η : ℝ}
    {g : Fin 3 → Fin 3 → ProbeSpace → ℝ} {b : CubicalCell (∀ i, ZMod (m i)) (Fin 3) 1}
    (hb : periodizedSource m η g b ≠ 0) :
    ∃ a : CubicalCell ProbeLattice (Fin 3) 1, probeSource η g a ≠ 0 ∧
      RandomField.torusCell (cubicProjHom m) 1 a = b := by
  classical
  by_cases h : (Function.support (probeSource η g)).Finite
  · rw [periodizedSource, dite_eq_left h] at hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hb))
    refine ⟨a, ?_, rfl⟩
    have ha' := Finsupp.mem_support_iff.1 ha
    simpa only [Finsupp.ofSupportFinite_coe] using ha'
  · exact (hb (by simp [periodizedSource, h])).elim

/-- **The base site of a supporting bond of the periodized source lifts into the enlarged
cube** (QED3.tex 31a47c5 l.17214–17216: "averaging, centered differences and endpoint
displacement enlarge the original support by at most `3η'/2`"): for a two-form supported in the
sup-norm cube `‖y - z‖ ≤ r`, a supporting bond `x → x + e_μ` of the periodized source on
`(ℤ/n)³` has a lattice preimage `y` of `x` with `|η y_i - z_i| ≤ r + 3η/2` for every `i`. -/
theorem exists_cubicProjHom_eq_abs_sub_le_of_periodizedSource_ne_zero {n : ℕ} {η : ℝ}
    (hη : 0 ≤ η) {g : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hg : ∀ μ ν y, g μ ν y ≠ 0 → ‖y - z‖ ≤ r) {x : Fin 3 → ZMod n} {μ : Fin 3}
    (hx : periodizedSource (fun _ ↦ n) η g (CubicalCell.linkEquiv (x, μ)) ≠ 0) :
    ∃ y : ProbeLattice, cubicProjHom (fun _ ↦ n) y = x ∧
      ∀ i, |η * y i - z i| ≤ r + 3 * η / 2 := by
  obtain ⟨a, ha, hax⟩ := exists_probeSource_ne_zero_of_periodizedSource_ne_zero hx
  obtain ⟨⟨y, μ'⟩, rfl⟩ := CubicalCell.linkEquiv.surjective a
  have hcell : RandomField.torusCell (cubicProjHom fun _ : Fin 3 ↦ n) 1
      (CubicalCell.linkEquiv (y, μ')) =
      CubicalCell.linkEquiv (cubicProjHom (fun _ : Fin 3 ↦ n) y, μ') := rfl
  rw [hcell] at hax
  have hyx := congrArg Prod.fst (CubicalCell.linkEquiv.injective hax)
  have hb := norm_latticePoint_sub_le_of_probeSource_ne_zero hg hη ha
  have hsite : (CubicalCell.linkEquiv (y, μ')).site = y := by
    simp [CubicalCell.linkEquiv]
  rw [hsite] at hb
  exact ⟨y, hyx, fun i ↦ (norm_le_pi_norm (latticePoint η y - z) i).trans hb⟩

/-- **P-b at the stop for the periodized source** (QED3.tex 31a47c5 l.17230–17231, in the
premise form of `card_probeCubes_le`), WEAKER than the print: a forward box of side
`⌊2R/η⌋ + 1`, `R = r + 3η/2`, from the reduction of `⌈(z - R)/η⌉`, not the centred cube. For a
two-form supported in `‖y - z‖ ≤ r`, if the bond `x → x + e_μ` or the bond `x - e_μ → x` of
`(ℤ/n)³` supports the periodized source, then `(x_ν - ⌈(z_ν - R)/η⌉).val ≤ ⌊2R/η⌋ + 1` for every
`ν`. -/
theorem val_sub_ceil_le_of_periodizedSource_ne_zero {n : ℕ} {η : ℝ} (hη : 0 < η)
    {g : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hg : ∀ μ ν y, g μ ν y ≠ 0 → ‖y - z‖ ≤ r) (x : Fin 3 → ZMod n) (μ : Fin 3)
    (hx : periodizedSource (fun _ ↦ n) η g (LatticeLink.equivCubicalCell ⟨x, μ⟩) ≠ 0 ∨
      periodizedSource (fun _ ↦ n) η g
        (LatticeLink.equivCubicalCell ⟨x - Pi.single μ 1, μ⟩) ≠ 0) (ν : Fin 3) :
    (x ν - ((⌈(z ν - (r + 3 * η / 2)) / η⌉ : ℤ) : ZMod n)).val ≤
      ⌊2 * (r + 3 * η / 2) / η⌋₊ + 1 := by
  set R := r + 3 * η / 2
  have key : ∀ y : ProbeLattice, (∀ i, |η * y i - z i| ≤ R) →
      ⌈(z ν - R) / η⌉ ≤ y ν ∧ y ν - ⌈(z ν - R) / η⌉ ≤ (⌊2 * R / η⌋₊ : ℤ) := by
    intro y hy
    have h1 := abs_le.1 (hy ν)
    have hc1 : (z ν - R) / η ≤ ⌈(z ν - R) / η⌉ := Int.le_ceil _
    have hlow : ⌈(z ν - R) / η⌉ ≤ y ν :=
      Int.ceil_le.2 (by rw [div_le_iff₀ hη]; linarith [h1.1])
    refine ⟨hlow, ?_⟩
    have hc2 : z ν - R ≤ η * (⌈(z ν - R) / η⌉ : ℝ) := by
      rw [div_le_iff₀ hη] at hc1
      linarith
    have hdiff : ((y ν - ⌈(z ν - R) / η⌉ : ℤ) : ℝ) ≤ 2 * R / η := by
      rw [le_div_iff₀ hη]
      push_cast
      linarith [h1.2]
    obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = y ν - ⌈(z ν - R) / η⌉ :=
      ⟨_, Int.toNat_of_nonneg (by omega)⟩
    have htR : (t : ℝ) ≤ 2 * R / η := by
      have e : ((t : ℤ) : ℝ) = (t : ℝ) := Int.cast_natCast t
      rw [← e, ht]
      exact hdiff
    have := Nat.le_floor htR
    omega
  rcases hx with hx | hx
  · simp only [LatticeLink.equivCubicalCell_apply] at hx
    obtain ⟨y, hyx, hy⟩ := exists_cubicProjHom_eq_abs_sub_le_of_periodizedSource_ne_zero hη.le hg hx
    obtain ⟨hlow, hup⟩ := key y hy
    have hxν : x ν = ((y ν : ℤ) : ZMod n) := (congrFun hyx ν).symm
    rw [hxν]
    exact (ZMod.val_intCast_sub_intCast_le hlow hup).trans (Nat.le_succ _)
  · simp only [LatticeLink.equivCubicalCell_apply] at hx
    obtain ⟨y, hyx, hy⟩ := exists_cubicProjHom_eq_abs_sub_le_of_periodizedSource_ne_zero hη.le hg hx
    obtain ⟨hlow, hup⟩ := key y hy
    have h2 : (x - Pi.single μ 1 : Fin 3 → ZMod n) ν = ((y ν : ℤ) : ZMod n) :=
      (congrFun hyx ν).symm
    rcases eq_or_ne ν μ with rfl | hne
    · have hxν : x ν = ((y ν + 1 : ℤ) : ZMod n) := by
        rw [Int.cast_add, Int.cast_one, ← h2, Pi.sub_apply, Pi.single_eq_same, sub_add_cancel]
      rw [hxν]
      exact ZMod.val_intCast_sub_intCast_le (by omega) (by omega)
    · have hxν : x ν = ((y ν : ℤ) : ZMod n) := by
        rw [← h2, Pi.sub_apply, Pi.single_eq_of_ne hne, sub_zero]
      rw [hxν]
      exact (ZMod.val_intCast_sub_intCast_le hlow hup).trans (Nat.le_succ _)

/-- **P-b at the stop for every multiple of the periodized source**, in the premise form of
`card_probeCubes_le` (QED3.tex 31a47c5 l.17214–17216, l.17230–17231, l.18252–18258), WEAKER
than the print as
`val_sub_ceil_le_of_periodizedSource_ne_zero`: the link field `l ↦ κ S(l)`, `S` the periodized
source of a two-form supported in `‖y - z‖ ≤ r`, has the endpoints of its supporting bonds in the
forward box of side `⌊2R/η⌋ + 1` from `z₀ = ⌈(z - R)/η⌉ mod n`, `R = r + 3η/2`. -/
theorem forall_val_sub_le_of_mul_periodizedSource {n : ℕ} {η : ℝ} (hη : 0 < η)
    {g : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hg : ∀ μ ν y, g μ ν y ≠ 0 → ‖y - z‖ ≤ r) (κ : ℝ) :
    ∀ (x : Fin 3 → ZMod n) (μ : Fin 3),
      (κ * periodizedSource (fun _ ↦ n) η g (LatticeLink.equivCubicalCell ⟨x, μ⟩) ≠ 0 ∨
        κ * periodizedSource (fun _ ↦ n) η g
          (LatticeLink.equivCubicalCell ⟨x - Pi.single μ 1, μ⟩) ≠ 0) →
      ∀ ν, (x ν - (fun i ↦ ((⌈(z i - (r + 3 * η / 2)) / η⌉ : ℤ) : ZMod n)) ν).val ≤
        ⌊2 * (r + 3 * η / 2) / η⌋₊ + 1 := fun x μ hx ν ↦
  val_sub_ceil_le_of_periodizedSource_ne_zero hη hg x μ
    (hx.imp right_ne_zero_of_mul right_ne_zero_of_mul) ν

/-- **The side of the box in physical units** (the print's buffer, QED3.tex 31a47c5 l.17132
`D_β^buf = D_β + 4`, and l.17214–17216): `(⌊2R/η⌋ + 1) η ≤ 2r + 4η` for `R = r + 3η/2`. -/
theorem cast_floor_add_one_mul_le {η r : ℝ} (hη : 0 < η) (hr : 0 ≤ r) :
    ((⌊2 * (r + 3 * η / 2) / η⌋₊ + 1 : ℕ) : ℝ) * η ≤ 2 * r + 4 * η := by
  have h0 : 0 ≤ 2 * (r + 3 * η / 2) / η := div_nonneg (by linarith) hη.le
  have h3 := mul_le_mul_of_nonneg_right (Nat.floor_le h0) hη.le
  rw [div_mul_cancel₀ _ hη.ne'] at h3
  push_cast
  linarith

/-- **The stop box in cube units**: a box of `w` fine sites with `w η ≤ D` has
`w / (L^k M) ≤ D / (M a_*)` when `a_* = η L^k` (the stop lattice unit is `L^k` fine sites; the
premise `hw` of `card_probeCubes_le` at the stop). -/
theorem cast_div_pow_mul_le_of_mul_le {L M k w : ℕ} (hL : 0 < L) (hM : 0 < M) {η D as : ℝ}
    (hη : 0 < η) (has : η * (L : ℝ) ^ k = as) (hw : (w : ℝ) * η ≤ D) :
    (w : ℝ) / ((L ^ k * M : ℕ) : ℝ) ≤ D / ((M : ℝ) * as) := by
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (by exact_mod_cast hL) k
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hden : (0 : ℝ) < ((L ^ k * M : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (pow_pos hL k) hM
  rw [← has, div_le_div_iff₀ hden (mul_pos hM' (mul_pos hη hLk))]
  push_cast
  calc (w : ℝ) * ((M : ℝ) * (η * (L : ℝ) ^ k)) = (w * η) * ((L : ℝ) ^ k * M) := by ring
    _ ≤ D * ((L : ℝ) ^ k * M) := mul_le_mul_of_nonneg_right hw (by positivity)

/-- **A nonzero two-form with the support hypothesis** (witness of `hg`): for `r ≥ 0` the
indicator of the cube `‖y - z‖ ≤ r` in every component is nonzero at `z`. -/
theorem exists_ne_zero_support_le (z : ProbeSpace) {r : ℝ} (hr : 0 ≤ r) :
    ∃ g : Fin 3 → Fin 3 → ProbeSpace → ℝ, g 0 1 z ≠ 0 ∧ ∀ μ ν y, g μ ν y ≠ 0 → ‖y - z‖ ≤ r := by
  refine ⟨fun _ _ y ↦ if ‖y - z‖ ≤ r then 1 else 0, by simp [hr], fun _ _ y h ↦ ?_⟩
  by_contra h'
  simp [h'] at h

end Source

section Level

/-- **P-b at level `j` from P-b at the stop** (QED3.tex 31a47c5 l.18253–18255 at level `j`; the
level probe `B_j = L^{(k-j)/2} ĉ` of `levelFamily_apply_eq_mul_rescaledProbe` on the same fine
sites): if the endpoints of the supporting bonds of a field `c` on `(ℤ/N')^ι` lie in the forward
box `(z, w)`, then those of `l ↦ a c(l read through siteCast h)` on `(ℤ/N)^ι` lie in the forward
box `((siteCast h)⁻¹ z, w)`, for every `a` and every identification `h : N = N'`. -/
theorem forall_val_sub_siteCast_symm_le {ι : Type*} [DecidableEq ι] {N N' : ℕ} (h : N = N')
    (c : LatticeLink (ι → ZMod N') ι → ℝ) (z : ι → ZMod N') {w : ℕ}
    (hc : ∀ (x : ι → ZMod N') (μ : ι), (c ⟨x, μ⟩ ≠ 0 ∨ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0) →
      ∀ ν, (x ν - z ν).val ≤ w) (a : ℝ) :
    ∀ (x : ι → ZMod N) (μ : ι),
      (a * c (LatticeLink.congr (siteCast h) (Equiv.refl ι) ⟨x, μ⟩) ≠ 0 ∨
        a * c (LatticeLink.congr (siteCast h) (Equiv.refl ι) ⟨x - Pi.single μ 1, μ⟩) ≠ 0) →
      ∀ ν, (x ν - (siteCast h).symm z ν).val ≤ w := by
  subst h
  intro x μ hx ν
  have hz : (siteCast (rfl : N = N)).symm z = z :=
    (Equiv.symm_apply_eq _).2 (siteCast_rfl z).symm
  rw [hz]
  simp only [LatticeLink.congr_apply, siteCast_rfl, Equiv.refl_apply] at hx
  exact hc x μ (hx.imp right_ne_zero_of_mul right_ne_zero_of_mul) ν

/-- **The box ratio at level `j`** (QED3.tex 31a47c5 l.18253–18256, `a_j = L^{-i} a_*`): with
`a_j L^{k-j} = a_*`, `w / (L^k M) ≤ D / (M a_*)` gives `w / (L^j M) ≤ D / (M a_j)` — the premise
`hw` of `card_probeCubes_le` at every level `j ≤ k` from the stop. -/
theorem cast_div_pow_mul_le_of_mul_pow_eq {L M j k w : ℕ} (hL : 0 < L) (hjk : j ≤ k)
    {D aj as : ℝ} (has : aj * (L : ℝ) ^ (k - j) = as)
    (hw : (w : ℝ) / ((L ^ k * M : ℕ) : ℝ) ≤ D / ((M : ℝ) * as)) :
    (w : ℝ) / ((L ^ j * M : ℕ) : ℝ) ≤ D / ((M : ℝ) * aj) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = j + i := ⟨k - j, by omega⟩
  rw [Nat.add_sub_cancel_left] at has
  have hP : (0 : ℝ) < (L : ℝ) ^ i := pow_pos (by exact_mod_cast hL) i
  have hA : ((L ^ (j + i) * M : ℕ) : ℝ) = ((L ^ j * M : ℕ) : ℝ) * (L : ℝ) ^ i := by
    push_cast
    ring
  have e1 : (w : ℝ) / (((L ^ j * M : ℕ) : ℝ) * (L : ℝ) ^ i) =
      (w / ((L ^ j * M : ℕ) : ℝ)) / (L : ℝ) ^ i := by
    rw [div_div]
  have e2 : D / ((M : ℝ) * (aj * (L : ℝ) ^ i)) = (D / ((M : ℝ) * aj)) / (L : ℝ) ^ i := by
    rw [div_div, mul_assoc]
  rw [hA, ← has, e1, e2] at hw
  exact (div_le_div_iff_of_pos_right hP).1 hw

end Level

end AbelianGauge
