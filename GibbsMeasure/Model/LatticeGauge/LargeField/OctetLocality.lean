/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FourthPotential
public import GibbsMeasure.Model.LatticeGauge.LargeField.InnerLocality
public import GibbsMeasure.Model.LatticeGauge.BlockSymmetry

/-!
# Locality of the octet evaluation

YM3_main.tex (upstream `5d883a6`), Proposition II-49-44 (L40733–40746): the octet evaluation
`E^□` of (II-48-33) "depends only on `𝐔` on the inner bonds of `□^{∼5}`"; and the comb normalisation
`v(y₀) = I` of (eq:octet-comb-datum) (L40322–40340).

* `natCast_val_intCast_div_of_eq`, `exists_eq_intCast_of_natCast_val_div`: cube labels of
  residues on a torus of side `T = C s`.
* `mem_iterate_touchRegion_cubeOctet_iff`: `□^{∼r}` is the set of cubes `q + t`,
  `-r ≤ t_ν ≤ r + 1` (`q` the base cube of the octet); `mem_domainSites_iterate_touchRegion_
  cubeOctet_iff`: its sites are, coordinatewise, `Q_ν s + w_ν` with `-r s ≤ w_ν < (r + 2) s`;
  `mem_domainSites_iterate_touchRegion_cubeOctet_of_cubeCount_le`: with at most twelve cubes per
  side `□^{∼5}` is the torus.
* `exists_octetCombBase_apply_eq`: the comb base `y₀` is `Q_ν s + u_ν` with `s < 2 u_ν < 3 s`
  (`2 L^k ≤ s`); `isInnerLink_of_mem_pathLinks_octetComb`: with at least thirteen cubes per side
  every link of the comb `Γ_{y₀,x}`, `x ∈ □^{∼5}`, is an inner bond of `□^{∼5}`.
* `octetCombGauge_octetCombBase`: **`v(y₀) = I`** (`g(y₀) = 1`); `octetCombGauge_congr`,
  `octetCombField_congr`: `g` on `□^{∼5}` and `W = 𝐔^g` on its inner bonds read only the inner
  bonds of `□^{∼5}`.
* `isSeparatedTower_truncatedDomains`, `isSeparatedTower_octetTower`: the octet tower is
  separated (L2253–2257); `mem_octetTower_zero_iff`: its initial region is `□^{∼5}`;
  `octetRowLog_congr`: the row data `i⁻¹ log M_{𝐁^□_m}(W)` read only the inner bonds of `□^{∼5}`.
* `octetEvaluation_congr`: **the locality clause of II-49-44** at the standing conditions on the
  powers of `L` (`L ≥ 2`, `R₁ 𝔐 ≥ L²`, `M₁ ≥ R₁ 𝔐`, `M ≥ M₁`), a comb order without repetition
  and cubes of `π_{k-1}` dividing the torus, with no condition on the size of the torus;
  `exists_constructionData_octetLocality`, `dvd_towerSize_cubeSide`: witnesses.

Not here: the other clauses of II-49-44 (the domain `𝒰°_k(X′; b₀^{oc}, b₁^{oc})`, II-49-46/48/49)
and the estimates of (eq:octet-comb-datum) (`|V - I| < K_□ M α₀`, the condition number of `v`, the
identity `M_{𝐁^□_n}(𝐔) = V^v`): lgt Divergences YM3-STEP-PROGRAMME (YM3-C r12 rows).
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

/-! ### Residues and cube labels -/

section Arithmetic

/-- **The cube label of the residue of an integer** `z` on a torus of side `T = C s` is the residue
of `⌊z / s⌋` (`ZMod.natCast_val_intCast_div`, BlockSymmetry, at a side presented as `C s`). -/
theorem natCast_val_intCast_div_of_eq {T C s : ℕ} [NeZero T] (hTs : T = C * s) (hs : 0 < s)
    (z : ℤ) : ((((z : ZMod T).val / s : ℕ)) : ZMod C) = ((z / s : ℤ) : ZMod C) := by
  obtain rfl : T = s * C := hTs.trans (mul_comm _ _)
  have : NeZero s := ⟨hs.ne'⟩
  have : NeZero C := ⟨fun h ↦ NeZero.ne (s * C) (by rw [h, mul_zero])⟩
  exact ZMod.natCast_val_intCast_div z

/-- **A residue in the cube of label `Q + t`** on a torus of side `T = C s` is `Q s + (t s + r)`
for some `0 ≤ r < s`. -/
theorem exists_eq_intCast_of_natCast_val_div {T C s : ℕ} [NeZero T] (hTs : T = C * s)
    (hs : 0 < s) {a : ZMod T} {Q t : ℤ}
    (h : (((a.val / s : ℕ)) : ZMod C) = ((Q + t : ℤ) : ZMod C)) :
    ∃ r : ℤ, 0 ≤ r ∧ r < s ∧ a = ((Q * s + (t * s + r) : ℤ) : ZMod T) := by
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨j, hj⟩ := h
  refine ⟨(a.val % s : ℕ), by positivity, by exact_mod_cast Nat.mod_lt _ hs, ?_⟩
  have hv : (a.val : ℤ) = s * ((a.val / s : ℕ) : ℤ) + ((a.val % s : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod a.val s).symm
  have hq : ((a.val / s : ℕ) : ℤ) = Q + t - C * j := by linarith
  calc a = ((a.val : ℤ) : ZMod T) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    _ = _ := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub, hv, hq]
      exact ⟨j, by rw [show (T : ℤ) = C * s by exact_mod_cast hTs]; ring⟩

end Arithmetic

/-! ### The enlarged octet -/

section Geometry

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ}

/-- **The `r`-fold touching enlargement of an octet** (L40305–40306, L33584): the cubes
`q + t` with `-r ≤ t_ν ≤ r + 1` in every direction, `q` the base cube of the octet. -/
theorem mem_iterate_touchRegion_cubeOctet_iff (k r : ℕ) (q u : Cubes ι L N K M (k - 1)) :
    u ∈ (touchRegion L N K M (k - 1))^[r] (cubeOctet L N K M k q) ↔
      ∃ t : ι → ℤ, (∀ ν, -(r : ℤ) ≤ t ν ∧ t ν ≤ r + 1) ∧
        u = q + fun ν ↦ ((t ν : ℤ) : ZMod _) := by
  induction r generalizing u with
  | zero =>
    simp only [Function.iterate_zero, id, cubeOctet, mem_image, Fintype.mem_piFinset,
      mem_insert, mem_singleton, Nat.cast_zero, neg_zero, zero_add]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun ν ↦ (t ν : ℤ), fun ν ↦ ?_, ?_⟩
      · have := ht ν
        dsimp only
        omega
      · funext ν
        simp
    · rintro ⟨t, ht, rfl⟩
      refine ⟨fun ν ↦ (t ν).toNat, fun ν ↦ ?_, ?_⟩
      · have := ht ν
        dsimp only
        omega
      · funext ν
        have h0 : ((t ν).toNat : ℤ) = t ν := Int.toNat_of_nonneg (ht ν).1
        simp only [Pi.add_apply]
        rw [← Int.cast_natCast, h0]
  | succ r ih =>
    rw [Function.iterate_succ_apply', touchRegion, mem_biUnion]
    simp only [mem_image, Fintype.mem_piFinset, mem_insert, mem_singleton]
    constructor
    · rintro ⟨q', hq', t, ht, rfl⟩
      obtain ⟨t₀, ht₀, rfl⟩ := (ih q').1 hq'
      refine ⟨t₀ + t, fun ν ↦ ?_, ?_⟩
      · have h1 := ht₀ ν
        have h2 := ht ν
        push_cast
        simp only [Pi.add_apply]
        omega
      · funext ν
        simp [add_assoc]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨q + fun ν ↦ ((max (-(r : ℤ)) (min (r + 1) (t ν)) : ℤ) : ZMod _),
        (ih _).2 ⟨fun ν ↦ max (-(r : ℤ)) (min (r + 1) (t ν)),
          fun ν ↦ ⟨by dsimp only; omega, by dsimp only; omega⟩, rfl⟩,
        fun ν ↦ t ν - max (-(r : ℤ)) (min (r + 1) (t ν)), fun ν ↦ ?_, ?_⟩
      · have := ht ν
        push_cast at this
        dsimp only
        omega
      · funext ν
        simp only [Pi.add_apply, Int.cast_sub]
        ring

end Geometry

/-! ### The sites of the enlarged octet and its comb -/

section Sites

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- The torus side is `cubeCount · s` when the cubes of side `s = M L^{k-1}` exist. -/
theorem towerSize_eq_cubeCount_mul {k : ℕ} (hs : M * L ^ (k - 1) ∣ towerSize L N K) :
    towerSize L N K = cubeCount (towerSize L N K) M L (k - 1) * (M * L ^ (k - 1)) :=
  (Nat.div_mul_cancel hs).symm

/-- **The sites of the `r`-fold enlarged octet, coordinatewise**: for cubes of side
`s = M L^{k-1}` dividing the torus, `x ∈ □^{∼r}` iff every coordinate is `Q_ν s + w_ν` with
`-r s ≤ w_ν < (r + 2) s`, `Q_ν` the label of the base cube `q` of the octet. -/
theorem mem_domainSites_iterate_touchRegion_cubeOctet_iff {k : ℕ} (hM : 0 < M)
    (hs : M * L ^ (k - 1) ∣ towerSize L N K) (r : ℕ) (q : Cubes ι L N K M (k - 1))
    (x : BareSite ι L N K) :
    x ∈ domainSites (towerSize L N K) M L (k - 1)
        ((touchRegion L N K M (k - 1))^[r] (cubeOctet L N K M k q)) ↔
      ∀ ν, ∃ w : ℤ, -((r : ℤ) * ((M * L ^ (k - 1) : ℕ) : ℤ)) ≤ w ∧
        w < ((r : ℤ) + 2) * ((M * L ^ (k - 1) : ℕ) : ℤ) ∧
        x ν = (((q ν).val * ((M * L ^ (k - 1) : ℕ) : ℤ) + w : ℤ) : ZMod _) := by
  have hs0 : 0 < M * L ^ (k - 1) := Nat.mul_pos hM (pow_pos (NeZero.pos L) _)
  have hs0' : (0 : ℤ) < ((M * L ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast hs0
  have hTs := towerSize_eq_cubeCount_mul (N := N) (K := K) hs
  have : NeZero (cubeCount (towerSize L N K) M L (k - 1)) := ⟨fun h ↦ by
    rw [h, zero_mul] at hTs
    exact NeZero.ne _ hTs⟩
  rw [domainSites, cubeSites, Set.mem_preimage, Finset.mem_coe]
  rw [mem_iterate_touchRegion_cubeOctet_iff]
  constructor
  · rintro ⟨t, ht, hx⟩ ν
    have hν := congrFun hx ν
    simp only [cubeIndex, Pi.add_apply] at hν
    have h' : (((x ν).val / (M * L ^ (k - 1)) : ℕ) : ZMod _) =
        ((((q ν).val : ℤ) + t ν : ℤ) : ZMod (cubeCount (towerSize L N K) M L (k - 1))) := by
      rw [hν, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    obtain ⟨r', hr0, hrs, hxr⟩ := exists_eq_intCast_of_natCast_val_div hTs hs0 h'
    have h1 := ht ν
    refine ⟨t ν * ((M * L ^ (k - 1) : ℕ) : ℤ) + r', by nlinarith, by nlinarith, hxr⟩
  · intro hx
    choose w hw using hx
    refine ⟨fun ν ↦ w ν / ((M * L ^ (k - 1) : ℕ) : ℤ), fun ν ↦ ⟨?_, ?_⟩, ?_⟩
    · exact Int.le_ediv_of_mul_le hs0' (by linarith [(hw ν).1])
    · exact Int.lt_add_one_iff.1 (lt_of_lt_of_eq (Int.ediv_lt_of_lt_mul hs0' (hw ν).2.1)
        (by ring))
    · funext ν
      simp only [cubeIndex, Pi.add_apply]
      rw [(hw ν).2.2, natCast_val_intCast_div_of_eq hTs hs0, add_comm,
        Int.add_mul_ediv_right _ _ hs0'.ne', Int.cast_add, Int.cast_natCast,
        ZMod.natCast_zmod_val, add_comm]

/-- **With at most twelve cubes per side the enlarged octet is the torus**: `□^{∼5}` has twelve
cubes per side (L40306–40307), so it covers every residue of a torus of at most twelve cubes. -/
theorem mem_domainSites_iterate_touchRegion_cubeOctet_of_cubeCount_le {k : ℕ} (hM : 0 < M)
    (hs : M * L ^ (k - 1) ∣ towerSize L N K) (h12 : cubeCount (towerSize L N K) M L (k - 1) ≤ 12)
    (q : Cubes ι L N K M (k - 1)) (x : BareSite ι L N K) :
    x ∈ domainSites (towerSize L N K) M L (k - 1)
        ((touchRegion L N K M (k - 1))^[5] (cubeOctet L N K M k q)) := by
  have hs0 : 0 < M * L ^ (k - 1) := Nat.mul_pos hM (pow_pos (NeZero.pos L) _)
  have hTs := towerSize_eq_cubeCount_mul (N := N) (K := K) hs
  have : NeZero (cubeCount (towerSize L N K) M L (k - 1)) := ⟨fun h ↦ by
    rw [h, zero_mul] at hTs
    exact NeZero.ne _ hTs⟩
  rw [domainSites, cubeSites, Set.mem_preimage, Finset.mem_coe]
  rw [mem_iterate_touchRegion_cubeOctet_iff]
  set C := cubeCount (towerSize L N K) M L (k - 1) with hC
  set y := cubeIndex (M * L ^ (k - 1)) C x
  refine ⟨fun ν ↦ if ((y ν - q ν).val : ℤ) ≤ 6 then ((y ν - q ν).val : ℤ)
      else ((y ν - q ν).val : ℤ) - C, fun ν ↦ ?_, ?_⟩
  · have hv := (y ν - q ν).val_lt
    dsimp only
    split_ifs <;> omega
  · funext ν
    simp only [Pi.add_apply]
    have e : (((if ((y ν - q ν).val : ℤ) ≤ 6 then ((y ν - q ν).val : ℤ)
        else ((y ν - q ν).val : ℤ) - C) : ℤ) : ZMod C) = y ν - q ν := by
      split_ifs <;> simp
    rw [e]
    ring

omit [Fintype ι] [LinearOrder ι] in
/-- **The comb base of an octet** `y₀` (L40322–40324) lies within `L^k` of the centre
`x_□ = (Q + 1) s` of the octet: every coordinate is `Q_ν s + u_ν` with `s < 2 u_ν < 3 s` when
`2 L^k ≤ s = M L^{k-1}`. -/
theorem exists_octetCombBase_apply_eq {k : ℕ} (hk : k ≤ K)
    (hLs : 2 * L ^ k ≤ M * L ^ (k - 1)) (q : Cubes ι L N K M (k - 1)) (ν : ι) :
    ∃ u : ℤ, ((M * L ^ (k - 1) : ℕ) : ℤ) < 2 * u ∧ 2 * u < 3 * ((M * L ^ (k - 1) : ℕ) : ℤ) ∧
      octetCombBase L N K M k q ν =
        (((q ν).val * ((M * L ^ (k - 1) : ℕ) : ℤ) + u : ℤ) : ZMod _) := by
  have hidx := towerIndex_levelEmbedN (L := L) (N := N) (K := K) (Nat.sub_le K k)
    (towerIndex L N K (K - k) (octetCorner L N K M k q))
  have hv := congrArg (fun z ↦ (z ν).val) hidx
  rw [val_towerIndex (Nat.sub_le K k), val_towerIndex (Nat.sub_le K k),
    show K - (K - k) = k by omega] at hv
  change (octetCombBase L N K M k q ν).val / L ^ k = (octetCorner L N K M k q ν).val / L ^ k at hv
  set vy := (octetCombBase L N K M k q ν).val with hvy
  set vx := (octetCorner L N K M k q ν).val with hvx
  have hb : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hy := Nat.div_add_mod vy (L ^ k)
  have hx := Nat.div_add_mod vx (L ^ k)
  have hy' := Nat.mod_lt vy hb
  have hx' := Nat.mod_lt vx hb
  have hyz : ((L : ℤ) ^ k) * ((vy / L ^ k : ℕ) : ℤ) + ((vy % L ^ k : ℕ) : ℤ) = vy := by
    exact_mod_cast hy
  have hxz : ((L : ℤ) ^ k) * ((vx / L ^ k : ℕ) : ℤ) + ((vx % L ^ k : ℕ) : ℤ) = vx := by
    exact_mod_cast hx
  have hvz : ((vy / L ^ k : ℕ) : ℤ) = ((vx / L ^ k : ℕ) : ℤ) := by exact_mod_cast hv
  have hdiff : (vy : ℤ) - vx = ((vy % L ^ k : ℕ) : ℤ) - ((vx % L ^ k : ℕ) : ℤ) := by
    rw [← hyz, ← hxz, hvz]
    ring
  have hy'' : ((vy % L ^ k : ℕ) : ℤ) < (L : ℤ) ^ k := by exact_mod_cast hy'
  have hx'' : ((vx % L ^ k : ℕ) : ℤ) < (L : ℤ) ^ k := by exact_mod_cast hx'
  have hy0 := Int.natCast_nonneg (vy % L ^ k)
  have hx0 := Int.natCast_nonneg (vx % L ^ k)
  have hd1 : (vy : ℤ) - vx < L ^ k := by rw [hdiff]; linarith
  have hd2 : -((L : ℤ) ^ k) < (vy : ℤ) - vx := by rw [hdiff]; linarith
  have hLs' : 2 * (L : ℤ) ^ k ≤ ((M * L ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast hLs
  refine ⟨((M * L ^ (k - 1) : ℕ) : ℤ) + ((vy : ℤ) - vx), by linarith, by linarith, ?_⟩
  have hxval : ((vx : ℤ) : ZMod (towerSize L N K)) =
      ((((q ν).val + 1) * ((M * L ^ (k - 1) : ℕ) : ℤ) : ℤ) : ZMod _) := by
    rw [Int.cast_natCast, hvx, ZMod.natCast_zmod_val]
    simp only [octetCorner]
    push_cast
    ring
  calc octetCombBase L N K M k q ν = ((vy : ℤ) : ZMod (towerSize L N K)) := by
        rw [Int.cast_natCast, hvy, ZMod.natCast_zmod_val]
    _ = ((vx : ℤ) : ZMod (towerSize L N K)) + (((vy : ℤ) - vx : ℤ) : ZMod _) := by
        push_cast
        ring
    _ = _ := by
        rw [hxval]
        push_cast
        ring

end Sites

/-! ### The comb stays in the enlarged octet -/

section Comb

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N]

/-- **The coordinate comb of an octet stays in `□^{∼5}`** (L40322–40327: the comb `Γ_{y₀,x}` of
the comb base `y₀`, "a comb has at most `3N` edges" of `Z`): for cubes of side `s = M L^{k-1}`
dividing the torus, at least thirteen of them per side, `2 L^k ≤ s` and a comb order without
repetition, every link of the comb from `y₀` to a site `x` of `□^{∼5}` is an inner bond of
`□^{∼5}`. Coordinatewise `x = Q s + w` with `-5 s ≤ w < 7 s` and `y₀ = Q s + u` with
`s < 2u < 3s`, so `|2(w - u)| < 13 s ≤ T`: the comb displacement of least absolute value is
`w - u` and the comb runs between `u` and `w`. -/
theorem isInnerLink_of_mem_pathLinks_octetComb {k : ℕ} (hk : k ≤ K) (hM : 0 < M)
    (hLs : 2 * L ^ k ≤ M * L ^ (k - 1)) (hs : M * L ^ (k - 1) ∣ towerSize L N K)
    (h13 : 13 * (M * L ^ (k - 1)) ≤ towerSize L N K) {oc : List ι} (hoc : oc.Nodup)
    (q : Cubes ι L N K M (k - 1)) {x : BareSite ι L N K}
    (hx : x ∈ domainSites (towerSize L N K) M L (k - 1)
      ((touchRegion L N K M (k - 1))^[5] (cubeOctet L N K M k q)))
    {l : LatticeLink (BareSite ι L N K) ι}
    (hl : l ∈ pathLinks (Pi.single · 1) (octetCombBase L N K M k q)
      (axialWord oc fun μ ↦ (x μ - octetCombBase L N K M k q μ).valMinAbs)) :
    IsInnerLink (Pi.single · 1) (domainSites (towerSize L N K) M L (k - 1)
      ((touchRegion L N K M (k - 1))^[5] (cubeOctet L N K M k q))) l := by
  have h13' : 13 * ((M * L ^ (k - 1) : ℕ) : ℤ) ≤ (towerSize L N K : ℤ) := by exact_mod_cast h13
  rw [mem_domainSites_iterate_touchRegion_cubeOctet_iff hM hs] at hx
  choose w hw using hx
  choose u hu using exists_octetCombBase_apply_eq (N := N) hk hLs q
  have hd : (fun μ ↦ (x μ - octetCombBase L N K M k q μ).valMinAbs) = fun μ ↦ w μ - u μ := by
    funext μ
    have h1 := hw μ
    have h2 := hu μ
    rw [h1.2.2, h2.2.2, ← Int.cast_sub, show ((q μ).val : ℤ) * ((M * L ^ (k - 1) : ℕ) : ℤ) +
      w μ - (((q μ).val : ℤ) * ((M * L ^ (k - 1) : ℕ) : ℤ) + u μ) = w μ - u μ by ring]
    simp only [Nat.cast_ofNat] at h1
    exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by linarith, by linarith⟩
  rw [hd] at hl
  obtain ⟨p, hp, hpd, hsite⟩ := exists_eq_of_mem_pathLinks_axialWord
    (e := fun μ ↦ Pi.single μ (1 : ZMod (towerSize L N K))) hoc (n := fun μ ↦ w μ - u μ)
    (p := 0) (fun κ ↦ ⟨min_le_left _ _, le_max_left _ _⟩) (fun κ _ ↦ rfl)
    (x := octetCombBase L N K M k q) (l := l) (by simpa using hl)
  rw [sum_zsmul_single_one] at hsite
  have key : ∀ p' : ι → ℤ, (∀ κ, min 0 (w κ - u κ) ≤ p' κ ∧ p' κ ≤ max 0 (w κ - u κ)) →
      octetCombBase L N K M k q + (fun ν ↦ (p' ν : ZMod (towerSize L N K))) ∈
        domainSites (towerSize L N K) M L (k - 1)
          ((touchRegion L N K M (k - 1))^[5] (cubeOctet L N K M k q)) := by
    intro p' hp'
    rw [mem_domainSites_iterate_touchRegion_cubeOctet_iff hM hs]
    intro ν
    have h1 := hw ν
    have h2 := hu ν
    have h3 := hp' ν
    refine ⟨u ν + p' ν, ?_, ?_, ?_⟩
    · simp only [Nat.cast_ofNat] at h1 ⊢
      generalize ((M * L ^ (k - 1) : ℕ) : ℤ) = s at h1 h2 h3 ⊢
      omega
    · simp only [Nat.cast_ofNat] at h1 ⊢
      generalize ((M * L ^ (k - 1) : ℕ) : ℤ) = s at h1 h2 h3 ⊢
      omega
    · rw [Pi.add_apply, h2.2.2]
      push_cast
      ring
  refine ⟨?_, ?_⟩
  · rw [hsite]
    exact key p hp
  · have e : l.site + Pi.single l.dir (1 : ZMod (towerSize L N K)) =
        octetCombBase L N K M k q +
          fun ν ↦ (((p + Pi.single l.dir 1 : ι → ℤ) ν : ℤ) : ZMod (towerSize L N K)) := by
      rw [hsite]
      funext ν
      simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> push_cast <;> ring
    change l.site + Pi.single l.dir 1 ∈ _
    rw [e]
    refine key _ fun κ ↦ ?_
    have h1 := hp κ
    by_cases hκ : κ = l.dir
    · subst hκ
      simp only [Pi.add_apply, Pi.single_eq_same]
      omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hκ, add_zero]
      exact h1

end Comb

/-! ### Locality of the octet evaluation -/

section Locality

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

omit [Fintype ι] [LinearOrder ι] in
/-- The cast between two tori of the same side keeps the residues. -/
theorem val_castSite_of_eq {a b : ℕ} [NeZero b] (h : a = b) (x : ι → ZMod a) (ν : ι) :
    (castSite ι a b x ν).val = (x ν).val := by
  subst h
  rw [castSite_self]

omit [Fintype ι] in
/-- The cast between two tori of the same side commutes with a unit step. -/
theorem castSite_add_single_of_eq {a b : ℕ} (h : a = b) (x : ι → ZMod a) (μ : ι) :
    castSite ι a b (x + Pi.single μ 1) = castSite ι a b x + Pi.single μ 1 := by
  subst h
  simp

omit [Fintype ι] [LinearOrder ι] in
/-- The torus of the tower of depth `m ≤ K` over `(ℤ/L^{K-m} N)^ι` is the bare torus. -/
theorem towerSize_towerSize_sub {L N K m : ℕ} (hm : m ≤ K) :
    towerSize L (towerSize L N (K - m)) m = towerSize L N K := by
  rw [towerSize_eq, towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hm]

omit [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- **Truncation keeps separation** (L2253–2257): a region sequence separated to depth `n` stays
separated after truncation at `n` (`truncatedDomains`; the members of index `≤ n` agree). -/
theorem isSeparatedTower_truncatedDomains {L N K 𝔐 R₁ i m : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (h : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ i m Ω) :
    IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ i m (truncatedDomains Ω m) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht x hx z hz ↦ ?_⟩
  · rw [truncatedDomains_of_le ht.le, truncatedDomains_of_le (by omega)]
    exact h1 t ht
  · rw [truncatedDomains_of_le ht]
    exact h2 t ht
  · rw [truncatedDomains_of_le (by omega)] at hx
    rw [truncatedDomains_of_le ht.le] at hz
    exact h3 t ht x hx z hz

variable (D : ConstructionData ι n) [NeZero D.L]

omit [Fintype n] [DecidableEq n] in
/-- **The initial region of the octet tower is `□^{∼5}`** (L40306–40309), read through the
identification of the tori. -/
theorem mem_octetTower_zero_iff (N K k : ℕ) [NeZero N] (q : Cubes ι D.L N K D.M (k - 1))
    (m : ℕ) {x : BareSite ι D.L (towerSize D.L N (K - m)) m} :
    x ∈ octetTower D N K k q m 0 ↔ castSite ι _ (towerSize D.L N K) x ∈
      domainSites (towerSize D.L N K) D.M D.L (k - 1)
        ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q)) := by
  classical
  unfold octetTower
  rw [truncatedDomains_of_le (Nat.zero_le m), ruleTower_zero, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

omit [Fintype n] [DecidableEq n] in
/-- **The octet tower is separated** (YM3 L2253–2257, "Both tower rules satisfy this
condition"): for `M₁ ≥ R₁ 𝔐` (as powers of `L`, `𝔐′ + r₁′ ≤ m₁′`), `M ≥ M₁` and level-`(k-1)`
cubes dividing the torus, the `𝔯₁` tower of `□^{∼5}` truncated at depth `m ≤ K` is separated
(`isSeparatedTower_ruleTower`): its initial region is a union of `𝔐`-cubes. -/
theorem isSeparatedTower_octetTower (N K k : ℕ) [NeZero N] {m : ℕ} (hm : m ≤ K)
    (hL : 2 ≤ D.L) (h𝔐 : D.𝔐' + D.r₁' ≤ D.m₁') (hM : D.m₁' ≤ D.m')
    (hs : D.M * D.L ^ (k - 1) ∣ towerSize D.L N K) (q : Cubes ι D.L N K D.M (k - 1)) :
    IsSeparatedTower ι (towerSize D.L (towerSize D.L N (K - m)) m) D.L D.𝔐 (D.L ^ D.r₁') 0 m
      (octetTower D N K k q m) := by
  have h𝔐s : D.𝔐 ∣ D.M * D.L ^ (k - 1) :=
    (pow_dvd_pow D.L (by omega : D.𝔐' ≤ D.m')).trans (dvd_mul_right _ _)
  have hT := towerSize_towerSize_sub (L := D.L) (N := N) hm
  classical
  unfold octetTower
  refine isSeparatedTower_truncatedDomains (isSeparatedTower_ruleTower TowerRule.one hL
    (pow_dvd_pow D.L (by omega)) ?_ (pow_pos (by omega) _) (fun x hx y hy ↦ ?_) (fun hd ↦ ?_) m)
  · rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    replace hx := hx.2
    rw [domainSites, cubeSites, Set.mem_preimage] at hx ⊢
    rw [pow_zero, mul_one] at hy
    have heq : cubeIndex (D.M * D.L ^ (k - 1)) (cubeCount (towerSize D.L N K) D.M D.L (k - 1))
        (castSite ι _ (towerSize D.L N K) y) =
          cubeIndex (D.M * D.L ^ (k - 1)) (cubeCount (towerSize D.L N K) D.M D.L (k - 1))
            (castSite ι _ (towerSize D.L N K) x) := by
      funext μ
      simp only [cubeIndex]
      rw [val_castSite_of_eq hT, val_castSite_of_eq hT, div_eq_div_of_dvd h𝔐s (hy μ)]
    rw [heq]
    exact hx
  · rw [pow_zero, mul_one, hT] at hd
    exact absurd (h𝔐s.trans hs) hd

/-- **The logarithmic datum of the octet rows reads only the inner bonds of `□^{∼5}`**
(L40306–40309, II-49-44 "depends only on `𝐔` on the inner bonds of `□^{∼5}`"): for a separated
octet tower with `2 L ≤ R₁ 𝔐` the blocks of the end points of every reduced row lie in the initial
region `□^{∼5}` (`mem_of_towerIndex_mem_reducedRows`), and the complex average of a row reads only
the links of these blocks (`finestComplexAverage_congr`). -/
theorem octetRowLog_congr (N K k : ℕ) [NeZero N] {m : ℕ} (hm : m ≤ K)
    (q : Cubes ι D.L N K D.M (k - 1))
    (hsep : IsSeparatedTower ι (towerSize D.L (towerSize D.L N (K - m)) m) D.L D.𝔐
      (D.L ^ D.r₁') 0 m (octetTower D N K k q m))
    (hR : 2 * D.L ≤ D.L ^ D.r₁' * D.𝔐)
    {W W' : LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ}
    (hW : ∀ l, IsInnerLink (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) l → W l = W' l) :
    octetRowLog D N K k q m W = octetRowLog D N K k q m W' := by
  have hT := towerSize_towerSize_sub (L := D.L) (N := N) hm
  funext r
  simp only [octetRowLog]
  rw [(finestComplexAverage_congr (L := D.L) (N := towerSize D.L N (K - m)) (K := m)
    (W := fun l ↦ W (castLink _ _ l)) (W' := fun l ↦ W' (castLink _ _ l)) (c := r.2.1)
    (Nat.le_of_lt_succ r.1.2) fun l h₁ h₂ ↦ hW _ ⟨?_, ?_⟩).1]
  · exact (mem_octetTower_zero_iff D N K k q m).1
      (mem_of_towerIndex_mem_reducedRows hsep hR r.2.2 h₁)
  · have h := (mem_octetTower_zero_iff D N K k q m).1
      (mem_of_towerIndex_mem_reducedRows hsep hR r.2.2 h₂)
    rw [castSite_add_single_of_eq hT] at h
    exact h

omit [Fintype ι] [NeZero D.L] in
/-- **The comb normalisation `v(y₀) = I`** (eq:octet-comb-datum, L40334–40340, with
`v = g⁻¹|_{𝐁^□_n}`): the comb gauge is `1` at the comb base, whose comb is empty. -/
theorem octetCombGauge_octetCombBase (oc : List ι) (N K k : ℕ) (q : Cubes ι D.L N K D.M (k - 1))
    (U : LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ) :
    octetCombGauge D oc N K k q U (octetCombBase D.L N K D.M k q) = 1 := by
  have h : (fun μ ↦ (octetCombBase D.L N K D.M k q μ -
      octetCombBase D.L N K D.M k q μ).valMinAbs) = 0 := by
    funext μ
    simp
  rw [octetCombGauge, h, axialWord_zero, pathHolonomy_nil]

/-- **The comb gauge on `□^{∼5}` reads only the inner bonds of `□^{∼5}`**
(`isInnerLink_of_mem_pathLinks_octetComb`, `pathHolonomy_congr`). -/
theorem octetCombGauge_congr (oc : List ι) {N K k : ℕ} [NeZero N] (hk : k ≤ K)
    (hLs : 2 * D.L ^ k ≤ D.M * D.L ^ (k - 1)) (hs : D.M * D.L ^ (k - 1) ∣ towerSize D.L N K)
    (h13 : 13 * (D.M * D.L ^ (k - 1)) ≤ towerSize D.L N K) (hoc : oc.Nodup)
    (q : Cubes ι D.L N K D.M (k - 1))
    {U U' : LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, IsInnerLink (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) l → U l = U' l)
    {x : BareSite ι D.L N K}
    (hx : x ∈ domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) :
    octetCombGauge D oc N K k q U x = octetCombGauge D oc N K k q U' x :=
  pathHolonomy_congr fun l hl ↦ hU l (isInnerLink_of_mem_pathLinks_octetComb hk
    (pow_pos (NeZero.pos D.L) _) hLs hs h13 hoc q hx hl)

/-- **The comb-gauged field `W = 𝐔^g` on the inner bonds of `□^{∼5}` reads only the inner bonds
of `□^{∼5}`** (`octetCombGauge_congr` at both end points). -/
theorem octetCombField_congr (oc : List ι) {N K k : ℕ} [NeZero N] (hk : k ≤ K)
    (hLs : 2 * D.L ^ k ≤ D.M * D.L ^ (k - 1)) (hs : D.M * D.L ^ (k - 1) ∣ towerSize D.L N K)
    (h13 : 13 * (D.M * D.L ^ (k - 1)) ≤ towerSize D.L N K) (hoc : oc.Nodup)
    (q : Cubes ι D.L N K D.M (k - 1))
    {U U' : LatticeLink (BareSite ι D.L N K) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, IsInnerLink (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) l → U l = U' l)
    {l : LatticeLink (BareSite ι D.L N K) ι}
    (hl : IsInnerLink (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) l) :
    octetCombField D oc N K k q U l = octetCombField D oc N K k q U' l := by
  simp only [octetCombField, gaugeTransform, LatticeLink.target]
  rw [octetCombGauge_congr D oc hk hLs hs h13 hoc q hU hl.1,
    octetCombGauge_congr D oc hk hLs hs h13 hoc q hU hl.2, hU l hl]

/-- **The octet evaluation depends only on `𝐔` on the inner bonds of `□^{∼5}`** (Proposition
II-49-44, L40733–40746, the locality clause; `E^□` of II-48-33, L40711–40723): two pairs whose
configurations agree on the inner bonds of `□^{∼5}` have the same octet evaluation, for every
term `E`, every level `j` and every domain `X`. Hypotheses: `k ≤ K`; a comb order without
repetition; the standing conditions on the powers of `L` (YM3 L37666–37670, L41409: `L ≥ 2`,
`R₁ 𝔐 ≥ L²` (I-58-22's `R₁ 𝔐 ≥ L² ρ`), `M₁ ≥ R₁ 𝔐`, `M ≥ M₁`, as exponents); the cubes of
`π_{k-1}` partition the torus. Proof: on a torus of at most twelve cubes per side `□^{∼5}` is the
torus; otherwise the comb gauge reads only the inner bonds of `□^{∼5}` (the comb stays there),
the octet tower is separated, so the row averages read only the inner bonds of its initial region
`□^{∼5}`, and `A_{□,k}`, `A_{□,j}`, the current and `E^□` are functions of the row datum. -/
theorem octetEvaluation_congr (oc : List ι) (aorb rB r : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k j : ℕ)
    (q : Cubes ι D.L N K D.M (k - 1)) (X : Region ι D.L N K D.M j)
    (E : Pair ι n (BareSite ι D.L N K) → ℂ) (hk : k ≤ K) (hoc : oc.Nodup) (hL : 2 ≤ D.L)
    (hR : 2 ≤ D.𝔐' + D.r₁') (h𝔐 : D.𝔐' + D.r₁' ≤ D.m₁') (hM : D.m₁' ≤ D.m')
    (hs : D.M * D.L ^ (k - 1) ∣ towerSize D.L N K) {P P' : Pair ι n (BareSite ι D.L N K)}
    (hP : ∀ l, IsInnerLink (Pi.single · 1) (domainSites (towerSize D.L N K) D.M D.L (k - 1)
      ((touchRegion D.L N K D.M (k - 1))^[5] (cubeOctet D.L N K D.M k q))) l → P.1 l = P'.1 l) :
    octetEvaluation D oc aorb rB r N K A k j q X E P =
      octetEvaluation D oc aorb rB r N K A k j q X E P' := by
  have hM0 : 0 < D.M := pow_pos (NeZero.pos D.L) _
  by_cases h13 : 13 * (D.M * D.L ^ (k - 1)) ≤ towerSize D.L N K
  · have hLs : 2 * D.L ^ k ≤ D.M * D.L ^ (k - 1) := by
      rw [ConstructionData.M_eq, ← pow_add]
      calc 2 * D.L ^ k ≤ D.L * D.L ^ k := Nat.mul_le_mul_right _ hL
        _ = D.L ^ (k + 1) := (pow_succ' _ _).symm
        _ ≤ D.L ^ (D.m' + (k - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hR' : 2 * D.L ≤ D.L ^ D.r₁' * D.𝔐 := by
      rw [ConstructionData.𝔐_eq, ← pow_add]
      calc 2 * D.L ≤ D.L * D.L := Nat.mul_le_mul_right _ hL
        _ = D.L ^ 2 := (sq _).symm
        _ ≤ D.L ^ (D.r₁' + D.𝔐') := Nat.pow_le_pow_right (by omega) (by omega)
    have hW := octetRowLog_congr D N K k hk q
      (isSeparatedTower_octetTower D N K k hk hL h𝔐 hM hs q) hR'
      (W := octetCombField D oc N K k q P.1) (W' := octetCombField D oc N K k q P'.1)
      fun l hl ↦ octetCombField_congr D oc hk hLs hs h13 hoc q hP hl
    unfold octetEvaluation octetInnerTriple octetInnerPotential octetCoarsePotential
    rw [hW]
  · have hTs := towerSize_eq_cubeCount_mul (L := D.L) (N := N) (K := K) (M := D.M) (k := k) hs
    have h12 : cubeCount (towerSize D.L N K) D.M D.L (k - 1) ≤ 12 := by
      by_contra hc
      exact h13 (hTs ▸ Nat.mul_le_mul_right _ (by omega))
    have hP1 : P.1 = P'.1 := funext fun l ↦ hP l
      ⟨mem_domainSites_iterate_touchRegion_cubeOctet_of_cubeCount_le hM0 hs h12 q _,
        mem_domainSites_iterate_touchRegion_cubeOctet_of_cubeCount_le hM0 hs h12 q _⟩
    unfold octetEvaluation
    rw [hP1]

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- **Witness of the standing conditions** of `octetEvaluation_congr`: construction data with
`L = 13`, `𝔐 = R₁ = L`, `M₁ = M = L²`. -/
theorem exists_constructionData_octetLocality :
    ∃ D : ConstructionData ι n, 2 ≤ D.L ∧ 2 ≤ D.𝔐' + D.r₁' ∧ D.𝔐' + D.r₁' ≤ D.m₁' ∧
      D.m₁' ≤ D.m' := by
  obtain ⟨D₀⟩ := ConstructionData.nonempty (ι := ι) (n := n)
  exact ⟨{ D₀ with L := 13, 𝔐' := 1, r₁' := 1, m₁' := 2, m' := 2 }, by norm_num, le_rfl,
    le_rfl, le_rfl⟩

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [NeZero D.L] in
/-- **Witness of the cube hypothesis** of `octetEvaluation_congr`: on the torus of side
`L^K M` the cubes of side `M L^{k-1}` exist for `k ≤ K + 1`. -/
theorem dvd_towerSize_cubeSide {K k : ℕ} (hk : k ≤ K + 1) :
    D.M * D.L ^ (k - 1) ∣ towerSize D.L D.M K := by
  rw [towerSize_eq, mul_comm D.M]
  exact mul_dvd_mul_right (pow_dvd_pow D.L (by omega)) _

end Locality

end LatticeGauge.LargeField
