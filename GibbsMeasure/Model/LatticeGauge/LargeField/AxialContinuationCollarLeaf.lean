/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialContinuationCollar

/-!
# The collar plaquette of a cube union, and the continuation half of (iv) at its own domains

The continuation half of the tower condition (iv) quantifies over the axial continuations
`IsAxialContinuation(Of) ε₀ ξ_j Ω U (twistTube … α₁ X) F` on the maximal subsequences
`Ω = maximalDomainsUpTo L 2 p M₁ R₁ X m` of a union `X = domainSites (towerSize L 2 p) M L j Xc`
of cubes of side `M L^j` (lgt `towerBounds_of_isRegularDecomposition_of_isAxialContinuation`,
CMP 109 p. 262; its twin at the maps of the steps). `AxialContinuationCollar` proves that no such
continuation exists when `Ω 0` contains a plaquette whose four corners have layer `0`. Here such
a plaquette is constructed at the leaf's own domains, so the vacuity is a theorem in the leaf's
binders (statements about the Lean objects; nothing is claimed here about Bałaban's print):

* `exists_mem_add_single_notMem`: a set of sites of a discrete torus that contains one site and
  misses another has a site `c` with `c + e_μ` outside, for some direction `μ`;
* `cubeIndex_natCast`, `cubeIndex_offset`, `cubeIndex_offset_add_single`: the cube of the site
  `s c + r` of `(ℤ/(s N_c))^ι` is `c` for `0 ≤ r < s`, and `c + e_μ` one step across `r_μ = s - 1`;
* `exists_plaquette_mem_cubeSites_add_single_notMem`: a cube `c ∈ Xc` with `c + e_μ ∉ Xc` carries,
  on its face `x_μ ≡ s - 1`, a plaquette whose four corners `b` lie in the cube union and have
  `b + e_μ` outside it (cubes of side `s ≥ 2`, two directions other than `μ`);
* `LargeField.exists_plaquette_layer_maximalDomainsUpTo_domainSites`: a union `X` of cubes of side
  `s ≥ 2` dividing the side of the torus `(ℤ/n)⁴`, neither empty nor the whole torus, has a
  plaquette whose four corners lie in `Ω 0 = X` with layer `0`, on every maximal subsequence of
  separation `ϱ ≥ 1`;
* `EventuallyChosen.not_exists_isAxialContinuation_one`: the flat-background non-existence of
  `AxialContinuationCollar` (`not_exists_isAxialContinuationOf_one`) at (0.4), by name;
* `EventuallyChosen.not_exists_isAxialContinuationOf_domainSites`: at every fixed level `j`, far
  enough along the order of choice, at the leaf's domains (`X = domainSites (towerSize L 2 p)
  (L^{m'}) L j Xc` with `∅ ≠ X ≠ univ`, `Ω = maximalDomainsUpTo L 2 p (L^{m'₁}) (L^{r'₁}) X m`), at
  every `SU(N)` background whose plaquettes on `X` are within `sin (L^{-j} α₁ / 2) - ε₀` of `1`,
  for every family of one-step maps and every depth `m`, NO axial continuation along
  `twistTube … α₁ X` exists; `…_one` at `U = 1`; `…_singleton_zero` at the single cube `0`;
  `not_exists_isAxialContinuation_domainSites` at (0.4);
* `EventuallyChosen.towerBounds_of_isAxialContinuation_domainSites` and
  `…_isAxialContinuationOf_…`: hence the clause `∀ m, 1 ≤ m → m ≤ j → ∀ F, IsAxialContinuation(Of)
  … → TowerBounds …` of the continuation leaf (and of its twin) holds there, by vacuity;
* `domainSites_singleton_zero_nonempty_and_ne_univ`: the hypotheses are met, by the single cube `0`
  at every torus with `m' + j ≤ p`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section CubeCollar

variable {ι : Type*}

/-- **A boundary step of a set of sites of a discrete torus**: if `S ⊆ (ℤ/N)^ι` contains `c₀` and
misses `c₁`, some `c ∈ S` has `c + e_μ ∉ S` for a direction `μ` (the steps `e_μ` generate the
torus as a monoid). -/
theorem exists_mem_add_single_notMem [Finite ι] [DecidableEq ι] {N : ℕ} [NeZero N]
    {S : Set (ι → ZMod N)} {c₀ c₁ : ι → ZMod N} (h₀ : c₀ ∈ S) (h₁ : c₁ ∉ S) :
    ∃ c ∈ S, ∃ μ, c + Pi.single μ 1 ∉ S := by
  have : Fintype ι := Fintype.ofFinite ι
  by_contra! h
  let T : AddSubmonoid (ι → ZMod N) :=
    { carrier := {v | ∀ a ∈ S, a + v ∈ S}
      zero_mem' := fun a ha ↦ by simpa using ha
      add_mem' := fun {v w} hv hw a ha ↦ by
        rw [← add_assoc]
        exact hw _ (hv a ha) }
  have hmem (v : ι → ZMod N) : v ∈ T ↔ ∀ a ∈ S, a + v ∈ S := Iff.rfl
  have hT (v : ι → ZMod N) : v ∈ T := by
    have hv : v = ∑ μ, (v μ).val • (Pi.single μ 1 : ι → ZMod N) := by
      ext ν
      rw [Finset.sum_apply, Finset.sum_eq_single ν (fun μ _ hμ ↦ by
          rw [Pi.smul_apply, Pi.single_eq_of_ne' hμ, smul_zero])
          (fun h ↦ absurd (Finset.mem_univ ν) h),
        Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [hv]
    exact sum_mem fun μ _ ↦ nsmul_mem ((hmem _).2 fun a ha ↦ h a ha μ) _
  have h₂ := (hmem _).1 (hT (c₁ - c₀)) c₀ h₀
  rw [add_sub_cancel] at h₂
  exact h₁ h₂

/-- **The cube of a site with natural coordinates** on `(ℤ/(s N_c))^ι`, cubes of side `s`:
`cubeIndex s N_c (a mod s N_c) = ⌊a / s⌋ mod N_c`. -/
theorem cubeIndex_natCast {n s Nc : ℕ} (hn : n = s * Nc) (a : ι → ℕ) :
    cubeIndex s Nc (fun ν ↦ ((a ν : ℕ) : ZMod n)) = fun ν ↦ ((a ν / s : ℕ) : ZMod Nc) := by
  subst hn
  funext ν
  simp only [cubeIndex]
  rw [ZMod.val_natCast, Nat.mod_mul_right_div_self, ZMod.natCast_mod]

/-- **The cube of the site `s c + r`**, `0 ≤ r < s`, is `c`. -/
theorem cubeIndex_offset {n s Nc : ℕ} [NeZero Nc] (hn : n = s * Nc) (hs : 0 < s)
    (c : ι → ZMod Nc) {r : ι → ℕ} (hr : ∀ ν, r ν < s) :
    cubeIndex s Nc (fun ν ↦ ((s * (c ν).val + r ν : ℕ) : ZMod n)) = c := by
  refine (cubeIndex_natCast hn (fun ν ↦ s * (c ν).val + r ν)).trans (funext fun ν ↦ ?_)
  rw [Nat.mul_add_div hs, Nat.div_eq_of_lt (hr ν), add_zero, ZMod.natCast_zmod_val]

/-- **The cube one step across the face `r_μ = s - 1`**: the site `s c + r + e_μ`, `0 ≤ r < s`,
`r_μ = s - 1`, lies in the cube `c + e_μ`. -/
theorem cubeIndex_offset_add_single [DecidableEq ι] {n s Nc : ℕ} [NeZero Nc] (hn : n = s * Nc)
    (hs : 0 < s) (c : ι → ZMod Nc) {r : ι → ℕ} (hr : ∀ ν, r ν < s) {μ : ι}
    (hμ : r μ + 1 = s) :
    cubeIndex s Nc ((fun ν ↦ ((s * (c ν).val + r ν : ℕ) : ZMod n)) + Pi.single μ 1) =
      c + Pi.single μ 1 := by
  have h : (fun ν ↦ ((s * (c ν).val + r ν : ℕ) : ZMod n)) + Pi.single μ 1 =
      fun ν ↦ ((s * (c ν).val + r ν + (Pi.single μ 1 : ι → ℕ) ν : ℕ) : ZMod n) := by
    funext ν
    by_cases hν : ν = μ
    · rw [hν]
      simp
    · simp [hν]
  rw [h]
  refine (cubeIndex_natCast hn (fun ν ↦ s * (c ν).val + r ν + (Pi.single μ 1 : ι → ℕ) ν)).trans
    (funext fun ν ↦ ?_)
  change (((s * (c ν).val + r ν + (Pi.single μ 1 : ι → ℕ) ν) / s : ℕ) : ZMod Nc) =
    c ν + (Pi.single μ 1 : ι → ZMod Nc) ν
  by_cases hν : ν = μ
  · have h1 : s * (c μ).val + r μ + 1 = s * ((c μ).val + 1) := by
      rw [mul_add, mul_one]
      omega
    rw [hν, Pi.single_eq_same, Pi.single_eq_same, h1, Nat.mul_div_cancel_left _ hs,
      Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  · rw [Pi.single_eq_of_ne hν, Pi.single_eq_of_ne hν, add_zero, add_zero, Nat.mul_add_div hs,
      Nat.div_eq_of_lt (hr ν), add_zero, ZMod.natCast_zmod_val]

/-- **A collar plaquette on the face of a boundary cube**: on `(ℤ/n)^ι`, `n = s N_c`, cubes of
side `s ≥ 2`, if the cube `c` lies in `Xc` and its neighbour `c + e_μ` does not, then for two
directions `ν₁ < ν₂` other than `μ` the plaquette at the site `s c + (s - 1) e_μ` in the
directions `ν₁, ν₂` (on the face `x_μ ≡ s - 1` of the cube `c`) has its four corners `b` in the
cube union `cubeSites s N_c Xc`, each with `b + e_μ` outside it. -/
theorem exists_plaquette_mem_cubeSites_add_single_notMem [LinearOrder ι] {n s Nc : ℕ}
    [NeZero Nc] (hn : n = s * Nc) (hs : 2 ≤ s) {Xc : Set (ι → ZMod Nc)} {c : ι → ZMod Nc}
    (hc : c ∈ Xc) {μ : ι} (hμ : c + Pi.single μ 1 ∉ Xc) {ν₁ ν₂ : ι} (h12 : ν₁ < ν₂)
    (h1 : ν₁ ≠ μ) (h2 : ν₂ ≠ μ) :
    ∃ q : LatticePlaquette (ι → ZMod n) ι,
      ∀ x ∈ [q.site, q.site + Pi.single q.dir1 1, q.site + Pi.single q.dir2 1,
        q.site + Pi.single q.dir1 1 + Pi.single q.dir2 1],
        x ∈ cubeSites s Nc Xc ∧ x + Pi.single μ 1 ∉ cubeSites s Nc Xc := by
  have hs0 : 0 < s := by omega
  have key (r : ι → ℕ) (hrμ : r μ = s - 1) (hr1 : ∀ ν, ν ≠ μ → r ν ≤ 1) :
      (fun ν ↦ ((s * (c ν).val + r ν : ℕ) : ZMod n)) ∈ cubeSites s Nc Xc ∧
        (fun ν ↦ ((s * (c ν).val + r ν : ℕ) : ZMod n)) + Pi.single μ 1 ∉
          cubeSites s Nc Xc := by
    have hr (ν : ι) : r ν < s := by
      by_cases h : ν = μ
      · rw [h, hrμ]
        omega
      · have := hr1 ν h
        omega
    refine ⟨?_, ?_⟩
    · change cubeIndex s Nc _ ∈ Xc
      rw [cubeIndex_offset hn hs0 c hr]
      exact hc
    · change cubeIndex s Nc _ ∉ Xc
      rw [cubeIndex_offset_add_single hn hs0 c hr (μ := μ) (by omega)]
      exact hμ
  have hadd (r : ι → ℕ) (ν : ι) :
      (fun ν' ↦ ((s * (c ν').val + r ν' : ℕ) : ZMod n)) + Pi.single ν 1 =
        fun ν' ↦ ((s * (c ν').val + (r + Pi.single ν 1 : ι → ℕ) ν' : ℕ) : ZMod n) := by
    funext ν'
    by_cases h : ν' = ν
    · rw [h]
      simp [add_assoc]
    · simp [h]
  have hle (i ν : ι) : (Pi.single i 1 : ι → ℕ) ν ≤ 1 := by
    rw [Pi.single_apply]
    split_ifs <;> omega
  have hle2 (ν : ι) : (Pi.single ν₁ 1 : ι → ℕ) ν + (Pi.single ν₂ 1 : ι → ℕ) ν ≤ 1 := by
    by_cases h : ν = ν₁
    · simp [h, Pi.single_eq_of_ne h12.ne]
    · rw [Pi.single_eq_of_ne h, zero_add]
      exact hle ν₂ ν
  have hμ1 : (Pi.single ν₁ 1 : ι → ℕ) μ = 0 := Pi.single_eq_of_ne h1.symm 1
  have hμ2 : (Pi.single ν₂ 1 : ι → ℕ) μ = 0 := Pi.single_eq_of_ne h2.symm 1
  obtain ⟨r₀, hr₀μ, hr₀⟩ : ∃ r₀ : ι → ℕ, r₀ μ = s - 1 ∧ ∀ ν, ν ≠ μ → r₀ ν = 0 :=
    ⟨fun ν ↦ if ν = μ then s - 1 else 0, by simp, fun ν h ↦ by simp [h]⟩
  refine ⟨⟨fun ν ↦ ((s * (c ν).val + r₀ ν : ℕ) : ZMod n), ν₁, ν₂, h12⟩, fun x hx ↦ ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact key r₀ hr₀μ fun ν h ↦ (hr₀ ν h).le.trans zero_le_one
  · have h := key (r₀ + Pi.single ν₁ 1) (by rw [Pi.add_apply, hr₀μ, hμ1, add_zero])
      fun ν h ↦ by
        rw [Pi.add_apply, hr₀ ν h, zero_add]
        exact hle ν₁ ν
    rw [← hadd r₀ ν₁] at h
    exact h
  · have h := key (r₀ + Pi.single ν₂ 1) (by rw [Pi.add_apply, hr₀μ, hμ2, add_zero])
      fun ν h ↦ by
        rw [Pi.add_apply, hr₀ ν h, zero_add]
        exact hle ν₂ ν
    rw [← hadd r₀ ν₂] at h
    exact h
  · have h := key (r₀ + Pi.single ν₁ 1 + Pi.single ν₂ 1)
      (by rw [Pi.add_apply, Pi.add_apply, hr₀μ, hμ1, hμ2, add_zero, add_zero])
      fun ν h ↦ by
        rw [Pi.add_apply, Pi.add_apply, hr₀ ν h, zero_add]
        exact hle2 ν
    rw [← hadd (r₀ + Pi.single ν₁ 1) ν₂, ← hadd r₀ ν₁] at h
    exact h

/-- **The single cube `0` is a proper nonempty cube union** once the torus `(ℤ/(s N_c))^ι` holds at
least two cubes per direction: it contains the site `0` and misses `s e_{μ₀}`. -/
theorem cubeSites_singleton_zero_nonempty_and_ne_univ {n s Nc : ℕ}
    (hn : n = s * Nc) (hs : 0 < s) (hNc : 2 ≤ Nc) (μ₀ : ι) :
    (cubeSites (n := n) s Nc ({0} : Set (ι → ZMod Nc))).Nonempty ∧
      cubeSites (n := n) s Nc ({0} : Set (ι → ZMod Nc)) ≠ Set.univ := by
  classical
  refine ⟨⟨0, ?_⟩, (Set.ne_univ_iff_exists_notMem _).2
    ⟨fun ν ↦ (((Pi.single μ₀ s : ι → ℕ) ν : ℕ) : ZMod n), ?_⟩⟩
  · change cubeIndex s Nc 0 ∈ ({0} : Set (ι → ZMod Nc))
    rw [Set.mem_singleton_iff]
    funext ν
    simp [cubeIndex]
  · change cubeIndex s Nc _ ∉ ({0} : Set (ι → ZMod Nc))
    rw [cubeIndex_natCast hn, Set.mem_singleton_iff]
    intro h
    have h0 := congrFun h μ₀
    rw [Pi.single_eq_same, Nat.div_self hs, Nat.cast_one, Pi.zero_apply] at h0
    have : Fact (1 < Nc) := ⟨by omega⟩
    exact one_ne_zero h0

end CubeCollar

namespace LargeField

/-- **The collar plaquette at the domains of the continuation leaf**: on `(ℤ/n)⁴`,
`n = towerSize L N K`, for a union `X = domainSites n M L j Xc` of cubes of side `s = M L^j ≥ 2`
with `s ∣ n`, neither empty nor the whole torus, and every maximal subsequence
`Ω = maximalDomainsUpTo L N K M₁ ϱ X m` of separation `ϱ ≥ 1`, some plaquette has its four
corners in `Ω 0 = X` with layer `0`: a corner `b` on the face of a boundary cube has the
neighbour `b + e_μ` outside `X` at graph distance `1 ≤ ϱ` (`layer_maximalDomainsUpTo_eq_zero`). -/
theorem exists_plaquette_layer_maximalDomainsUpTo_domainSites {L N K M j : ℕ} [NeZero L]
    [NeZero N] (hs : 2 ≤ M * L ^ j) (hdvd : M * L ^ j ∣ towerSize L N K) (M₁ m : ℕ) {ϱ : ℝ}
    (hϱ : 1 ≤ ϱ) {Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L N K) M L j))}
    (hX : (domainSites (towerSize L N K) M L j Xc).Nonempty)
    (hXu : domainSites (towerSize L N K) M L j Xc ≠ Set.univ) :
    ∃ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      ∀ x ∈ [q.site, q.site + Pi.single q.dir1 1, q.site + Pi.single q.dir2 1,
        q.site + Pi.single q.dir1 1 + Pi.single q.dir2 1],
        x ∈ maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m 0 ∧
          Multiscale.layer K
            (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m) x = 0 := by
  have hn : towerSize L N K = M * L ^ j * cubeCount (towerSize L N K) M L j :=
    (Nat.mul_div_cancel' hdvd).symm
  have : NeZero (cubeCount (towerSize L N K) M L j) := ⟨fun h ↦ by
    rw [h, mul_zero] at hn
    exact (towerSize_pos K).ne' hn⟩
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem _).1 hXu
  have hx' : cubeIndex (M * L ^ j) (cubeCount (towerSize L N K) M L j) x ∈
      (Xc : Set (Fin 4 → ZMod (cubeCount (towerSize L N K) M L j))) := hx
  have hy' : cubeIndex (M * L ^ j) (cubeCount (towerSize L N K) M L j) y ∉
      (Xc : Set (Fin 4 → ZMod (cubeCount (towerSize L N K) M L j))) := hy
  obtain ⟨c, hc, μ, hμ⟩ := exists_mem_add_single_notMem hx' hy'
  have hdim : ∀ μ : Fin 4, ∃ ν₁ ν₂ : Fin 4, ν₁ < ν₂ ∧ ν₁ ≠ μ ∧ ν₂ ≠ μ := by decide
  obtain ⟨ν₁, ν₂, h12, h1, h2⟩ := hdim μ
  obtain ⟨q, hq⟩ := exists_plaquette_mem_cubeSites_add_single_notMem hn hs hc hμ h12 h1 h2
  refine ⟨q, fun z hz ↦ ?_⟩
  obtain ⟨hzX, hzout⟩ := hq z hz
  have hϱ0 : (0 : ℝ) ≤ ϱ := zero_le_one.trans hϱ
  refine ⟨?_, layer_maximalDomainsUpTo_eq_zero hϱ0 m hzout ?_⟩
  · rw [← Finset.mem_coe, coe_maximalDomainsUpTo_zero]
    exact hzX
  · have hadj : (SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
        (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).Adj (z + Pi.single μ 1) z :=
      (SimpleGraph.addCayley_adj' _ _ _).2 ⟨fun h ↦ hzout (by rw [h]; exact hzX),
        Pi.single μ 1, ⟨μ, rfl⟩, Or.inr rfl⟩
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj, Nat.cast_one]
    exact hϱ

end LargeField

/-- **The single cube `0` at the leaf's domains**: on the torus `(ℤ/2L^p)⁴` with cubes of side
`L^{m'} L^j`, `m' + j ≤ p`, the union of the cube `0` is neither empty nor the whole torus (there
are `2 L^{p - m' - j} ≥ 2` cubes per direction). -/
theorem domainSites_singleton_zero_nonempty_and_ne_univ {L p m' j : ℕ} [NeZero L]
    (h : m' + j ≤ p) :
    (domainSites (towerSize L 2 p) (L ^ m') L j
        ({0} : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ m') L j)))).Nonempty ∧
      domainSites (towerSize L 2 p) (L ^ m') L j
        ({0} : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ m') L j))) ≠
          Set.univ := by
  have hL : 0 < L := NeZero.pos L
  have hs : 0 < L ^ m' * L ^ j := Nat.mul_pos (pow_pos hL _) (pow_pos hL _)
  have hdvd : L ^ m' * L ^ j ∣ towerSize L 2 p := by
    rw [towerSize_eq, ← pow_add]
    exact (pow_dvd_pow L h).mul_right 2
  have hn : towerSize L 2 p = L ^ m' * L ^ j * cubeCount (towerSize L 2 p) (L ^ m') L j :=
    (Nat.mul_div_cancel' hdvd).symm
  have hNc : 2 ≤ cubeCount (towerSize L 2 p) (L ^ m') L j := by
    refine (Nat.le_div_iff_mul_le hs).2 ?_
    rw [towerSize_eq, ← pow_add, mul_comm]
    exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right hL h)
  have h0 := cubeSites_singleton_zero_nonempty_and_ne_univ (ι := Fin 4) hn hs hNc 0
  simpa [domainSites] using h0

/-- At explicit sizes: `L = 3`, `m' = j = 1`, `p = 2` (the torus `(ℤ/18)⁴`, cubes of side `9`). -/
example : (domainSites (towerSize 3 2 2) (3 ^ 1) 3 1
      ({0} : Finset (Fin 4 → ZMod (cubeCount (towerSize 3 2 2) (3 ^ 1) 3 1)))).Nonempty ∧
    domainSites (towerSize 3 2 2) (3 ^ 1) 3 1
      ({0} : Finset (Fin 4 → ZMod (cubeCount (towerSize 3 2 2) (3 ^ 1) 3 1))) ≠ Set.univ :=
  domainSites_singleton_zero_nonempty_and_ne_univ (L := 3) (p := 2) (m' := 1) (j := 1)
    (by norm_num)

/-! ### The vacuity at the leaf's domains, at the parameters of the order of choice -/

namespace EventuallyChosen

/-- **The flat-background non-existence at the double-contour average (0.4)**: the
axial continuations of the continuation leaf itself (`LargeField.IsAxialContinuation`): at every
fixed level `j`, far enough along the order of choice, on every domain sequence `Ω` with a
plaquette whose four corners lie in `Ω 0` with layer `0`, no axial continuation along
`twistTube … α₁ Ξ` through `U = 1` exists (`not_exists_isAxialContinuationOf_one` at the (0.4)
maps, the `rfl` bridge `isAxialContinuationOf_torusSpecialUnitaryBlockAverageMap`). -/
theorem not_exists_isAxialContinuation_one (j : ℕ) :
    EventuallyChosen fun L 𝔭 _ ↦ ∀ [NeZero L] (N p : ℕ) [NeZero N], 2 ≤ N →
      ∀ (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L 2 p)))
        (Ξ : Set (Fin 4 → ZMod (towerSize L 2 p)))
        (q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4)),
        (∀ x ∈ [q.site, q.site + Pi.single q.dir1 1, q.site + Pi.single q.dir2 1,
          q.site + Pi.single q.dir1 1 + Pi.single q.dir2 1],
            x ∈ Ω 0 ∧ Multiscale.layer p Ω x = 0) →
        ¬ ∃ F, LargeField.IsAxialContinuation (n := Fin N) 𝔭.ε₀ (levelSpacing L j) Ω 1
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁ Ξ) F :=
  (not_exists_isAxialContinuationOf_one j).mono fun L 𝔭 _ h ↦ by
    intro _ N p _ hN Ω Ξ q hq
    exact h N p hN Ω Ξ (fun k (U : LevelField (Fin 4) (Fin N) L 2 (k + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L 2 k) U) q hq

/-- **No axial continuation at the domains of the continuation leaf, near flat backgrounds**: at
every fixed level `j`, far enough along the order of choice, for every `N ≥ 2`, every torus
`(ℤ/2L^p)⁴`, every union `X = domainSites (towerSize L 2 p) (L^{m'}) L j Xc` of cubes that is
neither empty nor the whole torus, every `SU(N)` field `U` whose plaquettes on `X` are within
`sin (L^{-j} α₁ / 2) - ε₀` of `1` (e.g. `U = 1`:
`not_exists_isAxialContinuationOf_domainSites_one`), every depth `m` and every family `A` of
one-step maps, there is NO axial continuation along
`twistTube … α₁ X` on `maximalDomainsUpTo L 2 p (L^{m'₁}) (L^{r'₁}) X m` at spacing `L^{-j}`
(the collar plaquette `exists_plaquette_layer_maximalDomainsUpTo_domainSites` and
`not_exists_isAxialContinuationOf_twistTube`). -/
theorem not_exists_isAxialContinuationOf_domainSites (j : ℕ) :
    EventuallyChosen fun L 𝔭 _ ↦ ∀ [NeZero L] (N p : ℕ) [NeZero N], 2 ≤ N →
      ∀ Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)),
        (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc).Nonempty →
        domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc ≠ Set.univ →
        ∀ U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
            unitary (Matrix (Fin N) (Fin N) ℂ),
          (∀ l, U l ∈ specialUnitarySubgroup (Fin N)) →
          (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
            q.IsOn (Pi.single · 1) (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) →
            ‖((plaquetteHolonomy (Pi.single · 1) U q : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
            Real.sin (levelSpacing L j * (𝔭.α₁ / 2)) - 𝔭.ε₀) →
          ∀ (m : ℕ) (A : (k : ℕ) → LevelField (Fin 4) (Fin N) L 2 (k + 1) →
              LevelField (Fin 4) (Fin N) L 2 k),
            ¬ ∃ F, LargeField.IsAxialContinuationOf 𝔭.ε₀ (levelSpacing L j)
              (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
                (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) m) U
              (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
                (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc)) F A :=
  ((zero_lt_α₁_and_ε₀_lt_sin j).and (basic.and m₁'_add_three_le_m')).mono fun L 𝔭 _ h ↦ by
    obtain ⟨⟨hα₁, -⟩, ⟨hL, -⟩, hm'⟩ := h
    intro _ N p _ hN Xc hX hXu U hU hcurv m A
    have hL1 : 0 < L := by omega
    have hle : 𝔭.m' + j ≤ p := by
      by_contra hlt'
      have hlt : p < 𝔭.m' + j := not_le.1 hlt'
      have hbig : towerSize L 2 p ≤ L ^ 𝔭.m' * L ^ j := by
        rw [towerSize_eq, ← pow_add]
        calc L ^ p * 2 ≤ L ^ p * L := Nat.mul_le_mul_left _ (by omega)
          _ = L ^ (p + 1) := (pow_succ L p).symm
          _ ≤ L ^ (𝔭.m' + j) := Nat.pow_le_pow_right hL1 hlt
      have hconst (z : Fin 4 → ZMod (towerSize L 2 p)) :
          cubeIndex (L ^ 𝔭.m' * L ^ j) (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j) z = 0 := by
        funext ν
        simp only [cubeIndex, Pi.zero_apply]
        rw [Nat.div_eq_of_lt ((ZMod.val_lt (z ν)).trans_le hbig), Nat.cast_zero]
      obtain ⟨x, hx⟩ := hX
      obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem _).1 hXu
      refine hy ?_
      change cubeIndex (L ^ 𝔭.m' * L ^ j) (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j) y ∈
        (Xc : Set (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))
      rw [hconst y, ← hconst x]
      exact hx
    have hdvd : L ^ 𝔭.m' * L ^ j ∣ towerSize L 2 p := by
      rw [towerSize_eq, ← pow_add]
      exact (pow_dvd_pow L hle).mul_right 2
    have hs : 2 ≤ L ^ 𝔭.m' * L ^ j := by
      have h1 : L ≤ L ^ 𝔭.m' := le_self_pow hL1 (by omega)
      have h2 : 1 ≤ L ^ j := Nat.one_le_pow _ _ hL1
      nlinarith
    obtain ⟨q, hq⟩ := LargeField.exists_plaquette_layer_maximalDomainsUpTo_domainSites hs hdvd
      (L ^ 𝔭.m₁') m (one_le_pow₀ (by exact_mod_cast hL1 : (1 : ℝ) ≤ L)) hX hXu
    obtain ⟨X₀, hX₀, hX₀n, hX₀s⟩ := LargeField.exists_mem_realForm_norm_exp_sub_one
      (n := Fin N) (i₀ := ⟨0, by omega⟩) (i₁ := ⟨1, by omega⟩) (by simp) (𝔭.α₁ / 2)
      (levelSpacing L j)
    refine LargeField.not_exists_isAxialContinuationOf_twistTube hU _ A
      (one_lt_towerSize_two L p) q hq hX₀ ?_ ?_
    · rw [abs_of_pos (show (0 : ℝ) < 𝔭.α₁ / 2 by linarith)] at hX₀n
      linarith
    · have hon : q.IsOn (Pi.single · 1) (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) := by
        have hc (x : Fin 4 → ZMod (towerSize L 2 p))
            (hx : x ∈ [q.site, q.site + Pi.single q.dir1 1, q.site + Pi.single q.dir2 1,
              q.site + Pi.single q.dir1 1 + Pi.single q.dir2 1]) :
            x ∈ domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc := by
          have h0 := (hq x hx).1
          rw [← Finset.mem_coe, LargeField.coe_maximalDomainsUpTo_zero] at h0
          exact h0
        exact ⟨Or.inl (hc _ (by simp)), Or.inl (hc _ (by simp)), Or.inl (hc _ (by simp)),
          Or.inl (hc _ (by simp))⟩
      have hq' := hcurv q hon
      linarith [le_abs_self (Real.sin (levelSpacing L j * (𝔭.α₁ / 2)))]

/-- **No axial continuation at the domains of the continuation leaf at the flat background**
`U = 1`: `not_exists_isAxialContinuationOf_domainSites` at `U = 1` (`ε₀ < sin (L^{-j} α₁ / 2)`
far enough along the order, `zero_lt_α₁_and_ε₀_lt_sin`). -/
theorem not_exists_isAxialContinuationOf_domainSites_one (j : ℕ) :
    EventuallyChosen fun L 𝔭 _ ↦ ∀ [NeZero L] (N p : ℕ) [NeZero N], 2 ≤ N →
      ∀ Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)),
        (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc).Nonempty →
        domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc ≠ Set.univ →
        ∀ (m : ℕ) (A : (k : ℕ) → LevelField (Fin 4) (Fin N) L 2 (k + 1) →
            LevelField (Fin 4) (Fin N) L 2 k),
          ¬ ∃ F, LargeField.IsAxialContinuationOf 𝔭.ε₀ (levelSpacing L j)
            (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
              (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) m) 1
            (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
              (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc)) F A :=
  ((zero_lt_α₁_and_ε₀_lt_sin j).and (not_exists_isAxialContinuationOf_domainSites j)).mono
    fun L 𝔭 _ h ↦ by
      intro _ N p _ hN Xc hX hXu m A
      refine h.2 N p hN Xc hX hXu 1 (fun _ ↦ one_mem _) (fun q _ ↦ ?_) m A
      have h1 : plaquetteHolonomy (Pi.single · 1)
          (1 : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
            unitary (Matrix (Fin N) (Fin N) ℂ)) q = 1 := by
        simp [plaquetteHolonomy, squareHolonomy]
      rw [h1, OneMemClass.coe_one, sub_self, norm_zero]
      linarith [h.1.2]

/-- **The vacuity at an explicit domain**: far enough along the order of choice, on every torus
`(ℤ/2L^p)⁴` with `m' + j ≤ p`, at the union of the single cube `0` (neither empty nor the whole
torus, `domainSites_singleton_zero_nonempty_and_ne_univ`) and at `U = 1`, no axial continuation
exists (`not_exists_isAxialContinuationOf_domainSites_one`): the hypotheses of the vacuity
theorems are met at every admitted choice. -/
theorem not_exists_isAxialContinuationOf_domainSites_singleton_zero (j : ℕ) :
    EventuallyChosen fun L 𝔭 _ ↦ ∀ [NeZero L] (N : ℕ) [NeZero N], 2 ≤ N → ∀ p, 𝔭.m' + j ≤ p →
      ∀ (m : ℕ) (A : (k : ℕ) → LevelField (Fin 4) (Fin N) L 2 (k + 1) →
          LevelField (Fin 4) (Fin N) L 2 k),
        ¬ ∃ F, LargeField.IsAxialContinuationOf 𝔭.ε₀ (levelSpacing L j)
          (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j
              ({0} : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))) m) 1
          (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
            (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j
              ({0} : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j))))) F A :=
  (not_exists_isAxialContinuationOf_domainSites_one j).mono fun L 𝔭 _ h ↦ by
    intro _ N _ hN p hp m A
    exact h N p hN _ (domainSites_singleton_zero_nonempty_and_ne_univ hp).1
      (domainSites_singleton_zero_nonempty_and_ne_univ hp).2 m A

/-- **The same at the double-contour average (0.4)**: the axial continuations of the continuation
leaf itself (`LargeField.IsAxialContinuation`, the `rfl` bridge
`isAxialContinuationOf_torusSpecialUnitaryBlockAverageMap`). -/
theorem not_exists_isAxialContinuation_domainSites (j : ℕ) :
    EventuallyChosen fun L 𝔭 _ ↦ ∀ [NeZero L] (N p : ℕ) [NeZero N], 2 ≤ N →
      ∀ Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)),
        (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc).Nonempty →
        domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc ≠ Set.univ →
        ∀ U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
            unitary (Matrix (Fin N) (Fin N) ℂ),
          (∀ l, U l ∈ specialUnitarySubgroup (Fin N)) →
          (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
            q.IsOn (Pi.single · 1) (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) →
            ‖((plaquetteHolonomy (Pi.single · 1) U q : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
            Real.sin (levelSpacing L j * (𝔭.α₁ / 2)) - 𝔭.ε₀) →
          ∀ m : ℕ, ¬ ∃ F, LargeField.IsAxialContinuation 𝔭.ε₀ (levelSpacing L j)
            (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
              (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) m) U
            (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
              (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc)) F :=
  (not_exists_isAxialContinuationOf_domainSites j).mono fun L 𝔭 _ h ↦ by
    intro _ N p _ hN Xc hX hXu U hU hcurv m
    exact h N p hN Xc hX hXu U hU hcurv m fun k (V : LevelField (Fin 4) (Fin N) L 2 (k + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L 2 k) V

/-- **The clause of the continuation leaf holds at its own domains near flat backgrounds, by
vacuity**: at every fixed level `j`, far enough along the order of choice, at every torus, every
union `X` of cubes that is neither empty nor the whole torus, every `SU(N)` background within
`sin (L^{-j} α₁ / 2) - ε₀` of flat and every twist `A′`, the clause
`∀ m, 1 ≤ m → m ≤ j → ∀ F, IsAxialContinuation … → TowerBounds …` of lgt
`towerBounds_of_isRegularDecomposition_of_isAxialContinuation`, verbatim, holds (no `F` exists:
`not_exists_isAxialContinuation_domainSites`; the regular decomposition is not used). -/
theorem towerBounds_of_isAxialContinuation_domainSites (j : ℕ) :
    EventuallyChosen fun L 𝔭 _ ↦ ∀ [NeZero L] (N p : ℕ) [NeZero N], 2 ≤ N →
      ∀ Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)),
        (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc).Nonempty →
        domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc ≠ Set.univ →
        ∀ (U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
            unitary (Matrix (Fin N) (Fin N) ℂ))
          (A' : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ),
          (∀ l, U l ∈ specialUnitarySubgroup (Fin N)) →
          (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
            q.IsOn (Pi.single · 1) (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) →
            ‖((plaquetteHolonomy (Pi.single · 1) U q : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
            Real.sin (levelSpacing L j * (𝔭.α₁ / 2)) - 𝔭.ε₀) →
          ∀ m, 1 ≤ m → m ≤ j → ∀ F, LargeField.IsAxialContinuation 𝔭.ε₀ (levelSpacing L j)
            (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
              (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) m) U
            (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
              (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc)) F →
          TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) (levelSpacing L m)
            (𝔭.α₀ * levelSpacing L j ^ 2) (𝔭.α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
            (cubeSites (L ^ 𝔭.m' * L ^ j) (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)
              (cubeInterior 2
                (Xc : Set (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))))
            (F (twistParam (Pi.single · 1) (tracelessSubmodule (Fin N))
              (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) A')) :=
  (not_exists_isAxialContinuation_domainSites j).mono fun L 𝔭 _ h ↦ by
    intro _ N p _ hN Xc hX hXu U A' hU hcurv m _ _ F hF
    exact absurd ⟨F, hF⟩ (h N p hN Xc hX hXu U hU hcurv m)

/-- **The same for the twin of the continuation leaf**, at every family `A` of one-step maps (the
clause of lgt `TowerBoundsOfIsAxialContinuationOfStatementAt` at `A = T L 𝔭`, verbatim). -/
theorem towerBounds_of_isAxialContinuationOf_domainSites (j : ℕ) :
    EventuallyChosen fun L 𝔭 _ ↦ ∀ [NeZero L] (N p : ℕ) [NeZero N], 2 ≤ N →
      ∀ Xc : Finset (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)),
        (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc).Nonempty →
        domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc ≠ Set.univ →
        ∀ (U : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) →
            unitary (Matrix (Fin N) (Fin N) ℂ))
          (A' : LatticeLink (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4) → Matrix (Fin N) (Fin N) ℂ)
          (A : (k : ℕ) → LevelField (Fin 4) (Fin N) L 2 (k + 1) →
            LevelField (Fin 4) (Fin N) L 2 k),
          (∀ l, U l ∈ specialUnitarySubgroup (Fin N)) →
          (∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L 2 p)) (Fin 4),
            q.IsOn (Pi.single · 1) (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) →
            ‖((plaquetteHolonomy (Pi.single · 1) U q : unitary (Matrix (Fin N) (Fin N) ℂ)) :
              Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
            Real.sin (levelSpacing L j * (𝔭.α₁ / 2)) - 𝔭.ε₀) →
          ∀ m, 1 ≤ m → m ≤ j → ∀ F, LargeField.IsAxialContinuationOf 𝔭.ε₀ (levelSpacing L j)
            (LargeField.maximalDomainsUpTo L 2 p (L ^ 𝔭.m₁') ((L : ℝ) ^ 𝔭.r₁')
              (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) m) U
            (twistTube (Pi.single · 1) (tracelessSubmodule (Fin N)) 𝔭.α₁
              (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc)) F A →
          TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) (levelSpacing L m)
            (𝔭.α₀ * levelSpacing L j ^ 2) (𝔭.α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
            (cubeSites (L ^ 𝔭.m' * L ^ j) (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)
              (cubeInterior 2
                (Xc : Set (Fin 4 → ZMod (cubeCount (towerSize L 2 p) (L ^ 𝔭.m') L j)))))
            (F (twistParam (Pi.single · 1) (tracelessSubmodule (Fin N))
              (domainSites (towerSize L 2 p) (L ^ 𝔭.m') L j Xc) A')) :=
  (not_exists_isAxialContinuationOf_domainSites j).mono fun L 𝔭 _ h ↦ by
    intro _ N p _ hN Xc hX hXu U A' A hU hcurv m _ _ F hF
    exact absurd ⟨F, hF⟩ (h N p hN Xc hX hXu U hU hcurv m A)

end EventuallyChosen

end LatticeGauge
