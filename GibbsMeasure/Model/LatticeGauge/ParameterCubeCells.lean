/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSymmetry
public import GibbsMeasure.Model.LatticeGauge.ParameterCubeLink
public import GibbsMeasure.Model.LatticeGauge.RegularClass

/-!
# The cubes met by a parameter cube

MBM1 §5 and NLM1 §5.1: the photon parameter cubes `π_a` (closed cubes of half-side `a = j M`
about the centres `a ℤ³`) live on the unit lattice, while the polymers are sets of partition
`M`-cubes. On the torus `(ℤ/ℓ)^ι`, `ℓ = M n`, with the `M`-cubes indexed by `(ℤ/n)^ι`
(`cubeIndex M n`) and the parameter cubes by `(ℤ/K)^ι` (for the parameter cubes of MBM1,
`n = j K`), centred at the cube centres `j M c + ⌊j M/2⌋` (`InParamCube`). For odd `j` this centre
is the centre of the `M`-cube `j c + ⌊j/2⌋` (`mul_div_two_of_odd_left`; MBM1 takes `L` odd
and `j ∈ {1, L}`):

* `LatticeGauge.image_cubeIndex_filter_inParamCube`: the `M`-cubes met by the parameter cube of
  half-side `j M` of `c` are exactly the cubes of the parameter cube of half-side `j` of `c` on
  the torus of cubes;
* `LatticeGauge.inParamCube_cubeIndex`, `LatticeGauge.inter_nonempty_of_paramLinkGraph_adj`: a
  site of a parameter cube lies in one of these `M`-cubes, so linked parameter cubes (sharing a
  site) meet a common `M`-cube;
* `LatticeGauge.card_filter_inParamCube_le`: a parameter cube of half-side `s` has at most
  `(2 s + 1)^d` sites; so a cube of `π_{LM}` meets at most `(2 L + 1)^3` `M`-cubes and a cube of
  `π_M` at most `27` (the constant `N_c` of NLM1 Lemma 5.2);
* `LatticeGauge.inParamCube_cubeCorner_add`, `LatticeGauge.cubeCorner_injective`,
  `LatticeGauge.cubeCorner_add_injective`: the centre lies in its cube, and distinct cubes have
  distinct corners and distinct centres;
* `LatticeGauge.preconnected_induce_filter_inParamCube`: a parameter cube is connected for the
  face graph (via the rectilinear path from its centre);
* `LatticeGauge.inParamCube_blockSymm_smul_iff`: the block symmetries `blockSymm s r a` (MBM1's
  coordinate sign changes and translations by `s ℤ^d`, in the carrier's grid) map the parameter
  cube of `c` onto that of `r c + a`, for every side `s`; hence they permute the cubes met by a
  set (`paramCubesMeeting_image_blockSymm_smul`);
* `LatticeGauge.image_smul_rectilinearPath`, `LatticeGauge.image_smul_rectilinearPath_valMinAbs`:
  the symmetries without a permutation of the axes (sign changes and translations) map the
  ordered rectilinear paths onto the ordered rectilinear paths, and on an odd torus the shortest
  path from `p` to `p'` onto that from `g p` to `g p'` (`ZMod.valMinAbs_neg_of_odd`, MBM1.tex:
  1116–1117 and 1322). MBM1 claims nothing for permutations of the axes, which reorder the path.

## References

* MBM1 (*Maxwell block analysis*), §5, the parameter cubes `π_M`, `π_{LM}` (centres `a ℤ³`,
  MBM1.tex:1107–1108) and the covariance of the weakened kernels (MBM1.tex:1322–1331).
* NLM1 (*The nonlinear renormalization step*), §5.1, `P₀(X)`, `Y'(X, P)` and Lemma 5.2.
-/

@[expose] public section

open Finset Function

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] {n K : ℕ}

/-- **A parameter cube has at most `(2 s + 1)^d` sites.** -/
theorem card_filter_inParamCube_le [DecidableEq ι] [NeZero n] (s : ℕ) (c : ι → ZMod K) :
    #({x | InParamCube (n := n) s c x} : Finset (ι → ZMod n)) ≤
      (2 * s + 1) ^ Fintype.card ι := by
  set p : ι → ZMod n := fun μ ↦ cubeCorner s n (c μ) + ((s / 2 : ℕ) : ZMod n)
  set t : ι → Finset (ZMod n) := fun μ ↦
    (Icc (-(s : ℤ)) s).image fun z : ℤ ↦ p μ + (z : ZMod n)
  have hsub : ({x | InParamCube (n := n) s c x} : Finset (ι → ZMod n)) ⊆
      Fintype.piFinset t := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro μ
    have h := (mem_filter.1 hx).2 μ
    rw [circleDist] at h
    have habs := Int.natCast_natAbs (x μ - p μ).valMinAbs
    refine mem_image.2 ⟨(x μ - p μ).valMinAbs, mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
    · have : |(x μ - p μ).valMinAbs| ≤ s := by rw [← habs]; exact_mod_cast h
      linarith [neg_abs_le (x μ - p μ).valMinAbs]
    · have : |(x μ - p μ).valMinAbs| ≤ s := by rw [← habs]; exact_mod_cast h
      linarith [le_abs_self (x μ - p μ).valMinAbs]
    · rw [ZMod.coe_valMinAbs]
      ring
  have ht : ∀ μ, #(t μ) ≤ 2 * s + 1 := fun μ ↦ by
    refine card_image_le.trans ?_
    rw [Int.card_Icc]
    omega
  calc #({x | InParamCube (n := n) s c x} : Finset (ι → ZMod n))
      ≤ #(Fintype.piFinset t) := card_le_card hsub
    _ = ∏ μ, #(t μ) := Fintype.card_piFinset t
    _ ≤ ∏ _μ : ι, (2 * s + 1) := prod_le_prod fun μ _ ↦ ht μ
    _ = (2 * s + 1) ^ Fintype.card ι := by rw [prod_const, card_univ]

omit [Fintype ι] in
/-- **The centre lies in its parameter cube.** -/
theorem inParamCube_cubeCorner_add (s : ℕ) (c : ι → ZMod K) :
    InParamCube (n := n) s c fun μ ↦ cubeCorner s n (c μ) + ((s / 2 : ℕ) : ZMod n) := fun μ ↦ by
  simp [circleDist]

omit [Fintype ι] in
/-- **Distinct corners are distinct sites**: `c ↦ s c` is injective from `(ℤ/K)^ι` to
`(ℤ/(s K))^ι`. -/
theorem cubeCorner_injective [NeZero K] {s : ℕ} (hn : s * K = n) (hs : 0 < s) :
    Injective fun (c : ι → ZMod K) μ ↦ cubeCorner s n (c μ) := by
  intro c c' h
  funext μ
  have hμ := congrFun h μ
  simp only [cubeCorner] at hμ
  have hlt : ∀ a : ZMod K, s * a.val < n := fun a ↦ by
    rw [← hn]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) hs
  have hv := congrArg ZMod.val hμ
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt _),
    Nat.mod_eq_of_lt (hlt _)] at hv
  exact ZMod.val_injective K (Nat.eq_of_mul_eq_mul_left hs hv)

omit [Fintype ι] in
/-- **Distinct cubes have distinct centres**: `c ↦ s c + ⌊s/2⌋` is injective from `(ℤ/K)^ι` to
`(ℤ/(s K))^ι`. -/
theorem cubeCorner_add_injective [NeZero K] {s : ℕ} (hn : s * K = n) (hs : 0 < s) :
    Injective fun (c : ι → ZMod K) μ ↦ cubeCorner s n (c μ) + ((s / 2 : ℕ) : ZMod n) :=
  fun _ _ h ↦ cubeCorner_injective hn hs (funext fun μ ↦ add_right_cancel (congrFun h μ))

section Connected

variable [LinearOrder ι] [NeZero n]

/-- The sites of the rectilinear path from `p` with offsets of size at most `s` are within `s` of
`p` in every direction. -/
theorem circleDist_sub_le_of_mem_rectilinearPath {p y : ι → ZMod n} {w : ι → ℤ} {s : ℕ}
    (hw : ∀ ν, |w ν| ≤ s) (hy : y ∈ rectilinearPath p w) (ν : ι) :
    circleDist (y ν - p ν) ≤ s := by
  obtain ⟨μ, -, hyμ⟩ := mem_biUnion.1 hy
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hyμ
  rw [mem_Icc] at hj
  have hjs : |j| ≤ s := by
    have := hw μ
    rw [abs_le] at this ⊢
    constructor
    · exact (le_min (by linarith) this.1).trans hj.1
    · exact hj.2.trans (max_le (by linarith) this.2)
  set t : ℤ := (if ν < μ then w ν else 0) + (if ν = μ then j else 0)
  have hts : |t| ≤ s := by
    simp only [t]
    split_ifs with h1 h2 h2
    · exact absurd h2 (ne_of_lt h1)
    · simpa using hw ν
    · simpa using hjs
    · simp
  have hcast : ((t : ℤ) : ZMod n) =
      (pathCorner p w μ + Pi.single μ (j : ZMod n) : ι → ZMod n) ν - p ν := by
    simp only [t, pathCorner, Pi.add_apply, Pi.single_apply]
    split_ifs <;> push_cast <;> ring
  have h := natAbs_valMinAbs_le_of_intCast_eq hcast
  rw [circleDist]
  have : ((t.natAbs : ℕ) : ℤ) ≤ s := by rw [Int.natCast_natAbs]; exact hts
  omega

/-- **A parameter cube is connected for the face graph of the sites**: every site is joined to
the centre by the rectilinear path, which stays in the cube. -/
theorem preconnected_induce_filter_inParamCube (s : ℕ) (c : ι → ZMod K) :
    ((SimpleGraph.cubeWallGraph ι (ZMod n)).induce
      (({x | InParamCube s c x} : Finset (ι → ZMod n)) : Set (ι → ZMod n))).Preconnected := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro u v
    rw [Subsingleton.elim u v]
  set p : ι → ZMod n := fun μ ↦ cubeCorner s n (c μ) + ((s / 2 : ℕ) : ZMod n)
  set S : Set (ι → ZMod n) :=
    (({x | InParamCube s c x} : Finset (ι → ZMod n)) : Set (ι → ZMod n))
  have hS : ∀ x, x ∈ S ↔ InParamCube s c x := fun x ↦ by simp [S]
  have hp : p ∈ S := (hS p).2 (inParamCube_cubeCorner_add s c)
  have hall : ∀ x (hx : x ∈ S),
      ((SimpleGraph.cubeWallGraph ι (ZMod n)).induce S).Reachable ⟨p, hp⟩ ⟨x, hx⟩ := by
    intro x hx
    set w : ι → ℤ := fun ν ↦ (x ν - p ν).valMinAbs
    have hxS : InParamCube s c x := (hS x).1 hx
    have hw : ∀ ν, |w ν| ≤ s := fun ν ↦ by
      have h := hxS ν
      rw [circleDist] at h
      rw [← Int.natCast_natAbs]
      exact_mod_cast h
    have hsub : (rectilinearPath p w : Set (ι → ZMod n)) ⊆ S := by
      intro y hy
      exact (hS y).2 fun ν ↦ circleDist_sub_le_of_mem_rectilinearPath hw (mem_coe.1 hy) ν
    have hpP : p ∈ (rectilinearPath p w : Set (ι → ZMod n)) := mem_rectilinearPath_self p w
    have hxP : x ∈ (rectilinearPath p w : Set (ι → ZMod n)) := by
      have h := add_mem_rectilinearPath p w
      have e : p + (fun ν ↦ (w ν : ZMod n)) = x := by
        funext ν
        simp [w, ZMod.coe_valMinAbs]
      rw [e] at h
      exact h
    exact ((preconnected_induce_rectilinearPath p w) ⟨p, hpP⟩ ⟨x, hxP⟩).map
      (SimpleGraph.induceHomOfLE _ hsub).toHom
  exact fun u v ↦ (hall u.1 u.2).symm.trans (hall v.1 v.2)

end Connected

section Cells

variable {ℓ M j : ℕ}

omit [Fintype ι] in
/-- For odd `j`, the centre `⌊j M / 2⌋` of `[0, j M)` is the centre `M ⌊j/2⌋ + ⌊M/2⌋` of the
middle `M`-cube. -/
theorem mul_div_two_of_odd_left {j : ℕ} (M : ℕ) (hj : Odd j) :
    j * M / 2 = M * (j / 2) + M / 2 := by
  obtain ⟨q, rfl⟩ := hj
  have e : (2 * q + 1) * M = M + 2 * (M * q) := by ring
  rw [e, Nat.add_mul_div_left _ _ two_pos, show (2 * q + 1) / 2 = q by omega]
  ring

omit [Fintype ι] in
/-- **A site of a parameter cube lies in one of its `M`-cubes**: on `(ℤ/ℓ)^ι`, `ℓ = M n`, `j`
odd, a site within `j M` of the centre `j M c + ⌊j M/2⌋` lies in an `M`-cube within `j` of the
cube `j c + ⌊j/2⌋`. -/
theorem inParamCube_cubeIndex [NeZero ℓ] [NeZero n] (hℓ : M * n = ℓ) (hM : 0 < M) (hj : Odd j)
    {c : ι → ZMod K} {x : ι → ZMod ℓ} (hx : InParamCube (j * M) c x) :
    InParamCube j c (cubeIndex M n x) := by
  intro μ
  have h := hx μ
  have hrM : M / 2 < M := Nat.div_lt_self hM one_lt_two
  rw [circleDist, mul_div_two_of_odd_left M hj] at h
  change circleDist (cubeIndex M n x μ - (cubeCorner j n (c μ) + ((j / 2 : ℕ) : ZMod n))) ≤ j
  generalize j / 2 = q at h ⊢
  generalize M / 2 = r at h hrM ⊢
  set t : ℤ := (x μ - (cubeCorner (j * M) ℓ (c μ) + ((M * q + r : ℕ) : ZMod ℓ))).valMinAbs
  have hts : |t| ≤ j * M := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  have hcast : ((t : ℤ) : ZMod ℓ) =
      x μ - (cubeCorner (j * M) ℓ (c μ) + ((M * q + r : ℕ) : ZMod ℓ)) := ZMod.coe_valMinAbs _
  -- lift to the integers: `x = j M c + M q + r + t + ℓ m`
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ((x μ).val : ℤ) = j * M * (c μ).val + M * q + r + t + ℓ * m := by
    have h0 : (((x μ).val - j * M * (c μ).val - (M * q + r) - t : ℤ) : ZMod ℓ) = 0 := by
      have hx' : (((x μ).val : ℤ) : ZMod ℓ) = x μ := by simp
      have e : (((x μ).val - j * M * (c μ).val - (M * q + r) - t : ℤ) : ZMod ℓ) =
          (((x μ).val : ℤ) : ZMod ℓ) - (cubeCorner (j * M) ℓ (c μ) +
            ((M * q + r : ℕ) : ZMod ℓ)) - ((t : ℤ) : ZMod ℓ) := by
        rw [cubeCorner]
        push_cast
        ring
      rw [e, hx', hcast]
      ring
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
    exact ⟨m, by linarith⟩
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hdiv : (((x μ).val / M : ℕ) : ℤ) = (r + t) / M + (j * (c μ).val + q + n * m) := by
    rw [Int.natCast_div, hm, ← hℓ, Nat.cast_mul,
      show (j : ℤ) * M * (c μ).val + M * q + r + t + M * n * m =
        (r + t) + (j * (c μ).val + q + n * m) * M by ring,
      Int.add_mul_ediv_right _ _ hM']
  have hcell : (((r + t) / M : ℤ) : ZMod n) =
      cubeIndex M n x μ - (cubeCorner j n (c μ) + (q : ZMod n)) := by
    have e : cubeIndex M n x μ = (((((x μ).val / M : ℕ) : ℤ)) : ZMod n) := by
      rw [Int.cast_natCast]
      rfl
    rw [e, hdiv, cubeCorner]
    push_cast
    rw [ZMod.natCast_self]
    ring
  refine (natAbs_valMinAbs_le_of_intCast_eq hcell).trans ?_
  have hMZ : (0 : ℤ) < M := by exact_mod_cast hM
  have hrM' : (r : ℤ) < M := by exact_mod_cast hrM
  have hr0 : (0 : ℤ) ≤ r := by positivity
  rw [abs_le] at hts
  have h1 : (r + t) / M < j + 1 :=
    Int.ediv_lt_of_lt_mul hMZ (by linarith [show ((j : ℤ) + 1) * M = j * M + M by ring])
  have h2 : -(j : ℤ) ≤ (r + t) / M :=
    Int.le_ediv_of_mul_le hMZ (by linarith [show -(j : ℤ) * M = -(j * M) by ring])
  omega

omit [Fintype ι] in
/-- **Each cube of the parameter cube of half-side `j` contains a site of the parameter cube of
half-side `j M`**: its centre (`j` odd). -/
theorem inParamCube_cubeCorner_add_of_inParamCube [NeZero ℓ] [NeZero n] (hℓ : M * n = ℓ)
    (hj : Odd j) {c : ι → ZMod K} {y : ι → ZMod n} (hy : InParamCube j c y) :
    InParamCube (j * M) c (fun μ ↦ cubeCorner M ℓ (y μ) + ((M / 2 : ℕ) : ZMod ℓ)) := by
  intro μ
  have h := hy μ
  rw [circleDist] at h
  change circleDist (cubeCorner M ℓ (y μ) + ((M / 2 : ℕ) : ZMod ℓ) -
    (cubeCorner (j * M) ℓ (c μ) + ((j * M / 2 : ℕ) : ZMod ℓ))) ≤ j * M
  rw [mul_div_two_of_odd_left M hj]
  generalize j / 2 = q at h ⊢
  generalize M / 2 = r
  set t : ℤ := (y μ - (cubeCorner j n (c μ) + (q : ZMod n))).valMinAbs
  have hts : |t| ≤ j := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  have hcast : ((t : ℤ) : ZMod n) = y μ - (cubeCorner j n (c μ) + (q : ZMod n)) :=
    ZMod.coe_valMinAbs _
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ((y μ).val : ℤ) = j * (c μ).val + q + t + n * m := by
    have h0 : (((y μ).val - j * (c μ).val - q - t : ℤ) : ZMod n) = 0 := by
      have hy' : (((y μ).val : ℤ) : ZMod n) = y μ := by simp
      have e : (((y μ).val - j * (c μ).val - q - t : ℤ) : ZMod n) =
          (((y μ).val : ℤ) : ZMod n) - (cubeCorner j n (c μ) + (q : ZMod n)) -
            ((t : ℤ) : ZMod n) := by
        rw [cubeCorner]
        push_cast
        ring
      rw [e, hy', hcast]
      ring
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
    exact ⟨m, by linarith⟩
  have hcell : ((M * t : ℤ) : ZMod ℓ) = cubeCorner M ℓ (y μ) + (r : ZMod ℓ) -
      (cubeCorner (j * M) ℓ (c μ) + ((M * q + r : ℕ) : ZMod ℓ)) := by
    rw [cubeCorner, cubeCorner]
    have e : ((M * (y μ).val : ℕ) : ZMod ℓ) = (((M : ℤ) * ((y μ).val : ℤ) : ℤ) : ZMod ℓ) := by
      push_cast
      ring
    have h0 : ((M : ZMod (M * n)) * (n : ZMod (M * n))) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_self]
    rw [e, hm, ← hℓ]
    push_cast
    linear_combination (-(m : ZMod (M * n))) * h0
  refine (natAbs_valMinAbs_le_of_intCast_eq hcell).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  have : t.natAbs ≤ j := by
    have := Int.natCast_natAbs t
    omega
  exact Nat.mul_le_mul_right M this

omit [Fintype ι] in
/-- The `M`-cube of the centre `M y + ⌊M/2⌋` of the cube `y` is `y`. -/
theorem cubeIndex_cubeCorner_add [NeZero ℓ] [NeZero n] (hℓ : M * n = ℓ) (hM : 0 < M)
    (y : ι → ZMod n) :
    cubeIndex M n (fun μ ↦ cubeCorner M ℓ (y μ) + ((M / 2 : ℕ) : ZMod ℓ)) = y := by
  funext μ
  simp only [cubeIndex, cubeCorner]
  have hr : M / 2 < M := Nat.div_lt_self hM one_lt_two
  have h1 : M * ((y μ).val + 1) ≤ M * n := Nat.mul_le_mul_left M (ZMod.val_lt (y μ))
  have hlt : M * (y μ).val + M / 2 < ℓ := by
    rw [← hℓ]
    rw [mul_add, mul_one] at h1
    omega
  rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_div hM,
    Nat.div_eq_of_lt hr, add_zero, ZMod.natCast_zmod_val]

/-- **The `M`-cubes met by a parameter cube** (NLM1 §5.1, `Y'(X, P)`): on `(ℤ/ℓ)^ι`, `ℓ = M n`,
`j` odd, the `M`-cubes met by the parameter cube of half-side `j M` about `j M c + ⌊j M/2⌋` are
the cubes within `j` of the cube `j c + ⌊j/2⌋`. -/
theorem image_cubeIndex_filter_inParamCube [DecidableEq ι] [NeZero ℓ] [NeZero n]
    (hℓ : M * n = ℓ) (hM : 0 < M) (hj : Odd j) (c : ι → ZMod K) :
    ({x | InParamCube (j * M) c x} : Finset (ι → ZMod ℓ)).image (cubeIndex M n) =
      ({y | InParamCube j c y} : Finset (ι → ZMod n)) := by
  ext y
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact inParamCube_cubeIndex hℓ hM hj hx
  · intro hy
    exact ⟨_, inParamCube_cubeCorner_add_of_inParamCube hℓ hj hy,
      cubeIndex_cubeCorner_add hℓ hM y⟩

/-- **Linked parameter cubes meet a common `M`-cube**: two parameter cubes of half-side `j M`,
`j` odd, sharing a site of `(ℤ/ℓ)^ι` have a common cube within `j` of their centre cubes. -/
theorem inter_nonempty_of_paramLinkGraph_adj [DecidableEq ι] [NeZero ℓ] [NeZero n]
    (hℓ : M * n = ℓ) (hM : 0 < M) (hj : Odd j) {c c' : ι → ZMod K}
    (h : (paramLinkGraph ι ℓ (j * M) K).Adj c c') :
    (({y | InParamCube j c y} : Finset (ι → ZMod n)) ∩
      ({y | InParamCube j c' y} : Finset (ι → ZMod n))).Nonempty := by
  obtain ⟨-, x, hx, hx'⟩ := h
  exact ⟨cubeIndex M n x, mem_inter.2
    ⟨mem_filter.2 ⟨mem_univ _, inParamCube_cubeIndex hℓ hM hj hx⟩,
      mem_filter.2 ⟨mem_univ _, inParamCube_cubeIndex hℓ hM hj hx'⟩⟩⟩

end Cells

section Symmetry

open AffineSignedPerm

omit [Fintype ι] in
/-- **The block symmetries permute the parameter cubes** (MBM1 §5, MBM1.tex:1322–1325: coordinate
sign changes, and translations by the centre lattice, preserve the parameter cubes): on
`(ℤ/sK)^ι`, `blockSymm s r a : x ↦ r (x - z₀) + z₀ + s a` maps the parameter cube of `c` onto
that of `r c + a`, for every side `s` (`s K = T`; it moves the centre of `c` to that of `r c + a`,
`blockSymm_smul_torusBlockCenter`). -/
theorem inParamCube_blockSymm_smul_iff {s T : ℕ} [NeZero K] (hT : s * K = T) (r : SignedPerm ι)
    (a : ι → ℤ) (c : ι → ZMod K) (x : ι → ZMod T) :
    InParamCube s (blockSymm 1 r a • c) (blockSymm s r a • x) ↔ InParamCube s c x := by
  subst hT
  have hc : ∀ (k : ι → ZMod K) μ,
      cubeCorner s (s * K) (k μ) + ((s / 2 : ℕ) : ZMod (s * K)) = torusBlockCenter s K k μ := by
    intro k μ
    simp only [cubeCorner, torusBlockCenter]
    push_cast
    rfl
  simp only [InParamCube, hc]
  rw [← blockSymm_smul_torusBlockCenter]
  have hd : ∀ μ, circleDist ((blockSymm s r a • x) μ -
      (blockSymm s r a • torusBlockCenter s K c) μ) =
      circleDist (x (r.right⁻¹ μ) - torusBlockCenter s K c (r.right⁻¹ μ)) := fun μ ↦ by
    rw [AffineSignedPerm.smul_apply, AffineSignedPerm.smul_apply, add_sub_add_left_eq_sub,
      SignedPerm.smul_apply, SignedPerm.smul_apply, ← smul_sub, blockSymm_right]
    rcases Int.units_eq_one_or (r.left μ) with h | h
    · rw [h, one_smul]
    · rw [h, Units.neg_smul, one_smul, circleDist_neg]
  simp only [hd]
  exact ⟨fun h μ ↦ by simpa using h (r.right μ), fun h μ ↦ h _⟩

/-- **The block symmetries permute the cubes met by a set** (MBM1 §5, `Cub_a(g S) = g Cub_a(S)`
for the sign changes and the translations of MBM1.tex:1322–1325): on `(ℤ/sK)^ι`, the parameter
cubes met by `blockSymm s r a '' S` are the images under `blockSymm 1 r a` of those met by
`S`. -/
theorem paramCubesMeeting_image_blockSymm_smul {s T : ℕ} [NeZero K] [DecidableEq ι]
    (hT : s * K = T) (r : SignedPerm ι) (a : ι → ℤ) (S : Finset (ι → ZMod T)) :
    paramCubesMeeting s K (S.image (blockSymm s r a • ·)) =
      (paramCubesMeeting s K S).image (blockSymm 1 r a • ·) := by
  ext c
  simp only [mem_paramCubesMeeting, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hc⟩
    refine ⟨(blockSymm 1 r a)⁻¹ • c, ⟨x, hx, ?_⟩, smul_inv_smul _ _⟩
    rw [← inParamCube_blockSymm_smul_iff hT r a, smul_inv_smul]
    exact hc
  · rintro ⟨c', ⟨x, hx, hc'⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (inParamCube_blockSymm_smul_iff hT r a c' x).2 hc'⟩

omit [Fintype ι] in
/-- An affine signed permutation acts on a displacement by its signed permutation:
`g (x + v) = g x + g.right v`. -/
theorem _root_.AffineSignedPerm.smul_add_eq {R : Type*} [Ring R] (g : AffineSignedPerm ι)
    (x v : ι → R) : g • (x + v) = g • x + g.right • v := by
  rw [AffineSignedPerm.smul_def, AffineSignedPerm.smul_def, smul_add, add_assoc]

/-- **`valMinAbs` is odd on a cycle of odd length** (MBM1.tex:1116–1117, "its signed coordinate
offsets are uniquely determined because `ℓ` is odd"): `(-a).valMinAbs = -a.valMinAbs`. On an
even cycle the antipode `n / 2` is its own negative and the identity fails there. -/
theorem _root_.ZMod.valMinAbs_neg_of_odd {m : ℕ} (hm : Odd m) (a : ZMod m) :
    (-a).valMinAbs = -a.valMinAbs :=
  ZMod.valMinAbs_neg_of_ne_half fun h ↦ (Nat.not_even_iff_odd.2 hm) ⟨a.val, by omega⟩

/-- The signed version of `ZMod.valMinAbs_neg_of_odd`: `(u • a).valMinAbs = u a.valMinAbs`. -/
theorem _root_.ZMod.valMinAbs_units_smul_of_odd {m : ℕ} (hm : Odd m) (u : ℤˣ) (a : ZMod m) :
    (u • a).valMinAbs = u * a.valMinAbs := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, ZMod.valMinAbs_neg_of_odd hm, Units.val_neg, Units.val_one,
      neg_one_mul]

/-- **Sign changes map straight segments to straight segments**: for `g` with no permutation of the
axes, `g (y + [0, t] e_μ) = g y + [0, ε_μ t] e_μ`, `ε = g.right.left`. -/
theorem image_smul_straightSegment [DecidableEq ι] (g : AffineSignedPerm ι)
    (hg : g.right.right = 1) (y : ι → ZMod n) (μ : ι) (t : ℤ) :
    (straightSegment y μ t).image (g • ·) =
      straightSegment (g • y) μ ((g.right.left μ : ℤ) * t) := by
  have hs : ∀ j : ℤ, g • (y + Pi.single μ (j : ZMod n)) =
      g • y + Pi.single μ (((g.right.left μ : ℤ) * j : ℤ) : ZMod n) := fun j ↦ by
    rw [AffineSignedPerm.smul_add_eq, SignedPerm.smul_single, hg]
    simp [Units.smul_def]
  ext x
  simp only [straightSegment, mem_image, mem_Icc, exists_exists_and_eq_and, hs]
  rcases Int.units_eq_one_or (g.right.left μ) with h | h
  · simp [h]
  · simp only [h, Units.val_neg, Units.val_one, neg_one_mul]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨-j, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨-j, ⟨by omega, by omega⟩, by rw [neg_neg]⟩

/-- **Sign changes preserve the ordered rectilinear paths** (MBM1.tex:1322: "coordinate sign
changes preserve the ordered shortest paths"): for `g` with no permutation of the axes
(`g.right.right = 1`), `g Pth(p, w) = Pth(g p, ε w)`, `ε = g.right.left`. A permutation of the
axes changes the coordinate order of the path; MBM1 claims no covariance under it. -/
theorem image_smul_rectilinearPath [DecidableEq ι] [LinearOrder ι]
    (g : AffineSignedPerm ι) (hg : g.right.right = 1) (p : ι → ZMod n) (w : ι → ℤ) :
    (rectilinearPath p w).image (g • ·) =
      rectilinearPath (g • p) fun ν ↦ (g.right.left ν : ℤ) * w ν := by
  rw [rectilinearPath, rectilinearPath, biUnion_image]
  refine biUnion_congr rfl fun μ _ ↦ ?_
  rw [image_smul_straightSegment g hg]
  congr 1
  rw [pathCorner, pathCorner, AffineSignedPerm.smul_add_eq]
  congr 1
  ext ν
  rw [SignedPerm.smul_apply, hg]
  simp only [inv_one, Equiv.Perm.coe_one, id_eq]
  split_ifs <;> simp [Units.smul_def]

/-- **The shortest path from `p` to `p'` is covariant under sign changes** on an odd torus
(MBM1.tex:1116–1117 and 1322): `g Pth(p, p') = Pth(g p, g p')`, the offsets being
`valMinAbs (p' - p)`. -/
theorem image_smul_rectilinearPath_valMinAbs (hn : Odd n) [DecidableEq ι] [LinearOrder ι]
    (g : AffineSignedPerm ι) (hg : g.right.right = 1) (p p' : ι → ZMod n) :
    (rectilinearPath p fun ν ↦ (p' ν - p ν).valMinAbs).image (g • ·) =
      rectilinearPath (g • p) fun ν ↦ ((g • p') ν - (g • p) ν).valMinAbs := by
  rw [image_smul_rectilinearPath g hg]
  congr 1
  ext ν
  rw [AffineSignedPerm.smul_apply, AffineSignedPerm.smul_apply, add_sub_add_left_eq_sub,
    SignedPerm.smul_apply, SignedPerm.smul_apply, hg, ← smul_sub]
  simp only [inv_one, Equiv.Perm.coe_one, id_eq]
  rw [ZMod.valMinAbs_units_smul_of_odd hn]

end Symmetry

end LatticeGauge
