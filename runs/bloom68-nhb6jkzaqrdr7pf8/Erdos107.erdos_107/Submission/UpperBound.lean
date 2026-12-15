import Submission.LowerBound
import Submission.WeakNGon

/-!
# Upper Bound Machinery and Base Cases for Erdős Problem 107

This file establishes:
1. Order-sorting of finite point sets with distinct `x`-coordinates into `Fin N → ℝ²` with
   strictly increasing `x`-coordinates (`exists_strictMono_x_of_strictX`).
2. Helper constructors for 2-point, 3-point, and 4-point cap/cup chains.
3. Complete proofs of the base cases `n = 3` (`N = 3`) and `n = 4` (`N = 5`, Esther Klein's
   Happy Ending Theorem).
4. The `sInf` characterization `sInf_cardSet_eq` combining `erdos_107_lower_bound` with the
   upper bound to yield `f n = 2 ^ (n - 2) + 1`.
-/

open EuclideanGeometry

namespace Erdos107

/- ### Part 1: Sorting Points by X-Coordinate -/

/-- Any finite set `pts : Finset ℝ²` of cardinality `N` whose points have pairwise distinct
first coordinates can be enumerated as `p : Fin N → ℝ²` with `p i ∈ pts` and strictly
increasing first coordinates `StrictMono (fun i => p i 0)`. -/
lemma exists_strictMono_x_of_strictX {N : ℕ} (pts : Finset ℝ²) (hcard : pts.card = N)
    (hstrictX : ∀ x ∈ pts, ∀ y ∈ pts, x ≠ y → x 0 ≠ y 0) :
    ∃ p : Fin N → ℝ², (∀ i, p i ∈ pts) ∧ StrictMono (fun i : Fin N => p i 0) := by
  have hinj : Set.InjOn (fun x : ℝ² => x 0) (pts : Set ℝ²) := by
    intro x hx y hy hEq
    by_contra hne
    exact hstrictX x hx y hy hne hEq
  let imgX : Finset ℝ := pts.image (fun x => x 0)
  have himg_card : imgX.card = N := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  let e : Fin N ≃o imgX := imgX.orderIsoOfFin himg_card
  have hmem : ∀ i : Fin N, ∃ x ∈ pts, x 0 = (e i).val := by
    intro i
    exact Finset.mem_image.mp (e i).property
  choose p hp_mem hp_x using hmem
  refine ⟨p, hp_mem, ?_⟩
  intro i j hij
  dsimp only
  rw [hp_x i, hp_x j]
  exact e.strictMono hij

/- ### Part 2: Explicit Small Cap and Cup Chain Constructors -/

lemma isCapChain_two {a b : ℝ²} (hab : a 0 < b 0) :
    IsCapChain ![a, b] := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (lt_irrefl _ hij).elim
    · exact hab
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (lt_irrefl _ hij).elim
  · intro i hi
    omega

lemma isCupChain_two {a b : ℝ²} (hab : a 0 < b 0) :
    IsCupChain ![a, b] := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (lt_irrefl _ hij).elim
    · exact hab
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (lt_irrefl _ hij).elim
  · intro i hi
    omega

lemma isCapChain_three {a b c : ℝ²} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (hcap : IsCap3 a b c) :
    IsCapChain ![a, b, c] := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (lt_irrefl _ hij).elim
    · exact hab
    · exact lt_trans hab hbc
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (lt_irrefl _ hij).elim
    · exact hbc
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (lt_irrefl _ hij).elim
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact hcap

lemma isCupChain_three {a b c : ℝ²} (hab : a 0 < b 0) (hbc : b 0 < c 0)
    (hcup : IsCup3 a b c) :
    IsCupChain ![a, b, c] := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (lt_irrefl _ hij).elim
    · exact hab
    · exact lt_trans hab hbc
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (lt_irrefl _ hij).elim
    · exact hbc
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (lt_irrefl _ hij).elim
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact hcup

lemma isCapChain_four {a b c d : ℝ²} (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (h1 : IsCap3 a b c) (h2 : IsCap3 b c d) :
    IsCapChain ![a, b, c, d] := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (lt_irrefl _ hij).elim
    · exact hab
    · exact lt_trans hab hbc
    · exact lt_trans (lt_trans hab hbc) hcd
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (lt_irrefl _ hij).elim
    · exact hbc
    · exact lt_trans hbc hcd
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (lt_irrefl _ hij).elim
    · exact hcd
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (lt_irrefl _ hij).elim
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h1
    · exact h2

lemma isCupChain_four {a b c d : ℝ²} (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (h1 : IsCup3 a b c) (h2 : IsCup3 b c d) :
    IsCupChain ![a, b, c, d] := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (lt_irrefl _ hij).elim
    · exact hab
    · exact lt_trans hab hbc
    · exact lt_trans (lt_trans hab hbc) hcd
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (lt_irrefl _ hij).elim
    · exact hbc
    · exact lt_trans hbc hcd
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (lt_irrefl _ hij).elim
    · exact hcd
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (not_lt_of_gt hij (by decide)).elim
    · exact (lt_irrefl _ hij).elim
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h1
    · exact h2

/-- Any 3-cap `(a, b, c)` and 3-cup `(a, d, c)` in `pts` sharing endpoints `a, c` gives `HasConvexNGon 4 pts`. -/
lemma hasConvexNGon_four_of_cap3_cup3 {pts : Finset ℝ²} {a b c d : ℝ²}
    (ha : a ∈ pts) (hb : b ∈ pts) (hc : c ∈ pts) (hd : d ∈ pts)
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (had : a 0 < d 0) (hdc : d 0 < c 0)
    (hcap : IsCap3 a b c) (hcup : IsCup3 a d c) :
    HasConvexNGon 4 (pts : Set ℝ²) := by
  apply hasConvexNGon_of_weakNGon (r := 3) (s := 3) (by omega) (by omega) (by omega)
    ![a, b, c] ![a, d, c]
  · intro i; fin_cases i <;> assumption
  · intro j; fin_cases j <;> assumption
  · exact isCapChain_three hab hbc hcap
  · exact isCupChain_three had hdc hcup
  · rfl
  · rfl

/-- Any 4-cap `(a, b, c, d)` in `pts` gives `HasConvexNGon 4 pts`. -/
lemma hasConvexNGon_four_of_cap4 {pts : Finset ℝ²} {a b c d : ℝ²}
    (ha : a ∈ pts) (hb : b ∈ pts) (hc : c ∈ pts) (hd : d ∈ pts)
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (h1 : IsCap3 a b c) (h2 : IsCap3 b c d) :
    HasConvexNGon 4 (pts : Set ℝ²) := by
  apply hasConvexNGon_of_isCapChain (by omega) ![a, b, c, d]
  · intro i; fin_cases i <;> assumption
  · exact isCapChain_four hab hbc hcd h1 h2

/-- Any 4-cup `(a, b, c, d)` in `pts` gives `HasConvexNGon 4 pts`. -/
lemma hasConvexNGon_four_of_cup4 {pts : Finset ℝ²} {a b c d : ℝ²}
    (ha : a ∈ pts) (hb : b ∈ pts) (hc : c ∈ pts) (hd : d ∈ pts)
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (h1 : IsCup3 a b c) (h2 : IsCup3 b c d) :
    HasConvexNGon 4 (pts : Set ℝ²) := by
  apply hasConvexNGon_of_isCupChain (by omega) ![a, b, c, d]
  · intro i; fin_cases i <;> assumption
  · exact isCupChain_four hab hbc hcd h1 h2

/- ### Part 3: Base Cases `n = 3` and `n = 4` (Esther Klein's Theorem) -/

/-- Base case `n = 3`: any 3 non-trilinear points in `ℝ²` form a convex 3-gon. -/
theorem erdos_107_upper_bound_three (pts : Finset ℝ²) (hcard : pts.card = 3)
    (hnt : NonTrilinear (pts : Set ℝ²)) :
    HasConvexNGon 3 (pts : Set ℝ²) := by
  obtain ⟨pts', hcard', hnt', hstrictX, himp⟩ := exists_strictX_of_nonTrilinear 3 pts hnt
  apply himp
  rw [hcard] at hcard'
  obtain ⟨p, hp_mem, hp_mono⟩ := exists_strictMono_x_of_strictX pts' hcard' hstrictX
  have h01 : p 0 0 < p 1 0 := hp_mono (by decide)
  have h12 : p 1 0 < p 2 0 := hp_mono (by decide)
  rcases isCap3_or_isCup3_of_nonTrilinear hnt' (hp_mem 0) (hp_mem 1) (hp_mem 2) h01 h12 with
    hcap | hcup
  · apply hasConvexNGon_of_isCapChain (by omega) ![p 0, p 1, p 2]
    · intro i; fin_cases i <;> exact hp_mem _
    · exact isCapChain_three h01 h12 hcap
  · apply hasConvexNGon_of_isCupChain (by omega) ![p 0, p 1, p 2]
    · intro j; fin_cases j <;> exact hp_mem _
    · exact isCupChain_three h01 h12 hcup

/-- Base case `n = 4` (Esther Klein's Happy Ending Theorem): any 5 non-trilinear points in `ℝ²`
contain a convex 4-gon. -/
theorem erdos_107_upper_bound_four (pts : Finset ℝ²) (hcard : pts.card = 5)
    (hnt : NonTrilinear (pts : Set ℝ²)) :
    HasConvexNGon 4 (pts : Set ℝ²) := by
  obtain ⟨pts', hcard', hnt', hstrictX, himp⟩ := exists_strictX_of_nonTrilinear 4 pts hnt
  apply himp
  rw [hcard] at hcard'
  obtain ⟨p, hp_mem, hp_mono⟩ := exists_strictMono_x_of_strictX pts' hcard' hstrictX
  have hx : ∀ {i j : Fin 5}, i < j → p i 0 < p j 0 := fun hij => hp_mono hij
  have htri : ∀ (i j k : Fin 5), i < j → j < k → IsCap3 (p i) (p j) (p k) ∨ IsCup3 (p i) (p j) (p k) :=
    fun i j k hij hjk => isCap3_or_isCup3_of_nonTrilinear hnt' (hp_mem i) (hp_mem j) (hp_mem k) (hx hij) (hx hjk)
  rcases htri 0 1 2 (by decide) (by decide) with c012 | u012
  · rcases htri 1 2 3 (by decide) (by decide) with c123 | u123
    · exact hasConvexNGon_four_of_cap4 (hp_mem 0) (hp_mem 1) (hp_mem 2) (hp_mem 3)
        (hx (by decide)) (hx (by decide)) (hx (by decide)) c012 c123
    · rcases htri 2 3 4 (by decide) (by decide) with c234 | u234
      · rcases htri 1 2 4 (by decide) (by decide) with c124 | u124
        · exact hasConvexNGon_four_of_cap4 (hp_mem 0) (hp_mem 1) (hp_mem 2) (hp_mem 4)
            (hx (by decide)) (hx (by decide)) (hx (by decide)) c012 c124
        · rcases htri 1 3 4 (by decide) (by decide) with c134 | u134
          · exact hasConvexNGon_four_of_cap3_cup3 (hp_mem 1) (hp_mem 3) (hp_mem 4) (hp_mem 2)
              (hx (by decide)) (hx (by decide)) (hx (by decide)) (hx (by decide)) c134 u124
          · rcases htri 0 1 3 (by decide) (by decide) with c013 | u013
            · rcases htri 0 2 3 (by decide) (by decide) with c023 | u023
              · exact hasConvexNGon_four_of_cap4 (hp_mem 0) (hp_mem 2) (hp_mem 3) (hp_mem 4)
                  (hx (by decide)) (hx (by decide)) (hx (by decide)) c023 c234
              · exact hasConvexNGon_four_of_cap3_cup3 (hp_mem 0) (hp_mem 1) (hp_mem 3) (hp_mem 2)
                  (hx (by decide)) (hx (by decide)) (hx (by decide)) (hx (by decide)) c013 u023
            · exact hasConvexNGon_four_of_cup4 (hp_mem 0) (hp_mem 1) (hp_mem 3) (hp_mem 4)
                (hx (by decide)) (hx (by decide)) (hx (by decide)) u013 u134
      · exact hasConvexNGon_four_of_cup4 (hp_mem 1) (hp_mem 2) (hp_mem 3) (hp_mem 4)
          (hx (by decide)) (hx (by decide)) (hx (by decide)) u123 u234
  · rcases htri 1 2 3 (by decide) (by decide) with c123 | u123
    · rcases htri 2 3 4 (by decide) (by decide) with c234 | u234
      · exact hasConvexNGon_four_of_cap4 (hp_mem 1) (hp_mem 2) (hp_mem 3) (hp_mem 4)
          (hx (by decide)) (hx (by decide)) (hx (by decide)) c123 c234
      · rcases htri 1 2 4 (by decide) (by decide) with c124 | u124
        · rcases htri 1 3 4 (by decide) (by decide) with c134 | u134
          · rcases htri 0 1 3 (by decide) (by decide) with c013 | u013
            · exact hasConvexNGon_four_of_cap4 (hp_mem 0) (hp_mem 1) (hp_mem 3) (hp_mem 4)
                (hx (by decide)) (hx (by decide)) (hx (by decide)) c013 c134
            · rcases htri 0 2 3 (by decide) (by decide) with c023 | u023
              · exact hasConvexNGon_four_of_cap3_cup3 (hp_mem 0) (hp_mem 2) (hp_mem 3) (hp_mem 1)
                  (hx (by decide)) (hx (by decide)) (hx (by decide)) (hx (by decide)) c023 u013
              · exact hasConvexNGon_four_of_cup4 (hp_mem 0) (hp_mem 2) (hp_mem 3) (hp_mem 4)
                  (hx (by decide)) (hx (by decide)) (hx (by decide)) u023 u234
          · exact hasConvexNGon_four_of_cap3_cup3 (hp_mem 1) (hp_mem 2) (hp_mem 4) (hp_mem 3)
              (hx (by decide)) (hx (by decide)) (hx (by decide)) (hx (by decide)) c124 u134
        · exact hasConvexNGon_four_of_cup4 (hp_mem 0) (hp_mem 1) (hp_mem 2) (hp_mem 4)
            (hx (by decide)) (hx (by decide)) (hx (by decide)) u012 u124
    · exact hasConvexNGon_four_of_cup4 (hp_mem 0) (hp_mem 1) (hp_mem 2) (hp_mem 3)
        (hx (by decide)) (hx (by decide)) (hx (by decide)) u012 u123

/- ### Part 4: Weak `n`-Gons in `Finset ℝ²` and Monotonicity -/

/-- A finite point set `S : Finset ℝ²` contains a weak `n`-gon if there exist an `r`-cap chain and
an `s`-cup chain in `S` sharing both endpoints with `r + s = n + 2`. -/
def HasWeakNGon (n : ℕ) (S : Finset ℝ²) : Prop :=
  ∃ (r s : ℕ) (hr : 2 ≤ r) (hs : 2 ≤ s) (_ : r + s = n + 2)
    (P_cap : Fin r → ℝ²) (P_cup : Fin s → ℝ²),
    (∀ i, P_cap i ∈ S) ∧ (∀ j, P_cup j ∈ S) ∧
    IsCapChain P_cap ∧ IsCupChain P_cup ∧
    P_cap ⟨0, by omega⟩ = P_cup ⟨0, by omega⟩ ∧
    P_cap ⟨r - 1, by omega⟩ = P_cup ⟨s - 1, by omega⟩

lemma hasWeakNGon_mono {n : ℕ} {S₁ S₂ : Finset ℝ²} (hsub : S₁ ⊆ S₂)
    (h : HasWeakNGon n S₁) : HasWeakNGon n S₂ := by
  rcases h with ⟨r, s, hr, hs, hrs, P_cap, P_cup, hcap_mem, hcup_mem, hcap, hcup, h0, hlast⟩
  exact ⟨r, s, hr, hs, hrs, P_cap, P_cup, fun i => hsub (hcap_mem i), fun j => hsub (hcup_mem j),
    hcap, hcup, h0, hlast⟩

lemma hasConvexNGon_of_hasWeakNGon {n : ℕ} {S : Finset ℝ²} (h : HasWeakNGon n S) :
    HasConvexNGon n (S : Set ℝ²) := by
  rcases h with ⟨r, s, hr, hs, hrs, P_cap, P_cup, hcap_mem, hcup_mem, hcap, hcup, h0, hlast⟩
  exact hasConvexNGon_of_weakNGon hr hs hrs P_cap P_cup hcap_mem hcup_mem hcap hcup h0 hlast

lemma hasWeakNGon_of_isCapChain {n : ℕ} {S : Finset ℝ²} (hn : 2 ≤ n) (P_cap : Fin n → ℝ²)
    (hmem : ∀ i, P_cap i ∈ S) (hcap : IsCapChain P_cap) :
    HasWeakNGon n S := by
  have hlt : P_cap ⟨0, by omega⟩ 0 < P_cap ⟨n - 1, by omega⟩ 0 := by
    rcases eq_or_lt_of_le hn with rfl | hgt
    · exact hcap.1 (show (⟨0, by omega⟩ : Fin 2) < ⟨1, by omega⟩ by decide)
    · exact hcap.1 (show (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ by simp; omega)
  refine ⟨n, 2, hn, le_rfl, rfl, P_cap, ![P_cap ⟨0, by omega⟩, P_cap ⟨n - 1, by omega⟩],
    hmem, ?_, hcap, isCupChain_two hlt, rfl, rfl⟩
  intro j
  fin_cases j <;> exact hmem _

lemma hasWeakNGon_of_isCupChain {n : ℕ} {S : Finset ℝ²} (hn : 2 ≤ n) (P_cup : Fin n → ℝ²)
    (hmem : ∀ j, P_cup j ∈ S) (hcup : IsCupChain P_cup) :
    HasWeakNGon n S := by
  have hlt : P_cup ⟨0, by omega⟩ 0 < P_cup ⟨n - 1, by omega⟩ 0 := by
    rcases eq_or_lt_of_le hn with rfl | hgt
    · exact hcup.1 (show (⟨0, by omega⟩ : Fin 2) < ⟨1, by omega⟩ by decide)
    · exact hcup.1 (show (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ by simp; omega)
  refine ⟨2, n, le_rfl, hn, by omega, ![P_cup ⟨0, by omega⟩, P_cup ⟨n - 1, by omega⟩], P_cup,
    ?_, hmem, isCapChain_two hlt, hcup, rfl, rfl⟩
  intro i
  fin_cases i <;> exact hmem _

lemma hasWeakNGon_four_of_cap3_cup3 {pts : Finset ℝ²} {a b c d : ℝ²}
    (ha : a ∈ pts) (hb : b ∈ pts) (hc : c ∈ pts) (hd : d ∈ pts)
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (had : a 0 < d 0) (hdc : d 0 < c 0)
    (hcap : IsCap3 a b c) (hcup : IsCup3 a d c) :
    HasWeakNGon 4 pts := by
  refine ⟨3, 3, by omega, by omega, by omega, ![a, b, c], ![a, d, c], ?_, ?_,
    isCapChain_three hab hbc hcap, isCupChain_three had hdc hcup, rfl, rfl⟩
  · intro i; fin_cases i <;> assumption
  · intro j; fin_cases j <;> assumption

lemma hasWeakNGon_four_of_cap4 {pts : Finset ℝ²} {a b c d : ℝ²}
    (ha : a ∈ pts) (hb : b ∈ pts) (hc : c ∈ pts) (hd : d ∈ pts)
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (h1 : IsCap3 a b c) (h2 : IsCap3 b c d) :
    HasWeakNGon 4 pts := by
  apply hasWeakNGon_of_isCapChain (by omega) ![a, b, c, d]
  · intro i; fin_cases i <;> assumption
  · exact isCapChain_four hab hbc hcd h1 h2

lemma hasWeakNGon_four_of_cup4 {pts : Finset ℝ²} {a b c d : ℝ²}
    (ha : a ∈ pts) (hb : b ∈ pts) (hc : c ∈ pts) (hd : d ∈ pts)
    (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (h1 : IsCup3 a b c) (h2 : IsCup3 b c d) :
    HasWeakNGon 4 pts := by
  apply hasWeakNGon_of_isCupChain (by omega) ![a, b, c, d]
  · intro i; fin_cases i <;> assumption
  · exact isCupChain_four hab hbc hcd h1 h2

lemma card_le_two_of_not_hasWeakNGon_three (S : Finset ℝ²)
    (hnt : NonTrilinear (S : Set ℝ²))
    (hstrictX : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x 0 ≠ y 0)
    (hno : ¬ HasWeakNGon 3 S) :
    S.card ≤ 2 := by
  by_contra hgt
  obtain ⟨S', hsub, hcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
  have hnt' : NonTrilinear (S' : Set ℝ²) := hnt.mono (Finset.coe_subset.mpr hsub)
  have hstrictX' : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → x 0 ≠ y 0 :=
    fun x hx y hy => hstrictX x (hsub hx) y (hsub hy)
  obtain ⟨p, hp_mem, hp_mono⟩ := exists_strictMono_x_of_strictX S' hcard hstrictX'
  have h01 : p 0 0 < p 1 0 := hp_mono (by decide)
  have h12 : p 1 0 < p 2 0 := hp_mono (by decide)
  apply hno
  apply hasWeakNGon_mono hsub
  rcases isCap3_or_isCup3_of_nonTrilinear hnt' (hp_mem 0) (hp_mem 1) (hp_mem 2) h01 h12 with
    hcap | hcup
  · apply hasWeakNGon_of_isCapChain (by omega) ![p 0, p 1, p 2]
    · intro i; fin_cases i <;> exact hp_mem _
    · exact isCapChain_three h01 h12 hcap
  · apply hasWeakNGon_of_isCupChain (by omega) ![p 0, p 1, p 2]
    · intro j; fin_cases j <;> exact hp_mem _
    · exact isCupChain_three h01 h12 hcup

lemma card_le_four_of_not_hasWeakNGon_four (S : Finset ℝ²)
    (hnt : NonTrilinear (S : Set ℝ²))
    (hstrictX : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x 0 ≠ y 0)
    (hno : ¬ HasWeakNGon 4 S) :
    S.card ≤ 4 := by
  by_contra hgt
  obtain ⟨S', hsub, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ S.card by omega)
  have hnt' : NonTrilinear (S' : Set ℝ²) := hnt.mono (Finset.coe_subset.mpr hsub)
  have hstrictX' : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → x 0 ≠ y 0 :=
    fun x hx y hy => hstrictX x (hsub hx) y (hsub hy)
  obtain ⟨p, hp_mem, hp_mono⟩ := exists_strictMono_x_of_strictX S' hcard hstrictX'
  have hx : ∀ {i j : Fin 5}, i < j → p i 0 < p j 0 := fun hij => hp_mono hij
  have htri : ∀ (i j k : Fin 5), i < j → j < k → IsCap3 (p i) (p j) (p k) ∨ IsCup3 (p i) (p j) (p k) :=
    fun i j k hij hjk => isCap3_or_isCup3_of_nonTrilinear hnt' (hp_mem i) (hp_mem j) (hp_mem k) (hx hij) (hx hjk)
  apply hno
  apply hasWeakNGon_mono hsub
  rcases htri 0 1 2 (by decide) (by decide) with c012 | u012
  · rcases htri 1 2 3 (by decide) (by decide) with c123 | u123
    · exact hasWeakNGon_four_of_cap4 (hp_mem 0) (hp_mem 1) (hp_mem 2) (hp_mem 3)
        (hx (by decide)) (hx (by decide)) (hx (by decide)) c012 c123
    · rcases htri 2 3 4 (by decide) (by decide) with c234 | u234
      · rcases htri 1 2 4 (by decide) (by decide) with c124 | u124
        · exact hasWeakNGon_four_of_cap4 (hp_mem 0) (hp_mem 1) (hp_mem 2) (hp_mem 4)
            (hx (by decide)) (hx (by decide)) (hx (by decide)) c012 c124
        · rcases htri 1 3 4 (by decide) (by decide) with c134 | u134
          · exact hasWeakNGon_four_of_cap3_cup3 (hp_mem 1) (hp_mem 3) (hp_mem 4) (hp_mem 2)
              (hx (by decide)) (hx (by decide)) (hx (by decide)) (hx (by decide)) c134 u124
          · rcases htri 0 1 3 (by decide) (by decide) with c013 | u013
            · rcases htri 0 2 3 (by decide) (by decide) with c023 | u023
              · exact hasWeakNGon_four_of_cap4 (hp_mem 0) (hp_mem 2) (hp_mem 3) (hp_mem 4)
                  (hx (by decide)) (hx (by decide)) (hx (by decide)) c023 c234
              · exact hasWeakNGon_four_of_cap3_cup3 (hp_mem 0) (hp_mem 1) (hp_mem 3) (hp_mem 2)
                  (hx (by decide)) (hx (by decide)) (hx (by decide)) (hx (by decide)) c013 u023
            · exact hasWeakNGon_four_of_cup4 (hp_mem 0) (hp_mem 1) (hp_mem 3) (hp_mem 4)
                (hx (by decide)) (hx (by decide)) (hx (by decide)) u013 u134
      · exact hasWeakNGon_four_of_cup4 (hp_mem 1) (hp_mem 2) (hp_mem 3) (hp_mem 4)
          (hx (by decide)) (hx (by decide)) (hx (by decide)) u123 u234
  · rcases htri 1 2 3 (by decide) (by decide) with c123 | u123
    · rcases htri 2 3 4 (by decide) (by decide) with c234 | u234
      · exact hasWeakNGon_four_of_cap4 (hp_mem 1) (hp_mem 2) (hp_mem 3) (hp_mem 4)
          (hx (by decide)) (hx (by decide)) (hx (by decide)) c123 c234
      · rcases htri 1 2 4 (by decide) (by decide) with c124 | u124
        · rcases htri 1 3 4 (by decide) (by decide) with c134 | u134
          · rcases htri 0 1 3 (by decide) (by decide) with c013 | u013
            · exact hasWeakNGon_four_of_cap4 (hp_mem 0) (hp_mem 1) (hp_mem 3) (hp_mem 4)
                (hx (by decide)) (hx (by decide)) (hx (by decide)) c013 c134
            · rcases htri 0 2 3 (by decide) (by decide) with c023 | u023
              · exact hasWeakNGon_four_of_cap3_cup3 (hp_mem 0) (hp_mem 2) (hp_mem 3) (hp_mem 1)
                  (hx (by decide)) (hx (by decide)) (hx (by decide)) (hx (by decide)) c023 u013
              · exact hasWeakNGon_four_of_cup4 (hp_mem 0) (hp_mem 2) (hp_mem 3) (hp_mem 4)
                  (hx (by decide)) (hx (by decide)) (hx (by decide)) u023 u234
          · exact hasWeakNGon_four_of_cap3_cup3 (hp_mem 1) (hp_mem 2) (hp_mem 4) (hp_mem 3)
              (hx (by decide)) (hx (by decide)) (hx (by decide)) (hx (by decide)) c124 u134
        · exact hasWeakNGon_four_of_cup4 (hp_mem 0) (hp_mem 1) (hp_mem 2) (hp_mem 4)
            (hx (by decide)) (hx (by decide)) (hx (by decide)) u012 u124
    · exact hasWeakNGon_four_of_cup4 (hp_mem 0) (hp_mem 1) (hp_mem 2) (hp_mem 3)
        (hx (by decide)) (hx (by decide)) (hx (by decide)) u012 u123

/- ### Part 5: Chain Extension, DP Statistics `cPlus`, `dMinus`, `alpha`, and `U_S / L_S` -/

/-- Prepending a vertex `w` to `P : Fin (r + 2) → ℝ²`. -/
def consChain {r : ℕ} (w : ℝ²) (P : Fin (r + 2) → ℝ²) : Fin (r + 3) → ℝ² :=
  fun i => if h : i.val = 0 then w else P ⟨i.val - 1, by omega⟩

/-- Appending a vertex `z` to `P : Fin (r + 2) → ℝ²`. -/
def snocChain {r : ℕ} (P : Fin (r + 2) → ℝ²) (z : ℝ²) : Fin (r + 3) → ℝ² :=
  fun i => if h : i.val < r + 2 then P ⟨i.val, h⟩ else z

/-- Prepending a vertex `w` with `w 0 < P ⟨0, _⟩ 0` and `IsCap3 w (P ⟨0, _⟩) (P ⟨1, _⟩)` to an `(r + 2)`-cap chain
gives an `(r + 3)`-cap chain. -/
lemma isCapChain_cons {r : ℕ} {w : ℝ²} {P : Fin (r + 2) → ℝ²}
    (hw : w 0 < P ⟨0, by omega⟩ 0)
    (hcap3 : IsCap3 w (P ⟨0, by omega⟩) (P ⟨1, by omega⟩))
    (hP : IsCapChain P) :
    IsCapChain (consChain w P) := by
  constructor
  · intro i j hij
    dsimp [consChain]
    split_ifs with hi hj hj
    · omega
    · rcases eq_or_lt_of_le (show 0 ≤ j.val - 1 by omega) with h0 | hpos
      · have hEq : (⟨j.val - 1, by omega⟩ : Fin (r + 2)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hEq]; exact hw
      · exact lt_trans hw (hP.1 (Fin.mk_lt_mk.mpr hpos))
    · omega
    · exact hP.1 (Fin.mk_lt_mk.mpr (by omega))
  · intro i hi
    dsimp [consChain]
    rcases i with _ | i
    · simpa using hcap3
    · have hi' : i + 2 < r + 2 := by omega
      simpa using hP.2 i hi'

/-- Prepending a vertex `w` with `w 0 < Q ⟨0, _⟩ 0` and `IsCup3 w (Q ⟨0, _⟩) (Q ⟨1, _⟩)` to an `(s + 2)`-cup chain
gives an `(s + 3)`-cup chain. -/
lemma isCupChain_cons {s : ℕ} {w : ℝ²} {Q : Fin (s + 2) → ℝ²}
    (hw : w 0 < Q ⟨0, by omega⟩ 0)
    (hcup3 : IsCup3 w (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩))
    (hQ : IsCupChain Q) :
    IsCupChain (consChain w Q) := by
  constructor
  · intro i j hij
    dsimp [consChain]
    split_ifs with hi hj hj
    · omega
    · rcases eq_or_lt_of_le (show 0 ≤ j.val - 1 by omega) with h0 | hpos
      · have hEq : (⟨j.val - 1, by omega⟩ : Fin (s + 2)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hEq]; exact hw
      · exact lt_trans hw (hQ.1 (Fin.mk_lt_mk.mpr hpos))
    · omega
    · exact hQ.1 (Fin.mk_lt_mk.mpr (by omega))
  · intro i hi
    dsimp [consChain]
    rcases i with _ | i
    · simpa using hcup3
    · have hi' : i + 2 < s + 2 := by omega
      simpa using hQ.2 i hi'

/-- Appending a vertex `z` with `P ⟨r + 1, _⟩ 0 < z 0` and `IsCap3 (P ⟨r, _⟩) (P ⟨r + 1, _⟩) z`
to an `(r + 2)`-cap chain gives an `(r + 3)`-cap chain. -/
lemma isCapChain_snoc {r : ℕ} {P : Fin (r + 2) → ℝ²} {z : ℝ²}
    (hz : P ⟨r + 1, by omega⟩ 0 < z 0)
    (hcap3 : IsCap3 (P ⟨r, by omega⟩) (P ⟨r + 1, by omega⟩) z)
    (hP : IsCapChain P) :
    IsCapChain (snocChain P z) := by
  constructor
  · intro i j hij
    dsimp [snocChain]
    split_ifs with hi hj hj
    · exact hP.1 (Fin.mk_lt_mk.mpr hij)
    · rcases eq_or_lt_of_le (show i.val ≤ r + 1 by omega) with hieq | hilt
      · have hEq : (⟨i.val, hi⟩ : Fin (r + 2)) = ⟨r + 1, by omega⟩ := Fin.ext hieq
        rw [hEq]; exact hz
      · exact lt_trans (hP.1 (Fin.mk_lt_mk.mpr hilt)) hz
    · omega
    · omega
  · intro i hi
    dsimp [snocChain]
    rcases lt_or_eq_of_le (show i + 2 ≤ r + 2 by omega) with hilt | hieq
    · have h0 : i < r + 2 := by omega
      have h1 : i + 1 < r + 2 := by omega
      simp [h0, h1, hilt]
      exact hP.2 i hilt
    · have h0 : i < r + 2 := by omega
      have h1 : i + 1 < r + 2 := by omega
      have h2 : ¬ (i + 2 < r + 2) := by omega
      simp [h0, h1, h2]
      have hEq0 : (⟨i, h0⟩ : Fin (r + 2)) = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
      have hEq1 : (⟨i + 1, h1⟩ : Fin (r + 2)) = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hEq0, hEq1]
      exact hcap3

/-- Appending a vertex `z` with `Q ⟨s + 1, _⟩ 0 < z 0` and `IsCup3 (Q ⟨s, _⟩) (Q ⟨s + 1, _⟩) z`
to an `(s + 2)`-cup chain gives an `(s + 3)`-cup chain. -/
lemma isCupChain_snoc {s : ℕ} {Q : Fin (s + 2) → ℝ²} {z : ℝ²}
    (hz : Q ⟨s + 1, by omega⟩ 0 < z 0)
    (hcup3 : IsCup3 (Q ⟨s, by omega⟩) (Q ⟨s + 1, by omega⟩) z)
    (hQ : IsCupChain Q) :
    IsCupChain (snocChain Q z) := by
  constructor
  · intro i j hij
    dsimp [snocChain]
    split_ifs with hi hj hj
    · exact hQ.1 (Fin.mk_lt_mk.mpr hij)
    · rcases eq_or_lt_of_le (show i.val ≤ s + 1 by omega) with hieq | hilt
      · have hEq : (⟨i.val, hi⟩ : Fin (s + 2)) = ⟨s + 1, by omega⟩ := Fin.ext hieq
        rw [hEq]; exact hz
      · exact lt_trans (hQ.1 (Fin.mk_lt_mk.mpr hilt)) hz
    · omega
    · omega
  · intro i hi
    dsimp [snocChain]
    rcases lt_or_eq_of_le (show i + 2 ≤ s + 2 by omega) with hilt | hieq
    · have h0 : i < s + 2 := by omega
      have h1 : i + 1 < s + 2 := by omega
      simp [h0, h1, hilt]
      exact hQ.2 i hilt
    · have h0 : i < s + 2 := by omega
      have h1 : i + 1 < s + 2 := by omega
      have h2 : ¬ (i + 2 < s + 2) := by omega
      simp [h0, h1, h2]
      have hEq0 : (⟨i, h0⟩ : Fin (s + 2)) = ⟨s, by omega⟩ := Fin.ext (by dsimp; omega)
      have hEq1 : (⟨i + 1, h1⟩ : Fin (s + 2)) = ⟨s + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hEq0, hEq1]
      exact hcup3

/-- A finite point set `S` contains an `a`-cap if there is an `a`-cap chain in `S`. -/
def HasCap (a : ℕ) (S : Finset ℝ²) : Prop :=
  ∃ P : Fin a → ℝ², (∀ i, P i ∈ S) ∧ IsCapChain P

/-- A finite point set `S` contains a `b`-cup if there is a `b`-cup chain in `S`. -/
def HasCup (b : ℕ) (S : Finset ℝ²) : Prop :=
  ∃ Q : Fin b → ℝ², (∀ j, Q j ∈ S) ∧ IsCupChain Q

/-- The upper point subset `U_S` of `S`: points `x ∈ S` such that every incoming edge `(w, x)`
(`w ∈ S`, `w 0 < x 0`) can be extended to the right by some `z ∈ S` (`x 0 < z 0`) as a 3-cap. -/
noncomputable def upperPts (S : Finset ℝ²) : Finset ℝ² :=
  by classical exact S.filter (fun x => ∀ w ∈ S, w 0 < x 0 → ∃ z ∈ S, x 0 < z 0 ∧ IsCap3 w x z)

/-- The lower point subset `L_S := S \ U_S`. -/
noncomputable def lowerPts (S : Finset ℝ²) : Finset ℝ² :=
  by classical exact S \ upperPts S

lemma upperPts_subset (S : Finset ℝ²) : upperPts S ⊆ S := by
  classical exact Finset.filter_subset _ S

lemma lowerPts_subset (S : Finset ℝ²) : lowerPts S ⊆ S := by
  classical exact Finset.sdiff_subset

lemma card_eq_upperPts_add_lowerPts (S : Finset ℝ²) :
    S.card = (upperPts S).card + (lowerPts S).card := by
  classical
  unfold lowerPts
  have h := Finset.card_sdiff_add_card_eq_card (upperPts_subset S)
  omega

/-- Any `(r + 2)`-cap in `upperPts S` extends to an `(r + 3)`-cap in `S`. -/
lemma hasCap_succ_of_hasCap_upperPts {r : ℕ} {S : Finset ℝ²}
    (h : HasCap (r + 2) (upperPts S)) : HasCap (r + 3) S := by
  classical
  rcases h with ⟨P, hP_mem, hP_cap⟩
  have hlast_mem : P ⟨r + 1, by omega⟩ ∈ upperPts S := hP_mem ⟨r + 1, by omega⟩
  unfold upperPts at hlast_mem
  rw [Finset.mem_filter] at hlast_mem
  have hprev_S : P ⟨r, by omega⟩ ∈ S := upperPts_subset S (hP_mem ⟨r, by omega⟩)
  have hlt : P ⟨r, by omega⟩ 0 < P ⟨r + 1, by omega⟩ 0 :=
    hP_cap.1 (Fin.mk_lt_mk.mpr (by omega))
  obtain ⟨z, hzS, hxz, hcap3⟩ := hlast_mem.2 (P ⟨r, by omega⟩) hprev_S hlt
  refine ⟨snocChain P z, ?_, isCapChain_snoc hxz hcap3 hP_cap⟩
  intro i
  dsimp [snocChain]
  split_ifs with hi
  · exact upperPts_subset S (hP_mem _)
  · exact hzS

/-- Any `(s + 2)`-cup in `lowerPts S` extends to an `(s + 3)`-cup in `S` (when `S` is `NonTrilinear`). -/
lemma hasCup_succ_of_hasCup_lowerPts {s : ℕ} {S : Finset ℝ²}
    (hnt : NonTrilinear (S : Set ℝ²))
    (h : HasCup (s + 2) (lowerPts S)) : HasCup (s + 3) S := by
  classical
  rcases h with ⟨Q, hQ_mem, hQ_cup⟩
  have h0_mem : Q ⟨0, by omega⟩ ∈ lowerPts S := hQ_mem ⟨0, by omega⟩
  unfold lowerPts upperPts at h0_mem
  rw [Finset.mem_sdiff, Finset.mem_filter] at h0_mem
  have hQ0_S : Q ⟨0, by omega⟩ ∈ S := h0_mem.1
  have hnot : ¬ ∀ w ∈ S, w 0 < Q ⟨0, by omega⟩ 0 → ∃ z ∈ S, Q ⟨0, by omega⟩ 0 < z 0 ∧ IsCap3 w (Q ⟨0, by omega⟩) z :=
    fun hall => h0_mem.2 ⟨hQ0_S, hall⟩
  push Not at hnot
  obtain ⟨w, hwS, hwlt, hno_cap⟩ := hnot
  have hQ1_S : Q ⟨1, by omega⟩ ∈ S := lowerPts_subset S (hQ_mem ⟨1, by omega⟩)
  have h01 : Q ⟨0, by omega⟩ 0 < Q ⟨1, by omega⟩ 0 := hQ_cup.1 (Fin.mk_lt_mk.mpr (by omega))
  have hcup3 : IsCup3 w (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) := by
    rcases isCap3_or_isCup3_of_nonTrilinear hnt hwS hQ0_S hQ1_S hwlt h01 with hcap | hcup
    · exact False.elim (hno_cap (Q ⟨1, by omega⟩) hQ1_S h01 hcap)
    · exact hcup
  refine ⟨consChain w Q, ?_, isCupChain_cons hwlt hcup3 hQ_cup⟩
  intro i
  dsimp [consChain]
  split_ifs with hi
  · exact hwS
  · exact lowerPts_subset S (hQ_mem _)

/-- `HasCapFrom S x y r` holds if there is an `r`-cap chain in `S` starting with `(x, y)`. -/
def HasCapFrom (S : Finset ℝ²) (x y : ℝ²) (r : ℕ) : Prop :=
  ∃ (hr : 2 ≤ r) (P : Fin r → ℝ²),
    (∀ i, P i ∈ S) ∧ IsCapChain P ∧ P ⟨0, by omega⟩ = x ∧ P ⟨1, by omega⟩ = y

/-- `HasCupTo S w x s` holds if there is an `s`-cup chain in `S` ending with `(w, x)`. -/
def HasCupTo (S : Finset ℝ²) (w x : ℝ²) (s : ℕ) : Prop :=
  ∃ (hs : 2 ≤ s) (Q : Fin s → ℝ²),
    (∀ j, Q j ∈ S) ∧ IsCupChain Q ∧ Q ⟨s - 2, by omega⟩ = w ∧ Q ⟨s - 1, by omega⟩ = x

/-- `cPlus n S x y`: maximum length (clamped to `[2, n]`) of a cap in `S` starting with `(x, y)`. -/
noncomputable def cPlus (n : ℕ) (S : Finset ℝ²) (x y : ℝ²) : ℕ :=
  by classical exact (Finset.Icc 2 n).sup (fun r => if HasCapFrom S x y r then r else 2)

/-- `dMinus n S w x`: maximum length (clamped to `[2, n]`) of a cup in `S` ending with `(w, x)`. -/
noncomputable def dMinus (n : ℕ) (S : Finset ℝ²) (w x : ℝ²) : ℕ :=
  by classical exact (Finset.Icc 2 n).sup (fun s => if HasCupTo S w x s then s else 2)

/-- Baek's statistic `alpha n S k x`: maximum of `1` and `dMinus n S w x` over `w ∈ S` with
`w 0 < x 0` and `cPlus n S w x - 1 ≤ k`. -/
noncomputable def alpha (n : ℕ) (S : Finset ℝ²) (k : ℕ) (x : ℝ²) : ℕ :=
  by classical exact 1 ⊔ (S.filter (fun w => w 0 < x 0 ∧ cPlus n S w x - 1 ≤ k)).sup (fun w => dMinus n S w x)

lemma hasCapFrom_two {S : Finset ℝ²} {x y : ℝ²} (hx : x ∈ S) (hy : y ∈ S) (hxy : x 0 < y 0) :
    HasCapFrom S x y 2 := by
  refine ⟨le_rfl, ![x, y], ?_, isCapChain_two hxy, rfl, rfl⟩
  intro i; fin_cases i <;> assumption

lemma hasCupTo_two {S : Finset ℝ²} {w x : ℝ²} (hw : w ∈ S) (hx : x ∈ S) (hwx : w 0 < x 0) :
    HasCupTo S w x 2 := by
  refine ⟨le_rfl, ![w, x], ?_, isCupChain_two hwx, rfl, rfl⟩
  intro j; fin_cases j <;> assumption

lemma hasCapFrom_cons {S : Finset ℝ²} {w x y : ℝ²} {r : ℕ}
    (hw : w ∈ S) (hwx : w 0 < x 0) (hcap3 : IsCap3 w x y)
    (h : HasCapFrom S x y r) :
    HasCapFrom S w x (r + 1) := by
  rcases h with ⟨hr, P, hP_mem, hP_cap, hP0, hP1⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have hwx' : w 0 < P ⟨0, by omega⟩ 0 := hP0 ▸ hwx
  have hcap3' : IsCap3 w (P ⟨0, by omega⟩) (P ⟨1, by omega⟩) := by rw [hP0, hP1]; exact hcap3
  refine ⟨by omega, consChain w P, ?_, isCapChain_cons hwx' hcap3' hP_cap, rfl, ?_⟩
  · intro i
    dsimp [consChain]
    split_ifs with hi
    · exact hw
    · exact hP_mem _
  · dsimp [consChain]
    exact hP0

lemma hasCupTo_snoc {S : Finset ℝ²} {w x y : ℝ²} {s : ℕ}
    (hy : y ∈ S) (hxy : x 0 < y 0) (hcup3 : IsCup3 w x y)
    (h : HasCupTo S w x s) :
    HasCupTo S x y (s + 1) := by
  rcases h with ⟨hs, Q, hQ_mem, hQ_cup, hQprev, hQlast⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
  have hQprev' : Q ⟨s', by omega⟩ = w := by simpa using hQprev
  have hQlast' : Q ⟨s' + 1, by omega⟩ = x := by simpa using hQlast
  have hxy' : Q ⟨s' + 1, by omega⟩ 0 < y 0 := hQlast' ▸ hxy
  have hcup3' : IsCup3 (Q ⟨s', by omega⟩) (Q ⟨s' + 1, by omega⟩) y := by
    rw [hQprev', hQlast']; exact hcup3
  refine ⟨by omega, snocChain Q y, ?_, isCupChain_snoc hxy' hcup3' hQ_cup, ?_, ?_⟩
  · intro j
    dsimp [snocChain]
    split_ifs with hj
    · exact hQ_mem _
    · exact hy
  · dsimp [snocChain]
    have hlt : s' + 1 < s' + 2 := by omega
    simp [hlt]
    exact hQlast'
  · dsimp [snocChain]
    simp

lemma le_cPlus_of_hasCapFrom {n : ℕ} {S : Finset ℝ²} {x y : ℝ²} {r : ℕ}
    (h : HasCapFrom S x y r) (hr2 : 2 ≤ r) (hrn : r ≤ n) :
    r ≤ cPlus n S x y := by
  classical
  unfold cPlus
  have hmem : r ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨hr2, hrn⟩
  have hle := Finset.le_sup (f := fun r => if HasCapFrom S x y r then r else 2) hmem
  simpa [h] using hle

lemma le_dMinus_of_hasCupTo {n : ℕ} {S : Finset ℝ²} {w x : ℝ²} {s : ℕ}
    (h : HasCupTo S w x s) (hs2 : 2 ≤ s) (hsn : s ≤ n) :
    s ≤ dMinus n S w x := by
  classical
  unfold dMinus
  have hmem : s ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨hs2, hsn⟩
  have hle := Finset.le_sup (f := fun s => if HasCupTo S w x s then s else 2) hmem
  simpa [h] using hle

lemma cPlus_ge_two {n : ℕ} (hn : 2 ≤ n) (S : Finset ℝ²) (x y : ℝ²) :
    2 ≤ cPlus n S x y := by
  classical
  unfold cPlus
  have hmem : 2 ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hle := Finset.le_sup (f := fun r => if HasCapFrom S x y r then r else 2) hmem
  split_ifs at hle <;> exact hle

lemma dMinus_ge_two {n : ℕ} (hn : 2 ≤ n) (S : Finset ℝ²) (w x : ℝ²) :
    2 ≤ dMinus n S w x := by
  classical
  unfold dMinus
  have hmem : 2 ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  have hle := Finset.le_sup (f := fun s => if HasCupTo S w x s then s else 2) hmem
  split_ifs at hle <;> exact hle

lemma hasCapFrom_cPlus {n : ℕ} (hn : 2 ≤ n) {S : Finset ℝ²} {x y : ℝ²}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x 0 < y 0) :
    HasCapFrom S x y (cPlus n S x y) := by
  classical
  have hne : (Finset.Icc 2 n).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 2 n) hne
    (fun r => if HasCapFrom S x y r then r else 2)
  change cPlus n S x y = _ at hr_eq
  rw [hr_eq]
  split_ifs with h
  · exact h
  · exact hasCapFrom_two hx hy hxy

lemma hasCupTo_dMinus {n : ℕ} (hn : 2 ≤ n) {S : Finset ℝ²} {w x : ℝ²}
    (hw : w ∈ S) (hx : x ∈ S) (hwx : w 0 < x 0) :
    HasCupTo S w x (dMinus n S w x) := by
  classical
  have hne : (Finset.Icc 2 n).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  obtain ⟨s, hs_mem, hs_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 2 n) hne
    (fun s => if HasCupTo S w x s then s else 2)
  change dMinus n S w x = _ at hs_eq
  rw [hs_eq]
  split_ifs with h
  · exact h
  · exact hasCupTo_two hw hx hwx

lemma cPlus_lt_n_of_not_hasWeakNGon {n : ℕ} (hn : 3 ≤ n) {S : Finset ℝ²}
    (hno : ¬ HasWeakNGon n S) (x y : ℝ²) :
    cPlus n S x y ≤ n - 1 := by
  classical
  unfold cPlus
  rw [Finset.sup_le_iff]
  intro r hr
  rw [Finset.mem_Icc] at hr
  split_ifs with hcap
  · rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · rcases hcap with ⟨_, P, hP_mem, hP_cap, _, _⟩
      exact False.elim (hno (hasWeakNGon_of_isCapChain (by omega) P hP_mem hP_cap))
    · omega
  · omega

lemma dMinus_lt_n_of_not_hasWeakNGon {n : ℕ} (hn : 3 ≤ n) {S : Finset ℝ²}
    (hno : ¬ HasWeakNGon n S) (w x : ℝ²) :
    dMinus n S w x ≤ n - 1 := by
  classical
  unfold dMinus
  rw [Finset.sup_le_iff]
  intro s hs
  rw [Finset.mem_Icc] at hs
  split_ifs with hcup
  · rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rcases hcup with ⟨_, Q, hQ_mem, hQ_cup, _, _⟩
      exact False.elim (hno (hasWeakNGon_of_isCupChain (by omega) Q hQ_mem hQ_cup))
    · omega
  · omega

/-- Fundamental step inequality for `alpha`: for every edge `x < y` in a weak `n`-gon-free set `S`
and `j = cPlus n S x y - 1`, we have `alpha n S j x < dMinus n S x y ∧ dMinus n S x y ≤ alpha n S j y`. -/
lemma alpha_step {n : ℕ} (hn : 3 ≤ n) {S : Finset ℝ²}
    (hnt : NonTrilinear (S : Set ℝ²)) (hno : ¬ HasWeakNGon n S)
    {x y : ℝ²} (hx : x ∈ S) (hy : y ∈ S) (hxy : x 0 < y 0) :
    alpha n S (cPlus n S x y - 1) x < dMinus n S x y ∧
      dMinus n S x y ≤ alpha n S (cPlus n S x y - 1) y := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hd_ge : 2 ≤ dMinus n S x y := dMinus_ge_two hn2 S x y
  constructor
  · unfold alpha
    rw [sup_lt_iff]
    refine ⟨by omega, ?_⟩
    have hbot : (⊥ : ℕ) < dMinus n S x y := by change 0 < dMinus n S x y; omega
    rw [Finset.sup_lt_iff hbot]
    intro w hw
    rw [Finset.mem_filter] at hw
    rcases hw with ⟨hwS, hwx, hcw⟩
    have hc_ge : 2 ≤ cPlus n S x y := cPlus_ge_two hn2 S x y
    have hcw_le : cPlus n S w x ≤ cPlus n S x y := by omega
    have hcup3 : IsCup3 w x y := by
      rcases isCap3_or_isCup3_of_nonTrilinear hnt hwS hx hy hwx hxy with hcap | hcup
      · have hcap_xy := hasCapFrom_cPlus hn2 hx hy hxy
        have hcap_wx := hasCapFrom_cons hwS hwx hcap hcap_xy
        have hc_lt : cPlus n S x y ≤ n - 1 := cPlus_lt_n_of_not_hasWeakNGon hn hno x y
        have hle := le_cPlus_of_hasCapFrom (n := n) hcap_wx (by omega) (by omega)
        omega
      · exact hcup
    have hcup_wx := hasCupTo_dMinus hn2 hwS hx hwx
    have hcup_xy := hasCupTo_snoc hy hxy hcup3 hcup_wx
    have hd_ge_w : 2 ≤ dMinus n S w x := dMinus_ge_two hn2 S w x
    have hd_lt : dMinus n S w x ≤ n - 1 := dMinus_lt_n_of_not_hasWeakNGon hn hno w x
    have hle := le_dMinus_of_hasCupTo (n := n) hcup_xy (by omega) (by omega)
    omega
  · unfold alpha
    apply le_trans _ le_sup_right
    have hx_mem : x ∈ S.filter (fun w => w 0 < y 0 ∧ cPlus n S w y - 1 ≤ cPlus n S x y - 1) :=
      Finset.mem_filter.mpr ⟨hx, hxy, le_rfl⟩
    exact Finset.le_sup (f := fun w => dMinus n S w y) hx_mem

lemma alpha_mono {n : ℕ} {S : Finset ℝ²} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x : ℝ²) :
    alpha n S k₁ x ≤ alpha n S k₂ x := by
  classical
  unfold alpha
  apply sup_le_sup_left
  apply Finset.sup_mono
  intro w hw
  rw [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, hw.2.1, le_trans hw.2.2 hk⟩

lemma hasCap_mono {r : ℕ} {A B : Finset ℝ²} (hAB : A ⊆ B) (h : HasCap r A) : HasCap r B := by
  rcases h with ⟨P, hP_mem, hP_cap⟩
  exact ⟨P, fun i => hAB (hP_mem i), hP_cap⟩

lemma hasCup_mono {s : ℕ} {A B : Finset ℝ²} (hAB : A ⊆ B) (h : HasCup s A) : HasCup s B := by
  rcases h with ⟨Q, hQ_mem, hQ_cup⟩
  exact ⟨Q, fun j => hAB (hQ_mem j), hQ_cup⟩

lemma hasCap_of_le {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {S : Finset ℝ²} (h : HasCap r₂ S) : HasCap r₁ S := by
  rcases h with ⟨P, hP_mem, hP_cap⟩
  refine ⟨fun i => P ⟨i.val, by omega⟩, fun i => hP_mem ⟨i.val, by omega⟩, ?_⟩
  refine ⟨fun {i j} hij => hP_cap.1 (Fin.mk_lt_mk.mpr hij), fun i hi => ?_⟩
  exact hP_cap.2 i (by omega)

lemma hasCup_of_le {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) {S : Finset ℝ²} (h : HasCup s₂ S) : HasCup s₁ S := by
  rcases h with ⟨Q, hQ_mem, hQ_cup⟩
  refine ⟨fun j => Q ⟨j.val, by omega⟩, fun j => hQ_mem ⟨j.val, by omega⟩, ?_⟩
  refine ⟨fun {i j} hij => hQ_cup.1 (Fin.mk_lt_mk.mpr hij), fun j hj => ?_⟩
  exact hQ_cup.2 j (by omega)

lemma card_le_one_of_not_hasCap_two {S : Finset ℝ²}
    (hstrict : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 ≠ q 0)
    (hno : ¬ HasCap 2 S) : S.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hne
  have hne0 := hstrict x hx y hy hne
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · refine hno ⟨![x, y], ?_, isCapChain_two hlt⟩
    intro i; fin_cases i <;> assumption
  · refine hno ⟨![y, x], ?_, isCapChain_two hgt⟩
    intro i; fin_cases i <;> assumption

lemma card_le_one_of_not_hasCup_two {S : Finset ℝ²}
    (hstrict : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 ≠ q 0)
    (hno : ¬ HasCup 2 S) : S.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hne
  have hne0 := hstrict x hx y hy hne
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · refine hno ⟨![x, y], ?_, isCupChain_two hlt⟩
    intro i; fin_cases i <;> assumption
  · refine hno ⟨![y, x], ?_, isCupChain_two hgt⟩
    intro i; fin_cases i <;> assumption

/-- The Erdős-Szekeres cap-cup theorem: any `NonTrilinear` point set `S` with distinct
`x`-coordinates, no `a`-cap, and no `b`-cup has cardinality at most `(a + b - 4).choose (a - 2)`. -/
theorem card_le_choose_of_not_hasCap_of_not_hasCup :
    ∀ (k a b : ℕ), a + b = k → 2 ≤ a → 2 ≤ b →
      ∀ (S : Finset ℝ²),
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 ≠ q 0) →
        NonTrilinear (S : Set ℝ²) →
        ¬ HasCap a S → ¬ HasCup b S →
        S.card ≤ (a + b - 4).choose (a - 2) := by
  intro k
  induction' k using Nat.strong_induction_on with k ih
  intro a b hab ha hb S hstrict hnt hcap hcup
  rcases eq_or_lt_of_le ha with rfl | ha3
  · simpa using card_le_one_of_not_hasCap_two hstrict hcap
  rcases eq_or_lt_of_le hb with rfl | hb3
  · have h1 := card_le_one_of_not_hasCup_two hstrict hcup
    have hch : (a + 2 - 4).choose (a - 2) = 1 := by
      have : a + 2 - 4 = a - 2 := by omega
      rw [this, Nat.choose_self]
    omega
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 3 := ⟨a - 3, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 3 := ⟨b - 3, by omega⟩
  have hU_sub := upperPts_subset S
  have hL_sub := lowerPts_subset S
  have hU_strict : ∀ p ∈ upperPts S, ∀ q ∈ upperPts S, p ≠ q → p 0 ≠ q 0 :=
    fun p hp q hq => hstrict p (hU_sub hp) q (hU_sub hq)
  have hL_strict : ∀ p ∈ lowerPts S, ∀ q ∈ lowerPts S, p ≠ q → p 0 ≠ q 0 :=
    fun p hp q hq => hstrict p (hL_sub hp) q (hL_sub hq)
  have hU_nt : NonTrilinear ((upperPts S : Finset ℝ²) : Set ℝ²) :=
    hnt.mono (Finset.coe_subset.mpr hU_sub)
  have hL_nt : NonTrilinear ((lowerPts S : Finset ℝ²) : Set ℝ²) :=
    hnt.mono (Finset.coe_subset.mpr hL_sub)
  have hU_cap : ¬ HasCap (a' + 2) (upperPts S) :=
    fun h => hcap (hasCap_succ_of_hasCap_upperPts h)
  have hU_cup : ¬ HasCup (b' + 3) (upperPts S) :=
    fun h => hcup (hasCup_mono hU_sub h)
  have hL_cap : ¬ HasCap (a' + 3) (lowerPts S) :=
    fun h => hcap (hasCap_mono hL_sub h)
  have hL_cup : ¬ HasCup (b' + 2) (lowerPts S) :=
    fun h => hcup (hasCup_succ_of_hasCup_lowerPts hnt h)
  have hU_card := ih (a' + 2 + (b' + 3)) (by omega) (a' + 2) (b' + 3) rfl (by omega) (by omega)
    (upperPts S) hU_strict hU_nt hU_cap hU_cup
  have hL_card := ih (a' + 3 + (b' + 2)) (by omega) (a' + 3) (b' + 2) rfl (by omega) (by omega)
    (lowerPts S) hL_strict hL_nt hL_cap hL_cup
  have hsum := card_eq_upperPts_add_lowerPts S
  have hchoose : (a' + 2 + (b' + 3) - 4).choose (a' + 2 - 2) +
      (a' + 3 + (b' + 2) - 4).choose (a' + 3 - 2) =
      (a' + 3 + (b' + 3) - 4).choose (a' + 3 - 2) := by
    have h1 : a' + 2 + (b' + 3) - 4 = a' + b' + 1 := by omega
    have h2 : a' + 3 + (b' + 2) - 4 = a' + b' + 1 := by omega
    have h3 : a' + 3 + (b' + 3) - 4 = a' + b' + 2 := by omega
    have h4 : a' + 2 - 2 = a' := by omega
    have h5 : a' + 3 - 2 = a' + 1 := by omega
    rw [h1, h2, h3, h4, h5]
    exact (Nat.choose_succ_succ (a' + b' + 1) a').symm
  omega

lemma cPlus_lt_of_not_hasCap {n a : ℕ} (ha : 3 ≤ a) {S : Finset ℝ²} (hno : ¬ HasCap a S) (x y : ℝ²) :
    cPlus n S x y ≤ a - 1 := by
  classical
  unfold cPlus
  rw [Finset.sup_le_iff]
  intro r hr
  rw [Finset.mem_Icc] at hr
  split_ifs with hcap
  · by_contra hgt
    have har : a ≤ r := by omega
    rcases hcap with ⟨_, P, hP_mem, hP_cap, _, _⟩
    exact hno (hasCap_of_le har ⟨P, hP_mem, hP_cap⟩)
  · omega

lemma dMinus_lt_of_not_hasCup {n b : ℕ} (hb : 3 ≤ b) {S : Finset ℝ²} (hno : ¬ HasCup b S) (w x : ℝ²) :
    dMinus n S w x ≤ b - 1 := by
  classical
  unfold dMinus
  rw [Finset.sup_le_iff]
  intro s hs
  rw [Finset.mem_Icc] at hs
  split_ifs with hcup
  · by_contra hgt
    have hbs : b ≤ s := by omega
    rcases hcup with ⟨_, Q, hQ_mem, hQ_cup, _, _⟩
    exact hno (hasCup_of_le hbs ⟨Q, hQ_mem, hQ_cup⟩)
  · omega

lemma alpha_ge_one (n : ℕ) (S : Finset ℝ²) (k : ℕ) (x : ℝ²) :
    1 ≤ alpha n S k x := by
  classical
  unfold alpha
  exact le_sup_left

lemma alpha_le_of_not_hasCup {n b : ℕ} (hb : 3 ≤ b) {S : Finset ℝ²}
    (hno : ¬ HasCup b S) (k : ℕ) (x : ℝ²) :
    alpha n S k x ≤ b - 1 := by
  classical
  unfold alpha
  rw [sup_le_iff]
  refine ⟨by omega, ?_⟩
  rw [Finset.sup_le_iff]
  intro w _
  exact dMinus_lt_of_not_hasCup hb hno w x

/-- Stars-and-bars subset encoding of the truncated `alpha`-profile of `x ∈ S`. -/
noncomputable def I_alpha (n a : ℕ) (S : Finset ℝ²) (x : ℝ²) : Finset ℕ :=
  by classical exact ((Finset.Icc 1 (a - 2)).image (fun k => alpha n S k x + k)).filter (· ≤ n - 1)

lemma alpha_add_strictMono (n : ℕ) (S : Finset ℝ²) (x : ℝ²) :
    StrictMono (fun k => alpha n S k x + k) := by
  intro k₁ k₂ hlt
  have hle := alpha_mono (le_of_lt hlt) x (n := n) (S := S)
  dsimp
  omega

lemma alpha_add_injective (n : ℕ) (S : Finset ℝ²) (x : ℝ²) :
    Function.Injective (fun k => alpha n S k x + k) :=
  (alpha_add_strictMono n S x).injective

lemma I_alpha_subset (n a : ℕ) (S : Finset ℝ²) (x : ℝ²) :
    I_alpha n a S x ⊆ Finset.Icc 2 (n - 1) := by
  classical
  intro m hm
  unfold I_alpha at hm
  rw [Finset.mem_filter, Finset.mem_image] at hm
  rcases hm with ⟨⟨k, hk_mem, rfl⟩, hle⟩
  rw [Finset.mem_Icc] at hk_mem ⊢
  have h1 := alpha_ge_one n S k x
  omega

/-- If `x, y ∈ S` (`x 0 < y 0`) have `I_alpha n a S x = I_alpha n a S y`, then at
`j = cPlus n S x y - 1` we must have `n ≤ alpha n S j x + j` and
`n + 2 ≤ dMinus n S x y + cPlus n S x y`. -/
lemma le_alpha_add_of_I_alpha_eq {n a : ℕ} (hn : 3 ≤ n) (ha : 3 ≤ a) {S : Finset ℝ²}
    (hnt : NonTrilinear (S : Set ℝ²)) (hno : ¬ HasWeakNGon n S) (hcap : ¬ HasCap a S)
    {x y : ℝ²} (hx : x ∈ S) (hy : y ∈ S) (hxy : x 0 < y 0)
    (heq : I_alpha n a S x = I_alpha n a S y) :
    n ≤ alpha n S (cPlus n S x y - 1) x + (cPlus n S x y - 1) ∧
      n + 2 ≤ dMinus n S x y + cPlus n S x y := by
  classical
  set j := cPlus n S x y - 1
  have hc_ge : 2 ≤ cPlus n S x y := cPlus_ge_two (by omega) S x y
  have hc_le : cPlus n S x y ≤ a - 1 := cPlus_lt_of_not_hasCap (by omega) hcap x y
  have hj1 : 1 ≤ j := by omega
  have hja : j ≤ a - 2 := by omega
  have hstep := alpha_step hn hnt hno hx hy hxy
  have hlt : alpha n S j x < alpha n S j y := lt_of_lt_of_le hstep.1 hstep.2
  have hn_le : n ≤ alpha n S j x + j := by
    by_contra hlt_n
    have hle_n : alpha n S j x + j ≤ n - 1 := by omega
    set M := alpha n S j x + j
    have hsub_x : (Finset.Icc 1 j).image (fun k => alpha n S k x + k) ⊆
        (I_alpha n a S x).filter (· ≤ M) := by
      intro m hm
      rw [Finset.mem_image] at hm
      rcases hm with ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk
      have hkm : alpha n S k x + k ≤ M := by
        have := alpha_mono hk.2 x (n := n) (S := S)
        omega
      rw [Finset.mem_filter]
      refine ⟨?_, hkm⟩
      unfold I_alpha
      rw [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨k, Finset.mem_Icc.mpr ⟨hk.1, by omega⟩, rfl⟩, by omega⟩
    have hsub_y : (I_alpha n a S y).filter (· ≤ M) ⊆
        (Finset.Icc 1 (j - 1)).image (fun k => alpha n S k y + k) := by
      intro m hm
      rw [Finset.mem_filter] at hm
      rcases hm with ⟨hmI, hmM⟩
      unfold I_alpha at hmI
      rw [Finset.mem_filter, Finset.mem_image] at hmI
      rcases hmI with ⟨⟨k, hk, rfl⟩, _⟩
      rw [Finset.mem_Icc] at hk
      have hkj : k ≤ j - 1 := by
        by_contra hge
        have hjk : j ≤ k := by omega
        have := alpha_mono hjk y (n := n) (S := S)
        omega
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk.1, hkj⟩, rfl⟩
    have hcard_x : j ≤ ((I_alpha n a S x).filter (· ≤ M)).card := by
      have h1 := Finset.card_le_card hsub_x
      rw [Finset.card_image_of_injective _ (alpha_add_injective n S x), Nat.card_Icc] at h1
      omega
    have hcard_y : ((I_alpha n a S y).filter (· ≤ M)).card ≤ j - 1 := by
      have h1 := Finset.card_le_card hsub_y
      have h2 : ((Finset.Icc 1 (j - 1)).image (fun k => alpha n S k y + k)).card ≤
          (Finset.Icc 1 (j - 1)).card := Finset.card_image_le
      rw [Nat.card_Icc] at h2
      omega
    rw [heq] at hcard_x
    omega
  refine ⟨hn_le, ?_⟩
  have hstep1 : alpha n S j x < dMinus n S x y := hstep.1
  omega

/-- If `¬ HasCap a S` and `cPlus n S x y = a - 1`, then for every `w ∈ S` with `w 0 < x 0`,
`IsCup3 w x y` holds. -/
lemma isCup3_of_cPlus_eq {n a : ℕ} (hn : 2 ≤ n) (ha : 3 ≤ a) {S : Finset ℝ²}
    (hnt : NonTrilinear (S : Set ℝ²)) (hcap : ¬ HasCap a S)
    {w x y : ℝ²} (hw : w ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (hwx : w 0 < x 0) (hxy : x 0 < y 0) (hc : cPlus n S x y = a - 1) :
    IsCup3 w x y := by
  rcases isCap3_or_isCup3_of_nonTrilinear hnt hw hx hy hwx hxy with hcap3 | hcup3
  · exfalso
    have hcap_xy := hasCapFrom_cPlus hn hx hy hxy
    rw [hc] at hcap_xy
    rcases hasCapFrom_cons hw hwx hcap3 hcap_xy with ⟨_, P, hP_mem, hP_cap, _, _⟩
    have hge : a ≤ a - 1 + 1 := by omega
    exact hcap (hasCap_of_le hge ⟨P, hP_mem, hP_cap⟩)
  · exact hcup3

/-- If `¬ HasCup b S` and `dMinus n S w x = b - 1`, then for every `z ∈ S` with `x 0 < z 0`,
`IsCap3 w x z` holds. -/
lemma isCap3_of_dMinus_eq {n b : ℕ} (hn : 2 ≤ n) (hb : 3 ≤ b) {S : Finset ℝ²}
    (hnt : NonTrilinear (S : Set ℝ²)) (hcup : ¬ HasCup b S)
    {w x z : ℝ²} (hw : w ∈ S) (hx : x ∈ S) (hz : z ∈ S)
    (hwx : w 0 < x 0) (hxz : x 0 < z 0) (hd : dMinus n S w x = b - 1) :
    IsCap3 w x z := by
  rcases isCap3_or_isCup3_of_nonTrilinear hnt hw hx hz hwx hxz with hcap3 | hcup3
  · exact hcap3
  · exfalso
    have hcup_wx := hasCupTo_dMinus hn hw hx hwx
    rw [hd] at hcup_wx
    rcases hasCupTo_snoc hz hxz hcup3 hcup_wx with ⟨_, Q, hQ_mem, hQ_cup, _, _⟩
    have hge : b ≤ b - 1 + 1 := by omega
    exact hcup (hasCup_of_le hge ⟨Q, hQ_mem, hQ_cup⟩)

/-- If `cPlus n S x y = a - 1`, then `alpha n S (a - 2) x + 1 ≤ dMinus n S x y`. -/
lemma alpha_add_one_le_dMinus_of_cPlus_eq {n a b : ℕ} (hn : 3 ≤ n) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hbn : b ≤ n) {S : Finset ℝ²}
    (hnt : NonTrilinear (S : Set ℝ²)) (hcap : ¬ HasCap a S) (hcup : ¬ HasCup b S)
    {x y : ℝ²} (hx : x ∈ S) (hy : y ∈ S) (hxy : x 0 < y 0) (hc : cPlus n S x y = a - 1) :
    alpha n S (a - 2) x + 1 ≤ dMinus n S x y := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hd_xy : 2 ≤ dMinus n S x y := dMinus_ge_two hn2 S x y
  suffices h : alpha n S (a - 2) x < dMinus n S x y by omega
  unfold alpha
  rw [sup_lt_iff]
  refine ⟨by omega, ?_⟩
  have hbot : (⊥ : ℕ) < dMinus n S x y := by change 0 < dMinus n S x y; omega
  rw [Finset.sup_lt_iff hbot]
  intro w hw
  rw [Finset.mem_filter] at hw
  rcases hw with ⟨hwS, hwx, _⟩
  have hcup3 := isCup3_of_cPlus_eq hn2 ha hnt hcap hwS hx hy hwx hxy hc
  have hcup_wx := hasCupTo_dMinus hn2 hwS hx hwx
  have hcup_xy := hasCupTo_snoc hy hxy hcup3 hcup_wx
  have hd_w_ge : 2 ≤ dMinus n S w x := dMinus_ge_two hn2 S w x
  have hd_w_le : dMinus n S w x ≤ b - 1 := dMinus_lt_of_not_hasCup hb hcup w x
  have hle := le_dMinus_of_hasCupTo (n := n) hcup_xy (by omega) (by omega)
  omega

/-- `B_rise n a S`: the points `y ∈ S` where `alpha n S (a - 3) y < alpha n S (a - 2) y`. -/
noncomputable def B_rise (n a : ℕ) (S : Finset ℝ²) : Finset ℝ² :=
  by classical exact S.filter (fun y => alpha n S (a - 3) y < alpha n S (a - 2) y)

/-- No `(b - 1)`-cup can be contained in `B_rise n a S`. -/
lemma not_hasCup_pred_of_subset_B_rise {n a b : ℕ} (hn : 3 ≤ n) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hbn : b ≤ n) {S B : Finset ℝ²}
    (hnt : NonTrilinear (S : Set ℝ²)) (hcap : ¬ HasCap a S) (hcup : ¬ HasCup b S)
    (hB : B ⊆ B_rise n a S) :
    ¬ HasCup (b - 1) B := by
  classical
  rintro ⟨Q, hQ_mem, hQ_cup⟩
  have hQ_rise : ∀ i : Fin (b - 1), Q i ∈ B_rise n a S := fun i => hB (hQ_mem i)
  have hQ_S : ∀ i : Fin (b - 1), Q i ∈ S := by
    intro i
    have hi := hQ_rise i
    unfold B_rise at hi
    exact (Finset.mem_filter.mp hi).1
  have hind : ∀ (m : ℕ) (hm : m < b - 1), m + 2 ≤ alpha n S (a - 2) (Q ⟨m, hm⟩) := by
    intro m
    induction' m with m ih
    · intro hm
      have h0 := hQ_rise ⟨0, hm⟩
      unfold B_rise at h0
      have hlt := (Finset.mem_filter.mp h0).2
      have hge1 := alpha_ge_one n S (a - 3) (Q ⟨0, hm⟩)
      omega
    · intro hm
      set x := Q ⟨m, by omega⟩
      set y := Q ⟨m + 1, hm⟩
      have ih_m : m + 2 ≤ alpha n S (a - 2) x := ih (by omega)
      have hxS : x ∈ S := hQ_S ⟨m, by omega⟩
      have hyS : y ∈ S := hQ_S ⟨m + 1, hm⟩
      have hxy : x 0 < y 0 := hQ_cup.1 (Fin.mk_lt_mk.mpr (by omega))
      have hcup_pre : HasCupTo S x y (m + 2) := by
        refine ⟨by omega, fun j : Fin (m + 2) => Q ⟨j.val, by omega⟩,
          fun j => hQ_S ⟨j.val, by omega⟩, ?_, rfl, rfl⟩
        refine ⟨fun {i j} hij => hQ_cup.1 (Fin.mk_lt_mk.mpr hij), fun j hj => ?_⟩
        exact hQ_cup.2 j (by omega)
      have hd_ge : m + 2 ≤ dMinus n S x y :=
        le_dMinus_of_hasCupTo (n := n) hcup_pre (by omega) (by omega)
      have hc_le : cPlus n S x y ≤ a - 1 := cPlus_lt_of_not_hasCap ha hcap x y
      have hy_rise : alpha n S (a - 3) y < alpha n S (a - 2) y :=
        (Finset.mem_filter.mp (hQ_rise ⟨m + 1, hm⟩)).2
      change m + 1 + 2 ≤ alpha n S (a - 2) y
      by_cases hcs : cPlus n S x y - 1 ≤ a - 3
      · have hd_le : dMinus n S x y ≤ alpha n S (a - 3) y := by
          unfold alpha
          apply le_trans _ le_sup_right
          have hx_mem : x ∈ S.filter (fun w => w 0 < y 0 ∧ cPlus n S w y - 1 ≤ a - 3) :=
            Finset.mem_filter.mpr ⟨hxS, hxy, hcs⟩
          exact Finset.le_sup (f := fun w => dMinus n S w y) hx_mem
        omega
      · have hc_eq : cPlus n S x y = a - 1 := by omega
        have hstep_eq := alpha_add_one_le_dMinus_of_cPlus_eq hn ha hb hbn hnt hcap hcup hxS hyS hxy hc_eq
        have hd_le : dMinus n S x y ≤ alpha n S (a - 2) y := by
          unfold alpha
          apply le_trans _ le_sup_right
          have hx_mem : x ∈ S.filter (fun w => w 0 < y 0 ∧ cPlus n S w y - 1 ≤ a - 2) :=
            Finset.mem_filter.mpr ⟨hxS, hxy, by omega⟩
          exact Finset.le_sup (f := fun w => dMinus n S w y) hx_mem
        omega
  have hlast := hind (b - 2) (by omega)
  have hle_b := alpha_le_of_not_hasCup (n := n) hb hcup (a - 2) (Q ⟨b - 2, by omega⟩)
  omega

/-- `delta_I_alpha n a S`: the fiber minima of `I_alpha n a S` in `S`. -/
noncomputable def delta_I_alpha (n a : ℕ) (S : Finset ℝ²) : Finset ℝ² :=
  by classical exact S.filter (fun x => ∀ w ∈ S, w 0 < x 0 → I_alpha n a S w ≠ I_alpha n a S x)

/-- `B_I_alpha n a S`: the non-minimal fiber elements of `I_alpha n a S` in `S`. -/
noncomputable def B_I_alpha (n a : ℕ) (S : Finset ℝ²) : Finset ℝ² :=
  by classical exact S \ delta_I_alpha n a S

lemma injOn_I_alpha_delta {n a : ℕ} {S : Finset ℝ²}
    (hstrict : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 ≠ q 0) :
    Set.InjOn (I_alpha n a S) (delta_I_alpha n a S) := by
  classical
  intro x hx y hy heq
  rw [Finset.mem_coe, delta_I_alpha, Finset.mem_filter] at hx hy
  by_contra hne
  rcases lt_or_gt_of_ne (hstrict x hx.1 y hy.1 hne) with hlt | hgt
  · exact hy.2 x hx.1 hlt heq
  · exact hx.2 y hy.1 hgt heq.symm

lemma card_delta_I_alpha_le {n a : ℕ} (hn : 2 ≤ n) {S : Finset ℝ²}
    (hstrict : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 ≠ q 0) :
    (delta_I_alpha n a S).card ≤ 2 ^ (n - 2) := by
  classical
  have hle : (delta_I_alpha n a S).card ≤ ((Finset.Icc 2 (n - 1)).powerset).card := by
    apply Finset.card_le_card_of_injOn (I_alpha n a S)
    · intro x _
      rw [Finset.mem_coe, Finset.mem_powerset]
      exact I_alpha_subset n a S x
    · exact injOn_I_alpha_delta hstrict
  rw [Finset.card_powerset, Nat.card_Icc] at hle
  have hcard : n - 1 + 1 - 2 = n - 2 := by omega
  rwa [hcard] at hle

/-- Every point `x ∈ upperPts S` has `alpha n S 1 x = 1`. -/
lemma alpha_one_eq_one_of_mem_upperPts {n : ℕ} (hn : 3 ≤ n) {S : Finset ℝ²} {x : ℝ²}
    (hx : x ∈ upperPts S) :
    alpha n S 1 x = 1 := by
  classical
  apply le_antisymm _ (alpha_ge_one n S 1 x)
  unfold alpha
  rw [sup_le_iff]
  refine ⟨le_rfl, ?_⟩
  rw [Finset.sup_le_iff]
  intro w hw
  rw [Finset.mem_filter] at hw
  rcases hw with ⟨hwS, hwx, hcw⟩
  unfold upperPts at hx
  rw [Finset.mem_filter] at hx
  rcases hx with ⟨hxS, hx_cap⟩
  obtain ⟨z, hzS, hxz, hcap3⟩ := hx_cap w hwS hwx
  have hcap_wxz : HasCapFrom S w x 3 := by
    refine ⟨by omega, ![w, x, z], ?_, isCapChain_three hwx hxz hcap3, rfl, rfl⟩
    intro i; fin_cases i <;> assumption
  have hge3 := le_cPlus_of_hasCapFrom (n := n) hcap_wxz (by omega) hn
  omega

/-- Every point `x ∈ lowerPts S` has `2 ≤ alpha n S 1 x`. -/
lemma two_le_alpha_one_of_mem_lowerPts {n : ℕ} (hn : 2 ≤ n) {S : Finset ℝ²} {x : ℝ²}
    (hx : x ∈ lowerPts S) :
    2 ≤ alpha n S 1 x := by
  classical
  unfold lowerPts upperPts at hx
  rw [Finset.mem_sdiff, Finset.mem_filter] at hx
  have hxS : x ∈ S := hx.1
  have hnot : ¬ ∀ w ∈ S, w 0 < x 0 → ∃ z ∈ S, x 0 < z 0 ∧ IsCap3 w x z :=
    fun hall => hx.2 ⟨hxS, hall⟩
  push Not at hnot
  obtain ⟨w, hwS, hwx, hno_cap⟩ := hnot
  have hcw : cPlus n S w x ≤ 2 := by
    unfold cPlus
    rw [Finset.sup_le_iff]
    intro r hr
    rw [Finset.mem_Icc] at hr
    split_ifs with hcap
    · rcases eq_or_lt_of_le hr.1 with rfl | hgt
      · omega
      · exfalso
        rcases hcap with ⟨_, P, hP_mem, hP_cap, hP0, hP1⟩
        have hzS : P ⟨2, by omega⟩ ∈ S := hP_mem ⟨2, by omega⟩
        have hxz : x 0 < P ⟨2, by omega⟩ 0 := by
          rw [← hP1]
          exact hP_cap.1 (Fin.mk_lt_mk.mpr (by omega))
        have hcap3 : IsCap3 w x (P ⟨2, by omega⟩) := by
          rw [← hP0, ← hP1]
          exact hP_cap.2 0 (by omega)
        exact hno_cap (P ⟨2, by omega⟩) hzS hxz hcap3
    · omega
  unfold alpha
  apply le_trans (dMinus_ge_two hn S w x)
  apply le_trans _ le_sup_right
  have hw_mem : w ∈ S.filter (fun w => w 0 < x 0 ∧ cPlus n S w x - 1 ≤ 1) :=
    Finset.mem_filter.mpr ⟨hwS, hwx, by omega⟩
  exact Finset.le_sup (f := fun w => dMinus n S w x) hw_mem

/-- For any `m`, the level set `R_m = S.filter (fun x => alpha n S 1 x = m)` contains no
`(a - 1)`-cap whenever `S` has no `a`-cap and no weak `n`-gon. -/
lemma not_hasCap_pred_of_subset_alpha_one_eq {n a m : ℕ} (hn : 3 ≤ n) (ha : 3 ≤ a)
    {S R : Finset ℝ²} (hnt : NonTrilinear (S : Set ℝ²))
    (hno : ¬ HasWeakNGon n S) (hcap : ¬ HasCap a S)
    (hR : ∀ x ∈ R, x ∈ S ∧ alpha n S 1 x = m) :
    ¬ HasCap (a - 1) R := by
  classical
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 3 := ⟨a - 3, by omega⟩
  rintro ⟨P, hP_mem, hP_cap⟩
  set x := P ⟨a', by omega⟩
  set y := P ⟨a' + 1, by omega⟩
  obtain ⟨hxS, hx_al⟩ := hR x (hP_mem ⟨a', by omega⟩)
  obtain ⟨hyS, hy_al⟩ := hR y (hP_mem ⟨a' + 1, by omega⟩)
  have hxy : x 0 < y 0 := hP_cap.1 (Fin.mk_lt_mk.mpr (by omega))
  have hstep := alpha_step hn hnt hno hxS hyS hxy
  have hlt : alpha n S (cPlus n S x y - 1) x < alpha n S (cPlus n S x y - 1) y :=
    lt_of_lt_of_le hstep.1 hstep.2
  have hc_ge2 : 2 ≤ cPlus n S x y := cPlus_ge_two (by omega) S x y
  have hc_ge3 : 3 ≤ cPlus n S x y := by
    by_contra hlt3
    have hc1 : cPlus n S x y - 1 = 1 := by omega
    rw [hc1, hx_al, hy_al] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨_, Q, hQ_mem, hQ_cap, hQ0, hQ1⟩ := hasCapFrom_cPlus (n := n) (by omega) hxS hyS hxy
  set z := Q ⟨2, by omega⟩
  have hzS : z ∈ S := hQ_mem ⟨2, by omega⟩
  have hyz : y 0 < z 0 := by
    rw [← hQ1]
    exact hQ_cap.1 (Fin.mk_lt_mk.mpr (by omega))
  have hcap3 : IsCap3 x y z := by
    have h012 := hQ_cap.2 0 (by omega)
    rwa [hQ0, hQ1] at h012
  refine hcap ⟨snocChain P z, ?_, isCapChain_snoc hyz hcap3 hP_cap⟩
  intro i
  dsimp [snocChain]
  split_ifs with hi
  · exact (hR (P _) (hP_mem _)).1
  · exact hzS

/-- For any `2 ≤ m ≤ b - 1`, any subset `R ⊆ S` with `∀ x ∈ R, m ≤ alpha n S 1 x`
satisfies `¬ HasCup (b + 1 - m) R` whenever `S` has no `b`-cup. -/
lemma not_hasCup_of_subset_alpha_one_ge {n b m : ℕ} (hn : 3 ≤ n) (hb : 3 ≤ b)
    (hm2 : 2 ≤ m) (hmb : m ≤ b - 1)
    {S R : Finset ℝ²} (hnt : NonTrilinear (S : Set ℝ²)) (hcup : ¬ HasCup b S)
    (hR : ∀ x ∈ R, x ∈ S ∧ m ≤ alpha n S 1 x) :
    ¬ HasCup (b + 1 - m) R := by
  classical
  rintro ⟨Q, hQ_mem, hQ_cup⟩
  have hQ_S : ∀ j : Fin (b + 1 - m), Q j ∈ S := fun j => (hR (Q j) (hQ_mem j)).1
  set x := Q ⟨0, by omega⟩
  set y := Q ⟨1, by omega⟩
  obtain ⟨hxS, hx_al⟩ := hR x (hQ_mem ⟨0, by omega⟩)
  have hyS : y ∈ S := hQ_S ⟨1, by omega⟩
  have hxy : x 0 < y 0 := hQ_cup.1 (Fin.mk_lt_mk.mpr (by omega))
  unfold alpha at hx_al
  have hsup_ge : m ≤ (S.filter (fun w => w 0 < x 0 ∧ cPlus n S w x - 1 ≤ 1)).sup
      (fun w => dMinus n S w x) := by omega
  have hne : (S.filter (fun w => w 0 < x 0 ∧ cPlus n S w x - 1 ≤ 1)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hsup_ge
    change m ≤ 0 at hsup_ge
    omega
  obtain ⟨w, hw_mem, hw_eq⟩ := Finset.exists_mem_eq_sup _ hne (fun w => dMinus n S w x)
  rw [hw_eq] at hsup_ge
  rw [Finset.mem_filter] at hw_mem
  rcases hw_mem with ⟨hwS, hwx, hcw⟩
  have hcup3_wxy : IsCup3 w x y := by
    rcases isCap3_or_isCup3_of_nonTrilinear hnt hwS hxS hyS hwx hxy with hcap3 | hcup3
    · exfalso
      have hcap_wxy : HasCapFrom S w x 3 := by
        refine ⟨by omega, ![w, x, y], ?_, isCapChain_three hwx hxy hcap3, rfl, rfl⟩
        intro i; fin_cases i <;> assumption
      have hge3 := le_cPlus_of_hasCapFrom (n := n) hcap_wxy (by omega) hn
      omega
    · exact hcup3
  have hcup_wx := hasCupTo_dMinus (n := n) (by omega) hwS hxS hwx
  set d := dMinus n S w x
  have hind : ∀ (k : ℕ) (hk : k + 1 < b + 1 - m),
      HasCupTo S (Q ⟨k, by omega⟩) (Q ⟨k + 1, hk⟩) (d + k + 1) := by
    intro k
    induction' k with k ih
    · intro hk
      exact hasCupTo_snoc hyS hxy hcup3_wxy hcup_wx
    · intro hk
      have ih_k := ih (by omega)
      have hzS : Q ⟨k + 2, hk⟩ ∈ S := hQ_S ⟨k + 2, hk⟩
      have hlt_k : Q ⟨k + 1, by omega⟩ 0 < Q ⟨k + 2, hk⟩ 0 :=
        hQ_cup.1 (Fin.mk_lt_mk.mpr (by omega))
      have hcup3_k : IsCup3 (Q ⟨k, by omega⟩) (Q ⟨k + 1, by omega⟩) (Q ⟨k + 2, hk⟩) :=
        hQ_cup.2 k hk
      exact hasCupTo_snoc hzS hlt_k hcup3_k ih_k
  rcases hind (b - 1 - m) (by omega) with ⟨_, P_end, hP_end_mem, hP_end_cup, _, _⟩
  exact hcup (hasCup_of_le (by omega) ⟨P_end, hP_end_mem, hP_end_cup⟩)

/-- For any `d` with `2 ≤ d ≤ n`, any subset `L ⊆ S` with `∀ x ∈ L, alpha n S (a - 2) x < d`
satisfies `¬ HasCup d L` whenever `S` has no `a`-cap. -/
lemma not_hasCup_of_subset_alpha_lt {n a d : ℕ} (ha : 3 ≤ a) (hd2 : 2 ≤ d) (hdn : d ≤ n)
    {S L : Finset ℝ²} (hcap : ¬ HasCap a S)
    (hL : ∀ x ∈ L, x ∈ S ∧ alpha n S (a - 2) x < d) :
    ¬ HasCup d L := by
  classical
  rintro ⟨Q, hQ_mem, hQ_cup⟩
  have hQ_S : ∀ j : Fin d, Q j ∈ S := fun j => (hL (Q j) (hQ_mem j)).1
  set w := Q ⟨d - 2, by omega⟩
  set x := Q ⟨d - 1, by omega⟩
  have hwS : w ∈ S := hQ_S ⟨d - 2, by omega⟩
  obtain ⟨hxS, hx_lt⟩ := hL x (hQ_mem ⟨d - 1, by omega⟩)
  have hwx : w 0 < x 0 := hQ_cup.1 (Fin.mk_lt_mk.mpr (by omega))
  have hcup_wx : HasCupTo S w x d := ⟨hd2, Q, hQ_S, hQ_cup, rfl, rfl⟩
  have hd_le : d ≤ dMinus n S w x := le_dMinus_of_hasCupTo (n := n) hcup_wx hd2 hdn
  have hc_le : cPlus n S w x ≤ a - 1 := cPlus_lt_of_not_hasCap ha hcap w x
  have hd_al : dMinus n S w x ≤ alpha n S (a - 2) x := by
    unfold alpha
    apply le_trans _ le_sup_right
    have hw_mem : w ∈ S.filter (fun u => u 0 < x 0 ∧ cPlus n S u x - 1 ≤ a - 2) :=
      Finset.mem_filter.mpr ⟨hwS, hwx, by omega⟩
    exact Finset.le_sup (f := fun u => dMinus n S u x) hw_mem
  omega

/-- The low-cup subset `S_low = {x ∈ S : alpha n S (a - 2) x ≤ n + 1 - a}` has cardinality at most
`(n - 2).choose (a - 2)` whenever `3 ≤ a ≤ n` and `S` has no `a`-cap. -/
lemma card_le_choose_of_subset_S_low {n a : ℕ} (ha : 3 ≤ a) (han : a ≤ n)
    {S L : Finset ℝ²}
    (hstrict : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 ≠ q 0)
    (hnt : NonTrilinear (S : Set ℝ²))
    (hcap : ¬ HasCap a S)
    (hL : ∀ x ∈ L, x ∈ S ∧ alpha n S (a - 2) x ≤ n + 1 - a) :
    L.card ≤ (n - 2).choose (a - 2) := by
  have hL_sub : L ⊆ S := fun x hx => (hL x hx).1
  have hL_strict : ∀ p ∈ L, ∀ q ∈ L, p ≠ q → p 0 ≠ q 0 :=
    fun p hp q hq => hstrict p (hL_sub hp) q (hL_sub hq)
  have hL_nt : NonTrilinear (L : Set ℝ²) := hnt.mono (Finset.coe_subset.mpr hL_sub)
  have hL_cap : ¬ HasCap a L := fun h => hcap (hasCap_mono hL_sub h)
  have hL_cup : ¬ HasCup (n + 2 - a) L := by
    apply not_hasCup_of_subset_alpha_lt (n := n) ha (by omega) (by omega) hcap
    intro x hx
    obtain ⟨hxS, hle⟩ := hL x hx
    exact ⟨hxS, by omega⟩
  have hcard := card_le_choose_of_not_hasCap_of_not_hasCup
    (a + (n + 2 - a)) a (n + 2 - a) rfl (by omega) (by omega) L hL_strict hL_nt hL_cap hL_cup
  have hEq : a + (n + 2 - a) - 4 = n - 2 := by omega
  rwa [hEq] at hcard

/-- For any `k ≥ 1` with `k + 2 ≤ n` and `3 ≤ b`, any subset `C ⊆ S` with
`∀ x ∈ C, alpha n S k x = b - 1` satisfies `¬ HasCap (k + 1) C` whenever `S` has no `b`-cup. -/
lemma not_hasCap_of_subset_alpha_eq {n k b : ℕ} (hb : 3 ≤ b) (hk1 : 1 ≤ k) (hkn : k + 2 ≤ n)
    {S C : Finset ℝ²} (hnt : NonTrilinear (S : Set ℝ²)) (hcup : ¬ HasCup b S)
    (hC : ∀ x ∈ C, x ∈ S ∧ alpha n S k x = b - 1) :
    ¬ HasCap (k + 1) C := by
  classical
  rintro ⟨P, hP_mem, hP_cap⟩
  have hP_S : ∀ j : Fin (k + 1), P j ∈ S := fun j => (hC (P j) (hP_mem j)).1
  set x := P ⟨0, by omega⟩
  set z := P ⟨1, by omega⟩
  obtain ⟨hxS, hx_eq⟩ := hC x (hP_mem ⟨0, by omega⟩)
  have hzS : z ∈ S := hP_S ⟨1, by omega⟩
  have hxz : x 0 < z 0 := hP_cap.1 (Fin.mk_lt_mk.mpr (by omega))
  have hw_ex : ∃ w ∈ S.filter (fun u => u 0 < x 0 ∧ cPlus n S u x - 1 ≤ k),
      b - 1 ≤ dMinus n S w x := by
    by_contra! hlt
    have hsup : (S.filter (fun u => u 0 < x 0 ∧ cPlus n S u x - 1 ≤ k)).sup
        (fun u => dMinus n S u x) ≤ b - 2 := by
      rw [Finset.sup_le_iff]
      intro u hu
      have := hlt u hu
      omega
    have hal_le : alpha n S k x ≤ b - 2 := by
      unfold alpha
      exact sup_le (by omega) hsup
    omega
  rcases hw_ex with ⟨w, hw_mem, hd_ge⟩
  rw [Finset.mem_filter] at hw_mem
  rcases hw_mem with ⟨hwS, hwx, hc_wx⟩
  have hd_le : dMinus n S w x ≤ b - 1 := dMinus_lt_of_not_hasCup hb hcup w x
  have hd_eq : dMinus n S w x = b - 1 := by omega
  have hcap3 : IsCap3 w x z :=
    isCap3_of_dMinus_eq (by omega) hb hnt hcup hwS hxS hzS hwx hxz hd_eq
  have hcap_xz : HasCapFrom S x z (k + 1) := ⟨by omega, P, hP_S, hP_cap, rfl, rfl⟩
  have hcap_wx : HasCapFrom S w x (k + 2) := hasCapFrom_cons hwS hwx hcap3 hcap_xz
  have hc_ge : k + 2 ≤ cPlus n S w x := le_cPlus_of_hasCapFrom (n := n) hcap_wx (by omega) hkn
  omega

/-- The ceiling subset `S_ceil = {x ∈ S : alpha n S (n + 1 - b) x = b - 1}` has cardinality at most
`(n - 2).choose (n - b)` whenever `3 ≤ b ≤ n` and `S` has no `b`-cup. -/
lemma card_le_choose_of_subset_S_ceil {n b : ℕ} (hb : 3 ≤ b) (hbn : b ≤ n)
    {S C : Finset ℝ²}
    (hstrict : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 ≠ q 0)
    (hnt : NonTrilinear (S : Set ℝ²))
    (hcup : ¬ HasCup b S)
    (hC : ∀ x ∈ C, x ∈ S ∧ alpha n S (n + 1 - b) x = b - 1) :
    C.card ≤ (n - 2).choose (n - b) := by
  have hC_sub : C ⊆ S := fun x hx => (hC x hx).1
  have hC_strict : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → p 0 ≠ q 0 :=
    fun p hp q hq => hstrict p (hC_sub hp) q (hC_sub hq)
  have hC_nt : NonTrilinear (C : Set ℝ²) := hnt.mono (Finset.coe_subset.mpr hC_sub)
  have hC_cup : ¬ HasCup b C := fun h => hcup (hasCup_mono hC_sub h)
  have hC_cap : ¬ HasCap (n + 2 - b) C := by
    have h := not_hasCap_of_subset_alpha_eq (n := n) (k := n + 1 - b) hb (by omega) (by omega)
      hnt hcup hC
    have hEq : n + 1 - b + 1 = n + 2 - b := by omega
    rwa [hEq] at h
  have hcard := card_le_choose_of_not_hasCap_of_not_hasCup
    ((n + 2 - b) + b) (n + 2 - b) b rfl (by omega) (by omega) C hC_strict hC_nt hC_cap hC_cup
  have hEq1 : (n + 2 - b) + b - 4 = n - 2 := by omega
  have hEq2 : n + 2 - b - 2 = n - b := by omega
  rwa [hEq1, hEq2] at hcard

/-- If `n + 2 - a ≤ alpha n S (a - 2) x` (`3 ≤ a`), then the `(a - 2)`-th coordinate is filtered
out of `I_alpha n a S x`, so `I_alpha n a S x = I_alpha n (a - 1) S x`. -/
lemma I_alpha_eq_pred_of_ge {n a : ℕ} (ha : 3 ≤ a) (S : Finset ℝ²) (x : ℝ²)
    (hge : n + 2 - a ≤ alpha n S (a - 2) x) :
    I_alpha n a S x = I_alpha n (a - 1) S x := by
  classical
  ext m
  simp only [I_alpha, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨k, ⟨hk1, hka⟩, rfl⟩, hmn⟩
    refine ⟨⟨k, ⟨hk1, ?_⟩, rfl⟩, hmn⟩
    by_contra hgt
    have hkeq : k = a - 2 := by omega
    subst hkeq
    omega
  · rintro ⟨⟨k, ⟨hk1, hka⟩, rfl⟩, hmn⟩
    exact ⟨⟨k, ⟨hk1, by omega⟩, rfl⟩, hmn⟩

/-- If `alpha n S (a - 2) x ≤ n + 1 - a` (`2 ≤ a ≤ n`), then `(I_alpha n a S x).card = a - 2`. -/
lemma card_I_alpha_eq_of_le {n a : ℕ} (ha : 2 ≤ a) (han : a ≤ n) (S : Finset ℝ²) (x : ℝ²)
    (hle : alpha n S (a - 2) x ≤ n + 1 - a) :
    (I_alpha n a S x).card = a - 2 := by
  classical
  have hfilter : I_alpha n a S x =
      (Finset.Icc 1 (a - 2)).image (fun k => alpha n S k x + k) := by
    unfold I_alpha
    rw [Finset.filter_eq_self]
    intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    have hmono := alpha_mono hk.2 x (n := n) (S := S)
    omega
  rw [hfilter, Finset.card_image_of_injective _ (alpha_add_injective n S x), Nat.card_Icc]
  omega

/-- Every collision of `I_alpha n a S` occurs in the high-cup set and is therefore also a collision
of `I_alpha n (a - 1) S`, i.e., `B_I_alpha n a S ⊆ B_I_alpha n (a - 1) S`. -/
lemma B_I_alpha_subset_pred {n a : ℕ} (hn : 3 ≤ n) (ha : 3 ≤ a) (han : a ≤ n) {S : Finset ℝ²}
    (hnt : NonTrilinear (S : Set ℝ²)) (hno : ¬ HasWeakNGon n S) (hcap : ¬ HasCap a S) :
    B_I_alpha n a S ⊆ B_I_alpha n (a - 1) S := by
  classical
  intro y hy
  simp only [B_I_alpha, delta_I_alpha, Finset.mem_sdiff, Finset.mem_filter, not_and, not_forall,
    not_not] at hy ⊢
  rcases hy with ⟨hyS, hcoll⟩
  obtain ⟨x, hxS, hxy, heq⟩ := hcoll hyS
  refine ⟨hyS, fun _ => ⟨x, hxS, hxy, ?_⟩⟩
  have hc_ge : 2 ≤ cPlus n S x y := cPlus_ge_two (by omega) S x y
  have hc_le : cPlus n S x y ≤ a - 1 := cPlus_lt_of_not_hasCap ha hcap x y
  have hja : cPlus n S x y - 1 ≤ a - 2 := by omega
  have hle_al := (le_alpha_add_of_I_alpha_eq hn ha hnt hno hcap hxS hyS hxy heq).1
  have hstep := (alpha_step hn hnt hno hxS hyS hxy).1
  have hstep2 := (alpha_step hn hnt hno hxS hyS hxy).2
  have hmono_x := alpha_mono hja x (n := n) (S := S)
  have hmono_y := alpha_mono hja y (n := n) (S := S)
  have hx_ge : n + 2 - a ≤ alpha n S (a - 2) x := by omega
  have hy_ge : n + 2 - a ≤ alpha n S (a - 2) y := by omega
  rw [← I_alpha_eq_pred_of_ge ha S x hx_ge, ← I_alpha_eq_pred_of_ge ha S y hy_ge]
  exact heq

/-- For `a = 3`, `I_alpha n 3 S` has no collisions whenever `S` has no weak `n`-gon and no `3`-cap,
i.e., `B_I_alpha n 3 S = ∅`. -/
lemma B_I_alpha_three_eq_empty {n : ℕ} (hn : 3 ≤ n) {S : Finset ℝ²}
    (hnt : NonTrilinear (S : Set ℝ²)) (hno : ¬ HasWeakNGon n S) (hcap : ¬ HasCap 3 S) :
    B_I_alpha n 3 S = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro y hy
  simp only [B_I_alpha, delta_I_alpha, Finset.mem_sdiff, Finset.mem_filter, not_and, not_forall,
    not_not] at hy
  rcases hy with ⟨hyS, hcoll⟩
  obtain ⟨x, hxS, hxy, heq⟩ := hcoll hyS
  have hc_ge : 2 ≤ cPlus n S x y := cPlus_ge_two (by omega) S x y
  have hc_le : cPlus n S x y ≤ 2 := cPlus_lt_of_not_hasCap (by omega) hcap x y
  have hle_al := (le_alpha_add_of_I_alpha_eq hn (by omega) hnt hno hcap hxS hyS hxy heq).2
  have hd_le : dMinus n S x y ≤ n - 1 := dMinus_lt_n_of_not_hasWeakNGon hn hno x y
  omega

/-- Whenever `a + b ≤ n + 3` (`3 ≤ a`, `3 ≤ b`), `I_alpha n a S` has zero collisions (`B_I_alpha n a S = ∅`)
on any weak `n`-gon-free set `S` with no `a`-cap and no `b`-cup. -/
lemma B_I_alpha_eq_empty_of_add_le {n a b : ℕ} (hn : 3 ≤ n) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hab : a + b ≤ n + 3) {S : Finset ℝ²}
    (hnt : NonTrilinear (S : Set ℝ²)) (hno : ¬ HasWeakNGon n S)
    (hcap : ¬ HasCap a S) (hcup : ¬ HasCup b S) :
    B_I_alpha n a S = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro y hy
  simp only [B_I_alpha, delta_I_alpha, Finset.mem_sdiff, Finset.mem_filter, not_and, not_forall,
    not_not] at hy
  rcases hy with ⟨hyS, hcoll⟩
  obtain ⟨x, hxS, hxy, heq⟩ := hcoll hyS
  have hc_le : cPlus n S x y ≤ a - 1 := cPlus_lt_of_not_hasCap ha hcap x y
  have hd_le : dMinus n S x y ≤ b - 1 := dMinus_lt_of_not_hasCup hb hcup x y
  have hle_al := (le_alpha_add_of_I_alpha_eq hn ha hnt hno hcap hxS hyS hxy heq).2
  omega

/-- When `a + b = n + 4` (`3 ≤ a ≤ n`, `3 ≤ b ≤ n`), every `y ∈ B_I_alpha n a S` has a predecessor
`x ∈ S` (`x 0 < y 0`) with `I_alpha n a S x = I_alpha n a S y`, `cPlus n S x y = a - 1`,
`dMinus n S x y = b - 1`, and `alpha n S (a - 2) y = b - 1`. -/
lemma exists_eq_of_mem_B_I_alpha_of_add_eq {n a b : ℕ} (hn : 3 ≤ n) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hbn : b ≤ n) (hab : a + b = n + 4) {S : Finset ℝ²}
    (hnt : NonTrilinear (S : Set ℝ²)) (hno : ¬ HasWeakNGon n S)
    (hcap : ¬ HasCap a S) (hcup : ¬ HasCup b S)
    {y : ℝ²} (hy : y ∈ B_I_alpha n a S) :
    ∃ x ∈ S, x 0 < y 0 ∧ I_alpha n a S x = I_alpha n a S y ∧
      cPlus n S x y = a - 1 ∧ dMinus n S x y = b - 1 ∧ alpha n S (a - 2) y = b - 1 := by
  classical
  simp only [B_I_alpha, delta_I_alpha, Finset.mem_sdiff, Finset.mem_filter, not_and, not_forall,
    not_not] at hy
  rcases hy with ⟨hyS, hcoll⟩
  obtain ⟨x, hxS, hxy, heq⟩ := hcoll hyS
  have hc_le : cPlus n S x y ≤ a - 1 := cPlus_lt_of_not_hasCap ha hcap x y
  have hd_le : dMinus n S x y ≤ b - 1 := dMinus_lt_of_not_hasCup hb hcup x y
  have hle_al := (le_alpha_add_of_I_alpha_eq hn ha hnt hno hcap hxS hyS hxy heq).2
  have hc_eq : cPlus n S x y = a - 1 := by omega
  have hd_eq : dMinus n S x y = b - 1 := by omega
  have hstep2 := (alpha_step hn hnt hno hxS hyS hxy).2
  have hal_le : alpha n S (a - 2) y ≤ b - 1 := alpha_le_of_not_hasCup hb hcup (a - 2) y
  have hsub : cPlus n S x y - 1 = a - 2 := by omega
  refine ⟨x, hxS, hxy, heq, hc_eq, hd_eq, ?_⟩
  rw [hsub] at hstep2
  omega

/-- When `a + b = n + 4` (`3 ≤ a ≤ n`, `3 ≤ b ≤ n`), `B_I_alpha n a S` contains no `(a - 1)`-cap. -/
lemma not_hasCap_pred_B_I_alpha_of_add_eq {n a b : ℕ} (hn : 3 ≤ n) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (han : a ≤ n) (hbn : b ≤ n) (hab : a + b = n + 4) {S : Finset ℝ²}
    (hnt : NonTrilinear (S : Set ℝ²)) (hno : ¬ HasWeakNGon n S)
    (hcap : ¬ HasCap a S) (hcup : ¬ HasCup b S) :
    ¬ HasCap (a - 1) (B_I_alpha n a S) := by
  have h := not_hasCap_of_subset_alpha_eq (n := n) (k := a - 2) (b := b)
    (C := B_I_alpha n a S) hb (by omega) (by omega) hnt hcup ?_
  · have hEq : a - 2 + 1 = a - 1 := by omega
    rwa [hEq] at h
  · intro y hy
    obtain ⟨x, _, _, _, _, _, hy_al⟩ :=
      exists_eq_of_mem_B_I_alpha_of_add_eq hn ha hb hbn hab hnt hno hcap hcup hy
    have hyS : y ∈ S := by
      unfold B_I_alpha at hy
      exact (Finset.mem_sdiff.mp hy).1
    exact ⟨hyS, hy_al⟩

/-- When `a + b = n + 4` (`4 ≤ a ≤ n`, `3 ≤ b ≤ n`), every `y ∈ B_I_alpha n a S` satisfies
`alpha n S (a - 3) y ≤ b - 2`. -/
lemma alpha_sub_three_le_of_mem_B_I_alpha_of_add_eq {n a b : ℕ} (hn : 3 ≤ n) (ha : 4 ≤ a)
    (hb : 3 ≤ b) (han : a ≤ n) (hbn : b ≤ n) (hab : a + b = n + 4) {S : Finset ℝ²}
    (hnt : NonTrilinear (S : Set ℝ²)) (hno : ¬ HasWeakNGon n S)
    (hcap : ¬ HasCap a S) (hcup : ¬ HasCup b S)
    {y : ℝ²} (hy : y ∈ B_I_alpha n a S) :
    alpha n S (a - 3) y ≤ b - 2 := by
  classical
  have hyS : y ∈ S := (Finset.mem_sdiff.mp hy).1
  obtain ⟨x, hxS, hxy, heq, hc_eq, hd_eq, _⟩ :=
    exists_eq_of_mem_B_I_alpha_of_add_eq hn (by omega) hb hbn hab hnt hno hcap hcup hy
  have hal_x : alpha n S (a - 2) x + 1 ≤ dMinus n S x y :=
    alpha_add_one_le_dMinus_of_cPlus_eq hn (by omega) hb hbn hnt hcap hcup hxS hyS hxy hc_eq
  by_contra hgt
  have hsub_x : (Finset.Icc 1 (a - 3)).image (fun k => alpha n S k x + k) ⊆ I_alpha n a S x := by
    intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    have hmono := alpha_mono (show k ≤ a - 2 by omega) x (n := n) (S := S)
    unfold I_alpha
    rw [Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨k, Finset.mem_Icc.mpr ⟨hk.1, by omega⟩, rfl⟩, by omega⟩
  have hsub_y : I_alpha n a S y ⊆ (Finset.Icc 1 (a - 4)).image (fun k => alpha n S k y + k) := by
    intro m hm
    unfold I_alpha at hm
    rw [Finset.mem_filter, Finset.mem_image] at hm
    rcases hm with ⟨⟨k, hk, rfl⟩, hmn⟩
    rw [Finset.mem_Icc] at hk
    have hka : k ≤ a - 4 := by
      by_contra hge
      have hmono := alpha_mono (show a - 3 ≤ k by omega) y (n := n) (S := S)
      omega
    exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk.1, hka⟩, rfl⟩
  have hcard_x : a - 3 ≤ (I_alpha n a S x).card := by
    have h1 := Finset.card_le_card hsub_x
    rw [Finset.card_image_of_injective _ (alpha_add_injective n S x), Nat.card_Icc] at h1
    omega
  have hcard_y : (I_alpha n a S y).card ≤ a - 4 := by
    have h1 := Finset.card_le_card hsub_y
    have h2 : ((Finset.Icc 1 (a - 4)).image (fun k => alpha n S k y + k)).card ≤
        (Finset.Icc 1 (a - 4)).card := Finset.card_image_le
    rw [Nat.card_Icc] at h2
    omega
  rw [heq] at hcard_x
  omega

/-- When `a + b = n + 4` (`4 ≤ a ≤ n`, `4 ≤ b ≤ n`), `B_I_alpha n a S` contains no `(b - 1)`-cup. -/
lemma not_hasCup_pred_B_I_alpha_of_add_eq {n a b : ℕ} (hn : 3 ≤ n) (ha : 4 ≤ a) (_hb : 4 ≤ b)
    (han : a ≤ n) (hbn : b ≤ n) (hab : a + b = n + 4) {S : Finset ℝ²}
    (hnt : NonTrilinear (S : Set ℝ²)) (hno : ¬ HasWeakNGon n S)
    (hcap : ¬ HasCap a S) (hcup : ¬ HasCup b S) :
    ¬ HasCup (b - 1) (B_I_alpha n a S) := by
  classical
  rintro ⟨Q, hQ_mem, hQ_cup⟩
  have hQ_S : ∀ j : Fin (b - 1), Q j ∈ S :=
    fun j => (Finset.mem_sdiff.mp (hQ_mem j)).1
  set y1 := Q ⟨b - 3, by omega⟩
  set y2 := Q ⟨b - 2, by omega⟩
  have hy1_B : y1 ∈ B_I_alpha n a S := hQ_mem ⟨b - 3, by omega⟩
  have hy2_B : y2 ∈ B_I_alpha n a S := hQ_mem ⟨b - 2, by omega⟩
  have hy1_S : y1 ∈ S := hQ_S ⟨b - 3, by omega⟩
  have hy2_S : y2 ∈ S := hQ_S ⟨b - 2, by omega⟩
  have hy12 : y1 0 < y2 0 := hQ_cup.1 (Fin.mk_lt_mk.mpr (by omega))
  have hcup_y12 : HasCupTo S y1 y2 (b - 1) := ⟨by omega, Q, hQ_S, hQ_cup, rfl, rfl⟩
  have hd_ge : b - 1 ≤ dMinus n S y1 y2 := le_dMinus_of_hasCupTo (n := n) hcup_y12 (by omega) (by omega)
  obtain ⟨x1, hx1_S, hx1_y1, _, hc_x1, hd_x1, _⟩ :=
    exists_eq_of_mem_B_I_alpha_of_add_eq hn (by omega) (by omega) hbn hab hnt hno hcap hcup hy1_B
  have hcap3 : IsCap3 x1 y1 y2 :=
    isCap3_of_dMinus_eq (by omega) (by omega) hnt hcup hx1_S hy1_S hy2_S hx1_y1 hy12 hd_x1
  have hc_y12 : cPlus n S y1 y2 ≤ a - 2 := by
    have hcap_y12 := hasCapFrom_cPlus (n := n) (by omega) hy1_S hy2_S hy12
    have hcap_x1 := hasCapFrom_cons hx1_S hx1_y1 hcap3 hcap_y12
    have hc_le : cPlus n S y1 y2 ≤ a - 1 := cPlus_lt_of_not_hasCap (by omega) hcap y1 y2
    by_contra hgt
    have hc_eq : cPlus n S y1 y2 = a - 1 := by omega
    rw [hc_eq] at hcap_x1
    rcases hcap_x1 with ⟨_, P, hP_mem, hP_cap, _, _⟩
    exact hcap (hasCap_of_le (by omega) ⟨P, hP_mem, hP_cap⟩)
  have hd_le_al : dMinus n S y1 y2 ≤ alpha n S (a - 3) y2 := by
    unfold alpha
    apply le_trans _ le_sup_right
    have hy1_mem : y1 ∈ S.filter (fun u => u 0 < y2 0 ∧ cPlus n S u y2 - 1 ≤ a - 3) :=
      Finset.mem_filter.mpr ⟨hy1_S, hy12, by omega⟩
    exact Finset.le_sup (f := fun u => dMinus n S u y2) hy1_mem
  have hal_y2 : alpha n S (a - 3) y2 ≤ b - 2 :=
    alpha_sub_three_le_of_mem_B_I_alpha_of_add_eq hn ha (by omega) han hbn hab hnt hno hcap hcup hy2_B
  omega

/-- When `a + b = n + 4` (`4 ≤ a ≤ n`, `4 ≤ b ≤ n`), `(B_I_alpha n a S).card ≤ (n - 2).choose (a - 3)`. -/
lemma card_B_I_alpha_le_choose_of_add_eq {n a b : ℕ} (hn : 3 ≤ n) (ha : 4 ≤ a) (hb : 4 ≤ b)
    (han : a ≤ n) (hbn : b ≤ n) (hab : a + b = n + 4) {S : Finset ℝ²}
    (hstrict : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 ≠ q 0)
    (hnt : NonTrilinear (S : Set ℝ²)) (hno : ¬ HasWeakNGon n S)
    (hcap : ¬ HasCap a S) (hcup : ¬ HasCup b S) :
    (B_I_alpha n a S).card ≤ (n - 2).choose (a - 3) := by
  have hB_sub : B_I_alpha n a S ⊆ S := Finset.sdiff_subset
  have hB_strict : ∀ p ∈ B_I_alpha n a S, ∀ q ∈ B_I_alpha n a S, p ≠ q → p 0 ≠ q 0 :=
    fun p hp q hq => hstrict p (hB_sub hp) q (hB_sub hq)
  have hB_nt : NonTrilinear (B_I_alpha n a S : Set ℝ²) :=
    hnt.mono (Finset.coe_subset.mpr hB_sub)
  have hB_cap : ¬ HasCap (a - 1) (B_I_alpha n a S) :=
    not_hasCap_pred_B_I_alpha_of_add_eq hn (by omega) (by omega) han hbn hab hnt hno hcap hcup
  have hB_cup : ¬ HasCup (b - 1) (B_I_alpha n a S) :=
    not_hasCup_pred_B_I_alpha_of_add_eq hn ha hb han hbn hab hnt hno hcap hcup
  have hcard := card_le_choose_of_not_hasCap_of_not_hasCup
    ((a - 1) + (b - 1)) (a - 1) (b - 1) rfl (by omega) (by omega)
    (B_I_alpha n a S) hB_strict hB_nt hB_cap hB_cup
  have hEq1 : (a - 1) + (b - 1) - 4 = n - 2 := by omega
  have hEq2 : a - 1 - 2 = a - 3 := by omega
  rwa [hEq1, hEq2] at hcard

/-- Given `erdos_107_lower_bound` and the upper bound at `N = 2 ^ (n - 2) + 1`, the infimum of
the set of valid cardinalities `N` equals `2 ^ (n - 2) + 1`. -/
theorem sInf_cardSet_eq_of_upper (n : ℕ) (hn : 3 ≤ n)
    (hupper : ∀ (pts : Finset ℝ²), pts.card = 2 ^ (n - 2) + 1 →
      NonTrilinear (pts : Set ℝ²) → HasConvexNGon n (pts : Set ℝ²)) :
    sInf { N : ℕ | ∀ (pts : Finset ℝ²), pts.card = N → NonTrilinear (pts : Set ℝ²) →
      HasConvexNGon n (pts : Set ℝ²) } = 2 ^ (n - 2) + 1 := by
  let S := { N : ℕ | ∀ (pts : Finset ℝ²), pts.card = N → NonTrilinear (pts : Set ℝ²) →
    HasConvexNGon n (pts : Set ℝ²) }
  have hmem : 2 ^ (n - 2) + 1 ∈ S := hupper
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨2 ^ (n - 2) + 1, hmem⟩
    intro N hN
    by_contra hlt
    have hle : N ≤ 2 ^ (n - 2) := by omega
    obtain ⟨pts, hcard, hnt, hnot⟩ := erdos_107_lower_bound n N hn hle
    exact hnot (hN pts hcard hnt)

end Erdos107
