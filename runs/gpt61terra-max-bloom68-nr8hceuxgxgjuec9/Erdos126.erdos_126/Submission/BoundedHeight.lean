import Submission.Basic

/-!
# Bounded-gcd height: graph deletion and arithmetic interfaces

We formulate the top band using integer squares, avoiding real roots.  If
`L = 2 * G^2`, the band consists of the vertices `x` with
`L * height A < x^2`.  Its complement therefore has height squared at most
`L * height A`.  We make the graph and arithmetic inputs explicit, so that
this file does not depend on any unproved product-comparison result.
-/

open Finset

namespace Erdos126Support.BoundedHeight

/-- The strict top band, corresponding to `x > G * sqrt (2H)`. -/
def topBand (A : Finset ℕ) (G : ℕ) : Finset ℕ :=
  A.filter fun x => 2 * G ^ 2 * height A < x ^ 2

/-- Remove the top band. -/
def dropTop (A : Finset ℕ) (G : ℕ) : Finset ℕ := A \ topBand A G

/-- Iterated top-band removal. -/
def dropTopN (A : Finset ℕ) (G : ℕ) : ℕ → Finset ℕ
  | 0 => A
  | n + 1 => dropTop (dropTopN A G n) G

lemma topBand_subset (A : Finset ℕ) (G : ℕ) : topBand A G ⊆ A :=
  Finset.filter_subset _ _

lemma dropTop_subset (A : Finset ℕ) (G : ℕ) : dropTop A G ⊆ A :=
  Finset.sdiff_subset

lemma dropTopN_subset (A : Finset ℕ) (G n : ℕ) : dropTopN A G n ⊆ A := by
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih => exact (dropTop_subset _ _).trans ih

lemma dropTopN_succ_subset_first (A : Finset ℕ) (G n : ℕ) :
    dropTopN A G (n + 1) ⊆ dropTop A G := by
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih => exact (dropTop_subset _ _).trans ih

lemma card_dropTop_add_card_topBand (A : Finset ℕ) (G : ℕ) :
    (dropTop A G).card + (topBand A G).card = A.card := by
  have h := Finset.card_sdiff_add_card_inter A (topBand A G)
  rw [Finset.inter_eq_right.mpr (topBand_subset A G)] at h
  exact h

/-- Squared height contracts at each top-band deletion, even for an empty
survivor set. -/
theorem height_dropTop_sq_le (A : Finset ℕ) (G : ℕ) :
    height (dropTop A G) ^ 2 ≤ 2 * G ^ 2 * height A := by
  classical
  by_cases hne : (dropTop A G).Nonempty
  · have hm : height (dropTop A G) ∈ dropTop A G := by
      have h := Finset.sup_mem_of_nonempty (f := id) hne
      simpa [height] using h
    have hm' := Finset.mem_sdiff.mp hm
    by_contra hn
    have hlt : 2 * G ^ 2 * height A < height (dropTop A G) ^ 2 := by omega
    exact hm'.2 (Finset.mem_filter.mpr ⟨hm'.1, hlt⟩)
  · have he : dropTop A G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [height, he]

/-- If each band encountered has at most `d` elements, at most `n*d`
elements are lost in `n` rounds. -/
theorem card_le_card_dropTopN_add (A : Finset ℕ) (G d n : ℕ)
    (hband : ∀ B ⊆ A, (topBand B G).card ≤ d) :
    A.card ≤ (dropTopN A G n).card + n * d := by
  induction n with
  | zero => simp [dropTopN]
  | succ n ih =>
      have hb := hband (dropTopN A G n) (dropTopN_subset A G n)
      have hc := card_dropTop_add_card_topBand (dropTopN A G n) G
      change A.card ≤ (dropTop (dropTopN A G n) G).card + (n + 1) * d
      nlinarith

/-- Iterating `H_{i+1}^2 ≤ L H_i` gives the exact finite-power form
`H_n^(2^n) ≤ L^(2^n - 1) H_0`. -/
theorem height_dropTopN_pow_le (A : Finset ℕ) (G n : ℕ) :
    height (dropTopN A G n) ^ (2 ^ n) ≤
      (2 * G ^ 2) ^ (2 ^ n - 1) * height A := by
  let L := 2 * G ^ 2
  induction n with
  | zero => simp [dropTopN]
  | succ n ih =>
      have hsq := height_dropTop_sq_le (dropTopN A G n) G
      change height (dropTop (dropTopN A G n) G) ^ 2 ≤
        L * height (dropTopN A G n) at hsq
      change height (dropTop (dropTopN A G n) G) ^ (2 ^ (n + 1)) ≤
        L ^ (2 ^ (n + 1) - 1) * height A
      have hpow : 0 < 2 ^ n := Nat.two_pow_pos n
      have he1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; omega
      have he2 : 2 ^ n + (2 ^ n - 1) = 2 ^ (n + 1) - 1 := by
        rw [pow_succ]; omega
      calc
        _ = (height (dropTop (dropTopN A G n) G) ^ 2) ^ (2 ^ n) := by
          rw [← pow_mul, he1]
        _ ≤ (L * height (dropTopN A G n)) ^ (2 ^ n) := Nat.pow_le_pow_left hsq _
        _ = L ^ (2 ^ n) * height (dropTopN A G n) ^ (2 ^ n) := mul_pow _ _ _
        _ ≤ L ^ (2 ^ n) * (L ^ (2 ^ n - 1) * height A) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [← mul_assoc, ← pow_add, he2]

/-- The arithmetic heart of the descent.  Here `a` is the final height,
`H` the original height, and `N = 2^n`. -/
theorem descent_power_bound (H a L k N : ℕ)
    (hL : 0 < L) (hk : 0 < k) (hN : 2 * k ≤ N)
    (hanchor : H < a ^ k) (hiter : a ^ N ≤ L ^ (N - 1) * H) :
    H ≤ L ^ (2 * k) := by
  have hNk : 0 < N - k := by omega
  have hsum : N - k + k = N := by omega
  have hstrict : a ^ N < L ^ (N - 1) * a ^ k :=
    hiter.trans_lt (Nat.mul_lt_mul_of_pos_left hanchor (pow_pos hL _))
  have hcancel : a ^ (N - k) < L ^ (N - 1) := by
    have hc : a ^ (N - k) * a ^ k < L ^ (N - 1) * a ^ k := by
      rw [← pow_add, hsum]
      exact hstrict
    exact Nat.lt_of_mul_lt_mul_right hc
  have ha : a ≤ L ^ 2 := by
    by_contra! hn
    have hlt : (L ^ 2) ^ (N - k) < a ^ (N - k) :=
      Nat.pow_lt_pow_left hn (by omega)
    have hle : L ^ (N - 1) ≤ (L ^ 2) ^ (N - k) := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right hL
      omega
    omega
  calc
    H ≤ a ^ k := hanchor.le
    _ ≤ (L ^ 2) ^ k := Nat.pow_le_pow_left ha _
    _ = L ^ (2 * k) := by rw [pow_mul]

/-- A height conclusion from an explicit top-band cardinality bound and an
explicit anchor hypothesis.  The anchor hypothesis is the outside-vertex
form of §2; it need only be supplied for subsets of the original set. -/
theorem height_le_of_topBand_bound (A : Finset ℕ) (G k d n : ℕ)
    (hG : 0 < G) (hk : 0 < k) (hn : 2 * k ≤ 2 ^ n)
    (hcard : k + 1 + n * d < A.card)
    (hband : ∀ B ⊆ A, (topBand B G).card ≤ d)
    (hanchor : ∀ U ⊆ A, k + 1 ≤ U.card → height A ∉ U →
      height A < height U ^ k) :
    height A ≤ (2 * G ^ 2) ^ (2 * k) := by
  classical
  let L := 2 * G ^ 2
  have hL : 0 < L := by dsimp [L]; positivity
  by_cases hsmall : height A ≤ L
  · calc
      height A ≤ L := hsmall
      _ ≤ L ^ (2 * k) := Nat.le_pow (by omega)
  · have hlarge : L < height A := by omega
    have hnpos : 0 < n := by
      by_contra! hz
      have : n = 0 := by omega
      subst n
      norm_num at hn
      omega
    have hne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hm : height A ∈ A := by
      have h := Finset.sup_mem_of_nonempty (f := id) hne
      simpa [height] using h
    have htop : height A ∈ topBand A G := by
      apply Finset.mem_filter.mpr
      refine ⟨hm, ?_⟩
      have hp : 0 < height A := by omega
      change L * height A < height A ^ 2
      nlinarith
    have hnmem : height A ∉ dropTopN A G n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      intro h
      have h' := dropTopN_succ_subset_first A G m h
      exact (Finset.mem_sdiff.mp h').2 htop
    have hc := card_le_card_dropTopN_add A G d n hband
    have hsurv : k + 1 ≤ (dropTopN A G n).card := by omega
    have ha := hanchor (dropTopN A G n) (dropTopN_subset A G n) hsurv hnmem
    exact descent_power_bound (height A) (height (dropTopN A G n)) L k (2 ^ n)
      hL hk hn ha (height_dropTopN_pow_le A G n)

/-- Neighbours of a vertex for an arbitrary finite graph relation. -/
noncomputable def neighbors (A : Finset ℕ) (R : ℕ → ℕ → Prop) (x : ℕ) : Finset ℕ := by
  classical
  exact A.filter fun y => y ≠ x ∧ R x y

/-- Every clique in a graph of maximum out-degree `d` has at most `d+1`
vertices.  Symmetry is not needed. -/
theorem card_clique_le_of_degree (A C : Finset ℕ) (R : ℕ → ℕ → Prop) (d : ℕ)
    (hCA : C ⊆ A)
    (hdegree : ∀ x ∈ A, (neighbors A R x).card ≤ d)
    (hclique : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → R x y) :
    C.card ≤ d + 1 := by
  classical
  by_cases hne : C.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hsub : C.erase x ⊆ neighbors A R x := by
      intro y hy
      have hy' := Finset.mem_erase.mp hy
      have hyne : x ≠ y := hy'.1.symm
      simp only [neighbors, Finset.mem_filter]
      exact ⟨hCA hy'.2, hy'.1, hclique x hx y hy'.2 hyne⟩
    have hle := (Finset.card_le_card hsub).trans (hdegree x (hCA hx))
    rw [Finset.card_erase_of_mem hx] at hle
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- A nonedge estimate strong enough for the strict top band to be a clique.
The quotient is an integer since the gcd divides the sum. -/
def SmallNonedges (A : Finset ℕ) (R : ℕ → ℕ → Prop) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ R x y →
    ((x + y) / Nat.gcd x y) ^ 2 ≤ 8 * height A

/-- Any graph satisfying the normalized nonedge estimate has the top band as
a clique, provided pairwise gcds are at most `G`. -/
theorem topBand_clique_of_small_nonedges (A : Finset ℕ) (G : ℕ)
    (R : ℕ → ℕ → Prop) (_hpositive : Positive A)
    (hgcd : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Nat.gcd x y ≤ G)
    (hsmall : SmallNonedges A R) :
    ∀ x ∈ topBand A G, ∀ y ∈ topBand A G, x ≠ y → R x y := by
  intro x hx y hy hxy
  have hx' := Finset.mem_filter.mp hx
  have hy' := Finset.mem_filter.mp hy
  by_contra hnot
  have hq := hsmall x hx'.1 y hy'.1 hxy hnot
  let g := Nat.gcd x y
  let q := (x + y) / g
  have hg : g ≤ G := hgcd x hx'.1 y hy'.1 hxy
  have hdiv : g ∣ x + y := dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
  have heq : g * q = x + y := Nat.mul_div_cancel' hdiv
  have hupper : (x + y) ^ 2 ≤ 4 * (2 * G ^ 2 * height A) := by
    calc
      (x + y) ^ 2 = g ^ 2 * q ^ 2 := by rw [← heq, mul_pow]
      _ ≤ G ^ 2 * (8 * height A) := Nat.mul_le_mul (Nat.pow_le_pow_left hg 2) hq
      _ = 4 * (2 * G ^ 2 * height A) := by ring
  have hlower : 4 * (2 * G ^ 2 * height A) < (x + y) ^ 2 := by
    rcases le_total x y with hxy' | hyx'
    · have hm : x * x ≤ x * y := Nat.mul_le_mul_left x hxy'
      nlinarith [hx'.2]
    · have hm : y * y ≤ x * y := by nlinarith
      nlinarith [hy'.2]
  omega

/-- A local graph and the nonedge estimate bound the size of its top band. -/
theorem card_topBand_le_of_graph (A : Finset ℕ) (G d : ℕ)
    (R : ℕ → ℕ → Prop) (hpositive : Positive A)
    (hgcd : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Nat.gcd x y ≤ G)
    (hdegree : ∀ x ∈ A, (neighbors A R x).card ≤ d)
    (hsmall : SmallNonedges A R) :
    (topBand A G).card ≤ d + 1 :=
  card_clique_le_of_degree A (topBand A G) R d (topBand_subset A G) hdegree
    (topBand_clique_of_small_nonedges A G R hpositive hgcd hsmall)

/-- Full deletion and height conclusion from local graphs and an anchor.
The graphs may be different for different subsets, since their prime-power
thresholds depend on the current height. -/
theorem height_le_of_local_graphs (A : Finset ℕ) (G k d n : ℕ)
    (hG : 0 < G) (hk : 0 < k) (hn : 2 * k ≤ 2 ^ n)
    (hpositive : Positive A)
    (hgcd : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Nat.gcd x y ≤ G)
    (hcard : k + 1 + n * (d + 1) < A.card)
    (hgraphs : ∀ B ⊆ A, ∃ R : ℕ → ℕ → Prop,
      (∀ x ∈ B, (neighbors B R x).card ≤ d) ∧ SmallNonedges B R)
    (hanchor : ∀ U ⊆ A, k + 1 ≤ U.card → height A ∉ U →
      height A < height U ^ k) :
    height A ≤ (2 * G ^ 2) ^ (2 * k) := by
  apply height_le_of_topBand_bound A G k (d + 1) n hG hk hn hcard ?_ hanchor
  intro B hBA
  obtain ⟨R, hdegree, hsmall⟩ := hgraphs B hBA
  exact card_topBand_le_of_graph B G d R (fun x hx => hpositive x (hBA hx))
    (fun x hx y hy hxy => hgcd x (hBA hx) y (hBA hy) hxy) hdegree hsmall

/- ## Prime-power thresholds and the nonedge estimate -/

/-- A sufficiently large exponent exists for each prime. -/
lemma exists_power_threshold (H k p : ℕ) (hp : p.Prime) (hk : 0 < k) :
    ∃ e : ℕ, 2 * H ≤ (p ^ e) ^ (2 * k) := by
  refine ⟨2 * H, ?_⟩
  have hpow : 2 * H ≤ p ^ (2 * H) := by
    calc
      2 * H ≤ p * (2 * H) := by nlinarith [hp.two_le]
      _ ≤ p ^ (2 * H) := Nat.mul_le_pow hp.ne_one _
  exact hpow.trans (Nat.le_pow (by omega : 0 < 2 * k))

/-- The smallest exponent whose `2k`-th power reaches `2H`.
For nonprimes or `k=0` the value is immaterial. -/
noncomputable def leastExponent (H k p : ℕ) : ℕ := by
  classical
  exact if h : p.Prime ∧ 0 < k then Nat.find (exists_power_threshold H k p h.1 h.2) else 0

lemma leastExponent_spec (H k p : ℕ) (hp : p.Prime) (hk : 0 < k) :
    2 * H ≤ (p ^ leastExponent H k p) ^ (2 * k) := by
  classical
  simpa [leastExponent, hp, hk] using Nat.find_spec (exists_power_threshold H k p hp hk)

lemma leastExponent_min (H k p j : ℕ) (hp : p.Prime) (hk : 0 < k)
    (hj : j < leastExponent H k p) :
    (p ^ j) ^ (2 * k) < 2 * H := by
  classical
  have hj' : j < Nat.find (exists_power_threshold H k p hp hk) := by
    simpa [leastExponent, hp, hk] using hj
  exact Nat.lt_of_not_ge (Nat.find_min (exists_power_threshold H k p hp hk) hj')

/-- The prime-power graph threshold. We force exponent at least two at 2,
and at least one at every other prime. -/
noncomputable def cutoffExponent (H k p : ℕ) : ℕ :=
  max (if p = 2 then 2 else 1) (leastExponent H k p)

lemma cutoffExponent_pos (H k p : ℕ) : 0 < cutoffExponent H k p := by
  unfold cutoffExponent
  split_ifs <;> omega

lemma cutoffExponent_two_le (H k : ℕ) : 2 ≤ cutoffExponent H k 2 := by
  simp [cutoffExponent]

lemma cutoffExponent_threshold (H k p : ℕ) (hp : p.Prime) (hk : 0 < k) :
    2 * H ≤ (p ^ cutoffExponent H k p) ^ (2 * k) := by
  have h := leastExponent_spec H k p hp hk
  have he : leastExponent H k p ≤ cutoffExponent H k p := le_max_right _ _
  exact h.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.pos he) _)

/-- The exceptional factor two only arises at the prime 2. -/
def primeExtra (k p : ℕ) : ℕ := if 2 = p then 2 ^ (2 * k) else 1

lemma primeExtra_pos (k p : ℕ) : 0 < primeExtra k p := by
  unfold primeExtra
  split_ifs <;> positivity

/-- Every power strictly below the chosen threshold has the desired
`2k`-th-power bound.  The one forced additional power of 2 contributes the
single harmless factor `2^(2k)`. -/
theorem pow_below_cutoff (H k p j : ℕ) (hH : 0 < H) (hk : 0 < k)
    (hp : p.Prime) (hj : j < cutoffExponent H k p) :
    (p ^ j) ^ (2 * k) ≤ (2 * H) * primeExtra k p := by
  have hfactor : 1 ≤ primeExtra k p := primeExtra_pos k p
  have hbase : 2 * H ≤ (2 * H) * primeExtra k p := by
    nlinarith
  by_cases hmin : j < leastExponent H k p
  · exact (leastExponent_min H k p j hp hk hmin).le.trans hbase
  · have hforced : j < if p = 2 then 2 else 1 := by
      unfold cutoffExponent at hj
      omega
    by_cases hp2 : p = 2
    · subst p
      simp only [ite_true] at hforced
      have hj1 : j ≤ 1 := by omega
      have hpj : (2 : ℕ) ^ j ≤ 2 := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj1
      calc
        ((2 : ℕ) ^ j) ^ (2 * k) ≤ (2 : ℕ) ^ (2 * k) :=
          Nat.pow_le_pow_left hpj _
        _ ≤ (2 * H) * primeExtra k 2 := by
          simp only [primeExtra, ite_true]
          have hh : 1 ≤ 2 * H := by omega
          simpa using Nat.mul_le_mul_right ((2 : ℕ) ^ (2 * k)) hh
    · simp only [hp2, ite_false] at hforced
      have hj0 : j = 0 := by omega
      subst j
      simp only [pow_zero, one_pow]
      have hh : 1 ≤ 2 * H := by omega
      exact hh.trans hbase

/-- A prime-power edge.  The relation is defined for all natural numbers, but
only distinct positive vertices will be used. -/
def primeEdge (S : Finset ℕ) (H k x y : ℕ) : Prop :=
  ∃ p ∈ S, p.Prime ∧
    p ^ cutoffExponent H k p ∣ (x + y) / Nat.gcd x y

lemma primeEdge_symm (S : Finset ℕ) (H k x y : ℕ) :
    primeEdge S H k x y ↔ primeEdge S H k y x := by
  simp only [primeEdge, Nat.gcd_comm x y, add_comm x y]

/-- A smooth number with every prime exponent below the corresponding cutoff
has square at most `8H`. This is a purely integral form of (10). -/
theorem smooth_square_le_of_below_cutoffs (S : Finset ℕ) (H n : ℕ)
    (hH : 0 < H) (hk : 0 < S.card) (hsmooth : n ∈ Nat.factoredNumbers S)
    (hbelow : ∀ p ∈ n.primeFactors, n.factorization p < cutoffExponent H S.card p) :
    n ^ 2 ≤ 8 * H := by
  let k := S.card
  let P := n.primeFactors
  have hsub : P ⊆ S := Nat.primeFactors_subset_of_mem_factoredNumbers hsmooth
  have hcard : P.card ≤ k := Finset.card_le_card hsub
  have hHpos : 0 < 2 * H := by omega
  have hprod : n ^ (2 * k) ≤ (2 * H) ^ P.card * (2 : ℕ) ^ (2 * k) := by
    calc
      n ^ (2 * k) = (∏ p ∈ P, p ^ n.factorization p) ^ (2 * k) := by
        congr 1
        exact Nat.prod_primeFactors_pow_factorization (Nat.ne_zero_of_mem_factoredNumbers hsmooth)
      _ = ∏ p ∈ P, (p ^ n.factorization p) ^ (2 * k) := by rw [Finset.prod_pow]
      _ ≤ ∏ p ∈ P, (2 * H) * primeExtra k p := by
        apply Finset.prod_le_prod'
        intro p hpP
        exact pow_below_cutoff H k p (n.factorization p) hH hk
          (Nat.prime_of_mem_primeFactors hpP) (hbelow p hpP)
      _ = (2 * H) ^ P.card * (if 2 ∈ P then (2 : ℕ) ^ (2 * k) else 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
        simp only [primeExtra, Finset.prod_ite_eq]
      _ ≤ (2 * H) ^ P.card * (2 : ℕ) ^ (2 * k) := by
        apply Nat.mul_le_mul_left
        split_ifs
        · exact le_rfl
        · exact Nat.one_le_pow _ _ (by decide)
  have hextra : (2 * H) ^ k * (2 : ℕ) ^ (2 * k) = (8 * H) ^ k := by
    rw [pow_mul, ← mul_pow]
    norm_num
    congr 1
    ring
  have hfinal : (n ^ 2) ^ k ≤ (8 * H) ^ k := by
    rw [← pow_mul, ← hextra]
    exact hprod.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hHpos hcard))
  exact (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp hfinal

/-- The concrete prime-power graph has small nonedges for every positive
smooth configuration. No bucket or degree estimate is used here. -/
theorem primeEdge_small_nonedges (S A : Finset ℕ) (hk : 0 < S.card)
    (hpositive : Positive A) (hsmooth : SmoothSums S A) :
    SmallNonedges A (primeEdge S (height A) S.card) := by
  intro x hx y hy hxy hnot
  let g := Nat.gcd x y
  let n := (x + y) / g
  have hH : 0 < height A := lt_of_lt_of_le (hpositive x hx) (Finset.le_sup (f := id) hx)
  have hdiv : g ∣ x + y := dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
  have hn : n ∈ Nat.factoredNumbers S :=
    Nat.mem_factoredNumbers_of_dvd (hsmooth x hx y hy hxy) (Nat.div_dvd_of_dvd hdiv)
  apply smooth_square_le_of_below_cutoffs S (height A) n hH hk hn
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpS : p ∈ S := Nat.primeFactors_subset_of_mem_factoredNumbers hn hp
  have hndiv : ¬ p ^ cutoffExponent (height A) S.card p ∣ n := by
    intro hd
    exact hnot ⟨p, hpS, hprime, hd⟩
  have hv : ¬ cutoffExponent (height A) S.card p ≤ n.factorization p := by
    intro hle
    apply hndiv
    exact (hprime.pow_dvd_iff_le_factorization
      (Nat.ne_zero_of_mem_factoredNumbers hn)).mpr hle
  omega

/- ## Prime-power neighbour buckets and degree -/

/-- The `p`-free unit part of a natural number. -/
def primeUnit (p x : ℕ) : ℕ := x / p ^ x.factorization p

/-- A bucket fixes both the `p`-adic valuation and the unit residue. -/
def primeBucket (A : Finset ℕ) (p e v r : ℕ) : Finset ℕ :=
  A.filter fun x => x.factorization p = v ∧ primeUnit p x % p ^ e = r

/-- The neighbours contributed by one prime power. -/
def primeNeighbors (A : Finset ℕ) (p e x : ℕ) : Finset ℕ :=
  A.filter fun y => y ≠ x ∧ p ^ e ∣ (x + y) / Nat.gcd x y

/-- If a prime divides a normalized pair sum, both normalized vertices are
`p`-units. A fortiori the original vertices have equal valuations. The unit
parts have a sum divisible by the same prime power. -/
theorem prime_neighbor_bucket_data {p e x y : ℕ} (hp : p.Prime) (he : 0 < e)
    (hx : 0 < x) (hy : 0 < y)
    (hdiv : p ^ e ∣ (x + y) / Nat.gcd x y) :
    x.factorization p = y.factorization p ∧
      p ^ e ∣ primeUnit p x + primeUnit p y := by
  let g := Nat.gcd x y
  let a := x / g
  let b := y / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hga : g * a = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hgb : g * b = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left x y)) hg
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hy (Nat.gcd_dvd_right x y)) hg
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have hquot : (x + y) / g = a + b :=
    Nat.add_div_of_dvd_right (Nat.gcd_dvd_left x y)
  have hqdiv : p ^ e ∣ a + b := by
    change p ^ e ∣ (x + y) / g at hdiv
    rwa [hquot] at hdiv
  have hpab : p ∣ a + b := (dvd_pow_self p (by omega : e ≠ 0)).trans hqdiv
  have hpA : ¬ p ∣ a := by
    intro hpa
    have hpb : p ∣ b := (Nat.dvd_add_iff_right hpa).mpr hpab
    have hone : p ∣ 1 := by simpa [hcop.gcd_eq_one] using Nat.dvd_gcd hpa hpb
    exact hp.ne_one (Nat.dvd_one.mp hone)
  have hpB : ¬ p ∣ b := by
    intro hpb
    have hpa : p ∣ a := (Nat.dvd_add_iff_left hpb).mpr hpab
    have hone : p ∣ 1 := by simpa [hcop.gcd_eq_one] using Nat.dvd_gcd hpa hpb
    exact hp.ne_one (Nat.dvd_one.mp hone)
  have hvx : x.factorization p = g.factorization p := by
    rw [← hga, Nat.factorization_mul hg.ne' ha.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpA, add_zero]
  have hvy : y.factorization p = g.factorization p := by
    rw [← hgb, Nat.factorization_mul hg.ne' hb.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpB, add_zero]
  have hux : primeUnit p x = primeUnit p g * a := by
    calc
      primeUnit p x = primeUnit p (g * a) := congrArg (primeUnit p) hga.symm
      _ = primeUnit p g * primeUnit p a := Nat.ordCompl_mul g a p
      _ = primeUnit p g * a := by
        change primeUnit p g * (a / p ^ a.factorization p) = _
        rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd a hp).mpr (Or.inr hpA)]
  have huy : primeUnit p y = primeUnit p g * b := by
    calc
      primeUnit p y = primeUnit p (g * b) := congrArg (primeUnit p) hgb.symm
      _ = primeUnit p g * primeUnit p b := Nat.ordCompl_mul g b p
      _ = primeUnit p g * b := by
        change primeUnit p g * (b / p ^ b.factorization p) = _
        rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd b hp).mpr (Or.inr hpB)]
  refine ⟨hvx.trans hvy.symm, ?_⟩
  rw [hux, huy, ← Nat.mul_add, ← hquot]
  exact dvd_mul_of_dvd_right hdiv _

/-- All neighbours of a fixed vertex at one prime-power threshold are
contained in one valuation/unit-residue bucket. -/
theorem primeNeighbors_card_le_bucket (A : Finset ℕ) (p e x b : ℕ)
    (hp : p.Prime) (he : 0 < e) (hA : Positive A) (hx : x ∈ A)
    (hbucket : ∀ v r, (primeBucket A p e v r).card ≤ b) :
    (primeNeighbors A p e x).card ≤ b := by
  classical
  by_cases hne : (primeNeighbors A p e x).Nonempty
  · obtain ⟨z, hz⟩ := hne
    have hz' := Finset.mem_filter.mp hz
    have hzd := prime_neighbor_bucket_data hp he (hA x hx) (hA z hz'.1) hz'.2.2
    have hsub : primeNeighbors A p e x ⊆
        primeBucket A p e (x.factorization p) (primeUnit p z % p ^ e) := by
      intro y hy
      have hy' := Finset.mem_filter.mp hy
      have hyd := prime_neighbor_bucket_data hp he (hA x hx) (hA y hy'.1) hy'.2.2
      have hmod1 : Nat.ModEq (p ^ e) (primeUnit p x + primeUnit p y) 0 :=
        Nat.modEq_zero_iff_dvd.mpr hyd.2
      have hmod2 : Nat.ModEq (p ^ e) (primeUnit p x + primeUnit p z) 0 :=
        Nat.modEq_zero_iff_dvd.mpr hzd.2
      have hmod : Nat.ModEq (p ^ e) (primeUnit p y) (primeUnit p z) :=
        Nat.ModEq.add_left_cancel' (primeUnit p x) (hmod1.trans hmod2.symm)
      exact Finset.mem_filter.mpr ⟨hy'.1, hyd.1.symm, hmod⟩
    exact (Finset.card_le_card hsub).trans (hbucket _ _)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- Bucket bounds imply the maximum-degree bound for the concrete graph.
Nonprime entries of `S` can only increase the right-hand side. -/
theorem primeEdge_degree_le_of_buckets (S A : Finset ℕ) (b : ℕ)
    (hA : Positive A)
    (hbucket : ∀ p ∈ S, p.Prime → ∀ v r,
      (primeBucket A p (cutoffExponent (height A) S.card p) v r).card ≤ b) :
    ∀ x ∈ A, (neighbors A (primeEdge S (height A) S.card) x).card ≤ S.card * b := by
  classical
  intro x hx
  let primes := S.filter Nat.Prime
  let fibers : ℕ → Finset ℕ := fun p =>
    primeNeighbors A p (cutoffExponent (height A) S.card p) x
  have hsub : neighbors A (primeEdge S (height A) S.card) x ⊆ primes.biUnion fibers := by
    intro y hy
    have hy' : y ∈ A ∧ y ≠ x ∧ primeEdge S (height A) S.card x y := by
      simpa [neighbors] using hy
    obtain ⟨p, hpS, hp, hdiv⟩ := hy'.2.2
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hp⟩,
      Finset.mem_filter.mpr ⟨hy'.1, hy'.2.1, hdiv⟩⟩
  have hfiber : ∀ p ∈ primes, (fibers p).card ≤ b := by
    intro p hpP
    have hp := Finset.mem_filter.mp hpP
    exact primeNeighbors_card_le_bucket A p _ x b hp.2 (cutoffExponent_pos _ _ _)
      hA hx (hbucket p hp.1 hp.2)
  calc
    _ ≤ (primes.biUnion fibers).card := Finset.card_le_card hsub
    _ ≤ primes.card * b := Finset.card_biUnion_le_card_mul _ _ _ hfiber
    _ ≤ S.card * b := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)

/-- The bucket and graph bounds from §3, using `k` deletion rounds. -/
def bucketLimit (k : ℕ) : ℕ := 4 * k * (k - 1) + 1

def graphDegreeLimit (k : ℕ) : ℕ := k * bucketLimit k

def heightThreshold (k : ℕ) : ℕ := k + 1 + k * (graphDegreeLimit k + 1)

/-- Intermediate bounded-height theorem with an explicit uniform bucket bound.
The graph, nonedges, clique, deletion, and power descent are proved above;
the bucket bound is subsequently proved from `OneSetDivisibility`. -/
theorem height_le_of_prime_buckets (S A : Finset ℕ) (G : ℕ)
    (hk : 0 < S.card) (hG : 0 < G) (hA : Positive A)
    (hsmooth : SmoothSums S A)
    (hgcd : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Nat.gcd x y ≤ G)
    (hcard : heightThreshold S.card < A.card)
    (hbucket : ∀ B ⊆ A, ∀ p ∈ S, p.Prime → ∀ v r,
      (primeBucket B p (cutoffExponent (height B) S.card p) v r).card ≤
        bucketLimit S.card)
    (hanchor : ∀ U ⊆ A, S.card + 1 ≤ U.card → height A ∉ U →
      height A < height U ^ S.card) :
    height A ≤ (2 * G ^ 2) ^ (2 * S.card) := by
  apply height_le_of_local_graphs A G S.card (graphDegreeLimit S.card) S.card hG hk
    (Nat.mul_le_pow (by decide : (2 : ℕ) ≠ 1) S.card) hA hgcd hcard ?_ hanchor
  intro B hBA
  refine ⟨primeEdge S (height B) S.card, ?_, ?_⟩
  · exact primeEdge_degree_le_of_buckets S B (bucketLimit S.card)
      (fun x hx => hA x (hBA hx)) (hbucket B hBA)
  · exact primeEdge_small_nonedges S B hk (fun x hx => hA x (hBA hx))
      (fun x hx y hy hxy => hsmooth x (hBA hx) y (hBA hy) hxy)

/- ## Consequences of the assumed one-set divisibility theorem -/

/-- This is exactly the general divisibility input from §1. It is a
hypothesis, not an axiom or an import of the separate comparison file. -/
def OneSetDivisibility : Prop :=
  ∀ B : Finset ℕ, sumProd B ∣ delta B * sumLcm B ^ (B.card / 2)

namespace Comparison

/- The following elementary auxiliary lemmas are reproduced here so this
file imports only `Submission.Basic`. In particular, none proves or assumes
the one-set divisibility theorem. -/

lemma mem_orderedPairs_iff {B : Finset ℕ} {a b : ℕ} :
    (a, b) ∈ orderedPairs B ↔ a ∈ B ∧ b ∈ B ∧ a < b := by
  simp [orderedPairs, and_assoc]

lemma pair_sum_pos {B : Finset ℕ} {ab : ℕ × ℕ} (h : ab ∈ orderedPairs B) :
    0 < ab.1 + ab.2 := by
  have ht : ab.1 < ab.2 := (Finset.mem_filter.mp h).2
  omega

lemma pair_diff_pos {B : Finset ℕ} {ab : ℕ × ℕ} (h : ab ∈ orderedPairs B) :
    0 < ab.2 - ab.1 := by
  have ht : ab.1 < ab.2 := (Finset.mem_filter.mp h).2
  omega

lemma sumProd_pos (B : Finset ℕ) : 0 < sumProd B := by
  unfold sumProd
  exact Finset.prod_pos fun _ h => pair_sum_pos h

lemma delta_pos (B : Finset ℕ) : 0 < delta B := by
  unfold delta
  exact Finset.prod_pos fun _ h => pair_diff_pos h

lemma sumLcm_pos (B : Finset ℕ) : 0 < sumLcm B := by
  apply Nat.pos_of_ne_zero
  unfold sumLcm
  exact Finset.lcm_ne_zero_iff.mpr (fun _ h => (pair_sum_pos h).ne')

/-- The Vandermonde product is at most the pair-sum product, term by term. -/
theorem delta_le_sumProd_impl (B : Finset ℕ) : delta B ≤ sumProd B := by
  unfold delta sumProd
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun ab _ => by omega)

lemma supportPart_pos (S : Finset ℕ) (n : ℕ) : 0 < supportPart S n := by
  unfold supportPart
  apply Finset.prod_pos
  intro p hp
  by_cases h : p = 0
  · subst p
    simp
  · exact pow_pos (Nat.pos_of_ne_zero h) _

lemma supportPart_eq_inter_primeFactors (S : Finset ℕ) (n : ℕ) :
    supportPart S n = ∏ p ∈ S ∩ n.primeFactors, p ^ n.factorization p := by
  unfold supportPart
  symm
  apply Finset.prod_subset Finset.inter_subset_left
  intro p hp hn
  have hpn : p ∉ n.primeFactors := by
    intro h
    exact hn (Finset.mem_inter.mpr ⟨hp, h⟩)
  have hv : n.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    simpa using hpn
  simp [hv]

lemma supportPart_dvd (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) : supportPart S n ∣ n := by
  calc
    supportPart S n = ∏ p ∈ S ∩ n.primeFactors, p ^ n.factorization p :=
      supportPart_eq_inter_primeFactors S n
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Finset.prod_dvd_prod_of_subset (S ∩ n.primeFactors) n.primeFactors
        (fun p => p ^ n.factorization p) Finset.inter_subset_right
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

lemma supportPart_eq_self_of_mem_factoredNumbers {S : Finset ℕ} {n : ℕ}
    (hn : n ∈ Nat.factoredNumbers S) : supportPart S n = n := by
  have hsub : n.primeFactors ⊆ S := Nat.primeFactors_subset_of_mem_factoredNumbers hn
  rw [supportPart_eq_inter_primeFactors, Finset.inter_eq_right.mpr hsub,
    ← Nat.prod_primeFactors_pow_factorization (Nat.ne_zero_of_mem_factoredNumbers hn)]

lemma supportPart_mul (S : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    supportPart S (a * b) = supportPart S a * supportPart S b := by
  unfold supportPart
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add]

lemma supportPart_pow (S : Finset ℕ) (a k : ℕ) :
    supportPart S (a ^ k) = supportPart S a ^ k := by
  unfold supportPart
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.nsmul_eq_mul, Nat.mul_comm, pow_mul]

lemma supportPart_dvd_supportPart (S : Finset ℕ) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ∣ b) : supportPart S a ∣ supportPart S b := by
  unfold supportPart
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  exact pow_dvd_pow p ((Nat.factorization_le_iff_dvd ha hb).mpr hab p)

lemma supportPart_singleton_mul_erase (S : Finset ℕ) {p : ℕ} (hp : p ∈ S) (n : ℕ) :
    supportPart {p} n * supportPart (S.erase p) n = supportPart S n := by
  simpa [supportPart] using Finset.mul_prod_erase S (fun p => p ^ n.factorization p) hp

/-- If every pair sum is `S`-smooth, then their product is `S`-smooth. -/
lemma sumProd_mem_factoredNumbers (S B : Finset ℕ) (hS : SmoothSums S B) :
    sumProd B ∈ Nat.factoredNumbers S := by
  unfold sumProd
  have h1 : (1 : ℕ) ∈ Nat.factoredNumbers S := by
    rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
    simp
  refine Finset.prod_induction _ (fun n => n ∈ Nat.factoredNumbers S)
    (fun _ _ ha hb => Nat.mul_mem_factoredNumbers ha hb) h1 ?_
  intro ab hab
  have h := Finset.mem_filter.mp hab
  have hmem := Finset.mem_product.mp h.1
  exact hS ab.1 hmem.1 ab.2 hmem.2 (ne_of_lt h.2)

/-- Every prime-power component of the pair-sum lcm is at most `2 * H`
when all vertices are at most the positive bound `H`. -/
lemma sumLcm_primePower_le_of_bounded (B : Finset ℕ) (H : ℕ)
    (hH : 0 < H) (hB : ∀ b ∈ B, b ≤ H) (p : ℕ) :
    p ^ (sumLcm B).factorization p ≤ 2 * H := by
  by_cases hp : p.Prime
  · by_cases hpairs : (orderedPairs B).Nonempty
    · have hf : ∀ ab ∈ orderedPairs B, ab.1 + ab.2 ≠ 0 :=
        fun _ hab => (pair_sum_pos hab).ne'
      have hv : (sumLcm B).factorization p =
          (orderedPairs B).sup (fun ab => (ab.1 + ab.2).factorization p) := by
        exact Finset.factorization_lcm hf p
      obtain ⟨ab, hab, hmax⟩ := Finset.exists_mem_eq_sup
        (orderedPairs B) hpairs (fun ab => (ab.1 + ab.2).factorization p)
      rw [hv, hmax]
      have habs := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
      have hpart : p ^ (ab.1 + ab.2).factorization p ∣ ab.1 + ab.2 :=
        (hp.pow_dvd_iff_le_factorization (hf ab hab)).mpr le_rfl
      calc
        _ ≤ ab.1 + ab.2 := Nat.le_of_dvd (pair_sum_pos hab) hpart
        _ ≤ 2 * H := by have h1 := hB _ habs.1; have h2 := hB _ habs.2; omega
    · have hempty : orderedPairs B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hpairs
      have hlcm : sumLcm B = 1 := by simp [sumLcm, hempty]
      rw [hlcm]
      simp only [Nat.factorization_one, Finsupp.zero_apply, pow_zero]
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime (sumLcm B) hp, pow_zero]
    omega

/-- The `T`-part of the pair-sum lcm is bounded by `(2H)^|T|`. -/
lemma supportPart_sumLcm_le_pow_of_bounded (B T : Finset ℕ) (H : ℕ)
    (hH : 0 < H) (hB : ∀ b ∈ B, b ≤ H) :
    supportPart T (sumLcm B) ≤ (2 * H) ^ T.card := by
  unfold supportPart
  calc
    _ ≤ ∏ _p ∈ T, 2 * H :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun p _ => sumLcm_primePower_le_of_bounded B H hH hB p)
    _ = _ := Finset.prod_const _


/-- Natural-number form of the primary-part comparison, deduced from the
explicit divisibility input and the elementary termwise inequality. -/
theorem primaryPart_mul_le_of_dvd_of_le (S : Finset ℕ) {p D P M m : ℕ}
    (hp : p ∈ S) (hD : 0 < D) (hP : P ∈ Nat.factoredNumbers S) (hM : 0 < M)
    (hdiv : P ∣ D * M ^ m) (hle : D ≤ P) :
    supportPart {p} D ≤ supportPart {p} P * supportPart (S.erase p) M ^ m := by
  let T := S.erase p
  have hP0 : P ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hP
  have hDM0 : D * M ^ m ≠ 0 := (mul_pos hD (pow_pos hM m)).ne'
  have hPsplit : supportPart {p} P * supportPart T P = P := by
    rw [supportPart_singleton_mul_erase S hp, supportPart_eq_self_of_mem_factoredNumbers hP]
  have hDpart : supportPart {p} D * supportPart T D ∣ D := by
    rw [supportPart_singleton_mul_erase S hp]
    exact supportPart_dvd S hD.ne'
  have hAway : supportPart T P ∣ supportPart T D * supportPart T M ^ m := by
    have h := supportPart_dvd_supportPart T hP0 hDM0 hdiv
    rw [supportPart_mul T hD.ne' (pow_ne_zero _ hM.ne'), supportPart_pow] at h
    exact h
  have hposT : 0 < supportPart T D := supportPart_pos _ _
  have hMpartpos : 0 < supportPart T D * supportPart T M ^ m :=
    mul_pos hposT (pow_pos (supportPart_pos _ _) _)
  apply Nat.le_of_mul_le_mul_right (c := supportPart T D) _ hposT
  calc
    supportPart {p} D * supportPart T D ≤ D := Nat.le_of_dvd hD hDpart
    _ ≤ P := hle
    _ = supportPart {p} P * supportPart T P := hPsplit.symm
    _ ≤ supportPart {p} P * (supportPart T D * supportPart T M ^ m) :=
      Nat.mul_le_mul_left _ (Nat.le_of_dvd hMpartpos hAway)
    _ = (supportPart {p} P * supportPart T M ^ m) * supportPart T D := by ring

/-- Equation (2), in a natural-number form, from the stated divisibility
hypothesis.  The ambient upper bound `H` need not be the height of `B`. -/
theorem primePart_delta_le_of_divisibility (S B : Finset ℕ) {p H : ℕ}
    (hdiv : OneSetDivisibility) (hp : p ∈ S) (hsmooth : SmoothSums S B)
    (hH : 0 < H) (hbound : ∀ x ∈ B, x ≤ H) :
    p ^ (delta B).factorization p ≤
      p ^ (sumProd B).factorization p * (2 * H) ^ ((S.card - 1) * (B.card / 2)) := by
  have hprim := primaryPart_mul_le_of_dvd_of_le S hp (delta_pos B)
    (sumProd_mem_factoredNumbers S B hsmooth) (sumLcm_pos B) (hdiv B)
    (delta_le_sumProd_impl B)
  have hM : supportPart (S.erase p) (sumLcm B) ≤ (2 * H) ^ (S.card - 1) := by
    simpa [Finset.card_erase_of_mem hp] using
      supportPart_sumLcm_le_pow_of_bounded B (S.erase p) H hH hbound
  have h := Nat.mul_le_mul_left (supportPart {p} (sumProd B))
    (Nat.pow_le_pow_left hM (B.card / 2))
  have h' := hprim.trans h
  simpa [supportPart, pow_mul] using h'

end Comparison

/- ## Valuations of pairs inside one bucket -/

/-- The valuation loss in a same-unit-residue bucket: zero at odd primes,
one at 2. -/
def primeOffset (p : ℕ) : ℕ := if p = 2 then 1 else 0

lemma offset_succ_le_cutoff (H k p : ℕ) :
    primeOffset p + 1 ≤ cutoffExponent H k p := by
  by_cases hp : p = 2
  · subst p
    simpa [primeOffset] using cutoffExponent_two_le H k
  · have h := cutoffExponent_pos H k p
    simp [primeOffset, hp]
    omega

/-- Pairwise `p`-valuation bounds inside a bucket.  The difference gains
`e` powers; a sum gains at most `primeOffset p` powers. -/
theorem bucket_pair_valuation_bounds {p e v x y : ℕ}
    (hp : p.Prime) (he : primeOffset p + 1 ≤ e)
    (hx : 0 < x) (hy : 0 < y) (hxy : x < y)
    (hvx : x.factorization p = v) (hvy : y.factorization p = v)
    (hres : primeUnit p x % p ^ e = primeUnit p y % p ^ e) :
    v + e ≤ (y - x).factorization p ∧
      (x + y).factorization p ≤ v + primeOffset p := by
  let u := primeUnit p x
  let w := primeUnit p y
  have hpv : 0 < p ^ v := pow_pos hp.pos _
  have hxdec : p ^ v * u = x := by
    have h := Nat.ordProj_mul_ordCompl_eq_self x p
    rw [hvx] at h
    dsimp [u, primeUnit]
    rw [hvx]
    exact h
  have hydec : p ^ v * w = y := by
    have h := Nat.ordProj_mul_ordCompl_eq_self y p
    rw [hvy] at h
    dsimp [w, primeUnit]
    rw [hvy]
    exact h
  have hu : 0 < u := Nat.ordCompl_pos p hx.ne'
  have hw : 0 < w := Nat.ordCompl_pos p hy.ne'
  have hpu : ¬p ∣ u := Nat.not_dvd_ordCompl hp hx.ne'
  have huw : u < w := by
    apply (Nat.mul_lt_mul_left hpv).mp
    rw [hxdec, hydec]
    exact hxy
  have hmod : Nat.ModEq (p ^ e) u w := hres
  have hdiff : p ^ e ∣ w - u := hmod.dvd'
  have hdiffall : p ^ (v + e) ∣ y - x := by
    rw [pow_add, ← hydec, ← hxdec, ← Nat.mul_sub_left_distrib]
    exact Nat.mul_dvd_mul_left _ hdiff
  have hdiffval : v + e ≤ (y - x).factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt hxy).ne').mp hdiffall
  have hoffdiff : p ^ (primeOffset p + 1) ∣ w - u :=
    (pow_dvd_pow p he).trans hdiff
  have hunitnot : ¬ p ^ (primeOffset p + 1) ∣ u + w := by
    intro hsum
    have htwice : p ^ (primeOffset p + 1) ∣ 2 * u := by
      have hh := Nat.dvd_sub hsum hoffdiff
      have heq : u + w - (w - u) = 2 * u := by omega
      rwa [heq] at hh
    by_cases hp2 : p = 2
    · subst p
      have htwice' : 2 * 2 ∣ 2 * u := by simpa [primeOffset] using htwice
      exact hpu (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) htwice')
    · have htwo : ¬p ∣ 2 := by
        intro h
        rcases (Nat.dvd_prime Nat.prime_two).mp h with h | h
        · exact hp.ne_one h
        · exact hp2 h
      have htwice' : p ∣ 2 * u := by simpa [primeOffset, hp2] using htwice
      rcases hp.dvd_mul.mp htwice' with h | h
      · exact htwo h
      · exact hpu h
  have husum : u + w ≠ 0 := by omega
  have hvalunit : (u + w).factorization p ≤ primeOffset p := by
    by_contra! hn
    apply hunitnot
    exact (hp.pow_dvd_iff_le_factorization husum).mpr (by omega)
  have hsumdec : x + y = p ^ v * (u + w) := by
    rw [Nat.mul_add, hxdec, hydec]
  refine ⟨hdiffval, ?_⟩
  rw [hsumdec, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) husum,
    Finsupp.add_apply, Nat.factorization_pow_self hp]
  omega

/-- The effective threshold still dominates `2H` after the possible loss of
one factor of two. This is the integral form of `p^(e-c) ≥ (2H)^(1/(4k))`. -/
theorem effective_cutoff_threshold (H k p : ℕ) (hp : p.Prime) (hk : 0 < k) :
    2 * H ≤ (p ^ (cutoffExponent H k p - primeOffset p)) ^ (4 * k) := by
  let e := cutoffExponent H k p
  let c := primeOffset p
  have he := offset_succ_le_cutoff H k p
  have he2 : 2 * c ≤ e := by
    dsimp [c, primeOffset]
    split_ifs with hp2
    · subst p
      have := cutoffExponent_two_le H k
      omega
    · omega
  have hpow : p ^ e ≤ (p ^ (e - c)) ^ 2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  calc
    2 * H ≤ (p ^ e) ^ (2 * k) := cutoffExponent_threshold H k p hp hk
    _ ≤ ((p ^ (e - c)) ^ 2) ^ (2 * k) := Nat.pow_le_pow_left hpow _
    _ = (p ^ (e - c)) ^ (4 * k) := by rw [← pow_mul]; congr 1; omega

/- ## From the product comparison to the bucket bound -/

lemma card_orderedPairs (C : Finset ℕ) : (orderedPairs C).card = C.card.choose 2 := by
  exact Finset.card_product_filter_lt

/-- Valuation bounds for the entire Vandermonde and pair-sum products of a
set with one common valuation and unit residue. -/
theorem bucket_product_valuation_bounds (C : Finset ℕ) (p e v r : ℕ)
    (hp : p.Prime) (he : primeOffset p + 1 ≤ e) (hC : Positive C)
    (hclass : ∀ x ∈ C, x.factorization p = v ∧ primeUnit p x % p ^ e = r) :
    (v + e) * (orderedPairs C).card ≤ (delta C).factorization p ∧
      (sumProd C).factorization p ≤ (v + primeOffset p) * (orderedPairs C).card := by
  have hpair : ∀ ab ∈ orderedPairs C,
      v + e ≤ (ab.2 - ab.1).factorization p ∧
        (ab.1 + ab.2).factorization p ≤ v + primeOffset p := by
    intro ab hab
    have hab' := Finset.mem_filter.mp hab
    have habmem := Finset.mem_product.mp hab'.1
    have h1 := hclass ab.1 habmem.1
    have h2 := hclass ab.2 habmem.2
    exact bucket_pair_valuation_bounds hp he (hC ab.1 habmem.1) (hC ab.2 habmem.2)
      hab'.2 h1.1 h2.1 (h1.2.trans h2.2.symm)
  have hD : (delta C).factorization p =
      ∑ ab ∈ orderedPairs C, (ab.2 - ab.1).factorization p := by
    unfold delta
    exact Nat.factorization_prod_apply (fun _ hab => (Comparison.pair_diff_pos hab).ne')
  have hP : (sumProd C).factorization p =
      ∑ ab ∈ orderedPairs C, (ab.1 + ab.2).factorization p := by
    unfold sumProd
    exact Nat.factorization_prod_apply (fun _ hab => (Comparison.pair_sum_pos hab).ne')
  constructor
  · calc
      (v + e) * (orderedPairs C).card = ∑ _ab ∈ orderedPairs C, (v + e) := by
        simp [mul_comm]
      _ ≤ ∑ ab ∈ orderedPairs C, (ab.2 - ab.1).factorization p :=
        Finset.sum_le_sum (fun ab hab => (hpair ab hab).1)
      _ = (delta C).factorization p := hD.symm
  · calc
      (sumProd C).factorization p =
          ∑ ab ∈ orderedPairs C, (ab.1 + ab.2).factorization p := hP
      _ ≤ ∑ _ab ∈ orderedPairs C, (v + primeOffset p) :=
        Finset.sum_le_sum (fun ab hab => (hpair ab hab).2)
      _ = (v + primeOffset p) * (orderedPairs C).card := by simp [mul_comm]

/-- The fundamental bucket power inequality, derived from the assumed
general product divisibility and the valuation estimates above. -/
theorem bucket_effective_power_le (S C : Finset ℕ) (H p e v r : ℕ)
    (hdiv : OneSetDivisibility) (hpS : p ∈ S) (hp : p.Prime)
    (he : primeOffset p + 1 ≤ e) (hH : 0 < H) (hC : Positive C)
    (hsmooth : SmoothSums S C) (hbound : ∀ x ∈ C, x ≤ H)
    (hclass : ∀ x ∈ C, x.factorization p = v ∧ primeUnit p x % p ^ e = r) :
    (p ^ (e - primeOffset p)) ^ (orderedPairs C).card ≤
      (2 * H) ^ ((S.card - 1) * (C.card / 2)) := by
  let c := primeOffset p
  let N := (orderedPairs C).card
  let m := C.card / 2
  have hce : c ≤ e := by omega
  have hvals := bucket_product_valuation_bounds C p e v r hp he hC hclass
  have hcmp := Comparison.primePart_delta_le_of_divisibility S C hdiv hpS hsmooth hH hbound
  have hd : p ^ ((v + e) * N) ≤ p ^ (delta C).factorization p :=
    Nat.pow_le_pow_right hp.pos hvals.1
  have hs : p ^ (sumProd C).factorization p ≤ p ^ ((v + c) * N) :=
    Nat.pow_le_pow_right hp.pos hvals.2
  have hmain : p ^ ((v + e) * N) ≤
      p ^ ((v + c) * N) * (2 * H) ^ ((S.card - 1) * m) :=
    hd.trans (hcmp.trans (Nat.mul_le_mul_right _ hs))
  have hexp : (v + e) * N = (e - c) * N + (v + c) * N := by
    have h := Nat.sub_add_cancel hce
    nlinarith
  rw [hexp, pow_add] at hmain
  have hmain' : p ^ ((e - c) * N) * p ^ ((v + c) * N) ≤
      (2 * H) ^ ((S.card - 1) * m) * p ^ ((v + c) * N) := by
    simpa only [mul_comm] using hmain
  have hc := Nat.le_of_mul_le_mul_right hmain' (pow_pos hp.pos _)
  simpa only [pow_mul] using hc

/-- For `n` vertices there are at least `floor(n/2) * (n-1)` pairs. -/
lemma half_mul_pred_le_choose_two (n : ℕ) : (n / 2) * (n - 1) ≤ n.choose 2 := by
  have hm : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have hN : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hh := Nat.mul_le_mul_right (n - 1) hm
  nlinarith

/-- The elementary power comparison that turns the bucket inequality into
`|C| ≤ 4k(k-1)+1`. -/
theorem card_le_of_bucket_power (n k H Q : ℕ) (_hk : 0 < k) (hH : 0 < H)
    (hQ : 2 * H ≤ Q ^ (4 * k))
    (hpower : Q ^ (n.choose 2) ≤ (2 * H) ^ ((k - 1) * (n / 2))) :
    n ≤ bucketLimit k := by
  by_cases hn : n ≤ 1
  · unfold bucketLimit
    omega
  · let N := n.choose 2
    let m := n / 2
    have hm : 0 < m := Nat.div_pos (by omega : 2 ≤ n) (by decide)
    have hbase : 1 < 2 * H := by omega
    have hpowers : (2 * H) ^ N ≤ (2 * H) ^ (4 * k * ((k - 1) * m)) := by
      calc
        (2 * H) ^ N ≤ (Q ^ (4 * k)) ^ N := Nat.pow_le_pow_left hQ _
        _ = (Q ^ N) ^ (4 * k) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ ≤ ((2 * H) ^ ((k - 1) * m)) ^ (4 * k) := Nat.pow_le_pow_left hpower _
        _ = (2 * H) ^ (4 * k * ((k - 1) * m)) := by
          rw [← pow_mul]; congr 1; ring
    have hN : N ≤ 4 * k * ((k - 1) * m) :=
      (Nat.pow_le_pow_iff_right hbase).mp hpowers
    have hcount : m * (n - 1) ≤ N := half_mul_pred_le_choose_two n
    have hmult : m * (n - 1) ≤ m * (4 * k * (k - 1)) := by
      calc
        m * (n - 1) ≤ N := hcount
        _ ≤ 4 * k * ((k - 1) * m) := hN
        _ = m * (4 * k * (k - 1)) := by ring
    have hpred := (Nat.mul_le_mul_left_iff hm).mp hmult
    unfold bucketLimit
    omega

/-- Every valuation/unit-residue bucket has the explicit §3 bound. This is
proved from, and only from, the explicitly supplied one-set divisibility
hypothesis and smoothness. -/
theorem primeBucket_card_le_of_divisibility (S A : Finset ℕ) (H p v r : ℕ)
    (hdiv : OneSetDivisibility) (hk : 0 < S.card) (hH : 0 < H)
    (hpS : p ∈ S) (hp : p.Prime) (hA : Positive A)
    (hsmooth : SmoothSums S A) (hbound : ∀ x ∈ A, x ≤ H) :
    (primeBucket A p (cutoffExponent H S.card p) v r).card ≤ bucketLimit S.card := by
  let e := cutoffExponent H S.card p
  let C := primeBucket A p e v r
  have hCA : C ⊆ A := Finset.filter_subset _ _
  have hclass : ∀ x ∈ C, x.factorization p = v ∧ primeUnit p x % p ^ e = r := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hpositive : Positive C := fun x hx => hA x (hCA hx)
  have hs : SmoothSums S C := fun x hx y hy hxy => hsmooth x (hCA hx) y (hCA hy) hxy
  have hCbound : ∀ x ∈ C, x ≤ H := fun x hx => hbound x (hCA hx)
  have hpower := bucket_effective_power_le S C H p e v r hdiv hpS hp
    (offset_succ_le_cutoff H S.card p) hH hpositive hs hCbound hclass
  have hpower' : (p ^ (e - primeOffset p)) ^ (C.card.choose 2) ≤
      (2 * H) ^ ((S.card - 1) * (C.card / 2)) := by
    simpa [card_orderedPairs] using hpower
  exact card_le_of_bucket_power C.card S.card H (p ^ (e - primeOffset p)) hk hH
    (effective_cutoff_threshold H S.card p hp hk) hpower'


/-- The concrete prime-power graph has maximum degree at most
`k * (4k(k-1)+1)`, derived directly from the assumed product comparison. -/
theorem primeEdge_degree_le_of_divisibility (S A : Finset ℕ)
    (hdiv : OneSetDivisibility) (hk : 0 < S.card)
    (hA : Positive A) (hsmooth : SmoothSums S A) :
    ∀ x ∈ A, (neighbors A (primeEdge S (height A) S.card) x).card ≤
      graphDegreeLimit S.card := by
  intro x hx
  have hH : 0 < height A := lt_of_lt_of_le (hA x hx) (Finset.le_sup (f := id) hx)
  exact primeEdge_degree_le_of_buckets S A (bucketLimit S.card) hA
    (fun p hpS hp v r =>
      primeBucket_card_le_of_divisibility S A (height A) p v r hdiv hk hH hpS hp hA
        hsmooth (fun z hz => Finset.le_sup (f := id) hz)) x hx

/-- The strict top band has at most `k * (4k(k-1)+1) + 1` vertices.
This combines the proved maximum-degree and small-nonedge estimates. -/
theorem card_topBand_le_of_divisibility (S A : Finset ℕ) (G : ℕ)
    (hdiv : OneSetDivisibility) (hk : 0 < S.card) (hA : Positive A)
    (hsmooth : SmoothSums S A)
    (hgcd : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Nat.gcd x y ≤ G) :
    (topBand A G).card ≤ graphDegreeLimit S.card + 1 :=
  card_topBand_le_of_graph A G (graphDegreeLimit S.card)
    (primeEdge S (height A) S.card) hA hgcd
    (primeEdge_degree_le_of_divisibility S A hdiv hk hA hsmooth)
    (primeEdge_small_nonedges S A hk hA hsmooth)

/-- The bounded-gcd height lemma, conditional only on the one-set product
comparison and the outside-vertex anchor inequality. -/
theorem bounded_gcd_height_of_divisibility_and_anchor (S A : Finset ℕ) (G : ℕ)
    (hdiv : ∀ B : Finset ℕ, sumProd B ∣ delta B * sumLcm B ^ (B.card / 2))
    (hk : 0 < S.card) (hG : 0 < G) (hA : Positive A)
    (hsmooth : SmoothSums S A)
    (hgcd : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Nat.gcd x y ≤ G)
    (hcard : heightThreshold S.card < A.card)
    (hanchor : ∀ U ⊆ A, S.card + 1 ≤ U.card → height A ∉ U →
      height A < height U ^ S.card) :
    height A ≤ (2 * G ^ 2) ^ (2 * S.card) := by
  apply height_le_of_topBand_bound A G S.card (graphDegreeLimit S.card + 1) S.card
    hG hk (Nat.mul_le_pow (by decide : (2 : ℕ) ≠ 1) S.card) hcard ?_ hanchor
  intro B hBA
  exact card_topBand_le_of_divisibility S B G hdiv hk
    (fun x hx => hA x (hBA hx))
    (fun x hx y hy hxy => hsmooth x (hBA hx) y (hBA hy) hxy)
    (fun x hx y hy hxy => hgcd x (hBA hx) y (hBA hy) hxy)

/- ## An anchor lemma, proved from smoothness

The final theorem can consequently discharge the optional anchor hypothesis
rather than postulate it. -/

/-- If there are more anchors than allowed primes, one anchor sum divides
the product of its distances to all the other anchors. -/
theorem anchor_divides (S U : Finset ℕ) (x : ℕ)
    (hcard : S.card < U.card)
    (hsmooth : ∀ u ∈ U, x + u ∈ Nat.factoredNumbers S) :
    ∃ u ∈ U, x + u ∣ ∏ v ∈ U.erase u, Nat.dist u v := by
  classical
  let badAt : ℕ → Finset ℕ := fun p => U.filter fun u =>
    ∀ v ∈ U, v ≠ u → (x + v).factorization p < (x + u).factorization p
  have hbadAt (p : ℕ) : (badAt p).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra hne
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    have h₁ := hu'.2 v hv'.1 (Ne.symm hne)
    have h₂ := hv'.2 u hu'.1 hne
    omega
  let bad := S.biUnion badAt
  have hbad : bad.card ≤ S.card := by
    have h := Finset.card_biUnion_le_card_mul S badAt 1 (fun p _ => hbadAt p)
    simpa [bad] using h
  have hnot : ¬ U ⊆ bad := by
    intro h
    have hh := Finset.card_le_card h
    omega
  obtain ⟨u, hu, hunot⟩ := Finset.not_subset.mp hnot
  let D := ∏ v ∈ U.erase u, Nat.dist u v
  have hD : D ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v hv
    have hvne : v ≠ u := (Finset.mem_erase.mp hv).1
    exact (Nat.dist_pos_of_ne hvne.symm).ne'
  have hsum : x + u ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers (hsmooth u hu)
  refine ⟨u, hu, (Nat.factorization_le_iff_dvd hsum hD).mp ?_⟩
  apply Finsupp.le_def.mpr
  intro p
  by_cases hzero : (x + u).factorization p = 0
  · simp [hzero]
  have hpF : p ∈ (x + u).primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr hzero
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpF
  have hpS : p ∈ S := Nat.primeFactors_subset_of_mem_factoredNumbers (hsmooth u hu) hpF
  have hvexists : ∃ v ∈ U, v ≠ u ∧
      (x + u).factorization p ≤ (x + v).factorization p := by
    by_contra hnone
    have hmax : ∀ v ∈ U, v ≠ u →
        (x + v).factorization p < (x + u).factorization p := by
      intro v hv hvne
      by_contra hn
      exact hnone ⟨v, hv, hvne, by omega⟩
    apply hunot
    apply Finset.mem_biUnion.mpr
    exact ⟨p, hpS, Finset.mem_filter.mpr ⟨hu, hmax⟩⟩
  obtain ⟨v, hv, hvne, hle⟩ := hvexists
  let P := p ^ (x + u).factorization p
  have hPu : P ∣ x + u := Nat.ordProj_dvd _ _
  have hPv : P ∣ x + v :=
    (hp.pow_dvd_iff_le_factorization (Nat.ne_zero_of_mem_factoredNumbers (hsmooth v hv))).mpr hle
  have hPdist : P ∣ Nat.dist (x + u) (x + v) := by
    by_cases huv : x + u ≤ x + v
    · rw [Nat.dist_eq_sub_of_le huv]
      exact Nat.dvd_sub hPv hPu
    · rw [Nat.dist_eq_sub_of_le_right (by omega : x + v ≤ x + u)]
      exact Nat.dvd_sub hPu hPv
  rw [Nat.dist_add_add_left] at hPdist
  have hPD : P ∣ D := hPdist.trans (Finset.dvd_prod_of_mem _
    (Finset.mem_erase.mpr ⟨hvne, hv⟩))
  exact (hp.pow_dvd_iff_le_factorization hD).mp hPD

lemma anchor_dist_prod_pos (U : Finset ℕ) (u : ℕ) :
    0 < ∏ v ∈ U.erase u, Nat.dist u v := by
  apply Finset.prod_pos
  intro v hv
  exact Nat.dist_pos_of_ne (Finset.mem_erase.mp hv).1.symm

lemma anchor_dist_prod_le_pow (U : Finset ℕ) (u R : ℕ)
    (hu : u ∈ U) (hbound : ∀ v ∈ U, v ≤ R) :
    (∏ v ∈ U.erase u, Nat.dist u v) ≤ R ^ (U.card - 1) := by
  calc
    (∏ v ∈ U.erase u, Nat.dist u v) ≤ ∏ _v ∈ U.erase u, R := by
      apply Finset.prod_le_prod'
      intro v hv
      have hv' := (Finset.mem_erase.mp hv).2
      have huR := hbound u hu
      have hvR := hbound v hv'
      by_cases hle : u ≤ v
      · rw [Nat.dist_eq_sub_of_le hle]
        omega
      · rw [Nat.dist_eq_sub_of_le_right (by omega : v ≤ u)]
        omega
    _ = R ^ (U.card - 1) := by rw [Finset.prod_const, Finset.card_erase_of_mem hu]

/-- A point with smooth sums to at least `k+1` positive anchors bounded by
`R` is strictly smaller than `R^k`. -/
theorem anchor_lt_pow (S U : Finset ℕ) (x R : ℕ)
    (hcard : S.card + 1 ≤ U.card) (hpositive : Positive U)
    (hsmooth : ∀ u ∈ U, x + u ∈ Nat.factoredNumbers S)
    (hbound : ∀ u ∈ U, u ≤ R) :
    x < R ^ S.card := by
  obtain ⟨V, hVU, hVcard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨u, huV, hdiv⟩ := anchor_divides S V x (by omega)
    (fun u hu => hsmooth u (hVU hu))
  have hu : 0 < u := hpositive u (hVU huV)
  have hle := Nat.le_of_dvd (anchor_dist_prod_pos V u) hdiv
  have hprod := anchor_dist_prod_le_pow V u R huV (fun u hu => hbound u (hVU hu))
  rw [hVcard, Nat.add_sub_cancel] at hprod
  omega

/-- The outside-vertex form of the anchor height inequality (6). -/
theorem outside_lt_anchor_height_pow (S A U : Finset ℕ) (x : ℕ)
    (hA : Positive A) (hsmooth : SmoothSums S A)
    (hU : U ⊆ A) (hcard : S.card + 1 ≤ U.card)
    (hx : x ∈ A) (hxU : x ∉ U) :
    x < height U ^ S.card := by
  apply anchor_lt_pow S U x (height U) hcard
    (fun u hu => hA u (hU hu)) ?_ ?_
  · intro u hu
    apply hsmooth x hx u (hU hu)
    intro h
    exact hxU (h ▸ hu)
  · intro u hu
    exact Finset.le_sup (f := id) hu

/-- **Bounded-gcd height lemma (§3).**

The only external arithmetic input is the explicitly quantified one-set
product divisibility theorem.  No primality assumption on entries of `S` is
needed: nonprimes only increase `S.card`.  `heightThreshold k` is the explicit
polynomial `k + 1 + k * (k * (4*k*(k-1)+1) + 1)`; using `k` deletion rounds
instead of `ceil(log₂(2k))` keeps the final exponent exactly `2k`. -/
theorem bounded_gcd_height (S A : Finset ℕ) (G : ℕ)
    (hdiv : ∀ B : Finset ℕ, sumProd B ∣ delta B * sumLcm B ^ (B.card / 2))
    (hk : 2 ≤ S.card) (hG : 0 < G) (hA : Positive A)
    (hsmooth : SmoothSums S A)
    (hgcd : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Nat.gcd x y ≤ G)
    (hcard : heightThreshold S.card < A.card) :
    height A ≤ (2 * G ^ 2) ^ (2 * S.card) := by
  apply bounded_gcd_height_of_divisibility_and_anchor S A G hdiv (by omega) hG hA
    hsmooth hgcd hcard
  have hne : A.Nonempty := Finset.card_pos.mp (by
    unfold heightThreshold at hcard
    omega)
  have hm : height A ∈ A := by
    have h := Finset.sup_mem_of_nonempty (f := id) hne
    simpa [height] using h
  intro U hU hc hnot
  exact outside_lt_anchor_height_pow S A U (height A) hA hsmooth hU hc hm hnot

/-- The explicit threshold used above is at most `5k^4` for `k ≥ 2`.
This convenient relaxed polynomial is the one used in the later trimming and
height-descent bookkeeping. -/
theorem heightThreshold_le_five_mul_pow_four (k : ℕ) (hk : 2 ≤ k) :
    heightThreshold k ≤ 5 * k ^ 4 := by
  have hpred : k - 1 ≤ k := Nat.sub_le k 1
  have hb : bucketLimit k ≤ 4 * k * k + 1 := by
    unfold bucketLimit
    have hh := Nat.mul_le_mul_left (4 * k) hpred
    nlinarith
  have hd : graphDegreeLimit k ≤ k * (4 * k * k + 1) :=
    Nat.mul_le_mul_left k hb
  have hs : (k + 1) ^ 2 ≤ k ^ 4 := by
    have hk2 : k + 1 ≤ k ^ 2 := by nlinarith
    have hh := Nat.pow_le_pow_left hk2 2
    have heq : (k ^ 2) ^ 2 = k ^ 4 := by rw [← pow_mul]
    exact hh.trans_eq heq
  unfold heightThreshold
  have hh := Nat.mul_le_mul_left k hd
  nlinarith

/-- The same height conclusion with the convenient polynomial threshold
`5k^4` in place of the slightly smaller explicit `heightThreshold k`. -/
theorem bounded_gcd_height_of_five_mul_pow_four (S A : Finset ℕ) (G : ℕ)
    (hdiv : ∀ B : Finset ℕ, sumProd B ∣ delta B * sumLcm B ^ (B.card / 2))
    (hk : 2 ≤ S.card) (hG : 0 < G) (hA : Positive A)
    (hsmooth : SmoothSums S A)
    (hgcd : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Nat.gcd x y ≤ G)
    (hcard : 5 * S.card ^ 4 < A.card) :
    height A ≤ (2 * G ^ 2) ^ (2 * S.card) := by
  apply bounded_gcd_height S A G hdiv hk hG hA hsmooth hgcd
  exact (heightThreshold_le_five_mul_pow_four S.card hk).trans_lt hcard

/-- Finite-power form of the intended fourth-root contraction: if
`G^(16k) ≤ M`, then `height A` to the fourth power is at most `2^(8k) * M`.
For `M = 2H` this is precisely the contraction used after valuation trimming. -/
theorem bounded_gcd_height_fourth_power (S A : Finset ℕ) (G M : ℕ)
    (hdiv : ∀ B : Finset ℕ, sumProd B ∣ delta B * sumLcm B ^ (B.card / 2))
    (hk : 2 ≤ S.card) (hG : 0 < G) (hA : Positive A)
    (hsmooth : SmoothSums S A)
    (hgcd : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Nat.gcd x y ≤ G)
    (hcard : heightThreshold S.card < A.card) (hscale : G ^ (16 * S.card) ≤ M) :
    height A ^ 4 ≤ (2 : ℕ) ^ (8 * S.card) * M := by
  have hb := bounded_gcd_height S A G hdiv hk hG hA hsmooth hgcd hcard
  calc
    height A ^ 4 ≤ ((2 * G ^ 2) ^ (2 * S.card)) ^ 4 := Nat.pow_le_pow_left hb _
    _ = (2 : ℕ) ^ (8 * S.card) * G ^ (16 * S.card) := by
      rw [← pow_mul, mul_pow, ← pow_mul]
      congr 1 <;> congr 1 <;> ring
    _ ≤ (2 : ℕ) ^ (8 * S.card) * M := Nat.mul_le_mul_left _ hscale

/-- Fourth-root contraction without a separately chosen gcd bound: it is
enough to bound the `16k`-th power of each pairwise gcd. The proof takes the
maximum of those gcds and applies `bounded_gcd_height_fourth_power`. -/
theorem bounded_gcd_height_fourth_power_of_pairwise_pow (S A : Finset ℕ) (M : ℕ)
    (hdiv : ∀ B : Finset ℕ, sumProd B ∣ delta B * sumLcm B ^ (B.card / 2))
    (hk : 2 ≤ S.card) (hA : Positive A) (hsmooth : SmoothSums S A)
    (hcard : heightThreshold S.card < A.card)
    (hscale : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      (Nat.gcd x y) ^ (16 * S.card) ≤ M) :
    height A ^ 4 ≤ (2 : ℕ) ^ (8 * S.card) * M := by
  let P : Finset (ℕ × ℕ) := (A ×ˢ A).filter fun xy => xy.1 ≠ xy.2
  let G := P.sup fun xy => Nat.gcd xy.1 xy.2
  have hAcard : 1 < A.card := by
    unfold heightThreshold at hcard
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hAcard
  have hpair : (x, y) ∈ P := by simp [P, hx, hy, hxy]
  have hPne : P.Nonempty := ⟨(x, y), hpair⟩
  have hgle : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → Nat.gcd u v ≤ G := by
    intro u hu v hv huv
    have huvP : (u, v) ∈ P := by simp [P, hu, hv, huv]
    exact Finset.le_sup (f := fun xy : ℕ × ℕ => Nat.gcd xy.1 xy.2) huvP
  have hG : 0 < G :=
    lt_of_lt_of_le (Nat.gcd_pos_of_pos_left y (hA x hx)) (hgle x hx y hy hxy)
  obtain ⟨ab, hab, hmax⟩ := Finset.exists_mem_eq_sup P hPne
    (fun xy : ℕ × ℕ => Nat.gcd xy.1 xy.2)
  have hab' : ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 ≠ ab.2 := by
    simpa [P, and_assoc] using hab
  have hGscale : G ^ (16 * S.card) ≤ M := by
    change (P.sup fun xy => Nat.gcd xy.1 xy.2) ^ (16 * S.card) ≤ M
    rw [hmax]
    exact hscale ab.1 hab'.1 ab.2 hab'.2.1 hab'.2.2
  exact bounded_gcd_height_fourth_power S A G M hdiv hk hG hA hsmooth hgle hcard hGscale

end Erdos126Support.BoundedHeight
