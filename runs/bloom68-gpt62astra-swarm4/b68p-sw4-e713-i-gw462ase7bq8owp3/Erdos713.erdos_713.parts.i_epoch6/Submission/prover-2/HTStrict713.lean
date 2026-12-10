import Mathlib

/-! # Clique charges and strict maxima in closed patches

`G` is the host graph and `Γ` is the patch graph, on the same finite vertex type.
All pairs and paths in the sums are ordered. No regularity, degree bound, or
transitivity assumption on either graph is needed.
-/

namespace HT713

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]

/-- Size of the part of the closed `Γ`-patch about `y` seen by `x` in `G`. -/
def p (G Γ : SimpleGraph V) (x y : V) : ℕ :=
  (G.neighborFinset x ∩ insert y (Γ.neighborFinset y)).card

/-- The possible middle vertices of an ordered two-edge walk with ends `x,z`. -/
def commonN (G : SimpleGraph V) (x z : V) : Finset V :=
  G.neighborFinset x ∩ G.neighborFinset z

/-- A bad pair has distinct ends and its common neighbors are not a `Γ`-clique. -/
def Bad (G Γ : SimpleGraph V) (x z : V) : Prop :=
  x ≠ z ∧ ¬ (commonN G x z : Set V).Pairwise Γ.Adj

/-- Number of ordered wedges with bad endpoint pair. -/
def badW (G Γ : SimpleGraph V) : ℕ :=
  ∑ x, ∑ z, if Bad G Γ x z then (commonN G x z).card else 0

/-- Both orientations of every edge of `G`. -/
def arcs (G : SimpleGraph V) : Finset (V × V) :=
  univ.filter fun a => G.Adj a.1 a.2

@[simp] theorem mem_commonN (G : SimpleGraph V) {x y z : V} :
    y ∈ commonN G x z ↔ G.Adj x y ∧ G.Adj z y := by simp [commonN]

@[simp] theorem mem_arcs (G : SimpleGraph V) {a : V × V} :
    a ∈ arcs G ↔ G.Adj a.1 a.2 := by simp [arcs]

theorem card_arcs (G : SimpleGraph V) : (arcs G).card = 2 * G.edgeFinset.card :=
  G.two_mul_card_edgeFinset.symm

theorem one_le_p_of_adj (G Γ : SimpleGraph V) {x y : V} (h : G.Adj x y) :
    1 ≤ p G Γ x y :=
  card_pos.mpr ⟨y, by simp [h]⟩

theorem pairwise_of_not_bad (G Γ : SimpleGraph V) {x z : V}
    (hxz : x ≠ z) (h : ¬ Bad G Γ x z) : (commonN G x z : Set V).Pairwise Γ.Adj :=
  by_contra fun hn => h ⟨hxz, hn⟩

/-- Every common neighbor lies in the same closed patch as the specified join `y`. -/
theorem commonN_subset_patch (G Γ : SimpleGraph V) {x y z : V}
    (hxz : x ≠ z) (h : ¬ Bad G Γ x z) (hy : y ∈ commonN G x z) :
    commonN G x z ⊆ G.neighborFinset x ∩ insert y (Γ.neighborFinset y) := by
  intro w hw
  refine mem_inter.mpr ⟨(mem_inter.mp hw).1, ?_⟩
  by_cases he : w = y
  · simp [he]
  · exact mem_insert_of_mem <| (Γ.mem_neighborFinset y w).mpr
      (pairwise_of_not_bad G Γ hxz h hy hw (Ne.symm he))

theorem commonN_card_le_p (G Γ : SimpleGraph V) {x y z : V}
    (hxz : x ≠ z) (h : ¬ Bad G Γ x z) (hy : y ∈ commonN G x z) :
    (commonN G x z).card ≤ p G Γ x y :=
  card_le_card (commonN_subset_patch G Γ hxz h hy)

section ArcScore

variable {A : Type*} [AddCommMonoid A]

theorem sum_arcs_eq_sum_neighbors (G : SimpleGraph V) (f : V → V → A) :
    ∑ a ∈ arcs G, f a.1 a.2 = ∑ x, ∑ y ∈ G.neighborFinset x, f x y := by
  rw [arcs, sum_filter, Fintype.sum_prod_type]
  simp_rw [G.neighborFinset_eq_filter, sum_filter]

/-- Double-count `x-y-z` by its ends, keeping a weight on its first arc. -/
theorem sum_arcs_degree_smul (G : SimpleGraph V) (w : V → V → A) :
    ∑ a ∈ arcs G, G.degree a.2 • w a.1 a.2 =
      ∑ x, ∑ z, ∑ y ∈ commonN G x z, w x y := by
  rw [sum_arcs_eq_sum_neighbors G (fun x y => G.degree y • w x y)]
  refine sum_congr rfl fun x _ => ?_
  calc
    ∑ y ∈ G.neighborFinset x, G.degree y • w x y =
        ∑ y ∈ G.neighborFinset x, ∑ z, if G.Adj z y then w x y else 0 := by
          refine sum_congr rfl fun y _ => ?_
          have hf : (univ.filter fun z => G.Adj z y) = G.neighborFinset y := by
            ext z; simp [G.adj_comm z y]
          rw [← sum_filter, hf, sum_const, G.card_neighborFinset_eq_degree]
    _ = ∑ z, ∑ y ∈ G.neighborFinset x, if G.Adj z y then w x y else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun z _ => ?_
      have hf : ((G.neighborFinset x).filter fun y => G.Adj z y) = commonN G x z := by
        ext y; simp
      rw [← sum_filter, hf]

/-- The local weighted charge on a good pair is at most one (also for an empty join). -/
theorem common_score_le_one (G Γ : SimpleGraph V) {x z : V}
    (hxz : x ≠ z) (hg : ¬ Bad G Γ x z) :
    ∑ y ∈ commonN G x z, (1 : ℝ) / p G Γ x y ≤ 1 := by
  by_cases hc : (commonN G x z).Nonempty
  · have hp : (0 : ℝ) < (commonN G x z).card := by exact_mod_cast card_pos.mpr hc
    calc
      _ ≤ ∑ _y ∈ commonN G x z, (1 : ℝ) / (commonN G x z).card :=
        sum_le_sum fun y hy => one_div_le_one_div_of_le hp
          (by exact_mod_cast commonN_card_le_p G Γ hxz hg hy)
      _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_one_div, div_self hp.ne']
  · simp [not_nonempty_iff_eq_empty.mp hc]

/-- On a bad or diagonal pair, each actual wedge still costs at most one. -/
theorem common_score_le_card (G Γ : SimpleGraph V) (x z : V) :
    ∑ y ∈ commonN G x z, (1 : ℝ) / p G Γ x y ≤ (commonN G x z).card := by
  calc
    _ ≤ ∑ _y ∈ commonN G x z, (1 : ℝ) := sum_le_sum fun y hy => by
      have hp : (1 : ℝ) ≤ p G Γ x y := by
        exact_mod_cast one_le_p_of_adj G Γ ((mem_commonN G).mp hy).1
      exact (div_le_one₀ (lt_of_lt_of_le zero_lt_one hp)).mpr hp
    _ = _ := by simp

end ArcScore

/-- Charge a constant per pair, the whole join on bad pairs, and the degree on the diagonal. -/
private def pairBound (G Γ : SimpleGraph V) (k : ℕ) (x z : V) : ℕ :=
  k + (if Bad G Γ x z then (commonN G x z).card else 0) + (if z = x then G.degree x else 0)

private theorem sum_pairBound (G Γ : SimpleGraph V) (k : ℕ) :
    ∑ x, ∑ z, pairBound G Γ k x z =
      k * (Fintype.card V)^2 + badW G Γ + 2 * G.edgeFinset.card := by
  simp [pairBound, badW, sum_add_distrib, G.sum_degrees_eq_twice_card_edges]
  ring

/-- Weighted arc bound with the *total join size* of bad pairs as the error term. -/
theorem weighted_arc_score_le (G Γ : SimpleGraph V) :
    ∑ a ∈ arcs G, (G.degree a.2 : ℝ) / p G Γ a.1 a.2 ≤
      (Fintype.card V : ℝ)^2 + badW G Γ + 2 * G.edgeFinset.card := by
  calc
    _ = ∑ x, ∑ z, ∑ y ∈ commonN G x z, (1 : ℝ) / p G Γ x y := by
      simpa only [nsmul_eq_mul, mul_one_div] using
        (sum_arcs_degree_smul G (fun x y => (1 : ℝ) / p G Γ x y))
    _ ≤ ∑ x, ∑ z, (pairBound G Γ 1 x z : ℝ) := by
      refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
      by_cases hxz : x = z
      · subst z
        refine (common_score_le_card G Γ x x).trans ?_
        exact_mod_cast (by simp [pairBound, Bad, commonN] :
          (commonN G x x).card ≤ pairBound G Γ 1 x x)
      · by_cases hb : Bad G Γ x z
        · refine (common_score_le_card G Γ x z).trans ?_
          exact_mod_cast (by simp [pairBound, hb, Ne.symm hxz] :
            (commonN G x z).card ≤ pairBound G Γ 1 x z)
        · simpa [pairBound, hb, Ne.symm hxz] using common_score_le_one G Γ hxz hb
    _ = _ := by exact_mod_cast (by simpa only [one_mul] using sum_pairBound G Γ 1)

/-! ## The directed removed relation -/

/-- `y` beats every distinct competitor seen by `x` in the patch about `y`.
The comparison is in the reverse direction: its values are `p z x` and `p y x`. -/
def StrictMax (G Γ : SimpleGraph V) (x y : V) : Prop :=
  ∀ z, z ≠ y → G.Adj x z → Γ.Adj y z → p G Γ z x < p G Γ y x

/-- The sources of `R`-arcs entering `y`. -/
def inNbr (R : V → V → Prop) (y : V) : Finset V := univ.filter fun x => R x y

/-- Common targets of two sources of `R`. -/
def commonOut (R : V → V → Prop) (x z : V) : Finset V :=
  univ.filter fun y => R x y ∧ R z y

/-- Ordered pairs counted by a directed relation (which need not be symmetric). -/
def removedArcs (R : V → V → Prop) : Finset (V × V) :=
  univ.filter fun a => R a.1 a.2

@[simp] theorem mem_inNbr (R : V → V → Prop) {x y : V} : x ∈ inNbr R y ↔ R x y := by
  simp [inNbr]

@[simp] theorem mem_commonOut (R : V → V → Prop) {x y z : V} :
    y ∈ commonOut R x z ↔ R x y ∧ R z y := by simp [commonOut]

theorem commonOut_subset_commonN (G : SimpleGraph V) (R : V → V → Prop)
    (hR : ∀ ⦃x y⦄, R x y → G.Adj x y) (x z : V) : commonOut R x z ⊆ commonN G x z := by
  intro y hy
  exact (mem_commonN G).mpr ⟨hR ((mem_commonOut R).mp hy).1, hR ((mem_commonOut R).mp hy).2⟩

/-- Two strict-max neighbors of the same source cannot be joined in `Γ`. -/
theorem strictMax_not_adj (G Γ : SimpleGraph V) {x y t : V}
    (hy : G.Adj x y) (ht : G.Adj x t) (my : StrictMax G Γ x y) (mt : StrictMax G Γ x t) :
    ¬ Γ.Adj y t := fun h => (my t h.ne.symm ht h).not_gt (mt y h.ne hy h.symm)

/-- Any subset of a good join satisfying the low-or-strict rule at `x` has size
at most `max k 1`: one low member bounds the *entire* join, and otherwise the
strict maxima form an independent subset of a clique. No rule at `z` is used. -/
theorem join_subset_card_le_max (G Γ : SimpleGraph V) {x z : V} {T : Finset V} {k : ℕ}
    (hxz : x ≠ z) (hg : ¬ Bad G Γ x z) (hT : T ⊆ commonN G x z)
    (hrule : ∀ y ∈ T, p G Γ x y ≤ k ∨ StrictMax G Γ x y) : T.card ≤ max k 1 := by
  by_cases hl : ∃ y ∈ T, p G Γ x y ≤ k
  · obtain ⟨y, hy, hlow⟩ := hl
    exact (card_le_card hT).trans ((commonN_card_le_p G Γ hxz hg (hT hy)).trans
      (hlow.trans (le_max_left _ _)))
  · have hm (y : V) (hy : y ∈ T) : StrictMax G Γ x y :=
      (hrule y hy).resolve_left fun h => hl ⟨y, hy, h⟩
    refine (card_le_one.mpr ?_).trans (le_max_right _ _)
    intro y hy t ht
    by_contra hyt
    exact strictMax_not_adj G Γ ((mem_commonN G).mp (hT hy)).1
      ((mem_commonN G).mp (hT ht)).1 (hm y hy) (hm t ht)
      (pairwise_of_not_bad G Γ hxz hg (hT hy) (hT ht) hyt)

/-- Double-count triples `R x y ∧ R z y`, including equal sources. -/
theorem sum_inNbr_sq_eq_sum_commonOut (R : V → V → Prop) :
    ∑ y, (inNbr R y).card ^ 2 = ∑ x, ∑ z, (commonOut R x z).card := by
  have hd (y : V) : (inNbr R y).card = ∑ x, if R x y then 1 else 0 := by simp [inNbr]
  calc
    _ = ∑ y, ∑ x, ∑ z, if R x y ∧ R z y then 1 else 0 := by
      refine sum_congr rfl fun y _ => ?_
      rw [sq, hd, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      by_cases h : R x y <;> simp [h]
    _ = ∑ x, ∑ z, ∑ y, if R x y ∧ R z y then 1 else 0 := by
      rw [sum_comm]; exact sum_congr rfl fun x _ => sum_comm
    _ = _ := by simp [commonOut]

/-- General cutoff version, using the sharper `max k 1` good-pair charge. -/
theorem removed_inNbr_sq_le_max (G Γ : SimpleGraph V) (R : V → V → Prop) (k : ℕ)
    (hR : ∀ ⦃x y⦄, R x y → G.Adj x y)
    (hrule : ∀ ⦃x y⦄, R x y → p G Γ x y ≤ k ∨ StrictMax G Γ x y) :
    ∑ y, (inNbr R y).card ^ 2 ≤
      max k 1 * (Fintype.card V)^2 + badW G Γ + 2 * G.edgeFinset.card := by
  rw [sum_inNbr_sq_eq_sum_commonOut, ← sum_pairBound]
  refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
  have hs := commonOut_subset_commonN G R hR x z
  have hc := card_le_card hs
  by_cases hxz : x = z
  · subst z
    simp only [commonN, inter_self, card_neighborFinset_eq_degree] at hc
    simpa [pairBound, Bad] using hc.trans (Nat.le_add_left _ (max k 1))
  · by_cases hb : Bad G Γ x z
    · simpa [pairBound, hb, Ne.symm hxz] using hc.trans (Nat.le_add_left _ (max k 1))
    · simpa [pairBound, hb, Ne.symm hxz] using
        join_subset_card_le_max G Γ hxz hb hs (fun y hy => hrule ((mem_commonOut R).mp hy).1)

/-- The advertised constant eight for the removed-relation second moment. -/
theorem removed_inNbr_sq_le (G Γ : SimpleGraph V) (R : V → V → Prop)
    (hR : ∀ ⦃x y⦄, R x y → G.Adj x y)
    (hrule : ∀ ⦃x y⦄, R x y → p G Γ x y ≤ 7 ∨ StrictMax G Γ x y) :
    ∑ y, (inNbr R y).card ^ 2 ≤
      8 * (Fintype.card V)^2 + 2 * G.edgeFinset.card + badW G Γ := by
  have h := removed_inNbr_sq_le_max G Γ R 7 hR hrule
  rw [show max 7 1 = 7 by decide] at h
  omega

theorem card_removedArcs (R : V → V → Prop) :
    (removedArcs R).card = ∑ y, (inNbr R y).card := by
  calc
    _ = ∑ a : V × V, if R a.1 a.2 then 1 else 0 := by simp [removedArcs]
    _ = ∑ y, ∑ x, if R x y then 1 else 0 := by rw [Fintype.sum_prod_type, sum_comm]
    _ = _ := by simp [inNbr]

/-- Cauchy–Schwarz in an integral form, also valid on the empty vertex type. -/
theorem removed_card_sq_le (G Γ : SimpleGraph V) (R : V → V → Prop)
    (hR : ∀ ⦃x y⦄, R x y → G.Adj x y)
    (hrule : ∀ ⦃x y⦄, R x y → p G Γ x y ≤ 7 ∨ StrictMax G Γ x y) :
    (removedArcs R).card ^ 2 ≤ Fintype.card V *
      (8 * (Fintype.card V)^2 + 2 * G.edgeFinset.card + badW G Γ) := by
  rw [card_removedArcs]
  exact (by simpa only [card_univ, Nat.cast_id] using
    (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun y => (inNbr R y).card)) :
    (∑ y, (inNbr R y).card)^2 ≤ Fintype.card V * ∑ y, (inNbr R y).card^2).trans
      (Nat.mul_le_mul_left _ (removed_inNbr_sq_le G Γ R hR hrule))

/-- Normalized finite-size removal bound whenever the diagonal and bad mass fit
in `ε n²`. The exponent on the order of the graph is the real power `3/2`. -/
theorem removed_card_le_sqrt_of_error (G Γ : SimpleGraph V) (R : V → V → Prop)
    (hR : ∀ ⦃x y⦄, R x y → G.Adj x y)
    (hrule : ∀ ⦃x y⦄, R x y → p G Γ x y ≤ 7 ∨ StrictMax G Γ x y)
    (ε : ℝ) (herr : 2 * (G.edgeFinset.card : ℝ) + badW G Γ ≤ ε * (Fintype.card V : ℝ)^2) :
    ((removedArcs R).card : ℝ) ≤ Real.sqrt (8 + ε) * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) := by
  let n : ℝ := Fintype.card V
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hsq : ((removedArcs R).card : ℝ)^2 ≤ n *
      (8 * n^2 + 2 * (G.edgeFinset.card : ℝ) + badW G Γ) := by
    dsimp only [n]
    exact_mod_cast removed_card_sq_le G Γ R hR hrule
  change 2 * (G.edgeFinset.card : ℝ) + badW G Γ ≤ ε * n^2 at herr
  calc
    _ ≤ Real.sqrt (n^3 * (8 + ε)) := Real.le_sqrt_of_sq_le (hsq.trans (by
      nlinarith only [mul_le_mul_of_nonneg_left herr hn]))
    _ = Real.sqrt (8 + ε) * n ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_mul (pow_nonneg hn _), mul_comm, Real.sqrt_eq_rpow (n^3),
        ← Real.rpow_natCast_mul hn]
      norm_num

/-- Cauchy–Schwarz with the explicit normalized error; real division is total,
and when `V` is empty there are no removed arcs. -/
theorem removed_card_le_sqrt (G Γ : SimpleGraph V) (R : V → V → Prop)
    (hR : ∀ ⦃x y⦄, R x y → G.Adj x y)
    (hrule : ∀ ⦃x y⦄, R x y → p G Γ x y ≤ 7 ∨ StrictMax G Γ x y) :
    ((removedArcs R).card : ℝ) ≤
      Real.sqrt (8 + (2 * (G.edgeFinset.card : ℝ) + badW G Γ) / (Fintype.card V : ℝ)^2) *
        (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) := by
  by_cases hn : Fintype.card V = 0
  · have h := removed_card_sq_le G Γ R hR hrule
    rw [hn, zero_mul] at h
    have he : (removedArcs R).card = 0 := by nlinarith
    simp [hn, he]
  · apply removed_card_le_sqrt_of_error G Γ R hR hrule
    have hn' : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hn')]

/-! ## Capacity, averaging, and passage to the retained subgraph -/

/-- The integer threshold with `k = ⌊3s/2⌋ - 1` implies the symmetric capacity
bound. Only positivity of `s` is needed to account for truncated subtraction. -/
theorem sym_sum_le_two_mul_of_safe {s u v : ℕ} (hs : 0 < s)
    (hsafe : 2 * max u v + min u v < 2 * (3 * s / 2 - 1 + 2)) : u + v ≤ 2 * s := by
  omega

/-- Arc totals are unchanged on reversing all arcs. -/
theorem sum_arcs_swap {A : Type*} [AddCommMonoid A] (G : SimpleGraph V) (f : V → V → A) :
    ∑ a ∈ arcs G, f a.2 a.1 = ∑ a ∈ arcs G, f a.1 a.2 := by
  apply sum_equiv (Equiv.prodComm V V)
  · rintro ⟨x, y⟩; simp [G.adj_comm x y]
  · rintro ⟨x, y⟩ _; rfl

/-- Sum both sides of the symmetric capacity on arcs, then swap to cancel the factor two. -/
theorem sum_p_le_card_mul (G Γ : SimpleGraph V) (s : ℕ)
    (hcap : ∀ ⦃x y⦄, G.Adj x y → p G Γ x y + p G Γ y x ≤ 2 * s) :
    ∑ a ∈ arcs G, p G Γ a.1 a.2 ≤ (arcs G).card * s := by
  have h := sum_le_sum (s := arcs G) (fun a ha => hcap ((mem_arcs G).mp ha))
  rw [sum_add_distrib, sum_arcs_swap G (p G Γ), sum_const, smul_eq_mul] at h
  rw [show (arcs G).card * (2 * s) = 2 * ((arcs G).card * s) by ring] at h
  omega

/-- `E U ≤ 1` for `U(x,y) = p(x,y)/s` under the uniform measure on directed
arcs. With Mathlib's total division and finite average, this includes the cases
of no arcs or `s = 0`, so a caller need not supply positivity hypotheses. -/
theorem arc_mean_p_div_le_one (G Γ : SimpleGraph V) (s : ℕ)
    (hcap : ∀ ⦃x y⦄, G.Adj x y → p G Γ x y + p G Γ y x ≤ 2 * s) :
    (arcs G).expect (fun a => (p G Γ a.1 a.2 : ℝ) / s) ≤ 1 := by
  rw [expect_eq_sum_div_card, ← sum_div]
  by_cases ha : (arcs G).card = 0
  · simp [ha]
  by_cases hs : s = 0
  · simp [hs]
  have ha' : 0 < ((arcs G).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
  apply (div_le_one₀ ha').mpr
  apply (div_le_iff₀ hs').mpr
  exact_mod_cast sum_p_le_card_mul G Γ s hcap

/-- Capacities can only decrease under edge removal, keeping the original `Γ`. -/
theorem p_mono {K G : SimpleGraph V} (hKG : K ≤ G) (Γ : SimpleGraph V) (x y : V) :
    p K Γ x y ≤ p G Γ x y := by
  apply card_le_card
  intro t ht
  exact mem_inter.mpr ⟨(G.mem_neighborFinset x t).mpr
    (hKG ((K.mem_neighborFinset x t).mp (mem_inter.mp ht).1)), (mem_inter.mp ht).2⟩

theorem commonN_mono {K G : SimpleGraph V} (hKG : K ≤ G) (x z : V) :
    commonN K x z ⊆ commonN G x z := by
  intro t ht
  exact (mem_commonN G).mpr ⟨hKG ((mem_commonN K).mp ht).1, hKG ((mem_commonN K).mp ht).2⟩

theorem bad_mono {K G : SimpleGraph V} (hKG : K ≤ G) (Γ : SimpleGraph V) {x z : V}
    (hb : Bad K Γ x z) : Bad G Γ x z :=
  ⟨hb.1, fun hc => hb.2 (Set.Pairwise.mono (Finset.coe_subset.mpr (commonN_mono hKG x z)) hc)⟩

/-- The *mass*, not just the set, of exceptional pairs is monotone under removal. -/
theorem badW_mono {K G : SimpleGraph V} (hKG : K ≤ G) (Γ : SimpleGraph V) : badW K Γ ≤ badW G Γ := by
  refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
  by_cases h : Bad K Γ x z
  · simpa only [if_pos h, if_pos (bad_mono hKG Γ h)] using card_le_card (commonN_mono hKG x z)
  · simp [h]

/-- The retained graph's score can be bounded by the *original* exceptional mass. -/
theorem weighted_arc_score_le_of_le {K G : SimpleGraph V} (hKG : K ≤ G) (Γ : SimpleGraph V) :
    ∑ a ∈ arcs K, (K.degree a.2 : ℝ) / p K Γ a.1 a.2 ≤
      (Fintype.card V : ℝ)^2 + badW G Γ + 2 * K.edgeFinset.card := by
  refine (weighted_arc_score_le K Γ).trans ?_
  gcongr
  exact badW_mono hKG Γ

end
end HT713
