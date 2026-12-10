import Submission.SmallGeometry

/-!
# The projected cups–caps upper bound

After removing the anchor in `Small.enumerate`, we seek either an `n`-cap or an
`(n-1)`-cup in radial order. Pascal induction needs only the signs of consecutive
triples. The packet property then propagates the sign to every triple of the
chain. We store a cap in reverse order: this both makes the two extension steps
symmetric and puts the cap in positive polygon order.
-/

open EuclideanGeometry Erdos107.Small

namespace Erdos107

section Chains

variable {α : Type*} [LinearOrder α]

/-- A chain of `k+2` vertices; only consecutive triples are tested. -/
private structure Chain (T : α → α → α → Prop) (s : Finset α) (k : ℕ) where
  seq : Fin (k+2) → α
  inc : StrictMono seq
  mem : ∀ i, seq i ∈ s
  step : ∀ i : Fin k, T (seq i.castSucc.castSucc) (seq i.succ.castSucc) (seq i.succ.succ)

private abbrev revNeg (T : α → α → α → Prop) (x y z : αᵒᵈ) : Prop := ¬ T z y x

variable {T : α → α → α → Prop} {s u : Finset α} {k : ℕ}

private def Chain.weaken (c : Chain T s k) (h : s ⊆ u) : Chain T u k :=
  { c with mem := fun i => h (c.mem i) }

private theorem pair_chain (T : α → α → α → Prop) (h : 1 < s.card) : Nonempty (Chain T s 0) :=
  ⟨s.orderEmbOfCardLe h, (s.orderEmbOfCardLe h).strictMono, s.orderEmbOfCardLe_mem h, fun i => i.elim0⟩

private def Chain.prepend (c : Chain T s k) {x : α} (hx : x ∈ s) (hlt : x < c.seq 0)
    (ht : T x (c.seq 0) (c.seq 1)) : Chain T s (k+1) where
  seq := Fin.cons x c.seq
  inc := Fin.strictMono_cons.mpr ⟨fun j => hlt.trans_le (c.inc.monotone (Fin.zero_le j)), c.inc⟩
  mem := Fin.cases hx c.mem
  step := Fin.cases ht c.step

/-- Partition into the starts of reverse caps of length `a+2` and the other
vertices. A cup starting in the first part shares its start with such a cap:
the triple at the join extends one chain or the other. -/
private theorem cups_caps (T : α → α → α → Prop) (a b : ℕ) (s : Finset α)
    (hs : (a+b).choose a < s.card) :
    Nonempty (Chain (revNeg T) s a) ∨ Nonempty (Chain T s b) := by
  classical
  induction a, b using Nat.pincerRecursion generalizing s with
  | Ha0 a => exact Or.inr (pair_chain T (by simpa using hs))
  | H0b b =>
    rw [Nat.choose_zero_right] at hs
    exact Or.inl (pair_chain (revNeg T) hs)
  | H a b ih₁ ih₂ =>
    let starts (x : α) := ∃ c : Chain (revNeg T) s a, c.seq 0 = x
    let A := s.filter starts
    let B := s.filter fun x => ¬ starts x
    have hA : A ⊆ s := Finset.filter_subset ..
    have hB : B ⊆ s := Finset.filter_subset ..
    have hsum : A.card + B.card = s.card := Finset.card_filter_add_card_filter_not starts
    rw [Nat.succ_add, Nat.choose_succ_succ] at hs
    by_cases hb : (a + b.succ).choose a < B.card
    · rcases ih₁ B hb with ⟨⟨c⟩⟩ | ⟨⟨c⟩⟩
      · exact False.elim ((Finset.mem_filter.mp (c.mem 0)).2 ⟨c.weaken hB, rfl⟩)
      · exact Or.inr ⟨c.weaken hB⟩
    · have ha : (a.succ + b).choose a.succ < A.card := by rw [Nat.succ_add_eq_add_succ]; omega
      rcases ih₂ A ha with ⟨⟨c⟩⟩ | ⟨⟨d⟩⟩
      · exact Or.inl ⟨c.weaken hA⟩
      · obtain ⟨c, he⟩ := (Finset.mem_filter.mp (d.mem 0)).2
        by_cases ht : T (c.seq 1) (d.seq 0) (d.seq 1)
        · exact Or.inr ⟨(d.weaken hA).prepend (c.mem 1) (he ▸ c.inc Fin.zero_lt_one) ht⟩
        · exact Or.inl ⟨c.prepend (hA (d.mem 1)) (he ▸ d.inc Fin.zero_lt_one) (he ▸ ht)⟩

/-- The transitivity needed from a triple color. -/
private def Joins (T : α → α → α → Prop) : Prop :=
  ∀ ⦃x y z w⦄, x < y → y < z → z < w → T x y z → T y z w → T x y w ∧ T x z w

private theorem joins_of_packet
    (hp : ∀ ⦃i j k l⦄, i < j → j < k → k < l → Packet (T i j k) (T i j l) (T i k l) (T j k l)) :
    Joins T ∧ Joins (revNeg T) := by
  constructor
  · intro x y z w hxy hyz hzw h₁ h₂
    have h := hp hxy hyz hzw
    exact ⟨h.2.1.1 h₁ h₂, h.2.2.1.1 h₁ h₂⟩
  · intro x y z w hxy hyz hzw h₁ h₂
    have h := hp hzw hyz hxy
    exact ⟨h.2.2.1.2 h₂ h₁, h.2.1.2 h₂ h₁⟩

/-- Split a nonconsecutive triple at a skipped index. Both new triples have
smaller span, and agreement there gives the desired sign by transitivity. -/
private theorem Chain.triple (c : Chain T s k) (join : Joins T) (i j l : Fin (k+2))
    (hij : i < j) (hjl : j < l) : T (c.seq i) (c.seq j) (c.seq l) := by
  by_cases h : i.val + 1 < j.val
  · let t : Fin (k+2) := ⟨i.val + 1, by omega⟩
    have hit : i < t := Nat.lt_succ_self _
    have htj : t < j := h
    exact (join (c.inc hit) (c.inc htj) (c.inc hjl)
      (c.triple join i t j hit htj) (c.triple join t j l htj hjl)).2
  by_cases h' : j.val + 1 < l.val
  · let t : Fin (k+2) := ⟨j.val + 1, by omega⟩
    have hjt : j < t := Nat.lt_succ_self _
    have htl : t < l := h'
    exact (join (c.inc hij) (c.inc hjt) (c.inc htl)
      (c.triple join i j t hij hjt) (c.triple join j t l hjt htl)).1
  let t : Fin k := ⟨i.val, by omega⟩
  have ej : t.succ.castSucc = j := Fin.ext (by change i.val + 1 = j.val; omega)
  have el : t.succ.succ = l := Fin.ext (by change i.val + 1 + 1 = l.val; omega)
  simpa only [show t.castSucc.castSucc = i from rfl, ej, el] using c.step t
termination_by l.val - i.val
decreasing_by all_goals omega

end Chains

/-- The classical Tóth–Valtr projected cups–caps bound: the anchor completes
an `(n-1)`-cup, whereas a reversed `n`-cap already gives a polygon. -/
theorem cups_upper {n : ℕ} (hn : 3 ≤ n) (P : Finset ℝ²)
    (hc : P.card = (2*n-5).choose (n-2) + 2) (hg : NonTrilinear (P : Set ℝ²)) :
    HasConvexNGon n (P : Set ℝ²) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  let N := (m+1+m).choose (m+1) + 1
  have hcard : P.card = N+1 := by
    simpa only [show 2*(m+3)-5 = m+1+m by omega, show m+3-2 = m+1 by omega] using hc
  obtain ⟨p, hm, hnz, anchor, packet⟩ := enumerate hcard hg
  let q := (Fin.succEmb N).trans p
  let T (x y z : Fin N) := 0 < turn (q x) (q y) (q z)
  obtain ⟨cupJoin, capJoin⟩ := joins_of_packet (T := T) (fun {i j k l} => packet i j k l)
  rcases cups_caps T (m+1) m Finset.univ (by simp [N]) with ⟨⟨c⟩⟩ | ⟨⟨c⟩⟩
  · let e : Fin (m+3) ↪ Fin N := ⟨c.seq, c.inc.injective⟩
    apply ngon_of_cycle hn (e.trans q) (fun _ => hm _)
    intro i j k hij hjk
    have hneg : turn (q (c.seq k)) (q (c.seq j)) (q (c.seq i)) < 0 :=
      lt_of_le_of_ne (not_lt.mp (c.triple capJoin i j k hij hjk))
        (hnz _ _ _ (Fin.succ_lt_succ_iff.mpr (c.inc hjk)) (Fin.succ_lt_succ_iff.mpr (c.inc hij)))
    rwa [turn_cycle (q (c.seq i)) (q (c.seq k)) (q (c.seq j)), turn_swap, neg_lt_zero] at hneg
  · let f : Fin (m+3) → Fin (N+1) := Fin.cons 0 (fun i => (c.seq i).succ)
    have hf : StrictMono f := Fin.strictMono_cons.mpr
      ⟨fun _ => Fin.succ_pos _, Fin.strictMono_succ.comp c.inc⟩
    apply ngon_of_cycle hn ((⟨f, hf.injective⟩ : Fin (m+3) ↪ Fin (N+1)).trans p) (fun _ => hm _)
    intro i j k hij hjk
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr ((Fin.zero_le i).trans_lt hij).ne'
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr ((Fin.zero_le _).trans_lt hjk).ne'
    have hjk' := Fin.succ_lt_succ_iff.mp hjk
    cases i using Fin.cases with
    | zero => exact anchor _ _ (c.inc hjk')
    | succ i => exact c.triple cupJoin i j k (Fin.succ_lt_succ_iff.mp hij) hjk'

end Erdos107
