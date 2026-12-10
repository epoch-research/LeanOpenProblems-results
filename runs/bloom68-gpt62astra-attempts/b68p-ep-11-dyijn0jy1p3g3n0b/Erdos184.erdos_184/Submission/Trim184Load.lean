import Submission.Trim184Segment

/-! # Capping terminal multiplicities across the entire family

The exceptional edges always have a witness among the *current* saturated
terminals. This remains true later since adding a path never decreases any
terminal multiplicity. The two boundary edges per input word have a separate
account and do not need such witnesses.
-/

namespace EG184.Routing.Trimming

variable {V : Type*}

theorem terminal_mem {F : Finset V} {p : List V} (ht : terminalIn F p) {v : V} (hv : v ∈ ends p) :
    v ∈ F := by
  rcases List.mem_append.mp (Multiset.mem_coe.mp hv) with h | h
  · exact ht.1 v (Option.mem_toList.mp h)
  · exact ht.2 v (Option.mem_toList.mp h)

private theorem ends_nodup {p : List V} (hp : path p) : (ends p).Nodup := by
  obtain ⟨hn, hl⟩ := hp
  cases p with
  | nil => simp at hl
  | cons a l =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      have hh := List.getLast?_eq_some_getLast (l := b :: l) (by simp)
      have hne : a ≠ (b :: l).getLast (by simp) := fun h ↦
        (List.nodup_cons.mp hn).1 (h ▸ List.getLast_mem (by simp))
      simp [ends, List.getLast?_cons_cons, hh, hne]

open scoped Classical in
private theorem load_le_card (Q : Multiset (Colored V)) (hp : ∀ q ∈ Q, path q.2) (v : V) :
    (coloredEnds Q).count v ≤ Q.card := by
  induction Q using Multiset.induction with
  | empty => simp [coloredEnds]
  | cons q Q ih =>
    obtain ⟨hq, hQ⟩ := Multiset.forall_mem_cons.mp hp
    have h₁ := Multiset.nodup_iff_count_le_one.mp (ends_nodup hq) v
    have h₂ := ih hQ
    simp only [coloredEnds, Multiset.cons_bind, Multiset.count_add, Multiset.card_cons] at h₂ ⊢
    omega

theorem coloredEnds_card_le (Q : Multiset (Colored V)) : (coloredEnds Q).card ≤ 2 * Q.card := by
  induction Q using Multiset.induction with
  | empty => simp [coloredEnds]
  | cons q Q ih =>
    have hq : (ends q.2).card ≤ 2 := by
      cases h : q.2.head? <;> cases k : q.2.getLast? <;> simp [ends, h, k]
    simp only [coloredEnds, Multiset.cons_bind, Multiset.card_add, Multiset.card_cons] at ih ⊢
    omega

/-- `R` is the input processed so far, `P` the retained words, `X` the
edges charged to saturation, and `B` the singleton-edge budget. -/
structure Account (E : Finset (Sym2 V)) (S : Finset V) (lab : V → Label) (D : ℕ)
    (R P : Multiset (Colored V)) (X B : Multiset (Sym2 V)) : Prop where
  balance : coloredSum P + X + B = coloredSum R
  valid : ∀ cp ∈ P, Clean E lab cp ∧ terminalIn S cp.2
  size : P.card ≤ R.card
  load : open scoped Classical in ∀ v, (coloredEnds P).count v ≤ D
  boundary : B.card ≤ 2 * R.card
  covered : open scoped Classical in ∀ e ∈ X, ∃ v ∈ e, v ∈ S ∧ D ≤ (coloredEnds P).count v

/-- Process a family with an arbitrary integral cap `D`. Colors do not
get separate counters. -/
theorem trim_account (E : Finset (Sym2 V)) (S : Finset V) (lab : V → Label) (D : ℕ)
    (R : Multiset (Colored V)) (hS : ∀ e ∈ E, ∃ x ∈ e, x ∈ S)
    (hR : ∀ cp ∈ R, Clean E lab cp) :
    ∃ P X B, Account E S lab D R P X B := by
  classical
  induction R using Multiset.induction with
  | empty =>
    refine ⟨0, 0, 0, ?_⟩
    constructor <;> simp [coloredSum, coloredEnds]
  | cons cp R ih =>
    obtain ⟨hc, hR⟩ := Multiset.forall_mem_cons.mp hR
    obtain ⟨P, X, B, old⟩ := ih hR
    let F := S.filter (fun v ↦ (coloredEnds P).count v < D)
    have sub : F ⊆ S := Finset.filter_subset ..
    obtain ⟨Q, Y, T, hbal, hvalid, hsize, hb, hcover⟩ := split_segment E lab S F cp hc hS
    have add_load (v : V) : (coloredEnds (Q + P)).count v =
        (coloredEnds Q).count v + (coloredEnds P).count v := by
      simp only [coloredEnds, Multiset.add_bind, Multiset.count_add]
    have mono_load (v : V) : (coloredEnds P).count v ≤ (coloredEnds (Q + P)).count v := by
      rw [add_load]; exact Nat.le_add_left ..
    refine ⟨Q + P, Y + X, T + B, ?_⟩
    constructor
    · change (Q + P).bind _ + _ + _ = (cp ::ₘ R).bind _
      rw [Multiset.add_bind, Multiset.cons_bind]
      change coloredSum Q + coloredSum P + (Y + X) + (T + B) = wordEdges cp.2 + coloredSum R
      rw [← hbal, ← old.balance]; ac_rfl
    · intro q hq
      rcases Multiset.mem_add.mp hq with hm | hm
      · obtain ⟨hcq, hl, hr⟩ := hvalid q hm
        exact ⟨hcq, fun x hx ↦ sub (hl x hx), fun x hx ↦ sub (hr x hx)⟩
      · exact old.valid q hm
    · rw [Multiset.card_add, Multiset.card_cons]
      have := old.size; omega
    · intro v
      rw [add_load]
      by_cases hv : v ∈ coloredEnds Q
      · obtain ⟨q, hm, hqv⟩ := Multiset.mem_bind.mp hv
        have hf : v ∈ F := terminal_mem (hvalid q hm).2 hqv
        have hlt := (Finset.mem_filter.mp hf).2
        have h₁ := (load_le_card Q (fun q hq ↦ (hvalid q hq).1.1) v).trans hsize
        omega
      · rw [Multiset.count_eq_zero_of_notMem hv, zero_add]; exact old.load v
    · rw [Multiset.card_add, Multiset.card_cons]
      have := old.boundary; omega
    · intro e he
      rcases Multiset.mem_add.mp he with hm | hm
      · obtain ⟨v, hve, hvs, hnf⟩ := hcover e hm
        exact ⟨v, hve, hvs, (le_of_not_gt fun h ↦ hnf (Finset.mem_filter.mpr ⟨hvs,h⟩)).trans
          (mono_load v)⟩
      · obtain ⟨v, hve, hvs, hfull⟩ := old.covered e hm
        exact ⟨v, hve, hvs, hfull.trans (mono_load v)⟩

end EG184.Routing.Trimming
