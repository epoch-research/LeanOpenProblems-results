import Submission.Trim184Segment
import Submission.JourneySeal184Words

/-! # Chopping at a fixed edge length, then trimming the two exterior ends

The multiplication-form budget avoids rounding once per chunk. Each split
before the final chunk pays for itself with exactly `L` edges of the input.
-/

namespace EG184.Routing.ShortPaths

variable {V : Type*}

theorem edge_length (p : List V) : (wordEdges p).card = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p =>
      change (edges (b :: p)).length + 1 = _
      change (edges (b :: p)).length = _ at ih
      simp only [List.length_cons] at ih ⊢
      omega

private theorem chop_word (E : Finset (Sym2 V)) (lab : V → Label) (L : ℕ) (hL : 0 < L)
    (c : Col) (p : List V) (hc : Clean E lab (c,p)) :
    ∃ Q : Multiset (Colored V), coloredSum Q = wordEdges p ∧
      (∀ q ∈ Q, Clean E lab q ∧ (wordEdges q.2).card ≤ L) ∧
      Q.card * L ≤ (wordEdges p).card + L := by
  classical
  by_cases h : (wordEdges p).card ≤ L
  · refine ⟨{(c,p)}, Multiset.singleton_bind .., fun q hq ↦ Multiset.mem_singleton.mp hq ▸
      ⟨hc,h⟩, by simp⟩
  have hl : L + 1 < p.length := by rw [edge_length] at h; omega
  let l := p.take L
  have hlen : l.length = L := by simp [l, min_eq_left (show L ≤ p.length by omega)]
  have hdrop : 2 ≤ (p.drop L).length := by simp only [List.length_drop]; omega
  cases hr : p.drop L with
  | nil => simp [hr] at hdrop
  | cons a r =>
    have he : l ++ a :: r = p := hr ▸ List.take_append_drop L p
    have hbal : wordEdges p = wordEdges (l ++ [a]) + wordEdges (a :: r) :=
      he ▸ JourneySeal.wordEdges_cut l a r
    have h₁ : l ++ [a] <+: p := ⟨r, by simpa using he⟩
    have h₂ : a :: r <:+ p := ⟨l, he⟩
    have clean_sub {q : List V} (hs : q.Sublist p) (hn : 2 ≤ q.length)
        (he : wordEdges q ≤ wordEdges p) : Clean E lab (c,q) :=
      ⟨⟨hc.1.1.sublist hs, hn⟩, fun _ hm ↦ hc.2.1 (List.mem_toFinset.mpr
        (Multiset.mem_of_le he (List.mem_toFinset.mp hm))), fun x hx ↦ hc.2.2 x (hs.subset hx)⟩
    have hleft : Clean E lab (c,l ++ [a]) := clean_sub h₁.sublist
      (by simp only [List.length_append, List.length_singleton, hlen]; omega) (hbal ▸ le_self_add)
    have hright : Clean E lab (c,a :: r) := clean_sub h₂.sublist (hr ▸ hdrop) (hbal ▸ le_add_self)
    have hcost : (wordEdges (l ++ [a])).card = L := by rw [edge_length]; simp [hlen]
    obtain ⟨Q, hQ, hg, hn⟩ := chop_word E lab L hL c (a :: r) hright
    refine ⟨(c,l ++ [a]) ::ₘ Q, by simpa only [coloredSum, Multiset.cons_bind, hQ] using hbal.symm,
      Multiset.forall_mem_cons.mpr ⟨⟨hleft,hcost.le⟩,hg⟩, ?_⟩
    rw [Multiset.card_cons, Nat.add_mul, one_mul, hbal, Multiset.card_add, hcost]; omega
termination_by p.length
decreasing_by rw [← he, List.length_append, hlen]; omega

/-- The total budget is the input path count plus one chunk per `L` edges. -/
theorem chop (E : Finset (Sym2 V)) (lab : V → Label) (L : ℕ) (hL : 0 < L)
    (P : Multiset (Colored V)) (hc : ∀ p ∈ P, Clean E lab p) :
    ∃ Q : Multiset (Colored V), coloredSum Q = coloredSum P ∧
      (∀ q ∈ Q, Clean E lab q ∧ (wordEdges q.2).card ≤ L) ∧
      Q.card * L ≤ (coloredSum P).card + P.card * L := by
  induction P using Multiset.induction with
  | empty => exact ⟨0, rfl, by simp, by simp⟩
  | cons cp P ih =>
    obtain ⟨h, ht⟩ := Multiset.forall_mem_cons.mp hc
    obtain ⟨A, hA, ha, na⟩ := chop_word E lab L hL cp.1 cp.2 h
    obtain ⟨B, hB, hb, nb⟩ := ih ht
    refine ⟨A + B, ?_, fun q hq ↦ (Multiset.mem_add.mp hq).elim (ha q) (hb q), ?_⟩
    · simpa only [coloredSum, Multiset.add_bind, Multiset.cons_bind] using congrArg₂ (· + ·) hA hB
    · simp only [Multiset.card_add, Nat.add_mul, coloredSum, Multiset.cons_bind,
        Multiset.card_cons, one_mul] at nb ⊢
      omega

/-- Every edge meets `S`, so `split_segment` with all of `S` available has no
saturation discard. The retained path's length follows from the edge account. -/
theorem trim_chunks (E : Finset (Sym2 V)) (S : Finset V) (lab : V → Label) (L : ℕ)
    (Q : Multiset (Colored V)) (hS : ∀ e ∈ E, ∃ x ∈ e, x ∈ S)
    (hc : ∀ q ∈ Q, Clean E lab q ∧ (wordEdges q.2).card ≤ L) :
    ∃ (P : Multiset (Colored V)) (B : Multiset (Sym2 V)), coloredSum P + B = coloredSum Q ∧
      (∀ p ∈ P, Clean E lab p ∧ terminalIn S p.2 ∧ (wordEdges p.2).card ≤ L) ∧
      P.card ≤ Q.card ∧ B.card ≤ 2 * Q.card := by
  classical
  induction Q using Multiset.induction with
  | empty => exact ⟨0, 0, rfl, by simp, by simp, by simp⟩
  | cons q Q ih =>
    obtain ⟨⟨hq, hl⟩, ht⟩ := Multiset.forall_mem_cons.mp hc
    obtain ⟨A, X, T, he, ha, hn, nt, hx⟩ := Trimming.split_segment E lab S S q hq hS
    have hzero : X = 0 := Multiset.eq_zero_of_forall_notMem fun e hm ↦ by
      obtain ⟨_, _, hs, hns⟩ := hx e hm
      exact hns hs
    rw [hzero, add_zero] at he
    obtain ⟨P, B, hbal, hp, np, nb⟩ := ih ht
    refine ⟨A + P, T + B, ?_, ?_, ?_, ?_⟩
    · simp only [coloredSum, Multiset.add_bind, Multiset.cons_bind] at he hbal ⊢
      rw [← he, ← hbal]; ac_rfl
    · intro p hm
      rcases Multiset.mem_add.mp hm with hm | hm
      · have hle : wordEdges p.2 ≤ coloredSum A := Multiset.le_bind A hm
        exact ⟨(ha p hm).1, (ha p hm).2, (Multiset.card_le_card (hle.trans le_self_add)).trans
          (he ▸ hl)⟩
      · exact hp p hm
    · rw [Multiset.card_add, Multiset.card_cons]; omega
    · rw [Multiset.card_add, Multiset.card_cons]; omega

end EG184.Routing.ShortPaths
