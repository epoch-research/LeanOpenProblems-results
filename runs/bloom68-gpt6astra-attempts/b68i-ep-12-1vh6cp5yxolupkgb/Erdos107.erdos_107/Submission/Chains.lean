import Submission.CapCup

/-! From consecutive triples to all triples for a transitive planar relation. -/

namespace ESExistence

variable {α : Type*} [LinearOrder α] {R : α → α → α → Prop}

lemma pairwise_of_triplewise
    (htrans : ∀ a b c d, a < b → b < c → c < d → R a b c → R b c d →
      R a b d ∧ R a c d)
    {a b c : α} {t : List α} (hab : a < b)
    (hs : (b :: c :: t).Pairwise (· < ·))
    (ht : (b :: c :: t).Triplewise R) (hr : R a b c) :
    (b :: c :: t).Pairwise (R a) := by
  induction t generalizing a b c with
  | nil => simpa using hr
  | cons d t ih =>
    obtain ⟨hb, hst⟩ := List.pairwise_cons.mp hs
    obtain ⟨hc, hstt⟩ := List.pairwise_cons.mp hst
    obtain ⟨hbt, htt⟩ := List.triplewise_cons.mp ht
    obtain ⟨hbc, _⟩ := List.pairwise_cons.mp hbt
    have hbc' : b < c := hb c (by simp)
    have hcd : c < d := hc d (by simp)
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hr
      · exact (htrans a b c z hab hbc' (hc z hz) hr (hbc z hz)).1
    · exact ih (hab.trans hbc') hst htt
        (htrans a b c d hab hbc' hcd hr (hbc d (by simp))).2

lemma triplewise_of_chain3
    (htrans : ∀ a b c d, a < b → b < c → c < d → R a b c → R b c d →
      R a b d ∧ R a c d)
    {l : List α} (hs : l.Pairwise (· < ·)) (hc : l.Chain3' R) :
    l.Triplewise R := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      cases l with
      | nil => simp
      | cons c t =>
        obtain ⟨hr, hct⟩ := List.chain3'_cons.mp hc
        obtain ⟨ha, hst⟩ := List.pairwise_cons.mp hs
        have htt := ih hst hct
        exact .cons (pairwise_of_triplewise htrans (ha b (by simp)) hst htt hr) htt

lemma chain3_imp_sorted {Q : α → α → α → Prop}
    (himp : ∀ a b c, a < b → b < c → R a b c → Q a b c)
    {l : List α} (hs : l.Pairwise (· < ·)) (hc : l.Chain3' R) : l.Chain3' Q := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => trivial
    | cons b l =>
      cases l with
      | nil => exact .nil
      | cons c t =>
        obtain ⟨hr, hct⟩ := List.chain3'_cons.mp hc
        obtain ⟨ha, hst⟩ := List.pairwise_cons.mp hs
        apply List.chain3'_cons.mpr
        exact ⟨himp a b c (ha b (by simp))
          ((List.pairwise_cons.mp hst).1 c (by simp)) hr, ih hst hct⟩

end ESExistence
