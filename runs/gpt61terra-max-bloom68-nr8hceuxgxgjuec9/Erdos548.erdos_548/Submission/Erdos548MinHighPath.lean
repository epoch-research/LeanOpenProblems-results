import Submission.Erdos548ClosedAllTrees

/-!
A path lemma for graphs with minimum degree `t-3` and a vertex of degree
`t-1`, for `t >= 5`. Independent of the conjecture specification.
-/

open SimpleGraph SimpleGraph.Walk
open scoped Classical

namespace Erdos548MinHighPath

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A finite graph has a longest path starting at any fixed vertex. -/
theorem exists_longest_rooted_path (G : SimpleGraph W) [DecidableRel G.Adj] (root : W) :
    ∃ (b : W) (p : G.Walk root b), p.IsPath ∧
      ∀ (c : W) (q : G.Walk root c), q.IsPath → q.length ≤ p.length := by
  classical
  let s : Set ℕ := {n | ∃ (v : W) (p : G.Walk root v), p.IsPath ∧ p.length = n}
  have hs : s.Finite := Set.Finite.subset (Set.finite_le_nat G.edgeFinset.card)
    (by
      intro n hn
      obtain ⟨v,p,hp,hlen⟩ := hn
      exact hlen ▸ hp.isTrail.length_le_card_edgeFinset)
  have hnon : s.Nonempty := by
    refine ⟨0,root,Walk.nil,?_,?_⟩ <;> simp
  obtain ⟨_,⟨⟨b,p,hp,_⟩,hmax⟩⟩ := hs.exists_maximal hnon
  refine ⟨b,p,hp,?_⟩
  intro c q hq
  have hh := hmax ⟨c,q,hq,rfl⟩
  omega

/-- A minimum-degree `t-3` host with one vertex of degree `t-1` contains a
path on `t` vertices, provided `t>=5`. -/
theorem long_path_of_min_high (G : SimpleGraph W) [DecidableRel G.Adj] (t : ℕ)
    (ht : 5 ≤ t) (hmin : ∀ w, t - 3 ≤ G.degree w)
    (high : W) (hhigh : t - 1 ≤ G.degree high) :
    ∃ (a b : W) (p : G.Walk a b), p.IsPath ∧ t ≤ p.length + 1 := by
  classical
  obtain ⟨b,p,hp,hmax⟩ := exists_longest_rooted_path G high
  let P : Finset W := p.support.toFinset
  have hPcard : P.card = p.length + 1 := by
    simp [P,List.toFinset_card_of_nodup hp.support_nodup,length_support]
  have hhighP : high ∈ P := by simp [P,p.start_mem_support]
  have hbP : b ∈ P := by simp [P,p.end_mem_support]
  have hclosed : ∀ z, G.Adj b z → z ∈ P := by
    intro z hz
    by_contra hn
    have hn' : z ∉ p.support := by simpa [P] using hn
    have hh := hmax z (p.concat hz) (hp.concat hn' hz)
    simp only [length_concat] at hh
    omega
  have hNbr : G.neighborFinset b ⊆ P.erase b := by
    intro z hz
    have hadj := (G.mem_neighborFinset b z).mp hz
    exact Finset.mem_erase.mpr ⟨hadj.ne.symm,hclosed z hadj⟩
  have hdegree : G.degree b ≤ p.length := by
    have hh := Finset.card_le_card hNbr
    rw [G.card_neighborFinset_eq_degree,Finset.card_erase_of_mem hbP,hPcard] at hh
    omega
  have hlen : 2 ≤ p.length := by
    have hh := hmin b
    omega
  have hnil : ¬ p.Nil := not_nil_iff_lt_length.mpr (by omega)
  by_cases hdone : t ≤ p.length + 1
  · exact ⟨high,b,p,hp,hdone⟩
  have hused : (P.erase high).card = p.length := by
    rw [Finset.card_erase_of_mem hhighP,hPcard]
    omega
  have hfirstlt : (P.erase high).card < (G.neighborFinset high).card := by
    rw [hused,G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨z,hzN,hznot⟩ := Finset.exists_mem_notMem_of_card_lt_card hfirstlt
  have hzadj : G.Adj high z := (G.mem_neighborFinset high z).mp hzN
  have hzP : z ∉ P := by
    intro hz
    exact hznot (Finset.mem_erase.mpr ⟨hzadj.ne.symm,hz⟩)
  have hzP' : z ∉ p.support := by simpa [P] using hzP
  by_cases heasy : t ≤ p.length + 2
  · have hzrev : z ∉ p.reverse.support := by simpa [support_reverse] using hzP'
    let q := p.reverse.concat hzadj
    have hq : q.IsPath := hp.reverse.concat hzrev hzadj
    refine ⟨b,z,q,hq,?_⟩
    dsimp [q]
    simp only [length_concat,length_reverse]
    omega
  -- The only remaining possibility is a rooted longest path on `t-2` vertices.
  have heq : p.length = t - 3 := by
    have hm := hmin b
    omega
  have hsecondlt : (insert z (P.erase high)).card < (G.neighborFinset high).card := by
    have hc := Finset.card_insert_le z (P.erase high)
    rw [hused] at hc
    rw [G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨z',hz'N,hz'not⟩ := Finset.exists_mem_notMem_of_card_lt_card hsecondlt
  have hz'adj : G.Adj high z' := (G.mem_neighborFinset high z').mp hz'N
  have hz'z : z' ≠ z := by
    intro he
    apply hz'not
    simp [he]
  have hz'P : z' ∉ P := by
    intro hh
    apply hz'not
    apply Finset.mem_insert_of_mem
    exact Finset.mem_erase.mpr ⟨hz'adj.ne.symm,hh⟩
  have hz'P' : z' ∉ p.support := by simpa [P] using hz'P
  by_cases hout : ∃ w, G.Adj z w ∧ w ∉ P
  · obtain ⟨w,hzw,hwP⟩ := hout
    have hwP' : w ∉ p.support := by simpa [P] using hwP
    have hzrev : z ∉ p.reverse.support := by simpa [support_reverse] using hzP'
    let q := p.reverse.concat hzadj
    have hq : q.IsPath := hp.reverse.concat hzrev hzadj
    have hwq : w ∉ q.support := by
      simp only [q,support_concat,support_reverse,List.mem_append,List.mem_reverse,
        List.mem_singleton,not_or]
      exact ⟨hwP',hzw.ne.symm⟩
    let r := q.concat hzw
    have hr : r.IsPath := hq.concat hwq hzw
    refine ⟨b,w,r,hr,?_⟩
    dsimp [r,q]
    simp only [length_concat,length_reverse]
    omega
  have hall : ∀ w, G.Adj z w → w ∈ P := by
    intro w hw
    by_contra hn
    exact hout ⟨w,hw,hn⟩
  have htailpos : 0 < p.tail.length := by rw [length_tail]; omega
  have htailne : p.snd ≠ b := hp.tail.nil_iff_eq.not.mp (not_nil_iff_lt_length.mpr htailpos)
  have htail_sub : ∀ w, w ∈ p.tail.support → w ∈ p.support := by
    intro w hw
    rw [← p.cons_support_tail hnil]
    exact List.mem_cons_of_mem high hw
  have hsndP : p.snd ∈ P := by
    have hh := htail_sub p.snd p.tail.start_mem_support
    simpa [P] using hh
  have hhigh_not_tail : high ∉ p.tail.support := by
    have hh := hp.support_nodup
    rw [← p.cons_support_tail hnil] at hh
    exact (List.nodup_cons.mp hh).1
  have hz_tail : z ∉ p.tail.support := fun hh => hzP' (htail_sub z hh)
  have hz'_tail : z' ∉ p.tail.support := fun hh => hz'P' (htail_sub z' hh)
  have hchoice : G.Adj z p.snd ∨ G.Adj z b := by
    by_contra hh
    push Not at hh
    have hNbr' : G.neighborFinset z ⊆ (P.erase b).erase p.snd := by
      intro w hw
      have hadj := (G.mem_neighborFinset z w).mp hw
      have hwP := hall w hadj
      have hwb : w ≠ b := by intro he; subst w; exact hh.2 hadj
      have hws : w ≠ p.snd := by intro he; subst w; exact hh.1 hadj
      exact Finset.mem_erase.mpr ⟨hws,Finset.mem_erase.mpr ⟨hwb,hwP⟩⟩
    have hsnd_erase : p.snd ∈ P.erase b := Finset.mem_erase.mpr ⟨htailne,hsndP⟩
    have hc := Finset.card_le_card hNbr'
    rw [G.card_neighborFinset_eq_degree,Finset.card_erase_of_mem hsnd_erase,
      Finset.card_erase_of_mem hbP,hPcard] at hc
    have hm := hmin z
    omega
  rcases hchoice with hzs | hzb
  · have h1 : (p.tail.cons hzs).IsPath := hp.tail.cons hz_tail
    have hhigh1 : high ∉ (p.tail.cons hzs).support := by
      simp only [support_cons,List.mem_cons,not_or]
      exact ⟨hzadj.ne,hhigh_not_tail⟩
    have h2 : ((p.tail.cons hzs).cons hzadj).IsPath := h1.cons hhigh1
    have hz'2 : z' ∉ ((p.tail.cons hzs).cons hzadj).support := by
      simp only [support_cons,List.mem_cons,not_or]
      exact ⟨hz'adj.ne.symm,hz'z,hz'_tail⟩
    have h3 : (((p.tail.cons hzs).cons hzadj).cons hz'adj.symm).IsPath := h2.cons hz'2
    refine ⟨z',b,((p.tail.cons hzs).cons hzadj).cons hz'adj.symm,h3,?_⟩
    simp only [length_cons,length_tail]
    omega
  · have hzrev : z ∉ p.tail.reverse.support := by
      rw [support_reverse,List.mem_reverse]
      exact hz_tail
    have h1 : (p.tail.reverse.cons hzb).IsPath := hp.tail.reverse.cons hzrev
    have hhighrev : high ∉ p.tail.reverse.support := by
      rw [support_reverse,List.mem_reverse]
      exact hhigh_not_tail
    have hhigh1 : high ∉ (p.tail.reverse.cons hzb).support := by
      simp only [support_cons,List.mem_cons,not_or]
      exact ⟨hzadj.ne,hhighrev⟩
    have h2 : ((p.tail.reverse.cons hzb).cons hzadj).IsPath := h1.cons hhigh1
    have hz'rev : z' ∉ p.tail.reverse.support := by
      rw [support_reverse,List.mem_reverse]
      exact hz'_tail
    have hz'2 : z' ∉ ((p.tail.reverse.cons hzb).cons hzadj).support := by
      simp only [support_cons,List.mem_cons,not_or]
      exact ⟨hz'adj.ne.symm,hz'z,hz'rev⟩
    have h3 : (((p.tail.reverse.cons hzb).cons hzadj).cons hz'adj.symm).IsPath := h2.cons hz'2
    refine ⟨z',p.snd,((p.tail.reverse.cons hzb).cons hzadj).cons hz'adj.symm,h3,?_⟩
    simp only [length_cons,length_reverse,length_tail]
    omega

#print axioms exists_longest_rooted_path
#print axioms long_path_of_min_high

end Erdos548MinHighPath
