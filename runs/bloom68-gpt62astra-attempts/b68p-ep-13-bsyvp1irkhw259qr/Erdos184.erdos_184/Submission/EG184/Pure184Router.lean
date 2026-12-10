import Submission.EG184.Tolerant184

/-! Extend a tolerant partition over its omitted vertices. -/
open SimpleGraph
open scoped Classical

namespace EG184Work.Pure184
open Tolerant184
variable {V : Type*} [Fintype V]

/-- A base router survives the attachment of vertices with more than `2*b`
base neighbors. A shortest-path assumption for the attached vertices is not needed. -/
theorem attach_router {G : SimpleGraph V} {P Q : Finset V} {b L : ℕ}
    (base : Router G P b L) (sub : P ⊆ Q)
    (fans : ∀ v ∈ Q, v ∉ P → 2*b < degreeInto G P v) : Router G Q b (L+2) := by
  classical
  intro x hx y hy hxy D hDG hd F hf hxf hyf
  have enter (v : V) (hv : v ∈ Q) (hvf : v ∉ F) :
      ∃ (z : V) (_ : z ∈ P \ F) (w : (G \ D).Walk v z), w.length ≤ 1 ∧ ∀ u ∈ w.support, u ∈ Q \ F := by
    by_cases hp : v ∈ P
    · exact ⟨v, Finset.mem_sdiff.mpr ⟨hp,hvf⟩, .nil, by simp, by simpa using And.intro hv hvf⟩
    have h := degreeInto_delete_le G D P F v
    have h1 := fans v hv hp
    have h2 := (D.degree_le_maxDegree v).trans hd
    have hn : 0 < (neighborsIn (G \ D) (P \ F) v).card := by change 0 < degreeInto _ _ _; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hn
    obtain ⟨adj,zp⟩ := mem_neighborsIn.mp hz
    refine ⟨z,zp,adj.toWalk,by simp,?_⟩
    have zq : z ∈ Q \ F := Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp zp).1, (Finset.mem_sdiff.mp zp).2⟩
    simpa using And.intro (Finset.mem_sdiff.mpr ⟨hv,hvf⟩ : v ∈ Q \ F) zq
  obtain ⟨u,hu,px,hlx,hsx⟩ := enter x hx hxf
  obtain ⟨v,hv,py,hly,hsy⟩ := enter y hy hyf
  have inner : ∃ w : (G \ D).Walk u v, w.length ≤ L ∧ ∀ z ∈ w.support, z ∈ P \ F := by
    by_cases huv : u=v
    · subst v; exact ⟨.nil,by simp,by simpa using hu⟩
    obtain ⟨w,_,hl,hs⟩ := base u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1
      huv D hDG hd F hf (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hv).2
    exact ⟨w,hl,hs⟩
  obtain ⟨w,hl,hs⟩ := inner
  let p := (px.append w).append py.reverse
  refine ⟨p.bypass, p.bypass_isPath, p.length_bypass_le_length.trans ?_, ?_⟩
  · simp only [p, Walk.length_append, Walk.length_reverse]; omega
  · intro z hz
    have hm := p.support_bypass_subset_support hz
    rcases (Walk.mem_support_append_iff ..).mp hm with h | h
    · rcases (Walk.mem_support_append_iff ..).mp h with h | h
      · exact hsx z h
      · exact Finset.mem_sdiff.mpr ⟨sub (Finset.mem_sdiff.mp (hs z h)).1, (Finset.mem_sdiff.mp (hs z h)).2⟩
    · exact hsy z (by simpa only [Walk.support_reverse,List.mem_reverse] using h)

/-- A label on *every* vertex. The fiber of each label is robust, and
there are no more labels than there were base parts. -/
theorem full_partition (G : SimpleGraph V) {a b : ℕ} (ha : 0 < a) (hd : a ≤ G.minDegree)
    (hb : 100 * Fintype.card V * b ≤ a^2) :
    ∃ (g : ℕ) (label : V → Fin g), g ≤ 2 * Fintype.card V / a ∧
      ∀ c, Router G (Finset.univ.filter (label · = c)) b (9 * Fintype.card V / a + 2) := by
  classical
  obtain ⟨S, parts, t⟩ := exists_tolerant_partition G ha hd hb
  have hsmall : 3 * ((2 * Fintype.card V / a) * b) < a := by
    have h := Nat.div_mul_le_self (2*Fintype.card V) a
    apply Nat.lt_of_mul_lt_mul_right (a := a)
    nlinarith only [Nat.mul_le_mul_right b h, hb, Nat.zero_lt_succ 0, Nat.mul_pos ha ha]
  have assign (v : V) : ∃ i : parts,
      (v ∈ i.val ∨ 2*b < degreeInto G i.val v) ∧ ∀ P ∈ parts, v ∈ P → P = i.val := by
    by_cases inside : ∃ P ∈ parts, v ∈ P
    · obtain ⟨P,hP,hv⟩ := inside
      refine ⟨⟨P,hP⟩,.inl hv,?_⟩
      intro Q hQ hq
      by_contra hn
      exact Finset.disjoint_left.mp (t.pairwise_disjoint hQ hP hn) hq hv
    have many : ∃ P ∈ parts, 2*b < degreeInto G P v := by
      by_contra! few
      have incl : G.neighborFinset v ⊆ S ∪ parts.biUnion (fun P ↦ neighborsIn G P v) := by
        intro z hz
        by_cases hs : z ∈ S
        · exact Finset.mem_union_left _ hs
        have hz' : z ∈ parts.biUnion id := t.cover ▸ Finset.mem_compl.mpr hs
        obtain ⟨P,hP,hzP⟩ := Finset.mem_biUnion.mp hz'
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨P,hP,mem_neighborsIn.mpr
          ⟨(G.mem_neighborFinset ..).mp hz,hzP⟩⟩)
      have sumle : (parts.biUnion (fun P ↦ neighborsIn G P v)).card ≤ parts.card * (2*b) :=
        Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun P hP ↦ few P hP).trans_eq (by simp))
      have d := (Finset.card_le_card incl).trans (Finset.card_union_le ..)
      rw [card_neighborFinset_eq_degree] at d
      have bound := (hd.trans (G.minDegree_le_degree v)).trans (d.trans (Nat.add_le_add t.omitted_le
        (sumle.trans (Nat.mul_le_mul_right _ t.count_le))))
      rw [show (2 * Fintype.card V / a) * (2*b) = 2*((2*Fintype.card V/a)*b) by ring] at bound
      omega
    obtain ⟨P,hP,hv⟩ := many
    exact ⟨⟨P,hP⟩,.inr hv,fun Q hQ hv ↦ (inside ⟨Q,hQ,hv⟩).elim⟩
  choose owner ho using assign
  let label (v : V) := parts.equivFin (owner v)
  refine ⟨parts.card,label,t.count_le,fun c ↦ ?_⟩
  let P := parts.equivFin.symm c
  apply attach_router (t.router P P.prop)
  · intro v hv
    have e : owner v = P := Subtype.ext ((ho v).2 P P.prop hv).symm
    simp [label,e,P]
  · intro v hv hn
    have e : owner v = P := parts.equivFin.injective (by simpa [P] using (Finset.mem_filter.mp hv).2)
    exact ((e ▸ (ho v).1) : v ∈ P.val ∨ 2*b < degreeInto G P.val v).resolve_left hn

end EG184Work.Pure184
