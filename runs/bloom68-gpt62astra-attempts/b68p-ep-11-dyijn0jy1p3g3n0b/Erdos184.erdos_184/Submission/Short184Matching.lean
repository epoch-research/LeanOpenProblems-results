import Submission.Short184Jobs
import Submission.Short184Unmatched

/-! # Greedy pairing with exact multiset ledgers

On inserting a cross-core strand, remove a disjoint waiting strand of its
type if one exists. Otherwise insert it in the residue. Thus no two waiting
strands of the same type are disjoint, even though there is no disjointness
requirement between different pairs of jobs.
-/

namespace EG184.Routing.ShortPaths

variable {I V : Type*} [Fintype I]

structure Matching (C : I → Finset V) (lab : V → Label) (A R : Multiset (Strand I V))
    (K : Multiset (Job I V)) : Prop where
  sub : R ≤ A
  edges : labor K + raws R = raws A
  tips : bills K + ports R = ports A
  ready : ∀ j ∈ K, Ready C lab j
  size : K.card + R.card ≤ A.card
  blocked : Blocked R

/-- Maximal pairing across the family, keyed by color and ordered core pair.
The accounting of bills is an equality before forgetting unbilled residue. -/
theorem match_strands (C : I → Finset V) (lab : V → Label) (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (A : Multiset (Strand I V)) (hvalid : ∀ p ∈ A, p.Valid C lab) :
    ∃ K R, Matching C lab A R K := by
  classical
  induction A using Multiset.induction with
  | empty => exact ⟨0,0,le_rfl,rfl,rfl,by simp,le_rfl,by simp [Blocked]⟩
  | cons p A ih =>
    obtain ⟨hp,ht⟩ := Multiset.forall_mem_cons.mp hvalid
    obtain ⟨K,R,old⟩ := ih ht
    have hsub := old.sub.trans (Multiset.le_cons_self A p)
    by_cases hs : p.src = p.dst
    · obtain ⟨j,hj,jr,jt⟩ := same_job hp hs
      refine ⟨j ::ₘ K,R,hsub,?_,?_,Multiset.forall_mem_cons.mpr ⟨hj,old.ready⟩,?_,old.blocked⟩
      · have he := old.edges
        simp only [labor, raws, Multiset.cons_bind, jr] at he ⊢
        rw [add_assoc, he]
      · have he := old.tips
        simp only [bills, ports, Multiset.cons_bind, jt] at he ⊢
        rw [add_assoc, he]
      · have := old.size; simp only [Multiset.card_cons]; omega
    by_cases hit : ∃ q ∈ R, p.tag = q.tag ∧ List.Disjoint p.word q.word
    · obtain ⟨q,hq,hkey,sep⟩ := hit
      obtain ⟨j,hj,jr,jt⟩ := pair_job hd hp (ht q (Multiset.mem_of_le old.sub hq)) hkey hs sep
      obtain ⟨S,rfl⟩ := Multiset.exists_cons_of_mem hq
      have hle : S ≤ q ::ₘ S := Multiset.le_cons_self ..
      refine ⟨j ::ₘ K,S,hle.trans hsub,?_,?_,Multiset.forall_mem_cons.mpr ⟨hj,old.ready⟩,?_,?_⟩
      · have he := old.edges
        simp only [labor, raws, Multiset.cons_bind, jr] at he ⊢
        rw [← he]; simp only [add_assoc, add_left_comm]
      · have he := old.tips
        simp only [bills, ports, Multiset.cons_bind, jt] at he ⊢
        rw [← he]; simp only [add_assoc, add_left_comm]
      · have hn := old.size; simp only [Multiset.card_cons] at hn ⊢; omega
      · exact fun a ha b hb ↦ old.blocked a (Multiset.mem_of_le hle ha) b (Multiset.mem_of_le hle hb)
    · refine ⟨K,p ::ₘ R,Multiset.cons_le_cons _ old.sub,?_,?_,old.ready,?_,?_⟩
      · have he := old.edges
        simp only [labor, raws, Multiset.cons_bind] at he ⊢
        rw [← he]; ac_rfl
      · have he := old.tips
        simp only [bills, ports, Multiset.cons_bind] at he ⊢
        rw [← he]; ac_rfl
      · have := old.size; simp only [Multiset.card_cons]; omega
      · intro a ha b hb key sep
        rcases Multiset.mem_cons.mp ha with h | ha
        · subst a
          rcases Multiset.mem_cons.mp hb with h | hb
          · subst b; exact sep p.left_mem p.left_mem
          · exact hit ⟨b,hb,key,sep⟩
        · rcases Multiset.mem_cons.mp hb with h | hb
          · subst b; exact hit ⟨a,ha,key.symm,sep.symm⟩
          · exact old.blocked a ha b hb key sep

end EG184.Routing.ShortPaths
