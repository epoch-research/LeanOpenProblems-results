import Submission.PathReach

/-! A forward chain is a word with no repeated vertex: the remaining vertices lie
in the new edge interval, which excludes the vertex just left behind. -/
namespace EG184.PathProof
noncomputable section
open Finset
open scoped Classical

variable {E : Edges} {V : Finset ℕ}

/-- Closed interval with ends `a,b`, in either order. -/
def Box (a b x : ℕ) : Prop := a ≤ x ∧ x ≤ b ∨ b ≤ x ∧ x ≤ a

lemma box_left (a b : ℕ) : Box a b a := by unfold Box; omega
lemma box_right (a b : ℕ) : Box a b b := by unfold Box; omega

lemma Inside.nest {a v c x : ℕ} (h : Inside a v c) (hx : Box v c x) : Box a v x ∧ x ≠ a := by
  unfold Inside at h; unfold Box at hx ⊢; omega

namespace Routing

/-- The vertex word of the whole forward chain starting at `a`, with a certificate
that its final edge uses a terminal neighbor at the last vertex. -/
structure Word (R : Routing E) (V : Finset ℕ) (a : Dart) (p : List ℕ) : Prop where
  first : ∃ l, p = a.1 :: a.2 :: l
  simple : p.Nodup
  support : ∀ x ∈ p, x ∈ V
  bound : ∀ x ∈ p, Box a.1 a.2 x
  edges : pathEdges p = R.footprint a
  last : ∀ x, p.getLast? = some x → ∃ w ∈ R.pins x, s(x,w) ∈ pathEdges p

lemma word (R : Routing E) (hOn : On E V) (a : Dart) (ha : a ∈ R.D) :
    ∃ p, Word R V a p := by
  have hs := hOn a.1 a.2 (R.cover ▸ mem_image_of_mem unordered ha)
  by_cases hn : ∃ b, R.step a b
  · obtain ⟨b,hb⟩ := hn
    obtain ⟨p,hp⟩ := R.word hOn b (R.step_mem hb).2
    obtain ⟨l,rfl⟩ := hp.first
    have nest {x} (hx : x ∈ b.1 :: b.2 :: l) : Box a.1 a.2 x ∧ x ≠ a.1 := by
      have h := hp.bound x hx; rw [R.follow hb] at h; exact (R.inside hb).nest h
    have hedge : pathEdges (a.1 :: b.1 :: b.2 :: l) =
        insert (unordered a) (pathEdges (b.1 :: b.2 :: l)) := by
      change insert s(a.1,b.1) _ = insert s(a.1,a.2) _; rw [R.follow hb]
    refine ⟨a.1 :: b.1 :: b.2 :: l, ⟨⟨b.2 :: l,by rw [R.follow hb]⟩,?_,?_,?_,?_,?_⟩⟩
    · exact List.nodup_cons.mpr ⟨fun h => (nest h).2 rfl,hp.simple⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl|hx
      · exact hs.1
      · exact hp.support _ hx
    · intro x hx; rcases List.mem_cons.mp hx with rfl|hx
      · exact box_left ..
      · exact (nest hx).1
    · rw [hedge,hp.edges,R.foot_step hb]
    · intro x hx
      obtain ⟨w,hw,hm⟩ := hp.last x (by simpa only [List.getLast?_cons_cons] using hx)
      exact ⟨w,hw,hedge ▸ mem_insert_of_mem hm⟩
  · refine ⟨[a.1,a.2],⟨⟨[],rfl⟩,?_,?_,?_,?_,?_⟩⟩
    · simpa using hs.2.2
    · intro x hx; rcases List.mem_cons.mp hx with rfl|hx
      · exact hs.1
      · obtain rfl := List.mem_singleton.mp hx; exact hs.2.1
    · intro x hx; rcases List.mem_cons.mp hx with rfl|hx
      · exact box_left ..
      · obtain rfl := List.mem_singleton.mp hx; exact box_right ..
    · rw [R.foot_stop ha hn]; rfl
    · intro x hx; obtain rfl : a.2 = x := by simpa using hx
      exact ⟨a.1,R.stop_pin a ha hn,mem_insert.mpr (Or.inl Sym2.eq_swap)⟩
termination_by span a
decreasing_by exact R.fall hb

end Routing
end
end EG184.PathProof
