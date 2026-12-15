import Submission.Cost

/-!
## An endpoint rotation lemma

We need the *same* set both to have a small neighbourhood and to lie on one
cycle. We rotate a path keeping its first vertex fixed. Start with a longest
path, so even after rotations the last vertex has all its neighbours on the
path. As long as the first vertex is not a neighbour of a possible last
vertex, it may be dropped, preserving this property. When we stop we have a
cycle through the whole remaining path, and the usual rotation argument bounds
the neighbourhood of the set of possible last vertices.
-/

namespace EG
open Finset
variable {V : Type*} [DecidableEq V] {G P F : ES V} {U A : Finset V} {a b x y : V}

namespace Rotation

/-- A sequence of rotations of the path with edges `P` and endpoints `a,b`.
The edges added by the rotations must belong to `G`. -/
inductive Reach (G : ES V) (a b : V) (A : Finset V) (P : ES V) : V → ES V → Prop
  | start (p : Line a b A P) : Reach G a b A P b P
  | step {x z w : V} {F : ES V} (r : Reach G a b A P x F) (e : s(z,x) ∈ G)
      (f : s(z,w) ∈ F) (l : Line a w A (insert s(z,x) (F.erase s(z,w)))) :
      Reach G a b A P w (insert s(z,x) (F.erase s(z,w)))

lemma Reach.line (r : Reach G a b A P x F) : Line a x A F := by cases r <;> assumption
lemma Reach.sub (r : Reach G a b A P x F) (h : P ⊆ G) : F ⊆ G := by
  induction r with
  | start => assumption
  | step _ e _ _ ih => exact insert_subset e ((erase_subset ..).trans ih)

lemma Reach.cons (r : Reach G a b A P x F) (h : y ∉ A) :
    Reach G y b (insert y A) (insert s(y,a) P) x (insert s(y,a) F) := by
  induction r with
  | start p => exact .start (p.cons h)
  | @step x z w F r e f l ih =>
    have ne : s(y,a) ≠ s(z,w) := fun eq => r.line.on.notMem h (eq.symm ▸ f)
    have t : insert s(y,a) (insert s(z,x) (F.erase s(z,w))) =
        insert s(z,x) ((insert s(y,a) F).erase s(z,w)) := by
      rw [erase_insert_of_ne ne, insert_comm]
    rw [t]
    exact .step ih e (mem_insert_of_mem f) (t ▸ l.cons h)

def Closed (G : ES V) (a b : V) (A : Finset V) (P : ES V) : Prop :=
  ∀ ⦃x F⦄, Reach G a b A P x F → nb G x ⊆ A

lemma exists_closed (g : On G U) (h : U.Nonempty) :
    ∃ a b A P, A ⊆ U ∧ P ⊆ G ∧ Line a b A P ∧ Closed G a b A P := by
  classical
  obtain ⟨v,hv⟩ := h
  let L (n : ℕ) := ∃ a b A P, A ⊆ U ∧ P ⊆ G ∧ Line a b A P ∧ A.card = n
  have l1 : L 1 := ⟨v, v, _, _, singleton_subset_iff.mpr hv, empty_subset _, .nil _, by simp⟩
  obtain ⟨a,b,A,P,hA,hP,p,hc⟩ :=
    Nat.findGreatest_spec (P := L) (card_pos.mpr ⟨v,hv⟩) l1
  refine ⟨a,b,A,P,hA,hP,p,?_⟩
  intro x F r y hy
  by_contra hn
  have h' := insert_subset (g.nb_sub x hy) hA
  have l' : L (insert y A).card :=
    ⟨a,y,_,_,h',insert_subset (mem_nb.mp hy) (r.sub hP),r.line.snoc hn,rfl⟩
  have := Nat.le_findGreatest (card_le_card h') l'
  rw [card_insert_of_notMem hn] at this
  omega

/-- Shorten at the fixed end until some rotation closes the path. -/
lemma exists_closable (g : On G U) (h : U.Nonempty) (d : ∀ x ∈ U, 2 ≤ deg G x) :
    ∃ a b A P, A ⊆ U ∧ P ⊆ G ∧ Line a b A P ∧ Closed G a b A P ∧
      ∃ x F, Reach G a b A P x F ∧ s(a,x) ∈ G := by
  obtain ⟨a,b,A,P,hA,hP,p,c⟩ := exists_closed g h
  induction p with
  | nil a =>
    have hd := d a (hA (mem_singleton_self _))
    have hu : deg G a ≤ 1 := (card_le_card (c (.start (.nil _)))).trans (by simp)
    omega
  | @cons a x b A P ha p ih =>
    by_cases he : ∃ y F, Reach G a b (insert a A) (insert s(a,x) P) y F ∧ s(a,y) ∈ G
    · exact ⟨_,_,_,_,hA,hP,p.cons ha,c,he⟩
    apply ih ((subset_insert ..).trans hA) ((subset_insert ..).trans hP)
    intro y F r z hz
    rcases mem_insert.mp (c (r.cons ha) hz) with rfl|hz
    · exact (he ⟨_,_,r.cons ha,flip (mem_nb.mp hz)⟩).elim
    · exact hz

/-- The reachable ends. -/
noncomputable def ends (G : ES V) (a b : V) (A : Finset V) (P : ES V) := by
  classical
  exact A.filter (fun y => ∃ F, Reach G a b A P y F)

lemma Reach.mem (r : Reach G a b A P x F) : x ∈ ends G a b A P := by
  classical
  exact mem_filter.mpr ⟨r.line.last, F, r⟩

lemma reach_of_mem (hx : x ∈ ends G a b A P) : ∃ F, Reach G a b A P x F := by
  classical
  exact (mem_filter.mp hx).2

/-- Off the ends, every edge to an end in a rotated path was either
present originally, or the vertex already had an end as an original neighbour. -/
lemma neighbour (r : Reach G a b A P x F) (hy : y ∉ ends G a b A P)
    (hn : ∀ z ∈ ends G a b A P, s(y,z) ∉ P) :
    ∀ z ∈ ends G a b A P, s(y,z) ∉ F := by
  induction r with
  | start => exact hn
  | @step x v w F r e f l ih =>
    intro z hz he
    rcases mem_insert.mp he with he|he
    · rcases Sym2.eq_iff.mp he with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact ih w (Reach.step r e f l).mem f
      · exact hy r.mem
    · exact ih z hz (mem_erase.mp he).2

lemma ends_bound (g : On G U) (p : Line a b A P) (c : Closed G a b A P) :
    let S := ends G a b A P
    (S ∪ S.biUnion (nb G)).card ≤ 3 * S.card := by
  classical
  let S := ends G a b A P
  have s : S.biUnion (nb G) ⊆ S ∪ S.biUnion (nb P) := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_biUnion.mp hy
    by_cases hyS : y ∈ S
    · exact mem_union_left _ hyS
    obtain ⟨F,r⟩ := reach_of_mem hx
    obtain ⟨w,f,l⟩ := r.line.rotate (c r hxy) (g.ne (mem_nb.mp hxy)).symm
    have hw := (Reach.step r (flip (mem_nb.mp hxy)) f l).mem
    by_contra hn
    apply neighbour r hyS _ w hw f
    exact fun z hz he => hn (mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_nb.mpr (flip he)⟩))
  have h := card_le_card (union_subset subset_union_left s)
  have u := card_union_le S (S.biUnion (nb P))
  have v := card_biUnion_le_card_mul S (nb P) 2 (fun x _ => p.deg_le x)
  change (S ∪ S.biUnion (nb G)).card ≤ 3 * S.card
  exact h.trans (u.trans (by omega))

end Rotation

/-- A Pósa set covered by one cycle. -/
theorem posa (g : On G U) (h : U.Nonempty) (d : ∀ x ∈ U, 2 ≤ deg G x) :
    ∃ S A C, S.Nonempty ∧ S ⊆ A ∧ Circuit A C ∧ C ⊆ G ∧
      (S ∪ S.biUnion (nb G)).card ≤ 3 * S.card := by
  classical
  obtain ⟨a,b,A,P,hA,hP,p,c,x,F,r,e⟩ := Rotation.exists_closable g h d
  have hd := d x (hA r.line.last)
  have hu : (insert x (nb G x)).card ≤ A.card := card_le_card (insert_subset r.line.last (c r))
  rw [card_insert_of_notMem (show x ∉ nb G x from fun h => g.ne (mem_nb.mp h) rfl)] at hu
  have hc : 3 ≤ A.card := by unfold deg at hd; omega
  exact ⟨_,A,_,⟨x,r.mem⟩,filter_subset .., .close r.line hc,
    insert_subset e (r.sub hP),Rotation.ends_bound g p c⟩

/-- A weak long-cycle bound (also for graphs with isolated vertices). -/
theorem long_cycle (g : On G U) {k : ℕ} (hk : 1 ≤ k)
    (h : U.card * k < G.card) : ∃ A C, Circuit A C ∧ C ⊆ G ∧ k ≤ C.card := by
  induction U using Finset.strongInductionOn generalizing G with
  | _ U ih =>
    by_cases hd : ∀ x ∈ U, k < deg G x
    · have hn : U.Nonempty := by
        by_contra! he
        have hh := g.card
        rw [he] at hh
        simp only [card_empty, Nat.zero_mul] at hh
        omega
      -- Every possible end has all its neighbours on the closable path.
      obtain ⟨a,b,B,P,hB,hP,_,c,y,F,r,e⟩ := Rotation.exists_closable g hn (fun x h => by
        have := hd x h; omega)
      have hd' := hd y (hB r.line.last)
      have hu := card_le_card (insert_subset r.line.last (c r))
      rw [card_insert_of_notMem (show y ∉ nb G y from fun he => g.ne (mem_nb.mp he) rfl)] at hu
      unfold deg at hd'
      have t := Circuit.close r.line (by omega)
      exact ⟨_,_,t,insert_subset e (r.sub hP),by rw [t.card]; omega⟩
    · push Not at hd
      obtain ⟨x,hx,hd⟩ := hd
      have ss : U \ {x} ⊂ U := ⟨sdiff_subset, fun t => by simpa using t hx⟩
      suffices (U \ {x}).card * k < (G \ touch G {x}).card by
        obtain ⟨A,C,c,hc,hl⟩ := ih _ ss (g.sdiff_touch {x}) this
        exact ⟨A,C,c,hc.trans sdiff_subset,hl⟩
      have hu := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hx)
      have he := card_sdiff_add_card_eq_card (touch_sub G {x})
      rw [card_singleton] at hu
      have ht : (touch G {x}).card = deg G x := by simp
      rw [← hu, Nat.add_mul, Nat.one_mul] at h
      omega

end EG
