import Submission.LiftMany

/-! # Exact, unindexed lift of a supplied finset of parts

Projecting the retained portion of each lifted piece recovers the input piece.
The size and the cycle/edge alternatives are preserved, not just an upper budget.
-/
namespace EG.Lift
noncomputable section
open Finset
variable {V : Type*} [DecidableEq V]

/-- Simple cycle in precisely the vertex-list convention of `EG.Good`. -/
def CyclePart (P : Edges V) : Prop := ∃ (x : V) (t : List V),
  (x::t).Nodup ∧ 2 ≤ t.length ∧ P = pedges (x :: (t ++ [x]))

private theorem not_single_of_cycle {P : Edges V} (h : CyclePart P) : P.card ≠ 1 := by
  obtain ⟨x,t,hn,hl,he⟩ := h
  let w : Visit x P := ⟨t,hn,hl,he⟩
  have h₁ := (Finset.ext_iff.mp w.edges s(x,w.last)).mpr (mem_insert_self ..)
  have h₂ := (Finset.ext_iff.mp w.edges s(x,w.first)).mpr (mem_insert_of_mem (mem_insert_self ..))
  have hne : s(x,w.last) ≠ s(x,w.first) := by
    intro h; rcases Sym2.eq_iff.mp h with h | h
    · exact w.first_ne_last h.2.symm
    · exact w.first_ne_last (h.1.symm.trans h.2.symm)
  exact (one_lt_card.mpr ⟨_,h₁,_,h₂,hne⟩).ne'

theorem Tracks.original {I : Finset ℕ} {f : V → V} {A : Edges V} {F G : ℕ → Edges V}
    (track : Tracks I f A F G) (parts : Pieces I F (project f A)) {i} (hi : i ∈ I) :
    project f (G i ∩ A) = F i := by
  ext d; constructor
  · intro hd; obtain ⟨e,he,rfl⟩ := mem_image.mp hd; obtain ⟨hg,ha⟩ := mem_inter.mp he
    exact (track.kept i hi e ha).mp hg
  · intro hd; obtain ⟨e,he,rfl⟩ := mem_image.mp (parts.sub hi hd)
    exact mem_image_of_mem _ (mem_inter.mpr ⟨(track.kept i hi e he).mpr hd,he⟩)

/-- Concrete outcome, for the caller's own partition `old`. The recovered
origin `project f (P ∩ A)` indexes the inverse bijection `new → old`. -/
structure ExactLift (f : V → V) (A U : Edges V) (old new : Finset (Edges V)) : Prop where
  good : ∀ P ∈ new, Good P
  disj : (new : Set (Edges V)).PairwiseDisjoint id
  cover : new.biUnion id = A ∪ U
  origins : new.image (fun P => project f (P ∩ A)) = old
  count : new.card = old.card
  single : ∀ P ∈ new, (project f (P ∩ A)).card = 1 → P.card = 1 ∧ P ⊆ A
  cycle : ∀ P ∈ new, CyclePart (project f (P ∩ A)) → CyclePart P

/-- The inverse map of origins is a genuine bijection, not just a bound on
how many pieces were used. -/
theorem ExactLift.unique_piece {f : V → V} {A U : Edges V} {old new : Finset (Edges V)}
    (h : ExactLift f A U old new) {P : Edges V} (hp : P ∈ old) :
    ∃! L : Edges V, L ∈ new ∧ project f (L ∩ A) = P := by
  classical
  have inj : Set.InjOn (fun L => project f (L ∩ A)) new :=
    injOn_of_card_image_eq (by rw [h.origins,h.count])
  obtain ⟨L,hL,he⟩ := mem_image.mp (h.origins ▸ hp)
  exact ⟨L,⟨hL,he⟩,fun R hr => inj hr.1 hL (hr.2.trans he.symm)⟩

theorem ExactLift.unique_cycle {f : V → V} {A U : Edges V} {old new : Finset (Edges V)}
    (h : ExactLift f A U old new) {P : Edges V} (hp : P ∈ old) (hc : CyclePart P) :
    ∃! L : Edges V, L ∈ new ∧ project f (L ∩ A) = P ∧ CyclePart L := by
  obtain ⟨L,⟨hL,he⟩,unique⟩ := h.unique_piece hp
  exact ⟨L,⟨hL,he,h.cycle L hL (he ▸ hc)⟩,fun R hr => unique R ⟨hr.1,hr.2.1⟩⟩

/-- Each piece of the **supplied** input finset lifts once, including when
it visits many buckets, and no original singleton borrows a connector. -/
theorem lift_finset (B : Finset (Finset V)) {C : Finset V} {A pool : Edges V} {D : ℕ}
    (old : Finset (Edges V)) (hd : (B : Set (Finset V)).PairwiseDisjoint id)
    (hne : ∀ Q ∈ B, Q.Nonempty) (sub : ∀ Q ∈ B, Q ⊆ C) (route : ∀ Q ∈ B, Router pool Q D)
    (noInner : ∀ e ∈ A, ¬ Internal C e) (inj : Set.InjOn (Sym2.map (collapse B)) A)
    (deg : ∀ Q ∈ B, ∀ x ∈ Q, (incident A x).card ≤ D) (good : ∀ P ∈ old, Good P)
    (disj : (old : Set (Edges V)).PairwiseDisjoint id) (cover : old.biUnion id = project (collapse B) A) :
    ∃ U : Edges V, Borrowed pool B U ∧ ∃ new : Finset (Edges V), ExactLift (collapse B) A U old new := by
  classical
  obtain ⟨I,F,hF,cardI,hp⟩ := enumerate_pieces old good disj cover
  obtain ⟨U,hU,G,hG,tr⟩ := lift_indexed B hd hne sub route noInner inj deg hp
  have eqn {i} (hi : i ∈ I) := tr.original hp hi
  refine ⟨U,hU,I.image G,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro P hP; obtain ⟨i,hi,rfl⟩ := mem_image.mp hP; exact hG.good _ hi
  · intro P hP R hR ne; obtain ⟨i,hi,rfl⟩ := mem_image.mp hP; obtain ⟨j,hj,rfl⟩ := mem_image.mp hR
    exact hG.disj hi hj (fun eq => ne (congrArg G eq))
  · simpa [image_biUnion] using hG.cover
  · rw [image_image]; exact (image_congr (fun _ hi => eqn hi)).trans hF
  · exact (card_image_of_injOn hG.injective).trans cardI
  · intro P hP h; obtain ⟨i,hi,rfl⟩ := mem_image.mp hP
    rw [eqn hi] at h; have hs := tr.singles i hi h
    obtain ⟨d,hd⟩ := card_eq_one.mp hs
    obtain ⟨z,hz⟩ := good_nonempty (hp.good i hi)
    obtain ⟨e,he,rfl⟩ := mem_image.mp (hp.sub hi hz)
    have hm := (tr.kept i hi e he).mpr hz
    rw [hd,mem_singleton] at hm; exact ⟨hs,hd ▸ singleton_subset_iff.mpr (hm ▸ he)⟩
  · intro P hP h; obtain ⟨i,hi,rfl⟩ := mem_image.mp hP
    have le : (F i).card ≤ (G i).card := by
      rw [← eqn hi]; exact card_image_le.trans (card_le_card inter_subset_left)
    rw [eqn hi] at h
    have hgt : 1 < (F i).card := by
      have := not_single_of_cycle h; have := card_pos.mpr (good_nonempty (hp.good i hi)); omega
    exact (hG.good i hi).resolve_left (fun eq => by omega)

end
end EG.Lift
