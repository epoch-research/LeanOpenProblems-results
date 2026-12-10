import Submission.ReadyCap184
import Submission.ReadyMentions184

/-! One pass: split before assigning ends, and retain the provenance of every
projected excursion through both operations. -/
namespace EG184.Readying
set_option linter.style.openClassical false
open scoped Classical
set_option exponentiation.threshold 4096
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P}

abbrev room : ℕ := 10^19

structure Pass (D : Family F) where
  T : Family F
  labels : Labels T
  singles : Finset (Sym2 V)
  origin : ∀ q ∈ T.rs, ∃ p ∈ D.rs, Slice q p
  sub : singles ⊆ ink D.rs
  cover : ∀ e ∈ ink D.rs, e ∈ singles ∪ ink T.rs ∨ Hit (full room T.rs) e
  length : T.rs.length ≤ D.rs.length + t^500
  count : singles.card ≤ 2*D.rs.length + 4*t^500
  ends : ∀ x, cnt T.rs x ≤ room

theorem in_regular {D : Family F} {q : Ribbon V} {a : Tri V} (hq : q ∈ D.rs) (ha : a ∈ regList q) : a ∈ regularTrips D.rs := by
  rw [← regLists_set]; exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨q,hq,ha⟩)

theorem pass (D : Family F) (H : Supply D) : Nonempty (Pass D) := by
  classical
  obtain ⟨C,E,orig,clean,splitEq,clen,ec⟩ := cut_family D H.bad
  obtain ⟨T,K,ori,subK,trimCov,tlen,kc,te⟩ := cap_family (c := room) (by decide) C
  have subC : ink C.rs ⊆ ink D.rs := splitEq ▸ Finset.subset_union_right
  have origins (q : Ribbon V) (hq : q ∈ T.rs) : ∃ p ∈ D.rs, Slice q p := by
    obtain ⟨r,hr,s₁⟩ := ori q hq; obtain ⟨p,hp,s₂⟩ := orig r hr; exact ⟨p,hp,s₁.trans s₂⟩
  obtain ⟨labels⟩ := labels_of_supply D T H (by
    intro q hq a ha; obtain ⟨p,hp,s⟩ := origins q hq; obtain ⟨r,hr,s'⟩ := ori q hq
    exact Finset.mem_sdiff.mpr ⟨in_regular hp (reg_slice s ha),clean r hr a (reg_slice s' ha)⟩)
  have few := H.few
  refine ⟨⟨T,labels,E ∪ K,origins,Finset.union_subset (splitEq ▸ Finset.subset_union_left) (subK.trans subC),?_,by omega,?_,te⟩⟩
  · intro e he; rw [← splitEq] at he
    rcases Finset.mem_union.mp he with he | he
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ he))
    · exact (trimCov e he).imp (fun h => Finset.union_subset_union_left Finset.subset_union_right h) id
  · have := Finset.card_union_le E K; omega

/-- Keep the given via map if it already leaves the repair pass its half of
each key. The public `Hubs` bound need not leave any such slack. -/
theorem preferred_supply [Fintype V] (ht : 1 ≤ t) (D : Rough F) (H : Hubs D) (C : Family F)
    (sub : regularTrips C.rs ⊆ regularTrips D.rs) : Nonempty (Supply C) := by
  classical
  by_cases h : ∀ k ∈ J.keys B.H, (2*10^8 : ℝ) * (((regularTrips C.rs).filter
        (fun a => k ∈ hopKeys J B.H a (H.via a))).card : ℝ) ≤ J.W B.Z B.H k
  · exact ⟨⟨H.via,∅,by simp,fun a ha => H.valid a (sub ha),by simpa using h⟩⟩
  · exact half_supply C ht

/-- Every full vertex is an actual end of a retained ribbon. In particular,
in a one-sided repair family it lies on the prescribed anchor side. -/
theorem full_on {c : ℕ} {L : Finset V} (T : Family F) (anc : ∀ p ∈ T.rs, ∀ x ∈ p.anchors, x ∈ L) : full c T.rs ⊆ L := by
  intro x hx
  have hm := List.mem_toFinset.mp (Finset.mem_filter.mp hx).1
  rcases List.mem_append.mp hm with h | h
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h; exact anc p hp _ List.mem_cons_self
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h; exact anc p hp _ (stop_in_anchors p)

end EG184.Readying
