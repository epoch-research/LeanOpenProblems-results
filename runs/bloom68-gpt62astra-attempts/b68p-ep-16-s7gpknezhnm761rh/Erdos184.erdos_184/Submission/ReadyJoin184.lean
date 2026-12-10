import Submission.ReadyMentions184

/-! Merge two labelings with disjoint ribbons and independent half-budgets. -/
namespace EG184.Readying
set_option linter.style.openClassical false
open scoped Classical
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P}

private theorem edge_nonempty (p : Ribbon V) (hr : p.run ≠ []) : p.edges.Nonempty := by
  obtain ⟨f,x,r⟩ := p
  cases r with
  | nil => exact (hr rfl).elim
  | cons a r => obtain ⟨l,z⟩ := a; exact ⟨s(x,l),by simp⟩

theorem join_labels (A C : Family F) (a : Labels A) (b : Labels C) (d : Disjoint (ink A.rs) (ink C.rs)) :
    ∃ m : Ribbon V → Finset (Key V), (∀ p ∈ A.rs++C.rs, m p ⊆ J.keys B.H) ∧
      (∀ p ∈ A.rs++C.rs, p.flag = none → m p = ∅) ∧
      (∀ p ∈ A.rs++C.rs, (keyGraph (m p)).Reachable (.inl (J.cell p.start)) (.inl (J.cell p.stop))) ∧
      ∀ k ∈ J.keys B.H, (10^8 : ℝ) * (((A.rs++C.rs).filter (fun p => k ∈ m p)).length : ℝ) ≤ J.W B.Z B.H k := by
  classical
  let m (p : Ribbon V) := if p ∈ A.rs then a.mentions p else b.mentions p
  have ma (p : Ribbon V) (hp : p ∈ A.rs) : m p = a.mentions p := if_pos hp
  have mb (p : Ribbon V) (hp : p ∈ C.rs) : m p = b.mentions p := by
    apply if_neg; intro hm; obtain ⟨e,he⟩ := edge_nonempty p (C.good p hp).nonempty
    exact Finset.disjoint_left.mp d (mem_ink.mpr ⟨p,hm,he⟩) (mem_ink.mpr ⟨p,hp,he⟩)
  refine ⟨m,?_,?_,?_,?_⟩
  · intro p hp; exact (List.mem_append.mp hp).elim (fun h => ma p h ▸ a.known p h) (fun h => mb p h ▸ b.known p h)
  · intro p hp; exact (List.mem_append.mp hp).elim (fun h => ma p h ▸ a.localOnly p h) (fun h => mb p h ▸ b.localOnly p h)
  · intro p hp; exact (List.mem_append.mp hp).elim (fun h => ma p h ▸ a.conn p h) (fun h => mb p h ▸ b.conn p h)
  · intro k hk
    have h₁ : A.rs.filter (fun p => k ∈ m p) = A.rs.filter (fun p => k ∈ a.mentions p) := List.filter_congr fun p h => by rw [ma p h]
    have h₂ : C.rs.filter (fun p => k ∈ m p) = C.rs.filter (fun p => k ∈ b.mentions p) := List.filter_congr fun p h => by rw [mb p h]
    rw [List.filter_append,h₁,h₂,List.length_append,Nat.cast_add]
    linarith only [a.load k hk,b.load k hk]

end EG184.Readying
