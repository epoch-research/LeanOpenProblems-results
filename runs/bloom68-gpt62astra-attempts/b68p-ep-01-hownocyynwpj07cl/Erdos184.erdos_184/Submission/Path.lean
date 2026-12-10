import Submission.Base
import Submission.PathRoute
import Submission.PathFamily

/-! A bounded path decomposition of every finite loopless graph on natural-number
vertices. Consecutive neighbor pairs supply the orientation; shifting these pairs
towards each vertex makes the edge intervals strictly shrink along the paths. -/
namespace EG184

/-- Six possible terminal neighbors at each vertex suffice. -/
theorem path_pack_six (E : Edges) (V : Finset ℕ) (hOn : On E V) : Nonempty (PathPack E V 6) := by
  obtain ⟨R⟩ := PathProof.routing E V hOn
  obtain ⟨F⟩ := R.family hOn
  refine ⟨⟨F.paths,F.card,?_,?_,?_,F.cover,F.disj,F.ends⟩⟩
  · intro p hp; obtain ⟨_,_,h⟩ := F.word p hp; exact h.simple
  · intro p hp; obtain ⟨_,_,h⟩ := F.word p hp; obtain ⟨l,rfl⟩ := h.first; simp
  · intro p hp; obtain ⟨_,_,h⟩ := F.word p hp
    exact fun x hx => h.support x (List.mem_toFinset.mp hx)

theorem path_linear : ∃ k : ℕ, ∀ (E : Edges) (V : Finset ℕ), On E V → Nonempty (PathPack E V k) :=
  ⟨6,path_pack_six⟩

end EG184
