import Submission.Erdos713.EarCover
import Submission.Erdos713.Link

/-! Convert between the two encodings of a book of internally disjoint 3-paths. -/
namespace Erdos713.BoolNet
open Finset E713 SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]

lemma mem_earF' {G : SimpleGraph V} {x y : V} {p : V × V} : p ∈ earFinset G x y ↔
    (G.Adj x p.1 ∧ G.Adj y p.2) ∧ p.1 ≠ y ∧ p.2 ≠ x ∧ G.Adj p.1 p.2 := by
  simp [earFinset]

theorem many_iff_link (G : SimpleGraph V) (x y : V) (n : ℕ) :
    HasManyEars G x y n ↔ HasLink G n x y := by
  constructor
  · rintro ⟨S,hSE,hn,hs⟩
    obtain ⟨f⟩ : Nonempty (Fin n ↪ S) := Function.Embedding.nonempty_of_card_le (by simpa)
    let p (i : Fin n) := (f i).val
    have hp (i : Fin n) := mem_earF'.mp (hSE (f i).property)
    have hi : Function.Injective p := Subtype.val_injective.comp f.injective
    have hd {i j} (h : i ≠ j) : EarsDisjoint (p i) (p j) := hs (f i).property (f j).property (hi.ne h)
    refine ⟨⟨fun i => (p i).1, fun i => (p i).2, ?_, ?_, ?_, fun i => (hp i).1.1,
      fun i => (hp i).2.2.2, fun i => (hp i).1.2, fun i => (hp i).2.1, fun i => (hp i).2.2.1⟩⟩
    · intro i j h; by_contra hh; exact (hd hh).1 h
    · intro i j h; by_contra hh; exact (hd hh).2.2.2 h
    · intro i j; by_cases h : i=j
      · subst j; exact (hp i).2.2.2.ne
      · exact (hd h).2.1
  · rintro ⟨M⟩
    let f (i : Fin n) := (M.left i,M.right i)
    have hi : Function.Injective f := fun i j h => M.injLeft (congrArg Prod.fst h)
    refine ⟨univ.image f, ?_, ?_, ?_⟩
    · intro p h; obtain ⟨i,-,rfl⟩ := mem_image.mp h
      exact mem_earF'.mpr ⟨⟨M.ax i,M.ay i⟩,M.notY i,M.notX i,M.edge i⟩
    · simp [card_image_of_injective _ hi]
    · intro p hp q hq hne
      obtain ⟨i,-,rfl⟩ := mem_image.mp hp
      obtain ⟨j,-,rfl⟩ := mem_image.mp hq
      have hij : i ≠ j := fun e => hne (congrArg f e)
      exact ⟨M.injLeft.ne hij,M.disj i j,(M.disj j i).symm,M.injRight.ne hij⟩
end Erdos713.BoolNet
