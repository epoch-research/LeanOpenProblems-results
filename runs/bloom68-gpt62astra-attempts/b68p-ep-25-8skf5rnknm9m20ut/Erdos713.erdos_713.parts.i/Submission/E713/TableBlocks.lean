import Submission.E713.TableCap

/-! # The partial Steiner table of all full paired triples

In particular, selecting an entry is not a decision to delete the other
entries of its triple. Every pair on *each* side has exactly the other
side as its full common neighborhood.
-/
namespace E713.Table
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

structure Paired (S U : Finset V) : Prop where
  sizeS : S.card = 3
  sizeU : U.card = 3
  forward : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → mates G a b = U
  backward : ∀ w ∈ U, ∀ z ∈ U, w ≠ z → mates G w z = S

lemma Paired.flip {S U : Finset V} (h : Paired G S U) : Paired G U S :=
  ⟨h.sizeU,h.sizeS,h.backward,h.forward⟩
lemma Paired.disjoint {S U : Finset V} (h : Paired G S U) : Disjoint S U := by
  apply Finset.disjoint_left.mpr; intro x hx hu
  obtain ⟨y,hy,hne⟩ := exists_mem_ne (by rw [h.sizeS]; decide : 1 < S.card) x
  rw [← h.forward x hx y hy hne.symm] at hu; exact ((mem_mates G).mp hu).1.ne rfl

def Block (a b c : V) := a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ U, Paired G {a,b,c} U
lemma block_swap {a b c : V} (h : Block G a b c) : Block G b a c := by
  obtain ⟨hab,hac,hbc,U,h⟩ := h; exact ⟨hab.symm,hbc,hac,U,by rwa [insert_comm b a]⟩
lemma block_turn {a b c : V} (h : Block G a b c) : Block G a c b := by
  obtain ⟨hab,hac,hbc,U,h⟩ := h; exact ⟨hac,hab,hbc.symm,U,by rwa [pair_comm c b]⟩

lemma block_good {a b c : V} (h : Block G a b c) : GoodTriple G a b c := by
  obtain ⟨hab,hac,hbc,U,h⟩ := h
  have he := h.forward a (by simp) b (by simp) hab
  refine ⟨hab,hac,hbc,he ▸ h.sizeU,?_,?_⟩
  · intro w hw; rw [he,← h.forward a (by simp) c (by simp) hac] at hw; exact ((mem_mates G).mp hw).2
  · rw [he]; exact h.backward
lemma block_unique {a b c d : V} (hc : Block G a b c) (hd : Block G a b d) : c = d := by
  have h := block_good G hc; have k := block_good G hd
  obtain ⟨w,hw,z,hz,hwz⟩ := one_lt_card.mp (by rw [h.three]; decide : 1 < (mates G a b).card)
  have eq := (h.entire w hw z hz hwz).symm.trans (k.entire w hw z hz hwz)
  have hh : c ∈ ({a,b,d} : Finset V) := eq ▸ (by simp : c ∈ ({a,b,c} : Finset V))
  simpa [Ne.symm h.ac,Ne.symm h.bc] using hh

def lookup (a b : V) : Option V := if h : ∃ c, Block G a b c then some h.choose else none
lemma lookup_iff (a b c : V) : lookup G a b = some c ↔ Block G a b c := by
  unfold lookup; split_ifs with h
  · rw [Option.some.injEq]; exact ⟨fun e ↦ e ▸ h.choose_spec,fun hh ↦ block_unique G h.choose_spec hh⟩
  · simp only [false_iff]; exact fun hh ↦ h ⟨_,hh⟩

def steiner : Round.Steiner V where
  op := lookup G
  symm a b := Option.ext fun c ↦ by rw [lookup_iff,lookup_iff]; exact ⟨block_swap G,block_swap G⟩
  rev := fun {a b c} h ↦ (lookup_iff ..).mpr (block_turn G ((lookup_iff ..).mp h))

lemma steiner_iff (a b c : V) : (steiner G).op a b = some c ↔ Block G a b c := lookup_iff ..

end
end E713.Table
