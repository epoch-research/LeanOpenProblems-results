import Submission.Proof.PacketStrataTests

/-! # A rank ledger for the three state variables
A live subtuple need not parametrize the state rationally. It suffices to
span it algebraically. A failed pair rank supplies a guarded polynomial in
ONE live scalar over the remaining target clocks and the opposite state. -/
namespace PacketStrata
noncomputable section
open Finset Set IntermediateField Audit104.RectangleIncidence
open scoped Classical
abbrev Role := Fin 3
abbrev Profile (v : Type) := Role → Finset v
variable {b v : Type} {F L : Profile v}
abbrev state (F : Profile v) (w : v → ℝ) (a : Role) := fun j : F a ↦ w j

def Spans (F L : Profile v) (p : b → ℝ) (w : v → ℝ) := ∀ a j, j ∈ F a →
  w j ∈ Hull (Sum.elim p (state L w a))

def PairFree (L : Profile v) (p : b → ℝ) (w : v → ℝ) := ∀ a t, a ≠ t →
  AlgebraicIndependent (Base p) (Sum.elim (state L w a) (state L w t))

/-- Transcendence bases in coordinate slots for the three marginals. Only
PAIRWISE independence of bases is required, not independence of the triple. -/
def IndependentStates (F : Profile v) (p : b → ℝ) (w : v → ℝ) :=
  ∃ L : Profile v, (∀ a, L a ⊆ F a) ∧ Spans F L p w ∧ PairFree L p w

abbrev dim (L : Profile v) := ∑ a, (L a).card

structure Cut (b : Type) (F L : Profile v) where
  src : Role
  dst : Role
  different : src ≠ dst
  slot : L dst
  test : Code ((b ⊕ ↥(F src)) ⊕ ↥((L dst).erase slot.val)) Unit
  deriving Countable

namespace Cut
variable (k : Cut b F L)

def next (a : Role) := if a=k.dst then (L a).erase k.slot.val else L a

theorem le (a : Role) : k.next a ⊆ L a := by unfold next; split; exact erase_subset ..; exact Finset.Subset.rfl

theorem smaller : dim k.next < dim L := by
  apply sum_lt_sum (fun a _ ↦ Finset.card_le_card (k.le a)) ⟨k.dst,mem_univ _,?_⟩
  simpa only [next,if_pos] using card_erase_lt_of_mem k.slot.property

def holds (p : b ⊕ ↥(F k.src) → ℝ) (w : v → ℝ) :=
  k.test.Hit (Sum.elim p fun j ↦ w j.val) (fun _ ↦ w k.slot.val)

def fires (p : b → ℝ) (w : v → ℝ) := k.holds (Sum.elim p (state F w k.src)) w

theorem holds_regular : Regular (fun z : ((b ⊕ ↥(F k.src)) ⊕ v) → ℝ ↦ k.holds (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
  apply k.test.regular _ (fun _ ↦ Read.var _); rintro (j|j) <;> exact Read.var _

theorem fires_regular : Regular (fun z : (b ⊕ v) → ℝ ↦ k.fires (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
  apply k.test.regular _ (fun _ ↦ Read.var _); rintro ((j|j)|j) <;> exact Read.var _

/-- Transfer of the ledger after fixing the actual source parameter. Only
the displayed guarded certificate, not a dimension oracle, is used. -/
theorem span_next (p : b ⊕ ↥(F k.src) → ℝ) (w : v → ℝ)
    (old : Spans F L (p ∘ Sum.inl) w) (eqn : k.holds p w) : Spans F k.next p w := by
  have inc (a) : Hull (Sum.elim (p ∘ Sum.inl) (state L w a)) ≤ Hull (Sum.elim p (state k.next w a)) := by
    apply hull_le; rintro (i|j)
    · exact hull_coord (Sum.elim p (state k.next w a)) (.inl (.inl i))
    · change w j.val ∈ _
      by_cases ha : a=k.dst
      · subst a; by_cases hj : j.val=k.slot.val
        · rw [hj]; have e : k.next k.dst = (L k.dst).erase k.slot.val := by simp [next]
          have h : w k.slot.val ∈ Hull (Sum.elim p (fun i : (L k.dst).erase k.slot.val ↦ w i.val)) := mem_acl.mpr (Code.algebraic eqn)
          apply hull_le (y := Sum.elim p (state k.next w k.dst)) _ h
          rintro (i|i); exact hull_coord (Sum.elim p (state k.next w k.dst)) (.inl i); exact hull_coord (Sum.elim p (state k.next w k.dst)) (.inr ⟨i.val,by rw [e]; exact i.property⟩)
        · exact hull_coord (Sum.elim p (state k.next w k.dst)) (.inr ⟨j.val,by simp [next,hj]⟩)
      · exact hull_coord (Sum.elim p (state k.next w a)) (.inr ⟨j.val,by simp [next,ha]⟩)
  exact fun a j hj ↦ inc a (old a j hj)

end Cut

private theorem drop_at {s t : Role} (ne : s ≠ t) (incl : L s ⊆ F s) (p : b → ℝ) (w : v → ℝ)
    {A : Set (↥(L s) ⊕ ↥(L t))} {j : L t} (miss : Sum.inr j ∉ A)
    (h : IsAlgebraic (adjoin (Base p) ((Sum.elim (state L w s) (state L w t)) '' A)) (w j)) :
    ∃ k : Cut b F L, k.fires p w := by
  let u := Sum.elim (Sum.elim p (state F w s)) (fun r : (L t).erase j.val ↦ w r.val)
  have alg : IsAlgebraic (Base u) (w j) := by
    apply alg_into (fun _ ⟨i,hi⟩ ↦ hi ▸ base_coord u (.inl (.inl i))) _ h
    rintro _ ⟨i,hi,rfl⟩; rcases i with i|i
    · exact base_coord u (.inl (.inr ⟨i.val,incl i.property⟩))
    · exact base_coord u (.inr ⟨i.val,mem_erase.mpr ⟨fun he ↦ miss ((Subtype.ext he : i=j) ▸ hi),i.property⟩⟩)
  obtain ⟨c,hc⟩ := Code.of_alg alg
  exact ⟨⟨s,t,ne,j,c⟩,hc⟩

/-- Includes dependence internal to either marginal. The finite-type test
chooses a single clock algebraic over the other clocks of the failing pair. -/
theorem free_or_cut (incl : ∀ a, L a ⊆ F a) (p : b → ℝ) (w : v → ℝ) :
    PairFree L p w ∨ ∃ k : Cut b F L, k.fires p w := by
  apply or_iff_not_imp_right.mpr; intro no s t ne
  apply algebraicIndependent_of_finite_type' (algebraMap (Base p) ℝ).injective
  intro A _ _ j miss h
  have hh := IntermediateField.isAlgebraic_adjoin_iff.mpr h
  apply no; rcases j with j|j
  · let B := (Equiv.sumComm _ _) '' A
    have hb : Sum.inr j ∉ B := by rintro ⟨x,hx,e⟩; have eq : x = Sum.inl j := (Equiv.sumComm _ _).injective (e.trans rfl); exact miss (eq ▸ hx)
    have e : (Sum.elim (state L w t) (state L w s)) '' B = (Sum.elim (state L w s) (state L w t)) '' A := by
      rw [Set.image_image]; congr 1; funext i; cases i <;> rfl
    exact drop_at ne.symm (incl t) p w hb (e ▸ hh)
  · exact drop_at ne (incl s) p w miss hh

end
end PacketStrata
