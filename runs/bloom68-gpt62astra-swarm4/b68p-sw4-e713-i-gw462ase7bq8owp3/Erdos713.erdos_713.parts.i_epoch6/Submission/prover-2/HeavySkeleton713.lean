import Submission.HeavyTagPeak713

/-! The fixed skeleton, and a finite disjoint-block selection lemma. -/
namespace HeavyTag713
open SimpleGraph Route713 NonFano Finset
open scoped Classical

abbrev JLab := Mark ⊕ Port

/-- The only edges of the skeleton are physical flags and the two sides of each tie. -/
inductive JForward : JLab → JLab → Prop where
  | flag (f : Flag) : JForward (.inr (.pt f)) (.inr (.ln f))
  | tc (p : Port) (b : Bool) : JForward (.inl (.center p.role)) (.inl (.witness p b))
  | tp (p : Port) (b : Bool) : JForward (.inr p) (.inl (.witness p b))

def J : SimpleGraph JLab where
  Adj a b := JForward a b ∨ JForward b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by rintro a (h | h) <;> cases h⟩

/-- Include precisely the ports and the marked roots, discarding all private book vertices. -/
def skeletonLabel (k : ℕ) : JLab → Lab k := Sum.elim (fun m => .tag m .root) Lab.port

theorem skeletonLabel_injective (k : ℕ) : Function.Injective (skeletonLabel k) := by
  rintro (a|a) (b|b) h <;> simp_all [skeletonLabel]

theorem skeleton_forward_iff (k : ℕ) (a b : JLab) :
    Forward k (skeletonLabel k a) (skeletonLabel k b) ↔ JForward a b := by
  constructor
  · cases a <;> cases b <;> intro h <;> simp only [skeletonLabel,Sum.elim_inl,Sum.elim_inr] at h <;> cases h <;> constructor
  · intro h; cases h <;> constructor

/-- The fixed graph is exactly the induced skeleton of every tester, not just a subgraph. -/
theorem comap_skeletonLabel (k : ℕ) : (graph k).comap (skeletonLabel k) = J := by
  ext a b
  change (Forward k _ _ ∨ Forward k _ _) ↔ JForward a b ∨ JForward b a
  rw [skeleton_forward_iff,skeleton_forward_iff]

namespace Core
variable {V : Type*}

@[simp] theorem card_flag : Fintype.card Flag = 22 := by decide
@[simp] theorem card_port : Fintype.card Port = 44 := by decide
@[simp] theorem card_mark : Fintype.card Mark = 103 := by decide
@[simp] theorem card_jlab : Fintype.card JLab = 147 := by rw [Fintype.card_sum,card_mark,card_port]


/-- Greedily choose one injective block `Q → V` per index, avoiding `start` and
all the other blocks.  The premise may depend on the entire forbidden set. -/
theorem chooseBlocks [Nonempty V] {B Q : Type*} [Fintype B] [Fintype Q]
    (start : Finset V) (R : B → (Q → V) → Prop)
    (step : ∀ b (S : Finset V), S.card ≤ start.card + Fintype.card B * Fintype.card Q →
      ∃ g : Q → V, Function.Injective g ∧ (∀ q, g q ∉ S) ∧ R b g) :
    ∃ f : B × Q → V, Function.Injective f ∧ (∀ z, f z ∉ start) ∧
      ∀ b, R b (fun q => f (b,q)) := by
  classical
  have aux (s : Finset B) : ∃ f : B × Q → V,
      (Set.InjOn f (↑(s ×ˢ (univ : Finset Q)))) ∧
      (∀ z : B × Q, z.1 ∈ s → f z ∉ start) ∧ ∀ b ∈ s, R b (fun q => f (b,q)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.arbitrary V, by simp, by simp, by simp⟩
    | @insert b s hb ih =>
      obtain ⟨f, hi, hd, hr⟩ := ih
      let T := (s ×ˢ (univ : Finset Q)).image f
      have hc : (start ∪ T).card ≤ start.card + Fintype.card B * Fintype.card Q := by
        apply (card_union_le _ _).trans
        apply Nat.add_le_add_left
        exact card_image_le.trans (by simpa using Nat.mul_le_mul_right (Fintype.card Q) (card_le_univ s))
      obtain ⟨g, gi, gd, gr⟩ := step b (start ∪ T) hc
      let F (z : B × Q) := if z.1 = b then g z.2 else f z
      have sep (q : Q) (z : B × Q) (hz : z.1 ∈ s) : g q ≠ f z := by
        intro e
        exact gd q (mem_union_right _ (mem_image.mpr ⟨z, by simpa using hz, e.symm⟩))
      refine ⟨F, ?_, ?_, ?_⟩
      · rintro ⟨a,i⟩ ha ⟨c,j⟩ hc he
        simp only [coe_product, Set.mem_prod, mem_coe, mem_insert, mem_univ, and_true] at ha hc
        rcases ha with rfl | ha <;> rcases hc with rfl | hc
        · exact Prod.ext rfl (gi (by simpa [F] using he))
        · have hn : c ≠ a := fun e => hb (e ▸ hc)
          exact (sep i (c,j) hc (by simpa [F, hn] using he)).elim
        · have hn : a ≠ c := fun e => hb (e ▸ ha)
          exact (sep j (a,i) ha (by simpa [F, hn] using he.symm)).elim
        · have han : a ≠ b := fun e => hb (e ▸ ha)
          have hcn : c ≠ b := fun e => hb (e ▸ hc)
          exact hi (by simpa using ha) (by simpa using hc) (by simpa [F, han, hcn] using he)
      · rintro ⟨a,i⟩ ha
        change a ∈ insert b s at ha
        rcases mem_insert.mp ha with ha | ha
        · subst a; simpa [F] using (fun h => gd i (mem_union_left T h) : g i ∉ start)
        · have hn : a ≠ b := fun e => hb (e ▸ ha)
          simpa [F, hn] using hd (a,i) ha
      · intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · simpa [F] using gr
        · have hn : a ≠ b := fun e => hb (e ▸ ha)
          simpa [F, hn] using hr a ha
  obtain ⟨f, hi, hd, hr⟩ := aux univ
  exact ⟨f, fun _ _ e => hi (by simp) (by simp) e, fun z => hd z (mem_univ _),
    fun b => hr b (mem_univ _)⟩

/-- An elementary instance of disjoint-block choice: distinct representatives
outside `start`, when each list has more than the whole forbidden-set budget. -/
theorem chooseFresh [Nonempty V] {B : Type*} [Fintype B] (start : Finset V)
    (P : B → Finset V) (hc : ∀ b, start.card + Fintype.card B < (P b).card) :
    ∃ f : B → V, Function.Injective f ∧ (∀ b, f b ∉ start) ∧ ∀ b, f b ∈ P b := by
  classical
  obtain ⟨f,hi,hd,hr⟩ := chooseBlocks (Q := Unit) start (fun b g => g () ∈ P b) (by
    intro b S hS
    have hn : ¬ P b ⊆ S := fun hs => (hc b).not_ge <| (card_le_card hs).trans (by simpa using hS)
    obtain ⟨v,hv,hn⟩ := Finset.not_subset.mp hn
    exact ⟨fun _ => v, fun _ _ _ => Subsingleton.elim _ _, fun _ => hn, hv⟩)
  exact ⟨fun b => f (b,()), fun _ _ e => congrArg Prod.fst (hi e), fun b => hd (b,()), hr⟩

end Core
end HeavyTag713
