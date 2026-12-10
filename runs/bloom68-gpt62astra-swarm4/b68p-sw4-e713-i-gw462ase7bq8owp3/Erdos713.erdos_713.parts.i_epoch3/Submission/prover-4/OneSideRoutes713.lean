import Submission.OneSideLock713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Robust routed flags give an actual injective copy of the one-sided graph
This is purely a deterministic assembly lemma. It assumes no degree bound or
wedge/packing estimate. The two host roles are ordinary physical vertices.
-/
namespace Erdos713.OneSide
open SimpleGraph Finset Polarity

abbrev TieRole := Option BookRole -- none = the leaf; some x/y/w/a_i/b_i = its gadget

/-- All the required edges of a square-and-book tie, including the port edge
at the specified singleton. Extra host edges do not matter. -/
structure TieRules {V : Type*} (B : SimpleGraph V) (h z : V) (e : TieRole ↪ V) : Prop where
  flag : B.Adj (e none) z
  hx : B.Adj h (e (some .x))
  hy : B.Adj h (e (some .y))
  ux : B.Adj (e none) (e (some .x))
  uy : B.Adj (e none) (e (some .y))
  book : ∀ a b, bookArc a b → B.Adj (e (some a)) (e (some b))

/-- Robust means routable outside every bounded physical blacklist. -/
def Robust {V : Type*} (B : SimpleGraph V) (h z : V) : Prop :=
  ∀ U : Finset V, U.card ≤ 3000 → ∃ e : TieRole ↪ V, TieRules B h z e ∧ ∀ a, e a ∉ U

private theorem packBlocks {A I J V : Type*} [Fintype A] [Fintype I] [Fintype J]
    (base : A ↪ V) (good : I → (J ↪ V) → Prop)
    (fresh : ∀ i (U : Finset V), U.card ≤ Fintype.card A + Fintype.card I * Fintype.card J →
      ∃ e : J ↪ V, good i e ∧ ∀ j, e j ∉ U) :
    ∃ r : I → J ↪ V, (∀ i, good i (r i)) ∧ (∀ i j a, r i j ≠ base a) ∧
      ∀ i i' j j', r i j = r i' j' → i = i' ∧ j = j' := by
  classical
  have sol (S : Finset I) : ∃ r : I → J ↪ V, (∀ i ∈ S, good i (r i)) ∧
      (∀ i ∈ S, ∀ j a, r i j ≠ base a) ∧
      ∀ i ∈ S, ∀ i' ∈ S, ∀ j j', r i j = r i' j' → i = i' ∧ j = j' := by
    induction S using Finset.induction_on with
    | empty =>
      let r (i : I) := Classical.choose (fresh i ∅ (by simp))
      exact ⟨r,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨r,ok,old,inj⟩ := ih
      let X := univ.map base
      let Y := (S ×ˢ (univ : Finset J)).image (fun x => r x.1 x.2)
      have hu : (X ∪ Y).card ≤ Fintype.card A + Fintype.card I * Fintype.card J := by
        apply (card_union_le _ _).trans
        apply Nat.add_le_add
        · simp [X]
        · apply card_image_le.trans
          rw [card_product,card_univ]; exact Nat.mul_le_mul_right _ (card_le_univ S)
      obtain ⟨e,goodE,clean⟩ := fresh i (X ∪ Y) hu
      have nov (j : J) (a : A) : e j ≠ base a := fun he =>
        clean j (mem_union_left _ (mem_map.2 ⟨a,mem_univ _,he.symm⟩))
      have sep {i' : I} (hi' : i' ∈ S) (a b : J) : e a ≠ r i' b := fun he =>
        clean a (mem_union_right _ (mem_image.2 ⟨(i',b),mem_product.2 ⟨hi',mem_univ _⟩,he.symm⟩))
      let nr := Function.update r i e
      have eq0 : nr i = e := Function.update_self ..
      have eqS {i' : I} (h : i' ∈ S) : nr i' = r i' := Function.update_of_ne (ne_of_mem_of_not_mem h hi) ..
      refine ⟨nr,?_,?_,?_⟩
      · intro z hz; rcases mem_insert.1 hz with rfl|hz
        · rwa [eq0]
        · simpa only [eqS hz] using ok z hz
      · intro z hz j a; rcases mem_insert.1 hz with rfl|hz
        · simpa only [eq0] using nov j a
        · simpa only [eqS hz] using old z hz j a
      · intro z hz z' hz' j j' he
        rcases mem_insert.1 hz with hz0|hzS <;> rcases mem_insert.1 hz' with hz0'|hzS'
        · subst z; subst z'; rw [eq0] at he; exact ⟨rfl,e.injective he⟩
        · subst z; rw [eq0,eqS hzS'] at he; exact (sep hzS' _ _ he).elim
        · subst z'; rw [eqS hzS,eq0] at he; exact (sep hzS _ _ he.symm).elim
        · rw [eqS hzS,eqS hzS'] at he; exact inj z hzS z' hzS' j j' he
  obtain ⟨r,ok,old,inj⟩ := sol univ
  exact ⟨r,fun i => ok i (mem_univ _),fun i => old i (mem_univ _),fun i k => inj i (mem_univ _) k (mem_univ _)⟩

private theorem blockBound : Fintype.card SVertex + Fintype.card Spoke * Fintype.card TieRole ≤ 3000 := by
  have hP : Fintype.card Point = 8 := by decide
  have hL : Fintype.card Line = 7 := by decide
  have hB : Fintype.card BookRole = 19 := by decide
  simp only [SVertex,Spoke,P,L,Port,TieRole,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_option,hP,hL,hB]; decide

private def roleLoc : Role → SVertex ⊕ Spoke × TieRole
  | .line l => .inl (.inr l)
  | .root p none => .inl (.inl p)
  | .root p (some i) => .inr ((p,i),none)
  | .gadget s b => .inr (s,some b)

private theorem roleLoc_inj : Function.Injective roleLoc := by
  rintro (l|⟨p,(_|i)⟩|⟨s,b⟩) (l'|⟨p',(_|i')⟩|⟨s',b'⟩) he <;> simp_all [roleLoc]

/-- Label the hubs/lines using a single injective physical list. If every
required oriented flag is robust, the actual ordinary `F` occurs.
The reconstruction handles every unused leaf automatically. -/
theorem of_robust {V : Type*} {G : SimpleGraph V} (C : SVertex ↪ V)
    (hr : ∀ p l, inc p l → Robust G (C (.inl p)) (C (.inr l))) : Nonempty (Copy F G) := by
  classical
  have active : ∀ p : P, ∃ l, inc p l := by decide
  let target (s : Spoke) := (slot s.1 s.2).getD (Classical.choose (active s.1))
  have assigned {p : P} {i : Port} {l : L} (he : slot p i = some l) : target (p,i) = l := by simp [target,he]
  have okT (s : Spoke) : inc s.1 (target s) := by
    cases h : slot s.1 s.2 with
    | none => simpa only [target,h,Option.getD_none] using Classical.choose_spec (active s.1)
    | some l => simpa only [target,h,Option.getD_some] using (inc_iff_has_slot s.1 l).2 ⟨s.2,h⟩
  let good (s : Spoke) := TieRules G (C (.inl s.1)) (C (.inr (target s)))
  obtain ⟨r,rule,old,inj⟩ := packBlocks C good (fun s U hU => hr _ _ (okT s) U (hU.trans blockBound))
  let em : SVertex ⊕ (Spoke × TieRole) ↪ V := ⟨Sum.elim C (fun sa => r sa.1 sa.2), by
    rintro (v|⟨s,a⟩) (v'|⟨s',b⟩) he
    · exact congrArg Sum.inl (C.injective he)
    · exact (old _ _ _ he.symm).elim
    · exact (old _ _ _ he).elim
    · obtain ⟨rfl,rfl⟩ := inj _ _ _ _ he; rfl⟩
  let place := em ∘ roleLoc
  have pi : Function.Injective place := em.injective.comp roleLoc_inj
  have laws (s : Spoke) : TieRules G (C (.inl s.1)) (C (.inr (target s))) (r s) := rule s
  have mono {u v : Role} (h : arc u v) : G.Adj (place u) (place v) := by
    rcases u with l|⟨p,(_|i)⟩|⟨s,b⟩ <;> rcases v with m|⟨q,(_|j)⟩|⟨t,c⟩ <;> try exact False.elim h
    · change G.Adj (C (.inr l)) (r (q,j) none); simpa only [assigned h] using (laws (q,j)).flag.symm
    · rcases t with ⟨q,j⟩; obtain ⟨rfl,_,rfl|rfl⟩ := h
      · exact (laws (p,j)).hx
      · exact (laws (p,j)).hy
    · rcases t with ⟨q,j⟩; obtain ⟨rfl,hi,rfl|rfl⟩ := h
      · have he : i = j := by simpa using hi
        subst j; exact (laws (p,i)).ux
      · have he : i = j := by simpa using hi
        subst j; exact (laws (p,i)).uy
    · obtain ⟨rfl,hb⟩ := h; exact (laws s).book _ _ hb
  exact ⟨⟨⟨place,fun h => h.elim mono (fun h => (mono h).symm)⟩,pi⟩⟩

end Erdos713.OneSide
