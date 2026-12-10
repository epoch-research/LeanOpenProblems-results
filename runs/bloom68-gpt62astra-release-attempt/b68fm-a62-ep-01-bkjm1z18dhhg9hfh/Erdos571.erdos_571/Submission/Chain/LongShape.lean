import Submission.Chain.LongGuide

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Stages on `Shape`'s actual vertex names. First append each rail *and*
its far short leaf, then append the arms in any order. -/
namespace SC.Long
open Finset
open scoped Classical
noncomputable section

def Closed (B : Stage) := ∀ e∈B.E, e.1∈B.V ∧ e.2∈B.V

def bulk {α : Type*} (B : Stage) (I : Finset α) (S : α → Stage) : Stage :=
  ⟨B.V ∪ I.biUnion (fun i ↦ (S i).V), B.E ∪ I.biUnion (fun i ↦ (S i).E)⟩

theorem bulk_empty {α : Type*} (B : Stage) (S : α → Stage) : bulk B ∅ S = B := by cases B; simp [bulk]
theorem bulk_insert {α : Type*} [DecidableEq α] (B : Stage) (I : Finset α) (S : α → Stage) (i) :
    bulk B (insert i I) S = (bulk B I S).join (S i) := by simp [bulk,Stage.join,union_left_comm,union_comm]

theorem segV (q : Lab) {L a} (ha : a≤L) : q a∈(segment q L).V := mem_image_of_mem _ (mem_range.mpr (by omega))
theorem segE (q : Lab) {L a} (ha : a<L) : (q a,q (a+1))∈(segment q L).E := mem_image_of_mem _ (mem_range.mpr ha)

theorem segment_closed (q L) : Closed (segment q L) := by
  intro e he; obtain ⟨a,ha,rfl⟩ := mem_image.mp he; have ha := mem_range.mp ha
  exact ⟨segV q ha.le,segV q ha⟩
theorem single_closed (x p) : Closed (single x p) := by intro e he; obtain rfl := mem_singleton.mp he; simp [single]
theorem bulk_closed {α : Type*} {B : Stage} (hB : Closed B) {I : Finset α} {S : α → Stage}
    (hS : ∀ i∈I, Closed (S i)) : Closed (bulk B I S) := by
  intro e he; rcases mem_union.mp he with h|h
  · exact ⟨mem_union_left _ (hB _ h).1,mem_union_left _ (hB _ h).2⟩
  · obtain ⟨i,hi,he⟩ := mem_biUnion.mp h; have h := hS i hi _ he
    exact ⟨mem_union_right _ (mem_biUnion.mpr ⟨i,hi,h.1⟩),mem_union_right _ (mem_biUnion.mpr ⟨i,hi,h.2⟩)⟩

def railPin (k i t : ℕ) := if t=k+1 then pin (i+1) else rail k i t
@[simp] theorem railPin_last (k i) : railPin k i (k+1) = pin (i+1) := if_pos rfl
@[simp] theorem railPin_rail {k t} (ht : t≤k) (i) : railPin k i t=rail k i t := if_neg (by omega)
@[simp] theorem railPin_zero (k i) : railPin k i 0 = site i := by simp

private theorem pin_ne_railPin_aux (i k u b) : pin i ≠ rail k u b := (rail_ne_pin k u b i).symm

theorem railPin_inj (k i) : Function.Injective (railPin k i) := by
  intro a b he; unfold railPin at he; split_ifs at he <;> simp_all [pin_ne_railPin_aux]

def spine (k l n : ℕ) := bulk (single (site l) (pin l)) (roleSites l n) (fun i ↦ segment (railPin k i) (k+1))

theorem spine_closed (k l n) : Closed (spine k l n) := bulk_closed (single_closed _ _) fun _ _ ↦ segment_closed _ _
theorem spine_zero (k l) : spine k l 0 = single (site l) (pin l) := by simp [spine,roleSites,bulk_empty]
theorem spine_succ (k l n) : spine k l (n+1) = (spine k l n).join (segment (railPin k (l+n)) (k+1)) := by
  have h : roleSites l (n+1) = insert (l+n) (roleSites l n) := by ext i; simp; omega
  unfold spine; rw [h,bulk_insert]

theorem spine_slot {k l n i} (hk : 0<k) (hi : l ≤ i ∧ i≤l+n) :
    site i∈(spine k l n).V ∧ pin i∈(spine k l n).V ∧ (site i,pin i)∈(spine k l n).E := by
  have edge : (site i,pin i)∈(spine k l n).E := by
    by_cases eq : i=l
    · subst i; exact mem_union_left _ (mem_singleton_self _)
    have hi' : i-1∈roleSites l n := mem_roleSites.mpr (by omega)
    have e := segE (railPin k (i-1)) (show k<k+1 by omega)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i-1,hi',by simpa only [railPin_rail le_rfl,rail_end hk,railPin_last,Nat.sub_add_cancel (by omega : 1 ≤ i)] using e⟩)
  have hv := spine_closed k l n _ edge
  exact ⟨hv.1,hv.2,edge⟩

theorem spine_attach {k m l h n} (hk : 0<k) (hn : n+1<h) :
    Attach (chain k m l h) (spine k l n) (railPin k (l+n)) (k+1) (pin (l+n)) := by
  have slot := spine_slot (l:=l) (n:=n) (i:=l+n) hk (by omega)
  refine ⟨by simpa using slot.1,slot.2.1,pin_mem_guard_roots_iff.mpr (mem_roleSites.mpr (by omega)),by simpa using slot.2.2,Nat.succ_pos _,railPin_inj _ _,?_,?_,?_⟩
  · intro a ha _ hm; rcases mem_union.mp hm with h|h
    · simp only [single,mem_insert,mem_singleton] at h
      unfold railPin at h; split_ifs at h <;> simp_all <;> omega
    · obtain ⟨i,hi,h⟩ := mem_biUnion.mp h; obtain ⟨b,_,eq⟩ := mem_image.mp h; have hi := mem_roleSites.mp hi
      unfold railPin at eq; split_ifs at eq <;> simp_all [rail_eq_rail_iff,pin_ne_railPin_aux]; omega
  · intro a ha he; by_cases eq : a=k+1
    · subst a; simp only [railPin_last,pin_mem_guard_roots_iff,mem_roleSites,iff_true]; constructor <;> omega
    have ha' : a≤k := by omega
    rw [railPin_rail ha']; by_cases ek : a=k
    · subst a; simp [rail_end hk,site_mem_guard_roots_iff hk]
    · simp [rail_internal ha (show a<k by omega),eq]
  · intro a _; simp only [guard_side,railPin_zero]; by_cases eq : a=k+1
    · subst a; simp only [railPin_last,chainSide_pin,chainSide_site,phase,bit,Nat.succ_mul]
      rw [show (l+n)*k+k+1=(k+1)+(l+n)*k by omega,parity_add_xor]
    · simp only [railPin,if_neg eq,chainSide_rail_xor,phase,bit]; exact Bool.xor_comm ..

def allArms (m : ℕ → ℕ) (l h : ℕ) := (roleSites l h).biUnion (fun i ↦ (range (m i)).image (Prod.mk i))
@[simp] theorem mem_allArms {m l h i a} : (i,a)∈allArms m l h ↔ i∈roleSites l h ∧ a < m i := by simp [allArms]

def decorated (k l h : ℕ) (I : Finset (ℕ×ℕ)) := bulk (spine k l (h-1)) I (fun ia ↦ segment (leg ia.1 ia.2) k)

theorem decorated_closed (k l h I) : Closed (decorated k l h I) := bulk_closed (spine_closed _ _ _) fun _ _ ↦ segment_closed _ _

theorem arm_attach {k m l h I i a} (hk : 0<k) (hi : (i,a)∈allArms m l h) (ha : (i,a)∉I) :
    Attach (chain k m l h) (decorated k l h I) (leg i a) k (pin i) := by
  obtain ⟨his,hai⟩ := mem_allArms.mp hi
  have hix := mem_roleSites.mp his; have hs := spine_slot (l:=l) (n:=h-1) (i:=i) hk (by omega)
  refine ⟨mem_union_left _ hs.1,mem_union_left _ hs.2.1,pin_mem_guard_roots_iff.mpr his,mem_union_left _ hs.2.2,hk,leg_injective _ _,?_,?_,?_⟩
  · intro t ht _ hm; rcases mem_union.mp hm with hm|hm
    · rcases mem_union.mp hm with hm|hm
      · simp [single,leg_of_pos ht] at hm
      · obtain ⟨u,_,hu⟩ := mem_biUnion.mp hm; obtain ⟨d,_,eq⟩ := mem_image.mp hu
        simp only [railPin,leg_of_pos ht] at eq; split_ifs at eq <;> simp at eq
    · obtain ⟨⟨u,v⟩,hu,hm⟩ := mem_biUnion.mp hm; obtain ⟨d,_,eq⟩ := mem_image.mp hm
      obtain ⟨rfl,rfl,h⟩ := leg_eq_leg.mp eq
      exact ha (h.resolve_left (by omega) ▸ hu)
  · intro t ht _; simp [leg_of_pos ht,arm_mem_guard_roots_iff,his,hai,hk]
  · intro t _; simp only [leg_zero,guard_side,chainSide_leg_xor,phase,bit]; exact Bool.xor_comm ..

/-- Exhaustive coverage, with the original direction of every stored edge. -/
theorem stage_cover {k m l h} (hk : 0<k) : let B := decorated k l h (allArms m l h)
    (chain k m l h).verts ⊆ B.V ∧ (chain k m l h).edges ⊆ B.E := by
  intro B
  have sl {i} (hi : i∈roleSites l h) := spine_slot (n:=h-1) hk (i:=i) (l:=l) (by have := mem_roleSites.mp hi; omega)
  have railI {i} (hi : i∈railIdx l h false false) : i∈roleSites l (h-1) := by simpa [railIdx] using hi
  constructor
  · intro x hx; rcases mem_guard_verts_raw.mp hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨i,hi,a,ha,t,ht,rfl⟩|⟨i,hi,t,ht,rfl⟩
    · exact mem_union_left _ (sl hi).1
    · exact mem_union_left _ (sl hi).2.1
    · exact mem_union_right _ (mem_biUnion.mpr ⟨(i,a),mem_allArms.mpr ⟨hi,ha⟩,segV _ ht⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,railI hi,by simpa only [railPin_rail ht] using segV (railPin k i) (show t≤k+1 by omega)⟩))
  · intro e he; rcases mem_guard_edges_iff.mp he with ⟨i,hi,rfl⟩|⟨i,hi,a,ha,t,ht,rfl⟩|⟨i,hi,t,ht,rfl⟩
    · exact mem_union_left _ (sl hi).2.2
    · exact mem_union_right _ (mem_biUnion.mpr ⟨(i,a),mem_allArms.mpr ⟨hi,ha⟩,segE _ ht⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,railI hi,by simpa only [railPin_rail ht.le,railPin_rail ht] using segE (railPin k i) (show t<k+1 by omega)⟩))

end
end SC.Long
