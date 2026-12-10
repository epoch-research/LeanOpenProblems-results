import Submission.E66ProfileCompression

/-! Exact raw-bit accounting and a geometric estimate for an arbitrary
finite library of extra raw reads, even unaligned or straddling. -/
set_option autoImplicit false
noncomputable section
namespace E66ProfilePhysical
open E66Layout E66Cohort E66CarryProduct Finset
open scoped Classical

def bitsum (D : Finset Link) := ∑ e ∈ D, e.bits

namespace Atlas
variable (A : Atlas)

theorem raw_exact (r : (A.P.layout A.l).Regular) : A.raw.card + 2*bitsum A.stable=A.topBits := by
  have h := sum_widths (A.tiling r)
  rw [sum_coe_sort _ Slot.bits] at h
  have hd : Disjoint A.slots (A.raw.image one) := by
    apply disjoint_left.mpr
    intro u hu hv; obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hj).2 (one j) hu ((one_contains j j).mpr rfl)
  change (∑ u∈ A.slots ∪ A.raw.image one, u.bits)=_ at h
  have hbits : (∑ u∈A.slots, u.bits)=2*bitsum A.stable := by
    rw [slots,sum_image (A.port_injective r).injOn,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,port,ends,Link.xs,Link.ys,sum_add_distrib,sum_coe_sort,bitsum,two_mul]
  rw [sum_union hd,hbits,sum_image (fun _ _ _ _ h => congrArg Slot.start h)] at h
  simpa [one,Nat.add_comm] using h

theorem layout_bits (L : Layout) (r : L.Regular) : bitsum L.links=L.half := by
  have h := sum_widths r.xpos
  rw [sum_coe_sort _ Slot.bits,Layout.xslots,sum_image r.xmono] at h
  exact h

/-- Relative to ANY chosen base side: an exact top gap plus the widths of
both slots on each excluded base link. -/
theorem raw_eq_gap {s : ℕ} (rl : (A.P.layout A.l).Regular) (rs : (A.P.layout s).Regular)
    (hs : A.stable ⊆ (A.P.layout s).links) (ht : A.lg s≤A.topBits) :
    A.raw.card=A.topBits-A.lg s+2*bitsum ((A.P.layout s).links \ A.stable) := by
  have h₁ := A.raw_exact rl
  have h₂ := sum_sdiff (f:=Link.bits) hs
  change bitsum _ + bitsum A.stable=bitsum (A.P.layout s).links at h₂
  rw [layout_bits _ rs] at h₂
  unfold lg at *; omega

end Atlas

def meets (u v : Slot) := ∃ j, u.contains j ∧ v.contains j
def hits (L : Layout) (v : Slot) := L.links.filter fun e => meets e.xs v ∨ meets e.ys v

/-- Charge an entire link to one of its intersecting slots. The selected
slots are disjoint and all lie in the read padded by at most W on each end. -/
theorem hits_bits (L : Layout) (r : L.Regular) (v : Slot) {W : ℕ} (hw : ∀ e∈L.links, e.bits≤W) :
    bitsum (hits L v) ≤ v.bits+2*W := by
  let choose (e : Link) := if meets e.xs v then e.xs else e.ys
  have slot (e : Link) (he : e∈L.links) : choose e∈L.slots := by
    dsimp only [choose]; split_ifs
    · exact mem_union_left _ (mem_image_of_mem _ he)
    · exact mem_union_right _ (mem_image_of_mem _ he)
  have inj : Set.InjOn choose ↑(hits L v) := by
    intro e he f hf eq
    have h₁ := (mem_filter.mp he).1; have h₂ := (mem_filter.mp hf).1
    dsimp only [choose] at eq; split_ifs at eq with ha hb hb
    · exact r.xmono h₁ h₂ eq
    · exact False.elim (disjoint_left.mp r.disjoint_slots (mem_image_of_mem _ h₁) (eq ▸ mem_image_of_mem _ h₂))
    · exact False.elim (disjoint_left.mp r.disjoint_slots (mem_image_of_mem _ h₂) (eq ▸ mem_image_of_mem _ h₁))
    · exact r.ymono h₁ h₂ eq
  let S := (hits L v).image choose
  let interval (u : Slot) := Ico u.start u.stop
  have shape (u) (hu : u∈S) : u∈L.slots ∧ meets u v ∧ u.bits≤W := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hu
    obtain ⟨h₁,h₂⟩ := mem_filter.mp he
    refine ⟨slot e h₁,?_,?_⟩
    · dsimp only [choose]; split_ifs with h; exacts [h,h₂.resolve_left h]
    · dsimp only [choose]; split_ifs <;> exact hw e h₁
  have disj : (S : Set Slot).PairwiseDisjoint interval := by
    intro u hu w hS hne
    apply disjoint_left.mpr
    intro j hj₁ hj₂
    have huj : u.contains j := mem_Ico.mp hj₁
    have hwj : w.contains j := mem_Ico.mp hj₂
    exact hne ((r.slots_tiling.2 j (Nat.zero_le _) (huj.2.trans_le (r.slots_tiling.1 u (shape u hu).1).2.2)).unique ⟨(shape u hu).1,huj⟩ ⟨(shape w hS).1,hwj⟩)
  have sub : S.biUnion interval ⊆ Ico (v.start-W) (v.stop+W) := by
    intro j hj; obtain ⟨u,hu,hj⟩ := mem_biUnion.mp hj; have hj' := mem_Ico.mp hj
    obtain ⟨_,⟨i,⟨a,b⟩,c,d⟩,w⟩ := shape u hu
    apply mem_Ico.mpr; unfold Slot.stop at *; omega
  have eq : (S.biUnion interval).card=bitsum (hits L v) := by
    rw [card_biUnion disj]
    simp only [interval,Nat.card_Ico,Slot.stop,Nat.add_sub_cancel_left,S,sum_image inj]
    apply sum_congr rfl; intro e _; dsimp only [choose]; split_ifs <;> rfl
  rw [←eq]
  exact (card_le_card sub).trans (by rw [Nat.card_Ico]; unfold Slot.stop; omega)

private theorem bitsum_union (X Y : Finset Link) : bitsum (X∪Y)≤bitsum X+bitsum Y := by
  have := sum_union_inter (s₁:=X) (s₂:=Y) (f:=Link.bits); unfold bitsum; omega

private theorem bitsum_biUnion {ι : Type*} (X : Finset ι) (f : ι → Finset Link) : bitsum (X.biUnion f) ≤ ∑ i∈X,bitsum (f i) := by
  induction X using Finset.induction_on with
  | empty => simp [bitsum]
  | @insert i X h ih => rw [biUnion_insert,sum_insert h]; exact (bitsum_union ..).trans (Nat.add_le_add_left ih _)

namespace Atlas
variable (A : Atlas)
def reads := insert (⟨0,A.tagBits⟩ : Slot) (A.P.extra A.l ∪ A.P.extra A.r)

theorem unsafe_hit {u : Slot} (hp : 0<u.bits) (h : ¬A.safe u) : ∃ v∈A.reads, meets u v := by
  unfold safe at h; push Not at h
  by_cases he : A.tagBits≤u.start
  · obtain ⟨v,hv,j,hj,hj'⟩ := h he
    exact ⟨v,mem_insert_of_mem hv,j,hj,hj'⟩
  · exact ⟨_,mem_insert_self ..,u.start,⟨le_rfl, by unfold Slot.stop; omega⟩,Nat.zero_le _,by change u.start<0+A.tagBits; omega⟩

theorem raw_bound {s t W : ℕ} (hs : (s=A.l ∧ t=A.r) ∨ (s=A.r ∧ t=A.l))
    (rl : (A.P.layout A.l).Regular) (reg : (A.P.layout s).Regular) (ht : A.lg s ≤ A.topBits)
    (hW : ∀ e∈(A.P.layout s).links, e.bits≤W) :
    A.raw.card ≤ A.topBits-A.lg s + 2*((((A.P.layout s).links \ (A.P.layout t).links).card +
      (A.P.active A.l).card+(A.P.active A.r).card)*W + ∑ v ∈ A.reads,(v.bits+2*W)) := by
  let L := A.P.layout s
  let R := A.P.layout t
  let D := (L.links \ R.links) ∪ A.P.active A.l ∪ A.P.active A.r
  let B := L.links∩D
  have sub : L.links \ A.stable ⊆ B ∪ A.reads.biUnion (hits L) := by
    intro e he; obtain ⟨hL,hS⟩ := mem_sdiff.mp he
    by_cases hb : e∈D
    · exact mem_union_left _ (mem_inter.mpr ⟨hL,hb⟩)
    · simp only [D,mem_union,mem_sdiff,not_or,not_and] at hb
      have hr := not_not.mp (hb.1.1 hL)
      have hlinks : e∈(A.P.layout A.l).links ∩ (A.P.layout A.r).links := by
        rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exacts [mem_inter.mpr ⟨hL,hr⟩,mem_inter.mpr ⟨hr,hL⟩]
      have hp := (reg.xpos.1 _ (mem_image_of_mem _ hL)).1
      by_cases xs : A.safe e.xs
      · have ys : ¬A.safe e.ys := fun h => hS (mem_filter.mpr ⟨hlinks,hb.1.2,hb.2,xs,h⟩)
        obtain ⟨v,hv,hx⟩ := A.unsafe_hit (u:=e.ys) hp ys
        exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hL,Or.inr hx⟩⟩)
      · obtain ⟨v,hv,hx⟩ := A.unsafe_hit hp xs
        exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hL,Or.inl hx⟩⟩)
  have he : A.stable ⊆ L.links := by rcases hs with ⟨rfl,_⟩|⟨rfl,_⟩; exacts [fun _ => A.stable_left,fun _ => A.stable_right]
  rw [A.raw_eq_gap rl reg he ht]
  apply Nat.add_le_add_left; apply Nat.mul_le_mul_left
  have hB : B.card ≤ (L.links \ R.links).card + (A.P.active A.l).card+(A.P.active A.r).card :=
    (card_le_card (inter_subset_right (s₁:=L.links) (s₂:=D))).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  calc
    _ ≤ bitsum (B ∪ A.reads.biUnion (hits L)) := sum_le_sum_of_subset sub
    _ ≤ _ := (bitsum_union ..).trans (Nat.add_le_add
      ((sum_le_card_nsmul B Link.bits W (fun e he => hW e (mem_inter.mp he).1)).trans (Nat.mul_le_mul_right W hB))
      ((bitsum_biUnion ..).trans (sum_le_sum fun v _ => hits_bits L reg v hW)))

end Atlas
end E66ProfilePhysical
