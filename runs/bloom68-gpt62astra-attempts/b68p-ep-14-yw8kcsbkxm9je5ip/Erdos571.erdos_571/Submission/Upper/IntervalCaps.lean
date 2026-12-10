import Submission.Upper.IntervalShape
import Submission.Upper.BatchExposure

/-! # Frozen cap and root roles

`key` is the ordered restriction of an original row to `frozen`. `seeds`
contains every prescribed root (including the substituted ones), and also the
far hub of a miss. Thus a credited cap starts *at its label*, not with a
second independent name. `extra` is the set learned from a bounded-cost
light trace after both ends of an uncredited arm are known. -/

namespace Erdos571.Hub.Interval
open Finset SimpleGraph Batch
variable {h k : ℕ} (B : Interval h) {a : Hubs h → ℕ} (hk : 2 ≤ k)

@[simp] theorem left_hub (i : Hubs h) : hub (a:=a) (k:=k) i ∈ B.leftCap ↔ i < B.l := Iff.rfl
@[simp] theorem right_hub (i : Hubs h) : hub (a:=a) (k:=k) i ∈ B.rightCap ↔ B.r < i := Iff.rfl
@[simp] theorem left_short (i : Hubs h) : Hub.short (a:=a) (k:=k) i ∈ B.leftCap ↔ i < B.l := Iff.rfl
@[simp] theorem right_short (i : Hubs h) : Hub.short (a:=a) (k:=k) i ∈ B.rightCap ↔ B.r < i := Iff.rfl
@[simp] theorem left_terminal (t : Term a) : terminal (k:=k) t ∈ B.leftCap ↔ t.1 < B.l := Iff.rfl
@[simp] theorem right_terminal (t : Term a) : terminal (k:=k) t ∈ B.rightCap ↔ B.r < t.1 := Iff.rfl
@[simp] theorem left_core_mid (e : Fin h) (j : Fin (k-1)) : mid (a:=a) (.inl e) j ∈ B.leftCap ↔ e.castSucc < B.l := Iff.rfl
@[simp] theorem right_core_mid (e : Fin h) (j : Fin (k-1)) : mid (a:=a) (.inl e) j ∈ B.rightCap ↔
    B.r < e.castSucc ∨ (B.r = e.castSucc ∧ ¬B.both) := Iff.rfl
@[simp] theorem left_term_mid (t : Term a) (j : Fin (k-1)) : mid (.inr t) j ∈ B.leftCap ↔ t.1 < B.l := Iff.rfl
@[simp] theorem right_term_mid (t : Term a) (j : Fin (k-1)) : mid (.inr t) j ∈ B.rightCap ↔ B.r < t.1 := Iff.rfl

instance decLeftCap (v : Role a k) : Decidable (v ∈ B.leftCap) := by
  rcases v with (i|t)|i|⟨e|t,j⟩
  · exact inferInstanceAs (Decidable (i < B.l))
  · exact inferInstanceAs (Decidable (t.1 < B.l))
  · exact inferInstanceAs (Decidable (i < B.l))
  · exact inferInstanceAs (Decidable (e.castSucc < B.l))
  · exact inferInstanceAs (Decidable (t.1 < B.l))

instance decRightCap (v : Role a k) : Decidable (v ∈ B.rightCap) := by
  rcases v with (i|t)|i|⟨e|t,j⟩
  · exact inferInstanceAs (Decidable (B.r < i))
  · exact inferInstanceAs (Decidable (B.r < t.1))
  · exact inferInstanceAs (Decidable (B.r < i))
  · exact inferInstanceAs (Decidable (B.r < e.castSucc ∨ B.r = e.castSucc ∧ ¬B.both))
  · exact inferInstanceAs (Decidable (B.r < t.1))

/-- An executable finset: the union of both whole physical caps and all prescribed roots. -/
def frozen : Finset (Role a k) :=
  let P (v : Role a k) := v ∈ B.roots hk ∨ v ∈ B.leftCap ∨ v ∈ B.rightCap
  letI : DecidablePred P := fun v ↦ inferInstanceAs (Decidable (v ∈ B.roots hk ∨ v ∈ B.leftCap ∨ v ∈ B.rightCap))
  univ.filter P
@[simp] theorem mem_frozen {x : Role a k} : x ∈ B.frozen hk ↔ x ∈ B.roots hk ∨ x ∈ B.leftCap ∨ x ∈ B.rightCap := by
  classical simp only [frozen,mem_filter,mem_univ,true_and]

def key {V : Type*} (row : Role a k → V) : ↥(B.frozen (a:=a) hk) → V := fun x ↦ row x.val

@[simp] theorem key_eq_iff {V : Type*} {f g : Role a k → V} : B.key hk f = B.key hk g ↔ ∀ x ∈ B.frozen hk, f x = g x :=
  ⟨fun he x hx ↦ congrFun he ⟨x,hx⟩,fun he ↦ funext fun x ↦ he x x.property⟩

open Classical in
theorem pinned {I V : Type*} (O : Finset I) (val : I → Role a k → V) (b : ↥(B.frozen (a:=a) hk) → V)
    {r : Role a k} (hr : r ∈ B.frozen hk) : Pinned (binAt O (fun i ↦ B.key hk (val i)) b) val r := by
  intro i hi j hj
  simp only [binAt,mem_filter] at hi hj
  exact (B.key_eq_iff hk).mp (hi.2.trans hj.2.symm) r hr

def seeds : Finset (Role a k) := if p : B.miss a then insert (hub (B.rightEdge p.1.2.1).succ) (B.roots hk) else B.roots hk

def extra (a : Hubs h → ℕ) (k : ℕ) : Finset (Role a k) := if p : B.miss a then
  univ.image (mid (.inl (B.rightEdge p.1.2.1))) else ∅

/-- Known after specifying both the bin and a typed batch support. -/
def initial : Finset (Role a k) := B.frozen hk ∪ B.roles hk
/-- Known after additionally reading the one missing path, if any. -/
def learned : Finset (Role a k) := B.initial hk ∪ B.extra a k

theorem roots_subset_seeds : B.roots (a:=a) hk ⊆ B.seeds hk := by unfold seeds; split; apply subset_insert; rfl
theorem seeds_subset_frozen : B.seeds (a:=a) hk ⊆ B.frozen hk := by
  intro x hx; apply (B.mem_frozen hk).mpr
  unfold seeds at hx; split at hx <;> rename_i p
  · rcases mem_insert.mp hx with rfl|hr; exact Or.inr (Or.inr (B.rightEdge_lt _)); exact Or.inl hr
  · exact Or.inl hx

@[simp] theorem leftNear_root (p : B.left) : B.leftNear (a:=a) p hk ∈ B.roots hk := by
  simpa [shortName,p] using B.short_root (a:=a) hk (i:=B.l) (by simp [B.le])
@[simp] theorem rightNear_root (p : B.right) (ns : ¬B.both) : B.rightNear (a:=a) p hk ∈ B.roots hk := by
  have np : ¬(B.r = B.l ∧ B.left) := fun h ↦ ns ⟨h.2,p,h.1.symm⟩
  simpa [shortName,np,p] using
    B.short_root (a:=a) hk (i:=B.r) (by simp [B.le])

/-- The index of the replaced true terminal, with no choice of a spare arm. -/
def zeroTerm (p : B.borrow a) : Term a := ⟨B.r,⟨0,p.2⟩⟩
@[simp] theorem zeroTerm_switched (p : B.borrow a) : B.switched (B.zeroTerm p) := ⟨p.1,rfl,rfl⟩
@[simp] theorem borrowed_root (p : B.borrow a) : hub (a:=a) (k:=k) (B.rightEdge p.1.2.1).succ ∈ B.roots hk := by
  let t : B.TT a := ⟨B.zeroTerm p,B.mem_terms.mpr (B.mem_inside.mpr ⟨B.le,le_rfl⟩)⟩
  simpa only [t,termName,termWire,dif_pos (B.zeroTerm_switched p),dst] using B.term_root hk t

theorem unswitched_of_miss (p : B.miss a) (t : Term a) : ¬ B.switched t := by
  intro q; have ht := t.2.isLt; have he := (congrArg a q.2.1).trans p.2; omega

theorem wire_mid_not_caps (w : B.Long a) (j : Fin (k-1)) : mid (B.wire w) j ∉ B.leftCap ∧ mid (B.wire w) j ∉ B.rightCap := by
  rcases w with c|t
  · obtain ⟨hl,hr⟩ := B.mem_internal.mp c.property
    change ¬ (c.val < B.l) ∧ ¬(B.r < c.val ∨ B.r = c.val ∧ ¬B.both); grind
  · change mid (B.termWire t.val) j ∉ B.leftCap ∧ mid (B.termWire t.val) j ∉ B.rightCap; unfold termWire; split <;> rename_i p
    · simp only [left_core_mid,right_core_mid,castSucc_rightEdge,lt_irrefl,true_and,false_or]
      exact ⟨not_lt_of_ge B.le,not_not_intro p.1⟩
    · obtain ⟨hl,hr⟩ := B.mem_inside.mp (B.mem_terms.mp t.property)
      exact ⟨not_lt_of_ge hl,not_lt_of_ge hr⟩

theorem frozen_inter_roles : B.frozen (a:=a) hk ∩ B.roles hk = B.roots hk := by
  ext x; constructor
  · rintro hx; obtain ⟨hf,hr⟩ := mem_inter.mp hx
    rcases (B.mem_frozen hk).mp hf with hroot|hcap; exact hroot
    obtain ⟨v,rfl⟩ := (B.mem_roles hk).mp hr; rcases v with v|i|⟨w,j⟩
    · exact (B.mem_roots hk).mpr ⟨v,rfl⟩
    · obtain ⟨hl,hr⟩ := B.mem_inside.mp i.property
      exact False.elim (hcap.elim (not_lt_of_ge hl) (not_lt_of_ge hr))
    · obtain ⟨hl,hr⟩ := B.wire_mid_not_caps w j; exact False.elim (hcap.elim hl hr)
  · intro hr; exact mem_inter.mpr ⟨(B.mem_frozen hk).mpr (Or.inl hr),B.roots_subset_roles hk hr⟩

private theorem singleton_short (p : B.both) (i : B.BH) : B.shortName (a:=a) hk i.val = B.leftNear p.1 hk := by
  have hi := B.mem_inside.mp i.property
  have he : i.val = B.l := le_antisymm (hi.2.trans_eq p.2.2.symm) hi.1
  exact dif_pos ⟨he,p.1⟩

private theorem miss_far_not_root (p : B.miss a) : hub (a:=a) (k:=k) (B.rightEdge p.1.2.1).succ ∉ B.roots hk := by
  intro hr; obtain ⟨v,eq⟩ := (B.mem_roots hk).mp hr; rcases v with i|t
  · change B.shortName hk i.val = _ at eq; rw [B.singleton_short hk p.1] at eq; cases Sum.inr.inj eq
  · change dst (B.termWire t.val) = _ at eq; rw [termWire,dif_neg (B.unswitched_of_miss p _)] at eq; contradiction

@[simp] theorem card_seeds : (B.seeds (a:=a) hk).card = 1 + B.Y a := by
  unfold seeds Y U₀; split <;> rename_i p
  · rw [card_insert_of_notMem (B.miss_far_not_root hk p),B.card_roots]; omega
  · rw [B.card_roots]; omega

@[simp] theorem card_extra : (B.extra a k).card = (k-1) * B.U₀ a := by
  unfold extra U₀; split <;> rename_i p
  · rw [card_image_of_injective _ (fun j l eq ↦ congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj eq)))]; simp
  · simp

theorem extra_disjoint : Disjoint (B.initial hk) (B.extra a k) := by
  apply Finset.disjoint_left.mpr; intro x hx he
  unfold extra at he; split at he <;> rename_i p
  · obtain ⟨j,-,rfl⟩ := mem_image.mp he
    let e := B.rightEdge p.1.2.1
    have noRoot : mid (a:=a) (.inl e) j ∉ B.roots hk := by
      rintro hr; obtain ⟨v,eq⟩ := (B.mem_roots hk).mp hr; rcases v with i|t
      · change B.shortName hk i.val = _ at eq; rw [B.singleton_short hk p.1] at eq
        have hh := congrArg Fin.castSucc (Sum.inl.inj (congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj eq))))
        exact (not_lt_of_ge B.le) (by rw [← show (B.rightEdge p.1.2.1).castSucc = B.r from rfl,← hh]; exact B.leftEdge_lt _)
      · change dst (B.termWire t.val) = _ at eq; rw [termWire,dif_neg (B.unswitched_of_miss p _)] at eq; contradiction
    rcases mem_union.mp hx with hf|hr
    · rcases (B.mem_frozen hk).mp hf with hr|hl|hr
      · exact noRoot hr
      · exact (not_lt_of_ge B.le) hl
      · exact hr.elim (lt_irrefl B.r) (fun hh ↦ hh.2 p.1)
    · obtain ⟨v,eq⟩ := (B.mem_roles hk).mp hr; rcases v with v|i|⟨w,b⟩
      · exact noRoot ((B.mem_roots hk).mpr ⟨v,eq⟩)
      · cases Sum.inr.inj eq
      · have hw : B.wire w = .inl e := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj eq))
        rcases w with c|t
        · have heq := congrArg Fin.castSucc (Sum.inl.inj hw)
          exact (ne_of_lt (B.mem_internal.mp c.property).2) heq
        · change B.termWire t.val = _ at hw; rw [termWire,dif_neg (B.unswitched_of_miss p _)] at hw; contradiction
  · exact notMem_empty _ he

theorem card_learned : (B.learned (a:=a) hk).card + (B.roots (a:=a) hk).card =
    (B.frozen (a:=a) hk).card + (B.roles (a:=a) hk).card + (k-1)*B.U₀ a := by
  rw [learned,card_union_of_disjoint (B.extra_disjoint hk),B.card_extra,initial]
  have he := card_union_add_card_inter (B.frozen (a:=a) hk) (B.roles hk); rw [B.frozen_inter_roles hk] at he; omega

end Erdos571.Hub.Interval
