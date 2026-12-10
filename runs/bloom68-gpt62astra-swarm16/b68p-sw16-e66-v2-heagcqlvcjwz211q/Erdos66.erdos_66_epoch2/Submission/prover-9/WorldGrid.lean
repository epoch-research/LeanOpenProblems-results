import Submission.WorldDigits

/-! # A joint raw/upper grid for two windows in the same near slab

`Span` permits padding the active union by additional free field slots if desired.
The important bound is `h ≤ 2*l`, so all labels are read from literal digits of the
unconstrained low residue. No modular independence hypothesis on these digits is needed.
-/
namespace Erdos66.WorldGrid
open Finset Window SyncedCarry WorldDigits
noncomputable section

/-- Common enclosing interval for windows of a pair of eras. -/
structure Span (G : World) where
  i : ℕ
  k : ℕ
  l : ℕ
  h : ℕ
  li : l ≤ G.lo i
  lk : l ≤ G.lo k
  ih : G.hi i ≤ h
  kh : G.hi k ≤ h
  close : h ≤ 2*l

namespace Span
variable {G : World} (B : Span G)

lemma lh : B.l ≤ B.h := B.li.trans ((Nat.le_add_right _ _).trans B.ih)

lemma incL : G.activeSlots B.i ⊆ Ico B.l B.h := fun _ hj ↦
  mem_Ico.mpr ⟨B.li.trans (mem_Ico.mp hj).1, (mem_Ico.mp hj).2.trans_le B.ih⟩
lemma incR : G.activeSlots B.k ⊆ Ico B.l B.h := fun _ hj ↦
  mem_Ico.mpr ⟨B.lk.trans (mem_Ico.mp hj).1, (mem_Ico.mp hj).2.trans_le B.kh⟩

def active (G : World) (i j : ℕ) := decide (j∈G.activeSlots i)

private lemma port_lt (x j : ℕ) : G.port x j<G.p (j/2) := by
  apply Nat.mod_lt; exact (scalar G).pos j

/-- Concrete cell at scalar slot `j`, paired with the field slot of that same index when
it exists in the enclosing interval. Its masks are independent of the Good proof. -/
def slot (n j : ℕ) : Cell := if j∈Ico B.l B.h then
  Prepared.layerCell (G.D j) (active G B.i j) (active G B.k j) (port_lt (G:=G) n j) (G.radix.digit_lt n j)
  else Prepared.blankCell (port_lt (G:=G) n j)

/-- Concrete full-period raw/field cell list. All unused raw slots remain as exact free cells. -/
def cells (n : ℕ) := word (B.slot n) 0 (2*B.l)

/-- Prepared version with certified near-flat branch estimates for the same concrete cells. -/
def prep (n : ℕ) {err rare : ℕ→ℝ}
    (good : ∀ j∈Ico B.l B.h,(G.D j).Good (err j) (rare j)) (j : ℕ) : Prepared :=
  if hj : j∈Ico B.l B.h then Prepared.layer (good j hj) (active G B.i j) (active G B.k j)
    (port_lt (G:=G) n j) (G.radix.digit_lt n j)
  else Prepared.blank (port_lt (G:=G) n j)

@[simp] lemma prep_d (n : ℕ) {err rare : ℕ→ℝ} (good : ∀ j∈Ico B.l B.h,(G.D j).Good (err j) (rare j))
    (j : ℕ) : (B.prep n good j).d = B.slot n j := by
  by_cases h : j∈Ico B.l B.h <;> simp [prep,slot,h]

lemma slot_radices (n j : ℕ) : (B.slot n j).r=(scalar G).base j ∧ (B.slot n j).s=(upper G B.l B.h).base j := by
  by_cases h : j∈Ico B.l B.h
  · rw [slot,if_pos h]; exact ⟨rfl,(if_pos h).symm⟩
  · rw [slot,if_neg h]; exact ⟨rfl,(if_neg h).symm⟩

lemma slot_targets (n j : ℕ) : (B.slot n j).n=(scalar G).digit n j ∧ (B.slot n j).m=(upper G B.l B.h).digit (n/G.P B.l) j := by
  by_cases h : j∈Ico B.l B.h
  · rw [slot,if_pos h]; exact ⟨(scalar_digit ..).symm,(upper_digit_on G h n).symm⟩
  · rw [slot,if_neg h]; exact ⟨(scalar_digit ..).symm,(upper_digit_off G h _).symm⟩

lemma sizes (n : ℕ) : Cell.lowSize (B.cells n) = G.P B.l ∧ G.P B.l*Cell.highSize (B.cells n)=G.P B.h := by
  have hr := WorldDigits.sizes (B.slot n) (scalar G) (upper G B.l B.h)
    (fun j ↦ (B.slot_radices n j).1) (fun j ↦ (B.slot_radices n j).2) 0 (2*B.l)
  exact ⟨hr.1.trans (scalar_even ..),congrArg (G.P B.l * ·) hr.2 |>.trans (upper_end G B.lh B.close)⟩

lemma target (n : ℕ) : Cell.lowValue (B.cells n)+G.P B.l*Cell.highValue (B.cells n) = n%G.P B.h := by
  have hv := WorldDigits.values (B.slot n) (scalar G) (upper G B.l B.h)
    (fun j ↦ (B.slot_radices n j).1) (fun j ↦ (B.slot_radices n j).2) n (n/G.P B.l)
    (fun j ↦ (B.slot_targets n j).1) (fun j ↦ (B.slot_targets n j).2) 0 (2*B.l)
  have h₁ : Cell.lowValue (B.cells n)=n%G.P B.l := by
    rw [cells,show G.P B.l=(scalar G).period (2*B.l) from (scalar_even ..).symm,hv.1]
    simp [portion,Radix.width_zero]
  have h₂ : Cell.highValue (B.cells n)=(n/G.P B.l)%(upper G B.l B.h).period (2*B.l) := by
    rw [cells,hv.2]; simp [portion,Radix.width_zero]
  rw [h₁,h₂,←upper_end G B.lh B.close,Nat.mod_mul]


/-- Bool-valued operand selector, true for the left and false for the right. -/
def side (B : Span G) (a : Bool) : ℕ := if a then B.i else B.k

def mask (a : Bool) (d : Cell) : Finset DPoint := if a then d.A else d.B

lemma mask_bound (a : Bool) (d : Cell) : Bounded d.r d.s (mask a d) := by
  cases a <;> first | exact d.hA | exact d.hB

lemma mask_layer (D : Layer.Family) {r s n : ℕ} {u v : ℕ} (hr : n<r) (hs : s<D.p^2)
    (a b c : Bool) : (u,v) ∈ mask a (Prepared.layerCell D b c hr hs) ↔
       u<r ∧ v∈Prepared.layerMask D (if a then b else c) u := by
  cases a <;> apply mem_tagged

lemma mask_blank {r n u v : ℕ} (hn : n<r) (a : Bool) :
    (u,v)∈mask a (Prepared.blankCell hn) ↔ u<r ∧ v<1 := by
  cases a <;> change _∈tagged _ _ ↔ _ <;> rw [mem_tagged] <;> simp

lemma inc_side (a : Bool) : G.activeSlots (B.side a) ⊆ Ico B.l B.h := by
  cases a <;> first | exact B.incL | exact B.incR

/-- How each paired slot decodes on an ordinary nonnegative integer. -/
lemma slot_mem (n j x : ℕ) (a : Bool) :
    ((scalar G).digit x j,(upper G B.l B.h).digit (x/G.P B.l) j) ∈ mask a (B.slot n j) ↔
      (j∈G.activeSlots (B.side a) → G.digit x j∈(G.D j).raw ((G.D j).tag (G.port x j))) := by
  rw [scalar_digit]
  by_cases hj : j∈Ico B.l B.h
  · rw [slot,if_pos hj,upper_digit_on G hj,mask_layer,and_iff_right (port_lt (G:=G) x j)]
    have hc : (if a then active G B.i j else active G B.k j) = active G (B.side a) j := by cases a <;> rfl
    rw [hc]
    by_cases hiz : j∈G.activeSlots (B.side a)
    · simp only [active,hiz,decide_true,Prepared.layerMask,↓reduceIte,true_implies]
    · have hz := G.radix.digit_lt x j
      simpa [active,hiz,Prepared.layerMask] using hz
  · rw [slot,if_neg hj,upper_digit_off _ hj,mask_blank]
    have hna : j∉G.activeSlots (B.side a) := fun h ↦ hj (B.inc_side a h)
    simp [hna,port_lt (G:=G) x j]

lemma prefix_sizes (n : ℕ) {j : ℕ} (hl : B.l≤j) (hh : j≤B.h) :
    Cell.lowSize (word (B.slot n) 0 j) = place G j ∧
    G.P B.l*Cell.highSize (word (B.slot n) 0 j) = G.P j := by
  obtain ⟨h₀,h₁⟩ := WorldDigits.sizes (B.slot n) (scalar G) (upper G B.l B.h)
    (fun j ↦ (B.slot_radices n j).1) (fun j ↦ (B.slot_radices n j).2) 0 j
  refine ⟨h₀.trans (scalar_period ..),?_⟩
  rw [h₁]
  simpa [max_eq_left hl,min_eq_left hh] using upper_period G B.lh j

/-- Actual-split membership criterion on either operand, uniform over all target digits. -/
lemma support_split (n x : ℕ) (hx : x<G.P B.h) (a : Bool) :
    (x % G.P B.l,x / G.P B.l) ∈ support (mask a) (B.cells n) ↔ WorldDigits.passes G (B.side a) x := by
  have hp := G.radix.width_pos 0 B.l
  have hx' : x/G.P B.l < (upper G B.l B.h).period (2*B.l) := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    simpa [mul_comm] using hx.trans_eq (upper_end G B.lh B.close).symm
  have pl : portion (scalar G) x 0 (2*B.l) = x % G.P B.l := by
    rw [← scalar_even G]; simp [portion,Radix.width_zero]
  have ph : portion (upper G B.l B.h) (x/G.P B.l) 0 (2*B.l) = x / G.P B.l := by
    change _ / (upper G B.l B.h).period 0 % (upper G B.l B.h).period (2*B.l) = _
    simp [Radix.width_zero,Nat.mod_eq_of_lt hx']
  rw [←pl, ←ph, cells, WorldDigits.support_iff (B.slot n) (scalar G) (upper G B.l B.h)
    (fun j ↦ (B.slot_radices n j).1) (fun j ↦ (B.slot_radices n j).2) _ (mask_bound _)]
  simp_rw [B.slot_mem]
  constructor
  · intro h j hj; exact h j (by omega) (by have h₀:=(mem_Ico.mp (B.inc_side a hj)).2; have:=B.close; omega) hj
  · intro h j _ _ hj; exact h j hj

lemma left_iff (n x : ℕ) (hx : x<G.P B.h) :
    (x%G.P B.l,x/G.P B.l)∈Cell.leftSet (B.cells n) ↔ WorldDigits.passes G B.i x :=
  B.support_split n x hx true

lemma right_iff (n x : ℕ) (hx : x<G.P B.h) :
    (x%G.P B.l,x/G.P B.l)∈Cell.rightSet (B.cells n) ↔ WorldDigits.passes G B.k x :=
  B.support_split n x hx false

lemma passes_ctx (a : Bool) {x : ℕ} (he : (G.ctx x).era=B.side a) :
    G.passes (G.ctx x) x ↔ WorldDigits.passes G (B.side a) x := by
  rw [passes_of_ctx,he]
  rw [he]; intro j hj
  have h := B.close
  have h' := (mem_Ico.mp (B.inc_side a hj)).2
  have hs : B.l≤G.lo (B.side a) := by cases a <;> first | exact B.li | exact B.lk
  omega

/-- Smallest possible enclosing span of the two era windows. -/
def enclosing (G : World) (i k : ℕ) (hclose : max (G.hi i) (G.hi k) ≤ 2*min (G.lo i) (G.lo k)) : Span G :=
  ⟨i,k,min (G.lo i) (G.lo k),max (G.hi i) (G.hi k),min_le_left ..,min_le_right ..,le_max_left ..,le_max_right ..,hclose⟩

lemma enclosing_period (i k : ℕ) (hc : max (G.hi i) (G.hi k) ≤ 2*min (G.lo i) (G.lo k)) :
    G.P (enclosing G i k hc).h = max (G.U i) (G.U k) := by
  change G.P (max (G.hi i) (G.hi k)) = max (G.P (G.hi i)) (G.P (G.hi k))
  exact G.radix.period_mono.map_max ..

end Span
end
end Erdos66.WorldGrid
