import Submission.HeavyWord
/-! Positions in a pinned path and the two bounded-window estimates. -/
namespace TurEx.Link
open SimpleGraph Finset Function
open scoped Classical

abbrev Chain (W : Type) (h : ℕ) := Word W (h+3)
variable {W : Type} {h B : ℕ} {G : SimpleGraph W}

abbrev bodyWord (p : Chain W h) : Word W (h+1) := Hvy.pre (Hvy.aft p)
abbrev left (p : Chain W h) := Hvy.beg (bodyWord p)
abbrev right (p : Chain W h) := Hvy.tip (bodyWord p)
abbrev middle (p : Chain W h) (i : Fin h) := bodyWord p i.castSucc.succ
abbrev key (p : Chain W h) := (left p, right p)

theorem body_ok {p : Chain W h} (hp : p.ok G) : (bodyWord p).ok G := Hvy.pre_ok (Hvy.aft_ok hp)

theorem spoke_left {p : Chain W h} (hp : p.ok G) : G.Adj (Hvy.beg p) (left p) := hp.2 0

theorem spoke_right {p : Chain W h} (hp : p.ok G) : G.Adj (Hvy.tip p) (right p) :=
  ((hp.2 (Fin.last (h+2)))).symm

theorem body_eq (p : Chain W h) : stretch (left p) (right p) (middle p) = bodyWord p := by
  funext i
  refine Fin.cases (by simp [stretch]) (fun j ↦ ?_) i
  refine Fin.lastCases (by simp [stretch]) (fun a ↦ by simp [stretch]) j

/-- Colors 0 and 1 mark the branch banks, 2 the private interiors. We also
mark the two common pins (3 and 4) to make all disjointness explicit. -/
def role (h : ℕ) (i : Fin (h+4)) : Fin 5 :=
  if i.val = 0 then 3 else if i.val = h+3 then 4 else if i.val = 1 then 0
  else if i.val = h+2 then 1 else 2

def Painted (c : W → Fin 5) (p : Chain W h) : Prop := ∀ i, c (p i) = role h i

theorem paint_beg {c : W → Fin 5} {p : Chain W h} (hp : Painted c p) : c (Hvy.beg p) = 3 := by
  simpa [role] using hp 0

theorem paint_tip {c : W → Fin 5} {p : Chain W h} (hp : Painted c p) : c (Hvy.tip p) = 4 := by
  simpa [role] using hp (Fin.last (h+3))

theorem paint_left {c : W → Fin 5} {p : Chain W h} (hp : Painted c p) : c (left p) = 0 := by
  change c (p (0 : Fin (h+2)).castSucc.succ) = _
  rw [hp]; simp [role]

theorem paint_right {c : W → Fin 5} {p : Chain W h} (hp : Painted c p) : c (right p) = 1 := by
  simpa [role] using hp (Fin.last (h+1)).castSucc.succ

theorem paint_middle {c : W → Fin 5} {p : Chain W h} (hp : Painted c p) (i : Fin h) :
    c (middle p i) = 2 := by
  have hi := i.isLt
  change c (p i.castSucc.succ.castSucc.succ) = _
  rw [hp]; simp [role,show i.val ≠ h+1 by omega,show i.val ≠ h by omega]

variable [Fintype W] {A S : Finset (Chain W h)} {z w : W}

/-- At fixed pins, retaining the middle window determines the whole chain. -/
theorem key_bound (hs : S ⊆ A) (he : ∀ p ∈ S, ends p = (z,w))
    (hb : BoundedSeg A (h+1) B) (xy : W × W) : (Hvy.fib S key xy).card ≤ B := by
  classical
  let f (p : Chain W h) := seg p 1 (h+1) (by omega)
  have eqf (p : Chain W h) : f p = bodyWord p := by
    funext i; apply congrArg p; ext; simp [Nat.add_comm]
  apply le_trans _ (hb 1 (by omega) xy)
  apply card_le_card_of_injOn f
  · intro p hp
    obtain ⟨hp,hk⟩ := Hvy.mem_fib.mp hp
    exact mem_filter.mpr ⟨mem_image_of_mem f (hs hp),by rw [eqf]; exact hk⟩
  · intro p hp q hq hf
    have epq := (he p (Hvy.mem_fib.mp hp).1).trans (he q (Hvy.mem_fib.mp hq).1).symm
    obtain ⟨hz,hw⟩ := Prod.mk.inj epq
    rw [eqf,eqf] at hf
    exact Hvy.word_ext' (Hvy.word_ext hf hw) hz

/-- At an interior slot both the prefix and suffix have lengths between 1
and `h+1`. Their ordered pair determines the chain. -/
theorem middle_bound (hs : S ⊆ A) (he : ∀ p ∈ S, ends p = (z,w))
    (hb : ∀ j, 0 < j → j ≤ h+1 → BoundedSeg A j B) (i : Fin h) (v : W) :
    (Hvy.fib S (fun p ↦ middle p i) v).card ≤ B*B := by
  classical
  let k := h+3
  let t := i.val + 2
  have hi := i.isLt
  have ht : 0 < t ∧ t ≤ h+1 := by dsimp [t]; omega
  have hsuf : 0 < k-t ∧ k-t ≤ h+1 := by dsimp [k,t]; omega
  let f (p : Chain W h) := seg p 0 t (by dsimp [k,t] at *; omega)
  let g (p : Chain W h) := seg p t (k-t) (by dsimp [k,t] at *; omega)
  let L := Hvy.fib (A.image f) ends (z,v)
  let R := Hvy.fib (A.image g) ends (v,w)
  have hL : L.card ≤ B := by
    convert! hb t ht.1 ht.2 0 (by dsimp [t]; omega) (z,v) using 2
    ext; simp [L,f,Hvy.fib]
  have hR : R.card ≤ B := by
    convert! hb (k-t) hsuf.1 hsuf.2 t (by dsimp [k,t]; omega) (v,w) using 2
    ext; simp [R,g,Hvy.fib]
  calc _ ≤ (L ×ˢ R).card := by
         apply card_le_card_of_injOn (fun p ↦ (f p,g p))
         · intro p hp
           obtain ⟨hp,hv⟩ := Hvy.mem_fib.mp hp
           obtain ⟨hz,hw⟩ := Prod.mk.inj (he p hp)
           apply mem_product.mpr
           constructor
           · refine Hvy.mem_fib.mpr ⟨mem_image_of_mem f (hs hp), Prod.ext hz ?_⟩
             change p _ = v; rw [← hv]; apply congrArg p; ext; simp [t]
           · refine Hvy.mem_fib.mpr ⟨mem_image_of_mem g (hs hp), Prod.ext ?_ ?_⟩
             · exact hv
             · change p _ = w; rw [← hw]; apply congrArg p; ext; simp [k,t]; omega
         · intro p _ q _ hfg
           obtain ⟨hf,hg⟩ := Prod.mk.inj hfg
           funext j
           by_cases hj : j.val ≤ t
           · simpa [f,seg] using congrFun hf ⟨j.val,by omega⟩
           · have hl : j.val < k+1 := j.isLt
             simpa [g,seg,Nat.add_sub_of_le (by omega : t ≤ j.val)] using
               congrFun hg ⟨j.val-t, by omega⟩
       _ ≤ _ := by rw [card_product]; gcongr

end TurEx.Link
