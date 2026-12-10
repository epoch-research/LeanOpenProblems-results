import Submission.Upper.Goals

/-! Cutting, joining and counting the `Fin`-indexed walks in `UP.Defs`. -/
namespace TuranLift.MomProof
open Finset Function

variable {V : Type} {G : SimpleGraph V} {a b n : ℕ}

abbrev Word (V : Type) (n : ℕ) := Fin (n+1) → V

def get (p : Word V n) (t : ℕ) (ht : t ≤ n) : V := p ⟨t, by omega⟩

theorem get_eq (p : Word V n) {t u : ℕ} {ht : t ≤ n} {hu : u ≤ n} (h : t = u) :
    get p t ht = get p u hu := by subst u; rfl

theorem word_ext {p q : Word V n} (h : ∀ t (ht : t ≤ n), get p t ht = get q t ht) : p = q :=
  funext fun i => h i.val (by omega)

theorem ok_iff (p : Word V n) : WalkOK G p ↔
    ∀ t (ht : t < n), G.Adj (get p t ht.le) (get p (t+1) ht) := by
  exact ⟨fun h t ht => h ⟨t,ht⟩, fun h i => h i.val i.isLt⟩

theorem mem_walks_iff [Fintype V] {p : Word V n} {x y : V} :
    p ∈ walks G n x y ↔ WalkOK G p ∧ p 0 = x ∧ p (Fin.last n) = y := by
  classical simp [walks]

def seg (p : Word V n) (s l : ℕ) (hs : s+l ≤ n) : Word V l :=
  fun i => get p (s+i.val) (by omega)

@[simp] theorem get_seg (p : Word V n) (s l : ℕ) (hs : s+l ≤ n) (t : ℕ) (ht : t ≤ l) :
    get (seg p s l hs) t ht = get p (s+t) (by omega) := rfl

theorem seg_ok (p : Word V n) (hp : WalkOK G p) (s l : ℕ) (hs : s+l ≤ n) :
    WalkOK G (seg p s l hs) := by
  rw [ok_iff] at hp ⊢
  exact fun t ht => hp (s+t) (by omega)

def join (p : Word V a) (q : Word V b) : Word V (a+b) := fun i =>
  if h : i.val ≤ a then get p i.val h else get q (i.val-a) (by omega)

theorem get_join_left (p : Word V a) (q : Word V b) (t : ℕ) (ht : t ≤ a) :
    get (join p q) t (by omega) = get p t ht := by simp [get, join, ht]

theorem get_join_right (p : Word V a) (q : Word V b) (hm : p (Fin.last a) = q 0)
    (t : ℕ) (ht : t ≤ b) : get (join p q) (a+t) (by omega) = get q t ht := by
  cases t with
  | zero => exact (get_join_left p q a le_rfl).trans hm
  | succ t => simp [get, join]

theorem join_ok (p : Word V a) (q : Word V b) (hp : WalkOK G p) (hq : WalkOK G q)
    (hm : p (Fin.last a) = q 0) : WalkOK G (join p q) := by
  rw [ok_iff] at hp hq ⊢
  intro t ht
  by_cases h : t < a
  · rw [get_join_left _ _ _ (by omega), get_join_left _ _ _ (by omega)]
    exact hp t h
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [get_join_right _ _ hm s (by omega), get_eq (join p q) (u:=a+(s+1)) (hu:=by omega) (show a+s+1 = a+(s+1) by omega), get_join_right _ _ hm (s+1) (by omega)]
    exact hq s (by omega)

theorem join_zero (p : Word V a) (q : Word V b) : join p q 0 = p 0 :=
  get_join_left _ _ 0 (by omega)

theorem join_last (p : Word V a) (q : Word V b) (hm : p (Fin.last a) = q 0) :
    join p q (Fin.last (a+b)) = q (Fin.last b) := get_join_right _ _ hm b le_rfl

theorem join_inj {p p' : Word V a} {q q' : Word V b} (hm : p (Fin.last a) = q 0)
    (hm' : p' (Fin.last a) = q' 0) (e : join p q = join p' q') : p = p' ∧ q = q' := by
  constructor <;> apply word_ext <;> intro t ht
  · simpa only [get_join_left _ _ t ht] using congrArg (fun f : Word V (a+b) => get f t (by omega)) e
  · simpa only [get_join_right _ _ hm t ht, get_join_right _ _ hm' t ht] using
      congrArg (fun f : Word V (a+b) => get f (a+t) (by omega)) e

def flip (p : Word V n) : Word V n := fun i => p i.rev

@[simp] theorem flip_flip (p : Word V n) : flip (flip p) = p := by funext; simp [flip]

@[simp] theorem flip_zero (p : Word V n) : flip p 0 = p (Fin.last n) := by simp [flip]

@[simp] theorem flip_last (p : Word V n) : flip p (Fin.last n) = p 0 := by simp [flip]

theorem flip_ok {p : Word V n} (h : WalkOK G p) : WalkOK G (flip p) := by
  intro i
  simpa only [flip, Fin.rev_castSucc, Fin.rev_succ] using (h i.rev).symm

section Count
variable [Fintype V] (G)

noncomputable def count (n : ℕ) (x y : V) : ℕ := (walks G n x y).card

private abbrev Pieces (a b : ℕ) (x y : V) :=
  Σ z : V, (walks G a x z) × (walks G b z y)

private def glue {x y : V} (u : Pieces G a b x y) : walks G (a+b) x y :=
  ⟨join u.2.1.val u.2.2.val, by
    obtain ⟨hp,h0,hz⟩ := mem_walks_iff.mp u.2.1.property
    obtain ⟨hq,hz',hy⟩ := mem_walks_iff.mp u.2.2.property
    have hm := hz.trans hz'.symm
    exact mem_walks_iff.mpr ⟨join_ok _ _ hp hq hm, (join_zero ..).trans h0,
      (join_last _ _ hm).trans hy⟩⟩

private theorem glue_bijective {x y : V} : Bijective (glue G (a:=a) (b:=b) (x:=x) (y:=y)) := by
  constructor
  · rintro ⟨z, ⟨p,hp⟩, ⟨q,hq⟩⟩ ⟨z', ⟨p',hp'⟩, ⟨q',hq'⟩⟩ e
    obtain ⟨_,_,hz⟩ := mem_walks_iff.mp hp
    obtain ⟨_,hzq,_⟩ := mem_walks_iff.mp hq
    obtain ⟨_,_,hz'⟩ := mem_walks_iff.mp hp'
    obtain ⟨_,hzq',_⟩ := mem_walks_iff.mp hq'
    have h := join_inj (hz.trans hzq.symm) (hz'.trans hzq'.symm) (congrArg Subtype.val e)
    obtain ⟨rfl, rfl⟩ := h
    cases hz.symm.trans hz'
    rfl
  · rintro ⟨p,hp⟩
    obtain ⟨hok,hx,hy⟩ := mem_walks_iff.mp hp
    let z := get p a (by omega)
    let l := seg p 0 a (by omega)
    let r := seg p a b le_rfl
    have hl : l ∈ walks G a x z := mem_walks_iff.mpr ⟨seg_ok _ hok 0 a (by omega), hx, by simp [l, seg, z]⟩
    have hr : r ∈ walks G b z y := mem_walks_iff.mpr ⟨seg_ok _ hok a b le_rfl, by simp [r, seg, z], hy⟩
    refine ⟨⟨z, ⟨l,hl⟩, ⟨r,hr⟩⟩, Subtype.ext ?_⟩
    change join l r = p
    apply word_ext
    intro t ht
    by_cases h : t ≤ a
    · rw [get_join_left _ _ t h]; simp [l]
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (by omega : a ≤ t)
      rw [get_join_right _ _ ((mem_walks_iff.mp hl).2.2.trans (mem_walks_iff.mp hr).2.1.symm) s (by omega)]
      rfl

theorem count_add (a b : ℕ) (x y : V) : count G (a+b) x y = ∑ z, count G a x z * count G b z y := by
  classical
  have e := Fintype.card_congr (Equiv.ofBijective _ (glue_bijective G (a:=a) (b:=b) (x:=x) (y:=y)))
  simpa [Pieces, Fintype.card_sigma, Fintype.card_prod, count] using e.symm

theorem count_symm (n : ℕ) (x y : V) : count G n x y = count G n y x := by
  classical
  have hf {x y : V} (p : walks G n x y) : flip p.val ∈ walks G n y x := by
    obtain ⟨hw,hx,hy⟩ := mem_walks_iff.mp p.property
    exact mem_walks_iff.mpr ⟨flip_ok hw, (flip_zero _).trans hy, (flip_last _).trans hx⟩
  let e : walks G n x y ≃ walks G n y x := {
    toFun := fun p => ⟨flip p.val, hf p⟩
    invFun := fun p => ⟨flip p.val, hf p⟩
    left_inv := fun p => Subtype.ext (flip_flip _)
    right_inv := fun p => Subtype.ext (flip_flip _) }
  simpa [count] using Fintype.card_congr e

theorem count_zero (x y : V) [DecidableEq V] : count G 0 x y = if x = y then 1 else 0 := by
  classical
  by_cases e : x = y
  · subst y
    have h : walks G 0 x x = {fun _ => x} := by
      ext p
      rw [mem_walks_iff, mem_singleton]
      constructor
      · intro h; funext i; fin_cases i; exact h.2.1
      · rintro rfl; exact ⟨fun i => i.elim0, rfl,rfl⟩
    simp [count,h]
  · have h : walks G 0 x y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨_,h1,h2⟩ := mem_walks_iff.mp hp
      exact e (h1.symm.trans h2)
    simp [count,h,e]

theorem count_one [DecidableRel G.Adj] (x y : V) : count G 1 x y = if G.Adj x y then 1 else 0 := by
  classical
  by_cases e : G.Adj x y
  · let f : Word V 1 := Fin.cons x (fun _ => y)
    have h : walks G 1 x y = {f} := by
      ext p
      rw [mem_walks_iff, mem_singleton]
      constructor
      · intro hp; funext i; fin_cases i
        · exact hp.2.1
        · exact hp.2.2
      · rintro rfl; exact ⟨fun i => by fin_cases i; exact e, rfl,rfl⟩
    simp [count,h,e]
  · have h : walks G 1 x y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hw,rfl,rfl⟩ := mem_walks_iff.mp hp
      exact e (hw 0)
    simp [count,h,e]

/-- Local diagonal even moment: the number of returns after `j+j` steps. -/
noncomputable def diag (j : ℕ) (x : V) : ℕ := count G (j+j) x x

theorem diag_sum (j : ℕ) (x : V) : diag G j x = ∑ y, count G j x y ^ 2 := by
  unfold diag
  rw [count_add]
  exact sum_congr rfl fun y _ => by rw [count_symm G j y x, sq]

theorem mom_sum (j : ℕ) : mom G j = ∑ x, diag G j x := by simp only [mom, diag_sum, count]

@[simp] theorem mom_zero : mom G 0 = Fintype.card V := by
  classical simp [mom_sum, diag, count_zero]

@[simp] theorem diag_one [DecidableRel G.Adj] (x : V) : diag G 1 x = G.degree x := by
  classical
  rw [diag_sum, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]
  apply sum_congr rfl
  intro y _
  by_cases e : G.Adj x y <;> simp [count_one, e]

end Count
end TuranLift.MomProof
