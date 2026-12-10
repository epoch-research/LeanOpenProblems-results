import Submission.RTLinks

/-! The two terminals in each visited group, with path and terminal load bounds. -/
namespace EG184.RT.Links
open Finset

variable {P : Finset (List ℕ)} {g : ℕ → ℕ} {I : Finset ℕ} {F : Edges}
variable {T : Family P g I} (L : Links T F)

abbrev Site (P : Finset (List ℕ)) := ↥P × ℕ

def enter (k : Site P) := if k.2 = 0 then stop k.1.val else L.right k.1 (k.2 - 1)
def leave (k : Site P) := if k.2 = (T k.1).n then start k.1.val else L.left k.1 k.2

abbrev Touch (k : Site P) (x : ℕ) := x = L.enter k ∨ x = L.leave k

def active : Finset (Site P) :=
  ((univ : Finset ↥P).biUnion fun p => (range ((T p).n+1)).image (fun i => (p,i))).filter
    (fun k => L.enter k ≠ L.leave k)

@[simp] theorem mem_active {k : Site P} : k ∈ L.active ↔ k.2 ≤ (T k.1).n ∧ L.enter k ≠ L.leave k := by
  rcases k with ⟨p,i⟩; simp [active]

theorem touch_lab {k : Site P} (hk : k.2 ≤ (T k.1).n) {x : ℕ} (h : L.Touch k x) :
    g x = (T k.1).lab k.2 := by
  rcases k with ⟨p,i⟩
  rcases h with rfl | rfl
  · cases i with
    | zero => exact (T p).first.symm
    | succ i => exact L.dst p i (by dsimp at hk; omega)
  · by_cases hi : i = (T p).n
    · simpa [leave,hi] using (T p).last.symm
    · simpa [leave,hi] using L.src p i (lt_of_le_of_ne hk hi)

theorem origin {k : Site P} (hk : k.2 ≤ (T k.1).n) {x : ℕ} (h : L.Touch k x) :
    (x = stop k.1.val ∨ x = start k.1.val) ∨
      ∃ i < (T k.1).n, x = L.left k.1 i ∨ x = L.right k.1 i := by
  rcases k with ⟨p,i⟩
  rcases h with rfl | rfl
  · cases i with
    | zero => exact .inl (.inl rfl)
    | succ i => exact .inr ⟨i,hk,.inr rfl⟩
  · by_cases hi : i = (T p).n
    · exact .inl (.inr (if_pos hi))
    · exact .inr ⟨i,lt_of_le_of_ne hk hi,.inl (if_neg hi)⟩

def load (x : ℕ) := L.active.filter (fun k => L.Touch k x)
def onPath (p : ↥P) := L.active.filter (fun k => k.1 = p)

theorem path_load (p : ↥P) : (L.onPath p).card ≤ I.card := by
  apply card_le_card_of_injOn (fun k => (T k.1).lab k.2)
  · intro k hk; exact (T k.1).inside _ (L.mem_active.mp (mem_filter.mp hk).1).1
  · rintro ⟨q,i⟩ hq ⟨r,j⟩ hr he
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    obtain ⟨hr,hr'⟩ := mem_filter.mp hr
    change q = p at hq'; change r = p at hr'; subst q; subst r
    exact Prod.ext rfl ((T p).inj (L.mem_active.mp hq).1 (L.mem_active.mp hr).1 he)

theorem load_path_inj (x : ℕ) : Set.InjOn Prod.fst (L.load x : Set (Site P)) := by
  rintro ⟨p,i⟩ hi ⟨q,j⟩ hj hp
  change p = q at hp; subst q
  obtain ⟨hi,hx⟩ := mem_filter.mp hi
  obtain ⟨hj,hx'⟩ := mem_filter.mp hj
  have hi' := (L.mem_active.mp hi).1
  have hj' := (L.mem_active.mp hj).1
  exact Prod.ext rfl ((T p).inj hi' hj' ((L.touch_lab hi' hx).symm.trans (L.touch_lab hj' hx')))

variable {V X : Finset ℕ} {E : Edges} {t : ℕ} {R : Reserve V X E g t}

/-- A join terminal is either an end of this core path, or certified by an
incident reserved edge allocated to this path. -/
theorem source (L : Links T R.F) (hX : X ⊆ V) (pack : PathPack R.A (ind R.A E) P)
    {k : Site P} (hk : k.2 ≤ (T k.1).n) {x : ℕ} (hx : L.Touch k x) :
    (x ∈ R.A ∧ Ends x k.1.val) ∨
      ∃ i < (T k.1).n, ∃ y ∈ nbr V R.F x, s(x,y) = s(L.left k.1 i,L.right k.1 i) ∧ x ∈ X \ R.A := by
  rcases L.origin hk hx with h | ⟨i,hi,h⟩
  · have hp := pack.paths _ k.1.property
    obtain ⟨h₁,h₂,h₃,h₄⟩ := core_info hp.2.1 hp.2.2
    rcases h with rfl | rfl
    · exact .inl ⟨h₂,.inr h₄⟩
    · exact .inl ⟨h₁,.inl h₃⟩
  · have hf := L.allowed _ _ hi
    obtain ⟨_,hl,hr⟩ := mem_ind.mp (R.Fsub hf)
    rcases h with rfl | rfl
    · exact .inr ⟨i,hi,_,mem_nbr.mpr ⟨hX (mem_sdiff.mp hr).1,hf⟩,rfl,hl⟩
    · exact .inr ⟨i,hi,_,mem_nbr.mpr ⟨hX (mem_sdiff.mp hl).1,Sym2.eq_swap ▸ hf⟩,Sym2.eq_swap,hr⟩

theorem inX (L : Links T R.F) (hX : X ⊆ V) (pack : PathPack R.A (ind R.A E) P)
    {k : Site P} (hk : k.2 ≤ (T k.1).n) {x : ℕ} (hx : L.Touch k x) : x ∈ X := by
  rcases L.source hX pack hk hx with h | ⟨_,_,_,_,_,h⟩
  · exact R.Asub h.1
  · exact (mem_sdiff.mp h).1

theorem end_of_core (L : Links T R.F) (hX : X ⊆ V) (pack : PathPack R.A (ind R.A E) P)
    {k : Site P} (hk : k.2 ≤ (T k.1).n) {x : ℕ} (hx : L.Touch k x) (hA : x ∈ R.A) : Ends x k.1.val := by
  rcases L.source hX pack hk hx with h | ⟨_,_,_,_,_,h⟩
  · exact h.2
  · exact ((mem_sdiff.mp h).2 hA).elim

/-- Each incident join is identified by its path. Inside `A`, charge to that
path's endpoint token; elsewhere charge injectively to a reserved neighbor. -/
theorem terminal_load (L : Links T R.F) (hX : X ⊆ V) (pack : PathPack R.A (ind R.A E) P) (x : ℕ) :
    (L.load x).card ≤ t^25 + 4 := by
  classical
  by_cases hA : x ∈ R.A
  · have h : (L.load x).card ≤ (P.filter (Ends x)).card := by
      apply card_le_card_of_injOn (fun k => k.1.val)
      · intro k hk
        obtain ⟨hk,hx⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨k.1.property,L.end_of_core hX pack (L.mem_active.mp hk).1 hx hA⟩
      · exact fun _ hk _ hj he => L.load_path_inj x hk hj (Subtype.ext he)
    have := pack.ends x; omega
  · have witness (k : ↥(L.load x)) : ∃ y ∈ nbr V R.F x, ∃ i < (T k.val.1).n,
          s(x,y) = s(L.left k.val.1 i,L.right k.val.1 i) := by
      obtain ⟨hk,hx⟩ := mem_filter.mp k.property
      rcases L.source hX pack (L.mem_active.mp hk).1 hx with h | ⟨i,hi,y,hy,he,_⟩
      · exact (hA h.1).elim
      · exact ⟨y,hy,i,hi,he⟩
    choose y hy i hi he using witness
    let f (k : ↥(L.load x)) : ↥(nbr V R.F x) := ⟨y k,hy k⟩
    have hf : Function.Injective f := by
      intro j k h
      have hy' : y j = y k := congrArg Subtype.val h
      have eqn := (he j).symm.trans ((congrArg (fun z => s(x,z)) hy').trans (he k))
      exact Subtype.ext (L.load_path_inj x j.property k.property (L.unique (hi j) (hi k) eqn))
    have hc : (L.load x).card ≤ (nbr V R.F x).card := by simpa using Fintype.card_le_of_injective f hf
    have := R.degree x; omega

end EG184.RT.Links
