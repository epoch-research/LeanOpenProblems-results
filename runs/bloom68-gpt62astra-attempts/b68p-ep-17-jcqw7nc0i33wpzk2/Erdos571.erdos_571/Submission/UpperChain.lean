import Submission.UpperLight

namespace E571.UpperProof
open Finset
variable {W : Type*} {G : SimpleGraph W} {a b m : ℕ}

noncomputable def verts (p : Tuple W m) := img univ p
@[simp] theorem mem_verts {p : Tuple W m} {w : W} : w ∈ verts p ↔ ∃ i, p i = w := by simp [verts]
theorem card_verts (p : Tuple W m) : (verts p).card ≤ m+1 := by classical exact card_image_le.trans_eq (by simp)

theorem internal_or_end (p : Tuple W m) (i : Fin (m+1)) : p i = first p ∨ p i = last p ∨ Internal i := by
  by_cases h : i.val = 0
  · exact Or.inl (congrArg p (Fin.ext h))
  by_cases h' : i.val = m
  · exact Or.inr (Or.inl (congrArg p (Fin.ext h')))
  exact Or.inr (Or.inr ⟨by omega,by omega⟩)

theorem Link.symm {x y : W} {T : Finset W} : Link G m x y T → Link G m y x T := by
  rintro ⟨p,hp,hx,hy,ha⟩; refine ⟨reverse p,hp.reverse,(first_reverse p).trans hy,(last_reverse p).trans hx,?_⟩
  rintro i ⟨hi,hi'⟩
  apply ha i.rev
  unfold Internal
  have hv : i.rev.val = m-i.val := by simp [Fin.rev]
  rw [hv]; omega

def glue (p : Tuple W a) (q : Tuple W b) : Tuple W (a+b) := fun i =>
  if h : i.val < a then p ⟨i,by omega⟩ else q ⟨i.val-a,by omega⟩

theorem glue_right (p : Tuple W a) (q : Tuple W b) (i : Fin (a+b+1)) (h : a ≤ i.val) :
    glue p q i = q ⟨i.val-a,by omega⟩ := by simp [glue,not_lt.mpr h]
theorem glue_left {p : Tuple W a} {q : Tuple W b} (ht : last p = first q) (i : Fin (a+b+1)) (h : i.val ≤ a) :
    glue p q i = p ⟨i.val,by omega⟩ := by
  rcases h.lt_or_eq with h|h
  · simp [glue,h]
  · rw [glue_right _ _ _ h.ge]; convert ht.symm using 1
    · apply congrArg q; apply Fin.ext; simp [h]
    · apply congrArg p; exact Fin.ext h

theorem link_onto [DecidableEq W] {x z y : W} {T : Finset W} {q : Tuple W b} (hq : Valid G q)
    (hqz : first q = z) (hqy : last q = y) (hqx : x ∉ verts q) (hqT : ∀ i : Fin (b+1), i.val < b → q i ∉ T)
    (h : Link G a x z (T ∪ verts q)) : Link G (a+b) x y T := by
  obtain ⟨p,hp,hx,hz,hpT⟩ := h
  have ht := hz.trans hqz.symm
  have dis (i : Fin (a+1)) (hi : i.val < a) (j : Fin (b+1)) : p i ≠ q j := by
    intro e; have he : p i ∈ verts q := mem_verts.mpr ⟨j,e.symm⟩
    by_cases h0 : i.val = 0
    · have hh : p i = x := (congrArg p (show i=0 from Fin.ext h0)).trans hx
      exact hqx (hh ▸ he)
    exact hpT i ⟨by omega,hi⟩ (mem_union_right _ he)
  refine ⟨glue p q,⟨?_,?_⟩, (glue_left ht 0 (by simp)).trans hx,?_,?_⟩
  · intro i j e; by_cases hi : i.val < a <;> by_cases hj : j.val < a
    · rw [glue_left ht _ hi.le,glue_left ht _ hj.le] at e; apply Fin.ext; exact congrArg (Fin.val (n := a+1)) (hp.1 e)
    · rw [glue_left ht _ hi.le,glue_right _ _ _ (by omega)] at e; exact (dis _ hi _ e).elim
    · rw [glue_right _ _ _ (by omega),glue_left ht _ hj.le] at e; exact (dis _ hj _ e.symm).elim
    · rw [glue_right _ _ _ (by omega),glue_right _ _ _ (by omega)] at e
      have hh := congrArg Fin.val (hq.1 e); change i.val-a = j.val-a at hh; exact Fin.ext (by omega)
  · intro i; by_cases hi : i.val < a
    · rw [glue_left ht _ (by simpa using hi.le),glue_left ht _ (by simpa using hi)]; exact hp.2 ⟨i,hi⟩
    · rw [glue_right _ _ _ (by simp;omega),glue_right _ _ _ (by simp;omega)]
      convert hq.2 ⟨i.val-a,by omega⟩ using 2 <;> apply Fin.ext <;> simp <;> omega
  · change glue p q _ = y; rw [glue_right _ _ _ (by simp)]; convert hqy using 1; apply congrArg q; apply Fin.ext; simp
  · rintro i ⟨hi,hi'⟩; by_cases hia : i.val < a
    · rw [glue_left ht _ hia.le]; exact fun he => hpT _ ⟨hi,hia⟩ (mem_union_left _ he)
    · rw [glue_right _ _ _ (by omega)]; exact hqT _ (by simp; omega)

/-- Starting side of a chain if the end side is `s`. -/
def turn : ℕ → Bool → Bool
  | 0,s => s
  | n+1,s => turn n (!s)

/-- Alternation handles arbitrary quotients, without assumptions about divisibility or parity. -/
theorem chain {S : Bool → Finset W} {j B : ℕ} (hsize : ∀ s, B < (S s).card)
    (hlink : ∀ u ∈ S false, ∀ v ∈ S true, Robust G j u v B) (n : ℕ) (s : Bool) {x y : W}
    (hx : x ∈ S (turn (n+1) s)) (hy : y ∈ S s) (hne : x ≠ y)
    (T : Finset W) (hT : T.card + (n+1)*(j+3) ≤ B) : Link G ((n+1)*j) x y T := by
  classical
  have link (s : Bool) (u) (hu : u ∈ S (!s)) (v) (hv : v ∈ S s) (T : Finset W) (hT : T.card ≤ B) : Link G j u v T := by
    cases s
    · exact (hlink _ hv _ hu T hT).symm
    · exact hlink _ hu _ hv T hT
  induction n generalizing s x y T with
  | zero => simpa [turn] using link s x hx y hy T (by omega)
  | succ n ih =>
    have hBudget : T.card + (n+1)*(j+3) + (j+3) ≤ B := by simpa [Nat.succ_mul,Nat.add_assoc] using hT
    have hc : (insert x (insert y T)).card < (S (!s)).card := by
      have := card_insert_le x (insert y T); have := card_insert_le y T; have := hsize (!s); omega
    obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card hc
    simp only [mem_insert,not_or] at hn
    have hc' : (insert x T).card ≤ B := by have := card_insert_le x T; omega
    obtain ⟨q,hq,hqz,hqy,ha⟩ := link s z hz y hy (insert x T) hc'
    have hqx : x ∉ verts q := by
      rintro h; obtain ⟨i,ei⟩ := mem_verts.mp h
      rcases internal_or_end q i with e|e|hi
      · exact hn.1 (hqz.symm.trans (e.symm.trans ei))
      · exact hne ((ei.symm.trans e).trans hqy)
      · exact ha _ hi (ei ▸ mem_insert_self ..)
    have hqt (i : Fin (j+1)) (hi : i.val < j) : q i ∉ T := by
      by_cases hi0 : i.val = 0
      · have he : q i = z := (congrArg q (show i=0 from Fin.ext hi0)).trans hqz; simpa [he] using hn.2.2
      exact fun h => ha _ ⟨by omega,hi⟩ (mem_insert_of_mem h)
    have hb : (T ∪ verts q).card + (n+1)*(j+3) ≤ B := by
      have := card_union_le T (verts q); have := card_verts q; omega
    have hl := ih (!s) hx hz (Ne.symm hn.1) (T ∪ verts q) hb
    simpa only [Nat.succ_mul] using link_onto hq hqz hqy hqx hqt hl
end E571.UpperProof
