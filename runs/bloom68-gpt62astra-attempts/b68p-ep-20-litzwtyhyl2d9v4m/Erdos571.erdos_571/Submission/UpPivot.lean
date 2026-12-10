import Submission.UpHeavySpec
import Submission.UpRoute

/-! Two-edge endpoint pivots in a pruned, flat proper-factor system. -/
namespace E571.Up
noncomputable section
open Finset Function SimpleGraph
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {l j : ℕ}

def reverse (p : Word V l) : Word V l := p ∘ Fin.rev
@[simp] theorem val_reverse (p : Word V l) (i : ℕ) (hi : i ≤ l) : val (reverse p) i = val p (l-i) := by
  dsimp only [reverse,val,comp_apply]; congr 1; apply Fin.ext; simp [Fin.val_rev,min_eq_left hi]

theorem Route.symm {x y : V} {Z : Finset V} (hr : Route G l x y Z) : Route G l y x Z := by
  obtain ⟨p,hw,hp,he,hz⟩ := hr
  refine ⟨reverse p,?_,hp.comp Fin.rev_injective,?_,?_⟩
  · intro i hi; simp only [val_reverse _ _ (show i ≤ l by omega), val_reverse _ _ (show i+1 ≤ l by omega)]
    have hh := (hw (l-(i+1)) (by omega)).symm; rwa [show l-(i+1)+1=l-i by omega] at hh
  · simpa [ends] using congrArg Prod.swap he
  · intro i hi hi'; rw [val_reverse _ _ (by omega)]; exact hz _ (by omega) (by omega)

theorem Route.snoc [Fintype V] {x y z : V} {Z : Finset V} (hr : Route G l x y (insert z Z))
    (had : G.Adj y z) (hn : z ≠ x) (hy : y ∉ Z) : Route G (l+1) x z Z := by
  obtain ⟨p,hw,hp,he,hz⟩ := hr
  have hx : val p 0 = x := congrArg Prod.fst he
  have hy' : val p l = y := congrArg Prod.snd he
  have hno : z ∉ univ.image p := by
    rintro hh; obtain ⟨i,_,hi⟩ := mem_image.mp hh
    have h0 : i.val ≠ 0 := by intro hh; exact hn (hi.symm.trans (by simpa [← hh] using hx))
    have hL : i.val ≠ l := by
      intro hh
      have hval : val p i = y := (congrArg (val p) hh).trans hy'
      rw [val_idx,hi] at hval; exact had.ne hval.symm
    exact hz i (by omega) (by omega) (by rw [val_idx,hi]; exact mem_insert_self ..)
  have hw' := (mem_paths.mp (push_path (mem_paths.mpr ⟨hw,hp⟩) (by rwa [hy']) hno))
  refine ⟨push p z,hw'.1,hw'.2,by simp [ends,hx],?_⟩
  intro i hi hi'; rw [val_push_of_le _ _ (by omega)]
  by_cases hL : i = l
  · simpa [hL,hy'] using hy
  · exact fun hh => hz _ hi (by omega) (mem_insert_of_mem hh)

theorem Route.cons [Fintype V] {x y z : V} {Z : Finset V} (hr : Route G l x y (insert z Z))
    (had : G.Adj z x) (hn : z ≠ y) (hx : x ∉ Z) : Route G (l+1) z y Z := (hr.symm.snoc had.symm hn hx).symm

/-- With fixed ends, a bad internal label blocks at most `A²` members per position. -/
theorem avoid_core {t : Finset (Word V j)} {x y : V} {A R D : ℕ} (hf : Flat t (j-1) A)
    (hc : D < (fib t ends (x,y)).card) (hD : R*(j+1)*(A*A) ≤ D) (Z : Finset V) (hZ : Z.card ≤ R) :
    ∃ p ∈ t, ends p = (x,y) ∧ ∀ i, 0 < i → i < j → val p i ∉ Z := by
  let u := fib t ends (x,y)
  have hu : u ⊆ t := fun _ hp => (mem_fib.mp hp).1
  let F (z : V × ℕ) := if 0 < z.2 ∧ z.2 < j then fib u (fun p => val p z.2) z.1 else ∅
  by_contra! h
  have hh : u.card ≤ (Z ×ˢ range (j+1)).card * (A*A) := by
    apply cover_le (F := F)
    · intro p hp; obtain ⟨i,hi,hi',hz⟩ := h p (hu hp) (mem_fib.mp hp).2
      exact ⟨(val p i,i),mem_product.mpr ⟨hz,mem_range.mpr (by omega)⟩,by simp [F,hi,hi',hp]⟩
    · rintro ⟨w,i⟩ _; dsimp [F]; split_ifs with hi
      · exact pinned_cut (hf.mono hu) (fun p hp => (mem_fib.mp hp).2) (by omega) (by omega) (by omega) _
      · simp
  rw [card_product,card_range] at hh
  exact hc.not_ge (hh.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hZ)).trans hD))

theorem first_tail_unique {p q : Word V j} (h0 : val p 0 = val q 0) (hh : seg 1 (j-1) p = seg 1 (j-1) q) : p = q := by
  apply word_ext; intro i hi; by_cases hz : i = 0
  · simpa [hz] using h0
  · simpa [show i-1 ≤ j-1 by omega,show 1+(i-1)=i by omega] using congrArg (fun p => val p (i-1)) hh

/-- An active pair supports every prescribed length `j + 2h` up to the room budget. -/
theorem pivot [Fintype V] {t : Finset (Word V j)} (hj : 2 ≤ j) {A R D : ℕ}
    (hw : ∀ p ∈ t, Arc G p) (hi : ∀ p ∈ t, Injective p) (hf : Flat t (j-1) A)
    (hc : ∀ p ∈ t, D < (fib t ends (ends p)).card ∧ D < (fib t (seg 1 (j-1)) (seg 1 (j-1) p)).card)
    (hD : R*(j+1)*(A*A) ≤ D) (hD' : R+1 ≤ D) (h : ℕ) {x y : V} (ha : (x,y) ∈ t.image ends)
    (Z : Finset V) (hZ : Z.card+2*h ≤ R) : Route G (j+2*h) x y Z := by
  induction h generalizing x y Z with
  | zero =>
    obtain ⟨p,hp,hxy⟩ := mem_image.mp ha
    obtain ⟨q,hq,he,hno⟩ := avoid_core hf (hxy ▸ (hc p hp).1) hD Z (by omega)
    exact ⟨q,hw _ hq,hi _ hq,he,hno⟩
  | succ h ih =>
    obtain ⟨p₀,hp₀,hxy⟩ := mem_image.mp ha
    obtain ⟨p,hp,he,hno⟩ := avoid_core hf (hxy ▸ (hc p₀ hp₀).1) hD Z (by omega)
    let u := val p 1
    have hx : val p 0 = x := congrArg Prod.fst he
    have hy : val p j = y := congrArg Prod.snd he
    have hux : G.Adj x u := hx ▸ hw p hp 0 (by omega)
    have hun : u ∉ Z := hno _ (by omega) (by omega)
    let f := seg 1 (j-1) (l := j) (V := V)
    let b := fib t f (f p)
    have hq : ∃ q ∈ b, val q 0 ∉ insert x Z := by
      by_contra! hh
      have hsize := card_le_card_of_injOn (fun q => val q 0) (s := b) (t := insert x Z) hh
        (fun q hq q' hq' eq => first_tail_unique eq ((mem_fib.mp hq).2.trans (mem_fib.mp hq').2.symm))
      have hb : D < b.card := (hc p hp).2; have := card_insert_le x Z; omega
    obtain ⟨q,hq,xno⟩ := hq
    obtain ⟨hqt,hqs⟩ := mem_fib.mp hq
    have hq1 : val q 1 = u := by simpa [f,u] using congrArg (fun r => val r 0) hqs
    have hqj : val q j = y := by simpa [f,show 1+(j-1)=j by omega,hy] using congrArg (fun r => val r (j-1)) hqs
    let x' := val q 0
    have hx'u : G.Adj x' u := hq1 ▸ hw _ hqt 0 (by omega)
    have hne (i : ℕ) (hi' : i < j) : val p i ≠ y := fun hh => by
      have := idx_eq_of_val_eq (hi _ hp) (i := i) (j := j) hi'.le le_rfl (hh.trans hy.symm); omega
    have hr := ih (x := x') (y := y) (mem_image.mpr ⟨q,hqt,Prod.ext rfl hqj⟩)
      (insert u (insert x Z)) (by have := card_insert_le u (insert x Z); have := card_insert_le x Z; omega)
    have h1 := hr.cons hx'u.symm (hne 1 (by omega)) xno
    have h2 := h1.cons hux (hx ▸ hne 0 (by omega)) hun
    simpa [show j+2*(h+1)=j+2*h+1+1 by omega] using h2

end
end E571.Up
