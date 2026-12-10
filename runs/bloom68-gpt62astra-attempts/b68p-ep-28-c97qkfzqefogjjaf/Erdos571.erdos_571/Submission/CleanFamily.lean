import Submission.CleanCount

namespace E571.Cleaning
open Finset SimpleGraph
open scoped Classical
noncomputable section

abbrev Family (W : Type) := (l : ℕ) → Finset (Vec W l)

/-- A family at *all* lengths, closed under passing to a segment. -/
structure Closed {W : Type} (G : SimpleGraph W) (P : Family W) : Prop where
  path : ∀ {l} {p : Vec W l}, p ∈ P l → IsPath G p
  sub : ∀ {l} {p : Vec W l}, p ∈ P l → ∀ a r (h : a+r ≤ l), seg p a r h ∈ P r

def Bounded {W : Type} (P : Family W) (u F : ℕ) : Prop :=
  ∀ l ≤ u, ∀ x y, (ends (P l) x y).card ≤ F

variable {W : Type} {G : SimpleGraph W} {P : Family W}

theorem all_closed [Fintype W] : Closed G (paths G) :=
  ⟨fun hp => (mem_paths G).mp hp, fun hp a r h => (mem_paths G).mpr (path_seg ((mem_paths G).mp hp) a r h)⟩

theorem bounded_one (P : Family W) : Bounded P 1 1 := by
  intro l hl x y
  apply card_le_one.mpr
  intro p hp q hq; rw [mem_ends] at hp hq
  funext i
  by_cases hi : i = 0
  · subst i; exact hp.2.1.trans hq.2.1.symm
  · have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have e : i = Fin.last l := Fin.ext (show i.val = l by have := i.is_le; omega)
    subst i; exact hp.2.2.trans hq.2.2.symm

theorem Closed.prefix_ends (hP : Closed G P) {l} {p : Vec W l} (hp : p ∈ P l) (i : Fin (l+1)) :
    seg p 0 i.val (by have := i.is_le; omega) ∈ ends (P i.val) (p 0) (p i) := by
  refine mem_ends.mpr ⟨hP.sub hp _ _ _,by simp,?_⟩
  simp

theorem Closed.suffix_ends (hP : Closed G P) {l} {p : Vec W l} (hp : p ∈ P l) (i : Fin (l+1)) :
    seg p i.val (l-i.val) (by have := i.is_le; omega) ∈ ends (P (l-i.val)) (p i) (p (Fin.last l)) := by
  refine mem_ends.mpr ⟨hP.sub hp _ _ _,rfl,?_⟩
  simp only [seg_last]; apply congrArg p; apply Fin.ext; change i.val + (l-i.val) = l
  have := i.is_le; omega

/-- A pinned internal vertex splits the fiber into two bounded fibers. -/
theorem pinned_card {l u F : ℕ} (hP : Closed G P) (hb : Bounded P u F) (s : Finset (Vec W l))
    (x y z : W) (i : Fin (l+1)) (hi : i.val ≤ u) (hj : l-i.val ≤ u)
    (hs : ∀ p ∈ s, p ∈ P l ∧ p 0 = x ∧ p (Fin.last l) = y ∧ p i = z) :
    s.card ≤ F*F := by
  apply (card_split i.val i.is_le (ends (P i.val) x z) (ends (P (l-i.val)) z y) ?_ ?_).trans
    (Nat.mul_le_mul (hb _ hi ..) (hb _ hj ..))
  · intro p hp
    obtain ⟨hm,hx,_,hz⟩ := hs p hp
    simpa only [hx,hz] using hP.prefix_ends hm i
  · intro p hp
    obtain ⟨hm,_,hy,hz⟩ := hs p hp
    simpa only [hy,hz] using hP.suffix_ends hm i

/-- The current family consists of admissibles; a whole fiber is heavy or none of it is. -/
def heavy (P : Family W) (l T : ℕ) : Finset (Vec W l) :=
  (P l).filter fun p => T < (ends (P l) (p 0) (p (Fin.last l))).card

@[simp] theorem mem_heavy {l T : ℕ} {p : Vec W l} : p ∈ heavy P l T ↔
    p ∈ P l ∧ T < (ends (P l) (p 0) (p (Fin.last l))).card := mem_filter

def avoid (P : Family W) {r : ℕ} (s : Finset (Vec W r)) : Family W :=
  fun l => (P l).filter fun p => ∀ a (ha : a+r ≤ l), seg p a r ha ∉ s

@[simp] theorem mem_avoid {r l : ℕ} {s : Finset (Vec W r)} {p : Vec W l} :
    p ∈ avoid P s l ↔ p ∈ P l ∧ ∀ a (ha : a+r ≤ l), seg p a r ha ∉ s := mem_filter

theorem Closed.avoid {r : ℕ} (hP : Closed G P) (s : Finset (Vec W r)) : Closed G (avoid P s) where
  path hp := hP.path (mem_avoid.mp hp).1
  sub := by
    intro l p hp a m ham; obtain ⟨hp,hn⟩ := mem_avoid.mp hp
    refine mem_avoid.mpr ⟨hP.sub hp a m ham,?_⟩
    intro b hb; rw [seg_seg]; exact hn _ _

theorem bounded_avoid_heavy {u F T : ℕ} (hb : Bounded P u F) :
    Bounded (avoid P (heavy P (u+1) T)) (u+1) (max F T) := by
  intro l hl x y
  have hsub : ends (avoid P (heavy P (u+1) T) l) x y ⊆ ends (P l) x y := fun p hp => by
    obtain ⟨hp,hx,hy⟩ := mem_ends.mp hp
    exact mem_ends.mpr ⟨(mem_avoid.mp hp).1,hx,hy⟩
  by_cases h : l ≤ u
  · exact (card_le_card hsub).trans ((hb l h x y).trans (le_max_left ..))
  · obtain rfl : l = u+1 := by omega
    by_cases hn : (ends (avoid P (heavy P (u+1) T) (u+1)) x y).Nonempty
    · obtain ⟨p,hp,hx,hy⟩ := hn.imp fun _ h => mem_ends.mp h
      obtain ⟨hm,ha⟩ := mem_avoid.mp hp
      have hgood := ha 0 (by omega)
      simp only [seg_full,mem_heavy,hm,true_and,not_lt,hx,hy] at hgood
      exact (card_le_card hsub).trans (hgood.trans (le_max_right ..))
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]; omega

/-- At one position, there are at most `D^(L-r)` extensions per forbidden
segment. Sum this over its possible starting positions. -/
theorem avoid_loss [Fintype W] [DecidableRel G.Adj] (hP : Closed G P) {D : ℕ}
    (hd : 0 < D) (hD : ∀ w, G.degree w ≤ D) {r L : ℕ} (hr : r ≤ L) (s : Finset (Vec W r)) :
    (P L \ avoid P s L).card ≤ (L+1) * (D^(L-r) * s.card) := by
  let block (i : Fin (L-r+1)) := (P L).filter fun p => seg p i.val r (by have := i.isLt; omega) ∈ s
  have hc (i : Fin (L-r+1)) : (block i).card ≤ D^(L-r) * s.card := by
    apply card_le_mul_card_image_of_maps_to (f := fun p => seg p i.val r (by have := i.isLt; omega))
      (fun p hp => (mem_filter.mp hp).2)
    intro q _
    apply card_extensions G hd hD _ (fun p hp => hP.path (mem_filter.mp (mem_filter.mp hp).1).1) i.val r
      (by have := i.isLt; omega) q (fun p hp => (mem_filter.mp hp).2)
  have hm : ∀ p ∈ P L \ avoid P s L, ∃ i, p ∈ block i := by
    intro p hp; obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    by_contra! he
    apply hn; refine mem_avoid.mpr ⟨hp,?_⟩
    intro a ha hhit
    exact he ⟨a,by omega⟩ (mem_filter.mpr ⟨hp,hhit⟩)
  exact (card_cover _ block _ hm hc).trans (Nat.mul_le_mul_right _ (by simp))

end
end E571.Cleaning
