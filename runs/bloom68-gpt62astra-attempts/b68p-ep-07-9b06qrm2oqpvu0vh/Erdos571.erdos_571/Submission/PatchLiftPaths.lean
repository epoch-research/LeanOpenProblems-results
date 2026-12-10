import Submission.PatchLiftSupport

namespace Apex571.PatchLift
open Finset SimpleGraph Function
open scoped Classical

variable {W : Type} {G : SimpleGraph W}

/-- A simple path with specified ends, only its interior subject to avoidance. -/
structure Clean {k : ℕ} (G : SimpleGraph W) (x y : W) (S : Finset W) (p : Chain W k) : Prop where
  path : IsPath G p
  head : p 0 = x
  last : p (Fin.last k) = y
  avoids : ∀ i : Fin (k+1), 0 < i.val → i.val < k → p i ∉ S

private theorem Clean.shrink {k : ℕ} {p : Chain W k} {x y S T} (h : Clean G x y T p)
    (hst : S ⊆ T) : Clean G x y S p :=
  ⟨h.path, h.head, h.last, fun i hi hj hs => h.avoids i hi hj (hst hs)⟩

private theorem clean_snoc {k : ℕ} {p : Chain W k} {x u y S}
    (hp : Clean G x u (insert y S) p) (he : G.Adj u y) (hxy : x ≠ y) (hu : u ∉ S) :
    Clean G x y S (Fin.snoc p y : Chain W (k+1)) := by
  classical
  have hfresh : y ∉ Set.range p := by
    rintro ⟨i, hi⟩
    by_cases h0 : i.val = 0
    · rw [show i = 0 from Fin.ext h0, hp.head] at hi
      exact hxy hi
    by_cases hlast : i.val = k
    · rw [show i = Fin.last k from Fin.ext hlast, hp.last] at hi
      exact he.ne hi
    apply hp.avoids i (by omega) (by omega)
    simp [hi]
  refine ⟨⟨Fin.snoc_injective_of_injective hp.path.1 hfresh, ?_⟩, ?_, Fin.snoc_last .., ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last =>
      change G.Adj ((Fin.snoc p y : Chain W (k+1)) (Fin.last k).castSucc)
        ((Fin.snoc p y : Chain W (k+1)) (Fin.last (k+1)))
      simpa only [Fin.snoc_castSucc, Fin.snoc_last, hp.last] using he
    | cast i =>
      change G.Adj ((Fin.snoc p y : Chain W (k+1)) i.castSucc.castSucc)
        ((Fin.snoc p y : Chain W (k+1)) i.succ.castSucc)
      simpa only [Fin.snoc_castSucc] using hp.path.2 i
  · simpa only [Fin.snoc_apply_zero] using hp.head
  · intro i hi hit
    let a : Fin (k+1) := ⟨i.val, hit⟩
    rw [show i = a.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
    by_cases hlast : a.val = k
    · rwa [show a = Fin.last k from Fin.ext hlast, hp.last]
    · exact fun hs => hp.avoids a hi (by omega) (mem_insert_of_mem hs)

/-- Side from which an n-step private prefix will end on the far (false) side. -/
def shore : ℕ → Bool
  | 0 => false
  | n+1 => !(shore n)

/-- Grow the prefix backwards from its right branch, reserving each label before the
recursive call. At depth zero the current label is far and can be joined to its anchor. -/
theorem extend_rich {far : Finset W} {M L j : ℕ} (H : Support G far M) (hML : M ≤ L)
    {x : W} (rich : ∀ w ∈ far, Rich G j L x w) (n : ℕ) (y : W) (hy : y ∈ H.side (shore n))
    (S : Finset W) (hS : S.card + n ≤ M) (hx : x ∈ S) (hxy : x ≠ y) :
    ∃ p : Chain W (j+n), Clean G x y S p := by
  classical
  induction n generalizing y S with
  | zero =>
    obtain ⟨p, hp, hh, ht, ha⟩ := rich y (H.farSide hy) S (by omega)
    exact ⟨p, hp, hh, ht, ha⟩
  | succ n ih =>
    have hd : M < ((H.side (shore n)).filter (G.Adj y)).card := by
      simpa only [shore, Bool.not_not] using H.nbr (shore (n+1)) y hy
    obtain ⟨u, huf, hus⟩ := exists_mem_notMem_of_card_lt_card (s := S) ((by omega : S.card ≤ M).trans_lt hd)
    obtain ⟨hu, he⟩ := mem_filter.mp huf
    obtain ⟨p, hp⟩ := ih u hu (insert y S) (by have := card_insert_le y S; omega)
      (mem_insert_of_mem hx) (ne_of_mem_of_not_mem hx hus)
    exact ⟨Fin.snoc p y, clean_snoc hp he.symm hxy hus⟩

abbrev internal {m : ℕ} (p : Chain W (m+1)) (i : Fin m) := p i.succ.castSucc

theorem Clean.internal_out {m : ℕ} {p : Chain W (m+1)} {x y S} (h : Clean G x y S p)
    (i : Fin m) : internal p i ∉ S := h.avoids _ (Nat.succ_pos _) (Nat.succ_lt_succ i.isLt)

/-- Choose one complete path per named edge, growing the reserved set by at most m labels
per previous edge. Shared old endpoints are allowed, but no interiors coincide. -/
theorem pack {E : Type} [Fintype E] (m : ℕ) (S : Finset W) (x y : E → W)
    (choosePath : ∀ e T, S ⊆ T → T.card ≤ S.card + Fintype.card E * m →
      ∃ p : Chain W (m+1), Clean G (x e) (y e) T p) :
    ∃ f : E → Chain W (m+1), (∀ e, Clean G (x e) (y e) S (f e)) ∧
      Injective (fun ei : E × Fin m => internal (f ei.1) ei.2) := by
  classical
  have partialPack (s : Finset E) : ∃ f : E → Chain W (m+1),
      (∀ e ∈ s, Clean G (x e) (y e) S (f e)) ∧
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ i l, internal (f a) i ≠ internal (f b) l) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun e _ => x e, by simp, by simp⟩
    | @insert e s hnew ih =>
      obtain ⟨f, hf, hfdis⟩ := ih
      let used := s.biUnion (fun d => univ.image (internal (f d)))
      let T := S ∪ used
      have hc : used.card ≤ Fintype.card E * m := calc
        _ ≤ ∑ d ∈ s, (univ.image (internal (f d))).card := card_biUnion_le
        _ ≤ ∑ _ ∈ s, m := sum_le_sum (fun d _ => by simpa using (card_image_le (s := univ) (f := internal (f d))))
        _ = s.card * m := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (card_le_univ _)
      have hsT : S ⊆ T := subset_union_left
      obtain ⟨p, hp⟩ := choosePath e T hsT ((card_union_le ..).trans (Nat.add_le_add_left hc _))
      have fresh (d) (hd : d ∈ s) (i l : Fin m) : internal p i ≠ internal (f d) l := by
        intro he
        apply hp.internal_out i
        rw [he]
        exact mem_union_right S (mem_biUnion.mpr ⟨d, hd, mem_image_of_mem _ (mem_univ _)⟩)
      let g := update f e p
      have ge : g e = p := update_self ..
      have gd (d) (hd : d ∈ s) : g d = f d := update_of_ne (ne_of_mem_of_not_mem hd hnew) ..
      refine ⟨g, ?_, ?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · rw [ge]; exact hp.shrink hsT
        · rw [gd a ha]; exact hf a ha
      · intro a ha b hb hab i l
        rcases mem_insert.mp ha with rfl | has <;> rcases mem_insert.mp hb with rfl | hbs
        · exact (hab rfl).elim
        · rw [ge, gd b hbs]; exact fresh b hbs i l
        · rw [gd a has, ge]; exact (fresh a has l i).symm
        · rw [gd a has, gd b hbs]; exact hfdis a has b hbs hab i l
  obtain ⟨f, hf, hd⟩ := partialPack univ
  refine ⟨f, fun e => hf e (mem_univ _), ?_⟩
  rintro ⟨a,i⟩ ⟨b,l⟩ he
  by_cases h : a = b
  · subst b
    have hi : i.succ.castSucc = l.succ.castSucc := (hf a (mem_univ _)).path.1 he
    have : i = l := by simpa using hi
    subst l; rfl
  · exact (hd a (mem_univ _) b (mem_univ _) h i l he).elim

end Apex571.PatchLift
