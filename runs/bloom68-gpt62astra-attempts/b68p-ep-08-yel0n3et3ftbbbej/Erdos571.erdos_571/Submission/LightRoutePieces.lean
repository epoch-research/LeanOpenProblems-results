import Submission.LightRouteSelect

/-! Multiplicities with both poles fixed. Splitting at a middle interior, not
at a branch vertex, keeps **both** pieces within the bounded lengths. -/

noncomputable section
open scoped Classical
open Function Finset
namespace Erdos571.LightRoute
open Paths
variable {V : Type} {k L : ℕ}

abbrev link (p : Fin (k+2) → V) : V × V := (p 0, p (Fin.last (k+1)))

abbrev slot (i : Fin k) : Fin (k+2) := i.castSucc.succ

abbrev inner (p : Fin (k+2) → V) (i : Fin k) : V := p (slot i)

theorem middle_eq (p : Fin (k+2) → V) :
    List.ofFn p = (link p).1 :: (List.ofFn (inner p) ++ [(link p).2]) := by
  rw [List.ofFn_succ, List.ofFn_succ_last (f := fun j : Fin (k+1) => p j.succ)]
  rfl

private theorem entry {n : ℕ} (a b : V) (p : Fin n → V) (j : Fin n) :
    (full a b p)[j.val+1]? = some (p j) := by
  unfold full
  rw [List.getElem?_cons_succ, List.getElem?_append_left (by simpa only [List.length_ofFn] using j.isLt)]
  simp

private theorem full_last {n : ℕ} (a b : V) (p : Fin n → V) : (full a b p).getLast? = some b := by
  rw [full, List.getLast?_cons_of_ne_nil (by simp)]
  simp

variable [Fintype V] {G : SimpleGraph V} {S : ℕ → Finset (List V)} {a b : V}

/-- For fixed branch pair, the ordered middle itself is a bounded light path. -/
theorem card_link (hb : bounded S L (k+2)) {P : Finset (Fin (k+2) → V)}
    (hP : ∀ p ∈ P, full a b p ∈ good G S k) (e : V × V) :
    (P.filter fun p => link p = e).card ≤ L := by
  apply (card_le_card_of_injOn List.ofFn (t := between (S (k+1)) e.1 e.2) ?_ List.ofFn_injective.injOn).trans
    (hb _ (by omega) (by omega) ..)
  intro p hp
  obtain ⟨hpP, rfl⟩ := mem_filter.mp hp
  have h := (mem_filter.mp (hP p hpP)).2 (k+1) (by omega) le_rfl 1 (by omega)
  change (List.ofFn p ++ [b]).take (k+2) ∈ S (k+1) at h
  have ht : (List.ofFn p ++ [b]).take (k+2) = List.ofFn p := by
    simpa only [List.length_ofFn] using (List.take_append_length (l₁ := List.ofFn p) (l₂ := [b]))
  refine mem_filter.mpr ⟨ht ▸ h, ?_, ?_⟩
  · rw [List.ofFn_succ]; rfl
  · rw [List.ofFn_succ_last, List.getLast?_append]; rfl

private theorem split_mem {p : List V} (hp : p ∈ good G S k) {m : ℕ}
    (hm : 2 ≤ m) (hmk : m ≤ k+1) {v : V}
    (hx : p.head? = some a) (hy : p.getLast? = some b) (hv : p[m]? = some v) :
    (p.take (m+1), p.drop m) ∈ between (S m) a v ×ˢ between (S (k+3-m)) v b := by
  obtain ⟨hpath, hs⟩ := mem_filter.mp hp
  have hl := (mem_paths.mp hpath).1
  refine mem_product.mpr ⟨mem_filter.mpr ⟨?_, ?_, ?_⟩, mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
  · simpa only [List.drop_zero] using hs m (by omega) hmk 0 (by omega)
  · simp [List.head?_take, hx]
  · simp [List.getLast?_take, hv]
  · have ht := hs (k+3-m) (by omega) (by omega) m (by omega)
    rwa [List.take_of_length_le (by simp only [List.length_drop, hl]; omega)] at ht
  · simpa only [List.head?_drop] using hv
  · simp [List.getLast?_drop, hl, show ¬ k+3+1 ≤ m by omega, hy]

/-- The global bound per interior vertex at a prescribed position. Distinct
branch pairs do not create extra multiplicity: both poles are already fixed. -/
theorem card_slot (hb : bounded S L (k+2)) {P : Finset (Fin (k+2) → V)}
    (hP : ∀ p ∈ P, full a b p ∈ good G S k) (i : Fin k) (v : V) :
    (P.filter fun p => inner p i = v).card ≤ L^2 := by
  let m := i.val+2
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hmk : m ≤ k+1 := by dsimp [m]; omega
  let cut (p : Fin (k+2) → V) := ((full a b p).take (m+1), (full a b p).drop m)
  calc
    _ ≤ (between (S m) a v ×ˢ between (S (k+3-m)) v b).card := by
      apply card_le_card_of_injOn cut
      · intro p hp
        obtain ⟨hp, hv⟩ := mem_filter.mp hp
        exact split_mem (hP p hp) hm hmk rfl (full_last a b p)
          ((entry a b p (slot i)).trans (congrArg some hv))
      · intro p _ q _ he
        have hh := congrArg (fun w : List V × List V => w.1 ++ w.2.tail) he
        have heq : full a b p = full a b q := by simpa [cut] using hh
        exact List.ofFn_injective (List.append_cancel_right (List.cons.inj heq).2)
    _ ≤ _ := by
      rw [card_product, pow_two]
      exact Nat.mul_le_mul (hb m (by omega) (by omega) a v) (hb _ (by omega) (by omega) v b)

end Erdos571.LightRoute
