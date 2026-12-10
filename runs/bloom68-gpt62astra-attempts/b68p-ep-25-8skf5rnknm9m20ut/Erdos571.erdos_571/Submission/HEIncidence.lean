import Submission.HEPaths

/-! Extracting the incidence table at a frequent second vertex, and estimating the
last-edge neighborhood of one rich pair using all of its admissible paths. -/
namespace E571.HE
open SimpleGraph Finset Function
variable {V : Type} [Fintype V]

private def second (n : ℕ) : Fin ((n+1)+1) := ⟨1, by omega⟩
private def penult (n : ℕ) : Fin ((n+1)+1) := ⟨n, by omega⟩

/-- Some second vertex lies on at least the average number of marked paths,
in the cross-multiplied density inequality. -/
private theorem frequent_second [Nonempty V] (n : ℕ) (S : Finset (Seq V (n+1)))
    (u B : ℕ) (h : Fintype.card V*u ≤ B*S.card) :
    ∃ s : V, u ≤ B*(open Classical in (S.filter fun p ↦ p (second n) = s).card) := by
  classical
  let f (p : Seq V (n+1)) := p (second n)
  let c (s : V) := (S.filter fun p ↦ f p = s).card
  obtain ⟨s, _, hs⟩ := univ.exists_max_image c univ_nonempty
  have hu : S.card ≤ c s * (univ : Finset V).card :=
    card_le_mul_card_image_of_maps_to (f := f) (fun _ _ ↦ mem_univ _) _ hs
  refine ⟨s, Nat.le_of_mul_le_mul_right ?_ (Fintype.card_pos (α := V))⟩
  calc u*Fintype.card V ≤ B*S.card := by simpa [mul_comm u] using h
       _ ≤ B*(c s * (univ : Finset V).card) := Nat.mul_le_mul_left _ hu
       _ = (B*c s)*Fintype.card V := by simp [mul_assoc]

/-- For fixed second vertex, each rich endpair accounts for at most `F` paths:
the suffix is good and determines the path once its first vertex is given. -/
private theorem second_table (G : SimpleGraph V) [DecidableRel G.Adj]
    (good : ∀ i, Finset (Seq V i)) (n F L : ℕ) (hn : 0 < n)
    (hf : ∀ x y, (fiber (good n) x y).card ≤ F) (s : V) :
    (open Classical in ((rich (admissible G good (n+1)) L).filter fun p ↦ p (second n) = s).card ≤
      F*∑ y ∈ layer G s n, ((G.neighborFinset s).filter fun x ↦
        L < (fiber (admissible G good (n+1)) x y).card).card) := by
  classical
  let A := admissible G good (n+1)
  let W := (rich A L).filter fun p ↦ p (second n) = s
  let R (x y : V) := L < (fiber A x y).card
  let X := G.neighborFinset s
  let T := layer G s n
  have hW {p : Seq V (n+1)} (hp : p ∈ W) : p ∈ A ∧ R (p 0) (p (.last (n+1))) ∧ p (second n) = s := by
    obtain ⟨hr, hs⟩ := mem_filter.mp hp
    exact ⟨(mem_rch.mp hr).1, (mem_rch.mp hr).2, hs⟩
  have hT : ∀ p ∈ W, p (.last (n+1)) ∈ T := by
    intro p hp
    obtain ⟨ha, _, hs⟩ := hW hp
    have ht := segment_layer (mem_adm.mp ha).1 1 n (by omega)
    simpa only [Nat.one_add, ← hs, T, second, Fin.last] using ht
  calc W.card = ∑ y ∈ T, (W.filter fun p ↦ p (.last (n+1)) = y).card :=
          card_eq_sum_card_fiberwise hT
       _ ≤ ∑ y ∈ T, F*(X.filter fun x ↦ R x y).card := by
         apply sum_le_sum
         intro y _
         apply card_le_mul_card_image_of_maps_to (f := fun p : Seq V (n+1) ↦ p 0)
         · intro p hp
           obtain ⟨hp, he⟩ := mem_filter.mp hp
           obtain ⟨ha, hr, hs⟩ := hW hp
           have hedge : G.Adj (p 0) (p (second n)) := (mem_adm.mp ha).1.2 (0 : Fin (n+1))
           rw [hs] at hedge
           exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).2 hedge.symm, he ▸ hr⟩
         · intro x _
           apply le_trans ?_ (hf s y)
           apply card_le_card_of_injOn (fun p : Seq V (n+1) ↦ win p 1 n (by omega))
           · intro p hp
             obtain ⟨hp, _⟩ := mem_filter.mp hp
             obtain ⟨hp, he⟩ := mem_filter.mp hp
             obtain ⟨ha, _, hs⟩ := hW hp
             exact mem_fib.mpr ⟨(mem_adm.mp ha).2 1 n (by omega) hn (by omega),
               by simpa only [win_start, second] using hs, by simpa only [win, Fin.last, Nat.one_add] using he⟩
           · intro p hp q hq heq
             exact tail_ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) heq
       _ = F*∑ y ∈ T, (X.filter fun x ↦ R x y).card := by rw [mul_sum]

/-- A dense table on `N(s)` and the `n`-step layer at `s`. -/
theorem dense_table [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (good : ∀ i, Finset (Seq V i)) (n F L d B : ℕ) (hn : 0 < n)
    (hf : ∀ x y, (fiber (good n) x y).card ≤ F)
    (h : Fintype.card V*d^(n+1) ≤ B*(rich (admissible G good (n+1)) L).card) :
    ∃ s : V, (open Classical in d^n*d ≤ (B*F)*∑ y ∈ layer G s n,
      ((G.neighborFinset s).filter fun x ↦ L < (fiber (admissible G good (n+1)) x y).card).card) := by
  classical
  obtain ⟨s, hs⟩ := frequent_second n _ _ _ h
  refine ⟨s, ?_⟩
  rw [← pow_succ]
  exact (hs.trans (Nat.mul_le_mul_left B (second_table G good n F L hn hf s))).trans_eq (mul_assoc ..).symm

/-- Penultimate vertices account for at most `F` paths each, by the good prefix. -/
theorem penultimate_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (good : ∀ i, Finset (Seq V i)) (n F : ℕ) (hn : 0 < n)
    (hf : ∀ x y, (fiber (good n) x y).card ≤ F) (x y : V) :
    (fiber (admissible G good (n+1)) x y).card ≤ F*((layer G x n).filter (G.Adj y)).card := by
  classical
  apply card_le_mul_card_image_of_maps_to (f := fun p : Seq V (n+1) ↦ p (penult n))
  · intro p hp
    obtain ⟨ha, hx, hy⟩ := mem_fib.mp hp
    have path := (mem_adm.mp ha).1
    have ht := segment_layer path 0 n (by omega)
    have hedge : G.Adj (p (penult n)) (p (.last (n+1))) := path.2 (Fin.last n)
    refine mem_filter.mpr ⟨?_, hy ▸ hedge.symm⟩
    simpa only [Nat.zero_add, Fin.mk_zero, ← hx, penult] using ht
  · intro z _
    apply le_trans ?_ (hf x z)
    apply card_le_card_of_injOn (fun p : Seq V (n+1) ↦ win p 0 n (by omega))
    · intro p hp
      obtain ⟨hp, hz⟩ := mem_filter.mp hp
      obtain ⟨ha, hx, _⟩ := mem_fib.mp hp
      exact mem_fib.mpr ⟨(mem_adm.mp ha).2 0 n (by omega) hn (by omega),
        by simpa only [win_start, Fin.mk_zero] using hx, by simpa only [win_end, Nat.zero_add, penult] using hz⟩
    · intro p hp q hq heq
      exact init_ext ((mem_fib.mp (mem_filter.mp hp).1).2.2.trans
        (mem_fib.mp (mem_filter.mp hq).1).2.2.symm) heq

end E571.HE
