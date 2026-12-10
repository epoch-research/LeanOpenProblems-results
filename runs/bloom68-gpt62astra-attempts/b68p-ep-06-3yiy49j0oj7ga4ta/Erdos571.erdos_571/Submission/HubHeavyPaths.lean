import Submission.HubReservoir

/-! Splitting a path at a specified vertex. Both pieces retain the split
vertex. In particular a heavy fiber has links avoiding any small interior
obstruction, irrespective of the pin used to find the fiber. -/
namespace Hub.Heavy
open Finset
variable {V : Type}

@[simp] theorem mem_fiber {F : Family V} {j : ℕ} {x z : V} {p : Seq V j} :
    p ∈ fiber F j x z ↔ p ∈ F j ∧ p 0 = x ∧ p (Fin.last _) = z := by
  classical exact mem_filter

@[simp] theorem mem_bad {F : Family V} {j M : ℕ} {p : Seq V j} :
    p ∈ bad F j M ↔ p ∈ F j ∧ M < (fiber F j (p 0) (p (Fin.last _))).card := by
  classical exact mem_filter

private theorem cut_injective (j k : ℕ) (hk : k ≤ j) : Function.Injective
    (fun p : Seq V j => (slice p 0 k (by omega), slice p k (j-k) (by omega))) := by
  intro p q he
  funext i
  by_cases hi : i.val ≤ k
  · let a : Fin (k+1) := ⟨i.val, by omega⟩
    have h := congrFun (congrArg Prod.fst he) a
    change p ⟨0 + i.val, _⟩ = q ⟨0 + i.val, _⟩ at h
    simpa only [Nat.zero_add, Fin.eta] using h
  · let b : Fin (j-k+1) := ⟨i.val-k, by omega⟩
    have h := congrFun (congrArg Prod.snd he) b
    change p ⟨k + (i.val-k), _⟩ = q ⟨k + (i.val-k), _⟩ at h
    simpa only [Nat.add_sub_of_le (by omega : k ≤ i.val), Fin.eta] using h

/-- A family of paths with fixed ends and fixed value at position `k` injects
into the product of the corresponding two smaller endpoint fibers. -/
theorem split_card {F : Family V} (hh : Hered F) {j k : ℕ} (hk : k ≤ j)
    (P : Finset (Seq V j)) (x y z : V)
    (hP : ∀ p ∈ P, p ∈ F j ∧ p 0 = x ∧ p ⟨k, by omega⟩ = y ∧ p (Fin.last _) = z) :
    P.card ≤ (fiber F k x y).card * (fiber F (j-k) y z).card := by
  classical
  rw [← card_product]
  apply card_le_card_of_injOn _ _ (cut_injective j k hk).injOn
  intro p hp
  obtain ⟨hm,hx,hy,hz⟩ := hP _ hp
  refine mem_product.mpr ⟨mem_fiber.mpr ⟨hh _ _ hm 0 k (by omega), ?_, ?_⟩,
    mem_fiber.mpr ⟨hh _ _ hm k (j-k) (by omega), ?_, ?_⟩⟩
  · exact hx
  · simpa only [slice, Fin.val_last, Nat.zero_add] using hy
  · simpa only [slice, Fin.val_zero, Nat.add_zero] using hy
  · simpa only [slice, Fin.last, Nat.add_sub_of_le hk] using hz

private theorem edge_fiber_card (F : Family V) (x z : V) : (fiber F 1 x z).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨_,hp₀,hp₁⟩ := mem_fiber.mp hp
  obtain ⟨_,hq₀,hq₁⟩ := mem_fiber.mp hq
  funext i
  fin_cases i
  · exact hp₀.trans hq₀.symm
  · exact hp₁.trans hq₁.symm

abbrev second {n : ℕ} (p : Seq V (n+1)) := p (0 : Fin (n+1)).succ
abbrev penult {n : ℕ} (p : Seq V (n+1)) := p (Fin.last n).castSucc

/-- Pinning the second vertex costs at most one short-fiber bound per pair. -/
theorem second_card {F : Family V} (hh : Hered F) {n L : ℕ} (hn : 0 < n)
    (hb : Bounded F (n+1) L) (P : Finset (Seq V (n+1))) (x w z : V)
    (hP : ∀ p ∈ P, p ∈ F (n+1) ∧ p 0 = x ∧ second p = w ∧ p (Fin.last _) = z) :
    P.card ≤ L := by
  have h := split_card hh (k := 1) (by omega) P x w z hP
  simpa using h.trans (Nat.mul_le_mul (edge_fiber_card F x w) (hb n hn (by omega) w z))

/-- With the penultimate vertex fixed, the last edge has no multiplicity. -/
theorem penult_card {F : Family V} (hh : Hered F) {n L : ℕ} (hn : 0 < n)
    (hb : Bounded F (n+1) L) (P : Finset (Seq V (n+1))) (x u z : V)
    (hP : ∀ p ∈ P, p ∈ F (n+1) ∧ p 0 = x ∧ penult p = u ∧ p (Fin.last _) = z) :
    P.card ≤ L := by
  have h := split_card hh (k := n) (by omega) P x u z hP
  rw [show n+1-n = 1 by omega] at h
  simpa using h.trans (Nat.mul_le_mul (hb n hn (by omega) x u) (edge_fiber_card F u z))

/-- Union bound over forbidden (position, vertex) pairs, with the two pieces
of an obstructed path both strictly shorter than `j`. -/
theorem link_of_large_fiber {F : Family V} {G : SimpleGraph V} (hv : Valid F G) (hh : Hered F)
    {j L : ℕ} (hb : Bounded F j L) {x z : V} (B : Finset V)
    (large : (j+1) * B.card * (L*L) < (fiber F j x z).card) : Link G j x z B := by
  classical
  let A := (univ : Finset (Fin (j+1))).filter fun i => 0 < i.val ∧ i.val < j
  let P (t : Fin (j+1) × V) := (fiber F j x z).filter fun p => p t.1 = t.2
  have hP (t : Fin (j+1) × V) (ht : t ∈ A ×ˢ B) : (P t).card ≤ L*L := by
    obtain ⟨h₀,hj⟩ := (mem_filter.mp (mem_product.mp ht).1).2
    apply (split_card hh hj.le (P t) x t.2 z ?_).trans
      (Nat.mul_le_mul (hb _ h₀ hj _ _) (hb _ (by omega) (by omega) _ _))
    intro p hp
    obtain ⟨hm,hy⟩ := mem_filter.mp hp
    obtain ⟨hf,hx,hz⟩ := mem_fiber.mp hm
    exact ⟨hf,hx,hy,hz⟩
  have hA : A.card ≤ j+1 := (card_filter_le ..).trans (by simp)
  have hcount := card_biUnion_le_card_mul (A ×ˢ B) P (L*L) hP
  rw [card_product] at hcount
  have hlt := (hcount.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA))).trans_lt large
  obtain ⟨p,hp,hout⟩ := not_subset.mp (fun hs => hlt.not_ge (card_le_card hs))
  obtain ⟨hf,hx,hz⟩ := mem_fiber.mp hp
  refine ⟨p,hx,hz,(hv _ p hf).2,(hv _ p hf).1,?_⟩
  intro i hi hj hiB
  apply hout
  exact mem_biUnion.mpr ⟨(i,p i),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi,hj⟩,hiB⟩,
    mem_filter.mpr ⟨hp,rfl⟩⟩

end Hub.Heavy
