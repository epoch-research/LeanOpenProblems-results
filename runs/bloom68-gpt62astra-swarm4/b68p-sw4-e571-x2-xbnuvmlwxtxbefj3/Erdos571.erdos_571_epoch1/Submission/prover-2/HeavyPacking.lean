import Submission.CorridorDefs

/-! Finite packing tools for the heavy-corridor embedding. All forbidden sets live
in the original host, even if the two sides of the minimum-degree interface overlap. -/

namespace Erdos571.Corridor
open Finset Function SimpleGraph

/-- Number of candidate right vertices before the left centers are selected. -/
def heavyLeaves (D s t : ℕ) := (2*D)^s*(t+1)

/-- Upper budget for all already exposed vertices, including the last growing stem. -/
def heavyLayoutCost (D s t k : ℕ) :=
  2 + heavyLeaves D s t + s * heavyLeaves D s t * k + s + s*t*k + k

/-- Minimum interface size sufficient both for the packing and the density losses. -/
def heavyLayoutM (D s t k : ℕ) := (2*D+2)*(heavyLayoutCost D s t k+1)

namespace HeavyPacking
variable {V : Type*}

/-- Pack one witness for each index. Only its `J` marked positions must be fresh;
for instance a path may have unmarked ends prescribed by an earlier construction. -/
theorem pack {I J W : Type*} [Fintype I] [Fintype J]
    (v : W → J → V) (P : I → W → Prop) (base : Finset V)
    (one : ∀ i (S : Finset V), S.card ≤ base.card + Fintype.card I * Fintype.card J →
      ∃ w, P i w ∧ Injective (v w) ∧ ∀ q, v w q ∉ S) :
    ∃ f : I → W, (∀ i, P i (f i)) ∧ Injective (fun z : I × J => v (f z.1) z.2) ∧
      ∀ i q, v (f i) q ∉ base := by
  classical
  have aux (T : Finset I) : ∃ f : I → W,
      (∀ i ∈ T, P i (f i) ∧ ∀ q, v (f i) q ∉ base) ∧
      ∀ i ∈ T, ∀ j ∈ T, ∀ q r, v (f i) q = v (f j) r → (i,q) = (j,r) := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨fun i => (one i ∅ (by simp)).choose, by simp, by simp⟩
    | @insert a T ha ih =>
      obtain ⟨f, hf, hfi⟩ := ih
      let used := (T ×ˢ (univ : Finset J)).image fun z => v (f z.1) z.2
      have hcard : (base ∪ used).card ≤ base.card + Fintype.card I * Fintype.card J := by
        apply (card_union_le ..).trans (Nat.add_le_add_left _ _)
        apply card_image_le.trans
        simpa using Nat.mul_le_mul_right (Fintype.card J) (card_le_univ T)
      obtain ⟨w, hw, hinj, hfree⟩ := one a _ hcard
      have hne (i) (hi : i ∈ T) (q r) : v w q ≠ v (f i) r := by
        intro h
        exact hfree q <| mem_union_right _ <| h ▸ mem_image_of_mem _
          (show (i,r) ∈ T ×ˢ (univ : Finset J) from mem_product.mpr ⟨hi,mem_univ _⟩)
      let g (i : I) := if i = a then w else f i
      have g_old (i) (hi : i ∈ T) : g i = f i := if_neg (ne_of_mem_of_not_mem hi ha)
      refine ⟨g, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · simpa [g] using And.intro hw (fun q h => hfree q (mem_union_left _ h))
        · rw [g_old i hi]; exact hf i hi
      · intro i hi j hj q r h
        rcases mem_insert.mp hi with rfl | hoi <;> rcases mem_insert.mp hj with rfl | hoj
        · simpa [g, hinj.eq_iff] using h
        · rw [g_old j hoj] at h; exact (hne j hoj q r (by simpa [g] using h)).elim
        · rw [g_old i hoi] at h; exact (hne i hoi r q (by simpa [g] using h.symm)).elim
        · rw [g_old i hoi, g_old j hoj] at h; exact hfi i hoi j hoj q r h
  obtain ⟨f, hf, hi⟩ := aux univ
  exact ⟨f, fun i => (hf i (mem_univ _)).1, fun z z' => hi _ (mem_univ _) _ (mem_univ _) _ _,
    fun i => (hf i (mem_univ _)).2⟩

/-- The side at distance `h` from the `Y` end of a stem. -/
def side (Y Z : Finset V) (h : ℕ) := if h % 2 = 0 then Y else Z

open Classical in
theorem many_prev {G : SimpleGraph V} [DecidableRel G.Adj] {Y Z : Finset V} {m : ℕ}
    (hZY : ∀ z ∈ Z, m ≤ (Y.filter (fun y => G.Adj z y)).card)
    (hYZ : ∀ y ∈ Y, m ≤ (Z.filter (fun z => G.Adj z y)).card)
    (h : ℕ) {v : V} (hv : v ∈ side Y Z (h+1)) :
    m ≤ ((side Y Z h).filter (fun u => G.Adj u v)).card := by
  classical
  by_cases h0 : h%2=0
  · have h1 : ¬(h+1)%2=0 := by omega
    simp only [side, if_neg h1] at hv
    simpa [side, h0, G.adj_comm] using hZY v hv
  · have h1 : (h+1)%2=0 := by omega
    simp only [side, if_pos h1] at hv
    simpa [side, h0] using hYZ v hv

theorem walk_snoc {G : SimpleGraph V} {h : ℕ} {p : Seq V h} {b : V} (hp : IsWalk G p)
    (hb : G.Adj (p (Fin.last h)) b) : IsWalk G (Fin.snoc p b : Seq V (h+1)) := by
  intro i
  induction i using Fin.lastCases with
  | last => simpa using hb
  | cast i => simpa only [← Fin.castSucc_succ, Fin.snoc_castSucc] using hp i

open Classical in
/-- A single stem oriented from its newly chosen `Y` end to the prescribed leaf.
The final vertex is the only one that may meet `S`. -/
theorem stem {G : SimpleGraph V} [DecidableRel G.Adj] {Y Z : Finset V} {m : ℕ}
    (hZY : ∀ z ∈ Z, m ≤ (Y.filter (fun y => G.Adj z y)).card)
    (hYZ : ∀ y ∈ Y, m ≤ (Z.filter (fun z => G.Adj z y)).card) (h : ℕ)
    (v : V) (hv : v ∈ side Y Z h) (S : Finset V) (hs : S.card+h < m) :
    ∃ p : Seq V h, p 0 ∈ Y ∧ p (Fin.last h) = v ∧ IsWalk G p ∧ Injective p ∧
      ∀ i : Fin h, p i.castSucc ∉ S := by
  classical
  induction h generalizing v S with
  | zero =>
    exact ⟨fun _ => v, by simpa [side] using hv, rfl, fun i => i.elim0,
      fun _ _ _ => Fin.ext (by omega), fun i => i.elim0⟩
  | succ h ih =>
    let C := (side Y Z h).filter (fun u => G.Adj u v)
    have hC : m ≤ C.card := many_prev hZY hYZ _ hv
    obtain ⟨u, hu⟩ := exists_mem_notMem_of_card_lt_card (s := S) (t := C) (by omega)
    obtain ⟨⟨hu', huv⟩, huS⟩ := And.intro (mem_filter.mp hu.1) hu.2
    have hS : (insert v S).card + h < m := by have := card_insert_le v S; omega
    obtain ⟨p, hpY, hplast, hpwalk, hpinj, hpS⟩ := ih u hu' (insert v S) hS
    have hn : v ∉ Set.range p := by
      rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => exact huv.ne (hplast.symm.trans hi)
      | cast i => exact hpS i (hi ▸ mem_insert_self ..)
    refine ⟨Fin.snoc p v, ?_, Fin.snoc_last .., walk_snoc hpwalk (hplast ▸ huv),
      Fin.snoc_injective_of_injective hpinj hn, ?_⟩
    · change (Fin.snoc p v : Seq V (h+1)) (0 : Fin (h+1)).castSucc ∈ Y
      simpa using hpY
    · intro i
      rw [Fin.snoc_castSucc]
      induction i using Fin.lastCases with
      | last => simpa [hplast] using huS
      | cast i => exact fun hb => hpS i (mem_insert_of_mem hb)


/-- Finite footprint of a stage of the embedding. -/
def footprint {I : Type*} [Fintype I] (f : I ↪ V) : Finset V := univ.map f
@[simp] theorem card_footprint {I : Type*} [Fintype I] (f : I ↪ V) :
    (footprint f).card = Fintype.card I := by simp [footprint]
theorem mem_footprint {I : Type*} [Fintype I] (f : I ↪ V) (i) : f i ∈ footprint f :=
  mem_map_of_mem _ (mem_univ i)

/-- Add a whole block of distinct vertices to an earlier stage. -/
def extend {I J : Type*} [Fintype I] (f : I ↪ V) (g : J ↪ V)
    (hg : ∀ z, g z ∉ footprint f) : I ⊕ J ↪ V :=
  ⟨Sum.elim f g, f.injective.sumElim g.injective fun i j h => hg j (h ▸ mem_footprint f i)⟩

/-- Place a type in a specified vertex pool, in any order. -/
theorem pool_embedding {I : Type*} [Fintype I] (pool : Finset V)
    (hc : Fintype.card I ≤ pool.card) : ∃ f : I ↪ V, ∀ i, f i ∈ pool := by
  classical
  obtain ⟨g : I ↪ ↥pool⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card I ≤ Fintype.card ↥pool by simpa using hc)
  exact ⟨g.trans (Function.Embedding.subtype _), fun i => (g i).2⟩

open Classical in
/-- A star of `N` right leaves, on the side of the correct parity, disjoint
from the first guard. The two tagged guards and all leaves are distinct. -/
theorem star {G : SimpleGraph V} [DecidableRel G.Adj] {Y Z : Finset V} {m : ℕ} (w : V) (h N : ℕ)
    (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hZY : ∀ z ∈ Z, m ≤ (Y.filter (fun y => G.Adj z y)).card)
    (hYZ : ∀ y ∈ Y, m ≤ (Z.filter (fun z => G.Adj z y)).card) (hm : N+2 ≤ m) :
    ∃ f : Bool ⊕ Fin N ↪ V, f (.inl false) = w ∧
      ∀ b, f (.inr b) ∈ side Y Z h ∧ G.Adj (f (.inl true)) (f (.inr b)) := by
  classical
  have hside : (side Y Z (h+1+1)).Nonempty := by unfold side; split <;> assumption
  obtain ⟨v, hv⟩ := hside
  let P := (side Y Z (h+1)).filter (fun u => G.Adj u v)
  have hP : m ≤ P.card := many_prev hZY hYZ _ hv
  obtain ⟨u, hu, huw⟩ := exists_mem_notMem_of_card_lt_card (s := {w}) (t := P) (by simp; omega)
  have hne : u ≠ w := by simpa using huw
  let C := (side Y Z h).filter (fun b => G.Adj b u)
  have hC : m ≤ C.card := many_prev hZY hYZ h (mem_filter.mp hu).1
  have he := card_le_card_sdiff_add_card (s := C) (t := {w})
  obtain ⟨g : Fin N ↪ V, hg⟩ := pool_embedding (I := Fin N) (C \ {w}) (by simp at he ⊢; omega)
  let f : Bool ↪ V := ⟨Bool.rec w u, by rintro (_|_) (_|_) h <;> simp_all⟩
  have hgw (b) : g b ∉ footprint f := by
    intro hb
    obtain ⟨i, _, hi⟩ := mem_map.mp hb
    rcases mem_sdiff.mp (hg b) with ⟨hbC,hbw⟩
    cases i with
    | false => exact hbw (mem_singleton.mpr hi.symm)
    | true => exact (show G.Adj (g b) u from (mem_filter.mp hbC).2).ne hi.symm
  exact ⟨extend f g hgw, rfl, fun b => ⟨(mem_filter.mp (mem_sdiff.mp (hg b)).1).1,
    (show G.Adj (g b) u from (mem_filter.mp (mem_sdiff.mp (hg b)).1).2).symm⟩⟩

open Classical in
/-- After reserving a small set, averaging still leaves a new center which
retains at least `n` leaves. The incidence relation may vary with the leaf. -/
theorem center {I : Type*} (X S : Finset V) (T : Finset I) (r : I → V → Prop)
    {D n : ℕ} (hD : 0 < D) (hn : 0 < n) (hx : 0 < X.card)
    (hs : 2*D*S.card ≤ X.card) (ht : 2*D*n ≤ T.card)
    (hd : ∀ u ∈ T, X.card ≤ D*(X.filter (r u)).card) :
    ∃ x ∈ X \ S, n ≤ (T.filter (fun u => r u x)).card := by
  classical
  let C := X \ S
  have hd' (u) (hu : u ∈ T) : X.card ≤ (2*D)*(C.filter (r u)).card := by
    have he : (X.filter (r u)) \ S = C.filter (r u) := by ext; simp [C]; tauto
    have hc := card_le_card_sdiff_add_card (s := X.filter (r u)) (t := S)
    rw [he] at hc
    have hc' := (hd u hu).trans (Nat.mul_le_mul_left D hc)
    nlinarith only [hc', hs]
  by_contra! hnot
  have hsum : T.card*X.card ≤ (2*D)* ∑ u ∈ T, (C.filter (r u)).card := calc
    _ = ∑ _u ∈ T, X.card := by simp
    _ ≤ ∑ u ∈ T, (2*D)*(C.filter (r u)).card := sum_le_sum hd'
    _ = _ := (mul_sum ..).symm
  have hswitch : (∑ u ∈ T, (C.filter (r u)).card) = ∑ x ∈ C, (T.filter (fun u => r u x)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
  rw [hswitch] at hsum
  have hupper : (∑ x ∈ C, (T.filter (fun u => r u x)).card) ≤ X.card*(n-1) := calc
    _ ≤ ∑ _x ∈ C, (n-1) := sum_le_sum fun x hx => by have h := hnot x hx; omega
    _ = C.card*(n-1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
  have hf : T.card ≤ 2*D*(n-1) := by
    apply Nat.le_of_mul_le_mul_right (c := X.card) _ hx
    exact (hsum.trans (Nat.mul_le_mul_left _ hupper)).trans_eq (by ac_rfl)
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left (show n-1 < n by omega)
    (show 0 < 2*D by omega))) (ht.trans hf)

open Classical in
/-- Simultaneously choose distinct left centers and enough surviving leaves,
where the rich endpoint at a leaf may be different for every left index. -/
theorem centers {I : Type*} (X : Finset V) {D n : ℕ} (hD : 0 < D) (hn : 0 < n)
    (s : ℕ) (r : Fin s → I → V → Prop) (S : Finset V) (T : Finset I)
    (hs : 2*D*(S.card+s+1) ≤ X.card) (ht : (2*D)^s*n ≤ T.card)
    (hd : ∀ i, ∀ u ∈ T, X.card ≤ D*(X.filter (r i u)).card) :
    ∃ f : Fin s ↪ V, (∀ i, f i ∈ X \ S) ∧ ∃ T' ⊆ T, n ≤ T'.card ∧
      ∀ i, ∀ u ∈ T', r i u (f i) := by
  classical
  induction s generalizing S T with
  | zero =>
    exact ⟨⟨Fin.elim0, fun i => i.elim0⟩, fun i => i.elim0, T, Subset.rfl,
      by simpa using ht, fun i => i.elim0⟩
  | succ s ih =>
    let q := (2*D)^s*n
    have hq : 0 < q := Nat.mul_pos (pow_pos (by omega) _) hn
    have hX : 0 < X.card := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hs
    have hS := (Nat.mul_le_mul_left (2*D) (show S.card ≤ S.card+(s+1)+1 by omega)).trans hs
    have hT : (2*D)*q ≤ T.card := by simpa [q, pow_succ', mul_assoc] using ht
    obtain ⟨x, hx, hsurv⟩ := center X S T (r (Fin.last s)) hD hq hX hS hT (hd _)
    let U := T.filter (fun u => r (Fin.last s) u x)
    have hSS : 2*D*((insert x S).card+s+1) ≤ X.card := by
      apply (Nat.mul_le_mul_left _ _).trans hs
      have := card_insert_le x S; omega
    obtain ⟨g, hg, T', hT', hsize, hr⟩ := ih (fun i => r i.castSucc) (insert x S) U hSS hsurv
      (fun i u hu => hd _ u (mem_filter.mp hu).1)
    have hnx : x ∉ Set.range g := by
      rintro ⟨i,hi⟩
      exact (mem_sdiff.mp (hg i)).2 (hi ▸ mem_insert_self ..)
    refine ⟨⟨Fin.snoc (g : Fin s → V) x, Fin.snoc_injective_of_injective g.injective hnx⟩,
      ?_, T', hT'.trans (filter_subset ..), hsize, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using hx
      | cast i => simpa using mem_sdiff.mpr ⟨(mem_sdiff.mp (hg i)).1,
          fun h => (mem_sdiff.mp (hg i)).2 (mem_insert_of_mem h)⟩
    · intro i u hu
      induction i using Fin.lastCases with
      | last => simpa using (mem_filter.mp (hT' hu)).2
      | cast i => simpa using hr i u hu

end HeavyPacking
end Erdos571.Corridor
