import Submission.Basic

/-! Pósa rotations on an indexed path. Position zero is the *moving* end. -/

namespace EG
namespace RotationAux

/-- `b` is the number of edges; positions `0` through `b` are used. -/
private def Chain (R : ℕ → ℕ → Prop) (b : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i < b, R (f i) (f (i+1))

private structure Good (E : ES) (S : VS) (b : ℕ) (f : ℕ → ℕ) : Prop where
  mem : ∀ i ≤ b, f i ∈ S
  inj : ∀ i ≤ b, ∀ j ≤ b, f i = f j → i = j
  edges : Chain (fun x y => ed x y ∈ E) b f

variable {E : ES} {S : VS} {b : ℕ} {v q : ℕ → ℕ}

private theorem Good.bound (hv : Good E S b v) : b + 1 ≤ S.card := by
  let I := Finset.range (b+1)
  have hI {i : ℕ} (hi : i ∈ I) : i ≤ b := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hinj : Set.InjOn v I := fun _ hi _ hj h => hv.inj _ (hI hi) _ (hI hj) h
  have hsub : I.image v ⊆ S := Finset.image_subset_iff.mpr fun i hi => hv.mem i (hI hi)
  simpa only [Finset.card_image_of_injOn hinj, I, Finset.card_range] using Finset.card_le_card hsub

private def Maximal (E : ES) (S : VS) (b : ℕ) : Prop :=
  ∀ m f, Good E S m f → m ≤ b

private theorem longest (E : ES) (hS : S.Nonempty) : ∃ b v, Good E S b v ∧ Maximal E S b := by
  classical
  let Q := fun m => ∃ f, Good E S m f
  obtain ⟨x, hx⟩ := hS
  have h0 : Q 0 := ⟨fun _ => x, fun _ _ => hx, by intros; omega, by intro i hi; omega⟩
  obtain ⟨v, hv⟩ := Nat.findGreatest_spec (P := Q) (Nat.zero_le S.card) h0
  refine ⟨_, v, hv, fun m f hf => Nat.le_findGreatest (P := Q) ?_ ⟨f, hf⟩⟩
  exact (Nat.le_succ m).trans hf.bound

/-- A neighbor not on a longest path would extend it at position zero. -/
private theorem Good.neighbor_index (hv : Good E S b v) (hmax : Maximal E S b) {x : ℕ}
    (hx : x ∈ nb E S (v 0)) : ∃ i ≤ b, v i = x := by
  obtain ⟨hxS, hxE⟩ := Finset.mem_filter.mp hx
  by_contra! hmiss
  let f : ℕ → ℕ | 0 => x | i+1 => v i
  have hf : Good E S (b+1) f := by
    constructor
    · intro i hi
      cases i with
      | zero => exact hxS
      | succ i => exact hv.mem i (by omega)
    · intro i hi j hj hij
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j => exact (hmiss j (by omega) hij.symm).elim
      | succ i =>
        cases j with
        | zero => exact (hmiss i (by omega) hij).elim
        | succ j => exact congrArg Nat.succ (hv.inj i (by omega) j (by omega) hij)
    · intro i hi
      cases i with
      | zero => simpa only [f, ed_comm x] using hxE
      | succ i => exact hv.edges i (by omega)
  have := hmax _ _ hf
  omega

/-- Reversing the part strictly before the pivot. The rest of the indices are fixed. -/
private def turn (k i : ℕ) : ℕ := if i < k then k - 1 - i else i

private theorem turn_turn (k i : ℕ) : turn k (turn k i) = i := by
  unfold turn
  split_ifs <;> omega

private theorem turn_inj (k : ℕ) : Function.Injective (turn k) :=
  (show Function.LeftInverse (turn k) (turn k) from turn_turn k).injective

private theorem turn_bound {k i : ℕ} (hk : k ≤ b) (hi : i ≤ b) : turn k i ≤ b := by
  unfold turn
  split <;> omega

private theorem turn_zero (k : ℕ) : turn k 0 = k-1 := by
  unfold turn
  split <;> omega

/-- Internal edges in the reversed part change direction. The one new edge is the
    edge from the old end to the pivot. This works for any symmetric edge predicate. -/
private theorem chain_turn {R : ℕ → ℕ → Prop} {f : ℕ → ℕ} {k : ℕ}
    (hsym : ∀ {x y}, R x y → R y x) (hc : Chain R b f) (hk : k ≤ b)
    (hp : R (f 0) (f k)) : Chain R b (f ∘ turn k) := by
  intro i hi
  change R (f (turn k i)) (f (turn k (i+1)))
  by_cases hleft : i+1 < k
  · have ha : turn k i = turn k (i+1) + 1 := by simp only [turn]; split_ifs <;> omega
    have hb : turn k (i+1) < b := by simp [turn, hleft]; omega
    rw [ha]
    exact hsym (hc _ hb)
  by_cases heq : i+1 = k
  · have ha : turn k i = 0 := by simp only [turn]; split_ifs <;> omega
    rw [ha, heq]
    simpa only [turn, lt_irrefl, if_false] using hp
  have ha : ¬ i < k := by omega
  have hb : ¬ i+1 < k := hleft
  simpa only [turn, if_neg ha, if_neg hb] using hc i hi

/-- Paths reachable by finitely many rotations, recorded as reindexings of `v`. -/
private inductive Reach (E : ES) (b : ℕ) (v : ℕ → ℕ) : (ℕ → ℕ) → Prop
  | root : Reach E b v id
  | rotate {q : ℕ → ℕ} {k : ℕ} (prev : Reach E b v q) (hk₀ : 0 < k) (hk : k ≤ b)
      (edge : ed (v (q 0)) (v (q k)) ∈ E) : Reach E b v (q ∘ turn k)

private theorem Reach.bound (hr : Reach E b v q) : ∀ i ≤ b, q i ≤ b := by
  induction hr with
  | root => exact fun _ h => h
  | rotate _ _ hk _ ih => exact fun _ hi => ih _ (turn_bound hk hi)

private theorem Reach.injective (hr : Reach E b v q) : Function.Injective q := by
  induction hr with
  | root => exact Function.injective_id
  | rotate _ _ _ _ ih => exact ih.comp (turn_inj _)

private theorem Reach.onto (hr : Reach E b v q) : ∀ j ≤ b, ∃ i ≤ b, q i = j := by
  induction hr with
  | root => exact fun j hj => ⟨j, hj, rfl⟩
  | @rotate p k _ _ hk _ ih =>
    intro j hj
    obtain ⟨i, hi, rfl⟩ := ih j hj
    exact ⟨turn k i, turn_bound hk hi, by simp only [Function.comp_apply, turn_turn]⟩

private theorem Reach.good (hr : Reach E b v q) (hv : Good E S b v) : Good E S b (v ∘ q) := by
  constructor
  · exact fun i hi => hv.mem _ (hr.bound i hi)
  · exact fun i hi j hj eq => hr.injective (hv.inj _ (hr.bound i hi) _ (hr.bound j hj) eq)
  · induction hr with
    | root => exact hv.edges
    | @rotate p k _ _ hk edge ih =>
      exact chain_turn (R := fun x y => ed x y ∈ E) (f := v ∘ p)
        (fun {x y} h => by rwa [ed_comm]) ih hk edge

private noncomputable def ends (E : ES) (b : ℕ) (v : ℕ → ℕ) : VS := by
  classical
  exact (Finset.range (b+1)).filter fun j => ∃ q, Reach E b v q ∧ q 0 = j

private theorem mem_ends {j : ℕ} : j ∈ ends E b v ↔ j ≤ b ∧ ∃ q, Reach E b v q ∧ q 0 = j := by
  classical
  simp [ends]

private theorem Reach.end_mem (hr : Reach E b v q) : q 0 ∈ ends E b v :=
  mem_ends.mpr ⟨hr.bound _ (Nat.zero_le _), q, hr, rfl⟩

/-- The endpoints together with their predecessors and successors on the original path.
    An unused out-of-range successor does not hurt the cardinality bound. -/
private def thick (F : VS) : VS := F ∪ F.image (fun i => i-1) ∪ F.image (fun i => i+1)

private theorem sub_thick (F : VS) : F ⊆ thick F := fun _ hi =>
  Finset.mem_union_left _ (Finset.mem_union_left _ hi)

private theorem card_thick (F : VS) : (thick F).card ≤ 3 * F.card := by
  unfold thick
  have h₁ := Finset.card_union_le F (F.image (fun i => i-1))
  have h₂ := Finset.card_union_le (F ∪ F.image (fun i => i-1)) (F.image (fun i => i+1))
  have h₃ := Finset.card_image_le (s := F) (f := fun i => i-1)
  have h₄ := Finset.card_image_le (s := F) (f := fun i => i+1)
  omega

/-- Edge invariant: either consecutive in the original indexing, or fully in `thick F`. -/
private def Covered (F : VS) (i j : ℕ) : Prop :=
  (i+1 = j ∨ j+1 = i) ∨ (i ∈ thick F ∧ j ∈ thick F)

private theorem covered_symm {F : VS} {i j : ℕ} : Covered F i j → Covered F j i
  | .inl h => .inl h.symm
  | .inr h => .inr h.symm

private theorem covered_neighbor {F : VS} {i j : ℕ} (hi : i ∈ F) (h : Covered F i j) :
    j ∈ thick F := by
  rcases h with (h | h) | h
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, h⟩)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, by omega⟩))
  · exact h.2

/-- The position just before the pivot becomes a reachable endpoint. If the old edges
    satisfy the invariant, this puts the pivot itself in the thickened set. -/
private theorem pivot_thick {k : ℕ} (hr : Reach E b v q) (hk₀ : 0 < k) (hk : k ≤ b)
    (he : ed (v (q 0)) (v (q k)) ∈ E) (hc : Chain (Covered (ends E b v)) b q) :
    q k ∈ thick (ends E b v) := by
  have hz := (hr.rotate hk₀ hk he).end_mem
  simp only [Function.comp_apply, turn_zero] at hz
  have hlink := hc (k-1) (by omega)
  rw [show k - 1 + 1 = k by omega] at hlink
  exact covered_neighbor hz hlink

private theorem Reach.covered (hr : Reach E b v q) : Chain (Covered (ends E b v)) b q := by
  induction hr with
  | root => exact fun _ _ => Or.inl (Or.inl rfl)
  | rotate prev hk₀ hk he ih =>
    exact chain_turn covered_symm ih hk
      (Or.inr ⟨sub_thick _ prev.end_mem, pivot_thick prev hk₀ hk he ih⟩)

private theorem neighbor_thick (h : On E S) (hv : Good E S b v) (hmax : Maximal E S b)
    (hr : Reach E b v q) {x : ℕ} (hx : x ∈ nb E S (v (q 0))) : x ∈ (thick (ends E b v)).image v := by
  obtain ⟨k, hk, hxk⟩ := (hr.good hv).neighbor_index hmax hx
  change v (q k) = x at hxk
  have he := (Finset.mem_filter.mp hx).2
  change ed (v (q 0)) x ∈ E at he
  rw [← hxk] at he
  have hk₀ : 0 < k := by
    by_contra! hn
    obtain rfl : k = 0 := by omega
    exact (h.ed he).1 rfl
  exact Finset.mem_image.mpr ⟨q k, pivot_thick hr hk₀ hk he hr.covered, hxk⟩

/-- A pivot position that can be used on *some* reachable path. -/
private def Pivot (E : ES) (b : ℕ) (v : ℕ → ℕ) (k : ℕ) : Prop :=
  ∃ q, Reach E b v q ∧ ed (v (q 0)) (v (q k)) ∈ E

private theorem deep_pivot (h : On E S) (hv : Good E S b v) (hmax : Maximal E S b)
    (hm : 2 ≤ (nb E S (v 0)).card) : ∃ k ≤ b, 2 ≤ k ∧ Pivot E b v k := by
  obtain ⟨x, hx, hne⟩ := Finset.exists_mem_ne hm (v 1)
  obtain ⟨k, hk, hxk⟩ := hv.neighbor_index hmax hx
  have he : ed (v 0) (v k) ∈ E := by rw [hxk]; exact (Finset.mem_filter.mp hx).2
  have h0 : k ≠ 0 := by rintro rfl; exact (h.ed he).1 rfl
  have h1 : k ≠ 1 := by rintro rfl; exact hne hxk.symm
  exact ⟨k, hk, by omega, id, Reach.root, he⟩

/-- No rotation moves any position at or beyond an upper bound on all pivots. -/
private theorem Reach.fixed {m : ℕ} (hr : Reach E b v q)
    (hcut : ∀ k ≤ b, Pivot E b v k → k ≤ m) : ∀ i, m ≤ i → q i = i := by
  induction hr with
  | root => exact fun _ _ => rfl
  | @rotate p k prev _ hk he ih =>
    have hkm := hcut k hk ⟨p, prev, he⟩
    intro i hi
    have hki : ¬ i < k := by omega
    simpa only [Function.comp_apply, turn, if_neg hki] using ih i hi

private theorem pe_subset_of_adj {l : List ℕ}
    (hadj : ∀ i (hi : i+1 < l.length), ed (l[i]'(by omega)) (l[i+1]'hi) ∈ E) : pe l ⊆ E := by
  intro e he
  change e ∈ (List.zipWith ed l l.tail).toFinset at he
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp he)
  have h := List.lt_length_right_of_zipWith hi
  rw [List.length_tail] at h
  simpa only [List.getElem_zipWith, List.getElem_tail] using hadj i (by omega)

/-- Close the indexed segment `[0,k]` using its chord back to the end. -/
private theorem close_segment {f : ℕ → ℕ} {k : ℕ} (hf : Good E S b f)
    (hk : k ≤ b) (hk₂ : 2 ≤ k) (hchord : ed (f 0) (f k) ∈ E) :
    ∃ w, Cycle w ∧ pe w ⊆ E ∧ ∀ i ≤ k, f i ∈ w.toFinset := by
  let l := List.ofFn fun i : Fin (k+1) => f i.val
  let t := List.ofFn fun i : Fin k => f (i.val+1)
  have hl : l = f 0 :: t := List.ofFn_succ
  have hlen : l.length = k+1 := List.length_ofFn
  have hnd : l.Nodup := List.nodup_ofFn_ofInjective fun i j hij =>
    Fin.ext (hf.inj _ ((Nat.le_of_lt_succ i.isLt).trans hk) _ ((Nat.le_of_lt_succ j.isLt).trans hk) hij)
  refine ⟨l ++ [f 0], ⟨f 0, t, by rw [hl]; rfl, hl ▸ hnd, by rw [← hl, hlen]; omega⟩, ?_, ?_⟩
  · apply pe_subset_of_adj
    intro i hi
    have hleft : i < l.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    rw [List.getElem_append_left hleft]
    by_cases hnext : i+1 < l.length
    · rw [List.getElem_append_left hnext]
      simpa only [l, List.getElem_ofFn] using hf.edges i (by omega)
    · have heq : i = k := by omega
      subst i
      rw [List.getElem_append_right (by omega : l.length ≤ k+1)]
      simpa only [l, List.getElem_ofFn, List.getElem_singleton, ed_comm (f k)] using hchord
  · intro i hi
    apply List.mem_toFinset.mpr
    apply List.mem_append_left
    exact List.mem_ofFn.mpr ⟨⟨i, by omega⟩, rfl⟩

private theorem common_cycle (h : On E S) (hv : Good E S b v) (hmax : Maximal E S b)
    (hm : 2 ≤ (nb E S (v 0)).card) :
    ∃ w, Cycle w ∧ pe w ⊆ E ∧ (ends E b v).image v ⊆ w.toFinset := by
  classical
  -- Use the largest pivot *position*, over all reachable paths. Closing there on
  -- a witnessing path includes every index except a suffix fixed by all rotations.
  obtain ⟨k, hk, hk₂, hp⟩ := deep_pivot h hv hmax hm
  let m := Nat.findGreatest (Pivot E b v) b
  have hcut : ∀ i ≤ b, Pivot E b v i → i ≤ m := fun _ hi hp' => Nat.le_findGreatest hi hp'
  have hm₂ := hk₂.trans (hcut k hk hp)
  have hmb : m ≤ b := Nat.findGreatest_le b
  obtain ⟨q, hq, hqE⟩ := Nat.findGreatest_spec (P := Pivot E b v) hk hp
  obtain ⟨w, hw, hwE, hwseg⟩ := close_segment (hq.good hv) hmb hm₂ hqE
  refine ⟨w, hw, hwE, ?_⟩
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hjb, p, hp, hpj⟩ := mem_ends.mp hj
  have hjm : j ≤ m := by
    by_contra! hh
    have heq : p j = p 0 := (hp.fixed hcut j hh.le).trans hpj.symm
    have := hp.injective heq
    omega
  obtain ⟨i, hi, hiq⟩ := hq.onto j hjb
  have him : i ≤ m := by
    by_contra! hh
    have := hq.fixed hcut i hh.le
    omega
  simpa only [Function.comp_apply, hiq] using hwseg i him

end RotationAux

open RotationAux in
/-- A nonempty pocket of endpoints with a small closed neighborhood and one cycle
    containing all of them. -/
theorem rotationPocket {E : ES} {S : VS} (h : On E S) (hS : S.Nonempty)
    (hm : ∀ x ∈ S, 2 ≤ (nb E S x).card) :
    ∃ (P T : VS) (w : List ℕ), P.Nonempty ∧ P ⊆ T ∧ T ⊆ S ∧ T.card ≤ 3*P.card ∧
      (∀ x ∈ P, nb E S x ⊆ T) ∧ Cycle w ∧ pe w ⊆ E ∧ P ⊆ w.toFinset := by
  classical
  obtain ⟨b, v, hv, hmax⟩ := longest E hS
  let F := ends E b v
  let P := F.image v
  let T := (thick F).image v ∩ S
  obtain ⟨w, hw, hwE, hPw⟩ := common_cycle h hv hmax (hm _ (hv.mem 0 (Nat.zero_le _)))
  have hr : Reach E b v id := Reach.root
  have hP₀ : v 0 ∈ P := Finset.mem_image_of_mem v hr.end_mem
  have hPS : P ⊆ S := Finset.image_subset_iff.mpr fun i hi => hv.mem i (mem_ends.mp hi).1
  have hinj : Set.InjOn v F := fun i hi j hj eq => hv.inj i (mem_ends.mp hi).1 j (mem_ends.mp hj).1 eq
  have hcard : P.card = F.card := Finset.card_image_of_injOn hinj
  refine ⟨P, T, w, ⟨v 0, hP₀⟩, ?_, Finset.inter_subset_right, ?_, ?_, hw, hwE, hPw⟩
  · exact Finset.subset_inter (Finset.image_subset_image (sub_thick F)) hPS
  · rw [hcard]
    calc T.card ≤ ((thick F).image v).card := Finset.card_le_card Finset.inter_subset_left
         _ ≤ (thick F).card := Finset.card_image_le
         _ ≤ 3 * F.card := card_thick F
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, q, hq, rfl⟩ := mem_ends.mp hi
    exact Finset.mem_inter.mpr ⟨neighbor_thick h hv hmax hq hy, (Finset.mem_filter.mp hy).1⟩

end EG
