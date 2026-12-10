import FormalConjecturesUtil

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Selecting options of bounded quadratic load

An option at a center names a finite set of labels. We minimize the number of unordered
pairs of centers colliding at a label, counting the pair once for each such label.
Removing one center before comparing its options makes the switch cost exactly linear.
All bounds and the minimization are over the natural numbers.
-/

namespace Route713.Assign

open Finset
open scoped Classical

variable {X V : Type*} {A : X → Type*} [DecidableEq V]

/-- How many centers in `S` name `v` in their chosen sets `b`. -/
def load (S : Finset X) (b : X → Finset V) (v : V) : ℕ :=
  (S.filter fun x => v ∈ b x).card

/-- Total number of options naming `v`, counted separately at each center in `S`. -/
def congestion (S : Finset X) (O : (x : X) → Finset (A x))
    (B : (x : X) → A x → Finset V) (v : V) : ℕ :=
  ∑ x ∈ S, load (O x) (B x) v

/-- Passing to the center subtype changes notation but not the congestion. -/
theorem congestion_subtype (S : Finset X) (O : (x : X) → Finset (A x))
    (B : (x : X) → A x → Finset V) (v : V) :
    congestion univ (fun x : S => O x.1) (fun x => B x.1) v = congestion S O B v :=
  sum_coe_sort S (fun x => load (O x) (B x) v)

theorem load_mono {S T : Finset X} (h : S ⊆ T) (b : X → Finset V) (v : V) :
    load S b v ≤ load T b v :=
  card_le_card (filter_subset_filter _ h)

/-- Double count weighted incidences between centers and labels. -/
theorem sum_labels [Fintype V] (S : Finset X) (b : X → Finset V) (w : V → ℕ) :
    ∑ x ∈ S, ∑ v ∈ b x, w v = ∑ v, load S b v * w v := by
  calc
    _ = ∑ x ∈ S, ∑ v : V, if v ∈ b x then w v else 0 :=
      sum_congr rfl fun x _ => (Fintype.sum_ite_mem (b x) w).symm
    _ = ∑ v : V, ∑ x ∈ S, if v ∈ b x then w v else 0 := sum_comm
    _ = _ := by simp only [load, card_filter, sum_mul, ite_mul, one_mul, zero_mul]

private theorem load_erase_add [DecidableEq X] (S : Finset X) (b : X → Finset V) {x : X} (hx : x ∈ S)
    (v : V) : load S b v = load (S.erase x) b v + if v ∈ b x then 1 else 0 := by
  simp only [load, card_filter]
  exact (sum_erase_add S _ hx).symm

private theorem collision_split [Fintype V] [DecidableEq X] (S : Finset X) (b : X → Finset V)
    {x : X} (hx : x ∈ S) :
    (∑ v, (load S b v).choose 2) =
      (∑ v, (load (S.erase x) b v).choose 2) + ∑ v ∈ b x, load (S.erase x) b v := by
  rw [← Fintype.sum_ite_mem (b x) (load (S.erase x) b), ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [load_erase_add S b hx v]
  by_cases hv : v ∈ b x
  · simp only [if_pos hv]
    exact (Nat.choose_succ_succ (load (S.erase x) b v) 1).trans
      (by rw [Nat.choose_one_right, Nat.add_comm])
  · simp [hv]

section Selection

variable [Fintype X] [Fintype V] (O : (x : X) → Finset (A x)) (B : (x : X) → A x → Finset V)

/-- A collision-minimizing choice is locally optimal for the loads of the *other* centers. -/
theorem exists_locally_optimal [DecidableEq X] (hne : ∀ x, (O x).Nonempty) :
    ∃ f : (x : X) → A x, (∀ x, f x ∈ O x) ∧ ∀ x o, o ∈ O x →
      (∑ v ∈ B x (f x), load (univ.erase x) (fun y => B y (f y)) v) ≤
        ∑ v ∈ B x o, load (univ.erase x) (fun y => B y (f y)) v := by
  let pot (f : (x : X) → A x) := ∑ v, (load univ (fun x => B x (f x)) v).choose 2
  obtain ⟨f, hf, hmin⟩ := exists_min_image (Fintype.piFinset O) pot
    (Fintype.piFinset_nonempty.mpr hne)
  refine ⟨f, Fintype.mem_piFinset.mp hf, ?_⟩
  intro x o ho
  let g := Function.update f x o
  have hg : g ∈ Fintype.piFinset O := Fintype.mem_piFinset.mpr fun y => by
    by_cases hy : y = x
    · subst y; simpa [g] using ho
    · simpa [g, hy] using Fintype.mem_piFinset.mp hf y
  have he : load (univ.erase x) (fun y => B y (g y)) =
      load (univ.erase x) (fun y => B y (f y)) := by
    funext v
    apply congrArg Finset.card
    exact filter_congr fun y hy => by simp [g, (mem_erase.mp hy).1]
  have hm := hmin g hg
  dsimp only [pot] at hm
  rw [collision_split _ (fun y => B y (f y)) (mem_univ x),
      collision_split _ (fun y => B y (g y)) (mem_univ x), he] at hm
  simpa [g] using Nat.le_of_add_le_add_left hm

/-- Selection in terms of the actual chosen mass; no bound on the option sizes is needed. -/
theorem exists_selection_mass {L U : ℕ} (hL : 0 < L) (hO : ∀ x, L ≤ (O x).card)
    (hC : ∀ v, congestion univ O B v ≤ U * L) :
    ∃ f : (x : X) → A x, (∀ x, f x ∈ O x) ∧
      (∑ v, (load univ (fun x => B x (f x)) v) ^ 2) ≤
        (U + 1) * ∑ x, (B x (f x)).card := by
  obtain ⟨f, hf, hbest⟩ := exists_locally_optimal O B fun x => card_pos.mp (hL.trans_le (hO x))
  refine ⟨f, hf, ?_⟩
  let b (x : X) := B x (f x)
  let m := load univ b
  let e (x : X) := ∑ v ∈ b x, load (univ.erase x) b v
  have hlocal (x : X) : L * e x ≤ ∑ o ∈ O x, ∑ v ∈ B x o, m v := calc
    L * e x ≤ (O x).card * e x := Nat.mul_le_mul_right _ (hO x)
    _ = ∑ _o ∈ O x, e x := by simp
    _ ≤ _ := sum_le_sum fun o ho => (hbest x o ho).trans
      (sum_le_sum fun v _ => load_mono (erase_subset x univ) b v)
  have hbudget : (∑ x, e x) ≤ U * ∑ v, m v := by
    apply Nat.le_of_mul_le_mul_left (c := L) _ hL
    calc
      L * ∑ x, e x = ∑ x, L * e x := mul_sum ..
      _ ≤ ∑ x, ∑ o ∈ O x, ∑ v ∈ B x o, m v := sum_le_sum fun x _ => hlocal x
      _ = ∑ x, ∑ v, load (O x) (B x) v * m v := sum_congr rfl fun x _ => sum_labels ..
      _ = ∑ v, congestion univ O B v * m v := by rw [sum_comm]; simp only [congestion, sum_mul]
      _ ≤ ∑ v, (U * L) * m v := sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hC v)
      _ = L * (U * ∑ v, m v) := by rw [← mul_sum]; ring
  have hmass : (∑ v, m v) = ∑ x, (b x).card := by
    simpa [m] using (sum_labels univ b (fun _ => 1)).symm
  have hx (x : X) : (∑ v ∈ b x, m v) = e x + (b x).card := calc
    _ = ∑ v ∈ b x, (load (univ.erase x) b v + 1) :=
      sum_congr rfl fun v hv => by rw [show m v = _ from load_erase_add univ b (mem_univ x) v, if_pos hv]
    _ = _ := by simp [e, sum_add_distrib]
  calc
    (∑ v, m v ^ 2) = ∑ x, ∑ v ∈ b x, m v := by
      simpa only [pow_two, m] using (sum_labels univ b m).symm
    _ = (∑ x, e x) + ∑ x, (b x).card := by simp_rw [hx, sum_add_distrib]
    _ ≤ U * (∑ x, (b x).card) + ∑ x, (b x).card := Nat.add_le_add_right (hmass ▸ hbudget) _
    _ = (U + 1) * ∑ x, (B x (f x)).card := by dsimp only [b]; ring

/-- Bounded option size `D` gives the quadratic load bound `(U+1) D |X|`. -/
theorem exists_selection {D L U : ℕ} (hL : 0 < L) (hO : ∀ x, L ≤ (O x).card)
    (hD : ∀ x o, o ∈ O x → (B x o).card ≤ D) (hC : ∀ v, congestion univ O B v ≤ U * L) :
    ∃ f : (x : X) → A x, (∀ x, f x ∈ O x) ∧
      (∑ v, (load univ (fun x => B x (f x)) v) ^ 2) ≤ (U + 1) * D * Fintype.card X := by
  obtain ⟨f, hf, h⟩ := exists_selection_mass O B hL hO hC
  refine ⟨f, hf, h.trans ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∑ _x : X, D := sum_le_sum fun x _ => hD x (f x) (hf x)
    _ = _ := by simp [Nat.mul_comm]

end Selection

/-- Finset form. The choice only has to be defined on the subtype of centers in `S`. -/
theorem exists_selection_finset [Fintype V] (S : Finset X) (O : (x : X) → Finset (A x))
    (B : (x : X) → A x → Finset V) {D L U : ℕ} (hL : 0 < L)
    (hO : ∀ x ∈ S, L ≤ (O x).card) (hD : ∀ x ∈ S, ∀ o ∈ O x, (B x o).card ≤ D)
    (hC : ∀ v, congestion S O B v ≤ U * L) :
    ∃ f : (x : S) → A x.1, (∀ x, f x ∈ O x.1) ∧
      (∑ v, (load univ (fun x : S => B x.1 (f x)) v) ^ 2) ≤ (U + 1) * D * S.card := by
  simpa only [Fintype.card_coe] using exists_selection (fun x : S => O x.1)
    (fun x => B x.1) hL (fun x => hO x.1 x.2) (fun x => hD x.1 x.2)
    (fun v => (congestion_subtype S O B v).le.trans (hC v))

/- Discarding centers that named a heavy label. -/

/-- The retained centers: all labels in the selected option have *original* load at most `J`. -/
noncomputable def cleanCenters (S : Finset X) (b : X → Finset V) (J : ℕ) : Finset X :=
  S.filter fun x => ∀ v ∈ b x, load S b v ≤ J

@[simp] theorem mem_cleanCenters {S : Finset X} {b : X → Finset V} {J : ℕ} {x : X} :
    x ∈ cleanCenters S b J ↔ x ∈ S ∧ ∀ v ∈ b x, load S b v ≤ J := mem_filter

/-- Each discarded center is incident to a label of load at least `J+1`. Charging the
incidences at such a label `v` costs at most `load S b v ^ 2` in total. -/
theorem card_discard_le [Fintype V] [DecidableEq X] (S : Finset X) (b : X → Finset V) (J : ℕ) :
    (S \ cleanCenters S b J).card ≤ (∑ v, (load S b v) ^ 2) / (J + 1) := by
  let H := univ.filter fun v => J < load S b v
  let C (v : V) := S.filter fun x => v ∈ b x
  have cover : S \ cleanCenters S b J ⊆ H.biUnion C := by
    intro x hx
    obtain ⟨hS, hn⟩ := mem_sdiff.mp hx
    have hbad : ¬∀ v ∈ b x, load S b v ≤ J := fun h => hn (mem_cleanCenters.mpr ⟨hS, h⟩)
    obtain ⟨v, hv, hJ⟩ := by simpa only [not_forall, exists_prop, not_le] using hbad
    exact mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hJ⟩, mem_filter.mpr ⟨hS, hv⟩⟩
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos J)).mpr
  calc
    _ ≤ (∑ v ∈ H, load S b v) * (J + 1) :=
      Nat.mul_le_mul_right _ ((card_le_card cover).trans (card_biUnion_le (t := C)))
    _ = ∑ v ∈ H, load S b v * (J + 1) := sum_mul ..
    _ ≤ ∑ v ∈ H, (load S b v) ^ 2 := sum_le_sum fun v hv => by
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (show J < load S b v from (mem_filter.mp hv).2)
    _ ≤ _ := sum_le_sum_of_subset (subset_univ H)

/-- After the discard every load (now computed on the survivors) is bounded by `J`. -/
theorem load_cleanCenters_le (S : Finset X) (b : X → Finset V) (J : ℕ) (v : V) :
    load (cleanCenters S b J) b v ≤ J := by
  by_cases h : load S b v ≤ J
  · exact (load_mono (filter_subset _ S) b v).trans h
  · have he : ((cleanCenters S b J).filter fun x => v ∈ b x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx, hv⟩ := mem_filter.mp hx
      exact h ((mem_cleanCenters.mp hx).2 v hv)
    simp [load, he]

/-- A single valid selection on `S` works for *every* heavy-load threshold. -/
theorem exists_selection_clean_finset [Fintype V] [DecidableEq X] (S : Finset X) (O : (x : X) → Finset (A x))
    (B : (x : X) → A x → Finset V) {D L U : ℕ} (hL : 0 < L)
    (hO : ∀ x ∈ S, L ≤ (O x).card) (hD : ∀ x ∈ S, ∀ o ∈ O x, (B x o).card ≤ D)
    (hC : ∀ v, congestion S O B v ≤ U * L) :
    ∃ f : (x : S) → A x.1, (∀ x, f x ∈ O x.1) ∧
      (∑ v, (load univ (fun x : S => B x.1 (f x)) v) ^ 2) ≤ (U + 1) * D * S.card ∧
      ∀ J : ℕ, ∃ T : Finset S, (univ \ T).card ≤ (U + 1) * D * S.card / (J + 1) ∧
        ∀ x ∈ T, ∀ v ∈ B x.1 (f x), load univ (fun y : S => B y.1 (f y)) v ≤ J := by
  obtain ⟨f, hf, he⟩ := exists_selection_finset S O B hL hO hD hC
  refine ⟨f, hf, he, fun J => ?_⟩
  let b (x : S) := B x.1 (f x)
  exact ⟨cleanCenters univ b J, (card_discard_le univ b J).trans (Nat.div_le_div_right he),
    fun _ hx => (mem_cleanCenters.mp hx).2⟩

/- Bundling two distinct options at the same center. -/

/-- When separate lists are desired, `2*k` distinct options suffice for disjoint lists
of exactly `k` options each. -/
theorem exists_disjoint_option_lists {α : Type*} (s : Finset α) {k : ℕ} (hk : 2 * k ≤ s.card) :
    ∃ p q : Finset α, p ⊆ s ∧ q ⊆ s ∧ p.card = k ∧ q.card = k ∧ Disjoint p q := by
  obtain ⟨p, hp, hpc⟩ := exists_subset_card_eq (show k ≤ s.card by omega)
  have hr : k ≤ (s \ p).card := by rw [card_sdiff_of_subset hp, hpc]; omega
  obtain ⟨q, hq, hqc⟩ := exists_subset_card_eq hr
  exact ⟨p, q, hp, hq.trans sdiff_subset, hpc, hqc, disjoint_sdiff.mono_right hq⟩

/-- Union of two lists of named labels: incidence in either list suffices. -/
theorem load_union_le (S : Finset X) (b c : X → Finset V) (v : V) :
    load S (fun x => b x ∪ c x) v ≤ load S b v + load S c v := by
  simp only [load, mem_union, filter_or]
  exact card_union_le ..

/-- Form exactly `L` indexed bundles. Each contains two different original options. On each
coordinate the index map is injective, so bundling at most doubles incidence at any label.
Use the spine itself as the option index when distinct spines are required. -/
theorem exists_pair_bundle {α : Type*} (s : Finset α) (B : α → Finset V) {L : ℕ}
    (hL : 2 ≤ L) (hs : L ≤ s.card) :
    ∃ p q : Fin L ↪ α, (∀ i, p i ∈ s ∧ q i ∈ s ∧ p i ≠ q i) ∧
      ∀ v, load univ (fun i => B (p i) ∪ B (q i)) v ≤ 2 * load s B v := by
  obtain ⟨t, ht, hc⟩ := exists_subset_card_eq hs
  let e := (Finset.equivFinOfCardEq hc).symm
  let p : Fin L ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
  let q : Fin L ↪ α := (finRotate L).toEmbedding.trans p
  have hp (i : Fin L) : p i ∈ s := ht (e i).2
  have hq (i : Fin L) : q i ∈ s := hp (finRotate L i)
  refine ⟨p, q, fun i => ⟨hp i, hq i, ?_⟩, ?_⟩
  · have hm : finRotate L i ≠ i := Equiv.Perm.mem_support.mp <| by
      rw [support_finRotate_of_le hL]; exact mem_univ i
    exact fun h => hm (p.injective h).symm
  · intro v
    have hmap (a : Fin L ↪ α) (ha : ∀ i, a i ∈ s) :
        load univ (fun i => B (a i)) v ≤ load s B v :=
      card_le_card_of_injOn a (fun i hi => mem_filter.mpr ⟨ha i, (mem_filter.mp hi).2⟩)
        a.injective.injOn
    calc
      _ ≤ _ := load_union_le univ (fun i => B (p i)) (fun i => B (q i)) v
      _ ≤ load s B v + load s B v := Nat.add_le_add (hmap p hp) (hmap q hq)
      _ = _ := (two_mul _).symm

/-- Select two distinct options at every center. The load counts a center only once even
if both of its selected options name the same label. -/
theorem exists_pair_selection [Fintype X] [Fintype V] (O : (x : X) → Finset (A x))
    (B : (x : X) → A x → Finset V) {D L U : ℕ} (hL : 2 ≤ L) (hO : ∀ x, L ≤ (O x).card)
    (hD : ∀ x o, o ∈ O x → (B x o).card ≤ D) (hC : ∀ v, congestion univ O B v ≤ U * L) :
    ∃ f g : (x : X) → A x, (∀ x, f x ∈ O x ∧ g x ∈ O x ∧ f x ≠ g x) ∧
      (∑ v, (load univ (fun x => B x (f x) ∪ B x (g x)) v) ^ 2) ≤
        (2 * U + 1) * (2 * D) * Fintype.card X := by
  choose p q hmem hload using fun x => exists_pair_bundle (O x) (B x) hL (hO x)
  let O' (_ : X) : Finset (Fin L) := univ
  let B' (x : X) (i : Fin L) := B x (p x i) ∪ B x (q x i)
  have hD' (x : X) (i : Fin L) (_ : i ∈ O' x) : (B' x i).card ≤ 2 * D := by
    rw [two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add (hD _ _ (hmem x i).1) (hD _ _ (hmem x i).2.1))
  have hC' (v : V) : congestion univ O' B' v ≤ (2 * U) * L := calc
    _ ≤ ∑ x, 2 * load (O x) (B x) v := sum_le_sum fun x _ => hload x v
    _ = 2 * congestion univ O B v := (mul_sum ..).symm
    _ ≤ 2 * (U * L) := Nat.mul_le_mul_left _ (hC v)
    _ = _ := (Nat.mul_assoc ..).symm
  obtain ⟨f, _, he⟩ := exists_selection O' B' (L := L) (by omega) (by simp [O']) hD' hC'
  exact ⟨fun x => p x (f x), fun x => q x (f x), fun x => hmem x (f x), he⟩

/-- Two-spine selection on an arbitrary finite set of centers. -/
theorem exists_pair_selection_finset [Fintype V] (S : Finset X) (O : (x : X) → Finset (A x))
    (B : (x : X) → A x → Finset V) {D L U : ℕ} (hL : 2 ≤ L)
    (hO : ∀ x ∈ S, L ≤ (O x).card) (hD : ∀ x ∈ S, ∀ o ∈ O x, (B x o).card ≤ D)
    (hC : ∀ v, congestion S O B v ≤ U * L) :
    ∃ f g : (x : S) → A x.1, (∀ x, f x ∈ O x.1 ∧ g x ∈ O x.1 ∧ f x ≠ g x) ∧
      (∑ v, (load univ (fun x : S => B x.1 (f x) ∪ B x.1 (g x)) v) ^ 2) ≤
        (2 * U + 1) * (2 * D) * S.card := by
  simpa only [Fintype.card_coe] using exists_pair_selection (fun x : S => O x.1)
    (fun x => B x.1) hL (fun x => hO x.1 x.2) (fun x => hD x.1 x.2)
    (fun v => (congestion_subtype S O B v).le.trans (hC v))

end Route713.Assign
