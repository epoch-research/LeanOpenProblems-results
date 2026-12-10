import Submission.HubPruneWalks

/-! Simultaneously forbid a set of ordered windows at every offset and length.
Forbidding *all* occurrences, rather than just removing the forbidden paths
at their own length, maintains heredity. -/

namespace Hub.Prune
open Finset
variable {V : Type}

/-- Keep precisely the paths of `F` not containing any member of `B`. -/
noncomputable def avoidWindows (F : Family V) {j : ℕ} (B : Finset (Seq V j)) : Family V :=
  open Classical in fun n => (F n).filter fun p => ∀ (o : ℕ) (h : o+j ≤ n), slice p o j h ∉ B

@[simp] theorem mem_avoidWindows {F : Family V} {n j : ℕ} {B : Finset (Seq V j)} {p : Seq V n} :
    p ∈ avoidWindows F B n ↔ p ∈ F n ∧ ∀ (o : ℕ) (h : o+j ≤ n), slice p o j h ∉ B := by
  classical exact mem_filter

theorem avoidWindows_subset (F : Family V) {j : ℕ} (B : Finset (Seq V j)) (n : ℕ) :
    avoidWindows F B n ⊆ F n := fun _ hp => (mem_avoidWindows.mp hp).1

theorem valid_avoidWindows {F : Family V} {G : SimpleGraph V} (hv : Valid F G)
    {j : ℕ} (B : Finset (Seq V j)) : Valid (avoidWindows F B) G :=
  fun n p hp => hv n p ((avoidWindows_subset F B n) hp)

private theorem slice_slice {n : ℕ} (p : Seq V n) (o l : ℕ) (h : o+l ≤ n)
    (k j : ℕ) (hk : k+j ≤ l) :
    slice (slice p o l h) k j hk = slice p (o+k) j (by omega) := by
  funext i
  simp [slice,Nat.add_assoc]

private theorem slice_self {n : ℕ} (p : Seq V n) : slice p 0 n (by omega) = p := by
  funext i
  simp [slice]

theorem hered_avoidWindows {F : Family V} (hh : Hered F) {j : ℕ} (B : Finset (Seq V j)) :
    Hered (avoidWindows F B) := by
  intro n p hp o l h
  obtain ⟨hf,ha⟩ := mem_avoidWindows.mp hp
  apply mem_avoidWindows.mpr
  refine ⟨hh _ _ hf o l h, ?_⟩
  intro k hk
  rw [slice_slice]
  exact ha (o+k) (by omega)

/-- A one-edge sequence is determined by its two ends. This starts the
induction even when there are no longer windows to process. -/
theorem bounded_two (F : Family V) : Bounded F 2 1 := by
  classical
  intro l hl hlt u v
  obtain rfl : l = 1 := by omega
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨_,hp₀,hp₁⟩ := mem_filter.mp hp
  obtain ⟨_,hq₀,hq₁⟩ := mem_filter.mp hq
  funext i
  fin_cases i
  · exact hp₀.trans hq₀.symm
  · exact hp₁.trans hq₁.symm

/-- Old short-fiber bounds survive restriction. At the newly treated length
whole heavy fibers disappear, so a single maximum bounds all lengths. -/
theorem bounded_avoid_bad {F : Family V} {j L : ℕ} (hb : Bounded F j L) (M : ℕ) :
    Bounded (avoidWindows F (bad F j M)) (j+1) (max L M) := by
  classical
  let A := avoidWindows F (bad F j M)
  have hfib (l : ℕ) (u v : V) : (fiber A l u v).card ≤ (fiber F l u v).card := by
    apply card_le_card
    intro p hp
    obtain ⟨ha,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_avoidWindows.mp ha).1,he⟩
  intro l hl hlt u v
  by_cases hlj : l < j
  · exact (hfib l u v).trans ((hb l hl hlj u v).trans (le_max_left ..))
  obtain rfl : l = j := by omega
  by_cases hlight : (fiber F l u v).card ≤ M
  · exact (hfib l u v).trans (hlight.trans (le_max_right ..))
  have empty : fiber A l u v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨ha,h₀,h₁⟩ := mem_filter.mp hp
    obtain ⟨hm,havoid⟩ := mem_avoidWindows.mp ha
    have hin : p ∈ bad F l M := mem_filter.mpr ⟨hm, by rw [h₀,h₁]; omega⟩
    exact havoid 0 (by omega) (by rwa [slice_self])
  change (fiber A l u v).card ≤ _
  simp [empty]

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}

open scoped Classical in
/-- Union bound over the `n-j+1` possible offsets. The estimate for each
offset counts exactly the edges outside the window. -/
theorem card_removed_le (hΔ : ∀ x, G.degree x ≤ Δ) {F : Family V} {n j : ℕ} (hj : j ≤ n)
    (B : Finset (Seq V j)) (hw : ∀ p ∈ F n, IsWalk G p) :
    (F n \ avoidWindows F B n).card ≤ (n-j+1) * (B.card * Δ^(n-j)) := by
  classical
  let P (i : Fin (n-j+1)) := (F n).filter fun p => slice p i.val j (by omega) ∈ B
  have hP (i : Fin (n-j+1)) : (P i).card ≤ B.card * Δ^(n-j) := by
    apply card_walks_slice_mem_le G hΔ i.val (by omega) B (P i)
    intro p hp
    obtain ⟨hm,hin⟩ := mem_filter.mp hp
    exact ⟨hw p hm,hin⟩
  have sub : F n \ avoidWindows F B n ⊆ univ.biUnion P := by
    intro p hp
    obtain ⟨hf,hn⟩ := mem_sdiff.mp hp
    have fail : ¬ ∀ (o : ℕ) (h : o+j ≤ n), slice p o j h ∉ B :=
      fun ha => hn (mem_avoidWindows.mpr ⟨hf,ha⟩)
    push Not at fail
    obtain ⟨o,ho,hbad⟩ := fail
    exact mem_biUnion.mpr ⟨⟨o,by omega⟩,mem_univ _,mem_filter.mpr ⟨hf,hbad⟩⟩
  have bound := card_biUnion_le_card_mul univ P (B.card * Δ^(n-j)) (fun i _ => hP i)
  exact (card_le_card sub).trans (by simpa using bound)

/-- Integer form of a single pruning charge. A bound at length `j` becomes
a bound at length `n` with only the position factor `n+1`. -/
theorem charge_avoidWindows (hΔ : ∀ x, G.degree x ≤ Δ) {F : Family V} (hv : Valid F G)
    {n j C : ℕ} (hj : j ≤ n) (B : Finset (Seq V j)) (hB : C*B.card ≤ Fintype.card V*Δ^j) :
    C*(F n).card ≤ C*(avoidWindows F B n).card + (n+1)*(Fintype.card V*Δ^n) := by
  classical
  let A := avoidWindows F B
  have rem := card_removed_le G hΔ hj B (fun p hp => (hv n p hp).2)
  have charge : C*(F n \ A n).card ≤ (n+1)*(Fintype.card V*Δ^n) := calc
    _ ≤ C*((n-j+1)*(B.card*Δ^(n-j))) := Nat.mul_le_mul_left _ rem
    _ = (n-j+1)*((C*B.card)*Δ^(n-j)) := by ring
    _ ≤ (n+1)*((Fintype.card V*Δ^j)*Δ^(n-j)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hB)
    _ = _ := by rw [Nat.mul_assoc (Fintype.card V), ← pow_add, Nat.add_sub_of_le hj]
  have parts := card_sdiff_add_card_eq_card (avoidWindows_subset F B n)
  calc
    _ = C*((F n \ A n).card + (A n).card) := congrArg (C*·) parts.symm
    _ = C*(A n).card + C*(F n \ A n).card := by ring
    _ ≤ _ := Nat.add_le_add_left charge _

end Hub.Prune
