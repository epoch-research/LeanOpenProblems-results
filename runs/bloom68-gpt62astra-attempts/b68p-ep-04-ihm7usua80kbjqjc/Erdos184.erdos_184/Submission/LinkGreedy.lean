import Submission.LinkWalk

/-! Finite greedy allocation. The occupied set is the union of exactly the
edge sets of the joins already made. -/

namespace EG.Linking
open Finset
variable {V I : Type*} {G : SimpleGraph V}

/-- A partial routing, indexed by the demands already served. -/
structure Family (G : SimpleGraph V) (T : Finset V) (C : I → Finset V) (k : ℕ)
    (a b : I → V) (Q : Finset I) where
  route : ∀ i ∈ Q, Route G T (C i) k (a i) (b i)
  disj : ∀ i (hi : i ∈ Q) j (hj : j ∈ Q), i ≠ j → Disjoint (route i hi).edges (route j hj).edges

namespace Family
variable {T : Finset V} {C : I → Finset V} {k : ℕ} {a b : I → V} {Q : Finset I}

open Classical in
noncomputable def used (P : Family G T C k a b Q) : Finset (Sym2 V) :=
  Q.attach.biUnion fun i => (P.route i.val i.property).edges

theorem sub_used (P : Family G T C k a b Q) (i : I) (hi : i ∈ Q) : (P.route i hi).edges ⊆ P.used := by
  classical
  exact fun _ he => mem_biUnion.mpr ⟨⟨i, hi⟩, mem_attach _ _, he⟩

theorem used_card (P : Family G T C k a b Q) : P.used.card ≤ Q.card * k^60 := by
  classical
  unfold used
  exact (card_biUnion_le_card_mul _ _ _ (fun i _ => (P.route i.val i.property).card_edges_le)).trans_eq
    (by rw [card_attach])

open Classical in
/-- Only a join with endpoint `v` contributes to its terminal load. -/
theorem used_charge (P : Family G T C k a b Q) (iso : ∀ i, Disjoint (C i) T) {v : V} (hv : v ∈ T) :
    inc P.used v ≤ (Q.filter fun i => a i = v ∨ b i = v).card := by
  classical
  let r (i : Q) := P.route i.val i.property
  calc
    inc P.used v = (Q.attach.biUnion fun i => (r i).edges.filter (fun e => v ∈ e)).card := by
      unfold inc used
      rw [filter_biUnion]
    _ ≤ ∑ i ∈ Q.attach, inc (r i).edges v := card_biUnion_le
    _ ≤ ∑ i ∈ Q.attach, (if a i.val = v ∨ b i.val = v then 1 else 0) :=
      sum_le_sum fun i _ => (r i).terminal_charge (iso i.val) v hv
    _ = _ := by rw [sum_attach Q (fun i => if a i = v ∨ b i = v then (1 : ℕ) else 0)]; simp

open Classical in
/-- Insert a new join which avoids the entire occupied edge set. -/
noncomputable def extend (P : Family G T C k a b Q) {i : I} (hi : i ∉ Q)
    (r : Route G T (C i) k (a i) (b i)) (hf : Disjoint r.edges P.used) :
    Family G T C k a b (insert i Q) := by
  classical
  let f (j : I) (hj : j ∈ insert i Q) : Route G T (C j) k (a j) (b j) :=
    if h : j = i then (by subst j; exact r) else P.route j ((mem_insert.mp hj).resolve_left h)
  have atNew (hj : i ∈ insert i Q) : f i hj = r := by simp [f]
  have atOld (j : I) (hj : j ∈ insert i Q) (hQ : j ∈ Q) : f j hj = P.route j hQ := by
    have h : j ≠ i := fun heq => hi (heq ▸ hQ)
    simp [f, h]
  have cross (j : I) (hj : j ∈ Q) : Disjoint r.edges (P.route j hj).edges :=
    hf.mono_right (P.sub_used j hj)
  refine ⟨f, ?_⟩
  intro j hj l hl hne
  by_cases hji : j = i
  · subst j
    have hlQ := (mem_insert.mp hl).resolve_left hne.symm
    rw [atNew hj, atOld l hl hlQ]
    exact cross l hlQ
  · have hjQ := (mem_insert.mp hj).resolve_left hji
    rw [atOld j hj hjQ]
    by_cases hli : l = i
    · subst l; rw [atNew hl]; exact (cross j hjQ).symm
    · have hlQ := (mem_insert.mp hl).resolve_left hli
      rw [atOld l hl hlQ]
      exact P.disj j hjQ l hlQ hne

end Family

open Classical in
/-- The size and load bounds ensure that the single-demand constructor is
applicable at every insertion, in any finite order. -/
theorem greedy [Fintype I] {T : Finset V} {C : I → Finset V} {k : ℕ} {a b : I → V}
    (iso : ∀ i, Disjoint (C i) T) (hI : Fintype.card I ≤ k^1050)
    (hload : ∀ v, (univ.filter (fun i => a i = v ∨ b i = v)).card ≤ k^760)
    (next : ∀ i (F : Finset (Sym2 V)), F.card ≤ k^1050*k^60 → (∀ v ∈ T, inc F v ≤ k^760) →
      ∃ r : Route G T (C i) k (a i) (b i), Disjoint r.edges F) (Q : Finset I) :
    Nonempty (Family G T C k a b Q) := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨⟨fun i hi => (notMem_empty i hi).elim, fun i hi => (notMem_empty i hi).elim⟩⟩
  | insert i Q hi ih =>
    obtain ⟨P⟩ := ih
    have hF := P.used_card.trans (Nat.mul_le_mul_right _ (Q.card_le_univ.trans hI))
    have hdeg (v) (hv : v ∈ T) : inc P.used v ≤ k^760 := calc
      _ ≤ _ := P.used_charge iso hv
      _ ≤ _ := card_le_card (filter_subset_filter _ (subset_univ Q))
      _ ≤ _ := hload v
    obtain ⟨r, hr⟩ := next i P.used hF hdeg
    exact ⟨P.extend hi r hr⟩

end EG.Linking
