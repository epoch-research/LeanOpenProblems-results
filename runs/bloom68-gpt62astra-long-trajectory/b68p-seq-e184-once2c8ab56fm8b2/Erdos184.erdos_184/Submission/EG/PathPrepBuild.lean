import Submission.EG.PathPrepTransfer

/-! # Eliminating a redundant path

If a vertex `v` has at least three ends, take out a path ending there. Put its
edges back, beginning at its other end `x`, always transferring an endpoint
towards `x` along the path. Only the current receiving vertex can lack an
available endpoint, which is precisely the exception allowed by `transfer`.
The result has one fewer path, and `v` loses exactly two ends. Repeating gives
load at most two everywhere, preserving all degree parities. -/

namespace EG.PathPrep

/-- Reinsert all edges of the missing path. At each step the source of the
current transfer becomes the receiver for the next one. -/
private theorem absorb {W : Finset ℕ} {E : Edges} (h : On W E) (x : ℕ) (r : List ℕ)
    (hr : Valid W (x :: r)) (P : List (List ℕ)) (hv : ∀ l ∈ P, Valid W l)
    (hp : bag links P + links (x :: r) = E.val)
    (supply : ∀ z ∈ W, z ≠ x → z ∈ bag ends P) :
    ∃ Q, Q.length = P.length ∧ (∀ l ∈ Q, Valid W l) ∧ bag links Q = E.val ∧
      bag ends Q + {(x :: r).getLast (by simp)} = bag ends P + {x} := by
  induction r generalizing x P with
  | nil => exact ⟨P,rfl,hv,by simpa [links] using hp,rfl⟩
  | cons y r ih =>
    change bag links P + ({edge x y} + links (y :: r)) = E.val at hp
    have hs := Multiset.nodup_add.mp (show (bag links P + ({edge x y} + links (y :: r))).Nodup from hp.symm ▸ E.nodup)
    have ho : On W (bag links P).toFinset := fun e he =>
      h e (show e ∈ E.val from hp ▸ Multiset.mem_add.mpr (.inl (Multiset.mem_toFinset.mp he)))
    have hm : edge x y ∉ bag links P := fun h => Multiset.disjoint_left.mp hs.2.2 h (by simp)
    have hw := hr.2.2
    have hx : x ∈ W := hw (by simp)
    have hy : y ∈ W := hw (by simp)
    have hne : y ≠ x := fun he => (List.nodup_cons.mp hr.1).1 (by simp [← he])
    obtain ⟨Q,hQ,hv',he,hd⟩ := transfer hx hy hne hv hs.1 ho hm supply
    have htail : Valid W (y :: r) := ⟨(List.nodup_cons.mp hr.1).2, by simp,
      fun _ hz => hw (List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hz)))⟩
    have hp' : bag links Q + links (y :: r) = E.val := by rw [he, add_assoc, hp]
    have supply' (z) (hw : z ∈ W) (hn : z ≠ y) : z ∈ bag ends Q := by
      have hm : z ∈ bag ends P + {x} := by by_cases h : z = x <;> simp [h, supply z hw]
      rw [← hd] at hm; simpa [hn] using hm
    obtain ⟨S,hS,hvS,hs,hd'⟩ := ih y htail Q hv' hp' supply'
    exact ⟨S,hS.trans hQ,hvS,hs,hd'.trans hd⟩

private theorem orient_to {W : Finset ℕ} {v : ℕ} {l : List ℕ} (h : Valid W l) (he : v ∈ ends l) :
    ∃ x r, Valid W (x :: r) ∧ links (x :: r) = links l ∧ ends l = {x} + {v} ∧
      (x :: r).getLast (by simp) = v := by
  have use_word (w : List ℕ) (hw : Valid W w) (hlink : links w = links l) (hend : ends l = ends w)
      (ht : w.getLast hw.2.1 = v) : ∃ x r, Valid W (x :: r) ∧ links (x :: r) = links l ∧
          ends l = {x} + {v} ∧ (x :: r).getLast (by simp) = v := by
    obtain ⟨x,r,rfl⟩ := List.exists_cons_of_ne_nil hw.2.1
    exact ⟨x,r,hw,hlink,by rw [hend, ends_ne_nil hw.2.1, ht]; rfl,ht⟩
  rw [ends_ne_nil h.2.1] at he
  rcases Multiset.mem_add.mp he with he | he
  · apply use_word l.reverse (valid_perm l.reverse_perm.symm h) (links_reverse l) (ends_reverse l).symm
    simpa using (Multiset.mem_singleton.mp he).symm
  · exact use_word l h rfl rfl (Multiset.mem_singleton.mp he).symm

/-- Save a path slot, leaving all endpoint counts unchanged except for the
loss of two at the chosen overloaded vertex `v`. -/
private theorem shrink {W : Finset ℕ} {E : Edges} (h : On W E) (P : List (List ℕ))
    (hv : ∀ l ∈ P, Valid W l) (he : bag links P = E.val) (ha : ∀ z ∈ W, 1 ≤ load P z)
    (v : ℕ) (high : 3 ≤ load P v) :
    ∃ S, S.length < P.length ∧ (∀ l ∈ S, Valid W l) ∧ bag links S = E.val ∧
      bag ends S + {v} + {v} = bag ends P := by
  obtain ⟨l,hl,hen⟩ := mem_bag.mp (Multiset.count_pos.mp (show 0 < load P v by omega))
  obtain ⟨x,r,hr,hlink,hends,ht⟩ := orient_to (hv _ hl) hen
  let K := P.erase l
  have perm : P.Perm (l :: K) := List.perm_cons_erase hl
  have hvK (q) (hq : q ∈ K) := hv q (perm.mem_iff.mpr (List.mem_cons_of_mem l hq))
  have hp : bag links K + links (x :: r) = E.val := by
    rw [← he, bag_perm links perm, bag_cons, hlink, add_comm]
  have hc : bag ends P = bag ends K + {x} + {v} := by
    rw [bag_perm ends perm, bag_cons, hends]; ac_rfl
  have supply (z) (hw : z ∈ W) (hn : z ≠ x) : z ∈ bag ends K := by
    have hz := ha z hw
    apply Multiset.count_pos.mp
    by_cases h' : z = v
    · subst z; simp [load, hc, hn] at high; omega
    · simp [load, hc, hn, h'] at hz; omega
  obtain ⟨S,hS,hvS,heS,hd⟩ := absorb h x r hr K hvK hp supply
  refine ⟨S, ?_, hvS, heS, ?_⟩
  · rw [hS, perm.length_eq, List.length_cons]; omega
  · rw [ht] at hd; rw [hd, hc]

/-- Normalize to one or two ends per vertex, with the same endpoint parity
as in the supplied initial decomposition. -/
theorem normalize {W : Finset ℕ} {E : Edges} (h : On W E) (P : List (List ℕ))
    (hv : ∀ l ∈ P, Valid W l) (he : bag links P = E.val) (ha : ∀ v ∈ W, 1 ≤ load P v) :
    ∃ Q, (∀ l ∈ Q, Valid W l) ∧ bag links Q = E.val ∧ (∀ v ∈ W, 1 ≤ load Q v) ∧
      (∀ v, load Q v ≤ 2) ∧ ∀ v, load Q v % 2 = load P v % 2 := by
  by_cases high : ∃ v, 3 ≤ load P v
  · obtain ⟨v,hv3⟩ := high
    obtain ⟨S,hS,hvS,heS,hd⟩ := shrink h P hv he ha v hv3
    have delta (z) : load S z + (if z = v then 2 else 0) = load P z := by
      have h := congrArg (Multiset.count z) hd
      by_cases hz : z = v <;> simpa [load, Multiset.count_singleton, hz, add_assoc] using h
    have haS (z) (hw : z ∈ W) : 1 ≤ load S z := by
      have d := delta z; have hp := ha z hw
      by_cases hz : z = v
      · subst z; simp at d; omega
      · simp [hz] at d; omega
    obtain ⟨Q,hvQ,heQ,haQ,hq,hmod⟩ := normalize h S hvS heS haS
    refine ⟨Q,hvQ,heQ,haQ,hq,fun z => (hmod z).trans ?_⟩
    have d := delta z; split at d <;> omega
  · push Not at high
    exact ⟨P,hv,he,ha,fun v => by have := high v; omega,fun _ => rfl⟩
termination_by P.length
decreasing_by exact hS

end EG.PathPrep
