import Submission.Router

/-! # Counting rooted paths for broom extraction

Deleting the first edge gives an upper bound by a sum over neighbours. If a path
hits a forbidden vertex after its start, either the first neighbour is forbidden,
or the shortened path still hits a forbidden vertex after its new start.
-/

namespace E571.BroomCount

open Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- All simple paths of length `n` from `x`. -/
noncomputable def paths (n : ℕ) (x : V) : Finset (PFrame V n) := by
  classical exact univ.filter fun p => IsSP G p ∧ p 0 = x

/-- Paths ending in `Y` and avoiding `Z` at every position. -/
noncomputable def good (n : ℕ) (x : V) (Y Z : Finset V) : Finset (PFrame V n) := by
  classical exact (paths G n x).filter fun p => p (Fin.last n) ∈ Y ∧ ∀ d, p d ∉ Z

/-- Paths meeting `F` at some strictly positive position (the endpoint counts). -/
noncomputable def blocked (n : ℕ) (x : V) (F : Finset V) : Finset (PFrame V n) := by
  classical exact (paths G n x).filter fun p => ∃ d : Fin n, p d.succ ∈ F

variable {G} {n : ℕ} {x : V} {Y Z F : Finset V}

@[simp] theorem mem_paths {p : PFrame V n} : p ∈ paths G n x ↔ IsSP G p ∧ p 0 = x := by
  classical simp [paths]

@[simp] theorem mem_good {p : PFrame V n} : p ∈ good G n x Y Z ↔
    (IsSP G p ∧ p 0 = x) ∧ p (Fin.last n) ∈ Y ∧ ∀ d, p d ∉ Z := by
  classical simp [good]

@[simp] theorem mem_blocked {p : PFrame V n} : p ∈ blocked G n x F ↔
    (IsSP G p ∧ p 0 = x) ∧ ∃ d : Fin n, p d.succ ∈ F := by
  classical simp [blocked]

private def drop (p : PFrame V (n+1)) : PFrame V n := fun d => p d.succ

omit [Fintype V] in
private theorem isSP_drop {p : PFrame V (n+1)} (hp : IsSP G p) : IsSP G (drop p) :=
  ⟨hp.1.comp (Fin.succ_injective _), fun d => hp.2 d.succ⟩

/-- Reattach `x` in front of paths indexed by a possible first neighbour. -/
private noncomputable def liftPaths (x : V) (N : Finset V) (A : V → Finset (PFrame V n)) :
    Finset (PFrame V (n+1)) := by
  classical exact N.biUnion fun y => (A y).image (fun p => Fin.cons x p)

omit [Fintype V] in
private theorem mem_lift {N : Finset V} {A : V → Finset (PFrame V n)} {p : PFrame V (n+1)}
    (h0 : p 0 = x) (hN : drop p 0 ∈ N) (hA : drop p ∈ A (drop p 0)) :
    p ∈ liftPaths x N A := by
  classical
  refine mem_biUnion.mpr ⟨_, hN, mem_image.mpr ⟨drop p, hA, ?_⟩⟩
  rw [← h0]
  exact Fin.cons_self_tail p

omit [Fintype V] in
private theorem card_lift_le (x : V) (N : Finset V) (A : V → Finset (PFrame V n)) :
    (liftPaths x N A).card ≤ ∑ y ∈ N, (A y).card := by
  classical
  exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

private theorem sum_le_size_mul {α : Type*} (S : Finset α) (f : α → ℕ) (K : ℕ)
    (h : ∀ a ∈ S, f a ≤ K) : ∑ a ∈ S, f a ≤ S.card * K := by
  simpa using sum_le_sum h

variable [DecidableRel G.Adj]

private theorem drop_start_mem {p : PFrame V (n+1)} (hp : IsSP G p) (h0 : p 0 = x) :
    drop p 0 ∈ G.neighborFinset x := by
  rw [SimpleGraph.mem_neighborFinset, ← h0]
  exact hp.2 0

private theorem card_paths_step (n : ℕ) (x : V) :
    (paths G (n+1) x).card ≤ ∑ y ∈ G.neighborFinset x, (paths G n y).card := by
  classical
  apply le_trans (b := (liftPaths x (G.neighborFinset x) (paths G n)).card) _ (card_lift_le ..)
  apply card_le_card
  intro p hp
  obtain ⟨hs, h0⟩ := mem_paths.mp hp
  exact mem_lift h0 (drop_start_mem hs h0) (mem_paths.mpr ⟨isSP_drop hs, rfl⟩)

theorem card_paths_le {D : ℕ} (deg : ∀ v, G.degree v ≤ D) (n : ℕ) (x : V) :
    (paths G n x).card ≤ D^n := by
  classical
  induction n generalizing x with
  | zero =>
    rw [pow_zero, card_le_one]
    intro p hp q hq
    funext d
    have h : d = 0 := Fin.ext (by omega)
    rw [h, (mem_paths.mp hp).2, (mem_paths.mp hq).2]
  | succ n ih =>
    calc
      _ ≤ _ := card_paths_step n x
      _ ≤ (G.neighborFinset x).card * D^n := sum_le_size_mul _ _ _ (fun y _ => ih y)
      _ ≤ D * D^n := Nat.mul_le_mul_right _ (by simpa using deg x)
      _ = _ := (pow_succ' ..).symm

theorem card_good_le {D : ℕ} (deg : ∀ v, G.degree v ≤ D) (n : ℕ) (x : V) (Y Z : Finset V) :
    (good G n x Y Z).card ≤ D^n := by
  classical exact (card_le_card (filter_subset ..)).trans (card_paths_le deg n x)

theorem card_good_step (n : ℕ) (x : V) (Y Z : Finset V) :
    (good G (n+1) x Y Z).card ≤ ∑ y ∈ G.neighborFinset x, (good G n y Y Z).card := by
  classical
  apply le_trans (b := (liftPaths x (G.neighborFinset x) (fun y => good G n y Y Z)).card)
    _ (card_lift_le ..)
  apply card_le_card
  intro p hp
  obtain ⟨⟨hs, h0⟩, hY, hZ⟩ := mem_good.mp hp
  exact mem_lift h0 (drop_start_mem hs h0) (mem_good.mpr ⟨⟨isSP_drop hs, rfl⟩, hY,
    fun d => hZ d.succ⟩)

private theorem card_blocked_step {D : ℕ} (deg : ∀ v, G.degree v ≤ D)
    (n : ℕ) (x : V) (F : Finset V) : (blocked G (n+1) x F).card ≤
    F.card * D^n + ∑ y ∈ G.neighborFinset x, (blocked G n y F).card := by
  classical
  let first := liftPaths x F (paths G n)
  let later := liftPaths x (G.neighborFinset x) (fun y => blocked G n y F)
  have sub : blocked G (n+1) x F ⊆ first ∪ later := by
    intro p hp
    obtain ⟨⟨hs, h0⟩, d, hd⟩ := mem_blocked.mp hp
    have ht := mem_paths.mpr ⟨isSP_drop hs, rfl⟩
    cases d using Fin.cases with
    | zero => exact mem_union_left _ (mem_lift h0 hd ht)
    | succ d =>
      exact mem_union_right _ (mem_lift h0 (drop_start_mem hs h0)
        (mem_blocked.mpr ⟨mem_paths.mp ht, d, hd⟩))
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ first.card + later.card := card_union_le ..
    _ ≤ _ := Nat.add_le_add ((card_lift_le ..).trans
      (sum_le_size_mul F _ _ fun y _ => card_paths_le deg n y)) (card_lift_le ..)

theorem card_blocked_le {D : ℕ} (deg : ∀ v, G.degree v ≤ D) (n : ℕ) (x : V) (F : Finset V) :
    (blocked G n x F).card ≤ n * F.card * D^(n-1) := by
  classical
  induction n generalizing x with
  | zero => simp [blocked]
  | succ n ih =>
    calc
      _ ≤ _ := card_blocked_step deg n x F
      _ ≤ F.card * D^n + (G.neighborFinset x).card * (n * F.card * D^(n-1)) :=
        Nat.add_le_add_left (sum_le_size_mul _ _ _ fun y _ => ih y) _
      _ ≤ F.card * D^n + D * (n * F.card * D^(n-1)) := by
        gcongr
        simpa using deg x
      _ = _ := by cases n <;> simp [pow_succ]; ring

/-- Pass to a root with many short tails. There are at most `D` choices at each
prefix step, so removing a step only loses one power of `D`. -/
theorem dense_tail {D K : ℕ} (deg : ∀ v, G.degree v ≤ D) {n i : ℕ} (hi : i ≤ n)
    (x : V) (Y Z : Finset V) (hx : K * D^n < (good G (n+1) x Y Z).card) :
    ∃ r, K * D^i < (good G (i+1) r Y Z).card := by
  classical
  induction n generalizing x with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact ⟨x, hx⟩
  | succ n ih =>
    by_cases he : i = n+1
    · subst i; exact ⟨x, hx⟩
    have h : ∃ y ∈ G.neighborFinset x, K * D^n < (good G (n+1) y Y Z).card := by
      by_contra! hn
      have hle := (card_good_step (n+1) x Y Z).trans (sum_le_size_mul _ _ _ hn)
      have hd : (G.neighborFinset x).card ≤ D := by simpa using deg x
      have hle' := hle.trans (Nat.mul_le_mul_right _ hd)
      rw [pow_succ] at hx
      exact hx.not_ge (by simpa [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using hle')
    obtain ⟨y, _, hy⟩ := h
    exact ih (by omega) y hy

omit [DecidableRel G.Adj] in
/-- Each endpoint contributes `M` distinct paths: position one is internal for
`j ≥ 2`. A path that is not good hits `Z` after its start. -/
theorem rich_card_le {j M : ℕ} (hj : 2 ≤ j) (hx : x ∉ Z)
    (rich : ∀ y ∈ Y, RichPair G j M x y) :
    M * Y.card ≤ (good G j x Y Z).card + (blocked G j x Z).card := by
  classical
  choose p hp hdis using fun y : ↥Y => rich y.val y.property
  let f : ↥Y × Fin M → PFrame V j := fun e => p e.1 e.2
  have hf : Function.Injective f := by
    rintro ⟨y, a⟩ ⟨z, b⟩ h
    change p y a = p z b at h
    have hyz : y = z := Subtype.ext ((hp y a).2.2.symm.trans
      ((congrFun h (Fin.last j)).trans (hp z b).2.2))
    subst z
    have hab : a = b := by
      by_contra hn
      let d : Fin (j+1) := ⟨1, by omega⟩
      have hd : Internal d := ⟨Nat.zero_lt_one, by dsimp [d]; omega⟩
      exact hdis y a b hn d d hd hd (congrFun h d)
    subst b
    rfl
  have sub : univ.image f ⊆ good G j x Y Z ∪ blocked G j x Z := by
    intro q hq
    obtain ⟨⟨y, a⟩, _, rfl⟩ := mem_image.mp hq
    have hs := hp y a
    change p y a ∈ _
    by_cases hz : ∀ d, p y a d ∉ Z
    · exact mem_union_left _ (mem_good.mpr ⟨⟨hs.1, hs.2.1⟩, hs.2.2 ▸ y.property, hz⟩)
    · push Not at hz
      obtain ⟨d, hd⟩ := hz
      cases d using Fin.cases with
      | zero => exact (hx (hs.2.1 ▸ hd)).elim
      | succ d => exact mem_union_right _ (mem_blocked.mpr ⟨⟨hs.1, hs.2.1⟩, d, hd⟩)
  have h := (card_le_card sub).trans (card_union_le ..)
  simpa [card_image_of_injective _ hf, Nat.mul_comm] using h

end E571.BroomCount
