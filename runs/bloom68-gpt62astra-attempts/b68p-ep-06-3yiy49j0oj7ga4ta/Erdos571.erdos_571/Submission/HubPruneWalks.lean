import Submission.HubBasic

/-! Counting ordered walks with prescribed entries. The exponent counts exactly the
edges outside the prescribed interval. These bounds also apply to any finset of
simple paths, and require only a maximum degree, not heredity or bipartiteness. -/

namespace Hub
open Finset
variable {V : Type}

/-- Restriction to a contiguous window preserves the walk condition. -/
theorem IsWalk.slice {G : SimpleGraph V} {n : ℕ} {p : Seq V n} (hw : IsWalk G p)
    (o j : ℕ) (h : o+j ≤ n) : IsWalk G (Hub.slice p o j h) := by
  intro i
  exact hw ⟨o + i.val, by omega⟩

/-- Walks read in reverse order are walks in the same undirected graph. -/
theorem IsWalk.rev {G : SimpleGraph V} {n : ℕ} {p : Seq V n} (hw : IsWalk G p) :
    IsWalk G (fun i => p i.rev) := by
  intro i
  simpa only [Fin.rev_castSucc, Fin.rev_succ] using (hw i.rev).symm

variable [Fintype V] (G : SimpleGraph V)

/-- All ordered `n`-edge walks beginning at `x` (vertices may repeat). -/
noncomputable def walksFrom (n : ℕ) (x : V) : Finset (Seq V n) :=
  open Classical in univ.filter fun p => p 0 = x ∧ IsWalk G p

@[simp] theorem mem_walksFrom {n : ℕ} {x : V} {p : Seq V n} :
    p ∈ walksFrom G n x ↔ p 0 = x ∧ IsWalk G p := by
  classical simp [walksFrom]

variable [DecidableRel G.Adj] {Δ : ℕ}

/-- A pinned initial vertex leaves at most `Δ ^ n` ordered walks of length `n`. -/
theorem card_walksFrom_le (hΔ : ∀ x, G.degree x ≤ Δ) (n : ℕ) (x : V) :
    (walksFrom G n x).card ≤ Δ ^ n := by
  classical
  induction n generalizing x with
  | zero =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro p hp q hq
    have he := ((mem_walksFrom G).mp hp).1.trans ((mem_walksFrom G).mp hq).1.symm
    funext i
    rwa [show i = 0 by apply Fin.ext; omega]
  | succ n ih =>
    let T (y : V) := (walksFrom G n y).image (Fin.cons (α := fun _ : Fin (n+2) => V) x)
    have sub : walksFrom G (n+1) x ⊆ (G.neighborFinset x).biUnion T := by
      intro p hp
      obtain ⟨hx,hw⟩ := (mem_walksFrom G).mp hp
      let q : Seq V n := Fin.tail p
      have hq : IsWalk G q := fun i => hw i.succ
      refine mem_biUnion.mpr ⟨q 0, (G.mem_neighborFinset _ _).mpr ?_,
        mem_image.mpr ⟨q, (mem_walksFrom G).mpr ⟨rfl,hq⟩, ?_⟩⟩
      · exact hx ▸ hw 0
      · rw [← hx]; exact Fin.cons_self_tail p
    calc
      _ ≤ _ := card_le_card sub
      _ ≤ (G.neighborFinset x).card * Δ^n := card_biUnion_le_card_mul _ _ _
        (fun y _ => (card_image_le ..).trans (ih y))
      _ ≤ _ := by simpa [pow_succ'] using Nat.mul_le_mul_right (Δ^n) (hΔ x)

/-- Pinned-start estimate for a finset of walks supplied by the caller. -/
theorem card_walks_pinned_start_le (hΔ : ∀ x, G.degree x ≤ Δ) {n : ℕ}
    (P : Finset (Seq V n)) (x : V) (hP : ∀ p ∈ P, IsWalk G p ∧ p 0 = x) :
    P.card ≤ Δ ^ n := by
  apply (card_le_card (t := walksFrom G n x) _).trans (card_walksFrom_le G hΔ n x)
  intro p hp
  exact (mem_walksFrom G).mpr (hP p hp).symm

/-- For a fixed ordered `j`-edge window at offset `o`, greedy extension costs
at most `Δ ^ (n-j)` in total, including when the window has length zero. -/
theorem card_walks_pinned_slice_le (hΔ : ∀ x, G.degree x ≤ Δ) {n j : ℕ}
    (o : ℕ) (h : o+j ≤ n) (q : Seq V j) (P : Finset (Seq V n))
    (hP : ∀ p ∈ P, IsWalk G p ∧ slice p o j h = q) :
    P.card ≤ Δ ^ (n-j) := by
  classical
  let r := n - (o+j)
  let left (p : Seq V n) : Seq V o := fun i => slice p 0 o (by omega) i.rev
  let right (p : Seq V n) : Seq V r := slice p (o+j) r (by dsimp [r]; omega)
  let f (p : Seq V n) := (left p, right p)
  have maps : Set.MapsTo f P (walksFrom G o (q 0) ×ˢ walksFrom G r (q (Fin.last _)) : Finset _) := by
    intro p hp
    obtain ⟨hw,he⟩ := hP p hp
    apply mem_product.mpr
    constructor
    · apply (mem_walksFrom G).mpr
      refine ⟨?_,(hw.slice 0 o (by omega)).rev⟩
      simpa [f, left, slice] using congrFun he 0
    · apply (mem_walksFrom G).mpr
      refine ⟨?_,hw.slice (o+j) r (by dsimp [r]; omega)⟩
      simpa [f, right, slice] using congrFun he (Fin.last _)
  have inj : (P : Set (Seq V n)).InjOn f := by
    intro p hp p' hp' he
    funext i
    by_cases h₁ : i.val ≤ o
    · let a : Fin (o+1) := ⟨i.val, by omega⟩
      have eq := congrFun (congrArg Prod.fst he) a.rev
      change slice p 0 o (by omega) a.rev.rev = slice p' 0 o (by omega) a.rev.rev at eq
      rw [Fin.rev_rev] at eq
      simpa only [slice, a, Nat.zero_add, Fin.eta] using eq
    by_cases h₂ : i.val ≤ o+j
    · let a : Fin (j+1) := ⟨i.val-o, by omega⟩
      have eq := congrFun ((hP p hp).2.trans (hP p' hp').2.symm) a
      simpa [slice,a,Nat.add_sub_of_le (by omega : o ≤ i.val)] using eq
    · let a : Fin (r+1) := ⟨i.val-(o+j), by dsimp [r]; omega⟩
      simpa [f,right,slice,a,Nat.add_sub_of_le (by omega : o+j ≤ i.val)] using
        congrFun (congrArg Prod.snd he) a
  calc
    _ ≤ _ := card_le_card_of_injOn f maps inj
    _ = _ := card_product ..
    _ ≤ Δ^o * Δ^r := Nat.mul_le_mul (card_walksFrom_le G hΔ ..) (card_walksFrom_le G hΔ ..)
    _ = _ := by rw [← pow_add, show o+r = n-j by dsimp [r]; omega]

/-- At one specified offset, the cost of *any* member of a set of windows
is bounded by the number of allowed windows times the exact extension bound. -/
theorem card_walks_slice_mem_le (hΔ : ∀ x, G.degree x ≤ Δ) {n j : ℕ}
    (o : ℕ) (h : o+j ≤ n) (B : Finset (Seq V j)) (P : Finset (Seq V n))
    (hP : ∀ p ∈ P, IsWalk G p ∧ slice p o j h ∈ B) :
    P.card ≤ B.card * Δ^(n-j) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun p => slice p o j h) (t := B)
    (fun p hp => (hP p hp).2)]
  apply B.sum_le_card_nsmul
  intro q _
  apply card_walks_pinned_slice_le G hΔ o h q
  intro p hp
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  exact ⟨(hP p hm).1,he⟩

/-- Pinning a single vertex at any specified position costs no more than a
pinned start, even when the walks can repeat that vertex. -/
theorem card_walks_pinned_vertex_le (hΔ : ∀ x, G.degree x ≤ Δ) {n : ℕ}
    (i : Fin (n+1)) (x : V) (P : Finset (Seq V n))
    (hP : ∀ p ∈ P, IsWalk G p ∧ p i = x) : P.card ≤ Δ^n := by
  apply card_walks_pinned_slice_le G hΔ (j := 0) i.val (by omega) (fun _ => x) P
  intro p hp
  refine ⟨(hP p hp).1,?_⟩
  funext a
  rw [show a = 0 by apply Fin.ext; omega]
  exact (hP p hp).2

end Hub
