import Submission.CorridorDefs
import Submission.LightPaths

/-!
# Counting eligible corridors

All counts are of oriented vertex sequences. For a prescribed forbidden segment,
only the vertices *outside* the segment cost degree factors, including when the
segment lies strictly inside the walk. The union bound needs no closure or
symmetry of the forbidden families.
-/

namespace Erdos571.Corridor

open Finset SimpleGraph Function
open Erdos571.LightPaths

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Walks whose `j`-edge slice starting at `i` is in `B`. -/
noncomputable def sliceHits {l j : ℕ} (B : Finset (Seq V j)) (i : ℕ) (hij : i+j ≤ l) :
    Finset (Seq V l) := open Classical in
  (walks G l).filter fun p => slice p i j hij ∈ B

section Extension
variable [DecidableRel G.Adj] {D : ℕ}

/-- Delete the last vertex, when the prescribed slice lies in the prefix. -/
private theorem sliceHits_snoc_le (hmax : ∀ x, G.degree x ≤ D) {l j : ℕ}
    (B : Finset (Seq V j)) (i : ℕ) (hij : i+j ≤ l) :
    (sliceHits G (l := l+1) B i (by omega)).card ≤ (sliceHits G B i hij).card * D := by
  classical
  let P := sliceHits G B i hij
  let N (q : Seq V l) := G.neighborFinset (endpoint q)
  let f : Seq V l → V → Seq V (l+1) := @Fin.snoc (l+1) (fun _ => V)
  have hs : sliceHits G (l := l+1) B i (by omega) ⊆ extensions P N f := by
    intro p hp
    obtain ⟨hw, hb⟩ := mem_filter.mp hp
    obtain ⟨hw', hadj⟩ := (mem_walks_succ G).mp hw
    exact mem_extensions.mpr ⟨Fin.init p, mem_filter.mpr ⟨hw', hb⟩, endpoint p,
      (mem_neighborFinset ..).mpr hadj, Fin.snoc_init_self p⟩
  exact (card_le_card hs).trans (card_extensions_le P N (@Fin.snoc_injective2 (l+1) (fun _ => V))
    fun p _ => by simpa [N] using hmax (endpoint p))

/-- Delete the first vertex, shifting the prescribed starting position by one. -/
private theorem sliceHits_cons_le (hmax : ∀ x, G.degree x ≤ D) {l j : ℕ}
    (B : Finset (Seq V j)) (i : ℕ) (hij : i+j ≤ l) :
    (sliceHits G (l := l+1) B (i+1) (by omega)).card ≤ (sliceHits G B i hij).card * D := by
  classical
  let P := sliceHits G B i hij
  let N (q : Seq V l) := G.neighborFinset (q 0)
  let f (q : Seq V l) (a : V) : Seq V (l+1) := @Fin.cons (l+1) (fun _ => V) a q
  have hf : Injective2 f := fun {_ _ _ _} he => (Fin.cons_injective2 he).symm
  have hs : sliceHits G (l := l+1) B (i+1) (by omega) ⊆ extensions P N f := by
    intro p hp
    obtain ⟨hw, hb⟩ := mem_filter.mp hp
    have ht : Fin.tail p ∈ walks G l := (mem_walks G).mpr fun t => ((mem_walks G).mp hw) t.succ
    have he : slice (Fin.tail p) i j hij = slice p (i+1) j (by omega) := by
      funext t; apply congrArg p; apply Fin.ext
      change i + t.val + 1 = i + 1 + t.val; omega
    exact mem_extensions.mpr ⟨Fin.tail p, mem_filter.mpr ⟨ht, he ▸ hb⟩, p 0,
      (mem_neighborFinset ..).mpr (((mem_walks G).mp hw) 0).symm, Fin.cons_self_tail p⟩
  exact (card_le_card hs).trans (card_extensions_le P N hf
    fun p _ => by simpa [N] using hmax (p 0))

/-- A forbidden segment at a fixed position costs at most one factor `D` per
edge before it or after it. No path assumptions whatsoever are made on `B`. -/
theorem card_sliceHits_le (hmax : ∀ x, G.degree x ≤ D) {l j : ℕ}
    (B : Finset (Seq V j)) (i : ℕ) (hij : i+j ≤ l) :
    (sliceHits G B i hij).card ≤ B.card * D^(l-j) := by
  classical
  induction l using Nat.strong_induction_on generalizing i with
  | h l ih =>
    by_cases hlen : l = j
    · subst l
      obtain rfl : i = 0 := by omega
      rw [Nat.sub_self, pow_zero, mul_one]
      apply card_le_card
      intro p hp
      have he : slice p 0 j hij = p := by funext t; exact congrArg p (Fin.ext (Nat.zero_add _))
      exact he ▸ (mem_filter.mp hp).2
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      have hlen' : l.succ - j = (l-j)+1 := by omega
      rw [hlen', pow_succ, ← mul_assoc]
      cases i with
      | zero =>
        exact (sliceHits_snoc_le G hmax (l := l) B 0 (by omega)).trans
          (Nat.mul_le_mul_right _ (ih l (by omega) 0 (by omega)))
      | succ i =>
        exact (sliceHits_cons_le G hmax (l := l) B i (by omega)).trans
          (Nat.mul_le_mul_right _ (ih l (by omega) i (by omega)))

end Extension

/-- Walks discarded because some contiguous slice of length in `[2,q]` is bad. -/
noncomputable def sliceFaults (bad : (j : ℕ) → Finset (Seq V j)) (q l : ℕ) :
    Finset (Seq V l) := open Classical in
  (walks G l).filter fun p => ¬ Avoids bad q p

/-- Cell of the union bound indexed by the starting position and length. -/
private noncomputable def badCell (bad : (j : ℕ) → Finset (Seq V j)) (q l : ℕ)
    (t : Fin (l+1) × Fin (q+1)) : Finset (Seq V l) :=
  if h : 2 ≤ t.2.val ∧ t.1.val + t.2.val ≤ l then sliceHits G (bad t.2) t.1 h.2 else ∅

/-- Scaled union bound. `L` need not be positive, and there is no division.
In particular a threshold can be chosen independently of the size of the host. -/
theorem mul_card_sliceFaults_le [DecidableRel G.Adj] (bad : (j : ℕ) → Finset (Seq V j))
    {q l K d L : ℕ} (hmax : ∀ x, G.degree x ≤ K*d)
    (hbad : ∀ j, 2 ≤ j → j ≤ q → L*(bad j).card ≤ Fintype.card V * d^j) :
    L*(sliceFaults G bad q l).card ≤ ((l+1)*(q+1)*(K+1)^l) * (Fintype.card V*d^l) := by
  classical
  let A := badCell G bad q l
  have hsub : sliceFaults G bad q l ⊆ univ.biUnion A := by
    intro p hp
    obtain ⟨hw, hn⟩ := mem_filter.mp hp
    by_contra ho
    apply hn
    intro i j hij h2 hq hb
    apply ho
    apply mem_biUnion.mpr ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), mem_univ _, ?_⟩
    simp only [A, badCell, dif_pos (And.intro h2 hij)]
    exact mem_filter.mpr ⟨hw, hb⟩
  have hcell (t : Fin (l+1) × Fin (q+1)) : L*(A t).card ≤ (K+1)^l * (Fintype.card V*d^l) := by
    by_cases h : 2 ≤ t.2.val ∧ t.1.val + t.2.val ≤ l
    · let j := t.2.val
      have hj : j ≤ l := by dsimp [j]; omega
      have hq : j ≤ q := Nat.le_of_lt_succ t.2.isLt
      simp only [A, badCell, dif_pos h]
      calc
        L * _ ≤ L*((bad j).card * (K*d)^(l-j)) :=
          Nat.mul_le_mul_left _ (card_sliceHits_le G hmax (bad j) t.1 h.2)
        _ = (L*(bad j).card) * (K*d)^(l-j) := (Nat.mul_assoc ..).symm
        _ ≤ (Fintype.card V*d^j) * (K*d)^(l-j) := Nat.mul_le_mul_right _ (hbad j h.1 hq)
        _ = K^(l-j) * (Fintype.card V * (d^j * d^(l-j))) := by rw [mul_pow]; ring
        _ = K^(l-j) * (Fintype.card V * d^l) := by rw [← pow_add, show j+(l-j)=l by omega]
        _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.le_succ K) (l-j)).trans
          (Nat.pow_le_pow_right (Nat.succ_pos K) (Nat.sub_le ..)))
    · simp [A, badCell, h]
  calc
    _ ≤ L * (univ.biUnion A).card := Nat.mul_le_mul_left _ (card_le_card hsub)
    _ ≤ L * ∑ t, (A t).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ t, L*(A t).card := mul_sum ..
    _ ≤ ((l+1)*(q+1)) * ((K+1)^l * (Fintype.card V*d^l)) := by
      simpa [nsmul_eq_mul] using
        univ.sum_le_card_nsmul (fun t => L*(A t).card) _ (fun t _ => hcell t)
    _ = _ := by ac_rfl

/-- Every discarded walk has a repeated vertex or a forbidden slice. -/
theorem card_walks_le_eligible_add_faults (bad : (j : ℕ) → Finset (Seq V j)) (q l : ℕ) :
    (walks G l).card ≤ (eligible G bad q l).card + (collisions G l).card +
      (sliceFaults G bad q l).card := by
  classical
  have hs : walks G l ⊆ (eligible G bad q l ∪ collisions G l) ∪ sliceFaults G bad q l := by
    intro p hp
    by_cases hi : Injective p
    · by_cases ha : Avoids bad q p
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
          ⟨mem_univ _, (mem_walks G).mp hp, hi, ha⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, ha⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp, hi⟩))
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))

/-- Minimum degree threshold to budget a quarter of the walks for collisions. -/
def countDegreeThreshold (k K : ℕ) : ℕ := 4 * (k+3).choose 2 * K^(k+1)

/-- Rarity threshold to budget a quarter of the walks for all forbidden slices. -/
def countBadThreshold (k K : ℕ) : ℕ := 4 * ((k+3)*(k+1)*(K+1)^(k+2))

/-- At least half of `|V| d^(k+2)` oriented walks are injective and contain no
forbidden slice of any length `2 ≤ j ≤ k`. Both thresholds depend only on `k,K`. -/
theorem many_eligible [DecidableRel G.Adj] (bad : (j : ℕ) → Finset (Seq V j))
    {k K d L : ℕ} (_hk : 1 ≤ k) (hmin : ∀ x, d ≤ G.degree x) (hmax : ∀ x, G.degree x ≤ K*d)
    (hbad : ∀ j, 2 ≤ j → j ≤ k → L*(bad j).card ≤ Fintype.card V * d^j)
    (hd : countDegreeThreshold k K ≤ d) (hL : countBadThreshold k K ≤ L) :
    Fintype.card V * d^(k+2) ≤ 2 * (eligible G bad k (k+2)).card := by
  let n := Fintype.card V
  let C := (k+3)*(k+1)*(K+1)^(k+2)
  have hc : 4 * (collisions G (k+2)).card ≤ n*d^(k+2) := calc
    _ ≤ 4 * ((k+3).choose 2 * n * (K*d)^(k+1)) :=
      Nat.mul_le_mul_left _ (card_collisions_le G hmax (k+1))
    _ = countDegreeThreshold k K * (n*d^(k+1)) := by rw [countDegreeThreshold, mul_pow]; ring
    _ ≤ d * (n*d^(k+1)) := Nat.mul_le_mul_right _ hd
    _ = n * d^(k+2) := by rw [pow_succ d (k+1)]; ring
  have hb : L * (sliceFaults G bad k (k+2)).card ≤ C * (n*d^(k+2)) :=
    mul_card_sliceFaults_le G bad hmax hbad
  have hf : 4 * (sliceFaults G bad k (k+2)).card ≤ n*d^(k+2) := by
    apply Nat.le_of_mul_le_mul_left (c := C) _ (by dsimp [C]; positivity)
    calc
      _ = (4*C) * (sliceFaults G bad k (k+2)).card := by ring
      _ ≤ L * (sliceFaults G bad k (k+2)).card := Nat.mul_le_mul_right _ hL
      _ ≤ _ := hb
  have hw := (card_walks_ge G hmin (k+2)).trans (card_walks_le_eligible_add_faults G bad k (k+2))
  change n*d^(k+2) ≤ _ at hw ⊢
  omega

/-- A slice of an eligible walk is itself eligible up to its full length, provided
that length is at most the original avoidance cutoff. A subslice just adds offsets. -/
theorem eligible_slice_mem (bad : (j : ℕ) → Finset (Seq V j)) {q l i j : ℕ} {p : Seq V l}
    (hp : p ∈ eligible G bad q l) (hij : i+j ≤ l) (hjq : j ≤ q) :
    slice p i j hij ∈ eligible G bad j j := by
  classical
  obtain ⟨hw, hi, ha⟩ : IsWalk G p ∧ Injective p ∧ Avoids bad q p := (mem_filter.mp hp).2
  refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
  · intro t; exact hw ⟨i+t.val, by omega⟩
  · intro s t he
    exact Fin.ext (Nat.add_left_cancel (show i+s.val = i+t.val from congrArg Fin.val (hi he)))
  · intro a b hab h2 hbj
    have he : slice (slice p i j hij) a b hab = slice p (i+a) b (by omega) := by
      funext t; exact congrArg p (Fin.ext (Nat.add_assoc i a t.val).symm)
    rw [he]
    exact ha _ _ _ h2 (hbj.trans hjq)

/-- Bounds on *distinct* eligible paths at each short length bound the distinct
slices between the same pins in the family of long eligible corridors. -/
theorem sliceBound_eligible (bad : (j : ℕ) → Finset (Seq V j)) {k M : ℕ}
    (hpin : ∀ j, 1 ≤ j → j ≤ k → ∀ x y : V, (pin (eligible G bad j j) x y).card ≤ M) :
    SliceBound (eligible G bad k (k+2)) k M := by
  classical
  intro i j hij h1 hjk x y
  refine (card_le_card ?_).trans (hpin j h1 hjk x y)
  intro r hr
  obtain ⟨hr, hxy⟩ := mem_filter.mp hr
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
  exact mem_filter.mpr ⟨eligible_slice_mem G bad hp hij hjk, hxy⟩

end Erdos571.Corridor
