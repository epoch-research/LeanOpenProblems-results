import Submission.Proof.MaskFamily

/-! Closed H-balls of fixed radius and bounded H-degree. A ball is defined by
an actual walk of length at most r, including the length-zero walk. Disconnected
vertices do not enter. Duplicate balls are retained as separate indices and
charged honestly; the proof never assumes bounded H-component order.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset Fintype Cleanup
namespace MaskCleanup
universe u v z a
noncomputable section
open scoped Classical

/-- The genuine closed graph ball, not an open ball or a finite-distance
convention that incorrectly includes disconnected vertices. -/
def closedHBall {α : Type v} [Fintype α] (H : SimpleGraph α) (r : ℕ) (x : α) : Finset α :=
  univ.filter (fun y => ∃ p : H.Walk x y, p.length ≤ r)

@[simp] lemma mem_closedHBall {α : Type v} [Fintype α] (H : SimpleGraph α)
    (r : ℕ) (x y : α) : y ∈ closedHBall H r x ↔ ∃ p : H.Walk x y, p.length ≤ r := by
  simp [closedHBall]

lemma closedHBall_self {α : Type v} [Fintype α] (H : SimpleGraph α) (r : ℕ) (x : α) :
    x ∈ closedHBall H r x := (mem_closedHBall H r x x).mpr ⟨.nil,by simp⟩

lemma closedHBall_symm {α : Type v} [Fintype α] (H : SimpleGraph α)
    (r : ℕ) (x y : α) : y ∈ closedHBall H r x ↔ x ∈ closedHBall H r y := by
  simp only [mem_closedHBall]
  constructor <;> rintro ⟨p,hp⟩ <;> exact ⟨p.reverse,by simpa using hp⟩

@[simp] lemma closedHBall_zero {α : Type v} [Fintype α] (H : SimpleGraph α) (x : α) :
    closedHBall H 0 x = {x} := by
  ext y
  simp only [mem_closedHBall, mem_singleton]
  constructor
  · rintro ⟨p,hp⟩
    exact (SimpleGraph.Walk.eq_of_length_eq_zero (by omega : p.length = 0)).symm
  · rintro rfl
    exact ⟨.nil,by simp⟩

lemma closedHBall_succ {α : Type v} [Fintype α] (H : SimpleGraph α) (r : ℕ) (x : α) :
    closedHBall H (r+1) x = {x} ∪ (H.neighborFinset x).biUnion (closedHBall H r) := by
  ext y
  constructor
  · intro hy
    obtain ⟨p,hp⟩ := (mem_closedHBall H (r+1) x y).mp hy
    cases p with
    | nil => exact mem_union_left _ (mem_singleton_self _)
    | cons hx p =>
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,(H.mem_neighborFinset _ _).mpr hx,
        (mem_closedHBall H r _ _).mpr ⟨p,by simpa using hp⟩⟩)
  · intro hy
    rcases mem_union.mp hy with hy | hy
    · have he : y = x := mem_singleton.mp hy
      subst y
      exact closedHBall_self H (r+1) x
    · obtain ⟨z,hz,hy⟩ := mem_biUnion.mp hy
      obtain ⟨p,hp⟩ := (mem_closedHBall H r z y).mp hy
      exact (mem_closedHBall H (r+1) x y).mpr
        ⟨.cons ((H.mem_neighborFinset x z).mp hz) p,by simpa using hp⟩

/-- `1 + B + ... + B^r`, written as an explicit structural recursion. -/
def ballBound (B r : ℕ) : ℕ := Nat.rec 1 (fun _ k => 1+B*k) r

@[simp] lemma ballBound_zero (B : ℕ) : ballBound B 0 = 1 := rfl
@[simp] lemma ballBound_succ (B r : ℕ) : ballBound B (r+1) = 1+B*ballBound B r := rfl
lemma ballBound_pos (B r : ℕ) : 0 < ballBound B r := by
  cases r <;> simp

lemma ballBound_eq_sum (B r : ℕ) : ballBound B r = ∑ j ∈ range (r+1), B^j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ballBound_succ, ih, mul_sum]
    conv_rhs => rw [sum_range_succ']
    simp only [pow_zero, pow_succ']
    ac_rfl

/-- Radius and degree bound are fixed before n. Every component size is allowed. -/
theorem closedHBall_card {α : Type v} [Fintype α] (H : SimpleGraph α)
    (B : ℕ) (hB : ∀ x, H.degree x ≤ B) (r : ℕ) (x : α) :
    (closedHBall H r x).card ≤ ballBound B r := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [closedHBall_succ, ballBound_succ]
    calc
      _ ≤ ({x} : Finset α).card + ((H.neighborFinset x).biUnion (closedHBall H r)).card := card_union_le _ _
      _ ≤ 1 + ∑ y ∈ H.neighborFinset x, (closedHBall H r y).card := by
        simpa using Nat.add_le_add_left (card_biUnion_le (s := H.neighborFinset x) (t := closedHBall H r)) 1
      _ ≤ 1 + ∑ _y ∈ H.neighborFinset x, ballBound B r :=
        Nat.add_le_add_left (sum_le_sum (fun y _ => ih y)) 1
      _ = 1 + H.degree x * ballBound B r := by simp
      _ ≤ 1 + B * ballBound B r := Nat.add_le_add_left (Nat.mul_le_mul_right _ (hB x)) 1

/-- All closed balls plus all original singletons, indexed without deduplication.
Repeated equal supports count separately in the incidence cap. -/
def ballSupports {α : Type v} [Fintype α] (H : SimpleGraph α) (r : ℕ) : α ⊕ α → Finset α
  | .inl x => closedHBall H r x
  | .inr x => {x}

lemma ballSupports_size {α : Type v} [Fintype α] (H : SimpleGraph α)
    (B : ℕ) (hB : ∀ x, H.degree x ≤ B) (r : ℕ) (i : α ⊕ α) :
    (ballSupports H r i).card ≤ ballBound B r := by
  cases i with
  | inl x => exact closedHBall_card H B hB r x
  | inr x => simpa [ballSupports] using (Nat.succ_le_of_lt (ballBound_pos B r))

/-- Ball membership symmetry gives the honest incidence cap `K+1`, even
when many centers have the same ball. There is no hidden deduplication. -/
lemma ballSupports_incidence {α : Type v} [Fintype α] (H : SimpleGraph α)
    (B : ℕ) (hB : ∀ x, H.degree x ≤ B) (r : ℕ) (x : α) :
    (incidence (ballSupports H r) x).card ≤ ballBound B r + 1 := by
  have heq : incidence (ballSupports H r) x =
      (closedHBall H r x).map Function.Embedding.inl ∪ {Sum.inr x} := by
    ext i
    cases i with
    | inl y => simpa [incidence,ballSupports] using closedHBall_symm H r y x
    | inr y => simp [incidence,ballSupports,eq_comm]
  rw [heq]
  exact (card_union_le _ _).trans (by
    simpa using Nat.add_le_add_right (closedHBall_card H B hB r x) 1)

/-- **Natural bounded-ball endpoint.** For fixed certified finite patterns,
B,r,D>0 and ε>0, choose N BEFORE H, J, and the original finite carrier. One
actual spanning physical cut removes every occurrence on arbitrary subsets of
any of the original balls/singletons; intersecting-support blocks are empty.
H is frozen and unchanged. No assumption on H-components or on bad counts. -/
theorem bounded_ball_mask_cleanup {γ : Type z} (F : SimpleGraph γ)
    {τ : Type a} [Fintype τ] (P : τ → CertifiedMask.{u,z} F)
    (B r : ℕ) (D ε : ℝ) (hD : 0 < D) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (α : Type v) [Fintype α] (J H : SimpleGraph α),
      N ≤ Fintype.card α → H.maxDegree ≤ B →
      (J.maxDegree : ℝ) ≤ D * Real.sqrt (Fintype.card α) → F.Free J →
      ∃ C : Finset (Sym2 α), C ⊆ J.edgeFinset ∧
        (C.card : ℝ) ≤ ε * (Fintype.card α : ℝ) ^ (3/2 : ℝ) ∧
        J.deleteEdges C ≤ J ∧ (J.deleteEdges C).maxDegree ≤ J.maxDegree ∧
        (∀ x, J.degree x = 0 → (J.deleteEdges C).degree x = 0) ∧
        (∀ p i j, ¬ Occurs (J.deleteEdges C) (P p).mask
          (ballSupports H r i) (ballSupports H r j)) ∧
        (∀ i j, ¬ Disjoint (ballSupports H r i) (ballSupports H r j) →
          ∀ x ∈ ballSupports H r i, ∀ y ∈ ballSupports H r j,
            ¬ (J.deleteEdges C).Adj x y) := by
  obtain ⟨N,hN⟩ := finite_family_cleanup_with_intersections F P
    (ballBound B r) (ballBound B r+1) D ε hD hε
  refine ⟨N, ?_⟩
  intro α _ J H hn hB hd hf
  have hdegree : ∀ x, H.degree x ≤ B := fun x => (H.degree_le_maxDegree x).trans hB
  exact hN α (α ⊕ α) J (ballSupports H r) hn hd hf
    (ballSupports_size H B hdegree r) (ballSupports_incidence H B hdegree r)

end
end MaskCleanup
