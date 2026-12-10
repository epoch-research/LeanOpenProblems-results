import Submission.TuranTheta.Moments

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Cyclic coordinates for two walks with common endpoints. The argument `l`
is one less than the half-length; in particular the index group is nonempty. -/
namespace TuranTheta
open Finset SimpleGraph
open scoped Fin.NatCast
variable {V : Type*} {G : SimpleGraph V}

abbrev Idx (l : ℕ) := Fin ((l+1)+(l+1))

lemma idx_val {l i : ℕ} (hi : i < (l+1)+(l+1)) : ((i : Idx l) : ℕ) = i := by
  rw [Fin.val_natCast, Nat.mod_eq_of_lt hi]
lemma idx_neg_val {l i : ℕ} (h₀ : 0 < i) (hi : i < (l+1)+(l+1)) :
    (-(i : Idx l)).val = (l+1)+(l+1)-i := by
  have hne : (i : Idx l) ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [idx_val hi] at this; omega
  rw [Fin.val_neg, if_neg hne, idx_val hi]

lemma idx_edges {l : ℕ} (a : Idx l) : ∃ i : Fin (l+1),
    a = (i.val : Idx l) ∨ a = -((i.val+1 : ℕ) : Idx l) := by
  by_cases h : a.val < l+1
  · exact ⟨⟨a.val,h⟩,Or.inl (Fin.ext (idx_val a.isLt).symm)⟩
  let i : Fin (l+1) := ⟨(l+1)+(l+1)-a.val-1, by have := a.isLt; omega⟩
  refine ⟨i, Or.inr (Fin.ext ?_)⟩; rw [idx_neg_val (by omega) (by dsimp [i]; omega)]
  dsimp [i]; have := a.isLt; omega

lemma idx_positions {l : ℕ} (a : Idx l) : ∃ i ≤ l+1, a = (i : Idx l) ∨ a = -(i : Idx l) := by
  obtain ⟨i,h | h⟩ := idx_edges a
  · exact ⟨i,by omega,Or.inl h⟩
  · exact ⟨i.val+1,by omega,Or.inr h⟩

abbrev Cyc (G : SimpleGraph V) (l : ℕ) := {f : Idx l → V // ∀ a, G.Adj (f a) (f (a+1))}

/-- Following the first walk forward and the second in reverse. -/
def pairFn {l : ℕ} {x y : V} (p q : W G (l+1) x y) (a : Idx l) : V :=
  if a.val ≤ l+1 then p.val.getVert a.val else q.val.getVert ((l+1)+(l+1)-a.val)

lemma pair_front {l : ℕ} {x y : V} (p q : W G (l+1) x y) {i : ℕ} (hi : i ≤ l+1) :
    pairFn p q (i : Idx l) = p.val.getVert i := by simp [pairFn, idx_val (by omega : i < (l+1)+(l+1)), hi]
lemma pair_back {l : ℕ} {x y : V} (p q : W G (l+1) x y) {i : ℕ} (hi : i ≤ l+1) :
    pairFn p q (-(i : Idx l)) = q.val.getVert i := by
  rcases Nat.eq_zero_or_pos i with rfl | hp
  · simp [pairFn]
  rw [pairFn, idx_neg_val hp (by omega)]; split <;> rename_i h
  · have h₁ : (l+1)+(l+1)-i = l+1 := by omega
    rw [h₁, p.val.getVert_of_length_le p.prop.le, q.val.getVert_of_length_le (by rw [q.prop]; omega)]
  · congr 1; omega

def pairCyc {l : ℕ} {x y : V} (p q : W G (l+1) x y) : Cyc G l := ⟨pairFn p q,by
  intro a; obtain ⟨i,rfl | rfl⟩ := idx_edges a
  · rw [← Nat.cast_add_one, pair_front _ _ (by omega), pair_front _ _ (by omega)]
    exact p.val.adj_getVert_succ (by rw [p.prop]; exact i.isLt)
  · have h : -((i.val+1 : ℕ) : Idx l)+1 = -(i.val : Idx l) := by push_cast; abel
    rw [h, pair_back _ _ (by omega), pair_back _ _ (by omega)]
    exact (q.val.adj_getVert_succ (by rw [q.prop]; exact i.isLt)).symm⟩

/-- Make a mathlib walk from a stretch of an indexed itinerary. -/
def seqWalk (m : ℕ) (f : ℕ → V) (h : ∀ i < m, G.Adj (f i) (f (i+1))) : G.Walk (f 0) (f m) :=
  match m with
  | 0 => .nil
  | m+1 => .cons (h 0 (by omega)) (seqWalk m (fun i ↦ f (i+1)) (fun i hi ↦ h _ (by omega)))

@[simp] lemma length_seqWalk (m : ℕ) (f : ℕ → V) (h) : (seqWalk (G := G) m f h).length = m := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [seqWalk, Walk.length_cons, ih]
lemma vert_seqWalk (m : ℕ) (f : ℕ → V) (h) (i : ℕ) (hi : i ≤ m) :
    (seqWalk (G := G) m f h).getVert i = f i := by
  induction m generalizing f i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ m ih => cases i with
    | zero => rfl
    | succ i => exact ih _ _ _ (by omega)

/-- The two half-walks retain all cyclic coordinates (including their basepoint). -/
lemma pair_encode_inj {l : ℕ} : Function.Injective (fun p : (xy : V × V) ×
    (W G (l+1) xy.1 xy.2 × W G (l+1) xy.1 xy.2) ↦ pairCyc p.2.1 p.2.2) := by
  rintro ⟨⟨x,y⟩,p,q⟩ ⟨⟨x',y'⟩,p',q'⟩ h
  have he (a : Idx l) := congrArg (fun f : Cyc G l ↦ f.val a) h
  change ∀ a : Idx l, pairFn p q a = pairFn p' q' a at he
  have hx := he (0:ℕ); simp only [pair_front _ _ (Nat.zero_le _), Walk.getVert_zero] at hx; subst x'
  have hy := he (l+1:ℕ); simp only [pair_front _ _ le_rfl, p.val.getVert_of_length_le p.prop.le,
    p'.val.getVert_of_length_le p'.prop.le] at hy; subst y'
  have ep : p = p' := by
    apply Subtype.ext; apply Walk.ext_getVert_le_length (p.prop.trans p'.prop.symm)
    intro i hi; rw [p.prop] at hi; simpa only [pair_front _ _ hi] using he (i:Idx l)
  have eq : q = q' := by
    apply Subtype.ext; apply Walk.ext_getVert_le_length (q.prop.trans q'.prop.symm)
    intro i hi; rw [q.prop] at hi; simpa only [pair_back _ _ hi] using he (-(i:Idx l))
  rw [ep,eq]

end TuranTheta
