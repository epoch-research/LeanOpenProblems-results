import Submission.Frame

/-! Conflict bounds for a family of paths with fixed anchors. -/

namespace E571.ExtractTools
open Finset
open scoped Classical

/-- Uniform bound for short subwords at each given offset and pair of ends. -/
def PieceBound {V : Type} {k : ℕ} (A : Finset (Word V (k+2))) (D : ℕ) : Prop :=
  ∀ (len offset : ℕ), 0 < len → len ≤ k → (h : offset+len ≤ k+2) → ∀ x y : V,
    ((A.image (fun p => piece p offset len h)).filter
      (fun w => w 0 = x ∧ w (Fin.last len) = y)).card ≤ D

/-- Position in the full path of a vertex in its middle `k`-step subpath. -/
def midPos {k : ℕ} (i : Fin (k+1)) : Fin ((k+2)+1) := i.succ.castSucc

def branches {V : Type} {k : ℕ} (p : Word V (k+2)) : V × V :=
  (p (midPos 0), p (midPos (Fin.last k)))

/-- Between paths colored by position, only equal-position internal hits can
conflict. Repeated branch pairs conflict even when `k = 1`. -/
def Conflict {V : Type} {k : ℕ} (p q : Word V (k+2)) : Prop :=
  branches p = branches q ∨ ∃ i : Fin (k+1),
    0 < i.val ∧ i.val < k ∧ p (midPos i) = q (midPos i)

theorem conflict_symm {V : Type} {k : ℕ} (p q : Word V (k+2)) (h : Conflict p q) :
    Conflict q p := by
  rcases h with h | ⟨i, hi, hi', he⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨i, hi, hi', he.symm⟩

/-- Bound the entire conflict neighborhood; the extra `1` in the coefficient
keeps subsequent constants positive without any assumption on `D`. -/
def packCost (k D : ℕ) : ℕ := D + (k+1)*(D*D) + 1

section
variable {V : Type} {k D : ℕ} {A B : Finset (Word V (k+2))}
    (hb : PieceBound A D) (hBA : B ⊆ A) {a b : V}
    (ha : ∀ p ∈ B, p 0 = a) (hz : ∀ p ∈ B, p (Fin.last (k+2)) = b)

include hb hBA ha hz

/-- The middle subword determines the full path after the anchors are fixed. -/
private theorem branches_le (hk : 0 < k) (xy : V × V) :
    (B.filter (fun p => branches p = xy)).card ≤ D := by
  let h : 1 + k ≤ k+2 := by omega
  let mid (p : Word V (k+2)) := piece p 1 k h
  let S := (A.image mid).filter fun w => w 0 = xy.1 ∧ w (Fin.last k) = xy.2
  have hS : S.card ≤ D := hb k 1 hk le_rfl h xy.1 xy.2
  refine (card_le_card_of_injOn mid ?_ ?_).trans hS
  · intro p hp; obtain ⟨hp, he⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_image_of_mem _ (hBA hp), ?_, ?_⟩
    · exact congrArg Prod.fst he
    · calc
        _ = (branches p).2 := congrArg p (Fin.ext (Nat.add_comm 1 k))
        _ = _ := congrArg Prod.snd he
  · intro p hp q hq he
    have hpB := (mem_filter.mp hp).1; have hqB := (mem_filter.mp hq).1
    funext i
    by_cases h0 : i.val = 0
    · rw [show i = 0 from Fin.ext h0]; exact (ha p hpB).trans (ha q hqB).symm
    by_cases hend : i.val = k+2
    · rw [show i = Fin.last (k+2) from Fin.ext hend]; exact (hz p hpB).trans (hz q hqB).symm
    have ht : i.val-1 < k+1 := by have := i.isLt; omega
    have hadd : 1 + (i.val-1) = i.val := by omega
    simpa [mid, piece, hadd] using congrFun he (⟨i.val-1, ht⟩ : Fin (k+1))

/-- A visit at full-path position `t ∈ [2,k]` gives two short pieces with fixed
ends. There are at most `D` distinct choices for each, and the pair is injective. -/
private theorem through_le (t : Fin ((k+2)+1)) (ht : 2 ≤ t.val) (ht' : t.val ≤ k) (v : V) :
    (B.filter (fun p => p t = v)).card ≤ D * D := by
  have hl : 0+t.val ≤ k+2 := by omega
  have hr : t.val+(k+2-t.val) ≤ k+2 := by omega
  have he : t.val+(k+2-t.val) = k+2 := by omega
  let left (p : Word V (k+2)) := piece p 0 t.val hl
  let right (p : Word V (k+2)) := piece p t.val (k+2-t.val) hr
  let S := (A.image left).filter fun q => q 0 = a ∧ q (Fin.last t.val) = v
  let T := (A.image right).filter fun q => q 0 = v ∧ q (Fin.last (k+2-t.val)) = b
  have hS : S.card ≤ D := hb t.val 0 (by omega) ht' hl a v
  have hT : T.card ≤ D := hb (k+2-t.val) t.val (by omega) (by omega) hr v b
  calc
    _ ≤ (S ×ˢ T).card := by
      refine card_le_card_of_injOn (fun p => (left p, right p)) ?_ ?_
      · intro p hp; obtain ⟨hp, hv⟩ := mem_filter.mp hp
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ (hBA hp), ha p hp, ?_⟩,
          mem_filter.mpr ⟨mem_image_of_mem _ (hBA hp), ?_, ?_⟩⟩
        · simpa [left, piece] using hv
        · simpa [right, piece] using hv
        · simpa [right, piece, he, Fin.last] using hz p hp
      · intro p _ q _ hpq; funext i
        by_cases h : i.val ≤ t.val
        · have heq := congrFun (congrArg Prod.fst hpq) (⟨i.val, by omega⟩ : Fin (t.val+1))
          simpa [left, piece] using heq
        · have hadd : t.val + (i.val-t.val) = i.val := by omega
          have heq := congrFun (congrArg Prod.snd hpq)
            (⟨i.val-t.val, by have := i.isLt; omega⟩ : Fin ((k+2-t.val)+1))
          simpa [right, piece, hadd] using heq
    _ = S.card*T.card := card_product ..
    _ ≤ _ := Nat.mul_le_mul hS hT


theorem conflict_bound (hk : 0 < k) (p : Word V (k+2)) :
    (B.filter (Conflict p)).card ≤ packCost k D := by
  let I := univ.filter fun i : Fin (k+1) => 0 < i.val ∧ i.val < k
  let N (i : Fin (k+1)) := B.filter fun q => q (midPos i) = p (midPos i)
  let E := B.filter fun q => branches q = branches p
  have hcov : B.filter (Conflict p) ⊆ E ∪ I.biUnion N := by
    intro q hq; obtain ⟨hq, hconf⟩ := mem_filter.mp hq
    rcases hconf with he | ⟨i, hi, hi', he⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hq, he.symm⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi, hi'⟩,
        mem_filter.mpr ⟨hq, he.symm⟩⟩)
  have hE := branches_le hb hBA ha hz hk (branches p)
  have hI : I.card ≤ k+1 := by simpa only [card_univ, Fintype.card_fin] using (card_filter_le _ _ : I.card ≤ univ.card)
  have hN (i : Fin (k+1)) (hi : i ∈ I) : (N i).card ≤ D*D := by
    obtain ⟨_, hi, hi'⟩ := mem_filter.mp hi
    apply through_le hb hBA ha hz
    · change 2 ≤ i.val+1; omega
    · change i.val+1 ≤ k; omega
  calc
    _ ≤ E.card + (I.biUnion N).card := (card_le_card hcov).trans (card_union_le ..)
    _ ≤ D + I.card*(D*D) := Nat.add_le_add hE (card_biUnion_le_card_mul I N _ hN)
    _ ≤ D + (k+1)*(D*D) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hI) D
    _ ≤ _ := Nat.le_succ _

end
end E571.ExtractTools
