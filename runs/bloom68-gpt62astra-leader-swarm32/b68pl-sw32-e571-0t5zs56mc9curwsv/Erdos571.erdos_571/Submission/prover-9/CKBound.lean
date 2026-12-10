import Submission.CKPath

/-! # Avoiding forbidden vertices with an overloaded window fiber
A path through one specified vertex at one internal position is determined by its
prefix and suffix. A bound `L` on all shorter endpoint fibers then gives at most
`L²` such paths. The union bound over positions and forbidden vertices gives an
avoidance oracle. -/

open Finset
open scoped Classical
namespace Erdos571.CK
variable {V : Type*} [Fintype V] {j : ℕ}

/-- Splitting at position `i` is faithful on words. -/
private theorem split_ext {p q : Word V j} (i : Fin (j+1))
    (hl : cut p 0 i.val (by omega) = cut q 0 i.val (by omega))
    (hr : cut p i.val (j-i.val) (by omega) = cut q i.val (j-i.val) (by omega)) : p = q := by
  funext k
  by_cases hk : k.val ≤ i.val
  · simpa [cut] using congrFun hl ⟨k.val,by omega⟩
  · have he := congrFun hr ⟨k.val-i.val,by omega⟩
    simpa [cut, Nat.add_sub_of_le (le_of_not_ge hk)] using he

/-- A fixed internal position and fixed vertex have at most `L*L` realizations
over common endpoints. -/
theorem card_through_at_le {L : ℕ} (Q : Finset (Word V j)) (x y z : V)
    (hwin : ∀ k, 0 < k → k < j → ∀ u v, (between (windows Q k) u v).card ≤ L)
    (i : Fin (j+1)) (hi₀ : 0 < i.val) (hij : i.val < j) :
    ((between Q x y).filter fun p => p i = z).card ≤ L * L := by
  classical
  let P := (between Q x y).filter fun p => p i = z
  let A := between (windows Q i.val) x z
  let B := between (windows Q (j-i.val)) z y
  let pack (p : Word V j) : Word V i.val × Word V (j-i.val) :=
    (cut p 0 i.val (by omega), cut p i.val (j-i.val) (by omega))
  have hm : Set.MapsTo pack P (↑(A ×ˢ B)) := by
    intro p hp
    obtain ⟨hp,hz⟩ := mem_filter.mp hp
    obtain ⟨hpQ,hx,hy⟩ := mem_between.mp hp
    refine mem_product.mpr ⟨mem_between.mpr ⟨mem_windows.mpr ⟨p,hpQ,0,by omega,rfl⟩,?_,?_⟩,
                            mem_between.mpr ⟨mem_windows.mpr ⟨p,hpQ,i.val,by omega,rfl⟩,?_,?_⟩⟩
    · exact hx
    · simpa [pack,cut,Fin.last] using hz
    · change p ⟨i.val+0,_⟩ = z
      simpa using hz
    · change p ⟨i.val+(j-i.val),_⟩ = y
      simpa [Nat.add_sub_of_le hij.le,Fin.last] using hy
  have hinj : Set.InjOn pack P := fun p _ q _ h => split_ext i (congrArg Prod.fst h) (congrArg Prod.snd h)
  calc
    _ = P.card := rfl
    _ ≤ (A ×ˢ B).card := card_le_card_of_injOn pack hm hinj
    _ = A.card * B.card := card_product _ _
    _ ≤ L * L := Nat.mul_le_mul (hwin _ hi₀ hij _ _) (hwin _ (by omega) (by omega) _ _)

/-- Count all common-endpoint paths whose internal vertices meet a forbidden set. -/
theorem card_inner_hit_le {L : ℕ} (Q : Finset (Word V j)) (x y : V)
    (hwin : ∀ k, 0 < k → k < j → ∀ u v, (between (windows Q k) u v).card ≤ L)
    (F : Finset V) :
    ((between Q x y).filter fun p => ¬ Disjoint (inner p) F).card ≤ F.card * ((j+1)*(L*L)) := by
  classical
  let fibers (z : V) (i : Fin (j+1)) : Finset (Word V j) :=
    if 0 < i.val ∧ i.val < j then (between Q x y).filter (fun p => p i = z) else ∅
  have h : (between Q x y).filter (fun p => ¬ Disjoint (inner p) F) ⊆
      F.biUnion fun z => univ.biUnion (fibers z) := by
    intro p hp
    obtain ⟨hp,hh⟩ := mem_filter.mp hp
    obtain ⟨z,hzi,hzF⟩ := not_disjoint_iff.mp hh
    obtain ⟨i,hi₀,hij,hi⟩ := mem_inner.mp hzi
    exact mem_biUnion.mpr ⟨z,hzF,mem_biUnion.mpr ⟨i, mem_univ i, by simp only [fibers,if_pos (And.intro hi₀ hij)]; exact mem_filter.mpr ⟨hp,hi⟩⟩⟩
  apply (card_le_card h).trans
  apply card_biUnion_le_card_mul
  intro z _
  have hh (i : Fin (j+1)) (_ : i ∈ (univ : Finset _)) : (fibers z i).card ≤ L * L := by
    unfold fibers
    split
    · rename_i h; exact card_through_at_le Q x y z hwin _ h.1 h.2
    · simp
  simpa only [card_univ,Fintype.card_fin] using card_biUnion_le_card_mul univ (fibers z) (L * L) hh

/-- If a fiber is larger than the number that can be hit by `M` forbidden vertices,
it realizes every required avoidance. -/
theorem avoid_inner_of_many {L M : ℕ} (Q : Finset (Word V j)) (x y : V)
    (hwin : ∀ k, 0 < k → k < j → ∀ u v, (between (windows Q k) u v).card ≤ L)
    (hm : M * ((j+1)*(L*L)) < (between Q x y).card) :
    ∀ F : Finset V, F.card ≤ M → ∃ q ∈ between Q x y, Disjoint (inner q) F := by
  classical
  intro F hF
  have h := (card_inner_hit_le Q x y hwin F).trans (Nat.mul_le_mul_right _ hF)
  by_contra! hn
  rw [filter_true_of_mem hn] at h
  exact hm.not_ge h
end Erdos571.CK
