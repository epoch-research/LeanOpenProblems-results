import Submission.Stages
import Submission.ThinBasic

/-! Exceptional vertices are determined from the **joint** near/far job
before making paths. Charge its high degrees by the handshake inequality,
and the cumulative pool/bad vertices by reciprocal price summation. -/
namespace EG184.Batching

open Finset
variable {l b : ℕ}

/-- The two jobs of one effective index, before trimming. -/
def joint (a : Park l) (i : Fin l) : ES := a.layer (i,false) ∪ a.layer (i,true)

lemma joint_subset_all (a : Park l) (i : Fin l) : joint a i ⊆ a.all :=
  union_subset (subset_biUnion_of_mem _ (mem_univ (i,false))) (subset_biUnion_of_mem _ (mem_univ (i,true)))

lemma joint_union (a : Park l) : univ.biUnion (joint a) = a.all := by
  refine Subset.antisymm (biUnion_subset.mpr fun i _ => joint_subset_all a i) ?_
  intro e he; obtain ⟨⟨i,t⟩,_,h⟩ := mem_biUnion.mp he
  apply mem_biUnion.mpr; refine ⟨i,mem_univ _, ?_⟩
  cases t
  · exact mem_union_left _ h
  · exact mem_union_right _ h

variable {s : Scales l b} {m : Marks l} {a : Park l} {E : ES} {A : Block} {C K : ℕ}

lemma joint_dis (park : ParkOK s m a E A C K) : Set.univ.PairwiseDisjoint (joint a) := by
  intro i _ j _ hij
  have dij (t u : Bool) : Disjoint (a.layer (i,t)) (a.layer (j,u)) :=
    park.distinct (Set.mem_univ _) (Set.mem_univ _) (fun eq => hij (congrArg Prod.fst eq))
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨dij _ _, dij _ _⟩,
    disjoint_union_right.mpr ⟨dij _ _, dij _ _⟩⟩

lemma joint_size (park : ParkOK s m a E A C K) (i : Fin l) :
    (joint a i).card ≤ (C+1)*A.card*s.p i := calc
  _ ≤ _ := card_union_le ..
  _ ≤ C*A.card*s.p i + A.card*s.p i := Nat.add_le_add (park.sizeN i) (park.sizeF i)
  _ = _ := by ring

/-- Truncate strictly above the cap (after taking the union). -/
def heavy (A : Block) (H : ES) (p : ℕ) := A.filter (fun x => p^4 / 32 < (nb H x).card)

def cutSet (s : Scales l b) (m : Marks l) (a : Park l) (A : Block) (i : Fin l) : Block :=
  m.exc i ∪ heavy A (joint a i) (s.p i)

open scoped Classical in
noncomputable def deferred (H : ES) (X : Block) : ES := H.filter (Meets X)

noncomputable def ordinary (H : ES) (X : Block) : ES := H \ deferred H X

lemma deferred_sub (H : ES) (X : Block) : deferred H X ⊆ H := by classical exact filter_subset ..

lemma deferred_cover (H : ES) (X : Block) : Covers X (deferred H X) := by
  classical exact fun _ he => (mem_filter.mp he).2

lemma ordinary_sub (H : ES) (X : Block) : ordinary H X ⊆ H := sdiff_subset

lemma ordinary_avoids (H : ES) (X : Block) : Disjoint (verts (ordinary H X)) X := by
  classical
  apply disjoint_left.mpr; intro x hx hxX
  obtain ⟨e, he, hxe⟩ := mem_verts.mp hx
  obtain ⟨heH, hn⟩ := mem_sdiff.mp he
  exact hn (mem_filter.mpr ⟨heH, x, hxX, hxe⟩)

lemma ordinary_degree {H : ES} {X : Block} {p : ℕ} (hA : verts H ⊆ A) (hX : heavy A H p ⊆ X) :
    ∀ x ∈ verts (ordinary H X), (nb (ordinary H X) x).card ≤ p^4 / 32 := by
  intro x hx
  have hxA := hA (verts_mono (ordinary_sub H X) hx)
  have hxX := disjoint_left.mp (ordinary_avoids H X) hx
  have hdeg : (nb H x).card ≤ p^4 / 32 := le_of_not_gt (fun h => hxX (hX (mem_filter.mpr ⟨hxA,h⟩)))
  exact (card_le_card (show nb (ordinary H X) x ⊆ nb H x from
    fun _ hy => mem_nb.mpr (ordinary_sub H X (mem_nb.mp hy)))).trans hdeg

private lemma heavy_size (H : ES) (A : Block) (p B : ℕ) (hp : 0 < p) (hs : H.card ≤ B*p) :
    (heavy A H p).card*p^3 ≤ 64*B := by
  apply Nat.le_of_mul_le_mul_right (c := p) _ hp
  calc
    _ = (heavy A H p).card*p^4 := by ring
    _ = ∑ _ ∈ heavy A H p, p^4 := by simp
    _ ≤ ∑ x ∈ heavy A H p, 32*(nb H x).card := by
      apply sum_le_sum; intro x hx; have h : p^4 / 32 < (nb H x).card := (mem_filter.mp hx).2
      omega
    _ = 32*(∑ x ∈ heavy A H p, (nb H x).card) := (mul_sum ..).symm
    _ ≤ 32*(2*H.card) := Nat.mul_le_mul_left _ (Thin.degree_sum ..)
    _ ≤ 32*(2*(B*p)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    _ = (64*B)*p := by ring

private lemma exc_size (sep : ScaleSep) (hb : 64 ≤ b) (hm : MarkOK s m E A) (i : Fin l) :
    (m.exc i).card*(s.p i)^3 ≤ 4*A.card := by
  let w (j : Fin l) := (m.pool j ∪ m.bad j).card
  have hp (j : Fin l) : 0 < s.p j := (by omega : 0 < b).trans_le (s.low j)
  have dec (j k : Fin l) (hjk : j < k) : 2*(s.p k)^3 ≤ (s.p j)^3 := calc
    _ ≤ 2*(s.p k)^20 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hp k) (by decide))
    _ ≤ s.p j := sep s hb j k hjk
    _ ≤ _ := Nat.le_self_pow (by decide) _
  have hw (j : Fin l) : w j*(s.p j)^3 ≤ 2*A.card := calc
    _ ≤ ((m.pool j).card+(m.bad j).card)*(s.p j)^3 := Nat.mul_le_mul_right _ (card_union_le ..)
    _ = (m.pool j).card*(s.p j)^3 + (m.bad j).card*(s.p j)^3 := Nat.add_mul ..
    _ ≤ (m.pool j).card*(s.p j)^60 + (m.bad j).card*(s.p j)^4 := Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hp j) (by decide)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hp j) (by decide)))
    _ ≤ A.card+A.card := Nat.add_le_add (hm.poolSize j) (hm.badSize j)
    _ = _ := (two_mul _).symm
  calc
    _ ≤ (∑ j ∈ Iic i, w j)*(s.p i)^3 := Nat.mul_le_mul_right _ card_biUnion_le
    _ ≤ 2*(2*A.card) := Kernel.sum_inverse (Iic i) (fun j => (s.p j)^3) w _ _ dec (fun j _ => hw j) (by
      intro j hj; rcases (mem_Iic.mp hj).lt_or_eq with h | rfl
      · have := dec j i h; omega
      · exact le_rfl)
    _ = _ := by ring

lemma cutSet_sub (hm : MarkOK s m E A) (i : Fin l) : cutSet s m a A i ⊆ A :=
  union_subset (biUnion_subset.mpr (fun j _ => union_subset (hm.poolSub j) (hm.badSub j))) (filter_subset ..)

lemma cutSet_size (sep : ScaleSep) (hb : 64 ≤ b) (hm : MarkOK s m E A) (park : ParkOK s m a E A C K)
    (i : Fin l) : (cutSet s m a A i).card*(s.p i)^3 ≤ (1024*(C+1))*A.card := by
  have hp : 0 < s.p i := (by omega : 0 < b).trans_le (s.low i)
  calc
    _ ≤ ((m.exc i).card + (heavy A (joint a i) (s.p i)).card)*(s.p i)^3 := Nat.mul_le_mul_right _ (card_union_le ..)
    _ = _ := Nat.add_mul ..
    _ ≤ 4*A.card + 64*((C+1)*A.card) := Nat.add_le_add (exc_size sep hb hm i)
      (heavy_size _ _ _ _ hp (joint_size park i))
    _ ≤ _ := by nlinarith [Nat.zero_le (C*A.card)]

end EG184.Batching
