import Submission.ChildSampling

/-! # The finite partition of the child union

Colors are reused across children, but a bucket is made within *one* child.
Empty classes are omitted. This preserves the full union and leaves at most
`m` members per child, without any lower-tail estimate for individual classes.
-/
namespace EG.Child
noncomputable section
open Finset
variable {V : Type*} [DecidableEq V] {m : ℕ}

/-- All nonempty singleton-color samples of one child. -/
def classes (K : Finset V) (ω : V → Fin m) : Finset (Finset V) :=
  (univ.image fun i : Fin m => Random.sample K {i} ω).filter Finset.Nonempty

theorem classes_card (K : Finset V) (ω : V → Fin m) : (classes K ω).card ≤ m :=
  (card_filter_le ..).trans (card_image_le.trans_eq (by simp))

def buckets (kids : Finset (Finset V)) (ω : V → Fin m) : Finset (Finset V) := kids.biUnion (classes · ω)

theorem mem_buckets {kids : Finset (Finset V)} {ω : V → Fin m} {Q : Finset V} :
    Q ∈ buckets kids ω ↔ Q.Nonempty ∧ ∃ K ∈ kids, ∃ i, Random.sample K {i} ω = Q := by
  constructor
  · intro h; obtain ⟨K,hK,hQ⟩ := mem_biUnion.mp h
    obtain ⟨hj,hn⟩ := mem_filter.mp hQ
    obtain ⟨i,_,hi⟩ := mem_image.mp hj
    exact ⟨hn,K,hK,i,hi⟩
  · rintro ⟨hn,K,hK,i,rfl⟩
    exact mem_biUnion.mpr ⟨K,hK,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),hn⟩⟩

/-- Omitting empty buckets does not discard a single vertex. -/
theorem buckets_union (kids : Finset (Finset V)) (ω : V → Fin m) :
    (buckets kids ω).biUnion id = kids.biUnion id := by
  ext x; constructor
  · intro hx; obtain ⟨Q,hQ,hx⟩ := mem_biUnion.mp hx
    obtain ⟨_,K,hK,i,rfl⟩ := mem_buckets.mp hQ
    exact mem_biUnion.mpr ⟨K,hK,(Random.mem_sample.mp hx).1⟩
  · intro hx; obtain ⟨K,hK,hx⟩ := mem_biUnion.mp hx
    have hm : x ∈ Random.sample K {ω x} ω := Random.mem_sample.mpr ⟨hx,mem_singleton_self _⟩
    exact mem_biUnion.mpr ⟨_,mem_buckets.mpr ⟨⟨x,hm⟩,K,hK,ω x,rfl⟩,hm⟩

theorem buckets_disj (kids : Finset (Finset V)) (ω : V → Fin m) (hd : (kids : Set (Finset V)).PairwiseDisjoint id) :
    (buckets kids ω : Set (Finset V)).PairwiseDisjoint id := by
  intro Q hQ P hP ne
  obtain ⟨_,K,hK,i,rfl⟩ := mem_buckets.mp hQ
  obtain ⟨_,M,hM,j,rfl⟩ := mem_buckets.mp hP
  apply disjoint_left.mpr; intro x hx hx'
  obtain ⟨hxK,hi⟩ := Random.mem_sample.mp hx
  obtain ⟨hxM,hj⟩ := Random.mem_sample.mp hx'
  have eq := hd.elim hK hM (fun h => disjoint_left.mp h hxK hxM)
  have eq' := (mem_singleton.mp hi).symm.trans (mem_singleton.mp hj)
  exact ne (by rw [eq,eq'])

/-- The factor two is charged on aggregate in each child; singleton buckets
cause no problem. -/
theorem buckets_few (kids : Finset (Finset V)) (ω : V → Fin m) (hd : (kids : Set (Finset V)).PairwiseDisjoint id)
    (hmin : ∀ K ∈ kids, 2*m ≤ K.card) : 2*(buckets kids ω).card ≤ ((buckets kids ω).biUnion id).card := by
  have hcount : (buckets kids ω).card ≤ (indices kids m).card := calc
    _ ≤ ∑ K ∈ kids, (classes K ω).card := card_biUnion_le
    _ ≤ ∑ _K ∈ kids, m := sum_le_sum fun K _ => classes_card K ω
    _ = _ := by simp [indices]
  rw [buckets_union]; exact (Nat.mul_le_mul_left _ hcount).trans (indices_few kids m hd hmin)

end
end EG.Child
