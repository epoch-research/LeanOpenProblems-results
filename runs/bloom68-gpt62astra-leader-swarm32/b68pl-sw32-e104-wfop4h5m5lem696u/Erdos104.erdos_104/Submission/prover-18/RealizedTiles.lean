import Submission.MarkTiles

/-! Output-roster version: it suffices to count realized block names and
visited pairs, not the cardinality of either formal tag type. -/

namespace Erdos104.BlockTiles.Marks
noncomputable section
open Finset
variable {E A B C U W : Type*} [Fintype E] [Fintype A] [Fintype B] [Fintype C]

/-- Both wandering rosters and the common static roster use original labels,
not block tags. The same actual mark index supplies all three flag values. -/
structure Repeated (M : Marks E A B C U W) (t k T d : ℕ) where
  fixedC : Finset C
  rosterA : Fin t → Finset A
  rosterB : Fin t → Finset B
  retained : Fin t → Finset E
  disjointA : Pairwise fun i i' => Disjoint (rosterA i) (rosterA i')
  disjointB : Pairwise fun i i' => Disjoint (rosterB i) (rosterB i')
  sizeA : ∀ i, (rosterA i).card ≤ T*d*k
  sizeB : ∀ i, (rosterB i).card ≤ k
  sizeC : fixedC.card ≤ k
  upper : ∀ i, (retained i).card ≤ d*k^2
  lower : ∀ i, k^2 ≤ T*(retained i).card
  flag : ∀ i, ∀ e ∈ retained i, M.owner e ∈ rosterA i ∧ M.left e ∈ rosterB i ∧ M.right e ∈ fixedC

variable (M : Marks E A B C U W)

def actual : Marks E A B C (Set.range M.leftTag) (Set.range M.rightTag) :=
  ⟨M.owner,M.left,M.right,Set.rangeFactorization M.leftTag,Set.rangeFactorization M.rightTag⟩

omit [Fintype A] [Fintype B] [Fintype C] in
theorem actual_visits (a) : (M.actual.visited a).card = (M.visited a).card := by
  classical
  let f (z : Set.range M.leftTag × Set.range M.rightTag) : U × W := (z.1,z.2)
  have hi : Function.Injective f := fun i j h => Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
  rw [← card_image_of_injective _ hi]
  congr 1; ext z; rw [mem_image,mem_visited]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨e,he,rfl⟩ := (M.actual.mem_visited a y).mp hy
    exact ⟨e,he,rfl⟩
  · rintro ⟨e,he,rfl⟩
    exact ⟨M.actual.bucket e, (M.actual.mem_visited ..).mpr ⟨e,he,rfl⟩,rfl⟩

omit [Fintype A] [Fintype E] [Fintype C] in
theorem actual_leftPool (u : Set.range M.leftTag) : M.actual.leftPool u = M.leftPool u.val := by
  ext b; simp only [leftPool, mem_satisfying]; exact Subtype.ext_iff

omit [Fintype A] [Fintype E] [Fintype B] in
theorem actual_rightPool (w : Set.range M.rightTag) : M.actual.rightPool w = M.rightPool w.val := by
  ext c; simp only [rightPool, mem_satisfying]; exact Subtype.ext_iff

def labels {X Y : Type*} [Fintype X] (f : X → Y) : Finset Y := by classical exact univ.image f

theorem actual_card {X Y : Type*} [Fintype X] (f : X → Y) [Fintype (Set.range f)] :
    Fintype.card (Set.range f) = (labels f).card := by
  classical
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card', Set.toFinset_range]
  rfl

/-- The usual partition bound `c*(n/k+1)` yields the scaled bound needed in
BlockTiles with no divisibility convention. -/
theorem scaled {x n k c : ℕ} (hn : k ≤ n) (h : x ≤ c*(n/k + 1)) : x*k ≤ (2*c)*n := by
  have hd : (n/k+1)*k ≤ 2*n := by rw [add_mul,one_mul]; linarith [Nat.div_mul_le_self n k]
  exact (Nat.mul_le_mul_right k h).trans (by rw [mul_assoc]; nlinarith only [Nat.mul_le_mul_left c hd])

/-- Fully normalized partition input, as delivered by a geometric cutting. -/
structure BlockCount (n k c d j : ℕ) : Prop where
  ownerCount : Fintype.card A ≤ n
  leftCount : (labels M.leftTag).card ≤ c*(n/k+1)
  rightCount : (labels M.rightTag).card ≤ c*(n/k+1)
  leftSize : ∀ u, (M.leftPool u).card ≤ k
  rightSize : ∀ w, (M.rightPool w).card ≤ k
  visits : ∀ a, (M.visited a).card ≤ c*(n/k+1)
  leftRight : ∀ b c, (satisfying fun e => M.left e=b ∧ M.right e=c).card ≤ d
  ownerRight : ∀ a c, (satisfying fun e => M.owner e=a ∧ M.right e=c).card ≤ d
  density : n^2 ≤ j * Fintype.card E

variable {M} {n k c d j : ℕ}

/-- For fixed scale `k` and requested repetition `t`, sufficiently many marks
in a large diagram yield `t` disjoint actual tiles over the same literal C-sites.
Neither tag type need be finite, only the two realized tag sets. -/
theorem BlockCount.repeated (D : M.BlockCount n k c d j) (hk : 0 < k) (hn : k ≤ n) (t : ℕ)
    (hlarge : 2*j*d*k*(2*c)*(t * degree (threshold (2*c) j) d k) < n) :
    Nonempty (M.Repeated t k (threshold (2*c) j) d) := by
  classical
  have H : M.actual.Input n k (2*c) d j := {
    ownerCount := D.ownerCount
    leftCount := by rw [actual_card]; exact scaled hn D.leftCount
    rightCount := by rw [actual_card]; exact scaled hn D.rightCount
    leftSize := fun u => M.actual_leftPool u ▸ D.leftSize u.val
    rightSize := fun w => M.actual_rightPool w ▸ D.rightSize w.val
    visits := fun a => M.actual_visits a ▸ scaled hn (D.visits a)
    leftRight := D.leftRight
    ownerRight := D.ownerRight
    density := D.density
  }
  obtain ⟨R⟩ := H.tiles hk t hlarge
  let f := (R.blocks.equivFinOfCardEq R.card_blocks).symm
  have hf {i j} (h : i ≠ j) : (f i).val ≠ (f j).val := fun he => h (f.injective (Subtype.ext he))
  exact ⟨⟨M.actual.rightPool R.w,fun i => R.asites (f i),fun i => M.actual.leftPool (f i),
    fun i => R.records (f i),fun i j h => R.sepA (f i).prop (f j).prop (hf h),
    fun i j h => R.sepB (f i).prop (f j).prop (hf h),
    fun i => R.capA _ (f i).prop,fun i => R.capB _ (f i).prop,R.capC,
    fun i => R.upper_count _ (f i).prop, fun i => R.lower_count _ (f i).prop,
    fun i => R.flag _ (f i).prop⟩⟩

end
end Erdos104.BlockTiles.Marks
