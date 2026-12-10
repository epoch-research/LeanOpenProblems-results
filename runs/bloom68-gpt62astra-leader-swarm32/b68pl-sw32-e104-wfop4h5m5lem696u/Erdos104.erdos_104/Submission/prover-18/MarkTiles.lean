import Submission.BlockTiles

/-! The sparse block-pair extraction on bona fide marks. The block tags are taken
only at the three named sites of each mark; no artificial mixed triples occur. -/

namespace Erdos104.BlockTiles
noncomputable section
open Finset

variable {E A B C U W : Type*}
variable [Fintype E] [Fintype A] [Fintype B] [Fintype C] [Fintype U] [Fintype W]

/-- Finite satisfying set; does not require the caller to pass a decision procedure. -/
def satisfying {X : Type*} [Fintype X] (q : X → Prop) : Finset X := by
  classical exact univ.filter q

@[simp] theorem mem_satisfying {X : Type*} [Fintype X] (q : X → Prop) (x) :
    x ∈ satisfying q ↔ q x := by classical simp [satisfying]

private theorem split_count {X Y : Type*} [Fintype X] (q : X → Prop) (f : X → Y) (S : Finset Y)
    (h : ∀ x, q x → f x ∈ S) : (satisfying q).card = ∑ y ∈ S, (satisfying fun x => q x ∧ f x=y).card := by
  classical
  rw [card_eq_sum_card_fiberwise (s:=satisfying q) (t:=S) (f:=f)
    (fun x hx => h x ((mem_satisfying ..).mp hx))]
  apply sum_congr rfl; intro y _; congr 1; ext x; simp

structure Marks (E A B C U W : Type*) where
  owner : E → A
  left : E → B
  right : E → C
  leftTag : B → U
  rightTag : C → W

namespace Marks
variable (M : Marks E A B C U W)

def bucket (e : E) := (M.leftTag (M.left e), M.rightTag (M.right e))

def cnt (a : A) (z : U × W) := (satisfying fun e => M.owner e = a ∧ M.bucket e = z).card

def leftPool (u : U) := satisfying fun b => M.leftTag b = u

def rightPool (w : W) := satisfying fun c => M.rightTag c = w

def visited (a : A) : Finset (U × W) := by
  classical exact (satisfying fun e => M.owner e=a).image M.bucket

omit [Fintype U] [Fintype A] [Fintype B] [Fintype C] [Fintype W] in
theorem mem_visited (a p) : p ∈ M.visited a ↔ ∃ e : E, M.owner e=a ∧ M.bucket e=p := by
  classical simp [visited]

omit [Fintype A] [Fintype B] [Fintype C] in
theorem visits_eq (a) : scope (M.cnt a) = M.visited a := by
  ext p
  rw [mem_visited,scope,mem_filter, and_iff_right (mem_univ p)]
  change 0 < (satisfying fun e => M.owner e=a ∧ M.bucket e=p).card ↔ _
  rw [card_pos]; simp [Finset.Nonempty]

omit [Fintype B] [Fintype C] in
theorem total : Fintype.card E = ∑ a, ∑ z, M.cnt a z := by
  calc Fintype.card E = (satisfying fun _ : E => True).card := by classical simp [satisfying]
       _ = ∑ a, (satisfying fun e => M.owner e = a).card := by
           simpa using split_count (fun _ : E => True) M.owner univ (fun _ _ => mem_univ _)
       _ = _ := sum_congr rfl fun a _ => split_count _ M.bucket univ (fun _ _ => mem_univ _)

omit [Fintype B] [Fintype C] [Fintype U] [Fintype W] in
theorem sum_owner (z) : ∑ a, M.cnt a z = (satisfying fun e => M.bucket e=z).card := by
  simpa only [cnt,and_comm] using (split_count (fun e => M.bucket e=z) M.owner univ (fun _ _ => mem_univ _)).symm

omit [Fintype A] [Fintype B] [Fintype C] [Fintype W] in
theorem sum_left (a w) : ∑ u, M.cnt a (u,w) = (satisfying fun e => M.owner e=a ∧ M.rightTag (M.right e)=w).card := by
  have h := split_count (fun e => M.owner e=a ∧ M.rightTag (M.right e)=w) (fun e => M.leftTag (M.left e))
    univ (fun _ _ => mem_univ _)
  rw [h]
  apply sum_congr rfl; intro u _; unfold cnt; congr 1; ext e
  simp [bucket, and_left_comm, and_comm]

/-- Inputs on actual mark labels: only BC and AC pair capacities are needed.
 In applications, `visits` follows from a bound for all geometric visits, since
 `visited` counts only nonempty *marked* visits of the same owner. -/
structure Input (n k r d j : ℕ) : Prop where
  ownerCount : Fintype.card A ≤ n
  leftCount : Fintype.card U * k ≤ r*n
  rightCount : Fintype.card W * k ≤ r*n
  leftSize : ∀ u, (M.leftPool u).card ≤ k
  rightSize : ∀ w, (M.rightPool w).card ≤ k
  visits : ∀ a, (M.visited a).card*k ≤ r*n
  leftRight : ∀ b c, (satisfying fun e => M.left e=b ∧ M.right e=c).card ≤ d
  ownerRight : ∀ a c, (satisfying fun e => M.owner e=a ∧ M.right e=c).card ≤ d
  density : n^2 ≤ j * Fintype.card E

variable {M} {n k r d j : ℕ}

theorem Input.budget (D : M.Input n k r d j) : Budget M.cnt n k r d j := by
  classical
  refine ⟨D.ownerCount,D.leftCount,D.rightCount,fun a => M.visits_eq a ▸ D.visits a,?_,?_, M.total ▸ D.density⟩
  · rintro ⟨u,w⟩
    rw [sum_owner]
    let S := M.leftPool u ×ˢ M.rightPool w
    let f (e : E) := (M.left e,M.right e)
    have hs : ∀ e, M.bucket e = (u,w) → f e ∈ S := by
      intro e he
      have h := Prod.mk.inj he
      exact mem_product.mpr ⟨(mem_satisfying ..).mpr h.1,(mem_satisfying ..).mpr h.2⟩
    rw [split_count _ _ _ hs]
    calc _ ≤ S.card*d := by
            apply sum_le_card_nsmul
            rintro ⟨b,c⟩ _
            apply (card_le_card ?_).trans (D.leftRight b c)
            intro e he
            have h := Prod.mk.inj ((mem_satisfying ..).mp he).2
            exact (mem_satisfying ..).mpr h
         _ ≤ (k*k)*d := by
            apply Nat.mul_le_mul_right
            dsimp only [S]; rw [card_product]; exact Nat.mul_le_mul (D.leftSize u) (D.rightSize w)
         _ = _ := by ring
  · intro a w
    rw [sum_left]
    have hs : ∀ e, M.owner e=a ∧ M.rightTag (M.right e)=w → M.right e ∈ M.rightPool w :=
      fun e he => (mem_satisfying ..).mpr he.2
    rw [split_count _ _ _ hs]
    calc _ ≤ (M.rightPool w).card*d := by
            apply sum_le_card_nsmul
            intro c _
            apply (card_le_card ?_).trans (D.ownerRight a c)
            intro e he
            have h := (mem_satisfying ..).mp he
            exact (mem_satisfying ..).mpr ⟨h.1.1,h.2⟩
         _ ≤ k*d := Nat.mul_le_mul_right _ (D.rightSize w)
         _ = _ := Nat.mul_comm _ _

variable (M)

/-- Actual marks in one tile. The same right roster can include inactive sites. -/
def marks (F : Finset A) (p : U × W) := satisfying fun e => M.owner e ∈ F ∧ M.bucket e=p

omit [Fintype A] [Fintype B] [Fintype C] [Fintype U] [Fintype W] in
theorem card_marks (F : Finset A) (p) : (M.marks F p).card = ∑ a ∈ F, M.cnt a p := by
  classical
  rw [marks,split_count _ M.owner F (fun _ hx => hx.1)]
  apply sum_congr rfl
  intro a ha
  unfold cnt; congr 1; ext e
  rw [mem_satisfying,mem_satisfying]
  constructor
  · exact fun h => ⟨h.2,h.1.2⟩
  · exact fun h => ⟨⟨h.1 ▸ ha,h.2⟩,h.1⟩

/-- Many genuine subconfigurations. The fixed roster is `M.rightPool w`; other
rosters are `asites u` and `M.leftPool u`. Any unit flags of the original
mark `e` survive unchanged via the `flag` field, including distinct center labels. -/
structure Tiles (t k T d : ℕ) where
  w : W
  blocks : Finset U
  asites : U → Finset A
  records : U → Finset E
  card_blocks : blocks.card=t
  sepA : (↑blocks : Set U).PairwiseDisjoint asites
  sepB : (↑blocks : Set U).PairwiseDisjoint M.leftPool
  capA : ∀ u ∈ blocks, (asites u).card ≤ T*d*k
  capB : ∀ u ∈ blocks, (M.leftPool u).card ≤ k
  capC : (M.rightPool w).card ≤ k
  upper_count : ∀ u ∈ blocks, (records u).card ≤ d*k^2
  lower_count : ∀ u ∈ blocks, k^2 ≤ T*(records u).card
  flag : ∀ u ∈ blocks, ∀ e ∈ records u,
    M.owner e ∈ asites u ∧ M.left e ∈ M.leftPool u ∧ M.right e ∈ M.rightPool w

variable {M}

/-- Complete visit-budget to genuine, owner-disjoint tile extraction. -/
theorem Input.tiles (D : M.Input n k r d j) (hk : 0 < k) (t : ℕ)
    (hlarge : 2*j*d*k*r*(t * degree (threshold r j) d k) < n) :
    Nonempty (M.Tiles t k (threshold r j) d) := by
  classical
  let T := threshold r j
  obtain ⟨w,S,hSc,hdis,ht⟩ := extract D.budget hk t hlarge
  let F (u : U) := roster M.cnt T k (u,w)
  refine ⟨⟨w,S,F,fun u => M.marks (F u) (u,w),hSc,hdis,?_,fun u hu => (ht u hu).1,
    fun u _ => D.leftSize u,D.rightSize w,?_,?_,?_⟩⟩
  · intro i _ v _ hiv
    apply disjoint_left.mpr; intro b hi hv
    have hi' : M.leftTag b = i := (mem_satisfying _ b).mp hi
    have hv' : M.leftTag b = v := (mem_satisfying _ b).mp hv
    exact hiv (hi'.symm.trans hv')
  · intro u _
    rw [card_marks]
    exact (sum_le_sum_of_subset (subset_univ _)).trans (D.budget.cellCap _)
  · intro u hu
    rw [card_marks]; exact (ht u hu).2
  · intro u hu e he
    have hh := (mem_satisfying ..).mp he
    have hb := Prod.mk.inj hh.2
    exact ⟨hh.1,(mem_satisfying ..).mpr hb.1,(mem_satisfying ..).mpr hb.2⟩

end Marks
end
end Erdos104.BlockTiles
