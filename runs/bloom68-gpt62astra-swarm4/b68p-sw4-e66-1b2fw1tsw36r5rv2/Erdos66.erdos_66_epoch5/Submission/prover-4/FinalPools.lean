import Submission.SeamCriterion
import Submission.NearGeom

/-! # Ordered pools of a layout

Edges are ordered pairs of integers, not pairs of keys. Window sums are over ordered stage
pairs. Only at the table interface do we forget the integer names, retaining multiplicities.
-/

noncomputable section
namespace Erdos66.Pools
open Finset Geom
open scoped BigOperators

/-- Adjacency of the *stage labels*, not a hypothesis on their physical windows. -/
def Adj (s t : ℕ) : Prop := s ≤ t+1 ∧ t ≤ s+1

variable (A : Layout)

def near (n : ℕ) : Finset Seam.RepPair :=
  open Classical in (Seam.raw A.live n).filter fun z => Adj (A.stage z.1) (A.stage z.2)

def remote (n : ℕ) : Finset Seam.RepPair := Seam.raw A.live n \ near A n

def good (n : ℕ) : Finset Seam.RepPair :=
  open Classical in (near A n).filter fun z =>
    A.Good (A.stage z.1) (A.stage z.2) n z ∧ A.key z.1 ≠ A.key z.2

def bad (n : ℕ) : Finset Seam.RepPair :=
  open Classical in (near A n).filter fun z =>
    ¬ A.Good (A.stage z.1) (A.stage z.2) n z ∧ A.key z.1 ≠ A.key z.2

variable {A} {n n' : ℕ} {z : Seam.RepPair}

lemma mem_near : z ∈ near A n ↔
    z.1+z.2=n ∧ Adj (A.stage z.1) (A.stage z.2) ∧ A.live z.1 ∧ A.live z.2 := by
  classical simp only [near,Seam.raw,mem_filter,HasAntidiagonal.mem_antidiagonal]; tauto

lemma mem_good : z ∈ good A n ↔ z ∈ near A n ∧
    A.Good (A.stage z.1) (A.stage z.2) n z ∧ A.key z.1 ≠ A.key z.2 := by classical exact mem_filter

lemma mem_bad : z ∈ bad A n ↔ z ∈ near A n ∧
    ¬ A.Good (A.stage z.1) (A.stage z.2) n z ∧ A.key z.1 ≠ A.key z.2 := by classical exact mem_filter

/-- Even a loop with distinct integer endpoints is necessarily a same-stage edge. -/
lemma stage_eq_of_key_eq {a b : ℕ} (h : A.key a = A.key b) : A.stage a = A.stage b :=
  congrArg Layout.Key.stage h

private lemma adj_of_key_eq {a b : ℕ} (h : A.key a = A.key b) : Adj (A.stage a) (A.stage b) := by
  simp [stage_eq_of_key_eq h, Adj]

lemma near_eq_raw_sdiff_remote (A : Layout) (n : ℕ) :
    near A n = Seam.raw A.live n \ remote A n := by
  classical ext z; simp only [remote,near,mem_sdiff,mem_filter]; tauto

open Classical in
theorem partition (A : Layout) (n : ℕ) :
    Seam.OrderedPartition A.live A.key (good A) (bad A) (remote A) n := by
  apply Seam.OrderedPartition.of_union
  · ext z
    simp only [mem_union,mem_good,mem_bad,remote,mem_sdiff,near,Seam.loops,mem_filter]
    tauto
  · apply disjoint_left.mpr; intro z hg hb
    exact (mem_bad.mp hb).2.1 (mem_good.mp hg).2.1
  · apply disjoint_left.mpr; intro z hz hr
    apply (mem_sdiff.mp hr).2
    exact (mem_union.mp hz).elim (fun h => (mem_good.mp h).1) (fun h => (mem_bad.mp h).1)
  · apply disjoint_left.mpr; intro z hz hl
    obtain ⟨hraw,he⟩ := mem_filter.mp hl
    rcases mem_union.mp hz with h | hr
    · rcases mem_union.mp h with hg | hb
      · exact (mem_good.mp hg).2.2 he
      · exact (mem_bad.mp hb).2.2 he
    · exact (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨hraw,adj_of_key_eq he⟩)

/-- The window may depend on `n`. Empty fibers and even nonadjacent extra labels are allowed. -/
def Covers (A : Layout) (n : ℕ) (I : Finset (ℕ × ℕ)) : Prop :=
  ∀ z ∈ near A n, (A.stage z.1, A.stage z.2) ∈ I

def adjWindow (I : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  open Classical in I.filter fun q => Adj q.1 q.2

def offLoops (A : Layout) (X : Finset Seam.RepPair) : Finset Seam.RepPair :=
  open Classical in X.filter fun z => A.key z.1 ≠ A.key z.2

def stageFiber (A : Layout) (X : Finset Seam.RepPair) (q : ℕ × ℕ) :=
  X.filter fun z => (A.stage z.1, A.stage z.2) = q

variable {s t m : ℕ} {I : Finset (ℕ × ℕ)}

open Classical in
private lemma fiber_test (h : Adj s t) (P : ℕ → ℕ → Seam.RepPair → Prop) :
    stageFiber A ((near A n).filter (fun z => P (A.stage z.1) (A.stage z.2) z ∧
      A.key z.1 ≠ A.key z.2)) (s,t) = offLoops A ((A.edges s t n).filter (P s t)) := by
  ext z
  simp only [stageFiber,offLoops,mem_filter,mem_near,Prod.mk.injEq,Layout.mem_edges,Layout.live]
  constructor
  · rintro ⟨⟨⟨hn,_,hl,hr⟩,hp,hk⟩,rfl,rfl⟩; exact ⟨⟨⟨hn,rfl,rfl,hl,hr⟩,hp⟩,hk⟩
  · rintro ⟨⟨⟨hn,rfl,rfl,hl,hr⟩,hp⟩,hk⟩; exact ⟨⟨⟨hn,h,hl,hr⟩,hp,hk⟩,rfl,rfl⟩

lemma good_fiber (h : Adj s t) :
    stageFiber A (good A n) (s,t) = offLoops A (A.goodEdges s t n) :=
  fiber_test h (fun s t => A.Good s t n)

lemma bad_fiber (h : Adj s t) :
    stageFiber A (bad A n) (s,t) = offLoops A (A.badEdges s t n) := by
  classical
  ext z
  simpa only [bad,Layout.badEdges,stageFiber,offLoops,mem_filter] using
    Finset.ext_iff.mp (fiber_test (A:=A) (n:=n) h (fun s t z => ¬ A.Good s t n z)) z

variable {M : Type*} [AddCommMonoid M]

private lemma sum_stage (hc : Covers A n I) {X : Finset Seam.RepPair}
    (hx : X ⊆ near A n) {Q : ℕ × ℕ → Finset Seam.RepPair}
    (hf : ∀ q, Adj q.1 q.2 → stageFiber A X q = Q q) (f : Seam.RepPair → M) :
    ∑ z ∈ X, f z = ∑ q ∈ adjWindow I, ∑ z ∈ Q q, f z := by
  classical
  calc _ = ∑ q ∈ adjWindow I, ∑ z ∈ stageFiber A X q, f z :=
          (sum_fiberwise_of_maps_to (g := fun z : Seam.RepPair => (A.stage z.1,A.stage z.2))
            (fun z hz => mem_filter.mpr ⟨hc z (hx hz),(mem_near.mp (hx hz)).2.1⟩) f).symm
       _ = _ := sum_congr rfl fun q hq => by rw [hf q (mem_filter.mp hq).2]

/-- Any additive statistic of actual ordered edge names, without a one-orientation convention. -/
theorem sum_good (hc : Covers A n I) (f : Seam.RepPair → M) :
    ∑ z ∈ good A n, f z = ∑ q ∈ adjWindow I, ∑ z ∈ offLoops A (A.goodEdges q.1 q.2 n), f z :=
  sum_stage hc (fun _ hz => (mem_good.mp hz).1) (fun _ h => good_fiber h) f

theorem sum_bad (hc : Covers A n I) (f : Seam.RepPair → M) :
    ∑ z ∈ bad A n, f z = ∑ q ∈ adjWindow I, ∑ z ∈ offLoops A (A.badEdges q.1 q.2 n), f z :=
  sum_stage hc (fun _ hz => (mem_bad.mp hz).1) (fun _ h => bad_fiber h) f

lemma good_card_eq_sum (hc : Covers A n I) : (good A n).card =
    ∑ q ∈ adjWindow I, (offLoops A (A.goodEdges q.1 q.2 n)).card := by
  simpa using sum_good hc (fun _ => (1 : ℕ))

lemma bad_card_eq_sum (hc : Covers A n I) : (bad A n).card =
    ∑ q ∈ adjWindow I, (offLoops A (A.badEdges q.1 q.2 n)).card := by
  simpa using sum_bad hc (fun _ => (1 : ℕ))

/-- Delete equal-key occurrences and then forget the order of the two keys in each support.
The outer container is a multiset, so reversing an ordered edge still contributes a copy. -/
def offTable (T : Multiset (Layout.Key × Layout.Key)) : Multiset (Finset Layout.Key) :=
  by classical exact (T.filter (fun k : Layout.Key × Layout.Key => k.1 ≠ k.2)).map fun k => {k.1,k.2}

open Classical in
lemma table_offLoops {X : Finset Seam.RepPair} (hx : X ⊆ A.edges s t n) :
    Seam.table A.key (offLoops A X) = offTable (A.keyPairs s t X) := by
  let f := fun z : Seam.RepPair => (A.key z.1,A.key z.2)
  have hm : X.val.map f = A.keyPairs s t X := by
    apply Multiset.map_congr rfl
    intro z hz; obtain ⟨_,hs,ht,_,_⟩ := A.mem_edges.mp (hx hz)
    simp only [f,Layout.keyPair,Layout.key,hs,ht]
  rw [←hm]; simp only [offTable,offLoops,Seam.table,filter_val,Multiset.filter_map,Multiset.map_map,
    Function.comp_def,f,Seam.support]
  rfl

open Classical in
private lemma table_as_sum (A : Layout) (X : Finset Seam.RepPair) :
    Seam.table A.key X = ∑ z ∈ X, ({Seam.support A.key z} : Multiset _) := by
  simpa only [Seam.table,sum_eq_multiset_sum,Multiset.map_map,Function.comp_def] using
    (Multiset.sum_map_singleton (X.val.map (Seam.support A.key))).symm

open Classical in
theorem table_good (hc : Covers A n I) : Seam.table A.key (good A n) =
    ∑ q ∈ adjWindow I, offTable (A.keyPairs q.1 q.2 (A.goodEdges q.1 q.2 n)) := by
  rw [table_as_sum,sum_good hc]; apply sum_congr rfl; intro q _
  rw [← table_as_sum]; exact table_offLoops (filter_subset _ _)

open Classical in
theorem table_bad (hc : Covers A n I) : Seam.table A.key (bad A n) =
    ∑ q ∈ adjWindow I, offTable (A.keyPairs q.1 q.2 (A.badEdges q.1 q.2 n)) := by
  rw [table_as_sum,sum_bad hc]; apply sum_congr rfl; intro q _
  rw [← table_as_sum]; exact table_offLoops (filter_subset _ _)

open Classical in
/-- One common list of labels at the two targets suffices. It need not equal either
occupied list. Equality is of multisets of supports, not just the set of possible keys. -/
theorem tables_eq_of_signature (hc : Covers A n I) (hc' : Covers A n' I)
    (hnear : ∀ q ∈ I, Adj q.1 q.2 → A.Near q.1 q.2)
    (hstable : ∀ q ∈ I, Adj q.1 q.2 → A.StageStable q.1 ∧ A.StageStable q.2)
    (hsig : ∀ q ∈ I, Adj q.1 q.2 → A.signature q.1 q.2 n = A.signature q.1 q.2 n') :
    Seam.table A.key (good A n) = Seam.table A.key (good A n') ∧
    Seam.table A.key (bad A n) = Seam.table A.key (bad A n') := by
  have eqs (q) (hq : q ∈ adjWindow I) := by
    obtain ⟨hi,ha⟩ := mem_filter.mp hq; obtain ⟨ss,st⟩ := hstable q hi ha
    exact (Layout.keyPairs_eq_of_signature (hnear q hi ha) ss st (hsig q hi ha)).2
  rw [table_good hc,table_good hc',table_bad hc,table_bad hc']
  exact ⟨sum_congr rfl (fun q hq => congrArg offTable (eqs q hq).1),
    sum_congr rfl (fun q hq => congrArg offTable (eqs q hq).2)⟩

open Classical in
lemma good_count_eq_sum (hc : Covers A n I) (P : Seam.RepPair → Prop) [DecidablePred P] :
    ((good A n).filter P).card = ∑ q ∈ adjWindow I, ((offLoops A (A.goodEdges q.1 q.2 n)).filter P).card := by
  simpa only [card_filter] using sum_good hc (fun z => if P z then (1:ℕ) else 0)

open Classical in
lemma bad_count_eq_sum (hc : Covers A n I) (P : Seam.RepPair → Prop) [DecidablePred P] :
    ((bad A n).filter P).card = ∑ q ∈ adjWindow I, ((offLoops A (A.badEdges q.1 q.2 n)).filter P).card := by
  simpa only [card_filter] using sum_bad hc (fun z => if P z then (1:ℕ) else 0)

private lemma adj_sum_le {f : ℕ × ℕ → ℕ} {D : ℕ} (h : ∀ q ∈ adjWindow I, f q ≤ D) :
    ∑ q ∈ adjWindow I, f q ≤ I.card * D := by
  classical
  calc _ ≤ ∑ _ ∈ adjWindow I, D := sum_le_sum h
       _ = (adjWindow I).card * D := by simp
       _ ≤ _ := Nat.mul_le_mul_right D (card_filter_le ..)

open Classical in
private lemma inc_le_sides {X Y : Finset Seam.RepPair} (hx : X ⊆ Y) (hy : Y ⊆ A.edges s t n)
    (v : Layout.Key) : (X.filter fun z => v ∈ Seam.support A.key z).card ≤
    (Y.filter fun z => A.keyAt s z.1=v).card + (Y.filter fun z => A.keyAt t z.2=v).card := by
  apply (card_le_card ?_).trans (card_union_le _ _)
  intro z hz
  obtain ⟨hz,hv⟩ := mem_filter.mp hz
  obtain ⟨_,hs,ht,_,_⟩ := A.mem_edges.mp (hy (hx hz))
  have h : A.keyAt s z.1 = v ∨ A.keyAt t z.2 = v := by
    simpa [Seam.support,Seam.endsOf,Layout.key,hs,ht,eq_comm] using hv
  exact mem_union.mpr (h.imp (fun hl => mem_filter.mpr ⟨hx hz,hl⟩) (fun hr => mem_filter.mpr ⟨hx hz,hr⟩))

open Classical in
/-- Directional degrees are added, so both orientations are allowed even at `s=t`. -/
theorem good_degree (hc : Covers A n I) (hnear : ∀ q ∈ I, Adj q.1 q.2 → A.Near q.1 q.2)
    (v : Layout.Key) : ((good A n).filter fun z => v ∈ Seam.support A.key z).card ≤ I.card * 2 := by
  rw [good_count_eq_sum hc (fun z => v ∈ Seam.support A.key z)]; apply adj_sum_le; intro q hq
  obtain ⟨hi,ha⟩ := mem_filter.mp hq; have hn := hnear q hi ha
  refine (inc_le_sides (Y := A.goodEdges q.1 q.2 n) (filter_subset _ _) (filter_subset _ _) v).trans ?_
  exact add_le_add (Layout.left_good_degree hn v) (Layout.right_good_degree hn v)

open Classical in
theorem bad_degree (hc : Covers A n I) (hnear : ∀ q ∈ I, Adj q.1 q.2 → A.Near q.1 q.2)
    (hd : A.CellDegree 4) (hm : ∀ q ∈ I, Adj q.1 q.2 →
      min (A.hi q.1) (A.hi q.2) - max (A.lo q.1) (A.lo q.2) ≤ m) (v : Layout.Key) :
    ((bad A n).filter fun z => v ∈ Seam.support A.key z).card ≤ I.card * (2 * 4^m) := by
  rw [bad_count_eq_sum hc (fun z => v ∈ Seam.support A.key z)]; apply adj_sum_le; intro q hq
  obtain ⟨hi,ha⟩ := mem_filter.mp hq; have hn := hnear q hi ha; have hw := hm q hi ha
  have hl := hn.hidden_count.trans hw
  have hr := hn.symm.hidden_count.trans (by simpa only [min_comm,max_comm] using hw)
  refine (inc_le_sides (Y := A.edges q.1 q.2 n) ((filter_subset _ _).trans (filter_subset _ _)) (by rfl) v).trans ?_
  rw [two_mul]; exact add_le_add ((Layout.left_degree hn hd v).trans (Nat.pow_le_pow_right (by decide) hl))
    ((Layout.right_degree hn hd v).trans (Nat.pow_le_pow_right (by decide) hr))

open Classical in
lemma loops_fiber : stageFiber A (Seam.loops A.live A.key n) (s,t) = A.loops s t n := by
  ext z; constructor
  · intro hz; obtain ⟨hl,hq⟩ := mem_filter.mp hz
    obtain ⟨hr,hk⟩ := mem_filter.mp hl; obtain ⟨hn,ha,hb⟩ := mem_filter.mp hr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq
    exact mem_filter.mpr ⟨A.mem_edges.mpr ⟨HasAntidiagonal.mem_antidiagonal.mp hn,rfl,rfl,ha,hb⟩,hk⟩
  · intro hz; obtain ⟨he,hk⟩ := mem_filter.mp hz
    obtain ⟨hn,rfl,rfl,ha,hb⟩ := A.mem_edges.mp he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr hn,ha,hb⟩,hk⟩,rfl⟩

open Classical in
/-- No adjacency filter is needed in this sum: even a mixed-stage loop fiber is empty. -/
theorem loops_card_eq_sum (hc : Covers A n I) : (Seam.loops A.live A.key n).card =
    ∑ q ∈ I, (A.loops q.1 q.2 n).card := by
  calc _ = ∑ q ∈ I, (stageFiber A (Seam.loops A.live A.key n) q).card := by
          apply card_eq_sum_card_fiberwise (f := fun z : Seam.RepPair => (A.stage z.1,A.stage z.2))
          intro z hz; obtain ⟨hraw,he⟩ := mem_filter.mp hz
          exact hc z (mem_filter.mpr ⟨hraw,adj_of_key_eq he⟩)
       _ = _ := sum_congr rfl fun _ _ => congrArg Finset.card loops_fiber

open Classical in
theorem loops_card_le (hc : Covers A n I) {L : ℕ}
    (h : ∀ q ∈ I, q.1 = q.2 → (A.loops q.1 q.2 n).card ≤ L) :
    (Seam.loops A.live A.key n).card ≤ I.card * L := by
  rw [loops_card_eq_sum hc]
  calc _ ≤ ∑ _ ∈ I, L := by
          apply sum_le_sum; intro q hq
          by_cases he : q.1=q.2
          · exact h q hq he
          · have hemp : A.loops q.1 q.2 n = ∅ := eq_empty_iff_forall_notMem.mpr
              (fun z hz => he (congrArg Layout.Key.stage (mem_filter.mp hz).2))
            simp [hemp]
       _ = _ := by simp

open Classical in
theorem loops_card_le_of_cellBound (hc : Covers A n I)
    (hnear : ∀ q ∈ I, Adj q.1 q.2 → A.Near q.1 q.2) {B : ℕ} (hb : A.LoopCellBound B) (hB : 0 < B)
    (hm : ∀ q ∈ I, Adj q.1 q.2 → min (A.hi q.1) (A.hi q.2) - max (A.lo q.1) (A.lo q.2) ≤ m) :
    (Seam.loops A.live A.key n).card ≤ I.card * (2 * (2*B)^m) := by
  apply loops_card_le hc; intro q hq he
  have ha : Adj q.1 q.2 := by simp [Adj,he]
  have hn := hnear q hq ha
  exact (Layout.loops_bound hn hb).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (Nat.mul_pos (by decide) hB) (hn.hidden_count.trans (hm q hq ha))))

open Classical in
/-- Once equal-key edges have been removed the support mass is the endpoint product. -/
theorem bad_mass_eq_sum (hc : Covers A n I) (p : Layout.Key → unitInterval) :
    Seam.mass p (Seam.support A.key) (bad A n) =
    ∑ q ∈ adjWindow I, Seam.pairWeight p A.key (offLoops A (A.badEdges q.1 q.2 n)) := by
  rw [← Seam.pairWeight_eq_mass p A.key _ (fun _ hz => (mem_bad.mp hz).2.2)]
  exact sum_bad hc _

open Classical in
theorem bad_mass_le (hc : Covers A n I) (p : Layout.Key → unitInterval) :
    Seam.mass p (Seam.support A.key) (bad A n) ≤ ∑ q ∈ I, Seam.pairWeight p A.key (A.badEdges q.1 q.2 n) := by
  rw [bad_mass_eq_sum hc]
  calc _ ≤ ∑ q ∈ adjWindow I, Seam.pairWeight p A.key (A.badEdges q.1 q.2 n) := by
          apply sum_le_sum; intro q _
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          exact fun z _ _ => mul_nonneg (p (A.key z.1)).2.1 (p (A.key z.2)).2.1
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
          sum_nonneg fun z _ => mul_nonneg (p (A.key z.1)).2.1 (p (A.key z.2)).2.1

end Erdos66.Pools
