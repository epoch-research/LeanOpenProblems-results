import Submission.Wiring
import Submission.Inflate
import Submission.Scale

/-!
## A small vertex cover

When the vertex cover `X` is very small, we use the previous rounding lemma
and turn its pattern cycles into actual cycles. An occurrence of the pair
`ab` labelled `y` is replaced by the two edges `ay,yb`. Distinct labels in
a row guarantee simplicity, and the matching constraint at each label
prevents edge repetitions even between different rows.
-/
namespace EG
open Finset
variable {V : Type*} [DecidableEq V] {R X Y U : Finset V} {G : ES V}
  {C : V → ES V} {f : V → Sym2 V → V} {N : V → Finset V}

namespace Wired

def edges (C : V → ES V) (f : V → Sym2 V → V) (i : V) : ES V :=
  (C i).biUnion (fun e => rect e.toFinset {f i e})

lemma lift_pair {x y z : V} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    Line x y (insert x (insert y {z})) (rect s(x,y).toFinset {z}) := by
  have eq : rect s(x,y).toFinset {z} = {s(x,z),s(z,y)} := by
    apply es_ext
    intro a b
    simp only [mem_rect,Sym2.toFinset_mk_eq,mem_insert,mem_singleton,Sym2.eq_iff]
    tauto
  rw [eq,show ({y,z} : Finset V) = {z,y} by ext; simp [or_comm]]
  exact .cons (by simp [xz,xy]) (.one yz.symm)

lemma cycles (w : Wired N Y R C f) (d : Disjoint X Y)
    {i : V} (hi : i ∈ R) (on : On (C i) X) (p : C i = ∅ ∨ ∃ T, Circuit T (C i)) :
    cost (edges C f i) ≤ 1 ∧ (edges C f i).card = 2 * (C i).card := by
  rcases p with p | ⟨T,c⟩
  · simp [edges,p]
  let B := fun e => ({f i e} : Finset V)
  let D := fun e => rect e.toFinset {f i e}
  have sep : ∀ e ∈ C i, Disjoint T (B e) := fun e he =>
    d.mono (c.sub on) (singleton_subset_iff.mpr (w.supply i hi e he).1)
  have pd : Set.PairwiseDisjoint (C i : Set (Sym2 V)) B := by
    intro e he z hz ne
    exact disjoint_singleton_left.mpr (fun eq => ne (w.row i hi he hz (mem_singleton.mp eq)))
  have l : ∀ x y, s(x,y) ∈ C i → Line x y (insert x (insert y (B s(x,y)))) (D s(x,y)) := by
    intro x y e
    have lab := (w.supply i hi _ e).1
    exact lift_pair (on.ne e) (fun t => disjoint_left.mp d (on.left e) (t ▸ lab))
      (fun t => disjoint_left.mp d (on.right e) (t ▸ lab))
  refine ⟨(c.inflate sep pd l).cost_le, ?_⟩
  change ((C i).biUnion D).card = _
  rw [c.inflated_card sep pd l, sum_const_nat (m := 1) fun _ _ => card_singleton _,
    Nat.mul_one, Nat.two_mul]

lemma sub (w : Wired (nb G) Y R C f) : R.biUnion (edges C f) ⊆ G := by
  rw [biUnion_subset_iff_forall_subset]
  intro i hi
  rw [edges,biUnion_subset_iff_forall_subset]
  intro e he
  have t := (w.supply i hi e he).2
  apply es_sub
  intro a b h
  rcases mem_rect.mp h with ⟨ha,hb⟩|⟨hb,ha⟩
  · rw [mem_singleton.mp hb]; exact flip (mem_nb.mp (t ha))
  · rw [mem_singleton.mp ha]; exact mem_nb.mp (t hb)

lemma apart (w : Wired N Y R C f) (d : Disjoint X Y) (on : ∀ i ∈ R, On (C i) X) :
    Set.PairwiseDisjoint (R : Set V) (edges C f) := by
  intro i hi j hj ne
  unfold Function.onFun edges
  rw [disjoint_biUnion_left]
  intro e he
  rw [disjoint_biUnion_right]
  intro t ht
  have a := (on i hi).pair_sub he
  have b := (on j hj).pair_sub ht
  have y := (w.supply i hi e he).1
  have z := (w.supply j hj t ht).1
  have xy : ∀ x ∈ e.toFinset, x ≠ f j t := fun _ h eq => disjoint_left.mp d (a h) (eq ▸ z)
  have both : ∀ x ∈ e.toFinset, x ∈ t.toFinset → f i e ≠ f j t := fun _ h h' eq =>
    disjoint_left.mp (w.sep _ hi _ hj ne e he t ht eq) h h'
  apply es_disj
  intro s v hs hv
  simp only [mem_rect,mem_singleton] at hs hv
  grind
end Wired

lemma card_by_cover (g : On G U) (X : Finset V) :
    G.card ≤ X.card*X.card + ∑ y ∈ U \ X, (nb G y).card := by
  have sub : G ⊆ inside G X ∪ touch G (U \ X) := by
    apply es_sub; intro a b he
    simp only [mem_union,mem_inside,mem_touch,mem_sdiff,g.left he,g.right he,he]
    tauto
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (g.inside X).card (card_touch_le ..)))

/-- Quantitative form before choosing the parameters `k,m`. -/
lemma tiny_aux [Nonempty V] (g : On G U) (cv : Covers X G) {k m : ℕ} (sz : X.card ≤ k)
    (disc : U.card * (k*k) ≤ m^2) :
    cost G ≤ k*k + U.card + 2 * (k*k*(k+m)*k + k*k*m) + U.card*3 := by
  let Y := U \ X
  let P := rect X X
  have hY : Y.card ≤ U.card := card_le_card sdiff_subset
  have hP : P.card ≤ k*k := (card_rect_le ..).trans (Nat.mul_le_mul sz sz)
  have dis : Disjoint X Y := disjoint_sdiff_self_right
  have nx (y : V) (hy : y ∈ Y) : nb G y ⊆ X := fun _ e =>
    (cv (mem_nb.mp e)).resolve_left (mem_sdiff.mp hy).2
  choose A B p using fun i : V => pattern (nb G i)
  let C (i : V) := A i ∪ B i
  have on (i : V) (hi : i ∈ Y) : On (C i) X := (p i).on.mono (nx i hi)
  have req (i : V) (hi : i ∈ Y) : C i ⊆ P := es_sub (fun _ _ e => mem_rect.mpr
    (.inl ⟨(on _ hi).left e,(on _ hi).right e⟩))
  have bound (i : V) (hi : i ∈ Y) : (C i).card ≤ k := by
    rcases (p i).cycle with h|⟨T,h⟩
    · exact (show (C i).card = 0 by unfold C; rw [h,card_empty]).le.trans (Nat.zero_le _)
    · exact h.card.le.trans ((card_le_card (h.sub (on i hi))).trans sz)
  obtain ⟨R,hr,f,w,tot⟩ := wire (Y := Y) (fun i _ => p i) req bound
    ((Nat.mul_le_mul hY hP).trans disc)
  have ok := fun i (hi : i ∈ R) => w.cycles dis hi (on i (hr hi)) (p i).cycle
  have sep := w.apart dis (fun i hi => on i (hr hi))
  let E := R.biUnion (Wired.edges C f)
  have ec : cost E ≤ R.card := cost_biUnion sep (fun i hi => (ok i hi).1)
  have sE : E ⊆ G := w.sub
  have size : E.card = 2 * ∑ i ∈ R, (C i).card := by
    rw [show E = R.biUnion (Wired.edges C f) from rfl, card_biUnion sep, mul_sum]
    exact sum_congr rfl (fun i hi => (ok i hi).2)
  have all : G.card ≤ k*k + (E.card + 2 * (k*k*(k+m)*k + k*k*m) + U.card*3) := by
    apply (card_by_cover g X).trans
    apply Nat.add_le_add (Nat.mul_le_mul sz sz)
    apply tot.trans
    rw [size,Nat.mul_add _ _ (P.card*m),Nat.mul_add,Nat.mul_add 2 (_ * k) (k*k*m)]
    have hp₁ := Nat.mul_le_mul_right k (Nat.mul_le_mul_right (k+m) hP)
    have hp₂ := Nat.mul_le_mul_right m hP
    change 2 * (∑ i ∈ R, (C i).card) + _ + _ + _ ≤ _
    omega
  have hR := (card_le_card hr).trans hY
  have := cost_split sE
  have := card_sdiff_add_card_eq_card sE
  have := cost_le_card (G \ E)
  omega

set_option exponentiation.threshold 1024 in
/-- A linear estimate when the cover has at most `q^42` vertices and the order
of the graph lies between `q^399` and `q^400`. -/
theorem tiny {q : ℕ} (h : 2 ≤ q) (lo : q^399 ≤ U.card) (hi : U.card ≤ q^400)
    (g : On G U) (cv : Covers X G) (sz : X.card ≤ q^42) : cost G ≤ 10 * U.card := by
  have pos : 0 < q := by omega
  obtain ⟨x,_⟩ := card_pos.mp ((Nat.pow_pos pos).trans_le lo)
  let : Nonempty V := ⟨x⟩
  have d : U.card * (q^42*q^42) ≤ (q^250)^2 := by
    apply (Nat.mul_le_mul_right _ hi).trans
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right pos (by decide)
  have e₁ : q^42*q^42 ≤ U.card := by
    rw [← Nat.pow_add]; exact (Nat.pow_le_pow_right pos (by decide)).trans lo
  have e₂ : q^42*q^42*q^250 ≤ U.card := by
    rw [← Nat.pow_add, ← Nat.pow_add]; exact (Nat.pow_le_pow_right pos (by decide)).trans lo
  have e₃ : q^42*q^42*(q^42+q^250)*q^42 ≤ U.card := by
    have ex : q^42+q^250 ≤ q^251 := by
      have h₁ : q^42 ≤ q^250 := Nat.pow_le_pow_right pos (by decide)
      exact (show _ ≤ 2*q^250 by omega).trans (pow_pad pos h (by decide))
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ex)).trans
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    exact (Nat.pow_le_pow_right pos (by decide)).trans lo
  have := tiny_aux g cv sz d
  omega
end EG
