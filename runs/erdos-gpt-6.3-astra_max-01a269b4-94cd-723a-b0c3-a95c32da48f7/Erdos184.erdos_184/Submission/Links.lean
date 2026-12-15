import Submission.AuxCycle
import Submission.Inflate

/-!
## The use of the reserve

A link is a path of one or two edges in the remainder `E` with both ends
still having large degree into the reserve `R`. If there are many disjoint
links, we can find a cycle using at least `q` edges of `E`, and at most twice
as many edges of `R`. Indeed, take the links as labels in the auxiliary
cycle lemma. Each one can be extended by a reserve edge at each end to join
many different pairs. After choosing distinct labels around the auxiliary
cycle, we can lift all its edges simultaneously.
-/
namespace EG
open Finset
variable {V : Type*} [DecidableEq V]

def Link (E : ES V) (X A : Finset V) : Prop :=
  2 ≤ A.card ∧ A.card ≤ 3 ∧ ∃ x ∈ X, ∃ y ∈ X, ∃ P ⊆ E, Line x y A P

/-- A cycle efficient for the remainder `E`, in the presence of `R`. -/
def Efficient (E R : ES V) (q : ℕ) : Prop :=
  ∃ B D, Circuit B D ∧ D ⊆ E ∪ R ∧ q ≤ (D ∩ E).card ∧ (D ∩ R).card ≤ 2 * (D ∩ E).card

namespace Link
variable {E R : ES V} {X A U : Finset V} {q : ℕ}

/-- Pairs on `T` which can be joined by a path with internal vertex set `A`
using at most two reserve edges. -/
noncomputable def candidates (E R : ES V) (T A : Finset V) : ES V := by
  classical
  exact (rect T T).filter fun e => ¬ e.IsDiag ∧ ∃ D ⊆ E ∪ R,
    (D ∩ R).card ≤ 2 ∧ ∀ x y, s(x,y) = e → Line x y (insert x (insert y A)) D

lemma candidates_on (E R : ES V) (T A : Finset V) : On (candidates E R T A) T := by
  classical
  intro x y h
  obtain ⟨r,n,_⟩ := mem_filter.mp h
  rcases mem_rect.mp r with ⟨a,b⟩|⟨b,a⟩ <;> exact ⟨a,b,n⟩

lemma join {x y a b : V} {T : Finset V} {P : ES V}
    (d : Disjoint A T) (sep : Disjoint E R) (p : Line x y A P) (sp : P ⊆ E)
    (ha : a ∈ T) (hb : b ∈ T) (ne : a ≠ b) (ex : s(x,a) ∈ R) (ey : s(y,b) ∈ R) :
    s(a,b) ∈ candidates E R T A := by
  classical
  have an : a ∉ A := fun h => disjoint_left.mp d h ha
  have bn : b ∉ A := fun h => disjoint_left.mp d h hb
  let D := insert s(a,x) (insert s(y,b) P)
  have l : Line a b (insert a (insert b A)) D :=
    (p.snoc bn).cons (by simp [an,ne])
  have bd : D ∩ R ⊆ {s(a,x),s(y,b)} := by
    intro e he
    obtain ⟨h,r⟩ := mem_inter.mp he
    simp only [D,mem_insert] at h
    exact mem_insert.mpr (h.imp_right fun hh => mem_singleton.mpr
      (hh.resolve_right fun he => disjoint_left.mp sep (sp he) r))
  have du : D ⊆ E ∪ R := insert_subset (mem_union_right _ (flip ex))
    (insert_subset (mem_union_right _ ey) (sp.trans subset_union_left))
  refine mem_filter.mpr ⟨mem_rect.mpr (.inl ⟨ha,hb⟩),ne,D,du,
    (card_le_card bd).trans (by exact (card_insert_le ..).trans (by simp)),?_⟩
  intro u v eq
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact l
  · rw [insert_comm]; exact l.rev

set_option exponentiation.threshold 1024

/-- At least `q^788` pairs can be reached from any given link, even if the
vertices of all `q^40` links must be avoided. -/
lemma many {Z : Finset V} (hq : 4 ≤ q) (r : On R U) (sep : Disjoint E R)
    (hd : ∀ x ∈ X, q^395 ≤ deg R x) (link : Link E X A) (s : A ⊆ Z)
    (sz : Z.card ≤ q^394) : q^788 ≤ (candidates E R (U \ Z) A).card := by
  obtain ⟨_,_,x,hx,y,hy,P,sp,p⟩ := link
  have pos : 0 < q := by omega
  have h (w : V) (hw : w ∈ X) : 2*q^394 ≤ (nb R w \ Z).card := by
    have h1 := card_sdiff_add_card_inter (nb R w) Z
    have h2 := card_le_card (inter_subset_right : nb R w ∩ Z ⊆ Z)
    have h3 : 4*q^394 ≤ (nb R w).card := (pow_pad pos hq (by decide : 394 < 395)).trans (hd w hw)
    omega
  obtain ⟨L,sl,cl⟩ := exists_subset_card_eq (s := nb R x \ Z) (n := q^394) (by have := h _ hx; omega)
  have card : q^394 ≤ ((nb R y \ Z) \ L).card := by
    have := card_le_card (inter_subset_right : (nb R y \ Z) ∩ L ⊆ L)
    have := card_sdiff_add_card_inter (nb R y \ Z) L
    have := h y hy
    omega
  let B := (nb R y \ Z) \ L
  have d : Disjoint L B := disjoint_sdiff_self_right
  have sub : rect L B ⊆ candidates E R (U \ Z) A := by
    have t (a b : V) (ha : a ∈ L) (hb : b ∈ B) : s(a,b) ∈ candidates E R (U \ Z) A := by
      obtain ⟨ex,an⟩ := mem_sdiff.mp (sl ha)
      obtain ⟨ey,bn⟩ := mem_sdiff.mp (mem_sdiff.mp hb).1
      exact join (disjoint_sdiff_self_right.mono_left s) sep p sp
        (mem_sdiff.mpr ⟨r.nb_sub x ex,an⟩) (mem_sdiff.mpr ⟨r.nb_sub y ey,bn⟩)
        (fun eq => disjoint_left.mp d ha (eq ▸ hb)) (mem_nb.mp ex) (mem_nb.mp ey)
    apply es_sub
    intro a b e
    rcases mem_rect.mp e with ⟨ha,hb⟩|⟨hb,ha⟩
    · exact t a b ha hb
    · exact flip (t b a hb ha)
  apply le_trans _ (card_le_card sub)
  rw [card_rect d,cl,show (788:ℕ) = 394+394 by rfl,Nat.pow_add]
  exact Nat.mul_le_mul_left _ card

/-- Lift the labelled cycle and compare the numbers of edges in the two graphs. -/
lemma lift {T : Finset V} {P : ES V} (c : Circuit A P) (s : A ⊆ T) (l : q ≤ P.card)
    (B : Sym2 V → Finset V) (dis : ∀ e ∈ P, Disjoint T (B e))
    (pd : Set.PairwiseDisjoint (P : Set (Sym2 V)) B)
    (sz : ∀ e ∈ P, 2 ≤ (B e).card)
    (h : ∀ e ∈ P, e ∈ candidates E R T (B e)) : Efficient E R q := by
  classical
  have avail (e : Sym2 V) : ∃ D : ES V, e ∈ P → D ⊆ E ∪ R ∧ (D ∩ R).card ≤ 2 ∧
      ∀ x y, s(x,y) = e → Line x y (insert x (insert y (B e))) D := by
    by_cases he : e ∈ P
    · obtain ⟨D,ok⟩ := (mem_filter.mp (h e he)).2.2
      exact ⟨D,fun _ => ok⟩
    · exact ⟨∅,fun hn => (he hn).elim⟩
  choose D hd using avail
  have d (e : Sym2 V) (he : e ∈ P) : Disjoint A (B e) := (dis e he).mono_left s
  have line : ∀ x y, s(x,y) ∈ P → Line x y (insert x (insert y (B s(x,y)))) (D s(x,y)) :=
    fun x y he => (hd _ he).2.2 _ _ rfl
  have cl := c.inflate d pd line
  let F := P.biUnion D
  have sf : F ⊆ E ∪ R := biUnion_subset_iff_forall_subset.mpr (fun e he => (hd e he).1)
  have big : P.card + P.card*2 ≤ F.card := by
    rw [show F = P.biUnion D from rfl,c.inflated_card d pd line]
    exact Nat.add_le_add_left (by
      exact (sum_const_nat (m := 2) (s := P) (f := fun _ => 2) fun _ _ => rfl).symm.le.trans
        (sum_le_sum sz)) _
  have small : (F ∩ R).card ≤ P.card * 2 := by
    rw [show F = P.biUnion D from rfl,biUnion_inter]
    exact card_biUnion_le_card_mul _ _ _ fun e he => (hd e he).2.1
  have cov : F ⊆ F ∩ E ∪ F ∩ R := by
    intro e he
    exact (mem_union.mp (sf he)).elim (fun h => mem_union_left _ (mem_inter.mpr ⟨he,h⟩))
      (fun h => mem_union_right _ (mem_inter.mpr ⟨he,h⟩))
  have := (card_le_card cov).trans (card_union_le ..)
  exact ⟨_,F,cl,sf,by omega,by omega⟩

lemma efficient {I : Finset (Finset V)} (hq : 4 ≤ q) (hu : U.card ≤ q^400) (r : On R U)
    (sep : Disjoint E R) (hd : ∀ x ∈ X, q^395 ≤ deg R x)
    (hi : I.card = q^40) (pairs : Set.PairwiseDisjoint (I : Set (Finset V)) id)
    (links : ∀ A ∈ I, Link E X A) : Efficient E R q := by
  let Z := I.biUnion id
  let T := U \ Z
  have sz : Z.card ≤ q^394 := by
    have h : Z.card ≤ I.card * 3 := card_biUnion_le_card_mul I id 3 fun A ha => (links A ha).2.1
    rw [hi,Nat.mul_comm] at h
    exact h.trans (pow_pad (by omega) (by omega) (by decide))
  have su : ∀ A ∈ I, A ⊆ Z := fun A ha _ hz => mem_biUnion.mpr ⟨A,ha,hz⟩
  have hC := fun A (h : A ∈ I) => many hq r sep hd (links A h) (su A h) sz
  obtain ⟨A,P,c,s,big,B,ok,inj⟩ := Aux.labelled_cycle (C := candidates E R T) hq
    ((card_le_card (show T ⊆ U from sdiff_subset)).trans hu)
    (fun _ _ => candidates_on ..) hi hC
  apply lift c s big B
  · exact fun e he => disjoint_sdiff_self_left.mono_right (su _ (ok e he).1)
  · intro e he f hf ne
    exact pairs (ok e he).1 (ok f hf).1 (fun eq => ne (inj he hf eq))
  · exact fun e he => (links _ (ok e he).1).1
  · exact fun e he => (ok e he).2
end Link
end EG
