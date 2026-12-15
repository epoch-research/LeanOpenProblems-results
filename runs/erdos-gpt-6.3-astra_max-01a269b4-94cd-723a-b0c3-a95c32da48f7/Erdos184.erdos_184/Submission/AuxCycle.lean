import Submission.Rotation
import Submission.Allocate
import Submission.Scale

/-!
## Finding a cycle of intermediate length

Think of `I` as a set of labels, and of `C i` as the graph of pairs admitting
label `i`. We want a cycle of length at least `q`, with enough labels per
edge to allow us to take distinct ones. Double-counting gives a dense graph
of pairs admitting many labels. Grouping vertices in small blocks and using
two of the blocks gives an *upper* as well as a lower bound on cycle length.
-/
namespace EG
open Finset
variable {V : Type*} [DecidableEq V] {U : Finset V} {G : ES V} {j k m q : ℕ}

lemma blocks (h : U.card ≤ j*k) :
    ∃ I : Finset (Finset V), I.card ≤ j ∧ (∀ S ∈ I, S ⊆ U ∧ S.card ≤ k) ∧ U ⊆ I.biUnion id := by
  induction j generalizing U with
  | zero =>
    simp only [Nat.zero_mul,Nat.le_zero,card_eq_zero] at h
    exact ⟨∅,by simp [h]⟩
  | succ j ih =>
    by_cases sm : U.card ≤ k
    · exact ⟨{U},by simp [sm]⟩
    obtain ⟨B,hb,hs⟩ := exists_subset_card_eq (s := U) (n := k) (by omega)
    rw [Nat.succ_mul] at h
    have hrem : (U \ B).card ≤ j * k := by
      have := card_sdiff_add_card_eq_card hb
      omega
    obtain ⟨I,hi,t,s⟩ := ih hrem
    refine ⟨insert B I,(card_insert_le ..).trans (Nat.succ_le_succ hi),?_,?_⟩
    · intro W hw
      rcases mem_insert.mp hw with rfl|hw
      · exact ⟨hb,hs.le⟩
      · exact ⟨(t W hw).1.trans sdiff_subset,(t W hw).2⟩
    · rw [biUnion_insert]
      intro x hx
      by_cases m : x ∈ B
      · exact mem_union_left _ m
      · exact mem_union_right _ (s (mem_sdiff.mpr ⟨hx,m⟩))

lemma two_blocks (g : On G U) (h : U.card ≤ j*k) (l : j*j*m < G.card) :
    ∃ S ⊆ U, S.card ≤ 2*k ∧ m < (inside G S).card := by
  obtain ⟨I,hi,t,s⟩ := blocks h
  let F (p : Finset V × Finset V) := inside G (p.1 ∪ p.2)
  have sub : G ⊆ (I ×ˢ I).biUnion F := by
    apply es_sub; intro x y e
    obtain ⟨A,ha,hx⟩ := mem_biUnion.mp (s (g.left e))
    obtain ⟨B,hb,hy⟩ := mem_biUnion.mp (s (g.right e))
    exact mem_biUnion.mpr ⟨(A,B),mem_product.mpr ⟨ha,hb⟩,
      mem_inside.mpr ⟨e,mem_union_left _ hx,mem_union_right _ hy⟩⟩
  by_contra! no
  have b (p : Finset V × Finset V) (hp : p ∈ I ×ˢ I) : (F p).card ≤ m := by
    obtain ⟨x,hx⟩ := t p.1 (mem_product.mp hp).1
    obtain ⟨y,hy⟩ := t p.2 (mem_product.mp hp).2
    exact no _ (union_subset x y) ((card_union_le ..).trans (by omega))
  have e := (card_le_card sub).trans (card_biUnion_le_card_mul _ F m b)
  rw [card_product] at e
  exact not_lt_of_ge (e.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hi hi))) l

namespace Aux
variable {ι : Type*} {I : Finset ι} {C : ι → ES V}

/-- Edges admitting at least `m` labels. -/
def good (U : Finset V) (I : Finset ι) (C : ι → ES V) (m : ℕ) :=
  (rect U U).filter (fun e => m ≤ (col I C e).card)

lemma good_on (g : ∀ i ∈ I, On (C i) U) (hm : 0 < m) : On (good U I C m) U := by
  intro x y h
  obtain ⟨i,hi⟩ := card_pos.mp (hm.trans_le (mem_filter.mp h).2)
  obtain ⟨hi,e⟩ := mem_col.mp hi
  exact g i hi e

lemma count (g : ∀ i ∈ I, On (C i) U) {l : ℕ} (hc : ∀ i ∈ I, l ≤ (C i).card) (m : ℕ) :
    I.card*l ≤ U.card*U.card*m + (good U I C m).card * I.card := by
  have sub (i : ι) (hi : i ∈ I) : C i ⊆ rect U U := es_sub fun _ _ h =>
    mem_rect.mpr (.inl ⟨(g i hi).left h,(g i hi).right h⟩)
  let P := rect U U
  calc
    _ = ∑ _ ∈ I, l := (sum_const_nat fun _ _ => rfl).symm
    _ ≤ ∑ i ∈ I, (C i).card := sum_le_sum hc
    _ = ∑ e ∈ P, (col I C e).card := (sum_cols sub).symm
    _ ≤ ∑ e ∈ P, (m + if m ≤ (col I C e).card then I.card else 0) := by
      apply sum_le_sum
      intro e _
      have h : (col I C e).card ≤ I.card := card_le_card (filter_subset ..)
      split <;> omega
    _ = P.card*m + (good U I C m).card * I.card := by
      rw [sum_add_distrib, ← sum_filter, sum_const_nat (m := m) fun _ _ => rfl,
        sum_const_nat (m := I.card) fun _ _ => rfl]
      rfl
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_rect_le ..)) _

set_option exponentiation.threshold 1024
lemma abundant (hq : 4 ≤ q) (hn : U.card ≤ q^400) (g : ∀ i ∈ I, On (C i) U)
    (hi : I.card = q^40) (hc : ∀ i ∈ I, q^788 ≤ (C i).card) :
    q^380 * q^380 * (2 * q^20 * q) < (good U I C (q^21)).card := by
  have h := count g hc (q^21)
  rw [hi] at h
  have pos : 0 < q := by omega
  by_contra! sm
  have t := h.trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hn)) (Nat.mul_le_mul_right _ sm))
  have low : q^400 * q^400 * q^21 = q^821 := by rw [← Nat.pow_add,← Nat.pow_add]
  have low' : q^380 * q^380 * (2 * q^20 * q) * q^40 ≤ 2*q^821 := by
    calc
      _ = 2 * ((q^380*q^380)*(q^20*q)*q^40) := by ac_rfl
      _ ≤ _ := by rw [← Nat.pow_succ,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
  have up : 3 * q^821 < q^40 * q^788 := by
    rw [← Nat.pow_add]; exact pow_pad_lt (by omega) (by decide)
  omega

/-- A short cycle with pairwise distinct labels. -/
lemma labelled_cycle [Nonempty ι] (hq : 4 ≤ q) (hn : U.card ≤ q^400)
    (g : ∀ i ∈ I, On (C i) U) (hi : I.card = q^40) (hc : ∀ i ∈ I, q^788 ≤ (C i).card) :
    ∃ A P, Circuit A P ∧ A ⊆ U ∧ q ≤ P.card ∧
      ∃ f : Sym2 V → ι, (∀ e ∈ P, f e ∈ I ∧ e ∈ C (f e)) ∧ Set.InjOn f P := by
  have pos : 0 < q := by omega
  have on := good_on g (Nat.pow_pos (n := 21) pos)
  have n : U.card ≤ q^380*q^20 := by rw [← Nat.pow_add]; exact hn
  obtain ⟨S,hs,sz,h⟩ := two_blocks on n (abundant hq hn g hi hc)
  have ga := on.inside S
  obtain ⟨A,P,p,c,k⟩ := long_cycle ga (k := q) (by omega)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ sz) h)
  have s := p.sub (ga.sub c)
  have l : P.card ≤ q^21 := p.card.le.trans ((card_le_card s).trans
    (sz.trans (pow_pad pos (by omega) (by decide))))
  have c' := c.trans (inside_sub ..)
  obtain ⟨f,ok,inj⟩ := representatives P (col I C) fun e he => l.trans (mem_filter.mp (c' he)).2
  exact ⟨A,P,p,s.trans hs,k,f,fun e he => mem_col.mp (ok e he),inj⟩
end Aux
end EG
