import Submission.SplitApexForcingFan

/-!
# Tails in the actual last-layer graph, with even padding

For the pure envelope we may take the fixed prefix immediately before the
last or penultimate layer: `q = (ell-j) % 2`, and pad the remaining even
length. This is a harmless larger-prefix choice in the audited common-prefix
argument. In particular zero-suffix positive padding is implemented directly,
not by applying a positive-suffix lemma at zero.
-/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Forcing
open Finset SimpleGraph OrientedTheta Rich
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

@[simp] theorem support_singletonPath (p : V) :
    (singletonPath (G := G) p).support = {p} := by
  ext v
  simp only [Path.mem_support,mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩; rfl
  · rintro rfl; exact ⟨0,rfl⟩

@[simp] theorem tailSet_snoc {n : ℕ} (p : Path G n) (x : V)
    (ha : G.Adj p.last x) (hx : x ∉ p.support) :
    tailSet (p.snoc x ha hx) = insert x (tailSet p) := by
  have hx0 : x ≠ p.first := fun h => hx (h ▸ p.apply_mem_support 0)
  ext v
  simp only [mem_tailSet,Path.support_snoc,Path.snoc_first,mem_insert]
  by_cases hv : v = x
  · subst v; simp [hx0]
  · simp [hv]

end Erdos571.SplitApex.Forcing

namespace Erdos571.SplitApex.Rich.RichFamily
open Finset SimpleGraph OrientedTheta Forcing
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {F : ℕ → ℕ} {a Δ R S A d : ℕ} (H : RichFamily G F a Δ R S A d)

/-- Greedy padding takes TWO actual used last-layer edges at a time. Every
new vertex avoids the entire current path and the external physical ledger. -/
theorem pad_even (ha : 0 < a) (hRS : R ≤ S) (k n : ℕ) (q : Path G n)
    (hy : q.last ∈ H.Y) (hcolour : ∀ v ∈ q.support, H.colour v ≠ 0)
    (Z : Finset V) (havoid : Disjoint (tailSet q) Z)
    (hbudget : Z.card+n+2*k+1 < R) :
    ∃ p : Path G (n+2*k), p.first = q.first ∧ p.last ∈ H.Y ∧
      (∀ v ∈ p.support, H.colour v ≠ 0) ∧ Disjoint (tailSet p) Z := by
  induction k generalizing n with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using ⟨q,rfl,hy,hcolour,havoid⟩
  | succ k ih =>
    let U := Z ∪ q.support
    have hU : U.card ≤ Z.card+n+1 := by
      have hh := card_union_le Z q.support
      rw [Path.card_support] at hh
      dsimp [U]; omega
    obtain ⟨u,hu,huU⟩ := exists_mem_notMem_of_card_lt_card
      ((show U.card < R by omega).trans_le (hRS.trans (H.leftNeighbors_large ha q.last hy)))
    obtain ⟨huy,hcu,r,hru,hruu⟩ := H.mem_leftNeighbors u q.last hu
    have huZ : u ∉ Z := fun h => huU (mem_union_left _ h)
    have huq : u ∉ q.support := fun h => huU (mem_union_right _ h)
    have hcu0 : H.colour u ≠ 0 := by
      rw [hcu]
      intro he
      have hh := congrArg Fin.val he
      change a = 0 at hh
      omega
    let q1 := q.snoc u huy.symm huq
    have hU1 : (insert u U).card ≤ Z.card+n+2 := (card_insert_le _ _).trans (by omega)
    have hlast : R ≤ (H.lastNeighbors u).card := by rw [←hruu]; exact H.lastNeighbors_large r hru
    obtain ⟨v,hv,hvU⟩ := exists_mem_notMem_of_card_lt_card
      ((show (insert u U).card < R by omega).trans_le hlast)
    obtain ⟨huv,hvY⟩ := H.mem_lastNeighbors u v hv
    have hvZ : v ∉ Z := fun h => hvU (mem_insert_of_mem (mem_union_left _ h))
    have hvq : v ∉ q1.support := by
      intro h
      rw [Path.support_snoc] at h
      rcases mem_insert.mp h with h | h
      · exact hvU (mem_insert.mpr (Or.inl h))
      · exact hvU (mem_insert_of_mem (mem_union_right _ h))
    let q2 := q1.snoc v (by simpa [q1] using huv) hvq
    have hfirst : q2.first = q.first := by simp [q2,q1]
    have htip : q2.last ∈ H.Y := by simpa [q2] using hvY
    have hc : ∀ z ∈ q2.support, H.colour z ≠ 0 := by
      intro z hz
      simp only [q2,q1,Path.support_snoc,mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · rw [H.Y_colour _ hvY]
        intro he
        have hh := congrArg Fin.val he
        change a+1 = 0 at hh
        omega
      · exact hcu0
      · exact hcolour z hz
    have hdis : Disjoint (tailSet q2) Z := by
      simp only [q2,q1,tailSet_snoc,Finset.disjoint_insert_left]
      exact ⟨hvZ,huZ,havoid⟩
    obtain ⟨p,hp0,hpY,hpc,hpZ⟩ := ih (n+1+1) q2 htip hc hdis (by omega)
    have hlen : n+2*(k+1) = n+1+1+2*k := by omega
    rw [hlen]
    exact ⟨p,hp0.trans hfirst,hpY,hpc,hpZ⟩

/-- The parity-start condition places the start in the actual last layer if
no suffix is needed, and in its penultimate layer otherwise. -/
def TailStart (h : ℕ) (x : V) : Prop :=
  if h % 2 = 0 then x ∈ H.Y else ∃ p ∈ H.paths, previous p = x

/-- A fresh tail with the prescribed tip layer. The `h=0` case is legitimate;
only later distinct-tip arguments impose `h>0`. -/
theorem tail_from_layer (ha : 0 < a) (hRS : R ≤ S) (h : ℕ) (x : V)
    (hx : H.TailStart h x) (hcolour : H.colour x ≠ 0)
    (Z : Finset V) (hbudget : Z.card+h+1 < R) :
    ∃ p : Path G h, p.first = x ∧ p.last ∈ H.Y ∧
      (∀ v ∈ p.support, H.colour v ≠ 0) ∧ Disjoint (tailSet p) Z := by
  have hdiv := Nat.mod_add_div h 2
  by_cases heven : h % 2 = 0
  · have hy : x ∈ H.Y := by simpa [TailStart,heven] using hx
    have hlen : h = 0+2*(h/2) := by omega
    rw [hlen]
    apply H.pad_even ha hRS (h/2) 0 (singletonPath x) hy
    · intro v hv
      simp only [support_singletonPath,mem_singleton] at hv
      simpa only [hv] using hcolour
    · simp
    · omega
  · have hr : ∃ p ∈ H.paths, previous p = x := by simpa [TailStart,heven] using hx
    obtain ⟨p,hp,hpx⟩ := hr
    have hn : R ≤ (H.lastNeighbors x).card := by rw [←hpx]; exact H.lastNeighbors_large p hp
    have hsize : (insert x Z).card < R := (card_insert_le _ _).trans_lt (by omega)
    obtain ⟨y,hy,hyZ⟩ := exists_mem_notMem_of_card_lt_card (hsize.trans_le hn)
    obtain ⟨hxy,hyY⟩ := H.mem_lastNeighbors x y hy
    have hyx : y ≠ x := fun he => hyZ (mem_insert.mpr (Or.inl he))
    let q := (singletonPath (G := G) x).snoc y hxy (by simp [hyx])
    have hlast : q.last ∈ H.Y := by simpa [q] using hyY
    have hc : ∀ v ∈ q.support, H.colour v ≠ 0 := by
      intro v hv
      simp only [q,Path.support_snoc,support_singletonPath,mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl
      · rw [H.Y_colour _ hyY]
        intro he
        have hh := congrArg Fin.val he
        change a+1 = 0 at hh
        omega
      · exact hcolour
    have hz : Disjoint (tailSet q) Z := by
      simp only [q,tailSet_snoc,singletonPath_tailSet,disjoint_insert_left,disjoint_empty_left,and_true]
      exact fun h => hyZ (mem_insert_of_mem h)
    have hlen : h = 1+2*(h/2) := by have := Nat.mod_lt h (by omega : 0 < 2); omega
    rw [hlen]
    exact H.pad_even ha hRS (h/2) 1 q hlast hc Z hz (by omega)

end Erdos571.SplitApex.Rich.RichFamily

namespace Erdos571.SplitApex.Forcing
open Finset SimpleGraph OrientedTheta Rich
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {F : ℕ → ℕ} {a Δ R S A d : ℕ} {H : RichFamily G F a Δ R S A d}

/-- All tails from one fixed child have disjoint WHOLE supports outside their
common start. Families belonging to different children are not identified. -/
structure TailPack (H : RichFamily G F a Δ R S A d) (x : V) (h N : ℕ) (Z : Finset V) where
  path : Fin N → Path G h
  first : ∀ i, (path i).first = x
  tip : ∀ i, (path i).last ∈ H.Y
  nonzero : ∀ i v, v ∈ (path i).support → H.colour v ≠ 0
  avoids : ∀ i, Disjoint (tailSet (path i)) Z
  disjoint : Pairwise (fun i k => Disjoint (tailSet (path i)) (tailSet (path k)))

namespace TailPack
variable {x : V} {h N : ℕ} {Z : Finset V} (P : TailPack H x h N Z)

theorem tips_injective (hh : 0 < h) : Function.Injective (fun i => (P.path i).last) := by
  intro i k he
  by_contra hik
  change (P.path i).last = (P.path k).last at he
  exact Finset.disjoint_left.mp (P.disjoint hik) (last_mem_tailSet (P.path i) hh)
    (he.symm ▸ last_mem_tailSet (P.path k) hh)

def whole : Finset V := univ.biUnion (fun i => (P.path i).support)

theorem whole_card : P.whole.card ≤ N*(h+1) := by
  calc
    _ ≤ ∑ i : Fin N, (P.path i).support.card := card_biUnion_le
    _ = _ := by simp [Path.card_support]

theorem support_subset_whole (i : Fin N) : (P.path i).support ⊆ P.whole := by
  intro v hv
  exact mem_biUnion.mpr ⟨i,mem_univ _,hv⟩

end TailPack

/-- Fixed-size tail packings follow by a finite physical ledger induction. -/
theorem tail_pack (H : RichFamily G F a Δ R S A d) (ha : 0 < a) (hRS : R ≤ S)
    (h N : ℕ) (x : V) (hx : H.TailStart h x) (hc : H.colour x ≠ 0)
    (Z : Finset V) (hbudget : Z.card+N*h+h+1 < R) :
    Nonempty (TailPack H x h N Z) := by
  induction N with
  | zero =>
    refine ⟨⟨Fin.elim0,?_,?_,?_,?_,?_⟩⟩ <;> intro i <;> exact i.elim0
  | succ N ih =>
    obtain ⟨P⟩ := ih (by nlinarith)
    let U := Z ∪ univ.biUnion (fun i : Fin N => tailSet (P.path i))
    have hU : U.card ≤ Z.card+N*h := by
      have hh := card_union_le Z (univ.biUnion (fun i : Fin N => tailSet (P.path i)))
      have hk : (univ.biUnion (fun i : Fin N => tailSet (P.path i))).card ≤ N*h := by
        calc
          _ ≤ ∑ i : Fin N, (tailSet (P.path i)).card := card_biUnion_le
          _ = _ := by simp [card_tailSet]
      dsimp [U]; omega
    obtain ⟨q,hq0,hqY,hqc,hqU⟩ := H.tail_from_layer ha hRS h x hx hc U (by nlinarith)
    have hd (i : Fin N) : Disjoint (tailSet q) (tailSet (P.path i)) := by
      apply hqU.mono_right
      intro v hv
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hv⟩)
    refine ⟨{
      path := Fin.cons q P.path
      first := ?_
      tip := ?_
      nonzero := ?_
      avoids := ?_
      disjoint := ?_ }⟩
    · intro i; induction i using Fin.cases with
      | zero => exact hq0
      | succ i => exact P.first i
    · intro i; induction i using Fin.cases with
      | zero => exact hqY
      | succ i => exact P.tip i
    · intro i; induction i using Fin.cases with
      | zero => exact hqc
      | succ i => exact P.nonzero i
    · intro i; induction i using Fin.cases with
      | zero => exact hqU.mono_right subset_union_left
      | succ i => exact P.avoids i
    · rw [pairwise_fin_succ_iff]
      exact ⟨fun i => (hd i).symm,hd,P.disjoint⟩

/-- The convenient pure-target schedule chooses the last possible prefix of
the required parity. It includes `j=2`, even longer target, and `j=ell`. -/
def fanDepth (a h : ℕ) : ℕ := if h % 2 = 0 then a+1 else a

theorem fanDepth_bounds (a h : ℕ) (ha : 0 < a) : 1 ≤ fanDepth a h ∧ fanDepth a h ≤ a+1 := by
  unfold fanDepth; split_ifs <;> omega

theorem Fan.child_tailStart {M h : ℕ} (Z : Fan H M (fanDepth a h)) (x : V) (hx : x ∈ Z.children) :
    H.TailStart h x := by
  obtain ⟨p,hp,_,hpx⟩ := Z.child x hx
  by_cases heven : h % 2 = 0
  · have hh : p.last = x := by simpa only [fanDepth,if_pos heven,Path.last,Fin.last] using hpx
    simpa only [RichFamily.TailStart,if_pos heven] using
      (show x ∈ H.Y from mem_image.mpr ⟨p,hp,hh⟩)
  · have hh : RichFamily.previous p = x := by simpa only [fanDepth,if_neg heven,RichFamily.previous] using hpx
    simpa only [RichFamily.TailStart,if_neg heven] using ⟨p,hp,hh⟩

end Erdos571.SplitApex.Forcing
