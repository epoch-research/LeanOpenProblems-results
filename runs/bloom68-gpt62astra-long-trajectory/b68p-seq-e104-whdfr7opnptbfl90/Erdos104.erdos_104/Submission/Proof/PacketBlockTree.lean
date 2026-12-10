import Submission.Proof.PacketBlockRank
import Submission.Proof.PacketBlockPlane
import Submission.Proof.HamPartition

/-! # Independent bounded-depth planar blocking trees
At each ordinary node use strict polynomial sign bins. The entire wall
terminates with affine rank blocks, with no assumption on its mass. The whole
subtree admits a ternary sign certificate of total degree linear in its target
number of leaves (constants exponential in the *fixed depth*, not in `r`).
-/
namespace PacketBlock
noncomputable section
open HamPartition MvPolynomial Finset
open scoped Classical

variable {r L m : ℕ} {P : Finset Plane}
abbrev Bits (r : ℕ) := Bin (steps 2 r)
abbrev Family (r : ℕ) := Fin (steps 2 r) → PP
abbrev pool (P : Finset Plane) (F : Family r) (b : Bits r) := leafPool P id F b

def Addr (r : ℕ) : ℕ → Type
  | 0 => Unit
  | k+1 => Fin ((r^2)^(k+1)) ⊕ (Bits r × Addr r k)

instance addrFinite (r : ℕ) : (k : ℕ) → Fintype (Addr r k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => let _ := addrFinite r k; inferInstanceAs (Fintype (_ ⊕ (_ × Addr r k)))

structure Root (P : Finset Plane) (r L k : ℕ) where
  F : Family r
  nz : wall F ≠ 0
  deg : cost F ≤ 16*r
  ranks : RankBlocks P L ((r^2)^(k+1))

inductive Tree (r L : ℕ) : ℕ → Finset Plane → Type where
  | leaf {P : Finset Plane} (cap : P.card ≤ L) : Tree r L 0 P
  | fork {P : Finset Plane} {k : ℕ} (C : Root P r L k) (child : (b : Bits r) → Tree r L k (pool P C.F b)) : Tree r L (k+1) P

/-- The tree exists before any pivot, relation, or format is specified. -/
theorem tree_exists (hr : 0 < r) (hL : 0 < L) (m : ℕ) (P : Finset Plane) (hp : P.card ≤ L*(r^2)^m) :
    Nonempty (Tree r L m P) := by
  induction m generalizing P with
  | zero => exact ⟨.leaf (by simpa using hp)⟩
  | succ k ih =>
    obtain ⟨S⟩ := HamPartition.stages (fun x : P => x.val) (fun _ => (1:ℝ)) (by simp) (d := 2) hr
    have hh := S.toPool (P := P) (x := id) (w := fun _ => 1) (by simp) (Nat.pow_pos (n := 2) hr) (steps_spec 2 r hr).1
    let C : Root P r L k := ⟨S.factor,hh.nonzero,by simpa [cost] using S.deg,(rank_blocks P (by positivity) hL hp).some⟩
    refine ⟨.fork C (fun b => (ih _ ?_).some)⟩
    have H := (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pow_pos (n := 2) hr) : (0:ℝ) < (r^2:ℕ))).mp (hh.cap b)
    simp only [sum_const,nsmul_eq_mul,mul_one] at H
    have H' : (pool P C.F b).card * r^2 ≤ P.card := by exact_mod_cast H
    apply Nat.le_of_mul_le_mul_right (c := r^2) _ (Nat.pow_pos hr); simpa only [pow_succ (r^2),mul_assoc] using H'.trans hp

namespace Tree

def addr : {m : ℕ} → {P : Finset Plane} → Tree r L m P → Plane → Addr r m
  | _, _, .leaf _, _ => ()
  | _, _, .fork C child, x => if eval x (wall C.F) = 0 then Sum.inl (C.ranks.addr x)
      else Sum.inr (code C.F x,(child (code C.F x)).addr x)

theorem addr_wall {k : ℕ} (C : Root P r L k) (cs : (b : Bits r) → Tree r L k (pool P C.F b))
    {x : Plane} (h : eval x (wall C.F)=0) : (fork C cs).addr x = Sum.inl (C.ranks.addr x) := by
  exact if_pos h

theorem addr_open {k : ℕ} (C : Root P r L k) (cs : (b : Bits r) → Tree r L k (pool P C.F b))
    {x : Plane} (h : eval x (wall C.F)≠0) : (fork C cs).addr x = Sum.inr (code C.F x,(cs (code C.F x)).addr x) := by
  exact if_neg h

def cuts : {m : ℕ} → {P : Finset Plane} → Tree r L m P → Finset PP
  | _, _, .leaf _ => ∅
  | _, _, .fork C child => ((univ.image C.F) ∪ C.ranks.cuts) ∪ univ.biUnion (fun b => (child b).cuts)

private theorem cost_union (S T : Finset PP) : TestCost (S ∪ T) ≤ TestCost S + TestCost T := by
  have h := sum_union_inter (s₁ := S) (s₂ := T) (f := MvPolynomial.totalDegree)
  exact Nat.le.intro h

private theorem cost_union' {α : Type*} (s : Finset α) (F : α → Finset PP) :
    TestCost (s.biUnion F) ≤ ∑ i ∈ s, TestCost (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [TestCost]
  | insert a s ha ih => rw [biUnion_insert,sum_insert ha]; exact (cost_union ..).trans (Nat.add_le_add_left ih _)

theorem factor_cost {α : Type*} [Fintype α] (F : α → PP) : TestCost (univ.image F) ≤ cost F := by
  change TestCost (univ.image F) ≤ ∑ i, (F i).totalDegree
  rw [show univ.image F = univ.biUnion (fun b => {F b}) by ext; simp [eq_comm]]
  exact (cost_union' ..).trans (by simp [TestCost])

theorem bits_card (hr : 0 < r) : Fintype.card (Bits r) ≤ 4*r^2 := by
  simpa [Bits,Bin,Fintype.card_fun,mul_pow] using (steps_spec 2 r hr).2

theorem cuts_cost (hr : 0 < r) (T : Tree r L m P) : TestCost T.cuts ≤ (32*r^2)^m := by
  induction T with
  | leaf => simp [cuts,TestCost]
  | @fork P k C child ih =>
    refine (cost_union ..).trans ((Nat.add_le_add (cost_union ..) (cost_union' ..)).trans ?_)
    have hdeg := (factor_cost C.F).trans C.deg
    have hRank := C.ranks.cost_le
    have hsum : (∑ b, TestCost (child b).cuts) ≤ 4*r^2*(32*r^2)^k := calc
      _ ≤ ∑ _ : Bits r, (32*r^2)^k := sum_le_sum fun b _ => ih b
      _ = _ := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (bits_card hr)
    have h1 : 1 ≤ (32*r^2)^k := Nat.pow_pos (by positivity)
    have h2 : (r^2)^k ≤ (32*r^2)^k := Nat.pow_le_pow_left (by omega) _
    have h3 : r ≤ r^2 := by nlinarith only [Nat.mul_le_mul_left r hr]
    rw [pow_succ (32*r^2)]; have hRank' := hRank.trans_eq (pow_succ (r^2) k)
    nlinarith only [hdeg,hRank',hsum,h3,Nat.mul_le_mul_right (r^2) h2,Nat.mul_le_mul_right (r^2) h1]

private theorem mem_own {F : Family r} {x : Plane} (hx : x ∈ P) (hn : eval x (wall F) ≠ 0) :
    x ∈ pool P F (code F x) := mem_filter.mpr ⟨hx,(mem_leaf_iff ..).mpr ⟨hn,rfl⟩⟩

theorem sep (T : Tree r L m P) {x y : Plane} (hx : x ∈ P) (hy : y ∈ P) (h : Reads T.cuts x y) : T.addr x = T.addr y := by
  induction T with
  | leaf => rfl
  | fork C child ih =>
    have f (j) := h (C.F j) (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j))))
    have hw : eval x (wall C.F) ≠ 0 ↔ eval y (wall C.F) ≠ 0 := by
      rw [eval_wall_ne_zero,eval_wall_ne_zero]; exact forall_congr' fun j => not_congr (f j).1
    have hcode : code C.F x = code C.F y := funext fun j => decide_eq_decide.mpr (f j).2
    by_cases hn : eval x (wall C.F) = 0
    · have hn' := (not_congr hw).mp (not_not.mpr hn)
      rw [addr_wall _ _ hn, addr_wall _ _ (not_not.mp hn')]; apply congrArg Sum.inl
      exact C.ranks.sep _ hx _ hy fun p hp => h _ (mem_union_left _ (mem_union_right _ hp))
    · have hn' := hw.mp hn
      rw [addr_open _ _ hn,addr_open _ _ hn']; apply congrArg Sum.inr
      let get (b : Bits r) := (child b).addr
      change (code C.F x,get (code C.F x) x) = (code C.F y,get (code C.F y) y)
      rw [hcode]; apply congrArg (Prod.mk _)
      apply ih _ (hcode ▸ mem_own hx hn) (mem_own hy hn')
      exact fun p hp => h _ (mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _,hp⟩))

theorem cap (T : Tree r L m P) (j : Addr r m) : (P.filter fun x => T.addr x=j).card ≤ L := by
  induction T with
  | leaf hc => exact (card_filter_le ..).trans hc
  | @fork P k C child ih =>
    cases j with
    | inl a =>
      refine (card_le_card (t := P.filter fun x => C.ranks.addr x=a) ?_).trans (C.ranks.cap a)
      intro x hx; obtain ⟨hx,he⟩ := mem_filter.mp hx
      by_cases hn : eval x (wall C.F)=0
      · exact mem_filter.mpr ⟨hx,Sum.inl.inj ((addr_wall C child hn).symm.trans he)⟩
      · rw [addr_open _ _ hn] at he; contradiction
    | inr pair =>
      obtain ⟨b,j⟩ := pair
      refine (card_le_card (t := (pool P C.F b).filter fun x => (child b).addr x=j) ?_).trans (ih b j)
      intro x hx; obtain ⟨hx,he⟩ := mem_filter.mp hx
      by_cases hn : eval x (wall C.F)=0
      · rw [addr_wall _ _ hn] at he; contradiction
      · rw [addr_open _ _ hn] at he; obtain ⟨hb,he⟩ := Prod.mk.inj (Sum.inr.inj he); subst b
        exact mem_filter.mpr ⟨mem_own (mem_filter.mp hx).1 hn,(Prod.mk.inj (Sum.inr.inj he)).2⟩

end Tree
end
end PacketBlock
