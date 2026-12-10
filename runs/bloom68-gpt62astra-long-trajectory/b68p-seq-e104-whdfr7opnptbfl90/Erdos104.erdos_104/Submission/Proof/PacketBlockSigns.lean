import Submission.Proof.PacketBlockLocus

/-! # Include zero signs at no dimensional cost
Two infinitesimal translates encode a ternary word at finitely many samples.
Different relations and samples can use different translates: no translate
is used to choose a data block.
-/
namespace PacketBlock
noncomputable section
open Finset Set MvPolynomial
open scoped Classical
variable {v b f J A I : Type*} [Fintype b] [Fintype f] [Fintype J] [Fintype A] [Fintype I]

abbrev TestCost (S : Finset (Pol v)) := ∑ p ∈ S, p.totalDegree
abbrev stable (P : Finset (Pol v)) (R : Pt v → Prop) :=
  ∀ z y, R z → (∀ p ∈ P, agrees (eval z p) (eval y p)) → R y

/-- Count ternary cut words. A finite cut-value image is only needed for the
original readings, since their translates are deterministic functions of them. -/
theorem signs_count (P : A → Pol (b ⊕ f)) (R : Pt b → Pt f → Prop)
    (hP : ∀ x u v, R x u → (∀ j, agrees (eval (join x u) (P j)) (eval (join x v) (P j))) → R x v)
    (q : J → Pol (b ⊕ f)) (hf : ∀ x, (readings q x '' {u | R x u}).Finite)
    (x : I → Pt b) (u : I → Pt f) (hs : ∀ a, R (x a) (u a))
    (hi : ∀ a c, (∀ j, agrees (readings q (x a) (u a) j) (readings q (x c) (u c) j)) → a = c) :
    Fintype.card I ≤ boostFactor (Fintype.card b) (Fintype.card f) (4*Fintype.card f+8*cost P) *
      (2*cost q+1)^Fintype.card b := by
  let val (a : I) := readings q (x a) (u a)
  let d (s : I × J) := if val s.1 s.2 = 0 then 1 else |val s.1 s.2|
  obtain ⟨e,he,hm⟩ := common_small d (fun s => by dsimp [d]; split <;> simp_all)
  have small (a : I) (j : J) (h : val a j ≠ 0) : e < |val a j| := by simpa [d,h] using hm (a,j)
  let Q : J ⊕ J → Pol (b ⊕ f) := Sum.elim (fun j => q j + C e) (fun j => q j - C e)
  let lift (r : Pt J) : Pt (J ⊕ J) := Sum.elim (fun j => r j + e) (fun j => r j - e)
  have read (y : Pt b) (v : Pt f) : readings Q y v = lift (readings q y v) := by
    funext k; cases k <;> simp [Q,lift,readings]
  have fin (y : Pt b) : (readings Q y '' {v | R y v}).Finite :=
    ((hf y).image lift).subset fun _ ⟨v,hv,eq⟩ => ⟨_,⟨v,hv,rfl⟩,(read y v).symm.trans eq⟩
  have spec (a : I) (j : J) :
      val a j+e ≠ 0 ∧ val a j-e ≠ 0 ∧ (0 < val a j+e ↔ 0 ≤ val a j) ∧ (0 < val a j-e ↔ 0 < val a j) := by
    rcases lt_trichotomy (val a j) 0 with h | h | h
    · have h' := small a j h.ne; rw [abs_of_neg h] at h'; grind
    · rw [h]; grind
    · have h' := small a j h.ne'; rw [abs_of_pos h] at h'; grind
  have hn (a : I) (k : J ⊕ J) : eval (join (x a) (u a)) (Q k) ≠ 0 := by
    change readings Q _ _ k ≠ 0; rw [read]; cases k with | inl j => exact (spec a j).1 | inr j => exact (spec a j).2.1
  have inj : Function.Injective (fun a => word Q (join (x a) (u a))) := by
    intro a c hh; apply hi; intro j
    have H (k) := decide_eq_decide.mp (congrFun hh k)
    change ∀ k, 0 < readings Q (x a) (u a) k ↔ 0 < readings Q (x c) (u c) k at H
    simp only [read] at H
    have h₁ := (spec a j).2.2.1.symm.trans ((H (.inl j)).trans (spec c j).2.2.1)
    have h₂ := (spec a j).2.2.2.symm.trans ((H (.inr j)).trans (spec c j).2.2.2)
    change agrees (val a j) (val c j); unfold agrees; grind
  have deg : cost Q ≤ 2*cost q := by
    simp only [cost,Fintype.sum_sum_type,Q,Sum.elim_inl,Sum.elim_inr,two_mul]
    exact Nat.add_le_add (sum_le_sum fun j _ => (totalDegree_add ..).trans (by simp only [totalDegree_C,Nat.max_zero]; exact le_rfl))
      (sum_le_sum fun j _ => (totalDegree_sub ..).trans (by simp only [totalDegree_C,Nat.max_zero]; exact le_rfl))
  exact (locus_count P R hP Q fin x u hs hn inj).trans (by gcongr)

end
end PacketBlock
