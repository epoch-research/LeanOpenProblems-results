import Submission.W3Plain
import Submission.W3Cross
import Submission.W3Pad
import Submission.W3Average

/-! # Open two-swap packing forces the characteristic-two word identity approximately -/

namespace Erdos713.W3
open Finset Fintype Erdos713.W3.Path
open scoped Classical
variable {X : Type*}

/-- A failed identity along a fully valid collision-free path gives one open swap. -/
private theorem swap_of_violation {f : X → Equiv.Perm X} {ok : X → X → Prop}
    {U V W : Finset X} {d e x a : X} (hl : Latin f ok)
    (hp : plain f ok U V W d e x a) (hc : cross f ok W d e x a) (hv : violation f d e x a) :
    ∃ s : Swap X X X, s.Proper ∧ s.In (table f ok) ∧ s.Avoid U V W := by
  rcases hp with ⟨had,hae,hde,ha,hd,he,hd₁,he₁,he₂,hUx,hU₁,hU₂,hV₀,hV₁,hV₂,hWa,hWd,hWe⟩
  rcases hc with ⟨hxx,hyd,b,hWb,hb,hfb⟩
  let s : Swap X X X := ⟨x, x1 f d x a, x2 f d e x, y0 f x a, y1 f d x,
    y2 f d e x a, a, d, e, b⟩
  have dx1 : f d (x1 f d x a) = y0 f x a := (f d).apply_symm_apply _
  have ex2 : f e (x2 f d e x) = y1 f d x := (f e).apply_symm_apply _
  have hy₀₁ : y0 f x a ≠ y1 f d x := fun h => had (hl ha hd h)
  have hx₀₁ : x ≠ x1 f d x a := fun h => hy₀₁ (dx1.symm.trans (congrArg (f d) h.symm))
  have hx₀₂ : x ≠ x2 f d e x := fun h => hde (hl hd he (ex2.symm.trans (congrArg (f e) h.symm)))
  have hy₀₂ : y0 f x a ≠ y2 f d e x a := fun h => hde (hl hd₁ he₁ (dx1.trans h))
  have hy₁₂ : y1 f d x ≠ y2 f d e x a := fun h => hxx ((f e).injective (ex2.trans h)).symm
  have hab : a ≠ b := fun h => hv (h ▸ hfb)
  have hdb : d ≠ b := fun h => hyd (h ▸ hfb.symm)
  have heb : e ≠ b := fun h => hy₁₂ (ex2.symm.trans (h ▸ hfb))
  refine ⟨s, ?_, ?_, ?_⟩
  · simp [Swap.Proper, s, *]
  · exact ⟨⟨ha, rfl⟩, ⟨hd, rfl⟩, ⟨hd₁, dx1⟩, ⟨he₁, rfl⟩, ⟨he₂, ex2⟩, ⟨hb, hfb⟩⟩
  · exact ⟨hUx, hU₁, hU₂, hV₀, hV₁, hV₂, hWa, hWd, hWe, hWb⟩

private lemma cnt_le_or [Fintype X] (P Q R : X → Prop) (h : ∀ x, P x → Q x ∨ R x) :
    cnt P ≤ cnt Q + cnt R := by
  classical
  unfold cnt
  exact (card_le_card (t := (univ.filter Q ∪ univ.filter R)) <| by
    intro x hx
    simpa only [mem_union, mem_filter_univ] using h x (mem_filter.mp hx).2).trans (card_union_le ..)

/-- Quantitative bound when a fixed set of coordinates meets every open swap. -/
theorem err_le_of_blocked [Fintype X] {f : X → Equiv.Perm X} {ok : X → X → Prop}
    (hl : Latin f ok) (U V W : Finset X)
    (hb : ¬ ∃ s : Swap X X X, s.Proper ∧ s.In (table f ok) ∧ s.Avoid U V W) :
    err f ≤ 7 * card X ^ 2 * miss ok + (5 + 3*U.card + 3*V.card + 4*W.card) * card X ^ 3 := by
  have h (d e x : X) : cnt (fun a => violation f d e x a) ≤
      cnt (fun a => ¬plain f ok U V W d e x a) + cnt (fun a => ok a x ∧ ¬cross f ok W d e x a) := by
    apply cnt_le_or
    intro a hv
    by_cases hp : plain f ok U V W d e x a
    · exact Or.inr ⟨hp.2.2.2.1, fun hc => hb (swap_of_violation hl hp hc hv)⟩
    · exact Or.inl hp
  calc
    _ ≤ ∑ d, ∑ e, ∑ x, (cnt (fun a => ¬plain f ok U V W d e x a) +
        cnt (fun a => ok a x ∧ ¬cross f ok W d e x a)) :=
      sum_le_sum fun d _ => sum_le_sum fun e _ => sum_le_sum fun x _ => h d e x
    _ = _ := by simp only [sum_add_distrib]
    _ ≤ _ := add_le_add (count_not_plain f ok U V W) (count_not_cross (W := W) hl)
    _ = _ := by ring

private lemma card_three (a b c : X) : ({a,b,c} : Finset X).card ≤ 3 := by
  simpa using (card_insert_le a {b,c}).trans (Nat.add_le_add_right (card_insert_le b {c}) 1)

private lemma card_four (a b c d : X) : ({a,b,c,d} : Finset X).card ≤ 4 :=
  (card_insert_le ..).trans (Nat.add_le_add_right (card_three ..) _)

private lemma block_disjoint {A : Type*} [DecidableEq A] {k : ℕ} (F : Fin k → Finset A)
    (i : Fin k) (B : Finset A) (hh : ∀ x ∈ B, x ∉ univ.biUnion F) : Disjoint B (F i) :=
  disjoint_left.mpr fun x hx hx' => hh x hx (mem_biUnion.mpr ⟨i,mem_univ i,hx'⟩)

/-- Greedy packing versus finite coordinate blocking. -/
theorem blocked_of_not_packed {Y D : Type*} {T : X → Y → D → Prop} (k : ℕ)
    (hn : ¬ Packed T k) : ∃ (U : Finset X) (V : Finset Y) (W : Finset D),
    U.card ≤ 3*k ∧ V.card ≤ 3*k ∧ W.card ≤ 4*k ∧
      ¬ ∃ s : Swap X Y D, s.Proper ∧ s.In T ∧ s.Avoid U V W := by
  classical
  induction k with
  | zero => exact (hn ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩).elim
  | succ k ih =>
    by_cases h : Packed T k
    · obtain ⟨σ, hσ, hj⟩ := h
      let U := univ.biUnion fun i : Fin k => (σ i).xset
      let V := univ.biUnion fun i : Fin k => (σ i).yset
      let W := univ.biUnion fun i : Fin k => (σ i).dset
      have cu : U.card ≤ 3*k := calc
        _ ≤ ∑ i : Fin k, (σ i).xset.card := card_biUnion_le
        _ ≤ ∑ _i : Fin k, 3 := sum_le_sum fun _ _ => card_three ..
        _ = _ := by simp [Nat.mul_comm]
      have cv : V.card ≤ 3*k := calc
        _ ≤ ∑ i : Fin k, (σ i).yset.card := card_biUnion_le
        _ ≤ ∑ _i : Fin k, 3 := sum_le_sum fun _ _ => card_three ..
        _ = _ := by simp [Nat.mul_comm]
      have cw : W.card ≤ 4*k := calc
        _ ≤ ∑ i : Fin k, (σ i).dset.card := card_biUnion_le
        _ ≤ ∑ _i : Fin k, 4 := sum_le_sum fun _ _ => card_four ..
        _ = _ := by simp [Nat.mul_comm]
      refine ⟨U,V,W,by omega,by omega,by omega,?_⟩
      rintro ⟨s,hs,ht,ha⟩
      apply hn
      refine ⟨Fin.cons s σ, fun i => ?_, fun i j hij => ?_⟩
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact ⟨hs,ht⟩
        · simpa using hσ i
      · have hj' (i : Fin k) : Disjoint s.xset (σ i).xset ∧ Disjoint s.yset (σ i).yset ∧
            Disjoint s.dset (σ i).dset := by
          rcases ha with ⟨hu₀,hu₁,hu₂,hv₀,hv₁,hv₂,hw₀,hw₁,hw₂,hw₃⟩
          refine ⟨block_disjoint (fun j => (σ j).xset) i s.xset ?_,
            block_disjoint (fun j => (σ j).yset) i s.yset ?_,
            block_disjoint (fun j => (σ j).dset) i s.dset ?_⟩
          · change ∀ x ∈ s.xset, x ∉ U
            simpa [Swap.xset] using And.intro hu₀ (And.intro hu₁ hu₂)
          · change ∀ x ∈ s.yset, x ∉ V
            simpa [Swap.yset] using And.intro hv₀ (And.intro hv₁ hv₂)
          · change ∀ x ∈ s.dset, x ∉ W
            simpa [Swap.dset] using And.intro hw₀ (And.intro hw₁ (And.intro hw₂ hw₃))
        revert hij
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · simpa using fun _ => hj' _
        · intro _; exact ⟨(hj' i).1.symm, (hj' i).2.1.symm, (hj' i).2.2.symm⟩
        · simpa using hj i j
    · obtain ⟨U,V,W,hu,hv,hw,hb⟩ := ih h
      exact ⟨U,V,W,by omega,by omega,by omega,hb⟩

/-- The raw two-swap word disagreement count is small in a near-full Latin table
which forbids a packing of `k` open swaps. -/
theorem err_le_of_not_packed [Fintype X] {f : X → Equiv.Perm X} {ok : X → X → Prop}
    (hl : Latin f ok) {k : ℕ} (hp : ¬ Packed (table f ok) k) :
    err f ≤ 7 * card X ^ 2 * miss ok + (5 + 34*k) * card X ^ 3 := by
  obtain ⟨U,V,W,hu,hv,hw,hb⟩ := blocked_of_not_packed k hp
  refine (err_le_of_blocked hl U V W hb).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
  omega

end Erdos713.W3
