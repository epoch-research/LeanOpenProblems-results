import Submission.CaptureBase

/-! # Deterministic weighted anchor sampling and second moments -/
namespace E713.Capture
open Finset Function SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*}

abbrev row (R : V → V → Prop) (A : Finset V) (s : V) := A.filter (R s)
def pairs (R : V → V → Prop) (S A : Finset V) := (S ×ˢ A).filter (fun p => R p.1 p.2)
lemma card_pairs (R : V → V → Prop) (S A : Finset V) : (pairs R S A).card = ∑ s ∈ S, (row R A s).card := by
  simp only [pairs,card_filter,sum_product,row]
lemma card_pairs_swap {R : V → V → Prop} (sym : ∀ ⦃x y⦄, R x y → R y x) (S A : Finset V) :
    (pairs R S A).card = (pairs R A S).card := by
  simp only [card_pairs,row,card_filter]; rw [sum_comm]; apply sum_congr rfl; intro y _; apply sum_congr rfl; intro x _; rw [show R x y ↔ R y x from ⟨fun h => sym h,fun h => sym h⟩]

/-- Delete both low-degree sides. Here and below densities are expressed by integer reciprocals. -/
lemma dense_rows {R : V → V → Prop} (sym : ∀ ⦃x y⦄, R x y → R y x) (A : Finset V) {d : ℕ}
    (dens : A.card^2 ≤ d * (pairs R A A).card) :
    ∃ U ⊆ A, (∀ s ∈ U, A.card ≤ 4*d*(row R A s).card) ∧ A.card^2 ≤ 2*d*(pairs R U U).card := by
  let U := A.filter fun s => A.card ≤ 4*d*(row R A s).card
  let L := A \ U
  have low : 4*d*(pairs R L A).card ≤ A.card^2 := by
    rw [card_pairs,mul_sum]
    calc _ ≤ ∑ _s ∈ L, A.card := sum_le_sum fun s hs => by
           have := mem_sdiff.mp hs; exact le_of_not_ge fun h => this.2 (mem_filter.mpr ⟨this.1,h⟩)
         _ ≤ _ := by simpa [sq] using Nat.mul_le_mul_right A.card (card_le_card (sdiff_subset : L ⊆ A))
  have cover : pairs R A A ⊆ pairs R U U ∪ pairs R L A ∪ pairs R A L := by
    rintro ⟨x,y⟩ h; simp only [pairs,mem_filter,mem_product,mem_union,L,mem_sdiff] at h ⊢; tauto
  have le := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  rw [card_pairs_swap sym A L] at le
  have le' := Nat.mul_le_mul_left (4*d) le
  refine ⟨U,filter_subset ..,fun _ h => (mem_filter.mp h).2,?_⟩
  linarith only [le',low,dens]

/-- Choose distinct anchors by averaging a nonnegative score, one anchor at a time.
`bad F` can include labels incompatible with previous anchors. -/
theorem sampleAnchors (A U : Finset V) (R : V → V → Prop) (w : V → ℕ) (c : ℕ)
    (bad : Finset V → Finset V) (pos : 0 < ∑ x ∈ U, w x) (ha : 0 < A.card)
    (eligible : ∀ F : Finset V, F.card ≤ 8 → ∀ x ∈ U, A.card ≤ c * (row R (A \ bad F) x).card)
    (self : ∀ F, F ⊆ bad F) (ok : V → V → Prop) (sym : ∀ ⦃x y⦄, ok x y → ok y x)
    (compat : ∀ F x, x ∉ bad F → ∀ y ∈ F, ok x y) :
    ∃ (t : Ln ↪ V) (S : Finset V), S ⊆ U ∧ (∀ l, t l ∈ A) ∧
      (∀ i j, i ≠ j → ok (t i) (t j)) ∧ (∀ x ∈ S, ∀ l, R x (t l)) ∧
      (∑ x ∈ U, w x) ≤ c^8 * ∑ x ∈ S, w x := by
  have iter (k : ℕ) (hk : k ≤ 8) : ∃ (t : Fin k ↪ V) (S : Finset V), S ⊆ U ∧ (∀ l, t l ∈ A) ∧
      (∀ i j, i ≠ j → ok (t i) (t j)) ∧ (∀ x ∈ S, ∀ l, R x (t l)) ∧
      (∑ x ∈ U, w x) ≤ c^k * ∑ x ∈ S, w x := by
    induction k with
    | zero => exact ⟨⟨Fin.elim0, fun i => i.elim0⟩,U,Subset.rfl,fun i => i.elim0,fun i => i.elim0,fun _ _ i => i.elim0,by simp⟩
    | succ k ih =>
      obtain ⟨t,S,hS,ht,hok,hr,hw⟩ := ih (by omega)
      let F := univ.image t
      let B := A \ bad F
      have incl (i : Fin k) : t i ∈ F := mem_image_of_mem _ (mem_univ i)
      have elig (x) (hx : x ∈ S) := eligible F (card_image_le.trans (by simpa using (show k ≤ 8 by omega))) x (hS hx)
      have sn : S.Nonempty := by by_contra! h; simp_all
      have bn : B.Nonempty := by
        obtain ⟨x,hx⟩ := sn; have e := elig x hx
        by_contra h; rw [not_nonempty_iff_eq_empty] at h; change A.card ≤ c * (row R B x).card at e; simp only [row,h,filter_empty,card_empty,mul_zero] at e; omega
      let S' (y : V) := S.filter fun x => R x y
      have avg : (∑ _y ∈ B, ∑ x ∈ S, w x) ≤ ∑ y ∈ B, c * ∑ x ∈ S' y, w x := calc
        _ ≤ A.card * ∑ x ∈ S, w x := by simp only [sum_const,nsmul_eq_mul]; gcongr; exact card_le_card sdiff_subset
        _ ≤ ∑ x ∈ S, (c * (row R B x).card) * w x := by rw [mul_sum]; exact sum_le_sum fun x hx => Nat.mul_le_mul_right _ (elig x hx)
        _ = _ := by simp only [row,card_filter,mul_assoc,Finset.sum_mul,mul_sum,S',sum_filter,ite_mul,one_mul,zero_mul,mul_ite,mul_zero]; rw [sum_comm]
      obtain ⟨y,hy,wy⟩ := exists_le_of_sum_le bn avg
      have hy' := mem_sdiff.mp hy
      have ny (i : Fin k) : y ≠ t i := fun h => hy'.2 (self F (h ▸ incl i))
      have coy (i : Fin k) := compat F y hy'.2 _ (incl i)
      let u : Fin (k+1) → V := Fin.cons y t
      have ui : Injective u := by
        intro i j e; cases i using Fin.cases <;> cases j using Fin.cases
        · rfl
        · exact (ny _ e).elim
        · exact (ny _ e.symm).elim
        · exact congrArg Fin.succ (t.injective e)
      refine ⟨⟨u,ui⟩,S' y,(filter_subset ..).trans hS,?_,?_,?_,?_⟩
      · intro i; cases i using Fin.cases; exact hy'.1; exact ht _
      · intro i j h; cases i using Fin.cases <;> cases j using Fin.cases
        · exact (h rfl).elim
        · exact coy _
        · exact sym (coy _)
        · exact hok _ _ (fun e => h (congrArg Fin.succ e))
      · intro x hx i; cases i using Fin.cases; exact (mem_filter.mp hx).2; exact hr x (mem_filter.mp hx).1 _
      · rw [pow_succ,mul_assoc]; exact hw.trans (Nat.mul_le_mul_left _ wy)
  exact iter 8 le_rfl

variable [Fintype V]
abbrev nbrs (Γ : SimpleGraph V) (S : Finset V) (b : V) := row Γ.Adj S b
abbrev moment (Γ : SimpleGraph V) (S : Finset V) := ∑ b, (nbrs Γ S b).card^2
lemma weight_id (Γ : SimpleGraph V) (S : Finset V) (w : V → ℕ) :
    (∑ x ∈ S, ∑ b ∈ N Γ x, w b) = ∑ b, (nbrs Γ S b).card * w b := by
  have h (x : V) : (∑ b ∈ N Γ x, w b) = ∑ b, if Γ.Adj b x then w b else 0 := by
    rw [← sum_filter]; congr 1; ext; simp [Γ.adj_comm]
  simp_rw [h]; rw [sum_comm]; simp only [nbrs,row,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
lemma wedge_id (Γ : SimpleGraph V) (S : Finset V) : moment Γ S = ∑ x ∈ S, ∑ y ∈ S, cg Γ x y := by
  have hh (x y : V) : cg Γ x y = ∑ b, if Γ.Adj b x ∧ Γ.Adj b y then 1 else 0 := by
    rw [← common_card,sum_boole]; congr 1; ext; simp [Γ.adj_comm]
  simp_rw [hh]; simp only [moment,nbrs,row,card_filter,sq,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]; apply sum_congr rfl; intro x _; rw [sum_comm]; apply sum_congr rfl; intro y _
  by_cases h : Γ.Adj y x <;> simp [h]

end
end E713.Capture
