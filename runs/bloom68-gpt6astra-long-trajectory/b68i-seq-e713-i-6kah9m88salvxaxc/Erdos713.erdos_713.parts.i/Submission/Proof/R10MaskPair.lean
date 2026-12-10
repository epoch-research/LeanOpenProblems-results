import Submission.Proof.F160BroomMask
import Submission.Proof.Mask28Patch

/-! Actual two-shore M-cleanliness. The row maps below are global physical
vertices, never independently cloned exterior labels. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset Cleanup MaskCleanup ActualContext
namespace Density160
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V]

def transpose {k : ℕ} (M : LabeledMask k) : LabeledMask k :=
  (M.2.1, M.1, M.2.2.image Prod.swap)

theorem occurs_transpose {k : ℕ} {M : LabeledMask k} {J : SimpleGraph V}
    {A B : Finset V} (h : Occurs J M A B) : Occurs J (transpose M) B A := by
  obtain ⟨r,c,h⟩ := h
  refine ⟨c,r,?_⟩
  intro a b hab
  obtain ⟨⟨x,y⟩,hxy,he⟩ := mem_image.mp hab
  have hx : x = b.val := congrArg Prod.snd he
  have hy : y = a.val := congrArg Prod.fst he
  exact (h b a (by simpa [hx,hy] using hxy)).symm

theorem broom_transpose : F160.Masks.Broom.mask1 = transpose F160.Masks.Broom.mask0 := by
  unfold transpose F160.Masks.Broom.mask0 F160.Masks.Broom.mask1
  decide +kernel

theorem occurs_broom (J : SimpleGraph V) (A B : Finset V)
    (r : Fin 4 → V) (c : Fin 2 → V)
    (hr : Function.Injective r) (hc : Function.Injective c)
    (hA : ∀ i, r i ∈ A) (hB : ∀ i, c i ∈ B)
    (h00 : J.Adj (r 0) (c 0)) (h01 : J.Adj (r 0) (c 1))
    (h10 : J.Adj (r 1) (c 0)) (h11 : J.Adj (r 1) (c 1))
    (h20 : J.Adj (r 2) (c 0)) (h31 : J.Adj (r 3) (c 1)) :
    Occurs J F160.Masks.Broom.mask0 A B := by
  let ci : F160.Masks.Broom.mask0.2.1 → Fin 2 := fun j => ⟨j.val.val, by
    have hj : j.val = 0 ∨ j.val = 1 := by
      simpa only [F160.Masks.Broom.mask0, mem_insert, mem_singleton] using j.property
    rcases hj with hj | hj <;> rw [hj] <;> decide⟩
  refine ⟨⟨fun i => ⟨r i.val,hA i.val⟩,?_⟩,
    ⟨fun j => ⟨c (ci j),hB (ci j)⟩,?_⟩,?_⟩
  · intro a b h
    exact Subtype.ext (hr (congrArg Subtype.val h))
  · intro a b h
    apply Subtype.ext
    apply Fin.ext
    have he := congrArg (fun t : Fin 2 => t.val) (hc (congrArg Subtype.val h))
    exact he
  · rintro ⟨i,hi⟩ ⟨j,hj⟩ hij
    fin_cases i <;> fin_cases j <;>
      simp_all [F160.Masks.Broom.mask0, ci]

/-- Removing two shared rows leaves no distinct residual representatives. -/
def PairClean (A B : Finset V) : Prop :=
  ∀ a ∈ A ∩ B, ∀ b ∈ A ∩ B, a ≠ b →
  ∀ c ∈ A, c ≠ a → c ≠ b → ∀ d ∈ B, d ≠ a → d ≠ b → c = d

theorem pairClean_symm {A B : Finset V} (h : PairClean A B) : PairClean B A := by
  intro a ha b hb hab c hc hca hcb d hd hda hdb
  exact (h a (by simpa [inter_comm] using ha) b (by simpa [inter_comm] using hb)
    hab d hd hda hdb c hc hca hcb).symm

theorem pairClean_of_no_broom (J : SimpleGraph V) (rows cols A B : Finset V)
    (u v : V) (hu : u ∈ cols) (hv : v ∈ cols) (huv : u ≠ v)
    (hA : A ⊆ rows) (hB : B ⊆ rows)
    (ha : ∀ a ∈ A, J.Adj a u) (hb : ∀ b ∈ B, J.Adj b v)
    (hclean : ¬ Occurs J F160.Masks.Broom.mask0 rows cols) : PairClean A B := by
  intro a hia b hib hab c hc hca hcb d hd hda hdb
  by_contra hcd
  have hr : Function.Injective (![a,b,c,d] : Fin 4 → V) := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all
  have hcc : Function.Injective (![u,v] : Fin 2 → V) := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all
  apply hclean
  apply occurs_broom J rows cols ![a,b,c,d] ![u,v] hr hcc
  · intro i; fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    · exact hA (mem_inter.mp hia).1
    · exact hA (mem_inter.mp hib).1
    · exact hA hc
    · exact hB hd
  · intro i; fin_cases i <;> simp_all
  · exact ha a (mem_inter.mp hia).1
  · exact hb a (mem_inter.mp hia).2
  · exact ha b (mem_inter.mp hib).1
  · exact hb b (mem_inter.mp hib).2
  · exact ha c hc
  · exact hb d hd

/-- The exact two-neighborhood rigidity used on BOTH physical patch shores. -/
theorem pairClean_rigid {A B : Finset V} (h : PairClean A B)
    (hA : 3 ≤ A.card) (hB : 3 ≤ B.card) (hI : 2 ≤ (A ∩ B).card) :
    A = B ∧ A.card = 3 := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (by omega : 1 < (A ∩ B).card)
  have hc2 : ({a,b} : Finset V).card = 2 := by simp [hab]
  obtain ⟨c,hc,hcab⟩ := exists_mem_notMem_of_card_lt_card (by omega : ({a,b} : Finset V).card < A.card)
  have hca : c ≠ a := by simpa using (not_or.mp (by simpa using hcab : ¬ (c=a ∨ c=b))).1
  have hcb : c ≠ b := (not_or.mp (by simpa using hcab : ¬ (c=a ∨ c=b))).2
  obtain ⟨d,hd,hdab⟩ := exists_mem_notMem_of_card_lt_card (by omega : ({a,b} : Finset V).card < B.card)
  have hda : d ≠ a := (not_or.mp (by simpa using hdab : ¬ (d=a ∨ d=b))).1
  have hdb : d ≠ b := (not_or.mp (by simpa using hdab : ¬ (d=a ∨ d=b))).2
  have hcd := h a ha b hb hab c hc hca hcb d hd hda hdb
  subst d
  have heA : A = {a,b,c} := by
    ext w
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hw
      by_cases hwa : w = a
      · exact Or.inl hwa
      by_cases hwb : w = b
      · exact Or.inr (Or.inl hwb)
      exact Or.inr (Or.inr (h a ha b hb hab w hw hwa hwb c hd hca hcb))
    · rintro (rfl | rfl | rfl)
      · exact (mem_inter.mp ha).1
      · exact (mem_inter.mp hb).1
      · exact hc
  have heB : B = {a,b,c} := by
    ext w
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hw
      by_cases hwa : w = a
      · exact Or.inl hwa
      by_cases hwb : w = b
      · exact Or.inr (Or.inl hwb)
      exact Or.inr (Or.inr (h a ha b hb hab c hc hca hcb w hw hwa hwb).symm)
    · rintro (rfl | rfl | rfl)
      · exact (mem_inter.mp ha).2
      · exact (mem_inter.mp hb).2
      · exact hd
  exact ⟨heA.trans heB.symm, by simp [heA,hab,hca.symm,hcb.symm]⟩

end
end Density160
