import Submission.Peel713Uniform
import Submission.Book713.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Adapter for the independent D9 covered-pair count
`Book713.HasBookAt` chooses 18 interior labels separately from the two spine
ends. This is equivalent to the ordinary injective-copy definition in peeling.
The actual ordered covered sets agree, not merely their ambient upper bounds. -/
namespace Erdos713.Peel
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*}

private def interiors : Fin 9 × Bool ↪ BRole where
  toFun | (i,false) => .a i | (i,true) => .b i
  inj' := by rintro ⟨i,(_|_)⟩ ⟨j,(_|_)⟩ h <;> simp_all

theorem hasBookAt_valid {G : SimpleGraph V} {b : Book V} (hb : Valid G b) : Book713.HasBookAt G 9 (b .l) (b .r) := by
  refine ⟨hb (show arc .l .r from trivial),interiors.trans b,?_,?_⟩
  · rintro ⟨i,(_|_)⟩ <;> constructor <;> exact b.injective.ne (by decide +revert)
  · intro i; exact ⟨hb (show arc .l (.a i) from trivial),hb (show arc (.a i) (.b i) from rfl),hb (show arc (.b i) .r from trivial)⟩

theorem valid_of_hasBookAt {G : SimpleGraph V} {x y : V} (h : Book713.HasBookAt G 9 x y) :
    ∃ b : Book V, b .l = x ∧ b .r = y ∧ Valid G b := by
  obtain ⟨hxy,f,avoid,page⟩ := h
  let em : BRole → V | .l => x | .r => y | .a i => f (i,false) | .b i => f (i,true)
  have hei : Function.Injective em := by
    have hne := hxy.ne
    rintro (_|_|i|i) (_|_|j|j) he <;> simp only [em] at he <;> first
      | rfl
      | exact (hne he).elim
      | exact (hne he.symm).elim
      | exact ((avoid _).1 he).elim
      | exact ((avoid _).2 he).elim
      | exact ((avoid _).1 he.symm).elim
      | exact ((avoid _).2 he.symm).elim
      | solve | simp_all [Prod.ext_iff]
  refine ⟨⟨em,hei⟩,rfl,rfl,?_⟩
  rintro (_|_|i|i) (_|_|j|j) ha <;> first
    | exact False.elim ha
    | exact hxy
    | exact (page j).1
    | exact (page i).2.2
    | exact (show i = j from ha) ▸ (page i).2.1

theorem free_iff_bookFree (G : SimpleGraph V) : D9Free G ↔ Book713.BookFree G 9 := by
  rw [free_iff]; constructor
  · intro h x y hb; obtain ⟨b,_,_,hv⟩ := valid_of_hasBookAt hb; exact h b hv
  · intro h b hb; exact h _ _ (hasBookAt_valid hb)

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem covered_eq_bookCovered : covered G = Book713.covered G := by
  ext ⟨p,q⟩; rw [mem_covered,Book713.covered,mem_filter_univ]; constructor
  · rintro ⟨hne,y,hy,hz⟩; exact ⟨hne,card_pos.mpr ⟨y,(Book713.mem_cn G).mpr ⟨hy.symm,hz.symm⟩⟩⟩
  · rintro ⟨hne,h⟩; obtain ⟨y,hy⟩ := card_pos.mp h
    obtain ⟨ha,hb⟩ := (Book713.mem_cn G).mp hy; exact ⟨hne,y,ha.symm,hb.symm⟩

omit [DecidableEq V] in
theorem twice_eq_bookDarts : twice G = (Book713.dartCount G : ℝ) := by
  rw [Book713.dartCount_eq,Nat.cast_mul,Nat.cast_ofNat]; exact twice_eq _ _

/-- Standard large-order D9 theorem in the book counter's raw API implies our
entire uniform-in-the-ambient-order coverage input. -/
theorem uniformCoverage_of_book (hc : ∀ r : ℝ, 0 < r → ∃ M : ℕ, ∀ m ≥ M, ∀ L : SimpleGraph (Fin m),
    Book713.BookFree L 9 → (Book713.dartCount L : ℝ)^2/(5*(m : ℝ)) ≤ (Book713.covered L).card + r*(m : ℝ)^2) : UniformCoverage := by
  apply uniform_of_own_order; intro r hr; obtain ⟨M,hM⟩ := hc r hr
  refine ⟨M,?_⟩; intro m hm L hf
  rw [twice_eq_bookDarts,covered_eq_bookCovered]; exact hM m hm L ((free_iff_bookFree L).mp hf)

end
end Erdos713.Peel
