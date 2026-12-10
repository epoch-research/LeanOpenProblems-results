import Submission.TidyPath

/-! An overfull endpoint fiber is rich. For `Common.Rich` it suffices to bound
all paths hitting a prescribed forbidden set, without explicitly constructing a packing. -/

namespace E571.TidyProof
open Finset
variable {V : Type} {G : SimpleGraph V} (B : System G)

open scoped Classical in
noncomputable def failing (j H : ℕ) : Finset (Word V j) :=
  (B.pool j).filter fun p ↦ H < (B.fiber j (atPos p 0 (by omega)) (atPos p j le_rfl)).card

def threshold (M j L : ℕ) := M + M*(j+1)*(L*L)

open scoped Classical in
theorem heavy_rich [Fintype V] {j L M : ℕ} (hj : 0 < j) (hb : B.Bounded (j-1) L)
    {p : Word V j} (hp : p ∈ failing B j (threshold M j L)) :
    Rich G j M (atPos p 0 (by omega)) (atPos p j le_rfl) := by
  classical
  let x := atPos p 0 (by omega)
  let y := atPos p j le_rfl
  let S := B.fiber j x y
  have hfail : threshold M j L < S.card := (mem_filter.mp hp).2
  have hinj := (B.valid (mem_filter.mp hp).1).2
  have hxy : x ≠ y := by
    intro he
    have := congrArg Fin.val (hinj he)
    change 0 = j at this
    omega
  have hlist (q) (hq : q ∈ S) : List.ofFn q ∈ paths G j ∧ Ends (List.ofFn q) x y := by
    obtain ⟨hm,hx,hy⟩ := (B.mem_fiber).mp hq
    have hv := B.valid hm
    exact ⟨list_mem_paths hv.1 hv.2, hx ▸ hy ▸ list_ends q⟩
  refine ⟨hxy, ?_,?_⟩
  · have h₁ : M ≤ S.card := (Nat.le_add_right ..).trans hfail.le
    exact h₁.trans (card_le_card_of_injOn List.ofFn (fun q hq ↦ mem_filter.mpr (hlist q hq))
      List.ofFn_injective.injOn)
  · intro Z hZ
    let block (w : V) (i : Fin (j+1)) := S.filter fun q ↦ 0 < i.val ∧ i.val < j ∧ q i = w
    have hbc (w i) : (block w i).card ≤ L*L := by
      by_cases h : 0 < i.val ∧ i.val < j
      · apply (B.cut_bound (a := i.val) h.2.le _ x w y ?_).trans
        · exact Nat.mul_le_mul (hb _ (by omega) ..) (hb _ (by omega) ..)
        · intro q hq
          obtain ⟨hm,-,-,he⟩ := mem_filter.mp hq
          exact ⟨hm,he⟩
      · simp only [block, ← and_assoc, h, false_and, filter_false, card_empty, Nat.zero_le]
    let E := (Z ×ˢ (univ : Finset (Fin (j+1)))).biUnion fun b ↦ block b.1 b.2
    have hE : E.card ≤ M*(j+1)*(L*L) := calc
      _ ≤ _ := card_biUnion_le_card_mul _ _ (L*L) fun b _ ↦ hbc b.1 b.2
      _ ≤ _ := by simp only [card_product,card_univ,Fintype.card_fin]; gcongr
    obtain ⟨q,hq,hqe⟩ := exists_mem_notMem_of_card_lt_card (s := E) (t := S)
      (by dsimp [threshold] at hfail; omega)
    obtain ⟨hm,he⟩ := hlist q hq
    refine ⟨List.ofFn q,hm,he,?_⟩
    intro w hw hwZ
    obtain ⟨i,hi,hpos,hw⟩ := list_interior hw
    apply hqe
    let b : V × Fin (j+1) := (w,⟨i,by omega⟩)
    exact mem_biUnion.mpr ⟨b,mem_product.mpr ⟨hwZ,mem_univ _⟩,mem_filter.mpr ⟨hq,hpos,hi,hw⟩⟩

end E571.TidyProof
