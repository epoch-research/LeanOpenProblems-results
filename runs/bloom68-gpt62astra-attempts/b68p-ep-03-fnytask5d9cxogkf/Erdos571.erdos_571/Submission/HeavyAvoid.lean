import Submission.HeavyCounting

/-! # Heavy endpoint fibers avoid bounded forbidden sets -/

namespace E571.Heavy

variable {V : Type} {k : ℕ}

def mid (p : Seq V (k+1)) (i : Fin k) : V := p i.succ.castSucc

open Classical in
private theorem split_count (A : Finset (Seq V (k+1))) {f : ℕ} (hb : SegBound A k f)
    (x y z : V) (i : Fin k) :
    ((endsFiber A x y).filter fun p => mid p i = z).card ≤ f^2 := by
  classical
  let a := i.val+1
  let b := k-i.val
  have ha : 0+a ≤ k+1 := by dsimp [a]; omega
  have hab : a+b = k+1 := by dsimp [a,b]; omega
  let S := endsFiber (segments A 0 a ha) x z
  let T := endsFiber (segments A a b hab.le) z y
  have hS : S.card ≤ f := hb 0 a ha (by simp [a]) (by dsimp [a]; omega) x z
  have hT : T.card ≤ f := hb a b hab.le (by dsimp [b]; omega) (Nat.sub_le ..) z y
  calc _ ≤ (S ×ˢ T).card := by
          apply Finset.card_le_card_of_injOn (fun p => (seg p 0 a ha, seg p a b hab.le))
          · intro p hp
            obtain ⟨hf,hm⟩ := Finset.mem_filter.mp hp
            obtain ⟨hp,hx,hy⟩ := Finset.mem_filter.mp hf
            apply Finset.mem_product.mpr
            constructor
            · apply Finset.mem_filter.mpr
              refine ⟨Finset.mem_image_of_mem _ hp, hx, ?_⟩
              exact (congrArg p (Fin.ext (Nat.zero_add a))).trans hm
            · apply Finset.mem_filter.mpr
              refine ⟨Finset.mem_image_of_mem _ hp, ?_, ?_⟩
              · exact hm
              · exact (congrArg p (Fin.ext hab)).trans hy
          · intro p _ q _ he
            funext t
            by_cases ht : t.val ≤ a
            · let u : Fin (a+1) := ⟨t,by omega⟩
              have hu : (⟨0+u.val,by omega⟩ : Fin (k+1+1)) = t := Fin.ext (Nat.zero_add _)
              simpa only [seg,hu] using congrFun (congrArg Prod.fst he) u
            · let u : Fin (b+1) := ⟨t.val-a, by omega⟩
              have hu : (⟨a+u.val,by omega⟩ : Fin (k+1+1)) = t := Fin.ext (by dsimp [u]; omega)
              simpa only [seg,hu] using congrFun (congrArg Prod.snd he) u
       _ ≤ f^2 := by rw [Finset.card_product,sq]; exact Nat.mul_le_mul hS hT

/-- Only the interiors must avoid `F`; the endpoints may themselves be reserved. -/
theorem avoid (A : Finset (Seq V (k+1))) {f : ℕ} (hb : SegBound A k f)
    (x y : V) (F : Finset V) (hr : F.card*k*f^2 < (endsFiber A x y).card) :
    ∃ p ∈ A, first p = x ∧ last p = y ∧ ∀ i : Fin k, mid p i ∉ F := by
  classical
  let B := endsFiber A x y
  let U := (Finset.univ : Finset (Fin k)) ×ˢ F
  let bad (t : Fin k × V) := B.filter fun p => mid p t.1 = t.2
  have hcost : (U.biUnion bad).card ≤ F.card*k*f^2 := calc
    _ ≤ ∑ t ∈ U, (bad t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ U, f^2 := Finset.sum_le_sum fun t _ => split_count A hb x y t.2 t.1
    _ = _ := by simp [U,mul_comm]
  obtain ⟨p,hp,hfree⟩ := Finset.exists_mem_notMem_of_card_lt_card (hcost.trans_lt hr)
  obtain ⟨ha,hx,hy⟩ := Finset.mem_filter.mp hp
  refine ⟨p,ha,hx,hy,fun i hi => hfree ?_⟩
  exact Finset.mem_biUnion.mpr ⟨(i,mid p i),Finset.mem_product.mpr ⟨Finset.mem_univ _,hi⟩,
    Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

end E571.Heavy
