import Submission.Proof.PacketBlockSigns

/-! # Balanced wall blocks certified by at most one affine threshold per block
This is just an order on distinct finite planar labels, not a bound on the
number of arcs of an algebraic curve. The continuum wall estimate uses a
separate line pencil.
-/
namespace PacketBlock
noncomputable section
open Finset MvPolynomial Set
open scoped Classical
abbrev PlanePt := Pt (Fin 2)
abbrev PlanePol := Pol (Fin 2)

def Reads (s : Finset PlanePol) (x y : PlanePt) : Prop := ∀ p ∈ s, agrees (eval x p) (eval y p)

private theorem linear_ordering (P : Finset PlanePt) : ∃ c : ℝ, Set.InjOn (fun x : PlanePt => x 0+c*x 1) P := by
  let bad := (P ×ˢ P).image (fun t => (t.2 0-t.1 0)/(t.1 1-t.2 1))
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset bad
  refine ⟨c,fun x hx y hy he => ?_⟩
  change x 0 + c*x 1 = y 0 + c*y 1 at he
  by_cases h : x 1 = y 1
  · rw [h] at he; funext i; fin_cases i <;> simp_all
  · exfalso; apply hc; apply mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr; linarith

structure RankBlocks (P : Finset PlanePt) (L n : ℕ) where
  addr : PlanePt → Fin n
  cuts : Finset PlanePol
  cost_le : TestCost cuts ≤ n
  sep : ∀ x ∈ P, ∀ y ∈ P, Reads cuts x y → addr x=addr y
  cap : ∀ j, (P.filter (fun x => addr x=j)).card ≤ L

theorem rank_blocks (P : Finset PlanePt) {n L : ℕ} (hn : 0 < n) (hL : 0 < L) (hP : P.card ≤ L*n) :
    Nonempty (RankBlocks P L n) := by
  obtain ⟨c,hc⟩ := linear_ordering P
  let h (x : PlanePt) := x 0+c*x 1
  let S := P.image h
  let e := S.orderIsoOfFin rfl
  let idx (x : PlanePt) (hx : x ∈ P) := e.symm ⟨h x,mem_image_of_mem _ hx⟩
  have hs : S.card ≤ L*n := card_image_le.trans hP
  let num (x : PlanePt) : Fin n := if hx : x ∈ P then ⟨(idx x hx).val / L,
    (Nat.div_lt_iff_lt_mul hL).mpr (by rw [Nat.mul_comm]; exact (idx x hx).isLt.trans_le hs)⟩ else ⟨0,hn⟩
  let threshold (k : Fin n) := if hk : L*k.val < S.card then (e ⟨L*k.val,hk⟩).val else 0
  let cut (k : Fin n) : PlanePol := C (threshold k) - (X 0+C c*X 1)
  let cuts := Finset.univ.image cut
  have dn (k : Fin n) : (cut k).totalDegree ≤ 1 := (totalDegree_sub ..).trans (max_le (by simp)
    ((totalDegree_add ..).trans (max_le (by simp) ((totalDegree_mul ..).trans (by simp)))))
  have dc : TestCost cuts ≤ n := calc
    _ ≤ ∑ _ ∈ cuts, 1 := sum_le_sum fun p hp => by obtain ⟨k,_,rfl⟩ := mem_image.mp hp; exact dn k
    _ = cuts.card := by simp
    _ ≤ n := card_image_le.trans (by simp)
  have lt_iff (x : PlanePt) (hx : x ∈ P) (k : Fin n) (hk : L*k.val < S.card) :
      0 < eval x (cut k) ↔ num x < k := by
    simp only [cut,map_sub,map_add,map_mul,eval_C,eval_X,sub_pos,threshold,dif_pos hk,num,dif_pos hx]
    change h x < (e ⟨L*k.val,hk⟩).val ↔ (idx x hx).val / L < k.val
    rw [Nat.div_lt_iff_lt_mul hL,Nat.mul_comm k.val L]
    change (⟨h x,mem_image_of_mem h hx⟩ : S) < e ⟨L*k.val,hk⟩ ↔ idx x hx < ⟨L*k.val,hk⟩
    rw [← e.symm.lt_iff_lt,e.symm_apply_apply]
  refine ⟨⟨num,cuts,dc,?_,?_⟩⟩
  · intro x hx y hy hxy
    have hcut (k : Fin n) (hk : L*k.val < S.card) := (lt_iff x hx k hk).symm.trans
      (((hxy (cut k) (mem_image_of_mem _ (Finset.mem_univ k))).2).trans (lt_iff y hy k hk))
    have rng (a : PlanePt) (ha : a ∈ P) : L*(num a).val < S.card := by
      simp only [num,dif_pos ha,Nat.mul_comm L]; exact (Nat.div_mul_le_self ..).trans_lt (idx a ha).isLt
    exact le_antisymm (le_of_not_gt fun hh => (lt_irrefl _ ((hcut _ (rng x hx)).mpr hh)))
      (le_of_not_gt fun hh => (lt_irrefl _ ((hcut _ (rng y hy)).mp hh)))
  · intro j; let row := P.filter (fun x => num x=j)
    let f (x : row) : Fin L := ⟨(idx x (mem_filter.mp x.property).1).val % L,Nat.mod_lt _ hL⟩
    suffices h : Function.Injective f by simpa [row] using Fintype.card_le_of_injective f h
    intro x y he; have he' := congrArg Fin.val he
    obtain ⟨hx,hj⟩ := mem_filter.mp x.property; obtain ⟨hy,hk⟩ := mem_filter.mp y.property
    have hdiv := congrArg Fin.val (hj.trans hk.symm)
    simp only [num,dif_pos hx,dif_pos hy] at hdiv
    have hh : idx x hx = idx y hy := by
      apply Fin.ext; rw [← Nat.div_add_mod (idx x hx).val L,← Nat.div_add_mod (idx y hy).val L,hdiv]; exact congrArg _ he'
    apply Subtype.ext; apply hc hx hy; exact congrArg Subtype.val (e.symm.injective hh)

end
end PacketBlock
