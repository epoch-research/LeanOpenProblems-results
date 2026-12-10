import Submission.Construction.PBCredit

/-! Every actual nonroot collects its full demand. At the original hubs the
contracted-link contribution is **exactly** the checked Euclidean certificate
of `BC.Caterpillar`; no balance of a different tree is substituted for this one. -/
namespace PP.PB
open Finset
noncomputable section
open Classical

variable {n d k : ℕ}

private theorem at_le_sum {I : Type} [Fintype I] (f : I→ℕ) (i : I) : f i ≤ ∑ j, f j :=
  single_le_sum (fun j _ => Nat.zero_le (f j)) (mem_univ i)

/-- Read the endpoint shares from the first and last segment. -/
theorem ends_collect (hk : 0<k) (z : LinkId n d) (x : Pos) :
    gift x (linkOf z).start (quota z) + gift x (linkOf z).stop (n+1-quota z) ≤
      ∑ s : Fin k, payment (.inr (z,s)) x := by
  simp_rw [link_pay]; rw [sum_add_distrib]; apply Nat.add_le_add
  · simpa only [PL.at_zero,left_zero] using at_le_sum
      (fun s : Fin k => gift x ((linkOf z).atPos k s) (leftAt z s)) ⟨0,hk⟩
  · simpa only [Nat.sub_add_cancel hk,PL.at_last _ hk,last_share] using at_le_sum
      (fun s : Fin k => gift x ((linkOf z).atPos k (s.val+1)) (cap k n d-leftAt z s)) ⟨k-1,by omega⟩

theorem contracted_credit (z : LinkId n d) (v : Fin (n+1)) :
    BC.Caterpillar.credit z v = gift (.hub v) (linkOf z).start (quota z) +
      gift (.hub v) (linkOf z).stop (n+1-quota z) := by
  cases z <;> simp only [BC.Caterpillar.credit,BC.Caterpillar.attach,quota,linkOf,Link.start,Link.stop,
    gift,Pos.hub.injEq,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ,reduceCtorEq,if_false,add_zero]

theorem hub_collect (hk : 0<k) (v : Fin (n+1)) :
    demand k n d ≤ ∑ j : EdgeId k n d, payment j (.hub v) := by
  rw [←cap_add hk,Fintype.sum_sum_type,Fintype.sum_prod_type]; apply Nat.add_le_add
  · have one := at_le_sum (fun i : Fin (n+1) => payment (k:=k) (d:=d) (.inl i) (.hub v)) v
    simpa only [private_pay,gift,if_true] using one
  · rw [← BC.Caterpillar.credit_demand n d v]
    exact sum_le_sum (fun z _ => (contracted_credit z v).trans_le (ends_collect hk z (.hub v)))

/-- A new interior is served by the incoming right share and the outgoing
left share. No contribution from another link or from a private edge is needed. -/
theorem mid_collect (z : LinkId n d) {s : ℕ} (hs : 1 ≤ s) (hlt : s < k) :
    demand k n d ≤ ∑ u : Fin k, payment (.inr (z,u)) (.mid (linkOf z) s) := by
  let x := Pos.mid (linkOf z) s
  have hk : 0<k := by omega
  have hs' : s-1+1=s := Nat.sub_add_cancel hs
  have atS : (linkOf z).atPos k s = x := by simp [Link.atPos,hlt.ne,show s≠0 by omega,x]
  have inc := left_succ z (s-1); rw [hs'] at inc
  have capH := left_le z (show s-1<k by omega)
  have dem := cap_add hk n d
  have enough : demand k n d = leftAt z s + (cap k n d-leftAt z (s-1)) := by omega
  change demand k n d ≤ ∑ u : Fin k, payment (.inr (z,u)) x
  simp_rw [link_pay]; rw [sum_add_distrib,enough]; apply Nat.add_le_add
  · simpa only [atS,gift,if_true] using at_le_sum
      (fun u : Fin k => gift x ((linkOf z).atPos k u) (leftAt z u)) ⟨s,hlt⟩
  · simpa only [hs',atS,gift,if_true] using at_le_sum
      (fun u : Fin k => gift x ((linkOf z).atPos k (u.val+1)) (cap k n d-leftAt z u)) ⟨s-1,by omega⟩

theorem payment_demand (hk : 0<k) {x : Pos} (hx : x∈(schedule k n d).vertices) (hn : ¬x.Root) :
    demand k n d ≤ ∑ j : EdgeId k n d, payment j x := by
  cases x with
  | direct => exact (hn trivial).elim
  | tip => exact (hn trivial).elim
  | hub i => exact hub_collect hk (⟨i,(schedule_hub _).mp ((PL.has_hub ..).mp hx)⟩ : Fin (n+1))
  | mid l s =>
    obtain ⟨hl,hs,hlt⟩ := (PL.has_mid ..).mp hx
    obtain ⟨z,rfl⟩ := linkOf_cover hl
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    exact (mid_collect z hs hlt).trans ((at_le_sum (fun y : LinkId n d =>
      ∑ u : Fin k, payment (.inr (y,u)) (.mid (linkOf z) s)) z).trans (Nat.le_add_left ..))

theorem schedule_balanced (hk : 2≤k) (n d : ℕ) :
    BC.Balanced (base (schedule k n d)) (schedule k n d).e := by
  let T := schedule k n d
  have h : T.lo<T.hi := Nat.succ_pos _
  have hk' : 0<T.k := by change 0<k; omega
  have size : T.interiors.card=cap k n d := (interior_card h hk').trans (schedule_a ..)
  apply BC.balanced_of_credits (base T)
    ⟨fun j => symEdge T (edgeIndex j),(symEdge_injective T).comp (edgeIndex_bijective hk).1⟩
    (fun j => symEdge_mem T (edgeIndex j)) weight (fun j i => weight_support j i)
  · intro j; exact (weight_capacity j).trans_eq size.symm
  · intro i; exact (schedule_e ..).trans_le (payment_demand hk' (pos_mem T (.inr i)) (pos_nonroot T i))

end
end PP.PB
