import Submission.Proof.VerticalCutOff
import Submission.Proof.VerticalCutSystem

namespace Research104.VerticalCut
noncomputable section
open Finset MesoPack MvPolynomial HamPartition
open scoped Classical

def offPrice (D : ℕ) := 100000000*(D+1)^2

theorem Paid.mono {t A m V W V' W' : ℕ} (p : Paid t A m V W) (v : V≤V') (w : W≤W') : Paid t A m V' W' := by
  intro B h H hp ready; apply (p B h H hp ready).trans; apply add_le_add <;> apply mul_le_mul_of_nonneg_left
  · exact_mod_cast v
  · positivity
  · exact_mod_cast w
  · dsimp [fee]; positivity

/-- At the exact padded scale `n=t*(l*s)^2`, the fine degree is smaller
than the base scale by `l`. Only its CAP, not the visit constant or the
base-window width, deteriorates with `l`. -/
theorem outer_profile {T : Table} {D t l s : ℕ} (C : Chart T D) (reg : C.regular) (tp : 0<t) (lp : 0<l) (sp : 0<s)
    (size : T.pins.card≤t*(l*s)^2) : let r := (l*s)^2; let n := t*r
    ∃ q : PP, ∃ m : ℕ, q≠0 ∧ q.totalDegree≤16*(l*s) ∧ Paid t (l^4) m (offPrice D*n*r) (5*r) ∧
      l*(outerSites C q).card ≤ l*m+offPrice D*n^2 := by
  let R := l*s; let r := R^2; let n := t*r
  have Rp : 0<R := Nat.mul_pos lp sp; have sr : s≤R := Nat.le_mul_of_pos_left _ lp
  obtain ⟨q,nq,dq,wq,cq⟩ := ambient 2 (pinsAt T 2) C.base Rp
  let S := outerSites C q.wall
  obtain ⟨p,np,dp,_,cp⟩ := ambient 4 S C.coord sp
  have qdeg : q.degree≤16*R := dq
  have pdeg : p.degree≤64*s := dp
  have wc (j) : (leafPool (pinsAt T 2) C.base q.f j).card ≤ t := Nat.le_of_mul_le_mul_right ((cq j).trans ((pin_bound ..).trans size)) (by positivity)
  have cap (j) : (leafPool S C.coord p.f j).card≤l^4*t^2 := by
    apply Nat.le_of_mul_le_mul_right (c := s^4) _ (by positivity)
    apply (cp j).trans ((card_le_card (filter_subset ..)).trans (T.sites_le.trans (Nat.pow_le_pow_left size 2))) |>.trans_eq
    ring
  let O := openSites C S q p
  have purchase := open_price C (S := S) (filter_subset ..) (B := pinsAt T 2) (fun z hz ↦ mem_image_of_mem _ (mem_filter.mp hz).1) q p tp wc cap none (by simp)
  have num : (windows (pinsAt T 2) C.base q).card+1 ≤ 5*r := by
    have a := (occupied_le (pinsAt T 2) C.base q.f).trans wq
    change (occupied _ _ _).card+1≤5*R^2; nlinarith only [a,Nat.pow_pos (n := 2) Rp]
  let d := (2*D+1)*p.degree
  have ds : d+1 ≤ 130*((D+1)*s) := by dsimp only [d]; nlinarith only [Nat.mul_le_mul_left (2*D+1) pdeg,Nat.succ_le_of_lt sp,Nat.zero_le (D*s)]
  have dr : d+1 ≤ 130*((D+1)*R) := ds.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sr))
  have base : q.degree+d+1 ≤ 146*((D+1)*R) := by nlinarith only [qdeg,dr,Nat.zero_le (D*R)]
  have base' : 2*(q.degree+d+4)+1≤400*((D+1)*R) := by nlinarith only [base,Nat.succ_le_of_lt Rp,Nat.zero_le (D*R)]
  have visit : 2*T.pins.card*(2*(q.degree+d+4)+1)^2 ≤ offPrice D*n*r := by
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 size) (Nat.pow_le_pow_left base' 2)).trans (by dsimp [offPrice,n,r,R]; ring_nf; omega)
  refine ⟨q.wall,O.card,nq,(totalDegree_finsetProd ..).trans qdeg,purchase.mono visit num,?_⟩
  let E := S.filter fun z ↦ eval (C.coord z) p.wall=0
  have eq : S.card ≤ O.card+E.card := card_le_card (t := O∪E) (fun z hz ↦ by
    by_cases e : eval (C.coord z) p.wall=0; exact mem_union_right _ (mem_filter.mpr ⟨hz,e⟩); exact mem_union_left _ (mem_filter.mpr ⟨hz,(mem_filter.mp hz).2,e⟩)) |>.trans (card_union_le ..)
  have loss := second_wall C reg.2.2 q p np E ((filter_subset ..).trans (filter_subset ..)) (fun z hz ↦ (mem_filter.mp (mem_filter.mp hz).1).2) (fun _ hz ↦ (mem_filter.mp hz).2) wc
  have small : planeBill d q.degree ≤ 400*130*146*((D+1)^2*s*R) := by dsimp [planeBill]; exact (Nat.mul_le_mul (Nat.mul_le_mul_left 400 ds) base).trans_eq (by ring)
  have loss' := (Nat.mul_le_mul_left l loss).trans (Nat.mul_le_mul_left l (Nat.mul_le_mul (Nat.mul_le_mul_left 2 size) (Nat.mul_le_mul_left t small)))
  have bill : l*E.card ≤ offPrice D*n^2 := loss'.trans (by dsimp [offPrice,n,r,R]; ring_nf; omega)
  exact (Nat.mul_le_mul_left l eq).trans ((Nat.mul_add ..) ▸ Nat.add_le_add_left bill _)

end
end Research104.VerticalCut
