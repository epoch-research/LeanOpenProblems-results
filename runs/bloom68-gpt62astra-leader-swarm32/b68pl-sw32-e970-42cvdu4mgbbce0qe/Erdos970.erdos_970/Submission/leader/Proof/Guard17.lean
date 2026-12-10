import Submission.Proof.BookCost17
/-! Consume each paid graph's actual key exceptions, and simultaneously estimate the
collision obstruction and all numeric arguments of the finite deletion-book extractor. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Guard17
open Finset Filter Meso17 ShelfFiscal17 DivEnergy17 ShellPrice17 BookCost17
noncomputable section

/-- The book's entire numeric contract at one height. The fields `distinguished` and
`depth` do not encode any actual distribution assumption: they follow from the slot price. -/
structure Board (H g j s A d e : ℕ) (S:Finset ℕ) (vol cloudCost:ℝ) (T O:ℕ) (α:ℝ) : Prop where
  width : 2 ≤ (gridW g H)^2
  depth : ((gridW g H)^2)^384 ≤ A
  distinguished : (S:Set ℕ) ⊆ Set.Iic ((gridW g H)^2)
  prime : ∀p∈tags 5 (scale H), p.Prime
  separate : Disjoint S (tags 5 (scale H))
  mass : 256≤α*Meso17.harm (tags 5 (scale H))
  concentration : 1600*(((gridW g H)^2:ℕ):ℝ)^(64*(s+2))*((tags 5 (scale H)).card+1:ℝ)^2 ≤ α*(A*vol)
  intervals : ∀i∈band 5 H,0<radius i ∧ ((gridW g H)^2)^384*radius i≤A ∧ ∀q∈shell i,radius i≤q ∧ q≤8*radius i
  threshold_low : 0≤threshold g j H
  threshold_light : 9*(8:ℝ)*T*threshold g j H ≤ α/16
  cloud : cloudCost≤α/16*d*e*Meso17.harm (tags 5 (scale H))
  collisions : (O:ℝ)*(d+e:ℝ)≤α/4*d*e
  nonempty : 0<d*e

/-- Same hypotheses for all graph keys and signed heights. Both arm populations are the
actual ones; the only required lower rough-interval input is `|arm|≥L vol/2`. -/
theorem guard {H g j s K A B N d e O:ℕ} (hg:0 < g) (hk:0 < K) {M:ℕ→ℕ} {α:ℝ}
    (z:Setup g j s K M α H) (a1:H≤A^K) (b1:H≤B^K) (n1:0 < N) (nK:N≤H^K) (bound:N≤M H*A*B)
    (S:Finset ℕ) (v:ℝ) (rs:∀p∈S,p.Prime ∧ p≤(gridW g H)^2) (vol:1≤(((gridW g H)^2:ℕ)+1:ℝ)*v)
    (dpop:(A:ℝ)*v/2≤d) (epop:(B:ℝ)*v/2≤e)
    {κ γ:Type*} (T:Finset κ) (keys:ℕ→κ→Finset γ) (X:ℕ→κ→γ→Finset ℕ) (L:Finset (ℕ×ℤ))
    (testcard:T.card≤(gridW g H)^j) (kc:∀i∈band 5 H,∀t∈T,(keys i t).card≤M H)
    (paid:∀i∈band 5 H,∀t∈T,∀k∈keys i t, X i t k ⊆ Icc 1 N ∧ (rent j M H)^2*(X i t k).card ≤ N)
    (cl:ℝ) (price_cl:cl≤(∑i∈band 5 H,(shell i).card*∑t∈T,∑k∈keys i t,∑n∈X i t k,n.divisors.card:ℕ))
    (forms:L.card≤(band 5 H).card*T.card*(M H)*(price j M H)^3)
    (presentation:∀f∈L,f.1≤4*(price j M H)^8 ∧ f.2.natAbs≤8*N*(price j M H)^8)
    (cross:∀m:ℕ,(∀f∈L,∀f'∈L,∀q∈insert 1 (tags 5 (scale H)),∀r∈insert 1 (tags 5 (scale H)),
      (((f.1:ℤ)*f'.2-(f'.1:ℤ)*f.2)*(q:ℤ)*r).natAbs.divisors.card ≤ m) → O≤L.card^2*((tags 5 (scale H)).card+1)^2*m) :
    Board H g j s A d e S v cl T.card O α := by
  classical
  let U:=lease j M H
  obtain ⟨u0,mU,loU,vU,_,tests⟩:=lease_nat hg j M H
  have it: (band 5 H).card≤U := (bands_size H).trans loU
  have tc:T.card≤U := testcard.trans tests
  let b:=(gridW g H)^2
  have v' : 1≤(b+1:ℝ)*v := vol
  have dp := population (b:=b) v' dpop; have ep:=population (b:=b) v' epop
  have dp' : A≤2*U*d := dp.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ vU))
  have ep' : B≤2*U*e := ep.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ vU))
  have zpos := z.outer
  have apos : 0<A := by by_contra! h; rw [Nat.le_zero.mp h,zero_pow hk.ne'] at a1; omega
  have bpos : 0<B := by by_contra! h; rw [Nat.le_zero.mp h,zero_pow hk.ne'] at b1; omega
  have dpos : 0<d := by by_contra! h; rw [Nat.le_zero.mp h,mul_zero] at dp; omega
  have epos : 0<e := by by_contra! h; rw [Nat.le_zero.mp h,mul_zero] at ep; omega
  have occ:=cloud (band 5 H) T keys shell X (L:=U) (by change 10^9≤U at u0; omega) it tc
    (fun i ih t th=>(kc i ih t th).trans mU) (fun _ h=>(shell_card h).trans loU)
    (bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ mU))) (z.log_cap N n1 nK) paid vU dp ep
  have obs : O≤obcap (K+5) (formCap j M) H := by
    have uF : U ≤ formCap j M H := by
      unfold formCap
      apply (Nat.le_add_right U (price j M H+1)).trans
      rw [←add_assoc]; exact (by simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos (U+price j M H)) (by decide : 1≤8))
    have lf := forms.trans (form_cap it tc mU (le_refl _))
    have hCross:=cross (tauTop (K+5) H) (by
      intro f hf f' hx q hq r hr
      have le' (n:ℕ) (hn:n∈insert 1 (tags 5 (scale H))) : n≤low H := by
        rcases mem_insert.mp hn with h|h
        · rw [h]; unfold low upper; exact Nat.one_le_pow _ _ (by decide)
        · exact (tags_spec h).2.2
      have h:=cross_bound z.outer nK z.low_le z.height f f' (presentation f hf).1 (presentation f' hx).1
        (presentation f hf).2 (presentation f' hx).2 (le' _ hq) (le' _ hr)
      apply tauTop_le
      simpa only [Int.natAbs_mul,Int.natAbs_natCast] using h)
    exact hCross.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left lf 2)
      (Nat.pow_le_pow_left (Nat.succ_le_succ ((pool_size H).trans (loU.trans uF))) _)))
  refine ⟨z.depth,(z.slot_price A a1).1,?_,fun _ h=>(tags_spec h).1,?_,z.pool_mass,?_,?_,z.th0,
    z.th_light _ testcard,?_,?_,Nat.mul_pos dpos epos⟩
  · intro p h; exact (rs p h).2
  · exact disjoint_left.mpr (fun _ hs ht=>not_lt_of_ge (rs _ hs).2 (z.pool_separate _ ht))
  · apply z.concentration A a1 v
    push_cast at vol; exact vol
  · intro i hi
    exact ⟨by unfold radius; positivity,(z.slot_price A a1).2 i hi,fun p hp=>⟨(qlevel hp).1.le,(qlevel hp).2⟩⟩
  · apply le_trans (price_cl.trans (by exact_mod_cast occ : _≤((d*e:ℕ):ℝ)))
    have hh:=z.pool_mass
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) e)),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) e)]
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast obs : (O:ℝ)≤obcap (K+5) (formCap j M) H) (by positivity)).trans
      (z.cross_price A B d e a1 b1 dp' ep')

end
end Erdos970.Guard17
