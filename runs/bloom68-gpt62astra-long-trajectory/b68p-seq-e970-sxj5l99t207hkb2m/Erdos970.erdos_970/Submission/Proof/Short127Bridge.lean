import Submission.Proof.Short127Packet

/-! # Building the product group from the literal Group127 normalized score

The installed matches must be on all eligible moving slots and all chosen owners.
No matching condition is put on the entire unused cofactor. -/
namespace Erdos970.Research.Short127
open Finset Group127 ClassSmooth126 Surplus127 Supply126 LinePack125
open scoped Classical BigOperators
noncomputable section

private theorem clear_match {f : ℚ} {R p : ℕ} (h : Matches f p (R:ZMod p)) :
    (p:ℤ) ∣ f.den*(R:ℤ)-f.num := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp; simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_eq_zero] using h.2

private theorem cell_match (F : Family) {g : Key F.r} {H R v k : ℕ} {f : ℚ}
    (hk : k∈support F g H) (pr : v.Prime) (ab : F.cap<v) (vm : v.Coprime g.m)
    (vmatch : Matches f v (R:ZMod v))
    (qt : ∀ q ∈ F.Q, Matches f q (R:ZMod q)) (st : ∀ s ∈ F.S, Matches f s (R:ZMod s)) :
    (v*k).Coprime (f.den*g.m) ∧ ((v*k:ℕ):ℤ) ∣ f.den*(R:ℤ)-f.num := by
  obtain ⟨⟨q,u⟩,hx,rfl⟩ := mem_image.mp hk
  have ok := (mem_filter.mp hx).2
  obtain ⟨_,ha,_,_,_,_,rowEq,_,_⟩ := (mask_iff F H g q u).mp ok
  obtain ⟨_,uq,inj,qn,cvq,cvn⟩ := eligible_data ok pr ab
  let n := ∏ i,u i
  have hitq := qt q (mem_names.mp ha).1
  have hits (i) := st (u i) (rowEq ▸ row_mem F ha i : u i∈F.S)
  have den {s} (h : Matches f s (R:ZMod s)) : s.Coprime f.den := ((ZMod.isUnit_iff_coprime ..).mp h.1).symm
  have nd : n.Coprime f.den := Nat.Coprime.prod_left fun i _ => den (hits i)
  have vq := (Nat.coprime_mul_iff_left.mp cvq).1; have vn := (Nat.coprime_mul_iff_left.mp cvn).1
  have km := ((Nat.coprime_mul_iff_left.mp cvq).2).mul_right (Nat.coprime_mul_iff_left.mp cvn).2
  change (v*(q*n)).Coprime _ ∧ ((v*(q*n):ℕ):ℤ) ∣ _
  refine ⟨((den vmatch).mul_left ((den hitq).mul_left nd)).mul_right (vm.mul_left km.symm),?_⟩
  have cp : Pairwise fun i j => IsCoprime (u i:ℤ) (u j:ℤ) := fun i j h => ((Nat.coprime_primes (uq i) (uq j)).mpr (fun eqn => h (inj eqn))).isCoprime
  have ns : (n:ℤ) ∣ f.den*(R:ℤ)-f.num := by simpa only [n,Nat.cast_prod] using Fintype.prod_dvd_of_coprime cp (fun i => clear_match (hits i))
  push_cast; exact (vq.mul_right vn).isCoprime.mul_dvd (clear_match vmatch) (qn.isCoprime.mul_dvd (clear_match hitq) ns)

/-- Full source adapter. For the ordinary and planted reruns just change the
family: the group key's `m` already includes the planted factor. -/
theorem of_joint (F : Family) {g : Key F.r} {N b l H R P : ℕ} (hg : g∈groups F H)
    (O : Finset ℕ) (ne : O.Nonempty) (pp : 0<P) (separate : 2*H≤P) (f β : ℚ)
    (chart : f = (R%g.m:ℕ)+g.m*β) (owners : ∀ v∈O, v.Prime ∧ F.cap<v ∧ P≤v ∧ v<P+P ∧ v.Coprime g.m ∧ Matches f v (R:ZMod v))
    (targets : ∀ q ∈ F.Q, Matches f q (R:ZMod q)) (slots : ∀ s ∈ F.S, Matches f s (R:ZMod s))
    {δ : ℝ} (sig : (O.card:ℝ)*δ ≤ ∑ v ∈ O, ‖joint F N b (l+1) H v R g‖) :
    ∃ G : Group, G.N=N ∧ G.b=b ∧ G.l=l ∧ G.m=g.m ∧ G.h=g.h ∧ G.P=P ∧ G.H=O ∧ G.R=R ∧ G.F=f ∧ G.β=β ∧
      G.K=g.1.vol ∧ G.C=2^(F.r+1) ∧ G.Signal δ ∧ (∑ k ∈ G.T, ‖G.coeff k‖)≤1 ∧ ∀ k, ‖G.coeff k‖≤1/(G.K:ℝ) := by
  have mp := (modulus_price F hg).1; have kp := (box_spec F (group_box F hg)).2.2
  have raw := group_mode F hg
  have cell v (hv : v∈O) k (hk : k∈support F g H) := cell_match F hk (owners v hv).1 (owners v hv).2.1 (owners v hv).2.2.2.2.1 (owners v hv).2.2.2.2.2 targets slots
  let G : Group := {
    N := N, P := P, m := g.m, K := g.1.vol, C := 2^(F.r+1), b := b, l := l, R := R, h := g.h,
    F := f, β := β, H := O, T := support F g H, coeff := coeff F g H, pp := pp, mp := mp, kp := kp, cn := by positivity, hn := raw.1,
    box := fun v hv => mem_Ico.mpr ⟨(owners v hv).2.2.1,(owners v hv).2.2.2.1⟩, ne := ne, products := fun _ hk => product_box F g hk,
    chart := chart, coprime := fun v hv k hk => (cell v hv k hk).1, matched := fun v hv k hk => (cell v hv k hk).2,
    centered := by
      rw [← Int.cast_abs,← Nat.cast_natAbs]; exact_mod_cast (show 2*g.h.natAbs ≤ P*g.m*g.1.vol from
        (Nat.mul_le_mul_left 2 raw.2).trans (separate.trans ((Nat.le_mul_of_pos_right P mp).trans (Nat.le_mul_of_pos_right _ kp)))) }
  have c := coeff_bounds F g hg
  refine ⟨G,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,c.2,c.1⟩
  exact sig.trans_eq (sum_congr rfl fun v _ => congrArg norm (joint_products F g ..))

end
end Erdos970.Research.Short127
