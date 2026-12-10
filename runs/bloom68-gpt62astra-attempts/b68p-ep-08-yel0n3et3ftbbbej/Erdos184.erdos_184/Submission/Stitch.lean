import Submission.StitchBatches
import Submission.StitchRoute

/-! Stitch all remainder edges incident to the designated color classes into a
linear number of edge-disjoint pieces. No degree bound on the other vertices
and no upper size bound on an individual color class is required. -/
namespace EG
open Finset Filter
universe u

namespace Stitching

/-- Use the same integer for the endpoint degree bound and batch capacity.
There is slack both in the batch count and in the forbidden-vertex estimate. -/
private theorem scales : ∃ N : ℕ, ∀ s ≥ N, ∀ f k : ℕ,
    (f : ℝ) ≤ (s : ℝ)^(19/10 : ℝ) → (k : ℝ) ≤ (s : ℝ)^(1/40 : ℝ) →
    ∃ D B : ℕ, 0 < D ∧ 0 < B ∧ (s : ℝ)^(93/100 : ℝ) ≤ D ∧
      k*k*(3*(D+1)+1) ≤ 14*s ∧ f/D ≤ s ∧
      ((8*f/B + 7*D + 2*(B+4+4*D) : ℕ) : ℝ) < (s : ℝ)^(96/100 : ℝ) := by
  have grow : ∀ᶠ s : ℕ in atTop, 50 < (s : ℝ)^(1/100 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1,grow] with s hs hg
  intro f k hf hk
  let r := (s : ℝ)
  let d := r^(93/100 : ℝ)
  let b := r^(95/100 : ℝ)
  let D := ⌈d⌉₊
  let B := ⌈b⌉₊
  have hr : 1 ≤ r := by dsimp [r]; exact_mod_cast hs
  have hrp : 0 < r := zero_lt_one.trans_le hr
  have hd : 1 ≤ d := Real.one_le_rpow hr (by norm_num)
  have hb : 1 ≤ b := Real.one_le_rpow hr (by norm_num)
  have hD : d ≤ D := Nat.le_ceil _
  have hB : b ≤ B := Nat.le_ceil _
  have dpos : 0 < D := by exact_mod_cast zero_lt_one.trans_le (hd.trans hD)
  have bpos : 0 < B := by exact_mod_cast zero_lt_one.trans_le (hb.trans hB)
  have Dhi : (D : ℝ) ≤ 2*d := Nat.ceil_le_two_mul ((by norm_num : (2:ℝ)⁻¹ ≤ 1).trans hd)
  have Bhi : (B : ℝ) ≤ 2*b := Nat.ceil_le_two_mul ((by norm_num : (2:ℝ)⁻¹ ≤ 1).trans hb)
  have de : d ≤ b := Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have hk2 : r^(1/40 : ℝ)*r^(1/40 : ℝ)*d ≤ r := by
    dsimp only [d]; rw [←Real.rpow_add hrp,←Real.rpow_add hrp]
    exact (Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (1/40+1/40+93/100:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hprod : (k : ℝ)*k*D ≤ 2*r := calc
    _ ≤ r^(1/40 : ℝ)*r^(1/40 : ℝ)*(2*d) := mul_le_mul (mul_self_le_mul_self (by positivity) hk) Dhi
      (by positivity) (by positivity)
    _ = 2*(r^(1/40 : ℝ)*r^(1/40 : ℝ)*d) := by ring
    _ ≤ _ := by linarith
  have hnat : k*k*D ≤ 2*s := by dsimp only [r] at hprod; exact_mod_cast hprod
  have hbulk : (f : ℝ) ≤ r*D := calc
    _ ≤ r^(19/10 : ℝ) := hf
    _ ≤ r^(1+93/100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
    _ = r*d := by rw [Real.rpow_add hrp, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hD hrp.le
  have hnat' : f ≤ s*D := by dsimp only [r] at hbulk; exact_mod_cast hbulk
  have hquot : f/D ≤ s := (Nat.div_le_div_right hnat').trans_eq (Nat.mul_div_cancel _ dpos)
  have hheav : ((8*f/B : ℕ) : ℝ) ≤ 8*b := by
    apply Nat.cast_div_le.trans ((div_le_iff₀ (by exact_mod_cast bpos : 0 < (B:ℝ))).mpr ?_)
    have hsq : r^(19/10 : ℝ) = b*b := by dsimp [b]; rw [←Real.rpow_add hrp]; norm_num
    push_cast
    calc
      _ ≤ 8*(b*b) := mul_le_mul_of_nonneg_left (hf.trans_eq hsq) (by norm_num)
      _ = 8*b*b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (by linarith)
  refine ⟨D,B,dpos,bpos,hD,?_,hquot,?_⟩
  · calc
      _ ≤ k*k*(7*D) := Nat.mul_le_mul_left _ (by omega)
      _ = 7*(k*k*D) := by ring
      _ ≤ 14*s := by omega
  · have hgap : 50*b < r^(96/100 : ℝ) := calc
      _ < r^(1/100 : ℝ)*b := mul_lt_mul_of_pos_right hg (by linarith)
      _ = _ := by dsimp [b]; rw [←Real.rpow_add hrp]; norm_num
    apply lt_of_le_of_lt _ hgap
    push_cast
    linarith

end Stitching

open Stitching in
/-- Uniform stitching theorem for the local retirement step. -/
theorem stitch : ∃ C N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (W T : Finset V) (F R : ES V) (k : ℕ) (col : V → ℕ), On W F → On W R → Disjoint F R → T ⊆ W →
    N ≤ W.card → (F.card : ℝ) ≤ (W.card : ℝ)^(19/10 : ℝ) → (k : ℝ) ≤ (W.card : ℝ)^(1/40 : ℝ) →
    (∀ x ∈ T, col x < k) → (∀ x ∈ T, ((nb W F x).card : ℝ) ≤ (W.card : ℝ)^(93/100 : ℝ)) →
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → col x = col y → (W.card : ℝ)^(96/100 : ℝ) ≤ ((nb W R x ∩ nb W R y).card : ℝ)) →
    ∃ P ⊆ F ∪ R, Pack P (C * W.card) ∧ ∀ x ∈ T, ∀ y, s(x,y) ∈ F → s(x,y) ∈ P := by
  obtain ⟨N,hn⟩ := scales
  refine ⟨55,N,?_⟩
  intro V _ _ W T F R k col hF hR dis hTW hN hsize hk hc hd hco
  classical
  obtain ⟨D,B,hD,hB,hD',hlist,hdiv,hcap⟩ := hn W.card hN F.card k hsize hk
  have hdeg (x) (hx : x ∈ T) : (nb W F x).card ≤ D := by exact_mod_cast (hd x hx).trans hD'
  obtain ⟨S,good,sub,sep,load,X,hX,hxsize,hcover⟩ := decompose col D hF hdeg
  obtain ⟨I,bch,hunion,hsep,hfm,hcost⟩ := batches S hTW hc hD good load
  have hbase : I.biUnion (fun i => bases (bch i)) = bases S := by rw [←hunion, bases, biUnion_biUnion]
  have hin {i} (hi : i ∈ I) : bch i ⊆ S := hunion ▸ subset_biUnion_of_mem _ hi
  have ok (i) (hi : i ∈ I) : BatchOK T col D (bch i) :=
    ⟨(hfm i hi).1,(hfm i hi).2.1,sep.subset (hin hi),fun p hp => good p (hin hi hp),i.1,(hfm i hi).2.2⟩
  obtain ⟨P,hpk,hlo,hhi,_,_⟩ := route_batches hF hR dis hB hdeg
    (fun x hx y hy ne eq => by exact_mod_cast hcap.trans_le (hco x hx y hy ne eq)) I bch ok
    (fun _ hi _ hj ne => bases_separate sep (hin hi) (hin hj) (hsep hi hj ne)) (hbase ▸ sub)
  rw [hbase] at hlo hhi
  have hPX : Disjoint P X := (disjoint_union_left.mpr
    ⟨disjoint_left.mpr (fun {_} he hx => (mem_sdiff.mp (hX hx)).2 he),dis.symm.mono_right (hX.trans sdiff_subset)⟩).mono_left hhi
  have singles := pack_singles (hF.subset (hX.trans sdiff_subset))
  refine ⟨P ∪ X,union_subset (hhi.trans (union_subset_union_left sub)) ((hX.trans sdiff_subset).trans subset_union_left),
    (hpk.union singles hPX).mono ?_,?_⟩
  · have hs := (card_le_bases sep).trans (card_le_card sub)
    have hdiv' : S.card/D ≤ W.card := (Nat.div_le_div_right hs).trans hdiv
    omega
  · intro x hx y he
    exact union_subset_union_left hlo (hcover x hx y he)

end EG
