import Submission.Proof.Supply126

/-! # End dyads and a reciprocal-mass pigeonhole

First charge the two incomplete dyads, even for an adversarial restriction.
Then split the surviving mass by the *actual* base `2^p.log2`. -/
namespace Erdos970.Research.Owners128
open Finset Real Filter Supply126
open scoped Topology
noncomputable section

/-- The two end cuts discarded by `fullBank` have vanishing reciprocal mass.
The estimate is on the whole raw band, before any choice of mask. -/
theorem end_dyads {v w ξ : ℝ} (hv : 0 < v) (hw : 0 < w) (hξ : 0 < ξ) :
    ∀ᶠ N : ℝ in atTop, recip (band N v w \ fullBank N v w) ≤ ξ := by
  let s := ξ/4
  have hs : 0<s := by dsimp [s]; positivity
  have hp : 0 < 1+s := by linarith
  have h₁ : v < v*(1+s) := by nlinarith only [mul_pos hv hs]
  have h₂ : w/(1+s) < w := (div_lt_iff₀ hp).mpr (by nlinarith only [mul_pos hw hs])
  have h₃ : 0<w/(1+s) := div_pos hw hp
  filter_upwards [inner_subset_full h₁ h₂,band_margin hv h₁.le hs,band_margin h₃ h₂.le hs] with N inside lo hi
  have sub : band N v w \ fullBank N v w ⊆ band N v (v*(1+s)) ∪ band N (w/(1+s)) w := by
    intro p h; obtain ⟨mem,out⟩ := mem_sdiff.mp h
    obtain ⟨pr,hp₁,hp₂⟩ := mem_band.mp mem
    by_cases l : (p:ℝ) ≤ N^(v*(1+s))
    · exact mem_union_left _ (mem_band.mpr ⟨pr,hp₁,l⟩)
    · apply mem_union_right _ (mem_band.mpr ⟨pr,?_,hp₂⟩)
      exact lt_of_not_ge (fun h => out (inside (mem_band.mpr ⟨pr,lt_of_not_ge l,h⟩)))
  have un (A B : Finset ℕ) : recip (A ∪ B) ≤ recip A + recip B := by
    have eq := sum_union_inter (s₁:=A) (s₂:=B) (f:=fun p : ℕ => (p:ℝ)⁻¹)
    exact le_of_le_of_eq (le_add_of_nonneg_right (sum_nonneg (s:=A ∩ B) fun p _ => inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) p))) eq
  rw [show v*(1+s)/v = 1+s by field_simp] at lo
  rw [show w/(w/(1+s)) = 1+s by field_simp] at hi
  have lg := log_le_sub_one_of_pos hp
  have cut := (recip_mono sub).trans (un _ _)
  dsimp only [s] at *; linarith only [cut,(abs_le.mp lo).2,(abs_le.mp hi).2,lg]

/-- A fixed positive fraction of one dyad in prime-count units. No lower
bound for prime counts in individual dyads is used or assumed. -/
theorem mass_dyad {N v w ξ : ℝ} (hN : 1<N) (hL : 1≤log N) (hw : w≤1) (hξ : 0<ξ)
    {S : Finset ℕ} (sub : S ⊆ fullBank N v w) (mass : ξ ≤ recip S) :
    ∃ (P : ℕ) (O : Finset ℕ), (∃ j : ℕ, P=2^j) ∧ N^v ≤ (P:ℝ) ∧ 2*(P:ℝ) ≤ N^w ∧
      O ⊆ S ∧ (ξ/3)*P/log N ≤ O.card ∧ ∀ p ∈ O, P≤p ∧ p<2*P := by
  let D := S.image Nat.log2
  let O := fun i => S.filter fun p => p.log2=i
  have logp {p : ℕ} (h : p ∈ S) : (p.log2:ℝ) ≤ 2*log N := by
    obtain ⟨pr,_,up⟩ := mem_band.mp (mem_filter.mp (sub h)).1
    have le := up.trans ((rpow_le_rpow_of_exponent_le hN.le hw).trans_eq (rpow_one _))
    have lp := log_le_log (Nat.cast_pos.mpr pr.pos) le
    have l₂ : 1/2 ≤ log 2 := by linarith only [log_two_gt_d9]
    rw [Nat.log2_eq_log_two]
    apply (natLog_le_logb p 2).trans
    change log p / log 2 ≤ _
    apply (div_le_iff₀ (log_pos one_lt_two)).mpr
    linarith only [lp,mul_le_mul_of_nonneg_left l₂ (log_nonneg hN.le)]
  have ds : D ⊆ range (⌊2*log N⌋₊+1) := by
    intro i hi; obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (logp hp)))
  have dc : (D.card:ℝ) ≤ 3*log N := by
    have ch := card_le_card ds; rw [card_range] at ch
    have ch' : (D.card:ℝ) ≤ ⌊2*log N⌋₊+1 := by exact_mod_cast ch
    linarith only [ch',Nat.floor_le (show 0≤2*log N by linarith),hL]
  have sn : S.Nonempty := by
    by_contra! e; simp [e,recip,not_le.mpr hξ] at mass
  have sum : (∑ i ∈ D, recip (O i)) = recip S :=
    sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem Nat.log2) _
  have lp := log_pos hN
  have hh : (∑ _i ∈ D, ξ/(3*log N)) ≤ ∑ i ∈ D, recip (O i) := by
    rw [sum, sum_const, nsmul_eq_mul]
    apply le_trans _ mass
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right dc hξ.le]
  obtain ⟨i,hi,hm⟩ := exists_le_of_sum_le (sn.image _) hh
  obtain ⟨p,hp,he⟩ := mem_image.mp hi
  let P := 2^i
  have pp : (0:ℝ)<(P:ℕ) := by dsimp [P]; positivity
  have bds := (mem_filter.mp (sub hp)).2; rw [he] at bds
  have bounds {q : ℕ} (hq : q ∈ O i) : P≤q ∧ q<2*P := by
    obtain ⟨hq',e⟩ := mem_filter.mp hq
    simpa only [base,e,P] using in_prime_dyad (fullBank_prime (sub hq')).ne_zero
  have charge : recip (O i) ≤ (O i).card * (P:ℝ)⁻¹ := by
    calc _ ≤ ∑ _q ∈ O i, (P:ℝ)⁻¹ := sum_le_sum fun _ hq => inv_anti₀ pp (Nat.cast_le.mpr (bounds hq).1)
         _ = _ := by simp
  rw [← div_eq_mul_inv] at charge
  refine ⟨P,O i,⟨i,rfl⟩,bds.1,bds.2,filter_subset ..,?_,fun _ => bounds⟩
  exact le_trans (le_of_eq (by ring : ξ/3*P/log N=ξ/(3*log N)*P)) ((le_div_iff₀ pp).mp (hm.trans charge))

end
end Erdos970.Research.Owners128
