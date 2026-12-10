import Submission.RayPacketCore773
import Submission.RayLagSelect773

/-! # From rich aligned triples to a family of original-host packets

Above the row-selector cutoff we use the two *actual* common triples at each
site, then the fixed-row reciprocal multiplier, then the single-ray inverse.
Below the cutoff singleton square fibers are already rich at the ray input
budget. Thus the finite implication needs no asymptotic lower bound on `M`.
-/

namespace Erdos773.RayPacket

open Finset RowRays RayHost RayLag
open scoped Pointwise

/-- Ray-input capacity: frozen-base loss, pointwise width, and small-scale allowance. -/
def familyRayBudget (K J : ℕ) : ℕ :=
  (2*rowBudget K)*J + 832*J + 8*rowBudget K

/-- Large enough for the number of pairs (including the small-scale case),
the two modulus bounds, the multiplier, the lag count, and the packet width. -/
def familyBudget (K J B : ℕ) : ℕ :=
  (8*rowBudget K)^2 + 32*rowBudget K + 8*B*J + B

theorem smallHost_mono {Y : Host} {k k' : ℕ} (h : SmallHost Y k) (hk : k ≤ k') :
    SmallHost Y k' :=
  ⟨h.doubling.trans (Nat.mul_le_mul_right _ hk), fun u => (h.fiber u).trans hk⟩

private theorem width_mono {M N k k' : ℕ} (hk : k ≤ k') :
    (k:ℝ)*(M:ℝ)^2/N ≤ (k':ℝ)*(M:ℝ)^2/N :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg _))
    (Nat.cast_nonneg N)

theorem Packet.mono {Y : Host} {M N k k' : ℕ} {p : ℕ × ℕ} (h : Packet Y M N k p)
    (hk : k ≤ k') : Packet Y M N k' p := by
  obtain ⟨t,v,C,ht,htk,hlo,hhi,hc,hits⟩ := h
  refine ⟨t,v,C,ht,htk.trans hk,hlo.trans (Nat.mul_le_mul_right _ hk),
    hhi.trans (Nat.mul_le_mul_right _ hk),hc.trans (Nat.mul_le_mul_right _ hk),fun a ha => ?_⟩
  obtain ⟨hb,z,hz,he⟩ := hits a ha
  exact ⟨hb,z,hz,he.trans (width_mono hk)⟩

theorem Family.mono {Y : Host} {M N k k' : ℕ} (h : Family Y M N k) (hk : k ≤ k') :
    Family Y M N k' := by
  obtain ⟨P,hP,hc,hp⟩ := h
  exact ⟨P,hP,hc.trans (Nat.mul_le_mul_right _ hk),fun p h => (hp p h).mono hk⟩

/-- Casting `bare` for an oriented pair does not introduce an absolute value or sign. -/
theorem bare_cast_of_le {p : ℕ × ℕ} (hp : p.2 ≤ p.1) :
    (bare p : ℤ) = sqZ p.1 - sqZ p.2 := by
  have hs := Nat.pow_le_pow_left hp 2
  simp only [bare, Nat.dist_eq_sub_of_le_right hs, Nat.cast_sub hs, Nat.cast_pow, sqZ]

/-- The gap bounds *before* either inverse multiplier, in natural cross-multiplied units. -/
theorem dyadic_bare_bounds {p : ℕ × ℕ} {M D : ℕ} (hm : p.1 ∈ Icc M (2*M))
    (hn : p.2 ∈ Icc M (2*M)) (hlt : p.2 < p.1) (hgap : M ≤ D*(p.1-p.2)) :
    M^2 ≤ (2*D)*bare p ∧ bare p ≤ 4*M^2 := by
  obtain ⟨lo,hi⟩ := dyadic_squared_gap hm hn hlt hgap
  change (M:ℤ)^2 ≤ (D:ℤ)*(2*(sqZ p.1-sqZ p.2)) at lo
  change 2*(sqZ p.1-sqZ p.2) ≤ 8*(M:ℤ)^2 at hi
  rw [← bare_cast_of_le hlt.le] at lo hi
  have lo' : M^2 ≤ D*(2*bare p) := by exact_mod_cast lo
  exact ⟨lo'.trans_eq (by ring),by exact_mod_cast (show (bare p:ℤ) ≤ 4*(M:ℤ)^2 by omega)⟩

/-- With `t = S*d*2`, the natural packet modulus is exactly the oriented row modulus. -/
theorem modulus_nat {p : ℕ × ℕ} (hp : p.2 ≤ p.1) (S d : ℕ) :
    (S*d*2)*bare p = S*d*(2*(p.1^2-p.2^2)) := by
  rw [bare, Nat.dist_eq_sub_of_le_right (Nat.pow_le_pow_left hp 2), mul_assoc]

theorem modulus_int {p : ℕ × ℕ} (hp : p.2 ≤ p.1) (S d : ℕ) :
    (((S*d*2)*bare p : ℕ) : ℤ) = (S:ℤ)*((d:ℤ)*L (sqZ p.1) (sqZ p.2)) := by
  simp only [Nat.cast_mul, Nat.cast_ofNat, bare_cast_of_le hp, L]; ring

theorem modulus_smul {p : ℕ × ℕ} (hp : p.2 ≤ p.1) (S d : ℕ) (z : Phase) :
    ((S*d*2)*bare p) • z = ((S:ℤ)*((d:ℤ)*L (sqZ p.1) (sqZ p.2))) • z := by
  rw [← natCast_zsmul z, modulus_int hp]

/-- Off the diagonal *inside the positive interval*, neither 0 nor 1 can occur,
even before the inverse multipliers or the factor 2. Works in either orientation. -/
theorem three_le_bare {p : ℕ × ℕ} {U : ℕ} (hp : p ∈ (Icc 1 U).offDiag) : 3 ≤ bare p := by
  have gap {m n : ℕ} (hn : 1 ≤ n) (hh : n < m) : 3 ≤ m^2-n^2 := by
    have hh' := Nat.pow_le_pow_left (show n+1 ≤ m by omega) 2
    have : n^2+3 ≤ m^2 := by nlinarith only [hh',hn]
    omega
  obtain ⟨hm,hn,hne⟩ := mem_offDiag.mp hp
  rcases lt_or_gt_of_ne hne with h | h
  · rw [bare, Nat.dist_eq_sub_of_le (Nat.pow_le_pow_left h.le 2)]; exact gap (mem_Icc.mp hm).1 h
  · rw [bare, Nat.dist_eq_sub_of_le_right (Nat.pow_le_pow_left h.le 2)]; exact gap (mem_Icc.mp hn).1 h

theorem modulus_ne_zero_one {p : ℕ × ℕ} {U t : ℕ} (hp : p ∈ (Icc 1 U).offDiag) (ht : 0 < t) :
    t*bare p ≠ 0 ∧ t*bare p ≠ 1 := by
  have := (three_le_bare hp).trans (Nat.le_mul_of_pos_left (bare p) ht)
  omega

private theorem packet_of_ray_output {Yp : Host} {M N K J B F d : ℕ} {p : ℕ × ℕ}
    (hm : p.1 ∈ Icc M (2*M)) (hn : p.2 ∈ Icc M (2*M)) (hlt : p.2 < p.1)
    (hgap : M ≤ (16*rowBudget K)*(p.1-p.2)) (hd : 0 < d) (hdJ : d ≤ J)
    (hF : familyBudget K J B ≤ F)
    (out : ∃ (S : ℕ) (v : Phase) (C : Finset ℤ), 0 < S ∧ S ≤ B ∧ N ≤ B*C.card ∧
      ∀ h ∈ C, |h| ≤ 4*(N:ℤ) ∧ ∃ z : Phase, (h,z) ∈ W Yp 1 ∧
        ‖((S:ℤ)*((d:ℤ)*L (sqZ p.1) (sqZ p.2))) • z - h • v‖ ≤ (B:ℝ)*(M:ℝ)^2/N) :
    Packet Yp M N F p := by
  obtain ⟨S,v,C,hS,hSB,hc,hits⟩ := out
  obtain ⟨hlo,hhi⟩ := dyadic_bare_bounds hm hn hlt hgap
  have ht : 0 < S*d*2 := by positivity
  have hSD : S*d ≤ B*J := Nat.mul_le_mul hSB hdJ
  have hupper : 8*(B*J) ≤ F := by simpa only [← mul_assoc] using
    (show 8*B*J ≤ F by unfold familyBudget at hF; omega)
  have hB : B ≤ F := by unfold familyBudget at hF; omega
  refine ⟨S*d*2,v,C,ht,(by omega : S*d*2 ≤ 8*(B*J)).trans hupper,?_,?_,
    hc.trans (Nat.mul_le_mul_right _ hB),fun a ha => ?_⟩
  · exact hlo.trans (Nat.mul_le_mul (by unfold familyBudget at hF; omega)
      (Nat.le_mul_of_pos_left (bare p) ht))
  · calc
      _ ≤ ((B*J)*2)*(4*M^2) := Nat.mul_le_mul (Nat.mul_le_mul_right 2 hSD) hhi
      _ = (8*(B*J))*M^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hupper
  · obtain ⟨hb,z,hz,he⟩ := hits a ha
    refine ⟨hb,z,hz,?_⟩
    rw [modulus_smul hlt.le]; exact he.trans (width_mono hB)

private theorem offDiag_of_dyadic {M : ℕ} {p : ℕ × ℕ} (hM : 0 < M)
    (hm : p.1 ∈ Icc M (2*M)) (hn : p.2 ∈ Icc M (2*M)) (hlt : p.2 < p.1) :
    p ∈ (Icc 1 (2*M)).offDiag :=
  mem_offDiag.mpr ⟨Icc_subset_Icc_left hM hm,Icc_subset_Icc_left hM hn,hlt.ne'⟩

private theorem rayHit_mono {Yp Ym : Host} {l a r : ℤ} {v : Phase} {e e' : ℝ}
    (h : RayHit Yp Ym l a v r e) (he : e ≤ e') : RayHit Yp Ym l a v r e' := by
  obtain ⟨zp,zm,hp,hm,ep,em⟩ := h
  exact ⟨zp,zm,hp,hm,ep.trans he,em.trans he⟩

/-- Original signed dyadic triples to a family in the *unscaled* plus host. Any larger
ray-input and family-output capacities may be supplied. No mixed-doubling hypothesis,
preselected phases, lower bound on the asymptotic scale, or external row count. -/
theorem family_of_alignedHits_le {M H N K J B K' F : ℕ} {Yp Ym : Host} (T : Finset Triple)
    (hN : 0 < N) (hH : 0 < H) (hM : 0 < M) (hp : SmallHost Yp K) (hm : SmallHost Ym K)
    (hbox : ∀ x ∈ T, x.1 ∈ Icc (M:ℤ) (2*M) ∧ x.2.1 ∈ Icc (M:ℤ) (2*M) ∧ |x.2.2| ≤ H)
    (hd : M*H*M ≤ K*T.card) (hits : AlignedHits Yp Ym T (1/(N:ℝ))) (hJ : 0 < J)
    (recip : ReciprocalAt M ((2*rowBudget K)^10) J (320*(M:ℝ)^4*(1/(N:ℝ))))
    (hk' : familyRayBudget K J ≤ K') (oneRay : OneRayAt M H N K' B)
    (hF : familyBudget K J B ≤ F) : Family Yp M N F := by
  classical
  have hdpos : 0 < K*T.card := (by positivity : 0 < M*H*M).trans_le hd
  have hK : 0 < K := Nat.pos_of_ne_zero fun h => by simp [h] at hdpos
  have hR : 0 < rowBudget K := by unfold rowBudget; positivity
  have hKR : K ≤ 2*rowBudget K := by
    have h := Nat.le_self_pow (by decide : 2 ≠ 0) (12*K)
    unfold rowBudget; omega
  have hRK' : 8*rowBudget K ≤ K' := by unfold familyRayBudget at hk'; omega
  have hfreeze : (2*rowBudget K)*J ≤ K' := by unfold familyRayBudget at hk'; omega
  have hwidth : 832*J ≤ K' := by unfold familyRayBudget at hk'; omega
  have hKK' : K ≤ K' := by omega
  have hp' := smallHost_mono hp hKK'
  have hm' := smallHost_mono hm hKK'
  by_cases hcut : 8*rowBudget K ≤ M
  · obtain ⟨P,hcount,pairs⟩ := dyadic_rows T hK hcut hM hH hbox hd
    refine ⟨P,fun p hh => ?_,hcount.trans (Nat.mul_le_mul_right _ (by unfold familyBudget at hF; omega)),?_⟩
    · obtain ⟨h₁,h₂,hlt,_⟩ := pairs p hh; exact offDiag_of_dyadic hM h₁ h₂ hlt
    · intro p hh
      obtain ⟨h₁,h₂,hlt,hgap,_,G,I,hG,hcG,sites⟩ := pairs p hh
      have aligned {m : ℕ} {a : ℤ} (h : ∀ n ∈ I a, ((m:ℤ),(n:ℤ),a) ∈ T) :
          ∃ row, Aligned Yp Ym (sqZ m) a (I a) (1/(N:ℝ)) row :=
        exists_aligned_iff.mpr fun n hn => hits _ (h n hn)
      choose! u hu using fun a (ha : a ∈ G) => aligned (fun n hn => ((sites a ha).2.2 n hn).1)
      choose! v hv using fun a (ha : a ∈ G) => aligned (fun n hn => ((sites a ha).2.2 n hn).2)
      obtain ⟨d,A,φ,S,hd₀,hdJ,hAG,hcA,fib⟩ := fixed_rows G I u v hM (by omega) hJ
        (mem_Icc.mp h₁).2 (mem_Icc.mp h₂).2 (smallHost_mono hp hKR) (smallHost_mono hm hKR)
        (fun a ha => (sites a ha).1) (fun a ha => (sites a ha).2.1) hu hv recip
      apply packet_of_ray_output h₁ h₂ hlt hgap hd₀ hdJ hF
      apply oneRay Yp Ym _ A S φ hp' hm' (hAG.trans hG)
      · calc
          H ≤ (2*rowBudget K)*G.card := hcG
          _ ≤ (2*rowBudget K)*(J*A.card) := Nat.mul_le_mul_left _ hcA
          _ = ((2*rowBudget K)*J)*A.card := (mul_assoc ..).symm
          _ ≤ _ := Nat.mul_le_mul_right _ hfreeze
      · have he : 832*(J:ℝ)*(M:ℝ)^2*(1/(N:ℝ)) ≤ (K':ℝ)*(M:ℝ)^2/N := calc
          _ = ((832*J:ℕ):ℝ)*(M:ℝ)^2/N := by push_cast; ring
          _ ≤ _ := width_mono hwidth
        intro a ha
        obtain ⟨hS,hc,_,hLag⟩ := fib a ha
        exact ⟨hS.trans (sites a (hAG ha)).1,hc.trans (Nat.mul_le_mul_right _ (by omega)),
          fun r hr => rayHit_mono ((hLag r hr).2) he⟩
  · -- The genuine zero difference realizes the entire singleton square-difference set.
    let p : ℕ × ℕ := (2*M,M)
    have h₁ : p.1 ∈ Icc M (2*M) := mem_Icc.mpr ⟨by dsimp [p]; omega, le_rfl⟩
    have h₂ : p.2 ∈ Icc M (2*M) := mem_Icc.mpr ⟨le_rfl, by dsimp [p]; omega⟩
    have hlt : p.2 < p.1 := by dsimp [p]; omega
    have hgap : M ≤ (16*rowBudget K)*(p.1-p.2) := by
      rw [show p.1-p.2 = M by dsimp [p]; omega]; exact Nat.le_mul_of_pos_left _ (by positivity)
    have hsize : M^2 ≤ F := (Nat.pow_le_pow_left (by omega : M ≤ 8*rowBudget K) 2).trans
      (by unfold familyBudget at hF; omega)
    refine ⟨{p},singleton_subset_iff.mpr (offDiag_of_dyadic hM h₁ h₂ hlt),by simpa using hsize,?_⟩
    intro q hq; obtain rfl : q = p := mem_singleton.mp hq
    apply packet_of_ray_output h₁ h₂ hlt hgap (d := 1) (by decide) hJ hF
    let A := Icc (-(H:ℤ)) (H:ℤ)
    have hcA : H ≤ A.card := by dsimp only [A]; rw [Int.card_Icc]; omega
    apply oneRay Yp Ym _ A (fun _ => {M}) (fun _ => 0) hp' hm' (Subset.rfl)
      (hcA.trans (Nat.le_mul_of_pos_left _ (by omega)))
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card from Nat.pos_of_ne_zero fun h => by simp [h] at hdpos)
    obtain ⟨_,⟨zp,hzp,_⟩,⟨zm,hzm,_⟩⟩ := hits x hx
    have zeroW {Y : Host} (hY : Y.Nonempty) : ((0,0) : ℤ × Phase) ∈ W Y 1 := by
      rw [W_one]; exact hY.zero_mem_sub
    have he : (0:ℝ) ≤ (K':ℝ)*(M:ℝ)^2/N := div_nonneg (by positivity) (Nat.cast_pos.mpr hN).le
    intro a _
    refine ⟨singleton_subset_iff.mpr (mem_Icc.mpr ⟨le_rfl,by omega⟩),by simpa using (show M ≤ K' by omega),?_⟩
    intro r hr
    have hr₀ : 0 = r := by simpa only [mem_squareDiffs, mem_singleton, exists_eq_left,
      exists_prop, sub_self] using hr
    subst r
    exact ⟨0,0,by simpa only [zero_mul] using zeroW ⟨_,hzp⟩,
      by simpa only [zero_mul] using zeroW ⟨_,hzm⟩,
      by simpa only [zsmul_zero, zero_zsmul, sub_zero, norm_zero] using he,
      by simpa only [zsmul_zero, zero_zsmul, sub_zero, norm_zero] using he⟩

/-- Exact polynomial capacities for the two inverses and all outputs. -/
theorem family_of_alignedHits {M H N K J B : ℕ} {Yp Ym : Host} (T : Finset Triple)
    (hN : 0 < N) (hH : 0 < H) (hM : 0 < M) (hp : SmallHost Yp K) (hm : SmallHost Ym K)
    (hbox : ∀ x ∈ T, x.1 ∈ Icc (M:ℤ) (2*M) ∧ x.2.1 ∈ Icc (M:ℤ) (2*M) ∧ |x.2.2| ≤ H)
    (hd : M*H*M ≤ K*T.card) (hits : AlignedHits Yp Ym T (1/(N:ℝ))) (hJ : 0 < J)
    (recip : ReciprocalAt M ((2*rowBudget K)^10) J (320*(M:ℝ)^4*(1/(N:ℝ))))
    (oneRay : OneRayAt M H N (familyRayBudget K J) B) :
    Family Yp M N (familyBudget K J B) :=
  family_of_alignedHits_le T hN hH hM hp hm hbox hd hits hJ recip le_rfl oneRay le_rfl

end Erdos773.RayPacket
