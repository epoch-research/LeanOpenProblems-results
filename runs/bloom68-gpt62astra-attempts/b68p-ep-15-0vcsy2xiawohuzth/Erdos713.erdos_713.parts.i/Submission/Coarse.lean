import Submission.CoarseIncidence

/-! # Uniform integrability of codegrees in every fixed degree trim

Imports the hereditary, trimming, and partner bounds. To estimate the tail, pay
separately for the diagonal and heavy partners. Every other above-threshold
pair gives a *soft path for each witness*, not a count with square multiplicity.
-/
namespace E713
open Finset SimpleGraph Capture
open scoped Classical
noncomputable section
namespace Coarse

/-- A finite charging inequality, independent of freeness and of the choice of scale. -/
theorem tailMass_le_soft {V : Type*} [Fintype V] (G : SimpleGraph V) (t : ℝ) (K M : ℕ)
    (hP : ∀ x, (partners G t).degree x ≤ K) (deg : ∀ x, G.degree x ≤ M) :
    tailMass G (K+1) ≤ (softPaths G t).card + Fintype.card V*((K+1)*M) := by
  let bad (v : V) := insert v (N (partners G t) v)
  have bd (x : V) : (bad x).card ≤ K+1 := (card_insert_le ..).trans (Nat.add_le_add_right (hP x) _)
  have light {x y : V} (h : y ∉ bad x) : x ≠ y ∧ (cg G x y:ℝ) < t := by
    obtain ⟨hne,hn⟩ : y ≠ x ∧ y ∉ N (partners G t) x := by simpa only [bad,mem_insert,not_or] using h
    exact ⟨hne.symm,lt_of_not_ge fun ht => hn (memN.mpr (show (partners G t).Adj x y from ⟨hne.symm,ht⟩))⟩
  let fiber (x y : V) := univ.filter (fun v => ((x,y),v) ∈ softPaths G t)
  have pay (x y : V) : (if K+1 < cg G x y then cg G x y else 0) ≤
      (fiber x y).card + if y ∈ bad x then M else 0 := by
    by_cases many : K+1 < cg G x y
    · rw [if_pos many]
      by_cases hy : y ∈ bad x
      · rw [if_pos hy]; exact ((cg_le_deg G x y).trans (deg x)).trans (Nat.le_add_left ..)
      rw [if_neg hy,add_zero,← common_card]
      apply card_le_card
      intro v hv
      have more : (bad v).card < (common G x y).card := (bd v).trans_lt many
      obtain ⟨w,hw,fresh⟩ := exists_mem_notMem_of_card_lt_card more
      obtain ⟨vx,vy⟩ := memCommon.mp hv
      obtain ⟨wx,wy⟩ := memCommon.mp hw
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      exact mem_filter.mpr ⟨mem_univ _,w,(light hy).1,(light fresh).1,vx.symm,vy.symm,wx.symm,wy.symm,
        (light hy).2,(light fresh).2⟩
    · rw [if_neg many]; exact Nat.zero_le _
  have fibers : (∑ x, ∑ y, (fiber x y).card) = (softPaths G t).card := by
    have eq : (∑ p : Path V, if p ∈ softPaths G t then 1 else 0) = (softPaths G t).card := by simp
    simpa only [Fintype.sum_prod_type,fiber,card_filter] using eq
  have err (x : V) : (∑ y, if y ∈ bad x then M else 0) ≤ (K+1)*M := by
    rw [← sum_filter]; simpa only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,Nat.cast_id] using
      (show (bad x).card*M ≤ (K+1)*M from Nat.mul_le_mul_right _ (bd x))
  have total := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ) (fun y _ => pay x y))
  simp only [sum_add_distrib,fibers] at total
  exact total.trans (Nat.add_le_add_left ((sum_le_sum (s := univ) (fun x _ => err x)).trans_eq (by simp)) _)

end Coarse

/-- For every desired error, choose the softness scale first and then the fixed
tail cutoff from the partner-degree bound at that scale. -/
theorem tailBound : TailBound := by
  intro D ε hD hε
  have he := half_pos hε
  obtain ⟨b,hb,Nc,cap⟩ := soft_capture D (ε/2) hD.le he
  obtain ⟨K,Np,heavy⟩ := partnerBound D b hD hb
  let L := ((K+1:ℕ):ℝ)*D/(ε/2)
  refine ⟨K+1,max (max Nc Np) ⌈L^2⌉₊,?_⟩
  intro V _ G free size trim
  let n := Fintype.card V
  let s := Real.sqrt (n:ℝ)
  let M := ⌊D*s⌋₊
  have sn : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have deg (x : V) : G.degree x ≤ M := Nat.le_floor (trim x)
  have mr : (M:ℝ) ≤ D*s := Nat.floor_le (mul_nonneg hD.le sn)
  have hcap : ((softPaths G (b*s)).card:ℝ) < ε/2*(n:ℝ)^2 := cap G b hb.le le_rfl (by omega) free (fun x => trim x)
  have hP := heavy G free (by omega : Np ≤ Fintype.card V) trim
  have charge : (tailMass G (K+1):ℝ) ≤ ((softPaths G (b*s)).card:ℝ) + (n:ℝ)*(((K+1:ℕ):ℝ)*(M:ℝ)) := by
    exact_mod_cast Coarse.tailMass_le_soft G (b*s) K M hP deg
  have ls : L ≤ s := Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr (show ⌈L^2⌉₊ ≤ n from (le_max_right ..).trans size)))
  have scale : ((K+1:ℕ):ℝ)*D ≤ (ε/2)*s := by simpa only [mul_comm s] using (div_le_iff₀ he).mp ls
  have err : (n:ℝ)*(((K+1:ℕ):ℝ)*(M:ℝ)) ≤ (ε/2)*(n:ℝ)^2 := calc
    _ ≤ (n:ℝ)*(((K+1:ℕ):ℝ)*(D*s)) := by gcongr
    _ = (((K+1:ℕ):ℝ)*D)*((n:ℝ)*s) := by ring
    _ ≤ ((ε/2)*s)*((n:ℝ)*s) := mul_le_mul_of_nonneg_right scale (mul_nonneg (by positivity) sn)
    _ = _ := by rw [← ss]; ring
  change _ ≤ ε*(n:ℝ)^2
  linarith only [charge,hcap,err]

end
end E713
