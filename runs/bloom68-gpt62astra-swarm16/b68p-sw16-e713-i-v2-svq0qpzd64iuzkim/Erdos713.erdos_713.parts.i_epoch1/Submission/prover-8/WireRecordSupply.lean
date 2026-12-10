import Submission.WireRectRecord
import Submission.WireRectLocalCert
import Submission.WireRectAllowance
import Submission.WireCheapInterface
import Submission.StarWire.ArmTransport

/-! # Unconditional rectangular input for the star-wire argument

A graph whose extremal number is not little-o at the three-halves scale has,
on unbounded orders, free hosts with disjoint shores and a certified collection
of three-edge arms. No purity assumption on the forbidden graph is used.
-/

namespace Erdos713.WireCheap

open Finset Filter Real SimpleGraph
open WireRect WireRect.ArmTransport WireNumerics
open scoped Classical

private theorem ofLocal {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {U V : Finset (Fin n)} {A K C d t base : ℝ} {B : Box}
    (h : LocalBandCert G U V n A K C d t B) (hUV : Disjoint U V) (hbase : base ≤ A) :
    Nonempty (Supply G U V base) := by
  refine ⟨⟨hUV,B,_,_,_,_,_,h.U_eq,h.V_eq,?_,?_,?_,hbase.trans h.loss_ge,
    h.budget.large,h.budget.loss,by positivity,by positivity,h.cert⟩⟩
  · simpa only [← nb_card_eq_deg G] using h.left_degrees
  · simpa only [tr_adj G, ← nb_card_eq_deg G] using h.right_degrees
  · rw [← card_strict_loArms]; exact h.le_strict_arms G

/-- Actual arm certificate from one trimmed record satisfying the uniform loss budget. -/
theorem supply_of_record {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {P Q : Finset (Fin n)} {c C K d base A : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hcK : c ≤ K) (hd : d = K * sqrt n) (hdis : Disjoint P Q)
    (he : (n:ℝ)*d/C ≤ (e G P Q).card)
    (hP : ∀ u ∈ P, ((nb G Q u).card : ℝ) ≤ C*d)
    (hQ : ∀ v ∈ Q, ((nb G P v).card : ℝ) ≤ C*d) (hcap : IsCapped G (C*K) P Q)
    (a : Allowance.Certificate c C base base 0 n A) :
    ∃ U V : Finset (Fin n), Nonempty (Supply G U V base) := by
  let q₀ := Allowance.baseLoss c C base base
  have s : Allowance.Costs c C base base 0 n q₀ A := a.fixed
  have b₀ : Budget n q₀ K 0.00005 := ⟨s.base,s.large,s.init_le.trans a.loss,s.density hcK le_rfl⟩
  have b : Budget n A K 0.00005 := ⟨s.base,s.large.trans s.init_le,a.loss,s.density hcK s.init_le⟩
  have ge : base ≤ A := by simpa only [max_self] using s.trim.trans s.init_le
  have n0 : 0 < (n:ℝ) := zero_lt_one.trans s.base
  have d0 : 0 < d := hd ▸ by positivity
  have m0 : 0 < ((e G P Q).card:ℝ) := (show 0 < (n:ℝ)*d/C by positivity).trans_le he
  obtain ⟨edge,hedge⟩ := card_pos.mp (Nat.cast_pos.mp m0)
  obtain ⟨hu,hv,_⟩ := G.mem_interedges_iff.mp hedge
  have p0 : 0 < (P.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hu⟩)
  have q0 : 0 < (Q.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hv⟩)
  have hnP : P.card ≤ n := (card_le_univ P).trans_eq (Fintype.card_fin n)
  have hnQ : Q.card ≤ n := (card_le_univ Q).trans_eq (Fintype.card_fin n)
  have hCq := mul_le_mul_of_nonneg_right s.coeff d0.le
  have hDen : (n:ℝ)*d ≤ q₀*(e G P Q).card := by
    refine ((div_le_iff₀ hC).mp he).trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right s.coeff m0.le
  obtain ⟨htest,hfloor⟩ := global_split_inputs hK b₀ hd p0 q0
    (Nat.cast_le.mpr hnP) (Nat.cast_le.mpr hnQ) hCq hCq hDen
  let S := ((e G P Q).card:ℝ)^3/(4*(P.card:ℝ)*Q.card)
  have floor' : (n:ℝ)*d^3/(4*q₀^3) ≤ S := by simpa only [S,mul_assoc] using hfloor
  let r := globalRank (n:ℝ) K
  have hr : 0 < r := by dsimp [r,globalRank]; positivity
  have high {P' Q' : Finset (Fin n)} (H : HeavyBand G P' Q' (r/2) (C*d) 2 S n.log2)
      (hp' : P'.card ≤ n) (hc' : IsCapped G (C*K) P' Q')
      (hdeg : ∀ u ∈ Q', ((nb G P' u).card : ℝ) ≤ C*d) :
      ∃ U V : Finset (Fin n), Nonempty (Supply G U V base) := by
    have hEq : localAllowance n C q₀ A = A := s.local_max_eq
    have hbud : Budget n (localAllowance n C q₀ A) K 0.00005 := by rw [hEq]; exact b
    obtain ⟨u,i,U,V,m,F,_,h,_,hF⟩ := H.localCert G hp' hc' hdeg hK hd s.init_pos s.coeff hbud floor'
    exact ⟨U,V,ofLocal G hF h.disjoint (ge.trans_eq hEq.symm)⟩
  obtain low|hh|hh := dense_low_or_dyadic_split G hdis hnP hnQ (cP:=r/2) (cQ:=r/2)
    (by positivity) (by positivity) (by positivity) (by positivity) hP hQ (by simpa only [mul_assoc] using htest)
  · have hfloorA : 4*q₀^3 ≤ A := by
      simpa using s.multiple (B:=4) (i:=3) (l:=1) (by norm_num) (by decide) zero_le_one (Allowance.one_le_logScale n)
    have hlow := floor'.trans low
    have hmass : (n:ℝ)*d^3 ≤ A*(loArms G P Q (r/2) (r/2)).card := by
      refine ((div_le_iff₀ (show 0 < 4*q₀^3 by positivity [s.init_pos])).mp hlow).trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hfloorA (Nat.cast_nonneg _)
    have hpos : 0 < ((loArms G P Q (r/2) (r/2)).card:ℝ) := pos_of_mul_pos_right
      ((show 0 < (n:ℝ)*d^3 by positivity).trans_le hmass) s.allow_pos.le
    let B : Box := ⟨P.card,Q.card,C*d,C*d,(loArms G P Q (r/2) (r/2)).card,
      p0,q0,mul_pos hC d0,mul_pos hC d0,hpos⟩
    have hD := mul_le_mul_of_nonneg_right (s.coeff.trans s.init_le) d0.le
    have hB : Balanced B n A d := ⟨Nat.cast_le.mpr hnP,Nat.cast_le.mpr hnQ,hD,hD,hmass⟩
    refine ⟨P,Q,⟨⟨hdis,B,A,r,r,0.999,0.999,rfl,rfl,?_,?_,?_,ge,b.large,
      (b.weaken (show (0.00005 : ℝ) ≤ 0.001 by norm_num)).loss,hr.le,hr.le,balanced_cert B hK hd b hB⟩⟩⟩
    · simpa only [← nb_card_eq_deg G] using hP
    · simpa only [tr_adj G, ← nb_card_eq_deg G] using hQ
    · exact Nat.cast_le.mpr (loArms_le_lowArms G P Q (half_lt_self hr) (half_lt_self hr))
  · exact high hh hnP hcap hQ
  · exact high hh hnQ hcap.swap hP

/-- No input about density regularity, degree bounds, graph dimensions, or a
power law: a non-cheap target yields arbitrarily large certified free hosts. -/
theorem exists_record_supply {W : Type*} (L : SimpleGraph W)
    (hnc : ¬ ((fun n : ℕ ↦ (extremalNumber n L : ℝ)) =o[atTop] (fun n : ℕ ↦ (n:ℝ)^(3/2:ℝ))))
    (base : ℝ) (N : ℕ) : ∃ n ≥ N, ∃ (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)),
      L.Free G ∧ Nonempty (Supply G A B base) := by
  obtain ⟨c,hc,C,hC,rec⟩ := exists_record_rectangle L hnc
  obtain ⟨N₀,good⟩ := Allowance.exists_threshold hc C base base 0
  obtain ⟨n,hn,_,G,P,Q,K,d,hfree,hdis,hcK,hd,he,hP,hQ,hcap,_⟩ := rec (max N N₀)
  obtain ⟨A,B,hs⟩ := supply_of_record G hC (hc.trans_le hcK) hcK hd hdis he hP hQ hcap
    (good n ((le_max_right ..).trans hn))
  exact ⟨n,(le_max_left ..).trans hn,G,A,B,hfree,hs⟩

end Erdos713.WireCheap
