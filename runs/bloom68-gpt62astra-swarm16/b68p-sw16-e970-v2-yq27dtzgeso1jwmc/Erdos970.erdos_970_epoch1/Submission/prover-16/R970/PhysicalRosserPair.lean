import Submission.R970.PhysicalRosserBins

/-! # Charging actual pair children and last-prime bins
The intermediate and terminal prime sets here are arbitrary finite sets, not
an idealized density. `pair_budget` is the useful local Bellman inequality. -/
namespace PhysicalRosser
open Finset Real
noncomputable section
variable (B : Bins)

lemma Bins.bmono {m n : ℕ} (hm : B.R ≤ m) (hmn : m ≤ n) : b m ≤ b n := by
  have h : 0 < m := by by_contra! hn; have hh := B.bbig hm; simp [Nat.eq_zero_of_le_zero hn,b] at hh; linarith
  exact Real.log_le_log (Nat.cast_pos.mpr h) (Nat.cast_le.mpr hmn)

/-- A reciprocal-bin upper bound, including the final endpoint debit. -/
lemma recip_pack {m : ℕ} {s : Finset ℕ} {k : ℝ} (hm : B.R ≤ m) (hk : B.u m ≤ k)
    (hs : ∀ p∈s, m<p ∧ p.Prime ∧ B.u p ≤ k) :
    ∑ p∈s, wt p / B.u p ≤ 1/B.u m - 1/k := by
  apply pack (lo:=fun p => B.u (p-1)) (hi:=B.u) (S:=k) hk le_rfl
  · intro x y hxy hyy _; exact one_div_le_one_div_of_le ((B.upos hm).trans_le hxy) hyy
  · intro p hp; obtain ⟨h,_,hk⟩ := hs p hp
    exact ⟨B.mono (by omega),B.mono (by omega),hk⟩
  · intro i _ j _ hij; exact B.mono (by omega)
  · intro p hp; obtain ⟨h, hpr, _⟩ := hs p hp
    have h₁ := B.upos (n:=p-1) (by omega); have h₂ := B.upos (n:=p) (by omega)
    have hle := (B.mono (Nat.sub_le p 1)).trans (B.lower p (by omega))
    field_simp
    linarith only [B.jump p hpr,mul_le_mul_of_nonneg_right hle (wt_nn p)]

private lemma inner_bound {Y : ℝ} {p : ℕ} {s : Finset ℕ} (hp : B.R ≤ p) (hb : b p ≤ Y)
    (hs : ∀ q∈s, p<q ∧ q.Prime ∧ 2*b q ≤ Y+b p) :
    ∑ q∈s, wt q * W B (Y+b p+b q) q ≤
      ((Y+b p)^2 / B.u p - 2*(Y+b p)) * (1+36*B.E/B.u p) := by
  have hu := B.upos hp; have hbu := B.lower p hp
  have hY : 0 < Y+b p := by linarith
  have hT : B.u p ≤ (Y+b p)/2 := by linarith
  have hR := recip_pack B hp hT (s:=s) (fun q hq => by
    obtain ⟨h,hpr,hc⟩ := hs q hq
    exact ⟨h,hpr,by linarith [B.lower q (by omega : B.R ≤ q)]⟩)
  calc ∑ q∈s, wt q * W B (Y+b p+b q) q ≤ ∑ q∈s, (wt q / B.u q) * ((Y+b p)^2*(1+36*B.E/B.u p)) := by
          apply sum_le_sum; intro q hq
          have hqp := (hs q hq).1.le; have hqu := B.upos (hp.trans hqp)
          have hfac := div_le_div_of_nonneg_left (by linarith [B.E1] : 0≤36*B.E) hu (B.mono hqp)
          simp only [W,add_sub_cancel_right]
          calc _ = (wt q/B.u q*(Y+b p)^2)*(1+36*B.E/B.u q) := by ring
               _ ≤ _ := by rw [mul_assoc]; gcongr; exact div_nonneg (wt_nn _) hqu.le
    _ = (∑ q∈s, wt q/B.u q) * _ := (sum_mul ..).symm
    _ ≤ (1/B.u p-1/((Y+b p)/2))*((Y+b p)^2*(1+36*B.E/B.u p)) :=
          mul_le_mul_of_nonneg_right hR (by have := B.Epos; positivity)
    _ = _ := by field_simp

/-- Packing the pair sum up to `k`, without discarding the unused endpoint. -/
lemma pair_pack {Y k : ℝ} {m : ℕ} {s : Finset ℕ} {c : ℕ → Finset ℕ}
    (hm : B.R ≤ m) (hk : B.u m ≤ k) (hkS : k ≤ Y+B.E)
    (hs : ∀ p∈s, m<p ∧ p.Prime ∧ B.u p ≤ k ∧ b p ≤ Y)
    (hc : ∀ p∈s, ∀ q∈c p, p<q ∧ q.Prime ∧ 2*b q ≤ Y+b p) :
    ∑ p∈s, wt p * ∑ q∈c p, wt q * W B (Y+b p+b q) q ≤
        P B (Y+B.E) (B.u m) - P B (Y+B.E) k := by
  apply pack (lo:=fun p => B.u (p-1)) (hi:=B.u) hk hkS
  · intro x y hx hxy hy; exact P_anti B ((B.upos hm).trans_le hx) hxy hy
  · intro p hp; obtain ⟨h,_,h',_⟩ := hs p hp
    exact ⟨B.mono (by omega), B.mono (by omega), h'⟩
  · intro i _ j _ hij; exact B.mono (by omega)
  · intro p hp
    obtain ⟨hmp,hpr,hku,hby⟩ := hs p hp
    have hRp := hm.trans hmp.le
    have hlo := B.upos (n:=p-1) (by omega); have hu := B.upos hRp
    have hbl := B.lower p hRp; have hbu := B.upper p hRp
    have hS := hku.trans hkS; have hb0 := hu.trans_le hbl
    have hi := inner_bound B hRp hby (hc p hp)
    have hle : ((Y+b p)^2 / B.u p - 2*(Y+b p)) ≤ (Y+B.E)^2 / B.u p - B.u p := by
      have H : (Y+b p - B.u p)^2 ≤ (Y+B.E)^2 := by gcongr <;> linarith
      field_simp at H ⊢; nlinarith only [H]
    have hfac : 0≤1+36*B.E/B.u p := by have := B.Epos; positivity
    have hwt := wt_nn p
    have hcomp : 0≤(Y+B.E)^2/(B.u p)^2-1 := sub_nonneg.mpr ((one_le_div (sq_pos_of_pos hu)).2
      (pow_le_pow_left₀ hu.le hS 2))
    calc wt p * ∑ q∈c p, wt q * W B (Y+b p+b q) q ≤
        wt p * (((Y+B.E)^2 / B.u p - B.u p) * (1+36*B.E/B.u p)) := by
          exact mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_right hle hfac)) hwt
      _ = (B.u p*wt p)*((Y+B.E)^2/(B.u p)^2-1)*(1+36*B.E/B.u p) := by field_simp
      _ ≤ (B.u p-B.u (p-1))*((Y+B.E)^2/(B.u p)^2-1)*(1+36*B.E/B.u p) := by
          rw [B.jump p hpr]; gcongr
      _ ≤ _ := P_drop B hlo (B.mono (Nat.sub_le ..)) hS

lemma coarse_budget {m : ℕ} {Y : ℝ} (hm : B.R ≤ m) (h : B.u m ≤ Y+B.E) :
    P B (Y+B.E) (B.u m) ≤ 2 * (Y+B.E-B.u m)^2/B.u m := by
  have hu := B.upos hm; have hS := hu.trans_le h
  have h1 : (2*(Y+B.E)+B.u m)/(3*(Y+B.E)) ≤ 1 := (div_le_one₀ (by linarith)).2 (by linarith)
  have h2 : 36*B.E/B.u m ≤ 1 := (div_le_one₀ hu).2 (B.ubase hm)
  have h3 := mul_le_mul h2 h1 (by positivity : 0≤(2*(Y+B.E)+B.u m)/(3*(Y+B.E))) zero_le_one
  unfold P F G
  have h4 := mul_le_mul_of_nonneg_left h3 (div_nonneg (sq_nonneg (Y+B.E-B.u m)) hu.le)
  simp only [div_eq_mul_inv,← inv_pow] at h4 ⊢; linarith only [h4]

/-- Unit-width last-prime estimate from the very same bins (no prime-counting theorem). -/
lemma terminal_bound {r : ℝ} {s : Finset ℕ} (hr : 1≤r)
    (hs : ∀ p∈s, B.R<p ∧ p.Prime ∧ r ≤ b p ∧ b p ≤ r+1) :
    (r+1) * (∑ p∈s, wt p) ≤ 2*(B.E+2) := by
  have H : ∑ p∈s, r*wt p ≤ -(r-B.E-1) - (-(r+1)) := by
    apply pack (F:=fun x => -x) (lo:=fun p => B.u (p-1)) (hi:=B.u) (S:=r+1)
        (by linarith [B.E1]) le_rfl (fun _ h _ => neg_le_neg h)
    · intro p hp
      obtain ⟨h,hp,hr',hr''⟩ := hs p hp
      have hp0 : (0:ℝ)<p := Nat.cast_pos.mpr hp.pos
      have hj := B.jump p hp
      have hj1 : b p*wt p ≤ 1 := by simpa [b,wt,← div_eq_mul_inv] using (div_le_one₀ hp0).2 (log_le_self hp0.le)
      exact ⟨by linarith [B.upper p h.le],B.mono (Nat.sub_le ..),(B.lower p h.le).trans hr''⟩
    · intro i _ j _ h; exact B.mono (by omega)
    · intro p hp
      obtain ⟨_,h,hr',_⟩ := hs p hp
      linarith only [B.jump p h,mul_le_mul_of_nonneg_right hr' (wt_nn p)]
  rw [← mul_sum] at H
  have n := sum_nonneg (s:=s) (fun p _ => wt_nn p)
  nlinarith only [H,mul_nonneg (sub_nonneg.mpr hr) n]

/-- Finite Bellman step. `s,c` are live pairs; `e` is the terminal-prime set.
The two branches can both contribute at the same state. The inequalities on
`b` are PHYSICAL log inequalities, and there are no auxiliary prime choices. -/
lemma pair_budget {L Y : ℝ} {m : ℕ} {s e : Finset ℕ} {c : ℕ → Finset ℕ}
    (hm : B.R ≤ m) (hreg : 3*b m ≤ Y)
    (hs : ∀ p∈s, m<p ∧ p.Prime ∧ 2*b p ≤ L-Y ∧ b p ≤ Y)
    (hc : ∀ p∈s, ∀ q∈c p, p<q ∧ q.Prime ∧ 2*b q ≤ Y+b p)
    (he : ∀ p∈e, m<p ∧ p.Prime ∧ L-Y≤b p ∧ b p≤L-Y+1 ∧ 2*b p≤L) :
    L^2 * (∑ p∈e, wt p) + (32*(B.E+2))*(∑ p∈s, wt p * ∑ q∈c p, wt q*W B (Y+b p+b q) q)
        ≤ (32*(B.E+2)) * W B Y m := by
  let U := max (B.u m) (min (Y+B.E) ((L-Y)/2))
  have hu := B.upos hm; have hbl := B.lower m hm
  have hU : B.u m ≤ U := le_max_left ..
  have hUS : U ≤ Y+B.E := max_le (by linarith [B.E1]) (min_le_left ..)
  have hU0 := hu.trans_le hU
  have hS0 := hU0.trans_le hUS
  have hsum := pair_pack B hm hU hUS (c:=c) (s:=s) (fun p hp => by
    obtain ⟨h,hp,hr,hy⟩ := hs p hp
    have hb := B.lower p (hm.trans h.le)
    exact ⟨h,hp,(le_min (by linarith [B.E1]) (by linarith)).trans (le_max_right ..),hy⟩) hc
  have hw := regular_budget B hm hreg
  have hF := F_le_P B hU0 hS0
  have hC : 0 ≤ 32*(B.E+2) := by linarith [B.E1]
  suffices H : L^2*(∑ p∈e, wt p) ≤ 32*(B.E+2)*F (Y+B.E) U by
    linarith only [H,mul_le_mul_of_nonneg_left hsum hC,mul_le_mul_of_nonneg_left hw hC,
      mul_le_mul_of_nonneg_left hF hC]
  rcases e.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
  · simp only [sum_empty,mul_zero]; unfold F; positivity
  obtain ⟨hmp,_,hr0,hr1,hcap⟩ := he p hp
  have hb := B.bmono hm hmp.le
  have hr : 1 ≤ L-Y := by linarith [B.bbig (hm.trans hmp.le)]
  have hL : 0 ≤ L := by linarith
  have hU1 : U ≤ L-Y+1 := max_le (by linarith) ((min_le_right ..).trans (by linarith))
  have hU2 : U ≤ Y/2 := max_le (by linarith) ((min_le_right ..).trans (by linarith))
  have hsq : L^2 ≤ 16*(Y+B.E-U)^2 := by
    have h := pow_le_pow_left₀ hL (show L≤4*(Y+B.E-U) by linarith [B.E1]) 2
    linarith only [h]
  have ht := terminal_bound B hr (s:=e) (fun q hq => by
    obtain ⟨hq',h,r,t,_⟩ := he q hq; exact ⟨hm.trans_lt hq',h,r,t⟩)
  have hn := sum_nonneg (s:=e) (fun p _ => wt_nn p)
  have ht' := (mul_le_mul_of_nonneg_right hU1 hn).trans ht
  unfold F; rw [← mul_div_assoc,le_div_iff₀ hU0]
  nlinarith only [mul_le_mul_of_nonneg_left ht' (sq_nonneg L),mul_le_mul_of_nonneg_right hsq
      (by linarith [B.E1] : 0≤2*(B.E+2))]

end
end PhysicalRosser
