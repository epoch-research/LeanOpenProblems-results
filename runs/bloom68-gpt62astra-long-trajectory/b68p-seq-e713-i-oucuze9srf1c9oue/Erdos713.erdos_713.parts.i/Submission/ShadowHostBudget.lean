import Submission.ShadowHostCount

/-! Finite near-Moore budgets, followed by simultaneous averaging over the
pole. `R` is an arbitrary exceptional set on ambient ordered pairs. -/
namespace Shadow713.Host
open Finset Function SimpleGraph
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem tangent {A : Type*} [Fintype A] (f : A → ℝ) (t : ℝ) :
    2*t*(∑ a, f a) - Fintype.card A*t^2 ≤ ∑ a, (f a)^2 := by
  have h := sum_le_sum (s := (univ : Finset A)) (fun a _ ↦ show 2*t*f a-t^2 ≤ (f a)^2 by nlinarith [sq_nonneg (f a-t)])
  simpa only [sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] using h

structure Budget (G : SimpleGraph V) (k e : ℝ) (d : ℕ) : Prop where
  order : (Fintype.card V : ℝ) = k^3
  one : 1 ≤ k
  small : 0 < e
  small_le : e ≤ 1
  cap : ∀ v, deg G v ≤ d
  sharp : (d : ℝ) ≤ (1+e)*k
  mass : (1-e)*k^7 ≤ ∑ q : V × V, ((blockV G q.1 q.2).card : ℝ)

theorem budget_of_prepared {k ρ : ℝ} (hc : (Fintype.card V : ℝ) = k^3) (hk : 1 ≤ k)
    (hr : 0 < ρ) (hle : 50*ρ ≤ 1) (hbig : 1 ≤ ρ*k) (h : Prepared G k ρ) :
    ∃ d, Budget G k (50*ρ) d := by
  let d := ⌊(1+ρ)*k⌋₊
  have kp : 0 ≤ k := by linarith
  have hd : ∀ v, deg G v ≤ d := fun v ↦ Nat.le_floor (h.cap v)
  have hD : (d : ℝ) ≤ (1+ρ)*k := Nat.floor_le (by positivity)
  have h2 : (d : ℝ) ≤ 2*k := hD.trans (mul_le_mul_of_nonneg_right (by linarith) kp)
  have hdeg : ∑ v, (deg G v : ℝ) ≤ 2*k^4 := by
    have hh := sum_le_sum (s := (univ : Finset V)) (fun v _ ↦ (Nat.cast_le.mpr (hd v)).trans h2)
    simpa only [sum_const,card_univ,nsmul_eq_mul,hc,show k^3*(2*k) = 2*k^4 by ring] using hh
  have hsq := tangent (fun v ↦ (deg G v : ℝ)) k
  have ht := mul_le_mul_of_nonneg_left h.lower (show 0 ≤ 2*k by positivity)
  have hw := Nat.cast_le (α := ℝ) |>.mpr (wedges h.square_free)
  push_cast at hw
  have hs : (1-7*ρ)*k^5 ≤ ∑ z, ((safeSet G z).card : ℝ) := by
    rw [hc] at hsq
    linarith only [hsq,ht,hw,h.hex_bound,hdeg,mul_le_mul_of_nonneg_right hbig (pow_nonneg kp 4)]
  have hsq' := tangent (fun v ↦ ((safeSet G v).card : ℝ)) (k^2)
  rw [hc] at hsq'
  have hcost := Nat.cast_le (α := ℝ) |>.mpr (channel_mass h.square_free hd)
  push_cast at hcost; rw [hc] at hcost
  have dd : (d:ℝ)^3 + (1 + d + (d:ℝ)^2)*d ≤ 24*k^3 := by
    calc _ ≤ (2*k)^3 + (1+2*k+(2*k)^2)*(2*k) := by gcongr
         _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hk) kp,
           mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg k)]
  refine ⟨d,hc,hk,by positivity,hle,hd,hD.trans (mul_le_mul_of_nonneg_right (by linarith) kp),?_⟩
  linarith only [hsq',mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*k^2 by positivity),hcost,
    mul_le_mul_of_nonneg_left dd (pow_nonneg kp 3),mul_le_mul_of_nonneg_right hbig (pow_nonneg kp 6),
    mul_nonneg hr.le (pow_nonneg kp 7)]

variable {k e : ℝ} {d : ℕ}

def deficit (G : SimpleGraph V) (L : ℝ) (q : V × V) := L - (blockV G q.1 q.2).card

theorem blockV_cap (sqf : SquareFree G) (p b : V) : (blockV G p b).card ≤ deg G p := by
  rw [← block_card p b (fun _ _ ↦ False)]; exact block_cap sqf _

theorem Budget.def_nonneg (B : Budget G k e d) (sqf : SquareFree G) (q : V × V) :
    0 ≤ deficit G ((1+e)*k) q := sub_nonneg.mpr ((Nat.cast_le.mpr ((blockV_cap sqf ..).trans (B.cap _))).trans B.sharp)

theorem Budget.def_sum (B : Budget G k e d) : ∑ q, deficit G ((1+e)*k) q ≤ 2*e*k^7 := by
  simp only [deficit,sum_sub_distrib,sum_const,card_univ,Fintype.card_prod,Nat.cast_mul,nsmul_eq_mul,B.order]
  linarith only [B.mass]

theorem Budget.two (B : Budget G k e d) : (d:ℝ) ≤ 2*k := B.sharp.trans (mul_le_mul_of_nonneg_right
  (by linarith only [B.small_le]) (by linarith only [B.one]))

/-- Given few ambient exceptions, a single pole has both a near-saturated
block sum and few occurrences of exceptions on different radials. -/
theorem choose_pole (sqf : SquareFree G) (B : Budget G k e d) (R : Finset (V × V))
    {s : ℝ} (he : 4*e ≤ s) (hr : (R.card : ℝ) ≤ (s/4)*k^6) :
    ∃ p, (1-s)*k^4 ≤ ∑ b, ((blockV G p b).card : ℝ) ∧
      ((R.filter fun q ↦ q ∈ jets G p).card : ℝ) ≤ s*k^4 := by
  have kp : 0 < k := by linarith only [B.one]
  let L := (1+e)*k
  let F (p : V) := ((R.filter fun q ↦ q ∈ jets G p).card : ℝ)
  let A (p : V) := ∑ b, deficit G L (p,b)
  have hF : ∑ p, F p ≤ (s/4*k^6)*(2*k) := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr (transfer sqf B.cap R); push_cast at hh
    have hs : 0 ≤ s := by linarith only [B.small,he]
    exact hh.trans (mul_le_mul hr B.two (Nat.cast_nonneg _) (by positivity))
  have hA : ∑ p, A p ≤ 2*e*k^7 := by simpa only [A,L,Fintype.sum_prod_type] using B.def_sum
  have hsum : ∑ p, (A p+F p) ≤ ∑ _p : V, s*k^4 := by
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,B.order]
    linarith only [hF,hA,mul_le_mul_of_nonneg_right he (pow_nonneg kp.le 7)]
  haveI : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp (B.order.symm ▸ pow_pos kp 3))
  obtain ⟨p,_,hp⟩ := exists_le_of_sum_le univ_nonempty hsum
  have hn : 0 ≤ A p := sum_nonneg fun b _ ↦ B.def_nonneg sqf (p,b)
  have hn' : 0 ≤ F p := Nat.cast_nonneg _
  refine ⟨p,?_,by linarith⟩
  dsimp only [A,L,deficit] at hp; rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,B.order] at hp
  linarith only [hp,hn',mul_nonneg B.small.le (pow_nonneg kp.le 4)]

end
end Shadow713.Host
