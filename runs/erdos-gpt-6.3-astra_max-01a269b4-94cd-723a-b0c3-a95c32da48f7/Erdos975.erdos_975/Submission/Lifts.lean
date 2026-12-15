import Submission.Idempotents
import Submission.ResidueCounts
import Submission.PrimeRoots

/-!
# Lifting simple polynomial roots and averaging the idempotent phases

For a simple root modulo `p`, the first digit after division by `p` is affine in
the lift variable. This yields a cancellation factor `3/4` on average. Distinct
primes give independent factors on a complete block of lifts.
-/

noncomputable section
open Finset Polynomial

namespace Erdos975

variable {f H : ℤ[X]} {p r d N R : ℕ}

/-- Common prime factors of polynomial values are confined to `R`. -/
def Confined (f H : ℤ[X]) (R : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ n : ℤ, (p : ℤ) ∣ f.eval n → (p : ℤ) ∣ H.eval n → p ∣ R

/-- The prime appears once in the modulus and does not divide the exceptional
integer `R`. -/
def SimpleAt (R d p : ℕ) : Prop :=
  p.Prime ∧ p ∣ d ∧ ¬ p ^ 2 ∣ d ∧ ¬ p ∣ R

private lemma bump_avg [Fact p.Prime] {a b c : ZMod p} (hb : b ≠ 0) (hc : c ≠ 0) :
    ∑ k : ZMod p, bump p ((a+b*k)⁻¹*c) = p * (3/4 : ℝ) := by
  let e := ((Equiv.mulLeft₀ b hb).trans (Equiv.addLeft a)).trans (Equiv.inv _)
  have he : (∑ k : ZMod p, bump p ((a+b*k)⁻¹*c)) =
      ∑ z : ZMod p, bump p (z*c) := Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [he]
  unfold bump
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,← sum_div,
    ← Complex.re_sum,AddChar.sum_mulShift c (ZMod.isPrimitive_stdAddChar _),if_neg hc]
  simp

/-- Affine dependence of the lift on `k` modulo `p`. -/
private lemma lift_eval (hp : p.Prime) (hp' : p ∣ d) (hr : (p : ℤ) ∣ f.eval (r:ℤ))
    (k : ℕ) :
    ((↑(f.eval (↑(r+d*k:ℕ) : ℤ) / p : ℤ) : ZMod p)) =
      ((↑(f.eval (r:ℤ) / p : ℤ) : ZMod p)) +
        ((↑(f.derivative.eval (r:ℤ)) : ZMod p) * ↑(d/p:ℕ)) * k := by
  obtain ⟨w,hw⟩ := f.binomExpansion (r:ℤ) ((d:ℤ)*k)
  have he : f.eval ((r:ℤ)+(d:ℤ)*k) = f.eval (r:ℤ) + (p:ℤ) *
      (f.derivative.eval (r:ℤ) * ↑(d/p:ℕ) * k + (p:ℤ)*w*(↑(d/p:ℕ) * (k:ℤ))^2) := by
    rw [hw]
    rw [show (d:ℤ) = (p:ℤ) * ↑(d/p:ℕ) by exact_mod_cast (Nat.mul_div_cancel' hp').symm]
    ring
  rw [Nat.cast_add,Nat.cast_mul,he,Int.add_ediv_of_dvd_left hr,
    Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hp.ne_zero)]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,ZMod.natCast_self,zero_mul,add_zero]

lemma lift_avg (hf : f.natDegree ≠ 0) (hc : Confined f H R)
    (hp : SimpleAt (R * (f.resultant f.derivative).natAbs) d p)
    (hr : (d:ℤ) ∣ f.eval (r:ℤ)) :
    ∃ w : ZMod p → ℝ, (∀ x, 0 ≤ w x) ∧
      (∀ k : ℕ, liftWeight p (f.eval ↑(r+d*k)) (H.eval ↑(r+d*k)) = w k) ∧
      (let : NeZero p := ⟨hp.1.ne_zero⟩
       ∑ k, w k) = p * (3/4 : ℝ) := by
  obtain ⟨hp,hd,hd',hR⟩ := hp
  let : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := ↑(f.eval (r:ℤ) / p : ℤ)
  let b : ZMod p := ↑(f.derivative.eval (r:ℤ)) * ↑(d/p:ℕ)
  let c : ZMod p := ↑(H.eval (r:ℤ))
  have hr' := (Int.natCast_dvd_natCast.mpr hd).trans hr
  have hb : b ≠ 0 := by
    apply mul_ne_zero
    · rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro h
      exact hR (dvd_mul_of_dvd_right (by
        simpa using Int.natAbs_dvd_natAbs.mpr (dvd_derivative_resultant hf hr' h)) _)
    · rw [Ne,ZMod.natCast_eq_zero_iff]
      intro h
      apply hd'
      rw [sq]
      exact (Nat.mul_dvd_mul_left _ h).trans (by rw [Nat.mul_div_cancel' hd])
  have hc' : c ≠ 0 := by
    unfold c
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => hR (dvd_mul_of_dvd_left (hc p hp _ hr' h) _)
  refine ⟨fun z => bump p ((a+b*z)⁻¹*c),fun _ => (bump_mem ..).1,?_,bump_avg hb hc'⟩
  intro k
  have he : (↑(H.eval ↑(r+d*k : ℕ)) : ZMod p) = c := by
    unfold c
    change (Int.castRingHom (ZMod p)) _ = (Int.castRingHom (ZMod p)) _
    rw [← eval_natCast_map, ← eval_natCast_map,Nat.cast_add,Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_mul,add_zero]
  rw [liftWeight_eq hp,lift_eval hp hd hr',he]

private lemma prime_quot_inj {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {n m : ℕ} (hd : (n : ZMod d) = m)
    (hq : n / (d * ∏ p ∈ S, p) = m / (d * ∏ p ∈ S, p))
    (he : ∀ p ∈ S, (↑(n / d) : ZMod p) = ↑(m / d)) : n = m := by
  have hp : n/d ≡ m/d [MOD ∏ p ∈ S, p] := by
    rw [← Int.natCast_modEq_iff,Int.modEq_iff_dvd,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    refine prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (hS p hp)) ?_
    intro p hp
    have hu := (ZMod.natCast_eq_natCast_iff _ _ _).mp (he p hp)
    simpa using Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hu))
  rw [← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at hq
  have hq' : n/d = m/d := (Nat.mod_add_div _ _).symm.trans (by
    rw [show n/d % _ = m/d % _ from hp,hq,Nat.mod_add_div])
  rw [ZMod.natCast_eq_natCast_iff'] at hd
  exact (Nat.mod_add_div n d).symm.trans (by rw [hd,hq',Nat.mod_add_div])

private lemma sum_image_bound {α β : Type} [Fintype α] [Fintype β]
    {g : α → ℝ} {w : β → ℝ} {e : α → β} (he : Function.Injective e)
    (hw : ∀ x, 0 ≤ w x) (h : ∀ a, g a = w (e a)) : ∑ a, g a ≤ ∑ x, w x := by
  classical
  calc
    _ = ∑ x ∈ univ.image e, w x := by rw [sum_image he.injOn]; exact sum_congr rfl fun a _ => h a
    _ ≤ _ := sum_le_univ_sum_of_nonneg hw

private abbrev Res (f : ℤ[X]) (d : ℕ) :=
  {x : ZMod d // (f.map (Int.castRingHom (ZMod d))).eval x = 0}

private lemma lift_count (hf : f.natDegree ≠ 0) (hc : Confined f H R)
    (hd : 0 < d) (S : Finset ℕ)
    (hs : ∀ p ∈ S, SimpleAt (R * (f.resultant f.derivative).natAbs) d p) :
    ∑ n ∈ hits f (fun _ => N) N d,
      ∏ p ∈ S, liftWeight p (f.eval (n:ℤ)) (H.eval (n:ℤ)) ≤
    (↑(N / (d * ∏ p ∈ S, p)) + 1 : ℝ) * (rho f d : ℝ) *
      (∏ p ∈ S, (p : ℝ) * (3/4)) := by
  classical
  let : NeZero d := ⟨hd.ne'⟩
  let P := ∏ p ∈ S, p
  let T := hits f (fun _ => N) N d
  let B := Fin (N / (d*P) + 1) × Res f d × (∀ p : S, ZMod p.val)
  have hr (x : Res f d) : (d:ℤ) ∣ f.eval (x.val.val:ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (Int.castRingHom (ZMod d)) _ = 0
    rw [← eval_natCast_map,ZMod.natCast_zmod_val]
    exact x.property
  let inst (p : S) : NeZero p.val := ⟨(hs p p.property).1.ne_zero⟩
  choose w hw₀ hw hw₁ using (fun (x : Res f d) (p : S) =>
    lift_avg hf hc (hs p p.property) (hr x))
  let weight (b : B) := ∏ p : S, w b.2.1 p (b.2.2 p)
  have hweight (b : B) : 0 ≤ weight b := prod_nonneg fun _ _ => hw₀ _ _ _
  let enc (n : T) : B :=
    have hn := mem_filter.mp n.property
    (⟨n.1/(d*P), Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Iic.mp hn.1))⟩,
      ⟨n.1, ((mem_divisors_polyVal f n.1 d).mp hn.2.1).2⟩, fun p => (↑(n.1/d) : ZMod p.val))
  have hen : Function.Injective enc := by
    intro n m h
    refine Subtype.ext (prime_quot_inj (d := d) (S := S) (fun p hp => (hs p hp).1)
      (congrArg Subtype.val (congrArg (fun b : B => b.2.1) h))
      (congrArg Fin.val (congrArg (fun b : B => b.1) h)) ?_)
    exact fun p hp => congrArg (fun b : B => b.2.2 ⟨p,hp⟩) h
  have hprod (x : Res f d) : (∑ y : (∀ p : S, ZMod p.val), ∏ p : S, w x p (y p)) =
      ∏ p ∈ S, (p : ℝ) * (3/4) := by
    rw [← Fintype.prod_sum]
    exact (prod_congr rfl fun p _ => hw₁ x p).trans (prod_coe_sort S (fun p => (p : ℝ) * (3/4)))
  have hrho : Fintype.card (Res f d) = rho f d := by
    rw [rho,if_neg hd.ne',Nat.card_eq_fintype_card]
  rw [← sum_coe_sort T]
  refine (sum_image_bound hen hweight ?_).trans_eq ?_
  · intro n
    rw [← prod_coe_sort S]
    apply prod_congr rfl
    intro p _
    have h := hw (enc n).2.1 p (n.val/d)
    have he : (enc n).2.1.val.val+d*(n.val/d)=n.val := by
      change (n.val:ZMod d).val+d*(n.val/d)=n.val
      rw [ZMod.val_natCast,Nat.mod_add_div]
    rwa [he] at h
  · unfold B weight
    simp only [Fintype.sum_prod_type,hprod,sum_const,card_univ,hrho,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_one,P]
    ring

/-- Summing the local weights over a progression of roots. -/
theorem lift_bound (hf : f.natDegree ≠ 0) (hc : Confined f H R)
    (hd : 0 < d) (S : Finset ℕ)
    (hs : ∀ p ∈ S, SimpleAt (R * (f.resultant f.derivative).natAbs) d p)
    (hN : d * (∏ p ∈ S, p) ≤ N) :
    ∑ n ∈ hits f (fun _ => N) N d,
      ∏ p ∈ S, liftWeight p (f.eval (n:ℤ)) (H.eval (n:ℤ)) ≤
    2 * N * (rho f d / (d : ℝ)) * (3/4) ^ #S := by
  refine (lift_count hf hc hd S hs).trans ?_
  let P := ∏ p ∈ S, p
  have hP : 0 < P := prod_pos fun p hp => (hs p hp).1.pos
  have h₁ : (1 : ℝ) ≤ N / (↑(d*P) : ℝ) := (one_le_div (by positivity)).mpr
    (Nat.cast_le.mpr hN)
  have h₂ := add_le_add (Nat.cast_div_le (n := d * P) (m := N)) h₁
  rw [prod_mul_distrib,prod_const,← Nat.cast_prod]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))
    (by positivity)).trans_eq ?_
  change (_ + _) * (rho f d : ℝ) * ((P : ℝ) * _) = _
  rw [Nat.cast_mul]
  field_simp
  ring

end Erdos975
