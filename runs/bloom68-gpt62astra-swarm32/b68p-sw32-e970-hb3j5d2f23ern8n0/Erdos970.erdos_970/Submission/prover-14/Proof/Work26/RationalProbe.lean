import FormalConjecturesUtil

/-! # Arithmetic of the one-center prime probe

For a reduced rational center `u/v` in translated interval coordinates we use the probe
`v*n - u = b*t` with `b = ±1` or `±2` and `t` prime. This file identifies each squarefree
row of `n` with a single reduced arithmetic progression in `t`, even if `v` shares primes
with the row's modulus. It also computes the local totient ratios and treats the factor `2`.
-/
namespace Erdos970.RationalProbe
open Finset

/-- Product of the distinct primes in a sub-sieve. -/
def modulus (T : Finset ℕ) := ∏ p ∈ T, p

lemma modulus_pos {T : Finset ℕ} (hp : ∀ p ∈ T, p.Prime) : 0 < modulus T :=
  prod_pos fun p h => (hp p h).pos

lemma coprime_modulus {T : Finset ℕ} {p : ℕ} (hp : p.Prime) (hT : ∀ q ∈ T, q.Prime) (hn : p ∉ T) :
    p.Coprime (modulus T) := by
  induction T using Finset.induction_on with
  | empty => simp [modulus]
  | @insert q T hq ih =>
    rw [modulus,prod_insert hq]
    exact ((Nat.coprime_primes hp (hT q (mem_insert_self ..))).mpr (by rintro rfl; exact hn (mem_insert_self ..))).mul_right
      (ih (fun _ h ↦ hT _ (mem_insert_of_mem h)) (fun h ↦ hn (mem_insert_of_mem h)))

/-- `φ(vp)/φ(v)` at a single prime. -/
def localPhi (v p : ℕ) : ℕ := if p ∣ v then p else p - 1

lemma totient_modulus (v : ℕ) (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime) :
    (v * modulus T).totient = v.totient * ∏ p ∈ T, localPhi v p := by
  induction T using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p T hn ih =>
    have hpr := hp p (mem_insert_self ..)
    have hT q (hq : q ∈ T) := hp q (mem_insert_of_mem hq)
    have hc := coprime_modulus hpr hT hn
    have hh : p ∣ v * modulus T ↔ p ∣ v := by
      rw [hpr.dvd_mul, or_iff_left (hpr.coprime_iff_not_dvd.mp hc)]
    have H : modulus (insert p T) = p * modulus T := prod_insert hn
    rw [H,mul_left_comm v p _,prod_insert hn]
    by_cases hv : p ∣ v
    · rw [Nat.totient_mul_of_prime_of_dvd hpr (hh.mpr hv), ih hT,localPhi,if_pos hv]; ring
    · rw [Nat.totient_mul_of_prime_of_not_dvd hpr (fun h ↦ hv (hh.mp h)), ih hT,localPhi,if_neg hv]; ring

/-- Local relative probability, among primes in a reduced class mod `v`, of landing in an off row. -/
noncomputable def g (v p : ℕ) : ℝ := if p ∣ v then (p:ℝ)⁻¹ else ((p:ℝ)-1)⁻¹

lemma g_eq (v p : ℕ) (hp : p.Prime) : g v p = ((localPhi v p : ℕ) : ℝ)⁻¹ := by
  unfold g localPhi
  split <;> simp [Nat.cast_sub hp.one_lt.le]

lemma totient_ratio (v : ℕ) (hv : 0 < v) (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime) :
    (v.totient : ℝ) / (v*modulus T).totient = ∏ p ∈ T, g v p := by
  rw [totient_modulus v T hp, Nat.cast_mul,Nat.cast_prod,div_eq_mul_inv,mul_inv,←mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast (Nat.totient_pos.mpr hv).ne'),one_mul,←prod_inv_distrib]
  exact prod_congr rfl fun p h => (g_eq v p (hp _ h)).symm

/-- This equality of moduli is the point at which keeping `v*d` (rather than `lcm v d`)
matters. The multiplier `b` is allowed to be negative. -/
lemma row_iff {b u t a : ℤ} {v d : ℕ} (_hv : 0 < v) :
    b*t ≡ (v:ℤ)*a-u [ZMOD (v:ℤ)*d] ↔
    ∃ n : ℤ, (v:ℤ)*n-u=b*t ∧ n ≡ a [ZMOD (d:ℤ)] := by
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨a-(d:ℤ)*k, ?_, Int.modEq_iff_dvd.mpr ⟨k,by ring⟩⟩
    linarith only [hk, show (v:ℤ)*(a-d*k) = v*a - (v*d)*k by ring]
  · rintro ⟨n,hn,hm⟩
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hm
    refine ⟨k,?_⟩
    calc _ = (v:ℤ)*(a-n) := by rw [←hn]; ring
         _ = _ := by rw [hk]; ring

lemma row_Icc_iff {b u t a lo hi : ℤ} {v d : ℕ} (hv : 0 < v) :
    ((v:ℤ)*lo-u ≤ b*t ∧ b*t ≤ (v:ℤ)*hi-u) ∧ b*t ≡ (v:ℤ)*a-u [ZMOD (v:ℤ)*d] ↔
    ∃ n ∈ Finset.Icc lo hi, (v:ℤ)*n-u=b*t ∧ n ≡ a [ZMOD (d:ℤ)] := by
  have hv' : (0:ℤ) < v := by exact_mod_cast hv
  rw [row_iff hv]
  constructor
  · rintro ⟨⟨hl,hh⟩,n,h,hm⟩; rw [←h] at hh hl
    exact ⟨n,mem_Icc.mpr ⟨le_of_mul_le_mul_left (by linarith : (v:ℤ)*lo ≤ v*n) hv',
      le_of_mul_le_mul_left (by linarith : (v:ℤ)*n ≤ v*hi) hv'⟩,h,hm⟩
  · rintro ⟨n,hn,h,hm⟩
    obtain ⟨hl,hh⟩ := mem_Icc.mp hn
    refine ⟨⟨?_,?_⟩,n,h,hm⟩ <;> rw [←h] <;> gcongr

lemma coprime_linear_modulus {T : Finset ℕ} {a u : ℤ} {v : ℕ}
    (hu : IsCoprime u (v:ℤ)) (hp : ∀ p ∈ T, p.Prime)
    (hoff : ∀ p ∈ T, ¬ (p:ℤ) ∣ (v:ℤ)*a-u) :
    IsCoprime ((v:ℤ)*a-u) ((v:ℤ)*(modulus T:ℕ)) := by
  have hc : IsCoprime ((v:ℤ)*a-u) (v:ℤ) := by
    obtain ⟨g,h,he⟩ := hu
    refine ⟨-g,h+g*a,?_⟩; linear_combination he
  apply hc.mul_right
  induction T using Finset.induction_on with
  | empty =>
    simp only [modulus,prod_empty,Nat.cast_one]
    exact ⟨0,1,by ring⟩
  | @insert p T hpn ih =>
    have H : modulus (insert p T) = p * modulus T := prod_insert hpn
    rw [H,Nat.cast_mul]; apply IsCoprime.mul_right _ (ih (fun _ h => hp _ (mem_insert_of_mem h)) (fun _ h => hoff _ (mem_insert_of_mem h)))
    apply IsCoprime.symm
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact (hp p (mem_insert_self ..)).coprime_iff_not_dvd.mpr (fun h ↦ hoff p (mem_insert_self ..) (Int.natCast_dvd.mpr h))

/-- Lifting the prime parameter has one reduced class. -/
lemma exists_unit_label {b h D : ℤ} (hb : IsCoprime b D) (hh : IsCoprime h D) :
    ∃ c : ℤ, IsCoprime c D ∧ ∀ t : ℤ, (t ≡ c [ZMOD D] ↔ b*t ≡ h [ZMOD D]) := by
  obtain ⟨g,j,he⟩ := hb
  have hg : IsCoprime g D := ⟨b,j,by simpa [mul_comm b g] using he⟩
  have hgb : g*b ≡ 1 [ZMOD D] := Int.modEq_iff_dvd.mpr ⟨j, by linarith only [he,mul_comm j D]⟩
  refine ⟨g*h,hg.mul_left hh,fun t => ⟨?_,?_⟩⟩
  · intro ht
    calc b*t ≡ b*(g*h) [ZMOD D] := ht.mul_left b
         _ ≡ h [ZMOD D] := by simpa only [mul_left_comm b g,mul_assoc,one_mul] using hgb.mul_right h
  · intro ht
    calc t ≡ (g*b)*t [ZMOD D] := by simpa using (hgb.mul_right t).symm
         _ ≡ g*h [ZMOD D] := by simpa [mul_assoc] using ht.mul_left g

/-- A single reduced AP for exactly the selected hit-pattern `T`, restricted to the
prime-probe cofactors in an arbitrary interval. -/
theorem exists_probe_class (u b a lo hi : ℤ) (v : ℕ) (T : Finset ℕ)
    (hv : 0 < v) (hu : IsCoprime u (v:ℤ)) (hb : IsCoprime b ((v:ℤ)*(modulus T:ℕ)))
    (hp : ∀ p ∈ T, p.Prime) (hoff : ∀ p ∈ T, ¬ (p:ℤ) ∣ (v:ℤ)*a-u) :
    ∃ c : ℤ, IsCoprime c ((v:ℤ)*(modulus T:ℕ)) ∧ ∀ t : ℤ,
      (((v:ℤ)*lo-u ≤ b*t ∧ b*t ≤ (v:ℤ)*hi-u) ∧ t ≡ c [ZMOD (v:ℤ)*(modulus T:ℕ)]) ↔
      ∃ n ∈ Finset.Icc lo hi, (v:ℤ)*n-u=b*t ∧ n ≡ a [ZMOD (modulus T:ℕ)] := by
  obtain ⟨c,hc,hc'⟩ := exists_unit_label hb (coprime_linear_modulus hu hp hoff)
  exact ⟨c,hc,fun t ↦ by rw [hc' t,row_Icc_iff hv]⟩

lemma modEq_modulus {T : Finset ℕ} (hp : ∀ p ∈ T, p.Prime) (n a : ℤ) :
    n ≡ a [ZMOD (modulus T:ℕ)] ↔ ∀ p ∈ T, n ≡ a [ZMOD (p:ℤ)] := by
  induction T using Finset.induction_on with
  | empty => simp [modulus,Int.ModEq]
  | @insert p S hn ih =>
    have hp' := hp p (mem_insert_self ..)
    have hs (q : ℕ) (hq : q ∈ S) := hp q (mem_insert_of_mem hq)
    have hco : (p:ℤ).natAbs.Coprime (modulus S:ℤ).natAbs := by simpa using coprime_modulus hp' hs hn
    have hM : modulus (insert p S) = p * modulus S := prod_insert hn
    rw [hM,Nat.cast_mul,←Int.modEq_and_modEq_iff_modEq_mul hco,ih hs]
    simp

/-- Candidates formed from a finite set `U` of admissible cofactors (usually primes). -/
noncomputable def sites (U : Finset ℕ) (J : Finset ℤ) (v : ℕ) (u b : ℤ) : Finset ℤ :=
  J.filter fun n => ∃ t ∈ U, (v:ℤ)*n-u=b*t

def onRow (a : ℤ) (T : Finset ℕ) (n : ℤ) : Prop := ∀ p ∈ T, n ≡ a [ZMOD (p:ℤ)]
instance (a : ℤ) (T : Finset ℕ) : DecidablePred (onRow a T) := fun _ => inferInstanceAs (Decidable (∀ p ∈ T, _))

theorem count_probe_class (U : Finset ℕ) (u b a lo hi : ℤ) (v : ℕ) (T : Finset ℕ)
    (hv : 0 < v) (hb' : b ≠ 0) (hu : IsCoprime u (v:ℤ)) (hb : IsCoprime b ((v:ℤ)*(modulus T:ℕ)))
    (hp : ∀ p ∈ T, p.Prime) (hoff : ∀ p ∈ T, ¬ (p:ℤ) ∣ (v:ℤ)*a-u) :
    ∃ c : ℤ, IsCoprime c ((v:ℤ)*(modulus T:ℕ)) ∧
      (((sites U (Icc lo hi) v u b).filter (onRow a T)).card =
          (U.filter fun (t : ℕ) => ((v:ℤ)*lo-u ≤ b*t ∧ b*t ≤ (v:ℤ)*hi-u) ∧
            (t:ℤ) ≡ c [ZMOD (v:ℤ)*(modulus T:ℕ)]).card) := by
  obtain ⟨c,hc,h⟩ := exists_probe_class u b a lo hi v T hv hu hb hp hoff
  refine ⟨c,hc,?_⟩
  classical
  symm
  let idx (t : ℕ) : ℤ := (u+b*(t:ℤ))/(v:ℤ)
  have hvz : (v:ℤ) ≠ 0 := by exact_mod_cast hv.ne'
  have id_eq (t : ℕ) {n : ℤ} (he : (v:ℤ)*n-u=b*t) : idx t = n := by
    unfold idx; rw [show u+b*t = (v:ℤ)*n by linarith, Int.mul_ediv_cancel_left n hvz]
  apply card_bij (fun t _ => idx t)
  · intro t ht
    obtain ⟨hU,hr⟩ := mem_filter.mp ht
    obtain ⟨n,hn,hpT,hm⟩ := (h t).mp hr
    rw [id_eq t hpT]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hn,t,hU,hpT⟩,(modEq_modulus hp n a).mp hm⟩
  · intro t ht s hs he
    obtain ⟨n,_,htn,_⟩ := (h t).mp (mem_filter.mp ht).2
    obtain ⟨n',_,hsn,_⟩ := (h s).mp (mem_filter.mp hs).2
    rw [id_eq t htn,id_eq s hsn] at he
    rw [he] at htn
    exact_mod_cast (mul_left_cancel₀ hb' (htn.symm.trans hsn))
  · intro n hn
    obtain ⟨hn,hm⟩ := mem_filter.mp hn
    obtain ⟨hn',t,htu,he⟩ := mem_filter.mp hn
    exact ⟨t,mem_filter.mpr ⟨htu,(h t).mpr ⟨n,hn',he,(modEq_modulus hp n a).mpr hm⟩⟩,id_eq t he⟩

/-- An aligned hit divides `b` or is exactly the cofactor prime. -/
lemma aligned_hit {p v t : ℕ} {u b a n : ℤ} (hp : p.Prime) (ht : t.Prime)
    (hal : (p:ℤ) ∣ (v:ℤ)*a-u) (hn : n ≡ a [ZMOD (p:ℤ)])
    (he : (v:ℤ)*n-u=b*t) : (p:ℤ) ∣ b ∨ p=t := by
  have h := (hn.mul_left (v:ℤ)).sub_right u
  have hd : (p:ℤ) ∣ b*t := he ▸ h.dvd_iff.mpr hal
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast,hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp ht] at hd
  exact hd.imp Int.natCast_dvd.mpr id

/-- If `v*a-u` is odd then the signed multiplier `±2` automatically avoids the 2-row. -/
lemma two_off {v : ℕ} {u b a n t : ℤ} (hb : 2 ∣ b) (hn : (v:ℤ)*n-u=b*t)
    (hoff : ¬ 2 ∣ (v:ℤ)*a-u) : ¬ n ≡ a [ZMOD 2] := by
  intro h
  apply hoff
  refine ((h.mul_left (v:ℤ)).sub_right u).dvd_iff.mp ?_
  rw [hn]; exact dvd_mul_of_dvd_left hb t

/-- Each cofactor gives at most one site in `J` because the probe is a nonconstant affine map. -/
lemma probe_fiber_le_one {v : ℕ} (hv : 0 < v) (u b : ℤ) (t : ℕ) (J : Finset ℤ) :
    (J.filter fun n => (v:ℤ)*n-u=b*t).card ≤ 1 := by
  apply card_le_one.mpr
  intro n hn m hm
  have h := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
  exact mul_left_cancel₀ (by exact_mod_cast hv.ne' : (v:ℤ) ≠ 0) (sub_left_inj.mp h)

/-- Total loss to the aligned rows: duplicate reports at different sites are impossible
for any one prime, regardless of the other rows. -/
theorem aligned_cost {v : ℕ} (hv : 0 < v) (u b a : ℤ) (U P : Finset ℕ) (J : Finset ℤ)
    (hp : ∀ p ∈ P, p.Prime ∧ (p:ℤ) ∣ (v:ℤ)*a-u ∧ ¬(p:ℤ) ∣ b) (hU : ∀ t ∈ U,t.Prime) :
    ((sites U J v u b).filter fun n => ∃ p ∈ P, n ≡ a [ZMOD (p:ℤ)]).card ≤ P.card := by
  let row (p : ℕ) := J.filter fun n => (v:ℤ)*n-u=b*p
  have hsub : ((sites U J v u b).filter fun n => ∃ p ∈ P, n ≡ a [ZMOD (p:ℤ)]) ⊆ P.biUnion row := by
    intro n hn
    obtain ⟨hS,p,hpm,h₁⟩ := mem_filter.mp hn
    obtain ⟨hJ,t,ht,h₂⟩ := mem_filter.mp hS
    obtain ⟨hp,ha,hnd⟩ := hp p hpm
    rcases aligned_hit hp (hU t ht) ha h₁ h₂ with h₃|rfl
    · exact (hnd h₃).elim
    · exact mem_biUnion.mpr ⟨p,hpm,mem_filter.mpr ⟨hJ,h₂⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  simpa using sum_le_sum (s := P) fun p _ => probe_fiber_le_one hv u b p J

end Erdos970.RationalProbe
