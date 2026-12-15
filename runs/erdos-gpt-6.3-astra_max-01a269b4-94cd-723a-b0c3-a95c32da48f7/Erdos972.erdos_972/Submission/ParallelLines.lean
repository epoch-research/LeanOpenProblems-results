import Submission.LineMean
import Submission.PrimeBand

/-!
# Parallel lines in a Beatty strip

An approximant `a/q` gives a pencil of lines `a*p - q*m = r`. No uniform
lower bound on the denominator is assumed. Short denominators are handled
by retaining the dependence on `|a-α*q|` in the length of each line.
-/

noncomputable section
set_option exponentiation.threshold 2000
namespace Erdos972
open Finset Sieve Spectral

variable {B T a q R Q j : ℕ} {α : ℝ}

/-- Prime pairs with distinct coordinates. -/
def hits (B T : ℕ) (α : ℝ) :=
  (band B T).filter fun p : ℕ => Nat.Prime ⌊α*p⌋₊ ∧ p ≠ ⌊α*p⌋₊

namespace Lines

private lemma coprime_det {p m : ℕ} (hp : p.Prime) (hm : m.Prime)
    (hc : a.Coprime q) (ha : 0 < a) (hq : 0 < q) (ham : a < m) (hqp : q < p) :
    (a*q).Coprime (det a m q p) := by
  refine Nat.coprime_of_dvd fun r hr hd ht => ?_
  rw [dvd_det] at ht
  rcases hr.dvd_mul.mp hd with h|h
  · have h₁ := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h) (p:ℤ)
    have h₂ : r ∣ q*m := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_mul]
      simpa using dvd_sub h₁ ht
    have h₃ : ¬r ∣ q := fun hq => hr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h hq)
    have he := (Nat.prime_dvd_prime_iff_eq hr hm).mp ((hr.dvd_mul.mp h₂).resolve_left h₃)
    exact ((Nat.le_of_dvd ha h).trans_lt ham).ne he
  · have h₁ := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h) (m:ℤ)
    have h₂ : r ∣ a*p := by
      rw [← Int.natCast_dvd_natCast,Nat.cast_mul]
      simpa using dvd_add ht h₁
    have h₃ : ¬r ∣ a := fun ha => hr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd ha h)
    have he := (Nat.prime_dvd_prime_iff_eq hr hp).mp ((hr.dvd_mul.mp h₂).resolve_left h₃)
    exact ((Nat.le_of_dvd hq h).trans_lt hqp).ne he

private lemma line_sol {p p₀ m m₀ : ℕ} (hc : a.Coprime q) (hq : 0 < q) (hl : p₀ ≤ p)
    (h : (a:ℤ)*p - q*(m:ℤ) = (a:ℤ)*p₀ - q*(m₀:ℤ)) :
    ∃ t : ℕ, p = q*t+p₀ ∧ m = a*t+m₀ := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hd : (q:ℤ) ∣ (a:ℤ)*u := by
    refine ⟨(m:ℤ)-m₀,?_⟩
    push_cast at h
    linarith only [h]
  have hu := hc.symm.dvd_of_dvd_mul_left (n := u) (by exact_mod_cast hd)
  obtain ⟨t,rfl⟩ := hu
  refine ⟨t,add_comm ..,?_⟩
  push_cast at h
  apply Nat.eq_of_mul_eq_mul_left hq
  exact_mod_cast (show (q:ℤ)*m = (q:ℤ)*((a:ℤ)*t+m₀) by linarith only [h])

def idx (a q : ℕ) (α : ℝ) (p : ℕ) : ℤ := (a:ℤ)*p - q*(⌊α*p⌋₊:ℤ)

def blocks (a q B T : ℕ) (α : ℝ) := q + ⌈|α*q-a| *(B:ℝ)*T⌉₊

def len (B T R : ℕ) := 3*B*T/R+1

private lemma length (hα : 0 ≤ α) (hq : 0 < q) {p t : ℕ} (hu : q*t+p ≤ B*T)
    (hm : ⌊α*(↑(q*t+p:ℕ))⌋₊ = a*t+⌊α*p⌋₊) : t < len B T (blocks a q B T α) := by
  have ht : (q:ℝ)*t ≤ B*(T:ℝ) := by exact_mod_cast (Nat.le_add_right _ p).trans hu
  have ht' : (t:ℝ) ≤ B*(T:ℝ) := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (by exact_mod_cast hq)) ht
  have hn := Nat.floor_le (show 0 ≤ α*(↑(q*t+p:ℕ)) by positivity)
  have hn' := Nat.lt_floor_add_one (α*(↑(q*t+p:ℕ)))
  have hp := Nat.floor_le (show 0 ≤ α*p by positivity)
  have hp' := Nat.lt_floor_add_one (α*p)
  rw [hm] at hn hn'
  push_cast at hn hn'
  have h₀ : |α*q-a| *(t:ℝ) ≤ 1 := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t), ← abs_mul]
    rw [abs_le]; constructor <;> linarith only [hn,hn',hp,hp']
  have h₁ := Nat.ceil_lt_add_one (show 0 ≤ |α*q-a| *(B:ℝ)*T by positivity)
  have h₂ : (t:ℝ)*blocks a q B T α ≤ 3*B*(T:ℝ) := by
    unfold blocks
    rw [Nat.cast_add]
    linarith only [ht,ht',mul_le_mul_of_nonneg_left h₁.le (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_right h₀ (show 0 ≤ (B:ℝ)*T by positivity)]
  exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (show 0 < blocks a q B T α by
    unfold blocks; omega)).mpr (by exact_mod_cast h₂))

private lemma single (hc : a.Coprime q) (hq : 0 < q) (hα : 1 < α) (hz : cutoff j < T) (r : ℤ) :
    (↑(#((hits B T α).filter (idx a q α · = r))):ℝ) ≤
      2 * len B T (blocks a q B T α) * sift (big (cutoff j)) (loss (a*q*r.natAbs)) +
      (cutoff j:ℝ)^234 := by
  let u := (hits B T α).filter (idx a q α · = r)
  obtain hu | hu := u.eq_empty_or_nonempty
  · change (#u:ℝ) ≤ _
    rw [hu,card_empty,Nat.cast_zero]
    exact add_nonneg (mul_nonneg (by positivity) (loss_nn _ _)) (by positivity)
  let p₀ := u.min' hu
  let m₀ := ⌊α*p₀⌋₊
  have h₀ : p₀ ∈ u := min'_mem ..
  have he := (mem_filter.mp h₀).2
  have hd : det a m₀ q p₀ = r.natAbs := congrArg Int.natAbs he
  let N := len B T (blocks a q B T α)
  let v := (range N).filter (fun t => q*t+p₀ ∈ u ∧ ⌊α*(↑(q*t+p₀:ℕ))⌋₊ = a*t+m₀)
  have hi : u ⊆ v.image (fun t => q*t+p₀) := by
    intro p hp
    have hp₁ := (mem_filter.mp hp).2.trans he.symm
    obtain ⟨t,hp',hm⟩ := line_sol (m₀ := m₀) (m := ⌊α*p⌋₊) hc hq (min'_le _ p hp) hp₁
    change p = q*t+p₀ at hp'
    subst p
    have hu := (mem_band.mp (mem_filter.mp (mem_filter.mp hp).1).1).1.2
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr
      (length (by linarith : 0 ≤ α) hq hu hm),hp,hm⟩,rfl⟩
  refine le_trans (b := (#v:ℝ)) (by exact_mod_cast (card_le_card hi).trans card_image_le) ?_
  rw [← hd]
  apply line_bound hc m₀ p₀ N j (filter_subset _ _)
  intro t ht
  obtain ⟨hp,hm⟩ := (mem_filter.mp ht).2
  obtain ⟨hp,hq⟩ := mem_filter.mp (mem_filter.mp hp).1
  obtain ⟨⟨h₁,_⟩,h₂⟩ := mem_band.mp hp
  exact ⟨hm ▸ hq.1,hm ▸ (hz.trans_le h₁).trans_le (beatty_ge_self hα _),h₂,hz.trans_le h₁⟩

private lemma idx_bound {p : ℕ} (hα : 1 < α) (hp : p ∈ hits B T α) :
    (idx a q α p).natAbs ≤ blocks a q B T α := by
  have h₁ : (p:ℝ) ≤ B*(T:ℝ) := by exact_mod_cast (mem_band.mp (mem_filter.mp hp).1).1.2
  have h₂ := Nat.le_ceil (|α*q-a| * (B:ℝ)*T)
  have h₃ := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ α) (Nat.cast_nonneg (α := ℝ) p))
  have h₄ := Nat.lt_floor_add_one (α*p)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [idx,Nat.cast_natAbs,Int.cast_abs,blocks,Nat.cast_add]
  push_cast
  have h₅ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg (α*q-a))
  have h₆ := Nat.cast_nonneg (α := ℝ) q
  have h₇ := Nat.cast_nonneg (α := ℝ) p
  refine abs_le.mpr ⟨?_,?_⟩ <;>
    linarith only [h₂,h₅,h₆,mul_le_mul_of_nonneg_left h₃ h₆,mul_le_mul_of_nonneg_left h₄.le h₆,
      mul_le_mul_of_nonneg_right (le_abs_self (α*q-a)) h₇,
      mul_le_mul_of_nonneg_right (neg_le_abs (α*q-a)) h₇]

private def tag (r : ℤ) := (r.natAbs,decide (r < 0))

private lemma tag_idx {r : ℤ} {k : ℕ} {b : Bool} (h : tag r = (k,b)) :
    r = if b then -(k:ℤ) else k := by
  unfold tag at h
  simp only [Prod.mk.injEq] at h
  rw [← h.1, ← h.2, Int.natCast_natAbs]
  by_cases hr : r < 0
  · simp [hr,abs_of_neg hr]
  simp [hr,abs_of_nonneg (le_of_not_gt hr)]

private lemma all_lines (hc : a.Coprime q) (ha : 0 < a) (hq : 0 < q) (hα : 1 < α)
    (haT : a < T) (hqT : q < T) (hz : cutoff j < T)
    (he : R = blocks a q B T α) :
    (#(hits B T α):ℝ) ≤
      4*len B T R * (∑ k ∈ Icc 1 R with (a*q).Coprime k,
        sift (big (cutoff j)) (loss (a*q*k))) + 2*R*(cutoff j:ℝ)^234 := by
  let u := (Icc 1 R).filter ((a*q).Coprime ·)
  have h : Set.MapsTo (fun p => tag (idx a q α p)) (hits B T α) ↑(u ×ˢ (univ : Finset Bool)) := by
    intro p hp
    have hp' := mem_band.mp (mem_filter.mp hp).1
    obtain ⟨hm,hpm⟩ := (mem_filter.mp hp).2
    have hqp := hqT.trans_le hp'.1.1
    have ham := (haT.trans_le hp'.1.1).trans_le (beatty_ge_self hα p)
    have hd := coprime_det hp'.2 hm hc ha hq ham hqp
    have hn : idx a q α p ≠ 0 := by
      intro he
      have he' : a*p = q*⌊α*p⌋₊ := by exact_mod_cast sub_eq_zero.mp he
      have hp₁ := hp'.2.dvd_mul.mp (he' ▸ (dvd_mul_left p a) : p ∣ q*⌊α*p⌋₊)
      exact hpm ((Nat.prime_dvd_prime_iff_eq hp'.2 hm).mp (hp₁.resolve_left
        (fun h => hqp.not_ge (Nat.le_of_dvd hq h))))
    have h₀ : (idx a q α p).natAbs ≤ R := he ▸ idx_bound hα hp
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Int.natAbs_pos.mpr hn,h₀⟩,hd⟩,mem_univ _⟩
  rw [card_eq_sum_card_fiberwise h, Nat.cast_sum]
  let g (k : ℕ) := 2 * len B T R * sift (big (cutoff j)) (loss (a*q*k)) + (cutoff j:ℝ)^234
  refine le_trans (b := ∑ z ∈ u ×ˢ (univ : Finset Bool), g z.1) (sum_le_sum ?_) ?_
  · rintro ⟨k,b⟩ _
    let r : ℤ := if b then -(k:ℤ) else k
    have hr : r.natAbs = k := by dsimp [r]; split <;> simp
    have hu : (hits B T α).filter (fun p => tag (idx a q α p) = (k,b)) ⊆
        (hits B T α).filter (idx a q α · = r) := by
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp,tag_idx he⟩
    have hl := single (B := B) hc hq hα hz r
    rw [← he,hr] at hl
    exact (Nat.cast_le.mpr (card_le_card hu)).trans hl
  · rw [sum_product]
    simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,← mul_sum]
    have hu : (#u:ℝ) ≤ R := by
      exact_mod_cast (card_filter_le _ _).trans (show #(Icc 1 R) ≤ R by simp [Nat.card_Icc])
    change (2:ℝ) * (∑ k ∈ u, g k) ≤ 4*len B T R * (∑ k ∈ u,
      sift (big (cutoff j)) (loss (a*q*k))) + _
    unfold g
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (cutoff j:ℝ)^234 by positivity)]

private lemma frame (hα : 1 < α) (hB : α ≤ B) (hq : 0 < Q) :
    ∃ a q : ℕ, a.Coprime q ∧ 0 < a ∧ a ≤ (B+1)*q ∧ 0 < q ∧ q ≤ Q ∧
      |α*q-a| * (Q:ℝ) ≤ 1 := by
  obtain ⟨r,hr,hu⟩ := Real.exists_rat_abs_sub_le_and_den_le α hq
  have hq' : 0 < (Q:ℝ) := by positivity
  have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
  have hd' : (1:ℝ) ≤ r.den := by exact_mod_cast r.pos
  rw [Rat.cast_def] at hr
  have h₁ : |α*r.den-r.num| * (Q:ℝ) ≤ 1 := by
    have h₂ := (le_div_iff₀ (by positivity)).mp hr
    have h₃ := mul_le_mul_of_nonneg_left (show (Q:ℝ) ≤ Q+1 by linarith)
      (abs_nonneg (α*r.den-r.num))
    rw [mul_comm ((Q:ℝ)+1), ← mul_assoc, ← abs_of_pos hd, ← abs_mul, abs_of_pos hd,
      sub_mul, div_mul_cancel₀ _ hd.ne'] at h₂
    exact h₃.trans h₂
  have h₂ : |α*r.den-r.num| ≤ 1 := le_trans
    (le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast hq)) h₁
  have ha₀ : (0:ℝ) < r.num := by nlinarith only [hd',hα,(abs_le.mp h₂).2]
  have ha : (0:ℤ) < r.num := by exact_mod_cast ha₀
  have h₃ : (↑r.num.toNat:ℝ) = r.num := by exact_mod_cast Int.toNat_of_nonneg ha.le
  have hc := r.isCoprime_num_den
  rw [← Int.toNat_of_nonneg ha.le] at hc
  refine ⟨r.num.toNat,r.den,hc.natCoprime,by omega,?_,r.pos,hu,by rwa [h₃]⟩
  have h₄ : (↑r.num.toNat:ℝ) ≤ ((B:ℝ)+1)*r.den := by
    linarith only [h₃,hd',(abs_le.mp h₂).1,mul_le_mul_of_nonneg_right hB hd.le]
  exact_mod_cast h₄

private lemma blocks_bound (hQ : Q*Q ≤ T) (hq : q ≤ Q) (h : |α*q-a| * (Q:ℝ) ≤ 1) (B : ℕ) :
    blocks a q B T α * Q ≤ (B+2)*T := by
  have h₁ : (q:ℝ)*Q ≤ T := by exact_mod_cast (Nat.mul_le_mul_right _ hq).trans hQ
  have h₂ : (Q:ℝ) ≤ T := by
    exact_mod_cast (show Q ≤ T by nlinarith)
  have h₃ := Nat.ceil_lt_add_one (show 0 ≤ |α*q-a| * (B:ℝ)*T by positivity)
  unfold blocks
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃.le (Nat.cast_nonneg Q),
    mul_le_mul_of_nonneg_right h (show 0 ≤ (B:ℝ)*T by positivity)]

private def raw (B : ℕ) : ℝ :=
  64*(2+4^256*(B+1))*(4*B+2) + 2*(B+2)

private lemma at_cutoff (hα : 1 < α) (hB : α ≤ B)
    (hQ : Q*Q ≤ T) (hBQ : B+1 < Q) (hz : (cutoff j)^247 ≤ Q) :
    (#(hits B T α):ℝ)*(Real.log (cutoff j))^2 ≤ raw B * T := by
  have hq₀ : 0 < Q := by omega
  have hQT : Q < T := lt_of_lt_of_le (by nlinarith) hQ
  obtain ⟨a,q,hc,ha,haq,hq,hqQ,h⟩ := frame hα hB hq₀
  have haT : a < T := lt_of_le_of_lt haq (lt_of_lt_of_le
    (Nat.mul_lt_mul_of_lt_of_le hBQ hqQ hq₀) hQ)
  have hzT : cutoff j < T := ((Nat.le_self_pow (by decide : 247 ≠ 0) _).trans hz).trans_lt hQT
  let R := blocks a q B T α
  have hqR : q ≤ R := Nat.le_add_right ..
  have hR : 1 ≤ R := hq.trans_le hqR
  have hDR : a*q ≤ (B+1)*R^2 := by
    rw [sq,← Nat.mul_assoc]
    exact Nat.mul_le_mul (haq.trans (Nat.mul_le_mul_left _ hqR)) hqR
  have hm := line_mean (Nat.mul_pos ha hq) hR hDR (show 1 ≤ cutoff j by have := cutoff_ge j; omega)
  rw [Nat.cast_add,Nat.cast_one] at hm
  have hn := all_lines hc ha hq hα haT (hqQ.trans_lt hQT) hzT (B := B) (R := R) rfl
  have hr : R*Q ≤ (B+2)*T := blocks_bound hQ hqQ h B
  have hL : len B T R * R ≤ (4*B+2)*T := by
    have hr' := (Nat.le_mul_of_pos_right R hq₀).trans hr
    unfold len
    rw [Nat.add_mul]
    linarith only [hr',Nat.div_mul_le_self (3*B*T) R]
  have hL' : (len B T R:ℝ)*R ≤ (4*B+2)*T := by exact_mod_cast hL
  have hr' : (R:ℝ)*Q ≤ (B+2)*T := by exact_mod_cast hr
  have h₀ : 1 ≤ (cutoff j:ℝ) := by exact_mod_cast (show 1 ≤ cutoff j by have := cutoff_ge j; omega)
  have hz' : (cutoff j:ℝ)^234 * (Real.log (cutoff j))^2 ≤ Q := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg h₀)
      (Real.log_le_self (by linarith)) 2) (by positivity)).trans ?_
    rw [← pow_add]
    exact (pow_le_pow_right₀ h₀ (by decide : 234+2 ≤ 247)).trans (by exact_mod_cast hz)
  refine (mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans ?_
  unfold raw
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (len B T R)),
    mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg (α := ℝ) R),hr',
    mul_le_mul_of_nonneg_left hL' (show 0 ≤ 2+4^256*((B:ℝ)+1) by positivity)]

end Lines

def pairConstant (B : ℕ) := 990^2 * Lines.raw B

lemma pairConstant_pos (B : ℕ) : 0 < pairConstant B := by unfold pairConstant Lines.raw; positivity

/-- A uniform upper bound of the expected order for *all* real slopes in `(1,B]`,
with equal-coordinate prime pairs excluded. There are no exceptional arcs. -/
theorem uniform_pairs (hα : 1 < α) (hB : α ≤ B) (hT : (2^247+B+2)^2 ≤ T) :
    (#(hits B T α):ℝ) * (Real.log T)^2 ≤ pairConstant B * T := by
  have hQ : 2^247+B+2 ≤ T.sqrt := Nat.le_sqrt'.mpr hT
  obtain ⟨j,hz,hz'⟩ := cutoff_bracket T.sqrt (by omega)
  have hu := Lines.at_cutoff hα hB (Nat.sqrt_le T) (by omega) hz
  have hz₀ := cutoff_ge j
  have hT₁ : T ≤ (cutoff j)^990 := by
    refine (Nat.lt_succ_sqrt' T).le.trans ((Nat.pow_le_pow_left
      (Nat.succ_le_of_lt hz') 2).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have h₀ : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by have := Nat.sqrt_le_self T; omega)
  have h₁ := Real.log_le_log (by linarith : 0 < (T:ℝ))
    (show (T:ℝ) ≤ (cutoff j:ℝ)^990 by exact_mod_cast hT₁)
  rw [Real.log_pow, Nat.cast_ofNat] at h₁
  unfold pairConstant
  linarith only [hu,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg h₀) h₁ 2)
    (Nat.cast_nonneg (α := ℝ) #(hits B T α))]

end Erdos972
