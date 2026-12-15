import Submission.CrootSample
import Submission.CrootSelect
import Submission.CrootPowers
import Submission.EnergyGraph
/-! A dense translate of a progression in a set of large energy. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators Pointwise

namespace Croot

private theorem almost_periods {b : ℕ} (hb : 100 ≤ b) (A : Finset GaussianInt) (ha : A.Nonempty)
    (hd : ((A+A).card:ℝ) ≤ E b * A.card) :
    ∃ T ⊆ A, (A.card:ℝ) ≤ E (↑(b^20:ℕ))*T.card ∧ (b^3) • (T-T) ⊆ (A+A)-(A+A) := by
  obtain ⟨G,hG,hg,hgood⟩ := many_good hb A ha hd
  obtain ⟨T,hT,hsize,q,hq⟩ := select hb A ha hd G hG hg
  have hp : 0 < b^3 := pow_pos (by omega) _
  have f1 (x) (hx : x ∈ A) : approx A x = 1 := by
    rw [← expect_const ha (1:ℝ)]
    exact expect_congr rfl fun a ha' ↦ if_pos (add_mem_add hx ha')
  have f2 (x) (hx : 0 < approx A x) : x ∈ (A+A)-A := by
    obtain ⟨a, ha', h⟩ := ex_avg_le ha (fun a ↦ if x+a ∈ A+A then (1:ℝ) else 0)
    have hh := lt_of_lt_of_le hx h
    split at hh
    · exact mem_sub.mpr ⟨x+a, ‹_›,a,ha',add_sub_cancel_right ..⟩
    · exact (lt_irrefl _ hh).elim
  refine ⟨T,hT,hsize,telescope hp A ha _ f1 f2 _ ?_⟩
  intro v hv
  obtain ⟨y,hy,w,hw,rfl⟩ := mem_sub.mp hv
  obtain ⟨B,hB,eB⟩ := hgood _ (hq w hw)
  obtain ⟨C,hC,eC⟩ := hgood _ (hq y hy)
  refine ⟨B ∪ C.image (fun x ↦ x - (y-w)),?_,?_⟩
  · have hle := (card_union_le B (C.image (fun x ↦ x - (y-w)))).trans
      (Nat.add_le_add_left card_image_le _)
    have ha' := Nat.mul_le_mul_left (2*b^3) hle
    nlinarith only [ha',hB,hC]
  intro x hx
  obtain ⟨hxB,hxC⟩ := not_or.mp (mt mem_union.mpr hx)
  have hxC' : x + (y-w) ∉ C := fun h ↦ hxC (mem_image.mpr ⟨_,h,add_sub_cancel_right ..⟩)
  have e : emp A (fun i ↦ q i-y) (x+(y-w)) = emp A (fun i ↦ q i-w) x := by
    unfold emp
    exact expect_congr rfl fun i _ ↦ by rw [show x+(y-w)+(q i-y) = x+(q i-w) by abel]
  have e1 := eB x hxB
  have e2 := eC _ hxC'
  rw [e] at e2
  refine (abs_sub_le _ (emp A (fun i ↦ q i - w) x) _).trans ?_
  rw [abs_sub_comm (approx A x)]
  refine (add_le_add e1 e2).trans ?_
  norm_num; linarith [show (1:ℝ)/(4*b^3)+1/(4*b^3)=1/(2*b^3) by ring]

private theorem binary {t : ℕ} {v : GaussianInt} {D : Finset GaussianInt} (hd : 0 ∈ D)
    (hv : ∀ i : ℕ, i < t → (2^i:ℕ) • v ∈ D) (m : ℕ) (hm : m < 2^t) : m • v ∈ t • D := by
  induction t generalizing m with
  | zero =>
    have : m = 0 := by simpa using hm
    simp [this]
  | succ t ih =>
    rw [succ_nsmul]
    rw [pow_succ] at hm
    have h := ih (fun i hi ↦ hv i (by omega))
    by_cases h₁ : m < 2^t
    · simpa using add_mem_add (h m h₁) hd
    · have := add_mem_add (h (m-2^t) (by omega)) (hv t (by omega))
      rwa [← add_smul, Nat.sub_add_cancel (by omega)] at this

theorem dense {b : ℕ} (hb : 100 ≤ b) (A : Finset GaussianInt)
    (ha : E (↑(b^40:ℕ)) ≤ (A.card:ℝ)) (hd : ((A+A).card:ℝ) ≤ E b * A.card) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ∃ z : GaussianInt,
      E (↑(b^3:ℕ) - 5*b) ≤ (((times (b^3)).filter fun m ↦ z + m • (x-y) ∈ A).card:ℝ) := by
  have ha' := card_nonempty ha
  obtain ⟨T,ht,ht',hp⟩ := almost_periods hb A ha' hd
  obtain ⟨x,hx,y,hy,ne,hv⟩ := powers hb A ha hd T ht ht'
  let B := (3:ℕ) • A - (2:ℕ) • A
  have hB : (B.card:ℝ) ≤ E (5*b) * A.card := by
    have h := NNRat.cast_mono (K:=ℝ) (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add ha' A 3 2)
    push_cast at h
    have he := (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ha'))).mpr hd
    have hu := h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) (Nat.cast_nonneg _))
    exact hu.trans (by rw [E_pow]; norm_num; rw [mul_comm (b:ℤ)])
  have h0 : 0 ∈ T-T := by
    have ht0 : T.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun h ↦ by
      simp [h] at ht'; exact ha'.ne_empty ht')
    obtain ⟨t,ht0⟩ := ht0
    simpa using sub_mem_sub ht0 ht0
  let f (p : ℕ × GaussianInt) := p.2 - p.1 • (x-y)
  have hf (p) (hp' : p ∈ times (b^3) ×ˢ A) : f p ∈ B := by
    obtain ⟨htm,hm⟩ := mem_product.mp hp'
    obtain ⟨a,ha,c,hc,he⟩ := mem_sub.mp (hp (binary h0 hv p.1 (times_mem.mp htm)))
    unfold f B
    rw [← he, show p.2 - (a-c) = c + p.2 - a by abel, show 3=(2:ℕ)+1 by decide,
      succ_nsmul, two_nsmul]
    exact sub_mem_sub (add_mem_add hc hm) ha
  have hB0 : B.Nonempty := by
    obtain ⟨p,hp⟩ := (times_ne (b^3)).product ha'
    exact ⟨f p,hf p hp⟩
  let count (z : GaussianInt) := ((times (b^3) ×ˢ A).filter fun p ↦ f p = z).card
  obtain ⟨z,_,hz⟩ := exists_max_image B count hB0
  have hz' : 2^(b^3) * A.card ≤ B.card * count z := by
    have eq := sum_card_fiberwise_eq_card_filter (times (b^3) ×ˢ A) B f
    rw [filter_true_of_mem hf, card_product, times_card] at eq
    rw [← eq]
    exact (sum_le_sum (g:=fun _ ↦ count z) hz).trans (by simp)
  have hb' : E (↑(b^3:ℕ) - 5*b) ≤ (count z:ℝ) := by
    rw [← E_div, div_le_iff₀ (E_pos _)]
    refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr (card_pos.mpr ha') : (0:ℝ) < A.card)
    have l : E (↑(b^3:ℕ)) * A.card ≤ (B.card:ℝ) * count z := by rw [← E_natCast]; exact_mod_cast hz'
    exact l.trans ((mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)).trans (le_of_eq (by ring)))
  refine ⟨x,hx,y,hy,ne,z,hb'.trans (Nat.cast_le.mpr ?_)⟩
  apply card_le_card_of_injOn Prod.fst
  · intro p h
    obtain ⟨h,hf⟩ := mem_filter.mp h
    obtain ⟨h,ha⟩ := mem_product.mp h
    refine mem_filter.mpr ⟨h,?_⟩
    rw [← hf]; simpa [f] using ha
  · intro p hp q hq he
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    unfold f at hp' hq'
    rw [he] at hp'
    exact Prod.ext he (sub_left_inj.mp (hp'.trans hq'.symm))
end Croot
end Moat
