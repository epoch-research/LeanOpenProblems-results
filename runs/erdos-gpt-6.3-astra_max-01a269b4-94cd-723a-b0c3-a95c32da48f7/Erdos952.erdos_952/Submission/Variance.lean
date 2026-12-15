import Submission.Obstruction
import Submission.Progression
/-! The additive energy of a path segment of length comparable to the prime
norm gives the needed small variance in the last step. -/
noncomputable section
namespace Moat
open Finset Filter
open scoped BigOperators Pointwise

/-- A range of parameters with enough room for all the polynomial losses. -/
structure Ready (K j h : ℕ) : Prop extends Scale K j h where
  room : 10^60*h ≤ j
  variance_bound : ∀ {I : Finset SP}, Band j I → E ((j:ℤ)-h) ≤ (I.card:ℝ) →
    ∀ {l : ℕ} {z : Path}, Walk K (2^l) z → Avoid (2^j) (2^l) z →
    j ≤ l → ∀ t ∈ times l, (𝔼 i ∈ I, dvar (blk j t) z i) ≤ E (-10^47*(h:ℤ))

variable {K j h l t : ℕ} {I : Finset SP} {z : Path}

private theorem short_box (sc : Scale K j h) (w : Walk K (2^l) z) (hj : j ≤ l) (ht : t ∈ times l)
    {x y : ℕ} (hx : x ∈ blk j t) (hy : y ∈ blk j t) : Box (z x-z y) (2^(h+j)) := by
  rw [pow_add]
  have hdist := blk_dist (show x ∈ blk j y by rwa [blk_eq hy])
  exact (w.lip x y (times_mem.mp (blk_times hj ht hx)) (times_mem.mp (blk_times hj ht hy))).mono
    (Nat.mul_le_mul sc.Kle hdist.le)

private theorem short_inj (w : Walk K (2^l) z) (hj : j ≤ l) (ht : t ∈ times l) :
    Set.InjOn z (blk j t : Set ℕ) := fun _ hx _ hy he ↦
  w.inj (times_mem.mp (blk_times hj ht hx)) (times_mem.mp (blk_times hj ht hy)) he

private theorem small_variance (sc : Scale K j h) (hI : Band j I)
    (hn : E ((j:ℤ)-h) ≤ (I.card:ℝ)) (w : Walk K (2^l) z) (hj : j ≤ l) (ht : t ∈ times l)
    (he : energy (sites (blk j t) z) ≤ E (3*(j:ℤ)-10^48*h)) :
    (𝔼 i ∈ I, dvar (blk j t) z i) ≤ E (-10^47*(h:ℤ)) := by
  have hp : 16*2^j ≤ (2:ℕ)^(h+j+4) := by
    rw [pow_add 2 (h+j) 4, mul_comm _ (2^4:ℕ)]
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega))
  have hs : 2^(h+j) ≤ (2:ℕ)^(h+j+4)/4 := by rw [pow_add 2 (h+j) 4]; omega
  have hd := dvar_sum hI hp (blk_ne j t) z (short_inj w hj ht)
    (fun _ hx _ hy ↦ (short_box sc w hj ht hx hy).mono hs)
  have hc : 1000000 ≤ E 20 := by norm_num [E]
  have hh := sc.hbig
  rw [avg_le_sum (card_pos.mp (Nat.cast_pos.mp ((E_pos _).trans_le hn)))]
  refine hd.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hn (E_nonneg _)))
  rw [blk_card, E_natCast, E_natCast]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
    (div_le_div_of_nonneg_right he (by positivity))
    (div_nonneg (sum_nonneg (fun _ _ ↦ sq_nonneg _)) (by positivity)) (by positivity)).trans ?_
  simp only [E_pow,E_div,E_mul,E_le]; omega

theorem ready (K : ℕ) (hK : 1 ≤ K) : ∀ᶠ h : ℕ in atTop, ∀ j : ℕ,
    (10^60*h)^50 ≤ j → j ≤ 2^h → Ready K j h := by
  obtain ⟨C,hC⟩ := Sieve.obstruction K
  obtain ⟨B,hB⟩ := eventually_atTop.mp hC
  filter_upwards [eventually_ge_atTop 100,eventually_ge_atTop K,eventually_ge_atTop B,
    eventually_ge_atTop C] with h hh hk hb hc
  intro j hj hj'
  have pow40 : (10^60*h)^40 ≤ j := le_trans (Nat.pow_le_pow_right (by positivity) (by decide)) hj
  have pow2 : (10^60*h)^2 ≤ j := le_trans (Nat.pow_le_pow_right (by positivity) (by decide)) hj
  have hr : 10^60*h ≤ j := le_trans (by rw [sq]; exact Nat.le_mul_of_pos_left _ (by positivity)) pow2
  have sc : Scale K j h := ⟨hK,hh,by omega,hj',hk.trans (Nat.lt_two_pow_self).le⟩
  refine ⟨sc,hr,?_⟩
  intro I hI hn l z w av hlj t ht
  apply small_variance sc hI hn w hlj ht
  by_contra! he
  let a := 10^48*h
  let b := 5000*a
  have ha : a = 10^48*h := rfl
  have hb' : b = 5000*a := rfl
  have hbs : 100 ≤ b := by omega
  have hsz : (sites (blk j t) z).card = 2^j := by
    rw [sites, card_image_of_injOn (short_inj w hlj ht), blk_card]
  obtain ⟨A,hA,hsize,hd⟩ := energy_graph (a:=a) (by omega) _ hsz he.le
  have hcard : E (↑(b^40:ℕ)) ≤ (A.card:ℝ) := by
    have p1 : b^40 * 2^40 ≤ j := by
      rw [← mul_pow]; exact (Nat.pow_le_pow_left (by omega) _).trans pow40
    have p2 : b ≤ b^40 := Nat.le_self_pow (by decide) _
    exact le_trans (E_le.mpr (by omega)) hsize
  obtain ⟨x,hx,y,hy,hne,u,hu⟩ := Croot.dense hbs A hcard (by simpa only [hb',Nat.cast_mul,Nat.cast_ofNat] using hd)
  have hcb : C*b ≤ j := by
    rw [sq] at pow2; exact (Nat.mul_le_mul (by omega) (by omega)).trans pow2
  have av' : Avoid (2^(C*b)) (2^l) z := fun i hi ↦ av i (hi.trans (Nat.pow_le_pow_right (by decide) hcb))
  have hdif : nn (x-y) ≤ 2^(2^b) := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp (hA hx)
    obtain ⟨r,hr,rfl⟩ := mem_image.mp (hA hy)
    refine (short_box sc w hlj ht hs hr).nn.trans ?_
    rw [← pow_mul, ← pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    have hhh := Nat.lt_two_pow_self (n:=h)
    have h3 : 2^(h+3) ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at h3; omega
  refine hB b (by omega) w av' u (x-y) (sub_ne_zero.mpr hne) hdif _ (filter_subset ..) hu ?_
  intro m hm
  obtain ⟨s,hs,hs'⟩ := mem_image.mp (hA (mem_filter.mp hm).2)
  exact ⟨s,times_mem.mp (blk_times hlj ht hs),hs'⟩
end Moat
