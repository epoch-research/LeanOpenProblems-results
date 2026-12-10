import Submission.Proof.BoxMass21

/-! # Harmonic packing of rough integers, paying only window width

The products of an integer with no prime below `W` and an integer less
than `W` are distinct across the entire rectangle. This gives coarse
uniform harmonic budgets both in initial intervals and very thin
macroscopic multiplicative windows, without a prime number theorem. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


set_option maxHeartbeats 1100000
noncomputable section
open Finset
open scoped BigOperators Classical
namespace Erdos970.Box21

def avoids (S : Finset ℕ) (n : ℕ) : Prop := ∀ p∈S, ¬p∣n

def small (h : ℕ) : Finset ℕ := Ico 1 (2^h)

lemma avoids_hered (S : Finset ℕ) : Hereditary (avoids S) := fun _ hn _ hd p hp hh => hn p hp (hh.trans hd)

lemma dyad_card (i : ℕ) : (Ico (2^i) (2*2^i)).card = 2^i := by rw [Nat.card_Ico]; omega

lemma dyad_harm (i : ℕ) : 1/2 ≤ harm (Ico (2^i) (2*2^i)) ∧ harm (Ico (2^i) (2*2^i)) ≤ 1 := by
  have hpos : 0<(2:ℝ)^i := by positivity
  constructor
  · calc
      _ = ∑ _ ∈ Ico (2^i) (2*2^i), 1/(2*(2:ℝ)^i) := by rw [sum_const, nsmul_eq_mul,dyad_card]; push_cast; field_simp
      _ ≤ _ := sum_le_sum (fun n hn => div_le_div_of_nonneg_left (by norm_num)
        (by exact_mod_cast ((by positivity : 0<2^i).trans_le (mem_Ico.mp hn).1)) (by exact_mod_cast (mem_Ico.mp hn).2.le))
  · calc
      _ ≤ ∑ _ ∈ Ico (2^i) (2*2^i), 1/(2:ℝ)^i := sum_le_sum (fun n hn =>
        div_le_div_of_nonneg_left (by norm_num) hpos (by exact_mod_cast (mem_Ico.mp hn).1))
      _ = _ := by rw [sum_const,nsmul_eq_mul,dyad_card]; push_cast; field_simp

lemma small_bound (h : ℕ) : (h:ℝ)/2 ≤ harm (small h) := by
  induction h with
  | zero => simp [small,harm]
  | succ h ih =>
    have hb : harm (small (h+1)) = harm (small h) + harm (Ico (2^h) (2*2^h)) := by
      unfold small harm; rw [pow_succ',sum_Ico_consecutive] <;> first | exact Nat.one_le_pow _ _ (by decide) | omega
    rw [hb,Nat.cast_succ]; linarith [(dyad_harm h).1]

lemma harm_bins (D X : Finset ℕ) (hX : ∀ n∈X, 0<n ∧ Nat.log 2 n∈D) : harm X ≤ D.card := by
  calc
    _ = ∑ i∈D, ∑ n∈X.filter (fun n => Nat.log 2 n=i), 1/(n:ℝ) := (sum_fiberwise_of_maps_to (fun _ h => (hX _ h).2) _).symm
    _ ≤ ∑ _∈D, (1:ℝ) := by
      apply sum_le_sum; intro i _; apply le_trans _ (dyad_harm i).2
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro n hn; obtain ⟨h,rfl⟩ := mem_filter.mp hn
      exact mem_Ico.mpr ⟨Nat.pow_log_le_self _ (hX _ h).1.ne',by simpa [pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1<2) n⟩
    _ = _ := by simp

def prodMap (x : Pair) : ℕ := x.1*x.2

lemma mul_inj {X U : Finset ℕ} (hx : ∀ n ∈ X, 0<n) (hc : ∀ n∈X, ∀ u∈U, n.Coprime u) :
    Set.InjOn prodMap ↑(X ×ˢ U) := by
  rintro ⟨n,u⟩ hn ⟨m,v⟩ hm h; obtain ⟨hn,hu⟩ := mem_product.mp hn; obtain ⟨hm,hv⟩ := mem_product.mp hm
  change n*u=m*v at h
  have he : n=m := Nat.dvd_antisymm ((hc n hn v hv).dvd_of_dvd_mul_right (h ▸ dvd_mul_right n u))
    ((hc m hm u hu).dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right m v))
  subst m; exact Prod.ext rfl (Nat.mul_left_cancel (hx _ hn) h)

lemma pack {X D : Finset ℕ} {h : ℕ} (hx : ∀ n∈X, 0<n) (hc : ∀ n∈X, ∀ u∈small h, n.Coprime u)
    (hd : ∀ n∈X, ∀ u∈small h, Nat.log 2 (n*u)∈D) : harm X * ((h:ℝ)/2) ≤ D.card := by
  calc
    _ ≤ harm X * harm (small h) := mul_le_mul_of_nonneg_left (small_bound _) (harm_nonneg _)
    _ = harm ((X ×ˢ small h).image prodMap) := by
      unfold harm; rw [sum_image (mul_inj hx hc),sum_product, sum_mul]; apply sum_congr rfl; intro x _
      rw [mul_sum]; apply sum_congr rfl; intro u _; dsimp only [prodMap]; push_cast; ring
    _ ≤ _ := by
      apply harm_bins; intro k hk; obtain ⟨⟨n,u⟩,hg,rfl⟩ := mem_image.mp hk; obtain ⟨hn,hu⟩ := mem_product.mp hg
      exact ⟨Nat.mul_pos (hx n hn) (mem_Ico.mp hu).1,hd n hn u hu⟩

lemma avoids_cop {W h : ℕ} {S : Finset ℕ} (hs : W.primesLE ⊆ S) (hh : 2^h ≤ W) {n u}
    (hn : avoids S n) (hu : u∈small h) : n.Coprime u :=
  Nat.coprime_of_dvd fun p hp hpn hpu => hn p (hs (Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_dvd (mem_Ico.mp hu).1 hpu).trans ((mem_Ico.mp hu).2.le.trans hh),hp⟩)) hpn

/-- Explicit simultaneous compact-window budgets. `S` may have *any*
extra prime filters; we need only that it contains the indicated core. -/
lemma compact_budgets (W R J h : ℕ) (S : Finset ℕ) (hs : W.primesLE ⊆ S) (hh : 2^h ≤ W) (hR : 0<R) :
    harm (gcds J (avoids S))*((h:ℝ)/2) ≤ J+h+1 ∧ harm (span R J (avoids S))*((h:ℝ)/2) ≤ J+h+3 := by
  constructor
  · have hP := pack (D:=Icc 0 (J+h)) (fun n (hn : n∈gcds J (avoids S)) => (mem_Icc.mp (mem_filter.mp hn).1).1)
      (fun _ hn _ hu => avoids_cop hs hh (mem_filter.mp hn).2 hu) (fun n hn u hu => by
        have hg : n*u ≤ 2^(J+h) := by rw [pow_add]; exact Nat.mul_le_mul (mem_Icc.mp (mem_filter.mp hn).1).2 (mem_Ico.mp hu).2.le
        exact mem_Icc.mpr ⟨Nat.zero_le _, (Nat.log_mono_right hg).trans_eq (Nat.log_pow (by decide : 1<2) _)⟩)
    simpa using hP
  · let l := Nat.log 2 R
    let D := Icc (l-(J+1)) (l+(h+1))
    have hP := pack (D:=D) (fun n (hn : n∈span R J (avoids S)) => Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hn).1).1)
      (fun _ hn _ hu => avoids_cop hs hh (mem_filter.mp hn).2 hu) (fun n hn u hu => by
        have ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hn).1
        obtain ⟨hu1,hu2⟩ := mem_Ico.mp hu
        have hn1 : 0<n := Nat.zero_lt_of_lt h1
        have hl : R ≤ 2^(J+1)*n := by rw [pow_succ,mul_comm]; exact ((Nat.div_lt_iff_lt_mul (by positivity)).mp h1).le
        have hll := (Nat.log_mono_right hl).trans_eq (log_shift hn1 _)
        have hlo := Nat.log_mono_right (b:=2) (show n ≤ n*u from Nat.le_mul_of_pos_right n hu1)
        have hhi : n*u ≤ 2^(h+1)*R := by
          rw [pow_succ,show 2^h*2*R = (2*R)*2^h by ring]; exact Nat.mul_le_mul h2 hu2.le
        have hhr := (Nat.log_mono_right hhi).trans_eq (log_shift hR _)
        exact mem_Icc.mpr ⟨by dsimp [l]; omega, hhr⟩)
    have hd : D.card ≤ J+h+3 := by dsimp [D]; rw [Nat.card_Icc]; omega
    exact hP.trans (by exact_mod_cast hd)

end Erdos970.Box21
