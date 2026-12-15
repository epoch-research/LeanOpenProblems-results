import Submission.DoubleSieve
import Mathlib.Data.ZMod.Basic

/-! Applying the two-residue upper sieve on a single line. -/

noncomputable section
namespace Erdos972.Sieve
open Finset

variable {s : Finset ℕ} {A : ℕ → Finset ℕ} {p q m n a b k : ℕ}

private def mark (A : ℕ → Finset ℕ) (t : ℕ) : Vec := fun p => if t%p ∈ A p then 1 else 0

def density (A : ℕ → Finset ℕ) : Vec := fun p => #(A p) / (p:ℝ)

private lemma periodic {t u : ℕ} (h : t ≡ u [MOD ∏ p ∈ s, p]) :
    mon s (mark A t) = mon s (mark A u) := by
  refine prod_congr rfl fun p hp => ?_
  have h' : t % p = u % p := Nat.ModEq.of_dvd (dvd_prod_of_mem (fun i => i) hp) h
  simp only [mark,h']

set_option maxHeartbeats 500000 in
private lemma mass_period (h : ∀ p ∈ s, Nat.Prime p ∧ A p ⊆ range p) :
    ∑ t ∈ range (∏ p ∈ s, p), mon s (mark A t) =
    (∏ p ∈ s, (p:ℝ)) * mon s (density A) := by
  induction s using Finset.induction_on with
  | empty => simp [mon]
  | @insert p s hp ih =>
    let d := ∏ q ∈ s, q
    have h' : ∀ q ∈ s, Nat.Prime q ∧ A q ⊆ range q := fun q hq => h q (mem_insert_of_mem hq)
    obtain ⟨hp',ha⟩ := h p (mem_insert_self ..)
    have hd : 0 < d := prod_pos fun q hq => (h' q hq).1.pos
    have hc : p.Coprime d := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp' (h' q hq).1).mpr (by rintro rfl; contradiction)
    have hm : (∑ i ∈ range p, (if i ∈ A p then (1:ℝ) else 0)) = #(A p) := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr ha, sum_const]
      simp
    rw [prod_insert hp]
    calc
      _ = ∑ z ∈ (range p) ×ˢ (range d), (if z.1 ∈ A p then 1 else 0) * mon s (mark A z.2) := by
        refine sum_bij (fun t _ => (t%p, t%d)) ?_ ?_ ?_ ?_
        · exact fun _ _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp'.pos),
            mem_range.mpr (Nat.mod_lt _ hd)⟩
        · intro t ht u hu heu
          have ht' := Nat.chineseRemainder_modEq_unique hc
            (show t ≡ u [MOD p] from congrArg Prod.fst heu)
            (show t ≡ u [MOD d] from congrArg Prod.snd heu)
          have hu' := Nat.chineseRemainder_modEq_unique hc
            (Nat.ModEq.refl u) (Nat.ModEq.refl u)
          exact (ht'.trans hu'.symm).eq_of_lt_of_lt (mem_range.mp ht) (mem_range.mp hu)
        · intro z hz
          obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
          refine ⟨(Nat.chineseRemainder hc z.1 z.2).1, mem_range.mpr
            (Nat.chineseRemainder_lt_mul hc _ _ hp'.ne_zero hd.ne'), Prod.ext ?_ ?_⟩
          · exact Eq.trans (Nat.chineseRemainder hc z.1 z.2).2.1 (Nat.mod_eq_of_lt (mem_range.mp hz₁))
          · exact Eq.trans (Nat.chineseRemainder hc z.1 z.2).2.2 (Nat.mod_eq_of_lt (mem_range.mp hz₂))
        · intro t _
          rw [mon, prod_insert hp]
          exact congrArg (mark A t p * ·) (periodic (A := A) (s := s) (Nat.mod_modEq t d).symm)
      _ = _ := by
        rw [sum_product]
        dsimp only
        rw [← Finset.sum_mul_sum (f := fun x => if x ∈ A p then (1:ℝ) else 0)
          (g := fun y => mon s (mark A y)), hm]
        unfold d
        rw [ih h',prod_insert hp]
        unfold mon
        rw [prod_insert hp]
        have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hp'.pos
        rw [mul_mul_mul_comm, show p * density A p = (#(A p):ℝ) from mul_div_cancel₀ _ hp₀.ne']

private lemma mark_unit (A : ℕ → Finset ℕ) (i p : ℕ) : mark A i p ∈ Set.Icc (0:ℝ) 1 := by
  unfold mark; split <;> simp

private lemma mark_bound (N : ℕ) (h : ∀ p ∈ s, Nat.Prime p ∧ A p ⊆ range p) :
    |(∑ t ∈ range N, mon s (mark A t)) - N * mon s (density A)| ≤ mon s indexWt := by
  let d := ∏ p ∈ s, p
  have hd : 0 < d := prod_pos fun p hp => (h p hp).1.pos
  have hd' : (d:ℝ) = ∏ p ∈ s, (p:ℝ) := Nat.cast_prod _ _
  have h₀ : mon s indexWt = d := hd'.symm
  rw [h₀]
  have hm (r l : ℕ) : (∑ t ∈ range (r+l*d), mon s (mark A t)) =
      (∑ t ∈ range r, mon s (mark A t)) + (l:ℝ)*d * mon s (density A) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.succ_mul, ← add_assoc, add_comm _ d, sum_range_add]
      have h' : (∑ x ∈ range (r+l*d), mon s (mark A (d+x))) =
          ∑ x ∈ range (r+l*d), mon s (mark A x) := by
        apply sum_congr rfl
        intro t _
        exact periodic (show d+t ≡ t [MOD d] by simp [Nat.ModEq])
      rw [h',ih, show (∑ t ∈ range d, mon s (mark A t)) = (d:ℝ)*mon s (density A) by
        simpa only [hd'] using mass_period h]
      push_cast; ring
  have hr : (↑(N%d):ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt N hd).le
  have h' := hm (N%d) (N/d)
  rw [Nat.mod_add_div'] at h'
  have he : (N:ℝ) = (N%d:ℕ) + (↑(N/d:ℕ):ℝ)*d := by exact_mod_cast (Nat.mod_add_div' N d).symm
  rw [h',he]
  have hm₀ : 0 ≤ mon s (density A) := prod_nonneg fun _ _ => by unfold density; positivity
  have hm₁ : mon s (density A) ≤ 1 := by
    refine prod_le_one (fun _ _ => by unfold density; positivity) fun p hp => ?_
    refine (div_le_one (by exact_mod_cast (h p hp).1.pos)).mpr ?_
    exact_mod_cast ((card_le_card (h p hp).2).trans (card_range p).le)
  have ha : 0 ≤ ∑ t ∈ range (N%d), mon s (mark A t) :=
    sum_nonneg fun _ _ => prod_nonneg fun _ _ => (mark_unit _ _ _).1
  have hb : (∑ t ∈ range (N%d), mon s (mark A t)) ≤ (↑(N%d):ℝ) := by
    simpa using sum_le_card_nsmul (range (N%d)) (fun t => mon s (mark A t)) 1
      (fun _ _ => prod_le_one (fun _ _ => (mark_unit _ _ _).1) (fun _ _ => (mark_unit _ _ _).2))
  have ht := Nat.cast_nonneg (α := ℝ) (N%d)
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hr,mul_nonneg ht hm₀,mul_le_of_le_one_right ht hm₁]

theorem avoid_bound (N j : ℕ) (h : ∀ p ∈ big (cutoff j), A p ⊆ range p ∧ #(A p) ≤ 2)
    (hs : s ⊆ range N) (ht : ∀ t ∈ s, ∀ p ∈ big (cutoff j), t%p ∉ A p) :
    (#s:ℝ) ≤ 2*N*sift (big (cutoff j)) (density A) + (cutoff j:ℝ)^234 := by
  let z := cutoff j
  have hu : ∀ p ∈ big z, 0 ≤ density A p ∧ density A p ≤ 2*model p := by
    intro p hp
    unfold density model
    rw [div_eq_mul_inv]
    exact ⟨by positivity,mul_le_mul_of_nonneg_right (by exact_mod_cast (h p hp).2) (by positivity)⟩
  obtain ⟨F,hc,hF,hf⟩ := two_weights j hu
  let error : Weight →+ ℝ := AddMonoidHom.mk' (fun G => (∑ t ∈ range N, G (mark A t)) - N*G (density A))
    (by intros; simp only [Pi.add_apply, sum_add_distrib]; ring)
  have he := hc error 1 zero_le_one (by
    intro u hu'
    rw [one_mul]
    exact mark_bound _ (fun p hp => ⟨(mem_big.mp (hu' hp)).2.1,(h p (hu' hp)).1⟩))
  have h₁ : ∀ t : ℕ, sift (big z) (mark A t) ≤ F (mark A t) := fun _ =>
    hF _ (fun _ _ => mark_unit _ _ _)
  have h₂ : (∑ t ∈ s, (1:ℝ)) ≤ ∑ t ∈ range N, F (mark A t) := by
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hs (fun t _ _ =>
      (sift_nonneg fun p _ => (mark_unit A t p).2).trans (h₁ t)))
    intro t ht'
    have hh : sift (big z) (mark A t) = 1 := prod_eq_one fun p hp => by
      simp only [mark,if_neg (ht t ht' p hp),sub_zero]
    exact hh.ge.trans (h₁ t)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h₂
  change |(∑ t ∈ range N, F (mark A t)) - N*F (density A)| ≤ _ at he
  linarith only [h₂,le_trans (le_abs_self _) he,mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) N)]

/-- On primes dividing the slopes or determinant we use just one residue. -/
def loss (D : ℕ) : Vec := fun p => if p ∣ D then model p else 2 * model p

private lemma root (hp : p.Prime) (h : ¬ p ∣ a) (b : ℕ) :
    ∃ r < p, ∀ t, t % p = r → p ∣ a*t+b := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime a p).mpr ((hp.coprime_iff_not_dvd.mpr h).symm)
  let x : ZMod p := ↑(u⁻¹) * (-(b : ZMod p))
  refine ⟨x.val, ZMod.val_lt x, ?_⟩
  intro t ht
  have he : (t : ZMod p) = x := by
    rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_natCast_iff]
    exact Eq.trans ht (Nat.mod_eq_of_lt (ZMod.val_lt x)).symm
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, he, ← hu]
  simp [x, ← mul_assoc]

def det (a b q m : ℕ) := ((a:ℤ)*m - (q:ℤ)*b).natAbs

lemma dvd_det : p ∣ det a b q m ↔ (p:ℤ) ∣ (a:ℤ)*m - (q:ℤ)*b := by
  rw [det, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]

lemma det_const (t : ℕ) : det a (a*t+b) q (q*t+m) = det a b q m := by
  unfold det
  congr 1
  push_cast; ring

private lemma common_root (t : ℕ) (h₁ : p ∣ a*t+b) (h₂ : p ∣ q*t+m) :
    p ∣ det a b q m := by
  rw [← det_const t, dvd_det]
  exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h₂) _)
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h₁) _)

private lemma forbidden (hc : a.Coprime q) (b m : ℕ) (hp : p.Prime) :
    ∃ A : Finset ℕ, A ⊆ range p ∧ #A ≤ 2 ∧
      (#A:ℝ) / p = loss (a*q*det a b q m) p ∧
      ∀ t : ℕ, t%p ∈ A → p ∣ a*t+b ∨ p ∣ q*t+m := by
  by_cases h : p ∣ a*q*det a b q m
  · obtain ⟨r,hr,hr'⟩ : ∃ r < p, ∀ t, t%p = r → p ∣ a*t+b ∨ p ∣ q*t+m := by
      by_cases ha : p ∣ a
      · have hq : ¬ p ∣ q := fun hq => hp.not_dvd_one
          (hc.gcd_eq_one ▸ Nat.dvd_gcd ha hq)
        obtain ⟨r,hr,ht⟩ := root hp hq m
        exact ⟨r,hr,fun _ h => Or.inr (ht _ h)⟩
      obtain ⟨r,hr,ht⟩ := root hp ha b
      exact ⟨r,hr,fun _ h => Or.inl (ht _ h)⟩
    refine ⟨{r},singleton_subset_iff.mpr (mem_range.mpr hr),by simp,?_,
      fun t ht => hr' t (mem_singleton.mp ht)⟩
    simp [loss,h,model]
  obtain ⟨u,hu,hu'⟩ := root hp (show ¬p ∣ a from fun ha => h
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _)) b
  obtain ⟨v,hv,hv'⟩ := root hp (show ¬p ∣ q from fun hq => h
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _)) m
  have huv : u ≠ v := by
    intro he
    exact h (dvd_mul_of_dvd_right (common_root u (hu' _ (Nat.mod_eq_of_lt hu))
      (hv' _ ((Nat.mod_eq_of_lt hu).trans he))) _)
  refine ⟨{u,v},insert_subset (mem_range.mpr hu) (singleton_subset_iff.mpr (mem_range.mpr hv)),
    by simp [huv],by simp [loss,h,huv,model,div_eq_mul_inv],?_⟩
  intro t ht
  rcases mem_insert.mp ht with ht|ht
  · exact Or.inl (hu' t ht)
  exact Or.inr (hv' t (mem_singleton.mp ht))

/-- Upper bound for two simultaneous primes on a parametrized integer line. -/
theorem line_bound (hc : a.Coprime q) (b m N j : ℕ) (hs : s ⊆ range N)
    (hs' : ∀ t ∈ s, (a*t+b).Prime ∧ cutoff j < a*t+b ∧ (q*t+m).Prime ∧ cutoff j < q*t+m) :
    (#s:ℝ) ≤ 2*N*sift (big (cutoff j)) (loss (a*q*det a b q m)) + (cutoff j:ℝ)^234 := by
  classical
  choose! A ha hb hd he using (fun p hp => forbidden hc b m (p := p) hp)
  have hsift : sift (big (cutoff j)) (loss (a*q*det a b q m)) = sift (big (cutoff j)) (density A) :=
    prod_congr rfl fun p hp => congrArg (1 - ·) (hd p (mem_big.mp hp).2.1).symm
  rw [hsift]
  apply avoid_bound _ _ (fun p hp => ⟨ha _ (mem_big.mp hp).2.1,hb _ (mem_big.mp hp).2.1⟩) hs
  intro t ht p hp h
  obtain ⟨hp',hp₀,_⟩ := mem_big.mp hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs' t ht
  rcases he p hp₀ t h with hx|hx
  · exact (hp'.trans_lt h₂).ne ((Nat.prime_dvd_prime_iff_eq hp₀ h₁).mp hx)
  exact (hp'.trans_lt h₄).ne ((Nat.prime_dvd_prime_iff_eq hp₀ h₃).mp hx)

end Erdos972.Sieve
