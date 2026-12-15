import Submission.Sieve

/-! # Prime patterns required in Erdős 647 -/

namespace Erdos647.Fits

lemma card_of_composite {x : ℕ} (hx : 1 < x) (h : ¬x.Prime) :
    3 ≤ x.divisors.card ∧ (4 ≤ x.divisors.card ∨ ∃ t, x = t^2) := by
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hx).mp h
  have ha₀ : 1 < a := by
    by_contra! h'
    have := Nat.mul_le_mul_right b h'
    omega
  have hb₀ : 1 < b := by
    by_contra! h'
    have := Nat.mul_le_mul_left a h'
    omega
  have ha' : a ∈ x.divisors := Nat.mem_divisors.mpr ⟨⟨b,hab.symm⟩,by omega⟩
  have hb' : b ∈ x.divisors := Nat.mem_divisors.mpr ⟨⟨a,by rw [mul_comm, hab]⟩,by omega⟩
  have hs : ({a, 1, x} : Finset ℕ) ⊆ x.divisors := by
    simp [Finset.insert_subset_iff, ha', show x ≠ 0 by omega]
  have he : ({a, 1, x} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
  refine ⟨he ▸ Finset.card_le_card hs, ?_⟩
  by_cases h' : a = b
  · exact .inr ⟨b, by rw [pow_two, ← hab, h']⟩
  · have hs' : insert b ({a,1,x} : Finset ℕ) ⊆ x.divisors := Finset.insert_subset hb' hs
    have := Finset.card_le_card hs'
    rw [Finset.card_insert_of_notMem (by simp; omega), he] at this
    exact .inl this

/-- Check successive possible small factors `c`, increasing them by `p` until
reaching the first which is excluded by the complementary-divisors bound. -/
private def valid (k p : ℕ) : ℕ → ℕ → Bool
  | 0, c => decide (c ≤ 512 ∧ k + 2 < 2 * c.divisors.card)
  | a+1, c => decide (0 < c ∧ c ≤ 512 ∧ k + 2 < 4 * c.divisors.card) &&
      (decide (k + 2 < 3 * c.divisors.card) ||
        (List.range 360).all fun t ↦ decide (¬360 ∣ c * t^2 + k)) &&
      ((List.range c).all fun u ↦ decide
        (¬(Nat.gcd 360360 (c*c) ∣ c*u+k) ∨ Nat.gcd u c = 1 ∨ (p ∣ c ∧ p ∣ u))) &&
      valid k p a (c*p)

private def coeffs (p : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | i+1, c => c :: coeffs p i (c*p)

variable {n : ℕ}

private theorem force (h : Fits n) (hn : 24 < n) {k : ℕ}
    (hk : 0 < k) (hle : k ≤ 24) {p i c : ℕ} (hc : c ∣ n-k)
    (hv : valid k p i c) : ∃ b ∈ coeffs p i c, ∃ q : ℕ, q.Prime ∧ n = k + b*q := by
  have hD := h.dvd hn
  have hlarge := Sieve.lower h hn
  induction i generalizing c with
  | zero =>
    obtain ⟨hlec, hbad⟩ := of_decide_eq_true hv
    have hlim := h.limit hn k c ⟨hk, hle, hbad⟩ hc
    have := Nat.mul_le_mul hlec hlec
    omega
  | succ i ih =>
    simp only [valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨hpc, hsc, h4⟩, h3⟩, hg⟩, hv'⟩ := hv
    obtain ⟨q,hq⟩ := hc
    have heq : c*q+k = n := by omega
    have hq₀ : 1 < q := by
      by_contra! h'
      have := Nat.mul_le_mul_left c h'
      omega
    have hr : q % c ≡ q [MOD c] := Nat.mod_mod _ _
    have hm : c*(q%c)+k ≡ n [MOD Nat.gcd 360360 (c*c)] := by
      rw [← heq]
      exact ((hr.mul_left' c).add_right k).of_dvd (Nat.gcd_dvd_right _ _)
    have hgcd := of_decide_eq_true (List.all_eq_true.mp hg _ (List.mem_range.mpr
      (Nat.mod_lt q hpc)))
    rcases hgcd with hbad | hgcd | ⟨hd,hz⟩
    · exact False.elim (hbad ((hm.dvd_iff (dvd_refl _)).mpr ((Nat.gcd_dvd_left _ _).trans hD)))
    · refine ⟨c, by simp [coeffs], q, ?_, by omega⟩
      have hcop : c.Coprime q := (Nat.gcd_rec c q).trans hgcd
      have hu := h k hk (by omega)
      rw [hq, hcop.card_divisors_mul] at hu
      by_contra hp
      obtain ⟨hqa, hqb | ⟨t,ht⟩⟩ := card_of_composite hq₀ hp
      · have := Nat.mul_le_mul_left c.divisors.card hqb
        nlinarith
      · rcases h3 with h3 | h3
        · have := Nat.mul_le_mul_left c.divisors.card hqa
          nlinarith
        · have hnp := of_decide_eq_true (List.all_eq_true.mp h3 (t%360)
            (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
          have hs : t % 360 ≡ t [MOD 360] := Nat.mod_mod _ _
          have hf : c*(t%360)^2+k ≡ n [MOD 360] := by
            rw [← heq, ht]
            exact ((hs.pow 2).mul_left c).add_right k
          exact hnp ((hf.dvd_iff (dvd_refl 360)).mpr ((by decide : 360 ∣ 360360).trans hD))
    · have hdq := (hr.dvd_iff hd).mp hz
      have hdc : c*p ∣ n-k := by rw [hq]; exact Nat.mul_dvd_mul_left _ hdq
      obtain ⟨b,hb,he⟩ := ih hdc hv'
      exact ⟨b, List.mem_cons_of_mem _ hb, he⟩

/-- The permissible factorizations at fourteen different distances, one
of them (`k = 16`) conditional on an extra factor of two in `n`. -/
def cases : List (ℕ × ℕ × ℕ) :=
  [(1,2,1), (2,2,1), (3,3,1), (4,2,1), (5,5,2), (6,2,1), (8,2,2),
   (9,3,3), (10,5,2), (12,2,1), (16,2,5), (18,3,3), (20,5,2), (24,2,3)]

theorem shape (h : Fits n) (hn : 24 < n) {k p r : ℕ} (hcase : (k,p,r) ∈ cases)
    (hk16 : k = 16 → 16 ∣ n) : ∃ a < r, ∃ q : ℕ, q.Prime ∧ n = k + k * p^a * q := by
  have tab : cases.all (fun (k,p,r) ↦
      decide (0 < k ∧ k ≤ 24 ∧ (k = 16 ∨ k ∣ 360360)) && valid k p r k) := by
    decide +kernel
  have ht := List.all_eq_true.mp tab _ hcase
  change (decide (0 < k ∧ k ≤ 24 ∧ (k = 16 ∨ k ∣ 360360)) && valid k p r k) = true at ht
  rw [Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨hk, hle, hd⟩,hv⟩ := ht
  have hd' : k ∣ n := hd.elim (fun he ↦ he.symm ▸ hk16 he) (fun hdk ↦ hdk.trans (h.dvd hn))
  obtain ⟨b, hb, q, hq, he⟩ := h.force hn hk hle (Nat.dvd_sub hd' (dvd_refl _)) hv
  suffices ∀ c i, b ∈ coeffs p i c → ∃ a < i, b = c * p^a by
    obtain ⟨a,ha,rfl⟩ := this _ _ hb
    exact ⟨a,ha,q,hq,he⟩
  intro c i
  induction i generalizing c with
  | zero => simp [coeffs]
  | succ i ih =>
    intro hm
    rw [coeffs, List.mem_cons] at hm
    rcases hm with rfl | h'
    · exact ⟨0,Nat.zero_lt_succ _,by simp⟩
    · obtain ⟨a,ha,he'⟩ := ih _ h'
      exact ⟨a+1, Nat.succ_lt_succ ha, by rw [he', pow_succ']; ac_rfl⟩

/-- If `16 ∤ n`, the extra factors of two are forced at both 8 and 24. -/
theorem mod64 (h : Fits n) (hn : 24 < n) (h16 : ¬16 ∣ n) : n % 64 = 56 := by
  have hl := Sieve.lower h hn
  obtain ⟨a,ha,q,hq,he⟩ := h.shape hn (k := 8) (p := 2) (r := 2)
    (by decide) (by omega)
  have h32 : n % 32 = 24 := by
    rcases hq.eq_two_or_odd with hq | hq <;> interval_cases a <;> norm_num at he <;> omega
  obtain ⟨b,hb,q',hq',he'⟩ := h.shape hn (k := 24) (p := 2) (r := 3)
    (by decide) (by omega)
  rcases hq'.eq_two_or_odd with hq' | hq' <;> interval_cases b <;> norm_num at he' <;> omega

/- If `n = 56 (mod 64)`, then one of `n-56` and `n-120` has at least
seven factors of two. For the former strip off the 2s and 7s; for the
latter strip off the 2s, the single factor of 3 and the 5s. In both
cases what remains must be prime. The table also rules out squares by
checking the congruence modulo 105 (only in five cases in total). -/
private def extraTest (k c p : ℕ) : Bool :=
  (List.range 23).all fun a ↦ (List.range 6).all fun b ↦
    let d := c * (2 ^ (a+7) * p ^ (b+1))
    let w := c.divisors.card * ((a+8)*(b+2))
    decide (k+2 < w) || (decide (d*120+k ≤ 1000000000000 ∧ k+2 < w*4) &&
      (decide (k+2 < w*3) ||
        (List.range 105).all fun t ↦ decide (¬105 ∣ d*t^2+k)))

private theorem extra {k c p r : ℕ} (h : Fits n) (hn : 24 < n)
    (hkp : (k = 56 ∧ c = 1 ∧ p = 7) ∨ (k = 120 ∧ c = 3 ∧ p = 5))
    (he : n = k + c*(2^7*p*r)) (hc : c.Coprime r) :
    ∃ a b q : ℕ, 120 < q ∧ q.Prime ∧ n = k + c * (2^(a+7)*p^(b+1)) * q := by
  have hs : 0 < k ∧ k ≤ 120 ∧ p.Prime ∧ (2 : ℕ).Coprime p ∧
      c.Coprime 2 ∧ c.Coprime p ∧ k+2 ≤ c.divisors.card*61 ∧
      0 < c.divisors.card ∧ extraTest k c p := by
    rcases hkp with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel
  obtain ⟨hk,hku,hp,h2p,hc2,hcp,hw0,hw1,ht⟩ := hs
  have hl := Sieve.lower h hn
  have hr : r ≠ 0 := by rintro rfl; simp at he; omega
  obtain ⟨a,u,hu,heu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hr 2 (by decide)
  have hu' : u ≠ 0 := by rintro rfl; exact hu (dvd_zero _)
  obtain ⟨b,q,hpq,heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu' p hp.ne_one
  have h2q : ¬2 ∣ q := fun hd ↦ hu (heq ▸ dvd_mul_of_dvd_right hd _)
  have hcq : c.Coprime q := hc.of_dvd_right (by
    rw [heu, heq]
    exact
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _)
  let d := c*(2^(a+7)*p^(b+1))
  let w := c.divisors.card*((a+8)*(b+2))
  have hdn : n = k + d*q := by
    dsimp [d]
    rw [he, heu, heq, pow_add, pow_add]
    ring
  have hdc : d.Coprime q := hcq.mul_left
    (((Nat.prime_two.coprime_iff_not_dvd.mpr h2q).pow_left _).mul_left
    ((hp.coprime_iff_not_dvd.mpr hpq).pow_left _))
  have hdw : d.divisors.card = w := by
    unfold d w
    rw [((hc2.pow_right _).mul_right (hcp.pow_right _)).card_divisors_mul,
      ((h2p.pow_left _).pow_right _).card_divisors_mul,
      Nat.divisors_prime_pow Nat.prime_two, Nat.divisors_prime_pow hp,
      Finset.card_map, Finset.card_map, Finset.card_range, Finset.card_range]
  have hb := h k hk (by omega)
  rw [hdn, Nat.add_sub_cancel_left, hdc.card_divisors_mul, hdw] at hb
  have hq0 : q ≠ 0 := by rintro rfl; simp at hdn; omega
  have hw : w ≤ k+2 := by
    have h1 : 1 ≤ q.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hq0⟩
    exact (Nat.le_mul_of_pos_right w h1).trans hb
  have hw' : (a+8)*(b+2) ≤ 61 :=
    Nat.le_of_mul_le_mul_left (hw.trans hw0) hw1
  have ha : a < 23 := by nlinarith
  have hb' : b < 6 := by nlinarith
  have tab := List.all_eq_true.mp (List.all_eq_true.mp ht a (List.mem_range.mpr ha))
    b (List.mem_range.mpr hb')
  change (decide (k+2 < w) || (decide (d*120+k ≤ 1000000000000 ∧ k+2 < w*4) &&
      (decide (k+2 < w*3) ||
        (List.range 105).all fun t ↦ decide (¬105 ∣ d*t^2+k)))) = true at tab
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at tab
  obtain ⟨⟨hsz,h4⟩,h3⟩ := tab.resolve_left (Nat.not_lt.mpr hw)
  have hq : 120 < q := by
    by_contra! hbad
    have := Nat.mul_le_mul_left d hbad
    omega
  refine ⟨a,b,q,hq,?_,hdn⟩
  by_contra hbad
  obtain ⟨ht₁,ht₂ | ⟨t,ht₂⟩⟩ := card_of_composite (by omega) hbad
  · exact h4.not_ge ((Nat.mul_le_mul_left w ht₂).trans hb)
  · have ht := h3.resolve_left (Nat.not_lt.mpr ((Nat.mul_le_mul_left w ht₁).trans hb))
    have hno := of_decide_eq_true (List.all_eq_true.mp ht (t%105)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
    have hm : t % 105 ≡ t [MOD 105] := Nat.mod_mod _ _
    have hmn : d*(t%105)^2+k ≡ n [MOD 105] := by
      rw [hdn, ht₂, add_comm k]
      exact ((hm.pow 2).mul_left d).add_right k
    exact hno ((hmn.dvd_iff (dvd_refl _)).mpr ((by decide : 105 ∣ 360360).trans (h.dvd hn)))

/-- In the second 2-adic branch, the replacements for the shift 16 have
bounded small factors too. -/
theorem alternative (h : Fits n) (hn : 24 < n) (h16 : ¬16 ∣ n) :
    (∃ a b q : ℕ, 120 < q ∧ q.Prime ∧ n = 56 + (2^(a+7)*7^(b+1)) * q) ∨
    (∃ a b q : ℕ, 120 < q ∧ q.Prime ∧ n = 120 + 3 * (2^(a+7)*5^(b+1)) * q) := by
  have hl := Sieve.lower h hn
  have hd : 360360 ∣ n := h.dvd hn
  have h64 := h.mod64 hn h16
  clear h16
  have hm : n % 128 % 64 = 56 := by rw [Nat.mod_mod_of_dvd n (show 64 ∣ 128 by decide)]; exact h64
  have hor : n % 128 = 56 ∨ n % 128 = 120 := by
    have hs := Nat.mod_lt n (by decide : 0 < 128)
    generalize n % 128 = m at hs hm ⊢
    clear hd hl h64 hn
    omega
  rcases hor with h56|h120
  · left
    have hh : 56 ≡ n [MOD 128] := h56.symm
    have h7 : 7 ∣ n := (by decide : 7 ∣ 360360).trans hd
    obtain ⟨r,hr⟩ : 896 ∣ n - 56 :=
      (show Nat.Coprime 128 7 by decide).mul_dvd_of_dvd_of_dvd
        ((Nat.modEq_iff_dvd' ((by decide : 56 ≤ 1000000000000).trans hl.le)).mp hh) (Nat.dvd_sub h7 (by decide))
    clear hd h64 h56 h7 hm hh
    have h1 := h.extra hn (k := 56) (c := 1) (p := 7) (r := r)
      (by decide) (by
        rw [← mul_assoc]
        change n = 56 + 896*r
        rw [← hr, Nat.add_sub_of_le ((by decide : 56 ≤ 1000000000000).trans hl.le)]) (by simp)
    simpa only [one_mul] using h1
  · right
    have hh : 120 ≡ n [MOD 128] := h120.symm
    have h15 : 15 ∣ n := (by decide : 15 ∣ 360360).trans hd
    have h9 : 9 ∣ n := (by decide : 9 ∣ 360360).trans hd
    obtain ⟨r,hr⟩ : 1920 ∣ n - 120 :=
      (show Nat.Coprime 128 15 by decide).mul_dvd_of_dvd_of_dvd
        ((Nat.modEq_iff_dvd' ((by decide : 120 ≤ 1000000000000).trans hl.le)).mp hh) (Nat.dvd_sub h15 (by decide))
    clear hd h64 h120 h15 hm hh
    have hr3 : ¬ 3 ∣ r := by
      rintro ⟨t,rfl⟩
      have hm' : 9 ∣ 1920 * (3*t) := by
        rw [← mul_assoc]
        exact dvd_mul_of_dvd_left (by decide) t
      rw [← hr] at hm'
      have : 9 ∣ 120 := by
        rw [← Nat.sub_sub_self ((by decide : 120 ≤ 1000000000000).trans hl.le)]
        exact Nat.dvd_sub h9 hm'
      exact (by decide : ¬9 ∣ (120:ℕ)) this
    exact h.extra hn (k := 120) (c := 3) (p := 5) (r := r)
      (by decide) (by
        rw [← mul_assoc]
        change n = 120 + 1920*r
        rw [← hr, Nat.add_sub_of_le ((by decide : 120 ≤ 1000000000000).trans hl.le)]) (Nat.prime_three.coprime_iff_not_dvd.mpr hr3)

private theorem divides_at {k p r : ℕ} (h : Fits n) (hn : 24 < n)
    (hcase : (k,p,r) ∈ cases) (h16 : k = 16 → 16 ∣ n) :
    ∃ q > 120, Nat.Prime q ∧ q ∣ n - k := by
  have ts : cases.all (fun (i,j,l) ↦ decide (i ≤ 24 ∧ 0 < j ∧ i*j^l ≤ 512)) := by
    decide +kernel
  obtain ⟨hk,hp,hpr⟩ : k ≤ 24 ∧ 0 < p ∧ k*p^r ≤ 512 :=
    of_decide_eq_true (List.all_eq_true.mp ts _ hcase)
  obtain ⟨a,ha,q,hq,he⟩ := h.shape hn hcase h16
  refine ⟨q, ?_, hq, by rw [he, Nat.add_sub_cancel_left]; exact dvd_mul_left _ _⟩
  have hl := Sieve.lower h hn
  by_contra! hle
  have h1 := (Nat.mul_le_mul_left k (Nat.pow_le_pow_right hp ha.le)).trans hpr
  have := Nat.mul_le_mul h1 hle
  omega

/-- Fourteen separate shifts within the last 120 have prime divisors
above 120. In particular these divisors must be distinct. -/
theorem fourteen (h : Fits n) (hn : 24 < n) :
    ∃ K : Finset ℕ, K.card = 14 ∧ ∀ k ∈ K, 1 ≤ k ∧ k ≤ 120 ∧
      ∃ q > 120, Nat.Prime q ∧ q ∣ n - k := by
  have ex : ∃ k ∈ ([16,56,120] : List ℕ), ∃ q > 120, Nat.Prime q ∧ q ∣ n - k := by
    by_cases h16 : 16 ∣ n
    · exact ⟨16, by decide, h.divides_at hn (p := 2) (r := 5) (by decide) (fun _ ↦ h16)⟩
    rcases h.alternative hn h16 with ⟨a,b,q,hq,hp,he⟩|⟨a,b,q,hq,hp,he⟩
    · exact ⟨56, by decide, q, hq, hp, by rw [he, Nat.add_sub_cancel_left]; exact dvd_mul_left _ _⟩
    · exact ⟨120, by decide, q, hq, hp, by rw [he, Nat.add_sub_cancel_left]; exact dvd_mul_left _ _⟩
  obtain ⟨i,hi,hpi⟩ := ex
  have ht : 1 ≤ i ∧ i ≤ 120 ∧ (insert i shifts.toFinset).card = 14 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl|rfl <;> decide +kernel
  refine ⟨insert i shifts.toFinset,ht.2.2,?_⟩
  intro k hk
  rcases Finset.mem_insert.mp hk with rfl|hk
  · exact ⟨ht.1,ht.2.1,hpi⟩
  have ht1 : shifts.all (fun j ↦ cases.any (fun c ↦ c.1 == j)) := by decide +kernel
  obtain ⟨⟨l,p,r⟩,hc,hk'⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp ht1 k (List.mem_toFinset.mp hk))
  have hl : l = k := eq_of_beq hk'
  subst l
  have hk1 : k ∈ shifts := List.mem_toFinset.mp hk
  have ht2 := shift_spec k hk1
  have hk16 : k ≠ 16 := fun he ↦ (show 16 ∉ shifts by decide) (he ▸ hk1)
  exact ⟨ht2.1, ht2.2.1.trans (by decide), h.divides_at hn hc (fun he ↦ (hk16 he).elim)⟩

end Erdos647.Fits
