import Submission.Detector

/-!
# Separating frequencies by valuations

We take even moments of a symmetrized Laurent polynomial by extracting the
constant coefficient. In a term contributing to this coefficient, the minimum
of any prime valuation has to occur at least twice. This yields a form of
Chang's moment bound; Cauchy-Schwarz at dyadic exponents suffices throughout.
-/
open Finset Real AddMonoidAlgebra
noncomputable section
namespace Erdos52.Chang

abbrev W := AddMonoidAlgebra ℝ ℤ

def cc (f : W) := f.coeff 0

def Nonneg (f : W) := ∀ n, 0 ≤ f.coeff n
def Sym (f : W) := ∀ n, f.coeff (-n) = f.coeff n

variable {a b c : W}

lemma sum_eval {α : Type*} (s : Finset α) (f : α → W) (i : ℤ) :
    (∑ j ∈ s, f j).coeff i = ∑ j ∈ s, (f j).coeff i := by
  classical
  induction s using Finset.induction_on <;> simp [*]

lemma conv (f g : W) (n : ℤ) :
    (f*g).coeff n = ∑ j ∈ f.coeff.support, f.coeff j * g.coeff (n-j) := by
  rw [coeff_mul,Finsupp.sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [show ∀ k : ℤ, j+k=n ↔ n-j=k by intro; omega, Finsupp.sum_ite_eq]
  split
  · rfl
  · rename_i h
    rw [Finsupp.notMem_support_iff.mp h, mul_zero]

lemma Nonneg.cc (ha : Nonneg a) : 0 ≤ cc a := ha _

lemma Nonneg.add (ha : Nonneg a) (hb : Nonneg b) : Nonneg (a+b) := by
  intro n; simpa using add_nonneg (ha n) (hb n)

lemma Nonneg.mul (ha : Nonneg a) (hb : Nonneg b) : Nonneg (a*b) := by
  intro n; rw [conv]
  exact sum_nonneg fun i _ ↦ mul_nonneg (ha i) (hb _)

lemma Nonneg.pow (ha : Nonneg a) (q : ℕ) : Nonneg (a^q) := by
  induction q with
  | zero =>
    rw [pow_zero]; intro n; change 0 ≤ (single 0 (1:ℝ) : W).coeff n
    simp only [coeff_single,Finsupp.single_apply]; split <;> simp
  | succ q ih => rw [pow_succ]; exact ih.mul ha

lemma Sym.mul (ha : Sym a) (hb : Sym b) : Sym (a*b) := by
  intro n
  rw [conv,conv]
  refine sum_bij' (fun j _ ↦ -j) (fun j _ ↦ -j) ?_ ?_ (by simp) (by simp) ?_
  · simp [Finsupp.mem_support_iff,ha _]
  · simp [Finsupp.mem_support_iff,ha _]
  · intro i _; rw [ha,show -n-i = -(n- -i) by omega,hb]

lemma Sym.pow (ha : Sym a) (q : ℕ) : Sym (a^q) := by
  induction q with
  | zero =>
    rw [pow_zero]; intro n; change (single 0 (1:ℝ) : W).coeff (-n) = _
    change _ = (single 0 (1:ℝ) : W).coeff n
    simp only [coeff_single,Finsupp.single_apply,neg_eq_zero,eq_comm]
  | succ q ih => rw [pow_succ]; exact ih.mul ha

lemma cc_add (a b : W) : cc (a+b) = cc a + cc b := by simp [cc]

lemma dot {s : Finset ℤ} (hs : a.coeff.support ⊆ s) (hb : Sym b) :
    cc (a*b) = ∑ j ∈ s, a.coeff j * b.coeff j := by
  simp only [cc,conv,zero_sub,hb _]
  exact sum_subset hs (fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi,zero_mul])

lemma cauchy (ha : Sym a) (hb : Sym b) : cc (a*b)^2 ≤ cc (a^2) * cc (b^2) := by
  classical
  let s := a.coeff.support ∪ b.coeff.support
  have ha' : a.coeff.support ⊆ s := subset_union_left
  have hb' : b.coeff.support ⊆ s := subset_union_right
  rw [sq a, sq b, dot ha' hb,dot ha' ha,dot hb' hb]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq s a.coeff b.coeff

/-- The mixed moment estimate with all but one of the factors equal. -/
lemma mixed (ha : Sym a) (hb : Sym b) (na : Nonneg a) (nb : Nonneg b) (k : ℕ) :
    let q := 2^k
    cc (a^2 * b^(2*q-2)) ^ q ≤ cc (a^(2*q)) * cc (b^(2*q))^(q-1) := by
  dsimp only
  induction k generalizing a b with
  | zero => norm_num
  | succ k ih =>
    let q := 2^k
    have hq : 1 ≤ q := Nat.one_le_two_pow
    rw [pow_succ 2 k]
    change cc (a^2 * b^(2*(q*2)-2)) ^ (q*2) ≤ _
    have h₁ : cc (a^2 * b^(2*(q*2)-2)) ^ 2 ≤
        cc ((a^2)^2 * (b^2)^(2*q-2)) * cc (b^(2*(q*2))) := by
      have h := cauchy ((ha.pow 2).mul (hb.pow (2*q-2))) (hb.pow (2*q))
      rw [mul_assoc, ← pow_add,mul_pow, ← pow_mul b (2*q-2), ← pow_mul b (2*q),
        show 2*q-2+2*q=2*(q*2)-2 by omega,
        show (2*q-2)*2=2*(2*q-2) by omega, pow_mul b 2 (2*q-2),
        show 2*q*2=2*(q*2) by omega] at h
      exact h
    rw [show ∀ c : ℝ, c ^ (q*2) = (c^2)^q by intro; rw [mul_comm, pow_mul]]
    refine (pow_le_pow_left₀ (sq_nonneg _) h₁ q).trans ?_
    rw [mul_pow]
    have h₂ := ih (ha.pow 2) (hb.pow 2) (na.pow 2) (nb.pow 2)
    refine (mul_le_mul_of_nonneg_right h₂ (pow_nonneg ((nb.pow _).cc) _)).trans_eq ?_
    change cc ((a^2)^(2*q)) * cc ((b^2)^(2*q))^(q-1) * _ = _
    rw [mul_assoc, ← pow_mul,← pow_mul,show 2*(2*q)=2*(q*2) by omega,
      ← pow_add,show q-1+q=q*2-1 by omega]

lemma first (ha : Nonneg a) (hb : Nonneg b) (hc : Nonneg c) (k : ℕ) :
    cc (c*(a+b)^k) ≤ cc (c*a^k) + k * cc (c*b*(a+b)^(k-1)) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (a+b), pow_succ' a, ← mul_assoc, mul_add, add_mul,cc_add,
      Nat.succ_sub_one, Nat.cast_succ, ← mul_assoc c a]
    rcases k with _ | k
    · simp
    have hl := ih (hc.mul ha)
    rw [Nat.succ_sub_one] at hl
    have h : cc (c*a*b*(a+b)^k) ≤ cc (c*b*(a+b)^(k+1)) := by
      rw [show c*b*(a+b)^(k+1) = c*a*b*(a+b)^k+c*b*b*(a+b)^k by ring,cc_add]
      exact le_add_of_nonneg_right ((((hc.mul hb).mul hb).mul ((ha.add hb).pow k)).cc)
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (k+1))]

lemma second (ha : Nonneg a) (hb : Nonneg b) (hc : Nonneg c) (k : ℕ) :
    cc (c*(a+b)^(k+2)) ≤ cc (c*a^(k+2)) + ((k:ℝ)+2) * cc (c*b*a^(k+1)) +
      ((k:ℝ)+2)^2 * cc (c*b^2*(a+b)^k) := by
  induction k generalizing c with
  | zero =>
    rw [show c*(a+b)^(0+2) = c*a^2+c*b*a+c*b*a+c*b^2 by ring,
      cc_add,cc_add,cc_add]
    norm_num
    linarith [(hc.mul (hb.pow 2)).cc]
  | succ k ih =>
    have he : c*(a+b)^(k+1+2) = c*a*(a+b)^(k+2)+c*b*(a+b)^(k+2) := by
      rw [show k+1+2=k+2+1 from by omega,pow_succ' (a+b)]
      ring
    rw [he,cc_add]
    have h := first ha hb (hc.mul hb) (k+2)
    rw [show k+2-1=k+1 by omega,show c*b*b=c*b^2 by ring] at h
    have h₁ : cc (c*a*b^2*(a+b)^k) ≤ cc (c*b^2*(a+b)^(k+1)) := by
      rw [show c*b^2*(a+b)^(k+1)=c*a*b^2*(a+b)^k+c*b^3*(a+b)^k by ring,cc_add]
      exact le_add_of_nonneg_right (((hc.mul (hb.pow _)).mul ((ha.add hb).pow k)).cc)
    have h₂ := ih (hc.mul ha)
    rw [show c*a*a^(k+2)=c*a^(k+1+2) by ring,show c*a*b*a^(k+1)=c*b*a^(k+1+1) by ring] at h₂
    push_cast at *
    have nn := ((hc.mul (hb.pow 2)).mul ((ha.add hb).pow (k+1))).cc
    linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg ((k:ℝ)+2)),
      mul_nonneg (Nat.cast_nonneg k) nn]

lemma absorb {E F G C L x y : ℝ} {q : ℕ} (hq : 0 < q) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hx : 0 ≤ x) (hy : 0 < y) (hF : F ≤ (C*L*x)^q)
    (hs : E ≤ F + C*G) (hg : G^q ≤ (L*y)^q * E^(q-1)) : E ≤ (C*L*(x+y))^q := by
  by_contra! he
  have hE : 0 < E := lt_of_le_of_lt (by positivity) he
  have hq' : q-1+1 = q := by omega
  have h₁ : (x+y) * F ≤ x * E := by
    apply le_trans (mul_le_mul_of_nonneg_left hF (by positivity))
    apply le_trans _ (mul_le_mul_of_nonneg_left he.le hx)
    rw [mul_pow _ x, mul_pow _ (x+y)]
    have hp : x^(q-1) ≤ (x+y)^(q-1) := by gcongr; linarith
    rw [show x^q=x^(q-1)*x by rw [← pow_succ,hq'],
      show (x+y)^q=(x+y)^(q-1)*(x+y) by rw [← pow_succ,hq']]
    convert mul_le_mul_of_nonneg_left hp (show 0 ≤ (C*L)^q*x*(x+y) by positivity) using 1 <;> ring
  have h₂ : (x+y) * (C*G) < y * E := by
    by_contra! h
    have ha := pow_le_pow_left₀ (by positivity) h q
    rw [← mul_assoc, mul_pow _ G] at ha
    refine (not_lt.mpr (ha.trans (mul_le_mul_of_nonneg_left hg
      (pow_nonneg (by positivity) _)))) ?_
    have hh := mul_lt_mul_of_pos_right he (show 0 < y^q * E^(q-1) by positivity)
    rw [show ((x+y)*C)^q*((L*y)^q*E^(q-1))=
        (C*L*(x+y))^q*(y^q*E^(q-1)) by simp only [mul_pow]; ring]
    rw [show E*(y^q*E^(q-1))=(y*E)^q by
      rw [mul_pow y E,← hq',pow_succ E, hq']; ring] at hh
    exact hh
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ x+y by positivity)]

def wave (i : ℤ) : W := single i 1 + single (-i) 1

def poly (D : Finset ℤ) : W := ∑ d ∈ D, wave d

lemma wave_eval (d n : ℤ) :
    (wave d).coeff n = (if d=n then 1 else 0) + (if -d=n then 1 else 0) := by
  simp only [wave, coeff_add,Finsupp.add_apply,coeff_single,Finsupp.single_apply]

lemma nice (D : Finset ℤ) : Nonneg (poly D) := by
  intro n; rw [poly,sum_eval]
  refine sum_nonneg fun d _ ↦ ?_
  rw [wave_eval]; split_ifs <;> norm_num

lemma even (D : Finset ℤ) : Sym (poly D) := by
  intro n; rw [poly,sum_eval,sum_eval]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [wave_eval,wave_eval,add_comm]; simp only [neg_neg,neg_eq_iff_eq_neg]

lemma support (D : Finset ℤ) {n : ℤ} (h : (poly D).coeff n ≠ 0) : n ∈ D ∨ -n ∈ D := by
  by_contra! he
  apply h
  rw [poly,sum_eval]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [wave_eval,if_neg (fun h : i=n ↦ he.1 (h ▸ hi)),
    if_neg (fun h : -i=n ↦ he.2 ((neg_eq_iff_eq_neg.mp h) ▸ hi)),add_zero]

lemma div_pow {d : ℤ} {D : Finset ℤ} (hd : ∀ i ∈ D, d ∣ i) (q : ℕ) (n : ℤ)
    (hn : ((poly D)^q).coeff n ≠ 0) : d ∣ n := by
  induction q generalizing n with
  | zero =>
    rw [pow_zero] at hn
    change (single 0 (1:ℝ) : W).coeff n ≠ 0 at hn
    rw [coeff_single,Finsupp.single_apply] at hn
    split at hn
    · subst n; exact dvd_zero _
    · contradiction
  | succ q ih =>
    rw [pow_succ' (poly D), conv] at hn
    obtain ⟨i,hi,h⟩ := exists_ne_zero_of_sum_ne_zero hn
    have h₁ : d ∣ i := by
      rcases support D (Finsupp.mem_support_iff.mp hi) with h|h
      · exact hd _ h
      · exact dvd_neg.mp (hd _ h)
    simpa using dvd_add (ih _ (right_ne_zero_of_mul h)) h₁

lemma vanish {d : ℤ} {A B : Finset ℤ} (ha : ∀ i ∈ A, d ∣ i) (hb : ∀ i ∈ B, ¬d ∣ i)
    (q : ℕ) : cc (poly B * poly A^q) = 0 := by
  rw [cc,conv]
  refine sum_eq_zero fun i hi ↦ ?_
  by_contra h
  have hh : d ∣ i := by simpa using div_pow ha q _ (right_ne_zero_of_mul h)
  rcases support B (Finsupp.mem_support_iff.mp hi) with h|h
  · exact hb _ h hh
  · exact hb _ h (dvd_neg.mpr hh)

lemma increment {d : ℤ} {A B : Finset ℤ} (ha : ∀ i ∈ A, d ∣ i) (hb : ∀ i ∈ B, ¬d ∣ i)
    {q : ℕ} (hq : 0 < q) :
    cc ((poly A+poly B)^(2*q)) ≤ cc (poly A^(2*q)) + (2*(q:ℝ))^2 *
      cc (poly B^2 * (poly A+poly B)^(2*q-2)) := by
  have ho : Nonneg 1 := by simpa using ((nice A).pow 0)
  have h := second (nice A) (nice B) ho (2*q-2)
  have he : ((↑(2*q-2):ℝ)+2) = 2*q := by exact_mod_cast (show 2*q-2+2=2*q by omega)
  simpa only [one_mul,show 2*q-2+2=2*q by omega,he,vanish ha hb,mul_zero,add_zero] using h

lemma shift (i : ℤ) (r : ℝ) (b : W) (j : ℤ) :
    (single i r * b).coeff j = r * b.coeff (j-i) := by
  rw [conv]
  by_cases h : r=0
  · simp [h]
  simp only [coeff_single,Finsupp.support_single _ h,sum_singleton,Finsupp.single_eq_same]

lemma trivial_bound (D : Finset ℤ) (q : ℕ) (i : ℤ) :
    (poly D ^ q).coeff i ≤ (2*(D.card:ℝ))^q := by
  induction q generalizing i with
  | zero =>
    rw [pow_zero,pow_zero]; change (single 0 (1:ℝ) : W).coeff i ≤ _
    rw [coeff_single,Finsupp.single_apply]; split <;> norm_num
  | succ q ih =>
    rw [pow_succ' (poly D), poly,sum_mul,sum_eval]
    apply le_trans (b := ∑ _ ∈ D, ((2*(D.card:ℝ))^q + (2*(D.card:ℝ))^q))
    · refine sum_le_sum fun d _ ↦ ?_
      rw [wave,add_mul,coeff_add,Finsupp.add_apply,shift,shift,one_mul,one_mul]
      exact add_le_add (ih _) (ih _)
    · rw [sum_const,nsmul_eq_mul,pow_succ]; exact le_of_eq (by ring)

/-- Growth of the even moment on peeling one prime from the list of queries. -/
lemma peel (D : Finset ℤ) (k : ℕ) (p : ℕ) (hp : p.Prime)
    (hz : ∀ d ∈ D, d ≠ 0) {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ B ⊆ D, ∀ v : ℕ, (∀ b ∈ B, padicValInt p b = v) →
      cc (poly B^(2*2^k)) ≤ (L*B.card)^(2^k)) :
    cc (poly D^(2*2^k)) ≤ ((2*(2:ℝ)^k)^2 * L * D.card)^(2^k) := by
  have : Fact p.Prime := ⟨hp⟩
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl|hd
    · simp [poly,zero_pow,cc]
    obtain ⟨d,hd,hm⟩ := exists_min_image D (padicValInt p) hd
    let u i := padicValInt p i = padicValInt p d
    let B := D.filter u
    let A := D.filter fun i ↦ ¬ u i
    have ha : A ⊂ D := ⟨filter_subset ..,fun h ↦ (mem_filter.mp (h hd)).2 rfl⟩
    have hb : B.Nonempty := ⟨d,mem_filter.mpr ⟨hd,rfl⟩⟩
    have hb' : 0 < (B.card:ℝ) := by exact_mod_cast hb.card_pos
    have hv := h B (filter_subset ..) (padicValInt p d) (fun _ hi ↦ (mem_filter.mp hi).2)
    have hw := ih A ha (fun a ha' ↦ hz a (ha.1 ha'))
      (fun _ hc ↦ h _ (hc.trans ha.1))
    have he : poly D = poly A + poly B := by
      unfold poly
      rw [add_comm]; exact (sum_filter_add_sum_filter_not D u wave).symm
    have hcard : (D.card:ℝ) = A.card + (B.card:ℝ) := by
      rw [add_comm]; exact_mod_cast (card_filter_add_card_filter_not (s := D) u).symm
    let m : ℤ := (p:ℤ)^(padicValInt p d + 1)
    have h₁ : ∀ i ∈ A, m ∣ i := by
      intro i hi
      obtain ⟨hi,hh⟩ := mem_filter.mp hi
      exact (padicValInt_dvd_iff _ i).mpr (.inr (lt_of_le_of_ne (hm _ hi) (Ne.symm hh)))
    have h₂ : ∀ i ∈ B, ¬m ∣ i := by
      intro i hi he
      obtain ⟨hi,hh⟩ := mem_filter.mp hi
      have hs := ((padicValInt_dvd_iff _ i).mp he).resolve_left (hz i hi)
      exact (Nat.not_succ_le_self _) (show padicValInt p d + 1 ≤ padicValInt p d from hs.trans (le_of_eq hh))
    have h₃ := mixed (even B) (even D) (nice B) (nice D) k
    rw [hcard]
    refine absorb (by positivity) (by positivity) hl (by positivity) hb' hw
      (G := cc (poly B^2 * (poly D)^(2*2^k-2))) ?_ ?_
    · rw [he]
      convert increment h₁ h₂ (q := 2^k) (by positivity) using 1
      push_cast; rfl
    · exact h₃.trans (mul_le_mul_of_nonneg_right hv (pow_nonneg (((nice D).pow _).cc) _))

/-- A set of nonzero integers separated by `P` has bounded even moments. -/
theorem moment (D : Finset ℤ) (k : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (hz : ∀ d ∈ D, d ≠ 0)
    (h : ∀ d ∈ D, ∀ e ∈ D, (∀ p ∈ P, padicValInt p d = padicValInt p e) → d = e) :
    cc (poly D^(2*2^k)) ≤ (((2*(2:ℝ)^k)^2)^P.card * 4 * D.card)^(2^k) := by
  induction P using Finset.induction_on generalizing D with
  | empty =>
    have hc : (D.card:ℝ) ≤ 1 := by
      exact_mod_cast card_le_one.mpr
        (fun d hd e he ↦ h d hd e he (by simp))
    refine (trivial_bound D (2*2^k) 0).trans ?_
    rw [pow_mul,card_empty,pow_zero,one_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [Nat.cast_nonneg (α := ℝ) D.card]) _
  | @insert p P hnp ih =>
    rw [card_insert_of_notMem hnp,pow_succ',mul_assoc _ _ 4]
    apply peel D k p (hp p (mem_insert_self ..)) hz (by positivity)
    intro B hb v he
    apply ih B (fun _ ha ↦ hp _ (mem_insert_of_mem ha)) (fun _ ha ↦ hz _ (hb ha))
    intro d hd e ha h₁
    apply h d (hb hd) e (hb ha)
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact (he d hd).trans (he e ha).symm
    · exact h₁ _ hq

section
variable {T : Finset ℤ} {w : ℤ → ℝ}

def noise (T : Finset ℤ) (w : ℤ → ℝ) : W :=
  ∑ i ∈ T, (single i (w i) + single (-i) (w i))

lemma eval_noise (h : Weight T w) (n : ℤ) :
    (noise T w).coeff n = w n + w (-n) := by
  simp only [noise, sum_eval,coeff_add,Finsupp.add_apply,coeff_single,Finsupp.single_apply,
    neg_eq_iff_eq_neg, sum_add_distrib, sum_ite_eq']
  congr 1 <;> split <;> first | rfl | exact (h.supp _ (by assumption)).symm

lemma even_noise (h : Weight T w) : Sym (noise T w) := by
  intro n; rw [eval_noise h,eval_noise h,neg_neg,add_comm]

lemma nice_noise (h : Weight T w) : Nonneg (noise T w) := by
  intro n; rw [eval_noise h]; exact add_nonneg (h.pos _) (h.pos _)

lemma noise_mul (T : Finset ℤ) (w : ℤ → ℝ) (b : W) (j : ℤ) :
    (noise T w * b).coeff j = ∑ i ∈ T, (w i * b.coeff (j-i) + w i * b.coeff (j+i)) := by
  rw [noise,sum_mul,sum_eval]
  exact sum_congr rfl fun i _ ↦ by rw [add_mul,coeff_add,Finsupp.add_apply,shift,shift,sub_neg_eq_add]

lemma sq_bound (s t : Finset ℤ) (f : ℤ → ℝ) (h : ∀ i, i ∉ t → f i = 0) :
    ∑ i ∈ s, f i^2 ≤ ∑ i ∈ t, f i^2 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (show s ⊆ s ∪ t from subset_union_left)
    (fun _ _ _ ↦ sq_nonneg _)) ?_
  exact le_of_eq (sum_subset subset_union_right (fun i _ hi ↦ by rw [h _ hi]; simp)).symm

lemma mass_noise (h : Weight T w) : cc (noise T w ^ 2) ≤ 4 := by
  classical
  have h₁ : ∑ i ∈ T, w (-i)^2 ≤ 1 := by
    rw [← h.norm,← sum_image (f := fun i : ℤ ↦ w i ^ 2) (show Set.InjOn (fun j : ℤ ↦ -j) ↑T from neg_injective.injOn)]
    exact sq_bound _ _ w h.supp
  rw [cc,sq,noise_mul]
  apply le_trans (b := ∑ i ∈ T, (3*w i^2 + w (-i)^2))
  · refine sum_le_sum fun i _ ↦ ?_
    rw [zero_sub,zero_add,eval_noise h,eval_noise h,neg_neg]
    nlinarith [sq_nonneg (w i - w (-i))]
  · rw [sum_add_distrib,← mul_sum,h.norm]; linarith

lemma coefficient (h : Weight T w) (j : ℤ) :
    affinity T w j ≤ (noise T w ^ 2).coeff j := by
  rw [sq,noise_mul,affinity]
  refine sum_le_sum fun i _ ↦ ?_
  rw [eval_noise h,eval_noise h,add_comm i j]
  exact le_add_of_nonneg_of_le (mul_nonneg (h.pos _)
    (add_nonneg (h.pos _) (h.pos _))) (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (h.pos _)) (h.pos _))

lemma affinity_sum (h : Weight T w) (D : Finset ℤ) :
    ∑ d ∈ D, affinity T w d ≤ cc (poly D * noise T w ^ 2) := by
  rw [cc,poly,sum_mul,sum_eval]
  refine sum_le_sum fun d _ ↦ ?_
  rw [wave,add_mul,coeff_add,Finsupp.add_apply,shift,shift,one_mul,one_mul,zero_sub,zero_sub,neg_neg]
  exact le_add_of_nonneg_of_le (((nice_noise h).pow 2) _) (coefficient h d)

lemma test (h : Weight T w) (ha : ∀ i, a.coeff i ≤ cc a) :
    cc (a * noise T w ^ 2) ≤ cc a * (4 * T.card) := by
  have hn : 0 ≤ cc a := by
    obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset a.coeff.support
    simpa [Finsupp.notMem_support_iff.mp hi] using ha i
  let s := ∑ i ∈ T, w i
  have hs : s^2 ≤ T.card := by
    simpa [h.norm, s] using sum_mul_sq_le_sq_mul_sq T w (fun _ ↦ (1:ℝ))
  have hb : ∀ j, (noise T w * a).coeff j ≤ 2 * cc a * s := by
    intro j; rw [noise_mul]
    calc
      _ ≤ ∑ i ∈ T, 2 * cc a * w i := sum_le_sum fun i _ ↦ by
        linarith [mul_le_mul_of_nonneg_left (ha (j-i)) (h.pos i),
          mul_le_mul_of_nonneg_left (ha (j+i)) (h.pos i)]
      _ = _ := by rw [← mul_sum]
  rw [cc,show a*noise T w^2 = noise T w*(noise T w*a) by ring,noise_mul]
  calc
    _ ≤ ∑ i ∈ T, 4 * cc a * s * w i := sum_le_sum fun i _ ↦ by
      linarith [mul_le_mul_of_nonneg_left (hb (0-i)) (h.pos i),
        mul_le_mul_of_nonneg_left (hb (0+i)) (h.pos i)]
    _ = 4 * cc a * s ^ 2 := by rw [← mul_sum,sq,mul_assoc]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hs hn]
end

lemma max_coeff (ha : Sym a) (i : ℤ) : (a^2).coeff i ≤ cc (a^2) := by
  have hs : ∑ j ∈ a.coeff.support, a.coeff (i-j)^2 ≤ ∑ j ∈ a.coeff.support, a.coeff j^2 := by
    rw [← sum_image (f := fun j : ℤ ↦ a.coeff j ^ 2) (show Set.InjOn (fun j : ℤ ↦ i-j) ↑a.coeff.support from fun _ _ _ _ h ↦ by dsimp at h; omega)]
    exact sq_bound _ _ _ (fun _ hi ↦ Finsupp.notMem_support_iff.mp hi)
  rw [sq,conv,dot (Subset.refl _) ha]
  have hh := sum_le_sum (s := a.coeff.support) (fun j _ ↦
    show 2*(a.coeff j*a.coeff (i-j)) ≤ a.coeff j ^ 2 + a.coeff (i-j)^2 by
      nlinarith [sq_nonneg (a.coeff j-a.coeff (i-j))])
  rw [sum_add_distrib,← mul_sum] at hh
  simp only [← sq]; linarith

lemma amplify (ha : Sym a) (hb : Sym b) (na : Nonneg a) (nb : Nonneg b) (k : ℕ) :
    cc (a*b^2)^(2^k) ≤ cc (a^(2^k)*b^2) * cc (b^2)^(2^k-1) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have h : cc (a*b^2)^2 ≤ cc (a^2*b^2) * cc (b^2) := by
      simpa only [mul_pow,mul_assoc,← sq b] using cauchy (ha.mul hb) hb
    rw [pow_succ' 2 k, pow_mul, pow_mul a 2]
    refine (pow_le_pow_left₀ (sq_nonneg _) h _).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right (ih (ha.pow 2) (na.pow 2))
      (pow_nonneg (nb.pow 2).cc _)).trans_eq ?_
    have hq : 1 ≤ 2^k := Nat.one_le_two_pow
    rw [mul_assoc,← pow_add,show 2^k-1+2^k=2*2^k-1 by omega]

lemma combine {X C R N t : ℝ} {q : ℕ} (hq : 1 ≤ q) (hx : 0 < X)
    (hc : 0 ≤ C) (_hr : 0 ≤ R) (hn : 0 ≤ N)
    (h : (X*t)^(2*q) ≤ (C*4*X)^q * (4*R)*4^(2*q-1)) (hl : R ≤ N^q) :
    X*t^2 ≤ 64*C*N := by
  apply le_of_mul_le_mul_left _ hx
  apply le_of_pow_le_pow_left₀ (by omega) (by positivity) (n := q)
  calc
    _ = (X*t)^(2*q) := by rw [pow_mul]; ring
    _ ≤ _ := h
    _ ≤ (C*4*X)^q * (4*N^q)*4^(2*q-1) := by gcongr
    _ = _ := by
      rw [show (C*4*X)^q*(4*N^q)*(4:ℝ)^(2*q-1) =
        ((C*4*X)^q*N^q)*(4*(4:ℝ)^(2*q-1)) by ring,
        ← pow_succ',show 2*q-1+1=2*q by omega, pow_mul, ← mul_pow,← mul_pow]
      congr 1; ring

/-- Only few different patterns of valuations can occur at large correlations. -/
theorem large_of_moment {D T : Finset ℤ} {w : ℤ → ℝ} (hw : Weight T w) (k : ℕ)
    (n : ℕ) (hm : cc (poly D^(2*2^k)) ≤ (((2*(2:ℝ)^k)^2)^n * 4 * D.card)^(2^k))
    {t N : ℝ} (ht : 0 ≤ t) (ha : ∀ d ∈ D, t ≤ affinity T w d) (hn : 0 ≤ N)
    (hc : (T.card:ℝ) ≤ N^(2^k)) :
    (D.card:ℝ) * t^2 ≤ 64 * ((2*(2:ℝ)^k)^2)^n * N := by
  rcases D.eq_empty_or_nonempty with rfl|hd
  · simp only [card_empty,Nat.cast_zero,zero_mul]; positivity
  refine combine Nat.one_le_two_pow (by exact_mod_cast hd.card_pos) (by positivity)
    (by positivity) hn ?_ hc
  let g := noise T w
  have hg : 0 ≤ cc (g^2) := ((nice_noise hw).pow 2).cc
  have h₁ : D.card*t ≤ cc (poly D * g ^ 2) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum ha).trans (affinity_sum hw D)
  have h₂ : ∀ i, (poly D ^ (2*2^k)).coeff i ≤ cc (poly D ^ (2*2^k)) := by
    rw [mul_comm 2, pow_mul]
    exact max_coeff ((even D).pow _)
  refine (pow_le_pow_left₀ (by positivity) h₁ _).trans ?_
  have h₃ := amplify (even D) (even_noise hw) (nice D) (nice_noise hw) (k+1)
  rw [pow_succ' 2 k] at h₃
  refine h₃.trans (mul_le_mul ?_ (pow_le_pow_left₀ hg (mass_noise hw) _)
    (pow_nonneg hg _) (by positivity))
  exact (test hw h₂).trans (mul_le_mul_of_nonneg_right hm (by positivity))

theorem large {D T : Finset ℤ} {w : ℤ → ℝ} (hw : Weight T w) (k : ℕ)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hz : ∀ d ∈ D, d ≠ 0)
    (h : ∀ d ∈ D, ∀ e ∈ D, (∀ p ∈ P, padicValInt p d = padicValInt p e) → d = e)
    {t N : ℝ} (ht : 0 ≤ t) (ha : ∀ d ∈ D, t ≤ affinity T w d) (hn : 0 ≤ N)
    (hc : (T.card:ℝ) ≤ N^(2^k)) :
    (D.card:ℝ) * t^2 ≤ 64 * ((2*(2:ℝ)^k)^2)^P.card * N :=
  large_of_moment hw k P.card (moment D k P hp hz h) ht ha hn hc

end Erdos52.Chang
