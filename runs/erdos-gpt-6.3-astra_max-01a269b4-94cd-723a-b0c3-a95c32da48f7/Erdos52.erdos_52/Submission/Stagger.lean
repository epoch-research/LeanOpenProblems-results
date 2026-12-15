import Submission.Projection

/-!
# Staggered residue decoding

For the map `(x,y) ↦ r w x + y`, record the residues of the inputs modulo
`a` and `a*w`, respectively. There are two possible ways of progressing
one prime at a time:

* multiply `a` by `p`, exposing the two next digits in parallel;
* multiply `w` by `p`, shifting the alignment and exposing a single digit for free.

The choice between these two alignments makes it possible to avoid *all*
steps where both digits have high conditional entropy, with a charge against
the total entropy for each prime used.
-/

open Finset Real Erdos52.Fiber

noncomputable section

namespace Erdos52.Stagger

abbrev XY := ℤ × ℤ

def res (a x : ℤ) := x % a

def digits (a w : ℤ) := both (res a) (res (a*w))

def proj (w r : ℤ) (x : XY) := r*w*x.1 + x.2

/-- `p` is a prime at which the parameters give distinct nonzero slopes. -/
structure Useful (R : Finset ℤ) (p : ℤ) : Prop where
  large : 1 < p
  prime : Prime p
  unit : ∀ r ∈ R, ¬p ∣ r
  sep : ∀ r ∈ R, ∀ s ∈ R, p ∣ r - s → r = s

variable {R A B : Finset ℤ} {a w k r s p : ℤ} {x y z : XY}

lemma res_eq {u v : ℤ} : res a u = res a v ↔ a ∣ v - u := Int.modEq_iff_dvd

lemma res_le {u v : ℤ} (h : res (a*p) u = res (a*p) v) : res a u = res a v :=
  Int.ModEq.of_dvd (dvd_mul_right _ _) h

lemma digs_le (h : digits (a*p) w x = digits (a*p) w y) : digits a w x = digits a w y := by
  change both _ _ _ = both _ _ _ at h
  unfold both at h
  rw [show a*p*w = a*w*p by ring] at h
  exact Prod.ext (res_le (Prod.mk.inj h).1) (res_le (Prod.mk.inj h).2)

lemma digs_shift (h : digits a (w*p) x = digits a (w*p) y) : digits a w x = digits a w y := by
  unfold digits both at h
  rw [← mul_assoc] at h
  exact Prod.ext (Prod.mk.inj h).1 (res_le (Prod.mk.inj h).2)

lemma slope_dvd {u v : ℤ} (hp : Prime p) (ha : a ≠ 0) (hu : ¬p ∣ u) (hv : a ∣ v) :
    a*p ∣ v*u ↔ a*p ∣ v := by
  obtain ⟨t,rfl⟩ := hv
  rw [mul_assoc, mul_dvd_mul_iff_left ha, mul_dvd_mul_iff_left ha]
  exact ⟨fun h ↦ (hp.dvd_or_dvd h).resolve_right hu, fun h ↦ dvd_mul_of_dvd_left h _⟩

lemma parallel (hp : Useful R p) (ha : a ≠ 0) (hw : w ≠ 0) (hk : ¬p ∣ k) (hr : r ∈ R)
    (hx : res a x.1 = res a y.1) (he : proj (w*k) r x = proj (w*k) r y) :
    res (a*p) x.1 = res (a*p) y.1 ↔ res (a*p*w) x.2 = res (a*p*w) y.2 := by
  have e : y.2 - x.2 = -((y.1-x.1)*(r*k)*w) := by unfold proj at he; linear_combination -he
  rw [res_eq, res_eq, e, dvd_neg, mul_dvd_mul_iff_right hw]
  have hu : ¬p ∣ r*k := fun h ↦ hk ((hp.prime.dvd_or_dvd h).resolve_left (hp.unit _ hr))
  exact (slope_dvd hp.prime ha hu (res_eq.mp hx)).symm

lemma collide (hp : Useful R p) (ha : a ≠ 0) (hw : w ≠ 0) (hk : ¬p ∣ k)
    (hr : r ∈ R) (hs : s ∈ R) (hx : res a x.1 = res a y.1)
    (he : proj (w*k) r x = proj (w*k) r y) (he' : proj (w*k) s x = proj (w*k) s z)
    (hyz : digits (a*p) w y = digits (a*p) w z)
    (hne : digits (a*p) w y ≠ digits (a*p) w x) : r = s := by
  by_contra h
  have hu : ¬p ∣ (r-s)*k := fun e ↦ hk ((hp.prime.dvd_or_dvd e).resolve_left
    (fun d ↦ h (hp.sep _ hr _ hs d)))
  have h₁ := res_eq.mp (show res (a*p) y.1 = res (a*p) z.1 from congrArg Prod.fst hyz)
  have h₂ := res_eq.mp (show res (a*p*w) y.2 = res (a*p*w) z.2 from congrArg Prod.snd hyz)
  have h₃ : a*p*w ∣ (y.1-x.1)*((r-s)*k)*w := by
    have e : (y.1-x.1)*((r-s)*k)*w = (z.1-y.1)*w*(s*k) + (z.2-y.2) := by
      unfold proj at he he'
      linear_combination he' - he
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left (mul_dvd_mul h₁ (dvd_refl _)) _) h₂
  have h₄ := (slope_dvd hp.prime ha hu (res_eq.mp hx)).mp ((mul_dvd_mul_iff_right hw).mp h₃)
  apply hne
  exact (Prod.ext (res_eq.mpr h₄) ((parallel hp ha hw hk hr hx he).mp (res_eq.mpr h₄))).symm

theorem pencil (hp : Useful R p) (ha : a ≠ 0) (hw : w ≠ 0) (hk : ¬p ∣ k)
    (A B : Finset ℤ) (i j : ℤ) :
    Pencil R (A.filter fun x ↦ res a x = i) (B.filter fun y ↦ res (a*w) y = j)
      (res (a*p)) (res (a*p*w)) (proj (w*k)) where
  equiv _ hr _ hx _ hy := parallel hp ha hw hk hr
    ((mem_filter.mp (mem_product.mp hx).1).2.trans (mem_filter.mp (mem_product.mp hy).1).2.symm)
  unique _ hr _ hs _ hx _ hy _ _ := collide hp ha hw hk hr hs
    ((mem_filter.mp (mem_product.mp hx).1).2.trans (mem_filter.mp (mem_product.mp hy).1).2.symm)

variable {δ T : ℝ} {D : Finset XY} {F : ℤ → XY → ℤ} {d e : XY → XY}

/-- A certificate that at most a fraction `δ` of the information in `d`
is lost when it is estimated from `F r` with `r` uniform on `R`. -/
def Cert (D : Finset XY) (R : Finset ℤ) (δ : ℝ) (F : ℤ → XY → ℤ) (d : XY → XY) :=
  ∑ r ∈ R, gain D (F r) d ≤ δ * R.card * info D d

lemma Cert.start (D : Finset XY) (R : Finset ℤ) (δ : ℝ) (F : ℤ → XY → ℤ) :
    Cert D R δ F (digits 1 1) := by
  have he : digits 1 1 = fun _ ↦ ((0,0) : XY) := by funext; simp [digits, both, res]
  rw [Cert, he, info_const]
  apply le_trans (b := ∑ _ ∈ R, (0:ℝ)) _ (by simp)
  refine sum_le_sum fun r _ ↦ ?_
  rw [gain_eq, sub_nonpos]
  apply info_mono; simp [pair]

lemma Cert.step (h : Cert D R δ F d) (he : ∀ {x y}, e x = e y → d x = d y)
    (hl : ∑ r ∈ R, gain D (pair d (F r)) e ≤ δ * R.card * gain D d e) :
    Cert D R δ F e := by
  have hg : gain D d e = info D e - info D d := gain_refine fun _ _ _ _ ↦ he
  have hc (r : ℤ) : gain D (F r) e = gain D (F r) d + gain D (pair d (F r)) e := by
    have h₁ : info D (pair d (F r)) = info D (pair (F r) d) := by
      apply info_congr; simp [pair, and_comm]
    have h₂ : info D (pair (pair d (F r)) e) = info D (pair (F r) e) := by
      apply info_congr
      simp only [pair, Prod.mk.injEq]
      exact fun _ _ _ _ ↦ ⟨fun t ↦ ⟨t.1.2,t.2⟩, fun t ↦ ⟨⟨he t.2,t.1⟩,t.2⟩⟩
    rw [gain_eq, gain_eq, gain_eq, h₁, h₂]
    ring
  simp only [Cert, hc, sum_add_distrib]
  rw [hg, mul_sub] at hl
  exact le_trans (add_le_add h hl) (by linarith)

lemma Cert.shift (hd : 0 ≤ δ) (h : Cert D R δ (proj (w*p*k)) (digits a w)) :
    Cert D R δ (proj (w*p*k)) (digits a (w*p)) := by
  apply h.step digs_shift
  refine le_trans (b := ∑ _ ∈ R, (0 : ℝ)) (sum_le_sum fun r _ ↦ ?_) ?_
  · rw [gain_eq, sub_nonpos]
    apply info_mono
    intro x _ y _ h
    obtain ⟨he,he'⟩ := Prod.mk.inj h
    apply Prod.ext h
    have hx : res a x.1 = res a y.1 := congrArg Prod.fst he
    suffices hy : res (a*(w*p)) x.2 = res (a*(w*p)) y.2 from Prod.ext hx hy
    have e : y.2 - x.2 = (x.1 - y.1)*(w*p)*(r*k) := by unfold proj at he'; linear_combination -he'
    rw [res_eq, e]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (res_eq.mp hx.symm) (dvd_refl _)) _
  · rw [sum_const_zero]
    exact mul_nonneg (by positivity) (gain_nonneg ..)

structure Setup (R : Finset ℤ) (T δ : ℝ) : Prop where
  threshold : 0 < T
  error : 0 < δ
  nonempty : R.Nonempty
  enough : ∃ S : ℝ, 0 < S ∧ 2 * R.card / S * (1 + T) + exp (2*S) ≤ δ * R.card

def small (A : Finset ℤ) (T : ℝ) (a p : ℤ) :=
  gain A (res a) (res (a*p)) ≤ T*A.card

lemma Cert.advance (c : Setup R T δ) (hp : Useful R p) (ha : 0 < a) (hw : 0 < w) (hk : ¬p ∣ k)
    (h : Cert (A ×ˢ B) R δ (proj (w*k)) (digits a w))
    (hx : small A T a p ∨ small B T (a*w) p) :
    Cert (A ×ˢ B) R δ (proj (w*k)) (digits (a*p) w) := by
  obtain ⟨S,hs,hs'⟩ := c.enough
  have hx' : gain A (res a) (res (a*p)) ≤ T*A.card ∨
      gain B (res (a*w)) (res (a*p*w)) ≤ T*B.card := by
    rw [show a*p*w = a*w*p by ring]; exact hx
  apply h.step digs_le
  exact loss_small (fun i _ j _ ↦ pencil hp ha.ne' hw.ne' hk _ _ i j) c.threshold.le hs hs' hx'

lemma gain_res (A : Finset ℤ) (a p : ℤ) :
    gain A (res a) (res (a*p)) = info A (res (a*p)) - info A (res a) :=
  gain_refine fun _ _ _ _ ↦ res_le

lemma charge_shift (h : ¬ small B T (a*w) p) :
    info (A ×ˢ B) (digits a w) + (A ×ˢ B).card * T ≤ info (A ×ˢ B) (digits a (w*p)) := by
  rw [small, gain_res] at h
  simp only [digits, info_both, card_product, Nat.cast_mul, ← mul_assoc]
  nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) (Nat.cast_nonneg (α := ℝ) A.card)]

lemma charge_advance (h : ¬ small A T a p) :
    info (A ×ˢ B) (digits a w) + (A ×ˢ B).card * T ≤ info (A ×ˢ B) (digits (a*p) w) := by
  rw [small, gain_res] at h
  have hb := gain_nonneg B (res (a*w)) (res (a*w*p))
  rw [gain_res] at hb
  simp only [digits, info_both, card_product, Nat.cast_mul, show a*p*w = a*w*p by ring]
  nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) (Nat.cast_nonneg (α := ℝ) B.card),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) hb]

/-- Run the two possible alignments together until a large digit appears. -/
def Twin (K : ℤ → Prop) (D : Finset XY) (R : Finset ℤ) (δ : ℝ) (a w p : ℤ) :=
  ∀ k : ℤ, K k → ¬ p ∣ k → Cert D R δ (proj (w*k)) (digits a w) ∧
    Cert D R δ (proj (w*p*k)) (digits a (w*p))

lemma run_prime {K : ℤ → Prop} (c : Setup R T δ) (hp : Useful R p) (ha : 0 < a) (hw : 0 < w)
    (h : Twin K (A ×ˢ B) R δ a w p) (n : ℕ) :
    ∃ b v : ℤ, 0 < b ∧ (v = w ∨ v = w*p) ∧
      (∀ k : ℤ, K k → ¬p ∣ k → Cert (A ×ˢ B) R δ (proj (v*k)) (digits b v)) ∧
      (a*p^n ≤ b ∨ info (A ×ˢ B) (digits a w) + (A ×ˢ B).card * T ≤ info (A ×ˢ B) (digits b v)) := by
  have hp' : 0 < p := by linarith [hp.large]
  induction n generalizing a with
  | zero => exact ⟨a,w,ha,Or.inl rfl,fun _ hl hk ↦ (h _ hl hk).1, Or.inl (by simp)⟩
  | succ n ih =>
    by_cases hy : small B T (a*w) p
    · by_cases hx : small A T a p
      · have h' : Twin K (A ×ˢ B) R δ (a*p) w p := by
          intro k hl hk
          exact ⟨(h k hl hk).1.advance c hp ha hw hk (Or.inl hx),
            (h k hl hk).2.advance c hp ha (mul_pos hw hp') hk (Or.inl hx)⟩
        obtain ⟨b,v,hb,hv,hcert,hcost⟩ := ih (mul_pos ha hp') h'
        refine ⟨b,v,hb,hv,hcert,hcost.imp ?_ ?_⟩
        · rw [pow_succ', ← mul_assoc]; exact id
        · have hle : info (A ×ˢ B) (digits a w) ≤ info (A ×ˢ B) (digits (a*p) w) :=
            info_mono fun _ _ _ _ ↦ digs_le
          exact fun hh ↦ le_trans (add_le_add hle le_rfl) hh
      · exact ⟨a*p,w,mul_pos ha hp',Or.inl rfl,
          fun k hl hk ↦ (h k hl hk).1.advance c hp ha hw hk (Or.inr hy),Or.inr (charge_advance hx)⟩
    · exact ⟨a,w*p,ha,Or.inr rfl,fun k hl hk ↦ (h k hl hk).2,Or.inr (charge_shift hy)⟩

variable {P : Finset ℤ}

lemma Useful.avoid (hp : Useful R p) (hP : ∀ t ∈ P, Useful R t) (hn : p ∉ P) :
    ¬p ∣ P.prod id := by
  intro h
  obtain ⟨q,hq,hd⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
  rcases Int.associated_iff.mp (hp.prime.associated_of_dvd (hP q hq).prime hd) with e|e
  · exact hn (e.symm ▸ hq)
  · linarith [hp.large,(hP q hq).large]

lemma finish (c : Setup R T δ) (hP : ∀ t ∈ P, Useful R t) (ha : 0 < a) (hw : 0 < w)
    (h : ∀ Q ⊆ P, Cert (A ×ˢ B) R δ (proj (w*Q.prod id)) (digits a w))
    (hbudget : (A ×ˢ B).card * log (A ×ˢ B).card <
      info (A ×ˢ B) (digits a w) + P.card * ((A ×ˢ B).card * T)) (L : ℤ) :
    ∃ Q ⊆ P, ∃ b : ℤ, L ≤ b ∧ Cert (A ×ˢ B) R δ (proj (w*Q.prod id)) (digits b (w*Q.prod id)) := by
  induction P using Finset.induction_on generalizing a w with
  | empty =>
    simp only [card_empty, Nat.cast_zero, zero_mul, add_zero] at hbudget
    exact False.elim ((info_le _ _).not_gt hbudget)
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self ..)
    have hpp : 0 < p := by linarith [hp.large]
    have hP' : ∀ t ∈ P, Useful R t := fun _ ht ↦ hP _ (mem_insert_of_mem ht)
    obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt L hp.large
    let K (k : ℤ) := ∃ Q ⊆ P, k = Q.prod id
    have htwin : Twin K (A ×ˢ B) R δ a w p := by
      intro k hl _
      obtain ⟨Q,hQ,rfl⟩ := hl
      refine ⟨h Q (hQ.trans (subset_insert ..)),Cert.shift c.error.le ?_⟩
      have hq := h (insert p Q) (insert_subset_insert _ hQ)
      rwa [prod_insert (fun ht ↦ hn (hQ ht)), id, ← mul_assoc] at hq
    obtain ⟨b,v,hb,hv,hcert,hcost⟩ := run_prime c hp ha hw htwin n
    have hv' : 0 < v := by rcases hv with rfl|rfl <;> positivity
    have hs (Q) (hQ : Q ⊆ P) : Cert (A ×ˢ B) R δ (proj (v*Q.prod id)) (digits b v) :=
      hcert _ ⟨Q,hQ,rfl⟩ (hp.avoid (fun t ht ↦ hP' t (hQ ht)) (fun ht ↦ hn (hQ ht)))
    have hh : ∃ Q ⊆ P, ∃ d : ℤ, L ≤ d ∧
        Cert (A ×ˢ B) R δ (proj (v*Q.prod id)) (digits d (v*Q.prod id)) := by
      rcases hcost with he|he
      · have hl : L ≤ b := hn'.le.trans (le_trans (by
          simpa using mul_le_mul_of_nonneg_right (show 1 ≤ a by omega)
            (pow_nonneg hpp.le n)) he)
        exact ⟨∅,empty_subset _,b,hl,by simpa using hs ∅ (empty_subset _)⟩
      · apply ih hP' hb hv' hs
        rw [card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one] at hbudget
        linarith
    obtain ⟨Q,hQ,d,hd,hc⟩ := hh
    rcases hv with rfl|rfl
    · exact ⟨Q,hQ.trans (subset_insert ..),d,hd,hc⟩
    · refine ⟨insert p Q,insert_subset_insert _ hQ,d,hd,?_⟩
      rwa [prod_insert (fun ht ↦ hn (hQ ht)), id, ← mul_assoc]

lemma Cert.large_image (hn : D.Nonempty) (hr : R.Nonempty) (hi : Set.InjOn d D)
    (h : Cert D R δ F d) :
    ∃ r ∈ R, (D.card : ℝ) ^ (1-δ) ≤ (D.image (F r)).card := by
  have hs : ∑ r ∈ R, gain D (F r) d ≤ ∑ _ ∈ R, δ * info D d := by
    rw [sum_const, nsmul_eq_mul]
    exact le_trans h (le_of_eq (by ring))
  obtain ⟨r,hr,hg⟩ := exists_le_of_sum_le hr hs
  have hi' : Set.InjOn (pair (F r) d) D := fun _ hx _ hy he ↦ hi hx hy (Prod.mk.inj he).2
  rw [gain_eq, info_inj hi', info_inj hi] at hg
  have hp : (0 : ℝ) < D.card := by exact_mod_cast hn.card_pos
  refine ⟨r,hr,?_⟩
  apply (log_le_log_iff (by positivity) (by exact_mod_cast (hn.image _).card_pos)).mp
  rw [log_rpow hp]
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith [info_le_log_image D (F r)]

lemma limit (A : Finset ℤ) : ∃ l : ℤ, ∀ d : ℤ, l ≤ d → Set.InjOn (res d) A := by
  let f (x : XY) : ℕ := (x.2 - x.1).natAbs
  refine ⟨((↑((A ×ˢ A).sup f)) : ℤ)+1, ?_⟩
  intro d hd u hu v hv he
  have hl : (v-u).natAbs ≤ (A ×ˢ A).sup f := le_sup (f := f) (b := (u,v)) (mem_product.mpr ⟨hu,hv⟩)
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (res_eq.mp he) (by omega))).symm

/-- If there are enough primes and enough distinct unit slopes at each of
them, a subproduct of the primes and one of the slopes give a projection
with nearly maximal image, without a height bound on either input set. -/
theorem projection (ht : 0 < T) (hd : 0 < δ) :
    ∃ M : ℕ, ∀ (A B R P : Finset ℤ), A.Nonempty → B.Nonempty →
      M ≤ R.card → (∀ t ∈ P, Useful R t) → log (A ×ˢ B).card < P.card * T →
      ∃ Q ⊆ P, ∃ r ∈ R,
        ((A ×ˢ B).card : ℝ) ^ (1-δ) ≤ ((A ×ˢ B).image (proj (Q.prod id) r)).card := by
  obtain ⟨S,M,hs,hm,hδ⟩ := choose_parameters ht.le hd
  refine ⟨M, ?_⟩
  intro A B R P ha hb hr hp hn
  have c : Setup R T δ := ⟨ht,hd,card_pos.mp (hm.trans_le hr),S,hs,hδ _ hr⟩
  have hd' : (A ×ˢ B).Nonempty := ha.product hb
  have hbgt : (A ×ˢ B).card * log (A ×ˢ B).card <
      info (A ×ˢ B) (digits 1 1) + P.card * ((A ×ˢ B).card * T) := by
    have pos : (0 : ℝ) < (A ×ˢ B).card := by exact_mod_cast hd'.card_pos
    linarith [mul_lt_mul_of_pos_left hn pos, info_nonneg (A ×ˢ B) (digits 1 1)]
  obtain ⟨l₁,hl₁⟩ := limit A
  obtain ⟨l₂,hl₂⟩ := limit B
  obtain ⟨Q,hQ,b,hb',hc⟩ := finish c hp (by norm_num) (by norm_num)
    (fun _ _ ↦ Cert.start ..) hbgt (max 1 (max l₁ l₂))
  rw [one_mul] at hc
  refine ⟨Q,hQ,hc.large_image hd' c.nonempty ?_⟩
  have hw : 0 < Q.prod id := prod_pos fun t ht ↦ by
    change 0 < t; linarith [(hp _ (hQ ht)).large]
  have he : b ≤ b*Q.prod id := le_mul_of_one_le_right (by omega) (by omega)
  intro x hx y hy h
  exact Prod.ext (hl₁ _ (by omega) (mem_product.mp hx).1 (mem_product.mp hy).1
      (show res b x.1 = res b y.1 from congrArg Prod.fst h))
    (hl₂ (b*Q.prod id) (by omega) (mem_product.mp hx).2 (mem_product.mp hy).2
      (congrArg Prod.snd h))

end Erdos52.Stagger

open scoped Pointwise
namespace Erdos52
open Stagger

/-- A multiplicative subcube in `A` acting on a large set `X` forces a
near-quadratic lower bound for `A+A`. The constants do not depend on the
sizes of the integers in the cube or in `X`. -/
theorem sum_of_cube {ε T : ℝ} (hε : 0 < ε) (h₁ : ε < 1) (ht : 0 < T) :
    ∃ M : ℕ, ∀ (A X R P : Finset ℤ), A.Nonempty → X.card ≤ A.card →
      (A.card : ℝ) ^ (1-ε/2) ≤ X.card → M ≤ R.card →
      (∀ p ∈ P, Useful R p) → 2 * log A.card < P.card * T →
      (∀ Q ⊆ P, ∀ r ∈ R, ∀ x ∈ X, r * Q.prod id * x ∈ A) →
      (A.card : ℝ) ^ (2-ε) ≤ (A+A).card := by
  have hd : 0 < ε/4 := by positivity
  obtain ⟨M,hM⟩ := projection ht hd
  refine ⟨M,?_⟩
  intro A X R P ha hx hh hr hp hn hc
  have hA : (0 : ℝ) < A.card := by exact_mod_cast ha.card_pos
  have hX : (0 : ℝ) < X.card := lt_of_lt_of_le (by positivity) hh
  have hl : log (X ×ˢ A).card < P.card * T := by
    rw [card_product, Nat.cast_mul, log_mul hX.ne' hA.ne']
    linarith [log_le_log hX (show (X.card : ℝ) ≤ A.card by exact_mod_cast hx)]
  obtain ⟨Q,hQ,r,hir,hqr⟩ := hM X A R P (card_pos.mp (by exact_mod_cast hX)) ha hr hp hl
  have hsub : (X ×ˢ A).image (proj (Q.prod id) r) ⊆ A + A := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact add_mem_add (hc Q hQ r hir _ (mem_product.mp hu).1) (mem_product.mp hu).2
  calc
    _ ≤ (A.card : ℝ) ^ ((1-ε/2+1)*(1-ε/4)) := by
      apply rpow_le_rpow_of_exponent_le (by exact_mod_cast ha.card_pos); nlinarith
    _ ≤ ((X ×ˢ A).card : ℝ) ^ (1-ε/4) := by
      rw [rpow_mul hA.le, rpow_add hA, rpow_one, card_product, Nat.cast_mul]
      exact rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hh hA.le) (by linarith)
    _ ≤ _ := hqr.trans (by exact_mod_cast card_le_card hsub)

end Erdos52
