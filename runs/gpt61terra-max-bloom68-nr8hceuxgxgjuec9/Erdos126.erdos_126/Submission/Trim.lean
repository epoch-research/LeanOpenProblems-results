import Submission.Basic

/-!
# Valuation trimming and height contraction

This file is standalone over `Submission.Basic`.  The cross-grid divisibility
and size comparison, and the bounded-gcd height theorem, are explicit
hypotheses; no unfinished submission file is imported.  Valuation separation
is proved from those grid inequalities, not assumed by the main theorem.
The bounded-height threshold `B` is a parameter to the interface.  All root
estimates are expressed using natural powers.
-/

namespace Erdos126Support.Trim

open Finset

/-- No two disjoint `r`-sets have a valuation gap of at least `f`, with the
upper bound `t` on the lower set actually attained. -/
def NoSeparatedSets {α : Type*} [DecidableEq α] (A : Finset α)
    (v : α → ℕ) (r f : ℕ) : Prop :=
  ∀ U V : Finset α, U ⊆ A → V ⊆ A → Disjoint U V →
    U.card = r → V.card = r → ∀ t : ℕ,
    (∀ x ∈ U, t + f ≤ v x) → (∀ x ∈ V, v x ≤ t) →
    (∃ x ∈ V, v x = t) → False

/-- One order-statistic trimming step.  Equal valuations cause no difficulty:
we take the least `t` for which there are `r` vertices of valuation at most
`t`, and remove the vertices strictly below `t` and at least `t+f`. -/
theorem trim_one_range {α : Type*} [DecidableEq α] (A : Finset α)
    (v : α → ℕ) (r f : ℕ) (hr : 0 < r) (hf : 0 < f)
    (hsep : NoSeparatedSets A v r f) :
    ∃ C : Finset α, C ⊆ A ∧ A.card ≤ C.card + 2 * (r - 1) ∧
      ∀ x ∈ C, ∀ y ∈ C, v x ≤ v y + (f - 1) := by
  classical
  by_cases hsmall : A.card < r
  · refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
    · simp only [Finset.card_empty]
      omega
    · simp
  · have hrA : r ≤ A.card := by omega
    have hex : ∃ t : ℕ, r ≤ (A.filter fun x => v x ≤ t).card := by
      refine ⟨A.sup v, ?_⟩
      have heq : A.filter (fun x => v x ≤ A.sup v) = A := by
        apply Finset.filter_eq_self.mpr
        intro x hx
        exact Finset.le_sup (f := v) hx
      rw [heq]
      exact hrA
    let t := Nat.find hex
    let lo := A.filter fun x => v x < t
    let hi := A.filter fun x => t + f ≤ v x
    let C := A.filter fun x => t ≤ v x ∧ v x < t + f
    have hbottom : r ≤ (A.filter fun x => v x ≤ t).card := Nat.find_spec hex
    have hlo : lo.card ≤ r - 1 := by
      by_cases ht : t = 0
      · have he : lo = ∅ := by
          ext x
          simp [lo, ht]
        simp [he]
      · have htpos : 0 < t := by omega
        have hmin : ¬ r ≤ (A.filter fun x => v x ≤ t - 1).card := by
          apply Nat.find_min hex
          change t - 1 < t
          omega
        have he : lo = A.filter (fun x => v x ≤ t - 1) := by
          ext x
          simp only [lo, Finset.mem_filter]
          have : v x < t ↔ v x ≤ t - 1 := by omega
          rw [this]
        rw [he]
        omega
    obtain ⟨V, hVsub, hVcard⟩ := Finset.exists_subset_card_eq hbottom
    have hVA : V ⊆ A := hVsub.trans (Finset.filter_subset _ _)
    have hVle : ∀ x ∈ V, v x ≤ t := fun x hx => (Finset.mem_filter.mp (hVsub hx)).2
    have hVattain : ∃ x ∈ V, v x = t := by
      by_contra hn
      push Not at hn
      have hVlo : V ⊆ lo := by
        intro x hx
        apply Finset.mem_filter.mpr
        exact ⟨hVA hx, by have := hVle x hx; have := hn x hx; omega⟩
      have hc := Finset.card_le_card hVlo
      omega
    have hhi : hi.card ≤ r - 1 := by
      by_contra! hn
      have hrhi : r ≤ hi.card := by omega
      obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hrhi
      have hUA : U ⊆ A := hUsub.trans (Finset.filter_subset _ _)
      have hUge : ∀ x ∈ U, t + f ≤ v x :=
        fun x hx => (Finset.mem_filter.mp (hUsub hx)).2
      have hUV : Disjoint U V := by
        apply Finset.disjoint_left.mpr
        intro x hxU hxV
        have hu := hUge x hxU
        have hv := hVle x hxV
        omega
      exact hsep U V hUA hVA hUV hUcard hVcard t hUge hVle hVattain
    have hcover : A ⊆ C ∪ lo ∪ hi := by
      intro x hx
      simp only [Finset.mem_union, C, lo, hi, Finset.mem_filter]
      by_cases hlt : v x < t
      · exact Or.inl (Or.inr ⟨hx, hlt⟩)
      · by_cases hhi' : t + f ≤ v x
        · exact Or.inr ⟨hx, hhi'⟩
        · exact Or.inl (Or.inl ⟨hx, by omega, by omega⟩)
    have hcard : A.card ≤ C.card + lo.card + hi.card := by
      calc
        A.card ≤ (C ∪ lo ∪ hi).card := Finset.card_le_card hcover
        _ ≤ (C ∪ lo).card + hi.card := Finset.card_union_le _ _
        _ ≤ C.card + lo.card + hi.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    refine ⟨C, Finset.filter_subset _ _, ?_, ?_⟩
    · omega
    · intro x hx y hy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      omega

/-- Intersect the surviving ranges simultaneously.  The loss is at most
`2 * |S| * (r-1)`, including ties and even if an intermediate set is small. -/
theorem trim_simultaneous_ranges {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (S : Finset β) (v : β → α → ℕ) (r : ℕ) (f : β → ℕ)
    (hr : 0 < r) (hf : ∀ p ∈ S, 0 < f p)
    (hsep : ∀ p ∈ S, NoSeparatedSets A (v p) r (f p)) :
    ∃ C : Finset α, C ⊆ A ∧ A.card ≤ C.card + 2 * S.card * (r - 1) ∧
      ∀ p ∈ S, ∀ x ∈ C, ∀ y ∈ C, v p x ≤ v p y + (f p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨A, Finset.Subset.rfl, ?_, ?_⟩ <;> simp
  | @insert p S hp ih =>
      have hfp : 0 < f p := hf p (Finset.mem_insert_self _ _)
      have hfS : ∀ q ∈ S, 0 < f q := fun q hq => hf q (Finset.mem_insert_of_mem hq)
      have hsepS : ∀ q ∈ S, NoSeparatedSets A (v q) r (f q) :=
        fun q hq => hsep q (Finset.mem_insert_of_mem hq)
      obtain ⟨D, hDA, hDcard, hDrange⟩ := ih hfS hsepS
      have hpsep : NoSeparatedSets D (v p) r (f p) := by
        intro U V hUD hVD hUV hUc hVc t hU hV hatt
        exact hsep p (Finset.mem_insert_self _ _) U V (hUD.trans hDA) (hVD.trans hDA)
          hUV hUc hVc t hU hV hatt
      obtain ⟨C, hCD, hCcard, hCrange⟩ := trim_one_range D (v p) r (f p) hr hfp hpsep
      refine ⟨C, hCD.trans hDA, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hp]
        nlinarith
      · intro q hq x hx y hy
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hCrange x hx y hy
        · exact hDrange q hq x (hCD hx) y (hCD hy)


/- ## Prime-power thresholds, in integral form -/

/-- The size of a forbidden high/low pair of sets in §4. -/
def trimR (k : ℕ) : ℕ := 32 * k ^ 3 + 2

/-- The budget of discarded vertices. -/
def trimLoss (k : ℕ) : ℕ := 64 * k ^ 4 + 2 * k

lemma trimR_pos (k : ℕ) : 0 < trimR k := by
  simp [trimR]

lemma trim_loss_eq (k : ℕ) : 2 * k * (trimR k - 1) = trimLoss k := by
  simp only [trimR, trimLoss]
  have h : 0 < 32 * k ^ 3 + 2 := by omega
  have he : 32 * k ^ 3 + 2 - 1 = 32 * k ^ 3 + 1 := by omega
  rw [he]
  ring

/-- The threshold `p^f ≥ (2H)^(1/(16k²))`, without real roots. -/
lemma exists_trim_threshold (H k p : ℕ) (hp : p.Prime) (hk : 0 < k) :
    ∃ f : ℕ, 2 * H ≤ (p ^ f) ^ (16 * k ^ 2) := by
  refine ⟨2 * H, ?_⟩
  have hpow : 2 * H ≤ p ^ (2 * H) := by
    calc
      2 * H ≤ p * (2 * H) := by nlinarith [hp.two_le]
      _ ≤ p ^ (2 * H) := Nat.mul_le_pow hp.ne_one _
  exact hpow.trans (Nat.le_pow (by positivity : 0 < 16 * k ^ 2))

/-- Least exponent meeting the §4 threshold; its value away from primes or
at `k=0` is immaterial. -/
noncomputable def trimExponent (H k p : ℕ) : ℕ := by
  classical
  exact if h : p.Prime ∧ 0 < k then Nat.find (exists_trim_threshold H k p h.1 h.2) else 0

lemma trimExponent_spec (H k p : ℕ) (hp : p.Prime) (hk : 0 < k) :
    2 * H ≤ (p ^ trimExponent H k p) ^ (16 * k ^ 2) := by
  classical
  simpa [trimExponent, hp, hk] using Nat.find_spec (exists_trim_threshold H k p hp hk)

lemma trimExponent_min (H k p j : ℕ) (hp : p.Prime) (hk : 0 < k)
    (hj : j < trimExponent H k p) :
    (p ^ j) ^ (16 * k ^ 2) < 2 * H := by
  classical
  have hj' : j < Nat.find (exists_trim_threshold H k p hp hk) := by
    simpa [trimExponent, hp, hk] using hj
  exact Nat.lt_of_not_ge (Nat.find_min (exists_trim_threshold H k p hp hk) hj')

lemma trimExponent_pos (H k p : ℕ) (hH : 0 < H) (hp : p.Prime) (hk : 0 < k) :
    0 < trimExponent H k p := by
  have h := trimExponent_spec H k p hp hk
  by_contra! hz
  have he : trimExponent H k p = 0 := by omega
  simp [he] at h
  omega

lemma trimExponent_pred_bound (H k p : ℕ) (hH : 0 < H) (hp : p.Prime) (hk : 0 < k) :
    (p ^ (trimExponent H k p - 1)) ^ (16 * k ^ 2) < 2 * H := by
  apply trimExponent_min H k p _ hp hk
  have := trimExponent_pos H k p hH hp hk
  omega

/-- The product of all predecessor prime powers. -/
noncomputable def trimScale (S : Finset ℕ) (H : ℕ) : ℕ :=
  ∏ p ∈ S, p ^ (trimExponent H S.card p - 1)

lemma trimScale_pos (S : Finset ℕ) (H : ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 < trimScale S H := by
  unfold trimScale
  exact Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _

/-- Integral counterpart of `G < (2H)^(1/(16k))`. -/
theorem trimScale_power_le (S : Finset ℕ) (H : ℕ)
    (hH : 0 < H) (hk : 0 < S.card) (hS : ∀ p ∈ S, p.Prime) :
    (trimScale S H) ^ (16 * S.card) ≤ 2 * H := by
  let k := S.card
  let Q := trimScale S H
  have hbig : Q ^ (16 * k ^ 2) ≤ (2 * H) ^ k := by
    dsimp [Q, trimScale, k]
    rw [← Finset.prod_pow]
    calc
      (∏ p ∈ S, (p ^ (trimExponent H S.card p - 1)) ^ (16 * S.card ^ 2))
          ≤ ∏ _p ∈ S, 2 * H := by
            apply Finset.prod_le_prod
            · intro p hp
              exact Nat.zero_le _
            · intro p hp
              exact (trimExponent_pred_bound H S.card p hH (hS p hp) hk).le
      _ = (2 * H) ^ S.card := Finset.prod_const _
  have heq : (Q ^ (16 * k)) ^ k = Q ^ (16 * k ^ 2) := by
    rw [← pow_mul]
    congr 1
    ring
  by_contra! hgt
  have hpow : (2 * H) ^ k < (Q ^ (16 * k)) ^ k :=
    Nat.pow_lt_pow_left hgt (by dsimp [k]; omega)
  rw [heq] at hpow
  omega

/-- Strict integral version of the §4 smooth-part cutoff. -/
theorem trimScale_power_lt (S : Finset ℕ) (H : ℕ)
    (hH : 0 < H) (hk : 0 < S.card) (hS : ∀ p ∈ S, p.Prime) :
    (trimScale S H) ^ (16 * S.card) < 2 * H := by
  let k := S.card
  let Q := trimScale S H
  have hbig : Q ^ (16 * k ^ 2) < (2 * H) ^ k := by
    dsimp [Q, trimScale, k]
    rw [← Finset.prod_pow]
    calc
      (∏ p ∈ S, (p ^ (trimExponent H S.card p - 1)) ^ (16 * S.card ^ 2))
          < ∏ _p ∈ S, 2 * H := by
            apply Finset.prod_lt_prod_of_nonempty
            · intro p hp
              exact pow_pos (pow_pos (hS p hp).pos _) _
            · intro p hp
              exact trimExponent_pred_bound H S.card p hH (hS p hp) hk
            · exact Finset.card_pos.mp hk
      _ = (2 * H) ^ S.card := Finset.prod_const _
  have heq : (Q ^ (16 * k)) ^ k = Q ^ (16 * k ^ 2) := by
    rw [← pow_mul]
    congr 1
    ring
  by_contra! hge
  have hpow : (2 * H) ^ k ≤ (Q ^ (16 * k)) ^ k := Nat.pow_le_pow_left hge _
  rw [heq] at hpow
  omega

/- ## Normalizing a positive subset -/

/-- Divide all vertices of `C` by their common gcd. -/
def normalize (C : Finset ℕ) : Finset ℕ :=
  C.image (fun x => x / content C)

lemma content_dvd_of_mem {C : Finset ℕ} {x : ℕ} (hx : x ∈ C) : content C ∣ x :=
  Finset.gcd_dvd (f := id) hx

lemma content_pos {C : Finset ℕ} (hC : Positive C) (hne : C.Nonempty) :
    0 < content C := by
  obtain ⟨x, hx⟩ := hne
  apply Nat.pos_of_ne_zero
  apply Finset.gcd_ne_zero_iff.mpr
  exact ⟨x, hx, (hC x hx).ne'⟩

lemma normalize_card (C : Finset ℕ) : (normalize C).card = C.card := by
  classical
  unfold normalize
  apply Finset.card_image_iff.mpr
  intro x hx y hy hxy
  have hdx := content_dvd_of_mem hx
  have hdy := content_dvd_of_mem hy
  have h := congrArg (fun z : ℕ => content C * z) hxy
  simpa only [Nat.mul_div_cancel' hdx, Nat.mul_div_cancel' hdy] using h

/-- The height of the normalized set is the original height divided by the
content.  This also holds for the empty set. -/
lemma normalize_height (C : Finset ℕ) :
    height (normalize C) = height C / content C := by
  by_cases hne : C.Nonempty
  · have hm : height C ∈ C := by
      simpa [height] using Finset.sup_mem_of_nonempty (f := id) hne
    apply Nat.le_antisymm
    · change (normalize C).sup id ≤ height C / content C
      apply Finset.sup_le
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact Nat.div_le_div_right (Finset.le_sup (f := id) hx)
    · change height C / content C ≤ (normalize C).sup id
      apply Finset.le_sup (f := id)
      exact Finset.mem_image.mpr ⟨height C, hm, rfl⟩
  · have hempty : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hempty, normalize, height, content]

lemma normalize_positive {C : Finset ℕ} (hC : Positive C) : Positive (normalize C) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have hd : 0 < content C := content_pos hC ⟨x, hx⟩
  have hdx := content_dvd_of_mem hx
  exact Nat.div_pos (Nat.le_of_dvd (hC x hx) hdx) hd

lemma normalize_nonempty {C : Finset ℕ} (hne : C.Nonempty) : (normalize C).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨x / content C, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

/-- Pair sums remain smooth because each normalized sum divides the original. -/
lemma normalize_smooth {S C : Finset ℕ} (hs : SmoothSums S C) :
    SmoothSums S (normalize C) := by
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  have hxy : x ≠ y := by
    intro h
    subst y
    exact hab rfl
  have hdiv : x / content C + y / content C ∣ x + y := by
    refine ⟨content C, ?_⟩
    have hx' := Nat.mul_div_cancel' (content_dvd_of_mem hx)
    have hy' := Nat.mul_div_cancel' (content_dvd_of_mem hy)
    nlinarith
  exact Nat.mem_factoredNumbers_of_dvd (hs x hx y hy hxy) hdiv

/-- Dividing by the content produces a primitive set. -/
theorem normalize_content_eq_one {C : Finset ℕ} (hC : Positive C) (hne : C.Nonempty) :
    content (normalize C) = 1 := by
  have hd : 0 < content C := content_pos hC hne
  have hdp : 0 < content (normalize C) := content_pos (normalize_positive hC) (normalize_nonempty hne)
  have hdiv : content C * content (normalize C) ∣ content C := by
    apply Finset.dvd_gcd
    intro x hx
    change content C * content (normalize C) ∣ x
    have hn : x / content C ∈ normalize C := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hqn : content (normalize C) ∣ x / content C := content_dvd_of_mem hn
    have hmul := Nat.mul_dvd_mul_left (content C) hqn
    rw [Nat.mul_div_cancel' (content_dvd_of_mem hx)] at hmul
    exact hmul
  have hle : content C * content (normalize C) ≤ content C := Nat.le_of_dvd hd hdiv
  nlinarith

/-- A valuation-range bound becomes a bound on each normalized valuation.
This uses the universal gcd property, not an assumed valuation formula for a
finite gcd. -/
theorem normalized_valuation_le {C : Finset ℕ} (hC : Positive C) {p f : ℕ}
    (hp : p.Prime) (hspread : ∀ x ∈ C, ∀ y ∈ C,
      x.factorization p ≤ y.factorization p + (f - 1))
    {x : ℕ} (hx : x ∈ C) :
    (x / content C).factorization p ≤ f - 1 := by
  have hd : 0 < content C := content_pos hC ⟨x, hx⟩
  let e := x.factorization p - (f - 1)
  have hediv : p ^ e ∣ content C := by
    apply Finset.dvd_gcd
    intro y hy
    change p ^ e ∣ y
    apply (hp.pow_dvd_iff_le_factorization (hC y hy).ne').mpr
    have h := hspread x hx y hy
    dsimp [e]
    omega
  have he : e ≤ (content C).factorization p :=
    (hp.pow_dvd_iff_le_factorization hd.ne').mp hediv
  rw [Nat.factorization_div (content_dvd_of_mem hx), Finsupp.tsub_apply]
  dsimp [e] at he
  omega

/- ## Smooth parts and the explicit bounded-height interface -/

lemma supportPart_pos (S : Finset ℕ) (n : ℕ) : 0 < supportPart S n := by
  unfold supportPart
  apply Finset.prod_pos
  intro p hp
  by_cases h : p = 0
  · subst p
    simp
  · exact pow_pos (Nat.pos_of_ne_zero h) _

lemma supportPart_eq_inter_primeFactors (S : Finset ℕ) (n : ℕ) :
    supportPart S n = ∏ p ∈ S ∩ n.primeFactors, p ^ n.factorization p := by
  unfold supportPart
  symm
  apply Finset.prod_subset Finset.inter_subset_left
  intro p hp hn
  have hpn : p ∉ n.primeFactors := by
    intro h
    exact hn (Finset.mem_inter.mpr ⟨hp, h⟩)
  have hv : n.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    simpa using hpn
  simp [hv]

lemma supportPart_eq_self_of_smooth {S : Finset ℕ} {n : ℕ}
    (hn : n ∈ Nat.factoredNumbers S) : supportPart S n = n := by
  have hsub : n.primeFactors ⊆ S := Nat.primeFactors_subset_of_mem_factoredNumbers hn
  rw [supportPart_eq_inter_primeFactors, Finset.inter_eq_right.mpr hsub,
    ← Nat.prod_primeFactors_pow_factorization (Nat.ne_zero_of_mem_factoredNumbers hn)]

lemma supportPart_dvd_supportPart (S : Finset ℕ) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ∣ b) : supportPart S a ∣ supportPart S b := by
  unfold supportPart
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  exact pow_dvd_pow p ((Nat.factorization_le_iff_dvd ha hb).mpr hab p)

/-- The `S`-part of every normalized vertex is at most the cutoff product. -/
theorem normalized_supportPart_le (S C : Finset ℕ) (H : ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hC : Positive C)
    (hspread : ∀ p ∈ S, ∀ x ∈ C, ∀ y ∈ C,
      x.factorization p ≤ y.factorization p + (trimExponent H S.card p - 1))
    {z : ℕ} (hz : z ∈ normalize C) : supportPart S z ≤ trimScale S H := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  unfold supportPart trimScale
  apply Finset.prod_le_prod
  · intro p hp
    exact Nat.zero_le _
  · intro p hp
    apply Nat.pow_le_pow_right (hS p hp).pos
    exact normalized_valuation_le hC (hS p hp) (hspread p hp) hx

/-- Every normalized `S`-part satisfies the strict power form of the bound
`y_S < (2H)^(1/(16k))`. -/
theorem normalized_supportPart_power_lt (S C : Finset ℕ) (H : ℕ)
    (hH : 0 < H) (hk : 0 < S.card) (hS : ∀ p ∈ S, p.Prime) (hC : Positive C)
    (hspread : ∀ p ∈ S, ∀ x ∈ C, ∀ y ∈ C,
      x.factorization p ≤ y.factorization p + (trimExponent H S.card p - 1))
    {z : ℕ} (hz : z ∈ normalize C) :
    (supportPart S z) ^ (16 * S.card) < 2 * H := by
  exact (Nat.pow_le_pow_left (normalized_supportPart_le S C H hS hC hspread hz) _).trans_lt
    (trimScale_power_lt S H hH hk hS)

/-- Pairwise gcds are smooth, since they divide the corresponding smooth sum;
hence their size is bounded by the normalized vertex's `S`-part. -/
theorem normalized_gcd_le_scale (S C : Finset ℕ) (H : ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hC : Positive C) (hs : SmoothSums S C)
    (hspread : ∀ p ∈ S, ∀ x ∈ C, ∀ y ∈ C,
      x.factorization p ≤ y.factorization p + (trimExponent H S.card p - 1))
    {a b : ℕ} (ha : a ∈ normalize C) (hb : b ∈ normalize C) (hab : a ≠ b) :
    Nat.gcd a b ≤ trimScale S H := by
  have hpos := normalize_positive hC
  have hsmooth := normalize_smooth hs
  have hgpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (hpos a ha)
  have hgsmooth : Nat.gcd a b ∈ Nat.factoredNumbers S := by
    apply Nat.mem_factoredNumbers_of_dvd (hsmooth a ha b hb hab)
    exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hpdvd : supportPart S (Nat.gcd a b) ∣ supportPart S a :=
    supportPart_dvd_supportPart S hgpos.ne' (hpos a ha).ne' (Nat.gcd_dvd_left _ _)
  calc
    Nat.gcd a b = supportPart S (Nat.gcd a b) := (supportPart_eq_self_of_smooth hgsmooth).symm
    _ ≤ supportPart S a := Nat.le_of_dvd (supportPart_pos S a) hpdvd
    _ ≤ trimScale S H := normalized_supportPart_le S C H hS hC hspread ha

/-- The pairwise gcds satisfy the same strict integral cutoff. -/
theorem normalized_gcd_power_lt (S C : Finset ℕ) (H : ℕ)
    (hH : 0 < H) (hk : 0 < S.card) (hS : ∀ p ∈ S, p.Prime)
    (hC : Positive C) (hs : SmoothSums S C)
    (hspread : ∀ p ∈ S, ∀ x ∈ C, ∀ y ∈ C,
      x.factorization p ≤ y.factorization p + (trimExponent H S.card p - 1))
    {a b : ℕ} (ha : a ∈ normalize C) (hb : b ∈ normalize C) (hab : a ≠ b) :
    (Nat.gcd a b) ^ (16 * S.card) < 2 * H := by
  exact (Nat.pow_le_pow_left (normalized_gcd_le_scale S C H hS hC hs hspread ha hb hab) _).trans_lt
    (trimScale_power_lt S H hH hk hS)

/-- Explicit interface to the bounded-gcd height theorem of §3, with an
arbitrary chosen threshold `B`.  It is a *hypothesis*, not an axiom: a caller
may supply the exact threshold of §3 or any larger justified threshold. -/
def BoundedGcdHeight (S : Finset ℕ) (B : ℕ) : Prop :=
  ∀ A : Finset ℕ, ∀ G : ℕ, 0 < G → Positive A → SmoothSums S A →
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → Nat.gcd x y ≤ G) → B < A.card →
      height A ≤ (2 * G ^ 2) ^ (2 * S.card)

/-- The exact polynomial loss and the fourth-power form of §4's height
contraction, conditional on the explicitly stated separation and height
interfaces.  The original set need not be primitive. -/
theorem contraction_of_no_separation (S X : Finset ℕ) (B : ℕ)
    (hk : 2 ≤ S.card) (hS : ∀ p ∈ S, p.Prime)
    (hX : Positive X) (hsmooth : SmoothSums S X)
    (hcard : B + trimLoss S.card < X.card)
    (hheight : BoundedGcdHeight S B)
    (hsep : ∀ p ∈ S, NoSeparatedSets X (fun x => x.factorization p)
      (trimR S.card) (trimExponent (height X) S.card p)) :
    ∃ C : Finset ℕ, C ⊆ X ∧ X.card ≤ C.card + trimLoss S.card ∧
      (X \ C).card ≤ trimLoss S.card ∧
      (∀ p ∈ S, ∀ a ∈ C, ∀ b ∈ C,
        a.factorization p ≤ b.factorization p + (trimExponent (height X) S.card p - 1)) ∧
      (∀ z ∈ normalize C, (supportPart S z) ^ (16 * S.card) < 2 * height X) ∧
      (normalize C).card = C.card ∧ Positive (normalize C) ∧
      SmoothSums S (normalize C) ∧ content (normalize C) = 1 ∧
      B < (normalize C).card ∧
      height (normalize C) ^ 4 ≤ (2 : ℕ) ^ (8 * S.card) * (2 * height X) := by
  have hkpos : 0 < S.card := by omega
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hXne
  have hH : 0 < height X :=
    (hX x hx).trans_le (Finset.le_sup (f := id) hx)
  have hf : ∀ p ∈ S, 0 < trimExponent (height X) S.card p := by
    intro p hp
    exact trimExponent_pos (height X) S.card p hH (hS p hp) hkpos
  obtain ⟨C, hCX, hCcard, hspread⟩ :=
    trim_simultaneous_ranges X S (fun p x => x.factorization p) (trimR S.card)
      (trimExponent (height X) S.card) (trimR_pos _) hf hsep
  rw [trim_loss_eq] at hCcard
  have hdel : (X \ C).card ≤ trimLoss S.card := by
    have hcount := Finset.card_sdiff_add_card_eq_card hCX
    omega
  have hCpos : Positive C := fun x hx => hX x (hCX hx)
  have hCsmooth : SmoothSums S C := by
    intro a ha b hb hab
    exact hsmooth a (hCX ha) b (hCX hb) hab
  have hCbig : B < C.card := by omega
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hYpos := normalize_positive hCpos
  have hYsmooth := normalize_smooth hCsmooth
  have hYcard : B < (normalize C).card := by rw [normalize_card]; exact hCbig
  let G := trimScale S (height X)
  have hG : 0 < G := trimScale_pos S (height X) hS
  have hgcd : ∀ a ∈ normalize C, ∀ b ∈ normalize C, a ≠ b → Nat.gcd a b ≤ G := by
    intro a ha b hb hab
    exact normalized_gcd_le_scale S C (height X) hS hCpos hCsmooth hspread ha hb hab
  have hscale : G ^ (16 * S.card) ≤ 2 * height X :=
    trimScale_power_le S (height X) hH hkpos hS
  have hheight' := hheight (normalize C) G hG hYpos hYsmooth hgcd hYcard
  have hcontract : height (normalize C) ^ 4 ≤ (2 : ℕ) ^ (8 * S.card) * (2 * height X) := by
    calc
      height (normalize C) ^ 4 ≤ ((2 * G ^ 2) ^ (2 * S.card)) ^ 4 :=
        Nat.pow_le_pow_left hheight' _
      _ = (2 : ℕ) ^ (8 * S.card) * G ^ (16 * S.card) := by
        rw [← pow_mul, mul_pow, ← pow_mul]
        congr 1 <;> congr 1 <;> ring
      _ ≤ (2 : ℕ) ^ (8 * S.card) * (2 * height X) := Nat.mul_le_mul_left _ hscale
  refine ⟨C, hCX, hCcard, hdel, hspread, ?_, normalize_card C, hYpos, hYsmooth,
    normalize_content_eq_one hCpos hCne, hYcard, hcontract⟩
  intro z hz
  exact normalized_supportPart_power_lt S C (height X) hH hkpos hS hCpos hspread hz

/- ## Elementary valuation bounds for a separated grid -/

/-- A symmetric endpoint weight is counted once for every other vertex.  The
form with an added diagonal avoids truncated subtraction at the empty set. -/
lemma orderedPairs_endpoint_sum (V : Finset ℕ) (w : ℕ → ℕ) :
    (∑ ab ∈ orderedPairs V, (w ab.1 + w ab.2)) + (∑ x ∈ V, w x) =
      V.card * (∑ x ∈ V, w x) := by
  classical
  let T : Finset (ℕ × ℕ) := (V ×ˢ V).filter fun ab => ab.2 < ab.1
  let E : Finset (ℕ × ℕ) := V.image fun x => (x, x)
  have hdis : Disjoint (orderedPairs V) T := by
    apply Finset.disjoint_left.mpr
    intro ab ha hb
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    omega
  have hdisE : Disjoint (orderedPairs V ∪ T) E := by
    apply Finset.disjoint_left.mpr
    intro ab ha hb
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hb
    subst ab
    simp only [Finset.mem_union, orderedPairs, T, Finset.mem_filter,
      Finset.mem_product] at ha
    omega
  have hpartition : V ×ˢ V = orderedPairs V ∪ T ∪ E := by
    ext ⟨a, b⟩
    simp only [Finset.mem_product, Finset.mem_union, orderedPairs, T,
      Finset.mem_filter, E, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro hab
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hab, hlt⟩)
      · subst b
        exact Or.inr ⟨a, hab.1, rfl, rfl⟩
      · exact Or.inl (Or.inr ⟨hab, hgt⟩)
    · intro h
      rcases h with (h | h) | h
      · exact h.1
      · exact h.1
      · obtain ⟨x, hx, rfl, rfl⟩ := h
        exact ⟨hx, hx⟩
  have hswap : (∑ ab ∈ T, w ab.1) =
      ∑ ab ∈ orderedPairs V, w ab.2 := by
    apply Finset.sum_bij (fun ab _ => (ab.2, ab.1))
    · intro ab hab
      have hab' := Finset.mem_filter.mp hab
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp hab'.1).2, (Finset.mem_product.mp hab'.1).1⟩, hab'.2⟩
    · intro ab hab cd hcd heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro ab hab
      have hab' := Finset.mem_filter.mp hab
      refine ⟨(ab.2, ab.1), ?_, by simp⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp hab'.1).2, (Finset.mem_product.mp hab'.1).1⟩, hab'.2⟩
    · intro ab hab
      rfl
  have hdiag : (∑ ab ∈ E, w ab.1) = ∑ x ∈ V, w x := by
    dsimp [E]
    rw [Finset.sum_image]
    intro a ha b hb he
    exact congrArg Prod.fst he
  have hprod : (∑ ab ∈ V ×ˢ V, w ab.1) = V.card * (∑ x ∈ V, w x) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    simp
  rw [hpartition, Finset.sum_union hdisE, Finset.sum_union hdis, hswap, hdiag] at hprod
  simpa only [Finset.sum_add_distrib] using hprod

lemma orderedPairs_diff_pos {A : Finset ℕ} {ab : ℕ × ℕ} (hab : ab ∈ orderedPairs A) :
    0 < ab.2 - ab.1 := by
  have h := (Finset.mem_filter.mp hab).2
  omega

lemma delta_pos (A : Finset ℕ) : 0 < delta A := by
  unfold delta
  exact Finset.prod_pos fun _ hab => orderedPairs_diff_pos hab

lemma factorization_delta (A : Finset ℕ) (p : ℕ) :
    (delta A).factorization p = ∑ ab ∈ orderedPairs A, (ab.2 - ab.1).factorization p := by
  unfold delta
  exact Nat.factorization_prod_apply (fun _ hab => (orderedPairs_diff_pos hab).ne')

/-- For unequal valuations the lower valuation is the valuation of the sum. -/
lemma factorization_add_of_lt {p a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hlt : b.factorization p < a.factorization p) :
    (a + b).factorization p = b.factorization p := by
  have hab : 0 < a + b := by omega
  have hbelow : b.factorization p ≤ (a + b).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization hab.ne').mp
    apply dvd_add
    · exact (hp.pow_dvd_iff_le_factorization ha.ne').mpr (by omega)
    · exact Nat.ordProj_dvd b p
  have habove : (a + b).factorization p ≤ b.factorization p := by
    by_contra! hn
    have ha' : p ^ (b.factorization p + 1) ∣ a :=
      (hp.pow_dvd_iff_le_factorization ha.ne').mpr (by omega)
    have hab' : p ^ (b.factorization p + 1) ∣ a + b :=
      (hp.pow_dvd_iff_le_factorization hab.ne').mpr (by omega)
    have hb' : p ^ (b.factorization p + 1) ∣ b := by
      have hd := Nat.dvd_sub hab' ha'
      simpa using hd
    have := (hp.pow_dvd_iff_le_factorization hb.ne').mp hb'
    omega
  omega

/-- If a prime power divides both distinct vertices, it divides their
positive difference. -/
lemma exponent_le_factorization_diff {p a b e : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a < b)
    (hea : e ≤ a.factorization p) (heb : e ≤ b.factorization p) :
    e ≤ (b - a).factorization p := by
  apply (hp.pow_dvd_iff_le_factorization (by omega : b - a ≠ 0)).mp
  exact Nat.dvd_sub ((hp.pow_dvd_iff_le_factorization hb.ne').mpr heb)
    ((hp.pow_dvd_iff_le_factorization ha.ne').mpr hea)

/-- The valuation of a separated cross-grid is `|U|` times the sum of the
low valuations. -/
lemma separated_cross_factorization (U V : Finset ℕ) {p t f : ℕ}
    (hp : p.Prime) (hf : 0 < f) (hUpos : Positive U) (hVpos : Positive V)
    (hU : ∀ u ∈ U, t + f ≤ u.factorization p)
    (hV : ∀ v ∈ V, v.factorization p ≤ t) :
    (crossProd U V).factorization p = U.card * ∑ v ∈ V, v.factorization p := by
  have hinner : ∀ u ∈ U, 0 < (∏ v ∈ V, (u + v)) := by
    intro u hu
    apply Finset.prod_pos
    intro v hv
    have := hUpos u hu
    omega
  unfold crossProd
  rw [Nat.factorization_prod_apply (fun u hu => (hinner u hu).ne')]
  have heach : ∀ u ∈ U, (∏ v ∈ V, (u + v)).factorization p =
      ∑ v ∈ V, v.factorization p := by
    intro u hu
    rw [Nat.factorization_prod_apply (fun v hv => by
      have := hUpos u hu
      omega)]
    apply Finset.sum_congr rfl
    intro v hv
    apply factorization_add_of_lt hp (hUpos u hu) (hVpos v hv)
    have hu' := hU u hu
    have hv' := hV v hv
    omega
  calc
    (∑ u ∈ U, (∏ v ∈ V, (u + v)).factorization p) =
        ∑ _u ∈ U, ∑ v ∈ V, v.factorization p :=
      Finset.sum_congr rfl heach
    _ = U.card * ∑ v ∈ V, v.factorization p := by simp

/-- The valuation calculation underlying (12), with no product comparison
assumed yet.  The proof counts the two endpoint valuations of each low pair,
so it also works when the numerical order differs from valuation order. -/
theorem separated_grid_valuation_bound (U V : Finset ℕ) (p t f r : ℕ)
    (hp : p.Prime) (hf : 0 < f) (hUpos : Positive U) (hVpos : Positive V)
    (hUc : U.card = r) (hVc : V.card = r)
    (hU : ∀ u ∈ U, t + f ≤ u.factorization p)
    (hV : ∀ v ∈ V, v.factorization p ≤ t) :
    f * r.choose 2 + (crossProd U V).factorization p ≤
      (delta U * delta V).factorization p + r * t := by
  let N := r.choose 2
  let W := ∑ v ∈ V, v.factorization p
  have hNU : (orderedPairs U).card = N := by
    dsimp [N, orderedPairs]
    rw [Finset.card_product_filter_lt, hUc]
  have hNV : (orderedPairs V).card = N := by
    dsimp [N, orderedPairs]
    rw [Finset.card_product_filter_lt, hVc]
  have hUdelta : (t + f) * N ≤ (delta U).factorization p := by
    rw [factorization_delta]
    calc
      (t + f) * N = ∑ _ab ∈ orderedPairs U, (t + f) := by simp [hNU, mul_comm]
      _ ≤ ∑ ab ∈ orderedPairs U, (ab.2 - ab.1).factorization p := by
        apply Finset.sum_le_sum
        intro ab hab
        have hm := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
        have hlt := (Finset.mem_filter.mp hab).2
        exact exponent_le_factorization_diff hp (hUpos _ hm.1) (hUpos _ hm.2) hlt
          (hU _ hm.1) (hU _ hm.2)
  have hVdelta : (∑ ab ∈ orderedPairs V,
      (ab.1.factorization p + ab.2.factorization p)) ≤
        (delta V).factorization p + t * N := by
    have hpwise : ∀ ab ∈ orderedPairs V,
        ab.1.factorization p + ab.2.factorization p ≤
          (ab.2 - ab.1).factorization p + t := by
      intro ab hab
      have hm := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
      have hlt := (Finset.mem_filter.mp hab).2
      have hmin : min (ab.1.factorization p) (ab.2.factorization p) ≤
          (ab.2 - ab.1).factorization p :=
        exponent_le_factorization_diff hp (hVpos _ hm.1) (hVpos _ hm.2) hlt
          (min_le_left _ _) (min_le_right _ _)
      have h1 := hV _ hm.1
      have h2 := hV _ hm.2
      omega
    calc
      (∑ ab ∈ orderedPairs V, (ab.1.factorization p + ab.2.factorization p)) ≤
          ∑ ab ∈ orderedPairs V, ((ab.2 - ab.1).factorization p + t) :=
        Finset.sum_le_sum hpwise
      _ = (delta V).factorization p + t * N := by
        rw [Finset.sum_add_distrib, ← factorization_delta]
        simp [hNV, mul_comm]
  have hweight : (∑ ab ∈ orderedPairs V,
      (ab.1.factorization p + ab.2.factorization p)) + W = r * W := by
    simpa [W, hVc] using orderedPairs_endpoint_sum V (fun z => z.factorization p)
  have hW : W ≤ r * t := by
    calc
      W ≤ ∑ _v ∈ V, t := Finset.sum_le_sum hV
      _ = r * t := by simp [hVc, mul_comm]
  have hcross : (crossProd U V).factorization p = r * W := by
    simpa [W, hUc] using separated_cross_factorization U V hp hf hUpos hVpos hU hV
  have hD : (delta U * delta V).factorization p =
      (delta U).factorization p + (delta V).factorization p := by
    rw [Nat.factorization_mul (delta_pos U).ne' (delta_pos V).ne', Finsupp.add_apply]
  rw [hcross, hD]
  dsimp [N] at hUdelta hVdelta
  nlinarith

/- ## Explicit cross-grid comparison and valuation separation -/

/-- The precise natural-number form of the cross-grid prime-part comparison
(4).  This is an explicit theorem hypothesis, not an axiom and not a new
assumption of valuation separation.  For disjoint equal-size subsets `U,V`,
it states `D_p ≤ P_p * (2H)^((k-1)|U|)`. -/
def GridPrimeComparison (S X : Finset ℕ) : Prop :=
  ∀ U V : Finset ℕ, ∀ p : ℕ, p ∈ S → U ⊆ X → V ⊆ X → Disjoint U V →
    U.card = V.card →
    p ^ (delta U * delta V).factorization p ≤
      p ^ (crossProd U V).factorization p *
        (2 * height X) ^ ((S.card - 1) * U.card)

/-- The original two grid inequalities, stated as a single explicit input.
They are only required for disjoint equal-size subsets of the ambient set. -/
def GridProductComparison (X : Finset ℕ) : Prop :=
  ∀ U V : Finset ℕ, U ⊆ X → V ⊆ X → Disjoint U V → U.card = V.card →
    (crossProd U V ∣ delta U * delta V * crossLcm U V ^ U.card) ∧
      delta U * delta V ≤ crossProd U V

/-- Adapter for the two separately stated global grid theorems.  These
hypotheses are not imported from any other submission file. -/
theorem gridProductComparison_of_global (X : Finset ℕ) (hX : Positive X)
    (hdiv : ∀ U V : Finset ℕ, U.card = V.card →
      crossProd U V ∣ delta U * delta V * crossLcm U V ^ U.card)
    (hsize : ∀ U V : Finset ℕ, U.card = V.card → Positive U → Positive V →
      delta U * delta V ≤ crossProd U V) : GridProductComparison X := by
  intro U V hUX hVX hUV hcard
  exact ⟨hdiv U V hcard, hsize U V hcard (fun u hu => hX u (hUX hu))
    (fun v hv => hX v (hVX hv))⟩

lemma supportPart_dvd (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) : supportPart S n ∣ n := by
  calc
    supportPart S n = ∏ p ∈ S ∩ n.primeFactors, p ^ n.factorization p :=
      supportPart_eq_inter_primeFactors S n
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Finset.prod_dvd_prod_of_subset (S ∩ n.primeFactors) n.primeFactors
        (fun p => p ^ n.factorization p) Finset.inter_subset_right
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

lemma supportPart_mul (S : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    supportPart S (a * b) = supportPart S a * supportPart S b := by
  unfold supportPart
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add]

lemma supportPart_pow (S : Finset ℕ) (a k : ℕ) :
    supportPart S (a ^ k) = supportPart S a ^ k := by
  unfold supportPart
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.nsmul_eq_mul, Nat.mul_comm, pow_mul]

lemma supportPart_singleton_mul_erase (S : Finset ℕ) {p : ℕ} (hp : p ∈ S) (n : ℕ) :
    supportPart {p} n * supportPart (S.erase p) n = supportPart S n := by
  simpa [supportPart] using Finset.mul_prod_erase S (fun p => p ^ n.factorization p) hp

lemma supportPart_singleton (p n : ℕ) : supportPart {p} n = p ^ n.factorization p := by
  simp [supportPart]

/-- Deduce the natural primary-part inequality from ordinary divisibility,
smoothness, and the size comparison. -/
lemma primaryPart_mul_le_of_dvd_of_le (S : Finset ℕ) {p D P M m : ℕ}
    (hp : p ∈ S) (hD : 0 < D) (hP : P ∈ Nat.factoredNumbers S) (hM : 0 < M)
    (hdiv : P ∣ D * M ^ m) (hle : D ≤ P) :
    supportPart {p} D ≤ supportPart {p} P * supportPart (S.erase p) M ^ m := by
  let T := S.erase p
  have hP0 : P ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hP
  have hDM0 : D * M ^ m ≠ 0 := (mul_pos hD (pow_pos hM m)).ne'
  have hPsplit : supportPart {p} P * supportPart T P = P := by
    rw [supportPart_singleton_mul_erase S hp, supportPart_eq_self_of_smooth hP]
  have hDpart : supportPart {p} D * supportPart T D ∣ D := by
    rw [supportPart_singleton_mul_erase S hp]
    exact supportPart_dvd S hD.ne'
  have hAway : supportPart T P ∣ supportPart T D * supportPart T M ^ m := by
    have h := supportPart_dvd_supportPart T hP0 hDM0 hdiv
    rw [supportPart_mul T hD.ne' (pow_ne_zero _ hM.ne'), supportPart_pow] at h
    exact h
  have hposT : 0 < supportPart T D := supportPart_pos _ _
  have hMpartpos : 0 < supportPart T D * supportPart T M ^ m :=
    mul_pos hposT (pow_pos (supportPart_pos _ _) _)
  apply Nat.le_of_mul_le_mul_right (c := supportPart T D) _ hposT
  calc
    supportPart {p} D * supportPart T D ≤ D := Nat.le_of_dvd hD hDpart
    _ ≤ P := hle
    _ = supportPart {p} P * supportPart T P := hPsplit.symm
    _ ≤ supportPart {p} P * (supportPart T D * supportPart T M ^ m) :=
      Nat.mul_le_mul_left _ (Nat.le_of_dvd hMpartpos hAway)
    _ = (supportPart {p} P * supportPart T M ^ m) * supportPart T D := by ring

lemma crossProd_eq_prod_product (U V : Finset ℕ) :
    crossProd U V = ∏ uv ∈ U ×ˢ V, (uv.1 + uv.2) := by
  rw [Finset.prod_product]
  rfl

lemma crossProd_smooth (S X U V : Finset ℕ) (hs : SmoothSums S X)
    (hUX : U ⊆ X) (hVX : V ⊆ X) (hUV : Disjoint U V) :
    crossProd U V ∈ Nat.factoredNumbers S := by
  rw [crossProd_eq_prod_product]
  have h1 : (1 : ℕ) ∈ Nat.factoredNumbers S := by
    rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
    simp
  refine Finset.prod_induction _ (fun n => n ∈ Nat.factoredNumbers S)
    (fun _ _ ha hb => Nat.mul_mem_factoredNumbers ha hb) h1 ?_
  intro uv huv
  have hm := Finset.mem_product.mp huv
  have hne : uv.1 ≠ uv.2 := by
    intro h
    have hv : uv.1 ∈ V := h ▸ hm.2
    exact Finset.disjoint_left.mp hUV hm.1 hv
  exact hs uv.1 (hUX hm.1) uv.2 (hVX hm.2) hne

lemma crossLcm_pos (U V : Finset ℕ) (hpos : ∀ u ∈ U, ∀ v ∈ V, 0 < u + v) :
    0 < crossLcm U V := by
  apply Nat.pos_of_ne_zero
  unfold crossLcm
  apply Finset.lcm_ne_zero_iff.mpr
  intro uv huv
  have hm := Finset.mem_product.mp huv
  exact (hpos uv.1 hm.1 uv.2 hm.2).ne'

/-- Every prime-power component of the cross-sum lcm is at most `2H`. -/
lemma crossLcm_primePower_le (U V : Finset ℕ) (H : ℕ)
    (hH : 0 < H) (hU : ∀ u ∈ U, u ≤ H) (hV : ∀ v ∈ V, v ≤ H)
    (hpos : ∀ u ∈ U, ∀ v ∈ V, 0 < u + v) (p : ℕ) :
    p ^ (crossLcm U V).factorization p ≤ 2 * H := by
  by_cases hp : p.Prime
  · by_cases hpairs : (U ×ˢ V).Nonempty
    · have hf : ∀ uv ∈ U ×ˢ V, uv.1 + uv.2 ≠ 0 := by
        intro uv huv
        have hm := Finset.mem_product.mp huv
        exact (hpos uv.1 hm.1 uv.2 hm.2).ne'
      have hv : (crossLcm U V).factorization p =
          (U ×ˢ V).sup (fun uv => (uv.1 + uv.2).factorization p) := by
        exact Finset.factorization_lcm hf p
      obtain ⟨uv, huv, hmax⟩ := Finset.exists_mem_eq_sup
        (U ×ˢ V) hpairs (fun uv => (uv.1 + uv.2).factorization p)
      rw [hv, hmax]
      have hm := Finset.mem_product.mp huv
      have hpart : p ^ (uv.1 + uv.2).factorization p ∣ uv.1 + uv.2 :=
        (hp.pow_dvd_iff_le_factorization (hf uv huv)).mpr le_rfl
      calc
        _ ≤ uv.1 + uv.2 := Nat.le_of_dvd (hpos uv.1 hm.1 uv.2 hm.2) hpart
        _ ≤ 2 * H := by
          have h1 := hU uv.1 hm.1
          have h2 := hV uv.2 hm.2
          omega
    · have hempty : U ×ˢ V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hpairs
      have hlcm : crossLcm U V = 1 := by simp [crossLcm, hempty]
      rw [hlcm]
      simp only [Nat.factorization_one, Finsupp.zero_apply, pow_zero]
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime (crossLcm U V) hp, pow_zero]
    omega

lemma supportPart_crossLcm_le (U V T : Finset ℕ) (H : ℕ)
    (hH : 0 < H) (hU : ∀ u ∈ U, u ≤ H) (hV : ∀ v ∈ V, v ≤ H)
    (hpos : ∀ u ∈ U, ∀ v ∈ V, 0 < u + v) :
    supportPart T (crossLcm U V) ≤ (2 * H) ^ T.card := by
  unfold supportPart
  calc
    _ ≤ ∏ _p ∈ T, 2 * H :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun p _ => crossLcm_primePower_le U V H hH hU hV hpos p)
    _ = _ := Finset.prod_const _

/-- The assumed grid divisibility and size comparison actually imply the
prime-part interface used above.  Thus the valuation-separation bound is
proved from the raw grid product hypotheses, not postulated. -/
theorem gridPrimeComparison_of_gridProduct (S X : Finset ℕ)
    (hX : Positive X) (hH : 0 < height X) (hs : SmoothSums S X)
    (hgrid : GridProductComparison X) : GridPrimeComparison S X := by
  intro U V p hpS hUX hVX hUV hcard
  have hpos : ∀ u ∈ U, ∀ v ∈ V, 0 < u + v := by
    intro u hu v hv
    have hu' := hX u (hUX hu)
    omega
  have hM : supportPart (S.erase p) (crossLcm U V) ≤
      (2 * height X) ^ (S.card - 1) := by
    simpa [Finset.card_erase_of_mem hpS] using
      supportPart_crossLcm_le U V (S.erase p) (height X) hH
        (fun u hu => Finset.le_sup (f := id) (hUX hu))
        (fun v hv => Finset.le_sup (f := id) (hVX hv)) hpos
  have hraw := hgrid U V hUX hVX hUV hcard
  have hpart := primaryPart_mul_le_of_dvd_of_le S hpS (mul_pos (delta_pos U) (delta_pos V))
    (crossProd_smooth S X U V hs hUX hVX hUV) (crossLcm_pos U V hpos) hraw.1 hraw.2
  have h := hpart.trans (Nat.mul_le_mul_left (supportPart {p} (crossProd U V))
    (Nat.pow_le_pow_left hM U.card))
  simpa [supportPart_singleton, pow_mul] using h

/-- The elementary exponent comparison that produces exactly `32k³`. -/
theorem separation_card_of_power (r k H Q : ℕ) (hr : 0 < r) (_hk : 0 < k)
    (hH : 0 < H) (hthreshold : 2 * H ≤ Q ^ (16 * k ^ 2))
    (hpower : Q ^ (r.choose 2) ≤ (2 * H) ^ (k * r)) :
    r - 1 ≤ 32 * k ^ 3 := by
  let N := r.choose 2
  have hbase : 1 < 2 * H := by omega
  have hpowers : (2 * H) ^ N ≤ (2 * H) ^ (16 * k ^ 2 * (k * r)) := by
    calc
      (2 * H) ^ N ≤ (Q ^ (16 * k ^ 2)) ^ N := Nat.pow_le_pow_left hthreshold _
      _ = (Q ^ N) ^ (16 * k ^ 2) := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
      _ ≤ ((2 * H) ^ (k * r)) ^ (16 * k ^ 2) := Nat.pow_le_pow_left hpower _
      _ = (2 * H) ^ (16 * k ^ 2 * (k * r)) := by
        rw [← pow_mul]
        congr 1
        ring
  have hN : N ≤ 16 * k ^ 2 * (k * r) := (Nat.pow_le_pow_iff_right hbase).mp hpowers
  have hpair : 2 * N = r * (r - 1) := by
    dsimp [N]
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
  have hmult : r * (r - 1) ≤ r * (32 * k ^ 3) := by
    calc
      r * (r - 1) = 2 * N := hpair.symm
      _ ≤ 2 * (16 * k ^ 2 * (k * r)) := Nat.mul_le_mul_left 2 hN
      _ = r * (32 * k ^ 3) := by ring
  exact (Nat.mul_le_mul_left_iff hr).mp hmult

/-- A grid prime-part comparison and the valuation calculation imply the
power inequality `p^(f * choose(r,2)) ≤ (2H)^(k*r)`. -/
theorem separated_grid_power_bound (S X U V : Finset ℕ) (p t f r : ℕ)
    (hk : 0 < S.card) (hp : p.Prime) (hpS : p ∈ S)
    (hX : Positive X) (hUX : U ⊆ X) (hVX : V ⊆ X) (hUV : Disjoint U V)
    (hUc : U.card = r) (hVc : V.card = r) (hf : 0 < f)
    (hU : ∀ u ∈ U, t + f ≤ u.factorization p)
    (hV : ∀ v ∈ V, v.factorization p ≤ t)
    (hatt : ∃ v ∈ V, v.factorization p = t)
    (hgrid : GridPrimeComparison S X) :
    (p ^ f) ^ (r.choose 2) ≤ (2 * height X) ^ (S.card * r) := by
  let N := r.choose 2
  let D := (delta U * delta V).factorization p
  let P := (crossProd U V).factorization p
  let B := 2 * height X
  have hUpos : Positive U := fun u hu => hX u (hUX hu)
  have hVpos : Positive V := fun v hv => hX v (hVX hv)
  have hval : f * N + P ≤ D + r * t :=
    separated_grid_valuation_bound U V p t f r hp hf hUpos hVpos hUc hVc hU hV
  have hcmp : p ^ D ≤ p ^ P * B ^ ((S.card - 1) * r) := by
    have h := hgrid U V p hpS hUX hVX hUV (hUc.trans hVc.symm)
    simpa [D, P, B, hUc] using h
  have hmain : p ^ (f * N) ≤ B ^ ((S.card - 1) * r) * p ^ (r * t) := by
    have hexp : p ^ (f * N + P) ≤ p ^ (D + r * t) := Nat.pow_le_pow_right hp.pos hval
    rw [pow_add, pow_add] at hexp
    have hle : p ^ (f * N) * p ^ P ≤
        (B ^ ((S.card - 1) * r) * p ^ (r * t)) * p ^ P := by
      calc
        _ ≤ p ^ D * p ^ (r * t) := hexp
        _ ≤ (p ^ P * B ^ ((S.card - 1) * r)) * p ^ (r * t) :=
          Nat.mul_le_mul_right _ hcmp
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right hle (pow_pos hp.pos _)
  obtain ⟨v, hv, hvt⟩ := hatt
  have hpt : p ^ t ≤ height X := by
    have hvpos := hVpos v hv
    have hdvd : p ^ t ∣ v := (hp.pow_dvd_iff_le_factorization hvpos.ne').mpr (by omega)
    exact (Nat.le_of_dvd hvpos hdvd).trans (Finset.le_sup (f := id) (hVX hv))
  have hptB : p ^ t ≤ B := by dsimp [B]; omega
  have hsum : (S.card - 1) * r + r = S.card * r := by
    have h := Nat.sub_add_cancel (by omega : 1 ≤ S.card)
    nlinarith
  calc
    (p ^ f) ^ (r.choose 2) = p ^ (f * N) := by rw [pow_mul]
    _ ≤ B ^ ((S.card - 1) * r) * p ^ (r * t) := hmain
    _ = B ^ ((S.card - 1) * r) * (p ^ t) ^ r := by
      rw [pow_mul]
      congr 1
      ring
    _ ≤ B ^ ((S.card - 1) * r) * B ^ r :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hptB _)
    _ = (2 * height X) ^ (S.card * r) := by
      rw [← pow_add, hsum]

/-- Valuation separation (12) is **proved**, conditional on the actual grid
comparison (4), not assumed as an independent hypothesis. -/
theorem valuation_separation_bound (S X U V : Finset ℕ) (p t f r : ℕ)
    (hk : 0 < S.card) (hr : 0 < r) (hp : p.Prime) (hpS : p ∈ S)
    (hX : Positive X) (hUX : U ⊆ X) (hVX : V ⊆ X) (hUV : Disjoint U V)
    (hUc : U.card = r) (hVc : V.card = r) (hf : 0 < f)
    (hU : ∀ u ∈ U, t + f ≤ u.factorization p)
    (hV : ∀ v ∈ V, v.factorization p ≤ t)
    (hatt : ∃ v ∈ V, v.factorization p = t)
    (hthreshold : 2 * height X ≤ (p ^ f) ^ (16 * S.card ^ 2))
    (hgrid : GridPrimeComparison S X) :
    r - 1 ≤ 32 * S.card ^ 3 := by
  obtain ⟨v, hv, hvt⟩ := hatt
  have hH : 0 < height X := (hX v (hVX hv)).trans_le (Finset.le_sup (f := id) (hVX hv))
  exact separation_card_of_power r S.card (height X) (p ^ f) hr hk hH hthreshold
    (separated_grid_power_bound S X U V p t f r hk hp hpS hX hUX hVX hUV
      hUc hVc hf hU hV ⟨v, hv, hvt⟩ hgrid)

/-- Equation (12) directly from the original grid divisibility and size
comparison hypotheses, plus positivity and smoothness; no valuation bound is
assumed. -/
theorem valuation_separation_bound_of_gridProduct (S X U V : Finset ℕ) (p t f r : ℕ)
    (hk : 0 < S.card) (hr : 0 < r) (hp : p.Prime) (hpS : p ∈ S)
    (hX : Positive X) (hsmooth : SmoothSums S X)
    (hUX : U ⊆ X) (hVX : V ⊆ X) (hUV : Disjoint U V)
    (hUc : U.card = r) (hVc : V.card = r) (hf : 0 < f)
    (hU : ∀ u ∈ U, t + f ≤ u.factorization p)
    (hV : ∀ v ∈ V, v.factorization p ≤ t)
    (hatt : ∃ v ∈ V, v.factorization p = t)
    (hthreshold : 2 * height X ≤ (p ^ f) ^ (16 * S.card ^ 2))
    (hgrid : GridProductComparison X) :
    r - 1 ≤ 32 * S.card ^ 3 := by
  obtain ⟨v, hv, hvt⟩ := hatt
  have hH : 0 < height X := (hX v (hVX hv)).trans_le (Finset.le_sup (f := id) (hVX hv))
  exact valuation_separation_bound S X U V p t f r hk hr hp hpS hX hUX hVX hUV
    hUc hVc hf hU hV ⟨v, hv, hvt⟩ hthreshold
    (gridPrimeComparison_of_gridProduct S X hX hH hsmooth hgrid)

/-- The forbidden `r = 32k³+2` high/low configurations do not exist. -/
theorem no_separated_sets_of_grid (S X : Finset ℕ) (hX : Positive X)
    (hk : 0 < S.card) (hH : 0 < height X) (hS : ∀ p ∈ S, p.Prime)
    (hgrid : GridPrimeComparison S X) :
    ∀ p ∈ S, NoSeparatedSets X (fun x => x.factorization p)
      (trimR S.card) (trimExponent (height X) S.card p) := by
  intro p hpS U V hUX hVX hUV hUc hVc t hU hV hatt
  let f := trimExponent (height X) S.card p
  let r := trimR S.card
  have hbound := valuation_separation_bound S X U V p t f r hk (trimR_pos _) (hS p hpS) hpS
    hX hUX hVX hUV hUc hVc (trimExponent_pos _ _ _ hH (hS p hpS) hk)
    hU hV hatt (trimExponent_spec _ _ _ (hS p hpS) hk) hgrid
  dsimp [r, trimR] at hbound
  omega

/-- **§4 height contraction**, conditional only on the two explicit external
interfaces: the cross-grid primary-part comparison and the bounded-gcd height
lemma.  In particular, valuation separation is established in this file. -/
theorem height_contraction (S X : Finset ℕ) (B : ℕ)
    (hk : 2 ≤ S.card) (hS : ∀ p ∈ S, p.Prime)
    (hX : Positive X) (hsmooth : SmoothSums S X)
    (hcard : B + trimLoss S.card < X.card)
    (hgrid : GridPrimeComparison S X) (hheight : BoundedGcdHeight S B) :
    ∃ C : Finset ℕ, C ⊆ X ∧ X.card ≤ C.card + trimLoss S.card ∧
      (X \ C).card ≤ trimLoss S.card ∧
      (∀ p ∈ S, ∀ a ∈ C, ∀ b ∈ C,
        a.factorization p ≤ b.factorization p + (trimExponent (height X) S.card p - 1)) ∧
      (∀ z ∈ normalize C, (supportPart S z) ^ (16 * S.card) < 2 * height X) ∧
      (normalize C).card = C.card ∧ Positive (normalize C) ∧
      SmoothSums S (normalize C) ∧ content (normalize C) = 1 ∧
      B < (normalize C).card ∧
      height (normalize C) ^ 4 ≤ (2 : ℕ) ^ (8 * S.card) * (2 * height X) := by
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hXne
  have hH : 0 < height X := (hX x hx).trans_le (Finset.le_sup (f := id) hx)
  exact contraction_of_no_separation S X B hk hS hX hsmooth hcard hheight
    (no_separated_sets_of_grid S X hX (by omega) hH hS hgrid)

/-- The complete §4 result with the original grid divisibility and size
comparison as explicit hypotheses.  The range bounds, strict smooth-part
bounds, normalized primitiveness, exact cardinality loss, and fourth-power
height contraction are all conclusions. -/
theorem height_contraction_of_gridProduct (S X : Finset ℕ) (B : ℕ)
    (hk : 2 ≤ S.card) (hS : ∀ p ∈ S, p.Prime)
    (hX : Positive X) (hsmooth : SmoothSums S X)
    (hcard : B + trimLoss S.card < X.card)
    (hgrid : GridProductComparison X) (hheight : BoundedGcdHeight S B) :
    ∃ C : Finset ℕ, C ⊆ X ∧ X.card ≤ C.card + trimLoss S.card ∧
      (X \ C).card ≤ trimLoss S.card ∧
      (∀ p ∈ S, ∀ a ∈ C, ∀ b ∈ C,
        a.factorization p ≤ b.factorization p + (trimExponent (height X) S.card p - 1)) ∧
      (∀ z ∈ normalize C, (supportPart S z) ^ (16 * S.card) < 2 * height X) ∧
      (normalize C).card = C.card ∧ Positive (normalize C) ∧
      SmoothSums S (normalize C) ∧ content (normalize C) = 1 ∧
      B < (normalize C).card ∧
      height (normalize C) ^ 4 ≤ (2 : ℕ) ^ (8 * S.card) * (2 * height X) := by
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hXne
  have hH : 0 < height X := (hX x hx).trans_le (Finset.le_sup (f := id) hx)
  exact height_contraction S X B hk hS hX hsmooth hcard
    (gridPrimeComparison_of_gridProduct S X hX hH hsmooth hgrid) hheight

end Erdos126Support.Trim
