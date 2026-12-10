import FormalConjecturesUtil

/-! # Weighted rich-query energy via a finite dual cutting

A cut with small *crossed query mass* suffices: choose query mass proportional to
squared query load. No bound on the number of cells crossed by an individual query
and no explicit rate of growth of the number of cells is needed.
-/

noncomputable section
namespace Erdos104.CutEnergy
open Finset

variable {X Q J : Type*} [DecidableEq X]

/-- Weight of a single label visible to a query. -/
def val (hit : Q → Finset X) (w : X → ℝ) (q : Q) (a : X) : ℝ := if a ∈ hit q then w a else 0

/-- Total weight visible to a query in a given finite cell. -/
def load (hit : Q → Finset X) (w : X → ℝ) (s : Finset X) (q : Q) : ℝ :=
  ∑ a ∈ s, val hit w q a

private lemma val_bounds (hit : Q → Finset X) (w : X → ℝ) (q : Q) {a : X} (hw : 0 ≤ w a) :
    0 ≤ val hit w q a ∧ val hit w q a ≤ w a := by unfold val; split <;> simp_all

private lemma load_bounds (hit : Q → Finset X) (w : X → ℝ) (s : Finset X)
    (hw : ∀ i ∈ s, 0 ≤ w i) (q : Q) : 0 ≤ load hit w s q ∧ load hit w s q ≤ ∑ a ∈ s, w a :=
  ⟨sum_nonneg fun i hi => (val_bounds hit w q (hw i hi)).1,
    sum_le_sum fun i hi => (val_bounds hit w q (hw i hi)).2⟩

private lemma sq_expand (s : Finset X) (f : X → ℝ) :
    (∑ a ∈ s, f a)^2 = (∑ a ∈ s, f a ^ 2) +
      ∑ a ∈ s, ∑ b ∈ s, if a = b then 0 else f a * f b := by
  rw [sq, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  calc
    _ = ∑ b ∈ s, ((if a = b then f a^2 else 0) + (if a = b then 0 else f a*f b)) := by
      apply sum_congr rfl
      intro b hb; by_cases h : a = b <;> simp [h, sq]
    _ = _ := by rw [sum_add_distrib]; simp [ha]

/-- Pair-counting bound after removing the diagonal contribution of heavy individual labels. -/
theorem pair_budget (s : Finset X) (P : Finset Q) (hit : Q → Finset X) (w : X → ℝ)
    (T : ℝ) (D : ℕ) (hw : ∀ a ∈ s, 0 ≤ w a ∧ w a ≤ T)
    (hcap : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (P.filter (fun q => a ∈ hit q ∧ b ∈ hit q)).card ≤ D)
    (hh : ∀ q ∈ P, 2*T ≤ load hit w s q) :
    ∑ q ∈ P, (load hit w s q)^2 ≤ 2*D*(∑ a ∈ s, w a)^2 := by
  classical
  let v := val hit w
  let g (q : Q) (a b : X) := if a = b then 0 else v q a * v q b
  have hlarge (q : Q) (hq : q ∈ P) : (load hit w s q)^2 ≤ 2 * ∑ a ∈ s, ∑ b ∈ s, g q a b := by
    have hdiag : ∑ a ∈ s, (v q a)^2 ≤ T * load hit w s q := by
      unfold load; rw [mul_sum]
      apply sum_le_sum; intro a ha
      have hv := val_bounds hit w q (hw a ha).1
      exact (sq (v q a)) ▸ mul_le_mul_of_nonneg_right (hv.2.trans (hw a ha).2) hv.1
    have he : (load hit w s q)^2 = (∑ a ∈ s, v q a ^ 2) + ∑ a ∈ s, ∑ b ∈ s, g q a b := sq_expand _ _
    nlinarith [mul_nonneg (sub_nonneg.mpr (hh q hq)) (load_bounds hit w s (fun i hi => (hw i hi).1) q).1]
  have hpair (a : X) (ha : a ∈ s) (b : X) (hb : b ∈ s) : (∑ q ∈ P, g q a b) ≤ D*(w a*w b) := by
    have hn := mul_nonneg (hw a ha).1 (hw b hb).1
    by_cases heq : a = b
    · simpa [g, heq] using mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hn
    calc
      _ = ∑ q ∈ P, if a ∈ hit q ∧ b ∈ hit q then w a * w b else 0 := by
        refine sum_congr rfl fun q _ => ?_
        by_cases h1 : a ∈ hit q <;> by_cases h2 : b ∈ hit q <;> simp [g, v, val, heq, h1, h2]
      _ = ((P.filter (fun q => a ∈ hit q ∧ b ∈ hit q)).card : ℝ) * (w a * w b) := by rw [← sum_filter]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcap a ha b hb heq)) hn
  calc
    _ ≤ ∑ q ∈ P, 2 * ∑ a ∈ s, ∑ b ∈ s, g q a b := sum_le_sum hlarge
    _ = 2 * ∑ a ∈ s, ∑ b ∈ s, ∑ q ∈ P, g q a b := by
      rw [← mul_sum, sum_comm (s := P) (t := s)]
      congr 1; apply sum_congr rfl; intro a ha; rw [sum_comm]
    _ ≤ 2 * ∑ a ∈ s, ∑ b ∈ s, D * (w a * w b) := by
      gcongr with a ha b hb; apply hpair <;> assumption
    _ = _ := by simp only [← mul_sum, ← sum_mul, ← mul_assoc, sq]

/-- A large load (greater than twice a label weight) uses two different labels. -/
private lemma two_labels (s : Finset X) (w : X → ℝ) (hit : Q → Finset X) {T : ℝ}
    (hT : 0 ≤ T) (hw : ∀ a ∈ s, 0 ≤ w a ∧ w a ≤ T) {q : Q}
    (hq : 2*T < load hit w s q) : ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  by_contra! h
  have hc := card_le_one_iff.mpr (fun {a b} ha hb => h a ha b hb)
  have hn := (load_bounds hit w s (fun i hi => (hw i hi).1) q).2
  have h' : ∑ i ∈ s, w i ≤ s.card * T := (sum_le_sum (fun i hi => (hw i hi).2)).trans_eq (by simp)
  have hc' : (s.card : ℝ) ≤ 1 := by exact_mod_cast hc
  linarith [mul_le_mul_of_nonneg_right hc' hT]

/-- Square-load energy on a truncated family of queries. The partition may vary with
all the data, including the loads. Each cell pays only for queries that actually cross
it. `hit`, `P`, and the cells need not have any special geometry here. -/
theorem cut_energy (P : Finset Q) (cells : Finset J) (block : J → Finset X)
    (hit : Q → Finset X) (w : X → ℝ) (cross : J → Q → Prop) [DecidableRel cross]
    (H : Q → ℝ) (T U ε n : ℝ) (D : ℕ) (hT : 0 ≤ T) (hU : 0 ≤ U) (hε : 0 ≤ ε)
    (hw : ∀ j ∈ cells, ∀ i ∈ block j, 0 ≤ w i ∧ w i ≤ T)
    (hn : ∑ j ∈ cells, ∑ a ∈ block j, w a ≤ n)
    (hs : ∀ q ∈ P, H q ≤ ∑ j ∈ cells, load hit w (block j) q)
    (hlo : ∀ q ∈ P, 4*cells.card*T ≤ H q) (hhi : ∀ q ∈ P, H q ≤ U)
    (hcap : ∀ a b : X, a ≠ b → (P.filter (fun q => a ∈ hit q ∧ b ∈ hit q)).card ≤ D)
    (hcross : ∀ j ∈ cells, (∑ q ∈ P with cross j q, H q ^ 2) ≤ ε * ∑ q ∈ P, H q ^ 2)
    (hfull : ∀ j ∈ cells, ∀ q ∈ P, ¬cross j q → block j ⊆ hit q ∨ Disjoint (block j) (hit q)) :
    ∑ q ∈ P, H q^2 ≤ 4*D*U*n + 8*D*ε*n^2 := by
  classical
  let M := ∑ q ∈ P, H q^2
  let nj (j : J) := ∑ a ∈ block j, w a
  let a (j : J) := load hit w (block j)
  have hm : 0 ≤ M := sum_nonneg (fun _ _ => sq_nonneg _)
  have hjn (j : J) (hj : j ∈ cells) : 0 ≤ nj j := sum_nonneg fun i hi => (hw j hj i hi).1
  have hn' : 0 ≤ n := (sum_nonneg hjn).trans hn
  have hH (q : Q) (hq : q ∈ P) : 0 ≤ H q := le_trans (by positivity) (hlo q hq)
  let B (j : J) := P.filter (fun q => 2*T < a j q)
  let C (j : J) := (B j).filter (fun q => cross j q)
  let N (j : J) := (B j).filter (fun q => ¬cross j q)
  have hsub (j : J) : B j ⊆ P := filter_subset ..
  have hcsub (j : J) : C j ⊆ B j := filter_subset ..
  have hnsub (j : J) : N j ⊆ B j := filter_subset ..
  have hmass (j : J) (hj : j ∈ cells) : ∑ q ∈ B j, a j q ^ 2 ≤ 2*D*(nj j)^2 :=
    pair_budget _ _ _ _ T D (hw j hj) (fun i _ l _ hil =>
      (card_le_card (filter_subset_filter _ (hsub j))).trans (hcap i l hil))
      (fun q hq => (mem_filter.mp hq).2.le)
  have hCM (j : J) (hj : j ∈ cells) : (∑ q ∈ C j, H q * a j q) ≤
      (Real.sqrt M * Real.sqrt ε * Real.sqrt (2*D)) * nj j := by
    have h1 : ∑ q ∈ C j, H q ^ 2 ≤ ε*M :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (hsub j)) (fun _ _ _ => sq_nonneg _)).trans
        (hcross j hj)
    have h2 : ∑ q ∈ C j, a j q ^ 2 ≤ 2*D*(nj j)^2 :=
      (sum_le_sum_of_subset_of_nonneg (hcsub j) (fun _ _ _ => sq_nonneg _)).trans (hmass j hj)
    calc
      _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt (C j) H (a j)
      _ ≤ Real.sqrt (ε*M) * Real.sqrt (2*D*(nj j)^2) := by gcongr
      _ = _ := by
        rw [Real.sqrt_mul hε, Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2*D), Real.sqrt_sq (hjn j hj)]; ring
  have hNM (j : J) (hj : j ∈ cells) : (∑ q ∈ N j, H q * a j q) ≤ (D*U) * nj j := by
    by_cases hem : (N j).Nonempty
    · obtain ⟨q,hq⟩ := hem
      obtain ⟨i, hi, l, hl, hil⟩ := two_labels _ _ _ hT (hw j hj) (mem_filter.mp (hnsub j hq)).2
      have hcontains (q : Q) (hq : q ∈ N j) : block j ⊆ hit q := by
        obtain ⟨hb, hnc⟩ := mem_filter.mp hq
        rcases hfull j hj q (hsub j hb) hnc with hd|hd
        · exact hd
        · have hz : a j q = 0 := sum_eq_zero fun i hi => if_neg (Finset.disjoint_left.mp hd hi)
          have hlt := (mem_filter.mp hb).2
          linarith
      have hNc : (N j).card ≤ D := (card_le_card (fun u hu =>
        mem_filter.mpr ⟨hsub j (hnsub j hu),hcontains u hu hi,hcontains u hu hl⟩)).trans (hcap i l hil)
      calc
        _ ≤ ∑ _q ∈ N j, U * nj j := by
          exact sum_le_sum fun p hp => mul_le_mul (hhi p (hsub j (hnsub j hp)))
            (load_bounds hit w _ (fun i hi => (hw j hj i hi).1) p).2
            (load_bounds hit w _ (fun i hi => (hw j hj i hi).1) p).1 hU
        _ = (N j).card * (U*nj j) := by simp
        _ ≤ D * (U*nj j) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNc) (mul_nonneg hU (hjn j hj))
        _ = _ := by ring
    · rw [not_nonempty_iff_eq_empty.mp hem, sum_empty]; positivity [hjn j hj]
  have hsplit (q : Q) (hq : q ∈ P) :
      (H q)^2 ≤ (H q)^2 / 2 + ∑ j ∈ cells, if 2*T < a j q then H q * a j q else 0 := by
    have h1 : ∑ j ∈ cells, H q * a j q ≤ ∑ j ∈ cells,
        ((if 2*T < a j q then H q * a j q else 0) + H q*(2*T)) :=
      sum_le_sum fun j _ => by
        split_ifs with h
        · linarith [mul_nonneg (hH q hq) hT]
        · simpa using mul_le_mul_of_nonneg_left (le_of_not_gt h) (hH q hq)
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h1
    linarith [mul_le_mul_of_nonneg_left (hs q hq) (hH q hq),
      mul_le_mul_of_nonneg_left (hlo q hq) (hH q hq)]
  have hj (j : J) (hj : j ∈ cells) :
      (∑ q ∈ P, if 2*T < a j q then H q * a j q else 0) ≤
        (Real.sqrt M * Real.sqrt ε * Real.sqrt (2*D) + D*U) * nj j := by
    rw [← sum_filter, add_mul]
    exact ((sum_filter_add_sum_filter_not (B j) (cross j) (fun q => H q * a j q)).symm.le).trans
      (add_le_add (hCM j hj) (hNM j hj))
  have htot := sum_le_sum hsplit
  simp only [sum_add_distrib, ← sum_div, sum_comm (s := P) (t := cells)] at htot
  have hsum := sum_le_sum hj
  rw [← mul_sum] at hsum
  change M ≤ _ at htot
  have hM : M ≤ M/2 + (Real.sqrt M * Real.sqrt ε * Real.sqrt (2*D) + D*U) * n := by
    calc
      _ ≤ _ := htot
      _ ≤ _ := add_le_add (le_refl _) (hsum.trans (mul_le_mul_of_nonneg_left hn (by positivity)))
  have hy : (Real.sqrt ε * Real.sqrt (2*D) * n)^2 = ε * (2*D) * n^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hε, Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt M/2 - Real.sqrt ε * Real.sqrt (2*D) * n), hy,
    Real.sq_sqrt hm]

/-- A query has both answers on points in the same part. -/
def Mixed (I : Q → X → Prop) (S : Finset X) {C : Type*} (c : X → C) (j : C) (q : Q) : Prop :=
  (∃ x ∈ S, c x = j ∧ I q x) ∧ (∃ y ∈ S, c y = j ∧ ¬ I q y)

/-- Qualitative dual cutting, for arbitrary probability weights on queries. -/
def HasCuts (I : Q → X → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ K : ℕ, ∀ (P : Finset Q) (S : Finset X) (μ : Q → ℝ),
    (∀ q ∈ P, 0 ≤ μ q) → (∑ q ∈ P, μ q) = 1 →
    ∃ c : X → Fin K, ∀ j, ∀ B : Finset Q, B ⊆ P → (∀ q ∈ B, Mixed I S c j q) → ∑ q ∈ B, μ q ≤ ε

/-- Normalize by rich-pair energy itself. The cutoff K depends only on the
incidence relation and the prescribed crossing probability ε. -/
theorem HasCuts.energy {I : Q → X → Prop} [DecidableRel I] (h : HasCuts I)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) : ∃ K : ℕ, ∀ (S : Finset X) (P : Finset Q)
      (w : X → ℝ) (T U : ℝ) (D : ℕ), (0 ≤ T) → (0 ≤ U) →
      (∀ i ∈ S, 0 ≤ w i ∧ w i ≤ T) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → (P.filter (fun q => I q a ∧ I q b)).card ≤ D) →
      let H := fun q => ∑ a ∈ S with I q a, w a
      (∀ q ∈ P, K*T ≤ H q) → (∀ q ∈ P, H q ≤ U) →
      (∑ q ∈ P, H q^2) ≤ 4*D*U*(∑ i ∈ S, w i) + 8*D*ε*(∑ i ∈ S, w i)^2 := by
  classical
  obtain ⟨K, hK⟩ := h ε hε hε'
  refine ⟨4*K, fun S P w T U D hT hU hw hcap => ?_⟩
  let H := fun q => ∑ a ∈ S with I q a, w a
  let M := ∑ q ∈ P, H q^2
  change (∀ q ∈ P, (↑(4*K) : ℝ)*T ≤ H q) → _ → M ≤ _
  intro hlo hhi
  have hpos : 0 ≤ M := sum_nonneg fun _ _ => sq_nonneg _
  have hn : 0 ≤ ∑ i ∈ S, w i := sum_nonneg (fun i hi => (hw i hi).1)
  by_cases hm : M = 0
  · rw [hm]; positivity
  have hm' := lt_of_le_of_ne hpos (Ne.symm hm)
  obtain ⟨c, hc⟩ := hK P S (fun q => H q^2 / M) (fun q _ => div_nonneg (sq_nonneg _) hpos)
    (by rw [← sum_div, show (∑ q ∈ P, H q^2) = M from rfl, div_self hm])
  let block (j : Fin K) := S.filter (fun a => c a = j)
  let hit (q : Q) := S.filter (I q)
  have Hload (q : Q) : H q = load hit w S q := by
    simp only [H, sum_filter, load]; refine sum_congr rfl fun a ha => ?_
    simp only [val, hit, mem_filter, ha, true_and]
  apply cut_energy P univ block hit w (Mixed I S c) H T U ε _ D hT hU hε.le
  · exact fun j _ a ha => hw a (mem_filter.mp ha).1
  · exact (sum_fiberwise S c w).le
  · intro q _; rw [Hload]; exact (sum_fiberwise S c (val hit w q)).symm.le
  · simpa only [card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] using hlo
  · exact hhi
  · intro a b hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [hit,ha,hb,hcap,hab]
  · intro j _
    let B := P.filter (Mixed I S c j)
    have hb := hc j B (filter_subset ..) (fun q hq => (mem_filter.mp hq).2)
    rw [← sum_div, div_le_iff₀ hm'] at hb
    exact hb
  · intro j hj q hq hnq
    by_cases hcj : ∃ x ∈ block j, I q x
    · obtain ⟨x, hx, hxq⟩ := hcj
      left; intro y hy
      refine mem_filter.mpr ⟨(mem_filter.mp hy).1, ?_⟩
      by_contra hny
      exact hnq ⟨⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,hxq⟩,
        y,(mem_filter.mp hy).1,(mem_filter.mp hy).2,hny⟩
    · right; exact disjoint_left.mpr fun a ha hb => hcj ⟨a,ha,(mem_filter.mp hb).2⟩

/-- Arbitrarily little pair mass is spent on loads between a large constant
times the label cap and a small constant times the total label mass. -/
theorem HasCuts.rich_energy {I : Q → X → Prop} [DecidableRel I] (h : HasCuts I)
    (D : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ (R : ℕ) (η : ℝ), 0 < η ∧
      ∀ (S : Finset X) (P : Finset Q) (w : X → ℝ) (T : ℝ), 0 ≤ T →
      (∀ i ∈ S, 0 ≤ w i ∧ w i ≤ T) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → (P.filter (fun q => I q a ∧ I q b)).card ≤ D) →
      let H := fun q => ∑ a ∈ S with I q a, w a
      let n := ∑ i ∈ S, w i
      (∑ q ∈ P with R*T ≤ H q ∧ H q ≤ η*n, H q^2) ≤ δ * n^2 := by
  classical
  let η := min (1/2 : ℝ) (δ/(12*(D+1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨R,hR⟩ := h.energy hη (lt_of_le_of_lt (min_le_left ..) (by norm_num))
  refine ⟨R,η,hη,fun S P w T hT hw hcap => ?_⟩
  let H := fun q => ∑ a ∈ S with I q a, w a
  let n := ∑ i ∈ S, w i
  let B := P.filter (fun q => R*T ≤ H q ∧ H q ≤ η*n)
  have hn : 0 ≤ n := sum_nonneg (fun i hi => (hw i hi).1)
  have h1 := hR S B w T (η*n) D hT (mul_nonneg hη.le hn) hw
    (fun a ha b hb hab => (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (hcap a ha b hb hab))
    (fun _ hq => (mem_filter.mp hq).2.1) (fun _ hq => (mem_filter.mp hq).2.2)
  refine h1.trans ?_
  change 4*D*(η*n)*n + 8*D*η*n^2 ≤ δ*n^2
  have h2 : η*(12*(D+1)) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right (1/2 : ℝ) _)
  calc
    _ = (12*D*η)*n^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end Erdos104.CutEnergy
