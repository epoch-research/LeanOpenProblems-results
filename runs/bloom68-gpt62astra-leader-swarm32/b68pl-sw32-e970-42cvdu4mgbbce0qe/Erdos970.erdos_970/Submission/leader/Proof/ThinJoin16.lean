import Submission.Proof.Catalog16
import Submission.Proof.CostMask2

/-!
# Fixed-pattern thinning with an absolute discrepancy target

The vertices of a polynomial from `CostMask2` are actual labels, not slots in a
list of bins. Each squarefree subset of the requested shape is counted once.
In particular there is no permutation or factorial correction at repeated bins.

Exact identities allow signed row weights. The high/low detector is instead
applied to a **nonnegative** observed field; it never applies a one-sided
histogram lemma to the signed difference of observed and model fields.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.ThinJoin16
open Finset
noncomputable section

/-- The common retention probability, one factor per slot, not per distinct bin. -/
def rate (h : ℕ → ℝ) (r : List ℕ) : ℝ := (r.map h).prod

variable {α : Type*} [DecidableEq α] {ι : Type*}

def mask (S : Finset α) (z : α → ℝ) (p : α) : ℝ := if p ∈ S then z p else 0

/-- Actual label sets of the sublists having exactly the indicated cost word. -/
def edges (c : α → ℕ) (l : List α) (r : List ℕ) : Finset (Finset α) :=
  (l.sublists'.toFinset.filter (fun s ↦ r = s.map c)).image List.toFinset

private lemma restore {s l : List α} (hs : s.Sublist l) (hl : l.Nodup) :
    l.filter (fun p ↦ decide (p ∈ s.toFinset)) = s := by
  have hsub : s.Sublist (l.filter (fun p ↦ decide (p ∈ s.toFinset))) :=
    List.sublist_filter_iff.mpr ⟨s, hs, (List.filter_eq_self.mpr (by simp)).symm⟩
  symm
  apply hsub.eq_of_length_le
  rw [← List.toFinset_card_of_nodup (hl.filter _), ← List.toFinset_card_of_nodup (hs.nodup hl)]
  apply card_le_card
  intro p hp
  simpa using (List.mem_filter.mp (List.mem_toFinset.mp hp)).2

lemma hist_edges (c : α → ℕ) (z : α → ℝ) (l : List α) (r : List ℕ) (hl : l.Nodup) :
    Pattern16.hist c z l r = ∑ d ∈ edges c l r, ∏ p ∈ d, z p := by
  classical
  have inj : Set.InjOn (fun s : List α ↦ s.toFinset) (↑(l.sublists'.toFinset.filter (fun s ↦ r = s.map c)) : Set (List α)) := by
    intro s hs t ht he
    have hs' := List.mem_sublists'.mp (List.mem_toFinset.mp (mem_filter.mp hs).1)
    have ht' := List.mem_sublists'.mp (List.mem_toFinset.mp (mem_filter.mp ht).1)
    change s.toFinset = t.toFinset at he
    rw [← restore hs' hl, ← restore ht' hl, he]
  rw [edges, sum_image inj, sum_filter, Pattern16.hist, ← List.sum_toFinset _ (List.nodup_sublists'.mpr hl)]
  apply sum_congr rfl
  intro s hs
  rw [List.prod_toFinset _ ((List.mem_sublists'.mp (List.mem_toFinset.mp hs)).nodup hl)]

lemma mem_edges {c : α → ℕ} {l : List α} {r : List ℕ} {d : Finset α} :
    d ∈ edges c l r ↔ ∃ s : List α, s.Sublist l ∧ r = s.map c ∧ s.toFinset = d := by
  simp [edges, and_assoc]

lemma edge_subset {P : Finset α} {c : α → ℕ} {l : List α} {r : List ℕ}
    (hP : ∀ p ∈ l, p ∈ P) (d : Finset α) (hd : d ∈ edges c l r) : d ⊆ P := by
  obtain ⟨s,hs,_,rfl⟩ := mem_edges.mp hd
  exact fun p hp ↦ hP p (hs.subset (List.mem_toFinset.mp hp))

lemma edge_rate (c : α → ℕ) (l : List α) (r : List ℕ) (h : ℕ → ℝ) (hl : l.Nodup)
    (d : Finset α) (hd : d ∈ edges c l r) : CostMask.wt (h ∘ c) d = rate h r := by
  obtain ⟨s,hs,rfl,rfl⟩ := mem_edges.mp hd
  simp [CostMask.wt, rate, Function.comp_def, List.prod_toFinset _ (hs.nodup hl)]

/-- Full observed field for any fixed core slots `J`. -/
def field (c : α → ℕ) (l : List α) (r : List ℕ) (J : Finset ι) (w : ι → ℝ) (z : ι → α → ℝ) : ℝ :=
  ∑ j ∈ J, w j * Pattern16.hist c (z j) l r

/-- The coefficient is the actual weighted multiplicity of this label set in the row. -/
def coeff (J : Finset ι) (w : ι → ℝ) (z : ι → α → ℝ) (d : Finset α) : ℝ :=
  ∑ j ∈ J, w j * ∏ p ∈ d, z j p

omit [DecidableEq α] in
lemma defect_field (c : α → ℕ) (l : List α) (r : List ℕ) (J : Finset ι) (w : ι → ℝ)
    (z : ι → α → ℝ) (g : α → ℝ) : Catalog16.defect c l r J w z g =
    field c l r J w z - (∑ j ∈ J, w j) * Pattern16.hist c g l r := by
  simp [Catalog16.defect, field, mul_sub, sum_sub_distrib, sum_mul]

lemma field_sum (c : α → ℕ) (l : List α) (r : List ℕ) (J : Finset ι) (w : ι → ℝ)
    (z : ι → α → ℝ) (hl : l.Nodup) : field c l r J w z = ∑ d ∈ edges c l r, coeff J w z d := by
  simp only [field, hist_edges c _ l r hl, mul_sum, coeff]
  rw [sum_comm]

/-- Masking the marks in the very same `Pattern16.hist` is *identical* to evaluating the
f194/f231 polynomial at that mask. No positivity, randomness, balance or independence needed. -/
theorem field_poly (c : α → ℕ) (l : List α) (r : List ℕ) (J : Finset ι) (w : ι → ℝ)
    (z : ι → α → ℝ) (hl : l.Nodup) (S : Finset α) :
    field c l r J w (fun j ↦ mask S (z j)) = SparseMask.poly (edges c l r) (coeff J w z) S := by
  rw [field_sum _ _ _ _ _ _ hl, SparseMask.poly]
  apply sum_congr rfl
  intro d _
  rw [coeff, coeff, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc, mask_product]
where
  mask_product (d : Finset α) (z : α → ℝ) : (∏p ∈ d, mask S z p) = (∏ p ∈ d, z p)*SparseMask.hit d S := by
    simp only [mask, prod_ite_zero, SparseMask.hit]
    by_cases h : d ⊆ S
    · rw [if_pos (show ∀p∈d, p∈S from fun _ hp ↦ h hp), if_pos h, mul_one]
    · rw [if_neg (show ¬∀p∈d, p∈S from fun e ↦ h (by intro p hp; exact e p hp)), if_neg h, mul_zero]

/-- Exact inhomogeneous thinning expectation of the actual empirical histogram. -/
theorem field_mean (P : Finset α) (c : α → ℕ) (l : List α) (r : List ℕ) (J : Finset ι)
    (w : ι → ℝ) (z : ι → α → ℝ) (h : ℕ → ℝ) (hl : l.Nodup) (hP : ∀ p ∈ l, p ∈ P) :
    CostMask.avg P (h ∘ c) (fun S ↦ field c l r J w (fun j ↦ mask S (z j))) = rate h r * field c l r J w z := by
  simp_rw [field_poly _ _ _ _ _ _ hl]
  rw [CostMask.histogram _ _ _ _ (edge_subset hP) (edge_rate c l r h hl), ← field_sum _ _ _ _ _ _ hl]

/-- The *signed* defect also has its exact thinned mean; no sign restriction on `w` or `z`. -/
theorem defect_mean (P : Finset α) (c : α → ℕ) (l : List α) (r : List ℕ) (J : Finset ι)
    (w : ι → ℝ) (z : ι → α → ℝ) (g : α → ℝ) (h : ℕ → ℝ) (hl : l.Nodup) (hP : ∀ p ∈ l, p ∈ P) :
    CostMask.avg P (h ∘ c) (fun S ↦ Catalog16.defect c l r J w (fun j ↦ mask S (z j)) (mask S g)) =
      rate h r * Catalog16.defect c l r J w z g := by
  have hm := field_mean P c l r ({()} : Finset Unit) (fun _ ↦ 1) (fun _ ↦ g) h hl hP
  simp only [field,sum_singleton,one_mul] at hm
  simp_rw [defect_field]
  rw [CostMask.avg_sub, CostMask.avg_times, field_mean _ _ _ _ _ _ _ _ hl hP, hm]
  ring

/-- The one-sided tests, including the zero-field low case from f231. -/
theorem field_tests (P : Finset α) (c : α → ℕ) (l : List α) (r : List ℕ) (J : Finset ι)
    (w : ι → ℝ) (z : ι → α → ℝ) (h : ℕ → ℝ) (δ : ℝ) (hl : l.Nodup) (hP : ∀ p ∈ l, p ∈ P)
    (h0 : ∀ p ∈ P, 0 ≤ h (c p)) (h1 : ∀ p ∈ P, h (c p) ≤ 1) (hw : ∀ j ∈ J, 0 ≤ w j)
    (hz : ∀ j ∈ J, ∀ p ∈ P, 0 ≤ z j p) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hR : 0 < rate h r) :
    (0 < field c l r J w z → δ*rate h r ≤ CostMask.pr P (h ∘ c) (fun S ↦
      (1-δ)*rate h r*field c l r J w z ≤ field c l r J w (fun j ↦ mask S (z j)))) ∧
    δ/(1+δ) ≤ CostMask.pr P (h ∘ c) (fun S ↦ field c l r J w (fun j ↦ mask S (z j)) ≤
      (1+δ)*rate h r*field c l r J w z) := by
  have ha (d) (hd : d ∈ edges c l r) : 0 ≤ coeff J w z d :=
    sum_nonneg (fun j hj ↦ mul_nonneg (hw j hj) (prod_nonneg (fun p hp ↦ hz j hj p (edge_subset hP d hd hp))))
  simp_rw [field_poly _ _ _ _ _ _ hl, field_sum c l r J w z hl]
  exact ⟨CostMask.high_histogram _ _ _ _ (edge_subset hP) h0 h1 ha hδ1 hR.le (edge_rate c l r h hl),
    CostMask.low_histogram _ _ _ _ (edge_subset hP) h0 h1 ha (by linarith) hR (edge_rate c l r h hl)⟩

omit [DecidableEq α] in
/-- Map a histogram to the natural labels without changing either the order or the marks. -/
theorem hist_map {β : Type*} (e : α → β) (c : β → ℕ) (z : β → ℝ) (l : List α) (r : List ℕ) :
    Pattern16.hist c z (l.map e) r = Pattern16.hist (c ∘ e) (z ∘ e) l r := by
  simp [Pattern16.hist, List.sublists'_map, List.map_map, Function.comp_def]

/-- Uniform Euler histogram cap from the supplied bin masses; no bound on the
observed histogram is assumed. Ordered injective choices are dominated by the
unrestricted tensor, and the multiplicity of each matching sublist is at least one. -/
theorem model_bound [Fintype α] (c : α → ℕ) (l : List α) (r : List ℕ) (g : α → ℝ) (B : ℝ)
    (hl : l.Nodup) (hfull : ∀p, p ∈ l) (ho : l.Pairwise (fun p q ↦ c q ≤ c p))
    (hr : r.Pairwise (·≥·)) (hg : ∀p, 0 ≤ g p) (hb : ∀ k ∈ r, Center16.bin c g k ≤ B) :
    0 ≤ Pattern16.hist c g l r ∧ Pattern16.hist c g l r ≤ B^r.length := by
  classical
  have h0 : 0 ≤ Pattern16.hist c g l r := by
    rw [hist_edges _ _ _ _ hl]; exact sum_nonneg fun _ _ ↦ prod_nonneg fun p _ ↦ hg p
  let v := Adapter16.weight c g r
  have hv i p : 0 ≤ v i p := by dsimp [v, Adapter16.weight]; split <;> simp [hg]
  have hm : 1 ≤ (Adapter16.mult r : ℝ) := by exact_mod_cast Adapter16.mult_pos r
  refine ⟨h0,(le_mul_of_one_le_left h0 hm).trans ?_⟩
  rw [← Adapter16.ordered_hist c g l r hl hfull ho hr]
  calc
    Color16.ordered v ≤ ∑ f : Fin r.length → α, ∏ i, v i (f i) := by
      apply sum_le_sum; intro f _; split_ifs <;> simp [prod_nonneg fun k _ ↦ hv k (f k)]
    _ = ∏ i, ∑ p, v i p := (Fintype.prod_sum ..).symm
    _ ≤ ∏ _i : Fin r.length, B := prod_le_prod (fun i _ ↦ sum_nonneg fun p _ ↦ hv i p)
      (fun i _ ↦ hb _ (r.get_mem i))
    _ = _ := by simp

/-- One simultaneous additive budget as in `CostMask.tested_affordable`.
This also allows tests unrelated to the center, for example a log-signature. -/
structure Budget (α : Type*) where
  cost : α → ℝ
  tol : ℝ
  cap : ℝ
  base : ℝ

namespace Budget

def Valid (b : Budget α) (P : Finset α) (ρ : α → ℝ) : Prop :=
  0 ≤ b.tol ∧ b.tol ≤ 1 ∧ 0 < b.cap ∧ (∀ p ∈ P, 0 ≤ b.cost p ∧ b.cost p ≤ b.cap) ∧
    (∑ p ∈ P, ρ p * b.cost p) ≤ b.base

def Good (b : Budget α) (P : Finset α) (ρ : α → ℝ) (S : Finset α) : Prop :=
  |(∑ p ∈ S, b.cost p) - ∑ p ∈ P, ρ p * b.cost p| < b.tol * b.base

def loss (b : Budget α) : ℝ := 2*Real.exp (-(b.tol^2)*b.base/(4*b.cap))

lemma gate (P : Finset α) (ρ : α → ℝ) (h0 : ∀ p ∈ P, 0 ≤ ρ p) (h1 : ∀ p ∈ P, ρ p ≤ 1)
    (K : Finset κ) (b : κ → Budget α) (hb : ∀ k ∈ K, (b k).Valid P ρ) (E : Finset α → Prop) {a : ℝ}
    (hp : a ≤ CostMask.pr P ρ E) : a - (∑k ∈ K,(b k).loss) ≤
      CostMask.pr P ρ (fun S ↦ E S ∧ ∀ k ∈ K, (b k).Good P ρ S) :=
  CostMask.tested_affordable P ρ h0 h1 E K (fun k ↦ (b k).cost) (fun k ↦ (b k).tol)
    (fun k ↦ (b k).cap) (fun k ↦ (b k).base) hp (fun k hk ↦ (hb k hk).1)
    (fun k hk ↦ (hb k hk).2.1) (fun k hk ↦ (hb k hk).2.2.1)
    (fun k hk p hpp ↦ ((hb k hk).2.2.2.1 p hpp).1) (fun k hk p hpp ↦ ((hb k hk).2.2.2.1 p hpp).2)
    (fun k hk ↦ (hb k hk).2.2.2.2)
end Budget

lemma pr_mono (P : Finset α) (ρ : α → ℝ) (h0 : ∀ p ∈ P, 0 ≤ ρ p) (h1 : ∀ p ∈ P, ρ p ≤ 1)
    {E F : Finset α → Prop} (h : ∀ S ⊆ P, E S → F S) : CostMask.pr P ρ E ≤ CostMask.pr P ρ F := by
  classical
  apply CostMask.avg_mono P ρ h0 h1
  intro S hS
  by_cases he : E S
  · simp [he, h S hS he]
  · simp [he]; split <;> norm_num

/-- The sparse discrepancy has the **same sign** as the original one and at least
this absolute size. In applications the threshold is strictly positive. -/
def Detects (full threshold sparse : ℝ) : Prop := if 0 ≤ full then threshold ≤ sparse else sparse ≤ -threshold

lemma Detects.abs {full threshold sparse : ℝ} (h : Detects full threshold sparse) : threshold ≤ |sparse| := by
  unfold Detects at h
  split at h
  · exact h.trans (le_abs_self _)
  · exact (le_neg_of_le_neg h).trans (neg_le_abs _)

/-- Transfer the high/low *observed* tests through the budget gate, charging an
absolute center error on the good event. Here `C` bounds the relevant scale, not `F`:
the full observed field `F` is permitted to be arbitrarily large in the high case. -/
theorem raw_detect (P : Finset α) (ρ : α → ℝ) (h0 : ∀p ∈ P, 0 ≤ ρ p) (h1 : ∀p ∈ P, ρ p ≤ 1)
    (K : Finset κ) (b : κ → Budget α) (hb : ∀k∈K, (b k).Valid P ρ)
    (f ctr : Finset α → ℝ) (F C R δ x : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hx : 0 < x) (hC : 0 ≤ C) (hroom : δ*(C+x) ≤ x/4) (hbad : x ≤ |F-C|)
    (hctr : ∀ S ⊆ P, (∀k∈K, (b k).Good P ρ S) → |ctr S - R*C| ≤ R*(x/4))
    (hhi : 0 < F → δ*R ≤ CostMask.pr P ρ (fun S ↦ (1-δ)*R*F ≤ f S))
    (hlo : δ/(1+δ) ≤ CostMask.pr P ρ (fun S ↦ f S ≤ (1+δ)*R*F)) :
    δ/2*R - (∑k∈K,(b k).loss) ≤ CostMask.pr P ρ (fun S ↦ S ⊆ P ∧
      (∀k∈K, (b k).Good P ρ S) ∧ Detects (F-C) (R*(x/2)) (f S - ctr S)) := by
  have hprice := mul_le_mul_of_nonneg_left hroom hR.le
  by_cases hs : 0 ≤ F-C
  · rw [abs_of_nonneg hs] at hbad
    have htest := hhi (by linarith)
    have head : δ/2*R ≤ δ*R := by gcongr; linarith
    refine (Budget.gate P ρ h0 h1 K b hb _ (head.trans htest)).trans (pr_mono P ρ h0 h1 ?_)
    rintro S hS ⟨he,hg⟩
    refine ⟨hS,hg,?_⟩; rw [Detects, if_pos hs]
    have ht := (abs_le.mp (hctr S hS hg)).2
    have hf := mul_le_mul_of_nonneg_left (show C+x ≤ F by linarith) (mul_nonneg (sub_nonneg.mpr hd1) hR.le)
    nlinarith only [ht,he,hf,hprice]
  · rw [abs_of_neg (lt_of_not_ge hs)] at hbad
    have head : δ/2*R ≤ δ/(1+δ) := calc
      _ ≤ δ/2 := mul_le_of_le_one_right (by positivity) hR1
      _ ≤ _ := div_le_div_of_nonneg_left hd.le (by linarith) (by linarith)
    refine (Budget.gate P ρ h0 h1 K b hb _ (head.trans hlo)).trans (pr_mono P ρ h0 h1 ?_)
    rintro S hS ⟨he,hg⟩
    refine ⟨hS,hg,?_⟩; rw [Detects, if_neg hs]
    have ht := (abs_le.mp (hctr S hS hg)).1
    have hf := mul_le_mul_of_nonneg_left (show F ≤ C-x by linarith) hR.le
    have hf' := mul_le_mul_of_nonneg_left (show F ≤ C+x by linarith) (mul_nonneg hR.le hd.le)
    nlinarith only [ht,he,hf,hf',hprice]

end
end Erdos970.ThinJoin16
