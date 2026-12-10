import Submission.Proof.ThinJoin16

/-!
# Economical detection on the actual prime mask

The probability space is exactly the f231 product law on natural subsets of
`P`. The observed marks may, in particular, be divisibility indicators on any
one fixed row of genuine core survivors. No averaging over starts or colors
occurs in this module. Extra signature tests share the **same** mask as the
bin tests. The success fraction depends on the absolute target `ε n V`, an
upper bound for core mass in units of `n V`, and the full-bin model cap, not
on the observed number of prime tuples or on a colored subdensity.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.ThinJoin16
open Finset
noncomputable section

/-- The Euler mark on a natural prime label. -/
def recip (p : ℕ) : ℝ := 1 / (p : ℝ)

/-- Raw, not rescaled, harmonic charge of one cost bin. -/
def charge (c : ℕ → ℕ) (k p : ℕ) : ℝ := if c p = k then recip p else 0

/-- The good mask event which feeds `Center16.budget_center`. -/
def BinsOK (P S : Finset ℕ) (c : ℕ → ℕ) (r : List ℕ) (h : ℕ → ℝ) (η : ℝ) : Prop :=
  ∀ k ∈ r, |(∑ p ∈ S, charge c k p) - h k*(∑ p ∈ P, charge c k p)| ≤ h k*η

/-- The center error per unit of row mass and per unit of retention probability. -/
def centerCost (r : List ℕ) (u B η : ℝ) : ℝ :=
  2*r.length^2*u*B^(r.length+1) + r.length*η*B^r.length

/-- A fixed relative high/low tolerance for an **absolute** target. -/
def slack (r : List ℕ) (ε B : ℝ) : ℝ := ε/(4*(2*B^r.length+ε))

lemma charge_nonneg (c : ℕ → ℕ) (k p : ℕ) : 0 ≤ charge c k p := by
  unfold charge recip; split <;> positivity

lemma nat_bin (P : Finset ℕ) (c : ℕ → ℕ) (k : ℕ) :
    Center16.bin (fun p : P ↦ c p) (fun p ↦ recip p) k = ∑ p ∈ P, charge c k p :=
  sum_coe_sort P (charge c k)

lemma bin_mean (P : Finset ℕ) (c : ℕ → ℕ) (h : ℕ → ℝ) (k : ℕ) :
    (∑ p ∈ P, (h ∘ c) p * charge c k p) = h k * ∑ p ∈ P, charge c k p := by
  rw [mul_sum]; apply sum_congr rfl; intro p _
  by_cases hp : c p = k <;> simp [charge,hp]

/-- The raw bin observations on a natural mask imply the center estimate for
exactly `Catalog16.mark P S recip` on the ambient prime type of the catalog. -/
theorem prime_center (P S : Finset ℕ) (c : ℕ → ℕ) (l : List P) (r : List ℕ) (h : ℕ → ℝ) (u B η : ℝ)
    (hl : l.Nodup) (hfull : ∀p, p ∈ l) (ho : l.Pairwise (fun p q : P ↦ c q ≤ c p)) (hr : r.Pairwise (·≥·))
    (hh : ∀ k, 0 < h k) (hone : ∀p∈P, h (c p) ≤ 1) (hu : 0 ≤ u) (hB : 1 ≤ B) (hη : 0 ≤ η)
    (hatom : ∀p ∈ P, recip p ≤ h (c p)*u) (hbin : ∀ k ∈ r, (∑ p ∈ P, charge c k p)+η ≤ B)
    (hS : S ⊆ P) (hg : BinsOK P S c r h η) :
    |Pattern16.hist (fun p : P ↦ c p) (Catalog16.mark P S recip) l r -
      rate h r * Pattern16.hist (fun p : P ↦ c p) (fun p ↦ recip p) l r| ≤ rate h r * centerCost r u B η := by
  classical
  let S' := S.subtype (· ∈ P)
  have he : Catalog16.mark P S recip = (fun p : P ↦ if p ∈ S' then recip p else 0) := by
    funext p; simp [Catalog16.mark, S']
  rw [he]
  apply Center16.budget_center (c := fun p : P ↦ c p) _ _ (fun p ↦ recip p) _ S' u B η hu hB hη
    hl hfull ho hr hh
  · intro p; refine ⟨by unfold recip; positivity,?_⟩
    exact (hatom p p.2).trans (mul_le_of_le_one_left hu (hone p p.2))
  · intro p _; rw [div_le_iff₀ (hh _), mul_comm]; exact hatom p p.2
  · intro k hk; simpa only [nat_bin] using hbin k hk
  · intro k hk
    have eqs : (∑p∈S', if c p.val = k then recip p.val else 0) = ∑p∈S, charge c k p :=
      sum_subtype_of_mem (charge c k) (fun p hp ↦ hS hp)
    rw [eqs, nat_bin]; exact hg k hk

/-- Use absolute tolerance `h_k η` in each raw bin, not a relative tolerance
with denominator its (possibly zero) observed or full reciprocal mass. -/
def binTest (c : ℕ → ℕ) (h : ℕ → ℝ) (u B η : ℝ) (k : ℕ) : Budget ℕ where
  cost := charge c k
  cap := h k*u
  tol := η/B
  base := h k*B

lemma binTest_valid (P : Finset ℕ) (c : ℕ → ℕ) (h : ℕ → ℝ) (u B η : ℝ) (k : ℕ)
    (hk : 0 < h k) (hu : 0 < u) (hB : 0 < B) (hη : 0 ≤ η) (hηB : η ≤ B)
    (hatom : ∀p ∈ P, recip p ≤ h (c p)*u) (hbin : ∑p∈P, charge c k p ≤ B) :
    (binTest c h u B η k).Valid P (h ∘ c) := by
  refine ⟨div_nonneg hη hB.le,(div_le_one hB).mpr hηB,mul_pos hk hu,?_,?_⟩
  · intro p hp; refine ⟨charge_nonneg ..,?_⟩
    change charge c k p ≤ h k*u
    by_cases he : c p = k
    · simpa only [charge,he,if_true] using (he ▸ hatom p hp : recip p ≤ h k*u)
    · simp [charge,he,mul_nonneg hk.le hu.le]
  · change (∑p∈P, (h ∘ c) p * charge c k p) ≤ h k*B; rw [bin_mean]; exact mul_le_mul_of_nonneg_left hbin hk.le

lemma binTest_good (P S : Finset ℕ) (c : ℕ → ℕ) (h : ℕ → ℝ) (u B η : ℝ) (k : ℕ) (hB : B ≠ 0)
    (hg : (binTest c h u B η k).Good P (h ∘ c) S) :
    |(∑p∈S, charge c k p)-h k*(∑p∈P, charge c k p)| ≤ h k*η := by
  change _ < (η/B)*(h k*B) at hg
  change |(∑p∈S, charge c k p)-(∑p∈P,(h ∘ c) p*charge c k p)| < _ at hg
  rw [bin_mean] at hg
  exact hg.le.trans_eq (by field_simp)

lemma binTest_loss (c : ℕ → ℕ) (h : ℕ → ℝ) (u B η : ℝ) (k : ℕ) (hk : h k ≠ 0) (hB : B ≠ 0) :
    (binTest c h u B η k).loss = 2*Real.exp (-(η^2)/(4*B*u)) := by
  unfold Budget.loss binTest; dsimp only
  congr 2
  by_cases hu : u=0
  · simp [hu]
  · field_simp

/-- Natural-label full data agrees exactly with the subtype enumeration used by catalogs. -/
theorem prime_field (P : Finset ℕ) (c : ℕ → ℕ) (l : List P) (r : List ℕ) (J : Finset ι)
    (w : ι → ℝ) (z : ι → ℕ → ℝ) :
    field c (l.map Subtype.val) r J w z = field (fun p : P ↦ c p) l r J w (fun j p ↦ z j p) := by
  unfold field; simp_rw [hist_map]
  rfl

/-- A genuine sparse catalog defect as a difference of the two natural-label fields. -/
theorem prime_defect (P S : Finset ℕ) (c : ℕ → ℕ) (l : List P) (r : List ℕ) (J : Finset ι)
    (w : ι → ℝ) (z : ι → ℕ → ℝ) :
    Catalog16.defect (fun p : P ↦ c p) l r J w (fun j ↦ Catalog16.mark P S (z j)) (Catalog16.mark P S recip) =
      field c (l.map Subtype.val) r J w (fun j ↦ mask S (z j)) -
        (∑ j ∈ J, w j)*Pattern16.hist (fun p : P ↦ c p) (Catalog16.mark P S recip) l r := by
  rw [defect_field, prime_field]; rfl

/-- Literal catalog-mark specialization of the f231 polynomial identity. -/
theorem prime_poly (P S : Finset ℕ) (c : ℕ → ℕ) (l : List P) (r : List ℕ) (J : Finset ι)
    (w : ι → ℝ) (z : ι → ℕ → ℝ) (hl : l.Nodup) :
    (∑j∈J, w j * Pattern16.hist (fun p : P ↦ c p) (Catalog16.mark P S (z j)) l r) =
      SparseMask.poly (edges c (l.map Subtype.val) r) (coeff J w z) S := by
  rw [← field_poly c _ r J w z (hl.map Subtype.val_injective), prime_field]; rfl

/-- Exact thinned mean of the uncentered, field-weighted observed histogram on
natural prime masks. Signed weights are allowed in this identity. -/
theorem prime_mean (P : Finset ℕ) (c : ℕ → ℕ) (l : List P) (r : List ℕ) (J : Finset ι)
    (w : ι → ℝ) (z : ι → ℕ → ℝ) (h : ℕ → ℝ) (hl : l.Nodup) :
    CostMask.avg P (h ∘ c) (fun S ↦ ∑j∈J, w j*Pattern16.hist (fun p : P ↦ c p)
      (Catalog16.mark P S (z j)) l r) = rate h r *
        (∑j∈J, w j*Pattern16.hist (fun p : P ↦ c p) (fun p ↦ z j p) l r) := by
  have hm := field_mean P c (l.map Subtype.val) r J w z h (hl.map Subtype.val_injective)
    (fun p hp ↦ by obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp; exact q.2)
  simp only [prime_field] at hm; exact hm

/-- The sparse catalog defect has exact mean `rate h r` times the full one under
f231's law on **natural** masks of `P`. This statement also permits signed weights. -/
theorem prime_defect_mean (P : Finset ℕ) (c : ℕ → ℕ) (l : List P) (r : List ℕ) (J : Finset ι)
    (w : ι → ℝ) (z : ι → ℕ → ℝ) (h : ℕ → ℝ) (hl : l.Nodup) :
    CostMask.avg P (h ∘ c) (fun S ↦ Catalog16.defect (fun p : P ↦ c p) l r J w
      (fun j ↦ Catalog16.mark P S (z j)) (Catalog16.mark P S recip)) =
      rate h r * Catalog16.defect (fun p : P ↦ c p) l r J w (fun j p ↦ z j p) (fun p ↦ recip p) := by
  have hd := defect_mean P c (l.map Subtype.val) r J w z recip h (hl.map Subtype.val_injective)
    (fun p hp ↦ by obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp; exact q.2)
  simp only [defect_field,prime_field,hist_map] at hd ⊢
  exact hd

/-- Do not require a sampling upper bound on fictitious bins (such as cost zero).
A nonzero full defect witnesses an actual pattern edge, and the rate is the
product of probabilities only on that edge. -/
lemma rate_bounds_of_bad (P : Finset ℕ) (c : ℕ → ℕ) (l : List P) (r : List ℕ) (J : Finset ι)
    (w : ι → ℝ) (z : ι → ℕ → ℝ) (h : ℕ → ℝ) (hl : l.Nodup) (hh : ∀k, 0 < h k)
    (hone : ∀p∈P, h (c p) ≤ 1)
    (hne : Catalog16.defect (fun p : P ↦ c p) l r J w (fun j p ↦ z j p) (fun p ↦ recip p) ≠ 0) :
    0 < rate h r ∧ rate h r ≤ 1 := by
  let c' (p : P) := c p
  have he : (edges c' l r).Nonempty := by
    by_contra hem
    have hem' := Finset.not_nonempty_iff_eq_empty.mp hem
    apply hne
    change Catalog16.defect c' l r J w _ _ = 0
    simp [Catalog16.defect,hist_edges c' _ l r hl,hem']
  obtain ⟨d,hd⟩ := he
  rw [← edge_rate c' l r h hl d hd, CostMask.wt]
  exact ⟨prod_pos (fun p _ ↦ hh _),prod_le_one (fun p _ ↦ (hh _).le) (fun p _ ↦ hone p p.2)⟩

/-- One positive probability coefficient works on the entire length-bounded dictionary. -/
lemma slack_floor (r : List ℕ) (m : ℕ) (ε B : ℝ) (hm : r.length ≤ m) (hε : 0 < ε) (hB : 1 ≤ B) :
    0 < ε/(16*(2*B^m+ε)) ∧ ε/(16*(2*B^m+ε)) ≤ slack r ε B / 4 := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  refine ⟨by positivity,?_⟩
  rw [slack, div_div]
  apply div_le_div_of_nonneg_left hε.le (by positivity)
  linarith only [pow_le_pow_right₀ hB hm]

/-- On any fixed genuine core row of mass at most `2 n V`, an absolute full
histogram discrepancy of `ε n V` is detected **in its original direction**, with
probability at least `(slack/4) * rate`. The sparse threshold is `rate * ε n V / 2`
against the sampled distinct-prime Euler histogram, not a power of a bin sum.

Two numerical costs must actually be paid: (1) the largest diluted atom and bin
tolerance must make the deterministic center error small at the core mass scale;
(2) all budget tails on the common mask must fit inside the success probability.
The first loss counts positions (including repetitions), the second only distinct
bins, plus arbitrary other costs in `K` such as `log p`.

Take `z j p = if Hit j p then 1 else 0` and `w j = 1` on the genuine surviving
slots `J`. No property of the fixed affine starts or phases is required. -/
theorem fixed_core (P : Finset ℕ) (c : ℕ → ℕ) (l : List P) (r : List ℕ) (J : Finset ι)
    (w : ι → ℝ) (z : ι → ℕ → ℝ) (h : ℕ → ℝ) (n : ℕ) (V ε u B η : ℝ)
    (K : Finset κ) (b : κ → Budget ℕ) (hl : l.Nodup) (hfull : ∀p, p ∈ l)
    (ho : l.Pairwise (fun p q : P ↦ c q ≤ c p)) (hr : r.Pairwise (·≥·))
    (hh : ∀k, 0 < h k) (hone : ∀p∈P, h (c p) ≤ 1) (hw : ∀j∈J, 0 ≤ w j) (hz : ∀j∈J, ∀p∈P, 0 ≤ z j p)
    (hscale : 0 < (n:ℝ)*V) (hmass : (∑j∈J,w j) ≤ 2*((n:ℝ)*V))
    (hε : 0 < ε) (hu : 0 < u) (hB : 1 ≤ B) (hη : 0 ≤ η)
    (hatom : ∀p∈P, recip p ≤ h (c p)*u) (hbin : ∀k∈r, (∑p∈P,charge c k p)+η ≤ B)
    (hcenter : centerCost r u B η ≤ ε/8) (hb : ∀k∈K, (b k).Valid P (h ∘ c))
    (hpaid : r.toFinset.card*(2*Real.exp (-(η^2)/(4*B*u))) + (∑k∈K,(b k).loss) ≤
      slack r ε B/4 * rate h r)
    (hbad : ε*((n:ℝ)*V) ≤ |Catalog16.defect (fun p : P ↦ c p) l r J w (fun j p ↦ z j p) (fun p ↦ recip p)|) :
    slack r ε B/4 * rate h r ≤ CostMask.pr P (h ∘ c) (fun S ↦ S ⊆ P ∧ BinsOK P S c r h η ∧
      (∀k∈K, (b k).Good P (h ∘ c) S) ∧
      Detects (Catalog16.defect (fun p : P ↦ c p) l r J w (fun j p ↦ z j p) (fun p ↦ recip p))
        (rate h r*(ε*((n:ℝ)*V)/2)) (Catalog16.defect (fun p : P ↦ c p) l r J w
          (fun j ↦ Catalog16.mark P S (z j)) (Catalog16.mark P S recip))) := by
  classical
  let L := l.map Subtype.val
  let F := field c L r J w z
  let W := ∑j∈J,w j
  let Q := (n:ℝ)*V
  let R := rate h r
  let δ := slack r ε B
  let C := W * Pattern16.hist (fun p : P ↦ c p) (fun p ↦ recip p) l r
  let f S := field c L r J w (fun j ↦ mask S (z j))
  let ctr S := W * Pattern16.hist (fun p : P ↦ c p) (Catalog16.mark P S recip) l r
  have hR := rate_bounds_of_bad P c l r J w z h hl hh hone (by
    intro hzero; rw [hzero,abs_zero] at hbad; exact (mul_pos hε hscale).not_ge hbad)
  have hW : 0 ≤ W := sum_nonneg hw
  have hB0 := lt_of_lt_of_le zero_lt_one hB
  have bb k (hk : k ∈ r) : (∑p∈P,charge c k p) ≤ B := by linarith only [hbin k hk, hη]
  have hm := model_bound (fun p : P ↦ c p) l r (fun p ↦ recip p) B hl hfull ho hr
    (fun p ↦ by unfold recip; positivity) (fun k hk ↦ (nat_bin P c k).le.trans (bb k hk))
  have hC0 : 0 ≤ C := mul_nonneg hW hm.1
  have hCup : C ≤ 2*Q*B^r.length := mul_le_mul hmass hm.2 hm.1 (by positivity)
  have hplus : 0 < 2*B^r.length+ε := by positivity
  have hd : 0 < δ := div_pos hε (by positivity)
  have hd1 : δ ≤ 1 := by
    apply (div_le_one (mul_pos (by norm_num : (0:ℝ)<4) hplus)).mpr
    linarith [pow_nonneg hB0.le r.length]
  have hroom : δ*(C+ε*Q) ≤ (ε*Q)/4 := calc
    _ ≤ δ*((2*B^r.length+ε)*Q) := mul_le_mul_of_nonneg_left (by linarith only [hCup]) hd.le
    _ = _ := by dsimp only [δ,slack]; field_simp [hplus.ne']
  have hD : Catalog16.defect (fun p : P ↦ c p) l r J w (fun j p ↦ z j p) (fun p ↦ recip p) = F-C := by
    rw [defect_field, ← prime_field]
  rw [hD] at hbad ⊢
  have hl' : L.Nodup := hl.map Subtype.val_injective
  have hP : ∀p∈L, p∈P := by intro p hp; obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp; exact q.2
  have hh0 (p : ℕ) (_ : p ∈ P) : 0 ≤ (h ∘ c) p := (hh _).le
  have hh1 (p : ℕ) (hp : p ∈ P) : (h ∘ c) p ≤ 1 := hone p hp
  obtain ⟨hi,lo⟩ := field_tests P c L r J w z h δ hl' hP hh0 hh1 hw hz hd.le hd1 hR.1
  let A := r.toFinset.disjSum K
  let a : ℕ ⊕ κ → Budget ℕ := Sum.elim (binTest c h u B η) b
  have ha (k) (hk : k ∈ A) : (a k).Valid P (h ∘ c) := by
    cases k with
    | inr i => exact hb i (inr_mem_disjSum.mp hk)
    | inl i =>
      have hri := List.mem_toFinset.mp (inl_mem_disjSum.mp hk)
      have hz0 : 0 ≤ ∑p∈P, charge c i p := sum_nonneg (fun p _ ↦ charge_nonneg ..)
      exact binTest_valid P c h u B η i (hh i) hu hB0 hη (by linarith only [hz0,hbin i hri]) hatom (bb i hri)
  have hbins (S : Finset ℕ) (hg : ∀ k∈A, (a k).Good P (h ∘ c) S) : BinsOK P S c r h η := by
    intro k hk; exact binTest_good P S c h u B η k hB0.ne'
      (hg (.inl k) (inl_mem_disjSum.mpr (List.mem_toFinset.mpr hk)))
  have hctr (S : Finset ℕ) (hS : S ⊆ P) (hg : ∀ k∈A, (a k).Good P (h ∘ c) S) :
      |ctr S - R*C| ≤ R*((ε*Q)/4) := by
    have he := prime_center P S c l r h u B η hl hfull ho hr hh hone hu.le hB hη hatom hbin hS (hbins S hg)
    have he0 : 0 ≤ centerCost r u B η := by unfold centerCost; positivity
    calc |ctr S - R*C| = W*|Pattern16.hist (fun p : P ↦ c p) (Catalog16.mark P S recip) l r -
          R*Pattern16.hist (fun p : P ↦ c p) (fun p ↦ recip p) l r| := by
            dsimp only [ctr,C]; rw [show ∀ x y : ℝ, W*x - R*(W*y) = W*(x-R*y) by intros; ring, abs_mul,abs_of_nonneg hW]
         _ ≤ W*(R*centerCost r u B η) := mul_le_mul_of_nonneg_left he hW
         _ ≤ (2*Q)*(R*(ε/8)) := mul_le_mul hmass (mul_le_mul_of_nonneg_left hcenter hR.1.le)
            (mul_nonneg hR.1.le he0) (by positivity)
         _ = _ := by ring
  have out := raw_detect P (h ∘ c) hh0 hh1 A a ha f ctr F C R δ (ε*Q) hR.1 hR.2 hd hd1
    (mul_pos hε hscale) hC0 hroom hbad hctr hi lo
  have paid : (∑k∈A,(a k).loss) ≤ δ/4*R := by
    rw [show A = r.toFinset.disjSum K from rfl, sum_disjSum]
    change (∑k∈r.toFinset,(binTest c h u B η k).loss) + _ ≤ _
    simp only [binTest_loss c h u B η _ (hh _).ne' hB0.ne', sum_const,nsmul_eq_mul]
    exact hpaid
  refine le_trans (show δ/4*R ≤ δ/2*R - (∑k∈A,(a k).loss) by linarith only [paid])
    (out.trans (pr_mono P (h ∘ c) hh0 hh1 ?_))
  rintro S _ ⟨hS,hg,hs⟩
  refine ⟨hS,hbins S hg,fun k hk ↦ hg (.inr k) (inr_mem_disjSum.mpr hk),?_⟩
  rw [prime_defect]; exact hs

end
end Erdos970.ThinJoin16
