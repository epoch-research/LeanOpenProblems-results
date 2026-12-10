import FormalConjecturesUtil
import Submission.Proof.DivSubpower17

/-! Thinning a finite family of prime classes without losing its anomalous rows. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset
namespace Erdos970.SparseMask

variable {ι : Type*} [DecidableEq ι]

/-- Probability of selecting this particular subset in an independent thinning of `P`. -/
def law (P : Finset ι) (h : ℝ) (S : Finset ι) : ℝ := h^S.card * (1-h)^(P\S).card

def avg (P : Finset ι) (h : ℝ) (f : Finset ι → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, law P h S * f S

def hit (d S : Finset ι) : ℝ := if d⊆S then 1 else 0

/-- A finite polynomial counting fully sampled tuples with given multiplicities. -/
def poly (E : Finset (Finset ι)) (a : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ d ∈ E, a d * hit d S

lemma law_nonneg (P S : Finset ι) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    0 ≤ law P h S := mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)

lemma cylinder (P d : Finset ι) (h : ℝ) (hd : d⊆P) :
    avg P h (hit d) = h^d.card := by
  classical
  let u (i : ι) : ℝ := if i ∈ d then 0 else 1-h
  calc
    avg P h (hit d) = ∑ S ∈ P.powerset, (∏ i ∈ S, (fun _ ↦ h) i) * ∏ i ∈ P\S, u i := by
      refine sum_congr rfl fun S _ ↦ ?_
      by_cases hs : d ⊆ S
      · rw [show hit d S = 1 by simp [hit, hs], mul_one, show (∏ i ∈ P\S, u i) = (1-h)^(P\S).card by
          rw [← prod_const]; apply prod_congr rfl; intro i hi
          exact if_neg fun h ↦ (mem_sdiff.mp hi).2 (hs h)]
        simp [law]
      · obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp hs
        have hz : ∏ j ∈ P\S, u j = 0 := prod_eq_zero (mem_sdiff.mpr ⟨hd hi,hni⟩) (if_pos hi)
        simp [hit, hs, hz]
    _ = ∏ i ∈ P, (h + u i) := (prod_add (fun _ ↦ h) u P).symm
    _ = ∏ i ∈ P, (if i ∈ d then h else 1) := by
      refine prod_congr rfl fun i _ ↦ ?_; by_cases hi : i ∈ d <;> simp [u,hi]
    _ = h^d.card := by
      rw [prod_ite_mem P d (fun _ ↦ h), inter_eq_right.mpr hd, prod_const]

lemma avg_one (P : Finset ι) (h : ℝ) : avg P h (fun _ ↦ 1) = 1 := by
  simpa only [show hit (∅ : Finset ι) = fun _ ↦ (1:ℝ) from funext fun S ↦ by simp [hit], card_empty, pow_zero] using cylinder P ∅ h (empty_subset _)

lemma avg_const (P : Finset ι) (h c : ℝ) : avg P h (fun _ ↦ c) = c := by
  have he := avg_one P h
  simp only [avg, mul_one] at he
  simp [avg, ←sum_mul, he]

lemma avg_add (P : Finset ι) (h : ℝ) (f g : Finset ι → ℝ) :
    avg P h (fun x ↦ f x + g x) = avg P h f + avg P h g := by simp [avg,mul_add,sum_add_distrib]

lemma avg_sub (P : Finset ι) (h : ℝ) (f g : Finset ι → ℝ) :
    avg P h (fun x ↦ f x - g x) = avg P h f - avg P h g := by simp [avg,mul_sub,sum_sub_distrib]

lemma avg_times (P : Finset ι) (h c : ℝ) (f : Finset ι → ℝ) :
    avg P h (fun x ↦ c * f x) = c * avg P h f := by
  simp only [avg, mul_sum]; apply sum_congr rfl; intros; ring

lemma avg_sum {κ : Type*} (P : Finset ι) (h : ℝ) (R : Finset κ) (f : κ → Finset ι → ℝ) :
    avg P h (fun S ↦ ∑ r ∈ R, f r S) = ∑ r ∈ R, avg P h (f r) := by
  simp only [avg, mul_sum]; rw [sum_comm]

lemma avg_mono (P : Finset ι) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    {f g : Finset ι → ℝ} (hfg : ∀ S⊆P, f S ≤ g S) : avg P h f ≤ avg P h g := by
  exact sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left (hfg S (mem_powerset.mp hS)) (law_nonneg P S h0 h1)

lemma poly_mean (P : Finset ι) (E : Finset (Finset ι)) (a : Finset ι → ℝ) (h : ℝ)
    (hE : ∀ d ∈ E, d ⊆ P) :
    avg P h (poly E a) = ∑ d ∈ E, a d * h^d.card := by
  unfold poly; rw [avg_sum]
  exact sum_congr rfl fun d hd ↦ (avg_times P h (a d) (hit d)).trans (by rw [cylinder P d h (hE _ hd)])

lemma poly_uniform (P : Finset ι) (k : ℕ) (a : Finset ι → ℝ) (h : ℝ) :
    avg P h (poly (P.powersetCard k) a) = h^k * ∑ d ∈ P.powersetCard k, a d := by
  rw [poly_mean P _ a h (fun d hd ↦ (mem_powersetCard.mp hd).1),mul_sum]
  apply sum_congr rfl; intro d hd; rw [(mem_powersetCard.mp hd).2, mul_comm]

lemma poly_var (P : Finset ι) (E : Finset (Finset ι)) (a : Finset ι → ℝ) (h : ℝ)
    (hE : ∀ d ∈ E, d⊆P) :
    avg P h (fun S ↦ (poly E a S - avg P h (poly E a))^2) =
    ∑ d ∈ E, ∑ e ∈ E, a d * a e * (h^(d∪e).card - h^d.card * h^e.card) := by
  let g := poly E a
  have hsq : avg P h (fun S ↦ (g S - avg P h g)^2) = avg P h (fun S ↦ g S * g S) - (avg P h g)^2 := by
    simp_rw [show ∀ x y : ℝ, (x-y)^2 = x*x - (2*y)*x + y^2 from fun x y ↦ by ring,
      avg_add, avg_sub, avg_times, avg_const]; ring
  rw [hsq]
  have hi (d e : Finset ι) (S : Finset ι) : (a d * hit d S) * (a e * hit e S) =
      (a d*a e) * hit (d∪e) S := by
    by_cases hd : d⊆S <;> by_cases he : e⊆S <;> simp [hit,union_subset_iff, hd, he]
  have hg : avg P h (fun S ↦ g S * g S) = ∑ d ∈ E, ∑ e ∈ E, (a d*a e)*h^(d∪e).card := by
    dsimp [g,poly]; simp_rw [sum_mul_sum, hi, avg_sum, avg_times]
    exact sum_congr rfl fun d hd ↦ sum_congr rfl fun e he ↦ by rw [cylinder P (d∪e) h (union_subset (hE d hd) (hE e he))]
  rw [hg]; dsimp [g]; rw [poly_mean P E a h hE, sq, sum_mul_sum, ←sum_sub_distrib]
  refine sum_congr rfl fun d _ ↦ ?_; rw [←sum_sub_distrib]; refine sum_congr rfl fun e _ ↦ ?_; ring

/-- Weighted degree of a sampled prime in a tuple family. -/
def deg (E : Finset (Finset ι)) (a : Finset ι → ℝ) (p : ι) :=
  ∑ d ∈ E, if p∈d then a d else 0

lemma inter_card_sum (P d e : Finset ι) (hd : d ⊆ P) :
    ((d ∩ e).card:ℝ) = ∑ p ∈ P, if p ∈ d ∧ p ∈ e then 1 else 0 := by
  rw [←sum_filter]
  have he : P.filter (fun p ↦ p ∈ d ∧ p ∈ e) = d∩e := by
    ext p; simp only [mem_filter,mem_inter,and_iff_right_iff_imp]; exact fun h ↦ hd h.1
  simp [he]

lemma energy_degree (P : Finset ι) (E : Finset (Finset ι)) (a : Finset ι → ℝ)
    (hE : ∀ d∈E, d ⊆ P) :
    ∑ d∈E, ∑ e∈E, a d * a e * ((d∩e).card:ℝ) = ∑ p∈P, (deg E a p)^2 := by
  calc
    _ = ∑ d∈E, ∑ e∈E, ∑ p∈P, (if p∈d then a d else 0)*(if p∈e then a e else 0) := by
      refine sum_congr rfl fun d hd ↦ sum_congr rfl fun e _ ↦ ?_
      rw [inter_card_sum P d e (hE _ hd),mul_sum]
      exact sum_congr rfl fun p _ ↦ by by_cases hp : p∈d <;> by_cases hq : p∈e <;> simp [hp,hq]
    _ = ∑ d∈E, ∑ p∈P, ∑ e∈E, (if p∈d then a d else 0)*(if p∈e then a e else 0) :=
      sum_congr rfl fun d _ ↦ sum_comm
    _ = _ := by rw [sum_comm]; simp only [deg,sq,sum_mul_sum]

private lemma union_gt (d e : Finset ι) {k : ℕ} (hd : d.card = k) (he : e.card = k)
    (hne : d ≠ e) : k < (d ∪ e).card := by
  rw [←hd]; apply card_lt_card; refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, ?_⟩
  intro heq; apply hne; symm; apply Finset.eq_of_subset_of_card_le _ (by omega)
  conv_rhs => rw [heq]
  exact subset_union_right

private lemma graph_kernel (d e : Finset ι) {h : ℝ} (h0 : 0≤h)
    (hd : d.card=2) (he : e.card=2) :
    h^(d∪e).card - h^d.card*h^e.card ≤ (if d=e then h^2 else 0) + h^3*((d∩e).card:ℝ) := by
  have hu := card_union_add_card_inter d e
  by_cases hde : d=e
  · subst e; simp [hd]; nlinarith [sq_nonneg (h^2),pow_nonneg h0 3]
  · have hg := union_gt d e hd he hde
    rw [hd,he,if_neg hde, zero_add]; rcases Nat.eq_zero_or_pos (d∩e).card with hc | hc
    · rw [hc, show (d∪e).card=4 by omega]; push_cast; ring_nf; exact le_rfl
    · have hcard : (d∩e).card=1 := by omega
      rw [hcard,show (d∪e).card=3 by omega]; push_cast; nlinarith [sq_nonneg (h^2)]

/-- Independent thinning variance of a weighted graph: diagonal and incidence-degree losses. -/
theorem graph_var (P : Finset ι) (a : Finset ι → ℝ) (h : ℝ) (h0 : 0≤h)
    (ha : ∀ d∈P.powersetCard 2, 0≤a d) :
    avg P h (fun S ↦ (poly (P.powersetCard 2) a S - h^2 * ∑ d ∈ P.powersetCard 2, a d)^2) ≤
    h^2 * ∑ d ∈ P.powersetCard 2, (a d)^2 + h^3 * ∑ p∈P, (deg (P.powersetCard 2) a p)^2 := by
  rw [←poly_uniform, poly_var P _ a h (fun d hd ↦ (mem_powersetCard.mp hd).1)]
  let E := P.powersetCard 2
  calc
    _ ≤ ∑ d∈E, ∑ e∈E, (a d*a e) * ((if d=e then h^2 else 0) + h^3 * ((d∩e).card:ℝ)) := by
      exact sum_le_sum fun d hd ↦ sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left
        (graph_kernel d e h0 (mem_powersetCard.mp hd).2 (mem_powersetCard.mp he).2) (mul_nonneg (ha d hd) (ha e he))
    _ = _ := by
      simp_rw [mul_add, sum_add_distrib]
      congr 1
      · rw [mul_sum]; apply sum_congr rfl; intro d hd
        simp_rw [mul_ite,mul_zero]; rw [sum_ite_eq_of_mem E d (fun x ↦ a d * a x * h^2) hd]; ring
      · rw [←energy_degree P E a (fun d hd ↦ (mem_powersetCard.mp hd).1)]
        simp only [mul_sum]; exact sum_congr rfl fun d _ ↦ sum_congr rfl fun e _ ↦ by ring

/-- Additive statistics: only equal singleton terms can contribute to variance. -/
theorem singleton_var (P : Finset ι) (a : Finset ι → ℝ) (h : ℝ) :
    avg P h (fun S ↦ (poly (P.powersetCard 1) a S - h * ∑ d ∈ P.powersetCard 1, a d)^2) =
    (h-h^2) * ∑ d ∈ P.powersetCard 1, (a d)^2 := by
  have hm := poly_uniform P 1 a h; rw [pow_one] at hm
  rw [←hm,poly_var P _ a h (fun d hd ↦ (mem_powersetCard.mp hd).1)]
  let E := P.powersetCard 1
  rw [mul_sum]; apply sum_congr rfl; intro d hd
  calc
    _ = ∑ e∈E, if d=e then a d * a e * (h-h^2) else 0 := by
      refine sum_congr rfl fun e he ↦ ?_
      have hc := (mem_powersetCard.mp hd).2
      have hc' := (mem_powersetCard.mp he).2
      by_cases hde : d=e
      · subst e; simp [hc,sq]
      · have hg := union_gt d e hc hc' hde
        have hu := card_union_add_card_inter d e
        simp [show (d∪e).card=2 by omega,hde,hc,hc',sq]
    _ = _ := by rw [sum_ite_eq_of_mem E d (fun x ↦ a d * a x * (h-h^2)) hd]; ring

/-- Observable on prime labels such as the cost or harmonic mass of the mask. -/
def linear (P : Finset ι) (f : ι → ℝ) (S : Finset ι) := ∑ p∈P, if p∈S then f p else 0

theorem linear_var (P : Finset ι) (f : ι → ℝ) (h : ℝ) :
    avg P h (fun S ↦ (linear P f S - h * ∑ p∈P, f p)^2) = (h-h^2) * ∑ p∈P, (f p)^2 := by
  let a (d : Finset ι) := ∑ p∈d, f p
  have hv := singleton_var P a h
  simpa only [poly,a,hit,powersetCard_one,sum_map,Function.Embedding.coeFn_mk,sum_singleton,
    singleton_subset_iff, mul_ite, mul_one, mul_zero,linear] using hv

variable {κ : Type*}

/-- Each marked point contributes one copy of every tuple of its labels. -/
def mult (J : Finset κ) (A : κ → Finset ι) (d : Finset ι) : ℝ :=
  ∑ i ∈ J, if d⊆A i then 1 else 0

lemma mult_nonneg (J : Finset κ) (A : κ → Finset ι) (d : Finset ι) : 0 ≤ mult J A d :=
  sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

private lemma sub_tuples (P B : Finset ι) (k : ℕ) (hB : B⊆P) :
    (P.powersetCard k).filter (fun d ↦ d ⊆ B) = B.powersetCard k := by
  ext d; simp only [mem_filter,mem_powersetCard]; exact ⟨fun h ↦ ⟨h.2,h.1.2⟩, fun h ↦ ⟨⟨h.1.trans hB,h.2⟩,h.1⟩⟩

lemma total_mult (P : Finset ι) (k : ℕ) (J : Finset κ) (A : κ→Finset ι) (hA : ∀ i∈J, A i⊆P) :
    ∑ d∈P.powersetCard k, mult J A d = ∑ i ∈ J, ((A i).card.choose k:ℝ) := by
  unfold mult; rw [sum_comm]; refine sum_congr rfl fun i hi ↦ ?_
  rw [←sum_filter,sub_tuples P (A i) k (hA i hi)]; simp

lemma sum_degree (P : Finset ι) (k : ℕ) (a : Finset ι → ℝ) :
    ∑ p ∈ P, deg (P.powersetCard k) a p = (k:ℝ) * ∑ d∈P.powersetCard k, a d := by
  unfold deg; rw [sum_comm,mul_sum]; apply sum_congr rfl; intro d hd
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_powersetCard.mp hd).1]
  simp [(mem_powersetCard.mp hd).2]

private lemma star_card (P B : Finset ι) (p : ι) (hB : B⊆P) :
    (∑ d∈P.powersetCard 2, if p∈d ∧ d⊆B then (1:ℝ) else 0) =
    if p∈B then ((B.card-1:ℕ):ℝ) else 0 := by
  classical
  by_cases hp : p∈B
  · rw [if_pos hp,←sum_filter]
    have he : (P.powersetCard 2).filter (fun d ↦ p∈d ∧ d⊆B) =
        (B.powersetCard 2).filter (fun d ↦ {p}⊆d) := by
      ext d; simp only [mem_filter,mem_powersetCard,singleton_subset_iff]
      exact ⟨fun h ↦ ⟨⟨h.2.2,h.1.2⟩,h.2.1⟩, fun h ↦ ⟨⟨h.1.1.trans hB,h.1.2⟩,h.2,h.1.1⟩⟩
    rw [he,sum_const,nsmul_eq_mul,mul_one,card_filter_powersetCard_subset {p} B 2 (by simpa using hp) (by simp)]
    simp
  · rw [if_neg hp]; apply sum_eq_zero; intro d _; apply if_neg; exact fun h ↦ hp (h.2 h.1)

lemma prime_degree (P : Finset ι) (J : Finset κ) (A : κ → Finset ι) (p : ι) (hA : ∀ i∈J, A i⊆P) :
    deg (P.powersetCard 2) (mult J A) p = ∑ i∈J, if p∈A i then (((A i).card-1:ℕ):ℝ) else 0 := by
  classical
  calc
    _ = ∑ i∈J, ∑ d∈P.powersetCard 2, if p∈d ∧ d⊆A i then (1:ℝ) else 0 := by
      unfold deg mult; rw [sum_comm (s:=J) (t:=P.powersetCard 2)]
      apply sum_congr rfl; intro d _; by_cases hd : p∈d <;> simp [hd]
    _ = _ := sum_congr rfl fun i hi ↦ star_card P (A i) p (hA i hi)

private lemma pred_sq (m : ℕ) : (((m-1:ℕ):ℝ))^2 ≤ 2 * (m.choose 2:ℝ) := by
  cases m with
  | zero => norm_num
  | succ m => simp [Nat.cast_choose_two]; nlinarith [Nat.cast_nonneg (α:=ℝ) m]

/-- Bounding the degree of a single prime needs no pointwise bound on how many primes can hit
one site: use Cauchy–Schwarz on the sites meeting that prime. -/
theorem degree_cap (P : Finset ι) (J : Finset κ) (A : κ → Finset ι) (p : ι) (hA : ∀ i∈J, A i⊆P)
    {b : ℝ} (hb : ((J.filter fun i ↦ p∈A i).card:ℝ) ≤ b) :
    deg (P.powersetCard 2) (mult J A) p ≤ Real.sqrt (2*b*∑ d∈P.powersetCard 2, mult J A d) := by
  classical
  let K := J.filter fun i ↦ p∈A i
  apply Real.le_sqrt_of_sq_le; rw [prime_degree P J A p hA,←sum_filter,total_mult P 2 J A hA]
  calc
    _ ≤ (K.card:ℝ) * ∑ i∈K, ((((A i).card-1:ℕ):ℝ))^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ b * (∑ i∈J, 2 * ((A i).card.choose 2:ℝ)) := by
      refine mul_le_mul hb ?_ (sum_nonneg fun i _ ↦ sq_nonneg _) ((Nat.cast_nonneg K.card).trans hb)
      exact (sum_le_sum fun i _ ↦ pred_sq (A i).card).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ ↦ by positivity)
    _ = _ := by rw [←mul_sum]; ring

/-- The weighted-pair count on a sparse random mask. `b` is the maximal number of sites a
single prime can hit; `c` is the corresponding two-prime bound. There is no hypothesis on
multiplicities at individual sites, or a denominator depending on the size of the whole family. -/
theorem occupancy_var (P : Finset ι) (J : Finset κ) (A : κ → Finset ι) (h : ℝ) (h0 : 0≤h)
    (hA : ∀ i∈J, A i⊆P) {b c : ℝ}
    (hb : ∀ p∈P, ((J.filter fun i ↦ p∈A i).card:ℝ) ≤ b)
    (hc : ∀ d∈P.powersetCard 2, mult J A d ≤ c) :
    let E := P.powersetCard 2
    let F := ∑ d∈E, mult J A d
    avg P h (fun S ↦ (poly E (mult J A) S - h^2*F)^2) ≤ h^2*c*F + 2*h^3*F*Real.sqrt (2*b*F) := by
  classical
  dsimp only
  let E := P.powersetCard 2; let a := mult J A; let F := ∑ d∈E, a d
  have hsq : ∑ d∈E, (a d)^2 ≤ c*F := by
    rw [show c*F=∑ d∈E,c*a d from mul_sum E a c]; exact sum_le_sum fun d hd ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hc _ hd) (mult_nonneg J A d)
  have hdeg : ∑ p∈P, (deg E a p)^2 ≤ Real.sqrt (2*b*F)*(2*F) := by
    have hsum : ∑ p∈P, deg E a p = 2*F := by simpa only [Nat.cast_ofNat] using sum_degree P 2 a
    rw [←hsum,mul_sum]; apply sum_le_sum; intro p hp; rw [sq]
    exact mul_le_mul_of_nonneg_right (degree_cap P J A p hA (hb p hp))
      (sum_nonneg fun d _ ↦ by split_ifs; exact mult_nonneg J A d; exact le_rfl)
  have hv := graph_var P a h h0 (fun d _ ↦ mult_nonneg J A d)
  calc
    _ ≤ _ := hv
    _ ≤ h^2 * (c*F) + h^3 * (Real.sqrt (2*b*F)*(2*F)) :=
      add_le_add (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) (mul_le_mul_of_nonneg_left hdeg (pow_nonneg h0 _))
    _ = _ := by change _ = h^2*c*F + 2*h^3*F*_; ring

/-- Number of members of one residue class in a subset of `range n`. All phases are allowed. -/
lemma class_cap (K : Finset ℕ) (n d : ℕ) (hK : K ⊆ range n)
    (hcong : ∀ x∈K, ∀ y∈K, x ≡ y [MOD d]) : K.card ≤ n/d + 1 := by
  rw [←card_range (n/d+1)]
  apply card_le_card_of_injOn (fun x ↦ x/d)
  · intro x hx; apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right <| (mem_range.mp (hK hx)).le)
  · intro x hx y hy hxy
    have he : x%d=y%d := hcong x hx y hy
    change x/d=y/d at hxy
    calc x = x%d + d*(x/d) := (Nat.mod_add_div _ _).symm
         _ = y%d + d*(y/d) := by rw [he,hxy]
         _ = y := Nat.mod_add_div _ _

def labels (P : Finset ℕ) (r : ℕ→ℕ) (i : ℕ) : Finset ℕ := P.filter fun p ↦ i≡r p [MOD p]

/-- Actual interval specialization: no distribution hypothesis on the large or small labels. -/
theorem interval_var (P J : Finset ℕ) (r : ℕ→ℕ) (n w : ℕ) (h : ℝ) (h0 : 0≤h)
    (hP : ∀ p∈P, Nat.Prime p) (hw : ∀ p∈P, w≤p) (hw0 : 0<w) (hJ : J⊆range n) :
    let a := mult J (labels P r)
    let E := P.powersetCard 2; let F := ∑ d∈E, a d
    let b : ℝ := (n/w+1 : ℕ); let c : ℝ := (n/(w*w)+1 : ℕ)
    avg P h (fun S ↦ (poly E a S - h^2*F)^2) ≤ h^2*c*F + 2*h^3*F*Real.sqrt (2*b*F) := by
  dsimp only
  apply occupancy_var P J (labels P r) h h0 (fun _ _ ↦ filter_subset _ _)
  · intro p hp
    let K := J.filter fun i ↦ p∈labels P r i
    have hh (i : ℕ) (hi : i∈K) : i≡r p [MOD p] := (mem_filter.mp (mem_filter.mp hi).2).2
    exact_mod_cast (class_cap K n p ((filter_subset _ _).trans hJ) (fun x hx y hy ↦
      (hh x hx).trans (hh y hy).symm)).trans
      (Nat.add_le_add_right (Nat.div_le_div_left (hw p hp) hw0) 1)
  · intro d hd
    obtain ⟨p,q,hpq,heq⟩ := card_eq_two.mp (mem_powersetCard.mp hd).2
    subst d
    have hp : p∈P := (mem_powersetCard.mp hd).1 (mem_insert_self _ _)
    have hq : q∈P := (mem_powersetCard.mp hd).1 (mem_insert_of_mem <| mem_singleton_self _)
    let K := J.filter fun i ↦ {p,q}⊆labels P r i
    have hcmp (i : ℕ) (hi : i∈K) (s : ℕ) (hs : s∈({p,q}:Finset ℕ)) : i≡r s [MOD s] :=
      (mem_filter.mp ((mem_filter.mp hi).2 hs)).2
    have hc := class_cap K n (p*q) ((filter_subset _ _).trans hJ) fun x hx y hy ↦
      (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes (hP _ hp) (hP _ hq)).mpr hpq)).mp
        ⟨(hcmp x hx p (by simp)).trans (hcmp y hy p (by simp)).symm,
          (hcmp x hx q (by simp)).trans (hcmp y hy q (by simp)).symm⟩
    unfold mult; rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hc.trans (Nat.add_le_add_right (Nat.div_le_div_left (Nat.mul_le_mul (hw _ hp) (hw _ hq)) (Nat.mul_pos hw0 hw0)) 1)

open scoped Classical in
noncomputable def pr (P : Finset ι) (h : ℝ) (E : Finset ι→Prop) :=
  avg P h (fun S ↦ if E S then 1 else 0)

/-- Unnormalized Chebyshev bound; use `.linear_var` for harmonic mass and period cost,
`.interval_var` for the weighted prime pair count. -/
theorem cheb (P : Finset ι) (f : Finset ι→ℝ) (m u : ℝ) (hu : 0≤u) {h : ℝ}
    (h0 : 0≤h) (h1 : h≤1) :
    u^2 * pr P h (fun S ↦ u≤|f S-m|) ≤ avg P h (fun S ↦ (f S-m)^2) := by
  classical
  unfold pr; rw [←avg_times]; apply avg_mono P h0 h1; intro S _
  split_ifs with hle
  · rw [mul_one]; simpa using sq_le_sq' (by linarith only [abs_nonneg (f S-m),hu] : -|f S-m|≤u) hle
  · rw [mul_zero]; exact sq_nonneg _

open scoped Classical in
/-- One economical mask captures most of an arbitrarily correlated, weighted set of anomalous
rows. `G` can simultaneously impose period and harmonic-mass bounds. `B` means that the sampled
mask failed to detect a particular row. Only the rowwise bounds on failure are needed. -/
theorem synchronize (P : Finset ι) (R : Finset κ) (v : κ→ℝ) (hv : ∀ r∈R, 0≤v r)
    (B : κ→Finset ι→Prop) (G : Finset ι→Prop) (h : ℝ) (h0 : 0≤h) (h1 : h≤1)
    {δ c τ : ℝ} (hg : c ≤ pr P h G) (hr : ∀ r∈R, pr P h (B r) ≤ δ) (hτ : 0≤τ)
    (hbudget : δ*(∑ r∈R, v r) < c*τ) :
    ∃ S⊆P, G S ∧ (∑ r∈R, if B r S then v r else 0) < τ := by
  classical
  let m (S : Finset ι) := ∑ r∈R, if B r S then v r else 0
  have he : avg P h m ≤ δ*(∑ r∈R, v r) := by
    calc
      avg P h m = ∑ r∈R, v r * pr P h (B r) := by
        dsimp [m,pr]; rw [avg_sum]; apply sum_congr rfl; intro r _
        rw [←avg_times]; congr 1; funext S; split_ifs <;> simp
      _ ≤ _ := by rw [mul_sum]; exact sum_le_sum fun r hr' ↦ (mul_le_mul_of_nonneg_left (hr r hr') (hv r hr')).trans_eq (mul_comm _ _)
  by_contra! hbad
  have hlow : c*τ ≤ avg P h m := by
    calc c*τ ≤ pr P h G * τ := mul_le_mul_of_nonneg_right hg hτ
         _ = avg P h (fun S ↦ τ * if G S then 1 else 0) := by rw [avg_times]; exact mul_comm _ _
         _ ≤ _ := by
           apply avg_mono P h0 h1; intro S hS; split_ifs with hG
           · rw [mul_one]; exact hbad S hS hG
           · rw [mul_zero]; exact sum_nonneg fun r hr' ↦ by split_ifs; exact hv r hr'; exact le_rfl
  linarith

end Erdos970.SparseMask
#print axioms Erdos970.SparseMask.interval_var
#print axioms Erdos970.SparseMask.linear_var
#print axioms Erdos970.SparseMask.cheb
#print axioms Erdos970.SparseMask.synchronize
