import Submission.Tree

/-!
# Adaptive prime queries

The list of primes used to read an integer may depend on that integer, as
long as each next prime only depends on the answers to the preceding queries.
For a finite set `X` of differences, we bound the maximum number of leaves in
any tree of a given depth applied to `X`. In the scoring argument the tree
will instead be applied to the multiplier, not the difference.
-/
open Finset Real
noncomputable section
namespace Erdos52

structure Probe where
  ask : List ℕ → ℕ
  prime : ∀ l, (ask l).Prime

namespace Probe
open Erdos52.Tree

instance : Inhabited Probe := ⟨fun _ ↦ 2,fun _ ↦ Nat.prime_two⟩

def root (q : Probe) := q.ask []
def child (q : Probe) (a : ℕ) : Probe := ⟨fun l ↦ q.ask (a::l),fun _ ↦ q.prime _⟩

def join (p : ℕ) (h : p.Prime) (q : ℕ → Probe) : Probe where
  ask l := match l with
    | [] => p
    | a::t => (q a).ask t
  prime := by rintro (_|⟨a,t⟩); exact h; exact (q a).prime _

def path : ℕ → Probe → ℤ → List ℕ
  | 0, _, _ => []
  | k+1, q, b => q.root :: path k (q.child (padicValInt q.root b)) b

def answers (k : ℕ) (q : Probe) (b : ℤ) := vector (path k q b) b

@[simp] lemma length (k : ℕ) (q : Probe) (b : ℤ) : (path k q b).length = k := by
  induction k generalizing q <;> simp [path, *]

lemma primes (k : ℕ) (q : Probe) (b : ℤ) : ∀ p ∈ path k q b, p.Prime := by
  induction k generalizing q with
  | zero => simp [path]
  | succ k ih =>
    rw [path]; intro p hp; rcases List.mem_cons.mp hp with rfl|h
    · exact q.prime _
    · exact ih _ p h

lemma follow (k : ℕ) (q : Probe) {x b : ℤ}
    (h : vector (path k q b) x = answers k q b) : answers k q x = answers k q b := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    simp only [answers,path,vector_cons,List.cons.injEq] at *
    rw [h.1]; exact ⟨rfl,ih _ h.2⟩

lemma partition (X : Finset ℤ) (p : ℕ) (r : ℕ → ℤ → List ℕ) (f : List ℕ → ℝ) :
    ∑ l ∈ X.image (fun x ↦ padicValInt p x :: r (padicValInt p x) x), f l =
      ∑ i ∈ X.image (padicValInt p), ∑ l ∈ (piece X p i).image (r i), f (i::l) := by
  let I := X.image (padicValInt p)
  let g (s : List ℕ) := s.headD 0
  let a (x : ℤ) := padicValInt p x :: r (padicValInt p x) x
  have hg : ∀ s ∈ X.image a, g s ∈ I := by
    intro s h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h; exact mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hg f]
  refine sum_congr rfl fun i _ ↦ ?_
  have he : (X.image a).filter (fun t ↦ g t = i) =
      ((piece X p i).image (r i)).image (List.cons i) := by
    ext l; constructor
    · intro h
      obtain ⟨hl,hg⟩ := mem_filter.mp h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
      change padicValInt p x = i at hg
      subst i
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩))
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_image.mpr ⟨x,hx,by simp only [a,he]⟩,rfl⟩
  rw [he,sum_image (by intro a _ b _ h; exact (List.cons.inj h).2)]

def cap (k : ℕ) (X : Finset ℤ) := sSup (Set.range (fun q : Probe ↦ (X.image (answers k q)).card))

lemma cap_spec (k : ℕ) (X : Finset ℤ) : ∃ q, (X.image (answers k q)).card = cap k X ∧
    ∀ t, (X.image (answers k t)).card ≤ cap k X := by
  let f (q : Probe) := (X.image (answers k q)).card
  have h : BddAbove (Set.range f) := ⟨X.card,by rintro _ ⟨q,rfl⟩; exact card_image_le⟩
  obtain ⟨q,hq⟩ := Nat.sSup_mem (Set.range_nonempty f) h
  exact ⟨q,hq,fun t ↦ le_csSup h (Set.mem_range_self t)⟩

lemma cap_sum (k : ℕ) (X : Finset ℤ) {p : ℕ} (hp : p.Prime) :
    ∑ i ∈ X.image (padicValInt p), (cap k (piece X p i) : ℝ) ≤ cap (k+1) X := by
  choose q hq using fun i ↦ cap_spec k (piece X p i)
  have h := partition X p (fun i ↦ answers k (q i)) (fun _ ↦ 1)
  have he : ∀ i, ((piece X p i).image (answers k (q i))).card = cap k (piece X p i) :=
    fun i ↦ (hq i).1
  simp only [sum_const,nsmul_eq_mul,mul_one,he] at h
  rw [← h]
  exact_mod_cast (cap_spec (k+1) X).choose_spec.2 (join p hp q)

lemma moment (D : Finset ℤ) (k n : ℕ) (q : Probe) (hz : ∀ d ∈ D, d ≠ 0)
    (h : Set.InjOn (answers n q) ↑D) :
    Chang.cc (Chang.poly D^(2*2^k)) ≤ (((2*(2:ℝ)^k)^2)^n * 4 * D.card)^(2^k) := by
  induction n generalizing q D with
  | zero =>
    simpa using Chang.moment D k ∅ (by simp) hz (fun _ ha _ hb _ ↦ h ha hb rfl)
  | succ n ih =>
    rw [pow_succ',mul_assoc _ _ 4]
    apply Chang.peel D k q.root (q.prime []) hz (by positivity)
    intro B hb v he
    apply ih B (q.child v) (fun _ ha ↦ hz _ (hb ha))
    intro d hd e ha h₁
    apply h (hb hd) (hb ha)
    simp only [answers,path,vector_cons,he _ hd,he _ ha]
    exact congrArg (List.cons v) h₁

variable {δ : ℝ} {Y : Finset ℤ} {y : ℤ}

def total (δ : ℝ) (n : ℕ) (q : Probe) (X B Y : Finset ℤ) (y b : ℤ) :=
  let P := path n q b
  ∑ v ∈ X.image (vector P), score δ P v B Y y b

lemma total_pos (hd : 0 < δ) (n : ℕ) (q : Probe) (X B Y : Finset ℤ) (y b : ℤ) :
    0 ≤ total δ n q X B Y y b := sum_nonneg fun _ _ ↦ (score_pos hd ..).le

lemma total_step (n : ℕ) (q : Probe) (X B : Finset ℤ) (δ : ℝ) (Y : Finset ℤ) (y b : ℤ)
    {i : ℕ} (hi : padicValInt q.root b = i) :
    total δ (n+1) q X B Y y b =
    ∑ e ∈ X.image (padicValInt q.root), factor δ B Y y q.root e i *
      total δ n (q.child i) (piece X q.root e) (piece B q.root i)
        (cell Y q.root y (i+e)) y b := by
  let P := path n (q.child i) b
  unfold total
  simp only [path,hi]
  have hv : vector (q.root :: P) = fun d ↦ padicValInt q.root d :: vector P d := rfl
  rw [hv,partition X q.root (fun _ ↦ vector P)]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [mul_sum]; refine sum_congr rfl fun v _ ↦ ?_
  simp only [score,hi,List.headD_cons,List.tail_cons]

lemma budget (hd : 0 < δ) (_hy : y ∈ Y) (p : ℕ) (B : Finset ℤ) (e : ℕ) :
    ∑ i ∈ B.image (padicValInt p), ((piece B p i).card * (Y.card:ℝ)^δ +
      B.card * (size δ Y p y (i+e) - size δ Y p y (i+e+1))) ≤
      2 * ((B.card:ℝ)*(Y.card:ℝ)^δ) := by
  let I := B.image (padicValInt p)
  have hu : (∑ i ∈ I, ((piece B p i).card:ℝ)) = B.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (s := B) (t := I) (f := padicValInt p)
      (fun _ hb ↦ mem_image_of_mem _ hb)).symm
  rw [sum_add_distrib,← sum_mul,← mul_sum,hu]
  linarith [mul_le_mul_of_nonneg_left (disc_sum hd Y p y e I) (Nat.cast_nonneg (α := ℝ) B.card)]

/-- In a multiplier-dependent query path, sum over all error words for that
path. The cost is bounded by the leaf capacity of the differences, rather
than by the sum of the list lengths over all possible paths. -/
theorem total_bound (hd : 0 < δ) (hy : y ∈ Y) (n : ℕ) (q : Probe) (X B : Finset ℤ) :
    ∑ b ∈ B, total δ n q X B Y y b ≤ cap n X * 2^n * (B.card * (Y.card:ℝ)^δ) := by
  induction n generalizing q B X Y with
  | zero =>
    obtain ⟨q',he,_⟩ := cap_spec 0 X
    have hh : (1:ℝ) ≤ (Y.card:ℝ)^δ :=
      one_le_rpow (by exact_mod_cast (card_pos.mpr ⟨_,hy⟩)) hd.le
    rw [← he]
    simp only [total,path,score,sum_const,nsmul_eq_mul,mul_one,pow_zero]
    rw [mul_comm,← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hh
  | succ n ih =>
    let p := q.root
    let I := B.image (padicValInt p)
    let J := X.image (padicValInt p)
    rw [← sum_fiberwise_of_maps_to (t := I) (g := padicValInt p)
      (fun _ h ↦ mem_image_of_mem _ h)]
    calc
      _ ≤ ∑ i ∈ I, ∑ e ∈ J, ((cap n (piece X p e):ℝ)*2^n) *
          ((piece B p i).card * (Y.card:ℝ)^δ +
          B.card * (size δ Y p y (i+e) - size δ Y p y (i+e+1))) := by
        refine sum_le_sum fun i hi ↦ ?_
        have h₁ : (piece B p i).Nonempty := by
          obtain ⟨a,ha,hv⟩ := mem_image.mp hi
          exact ⟨a,mem_filter.mpr ⟨ha,hv⟩⟩
        rw [sum_congr rfl (fun b hb ↦ total_step n q X B δ Y y b (mem_filter.mp hb).2),sum_comm]
        refine sum_le_sum fun e _ ↦ ?_
        rw [← mul_sum]
        refine (mul_le_mul_of_nonneg_left (ih (mem_cell hy p (i+e)) _ _ _)
          (zero_le_one.trans (factor_ge hd ..))).trans ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (factor_budget hd hy e h₁) (by positivity)
      _ ≤ ∑ e ∈ J, ((cap n (piece X p e):ℝ) * 2^n) * (2 * (B.card * (Y.card:ℝ)^δ)) := by
        rw [sum_comm]
        refine sum_le_sum fun e _ ↦ ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (budget hd hy p B e) (by positivity)
      _ ≤ _ := by
        rw [← sum_mul,← sum_mul,pow_succ]
        linarith [mul_le_mul_of_nonneg_right (cap_sum n X (show p.Prime from q.prime []))
          (show 0 ≤ (2:ℝ)^n * B.card * (Y.card:ℝ)^δ by positivity)]

open scoped Pointwise

theorem criterion {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ,
    ∀ A : Finset ℤ, 1 < A.card → ∃ E : Finset ℤ,
      (cap n E:ℝ) ≤ 256 * C^n * exp (3 * (δ * log A.card)) ∧
      ∀ {γ : Type} [DecidableEq γ] (B : Finset ℤ) (c : ℤ → γ), B ⊆ A →
      (A.card:ℝ)^2 / 4 + (A+A).card * (B.image c).card * (2 * exp (δ * log A.card)) <
        B.card * (A.card:ℝ) →
      ∃ x ∈ B, ∃ y ∈ B, c x = c y ∧ x ≠ y ∧ x-y ∈ E := by
  classical
  obtain ⟨L,hL⟩ := detector hd
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((L:ℝ)/δ) (show (1:ℝ) < 2 by norm_num)
  let C := (2 * (2:ℝ)^k)^2
  have hc : 1 ≤ C := by
    unfold C; apply one_le_pow₀
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  refine ⟨C,hc,?_⟩
  intro n A ha
  obtain ⟨T,w,hw,ht,h⟩ := hL A ha
  let t := δ * log A.card
  let X := (A-A).filter fun i ↦ i ≠ 0 ∧ exp (-t) / 2 < affinity T w i
  refine ⟨X,?_,?_⟩
  · obtain ⟨q,hq,_⟩ := cap_spec n X
    obtain ⟨D,hs,hi,he⟩ := select_reps X (answers n q)
    rw [← hq,he,card_image_of_injOn hi]
    have hm : (T.card:ℝ) ≤ exp t ^ (2^k) := by
      have h₁ : (1:ℝ) < A.card := by exact_mod_cast ha
      have h₂ : 0 < (A.card:ℝ) := by linarith
      refine le_trans (show (T.card:ℝ) ≤ (A.card:ℝ)^L by exact_mod_cast ht) ?_
      rw [← exp_log h₂,← exp_nat_mul,← exp_nat_mul]
      apply exp_le_exp.mpr
      unfold t
      push_cast
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ hd).mp hk).le (log_pos h₁).le
    have hr := Chang.large_of_moment hw k n
      (moment D k n q (fun d hd ↦ (mem_filter.mp (hs hd)).2.1) hi)
      (t := exp (-t)/2) (by positivity) (fun d hd ↦ (mem_filter.mp (hs hd)).2.2.le)
      (exp_pos t).le hm
    have hu : (D.card:ℝ) * (exp (-t)/2)^2 ≤ 64 * C^n * exp t := hr
    convert mul_le_mul_of_nonneg_right hu (show 0 ≤ 4 * exp (2*t) by positivity) using 1 <;> try rfl
    · rw [div_pow, ← exp_nat_mul,show (↑(2:ℕ):ℝ)*(-t)= -(2*t) by push_cast; ring,
        exp_neg]; field_simp; ring
    · change _ * exp (3*t) = _
      rw [show 3*t=t+2*t by ring,exp_add]; ring
  · intro γ inst B c hb he
    obtain ⟨x,hx,y,hy,hc,hne,hi⟩ := h B c hb he
    exact ⟨x,hx,y,hy,hc,hne,mem_filter.mpr
      ⟨mem_sub.mpr ⟨x,hb hx,y,hb hy,rfl⟩,sub_ne_zero.mpr hne,hi⟩⟩
end Probe
end Erdos52
