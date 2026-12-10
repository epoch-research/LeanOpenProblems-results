import Submission.IntBridge
import Submission.SmallGeometry
import Mathlib.LinearAlgebra.Matrix.Integer

/-! An exact search reduction: real finite point sets in general position can
be replaced by integer point sets without changing their order type. Convex
polygon witnesses depend only on this order type. -/

open EuclideanGeometry
namespace Erdos107.IntegerPlane

private theorem openAll {X α : Type*} [TopologicalSpace X] [Finite α] {P : X → α → Prop}
    (h : ∀ i, IsOpen {x | P x i}) : IsOpen {x | ∀ i, P x i} := by
  rw [Set.ofPred_forall]; exact isOpen_iInter_of_finite h

private def orient {α : Type*} (x : α → Fin 2 → ℝ) (i j k : α) : ℝ :=
  Small.area (x i 0) (x i 1) (x j 0) (x j 1) (x k 0) (x k 1)

/-- Integer approximation of the strict orientation constraints on an arbitrary
finite labelled point set. The positive common scale does not affect signs. -/
theorem integer_model {α : Type*} [Fintype α] (p : α → ℝ²) (hp : Function.Injective p)
    (hg : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → Small.turn (p i) (p j) (p k) ≠ 0) :
    ∃ q : α ↪ Pt, ∀ i j k,
      0 < Small.turn (p i) (p j) (p k) ↔ 0 < turn (q i) (q j) (q k) := by
  classical
  let p' : α → Fin 2 → ℝ := fun i j => p i j
  let F : (α → Fin 2 → ℚ) → (α → Fin 2 → ℝ) := fun x i d => (x i d : ℝ)
  have dense : DenseRange F := DenseRange.piMap (fun _ => DenseRange.piMap (fun _ => Rat.denseRange_cast))
  let S : Set (α → Fin 2 → ℝ) := {x | (∀ i j, i ≠ j → x i ≠ x j) ∧
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < orient p' i j k * orient x i j k}
  have hS : IsOpen S := by
    apply IsOpen.inter
    · apply openAll; intro i
      apply openAll; intro j
      by_cases h : i = j
      · simp [h]
      simpa only [ne_eq, h, not_false_eq_true, true_implies] using
        (isOpen_ne_fun (continuous_apply i) (continuous_apply j) :
        IsOpen {x : α → Fin 2 → ℝ | x i ≠ x j})
    · apply openAll; intro i
      apply openAll; intro j
      apply openAll; intro k
      by_cases hij : i = j
      · simp [hij]
      by_cases hjk : j = k
      · simp [hjk]
      by_cases hik : i = k
      · simp [hik]
      simp only [ne_eq,hij,hjk,hik,not_false_eq_true,true_implies]
      apply isOpen_lt continuous_const
      unfold orient Small.area
      fun_prop
  have hpS : p' ∈ S := by
    refine ⟨fun i j h e => h (hp (PiLp.ext (fun d => congrFun e d))), ?_⟩
    intro i j k hij hjk hik
    exact mul_self_pos.mpr (hg i j k hij hjk hik)
  obtain ⟨x,hx⟩ := dense.exists_mem_open hS ⟨p',hpS⟩
  let A : Matrix α (Fin 2) ℚ := x
  have hcoord (i : α) (d : Fin 2) : (A.num i d : ℝ) = F x i d * A.den := by
    have h := (div_eq_iff (Nat.cast_ne_zero.mpr A.den_ne_zero)).mp (A.num_div_den i d)
    have he := congrArg (fun z : ℚ => (z : ℝ)) h
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using he
  let q (i : α) : Pt := (A.num i 0, A.num i 1)
  have hinj : Function.Injective q := by
    intro i j he
    by_contra h
    apply hx.1 i j h
    funext d
    apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr A.den_ne_zero : (A.den:ℝ) ≠ 0)
    rw [← hcoord, ← hcoord]
    fin_cases d
    · exact congrArg (fun a : Pt => (a.1 : ℝ)) he
    · exact congrArg (fun a : Pt => (a.2 : ℝ)) he
  refine ⟨⟨q,hinj⟩, fun i j k => ?_⟩
  change 0 < orient p' i j k ↔ 0 < turn (q i) (q j) (q k)
  have hs : (turn (q i) (q j) (q k) : ℝ) = (A.den:ℝ)^2 * orient (F x) i j k := by
    simp only [turn, q, Int.cast_sub, Int.cast_mul, hcoord, orient, Small.area]; ring
  have hden : (0 : ℝ) < A.den := by exact_mod_cast (Nat.pos_of_ne_zero A.den_ne_zero)
  rw [← Int.cast_pos (R := ℝ), hs, mul_pos_iff_of_pos_left (by positivity : 0 < ((A.den:ℝ)^2))]
  by_cases hij : i = j
  · simp [hij, orient, Small.area]
  by_cases hjk : j = k
  · simp [hjk, orient, Small.area]
  by_cases hik : i = k
  · simp [hik, orient, Small.area]
  exact (mul_pos_iff.mp (hx.2 i j k hij hjk hik)).elim (fun h => iff_of_true h.1 h.2)
    (fun h => iff_of_false h.1.not_gt h.2.not_gt)

/-- A finite list of distinct labels whose increasing triples turn left. -/
def PositiveCycle {α : Type*} (n : ℕ) (T : α → α → α → Prop) : Prop :=
  ∃ f : Fin n → α, Function.Injective f ∧
    ∀ i j k, i < j → j < k → T (f i) (f j) (f k)

/-- In the radial order of the vertices of a convex polygon, every increasing
triple is positive. For triples away from the first vertex, the other three
minors of the quadruple with that vertex are already positive. -/
private theorem cycle_of_ngon {n : ℕ} (hn : 3 ≤ n) {α : Type*} (p : α ↪ ℝ²)
    (h : HasConvexNGon n (Set.range p)) : PositiveCycle n (fun i j k => 0 < Small.turn (p i) (p j) (p k)) := by
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨Y,hY,hs,hI⟩ := h
  obtain ⟨e,hm,_,ha,_⟩ := Small.enumerate hY (nonTrilinear_of_convexIndep hI)
  choose f hf using fun i => hs (hm i)
  refine ⟨f, fun i j hij => e.injective (by rw [← hf i, ← hf j, hij]), ?_⟩
  intro i j k hij hjk
  simp only [hf]
  have anchor (a b : Fin (m+1)) (h₁ : 0 < a) (h₂ : a < b) : 0 < Small.turn (e 0) (e a) (e b) := by
    obtain ⟨a,rfl⟩ := Fin.exists_succ_eq.mpr h₁.ne'
    obtain ⟨b,rfl⟩ := Fin.exists_succ_eq.mpr (h₁.trans h₂).ne'
    exact ha _ _ (Fin.succ_lt_succ_iff.mp h₂)
  by_cases hi : i = 0
  · exact hi ▸ anchor j k (hi ▸ hij) hjk
  have h₀ : 0 < i := Fin.pos_iff_ne_zero.mpr hi
  let t : Fin 4 → Fin (m+1) := ![0,i,j,k]
  have inc : StrictMono t := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro l; fin_cases l <;> assumption
  have hh := detR_product_pos hI (e ∘ t) (e.injective.comp inc.injective) (fun a => hm (t a))
  change 0 < Small.turn (e 0) (e i) (e j) * Small.turn (e 0) (e i) (e k) *
    Small.turn (e 0) (e j) (e k) * Small.turn (e i) (e j) (e k) at hh
  exact (mul_pos_iff_of_pos_left (mul_pos (mul_pos (anchor i j h₀ hij) (anchor i k h₀ (hij.trans hjk)))
    (anchor j k (h₀.trans hij) hjk))).mp hh

/-- An integer certificate for failure of the proposed forcing property at size `m`.
Every condition on the entries of a given tuple is a finite sign test. -/
def BadTuple (n m : ℕ) : Prop := ∃ q : Fin m ↪ Pt,
  (∀ i j k, i ≠ j → j ≠ k → i ≠ k → turn (q i) (q j) (q k) ≠ 0) ∧
  ¬ PositiveCycle n (fun i j k => 0 < turn (q i) (q j) (q k))

/-- Executable sign test on proposed coordinates. In particular, proving a
finite counterexample need not mention real coordinates or convex hulls. -/
def checkTuple (n : ℕ) {m : ℕ} (q : Fin m → Pt) : Bool :=
  decide ((∀ i j, q i = q j → i = j) ∧
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → turn (q i) (q j) (q k) ≠ 0) ∧
    ¬ ∃ f : Fin n → Fin m, (∀ i j, f i = f j → i = j) ∧
      ∀ i j k, i < j → j < k → 0 < turn (q (f i)) (q (f j)) (q (f k)))

theorem badTuple_iff_check {n m : ℕ} : BadTuple n m ↔
    ∃ q : Fin m → Pt, checkTuple n q = true := by
  constructor
  · rintro ⟨q,hg,hn⟩
    refine ⟨q, decide_eq_true ?_⟩
    exact ⟨fun _ _ h => q.injective h, hg, fun ⟨f,hi,hf⟩ => hn ⟨f,fun {_ _} h => hi _ _ h,hf⟩⟩
  · rintro ⟨q,h⟩
    obtain ⟨hi,hg,hn⟩ := of_decide_eq_true h
    exact ⟨⟨q,fun {_ _} h => hi _ _ h⟩, hg, fun ⟨f,he,hf⟩ => hn ⟨f,fun _ _ h => he h,hf⟩⟩

/-- A polynomial-size upper-bound certificate. At pivot `a` keep ranks for
ordered pairs of larger labels. Every positively oriented quadruple extends
a positive fan by one step, and that extension must strictly raise its rank.
For use on coordinates, assign labels in increasing order of a generic
projection so all the larger labels are in one open half-plane from `a`. -/
def FanRanks {m n : ℕ} (q : Fin m → Pt) (r : Fin m → Fin m → Fin m → Fin (n-3)) : Prop :=
  ∀ a b c d, a < b → a < c → a < d → 0 < turn (q a) (q b) (q c) →
    0 < turn (q a) (q b) (q d) → 0 < turn (q a) (q c) (q d) →
    0 < turn (q b) (q c) (q d) → r a b c < r a c d

private theorem turn_rot (a b c : Pt) : turn b c a = turn a b c := by unfold turn; ring

/-- Rotate a positive cycle so that its smallest label comes first. -/
private theorem cycle_at_min {m n : ℕ} (hn : 3 ≤ n) (q : Fin m → Pt)
    (h : PositiveCycle n (fun i j k => 0 < turn (q i) (q j) (q k))) :
    ∃ g : Fin n → Fin m, (∀ j, 0 < j.val → g ⟨0,by omega⟩ < g j) ∧
      ∀ i j k, i < j → j < k → 0 < turn (q (g i)) (q (g j)) (q (g k)) := by
  classical
  obtain ⟨f,hi,ht⟩ := h
  have hn₀ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩, by simp⟩
  obtain ⟨s,_,hs⟩ := Finset.univ.exists_min_image f hn₀
  let t (i : Fin n) : Fin n := ⟨if s.val+i.val < n then s.val+i.val else s.val+i.val-n, by split <;> omega⟩
  have tv (i : Fin n) : (t i).val = if s.val+i.val < n then s.val+i.val else s.val+i.val-n := rfl
  refine ⟨f ∘ t,?_,?_⟩
  · intro j hj
    have e : t ⟨0,by omega⟩ = s := by apply Fin.ext; simp [tv]
    simp only [Function.comp_apply, e]
    apply lt_of_le_of_ne (hs _ (by simp))
    intro h
    have := congrArg Fin.val (hi h)
    rw [tv] at this; split at this <;> omega
  · intro i j k hij hjk
    have order : (t i < t j ∧ t j < t k) ∨ (t j < t k ∧ t k < t i) ∨ (t k < t i ∧ t i < t j) := by
      simp only [Fin.lt_def, tv] at *
      split_ifs <;> omega
    rcases order with h | h | h
    · exact ht _ _ _ h.1 h.2
    · exact (turn_rot _ _ _) ▸ ht _ _ _ h.1 h.2
    · simpa only [Function.comp_apply, turn_rot (q (f (t k))) (q (f (t i))) (q (f (t j)))] using ht _ _ _ h.1 h.2

/-- Every stored fan rank is less than `n-3`, whereas an `n`-cycle would
supply `n-2` strictly increasing ranks. -/
theorem no_cycle_of_fanRanks {m n : ℕ} (hn : 3 ≤ n) (q : Fin m → Pt)
    (r : Fin m → Fin m → Fin m → Fin (n-3)) (hr : FanRanks (n:=n) q r) :
    ¬ PositiveCycle n (fun i j k => 0 < turn (q i) (q j) (q k)) := by
  intro hc
  obtain ⟨g,hmin,ht⟩ := cycle_at_min hn q hc
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  let g' (i : ℕ) (h : i < k+3) := g ⟨i,h⟩
  let R (i : Fin (k+1)) := r (g' 0 (by omega)) (g' (i.val+1) (by omega)) (g' (i.val+2) (by omega))
  have hr' : StrictMono R := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    apply hr
    all_goals first | apply hmin | apply ht
    all_goals simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]; omega
  have hc' := Fintype.card_le_of_injective R hr'.injective
  simp only [Fintype.card_fin] at hc'; omega

/-- The search over integer tuples loses no potential counterexamples. -/
theorem badTuple_iff {n m : ℕ} (hn : 3 ≤ n) : BadTuple n m ↔ ∃ P : Finset ℝ²,
    P.card = m ∧ NonTrilinear (P : Set ℝ²) ∧ ¬ HasConvexNGon n P := by
  classical
  constructor
  · rintro ⟨q,hz,hbad⟩
    let e := q.trans realPoint
    let P := Finset.univ.map e
    have hP : (P : Set ℝ²) = Set.range e := by simp [P]
    refine ⟨P, by simp [P], ?_, ?_⟩
    · rw [hP]
      rintro x ⟨i,rfl⟩ y ⟨j,rfl⟩ z ⟨k,rfl⟩ h₁ h₂ h₃
      exact (turn_ne_zero_iff_not_collinear ..).mp (hz i j k (fun h => h₁ (h ▸ rfl))
        (fun h => h₂ (h ▸ rfl)) (fun h => h₃ (h ▸ rfl)))
    · rw [hP]; intro hg
      obtain ⟨f,hi,ht⟩ := cycle_of_ngon hn e hg
      apply hbad; refine ⟨f,hi,?_⟩
      intro i j k hij hjk
      have h := ht i j k hij hjk
      change 0 < detR (realPoint _) (realPoint _) (realPoint _) at h
      simpa only [detR_realPoint,Int.cast_pos] using h
  · rintro ⟨P,hP,hg,hbad⟩
    let e := (Finset.equivFinOfCardEq hP).symm.toEmbedding.trans (Function.Embedding.subtype _)
    have hm (i : Fin m) : e i ∈ P := ((Finset.equivFinOfCardEq hP).symm i).2
    have hz (i j k : Fin m) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
        Small.turn (e i) (e j) (e k) ≠ 0 := (detR_ne_zero_iff ..).2
      (hg (hm _) (hm _) (hm _) (e.injective.ne hij) (e.injective.ne hjk) (e.injective.ne hik))
    obtain ⟨q,hq⟩ := integer_model e e.injective hz
    refine ⟨q, ?_, ?_⟩
    · intro i j k hij hjk hik
      rcases (hz i j k hij hjk hik).lt_or_gt with h|h
      · have h' : 0 < Small.turn (e i) (e k) (e j) := by rw [Small.turn_swap]; linarith
        have hh := (hq i k j).mp h'
        have swap : turn (q i) (q j) (q k) = -turn (q i) (q k) (q j) := by unfold turn; ring
        omega
      · exact ((hq i j k).mp h).ne'
    · rintro ⟨f,hi,ht⟩
      apply hbad
      exact Small.ngon_of_cycle hn ((⟨f,hi⟩ : Fin n ↪ Fin m).trans e) (fun i => hm _)
        (fun i j k hij hjk => (hq _ _ _).mpr (ht i j k hij hjk))

end Erdos107.IntegerPlane
