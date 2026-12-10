import FormalConjecturesUtil

/-! # Planar and curve-supported simultaneous sign partitions

For labels in the plane, repeated polynomial ham-sandwich cuts make each *strict* sign
bucket small.  The sum of the test degrees is controlled even on a carrier `f = 0`: at
stage `ℓ` we use rectangular monomials, with exponent in the large-degree variable
of `f` strictly less than its degree. Thus not one chosen test is a multiple of `f`.

The input `Bisector` is just homogeneous finite ham sandwich in a real feature space.
No assumptions about general position of the label locations are made by the recursion.
-/

namespace Erdos104.FoldPartition
open Finset MvPolynomial
open scoped BigOperators

abbrev Poly := MvPolynomial (Fin 2) ℝ
abbrev Point := Fin 2 → ℝ

/-- Positive and negative open sides; neither includes zero. -/
def side : Bool → ℝ → Prop
  | false, x => x < 0
  | true, x => 0 < x

noncomputable def half {α : Type*} (s : Finset α) (f : α → ℝ) (b : Bool) : Finset α := by
  classical exact s.filter (fun x => side b (f x))

/-- A finite homogeneous form simultaneously weakly halves `m` label lists, in the
sense that there are at most half as many labels on either *open* side. -/
def Bisector (α : Type*) : Prop := ∀ (m : ℕ) (s : Fin m → Finset α)
    (v : α → Fin (m+1) → ℝ),
  ∃ a : Fin (m+1) → ℝ, a ≠ 0 ∧ ∀ i b,
    2 * (half (s i) (fun x => ∑ j, a j * v x j) b).card ≤ (s i).card

/-- Strict sign bucket of a family of polynomial tests. On a zero of any test the label
belongs to NO such bucket. -/
noncomputable def cell {α : Type*} (P : Finset α) (u : α → Point) {n : ℕ}
    (Q : Fin n → Poly) (ε : Fin n → Bool) : Finset α := by
  classical exact P.filter (fun a => ∀ i, side (ε i) (eval (u a) (Q i)))

theorem cell_cons {α : Type*} (P : Finset α) (u : α → Point) {n : ℕ}
    (Q : Fin n → Poly) (p : Poly) (ε : Fin (n+1) → Bool) :
    cell P u (Fin.cons p Q) ε = half (cell P u Q (Fin.tail ε)) (fun a => eval (u a) p) (ε 0) := by
  classical
  ext x
  simp only [half, cell, mem_filter]
  simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail_def]
  tauto

/-- If at each depth a single test weakly bisects all current buckets, all final
buckets shrink exponentially, with additive cost for the tests. -/
theorem recurse {α : Type*} (P : Finset α) (u : α → Point) (Good : Poly → Prop)
    (cost : ℕ → ℕ) (h : ∀ l (s : (Fin l → Bool) → Finset α),
      ∃ p : Poly, Good p ∧ p.totalDegree ≤ cost l ∧ ∀ e b,
        2 * (half (s e) (fun a => eval (u a) p) b).card ≤ (s e).card) (n : ℕ) :
    ∃ Q : Fin n → Poly, (∀ i, Good (Q i)) ∧
      (∑ i, (Q i).totalDegree) ≤ ∑ i ∈ range n, cost i ∧
      ∀ ε, 2^n * (cell P u Q ε).card ≤ P.card := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, by simp, ?_⟩
    intro ε; simp [cell]
  | succ n ih =>
    obtain ⟨Q, hQ, hcost, hcell⟩ := ih
    obtain ⟨p, hp, hpc, hsplit⟩ := h n (cell P u Q)
    refine ⟨Fin.cons p Q, (Fin.forall_fin_succ.mpr ⟨hp,hQ⟩), ?_, ?_⟩
    · rw [Fin.sum_univ_succ, sum_range_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · intro ε
      rw [cell_cons, pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ (hsplit (Fin.tail ε) (ε 0))).trans (hcell _)

/-- The labels on which a strict sign is undefined. -/
noncomputable def zeros {α : Type*} (P : Finset α) (u : α → Point) {n : ℕ}
    (Q : Fin n → Poly) : Finset α := by
  classical exact P.filter (fun x => ∃ i, eval (u x) (Q i)=0)

open Classical in
/-- The number of residual/singleton labels is at most the sum of the individual
intersection budgets. In the curve application `d` is the carrier degree. -/
theorem zeros_le {α : Type*} (P : Finset α) (u : α → Point) {n : ℕ}
    (Q : Fin n → Poly) (d : ℕ) (h : ∀ i, (P.filter (fun x => eval (u x) (Q i)=0)).card
      ≤ d*(Q i).totalDegree) :
    (zeros P u Q).card ≤ d*∑i,(Q i).totalDegree := by
  classical
  let S (i : Fin n) := P.filter (fun x => eval (u x) (Q i)=0)
  have hz : zeros P u Q = univ.biUnion S := by ext x; simp [zeros, S]
  rw [hz, mul_sum]
  exact (card_biUnion_le).trans <| sum_le_sum (fun i _ => h i)

open Classical in
/-- Strict bits away from the zero locus, and distinct singleton codes on it. -/
noncomputable def code {α : Type*} (u : α → Point) {n : ℕ} (Q : Fin n → Poly)
    (x : α) : (Fin n → Bool) ⊕ α :=
  if ∃ i, eval (u x) (Q i)=0 then .inr x else .inl (fun i => decide (0 < eval (u x) (Q i)))

open Classical in
theorem code_inl {α : Type*} (u : α → Point) {n : ℕ} (Q : Fin n → Poly)
    (x : α) (ε : Fin n → Bool) : code u Q x = .inl ε ↔ ∀ i, side (ε i) (eval (u x) (Q i)) := by
  classical
  by_cases hz : ∃ i, eval (u x) (Q i) = 0
  · obtain ⟨i,hi⟩ := hz
    rw [code, if_pos ⟨i,hi⟩]; simp only [reduceCtorEq, false_iff]
    intro h; specialize h i; rw [hi] at h
    cases hε : ε i <;> simp [hε, side] at h
  · rw [code, if_neg hz, Sum.inl.injEq, _root_.funext_iff]
    apply forall_congr'; intro i
    have hi : eval (u x) (Q i) ≠ 0 := fun he => hz ⟨i,he⟩
    cases ε i <;> simp [side, le_iff_lt_or_eq, hi]

open Classical in
theorem code_fiber {α : Type*} (P : Finset α) (u : α → Point) {n K : ℕ} (hK : 0<K)
    (Q : Fin n → Poly) (h : ∀ ε,(cell P u Q ε).card ≤ K) (j : (Fin n → Bool) ⊕ α) :
    (P.filter (fun x => code u Q x=j)).card ≤ K := by
  classical
  cases j with
  | inl ε => simpa [cell,code_inl] using h ε
  | inr a =>
    have hx {x : α} (hh : code u Q x=Sum.inr a) : x=a := by
      unfold code at hh; split at hh <;> simp_all
    exact le_trans (card_le_one.mpr (fun _ hi _ hj =>
      (hx (mem_filter.mp hi).2).trans (hx (mem_filter.mp hj).2).symm)) hK

theorem code_count {α : Type*} [DecidableEq α] (P : Finset α) (u : α → Point) {n : ℕ}
    (Q : Fin n → Poly) : (P.image (code u Q)).card ≤ 2^n + (zeros P u Q).card := by
  classical
  have h : P.image (code u Q) ⊆ (univ : Finset (Fin n → Bool)).image Sum.inl ∪
      (zeros P u Q).image Sum.inr := by
    intro y hy; rcases mem_image.mp hy with ⟨x,hx,rfl⟩
    unfold code; split
    · rename_i hz; exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hz⟩,rfl⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
  exact (card_le_card h).trans <| (card_union_le ..).trans (by
    simpa using Nat.add_le_add (card_image_le (f:=Sum.inl (β:=α)) (s:=univ (α:=Fin n→Bool)))
      (card_image_le (f:=Sum.inr (α:=Fin n→Bool)) (s:=zeros P u Q)))

/-- Distinct exponent vectors obtained by writing their index in a `w`-wide strip. -/
noncomputable def exponent (i j : Fin 2) (w h : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single i (h%w) + Finsupp.single j (h/w)

theorem exponent_injective {i j : Fin 2} (hij : i ≠ j) (w : ℕ) :
    Function.Injective (exponent i j w) := by
  intro a b hab
  have hi := DFunLike.congr_fun hab i
  have hj := DFunLike.congr_fun hab j
  simp [exponent,hij,hij.symm] at hi hj
  rw [← Nat.mod_add_div a w, hi, hj, Nat.mod_add_div]

noncomputable def combination (i j : Fin 2) (w : ℕ) {m : ℕ} (a : Fin (m+1) → ℝ) : Poly :=
  ∑ h : Fin (m+1), monomial (exponent i j w h) (a h)

theorem combination_ne_zero {i j : Fin 2} (hij : i≠j) (w : ℕ) {m : ℕ}
    {a : Fin (m+1) → ℝ} (ha : a ≠ 0) : combination i j w a ≠ 0 := by
  intro hz
  apply ha; funext t
  have ht := congrArg (coeff (exponent i j w t)) hz
  simpa [combination, coeff_sum, (exponent_injective hij w).eq_iff, Fin.val_inj] using ht

theorem combination_eval (i j : Fin 2) (w : ℕ) {m : ℕ} (a : Fin (m+1) → ℝ) (u : Point) :
    eval u (combination i j w a) = ∑ h, a h * (exponent i j w h).prod (fun k e => u k^e) := by
  simp [combination, eval_monomial]

theorem combination_totalDegree (i j : Fin 2) {w : ℕ} (hw : 0<w) {m : ℕ} (a : Fin (m+1) → ℝ) :
    (combination i j w a).totalDegree ≤ w + m/w := by
  apply totalDegree_finsetSum_le
  intro h _
  apply (totalDegree_monomial_le _ _).trans
  rw [exponent, Finsupp.sum_add_index' (by simp) (by simp)]
  simp [Finsupp.sum_single_index]
  exact Nat.add_le_add (Nat.mod_lt _ hw).le (Nat.div_le_div_right (Nat.le_of_lt_succ h.isLt))

theorem combination_degreeOf {i j : Fin 2} (hij : i≠j) {w : ℕ} (hw : 0<w) {m : ℕ}
    (a : Fin (m+1) → ℝ) : (combination i j w a).degreeOf i < w := by
  apply lt_of_le_of_lt (degreeOf_sum_le ..)
  apply (Finset.sup_lt_iff hw).mpr
  intro t _
  by_cases ht : a t = 0
  · simp [ht, hw]
  rw [degreeOf_monomial_eq _ _ ht]; simp [exponent,hij.symm, Nat.mod_lt _ hw]

/-- An explicit degree-controlled polynomial cut at one level. No general position or
quotient-Hilbert-function computation: just an `m+1` monomial basis in a rectangle.
`i` is the variable allowed exponent `< w`. -/
theorem level {α : Type*} (cut : Bisector α) (u : α → Point) {i j : Fin 2} (hij : i≠j)
    (ℓ : ℕ) (s : (Fin ℓ → Bool) → Finset α) {w : ℕ} (hw : 0<w) :
    ∃ p : Poly, p≠0 ∧ p.degreeOf i < w ∧ p.totalDegree ≤ w+2^ℓ/w ∧
      ∀ e b, 2*(half (s e) (fun x => eval (u x) p) b).card ≤ (s e).card := by
  classical
  let e : (Fin ℓ → Bool) ≃ Fin (2^ℓ) := Fintype.equivFinOfCardEq (by simp)
  let v (x : α) (h : Fin (2^ℓ+1)) := (exponent i j w h).prod (fun k t => u x k^t)
  obtain ⟨a, ha, hs⟩ := cut (2^ℓ) (fun k => s (e.symm k)) v
  refine ⟨_, combination_ne_zero hij w ha, combination_degreeOf hij hw a,
    combination_totalDegree i j hw a, fun k b => ?_⟩
  simpa [combination_eval, v] using hs (e k) b

/-- Axis of a bivariate polynomial carrying at least half its total degree. -/
theorem big_axis (f : Poly) : ∃ i j : Fin 2, i≠j ∧ f.totalDegree ≤ 2*f.degreeOf i := by
  have h : f.totalDegree ≤ f.degreeOf 0 + f.degreeOf 1 := by
    unfold totalDegree
    refine Finset.sup_le (fun e he => ?_)
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    exact Nat.add_le_add (monomial_le_degreeOf _ he) (monomial_le_degreeOf _ he)
  by_cases h' : f.degreeOf 1 ≤ f.degreeOf 0
  · exact ⟨0,1, by decide, by omega⟩
  exact ⟨1,0, by decide, by omega⟩

theorem not_dvd_of_small {f q : Poly} {i : Fin 2} (hq : q≠0) (hd : q.degreeOf i<f.degreeOf i) :
    ¬ f ∣ q := by
  rintro ⟨p,rfl⟩
  have h := mul_ne_zero_iff.mp hq
  rw [degreeOf_mul_eq h.1 h.2] at hd
  omega

/-- Rectangular strip width at an unrestricted stage. -/
def width (l : ℕ) := 2^(l/2)

/-- An even and an odd bisection level make one round of four equal buckets. -/
theorem round_bound (cost : ℕ → ℕ) (d A B : ℕ)
    (h : ∀ k, d*(cost (2*k)+cost (2*k+1)) ≤ A*2^k + 3*B*4^k) (r : ℕ) :
    d*(∑ l ∈ range (2*r), cost l) ≤ A*2^r + B*4^r := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=(2*k+1)+1 by omega, sum_range_succ, sum_range_succ, pow_succ, pow_succ]
    nlinarith [h k]

private theorem slots_even (k : ℕ) : 2^(2*k) = (2^k : ℕ)*(2^k) := by
  rw [two_mul, pow_add]

private theorem slots_four (k : ℕ) : (4^k : ℕ)=2^k*2^k := by
  simpa using mul_pow (2 : ℕ) 2 k

private theorem width_even (k : ℕ) : width (2*k) = 2^k := by unfold width; congr 1; omega
private theorem width_odd (k : ℕ) : width (2*k+1) = 2^k := by unfold width; congr 1; omega

private theorem bank_sum (r : ℕ) :
    (∑ l ∈ range (2*r), (width l + 2^l / width l)) ≤ 6*2^r := by
  suffices h : 1*(∑ l ∈ range (2*r), (width l + 2^l / width l)) ≤ 6*2^r+0*4^r by simpa using h
  apply round_bound
  intro k
  rw [width_even, width_odd, pow_succ, slots_even]
  have h := Nat.pow_pos (n:=k) (by decide : 0<2)
  rw [mul_assoc, Nat.mul_div_cancel_left _ h, Nat.mul_div_cancel_left _ h]
  omega

private theorem bank_curve_sum {d v : ℕ} (_hv : 0<v) (hd : d≤2*v) (r : ℕ) :
    d*(∑ l ∈ range (2*r), (min v (width l) + 2^l / min v (width l))) ≤
      6*d*2^r + 2*4^r := by
  apply round_bound
  intro k
  have h := Nat.pow_pos (n:=k) (by decide : 0<2)
  rw [width_even, width_odd,pow_succ, slots_even, slots_four]
  by_cases he : v≤2^k
  · rw [min_eq_left he]
    let t := (2^k : ℕ) * (2^k)
    have ha : d*(t/v) ≤ 2*t := calc
      _ ≤ (2*v)*(t/v) := Nat.mul_le_mul_right _ hd
      _ ≤ 2*t := by nlinarith only [Nat.div_mul_le_self t v]
    have hb : d*(t*2/v) ≤ 2*(t*2) := calc
      _ ≤ (2*v)*(t*2/v) := Nat.mul_le_mul_right _ hd
      _ ≤ 2*(t*2) := by nlinarith only [Nat.div_mul_le_self (t*2) v]
    have hc := Nat.mul_le_mul_left d he
    change d*(v+t/v + (v+t*2/v)) ≤ 6*d*2^k+3*2*t
    nlinarith
  · rw [min_eq_right (by omega), mul_assoc, Nat.mul_div_cancel_left _ h, Nat.mul_div_cancel_left _ h]
    nlinarith

/-- Powers of four can meet the cell-size target with at most a constant factor
overshoot; this includes the cases of empty label sets and `n < K`. -/
theorem choose_round {K : ℕ} (hK : 0<K) (n : ℕ) :
    ∃ r : ℕ, n ≤ 4^r*K ∧ 4^r ≤ 4*(n/K+1) := by
  have hm : n ≤ 4^n*K := calc
    _ ≤ 2^n := Nat.lt_two_pow_self.le
    _ ≤ 4^n := Nat.pow_le_pow_left (by decide) n
    _ ≤ _ := Nat.le_mul_of_pos_right _ hK
  let r := Nat.find (p:=fun t => n≤4^t*K) (Exists.intro n hm)
  refine ⟨r,Nat.find_spec (p:=fun t => n≤4^t*K) ⟨n,hm⟩,?_⟩
  by_cases hr : r=0
  · rw [hr, pow_zero]; exact Nat.mul_pos (by decide) (Nat.succ_pos _)
  have hlt : r-1<r := by omega
  have hl := Nat.find_min (p:=fun t => n≤4^t*K) ⟨n,hm⟩ hlt
  have hlow : 4^(r-1) ≤ n/K := (Nat.le_div_iff_mul_le hK).mpr (by omega)
  have hr' : (r-1)+1=r := by omega
  calc 4^r = 4^(r-1)*4 := by rw [←pow_succ,hr']
       _ ≤ 4*(n/K+1) := by omega

private theorem shrink {α : Type*} (P : Finset α) (u : α → Point) {K r : ℕ} (Q : Fin (2*r) → Poly)
    (h : ∀ ε, 2^(2*r)*(cell P u Q ε).card ≤ P.card) (hP : P.card ≤ 4^r*K) :
    ∀ ε, (cell P u Q ε).card ≤ K := by
  intro ε
  have he := (h ε).trans hP
  rw [slots_even, ←slots_four] at he
  exact le_of_mul_le_mul_left he (Nat.pow_pos (by decide))

/-- In the bulk, `4^r` possible strict sign buckets of size at most `K`, at total
degree at most `6*2^r`. The zero locus is a union of nonzero test curves. -/
theorem bulk {α : Type*} (cut : Bisector α) (P : Finset α) (u : α → Point) {K : ℕ} (hK : 0<K) :
    ∃ (r : ℕ) (Q : Fin (2*r) → Poly), 4^r ≤ 4*(P.card/K+1) ∧
      (∀i, Q i≠0) ∧ (∑i,(Q i).totalDegree) ≤ 6*2^r ∧
      ∀ ε,(cell P u Q ε).card ≤ K := by
  obtain ⟨r,hr,hcap⟩ := choose_round hK P.card
  let cost l := width l + 2^l / width l
  obtain ⟨Q,hQ,hDeg,hCell⟩ := recurse P u (fun q => q≠0) cost (fun l s => by
    obtain ⟨p,hp,-,hc,hs⟩ := level cut u (i:=0) (j:=1) (by decide) l s (w:=width l) (by unfold width; positivity)
    exact ⟨p,hp,hc,hs⟩) (2*r)
  exact ⟨r,Q,hcap,hQ,hDeg.trans (bank_sum r),shrink P u Q hCell hr⟩

/-- On a positive-degree carrier, none of the tests is divisible by it.  In particular,
if it is irreducible and the sites are on it, the exact plane Bézout bound on residual
labels is at most `6*d*2^r+2*4^r`, where `d` is the carrier degree. -/
theorem on_carrier {α : Type*} (cut : Bisector α) (P : Finset α) (u : α → Point) (f : Poly)
    (hd : 0<f.totalDegree) {K : ℕ} (hK : 0<K) :
    ∃ (r : ℕ) (Q : Fin (2*r) → Poly), 4^r ≤ 4*(P.card/K+1) ∧
      (∀i, ¬f ∣ Q i) ∧ f.totalDegree*(∑i,(Q i).totalDegree) ≤ 6*f.totalDegree*2^r+2*4^r ∧
      ∀ ε,(cell P u Q ε).card ≤ K := by
  obtain ⟨i,j,hij,hi⟩ := big_axis f
  have hv : 0<f.degreeOf i := by omega
  obtain ⟨r,hr,hcap⟩ := choose_round hK P.card
  let w l := min (f.degreeOf i) (width l)
  let cost l := w l + 2^l / w l
  obtain ⟨Q,hQ,hDeg,hCell⟩ := recurse P u (fun q => ¬f∣q) cost (fun l s => by
    have hw : 0<w l := lt_min hv (Nat.pow_pos (by decide))
    obtain ⟨p,hp,hax,hc,hs⟩ := level cut u hij l s hw
    exact ⟨p,not_dvd_of_small hp (hax.trans_le (min_le_left ..)),hc,hs⟩) (2*r)
  exact ⟨r,Q,hcap,hQ,(Nat.mul_le_mul_left _ hDeg).trans (bank_curve_sum hv hi r),shrink P u Q hCell hr⟩

end Erdos104.FoldPartition
