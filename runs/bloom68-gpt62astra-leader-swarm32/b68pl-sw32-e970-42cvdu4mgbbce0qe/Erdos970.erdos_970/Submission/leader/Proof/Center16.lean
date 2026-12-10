import Submission.Proof.Adapter16

/-!
# Centering a cost histogram after a fixed mask has been selected

Control of the individual reciprocal sums of the sampled bins does not assert
that an elementary symmetric polynomial equals a power of a reciprocal sum:
the same prime cannot occupy two slots. A uniform bound on the largest
*normalized* point mass makes the discrepancy negligible even after dilution.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Center16
open Finset

section Diag
variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

/-- Independent slot choices, allowing repetitions. -/
noncomputable def tensor (v : I → P → ℝ) : ℝ := ∏ i, ∑ p, v i p

private lemma pair_mass (v : I → P → ℝ) (i j : I) (h : i ≠ j) :
    (∑ f : I → P, if f i=f j then ∏ k, v k (f k) else 0) =
      (∑ p, v i p * v j p) * ∏ k ∈ (univ.erase i).erase j, ∑ q, v k q := by
  classical
  let w (p : P) (k : I) (q : P) := if (k=i ∨ k=j) → q=p then v k q else 0
  have step (f : I → P) : (if f i=f j then ∏ k, v k (f k) else 0) =
      ∑ p, ∏ k, w p k (f k) := by
    simp only [w, prod_ite_zero, mem_univ, forall_true_left]
    have he (p : P) : (∀ k, (k=i ∨ k=j) → f k=p) ↔ f i=p ∧ f j=p := by
      constructor
      · intro hh; exact ⟨hh i (Or.inl rfl), hh j (Or.inr rfl)⟩
      · rintro ⟨ha,hb⟩ k (rfl | rfl) <;> assumption
    simp_rw [he]
    by_cases hh : f i=f j
    · simp [hh]
    · have hh' (p : P) : ¬ (f i=p ∧ f j=p) := fun h ↦ hh (h.1.trans h.2.symm)
      simp [hh, hh']
  calc
    _ = ∑ f : I → P, ∑ p, ∏ k, w p k (f k) := sum_congr rfl (fun f _ ↦ step f)
    _ = ∑ p, ∏ k, ∑ q, w p k q := by rw [sum_comm]; simp_rw [Fintype.prod_sum]
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro p _
      rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase (univ.erase i) _
        (mem_erase.mpr ⟨h.symm, mem_univ j⟩)]
      simp only [w, true_or, or_true, true_implies, Fintype.sum_ite_eq', mul_assoc]
      congr 2
      apply prod_congr rfl
      intro k hk
      obtain ⟨hj, ht⟩ := mem_erase.mp hk
      have hi := (mem_erase.mp ht).1
      simp [hi,hj]

private theorem single_diagonal (v : I → P → ℝ) (u B : ℝ) (hu : 0 ≤ u) (hB : 1≤B)
    (hv : ∀ i p, v i p ∈ Set.Icc 0 u) (hb : ∀ i, ∑ p, v i p ≤ B) (i j : I) :
    (∑ f : I → P, if i≠j ∧ f i=f j then ∏ k, v k (f k) else 0) ≤
      u * B^(Fintype.card I + 1) := by
  classical
  by_cases hij : i=j
  · simp [hij, mul_nonneg hu (pow_nonneg (by linarith : 0 ≤ B) _)]
  simp only [ne_eq, hij, not_false_eq_true, true_and]
  rw [pair_mass v i j hij]
  let S := (univ.erase i).erase j
  have ht : (∏ k∈S, ∑ p, v k p) ≤ B^(Fintype.card I) := by
    refine (prod_le_prod (fun k _ ↦ sum_nonneg (fun p _ ↦ (hv k p).1))
      (fun k _ ↦ hb k)).trans ?_
    simpa using pow_le_pow_right₀ hB (card_le_univ S)
  have hp : ∑ p, v i p*v j p ≤ B*u := by
    refine (sum_le_sum (s := univ) (fun p _ ↦ mul_le_mul_of_nonneg_left (hv j p).2 (hv i p).1)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hb _) hu
  have hB0 : 0 ≤ B := by linarith
  exact (mul_le_mul hp ht (prod_nonneg (fun k _ ↦ sum_nonneg (fun p _ ↦ (hv k p).1)))
    (mul_nonneg hB0 hu)).trans_eq (by ring)

/-- The excess from slot collisions depends on the largest atom `u`, not the
cardinality of the prime bin. This form deliberately overcounts by all ordered
pairs of slots, and permits nonidentical functions at the different slots. -/
theorem diagonal (v : I → P → ℝ) (u B : ℝ) (hu : 0≤u) (hB : 1≤B)
    (hv : ∀i p, v i p ∈ Set.Icc 0 u) (hb : ∀ i, ∑p,v i p≤B) :
    |tensor v - Color16.ordered v| ≤ (Fintype.card I:ℝ)^2 * u * B^(Fintype.card I+1) := by
  classical
  let W (f : I → P) := ∏k, v k (f k)
  let lost (f : I → P) := if Function.Injective f then 0 else W f
  let A (f : I → P) (i j : I) := if i≠j ∧ f i=f j then W f else 0
  have W0 f : 0 ≤ W f := prod_nonneg (fun k _ ↦ (hv k (f k)).1)
  have A0 f i j : 0 ≤ A f i j := by unfold A; split_ifs <;> simp [W0]
  have eqt : tensor v - Color16.ordered v = ∑f, lost f := by
    unfold tensor Color16.ordered
    rw [Fintype.prod_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro f _
    by_cases hf : Function.Injective f <;> simp [hf, W, lost]
  have upper (f : I → P) : lost f ≤ ∑i, ∑j, A f i j := by
    by_cases hf : Function.Injective f
    · simp [lost, hf, sum_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ A0 f i j))]
    obtain ⟨i,j,he,hn⟩ := Function.not_injective_iff.mp hf
    simp only [lost, if_neg hf]
    rw [show W f=A f i j from (if_pos ⟨hn,he⟩).symm]
    exact (single_le_sum (fun k _ ↦ A0 f i k) (mem_univ j)).trans
      (single_le_sum (fun l _ ↦ sum_nonneg (fun k _ ↦ A0 f l k)) (mem_univ i))
  rw [eqt, abs_of_nonneg (sum_nonneg (fun f _ ↦ by dsimp [lost]; split_ifs <;> simp [W0]))]
  calc
    _ ≤ ∑ f, ∑ i, ∑ j, A f i j := sum_le_sum (fun f _ ↦ upper f)
    _ = ∑ i, ∑ j, ∑ f, A f i j := by
      rw [sum_comm]; apply sum_congr rfl; intro _ _; rw [sum_comm]
    _ ≤ ∑ _i : I, ∑ _j : I, u*B^(Fintype.card I+1) := by
      exact sum_le_sum (fun _ _ ↦ sum_le_sum (fun _ _ ↦ single_diagonal v u B hu hB hv hb _ _))
    _ = _ := by simp; ring

end Diag

/-- Product perturbation with an intentionally uniform constant even at empty factors. -/
theorem prod_perturb (S : Finset I) (f g : I → ℝ) (B ε : ℝ) (hB : 1≤B) (he : 0≤ε)
    (hf : ∀i∈S, f i ∈ Set.Icc 0 B) (hg : ∀i∈S, g i ∈ Set.Icc 0 B)
    (hfg : ∀i∈S, |f i-g i|≤ε) :
    |(∏i∈S,f i)-(∏i∈S,g i)| ≤ S.card*ε*B^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hfa := hf _ (mem_insert_self ..)
    have hga := hg _ (mem_insert_self ..)
    have hfg' := hfg _ (mem_insert_self ..)
    have hfs i (hi : i∈S) := hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih hfs (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    have hp : (∏i∈S, f i) ≤ B^S.card := by
      simpa using (prod_le_prod (fun i hi ↦ (hfs i hi).1) (fun i hi ↦ (hfs i hi).2))
    have hp0 := prod_nonneg (s := S) (fun i hi ↦ (hfs i hi).1)
    have hpB : ε*B^S.card ≤ ε*B^S.card*B := le_mul_of_one_le_right
      (mul_nonneg he (pow_nonneg (by linarith : 0≤B) _)) hB
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    have h0 := abs_sub_le (f a*(∏i∈S,f i)) (g a*(∏i∈S,f i)) (g a*(∏i∈S,g i))
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hga.1, abs_of_nonneg hp0] at h0
    have h1 := mul_le_mul hfg' hp hp0 he
    have h2 := mul_le_mul ih' hga.2 hga.1 (by positivity : 0≤S.card*ε*B^S.card)
    push_cast
    rw [pow_succ]
    linarith only [h0,h1,h2,hpB]

section Bin
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Weighted mass furnished to one cost bin. -/
noncomputable def bin (c : P → ℕ) (z : P → ℝ) (u : ℕ) : ℝ :=
  ∑ p, if c p=u then z p else 0

omit [Fintype P] [DecidableEq P] in
private lemma bounds (c : P → ℕ) (z : P → ℝ) (r : List ℕ) {u : ℝ}
    (hu : 0≤u) (hz : ∀ p, z p ∈ Set.Icc 0 u) :
    ∀ i p, Adapter16.weight c z r i p ∈ Set.Icc 0 u := by
  intro i p
  unfold Adapter16.weight
  split_ifs <;> simp [hz,hu]

/-- Histogram sensitivity to mass perturbation in every bin after zeroing or
rescaling arbitrary primes. Only the two vectors' largest atom `u`, mass cap
`B`, and discrepancy `ε` of the bin masses enter; there is no pointwise
comparison, cardinality dependence, or distinct-bin assumption. -/
theorem hist_centers (c : P → ℕ) (l : List P) (r : List ℕ) (x y : P → ℝ)
    (u B ε : ℝ) (hu : 0 ≤ u) (hB : 1≤B) (he : 0≤ε)
    (hl : l.Nodup) (hfull : ∀p,p∈l) (ho : l.Pairwise (fun p q ↦ c q ≤ c p))
    (hr : r.Pairwise (·≥·)) (hx : ∀p,x p ∈ Set.Icc 0 u) (hy : ∀p,y p ∈ Set.Icc 0 u)
    (hbx : ∀k∈r, bin c x k ≤ B) (hby : ∀k∈r, bin c y k ≤ B)
    (heq : ∀k∈r, |bin c x k - bin c y k| ≤ ε) :
    |Pattern16.hist c x l r - Pattern16.hist c y l r| ≤
      2*r.length^2*u*B^(r.length+1) + r.length*ε*B^r.length := by
  classical
  let H (z : P → ℝ) := Pattern16.hist c z l r
  let m : ℝ := Adapter16.mult r
  let X := Adapter16.weight c x r
  let Y := Adapter16.weight c y r
  have hx' (i : Fin r.length) : ∑ p,X i p ≤ B := hbx _ (r.get_mem i)
  have hy' (i : Fin r.length) : ∑ p,Y i p ≤ B := hby _ (r.get_mem i)
  have hx0 i : 0 ≤ ∑ p,X i p := sum_nonneg (fun p _ ↦ (bounds c x r hu hx i p).1)
  have hy0 i : 0 ≤ ∑ p,Y i p := sum_nonneg (fun p _ ↦ (bounds c y r hu hy i p).1)
  have hdx := diagonal X u B hu hB (bounds _ _ _ hu hx) hx'
  have hdy := diagonal Y u B hu hB (bounds _ _ _ hu hy) hy'
  have hm : 1 ≤ m := by
    change (1:ℝ) ≤ (Adapter16.mult r:ℝ)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Adapter16.mult_pos r).ne')
  have hp : |tensor X - tensor Y| ≤ r.length*ε*B^r.length := by
    simpa [tensor] using prod_perturb univ (fun i ↦ ∑p,X i p) (fun i ↦ ∑p,Y i p)
      B ε hB he (fun i _ ↦ ⟨hx0 i,hx' i⟩) (fun i _ ↦ ⟨hy0 i,hy' i⟩)
      (fun i _ ↦ heq _ (r.get_mem i))
  rw [abs_sub_comm, Adapter16.ordered_hist c x l r hl hfull ho hr] at hdx
  rw [Adapter16.ordered_hist c y l r hl hfull ho hr] at hdy
  simp only [Fintype.card_fin] at hdx hdy
  have h := (abs_sub_le (m*H x) (tensor X) (m*H y)).trans
    (add_le_add hdx ((abs_sub_le (tensor X) (tensor Y) (m*H y)).trans (add_le_add hp hdy)))
  rw [← mul_sub, abs_mul, abs_of_nonneg (zero_le_one.trans hm)] at h
  refine (le_mul_of_one_le_left (abs_nonneg (H x-H y)) hm).trans (h.trans_eq ?_)
  ring

omit [Fintype P] [DecidableEq P] in
/-- Per-bin rescaling is exactly multiplicative on a cost pattern. -/
theorem hist_scale (c : P → ℕ) (l : List P) (r : List ℕ) (h : ℕ → ℝ) (z : P → ℝ) :
    Pattern16.hist c (fun p ↦ h (c p)*z p) l r =
      (r.map h).prod * Pattern16.hist c z l r := by
  unfold Pattern16.hist
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  by_cases he : r=s.map c
  · simp [he,List.prod_map_mul,Function.comp_def]
  · simp [he]

/-- Full-bin model centering for an arbitrary fixed sampled mask `S`: if its
*diluted* reciprocal sums meet their normalized per-bin budgets, then the exact
sampled distinct-prime Euler histogram is within the stated error of its
predictably thinned full-model histogram. Repeated slots are allowed. -/
theorem sampled_center (c : P → ℕ) (l : List P) (r : List ℕ) (g : P → ℝ)
    (h : ℕ → ℝ) (S : Finset P) (u B ε : ℝ) (hu : 0 ≤ u) (hB : 1≤B) (he : 0≤ε)
    (hl : l.Nodup) (hfull : ∀p,p∈l) (ho : l.Pairwise (fun p q ↦ c q ≤ c p))
    (hr : r.Pairwise (·≥·)) (hh : ∀ k, 0<h k) (hg : ∀p,g p ∈ Set.Icc 0 u)
    (hs : ∀p∈S, g p/h (c p) ≤ u)
    (hsum : ∀ k ∈ r, bin c (fun p ↦ if p∈S then g p/h (c p) else 0) k ≤ B)
    (hb : ∀ k∈r, bin c g k ≤ B)
    (heq : ∀k∈r, |bin c (fun p ↦ if p∈S then g p/h (c p) else 0) k - bin c g k| ≤ ε) :
    |Pattern16.hist c (fun p ↦ if p∈S then g p else 0) l r -
      (r.map h).prod * Pattern16.hist c g l r| ≤
      (r.map h).prod * (2*r.length^2*u*B^(r.length+1) + r.length*ε*B^r.length) := by
  let x (p : P) := if p∈S then g p/h (c p) else 0
  have hx p : x p ∈ Set.Icc 0 u := by
    dsimp [x]; split_ifs with hp
    · exact ⟨div_nonneg (hg p).1 (hh _).le,hs p hp⟩
    · exact ⟨le_rfl,hu⟩
  have e : (fun p ↦ if p∈S then g p else 0)=(fun p ↦ h (c p)*x p) := by
    funext p; by_cases hm : p∈S
    · simp only [x,hm,if_true]; field_simp [(hh (c p)).ne']
    · simp [x,hm]
  have h0 := List.prod_nonneg (s := r.map h) (fun t ht ↦ by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
    exact (hh k).le)
  rw [e,hist_scale, ← mul_sub,abs_mul,abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left
    (hist_centers c l r x g u B ε hu hB he hl hfull ho hr hx hg hsum hb heq) h0

/-- The actual signed selector does not normalize twice when moving the rate
through the `if` selecting a bin. -/
theorem norm_bin (c : P → ℕ) (g : P → ℝ) (h : ℕ → ℝ) (S : Finset P) (k : ℕ) :
    bin c (fun p ↦ if p∈S then g p/h (c p) else 0) k =
      (∑ p∈S, if c p=k then g p else 0)/h k := by
  classical
  unfold bin
  rw [sum_div]
  conv_rhs => rw [show S = univ.filter (fun p ↦ p∈S) by simp, sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : c p=k <;> by_cases hh : p∈S <;> simp [hp,hh]

/-- The empirical input in raw (unnormalized) bin-sum units. -/
theorem budget_center (c : P → ℕ) (l : List P) (r : List ℕ) (g : P → ℝ)
    (h : ℕ → ℝ) (S : Finset P) (u B ε : ℝ) (hu : 0 ≤ u) (hB : 1≤B) (he : 0≤ε)
    (hl : l.Nodup) (hfull : ∀p,p∈l) (ho : l.Pairwise (fun p q ↦ c q ≤ c p))
    (hr : r.Pairwise (·≥·)) (hh : ∀ k, 0<h k) (hg : ∀p,g p ∈ Set.Icc 0 u)
    (hs : ∀p∈S, g p/h (c p) ≤ u) (hb : ∀k∈r,bin c g k + ε ≤ B)
    (heq : ∀k∈r, |(∑p∈S, if c p=k then g p else 0) - h k*bin c g k| ≤ h k*ε) :
    |Pattern16.hist c (fun p ↦ if p∈S then g p else 0) l r -
      (r.map h).prod * Pattern16.hist c g l r| ≤
      (r.map h).prod * (2*r.length^2*u*B^(r.length+1) + r.length*ε*B^r.length) := by
  have e (k) (hk : k∈r) :
      |bin c (fun p ↦ if p∈S then g p/h (c p) else 0) k-bin c g k| ≤ ε := by
    rw [norm_bin]
    calc
      _ = |((∑p∈S,if c p=k then g p else 0)-h k*bin c g k)/h k| := by
        congr 1; field_simp [(hh k).ne']
      _ ≤ _ := by rw [abs_div, abs_of_pos (hh k), div_le_iff₀ (hh k)]; simpa only [mul_comm ε] using heq k hk
  apply sampled_center c l r g h S u B ε hu hB he hl hfull ho hr hh hg hs _ _ e
  · intro k hk; linarith only [(abs_le.mp (e k hk)).2,hb k hk]
  · intro k hk; linarith only [he, hb k hk]

end Bin
end Erdos970.Center16
