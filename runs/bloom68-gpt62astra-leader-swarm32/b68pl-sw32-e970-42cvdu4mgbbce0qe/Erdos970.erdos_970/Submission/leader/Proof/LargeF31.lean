import Submission.Proof.RecipPhase19

/-! # Bilinear cancellation of a large archimedean reciprocal phase

The congruence-dependent multiplier is allowed to be arbitrary and bounded,
periodic only on the second arm.  Product constraints are retained exactly.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset Complex
open scoped ComplexConjugate
namespace Erdos970.LargeF31
open RecipPhase19
noncomputable section

/-- Order-convex integer sections, including the empty set. -/
def Between (S : Finset ℕ) : Prop :=
  ∀ a∈S, ∀ b∈S, ∀ x, a ≤ x → x ≤ b → x∈S

/-- The CRT fiber of a convex finite set is a consecutive progression. -/
lemma progression (S : Finset ℕ) {q c:ℕ} (hs:Between S)
    (h : (S.filter fun x => x%q=c).Nonempty) :
    ∃ a∈S, ∃ b∈S, ∃ k:ℕ,
      a+q*k = b+q ∧ (S.filter fun x => x%q=c)=(range k).image (fun i => a+q*i) := by
  let B := S.filter fun x => x%q=c
  let a := B.min' h
  let b := B.max' h
  obtain ⟨haS,hac⟩ := mem_filter.mp (min'_mem B h)
  obtain ⟨hbS,hbc⟩ := mem_filter.mp (max'_mem B h)
  have hab : a≤b := min'_le B b (max'_mem B h)
  have habc : a ≡ b [MOD q] := hac.trans hbc.symm
  have hdiv := Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hab).mp habc)
  refine ⟨a,haS,b,hbS,(b-a)/q+1,?_,?_⟩
  · rw [Nat.mul_succ]; omega
  ext x
  rw [mem_filter,mem_image]
  constructor
  · intro ⟨hxS,hxc⟩
    have hx : x∈B := mem_filter.mpr ⟨hxS,hxc⟩
    have hax : a ≤ x := min'_le B x hx
    have hxb : x ≤ b := le_max' B x hx
    have hxdiv := Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hax).mp (show a≡x [MOD q] from hac.trans hxc.symm))
    exact ⟨(x-a)/q,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))),by omega⟩
  · rintro ⟨i,hi,rfl⟩
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have hax : a ≤ a+q*i := by omega
    have hxb : a+q*i ≤ b := by have := Nat.mul_le_mul_left q hi'; omega
    exact ⟨hs _ haS _ hbS _ hax hxb,by simpa [Nat.add_mod] using hac⟩

/-- A reciprocal exponential on each individual unit or nonunit fiber. -/
lemma fiber {S : Finset ℕ} {q c N:ℕ} (hq:0 < q) (hqN:q ≤ N) (hs:Between S)
    (hS:S⊆Ico N (2*N)) {Z:ℝ} (hz:Z≠0) (hh: |Z| *(q:ℝ) ≤ (N:ℝ)^2) :
    ‖∑ n∈S with n%q=c, E (Z/n)‖ ≤ 24*(N:ℝ)^2/(|Z| *q)+|Z|/N := by
  rcases (S.filter fun x => x%q=c).eq_empty_or_nonempty with h|h
  · rw [h,sum_empty,norm_zero]; positivity
  obtain ⟨a,ha,b,hb,k,hk,he⟩ := progression S hs h
  have hN := hq.trans_le hqN
  have hNa := (mem_Ico.mp (hS ha)).1
  have hbN := (mem_Ico.mp (hS hb)).2
  have ha' : (0:ℝ) < a := by exact_mod_cast hN.trans_le hNa
  have hNa' : (N:ℝ) ≤ a := by exact_mod_cast hNa
  have hN' : (0:ℝ)<N := by exact_mod_cast hN
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hp : (a:ℝ)+q*k ≤ 3*N := by exact_mod_cast (show a+q*k ≤ 3*N by omega)
  have hp' : (a:ℝ)+q*(k+1) ≤ 4*N := by
    exact_mod_cast (show a+q*(k+1) ≤ 4*N by rw [Nat.mul_succ]; omega)
  rw [he,sum_image (fun i _ j _ hij => by exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel hij))]
  push_cast
  apply (recip_sum ha' hq' hz (hh.trans (by gcongr)) k).trans
  have hP := mul_le_mul_of_nonneg_left (mul_le_mul hp hp' (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 2)
  apply add_le_add _ (by gcongr)
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [hP]

/-- Periodic multipliers in the second variable can be arbitrary; over a whole
section they cost only `q|Z|/N`, and NO factor `q` on the first reciprocal term. -/
lemma periodic_section {S : Finset ℕ} {q N:ℕ} (hq:0 < q) (hqN:q ≤ N) (hs:Between S)
    (hS:S⊆Ico N (2*N)) {Z:ℝ} (hz:Z≠0) (hh: |Z| *(q:ℝ) ≤ (N:ℝ)^2)
    (v:ℕ→ℂ) (hv:∀ c∈range q, ‖v c‖ ≤ 1) :
    ‖∑ n∈S, v (n%q)*E (Z/n)‖ ≤ 24*(N:ℝ)^2/|Z|+q*|Z|/N := by
  rw [← sum_fiberwise_of_maps_to (g:=fun n:ℕ => n%q) (t:=range q) (fun n (_:n∈S) => mem_range.mpr (Nat.mod_lt _ hq))]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _c∈range q, (24*(N:ℝ)^2/(|Z| *q)+|Z|/N) := by
      apply sum_le_sum; intro c hc
      have he : (∑n∈S with n%q=c, v (n%q)*E (Z/n)) = v c * ∑n∈S with n%q=c,E (Z/n) := by
        rw [mul_sum]; apply sum_congr rfl; intro n hn; rw [(mem_filter.mp hn).2]
      rw [he,norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hv _ hc)).trans
      exact fiber hq hqN hs hS hz hh
    _ = _ := by
      simp only [sum_const,card_range,nsmul_eq_mul]
      have hq' : (q:ℝ)≠0 := by positivity
      field_simp

/-- The arithmetic-periodic twist and the product window.  Other masks
restricting only one variable can be put into its independent coefficient. -/
def entry (q l r:ℕ) (T:ℝ) (phase:ℕ→ℕ→ℂ) (m n:ℕ) : ℂ :=
  if l ≤ m*n ∧ m*n < r then phase m (n%q)*E (T/(m*n)) else 0

lemma pair_trivial {M N q l r i j:ℕ} {T:ℝ} {phase:ℕ→ℕ→ℂ}
    (hq:0 < q) (hp:∀ m∈Ico M (2*M), ∀ c∈range q, ‖phase m c‖ ≤ 1)
    (hi:i∈Ico M (2*M)) (hj:j∈Ico M (2*M)) :
    ‖∑n∈Ico N (2*N), conj (entry q l r T phase i n) * entry q l r T phase j n‖ ≤ (N:ℝ) := by
  have h {m n} (hm : m∈Ico M (2*M)) : ‖entry q l r T phase m n‖ ≤ 1 := by
    unfold entry; split
    · simpa [norm_mul] using hp _ hm _ (mem_range.mpr (Nat.mod_lt n hq))
    · simp
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑_n∈Ico N (2*N),(1:ℝ) := by
      apply sum_le_sum; intro n _; rw [norm_mul,norm_conj]
      exact mul_le_one₀ (h hi) (norm_nonneg _) (h hj)
    _ = _ := by simp [show 2*N-N=N by omega]

set_option maxHeartbeats 500000 in
lemma pair_osc {M N q l r i j:ℕ} {T Z:ℝ} {phase:ℕ→ℕ→ℂ}
    (hq:0 < q) (hqN:q ≤ N) (hp:∀ m∈Ico M (2*M), ∀ c∈range q, ‖phase m c‖ ≤ 1)
    (hi:i∈Ico M (2*M)) (hj:j∈Ico M (2*M)) (hZ:Z = T/j-T/i) (hz:Z≠0) (hh: |Z| *q ≤ (N:ℝ)^2) :
    ‖∑n∈Ico N (2*N), conj (entry q l r T phase i n) * entry q l r T phase j n‖ ≤ 24*(N:ℝ)^2/|Z|+q*|Z|/N := by
  let P (m n:ℕ) := l ≤ m*n ∧ m*n<r
  let S := (Ico N (2*N)).filter fun n => P i n ∧ P j n
  have hs : Between S := by
    intro a ha b hb x hax hxb
    obtain ⟨haN,hai,haj⟩ := mem_filter.mp ha
    obtain ⟨hbN,hbi,hbj⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp haN).1.trans hax,hxb.trans_lt (mem_Ico.mp hbN).2⟩,
      ⟨hai.1.trans (Nat.mul_le_mul_left _ hax),(Nat.mul_le_mul_left _ hxb).trans_lt hbi.2⟩,
      ⟨haj.1.trans (Nat.mul_le_mul_left _ hax),(Nat.mul_le_mul_left _ hxb).trans_lt hbj.2⟩⟩
  have he : (∑n∈Ico N (2*N), conj (entry q l r T phase i n)*entry q l r T phase j n) =
      ∑n∈S, (conj (phase i (n%q))*phase j (n%q))*E (Z/n) := by
    dsimp only [S]; rw [sum_filter]
    apply sum_congr rfl; intro n _
    change conj (if P i n then _ else 0) * (if P j n then _ else 0) = _
    by_cases h : P i n <;> by_cases h' : P j n <;> simp only [h,h', if_true, if_false, 
      and_true, and_false, map_zero, map_mul, mul_zero, zero_mul]
    rw [hZ, sub_div,E_sub]
    simp only [div_div]; ring
  rw [he]; exact periodic_section hq hqN hs (filter_subset ..) hz hh (fun c => conj (phase i c)*phase j c) (by
    intro c hc; rw [norm_mul,norm_conj]; exact mul_le_one₀ (hp _ hi _ hc) (norm_nonneg _) (hp _ hj _ hc))

private lemma cast_gap (i j:ℕ) : (i.dist j : ℝ) = |(i:ℝ)-j| := by
  rcases le_total i j with h|h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (by exact_mod_cast sub_nonpos.mpr (show (i:ℤ) ≤ j by exact_mod_cast h))]; ring
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr (show (j:ℤ) ≤ i by exact_mod_cast h))]

/-- On a separated dyadic pair the reciprocal frequencies have a uniform
size and separation; no differentiability or averaging of the weights. -/
lemma pair_far {M N q l r i j d:ℕ} {T F:ℝ} {phase:ℕ→ℕ→ℂ}
    (hM:0 < M) (hq:0 < q) (hqN:q ≤ N) (hd:0 < d) (hf:0 < F) (ht: |T|=F*M*N) (hfq:F*q ≤ N)
    (hp:∀ m∈Ico M (2*M), ∀ c∈range q, ‖phase m c‖ ≤ 1)
    (hi:i∈Ico M (2*M)) (hj:j∈Ico M (2*M)) (hdij:d ≤ i.dist j) :
    ‖∑n∈Ico N (2*N), conj (entry q l r T phase i n)*entry q l r T phase j n‖ ≤ 96*(N:ℝ)*M/(d*F)+q*F := by
  let Z := T/j-T/i
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hN' : (0:ℝ)<N := by exact_mod_cast hq.trans_le hqN
  obtain ⟨hi1,hi2⟩ := mem_Ico.mp hi
  obtain ⟨hj1,hj2⟩ := mem_Ico.mp hj
  have hi' : (0:ℝ) < i := by exact_mod_cast hM.trans_le hi1
  have hj' : (0:ℝ)<j := by exact_mod_cast hM.trans_le hj1
  have hd1 : (d:ℝ) ≤ i.dist j := by exact_mod_cast hdij
  have hd2 : (i.dist j:ℝ) ≤ M := by
    exact_mod_cast (show i.dist j ≤ M by rw [Nat.dist]; omega)
  have hgap : |Z| *((i:ℝ)*j) = (i.dist j:ℝ)*(F*M*N) := by
    rw [cast_gap,← ht,← abs_mul,← abs_of_pos (mul_pos hi' hj'),← abs_mul]
    congr 1; dsimp [Z]; field_simp
  have hlow : (M:ℝ)*M ≤ (i:ℝ)*j := by
    exact_mod_cast Nat.mul_le_mul hi1 hj1
  have hhigh : (i:ℝ)*j ≤ (2*(M:ℝ))*(2*M) := by
    exact_mod_cast Nat.mul_le_mul hi2.le hj2.le
  have hzu : |Z| ≤ F*N := by
    apply (mul_le_mul_iff_left₀ (mul_pos hi' hj')).mp
    calc
      _ = (i.dist j:ℝ)*(F*M*N) := hgap
      _ ≤ (M:ℝ)*(F*M*N) := by gcongr
      _ = F*N*((M:ℝ)*M) := by ring
      _ ≤ _ := by gcongr
  have hzl : (d:ℝ)*(F*N) ≤ 4*M*|Z| := by
    apply (mul_le_mul_iff_left₀ hM').mp
    calc
      _ = (d:ℝ)*(F*M*N) := by ring
      _ ≤ (i.dist j:ℝ)*(F*M*N) := mul_le_mul_of_nonneg_right hd1 (by positivity)
      _ = |Z| *((i:ℝ)*j) := hgap.symm
      _ ≤ |Z| *((2*(M:ℝ))*(2*M)) := by gcongr
      _ = _ := by ring
  have hz : Z≠0 := by intro hz; rw [hz,abs_zero,mul_zero] at hzl; linarith [mul_pos hd' (mul_pos hf hN')]
  have hh : |Z| *(q:ℝ) ≤ (N:ℝ)^2 := calc
    _ ≤ F*N*q := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hfq hN'.le]
  apply (pair_osc hq hqN hp hi hj (show Z=_ by rfl) hz hh).trans
  apply add_le_add
  · rw [div_le_div_iff₀ (abs_pos.mpr hz) (mul_pos hd' hf)]
    linarith only [mul_le_mul_of_nonneg_left hzl (by positivity : 0 ≤ 24*(N:ℝ))]
  · rw [div_le_iff₀ hN']; linarith only [mul_le_mul_of_nonneg_left hzu (by positivity : 0 ≤ (q:ℝ))]

private lemma near_card (M i:ℕ) {d:ℕ} (hd:0 < d) :
    ((Ico M (2*M)).filter fun j => i.dist j < d).card ≤ 3*d := by
  apply (card_le_card (t:=Icc (i-d) (i+d)) (by
    intro j hj
    have := (mem_filter.mp hj).2
    rw [Nat.dist] at this
    exact mem_Icc.mpr (by omega))).trans
  rw [Nat.card_Icc]; omega

lemma corr_row {M N q l r i d:ℕ} {T F:ℝ} {phase:ℕ→ℕ→ℂ}
    (hM:0 < M) (hq:0 < q) (hqN:q ≤ N) (hd:0 < d) (hf:0 < F) (ht: |T|=F*M*N) (hfq:F*q ≤ N)
    (hp:∀ m∈Ico M (2*M), ∀ c∈range q, ‖phase m c‖ ≤ 1) (hi:i∈Ico M (2*M)) :
    (∑j∈Ico M (2*M),‖∑n∈Ico N (2*N),conj (entry q l r T phase i n)*entry q l r T phase j n‖) ≤
      3*(d:ℝ)*N+M*(96*(N:ℝ)*M/(d*F)+q*F) := by
  let C := 96*(N:ℝ)*M/(d*F)+q*F
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∑j∈Ico M (2*M),((if i.dist j < d then (N:ℝ) else 0)+C) := by
      apply sum_le_sum; intro j hj; split_ifs with h
      · apply (pair_trivial hq hp hi hj).trans; linarith only [hC]
      · rw [zero_add]; exact pair_far hM hq hqN hd hf ht hfq hp hi hj (by omega)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,Nat.card_Ico,show 2*M-M=M by omega,nsmul_eq_mul,nsmul_eq_mul]
      apply add_le_add _ le_rfl
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast near_card M i hd) (by positivity)

/-- Full Schur--Cauchy bilinear estimate for a reciprocal product window,
with arbitrary period-dependent phases and a user-chosen diagonal band `d`. -/
lemma bilinear_sq {M N q l r d:ℕ} {T F A B:ℝ} {phase:ℕ→ℕ→ℂ} {a b:ℕ→ℂ}
    (hM:0 < M) (hq:0 < q) (hqN:q ≤ N) (hd:0 < d) (hf:0 < F) (ht: |T|=F*M*N) (hfq:F*q ≤ N)
    (hp:∀ m∈Ico M (2*M), ∀ c∈range q, ‖phase m c‖ ≤ 1) (hA:0 ≤ A) (hB:0 ≤ B)
    (ha:∀m∈Ico M (2*M), ‖a m‖ ≤ A) (hb:∀n∈Ico N (2*N), ‖b n‖ ≤ B) :
    ‖∑n∈Ico N (2*N), b n * ∑m∈Ico M (2*M), a m * entry q l r T phase m n‖^2 ≤
      A^2*B^2*M*N*(3*(d:ℝ)*N+M*(96*(N:ℝ)*M/(d*F)+q*F)) := by
  let V := entry q l r T phase
  let Q (i j:ℕ) := ‖∑n∈Ico N (2*N), conj (V i n)*V j n‖
  let C := 3*(d:ℝ)*N+M*(96*(N:ℝ)*M/(d*F)+q*F)
  have hs (i:ℕ) (hi:i∈Ico M (2*M)) :
      (∑j∈Ico M (2*M),(‖a i‖*‖a j‖)*Q i j) ≤ A^2*C := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (corr_row (l:=l) (r:=r) hM hq hqN hd hf ht hfq hp hi) (sq_nonneg A))
    dsimp only [Q,V]; rw [mul_sum]; apply sum_le_sum; intro j hj
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [pow_two]; exact mul_le_mul (ha _ hi) (ha _ hj) (norm_nonneg _) hA
  have h1 : ∑n∈Ico N (2*N), ‖b n‖^2 ≤ N*B^2 := by
    calc
      _ ≤ ∑_n∈Ico N (2*N), B^2 := by
        apply sum_le_sum; intro n hn; exact (sq_le_sq₀ (norm_nonneg _) hB).mpr (hb n hn)
      _ = _ := by simp [show 2*N-N=N by omega]
  have h2 : (∑i∈Ico M (2*M), ∑j∈Ico M (2*M), (‖a i‖*‖a j‖)*Q i j) ≤ M*(A^2*C) := by
    calc
      _ ≤ ∑_i∈Ico M (2*M), A^2*C := sum_le_sum hs
      _ = _ := by simp [show 2*M-M=M by omega]
  apply (RecipPhase19.bilinear_sq (Ico M (2*M)) (Ico N (2*N)) a b V).trans
  apply (mul_le_mul h1 h2 (by dsimp [Q]; positivity) (by positivity)).trans
  dsimp only [C]; exact le_of_eq (by ring)

/-- Uniform log/power saving on an arbitrary product slab. At a target
factor `D≥1`, require `F ≥ D⁴`, `D² ≤ M`, `qFD² ≤ N`. The theorem does
not charge the variation or cardinality of the masks on either arm. -/
lemma saving {M N q l r:ℕ} {T F A B D:ℝ} {phase:ℕ→ℕ→ℂ} {a b:ℕ→ℂ}
    (hq:0 < q) (hD:1 ≤ D) (hM:D^2 ≤ M) (hF:D^4 ≤ F) (ht: |T|=F*M*N) (hN:q*F*D^2 ≤ N)
    (hp:∀ m∈Ico M (2*M), ∀ c∈range q, ‖phase m c‖ ≤ 1) (hA:0 ≤ A) (hB:0 ≤ B)
    (ha:∀m∈Ico M (2*M), ‖a m‖ ≤ A) (hb:∀n∈Ico N (2*N), ‖b n‖ ≤ B) :
    ‖∑n∈Ico N (2*N), b n * ∑m∈Ico M (2*M), a m * entry q l r T phase m n‖ ≤ 11*A*B*M*N/D := by
  have hD' : 0<D := by linarith
  have hD1 : 1 ≤ D^2 := one_le_pow₀ hD
  have hf : 1 ≤ F := (one_le_pow₀ hD).trans hF
  have hf' : 0<F := by linarith
  have hM0 : 0<M := by exact_mod_cast (zero_lt_one.trans_le (hD1.trans hM) : (0:ℝ)<M)
  have hfq : F*q ≤ N := calc
    _ = q*F := by ring
    _ ≤ q*F*D^2 := le_mul_of_one_le_right (by positivity) hD1
    _ ≤ _ := hN
  have hqN : q ≤ N := by
    exact_mod_cast ((le_mul_of_one_le_left (by positivity) hf).trans hfq : (q:ℝ) ≤ N)
  let d := ⌊(M:ℝ)/D^2⌋₊+1
  have hd : 0<d := Nat.zero_lt_succ _
  have hDr : 0 < D^2 := by positivity
  have hd1 : (M:ℝ) ≤ d*D^2 := (div_le_iff₀ hDr).mp (by
    dsimp [d]; push_cast; exact (Nat.lt_floor_add_one _).le)
  have hd2 : (d:ℝ)*D^2 ≤ 2*M := by
    dsimp [d]; push_cast
    have hh := (le_div_iff₀ hDr).mp (Nat.floor_le (by positivity : 0 ≤ (M:ℝ)/D^2))
    linarith only [hh,hM]
  have hMF : (M:ℝ)*D^2 ≤ d*F := calc
    _ ≤ ((d:ℝ)*D^2)*D^2 := mul_le_mul_of_nonneg_right hd1 hDr.le
    _ = (d:ℝ)*D^4 := by ring
    _ ≤ _ := by gcongr
  have hfar : (96*(N:ℝ)*M/(d*F)+q*F)*D^2 ≤ 97*N := by
    rw [add_mul]
    have hf1 : 96*(N:ℝ)*M/(d*F)*D^2 ≤ 96*N := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (show 0 < (d:ℝ)*F by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hMF (by positivity : 0 ≤ 96*(N:ℝ))]
    linarith only [hN,hf1]
  have htotal : 3*(d:ℝ)*N+M*(96*(N:ℝ)*M/(d*F)+q*F) ≤ 103*(M:ℝ)*N/D^2 := by
    rw [le_div_iff₀ hDr]
    linarith only [mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ 3*(N:ℝ)),mul_le_mul_of_nonneg_left hfar (by positivity : 0 ≤ (M:ℝ))]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (bilinear_sq (l:=l) (r:=r) hM0 hq hqN hd hf' ht hfq hp hA hB ha hb).trans
  calc
    _ ≤ A^2*B^2*M*N*(103*(M:ℝ)*N/D^2) := by gcongr
    _ = (103*(A*B*M*N)^2)/D^2 := by ring
    _ ≤ (121*(A*B*M*N)^2)/D^2 := by gcongr; norm_num
    _ = _ := by ring

/-- Direct sum over actual dyadic subfamilies with genuine `ZMod q` twist.
No coprimality condition on the families or on the argument of the twist
is needed, and the result is uniform on all product subintervals. -/
lemma slab_saving {M N q l r:ℕ} {S P:Finset ℕ} {T F A B D:ℝ}
    {phase:ℕ→ZMod q→ℂ} {a b:ℕ→ℂ}
    (hq:0 < q) (hD:1 ≤ D) (hM:D^2 ≤ M) (hF:D^4 ≤ F) (ht: |T|=F*M*N) (hN:q*F*D^2 ≤ N)
    (hS:S⊆Ico M (2*M)) (hP:P⊆Ico N (2*N)) (hp:∀m∈S, ∀c, ‖phase m c‖ ≤ 1)
    (hA:0 ≤ A) (hB:0 ≤ B) (ha:∀m∈S, ‖a m‖ ≤ A) (hb:∀n∈P, ‖b n‖ ≤ B) :
    ‖∑m∈S, a m * ∑n∈P with l ≤ m*n ∧ m*n < r,
      b n * phase m n * E (T/(m*n))‖ ≤ 11*A*B*M*N/D := by
  classical
  let v (m c:ℕ) := if m∈S then phase m c else 0
  let a₀ (m:ℕ) := if m∈S then a m else 0
  let b₀ (n:ℕ) := if n∈P then b n else 0
  have H := saving (q:=q) (l:=l) (r:=r) (T:=T) (phase:=v) (a:=a₀) (b:=b₀) hq hD hM hF ht hN
    (fun m _ c _ => by dsimp [v]; split_ifs with h; exact hp _ h _; simp) hA hB
    (fun m _ => by dsimp [a₀]; split_ifs with h; exact ha _ h; simpa using hA)
    (fun n _ => by dsimp [b₀]; split_ifs with h; exact hb _ h; simpa using hB)
  apply le_trans (le_of_eq (congrArg norm ?_)) H
  calc
    _ = ∑n∈P, b n * ∑m∈S, a m * entry q l r T v m n := by
      simp only [sum_filter,mul_sum]
      rw [sum_comm]; apply sum_congr rfl; intro n _; apply sum_congr rfl; intro m hm
      simp only [entry,v,hm,↓reduceIte,ZMod.natCast_mod]; split <;> ring
    _ = _ := by
      apply sum_subset_zero_on_sdiff hP
      · intro n hn; dsimp only [b₀]; rw [if_neg (mem_sdiff.mp hn).2,zero_mul]
      · intro n hn; dsimp only [b₀]; rw [if_pos hn]
        congr 1; apply sum_subset_zero_on_sdiff hS
        · intro m hm; dsimp only [a₀]; rw [if_neg (mem_sdiff.mp hm).2,zero_mul]
        · intro m hm; dsimp only [a₀]; rw [if_pos hm]

/-- In a typical large-arch box it suffices that `F≤M` and `q F²≤N`:
all fourth roots of `F` already meet the three requirements of `slab_saving`. -/
lemma slab_quarter {M N q l r:ℕ} {S P:Finset ℕ} {T F A B D:ℝ}
    {phase:ℕ→ZMod q→ℂ} {a b:ℕ→ℂ}
    (hq:0 < q) (hD:1 ≤ D) (hF:D^4 ≤ F) (ht: |T|=F*M*N) (hM:F ≤ M) (hN:q*F^2 ≤ N)
    (hS:S⊆Ico M (2*M)) (hP:P⊆Ico N (2*N)) (hp:∀m∈S, ∀c, ‖phase m c‖ ≤ 1)
    (hA:0 ≤ A) (hB:0 ≤ B) (ha:∀m∈S, ‖a m‖ ≤ A) (hb:∀n∈P, ‖b n‖ ≤ B) :
    ‖∑m∈S, a m * ∑n∈P with l ≤ m*n ∧ m*n < r,
      b n * phase m n * E (T/(m*n))‖ ≤ 11*A*B*M*N/D := by
  have hs : D^2 ≤ F := (pow_le_pow_right₀ hD (by decide : 2 ≤ 4)).trans hF
  have hF' : 0 ≤ F := (sq_nonneg _).trans hs
  apply slab_saving hq hD (hs.trans hM) hF ht _ hS hP hp hA hB ha hb
  simpa [pow_two,mul_assoc] using (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (q:ℝ)*F)).trans (by simpa [pow_two,mul_assoc] using hN)

end
end Erdos970.LargeF31
