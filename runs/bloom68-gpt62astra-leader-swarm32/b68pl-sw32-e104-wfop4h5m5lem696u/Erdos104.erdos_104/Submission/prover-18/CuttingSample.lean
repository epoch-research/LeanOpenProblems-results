import FormalConjecturesUtil

/-! A finite double-sampling lemma for bounded-conflict localization. -/

open Finset
namespace Erdos104.Cutting
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def wt (p : ℝ) (S : Finset I) : ℝ := p ^ S.card * (1-p) ^ Sᶜ.card

def present (D L R : Finset I) : Prop := D ⊆ R ∧ Disjoint R L
instance (D L R : Finset I) : Decidable (present D L R) :=
  inferInstanceAs (Decidable (D ⊆ R ∧ Disjoint R L))

lemma wt_nonneg {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) (S : Finset I) : 0 ≤ wt p S := by
  have : 0 ≤ 1-p := sub_nonneg.mpr h'
  unfold wt; positivity

theorem cylinder (p : ℝ) (D L : Finset I) (hDL : Disjoint D L) :
    (∑ R : Finset I, (if present D L R then wt p R else 0)) =
      p ^ D.card * (1-p) ^ L.card := by
  classical
  let f : I → ℝ := fun i => if i ∈ L then 0 else p
  let g : I → ℝ := fun i => if i ∈ D then 0 else 1-p
  calc
    _ = ∑ R : Finset I, (∏ i ∈ R, f i) * ∏ i ∈ Rᶜ, g i := by
      refine sum_congr rfl fun R _ => ?_
      by_cases h : present D L R
      · simp only [if_pos h, wt]
        congr 1
        · rw [show (∏ i ∈ R, f i) = ∏ _i ∈ R, p by
                exact prod_congr rfl (fun i hi => if_neg (Finset.disjoint_left.mp h.2 hi))]
          simp
        · rw [show (∏ i ∈ Rᶜ, g i) = ∏ _i ∈ Rᶜ, (1 - p) by
                exact prod_congr rfl (fun i hi => if_neg (fun hD => mem_compl.mp hi (h.1 hD)))]
          simp
      · simp only [if_neg h]
        unfold present at h
        by_cases hD : D ⊆ R
        · have h' : ¬Disjoint R L := fun h0 => h ⟨hD,h0⟩
          obtain ⟨i, hiR, hiL⟩ := Finset.not_disjoint_iff.mp h'
          rw [Finset.prod_eq_zero hiR (show f i = 0 by simp [f,hiL]), zero_mul]
        · obtain ⟨i, hiD, hiR⟩ := Finset.not_subset.mp hD
          rw [Finset.prod_eq_zero (Finset.mem_compl.mpr hiR) (show g i = 0 by simp [g,hiD]), mul_zero]
    _ = ∏ i, (f i + g i) := (Fintype.prod_add f g).symm
    _ = (∏ i, if i ∈ D then p else 1) * ∏ i, if i ∈ L then 1-p else 1 := by
      rw [← Finset.prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ D
      · have hn := Finset.disjoint_left.mp hDL hi
        simp [f,g,hi,hn]
      · by_cases hj : i ∈ L <;> simp [f,g,hi,hj]
    _ = _ := by rw [Fintype.prod_ite_mem, Fintype.prod_ite_mem]; simp

@[simp] theorem sum_wt (p : ℝ) : (∑ R : Finset I, wt p R) = 1 := by
  simpa [present] using cylinder p (∅ : Finset I) ∅ (by simp)

lemma card_real_eq_sum (R : Finset I) : (R.card : ℝ) = ∑ i, (if i ∈ R then 1 else 0 : ℝ) := by
  simp

theorem expect_card (p : ℝ) : (∑ R : Finset I, wt p R * (R.card : ℝ)) = Fintype.card I * p := by
  simp_rw [card_real_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (i : I) : (∑ R : Finset I, wt p R * (if i ∈ R then 1 else 0 : ℝ)) = p := by
    simpa [present, mul_ite] using cylinder p {i} (∅ : Finset I) (by simp)
  simp_rw [h]
  simp

theorem expect_card_sq_le (p : ℝ) (_h : 0 ≤ p) :
    (∑ R : Finset I, wt p R * (R.card : ℝ)^2) ≤ (Fintype.card I * p)^2 + Fintype.card I * p := by
  classical
  have h1 (i j : I) : (∑ R : Finset I, wt p R *
      ((if i ∈ R then 1 else 0 : ℝ) * (if j ∈ R then 1 else 0 : ℝ))) = p ^ ({i,j} : Finset I).card := by
    convert cylinder p ({i,j} : Finset I) ∅ (by simp) using 1
    · refine sum_congr rfl fun R _ => ?_
      by_cases hi : i ∈ R <;> by_cases hj : j ∈ R <;> simp [present,Finset.insert_subset_iff,hi,hj]
    · simp
  have h2 : (∑ R : Finset I, wt p R * (R.card : ℝ)^2) = ∑ i : I, ∑ j : I, p ^ ({i,j} : Finset I).card := by
    calc _ = ∑ R : Finset I, ∑ i : I, ∑ j : I, wt p R * ((if i ∈ R then 1 else 0 : ℝ) * (if j ∈ R then 1 else 0 : ℝ)) := by
                  refine sum_congr rfl fun R _ => ?_
                  simp_rw [←mul_sum]
                  rw [←Finset.sum_mul, ←card_real_eq_sum, pow_two]
         _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := (univ : Finset (Finset I))), h1]
  rw [h2]
  calc ∑ i : I, ∑ j : I, p ^ ({i,j} : Finset I).card
    _ ≤ ∑ i : I, ∑ j : I, (p^2 + if i=j then p else 0) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      by_cases hij : i=j
      · subst j; simp [sq_nonneg]
      · simp [Finset.card_pair hij,hij]
    _ = _ := by simp [sum_add_distrib]; ring

/- If a cell appears exactly when all its defining objects and none of its conflicting
objects were drawn, its expected contribution has this form. -/
noncomputable def prob (p : ℝ) (D L : Finset I) : ℝ := p ^ D.card * (1-p) ^ L.card

variable {T : Type*} [Fintype T]

theorem count_expect (p : ℝ) (D L : T → Finset I) (hDL : ∀ t, Disjoint (D t) (L t))
    (v : T → ℝ) :
    (∑ R : Finset I, wt p R * ∑ t : T, if present (D t) (L t) R then v t else 0) =
      ∑ t, prob p (D t) (L t) * v t := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [prob, ←cylinder p (D t) (L t) (hDL t), Finset.sum_mul]
  refine sum_congr rfl fun R _ => ?_
  split_ifs <;> simp

theorem count_expect_upper {p C : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hC : 0 ≤ C)
    (D L : T → Finset I) (hDL : ∀ t, Disjoint (D t) (L t))
    (hN : ∀ R : Finset I, (∑ t : T, if present (D t) (L t) R then 1 else 0 : ℝ) ≤ C * (1+(R.card:ℝ))^2) :
    (∑ t : T, prob p (D t) (L t)) ≤ C * (1 + 3*(Fintype.card I*p) + (Fintype.card I*p)^2) := by
  have h0 := count_expect p D L hDL (fun _ => 1)
  simp only [mul_one] at h0
  rw [←h0]
  calc _ ≤ ∑ R : Finset I, wt p R * (C * (1+(R.card:ℝ))^2) := by
                  exact sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hN R) (wt_nonneg hp hp' R)
       _ = C * ((∑ R : Finset I, wt p R) + 2*(∑ R : Finset I, wt p R * R.card) +
                   (∑ R : Finset I, wt p R * (R.card:ℝ)^2)) := by
                  simp_rw [mul_sum, ←sum_add_distrib, mul_sum]
                  exact sum_congr rfl fun R _ => by ring
       _ ≤ _ := by rw [sum_wt, expect_card]; apply mul_le_mul_of_nonneg_left _ hC; linarith [expect_card_sq_le (I:=I) p hp]

lemma avoidance_expect {X : Type*} [Fintype X] (p : ℝ) (H : X → Finset I) :
    (∑ R : Finset I, wt p R * ∑ x : X, if Disjoint R (H x) then 1 else 0) =
    ∑ x : X, (1-p)^(H x).card := by
  simpa [present,prob] using count_expect p (fun _ : X => ∅) H (by simp) (fun _ => 1)

omit [Fintype I] [DecidableEq I] in
lemma prob_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (D L : Finset I) : 0 ≤ prob p D L := by
  have : 0 ≤ 1-p := by linarith
  unfold prob; positivity

omit [Fintype I] [DecidableEq I] in
theorem prob_decay {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (D L : Finset I) :
    prob p D L ≤ 2^D.card * Real.exp (-(p*L.card/2)) * prob (p/2) D L := by
  have h1 : 0 ≤ 1-p := by linarith
  have h2 : 0 ≤ 1-p/2 := by linarith
  have hbase : 1-p ≤ Real.exp (-(p/2)) * (1-p/2) := by
    calc _ ≤ (1-p/2) * (1-p/2) := by nlinarith [sq_nonneg p]
         _ ≤ _ := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg _) h2
  have hpow := pow_le_pow_left₀ h1 hbase L.card
  rw [mul_pow, ←Real.exp_nat_mul] at hpow
  have hexp : ((L.card:ℝ) * -(p/2)) = -(p*L.card/2) := by ring
  rw [hexp] at hpow
  calc prob p D L ≤ p^D.card * (Real.exp (-(p*L.card/2)) * (1-p/2)^L.card) := by
            exact mul_le_mul_of_nonneg_left hpow (pow_nonneg hp.le _)
       _ = 2^D.card * Real.exp (-(p*L.card/2)) * prob (p/2) D L := by
            unfold prob
            rw [show p^D.card = (2 * (p/2))^D.card by congr 1; ring, mul_pow]
            ring

lemma tail_cutoff (η : ℝ) (hη : 0 < η) : ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, A ≤ x →
    x^2 * Real.exp (-(x/2)) ≤ η := by
  have h0 : Filter.Tendsto (fun x : ℝ => x^2 * Real.exp (-(x/2))) Filter.atTop (nhds 0) := by
    have hdiv : Filter.Tendsto (fun x : ℝ => x/2) Filter.atTop Filter.atTop := by
      simpa [div_eq_mul_inv] using Filter.tendsto_id.atTop_mul_const (show 0 < (2:ℝ)⁻¹ by norm_num)
    have hm := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hdiv
    convert hm.const_mul 4 using 1
    · ext x; simp only [Function.comp_apply]; ring
    · simp
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.1 (h0.eventually_le_const hη)
  exact ⟨max B 0, le_max_right .., fun x hx => hB _ (le_trans (le_max_left ..) hx)⟩

noncomputable def cutoff (η : ℝ) : ℝ := if h : 0 < η then (tail_cutoff η h).choose else 0
lemma cutoff_spec {η x : ℝ} (hη : 0 < η) (h : cutoff η ≤ x) :
    x^2 * Real.exp (-(x/2)) ≤ η := by
  simpa [cutoff,dif_pos hη] using
    (tail_cutoff η hη).choose_spec.2 x (by simpa [cutoff,dif_pos hη] using h)

/-- Bounded-conflict extraction with constants independent of the universe size. The `D`
sets define cells, `L` lists the conflicting objects, and a point with incidence set `H x`
is accounted for unless the sample meets `H x`. We assume only an arrangement complexity
bound, the cover property, and the elementary local quadratic mass bound `hLocal`. -/
theorem bounded_cell {X : Type*} [Fintype X] {δ C p : ℝ} {d h : ℕ}
    (hδ : 0 < δ) (hC : 0 < C) (hp : 0 < p) (hp' : p ≤ 1)
    (hnp : 1 ≤ Fintype.card I * p) (hph : h * p ≤ 1/2)
    (D L : T → Finset I) (hDL : ∀ t, Disjoint (D t) (L t))
    (hD : ∀ t, (D t).card ≤ d) (H : X → Finset I) (hH : ∀ x, (H x).card ≤ h)
    (μ : T → ℝ) (hLocal : ∀ t, μ t ≤ (↑(L t).card : ℝ)^2)
    (hDense : δ * (↑(Fintype.card I) : ℝ)^2 ≤ Fintype.card X)
    (hN : ∀ R : Finset I, (∑ t : T, if present (D t) (L t) R then 1 else 0 : ℝ) ≤ C * (1+(R.card:ℝ))^2)
    (hCover : ∀ R : Finset I, (∑ x : X, if Disjoint R (H x) then 1 else 0 : ℝ) ≤
      ∑ t : T, if present (D t) (L t) R then μ t else 0) :
    ∃ t : T, p * (L t).card ≤ cutoff (δ / (40*C*(2^d))) ∧ δ / (40*C) < p^2 * μ t := by
  classical
  let n : ℝ := Fintype.card I
  let m : ℝ := Fintype.card X
  let q := p/2
  let B := δ / (40*C)
  let η := δ / (40*C*(2^d))
  have hn : 0 ≤ n := by dsimp [n]; positivity
  change δ * n^2 ≤ m at hDense
  change 1 ≤ n*p at hnp
  have hnp0 : 0 < n*p := by linarith
  have hq : 0 < q := half_pos hp
  have hqp : q ≤ p := by dsimp [q]; linarith
  have hq' : q ≤ 1 := hqp.trans hp'
  have hB : 0 < B := by dsimp [B]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hηB : (2:ℝ)^d * η = B := by dsimp [η,B]; field_simp
  have hBC : B * (40*C) = δ := by dsimp [B]; field_simp
  have hcard (p' : ℝ) (h0 : 0 ≤ p') (h1 : p' ≤ p) :
      (∑ t : T, prob p' (D t) (L t)) ≤ 5*C*(n*p)^2 := by
    have hh := count_expect_upper h0 (h1.trans hp') hC.le D L hDL hN
    change _ ≤ C * (1 + 3*(n*p') + (n*p')^2) at hh
    have hm : n*p' ≤ n*p := mul_le_mul_of_nonneg_left h1 hn
    have hu := mul_nonneg (sub_nonneg.mpr hnp) (show 0 ≤ n*p by positivity)
    have hpow := pow_le_pow_left₀ (mul_nonneg hn h0) hm 2
    exact hh.trans (by nlinarith [mul_nonneg hC.le (show 0 ≤ 5*(n*p)^2 - (1+3*(n*p')+(n*p')^2) by nlinarith)])
  have hMass : m/2 ≤ ∑ t, prob p (D t) (L t) * μ t := by
    calc _ = ∑ _ : X, (1/2:ℝ) := by dsimp [m]; simp; ring
         _ ≤ ∑ x : X, (1-p)^(H x).card := by
               refine sum_le_sum fun x _ => ?_
               have h0 := one_add_mul_le_pow (a := -p) (show -2 ≤ -p by linarith) (H x).card
               have h1 : ((H x).card:ℝ)*p ≤ h*p := by gcongr; exact_mod_cast hH x
               rw [sub_eq_add_neg]; linarith
         _ = _ := (avoidance_expect p H).symm
         _ ≤ _ := by
               rw [← count_expect p D L hDL]
               exact sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hCover R) (wt_nonneg hp.le hp' R)
  by_contra! hf
  have hsingle (t : T) : p^2 * (prob p (D t) (L t) * μ t) ≤
      B * (prob p (D t) (L t) + prob q (D t) (L t)) := by
    have hprob₁ := prob_nonneg hp.le hp' (D t) (L t)
    have hprob₂ := prob_nonneg hq.le hq' (D t) (L t)
    by_cases hgood : p * (L t).card ≤ cutoff η
    · have hs : p^2 * μ t ≤ B := hf t hgood
      nlinarith [mul_le_mul_of_nonneg_right hs hprob₁, mul_nonneg hB.le hprob₂]
    · let x := p * (L t).card
      have hx : cutoff η ≤ x := le_of_lt <| lt_of_not_ge hgood
      have hexp := cutoff_spec hη hx
      have hpow : (2 : ℝ) ^ (D t).card ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (hD t)
      have hdec : prob p (D t) (L t) ≤ 2^d * Real.exp (-(x/2)) * prob q (D t) (L t) :=
        (prob_decay hp hp' _ _).trans (by gcongr)
      calc _ ≤ x^2 * prob p (D t) (L t) := by
                dsimp [x]; nlinarith [mul_le_mul_of_nonneg_right (hLocal t) (mul_nonneg (sq_nonneg p) hprob₁)]
           _ ≤ x^2 * (2^d * Real.exp (-(x/2)) * prob q (D t) (L t)) :=
                mul_le_mul_of_nonneg_left hdec (sq_nonneg _)
           _ = (2^d * (x^2 * Real.exp (-(x/2)))) * prob q (D t) (L t) := by ring
           _ ≤ (2^d * η) * prob q (D t) (L t) := by gcongr
           _ ≤ _ := by rw [hηB]; nlinarith [mul_nonneg hB.le hprob₁]
  have hub := sum_le_sum (s:=univ) (fun t _ => hsingle t)
  simp only [←mul_sum, sum_add_distrib] at hub
  have hmain := calc p^2 * (m/2) ≤ p^2 * ∑ t, prob p (D t) (L t) * μ t :=
                       mul_le_mul_of_nonneg_left hMass (sq_nonneg p)
                     _ ≤ _ := hub
                     _ ≤ B * (5*C*(n*p)^2 + 5*C*(n*p)^2) :=
                        mul_le_mul_of_nonneg_left (add_le_add (hcard p hp.le le_rfl) (hcard q hq.le hqp)) hB.le
  nlinarith [mul_nonneg (sub_nonneg.mpr hDense) (sq_nonneg p),
    congrArg (fun a => a*(n*p)^2) hBC, mul_pos hδ (sq_pos_of_pos hnp0)]

end Erdos104.Cutting
