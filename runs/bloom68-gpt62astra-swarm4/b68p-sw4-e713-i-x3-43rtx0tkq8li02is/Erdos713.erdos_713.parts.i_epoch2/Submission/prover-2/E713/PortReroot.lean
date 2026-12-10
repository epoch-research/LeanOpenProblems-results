import Submission.E713.PortStats

open SimpleGraph Finset
open scoped Classical BigOperators

noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The fraction of other common neighbors in each summand is at most one. -/
theorem rowWeighted_le_mass (r : Panels G) (a : V) : rowWeighted r a ≤ rowMass r a := by
  unfold rowWeighted rowMass
  apply sum_le_sum
  intro b _
  have hc : C G a b ≤ G.degree a :=
    (card_le_card inter_subset_left).trans_eq (G.card_neighborFinset_eq_degree a)
  by_cases hd : 0 < G.degree a - 1
  · apply (div_le_iff₀ (by exact_mod_cast hd : 0 < ((G.degree a - 1 : ℕ) : ℝ))).mpr
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le_sub_right hc 1) (by positivity)
  · simp [Nat.eq_zero_of_not_pos hd]

/-- Summing the row masses counts each ordered panel exactly once. -/
theorem sum_rowMass (r : Panels G) : ∑ a, rowMass r a = (r.mass : ℝ) := by
  simp only [rowMass, Panels.mass, Nat.cast_sum, sum_filter]
  calc _ = ∑ p : V × V, if p ∈ r.A then (C G p.1 p.2 : ℝ) else 0 :=
             (Fintype.sum_prod_type _).symm
       _ = _ := by rw [sum_ite_mem]; simp

theorem poorDarts_le (G : SimpleGraph V) : PoorDarts G ≤ Darts G := by
  have darts : (univ.filter (fun p : V × V => G.Adj p.1 p.2)).card = Darts G := by
    rw [Darts, G.sum_degrees_eq_twice_card_edges, G.two_mul_card_edgeFinset]
  rw [← darts, PoorDarts]
  exact card_le_card (fun p hp => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1⟩)

/-- Ordered pairs of *different* neighbors at a center. -/
private def wedges (G : SimpleGraph V) (a : V) := (G.neighborFinset a).offDiag

private def common (G : SimpleGraph V) (x y : V) := G.neighborFinset x ∩ G.neighborFinset y

private def g (r : Panels G) (p : V × V) : ℕ := if p ∈ r.good then C G p.1 p.2 else 1

private theorem wedges_card (G : SimpleGraph V) (a : V) :
    (wedges G a).card = G.degree a * (G.degree a - 1) := by
  simp [wedges, Nat.mul_sub_one]

private theorem common_offDiag_card (G : SimpleGraph V) (a b : V) :
    (common G a b).offDiag.card = C G a b * (C G a b - 1) := by
  simp [common, C, Nat.mul_sub_one]

/-- Wedge incidence, seen from the ordered primary instead of the center. -/
private theorem wedge_iff (G : SimpleGraph V) (a : V) (p : V × V) :
    p ∈ wedges G a ↔ a ∈ common G p.1 p.2 ∧ p.1 ≠ p.2 := by
  simp only [wedges, mem_offDiag, common, mem_inter, mem_neighborFinset]
  constructor
  · rintro ⟨hy, hz, hne⟩; exact ⟨⟨hy.symm, hz.symm⟩, hne⟩
  · rintro ⟨⟨hy, hz⟩, hne⟩; exact ⟨hy.symm, hz.symm, hne⟩

private theorem one_le_g (r : Panels G) {a : V} {p : V × V} (hp : p ∈ wedges G a) :
    1 ≤ g r p := by
  by_cases hg : p ∈ r.good
  · rw [g, if_pos hg]
    exact card_pos.mpr ⟨a, ((wedge_iff G a p).mp hp).1⟩
  · simp [g, hg]

/-- Each extra common neighbor `b` of a good primary yields a panel `(a,b)`;
for fixed `b` the distinct ordered primaries lie in `common(a,b).offDiag`. -/
private theorem extra_bound (r : Panels G) (a : V) :
    ∑ p ∈ wedges G a, (g r p - 1) ≤
      ∑ b ∈ univ.filter (fun b => (a,b) ∈ r.A), C G a b * (C G a b - 1) := by
  let B := univ.filter (fun b => (a,b) ∈ r.A)
  let P (b : V) := (common G a b).offDiag
  have lift (p : V × V) (hp : p ∈ wedges G a) :
      g r p - 1 ≤ ∑ b ∈ B, if p ∈ P b then 1 else 0 := by
    rw [← card_filter]
    by_cases hg : p ∈ r.good
    · obtain ⟨ha, hyz⟩ := (wedge_iff G a p).mp hp
      rw [g, if_pos hg]
      change (common G p.1 p.2).card - 1 ≤ _
      rw [← card_erase_of_mem ha]
      apply card_le_card
      intro b hb
      obtain ⟨hba, hb'⟩ := mem_erase.mp hb
      obtain ⟨hya, hza⟩ := mem_inter.mp ha
      obtain ⟨hyb, hzb⟩ := mem_inter.mp hb'
      simp only [mem_neighborFinset] at hya hza hyb hzb
      have hab := r.panel hg hyz hba.symm hya.symm hza.symm hyb.symm hzb.symm
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hab⟩, ?_⟩
      simp only [P, common, mem_offDiag, mem_inter, mem_neighborFinset]
      exact ⟨⟨hya.symm, hyb.symm⟩, ⟨hza.symm, hzb.symm⟩, hyz⟩
    · simp [g, hg]
  calc _ ≤ ∑ p ∈ wedges G a, ∑ b ∈ B, if p ∈ P b then 1 else 0 := sum_le_sum lift
       _ = ∑ b ∈ B, ∑ p ∈ wedges G a, if p ∈ P b then 1 else 0 := sum_comm
       _ ≤ _ := by
         apply sum_le_sum
         intro b _
         rw [← card_filter, ← common_offDiag_card]
         exact card_le_card (fun p hp => (mem_filter.mp hp).2)

/-- After summing over centers of each primary, a good primary costs at most one;
a bad primary costs its entire codegree, as in `badW`. -/
private theorem recip_total (r : Panels G) :
    ∑ a, ∑ p ∈ wedges G a, 1 / (g r p : ℝ) ≤ (Fintype.card V : ℝ)^2 + r.badW := by
  let T := (univ : Finset V).offDiag
  let cost (p : V × V) := (C G p.1 p.2 : ℝ) / g r p
  have flip : ∑ a, ∑ p ∈ wedges G a, 1 / (g r p : ℝ) = ∑ p ∈ T, cost p := by
    calc _ = ∑ p ∈ T, ∑ _a ∈ common G p.1 p.2, 1 / (g r p : ℝ) := by
               apply sum_comm'
               intro a p
               simp only [mem_univ, true_and, T, mem_offDiag, wedge_iff]
         _ = _ := by simp [cost, common, C, nsmul_eq_mul, div_eq_mul_inv]
  have good : ∑ p ∈ T.filter (fun p => p ∈ r.good), cost p ≤
      ((T.filter (fun p => p ∈ r.good)).card : ℝ) := by
    calc _ ≤ ∑ _p ∈ T.filter (fun p => p ∈ r.good), (1 : ℝ) := by
               apply sum_le_sum
               intro p hp
               simp only [cost, g, if_pos (mem_filter.mp hp).2]
               exact div_self_le_one _
         _ = _ := by simp
  have bad : ∑ p ∈ T.filter (fun p => p ∉ r.good), cost p = (r.badW : ℝ) := by
    have eqB : T.filter (fun p => p ∉ r.good) =
        univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ p ∉ r.good) := by ext; simp [T]
    rw [eqB, Panels.badW, Nat.cast_sum]
    exact sum_congr rfl fun p hp => by simp [cost, g, (mem_filter.mp hp).2.2]
  have cardBound : (T.filter (fun p => p ∈ r.good)).card ≤ (Fintype.card V)^2 := by
    simpa only [Fintype.card_prod, pow_two] using card_le_univ (T.filter (fun p => p ∈ r.good))
  rw [flip, ← sum_filter_add_sum_filter_not T (fun p => p ∈ r.good) cost, bad]
  exact add_le_add_left (good.trans (by exact_mod_cast cardBound)) _

/-- The uniform mean on the wedge row; an empty row (degree zero or one) has mean one. -/
private def mean (r : Panels G) (a : V) : ℝ :=
  if (wedges G a).Nonempty then (∑ p ∈ wedges G a, (g r p : ℝ)) / (wedges G a).card else 1

private theorem one_le_mean (r : Panels G) (a : V) : 1 ≤ mean r a := by
  unfold mean
  split
  · rename_i h
    apply (one_le_div₀ (Nat.cast_pos.mpr (card_pos.mpr h))).mpr
    simpa only [nsmul_eq_mul, mul_one] using
      (wedges G a).card_nsmul_le_sum (fun p => (g r p : ℝ)) 1
        (fun _ hp => by exact_mod_cast one_le_g r hp)
  · exact le_rfl

private theorem mean_spec (r : Panels G) (a : V) :
    ((wedges G a).card : ℝ) * mean r a = ∑ p ∈ wedges G a, (g r p : ℝ) := by
  by_cases h : (wedges G a).Nonempty
  · rw [mean, if_pos h, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (card_ne_zero.mpr h))]
  · simp [not_nonempty_iff_eq_empty.mp h]

private theorem mean_row (r : Panels G) (a : V) :
    G.degree a * (mean r a - 1) ≤ rowWeighted r a := by
  rw [rowWeighted, ← sum_div]
  by_cases hd : 0 < G.degree a - 1
  · have h : ∑ p ∈ wedges G a, ((g r p : ℝ) - 1) ≤
        ∑ b ∈ univ.filter (fun b => (a,b) ∈ r.A), (C G a b : ℝ) * ((C G a b - 1 : ℕ) : ℝ) := by
      calc _ = ((∑ p ∈ wedges G a, (g r p - 1) : ℕ) : ℝ) := by
                 rw [Nat.cast_sum]
                 exact sum_congr rfl fun p hp => by rw [Nat.cast_sub (one_le_g r hp), Nat.cast_one]
           _ ≤ _ := by exact_mod_cast extra_bound r a
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mean_spec r a,
      wedges_card, Nat.cast_mul] at h
    apply (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr
    linarith only [h]
  · have hd' := Nat.eq_zero_of_not_pos hd
    have he : wedges G a = ∅ := card_eq_zero.mp (by simp [wedges_card, hd'])
    simp [mean, he, hd']

/-- Cauchy in Engel form on this finite row: `N / mean = N² / ∑ g ≤ ∑ 1/g`. -/
private theorem mean_cauchy (r : Panels G) (a : V) :
    ((wedges G a).card : ℝ) / mean r a ≤ ∑ p ∈ wedges G a, 1 / (g r p : ℝ) := by
  by_cases h : (wedges G a).Nonempty
  · rw [mean, if_pos h, div_div_eq_mul_div, ← sq]
    have hg (p : V × V) (hp : p ∈ wedges G a) : 0 < (g r p : ℝ) :=
      Nat.cast_pos.mpr (one_le_g r hp)
    simpa using sq_sum_div_le_sum_sq_div (wedges G a) (fun _ => (1 : ℝ)) hg
  · simp [not_nonempty_iff_eq_empty.mp h]

private theorem mean_square (r : Panels G) (a : V) :
    (G.degree a : ℝ)^2 / mean r a ≤ (∑ p ∈ wedges G a, 1 / (g r p : ℝ)) + G.degree a := by
  have h : (wedges G a).card + G.degree a = (G.degree a)^2 := by
    rw [wedges_card]
    generalize G.degree a = d
    cases d <;> simp [pow_two, Nat.mul_succ]
  have h' : ((wedges G a).card : ℝ) + G.degree a = (G.degree a : ℝ)^2 := by exact_mod_cast h
  rw [← h', add_div]
  exact add_le_add (mean_cauchy r a) (div_le_self (Nat.cast_nonneg _) (one_le_mean r a))

/-- Reroot good square witnesses onto the panel rows, and bound their global reciprocal moment. -/
theorem hasRowFacts (r : Panels G) : Nonempty (RowFacts r) := by
  refine ⟨⟨mean r, one_le_mean r, mean_row r, ?_⟩⟩
  calc _ ≤ ∑ a, ((∑ p ∈ wedges G a, 1 / (g r p : ℝ)) + G.degree a) :=
             sum_le_sum fun a _ => mean_square r a
       _ = (∑ a, ∑ p ∈ wedges G a, 1 / (g r p : ℝ)) + (Darts G : ℝ) := by
             simp only [sum_add_distrib, Darts, Nat.cast_sum]
       _ ≤ _ := add_le_add_left (recip_total r) _

end E713.Port
