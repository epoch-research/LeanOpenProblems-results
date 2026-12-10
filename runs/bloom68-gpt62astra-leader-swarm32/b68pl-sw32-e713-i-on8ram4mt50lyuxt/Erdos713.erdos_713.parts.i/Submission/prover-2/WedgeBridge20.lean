import FormalConjecturesUtil

/-!
# Reciprocal wedge counts and the two local fat-partner moments

A wedge has a centre `y` and two ordered neighbours `x,z` (possibly equal).
`N` is the finite family of neighbour sets.  The first group of identities
works even in non-symmetric incidence structures; the local moment identities
are stated under symmetry.  All the bounds are finite and include the diagonal.
-/
namespace Erdos713.WedgeBridge

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The common centres of an endpoint pair. -/
noncomputable def cn (N : V → Finset V) (x z : V) : Finset V :=
  univ.filter fun y => x ∈ N y ∧ z ∈ N y

/-- Wedges are summed with multiplicity, ordered and including backtracks. -/
noncomputable def wsum {R : Type*} [AddCommMonoid R] (N : V → Finset V)
    (f : V → V → V → R) : R :=
  ∑ y, ∑ x ∈ N y, ∑ z ∈ N y, f y x z

/-- Sum a weight over ordered wedges by their endpoints instead. -/
theorem wsum_eq_endpoints {R : Type*} [AddCommMonoid R] (N : V → Finset V)
    (f : V → V → V → R) :
    wsum N f = ∑ x, ∑ z, ∑ y ∈ cn N x z, f y x z := by
  classical
  let g := fun y x z => if x ∈ N y ∧ z ∈ N y then f y x z else 0
  calc wsum N f = ∑ y, ∑ x, ∑ z, g y x z := by
        unfold wsum
        apply sum_congr rfl; intro y _
        have h₁ : ∑ x ∈ N y, ∑ z, g y x z = ∑ x, ∑ z, g y x z :=
          sum_subset (subset_univ _) (fun x _ hx => by simp [g, hx])
        rw [← h₁]
        apply sum_congr rfl; intro x hx
        have h₂ : ∑ z ∈ N y, g y x z = ∑ z, g y x z :=
          sum_subset (subset_univ _) (fun z _ hz => by simp [g, hz])
        rw [← h₂]
        apply sum_congr rfl; intro z hz; simp [g, hx, hz]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl; intro x _
        rw [sum_comm]
        apply sum_congr rfl; intro z _
        simp [g, cn, sum_filter]

/-- A constant weight over all centres of a pair, divided by the codegree,
puts total mass at most one on each ordered pair of endpoints. -/
theorem wsum_inv_codeg_le (N : V → Finset V) :
    wsum N (fun _ x z => ((cn N x z).card : ℝ)⁻¹) ≤ (Fintype.card V : ℝ)^2 := by
  classical
  rw [wsum_eq_endpoints]
  calc ∑ x, ∑ z, ∑ _ ∈ cn N x z, ((cn N x z).card : ℝ)⁻¹ ≤ ∑ _x : V, ∑ _z : V, (1:ℝ) := by
         gcongr with x _ z _
         simp only [sum_const, nsmul_eq_mul]
         by_cases h : (cn N x z).card = 0 <;> simp [h]
       _ = _ := by simp [sq]

private theorem wsum_add (N : V → Finset V) (f g : V → V → V → ℝ) :
    wsum N (fun y x z => f y x z + g y x z) = wsum N f + wsum N g := by
  simp only [wsum, sum_add_distrib]

private theorem wsum_mono (N : V → Finset V) (f g : V → V → V → ℝ)
    (h : ∀ y x z, x ∈ N y → z ∈ N y → f y x z ≤ g y x z) : wsum N f ≤ wsum N g := by
  classical
  unfold wsum
  gcongr with y _ x hx z hz
  exact h y x z hx hz

/-- The cap budget is the sum of the reciprocal upper bound on pairs,
counted once per wedge. Its displayed formula is the orientation-weighted
edge sum used in the book stability argument. -/
noncomputable def capBudget (N : V → Finset V) (cap : V → V → ℕ) : ℝ :=
  ∑ y, ∑ x ∈ N y, ((N y).card : ℝ) / (cap y x : ℝ)

private theorem wsum_cap (N : V → Finset V) (cap : V → V → ℕ) :
    wsum N (fun y x _ => (cap y x : ℝ)⁻¹) = capBudget N cap := by
  simp [wsum, capBudget, div_eq_mul_inv, nsmul_eq_mul]

/-- Number of ordered wedges in a predicate (`ℝ`-valued for use in bounds). -/
noncomputable def wcount (N : V → Finset V) (p : V → V → V → Prop) : ℝ :=
  wsum N fun y x z => if p y x z then 1 else 0

/-- Pointwise cap and a nonnegative credit on wedges outside the exceptional
set. No symmetry, size restrictions on `N`, or lower degree are needed. -/
theorem capBudget_add_credit_le (N : V → Finset V) (cap : V → V → ℕ)
    (bad : V → V → V → Prop) (credit : V → V → V → ℝ)
    (hgood : ∀ y x z, x ∈ N y → z ∈ N y → ¬ bad y x z →
      (cap y x : ℝ)⁻¹ + credit y x z ≤ ((cn N x z).card : ℝ)⁻¹)
    (hbad : ∀ y x z, x ∈ N y → z ∈ N y → bad y x z → credit y x z ≤ 0) :
    capBudget N cap + wsum N credit ≤ (Fintype.card V : ℝ)^2 + wcount N bad := by
  classical
  rw [← wsum_cap, ← wsum_add]
  apply le_trans _ (add_le_add_left (wsum_inv_codeg_le N) (wcount N bad))
  unfold wcount
  rw [← wsum_add]
  apply wsum_mono
  intro y x z hx hz
  by_cases hb : bad y x z
  · simp only [if_pos hb]
    have h₁ : (cap y x : ℝ)⁻¹ ≤ 1 := by
      by_cases h : cap y x = 0
      · simp [h]
      · apply inv_le_one_of_one_le₀; exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have h₂ : (0:ℝ) ≤ ((cn N x z).card : ℝ)⁻¹ := by positivity
    linarith [hbad y x z hx hz hb]
  · simpa only [if_neg hb, add_zero] using hgood y x z hx hz hb

/-- If the codegree is at most the proposed cap except on `E` wedges,
the cap budget is at most `n^2 + E`. -/
theorem capBudget_le (N : V → Finset V) (cap : V → V → ℕ)
    (bad : V → V → V → Prop)
    (hgood : ∀ y x z, x ∈ N y → z ∈ N y → ¬ bad y x z →
      (cn N x z).card ≤ cap y x) :
    capBudget N cap ≤ (Fintype.card V : ℝ)^2 + wcount N bad := by
  classical
  simpa [wsum] using capBudget_add_credit_le N cap bad (fun _ _ _ => 0) (by
    intro y x z hx hz hb
    have hc : 0 < (cn N x z).card := Finset.card_pos.mpr ⟨y, by simp [cn, hx, hz]⟩
    have h := hgood y x z hx hz hb
    simpa only [add_zero] using inv_anti₀ (by exact_mod_cast hc : (0:ℝ) < ((cn N x z).card : ℝ)) (by exact_mod_cast h : ((cn N x z).card : ℝ) ≤ (cap y x : ℝ)))
    (fun _ _ _ _ _ _ => le_rfl)

/-- A fraction `η` shortfall from a valid cap earns at least `η/L`
extra reciprocal mass, provided `L` is an upper bound on the caps.
Thus the budget plus a sharp count of low-codegree wedges is at most
`n^2 + #bad`. Here `L`, `η`, and all weights are real. -/
theorem capBudget_add_low_le (N : V → Finset V) (cap : V → V → ℕ)
    (bad : V → V → V → Prop)
    (hgood : ∀ y x z, x ∈ N y → z ∈ N y → ¬ bad y x z →
      (cn N x z).card ≤ cap y x)
    {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η)
    (hmax : ∀ y x, x ∈ N y → (cap y x : ℝ) ≤ L) :
    capBudget N cap + η / L * wcount N (fun y x z => ¬bad y x z ∧
        ((cn N x z).card : ℝ) ≤ (1 - η) * cap y x) ≤
      (Fintype.card V : ℝ)^2 + wcount N bad := by
  classical
  let low := fun y x z => ¬bad y x z ∧ ((cn N x z).card : ℝ) ≤ (1 - η) * cap y x
  let credit := fun y x z => if low y x z then η / L else 0
  have hw : wsum N credit = η / L * wcount N low := by
    simp only [credit, wcount, wsum, mul_sum, mul_ite, mul_one, mul_zero]
  change capBudget N cap + η / L * wcount N low ≤ _
  rw [← hw]
  apply capBudget_add_credit_le
  · intro y x z hx hz hb
    have hc : 0 < (cn N x z).card := Finset.card_pos.mpr ⟨y, by simp [cn, hx, hz]⟩
    have hC : (0:ℝ) < ((cn N x z).card : ℝ) := by exact_mod_cast hc
    have he : ((cn N x z).card : ℝ) ≤ (cap y x : ℝ) := by exact_mod_cast hgood y x z hx hz hb
    have hD := hC.trans_le he
    by_cases h : low y x z
    · simp only [credit, if_pos h]
      rw [inv_eq_one_div (↑(cn N x z).card : ℝ)]
      apply (le_div_iff₀ hC).mpr
      calc ((↑(cap y x) : ℝ)⁻¹ + η / L) * ↑(cn N x z).card =
            (↑(cn N x z).card : ℝ) / ↑(cap y x) + η * ((↑(cn N x z).card : ℝ) / L) := by ring
        _ ≤ (1 - η) + η * 1 := add_le_add ((div_le_iff₀ hD).mpr h.2)
            (mul_le_mul_of_nonneg_left ((div_le_one hL).mpr (he.trans (hmax y x hx))) hη)
        _ = 1 := by ring
    · simp only [credit, if_neg h, add_zero]; exact inv_anti₀ hC he
  · intro y x z _ _ hb
    simp [credit, low, hb]

/-- Size of the intersection of two neighbourhoods (`cn.card` on symmetric
incidence systems). -/
noncomputable def cdeg (N : V → Finset V) (v j : V) : ℕ := #(N v ∩ N j)

/-- A symmetric neighbour system gives the same codegree by transposition. -/
theorem cn_eq_inter (N : V → Finset V) (hsym : ∀ x z, x ∈ N z ↔ z ∈ N x)
    (v j : V) : cn N v j = N v ∩ N j := by
  ext x
  simp only [cn, mem_filter, mem_univ, true_and, mem_inter, hsym v x, hsym j x]

/-- Number of candidates `j` in the partner set `P` which see `x`. -/
noncomputable def wing (N : V → Finset V) (P : Finset V) (x : V) : ℕ :=
  #(P.filter fun j => x ∈ N j)

/-- Number of candidates `j` in `P` which see both `x` and `z`. -/
noncomputable def wing2 (N : V → Finset V) (P : Finset V) (x z : V) : ℕ :=
  #(P.filter fun j => x ∈ N j ∧ z ∈ N j)

omit [Fintype V] in
private theorem over_eq (N : V → Finset V) (v j : V) :
    cdeg N v j = ∑ x ∈ N v, if x ∈ N j then 1 else 0 := by
  classical
  rw [cdeg, ← card_filter]; rw [filter_mem_eq_inter]

omit [Fintype V] in
/-- Count incidences of one wing with a potential twin. -/
theorem sum_partner_over (N : V → Finset V) (v : V) (P : Finset V) :
    ∑ j ∈ P, cdeg N v j = ∑ x ∈ N v, wing N P x := by
  classical
  simp_rw [over_eq]
  rw [sum_comm]
  simp only [wing, card_filter]

omit [Fintype V] in
/-- Count ordered wing pairs with a common potential twin. -/
theorem sum_partner_over_sq (N : V → Finset V) (v : V) (P : Finset V) :
    ∑ j ∈ P, (cdeg N v j)^2 = ∑ x ∈ N v, ∑ z ∈ N v, wing2 N P x z := by
  classical
  simp_rw [sq, over_eq, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro x _; rw [sum_comm]
  apply sum_congr rfl; intro z _
  rw [wing2, card_filter]
  apply sum_congr rfl; intro j _
  by_cases hx : x ∈ N j <;> by_cases hz : z ∈ N j <;> simp [hx, hz]

/-- For a good wedge, all alternative common centres are heavy partners of `v`.
At most the one original centre `v` is lost. -/
theorem codeg_le_wing2_add_one (N : V → Finset V) (P : Finset V) (v x z : V)
    (hall : ∀ j ∈ cn N x z, j = v ∨ j ∈ P) :
    (cn N x z).card ≤ wing2 N P x z + 1 := by
  classical
  let T := P.filter fun j => x ∈ N j ∧ z ∈ N j
  have hh : cn N x z ⊆ insert v T := by
    intro j hj
    rcases hall j hj with h|h
    · simp [h]
    · exact mem_insert_of_mem (mem_filter.2 ⟨h, (mem_filter.1 hj).2⟩)
  exact (card_le_card hh).trans (card_insert_le v T)

omit [Fintype V] in
/-- Local first moment. Only the number of exceptional star neighbours is
needed; exceptional wings have a possibly larger global cap `T`. -/
theorem first_moment_upper (N : V → Finset V) (v : V) (P : Finset V)
    (bad : V → Prop) {A T : ℝ} (hA : 0 ≤ A)
    (hreg : ∀ x ∈ N v, ¬ bad x → (wing N P x : ℝ) ≤ A)
    (hbad : ∀ x ∈ N v, bad x → (wing N P x : ℝ) ≤ T) :
    ∑ j ∈ P, (cdeg N v j : ℝ) ≤ A * (N v).card + T * ((N v).filter bad).card := by
  classical
  rw [← Nat.cast_sum, sum_partner_over, Nat.cast_sum]
  calc ∑ x ∈ N v, (wing N P x : ℝ) ≤ ∑ x ∈ N v, (A + T * (if bad x then 1 else 0)) := by
          apply sum_le_sum; intro x hx
          by_cases h:bad x
          · simp [h]; linarith [hbad x hx h]
          · simpa [h] using hreg x hx h
      _ = _ := by
          simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
          rw [mul_comm ((N v).card : ℝ), card_filter]
          push_cast
          rfl

omit [Fintype V] in
/-- Local second moment. Each regular pair of neighbours witnesses at least
`B` alternative centres among the chosen heavy partners. -/
theorem second_moment_lower (N : V → Finset V) (v : V) (P : Finset V)
    (bad : V → V → Prop) {B : ℝ} (hreg : ∀ x ∈ N v, ∀ z ∈ N v, ¬ bad x z →
      B ≤ (wing2 N P x z : ℝ)) :
    B * ((N v).card : ℝ)^2 - B * (((N v ×ˢ N v).filter fun e => bad e.1 e.2).card : ℝ)
      ≤ ∑ j ∈ P, (cdeg N v j : ℝ)^2 := by
  classical
  simp_rw [← Nat.cast_pow, ← Nat.cast_sum, sum_partner_over_sq, Nat.cast_sum]
  have hh : ∑ x ∈ N v, ∑ z ∈ N v, (B - B * (if bad x z then 1 else 0))
      ≤ ∑ x ∈ N v, ∑ z ∈ N v, (wing2 N P x z : ℝ) := by
    gcongr with x hx z hz
    by_cases h:bad x z
    · simp [h]
    · simpa [h] using hreg x hx z hz h
  apply le_trans _ hh
  apply le_of_eq
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ←mul_sum]
  rw [card_filter, sum_product]
  push_cast
  ring

omit [Fintype V] in
/-- Nearly polarised weights: if the `ℓ¹` and squared `ℓ²` masses are near
the same number, almost all of that mass is on weights near one. A designated
bad set may be removed at a cost measured in `ℓ¹` (`bad`, not the bad wedges). -/
theorem tall_count (P : Finset V) (u : V → ℝ) (bad : V → Prop) {η : ℝ}
    (hη : 0 ≤ η) (hn : ∀ j ∈ P, 0 ≤ u j) (hu : ∀ j ∈ P, u j ≤ 1) :
    let tall := P.filter fun j => ¬bad j ∧ 1 - η ≤ u j
    ((1 + η) * (∑ j ∈ P, (u j)^2) ≤ (∑ j ∈ P, u j) +
      η * (∑ j ∈ P.filter bad, u j) + η * tall.card) ∧
    (1 - η) * tall.card ≤ ∑ j ∈ P, u j := by
  classical
  let good := fun j => ¬bad j ∧ 1 - η ≤ u j
  have hp (j : V) (hj : j ∈ P) : (1+η)*(u j)^2 ≤ u j +
      η * (if bad j then u j else 0) + η * (if good j then 1 else 0) := by
    have h₀ := hn j hj
    have h₁ := hu j hj
    have h₂ : (u j)^2 ≤ u j := by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
    by_cases hb : bad j
    · simp [good, hb]
      nlinarith [mul_le_mul_of_nonneg_left h₂ hη]
    · by_cases hh : 1 - η ≤ u j
      · simp only [if_pos (show good j from ⟨hb,hh⟩), if_neg hb, mul_one, mul_zero, add_zero]
        nlinarith [mul_le_mul_of_nonneg_left (h₂.trans h₁) hη]
      · simp only [if_neg (show ¬good j from fun h => hh h.2), if_neg hb, mul_zero, add_zero]
        have h₃ := mul_le_mul_of_nonneg_right (le_of_not_ge hh) h₀
        nlinarith [mul_le_mul_of_nonneg_left h₂ hη]
  have hq (j : V) (hj : j ∈ P) : (1 - η) * (if good j then 1 else 0) ≤ u j := by
    by_cases hg : good j
    · simpa only [if_pos hg, mul_one] using hg.2
    · simpa only [if_neg hg, mul_zero] using hn j hj
  change _ ≤ _ + _ + η * ((P.filter good).card : ℝ) ∧
    (1-η) * ((P.filter good).card : ℝ) ≤ _
  constructor
  · simpa only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      sum_filter, mul_sum, sum_add_distrib] using sum_le_sum hp
  · simpa only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      mul_sum] using sum_le_sum hq

omit [Fintype V] in
/-- A centre's quantitative near-twin count from its first and second
codegree moments.  `bad` allows vertices of atypical degree (or any other
condition) to be removed.  The cardinality bounds are division-free. -/
theorem twins_of_moments (N : V → Finset V) (v : V) (P : Finset V)
    (bad : V → Prop) (d b η ε₁ ε₂ ε₃ : ℝ) (hd : d = ((N v).card : ℝ))
    (hdp : 0 < d) (hη : 0 ≤ η)
    (h₁ : ∑ j ∈ P, (cdeg N v j : ℝ) ≤ (1+ε₁) * b * d)
    (h₂ : (1-ε₂) * b * d^2 ≤ ∑ j ∈ P, (cdeg N v j : ℝ)^2)
    (h₃ : ∑ j ∈ P.filter bad, (cdeg N v j : ℝ) ≤ ε₃ * b * d) :
    let T := P.filter fun j => ¬bad j ∧ (1-η)*d ≤ (cdeg N v j : ℝ)
    (b * (η - ε₁ - (1+η)*ε₂ - η*ε₃) ≤ η*T.card) ∧
    (1-η)*T.card ≤ (1+ε₁)*b := by
  classical
  let u := fun j => (cdeg N v j : ℝ) / d
  have hu j : u j ≤ 1 := by
    apply (div_le_one hdp).2
    rw [hd]; exact_mod_cast (card_le_card (inter_subset_left : N v ∩ N j ⊆ N v))
  have hn j : 0 ≤ u j := div_nonneg (Nat.cast_nonneg _) hdp.le
  have h₁' : (∑ j ∈ P, u j) ≤ (1+ε₁)*b := by
    simpa only [u, ← sum_div, div_le_iff₀ hdp] using h₁
  have h₂' : (1-ε₂)*b ≤ (∑ j ∈ P, (u j)^2) := by
    simpa only [u, div_pow, ← sum_div, le_div_iff₀ (sq_pos_of_pos hdp)] using h₂
  have h₃' : (∑ j ∈ P.filter bad, u j) ≤ ε₃ * b := by
    simpa only [u, ← sum_div, div_le_iff₀ hdp] using h₃
  have h := tall_count P u bad hη (fun j _ => hn j) (fun j _ => hu j)
  simp only [u, le_div_iff₀ hdp] at h
  refine ⟨?_, h.2.trans h₁'⟩
  have h₄ := mul_le_mul_of_nonneg_left h₂' (show 0 ≤ 1+η by linarith)
  have h₅ := mul_le_mul_of_nonneg_left h₃' hη
  have h₆ := h.1
  dsimp [u] at h₁' h₂' h₃' h₄ h₅
  linarith only [h₄, h₅, h₁', h₆]

/-- A symmetric partner system charges exclusion of bad-degree partners by
their total degree mass, rather than by their number times a maximum degree. -/
theorem bad_partner_mass (N P : V → Finset V) (hsym : ∀ v j, j ∈ P v ↔ v ∈ P j)
    (S : Finset V) (K : ℝ)
    (hbound : ∀ j ∈ S, ∑ v ∈ P j, (cdeg N j v : ℝ) ≤ K*(N j).card) :
    ∑ v, ∑ j ∈ (P v ∩ S), (cdeg N v j : ℝ) ≤ K * ∑ j ∈ S, ((N j).card : ℝ) := by
  classical
  calc ∑ v, ∑ j ∈ (P v ∩ S), (cdeg N v j : ℝ) =
        ∑ v, ∑ j ∈ S, (if v ∈ P j then (cdeg N j v : ℝ) else 0) := by
          apply sum_congr rfl; intro v _
          rw [← sum_filter]
          congr 1
          · ext j; simp only [mem_inter, mem_filter]; rw [hsym v j, and_comm]
          · funext j; simp [cdeg, inter_comm]
      _ = ∑ j ∈ S, ∑ v ∈ P j, (cdeg N j v : ℝ) := by rw [sum_comm]; simp
      _ ≤ ∑ j ∈ S, K * (N j).card := sum_le_sum hbound
      _ = _ := (mul_sum ..).symm

end Erdos713.WedgeBridge
