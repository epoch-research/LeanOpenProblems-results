import Submission.ClustersDefs

/-! Simultaneous downward rounding of finitely many nonnegative vertex weights. -/
namespace EG.ReserveAux

private def frac {α : Type*} (S : Finset α) (f : α → ℚ) : Finset α :=
  S.filter (fun x => 0 < f x ∧ f x < 1)

/-- Distance to the boundary in a nonzero direction. -/
private def reach (a z : ℚ) : ℚ := if 0 < z then (1-a)/z else a/(-z)

private lemma reach_spec {a z : ℚ} (ha : 0 < a ∧ a < 1) (hz : z ≠ 0) :
    0 < reach a z ∧
    (∀ t : ℚ, 0 ≤ t → t ≤ reach a z → 0 ≤ a + t*z ∧ a + t*z ≤ 1) ∧
    (a + reach a z * z = 0 ∨ a + reach a z * z = 1) := by
  by_cases h : 0 < z
  · rw [reach, if_pos h]
    refine ⟨div_pos (by linarith [ha.2]) h, ?_, Or.inr ?_⟩
    · intro t ht ht'
      have := (le_div_iff₀ h).mp ht'
      exact ⟨add_nonneg ha.1.le (mul_nonneg ht h.le), by linarith⟩
    · rw [div_mul_cancel₀ _ hz]; ring
  · rw [reach, if_neg h]
    have hn : 0 < -z := by grind
    refine ⟨div_pos ha.1 hn, ?_, Or.inl ?_⟩
    · intro t ht ht'
      have := (le_div_iff₀ hn).mp ht'
      have := mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt h)
      constructor <;> linarith [ha.2]
    · field_simp; ring

/-- As long as there are too many fractional coordinates, move in the kernel of
all the constraints until at least one of those coordinates becomes integral. -/
private lemma pivot {α ι : Type*} [Fintype ι] (S : Finset α) (v : α → ι → ℚ)
    (f : α → ℚ) (hf : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1)
    (hcard : Fintype.card ι < (frac S f).card) :
    ∃ g : α → ℚ, (∀ x ∈ S, 0 ≤ g x ∧ g x ≤ 1) ∧
      ∑ x ∈ S, g x • v x = ∑ x ∈ S, f x • v x ∧ (frac S g).card < (frac S f).card := by
  classical
  let D := frac S f
  have hdep : ¬ LinearIndepOn ℚ v (D : Set α) := by
    intro h
    have hle := h.fintype_card_le_finrank
    simp only [Module.finrank_fintype_fun_eq_card, Finset.coe_sort_coe, Fintype.card_coe] at hle
    exact hcard.not_ge hle
  obtain ⟨b, hb, x₀, hx₀, hb₀⟩ := not_linearIndepOn_finset_iff.mp hdep
  let M := D.filter (fun x => b x ≠ 0)
  have hM : M.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hb₀⟩⟩
  obtain ⟨y, hy, hmin⟩ := M.exists_min_image (fun x => reach (f x) (b x)) hM
  have hspec {x : α} (hx : x ∈ M) := reach_spec
    (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2 (Finset.mem_filter.mp hx).2
  let t := reach (f y) (b y)
  have ht : 0 ≤ t := (hspec hy).1.le
  let d (x : α) := if x ∈ D then b x else 0
  let g (x : α) := f x + t * d x
  have hbox (x : α) (hx : x ∈ S) : 0 ≤ g x ∧ g x ≤ 1 := by
    by_cases hD : x ∈ D
    · by_cases hb' : b x = 0
      · simpa [g, d, hD, hb'] using hf x hx
      · have hmem : x ∈ M := Finset.mem_filter.mpr ⟨hD, hb'⟩
        simpa [g, d, hD] using (hspec hmem).2.1 t ht (hmin x hmem)
    · simpa [g, d, hD] using hf x hx
  have hd : ∑ x ∈ S, d x • v x = 0 := by
    have hDS : D ⊆ S := Finset.filter_subset _ _
    rw [← Finset.sum_subset hDS (fun x _ hx => by simp [d, hx])]
    exact (Finset.sum_congr rfl (fun x hx => by simp [d, hx])).trans hb
  have hsum : ∑ x ∈ S, g x • v x = ∑ x ∈ S, f x • v x := by
    simp only [g, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hd,
      smul_zero, add_zero]
  have hsub : frac S g ⊆ D := by
    intro x hx
    obtain ⟨hxS, hxg⟩ := Finset.mem_filter.mp hx
    by_contra hn
    exact hn (Finset.mem_filter.mpr ⟨hxS, by simpa [g, d, hn] using hxg⟩)
  have hyD := (Finset.mem_filter.mp hy).1
  have hboundary : g y = 0 ∨ g y = 1 := by
    simpa [g, d, hyD, t] using (hspec hy).2.2
  refine ⟨g, hbox, hsum, Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨y, hyD, ?_⟩)⟩
  intro hy'
  have := (Finset.mem_filter.mp hy').2
  rcases hboundary with h|h <;> linarith

private lemma sparsify {α ι : Type*} [Fintype ι] (S : Finset α) (v : α → ι → ℚ)
    (f : α → ℚ) (hf : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ g : α → ℚ, (∀ x ∈ S, 0 ≤ g x ∧ g x ≤ 1) ∧
      ∑ x ∈ S, g x • v x = ∑ x ∈ S, f x • v x ∧ (frac S g).card ≤ Fintype.card ι := by
  by_cases h : (frac S f).card ≤ Fintype.card ι
  · exact ⟨f, hf, rfl, h⟩
  · obtain ⟨f', hf', hsum, hlt⟩ := pivot S v f hf (lt_of_not_ge h)
    obtain ⟨g, hg, hgs, hgc⟩ := sparsify S v f' hf'
    exact ⟨g, hg, hgs.trans hsum, hgc⟩
termination_by (frac S f).card

/-- Start every coordinate at `1/4`. Keeping the coordinates equal to one after
sparsification loses at most one vertex per constraint, and can only decrease
any of the prescribed nonnegative weight sums. -/
lemma roundQuarter {α β : Type*} (S : Finset α) (I : Finset β) (w : β → α → ℕ) :
    ∃ A ⊆ S, S.card ≤ 4 * A.card + 4 * (I.card + 1) ∧
      ∀ i ∈ I, 4 * (∑ x ∈ A, w i x) ≤ ∑ x ∈ S, w i x := by
  classical
  let v (x : α) : Option I → ℚ
    | none => 1
    | some i => w i.val x
  obtain ⟨g, hbox, hsum, hfrac⟩ := sparsify S v (fun _ => 1/4) (by intros; norm_num)
  let A := S.filter (fun x => g x = 1)
  have hcoord (j : Option I) := congrFun hsum j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hcoord
  have hmass : ∑ x ∈ S, g x = (1/4 : ℚ) * S.card := by simpa [v] using hcoord none
  have hup : ∑ x ∈ S, g x ≤ (A.card : ℚ) + (frac S g).card := by
    calc
      _ ≤ ∑ x ∈ S, ((if g x = 1 then 1 else 0) + (if 0 < g x ∧ g x < 1 then 1 else 0) : ℚ) := by
        apply Finset.sum_le_sum
        intro x hx
        have hb := hbox x hx
        split_ifs <;> grind
      _ = _ := by simp [A, frac, Finset.sum_add_distrib]
  have hsize : S.card ≤ 4*A.card + 4*(frac S g).card := by
    exact_mod_cast (show (S.card : ℚ) ≤ 4*(A.card : ℚ) + 4*((frac S g).card : ℚ) by linarith)
  simp only [Fintype.card_option, Fintype.card_coe] at hfrac
  refine ⟨A, Finset.filter_subset _ _, by omega, ?_⟩
  intro i hi
  have hiw : ∑ x ∈ S, g x * (w i x : ℚ) = (1/4 : ℚ) * ∑ x ∈ S, (w i x : ℚ) :=
    hcoord (some ⟨i, hi⟩)
  have hle : (∑ x ∈ A, (w i x : ℚ)) ≤ ∑ x ∈ S, g x * (w i x : ℚ) := by
    calc
      _ = ∑ x ∈ A, g x * (w i x : ℚ) := Finset.sum_congr rfl (fun x hx => by
        rw [(Finset.mem_filter.mp hx).2, one_mul])
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x hx _ => mul_nonneg (hbox x hx).1 (Nat.cast_nonneg _))
  exact_mod_cast (show 4 * (∑ x ∈ A, (w i x : ℚ)) ≤ ∑ x ∈ S, (w i x : ℚ) by linarith)

end EG.ReserveAux
