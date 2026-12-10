import Submission.RandomBinomial

/-! # Exact finite-label laws and collision averages

Cylinder probabilities, the binomial point masses, and first moments are all ratios of
finite counts. These facts can be used without conditioning on a cut success event. -/

namespace EG.Random
noncomputable section
open Finset
open scoped BigOperators

variable {Ω Ω' I : Type*} [Fintype Ω] [Fintype Ω']

/-- Uniform probabilities are invariant under relabeling the outcomes bijectively. -/
theorem prob_equiv (e : Ω ≃ Ω') (P : Ω' → Prop) : prob (fun ω => P (e ω)) = prob P := by
  classical
  simp only [prob_eq_avg,avg]; rw [Fintype.card_congr e]; congr 1
  exact e.sum_comp (fun y => if P y then (1:ℝ) else 0)

/-- Instance-polymorphic indicator form, convenient for summing decidable tests. -/
theorem avg_indicator (P : Ω → Prop) [DecidablePred P] :
    avg (fun ω => if P ω then (1:ℝ) else 0) = prob P := by
  rw [prob_eq_avg]; congr 1; funext ω; by_cases h : P ω <;> simp [h]

/-- Partition an event by the value of a discrete statistic. -/
theorem prob_in_finset (s : Finset I) (f : Ω → I) :
    prob (fun ω => f ω ∈ s) = ∑ i ∈ s, prob (fun ω => f ω = i) := by
  classical
  simp only [prob_eq_avg, ← avg_sum]; congr 1; funext ω; simp

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} [NeZero m]

omit [NeZero m] in
/-- Different permutations of the labels may be used at different coordinates (for
instance, swapping the preferred orientation of some edges) without changing any law. -/
theorem prob_relabel (π : V → Fin m ≃ Fin m) (P : (V → Fin m) → Prop) :
    prob (fun ω : V → Fin m => P (fun x => π x (ω x))) = prob P := prob_equiv (Equiv.piCongrRight π) _

/-- Exact cylinder probability, allowing a different permissible label set at each coordinate. -/
theorem prob_coordinate_tests (S : Finset V) (C : V → Finset (Fin m)) :
    prob (fun ω : V → Fin m => ∀ x ∈ S, ω x ∈ C x) = ∏ x ∈ S, density (C x) := by
  let f (x : V) (i : Fin m) : ℝ := if x ∈ S then (if i ∈ C x then 1 else 0) else 1
  have h (ω : V → Fin m) : (if ∀ x ∈ S, ω x ∈ C x then (1:ℝ) else 0) = ∏ x, f x (ω x) := by
    split_ifs with hg
    · symm; apply prod_eq_one; intro x _; by_cases hx : x ∈ S <;> simp [f,hx,hg]
    · push Not at hg; obtain ⟨x,hx,hc⟩ := hg
      exact (prod_eq_zero (mem_univ x) (by simp [f,hx,hc])).symm
  have hx (x : V) : avg (f x) = if x ∈ S then density (C x) else 1 := by
    by_cases h : x ∈ S <;> simp [f,h,avg,density,NeZero.ne m]
  calc _ = avg (fun ω : V → Fin m => if ∀ x ∈ S, ω x ∈ C x then (1:ℝ) else 0) := (avg_indicator _).symm
       _ = avg (fun ω => ∏ x, f x (ω x)) := congrArg avg (funext h)
       _ = _ := avg_prod_color f
       _ = _ := by simp_rw [hx]; exact Fintype.prod_ite_mem _ _

/-- Exact same-color probability for two **distinct** coordinates. -/
theorem prob_labels_eq {x y : V} (hne : x ≠ y) :
    prob (fun ω : V → Fin m => ω x = ω y) = 1 / (m:ℝ) := by
  have hi (i : Fin m) : prob (fun ω : V → Fin m => ω x = i ∧ ω y = i) = (1/(m:ℝ))^2 := by
    simpa [hne,sq] using prob_coordinate_tests ({x,y} : Finset V) (fun _ => {i})
  calc _ = avg (fun ω : V → Fin m => ∑ i, if ω x = i ∧ ω y = i then (1:ℝ) else 0) := by
            rw [prob_eq_avg]; congr 1; funext ω; by_cases h : ω x = ω y
            · simp [h]
            · have hi (i : Fin m) : ¬ (ω x = i ∧ ω y = i) := fun q => h (q.1.trans q.2.symm)
              simp [h,hi]
       _ = ∑ i : Fin m, prob (fun ω : V → Fin m => ω x = i ∧ ω y = i) := by
            rw [avg_sum]; apply sum_congr rfl; intro i _; exact avg_indicator _
       _ = _ := by simp [hi]; field_simp

/-- First moment of a (possibly highly dependent) list of pair collision indicators. -/
theorem avg_collisions (J : Finset I) (a b : I → V) (hne : ∀ i ∈ J, a i ≠ b i) :
    avg (fun ω : V → Fin m => ((J.filter fun i => ω (a i) = ω (b i)).card : ℝ)) = J.card / (m:ℝ) := by
  simp_rw [natCast_card_filter]; rw [avg_sum]
  calc _ = ∑ _i ∈ J, 1 / (m:ℝ) := by
            apply sum_congr rfl; intro i hi; exact (avg_indicator _).trans (prob_labels_eq (m := m) (hne i hi))
       _ = _ := by simp [div_eq_mul_inv]

theorem avg_count (Z : Finset V) (c : Finset (Fin m)) :
    avg (fun ω => sz (sample Z c ω)) = mean Z c := by
  simp only [sample,ElementaryBucketSampling.sz,natCast_card_filter]; rw [avg_sum]
  calc _ = ∑ _x ∈ Z, density c := by
            apply sum_congr rfl; intro x _; apply (avg_indicator _).trans
            simpa using prob_coordinate_tests ({x} : Finset V) (fun _ => c)
       _ = _ := by simp [mean,ElementaryBucketSampling.sz,mul_comm]

@[simp] theorem density_compl (c : Finset (Fin m)) : density cᶜ = 1 - density c := by
  have hc := c.card_le_univ.trans_eq (Fintype.card_fin m)
  simp [density,card_compl,Nat.cast_sub hc,sub_div,NeZero.ne m]

/-- Probability of exactly the specified sample `R` inside `Z`. -/
theorem prob_sample_eq {R Z : Finset V} (hR : R ⊆ Z) (c : Finset (Fin m)) :
    prob (fun ω => sample Z c ω = R) = (density c)^R.card * (1-density c)^(Z.card-R.card) := by
  let C (x : V) := if x ∈ R then c else cᶜ
  calc _ = prob (fun ω : V → Fin m => ∀ x ∈ Z, ω x ∈ C x) := by
            apply prob_congr; intro ω; constructor
            · intro h x hx; by_cases hr : x ∈ R
              · have hxs : x ∈ sample Z c ω := h ▸ hr
                simpa [C,hr] using (mem_sample.mp hxs).2
              · have hnot : ω x ∉ c := fun hi => hr (h ▸ (mem_sample.mpr ⟨hx,hi⟩))
                simpa [C,hr] using hnot
            · intro h; ext x; simp only [mem_sample]; constructor
              · rintro ⟨hx,hi⟩; by_contra hr; simpa [C,hr,hi] using h x hx
              · intro hr; exact ⟨hR hr,by simpa [C,hr] using h x (hR hr)⟩
       _ = _ := prob_coordinate_tests Z C
       _ = _ := by
            simp only [C,apply_ite density,density_compl,prod_ite,prod_const]
            have h₁ : Z.filter (· ∈ R) = R := by ext; simp only [mem_filter]; tauto_set
            have h₂ : Z.filter (· ∉ R) = Z \ R := by ext; simp
            rw [h₁,h₂,card_sdiff_of_subset hR]

/-- The full binomial point mass as a proportion of ambient labelings. -/
theorem prob_card_eq (Z : Finset V) (c : Finset (Fin m)) (k : ℕ) :
    prob (fun ω => (sample Z c ω).card = k) =
      Z.card.choose k * (density c)^k * (1-density c)^(Z.card-k) := by
  calc _ = prob (fun ω => sample Z c ω ∈ Z.powersetCard k) :=
            prob_congr fun ω => by simp [sample_subset]
       _ = _ := prob_in_finset (Z.powersetCard k) _
       _ = ∑ _R ∈ Z.powersetCard k, (density c)^k * (1-density c)^(Z.card-k) := by
            apply sum_congr rfl; intro R h; obtain ⟨hR,hr⟩ := mem_powersetCard.mp h
            rw [prob_sample_eq hR,hr]
       _ = _ := by simp [card_powersetCard,mul_assoc]

end
end EG.Random
