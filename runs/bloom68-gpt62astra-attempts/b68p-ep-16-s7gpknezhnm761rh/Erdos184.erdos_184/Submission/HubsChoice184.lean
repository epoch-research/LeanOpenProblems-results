import Submission.Label184

/-! Independent choices with alteration. Each class tests one Boolean event
at each coordinate. If the permitted load is at least four times the mean,
the expected number of coordinates in that class times its overload indicator
is at most one. Classes need not be independent of one another. -/
namespace EG184.HubsBuild
noncomputable section
set_option linter.style.openClassical false
open scoped Classical
open Finset Label184

/-- A law on the candidate subtype, so every draw is a valid choice. -/
def uniform {α : Type*} (s : Finset α) (hs : s.Nonempty) : Law ↥s where
  mass _ := (s.card : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    have hn : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne'
    simp [hn]

theorem uniform_prob {α : Type*} (s : Finset α) (hs : s.Nonempty) (Q : α → Prop) :
    (uniform s hs).prob (fun a => Q a.val) = ∑ _a ∈ s.filter Q, (s.card : ℝ)⁻¹ := by
  simp only [Law.prob, Law.mean, uniform, mul_ite, mul_one, mul_zero, sum_filter]
  exact sum_coe_sort s (fun a => if Q a then (s.card : ℝ)⁻¹ else 0)

section Moments
variable {Ω : Type*} [Fintype Ω] (p : Law Ω)

private theorem variance_moment (X : Ω → ℝ) : p.variance X = p.mean (fun f => X f ^ 2) - p.mean X ^ 2 := by
  have alg (f : Ω) : (X f - p.mean X)^2 = (X f ^ 2 - X f * (2 * p.mean X)) + p.mean X ^ 2 := by ring
  simp only [Law.variance, alg, Law.mean_add, Law.mean_sub, Law.mean_mul_const, Law.mean_const]
  ring

private theorem variance_add (X Y : Ω → ℝ) (h : p.mean (fun f => X f * Y f) = p.mean X * p.mean Y) :
    p.variance (fun f => X f + Y f) = p.variance X + p.variance Y := by
  have alg (f : Ω) : (X f + Y f)^2 = (X f)^2 + (Y f)^2 + (X f * Y f) * 2 := by ring
  simp only [variance_moment, alg, Law.mean_add, Law.mean_mul_const, h]
  ring

/-- Bound the *cost* of an overfull class, not just its probability. At
small mean (in particular zero), the untruncated mean already suffices. -/
private theorem overload_cost (X : Ω → ℝ) (q : ℝ) (hn : ∀ f, 0 ≤ X f)
    (hvar : p.variance X ≤ p.mean X) (hgap : 4 * p.mean X ≤ q) :
    p.mean (fun f => if q < X f then X f else 0) ≤ 1 := by
  by_cases h : p.mean X ≤ 1
  · apply le_trans _ h
    apply p.mean_mono; intro f; split_ifs
    · exact le_rfl
    · exact hn f
  have hm : 0 < p.mean X := by linarith only [h]
  have point (f : Ω) : (if q < X f then X f else 0) * p.mean X ≤ (X f - p.mean X)^2 := by
    split_ifs with ho
    · calc
        X f * p.mean X = (X f / 2) * (2 * p.mean X) := by ring
        _ ≤ (X f - p.mean X) * (X f - p.mean X) :=
          mul_le_mul (by linarith only [ho, hgap, hm]) (by linarith only [ho, hgap, hm])
            (by linarith only [hm]) (by linarith only [ho, hgap, hm])
        _ = _ := by ring
    · simpa only [zero_mul] using sq_nonneg (X f - p.mean X)
  have hh := (p.mean_mono point).trans hvar
  rw [Law.mean_mul_const] at hh
  exact (mul_le_mul_iff_left₀ hm).mp (by simpa only [one_mul] using hh)

private theorem some_le_mean (X : Ω → ℝ) : ∃ f, X f ≤ p.mean X := by
  obtain ⟨x,_⟩ := p.exists_pos
  obtain ⟨f,_,h⟩ := univ.exists_min_image X ⟨x,mem_univ _⟩
  exact ⟨f, (p.mean_const (X f)) ▸ p.mean_mono (fun g => h g (mem_univ g))⟩

end Moments

variable {I : Type*} [Fintype I] [DecidableEq I] {L : I → Type*} [∀ i, Fintype (L i)]
variable (p : ∀ i, Law (L i))

/-- Distinct coordinates give zero covariance, and a single indicator has
variance at most its expectation. Inductively add one coordinate at a time. -/
private theorem variance_count (s : Finset I) (Q : ∀ i, L i → Prop) :
    (Law.pi p).variance (fun f => (paletteCount s Q f : ℝ)) ≤
      (Law.pi p).mean (fun f => (paletteCount s Q f : ℝ)) := by
  let Y (i : I) (f : ∀ i, L i) : ℝ := if Q i (f i) then 1 else 0
  have varY (i : I) : (Law.pi p).variance (Y i) ≤ (Law.pi p).mean (Y i) := by
    have sq (f) : Y i f ^ 2 = Y i f := by by_cases h : Q i (f i) <;> simp [Y,h]
    simp only [variance_moment, sq]
    linarith only [sq_nonneg ((Law.pi p).mean (Y i))]
  have form : (fun f => (paletteCount s Q f : ℝ)) = fun f => ∑ i ∈ s, Y i f := by
    funext f; exact (sum_boole (fun i => Q i (f i)) s).symm
  rw [form]
  clear form
  induction s using Finset.induction_on with
  | empty => simp [Law.variance]
  | @insert i s hi ih =>
    have loc : DependsOn (Y i) ({i} : Finset I) := by
      intro f g hfg
      simp only [Y, hfg i (mem_singleton_self i)]
    have rest : DependsOn (fun f => ∑ j ∈ s, Y j f) s := by
      intro f g hfg
      exact sum_congr rfl (fun j hj => by simp only [Y, hfg j hj])
    have hmul := Law.mean_mul_of_disjoint p {i} s _ _ loc rest (disjoint_singleton_left.mpr hi)
    simp only [sum_insert hi, Law.mean_add, variance_add _ _ _ hmul]
    exact add_le_add (varY i) ih

/-- Draw one label per coordinate and delete all coordinates hitting an
overfull class. There is a draw costing at most one deletion per class in
total, with every surviving class respecting its threshold. -/
theorem choose_trim {K : Type*} (s : Finset I) (keys : Finset K) (Q : K → ∀ i, L i → Prop) (q : K → ℝ)
    (hgap : ∀ k ∈ keys, 4 * (∑ i ∈ s, (p i).prob (Q k i)) ≤ q k) :
    ∃ (f : ∀ i, L i) (bad : Finset I), bad.card ≤ keys.card ∧
      ∀ k ∈ keys, (((s \ bad).filter fun i => Q k i (f i)).card : ℝ) ≤ q k := by
  let m := Law.pi p
  let X (k : K) (f : ∀ i, L i) : ℝ := paletteCount s (Q k) f
  have gap (k : K) (hk : k ∈ keys) : 4 * m.mean (X k) ≤ q k := by
    rw [show m.mean (X k) = _ from mean_paletteCount p s (Q k)]; exact hgap k hk
  have pos (k : K) (f : ∀ i, L i) : 0 ≤ X k f := Nat.cast_nonneg _
  have cost (k : K) (hk : k ∈ keys) : m.mean (fun f => if q k < X k f then X k f else 0) ≤ 1 :=
    overload_cost m (X k) (q k) (pos k) (variance_count p s (Q k)) (gap k hk)
  let drop (k : K) (f : ∀ i, L i) := if q k < X k f then s.filter (fun i => Q k i (f i)) else ∅
  let bad (f : ∀ i, L i) := keys.biUnion fun k => drop k f
  have count (f : ∀ i, L i) : ((bad f).card : ℝ) ≤ ∑ k ∈ keys, if q k < X k f then X k f else 0 := by
    calc
      _ ≤ ((∑ k ∈ keys, (drop k f).card : ℕ) : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := keys) (t := fun k => drop k f))
      _ = _ := by
        rw [Nat.cast_sum]; apply sum_congr rfl; intro k _
        by_cases ho : q k < X k f
        · simp only [drop, if_pos ho]; rfl
        · simp only [drop, if_neg ho, card_empty, Nat.cast_zero]
  have expected : m.mean (fun f => ((bad f).card : ℝ)) ≤ keys.card := calc
    _ ≤ _ := m.mean_mono count
    _ = _ := m.mean_sum keys (fun k f => if q k < X k f then X k f else 0)
    _ ≤ ∑ _k ∈ keys, (1 : ℝ) := sum_le_sum cost
    _ = _ := by simp
  obtain ⟨f,hf⟩ := some_le_mean m (fun f => ((bad f).card : ℝ))
  refine ⟨f,bad f,by exact_mod_cast hf.trans expected,?_⟩
  intro k hk
  by_cases ho : q k < X k f
  · have empty : ((s \ bad f).filter (fun i => Q k i (f i))) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hs,hh⟩ := mem_filter.mp hi
      obtain ⟨hi,hnot⟩ := mem_sdiff.mp hs
      apply hnot (mem_biUnion.mpr ⟨k,hk,?_⟩)
      simpa only [drop, if_pos ho] using (mem_filter.mpr ⟨hi,hh⟩ : i ∈ s.filter (fun j => Q k j (f j)))
    rw [empty, card_empty, Nat.cast_zero]
    have hn : 0 ≤ m.mean (X k) := (m.mean_const 0) ▸ m.mean_mono (pos k)
    linarith only [hn, gap k hk]
  · exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sdiff_subset))).trans (le_of_not_gt ho)

end
end EG184.HubsBuild
