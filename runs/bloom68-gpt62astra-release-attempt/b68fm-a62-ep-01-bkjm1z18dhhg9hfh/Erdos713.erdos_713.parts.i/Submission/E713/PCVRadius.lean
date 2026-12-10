import Submission.E713.PCVBlocks
import Submission.E713.PBDScale

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Mark propagation on the off-diagonal ordered-pair graph. Charge only
incidences *from low pairs* to high marks; high--high degrees are never used. -/
noncomputable section
open Finset SimpleGraph Filter Topology
open scoped Classical
namespace Erdos713Partial.Prism.PCV
variable {V : Type} [Fintype V] (G : SimpleGraph V)

def Base (p : V × V) := p.1 ≠ p.2 ∧ code G p = 3 ∧ ¬G.Adj p.1 p.2
def Step (B : V × V → Prop) (p : V × V) := B p ∧ ∀ q ∈ (hood G p).offDiag, B q
abbrev mixed := ∑ q ∈ pairs V, if 4 ≤ code G q then low G q 3 else 0

lemma reverse_mem {p q : V × V} (hp : p.1 ≠ p.2) (h : q ∈ (hood G p).offDiag) :
    p ∈ (hood G q).offDiag := by
  obtain ⟨hu,hv,_⟩ := mem_offDiag.mp h
  have a := (mem_hood G).mp hu; have b := (mem_hood G).mp hv
  exact mem_offDiag.mpr ⟨(mem_hood G).mpr ⟨a.1.symm,b.1.symm⟩,(mem_hood G).mpr ⟨a.2.symm,b.2.symm⟩,hp⟩

lemma step_count (B : V × V → Prop) (hb : ∀ p, B p → p.1 ≠ p.2 ∧ code G p ≤ 3) :
    num (fun p ↦ ¬Step G B p) ≤ 7*num (fun p ↦ ¬B p) + mixed G := by
  let hit (q p : V × V) := ¬B q ∧ p ∈ (hood G q).offDiag ∧ code G p ≤ 3
  have hit_le (q : V × V) : num (hit q) ≤ (if ¬B q then 6 else 0) +
      (if 4 ≤ code G q then low G q 3 else 0) := by
    rw [num_eq_card_filter]
    by_cases hq : B q
    · simp [hit,hq]
    · rw [if_pos hq]; split_ifs with hd
      · apply le_trans _ (Nat.le_add_left _ 6)
        exact card_le_card fun p hp ↦ mem_filter.mpr (mem_filter.mp hp).2.2
      · rw [add_zero]
        have h : (univ.filter (hit q)) ⊆ (hood G q).offDiag := fun _ hp ↦ (mem_filter.mp hp).2.2.1
        apply (card_le_card h).trans
        rw [offDiag_card,hood_card]; generalize code G q = d at *; interval_cases d <;> decide
  have badsum : (∑ q ∈ pairs V, if ¬B q then 6 else 0) ≤ 6*num (fun p ↦ ¬B p) := calc
    _ ≤ ∑ q : V × V, if ¬B q then 6 else 0 := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [num_eq_sum,mul_sum]; apply sum_congr rfl; intro q _; split_ifs <;> simp
  have bound := num_exists_mem_le (pairs V) hit
  have hsum := sum_le_sum (s := pairs V) (fun q _ ↦ hit_le q)
  rw [sum_add_distrib] at hsum
  change _ ≤ _ + mixed G at hsum
  have union := num_or_le (fun p ↦ ¬B p) (fun p ↦ ∃ q ∈ pairs V, hit q p)
  apply (num_mono (q := fun p ↦ ¬B p ∨ ∃ q ∈ pairs V, hit q p) ?_).trans (union.trans (by omega))
  intro p h
  by_cases bp : B p
  · obtain ⟨q,hh⟩ := Classical.not_forall.mp (fun he ↦ h ⟨bp,he⟩)
    obtain ⟨hq,bq⟩ := Classical.not_imp.mp hh
    exact Or.inr ⟨q,mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(mem_offDiag.mp hq).2.2⟩,
      bq,reverse_mem G (hb p bp).1 hq,(hb p bp).2⟩
  · exact Or.inl bp

lemma square_rate {n : ℕ} (P : Fin n × Fin n → Prop) : rate P = (num P : ℝ)/(n : ℝ)^2 := by
  simp only [rate,Nat.card_prod,Nat.card_fin,Nat.cast_mul,sq]

lemma adj_count : num (fun p : V × V ↦ G.Adj p.1 p.2) ≤ Nat.card V * Dmax G := by
  rw [num_prod]
  calc
    _ ≤ ∑ _ : V, Dmax G := by
      apply sum_le_sum; intro x _
      change Nat.card (G.neighborSet x) ≤ _
      rw [Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree]
      exact le_sup (f := fun v ↦ G.degree v) (mem_univ x)
    _ = _ := by simp [Nat.card_eq_fintype_card]

lemma ua_nonadj (hs : Hosts) (ht : Thin hs) : UA (fun i (p : Fin (hs.n i) × Fin (hs.n i)) ↦
    ¬(hs.G i).Adj p.1 p.2) := by
  apply UA.of_rate_le (PBD.power_over_square hs (r := 1+(1/2+1/100)) (by norm_num))
  filter_upwards [ht,hs.grows.eventually_gt_atTop 0] with i hi hn
  simp only [not_not,square_rate]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hh := adj_count (hs.G i)
  rw [Nat.card_fin] at hh
  have h : (num (fun p : Fin (hs.n i) × Fin (hs.n i) ↦ (hs.G i).Adj p.1 p.2) : ℝ) ≤
      (hs.n i : ℝ) * hs.D i := by exact_mod_cast hh
  rw [Real.rpow_add (Nat.cast_pos.mpr hn : 0 < (hs.n i : ℝ)),Real.rpow_one]
  exact h.trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))

lemma ua_step (hs : Hosts) (bd : Boundary hs) (B : ∀ i, Fin (hs.n i) × Fin (hs.n i) → Prop)
    (ub : UA B) (hb : ∀ i p, B i p → p.1 ≠ p.2 ∧ code (hs.G i) p ≤ 3) :
    UA (fun i ↦ Step (hs.G i) (B i)) := by
  have lim : Tendsto (fun i ↦ rate (fun p ↦ ¬B i p)) atTop (𝓝 0) := ub
  apply UA.of_rate_le (by simpa only [mul_zero,add_zero] using (lim.const_mul 7).add bd.2)
  apply Filter.Eventually.of_forall; intro i
  simp only [square_rate]
  have h := step_count (hs.G i) (B i) (hb i)
  have hc : (num (fun p ↦ ¬Step (hs.G i) (B i) p) : ℝ) ≤
      7*(num (fun p ↦ ¬B i p) : ℝ) + mixed (hs.G i) := by exact_mod_cast h
  exact (div_le_div_of_nonneg_right hc (sq_nonneg _)).trans_eq (by rw [add_div,mul_div_assoc])

abbrev Clean₂ := Step G (Step G (Base G))
theorem ua_clean₂ (hs : Hosts) (bd : Boundary hs) (ht : Thin hs) : UA (fun i ↦ Clean₂ (hs.G i)) := by
  have base : UA (fun i ↦ Base (hs.G i)) := (bd.1.and (ua_nonadj hs ht)).mono
    (fun _ _ h ↦ ⟨h.1.1,h.1.2,h.2⟩)
  have cap (i) (p) (h : Base (hs.G i) p) := And.intro h.1 h.2.1.le
  have one := ua_step hs bd _ base cap
  exact ua_step hs bd _ one (fun i p h ↦ cap i p h.1)

end Erdos713Partial.Prism.PCV
