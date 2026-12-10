import Submission.E713.PortStats

open Filter SimpleGraph Finset
open scoped Classical BigOperators Topology

noncomputable section
namespace E713.Port.Clustering

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem codeg_comm (G : SimpleGraph V) (a b : V) : C G a b = C G b a := by
  simp only [C, inter_comm]

theorem codeg_le (G : SimpleGraph V) (a b : V) : C G a b ≤ G.degree a :=
  (card_le_card inter_subset_left).trans_eq (G.card_neighborFinset_eq_degree a)

theorem dist_identity (G : SimpleGraph V) (a b : V) :
    (distN G a b : ℝ) + 2 * C G a b = G.degree a + (G.degree b : ℝ) := by
  have h := card_sdiff_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
  have k := card_sdiff_add_card_inter (G.neighborFinset b) (G.neighborFinset a)
  rw [inter_comm] at k
  rw [G.card_neighborFinset_eq_degree] at h k
  exact_mod_cast (show distN G a b + 2 * C G a b = G.degree a + G.degree b by
    unfold distN C; omega)

@[simp] theorem dist_self (G : SimpleGraph V) (a : V) : distN G a a = 0 := by simp [distN]

theorem dist_comm (G : SimpleGraph V) (a b : V) : distN G a b = distN G b a := by
  simp only [distN, add_comm]

omit [Fintype V] in
private theorem diff_tri (A B C : Finset V) : (A \ C).card ≤ (A \ B).card + (B \ C).card := by
  refine (card_le_card (show A \ C ⊆ A \ B ∪ (B \ C) by
    intro x hx
    obtain ⟨ha,hc⟩ := mem_sdiff.mp hx
    by_cases hb : x ∈ B
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hb,hc⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hb⟩))).trans (card_union_le ..)

theorem dist_triangle (G : SimpleGraph V) (a b c : V) : distN G a c ≤ distN G a b + distN G b c := by
  have h := diff_tri (G.neighborFinset a) (G.neighborFinset b) (G.neighborFinset c)
  have k := diff_tri (G.neighborFinset c) (G.neighborFinset b) (G.neighborFinset a)
  unfold distN; omega

def wt (r : Panels G) (a b : V) : ℝ := if (a,b) ∈ r.A then (C G a b : ℝ) else 0

theorem wt_nonneg (r : Panels G) (a b : V) : 0 ≤ wt r a b := by unfold wt; split <;> positivity

theorem wt_le_deg (r : Panels G) (a b : V) : wt r a b ≤ G.degree a := by
  unfold wt; split
  · exact_mod_cast codeg_le G a b
  · positivity

theorem wt_comm (r : Panels G) (a b : V) : wt r a b = wt r b a := by
  have he : (a,b) ∈ r.A ↔ (b,a) ∈ r.A := ⟨r.symmA,r.symmA⟩
  simp only [wt, he, codeg_comm G a b]

@[simp] theorem wt_self (r : Panels G) (a : V) : wt r a a = 0 := by
  have h : (a,a) ∉ r.A := fun h => r.neA h rfl
  simp [wt,h]

theorem mass_eq (r : Panels G) (a : V) : rowMass r a = ∑ b, wt r a b := by
  simp only [rowMass, sum_filter, wt]

private def term (d c : ℕ) : ℝ := c * ((c-1 : ℕ) : ℝ) / ((d-1 : ℕ) : ℝ)

private theorem term_sq {c d : ℕ} (h : c ≤ d) : (d : ℝ) * term d c ≤ (c : ℝ) * c := by
  by_cases hd : 2 ≤ d
  · by_cases hc : 1 ≤ c
    · have hd' : 0 < (d : ℝ) - 1 := by
        have : (1 : ℝ) < d := by exact_mod_cast hd
        linarith
      have hcd : (c : ℝ) ≤ d := by exact_mod_cast h
      unfold term; rw [Nat.cast_sub hc, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, ← mul_div_assoc]
      apply (div_le_iff₀ hd').mpr
      nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ c) (sub_nonneg.mpr hcd)]
    · have : c = 0 := by omega
      simp [this,term]
  · have : d - 1 = 0 := by omega
    simp [term,this, mul_self_nonneg]

private theorem term_le {c d : ℕ} (h : c ≤ d) : term d c ≤ c := by
  by_cases hd : 0 < d
  · have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    apply le_of_mul_le_mul_left _ hd'
    calc (d : ℝ) * term d c ≤ c * (c : ℝ) := term_sq h
         _ ≤ d * (c : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  · have : d = 0 := by omega
    simp [this,term]

variable {r : Panels G}

def gap (h : RowFacts r) (a : V) : ℝ := rowMass r a - G.degree a * (h.u a - 1)

theorem gap_nonneg (h : RowFacts r) (a : V) : 0 ≤ gap h a := by
  apply sub_nonneg.mpr
  refine (h.row a).trans (sum_le_sum (fun b _ => ?_))
  exact term_le (codeg_le G a b)

/-- Weighted shortfall in codegree on a row is paid for by the row slack. -/
theorem deficit (h : RowFacts r) (a : V) :
    ∑ b, wt r a b * (G.degree a - (C G a b : ℝ)) ≤ G.degree a * gap h a := by
  have hsum : ∑ b, wt r a b * (G.degree a - (C G a b : ℝ)) ≤
      (G.degree a : ℝ) * (rowMass r a - rowWeighted r a) := by
    rw [rowMass, rowWeighted, ← sum_sub_distrib, mul_sum, sum_filter]
    apply sum_le_sum
    intro b hb
    by_cases hm : (a,b) ∈ r.A
    · simp only [wt, if_pos hm]
      have he := term_sq (codeg_le G a b)
      unfold term at he
      linarith only [he]
    · simp [wt,hm]
  exact hsum.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (h.row a) _) (by positivity))

def deviation (h : RowFacts r) (D : ℝ) (a : V) : ℝ :=
  |(G.degree a : ℝ) - 2*D| + |(G.degree a : ℝ)*h.u a - 8*D| + gap h a

theorem dev_nonneg (h : RowFacts r) (D : ℝ) (a : V) : 0 ≤ deviation h D a := by
  unfold deviation; positivity [gap_nonneg h a]

theorem dev_deg (h : RowFacts r) (D : ℝ) (a : V) :
    |(G.degree a : ℝ) - 2*D| ≤ deviation h D a := by
  unfold deviation; linarith [abs_nonneg ((G.degree a : ℝ)*h.u a - 8*D), gap_nonneg h a]

theorem dev_gap (h : RowFacts r) (D : ℝ) (a : V) : gap h a ≤ deviation h D a := by
  unfold deviation; linarith [abs_nonneg ((G.degree a : ℝ)*h.u a - 8*D), abs_nonneg ((G.degree a : ℝ) - 2*D)]

theorem dev_mass (h : RowFacts r) (D : ℝ) (a : V) :
    |rowMass r a - 6*D| ≤ deviation h D a := by
  rw [abs_le]; unfold deviation
  have hl := gap_nonneg h a
  unfold gap at *
  constructor
  · linarith only [le_abs_self ((G.degree a : ℝ) - 2*D), neg_le_abs ((G.degree a : ℝ)*h.u a - 8*D), hl]
  · linarith only [le_abs_self ((G.degree a : ℝ)*h.u a - 8*D), neg_le_abs ((G.degree a : ℝ) - 2*D)]

end E713.Port.Clustering
