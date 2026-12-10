import Submission.PencilCore

/-! # Integral raw height and fixed high-chord thresholds

Round the pinned scale once. Neither the relative high-chord multiplier nor the
loss in density depends on the field, the width of the monomial bank, or a later
order of differentiation. -/

noncomputable section
namespace Erdos104.CurveBank.Controlled
open TauCeti FunctionHeight HeightFrame

/-- Fixed multiplier on a retained squared chord. -/
def guard (C : ℝ) : ℕ := ⌈36*C⌉₊

variable {F V σ : Type} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F] [Fintype σ]
    {hF : IsFunctionField ℂ F} {τ : F} {x : V→Pt F} {J : Finset (Finset V)}
    {q : Finset V→Pt F} {y : σ→F} {W : σ→ℕ} {C : ℝ} (p : Controlled hF τ x J q y W C)

include p

def raw : ℕ := ⌈C*p.scale⌉₊

lemma raw_pos : 0 < p.raw := Nat.ceil_pos.mpr (zero_lt_one.trans_le p.one_le)

lemma c_pos : 0 < C := pos_of_mul_pos_left (zero_lt_one.trans_le p.one_le) p.pos.le

lemma guard_pos : 0 < guard C := by exact Nat.ceil_pos.mpr (mul_pos (by norm_num) p.c_pos)

lemma real_le_raw : C*p.scale ≤ (p.raw:ℝ) := Nat.le_ceil _

lemma raw_le : (p.raw:ℝ) ≤ 2*(C*p.scale) := by
  have h := Nat.ceil_lt_add_one (zero_le_one.trans p.one_le)
  change (⌈C*p.scale⌉₊ : ℝ) ≤ _
  linarith [p.one_le]

lemma zle {z : ℤ} (hz : (z:ℝ) ≤ C*p.scale) : z ≤ (p.raw:ℤ) := by
  exact_mod_cast hz.trans p.real_le_raw

lemma raw_site (i : V) : height hF (x i).1 + height hF (x i).2 ≤ (p.raw:ℤ) := by
  apply p.zle
  push_cast
  exact p.site_le i

lemma raw_coords (i : V) : height hF (x i).1 ≤ (p.raw:ℤ) ∧ height hF (x i).2 ≤ (p.raw:ℤ) := by
  have := p.raw_site i
  have := height_nonneg hF (x i).1
  have := height_nonneg hF (x i).2
  omega

lemma raw_center (e : Finset V) (he : e∈J) : height hF (q e).1 + height hF (q e).2 ≤ (p.raw:ℤ) := by
  apply p.zle; push_cast; exact p.center_le e he

lemma raw_parameter : height hF τ ≤ (p.raw:ℤ) := p.zle p.parameter_le

lemma raw_degree {L : ℕ} (hW : ∑ i, W i ≤ L) : Divisor.degree (common hF y W) ≤ (L:ℤ) * p.raw := by
  have h : (Divisor.degree (common hF y W):ℝ) ≤ (L:ℝ)*(p.raw:ℝ) :=
    p.degree_le.trans (mul_le_mul (by exact_mod_cast hW) p.real_le_raw (zero_le_one.trans p.one_le) (Nat.cast_nonneg _))
  exact_mod_cast h

lemma raw_genus {L : ℕ} (hW : ∑ i, W i ≤ L) : genus ℂ F ≤ L * p.raw := by
  have h : (genus ℂ F:ℝ) ≤ (L:ℝ)*(p.raw:ℝ) :=
    p.genus_le.trans (mul_le_mul (by exact_mod_cast hW) p.real_le_raw (zero_le_one.trans p.one_le) (Nat.cast_nonneg _))
  exact_mod_cast h

lemma high_of_real {z : ℤ} (hz : p.scale/18 < (z:ℝ)) : (p.raw:ℤ) < (guard C:ℤ)*z := by
  have hz' : (0:ℝ) < z := (div_pos p.pos (by norm_num)).trans hz
  have a : (p.raw:ℝ) < (36*C)*(z:ℝ) := by
    have ht : p.scale < 18 * (z:ℝ) := by linarith
    nlinarith only [mul_lt_mul_of_pos_left ht p.c_pos, p.raw_le]
  have b : (36*C)*(z:ℝ) ≤ (guard C:ℝ)*(z:ℝ) := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hz'.le
  exact_mod_cast a.trans_le b

/-- The selected *original* triples can be used at unit normalization `P=H=raw`.
The denominator in the retained quadratic density depends only on the original
density and the robust normalization constant. -/
theorem high_mask {n d : ℕ} (hd : n^2 ≤ d*J.card) :
    ∃ J' ⊆ J, n^2 ≤ (d*⌈C⌉₊)*J'.card ∧
      ∀e∈J', ∃i∈e, ∃j∈e, i≠j ∧ (p.raw:ℤ) < (guard C:ℤ)*height hF (chord (x i) (x j)) := by
  obtain ⟨J',hs,hm,hg⟩ := p.high
  have hh : (J.card:ℝ) ≤ (⌈C⌉₊:ℝ)*J'.card := hm.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
  have hn : J.card ≤ ⌈C⌉₊*J'.card := by exact_mod_cast hh
  refine ⟨J',hs,(hd.trans (Nat.mul_le_mul_left d hn)).trans_eq (Nat.mul_assoc _ _ _).symm,?_⟩
  intro e he
  obtain ⟨i,hi,j,hj,hz⟩ := hg e he
  refine ⟨i,hi,j,hj,?_,p.high_of_real hz⟩
  rintro rfl
  simp only [chord,sub_self,zero_mul,height_zero,Int.cast_zero] at hz
  exact (div_pos p.pos (by norm_num : (0:ℝ)<18)).not_gt hz

end Erdos104.CurveBank.Controlled
