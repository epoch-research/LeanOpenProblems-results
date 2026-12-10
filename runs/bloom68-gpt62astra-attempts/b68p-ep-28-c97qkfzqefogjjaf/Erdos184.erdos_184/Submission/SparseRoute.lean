import Submission.Stages
/-! # Connecting a sparse batch

For every same-class request, one common neighbor in the reserve suffices.
We exclude previously used incidences and the sites already used in the batch. -/
namespace EG.Route
open Filter
universe u

theorem sparseOracle : SparseOracle.{u} := by
  filter_upwards [eventually_ge_atTop 1,
    Classes.eventually_mul_rpow_le 13 (show (0.79 : ℝ) < 0.80 by norm_num)] with n hn gap
  intro V _ U E X R P m _ hG hX hP hR H hHE _ A _ hA a _ b _ hab hsame hda hdb
  obtain ⟨C, hc, ha, hb⟩ := hsame
  have common := hR.same_class hP hX hc ha hb hab
  let bad := A ∪ (nb U H a ∪ nb U H b)
  have hgH := Potential.good_subset hG hHE
  have hbad : bad.card ≤ 2*scale n 0.65 + 2*(scale n 0.58 + scale n 0.79) := calc
    _ ≤ A.card + (nb U H a ∪ nb U H b).card := Finset.card_union_le ..
    _ ≤ A.card + ((nb U H a).card + (nb U H b).card) := Nat.add_le_add_left (Finset.card_union_le ..) _
    _ ≤ _ := by rw [Potential.card_nb hgH, Potential.card_nb hgH]; omega
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have scalar {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 0.79) : (scale n p : ℝ) ≤ 2*(n : ℝ)^(0.79 : ℝ) :=
    (Classes.ceil_rpow_le_twice hn h0).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn' hp) (by norm_num))
  have strict : ((2*scale n 0.65 + 2*(scale n 0.58 + scale n 0.79) : ℕ) : ℝ) < (n : ℝ)^(0.80 : ℝ) := by
    push_cast
    linarith only [gap, scalar (p:=0.65) (by norm_num) (by norm_num), scalar (p:=0.58) (by norm_num) (by norm_num), scalar (p:=0.79) (by norm_num) le_rfl, Real.rpow_pos_of_pos (zero_lt_one.trans_le hn') (0.79 : ℝ)]
  have less : bad.card < (Classes.commonNb R E a b).card := hbad.trans_lt (by exact_mod_cast strict.trans_le common)
  obtain ⟨z,hz,notbad⟩ := Finset.exists_mem_notMem_of_card_lt_card less
  obtain ⟨haR,hbR⟩ := Finset.mem_inter.mp hz
  obtain ⟨hzR,haz⟩ := Finset.mem_filter.mp haR
  have hzb : s(z,b) ∈ E := Sym2.eq_swap ▸ (Finset.mem_filter.mp hbR).2
  change z ∉ A ∪ (nb U H a ∪ nb U H b) at notbad
  simp only [Finset.mem_union, not_or] at notbad
  have hazH : s(a,z) ∉ H := fun he => notbad.2.1 (Finset.mem_filter.mpr ⟨hR.subset hzR,he⟩)
  have hzbH : s(z,b) ∉ H := fun he => notbad.2.2 (Finset.mem_filter.mpr ⟨hR.subset hzR,Sym2.eq_swap ▸ he⟩)
  refine ⟨[z],by simp,by simp,by simpa using (Finset.mem_sdiff.mpr ⟨hzR,notbad.1⟩ : z ∈ R \ A),by simp,?_⟩
  simp [links, Finset.insert_subset_iff, haz, hazH, hzb, hzbH]

end EG.Route
