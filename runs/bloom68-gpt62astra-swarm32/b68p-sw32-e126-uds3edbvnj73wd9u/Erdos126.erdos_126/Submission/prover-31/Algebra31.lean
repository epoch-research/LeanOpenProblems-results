import Submission.Bucket31

/-! Height estimates and cardinality aggregation for scaled residue clusters. -/

namespace Erdos126

/-- Logarithmic height of the primitive sum attached to a pair. -/
noncomputable def h31 (a b : ℕ) : ℝ := Real.log (((a+b:ℕ):ℝ)/(a.gcd b))

private lemma sym_h31 (a b : ℕ) : h31 a b = h31 b a := by
  simp [h31,Nat.gcd_comm a b, Nat.add_comm a b]

private lemma self_h31 (a : ℕ) (ha : 0 < a) : h31 a a = Real.log 2 := by
  simp only [h31, Nat.gcd_self, Nat.cast_add]
  field_simp; norm_num

lemma triangle_h31 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    h31 a c ≤ h31 a b + h31 b c := by
  have habg := Nat.gcd_pos_of_pos_left b ha
  have hbcg := Nat.gcd_pos_of_pos_left c hb
  have hacg := Nat.gcd_pos_of_pos_left c ha
  have hdiv : (a.gcd b) * (b.gcd c) ∣ a.gcd c * b := by
    rw [← Nat.gcd_mul_lcm]
    exact Nat.mul_dvd_mul (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
      (Nat.lcm_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have h1 := Nat.le_of_dvd (mul_pos hacg hb) hdiv
  have h2 : b*(a+c) ≤ (a+b)*(b+c) := by nlinarith
  have h3 := Nat.mul_le_mul_right (a+c) h1
  have h4 := Nat.mul_le_mul_left (a.gcd c) h2
  push_cast [h31]
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (by nlinarith only [h3,h4] :
    (a+c)*(a.gcd b * b.gcd c) ≤ (a+b)*(b+c)*a.gcd c)

lemma pair_log_two31 {a b:ℕ} (ha : 0 < a) (hb : 0 < b) : Real.log 2 ≤ h31 a b := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  unfold h31
  refine Real.log_le_log (by norm_num) ((le_div_iff₀ (by exact_mod_cast hg)).2 ?_)
  exact_mod_cast (by have := Nat.gcd_le_left b ha; have := Nat.gcd_le_right a hb; omega : 2*(a.gcd b) ≤ a+b)

/-- Two pivots cover all points at least half the diameter away. -/
lemma diameter_h31 {A : Finset ℕ} (hpos : ∀a∈A, 0 < a) (hsize : 1 < A.card) :
    ∃ D : ℝ, Real.log 2 ≤ D ∧
    (∀ a∈A,∀ b∈A,h31 a b ≤ D) ∧
    ∃ P : Finset ℕ, P ⊆ A ∧ P.card ≤ 2 ∧ ∀ b∈A, ∃ a∈P, a ≠ b ∧ D ≤ 2*h31 a b := by
  classical
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hsize
  obtain ⟨⟨u,v⟩,hmem,hmax⟩ := A.offDiag.exists_max_image (fun z => h31 z.1 z.2)
    ⟨(x,y), Finset.mem_offDiag.mpr ⟨hx,hy,hne⟩⟩
  obtain ⟨hu,hv,huv⟩ := Finset.mem_offDiag.mp hmem
  have huv2 := pair_log_two31 (hpos _ hu) (hpos _ hv)
  have hmax' (a) (ha:a∈A) (b) (hb:b∈A) : h31 a b ≤ h31 u v := by
    by_cases h : a = b
    · simpa only [h,self_h31 _ (hpos _ hb)] using huv2
    · exact hmax (a,b) (Finset.mem_offDiag.mpr ⟨ha,hb,h⟩)
  refine ⟨h31 u v,huv2,hmax',{u,v},?_,by simp [huv],?_⟩
  · intro a ha; simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl <;> assumption
  · intro a ha
    have hposuv := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le huv2
    by_cases hua : u = a
    · refine ⟨v, by simp, ?_, ?_⟩
      · exact hua ▸ huv.symm
      · rw [← hua, sym_h31 v u]; linarith
    by_cases hva : v = a
    · exact ⟨u,by simp,hua,by rw [←hva]; linarith⟩
    have tri := triangle_h31 (hpos _ hu) (hpos _ ha) (hpos _ hv)
    rw [sym_h31 a v] at tri
    by_cases h : h31 u v ≤ 2*h31 u a
    · exact ⟨u,by simp,hua,h⟩
    · exact ⟨v,by simp,hva,by linarith⟩

end Erdos126
