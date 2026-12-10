import Submission.E713.FrameCount

/-! # Degree variance and capping the ordinary graph

Select at most `h` neighbors at each vertex and keep mutual selections. The
number of lost ordered edges is at most twice the total positive excess over
`h`. Thus one can use the *fixed* cap `⌈√m⌉`, rather than select a slowly
varying trimming threshold.
-/
namespace E713.Frame
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The second moment identity, including the diagonal among the missing pairs. -/
theorem moment_nat (lin : Linear G) :
    (missing G).card + ∑ v, G.degree v ^ 2 = Fintype.card V ^ 2 + ∑ v, G.degree v := by
  let J := univ.filter fun p : V × V => Joined G p.1 p.2
  let pairs (v : V) := (G.neighborFinset v).offDiag
  have eqJ : J = univ.biUnion pairs := by
    ext ⟨a,b⟩; constructor
    · intro hp; obtain ⟨ne,l,el,fl⟩ := (mem_filter.mp hp).2
      exact mem_biUnion.mpr ⟨l,mem_univ _,mem_offDiag.mpr ⟨(G.mem_neighborFinset _ _).mpr el.symm,(G.mem_neighborFinset _ _).mpr fl.symm,ne⟩⟩
    · intro hp; obtain ⟨l,_,e⟩ := mem_biUnion.mp hp
      obtain ⟨el,fl,ne⟩ := mem_offDiag.mp e
      exact mem_filter.mpr ⟨mem_univ _,ne,l,((G.mem_neighborFinset _ _).mp el).symm,((G.mem_neighborFinset _ _).mp fl).symm⟩
  have dis : ((univ : Finset V) : Set V).PairwiseDisjoint pairs := by
    intro x _ y _ ne; apply Finset.disjoint_left.mpr
    intro p hx hy
    obtain ⟨h₁,h₂,hn⟩ := mem_offDiag.mp hx; obtain ⟨h₃,h₄,_⟩ := mem_offDiag.mp hy
    exact (lin ((G.mem_neighborFinset _ _).mp h₁) ((G.mem_neighborFinset _ _).mp h₂) ((G.mem_neighborFinset _ _).mp h₃) ((G.mem_neighborFinset _ _).mp h₄)).elim ne hn
  have hJ : J.card + ∑ v, G.degree v = ∑ v, G.degree v ^ 2 := by
    rw [eqJ,card_biUnion dis, ← sum_add_distrib]
    apply sum_congr rfl; intro v _
    simp only [pairs,offDiag_card, card_neighborFinset_eq_degree, sq]
    exact Nat.sub_add_cancel (Nat.le_mul_self _)
  have hc := univ.card_filter_add_card_filter_not (fun p : V × V => Joined G p.1 p.2)
  change J.card + (missing G).card = _ at hc; simp only [card_univ,Fintype.card_prod] at hc
  rw [sq]; omega

abbrev mass (V : Type*) [Fintype V] : ℝ := (Fintype.card V : ℝ)
noncomputable def scale (V : Type*) [Fintype V] := Real.sqrt (mass V)
noncomputable def deficit := 2 - 2 * rate G + rate G / scale V
noncomputable def variance := ∑ v, ((G.degree v : ℝ) - scale V)^2

lemma scale_nonneg : 0 ≤ scale V := Real.sqrt_nonneg _
lemma scale_sq : (scale V)^2 = mass V := Real.sq_sqrt (Nat.cast_nonneg _)

theorem rate_degrees : rate G = (∑ v, (G.degree v : ℝ))/(mass V * scale V) := by
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]; simp only [Nat.cast_mul,Nat.cast_ofNat,rate,scale,mass]

theorem deficit_eq (lin : Linear G) (hm : 0 < mass V) :
    deficit G * (mass V)^2 = (missing G).card + variance G := by
  let m := mass V; let q := scale V
  have qpos : 0 < q := Real.sqrt_pos.mpr hm
  have hq : q^2 = m := scale_sq
  have hs : rate G * (m*q) = ∑ v, (G.degree v : ℝ) := by rw [rate_degrees]; exact div_mul_cancel₀ _ (mul_pos hm qpos).ne'
  have mt : ((missing G).card : ℝ) + ∑ v, (G.degree v : ℝ)^2 = m^2 + ∑ v, (G.degree v : ℝ) := by
    dsimp only [m,mass]; exact_mod_cast moment_nat G lin
  have hv : variance G = (∑ v, (G.degree v : ℝ)^2) - (∑ v, (G.degree v : ℝ)) * (2*q) + m*q^2 := by
    simp only [variance,q,sub_sq',mul_assoc]
    simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [hv]; change (2 - 2*rate G + rate G/q)*m^2 = _
  rw [← hs] at mt ⊢; rw [← hq] at mt ⊢
  field_simp [qpos.ne']; linear_combination -mt

theorem missing_frac_le (lin : Linear G) (hm : 0 < mass V) : ((missing G).card : ℝ)/(mass V)^2 ≤ deficit G := by
  apply (div_le_iff₀ (sq_pos_of_pos hm)).mpr
  rw [deficit_eq G lin hm]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

/-- Local selections of neighbors. Their sizes, not their ordering, matter. -/
private theorem keep_exists (h : ℕ) (v : V) : ∃ s ⊆ G.neighborFinset v, s.card = min (G.degree v) h :=
  exists_subset_card_eq (min_le_left _ _)
noncomputable def keep (h : ℕ) (v : V) := (keep_exists G h v).choose
private theorem keep_sub (h : ℕ) (v : V) : keep G h v ⊆ G.neighborFinset v := (keep_exists G h v).choose_spec.1
private theorem keep_card (h : ℕ) (v : V) : (keep G h v).card = min (G.degree v) h := (keep_exists G h v).choose_spec.2

noncomputable def trim (h : ℕ) : SimpleGraph V where
  Adj x y := y ∈ keep G h x ∧ x ∈ keep G h y
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨fun v e => G.irrefl ((G.mem_neighborFinset _ _).mp (keep_sub G h v e.1))⟩

lemma trim_le (h : ℕ) : trim G h ≤ G := fun x _ e => (G.mem_neighborFinset _ _).mp (keep_sub G h x e.1)
lemma trim_linear (lin : Linear G) (h : ℕ) : Linear (trim G h) := fun _ _ _ _ e₁ e₂ e₃ e₄ =>
  lin (trim_le G h e₁) (trim_le G h e₂) (trim_le G h e₃) (trim_le G h e₄)
lemma trim_free (hf : D.Free G) (h : ℕ) : D.Free (trim G h) := fun ⟨f⟩ => hf ⟨(Copy.ofLE _ _ (trim_le G h)).comp f⟩
lemma trim_cap (h : ℕ) : Capped (trim G h) h := by
  intro v
  calc
    (trim G h).degree v ≤ (keep G h v).card := card_le_card (fun w hw => (((trim G h).mem_neighborFinset v w).mp hw).1)
    _ = _ := keep_card G h v
    _ ≤ h := min_le_right _ _

theorem trim_cost (h : ℕ) : ∑ v, G.degree v ≤ (∑ v, (trim G h).degree v) + 2*∑ v, (G.degree v - h) := by
  let cut v := G.neighborFinset v \ keep G h v
  let rev (v : V) := univ.filter fun w => v ∈ cut w
  have size (v) : (cut v).card = G.degree v - h := by dsimp only [cut]; rw [card_sdiff_of_subset (keep_sub G h v),keep_card,card_neighborFinset_eq_degree]; omega
  have cost (v) : G.degree v ≤ (trim G h).degree v + (cut v).card + (rev v).card := by
    have sub : G.neighborFinset v ⊆ (trim G h).neighborFinset v ∪ cut v ∪ rev v := by
      intro w hw; by_cases k : w ∈ keep G h v
      · by_cases j : v ∈ keep G h w
        · exact mem_union_left _ (mem_union_left _ (((trim G h).mem_neighborFinset v w).mpr ⟨k,j⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hw).symm,j⟩⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hw,k⟩))
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have revsum : ∑ v, (cut v).card = ∑ v, (rev v).card := by
    simpa [bipartiteAbove,bipartiteBelow,rev] using sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := univ) (fun x y : V => y ∈ cut x)
  have tot := sum_le_sum (s := univ) (fun v _ => cost v)
  simp only [sum_add_distrib, ← revsum, size] at tot
  omega

/-- The normalized total excess above the cap is at most the square root of
 the second-moment deficit. -/
theorem excess_bound (lin : Linear G) (hm : 0 < mass V) {h : ℕ} (hh : scale V ≤ h) :
    ((∑ v, (G.degree v - h) : ℕ) : ℝ)/(mass V * scale V) ≤ Real.sqrt (deficit G) := by
  let q := scale V; let m := mass V
  have qp : 0 < q := Real.sqrt_pos.mpr hm
  have point (v : V) : ((G.degree v - h : ℕ) : ℝ) ≤ |(G.degree v : ℝ) - q| := by
    by_cases he : h ≤ G.degree v
    · rw [Nat.cast_sub he]; exact (sub_le_sub_left hh _).trans (le_abs_self _)
    · simp only [Nat.sub_eq_zero_of_le (by omega : G.degree v ≤ h),Nat.cast_zero,abs_nonneg]
  have loss_le : ((∑ v, (G.degree v - h) : ℕ) : ℝ) ≤ ∑ v, |(G.degree v : ℝ) - q| := by
    rw [Nat.cast_sum]; exact sum_le_sum (fun v _ => point v)
  have cs : (∑ v, |(G.degree v : ℝ) - q|)^2 ≤ m*variance G := by
    simpa only [card_univ,sq_abs,m,variance,q,mass] using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v => |(G.degree v : ℝ) - q|)
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,div_le_iff₀ (sq_pos_of_pos (mul_pos hm qp))]
  calc
    _ ≤ (∑ v, |(G.degree v : ℝ) - q|)^2 := by gcongr
    _ ≤ m*variance G := cs
    _ ≤ m*(deficit G * m^2) := by rw [deficit_eq G lin hm]; gcongr; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    _ = _ := by change _ = deficit G * (m*q)^2; rw [mul_pow,show q^2=m from scale_sq]; ring

theorem trim_rate_lower (lin : Linear G) (hm : 0 < mass V) {h : ℕ} (hh : scale V ≤ h) :
    rate G - 2 * Real.sqrt (deficit G) ≤ rate (trim G h) := by
  have qp : 0 < scale V := Real.sqrt_pos.mpr hm
  have c : (∑ v, (G.degree v : ℝ)) ≤ (∑ v, ((trim G h).degree v : ℝ)) + 2*((∑ v, (G.degree v - h) : ℕ) : ℝ) := by
    exact_mod_cast trim_cost G h
  have loss := div_le_div_of_nonneg_right c (mul_pos hm qp).le
  rw [add_div,mul_div_assoc, ← rate_degrees, ← rate_degrees] at loss
  linarith [excess_bound G lin hm hh]

theorem trim_rate_upper (h : ℕ) : rate (trim G h) ≤ rate G := by
  dsimp only [rate]
  gcongr
  exact trim_le G h

end E713.Frame
