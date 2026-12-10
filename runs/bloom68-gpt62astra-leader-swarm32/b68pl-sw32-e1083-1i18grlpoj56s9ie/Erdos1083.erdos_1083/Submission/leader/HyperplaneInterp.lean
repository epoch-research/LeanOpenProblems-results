import FormalConjecturesUtil

/-! # Greedy interpolation on finite point sets with dense linear sections

A subset which is not already small is assumed to have a proper lower-dimensional
linear section carrying at least one `B`th of the remaining points.  The points in that
section can be interpolated at the lower rank; the off-section points can be interpolated
successively after multiplying the correction by the linear equation. Thus logarithmically
many cuts, not the number of possible sections, control interpolation degree.
-/

namespace Erdos1083.HyperplaneInterp
open MvPolynomial Finset Classical
open scoped Finset

variable {k σ ι : Type*} [Field k]

/-- Interpolation of arbitrary (not necessarily characteristic) data. -/
def AllValues (z : ι → σ → k) (S : Finset ι) (D : ℕ) : Prop :=
  ∀ a : ι → k, ∃ f : MvPolynomial σ k, f.totalDegree ≤ D ∧ ∀ i ∈ S, eval (z i) f = a i

private theorem onepoint (a b : σ → k) : ∃ f : MvPolynomial σ k,
    f.totalDegree ≤ 1 ∧ eval a f = 1 ∧ (a ≠ b → eval b f = 0) := by
  by_cases h : a = b
  · exact ⟨1,by simp,by simp,fun hh => (hh h).elim⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  refine ⟨C (a j-b j)⁻¹ * (X j-C (b j)),?_ ,?_,?_⟩
  · refine (totalDegree_mul ..).trans ?_
    simpa only [totalDegree_C, zero_add, totalDegree_X] using totalDegree_sub_C_le (X (R:=k) j) (b j)
  · simp [sub_ne_zero.mpr hj]
  · simp

/-- A trivial small-section leaf costs at most one linear polynomial per data point. -/
theorem by_card (z : ι → σ → k) (S : Finset ι) (hinj : Set.InjOn z S) : AllValues z S #S := by
  classical
  choose f deg one sep using fun i j => onepoint (z i) (z j)
  let g (i : ι) := ∏ j ∈ S.erase i, f i j
  have hdeg (i) : (g i).totalDegree ≤ #S := calc
    _ ≤ ∑ j ∈ S.erase i, (f i j).totalDegree := totalDegree_finsetProd ..
    _ ≤ ∑ _j ∈ S.erase i, 1 := sum_le_sum (fun j _ => deg i j)
    _ ≤ _ := by simpa using card_le_card (erase_subset i S)
  have hone (i) : eval (z i) (g i) = 1 := by simp [g,one]
  have hzero (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hij : i ≠ j) : eval (z j) (g i) = 0 := by
    simp only [g, eval_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨hij.symm,hj⟩) (sep i j (fun he => hij (hinj hi hj he)))
  intro a
  refine ⟨∑ i ∈ S, C (a i)*g i, totalDegree_finsetSum_le (fun i _ => ?_),?_⟩
  · exact (totalDegree_mul ..).trans (by simpa using hdeg i)
  · intro x hx
    rw [map_sum,sum_eq_single x]
    · simp [hone]
    · intro y hy hne
      simp [hzero y hy x hx hne]
    · simp [hx]

/-- Upper bound on the number of dense removals at a fixed rank. -/
noncomputable def budget (B n : ℕ) : ℕ := if n=0 then 0 else ⌊(B:ℝ)*Real.log (n:ℝ)⌋₊ + 1

theorem budget_mono (B : ℕ) : Monotone (budget B) := by
  intro a b hab
  by_cases ha : a=0
  · simp [ha,budget]
  have hb : b≠0 := by omega
  simp only [budget,if_neg ha,if_neg hb,Nat.add_le_add_iff_right]
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha)
    (by exact_mod_cast hab)) (by positivity)

/-- One charged dense cut drops the integral logarithmic budget by at least one. -/
theorem budget_drop {B m h c : ℕ} (hm : 0 < m) (he : c + h = m) (hh : m ≤ B*h) :
    budget B c + 1 ≤ budget B m := by
  by_cases hc : c=0
  · simp [budget,hc,hm.ne']
  have hp : 0<(c:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  have hr := Real.log_le_sub_one_of_pos (div_pos hp hmp)
  rw [Real.log_div hp.ne' hmp.ne'] at hr
  have he' : (c:ℝ)+h=m := by exact_mod_cast he
  have hh' : (m:ℝ)≤B*h := by exact_mod_cast hh
  have hq : (B:ℝ)*((c:ℝ)/(m:ℝ)-1) ≤ -1 := by
    field_simp [hmp]
    nlinarith [congrArg ((B:ℝ)* ·) he']
  have H : (B:ℝ)*Real.log (c:ℝ)+1 ≤ (B:ℝ)*Real.log (m:ℝ) :=
    by linarith [mul_le_mul_of_nonneg_left hr (show (0:ℝ)≤B by positivity)]
  have hg := Nat.floor_mono H
  rw [Nat.floor_add_one (mul_nonneg (by positivity) (Real.log_natCast_nonneg c))] at hg
  simpa only [budget,if_neg hc,if_neg hm.ne',Nat.add_le_add_iff_right] using hg

/-- `height` may be any monotone rank, for example the linear span rank of the current
normalized directions. Dense section choices only have to work past the trivial leaf size. -/
theorem of_dense_sections (U : Finset ι) (z : ι → σ → k) (hinj : Set.InjOn z U)
    (height : Finset ι → ℕ) (hmono : Monotone height) (B M : ℕ)
    (hc : ∀ S ⊆ U, M < #S → ∃ ℓ : MvPolynomial σ k, ℓ.totalDegree ≤ 1 ∧
      #S ≤ B * #{i ∈ S | eval (z i) ℓ = 0} ∧
      height (S.filter fun i => eval (z i) ℓ = 0) < height S) :
    AllValues z U (M + (height U+1)*budget B #U) := by
  classical
  let L := budget B #U
  let cost (S : Finset ι) := M + height S*L + budget B #S
  have steps (S : Finset ι) (hS : S ⊆ U) : AllValues z S (cost S) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hsmall : #S≤M
      · intro a
        obtain ⟨f,hf,hv⟩ := by_card z S (hinj.mono hS) a
        exact ⟨f,hf.trans (by dsimp [cost]; omega),hv⟩
      obtain ⟨f,hf,hfrac,hheight⟩ := hc S hS (by omega)
      let T := S.filter fun i => eval (z i) f = 0
      let C := S.filter fun i => eval (z i) f ≠ 0
      have ht : T ⊂ S := (show T ⊆ S from filter_subset ..).lt_of_ne (fun hh => hheight.ne (congrArg height hh))
      have he : #T + #C = #S := card_filter_add_card_filter_not ..
      have hsm : 0<#S := by omega
      have hpos : 0 < #T := by
        change #S ≤ B * #T at hfrac
        by_contra! hn
        exact (Nat.not_le_of_lt hsm) (hfrac.trans_eq (by rw [Nat.eq_zero_of_le_zero hn,Nat.mul_zero]))
      have st : C ⊂ S := filter_ssubset.mpr (by
        obtain ⟨i,hi⟩ := card_pos.mp hpos
        exact ⟨i,(mem_filter.mp hi).1,not_not.mpr (mem_filter.mp hi).2⟩)
      have bt : budget B #T ≤ L := budget_mono B (card_le_card (ht.le.trans hS))
      have bC : budget B #C + 1 ≤ budget B #S := budget_drop (B := B) (h := #T) hsm (by omega) hfrac
      have tc : cost T ≤ cost S := by
        have hw := Nat.mul_le_mul_right L (show height T+1 ≤ height S from hheight)
        dsimp only [cost]
        nlinarith
      have cc : 1 + cost C ≤ cost S := by
        have hw := Nat.mul_le_mul_right L (hmono st.le)
        dsimp only [cost]
        omega
      intro a
      obtain ⟨g,hg,hgval⟩ := ih T ht (ht.le.trans hS) a
      obtain ⟨w,hw,hwval⟩ := ih C st (st.le.trans hS) (fun i => (a i-eval (z i) g)/eval (z i) f)
      refine ⟨g+f*w,(totalDegree_add ..).trans (max_le (hg.trans tc)
        ((totalDegree_mul ..).trans ((Nat.add_le_add hf hw).trans cc))),?_⟩
      intro i hi
      by_cases hfi : eval (z i) f = 0
      · rw [map_add,map_mul,hfi,zero_mul,add_zero,hgval _ (mem_filter.mpr ⟨hi,hfi⟩)]
      · rw [map_add,map_mul,hwval _ (mem_filter.mpr ⟨hi,hfi⟩)]
        field_simp
        ring
  simpa [cost,L,Nat.add_mul,add_assoc] using steps U (by rfl)

end Erdos1083.HyperplaneInterp
