import Submission.Proof.Reset15
import Submission.Proof.GroupCoef15

/-! Direct indexing of finite prime shelves, with a sentinel before each genuine prime
in a newly opened price level. Non-prime padding is zero and costs nothing. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.PrimeTable15
open Finset Erdos970.CostPoly15 Erdos970.ShelfGrid15

noncomputable section
/-- Block j=1..J occupies indices B*(j-1)..B*j. A prime p in that shelf sits at
B*(j-1)+p; its predecessor always has the same integer cost. -/
def cost (B i : ℕ) := i/B+2

def lift (B : ℕ) (S : ℕ→Finset ℕ) (f : ℕ→ℝ) (i : ℕ) := if i%B ∈ S (i/B+1) then f (i%B) else 0

def active (B : ℕ) (S : ℕ→Finset ℕ) (j : ℕ) := (range (B*j)).filter fun i ↦ i%B ∈ S (i/B+1)

theorem mono_cost (B : ℕ) : Monotone (cost B) := by
  intro i j h; exact Nat.add_le_add_right (Nat.div_le_div_right h) 2

theorem prob_lift (B : ℕ) (S : ℕ→Finset ℕ) (f : ℕ→ℝ) (hf : ∀ j, ∀ p∈S j, 0≤f p ∧ f p≤1) (i : ℕ) :
    0≤lift B S f i ∧ lift B S f i≤1 := by
  by_cases h : i%B∈S (i/B+1)
  · simpa [lift,h] using hf _ _ h
  · simp [lift,h]

theorem block_lift (B : ℕ) (hB : 0<B) (S : ℕ→Finset ℕ) (f : ℕ→ℝ) (j p : ℕ) (hp : p<B) :
    lift B S f (B*j+p) = if p∈S (j+1) then f p else 0 := by
  simp [lift,Nat.mul_add_div hB,Nat.mod_eq_of_lt hp,Nat.div_eq_of_lt hp]

theorem block_sum (B : ℕ) (hB : 0<B) (S : ℕ→Finset ℕ) (f : ℕ→ℝ) (j : ℕ) (hS : S (j+1)⊆range B) :
    ∑ p∈range B, lift B S f (B*j+p) = ∑ p∈S (j+1), f p := by
  have hP : (range B).filter (·∈S (j+1)) = S (j+1) := by ext p; simp only [mem_filter]; exact and_iff_right_of_imp (fun hp ↦ hS hp)
  conv_rhs => rw [←hP]
  rw [sum_filter]; apply sum_congr rfl; intro p hp; exact block_lift _ hB _ _ _ _ (mem_range.mp hp)

theorem block_prod (B : ℕ) (hB : 0<B) (S : ℕ→Finset ℕ) (f : ℕ→ℝ) (j : ℕ) (hS : S (j+1)⊆range B) :
    ∏ p∈range B, (1-lift B S f (B*j+p)) = ∏ p∈S (j+1),(1-f p) := by
  have hP : (range B).filter (·∈S (j+1)) = S (j+1) := by ext p; simp only [mem_filter]; exact and_iff_right_of_imp (fun hp ↦ hS hp)
  conv_rhs => rw [←hP]
  rw [prod_filter]; apply prod_congr rfl; intro p hp; rw [block_lift _ hB _ _ _ _ (mem_range.mp hp)]; split_ifs <;> simp

theorem full_sum (B : ℕ) (hB : 0<B) (S : ℕ→Finset ℕ) (f : ℕ→ℝ) (j : ℕ)
    (hS : ∀ j' < j, S (j'+1)⊆range B) :
    ∑ i∈range (B*j), lift B S f i = ∑ a∈range j,∑ p∈S (a+1),f p := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ,sum_range_add,sum_range_succ,ih (fun _ h ↦ hS _ (by omega)),block_sum _ hB _ _ _ (hS _ (by omega))]

theorem full_prod (B : ℕ) (hB : 0<B) (S : ℕ→Finset ℕ) (f : ℕ→ℝ) (j : ℕ)
    (hS : ∀ j' < j, S (j'+1)⊆range B) :
    ∏ i∈range (B*j), (1-lift B S f i) = ∏ a∈range j,∏ p∈S (a+1),(1-f p) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ,prod_range_add,prod_range_succ,ih (fun _ h ↦ hS _ (by omega)),block_prod _ hB _ _ _ (hS _ (by omega))]

theorem active_pred (B : ℕ) (hB : 0<B) (S : ℕ→Finset ℕ) (j : ℕ) (hp : ∀ b, ∀ p∈S b,0<p) :
    ∀ i ∈ active B S j, 0 < i ∧ cost B (i-1) = cost B i := by
  intro i hi
  obtain ⟨_,hm⟩ := mem_filter.mp hi
  have hpos := hp _ _ hm
  have h := Nat.mod_add_div' i B
  have lo : i/B*B < i := by omega
  have eq : (i-1)/B = i/B := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; have := Nat.lt_div_mul_add (a:=i) hB; omega)
  exact ⟨by omega, by simp [cost,eq]⟩

theorem non_active (B : ℕ) (S : ℕ→Finset ℕ) (f : ℕ→ℝ) (j : ℕ) :
    ∀ i<B*j, i∉active B S j → lift B S f i=0 := by
  intro i hi hn; have h : i%B∉S (i/B+1) := fun hh ↦ hn (mem_filter.mpr ⟨mem_range.mpr hi,hh⟩)
  simp [lift,h]

theorem union_image (B : ℕ) (hB : 0<B) (S : ℕ→Finset ℕ) (j : ℕ) (hS : ∀ j'<j,S (j'+1)⊆range B) :
    (active B S j).image (·%B) = (range j).biUnion (fun a ↦ S (a+1)) := by
  ext p; constructor
  · intro hp; obtain ⟨i,hi,rfl⟩ := mem_image.mp hp; obtain ⟨hb,ha⟩ := mem_filter.mp hi
    have hlt := (Nat.div_lt_iff_lt_mul hB).mpr (by simpa only [mul_comm] using mem_range.mp hb)
    exact mem_biUnion.mpr ⟨i/B,mem_range.mpr hlt,ha⟩
  · intro hp; obtain ⟨a,ha,hp⟩ := mem_biUnion.mp hp
    have hlt := mem_range.mp (hS _ (mem_range.mp ha) hp)
    have hi : B*a+p<B*j := by
      have he : B*(a+1)≤B*j := Nat.mul_le_mul_left B (mem_range.mp ha); rw [Nat.mul_succ] at he; omega
    exact mem_image.mpr ⟨B*a+p,mem_filter.mpr ⟨mem_range.mpr hi,by simpa [Nat.mul_add_mod,Nat.mul_add_div hB,Nat.div_eq_of_lt hlt,Nat.mod_eq_of_lt hlt]⟩,by simp [Nat.mod_eq_of_lt hlt]⟩

theorem union_inj (B : ℕ) (hB : 0<B) (S : ℕ→Finset ℕ) (j : ℕ)
    (hd : ∀ a<j,∀ b<j, a≠b → Disjoint (S (a+1)) (S (b+1))) :
    Set.InjOn (·%B) (active B S j : Set ℕ) := by
  intro i hi k hk he; change i%B=k%B at he
  obtain ⟨h1,h2⟩ := mem_filter.mp hi; obtain ⟨h3,h4⟩ := mem_filter.mp hk
  have hi' : i/B<j := (Nat.div_lt_iff_lt_mul hB).mpr (by simpa only [mul_comm] using mem_range.mp h1)
  have hk' : k/B<j := (Nat.div_lt_iff_lt_mul hB).mpr (by simpa only [mul_comm] using mem_range.mp h3)
  have hq : i/B=k/B := by by_contra hc; exact (disjoint_left.mp (hd _ hi' _ hk' hc)) (he ▸ h2) h4
  have h := Nat.mod_add_div' i B; rw [he,hq,Nat.mod_add_div'] at h; exact h.symm

/-- Grid width bound with arbitrary real prime/test statistics carried by true labels.
The only analytic hypotheses here concern unweighted ordinary reciprocal shelf masses. -/
theorem true_grid (B : ℕ) (hB : 0<B) (S : ℕ→Finset ℕ) (hs : ∀ j<J,S (j+1)⊆range B)
    (hprime : ∀ j,∀ p∈S j,p.Prime) (T : ℕ) (hT : J+1≤T)
    (hlo : ∀ j∈Icc 1 J,(1:ℝ)/lowerCell j ≤ ∑ p∈S j,(p:ℝ)⁻¹)
    (hhi : ∀ j∈Icc 1 J,(∑ p∈S j,(p:ℝ)⁻¹)≤1/(parM j:ℝ))
    (hfull : (∑ j∈range J,∑ p∈S (j+1),(p:ℝ)⁻¹)≤1) :
    let g := lift B S (fun p ↦ (p:ℝ)⁻¹)
    (∑ t∈range T, (t+1:ℝ)*W (cost B) g (B*J) t)/J^2 ≤ 0.758 ∧
      (∑ t∈range T, Real.exp (2/(J:ℝ)*t)*W (cost B) g (B*J) t)/J ≤ 15 := by
  dsimp only
  refine grid_mass (cost B) (mono_cost B) _ ?_ (fun j ↦ B*j) (by simp) (fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left h hB) ?_ T hT ?_ ?_ ?_
  · intro i; apply prob_lift; intro j p hp; have := (hprime j p hp).one_lt; constructor
    · positivity
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1≤p by omega))
  · rw [full_sum _ hB _ _ _ hs]; exact hfull
  · intro j hj i hi; obtain ⟨h1,h2⟩ := mem_Icc.mp hj; have he := mem_Ico.mp hi
    have ha : (j-1)*B ≤ i := by simpa only [mul_comm] using he.1
    have hb : i < (j-1+1)*B := by simpa [Nat.sub_add_cancel h1,mul_comm] using he.2
    dsimp [cost]; rw [Nat.div_eq_of_lt_le ha hb]; omega
  · intro j hj; obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    have ha : B*j-B*(j-1)=B := by rw [← Nat.mul_sub,Nat.sub_sub_self h1,Nat.mul_one]
    rw [ha,block_sum _ hB _ _ _ (hs (j-1) (by omega)),Nat.sub_add_cancel h1]; exact hhi _ hj
  · intro j hj; obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    have ha : B*j-B*(j-1)=B := by rw [← Nat.mul_sub,Nat.sub_sub_self h1,Nat.mul_one]
    rw [sum_Ico_eq_sum_range,ha,block_sum _ hB _ _ _ (hs (j-1) (by omega)),Nat.sub_add_cancel h1]; exact hlo _ hj

#print axioms union_image
#print axioms union_inj
#print axioms true_grid
end
end Erdos970.PrimeTable15
