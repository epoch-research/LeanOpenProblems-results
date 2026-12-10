import Submission.Proof.PrimeTable15
import Submission.Proof.MertensLo10

/-! Actual 500-shelf square-root/polylog boundary bank. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.PrimeBank15
open Finset Filter Erdos970.CostPoly15 Erdos970.ShelfGrid15 Erdos970.PrimeTable15 Erdos970.Mertens10
open scoped Topology Classical
noncomputable section

def exponent (j : ℕ) : ℝ := 1+(j:ℝ)/J

def edge (w : ℝ) (j : ℕ) := w^(exponent j)

def shell (w : ℝ) (j : ℕ) := primeBand (edge w (j-1)) (edge w j)

def stride (w : ℝ) := ⌊w^2⌋₊+1

def g (w : ℝ) := lift (stride w) (shell w) (fun p ↦ (p:ℝ)⁻¹)

@[simp] theorem exp_zero : exponent 0 = 1 := by simp [exponent]
@[simp] theorem exp_max : exponent J = 2 := by norm_num [exponent,J]
@[simp] theorem edge_start (w:ℝ) : edge w 0 = w := by simp [edge]
@[simp] theorem edge_last (w:ℝ) : edge w J = w^2 := by simp [edge]

theorem exp_pos (j:ℕ) : 0<exponent j := by unfold exponent; positivity

theorem edge_mono (w:ℝ) (hw : 1≤w) : Monotone (edge w) := by
  intro a b h; apply Real.rpow_le_rpow_of_exponent_le hw; unfold exponent; gcongr

theorem shell_prime (w:ℝ) (j p : ℕ) (hp : p∈shell w j) : p.Prime := (mem_filter.mp hp).2

theorem shell_range (w:ℝ) (hw : 1≤w) (j : ℕ) (hj : j<J) : shell w (j+1)⊆range (stride w) := by
  intro p hp; apply mem_range.mpr; unfold stride
  have h := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have h' := Nat.floor_mono (edge_mono w hw (show j+1 ≤ J by omega)); rw [edge_last] at h'; omega

theorem shell_disjoint (w:ℝ) (hw : 1≤w) {a b:ℕ} (hab : a≠b) : Disjoint (shell w (a+1)) (shell w (b+1)) := by
  wlog hh : a < b generalizing a b
  · exact (this (Ne.symm hab) (by omega)).symm
  apply disjoint_left.mpr; intro p ha hb
  have h1 := (mem_Ioc.mp (mem_filter.mp ha).1).2
  have h2 := (mem_Ioc.mp (mem_filter.mp hb).1).1
  simp only [Nat.add_sub_cancel] at h2
  have := Nat.floor_mono (edge_mono w hw (show a+1≤b by omega)); omega

private theorem join (a b c : ℝ) (hab : a≤b) (hbc : b≤c) :
    Disjoint (primeBand a b) (primeBand b c) ∧ primeBand a b ∪ primeBand b c = primeBand a c := by
  have hs := Nat.floor_mono hab; have ht := Nat.floor_mono hbc
  constructor
  · apply disjoint_left.mpr; intro p h1 h2; have := (mem_Ioc.mp (mem_filter.mp h1).1).2
    have := (mem_Ioc.mp (mem_filter.mp h2).1).1; omega
  · ext p; by_cases hp : p.Prime
    · simp only [primeBand,mem_union,mem_filter,mem_Ioc,hp,and_true]; omega
    · simp [primeBand,hp]

/-- Exact union for every prefix, not merely containment in the test interval. -/
theorem shell_union (w:ℝ) (hw : 1≤w) (n:ℕ) : (range n).biUnion (fun j ↦ shell w (j+1)) = primeBand w (edge w n) := by
  induction n with
  | zero => simp [primeBand]
  | succ n ih =>
    rw [range_add_one,biUnion_insert,ih,shell,Nat.add_sub_cancel,union_comm, (join _ _ _ (by simpa using edge_mono w hw (Nat.zero_le n)) (edge_mono w hw (Nat.le_succ n))).2]

theorem shell_sum (w:ℝ) (hw : 1≤w) (n:ℕ) (f : ℕ→ℝ) :
    (∑ j∈range n,∑ p∈shell w (j+1), f p) = ∑ p∈primeBand w (edge w n), f p := by
  rw [←shell_union w hw n, sum_biUnion (fun _ _ _ _ hh ↦ shell_disjoint w hw hh)]

theorem shell_prod (w:ℝ) (hw : 1≤w) (n:ℕ) (f : ℕ→ℝ) :
    (∏ j∈range n,∏ p∈shell w (j+1), f p) = ∏ p∈primeBand w (edge w n), f p := by
  rw [←shell_union w hw n, prod_biUnion (fun _ _ _ _ hh ↦ shell_disjoint w hw hh)]

/-- For every strictly positive fixed exponent, actual prime reciprocal shelf mass,
with no upper/lower mass assumption and no nonconstructive choice of phases. -/
theorem power_mass (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    Tendsto (fun w:ℝ ↦ ∑ p∈primeBand (w^a) (w^b), (p:ℝ)⁻¹) atTop (𝓝 (Real.log (b/a))) := by
  obtain ⟨C,hC,h⟩ := full_prime_sum_inv_real
  apply Metric.tendsto_nhds.mpr; intro ε he
  have hsmall := (Tendsto.const_mul_atTop ha Real.tendsto_log_atTop).const_div_atTop C
  filter_upwards [(tendsto_rpow_atTop ha).eventually_ge_atTop 4,eventually_gt_atTop (1:ℝ),hsmall.eventually_lt_const he] with w hw hw1 hε
  have hL := h hw (Real.rpow_le_rpow_of_exponent_le hw1.le hab)
  have hz := (Real.log_pos hw1).ne'
  simp only [Real.log_rpow (by linarith : 0<w),Real.log_mul (ha.trans_le hab).ne' hz,Real.log_mul ha.ne' hz,add_sub_add_right_eq_sub] at hL
  rw [Real.dist_eq,Real.log_div (ha.trans_le hab).ne' ha.ne']; exact hL.trans_lt hε

/-- Strict slack in each grid shelf, both sides. -/
private theorem log_cell (a : ℕ) :
    1/(lowerCell (a+1):ℝ) < Real.log (exponent (a+1)/exponent a) ∧
    Real.log (exponent (a+1)/exponent a) < 1/(parM (a+1):ℝ) := by
  let x : ℝ := (J:ℝ)+a
  have hx : 2<x := by dsimp [x,J]; linarith [show 0 ≤ (a:ℝ) by positivity]
  have hx0 : 0<x := by linarith
  have hx1 : 0<x+1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx1 hx0)
  have l := Real.log_le_sub_one_of_pos (div_pos hx0 hx1)
  rw [Real.log_div hx0.ne' hx1.ne'] at l
  rw [Real.log_div hx1.ne' hx0.ne'] at h
  have eq : exponent (a+1)/exponent a=(x+1)/x := by dsimp [x,exponent,J]; push_cast; field_simp; ring
  have ea : (lowerCell (a+1):ℝ) = x+2 := by dsimp [lowerCell,x]; push_cast; ring
  have eb : (parM (a+1):ℝ) = x-1 := by
    dsimp [parM,x]; rw [Nat.cast_sub (by dsimp [J]; omega)]; push_cast; ring
  rw [eq,ea,eb,Real.log_div hx1.ne' hx0.ne']
  have h1 : (x+1)/x-1=1/x := by field_simp; ring
  have h2 : x/(x+1)-1= -(1/(x+1)) := by field_simp; ring
  rw [h1] at h; rw [h2] at l
  constructor
  · have := one_div_lt_one_div_of_lt hx1 (by linarith : x+1<x+2); linarith
  · have := one_div_lt_one_div_of_lt (by linarith : 0<x-1) (by linarith : x-1<x); linarith

/-- Genuine 500-bin power-band mass bounds simultaneously as w→∞. -/
theorem eventual_cells : ∀ᶠ w:ℝ in atTop, ∀ j∈Icc 1 J,
    1/(lowerCell j:ℝ)≤ (∑ p∈shell w j,(p:ℝ)⁻¹) ∧ (∑ p∈shell w j,(p:ℝ)⁻¹) ≤ 1/(parM j:ℝ) := by
  apply (Finset.eventually_all _).mpr; intro j hj; cases j with
  | zero => simp at hj
  | succ a =>
    have h := power_mass (exponent a) (exponent (a+1)) (exp_pos _) (by unfold exponent; gcongr; omega)
    obtain ⟨hl,hu⟩ := log_cell a
    filter_upwards [h.eventually_const_lt hl,h.eventually_lt_const hu] with w h1 h2
    exact ⟨h1.le,h2.le⟩

/-- The model survives with density one half on the tested medium shelves. -/
theorem half_product : Tendsto (fun w : ℝ ↦ ∏ i∈range (stride w*J), (1-g w i)) atTop (𝓝 (1/2)) := by
  obtain ⟨C,hC,h⟩ := volume_sandwich
  have ht := Real.tendsto_log_atTop.const_div_atTop C
  have ht' := Real.tendsto_log_atTop.const_div_atTop (-C)
  have hup : Tendsto (fun w:ℝ ↦ Real.exp (C/Real.log w) / 2) atTop (𝓝 (1/2)) := by simpa using (Real.continuous_exp.continuousAt.tendsto.comp ht).div_const 2
  have hlo : Tendsto (fun w:ℝ ↦ Real.exp (-C/Real.log w) / 2) atTop (𝓝 (1/2)) := by simpa using (Real.continuous_exp.continuousAt.tendsto.comp ht').div_const 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
  all_goals
    filter_upwards [eventually_ge_atTop (4:ℝ)] with w hw
    have hw1 : 1≤w := by linarith
    rw [show (∏ i∈range (stride w*J), (1-g w i)) = ∏ p∈primeBand w (w^2), (1-(p:ℝ)⁻¹) by
      unfold g; rw [full_prod _ (by unfold stride; omega) _ _ _ (shell_range w hw1),shell_prod _ hw1,edge_last]]
    have hh := h hw (show w≤w^2 by nlinarith)
    dsimp only at hh
    rw [Real.log_pow] at hh
    have hl := (Real.log_pos (by linarith : 1<w)).ne'
    field_simp [hl] at hh ⊢; linarith

/-- Actual, unconditional budget-width estimates on primes in (w,w²] for all
sufficiently large real w. T may depend on w: no moment uniformity assumed. -/
theorem actual_grid : ∀ᶠ w:ℝ in atTop, ∀ T:ℕ, J+1≤T →
    (∑ t∈range T, (t+1:ℝ)*W (cost (stride w)) (g w) (stride w*J) t)/J^2 ≤ 0.758 ∧
    (∑ t∈range T, Real.exp (2/(J:ℝ)*t)*W (cost (stride w)) (g w) (stride w*J) t)/J ≤ 15 := by
  have h2 := power_mass 1 2 (by norm_num) (by norm_num)
  have h : ∀ᶠ w:ℝ in atTop, (∑ p∈primeBand w (w^2),(p:ℝ)⁻¹) < 1 := by
    simpa using h2.eventually_lt_const (show Real.log (2/1:ℝ)<1 by rw [div_one]; linarith [Real.log_two_lt_d9])
  filter_upwards [eventual_cells,h,eventually_ge_atTop (1:ℝ)] with w hm hsum hw T hT
  apply true_grid (stride w) (by unfold stride; omega) (shell w) (shell_range w hw) (shell_prime w) T hT
    (fun j hj ↦ (hm j hj).1) (fun j hj ↦ (hm j hj).2)
  rw [shell_sum w hw,edge_last]; exact hsum.le

/-- The rounded cost of a genuine prime, directly on p, independent of artificial indexing. -/
def primeCost (w : ℝ) (p : ℕ) := if h : ∃ a, p∈shell w (a+1) then Nat.find h + 2 else 0

theorem primeCost_eq (w : ℝ) (hw : 1≤w) (p a : ℕ) (hp : p∈shell w (a+1)) : primeCost w p = a+2 := by
  have h : ∃ n, p∈shell w (n+1) := ⟨a,hp⟩
  rw [primeCost,dif_pos h]
  have he : Nat.find h = a := by by_contra hn; exact disjoint_left.mp (shell_disjoint w hw hn) (Nat.find_spec h) hp
  rw [he]

private theorem hist_map (P : Finset ℕ) (f a b : ℕ→ℕ) (hf : Set.InjOn f P) (hb : ∀ i∈P,b (f i)=a i)
    (x y : ℕ→ℝ) (hy : ∀ i∈P,y (f i)=x i) (l : List ℕ) :
    hist a P x l = hist b (P.image f) y l := by
  classical
  have hk (S : Finset ℕ) (hS : S⊆P) : key b (S.image f)=key a S := by
    unfold key; rw [image_val_of_injOn (hf.mono hS), Multiset.map_map]
    apply congrArg (fun z : Multiset ℕ ↦ z.sort (·≥·)); exact Multiset.map_congr rfl (fun i hi ↦ hb _ (hS hi))
  have inj' {S S' : Finset ℕ} (hh : S⊆P) (hh' : S'⊆P) (he : S.image f=S'.image f) : S⊆S' := by
    intro i hi; have := mem_image_of_mem f hi; rw [he] at this
    obtain ⟨j,hj,he⟩ := mem_image.mp this; rwa [←hf (hh' hj) (hh hi) he]
  apply sum_bij (fun S _ ↦ S.image f)
  · intro S hS; obtain ⟨hs,hk'⟩ := mem_filter.mp hS; have h := mem_powerset.mp hs
    exact mem_filter.mpr ⟨mem_powerset.mpr (image_mono _ h),(hk _ h).trans hk'⟩
  · intro A hA B hB he; have ha := mem_powerset.mp (mem_filter.mp hA).1; have hb := mem_powerset.mp (mem_filter.mp hB).1
    exact Subset.antisymm (inj' ha hb he) (inj' hb ha he.symm)
  · intro T hT; obtain ⟨hsub,hkey⟩ := mem_filter.mp hT
    let S := P.filter (fun i ↦ f i∈T)
    have he : S.image f=T := by
      ext i; constructor
      · intro h; obtain ⟨j,hj,rfl⟩ := mem_image.mp h; exact (mem_filter.mp hj).2
      · intro h; obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_powerset.mp hsub h); exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,h⟩,rfl⟩
    have hsub' : S⊆P := filter_subset _ _
    exact ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hsub',by rw [←hk S hsub',he];exact hkey⟩,he⟩
  · intro S hs; have h := mem_powerset.mp (mem_filter.mp hs).1
    rw [prod_image (hf.mono h)]; apply prod_congr rfl; intro i hi; exact (hy i (h hi)).symm

/-- Grouped true-prime histogram. The finite-word normalization and the resulting
rare-start query have exactly the same prime weights as the original sieve. -/
theorem prime_hist (w : ℝ) (hw : 1≤w) (f : ℕ→ℝ) (l : List ℕ) :
    hist (cost (stride w)) (active (stride w) (shell w) J) (lift (stride w) (shell w) f) l =
    hist (primeCost w) (primeBand w (w^2)) f l := by
  have hB : 0<stride w := by unfold stride; omega
  have himg := union_image (stride w) hB (shell w) J (shell_range w hw); rw [shell_union w hw,edge_last] at himg
  rw [←himg]; apply hist_map _ _ _ _ (union_inj _ hB _ _ (fun _ _ _ _ hh ↦ shell_disjoint w hw hh))
  · intro i hi; exact primeCost_eq _ hw _ _ (mem_filter.mp hi).2
  · intro i hi; simp [lift,(mem_filter.mp hi).2]

theorem prime_product (w : ℝ) (hw : 1≤w) (f : ℕ→ℝ) :
    (∏ i∈range (stride w*J), (1-lift (stride w) (shell w) f i)) = ∏ p∈primeBand w (w^2), (1-f p) := by
  rw [full_prod _ (by unfold stride; omega) _ _ _ (shell_range w hw),shell_prod _ hw,edge_last]

/-- Concrete actual prime test: the empirical survival count either lies within its
budgeted model width (certified unconditionally in `actual_grid`) plus tolerance,
or a *genuine* nonempty additive-cost profile of medium primes deviates. -/
theorem prime_witness {α : Type*} (w : ℝ) (hw : 1≤w) (I : Finset α) (v : α→ℝ) (hv : ∀ j∈I,0≤v j)
    (x : α→ℕ→ℝ) (hx : ∀ j∈I,∀ p,0≤x j p ∧ x j p≤1) (t T : ℕ) (ht : t≤T) (ε : ℝ) (he : 0≤ε)
    (H : (∑j∈I,v j)*W (cost (stride w)) (g w) (stride w*J) t + (words T T).card*ε <
      |(∑ j∈I,v j * ∏ p∈primeBand w (w^2), (1-x j p)) - (∑ j∈I,v j)*∏ p∈primeBand w (w^2),(1-(p:ℝ)⁻¹)|) :
    ∃ l∈words T T, l≠[] ∧ l.sum≤t ∧ ε < |total I v x (primeCost w) (primeBand w (w^2)) l -
      (∑ j∈I,v j)*hist (primeCost w) (primeBand w (w^2)) (fun p ↦ (p:ℝ)⁻¹) l| := by
  let X := fun j ↦ lift (stride w) (shell w) (x j)
  let B := stride w; let S := shell w
  have hB : 0<B := by dsimp [B,stride]; omega
  have hprob : ∀ j∈I, ∀ i,0≤X j i ∧ X j i≤1 := by intro j hj; exact prob_lift _ _ _ (fun _ _ _ ↦ hx _ hj _)
  have hP : active B S J ⊆ range (B*J) := filter_subset _ _
  have hg : ∀ i,0≤g w i ∧ g w i≤1 := by
    apply prob_lift; intro j p hp; obtain h := (shell_prime w j p hp).one_lt
    exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast (show 1≤p by omega))⟩
  have hh : (∑j∈I,v j)*W (cost B) (g w) (B*J) t + (words T T).card*ε <
      |(∑ j∈I,v j * ∏ i∈range (B*J), (1-X j i)) - (∑ j∈I,v j)*∏ i∈range (B*J),(1-g w i)| := by
    dsimp only [B,X,g]; simpa only [g,prime_product w hw] using H
  obtain ⟨l,hl,h0,hs,hL⟩ := row_or_pattern I v hv X hprob (cost B) (mono_cost B) (n:=B*J) (Nat.mul_pos hB (by decide))
    (active B S J) hP (active_pred _ hB _ _ (fun j p h ↦ (shell_prime w j p h).pos))
    (fun i _ ↦ Nat.succ_pos (i/B+1)) (fun j _ ↦ non_active B S (x j) J) (g w) hg (non_active B S _ J) t T ht ε he hh
  refine ⟨l,hl,h0,hs,?_⟩; dsimp only [total,X,g,B,S] at hL; simpa only [total,prime_hist w hw] using hL

#print axioms actual_grid
#print axioms prime_witness
#print axioms half_product
end
end Erdos970.PrimeBank15
