import Submission.Proof.Box21

/-! # Summing anomalous pair mass without density losses in depth or gcd -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


set_option maxHeartbeats 1100000
noncomputable section
open Finset
open scoped BigOperators Classical
namespace Erdos970.Box21

def harm (S : Finset ℕ) : ℝ := ∑ n∈S, 1/(n:ℝ)

def armPrice (P : ℕ → Prop) (i : ℕ) : ℝ := (arm P i).card/(2:ℝ)^i

def span (R J : ℕ) (P : ℕ → Prop) : Finset ℕ := ((Ioc (R/(2^J*2)) (2*R)).filter P)

lemma harm_nonneg (S : Finset ℕ) : 0 ≤ harm S := sum_nonneg (fun _ _ => by positivity)

lemma arm_log {a i P} (h : a∈arm P i) : Nat.log 2 a = i := by
  obtain ⟨⟨ha,hb⟩,_⟩ := and_congr_left' mem_Ico |>.mp (mem_filter.mp h)
  exact Nat.log_eq_of_pow_le_of_lt_pow ha (by simpa [pow_succ'] using hb)

lemma arm_in_span {R J : ℕ} (hR : 0<R) (P : ℕ → Prop) {i} (hi : i∈inds R J) :
    arm P i ⊆ (span R J P).filter (fun n => Nat.log 2 n = i) := by
  intro a ha; obtain ⟨hd,hp⟩ := mem_filter.mp ha; obtain ⟨h1,h2⟩ := mem_Ico.mp hd
  obtain ⟨h3,h4⟩ := loc hi
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨((Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rwa [mul_comm])).trans_le h1, h2.le.trans (Nat.mul_le_mul_left _ (h3.trans (Nat.pow_log_le_self _ hR.ne')))⟩, hp⟩,
    arm_log ha⟩

lemma price_le (P : ℕ → Prop) (i : ℕ) : armPrice P i ≤ ∑ n∈arm P i, 2/(n:ℝ) := by
  calc
    _ = ∑ _n∈arm P i, 1/(2:ℝ)^i := by simp [armPrice,div_eq_mul_inv]
    _ ≤ _ := sum_le_sum (fun n hn => by
      obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hn).1
      have hn' : 0<n := (by positivity : 0<2^i).trans_le h1
      exact (div_le_div_iff₀ (by positivity) (by exact_mod_cast hn')).mpr (by simp only [one_mul]; exact_mod_cast h2.le))

lemma span_price {R J : ℕ} (hR : 0<R) (P : ℕ → Prop) :
    (∑ i∈inds R J, armPrice P i) ≤ 2*harm (span R J P) := by
  calc
    _ ≤ ∑ i∈inds R J, ∑ n∈(span R J P).filter (fun n => Nat.log 2 n = i), 2/(n:ℝ) := by
      exact sum_le_sum (fun i hi => (price_le _ _).trans (sum_le_sum_of_subset_of_nonneg
        (arm_in_span hR _ hi) (fun _ _ _ => by positivity)))
    _ ≤ ∑ n∈span R J P, 2/(n:ℝ) := sum_fiberwise_le_sum_of_sum_fiber_nonneg (fun _ _ => sum_nonneg (fun _ _ => by positivity))
    _ = _ := by unfold harm; rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)

lemma Window.cell_mass {B R J P} (H : Window B R J P) {t : Key} (ht : t ∈ keys R J P)
    (f : Pair → ℝ) {A α : ℝ} (hA : 0 ≤ A) (hf : ∀ x∈B, f x ≤ A/(x.1.lcm x.2 : ℝ))
    (hthin : ((edges B t).card : ℝ) ≤ α*(arm P t.2.1).card*(arm P t.2.2).card) :
    (∑ x∈box B t, f x) ≤ (α*A) * (1/(t.1:ℝ)) * (armPrice P t.2.1 * armPrice P t.2.2) := by
  have hg : 0<t.1 := (mem_Icc.mp (mem_filter.mp (mem_product.mp ht).1).1).1
  have hpos : 0<(t.1:ℝ)*2^t.2.1*2^t.2.2 := by positivity
  calc
    _ ≤ ∑ _x∈box B t, A/((t.1:ℝ)*2^t.2.1*2^t.2.2) := by
      apply sum_le_sum; intro x hx; obtain ⟨hx,he⟩ := mem_box.mp hx
      apply (hf x hx).trans; apply div_le_div_of_nonneg_left hA hpos
      norm_cast; rw [←he,lcm_eq (H.compact hx).1]
      obtain ⟨_,_,ha,_,_,hb,_,_⟩ := H.compact hx
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ ha.ne')) (Nat.pow_log_le_self _ hb.ne')
    _ = (edges B t).card * (A/((t.1:ℝ)*2^t.2.1*2^t.2.2)) := by rw [card_edges]; simp
    _ ≤ (α*(arm P t.2.1).card*(arm P t.2.2).card) * (A/((t.1:ℝ)*2^t.2.1*2^t.2.2)) := by gcongr
    _ = _ := by unfold armPrice; ring

/-- Degree-weighted density losses exactly cost a bounded reciprocal
gcd sum and the square of a bounded reciprocal natural-arm sum. -/
theorem Window.mass {B R J P} (H : Window B R J P) (hP : Hereditary P) (hR : 0<R)
    (f : Pair → ℝ) {A α : ℝ} (hA : 0 ≤ A) (hα : 0 ≤ α) (hf : ∀ x∈B, f x ≤ A/(x.1.lcm x.2 : ℝ))
    (hthin : ∀ t∈keys R J P, ((edges B t).card : ℝ) ≤ α*(arm P t.2.1).card*(arm P t.2.2).card) :
    ∑ x∈B, f x ≤ α*A*harm (gcds J P) * (2*harm (span R J P))^2 := by
  calc
    _ = ∑ t∈keys R J P, ∑ x∈box B t, f x := (sum_fiberwise_of_maps_to (fun _ h => H.key_mem hP h) f).symm
    _ ≤ ∑ t∈keys R J P, (α*A) * (1/(t.1:ℝ)) * (armPrice P t.2.1 * armPrice P t.2.2) :=
      sum_le_sum (fun t ht => H.cell_mass ht f hA hf (hthin t ht))
    _ = α*A*harm (gcds J P)*(∑ i∈inds R J, armPrice P i)^2 := by
      unfold keys harm; rw [sum_product,mul_sum, sum_mul]
      apply sum_congr rfl; intro g _
      dsimp only
      rw [←mul_sum,sum_product,pow_two,sum_mul]
      apply congrArg; apply sum_congr rfl; intro i _; rw [mul_sum]
    _ ≤ _ := by
      have h := span_price (J:=J) hR P
      have ha : 0 ≤ ∑ i∈inds R J,armPrice P i := sum_nonneg (fun _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
      have hg := harm_nonneg (gcds J P)
      gcongr

structure Dense (B : Finset Pair) (R J : ℕ) (P : ℕ→Prop) (α : ℝ) (t : Key) : Prop where
  index : t∈keys R J P
  density : α*(arm P t.2.1).card*(arm P t.2.2).card < (edges B t).card
  natural : edges B t ⊆ arm P t.2.1 ×ˢ arm P t.2.2
  true_pair : ∀ u∈edges B t, lift t.1 u∈B
  true_lcm : ∀ u∈edges B t, (lift t.1 u).1.lcm (lift t.1 u).2 = t.1*u.1*u.2
  reduced : ∀ u∈edges B t, u.1.Coprime u.2

/-- The output witnesses a fixed density of *original*, not projected
or marginal, anomalous pairs in two full natural populations. -/
theorem Window.extract {B R J P} (H : Window B R J P) (hP : Hereditary P) (hR : 0<R)
    (f : Pair → ℝ) {A α : ℝ} (hA : 0 ≤ A) (hα : 0 ≤ α) (hf : ∀ x∈B, f x ≤ A/(x.1.lcm x.2 : ℝ))
    (hsur : α*A*harm (gcds J P) * (2*harm (span R J P))^2 < ∑ x∈B, f x) :
    ∃ t, Dense B R J P α t := by
  have he : ∃ t∈keys R J P, α*(arm P t.2.1).card*(arm P t.2.2).card < (edges B t).card := by
    by_contra! hh
    exact not_lt_of_ge (H.mass hP hR f hA hα hf hh) hsur
  obtain ⟨t,ht,hb⟩ := he
  refine ⟨t,ht,hb,H.true_edges hP t, fun u hu => (mem_box.mp (edge_lift hu).1).1,?_,?_⟩
  · intro u hu; have ⟨hc,hr⟩ := edge_lift hu; have ⟨h₁,h₂⟩ := mem_box.mp hc
    rw [lcm_eq (H.compact h₁).1, show gr (lift t.1 u) = t.1 from congrArg Prod.fst h₂, hr]
  · intro u hu; have ⟨hc,hr⟩ := edge_lift hu
    exact hr ▸ coprime_parts (H.compact (mem_box.mp hc).1).1

end Erdos970.Box21
