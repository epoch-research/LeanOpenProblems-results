import Submission.D713Route
import Submission.D713RouteRim

/-! The finite routing and weak-edge estimates at an explicit power saving.
The multiplicative constants may depend on every fixed pattern parameter. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Route
open SimpleGraph Finset D713.Route.Core Filter
open scoped Classical
noncomputable section
variable {V Z : Type*} {G : SimpleGraph V} {l : Labels V Z}

abbrev gamma : ℝ := 1/1024

theorem exponent {h r : ℕ} (hh : h ≤ 8) (hr : 16384 ≤ r) : tau gamma r*h ≤ gamma := by
  have b := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ gamma) 1024
  have b' : (2:ℝ) ≤ (1+gamma)^1024 := by rw [show (1:ℝ)+(1024:ℕ)*gamma = 2 by norm_num [gamma]] at b; exact b
  have c := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) b' 16
  rw [← pow_mul] at c
  have d := c.trans (pow_le_pow_right₀ (by norm_num : 1 ≤ 1+gamma) (by simpa using hr : 1024*16 ≤ r))
  unfold tau; rw [inv_mul_eq_div,div_le_iff₀ (by positivity)]
  have h' : (h:ℝ) ≤ 8 := by exact_mod_cast hh
  have := mul_le_mul_of_nonneg_left d (by norm_num : 0 ≤ gamma); norm_num only [Nat.reducePow, one_div] at *; linarith

private theorem from_cap {g A N D : ℝ} (C : Core G g A N D) {q r h m : ℕ} (H : Local (G := G) l C.live q) (T : Finset V)
    (cross : ∀ x ∈ C.live, ∀ y ∈ row G C.live x, (x ∈ T ↔ y ∉ T))
    (hg : tau g r*h ≤ g) {b : ℝ} (hN : 1 ≤ N) (cap : b*N^g ≤ D)
    (big₁ : 16*A*(r*(q+1)*(q+1):ℕ) ≤ b)
    (big₂ : 2*(factor (r*(q+1)):ℝ)^h*(r*(r*(q+1))*(q+1):ℕ) ≤ baseMass A r*b)
    (big₃ : 4*A*(h*r*(m*(h*(r*(q+1))))*(q+1):ℕ) < (coeff g (eta A q r h) r)^h * eta A q r h * b) :
    Nonempty (Grid G l T r h m) := by
  let a := eta A q r h; let c := coeff g a r; let K : ℝ := (h*r*(m*(h*(r*(q+1))))*(q+1):ℕ)
  have hn := C.Npos; have ha : 0 < A := by linarith [C.Aone]
  have hb : 0 ≤ b := le_trans (by positivity) big₁
  have bd := (le_mul_of_one_le_right hb (Real.one_le_rpow hN C.gpos.le)).trans cap
  have h₁ := Real.rpow_le_rpow_of_exponent_le hN hg
  rw [Real.rpow_mul_natCast hn.le] at h₁
  have ap : 0 < a := by dsimp [a,eta,baseMass,factor]; positivity
  have cp : 0 < c := by dsimp [c,coeff]; have := growthConst_pos (g := g) r ap; positivity
  apply route_core C H T cross ((le_div_iff₀ (by positivity)).mpr (by linarith only [big₁,bd])) (big₂.trans (mul_le_mul_of_nonneg_left bd (pow_nonneg (by positivity) _)))
  change N^h*(K*N) < N/(4*A)*(c*N^(1-tau g r))^h*(a*D)
  have h₂ : 4*A*K*(N^(tau g r))^h < c^h*a*D :=
    (mul_lt_mul_of_pos_right big₃ (by positivity)).trans_le (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h₁ hb).trans cap) (by positivity))
  have h₃ : (N^(1-tau g r))^h*(N^(tau g r))^h = N^h := by rw [← mul_pow,← Real.rpow_add hn,sub_add_cancel,Real.rpow_one]
  rw [mul_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  rw [← h₃]; convert mul_lt_mul_of_pos_right h₂ (by positivity : 0 < N*(N^(1-tau g r))^h) using 1 <;> ring

theorem Local.restrict {G J : SimpleGraph V} {s t : Finset V} {q : ℕ} (H : Local (G := G) l s q) (hj : J ≤ G) (sub : t ⊆ s) :
    Local (G := J) l t q := by
  have row' x : row J t x ⊆ row G s x := fun _ h ↦ mem_filter.mpr ⟨sub (mem_filter.mp h).1,hj (mem_filter.mp h).2⟩
  exact ⟨fun x hx y hy ↦ H.size x (sub hx) y (row' x hy),fun x hx z ↦ (card_le_card (filter_subset_filter _ (row' x))).trans (H.freq x (sub hx) z)⟩

def Cross (G : SimpleGraph V) (T : Finset V) := ∀ x y, G.Adj x y → (x ∈ T ↔ y ∉ T)

/-- Order-uniform routing at exponent `1+1/1024`, stronger than the requested
large-order exponent `1+1/512`. `h` routers, `m` terminals. -/
theorem routing (q r h m : ℕ) (hh : h ≤ 8) (hr : 16384 ≤ r) : ∃ B : ℝ, 0 < B ∧
    ∀ {V Z : Type*} [Fintype V] (G : SimpleGraph V) (l : Labels V Z) (T : Finset V),
      Cross G T → Local (G := G) l univ q → 0 < Fintype.card V → B*(Fintype.card V:ℝ)^(1+gamma) ≤ G.edgeFinset.card →
      Nonempty (Grid G l T r h m) := by
  let A : ℝ := (8*(2:ℝ)^(1+gamma))^gamma⁻¹
  have hg : 0 < gamma := by norm_num
  have hA : 1 ≤ A := Real.one_le_rpow (by have := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (by norm_num : 0 ≤ 1+gamma); linarith) (by positivity)
  have hi := Real.rpow_inv_rpow (by positivity : 0 ≤ 8*(2:ℝ)^(1+gamma)) hg.ne'
  have ha : 0 < A := by linarith
  let a := eta A q r h; let c := coeff gamma a r
  have ap : 0 < a := by dsimp [a,eta,baseMass,factor]; positivity
  have cp : 0 < c := by dsimp [c,coeff]; have := growthConst_pos (g := gamma) r ap; positivity
  have bp : 0 < baseMass A r := by dsimp [baseMass]; positivity
  obtain ⟨B,h₀,h₁,h₂,h₃⟩ : ∃ B : ℝ, 0 < B ∧ 16*A*(r*(q+1)*(q+1):ℕ) ≤ B ∧
      2*(factor (r*(q+1)):ℝ)^h*(r*(r*(q+1))*(q+1):ℕ) ≤ baseMass A r*B ∧
      4*A*(h*r*(m*(h*(r*(q+1))))*(q+1):ℕ) < c^h*a*B := by
    obtain ⟨B,hB⟩ := exists_gt (max (max 0 (16*A*(r*(q+1)*(q+1):ℕ))) (max (2*(factor (r*(q+1)):ℝ)^h*(r*(r*(q+1))*(q+1):ℕ)/baseMass A r) (4*A*(h*r*(m*(h*(r*(q+1))))*(q+1):ℕ)/(c^h*a))))
    rw [max_lt_iff,max_lt_iff,max_lt_iff] at hB
    exact ⟨B,hB.1.1,hB.1.2.le,by simpa [mul_comm] using ((div_lt_iff₀ bp).mp hB.2.1).le,by simpa [mul_comm] using (div_lt_iff₀ (mul_pos (pow_pos cp h) ap)).mp hB.2.2⟩
  refine ⟨B,h₀,?_⟩; intro V Z inst G l T cross H pos edges
  have ec : cut G univ univ = 2*G.edgeFinset.card := by
    have eqn x : row G univ x = G.neighborFinset x := by ext; simp [row]
    simp [cut,eqn,G.sum_degrees_eq_twice_card_edges]
  have power : 0 < (Fintype.card V:ℝ)^(1+gamma) := Real.rpow_pos_of_pos (by exact_mod_cast pos) _
  have epos : 0 < G.edgeFinset.card := by exact_mod_cast (mul_pos h₀ power).trans_le edges
  obtain ⟨N,D,C,_,_,hd⟩ := extract_core G univ hg hA hi.ge (by omega : 0 < cut G univ univ)
  rw [ec,card_univ] at hd
  have hd' : B*N^gamma ≤ D := by
    apply le_trans _ hd; apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg C.Npos.le _)
    have lb := (le_div_iff₀ power).mpr edges
    have hdbl : (G.edgeFinset.card:ℝ) ≤ (2*G.edgeFinset.card:ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
    apply (lb.trans (div_le_div_of_nonneg_right hdbl power.le)).trans; exact le_mul_of_one_le_left (by positivity) hA
  have nn : C.live.Nonempty := by by_contra! he; have vv := C.volume; rw [he] at vv; simp [cut] at vv; linarith [div_pos (mul_pos C.Npos C.Dpos) (show 0 < 2*A by positivity)]
  exact from_cap C (H.restrict le_rfl (subset_univ _)) T (fun x _ y hy ↦ cross x y (mem_filter.mp hy).2) (exponent hh hr)
    ((show (1:ℝ) ≤ C.live.card by exact_mod_cast nn.card_pos).trans C.size) hd' h₁ h₂ h₃
end
end D713.Route
