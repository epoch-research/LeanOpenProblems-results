import Submission.R970.Mertens9

/-! # A rational finite-bin certificate for the physical Rosser pair step

All cutoff comparisons use the actual `log p`. The cumulative first Mertens
sum enters only via `Bins`. The potentials telescope across disjoint intervals;
there is no discretization error per generation. -/
namespace PhysicalRosser
open Finset Real
noncomputable section

def b (p : ℕ) : ℝ := log p
def wt (p : ℕ) : ℝ := 1 / (p:ℝ)
lemma wt_nn (p : ℕ) : 0 ≤ wt p := by unfold wt; positivity

/-- Shifted Mertens bin endpoints and their absolute errors. -/
structure Bins where
  R : ℕ
  E : ℝ
  u : ℕ → ℝ
  E1 : 1 ≤ E
  mono : Monotone u
  base : 36*E ≤ u R
  lower : ∀ n ≥ R, u n ≤ b n
  upper : ∀ n ≥ R, b n ≤ u n + E
  jump : ∀ p, p.Prime → u p - u (p-1) = b p * wt p

lemma exists_bins : Nonempty Bins := by
  obtain ⟨C,hC,h⟩ := JacobPoly.Mertens.log_mass_error
  let E := 2*C+1
  let u := fun n => JacobPoly.Mertens.logMass n - C
  obtain ⟨N,hN⟩ := exists_nat_ge (exp (36*E+2*C))
  let R := max N 1
  have hr : 0<R := (by decide : 0<1).trans_le (le_max_right ..)
  have hlog : 36*E+2*C ≤ b R := by
    rw [b, ← Real.exp_le_exp, Real.exp_log (Nat.cast_pos.mpr hr)]
    exact hN.trans (Nat.cast_le.mpr (le_max_left ..))
  refine ⟨⟨R,E,u,by dsimp [E]; linarith,?_,?_,?_,?_,?_⟩⟩
  · intro n m hnm
    apply sub_le_sub_right
    apply sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono hnm)
    intro i _ _; exact div_nonneg (log_natCast_nonneg _) (by positivity)
  · have := (abs_le.mp (h R hr)).1
    dsimp only [u,b] at *; linarith
  · intro n hn
    have := (abs_le.mp (h n (hr.trans_le hn))).2
    dsimp only [u,b]; linarith
  · intro n hn
    have := (abs_le.mp (h n (hr.trans_le hn))).1
    dsimp only [u,b,E]; linarith
  · intro p hp
    have ht : p-1+1=p := by have := hp.two_le; omega
    have hinc := Nat.primesLE_succ (p-1)
    rw [ht,if_pos hp] at hinc
    have hn : p ∉ (p-1).primesLE := fun hm => by have := Nat.le_of_mem_primesLE hm; omega
    simp only [u, JacobPoly.Mertens.logMass, hinc, sum_insert hn, b, wt]; ring

variable (B : Bins)
lemma Bins.Epos : 0 < B.E := by linarith [B.E1]
lemma Bins.ubase {n : ℕ} (hn : B.R ≤ n) : 36*B.E ≤ B.u n := B.base.trans (B.mono hn)
lemma Bins.upos {n : ℕ} (hn : B.R ≤ n) : 0 < B.u n := (by linarith [B.E1] : 0 < 36*B.E).trans_le (B.ubase hn)
lemma Bins.bbig {n : ℕ} (hn : B.R ≤ n) : 36 ≤ b n := by linarith [B.E1,B.ubase hn,B.lower n hn]

/-- Telescope an arbitrary sparse subset of ordered, possibly touching bins. -/
lemma pack {s : Finset ℕ} {lo hi w : ℕ → ℝ} {a k S : ℝ} {F : ℝ → ℝ}
    (hak : a ≤ k) (hkS : k ≤ S)
    (anti : ∀ {x y}, a ≤ x → x ≤ y → y ≤ S → F y ≤ F x)
    (ends : ∀ p∈s, a ≤ lo p ∧ lo p ≤ hi p ∧ hi p ≤ k)
    (sep : ∀ i∈s, ∀ j∈s, i<j → hi i ≤ lo j)
    (hw : ∀ p∈s, w p ≤ F (lo p) - F (hi p)) : ∑ p∈s, w p ≤ F a - F k := by
  induction s using Finset.induction_on_max generalizing k with
  | empty => simpa using sub_nonneg.mpr (anti le_rfl hak hkS)
  | insert p s hmax ih =>
    have hp := ends p (mem_insert_self ..)
    have hs (i) (hi : i∈s) := (Finset.mem_insert_of_mem hi : i ∈ insert p s)
    have H := ih hp.1 (hp.2.1.trans (hp.2.2.trans hkS))
      (fun i hi => ⟨(ends i (hs i hi)).1,(ends i (hs i hi)).2.1,
        sep i (hs i hi) p (mem_insert_self ..) (hmax i hi)⟩)
      (fun i hi j hj hij => sep i (hs i hi) j (hs j hj) hij)
      (fun i hi => hw i (hs i hi))
    have hp' := hw p (mem_insert_self ..)
    have hk' := anti (hp.1.trans hp.2.1) hp.2.2 hkS
    rw [sum_insert (fun h => (lt_irrefl _ (hmax p h)))]
    linarith

/-- Harmonic free potential and a strict contraction for its inverse-scale tilt. -/
def F (S x : ℝ) := (S-x)^2/x
def G (S x : ℝ) := (2*S+x)/(3*S) * ((S-x)^2/x^2)
def P (B : Bins) (S x : ℝ) := F S x + (36*B.E) * G S x
def W (B : Bins) (Y : ℝ) (m : ℕ) := (Y-b m)^2/B.u m * (1 + 36*B.E/B.u m)

lemma FG_drop {l x S : ℝ} (hl : 0<l) (hlx : l≤x) (hxS : x≤S) :
    (x-l)*(S^2/x^2-1) ≤ F S l-F S x ∧
    (x-l)*(S^2/x^2-1)/x ≤ G S l-G S x := by
  obtain ⟨d,hd,hd'⟩ := exists_nonneg_add_of_le hlx
  obtain ⟨e,he,he'⟩ := exists_nonneg_add_of_le hxS
  subst x; subst S
  have h₁ : 0 < l+d := by positivity
  have h₂ : 0 < l+d+e := by positivity
  constructor <;> simp only [F,G] <;> field_simp <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

lemma P_drop {l x S : ℝ} (hl : 0<l) (hlx : l≤x) (hxS : x≤S) :
    (x-l)*(S^2/x^2-1)*(1+36*B.E/x) ≤ P B S l-P B S x := by
  obtain ⟨h,g⟩ := FG_drop hl hlx hxS
  have := mul_le_mul_of_nonneg_left g (by linarith [B.E1] : 0 ≤ 36*B.E)
  unfold P; simp only [div_eq_mul_inv] at this h ⊢; linarith only [this,h]

lemma P_anti {x y S : ℝ} (hx : 0<x) (hxy : x≤y) (hy : y≤S) : P B S y ≤ P B S x := by
  have hyp := hx.trans_le hxy
  have h := P_drop B hx hxy hy
  have hsq := (one_le_div (sq_pos_of_pos hyp)).2 (pow_le_pow_left₀ hyp.le hy 2)
  have hnon := mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hsq))
      (by have := B.E1; positivity : 0≤1+36*B.E/y)
  linarith

lemma F_le_P {x S : ℝ} (hx : 0<x) (hS : 0<S) : F S x ≤ P B S x := by
  unfold P G; apply le_add_of_nonneg_right; have := B.Epos; positivity

lemma W_nn {m : ℕ} (hm : B.R ≤ m) (Y : ℝ) : 0 ≤ W B Y m := by
  unfold W; have := B.upos hm; have := B.Epos; positivity

/-- The tilted physical potential at a regular state absorbs ALL bin errors. -/
lemma regular_budget {Y : ℝ} {m : ℕ} (hm : B.R ≤ m) (hreg : 3*b m ≤ Y) :
    P B (Y+B.E) (B.u m) ≤ W B Y m := by
  let x := B.u m
  let t := b m
  let E := B.E
  have hE : 0<E := B.Epos
  have hx : 0<x := B.upos hm
  have hEx : 36*E ≤ x := B.ubase hm
  have hxt : x ≤ t := B.lower _ hm
  have htx : t ≤ x+E := B.upper _ hm
  change 3*t ≤ Y at hreg
  change F (Y+E) x + 36*E*G (Y+E) x ≤ (Y-t)^2/x * (1+36*E/x)
  have hs : 0<Y+E := by linarith
  have hG : (2*(Y+E)+x)/(3*(Y+E)) ≤ 7/9 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have hgap : 0 ≤ Y-t := by linarith
  have hSgap : Y+E-x ≤ (Y-t)*(1+E/x) := by
    rw [mul_add,mul_one,← mul_div_assoc, ← sub_le_iff_le_add' ,le_div_iff₀ hx]
    nlinarith only [mul_le_mul_of_nonneg_right htx hx.le,
        mul_le_mul_of_nonneg_right (show 2*x≤Y-t by linarith) hE.le]
  have hfac : (1+E/x)^2*(1+36*E/x*(7/9)) ≤ 1+36*E/x := by
    let r := E/x
    have hr : 0≤r := div_nonneg hE.le hx.le
    have hr' : r ≤ 1/36 := (div_le_iff₀ hx).2 (by linarith)
    have hs2 : (1+r)^2 ≤ 1+3*r := by nlinarith [mul_nonneg hr (show 0≤1-r by linarith)]
    have hs3 : (1+3*r)*(1+28*r) ≤ 1+36*r := by
      nlinarith [mul_nonneg hr (show 0≤5-84*r by linarith)]
    have hh := (mul_le_mul_of_nonneg_right hs2 (by positivity : 0≤1+28*r)).trans hs3
    dsimp only [r] at hh; simp only [div_eq_mul_inv] at hh ⊢; linarith only [hh]
  calc F (Y+E) x + 36*E*G (Y+E) x = (Y+E-x)^2/x * (1+36*E/x*((2*(Y+E)+x)/(3*(Y+E)))) := by
          unfold F G; ring
    _ ≤ ((Y-t)*(1+E/x))^2/x * (1+36*E/x*(7/9)) := by
          gcongr
          · linarith
    _ = ((Y-t)^2/x)*((1+E/x)^2*(1+36*E/x*(7/9))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfac (div_nonneg (sq_nonneg _) hx.le)

end
end PhysicalRosser
