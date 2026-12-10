import FormalConjecturesUtil
import Submission.Proof.Laplace10

/-! Near-level pairs of rough Selberg moduli. The estimates retain the triangular factor
in the two dyadic bin coordinates; in particular the very-short-row `1/log(2n)` cost
is linear, rather than quadratic, in the number of bins. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Frontier1
open Finset
open scoped Classical

/-- Dyadic depth of a candidate modulus below `R`. -/
def bin (b R d : ℕ) : ℕ := Nat.log b (R/d)

def gcdOf (v : ℕ × ℕ) : ℕ := Nat.gcd v.1 v.2
def lcmOf (v : ℕ × ℕ) : ℕ := Nat.lcm v.1 v.2
def depth (b R : ℕ) (v : ℕ × ℕ) : ℕ := bin b R v.1 + bin b R v.2

def block (D : Finset ℕ) (b R g i : ℕ) := D.filter fun d => g ∣ d ∧ bin b R d = i
noncomputable def arm (D : Finset ℕ) (b R g i : ℕ) : ℝ :=
  ∑ d ∈ block D b R g i, (g:ℝ)/d

def frontier (D : Finset ℕ) (b R J : ℕ) : Finset (ℕ × ℕ) :=
  (D ×ˢ D).filter fun v => R^2 ≤ b^J * lcmOf v

lemma dyadic_prod_le {b d R : ℕ} (hd : 0 < d) (hdR : d ≤ R) :
    b^(bin b R d) * d ≤ R := by
  have h : R/d ≠ 0 := (Nat.div_pos hdR hd).ne'
  exact (Nat.le_div_iff_mul_le hd).mp (Nat.pow_log_le_self b h)

lemma depth_gcd_le (D : Finset ℕ) (b R J : ℕ)
    (hD : ∀ d ∈ D, 0 < d ∧ d ≤ R) {v : ℕ × ℕ} (hv : v ∈ frontier D b R J) :
    b ^ depth b R v * gcdOf v ≤ b^J := by
  obtain ⟨⟨hd,he⟩,h⟩ := (show (v.1 ∈ D ∧ v.2 ∈ D) ∧ _ by
    simpa only [frontier,mem_filter,mem_product] using hv)
  have a := dyadic_prod_le (b:=b) (hD _ hd).1 (hD _ hd).2
  have a' := dyadic_prod_le (b:=b) (hD _ he).1 (hD _ he).2
  have c : b^(depth b R v) * gcdOf v * lcmOf v ≤ R^2 := by
    rw [Nat.mul_assoc,show gcdOf v * lcmOf v = v.1 * v.2 from Nat.gcd_mul_lcm ..,depth,pow_add,sq]
    simpa only [mul_comm,mul_left_comm,mul_assoc] using Nat.mul_le_mul a a'
  exact (Nat.le_of_mul_le_mul_right (c.trans h) (Nat.lcm_pos (hD _ hd).1 (hD _ he).1))

lemma depth_le (D : Finset ℕ) (b R J : ℕ) (hb : 1 < b)
    (hD : ∀ d ∈ D, 0 < d ∧ d ≤ R) {v : ℕ × ℕ} (hv : v ∈ frontier D b R J) :
    depth b R v ≤ J := by
  have hd := (mem_product.mp (mem_filter.mp hv).1).1
  have hgp : 0 < gcdOf v := Nat.gcd_pos_of_pos_left _ (hD _ hd).1
  exact (Nat.pow_le_pow_iff_right hb).mp ((Nat.le_mul_of_pos_right _ hgp).trans (depth_gcd_le D b R J hD hv))

lemma gcd_le (D : Finset ℕ) (b R J : ℕ) (hb : 0 < b)
    (hD : ∀ d ∈ D, 0 < d ∧ d ≤ R) {v : ℕ × ℕ} (hv : v ∈ frontier D b R J) :
    gcdOf v ≤ b^J :=
  (Nat.le_mul_of_pos_left _ (by positivity)).trans (depth_gcd_le D b R J hD hv)

/-- Below the least allowed prime, the common gcd cannot cost any mass. -/
lemma coprime_frontier (D : Finset ℕ) (b R J : ℕ) (hb : 0 < b)
    (hD : ∀ d ∈ D, 0 < d ∧ d ≤ R)
    (hrough : ∀ d ∈ D, ∀ p : ℕ, p.Prime → p ∣ d → b^J < p)
    {v : ℕ × ℕ} (hv : v ∈ frontier D b R J) : gcdOf v = 1 := by
  by_contra h
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h
  have hd := (mem_product.mp (mem_filter.mp hv).1).1
  exact (hrough _ hd p hp (hpd.trans (Nat.gcd_dvd_left ..))).not_ge
    ((Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (hD _ hd).1) hpd).trans (gcd_le D b R J hb hD hv))

private lemma sum_class {S : Finset (ℕ × ℕ)} {D : Finset ℕ} {b R g s i : ℕ}
    (hS : ∀ v ∈ S, v ∈ D ×ˢ D ∧ gcdOf v = g ∧ depth b R v = s ∧ bin b R v.1 = i)
    (hD : ∀ d ∈ D, 0 < d) (c : ℝ) (hc : 0 ≤ c) :
    ∑ v ∈ S, c / (lcmOf v:ℝ) ≤
      c / g * arm D b R g i * arm D b R g (s-i) := by
  let B := block D b R g i ×ˢ block D b R g (s-i)
  have hsub : S ⊆ B := by
    intro v hv
    obtain ⟨hmem,hg,hs,hi⟩ := hS v hv
    dsimp only [B]
    rw [← hg]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hmem).1,Nat.gcd_dvd_left ..,hi⟩,
      mem_filter.mpr ⟨(mem_product.mp hmem).2,Nat.gcd_dvd_right ..,by unfold depth at hs; omega⟩⟩
  have heval v (hv : v ∈ S) : c / (lcmOf v:ℝ) = c/g * (g/v.1:ℝ) * (g/v.2:ℝ) := by
    obtain ⟨hmem,hg,_⟩ := hS v hv
    have hd' := hD _ (mem_product.mp hmem).1
    have he' := hD _ (mem_product.mp hmem).2
    have hg' := Nat.gcd_pos_of_pos_left v.2 hd'
    have hl' := Nat.lcm_pos hd' he'
    have hgl : (g:ℝ) * ↑(lcmOf v) = (v.1:ℝ) * v.2 := by
      rw [← hg]; exact_mod_cast Nat.gcd_mul_lcm v.1 v.2
    have hg0 : (g:ℝ) ≠ 0 := by rw [← hg]; exact_mod_cast hg'.ne'
    have hl0 : (lcmOf v:ℝ) ≠ 0 := by exact_mod_cast hl'.ne'
    have hd0 : (v.1:ℝ) ≠ 0 := by exact_mod_cast hd'.ne'
    have he0 : (v.2:ℝ) ≠ 0 := by exact_mod_cast he'.ne'
    field_simp [hg0,hl0,hd0,he0]
    linear_combination -c * hgl
  rw [sum_congr rfl heval]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => by positivity)).trans_eq ?_
  simp only [B,sum_product,arm,mul_sum,sum_mul]
  rw [sum_comm]

/-- Triangular shell estimate with one `g`-divisible harmonic cap per dyadic arm.
`S` may be an arbitrary subfamily of the frontier, and the price is any nonnegative
function of the two-bin depth. -/
theorem shell (D G : Finset ℕ) (b R J : ℕ) (hb : 1 < b) (S : Finset (ℕ × ℕ)) (f : ℕ → ℝ) (A : ℝ)
    (hS : S ⊆ frontier D b R J) (hG : ∀ v ∈ S, gcdOf v ∈ G)
    (hD : ∀ d ∈ D, 0 < d ∧ d ≤ R) (hf : ∀ s ≤ J, 0 ≤ f s)
    (hA : ∀ g ∈ G, ∀ i ≤ J, arm D b R g i ≤ A) :
    ∑ v ∈ S, f (depth b R v) / (lcmOf v:ℝ) ≤
      (∑ g ∈ G,(g:ℝ)⁻¹) * A^2 * ∑ s ∈ range (J+1), ((s:ℝ)+1)*f s := by
  classical
  let W (v : ℕ × ℕ) : ℝ := f (depth b R v) / (lcmOf v:ℝ)
  let B (g s : ℕ) := ((S.filter (fun v => gcdOf v = g)).filter fun v => depth b R v = s)
  have hs g s (hg : g ∈ G) (hjs : s ≤ J) :
      ∑ v ∈ B g s,W v ≤ (g:ℝ)⁻¹ * A^2 * (((s:ℝ)+1)*f s) := by
    have h1 v (hm : v ∈ B g s) : bin b R v.1 ∈ range (s+1) := by
      have h := (mem_filter.mp hm).2
      simp only [depth] at h
      simp only [mem_range]; omega
    rw [← sum_fiberwise_of_maps_to h1]
    have h2 i (hi : i ∈ range (s+1)) :
        (∑ v ∈ B g s with bin b R v.1 = i, W v) ≤ f s / g * A * A := by
      let C := (B g s).filter fun v => bin b R v.1 = i
      have hm v (h : v ∈ C) : v ∈ D ×ˢ D ∧ gcdOf v = g ∧ depth b R v = s ∧ bin b R v.1 = i := by
        rcases mem_filter.mp h with ⟨hB,hi⟩
        rcases mem_filter.mp hB with ⟨h',hs⟩
        rcases mem_filter.mp h' with ⟨hS',hg'⟩
        exact ⟨(mem_filter.mp (hS hS')).1,hg',hs,hi⟩
      change (∑ v ∈ C, W v) ≤ _
      rw [sum_congr rfl (fun v hv => show W v = f s/(lcmOf v:ℝ) by unfold W; rw [(hm v hv).2.2.1])]
      refine (sum_class hm (fun d hd => (hD d hd).1) _ (hf s hjs)).trans ?_
      have ha : 0 ≤ arm D b R g i := sum_nonneg fun _ _ => by positivity
      have hb : 0 ≤ arm D b R g (s-i) := sum_nonneg fun _ _ => by positivity
      have hi' : i ≤ J := le_trans (Nat.le_of_lt_succ (mem_range.mp hi)) hjs
      have hai := hA g hg i hi'
      have hbi := hA g hg _ ((Nat.sub_le s i).trans hjs)
      have hcoef : 0 ≤ f s / g := div_nonneg (hf s hjs) (by positivity)
      have hA0 := ha.trans hai
      calc
        _ ≤ f s / g * A * arm D b R g (s-i) := by gcongr
        _ ≤ _ := by gcongr
    calc
      _ ≤ ∑ _i ∈ range (s+1),f s / g * A * A := sum_le_sum h2
      _ = _ := by simp; ring
  change (∑ v ∈ S,W v) ≤ _
  rw [← sum_fiberwise_of_maps_to hG]
  calc
    _ ≤ ∑ g ∈ G,∑ s ∈ range (J+1), (g:ℝ)⁻¹ * A^2 * (((s:ℝ)+1)*f s) := by
      apply sum_le_sum; intro g hg
      have h1 v (hm : v ∈ S.filter fun v => gcdOf v = g) : depth b R v ∈ range (J+1) :=
        mem_range.mpr (Nat.lt_succ_of_le (depth_le D b R J hb hD (hS (mem_filter.mp hm).1)))
      rw [← sum_fiberwise_of_maps_to h1]
      exact sum_le_sum fun s hmem => hs g s hg (Nat.le_of_lt_succ (mem_range.mp hmem))
    _ = _ := by simp only [←mul_sum,sum_mul]

/-- On the inner frontier use `1/(1+depth)`; its triangular sum is exactly `J+1`,
not `O(J²)` or `O(J log J)`. -/
theorem inner (D : Finset ℕ) (b R J : ℕ) (hb : 1 < b) (S : Finset (ℕ × ℕ)) (A : ℝ)
    (hS : S ⊆ frontier D b R J) (hD : ∀ d ∈ D, 0 < d ∧ d ≤ R)
    (hrough : ∀ d ∈ D, ∀ p : ℕ, p.Prime → p ∣ d → b^J < p)
    (hA : ∀ i ≤ J, arm D b R 1 i ≤ A) :
    ∑ v ∈ S, (((depth b R v:ℝ)+1)⁻¹ / (lcmOf v:ℝ)) ≤ A^2 * ((J:ℝ)+1) := by
  have hn (s:ℕ) : (s:ℝ)+1 ≠ 0 := by positivity
  simpa [hn] using
    shell D {1} b R J hb S (fun s => ((s:ℝ)+1)⁻¹) A hS
      (fun v hv => by simpa using coprime_frontier D b R J (by omega) hD hrough (hS hv)) hD
      (fun _ _ => by positivity) (fun g hg => by simpa [mem_singleton.mp hg] using hA)

/-- Reduce the arm bound to an ordinary rough integer counting bound. `Good` must
be inherited when dividing a candidate by `g`, as is the property of having no
prime factor at most `W`. -/
theorem arm_of_count (D : Finset ℕ) (b R g i : ℕ) (hb : 1 < b) (Good : ℕ → Prop) [DecidablePred Good]
    (hD : ∀ d ∈ D, 0 < d ∧ d ≤ R) (hg : 0 < g) (hR : 0 < R)
    (hgood : ∀ d ∈ D, g ∣ d → Good (d/g)) (C : ℝ) (hC : 0 ≤ C)
    (hcount : (((Ioc 0 (R/(b^i*g))).filter Good).card:ℝ) ≤ C * (R/(b^i*g):ℕ)) :
    arm D b R g i ≤ b*C := by
  let Y := R/(b^i*g)
  let T := (Ioc 0 Y).filter Good
  have hj d (hd : d ∈ block D b R g i) : d/g ∈ T := by
    obtain ⟨hm,hg',hi⟩ := mem_filter.mp hd
    have hd' := hD _ hm
    have hbp : 0 < b := by omega
    have hp : b^i*d ≤ R := hi ▸ dyadic_prod_le (b:=b) hd'.1 hd'.2
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd'.1 hg') hg,?_⟩,hgood d hm hg'⟩
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < b^i*g)).mpr
    rwa [mul_left_comm,Nat.div_mul_cancel hg']
  have hc : (block D b R g i).card ≤ T.card := by
    refine card_le_card_of_injOn (fun d => d/g) hj ?_
    intro d hd e he h
    have hd' := (mem_filter.mp hd).2.1
    have he' := (mem_filter.mp he).2.1
    simpa only [Nat.div_mul_cancel hd',Nat.div_mul_cancel he'] using congrArg (·*g) h
  have hlow d (hd : d ∈ block D b R g i) : R < b^(i+1)*d := by
    obtain ⟨hm,hg',hi⟩ := mem_filter.mp hd
    apply (Nat.div_lt_iff_lt_mul (hD d hm).1).mp
    simpa [←hi,bin] using Nat.lt_pow_succ_log_self hb (R/d)
  have hbp : 0 < b := by omega
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  have hc' : ((block D b R g i).card:ℝ) ≤ C * (Y:ℝ) := (by exact_mod_cast hc : ((block D b R g i).card:ℝ) ≤ (T.card:ℝ)).trans hcount
  have hcap : ((Y * (b^i*g):ℕ):ℝ) ≤ R := by exact_mod_cast Nat.div_mul_le_self R (b^i*g)
  push_cast at hcap
  calc
    _ ≤ ∑ _d ∈ block D b R g i,(b:ℝ)^(i+1)*g/R := by
      apply sum_le_sum; intro d hd
      have hd' : 0 < (d:ℝ) := by exact_mod_cast (hD d (mem_filter.mp hd).1).1
      apply (div_le_div_iff₀ hd' hR').mpr
      have hh : (R:ℝ) ≤ (b:ℝ)^(i+1)* d := by exact_mod_cast (hlow d hd).le
      calc
        _ ≤ g * ((b:ℝ)^(i+1)*d) := mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by ring
    _ ≤ C * (Y:ℝ) * ((b:ℝ)^(i+1)*g/R) := by simp only [sum_const,nsmul_eq_mul]; gcongr
    _ ≤ _ := by
      rw [←mul_div_assoc,div_le_iff₀ hR',pow_succ]
      calc
        _ = (b*C) * (Y * ((b:ℝ)^i*g)) := by ring
        _ ≤ _ := by gcongr

/-- This is the signed remainder actually entering a masked square. Zero dyadic
prices permit arbitrary selected subsets. -/
theorem priced (D G : Finset ℕ) (b R J : ℕ) (hb : 1 < b) (S : Finset (ℕ × ℕ)) (f : ℕ → ℝ)
    (A B M : ℝ) (weights rem : ℕ → ℝ)
    (hS : S ⊆ frontier D b R J) (hG : ∀ v ∈ S, gcdOf v ∈ G)
    (hD : ∀ d ∈ D, 0 < d ∧ d ≤ R) (hf : ∀ s ≤ J, 0 ≤ f s)
    (hA : ∀ g ∈ G, ∀ i ≤ J, arm D b R g i ≤ A)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hw : ∀ v ∈ S, |weights v.1| ≤ B ∧ |weights v.2| ≤ B)
    (he : ∀ v ∈ S, |rem (lcmOf v)| ≤ M * (f (depth b R v)/(lcmOf v:ℝ))) :
    |∑ v ∈ S,weights v.1*weights v.2*rem (lcmOf v)| ≤
      (B^2*M) * ((∑ g ∈ G,(g:ℝ)⁻¹)*A^2*∑ s ∈ range (J+1), ((s:ℝ)+1)*f s) := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ v ∈ S, (B^2*M) * (f (depth b R v)/(lcmOf v:ℝ)) := by
      apply sum_le_sum; intro v hv
      rcases hw v hv with ⟨hl,hr⟩
      rw [abs_mul,abs_mul,sq,mul_assoc (B*B)]
      exact mul_le_mul (mul_le_mul hl hr (abs_nonneg _) hB) (he v hv) (abs_nonneg _) (mul_nonneg hB hB)
    _ ≤ _ := by rw [←mul_sum]; gcongr; exact shell D G b R J hb S f A hS hG hD hf hA

/-- Ordinary rough-count input on every initial segment gives a uniform reciprocal
mass for each multiplicative window, also when the lower end is very small. -/
lemma window (Good : ℕ → Prop) [DecidablePred Good] (C : ℝ)
    (hC : 0 ≤ C) (hcount : ∀ X : ℕ, (((Ioc 0 X).filter Good).card:ℝ) ≤ C*X)
    (Y K : ℕ) :
    ∑ d ∈ Ioc (Y/2^K) Y with Good d, (d:ℝ)⁻¹ ≤ (2*C)*K := by
  have one (X : ℕ) : ∑ d ∈ Ioc (X/2) X with Good d, (d:ℝ)⁻¹ ≤ 2*C := by
    by_cases hp : 0 < X
    · have hp' : 0 < (X:ℝ) := by exact_mod_cast hp
      have hh : ((Ioc (X/2) X).filter Good).card ≤ ((Ioc 0 X).filter Good).card := by
        apply card_le_card; intro d hd
        rcases mem_filter.mp hd with ⟨h,hq⟩
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩,hq⟩
      calc
        _ ≤ ∑ _d ∈ Ioc (X/2) X with Good _d, 2/(X:ℝ) := by
          apply sum_le_sum; intro d hd
          have h := (mem_Ioc.mp (mem_filter.mp hd).1).1
          have h₁ : 0 < (d:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt h
          rw [←one_div,div_le_div_iff₀ h₁ hp',one_mul]
          exact_mod_cast (show X ≤ 2*d by omega)
        _ ≤ (C*X) * (2/(X:ℝ)) := by
          simp only [sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (by exact_mod_cast hh : (((Ioc (X/2) X).filter Good).card:ℝ) ≤ _).trans (hcount X)
        _ = _ := by field_simp
    · simp [show X=0 by omega]; positivity
  induction K with
  | zero => simp
  | succ K ih =>
    let Z := Y/2^K
    rw [pow_succ,←Nat.div_div_eq_div_mul]
    change (∑ d ∈ Ioc (Z/2) Y with Good d,_) ≤ _
    rw [←Ioc_union_Ioc_eq_Ioc (Nat.div_le_self Z 2) (Nat.div_le_self Y (2^K)),filter_union,sum_union]
    · push_cast; linarith [one Z]
    · apply disjoint_left.mpr
      intro x hx hx'
      exact ((mem_Ioc.mp (mem_filter.mp hx').1).1.not_ge (mem_Ioc.mp (mem_filter.mp hx).1).2)

/-- Include the lone unit (not subject to the counting hypothesis). -/
lemma window_unit (Good : ℕ → Prop) [DecidablePred Good] (C : ℝ)
    (hC : 0 ≤ C)
    (hcount : ∀ X : ℕ, (((Ioc 0 X).filter fun d => Good d ∧ 1 < d).card:ℝ) ≤ C*X)
    (Y K : ℕ) : ∑ d ∈ Ioc (Y/2^K) Y with Good d,(d:ℝ)⁻¹ ≤ 1+(2*C)*K := by
  let A := (Ioc (Y/2^K) Y).filter Good
  let B := (Ioc (Y/2^K) Y).filter fun d => Good d ∧ 1 < d
  have ha : A ⊆ {1} ∪ B := by
    intro x hx
    obtain ⟨hm,hg⟩ := mem_filter.mp hx
    obtain ⟨hxl,hxr⟩ := mem_Ioc.mp hm
    by_cases h : x=1
    · exact mem_union_left _ (mem_singleton.mpr h)
    · have hx0 := (Nat.zero_le (Y/2^K)).trans_lt hxl
      exact mem_union_right _ (mem_filter.mpr ⟨hm,hg,by omega⟩)
  have hd : Disjoint ({1} : Finset ℕ) B := by
    apply disjoint_left.mpr; intro x h hb
    exact (mem_filter.mp hb).2.2.ne' (mem_singleton.mp h)
  change ∑ d ∈ A,(d:ℝ)⁻¹ ≤ _
  refine (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => by positivity)).trans ?_
  rw [sum_union hd]; simp only [sum_singleton,Nat.cast_one,inv_one]
  exact add_le_add_right (window _ C hC hcount Y K) 1

/-- Coarse `b=2^K` bins cost only `1+2 C K`, *not* `b C`, uniformly even at
very deep kernel levels where the quotient `d/g` may be 1. -/
theorem coarse_arm (D : Finset ℕ) (K R g i : ℕ) (hK : 0 < K) (hg : 0 < g)
    (Good : ℕ → Prop) [DecidablePred Good] (hD : ∀ d ∈ D, 0 < d ∧ d ≤ R)
    (hgood : ∀ d ∈ D, g ∣ d → Good (d/g)) (C : ℝ) (hC : 0 ≤ C)
    (hcount : ∀ X : ℕ, (((Ioc 0 X).filter fun d => Good d ∧ 1 < d).card:ℝ) ≤ C*X) :
    arm D (2^K) R g i ≤ 1+(2*C)*K := by
  let b := 2^K
  let Y := R/(b^i*g)
  let A := block D b R g i
  have hb : 1 < b := Nat.one_lt_pow (by omega) (by decide : 1 < 2)
  have hb0 := lt_trans Nat.zero_lt_one hb
  have hm d (hd : d ∈ A) : d/g ∈ (Ioc (Y/2^K) Y).filter Good := by
    obtain ⟨hm,hh,hi⟩ := mem_filter.mp hd
    have ht := hD d hm
    have hn := Nat.div_mul_cancel hh
    have hp : b^i*d ≤ R := hi ▸ dyadic_prod_le (b:=b) ht.1 ht.2
    have hp' : R < b^(i+1)*d := (Nat.div_lt_iff_lt_mul ht.1).mp
      (by simpa [←hi,bin] using Nat.lt_pow_succ_log_self hb (R/d))
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,hgood d hm hh⟩
    · change Y/b < d/g
      dsimp [Y]; rw [Nat.div_div_eq_div_mul]
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < b^i*g*b)).mpr
      calc
        R < b^(i+1) * d := hp'
        _ = b^(i+1) * ((d/g)*g) := congrArg (b^(i+1)*·) hn.symm
        _ = _ := by rw [pow_succ]; ac_rfl
    · apply (Nat.le_div_iff_mul_le (by positivity : 0 < b^i*g)).mpr
      rwa [mul_left_comm,hn]
  have hdg d (hd : d ∈ A) : (g:ℝ)/d = ((d/g:ℕ):ℝ)⁻¹ := by
    have hh := (mem_filter.mp hd).2.1
    have h := Nat.div_mul_cancel hh
    have he : ((d/g:ℕ):ℝ)*g = d := by exact_mod_cast h
    have hdp : 0 < (d:ℝ) := by exact_mod_cast (hD _ (mem_filter.mp hd).1).1
    have hn : 0 < ((d/g:ℕ):ℝ) := by exact_mod_cast Nat.div_pos (Nat.le_of_dvd (hD _ (mem_filter.mp hd).1).1 hh) hg
    field_simp [hdp.ne', hn.ne']; linarith
  change (∑ d ∈ A, (g:ℝ)/d) ≤ _
  rw [sum_congr rfl hdg]
  calc
    _ = ∑ m ∈ A.image (·/g),(m:ℝ)⁻¹ := by
      rw [sum_image]; intro d hd e he h
      simpa only [Nat.div_mul_cancel (mem_filter.mp hd).2.1,Nat.div_mul_cancel (mem_filter.mp he).2.1] using congrArg (· * g) h
    _ ≤ ∑ d ∈ Ioc (Y/2^K) Y with Good d,(d:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hm) (fun _ _ _ => by positivity)
    _ ≤ _ := window_unit Good C hC hcount Y K

#print axioms priced
#print axioms arm_of_count
#print axioms inner
end Frontier1
