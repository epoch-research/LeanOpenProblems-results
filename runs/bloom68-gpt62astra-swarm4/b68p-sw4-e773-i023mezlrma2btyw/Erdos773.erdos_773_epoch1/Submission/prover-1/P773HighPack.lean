import Submission.P773NativeData

/-! # High-denominator packing for the sampled native midpoint Gram

The arithmetic and the finite character frame are independent. Frequencies are
represented by their rational fractional parts, not by a real-valued separation
predicate. All energies and sums in the final bound are **unnormalized**.
-/
namespace P773HighPack
noncomputable section
open Finset P773Native MidpointCombGram773
open scoped BigOperators ComplexConjugate

/-- The full set of reduced circle points of denominator at most `B`. -/
def fractions (B : ℕ) : Finset ℚ :=
  ((range B) ×ˢ (Ioc 0 B)).image fun x => Int.fract ((x.1:ℚ)/x.2)

private theorem int_grid_den (k : ℤ) (d : ℕ) : ((k:ℚ)/d).den ∣ d := by
  apply Int.natCast_dvd_natCast.mp
  simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd k d

private theorem grid_den {d : ℕ} (hd : 0 < d) (k : ℕ) :
    ((k:ℚ)/d).den = d / d.gcd k := by
  simp [Rat.natCast_div_eq_divInt, Rat.den_mkRat, hd.ne']

theorem mem_fractions {B : ℕ} {t : ℚ} : t ∈ fractions B ↔ 0 ≤ t ∧ t < 1 ∧ t.den ≤ B := by
  constructor
  · intro ht
    obtain ⟨⟨k,d⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨_,h⟩ := mem_product.mp h
    have hd := mem_Ioc.mp h
    refine ⟨Int.fract_nonneg _, Int.fract_lt_one _, ?_⟩
    rw [Rat.den_intFract]
    exact (Nat.le_of_dvd hd.1 (by simpa only [Int.cast_natCast] using int_grid_den (k:ℤ) d)).trans hd.2
  · rintro ⟨h0,h1,hB⟩
    have hn := Rat.num_nonneg.mpr h0
    have he : (t.num:ℚ)/t.den = t := by simpa only [Rat.divInt_eq_div,Int.cast_natCast] using t.num_divInt_den
    have hd : (0:ℚ) < t.den := Nat.cast_pos.mpr t.den_pos
    have hlt : (t.num:ℚ) < t.den := (div_lt_one hd).mp (he.trans_lt h1)
    have hlt' : t.num < (t.den:ℤ) := by exact_mod_cast hlt
    refine mem_image.mpr ⟨(t.num.toNat,t.den), mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
      mem_Ioc.mpr ⟨t.den_pos,hB⟩⟩, ?_⟩
    change Int.fract ((t.num.toNat:ℚ)/t.den) = t
    have hc : (t.num.toNat:ℚ) = (t.num:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn
    rw [hc,he,Int.fract_eq_self.mpr ⟨h0,h1⟩]

theorem card_fractions (B : ℕ) : (fractions B).card ≤ B^2 :=
  card_image_le.trans (by simp [sq])

/-- `σ = 1,-1` selects `k/d + i/r,k/d - i/r`; a point is represented in `[0,1)`. -/
def sample (σ : ℤ) (r d : ℕ) (x : ℕ × ℕ) : ℚ :=
  Int.fract ((x.1:ℚ)/d + ((σ*x.2:ℤ):ℚ)/r)

private theorem sample_den_dvd (σ : ℤ) (r d : ℕ) (x : ℕ × ℕ) :
    (sample σ r d x).den ∣ d*r := by
  rw [sample, Rat.den_intFract]
  apply (Rat.add_den_dvd ..).trans
  exact Nat.mul_dvd_mul (by simpa only [Int.cast_natCast] using int_grid_den (x.1:ℤ) d)
    (int_grid_den _ _)

/-- No cancellation of the `d`-component of the reduced denominator. -/
theorem grid_den_dvd_sample {r d : ℕ} (hd : 0 < d) (co : r.Coprime d) (σ : ℤ) (x : ℕ × ℕ) :
    d / d.gcd x.1 ∣ (sample σ r d x).den := by
  let u : ℚ := (x.1:ℚ)/d
  let v : ℚ := ((σ*x.2:ℤ):ℚ)/r
  have hu : u.den ∣ d := by simpa only [u,Int.cast_natCast] using int_grid_den (x.1:ℤ) d
  have hv : v.den ∣ r := int_grid_den _ _
  have hco := Nat.Coprime.of_dvd hu hv co.symm
  rw [← grid_den hd, sample, Rat.den_intFract]
  change u.den ∣ (u+v).den
  exact hco.dvd_of_dvd_mul_right (by simpa only [add_sub_cancel_right] using Rat.sub_den_dvd (u+v) v)

/-- CRT injectivity, including both signs and indices equal to zero. -/
theorem sample_injOn {r d : ℕ} (hr : 0 < r) (hd : 0 < d) (co : r.Coprime d)
    {σ : ℤ} (hs : σ = 1 ∨ σ = -1) : Set.InjOn (sample σ r d) (↑(range d ×ˢ range r) : Set _) := by
  rintro ⟨k,i⟩ hx ⟨l,j⟩ hy h
  obtain ⟨hk,hi⟩ := mem_product.mp hx
  obtain ⟨hl,hj⟩ := mem_product.mp hy
  simp only [mem_range] at hk hi hl hj
  obtain ⟨z,hz⟩ := Int.fract_eq_fract.mp h
  change (k:ℚ)/d + ((σ*i:ℤ):ℚ)/r - ((l:ℚ)/d + ((σ*j:ℤ):ℚ)/r) = z at hz
  push_cast at hz
  have hh : (r:ℤ)*((k:ℤ)-l) + d*(σ*((i:ℤ)-j)) = r*d*z := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    linear_combination (norm := (field_simp; ring)) ((r:ℚ)*d)*hz
  have hkd : (d:ℤ) ∣ (k:ℤ)-l := co.symm.isCoprime.dvd_of_dvd_mul_left
    ⟨(r:ℤ)*z-σ*((i:ℤ)-j),by linear_combination hh⟩
  have hid : (r:ℤ) ∣ σ*((i:ℤ)-j) := co.isCoprime.dvd_of_dvd_mul_left
    ⟨(d:ℤ)*z-((k:ℤ)-l),by linear_combination hh⟩
  have hid' : (r:ℤ) ∣ (i:ℤ)-j := by rcases hs with rfl|rfl <;> simpa only [one_mul,neg_one_mul,Int.dvd_neg] using hid
  have he {a b n : ℕ} (ha : a < n) (hb : b < n) (hm : (n:ℤ) ∣ (a:ℤ)-b) : b=a := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using Nat.modEq_iff_dvd.mpr hm
  exact Prod.ext (he hk hl hkd).symm (he hi hj hid').symm

/-- The witness needed for the marginal union bound. No cancellation estimate
and in fact no coprimality between the two complementary legs is needed. -/
theorem large_witness {r a b J : ℕ} (hd : 0 < a*b) (co : r.Coprime (a*b))
    (σ : ℤ) (x : ℕ × ℕ) (hx : J < a*b / (a*b).gcd x.1) :
    ∃ e ∈ (sample σ r (a*b) x).den.divisors, J < e^2 ∧ (e ∣ a ∨ e ∣ b) := by
  let D := (a*b) / (a*b).gcd x.1
  have hD : D ∣ a*b := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  have hDs : D ∣ (sample σ r (a*b) x).den := grid_den_dvd_sample hd co σ x
  obtain ⟨u,v,hu,hv,huv⟩ := exists_dvd_and_dvd_of_dvd_mul hD
  change J < D at hx
  rw [huv] at hx hDs
  rcases le_total u v with h|h
  · exact ⟨v,Nat.mem_divisors.mpr ⟨(dvd_mul_left v u).trans hDs, Rat.den_ne_zero _⟩,
      hx.trans_le (by simpa only [sq] using Nat.mul_le_mul_right v h), Or.inr hv⟩
  · exact ⟨u,Nat.mem_divisors.mpr ⟨(dvd_mul_right u v).trans hDs, Rat.den_ne_zero _⟩,
      hx.trans_le (by simpa only [sq] using Nat.mul_le_mul_left u h), Or.inl hu⟩

variable {α : Type*}
/-- A finite label law, with just the two complementary marginal caps. The
usual pairwise-coprime triple supplies `coprime` by `Nat.coprime_mul_iff_right`. -/
structure Spread (E : Finset α) (r a b : α → ℕ) (H K : ℕ) : Prop where
  r_mem : ∀ c ∈ E, r c ∈ Ioc 0 H
  a_mem : ∀ c ∈ E, a c ∈ Ioc 0 H
  b_mem : ∀ c ∈ E, b c ∈ Ioc 0 H
  coprime : ∀ c ∈ E, (r c).Coprime (a c*b c)
  a_cap : ∀ v, (E.filter (fun c => a c = v)).card ≤ K
  b_cap : ∀ v, (E.filter (fun c => b c = v)).card ≤ K

/-- Uniform count of labels whose specified positive coefficient is divisible by `e`.
In particular there is no additive endpoint error of one multiple. -/
theorem divisible_card_mul (E : Finset α) (g : α → ℕ) {H K : ℕ}
    (hg : ∀ c ∈ E, g c ∈ Ioc 0 H) (hcap : ∀ v, (E.filter (fun c => g c = v)).card ≤ K)
    (e : ℕ) : (E.filter (fun c => e ∣ g c)).card * e ≤ H*K := by
  classical
  let D := (Ioc 0 H).filter (fun v => e ∣ v)
  have sub : E.filter (fun c => e ∣ g c) ⊆ D.biUnion (fun v => E.filter (fun c => g c = v)) := by
    intro c hc
    obtain ⟨hE,hd⟩ := mem_filter.mp hc
    exact mem_biUnion.mpr ⟨g c,mem_filter.mpr ⟨hg c hE,hd⟩,mem_filter.mpr ⟨hE,rfl⟩⟩
  have hc : (E.filter (fun c => e ∣ g c)).card ≤ D.card*K := by
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    simpa using (sum_le_card_nsmul D _ K fun v _ => hcap v)
  calc
    _ ≤ (D.card*K)*e := Nat.mul_le_mul_right _ hc
    _ = ((H/e)*e)*K := by dsimp only [D]; rw [Nat.Ioc_filter_dvd_card_eq_div]; ring
    _ ≤ H*K := Nat.mul_le_mul_right _ (Nat.div_mul_le_self H e)

/-- Actual high-difference index pairs `(k,i)`. -/
def indices (r d J : ℕ) := ((range d).filter (fun k => J < d / d.gcd k)) ×ˢ range r
/-- Distinct high-difference points for one label and one sign. -/
def sites (σ : ℤ) (r d J : ℕ) := (indices r d J).image (sample σ r d)

private theorem sites_subset {r a b H J : ℕ} (hr : r ∈ Ioc 0 H) (ha : a ∈ Ioc 0 H)
    (hb : b ∈ Ioc 0 H) (σ : ℤ) : sites σ r (a*b) J ⊆ fractions (H^3) := by
  rintro t ht
  obtain ⟨x,_,rfl⟩ := mem_image.mp ht
  obtain ⟨hr,hr'⟩ := mem_Ioc.mp hr
  obtain ⟨ha,ha'⟩ := mem_Ioc.mp ha
  obtain ⟨hb,hb'⟩ := mem_Ioc.mp hb
  refine mem_fractions.mpr ⟨Int.fract_nonneg _,Int.fract_lt_one _,?_⟩
  exact (Nat.le_of_dvd (by positivity) (sample_den_dvd σ r (a*b) x)).trans
    ((Nat.mul_le_mul (Nat.mul_le_mul ha' hb') hr').trans_eq (by ring))

/-- Weight of one high-denominator spectral point before normalization of `E`.
This statement is uniform in `r` and only costs the divisors of the sampled point. -/
theorem point_weight {E : Finset α} {r a b : α → ℕ} {H K : ℕ} (h : Spread E r a b H K)
    (J : ℕ) (σ : ℤ) (t : ℚ) :
    ((E.filter (fun c => t ∈ sites σ (r c) (a c*b c) J)).card : ℝ) * Real.sqrt J ≤
      2*H*K*t.den.divisors.card := by
  classical
  let S := E.filter (fun c => t ∈ sites σ (r c) (a c*b c) J)
  let D := t.den.divisors.filter (fun e => J < e^2)
  let U (e : ℕ) := (E.filter (fun c => e ∣ a c)) ∪ (E.filter (fun c => e ∣ b c))
  have sub : S ⊆ D.biUnion U := by
    intro c hc
    obtain ⟨hc,ht⟩ := mem_filter.mp hc
    obtain ⟨x,hx,he⟩ := mem_image.mp ht
    have hd := Nat.mul_pos (mem_Ioc.mp (h.a_mem c hc)).1 (mem_Ioc.mp (h.b_mem c hc)).1
    have hbig := (mem_filter.mp (mem_product.mp hx).1).2
    obtain ⟨e,hed,heJ,heab⟩ := large_witness hd (h.coprime c hc) σ x hbig
    rw [he] at hed
    apply mem_biUnion.mpr
    refine ⟨e,mem_filter.mpr ⟨hed,heJ⟩,mem_union.mpr ?_⟩
    exact heab.imp (fun ha => mem_filter.mpr ⟨hc,ha⟩) (fun hb => mem_filter.mpr ⟨hc,hb⟩)
  have hcard : S.card ≤ ∑ e ∈ D, (U e).card := (card_le_card sub).trans card_biUnion_le
  have hu (e : ℕ) (he : e ∈ D) : ((U e).card:ℝ) * Real.sqrt J ≤ 2*(H:ℝ)*K := by
    have hsq : Real.sqrt (J:ℝ) ≤ e := Real.sqrt_le_iff.mpr ⟨by positivity,
      by exact_mod_cast (mem_filter.mp he).2.le⟩
    have hn : (U e).card*e ≤ 2*H*K := calc
      _ ≤ ((E.filter (fun c => e ∣ a c)).card + (E.filter (fun c => e ∣ b c)).card)*e :=
        Nat.mul_le_mul_right _ (card_union_le ..)
      _ ≤ H*K + H*K := by rw [Nat.add_mul]; exact Nat.add_le_add
                              (divisible_card_mul E a h.a_mem h.a_cap e) (divisible_card_mul E b h.b_mem h.b_cap e)
      _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)).trans (by exact_mod_cast hn)
  change (S.card:ℝ)*_ ≤ _
  calc
    _ ≤ (∑ e ∈ D, ((U e).card:ℝ))*Real.sqrt J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.sqrt_nonneg _)
    _ = _ := sum_mul ..
    _ ≤ ∑ _e ∈ D, (2*(H:ℝ)*K) := sum_le_sum hu
    _ = 2*(H:ℝ)*K*D.card := by simp only [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast card_filter_le t.den.divisors _) (by positivity)

/-- The label combinatorics for an arbitrary nonnegative function on canonical
rational frequencies; multiply by `√J` to avoid any rounding or division loss. -/
theorem high_packing {E : Finset α} {r a b : α → ℕ} {H K : ℕ} (h : Spread E r a b H K)
    (hτ : ∀ s, 0 < s → s ≤ H^3 → s.divisors.card ≤ K) (J : ℕ) {σ : ℤ} (hs : σ=1 ∨ σ= -1)
    (F : ℚ → ℝ) (hF : ∀ t, 0 ≤ F t) :
    (∑ c ∈ E, ∑ x ∈ indices (r c) (a c*b c) J, F (sample σ (r c) (a c*b c) x)) * Real.sqrt J ≤
      (2*(H:ℝ)*K^2) * ∑ t ∈ fractions (H^3), F t := by
  classical
  let U (c : α) := sites σ (r c) (a c*b c) J
  let T := fractions (H^3)
  have he (c : α) (hc : c ∈ E) : (∑ x ∈ indices (r c) (a c*b c) J, F (sample σ (r c) (a c*b c) x)) =
      ∑ t ∈ T, if t ∈ U c then F t else 0 := by
    have sub := sites_subset (J:=J) (h.r_mem c hc) (h.a_mem c hc) (h.b_mem c hc) σ
    have hsub : T.filter (fun t => t ∈ U c) = U c := by
      ext t; rw [mem_filter]; exact and_iff_right_of_imp (fun ht => sub ht)
    rw [← sum_filter,hsub]
    dsimp only [U,sites]
    symm
    apply sum_image
    apply (sample_injOn (mem_Ioc.mp (h.r_mem c hc)).1
      (Nat.mul_pos (mem_Ioc.mp (h.a_mem c hc)).1 (mem_Ioc.mp (h.b_mem c hc)).1) (h.coprime c hc) hs).mono
    intro x hx
    obtain ⟨hk,hi⟩ := mem_product.mp hx
    exact mem_product.mpr ⟨(mem_filter.mp hk).1,hi⟩
  have hw (t : ℚ) (ht : t ∈ T) : ((E.filter (fun c => t ∈ U c)).card:ℝ)*Real.sqrt J ≤ 2*(H:ℝ)*K^2 := by
    apply (point_weight h J σ t).trans
    have ht' : (t.den.divisors.card:ℝ) ≤ K := by exact_mod_cast hτ t.den t.den_pos (mem_fractions.mp ht).2.2
    calc _ ≤ (2*(H:ℝ)*K)*K := mul_le_mul_of_nonneg_left ht' (by positivity)
         _ = _ := by ring
  calc
    _ = (∑ c ∈ E, ∑ t ∈ T, if t ∈ U c then F t else 0) * Real.sqrt J := by rw [sum_congr rfl he]
    _ = ∑ t ∈ T, (((E.filter (fun c => t ∈ U c)).card:ℝ)*Real.sqrt J) * F t := by
      rw [sum_comm,sum_mul]; apply sum_congr rfl; intro t _
      rw [← sum_filter, sum_const,nsmul_eq_mul]; ring
    _ ≤ ∑ t ∈ T, (2*(H:ℝ)*K^2)*F t := sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hw t ht) (hF t)
    _ = _ := (mul_sum ..).symm

private theorem box_card (n : ℕ) : (MidpointCombGram773.box n).card = 2*n+1 := by
  unfold MidpointCombGram773.box; rw [Int.card_Icc]; omega

private theorem box_as_range (N : ℕ) (F : ℤ → ℂ) :
    (∑ n ∈ MidpointCombGram773.box N, F n) = ∑ j ∈ range (2*N+1), F ((j:ℤ)-N) := by
  apply sum_bij' (fun n _ => (n+(N:ℤ)).toNat) (fun j _ => (j:ℤ)-(N:ℤ))
  · intro n hn; obtain ⟨_,_⟩ := mem_Icc.mp hn; apply mem_range.mpr; omega
  · intro j hj; have := mem_range.mp hj; apply mem_Icc.mpr; omega
  · intro n hn; obtain ⟨_,_⟩ := mem_Icc.mp hn; omega
  · intro j _; omega
  · intro n hn; obtain ⟨_,_⟩ := mem_Icc.mp hn; congr 1; omega

private theorem norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- A non-integral rational character has zero sum over each full denominator
period. Only the last incomplete period costs anything, even on `[-N,N]`. -/
theorem incomplete_period (N : ℕ) (q : ℚ) (hq : e (q:ℝ) ≠ 1) :
    ‖∑ n ∈ MidpointCombGram773.box N, e ((q:ℝ)*(n:ℝ))‖ ≤ q.den := by
  let w := e (q:ℝ)
  let M := 2*N+1
  have hw : w^q.den = 1 := by
    dsimp only [w]; rw [← e_nmul]
    convert e_int q.num using 2
    rw [Rat.cast_def]; field_simp
  have hg : (∑ j ∈ range M, w^j) = ∑ j ∈ range (M%q.den), w^j := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hq)
    rw [geom_sum_mul,geom_sum_mul,pow_eq_pow_mod M hw]
  have hx (j : ℕ) : e ((q:ℝ)*(((j:ℤ)-N:ℤ):ℝ)) = e (-(q:ℝ)*N)*w^j := by
    dsimp only [w]; rw [← e_nmul, ← e_add]; congr 1; push_cast; ring
  rw [box_as_range]; simp_rw [hx]; rw [← mul_sum]
  change ‖e (-(q:ℝ)*N) * (∑ j ∈ range M, w^j)‖ ≤ _
  rw [hg,norm_mul,norm_e,one_mul]
  calc
    _ ≤ ∑ j ∈ range (M%q.den), ‖w^j‖ := norm_sum_le ..
    _ = ((M%q.den:ℕ):ℝ) := by simp [w,norm_e]
    _ ≤ _ := by exact_mod_cast (Nat.mod_lt M q.den_pos).le

private theorem nonresonant {u t : ℚ} (hu : 0 ≤ u ∧ u < 1) (ht : 0 ≤ t ∧ t < 1) (hne : u ≠ t) :
    e ((u-t:ℚ):ℝ) ≠ 1 := by
  intro h
  obtain ⟨z,hz⟩ := e_one_iff.mp h
  have he : u-t = (z:ℚ) := by exact_mod_cast hz
  have hlo : (-1:ℤ) < z := by exact_mod_cast (show (-1:ℚ) < z by linarith [ht.2,hu.1])
  have hhi : z < (1:ℤ) := by exact_mod_cast (show (z:ℚ) < 1 by linarith [hu.2,ht.1])
  have hz0 : z=0 := by omega
  apply hne; apply sub_eq_zero.mp; simpa only [hz0,Int.cast_zero] using he

/-- Worst-entry row bound for the genuine characters. There are at most `B²`
points and every off-diagonal difference has period at most `B²`. -/
theorem gram_row {B : ℕ} (N : ℕ) {t : ℚ} (ht : t ∈ fractions B) :
    (∑ u ∈ fractions B, ‖∑ n ∈ MidpointCombGram773.box N, e (((u:ℝ)-(t:ℝ))*(n:ℝ))‖) ≤
      2*(N:ℝ)+1+(B:ℝ)^4 := by
  classical
  let T := fractions B
  let G (u : ℚ) := ‖∑ n ∈ MidpointCombGram773.box N, e (((u:ℝ)-(t:ℝ))*(n:ℝ))‖
  have hdiag : G t = 2*(N:ℝ)+1 := by
    simp only [G,sub_self,zero_mul,e_zero,sum_const,nsmul_eq_mul,mul_one]
    rw [Complex.norm_natCast,box_card]; push_cast; rfl
  have hoff (u : ℚ) (hu : u ∈ T.erase t) : G u ≤ (B:ℝ)^2 := by
    obtain ⟨hne,hu⟩ := mem_erase.mp hu
    obtain ⟨hu0,hu1,huB⟩ := mem_fractions.mp hu
    obtain ⟨ht0,ht1,htB⟩ := mem_fractions.mp ht
    have hp := incomplete_period N (u-t) (nonresonant ⟨hu0,hu1⟩ ⟨ht0,ht1⟩ hne)
    rw [Rat.cast_sub] at hp
    have hden : (u-t).den ≤ B^2 := (Nat.le_of_dvd (Nat.mul_pos u.den_pos t.den_pos) (Rat.sub_den_dvd u t)).trans
      (by simpa only [sq] using Nat.mul_le_mul huB htB)
    exact hp.trans (by exact_mod_cast hden)
  have hcard : (T.erase t).card ≤ B^2 := (card_le_card (erase_subset ..)).trans (card_fractions _)
  have hsum : (∑ u ∈ T.erase t, G u) ≤ (B:ℝ)^4 := calc
    _ ≤ ((T.erase t).card:ℝ)*B^2 := by simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ hoff
    _ ≤ (B:ℝ)^2*B^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
    _ = _ := by ring
  change (∑ u ∈ T,G u) ≤ _
  rw [← sum_erase_add T G ht,hdiag]; linarith

private theorem coefficient_energy {N : ℕ} (f : ℤ → ℂ) (hf : slot N f) (p n : ℤ) :
    energy (MidpointCombGram773.box (2*N) ×ˢ MidpointCombGram773.box (2*N)) (lift (mid f p n)) ≤
      (4*(N:ℝ)+1)^2 := by
  let S := MidpointCombGram773.box (2*N)
  have hm (s : ℤ) : ‖mid f p n s‖ ≤ 1 := by
    rw [mid, norm_mul]; exact mul_le_one₀ (hf.1 _) (norm_nonneg _) (hf.1 _)
  have hxy (x : ℤ × ℤ) : ‖lift (mid f p n) x‖^2 ≤ 1 := by
    rw [lift,norm_mul,Complex.norm_conj]
    exact pow_le_one₀ (by positivity) (mul_le_one₀ (hm _) (norm_nonneg _) (hm _))
  calc
    _ ≤ ∑ _x ∈ S ×ˢ S, (1:ℝ) := sum_le_sum fun x _ => hxy x
    _ = _ := by simp [S,box_card]; ring

/-- Packed mass of one parity of the actual midpoint diagonal, with constants
valid even outside the short-height regime. No large-sieve hypothesis. -/
theorem diag_frame (B N : ℕ) (f : ℤ → ℂ) (hf : slot N f) (p : ℤ) :
    (∑ t ∈ fractions B, diag N f p (t:ℝ)) ≤
      (2*(N:ℝ)+1+(B:ℝ)^4) * ((2*(N:ℝ)+1)*(4*(N:ℝ)+1)^2) := by
  classical
  let T := (fractions B).image ((↑) : ℚ → ℝ)
  have inj := (Rat.cast_injective (α:=ℝ)).injOn (s:=(fractions B : Set ℚ))
  have hp := diag_packing N f p T (2*(N:ℝ)+1+(B:ℝ)^4) (by positivity) (by
    rintro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    dsimp only [T]; rw [sum_image inj]; exact gram_row N hu)
  dsimp only [T] at hp
  rw [sum_image inj] at hp
  apply hp.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [nsmul_eq_mul,box_card,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
    sum_le_card_nsmul (MidpointCombGram773.box N) _ _ (fun n _ => coefficient_energy f hf p n)

/-- At short height the genuine diagonal has at most `300 N⁴` packed mass per parity. -/
theorem diag_packed {B N : ℕ} (hN : 0 < N) (hfit : B^4 ≤ N) (f : ℤ → ℂ) (hf : slot N f) (p : ℤ) :
    (∑ t ∈ fractions B, diag N f p (t:ℝ)) ≤ 300*(N:ℝ)^4 := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hfit' : (B:ℝ)^4 ≤ N := by exact_mod_cast hfit
  apply (diag_frame B N f hf p).trans
  calc
    _ ≤ (4*(N:ℝ))*((3*(N:ℝ))*(5*(N:ℝ))^2) := by gcongr <;> linarith
    _ = _ := by ring

/-- Integer-periodicity of the actual unnormalized diagonal (both coordinates
of the lifted midpoint kernel are unchanged). -/
theorem diag_add_int (N : ℕ) (f : ℤ → ℂ) (p : ℤ) (t : ℝ) (m : ℤ) :
    diag N f p (t+(m:ℝ)) = diag N f p t := by
  have he : (fun n : ℤ => e ((t+(m:ℝ))*(n:ℝ))) = (fun n : ℤ => e (t*(n:ℝ))) := by
    funext n; rw [add_mul,e_add,← Int.cast_mul,e_int,mul_one]
  unfold MidpointCombGram773.diag; rw [he]

theorem diag_fract (N : ℕ) (f : ℤ → ℂ) (p : ℤ) (q : ℚ) :
    diag N f p ((Int.fract q:ℚ):ℝ) = diag N f p (q:ℝ) := by
  rw [Int.fract, Rat.cast_sub, Rat.cast_intCast, sub_eq_add_neg, ← Int.cast_neg, diag_add_int]

/-- Exact unnormalized high-difference sum for one comb, definitionally equal
to `P773LowComb.diagSum N d r J f` (without importing the low-comb proof). -/
def sampledDiag (N d r J : ℕ) (f : ℤ → ℂ) : ℝ :=
  ∑ k ∈ (range d).filter (fun k => J < d / d.gcd k), ∑ i ∈ range r, ∑ p : Fin 2,
    (diag N f p.val ((i:ℝ)/r+(k:ℝ)/d) + diag N f p.val ((k:ℝ)/d-(i:ℝ)/r))

/-- Transfer a packed-mass bound at the canonical points to the **literal**
real arguments of the two diagonal terms. One factor two is for the two
complementary marginals, one for the signs, and one for parity. -/
theorem sampled_diag_of_packed {E : Finset α} {r a b : α → ℕ} {H K N : ℕ} (h : Spread E r a b H K)
    (hτ : ∀ s, 0 < s → s ≤ H^3 → s.divisors.card ≤ K) (J : ℕ) (f : ℤ → ℂ) {A : ℝ}
    (hA : ∀ p : Fin 2, (∑ t ∈ fractions (H^3), diag N f p.val (t:ℝ)) ≤ A) :
    (∑ c ∈ E, sampledDiag N (a c*b c) (r c) J f) * Real.sqrt J ≤ 8*(H:ℝ)*K^2*A := by
  let F (t : ℚ) := ∑ p : Fin 2, diag N f p.val (t:ℝ)
  let S (σ : ℤ) := ∑ c ∈ E, ∑ x ∈ indices (r c) (a c*b c) J, F (sample σ (r c) (a c*b c) x)
  have hF (t : ℚ) : 0 ≤ F t := sum_nonneg fun p _ => energy_nonneg _ _
  have hmass : (∑ t ∈ fractions (H^3), F t) ≤ 2*A := by
    dsimp only [F]; rw [sum_comm]
    calc _ ≤ ∑ _p : Fin 2, A := sum_le_sum fun p _ => hA p
         _ = _ := by simp
  have hsign (σ : ℤ) (hs : σ=1 ∨ σ= -1) : S σ * Real.sqrt J ≤ (2*(H:ℝ)*K^2)*(2*A) :=
    (high_packing h hτ J hs F hF).trans (mul_le_mul_of_nonneg_left hmass (by positivity))
  have heq : (∑ c ∈ E, sampledDiag N (a c*b c) (r c) J f) = S 1 + S (-1) := by
    dsimp only [S]; rw [← sum_add_distrib]; apply sum_congr rfl; intro c _
    rw [← sum_add_distrib,indices,sum_product]
    unfold sampledDiag
    apply sum_congr rfl; intro k _; apply sum_congr rfl; intro i _
    simp only [sum_add_distrib,F,sample,diag_fract,Rat.cast_add,Rat.cast_div,Rat.cast_neg,Rat.cast_natCast,
      one_mul,neg_one_mul,Int.cast_neg,Int.cast_natCast,neg_div,sub_eq_add_neg,add_comm ((i:ℝ)/r c)]
  rw [heq,add_mul]
  calc _ ≤ _ := add_le_add (hsign 1 (Or.inl rfl)) (hsign (-1) (Or.inr rfl))
       _ = _ := by ring

/-- High-denominator sampled midpoint energy for an arbitrary short coefficient
height `H`: no packing or orthogonality hypothesis remains. -/
theorem high_diag_packing {E : Finset α} {r a b : α → ℕ} {H K N : ℕ} (hN : 0 < N) (hfit : H^12 ≤ N)
    (h : Spread E r a b H K) (hτ : ∀ s, 0 < s → s ≤ H^3 → s.divisors.card ≤ K)
    (J : ℕ) (f : ℤ → ℂ) (hf : slot N f) :
    (∑ c ∈ E, sampledDiag N (a c*b c) (r c) J f) * Real.sqrt J ≤ 2400*(H:ℝ)*K^2*N^4 := by
  have hfit' : (H^3)^4 ≤ N := by simpa only [← pow_mul] using hfit
  exact (sampled_diag_of_packed h hτ J f (fun p => diag_packed hN hfit' f hf p.val)).trans_eq (by ring)

private theorem high_pack_density {E : Finset α} {r a b : α → ℕ} {C P K N J D : ℕ} (hP : 0 < P) (hN : N=P^32)
    (hlarge : C^12 ≤ P^8) (hE : P^2 ≤ D*K) (h : Spread E r a b (C*P^2) K)
    (hτ : ∀ s, 0 < s → s ≤ C^3*P^6 → s.divisors.card ≤ K) (hJ : 1 ≤ J)
    (f : ℤ → ℂ) (hf : slot N f) :
    (∑ c ∈ E, sampledDiag N (a c*b c) (r c) J f) ≤
      2400*(C:ℝ)*D*N^4*K^3 / Real.sqrt J := by
  have fit : (C*P^2)^12 ≤ N := calc
    _ = C^12*P^24 := by ring
    _ ≤ P^8*P^24 := Nat.mul_le_mul_right _ hlarge
    _ = _ := by rw [hN]; ring
  have hτ' : ∀ s, 0 < s → s ≤ (C*P^2)^3 → s.divisors.card ≤ K := by
    intro s hs hle; apply hτ s hs; convert hle using 1; ring
  have hNpos : 0 < N := hN ▸ pow_pos hP _
  have hE' : (P:ℝ)^2 ≤ D*K := by exact_mod_cast hE
  apply (le_div_iff₀ (Real.sqrt_pos_of_pos (by exact_mod_cast (show 0 < J by omega)))).mpr
  apply (high_diag_packing hNpos fit h hτ' J f hf).trans
  push_cast
  calc _ = (2400*(C:ℝ)*K^2*N^4)*P^2 := by ring
       _ ≤ (2400*(C:ℝ)*K^2*N^4)*(D*K) := mul_le_mul_of_nonneg_left hE' (by positivity)
       _ = _ := by ring

/-- **Native height `N=P^32`, large `P`.** The only largeness condition is
`C^12 ≤ P^8`, automatic eventually for fixed `C`. The density hypothesis is
written without rounding: `P² ≤ #E * K`. The conclusion has loss `K³` and no
additive endpoint error, uniformly in `J ≥ 1`. -/
theorem high_pack {E : Finset α} {r a b : α → ℕ} {C P K N J : ℕ} (hP : 0 < P) (hN : N=P^32)
    (hlarge : C^12 ≤ P^8) (hE : P^2 ≤ E.card*K) (h : Spread E r a b (C*P^2) K)
    (hτ : ∀ s, 0 < s → s ≤ C^3*P^6 → s.divisors.card ≤ K) (hJ : 1 ≤ J)
    (f : ℤ → ℂ) (hf : slot N f) :
    (∑ c ∈ E, sampledDiag N (a c*b c) (r c) J f) ≤
      2400*(C:ℝ)*E.card*N^4*K^3 / Real.sqrt J := high_pack_density hP hN hlarge hE h hτ hJ f hf

/-- Version with the *rounded-down natural-number* cardinality hypothesis
`P² / K ≤ #E`, rather than the unrounded density inequality. -/
theorem high_pack_nat_div {E : Finset α} {r a b : α → ℕ} {C P K N J : ℕ} (hP : 0 < P) (hN : N=P^32)
    (hlarge : C^12 ≤ P^8) (hE : P^2/K ≤ E.card) (h : Spread E r a b (C*P^2) K)
    (hτ : ∀ s, 0 < s → s ≤ C^3*P^6 → s.divisors.card ≤ K) (hJ : 1 ≤ J)
    (f : ℤ → ℂ) (hf : slot N f) :
    (∑ c ∈ E, sampledDiag N (a c*b c) (r c) J f) ≤
      4800*(C:ℝ)*E.card*N^4*K^3 / Real.sqrt J := by
  classical
  rcases E.eq_empty_or_nonempty with rfl|hne
  · simp
  have hc := card_pos.mpr hne
  obtain ⟨c,hm⟩ := hne
  have hmem : c ∈ E.filter (fun x => a x = a c) := mem_filter.mpr ⟨hm,rfl⟩
  have hK : 0 < K := (card_pos.mpr ⟨c,hmem⟩).trans_le (h.a_cap (a c))
  have he : P^2 ≤ (2*E.card)*K := ((Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_of_le hE)).le.trans
    (Nat.mul_le_mul_right K (by omega))
  exact (high_pack_density hP hN hlarge he h hτ hJ f hf).trans_eq (by push_cast; ring)

/-- Direct expanded native statement; the two coprimalities involving the stride
suffice. No condition on the joint distribution of the complementary legs. -/
theorem high_pack_explicit {E : Finset α} {r a b : α → ℕ} {C P K N J : ℕ} (hP : 0 < P) (hN : N=P^32)
    (hlarge : C^12 ≤ P^8) (hE : P^2 ≤ E.card*K)
    (hr : ∀ c ∈ E, 0 < r c ∧ r c ≤ C*P^2) (ha : ∀ c ∈ E, 0 < a c ∧ a c ≤ C*P^2)
    (hb : ∀ c ∈ E, 0 < b c ∧ b c ≤ C*P^2) (hco : ∀ c ∈ E, (r c).Coprime (a c) ∧ (r c).Coprime (b c))
    (hma : ∀ v, (E.filter (fun c => a c=v)).card ≤ K) (hmb : ∀ v, (E.filter (fun c => b c=v)).card ≤ K)
    (hτ : ∀ s, 0 < s → s ≤ C^3*P^6 → s.divisors.card ≤ K) (hJ : 1 ≤ J) (f : ℤ → ℂ) (hf : slot N f) :
    (∑ c ∈ E, let d := a c*b c
      ∑ k ∈ (range d).filter (fun k => J < d / d.gcd k), ∑ i ∈ range (r c), ∑ p : Fin 2,
        (diag N f p.val ((i:ℝ)/(r c)+(k:ℝ)/d) + diag N f p.val ((k:ℝ)/d-(i:ℝ)/(r c)))) ≤
      2400*(C:ℝ)*E.card*N^4*K^3 / Real.sqrt J :=
  high_pack hP hN hlarge hE ⟨fun c hc => mem_Ioc.mpr (hr c hc),fun c hc => mem_Ioc.mpr (ha c hc),
    fun c hc => mem_Ioc.mpr (hb c hc),fun c hc => Nat.coprime_mul_iff_right.mpr (hco c hc),hma,hmb⟩ hτ hJ f hf

/-- A literal **real** cutoff is also allowed, with no restriction to perfect
squares or integer values. The `4800` allows for rounding `J` to `⌊J⌋`. -/
theorem high_pack_real {E : Finset α} {r a b : α → ℕ} {C P K N : ℕ} (hP : 0 < P) (hN : N=P^32)
    (hlarge : C^12 ≤ P^8) (hE : P^2 ≤ E.card*K) (h : Spread E r a b (C*P^2) K)
    (hτ : ∀ s, 0 < s → s ≤ C^3*P^6 → s.divisors.card ≤ K) {J : ℝ} (hJ : 1 ≤ J) (f : ℤ → ℂ) (hf : slot N f) :
    (∑ c ∈ E, let d := a c*b c
      ∑ k ∈ (range d).filter (fun k => J < ((d / d.gcd k : ℕ):ℝ)), ∑ i ∈ range (r c), ∑ p : Fin 2,
        (diag N f p.val ((i:ℝ)/(r c)+(k:ℝ)/d) + diag N f p.val ((k:ℝ)/d-(i:ℝ)/(r c)))) ≤
      4800*(C:ℝ)*E.card*N^4*K^3 / Real.sqrt J := by
  have hj0 : 0 ≤ J := zero_le_one.trans hJ
  have hm : 1 ≤ ⌊J⌋₊ := (Nat.one_le_floor_iff _).mpr hJ
  have hmp : (0:ℝ) < (⌊J⌋₊:ℝ) := by exact_mod_cast (show 0 < ⌊J⌋₊ by omega)
  have hmr : (1:ℝ) ≤ (⌊J⌋₊:ℝ) := by exact_mod_cast hm
  have hsq : Real.sqrt J ≤ 2*Real.sqrt (⌊J⌋₊:ℝ) := by
    apply Real.sqrt_le_iff.mpr; refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hmp.le]; linarith [Nat.lt_floor_add_one J]
  simp_rw [← Nat.floor_lt hj0]
  let L := ∑ c ∈ E, sampledDiag N (a c*b c) (r c) ⌊J⌋₊ f
  change L ≤ _
  have hL : 0 ≤ L := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg
    fun _ _ => add_nonneg (energy_nonneg _ _) (energy_nonneg _ _)
  have hbase := (le_div_iff₀ (Real.sqrt_pos.mpr hmp)).mp (high_pack hP hN hlarge hE h hτ hm f hf)
  apply (le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr
  calc
    L * Real.sqrt J ≤ L*(2*Real.sqrt (⌊J⌋₊:ℝ)) := mul_le_mul_of_nonneg_left hsq hL
    _ = 2*(L*Real.sqrt (⌊J⌋₊:ℝ)) := by ring
    _ ≤ 2*(2400*(C:ℝ)*E.card*N^4*K^3) := mul_le_mul_of_nonneg_left hbase (by norm_num)
    _ = _ := by ring

end
end P773HighPack
