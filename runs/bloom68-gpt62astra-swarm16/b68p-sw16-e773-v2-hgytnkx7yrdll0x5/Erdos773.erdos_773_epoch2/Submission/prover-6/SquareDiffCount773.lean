import Mathlib

/-! # Counting distinct differences of squares in a dense dyadic set

Use the injective factor pair `(n-n',n+n')` when `n>n'`. A fiber of the
product map at `xy` has size at most `τ(xy) ≤ τ(x)τ(y)`. Summing over the
factor box therefore needs just the first moment of the divisor function on
each axis, rather than a worst-case divisor bound.
-/

namespace Erdos773.RowRays

open Finset

/-- Square as an integer (in particular all subsequent subtractions are signed). -/
def sqZ (n : ℕ) : ℤ := (n : ℤ)^2

/-- The actual set of signed square differences. -/
def squareDiffs (S : Finset ℕ) : Finset ℤ :=
  (S ×ˢ S).image fun p => sqZ p.1 - sqZ p.2

@[simp] theorem mem_squareDiffs {S : Finset ℕ} {r : ℤ} :
    r ∈ squareDiffs S ↔ ∃ n ∈ S, ∃ m ∈ S, sqZ n - sqZ m = r := by
  simp only [squareDiffs,mem_image,Prod.exists,mem_product]
  grind

theorem abs_of_mem_squareDiffs {M : ℕ} {T : Finset ℕ} (hT : T ⊆ Icc M (2*M))
    {r : ℤ} (hr : r ∈ squareDiffs T) : |r| ≤ 4*(M:ℤ)^2 := by
  obtain ⟨n,hn,m,hm,rfl⟩ := mem_squareDiffs.mp hr
  have bound (i : ℕ) (hi : i ∈ T) : sqZ i ≤ 4*(M:ℤ)^2 := by
    have h : (i:ℤ) ≤ 2*M := by exact_mod_cast (mem_Icc.mp (hT hi)).2
    dsimp [sqZ]; nlinarith [mul_self_le_mul_self (Int.natCast_nonneg i) h]
  have hn' := bound _ hn
  have hm' := bound _ hm
  rw [abs_le]; dsimp [sqZ] at *
  constructor <;> nlinarith [sq_nonneg (m:ℤ), sq_nonneg (n:ℤ)]

private theorem tau_mul_le (x y : ℕ) :
    (x*y).divisors.card ≤ x.divisors.card * y.divisors.card := by
  rw [← card_product]
  apply card_le_card_of_surjOn (fun p : ℕ × ℕ => p.1*p.2)
  intro d hd
  obtain ⟨hdv,hn⟩ := Nat.mem_divisors.mp hd
  obtain ⟨u,v,hu,hv,he⟩ := exists_dvd_and_dvd_of_dvd_mul hdv
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hn
  exact ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,hx⟩,
    Nat.mem_divisors.mpr ⟨hv,hy⟩⟩,he.symm⟩

/-- Divisor first moment on an initial interval of positive integers. -/
theorem sum_tau_le (H : ℕ) :
    (∑ n ∈ Icc 1 H, (n.divisors.card:ℝ)) ≤ H*(1 + Real.log H) := by
  have hsum : (∑ n ∈ Icc 1 H, n.divisors.card) = ∑ d ∈ Icc 1 H, H/d := by
    have hdiv (n : ℕ) (hn : n ∈ Icc 1 H) : n.divisors = (Icc 1 H).filter (· ∣ n) := by
      ext d
      obtain ⟨hn₀,hnH⟩ := mem_Icc.mp hn
      simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn₀,(Nat.le_of_dvd hn₀ h.1).trans hnH⟩,h.1⟩,
        fun h => ⟨h.2,by omega⟩⟩
    have hmult (d : ℕ) : ((Icc 1 H).filter (d ∣ ·)).card = H/d := by
      rw [← Nat.card_multiples' H d]
      congr 1; ext n
      simp only [mem_filter,mem_Icc,mem_range]; omega
    calc
      _ = ∑ n ∈ Icc 1 H, ∑ d ∈ Icc 1 H, if d ∣ n then 1 else 0 := by
        apply sum_congr rfl; intro n hn; rw [hdiv n hn,card_filter]
      _ = ∑ d ∈ Icc 1 H, ∑ n ∈ Icc 1 H, if d ∣ n then 1 else 0 := sum_comm
      _ = _ := sum_congr rfl (fun d _ => by rw [← card_filter, hmult])
  calc
    _ = ∑ d ∈ Icc 1 H, ((H/d:ℕ):ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ d ∈ Icc 1 H, (H:ℝ)*(d:ℝ)⁻¹ := sum_le_sum fun d _ => by
      simpa only [div_eq_mul_inv] using (Nat.cast_div_le (m:=H) (n:=d) (α:=ℝ))
    _ = (H:ℝ)*(harmonic H:ℝ) := by simp [harmonic_eq_sum_Icc,mul_sum]
    _ ≤ _ := by gcongr; exact harmonic_le_one_add_log H

private abbrev key (p : ℕ × ℕ) := p.1*p.2

/-- Cauchy on the actual product fibers of *any* subset of a positive box. -/
theorem positive_product_count {H D : ℕ} (P : Finset (ℕ × ℕ))
    (hP : P ⊆ Icc 1 H ×ˢ Icc 1 D) :
    (P.card:ℝ)^2 ≤ ((P.image (fun p => p.1*p.2)).card:ℝ) *
      (H*(1+Real.log H)) * (D*(1+Real.log D)) := by
  classical
  let R := P.image key
  let f (k : ℕ) := (P.filter (fun p => key p = k)).card
  have hmap (p : ℕ × ℕ) (hp : p ∈ P) : key p ∈ R := mem_image_of_mem _ hp
  have hf {p : ℕ × ℕ} (hp : p ∈ P) : f (key p) ≤ p.1.divisors.card * p.2.divisors.card := by
    apply le_trans _ (tau_mul_le ..)
    obtain ⟨hx,hy⟩ := mem_product.mp (hP hp)
    have hxy : key p ≠ 0 := mul_ne_zero (by have := (mem_Icc.mp hx).1; omega)
      (by have := (mem_Icc.mp hy).1; omega)
    apply card_le_card_of_injOn Prod.fst
    · intro b hb
      have he := (mem_filter.mp hb).2
      exact Nat.mem_divisors.mpr ⟨show b.1 ∣ key p by rw [← he]; exact dvd_mul_right .., hxy⟩
    · rintro ⟨u,v⟩ huv ⟨u',v'⟩ huv' (he : u=u'); subst u'
      have hkey := (mem_filter.mp huv).2.trans (mem_filter.mp huv').2.symm
      have hu := (mem_Icc.mp (mem_product.mp (hP (mem_filter.mp huv).1)).1).1
      exact Prod.ext rfl (Nat.mul_left_cancel hu hkey)
  have hcs : P.card^2 ≤ R.card * ∑ p ∈ P, f (key p) := calc
    _ = (∑ k ∈ R, f k)^2 := by rw [card_eq_sum_card_fiberwise hmap]
    _ ≤ R.card * ∑ k ∈ R, (f k)^2 := sq_sum_le_card_mul_sum_sq
    _ = _ := by
      congr 1
      rw [← sum_fiberwise_of_maps_to' hmap f]
      apply sum_congr rfl; intro k _; simp [f,pow_two]
  have henergy : (∑ p ∈ P, f (key p)) ≤
      (∑ x ∈ Icc 1 H, x.divisors.card)*(∑ y ∈ Icc 1 D, y.divisors.card) := calc
    _ ≤ ∑ p ∈ P, p.1.divisors.card*p.2.divisors.card := sum_le_sum (fun _ => hf)
    _ ≤ ∑ p ∈ Icc 1 H ×ˢ Icc 1 D, p.1.divisors.card*p.2.divisors.card :=
      sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => Nat.zero_le _)
    _ = _ := by rw [sum_product, sum_mul_sum]
  have hnat := hcs.trans (Nat.mul_le_mul_left R.card henergy)
  calc
    _ ≤ (R.card:ℝ) * ((∑ x ∈ Icc 1 H, (x.divisors.card:ℝ)) *
        (∑ y ∈ Icc 1 D, (y.divisors.card:ℝ))) := by exact_mod_cast hnat
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact mul_le_mul (sum_tau_le H) (sum_tau_le D) (sum_nonneg (fun _ _ => Nat.cast_nonneg _))
        ((sum_nonneg (s := Icc 1 H) fun x _ => Nat.cast_nonneg (α:=ℝ) x.divisors.card).trans
          (sum_tau_le H))

/-- Fourth moment form of the square-difference count, uniform in the subset.
Zero and negative differences are allowed in the output set. -/
theorem squareDiffs_count {M : ℕ} (hM : 0 < M) {T : Finset ℕ} (hT : T ⊆ Icc M (2*M)) :
    (T.card:ℝ)^4 ≤ 256 * (M:ℝ)^2 * (1+Real.log (4*(M:ℝ)))^2 * (squareDiffs T).card := by
  classical
  have hMr : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hlog : 1 ≤ 1+Real.log (4*(M:ℝ)) := by linarith [Real.log_nonneg (by linarith : 1 ≤ 4*(M:ℝ))]
  rcases le_or_gt 2 T.card with htwo | hfew
  · let P := T.offDiag.filter fun p => p.2 < p.1
    have hsize : T.card^2 ≤ 4*P.card := by
      have hle : (T.offDiag.filter (fun p => ¬ p.2 < p.1)).card ≤ P.card := by
        apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
        rintro ⟨n,m⟩ hh
        obtain ⟨hmem,hord⟩ := mem_filter.mp hh
        obtain ⟨hn,hm,hne⟩ := mem_offDiag.mp hmem
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hm,hn,hne.symm⟩,by change n < m; omega⟩
      have hparts := T.offDiag.card_filter_add_card_filter_not fun p => p.2 < p.1
      change P.card + _ = _ at hparts
      rw [offDiag_card] at hparts
      have hmul := Nat.mul_le_mul_right T.card htwo
      rw [pow_two]; omega
    let pack (p : ℕ × ℕ) := (p.1-p.2, p.1+p.2)
    let C := P.image pack
    have hP {n m : ℕ} (h : (n,m) ∈ P) : n ∈ T ∧ m ∈ T ∧ m < n :=
      ⟨(mem_offDiag.mp (mem_filter.mp h).1).1,(mem_offDiag.mp (mem_filter.mp h).1).2.1,
        (mem_filter.mp h).2⟩
    have hC : C.card = P.card := by
      apply card_image_iff.mpr
      rintro ⟨n,m⟩ h ⟨n',m'⟩ h' heq
      have h₁ : n-m=n'-m' := congrArg Prod.fst heq
      have h₂ : n+m=n'+m' := congrArg Prod.snd heq
      have := (hP h).2.2; have := (hP h').2.2
      exact Prod.ext (by omega) (by omega)
    have hbox : C ⊆ Icc 1 (4*M) ×ˢ Icc 1 (4*M) := by
      intro b hb; obtain ⟨⟨n,m⟩,h,rfl⟩ := mem_image.mp hb
      obtain ⟨hn,hm,hlt⟩ := hP h
      have := (mem_Icc.mp (hT hn)).2; have := (mem_Icc.mp (hT hm)).2
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp [pack]; omega,by dsimp [pack]; omega⟩,
        mem_Icc.mpr ⟨by dsimp [pack]; omega,by dsimp [pack]; omega⟩⟩
    have himg : (C.image key).card ≤ (squareDiffs T).card := by
      apply card_le_card_of_injOn (fun b : ℕ => (b:ℤ)) _ Nat.cast_injective.injOn
      intro b hb
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
      obtain ⟨⟨n,m⟩,h,rfl⟩ := mem_image.mp hp
      obtain ⟨hn,hm,hlt⟩ := hP h
      apply mem_squareDiffs.mpr ⟨n,hn,m,hm,?_⟩
      dsimp [key,pack,sqZ]; push_cast [Nat.cast_sub hlt.le]; ring
    have hc := positive_product_count C hbox
    rw [hC] at hc
    push_cast at hc
    have hc' : (P.card:ℝ)^2 ≤ (squareDiffs T).card * (4*(M:ℝ)*(1+Real.log (4*(M:ℝ))))^2 := by
      rw [← mul_assoc, ← mul_assoc] at hc
      calc
        _ ≤ ((C.image key).card:ℝ)*(4*(M:ℝ)*(1+Real.log (4*(M:ℝ))))^2 := hc.trans_eq (by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast himg) (sq_nonneg _)
    have hs : (T.card:ℝ)^2 ≤ 4*P.card := by exact_mod_cast hsize
    calc
      _ = ((T.card:ℝ)^2)^2 := by ring
      _ ≤ (4*(P.card:ℝ))^2 := pow_le_pow_left₀ (sq_nonneg _) hs _
      _ = 16*(P.card:ℝ)^2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hc' (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring)
  · rcases T.eq_empty_or_nonempty with rfl | hne
    · simp [squareDiffs]
    obtain ⟨n,hn⟩ := hne
    have h0 : 0 ∈ squareDiffs T := mem_squareDiffs.mpr ⟨n,hn,n,hn,sub_self _⟩
    have hR : (1:ℝ) ≤ (squareDiffs T).card := by exact_mod_cast card_pos.mpr ⟨0,h0⟩
    have hTc : T.card=1 := by have := card_pos.mpr ⟨n,hn⟩; omega
    rw [hTc]; norm_num
    calc
      (1:ℝ) ≤ 256 * 1^2 * 1^2 * 1 := by norm_num
      _ ≤ _ := by gcongr

/-- Density form: `≥ M² / (256 J⁴ (1+log(4M))²)` **distinct** multipliers,
with no divisor-maximum or primality hypothesis. -/
theorem rich_squareDiffs {M J : ℕ} (hM : 0 < M) {T : Finset ℕ} (hT : T ⊆ Icc M (2*M))
    (hd : M ≤ J*T.card) : (M:ℝ)^2 ≤ 256*(J:ℝ)^4*(1+Real.log (4*(M:ℝ)))^2*(squareDiffs T).card := by
  have hd' : (M:ℝ) ≤ J*T.card := by exact_mod_cast hd
  apply le_of_mul_le_mul_left (a := (M:ℝ)^2) _ (by positivity)
  calc
    _ = (M:ℝ)^4 := by ring
    _ ≤ ((J:ℝ)*T.card)^4 := pow_le_pow_left₀ (Nat.cast_nonneg M) hd' _
    _ = (J:ℝ)^4*(T.card:ℝ)^4 := mul_pow ..
    _ ≤ _ := (mul_le_mul_of_nonneg_left (squareDiffs_count hM hT) (by positivity : 0 ≤ (J:ℝ)^4)).trans_eq (by ring)

/-- Natural-number budget form for an integer log allowance `B`. -/
theorem rich_squareDiffs_nat {M J B : ℕ} (hM : 0 < M) {T : Finset ℕ} (hT : T ⊆ Icc M (2*M))
    (hd : M ≤ J*T.card) (hlog : 1+Real.log (4*(M:ℝ)) ≤ B) :
    M^2 ≤ (256*J^4*B^2)*(squareDiffs T).card := by
  have hpos : 0 ≤ 1+Real.log (4*(M:ℝ)) := by
    have h1 : (1:ℝ) ≤ M := by exact_mod_cast hM
    linarith [Real.log_nonneg (by linarith : 1 ≤ 4*(M:ℝ))]
  have hh := (rich_squareDiffs hM hT hd).trans (show _ ≤
      (256*(J:ℝ)^4*(B:ℝ)^2)*(squareDiffs T).card by gcongr)
  exact_mod_cast hh

end Erdos773.RowRays
