import Submission.Cubes.Block
import Submission.Cubes.Packing

/-! A finite cover of forbidden sets, recording the primitive matching ratio
before allowing arbitrary common dilations. -/
namespace CubeCount
open Finset CubeTransfer
noncomputable section
variable {x y z w N r s : ℕ}

def cutoff (N : ℕ) := 7*N^2

def top (N : ℕ) := Nat.findGreatest (fun r ↦ r^3 ≤ cutoff N) (cutoff N)

lemma top_cube (N : ℕ) : (top N)^3 ≤ cutoff N :=
  Nat.findGreatest_spec (P := fun r ↦ r^3 ≤ cutoff N) (Nat.zero_le (cutoff N)) (by simp)

lemma le_top (h : r^3 ≤ cutoff N) : r ≤ top N :=
  Nat.le_findGreatest (P:=fun r ↦ r^3 ≤ cutoff N)
    ((Nat.le_self_pow (show 3 ≠ 0 by decide) r).trans h) h

lemma top_le (N : ℕ) : top N ≤ cutoff N :=
  (Nat.le_self_pow (show 3 ≠ 0 by decide) _).trans (top_cube N)

def ratios (r : ℕ) := (Ico 1 r).filter r.Coprime

def primitive (N : ℕ) := (Icc 1 (top N)).biUnion fun r ↦
  (ratios r).biUnion fun s ↦ (rays N r s).image (readRay r s)

def masks (N : ℕ) := (Icc 1 N).biUnion fun d ↦
  (primitive (N/d)).image (fun F ↦ F.image (d * ·))

lemma prim_mem (h : Edge N x y z w) (hp : Prim (face x y z w)) :
    face x y z w ∈ primitive N := by
  obtain ⟨r,hr,e,s,hs,h',hc,P,hP,he⟩ := h.cover hp
  exact mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨hr,le_top e⟩,
    mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨mem_Ico.mpr ⟨hs,h'⟩,hc⟩,
      mem_image.mpr ⟨P,hP,he⟩⟩⟩

lemma masks_mem (h : Edge N x y z w) : face x y z w ∈ masks N := by
  obtain ⟨hx,hxy,hyz,hzw,hw,e⟩ := h
  let d := Nat.gcd x (Nat.gcd y (Nat.gcd z w))
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hx
  have he : Nat.gcd x (Nat.gcd y (Nat.gcd z w)) = d := rfl
  have dd : d ∣ Nat.gcd x (Nat.gcd y (Nat.gcd z w)) := dvd_refl _
  obtain ⟨ha,hb,hc,hf⟩ := (Nat.dvd_gcd_iff.mp dd).imp_right fun h ↦
    (Nat.dvd_gcd_iff.mp h).imp_right Nat.dvd_gcd_iff.mp
  have hd' := Nat.le_of_dvd hx ha
  refine mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨hd,by omega⟩,?_⟩
  obtain ⟨a,ea⟩ := ha; obtain ⟨b,eb⟩ := hb; obtain ⟨c,ec⟩ := hc; obtain ⟨f,ef⟩ := hf
  simp only [ea,eb,ec,ef] at he hxy hyz hzw e ⊢
  rw [ea] at hx; rw [ef] at hw
  rw [mul_lt_mul_iff_right₀ hd] at hxy hzw
  rw [mul_le_mul_iff_right₀ hd] at hyz
  rw [Nat.gcd_mul_left,Nat.gcd_mul_left,Nat.gcd_mul_left] at he
  have hp := Nat.eq_of_mul_eq_mul_left hd (he.trans (mul_one _).symm)
  simp only [mul_pow, ← mul_add, mul_right_inj' (pow_ne_zero 3 hd.ne')] at e
  have he' : Edge (N/d) a b c f := ⟨Nat.pos_of_mul_pos_left hx,hxy,hyz,hzw,
    (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm]),e⟩
  have pr : Prim (face a b c f) := by
    intro k hk
    simp [face] at hk
    rw [← hp]
    exact Nat.dvd_gcd hk.1 (Nat.dvd_gcd hk.2.1 (Nat.dvd_gcd hk.2.2.1 hk.2.2.2))
  exact mem_image.mpr ⟨_,prim_mem he' pr, by simp [face]⟩

lemma opposite {a b c d : ℕ} (e : a^3+b^3=c^3+d^3)
    (ha : a < c) (hb : a < d) : c < b ∧ d < b := by
  have h := Nat.pow_lt_pow_left ha (show 3 ≠ 0 by decide)
  have k := Nat.pow_lt_pow_left hb (show 3 ≠ 0 by decide)
  constructor
  · by_contra! hc; have := Nat.pow_le_pow_left hc 3; omega
  · by_contra! hd; have := Nat.pow_le_pow_left hd 3; omega

lemma not_safe {Y : Finset ℕ} (h : Y ⊆ Icc 1 N) (hs : ¬Safe Y) :
    ∃ x y z w, Edge N x y z w ∧ face x y z w ⊆ Y := by
  unfold Safe at hs; push Not at hs
  obtain ⟨a,ha,b,hb,c,hc,d,hd,e,ne⟩ := hs
  have sort {a b c d : ℕ} (ha : a ∈ Y) (hb : b ∈ Y) (hc : c ∈ Y) (hd : d ∈ Y)
      (e : a^3+b^3=c^3+d^3) (h₁ : a < c) (h₂ : a < d) :
      ∃ x y z w, Edge N x y z w ∧ face x y z w ⊆ Y := by
    obtain ⟨h₃,h₄⟩ := opposite e h₁ h₂
    have hx := (mem_Icc.mp (h ha)).1
    have hw := (mem_Icc.mp (h hb)).2
    rcases le_total c d with H|H
    · exact ⟨a,c,d,b,⟨hx,h₁,H,h₄,hw,e⟩,by intro n hn; simp [face] at hn; rcases hn with rfl|rfl|rfl|rfl <;> assumption⟩
    · exact ⟨a,d,c,b,⟨hx,h₂,H,h₃,hw,e.trans (add_comm ..)⟩,by intro n hn; simp [face] at hn; rcases hn with rfl|rfl|rfl|rfl <;> assumption⟩
  have heq {x y : ℕ} : x^3=y^3 ↔ x=y := Nat.pow_left_inj (by decide)
  have ac : a ≠ c := by intro eq; subst c; simp [heq] at e; simp [e] at ne
  have ad : a ≠ d := by intro eq; subst d; rw [add_comm (c^3)] at e; simp [heq] at e; simp [e] at ne
  have bc : b ≠ c := by intro eq; subst c; rw [add_comm (b^3)] at e; simp [heq] at e; simp [e] at ne
  have bd : b ≠ d := by intro eq; subst d; simp [heq] at e; simp [e] at ne
  by_cases h₁ : a < c ∧ a < d
  · exact sort ha hb hc hd e h₁.1 h₁.2
  by_cases h₂ : b < c ∧ b < d
  · exact sort hb ha hc hd ((add_comm ..).trans e) h₂.1 h₂.2
  by_cases h₃ : c < a ∧ c < b
  · exact sort hc hd ha hb e.symm h₃.1 h₃.2
  exact sort hd hc ha hb ((add_comm ..).trans e.symm) (by omega) (by omega)

end
end CubeCount

/- Count all dilations of the families obtained from the conic packing. -/
namespace CubeCount
open Finset Real
noncomputable section

variable {r s m n : ℕ}

def divMax (n : ℕ) : ℝ := ((Icc 1 (cutoff n ^ 2)).sup (fun i ↦ #i.divisors) : ℕ)
def harm (n : ℕ) : ℝ := ∑ i ∈ Icc 1 (cutoff n), (1:ℝ)/i

lemma divMax_nn (n : ℕ) : 0 ≤ divMax n := Nat.cast_nonneg _
lemma harm_nn (n : ℕ) : 0 ≤ harm n := Finset.sum_nonneg (by intros; positivity)

lemma cut_mono (h : m ≤ n) : cutoff m ≤ cutoff n := by unfold cutoff; gcongr

lemma harm_le (h : r ≤ cutoff n) : ∑ i ∈ Icc 1 r, (1:ℝ)/i ≤ harm n :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h) (by intros; positivity)

lemma harm_ge (hn : 0 < n) : 1 ≤ harm n := by
  have h : n ≤ cutoff n := by unfold cutoff; nlinarith
  simpa using harm_le (hn.trans_le h)

lemma divMax_le (h : m ≤ n) : divMax m ≤ divMax n :=
  Nat.cast_le.mpr (sup_mono (Icc_subset_Icc_right (Nat.pow_le_pow_left (cut_mono h) _)))

lemma divMax_bound (hr : 0 < r) (h : r ≤ (cutoff n)^2) : (#r.divisors:ℝ) ≤ divMax n :=
  Nat.cast_le.mpr (le_sup (f := fun i : ℕ ↦ #i.divisors) (mem_Icc.mpr ⟨hr,h⟩))

lemma divMax_ge (hn : 0 < n) : 1 ≤ divMax n := by
  have h : 0 < cutoff n := by unfold cutoff; positivity
  simpa using divMax_bound (by decide : 0 < 1) (show 0 < (cutoff n)^2 by positivity)

lemma colors_bound (hr : 0 < r) (h : r ≤ cutoff n) : (#(colors r):ℝ) ≤ (divMax n)^2 := by
  rw [colors,card_product,Nat.cast_mul,sq (divMax n)]
  exact mul_le_mul (divMax_bound hr (h.trans (Nat.le_self_pow (by decide) _)))
    (divMax_bound (by positivity) (Nat.pow_le_pow_left h _)) (by positivity) (divMax_nn n)

lemma palette_bound (h : r ≤ top n) (hr : s < r) (hs : 0 < s) :
    (#(palette r s):ℝ) ≤ (divMax n)^6 := by
  have hn := h.trans (top_le n)
  have h₁ := colors_bound (hs.trans hr) hn
  have h₂ := colors_bound hs (hr.le.trans hn)
  have h₃ := colors_bound (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hr (show 3 ≠ 0 by decide)))
    ((Nat.sub_le ..).trans ((Nat.pow_le_pow_left h 3).trans (top_cube n)))
  rw [palette,card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ divMax n ^ 2 * (divMax n ^ 2 * divMax n ^ 2) := by gcongr
    _ = _ := by ring

lemma harm_flip (r : ℕ) : ∑ s ∈ Ico 1 r, (1:ℝ)/↑(r-s:ℕ) = ∑ t ∈ Ico 1 r, (1:ℝ)/t := by
  refine sum_bij (fun s _ ↦ r-s) ?_ ?_ ?_ (by intros; rfl)
  · simp only [mem_Ico]; omega
  · simp only [mem_Ico]; omega
  · intro t ht; simp only [mem_Ico] at ht ⊢
    exact ⟨r-t,by omega,by omega⟩

lemma factor_sum (h : r ≤ top n) :
    ∑ s ∈ ratios r, factor n r s ≤ 6*(n:ℝ)/r * harm n := by
  have hv : ∑ s ∈ ratios r, (1:ℝ)/↑(r-s:ℕ) ≤ harm n := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)).trans ?_
    rw [harm_flip]
    exact (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self (by intros; positivity)).trans
      (harm_le (h.trans (top_le n)))
  calc
    _ = (6*(n:ℝ)/r) * ∑ s ∈ ratios r, (1:ℝ)/↑(r-s:ℕ) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by unfold factor; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)

lemma count_row (hr : r ≤ top n) :
    (∑ s ∈ ratios r, (#(rays n r s):ℝ)) ≤
      3*(2*(6*(n:ℝ)/r * harm n) + top n)*divMax n^6 := by
  calc
    _ ≤ ∑ s ∈ ratios r, 3*(2 * factor n r s + 1) * divMax n^6 := by
      refine sum_le_sum fun s hs ↦ ?_
      obtain ⟨hA,hB⟩ := mem_filter.mp hs
      obtain ⟨hp,hq⟩ := mem_Ico.mp hA
      exact (rays_bound hq hp hB).trans
        (mul_le_mul_of_nonneg_left (palette_bound hr hq hp) (by unfold factor; positivity))
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
      have h : #(ratios r) ≤ top n := (card_le_card (filter_subset _ _)).trans
        ((show #(Ico 1 r) ≤ r by simp).trans hr)
      have h' := factor_sum hr
      gcongr

lemma count_prim (n : ℕ) :
    (#(primitive n):ℝ) ≤ 3*(12*n*(harm n)^2+(top n:ℝ)^2)*divMax n^6 := by
  have h : #(primitive n) ≤ ∑ r ∈ Icc 1 (top n), ∑ s ∈ ratios r, #(rays n r s) := by
    refine card_biUnion_le.trans (sum_le_sum fun r _ ↦ card_biUnion_le.trans ?_)
    exact sum_le_sum fun _ _ ↦ card_image_le
  refine (Nat.cast_le.mpr h).trans ?_
  push_cast
  apply le_trans (sum_le_sum fun r hr ↦ count_row (mem_Icc.mp hr).2)
  rw [← sum_mul, ← mul_sum,sum_add_distrib,← mul_sum,← sum_mul,sum_const,nsmul_eq_mul,Nat.card_Icc]
  simp only [Nat.add_sub_cancel]
  have h₁ : ∑ r ∈ Icc 1 (top n), 6*(n:ℝ)/r ≤ 6*(n:ℝ)*harm n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (harm_le (top_le n)) (by positivity))
    rw [mul_sum]
    simp only [← mul_div_assoc,mul_one, le_refl]
  have h₂ := harm_nn n
  calc
    _ ≤ 3*(2*(6*(n:ℝ)*harm n * harm n)+ ↑(top n)* ↑(top n))*divMax n^6 := by gcongr
    _ = _ := by ring

lemma top_sq (hn : 0 < n) : (top n:ℝ)^2 ≤ 4 * (n:ℝ)^((4:ℝ)/3) := by
  have h : (top n:ℝ)^3 ≤ 7*(n:ℝ)^2 := by exact_mod_cast top_cube n
  have h' := pow_le_pow_left₀ (by positivity) h 2
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n),
    show (4:ℝ)/3 * (↑(3:ℕ):ℝ) = (↑(4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  nlinarith [show 0 ≤ (n:ℝ)^4 by positivity]

lemma count_masks (hn : 0 < n) :
    (#(masks n):ℝ) ≤ 48 * (divMax n)^6 * (harm n)^3 * (n:ℝ)^((4:ℝ)/3) := by
  have h : #(masks n) ≤ ∑ d ∈ Icc 1 n, #(primitive (n/d)) :=
    card_biUnion_le.trans <| sum_le_sum fun _ _ ↦ card_image_le
  have hh := harm_nn n
  have hh' := harm_ge hn
  have hn' : (n:ℝ) ≤ (n:ℝ)^((4:ℝ)/3) := Real.self_le_rpow_of_one_le
    (by exact_mod_cast hn) (by norm_num)
  have hdv := divMax_nn n
  let W := 48 * divMax n^6 * harm n^2 * (n:ℝ)^((4:ℝ)/3)
  have hw : 0 ≤ W := by unfold W; positivity
  apply le_trans (Nat.cast_le.mpr h)
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ d ∈ Icc 1 n, W * (1/(d:ℝ)) := by
      refine sum_le_sum fun d hd ↦ ?_
      obtain ⟨hp,hle⟩ := mem_Icc.mp hd
      have hp' : 1 ≤ (d:ℝ) := by exact_mod_cast hp
      have he : 0 < n/d := Nat.div_pos hle hp
      have hc := Nat.div_le_self n d
      have hdb := divMax_le hc
      have hhb : harm (n/d) ≤ harm n := harm_le (cut_mono hc)
      have hd' : 0 < (d:ℝ) := by linarith
      have h₂ : (↑(n/d:ℕ):ℝ)^((4:ℝ)/3) ≤ (n:ℝ)^((4:ℝ)/3) / d := by
        refine (Real.rpow_le_rpow (by positivity) Nat.cast_div_le (by norm_num : (0:ℝ) ≤ 4/3)).trans ?_
        rw [Real.div_rpow (by positivity) (by positivity)]
        exact div_le_div_of_nonneg_left (by positivity) hd' (Real.self_le_rpow_of_one_le hp' (by norm_num))
      have h₁ := (Nat.cast_div_le (m:=n) (n:=d) (α:=ℝ)).trans (div_le_div_of_nonneg_right hn' hd'.le)
      have h₃ : 1 ≤ harm n ^ 2 := one_le_pow₀ hh'
      have hm := harm_nn (n/d)
      have hdvm := divMax_nn (n/d)
      refine (count_prim _).trans ?_
      have ht := (top_sq he).trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))
      calc
        _ ≤ 3 * (12*((n:ℝ)^((4:ℝ)/3) / d) * (harm n)^2 +
            4 * ((n:ℝ)^((4:ℝ)/3) / d) * (harm n)^2) * divMax n^6 := by
            have hs := ht.trans (le_mul_of_one_le_right (by positivity) h₃)
            gcongr
        _ = _ := by unfold W; ring
    _ ≤ W * harm n := by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (harm_le (by unfold cutoff; nlinarith)) hw
    _ = _ := by unfold W; ring

end
end CubeCount

/- Three-element obstructions (a repeated summand). -/
namespace CubeCount
open Finset
noncomputable section
variable {n x y z w a b : ℕ}

lemma pair_unique (h : x < y) (k : a < b) (h₁ : x+y = a+b)
    (h₂ : x^3+y^3=a^3+b^3) : x = a ∧ y = b := by
  have E (x y : ℕ) : x^3+y^3+(x+y)*(3*x*y)=(x+y)^3 := by ring
  have e := E x y
  rw [h₁,h₂,← E] at e
  have g := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a+b) (Nat.add_left_cancel e)
  zify at g h₁
  have f : ((x:ℤ)-a)*(x-b)=0 := by
    have g₁ : (x:ℤ)*y=(a:ℤ)*b := by linarith
    linear_combination (↑x : ℤ) * h₁ - g₁
  have : x = a := by rcases mul_eq_zero.mp f with m|m <;> omega
  exact ⟨this,by omega⟩

def choosePair (y d : ℕ) : Finset ℕ := by
  classical
  let P (z : ℕ × ℕ) := z.1 < z.2 ∧ z.1+z.2=d ∧ z.1^3+z.2^3=2*y^3
  exact if h : ∃ z, P z then face h.choose.1 y y h.choose.2 else ∅

lemma chosen_pair (h : x < w) (e : x^3+w^3=2*y^3) :
    choosePair y (x+w) = face x y y w := by
  unfold choosePair; dsimp only
  split
  next ht =>
    obtain ⟨u,v⟩ := pair_unique ht.choose_spec.1 h ht.choose_spec.2.1
      (ht.choose_spec.2.2.trans e.symm)
    rw [u,v]
  next hf => exact (hf ⟨(x,w),h,rfl,e⟩).elim

def tri (n : ℕ) := (Icc 1 n).biUnion fun y ↦ (2*y^3).divisors.image (choosePair y)

lemma tri_mem (h : Edge n x y y w) : face x y y w ∈ tri n := by
  obtain ⟨_,hxy,_,hyz,hwn,e⟩ := h
  rw [← two_mul] at e
  have he : x^3+w^3+(x+w)*(3*x*w)=(x+w)^3 := by ring
  have hd : x+w ∣ x^3+w^3 := (Nat.dvd_add_left (dvd_mul_right _ _)).mp
    (he.symm ▸ dvd_pow_self (x+w) (by decide : 3 ≠ 0))
  have hy : 0 < y := by omega
  rw [e] at hd
  exact mem_biUnion.mpr ⟨y,mem_Icc.mpr ⟨hy,by omega⟩,mem_image.mpr
    ⟨_,Nat.mem_divisors.mpr ⟨hd,by positivity⟩,chosen_pair (hxy.trans hyz) e⟩⟩

lemma tri_card (n : ℕ) : (#(tri n):ℝ) ≤ n*divMax n := by
  have ub : #(tri n) ≤ ∑ y ∈ Icc 1 n, #(2*y^3).divisors :=
    card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le)
  refine (Nat.cast_le.mpr ub).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _y ∈ Icc 1 n, divMax n := by
      refine sum_le_sum fun y hy ↦ divMax_bound ?_ ?_
      · have h : 0 < y := (mem_Icc.mp hy).1; positivity
      · have h := (mem_Icc.mp hy).2
        calc
          _ ≤ 2 * n^3 := by gcongr
          _ ≤ 2 * n^4 := by
            have hp : 0 < n := (mem_Icc.mp hy).1.trans h
            gcongr; norm_num
          _ ≤ (cutoff n)^2 := by unfold cutoff; nlinarith [show 0 ≤ n^4 by omega]
    _ = _ := by simp

lemma face_card_three (hx : x < y) (hy : y < w) : #(face x y y w) = 3 := by
  simp [face,card_insert_of_notMem,hx.ne,hy.ne,(hx.trans hy).ne]

lemma face_card_four (hx : x < y) (hy : y < z) (hz : z < w) : #(face x y z w) = 4 := by
  simp [face,card_insert_of_notMem,hx.ne,hy.ne,hz.ne,(hx.trans hy).ne,(hy.trans hz).ne,
    (hx.trans (hy.trans hz)).ne]

def large (n : ℕ) := (masks n).filter fun F ↦ F.card = 4

def small (n : ℕ) := (tri n).filter fun F ↦ F.card = 3

def forbidden (n : ℕ) := small n ∪ large n

theorem safe_if_no_forbidden {Y : Finset ℕ} (hY : Y ⊆ Icc 1 n)
    (h : ∀ F ∈ forbidden n, ¬ F ⊆ Y) : CubeTransfer.Safe Y := by
  by_contra hs
  obtain ⟨x,y,z,w,he,hf⟩ := not_safe hY hs
  refine h _ ?_ hf
  have h₁ := he.2.1
  have h₂ := he.2.2.2.1
  rcases he.2.2.1.eq_or_lt with eq|lt
  · subst z; exact mem_union_left _ (mem_filter.mpr ⟨tri_mem he,face_card_three h₁ h₂⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨masks_mem he,face_card_four h₁ lt h₂⟩)

end
end CubeCount

/- A weighted alteration bound. Sequentially round participation weights,
maintaining the first-moment estimate without probability theory. -/

namespace CubeCount
open Finset CubeTransfer
noncomputable section

def merit (Y : Finset ℕ) (H : Finset (Finset ℕ)) (p : ℕ → ℝ) :=
  (∑ i ∈ Y, p i) - ∑ e ∈ H, ∏ i ∈ e, p i

variable {Y : Finset ℕ} {H : Finset (Finset ℕ)} {p : ℕ → ℝ} {n i : ℕ}

lemma split_prod (e : Finset ℕ) (i : ℕ) (p : ℕ → ℝ) :
    (∏ j ∈ e, p j) = (1-p i) * (∏ j ∈ e, Function.update p i 0 j) +
      p i * ∏ j ∈ e, Function.update p i 1 j := by
  have u {s : Finset ℕ} (h : i ∉ s) (r : ℝ) :
      ∏ j ∈ s, Function.update p i r j = ∏ j ∈ s, p j :=
    prod_congr rfl fun j hj ↦ Function.update_of_ne (by rintro rfl; contradiction) ..
  by_cases hi : i ∈ e
  · conv => lhs; rw [← mul_prod_erase e p hi]
    rw [← mul_prod_erase e (Function.update p i 0) hi,
        ← mul_prod_erase e (Function.update p i 1) hi, u (notMem_erase i e),u (notMem_erase i e)]
    simp
  · rw [u hi, u hi]; ring

lemma split_merit (Y : Finset ℕ) (H : Finset (Finset ℕ)) (i : ℕ) (p : ℕ → ℝ) :
    merit Y H p = (1-p i)*merit Y H (Function.update p i 0) +
      p i*merit Y H (Function.update p i 1) := by
  have hs (j : ℕ) : p j = (1-p i)*Function.update p i 0 j + p i*Function.update p i 1 j := by
    by_cases e : j = i
    · simp [e]
    · rw [Function.update_of_ne e, Function.update_of_ne e]; ring
  unfold merit
  rw [mul_sub,mul_sub,sub_add_sub_comm, mul_sum,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun i _ ↦ hs i
  · exact sum_congr rfl fun e _ ↦ split_prod e i p

lemma round_one (Y : Finset ℕ) (H : Finset (Finset ℕ))
    (hi : p i ∈ Set.Icc 0 1) : ∃ b : ℝ, (b = 0 ∨ b = 1) ∧
    merit Y H p ≤ merit Y H (Function.update p i b) := by
  have hr := split_merit Y H i p
  rcases le_total (merit Y H (Function.update p i 0))
      (merit Y H (Function.update p i 1)) with h|h
  · refine ⟨1,Or.inr rfl,?_⟩
    nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hi.2)]
  · refine ⟨0,Or.inl rfl,?_⟩
    nlinarith [mul_le_mul_of_nonneg_left h hi.1]

lemma round_all (Y : Finset ℕ) (H : Finset (Finset ℕ)) (A : Finset ℕ) (p : ℕ → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) : ∃ q : ℕ → ℝ, (∀ i ∈ A, q i = 0 ∨ q i = 1) ∧
    (∀ i ∉ A, q i = p i) ∧ merit Y H p ≤ merit Y H q := by
  induction A using Finset.induction_on with
  | empty => exact ⟨p,by simp,by simp,le_rfl⟩
  | @insert a A ha ih =>
    obtain ⟨q,hq,hq',h⟩ := ih
    obtain ⟨b,hb,h'⟩ := round_one Y H (p:=q) (i:=a) (by rw [hq' a ha]; exact hp a)
    refine ⟨Function.update q a b,?_,?_,h.trans h'⟩
    · intro i hi
      rcases eq_or_ne i a with e|e
      · simpa [e] using hb
      · rw [Function.update_of_ne e]
        exact hq i ((mem_insert.mp hi).resolve_left e)
    · intro i hi; simp only [mem_insert,not_or] at hi
      rw [Function.update_of_ne hi.1,hq' i hi.2]

lemma alteration (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (hn : ∀ e ∈ H, (e:Finset ℕ).Nonempty)
    (hy : ∀ Z ⊆ Y, (∀ e ∈ H, ¬e ⊆ Z) → Safe Z) : merit Y H p ≤ best Y := by
  classical
  obtain ⟨q,hq,hq',h⟩ := round_all Y H Y p hp
  let A := Y.filter (fun i ↦ q i = 1)
  let E := H.filter (· ⊆ A)
  let D := E.image fun e ↦ if h : e.Nonempty then e.min' h else 0
  have hA : A ⊆ Y := filter_subset ..
  have hZ : A \ D ⊆ Y := sdiff_subset.trans hA
  have hs : Safe (A \ D) := by
    apply hy _ hZ
    intro e he hz
    have hm := hn e he
    have hd : e.min' hm ∈ D := mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hz.trans sdiff_subset⟩,
      dif_pos hm⟩
    exact (mem_sdiff.mp (hz (min'_mem e hm))).2 hd
  refine h.trans (le_trans ?_ (card_le_best hZ hs))
  have h₁ : ∑ i ∈ Y, q i = (A.card:ℝ) := by
    unfold A
    rw [← sum_boole]
    apply sum_congr rfl; intro i hi; rcases hq i hi with e|e <;> simp [e]
  have h₂ : (E.card:ℝ) ≤ ∑ e ∈ H, ∏ i ∈ e, q i := by
    unfold E; rw [← sum_boole]
    refine sum_le_sum fun e _ ↦ ?_
    split
    next he => exact le_of_eq (prod_eq_one fun j hj ↦ (mem_filter.mp (he hj)).2).symm
    next =>
      apply prod_nonneg; intro i _
      by_cases e : i ∈ Y
      · rcases hq i e with g|g <;> simp [g]
      · rw [hq' i e]; exact (hp i).1
  have h₃ : D.card ≤ E.card := card_image_le
  have h₄ : #A ≤ #(A \ D) + #D := card_le_card_sdiff_add_card
  have h₅ : (A.card:ℝ) ≤ (#(A \ D):ℝ) + E.card := by exact_mod_cast h₄.trans (Nat.add_le_add_left h₃ _)
  unfold merit; linarith

lemma merit_lower {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hn : 0 < n) {Y : Finset ℕ}
    (hY : Y ⊆ Icc 1 n) :
    (Y.card:ℝ)*t - n * divMax n * t^3 -
      48 * divMax n^6 * harm n^3 * (n:ℝ)^((4:ℝ)/3)*t^4 ≤ best Y := by
  have he : ∀ e ∈ forbidden n, e.Nonempty := by
    intro e he; apply card_pos.mp
    rcases mem_union.mp he with h|h <;> rw [(mem_filter.mp h).2] <;> decide
  refine le_trans ?_ (alteration (Y:=Y) (p:=fun _ ↦ t) (fun _ ↦ ⟨ht,ht'⟩) he
    fun _ h h' ↦ safe_if_no_forbidden (h.trans hY) h')
  have hs : (#(small n):ℝ) ≤ n*divMax n :=
    (Nat.cast_le.mpr (card_filter_le ..)).trans (tri_card n)
  have hl : (#(large n):ℝ) ≤ 48 * divMax n^6 * harm n^3 * (n:ℝ)^((4:ℝ)/3) :=
    (Nat.cast_le.mpr (card_filter_le ..)).trans (count_masks hn)
  have hd : Disjoint (small n) (large n) := by
    rw [disjoint_left]; intro e a b
    have ha := (mem_filter.mp a).2; have hb := (mem_filter.mp b).2; omega
  unfold merit forbidden
  rw [sum_union hd,sum_const,nsmul_eq_mul]
  have h₁ : (∑ e ∈ small n, ∏ _i ∈ e, t) = #(small n)*t^3 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun e he ↦ by rw [prod_const,(mem_filter.mp he).2]
  have h₂ : (∑ e ∈ large n, ∏ _i ∈ e, t) = #(large n)*t^4 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun e he ↦ by rw [prod_const,(mem_filter.mp he).2]
  rw [h₁,h₂]
  linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ t^3 by positivity),
    mul_le_mul_of_nonneg_right hl (show 0 ≤ t^4 by positivity)]

end
end CubeCount

/- A bound uniform in the input set of roots, in terms of maximum divisor
and harmonic sums. -/
namespace CubeCount
open Finset Real CubeTransfer
noncomputable section
variable {n : ℕ}

def loss (n : ℕ) := 16*divMax n^2*harm n

lemma loss_pos (hn : 0 < n) : 0 < loss n := by
  have hd := zero_lt_one.trans_le (divMax_ge hn)
  have hl := zero_lt_one.trans_le (harm_ge hn)
  unfold loss; positivity

lemma penalty3 {D L m d t : ℝ} (hm : 1 ≤ m) (hD : 1 ≤ D) (hL : 1 ≤ L)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (ht : 0 ≤ t) (e : 8*D^2*L*m*t = d) :
    D*t^2 ≤ d/4 := by
  have h : 8*D*t ≤ d := by
    rw [← e]
    calc
      _ = 8 * D^1 * 1 * 1 * t := by ring
      _ ≤ _ := by gcongr; norm_num
  have h' : t ≤ 1 := by nlinarith
  have h'' : t^2 ≤ t := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h'' (by linarith : 0 ≤ D)]

lemma penalty4 {D L m d t : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (e : 8*D^2*L*m*t = d) :
    48*D^6*L^3*m^3*t^3 ≤ d/4 := by
  have h := congrArg (fun a : ℝ ↦ a^3) e
  have h' : d^3 ≤ d := pow_le_of_le_one hd hd' (by decide)
  linarith

lemma lower_density {d : ℝ} (hn : 0 < n) (hd : 0 < d) (hd' : d ≤ 1) {Y : Finset ℕ}
    (hY : Y ⊆ Icc 1 n) (hy : d*n ≤ Y.card) :
    d^2 * (n:ℝ)^((8:ℝ)/9) ≤ loss n * best Y := by
  let D := divMax n
  let L := harm n
  let m := (n:ℝ)^((1:ℝ)/9)
  let t := d / (8*D^2*L*m)
  have hD : 1 ≤ D := divMax_ge hn
  have hL : 1 ≤ L := harm_ge hn
  have hm : 1 ≤ m := one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hDp := zero_lt_one.trans_le hD
  have hLp := zero_lt_one.trans_le hL
  have hmp := zero_lt_one.trans_le hm
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := by
    apply div_le_one_of_le₀ _ (by positivity)
    exact hd'.trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hD)) hL) hm)
  have e : 8*D^2*L*m*t = d := mul_div_cancel₀ _ (by positivity)
  have hp : 0 ≤ (n:ℝ)*t := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (penalty3 hm hD hL hd.le hd' ht.le e) hp
  have h₂ := mul_le_mul_of_nonneg_left (penalty4 hd.le hd' e) hp
  have ec : (n:ℝ)^((4:ℝ)/3) = n*m^3 := by
    unfold m
    rw [← rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ)), ← rpow_one (n:ℝ)]
    simp only [rpow_one]
    rw [show (4:ℝ)/3 = 1 + (1/9)*↑(3:ℕ) by norm_num, rpow_add (by positivity),rpow_one]
  have h₃ : d*n*t/2 ≤ best Y := by
    refine le_trans ?_ (merit_lower ht.le ht' hn hY)
    rw [ec]
    change _ ≤ (Y.card:ℝ)*t - n*D*t^3 - 48*D^6*L^3*(n*m^3)*t^4
    linarith [mul_le_mul_of_nonneg_right hy ht.le]
  have ew : (n:ℝ) = m * (n:ℝ)^((8:ℝ)/9) := by
    unfold m; rw [← rpow_add (by positivity : (0:ℝ) < n),show (1:ℝ)/9+8/9=1 by norm_num,rpow_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (loss_pos hn).le)
  change _ ≤ 16*D^2*L*(d*n*t/2)
  calc
    _ = d*(8*D^2*L*m*t)*(n:ℝ)^((8:ℝ)/9) := by rw [e,sq]
    _ = 16*D^2*L*(d*n*t/2) := by
      linear_combination -8 * D^2 * L * d * t * ew
    _ ≤ _ := le_rfl

theorem explicit_lower (hn : 0 < n) : (n:ℝ)^((8:ℝ)/9) ≤ loss n * opt n := by
  simpa only [one_pow,one_mul,opt] using lower_density hn (show (0:ℝ)<1 by norm_num) le_rfl
    (Subset.refl (Icc 1 n)) (by simp)

end
end CubeCount

/- Uniform Sidon subsets of dense root sets with exponent arbitrarily close to 8/9. -/

namespace CubeCount
open Finset Real CubeTransfer Filter
noncomputable section
variable {p e n : ℕ} {t : ℝ}

lemma div_power (ht : 0 < t) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    (#n.divisors:ℝ) ≤ C*(n:ℝ)^t := by
  let q := (2:ℝ)^t-1
  have hq : 0 < q := sub_pos.mpr (Real.one_lt_rpow (by norm_num) ht)
  let K := 1+1/q
  have hk : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hm := (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ : ∃ M : ℕ, ∀ p ≥ M, 2 ≤ (p:ℝ)^t := eventually_atTop.1 (hm.eventually (eventually_ge_atTop 2))
  have base {p : ℕ} (hp : p.Prime) (j : ℕ) : (j:ℝ)+1 ≤
      (if p < M then K else 1)*((p:ℝ)^j)^t := by
    rw [← Real.rpow_natCast_mul (by positivity),mul_comm (j:ℝ),Real.rpow_mul_natCast (by positivity)]
    split
    next =>
      have a : 1 + q ≤ (p:ℝ)^t := by
        unfold q; rw [add_sub_cancel]
        exact rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) ht.le
      have b := (one_add_mul_le_pow (by linarith : -2 ≤ q) j).trans
        (pow_le_pow_left₀ (by positivity) a j)
      apply le_trans _ (mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ K))
      unfold K
      field_simp
      nlinarith [show 0 ≤ (j:ℝ)*q^2 by positivity]
    next h =>
      rw [one_mul]
      exact le_trans (show (j:ℝ)+1 ≤ (2:ℝ)^j by exact_mod_cast (Nat.lt_two_pow_self (n:=j)))
        (pow_le_pow_left₀ (by norm_num) (hM p (le_of_not_gt h)) j)
  have kp : 0 < K := by linarith
  refine ⟨K^M,by positivity,?_⟩
  intro n hn
  rw [Nat.card_divisors hn.ne',Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < M then K else 1) * ((p:ℝ)^n.factorization p)^t := by
      refine prod_le_prod (by intros; positivity) (fun p h ↦ ?_)
      rw [Nat.cast_add,Nat.cast_one]; exact base (Nat.prime_of_mem_primeFactors h) _
    _ ≤ K^M * (n:ℝ)^t := by
      rw [prod_mul_distrib,Real.finsetProd_rpow _ _ (by intros; positivity),← prod_filter]
      have ne : (∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p) = n := by
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
      rw [ne,prod_const]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine pow_le_pow_right₀ hk ?_
      rw [← card_range M]
      exact card_le_card fun i hi ↦ mem_range.mpr (by simpa using (mem_filter.mp hi).2)

lemma divMax_power (ht : 0 < t) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    divMax n ≤ C*(n:ℝ)^(4*t) := by
  obtain ⟨K,hk,h⟩ := div_power ht
  refine ⟨K*(49:ℝ)^t,by positivity,?_⟩
  intro n hn
  have hp : 1 ∈ Icc 1 (cutoff n^2) := mem_Icc.mpr ⟨le_rfl,
    show 0 < cutoff n^2 by unfold cutoff; positivity⟩
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup _ ⟨_,hp⟩ (fun j : ℕ ↦ #j.divisors)
  unfold divMax; rw [he]
  obtain ⟨hi',hi''⟩ := mem_Icc.mp hi
  refine (h _ hi').trans ?_
  calc
    _ ≤ K * (49 * (n:ℝ)^4)^t := by
      apply mul_le_mul_of_nonneg_left _ hk.le; apply rpow_le_rpow (by positivity) _ ht.le
      exact_mod_cast (show i ≤ 49*n^4 by unfold cutoff at hi''; exact hi''.trans_eq (by ring))
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul (by positivity)]
      norm_num; ring

lemma harm_power (ht : 0 < t) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    harm n ≤ C*(n:ℝ)^t := by
  have h7 := Real.log_nonneg (show 1 ≤ (7:ℝ) by norm_num)
  refine ⟨1+log 7+2/t,by positivity,?_⟩
  intro n hn
  have e : harm n = harmonic (cutoff n) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [harm]
  rw [e]
  refine (harmonic_le_one_add_log _).trans ?_
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ := log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)^t)
  rw [Real.log_rpow (by positivity)] at h₂
  have h₃ := Real.one_le_rpow h₁ ht.le
  have h₄ : log n ≤ (n:ℝ)^t / t := (le_div_iff₀ ht).mpr (by linarith)
  unfold cutoff; push_cast
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  rw [div_eq_mul_inv] at h₄ ⊢
  linarith [mul_le_mul_of_nonneg_left h₃ h7]

theorem loss_power (ht : 0 < t) : ∀ᶠ n : ℕ in atTop, loss n ≤ (n:ℝ)^t := by
  obtain ⟨K,hk,h⟩ := divMax_power (by positivity : 0 < t/10)
  obtain ⟨L,hl,u⟩ := harm_power (by positivity : 0 < t/10)
  have hm := (tendsto_rpow_atTop (by positivity : 0 < t/10)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hm.eventually (eventually_ge_atTop (16*K^2*L))] with n hn hb
  change 16*K^2*L ≤ (n:ℝ)^(t/10) at hb
  have a := divMax_nn n
  have b := harm_nn n
  calc
    _ ≤ 16*(K*(n:ℝ)^(4*(t/10)))^2*(L*(n:ℝ)^(t/10)) := by
      unfold loss; gcongr; exact h n hn; exact u n hn
    _ = (16*K^2*L)*((n:ℝ)^(4*(t/10)))^2*(n:ℝ)^(t/10) := by ring
    _ ≤ (n:ℝ)^(t/10)*((n:ℝ)^(4*(t/10)))^2*(n:ℝ)^(t/10) := by gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n),← Real.rpow_add (by positivity),
        ← Real.rpow_add (by positivity)]
      norm_num; ring_nf

theorem power_lower (ht : 0 < t) : ∀ᶠ n : ℕ in atTop, ∀ (d : ℝ), 0 < d → d ≤ 1 →
    ∀ Y ⊆ Icc 1 n, d*n ≤ Y.card → d^2 * (n:ℝ)^((8:ℝ)/9-t) ≤ best Y := by
  filter_upwards [loss_power ht,eventually_gt_atTop 0] with n hl hn
  intro d hd hd' Y hY hy
  rw [Real.rpow_sub (by positivity),← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (best Y)]
  exact (lower_density hn hd hd' hY hy).trans
    (mul_le_mul_of_nonneg_right hl (best_nonneg Y))

theorem power_sidon (ht : 0 < t) : ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ,
    S ⊆ (Icc 1 n).image (fun a ↦ a^3) ∧ IsSidon (S : Set ℕ) ∧
    (n:ℝ)^((8:ℝ)/9-t) ≤ S.card := by
  filter_upwards [power_lower ht] with n hn
  obtain ⟨Y,hY,hs,e⟩ := best_attained (Icc 1 n)
  have h := hn 1 (by norm_num) le_rfl (Icc 1 n) (Subset.refl _) (by simp)
  refine ⟨Y.image (fun a ↦ a^3),image_mono _ hY,(safe_iff _).mp hs,?_⟩
  rw [card_image_of_injective _ (Nat.pow_left_injective (by decide : 3 ≠ 0)),e]
  simpa using h

end
end CubeCount
