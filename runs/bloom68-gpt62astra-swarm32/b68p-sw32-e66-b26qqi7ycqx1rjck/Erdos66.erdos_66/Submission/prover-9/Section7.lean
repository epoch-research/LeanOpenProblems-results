import FormalConjecturesUtil

/-! # Interval bounds for the partial top digit of a rolling-radix slab

An integer set with at most `k` allowed digits in each row of width `r`
occupies `≤ k*(t/r+2)` positions in a cyclic interval of length `t`.
This applies with `k=2` to each tagged parabola after buffered radix packing.
-/
namespace Erdos66.Section7
open Finset

/-- At most `k` allowed residues per aligned row of width `r`. -/
def RowCap (B : Finset ℕ) (r k : ℕ) : Prop :=
  ∀ b : ℕ, (B.filter (fun d => d / r = b)).card ≤ k

lemma RowCap.mono {A B : Finset ℕ} {r k : ℕ} (h : RowCap B r k) (hAB : A ⊆ B) :
    RowCap A r k := fun i => (card_le_card (filter_subset_filter _ hAB)).trans (h i)

lemma RowCap.weaken {A : Finset ℕ} {r k k' : ℕ} (h : RowCap A r k) (hk : k ≤ k') :
    RowCap A r k' := fun i => (h i).trans hk

lemma rowCap_singleton (z r : ℕ) : RowCap {z} r 1 :=
  fun i => by simpa using (card_filter_le {z} (fun d : ℕ => d / r = i))

lemma rowCap_biUnion {ι : Type*} (I : Finset ι) (B : ι → Finset ℕ) (k : ι → ℕ)
    {r : ℕ} (hB : ∀ i ∈ I, RowCap (B i) r (k i)) : RowCap (I.biUnion B) r (∑ i ∈ I, k i) := by
  intro b
  rw [filter_biUnion]
  exact card_biUnion_le.trans (sum_le_sum fun i hi => hB i hi b)

/-- Number of allowed residues on `[a,a+t)` mod `r*h`. Works also when `t > r*h`. -/
theorem card_window_le {r h k : ℕ} {B : Finset ℕ} (hB : RowCap B r k) (a t : ℕ) :
    ((Ico a (a+t)).filter (fun x => x % (r*h) ∈ B)).card ≤ k * (t / r + 2) := by
  let S := (Ico a (a+t)).filter fun x => x % (r*h) ∈ B
  let T := Icc (a/r) ((a+t)/r)
  have hf (x) (hx : x∈S) : x/r ∈ T := by
    have hm := mem_Ico.mp (mem_filter.mp hx).1
    exact mem_Icc.mpr ⟨Nat.div_le_div_right hm.1, Nat.div_le_div_right hm.2.le⟩
  have hrow (b) : (S.filter (fun x => x/r=b)).card ≤ k := by
    apply le_trans _ (hB (b % h))
    apply card_le_card_of_injOn (fun x : ℕ => x % (r*h))
    · intro x hx
      obtain ⟨hx, hb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2, by rw [Nat.mod_mul_right_div_self, hb]⟩
    · intro x hx y hy eq
      have hxy := congrArg (· % r) eq
      simp only [Nat.mod_mod_of_dvd _ (dvd_mul_right r h)] at hxy
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      exact (Nat.mod_add_div x r).symm.trans
        ((congrArg₂ (· + ·) hxy (congrArg (r*·) (hx'.trans hy'.symm))).trans (Nat.mod_add_div y r))
  have hc := card_le_mul_card_image_of_maps_to hf k (fun b _ => hrow b)
  apply le_trans hc (Nat.mul_le_mul_left k ?_)
  rw [Nat.card_Icc]
  have hh := Nat.add_div_le_div_add_div_add_one a t r
  have := Nat.zero_le (t / r)
  omega

/-- Reflected-window version (the reflected target need not be nonnegative).
The integer argument is reduced modulo `r*h`. -/
theorem card_reflected_le {r h k : ℕ} [NeZero (r*h)] {B : Finset ℕ}
    (hB : RowCap B r k) (c : ℤ) (t : ℕ) :
    ((range t).filter (fun x : ℕ => (((c-(x:ℤ) : ℤ) : ZMod (r*h)).val) ∈ B)).card ≤
      k * (t / r + 2) := by
  let b := ((c-t : ℤ) : ZMod (r*h)).val
  apply le_trans _ (card_window_le (h := h) hB (b+1) t)
  apply card_le_card_of_injOn (fun x : ℕ => b+t-x)
  · intro x hx
    obtain ⟨hx, hmem⟩ := mem_filter.mp hx
    have hxt := mem_range.mp hx
    change b+t-x ∈ _
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    have hb : (↑b : ZMod (r*h)) = ((c-t : ℤ) : ZMod (r*h)) := ZMod.natCast_zmod_val _
    have H : ((b+t-x : ℕ) : ZMod (r*h)) = ((c-x : ℤ) : ZMod (r*h)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, hb]
      push_cast
      abel
    rw [← ZMod.val_natCast, H]
    exact hmem
  · intro x hx y hy eq
    have hx := mem_range.mp (mem_filter.mp hx).1
    have hy := mem_range.mp (mem_filter.mp hy).1
    change b+t-x = b+t-y at eq
    omega

/-- Physical packed digit `x + p*ρ + ps*(y + p*η)`. -/
def pack (p s ρ η x y : ℕ) := x + p*ρ + (p*s) * (y + p*η)

lemma pack_div {p s ρ : ℕ} (hp : 0 < p) (hρ : ρ < s) {x : ℕ} (hx : x < p) (η y : ℕ) :
    pack p s ρ η x y / (p*s) = y + p*η := by
  have hrs : 0 < p*s := Nat.mul_pos hp (by omega)
  have hlo : x+p*ρ < p*s := by
    have hc := Nat.mul_le_mul_left p hρ
    rw [Nat.mul_succ] at hc
    omega
  simp [pack, Nat.add_mul_div_left _ _ hrs, Nat.div_eq_of_lt hlo]

/-- Any fiber of `x ↦ x²/u+w` has at most two field elements. -/
lemma card_curve_fiber {F : Type*} [Field F] [DecidableEq F] (X : Finset F) (u w z : F)
    (hu : u ≠ 0) : (X.filter (fun x => x^2/u+w=z)).card ≤ 2 := by
  rcases (X.filter (fun x => x^2/u+w=z)).eq_empty_or_nonempty with he | ⟨a, ha⟩
  · rw [he]; simp
  · have ha := (mem_filter.mp ha).2
    have hsub : X.filter (fun x => x^2/u+w=z) ⊆ ({a,-a} : Finset F) := by
      intro x hx
      have hs := add_right_cancel ((mem_filter.mp hx).2.trans ha.symm)
      have hs : x^2=a^2 := (div_left_inj' hu).mp hs
      simpa using sq_eq_sq_iff_eq_or_eq_neg.mp hs
    exact (card_le_card hsub).trans (by simpa using (card_insert_le a ({-a} : Finset F)))

/-- Fixed-guards quadratic graph (or any subset of its abscissae, e.g. after trimming
and hashing). Includes optional vertical drift `w`. -/
noncomputable def curveDigit {p : ℕ} [Fact p.Prime] (s ρ η : ℕ) (u w : ZMod p)
    (X : Finset (ZMod p)) : Finset ℕ :=
  X.image (fun x => pack p s ρ η x.val (x^2/u+w).val)

theorem rowCap_curveDigit {p s ρ : ℕ} [Fact p.Prime] (hρ : ρ < s) (η : ℕ)
    (u w : ZMod p) (hu : u ≠ 0) (X : Finset (ZMod p)) : RowCap (curveDigit s ρ η u w X) (p*s) 2 := by
  intro b
  rw [curveDigit, filter_image]
  refine card_image_le.trans ((card_le_card ?_).trans (card_curve_fiber X u w (b : ZMod p) hu))
  intro x hx
  obtain ⟨hx, eq⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx, ?_⟩
  rw [pack_div (Fact.out : p.Prime).pos hρ (ZMod.val_lt _)] at eq
  have he := congrArg (fun n : ℕ => (n : ZMod p)) eq
  simpa using he

/-- Linear window bound for arbitrary nonnegative summands dominated by the digit mask.
Here `c` is an integer because the upper digit target in a boundary slab may be negative. -/
theorem sum_reflected_le {r h k : ℕ} [NeZero (r*h)] {B : Finset ℕ} (hB : RowCap B r k)
    (c : ℤ) (t : ℕ) {f : ℕ → ℝ} (hf : ∀ i ∈ range t,
      f i ≤ if ((c-(i:ℤ) : ℤ) : ZMod (r*h)).val ∈ B then 1 else 0) :
    (∑ i ∈ range t, f i) ≤ (k : ℝ) * ((t : ℝ) / r + 2) := by
  have hh := card_reflected_le (h := h) hB c t
  calc
    _ ≤ ∑ i ∈ range t, (if ((c-(i:ℤ) : ℤ) : ZMod (r*h)).val ∈ B then 1 else 0 : ℝ) := sum_le_sum hf
    _ ≤ (k : ℝ) * ((t / r : ℕ) + 2) := by rw [sum_boole]; exact_mod_cast hh
    _ ≤ _ := by gcongr; exact Nat.cast_div_le

/-- Square-root window bound when only one partial digit of square-ish size occurs.
Allows `t` up to four complete periods of a digit of size `r²`. -/
theorem sum_reflected_le_sqrt {r h k : ℕ} [NeZero (r*h)] {B : Finset ℕ}
    (hB : RowCap B r k) (c : ℤ) {t : ℕ} (ht : t ≤ 4*r^2) {f : ℕ → ℝ}
    (hf : ∀ i ∈ range t, f i ≤ if ((c-(i:ℤ) : ℤ) : ZMod (r*h)).val ∈ B then 1 else 0) :
    (∑ i ∈ range t, f i) ≤ 4*k*Real.sqrt t := by
  rcases Nat.eq_zero_or_pos t with rfl | hpos
  · simp
  have hr0 : 0 < r := by have e := NeZero.ne (r*h); apply Nat.pos_of_ne_zero; rintro rfl; simp at e
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr0
  have hr'' : (t:ℝ) ≤ 4*(r:ℝ)^2 := by exact_mod_cast ht
  have ht0 : 0 ≤ (t:ℝ) := by positivity
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast hpos
  have hs := Real.sq_sqrt ht0
  have ht' : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht1
  have ha : Real.sqrt t ≤ 2*r := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  have hratio : (t:ℝ)/r ≤ 2*Real.sqrt t := (div_le_iff₀ hr').mpr
    (by nlinarith [mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg (t:ℝ))])
  apply (sum_reflected_le hB c t hf).trans
  have hbound : (t:ℝ)/r+2 ≤ 4*Real.sqrt t := by linarith
  calc (k:ℝ) * ((t:ℝ)/r+2) ≤ k * (4*Real.sqrt t) := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg k)
       _ = 4*k*Real.sqrt t := by ring

/-- A vertical-section cap for an arbitrary raw plane label survives guarded radix packing. -/
theorem rowCap_packFixed {p s ρ : ℕ} [NeZero p] (hρ : ρ<s) (η : ℕ)
    (F : Finset (ZMod p × ZMod p)) (k : ℕ)
    (hF : ∀ y, (F.filter (fun z => z.2=y)).card ≤ k) :
    RowCap (F.image (fun z => pack p s ρ η z.1.val z.2.val)) (p*s) k := by
  intro b
  rw [filter_image]
  refine card_image_le.trans ((card_le_card ?_).trans (hF (b : ZMod p)))
  intro x hx
  obtain ⟨hx, he⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx, ?_⟩
  rw [pack_div (NeZero.pos p) hρ (ZMod.val_lt _)] at he
  have H := congrArg (fun n : ℕ => (n : ZMod p)) he
  simpa using H

/-- Full support obtained by allowing both guards to vary freely. -/
theorem rowCap_packFull {p : ℕ} [NeZero p] (s : ℕ) (F : Finset (ZMod p × ZMod p)) (k : ℕ)
    (hF : ∀ y, (F.filter (fun z => z.2=y)).card ≤ k) :
    RowCap (((range s) ×ˢ (range s)).biUnion (fun ab =>
      F.image (fun z => pack p s ab.1 ab.2 z.1.val z.2.val))) (p*s) (s^2*k) := by
  have h := rowCap_biUnion (ι := ℕ × ℕ) (r := p*s) ((range s) ×ˢ (range s)) (fun ab : ℕ × ℕ =>
      F.image (fun z => pack p s ab.1 ab.2 z.1.val z.2.val)) (fun _ => k)
      (fun ab hab => rowCap_packFixed (ρ := ab.1) (s := s) (mem_range.mp (mem_product.mp hab).1) ab.2 F k hF)
  simpa [pow_two] using h

end Erdos66.Section7
