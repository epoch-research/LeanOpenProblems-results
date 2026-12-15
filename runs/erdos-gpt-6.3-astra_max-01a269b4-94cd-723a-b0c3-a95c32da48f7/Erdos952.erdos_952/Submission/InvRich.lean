import Submission.InvData
/-! Extracting small lists from a concentrated translation average. -/
noncomputable section
namespace Moat.Inv
open Finset
open scoped BigOperators Pointwise
variable {K j h b d : ℕ} {i : SP}

private lemma level_card {v : F i → ℝ} {m : ℝ} (hn : ∀ x, 0 ≤ v x) (hm : ∑ x, v x ≤ m)
    (A : Finset (F i)) (u : ℤ) (hu : ∀ x ∈ A, E u ≤ v x) :
    (A.card : ℝ) ≤ m / E u := by
  rw [le_div_iff₀ (E_pos _), ← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum hu).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (fun x _ _ ↦ hn x)).trans hm)

/-- Up to the contribution of the light atoms, the mass on `H` is carried by
edges from `X` to `Y` with sum in `-H`. The two light-atom errors are summed
using the total mass of the other factor. -/
private lemma mix_graph (f : Test i b) (g : F i → ℝ) (hn : ∀ a, 0 ≤ g a)
    (hm : ∑ a, g a ≤ 1) (H X Y : Finset (F i)) (r s t : ℤ)
    (hg : ∀ x, g x ≤ E t) (hx : ∀ x, E r ≤ g x → x ∈ X)
    (hy : ∀ a, E s ≤ f a → -a ∈ Y) :
    (∑ z ∈ H, mix g f z) ≤ (H.card : ℝ) * (E r * i.p + E s) +
      (↑((X ×ˢ Y).filter fun e ↦ e.1 + e.2 ∈ -H).card : ℝ) * (E t * E b) := by
  let D := ((univ : Finset (F i)) ×ˢ H).filter fun e ↦ e.1 ∈ X ∧ -(e.1 + e.2) ∈ Y
  have hc : D.card ≤ ((X ×ˢ Y).filter fun e ↦ e.1 + e.2 ∈ -H).card := by
    refine card_le_card_of_injOn (fun p ↦ (p.1, -(p.1 + p.2))) ?_ ?_
    · intro p hp
      obtain ⟨hp, hx', hy'⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨mk_mem_product hx' hy', ?_⟩
      change p.1 + -(p.1 + p.2) ∈ -H
      rw [show p.1 + -(p.1 + p.2) = -p.2 by abel]
      exact neg_mem_neg (mem_product.mp hp).2
    · rintro ⟨x,z⟩ _ ⟨y,w⟩ _ he
      simp only [Prod.mk.injEq, neg_inj] at he
      obtain ⟨rfl, he⟩ := he
      rw [add_left_cancel he]
  calc
    _ = ∑ e ∈ (univ : Finset (F i)) ×ˢ H, g e.1 * f (e.1 + e.2) := by
      rw [sum_product_right]; rfl
    _ ≤ (∑ e ∈ (univ : Finset (F i)) ×ˢ H, (E r * f (e.1 + e.2) + g e.1 * E s)) +
        ∑ _ ∈ D, E t * E b := by
      unfold D
      rw [sum_filter, ← sum_add_distrib]
      refine sum_le_sum fun ⟨x,z⟩ _ ↦ ?_
      dsimp only
      have hr := mul_nonneg (E_nonneg r) (f.lo (x+z))
      have hs := mul_nonneg (hn x) (E_nonneg s)
      split
      · exact (mul_le_mul (hg x) (f.hi _) (f.lo _) (E_nonneg _)).trans
          (le_add_of_nonneg_left (add_nonneg hr hs))
      · rename_i hbad
        rw [add_zero]
        by_cases h : E r ≤ g x
        · have h' : f (x+z) ≤ E s := le_of_not_ge fun h' ↦ hbad ⟨hx x h, hy _ h'⟩
          exact (mul_le_mul_of_nonneg_left h' (hn x)).trans (le_add_of_nonneg_left hr)
        · exact (mul_le_mul_of_nonneg_right (le_of_not_ge h) (f.lo _)).trans
            (le_add_of_nonneg_right hs)
    _ ≤ _ := by
      rw [sum_product_right, sum_const, nsmul_eq_mul]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun z _ ↦ ?_
      dsimp only
      rw [sum_add_distrib, ← mul_sum, shift_sum, ← sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left f.mass (E_nonneg _))
        (mul_le_of_le_one_left (E_nonneg _) hm)

/-- Convert a lower bound on the mass to the edge count for `rich_graph_add`.
The discarded atoms account for at most half the given lower bound. -/
private lemma many_edges {q n m : ℝ} (hd : 1 ≤ d) (hp : E j ≤ q) (hp' : q ≤ E (j+1))
    (hn : n ≤ E ((j:ℤ)-b+10001*d))
    (hm : E (-2*(d:ℤ)) * q ≤
      n * (E ((b:ℤ)-30000*d-j) * q + E ((b:ℤ)-30000*d)) +
      m * (E ((b:ℤ)+7000*d-j) * E b)) :
    E ((j:ℤ)-b)^2 / E (40000*(d:ℤ)) ≤ m := by
  have hq := (E_pos _).trans_le hp
  have hs : E ((b:ℤ)-30000*d-j) * q + E ((b:ℤ)-30000*d) ≤ E ((b:ℤ)-30000*d+1+1) := by
    refine E_sum_le ?_ (order_E (by omega))
    refine (mul_le_mul_of_nonneg_left hp' (E_nonneg _)).trans ?_
    rw [E_mul, E_le]; omega
  have hl : n * (E ((b:ℤ)-30000*d-j) * q + E ((b:ℤ)-30000*d)) ≤ E ((j:ℤ)-2*d-1) := by
    refine (mul_le_mul hn hs (by positivity) (E_nonneg _)).trans ?_
    rw [E_mul, E_le]; omega
  refine le_of_mul_le_mul_right ?_ (mul_pos (E_pos ((b:ℤ)+7000*d-j)) (E_pos b))
  refine le_of_add_le_add_left (a := n * (E ((b:ℤ)-30000*d-j) * q + E ((b:ℤ)-30000*d))) ?_
  calc
    _ ≤ E ((j:ℤ)-2*d-1) + E ((j:ℤ)-2*d-1) := by
      refine add_le_add hl ?_
      simp only [E_pow, E_div, E_mul, E_le]; omega
    _ = E (-2*(d:ℤ)) * E j := by rw [E_add, E_mul, E_eq]; omega
    _ ≤ _ := (mul_le_mul_of_nonneg_left hp (E_nonneg _)).trans hm

/-- The BSG size and doubling estimates also control the triple sumset. -/
private lemma short_of_doubling {A : Finset (F i)}
    (ha : E ((j:ℤ)-b) / E (40000*(d:ℤ))^200 ≤ (A.card : ℝ))
    (hu : (A.card : ℝ) ≤ E (40000*(d:ℤ)) * E ((j:ℤ)-b))
    (h₂ : (↑(A+A).card : ℝ) ≤ E (40000*(d:ℤ))^1000 * E ((j:ℤ)-b)) :
    Short b j d A := by
  rw [E_pow, E_div] at ha
  rw [E_pow, E_mul] at h₂
  refine ⟨(order_E (by omega)).trans ha, h₂.trans (order_E (by omega)), ?_⟩
  have h := pluennecke_ruzsa_inequality_nsmul_add (card_nonempty ha) A 3
  rw [three_nsmul, ← add_assoc] at h
  have h₃ : (↑(A+A+A).card : ℝ) ≤ (↑(A+A).card / (A.card:ℝ))^3 * A.card := by
    simpa only [NNRat.cast_natCast, NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div]
      using (NNRat.cast_le (K := ℝ)).mpr h
  have hratio := div_le_div₀ (E_nonneg _) h₂ (E_pos _) ha
  refine h₃.trans ((mul_le_mul (pow_le_pow_left₀ (by positivity) hratio 3) hu
    (Nat.cast_nonneg _) (by positivity)).trans ?_)
  simp only [E_pow, E_div, E_mul, E_le]; omega

theorem rich (p : Params K j h b d) (hlo : 2^j ≤ i.p) (hhi : i.p < 2^(j+1))
    (f : Test i b) (g : F i → ℝ) (hn : ∀ a, 0 ≤ g a) (hm : ∑ a, g a ≤ 1)
    (hg : ∀ a, g a ≤ E ((b:ℤ) + 7000*d - j))
    (hw : E (-2*(d:ℤ)) ≤ waste (b-10000*d) f g) :
    ∃ A : Finset (F i), Short b j d A ∧ E (-1000000000*(d:ℤ)) ≤ ∑ a ∈ A, g a := by
  have hd : 1 ≤ d := by have := p.dh; have := p.hbig; omega
  have hp : E j ≤ (i.p:ℝ) := by rw [← E_natCast]; exact_mod_cast hlo
  have hp' : (i.p:ℝ) ≤ E (j+1) := by simpa using nat_E hhi.le
  let c := b-10000*d
  let r := (b:ℤ)-30000*d-j
  let s := (b:ℤ)-30000*d
  let H := univ.filter fun z ↦ E c ≤ mix g f z
  let X := univ.filter fun x ↦ E r ≤ g x
  let Y := univ.filter fun y ↦ E s ≤ f (-y)
  have hH : (H.card : ℝ) ≤ E ((j:ℤ)-b+10001*d) := by
    refine (level_card (mix_nn hn f) (mix_mass hn hm f) H c
      (fun _ hz ↦ (mem_filter.mp hz).2)).trans ?_
    refine (div_le_div_of_nonneg_right hp' (E_nonneg _)).trans ?_
    rw [E_div, E_le]; dsimp only [c]; omega
  have hX : (X.card : ℝ) ≤ E (40000*(d:ℤ)) * E ((j:ℤ)-b) := by
    refine (level_card hn hm X r (fun _ hx ↦ (mem_filter.mp hx).2)).trans ?_
    rw [one_div, E_inv, E_mul, E_le]; dsimp only [r]; omega
  have hY : (Y.card : ℝ) ≤ E (40000*(d:ℤ)) * E ((j:ℤ)-b) := by
    have hf : ∑ y, f (-y) ≤ i.p := (Equiv.sum_comp (Equiv.neg (F i)) f).le.trans f.mass
    refine (level_card (fun y ↦ f.lo (-y)) hf Y s (fun _ hy ↦ (mem_filter.mp hy).2)).trans ?_
    refine (div_le_div_of_nonneg_right hp' (E_nonneg _)).trans ?_
    rw [E_div, E_mul, E_le]; dsimp only [s]; omega
  have hS : (↑(-H).card : ℝ) ≤ E (40000*(d:ℤ)) * E ((j:ℤ)-b) := by
    rw [card_neg, E_mul]; exact hH.trans (order_E (by omega))
  have hmass : E (-2*(d:ℤ)) * i.p ≤ ∑ z ∈ H, mix g f z := by
    refine ((le_div_iff₀ (Nat.cast_pos.mpr i.prime.pos)).mp hw).trans ?_
    unfold H
    rw [sum_filter]
    refine sum_le_sum fun z _ ↦ ?_
    split
    · rename_i hz
      exact max_le (sub_le_self _ (E_nonneg _)) ((E_nonneg _).trans hz)
    · rename_i hz
      exact max_le (sub_nonpos.mpr (le_of_not_ge hz)) le_rfl
  have hsum := mix_graph f g hn hm H X Y r s _ hg
    (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, hx⟩)
    (fun a ha ↦ mem_filter.mpr ⟨mem_univ _, by simpa using ha⟩)
  have he := many_edges hd hp hp' hH (hmass.trans hsum)
  have hk : 2 ≤ E (40000*(d:ℤ)) := by rw [← E_one, E_le]; omega
  obtain ⟨A, haX, ha, h₂⟩ := rich_graph_add (E_pos _) hk hX hY hS he
  refine ⟨A, short_of_doubling ha ((Nat.cast_le.mpr (card_le_card haX)).trans hX) h₂, ?_⟩
  calc
    _ ≤ (E ((j:ℤ)-b) / E (40000*(d:ℤ))^200) * E r := by
      rw [E_pow, E_div, E_mul, E_le]; dsimp only [r]; omega
    _ ≤ (A.card : ℝ) * E r := mul_le_mul_of_nonneg_right ha (E_nonneg _)
    _ = ∑ _ ∈ A, E r := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun _ hx ↦ (mem_filter.mp (haX hx)).2

end Moat.Inv
