import Submission.EG.PaletteColor

/-! Union bounds for the five-color draw. Tests are indexed by **full** seeds
and fixed lanes; they do not condition on any vertex belonging to the draw.
The logarithmic counting cost is paid per seed vertex. -/
namespace EG.Palette
noncomputable section
open Finset Color

theorem card_le_exp_lg {V : Vs} {n : ℕ} (hv : V.card ≤ n) : (V.card : ℝ) ≤ Real.exp (lg n) := by
  have hn := (Real.log_le_iff_le_exp (by positivity : 0 < (n : ℝ)+1)).mp (log_add_one_le_lg n)
  have : (V.card : ℝ) ≤ n := by exact_mod_cast hv
  linarith

theorem exp_small {K : ℕ} (hk : 8 ≤ K) {z : ℝ} (hz : z ≤ -(K : ℝ)) : Real.exp z ≤ 1/8 := by
  have h : 8 ≤ (K : ℝ) := by exact_mod_cast hk
  calc
    _ ≤ Real.exp (-(K : ℝ)) := Real.exp_le_exp.mpr hz
    _ = 1 / Real.exp K := by rw [Real.exp_neg,one_div]
    _ ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (K : ℝ)])

theorem small_budget {u z : ℝ} {K : ℕ} (hk : 8 ≤ K) (hu : u ≤ Real.exp K) (hz : z ≤ -2*K) :
    u * Real.exp z ≤ 1/8 := calc
  _ ≤ Real.exp K * Real.exp z := mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
  _ = _ := (Real.exp_add ..).symm
  _ ≤ _ := exp_small hk (by linarith)

def BadTests {l : ℕ} (V : Vs) (m : ℕ) (X : Vs → Vs) (M : Vs → Fin l → Pairs) (H : Vs) : Prop :=
  ∃ I ⊆ V, 0 < I.card ∧ m*I.card ≤ 8*vol V (X I) ∧ ∃ a, 20*(retained (M I a) H).card < (M I a).card

/-- Sum over the cardinality of a nonempty seed, the lane, and subsets of
that cardinality. `m` is the inverse seed density, not a reservoir density. -/
theorem prob_bad_tests {V : Vs} {m b l K : ℕ} (hb : 0 < b) (hk : 8 ≤ K)
    (hN : (V.card : ℝ) ≤ Real.exp K) (hl : (l : ℝ) ≤ Real.exp K) (hscale : 9600*b*K ≤ m)
    (X : Vs → Vs) (hX : ∀ I, X I ⊆ V) (L : Fin l → Ed) (M : Vs → Fin l → Pairs)
    (hwit : ∀ I a, Witness V (X I) (L a) (M I a))
    (hsize : ∀ I a, vol V (X I) ≤ 4*b*(M I a).card) (A : Finset (Fin 5)) (hA : A.card = 2) :
    prob (fun c : Paint V => BadTests V m X M (sample V A c)) ≤ 1/8 := by
  classical
  let P (a : Fin l) (I : Vs) (c : Paint V) := m*I.card ≤ 8*vol V (X I) ∧
    20*(retained (M I a) (sample V A c)).card < (M I a).card
  have hp (a : Fin l) (i : ℕ) (I : Vs) (hi : I ∈ V.powersetCard (i+1)) :
      prob (P a I) ≤ Real.exp (-6*(K : ℝ)*(i+1)) := by
    have hj := (mem_powersetCard.mp hi).2
    by_cases h : m*I.card ≤ 8*vol V (X I)
    · have hn : 300*K*(i+1) ≤ (M I a).card := by
        apply Nat.le_of_mul_le_mul_left (c := 32*b) _ (by positivity)
        calc
          _ = (9600*b*K)*(i+1) := by ring
          _ ≤ m*(i+1) := Nat.mul_le_mul_right _ hscale
          _ ≤ 8*vol V (X I) := hj ▸ h
          _ ≤ 8*(4*b*(M I a).card) := Nat.mul_le_mul_left _ (hsize I a)
          _ = _ := by ring
      have hn' : 300*(K : ℝ)*(i+1) ≤ (M I a).card := by exact_mod_cast hn
      exact (prob_mono (fun c (hc : P a I c) => hc.2)).trans
        ((prob_small_matching (hX I) (hwit I a) A hA).trans (Real.exp_le_exp.mpr (by linarith only [hn'])))
    · simpa [P,h,prob] using (Real.exp_pos (-6*(K : ℝ)*(i+1))).le
  have hn (i : ℕ) : ((V.powersetCard (i+1)).card : ℝ) ≤ Real.exp ((K : ℝ)*(i+1)) := calc
    _ ≤ (V.card : ℝ)^(i+1) := by rw [card_powersetCard]; exact_mod_cast Nat.choose_le_pow V.card (i+1)
    _ ≤ (Real.exp K)^(i+1) := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  let block (i : ℕ) (a : Fin l) (c : Paint V) := ∃ I ∈ V.powersetCard (i+1), P a I c
  have hblock (i : ℕ) (a : Fin l) : prob (block i a) ≤ Real.exp (-5*(K : ℝ)) := calc
    _ ≤ _ := prob_exists_le_card_mul _ _ (hp a i)
    _ ≤ Real.exp ((K : ℝ)*(i+1))*Real.exp (-6*(K : ℝ)*(i+1)) :=
      mul_le_mul_of_nonneg_right (hn i) (Real.exp_pos _).le
    _ = _ := (Real.exp_add ..).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hki : (0 : ℝ) ≤ (K : ℝ)*i := by positivity
      linarith only [hki])
  have hlanes (i : ℕ) : prob (fun c => ∃ a ∈ (univ : Finset (Fin l)), block i a c) ≤
      Real.exp (-4*(K : ℝ)) := calc
    _ ≤ _ := prob_exists_le_card_mul _ _ (fun a _ => hblock i a)
    _ ≤ Real.exp K * Real.exp (-5*(K : ℝ)) := by
      simpa using
        (mul_le_mul_of_nonneg_right hl (Real.exp_pos (-5*(K : ℝ))).le)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine (prob_mono (Q := fun c => ∃ i ∈ range V.card, ∃ a ∈ (univ : Finset (Fin l)), block i a c) ?_).trans ?_
  · rintro c ⟨I,hi,hip,hiv,a,ha⟩
    have := card_le_card hi
    exact ⟨I.card-1,mem_range.mpr (by omega),a,mem_univ _,I,mem_powersetCard.mpr ⟨hi,by omega⟩,hiv,ha⟩
  · exact (prob_exists_le_card_mul _ _ (fun i _ => hlanes i)).trans (by
      rw [card_range]; exact small_budget hk hN (by linarith [Nat.cast_nonneg (α := ℝ) K]))

/-- In one draw two disjoint density-`2/5` palettes pass every matching and
list test, while at least one percent of the vertices are saved. -/
theorem exists_samples {V : Vs} {m q b l K : ℕ} (hb : 0 < b) (hk : 8 ≤ K)
    (hN : (V.card : ℝ) ≤ Real.exp K) (hl : (l : ℝ) ≤ Real.exp K) (hscale : 9600*b*K ≤ m)
    (hdeg : K ≤ m*q) (hv : 100*(m*q) ≤ V.card) (P : ℕ → Vs)
    (hP : ∀ x ∈ V, P x ⊆ V) (hcard : ∀ x ∈ V, (P x).card = 100*(m*q))
    (X : Vs → Vs) (hX : ∀ I, X I ⊆ V) (L : Fin l → Ed) (M : Vs → Fin l → Pairs)
    (hwit : ∀ I a, Witness V (X I) (L a) (M I a))
    (hsize : ∀ I a, vol V (X I) ≤ 4*b*(M I a).card) :
    ∃ B ⊆ V, ∃ C ⊆ V, Disjoint B C ∧ 100*(B ∪ C).card ≤ 99*V.card ∧
      (∀ x ∈ V, 20*(m*q) ≤ (P x ∩ B).card) ∧ (∀ x ∈ V, 20*(m*q) ≤ (P x ∩ C).card) ∧
      ¬ BadTests V m X M B ∧ ¬ BadTests V m X M C := by
  classical
  let A : Finset (Fin 5) := {0,1}
  let D : Finset (Fin 5) := {2,3}
  let U : Finset (Fin 5) := {4}
  have ha : A.card = 2 := by decide
  have hd : D.card = 2 := by decide
  let bad (F : Finset (Fin 5)) (c : Paint V) := (∃ x ∈ V, (P x ∩ sample V F c).card < 20*(m*q)) ∨
    BadTests V m X M (sample V F c)
  have hdeg' : (K : ℝ) ≤ m*q := by exact_mod_cast hdeg
  have hfail (F : Finset (Fin 5)) (hF : F.card = 2) : prob (bad F) ≤ 1/4 := by
    have hrow (x : ℕ) (hx : x ∈ V) : prob (fun c : Paint V => (P x ∩ sample V F c).card < 20*(m*q)) ≤
        Real.exp (-5*(m : ℝ)*q) := by
      refine (prob_mono (Q := fun c : Paint V => 10*(P x ∩ sample V F c).card < F.card*(P x).card)
        (fun c hc => by rw [hF,hcard x hx]; omega)).trans ((prob_small_list V (P x) (hP x hx) F).trans_eq ?_)
      rw [hF,hcard x hx]; push_cast; congr 1; ring
    have hrows := (prob_exists_le_card_mul V _ hrow).trans (small_budget hk hN (by linarith))
    exact (prob_or_le ..).trans (by linarith only [hrows,prob_bad_tests hb hk hN hl hscale X hX L M hwit hsize F hF])
  let few (c : Paint V) := 10*(sample V U c).card < V.card
  have hfew : prob few ≤ 1/8 := by
    have hu : U.card = 1 := by decide
    have hw := prob_small_list V V Subset.rfl U
    rw [hu,one_mul] at hw
    simp only [inter_eq_right.mpr (sample_sub ..),Nat.cast_one,neg_one_mul] at hw
    have hv' : 100*((m : ℝ)*q) ≤ V.card := by exact_mod_cast hv
    exact hw.trans (exp_small hk (by linarith))
  have hf := (prob_or_le (fun c => bad A c ∨ bad D c) few).trans (add_le_add
    ((prob_or_le ..).trans (add_le_add (hfail A ha) (hfail D hd))) hfew)
  obtain ⟨c,hc⟩ := exists_not_of_prob_lt_one (hf.trans_lt (by norm_num))
  let B := sample V A c
  let C := sample V D c
  have hbc : Disjoint B C := sample_disjoint V c (by decide : Disjoint A D)
  have hbcu : Disjoint (B ∪ C) (sample V U c) := disjoint_union_left.mpr
    ⟨sample_disjoint V c (by decide : Disjoint A U),sample_disjoint V c (by decide : Disjoint D U)⟩
  have hv' : (B ∪ C).card + (sample V U c).card ≤ V.card := by
    rw [← card_union_of_disjoint hbcu]
    exact card_le_card (union_subset (union_subset (sample_sub ..) (sample_sub ..)) (sample_sub ..))
  have hn : V.card ≤ 10*(sample V U c).card := le_of_not_gt fun h => hc (.inr h)
  refine ⟨B,sample_sub ..,C,sample_sub ..,hbc,by omega,?_,?_,?_,?_⟩
  · intro x hx; exact le_of_not_gt fun h => hc (.inl (.inl (.inl ⟨x,hx,h⟩)))
  · intro x hx; exact le_of_not_gt fun h => hc (.inl (.inr (.inl ⟨x,hx,h⟩)))
  · exact fun h => hc (.inl (.inl (.inr h)))
  · exact fun h => hc (.inl (.inr (.inr h)))

end
end EG.Palette
