import Submission.Energy
import Submission.Height

/-! # Polynomial cardinality bound for sets with smooth restricted sums -/

open scoped BigOperators
namespace E126

private lemma count_levels (l e : ℕ) (w : ℝ) :
    (∑ j ∈ Finset.range l, if j < e then w else 0) = (min l e : ℕ) * w := by
  rw [← Finset.sum_filter]
  have heq : (Finset.range l).filter (· < e) = Finset.range (min l e) := by ext; simp
  rw [heq]; simp

theorem polybnd (A S : Finset ℕ) (hA : 2 ≤ A.card) (hpos : ∀ a ∈ A, 0 < a)
    (hp : ∀ p ∈ S, Nat.Prime p)
    (hsupp : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (rsum a b).primeFactors ⊆ S) :
    A.card ≤ 2 + 16*S.card^3 := by
  classical
  let T := A.offDiag
  have hT : T.Nonempty := by
    obtain ⟨a, ha, b, hb, hn⟩ := Finset.one_lt_card.mp hA
    exact ⟨(a,b), Finset.mem_offDiag.mpr ⟨ha, hb, hn⟩⟩
  obtain ⟨⟨u,v⟩, huv, hmax⟩ := Finset.exists_max_image T (fun z => ht z.1 z.2) hT
  obtain ⟨hu,hv,huvne⟩ := Finset.mem_offDiag.mp huv
  let H := ht u v
  have hH : 0 < H := Real.log_pos (by exact_mod_cast (show 1 < rsum u v by linarith [three_le_rsum (hpos u hu) (hpos v hv) huvne]))
  have hmax' {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hn : x ≠ y) : ht x y ≤ H :=
    hmax (x,y) (Finset.mem_offDiag.mpr ⟨hx,hy,hn⟩)
  let L (p : ℕ) := T.sup fun z => (rsum z.1 z.2).factorization p
  have hcap (p : ℕ) (hps : p ∈ S) : (L p : ℝ) * Real.log p ≤ H := by
    obtain ⟨⟨x,y⟩,hxy,heq⟩ := T.exists_mem_eq_sup hT fun z => (rsum z.1 z.2).factorization p
    obtain ⟨hx,hy,hn⟩ := Finset.mem_offDiag.mp hxy
    calc
      _ = ((rsum x y).factorization p : ℝ)*Real.log p := by dsimp only [L]; rw [heq]
      _ ≤ ∑ r ∈ S, ((rsum x y).factorization r : ℝ)*Real.log r :=
        Finset.single_le_sum (f := fun r => ((rsum x y).factorization r : ℝ)*Real.log r)
          (fun r _ => mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) hps
      _ = ht x y := log_fact_sum S (rsum_pos (hpos x hx)) (hsupp x hx y hy hn)
      _ ≤ H := hmax' hx hy hn
  have hL {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hn : x ≠ y) (p : ℕ) :
      (rsum x y).factorization p ≤ L p := Finset.le_sup (f := fun z : ℕ × ℕ => (rsum z.1 z.2).factorization p)
        (show (x,y) ∈ T from Finset.mem_offDiag.mpr ⟨hx,hy,hn⟩)
  have hdiff {b c : ℕ} (hb : b ∈ A) (hc : c ∈ A) (hne : b ≠ c) :
      (∑ p ∈ S, ∑ j ∈ Finset.range (L p), if key p j b = key p j c then Real.log p else 0) ≤
      (∑ p ∈ S, ∑ j ∈ Finset.range (L p), if key p j b = flip (key p j c) then Real.log p else 0) := by
    calc
      _ ≤ ∑ p ∈ S, ((rdif b c).factorization p : ℝ)*Real.log p := by
        refine Finset.sum_le_sum (fun p hs => ?_)
        simp_rw [key_eq_iff (hp p hs) (hpos b hb) (hpos c hc) hne, count_levels]
        gcongr <;> first | exact Real.log_natCast_nonneg _ | exact min_le_right _ _
      _ ≤ Real.log (rdif b c) := log_fact_le S (rdif_pos (hpos b hb) (hpos c hc) hne)
      _ ≤ ht b c := log_rdif_le (hpos b hb) (hpos c hc) hne
      _ = ∑ p ∈ S, ((rsum b c).factorization p : ℝ)*Real.log p :=
        (log_fact_sum _ (rsum_pos (hpos b hb)) (hsupp b hb c hc hne)).symm
      _ = _ := by
        refine Finset.sum_congr rfl (fun p hs => ?_)
        simp_rw [key_neg_iff (hp p hs) (hpos b hb) (hpos c hc), count_levels, min_eq_right (hL hb hc hne p)]
  let adj (x y p : ℕ) : ℝ := ((rsum x y).factorization p : ℝ)*Real.log p -
      (if p = 2 then Real.log 2 else 0)
  let B (x p : ℕ) := A.filter (fun y => x ≠ y ∧ H ≤ (8*S.card : ℝ)*adj x y p)
  have hmem {x p b : ℕ} : b ∈ B x p ↔ b ∈ A ∧ x ≠ b ∧ H ≤ (8*S.card : ℝ)*adj x b p := Finset.mem_filter
  have hfiber {a q : ℕ} (ha : a ∈ A) (hq : q ∈ S) : (B a q).card ≤ 8*S.card^2 := by
    by_cases hne : (B a q).Nonempty
    · obtain ⟨b,hb,hm⟩ := (B a q).exists_min_image (fun c => (rsum a c).factorization q) hne
      obtain ⟨hbA,hab,hh⟩ := hmem.mp hb
      let k := (rsum a b).factorization q
      have he := energy_fiber key (fun p j => @flip p j) (fun _ _ => flip_involutive)
        (B a q) S L H a q k hne hq (hL ha hbA hab q) hcap
        (fun x hx y hy hxy => hdiff (hmem.mp hx).1 (hmem.mp hy).1 hxy)
        (fun x hx j hj => (key_neg_iff (hp q hq) (hpos a ha) (hpos x (hmem.mp hx).1)).2
          (lt_of_lt_of_le hj (hm x hx))) (fun j _ => key_neg_self (p := q) (j := j) (hp q hq) (hpos a ha))
      change (↑(B a q).card : ℝ) * (adj a b q) ≤ (S.card : ℝ)*H at he
      have hm' := mul_le_mul_of_nonneg_left hh (show 0 ≤ ((B a q).card : ℝ) by positivity)
      have hm'' := mul_le_mul_of_nonneg_left he (show 0 ≤ (8*(S.card : ℝ)) by positivity)
      have hres : ((B a q).card : ℝ) * H ≤ (8*(S.card : ℝ)^2)*H := by nlinarith only [hm', hm'']
      exact_mod_cast (le_of_mul_le_mul_right hres hH)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  have hSn : S.Nonempty := by
    have h := log_fact_sum S (rsum_pos (hpos u hu)) (hsupp u hu v hv huvne)
    by_contra hh
    rw [Finset.not_nonempty_iff_eq_empty.mp hh, Finset.sum_empty] at h
    exact hH.ne' h.symm
  have hsc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hSn
  have hcovers {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) (hhigh : H ≤ 2 * ht a b) : b ∈ S.biUnion (B a) := by
    apply Finset.mem_biUnion.mpr
    have hs : ∑ p ∈ S, adj a b p = ht a b - (if 2 ∈ S then Real.log 2 else 0) := by
      simp only [adj, Finset.sum_sub_distrib, log_fact_sum S (rsum_pos (hpos a ha)) (hsupp a ha b hb hne),
        Finset.sum_ite_eq', ht]
    have hs' : H ≤ 8 * ∑ p ∈ S, adj a b p := by
      rw [hs]; split_ifs <;> linarith [log_two_le_frac_ht (hpos a ha) (hpos b hb) hne]
    have hle : (∑ _p ∈ S, H / (8*(S.card : ℝ))) ≤ ∑ p ∈ S, adj a b p := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      calc
        _ = H/8 := by field_simp
        _ ≤ _ := by linarith
    obtain ⟨q,hq,hqq⟩ := Finset.exists_le_of_sum_le hSn hle
    exact ⟨q,hq,hmem.mpr ⟨hb,hne, by linarith only [(div_le_iff₀ (show 0 < 8*(S.card : ℝ) by positivity)).mp hqq]⟩⟩
  have hcoverall : A ⊆ insert u (insert v (S.biUnion (B u) ∪ S.biUnion (B v))) := by
    intro x hx
    by_cases hu' : u = x
    · simp [hu']
    by_cases hv' : v = x
    · simp [hv']
    simp only [Finset.mem_insert, Finset.mem_union]
    have htri := ht_tri (a := u) (b := v) (c := x) (hpos u hu) (hpos v hv) (hpos x hx)
    change H ≤ ht u x + ht v x at htri
    by_cases hh : H ≤ 2*ht u x
    · exact .inr (.inr (.inl (hcovers hu hx hu' hh)))
    · exact .inr (.inr (.inr (hcovers hv hx hv' (by linarith))))
  have hcard {x : ℕ} (hx : x ∈ A) : (S.biUnion (B x)).card ≤ 8*S.card^3 := by
    calc
      _ ≤ ∑ q ∈ S, (B x q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ S, 8*S.card^2 := Finset.sum_le_sum fun q hq => hfiber hx hq
      _ = _ := by simp; ring
  have hc := Finset.card_le_card hcoverall
  nlinarith only [hc, Finset.card_insert_le u (insert v (S.biUnion (B u) ∪ S.biUnion (B v))),
    Finset.card_insert_le v (S.biUnion (B u) ∪ S.biUnion (B v)), Finset.card_union_le (S.biUnion (B u)) (S.biUnion (B v)), hcard hu, hcard hv]

end E126
