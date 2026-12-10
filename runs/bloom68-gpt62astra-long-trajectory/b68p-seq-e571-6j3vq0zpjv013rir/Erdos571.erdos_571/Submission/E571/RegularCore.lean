import Submission.E571.RegularCount

/-! # An induced almost-regular core

Maximize the normalized edge count. In the maximizer, the vertices above the
high-degree cutoff form a small set. A proportional share of their incidences
can be captured on twice as many vertices, so maximality bounds their total
contribution. After deleting them, maximize a linear surplus to prune the
low degrees without exhausting the graph. -/

namespace E571.Regular
open Finset SimpleGraph

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Maximize the density over all vertex subsets. The strict edge hypothesis
excludes the empty host and ensures the maximizing set is nonempty. -/
lemma density_max [Fintype V] {C s : ℝ} (hC : 0 < C)
    (he : C * (Fintype.card V : ℝ) ^ (1+s) < G.edgeFinset.card) :
    ∃ (A : Finset V) (ρ : ℝ), A.Nonempty ∧ C < ρ ∧
      mass G A A = ρ * (A.card : ℝ) ^ (1+s) ∧
      ∀ B : Finset V, mass G B B ≤ ρ * (B.card : ℝ) ^ (1+s) := by
  classical
  let score (B : Finset V) := mass G B B / (B.card : ℝ) ^ (1+s)
  have hu : C * ((univ : Finset V).card : ℝ) ^ (1+s) < mass G univ univ := by
    rw [mass_univ, card_univ]; linarith [Nat.cast_nonneg (α := ℝ) G.edgeFinset.card]
  have hpos : 0 < mass G univ univ := (mul_nonneg hC.le (by positivity)).trans_lt hu
  have hu' : (univ : Finset V).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, mass_empty] at hpos
    exact lt_irrefl _ hpos
  have huC : C < score univ :=
    (lt_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hu'.card_pos) _)).mpr hu
  obtain ⟨A,_,hmax⟩ := (univ : Finset (Finset V)).exists_max_image score univ_nonempty
  have hρ := huC.trans_le (hmax _ (mem_univ _))
  have hρpos := hC.trans hρ
  have hA : A.Nonempty := by
    by_contra hn
    simp [score, not_nonempty_iff_eq_empty.mp hn] at hρpos
  have hpow (B : Finset V) (hB : B.Nonempty) : 0 < (B.card : ℝ) ^ (1+s) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hB.card_pos) _
  refine ⟨A,score A,hA,hρ,(div_mul_cancel₀ _ (hpow A hA).ne').symm,?_⟩
  intro B
  rcases B.eq_empty_or_nonempty with rfl | hB
  · rw [mass_empty]; positivity
  · exact (div_le_iff₀ (hpow B hB)).mp (hmax B (mem_univ _))

/-- A set of size at most `ξ m` in a density maximizer carries at most a
quarter of the directed incidences. The capturing set `T` need not be
disjoint from `S`: `S ∪ T` still contains every incidence from `T` to `S`. -/
lemma small_set_mass {A S : Finset V} {s ξ ρ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hξ : 0 < ξ) (hξs : ξ ^ s = 1/16) (hρ : 0 < ρ)
    (hmax : ∀ B : Finset V, mass G B B ≤ ρ * (B.card : ℝ) ^ (1+s))
    (hS : S ⊆ A) (hsize : (S.card : ℝ) ≤ ξ * A.card) :
    mass G S A ≤ A.card * (ρ * (A.card : ℝ)^s) / 4 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [mass_empty]; positivity
  let l : ℝ := S.card
  let m : ℝ := A.card
  have hl : 0 < l := by dsimp [l]; exact_mod_cast hne.card_pos
  have hm : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨T,_,hT,hsum⟩ := proportional_subset A (fun x => (degIn G S x : ℝ)) S.card
    (card_le_card hS)
  have hcard : ((S ∪ T).card : ℝ) ≤ 2*l := calc
    ((S ∪ T).card : ℝ) ≤ (S.card : ℝ) + T.card := by exact_mod_cast card_union_le S T
    _ = 2*l := by rw [hT]; dsimp [l]; ring
  have hcap : mass G T S ≤ ρ * (2*l)^(1+s) := calc
    mass G T S ≤ mass G (S ∪ T) (S ∪ T) := mass_mono G subset_union_right subset_union_left
    _ ≤ _ := hmax _
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hcard (by linarith)) hρ.le
  have htwo : (2 : ℝ)^(1+s) ≤ 4 := by
    calc (2 : ℝ)^(1+s) ≤ (2 : ℝ)^(2 : ℝ) :=
           Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
         _ = _ := by norm_num
  have hlpow : l^s ≤ (ξ*m)^s := Real.rpow_le_rpow hl.le hsize hs.le
  apply le_of_mul_le_mul_left (a := l) ?_ hl
  calc
    l * mass G S A = l * mass G A S := by rw [mass_comm G S A]
    _ ≤ m * mass G T S := hsum
    _ ≤ m * (ρ * (2*l)^(1+s)) := mul_le_mul_of_nonneg_left hcap hm
    _ = l * (m*ρ*2^(1+s)*l^s) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hl.le, Real.rpow_add hl, Real.rpow_one]; ring
    _ ≤ l * (m*ρ*4*(ξ*m)^s) := by gcongr
    _ = l * (m*(ρ*m^s)/4) := by rw [Real.mul_rpow hξ.le hm, hξs]; ring

/-- Prune low degrees by maximizing the surplus over the vertex cost `d/4`.
The initial surplus is positive; erasing any one surviving vertex cannot
increase it. -/
lemma prune {L : Finset V} {m d : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hsize : (L.card : ℝ) ≤ m) (hdense : m*d/2 ≤ mass G L L) :
    ∃ B ⊆ L, B.Nonempty ∧ ∀ x ∈ B, d/8 ≤ (degIn G B x : ℝ) := by
  classical
  let surplus (B : Finset V) := mass G B B - (d/4)*B.card
  have hpos : 0 < surplus L := by
    dsimp [surplus]
    linarith only [mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ d/4), hdense, mul_pos hm hd]
  obtain ⟨B,hB,hmax⟩ := L.powerset.exists_max_image surplus L.powerset_nonempty
  have hbL := mem_powerset.mp hB
  have hbpos := hpos.trans_le (hmax L (mem_powerset.mpr Subset.rfl))
  have hne : B.Nonempty := by
    by_contra hn
    simp [surplus, not_nonempty_iff_eq_empty.mp hn] at hbpos
  refine ⟨B,hbL,hne,?_⟩
  intro x hx
  have herase := hmax (B.erase x) (mem_powerset.mpr ((erase_subset _ _).trans hbL))
  have hcard : ((B.erase x).card : ℝ) + 1 = B.card := by exact_mod_cast card_erase_add_one hx
  dsimp only [surplus] at herase
  rw [← hcard] at herase
  linarith only [herase, mass_erase G hx]

/-- Trim the high degrees in the density maximizer and then apply `prune`.
All remaining degrees are compared to the *same* original mean degree. -/
lemma almost_regular_core {A : Finset V} {s ξ ρ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hξ : 0 < ξ) (hξs : ξ^s = 1/16) (hρ : 0 < ρ) (hA : A.Nonempty)
    (heq : mass G A A = ρ * (A.card : ℝ)^(1+s))
    (hmax : ∀ B : Finset V, mass G B B ≤ ρ * (B.card : ℝ)^(1+s)) :
    ∃ B ⊆ A, B.Nonempty ∧ ∀ x ∈ B,
      ρ * (A.card : ℝ)^s / 8 ≤ degIn G B x ∧ (degIn G B x : ℝ) ≤ ρ * (A.card : ℝ)^s / ξ := by
  classical
  let m : ℝ := A.card
  let d := ρ*m^s
  have hm : 0 < m := by dsimp [m]; exact_mod_cast hA.card_pos
  have hd : 0 < d := mul_pos hρ (Real.rpow_pos_of_pos hm _)
  have hmass : mass G A A = m*d := by
    change mass G A A = m*(ρ*m^s)
    change mass G A A = ρ*m^(1+s) at heq
    rw [heq, Real.rpow_add hm, Real.rpow_one]; ring
  let S := A.filter fun x => d/ξ < (degIn G A x : ℝ)
  have hS : S ⊆ A := filter_subset _ _
  have hcount : (S.card : ℝ) * (d/ξ) ≤ m*d := calc
    (S.card : ℝ)*(d/ξ) ≤ mass G S A := by
      simpa only [mass, nsmul_eq_mul] using S.card_nsmul_le_sum (fun x => (degIn G A x : ℝ))
        (d/ξ) fun x hx => (mem_filter.mp hx).2.le
    _ ≤ mass G A A := mass_mono G hS Subset.rfl
    _ = _ := hmass
  have hsize : (S.card : ℝ) ≤ ξ*m := by
    apply le_of_mul_le_mul_right (a := d/ξ) _ (by positivity)
    calc (S.card : ℝ) * (d/ξ) ≤ m*d := hcount
         _ = (ξ*m) * (d/ξ) := by field_simp
  have hsmall := small_set_mass G hs hs' hξ hξs hρ hmax hS hsize
  change mass G S A ≤ m*d/4 at hsmall
  let L := A \ S
  have hdense : m*d/2 ≤ mass G L L := by
    linarith only [mass_remove G hS, hmass, hsmall]
  have hL : L ⊆ A := sdiff_subset
  obtain ⟨B,hBL,hne,hmin⟩ := prune G hm hd (by dsimp [m]; exact_mod_cast card_le_card hL) hdense
  refine ⟨B,hBL.trans hL,hne,?_⟩
  intro x hx
  have hxL := mem_sdiff.mp (hBL hx)
  have hle : (degIn G A x : ℝ) ≤ d/ξ := le_of_not_gt fun hh => hxL.2 (mem_filter.mpr ⟨hxL.1,hh⟩)
  exact ⟨hmin x hx, le_trans (by exact_mod_cast degIn_mono G (hBL.trans hL) x) hle⟩

end E571.Regular
