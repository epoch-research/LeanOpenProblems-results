import Submission.LinksAtoms184

/-! Weights for the offer at each position, before uniform port slots are
attached. Grouping positions by **key**, not by palette, spends demand once. -/
namespace EG184.Linking
noncomputable section
set_option linter.style.openClassical false
open scoped Classical
open Finset Smoothing
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B}
  {F : Fans J B P} {D : Ready F} (R : Sketch D)

abbrev Pos := Positions R.routes
abbrev key (j : Pos R) := (hopAt R.routes j).key
def market (j : Pos R) := offers J B.Z B.H P.col (key R j) (D.rs.get j.1).side
def prob (j : Pos R) (a : Tri V) := J.wt a / J.mass (market R j)
def chance (j : Pos R) (Q : Tri V → Prop) [DecidablePred Q] : ℝ := ∑ a ∈ market R j with Q a, prob R j a

private theorem W_pos (j : Pos R) : 0 < J.W B.Z B.H (key R j) := by
  have hj : j ∈ univ.filter (fun i : Pos R => key R i = key R j) := mem_filter.mpr ⟨mem_univ _,rfl⟩
  exact (mul_pos (by norm_num : 0 < (10^8 : ℝ)) (Nat.cast_pos.mpr (card_pos.mpr ⟨j,hj⟩))).trans_le
    (R.demand _ (R.known j))

private theorem stock_bound (j : Pos R) : J.W B.Z B.H (key R j) ≤ 500 * J.mass (market R j) :=
  P.stock _ (R.known j) _

private theorem market_pos (j : Pos R) : 0 < J.mass (market R j) := by
  linarith only [W_pos R j, stock_bound R j]

theorem prob_nonneg (j : Pos R) (a : Tri V) : 0 ≤ prob R j a :=
  div_nonneg (wt_nonneg J _) (market_pos R j).le

theorem prob_total (j : Pos R) : ∑ a ∈ market R j, prob R j a = 1 := by
  simp only [prob, ← sum_div]; exact div_self (market_pos R j).ne'

theorem subtype_chance (j : Pos R) (Q : Tri V → Prop) [DecidablePred Q] :
    (∑ a : market R j with Q a.val, prob R j a.val) = chance R j Q := by
  simp only [chance, sum_filter]
  exact sum_coe_sort (market R j) (fun a => if Q a then prob R j a else 0)

/-- Enlarge a tested offer fiber to the raw atom fiber. The normalization
loses at most the painted inventory factor, separately on each side. -/
private theorem chance_le (j : Pos R) (Q : Tri V → Prop) [DecidablePred Q] : chance R j Q ≤
    500 * J.mass ((J.atoms B.Z B.H (key R j)).filter Q) / J.W B.Z B.H (key R j) := by
  let m := J.mass ((J.atoms B.Z B.H (key R j)).filter Q)
  have hm : 0 ≤ m := mass_nonneg J _
  have sub : (market R j).filter Q ⊆ (J.atoms B.Z B.H (key R j)).filter Q :=
    filter_subset_filter _ (filter_subset ..)
  simp only [chance, prob, ← sum_div]
  calc
    J.mass ((market R j).filter Q) / J.mass (market R j) ≤ m / J.mass (market R j) :=
      div_le_div_of_nonneg_right (mass_mono J sub) (market_pos R j).le
    _ ≤ 500 * m / J.W B.Z B.H (key R j) := (div_le_div_iff₀ (market_pos R j) (W_pos R j)).mpr <| calc
      _ ≤ m * (500 * J.mass (market R j)) := mul_le_mul_of_nonneg_left (stock_bound R j) hm
      _ = _ := by ring

/-- Group the probabilities for `e` by class, canceling the total class
weight against the position budget for that class. Unused classes cost zero. -/
theorem edge_load (e : Sym2 V) : (∑ j, chance R j (fun a => e ∈ linkEdges a)) ≤ 1 / 100 := by
  let p (j : Pos R) := chance R j (fun a => e ∈ linkEdges a)
  let S (k : Key V) := univ.filter (fun j : Pos R => key R j = k)
  let W (k : Key V) := J.W B.Z B.H k
  let m (k : Key V) := J.mass (edgeAtoms B k e)
  have part (k : Key V) (hk : k ∈ J.keys B.H) :
      (∑ j ∈ S k, p j) ≤ (500 / 10^8 : ℝ) * m k := by
    rcases (S k).eq_empty_or_nonempty with he | ⟨j₀,h₀⟩
    · rw [he,sum_empty]; exact mul_nonneg (by norm_num) (mass_nonneg J _)
    have hw : 0 < W k := (mem_filter.mp h₀).2 ▸ W_pos R j₀
    have hd : (10^8 : ℝ) * ((S k).card : ℝ) ≤ W k := R.demand _ hk
    calc
      _ ≤ ∑ _j ∈ S k, 500 * m k / W k := by
        apply sum_le_sum; intro j hj
        rw [← (mem_filter.mp hj).2]; exact chance_le R j (fun a => e ∈ linkEdges a)
      _ = (S k).card * (500 * m k / W k) := by simp
      _ ≤ (500 / 10^8 : ℝ) * m k := by
        rw [← mul_div_assoc, div_le_iff₀ hw]
        linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ m k from mass_nonneg J _)]
  calc
    (∑ j, p j) = ∑ k ∈ J.keys B.H, ∑ j ∈ S k, p j :=
      (sum_fiberwise_of_maps_to (fun j _ => R.known j) p).symm
    _ ≤ ∑ k ∈ J.keys B.H, (500 / 10^8 : ℝ) * m k := sum_le_sum part
    _ = (500 / 10^8 : ℝ) * ∑ k ∈ J.keys B.H, m k := (mul_sum ..).symm
    _ ≤ _ := by have h : (∑ k ∈ J.keys B.H, m k) ≤ 4 := raw_edge_bound B e; linarith only [h]

/-- `false` is the left port. Only a right port which is ordinary is tested. -/
def tested (b : Bool) (k : Key V) : Prop := if b then ordinary k.2 else True
def endpoint (b : Bool) (a : Tri V) : V := if b then a.2.2 else a.1

private theorem one_port (ht : 0 < t) (j : Pos R) (b : Bool) (x : V) :
    chance R j (fun a => tested b (key R j) ∧ endpoint b a = x) ≤ 500 / (t : ℝ)^200 := by
  let k := key R j
  let Q (a : Tri V) := tested b k ∧ endpoint b a = x
  have ht' := pow_pos (Nat.cast_pos.mpr ht : 0 < (t : ℝ)) 200
  by_cases h : tested b k
  · have soft : (t : ℝ)^200 * J.mass ((J.atoms B.Z B.H k).filter Q) ≤ J.W B.Z B.H k := by
      cases b with
      | false => simpa only [Q, h, true_and, endpoint, Bool.false_eq_true, ↓reduceIte] using B.left k (R.known j) x
      | true => simpa only [Q, h, true_and, endpoint, ↓reduceIte] using B.last k (R.known j) h x
    apply (chance_le R j Q).trans ((div_le_div_iff₀ (W_pos R j) ht').mpr ?_)
    calc
      _ = 500 * ((t : ℝ)^200 * J.mass ((J.atoms B.Z B.H k).filter Q)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left soft (by norm_num)
  · change chance R j Q ≤ _
    simp only [chance, Q, h, false_and, filter_false, sum_empty]; positivity

private theorem port_incident (j : Pos R) (b : Bool) (x : V)
    (h : ((market R j).filter fun a => tested b (key R j) ∧ endpoint b a = x).Nonempty) :
    J.cell x ∈ J.cl ∧ ((key R j).1 = J.cell x ∨ (key R j).2 = .inl (J.cell x)) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨hm,htest,hx⟩ := mem_filter.mp ha
  have g := geometry B (R.known j) (mem_filter.mp hm).1
  subst x
  cases b with
  | false => exact ⟨(J.core_spec (mem_filter.mp g.first).1).1, Or.inl g.cell.symm⟩
  | true => exact ⟨(J.core_spec (mem_filter.mp g.last).1).1, Or.inr (g.rightCell htest)⟩

/-- Bound the marginal for a fixed port on a fixed side, before dividing
among slots. Only positions incident to its cell can contribute. -/
theorem port_load (ht : 20000000 ≤ t) (b : Bool) (x : V) :
    (∑ j, chance R j (fun a => tested b (key R j) ∧ endpoint b a = x)) ≤ (t^900 : ℕ) / (100 : ℝ) := by
  let Q (j : Pos R) (a : Tri V) := tested b (key R j) ∧ endpoint b a = x
  let hits (j : Pos R) := ((market R j).filter (Q j)).Nonempty
  let S := univ.filter hits
  have size : S.card ≤ 200 * J.U.card := by
    rcases S.eq_empty_or_nonempty with he | ⟨j,hj⟩
    · simp [he]
    have hc := (port_incident R j b x (mem_filter.mp hj).2).1
    apply le_trans _ (R.incidents _ hc)
    apply card_le_card; intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (port_incident R i b x (mem_filter.mp hi).2).2⟩
  have scale : 200 * J.U.card * 500 * 100 ≤ t^900 * t^200 := by
    rw [← pow_add]
    exact (show 200 * J.U.card * 500 * 100 ≤ 20000000 * t^1000 by have := J.hi; omega).trans
      (Router.scale_le (by omega) ht (by decide))
  calc
    (∑ j, chance R j (Q j)) = ∑ j ∈ S, chance R j (Q j) := by
      apply (sum_filter_of_ne _).symm; intro j _ hj; by_contra hn
      exact hj (by simp only [chance, not_nonempty_iff_eq_empty.mp hn, sum_empty])
    _ ≤ ∑ _j ∈ S, 500 / (t : ℝ)^200 := sum_le_sum fun j _ => one_port R (by omega) j b x
    _ = (S.card : ℝ) * (500 / (t : ℝ)^200) := by simp
    _ ≤ ((200 * J.U.card : ℕ) : ℝ) * (500 / (t : ℝ)^200) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega : 0 < t)) _) (by norm_num)).mpr
      exact_mod_cast scale

end
end EG184.Linking
