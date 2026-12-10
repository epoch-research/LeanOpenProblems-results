import Submission.EG.ColorTails
import Submission.EG.Basic

/-!
# Finite robust edge partitions into lanes

The small-set union bound is separated from the graph application. The only
combinatorial estimates needed for it are `choose n k ≤ n^k` and `|Z| ≤ |S|`.
-/

namespace EG.Color
noncomputable section
open Finset
open scoped BigOperators

variable {α K Ω : Type*}

/-- A color class as a subset of the original ambient type, with no arbitrary
extension of the coloring outside the finite ground set. -/
def fiber (U : Finset α) (c : U → K) (a : K) : Finset α :=
  open scoped Classical in U.filter fun x => ∃ h : x ∈ U, c ⟨x,h⟩ = a

theorem fiber_subset (U : Finset α) (c : U → K) (a : K) : fiber U c a ⊆ U := by classical exact filter_subset ..

@[simp] theorem mem_fiber_of_mem (U : Finset α) (c : U → K) (a : K) {x : α} (hx : x ∈ U) :
    x ∈ fiber U c a ↔ c ⟨x,hx⟩ = a := by simp [fiber, hx]

theorem disjoint_fibers (U : Finset α) (c : U → K) :
    (Set.univ : Set K).PairwiseDisjoint (fiber U c) := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro x hi hj
  have hx := fiber_subset U c i hi
  exact hij (((mem_fiber_of_mem U c i hx).mp hi).symm.trans ((mem_fiber_of_mem U c j hx).mp hj))

theorem biUnion_fibers [DecidableEq α] [Fintype K] (U : Finset α) (c : U → K) : univ.biUnion (fiber U c) = U := by
  ext x
  exact ⟨fun h => let ⟨a,_,ha⟩ := mem_biUnion.mp h; fiber_subset U c a ha,
    fun hx => mem_biUnion.mpr ⟨c ⟨x,hx⟩, mem_univ _, (mem_fiber_of_mem U c _ hx).mpr rfl⟩⟩

/-- Bridge from sets of subtype coordinates to ambient finite sets. -/
theorem colorCount_subtype [DecidableEq α] (S U : Finset α) (c : U → K) (a : K) :
    colorCount (S.subtype (· ∈ U)) a c = (S ∩ fiber U c a).card := by
  classical
  have he : (S ∩ fiber U c a).subtype (· ∈ U) = (S.subtype (· ∈ U)).filter (fun x => c x = a) := by
    ext x; simp [x.property]
  change ((S.subtype (· ∈ U)).filter (fun x => c x = a)).card = _
  rw [← he, card_subtype, filter_eq_self.mpr (fun _ h => fiber_subset U c a (mem_inter.mp h).2)]

/-- Generic subset-pair union bound. For each `∅ ≠ S ⊆ U`, each `Z ⊆ U` of size
at most `|S|`, and each label `a`, a bad test may have probability `r^|S|`.
One outcome avoids **all** the tests under a single scalar hypothesis. -/
theorem exists_avoid_small_pairs [Fintype Ω] [Nonempty Ω] [Fintype K] [Nonempty K]
    (U : Finset α) (P : Finset α → Finset α → K → Ω → Prop) {r : ℝ} (hr : 0 ≤ r)
    (hbudget : 2 * (Fintype.card K : ℝ) * ((U.card : ℝ) + 1)^4 * r ≤ 1)
    (hp : ∀ S ⊆ U, 0 < S.card → ∀ Z ⊆ U, Z.card ≤ S.card → ∀ a, prob (P S Z a) ≤ r^S.card) :
    ∃ x : Ω, ∀ S ⊆ U, 0 < S.card → ∀ Z ⊆ U, Z.card ≤ S.card → ∀ a, ¬ P S Z a x := by
  let R : ℝ := U.card + 1
  let m : ℝ := Fintype.card K
  let q := R^2 * r
  have hR : 1 ≤ R := by simp [R]
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hm : 1 ≤ m := by dsimp [m]; exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := K)))
  have hq0 : 0 ≤ q := mul_nonneg (sq_nonneg _) hr
  have hd : 1 ≤ 2 * m * R^2 := by nlinarith [one_le_pow₀ (n := 2) hR, mul_le_mul_of_nonneg_right hm (sq_nonneg R)]
  have hb : 2 * m * R^2 * q ≤ 1 := by convert hbudget using 1; dsimp [q,R,m]; ring
  have hq : q ≤ 1 := (le_mul_of_one_le_left hq0 hd).trans hb
  have hsmall : m * q ≤ 1 / (2*R^2) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hb])
  have hsize (i k : ℕ) (hik : i ≤ k) : ((U.powersetCard i).card : ℝ) ≤ R^k := by
    rw [card_powersetCard]
    calc
      _ ≤ (U.card : ℝ)^i := by exact_mod_cast Nat.choose_le_pow U.card i
      _ ≤ R^i := by gcongr; dsimp [R]; linarith
      _ ≤ _ := pow_le_pow_right₀ hR hik
  let I (k j : ℕ) := (U.powersetCard (k+1)) ×ˢ ((U.powersetCard j) ×ˢ (univ : Finset K))
  let bad (k j : ℕ) (x : Ω) := ∃ p ∈ I k j, P p.1 p.2.1 p.2.2 x
  have hblock (k j : ℕ) (hj : j ≤ k+1) : prob (bad k j) ≤ 1 / (2*R^2) := by
    have ht (p) (hip : p ∈ I k j) : prob (P p.1 p.2.1 p.2.2) ≤ r^(k+1) := by
      obtain ⟨hS, hZ, _⟩ := (show p.1 ∈ U.powersetCard (k+1) ∧ p.2.1 ∈ U.powersetCard j ∧
        p.2.2 ∈ (univ : Finset K) by simpa [I] using hip)
      obtain ⟨hs, hk⟩ := mem_powersetCard.mp hS
      obtain ⟨hz, he⟩ := mem_powersetCard.mp hZ
      rw [← hk]; exact hp _ hs (by omega) _ hz (by omega) _
    refine (prob_exists_le_card_mul (I k j) _ ht).trans ?_
    calc
      ((I k j).card : ℝ) * r^(k+1) = ((U.powersetCard (k+1)).card : ℝ) *
        (((U.powersetCard j).card : ℝ) * m) * r^(k+1) := by simp [I,m]
      _ ≤ R^(k+1) * (R^(k+1) * m) * r^(k+1) := by
        gcongr <;> first | exact hsize _ _ le_rfl | exact hsize _ _ hj
      _ = m * q^(k+1) := by
        simp only [q, sq, mul_pow]; ring
      _ ≤ m*q := by
        gcongr
        rw [pow_succ]; exact mul_le_of_le_one_left hq0 (pow_le_one₀ hq0 hq)
      _ ≤ _ := hsmall
  have houter : prob (fun x => ∃ k ∈ range U.card, ∃ j ∈ range (k+2), bad k j x) < 1 := by
    have hstep (k) (hk : k ∈ range U.card) :
        prob (fun x => ∃ j ∈ range (k+2), bad k j x) ≤ R * (1 / (2*R^2)) := by
      refine (prob_exists_le_card_mul _ _ (fun j hj => hblock k j (by have := mem_range.mp hj; omega))).trans ?_
      gcongr
      rw [card_range]
      have hk' := mem_range.mp hk
      dsimp [R]; exact_mod_cast (by omega : k + 2 ≤ U.card + 1)
    refine (prob_exists_le_card_mul _ _ hstep).trans_lt ?_
    rw [card_range]
    calc
      (U.card : ℝ) * (R * (1 / (2*R^2))) ≤ R * (R * (1 / (2*R^2))) := by gcongr; dsimp [R]; linarith
      _ = 1/2 := by field_simp
      _ < 1 := by norm_num
  obtain ⟨x,hx⟩ := exists_not_of_prob_lt_one houter
  refine ⟨x, fun S hs hS Z hz hZ a hbad => hx ?_⟩
  have hn := Finset.card_le_card hs
  have hsucc : S.card - 1 + 1 = S.card := by omega
  refine ⟨S.card-1, mem_range.mpr (by omega), Z.card, mem_range.mpr (by omega),
    (S,Z,a), mem_product.mpr ⟨mem_powersetCard.mpr ⟨hs,hsucc.symm⟩,
    mem_product.mpr ⟨mem_powersetCard.mpr ⟨hz,rfl⟩, mem_univ a⟩⟩, hbad⟩

/-- Reading a lane cut as a single-color test on the subtype of physical edges. -/
theorem card_cross_fiber (E : Ed) (X Y : Vs) (c : E → K) (a : K) :
    (cross (fiber E c a) X Y).card = colorCount ((cross E X Y).subtype (· ∈ E)) a c := by
  rw [colorCount_subtype (cross E X Y) E c a]
  congr 1
  ext e
  simp [cross, fiber]; tauto

/-- Fixed cut, one lane. If the cut has at least `d` edges, losing a target `t`
with `3*M*t ≤ 2*d` costs at most `exp (-d/(32M))`. -/
theorem prob_small_lane_cross (E : Ed) (X Y : Vs) {M : ℕ} [NeZero M] (a : Fin M)
    {d t : ℕ} (hd : d ≤ (cross E X Y).card) (ht : 3*M*t ≤ 2*d) :
    prob (fun c : E → Fin M => (cross (fiber E c a) X Y).card < t) ≤
      Real.exp (-(d : ℝ) / (32*M)) := by
  let T := (cross E X Y).subtype (· ∈ E)
  have hT : T.card = (cross E X Y).card := by
    have he : cross E X Y ⊆ E := filter_subset ..
    simp only [T, card_subtype, filter_eq_self.mpr he]
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hdc : (d : ℝ) ≤ T.card := by rw [hT]; exact_mod_cast hd
  have htc : 3*(M : ℝ)*t ≤ 2*d := by exact_mod_cast ht
  have hle : (t : ℝ) ≤ 2 * ((T.card : ℝ) / M) / 3 := by
    rw [le_div_iff₀ (by norm_num), ← mul_div_assoc, le_div_iff₀ hM]; nlinarith
  have htail := (chernoff_color T a).lower_two_thirds
  simp only [Fintype.card_fin] at htail
  apply (prob_mono (Q := fun c => (colorCount T a c : ℝ) ≤ 2 * (T.card / (M : ℝ)) / 3)
    (fun c hc => (show (colorCount T a c : ℝ) ≤ t by
      rw [card_cross_fiber] at hc; exact_mod_cast hc.le).trans hle)).trans
  refine htail.trans (Real.exp_le_exp.mpr ?_)
  rw [← neg_div, div_div, mul_comm (M : ℝ) 32]
  exact div_le_div_of_nonneg_right (neg_le_neg hdc) (by positivity)

/-- Robust lanes on the original edge labels. The threshold is only logarithmic in
`|V|` per lane. With `M=2`, one may take `w=s/3` (natural division). -/
theorem exists_robust_lanes (V : Vs) (E : Ed) {b s M w : ℕ} (hR : Robust V E b s)
    (hb : 0 < b) (hM : 0 < M) (hw : 3*M*w ≤ 2*s)
    (hlog : 32*(M : ℝ)*Real.log (2*(M : ℝ)*((V.card : ℝ)+1)^4) ≤ s) :
    ∃ L : Fin M → Ed, univ.biUnion L = E ∧ (Set.univ : Set (Fin M)).PairwiseDisjoint L ∧
      ∀ a, Robust V (L a) b w := by
  let _ : NeZero M := ⟨hM.ne'⟩
  let T (S Z : Vs) := V \ (S ∪ Z)
  let P (S Z : Vs) (a : Fin M) (c : E → Fin M) :=
    s*S.card ≤ (cross E S (T S Z)).card ∧ (cross (fiber E c a) S (T S Z)).card < w*S.card
  let r := Real.exp (-(s : ℝ)/(32*M))
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hspos : 0 < (32 : ℝ) * M := by positivity
  have hbud : 2*(Fintype.card (Fin M) : ℝ)*((V.card : ℝ)+1)^4*r ≤ 1 := by
    simp only [Fintype.card_fin, r, neg_div, Real.exp_neg, ← div_eq_mul_inv]
    rw [div_le_one (Real.exp_pos _), ← Real.log_le_iff_le_exp (by positivity), le_div_iff₀ hspos]
    linarith
  have hp (S Z : Vs) (a : Fin M) : prob (P S Z a) ≤ r^S.card := by
    by_cases hlen : s*S.card ≤ (cross E S (T S Z)).card
    · have hwidth : 3*M*(w*S.card) ≤ 2*(s*S.card) := by
        simpa only [mul_assoc] using Nat.mul_le_mul_right S.card hw
      have hcut := prob_small_lane_cross E S (T S Z) a hlen hwidth
      apply (prob_mono (fun _ h => h.2)).trans (hcut.trans_eq ?_)
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    · simp [P, hlen, prob]; positivity
  obtain ⟨c,hc⟩ := exists_avoid_small_pairs V P (Real.exp_pos _).le hbud
    (fun S _ _ Z _ _ a => hp S Z a)
  refine ⟨fiber E c, biUnion_fibers E c, disjoint_fibers E c, fun a S hs hS hSV Z hz hZ => ?_⟩
  have hZU : Z ⊆ V := fun _ z => (mem_sdiff.mp (hz z)).1
  have hZS : Z.card ≤ S.card := by
    have : 1 * Z.card ≤ b * Z.card := Nat.mul_le_mul_right _ hb
    omega
  exact le_of_not_gt fun h => hc S hs hS Z hZU hZS a ⟨hR S hs hS hSV Z hz hZ, h⟩

end
end EG.Color
