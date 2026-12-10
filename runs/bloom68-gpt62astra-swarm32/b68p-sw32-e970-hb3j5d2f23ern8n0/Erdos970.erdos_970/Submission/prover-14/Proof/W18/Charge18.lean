import Submission.Proof.W18.Interval18
import Submission.Proof.W18.Antichain18

/-! # Quantitative charge on an arbitrary antichain of passed Rosser paths

The charge is the signed discrepancy of the true sifted count from its subtree
polynomial. It is nonnegative and superadditive down the *passed* list tree.
-/
namespace Budget18
open Finset Pass31

/-- Expected signed sum of the natural passed subtree per unit length. -/
noncomputable def main (s : State) : ℝ := ∑ qs ∈ s.paths, (-1 : ℝ)^qs.length / qs.prod

/-- Signed subtree score on the actual external row of multiples of `d`. -/
noncomputable def poly (A : ℤ) (X d : ℕ) (s : State) : ℝ :=
  ∑ qs ∈ s.paths, (-1 : ℝ)^qs.length * test A X (d*qs.prod)

def sg (s : State) : ℝ := if s.σ then -1 else 1

/-- A minus node cannot fail its redundant square test. The root can use ceil sqrt(E). -/
def Safe (s : State) : Prop := s.σ = false → ∀ p < s.w, Nat.Prime p → (p:ℝ)^2 ≤ s.E

lemma safe_child {s : State} {p : ℕ} (hp : p ∈ s.kids) : Safe (s.child p) := by
  rcases mem_kids.mp hp with ⟨_,hpr,ht⟩
  intro hs q hq _
  have hσ : s.σ = true := by simpa using hs
  simp [hσ,beta] at ht
  rw [child_E,le_div_iff₀ (by exact_mod_cast hpr.pos)]
  have hle : (q:ℝ) ≤ p := by exact_mod_cast (show q < p from hq).le
  calc (q:ℝ)^2 * p ≤ (p:ℝ)^2*p := by gcongr
       _ = (p:ℝ)^3 := by ring
       _ ≤ _ := ht

lemma safe_end {s : State} (hs : Safe s) (ps : List ℕ) (hpass : Passes s ps) : Safe (endState s ps) := by
  induction ps generalizing s with
  | nil => exact hs
  | cons p ps ih => exact ih (safe_child (passes_cons.mp hpass).1) (passes_cons.mp hpass).2

lemma safe_sqrt (E : ℝ) (hE : 0 ≤ E) : Safe ⟨E,⌈Real.sqrt E⌉₊, false⟩ := by
  intro _ p hp _
  have hp' : (p:ℝ) < Real.sqrt E := Nat.lt_ceil.mp hp
  exact (pow_le_pow_left₀ (by positivity) hp'.le 2).trans_eq (Real.sq_sqrt hE)

lemma sg_child (s : State) (p : ℕ) : sg (s.child p) = -sg s := by
  cases hs : s.σ <;> simp [sg,hs]

lemma poly_eq (A : ℤ) (X d : ℕ) (s : State) :
    poly A X d s = test A X d - ∑ p ∈ s.kids, poly A X (d*p) (s.child p) := by
  rw [poly,sum_paths]
  simp only [List.length_nil,pow_zero,List.prod_nil,mul_one,one_mul,List.length_cons,List.prod_cons,
    pow_succ,mul_neg_one,neg_mul,sum_neg_distrib,sub_eq_add_neg]
  congr 1
  simp only [poly,Nat.mul_assoc]

lemma main_eq (s : State) : main s = 1 - ∑ p ∈ s.kids, main (s.child p)/(p:ℝ) := by
  rw [main,sum_paths]
  simp only [List.length_nil,pow_zero,List.prod_nil,Nat.cast_one,div_one,List.length_cons,List.prod_cons,
    pow_succ,mul_neg_one,Nat.cast_mul,neg_div,sum_neg_distrib,sub_eq_add_neg]
  congr 1
  simp only [main,sum_div,div_div, mul_comm]

/-- Pointwise signed excess, nonnegative even in the presence of failed positive leaves. -/
noncomputable def charge (A : ℤ) (X d : ℕ) (s : State) : ℝ := sg s * (sift A X d s.w - poly A X d s)

lemma charge_step (A : ℤ) (X d : ℕ) (s : State) (hs : Safe s)
    (hc : ∀ p < s.w, Nat.Prime p → d.Coprime p) :
    ∑ p ∈ s.kids, charge A X (d*p) (s.child p) ≤ charge A X d s := by
  let P := (range s.w).filter Nat.Prime
  have sub : s.kids ⊆ P := fun p hp => mem_filter.mpr ⟨mem_range.mpr (mem_kids.mp hp).1,(mem_kids.mp hp).2.1⟩
  have split : test A X d = sift A X d s.w + ∑ p ∈ P, sift A X (d*p) p := test_split A X d s.w hc
  have hsi : ∑ p ∈ s.kids, sift A X (d*p) p ≤ ∑ p ∈ P, sift A X (d*p) p :=
    sum_le_sum_of_subset_of_nonneg sub fun p _ _ => sift_nonneg ..
  simp only [charge,sg_child,child_w,neg_mul,poly_eq A X d s]
  cases hσ : s.σ with
  | false =>
    have heq : s.kids = P := sub.antisymm (fun p hp =>
      have h₁ := mem_range.mp (mem_filter.mp hp).1
      have h₂ := (mem_filter.mp hp).2
      mem_kids.mpr ⟨h₁,h₂,by simpa [hσ,beta] using hs hσ p h₁ h₂⟩)
    rw [← heq] at split
    simp only [sg,hσ,Bool.false_eq_true,ite_false,one_mul,sum_neg_distrib,sum_sub_distrib]
    linarith only [split]
  | true =>
    simp only [sg,hσ,ite_true,neg_one_mul,neg_neg,sum_sub_distrib]
    linarith only [split,hsi]

lemma charge_nonneg (A : ℤ) (X d : ℕ) (s : State) (hs : Safe s)
    (hc : ∀ p < s.w, Nat.Prime p → d.Coprime p) : 0 ≤ charge A X d s := by
  apply le_trans (sum_nonneg _) (charge_step A X d s hs hc)
  intro p hp
  apply charge_nonneg A X (d*p) (s.child p) (safe_child hp)
  intro q hq hqpr
  have hqp : q < p := hq
  have := mem_kids.mp hp
  exact Nat.coprime_mul_iff_left.mpr ⟨hc _ (hqp.trans this.1) hqpr,
    (Nat.coprime_primes this.2.1 hqpr).mpr hqp.ne'⟩
termination_by s.w
decreasing_by exact (mem_kids.mp hp).1

lemma poly_error (A : ℤ) (X : ℕ) {d : ℕ} (hd : 0 < d) (s : State) :
    |poly A X d s - ((X:ℝ)/d)*main s| ≤ (s.paths.card:ℝ) := by
  rw [poly,main,mul_sum,←sum_sub_distrib]
  calc
    _ ≤ ∑ qs ∈ s.paths, |(-1:ℝ)^qs.length * test A X (d*qs.prod) -
      ((X:ℝ)/d) * ((-1:ℝ)^qs.length/qs.prod)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _ ∈ s.paths, (1:ℝ) := by
      apply sum_le_sum; intro qs hqs
      have herr := abs_test_sub_le_one A X (Nat.mul_pos hd (mem_paths.mp hqs).prod_pos)
      rw [show (-1:ℝ)^qs.length * test A X (d*qs.prod) - ((X:ℝ)/d) * ((-1:ℝ)^qs.length/qs.prod) =
        (-1:ℝ)^qs.length*(test A X (d*qs.prod) - (X:ℝ)/(↑(d*qs.prod):ℝ)) by push_cast; ring,abs_mul]
      simpa using herr
    _ = _ := by simp


lemma sg_mul_le_abs (s : State) (y : ℝ) : sg s * y ≤ |y| := by
  cases hs : s.σ <;> simp [sg,hs,neg_le_abs,le_abs_self]

/-- Actual signed natural subtree excesses spend no more than the root's excess. -/
theorem actual_budget (A : ℤ) (X : ℕ) (s : State) (hs : Safe s) (T : Finset (List ℕ))
    (hT : T ⊆ s.paths) (hanti : IsAntichain List.IsPrefix (T : Set (List ℕ))) :
    ∑ ps ∈ T, charge A X ps.prod (endState s ps) ≤ charge A X 1 s := by
  apply sum_antichain_le_root s (fun ps => charge A X ps.prod (endState s ps)) _ _ T hT hanti
  · intro ps hp; have hh := mem_paths.mp hp
    exact charge_nonneg A X _ _ (safe_end hs ps hh) (path_prod_coprime hh)
  · intro ps hp; have hh := mem_paths.mp hp
    simpa only [endState_append,endState_cons,endState_nil,List.prod_append,List.prod_singleton]
      using charge_step A X ps.prod (endState s ps) (safe_end hs ps hh) (path_prod_coprime hh)

lemma weighted_sift_minus_main_le_charge (A : ℤ) (X : ℕ) {d : ℕ} (hd : 0 < d) (s : State) :
    sg s * (sift A X d s.w - ((X:ℝ)/d)*main s) ≤ charge A X d s + s.paths.card := by
  have h := (sg_mul_le_abs s _).trans (poly_error A X hd s)
  dsimp only [charge]; linarith only [h]

lemma charge_le_weighted_sift_minus_main (A : ℤ) (X : ℕ) {d : ℕ} (hd : 0 < d) (s : State) :
    charge A X d s ≤ sg s * (sift A X d s.w - ((X:ℝ)/d)*main s) + s.paths.card := by
  have h := sg_mul_le_abs s (((X:ℝ)/d)*main s-poly A X d s)
  rw [abs_sub_comm] at h
  dsimp only [charge]; linarith only [h.trans (poly_error A X hd s)]

/-- Quantitative f-139 §6 budget: no error is charged once per *leaf pair*.
All selected subtrees together spend at most the root support size. -/
theorem natural_budget (A : ℤ) (X : ℕ) (s : State) (hs : Safe s) (T : Finset (List ℕ))
    (hT : T ⊆ s.paths) (hanti : IsAntichain List.IsPrefix (T : Set (List ℕ))) :
    (∑ ps ∈ T, sg (endState s ps) *
      (sift A X ps.prod (endState s ps).w - ((X:ℝ)/ps.prod)*main (endState s ps))) ≤
    sg s * (sift A X 1 s.w - X*main s) + 2 * s.paths.card := by
  calc
    _ ≤ ∑ ps ∈ T, (charge A X ps.prod (endState s ps) + (endState s ps).paths.card) :=
      sum_le_sum fun ps hp => weighted_sift_minus_main_le_charge A X (mem_paths.mp (hT hp)).prod_pos _
    _ ≤ charge A X 1 s + s.paths.card := by
      rw [sum_add_distrib]; exact add_le_add (actual_budget A X s hs T hT hanti)
        (by exact_mod_cast sum_subtree_card_le s T hT hanti)
    _ ≤ _ := by
      have h := charge_le_weighted_sift_minus_main A X Nat.one_pos s
      simp only [Nat.cast_one,div_one] at h
      linarith

/-- The same budget applies to the optimistic direction of error only, even if some
nodes have unusual floors of the other sign. This is the form for selecting many local rows. -/
theorem positive_budget (A : ℤ) (X : ℕ) (s : State) (hs : Safe s) (T : Finset (List ℕ))
    (hT : T ⊆ s.paths) (hanti : IsAntichain List.IsPrefix (T : Set (List ℕ))) :
    (∑ ps ∈ T, max 0 (sg (endState s ps) *
      (sift A X ps.prod (endState s ps).w - ((X:ℝ)/ps.prod)*main (endState s ps)))) ≤
    sg s * (sift A X 1 s.w - X*main s) + 2*s.paths.card := by
  let val := fun ps : List ℕ => sg (endState s ps)*
    (sift A X ps.prod (endState s ps).w - ((X:ℝ)/ps.prod)*main (endState s ps))
  let U := T.filter (fun ps => 0 < val ps)
  have hi : U ⊆ T := filter_subset ..
  calc
    _ = ∑ ps ∈ U, val ps := by
      dsimp only [U]; rw [sum_filter]; apply sum_congr rfl; intro ps _
      change max 0 (val ps) = _; split <;> rename_i h
      · exact max_eq_right h.le
      · exact max_eq_left (not_lt.mp h)
    _ ≤ _ := natural_budget A X s hs U (hi.trans hT) (hanti.subset hi)

/-- Signed main score of the true floor remainder for a single subtree,
exhibiting the modulus `d * ps.prod` tested at the actual common shift. -/
noncomputable def remainderSum (A : ℤ) (X d : ℕ) (s : State) : ℝ :=
  ∑ ps ∈ s.paths, (-1:ℝ)^ps.length * (test A X (d*ps.prod) - (X:ℝ)/↑(d*ps.prod))

lemma remainder_eq (A : ℤ) (X d : ℕ) (s : State) :
    remainderSum A X d s = poly A X d s - ((X:ℝ)/d)*main s := by
  rw [remainderSum,poly,main,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl; intro ps _; push_cast; ring

/-- Replace the natural subtree at every member of a passed antichain by the
signed polynomial at ANY other level. The new signed floor discrepancies remain
on the left with their signs, not bounded by absolute coefficient mass. -/
theorem replacement_budget (A : ℤ) (X : ℕ) (s : State) (hs : Safe s) (T : Finset (List ℕ))
    (hT : T ⊆ s.paths) (hanti : IsAntichain List.IsPrefix (T : Set (List ℕ)))
    (ext : List ℕ → State) (hw : ∀ ps ∈ T, (ext ps).w = (endState s ps).w)
    (hσ : ∀ ps ∈ T, (ext ps).σ = (endState s ps).σ) (hsafe : ∀ ps ∈ T, Safe (ext ps)) :
    (∑ ps ∈ T, sg (endState s ps) * (((X:ℝ)/ps.prod)*(main (ext ps) - main (endState s ps)) +
        remainderSum A X ps.prod (ext ps))) ≤
      sg s * (sift A X 1 s.w - X*main s) + 2*s.paths.card := by
  apply le_trans _ (natural_budget A X s hs T hT hanti)
  apply sum_le_sum; intro ps hp
  let t := endState s ps
  have hsσ : sg (ext ps) = sg t := by simp only [sg,hσ ps hp]; rfl
  have h := charge_nonneg A X ps.prod (ext ps) (hsafe ps hp)
    (fun p hpw hpr => path_prod_coprime (mem_paths.mp (hT hp)) p (hw ps hp ▸ hpw) hpr)
  rw [remainder_eq]; dsimp only [charge] at h
  rw [hsσ,hw ps hp] at h
  change sg t * _ ≤ sg t * _
  linarith only [h]

/-- Specialized to the exact positive target paths in the moving-slab count. -/
theorem positive_target_budget (A : ℤ) (X : ℕ) (s : State) (hs : Safe s) (hminus : s.σ=false)
    (t : ℝ) :
    (∑ ps ∈ s.targetPaths t, max 0 (sift A X ps.prod (endState s ps).w -
        ((X:ℝ)/ps.prod)*main (endState s ps))) ≤
      sift A X 1 s.w - X*main s + 2*s.paths.card := by
  calc
    _ = ∑ ps ∈ s.targetPaths t, max 0 (sg (endState s ps) * (sift A X ps.prod (endState s ps).w -
          ((X:ℝ)/ps.prod)*main (endState s ps))) := by
      apply sum_congr rfl; intro ps hps; simp [sg, (mem_targetPaths.mp hps).2.phase]
    _ ≤ _ := by
      simpa only [sg, hminus, Bool.false_eq_true, ite_false, one_mul] using positive_budget A X s hs
        (s.targetPaths t) (fun ps hps => mem_paths.mpr (mem_targetPaths.mp hps).1) (targetPaths_antichain ..)

/-- A weighted upper bound on the set of local rows failing a target tolerance.
Its intended weight is `(end.E/end.ell^2)`; the tolerance includes `log(log X)`. -/
theorem bad_target_weight (A : ℤ) (X : ℕ) (s : State) (hs : Safe s) (hminus : s.σ=false)
    (t c : ℝ) (W : List ℕ → ℝ) :
    c * (∑ ps ∈ (s.targetPaths t).filter (fun ps =>
        ((X:ℝ)/ps.prod)*main (endState s ps) + c * W ps < sift A X ps.prod (endState s ps).w), W ps) ≤
      sift A X 1 s.w - X*main s + 2*s.paths.card := by
  classical
  let T := (s.targetPaths t).filter (fun ps => ((X:ℝ)/ps.prod)*main (endState s ps) + c*W ps <
        sift A X ps.prod (endState s ps).w)
  let H := fun ps : List ℕ => max 0 (sift A X ps.prod (endState s ps).w -
        ((X:ℝ)/ps.prod)*main (endState s ps))
  change c * (∑ ps ∈ T, W ps) ≤ _
  rw [mul_sum]
  apply le_trans _ (positive_target_budget A X s hs hminus t)
  change _ ≤ ∑ ps ∈ s.targetPaths t, H ps
  exact (sum_le_sum (s := T) (g := H) (fun ps hp =>
    (le_of_lt (lt_sub_iff_add_lt'.mpr (mem_filter.mp hp).2)).trans (le_max_right ..))).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => le_max_left ..))

/-- Increase only the numerical level at the chosen subtree. -/
def relevel (s : State) (D : ℝ) : State := ⟨D,s.w,s.σ⟩

lemma Safe.relevel {s : State} (hs : Safe s) {D : ℝ} (hD : s.E ≤ D) : Safe (relevel s D) :=
  fun hr p hp hpr => (hs hr p hp hpr).trans hD

/-- Local inverse input: a high extended independent main and a low true
micro count force a negative signed remainder on the increased-level tests. -/
theorem extended_remainder (A : ℤ) (X : ℕ) (s : State) (hs : Safe s) (hminus : s.σ=false)
    (t : ℝ) (D : List ℕ → ℝ) (hD : ∀ ps ∈ s.targetPaths t, (endState s ps).E ≤ D ps) :
    let ex := fun ps => relevel (endState s ps) (D ps)
    (∑ ps ∈ s.targetPaths t, remainderSum A X ps.prod (ex ps)) ≤
      (sift A X 1 s.w - X*main s + 2*s.paths.card) -
      ∑ ps ∈ s.targetPaths t, ((X:ℝ)/ps.prod)*(main (ex ps) - main (endState s ps)) := by
  intro ex
  have hpass : ∀ ps ∈ s.targetPaths t, ps ∈ s.paths := fun ps hp => mem_paths.mpr (mem_targetPaths.mp hp).1
  have h := replacement_budget A X s hs (s.targetPaths t) hpass (targetPaths_antichain ..) ex
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun ps hp => (safe_end hs ps (mem_paths.mp (hpass _ hp))).relevel (hD _ hp))
  rw [le_sub_iff_add_le,add_comm,←sum_add_distrib]
  calc
    _ = ∑ ps ∈ s.targetPaths t, sg (endState s ps) * ((((X:ℝ)/ps.prod)*(main (ex ps) - main (endState s ps))) +
        remainderSum A X ps.prod (ex ps)) := by
      apply sum_congr rfl; intro ps hp; simp [sg,(mem_targetPaths.mp hp).2.phase]
    _ ≤ _ := by simpa only [sg,hminus,Bool.false_eq_true,ite_false,one_mul] using h

end Budget18
