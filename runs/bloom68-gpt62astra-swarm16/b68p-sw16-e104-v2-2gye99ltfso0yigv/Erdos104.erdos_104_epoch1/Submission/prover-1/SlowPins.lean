import Submission.VisitCounting

/-!
# Slow pins and a square discriminant

A simple hit in one split coordinate is a joint hit unless the other coordinate has a
pole. Three fixed points with sufficiently many joint hits force a single bilinear
form (a line or circle at a real evaluation). The input place book uses multiplicative
normalized valuations; its four axioms are ordinary finite support, the product formula,
and tameness at 4. No restriction on the heights of the fixed pins is needed.
-/

universe u v

namespace Erdos104.SlowPins

open scoped WithZero BigOperators
open Finset WithZero

variable {K : Type u} [Field K]

/-- Local pole multiplicity, zero on the zero function. -/
noncomputable def pol (v : Valuation K ℤᵐ⁰) (x : K) : ℕ := (log (v x)).toNat

/-- Local zero multiplicity, likewise set to zero for the identically zero function. -/
noncomputable def zm (v : Valuation K ℤᵐ⁰) (x : K) : ℕ := (-log (v x)).toNat

@[simp] lemma pol_zero (v : Valuation K ℤᵐ⁰) : pol v 0 = 0 := by simp [pol]
@[simp] lemma zm_zero (v : Valuation K ℤᵐ⁰) : zm v 0 = 0 := by simp [zm]

lemma pol_le_iff (v : Valuation K ℤᵐ⁰) (x : K) (n : ℕ) :
    pol v x ≤ n ↔ v x ≤ exp (n : ℤ) := by
  by_cases hx : x = 0
  · simp [hx, zero_le]
  · exact Int.toNat_le.trans (log_le_iff_le_exp ((map_ne_zero v).mpr hx))

lemma pol_eq_zero_iff (v : Valuation K ℤᵐ⁰) (x : K) : pol v x = 0 ↔ v x ≤ 1 := by
  simpa using pol_le_iff v x 0

lemma zm_pos_lt (v : Valuation K ℤᵐ⁰) {x : K} (h : 0 < zm v x) : v x < 1 := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  have hh : log (v x) < (0 : ℤ) := by unfold zm at h; omega
  simpa using (log_lt_iff_lt_exp ((map_ne_zero v).mpr hx)).mp hh

lemma one_le_zm (v : Valuation K ℤᵐ⁰) {x : K} (hx : x ≠ 0) (h : v x < 1) : 1 ≤ zm v x := by
  have hh : log (v x) < (0 : ℤ) := (log_lt_iff_lt_exp ((map_ne_zero v).mpr hx)).mpr (by simpa using h)
  unfold zm; omega

lemma pol_sub (v : Valuation K ℤᵐ⁰) (x y : K) : pol v (x-y) ≤ max (pol v x) (pol v y) := by
  apply (pol_le_iff ..).mpr
  apply v.map_sub_le
  · exact (pol_le_iff ..).mp (le_max_left _ _)
  · exact (pol_le_iff ..).mp (le_max_right _ _)

lemma pol_add (v : Valuation K ℤᵐ⁰) (x y : K) : pol v (x+y) ≤ max (pol v x) (pol v y) := by
  apply (pol_le_iff ..).mpr
  apply v.map_add_le
  · exact (pol_le_iff ..).mp (le_max_left _ _)
  · exact (pol_le_iff ..).mp (le_max_right _ _)

lemma pol_mul (v : Valuation K ℤᵐ⁰) (x y : K) : pol v (x*y) ≤ pol v x + pol v y := by
  apply (pol_le_iff ..).mpr
  rw [map_mul, Nat.cast_add, exp_add]
  exact mul_le_mul' ((pol_le_iff ..).mp le_rfl) ((pol_le_iff ..).mp le_rfl)

/-- The elementary ramification implication. -/
theorem square_forces_joint (v : Valuation K ℤᵐ⁰) (h4 : v (4 : K) = 1)
    {x y : K} (hsimple : zm v x = 1) (hy : v y ≤ 1)
    (hsq : IsSquare ((x*y)*(x*y-4))) : v y < 1 := by
  by_contra! h
  have hyv : v y = 1 := le_antisymm hy h
  have hx : v x < 1 := zm_pos_lt v (by omega)
  have hD : v (x*y) < v (4:K) := by simpa [map_mul, hyv, h4] using hx
  have hD' : v (x*y-4) = 1 := by rw [v.map_sub_eq_of_lt_right hD, h4]
  obtain ⟨t, ht⟩ := hsq
  have hh := congrArg (fun a => log (v a)) ht
  have hn : log (v x) = -1 := by unfold zm at hsimple; omega
  change log (v (x*y*(x*y-4))) = log (v (t*t)) at hh
  rw [v.map_mul,hD',mul_one,v.map_mul,hyv,mul_one,hn,← sq, map_pow, log_pow] at hh
  simp only [two_nsmul] at hh; omega

/-- A `(1,1)` equation in split coordinates. -/
structure Form (K : Type u) where
  xy : K
  x : K
  y : K
  c : K

def Form.eval (f : Form K) (s r : K) := f.xy*s*r + f.x*s + f.y*r + f.c

/-- The cline determined by the three split points. Its evaluation is the numerator of
the difference between the two cross-ratios. -/
def cline (a b c : K × K) : Form K :=
  let l := (b.1 - c.1)*(b.2 - a.2)
  let t := (b.1 - a.1)*(b.2 - c.2)
  ⟨l-t, t*a.2 - l*c.2, t*c.1 - l*a.1, l*a.1*c.2 - t*c.1*a.2⟩

lemma cline_eval (a b c : K × K) (s r : K) : (cline a b c).eval s r =
    (b.1-c.1)*(b.2-a.2)*(s-a.1)*(r-c.2) - (b.1-a.1)*(b.2-c.2)*(s-c.1)*(r-a.2) := by
  dsimp [Form.eval, cline]; ring

@[simp] lemma cline_left (a b c : K × K) : (cline a b c).eval a.1 a.2 = 0 := by simp [cline_eval]
@[simp] lemma cline_middle (a b c : K × K) : (cline a b c).eval b.1 b.2 = 0 := by rw [cline_eval]; ring
@[simp] lemma cline_right (a b c : K × K) : (cline a b c).eval c.1 c.2 = 0 := by simp [cline_eval]

lemma cline_nonzero (a b c : K × K) (h₁ : a.1 ≠ b.1) (h₂ : a.1 ≠ c.1)
    (h₃ : c.2 ≠ a.2) (h₄ : b.2 ≠ c.2) : (cline a b c).eval a.1 c.2 ≠ 0 := by
  rw [cline_eval]; simp [sub_ne_zero,h₁.symm,h₂,h₃,h₄]

lemma Form.pol_eval (v : Valuation K ℤᵐ⁰) (f : Form K) (s r : K) :
    pol v (f.eval s r) ≤ pol v s + pol v r + (pol v f.xy + pol v f.x + pol v f.y + pol v f.c) := by
  unfold Form.eval
  have h₁ := pol_mul v f.xy s
  have h₂ := pol_mul v (f.xy*s) r
  have h₃ := pol_mul v f.x s
  have h₄ := pol_mul v f.y r
  have h₅ := pol_add v (f.xy*s*r) (f.x*s)
  have h₆ := pol_add v (f.xy*s*r+f.x*s) (f.y*r)
  have h₇ := pol_add v (f.xy*s*r+f.x*s+f.y*r) f.c
  omega

lemma Form.visit (v : Valuation K ℤᵐ⁰) (f : Form K) {a b s r : K}
    (hxy : v f.xy ≤ 1) (hx : v f.x ≤ 1) (hy : v f.y ≤ 1)
    (ha : v a ≤ 1) (hr : v r ≤ 1) (hpin : f.eval a b = 0)
    (hs : v (s-a) < 1) (ht : v (r-b) < 1) : v (f.eval s r) < 1 := by
  have h : f.eval s r = (s-a)*(f.xy*r+f.x)+(r-b)*(f.xy*a+f.y) := by
    unfold Form.eval at hpin ⊢; linear_combination hpin
  rw [h]; apply v.map_add_lt
  · rw [map_mul]; apply mul_lt_one_of_nonneg_of_lt_one_left (show 0 ≤ v (s-a) from zero_le) hs
    exact v.map_add_le (by simpa [map_mul] using mul_le_one' hxy hr) hx
  · rw [map_mul]; apply mul_lt_one_of_nonneg_of_lt_one_left (show 0 ≤ v (r-b) from zero_le) ht
    exact v.map_add_le (by simpa [map_mul] using mul_le_one' hxy ha) hy


/-- The place data used here. The finite support may be an overestimate. -/
structure Book (K : Type u) (V : Type v) [Field K] where
  val : V → Valuation K ℤᵐ⁰
  suppt : K → Finset V
  away : ∀ {x : K}, x ≠ 0 → ∀ p ∉ suppt x, val p x = 1
  four : ∀ p, val p (4 : K) = 1
  formula : ∀ {x : K}, x ≠ 0 →
    ∑ p ∈ suppt x, zm (val p) x = ∑ p ∈ suppt x, pol (val p) x

namespace Book

variable {V : Type v} (b : Book K V)

noncomputable def height (x : K) : ℕ := ∑ p ∈ b.suppt x, pol (b.val p) x

private lemma away_le {x : K} {p : V} (hp : p ∉ b.suppt x) : b.val p x ≤ 1 := by
  by_cases h : x = 0
  · simp [h, zero_le]
  · exact le_of_eq (b.away h p hp)

lemma sum_pol_le (x : K) (T : Finset V) : ∑ p ∈ T, pol (b.val p) x ≤ b.height x := by
  classical
  have h : _ ≤ ∑ p ∈ T ∪ b.suppt x, pol (b.val p) x :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (by intros; omega)
  change _ ≤ ∑ p ∈ b.suppt x, pol (b.val p) x
  exact h.trans_eq (sum_subset subset_union_right fun p _ hn =>
    (pol_eq_zero_iff ..).mpr (b.away_le hn)).symm

lemma sum_zm_eq (x : K) {T : Finset V} (hT : b.suppt x ⊆ T) : ∑ p ∈ T, zm (b.val p) x = b.height x := by
  classical
  by_cases hx : x = 0
  · simp [hx,height]
  · rw [← sum_subset hT (fun p _ hp => show zm (b.val p) x = 0 by simp [zm,b.away hx p hp])]
    exact b.formula hx

lemma sum_zm_le (x : K) (T : Finset V) : ∑ p ∈ T, zm (b.val p) x ≤ b.height x := by
  classical
  rw [← b.sum_zm_eq x (T := T ∪ b.suppt x) subset_union_right]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left (by intros; omega)

lemma height_add (x y : K) : b.height (x+y) ≤ b.height x + b.height y := calc
  _ ≤ ∑ p ∈ b.suppt (x+y), (pol (b.val p) x + pol (b.val p) y) := by
    apply sum_le_sum; intro p _; have := pol_add (b.val p) x y; omega
  _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add (b.sum_pol_le ..) (b.sum_pol_le ..)

lemma height_sub_lower (s a : K) : b.height s - b.height a ≤ b.height (s-a) := by
  have h := b.height_add (s-a) a
  rw [sub_add_cancel] at h; omega

noncomputable def formBudget (f : Form K) : ℕ := b.height f.xy + b.height f.x + b.height f.y + b.height f.c

lemma form_height (f : Form K) (s r : K) : b.height (f.eval s r) ≤ b.height s + b.height r + b.formBudget f := by
  let T := b.suppt (f.eval s r)
  change (∑ p ∈ T, _) ≤ _
  calc
    _ ≤ ∑ p ∈ T, (pol (b.val p) s + pol (b.val p) r +
          (pol (b.val p) f.xy + pol (b.val p) f.x + pol (b.val p) f.y + pol (b.val p) f.c)) :=
      sum_le_sum fun p _ => f.pol_eval (b.val p) s r
    _ ≤ _ := by
      simp only [sum_add_distrib,formBudget]
      gcongr <;> apply b.sum_pol_le

/-- Height pays every *distinct* zero, not just a subset of simple zeros. -/
lemma card_le_height {z : K} (hz : z ≠ 0) (T : Finset V) (h : ∀ p ∈ T, b.val p z < 1) :
    T.card ≤ b.height z := by
  rw [T.card_eq_sum_ones]
  exact (sum_le_sum (fun p hp => one_le_zm (b.val p) hz (h p hp))).trans (b.sum_zm_le z T)

/-- Contacts at different target abscissas are disjoint off their coincidence divisor. -/
lemma eq_of_contacts {m : ℕ} {a : Fin m → K} {p : V} (s : K) (hs : ∀ i j, i ≠ j → b.val p (a i - a j) = 1)
    {i j : Fin m} (hi : 0 < zm (b.val p) (s-a i)) (hj : 0 < zm (b.val p) (s-a j)) : i=j := by
  by_contra hne
  have hi' := zm_pos_lt (b.val p) hi
  have hj' := zm_pos_lt (b.val p) hj
  have h := (b.val p).map_sub_lt hj' hi'
  rw [show s - a j - (s - a i) = a i - a j by ring, hs i j hne] at h
  exact lt_irrefl _ h

open VisitCounting

/-- The large-height numerical step: at a candidate `s,r`, use one finite list of
places covering the zeros of its differences from the pin abscissas. -/
theorem large_forces_cline {m : ℕ} (pins : Fin m → K × K) (s r : K)
    (bad sites RP : Finset V) [DecidableEq V] (A e C E : ℕ)
    (hpin : ∀ i, b.height (pins i).1 ≤ A)
    (hcov : ∀ i, b.suppt (s-(pins i).1) ⊆ sites)
    (hpinReg : ∀ p ∉ bad, ∀ i, b.val p (pins i).1 ≤ 1 ∧ b.val p (pins i).2 ≤ 1)
    (hsep : ∀ p ∉ bad, ∀ i j, i ≠ j → b.val p ((pins i).1-(pins j).1) = 1)
    (hrp : ∀ p ∉ RP, b.val p r ≤ 1) (hrpcard : RP.card ≤ b.height s)
    (hcoeff : ∀ i j k p, p ∉ bad →
      let f := cline (pins i) (pins j) (pins k)
      b.val p f.xy ≤ 1 ∧ b.val p f.x ≤ 1 ∧ b.val p f.y ≤ 1)
    (hbudget : ∀ i j k, b.formBudget (cline (pins i) (pins j) (pins k)) ≤ E)
    (hm : 64 ≤ m) (he : 16*e ≤ m) (hH : 0 < b.height s)
    (hAB : 16 * (A + bad.card) ≤ b.height s) (hC : C ≤ b.height s) (hE : 4 * E ≤ b.height s)
    (hr : b.height r ≤ b.height s)
    (hsmt : excess sites (fun i p => zm (b.val p) (s-(pins i).1)) ≤ e * b.height s + C)
    (hsq : ∀ i, let D := (s-(pins i).1)*(r-(pins i).2); IsSquare (D*(D-4))) :
    ∃ i j k : Fin m, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (cline (pins i) (pins j) (pins k)).eval s r = 0 := by
  let z := fun (i : Fin m) (p : V) => zm (b.val p) (s - (pins i).1)
  have hlow : ∀ i, b.height s - A ≤ total sites z i := by
    intro i
    change _ ≤ ∑ p ∈ sites, zm (b.val p) (s-(pins i).1)
    rw [b.sum_zm_eq _ (hcov i)]; have := hpin i; have := b.height_sub_lower s (pins i).1; omega
  have hpole : PoleUnique sites bad RP z := fun p _ hp _ _ _ => b.eq_of_contacts s (hsep p hp)
  have hunique : SimpleUnique sites bad RP z := by
    intro p _ hp _ i j hi hj
    exact b.eq_of_contacts s (hsep p hp) (by change 0 < z i p; omega) (by change 0 < z j p; omega)
  obtain ⟨i,j,k,hij,hik,hjk,_,_,_,hlarg⟩ :=
    exists_three_good hlow hpole (le_refl _) hrpcard hsmt hm he hH hAB hC hE
  refine ⟨i,j,k,hij,hik,hjk,?_⟩
  let f := cline (pins i) (pins j) (pins k)
  by_contra hn
  let pins₃ : Finset (Fin m) := {i,j,k}
  have hzero : ∀ l ∈ pins₃, f.eval (pins l).1 (pins l).2 = 0 := by
    intro l hl; simp only [pins₃,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl <;> simp [f]
  have hfrm : (pins₃.biUnion (good sites bad RP z)).card ≤ b.height (f.eval s r) := by
    apply b.card_le_height hn
    intro p hp; obtain ⟨l,hl,hp⟩ := mem_biUnion.mp hp
    obtain ⟨_,h1,h2,h3⟩ := mem_good.mp hp
    obtain ⟨hxy,hx,hy⟩ := hcoeff i j k p h1
    obtain ⟨hα,hβ⟩ := hpinReg p h1 l
    have hρ := hrp p h2
    have hβ' : b.val p (r - (pins l).2) < 1 := square_forces_joint (b.val p) (b.four p)
      h3 ((b.val p).map_sub_le hρ hβ) (hsq l)
    apply f.visit (b.val p) hxy hx hy hα hρ (hzero l hl) _ hβ'
    exact zm_pos_lt _ (by change 0 < z l p; omega)
  rw [card_biUnion_good hunique pins₃] at hfrm
  simp [pins₃,hij,hik,hjk] at hfrm
  have hb := hbudget i j k; change b.formBudget f ≤ E at hb
  have hf := b.form_height f s r
  dsimp only at hlarg
  omega


noncomputable def poleSet (x : K) : Finset V :=
    (b.suppt x).filter fun p => 1 ≤ pol (b.val p) x

lemma poleSet_card (x : K) : (b.poleSet x).card ≤ b.height x := by
  rw [card_eq_sum_ones]
  exact (sum_le_sum (fun p (h : p ∈ b.poleSet x) => (mem_filter.mp h).2)).trans (b.sum_pol_le ..)

lemma regular_off_poleSet (x : K) {p : V} (hn : p ∉ b.poleSet x) : b.val p x ≤ 1 := by
  by_cases h : p ∈ b.suppt x
  · simp only [poleSet,mem_filter,h,true_and,not_le] at hn
    exact (pol_eq_zero_iff ..).mp (by omega)
  · exact b.away_le h

private lemma finite_cover {S I : Type*} [Fintype I] (f : I → Finset S) :
    ∃ U : Finset S, ∀ i, f i ⊆ U := by
  classical
  exact ⟨univ.biUnion f,fun i _ h => mem_biUnion.mpr ⟨i,mem_univ i,h⟩⟩

private lemma finite_bound {I : Type*} [Fintype I] (f : I → ℕ) : ∃ u, ∀ i, f i ≤ u := by
  exact ⟨∑ i, f i,fun i => single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)⟩

noncomputable def visits {m : ℕ} (pins : Fin m → K × K) (s : K) : Finset V := by
  classical exact univ.biUnion (fun i => b.suppt (s - (pins i).1))

/-- Truncated multiplicity excess for moving abscissa `s` and the fixed pin abscissas. -/
noncomputable def contactExcess {m : ℕ} (pins : Fin m → K × K) (s : K) : ℕ :=
  excess (b.visits pins s) (fun i p => zm (b.val p) (s - (pins i).1))

/-- The slow-pin conclusion. The integer constant `B` can depend on *all* of the
pins (and on the additive SMT cost), but NOT on the candidate `(s,r)`.
A weak estimate with error slope `e ≤ m/16` suffices. A complex split motion uses
height equality in `hr`, but an inequality suffices here. -/
theorem slow_pin_height_or_cline {m e C : ℕ} (pins : Fin m → K × K)
    (hinj : Function.Injective (Prod.fst ∘ pins)) (hm : 64 ≤ m) (he : 16 * e ≤ m) :
    ∃ B : ℕ, ∀ s r : K, b.height r ≤ b.height s → b.contactExcess pins s ≤ e * b.height s + C →
      (∀ i, let D := (s-(pins i).1)*(r-(pins i).2); IsSquare (D*(D-4))) →
      b.height s ≤ B ∨ ∃ i j k : Fin m, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (cline (pins i) (pins j) (pins k)).eval s r = 0 := by
  classical
  obtain ⟨A,hA⟩ := finite_bound fun i => b.height (pins i).1
  let ff (t : Fin m × Fin m × Fin m) := cline (pins t.1) (pins t.2.1) (pins t.2.2)
  obtain ⟨E,hE⟩ := finite_bound fun t => b.formBudget (ff t)
  obtain ⟨Q,hQ⟩ := finite_cover fun i => b.suppt (pins i).1 ∪ b.suppt (pins i).2
  obtain ⟨R,hR⟩ := finite_cover fun ij : Fin m × Fin m => b.suppt ((pins ij.1).1 - (pins ij.2).1)
  obtain ⟨T,hT⟩ := finite_cover fun t => (b.suppt (ff t).xy ∪ b.suppt (ff t).x) ∪ b.suppt (ff t).y
  let U := Q ∪ R ∪ T
  have hReg : ∀ p ∉ U, ∀ i, b.val p (pins i).1 ≤ 1 ∧ b.val p (pins i).2 ≤ 1 := by
    intro p hp i
    have h : p ∉ Q := fun h => hp (mem_union_left _ (mem_union_left _ h))
    exact ⟨b.away_le (fun h' => h (hQ i (mem_union_left _ h'))),
      b.away_le (fun h' => h (hQ i (mem_union_right _ h')))⟩
  have hSep : ∀ p ∉ U, ∀ i j, i ≠ j → b.val p ((pins i).1 - (pins j).1) = 1 := by
    intro p hp i j hij
    apply b.away (sub_ne_zero.mpr (hinj.ne hij))
    intro h
    exact hp (mem_union_left _ (mem_union_right _ (hR (i,j) h)))
  have hCoeff : ∀ (i j k : Fin m) p, p ∉ U →
      let f := cline (pins i) (pins j) (pins k)
      b.val p f.xy ≤ 1 ∧ b.val p f.x ≤ 1 ∧ b.val p f.y ≤ 1 := by
    intro i j k p hp
    have h : p ∉ T := fun h => hp (mem_union_right _ h)
    exact ⟨b.away_le (fun h' => h (hT (i,j,k) (mem_union_left _ (mem_union_left _ h')))),
      b.away_le (fun h' => h (hT (i,j,k) (mem_union_left _ (mem_union_right _ h')))),
      b.away_le (fun h' => h (hT (i,j,k) (mem_union_right _ h')))⟩
  refine ⟨16 * (A + U.card) + C + 4 * E,?_⟩
  intro s r hr hx hs
  by_cases hsmall : b.height s ≤ 16 * (A + U.card) + C + 4 * E
  · exact Or.inl hsmall
  · apply Or.inr
    exact b.large_forces_cline pins s r U (b.visits pins s) (b.poleSet r) A e C E hA
      (fun i _ hi => mem_biUnion.mpr ⟨i,mem_univ i,hi⟩) hReg hSep (fun p => b.regular_off_poleSet r)
      ((b.poleSet_card r).trans hr) hCoeff (fun i j k => hE (i,j,k)) hm he (by omega)
      (by omega) (by omega) (by omega) hr hx hs

end Book

/-- Two honest unit bars give the square discriminant, without any extra root field. -/
lemma square_of_unit_bars (a b s r z w : K) (ha : (a-z)*(b-w)=1) (hs : (s-z)*(r-w)=1) :
    let D := (s-a)*(r-b); IsSquare (D*(D-4)) := by
  have ha' : a-z ≠ 0 := left_ne_zero_of_mul_eq_one ha
  have hs' : s-z ≠ 0 := left_ne_zero_of_mul_eq_one hs
  have hb : b-w = (a-z)⁻¹ := eq_inv_of_mul_eq_one_right ha
  have hr : r-w = (s-z)⁻¹ := eq_inv_of_mul_eq_one_right hs
  have h₁ : r-b = (s-z)⁻¹-(a-z)⁻¹ := by rw [← hb,← hr]; ring
  have h₂ : s-a = (s-z)-(a-z) := by ring
  dsimp only
  rw [h₁,h₂]; refine ⟨(s-z)/(a-z)-(a-z)/(s-z),?_⟩
  field_simp; ring

end Erdos104.SlowPins
