import Submission.Residue

/-! Edges of the marked dilation graph. -/
noncomputable section
namespace E821.Band
open Finset
open scoped ComplexConjugate BigOperators Classical
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

def same (A : Finset ι) (s z : b.Labels ι) : Prop := ∀ i ∉ A, s i = z i
/-- Density of conditional resampling relative to fresh product measure. -/
def link (A : Finset ι) (s z : b.Labels ι) : ℝ :=
  if b.same A s z then b.L ^ Aᶜ.card * b.prod Aᶜ s else 0

def cool (l : ℕ) (A : Finset ι) (s z : b.Labels ι) : Prop :=
  b.generic l s ∧ b.generic l z ∧ b.allowed s z A

def join (l : ℕ) (A : Finset ι) (s z : b.Labels ι) :=
  if b.cool l A s z then b.link A s z else (0:ℝ)

/-- The smoothing is absent for the original shift (I empty). -/
def shifts (B : ℕ) (I : Finset ι) (s : b.Labels ι) :=
  if I = ∅ then {0} else Icc 1 (rad B (b.prod I s))
def coeff (B : ℕ) (I : Finset ι) (s : b.Labels ι) (w : ℕ) : ℂ :=
  if I = ∅ then 1 else filt (B^20) (rad B (b.prod I s)) w
def move (h : ℕ) (T I : Finset ι) (s : b.Labels ι) (w : ℕ) : ℕ :=
  h * b.prod Tᶜ s + w * b.prod (T ∪ I)ᶜ s

def wave (t : ℝ) (T : Finset ι) (s : b.Labels ι) : ℂ :=
  e (t * Real.log (b.prod Tᶜ s))

def color (B h : ℕ) (θ t : ℝ) (T I : Finset ι) (s : b.Labels ι) : ℂ :=
  ∑ w ∈ b.shifts B I s, b.coeff B I s w * e (θ * b.move h T I s w) * b.wave t T s

lemma color_eq (B h : ℕ) (θ t : ℝ) (T I : Finset ι) (s : b.Labels ι) :
    b.color B h θ t T I s = b.charM h θ t T s * b.charL B θ T I s := by
  by_cases hi : I = ∅
  · simp [color, charM, charL, shifts, coeff, move, wave, hi, mul_comm, mul_left_comm, mul_assoc]
  simp only [color, shifts, coeff, move, wave, charM, charL, if_neg hi, filtFT, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, mul_add, e_add]
  simp only [mul_comm, mul_left_comm, mul_assoc]

lemma link_nn (A : Finset ι) (s z : b.Labels ι) : 0 ≤ b.link A s z := by
  have := b.Lpos; unfold link; split <;> positivity
lemma join_nn (l : ℕ) (A : Finset ι) (s z : b.Labels ι) : 0 ≤ b.join l A s z := by
  unfold join; split; exact b.link_nn _ _ _; exact le_rfl
lemma same_symm (A : Finset ι) (s z : b.Labels ι) : b.same A s z ↔ b.same A z s := by
  unfold same; simp_rw [@eq_comm _ (s _) (z _)]
lemma link_symm (A : Finset ι) (s z : b.Labels ι) : b.link A s z = b.link A z s := by
  unfold link; rw [same_symm]; split <;> rename_i hs
  · rw [b.prod_congr (x := z) (y := s) (S := Aᶜ) fun i hi => hs i (mem_compl.mp hi)]
  · rfl
lemma cool_symm (l : ℕ) (A : Finset ι) (s z : b.Labels ι) : b.cool l A s z ↔ b.cool l A z s := by
  unfold cool allowed; tauto
lemma join_symm (l : ℕ) (A : Finset ι) (s z : b.Labels ι) : b.join l A s z = b.join l A z s := by
  rw [join, join, cool_symm, link_symm]

lemma iid_W (s : b.Labels ι) : (b.labels ι).w s = (b.L^(Fintype.card ι) * (b.prod univ s:ℝ))⁻¹ := by
  simp only [labels, Law.iid, Law.pi, law, prod_div_distrib, prod_const, card_univ, prod_inv_distrib]
  rw [prod, Nat.cast_prod, mul_inv, div_eq_mul_inv, mul_comm]

lemma prod_union_comp (A : Finset ι) (s : b.Labels ι) :
    b.prod A s * b.prod Aᶜ s = b.prod univ s := by
  rw [← prod_mul _ (show Disjoint A Aᶜ by rw [disjoint_left]; simp), union_compl]

lemma prod_active (s : b.Labels ι) (hs : Function.Injective s) :
    b.cardP (b.active s) = b.prod univ s := by
  rw [cardP, active, prod_image hs.injOn]; rfl
lemma prod_primes (s : b.Labels ι) (hs : Function.Injective s) (A : Finset ι) :
    b.cardP (b.primes s A) = b.prod A s := by
  rw [cardP, primes, prod_image hs.injOn]; rfl

end E821.Band
