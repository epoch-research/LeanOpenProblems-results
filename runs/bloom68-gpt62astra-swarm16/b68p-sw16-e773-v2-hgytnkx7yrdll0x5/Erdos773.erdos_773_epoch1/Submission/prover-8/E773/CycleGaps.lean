import Submission.E773.Base
import Submission.E773.BoxCS

/-! # Exact interval parametrization of the Cartesian four-cycle
The first three differences parametrize a cycle; the fourth is dependent.
The sum over its translated base point is over an entire interval, so a
geometric bound on the common frequency applies without an additional cutoff.
-/
noncomputable section
namespace E773.CycleGaps
open Finset E773.BoxCS
open scoped BigOperators ComplexConjugate

abbrev Triple := ℤ×ℤ×ℤ
abbrev Quad := ℤ×ℤ×ℤ×ℤ

def h1 (h : Triple) := h.1
def h2 (h : Triple) := h.2.1
def h3 (h : Triple) := h.2.2
def h4 (h : Triple) := h2 h + h3 h - h1 h
def shift (h : Triple) := h1 h - h2 h

def gaps (N : ℕ) := intBox (2*N) ×ˢ intBox (2*N) ×ˢ intBox (2*N)

def lo (N : ℕ) (h : Triple) : ℤ := max (max (-(N:ℤ)) (-(N:ℤ)-h1 h)) (max (-(N:ℤ)-shift h) (-(N:ℤ)-h3 h))
def hi (N : ℕ) (h : Triple) : ℤ := min (min (N:ℤ) ((N:ℤ)-h1 h)) (min ((N:ℤ)-shift h) ((N:ℤ)-h3 h))
def interval (N : ℕ) (h : Triple) : Finset ℤ := Icc (lo N h) (hi N h)

lemma mem_interval {N : ℕ} {h : Triple} {z : ℤ} : z∈interval N h ↔ z∈intBox N ∧
    z+shift h∈intBox N ∧ z+h1 h∈intBox N ∧ z+h3 h∈intBox N := by
  simp only [interval,lo,hi,intBox,mem_Icc,max_le_iff,le_min_iff]; omega

lemma card_interval_le (N : ℕ) (h : Triple) : (interval N h).card ≤ 2*N+1 := by
  calc _ ≤ (intBox N).card := card_le_card fun _ hz => (mem_interval.mp hz).1
    _ = _ := by simp [intBox, Int.card_Icc, ←Int.natCast_inj]; omega

private def quad (N : ℕ) := intBox N ×ˢ intBox N ×ˢ intBox N ×ˢ intBox N
private def triples (N : ℕ) := (gaps N).sigma (interval N)

/-- Order in the source: `(a,a',b,b')`. The differences are `b-a,b-a',b'-a`. -/
private def pack (p : Quad) : Sigma (fun _ : Triple => ℤ) :=
  let (a,a',b,b') := p; ⟨(b-a,b-a',b'-a),a⟩
private def unpack (r : Sigma (fun _ : Triple => ℤ)) : Quad :=
  (r.2,r.2+shift r.1,r.2+h1 r.1,r.2+h3 r.1)

private lemma pack_mem {N : ℕ} {p : Quad} (hp : p∈quad N) : pack p∈triples N := by
  obtain ⟨a,a',b,b'⟩ := p
  simp only [quad,mem_product,intBox,mem_Icc] at hp
  simp only [pack,triples,mem_sigma,gaps,mem_product,mem_interval,intBox,mem_Icc,shift,h1,h2,h3]
  push_cast; omega

private lemma unpack_mem {N : ℕ} {r : Sigma (fun _ : Triple => ℤ)} (hr : r∈triples N) : unpack r∈quad N := by
  simpa only [quad,unpack,mem_product] using (mem_interval.mp (mem_sigma.mp hr).2)

private lemma left_unpack (p : Quad) : unpack (pack p)=p := by
  rcases p with ⟨a,a',b,b'⟩; dsimp [unpack,pack,shift,h1,h2,h3]; congr 1; abel_nf
private lemma right_pack (r : Sigma (fun _ : Triple => ℤ)) : pack (unpack r)=r := by
  rcases r with ⟨⟨j,k,l⟩,z⟩; simp [pack,unpack,shift,h1,h2,h3]

/-- No cancellation has been discarded, nor any periodic boundary introduced. -/
theorem sum_eq {R : Type*} [AddCommMonoid R] (N : ℕ) (F : ℤ→ℤ→ℤ→ℤ→R) :
    (∑ a∈intBox N, ∑ a'∈intBox N, ∑ b∈intBox N, ∑ b'∈intBox N, F a a' b b') =
      ∑ h∈gaps N, ∑ z∈interval N h, F z (z+shift h) (z+h1 h) (z+h3 h) := by
  let g (p : Quad) := F p.1 p.2.1 p.2.2.1 p.2.2.2
  have he : (∑ p∈quad N, g p) = ∑ r∈triples N, g (unpack r) := by
    exact sum_bij' (fun p _ => pack p) (fun r _ => unpack r) (fun _ => pack_mem) (fun _ => unpack_mem)
      (fun p _ => left_unpack p) (fun r _ => right_pack r) (by intro p _; rw [left_unpack])
  simpa only [quad,triples, Finset.sum_product, Finset.sum_sigma, g,unpack] using he

/-- Character and conjugate residue-table kernel; unused gaps can have zero table. -/
def K (β : ℤ→ℝ) (R : ℤ→ℤ→ℂ) (b a : ℤ) : ℂ :=
  e (β (b-a) * (a:ℝ)) * conj (R (b-a) a)

/-- The frequency and constant phase left after translation of a cycle. -/
def freq (β : ℤ→ℝ) (h : Triple) : ℝ := β (h1 h) - β (h2 h) - β (h3 h) + β (h4 h)
def phase0 (β : ℤ→ℝ) (h : Triple) : ℝ := (β (h4 h) - β (h2 h)) * (shift h : ℝ)

def term (R : ℤ→ℤ→ℂ) (h : Triple) (z : ℤ) : ℂ :=
  conj (R (h1 h) z) * R (h2 h) (z+shift h) * R (h3 h) z * conj (R (h4 h) (z+shift h))
def complete (N : ℕ) (β : ℤ→ℝ) (R : ℤ→ℤ→ℂ) (h : Triple) : ℂ :=
  ∑ z∈interval N h, e (freq β h * (z:ℝ)) * term R h z

private lemma e_eq (x : ℝ) : e x = Erdos773.Dirichlet.e x := by
  rw [Erdos773.Dirichlet.e_eq_exp_I_mul, E773.e, mul_comm Complex.I]

lemma cube_K (β : ℤ→ℝ) (R : ℤ→ℤ→ℂ) (h : Triple) (z : ℤ) :
    cube (K β R) (z+h1 h) (z+h3 h) z (z+shift h) =
      e (phase0 β h) * (e (freq β h * (z:ℝ)) * term R h z) := by
  have hab (a b c d : ℂ) (u v x y : ℂ) : (a*u * conj (b*v)) * conj (c*x * conj (d*y)) =
      (a*conj b*conj c*d)*(u*conj v*conj x*y) := by
    simp only [map_mul,RingHomCompTriple.comp_apply,RingHom.id_apply]; ring
  simp only [cube,K]
  rw [hab]
  simp only [add_sub_cancel_left, show z + h1 h - (z+shift h) = h2 h by dsimp [shift]; abel,
    show z + h3 h - (z+shift h) = h4 h by dsimp [shift,h4]; abel,
    RingHomCompTriple.comp_apply, RingHom.id_apply, Int.cast_add, term,e_eq]
  rw [Erdos773.Dirichlet.e_box]
  conv_rhs => rw [← mul_assoc, ←Erdos773.Dirichlet.e_add]
  congr 2; unfold freq phase0; ring

private lemma re_expect {α : Type*} (V : Finset α) (f : α→ℂ) :
    (𝔼 x ∈ V, f x).re = 𝔼 x∈V, (f x).re := by
  simp [Finset.expect, NNRat.smul_def, Complex.mul_re]

/-- Unnormalized four-cycle estimate, retaining a signed sum over all four roots. -/
lemma sum_cut_fourth {α γ : Type*} (M : Finset α) (S : Finset γ) (hm : M.Nonempty) (hs : S.Nonempty)
    (u : α→ℂ) (v : γ→ℂ) (F : α→γ→ℂ) (hu : ∀m∈M, ‖u m‖≤1) (hv : ∀n∈S, ‖v n‖≤1) :
    ‖∑ m∈M, ∑ n∈S, u m * (v n * F m n)‖^4 ≤ (M.card:ℝ)^2*(S.card:ℝ)^2 *
      ∑ n∈S, ∑ n'∈S, ∑ m∈M, ∑ m'∈M, (cube F m m' n n').re := by
  have hGram := congrArg Complex.re (expand_gram M S F)
  simp only [Complex.ofReal_re,re_expect] at hGram
  have h := (cut_to_gram M S u v F hu hv).trans_eq hGram
  simp_rw [expect_eq_sum_div_card, ←mul_div_assoc, mul_sum, ←sum_div] at h
  have hM : (0:ℝ)<M.card := by exact_mod_cast hm.card_pos
  have hS : (0:ℝ)<S.card := by exact_mod_cast hs.card_pos
  simp only [norm_div,Complex.norm_natCast] at h
  field_simp at h
  simpa only [mul_assoc, mul_comm ((M.card:ℝ)^2) ((S.card:ℝ)^2)] using h

/-- Exact cut-to-gaps bound with no sign or positivity assumptions on the tails.
The spatial basepoint average is *inside* the absolute value. -/
theorem sum_cut_to_gap_sum (N : ℕ) (u v : ℤ→ℂ) (β : ℤ→ℝ) (R : ℤ→ℤ→ℂ)
    (hu : ∀m∈intBox N, ‖u m‖ ≤ 1) (hv : ∀n∈intBox N, ‖v n‖ ≤ 1) :
    ‖∑ b∈intBox N, ∑ a∈intBox N, u b * (v a * K β R b a)‖^4 ≤
      (2*(N:ℝ)+1)^4 * ∑ h∈gaps N, ‖complete N β R h‖ := by
  have hne : (intBox N).Nonempty := ⟨0,mem_Icc.mpr ⟨by simp,by simp⟩⟩
  have hs := sum_cut_fourth (intBox N) (intBox N) hne hne u v (K β R) hu hv
  have hc : ((intBox N).card:ℝ) = 2*(N:ℝ)+1 := by
    have : (intBox N).card=2*N+1 := by simp [intBox,Int.card_Icc,←Int.natCast_inj]; omega
    exact_mod_cast this
  simp only [hc] at hs
  rw [show (2*(N:ℝ)+1)^2 * (2*(N:ℝ)+1)^2 = (2*(N:ℝ)+1)^4 by ring] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_eq]
  apply sum_le_sum; intro h _
  simp_rw [cube_K, ←Complex.re_sum, ←mul_sum]
  apply (Complex.re_le_norm _).trans
  simp [e_eq,complete]

/-- Gaps selected by a one-representative-per-gap choice. -/
def keep (G : Finset ℤ) (R : ℤ→ℤ→ℂ) (h z : ℤ) := if h∈G then R h z else 0

def filled (N : ℕ) (G : Finset ℤ) := (gaps N).filter fun h => h1 h∈G ∧ h2 h∈G ∧ h3 h∈G ∧ h4 h∈G

theorem sum_keep (N : ℕ) (G : Finset ℤ) (β : ℤ→ℝ) (R : ℤ→ℤ→ℂ) :
    (∑ h∈gaps N, ‖complete N β (keep G R) h‖) = ∑ h∈filled N G, ‖complete N β R h‖ := by
  classical
  rw [filled, sum_filter]
  apply sum_congr rfl; intro h _
  by_cases h₁ : h1 h∈G <;> by_cases h₂ : h2 h∈G <;> by_cases h₃ : h3 h∈G <;>
    by_cases h₄ : h4 h∈G <;> simp [h₁,h₂,h₃,h₄,complete,term,keep]

/-- Transfer the canonical row sum to one Cartesian rank-one pairing. The row
wave is zero-extended; there is *no* residual cutoff on a translated basepoint. -/
theorem sum_by_gap (N : ℕ) (G : Finset ℤ) (u v : ℤ→ℂ) (β : ℤ→ℝ) (R : ℤ→ℤ→ℂ)
    (hs : ∀ b∉intBox N, u b=0) :
    (∑ b∈intBox N, ∑ a∈intBox N, u b * (v a * K β (keep G R) b a)) =
      ∑ h∈G, ∑ a∈intBox N, u (a+h) * (v a * (e (β h*(a:ℝ)) * conj (R h a))) := by
  rw [sum_comm, sum_comm (s:=G)]; apply sum_congr rfl; intro a _
  refine sum_bij_ne_zero (fun b _ _ => b-a) ?_ (by intros; omega) ?_ ?_
  · intro b _ hn; by_contra h; exact hn (by simp [K,keep,h])
  · intro h hh hn
    have hA : a+h∈intBox N := by by_contra hno; exact hn (by simp [hs _ hno])
    refine ⟨a+h,hA,?_,by abel⟩
    simpa [K,keep,hh] using hn
  · intro b _ hn
    by_cases h : b-a∈G
    · simp [K,keep,h]
    · exact (hn (by simp [K,keep,h])).elim

/-- The S4 bound for genuine rank-one canonical pairings, including all constants.
For a spectral tail `R_h`, `A h` is its normalized residue mean square and
`hp` is the exact orthogonal-projection identity. A local estimate on each full
interval `complete` may now be substituted on any sector of `filled N G`. -/
theorem energy_fourth (N : ℕ) (hN : 0<N) (G : Finset ℤ) (u v : ℤ→ℂ) (β : ℤ→ℝ) (R : ℤ→ℤ→ℂ)
    (hs : ∀ b∉intBox N, u b=0) (hu : ∀b∈intBox N, ‖u b‖≤1) (hv : ∀a∈intBox N, ‖v a‖≤1)
    (A : ℤ→ℝ) (ha : ∀h∈G, 0≤A h)
    (hp : ∀h∈G, (∑ a∈intBox N, u (a+h) * (v a * (e (β h*(a:ℝ)) * conj (R h a)))) =
      (N:ℂ)*(A h:ℂ)) :
    (∑ h∈G, A h)^4 ≤ 81*∑ h∈filled N G, ‖complete N β R h‖ := by
  have H := sum_cut_to_gap_sum N u v β (keep G R) hu hv
  rw [sum_by_gap N G u v β R hs,sum_congr rfl hp, ←mul_sum, ←Complex.ofReal_sum, sum_keep] at H
  have hn' : (1:ℝ)≤N := by exact_mod_cast hN
  simp only [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg ha),mul_pow] at H
  have hbox := pow_le_pow_left₀ (show 0 ≤ 2*(N:ℝ)+1 by positivity) (show 2*(N:ℝ)+1 ≤ 3*N by linarith) 4
  have htot := H.trans (mul_le_mul_of_nonneg_right hbox (sum_nonneg (fun _ _ => norm_nonneg _)))
  apply (mul_le_mul_iff_right₀ (show 0 < (N:ℝ)^4 by positivity)).mp
  convert htot using 1; ring

end E773.CycleGaps
#print axioms E773.CycleGaps.sum_eq
#print axioms E773.CycleGaps.cube_K
#print axioms E773.CycleGaps.sum_cut_to_gap_sum
#print axioms E773.CycleGaps.energy_fourth
