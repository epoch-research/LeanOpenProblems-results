import Submission.Pin
import Submission.Link
import Submission.Reset

/-! Charges for interactions with occupied residue coordinates. -/
noncomputable section
namespace E821.Band
open Finset
open scoped ComplexConjugate BigOperators Classical
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Penalty for nonempty interaction. Its product with the penalty at the other
endpoint is at least one whenever there is an interaction at all. -/
def tilt (K : ℝ) (E V : Finset b.Pr) := if Disjoint E V then K⁻¹ else K

def tax (K v : ℝ) (E V : Finset b.Pr) (x δ : b.Res) : ℝ :=
  b.tilt K E V * b.pin (V ∩ E) (x+δ) / (v^E.card * (33/32:ℝ)^Law.zeros (0:b.Res) E (x+δ))
lemma tax_nn {K v : ℝ} (hk : 0 ≤ K) (hv : 0 ≤ v) (E V : Finset b.Pr) (x δ : b.Res) :
    0 ≤ b.tax K v E V x δ := by
  have hn := b.pin_nn (V ∩ E) (x+δ)
  unfold tax tilt
  split <;> positivity

def payment (t K v : ℝ) (V : Finset b.Pr) (δ : b.Res) (f : b.Res → ℂ) :=
  ∑ E : Finset b.Pr, b.q.r fun x => b.tax K v E V x δ *
    (b.dent t E x * ‖b.q.part E f x‖^2)

def send (back : Bool) (s z : b.Labels ι) := if back then z else s

def delta (back : Bool) (h : ℕ) (T I : Finset ι) (s z : b.Labels ι) (w : ℕ) : b.Res :=
  if back then -(b.move h T I z w : b.Res) else (b.move h T I s w : b.Res)

def charge (back : Bool) (l B h : ℕ) (v K : ℝ) (T I : Finset ι) (s : b.Labels ι)
    (E : Finset b.Pr) (x : b.Res) : ℝ :=
  (b.labels ι).r fun z => b.join l (T ∪ I) s z *
    ∑ w ∈ b.shifts B I (b.send back s z), ‖b.coeff B I (b.send back s z) w‖ *
      b.tax K v E (b.primes z (T ∪ I)) x (b.delta back h T I s z w)

def fee (B : ℕ) (K : ℝ) (I : Finset ι) := if I = ∅ then K else ((B:ℝ)^70)

def bill (back : Bool) (l m B h : ℕ) (v K : ℝ) (s : b.Labels ι) (E : Finset b.Pr) (x : b.Res) : ℝ :=
  𝔼 T ∈ slots ι l, 𝔼 U ∈ avoid T m,
    ∑ I ∈ U.powerset, (4:ℝ)^(T ∪ I).card * b.charge back l B h v (fee B K I) T I s E x

end E821.Band
