import Submission.Charge
/-! Ordered translation kernels and their two realizations. -/
noncomputable section
namespace E821.Band
open Finset
open scoped ComplexConjugate BigOperators Classical
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

def block (l m : ℕ) (F : Finset ι → Finset ι → ℂ) : ℂ :=
   𝔼 T ∈ slots ι l, 𝔼 U ∈ avoid T m, ∑ I ∈ U.powerset, (-1:ℂ)^I.card * F T I

def amp (B h : ℕ) (θ t : ℝ) (s : b.Labels ι) (T I : Finset ι) (w : ℕ) : ℂ :=
  b.coeff B I s w * e (θ * b.move h T I s w) * b.wave t T s

def applyEdges (l m B h : ℕ) (θ t : ℝ)
    (J : Finset ι → b.Labels ι → b.Labels ι → ℝ)
    (F : b.Labels ι → b.Labels ι → Finset ι → ℕ → ℂ) :=
  (b.labels ι).c fun s => (b.labels ι).c fun z => block (ι:=ι) l m fun T I =>
    (J (T∪I) s z : ℂ) * ∑ w ∈ b.shifts B I s, b.amp B h θ t s T I w * F s z (T∪I) (b.move h T I s w)

def paired (l : ℕ) (f g : b.Labels ι → b.Res → ℂ) (s z : b.Labels ι) (A : Finset ι) (d : ℕ) :=
  b.pair (b.primes s A) (b.primes z A) d (b.cut l s (f s)) (b.cut l z (g z))

def loose (l : ℕ) (f g : b.Labels ι → b.Res → ℂ) (s z : b.Labels ι) (_A : Finset ι) (d : ℕ) :=
  b.free d (b.cut l s (f s)) (b.cut l z (g z))

def simple (f g : b.Labels ι → ℂ) (s z : b.Labels ι) (_A : Finset ι) (_d : ℕ) := conj (f s) * g z

/-- Kernel coefficient at a prescribed shift, without the endpoint factors. -/
def arc (l m B h : ℕ) (t : ℝ) (s z : b.Labels ι) (d : ℕ) :=
  block (ι:=ι) l m fun T I =>
    if b.cool l (T∪I) s z ∧ b.same (T∪I) s z then
      (b.L:ℂ)⁻¹ ^ (T∪I).card * ∑ w ∈ b.shifts B I s,
        if b.move h T I s w = d then b.coeff B I s w * b.wave t T s else 0
    else 0

def crtTest (l m B h D : ℕ) (θ t : ℝ) (f g : b.Labels ι → b.Res → ℂ) :=
   ∑ s, ∑ z, ∑ d ∈ range D,
     b.arc l m B h t s z d * e (θ * d) * b.rawpair s z d (f s) (g z)

def billBound (l m B d N : ℕ) (J K : ℝ) :=
  ((4:ℝ)^l * ((100*l:ℝ)^l * (K⁻¹ + K*4^l*J/(N.choose l:ℝ))) +
    2^m * (4^d * ((10*J*d:ℝ)^(d+2) / (B:ℝ)^25)))

/-- Allocation of the contribution at one end of an edge. -/
def share (back : Bool) (l B h : ℕ) (v K t : ℝ) (T I : Finset ι) (s z : b.Labels ι)
    (f : b.Labels ι → b.Res → ℂ) : ℝ :=
  b.join l (T∪I) s z * (4:ℝ)^(T∪I).card *
    ∑ w ∈ b.shifts B I (b.send back s z), ‖b.coeff B I (b.send back s z) w‖ *
      b.payment t (fee B K I) v (b.primes z (T∪I)) (b.delta back h T I s z w) (b.cut l s (f s))

def alloc (back : Bool) (l m B h : ℕ) (v K t : ℝ) (f : b.Labels ι → b.Res → ℂ) :=
  (b.labels ι).r fun s => (b.labels ι).r fun z =>
    𝔼 T ∈ slots ι l, 𝔼 U ∈ avoid T m, ∑ I ∈ U.powerset, b.share back l B h v K t T I s z f

end E821.Band
