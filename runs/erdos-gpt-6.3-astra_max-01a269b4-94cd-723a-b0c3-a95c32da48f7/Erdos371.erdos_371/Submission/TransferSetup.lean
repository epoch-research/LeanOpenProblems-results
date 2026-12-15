import Submission.Parameters
import Submission.WalkEstimate

/-!
# The dilation graph

The full sum uses all auxiliary divisors. Its trimmed version is split by the
slot `j` of the shift `d` (so `D ≤ d < 2D` with `D = 2^j`), and then into
blocks `(lX,(l+1)X]`, where `l < d`. Within each block we average translates of
a graph on two copies of a window of `4D` integers. The edge with label p
and auxiliary set S goes from i on the left to i+d on the right. Each such
shift has `4D-d` possible starting positions, hence the normalization in
`coefficient`. The reverse orientation is used as well in computing the trace.
-/
noncomputable section
namespace ET.Transfer
open Finset Pad Walk

abbrev Cutoff := ℕ → Finset ℕ → ℝ

def step (p : ℕ) (S : Finset ℕ) := p * period S

def atom (Q : Finset ℕ) (f g : ℕ → ℝ) (p : ℕ) (S : Finset ℕ) (n : ℕ) :=
  den Q n * post Q n S * mark p n * f n * g (n + step p S)

def term (Q : Finset ℕ) (u : Cutoff) (f g : ℕ → ℝ) (p : ℕ) (S : Finset ℕ) (n : ℕ) :=
  atom Q f g p S n * u n S * u (n + step p S) S

def full (P Q : Finset ℕ) (X : ℕ) (f g : ℕ → ℝ) :=
  ∑ p ∈ P, ∑ S ∈ Q.powerset, avg (step p S * X) (atom Q f g p S)

def trimmed (P Q : Finset ℕ) (u : Cutoff) (X : ℕ) (f g : ℕ → ℝ) :=
  ∑ p ∈ P, ∑ S ∈ Q.powerset, avg (step p S * X) (term Q u f g p S)

/-- Invariance under all the fixed dilations used in the sum. -/
structure Invariant (P Q : Finset ℕ) (f : ℕ → ℝ) : Prop where
  prime : ∀ p ∈ P, ∀ n, f (p*n) = f n
  aux : ∀ S ∈ Q.powerset, ∀ n, f (period S * n) = f n

def active (Q : Finset ℕ) (j l p : ℕ) :=
  Q.powerset.filter fun S ↦ slot p S = j ∧ l < step p S

def width (j : ℕ) : ℕ := 4 * 2^j

def grouped (P Q : Finset ℕ) (u : Cutoff) (j l : ℕ) (f g : ℕ → ℝ) (n : ℕ) :=
  ∑ p ∈ P, ∑ S ∈ active Q j l p, ((2:ℝ)^j / step p S) * term Q u f g p S n

def coefficient (j d : ℕ) : ℝ := ((2:ℝ)^j / d) / ((width j - d : ℕ) : ℝ)

def sliding (P Q : Finset ℕ) (u : Cutoff) (j l : ℕ) (f g : ℕ → ℝ) (x : ℕ) :=
  ∑ p ∈ P, ∑ S ∈ active Q j l p, coefficient j (step p S) *
    ∑ i ∈ range (width j - step p S), term Q u f g p S (x+i)

abbrev Vertex (j : ℕ) := Bool × Fin (width j)

def pos {j : ℕ} (i : Vertex j) : ℕ := i.2.val

def route {j : ℕ} (i t : Vertex j) (d : ℕ) : Prop :=
  (i.1 = false ∧ t.1 = true ∧ pos t = pos i + d) ∨
  (i.1 = true ∧ t.1 = false ∧ pos i = pos t + d)

instance {j : ℕ} (i t : Vertex j) (d : ℕ) : Decidable (route i t d) := by
  unfold route; infer_instance

def weight (Q : Finset ℕ) (u : Cutoff) (j l x : ℕ) (i : Vertex j) (p : ℕ) (t : Vertex j) :=
  ∑ S ∈ active Q j l p, if route i t (step p S) then
    coefficient j (step p S) * (post Q (x+pos i) S * u (x+pos i) S) * u (x+pos t) S
    else (0:ℝ)

def vertexMass (Q : Finset ℕ) (j x : ℕ) (i : Vertex j) := den Q (x+pos i)

def testL (j : ℕ) (f : ℕ → ℝ) (x : ℕ) (i : Vertex j) : ℝ :=
  if i.1 = false then f (x+pos i) else 0

def testR (j : ℕ) (g : ℕ → ℝ) (x : ℕ) (i : Vertex j) : ℝ :=
  if i.1 = true then g (x+pos i) else 0

variable {P Q : Finset ℕ} {u : Cutoff} {J k j l p : ℕ} {B δ : ℝ} {S : Finset ℕ}

lemma mem_active (h : S ∈ active Q j l p) : S ∈ Q.powerset := (mem_filter.mp h).1

lemma step_pos (h : Ready P Q u J k B δ) (hp : p ∈ P) (hs : S ∈ Q.powerset) :
    0 < step p S := Nat.mul_pos (h.prime _ hp).pos (h.safe.sub (mem_powerset.mp hs)).pos

lemma step_bounds (h : Ready P Q u J k B δ) (hp : p ∈ P) (hs : S ∈ Q.powerset)
    (he : slot p S = j) : 2^j ≤ step p S ∧ step p S < 2 * 2^j := by
  have ha := step_pos h hp hs
  subst j
  constructor
  · exact Nat.pow_log_le_self 2 ha.ne'
  · rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) (step p S)

lemma active_bounds (h : Ready P Q u J k B δ) (hp : p ∈ P) (hs : S ∈ active Q j l p) :
    2^j ≤ step p S ∧ step p S < 2 * 2^j :=
  step_bounds h hp (mem_active hs) (mem_filter.mp hs).2.1

lemma step_lt_width (h : Ready P Q u J k B δ) (hp : p ∈ P) (hs : S ∈ active Q j l p) :
    step p S < width j := by
  have := (active_bounds h hp hs).2
  unfold width
  omega

lemma coprime (h : Ready P Q u J k B δ) (hp : p ∈ P) : p.Coprime (period Q) :=
  h.cop.symm.of_dvd_left (dvd_period hp)

lemma coprime_aux (h : Ready P Q u J k B δ) (hp : p ∈ P) (hs : S ∈ Q.powerset) :
    p.Coprime (period S) := (coprime h hp).of_dvd_right (period_sub (mem_powerset.mp hs))

lemma joint_step (h : Safe Q) (hs : S ∈ Q.powerset) (n p : ℕ) :
    den Q (n + step p S) * post Q (n + step p S) S = den Q n * post Q n S := by
  simp only [joint h (mem_powerset.mp hs), step, ← Nat.dvd_add_iff_left (dvd_mul_left (period S) p)]

lemma mark_step (p n : ℕ) (S : Finset ℕ) : mark p (n + step p S) = mark p n :=
  periodic_of_dvd (mark_periodic p) (dvd_mul_right p (period S)) n

end ET.Transfer
