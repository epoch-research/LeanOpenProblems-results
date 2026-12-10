import Submission.E571.Regular
import Submission.E571.Align
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! Finite host sequences and normalized counts of labelled scaffold homomorphisms. -/
noncomputable section
open SimpleGraph Filter Function
open scoped Classical Topology
namespace Erdos571.Upper

structure HostSeq (β : ℝ) where
  n : ℕ → ℕ
  d : ℕ → ℕ
  G : (i : ℕ) → SimpleGraph (Fin (n i))
  K : ℕ
  npos (i : ℕ) : 0 < n i
  dpos (i : ℕ) : 0 < d i
  bip (i : ℕ) : (G i).IsBipartite
  degLo (i : ℕ) (x : Fin (n i)) : d i ≤ (G i).degree x
  degHi (i : ℕ) (x : Fin (n i)) : (G i).degree x ≤ K * d i
  ngrow : Tendsto n atTop atTop
  dgrow : Tendsto d atTop atTop
  ratio : Tendsto (fun i => (d i : ℝ) / (n i : ℝ) ^ β) atTop atTop

variable {β : ℝ}
abbrev HostSeq.V (H : HostSeq β) (i : ℕ) := Fin (H.n i)

/-- Scale for a connected tree of `e` edges. -/
def HostSeq.scale (H : HostSeq β) (e i : ℕ) : ℝ := (H.n i : ℝ) * (H.d i : ℝ)^e

def HostSeq.mass (H : HostSeq β) {A : Type*} [Finite A] (T : SimpleGraph A)
    (P : ∀ i, (A → H.V i) → Prop) (i : ℕ) : ℝ :=
  (Nat.card {f : T →g H.G i // P i f} : ℝ) / H.scale (Nat.card A - 1) i

def HostSeq.Rare (H : HostSeq β) {A : Type*} [Finite A] (T : SimpleGraph A)
    (P : ∀ i, (A → H.V i) → Prop) : Prop := Tendsto (H.mass T P) atTop (𝓝 0)

abbrev Path (q : ℕ) := pathGraph (q+1)

/-- A link packing in avoidance form. Increasing the threshold allows patching
several links, with distinct internal vertices, in any prescribed finite order. -/
def Link {V : Type*} (G : SimpleGraph V) (q A : ℕ) (u v : V) : Prop :=
  ∀ S : Finset V, S.card ≤ A → ∃ f : (Path q).Copy G,
    f 0 = u ∧ f (Fin.last q) = v ∧ ∀ x : Fin (q+1), x ≠ 0 → x ≠ Fin.last q → f x ∉ S

/-- Walks retained except for an arbitrarily small normalized count, with
uniformly bounded multiplicity for every pair of ends. -/
def HostSeq.Light (H : HostSeq β) (q : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (B : ℕ) (good : ∀ i, (Fin (q+1) → H.V i) → Prop),
    (∀ᶠ i in atTop, H.mass (Path q) (fun i f => ¬ good i f) i < ε) ∧
    (∀ i f, good i f → Injective f) ∧
    ∀ i u v, Nat.card {f : Path q →g H.G i // good i f ∧ f 0 = u ∧ f (Fin.last q) = v} ≤ B

/-- Sparse ampleness on a possibly different length of test path. -/
def HostSeq.Thin (H : HostSeq β) (test actual : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, ∀ᶠ i in atTop,
    H.mass (Path test) (fun i f => Link (H.G i) actual A (f 0) (f (Fin.last test))) i < ε

end Erdos571.Upper
