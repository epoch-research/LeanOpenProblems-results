import Submission.Target
import Submission.GraphBase

/-!
# Parameters and sliding windows

`Book` describes a sequence of pairwise coprime prime moduli, with a design at
each prime and a priority ordering used by the random translations. At block
`a` only the positions from `lo a` to `hi a - 1` are active. The first and last
active digits are temporarily independent of the rest of the tree. This lets
us move a window endpoint without changing the dependencies in the interior.
-/
namespace Erdos66
open Finset Real Filter
open scoped Topology
noncomputable section

/-- Fixed parameters for the estimates in a neighborhood of a large block.
As we go to infinity these parameters will change *very slowly*. -/
structure Scale where
  β : ℝ
  ε : ℝ
  L : ℕ
  R : ℕ
  δ : ℝ
  η : ℝ
  ρ : ℝ
  U : ℝ
  V : ℝ
  hb : 0 < β
  hb' : β ≤ 1/1000
  he : 0 < ε
  he' : ε ≤ 1
  hL : 1 ≤ L
  hR : 1 ≤ R
  hd : 0 < δ
  hd' : δ ≤ 1/1000
  err : (R+1 : ℝ) * 10000 * √δ ≤ ε
  hf : 0 < η
  hf' : η ≤ 1
  flatLo : 1-δ ≤ (1-η)^L
  flatHi : (1+η)^L ≤ 1+δ
  hr : 0 < ρ
  hU : 0 < U
  hV : 0 < V
  hv' : V ≤ ε
  hu' : U ≤ ε
  excep : 100000 * (R+1:ℝ) * (L+1:ℝ) * ρ ≤ U
  far : 1000000 * exp (-(R:ℝ)/8) ≤ V
  mainTail : ∃ lam K, TailSetup β ε (100*β) 200 lam K 4
  badTail : ∃ lam K, TailSetup β ε (100*β) U lam K (4*2^L)
  midTail : ∃ lam K, TailSetup β ε 5 V lam K (4*2^L)

/-- A bound on sizes and a lower bound for the amount of hashing. -/
structure Params extends Scale where
  G : ℕ
  γ : ℝ
  hG : 1 ≤ G
  hg : 0 < γ

namespace Params

def α (q : Params) : ℝ := q.β / 1000

def c (q : Params) : ℝ := 1 / (q.L:ℝ)

def slack (q : Params) : ℝ := q.β / (10000 * (q.L+1:ℝ) * (q.R+1:ℝ))

/-- Blocks of comparable size on a logarithmic scale. -/
def Close (q : Params) (a b : ℕ) : Prop := a ≤ b ∧ (b:ℝ) - a ≤ 3/2 * q.α * b

theorem hα (q : Params) : 0 < q.α := div_pos q.hb (by norm_num)
theorem hc (q : Params) : 0 < q.c := by unfold c; have := q.hL; positivity
theorem hs (q : Params) : 0 < q.slack := by unfold slack; have := q.hb; positivity
lemma refl (q : Params) (b : ℕ) : q.Close b b := by
  refine ⟨le_rfl, ?_⟩
  rw [sub_self]
  have := q.hα
  positivity

end Params

/-- The deterministically chosen ingredients of the construction. -/
structure Book where
  D : ℕ → ℕ
  prime : ∀ i, (D i).Prime
  odd : ∀ i, 2 < D i
  inj : Function.Injective D
  des : ∀ i, Design (D i)
  cap : ℕ → ℕ
  rank : ℕ → ℕ
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  bits : ℕ → ℕ
  hashes : ℕ → ℕ
  pos : ∀ a, 0 < hashes a

namespace Book

variable (B : Book)

instance (i : ℕ) : NeZero (B.D i) := ⟨(B.prime i).ne_zero⟩

def moduli (I : Finset ℕ) : ℕ := ∏ i ∈ I, B.D i

def base (j : ℕ) : ℕ := B.moduli (range j)

def C (a : ℕ) : ℕ := B.base (B.lo a)
def P (a : ℕ) : ℕ := B.base (B.hi a)
def active (a : ℕ) := Ico (B.lo a) (B.hi a)
def live (a : ℕ) := Ico (B.lo a + 1) (B.hi a - 1)
def common (a b : ℕ) := Ico (B.lo b) (B.hi a)
def band (a b : ℕ) := Ico (B.lo a) (B.hi b)
def pred (I : Finset ℕ) (i : ℕ) := I.filter (fun j ↦ B.rank j < B.rank i)
def inputs (a i : ℕ) := B.pred (B.live a) i

def θ (a : ℕ) : ℝ := ∏ i ∈ B.active a, (((B.des i).S.card : ℝ) / B.D i)
def bran (I : Finset ℕ) : ℕ := ∏ j ∈ I, (2 * B.cap j)

def load (I : Finset ℕ) (i : ℕ) : ℕ := B.bran (B.pred I i) * (2 * B.cap i)

lemma moduli_pos (I : Finset ℕ) : 0 < B.moduli I := prod_pos fun i _ ↦ (B.prime i).pos
lemma base_pos (i : ℕ) : 0 < B.base i := B.moduli_pos _
lemma C_pos (a : ℕ) : 0 < B.C a := B.base_pos _
lemma P_pos (a : ℕ) : 0 < B.P a := B.base_pos _
lemma live_sub (a : ℕ) : B.live a ⊆ B.active a := by
  simp only [live, active, subset_iff, mem_Ico]; omega

/-- Geometry needed to compare two nearby blocks. -/
structure Geo (q : Params) (a b : ℕ) : Prop where
  lower : B.lo a ≤ B.lo b
  upper : B.hi a ≤ B.hi b
  overlap : B.lo b ≤ B.hi a
  many : B.hi b ≤ 4*b
  length : (B.band a b).card ≤ q.L
  lowLo : 99/100 * q.β * b ≤ log (B.C a)
  lowHi : log (B.C a) ≤ 101/100 * q.β * b
  topLo : 99/100 * q.α * b ≤ a - log (B.P a)
  topHi : a - log (B.P a) ≤ 101/100 * q.α * b
  digit : ∀ i ∈ Icc (B.lo a) (B.hi b), log (B.D i) ≤ q.α*b/1000
  short : (b:ℝ) - a ≤ q.c * b → B.lo b ≤ B.lo a + 1 ∧ B.hi b ≤ B.hi a + 1
  step : B.hi b = B.hi a → B.bits b ≤ B.bits a ∧ B.bits a ≤ B.bits b + 4*(b-a)+1
  cross : (b:ℝ) - a ≤ q.c * b → B.hi b ≠ B.hi a →
    B.bits a = 0 ∧ B.D (B.hi b) ≤ 2^(B.bits b)

structure Window (q : Params) (a b : ℕ) : Prop extends B.Geo q a b where
  good : ∀ i ∈ B.band a b, (B.des i).Good q.η q.ρ
  cap1 : ∀ i ∈ B.band a b, 1 ≤ B.cap i
  cap2 : ∀ i ∈ B.band a b, (B.des i).g ≤ B.cap i
  bound : B.bran (B.band a b) ≤ q.G
  hash : q.γ*b ≤ log (B.hashes a)
  cost : ∀ i ∈ B.band a b, (B.load (B.band a b) i : ℝ) *
    (log (B.des i).labels.card + log (B.hashes a) + log (B.hashes b)) ≤ q.slack * b

def Valid (q : Params) (b : ℕ) : Prop := ∀ a, q.Close a b → B.Window q a b

end Book

/-- We impose arbitrarily large lower thresholds at each fixed choice of parameters. -/
def Schedule : Prop := ∀ T : Params → ℕ, ∃ (B : Book) (f : ℕ → Params),
  Tendsto (fun b ↦ (f b).ε) atTop (𝓝 0) ∧
  ∀ᶠ b in atTop, T (f b) ≤ b ∧ B.Valid (f b) b ∧ Set.InjOn B.rank (B.live b)

end
end Erdos66
