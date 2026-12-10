import Submission.PairedClean104
import Submission.TwinBootstrap104

/-! # Counterexamples on growing, oriented, curve-supported sets of genuine paired marks

The orientation is chosen *after* applying the two-role support inverse at each stage.
It is therefore not necessary to establish that permuting the endpoint names preserves
any of the upstream polynomial-partition input hypotheses. In particular the surviving
configurations already have the support test on their entire (restricted) set of sites.
-/

namespace Erdos104.PairedStages
open Filter Finset CleanTwin SupportBootstrap PairedTransfer
open scoped EuclideanGeometry Affine

/-- Pinned-size constant and common degree bound, uniform over the growing stages. -/
structure Stages where
  n : ℕ → ℕ
  m : ℕ → Marks
  F : ℕ → Poly
  D : ℕ
  k : ℕ
  grow : Tendsto n atTop atTop
  positive : ∀ i, 0 < n i
  budget : ∀ i, (m i).Budget (n i)
  proper : ∀ i, (m i).Proper
  twin : ∀ i, Set.InjOn (m i).twin ((m i).sites.image (m i).c)
  opp : ∀ i, Set.InjOn (fun q => (m i).a q + (m i).b q - q) (m i).sites
  moved : ∀ i q, q ∈ (m i).sites → (m i).a q + (m i).b q - q ≠ q
  mass : ∀ i, n i ^ 2 ≤ k * (m i).sites.card
  good : ∀ i, Good D (F i)
  vanish : ∀ i q, q ∈ (m i).sites → MvPolynomial.eval ![(m i).a q 0,(m i).a q 1] (F i) = 0

private structure Row (D n : ℕ) where
  m : Marks
  F : Poly
  budget : m.Budget n
  proper : m.Proper
  twin : Set.InjOn m.twin (m.sites.image m.c)
  opp : Set.InjOn (fun q => m.a q + m.b q - q) m.sites
  moved : ∀ q ∈ m.sites, m.a q + m.b q - q ≠ q
  mass : n^2 ≤ D * m.sites.card
  good : Good D F
  vanish : ∀ q ∈ m.sites, MvPolynomial.eval ![m.a q 0,m.a q 1] F = 0

private def swap (m : Marks) : Marks where
  sites := m.sites
  a := m.b
  b := m.a
  c := m.c
  twin := m.twin
  ab_ne q hq := Ne.symm (m.ab_ne q hq)
  c_ne := m.c_ne
  unit_a q hq := (dist_comm ..).trans (m.unit_b q hq)
  unit_b q hq := (dist_comm ..).trans (m.unit_a q hq)
  unit_c := m.unit_c
  unit_twin q hq := by rw [add_comm]; exact m.unit_twin q hq

private theorem row_of_rich {D n : ℕ} (m : Marks) (hn : m.Budget n) (hp : m.Proper)
    (ht : Set.InjOn m.twin (m.sites.image m.c)) (ho : Set.InjOn (fun q => m.a q+m.b q-q) m.sites)
    (hv : ∀ q ∈ m.sites, m.a q+m.b q-q≠q) (hc : Rich n D m.sites m.a) : Nonempty (Row D n) := by
  classical
  obtain ⟨F,hf,hd,hM⟩ := hc
  let S := m.sites.filter (fun q => MvPolynomial.eval ![m.a q 0,m.a q 1] F=0)
  have hs : S ⊆ m.sites := filter_subset ..
  exact ⟨{
    m := m.restrict S hs, F := F, budget := hn.restrict hs, proper := hp.restrict hs,
    twin := ht.mono (image_subset_image hs), opp := ho.mono hs,
    moved := fun q hq => hv q (hs hq), mass := hM, good := ⟨hf,hd⟩,
    vanish := fun _ hq => (mem_filter.mp hq).2 }⟩

private theorem row_of_either {D n : ℕ} (m : Marks) (hn : m.Budget n) (hp : m.Proper)
    (ht : Set.InjOn m.twin (m.sites.image m.c)) (ho : Set.InjOn (fun q => m.a q+m.b q-q) m.sites)
    (hv : ∀ q ∈ m.sites, m.a q+m.b q-q≠q) (hc : Rich n D m.sites m.a ∨ Rich n D m.sites m.b) :
    Nonempty (Row D n) := by
  rcases hc with h|h
  · exact row_of_rich m hn hp ht ho hv h
  · exact row_of_rich (swap m) ⟨hn.2.1,hn.1,hn.2.2⟩ (fun q hq => ⟨(hp q hq).2,(hp q hq).1⟩) ht
      (ho.congr (fun q _ => by dsimp only [swap]; rw [add_comm]))
      (fun q hq => by simpa only [swap,add_comm (m.b q) (m.a q)] using hv q hq) h

/-- Discharge the original paired estimate by refuting supported sequences. Both the
support role and the supporting polynomial may originally have varied with the stage. -/
theorem clean (first : TwinInverse) (refute : Stages → False) : PairedCleanEstimate := by
  classical
  intro k
  obtain ⟨D,hD⟩ := first k
  rw [eventually_atTop] at hD ⊢
  obtain ⟨N,hN⟩ := hD
  by_contra! bad
  have stage (i : ℕ) : ∃ n, i+1 ≤ n ∧ Nonempty (Row D n) := by
    obtain ⟨n,hn,m,hm,hp,hc,ht,ho,hv,hx⟩ := bad (max N (i+1))
    exact ⟨n,(le_max_right ..).trans hn,row_of_either m hm hp ht ho hv
      (hN n ((le_max_left ..).trans hn) m hm hp hc hx.le)⟩
  choose n hi H using stage
  let r i := (H i).some
  exact refute {
    n := n, m := fun i => (r i).m, F := fun i => (r i).F, D := D, k := D,
    positive := fun i => (Nat.succ_pos i).trans_le (hi i),
    grow := tendsto_atTop.2 (fun i => (eventually_ge_atTop i).mono fun j hj => hj.trans ((Nat.le_succ j).trans (hi j))),
    budget := fun i => (r i).budget, proper := fun i => (r i).proper,
    twin := fun i => (r i).twin, opp := fun i => (r i).opp, moved := fun i => (r i).moved,
    mass := fun i => (r i).mass, good := fun i => (r i).good, vanish := fun i => (r i).vanish }

/-- The exact unconditional `PairedEnds.sameLineMarks` type. Keeping it explicit here
lets the stage selection avoid importing the unrelated proof of the same-line bound. -/
def SameLineBound : Prop := ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m : Marks, m.Budget n → m.Proper →
  ∀ S ⊆ m.sites, ∀ x y : ℝ², x ≠ y →
    (∀ q ∈ S, m.a q ∈ line[ℝ,x,y] ∧ m.b q ∈ line[ℝ,x,y]) → k*S.card ≤ n^2

/-- A joint concentration, on actual sites, of both endpoints on one real line. -/
def Stages.LineMass (X : Stages) : Prop := ∃ k : ℕ, ∀ᶠ i : ℕ in hyperfilter ℕ,
  ∃ S ⊆ (X.m i).sites, X.n i ^ 2 ≤ k * S.card ∧ ∃ x y : ℝ², x ≠ y ∧
    ∀ q ∈ S, (X.m i).a q ∈ line[ℝ,x,y] ∧ (X.m i).b q ∈ line[ℝ,x,y]

theorem Stages.no_line_mass (X : Stages) (lineBound : SameLineBound) : ¬ X.LineMass := by
  rintro ⟨k,h⟩
  have hi := (X.grow.mono_left Nat.hyperfilter_le_atTop).eventually (lineBound (k+1))
  obtain ⟨i,⟨S,hS,hM,x,y,hxy,hL⟩,hb⟩ := (h.and hi).exists
  have hc := hb (X.m i) (X.budget i) (X.proper i) S hS x y hxy hL
  have hp : 0 < S.card := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, mul_zero] at hM
    exact (Nat.not_lt_of_le hM) (pow_pos (X.positive i) 2)
  rw [Nat.add_mul, one_mul] at hc
  omega

/-- Compose all finite prerequisites, after the same-sample algebraic alternative
already supplied joint mass on a single line in the supported stages. -/
theorem clean_of_lineMass (first : TwinInverse) (lineBound : SameLineBound)
    (force : ∀ X : Stages, X.LineMass) : PairedCleanEstimate :=
  clean first (fun X => X.no_line_mass lineBound (force X))

end Erdos104.PairedStages
