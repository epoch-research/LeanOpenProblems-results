import Submission.QuadMixedForest

/-! Inclusion-exclusion of absent colors: the width-three score in a fixed
envelope is a constant plus one contribution per ordinary block. -/
namespace Erdos1020.Blocks.Mixed
open Finset

/-- Count selected indices in a profile mask. -/
def mass (F T : ℕ) : ℕ := (F &&& T) % 65535

lemma mass_eq_sum {d : Book} (g : Good d) {F T : ℕ} (hf : sub F d.top) :
    mass F T = ∑ i ∈ idx d.n F, if has T i then 1 else 0 := by
  have hx := idx_card g.small (g.top ▸ sub_and_left (y := T) hf)
  have eq : idx d.n (F &&& T) = (idx d.n F).filter (fun i => has T i) := by ext; simp [and_assoc]
  rw [mass,← hx,eq,card_filter]

/-- Union of catalogue incidence columns of the vertices selected by `S`. -/
def hits (d : Book) (S : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (if S.testBit k then d.inc k else 0) ||| hits d S k

lemma has_hits {d : Book} (g : Good d) {i S k : ℕ} (hi : i < d.n) (hk : k ≤ d.m) :
    has (hits d S k) i ↔ ∃ v < k, S.testBit v ∧ (d.row i).pts.testBit v := by
  induction k with
  | zero => simp [hits]
  | succ k ih =>
    rw [hits,has_or,ih (by omega)]
    have hinc : has (d.inc k) i ↔ (d.row i).pts.testBit k := by rw [g.inc _ (by omega)]; simp [hi]
    by_cases h : S.testBit k <;> simp [h,hinc] <;> grind

def within (d : Book) (S : ℕ) : ℕ := minus d d.top (hits d ((2^d.m-1) ^^^ S) d.m)
lemma has_within {d : Book} (g : Good d) {i S : ℕ} (hi : i < d.n) :
    has (within d S) i ↔ ∀ v : Fin d.m, v ∈ cell d i → S.testBit v.val := by
  have ht : has d.top i := by rw [g.top]; simp [hi]
  rw [within,has_minus g hi,has_hits g hi le_rfl]; simp only [ht,true_and,not_exists,not_and,mem_cell]
  constructor
  · intro h v hv; specialize h v v.isLt; cases he : S.testBit v.val <;> simp_all [v.isLt]
  · intro h v hv hn hbit; have := h ⟨v,hv⟩ hbit; simp [this,hv] at hn

/-- Values for the whole envelope, and for a single block: avoid the block, or
stay in its union with the defect. `d.top ^^^ hit` is used only on valid bits. -/
def missed (d : Book) (a : ℕ) := minus d d.top (d.row a).hit
def inside (d : Book) (w a : ℕ) := within d ((d.row w).pts ||| (d.row a).pts)

def Profile (d : Book) (F w a : ℕ) := (mass F (missed d a), mass F (inside d w a))

/-- We use the equivalence between the two other missed blocks and being
contained in `W ∪ b`. This avoids a table on pairs of choices of blocks. -/
lemma inside_iff {d : Book} (g : Good d) {w a b c i : ℕ} (hi : i < d.n)
    (hb : b < d.n) (hc : c < d.n) (cov : cell d w ∪ cell d a ∪ cell d b ∪ cell d c = univ)
    (wb : Disjoint (cell d w) (cell d b)) (wc : Disjoint (cell d w) (cell d c))
    (ab : Disjoint (cell d a) (cell d b)) (ac : Disjoint (cell d a) (cell d c)) :
    has (inside d w a) i ↔ ¬has (d.row b).hit i ∧ ¬has (d.row c).hit i := by
  rw [inside,has_within g hi,has_hit g hb hi,has_hit g hc hi]; simp only [not_not,Nat.testBit_or,Bool.or_eq_true,← mem_cell]
  simp only [disjoint_left] at *
  have allv (x : Fin d.m) : x ∈ cell d w ∨ x ∈ cell d a ∨ x ∈ cell d b ∨ x ∈ cell d c := by
    have h := cov ▸ mem_univ x; simpa only [mem_union,or_assoc] using (h : x ∈ cell d w ∪ cell d a ∪ cell d b ∪ cell d c)
  grind

lemma mass_missed {d : Book} (g : Good d) {i a : ℕ} (hi : i < d.n) :
    has (missed d a) i ↔ ¬has (d.row a).hit i := by
  rw [missed,has_minus g hi,g.top]; simp [hi]

structure Totals where
  n : ℕ
  avoid : ℕ
  stay : ℕ
  zero : ℕ
  two : ℕ
  three : ℕ

/-- The two identities with natural coefficients, before taking a weighted difference. -/
def Exact (v : Totals) : Prop :=
  v.three + v.avoid + v.zero = v.n + v.stay ∧ v.two + 2*v.stay = v.avoid + 3*v.zero

lemma exact_count {d : Book} (g : Good d) {F w a b c : ℕ} (hf : sub F d.top)
    (ia : ∀ i < d.n, has (inside d w a) i ↔ ¬has (d.row b).hit i ∧ ¬has (d.row c).hit i)
    (ib : ∀ i < d.n, has (inside d w b) i ↔ ¬has (d.row c).hit i ∧ ¬has (d.row a).hit i)
    (ic : ∀ i < d.n, has (inside d w c) i ↔ ¬has (d.row a).hit i ∧ ¬has (d.row b).hit i)
    (iz : ∀ i < d.n, has (within d (d.row w).pts) i ↔
      ¬has (d.row a).hit i ∧ ¬has (d.row b).hit i ∧ ¬has (d.row c).hit i) :
    Exact ⟨mass F d.top, (Profile d F w a).1 + (Profile d F w b).1 + (Profile d F w c).1,
      (Profile d F w a).2 + (Profile d F w b).2 + (Profile d F w c).2, mass F (within d (d.row w).pts),
      mass F (layers3 d a b c).2.1, mass F (layers3 d a b c).2.2⟩ := by
  simp only [Exact,Profile,mass_eq_sum g hf,two_mul,show ∀ n : ℕ, 3*n = n+n+n by omega,← sum_add_distrib]
  constructor <;> apply sum_congr rfl <;> intro i hi
  all_goals
    have hin := (mem_idx.mp hi).1
    have ht : has d.top i := by rw [g.top]; simp [hin]
    simp only [layers3,has_minus g hin,has_or,has_and,mass_missed g hin,ia _ hin,ib _ hin,ic _ hin,iz _ hin,ht,if_true]
    by_cases xa : has (d.row a).hit i <;> by_cases xb : has (d.row b).hit i <;>
      by_cases xc : has (d.row c).hit i <;> simp [xa,xb,xc]

end Erdos1020.Blocks.Mixed
