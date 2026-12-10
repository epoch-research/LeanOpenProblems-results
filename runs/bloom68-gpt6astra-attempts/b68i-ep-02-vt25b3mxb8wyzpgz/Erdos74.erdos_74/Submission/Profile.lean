import FormalConjecturesUtil

/-!
# The finite-prefix reduction implies a divergent obstruction

A purely order/arithmetic formalization, independent of Submission.Spec.
The graph-theoretic finite-prefix reduction is an explicit hypothesis, not an
axiom or an unproved theorem.  No profile-minimal-basis theorem, Dickson lemma,
or infinite-chain argument is needed for this downstream implication.
-/

namespace E74.ProfileTheory

open Filter

structure Profile where
  val : ℕ → ℕ
  total : ℕ
  mono : Monotone val
  bounded : ∀ n, val n ≤ total
  attained : ∃ n, val n = total

instance : CoeFun Profile (fun _ => ℕ → ℕ) := ⟨Profile.val⟩

def Below (p q : Profile) : Prop := ∀ n, p n ≤ q n

/-- The abstract content of the graph finite-prefix reduction, using the exact
current total as its parameter t. -/
def PrefixReduction (P : Set Profile) (M : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ p, p ∈ P → ∀ s N, 0 < N → p (M p.total s N) ≤ s →
    ∃ q, q ∈ P ∧ q.total ≤ s ∧ ∀ n, n ≤ N → q n ≤ p n

/-- The max only makes the abstract theorem independent of an assumption M>=N.
For the explicit M in the audit, it equals M t k (threshold M t k). -/
def threshold (M : ℕ → ℕ → ℕ → ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => max (threshold M t k) (M t k (threshold M t k))

lemma threshold_pos (M : ℕ → ℕ → ℕ → ℕ) (t k : ℕ) :
    0 < threshold M t k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact lt_of_lt_of_le ih (le_max_left _ _)

/-- A profile with minimum total among all profiles below it must reach each
level k at the recursive threshold.  This is NOT minimality in profile order. -/
theorem threshold_lower
    {P : Set Profile} {M : ℕ → ℕ → ℕ → ℕ}
    (hred : PrefixReduction P M) {p : Profile} (hp : p ∈ P)
    (hmin : ∀ q, q ∈ P → Below q p → p.total ≤ q.total) :
    ∀ k, k ≤ p.total → k ≤ p (threshold M p.total k) := by
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
    intro hk
    have hi := ih (by omega)
    by_contra h
    let N := threshold M p.total k
    have hceil : M p.total k N ≤ threshold M p.total (k + 1) :=
      le_max_right _ _
    have hsmall : p (M p.total k N) ≤ k := by
      have := p.mono hceil
      omega
    obtain ⟨q, hq, hqt, hpref⟩ := hred p hp k N (threshold_pos M p.total k) hsmall
    have hbelow : Below q p := by
      intro n
      by_cases hn : n ≤ N
      · exact hpref n hn
      · calc
          q n ≤ q.total := q.bounded n
          _ ≤ k := hqt
          _ ≤ p N := hi
          _ ≤ p n := p.mono (by omega)
    have := hmin q hq hbelow
    omega

/-- Every member of P has a positive defect witness at a threshold depending
only on the witness's defect, not on the total of the original profile. -/
theorem exists_witness
    {P : Set Profile} {M : ℕ → ℕ → ℕ → ℕ}
    (hpos : ∀ p, p ∈ P → 0 < p.total)
    (hred : PrefixReduction P M) {p : Profile} (hp : p ∈ P) :
    ∃ t, 0 < t ∧ t ≤ p (threshold M t t) := by
  classical
  have hex : ∃ t : ℕ, ∃ q : Profile, q ∈ P ∧ Below q p ∧ q.total = t :=
    ⟨p.total, p, hp, fun _ => le_rfl, rfl⟩
  obtain ⟨q, hq, hqp, hqt⟩ := Nat.find_spec hex
  have hmin : ∀ r, r ∈ P → Below r q → q.total ≤ r.total := by
    intro r hr hrq
    have hbelow : Below r p := fun n => (hrq n).trans (hqp n)
    have hle : Nat.find hex ≤ r.total := Nat.find_min' hex ⟨r, hr, hbelow, rfl⟩
    exact hqt.le.trans hle
  refine ⟨q.total, hpos q hq, ?_⟩
  exact (threshold_lower hred hq hmin q.total le_rfl).trans (hqp _)

/-- A strictly increasing majorant of any raw witness bound. -/
def majorant (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => w 0 + 1
  | n + 1 => majorant w n + w (n + 1) + 1

lemma majorant_ge (w : ℕ → ℕ) (n : ℕ) : w n ≤ majorant w n := by
  cases n <;> simp only [majorant] <;> omega

lemma majorant_ge_id (w : ℕ → ℕ) (n : ℕ) : n ≤ majorant w n := by
  induction n with
  | zero => omega
  | succ n ih => simp only [majorant]; omega

lemma majorant_strictMono (w : ℕ → ℕ) : StrictMono (majorant w) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simp only [majorant]
  omega

/-- The least zero-based index of a witness-bound value covering n. -/
noncomputable def slowBound (W : ℕ → ℕ) (hc : ∀ n, ∃ k, n ≤ W (k + 1))
    (n : ℕ) : ℕ := Nat.find (hc n)

lemma slowBound_spec (W : ℕ → ℕ) (hc : ∀ n, ∃ k, n ≤ W (k + 1)) (n : ℕ) :
    n ≤ W (slowBound W hc n + 1) := Nat.find_spec (hc n)

lemma slowBound_le (W : ℕ → ℕ) (hc : ∀ n, ∃ k, n ≤ W (k + 1))
    {n k : ℕ} (h : n ≤ W (k + 1)) : slowBound W hc n ≤ k :=
  Nat.find_min' (hc n) h

lemma slowBound_mono (W : ℕ → ℕ) (hc : ∀ n, ∃ k, n ≤ W (k + 1)) :
    Monotone (slowBound W hc) := by
  intro n m hnm
  exact slowBound_le W hc (hnm.trans (slowBound_spec W hc m))

lemma slowBound_at_W (W : ℕ → ℕ) (hc : ∀ n, ∃ k, n ≤ W (k + 1))
    {t : ℕ} (ht : 0 < t) : slowBound W hc (W t) < t := by
  cases t with
  | zero => omega
  | succ k =>
    have := slowBound_le W hc (n := W (k + 1)) (k := k) le_rfl
    omega

lemma slowBound_tendsto (W : ℕ → ℕ) (hc : ∀ n, ∃ k, n ≤ W (k + 1))
    (hW : Monotone W) : Tendsto (slowBound W hc) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro k
  refine ⟨W (k + 1) + 1, ?_⟩
  intro n hn
  have hspec := slowBound_spec W hc n
  by_contra hk
  have hindex : slowBound W hc n + 1 ≤ k + 1 := by omega
  have := hW hindex
  omega

/-- The full downstream implication: a finite-prefix reduction supplies one
nondecreasing divergent function that is violated by every profile in P. -/
theorem divergent_obstruction
    {P : Set Profile} {M : ℕ → ℕ → ℕ → ℕ}
    (hpos : ∀ p, p ∈ P → 0 < p.total)
    (hred : PrefixReduction P M) :
    ∃ f : ℕ → ℕ, Monotone f ∧ Tendsto f atTop atTop ∧
      ∀ p, p ∈ P → ∃ n, f n < p n := by
  let w : ℕ → ℕ := fun t => threshold M t t
  let W := majorant w
  have hc : ∀ n, ∃ k, n ≤ W (k + 1) := by
    intro n
    exact ⟨n, (Nat.le_succ n).trans (majorant_ge_id w (n + 1))⟩
  let f := slowBound W hc
  have hmono : Monotone f := slowBound_mono W hc
  refine ⟨f, hmono, slowBound_tendsto W hc (majorant_strictMono w).monotone, ?_⟩
  intro p hp
  obtain ⟨t, ht, hpt⟩ := exists_witness hpos hred hp
  refine ⟨w t, ?_⟩
  have hfw : f (w t) ≤ f (W t) := hmono (majorant_ge w t)
  have hft : f (W t) < t := slowBound_at_W W hc ht
  exact (lt_of_le_of_lt hfw hft).trans_le hpt


end E74.ProfileTheory
