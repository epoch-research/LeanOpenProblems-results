import Mathlib

/-! The mixed odd-block decoder of ODD-BLOCK.md, for q=1/2. -/
namespace OddBlock

/-- A list of integer inputs followed by one real input `s`. -/
def front (s : ℝ) : List ℤ → ℝ
  | [] => s
  | a :: _ => a

def path (s : ℝ) : List ℤ → Prop
  | [] => True
  | a :: xs => |(a : ℝ) + front s xs / 2| < 1 ∧ path s xs

def total (s : ℝ) (xs : List ℤ) : ℝ := (xs.sum : ℝ) + s

private lemma pos_next {a : ℤ} {v : ℝ} (ha : (0 : ℝ) < a)
    (h : |(a : ℝ) + v / 2| < 1) : v < 0 := by
  have h0 : 0 < a := by exact_mod_cast ha
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast (show (1 : ℤ) ≤ a by omega)
  linarith [(abs_lt.mp h).2]

private lemma neg_next {a : ℤ} {v : ℝ} (ha : (a : ℝ) < 0)
    (h : |(a : ℝ) + v / 2| < 1) : 0 < v := by
  have h0 : a < 0 := by exact_mod_cast ha
  have h1 : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ (-1 : ℤ) by omega)
  linarith [(abs_lt.mp h).1]

private lemma after_pairs (s : ℝ) (k : ℕ) : ∀ xs : List ℤ,
    xs.length = 2*k → path s xs →
    (0 < front s xs → 0 < s) ∧ (front s xs < 0 → s < 0) := by
  induction k with
  | zero =>
    intro xs hl _
    have : xs = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst xs
    exact ⟨id,id⟩
  | succ k ih =>
    intro xs hl hp
    cases xs with
    | nil => simp at hl
    | cons a xs =>
      cases xs with
      | nil => simp at hl; omega
      | cons b ys =>
        simp only [List.length_cons] at hl
        have htail := ih ys (by omega) hp.2.2
        constructor
        · intro ha
          exact htail.1 (neg_next (pos_next ha hp.1) hp.2.1)
        · intro ha
          exact htail.2 (pos_next (neg_next ha hp.1) hp.2.1)

private lemma close_small {s : ℝ} {xs : List ℤ} {k : ℕ}
    (hl : xs.length = 2*k) (hp : path s xs)
    (hc : |s + front s xs / 2| < 1) : |s| < 1 := by
  obtain ⟨hpos,hneg⟩ := after_pairs s k xs hl hp
  obtain ⟨h1,h2⟩ := abs_lt.mp hc
  rcases lt_trichotomy (front s xs) 0 with hn | hz | hpv
  · exact abs_lt.mpr ⟨by linarith, by linarith [hneg hn]⟩
  · exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · exact abs_lt.mpr ⟨by linarith [hpos hpv],by linarith⟩

private lemma tail_guard (s : ℝ) (hs : |s| < 1) (xs : List ℤ) (hp : path s xs) :
    |front s xs| ≤ 1 ∧ |total s xs| < 1 ∧
    (0 < front s xs → 0 < total s xs) ∧ (front s xs < 0 → total s xs < 0) ∧
    (total s xs = 0 → s = 0 ∧ ∀ a ∈ xs, a = 0) := by
  induction xs with
  | nil => simpa [front,total] using And.intro (le_of_lt hs)
             (And.intro hs (And.intro (id : 0 < s → 0 < s)
             (And.intro (id : s < 0 → s < 0) (id : s = 0 → s = 0))))
  | cons a xs ih =>
    obtain ⟨hf,ht,hp',hn',hz⟩ := ih hp.2
    obtain ⟨l,u⟩ := abs_le.mp hf
    obtain ⟨l',u'⟩ := abs_lt.mp hp.1
    have smallL : (-2 : ℝ) < a := by linarith
    have smallU : (a : ℝ) < 2 := by linarith
    have smallL' : (-2 : ℤ) < a := by exact_mod_cast smallL
    have smallU' : a < (2 : ℤ) := by exact_mod_cast smallU
    have hadd : total s (a :: xs) = (a : ℝ) + total s xs := by simp [total]; ring
    rw [hadd]
    change |(a : ℝ)| ≤ 1 ∧ _
    obtain ⟨tL,tU⟩ := abs_lt.mp ht
    rcases (show a = -1 ∨ a = 0 ∨ a = 1 by omega) with h | h | h <;> subst a
    · have htpos : 0 < total s xs := hp' (neg_next (by norm_num : ((-1 : ℤ) : ℝ) < 0) hp.1)
      have hlt : (-1 : ℝ) + total s xs < 0 := by linarith
      norm_num [front]
      exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩, by linarith, by intro hh; linarith⟩
    · simpa [front] using And.intro ht hz
    · have htneg : total s xs < 0 := hn' (pos_next (by norm_num : (0 : ℝ) < (1 : ℤ)) hp.1)
      have hgt : 0 < (1 : ℝ) + total s xs := by linarith
      norm_num [front]
      exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩, by linarith, by intro hh; linarith⟩

/-- A strict unit-cube hit in an odd cyclic block with a single real input
certifies a strict unit bound on the total. A hit at zero total is trivial. -/
theorem mixed_block_guard {s : ℝ} {xs : List ℤ} {k : ℕ}
    (even_ints : xs.length = 2*k) (edges : path s xs)
    (closing : |s + front s xs / 2| < 1) :
    |total s xs| < 1 ∧ (total s xs = 0 → s = 0 ∧ ∀ a ∈ xs, a = 0) := by
  obtain ⟨_, ht, _, _, hz⟩ := tail_guard s (close_small even_ints edges closing) xs edges
  exact ⟨ht,hz⟩

end OddBlock
