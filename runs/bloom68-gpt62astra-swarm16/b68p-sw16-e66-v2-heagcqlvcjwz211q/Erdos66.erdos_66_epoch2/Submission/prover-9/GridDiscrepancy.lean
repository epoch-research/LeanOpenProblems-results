import FormalConjecturesUtil

/-!
# Discrepancy of a shifted modular grid

A length-`L` block of the progression with step `p / L` consists of separated
residues. We count how many of these fit into an interval, then concatenate
blocks to handle longer windows.
-/

namespace Erdos66.ShiftSmooth

open Finset

/-- In a full block, the circular displacement between two distinct positions
is at least `D` in either direction. In particular their residues are separated. -/
private lemma grid_separated {p L D x a i j : ℕ} (hp : 0 < p) (hLD : L * D ≤ p)
    (hij : i < j) (hj : j < L) :
    (x + (a+i)*D) % p + D ≤ (x + (a+j)*D) % p ∨
      (x + (a+j)*D) % p + D ≤ (x + (a+i)*D) % p := by
  let t := (j - i) * D
  have ht : D ≤ t := by
    simpa [t] using Nat.mul_le_mul_right D (show 1 ≤ j-i by omega)
  have htp : t + D ≤ p := calc
    t + D = (j-i+1) * D := by simp [t, Nat.add_mul]
    _ ≤ L * D := Nat.mul_le_mul_right D (by omega)
    _ ≤ p := hLD
  let u := (x + (a+i)*D) % p
  have hu : u < p := Nat.mod_lt _ hp
  have hstep : (x + (a+j)*D) % p = (u + t) % p := by
    calc
      _ = (x + ((a+i)+(j-i))*D) % p := by rw [Nat.add_assoc a i, Nat.add_sub_of_le hij.le]
      _ = _ := by simp [u, t, Nat.add_mul, Nat.mod_add_mod, Nat.add_assoc]
  change u + D ≤ _ ∨ _ + D ≤ u
  rw [hstep]
  by_cases h : u + t < p
  · rw [Nat.mod_eq_of_lt h]
    exact Or.inl (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega : p ≤ u+t), Nat.mod_eq_of_lt (by omega)]
    exact Or.inr (by omega)

/-- A bin of width `D` contains at most one point of a `D`-separated block. -/
private lemma interval_count_mul_le (f : ℕ → ℕ) {L D : ℕ} (hD : 0 < D)
    (hsep : ∀ i j, i < j → j < L → f i + D ≤ f j ∨ f j + D ≤ f i)
    (lo hi : ℕ) :
    ((range L).filter (fun j => lo ≤ f j ∧ f j < hi)).card * D ≤ (hi - lo) + D := by
  let s := (range L).filter (fun j => lo ≤ f j ∧ f j < hi)
  let bin := fun j => (f j - lo) / D
  have hincr {i j : ℕ} (hi' : lo ≤ f i) (h : f i + D ≤ f j) : bin i < bin j := by
    change (f i - lo) / D + 1 ≤ (f j - lo) / D
    rw [← Nat.add_div_right _ hD]
    exact Nat.div_le_div_right (by omega)
  have hcard : s.card ≤ (range ((hi-lo)/D + 1)).card := by
    apply card_le_card_of_injOn bin
    · intro i hi'
      obtain ⟨_, _, hilt⟩ := mem_filter.mp hi'
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro i hi' j hj' heq
      obtain ⟨hiL, hilo, _⟩ := mem_filter.mp hi'
      obtain ⟨hjL, hjlo, _⟩ := mem_filter.mp hj'
      by_contra hne
      have hs : f i + D ≤ f j ∨ f j + D ≤ f i :=
        (lt_or_gt_of_ne hne).elim (fun h => hsep i j h (mem_range.mp hjL))
          (fun h => (hsep j i h (mem_range.mp hiL)).symm)
      exact hs.elim (fun h => (hincr hilo h).ne heq) (fun h => (hincr hjlo h).ne heq.symm)
  rw [card_range] at hcard
  calc
    s.card * D ≤ ((hi-lo)/D + 1) * D := Nat.mul_le_mul_right D hcard
    _ = (hi-lo)/D * D + D := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ (hi-lo) + D := Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

/-- One full block has discrepancy at most two, uniformly in its starting index. -/
private lemma grid_block (p L x a c : ℕ) (hL : 0 < L) (hLL : L * L ≤ p) (hc : c ≤ p) :
    |(Nat.count (fun j => (x + (a+j)*(p/L)) % p < c) L : ℝ) - (L:ℝ) * ((c:ℝ)/p)| ≤ 2 := by
  let D := p / L
  have hLp := (Nat.le_mul_of_pos_right L hL).trans hLL
  have hp : 0 < p := lt_of_lt_of_le hL hLp
  have hD : 0 < D := Nat.div_pos hLp hL
  have hDL : D * L ≤ p := Nat.div_mul_le_self p L
  let f := fun j => (x + (a+j)*D) % p
  have hf (j : ℕ) : f j < p := Nat.mod_lt _ hp
  have hsep (i j : ℕ) (hi : i < j) (hj : j < L) : f i + D ≤ f j ∨ f j + D ≤ f i :=
    grid_separated hp (Nat.mul_comm D L ▸ hDL) hi hj
  let s := (range L).filter (fun j => f j < c)
  let t := (range L).filter (fun j => ¬ f j < c)
  have hsum : s.card + t.card = L := by
    simpa only [s, t, card_range] using
      (card_filter_add_card_filter_not (s := range L) (fun j => f j < c))
  have hs : s.card * D ≤ c + D := by
    simpa [s] using interval_count_mul_le f hD hsep 0 c
  have ht : t.card * D ≤ (p-c) + D := by
    simpa [t, not_lt, hf] using interval_count_mul_le f hD hsep c p
  -- Replace the denominator `D` by the true density denominator `p`.
  -- The remainder in `p = D * L + p % L` costs at most another `p`.
  have scale (k w : ℕ) (hk : k ≤ L) (hw : k * D ≤ w + D) : k * p ≤ L * w + 2 * p := calc
    k * p = k * (D * L + p % L) := congrArg (k * ·) (Nat.div_add_mod' p L).symm
    _ = (k * D) * L + k * (p % L) := by ring
    _ ≤ (w + D) * L + L * L := Nat.add_le_add (Nat.mul_le_mul_right L hw)
      (Nat.mul_le_mul hk (Nat.mod_lt p hL).le)
    _ = L * w + (D * L + L * L) := by ring
    _ ≤ L * w + (p + p) := Nat.add_le_add_left (Nat.add_le_add hDL hLL) _
    _ = L * w + 2 * p := by rw [two_mul]
  have hu : (s.card:ℝ) * p ≤ (L:ℝ) * c + 2 * p := by
    exact_mod_cast scale _ _ (by omega) hs
  have hv : (t.card:ℝ) * p ≤ (L:ℝ) * ((p-c:ℕ):ℝ) + 2 * p := by
    exact_mod_cast scale _ _ (by omega) ht
  rw [Nat.cast_sub hc] at hv
  have he : (s.card:ℝ) + t.card = L := by exact_mod_cast hsum
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  rw [Nat.count_eq_card_filter_range]
  change |(s.card:ℝ) - (L:ℝ) * ((c:ℝ)/p)| ≤ 2
  rw [abs_sub_le_iff]
  constructor <;> field_simp <;> nlinarith only [hu, hv, congrArg (· * (p:ℝ)) he]

/-- Concatenate full blocks of discrepancy at most two. The last, incomplete
block incurs an error of at most its length, since `0 ≤ θ ≤ 1`. -/
private lemma count_discrepancy_from_blocks (P : ℕ → Prop) [DecidablePred P]
    {L n : ℕ} {θ : ℝ} (hL : 0 < L) (hn : n ≤ L^2) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hblock : ∀ a : ℕ, |(Nat.count (fun j => P (a+j)) L : ℝ) - (L:ℝ)*θ| ≤ 2) :
    |(Nat.count P n : ℝ) - (n:ℝ)*θ| ≤ 3*(L:ℝ) := by
  let E (a m : ℕ) := (Nat.count (fun j => P (a+j)) m : ℝ) - (m:ℝ)*θ
  have hsplit (u v : ℕ) : |E 0 (u+v)| ≤ |E 0 u| + |E u v| := by
    simp only [E, Nat.zero_add, Nat.count_add, Nat.cast_add, add_mul, add_sub_add_comm]
    exact abs_add_le _ _
  have hfull (q : ℕ) : |E 0 (q*L)| ≤ 2*(q:ℝ) := by
    induction q with
    | zero => simp [E]
    | succ q ih =>
      rw [Nat.succ_mul]
      calc
        _ ≤ |E 0 (q*L)| + |E (q*L) L| := hsplit _ _
        _ ≤ 2*(q:ℝ) + 2 := add_le_add ih (hblock _)
        _ = _ := by push_cast; ring
  have hrem (a r : ℕ) : |E a r| ≤ (r:ℝ) := by
    have hk : (Nat.count (fun j => P (a+j)) r : ℝ) ≤ r := by exact_mod_cast Nat.count_le _
    have hk0 : (0:ℝ) ≤ Nat.count (fun j => P (a+j)) r := Nat.cast_nonneg _
    have he0 : 0 ≤ (r:ℝ)*θ := mul_nonneg (Nat.cast_nonneg _) hθ0
    have he1 : (r:ℝ)*θ ≤ r := mul_le_of_le_one_right (Nat.cast_nonneg _) hθ1
    simp only [E, abs_le]
    constructor <;> linarith only [hk, hk0, he0, he1]
  have hq : n/L ≤ L := calc
    n/L ≤ (L*L)/L := Nat.div_le_div_right (by simpa [sq] using hn)
    _ = L := Nat.mul_div_cancel _ hL
  have hq' : ((n/L:ℕ):ℝ) ≤ L := by exact_mod_cast hq
  have hr' : ((n%L:ℕ):ℝ) ≤ L := by exact_mod_cast (Nat.mod_lt n hL).le
  calc
    |(Nat.count P n : ℝ) - (n:ℝ)*θ| = |E 0 n| := by simp [E]
    _ = |E 0 (n/L*L + n%L)| := by rw [Nat.div_add_mod']
    _ ≤ |E 0 (n/L*L)| + |E (n/L*L) (n%L)| := hsplit _ _
    _ ≤ 2*((n/L:ℕ):ℝ) + ((n%L:ℕ):ℝ) := add_le_add (hfull _) (hrem _ _)
    _ ≤ 3*(L:ℝ) := by linarith only [hq', hr']

/-- The prefix count along a shifted modular grid has discrepancy at most `5 * L`
for every window of length at most `L²`, with no restriction on `x` or `a`. -/
lemma grid_discrepancy (p L x a n c : ℕ) (hL : 1 ≤ L) (hp : 2*L^2 ≤ p)
    (hn : n ≤ L^2) (hc : c ≤ p) :
    |(((Finset.range n).filter (fun j => (x + (a+j)*(p/L)) % p < c)).card : ℝ) -
      (n:ℝ)*(c:ℝ)/p| ≤ 5*(L:ℝ) := by
  have hLL : L * L ≤ p := by rw [← sq]; omega
  have hp0 : 0 < p := lt_of_lt_of_le (show 0 < L from hL) ((Nat.le_mul_of_pos_right L hL).trans hLL)
  have hp' : (0:ℝ) < p := by exact_mod_cast hp0
  apply le_trans (b := 3*(L:ℝ))
  · rw [← Nat.count_eq_card_filter_range, mul_div_assoc]
    apply count_discrepancy_from_blocks _ hL hn (by positivity) ((div_le_one hp').2 (by exact_mod_cast hc))
    intro b
    simpa only [Nat.add_assoc] using grid_block p L x (a+b) c hL hLL hc
  · linarith only [Nat.cast_nonneg (α := ℝ) L]

end Erdos66.ShiftSmooth
