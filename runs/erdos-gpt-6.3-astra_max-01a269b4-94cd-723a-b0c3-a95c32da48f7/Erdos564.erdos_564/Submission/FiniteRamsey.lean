import FormalConjecturesUtil

/-!
# Finite Ramsey reductions for triples

The Erdős–Rado canonical sequence argument supplies a witness for the infimum in
`hypergraphRamsey 3 n`. We then express the double exponential conjecture and its
negation as finite colouring problems, without real powers or filters.
-/

namespace Erdos564

open Combinatorics Real Filter

/-- Every triple colouring of `m` vertices has a monochromatic set of size `n`. -/
def Good (m n : ℕ) : Prop :=
  ∀ c : Finset (Fin m) → Bool, ∃ S : Finset (Fin m), S.card = n ∧
    ∃ b : Bool, ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → c e = b

theorem Good.mono {m m' n n' : ℕ} (h : Good m n) (hm : m ≤ m') (hn : n' ≤ n) :
    Good m' n' := by
  intro c
  let f := Fin.castLEEmb hm
  obtain ⟨S, hS, b, hb⟩ := h (fun e => c (e.map f))
  obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq (hn.trans_eq hS.symm)
  refine ⟨T.map f, by rw [Finset.card_map, hc], b, ?_⟩
  intro e he h3
  obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.mp he
  rw [Finset.card_map] at h3
  exact hb u (hu.trans hT) h3

section Canonical

variable {α : Type} [DecidableEq α]

/-- A set of selected vertices and a reservoir. Each triple of selected vertices
has the same colour as a pair it contains, and adding a reservoir vertex to any
selected pair gives a triple of the colour of that pair. -/
private structure Canonical (c d : Finset α → Bool) (S R : Finset α) : Prop where
  fresh : ∀ x ∈ R, x ∉ S
  inside : ∀ e ⊆ S, e.card = 3 → ∃ p ⊆ e, p.card = 2 ∧ c e = d p
  outside : ∀ p ⊆ S, p.card = 2 → ∀ x ∈ R, c (insert x p) = d p

private theorem canonical_step {c d : Finset α → Bool} {S R : Finset α}
    (h : Canonical c d S R) {l : ℕ} (hl : 2 ^ S.card * l < R.card) :
    ∃ S' R' d', S'.card = S.card + 1 ∧ l ≤ R'.card ∧ Canonical c d' S' R' := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hl)
  have hvS := h.fresh v hv
  let f : α → (↥S → Bool) := fun x u => c {x, v, u.val}
  have hsize : (Finset.univ : Finset (↥S → Bool)).card * l ≤ (R.erase v).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      Finset.card_erase_of_mem hv]
    omega
  obtain ⟨g, -, hg⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := f) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty hsize
  let R' := (R.erase v).filter (fun x => f x = g)
  let d' : Finset α → Bool := fun p =>
    if v ∈ p then if hp : ∃ u : ↥S, p = {v, u.val} then g hp.choose else false
    else d p
  refine ⟨insert v S, R', d', Finset.card_insert_of_notMem hvS, hg, ?_⟩
  have hR' (x : α) (hx : x ∈ R') : (x ≠ v ∧ x ∈ R) ∧ f x = g := by
    simpa [R'] using hx
  constructor
  · intro x hx
    obtain ⟨⟨hxv, hxR⟩, -⟩ := hR' x hx
    simp [hxv, h.fresh x hxR]
  · intro e he h3
    by_cases hv' : v ∈ e
    · have hsub : e.erase v ⊆ S := by
        intro x hx
        obtain ⟨hne, hxe⟩ := Finset.mem_erase.mp hx
        exact (Finset.mem_insert.mp (he hxe)).resolve_left hne
      have h2 : (e.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv', h3]
      refine ⟨e.erase v, Finset.erase_subset _ _, h2, ?_⟩
      have hh := h.outside _ hsub h2 v hv
      rw [Finset.insert_erase hv'] at hh
      simpa [d'] using hh
    · have hsub : e ⊆ S := by
        intro x hx
        exact (Finset.mem_insert.mp (he hx)).resolve_left (by rintro rfl; contradiction)
      obtain ⟨p, hp, h2, hcp⟩ := h.inside e hsub h3
      refine ⟨p, hp, h2, ?_⟩
      simpa [d', show v ∉ p from fun h => hv' (hp h)] using hcp
  · intro p hp h2 x hx
    obtain ⟨⟨-, hxR⟩, hfx⟩ := hR' x hx
    by_cases hv' : v ∈ p
    · have hex : ∃ u : ↥S, p = {v, u.val} := by
        have h1 : (p.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv', h2]
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        have hum : u ∈ p.erase v := by rw [hu]; exact Finset.mem_singleton_self _
        obtain ⟨huv, hup⟩ := Finset.mem_erase.mp hum
        refine ⟨⟨u, (Finset.mem_insert.mp (hp hup)).resolve_left huv⟩, ?_⟩
        exact (Finset.insert_erase hv').symm.trans (congrArg (insert v) hu)
      simp only [d', if_pos hv', dif_pos hex]
      exact (congrArg (fun q => c (insert x q)) hex.choose_spec).trans (congrFun hfx _)
    · have hsub : p ⊆ S := by
        intro y hy
        exact (Finset.mem_insert.mp (hp hy)).resolve_left (by rintro rfl; contradiction)
      simpa [d', hv'] using h.outside p hsub h2 x hxR

private theorem canonical_aux {m : ℕ} (A : Finset α) (c : Finset α → Bool)
    (hA : (2 ^ m + 1) ^ m ≤ A.card) (k : ℕ) (hk : k ≤ m) :
    ∃ S R d, S.card = k ∧ (2 ^ m + 1) ^ (m - k) ≤ R.card ∧ Canonical c d S R := by
  induction k with
  | zero =>
    refine ⟨∅, A, fun _ => false, rfl, hA, ?_⟩
    constructor
    · simp
    · intro e he
      simp [Finset.subset_empty.mp he]
    · intro p hp
      simp [Finset.subset_empty.mp hp]
  | succ k ih =>
    obtain ⟨S, R, d, hS, hR, h⟩ := ih (by omega)
    have he : 2 ^ S.card * (2 ^ m + 1) ^ (m - (k + 1)) < R.card := by
      apply lt_of_lt_of_le _ hR
      conv_rhs => rw [show m - k = m - (k + 1) + 1 by omega, pow_succ']
      apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
      rw [hS]
      exact Nat.lt_succ_of_le (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨S', R', d', hS', hR', h'⟩ := canonical_step h he
    exact ⟨S', R', d', by omega, hR', h'⟩

end Canonical

/-- Explicit Erdős–Rado upper bound. -/
theorem good_classical (n : ℕ) : Good ((2 ^ (4 ^ n) + 1) ^ (4 ^ n)) n := by
  intro c
  obtain ⟨S, R, d, hS, -, h⟩ := canonical_aux Finset.univ c
    (m := 4 ^ n) (by rw [Finset.card_univ, Fintype.card_fin]) _ le_rfl
  have hs : (n + n).choose n ≤ S.card := by
    rw [hS, ← two_mul]
    exact Nat.centralBinom_le_four_pow _
  have hmono (b : Bool) (T : Finset _) (hT : T ⊆ S)
      (hb : ∀ e ⊆ T, e.card = 2 → d e = b) :
      ∀ e ⊆ T, e.card = 3 → c e = b := by
    intro e he h3
    obtain ⟨p, hp, h2, hc⟩ := h.inside _ (he.trans hT) h3
    exact hc.trans (hb p (hp.trans he) h2)
  rcases Diagonal.hasRamseyProperty_choose n n d S hs with
    ⟨T, ht, he, hb⟩ | ⟨T, ht, he, hb⟩
  · exact ⟨T, he, false, hmono _ T ht hb⟩
  · exact ⟨T, he, true, hmono _ T ht hb⟩

theorem good_iff {m n : ℕ} : Good m n ↔ hypergraphRamsey 3 n ≤ m := by
  have hn : {k | Good k n}.Nonempty := ⟨_, good_classical n⟩
  exact ⟨fun h => Nat.sInf_le (s := {k | Good k n}) h,
    fun h => Good.mono (Nat.sInf_mem hn) h le_rfl⟩

theorem bad_iff {m n : ℕ} : (∃ c : Finset (Fin m) → Bool, ∀ S : Finset (Fin m),
    S.card = n → ∀ b : Bool, ∃ e ⊆ S, e.card = 3 ∧ c e ≠ b) ↔ m < hypergraphRamsey 3 n := by
  rw [← not_le, ← good_iff]
  unfold Good
  push Not
  rfl

/-- A natural-number formulation. A single multiplicative constant controls the
monochromatic set size for a bad colouring at each doubly exponential size. -/
theorem finite_iff :
    (∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (2 : ℝ) ^ (c * n) ≤ hypergraphRamsey 3 n) ↔
    ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ, 0 < k → ¬ Good (2 ^ 2 ^ k) (d * k) := by
  constructor
  · rintro ⟨c, hc, he⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp he
    obtain ⟨s, hs⟩ := exists_nat_gt (1 / c)
    let d := s + N + 1
    have hd : 1 < c * d := by
      have hsd : (s : ℝ) ≤ d := by exact_mod_cast (show s ≤ d by unfold d; omega)
      rw [mul_comm]
      exact (div_lt_iff₀ hc).mp (hs.trans_le hsd)
    refine ⟨d, by unfold d; omega, ?_⟩
    intro k hk
    have hdk : N ≤ d * k := (show N ≤ d by unfold d; omega).trans (Nat.le_mul_of_pos_right _ hk)
    rw [good_iff, not_le]
    have hlt : (k : ℝ) < c * ↑(d * k) := by
      rw [Nat.cast_mul, ← mul_assoc]
      exact lt_mul_of_one_lt_left (by exact_mod_cast hk) hd
    have h : (↑(2 ^ 2 ^ k : ℕ) : ℝ) < ↑(hypergraphRamsey 3 (d * k)) := by
      apply lt_of_lt_of_le _ (hN _ hdk)
      have h2 : (1 : ℝ) < 2 := by norm_num
      have h' := Real.rpow_lt_rpow_of_exponent_lt h2
        (Real.rpow_lt_rpow_of_exponent_lt h2 hlt)
      rw [Real.rpow_natCast, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow,
        Real.rpow_natCast] at h'
      exact_mod_cast h'
    exact_mod_cast h
  · rintro ⟨d, hd, hh⟩
    have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
    refine ⟨(2 * d : ℝ)⁻¹, by positivity, eventually_atTop.mpr ⟨d, ?_⟩⟩
    intro n hn
    let k := n / d
    have hk : 1 ≤ k := (Nat.le_div_iff_mul_le hd).2 (by simpa using hn)
    have hdk : d * k ≤ n := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
    have hnk : n ≤ 2 * d * k := by
      have he : n % d + d * k = n := Nat.mod_add_div n d
      have hp : d ≤ d * k := Nat.le_mul_of_pos_right _ hk
      have hm := Nat.mod_lt n hd
      rw [mul_assoc]
      omega
    have hl : (2 * d : ℝ)⁻¹ * n ≤ (k : ℝ) := by
      apply (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 * d)).2
      exact_mod_cast hnk
    have hb : 2 ^ 2 ^ k < hypergraphRamsey 3 n := by
      rw [← not_le, ← good_iff]
      exact fun h => hh k hk (h.mono le_rfl hdk)
    have h2 : (1 : ℝ) ≤ 2 := by norm_num
    apply le_trans (Real.rpow_le_rpow_of_exponent_le h2 (Real.rpow_le_rpow_of_exponent_le h2 hl))
    rw [Real.rpow_natCast, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow,
      Real.rpow_natCast]
    exact_mod_cast hb.le

/-- Equivalently, disproof only requires a single finite upper bound for each `d`. -/
theorem finite_neg_iff :
    (¬ ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (2 : ℝ) ^ (c * n) ≤ hypergraphRamsey 3 n) ↔
    ∀ d : ℕ, 0 < d → ∃ k : ℕ, 0 < k ∧ Good (2 ^ 2 ^ k) (d * k) := by
  rw [finite_iff]
  push Not
  rfl

end Erdos564
