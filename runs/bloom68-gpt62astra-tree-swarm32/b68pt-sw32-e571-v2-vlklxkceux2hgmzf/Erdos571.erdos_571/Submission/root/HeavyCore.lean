import Mathlib

namespace Erdos571.Heavy

open Finset

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- Number of edges of a relation between two finite sets. -/
def edges (R : A → B → Prop) [DecidableRel R] (s : Finset A) (t : Finset B) : ℕ :=
  ∑ x ∈ s, (t.filter (R x)).card

lemma edges_eq_sum_right (R : A → B → Prop) [DecidableRel R] (s : Finset A) (t : Finset B) :
    edges R s t = ∑ y ∈ t, (s.filter (fun x => R x y)).card := by
  simp only [edges, card_filter]
  exact sum_comm

lemma edges_erase_left (R : A → B → Prop) [DecidableRel R] {s : Finset A} {t : Finset B}
    {x : A} (h : x ∈ s) :
    edges R (s.erase x) t + (t.filter (R x)).card = edges R s t := by
  exact sum_erase_add _ _ h

lemma edges_erase_right (R : A → B → Prop) [DecidableRel R] {s : Finset A} {t : Finset B}
    {y : B} (h : y ∈ t) :
    edges R s (t.erase y) + (s.filter (fun x => R x y)).card = edges R s t := by
  rw [edges_eq_sum_right, edges_eq_sum_right]
  exact sum_erase_add _ _ h

/-- Peel vertices of degree below `m` until both parts have minimum degree at least `m`. -/
theorem core_of_many_edges (R : A → B → Prop) [DecidableRel R] (s : Finset A) (t : Finset B)
    (m : ℕ) (h : m * (s.card + t.card) < edges R s t) :
    ∃ s' ⊆ s, ∃ t' ⊆ t, s'.Nonempty ∧ t'.Nonempty ∧
      (∀ x ∈ s', m ≤ (t'.filter (R x)).card) ∧
      (∀ y ∈ t', m ≤ (s'.filter (fun x => R x y)).card) := by
  by_cases hL : ∀ x ∈ s, m ≤ (t.filter (R x)).card
  · by_cases hR : ∀ y ∈ t, m ≤ (s.filter (fun x => R x y)).card
    · refine ⟨s, Subset.rfl, t, Subset.rfl, ?_, ?_, hL, hR⟩ <;>
        by_contra! hh <;> simp_all [edges]
    · push Not at hR
      obtain ⟨y, hy, dy⟩ := hR
      have he := edges_erase_right R (s := s) hy
      have hc := card_erase_add_one hy
      have hh : m * (s.card + (t.erase y).card) < edges R s (t.erase y) := by
        rw [← hc] at h
        rw [show s.card + ((t.erase y).card + 1) = (s.card + (t.erase y).card) + 1 by omega,
          Nat.mul_succ] at h
        omega
      obtain ⟨s', hs', t', ht', H⟩ := core_of_many_edges R s (t.erase y) m hh
      exact ⟨s', hs', t', ht'.trans (erase_subset _ _), H⟩
  · push Not at hL
    obtain ⟨x, hx, dx⟩ := hL
    have he := edges_erase_left R (t := t) hx
    have hc := card_erase_add_one hx
    have hh : m * ((s.erase x).card + t.card) < edges R (s.erase x) t := by
      rw [← hc] at h
      rw [show ((s.erase x).card + 1) + t.card = ((s.erase x).card + t.card) + 1 by omega,
        Nat.mul_succ] at h
      omega
    obtain ⟨s', hs', t', ht', H⟩ := core_of_many_edges R (s.erase x) t m hh
    exact ⟨s', hs'.trans (erase_subset _ _), t', ht', H⟩
termination_by s.card + t.card

/-- The weighted penultimate-vertex counting lemma. The large weighted sum forces a nonempty
bipartite subgraph of minimum degree `m`, even if the right set is very large. -/
theorem core_of_weighted (R : A → B → Prop) [DecidableRel R] (s : Finset A) (t : Finset B)
    (U : B → ℕ) (cap m : ℕ) (hcap : ∀ z ∈ t, U z ≤ cap)
    (hmany : 2 * m * ((∑ z ∈ t, U z) + cap * s.card) <
      ∑ z ∈ t, U z * (s.filter (fun x => R x z)).card) :
    ∃ s' ⊆ s, ∃ t' ⊆ t, s'.Nonempty ∧ t'.Nonempty ∧
      (∀ x ∈ s', m ≤ (t'.filter (R x)).card) ∧
      (∀ y ∈ t', m ≤ (s'.filter (fun x => R x y)).card) := by
  let d : B → ℕ := fun z => (s.filter (fun x => R x z)).card
  let Z := t.filter (fun z => 2 * m ≤ d z)
  let E := edges R s Z
  have hE : E = ∑ z ∈ Z, d z := edges_eq_sum_right _ _ _
  have hsplit : ∑ z ∈ t, U z * d z ≤ 2 * m * (∑ z ∈ t, U z) + cap * E := by
    rw [hE, mul_sum, mul_sum]
    dsimp only [Z]
    rw [sum_filter]
    rw [← Finset.sum_add_distrib]
    apply sum_le_sum
    intro z hz
    split
    next h => exact (Nat.mul_le_mul_right (d z) (hcap z hz)).trans (by omega)
    next h => simp; nlinarith [Nat.mul_le_mul_left (U z) (Nat.le_of_lt (lt_of_not_ge h))]
  have hEs : 2 * m * s.card < E := by
    by_contra! hc
    have := Nat.mul_le_mul_left cap hc
    dsimp only [d] at hsplit
    nlinarith
  have hEZ : 2 * m * Z.card ≤ E := by
    rw [hE]
    calc 2 * m * Z.card = ∑ _ ∈ Z, 2 * m := by simp [Nat.mul_comm]
         _ ≤ ∑ z ∈ Z, d z := by apply sum_le_sum; exact fun z hz => (mem_filter.mp hz).2
  have hcore : m * (s.card + Z.card) < E := by nlinarith
  obtain ⟨s', hs', Z', hZ', H⟩ := core_of_many_edges R s Z m hcore
  exact ⟨s', hs', Z', hZ'.trans (filter_subset _ _), H⟩

/-- Repeated averaging in a dense relation; the right set shrinks by at most a factor `q` at
any iteration. The term `q*h` allows us to select distinct vertices on the left. -/
theorem extract_common (Arel : A → B → Prop) [DecidableRel Arel] (X : Finset A) (Y : Finset B)
    (q h : ℕ) (hY : Y.Nonempty) (hq : 0 < q)
    (hdeg : ∀ y ∈ Y, X.card + q * h ≤ q * (X.filter (fun x => Arel x y)).card) :
    ∃ P ⊆ X, P.card = h ∧ ∃ S ⊆ Y, S.Nonempty ∧ Y.card ≤ q^h * S.card ∧
      ∀ x ∈ P, ∀ y ∈ S, Arel x y := by
  induction h generalizing X Y with
  | zero => exact ⟨∅, empty_subset _, by simp, Y, Subset.rfl, hY, by simp, by simp⟩
  | succ h ih =>
    have hX : X.Nonempty := by
      rcases hY with ⟨y, hy⟩
      have := hdeg y hy
      by_contra! he
      rw [he] at this
      simp [Nat.mul_succ] at this
      omega
    obtain ⟨x, hx, hmax⟩ := X.exists_max_image (fun x => (Y.filter (Arel x)).card) hX
    let Y' := Y.filter (Arel x)
    have hstep : Y.card ≤ q * Y'.card := by
      have hs₁ : X.card * Y.card ≤ q * edges Arel X Y := by
        rw [edges_eq_sum_right, mul_sum]
        calc X.card * Y.card = ∑ _ ∈ Y, X.card := by simp [Nat.mul_comm]
             _ ≤ _ := sum_le_sum fun y hy => (Nat.le_add_right _ _).trans (hdeg y hy)
      have hs₂ : edges Arel X Y ≤ X.card * Y'.card := by
        calc _ ≤ ∑ _ ∈ X, Y'.card := sum_le_sum fun a ha => hmax a ha
             _ = _ := by simp
      have hxpos := card_pos.mpr hX
      exact Nat.le_of_mul_le_mul_left (le_trans hs₁ <| by
        calc _ ≤ q * (X.card * Y'.card) := Nat.mul_le_mul_left q hs₂
             _ = _ := by ring) hxpos
    have hY' : Y'.Nonempty := by
      by_contra! he
      rw [he] at hstep
      simp at hstep
      exact hY.ne_empty hstep
    have hd' : ∀ y ∈ Y', (X.erase x).card + q*h ≤ q*((X.erase x).filter (fun a => Arel a y)).card := by
      intro y hy
      have ha := (mem_filter.mp hy).2
      have hc := hdeg y (mem_filter.mp hy).1
      have hxc := card_erase_add_one hx
      have hxc' := card_erase_add_one (s := X.filter (fun a => Arel a y)) (mem_filter.mpr ⟨hx, ha⟩)
      rw [filter_erase]
      rw [Nat.mul_succ, ← hxc', Nat.mul_succ] at hc
      omega
    obtain ⟨P, hP, hcP, S, hS, hnS, hcS, hPS⟩ := ih (X.erase x) Y' hY' hd'
    have hxP : x ∉ P := fun h => (notMem_erase _ _) (hP h)
    refine ⟨insert x P, insert_subset hx (hP.trans (erase_subset _ _)), by simp [hxP, hcP],
      S, hS.trans (filter_subset _ _), hnS, ?_, ?_⟩
    · exact hstep.trans (le_trans (Nat.mul_le_mul_left q hcS) (by simp [pow_succ, mul_left_comm, mul_comm]))
    · intro a ha y hy
      rcases mem_insert.mp ha with rfl | h
      · exact (mem_filter.mp (hS hy)).2
      · exact hPS a h y hy

/-- Delete low-degree right vertices before extracting a complete pair of subsets. Useful when
`d` bounds below the host minimum degree, `Y.card` is of order `u`, and the left set is of
order `d`. All constants are integer factors, so no floor/rounding errors enter the estimates. -/
theorem dense_complete (R : A → B → Prop) [DecidableRel R] (X : Finset A) (Y : Finset B)
    (d u C Kx Ky h : ℕ) (hu : 0 < u) (hC : 0 < C) (hKx : 0 < Kx) (hKy : 0 < Ky)
    (hX : X.card ≤ Kx*d) (hY : Y.card ≤ Ky*u) (hedges : d*u ≤ C * edges R X Y)
    (hlarge : (4*C*Ky)*(h+1) ≤ d) :
    ∃ P ⊆ X, P.card = h ∧ ∃ S ⊆ Y, S.Nonempty ∧
      u ≤ (2*C*Kx)*(4*C*Ky*Kx)^h*S.card ∧
      (∀ y ∈ S, d ≤ (2*C*Ky)*(X.filter (fun x => R x y)).card) ∧
      (∀ x ∈ P, ∀ y ∈ S, R x y) := by
  let deg : B → ℕ := fun y => (X.filter (fun x => R x y)).card
  let den := 2 * C * Ky
  let q := 4 * C * Ky * Kx
  let Y' := Y.filter (fun y => d ≤ den * deg y)
  have hd : 0 < d := lt_of_lt_of_le (by positivity) hlarge
  have hb : 2*C * edges R X Y ≤ u*d + 2*C*X.card*Y'.card := by
    have hs : 2*C*Ky * edges R X Y ≤ Y.card*d + (2*C*Ky * X.card)*Y'.card := by
      rw [edges_eq_sum_right, mul_sum]
      calc ∑ i ∈ Y, 2*C*Ky * deg i ≤ ∑ i ∈ Y, (d + if d ≤ den * deg i then (2*C*Ky*X.card) else 0) := by
             apply sum_le_sum; intro y hy
             split
             next h => have hz := Nat.mul_le_mul_left (2*C*Ky) (card_filter_le X (fun x => R x y)); dsimp only [deg]; omega
             next h => dsimp only [den] at h; omega
           _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [Y', Nat.mul_comm]
    have hs' : Ky * (2*C * edges R X Y) ≤ Ky*(u*d + 2*C*X.card*Y'.card) := by
      calc _ = 2*C*Ky * edges R X Y := by ring
           _ ≤ _ := hs
           _ ≤ Ky*u*d + (2*C*Ky * X.card)*Y'.card := by gcongr
           _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hs' hKy
  have hcard : u ≤ 2*C*Kx * Y'.card := by
    have hs := Nat.mul_le_mul_right (2*C*Y'.card) hX
    have : d*u ≤ d*(2*C*Kx * Y'.card) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hd
  have hn : Y'.Nonempty := by by_contra! he; rw [he] at hcard; simp at hcard; omega
  have high : ∀ y ∈ Y', d ≤ den*deg y := fun y hy => (mem_filter.mp hy).2
  have hdeg : ∀ y ∈ Y', X.card + q*h ≤ q * deg y := by
    intro y hy
    have h1 := high y hy
    have h2 := Nat.mul_le_mul_left Kx h1
    have h3 := Nat.mul_le_mul_left Kx hlarge
    dsimp only [q, den] at *
    nlinarith
  obtain ⟨P, hP, hcP, S, hS, hnS, hcS, hal⟩ := extract_common R X Y' q h hn (by dsimp only [q]; positivity) hdeg
  refine ⟨P, hP, hcP, S, hS.trans (filter_subset _ _), hnS, ?_, fun y hy => high y (hS hy), hal⟩
  calc u ≤ 2*C*Kx*Y'.card := hcard
       _ ≤ 2*C*Kx*(q^h * S.card) := Nat.mul_le_mul_left _ hcS
       _ = _ := by dsimp only [q]; ring

/-- Dense admissible pairs are heavy, so they contribute many prefixes ending at each penultimate
vertex. This lemma packages all numerical steps from the giant weighted sum to a min-degree
subgraph, while keeping the left branch vertices `P` which must see every leaf in `s`. -/
theorem heavy_interface {V : Type*} [DecidableEq V]
    (Arel Gre : V → V → Prop) [DecidableRel Arel] [DecidableRel Gre]
    (X Y t : Finset V) (U : V → ℕ) (d u C Kx Ky Kt B0 f h m : ℕ)
    (hd : (4*C*Ky)*(h+1) ≤ d) (hu : 0 < u) (hC : 0 < C) (hKx : 0 < Kx) (hKy : 0 < Ky)
    (hX : X.card ≤ Kx*d) (hY : Y.card ≤ Ky*u) (hedges : d*u ≤ C*edges Arel X Y)
    (hcap : ∀ z ∈ t, U z ≤ B0*d) (hsum : (∑ z ∈ t, U z) ≤ Kt*d*u)
    (hpairs : ∀ s ⊆ Y, f*edges Arel X s ≤ ∑ z ∈ t, U z * (s.filter (fun y => Gre y z)).card)
    (hf : 2*m*(2*C*Ky)*(Kt*((2*C*Kx)*(4*C*Ky*Kx)^h) + B0) < f) :
    ∃ P ⊆ X, P.card = h ∧ ∃ s ⊆ Y, ∃ t' ⊆ t, s.Nonempty ∧ t'.Nonempty ∧
      (∀ x ∈ P, ∀ y ∈ s, Arel x y) ∧
      (∀ y ∈ s, m ≤ (t'.filter (Gre y)).card) ∧
      (∀ z ∈ t', m ≤ (s.filter (fun y => Gre y z)).card) := by
  obtain ⟨P, hP, hcP, S, hS, hnS, hcS, hdeg, hadj⟩ := dense_complete Arel X Y d u C Kx Ky h hu hC hKx hKy hX hY hedges hd
  let a := 2*C*Ky
  let b := (2*C*Kx)*(4*C*Ky*Kx)^h
  have hdS : d * S.card ≤ a * edges Arel X S := by
    rw [edges_eq_sum_right, mul_sum]
    calc d*S.card = ∑ _ ∈ S, d := by simp [Nat.mul_comm]
         _ ≤ _ := sum_le_sum hdeg
  have hsum' : (∑ z ∈ t, U z) + B0*d*S.card ≤ (Kt*b + B0)*(d*S.card) := by
    have hs := Nat.mul_le_mul_left (Kt*d) hcS
    dsimp only [b]
    nlinarith
  have hpos : 0 < edges Arel X S := by
    have : 0 < d * S.card := mul_pos (lt_of_lt_of_le (by positivity) hd) (card_pos.mpr hnS)
    by_contra! he
    have h0 : edges Arel X S = 0 := Nat.eq_zero_of_le_zero he
    rw [h0, Nat.mul_zero] at hdS
    omega
  have hh : 2*m*((∑ z ∈ t, U z) + (B0*d)*S.card) < ∑ z ∈ t, U z * (S.filter (fun y => Gre y z)).card := by
    calc _ ≤ (2*m*(Kt*b + B0))*(d*S.card) := by rw [Nat.mul_assoc (2*m) (Kt*b+B0)]; exact Nat.mul_le_mul_left (2*m) hsum'
         _ ≤ (2*m*(Kt*b + B0))*(a*edges Arel X S) := Nat.mul_le_mul_left _ hdS
         _ = (2*m*a*(Kt*b+B0)) * edges Arel X S := by ring
         _ < f*edges Arel X S := Nat.mul_lt_mul_of_pos_right hf hpos
         _ ≤ _ := hpairs S hS
  obtain ⟨s, hs', t', ht', hn, hnt, hL, hR⟩ := core_of_weighted Gre S t U (B0*d) m hcap hh
  exact ⟨P, hP, hcP, s, hs'.trans hS, t', ht', hn, hnt, fun x hx y hy => hadj x hx y (hs' hy), hL, hR⟩

end Erdos571.Heavy
