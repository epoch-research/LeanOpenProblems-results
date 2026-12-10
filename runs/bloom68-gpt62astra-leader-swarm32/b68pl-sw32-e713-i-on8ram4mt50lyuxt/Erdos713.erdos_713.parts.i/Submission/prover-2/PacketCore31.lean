import FormalConjecturesUtil

/-! A finite counting lemma for pendant-pair scaffolds. In a bipartite relation R,
we count triples of internal vertices of a doubled-first-turn 3-path. -/
namespace Erdos713.PacketCore
open Finset
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Neighbors of a vertex on the left. -/
def N (R : X → Y → Prop) (x : X) : Finset Y := univ.filter (R x)
/-- Neighbors of a vertex on the right. -/
def P (R : X → Y → Prop) (y : Y) : Finset X := univ.filter (fun x ↦ R x y)
@[simp] theorem mem_N {R : X → Y → Prop} {x : X} {y : Y} : y ∈ N R x ↔ R x y := by simp [N]
@[simp] theorem mem_P {R : X → Y → Prop} {x : X} {y : Y} : x ∈ P R y ↔ R x y := by simp [P]

variable (R : X → Y → Prop)
/-- The common-neighbor sets of pairs of left/right vertices. -/
def cnX (x p : X) : Finset Y := N R x ∩ N R p
def cnY (u l : Y) : Finset X := P R u ∩ P R l
@[simp] theorem mem_cnX {x p : X} {u : Y} : u ∈ cnX R x p ↔ R x u ∧ R p u := by simp [cnX]
@[simp] theorem mem_cnY {u l : Y} {p : X} : p ∈ cnY R u l ↔ R p u ∧ R p l := by simp [cnY]

/-- `Route R k x l` means that the packet may avoid arbitrary left and right sets
of at most `k` internal blockers. `p`, `u`, `v` are its three internal vertices,
and differ from the respective endpoints. -/
def Route (k : ℕ) (x : X) (l : Y) : Prop :=
  ∀ (A : Finset X) (B : Finset Y), A.card ≤ k → B.card ≤ k →
    ∃ (p : X) (u v : Y), p ∉ A ∧ u ∉ B ∧ v ∉ B ∧ p ≠ x ∧ u ≠ l ∧ v ≠ l ∧ u ≠ v ∧
      R x u ∧ R x v ∧ R p u ∧ R p v ∧ R p l

/-- Clean first-turn choices of `u` at `x-u-p-l`. -/
def turns (z : ℕ) (x p : X) (l : Y) : Finset Y :=
  (cnX R x p).filter (fun u ↦ u ≠ l ∧ (cnY R u l).card ≤ z)
@[simp] theorem mem_turns {z : ℕ} {x p : X} {l u : Y} :
    u ∈ turns R z x p l ↔ (R x u ∧ R p u) ∧ u ≠ l ∧ (cnY R u l).card ≤ z := by simp [turns]
/-- Eligible pivots with at least two clean first turns. -/
def pivots (z : ℕ) (x : X) (l : Y) : Finset X :=
  (P R l).filter (fun p ↦ p ≠ x ∧ (cnX R x p).card ≤ z ∧ 2 ≤ (turns R z x p l).card)
@[simp] theorem mem_pivots {z : ℕ} {x p : X} {l : Y} :
    p ∈ pivots R z x l ↔ R p l ∧ p ≠ x ∧ (cnX R x p).card ≤ z ∧ 2 ≤ (turns R z x p l).card := by simp [pivots]
/-- Number of clean walks with doubled turn available, before imposing blockers. -/
def mass (z : ℕ) (x : X) (l : Y) : ℕ := ∑ p ∈ pivots R z x l, (turns R z x p l).card

private theorem sum_card_swap {α β : Type*} (S : Finset α) (T : Finset β) (f : α → β → Prop) :
    (∑ a ∈ S, (T.filter (f a)).card) = ∑ b ∈ T, (S.filter (fun a ↦ f a b)).card := by
  classical
  simp only [card_filter]
  rw [sum_comm]

private theorem sum_card_turns_inter (z : ℕ) (x : X) (l : Y) (B : Finset Y) :
    (∑ p ∈ pivots R z x l, (turns R z x p l ∩ B).card) ≤ B.card * z := by
  calc
    _ = ∑ p ∈ pivots R z x l, (B.filter (fun u ↦ u ∈ turns R z x p l)).card := by
      congr 1
      ext p
      simp only [filter_mem_eq_inter, inter_comm]
    _ = ∑ u ∈ B, ((pivots R z x l).filter (fun p ↦ u ∈ turns R z x p l)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ B, z := by
      refine sum_le_sum fun u _ ↦ ?_
      by_cases h : (cnY R u l).card ≤ z
      · refine (card_le_card ?_).trans h
        intro p hp
        rcases mem_filter.mp hp with ⟨hp, hu⟩
        exact (mem_cnY R).mpr ⟨((mem_turns R).mp hu).1.2, ((mem_pivots R).mp hp).1⟩
      · simp [turns, h]
    _ = _ := by simp

/-- A pair of endpoints that cannot route around blockers has few eligible walks. -/
theorem mass_le_of_not_route {z k : ℕ} {x : X} {l : Y} (h : ¬ Route R k x l) :
    mass R z x l ≤ 3 * k * z := by
  classical
  simp only [Route, not_forall] at h
  obtain ⟨A, B, hAk, hBk, h⟩ := h
  have hsup (p : X) (hp : p ∈ pivots R z x l) :
      (turns R z x p l).card ≤ (if p ∈ A then z else 0) + 2 * (turns R z x p l ∩ B).card := by
    obtain ⟨hpl, hpx, hsmall, htwo⟩ := (mem_pivots R).mp hp
    by_cases hA : p ∈ A
    · rw [if_pos hA]
      exact (card_filter_le ..).trans (hsmall.trans (Nat.le_add_right ..))
    · simp only [if_neg hA, zero_add]
      have hcuts : (turns R z x p l \ B).card ≤ 1 := by
        by_contra! hbig
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hbig
        obtain ⟨hu, huB⟩ := mem_sdiff.mp hu
        obtain ⟨hv, hvB⟩ := mem_sdiff.mp hv
        obtain ⟨⟨hxu, hpu⟩, hul, -⟩ := (mem_turns R).mp hu
        obtain ⟨⟨hxv, hpv⟩, hvl, -⟩ := (mem_turns R).mp hv
        exact h ⟨p, u, v, hA, huB, hvB, hpx, hul, hvl, huv, hxu, hxv, hpu, hpv, hpl⟩
      have hh := card_sdiff_add_card_inter (turns R z x p l) B
      omega
  calc
    _ ≤ ∑ p ∈ pivots R z x l, ((if p ∈ A then z else 0) + 2 * (turns R z x p l ∩ B).card) :=
      sum_le_sum hsup
    _ = (∑ p ∈ pivots R z x l with p ∈ A, z) + 2 * ∑ p ∈ pivots R z x l, (turns R z x p l ∩ B).card := by
      rw [sum_add_distrib, sum_filter, mul_sum]
    _ ≤ k * z + 2 * (k * z) := by
      simp only [sum_const, smul_eq_mul]
      have hA : ((pivots R z x l).filter (· ∈ A)).card ≤ k :=
        (card_le_card fun p hp ↦ (mem_filter.mp hp).2).trans hAk
      gcongr
      exact (sum_card_turns_inter R z x l B).trans (Nat.mul_le_mul_right _ hBk)
    _ = _ := by ring

/-- Count incidences in a subrectangle, with both endpoint restrictions. -/
def links (S : Finset X) (T : Finset Y) : ℕ := ∑ p ∈ S, (T ∩ N R p).card

theorem links_swap (S : Finset X) (T : Finset Y) : links R S T = ∑ u ∈ T, (P R u ∩ S).card := by
  unfold links
  have h₁ (p : X) : T ∩ N R p = T.filter (R p) := by ext; simp
  have h₂ (u : Y) : P R u ∩ S = S.filter (fun p ↦ R p u) := by ext; simp [and_comm]
  simp only [h₁, h₂, card_filter]
  rw [sum_comm]

private theorem sum_over_neighbors (f : Y → X → ℕ) :
    (∑ l : Y, ∑ p ∈ P R l, f l p) = ∑ p : X, ∑ l ∈ N R p, f l p := by
  simp only [P, N, sum_filter]
  rw [sum_comm]

theorem min_paths {d : ℕ} (hmin : ∀ p, d ≤ (N R p).card) (hmin' : ∀ u, d ≤ (P R u).card) (x : X) :
    d ^ 3 ≤ ∑ l : Y, links R (P R l) (N R x) := by
  have hs : (∑ p : X, (cnX R x p).card) = ∑ u ∈ N R x, (P R u).card := by
    simpa [links, cnX] using links_swap R univ (N R x)
  have htot : ∑ l : Y, links R (P R l) (N R x) = ∑ p : X, (N R p).card * (cnX R x p).card := by
    unfold links
    rw [sum_over_neighbors]
    simp [cnX]
  rw [htot]
  calc
    _ = d * (d * d) := by ring
    _ ≤ d * ((N R x).card * d) := by gcongr; exact hmin x
    _ ≤ d * ∑ u ∈ N R x, (P R u).card := by
      gcongr
      simpa using (sum_le_sum (s := N R x) (fun u (_ : u ∈ N R x) ↦ hmin' u))
    _ = ∑ p : X, d * (cnX R x p).card := by rw [← hs, mul_sum]
    _ ≤ _ := by gcongr; exact hmin _

/-- Include the diagonal among the exceptional other endpoints at a turn. -/
def badX (z : ℕ) (x : X) : Finset X := insert x (univ.filter (fun p ↦ z < (cnX R x p).card))
def badY (z : ℕ) (u : Y) : Finset Y := insert u (univ.filter (fun l ↦ z < (cnY R u l).card))
@[simp] theorem mem_badX {z : ℕ} {x p : X} : p ∈ badX R z x ↔ p = x ∨ z < (cnX R x p).card := by simp [badX]
@[simp] theorem mem_badY {z : ℕ} {u l : Y} : l ∈ badY R z u ↔ l = u ∨ z < (cnY R u l).card := by simp [badY]

private theorem per_terminal {d z : ℕ} (hmax : ∀ p, (N R p).card ≤ d) (x : X) (l : Y) :
    links R (P R l) (N R x) ≤ mass R z x l + (P R l).card + (P R l ∩ badX R z x).card * d +
      ∑ u ∈ N R x with l ∈ badY R z u, (cnY R u l).card := by
  classical
  have hsplit (p : X) : (N R x ∩ N R p).card = (turns R z x p l).card +
      (((N R x).filter (fun u ↦ l ∈ badY R z u)) ∩ N R p).card := by
    have h₁ : (cnX R x p).filter (fun u ↦ ¬ (l ∈ badY R z u)) = turns R z x p l := by
      ext u
      simp [ne_comm]
    have h₂ : (cnX R x p).filter (fun u ↦ l ∈ badY R z u) =
        ((N R x).filter (fun u ↦ l ∈ badY R z u)) ∩ N R p := by
      ext u; simp; tauto
    have h := card_filter_add_card_filter_not (s := cnX R x p) (fun u ↦ l ∈ badY R z u)
    rw [h₁, h₂, Nat.add_comm] at h
    exact h.symm
  have hpiv (p : X) (hp : p ∈ P R l) : (turns R z x p l).card ≤
      (if p ∈ pivots R z x l then (turns R z x p l).card else 0) + 1 + (if p ∈ badX R z x then d else 0) := by
    by_cases h : p ∈ pivots R z x l
    · simp only [if_pos h]; omega
    · by_cases h' : p ∈ badX R z x
      · have hh : (turns R z x p l).card ≤ d := by
          trans (cnX R x p).card
          · exact card_filter_le ..
          · exact (card_le_card (inter_subset_right : (N R x ∩ N R p) ⊆ _)).trans (hmax p)
        simpa [h, h'] using hh.trans (Nat.le_add_left d 1)
      · have hs : p ≠ x ∧ (cnX R x p).card ≤ z := by simpa using h'
        have hnot : ¬ 2 ≤ (turns R z x p l).card := fun hc ↦ h ((mem_pivots R).2 ⟨(mem_P.mp hp), hs.1, hs.2, hc⟩)
        simp only [if_neg h, if_neg h', zero_add, add_zero]
        omega
  have htp : (∑ p ∈ P R l, (turns R z x p l).card) ≤ mass R z x l + (P R l).card + (P R l ∩ badX R z x).card * d := by
    apply (sum_le_sum hpiv).trans
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    rw [← sum_filter, ← sum_filter, sum_const, smul_eq_mul, filter_mem_eq_inter, filter_mem_eq_inter]
    have h : P R l ∩ pivots R z x l = pivots R z x l := inter_eq_right.mpr (filter_subset ..)
    rw [h]
    rfl
  calc
    _ = (∑ p ∈ P R l, (turns R z x p l).card) + links R (P R l) ((N R x).filter (fun u ↦ l ∈ badY R z u)) := by
      unfold links; simp only [hsplit, sum_add_distrib]
    _ = _ := congrArg _ (links_swap R (P R l) ((N R x).filter (fun u ↦ l ∈ badY R z u)))
    _ ≤ _ := Nat.add_le_add_right htp _


/-- Every loss in removing non-eligible walks: pairs with an exceptional turn,
plus at most one walk per pivot and terminal when no doubling is possible. -/
theorem total_paths_le {D z K : ℕ} (hmax : ∀ p, (N R p).card ≤ D) (hmax' : ∀ u, (P R u).card ≤ D)
    (x : X) (hx : (badX R z x).card ≤ K) (hy : ∀ u, (badY R z u).card ≤ K) :
    (∑ l : Y, links R (P R l) (N R x)) ≤ (∑ l : Y, mass R z x l) + Fintype.card Y * D + 2 * K * D ^ 2 := by
  classical
  have hL : (∑ l : Y, (P R l ∩ badX R z x).card * D) ≤ K * D ^ 2 := by
    have hh : ∑ l : Y, (P R l ∩ badX R z x).card = ∑ p ∈ badX R z x, (N R p).card := by
      simpa [links] using (links_swap R (badX R z x) univ).symm
    rw [← sum_mul, hh, pow_two, ← Nat.mul_assoc]
    gcongr
    exact (sum_le_sum (s := badX R z x) (fun p _ ↦ hmax p)).trans (by simpa using Nat.mul_le_mul_right D hx)
  have hR : (∑ l : Y, ∑ u ∈ N R x with l ∈ badY R z u, (cnY R u l).card) ≤ K * D ^ 2 := by
    simp only [sum_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ u ∈ N R x, ∑ l : Y, (if l ∈ badY R z u then D else 0) := by
        gcongr with u hu l _
        split_ifs with h
        · exact (card_le_card (inter_subset_left : P R u ∩ P R l ⊆ _)).trans (hmax' u)
        · rfl
      _ = ∑ u ∈ N R x, (badY R z u).card * D := by
        congr 1; ext u
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ N R x, K * D := by gcongr with u; exact hy u
      _ ≤ _ := by simpa [pow_two, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_right (K * D) (hmax x)
  have ht : (∑ l : Y, (P R l).card) ≤ Fintype.card Y * D := by simpa using sum_le_sum (s := univ) (fun l _ ↦ hmax' l)
  calc
    _ ≤ ∑ l : Y, _ := sum_le_sum fun l _ ↦ per_terminal R (z := z) hmax x l
    _ ≤ _ := by simp only [sum_add_distrib, Nat.mul_assoc 2 K (D ^ 2)]; omega

/-- The crude cap on the number of walks in a single endpoint cell. -/
theorem mass_le_links (z : ℕ) (x : X) (l : Y) : mass R z x l ≤ links R (P R l) (N R x) := by
  trans ∑ p ∈ pivots R z x l, (cnX R x p).card
  · exact sum_le_sum fun _ _ ↦ card_filter_le ..
  · exact sum_le_sum_of_subset (filter_subset ..)

/-- The graph of routable endpoint pairs at the scale specified by `k`. -/
def endpoints (k : ℕ) (x : X) : Finset Y := univ.filter (Route R k x)
@[simp] theorem mem_endpoints {k : ℕ} {x : X} {l : Y} : l ∈ endpoints R k x ↔ Route R k x l := by simp [endpoints]

/-- Endpoint reach in an almost-regular bipartite relation. `K` bounds the number
of other endpoints above codegree cutoff `z`, with the original vertex included.
`H` is any local edge bound for the subgraphs between two neighborhoods.
All constants are finite, with no hidden asymptotics. -/
theorem endpoint_degree_bound {d D z K k H : ℕ} (hmin : ∀ p, d ≤ (N R p).card) (hmin' : ∀ u, d ≤ (P R u).card)
    (hmax : ∀ p, (N R p).card ≤ D) (hmax' : ∀ u, (P R u).card ≤ D)
    (x : X) (hx : (badX R z x).card ≤ K) (hy : ∀ u, (badY R z u).card ≤ K)
    (hcell : ∀ l, links R (P R l) (N R x) ≤ H) :
    d ^ 3 ≤ (endpoints R k x).card * H + Fintype.card Y * (3 * k * z + D) + 2 * K * D ^ 2 := by
  classical
  have hm (l : Y) : mass R z x l ≤ (if l ∈ endpoints R k x then H else 0) + 3 * k * z := by
    by_cases h : l ∈ endpoints R k x
    · rw [if_pos h]; exact (mass_le_links R z x l).trans ((hcell l).trans (Nat.le_add_right ..))
    · simpa only [if_neg h, zero_add] using mass_le_of_not_route R (z := z) (fun hr ↦ h ((mem_endpoints R).mpr hr))
  have hsum : (∑ l : Y, mass R z x l) ≤ (endpoints R k x).card * H + Fintype.card Y * (3 * k * z) := by
    have h := sum_le_sum (s := univ) fun l _ ↦ hm l
    rwa [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, card_univ] at h
  have hbound := total_paths_le R hmax hmax' x hx hy
  have hlo := min_paths R hmin hmin' x
  rw [Nat.mul_add]
  omega

end
end Erdos713.PacketCore
