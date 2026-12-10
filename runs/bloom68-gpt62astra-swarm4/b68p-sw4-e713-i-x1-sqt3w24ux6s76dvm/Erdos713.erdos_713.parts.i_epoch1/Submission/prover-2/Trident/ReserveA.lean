import Submission.Trident.ReserveSelection

/-!
# A master neighborhood from a weighted tail

The sum of the codegrees on the heavy ordered pairs counts exactly the occurrences of such
pairs in vertex neighborhoods. The square degree cap then turns the absolute count in one
master neighborhood into a positive relative density there. Throughout, `P` is the integer
denominator of a density lower bound (`1/P`), `n = Fintype.card V`, and `D² ≤ K² n`.
-/

namespace Trident.Reserve
open SimpleGraph Finset

variable {V : Type*} [Fintype V]

/-- The diagonal never contributes to the heavy-pair relation, including when `B = 0`. -/
def Heavy (G : SimpleGraph V) (B : ℕ) (x y : V) : Prop := x ≠ y ∧ B ≤ w G x y

/-- Ordered distinct pairs in `S × S` of codegree at least `B`. -/
noncomputable def heavyPairs (G : SimpleGraph V) (B : ℕ) (S : Finset V) : Finset (V × V) :=
  relPairs (Heavy G B) S S

/-- Weighted heavy tail, counting ordered distinct pairs on all of `V`. -/
noncomputable def tailMass (G : SimpleGraph V) (B : ℕ) : ℕ :=
  ∑ xy ∈ heavyPairs G B univ, w G xy.1 xy.2

open Classical in
theorem card_heavyPairs_eq_sum (G : SimpleGraph V) (B : ℕ) (S : Finset V) :
    (heavyPairs G B S).card = ∑ x ∈ S, ∑ y ∈ S, if x ≠ y ∧ B ≤ w G x y then 1 else 0 := by
  classical
  rw [heavyPairs, relPairs, card_filter, sum_product]
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  by_cases h : x ≠ y ∧ B ≤ w G x y <;> simp [Heavy, h]

open Classical in
theorem tailMass_eq_sum (G : SimpleGraph V) (B : ℕ) :
    tailMass G B = ∑ x : V, ∑ y : V, if x ≠ y ∧ B ≤ w G x y then w G x y else 0 := by
  classical
  rw [tailMass, heavyPairs, relPairs, sum_filter, sum_product]
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  by_cases h : x ≠ y ∧ B ≤ w G x y <;> simp [Heavy, h]

open Classical in
theorem tailMass_eq_sum_master (G : SimpleGraph V) (B : ℕ) :
    tailMass G B = ∑ x : V, (heavyPairs G B (G.neighborFinset x)).card := by
  classical
  have hm (x : V) : heavyPairs G B (G.neighborFinset x) =
      (heavyPairs G B univ).filter (fun yz => G.Adj yz.1 x ∧ G.Adj yz.2 x) := by
    ext ⟨y,z⟩
    simp [heavyPairs, relPairs, G.adj_comm x]
    tauto
  simp only [tailMass, w, cn, card_filter, hm]
  exact sum_comm

open Classical in
/-- Some master neighborhood contains at least `n/P` heavy ordered pairs. -/
theorem master_of_tail (G : SimpleGraph V) (B P : ℕ) (hn : 0 < Fintype.card V)
    (hmass : Fintype.card V ^ 2 ≤ P * tailMass G B) :
    ∃ x : V, Fintype.card V ≤ P * (heavyPairs G B (G.neighborFinset x)).card := by
  classical
  have hsum : (∑ _ : V, Fintype.card V) ≤
      ∑ x : V, P * (heavyPairs G B (G.neighborFinset x)).card := by
    simpa [← mul_sum, ← tailMass_eq_sum_master, pow_two] using hmass
  obtain ⟨x, _, hx⟩ := exists_le_of_sum_le (card_pos.mp (by simpa only [card_univ] using hn)) hsum
  exact ⟨x,hx⟩

/-- Pool denominator relative to the master size (`P * K²` is the reciprocal density there). -/
def factorA (r P K : ℕ) : ℕ := reserveFactor r (P*K^2)

/-- Minimum ambient order for selecting `r` distinct reds inside the master. -/
def minOrderA (r P K : ℕ) : ℕ := P * (4*(P*K^2)*r)^2 + 1

open Classical in
/-- The raw reserve for A. In particular `ambient_size` means `|U| ≫ sqrt n` and
`degree_scale` provides the comparison with `D` used when choosing fresh line labels. -/
structure MasterReserve (G : SimpleGraph V) {r : ℕ} (B P K D : ℕ) (x : V)
    (f : Fin r ↪ V) (U : Finset V) : Prop where
  master_pairs : Fintype.card V ≤ P * (heavyPairs G B (G.neighborFinset x)).card
  red_mem : ∀ i, f i ∈ G.neighborFinset x
  blue_sub : U ⊆ G.neighborFinset x
  master_size : (G.neighborFinset x).card ≤ factorA r P K * U.card
  ambient_size : Fintype.card V ≤ P * (factorA r P K * U.card)^2
  degree_scale : D ≤ K*P*factorA r P K * U.card
  cross : ∀ i u, u ∈ U → f i ≠ u ∧ B ≤ w G (f i) u

open Classical in
/-- Case A at *any* threshold `B`, with all constants uniform in that threshold. -/
theorem reserveA (G : SimpleGraph V) (r B P K D : ℕ) (hP : 0 < P)
    (hdeg : ∀ v, G.degree v ≤ D) (hcap : D^2 ≤ K^2 * Fintype.card V)
    (hn : minOrderA r P K ≤ Fintype.card V)
    (hmass : Fintype.card V ^ 2 ≤ P * tailMass G B) :
    ∃ (x : V) (f : Fin r ↪ V) (U : Finset V), MasterReserve G B P K D x f U := by
  classical
  have hpos : 0 < Fintype.card V := by unfold minOrderA at hn; omega
  obtain ⟨x, hx⟩ := master_of_tail G B P hpos hmass
  let S := G.neighborFinset x
  let Q := P*K^2
  have hsD : S.card ≤ D := hdeg x
  have hPS : Fintype.card V ≤ P * S.card^2 := by
    have hsub : heavyPairs G B S ⊆ S ×ˢ S := filter_subset ..
    apply hx.trans (Nat.mul_le_mul_left P _)
    simpa [pow_two] using card_le_card hsub
  have hlarge : 4*Q*r < S.card := by
    by_contra! h
    have := hn.trans (hPS.trans (Nat.mul_le_mul_left P (Nat.pow_le_pow_left h 2)))
    change P * (4*Q*r)^2 + 1 ≤ P * (4*Q*r)^2 at this
    omega
  have hd : S.card^2 ≤ Q * (relPairs (Heavy G B) S S).card := by
    calc
      _ ≤ D^2 := Nat.pow_le_pow_left hsD 2
      _ ≤ K^2 * Fintype.card V := hcap
      _ ≤ K^2 * (P * (heavyPairs G B S).card) := Nat.mul_le_mul_left _ hx
      _ = _ := by dsimp only [Q, heavyPairs]; ring
  obtain ⟨f, U, hfS, hUS, hsize, _, hcross⟩ := common_reserve (Heavy G B) Eq S r Q 1
    (fun _ => rfl) (fun h => h.symm) (by omega) hd
    (fun y hy => by simp [filter_eq, hy]) (by simpa using hlarge.le)
  change S.card ≤ factorA r P K * U.card at hsize
  have hsize' := hPS.trans (Nat.mul_le_mul_left P (Nat.pow_le_pow_left hsize 2))
  refine ⟨x, f, U, hx, hfS, hUS, hsize, hsize', ?_, hcross⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    D^2 ≤ K^2 * (P * (factorA r P K * U.card)^2) := hcap.trans (Nat.mul_le_mul_left _ hsize')
    _ ≤ K^2 * (P^2 * (factorA r P K * U.card)^2) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_right
      simpa [pow_two] using Nat.mul_le_mul_left P (show 1 ≤ P from hP)
    _ = _ := by ring

/-- A fixed tail threshold affording `M` exclusions and a fresh trace of size greater than `M`.
Both `B` and the order threshold in `reserveA_ready` can be fixed before seeing the host. -/
def thresholdA (r P K M : ℕ) : ℕ := M + 2*M*(K*P*factorA r P K) + 1

def readyOrderA (r P K M : ℕ) : ℕ :=
  max (minOrderA r P K) (P * (factorA r P K * (2*M))^2 + 1)

open Classical in
theorem reserveA_ready (G : SimpleGraph V) (r B P K D M : ℕ) (hP : 0 < P)
    (hdeg : ∀ v, G.degree v ≤ D) (hcap : D^2 ≤ K^2 * Fintype.card V)
    (hn : readyOrderA r P K M ≤ Fintype.card V) (hB : thresholdA r P K M ≤ B)
    (hmass : Fintype.card V ^ 2 ≤ P * tailMass G B) :
    ∃ (x : V) (f : Fin r ↪ V) (U : Finset V), MasterReserve G B P K D x f U ∧
      2*M < U.card ∧ M*D < (B-M)*(U.card-M) := by
  classical
  obtain ⟨x,f,U,h⟩ := reserveA G r B P K D hP hdeg hcap ((le_max_left ..).trans hn) hmass
  have hU : 2*M < U.card := by
    by_contra! hh
    have := h.ambient_size.trans (Nat.mul_le_mul_left P
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hh) 2))
    have hmin := (le_max_right ..).trans hn
    omega
  refine ⟨x, f, U, h, hU, ?_⟩
  let L := K*P*factorA r P K
  have h1 : D ≤ L*U.card := h.degree_scale
  have h2 : U.card ≤ 2*(U.card-M) := by omega
  have h3 : 2*M*L < B-M := by change M + 2*M*L + 1 ≤ B at hB; omega
  calc
    M*D ≤ M*(L*U.card) := Nat.mul_le_mul_left _ h1
    _ ≤ M*(L*(2*(U.card-M))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    _ = (2*M*L)*(U.card-M) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right h3 (by omega)

end Trident.Reserve
