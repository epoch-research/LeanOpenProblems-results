import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# A slow-star tally for a finite family of edges

`Es` is a finite set of edge *labels*; different labels may have identical supports.
The supports are finite sets, so cardinality bounds and incidence always count distinct
sites, not slots. `Neighbor Es supp v u` excludes the diagonal. `Rich Es supp a m v`
counts neighboring palette **indices**, hence no theorem needs injectivity of `a`.
Neither ambient type is assumed finite or inhabited.

`palette_gain` counts a pin's incident edges through their other sites. `flag_bound`
counts site-edge flags from the two sides. `tally` combines them, and
`tally_on_participants` lets the ambient site set contain unused, isolated sites.
-/

set_option autoImplicit false

namespace Erdos104.SlowStarTally

open Finset

variable {V E : Type*} {L : ℕ}

/-- Edges in the sample incident to `v`. -/
noncomputable def incident (Es : Finset E) (supp : E → Finset V) (v : V) : Finset E := by
  classical exact Es.filter fun e => v ∈ supp e

/-- Edges in the sample containing both indicated sites. -/
noncomputable def commonEdges (Es : Finset E) (supp : E → Finset V) (v u : V) : Finset E := by
  classical exact Es.filter fun e => v ∈ supp e ∧ u ∈ supp e

/-- Distinct sites on a common sampled edge. -/
def Neighbor (Es : Finset E) (supp : E → Finset V) (v u : V) : Prop :=
  v ≠ u ∧ ∃ e ∈ Es, v ∈ supp e ∧ u ∈ supp e

/-- Site neighbors of a pin, restricted to `Vs`. -/
noncomputable def partners (Vs : Finset V) (Es : Finset E) (supp : E → Finset V) (u : V) :
    Finset V := by
  classical exact Vs.filter fun v => Neighbor Es supp v u

/-- Palette indices whose sites neighbor `v`. -/
noncomputable def neighborPins (Es : Finset E) (supp : E → Finset V) (a : Fin L → V) (v : V) :
    Finset (Fin L) := by
  classical exact univ.filter fun i => Neighbor Es supp v (a i)

/-- A site is rich at threshold `m` if it neighbors at least `m` palette indices. -/
def Rich (Es : Finset E) (supp : E → Finset V) (a : Fin L → V) (m : ℕ) (v : V) : Prop :=
  m ≤ (neighborPins Es supp a v).card

/-- Rich sites among `Vs`. -/
noncomputable def richSites (Vs : Finset V) (Es : Finset E) (supp : E → Finset V)
    (a : Fin L → V) (m : ℕ) : Finset V := by
  classical exact Vs.filter (Rich Es supp a m)

/-- Sampled edges containing at least one site satisfying `P`; each edge counts only once. -/
noncomputable def hits (Es : Finset E) (supp : E → Finset V) (P : V → Prop) : Finset E := by
  classical exact Es.filter fun e => ∃ v ∈ supp e, P v

/-- The sites that actually occur on some sampled edge. -/
noncomputable def participants (Es : Finset E) (supp : E → Finset V) : Finset V := by
  classical exact Es.biUnion supp

variable {Vs : Finset V} {Es : Finset E} {supp : E → Finset V} {a : Fin L → V}
variable {d m K : ℕ} {P Q Slow Bad : V → Prop} {v u : V} {e : E}

@[simp] theorem mem_incident : e ∈ incident Es supp v ↔ e ∈ Es ∧ v ∈ supp e := by
  classical exact mem_filter

@[simp] theorem mem_commonEdges : e ∈ commonEdges Es supp v u ↔
    e ∈ Es ∧ v ∈ supp e ∧ u ∈ supp e := by
  classical exact mem_filter

@[simp] theorem mem_partners : v ∈ partners Vs Es supp u ↔ v ∈ Vs ∧ Neighbor Es supp v u := by
  classical exact mem_filter

@[simp] theorem mem_neighborPins {i : Fin L} : i ∈ neighborPins Es supp a v ↔
    Neighbor Es supp v (a i) := by
  classical simp [neighborPins]

@[simp] theorem mem_richSites : v ∈ richSites Vs Es supp a m ↔ v ∈ Vs ∧ Rich Es supp a m v := by
  classical exact mem_filter

@[simp] theorem mem_hits : e ∈ hits Es supp P ↔ e ∈ Es ∧ ∃ v ∈ supp e, P v := by
  classical exact mem_filter

@[simp] theorem mem_participants : v ∈ participants Es supp ↔ ∃ e ∈ Es, v ∈ supp e := by
  classical exact mem_biUnion

/-- Each incident edge has at least one other site. Counting it through all such
sites can only overcount, and each distinct partner accounts for at most `K` edges. -/
theorem degree_le_partners_mul (u : V) (hsub : ∀ e ∈ Es, supp e ⊆ Vs)
    (hlo : ∀ e ∈ Es, 2 ≤ (supp e).card)
    (hcap : ∀ v ∈ Vs, v ≠ u → (commonEdges Es supp v u).card ≤ K) :
    (incident Es supp u).card ≤ (partners Vs Es supp u).card * K := by
  classical
  have hcover : incident Es supp u ⊆ (partners Vs Es supp u).biUnion
      (fun v => commonEdges Es supp v u) := by
    intro e he
    obtain ⟨he, hu⟩ := mem_incident.mp he
    obtain ⟨v, hv, hne⟩ := Finset.exists_mem_ne (hlo e he) u
    have hn : Neighbor Es supp v u := ⟨hne, e, he, hv, hu⟩
    exact mem_biUnion.mpr ⟨v, mem_partners.mpr ⟨hsub e he hv, hn⟩,
      mem_commonEdges.mpr ⟨he, hv, hu⟩⟩
  calc
    _ ≤ _ := card_le_card hcover
    _ ≤ ∑ v ∈ partners Vs Es supp u, (commonEdges Es supp v u).card := card_biUnion_le
    _ ≤ ∑ _ ∈ partners Vs Es supp u, K := sum_le_sum fun v hv =>
      hcap v (mem_partners.mp hv).1 (mem_partners.mp hv).2.1
    _ = _ := by simp

/-- The palette's degree is paid for by a baseline for all sites and a full-palette
allowance for each rich site. Only codegrees involving a palette pin are used. -/
theorem palette_gain (hsub : ∀ e ∈ Es, supp e ⊆ Vs) (hlo : ∀ e ∈ Es, 2 ≤ (supp e).card)
    (hdeg : ∀ i, d ≤ (incident Es supp (a i)).card)
    (hcap : ∀ i, ∀ v ∈ Vs, v ≠ a i → (commonEdges Es supp v (a i)).card ≤ K) :
    L * d ≤ Vs.card * (m * K) + (richSites Vs Es supp a m).card * (L * K) := by
  classical
  have hswap : (∑ i, (partners Vs Es supp (a i)).card) =
      ∑ v ∈ Vs, (neighborPins Es supp a v).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := univ) (t := Vs) (fun i v => Neighbor Es supp v (a i))
  calc
    L * d = ∑ _ : Fin L, d := by simp
    _ ≤ ∑ i, (partners Vs Es supp (a i)).card * K := sum_le_sum fun i _ =>
      (hdeg i).trans (degree_le_partners_mul (a i) hsub hlo (hcap i))
    _ = ∑ v ∈ Vs, (neighborPins Es supp a v).card * K := by
      rw [← sum_mul, hswap, sum_mul]
    _ ≤ ∑ v ∈ Vs, (m * K + if Rich Es supp a m v then L * K else 0) := by
      apply sum_le_sum
      intro v _
      by_cases h : Rich Es supp a m v
      · rw [if_pos h]
        have hn : (neighborPins Es supp a v).card ≤ L := by
          simpa [neighborPins] using card_filter_le (univ : Finset (Fin L))
            (fun i => Neighbor Es supp v (a i))
        exact (Nat.mul_le_mul_right K hn).trans (Nat.le_add_left _ _)
      · rw [if_neg h, add_zero]
        exact Nat.mul_le_mul_right K (Nat.le_of_lt (Nat.lt_of_not_ge h))
    _ = _ := by simp [sum_add_distrib, ← sum_filter, richSites]

/-- Count flags at `T`: each of its sites gives at least `d` flags on edges hitting `P`,
and each hit contributes at most `q` distinct sites. -/
theorem flag_bound {T : Finset V} {q : ℕ} (hhi : ∀ e ∈ Es, (supp e).card ≤ q)
    (hdeg : ∀ v ∈ T, d ≤ (incident Es supp v).card) (hP : ∀ v ∈ T, P v) :
    T.card * d ≤ (hits Es supp P).card * q := by
  classical
  apply card_mul_le_card_mul (fun v e => v ∈ supp e)
  · intro v hv
    apply (hdeg v hv).trans (card_le_card ?_)
    intro e he
    obtain ⟨he, hve⟩ := mem_incident.mp he
    exact (mem_bipartiteAbove _).mpr ⟨mem_hits.mpr ⟨he, v, hve, hP v hv⟩, hve⟩
  · intro e he
    apply (card_le_card ?_).trans (hhi e (mem_hits.mp he).1)
    intro v hv
    exact (mem_filter.mp hv).2

/-- Hitting either predicate costs at most the sum of the two hit counts.
No disjointness is required. -/
theorem hits_or_card_le : (hits Es supp (fun v => P v ∨ Q v)).card ≤
    (hits Es supp P).card + (hits Es supp Q).card := by
  classical
  apply (card_le_card (t := hits Es supp P ∪ hits Es supp Q) ?_).trans (card_union_le ..)
  intro e he
  obtain ⟨he, v, hv, h | h⟩ := mem_hits.mp he
  · exact mem_union_left _ (mem_hits.mpr ⟨he, v, hv, h⟩)
  · exact mem_union_right _ (mem_hits.mpr ⟨he, v, hv, h⟩)

/-- Slow-star tally on a finite site set of minimum degree `d`. Both the size bounds
and the codegree bound are local to the specified finite sets. -/
theorem tally (hsub : ∀ e ∈ Es, supp e ⊆ Vs)
    (hsize : ∀ e ∈ Es, 2 ≤ (supp e).card ∧ (supp e).card ≤ 3)
    (hdeg : ∀ v ∈ Vs, d ≤ (incident Es supp v).card) (hpin : ∀ i, a i ∈ Vs)
    (hcap : ∀ v ∈ Vs, ∀ u ∈ Vs, v ≠ u → (commonEdges Es supp v u).card ≤ K)
    (hclass : ∀ v ∈ Vs, Rich Es supp a m v → Slow v ∨ Bad v) :
    L * d ^ 2 ≤ Vs.card * (m * K) * d +
      3 * (L * K) * ((hits Es supp Slow).card + (hits Es supp Bad).card) := by
  have hp := palette_gain (m := m) hsub (fun e he => (hsize e he).1)
    (fun i => hdeg (a i) (hpin i)) (fun i v hv => hcap v hv (a i) (hpin i))
  have hf := flag_bound (T := richSites Vs Es supp a m) (fun e he => (hsize e he).2)
    (fun v hv => hdeg v (mem_richSites.mp hv).1)
    (fun v hv => hclass v (mem_richSites.mp hv).1 (mem_richSites.mp hv).2)
  have hr := hf.trans (Nat.mul_le_mul_right 3 (hits_or_card_le (Es := Es) (supp := supp)
    (P := Slow) (Q := Bad)))
  calc
    L * d ^ 2 = L * d * d := by ring
    _ ≤ (Vs.card * (m * K) + (richSites Vs Es supp a m).card * (L * K)) * d :=
      Nat.mul_le_mul_right d hp
    _ = Vs.card * (m * K) * d + L * K * ((richSites Vs Es supp a m).card * d) := by ring
    _ ≤ _ := by simpa only [mul_assoc, mul_left_comm, mul_comm] using
        Nat.add_le_add_left (Nat.mul_le_mul_left (L * K) hr) (Vs.card * (m * K) * d)

/-- Participant-only version. Extra sites in `Vs` need not meet a single edge.
Every palette pin must participate, so the degree hypothesis still applies there.
Only participating rich sites have to be classified. -/
theorem tally_on_participants (hsub : ∀ e ∈ Es, supp e ⊆ Vs)
    (hsize : ∀ e ∈ Es, 2 ≤ (supp e).card ∧ (supp e).card ≤ 3)
    (hdeg : ∀ v ∈ participants Es supp, d ≤ (incident Es supp v).card)
    (hpin : ∀ i, a i ∈ participants Es supp)
    (hcap : ∀ v ∈ Vs, ∀ u ∈ Vs, v ≠ u → (commonEdges Es supp v u).card ≤ K)
    (hclass : ∀ v ∈ participants Es supp, Rich Es supp a m v → Slow v ∨ Bad v) :
    L * d ^ 2 ≤ Vs.card * (m * K) * d +
      3 * (L * K) * ((hits Es supp Slow).card + (hits Es supp Bad).card) := by
  have hs : participants Es supp ⊆ Vs := by
    intro v hv
    obtain ⟨e, he, hv⟩ := mem_participants.mp hv
    exact hsub e he hv
  have h := tally (fun e he v hv => mem_participants.mpr ⟨e, he, hv⟩) hsize hdeg hpin
    (fun v hv u hu => hcap v (hs hv) u (hs hu)) hclass
  exact h.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right d (Nat.mul_le_mul_right (m * K) (card_le_card hs))) _)

section Quota

variable {s n D slowHits badHits : ℕ}

/-- First absorption, before discarding any bad hits. Everything here is natural-number
arithmetic. The nonempty palette allows cancellation without dividing by `d`, `K` or `D`. -/
theorem combined_quota_of_tally
    (ht : L * d ^ 2 ≤ s * (m * K) * d + 3 * (L * K) * (slowHits + badHits))
    (hs : s ≤ n) (hn : n ≤ D * d) (hpos : 0 < L) (hlarge : 2 * m * K * D ≤ L) :
    n ^ 2 ≤ 6 * K * D ^ 2 * (slowHits + badHits) := by
  have hsmall : 2 * (s * (m * K) * d) ≤ L * d ^ 2 := calc
    _ ≤ 2 * ((D * d) * (m * K) * d) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right d (Nat.mul_le_mul_right _ (hs.trans hn)))
    _ = (2 * m * K * D) * d ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hlarge
  have hd : d ^ 2 ≤ 6 * K * (slowHits + badHits) := by
    apply Nat.le_of_mul_le_mul_left (c := L) _ hpos
    calc
      L * d ^ 2 ≤ 2 * (3 * (L * K) * (slowHits + badHits)) := by omega
      _ = _ := by ring
  calc
    n ^ 2 ≤ (D * d) ^ 2 := Nat.pow_le_pow_left hn 2
    _ = D ^ 2 * d ^ 2 := mul_pow ..
    _ ≤ D ^ 2 * (6 * K * (slowHits + badHits)) := Nat.mul_le_mul_left _ hd
    _ = _ := by ring

/-- Numeric quota with `C = 12*K*D²`. Use with either `tally` or `tally_on_participants`. -/
theorem quota_of_tally
    (ht : L * d ^ 2 ≤ s * (m * K) * d + 3 * (L * K) * (slowHits + badHits))
    (hs : s ≤ n) (hn : n ≤ D * d) (hpos : 0 < L) (hlarge : 2 * m * K * D ≤ L)
    (hbad : 12 * K * D ^ 2 * badHits ≤ n ^ 2) :
    n ^ 2 ≤ 12 * K * D ^ 2 * slowHits := by
  have htotal := combined_quota_of_tally ht hs hn hpos hlarge
  rw [Nat.mul_add] at htotal
  have hb : 2 * (6 * K * D ^ 2 * badHits) ≤ n ^ 2 := calc
    _ = 12 * K * D ^ 2 * badHits := by ring
    _ ≤ _ := hbad
  calc
    n ^ 2 ≤ 2 * (6 * K * D ^ 2 * slowHits) := by omega
    _ = _ := by ring

/-- Direct slow-hit quota for the all-sites minimum-degree hypotheses of `tally`. -/
theorem quota (hsub : ∀ e ∈ Es, supp e ⊆ Vs)
    (hsize : ∀ e ∈ Es, 2 ≤ (supp e).card ∧ (supp e).card ≤ 3)
    (hdeg : ∀ v ∈ Vs, d ≤ (incident Es supp v).card) (hpin : ∀ i, a i ∈ Vs)
    (hcap : ∀ v ∈ Vs, ∀ u ∈ Vs, v ≠ u → (commonEdges Es supp v u).card ≤ K)
    (hclass : ∀ v ∈ Vs, Rich Es supp a m v → Slow v ∨ Bad v)
    (hs : Vs.card ≤ n) (hn : n ≤ D * d) (hpos : 0 < L) (hlarge : 2 * m * K * D ≤ L)
    (hbad : 12 * K * D ^ 2 * (hits Es supp Bad).card ≤ n ^ 2) :
    n ^ 2 ≤ 12 * K * D ^ 2 * (hits Es supp Slow).card :=
  quota_of_tally (tally hsub hsize hdeg hpin hcap hclass) hs hn hpos hlarge hbad

end Quota

end Erdos104.SlowStarTally
