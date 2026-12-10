import Submission.HeavyPathFamily30
import Submission.PathPrefix25

/-!
# From heavy endpoint fibers to large tail families

This combines endpoint-fiber avoidance with exact fixed-prefix averaging.
The resulting suffix family retains every vertex-avoidance and endpoint
condition required by the strong-fan extraction.
-/

open Finset Function SimpleGraph

namespace Erdos571.HeavyPathFamily30

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Prefix averaging preserves endpoint membership and all forbidden-vertex
conditions, while lowering the degree exponent by the prefix length. -/
theorem exists_suffix_family_of_large
    (G : SimpleGraph V) [DecidableRel G.Adj] {D a i C : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (hi : 1 ≤ i)
    (P : Finset (Fin (a + i + 1) → V)) (x : V) (B Z : Finset V)
    (hstart : ∀ p ∈ P, p 0 = x)
    (hend : ∀ p ∈ P, p (Fin.last (a + i)) ∈ B)
    (hadj : ∀ p ∈ P, ∀ k : Fin (a + i), G.Adj (p k.castSucc) (p k.succ))
    (hinj : ∀ p ∈ P, Injective p)
    (havoid : ∀ p ∈ P, Disjoint (support p) Z)
    (hlarge : C * D ^ (a + i - 1) < P.card) :
    ∃ (u : V) (Q : Finset (Fin (i + 1) → V)),
      u ∉ Z ∧ Q.Nonempty ∧ C * D ^ (i - 1) < Q.card ∧
      P.card ≤ D ^ a * Q.card ∧
      (∀ q ∈ Q, q 0 = u) ∧
      (∀ q ∈ Q, q (Fin.last i) ∈ B) ∧
      (∀ q ∈ Q, ∀ k : Fin i, G.Adj (q k.castSucc) (q k.succ)) ∧
      (∀ q ∈ Q, Injective q) ∧
      (∀ q ∈ Q, Disjoint (support q) Z) ∧
      (∀ q ∈ Q, ∃ p ∈ P, PathPrefix25.tail a i p = q) := by
  obtain ⟨u, Q, _hu, _hufirst, _huadj, hQ, hcard, hQlarge, hwitness,
      hQstart, hQadj, hQinj⟩ :=
    PathPrefix25.exists_prefix_tail_family_of_large G hdeg hi P x hstart hadj hlarge
  have hQend : ∀ q ∈ Q, q (Fin.last i) ∈ B :=
    PathPrefix25.endpoint_restriction_of_witness hwitness hend
  have hQavoid : ∀ q ∈ Q, Disjoint (support q) Z := by
    have hav : ∀ q ∈ Q, ∀ k, q k ∉ Z :=
      PathPrefix25.vertex_restriction_of_witness (R := fun v => v ∉ Z) hwitness
        (fun p hp => disjoint_support_iff.mp (havoid p hp))
    exact fun q hq => disjoint_support_iff.mpr (hav q hq)
  have huZ : u (Fin.last a) ∉ Z := by
    obtain ⟨q, hq⟩ := hQ
    have hav := disjoint_support_iff.mp (hQavoid q hq) 0
    simpa only [hQstart q hq] using hav
  refine ⟨u (Fin.last a), Q, huZ, hQ, hQlarge, hcard, hQstart,
    hQend, hQadj, hQinj hinj, hQavoid, ?_⟩
  intro q hq
  obtain ⟨p, hp, _, htail⟩ := hwitness q hq
  exact ⟨p, hp, htail⟩

/-- The complete heavy-fiber to fan-input adapter. Every endpoint has at least
`M` internally disjoint paths, and a forbidden set removes at most `|Z|` of
these paths. A common prefix then produces the required large suffix family. -/
theorem exists_avoiding_suffix_family
    (G : SimpleGraph V) [DecidableRel G.Adj] {D a i C M : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (hi : 1 ≤ i)
    (B : Finset V) (paths : V → Finset (Fin (a + i + 1) → V)) (x : V)
    (Z : Finset V) (hx : x ∉ Z) (hBZ : Disjoint B Z)
    (hcard : ∀ b ∈ B, M ≤ (paths b).card)
    (hstart : ∀ b ∈ B, ∀ p ∈ paths b, p 0 = x)
    (hend : ∀ b ∈ B, ∀ p ∈ paths b, p (Fin.last (a + i)) = b)
    (hadj : ∀ b ∈ B, ∀ p ∈ paths b, ∀ k : Fin (a + i),
      G.Adj (p k.castSucc) (p k.succ))
    (hinj : ∀ b ∈ B, ∀ p ∈ paths b, Injective p)
    (hdisj : ∀ b ∈ B, ∀ p ∈ paths b, ∀ q ∈ paths b, p ≠ q →
      Disjoint (interior p) (interior q))
    (hlarge : C * D ^ (a + i - 1) < (M - Z.card) * B.card) :
    ∃ (u : V) (Q : Finset (Fin (i + 1) → V)),
      u ∉ Z ∧ Q.Nonempty ∧ C * D ^ (i - 1) < Q.card ∧
      (M - Z.card) * B.card ≤ D ^ a * Q.card ∧
      (∀ q ∈ Q, q 0 = u) ∧
      (∀ q ∈ Q, q (Fin.last i) ∈ B) ∧
      (∀ q ∈ Q, ∀ k : Fin i, G.Adj (q k.castSucc) (q k.succ)) ∧
      (∀ q ∈ Q, Injective q) ∧
      (∀ q ∈ Q, Disjoint (support q) Z) ∧
      (∀ q ∈ Q, ∃ b ∈ B, ∃ p ∈ paths b, PathPrefix25.tail a i p = q) := by
  obtain ⟨P, hPcard, hPstart, hPend, hPadj, hPinj, hPavoid, hPsource⟩ :=
    exists_avoiding_path_family G B paths x Z M hx hBZ hcard hstart hend hadj hinj hdisj
  obtain ⟨u, Q, huZ, hQ, hQlarge, hQcard, hQstart, hQend, hQadj, hQinj, hQavoid, hQsource⟩ :=
    exists_suffix_family_of_large G hdeg hi P x B Z hPstart hPend hPadj hPinj hPavoid
      (hlarge.trans_le hPcard)
  refine ⟨u, Q, huZ, hQ, hQlarge, hPcard.trans hQcard, hQstart, hQend,
    hQadj, hQinj, hQavoid, ?_⟩
  intro q hq
  obtain ⟨p, hp, htail⟩ := hQsource q hq
  obtain ⟨b, hb, hpb⟩ := hPsource p hp
  exact ⟨b, hb, p, hpb, htail⟩

end Erdos571.HeavyPathFamily30
