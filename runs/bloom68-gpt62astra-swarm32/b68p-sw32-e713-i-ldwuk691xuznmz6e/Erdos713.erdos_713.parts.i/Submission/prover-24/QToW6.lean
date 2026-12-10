import Submission.Q25Table
import Submission.AlmostLatinFrame
import Submission.AlmostLatinEmbed
import Submission.W6Extract
/-! # Near-Moore quotients which forbid the open pattern yield closed partial Latin squares -/

open Finset Function SimpleGraph.TripartiteFromTriangles
open scoped Classical BigOperators
noncomputable section
namespace Erdos713

/-- Ready-to-use square outputs, all three classes now exactly `Fin d`. -/
structure ClosedLatin (d : ℕ) where
  f : Fin d → Equiv.Perm (Fin d)
  A : Fin d → Finset (Fin d)
  latin : ∀ {i j x}, x ∈ A i → x ∈ A j → f i x = f j x → i = j
  closed : ∀ a : W6Table.Arrangement ((univ : Finset (Fin d × Fin d × Fin d)).filter
      fun (x,y,k) ↦ x∈A k ∧ f k x=y), a.term₁=a.term₂

/-- Uniform quantitative graph-to-permutation bridge. `q = sqrt N` is real, `d` the
padded integer order; loss is at most `18 κ d² + 30 M d`. -/
theorem quotient_closed_latin {U V : Type*} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    {κ : ℝ} (hk : 0 < κ) (hk1 : κ ≤ 1/36) {N M : ℕ} {R : U → V → Prop}
    (hU : Fintype.card U = N) (hV : Fintype.card V = N) {q : ℝ}
    (hq : 0 < q) (hqn : q^2 = N) (hn : 2/QuotTrim.tol κ ≤ q)
    (he : (1-QuotTrim.tol κ)*N*q ≤ QuotTail.edgeMass R univ univ)
    (hm : (QuotTail.tailMass R 1:ℝ) ≤ QuotTrim.tol κ*N^2)
    (hm' : (QuotTail.tailMass (swap R) 1:ℝ) ≤ QuotTrim.tol κ*N^2)
    (hno : ¬∃ (p:WPattern.Point M ↪ U) (l:WPattern.Line M ↪ V),
      ∀ i j, WPattern.Inc i j → R (p i) (l j)) :
    ∃ (d:ℕ) (T:ClosedLatin d), q ≤ d ∧ (d:ℝ) ≤ (1+κ)*q ∧
      ((∑ i, (T.A i)ᶜ.card : ℕ):ℝ) ≤ 18*κ*(d:ℝ)^2 + 30*M*d := by
  obtain ⟨S,d,o,f,hSR,hqd,hdq,hcoords,hT⟩ := QuotTrim.large_graph_table hk (by linarith) hU hV hq hqn hn he hm hm'
  have hdpos : (0:ℝ)<d := hq.trans_le hqd
  have hpos : (0:ℝ)<(1-18*κ)*(d:ℝ)^2 := mul_pos (by linarith) (sq_pos_of_pos hdpos)
  have hne : (AlmostLatin.table S o f).Nonempty := card_pos.mp (by exact_mod_cast hpos.trans_le hT)
  let W := AlmostLatin.cleanFrame hne hSR
  obtain ⟨u,hu,hdens,hclos⟩ := W6Table.delete_of_noHosted W M hno
  let _ := W6Table.ExplicitDisjoint_mono hu
  let enc := fun i ↦ AlmostLatin.code _ (hcoords i)
  obtain ⟨B,hB⟩ := AlmostLatin.exists_padded_no_open u (enc 0) (enc 1) (enc 2) hclos
  refine ⟨d, ⟨B.f,B.A,B.latin,hB⟩, hqd,hdq,?_⟩
  have hsize : W6Table.size (AlmostLatin.Axis S o f 0) (AlmostLatin.Axis S o f 1) (AlmostLatin.Axis S o f 2) ≤ 3*d := by
    simp only [W6Table.size, AlmostLatin.Axis, Fintype.card_coe]
    have h0 := hcoords 0; have h1 := hcoords 1; have h2 := hcoords 2; omega
  have hs : (AlmostLatin.table S o f).card ≤ u.card + M*10*(3*d) := by
    rw [← AlmostLatin.card_rawTable]
    exact hdens.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsize) _)
  have hh : ((∑ i, (B.A i)ᶜ.card : ℕ):ℝ) + u.card = (d:ℝ)^2 := by exact_mod_cast (by simpa using B.holes_add : (∑ i, (B.A i)ᶜ.card)+u.card = d^2)
  have hs' := (Nat.cast_le (α:=ℝ)).mpr hs
  push_cast at hs'
  change ((∑ i, (B.A i)ᶜ.card : ℕ):ℝ) ≤ _
  nlinarith only [hh, hs', hT]

end Erdos713
