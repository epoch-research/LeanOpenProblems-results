import Submission.EG184.Jobs
import Submission.EG184.ExpandBulk
import Submission.EG184.RegionLayer
import Submission.EG184.BoxEdges
import Submission.EG184.BoxInduce

/-!
# The unpaid box

First delete the used edges inside the expanding core, then add the last
layer, whose predecessors are untouched. The graph handed on for payment
is induced on `P`, but the rate estimate uses the original ambient order.
-/

open SimpleGraph

namespace EG184

variable {V : Type*} [Fintype V]

/-- The integer floor in the degree cap can only decrease the loss. -/
private theorem box_degree_budget {n R d : ℕ} (hR : 100 ≤ R) (hd : d ≤ 4*(n/R^10)) :
    (d : ℝ) ≤ (n : ℝ)/(2*(R : ℝ)^2) := by
  have hR0 : 0 < R := by omega
  have absorb : 8*R^2 ≤ R^10 := calc
    8*R^2 ≤ R*R^2 := Nat.mul_le_mul_right _ (by omega)
    _ = R^3 := (pow_succ' R 2).symm
    _ ≤ R^10 := Nat.pow_le_pow_right hR0 (by decide)
  have scaled : d*(2*R^2) ≤ n := calc
    d*(2*R^2) ≤ 4*(n/R^10)*(2*R^2) := Nat.mul_le_mul_right _ hd
    _ = (n/R^10)*(8*R^2) := by ring
    _ ≤ (n/R^10)*R^10 := Nat.mul_le_mul_left _ absorb
    _ ≤ n := Nat.div_mul_le_self ..
  exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast scaled)

open Classical in
/-- After deletion, the core still expands at half its original rate and every
vertex in the last layer still has all its original neighbors in the core. -/
theorem expOn_box_sdiff {G U : SimpleGraph V} {S P : Finset V} {R : ℕ} :
    let n := Fintype.card V
    S ⊆ P → 100 ≤ R → 0 < n → ExpOn G S ((n : ℝ)/(R : ℝ)^2) →
    (∀ x ∈ P \ S, (n : ℝ)/(R : ℝ)^120 ≤ (nb G x S).card) →
    (∀ x y, U.Adj x y → x ∈ S ∧ y ∈ S) → U.maxDegree ≤ 4*(n/R^10) →
    ExpOn (box G S P \ U) P ((n : ℝ)/(4*(R : ℝ)^122)) := by
  classical
  intro n hSP hR hn he hnb hUS hd
  let B := box G S P
  have hagree : B.induce (S : Set V) = G.induce (S : Set V) := by
    ext x y
    exact ⟨And.left, fun h ↦ ⟨h, hSP x.property, hSP y.property, Or.inl x.property⟩⟩
  have hbox : ExpOn B S ((n : ℝ)/(R : ℝ)^2) := by
    apply (expOn_induce_iff B S).mpr
    rw [hagree]
    exact (expOn_induce_iff G S).mp he
  have hdel : ExpOn (B \ U) S ((n : ℝ)/(R : ℝ)^2 - (U.maxDegree : ℝ)) := by
    simpa using expOn_delete hbox ∅ U
  have hcore : ExpOn (B \ U) S ((n : ℝ)/(2*(R : ℝ)^2)) := by
    apply hdel.mono_rate
    have hbudget := box_degree_budget hR hd
    rw [div_mul_eq_div_div_swap] at hbudget ⊢
    linarith only [hbudget]
  have hlast (x : V) (hx : x ∈ P \ S) : nb (B \ U) x S = nb G x S := by
    obtain ⟨hxP, hxS⟩ := Finset.mem_sdiff.mp hx
    ext y
    rw [mem_nb, mem_nb]
    exact ⟨fun ⟨hy, hxy⟩ ↦ ⟨hy, hxy.1.1⟩,
      fun ⟨hy, hxy⟩ ↦ ⟨hy, ⟨hxy, hxP, hSP hy, Or.inr hy⟩, fun hu ↦ hxS (hUS x y hu).1⟩⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hP := expOn_layer hSP hn0 (by exact_mod_cast Finset.card_le_univ P)
    (by positivity) (div_le_self hn0.le (by linarith only [one_le_pow₀ hR1 (n := 2)]))
    (by positivity) (div_le_self hn0.le (one_le_pow₀ hR1 (n := 120))) hcore
    (fun x hx ↦ (hlast x hx).symm ▸ hnb x hx)
  have rate : (n : ℝ)/(2*(R : ℝ)^2) * ((n : ℝ)/(R : ℝ)^120) / (2*n) =
      (n : ℝ)/(4*(R : ℝ)^122) := by
    have hR0 : (0 : ℝ) < R := zero_lt_one.trans_le hR1
    field_simp
    ring
  rwa [rate] at hP

open Classical in
/-- Exact edge ledger and the expansion and order guarantees for the residual
box on `P`. The `k` hypotheses are in the form supplied by `exists_region`. -/
theorem box_residual {G : SimpleGraph V} {S P : Finset V} {R k : ℕ} (U : SimpleGraph V) :
    let n := Fintype.card V
    S ⊆ P → 100 ≤ R → R^200 ≤ n → n ≤ R*S.card → 10000 ≤ k → n ≤ k^100 →
    1000*k^99*R^122 ≤ n → ExpOn G S ((n : ℝ)/(R : ℝ)^2) →
    (∀ x ∈ P \ S, (n : ℝ)/(R : ℝ)^120 ≤ (nb G x S).card) →
    U ≤ G → (∀ x y, U.Adj x y → x ∈ S ∧ y ∈ S) → U.maxDegree ≤ 4*(n/R^10) →
    let J := (box G S P \ U).induce (P : Set V)
    (box G S P).edgeFinset.val = J.edgeFinset.val.map (Sym2.map (Subtype.val : P → V)) +
      U.edgeFinset.val ∧ ExpOn J Finset.univ ((k : ℝ)^99) ∧ 2 ≤ P.card := by
  classical
  intro n hSP hR hn hnS _ _ hscale he hnb hUG hUS hd J
  have hR0 : 0 < R := by omega
  have hn0 : 0 < n := (pow_pos hR0 200).trans_le hn
  refine ⟨box_edgeFinset_partition hSP hUG hUS, ?_, ?_⟩
  · have hP := expOn_box_sdiff hSP hR hn0 he hnb hUS hd
    apply ((expOn_induce_iff _ P).mp hP).mono_rate
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      (k : ℝ)^99 * (4*(R : ℝ)^122) = 4*(k : ℝ)^99*(R : ℝ)^122 := by ring
      _ ≤ 1000*(k : ℝ)^99*(R : ℝ)^122 := by gcongr; norm_num
      _ ≤ n := by exact_mod_cast hscale
  · have hRS : R^2 ≤ R*S.card :=
      ((Nat.pow_le_pow_right hR0 (by decide : 2 ≤ 200)).trans hn).trans hnS
    rw [pow_two] at hRS
    exact (show 2 ≤ R by omega).trans ((Nat.le_of_mul_le_mul_left hRS hR0).trans
      (Finset.card_le_card hSP))

end EG184
