import Submission.PackQuot
import Submission.WQuotTail

/-!# Quantitative normalized codegree-tail bound for the clan quotient

We preserve the input tail tolerance, uniformly in the clan size. -/

namespace Erdos713.Clan
open Finset Fintype
open scoped Classical

/-- Compatible incidence counts for the host and the quotient. -/
theorem mass_interedges {U V : Type*} (R : U → V → Prop) (A : Finset U) (B : Finset V) :
    QuotTail.edgeMass R A B = (Rel.interedges R A B).card := by
  rw [QuotTail.edgeMass,Rel.interedges,Finset.card_filter,Finset.sum_product]
  simp only [Finset.card_filter]

theorem mass_quotArcs {V I : Type*} [Fintype I] (G : SimpleGraph V) (C : I → Finset V) (c : I → V) :
    QuotTail.edgeMass (Quot G C c) univ univ = quotArcs G C c :=
  mass_interedges _ _ _

/-- This takes exactly the packing output on the subtype of centers. The bound `t≥100`
just turns the normalized constant into one; the raw bound is available as `tail_transfer`.
Only a lower bound on clan count and on clan sizes is needed here. -/
theorem quotient_stats {V I : Type*} [Fintype V] [Fintype I] (G : SimpleGraph V) (C : I → Finset V) (rep : I → V)
    {t h : ℕ} {ε η : ℝ} (ht : 100 ≤ t) (hh : h ≤ t+5) (he : ε ≤ 1/10) (hη : 0 ≤ η)
    (dis : Pairwise fun i j => Disjoint (C i) (C j))
    (low : ∀ i, (1-ε)*t ≤ (C i).card)
    (size : (1-2*ε)*Fintype.card V ≤ t*(Fintype.card I : ℝ))
    (htail : (QuotTail.tailMass G.Adj h : ℝ) ≤ η*(Fintype.card V)^2) :
    let Q := Quot G C rep
    ((QuotTail.tailMass Q 1 : ℝ) ≤ η*(Fintype.card I)^2) ∧
    ((QuotTail.tailMass (Function.swap Q) 1 : ℝ) ≤ η*(Fintype.card I)^2) := by
  classical
  let u := (9*t)/10
  have hu : 64 ≤ u := by dsimp [u]; omega
  have hu' : t ≤ 2*u := by dsimp [u]; omega
  have huc : 4*h ≤ 5*u := by dsimp [u]; omega
  have hul : ∀ i, u ≤ (C i).card := by
    intro i; apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ ≤ 9/10*(t:ℝ) := by have hb : 10*u ≤ 9*t := by dsimp [u]; omega
                           exact (show (10:ℝ)*u ≤ 9*t by exact_mod_cast hb) |> fun hh => by linarith
      _ ≤ (1-ε)*t := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ ≤ _ := low i
  have hn : (Fintype.card V : ℝ) ≤ 4*(u:ℝ)*Fintype.card I := by
    have h1 : (1-2*ε) ≥ (1:ℝ)/2 := by linarith
    have h2 : (t:ℝ) ≤ 2*u := by exact_mod_cast hu'
    linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (Fintype.card V)),
      mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (Fintype.card I))]
  have hnorm : 4*(Fintype.card V : ℝ)^2 ≤ ((u:ℝ)*u^2)*(Fintype.card I)^2 := by
    calc
      _ ≤ 4*(4*(u:ℝ)*Fintype.card I)^2 := by gcongr
      _ = (64:ℝ) * (u^2*(Fintype.card I)^2) := by ring
      _ ≤ u * (u^2*(Fintype.card I)^2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hu) (by positivity)
      _ = _ := by ring
  have hs (Q : I → I → Prop) (hd : ∀ i j, Q i j → 15*(C i).card*(C j).card ≤16*QuotTail.edgeMass G.Adj (C i) (C j)) :
      (QuotTail.tailMass Q 1 : ℝ) ≤ η*(Fintype.card I)^2 := by
    have H := QuotTail.tail_transfer G.Adj Q C C dis dis hul hul huc hd
    have hc : (u:ℝ)*u^2*QuotTail.tailMass Q 1 ≤ 4*QuotTail.tailMass G.Adj h := by exact_mod_cast H
    have hm : (u : ℝ) * u^2 * QuotTail.tailMass Q 1 ≤ (u : ℝ) * u^2 * (η*(Fintype.card I)^2) := by
      calc
        _ ≤ (4:ℝ)*QuotTail.tailMass G.Adj h := hc
        _ ≤ 4*(η*(Fintype.card V)^2) := mul_le_mul_of_nonneg_left htail (by norm_num)
        _ ≤ _ := by convert! mul_le_mul_of_nonneg_left hnorm hη using 1 <;> ring
    have hu0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
    exact le_of_mul_le_mul_left hm (by positivity : (0:ℝ) < u*u^2)
  refine ⟨hs _ (fun i j h => ?_),hs _ (fun i j h => ?_)⟩
  · convert! h.1 using 1; rw [mass_interedges]; rfl
  · have hz := h.1
    rw [mass_interedges]
    change 15 * (C i).card * (C j).card ≤ 16 * (G.interedges (C i) (C j)).card
    rw [count_arcs_comm G, mul_right_comm]
    exact hz

end Erdos713.Clan
