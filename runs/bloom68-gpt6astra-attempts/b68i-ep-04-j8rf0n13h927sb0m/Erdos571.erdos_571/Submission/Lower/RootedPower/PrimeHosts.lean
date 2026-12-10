import Submission.Lower.RootedPower.Dimension
import Submission.Lower.RootedPower.Average
import Submission.Lower.RootedPower.Avoidance

/-! Dense rooted-power-free hosts over every sufficiently large prime field. -/
noncomputable section
namespace Erdos571Proof.RootedPowerLower
open Classical SimpleGraph Erdos571LowerAudit
open scoped BigOperators

/-- Only two monomials are needed to make the bad-locus exponent nonnegative. -/
theorem monomial_card_ge_two {b d : ℕ} (hb : 0 < b) (hd : 1 ≤ d) :
    2 ≤ Fintype.card (Monomials b d) := by
  let pts : Fin 2 → Input b → ℚ := fun i _ => (i.val : ℚ)
  have hinj : Function.Injective pts := by
    intro i j hij
    apply Fin.ext
    have h := congrFun hij (Sum.inl ⟨0,hb⟩)
    dsimp [pts] at h
    exact_mod_cast h
  simpa only [Fintype.card_fin] using card_points_le_boundedMonomial pts hinj hd

/-- Prime-scale construction with no hypotheses left on algebraic families or counting. -/
theorem prime_hosts {V : Type} [Fintype V] (G : SimpleGraph V) (k : G.Coloring (Fin 2))
    (R : Finset V) (hconn : G.Connected) (hR : R.Nonempty) (hbal : RootBalanced G R)
    (ha : 0 < Fintype.card V-R.card) (hba : Fintype.card V-R.card ≤ G.edgeSet.ncard) :
    ∃ p : ℕ, 0 < p ∧ ∃ P0 : ℕ, ∀ (q : ℕ) [Fact q.Prime], P0 < q →
      ∃ H : SimpleGraph (HostVertex G.edgeSet.ncard (ZMod q)),
        (rootedPower G R p).Free H ∧
        q^(2*G.edgeSet.ncard-(Fintype.card V-R.card)) ≤ 2*H.edgeSet.ncard := by
  let a := Fintype.card V-R.card
  let b := G.edgeSet.ncard
  let d := (b*R.card+a+1)*b-1
  let M := Fintype.card (Monomials b d)
  let C := max (embeddingFamily k R a b d).finiteFiberBound
    (embeddingFamily (flipColoring k) R a b d).finiteFiberBound
  have hb : 0 < b := lt_of_lt_of_le ha hba
  have hd : 1 ≤ d := by
    have hs : 2 ≤ b*R.card+a+1 := by omega
    have hm := Nat.mul_le_mul hs (Nat.succ_le_iff.mpr hb)
    dsimp [d]
    omega
  have hM : 2 ≤ M := monomial_card_ge_two hb hd
  have hLa : a+1 ≤ a*M := by nlinarith
  obtain ⟨A₀,P₀,h₀⟩ := bad_coefficient_count k rfl rfl hbal (le_refl d)
    (le_max_left _ _ : (embeddingFamily k R a b d).finiteFiberBound ≤ C)
  obtain ⟨A₁,P₁,h₁⟩ := bad_coefficient_count (flipColoring k) rfl rfl hbal (le_refl d)
    (le_max_right _ _ : (embeddingFamily (flipColoring k) R a b d).finiteFiberBound ≤ C)
  refine ⟨C+1,Nat.succ_pos _,P₀+P₁+2*(A₀+A₁),fun q hq hlarge => ?_⟩
  let B₀ : Finset (CoeffIndex a b d → ZMod q) := Finset.univ.filter fun t =>
    (badCoefficients k R a b d C).Holds (Int.castRingHom (ZMod q)) t
  let B₁ : Finset (CoeffIndex a b d → ZMod q) := Finset.univ.filter fun t =>
    (badCoefficients (flipColoring k) R a b d C).Holds (Int.castRingHom (ZMod q)) t
  have hB : (B₀ ∪ B₁).card ≤ (A₀+A₁)*q^(a*M-a-1) := by
    calc
      _ ≤ B₀.card+B₁.card := Finset.card_union_le _ _
      _ ≤ A₀*q^(a*M-a-1)+A₁*q^(a*M-a-1) :=
        Nat.add_le_add (h₀ q (by omega)) (h₁ q (by omega))
      _ = _ := by ring
  have hc : Fintype.card (CoeffIndex a b d → ZMod q) = q^(a*M) := by
    simp [CoeffIndex,M]
  have htotal : (∑ t : CoeffIndex a b d → ZMod q, (polynomialHost t).edgeSet.ncard) =
      q^(a*M-a+2*b) := by
    simpa only [ZMod.card] using (total_edge_count (a := a) (b := b) (d := d) (K := ZMod q))
  have hmax (t : CoeffIndex a b d → ZMod q) : (polynomialHost t).edgeSet.ncard ≤ q^(2*b) := by
    simpa only [ZMod.card] using polynomialHost_edgeCount_le t
  obtain ⟨t,ht,hedges⟩ := exists_dense_good (B₀ ∪ B₁)
    (fun t => (polynomialHost t).edgeSet.ncard) (q := q) (L := a*M) (a := a) (b := b)
    hq.out.pos hLa (by omega) (by omega) hc htotal hB hmax
  refine ⟨polynomialHost t,free_of_not_bad k hconn hR ha t ?_ ?_,hedges⟩
  · intro h
    exact ht (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  · intro h
    exact ht (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

end Erdos571Proof.RootedPowerLower
