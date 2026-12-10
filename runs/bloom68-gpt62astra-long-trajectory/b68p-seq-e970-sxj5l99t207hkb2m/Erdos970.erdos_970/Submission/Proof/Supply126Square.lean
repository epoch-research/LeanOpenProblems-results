import Submission.Proof.Supply126Columns
import Submission.Proof.TaperMass
import Submission.Proof.SharpMass

/-! # The combined Selberg family and its numerical square weight

These are genuine finite sets of squarefree natural numbers. `phiMass` on
them is exactly the usual prime-support weight, not a sum over marked copies.
-/
namespace Erdos970.Research.Supply126
open Finset Real Brun Brun.Sharp
noncomputable section

def ordinary (Z : ℕ) := (Ioc 0 Z).filter Squarefree
def combined (T D S Q P : Finset ℕ) (r Z : ℕ) (X W : ℝ) := ordinary Z ∪ extra T D S Q P r X W

theorem weight_support {j : ℕ} (sf : Squarefree j) : (j.totient:ℝ)⁻¹ = wt j.primeFactors := by
  rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree sf,Nat.div_self sf.ne_zero.bot_lt,
    one_mul,Nat.cast_prod,wt,prod_inv_distrib]
  apply congrArg Inv.inv; apply prod_congr rfl; intro p hp
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one]

private theorem ordinary_mem {Z j : ℕ} : j ∈ ordinary Z ↔ Squarefree j ∧ j ≤ Z := by
  simp only [ordinary,mem_filter,mem_Ioc]; exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.ne_zero.bot_lt,h.2⟩,h.1⟩⟩

theorem ordinary_mass (Z : ℕ) : phiMass (ordinary Z) = mass (Nat.primesLE Z) Z := by
  unfold phiMass mass
  apply sum_bij' (fun j _ => j.primeFactors) (fun A _ => denom A)
  · intro j hj; obtain ⟨hs,hj⟩ := ordinary_mem.mp hj
    refine mem_family.mpr ⟨fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hj,Nat.prime_of_mem_primeFactors hp⟩,?_⟩
    simpa only [denom,Nat.prod_primeFactors_of_squarefree hs] using hj
  · intro A hA; obtain ⟨hh,hZ⟩ := mem_family.mp hA
    have pr (p : ℕ) (hp : p ∈ A) := Nat.prime_of_mem_primesLE (hh hp)
    apply ordinary_mem.mpr; refine ⟨?_,hZ⟩
    exact squarefree_prod_of_pairwise_isCoprime (f := id) (fun p hp q hq hne =>
      Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr _ hp) (pr _ hq)).mpr hne)) (fun p hp => (pr p hp).squarefree)
  · exact fun _ hj => Nat.prod_primeFactors_of_squarefree (ordinary_mem.mp hj).1
  · exact fun _ hA => Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primesLE ((mem_family.mp hA).1 hp)
  · exact fun _ hj => weight_support (ordinary_mem.mp hj).1

/-- Unconditional absolute additive constant (imported proven Taper mass,
not an asymptotic hypothesis passed to the column supply). -/
theorem ordinary_bounds : ∃ C > (0:ℝ), ∀ Z : ℕ, 0 < Z →
    log ((Z:ℝ)+1) ≤ phiMass (ordinary Z) ∧ phiMass (ordinary Z) ≤ log Z + C := by
  obtain ⟨C,hC,up⟩ := Taper.mass_upper
  refine ⟨C,hC,fun Z hZ => ?_⟩; rw [ordinary_mass]
  exact ⟨log_le_mass (fun _ => Nat.prime_of_mem_primesLE) (by rfl),up _ _ (fun _ => Nat.prime_of_mem_primesLE) hZ⟩

theorem combined_split {T D S Q P : Finset ℕ} (b : Banks T D S Q P) {r Z : ℕ} {X W : ℝ} (hZ : (Z:ℝ) ≤ X) :
    phiMass (combined T D S Q P r Z X W) = phiMass (ordinary Z) + phiMass (extra T D S Q P r X W) := by
  apply sum_union; refine disjoint_left.mpr fun j hj he => ?_
  have hjZ : (j:ℝ) ≤ Z := Nat.cast_le.mpr (ordinary_mem.mp hj).2
  exact (not_lt_of_ge (hjZ.trans hZ)) (extra_spec b ((Nat.cast_nonneg Z).trans hZ) he).2.1

theorem combined_subset {T D S Q P : Finset ℕ} (b : Banks T D S Q P) {r Z : ℕ} {X W : ℝ}
    (hZ : (Z:ℝ) ≤ X) (hW : 1 ≤ W) : combined T D S Q P r Z X W ⊆ ordinary ⌊2*X*W⌋₊ := by
  intro j hj; apply ordinary_mem.mpr
  have hX := (Nat.cast_nonneg Z).trans hZ
  rcases mem_union.mp hj with ho | he
  · obtain ⟨sf,hj⟩ := ordinary_mem.mp ho
    refine ⟨sf,Nat.le_floor ?_⟩
    have := mul_le_mul_of_nonneg_left hW (show 0 ≤ 2*X by positivity)
    linarith only [(Nat.cast_le.mpr hj : (j:ℝ)≤Z),hZ,hX,this]
  · obtain ⟨sf,_,hh⟩ := extra_spec b hX he; exact ⟨sf,Nat.le_floor hh⟩

/-- At a site avoiding the physical digit at every column prime, the
literal unnormalised Selberg score is the combined mass. -/
def Xterm (hit : ℕ → Prop) (j : ℕ) : ℝ := by
  classical exact ∏ p ∈ j.primeFactors, (if hit p then 1-(p:ℝ) else 1) * ((p:ℝ)-1)⁻¹

theorem score_at_private {J : Finset ℕ} {hit : ℕ → Prop} (sf : ∀ j ∈ J, Squarefree j)
    (avoid : ∀ j ∈ J, ∀ p ∈ j.primeFactors, ¬hit p) : ∑ j ∈ J, Xterm hit j = phiMass J := by
  classical
  refine sum_congr rfl fun j hj => ?_
  rw [weight_support (sf j hj),Xterm,wt]; apply prod_congr rfl; intro p hp
  rw [if_neg (avoid j hj p hp),one_mul]

/-- Orthogonal diagonal after conversion from numerical columns to supports;
usable directly with a complete-row pair-moment identity. -/
theorem square_diagonal (J : Finset ℕ) (sf : ∀ j ∈ J, Squarefree j) :
    (∑ j ∈ J, ∑ k ∈ J, if j.primeFactors=k.primeFactors then wt j.primeFactors else 0) = phiMass J := by
  refine sum_congr rfl fun j hj => ?_
  rw [weight_support (sf j hj)]
  refine (sum_eq_single j ?_ ?_).trans (if_pos rfl)
  · intro k hk hne; apply if_neg; intro he; apply hne
    have h := congrArg denom he
    simpa only [denom,Nat.prod_primeFactors_of_squarefree (sf j hj),Nat.prod_primeFactors_of_squarefree (sf k hk)] using h.symm
  · exact fun h => (h hj).elim

end
end Erdos970.Research.Supply126
