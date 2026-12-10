import Submission.BookUpper29
import Submission.BookReciprocal20
import Submission.WingPartners12

/-! # Actual book-free graph → normalized stability inputs -/

open Finset Filter SimpleGraph
open scoped Classical
namespace Erdos713.BookCount

/-- Sharp finite bound without a regularity or near-extremality hypothesis. -/
theorem explicit_arc_upper {V : Type*} [Fintype V] {G : SimpleGraph V} {r T : ℕ}
    (hf : BookFree G r) (hT : 3*r+5≤T) :
    (arcCount G:ℝ) ≤ √(BookUpper.coeff r T) * (Fintype.card V : ℝ) * √(Fintype.card V:ℝ)
      + BookUpper.coeff r T*(1+r+4*(r:ℝ)*T)*(Fintype.card V:ℝ) := by
  classical
  have hslots := total_wing_le hf hT
  have hrec := reciprocal_bound hf hT
  rw [show (arcCount G:ℝ) = (∑ i, ((nbr G i).card:ℝ)) by simp [arcCount,esum]]
  apply (BookUpper.upper_of_counts (nbr G) (fun x y => #(wing G T x y)) r T (by omega) ?_ ?_).2
  · simpa [arcCount,esum] using hslots
  · simpa [arcCount,esum] using hrec

set_option maxHeartbeats 1200000 in
/-- Uniform-in-`b`, then uniform-in-`n`, numeric and combinatorial data
for the actual `twin_estimate` from a book-free graph. Stable to using an
arbitrarily small prescribed positive `η`; no implicit lower edge count.
Neighborhoods and partner sets (`S` and `P`) use explicit graph finsets,
so the three intersection formulas below are directly usable as abstract
row-family hypotheses. -/
theorem normalized_book_counts (C : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ b : ℕ in atTop, let r := 2*b+C; let T := BookUpper.Params.cutoff r
      ∀ᶠ n : ℕ in atTop, let D := √((b:ℝ)*n)
        ∀ (G : SimpleGraph (Fin n)), BookFree G r →
        let S := nbr G
        let P := partners G T
        let w i x := ((S x ∩ P i).card:ℝ)/(b:ℝ)
        0 < b ∧ 0 < n ∧
        (∀ i z, D/2 ≤ ((S i ∩ S z).card:ℝ) → z ∈ P i) ∧
        (∀ i x, x∈S i → (1:ℝ)/b ≤ w i x ∧ w i x ≤ 4) ∧
        (∑ i, ((S i).card:ℝ)) ≤ (1+η)*(n:ℝ)*D ∧
        (∑ i, ∑ x∈S i, w i x) ≤ (1+η)*(n:ℝ)*D ∧
        (∑ i, ∑ x∈S i, ((S i).card:ℝ)/w i x) ≤ (1+η)*(n:ℝ)*D^2 ∧
        ((∑ i, ∑ x∈S i, ((S i).filter (fun y => ¬ S x ∩ S y ⊆ P i)).card : ℕ):ℝ) ≤ η*(n:ℝ)^2 := by
  classical
  let η' := min η (1/4)
  have hη' : 0 < η' := lt_min hη (by norm_num)
  have hηle : η' ≤ η := min_le_left _ _
  have hηsmall : η' ≤ 1/4 := min_le_right _ _
  filter_upwards [BookUpper.Params.eventual_inputs C hη'] with b hwB
  let r := 2*b+C
  let T := BookUpper.Params.cutoff r
  filter_upwards [hwB,eventually_gt_atTop (0:ℕ)] with n hwN hn
  intro D G hf S P w
  have hrT : 3*r+5≤T := BookUpper.Params.cutoff_ge _
  obtain ⟨hb,_,hcut,hweights,hB,hW,hR,hbad⟩ := hwN S (fun i x => #(wing G T i x))
    (fun i x hx => wing_le hf hrT (mem_nbr.mp hx))
    (by simpa [S,arcCount,esum] using total_wing_le hf hrT)
    (by simpa [S,arcCount,esum] using reciprocal_bound hf hrT)
  have hinst : (instDecidableEqFin n) = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hD : 0 < D := by dsimp [D]; positivity
  have hwing (i x) (hx : x∈S i) : w i x = (1+(#(wing G T i x):ℝ))/b := by
    change ((nbr G x ∩ partners G T i).card:ℝ)/b = _
    congr 1
    rw [hinst]
    exact_mod_cast card_adj_inter_partners T (mem_nbr.mp hx)
  have hArc : (arcCount G:ℝ) = ∑ i, ((S i).card:ℝ) := by simp [S,arcCount,esum]
  refine ⟨hb,hn,?_,?_,?_,?_,?_,?_⟩
  · intro i z hz
    apply mem_partners_of_codeg
    have hcodeg : (codeg G i z:ℝ) = ((S i ∩ S z).card:ℝ) := by
      dsimp only [S]; rw [hinst]; simp only [codeg,cn_eq_inter]
    have hlt : (T:ℝ) < ((S i ∩ S z).card:ℝ) := calc
      (T:ℝ) ≤ η'*D := hcut
      _ ≤ (1/4:ℝ)*D := mul_le_mul_of_nonneg_right hηsmall hD.le
      _ < D/2 := by linarith
      _ ≤ _ := hz
    rw [←hcodeg] at hlt; exact_mod_cast hlt
  · intro i x hx
    rw [hwing i x hx]
    exact ⟨div_le_div_of_nonneg_right (by linarith [show (0:ℝ) ≤ #(wing G T i x) by positivity]) hb'.le, (hweights i x hx).2⟩
  · exact hB.trans (by dsimp [D]; gcongr)
  · calc
      _ = ∑ i, ∑ x∈S i, (1+(#(wing G T i x):ℝ))/b := by
        apply sum_congr rfl; intro i _; apply sum_congr rfl; exact hwing i
      _ ≤ (1+η')*(n:ℝ)*D := hW
      _ ≤ _ := by dsimp [D]; gcongr
  · calc
      _ = ∑ i, ∑ x∈S i, ((S i).card:ℝ) / ((1+(#(wing G T i x):ℝ))/b) := by
        apply sum_congr rfl; intro i _; apply sum_congr rfl; intro x hx; rw [hwing i x hx]
      _ ≤ (1+η')*(n:ℝ)*D^2 := hR
      _ ≤ _ := by dsimp [D]; gcongr
  · have hbcast : ((esum G (fun i x => #(badPartners G T i x)):ℕ):ℝ) ≤
                 (1+r+4*(r:ℝ)*T)*(arcCount G:ℝ) := by exact_mod_cast esum_badPartners_le hf hrT
    rw [hArc] at hbcast
    have hbη := hbcast.trans hbad
    dsimp only [S,P]
    rw [hinst]
    convert! hbη.trans (show η'*(n:ℝ)^2 ≤ η*(n:ℝ)^2 by gcongr) using 1

end Erdos713.BookCount
