import Submission.E713.PrismCutDefs
import Submission.E713.PPNConfigurations
import Submission.E713.PPNScale

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Pruning large codegrees under the maximum degree bound

Count light packed triples in edge-disjoint marked books on the original
host, using `h = n`. Only the certificate is colored: the graph returned by
pruning deletes precisely the marked edges of a maximal packing.
-/
noncomputable section
open Finset SimpleGraph Filter Topology
open scoped Classical
namespace Erdos713Partial.Prism
open PPN

/-- A uniform estimate for *any* packing, before choosing a maximal one. -/
private theorem book_estimate (pb : PairedBound) (cut : CutLemma) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ}, 1 ≤ n → 4 ≤ pages n → ∀ {G : SimpleGraph (Fin n)}
      {B : Finset (Book (Fin n))}, Packing G (pages n) B → J.Free G →
      (Dmax G : ℝ) ≤ (n:ℝ)^(1/2+1/100 : ℝ) →
      (B.card : ℝ)*(pages n : ℝ)^2 ≤ K*(n:ℝ)^(9/5 : ℝ) := by
  obtain ⟨K,hK,paired⟩ := pb
  let F := (48*5^8 : ℝ)
  have hF : 0 < F := by norm_num [F]
  refine ⟨F*K*4000000000,by positivity,?_⟩
  intro n hn hs G B P free thin
  have hd := factor_pos hn
  have hL : 0 < limit n := Nat.mul_pos (by decide) hd
  obtain ⟨c,lower,cap⟩ := cut_entries cut P free hs hd (degree_fits hn thin)
  rw [Nat.card_fin] at cap
  have hm := paired G (entries (L := limit n) P hs c) (by omega : 0 < n) hL hL
    (by omega : 0 < pages n) free cap
  have hlo : (B.card : ℝ)*(pages n:ℝ)^2 ≤ F*Nat.card (Kept B (limit n) c) := by
    dsimp only [F]; exact_mod_cast lower
  calc
    _ ≤ F*Nat.card (Kept B (limit n) c) := hlo
    _ ≤ F*(K*(4000000000*(n:ℝ)^(9/5 : ℝ))) := mul_le_mul_of_nonneg_left
      (hm.trans (mul_le_mul_of_nonneg_left (paired_scale hn) hK.le)) hF.le
    _ = _ := by ring

/-- In a thin prism-free graph the union of a maximal packing of
`K₂,⌈n^(1/3)⌉` costs `o(n^(3/2))` edges. -/
theorem prunes_of_paired (pb : PairedBound) (cut : CutLemma) : Prunes := by
  obtain ⟨K,hK,boundBooks⟩ := book_estimate pb cut
  intro ε hε
  have grows : Tendsto (fun n : ℕ ↦ (n:ℝ)^(1/30 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/30)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),eventually_pages,
    grows.eventually (eventually_ge_atTop (2*K/ε))] with n hn hs hg
  intro G free thin
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpages : 0 < pages n := by omega
  obtain ⟨B,P,H,hHG,hcap,hdel⟩ := maximal_packing G (pages n) hpages
  have hm := boundBooks hn hs P free thin
  have hk : 2*K ≤ ε*(n:ℝ)^(1/30 : ℝ) := by simpa only [mul_comm ε] using (div_le_iff₀ hε).mp hg
  have cost : 2*(B.card:ℝ)*(pages n:ℝ) ≤ ε*(n:ℝ)^(3/2 : ℝ) := by
    apply le_of_mul_le_mul_right (a := (pages n:ℝ)) _ (by exact_mod_cast hpages)
    calc
      _ = 2*((B.card:ℝ)*(pages n:ℝ)^2) := by ring
      _ ≤ 2*(K*(n:ℝ)^(9/5 : ℝ)) := by gcongr
      _ = 2*K*(n:ℝ)^(9/5 : ℝ) := by ring
      _ ≤ (ε*(n:ℝ)^(1/30 : ℝ))*(n:ℝ)^(9/5 : ℝ) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = (ε*(n:ℝ)^(3/2 : ℝ))*(n:ℝ)^(1/3 : ℝ) := by
        rw [mul_assoc,mul_assoc,← Real.rpow_add hp,← Real.rpow_add hp]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pages_lower n) (by positivity)
  refine ⟨H,hHG,?_,?_⟩
  · exact (show (umax H : ℝ) ≤ pages n by exact_mod_cast hcap.trans (Nat.sub_le ..)).trans (pages_upper hn)
  · have h : (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + 2*(B.card:ℝ)*(pages n:ℝ) := by exact_mod_cast hdel
    exact h.trans (add_le_add_right cost _)

end Erdos713Partial.Prism
