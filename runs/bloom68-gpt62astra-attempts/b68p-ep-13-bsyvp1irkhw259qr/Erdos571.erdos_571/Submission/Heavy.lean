import Submission.HeavyArms
import Submission.HeavyPoles
import Submission.HeavyFit

/-! The heavy-path bound with two short anchors. -/
namespace T571
open Finset SimpleGraph HeavyAux
open scoped Classical

/-- A positive density of heavy capped fibers forces the anchored stretch,
with a private path of length `m+1` for every edge label of the diagram. -/
theorem heavy (D : Diagram) (m : ℕ) : Heavy D m := by
  classical
  intro j K F A hj hjm hA
  let s := Fintype.card D.V + Fintype.card D.E + 1
  let h := m+1-j
  let M := budget D m
  let C := denom j K F A
  let q := 2^h*C
  let L := q*(M+h+2) + (2*q)^s*(2*s+2+1) + 2
  let B := 2*L*C^2*(F+1) + (j+1)*((M+h)*F)
  let d₀ := (2*q)*(2+s+1) + 1
  refine ⟨B,d₀,?_⟩
  intro X inst ne G c d hc hg hd free P hp caps big
  by_contra! hbig
  have hd' : 0 < d := (show 0 < d₀ by dsimp [d₀]; omega).trans_le hd
  obtain ⟨w,a,b,ha,hb,hdegA,hdegB,hcols⟩ := dense_pair hj hd' hg
    (L := L) (B := B) (by change 2*L*C^2*(F+1) ≤ _; exact Nat.le_add_right ..) P hp caps big hbig
  let S := G.neighborFinset w
  have H : HighPair G L a b := ⟨ha,hb,hdegA,fun y hy ↦ by
    simpa only [row,col,G.adj_comm y] using hdegB y hy⟩
  have hbase (y : X) (hy : y ∈ b) : S.card ≤ C*(col S (Link G j (M+h)) y).card := by
    apply (hcols y hy).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro x hx
    obtain ⟨hx,hr⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,rich_link hp caps (show (j+1)*((M+h)*F) ≤ B from Nat.le_add_left ..) hr⟩
  obtain ⟨U,V,H',hdens⟩ := extend_layers S a b j C L M h H hbase (by change q*(M+h+2) ≤ L; dsimp [L]; omega)
  have hlen : j+h = m+1 := by dsimp [h]; omega
  rw [hlen] at hdens
  obtain ⟨z,hz⟩ := H'.right_nonempty
  have hU : 1 < U.card := (show 1 ≤ L by dsimp [L]; omega).trans_lt
    ((H'.right_deg z hz).trans_le (card_filter_le ..))
  obtain ⟨v,hv,hvw'⟩ := exists_mem_notMem_of_card_lt_card (s := {w}) (t := U) (by simpa using hU)
  have hvw : v ≠ w := by simpa using hvw'
  let T := row V G.Adj v
  let Z : Finset X := {w,v}
  have hZ : Z.card = 2 := card_pair hvw.symm
  have hq : 0 < q := by dsimp [q,C,denom]; positivity
  have hS : (2*q)*(Z.card+s+1) ≤ S.card := calc
    _ ≤ d₀ := by rw [hZ]; exact Nat.le_succ _
    _ ≤ d := hd
    _ ≤ _ := (hg w).1.trans_eq (card_neighborFinset_eq_degree ..).symm
  have hT : (2*q)^s*(2*s+Z.card+1) ≤ T.card := by
    rw [hZ]
    exact (show (2*q)^s*(2*s+2+1) ≤ L by dsimp [L]; omega).trans (H'.left_deg v hv).le
  obtain ⟨I,hIS,J,hJT,hIc,hJc,hIZ,hJZ,hIJ,hlink⟩ :=
    pole_rectangle S T Z (Link G (m+1) M) s q hq hS hT (fun y hy ↦ hdens y (mem_filter.mp hy).1)
  exact free (rectangle_fit D m hc w v hvw.symm I J (by rw [hIc]; dsimp [s]; omega)
    (by rw [hJc]; dsimp [s]; omega) hIZ hJZ hIJ
    (fun x hx ↦ (mem_neighborFinset ..).mp (hIS hx)) (fun y hy ↦ (mem_filter.mp (hJT hy)).2) hlink)

end T571
