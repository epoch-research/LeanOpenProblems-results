import Submission.EG184.Region
import Submission.EG184.Boundary
import Submission.EG184.Proxy
import Submission.EG184.Bulk
import Submission.EG184.Box
import Submission.EG184.Payment
import Submission.EG184.InductionDefs

/-!
# Putting the dense reduction together

Combine light boundary pairs and proxy lifts **before** using any of the region's
internal edges. The bulk payment counts each resulting job once. Those internal
edges are then removed from the box to which the two-bin argument is applied.
The exterior proxy and the small leftover bin graph have total order strictly
smaller than the original graph; all other costs are charged to the lost order.
-/

namespace EG184
open SimpleGraph
universe u

private theorem savings {n R k s d a : ℕ} (hR : 100 ≤ R) (hk : 10000 ≤ k)
    (hS : n ≤ R*s) (hsn : s ≤ n) (hd : d*R^70 ≤ 2*n)
    (hbox : 1000*k^99*R^122 ≤ n) (ha : a ≤ k^94) :
    n-s+d+1+a < n ∧ s ≤ 2*(n-(n-s+d+1+a)) := by
  have rp : 0 < R := by omega
  have kp : 0 < k := by omega
  have dl : 16*R ≤ R^70 := calc
    _ ≤ R*R := Nat.mul_le_mul_right _ (by omega)
    _ = R^2 := by rw [sq]
    _ ≤ _ := Nat.pow_le_pow_right rp (by decide)
  have hd' : (16*d)*R ≤ (2*s)*R := calc
    _ = d*(16*R) := by ring
    _ ≤ d*R^70 := Nat.mul_le_mul_left _ dl
    _ ≤ 2*n := hd
    _ ≤ 2*(R*s) := Nat.mul_le_mul_left 2 hS
    _ = _ := by ring
  have d8 := Nat.le_of_mul_le_mul_right hd' rp
  have aux : 1000*k^99*R ≤ s*R := calc
    _ ≤ 1000*k^99*R^122 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) R)
    _ ≤ n := hbox
    _ ≤ R*s := hS
    _ = _ := Nat.mul_comm ..
  have ka := Nat.le_of_mul_le_mul_right aux rp
  have apos := pow_pos kp 99
  have ac := ha.trans (Nat.pow_le_pow_right kp (by decide : 94 ≤ 99))
  omega

open Classical in
private theorem retire {V : Type u} [Fintype V] (G : SimpleGraph V)
    (S P : Finset V) (R k B : ℕ) :
    let n := Fintype.card V
    (100 ≤ R ∧ n ≤ R*S.card ∧ R^200 ≤ n ∧ 10000 ≤ k ∧ n ≤ k^100 ∧ 1000*k^99*R^122 ≤ n) →
    S ⊆ P → P.card ≤ B*S.card → ExpOn G S ((n:ℝ)/(R:ℝ)^2) →
    (∀ x ∈ P \ S, (n:ℝ)/(R:ℝ)^120 ≤ (nb G x S).card) →
    (∀ y ∉ P, ((nb G y S).card:ℝ) ≤ (n:ℝ)/(R:ℝ)^80) → Reduces G (2*(10+22*B)) := by
  classical
  let n := Fintype.card V
  let T := n/R^10
  intro _ ⟨hR,hnS,hR200,hk,hnk,hbox⟩ hSP hPS hex hinner hout
  obtain ⟨D, _, hDS, hD, hX, H, a, bs, hEdge, _, hTag, _, hBjobs, hBn, hAn, hload, _, _, hBlen⟩ :=
    boundary_decomposition G S P R hSP hR hR200 hnS hout
  let L := S \ D
  let X := ↥Lᶜ
  have disj : Disjoint (L : Set V) (Set.range (Subtype.val : X → V)) := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨w,rfl⟩
    exact (Finset.mem_compl.mp w.property) hx
  obtain ⟨b, ps, heP, hcP, hPjobs, hPn, hpLoad⟩ :=
    proxy_lift H (Subtype.val : X → V) Subtype.val_injective L disj a
      (fun y x hy ↦ (hTag y x hy).2.1)
  let jobs := bs ++ ps
  have pos : 0 < R := by omega
  have hT : 1 ≤ T := (Nat.le_div_iff_mul_le (pow_pos pos 10)).mpr (by
    simpa only [one_mul] using (Nat.pow_le_pow_right pos (by decide : 10 ≤ 200)).trans hR200)
  have fit : ∀ j ∈ jobs, j.Fits L := by
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact (hBjobs j h).1
    · exact (hPjobs j h).2
  have lens : ∀ j ∈ jobs, j.segs.length ≤ T := by
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact (hBjobs j h).2.1
    · exact (hPjobs j h).1.trans_le hT
  have num : jobSize jobs * R^80 ≤ 2*n^2 := by
    have h₁ : jobSize ps * R^80 ≤ n^2 := (Nat.mul_le_mul_right _ hPn).trans hAn
    have h₂ : jobSize bs * R^80 ≤ n^2 := hBn
    simpa only [jobs,jobSize,List.map_append,List.sum_append,Nat.add_mul,two_mul] using
      (Nat.add_le_add h₂ h₁)
  have load (v : V) : (jobEnds jobs).count v ≤ 2*T := by
    have h := add_le_add (hload v).2 ((hpLoad v).trans (hload v).1)
    simpa only [jobs,jobEnds,← Multiset.coe_add,Multiset.add_bind,Multiset.count_add,two_mul] using h
  obtain ⟨U, hUG, hUL, hDelta, hBulk⟩ :=
    bulk_payment (G := G) (S := S) (D := D) jobs hR hR200 hex hD fit lens num load
  let J : SimpleGraph P := (box G S P \ U).induce (P : Set V)
  obtain ⟨heJ,hJ,hP2⟩ := box_residual (G := G) (S := S) (P := P) (R := R) (k := k) U
    hSP hR hR200 hnS hk hnk hbox hex hinner hUG
    (fun x y h ↦ ⟨(Finset.mem_sdiff.mp (hUL x y h).1).1, (Finset.mem_sdiff.mp (hUL x y h).2).1⟩) hDelta
  obtain ⟨A,F,hA,hPay⟩ := bin_payment (V := P) J hk
    (show Fintype.card P ≤ k^100 by simpa only [Fintype.card_coe] using (Finset.card_le_univ P).trans hnk)
    (by simpa only [Fintype.card_coe] using hP2) hJ
  let eJ := J.edgeFinset.val.map (Sym2.map (Subtype.val : P → V))
  have hrel : G.edgeFinset.val = eJ + b + (jobEdges jobs + U.edgeFinset.val) := calc
    _ = (box G S P).edgeFinset.val +
        (H.edgeFinset.val.map (Sym2.map (Subtype.val : X → V)) + tagEdges Subtype.val a) + jobEdges bs :=
        by rw [hEdge]; ac_rfl
    _ = (eJ + U.edgeFinset.val) + (b + jobEdges ps) + jobEdges bs := by rw [heJ, heP]
    _ = _ := by simp only [jobEdges,jobs,← Multiset.coe_add,Multiset.add_bind]; ac_rfl
  have hJmap : cost eJ ≤ q J := by
    rw [q_eq_cost_edgeFinset J]; exact cost_map_le _ Subtype.val_injective _
  have hcost : q G ≤ q (proxy H a) + q F + (10+22*B)*S.card := by
    have hsum : q G ≤ (cost eJ + cost b) + cost (jobEdges jobs + U.edgeFinset.val) := by
      rw [q_eq_cost_edgeFinset, hrel]
      exact (cost_add_le ..).trans (Nat.add_le_add_right (cost_add_le ..) _)
    have hjlen : jobs.length = bs.length + ps.length := List.length_append
    rw [Fintype.card_coe] at hPay
    have h22 := Nat.mul_le_mul_left 22 hPS
    rw [Nat.add_mul, Nat.mul_assoc] ; omega
  have horder : Fintype.card (Option X) = n-S.card+D.card+1 := by rw [Fintype.card_option, hX]
  have hs := savings hR hk hnS (Finset.card_le_univ S) hD hbox hA
  refine ⟨Option X, A, inferInstance, inferInstance, proxy H a, F, ?_, ?_⟩
  · rw [horder, Fintype.card_coe]; exact hs.1
  · rw [horder,Fintype.card_coe]
    refine hcost.trans (Nat.add_le_add_left ?_ _)
    simpa only [mul_left_comm, mul_assoc] using Nat.mul_le_mul_left (10+22*B) hs.2

open Classical in
theorem dense_reduction : ∃ C N0 : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    N0 ≤ n → (n:ℝ)^2 ≤ G.edgeFinset.card * (Real.log n)^8 → Reduces G C := by
  obtain ⟨B,N0,h⟩ := exists_region.{u}
  refine ⟨2*(10+22*B),N0,?_⟩
  intro V _ G n hn hd
  obtain ⟨S,P,R,k,hs,hsp,hps,hex,hi,ho⟩ := h G hn hd
  exact retire G S P R k B hs hsp hps hex hi ho

end EG184
