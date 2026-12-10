import Submission.EG.Rows
import Submission.EG.PathPrep
import Submission.EG.NearRowsRoute
import Submission.EG.NearRowsAssembly
import Submission.EG.NearRowsAccount

/-! Close the labels of each path of a bounded partition using a short return
route of fresh reserve edges. These rows can then be linked through common
neighbors without having to use any more edges internal to the reserve. -/

namespace EG
namespace NearRows

/-- Used bridges cost at most `t * q^100` edges. Within a row there are at
most `2 * q^100` ports to avoid, each excluding at most `r` choices. -/
private theorem room {q t r : ℕ} (hq : 2 ≤ q) (ht : t ≤ q^10001) (hr : r ≤ q^7800) :
    t * q^100 + 2 * q^100 * r < q^10300 := by
  have h₁ : 1 ≤ q := (by decide : 1 ≤ 2).trans hq
  have hfirst := Nat.mul_le_mul_right (q^100) ht
  rw [← pow_add] at hfirst
  have hsecond := Nat.mul_le_mul (Nat.mul_le_mul_right (q^100) hq) hr
  rw [← pow_succ', ← pow_add] at hsecond
  have hcomp : q^(100 + 1 + 7800) ≤ q^(10001 + 100) := pow_le_pow_right' h₁ (by decide)
  have hsum := Nat.add_le_add hfirst (hsecond.trans hcomp)
  rw [← two_mul] at hsum
  have hbudget := hsum.trans (Nat.mul_le_mul_right _ hq)
  rw [← pow_succ'] at hbudget
  exact hbudget.trans_lt (pow_lt_pow_right₀ (show 1 < q from hq) (by decide : (10001 + 100) + 1 < 10300))

end NearRows

open NearRows in
/-- Partition near edges into paths and extend each path to a joined row. The
original path ends contribute at most two units of load per vertex. All other
ends belong to distinct simple reserve edges and contribute at most `R.card`. -/
theorem near_rows {q : ℕ} (hq : 2^10000 ≤ q) {W D R : Finset ℕ} {E A : Edges} {f : ℕ → ℕ}
    (ht : W.card ≤ q^10001) (hE : On W E) (hD : D ⊆ W) (hR : R ⊆ W) (hdr : Disjoint D R)
    (hr : R.card ≤ q^7800) (hf : ∀ x ∈ D ∪ R, f x < q^100) (ha : A ⊆ inside D E)
    (hc : ∀ e ∈ A, (coarse (q^10300) f R E).Reachable (f e.1) (f e.2)) :
    ∃ rs : List Row, rs.length ≤ D.card ∧ A ⊆ unitEdges rs ∧
      RowsOK rs (D ∪ R) f (A ∪ inside R E) (q^100+1) (q^7800+2) := by
  have hq₂ : 2 ≤ q := (le_self_pow₀ (by decide : 1 ≤ (2 : ℕ)) (by decide : (10000 : ℕ) ≠ 0)).trans hq
  have hM : 0 < q^10300 := pow_pos ((by decide : 0 < 2).trans_le hq₂) _
  have hA : On D A := by
    intro e he
    obtain ⟨heE, hx, hy⟩ := Finset.mem_filter.mp (ha he)
    exact ⟨hx, hy, (hE e heE).2.2⟩
  obtain ⟨P, hP, hv, hd, hcov, hends⟩ := path_partition_bounded hA
  have route (p : List ℕ) (hp : p ∈ P) :
      ∃ w : (coarse (q^10300) f R E).Walk (f (p.getLastD 0)) (f (p.headD 0)), w.length ≤ q^100 := by
    have h := hv p hp
    have hn : p ≠ [] := by rintro rfl; simp at h
    have hlast : p.getLastD 0 ∈ p := by
      simpa only [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hn, Option.getD_some]
        using List.getLast_mem hn
    apply short_return hM (fun v hR' => hf v (Finset.mem_union_right _ hR'))
      (hf _ (Finset.mem_union_left _ (h.2.2 (List.mem_toFinset.mpr hlast))))
    intro e he
    apply hc e
    rw [← hcov]
    exact mem_parts.mpr ⟨p, hp, he⟩
  have htotal : (D ∪ R).card ≤ q^10001 := (Finset.card_le_card (Finset.union_subset hD hR)).trans ht
  have hsmall : P.length ≤ q^10001 := (hP.trans (Finset.card_le_card Finset.subset_union_left)).trans htotal
  obtain ⟨ts, a⟩ := allocate hE (room hq₂ hsmall hr) route
  have hperm := segments_perm ts
  rw [a.paths] at hperm
  obtain ⟨hcover, hdisj, hsub⟩ := account_edges hperm hdr ha hd hcov a.distinct a.all_good
  have hlen : ts.length = P.length := by simpa only [List.length_map] using congrArg List.length a.paths
  refine ⟨ts.map asRow, by rwa [List.length_map, hlen], hcover, ⟨?_, hdisj, hsub, ?_⟩⟩
  · intro r hr'
    obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hr'
    exact row_valid hdr (a.runs t ht') (hv _ (a.paths ▸ List.mem_map_of_mem (f := Prod.fst) ht'))
  · intro v
    calc
      _ ≤ pathEndpointCount P v + R.card := account_load hperm a.distinct a.all_good v
      _ ≤ 2 + q^7800 := Nat.add_le_add (hends v) hr
      _ = _ := Nat.add_comm ..

end EG
