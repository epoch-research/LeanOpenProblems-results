import Submission.RootOK
import Submission.RootMass
import Submission.Lubell
import Submission.MaskInd

/-!
# Embedding finite trees from edge density

The obstruction of a rooted tree is its total Lubell missing mass over host darts.
Adjoining a new parent adds at most one unit of mass per host vertex; branches at
a common root contribute subadditively.  An unextendible leaf forces full mass.
-/

namespace Erdos548.Assembly
open SimpleGraph Finset
open RootMass6 Rooted
open scoped Classical

noncomputable def lubellKernel (W : Type*) : Kernel W where
  tau := Rank.loss
  anti X P R h := by
    refine Rank.avg_mono X _ _ ?_
    intro s hs
    by_cases hP : P s
    · simp [Rank.bad, h s hs hP, hP]
    · by_cases hR : R s <;> simp [Rank.bad, hP, hR]
  merge X P Q R _ hg := Rank.loss_subadd X P Q R hg
  piv X P _ := by
    change ∑ v ∈ X, (Rank.avg (X.erase v) (Rank.bad P) -
      Rank.avg (X.erase v) (fun s => Rank.bad P (insert v s))) ≤ 1
    rw [Rank.pivot]
    by_cases h0 : P ∅ <;> by_cases hX : P X <;> simp [Rank.bad, h0, hX]
  vanish X P h := by
    calc
      _ = Rank.avg X (fun _ => (0 : ℚ)) := Rank.avg_congr _ _ _ (by
        intro s hs; simp [Rank.bad, h s hs])
      _ = _ := Rank.avg_const ..
  full X P h := by
    calc
      _ = Rank.avg X (fun _ => (1 : ℚ)) := Rank.avg_congr _ _ _ (by
        intro s hs; simp [Rank.bad, h s hs])
      _ = _ := Rank.avg_const ..

theorem rooted_bound {V W : Type*} [Fintype W] (T : SimpleGraph V) (G : SimpleGraph W)
    (hT : T.IsAcyclic) (K : Kernel W) (U : Finset V) (r : V) (hr : r ∈ U) :
    mass G K (Realizes T G U r) ≤ ((U.card : ℚ) - 1) * Fintype.card W := by
  classical
  refine MaskInd.forest_induction T hT
    (fun A p => mass G K (Realizes T G A p) ≤ ((A.card : ℚ)-1)*Fintype.card W) ?_ ?_ ?_ U r hr
  · intro p
    have h := mass_zero G K (P := Realizes T G {p} p) fun u v _ S _ =>
      Realizes.single T G p u S
    simp [h]
  · intro B p b hpn hb hn hB
    have hm := mass_unary G K (P := Realizes T G B b) (R := Realizes T G (insert p B) p)
      (fun _ _ _ hsub h => h.mono hsub) (by
        intro u v huv S hS h
        apply Realizes.addRoot hpn hb hn huv _ h
        intro hu
        exact (mem_erase.mp (mem_erase.mp (hS hu)).2).1 rfl)
    calc
      _ ≤ _ := hm
      _ ≤ (Fintype.card W : ℚ) + ((B.card : ℚ) - 1) * Fintype.card W := add_le_add_right hB _
      _ = _ := by rw [card_insert_of_notMem hpn]; push_cast; ring
  · intro A B p hpA hpB hcap hc hA hB
    have hm := mass_merge G K (P := Realizes T G A p) (Q := Realizes T G B p)
      (R := Realizes T G (A ∪ B) p) (fun _ _ _ hs h => h.mono hs) (by
        intro u v _ S _ X hXS h1 h2
        have hj := Realizes.merge hpA hpB hcap hc (Finset.disjoint_sdiff : Disjoint X (S\X)) h1 h2
        exact hj.mono (union_subset hXS sdiff_subset))
    have hsize := card_union_add_card_inter A B
    rw [hcap, card_singleton] at hsize
    have hsQ : ((A ∪ B).card : ℚ) + 1 = (A.card : ℚ) + B.card := by exact_mod_cast hsize
    calc
      _ ≤ _ := hm
      _ ≤ ((A.card:ℚ)-1)*Fintype.card W + ((B.card:ℚ)-1)*Fintype.card W := add_le_add hA hB
      _ = _ := by linear_combination -(Fintype.card W : ℚ) * hsQ

/-- Erdős--Sós in the finite simple graph formulation. -/
theorem embed (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k:ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k+1))) (hT : T.IsTree) : T.IsContained G := by
  classical
  cases k with
  | zero =>
    let e : Fin (0+1) ↪ Fin n := Fin.castLEEmb hk
    exact ⟨⟨⟨e, fun {i j} hij => (hij.ne (Fin.ext (by omega))).elim⟩, e.injective⟩⟩
  | succ k =>
    by_contra h
    obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨r, hlr, hn⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
    let U : Finset (Fin (k+1+1)) := univ.erase l
    have hr : r ∈ U := mem_erase.mpr ⟨hlr.ne.symm, mem_univ r⟩
    have hu : l ∉ U := notMem_erase _ _
    have hc : U.card = k+1 := by simp [U]
    let K := lubellKernel (Fin n)
    have hfull := mass_full G K (P := Realizes T G U r) (by
      intro u v huv S hS hreal
      have hvn : v ∉ S := by
        intro hv
        have hw := hS hv
        simp [ground] at hw
      have hplus := Realizes.addRoot hu hr (fun i _ ha => hn i ha) huv.symm hvn hreal
      have heq : insert l U = univ := insert_erase (mem_univ l)
      rw [heq] at hplus
      exact h hplus.of_univ)
    have hb := rooted_bound T G hT.isAcyclic K U r hr
    rw [hfull,hc,Fintype.card_fin] at hb
    push_cast at hb H
    linarith

end Erdos548.Assembly
