import Submission.ClustersSplit
import Submission.ClustersHierarchy
import Submission.ClustersBudget

/-! Router construction. A balanced neighbor split supplies the reservoir
`U`; sparse cuts decompose it into expanding clusters and singleton dust.
Bound the *total* degree of high vertices outside `U` that cannot be labeled:
their edges into the dust are paid for at the dust end, and the other edges
are bounded by the number of clusters times the fan threshold. -/

namespace EG.Clustering
open Finset
variable {V : Type*} (G : SimpleGraph V)

open Classical in
private theorem cut_without_fans {F : Finset V} {C : Finset (Finset V)} {m : ℕ}
    (hlo : ∀ v ∈ F, ∀ R ∈ C, degIn G R v ≤ m) :
    cutSize G F (C.biUnion id) ≤ F.card * (C.card*m) := by
  classical
  have hdeg (v : V) (hv : v ∈ F) : degIn G (C.biUnion id) v ≤ C.card*m := by
    unfold degIn
    rw [filter_biUnion]
    calc
      _ ≤ ∑ R ∈ C, (R.filter (G.Adj v)).card := card_biUnion_le
      _ ≤ ∑ _R ∈ C, m := sum_le_sum (hlo v hv)
      _ = _ := by simp
  simpa [cutSize] using sum_le_sum hdeg

private theorem few_unlabelled {W U F : Finset V} {C : Finset (Finset V)} {k s : ℕ}
    (b : RouterBudget k W.card s) (hu : U ⊆ W) (p : ClusterCover G U (k^960) C)
    (hc : C.card ≤ k^45) (approx : ∀ X ⊆ W, cutSize G X W ≤ 2 * cutSize G X U + k^600*W.card)
    (hf : F ⊆ W) (hhi : ∀ v ∈ F, k^990 ≤ degIn G W v)
    (hlo : ∀ v ∈ F, ∀ R ∈ C, degIn G R v ≤ k^930) : 8 * F.card ≤ s := by
  classical
  let cost := W.card * k^975
  let K := C.biUnion id
  let D := U \ K
  have hku : K ⊆ U := biUnion_subset.mpr p.sub
  have hdu : D ⊆ U := sdiff_subset
  have hdust : cutSize G D U ≤ 2*cost := p.loss.trans (b.coverLoss U.card (card_le_card hu))
  have hsl : k^600*W.card ≤ cost := b.splitLoss
  have hD : cutSize G F D ≤ 5*cost := calc
    _ = cutSize G D F := cut_comm G _ _
    _ ≤ cutSize G D W := cut_mono_right G D hf
    _ ≤ 2 * cutSize G D U + k^600*W.card := approx D (hdu.trans hu)
    _ ≤ _ := by omega
  have hK : cutSize G F K ≤ cost := calc
    _ ≤ F.card * (C.card*k^930) := cut_without_fans G hlo
    _ ≤ W.card * (k^45*k^930) := Nat.mul_le_mul (card_le_card hf) (Nat.mul_le_mul_right _ hc)
    _ = cost := by rw [← pow_add]
  have hFU : cutSize G F U = cutSize G F D + cutSize G F K := calc
    _ = cutSize G F (D ∪ K) := congrArg _ (sdiff_union_of_subset hku).symm
    _ = _ := cut_union_right G F sdiff_disjoint
  have hFW := approx F hf
  have high : F.card*k^990 ≤ cutSize G F W := by simpa [cutSize] using sum_le_sum hhi
  have mass : F.card*k^990 ≤ 13*cost := by omega
  apply Nat.le_of_mul_le_mul_right (c := k^990) _ (Nat.pow_pos b.pos)
  calc
    (8*F.card)*k^990 = 8*(F.card*k^990) := Nat.mul_assoc _ _ _
    _ ≤ 8*(13*cost) := Nat.mul_le_mul_left _ mass
    _ ≤ _ := b.pruning

end EG.Clustering

namespace EG
open Finset Clustering

set_option exponentiation.threshold 2000 in
/-- Construct disjoint expanding router clusters and a large set of terminals
in `S`, each with a fan into its assigned cluster. -/
theorem makeRouters {V : Type*} [Fintype V] (G : SimpleGraph V) (W S : Finset V) (k : ℕ)
    (hk : Scale k S.card) (hS : S ⊆ W) (hW : W.card ≤ 3*S.card)
    (hhigh : S.card ≤ 2*(S.filter (fun v => k^990 ≤ degIn G W v)).card) :
    Nonempty (Routers G W S k) := by
  classical
  let H := S.filter (fun v => k^990 ≤ degIn G W v)
  have hHS : H ⊆ S := filter_subset _ _
  have b := scale_budget hk hW
  obtain ⟨U, hu, hor, approx⟩ := balanced_split G W H (k^600) (Nat.pow_pos b.pos) b.square
  obtain ⟨C, p⟩ := expanding_cover G U (k^960)
  have hc : C.card ≤ k^45 := Nat.le_of_mul_le_mul_right (c := k^960)
    (((ClusterCover.packed G p).trans (card_le_card hu)).trans b.packing) (Nat.pow_pos (a := k) (n := 960) b.pos)
  let N := H \ U
  let T := N.filter fun v => ∃ R ∈ C, k^930 ≤ degIn G R v
  let F := N \ T
  have htN : T ⊆ N := filter_subset _ _
  have hfN : F ⊆ N := sdiff_subset
  have hNH : N ⊆ H := sdiff_subset
  have hbad : 8 * F.card ≤ S.card := by
    apply few_unlabelled G b hu p hc approx (((hfN.trans hNH).trans hHS).trans hS)
    · intro v hv; exact (mem_filter.mp (hNH (hfN hv))).2
    · intro v hv R hR
      by_contra! hlt
      exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hfN hv, R, hR, hlt.le⟩)
  have hlarge : S.card ≤ 4*N.card := calc
    _ ≤ 2*H.card := hhigh
    _ ≤ _ := by change H.card ≤ 2*N.card at hor; omega
  have hcard : F.card + T.card = N.card := card_sdiff_add_card_eq_card htN
  have exists_label (v : V) (hv : v ∈ T) : ∃ R ∈ C, k^930 ≤ degIn G R v := (mem_filter.mp hv).2
  let label (v : V) := if hv : v ∈ T then (exists_label v hv).choose else ∅
  have good (v : V) (hv : v ∈ T) : label v ∈ C ∧ k^930 ≤ degIn G (label v) v := by
    simpa only [label, dif_pos hv] using (exists_label v hv).choose_spec
  exact ⟨{
    clusters := C, T := T, label := label, terminals := (htN.trans hNH).trans hHS
    sizeT := by omega
    label_mem := fun v hv => (good v hv).1
    inW := fun R hR => (p.sub R hR).trans hu
    isolated := fun R hR => Disjoint.mono (p.sub R hR) htN disjoint_sdiff
    separate := p.separate, count := hc, exp := p.expands
    fans := fun v hv => (good v hv).2 }⟩

end EG
