import Submission.SetupEdges

/-! Existence of the full §3 setup on an arbitrary finite simple graph. -/
namespace EG.Bands
open Finset OrderTools SetupConstruction
universe u

/-- Partition by *original* degree, reserving the two kinds of spokes before
classifying any primary edges. No separation or nonemptiness of bands is required. -/
theorem exists_setup {V : Type u} [DecidableEq V] [Fintype V] (E : EG.Ed V) (hs : EG.Simple E) :
    ∃ m, Nonempty (EG.Bands.Setup E m) := by
  let m := Fintype.card V + 1
  let W : Fin m → Finset V := band E
  have hW : Pairwise fun i j => Disjoint (W i) (W j) := disjoint_bands E m
  obtain ⟨H,c,f,hH,hfans,hsplit,hoff,hports⟩ := reserve E hs m
  let P := Port.fanPool univ (fun v => c v ∪ f v)
  let R := E \ P
  have hd (i : Fin m) (v : V) (hv : v ∈ W i) : (nbr R v).card ≤ K i := calc
    _ ≤ (nbr E v).card := card_le_card fun _ hw => mem_nbr.mpr (mem_sdiff.mp (mem_nbr.mp hw)).1
    _ ≤ _ := (mem_band.mp hv).2.le
  refine ⟨m, ⟨{
    W := W
    H := H
    A := ambient R W
    c := c
    f := f
    comp := compact R W
    far := sparse R W
    disjW := hW
    orderSum := ambient_bound hW hd
    smallH := hH
    fans := hfans
    split := hsplit
    off := hoff
    ports := hports
    own := own_subset R W
    compactOn := fun _ => inside_on _ _
    compactHits := compact_hits R W
    compactSize := fun i => compact_size i (hd i)
    farEnds := fun _ _ he => ⟨(sparse_info he).1, (sparse_info he).2.1⟩
    farOut := fun i v => sparse_out i v (hd i)
    farIn := sparse_in R W
    splitPrimary := disjoint_parts R W
    primaryDisj := ?_
    primarySub := ?_
    otherSmall := other_bound E P W (fun v hv => (off_band_low E v hv).le)
  }⟩⟩
  · simpa only [parts_eq] using (disjoint_primary R hW)
  · intro i
    rw [parts_eq]; exact primary_sub R W i

end EG.Bands
