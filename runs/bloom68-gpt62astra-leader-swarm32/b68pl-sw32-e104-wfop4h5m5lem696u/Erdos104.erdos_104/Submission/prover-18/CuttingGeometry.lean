import Submission.SweepTagged
import Submission.CircleSweep

/-! Canonical bounded-complexity cells for cutting a real circle arrangement with guard lines. -/
noncomputable section
namespace Erdos104.CircleSweep
open Finset
open Sweep

lemma mark_order (C : Finset Pt) (hC : C.Nonempty) :
    ∃ (N : ℕ) (u : ℕ→ℝ) (k : C→ℕ),
      (∀ i j : ℕ, i<j → j≤N → u i < u j) ∧ ∀ v, k v ≤ N ∧ u (k v) = v.1.1 := by
  classical
  let U := C.image Prod.fst
  have m (v : C) : v.1.1 ∈ U := mem_image.mpr ⟨v.1,v.2,rfl⟩
  let e := U.orderIsoOfFin rfl
  let u (i:ℕ) : ℝ := if h : i<U.card then (e ⟨i,h⟩).val else 0
  let k (v : C) : ℕ := (e.symm ⟨v.1.1,m v⟩).val
  have hU : 0<U.card := card_pos.mpr (hC.image ..)
  refine ⟨U.card-1,u,k,?_,?_⟩
  · intro i j hij hj
    have hj' : j<U.card := by omega
    simp only [u,dif_pos (hij.trans hj'),dif_pos hj']
    exact e.strictMono (show (⟨i,hij.trans hj'⟩:Fin U.card) < ⟨j,hj'⟩ from hij)
  · intro v
    have hv : k v < U.card := (e.symm ⟨v.1.1,m v⟩).isLt
    refine ⟨by omega,?_⟩
    simp only [u,dif_pos hv]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨v.1.1,m v⟩)

def present {A : Type*} (D L R : Finset A) := D ⊆ R ∧ Disjoint R L
instance {A : Type*} [DecidableEq A] (D L R : Finset A) : Decidable (present D L R) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A finite cylinder family in the exact format used for Bernoulli double-sampling.
The auxiliary type is unbounded but the number of cells present in any sample is quadratic. -/
structure CuttingData (P G C : Finset Pt) where
  J : Type
  [cardJ : Fintype J]
  defs : J → Finset (Object P G)
  L : J → Finset (Object P G)
  H : C → Finset (Object P G)
  centers : J → Finset C
  sites : J → Finset P
  dl : ∀ j, Disjoint (defs j) (L j)
  d : ∀ j, (defs j).card ≤ 4
  h : ∀ v, (H v).card ≤ 2*(hits (Subtype.val : P→Pt) v.val).card
  local_sq : ∀ j, (centers j).card ≤ (L j).card^2
  count : ∀ R : Finset (Object P G), (∑ j, if present (defs j) (L j) R then 1 else 0 : ℝ) ≤
    261*(1+R.card+G.card)^2
  cover : ∀ R : Finset (Object P G), (∑ v : C, if Disjoint R (H v) then 1 else 0 : ℝ) ≤
    ∑ j, if present (defs j) (L j) R then ((centers j).card:ℝ) else 0
  few_sites : ∀ j, (sites j).card ≤ (L j).card
  all_hits : ∀ j v, v∈centers j → hits (Subtype.val : P→Pt) v.val ⊆ sites j
  side_eq : ∀ j v, v∈centers j → ∀ w, w∈centers j → ∀ g : G,
    affine g v.val.1 < v.val.2 ↔ affine g w.val.1 < w.val.2

attribute [instance] CuttingData.cardJ

set_option maxHeartbeats 2000000 in
theorem circle_cutting_data (P G C : Finset Pt) (hne : C.Nonempty)
    (hrich : ∀ v : C, 2≤(hits (Subtype.val : P→Pt) v.val).card) (hsl : ∀ j ∈ G, |j.1| ≤ 2)
    (havoid : ∀ j ∈ G, ∀ q ∈ C, ¬onLine j q)
    (hdn : ∀ q ∈ C, ∃ j ∈ G, affine j q.1 < q.2)
    (hup : ∀ q ∈ C, ∃ j ∈ G, q.2 < affine j q.1) : Nonempty (CuttingData P G C) := by
  classical
  let A := Object P G
  let : LinearOrder A := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  obtain ⟨s,hf,hg,hpair,hsize,hsite⟩ := choose_fn (Subtype.val : P→Pt) (Subtype.val : G→Pt) (Subtype.val : C→Pt)
    Subtype.val_injective Subtype.val_injective Subtype.val_injective (fun j=>hsl _ j.2) (fun j q=>havoid _ j.2 _ q.2)
  let f : A→ℝ→ℝ := fn (Subtype.val : P→Pt) (Subtype.val : G→Pt) s
  let H : C→Finset A := fun v=>block f v.val
  let Z : Finset A := guards
  obtain ⟨N,u,k,hu,hk⟩ := mark_order C hne
  let x (j : ℕ) := rank (fun i:A=>f i (u j))
  let J := Tagged N x Z
  let L (t:J) := t.cell.conflicts
  let S (t:J) : Finset P := (L t).toLeft.image Prod.fst
  have hx (j) : Function.Injective (x j) := rank_inj _
  have hflip (a b : A) : ((range N).filter (fun j=>x j a < x j b ∧ x (j+1) b < x (j+1) a)).card ≤ 28 :=
    rank_flip_le (f:=f) (fun i=>continuous_fn _ _ s i) hu hf a b
  have h2 (v) : 2≤(H v).card := (hrich v).trans (hsize v).1
  choose i hi using (fun v : C => card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (h2 v)))
  have hre (v:C) : x (k v) = rank (fun i:A=>f i v.val.1) := by simp only [x,(hk v).2]
  have hgmem (j:G) : (.inr j : A)∈Z := mem_map.mpr ⟨j,mem_univ _,rfl⟩
  have hlt (v:C) (b:A) (hb:b∈H v) {a : A} (h : f a v.val.1<v.val.2) : x (k v) a < x (k v) b := by
    rw [hre]; exact rank_lt_of_val_lt (h.trans_eq (mem_block.mp hb).symm)
  have hgt (v:C) (b:A) (hb:b∈H v) {a : A} (h : v.val.2<f a v.val.1) : x (k v) b < x (k v) a := by
    rw [hre]; exact rank_lt_of_val_lt ((mem_block.mp hb).trans_lt h)
  have hZ : Z.card=G.card := by simp [Z,guards]
  let centers (t:J) := t.marks k H
  refine ⟨{
    J := J
    defs := fun t=>t.cell.defs
    L := L
    H := H
    centers := centers
    sites := S
    dl := fun t=>t.cell.defs_disjoint
    d := fun t=>t.cell.card_defs_le
    h := fun v=>(hsize v).2
    local_sq := fun t=>t.marks_sq_le k H h2 hpair
    count := ?_
    cover := ?_
    few_sites := ?_
    all_hits := ?_
    side_eq := ?_
  }⟩
  · intro R
    have h := Tagged.sample_count (N:=N) (G:=Z) R 28 hx (fun a _ b _=>hflip a b)
    change (∑ t:J,if t.cell.appears R then 1 else 0:ℝ) ≤ _
    convert h using 1; rw [hZ]; ring
  · intro R
    apply Tagged.sample_cover k H (fun v=>(hk v).1) hx i hi hg _ _ _ R
    · intro v; obtain ⟨j,hj,havej⟩:=hdn v.val v.prop
      exact ⟨Sum.inr ⟨j,hj⟩,hgmem _,hlt v _ (hi v) havej⟩
    · intro v; obtain ⟨j,hj,havej⟩:=hup v.val v.prop
      exact ⟨Sum.inr ⟨j,hj⟩,hgmem _,hgt v _ (hi v) havej⟩
    · intro v; rw [hre]; exact block_convex f v.val
  · intro t
    exact Finset.card_image_le.trans <| Finset.card_map _ |>.ge.trans (show ((L t).toLeft.map Function.Embedding.inl).card ≤ (L t).card by
      apply card_le_card; intro a ha; obtain ⟨b,hb,rfl⟩ := mem_map.mp ha; simpa using hb)
  · intro t v hv j hj
    obtain ⟨b,hb⟩ := (hsite v j).mp hj
    have hm := (Tagged.mem_marks.mp hv).1
    have hl := Cell.subset_conflicts hm hb
    exact mem_image.mpr ⟨(j,b),by simpa [L] using hl,rfl⟩
  · intro t v hv w hw g
    have hguard := hgmem g
    have rel (v:C) (hv:v∈centers t) : affine ↑g v.val.1 < v.val.2 ↔ Sum.inr g ∈ t.sides := by
      rw [Tagged.mem_sides_iff hv (hi v) hguard]
      constructor
      · exact hlt (a:=Sum.inr g) v _ (hi v)
      · intro hr; rw [hre] at hr
        have hh : affine ↑g v.val.1 ≤ f (i v) v.val.1 := val_le_of_rank_lt hr
        exact lt_of_le_of_ne (hh.trans_eq (mem_block.mp (hi v))) (fun he=>havoid g g.2 v v.2 he.symm)
    exact (rel v hv).trans (rel w hw).symm

end Erdos104.CircleSweep
#print axioms Erdos104.CircleSweep.circle_cutting_data
