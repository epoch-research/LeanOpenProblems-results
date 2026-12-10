import Submission.PDNice
import Submission.PDShadowPack
import Submission.PDPackedGraph

/-! # From bounded tagged path fibers to an extremal bound on a smaller graph -/

namespace Erdos571

open SimpleGraph Function

open Classical in
private lemma pdCard_subtype_filter_le {A : Type*} (S : Finset A) (Q : A → Prop) :
    (Finset.univ.filter (fun i : S ↦ Q i.val)).card ≤ (S.filter Q).card := by
  classical
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun i hi ↦ Finset.mem_filter.mpr ⟨i.property, (Finset.mem_filter.mp hi).2⟩)
    Subtype.val_injective.injOn

/-- Recover the central paths, separate their roles and discard collisions. Their
endpoint pairs form a subgraph on the neighbors of the tags, free of the old pattern. -/
theorem pd_extremal_of_tagged {V : Type*} {F : SimpleGraph V} {χ : V → Bool}
    {n L d B C : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {x y : Fin n} {S : Finset (PDW (Fin n) (L+2))}
    (hL : 0 < L) (hF : F.Connected) (hχ : ∀ ⦃v w⦄, F.Adj v w → χ v ≠ χ w)
    (hfree : (pathDens F χ L).Free G) (hs : PDTagged G L d B C x y S) :
    ∃ m ≤ G.degree x + G.degree y,
      d^(L+2) ≤ n*C*(3^(L-1+2)*(2+B*((L-1)+1)^2)) * extremalNumber m F := by
  classical
  let ia : Fin (L+2+1) := ⟨1, by omega⟩
  let ib : Fin (L+2+1) := ⟨L+1, by omega⟩
  let im (k : Fin (L-1)) : Fin (L+2+1) := ⟨k.val+2, by omega⟩
  let a (w : S) := w.val ia
  let b (w : S) := w.val ib
  let mid (w : S) (k : Fin (L-1)) := w.val (im k)
  have pi (w : S) : Injective w.val := (mem_pdPaths.mp (hs.paths w.prop)).2
  have hab (w : S) : a w ≠ b w := (pi w).ne (by
    intro he
    have h := congrArg Fin.val he
    change 1=L+1 at h
    omega)
  have hmab (w : S) (k : Fin (L-1)) : mid w k ≠ a w ∧ mid w k ≠ b w := by
    constructor <;> apply (pi w).ne <;> intro he <;> have h := congrArg Fin.val he <;>
      first | (change k.val+2=1 at h; omega) | (change k.val+2=L+1 at h; omega)
  have hmid (w : S) : Injective (mid w) := by
    intro k k' he
    apply Fin.ext
    have h := congrArg Fin.val (pi w he)
    change k.val+2=k'.val+2 at h
    omega
  obtain ⟨T, hsize, hT⟩ := pd_packing (B:=B) a b mid hab hmab hmid (by
    intro k v
    have h := pdCard_subtype_filter_le S (fun w ↦ w (im k) = v)
    have h' := hs.pin (k.val+2) (by omega) (by omega) v
    refine le_trans (b:=_) ?_ h'
    convert! h) (by
    intro u v
    have h := pdCard_subtype_filter_le S (fun w ↦ w ia = u ∧ w ib = v)
    refine le_trans (b:=_) ?_ (hs.pair u v)
    convert! h)
  let p (i : T) : PDW (Fin n) L := pdSeg i.val.val 1 L (by omega)
  have peq (i : T) (k : Fin (L-1)) : p i (pdLiftIndex k) = mid i.val k := by
    apply congrArg i.val.val
    apply Fin.ext
    change 1+(k.val+1) = k.val+2
    omega
  let P : PDPackedData G x y L T := {
    p := p
    u := fun i ↦ a i.val
    v := fun i ↦ b i.val
    mem_paths := fun i ↦ pdSeg_mem_paths (hs.paths i.val.prop) 1 L (by omega)
    first := fun _ ↦ rfl
    last := fun i ↦ by
      apply congrArg i.val.val
      exact Fin.ext (Nat.add_comm ..)
    adj_u := fun i ↦ by
      rw [← (hs.ends _ i.val.prop).1]
      exact mem_pdWalks.mp (mem_pdPaths.mp (hs.paths i.val.prop)).1 ⟨0, by omega⟩
    adj_v := fun i ↦ by
      rw [← (hs.ends _ i.val.prop).2]
      exact (mem_pdWalks.mp (mem_pdPaths.mp (hs.paths i.val.prop)).1 ⟨L+1, by omega⟩).symm
    avoid := fun i k ↦ by
      obtain ⟨hx,hy⟩ := hs.ends _ i.val.prop
      rw [← hx, ←hy]
      constructor <;> apply (pi i.val).ne <;> intro he <;> have h := congrArg Fin.val he <;>
        change 1+k.val = _ at h <;> simp at h <;> omega
    sep := fun i j ↦ (hT _ i.prop _ j.prop).1
    mid_inj := by
      rintro ⟨i,k⟩ ⟨j,q⟩ he
      change p i (pdLiftIndex k) = p j (pdLiftIndex q) at he
      rw [peq, peq] at he
      obtain ⟨hij,hkq⟩ := (hT _ i.prop _ j.prop).2.2.1 k q he
      exact Prod.ext (Subtype.ext hij) hkq
    mid_sep := fun i k j ↦ by
      rw [peq]
      exact ⟨((hT _ j.prop _ i.prop).2.1 k).1.symm, ((hT _ j.prop _ i.prop).2.1 k).2.symm⟩
    pair_inj := fun i j he ↦ Subtype.ext ((hT _ i.prop _ j.prop).2.2.2
      (congrArg Prod.fst he) (congrArg Prod.snd he)) }
  obtain ⟨m,hm,he⟩ := pd_bound_of_pathfamily hL hF hχ hs.ne P hfree
  simp only [Fintype.card_coe] at he hsize
  refine ⟨m,hm,hs.dense.trans ?_⟩
  rw [Nat.mul_assoc (n*C)]
  exact Nat.mul_le_mul_left _ (hsize.trans (Nat.mul_le_mul_left _ he))

end Erdos571
