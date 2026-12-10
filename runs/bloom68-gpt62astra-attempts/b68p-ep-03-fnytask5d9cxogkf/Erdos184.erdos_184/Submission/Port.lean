import Submission.PortPack
import Submission.PathBound

/-!
# Bounded-degree compact-edge closure (§5)

`compact_edge_closure` works with the *free* candidate neighbours of the eligible owners.
It never pays the entire candidate pool. The chosen edge set is disjoint from the primary
edges and the `Pay` certificate covers exactly their union. No cap is imposed on incoming
spokes at hubs. `Port.close_paths` is the version for a particular path certificate (with
its paid pieces retained); it does not require any bound on the number of pieces supplied.
-/
namespace EG.Port
open Finset OrderTools
universe u
variable {V : Type u} [DecidableEq V] [Fintype V]

/-- Only the active owners' free fan lists count. For these owners the orientation of
any candidate *physical edge* is unique, since precisely its head is in `H`. -/
def Ledger (E U : Ed V) (W H : Finset V) (g : V → Finset V) (D : ℕ) : Prop :=
  Disjoint E U ∧ U ⊆ fanPool (W\H) g ∧ ∀ w ∉ H, (nbr U w).card ≤ D

omit [Fintype V] in
theorem fanPool_avoids {E : Ed V} {W H : Finset V} {g : V → Finset V} (ha : Avoids E H)
    (hg : ∀ w ∈ W\H, g w ⊆ H) : Disjoint E (fanPool (W\H) g) := by
  apply Finset.disjoint_left.mpr; intro e he hf
  obtain ⟨w,hw,hh⟩ := mem_biUnion.mp hf; obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
  exact (ha _ _ he).2 (hg w hw hv)

/-- Explicit accounting of the untouched reservoir, for a later cleanup call. -/
theorem Ledger.unused {E U : Ed V} {W H : Finset V} {g : V → Finset V} {D : ℕ}
    (hl : Ledger E U W H g D) (ha : Avoids E H) (hg : ∀ w ∈ W\H, g w ⊆ H) :
    let R := fanPool (W\H) g
    Disjoint (E ∪ U) (R \ U) ∧ (E ∪ U) ∪ (R \ U) = E ∪ R := by
  exact ⟨disjoint_union_left.mpr ⟨(fanPool_avoids ha hg).mono_right sdiff_subset,disjoint_sdiff⟩,
    by rw [union_assoc,union_sdiff_of_subset hl.2.1]⟩

/-- Used *outgoing* heads. In particular this is empty at a hub even if the hub has
received many incoming spokes. -/
def usedHeads (U : Ed V) (W H : Finset V) (w : V) := if w ∈ W\H then nbr U w else ∅

/-- Per-tail ledger, including an exact row description of the remaining candidates. -/
theorem Ledger.rows {E U : Ed V} {W H : Finset V} {g : V → Finset V} {D : ℕ}
    (hl : Ledger E U W H g D) (hg : ∀ w ∈ W\H, g w ⊆ H) :
    let used := usedHeads U W H
    (∀ w, used w ⊆ g w ∧ (used w).card ≤ D) ∧ U = fanPool (W\H) used ∧
      fanPool (W\H) g \ U = fanPool (W\H) (fun w => g w \ used w) := by
  have eqn (w : V) (hw : w ∈ W\H) : usedHeads U W H w = nbr U w := if_pos hw
  refine ⟨?_,Subset.antisymm ?_ ?_,Subset.antisymm ?_ ?_⟩
  · intro w; by_cases hw : w ∈ W\H
    · rw [eqn _ hw]
      refine ⟨?_,hl.2.2 w (mem_sdiff.mp hw).2⟩; intro v hv
      obtain ⟨x,hx,he⟩ := mem_biUnion.mp (hl.2.1 (mem_nbr.mp hv)); obtain ⟨y,hy,hyx⟩ := mem_image.mp he
      rcases Sym2.eq_iff.mp hyx with ⟨rfl,rfl⟩ | ⟨_,rfl⟩
      · exact hy
      · exact ((mem_sdiff.mp hw).2 (hg x hx hy)).elim
    · simp [usedHeads,hw]
  · intro e he; obtain ⟨w,hw,he'⟩ := mem_biUnion.mp (hl.2.1 he); obtain ⟨y,_,rfl⟩ := mem_image.mp he'
    exact mem_biUnion.mpr ⟨w,hw,mem_image.mpr ⟨y,eqn w hw ▸ mem_nbr.mpr he,rfl⟩⟩
  · intro e he; obtain ⟨w,hw,he'⟩ := mem_biUnion.mp he; obtain ⟨y,hy,rfl⟩ := mem_image.mp he'
    exact mem_nbr.mp (eqn w hw ▸ hy)
  · intro e he; obtain ⟨hc,hu⟩ := mem_sdiff.mp he; obtain ⟨w,hw,he'⟩ := mem_biUnion.mp hc
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he'
    exact mem_biUnion.mpr ⟨w,hw,mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hy,fun h => hu (mem_nbr.mp (eqn w hw ▸ h))⟩,rfl⟩⟩
  · intro e he; obtain ⟨w,hw,he'⟩ := mem_biUnion.mp he; obtain ⟨y,hy,rfl⟩ := mem_image.mp he'
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w,hw,mem_image.mpr ⟨y,(mem_sdiff.mp hy).1,rfl⟩⟩,
      fun h => (mem_sdiff.mp hy).2 (eqn w hw ▸ mem_nbr.mpr h)⟩

/-- In the shared `Fans` API, any free sublists of the reserved fan may be supplied. -/
theorem Ledger.in_fans {E U R : Ed V} {W H : Finset V} {g f : V → Finset V} {D : ℕ}
    (hl : Ledger E U W H g D) (hf : Fans R f) (hfree : ∀ w ∈ W\H, g w ⊆ f w) : U ⊆ R := by
  intro e he; obtain ⟨w,hw,h⟩ := mem_biUnion.mp (hl.2.1 he); obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  exact hf.1 w v (hfree w hw hv)

/-- Crude directed degree-sum estimate, sufficient for the cutting allowance. -/
theorem size_bound {E : Ed V} {S : Finset V} {D : ℕ} (hon : On E S) (hd : ∀ v ∈ S, (nbr E v).card ≤ D) :
    E.card ≤ S.card*D := by
  have sub : E ⊆ fanPool S (nbr E) := by
    intro e he; induction e using Sym2.ind with | h x y =>
      exact mem_biUnion.mpr ⟨x,(hon _ _ he).1,mem_image.mpr ⟨y,mem_nbr.mpr he,rfl⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum (fun w hw => card_image_le.trans (hd w hw))).trans_eq (by simp)))

private theorem global_degree {E : Ed V} {S : Finset V} {D : ℕ} (hon : On E S) (hd : ∀ v ∈ S, (nbr E v).card ≤ D)
    (v : V) : (nbr E v).card ≤ D := by
  by_cases hv : v ∈ S
  · exact hd v hv
  · have h : nbr E v = ∅ := eq_empty_iff_forall_notMem.mpr (fun y hy => hv (hon _ _ (mem_nbr.mp hy)).1)
    simp [h]

/-- Close the supplied `Paths` partition directly. Every existing paid piece is kept;
the extra path-dependent allowance is for two trimmed edges and at most one closing
cycle per resulting segment. -/
theorem close_paths {E : Ed V} {S W H : Finset V} {g : V → Finset V} {D k : ℕ} {P : List (List V)}
    (hp : Paths E k P) (hon : On E S) (hW : W ⊆ S) (hh : Hits E W) (ha : Avoids E H)
    (hd : ∀ v ∈ S, (nbr E v).card ≤ D) (hg : ∀ w ∈ W\H, g w ⊆ H) (hc : ∀ w ∈ W\H, D ≤ (g w).card) :
    ∃ U, Ledger E U W H g D ∧ Pay (E ∪ U) (k + 3*(P.length + S.card) + (D+2)^3*H.card) := by
  have hm := size_bound hon hd
  by_cases hD : D = 0
  · have hE : E = ∅ := card_eq_zero.mp (by simpa [hD] using hm)
    exact ⟨∅,⟨by simp,empty_subset _,fun v _ => by simp [nbr]⟩,by rw [hE,union_empty]; exact Pay.empty.mono (Nat.zero_le _)⟩
  obtain ⟨Q,hQ,hshort,hsize⟩ := cut_paths (Nat.pos_of_ne_zero hD) hp
  have hlen : Q.length ≤ P.length + S.card := Nat.le_of_mul_le_mul_right
    (hsize.trans ((Nat.add_le_add_left hm _).trans_eq (Nat.add_mul ..).symm)) (Nat.pos_of_ne_zero hD)
  obtain ⟨T,hv,ht,htc,hT,paid⟩ := trim_paths hQ hshort hh
  obtain ⟨s,hubs,hsep,dis,hsub,cap⟩ := assign_spokes hW hd ha hg hc hv ht hT
  let U := T.biUnion (Segment.extra s)
  have pay := pack H s T (fun i hi => (hv i hi).1) (fun i hi => (hv i hi).2.1)
    (fun v => (local_load ht hT v).trans (global_degree hon hd v))
    (fun i hi _ h => vertex_avoids (pri_sub hT hi) ha h) hubs hsep
  have eqn : T.biUnion (Segment.full s) = pool T ∪ U := biUnion_union
  rw [eqn] at pay
  have pay' := paid.add pay (disjoint_union_right.mpr ⟨sdiff_disjoint,dis.mono_left sdiff_subset⟩)
  rw [← union_assoc,sdiff_union_of_subset hT] at pay'
  exact ⟨U,⟨dis,hsub,cap⟩,pay'.mono (by omega)⟩

omit [Fintype V] in
private theorem unpaid {E : Ed V} {k : ℕ} {P : List (List V)} (hp : Paths E k P) :
    ∃ F ⊆ E, Pay (E\F) k ∧ Paths F 0 P := by
  induction hp with
  | paid h => exact ⟨∅,empty_subset _,by simpa using h,.paid .empty⟩
  | @cons E k P l hn hl hd hp ih =>
    obtain ⟨F,hF,paid,ps⟩ := ih
    refine ⟨ed l ∪ F,union_subset_union_right hF,?_,.cons l hn hl (hd.mono_right hF) ps⟩
    have eqn : (ed l ∪ E) \ (ed l ∪ F) = E\F := by
      ext e; have h : e ∈ E → e ∉ ed l := fun he => Finset.disjoint_left.mp hd.symm he
      simp only [mem_sdiff,mem_union]; tauto
    exact eqn ▸ paid

omit [Fintype V] in
private theorem add_paid {F R : Ed V} {k h : ℕ} {P : List (List V)} (ps : Paths F k P) (p : Pay R h)
    (hd : Disjoint F R) : Paths (F ∪ R) (k+h) P := by
  induction ps with
  | paid q => exact .paid (q.add p hd)
  | cons l hn hl hs _ ih =>
    rw [union_assoc]; exact .cons l hn hl (disjoint_union_right.mpr ⟨hs,hd.mono_left subset_union_left⟩)
      (ih (hd.mono_left subset_union_right))

/-- Use `PathBound C` on the input itself. For the sharper *additive* coefficient of `C`,
if this particular witness lists more than `2|S|` paths, re-list **only its unpaid edges**
by the already proved two-paths-per-vertex bound. Its `k` paid pieces are unchanged. -/
private theorem limited_paths {C : ℕ} (pb : PathBound.{u} C) {S : Finset V} {E : Ed V}
    (hs : Simple E) (hon : On E S) :
    ∃ k P, Paths E k P ∧ k+P.length ≤ C*S.card ∧ P.length ≤ 2*S.card := by
  obtain ⟨k,P,hp,hcost⟩ := pb S E hs hon
  by_cases hc : P.length ≤ 2*S.card
  · exact ⟨k,P,hp,hcost,hc⟩
  obtain ⟨F,hF,paid,_⟩ := unpaid hp
  obtain ⟨Q,hQ,hq⟩ := paths_two_mul_card S F (fun v he => hs v (hF he)) (fun x y he => hon x y (hF he))
  have ps := add_paid hQ paid disjoint_sdiff
  rw [union_sdiff_of_subset hF,zero_add] at ps
  exact ⟨k,Q,ps,by omega,hq⟩

end EG.Port

namespace EG
open Finset Port
universe u

/-- Bounded-degree compact-edge closure. `S.card` is the ambient order `a`; `H` need not
lie in `S` or be disjoint from `W`. Only lists of owners outside `H` are consulted. The
polynomial hub allowance is exactly `(D+2)^3 * H.card`. -/
theorem compact_edge_closure {C : ℕ} (pb : PathBound.{u} C) {V : Type u} [DecidableEq V] [Fintype V]
    (S W H : Finset V) (E : Ed V) (D : ℕ) (g : V → Finset V)
    (hs : Simple E) (hon : On E S) (hW : W ⊆ S) (hh : Port.Hits E W) (ha : Port.Avoids E H)
    (hd : ∀ v ∈ S, (nbr E v).card ≤ D) (hg : ∀ w ∈ W\H, g w ⊆ H) (hc : ∀ w ∈ W\H, D ≤ (g w).card) :
    ∃ U : Ed V, Port.Ledger E U W H g D ∧ Pay (E ∪ U) ((C+7)*S.card + (D+2)^3*H.card) := by
  obtain ⟨k,P,hp,hk,hp'⟩ := Port.limited_paths pb hs hon
  obtain ⟨U,hl,paid⟩ := Port.close_paths hp hon hW hh ha hd hg hc
  exact ⟨U,hl,paid.mono (by rw [Nat.add_mul]; omega)⟩

end EG
