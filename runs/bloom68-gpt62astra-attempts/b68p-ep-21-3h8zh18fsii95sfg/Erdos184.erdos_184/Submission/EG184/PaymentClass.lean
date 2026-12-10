import Submission.EG184.PaymentWrap
import Submission.EG184.PaymentRoute

/-! # Paying a main class with its private edge pool -/

open Finset SimpleGraph Research184.PathPartition
namespace EG184.Payment
variable {V : Type*} [Fintype V] {k : ℕ} {J G : SimpleGraph V} {B B₀ B₁ : Finset V}

open Classical in
noncomputable def Access.pool (s : Access J k B) : Finset (Sym2 V) := s.spokes ∪ (J.edgeFinset ∩ B.sym2)

open Classical in
theorem Access.pool_sub (s : Access J k B) : s.pool ⊆ J.edgeFinset := union_subset s.spokes_sub inter_subset_left

theorem Access.crosses (s : Access J k B) : Disjoint s.spokes B.sym2 := by
  apply Finset.disjoint_left.mpr
  intro e he hi
  obtain ⟨y,x,h,rfl⟩ := s.mem_spokes.mp he
  exact (s.valid h).1 (mk_mem_sym2_iff.mp hi).1

private theorem avoids_other (s : Access J k B₀) (hd : Disjoint B₀ B₁) : Disjoint s.spokes B₁.sym2 := by
  apply Finset.disjoint_left.mpr
  intro e he hi
  obtain ⟨y,x,h,rfl⟩ := s.mem_spokes.mp he
  exact Finset.disjoint_left.mp hd (s.valid h).2.1 (mk_mem_sym2_iff.mp hi).2

theorem pools_disjoint (s₀ : Access J k B₀) (s₁ : Access J k B₁) (hd : Disjoint B₀ B₁)
    (hs : Disjoint s₀.spokes s₁.spokes) : Disjoint s₀.pool s₁.pool := by
  classical
  have hii : Disjoint B₀.sym2 B₁.sym2 := Finset.disjoint_left.mpr fun e ↦ by
    induction e using Sym2.ind with
    | h x y => exact fun h₀ h₁ ↦ Finset.disjoint_left.mp hd (mk_mem_sym2_iff.mp h₀).1 (mk_mem_sym2_iff.mp h₁).1
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hs,(avoids_other s₀ hd).mono_right inter_subset_right⟩,
    disjoint_union_right.mpr ⟨(avoids_other s₁ hd.symm).symm.mono_left inter_subset_right,
      hii.mono inter_subset_right inter_subset_right⟩⟩

open Classical in
/-- One payment per nonempty main path. The equality underlying this bound
uses the actual spent spokes and bin edges, not a supergraph of the routes. -/
theorem pay_class (s : Access J k B) (oracle : Oracle J k B) (hk : 10000 ≤ k)
    (hn : Fintype.card V ≤ k^100) (hG : G.edgeFinset ⊆ Bᶜ.sym2) :
    ∃ C ⊆ s.pool, cost (G.edgeFinset.val + C.val) ≤ Fintype.card V := by
  classical
  obtain ⟨D,hne,hmain,hnum,hend⟩ := exists_path_partition G
  obtain ⟨w⟩ := exists_wrapping s D (fun P h ↦ ⟨hne P h,path_misses hG P (hne P h)⟩) (by
    intro v; obtain ⟨hs,ht⟩ := hend v; rw [pathEnds,Multiset.count_add]; omega)
  obtain ⟨T,hT,ht⟩ := spent_set s w.darts w.chosen
  have hprice := w.price
  have htips (v : V) : (jobEnds w.jobs).count v ≤ 2*k^50 := by
    rw [w.targets]; exact tip_count s _ w.chosen v
  obtain ⟨U,hU,hpaid⟩ := route_jobs hk oracle w.jobs w.fits w.one (by omega) htips
  have hd := s.crosses.mono hT (hU.trans inter_subset_right)
  refine ⟨T.disjUnion U hd, ?_, ?_⟩
  · rw [disjUnion_eq_union]; exact union_subset_union hT hU
  · have he : jobEdges w.jobs + w.singles = G.edgeFinset.val + T.val := by rw [ht,← hmain,w.exactEdges]
    have eqn : G.edgeFinset.val + (T.disjUnion U hd).val = (jobEdges w.jobs + U.val) + w.singles := by
      rw [disjUnion_val,← add_assoc,← he]; ac_rfl
    rw [eqn]
    have := cost_add_le (jobEdges w.jobs + U.val) w.singles
    have := cost_le_card w.singles
    omega

end EG184.Payment
