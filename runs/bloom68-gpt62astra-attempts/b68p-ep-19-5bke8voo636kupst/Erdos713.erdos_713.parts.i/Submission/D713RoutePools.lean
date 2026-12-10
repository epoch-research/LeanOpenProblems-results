import Submission.D713RouteWalk
import Submission.D713RouteSample

/-! Many legal walks in disjoint name pools, without concentration estimates.
All splitting is at one fixed source; it need not agree between sources. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Route
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V Z : Type*} {G : SimpleGraph V} {l : Labels V Z}

theorem valid_cons {x y z : V} {h : G.Adj x y} {p : G.Walk y z} (hp : Valid l p)
    (sep : Disjoint (foot l p) (bundle l y x)) : Valid l (.cons h p) := by
  refine ⟨(Walk.cons_isPath_iff ..).mpr ⟨hp.1,?_⟩,List.pairwise_cons.mpr ⟨?_,hp.2⟩⟩
  · intro hm; have ht : x ∈ p.support.tail := by rw [← p.cons_tail_support,List.mem_cons] at hm; exact hm.resolve_left h.ne
    exact Finset.disjoint_left.mp sep (show Sum.inl x ∈ foot l p by simpa [foot] using ht) (by simp [bundle])
  · intro e he; apply Finset.disjoint_left.mpr; intro a ha hb
    exact Finset.disjoint_left.mp sep (show Sum.inr a ∈ foot l p by simpa [foot,marks] using (show ∃ f ∈ p.edges, a ∈ l f from ⟨e,he,hb⟩)) (by simpa [bundle,Sym2.eq_swap] using ha)

namespace Core
variable {g A N D : ℝ} (C : Core G g A N D) {q : ℕ} (H : Local (G := G) l C.live q)

include H in
theorem foot_size {x y} (hx : x ∈ C.live) {p : G.Walk x y} (hp : ∀ z ∈ p.support, z ∈ C.live) :
    (foot l p).card ≤ p.length*(q+1) := by
  induction p with
  | nil => simp [foot,marks]
  | cons h p ih =>
    have hs : ∀ z ∈ p.support, z ∈ C.live := fun z hz ↦ hp z (by simp [hz]); have hy := hs _ p.start_mem_support
    rw [foot_cons]; apply (card_union_le ..).trans
    have b := H.size _ hx _ (mem_filter.mpr ⟨hy,h⟩); have t := ih hy hs
    simp [bundle,add_mul]; omega

include H in
/-- Direct extension lower bound, with room for an arbitrary initial taboo. -/
theorem legal_mass (k : ℕ) {x} (hx : x ∈ C.live) (S : Finset (V ⊕ Z))
    (room : ((S.card+k*(q+1))*(q+1):ℕ) ≤ D/(16*A)) :
    (1/(16*A))^k ≤ C.avg k x (fun p ↦ if Valid l p.2 ∧ Disjoint (foot l p.2) S then 1 else 0) := by
  have ha : 0 < A := by linarith [C.Aone]
  have hd := C.Dpos
  induction k generalizing x S with
  | zero => simp [avg,pool,Valid,foot,marks]
  | succ k ih =>
    let R := row G C.live x
    let ok (y : V) := Disjoint (bundle l x y) S
    have hb (y : R) : (if ok y then (1/(16*A))^k else 0) ≤ C.avg k y.val (fun p ↦
        if Valid l (prepend (mem_filter.mp y.prop).2 p).2 ∧ Disjoint (foot l (prepend (mem_filter.mp y.prop).2 p).2) S then 1 else 0) := by
      by_cases hy : ok y
      · rw [if_pos hy]
        let T := S ∪ bundle l y x
        have sz : T.card ≤ S.card + (q+1) := by
          have b := H.size _ hx _ y.prop
          apply (card_union_le ..).trans; simp [bundle,Sym2.eq_swap]; omega
        have sz' : (T.card+k*(q+1))*(q+1) ≤ (S.card+(k+1)*(q+1))*(q+1) := by apply Nat.mul_le_mul_right; rw [Nat.succ_mul]; omega
        refine (ih (mem_filter.mp y.prop).1 T ((Nat.cast_le (α := ℝ)).mpr sz' |>.trans room)).trans (C.avg_mono k _ ?_)
        intro p _; split_ifs with hh hv hv <;> try norm_num
        exfalso; apply hv; obtain ⟨hp,hp'⟩ := hh; obtain ⟨hs,hb⟩ := disjoint_union_right.mp hp'
        exact ⟨valid_cons hp hb, (foot_cons ..) ▸ disjoint_union_left.mpr ⟨hy,hs⟩⟩
      · rw [if_neg hy]; unfold avg; positivity
    have h := sum_le_sum (s := R.attach) (fun y _ ↦ hb y)
    rw [sum_attach R (fun y ↦ if ok y then (1/(16*A))^k else 0),sum_ite, sum_const_zero,add_zero, sum_const,nsmul_eq_mul] at h
    have de := (C.deg x hx).1
    have loss := H.hits hx S
    have part := card_filter_add_card_filter_not (s := R) ok
    have li : S.card*(q+1) ≤ (S.card+(k+1)*(q+1))*(q+1) := by gcongr; omega
    have loss' : ((R.filter (fun y ↦ ¬ ok y)).card:ℝ) ≤ D/(16*A) := ((Nat.cast_le (α := ℝ)).mpr (loss.trans li)).trans room
    have part' : ((R.filter ok).card:ℝ) + (R.filter (fun y ↦ ¬ ok y)).card = R.card := by exact_mod_cast part
    have count : D/(16*A) ≤ (R.filter ok).card := by change D/(8*A) ≤ (R.card:ℝ) at de; rw [show D/(8*A) = 2*(D/(16*A)) by ring] at de; linarith only [de,part',loss']
    rw [avg_step,le_div_iff₀ hd,pow_succ]; apply le_trans ?_ h
    convert mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ (1/(16*A))^k) using 1; ring

/-- Heavy endpoints of *any* walk pool of mass at least `2a`. -/
theorem heavy {r : ℕ} {x} (hx : x ∈ C.live) (s : Finset (Leg G x)) (hs : s ⊆ pool G C.live r x)
    {a : ℝ} (ha : 0 < a) (hm : 2*a*D^r ≤ s.card) :
    let U := C.live.filter (fun y ↦ a*D^r/N ≤ (s.filter fun p ↦ p.1 = y).card)
    (1/growthConst g r a)^((1+g)^r : ℝ)⁻¹*N^(1-((1+g)^r : ℝ)⁻¹) ≤ U.card := by
  intro U
  apply C.endpoints U r ha hx; rw [← C.avg_end]; simp only [avg,sum_boole,le_div_iff₀ (pow_pos C.Dpos r)]
  have maps {p : Leg G x} (hp : p ∈ s) : p.1 ∈ C.live := (mem_pool hx r |>.mp (hs hp)).2 _ p.2.end_mem_support
  let T := C.live \ U
  have h (y) (hy : y ∈ T) : ((s.filter fun p ↦ p.1 = y).card:ℝ) ≤ a*D^r/N := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hy; exact le_of_lt (lt_of_not_ge fun hh ↦ h₂ (mem_filter.mpr ⟨h₁,hh⟩))
  have hh := sum_le_sum h
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter s T Sigma.fst,sum_const,nsmul_eq_mul] at hh
  have hd := C.Dpos; have hn := C.Npos
  have hT : (T.card:ℝ) ≤ N := ((Nat.cast_le (α := ℝ)).mpr (card_le_card (sdiff_subset : T ⊆ C.live))).trans C.size
  have top := mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ a*D^r/N)
  rw [show N*(a*D^r/N) = a*D^r by field_simp] at top
  have eqn : (s.filter (fun p ↦ p.1 ∈ T)).card + (s.filter (fun p ↦ p.1 ∈ U)).card = s.card := by
    rw [add_comm,← card_filter_add_card_filter_not (s := s) (fun p ↦ p.1 ∈ U)]; congr 1
    apply congrArg Finset.card; ext p; simp only [mem_filter,mem_sdiff,T]; exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,maps h.1,h.2⟩⟩
  have le := card_le_card (filter_subset_filter (fun p : Leg G x ↦ p.1 ∈ U) hs)
  have eqn' : ((s.filter (fun p ↦ p.1 ∈ T)).card:ℝ) + (s.filter (fun p ↦ p.1 ∈ U)).card = s.card := by exact_mod_cast eqn
  exact (show a*D^r ≤ ((s.filter fun p ↦ p.1 ∈ U).card:ℝ) by linarith only [hm,eqn',hh,top]).trans (by exact_mod_cast le)
end Core
end
end D713.Route
