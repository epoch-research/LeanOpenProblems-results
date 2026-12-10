import Submission.JobDefs
import Submission.Realize184Paths
import Submission.Realize184Ledger

/-!
# Realizing ready jobs in the routing pools

Commit one job at a time. Within a job, each core is queried at most once,
so the forbidden set in its pool is exactly the allocation from previous
jobs. After assembly, commit the edge sets, not the raw edges of the job.
-/

namespace EG184.Routing

universe u v

namespace Realization

variable {V : Type u} {I : Type v} [Fintype I]
variable {C : I → Finset V} {H F : Family I V} {lab : V → Label} {s : ℕ}
variable {K : Multiset (Job I V)} {j : Job I V}

private theorem request_tips_le {i : I} {x y : V} (hr : j.req i = some (x,y)) :
    ({x} + {y} : Multiset V) ≤ j.tips := by
  let f (k : I) : Multiset V := match j.req k with
    | none => 0
    | some (a,b) => {a} + {b}
  calc
    _ = f i := by simp [f, hr]
    _ ≤ ∑ k, f k := Finset.single_le_sum (fun k _ ↦ Multiset.zero_le (f k)) (Finset.mem_univ i)

private def drawAt (r : Option (V × V)) (p : List V) : Multiset (Sym2 V) := match r with
  | none => 0
  | some _ => wordEdges p

/-- An empty request selects the empty word and incurs no costs. Otherwise
all the charges below refer to the one pool `(i,j.col)`. -/
private structure Selection (C : I → Finset V) (H F : Family I V) (lab : V → Label)
    (s : ℕ) (j : Job I V) (i : I) (p : List V) : Prop where
  localPath : ∀ x y, j.req i = some (x,y) → Local C lab j.col i x y p
  sub : footprint p ⊆ H i j.col
  fresh : Disjoint (footprint p) (F i j.col)
  size : (footprint p).card ≤ s^130
  load : open scoped Classical in ∀ v, lab v ≠ (j.col,true) →
    (adj (footprint p) v).card ≤ j.tips.count v
  account : (footprint p).val = drawAt (j.req i) p

open scoped Classical in
private theorem select_request (hr : Router C H lab s) (hj : Ready C lab j)
    (hF : Ledger H lab s K F) (hcap : K.card * s^130 ≤ s^1200)
    (hb : ∀ v, (bills K).count v ≤ s^800) (i : I) : ∃ p, Selection C H F lab s j i p := by
  cases hreq : j.req i with
  | none =>
    refine ⟨[], ?_⟩
    constructor <;> simp [hreq, footprint, edges, adj, drawAt]
  | some pair =>
    obtain ⟨x,y⟩ := pair
    obtain ⟨hx,hy,hxl,hyl,hxy⟩ := hj.terminals i x y hreq
    obtain ⟨p,hp,hlen,hC,hl,hsub,hfresh⟩ := hr i j.col (F i j.col) x y hx hy hxl hyl hxy
      ((hF.size i j.col).trans hcap) ((hF.load i j.col x hxl).trans (hb x))
      ((hF.load i j.col y hyl).trans (hb y))
    have hloc : Local C lab j.col i x y p := ⟨hp, hC, hl⟩
    refine ⟨p, ⟨?_, hsub, hfresh, (footprint_card_le p).trans hlen, ?_, ?_⟩⟩
    · intro a b hab
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hab.symm.trans hreq))
      exact hloc
    · intro v hv
      exact (degree_le_request hloc hv).trans (Multiset.count_le_of_le v (request_tips_le hreq))
    · rw [hreq]
      exact footprint_val hp.1

open scoped Classical in
/-- Extend the choices over the cores, then hand their local specifications
straight to `Ready.assemble`. A newly visited core does not share a pool
with any already visited core, regardless of the words chosen there. -/
private theorem route_job (hr : Router C H lab s) (hj : Ready C lab j)
    (hF : Ledger H lab s K F) (hcap : K.card * s^130 ≤ s^1200)
    (hb : ∀ v, (bills K).count v ≤ s^800) :
    ∃ (Q : Family I V) (D : Multiset (List V)), Ledger H lab s {j} Q ∧
      (∀ i c, Disjoint (Q i c) (F i c)) ∧ wordSum D = j.raw + total Q ∧
      (∀ p ∈ D, good p) ∧ D.card ≤ 2 := by
  classical
  have fill (S : Finset I) : ∃ w : I → List V, ∀ i ∈ S, Selection C H F lab s j i (w i) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ [], by simp⟩
    | insert i S hi ih =>
      obtain ⟨w,hw⟩ := ih
      obtain ⟨p,hp⟩ := select_request hr hj hF hcap hb i
      refine ⟨Function.update w i p, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
        exact hw k hk
  obtain ⟨w, hw⟩ := fill Finset.univ
  have sel (i : I) := hw i (Finset.mem_univ _)
  let Q (i : I) (c : Col) := if c = j.col then footprint (w i) else ∅
  have cells (i : I) (c : Col) : Q i c ⊆ H i c ∧ Disjoint (Q i c) (F i c) ∧
      (Q i c).card ≤ s^130 ∧ ∀ v, lab v ≠ (c,true) → (adj (Q i c) v).card ≤ j.tips.count v := by
    by_cases hc : c = j.col
    · subst c
      simp only [Q, if_pos rfl]
      exact ⟨(sel i).sub, (sel i).fresh, (sel i).size, (sel i).load⟩
    · simp [Q, hc, adj]
  have htotal : total Q = j.drawn w := by
    apply Finset.sum_congr rfl
    intro i _
    calc
      (∑ c, (Q i c).val) = (footprint (w i)).val := by simp [Q, apply_ite Finset.val]
      _ = _ := (sel i).account
  obtain ⟨D, hD, hg, hd⟩ := hj.assemble w fun i ↦ (sel i).localPath
  refine ⟨Q, D, ⟨fun i c ↦ (cells i c).1, ?_, ?_⟩, fun i c ↦ (cells i c).2.1, ?_, hg, hd⟩
  · intro i c
    simpa only [Multiset.card_singleton, one_mul] using (cells i c).2.2.1
  · intro i c
    simpa only [bills, Multiset.singleton_bind] using (cells i c).2.2.2
  · rwa [htotal]

open scoped Classical in
/-- The induction state retains the used edges in every pool. Duplicate
jobs cause no ambiguity: a multiset cons step gets its own fresh routes. -/
theorem allocate (hr : Router C H lab s) (J : Multiset (Job I V))
    (hready : ∀ j ∈ J, Ready C lab j) (hcap : J.card * s^130 ≤ s^1200)
    (hb : ∀ v, (bills J).count v ≤ s^800) :
    ∃ (F : Family I V) (D : Multiset (List V)), Ledger H lab s J F ∧
      wordSum D = labor J + total F ∧ (∀ p ∈ D, good p) ∧ D.card ≤ 2 * J.card := by
  classical
  induction J using Multiset.induction_on with
  | empty =>
    refine ⟨fun _ _ ↦ ∅, 0, Ledger.empty, ?_, ?_, ?_⟩ <;> simp [total, wordSum, labor]
  | cons j K ih =>
    have hK : K.card * s^130 ≤ s^1200 :=
      (Nat.mul_le_mul_right _ (show K.card ≤ (j ::ₘ K).card by simp)).trans hcap
    have hbK (v : V) : (bills K).count v ≤ s^800 := by
      apply le_trans _ (hb v)
      simp only [bills, Multiset.cons_bind, Multiset.count_add]
      omega
    obtain ⟨F, D, hF, hD, hg, hd⟩ := ih (fun k hk ↦ hready k (Multiset.mem_cons_of_mem hk)) hK hbK
    obtain ⟨Q, P, hQ, hfresh, hP, hg', hp⟩ :=
      route_job hr (hready j (Multiset.mem_cons_self j K)) hF hK hbK
    refine ⟨merge Q F hfresh, P + D, ?_, ?_, ?_, ?_⟩
    · rw [← Multiset.singleton_add]
      exact hQ.add hF hfresh
    · change (P + D).bind wordEdges = (j ::ₘ K).bind Job.raw + total _
      rw [Multiset.add_bind, Multiset.cons_bind, total_merge]
      change wordSum P + wordSum D = j.raw + labor K + (total Q + total F)
      rw [hP, hD]
      ac_rfl
    · intro p hm
      exact (Multiset.mem_add.mp hm).elim (hg' p) (hg p)
    · rw [Multiset.card_add, Multiset.card_cons]
      omega

end Realization

set_option exponentiation.threshold 1200 in
open scoped Classical in
/-- Explicit cutoff. Per-pool accounting needs neither a bound on the
number of cores nor properness or support of the ambient graph. -/
theorem realize_jobs_of_large {s : ℕ} (hs : 2 ≤ s) {V : Type u} {I : Type v} [Fintype I]
    (U : Finset V) (E : Finset (Sym2 V)) (C : I → Finset V) (H : I → Col → Finset (Sym2 V))
    (lab : V → Label) (hN : U.card ≤ s^1001) (hpools : Pools E C H s) (hr : Router C H lab s)
    (J : Multiset (Job I V)) (hready : ∀ j ∈ J, Ready C lab j) (hcard : J.card ≤ 20000 * U.card)
    (hb : ∀ v, (bills J).count v ≤ s^800) :
    ∃ D : Multiset (List V), ∃ A : Finset (Sym2 V), A ⊆ poolEdges H ∧
      wordSum D = labor J + A.val ∧ (∀ p ∈ D, good p) ∧ D.card ≤ 2 * J.card := by
  have hcoeff : 20000 ≤ s^15 := (show 20000 ≤ 2^15 by decide).trans (Nat.pow_le_pow_left hs 15)
  have hcap : J.card * s^130 ≤ s^1200 := calc
    _ ≤ (s^15 * s^1001) * s^130 := Nat.mul_le_mul_right _ (hcard.trans (Nat.mul_le_mul hcoeff hN))
    _ = s^1146 := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨F,D,hF,hD,hg,hd⟩ := Realization.allocate hr J hready hcap hb
  obtain ⟨A,hsub,hA⟩ := hF.collect hpools
  exact ⟨D, A, hsub, hA.symm ▸ hD, hg, hd⟩

open scoped Classical in
/-- Uniform realization of any bill-bounded multiset of ready jobs, using
an actual subset of the reserved edges in the exact multiset equation. -/
theorem realize_jobs : ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ {V : Type u} {I : Type v} [Fintype I]
    (U : Finset V) (E : Finset (Sym2 V)) (C : I → Finset V) (H : I → Col → Finset (Sym2 V))
    (lab : V → Label), s^1000 ≤ U.card → U.card ≤ s^1001 → Fintype.card I ≤ s^2 →
    (Pairwise fun i j ↦ Disjoint (C i) (C j)) → (∀ i, C i ⊆ U) → proper E → supported E U →
    Pools E C H s → Router C H lab s → ∀ J : Multiset (Job I V), (∀ j ∈ J, Ready C lab j) →
    J.card ≤ 20000 * U.card → (∀ v, (bills J).count v ≤ s^800) →
    ∃ D : Multiset (List V), ∃ A : Finset (Sym2 V), A ⊆ poolEdges H ∧
      wordSum D = labor J + A.val ∧ (∀ p ∈ D, good p) ∧ D.card ≤ 2 * J.card := by
  refine ⟨2, ?_⟩
  intro s hs V I inst U E C H lab _hlo hN _hI _hd _hCU _hp _hs hpools hr J hready hcard hb
  exact realize_jobs_of_large hs U E C H lab hN hpools hr J hready hcard hb

end EG184.Routing
