import Submission.ChooseEdge

/-!
# Edge selection for sparse subsets

Use a nested pair of cores to allow two different extension scales, selected
according to whether the shorter gap equals the longer gap.
-/
namespace Erdos478.EdgePair
open Finset
variable {B r p L N : ℕ} {E V : Finset Edge} {A S U : Finset ℕ}

lemma sparse_bound (hp : p.Prime) (hS : ∀ u ∈ S, u < p) (hA : ∀ u ∈ S, value p u ∈ A)
    (he : ∀ e ∈ E, e.1 ∈ core S (4*B^2) N L ∧ e.2 ∈ Ico 1 (B+1))
    (hV : ∀ e ∈ V, e ∈ E ∧ ∃ f ∈ E, mate p r e f) (hr : r ≤ B)
    (hB : B ≤ N) (hp' : B < p) (hp₁ : B^4*N^2 ≤ p) (hp₂ : N*N ≤ p) :
    (#V*(N*L))^2 ≤ p*#A*(#V*(N*L)*cost B r + 5*N^5*err B r) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  choose f hf hm using fun e : V => (hV e e.prop).2
  obtain ⟨k,hk⟩ := choose_extensions S (4*B^2) N L
  let T := V × Fin N × Fin L
  let a := fun t : T => Shape.mk t.1.val.2 (f t.1).2 t.2.1.val (k (f t.1).1 t.2.2)
  let x := fun t : T => (↑(t.1.val.1-t.2.1.val):K)
  let y := fun t : T => (↑(f t.1).1:K)
  have hu (e : V) := he e (hV e e.prop).1
  have hu' (e : V) : N ≤ e.val.1 ∧ e.val.1 < p :=
    ⟨(mem_core.mp (hu e).1).2.1,hS _ (mem_core.mp (hu e).1).1⟩
  have hv' (e : V) := (he _ (hf e)).1
  have hbase (t u : T) (hx : x t = x u) (hd : (a t).d = (a u).d)
      (hi : (a t).i = (a u).i) : t.1 = u.1 := by
    have h₁ := hu' t.1
    have h₂ := hu' u.1
    simp only [a] at hd hi
    have h₃ : t.1.val.1-t.2.1.val = u.1.val.1-u.2.1.val :=
      CharP.natCast_injOn_Iio K p (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) hx
    exact Subtype.ext (Prod.ext (by omega) hd)
  have hs (t : T) : (a t).ok B N := by
    have h₁ := mem_Ico.mp (hu t.1).2
    have h₂ := mem_Ico.mp (he _ (hf t.1)).2
    have ht := (hm t.1).2.2
    have hk' := mem_exts.mp ((hk _ (hv' t.1)).2 t.2.2)
    unfold mode at ht
    unfold a Shape.ok
    dsimp
    split at ht <;> omega
  have hc (t : T) : (a t).valid (x t) (y t) := by
    obtain ⟨hn,h₃,_⟩ := hm t.1
    obtain ⟨h₄,h₅⟩ := Prod.mk.inj h₃
    refine match_curve (K := K) (d := t.1.val.2) (h := (f t.1).2) (i := t.2.1.val)
      hp (hu' t.1).2 (hS _ (mem_core.mp (hv' t.1)).1) (t.2.1.isLt.le.trans (hu' t.1).1) h₄.symm h₅.symm ?_
    exact fun h₆ h₇ => hn (Prod.ext h₇ h₆.symm)
  let F : Shape.Family K T B N := ⟨a,x,y,hs,hc,
    fun t u hx hd hi => by simp only [a,hbase t u hx hd hi],
    fun t u hx hd hi ht => by
      have e := hbase t u hx hd hi
      simp only [a,e] at ht
      exact Prod.ext e (Prod.ext (Fin.ext hi) ((hk _ (hv' u.1)).1 ht))⟩
  have hq (t : T) : Erdos478.box p A (F.proj t) := by
    have h₁ := hu' t.1
    have h₂ := mem_exts.mp ((hk _ (hv' t.1)).2 t.2.2)
    refine ⟨(t.1.val.1-t.2.1.val, value p ((f t.1).1+k (f t.1).1 t.2.2)),
      ⟨(Nat.sub_le _ _).trans_lt h₁.2,hA _ h₂.2.2⟩,?_⟩
    refine Prod.ext rfl ?_
    exact match_ratio (K := K) (i := t.2.1.val) (u := t.1.val.1) (y := (f t.1).1)
      hp h₁.2 (by omega) (Prod.mk.inj (hm t.1).2.1).1.symm _
  simpa [T,Fintype.card_prod] using apply_projection F hr (fun t => (hm t.1).2.2) hB hp'
    hp₁ hp₂ (Erdos478.cap_box p A) hq

lemma core_size {e : ℕ} (hb : 2 ≤ B) (hu : p ≤ 2^41 * B^41)
    (hS : ∀ u ∈ S, u < p) (he : 3 ≤ e) (he' : e+1 ≤ 40) :
    #S ≤ #(core S (4*B^2) (B^(e+1)) (B^e)) + 2^44*B^40 := by
  have hB : 0 < B := by omega
  have hQ : p ≤ 2^41*B^(40-e)*B^(e+1) := by
    rw [mul_assoc,←pow_add,show 40-e+(e+1)=41 by omega];exact hu
  refine (card_core S _ _ hS (pow_pos hB _) hQ).trans (Nat.add_le_add_left ?_ _)
  have h₂ : B^2 ≤ B^e := Nat.pow_le_pow_right hB (by omega)
  have h₃ : 0 < B^e := by positivity
  calc
    _ ≤ B^40 + 2^41*B^(40-e)*(6*B^e) := Nat.add_le_add
      (Nat.pow_le_pow_right hB he') (Nat.mul_le_mul_left _ (by omega))
    _ = B^40 + (2^41*6)*(B^(40-e)*B^e) := by ring
    _ ≤ _ := by rw [←pow_add,Nat.sub_add_cancel (by omega : e ≤ 40)]; omega

lemma rich_edges (hb : 2 ≤ B) (hu : p ≤ 2^41 * B^41)
    (hU : ∀ u ∈ U, u < p) (h : 2^90 * B^40 ≤ #U) :
    ∃ E : Finset Edge, 2^52 * B^40 ≤ #E ∧
      ∀ e ∈ E, e.1 ∈ U ∧ e.1+e.2 ∈ U ∧ e.2 ∈ Ico 1 (B+1) := by
  have hB : 0 < B := by omega
  let P := pairs U (fun u => u/B) id
  have hq : p ≤ 2^41 * B^40 * B := hu.trans (by ring_nf; exact le_rfl)
  have hI : #(U.image fun u => u/B) ≤ 2^41 * B^40 := by
    apply Cap.lt
    intro t ht
    obtain ⟨u,hs,rfl⟩ := mem_image.mp ht
    exact (Nat.div_lt_iff_lt_mul hB).mpr ((hU u hs).trans_le hq)
  have hP : 2^52 * B^40 ≤ #P := by
    refine many_pairs U _ _ hI (by positivity) (by omega) ?_
    calc
      _ ≤ (2^90 * B^40)^2 := by ring_nf;gcongr;decide
      _ ≤ _ := Nat.pow_le_pow_left h _
  refine ⟨P.image (fun a => (a.1,gap a)),?_,?_⟩
  · rw [card_image_iff.mpr]; exact hP
    intro a ha b hb h
    have h₁ := (short_props hB ha).2.2.2.2
    have h₂ := (short_props hB hb).2.2.2.2
    obtain ⟨hx,hd⟩ := Prod.mk.inj h
    exact Prod.ext hx (by rw [←h₁,hx,hd,h₂])
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨ha,hb,hg,hg',hx⟩ := short_props hB ha
    exact ⟨ha,by simpa only [hx] using hb,mem_Ico.mpr ⟨hg,by dsimp;omega⟩⟩

end Erdos478.EdgePair
