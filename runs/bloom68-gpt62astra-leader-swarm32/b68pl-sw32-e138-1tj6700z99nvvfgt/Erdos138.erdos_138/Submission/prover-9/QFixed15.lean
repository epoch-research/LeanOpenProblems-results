import Submission.FixedBasic15
import Submission.ShapeData9
import Submission.MergeKey3
import Submission.QLong12
import Submission.ModRows4
import Submission.Baseline

/-! # Fixed-parameter assembly of the quantized three-coloring-table construction -/
open Finset
namespace Erdos138.Q
open Quantized

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem fixed_avoids76 (B m k S N J L T H E qMax : ℕ)
    (hB : 2 ≤ B) (hm : 0 < m) (hk : 100 ≤ k) (hSk : 2*k < S) (hN : N ≤ B^m)
    (hJ : 2 ≤ J) (_hJL : J ≤ L) (hL : 3 ≤ L) (_hLk : L ≤ k)
    (hT : 0 < T) (hH : 2 ≤ H) (hE : 2 ≤ E)
    (W : Finset (Fin k → Row m S))
    (hw : ∀a d, wfun k (fun n ↦ lab B m S n (by omega)) a d ∈ W)
    (q : Row m S → ℕ)
    (hq : ∀r, (q r).Prime ∧ k < q r ∧ q r ≤ qMax)
    (hqbad : ∀w∈W,∀ C:ℕ, 0 < C → C ≤ m*B^2 → (∀r, (univ.filter (fun i:Fin k ↦ w i=r)).card < L) →
      (univ.filter (fun i:Fin k ↦ q (w i)∣C)).card ≤ k/100)
    (hBase : 2*(W.card:ℝ) < Real.exp ((k:ℝ)/(50*(J:ℝ))))
    (hGs : 8*H*T ≤ J) (hGp : 4*(k+1)*qMax^3 ≤ 2^T)
    (hEp : 4*(RBound B m)^3*(E-1)^(L/2) ≤ E^(L/2))
    (hGjoin : N^2*4^k < H^(k/50)) (hEjoin : N^2*4^k < E^(k/(400*H))) :
    ∃ f : ℕ→Bool, ∀ a d, 0 < d → a+(k-1)*d < N → ∀ c : Bool, ¬∀ i < k, f (a+i*d)=c := by
  classical
  let I := Row m S
  let A := ↥(tests N k)
  let Z (i:I) := ZMod (q i)
  let Y (_i:I) := Fin (RBound B m)
  let (i:I) : Fact ((q i).Prime) := ⟨(hq i).1⟩
  let (i:I) : NeZero (q i) := ⟨(hq i).1.ne_zero⟩
  let wN : ℕ→I := fun n ↦ lab B m S n (by omega)
  let eN := enAddr B m (by omega : 0 < B)
  let w (p:A) : Fin k → I := wfun k wN p.val.1 p.val.2
  let e (p:A) : Fin k → Fin (RBound B m) := wfun k eN p.val.1 p.val.2
  let z (p:A) (t:Fin k) : Z (w p t) := ((e p t).val : ZMod (q (w p t)))
  let y (p:A) (t:Fin k) : Y (w p t) := e p t
  have hf (p:A) : Feasible N k p.val.1 p.val.2 := (mem_tests ..).1 p.property
  have wh (p:A) : w p ∈ W := hw ..
  choose h C hh hhk hC hCB hgeom using (fun p:A ↦
    exists_model (hB : 1 < B) hm (by omega : 1 < k) (by omega : 0 < S) hSk.le hN (hf p))
  change ∀p:A, Shape9.Model (w p) (e p) (h p) (C p) at hgeom
  let safe (p:A) : Finset I := univ.filter fun r ↦ ¬q r∣C p
  obtain ⟨b, hb⟩ := Baseline.choose_words W k J id (shortTimes J) (by omega) (fun v _ r ↦ shortTimes_filter_le J v r) hBase
  choose goodZ hZ hZlocal using (fun i:I ↦
    exists_good_mod_rows (q i) k J H T hH hT (hq i).2.1 hGs
      (show 4*((k+1)*(q i)^3) ≤ 2^T by calc
           _ ≤ 4*((k+1)*qMax^3) := by gcongr; exact (hq i).2.2
           _ ≤ _ := by simpa only [Nat.mul_assoc] using hGp))
  let rb (g : (i:I) → Z i→Fin H) (i:I) (v:Fin (RBound B m)) :=
    b i ^^ Merge.mark (g i (v.val:ZMod (q i)))
  let goodY (g : (i:I) → Z i→Fin H) (i:I) : Finset (Y i → Fin E) :=
    goodIntRows L (rb g i)
  have hcountA : (univ : Finset A).card ≤ N^2 := by simpa [A] using card_tests_le N k
  obtain ⟨g,f,hAll⟩ := Merge.splice (I:=I) (Z:=Z) (Y:=Y) (J:=J) (L:=L)
    (H:=H) (G:=E) (by omega) (by omega) (univ : Finset A) w b z y safe goodZ goodY
    (fun i ↦ by simpa only [Z,ZMod.card] using hZ i)
    (fun g _ i ↦ by simpa [Y,goodY] using goodIntRows_card hL hE (rb g i) hEp)
    ((Nat.mul_le_mul_right _ hcountA).trans_lt hGjoin)
    ((Nat.mul_le_mul_right _ hcountA).trans_lt hEjoin)
    (fun p _ _ hshort c ↦ hb (w p) (wh p) hshort c)
    (by
      intro p _ hnon
      have hbound := hqbad (w p) (wh p) (C p) (hC p) (hCB p) hnon
      have heq : univ \ Merge.safeTimes (w p) (safe p) = univ.filter (fun t:Fin k ↦ q (w p t)∣C p) := by
        ext; simp [Merge.safeTimes, safe]
      rwa [heq])
    (by
      intro p _ _ v hr
      apply Merge.card_key_mod (w p) (e p) q v
      exact (hgeom p).card_mod_le_two (hh p) (hhk p) (hq v.1).2.1.le (mem_filter.mp hr).2 v.1 v.2)
    (by
      intro p _ _ v
      apply Merge.card_key_int (w p) (e p) v
      exact (hgeom p).card_int_le_two (hh p) (hC p) v.1 v.2.val)
    (by
      intro g hg p _ _ r hr hj b'
      let j := (Merge.fiber (w p) r).card
      have hjk : j ≤ k := by simpa using (Merge.fiber (w p) r).card_le_univ
      obtain ⟨x,s,hs,u,hu,hrow,hstep,hsk⟩ := rowParam (k:=k) (B:=B) (S:=S) m p.val.1 p.val.2
        (by omega) (by omega) (by omega) r
      obtain ⟨A0,D0,C0,hC0,hpol⟩ := (hgeom p).quad_mod (hh p) (hhk p) (hq r).2.1.le (mem_filter.mp hr).2 hs (hsk (hJ.trans hj)) r u hrow hstep
      have hmarked := countRow_mod hH g (w p) (fun t ↦ (e p t).val) r b' u hu hrow hpol
        (hZlocal r (g r) (hg r) j hj hjk A0 D0 C0 hC0)
      refine hmarked.trans ?_
      exact Nat.mul_le_mul_right _ (show 16*H ≤ 32*H by omega))
    (by
      intro g _ f hfg p _ hnon c
      have hbig : ∃ r, L ≤ (Merge.fiber (w p) r).card := by simpa [Merge.Nonlong] using hnon
      obtain ⟨r,hr⟩ := hbig
      obtain ⟨x,s,hs,u,_,hrow,hstep,_⟩ := rowParamTo (k:=k) (B:=B) (S:=S) m p.val.1 p.val.2
        (by omega) (by omega) (by omega) r L hr
      exact long_row12 q b g f (hgeom p) (hh p) (hC p) r hs u hrow hstep (hfg r) c)
  let color (n:ℕ) := b (wN n) ^^ Merge.mark (g (wN n) ((eN n).val:ZMod (q (wN n)))) ^^ Merge.mark (f (wN n) (eN n))
  refine ⟨color,fun a d hd hbd c hconst ↦ ?_⟩
  let p:A := ⟨(a,d), (mem_tests ..).2 (feasible_of_bound (by omega : 2 ≤ k) hd hbd)⟩
  obtain ⟨t,ht⟩ := hAll p (mem_univ _) (!c)
  change color (a+t.val*d) = !c at ht
  have hco := hconst t.val t.isLt
  rw [ht] at hco;cases c <;> contradiction

end Erdos138.Q
