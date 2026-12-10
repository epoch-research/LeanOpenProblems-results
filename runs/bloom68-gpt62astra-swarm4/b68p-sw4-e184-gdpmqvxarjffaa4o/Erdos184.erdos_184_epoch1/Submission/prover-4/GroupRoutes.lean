import Submission.CoreRoute
import Submission.GroupExtend
import Submission.GroupForbid
import Submission.GroupLoss
import Submission.GroupBudget

/-! # Simultaneous, vertex-simple grouped routing inside a compressible dense core -/

namespace EG184
open SimpleGraph GroupRoute
open scoped Classical

/-- Route all prescribed pairs in a cut-dense core, keeping supports within a group disjoint and
never spending an edge twice. The unspent core retains half its cut density. Endpoints of one
request may coincide, in which case the returned simple path is trivial. -/
theorem CutDense.exists_group_routes {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {G : SimpleGraph V} {t k q : ℕ} (hG : CutDense G (2*t))
    (a b : I → V) (g : I → J) (ht : 100 ≤ t) (hk : (100*t)^100 ≤ k)
    (hhalf : k ≤ 2 * Fintype.card V) (hcount : t^80 * Fintype.card I ≤ k^2)
    (hpalette : q*t^24 ≤ 2*k)
    (hgroup : ∀ i, (Finset.univ.filter (fun j => g j = g i)).card ≤ q)
    (hload : ∀ v, t^20 * ((Finset.univ.filter (fun i => a i = v)).card +
      (Finset.univ.filter (fun i => b i = v)).card) ≤ k)
    (sep : ∀ i j, i ≠ j → g i = g j → Disjoint ({a i,b i}:Finset V) ({a j,b j}:Finset V)) :
    ∃ p : ∀ i, G.Walk (a i) (b i), (∀ i, (p i).IsPath) ∧
      (∀ i j, i ≠ j → Disjoint (p i).edgeSet (p j).edgeSet) ∧
      (∀ i j, g i = g j → i ≠ j → List.Disjoint (p i).support (p j).support) ∧
      CutDense (G.deleteEdges (⋃ i, (p i).edgeSet)) (4*t) := by
  classical
  let h := k/t^4 + 1
  let d := k/t^20
  let L := 8*t
  let bmax := Fintype.card I*(L+1)/h + q*(L+3)
  have budget : 4*(2*t)*(2*(h+d)+bmax) ≤ Fintype.card V := by
    dsimp only [h,d,bmax,L]
    rw [← Nat.add_assoc]
    exact group_budget ht hk hhalf hcount hpalette
  have he (v : V) : (Finset.univ.filter (fun i => a i = v)).card +
      (Finset.univ.filter (fun i => b i = v)).card ≤ d :=
    (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < t) _)).2 (by simpa only [mul_comm (t^20)] using hload v)
  have ht' : 1 ≤ 2*t := by omega
  have pack (s : Finset I) : ∃ p : ∀ i, G.Walk (a i) (b i), Packed G a b g s p L h := by
    induction s using Finset.induction_on with
    | empty =>
      let p (i : I) := Classical.choose (hG.exists_short_path ht' (a i) (b i))
      exact ⟨p, packed_empty G a b g p L h⟩
    | @insert i s hi ih =>
      obtain ⟨p, K⟩ := ih
      let Z := forbidden G a b g s p h i
      let U : Set (Sym2 V) := ↑(used G a b s p)
      have hZ : Z.card ≤ bmax := K.forbidden_card i (Nat.succ_pos (k/t^4)) hgroup
      have hs : 4*(2*t)*(2*(h+d)+Z.card) ≤ Fintype.card V :=
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left hZ _)).trans budget
      obtain ⟨hxa,hxb⟩ := K.terminals_free hi sep
      obtain ⟨w, hw, hlen, hz⟩ := hG.exists_short_path_avoiding' (H := G.deleteEdges U) Z
        (fun x _ => K.loss_le he x) ht' hs hxa hxb
      let w' := w.mapLe (G.deleteEdges_le U)
      apply K.extend hi w' (hw.mapLe _)
      · simpa only [w', Walk.length_mapLe, L, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hlen
      · simpa only [w', Walk.support_mapLe_eq_support] using hz
      · exact (route_lift_delete w).2
  obtain ⟨p,K⟩ := pack Finset.univ
  refine ⟨p, fun i => K.path i (Finset.mem_univ _), fun i j => K.disj i (Finset.mem_univ _) j (Finset.mem_univ _),
    fun i j hgj hne => K.apart i (Finset.mem_univ _) j (Finset.mem_univ _) hne hgj, ?_⟩
  have hsize : 4*(2*t)*(2*(h+d)) ≤ Fintype.card V :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ bmax)).trans budget
  have hres := hG.of_loss (K.loss_le he) hsize
  rwa [used_univ_set, ← Nat.mul_assoc] at hres

end EG184
