import Submission.HeavyRouteTree
import Submission.HeavyRouteSelect
import Submission.HeavyRouteAssemble

noncomputable section
open scoped Classical
open Function Finset

namespace Erdos571
namespace HeavyRoute

/-- Pack the short joins after all the branches, left endpoints and tails have
been fixed. The reserved set includes even the unselected parts of the tree. -/
private theorem routeTree {V : Type} {G : SimpleGraph V} {i h C B M n m : ℕ}
    (R : Reservoir G i C B M) (T : Tree G R.Y R.w n m h) (x : Fin n ↪ V) (p : Fin n ↪ Fin m)
    (hx : ∀ a, x a ∈ R.X ∧ x a ∉ T.stock)
    (hrich : ∀ e : Fin n × Fin n, R.Rich (x e.1) (T.tip (e.1,p e.2)))
    (hB : 2 + m + n*m*h + n + n*n*i ≤ B) : ∃ D : Router G (i+h), FullRouter D n := by
  let : Nonempty V := ⟨R.w⟩
  let pick (e : Fin n × Fin n) := (e.1,p e.2)
  let u := p.trans T.u
  let W := T.stock ∪ points x
  have hW : W.card + Fintype.card (Fin n × Fin n)*i ≤ B := by
    have h := card_union_le T.stock (points x)
    have h' := T.card_stock_le
    simp only [card_points, Fintype.card_fin] at h
    simp only [W, Fintype.card_prod, Fintype.card_fin]
    omega
  obtain ⟨f, hf, hfree, hjoin⟩ := packBlocks (k := i) W
    (fun e g => (x e.1 :: (List.ofFn g ++ [T.tip (pick e)])).IsChain G.Adj) hW (by
      intro e A hA
      obtain ⟨g, hg, havoid, hc⟩ := R.join _ (hx e.1).1 _ (T.tip_mem (pick e)) (hrich e) A (by omega)
      exact ⟨g, hg, fun j => (havoid j).1, hc⟩)
  let tail e := T.tail (pick e)
  have hPick : Injective pick := by
    intro e d H
    exact Prod.ext (Prod.mk_inj.mp H).1 (p.injective (Prod.mk_inj.mp H).2)
  have htail : Injective (uncurry tail) := restrictPrivate T.privateTail pick hPick
  have hxy {v} (hv : v ∈ points x) : v ∉ T.stock := by
    obtain ⟨a,rfl⟩ := mem_points.mp hv
    exact (hx a).2
  have hwBase : R.w ∈ base R.w T.b T.u := mem_insert_self ..
  have hbBase : T.b ∈ base R.w T.b T.u := mem_insert_of_mem (mem_insert_self ..)
  have huBase : points u ⊆ base R.w T.b T.u := by
    intro v hv
    obtain ⟨a,rfl⟩ := mem_points.mp hv
    exact mem_insert_of_mem (mem_insert_of_mem (in_points T.u (p a)))
  have hsep : Disjoint (points x) (points u) :=
    disjoint_left.mpr fun _ hv hu => hxy hv (T.base_subset (huBase hu))
  have hw : R.w ∉ points x ∪ points u := by
    intro H
    rcases mem_union.mp H with H | H
    · exact hxy H (T.base_subset hwBase)
    · obtain ⟨a,ha⟩ := mem_points.mp H
      exact T.branch_ne (p a) ha
  have hb : T.b ∉ points x ∪ points u := by
    intro H
    rcases mem_union.mp H with H | H
    · exact hxy H (T.base_subset hbBase)
    · obtain ⟨a,ha⟩ := mem_points.mp H
      exact (T.branch_adj (p a)).ne' ha
  have outside {v : V} (hbase : v ∉ base R.w T.b T.u) (hx' : v ∉ points x) :
      v ≠ R.w ∧ v ≠ T.b ∧ v ∉ points x ∪ points u :=
    ⟨fun H => hbase (H ▸ hwBase), fun H => hbase (H ▸ hbBase),
      fun H => (mem_union.mp H).elim hx' (fun hu => hbase (huBase hu))⟩
  refine routerOfBlocks R.w T.b x u (fun e => Fin.append (f e) (tail e)) T.poles hsep hw hb
    (fun a => R.wAdj _ (hx a).1) (fun a => T.branch_adj (p a)) ?_ ?_ ?_
  · apply appendPrivate hf htail
    intro e j d l H
    exact hfree e j (mem_union_left _ (H ▸ T.tail_mem (pick d) l))
  · intro e j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left]
      exact outside (fun H => hfree e k (mem_union_left _ (T.base_subset H)))
        (fun H => hfree e k (mem_union_right _ H))
    · rw [Fin.append_right]
      exact outside (T.tailFree (pick e) k) (fun H => hxy H (T.tail_mem (pick e) k))
  · intro e
    exact appendChain (hjoin e) (T.chain (pick e)) (T.head (pick e))

end HeavyRoute

open HeavyRoute in
/-- Embed a complete anchored subdivision in the reservoir. -/
theorem reservoir_router (i h C s : ℕ) (hC : 0 < C) :
    ∃ B M : ℕ, ∀ {V : Type} [Fintype V] {G : SimpleGraph V}, Reservoir G i C B M →
      ∃ R : Router G (i+h), FullRouter R s := by
  let n := max s 1
  let m := n * (2*C+1)^n
  let B := 10 * (n+1) * (m+1) * (i+h+2)
  -- Two poles, all candidates and their tails, the `n` chosen left endpoints,
  -- and at most `n*n*i` interiors of short joins.
  have hnm : n ≤ m := by
    have hp : 1 ≤ (2*C+1)^n := Nat.one_le_pow _ _ (by omega)
    simpa only [one_mul, mul_one] using Nat.mul_le_mul_left n hp
  have budget : 2 + m + n*m*h + n + n*n*i ≤ B := by
    calc
      _ ≤ 2 + m + n*m*h + n + n*m*i :=
        Nat.add_le_add_left (Nat.mul_le_mul_right i (Nat.mul_le_mul_left n hnm)) _
      _ ≤ _ := by dsimp only [B]; ring_nf; omega
  refine ⟨B, 10*(B+1), ?_⟩
  intro V _ G R
  obtain ⟨T⟩ := buildTree R n m h (by omega)
  obtain ⟨x,K,_,hcard,hx,hrich⟩ := selectRows R hC n n T.stock (univ : Finset (Fin m))
    (fun a u => T.tip (a,u)) (by have := T.card_stock_le; omega)
    (by simp [m]) (fun a u _ => T.tip_mem (a,u))
  obtain ⟨p,hp⟩ := enumerate K hcard
  obtain ⟨D,hD⟩ := routeTree R T x p hx (fun e => hrich e.1 (p e.2) (hp e.2)) budget
  have hs : s ≤ n := le_max_left ..
  exact ⟨D, hs.trans hD.1, hs.trans hD.2.1, hD.2.2⟩

end Erdos571
