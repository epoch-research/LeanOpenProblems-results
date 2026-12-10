import Submission.LocalDefs
import Submission.SamplingProduct
import Submission.SamplingBounds

/-!
# A biclique-free reserve

Choose a uniform color in `Fin (k^8)` at each unordered pair of vertices, and
restrict `G` to the zero color class. At each target, preassign `k^88`
disjoint groups of neighbors. Hitting every group suffices for the degree
bound, while avoiding the full cross-edge set of every pair of disjoint
32-sets suffices for `BicFree`. The two requirements hold simultaneously by
finite product counting. In particular, there need not be any exceptions.
-/

open Finset SimpleGraph
namespace Weighted184
universe u
variable {V : Type u} [Fintype V]

namespace Sampling

/-- Ordered disjoint pairs of `t`-sets. -/
private noncomputable def shores (V : Type*) [Fintype V] (t : ℕ) : Finset (Finset V × Finset V) := by
  classical
  let sides := (univ : Finset V).powersetCard t
  exact (sides ×ˢ sides).filter (fun p => Disjoint p.1 p.2)

private theorem mem_shores {t : ℕ} {p : Finset V × Finset V} : p ∈ shores V t ↔
    p.1.card = t ∧ p.2.card = t ∧ Disjoint p.1 p.2 := by
  classical
  simp [shores, and_assoc]

private theorem card_shores_le (t : ℕ) : (shores V t).card ≤ (Fintype.card V)^(t+t) := by
  classical
  let sides := (univ : Finset V).powersetCard t
  calc
    _ ≤ (sides ×ˢ sides).card := card_filter_le ..
    _ = (Fintype.card V).choose t * (Fintype.card V).choose t := by simp [sides]
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul (Nat.choose_le_pow ..) (Nat.choose_le_pow ..)

private noncomputable def cross (A B : Finset V) : Finset (Sym2 V) := by
  classical
  exact (A ×ˢ B).image (fun p => s(p.1, p.2))

omit [Fintype V] in
private theorem card_cross {A B : Finset V} (hd : Disjoint A B) :
    (cross A B).card = A.card * B.card := by
  classical
  apply (card_image_of_injOn ?_).trans (card_product ..)
  intro p hp q hq he
  apply (Sym2.mk_eq_mk_iff.mp he).resolve_right
  intro hs
  exact disjoint_left.mp hd (mem_product.mp hp).1 (by rw [hs]; exact (mem_product.mp hq).2)

private def sampledGraph (G : SimpleGraph V) (S : Finset (Sym2 V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ s(x,y) ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

private theorem bicFree_of_avoid (G : SimpleGraph V) {t : ℕ} {S : Finset (Sym2 V)}
    (ha : ∀ p : shores V t, ¬ cross p.1.1 p.1.2 ⊆ S) : BicFree (sampledGraph G S) t := by
  classical
  intro A B hA hB h
  have hd : Disjoint A B := disjoint_left.mpr fun v hv hw => G.irrefl (h v hv v hw).1
  apply ha ⟨(A,B), mem_shores.mpr ⟨hA,hB,hd⟩⟩
  intro e he
  obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp he
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  exact (h x hx y hy).2

end Sampling
open Sampling

open Classical in
/-- For `k ≥ 16` one can meet the reserve degree bound at **every** target.
Only the upper bound on the order is needed. -/
theorem exists_reserve_all (G : SimpleGraph V) (X : Finset V) {k : ℕ} (hk : 16 ≤ k)
    (hb : Fintype.card V ≤ 2*k^100) (hX : ∀ x ∈ X, k^99 ≤ G.degree x) :
    ∃ R : SimpleGraph V, R ≤ G ∧ BicFree R 32 ∧ ∀ x ∈ X, k^88 ≤ R.degree x := by
  classical
  let d := k^88
  let m := k * k^8 * 200
  have room (x : X) : Nonempty (Fin d × Fin m ↪ G.neighborSet (x : V)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_neighborSet_eq_degree]
    exact (groups_fit hk).trans (hX x x.property)
  let f (x : X) := (room x).some
  let edge (p : X × Fin d) (j : Fin m) := s((p.1 : V), ((f p.1 (p.2, j)).val))
  let block (p : X × Fin d) := univ.image (edge p)
  have size (p : X × Fin d) : (block p).card = m := by
    apply (card_image_of_injective _ ?_).trans (card_univ.trans (Fintype.card_fin _))
    intro j l he
    exact congrArg Prod.snd ((f p.1).injective (Subtype.ext (Sym2.congr_right.mp he)))
  let forbid (p : shores V 32) := cross p.1.1 p.1.2
  have crossSize (p : shores V 32) : (forbid p).card = 1024 := by
    obtain ⟨hA, hB, hd⟩ := mem_shores.mp p.property
    change (cross p.1.1 p.1.2).card = 1024
    rw [card_cross hd, hA, hB]
  have countI : Fintype.card (X × Fin d) ≤ Fintype.card V * k^88 := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using
      Nat.mul_le_mul_right d X.card_le_univ
  have countJ : Fintype.card (shores V 32) ≤ (Fintype.card V)^64 := by
    rw [Fintype.card_coe]
    exact card_shores_le 32
  let : NeZero k := ⟨by omega⟩
  obtain ⟨S, hit, avoid⟩ := exists_hit_avoid (q := k^8) block forbid size crossSize
    (reserve_budget hk hb countI countJ)
  refine ⟨sampledGraph G S, fun _ _ h => h.1, bicFree_of_avoid G avoid, ?_⟩
  intro v hv
  let x : X := ⟨v,hv⟩
  have hits (i : Fin d) : ∃ j : Fin m, edge (x,i) j ∈ S := by
    obtain ⟨e, he, hS⟩ := hit (x,i)
    obtain ⟨j, _, rfl⟩ := mem_image.mp he
    exact ⟨j,hS⟩
  choose pick hp using hits
  let y (i : Fin d) : (sampledGraph G S).neighborSet v :=
    ⟨(f x (i, pick i)).val, (f x (i, pick i)).property, hp i⟩
  have hy : Function.Injective y := by
    intro i i' he
    have e : f x (i, pick i) = f x (i', pick i') := Subtype.ext
      (show (y i).val = (y i').val from congrArg Subtype.val he)
    exact congrArg Prod.fst ((f x).injective e)
  simpa only [Fintype.card_fin, card_neighborSet_eq_degree] using Fintype.card_le_of_injective y hy

open Classical in
/-- Reserve existence with at most `b/64` low-degree targets, `b = Fintype.card V`. -/
theorem exists_reserve (G : SimpleGraph V) (X : Finset V) {k : ℕ} (hk : 16 ≤ k)
    (_hlo : k^100 ≤ Fintype.card V) (hhi : Fintype.card V ≤ 2*k^100)
    (hX : ∀ x ∈ X, k^99 ≤ G.degree x) :
    ∃ R : SimpleGraph V, R ≤ G ∧ BicFree R 32 ∧
      (X.filter (fun x => R.degree x < k^88)).card ≤ Fintype.card V / 64 := by
  classical
  obtain ⟨R, hR, hf, hd⟩ := exists_reserve_all G X hk hhi hX
  refine ⟨R, hR, hf, ?_⟩
  have he : X.filter (fun x => R.degree x < k^88) = ∅ :=
    filter_eq_empty_iff.mpr fun _ hx => not_lt.mpr (hd _ hx)
  simp [he]

open Classical in
/-- The same reserve bound with a parameter of type `ℤ`. -/
theorem exists_reserve_int (G : SimpleGraph V) (X : Finset V) {k : ℤ} (hk : 16 ≤ k)
    (hlo : k^100 ≤ (Fintype.card V : ℤ)) (hhi : (Fintype.card V : ℤ) ≤ 2*k^100)
    (hX : ∀ x ∈ X, k^99 ≤ (G.degree x : ℤ)) :
    ∃ R : SimpleGraph V, R ≤ G ∧ BicFree R 32 ∧
      (X.filter (fun x => (R.degree x : ℤ) < k^88)).card ≤ Fintype.card V / 64 := by
  classical
  lift k to ℕ using (by omega : 0 ≤ k)
  obtain ⟨R, hR, hf, hd⟩ := exists_reserve G X (k := k) (by exact_mod_cast hk)
    (by exact_mod_cast hlo) (by exact_mod_cast hhi) (fun x hx => by exact_mod_cast hX x hx)
  refine ⟨R, hR, hf, ?_⟩
  simpa only [← Nat.cast_pow, Nat.cast_lt] using hd

end Weighted184
