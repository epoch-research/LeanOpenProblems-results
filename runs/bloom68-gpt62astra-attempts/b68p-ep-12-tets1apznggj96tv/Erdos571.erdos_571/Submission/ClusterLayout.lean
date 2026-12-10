import Submission.Interfaces
import Submission.ClusterLayoutAssembly

/-!
# A cluster forces a capped subdivision

Write `k+1 = q*j+t`. The false-color cores are chosen on the side at
`q` jumps' distance from `S`. A dense family of clean jumps from a reserved
vertex supplies the other cap, with robust `t`-step continuations from its
neighbor cores into `S`. Alternating jumps and these tails route all edges.
-/

namespace E571

open Finset Route ClusterLayoutAux

private theorem choose_entries (I : Type) [Fintype I] {W : Type} (P : Finset W)
    (h : Fintype.card I ≤ P.card) : ∃ f : I ↪ W, ∀ i, f i ∈ P := by
  classical
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (β := ↥P) (by simpa using h)
  exact ⟨g.trans (Function.Embedding.subtype _), fun i => (g i).property⟩

open scoped Classical in
private theorem pick_x (I : Type) [Fintype I] {W : Type} {G : SimpleGraph W}
    {A S : Finset W} {a₀ u v : W} {s : ℕ} (hdis : Disjoint A S) (ha : a₀ ∈ A)
    (hu : u ∉ A) (hv : v ∉ A) (hA : A.card = s) (hadj : ∀ a ∈ A, G.Adj u a)
    (hS : s ≤ (S.filter (G.Adj v)).card) (hI : Fintype.card I < s) (q : ℕ) :
    ∃ cx ∉ A, ∃ X : I ↪ W, ∀ i, X i ∈ side A S q ∧ G.Adj cx (X i) ∧ X i ≠ a₀ := by
  classical
  by_cases ho : q % 2 = 1
  · have hcard : Fintype.card I ≤ (A.erase a₀).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨X, hX⟩ := choose_entries I _ hcard
    refine ⟨u, hu, X, fun i => ?_⟩
    obtain ⟨hne, hm⟩ := mem_erase.mp (hX i)
    exact ⟨by simpa [side, ho] using hm, hadj _ hm, hne⟩
  · obtain ⟨X, hX⟩ := choose_entries I _ (hI.le.trans hS)
    refine ⟨v, hv, X, fun i => ?_⟩
    obtain ⟨hm, hxy⟩ := mem_filter.mp (hX i)
    exact ⟨by simpa [side, ho] using hm, hxy, fun he => disjoint_left.mp hdis ha (he ▸ hm)⟩

private theorem layout_from_cores (H : Shape) {W : Type} {G : SimpleGraph W} {k K : ℕ}
    (hK : 2 + Fintype.card H.V + Fintype.card H.E*k + (k+1) ≤ K)
    {cx cy : W} (hcc : cx ≠ cy) (X Y : H.V ↪ W) (hXY : ∀ v w, X v ≠ Y w)
    (hxY : ∀ v, cx ≠ Y v) (hyX : ∀ v, cy ≠ X v)
    (hadx : ∀ v, G.Adj cx (X v)) (hady : ∀ v, G.Adj cy (Y v))
    (hr : ∀ e, Routable G K (k+1) (X (H.src e)) (Y (H.dst e))) : Nonempty (Layout H k G) := by
  let cap (b : Bool) := if b then cy else cx
  let core (v : H.V) := if H.col v then Y v else X v
  have hcinj : Function.Injective cap := by
    intro b d h
    cases b <;> cases d
    · rfl
    · exact (hcc h).elim
    · exact (hcc h.symm).elim
    · rfl
  have hvinj : Function.Injective core := by
    intro v w h
    dsimp [core] at h
    split at h <;> split at h
    · exact Y.injective h
    · exact (hXY w v h.symm).elim
    · exact (hXY v w h).elim
    · exact X.injective h
  have hsep (b : Bool) (v : H.V) : cap b ≠ core v := by
    cases b <;> cases hc : H.col v
    · simpa [cap, core, hc] using (hadx v).ne
    · simpa [cap, core, hc] using hxY v
    · simpa [cap, core, hc] using hyX v
    · simpa [cap, core, hc] using (hady v).ne
  let seed : Bool ⊕ H.V ↪ W := ⟨Sum.elim cap core, Sum.elim_injective.mpr ⟨hcinj, hvinj, hsep⟩⟩
  apply layout_of_routable H k K seed _ hK
  · intro e
    change Routable G K (k+1) (core (H.src e)) (core (H.dst e))
    simpa [core, H.src_col, H.dst_col] using hr e
  · intro v
    change G.Adj (cap (H.col v)) (core v)
    cases hc : H.col v
    · simpa [cap, core, hc] using hadx v
    · simpa [cap, core, hc] using hady v

/-- At each admissible jump length a sufficiently large cluster forces a layout.
The cluster width `s` is fixed before the endpoint-density parameter `B`.
Only the jump multiplicity and degree threshold depend on `B`. -/
theorem cluster_layout (H : Shape) (k j : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k+1) :
    ∃ s ≥ 1, ∀ B : ℕ, ∃ M D₀ : ℕ,
      ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (D : ℕ),
        D₀ ≤ D → (∀ v, G.degree v ≤ D) → Cluster G j s M B D → Nonempty (Layout H k G) := by
  classical
  let q := (k+1)/j
  let t := (k+1)%j
  have hq : 0 < q := Nat.div_pos hjk (by omega)
  have ht : t < j := Nat.mod_lt _ (by omega)
  have hspl : q*j+t = k+1 := by simpa [q, t, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div (k+1) j
  let V := Fintype.card H.V
  let E := Fintype.card H.E
  let K := 2 + V + E*k + (k+1)
  let s := K + 100*(k+3)*(1+E+V) + 1
  let z := s + V + 2
  let L := K + z + V + 3
  have hKs : K < s := by dsimp [s]; omega
  have hVs : Fintype.card H.V < s := by change V < s; dsimp [K] at hKs; omega
  refine ⟨s, by omega, fun B => ?_⟩
  let M := z + 2*B*((t+1)*L+1) + K
  refine ⟨M, 2*B*z+1, ?_⟩
  intro W inst G dec D hD hdeg hcl
  obtain ⟨A₀, S, u, v, hdis₀, hu, hv, hA₀, hadj, hSn, hdens, hjump⟩ := hcl
  obtain ⟨A, hAA, hA⟩ := exists_subset_card_eq hA₀
  have hdis : Disjoint A S := hdis₀.mono_left hAA
  obtain ⟨a₀, ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨cx, hcx, X, hX⟩ := pick_x H.V hdis ha (fun h => hu (hAA h)) (fun h => hv (hAA h))
    hA (fun a h => hadj a (hAA h)) hSn hVs q
  let Z := insert cx ((A.erase a₀) ∪ univ.map X)
  have hxZ : cx ∈ Z := mem_insert_self ..
  have hXZ (i) : X i ∈ Z := mem_insert_of_mem (mem_union_right _ (mem_map.mpr ⟨i, mem_univ _, rfl⟩))
  have haZ : a₀ ∉ Z := by
    intro h
    rcases mem_insert.mp h with he | h
    · exact hcx (he ▸ ha)
    rcases mem_union.mp h with h | h
    · exact (mem_erase.mp h).1 rfl
    · obtain ⟨i, -, he⟩ := mem_map.mp h
      exact (hX i).2.2 he
  have hZ : Z.card ≤ z := by
    have h₁ := card_insert_le cx ((A.erase a₀) ∪ univ.map X)
    have h₂ := card_union_le (A.erase a₀) (univ.map X)
    have h₃ : (A.erase a₀).card ≤ A.card := card_le_card (erase_subset ..)
    simp only [card_map, card_univ] at h₂
    change _ ≤ _ + V at h₂
    change Z.card ≤ _ at h₁
    dsimp [z]; omega
  obtain ⟨cy, hcy, hbr⟩ := branching_cap (G := G) (n := t+1) (L := L) hj (by omega) (by omega)
    haZ hdeg hdens (hjump a₀ (hAA ha))
    (by have := Nat.mul_le_mul_left (2*B) hZ; omega) (by dsimp [M]; omega)
  let Z₁ := insert a₀ Z
  let Z₂ := insert cy Z₁
  have hz₁ : Z₁.card ≤ z+1 := (card_insert_le ..).trans (Nat.add_le_add_right hZ _)
  have hz₂ : Z₂.card ≤ z+2 := (card_insert_le ..).trans (Nat.add_le_add_right hz₁ _)
  obtain ⟨P, hP, hpbr⟩ := branch_neighbors hbr
  have hYP : Fintype.card H.V ≤ (P \ Z₂).card := by
    have hb := card_le_card_sdiff_add_card (s := P) (t := Z₂)
    change V ≤ _; dsimp [L] at hP; omega
  obtain ⟨Y, hY⟩ := choose_entries H.V _ hYP
  have hYP' (i) : G.Adj cy (Y i) ∧ Branch G S L t (Y i) := hpbr _ (mem_sdiff.mp (hY i)).1
  have hYZ (i) : Y i ∉ Z := fun h => (mem_sdiff.mp (hY i)).2 (mem_insert_of_mem (mem_insert_of_mem h))
  apply layout_from_cores H (k := k) (K := K) (cx := cx) (cy := cy) (by rfl) (fun h => hcy (h ▸ hxZ)) X Y
    (fun i w h => hYZ w (h ▸ hXZ i)) (fun i h => hYZ i (h ▸ hxZ)) (fun i h => hcy (h.symm ▸ hXZ i))
    (fun i => (hX i).2.1) (fun i => (hYP' i).1)
  intro e
  rw [← hspl]
  exact route_branch (by omega) hq (show K ≤ M by dsimp [M]; omega) (hA ▸ hKs.le)
    (hKs.le.trans (hSn.trans (@card_filter_le _ S (G.Adj v) (fun _ => Classical.propDecidable _)))) (fun a h b hb => hjump a (hAA h) b hb)
    Z₁ (by dsimp [L]; omega) (hX (H.src e)).1 t (hYP' (H.dst e)).2

end E571
