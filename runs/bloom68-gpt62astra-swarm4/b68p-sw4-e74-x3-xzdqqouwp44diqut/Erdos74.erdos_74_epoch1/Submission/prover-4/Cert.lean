import Submission.Core

/-!
Small non-bipartiteness certificates for a set contained in a bounded-radius
neighborhood of a bounded number of centers. A short path to a center forces
the color of its starting vertex given the color of its center.
-/

namespace Erdos74

open SimpleGraph
universe u
variable {V : Type u}

private theorem goodOn_sub {G : SimpleGraph V} {A B : Set V} {c : V → Bool}
    (h : GoodOn G B c) (hs : A ⊆ B) : GoodOn G A c :=
  fun _ _ ha hb hab => h (hs ha) (hs hb) hab

/-- A trace to a center, recorded by its vertex set and its color transition. -/
private theorem forcedTrace (G : SimpleGraph V) (X : Finset V) (r : ℕ) {v : V}
    (hv : v ∈ ballN G X r) : ∃ (T : Finset V) (x : X) (p : Bool → Bool),
      T.card ≤ r+1 ∧ v ∈ T ∧ ∀ c, GoodOn G (T : Set V) c → c v = p (c x) := by
  classical
  induction r generalizing v with
  | zero => exact ⟨{v}, ⟨v, hv⟩, id, by simp, by simp, fun _ _ => rfl⟩
  | succ r ih =>
    rcases hv with hv | ⟨w, hw, hwv⟩
    · obtain ⟨T, x, p, ht, hvt, hf⟩ := ih hv
      exact ⟨T, x, p, by omega, hvt, hf⟩
    · obtain ⟨T, x, p, ht, hwt, hf⟩ := ih hw
      refine ⟨insert v T, x, fun b => !(p b), (Finset.card_insert_le _ _).trans (by omega),
        by simp, ?_⟩
      intro c hc
      have hcw := hf c (goodOn_sub hc (by simp))
      have hne : c w ≠ c v := hc (by simp [hwt]) (by simp) hwv
      change c v = !(p (c x))
      rw [← hcw]
      cases hw' : c w <;> cases hv' : c v <;> simp_all

private theorem badPair {G : SimpleGraph V} {U : Set V} (h : ¬ ∃ c, GoodOn G U c)
    (d : U → Bool) : ∃ a b : U, G.Adj a b ∧ d a = d b := by
  classical
  by_contra! hn
  refine h ⟨fun v => if hv : v ∈ U then d ⟨v, hv⟩ else false, ?_⟩
  intro v w hv hw ha
  simpa only [dif_pos hv, dif_pos hw] using hn ⟨v, hv⟩ ⟨w, hw⟩ ha

def certBound (m r : ℕ) : ℕ := 2^m * (2*(r+1))

/-- Nonbipartiteness among `U` inside a ball has a certificate (not required to
lie wholly in `U`). For each initial coloring of the centers we include the two
traces to a monochromatic edge of its tentative extension. -/
theorem nonbip_cert {G : SimpleGraph V} {m r : ℕ} {U : Set V} (X : Finset V)
    (hx : X.card ≤ m) (hdom : U ⊆ ballN G X r) (h : ¬ ∃ c, GoodOn G U c) :
    ∃ T : Finset V, T.card ≤ certBound m r ∧ ¬ ∃ c, GoodOn G (T : Set V) c := by
  classical
  choose T ctr p hcard hmem hforce using
    fun v : U => forcedTrace G X r (hdom v.property)
  let ext (a : X → Bool) (v : U) := p v (a (ctr v))
  choose v w hadj heq using fun a : X → Bool => badPair h (ext a)
  let K (a : X → Bool) := T (v a) ∪ T (w a)
  let S := Finset.univ.biUnion K
  have hk (a : X → Bool) : (K a).card ≤ 2*(r+1) :=
    (Finset.card_union_le _ _).trans (by have := hcard (v a); have := hcard (w a); omega)
  refine ⟨S, ?_, ?_⟩
  · have hm : (Finset.univ : Finset (X → Bool)).card ≤ 2^m := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      exact Nat.pow_le_pow_right (by decide) hx
    exact (Finset.card_biUnion_le_card_mul _ K _ (fun a _ => hk a)).trans
      (Nat.mul_le_mul_right _ hm)
  · rintro ⟨c, hc⟩
    let a : X → Bool := fun x => c x
    have hs (a' : X → Bool) : K a' ⊆ S :=
      fun u hu => Finset.mem_biUnion.mpr ⟨a', Finset.mem_univ _, hu⟩
    have h1 : T (v a) ⊆ S := Finset.Subset.trans Finset.subset_union_left (hs a)
    have h2 : T (w a) ⊆ S := Finset.Subset.trans Finset.subset_union_right (hs a)
    apply hc (h1 (hmem (v a))) (h2 (hmem (w a))) (hadj a)
    exact (hforce _ c (goodOn_sub hc h1)).trans
      ((heq a).trans (hforce _ c (goodOn_sub hc h2)).symm)

private theorem seed_mem_ball {G : SimpleGraph V} {X : Finset V} {v : V} (hv : v ∈ X)
    (r : ℕ) : v ∈ ballN G X r := by
  induction r with
  | zero => exact hv
  | succ r ih => exact Or.inl ih

/-- Deleting one edge from the metric graph preserves bounded domination once
its endpoints have been added as centers. -/
theorem ballN_del_single {G : SimpleGraph V} (X : Finset V) (r : ℕ) (a b : V)
    [DecidableEq V] : ballN G X r ⊆
      ballN (G.deleteEdges {s(a,b)}) (insert a (insert b X)) r := by
  induction r with
  | zero => intro v hv; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv)
  | succ r ih =>
    rintro v (hv | ⟨w, hw, hwv⟩)
    · exact Or.inl (ih hv)
    · by_cases he : s(w,v) = s(a,b)
      · rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
        all_goals (apply seed_mem_ball; simp)
      · exact Or.inr ⟨w, ih hw, deleteEdges_adj.mpr ⟨hwv, he⟩⟩

/-- Forgetting the endpoints of the exceptional edges leaves a properly
colored subgraph. -/
theorem fewOn_outside {G : SimpleGraph V} {U : Set V} {k : ℕ} (h : FewOn G U k) :
    ∃ D' : Finset V, D'.card ≤ 2*k ∧ ∃ c, GoodOn G (U \ (D' : Set V)) c := by
  classical
  obtain ⟨c, bad, hcard, hbad⟩ := h
  refine ⟨bad.biUnion Sym2.toFinset, ?_, c, ?_⟩
  · have h := Finset.card_biUnion_le_card_mul bad Sym2.toFinset 2
        (fun b _ => by rw [Sym2.card_toFinset]; split <;> decide)
    omega
  · intro v w hv hw ha heq
    exact hv.2 (Finset.mem_biUnion.mpr ⟨s(v,w), hbad hv.1 hw.1 ha heq,
      by simp [Sym2.toFinset_mk_eq]⟩)

end Erdos74
