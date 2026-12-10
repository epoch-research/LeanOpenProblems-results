import Submission.SupportDrawings

/-! Finite intersection property for actual designated-star selectors. A *single*
choice of retained edge at each stage avoids every member of a finite list of
complex polynomial tests, simultaneously on different roles and placements. -/
open Filter MvPolynomial
open Erdos104.Gaussian Erdos104.StarSupport Erdos104.GermSupport
open scoped Erdos104.Gaussian
namespace Erdos104.SupportAvoid

section Drawing
variable {R : Type*} [CommRing R] {V E E' : Type*} {s : E → Fin 3 → V}

/-- Restrict the actual edge set and move any chosen role to ordinal zero. -/
def select (a : Drawing R V E s) (f : E' ↪ E) (j : Fin 3) :
    Drawing R V E' (fun e q ↦ s (f e) ((Equiv.swap 0 j) q)) where
  site := a.site
  center := a.center ∘ f
  injSite := a.injSite
  injCenter := a.injCenter.comp f.injective
  diffSlots _ := (a.diffSlots _).comp (Equiv.swap 0 j).injective
  unit _ _ := a.unit _ _
end Drawing

section Real
variable {T : Type*} [Field T] [LinearOrder T] [IsStrictOrderedRing T]
variable {V E : Type*} {s : E → Fin 3 → V}

def affix (a : Drawing T V E s) (e : E) (j : Fin 3) : G T :=
  let b := a.site (s e j); ⟨b.1,b.2⟩

noncomputable def hits [Fintype E] (a : Drawing T V E s) (j : Fin 3) (p : Cartesian.P (G T)) : Finset E :=
  open Classical in Finset.univ.filter (fun e ↦ eval ![affix a e j,bar T (affix a e j)] p = 0)

omit [IsStrictOrderedRing T] in
lemma mem_hits [Fintype E] (a : Drawing T V E s) (j : Fin 3) (p : Cartesian.P (G T)) (e : E) :
    e ∈ hits a j p ↔ eval ![affix a e j,bar T (affix a e j)] p = 0 := by classical simp [hits]

lemma card_hits {d n m r : ℕ} (hs : OneRole T d n m) {slots : Fin r → Fin 3 → Fin n}
    (a : Drawing T (Fin n) (Fin r) slots) (j : Fin 3) (p : Cartesian.P (G T)) (hp : p ≠ 0)
    (hd : p.totalDegree ≤ d) : (hits a j p).card ≤ m := by
  classical
  let H := hits a j p
  let f := (H.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
  obtain ⟨q,hq,hqd,hp₂⟩ := Cartesian.exists_real_support p hp
  apply hs _ _ (select a f j) q hq (hqd.trans hd)
  intro e
  have he : f e ∈ H := (H.equivFin.symm e).2
  simpa only [affix,select,Equiv.swap_apply_left] using hp₂ (affix a (f e) j) ((mem_hits ..).mp he)

lemma exists_avoid {τ : Type*} [Fintype τ] {d n m r : ℕ} (hs : OneRole T d n m)
    (hm : Fintype.card τ * m < r) (s : τ → Fin r → Fin 3 → Fin n)
    (a : (l : τ) → Drawing T (Fin n) (Fin r) (s l)) (j : τ → Fin 3) (p : τ → Cartesian.P (G T))
    (hp : ∀ l, p l ≠ 0) (hd : ∀ l, (p l).totalDegree ≤ d) :
    ∃ e : Fin r, ∀ l, eval ![affix (a l) e (j l),bar T (affix (a l) e (j l))] (p l) ≠ 0 := by
  classical
  let H := fun l ↦ hits (a l) (j l) (p l)
  have hb : (Finset.univ.biUnion H).card ≤ Fintype.card τ * m := calc
    _ ≤ ∑ l, (H l).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : τ, m := Finset.sum_le_sum (fun l _ ↦ card_hits hs _ _ _ (hp l) (hd l))
    _ = _ := by simp
  by_contra! he
  have hU : Finset.univ.biUnion H = Finset.univ := Finset.eq_univ_of_forall fun e ↦ by
    obtain ⟨l,h⟩ := he e
    exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,(mem_hits ..).mpr h⟩
  simpa [hU] using (hb.trans_lt hm)

end Real

section Germ
variable {ι T τ : Type*} (u : Ultrafilter ι) [Field T] [LinearOrder T] [IsStrictOrderedRing T]
local notation "W" => Germ (u : Filter ι) (G T)

/-- FIP for actual edge selectors. The locations are encoded by `a` (time) and `j` (slot).
The index type `τ` of tests can be empty, and the number of edges may vary without bound. -/
theorem finite_tests [Fintype τ] {n r : ι → ℕ} (inh : ∀ i, 0 < r i)
    (s : (l : τ) → (i : ι) → Fin (r i) → Fin 3 → Fin (n i))
    (a : (l : τ) → (i : ι) → Drawing T (Fin (n i)) (Fin (r i)) (s l i)) (j : τ → Fin 3)
    (sparse : ∀ d C : ℕ, ∀ᶠ i in u, ∃ m, C*m < r i ∧ OneRole T d (n i) m)
    (P : τ → Cartesian.P W) (hP : ∀ l, P l ≠ 0) :
    ∃ e : (i : ι) → Fin (r i), ∀ l,
      let z := fun i ↦ affix (a l i) (e i) (j l)
      eval ![Germ.ofFun (l := (u : Filter ι)) z,Germ.ofFun (bar T ∘ z)] (P l) ≠ 0 := by
  classical
  let d := Finset.univ.sup (fun l ↦ (P l).totalDegree)
  have hnon := eventually_all.mpr fun l ↦ eventually_ne_zero u (hP l)
  have hch : ∀ᶠ i in u, ∃ e : Fin (r i), ∀ l,
      eval ![affix (a l i) e (j l),bar T (affix (a l i) e (j l))] (slice u (P l) i) ≠ 0 := by
    filter_upwards [sparse d (Fintype.card τ), hnon] with i h hi
    obtain ⟨m,hm,hsm⟩ := h
    exact exists_avoid hsm hm (fun l ↦ s l i) (fun l ↦ a l i) j _ hi
      (fun l ↦ (degree_slice_le ..).trans (Finset.le_sup (f := fun l ↦ (P l).totalDegree) (Finset.mem_univ _)))
  let (i : ι) : Nonempty (Fin (r i)) := ⟨⟨0,inh i⟩⟩
  obtain ⟨e,he⟩ := Filter.skolem.mp hch
  refine ⟨e,fun l ↦ ?_⟩
  let z := fun i ↦ affix (a l i) (e i) (j l)
  let x := fun (c : Fin 2) i ↦ ![z i,bar T (z i)] c
  have hx : (fun c ↦ Germ.ofFun (l := (u : Filter ι)) (x c)) = ![Germ.ofFun z,Germ.ofFun (bar T ∘ z)] := by
    funext c; fin_cases c <;> rfl
  change eval ![Germ.ofFun (l := (u : Filter ι)) z,Germ.ofFun (bar T ∘ z)] (P l) ≠ 0
  intro h
  have hz := (eval_zero_iff u (P l) x).mp (by rwa [hx])
  exact ((hz.and he).exists.elim fun i hi ↦ hi.2 l hi.1)

end Germ
end Erdos104.SupportAvoid
