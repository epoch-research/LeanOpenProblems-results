import Submission.NonFano.GadgetLayout

/-! # Packing the gadget in a separated, ready star sample

A private vertex lies on one specified red–blue pair. Separation forces two
pairs through the same vertex either to agree or to be internal to the same
star. Exactly in the latter case we need the disjoint lists in `Ready`.
-/

namespace NonFano.Gadget
open StarTest SignalLayout Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A common neighbor of two distinct demands sees three different branches.
The only allowed such triple consists entirely of branches of one star. -/
private theorem overlap {a : Sample 23 4 V} (hs : Separated G a) {d e : Demand} {z : V}
    (hd : z ∈ neighbors G a d) (he : z ∈ neighbors G a e) :
    d = e ∨ (redGroup d = redGroup e ∧ redGroup d = blueGroup d ∧
      redGroup e = blueGroup e ∧ port d ≠ port e) := by
  let r (k : Demand) : Branch 23 4 := (redGroup k, none)
  let b (k : Demand) : Branch 23 4 := (blueGroup k, some (port k))
  have rb (k l : Demand) : r k ≠ b l := by simp [r, b]
  have inc (k : Demand) (h : z ∈ neighbors G a k) :
      G.Adj z (branch a (r k)) ∧ G.Adj z (branch a (b k)) := by
    have hh := mem_inter.mp h
    exact ⟨((G.mem_neighborFinset ..).mp hh.1).symm, ((G.mem_neighborFinset ..).mp hh.2).symm⟩
  obtain ⟨rd,bd⟩ := inc d hd
  obtain ⟨re,be⟩ := inc e he
  have hr : redGroup d = redGroup e := by
    by_contra hn
    exact hs.noMixedTriple (r d) (r e) (b d) (fun h => hn (congrArg Prod.fst h))
      (rb _ _) (rb _ _) (fun h => hn h.1) ⟨z, rd, re, bd⟩
  by_cases hbb : b d = b e
  · exact Or.inl (demand_ext hr (congrArg Prod.fst hbb) (Option.some.inj (congrArg Prod.snd hbb)))
  have hsame : redGroup d = blueGroup d ∧ redGroup d = blueGroup e := by
    by_contra hn
    exact hs.noMixedTriple (r d) (b d) (b e) (rb _ _) (rb _ _) hbb hn ⟨z,rd,bd,be⟩
  exact Or.inr ⟨hr, hsame.1, hr.symm.trans hsame.2,
    fun hu => hbb (Prod.ext (hsame.1.symm.trans hsame.2) (congrArg some hu))⟩

/-- Per-demand lists before using the separation hypotheses. The internal
lists avoid their center and are disjoint across the two ports of a star.
Cross demands just need their given codegree lower bound. -/
private theorem ready_lists (a : Sample 23 4 V) (hc : CrossRich G a) (hy : ∀ i, Ready G (a i)) :
    ∃ E : (d : Demand) → Fin d.size ↪ V,
      (∀ d j, E d j ∈ neighbors G a d) ∧
      (∀ d j, redGroup d = blueGroup d → E d j ≠ (a (redGroup d)).center) ∧
      (∀ d e, redGroup d = blueGroup d → redGroup e = blueGroup e →
        redGroup d = redGroup e → port d ≠ port e → ∀ j k, E d j ≠ E e k) := by
  choose f g hfg hf hg using hy
  let reserved (i : Fin 23) (u : Fin 4) := if u = 0 then univ.map (f i) else univ.map (g i)
  let pool (d : Demand) := if redGroup d = blueGroup d then reserved (redGroup d) (port d)
    else neighbors G a d
  have local_pool {d : Demand} (h : redGroup d = blueGroup d) :
      pool d = reserved (redGroup d) (port d) := if_pos h
  have local_mem {d : Demand} (h : redGroup d = blueGroup d) {z : V} (hz : z ∈ pool d) :
      z ∈ (neighbors G a d).erase (a (redGroup d)).center := by
    rw [local_pool h] at hz
    rcases internal_cases h with h0 | ⟨h1,_⟩
    · simp only [reserved, if_pos h0] at hz
      obtain ⟨j,_,rfl⟩ := mem_map.mp hz
      simpa only [neighbors, ← h, h0] using hf (redGroup d) j
    · simp only [reserved, if_neg (show port d ≠ 0 from h1 ▸ (by decide : (1 : Fin 4) ≠ 0))] at hz
      obtain ⟨j,_,rfl⟩ := mem_map.mp hz
      simpa only [neighbors, ← h, h1] using hg (redGroup d) j
  have hsize (d : Demand) : d.size ≤ (pool d).card := by
    by_cases h : redGroup d = blueGroup d
    · rw [local_pool h]
      rcases internal_cases h with h0 | ⟨h1, h4⟩
      · simpa [reserved, h0] using size_le_five d
      · simpa [reserved, h1] using h4
    · simp only [pool, if_neg h]
      exact (size_le_five d).trans ((by decide : 5 ≤ 9).trans (hc _ _ h _))
  have disj (i : Fin 23) : Disjoint (univ.map (f i)) (univ.map (g i)) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨j,_,rfl⟩ := mem_map.mp hz
    obtain ⟨k,_,hk⟩ := mem_map.mp hz'
    exact hfg i j k hk.symm
  have disj_pool {d e : Demand} (hd : redGroup d = blueGroup d) (he : redGroup e = blueGroup e)
      (hr : redGroup d = redGroup e) (hu : port d ≠ port e) : Disjoint (pool d) (pool e) := by
    rw [local_pool hd, local_pool he, ← hr]
    rcases internal_cases hd with h0 | ⟨h1,_⟩ <;> rcases internal_cases he with h0' | ⟨h1',_⟩
    · exact (hu (h0.trans h0'.symm)).elim
    · simpa [reserved, h0, h1'] using disj (redGroup d)
    · simpa [reserved, h1, h0'] using (disj (redGroup d)).symm
    · exact (hu (h1.trans h1'.symm)).elim
  choose E hE using fun d => ThickUI.Aux.pick_from (ι := Fin d.size) (pool d) (by
    simpa only [Fintype.card_fin] using hsize d)
  refine ⟨E, ?_, ?_, ?_⟩
  · intro d j
    by_cases h : redGroup d = blueGroup d
    · exact mem_of_mem_erase (local_mem h (hE d j))
    · simpa only [pool, if_neg h] using hE d j
  · intro d j h; exact (mem_erase.mp (local_mem h (hE d j))).1
  · intro d e hd he hr hu j k heq
    exact disjoint_left.mp (disj_pool hd he hr hu) (hE d j) (heq ▸ hE e k)

/-- A separated, cross-rich sample that is ready in every group realizes a
copy, including all private vertices of the gadget. -/
theorem noReadySample_of_free {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hf : graph.Free G) : StarTest.NoReadySample G := by
  intro a hs hc hy
  obtain ⟨E,hn,hcenter,hdis⟩ := ready_lists a hc hy
  let v : Priv ↪ V := ⟨fun q => E q.1 q.2, by
    rintro ⟨d,j⟩ ⟨e,k⟩ heq
    change E d j = E e k at heq
    have hde : d = e := by
      rcases overlap hs (hn d j) (show E d j ∈ neighbors G a e from heq ▸ hn e k) with h | ⟨hr,hd,he,hu⟩
      · exact h
      · exact (hdis d e hd he hr hu j k heq).elim
    subst e
    exact congrArg (Sigma.mk d) ((E d).injective heq)⟩
  apply hf (copy_of_packed a hs.injective hs.incident v ?_ (fun q => hn q.1 q.2))
  rintro ⟨i, o⟩ ⟨d,j⟩ heq
  have h := mem_inter.mp (hn d j)
  have hr : G.Adj (E d j) (branch a (redGroup d, none)) := ((G.mem_neighborFinset ..).mp h.1).symm
  have hb : G.Adj (E d j) (branch a (blueGroup d, some (port d))) := ((G.mem_neighborFinset ..).mp h.2).symm
  rcases o with _ | c
  · change (a i).center = E d j at heq
    have h₁ : i = redGroup d := by
      by_contra hne; exact hs.noOtherCenter i _ hne (heq ▸ hr)
    have h₂ : i = blueGroup d := by
      by_contra hne; exact hs.noOtherCenter i _ hne (heq ▸ hb)
    exact hcenter d j (h₁.symm.trans h₂) (heq.symm.trans (congrArg (fun k => (a k).center) h₁))
  · change branch a (i,c) = E d j at heq
    exact hs.noBranchAdj (i,c) (redGroup d, none) (heq ▸ hr)

end NonFano.Gadget
