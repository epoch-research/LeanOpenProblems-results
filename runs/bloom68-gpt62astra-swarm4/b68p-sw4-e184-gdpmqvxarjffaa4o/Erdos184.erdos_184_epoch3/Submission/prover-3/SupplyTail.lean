import Submission.ColorLink
import Submission.ColorSpec

/-! # Color concentration on an ordered intercluster supply -/

namespace Erdos184.Dense

open SimpleGraph

variable {W K : Type*}

private lemma pattern_link (c : W → Palette) (b t : Bool) (p : W × W) :
    pattern c b t s(p.1, p.2) ↔ if t then (c p.1).1 = b ∧ c p.1 = c p.2
      else (c p.1).1 = b ∧ (c p.2).1 = b ∧ (c p.1).2 ≠ (c p.2).2 := by
  cases t <;> simp [pattern, Prod.ext_iff]
  grind

open scoped Classical in
/-- With distinct source and target clusters a vertex can occur on only one side. -/
private lemma incident_link_count (S : Finset (W × W)) (cl : W → K) {i j : K} (hij : i ≠ j)
    (hcl : ∀ p ∈ S, cl p.1 = i ∧ cl p.2 = j) (v : W) :
    (S.filter (fun p => v ∈ s(p.1, p.2))).card =
      if cl v = i then linkLoad Prod.fst S v else linkLoad Prod.snd S v := by
  split_ifs <;> apply congrArg Finset.card <;> apply Finset.filter_congr <;> intro p hp <;>
    obtain ⟨h₁, h₂⟩ := hcl p hp <;> rw [Sym2.mem_iff] <;> grind

/-- The ordered supply between two clusters obeys the graph color-pattern tail bound. -/
theorem supply_tail [Fintype W] [Fintype K] (A : SimpleGraph W) (cl : W → K)
    (supply : K → K → Finset (W × W)) (s L M T : ℕ) (hT : 0 < T)
    (ap : ClusterApprox A cl s L M T supply) (i j : K) (b eqIdx : Bool) :
    frac (linkBad (supply i j) b eqIdx) ≤ (10 ^ 5 : ℝ) * (L + 1) / (T : ℝ) := by
  classical
  let S := supply i j
  let m := S.card
  change frac (linkBad S b eqIdx) ≤ _
  rcases ap.minSize i j with hempty | hTm
  · change S = ∅ at hempty
    rw [hempty]
    delta linkBad
    cases eqIdx <;> simp [frac, sameCount, diffCount] <;> positivity
  have hm : 0 < m := hT.trans_le hTm
  obtain ⟨p₀, hp₀⟩ : S.Nonempty := Finset.card_pos.mp hm
  have hij : i ≠ j := (ap.supplyValid i j p₀ hp₀).2.2.2
  have hcl (p : W × W) (hp : p ∈ S) : cl p.1 = i ∧ cl p.2 = j :=
    ⟨(ap.supplyValid i j p hp).1, (ap.supplyValid i j p hp).2.1⟩

  -- Forgetting order loses neither links (loops) nor multiplicity (reversed links).
  let e (p : W × W) := s(p.1, p.2)
  have hinj : Set.InjOn e (S : Set (W × W)) := by
    intro p hp q hq he
    rcases Sym2.mk_eq_mk_iff.mp he with heq | hswap
    · exact heq
    · have h : cl p.1 = cl q.2 := congrArg (fun z : W × W => cl z.1) hswap
      exact (hij ((hcl p hp).1.symm.trans (h.trans (hcl q hq).2))).elim
  let G := fromEdgeSet (S.image e : Set (Sym2 W))
  have hset : G.edgeSet = (S.image e : Set (Sym2 W)) := by
    refine (G.edgeSet_eq_iff _).2 ⟨rfl, Set.disjoint_left.2 ?_⟩
    intro q hq hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact (ap.supplyValid i j p hp).2.2.1.ne (Sym2.mk_isDiag_iff.mp hd)
  have hcard : G.edgeSet.ncard = m := by
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]

  -- The same injection is a bijection on the two finsets filtered by any edge predicate.
  have hfilter (P : Sym2 W → Prop) [DecidablePred P] [Fintype G.edgeSet] :
      (G.edgeFinset.filter P).card = (S.filter (fun p => P (e p))).card := by
    have hedges : G.edgeFinset = S.image e := Finset.coe_injective (G.coe_edgeFinset.trans hset)
    rw [hedges, Finset.filter_image]
    exact Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))
  have hpat (c : W → Palette) (t : Bool) :
      countPat G c b t = if t then sameCount S c b else diffCount S c b := by
    rw [countPat, hfilter]
    cases t <;> simp [e, pattern_link, sameCount, diffCount]
  have hdeg (v : W) : (G.neighborSet v).ncard ≤ L := by
    rw [Set.ncard_eq_toFinset_card', ← G.neighborFinset_def, ← degree,
      ← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter, hfilter,
      incident_link_count S cl hij hcl v]
    split_ifs
    · exact ap.supL i j v
    · exact ap.supR i j v

  have htail := countPat_tail G b eqIdx L (hcard ▸ hm) hdeg
  rw [hcard] at htail
  calc
    _ ≤ (10 ^ 5 : ℝ) * (L + 1) / (m : ℝ) := by
      delta linkBad
      cases eqIdx <;> simpa [hpat, m] using htail
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hT)
      (by exact_mod_cast hTm : (T : ℝ) ≤ m)

end Erdos184.Dense
