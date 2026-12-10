import Submission.ConnectorSchedule
import Submission.DenseIface

/-! # Scheduling `LocalSupply` paths in one or several clusters -/

namespace EG184
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {bad : Finset V} {k : ℕ}
  {cl : V → Fin k} {U : Fin k → Finset V} {wCap eCap lCap : Fin k → ℕ}

open scoped Classical in
theorem LocalSupply.schedule (S : LocalSupply G bad cl U wCap eCap lCap) (r : Fin k)
    (hbad : U r ⊆ bad) {I : Type*} [Fintype I] (a b : I → V)
    (ha : ∀ j, a j ∉ bad) (hb : ∀ j, b j ∉ bad) (hca : ∀ j, cl (a j) = r) (hcb : ∀ j, cl (b j) = r)
    (d : ℕ) (load : ∀ x, (Finset.univ.filter (fun j ↦ a j = x ∨ b j = x)).card ≤ d)
    (hw : 2*d ≤ wCap r) (he : Fintype.card I * lCap r ≤ eCap r) :
    ∃ q : (j : I) → G.Walk (a j) (b j), (∀ j, ConnectorOK (U r) (lCap r) (q j)) ∧
      Pairwise fun i j ↦ Disjoint (q i).edgeSet (q j).edgeSet := by
  classical
  apply route_connectors G (U r) (lCap r) d a b (fun j h ↦ ha j (hbad h)) (fun j h ↦ hb j (hbad h)) load
  intro j W F hW hWcard hF hFcard
  by_cases hab : a j = b j
  · rw [← hab]
    refine ⟨.nil, ⟨by simp, by simp, ?_, by simp⟩, ?_, by simp⟩
    · simp
    · intro z hz hzsup
      have := hbad (hW hz)
      have hza : z = a j := by simpa using hzsup
      exact ha _ (hza ▸ this)
  · obtain ⟨p, hp, hlen, hsup, hdis, ht⟩ :=
      S r (a j) (b j) hab (hca j) (hcb j) (ha j) (hb j) W F hW (hWcard.trans hw) hF (hFcard.trans he)
    refine ⟨p, ⟨hp, hlen, fun z hz ↦ (hsup z hz).imp_right (·.imp_right And.left), ht⟩, ?_, ?_⟩
    · intro z hz hzsup
      rcases hsup z hzsup with rfl | rfl | h
      · exact ha _ (hbad (hW hz))
      · exact hb _ (hbad (hW hz))
      · exact h.2 hz
    · exact fun e hef hep ↦ Set.disjoint_left.mp hdis hep hef

open scoped Classical in
/-- Schedule all requests simultaneously, assuming a single-cluster load bound and the routing
capacity inequalities. Different clusters have disjoint local edges automatically. -/
theorem LocalSupply.scheduleAll (S : LocalSupply G bad cl U wCap eCap lCap)
    (hbad : ∀ r, U r ⊆ bad) (hcl : ∀ r v, v ∈ U r → cl v = r)
    {I : Type*} [Fintype I] (c : I → Fin k) (a b : I → V)
    (ha : ∀ j, a j ∉ bad) (hb : ∀ j, b j ∉ bad) (hca : ∀ j, cl (a j) = c j) (hcb : ∀ j, cl (b j) = c j)
    (d : ℕ) (load : ∀ x, (Finset.univ.filter (fun j ↦ a j = x ∨ b j = x)).card ≤ d)
    (hw : ∀ r, 2*d ≤ wCap r)
    (he : ∀ r, (Finset.univ.filter (fun j ↦ c j = r)).card * lCap r ≤ eCap r) :
    ∃ q : (j : I) → G.Walk (a j) (b j), (∀ j, ConnectorOK (U (c j)) (lCap (c j)) (q j)) ∧
      Pairwise fun i j ↦ Disjoint (q i).edgeSet (q j).edgeSet := by
  classical
  let J (r : Fin k) := {j : I // c j = r}
  have hsched (r : Fin k) : ∃ q : (i : J r) → G.Walk (a i.val) (b i.val),
      (∀ j, ConnectorOK (U r) (lCap r) (q j)) ∧ Pairwise fun i j ↦ Disjoint (q i).edgeSet (q j).edgeSet := by
    refine S.schedule (I := J r) r (hbad r) (fun j ↦ a j.val) (fun j ↦ b j.val) (fun j ↦ ha _) (fun j ↦ hb _)
      (fun j ↦ (hca _).trans j.property) (fun j ↦ (hcb _).trans j.property) d ?_ (hw r) ?_
    · intro x
      refine (Finset.card_le_card_of_injOn (Subtype.val (p := fun j ↦ c j = r)) ?_ Subtype.val_injective.injOn).trans (load x)
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · change Fintype.card {j : I // c j = r} * _ ≤ _
      simpa only [Fintype.card_subtype] using he r
  choose q hq hdis using hsched
  let Q (i : I) := q (c i) ⟨i,rfl⟩
  have hgood (i : I) : ConnectorOK (U (c i)) (lCap (c i)) (Q i) := hq _ _
  refine ⟨Q, hgood, ?_⟩
  intro i j hij
  by_cases h : c i = c j
  · have hrep {z : I} {r : Fin k} (hz : c z = r) : Q z = q r ⟨z,hz⟩ := by cases hz; rfl
    rw [hrep h, hrep (rfl : c j = c j)]
    exact hdis _ (fun e ↦ hij (congrArg Subtype.val e))
  · refine Set.disjoint_left.mpr (fun e hi hj ↦ ?_)
    obtain ⟨z, hzU, hze⟩ := (hgood i).2.2.2 _ hi
    have hzi := hcl (c i) z hzU
    have hzs := (hgood j).2.2.1 z (Walk.mem_support_of_mem_edges hj hze)
    rcases hzs with hza | hzb | hzj
    · exact h (hzi.symm.trans ((congrArg cl hza).trans (hca _)))
    · exact h (hzi.symm.trans ((congrArg cl hzb).trans (hcb _)))
    · exact h (hzi.symm.trans (hcl _ _ hzj))

end EG184
