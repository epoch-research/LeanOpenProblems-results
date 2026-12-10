import Submission.EG.ProxyWords
import Submission.EG.ProxyPartition

/-! One request per cycle cut at the aggregate, even if the two port labels
are equal. A load is charged to an actual exterior incidence of its own atom. -/
namespace EG.Proxy
open Route

variable {p : ℕ} {A : Edges}

def Visit.req (c : Visit p A) (Z : VSet) (port : ℕ → ℕ) (k : ℕ) : Request where
  x := port c.y
  y := port c.x
  packet := k
  extra := Z

@[simp] theorem Visit.req_ends (c : Visit p A) (Z : VSet) (port : ℕ → ℕ) (k v : ℕ) :
    v ∈ (c.req Z port k).ends ↔ v = port c.y ∨ v = port c.x := by simp [req, Request.ends]

variable {ι : Type*} {K : Finset ι} {a : ι → Edges}

noncomputable def key (K : Finset ι) : K ↪ ℕ := (Fintype.equivFin K).toEmbedding.trans Fin.valEmbedding

noncomputable def ask (c : ∀ i : K, Visit p (a i.val)) (Z : VSet) (port : ℕ → ℕ) (i : K) : Request :=
  (c i).req Z port (key K i)

variable [Fintype ι] {Q F : Edges} {B L Z : VSet} {port : ℕ → ℕ}

/-- Count and load need no bound on private degrees. An incidence in two
different request occurrences would belong to two disjoint quotient pieces. -/
theorem demand {m D : ℕ} (d : Parts Q a) (g : Geometry B L Z F Q p port)
    (c : ∀ i : K, Visit p (a i.val)) (hm : F.card ≤ m)
    (deg : ∀ v ∈ B \ Z, (nbr F v L).card ≤ D) : Demand (ask c Z port) B m D 1 Z.card := by
  classical
  have hx (i : K) := g.contact (d.sub _ (c i).x_edge)
  have hy (i : K) := g.contact (d.sub _ (c i).y_edge)
  have same {i j : K} {x : ℕ} (hi : s(x,p) ∈ a i.val) (hj : s(x,p) ∈ a j.val) : i = j :=
    Subtype.ext (d.same hi hj)
  let charge (v : ℕ) (i : K) := if v = port (c i).y then (c i).y else (c i).x
  have charged {v : ℕ} {i : K} (hv : v ∈ (ask c Z port i).ends) :
      s(charge v i,p) ∈ a i.val ∧ v = port (charge v i) := by
    have hor := ((c i).req_ends Z port (key K i) v).mp hv
    by_cases he : v = port (c i).y
    · simpa only [charge, if_pos he] using And.intro (c i).y_edge he
    · simpa only [charge, if_neg he] using And.intro (c i).x_edge (hor.resolve_left he)
  constructor
  · apply le_trans ?_ hm
    rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun i : K => s((c i).x,port (c i).x)) (fun i _ => (hx i).2.2)
    intro i _ j _ h
    rcases Sym2.eq_iff.mp h with ⟨he, _⟩ | ⟨he, _⟩
    · exact same (c i).x_edge (by rw [he]; exact (c j).x_edge)
    · exact (Finset.disjoint_left.mp g.disj (hx i).1 (he ▸ Finset.sdiff_subset (hx j).2.1)).elim
  · intro i v hv
    rcases ((c i).req_ends Z port (key K i) v).mp hv with rfl | rfl
    · exact Finset.sdiff_subset (hy i).2.1
    · exact Finset.sdiff_subset (hx i).2.1
  · intro v _
    by_cases hreg : v ∈ B \ Z
    · apply le_trans ?_ (deg v hreg)
      apply Finset.card_le_card_of_injOn (charge v)
      · intro i hi
        obtain ⟨hedge, he⟩ := charged (Finset.mem_filter.mp hi).2
        obtain ⟨hl, _, hf⟩ := g.contact (d.sub _ hedge)
        exact Finset.mem_filter.mpr ⟨hl, by rw [Sym2.eq_swap]; rwa [← he] at hf⟩
      · intro i hi j hj he
        exact same (charged (Finset.mem_filter.mp hi).2).1
          (by rw [he]; exact (charged (Finset.mem_filter.mp hj).2).1)
    · have hz : (Finset.univ.filter fun i : K => v ∈ (ask c Z port i).ends) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro i _ hv
        obtain ⟨hedge, he⟩ := charged hv
        exact hreg (he ▸ (g.contact (d.sub _ hedge)).2.1)
      simp only [load, hz, Finset.card_empty, Nat.zero_le]
  · intro k
    apply Finset.card_le_one_iff.mpr
    intro i j hi hj
    exact (key K).injective ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  · intro i j hn hk; exact (hn ((key K).injective hk)).elim
  · exact fun _ => le_rfl

end EG.Proxy
