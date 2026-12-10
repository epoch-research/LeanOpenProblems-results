import Submission.BackboneRoutes
import Submission.LinkData

/-! # One link selection for every folded-path label at once

Occurrences are dependent pairs (path label, position in its return route).
An equivalence with a finite interval calls `HasLinks` without conflating
repeated class pairs. The edge embedding supplied by injectivity gives both
the exact multiset of reserved links and a bound on its occupied degree.
-/

namespace EG184.Backbone
noncomputable section

variable {g : Region} {m : ℕ} {p : Fin m → List ℕ}

abbrev Occ (r : (i : Fin m) → Route g (p i)) := Σ i, Fin (r i).len

/-- Oriented actual endpoints, indexed by the same label and position as the routes. -/
structure Selection (r : (i : Fin m) → Route g (p i)) where
  a : Occ r → ℕ
  b : Occ r → ℕ
  good : ∀ t, a t ∈ g.R ∩ ((r t.1).cls t.2.val).val ∧
    b t ∈ g.R ∩ ((r t.1).cls (t.2.val+1)).val ∧ ed (a t) (b t) ∈ g.F
  inj : Function.Injective (fun t => ed (a t) (b t))
  disj : ∀ i (j k : Fin (r i).len), j ≠ k →
    Disjoint ({a ⟨i,j⟩, b ⟨i,j⟩} : Finset ℕ) {a ⟨i,k⟩, b ⟨i,k⟩}
  cap : ∀ v, (Finset.univ.filter fun t => a t = v ∨ b t = v).card ≤ g.D

private theorem filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (P : β → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i => P (e i)).card = (Finset.univ.filter P).card := by
  simp only [Finset.card_filter]
  exact e.sum_comp fun j => if P j then 1 else 0

private theorem label_bound (r : (i : Fin m) → Route g (p i)) (l : ℕ) :
    (Finset.univ.filter fun t : Occ r => t.1.val = l).card ≤ g.us.card := by
  calc
    _ ≤ (Finset.range g.us.card).card := Finset.card_le_card_of_injOn (fun t => t.2.val) (by
      intro t _; exact Finset.mem_range.mpr (t.2.isLt.trans_le (r t.1).len_le)) (by
      intro ⟨i,j⟩ ht ⟨u,v⟩ hs h
      obtain rfl : i = u := Fin.ext ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hs).2.symm)
      exact congrArg (Sigma.mk i) (Fin.ext h))
    _ = _ := Finset.card_range _

theorem select (hl : HasLinks g) (hm : m ≤ 3*g.s) (r : (i : Fin m) → Route g (p i)) :
    Nonempty (Selection r) := by
  let e := (Fintype.equivFin (Occ r)).symm
  let label (t : Occ r) := t.1.val
  let U (t : Occ r) := ((r t.1).cls t.2.val).val
  let V (t : Occ r) := ((r t.1).cls (t.2.val+1)).val
  have hn : Fintype.card (Occ r) ≤ 3*g.s*g.us.card := calc
    _ = ∑ i, (r i).len := by simp [Occ, Fintype.card_sigma]
    _ ≤ ∑ _i : Fin m, g.us.card := Finset.sum_le_sum fun i _ => (r i).len_le
    _ = m * g.us.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hm
  obtain ⟨a,b,hab,hi,hd,hc⟩ := hl _ (label ∘ e) (U ∘ e) (V ∘ e) hn (fun l =>
    (filter_equiv e (label · = l)).le.trans (label_bound r l)) (fun i =>
    ⟨((r (e i).1).cls _).prop, ((r (e i).1).cls _).prop, (r (e i).1).adj (e i).2⟩)
  refine ⟨⟨a ∘ e.symm, b ∘ e.symm, ?_, hi.comp e.symm.injective, ?_, ?_⟩⟩
  · intro t; simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hab (e.symm t)
  · intro i j k hjk
    apply hd (e.symm ⟨i,j⟩) (e.symm ⟨i,k⟩)
    · exact fun h => hjk (by simpa using e.symm.injective h)
    · simp [label]
  · intro v; exact (filter_equiv e.symm (fun i => a i = v ∨ b i = v)).le.trans (hc v)

namespace Selection

variable {r : (i : Fin m) → Route g (p i)} (s : Selection r)

def emb : Occ r ↪ Edge := ⟨fun t => ed (s.a t) (s.b t), s.inj⟩

def links : Finset Edge := Finset.univ.map s.emb

theorem links_sub : s.links ⊆ inside g.F g.R := by
  classical
  intro e he
  obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp he
  obtain ⟨ha,hb,he⟩ := s.good t
  refine Finset.mem_filter.mpr ⟨he, ?_⟩
  intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact (Finset.mem_inter.mp ha).1
  · exact (Finset.mem_inter.mp hb).1

theorem sum_edges : (∑ t, ({ed (s.a t) (s.b t)} : Multiset Edge)) = s.links.val := by
  rw [← Finset.sum_multiset_singleton, links, Finset.sum_map]; rfl

theorem degree_le (v : ℕ) : (N s.links g.W v).card ≤ g.D := by
  let I := Finset.univ.filter fun t => s.a t = v ∨ s.b t = v
  calc
    _ ≤ (I.map s.emb).card := Finset.card_le_card_of_injOn (ed v) (by
      intro x hx
      obtain ⟨t, ht, eq⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hx).2
      have hm : v ∈ s.emb t := eq.symm ▸ Sym2.mem_mk_left ..
      exact Finset.mem_map.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, (Sym2.mem_iff.mp hm).imp Eq.symm Eq.symm⟩, eq⟩)
      (fun _ _ _ _ h => Sym2.congr_right.mp h)
    _ = I.card := Finset.card_map _
    _ ≤ _ := s.cap v

end Selection
end
end EG184.Backbone
