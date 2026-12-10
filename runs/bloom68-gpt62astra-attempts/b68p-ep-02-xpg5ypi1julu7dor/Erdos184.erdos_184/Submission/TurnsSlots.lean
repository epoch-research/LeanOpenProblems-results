import Submission.TurnsParity

/-! Consecutive pairs in each sorted neighbor list, viewed as two-incidence slots. -/
namespace EG.Turns
open Finset
open scoped Classical

/-- A row contains `k v` consecutive pairs of neighbors, indexed in increasing order. -/
structure Rows (V : Finset ℕ) (A : Edges) where
  k : V → ℕ
  rank : ∀ v : V, Fin (2 * k v) ≃o neighbors V A v

noncomputable def evenRows {V : Finset ℕ} {A : Edges} (h : EvenRows V A) : Rows V A where
  k v := ((h v v.property).choose)
  rank v := (neighbors V A v).orderIsoOfFin (by rw [two_mul]; exact (h v v.property).choose_spec)

namespace Rows
variable {V : Finset ℕ} {A : Edges} (r : Rows V A)
abbrev Slot := (v : V) × Fin (r.k v)

private def pos {k : ℕ} (i : Fin k) (b : Fin 2) : Fin (2*k) := ⟨2*i.val + b.val, by omega⟩

/-- One of the two neighbors at a slot. -/
def value (s : r.Slot) (b : Fin 2) : ℕ := r.rank s.1 (pos s.2 b)

theorem value_mem (s : r.Slot) (b : Fin 2) :
    s(s.1.val, r.value s b) ∈ A := (mem_neighbors.mp (r.rank s.1 (pos s.2 b)).property).2

def edge (s : r.Slot) (b : Fin 2) : A := ⟨_, r.value_mem s b⟩

def Occurs (s : r.Slot) (e : A) := ∃ b, r.edge s b = e

private theorem pos_inj {k : ℕ} {i j : Fin k} {b c : Fin 2} (h : pos i b = pos j c) :
    i = j ∧ b = c := by
  have eq : 2*i.val + b.val = 2*j.val + c.val := congrArg Fin.val h
  constructor <;> apply Fin.ext <;> omega

private theorem value_inj {v : V} {i j : Fin (r.k v)} {b c : Fin 2}
    (h : r.value ⟨v,i⟩ b = r.value ⟨v,j⟩ c) : i = j ∧ b = c :=
  pos_inj <| (r.rank v).injective <| Subtype.ext h

private theorem edge_inj (s : r.Slot) : Function.Injective (r.edge s) := by
  rcases s with ⟨v,i⟩
  intro b c h
  have eq : s(v.val, r.value ⟨v,i⟩ b) = s(v.val, r.value ⟨v,i⟩ c) := congrArg Subtype.val h
  exact (r.value_inj (Sym2.congr_right.mp eq)).2

/-- An edge occurs in only one slot at any given vertex. -/
theorem same_slot {s t : r.Slot} {e : A} (hv : s.1 = t.1) (hs : r.Occurs s e)
    (ht : r.Occurs t e) : s = t := by
  obtain ⟨v,i⟩ := s
  obtain ⟨w,j⟩ := t
  dsimp only at hv
  subst w
  obtain ⟨b, hb⟩ := hs
  obtain ⟨c, hc⟩ := ht
  have eq : s(v.val, r.value ⟨v,i⟩ b) = s(v.val, r.value ⟨v,j⟩ c) :=
    congrArg Subtype.val (hb.trans hc.symm)
  rw [(r.value_inj (Sym2.congr_right.mp eq)).1]

/-- Every neighbor occurs in a slot, at the quotient and remainder of its rank by two. -/
private theorem exists_value (v : V) {y : ℕ} (hy : y ∈ neighbors V A v) :
    ∃ (i : Fin (r.k v)) (b : Fin 2), r.value ⟨v,i⟩ b = y := by
  let p := (r.rank v).symm ⟨y,hy⟩
  refine ⟨⟨p.val / 2, by have := p.isLt; omega⟩, ⟨p.val % 2, by omega⟩, ?_⟩
  unfold value
  have eq : pos (⟨p.val / 2, by have := p.isLt; omega⟩ : Fin (r.k v)) ⟨p.val % 2, by omega⟩ = p := by
    apply Fin.ext; dsimp [pos]; omega
  simp only [eq, p, OrderIso.apply_symm_apply]

/-- The two end incidences of an edge lie in two distinct slots. -/
theorem slots_of_edge (ho : On A V) (e : A) :
    ∃ s t : r.Slot, s.1 ≠ t.1 ∧ r.Occurs s e ∧ r.Occurs t e ∧
      ∀ u, r.Occurs u e → u = s ∨ u = t := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with | _ x y =>
    obtain ⟨hx, hy, hxy⟩ := ho x y he
    have he' : s(y,x) ∈ A := Sym2.eq_swap ▸ he
    obtain ⟨i, b, hi⟩ := r.exists_value ⟨x,hx⟩ (mem_neighbors.mpr ⟨hy,he⟩)
    obtain ⟨j, c, hj⟩ := r.exists_value ⟨y,hy⟩ (mem_neighbors.mpr ⟨hx,he'⟩)
    let s : r.Slot := ⟨⟨x,hx⟩,i⟩
    let t : r.Slot := ⟨⟨y,hy⟩,j⟩
    have hs : r.Occurs s ⟨_,he⟩ := ⟨b, Subtype.ext (by change s(x,r.value s b) = s(x,y); rw [hi])⟩
    have ht : r.Occurs t ⟨_,he⟩ := ⟨c, Subtype.ext (by change s(y,r.value t c) = s(x,y); rw [hj, Sym2.eq_swap])⟩
    refine ⟨s, t, fun h => hxy (congrArg Subtype.val h), hs, ht, ?_⟩
    intro u hu
    obtain ⟨d, hd⟩ := hu
    have eq : s(u.1.val, r.value u d) = s(x,y) := congrArg Subtype.val hd
    rcases Sym2.eq_iff.mp eq with h | h
    · exact Or.inl (r.same_slot (Subtype.ext h.1) ⟨_,hd⟩ hs)
    · exact Or.inr (r.same_slot (Subtype.ext h.1) ⟨_,hd⟩ ht)

/-- The incidence relation is 2-regular on both parts. -/
theorem two_above (s : r.Slot) : (univ.filter (r.Occurs s)).card = 2 := by
  classical
  have eq : univ.filter (r.Occurs s) = univ.image (r.edge s) := by ext e; simp [Occurs]
  rw [eq, card_image_of_injective _ (r.edge_inj s)]; simp

theorem two_below (ho : On A V) (e : A) : (univ.filter (r.Occurs · e)).card = 2 := by
  obtain ⟨s,t,hn,hs,ht,hc⟩ := r.slots_of_edge ho e
  refine card_eq_two.mpr ⟨s,t, fun h => hn (congrArg Sigma.fst h), ?_⟩
  ext u; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  exact ⟨hc u, by rintro (rfl | rfl) <;> assumption⟩

/-- Moving to any later slot increases the neighbor label, regardless of side. -/
theorem lt_value {v : V} {i j : Fin (r.k v)} (h : i < j) (b c : Fin 2) :
    r.value ⟨v,i⟩ b < r.value ⟨v,j⟩ c := by
  apply (r.rank v).strictMono
  change 2*i.val + b.val < 2*j.val + c.val
  change i.val < j.val at h
  omega

/-- Slot indices of the turns directed from their higher to their lower neighbor. -/
def backwards (a b : r.Slot → Fin 2) (v : V) : Finset (Fin (r.k v)) :=
  univ.filter fun i => r.value ⟨v,i⟩ (b ⟨v,i⟩) < r.value ⟨v,i⟩ (a ⟨v,i⟩)

/-- Fix all forward slots; rotate the backward ones in increasing order. -/
def repair (a b : r.Slot → Fin 2) : Equiv.Perm r.Slot :=
  Equiv.sigmaCongrRight fun v => (r.backwards a b v).sort.formPerm

/-- The only non-increase in a sorted cycle is its last-to-first step. -/
private theorem greatest_of_wrap {α : Type*} [LinearOrder α] (S : Finset α)
    {i : α} (hi : i ∈ S) (wrap : ¬ i < S.sort.formPerm i) : ∀ j ∈ S, j ≤ i := by
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem ((mem_sort (· ≤ ·)).mpr hi)
  by_cases hn : k + 1 < S.sort.length
  · exfalso; apply wrap
    simp only [List.formPerm_apply_getElem _ (S.sort_nodup _) k hk, Nat.mod_eq_of_lt hn]
    exact S.sortedLT_sort.strictMono_get (show (⟨k,hk⟩ : Fin _) < ⟨k+1,hn⟩ from k.lt_succ_self)
  · intro j hj
    obtain ⟨t,ht,rfl⟩ := List.getElem_of_mem ((mem_sort (· ≤ ·)).mpr hj)
    exact S.sortedLT_sort.strictMono_get.monotone (show (⟨t,ht⟩ : Fin _) ≤ ⟨k,hk⟩ from
      show t ≤ k by omega)

/-- After repair, only the greatest backward slot at `v` can still descend. -/
theorem local_bound (a b : r.Slot → Fin 2) (v : V) :
    ∑ i : Fin (r.k v), (if r.value (r.repair a b ⟨v,i⟩) (b (r.repair a b ⟨v,i⟩)) <
      r.value ⟨v,i⟩ (a ⟨v,i⟩) then 1 else 0 : ℕ) ≤ 1 := by
  let S := r.backwards a b v
  let p := S.sort.formPerm
  have greatest (i : Fin (r.k v)) (h : r.value ⟨v,p i⟩ (b ⟨v,p i⟩) < r.value ⟨v,i⟩ (a ⟨v,i⟩)) :
      i ∈ S ∧ ∀ j ∈ S, j ≤ i := by
    by_cases hi : i ∈ S
    · exact ⟨hi, greatest_of_wrap S hi fun hlt => (r.lt_value hlt _ _).not_gt h⟩
    · have hfix : p i = i := List.formPerm_apply_of_notMem (by simpa using hi)
      rw [hfix] at h
      exact (hi (mem_filter.mpr ⟨mem_univ _,h⟩)).elim
  rw [← card_filter]
  apply card_le_one.mpr
  intro i hi j hj
  have h₁ := greatest i (mem_filter.mp hi).2
  have h₂ := greatest j (mem_filter.mp hj).2
  exact le_antisymm (h₂.2 i h₁.1) (h₁.2 j h₂.1)

end Rows
end EG.Turns
