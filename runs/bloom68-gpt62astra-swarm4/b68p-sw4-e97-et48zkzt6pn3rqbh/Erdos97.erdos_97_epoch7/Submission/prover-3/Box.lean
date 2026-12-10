import FormalConjecturesUtil

/-! # Finite dense cores and Boolean box lifts of bipartite graphs -/

namespace Box97

open scoped BigOperators

variable {V : Type*}

open Classical in
/-- The neighbors of `u` that lie in a prescribed finite set. -/
noncomputable def neighbors (r : V → V → Prop) (s : Finset V) (u : V) : Finset V :=
  s.filter (r u)

@[simp] theorem mem_neighbors {r : V → V → Prop} {s : Finset V} {u v : V} :
    v ∈ neighbors r s u ↔ v ∈ s ∧ r u v := by
  classical exact Finset.mem_filter

open Classical in
/-- In a symmetric relation, removing a vertex destroys at most twice its degree
in the sum of the degrees. This also works if loops are allowed. -/
private theorem sum_insert_le (r : V → V → Prop) (hr : ∀ ⦃u v⦄, r u v → r v u)
    (s : Finset V) (a : V) (ha : a ∉ s) :
    (∑ u ∈ insert a s, (neighbors r (insert a s) u).card) ≤
      (∑ u ∈ s, (neighbors r s u).card) + 2 * (neighbors r (insert a s) a).card := by
  have hc (u : V) : (neighbors r (insert a s) u).card =
      (neighbors r s u).card + (if r a u then 1 else 0) := by
    simp only [neighbors, Finset.card_filter, Finset.sum_insert ha]
    rw [show r u a ↔ r a u from ⟨fun h => hr h, fun h => hr h⟩, Nat.add_comm]
  have hs : (∑ u ∈ s, (neighbors r (insert a s) u).card) =
      (∑ u ∈ s, (neighbors r s u).card) + (neighbors r s a).card := by
    simp_rw [hc]
    rw [Finset.sum_add_distrib, Finset.sum_boole]
    rfl
  rw [Finset.sum_insert ha, hs]
  have hle : (neighbors r s a).card ≤ (neighbors r (insert a s) a).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert a s))
  omega

/-- A finite symmetric relation whose average degree exceeds `2*k` has a
nonempty induced subrelation with all degrees at least `k+1`. -/
theorem dense_core (r : V → V → Prop) (hr : ∀ ⦃u v⦄, r u v → r v u) (k : ℕ) (S : Finset V)
    (h : 2 * k * S.card < ∑ u ∈ S, (neighbors r S u).card) :
    ∃ C ⊆ S, C.Nonempty ∧ ∀ u ∈ C, k + 1 ≤ (neighbors r C u).card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hall : ∀ u ∈ S, k + 1 ≤ (neighbors r S u).card
    · refine ⟨S, Finset.Subset.rfl, Finset.nonempty_iff_ne_empty.mpr ?_, hall⟩
      rintro rfl
      simp at h
    push Not at hall
    obtain ⟨a, ha, hd⟩ := hall
    have hsum := sum_insert_le r hr (S.erase a) a (Finset.notMem_erase _ _)
    rw [Finset.insert_erase ha] at hsum
    rw [← Finset.card_erase_add_one ha, Nat.mul_add, Nat.mul_one] at h
    obtain ⟨C, hC, hne, hdeg⟩ := ih (S.erase a) (Finset.erase_ssubset ha) (by omega)
    exact ⟨C, hC.trans (Finset.erase_subset a S), hne, hdeg⟩

open Classical in
/-- Sum of the restricted degrees is the number of ordered adjacent pairs. -/
theorem sum_card_neighbors (r : V → V → Prop) (S : Finset V) :
    (∑ u ∈ S, (neighbors r S u).card) =
      ((S ×ˢ S).filter (fun p => r p.1 p.2)).card := by
  simp only [neighbors, Finset.card_filter, Finset.sum_product]

variable {A : Type*} {B : Type*} {E : Type*}

/-- A base site, on either side, together with its box coordinates. -/
abbrev Label (A : Type*) (B : Type*) (E : Type*) := (A ⊕ B) × (E → Bool)

open Classical in
/-- Toggle precisely coordinate `e`. -/
noncomputable def flip (x : E → Bool) (e : E) : E → Bool :=
  fun f => if f = e then !(x e) else x f

@[simp] theorem flip_self (x : E → Bool) (e : E) : flip x e e = !(x e) := by simp [flip]

@[simp] theorem flip_of_ne (x : E → Bool) {e f : E} (h : f ≠ e) : flip x e f = x f := by
  simp [flip, h]

@[simp] theorem flip_flip (x : E → Bool) (e : E) : flip (flip x e) e = x := by
  funext f
  by_cases h : f = e <;> simp [h]

theorem flip_coord_injective (x : E → Bool) : Function.Injective (flip x) := by
  intro e f he
  by_contra hn
  have := congrFun he e
  simp [hn] at this

/-- A positive box step goes from a source to the corresponding target,
changing the edge bit from `false` to `true`. -/
def Arc (src : E → A) (dst : E → B) (u v : Label A B E) : Prop :=
  ∃ e, u.1 = Sum.inl (src e) ∧ v.1 = Sum.inr (dst e) ∧ u.2 e = false ∧ v.2 = flip u.2 e

/-- Undirected adjacency in the box. -/
def Adj (src : E → A) (dst : E → B) (u v : Label A B E) : Prop :=
  Arc src dst u v ∨ Arc src dst v u

theorem adj_symm (src : E → A) (dst : E → B) :
    ∀ ⦃u v⦄, Adj src dst u v → Adj src dst v u :=
  fun _ _ h => h.symm

/-- Forgetting the direction, the neighbors differ at just the incident edge's bit. -/
theorem adj_endpoints {src : E → A} {dst : E → B} {u v : Label A B E} (h : Adj src dst u v) :
    ∃ e, v.2 = flip u.2 e ∧
      ((u.1 = Sum.inl (src e) ∧ v.1 = Sum.inr (dst e)) ∨
       (u.1 = Sum.inr (dst e) ∧ v.1 = Sum.inl (src e))) := by
  rcases h with ⟨e, hu, hv, _, hx⟩ | ⟨e, hv, hu, _, hx⟩
  · exact ⟨e, hx, Or.inl ⟨hu, hv⟩⟩
  · exact ⟨e, by simp [hx], Or.inr ⟨hu, hv⟩⟩

/-- For a simple base graph, different neighbors of any fixed label belong to
different opposite base sites. -/
theorem site_injOn (src : E → A) (dst : E → B)
    (hs : Function.Injective (fun e => (src e, dst e))) (u : Label A B E) :
    Set.InjOn Prod.fst {v | Adj src dst u v} := by
  intro v hv w hw hvw
  obtain ⟨e, hx, he⟩ := adj_endpoints hv
  obtain ⟨f, hy, hf⟩ := adj_endpoints hw
  have hef : e = f := hs (by rcases he with h | h <;> rcases hf with h' | h' <;> grind)
  exact Prod.ext hvw (by rw [hx, hy, hef])

/-- Every edge and every box prescribe one *ordered* incidence. Start in the
specified box, on the source or target side according to that edge bit. -/
private noncomputable def dart (src : E → A) (dst : E → B) (p : E × (E → Bool)) :
    Label A B E × Label A B E :=
  ⟨(if p.2 p.1 then Sum.inr (dst p.1) else Sum.inl (src p.1), p.2),
   (if p.2 p.1 then Sum.inl (src p.1) else Sum.inr (dst p.1), flip p.2 p.1)⟩

private theorem dart_injective (src : E → A) (dst : E → B) :
    Function.Injective (dart src dst) := by
  rintro ⟨e, x⟩ ⟨f, y⟩ h
  have hxy : x = y := congrArg (fun d : Label A B E × Label A B E => d.1.2) h
  subst y
  have hf : flip x e = flip x f := congrArg (fun d : Label A B E × Label A B E => d.2.2) h
  rw [flip_coord_injective x hf]

private theorem dart_adj (src : E → A) (dst : E → B) (p : E × (E → Bool)) :
    Adj src dst (dart src dst p).1 (dart src dst p).2 := by
  obtain ⟨e, x⟩ := p
  cases hb : x e with
  | false => exact Or.inl ⟨e, by simp [dart, hb], by simp [dart, hb], hb, rfl⟩
  | true => exact Or.inr ⟨e, by simp [dart, hb], by simp [dart, hb], by simp [dart, hb],
      by simp [dart]⟩

private theorem adj_is_dart {src : E → A} {dst : E → B} {u v : Label A B E} (h : Adj src dst u v) :
    ∃ p, dart src dst p = (u, v) := by
  rcases h with ⟨e, hu, hv, hb, hx⟩ | ⟨e, hv, hu, hb, hx⟩
  · exact ⟨(e, u.2), by simp [dart, Prod.ext_iff, hu, hv, hb, hx]⟩
  · exact ⟨(e, u.2), by simp [dart, Prod.ext_iff, hu, hv, hx, hb]⟩

open Classical in
/-- Exact count of oriented incidences in the Boolean box: one for each
pair consisting of a base edge and a bit vector. -/
theorem box_degree_sum [Fintype A] [Fintype B] [Fintype E] (src : E → A) (dst : E → B) :
    (∑ u : Label A B E, (neighbors (Adj src dst) Finset.univ u).card) =
      Fintype.card E * Fintype.card (E → Bool) := by
  rw [sum_card_neighbors]
  have hp : (((Finset.univ : Finset (Label A B E)) ×ˢ Finset.univ).filter
      (fun p => Adj src dst p.1 p.2)) = Finset.univ.image (dart src dst) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
      true_and, Finset.mem_image]
    exact ⟨adj_is_dart, fun ⟨p, hp⟩ => by simpa only [hp] using dart_adj src dst p⟩
  rw [hp, Finset.card_image_of_injective _ (dart_injective src dst),
    Finset.card_univ, Fintype.card_prod]

/-- More than six base edges per base vertex (base average degree > 12)
suffice for four distinct neighbors at every retained label in the bit-box. -/
theorem box_core [Fintype A] [Fintype B] [Fintype E] (src : E → A) (dst : E → B)
    (hd : 6 * (Fintype.card A + Fintype.card B) < Fintype.card E) :
    ∃ S : Finset (Label A B E), S.Nonempty ∧
      ∀ u ∈ S, 4 ≤ (neighbors (Adj src dst) S u).card := by
  classical
  obtain ⟨S, _, hne, hdeg⟩ := dense_core (Adj src dst) (adj_symm src dst) 3 Finset.univ (by
    rw [box_degree_sum]
    have hpos : 0 < Fintype.card (E → Bool) := Fintype.card_pos
    simpa only [Finset.card_univ, Label, Fintype.card_prod, Fintype.card_sum, ← Nat.mul_assoc]
      using Nat.mul_lt_mul_of_pos_right hd hpos)
  exact ⟨S, hne, hdeg⟩

/-- Integration form: four neighbors at explicitly indexed, distinct base sites. -/
theorem box_core_four [Fintype A] [Fintype B] [Fintype E] (src : E → A) (dst : E → B)
    (hs : Function.Injective (fun e => (src e, dst e)))
    (hd : 6 * (Fintype.card A + Fintype.card B) < Fintype.card E) :
    ∃ S : Finset (Label A B E), S.Nonempty ∧ ∀ u ∈ S, ∃ f : Fin 4 → Label A B E,
      (∀ i, f i ∈ S ∧ Adj src dst u (f i)) ∧ Function.Injective (fun i => (f i).1) := by
  classical
  obtain ⟨S, hne, hdeg⟩ := box_core src dst hd
  refine ⟨S, hne, fun u hu => ?_⟩
  obtain ⟨f⟩ : Nonempty (Fin 4 ↪ ↥(neighbors (Adj src dst) S u)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, Fintype.card_coe] using hdeg u hu)
  have hf (i : Fin 4) := mem_neighbors.mp (f i).property
  exact ⟨fun i => (f i).1, hf, fun i j h => f.injective <|
    Subtype.ext <| site_injOn src dst hs u (hf i).2 (hf j).2 h⟩

end Box97
