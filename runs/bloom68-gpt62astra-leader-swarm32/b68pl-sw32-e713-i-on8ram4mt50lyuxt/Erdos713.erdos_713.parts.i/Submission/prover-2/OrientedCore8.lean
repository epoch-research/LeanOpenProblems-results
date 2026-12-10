import FormalConjecturesUtil

/-! # Extracting a directed minimum-degree bipartite core

A loopless set of oriented arcs admits a disjoint cut retaining at least a
quarter of the arcs in the prescribed direction. One can then impose lower
bounds on both degrees at linear cost in the ambient vertex count.
-/

namespace Erdos713.OrientedCore

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The prescribed arcs from `X` to `Y`. -/
def arcs (E : Finset (V × V)) (X Y : Finset V) : Finset (V × V) :=
  E.filter fun e ↦ e.1 ∈ X ∧ e.2 ∈ Y

omit [Fintype V] in
@[simp] theorem mem_arcs {E : Finset (V × V)} {X Y : Finset V} {p : V × V} :
    p ∈ arcs E X Y ↔ p ∈ E ∧ p.1 ∈ X ∧ p.2 ∈ Y := by simp [arcs]

private theorem cut_occurrences {u v : V} (huv : u ≠ v) :
    4 * ((univ : Finset (Finset V)).filter fun X ↦ u ∈ X ∧ v ∉ X).card
      = (univ : Finset (Finset V)).card := by
  let S := ((univ : Finset V).erase u).erase v
  have heq : (univ.filter fun X : Finset V ↦ u ∈ X ∧ v ∉ X) =
      S.powerset.image (insert u) := by
    ext X
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · rintro ⟨hu, hv⟩
      refine ⟨X.erase u, ?_, insert_erase hu⟩
      intro z hz
      rcases mem_erase.mp hz with ⟨hzu,hzX⟩
      have hzv : z ≠ v := fun h ↦ hv (h ▸ hzX)
      simp [S, hzu, hzv]
    · rintro ⟨Y, hYS, rfl⟩
      refine ⟨mem_insert_self _ _, ?_⟩
      simpa [huv.symm] using (show v ∉ Y from fun hv ↦ (notMem_erase _ _) (hYS hv))
  have hinj : Set.InjOn (insert u) (S.powerset : Set (Finset V)) := by
    intro Y hY Z hZ h
    have huY : u ∉ Y := fun hu ↦
      (notMem_erase _ _) (erase_subset _ _ ((mem_powerset.mp hY) hu))
    have huZ : u ∉ Z := fun hu ↦
      (notMem_erase _ _) (erase_subset _ _ ((mem_powerset.mp hZ) hu))
    simpa only [erase_insert huY, erase_insert huZ] using congrArg (fun x : Finset V ↦ x.erase u) h
  rw [heq, card_image_of_injOn hinj, card_powerset, ← powerset_univ, card_powerset]
  have hv : v ∈ (univ : Finset V).erase u := by simp [huv.symm]
  have h₁ := card_erase_add_one hv
  have h₂ := card_erase_add_one (mem_univ u)
  have hn : (univ : Finset V).card = S.card + 2 := by
    simp only [S, card_univ] at *
    omega
  rw [hn, pow_add]
  ring

/-- A directed bipartition loses at most a factor of four. The two parts need
not have the same number of vertices. -/
theorem exists_quarter_cut (E : Finset (V × V)) (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    ∃ X : Finset V, E.card ≤ 4 * (arcs E X Xᶜ).card := by
  classical
  have hocc (p : V × V) (hp : p ∈ E) :
      ∑ X : Finset V, ((4 : ℕ) * (if p.1 ∈ X ∧ p.2 ∈ Xᶜ then 1 else 0)) =
        (univ : Finset (Finset V)).card := by
    simpa only [← mul_sum, ← card_filter, mem_compl] using cut_occurrences (hE p hp)
  have hsum : ∑ X : Finset V, (4 * (arcs E X Xᶜ).card) =
      ∑ _X : Finset V, E.card := by
    simp only [arcs, card_filter, mul_sum]
    rw [sum_comm]
    exact (sum_const_nat hocc).trans (by simp [mul_comm])
  obtain ⟨X, -, hX⟩ := exists_le_of_sum_le (s := (univ : Finset (Finset V)))
    univ_nonempty hsum.ge
  exact ⟨X, hX⟩

/-- Out-neighbors among possible heads `Y`, and in-neighbors among possible
tails `X`. -/
def outNeighbors (E : Finset (V × V)) (Y : Finset V) (x : V) : Finset V :=
  Y.filter fun y ↦ (x,y) ∈ E

def inNeighbors (E : Finset (V × V)) (X : Finset V) (y : V) : Finset V :=
  X.filter fun x ↦ (x,y) ∈ E

omit [Fintype V] in
private theorem erase_left_cost (E : Finset (V × V)) (X Y : Finset V) (x : V) :
    (arcs E X Y).card ≤ (arcs E (X.erase x) Y).card + (outNeighbors E Y x).card := by
  let T := (outNeighbors E Y x).image (Prod.mk x)
  have h : arcs E X Y ⊆ arcs E (X.erase x) Y ∪ T := by
    rintro ⟨a,b⟩ hab
    rcases mem_arcs.mp hab with ⟨he, ha, hb⟩
    by_cases hax : a = x
    · subst a; exact mem_union_right _ <| mem_image.mpr ⟨b, mem_filter.mpr ⟨hb,he⟩,rfl⟩
    · exact mem_union_left _ <| mem_arcs.mpr ⟨he, mem_erase.mpr ⟨hax,ha⟩,hb⟩
  exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_image_le ..) _))

omit [Fintype V] in
private theorem erase_right_cost (E : Finset (V × V)) (X Y : Finset V) (y : V) :
    (arcs E X Y).card ≤ (arcs E X (Y.erase y)).card + (inNeighbors E X y).card := by
  let T := (inNeighbors E X y).image fun x ↦ (x,y)
  have h : arcs E X Y ⊆ arcs E X (Y.erase y) ∪ T := by
    rintro ⟨a,b⟩ hab
    rcases mem_arcs.mp hab with ⟨he, ha, hb⟩
    by_cases hby : b = y
    · subst b; exact mem_union_right _ <| mem_image.mpr ⟨a, mem_filter.mpr ⟨ha,he⟩, rfl⟩
    · exact mem_union_left _ <| mem_arcs.mpr ⟨he, ha, mem_erase.mpr ⟨hby,hb⟩⟩
  exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_image_le ..) _))

private theorem restore_bound {m m' m'' d s u v : ℕ} (huv : u = v+1)
    (hm : m ≤ m' + d) (hm' : m' + d*s ≤ m'' + d*v) :
    m + d*s ≤ m'' + d*u := by rw [huv,Nat.mul_succ]; omega

omit [Fintype V] in
/-- Recursively erase low-degree tails and heads. Each removed vertex costs at
most `d` arcs. The conclusion is meaningful without a positive-density
assumption (both final sides can be empty). -/
theorem prune (E : Finset (V × V)) (d : ℕ) (X Y : Finset V) :
    ∃ S ⊆ X, ∃ T ⊆ Y,
      (∀ x ∈ S, d ≤ (outNeighbors E T x).card) ∧
      (∀ y ∈ T, d ≤ (inNeighbors E S y).card) ∧
      (arcs E X Y).card + d*(S.card+T.card) ≤ (arcs E S T).card + d*(X.card+Y.card) := by
  classical
  by_cases hX : ∀ x ∈ X, d ≤ (outNeighbors E Y x).card
  · by_cases hY : ∀ y ∈ Y, d ≤ (inNeighbors E X y).card
    · exact ⟨X, Subset.rfl, Y, Subset.rfl, hX, hY, le_rfl⟩
    · push Not at hY
      obtain ⟨y, hy, hdy⟩ := hY
      have := card_erase_add_one hy
      obtain ⟨S,hS,T,hT,hout,hin,hcost⟩ := prune E d X (Y.erase y)
      refine ⟨S, hS, T, hT.trans (erase_subset _ _), hout, hin, ?_⟩
      apply restore_bound _ ?_ hcost
      · omega
      · exact (erase_right_cost E X Y y).trans (Nat.add_le_add_left hdy.le _)
  · push Not at hX
    obtain ⟨x, hx, hdx⟩ := hX
    have := card_erase_add_one hx
    obtain ⟨S,hS,T,hT,hout,hin,hcost⟩ := prune E d (X.erase x) Y
    refine ⟨S, hS.trans (erase_subset _ _), T, hT, hout, hin, ?_⟩
    apply restore_bound _ ?_ hcost
    · omega
    · exact (erase_left_cost E X Y x).trans (Nat.add_le_add_left hdx.le _)
termination_by X.card + Y.card
decreasing_by all_goals (first | exact Nat.add_lt_add_left (card_erase_lt_of_mem ‹_›) _ | exact Nat.add_lt_add_right (card_erase_lt_of_mem ‹_›) _)

/-- An arc set of average total size at least `8*d` per vertex contains a
nonempty bipartite subgraph of minimum degree `d`, retaining at least one
eighth of the original arcs in the prescribed direction. -/
theorem exists_oriented_core (E : Finset (V × V)) (d : ℕ)
    (hE : ∀ e ∈ E, e.1 ≠ e.2) (he : 0 < E.card) (hd : 8 * (d * Fintype.card V) ≤ E.card) :
    ∃ X Y : Finset V, Disjoint X Y ∧ X.Nonempty ∧ Y.Nonempty ∧
      (∀ x ∈ X, d ≤ (outNeighbors E Y x).card) ∧
      (∀ y ∈ Y, d ≤ (inNeighbors E X y).card) ∧
      E.card ≤ 8 * (arcs E X Y).card := by
  classical
  obtain ⟨U, hU⟩ := exists_quarter_cut E hE
  obtain ⟨X,hX,Y,hY,hout,hin,hcost⟩ := prune E d U Uᶜ
  rw [card_add_card_compl] at hcost
  have hsize : E.card ≤ 8 * (arcs E X Y).card := by omega
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (arcs E X Y).card by omega)
  obtain ⟨-,hpx,hpy⟩ := mem_arcs.mp hp
  exact ⟨X,Y, Disjoint.mono hX hY disjoint_compl_right, ⟨_,hpx⟩, ⟨_,hpy⟩,
    hout,hin,hsize⟩

end Erdos713.OrientedCore

