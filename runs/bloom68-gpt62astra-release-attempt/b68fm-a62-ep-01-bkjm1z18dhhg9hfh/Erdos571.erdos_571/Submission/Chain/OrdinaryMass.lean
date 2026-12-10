import Submission.Chain.Contract

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Ordered mass, bounded blocks and peeling, adapted from `TuranEngel.Mass`.
The cut is taken in the ordinary graph itself, not in its bipartite double cover. -/
namespace SC.Ordinary
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} (G : SimpleGraph V)

def degIn (S : Finset V) (x : V) := (S.filter (G.Adj x)).card
def mass (S T : Finset V) := ∑ x∈S, degIn G T x
lemma degIn_le (S : Finset V) (x : V) : degIn G S x ≤ S.card := card_filter_le ..
lemma degIn_mono {S T : Finset V} (h : S⊆T) (x : V) : degIn G S x ≤ degIn G T x :=
  card_le_card (filter_subset_filter _ h)
lemma mass_comm (S T : Finset V) : mass G S T = mass G T S := by
  classical
  have eq := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := T) G.Adj
  simpa only [mass,degIn,bipartiteAbove,bipartiteBelow,G.adj_comm] using eq
lemma mass_mono {S U T W : Finset V} (hS : S⊆U) (hT : T⊆W) : mass G S T ≤ mass G U W :=
  (sum_le_sum (fun x _ ↦ degIn_mono G hT x)).trans (sum_le_sum_of_subset hS)
lemma mass_le_prod (S T : Finset V) : mass G S T ≤ S.card*T.card := by simpa [mass] using sum_le_sum (s := S) (fun x _ ↦ degIn_le G T x)
lemma mass_cut {S H : Finset V} (h : H ⊆ S) : mass G S S ≤ mass G (S\H) (S\H) + 2*mass G H S := by
  have split_ (T : Finset V) : mass G (S\H) T + mass G H T = mass G S T := sum_sdiff h
  have eq := split_ S; have eq' := split_ (S\H)
  rw [mass_comm G (S\H) S,← eq'] at eq
  have := mass_mono G (Subset.rfl : H⊆H) (sdiff_subset : S\H ⊆ S); omega

lemma core (S : Finset V) {d : ℕ} (h : 2*d*S.card < mass G S S) :
    ∃ W⊆S, W.Nonempty ∧ ∀ x∈W, d ≤ degIn G W x := by
  classical
  by_cases ok : ∀ x∈S, d ≤ degIn G S x
  · refine ⟨S,Subset.rfl,?_,ok⟩; by_contra! he; simp [he,mass] at h
  push Not at ok; obtain ⟨x,hx,hd⟩ := ok
  have hc := mass_cut G (singleton_subset_iff.mpr hx); rw [sdiff_singleton_eq_erase] at hc
  have hs : mass G {x} S = degIn G S x := by simp [mass]
  have hn := card_erase_add_one hx; rw [hs] at hc
  have h' : 2*d*(S.erase x).card < mass G (S.erase x) (S.erase x) := by nlinarith only [h,hc,hd,congrArg (2*d*·) hn]
  obtain ⟨W,hW,hw,hd⟩ := core (S.erase x) h'; exact ⟨W,hW.trans (erase_subset ..),hw,hd⟩
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hx

def fib (S : Finset V) {k : ℕ} (f : V → Fin k) (i : Fin k) := S.filter fun v ↦ f v = i
@[simp] private lemma mem_fib {S : Finset V} {k : ℕ} {f : V → Fin k} {i v} : v ∈ fib S f i ↔ v ∈ S ∧ f v = i := mem_filter

lemma blocks (S : Finset V) {k : ℕ} (hk : 0<k) : ∃ f : V → Fin k, ∀ i, (fib S f i).card ≤ S.card/k+1 := by
  classical
  let b := S.card/k+1
  have le' : S.card ≤ k*b := (Nat.lt_mul_div_succ S.card hk).le
  let e : S ↪ Fin k × Fin b := (Function.Embedding.nonempty_of_card_le (by simpa using le')).some
  let f (v : V) := if h : v∈S then (e ⟨v,h⟩).1 else ⟨0,hk⟩
  refine ⟨f,fun i ↦ ?_⟩
  let g (v : ↥(fib S f i)) := (e ⟨v,(mem_fib.mp v.prop).1⟩).2
  have hi : Function.Injective g := by
    intro x y he; have hx := mem_fib.mp x.prop; have hy := mem_fib.mp y.prop
    have hx' := hx.2.trans hy.2.symm; simp only [f,dif_pos hx.1,dif_pos hy.1] at hx'
    exact Subtype.ext (congrArg (fun a : S ↦ (a:V)) (e.injective (Prod.ext hx' he)))
  simpa only [Fintype.card_fin,Fintype.card_coe,b] using Fintype.card_le_of_injective g hi

lemma mass_blocks {k : ℕ} (S H : Finset V) (f : V → Fin k) :
    mass G H S ≤ ∑ i, mass G (H ∪ fib S f i) (H ∪ fib S f i) := by
  rw [mass_comm]; calc
    mass G S H = ∑ i, mass G (fib S f i) H := by
      symm; classical
      let : DecidableEq (Fin k) := Classical.decEq _
      convert! sum_fiberwise_of_maps_to (t := (univ : Finset (Fin k))) (g := f) (s := S) (fun _ _ ↦ mem_univ _) (degIn G H) using 1
      apply sum_congr rfl; intro i _; unfold mass; congr 1; ext; simp [fib]
    _ ≤ _ := sum_le_sum fun i _ ↦ mass_mono G subset_union_right subset_union_left

lemma mass_univ [Fintype V] [DecidableRel G.Adj] : mass G univ univ = 2*G.edgeFinset.card := by
  classical
  have he (v : V) : degIn G univ v = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]; apply congrArg Finset.card; ext; simp
  simpa only [mass, he] using G.sum_degrees_eq_twice_card_edges

lemma mass_insert_left {S T : Finset V} {x : V} (hx : x ∉ S) :
    mass G (insert x S) T = degIn G T x + mass G S T := sum_insert hx

lemma degIn_union {A B : Finset V} (hd : Disjoint A B) (x : V) :
    degIn G (A ∪ B) x = degIn G A x + degIn G B x := by
  classical
  rw [degIn, filter_union, card_union_of_disjoint (hd.mono (filter_subset ..) (filter_subset ..))]; rfl

/-- Greedily add each vertex to the side on which it contributes more crossing edges. -/
lemma dense_cut (S : Finset V) : ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = S ∧
    mass G S S ≤ 4 * mass G A B := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, ∅, by simp, by simp, by simp [mass]⟩
  | @insert x S hx ih =>
    obtain ⟨A,B,hd,rfl,hm⟩ := ih
    have hxA : x ∉ A := fun h ↦ hx (mem_union_left _ h)
    have hxB : x ∉ B := fun h ↦ hx (mem_union_right _ h)
    have hxdeg : degIn G (insert x (A ∪ B)) x = degIn G (A ∪ B) x := by
      apply congrArg Finset.card; ext a
      simp only [mem_filter,mem_insert]; constructor
      · rintro ⟨rfl|ha,he⟩
        · exact (he.ne rfl).elim
        · exact ⟨ha,he⟩
      · exact fun ⟨ha,he⟩ ↦ ⟨.inr ha,he⟩
    have htot : mass G (insert x (A ∪ B)) (insert x (A ∪ B)) =
        2 * (degIn G A x + degIn G B x) + mass G (A ∪ B) (A ∪ B) := by
      rw [mass_insert_left _ hx, mass_comm G (A ∪ B), mass_insert_left _ hx, hxdeg, degIn_union _ hd]; omega
    by_cases h : degIn G A x ≤ degIn G B x
    · exact ⟨insert x A, B, disjoint_insert_left.mpr ⟨hxB,hd⟩, by simp,
        by rw [htot,mass_insert_left _ hxA]; omega⟩
    · refine ⟨A,insert x B,disjoint_insert_right.mpr ⟨hxA,hd⟩, by ext; simp,?_⟩
      rw [htot,mass_comm G A, mass_insert_left _ hxB, mass_comm G B A]; omega

/-- Only keep edges crossing the chosen cut. -/
def crossing (c : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x ≠ c y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

lemma exists_dense_crossing (S : Finset V) : ∃ c : V → Bool,
    mass G S S ≤ 4 * mass (crossing G c) S S := by
  classical
  obtain ⟨A,B,hd,rfl,hm⟩ := dense_cut G S
  let c (v : V) := decide (v∈B)
  have he : mass G A B = mass (crossing G c) A B := by
    apply sum_congr rfl; intro x hx
    have hxc : x ∉ B := disjoint_left.mp hd hx
    unfold degIn; congr 1; ext y
    rw [mem_filter, mem_filter]; change (_ ∧ _) ↔ _ ∧ _ ∧ _; constructor
    · exact fun ⟨hy,ha⟩ ↦ ⟨hy,ha,by simp [c,hxc,hy]⟩
    · exact fun h ↦ ⟨h.1,h.2.1⟩
  exact ⟨c, hm.trans (Nat.mul_le_mul_left 4 (he.le.trans (mass_mono _ subset_union_left subset_union_right)))⟩

end
end SC.Ordinary
