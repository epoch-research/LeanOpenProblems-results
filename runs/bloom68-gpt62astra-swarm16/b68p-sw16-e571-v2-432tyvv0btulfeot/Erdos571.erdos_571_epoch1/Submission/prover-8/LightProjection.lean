import FormalConjecturesUtil

/-! # Extracting disjoint routes between two neighborhoods -/

namespace Erdos571.LightProjection

open Finset Function

private theorem max_fiber {P Q : Type*} [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (S : Finset P) (f : P → Q) :
    ∃ q : Q, S.card ≤ Fintype.card Q * (S.filter fun p => f p = q).card := by
  classical
  obtain ⟨q, _, hq⟩ := Finset.exists_max_image (univ : Finset Q)
    (fun t => (S.filter (fun p => f p = t)).card) univ_nonempty
  refine ⟨q, ?_⟩
  calc
    S.card = ∑ t : Q, (S.filter fun p => f p = t).card :=
      Finset.card_eq_sum_card_fiberwise fun _ _ => mem_univ _
    _ ≤ ∑ _t : Q, (S.filter fun p => f p = q).card := sum_le_sum hq
    _ = _ := by simp

/-- A coloring of the vertices layers a fixed positive fraction of a family of injective tuples.
The proof overwrites the color on a tuple, storing the overwritten colors. -/
private theorem exists_layer {P I V : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype V]
    (S : Finset P) (w : P → I → V) (hw : ∀ p ∈ S, Injective (w p)) :
    ∃ c : V → I, S.card ≤ Fintype.card I ^ Fintype.card I *
      (S.filter fun p => ∀ i, c (w p i) = i).card := by
  classical
  let C := V → I
  let H (c : C) := S.filter (fun p => ∀ i, c (w p i) = i)
  let f (q : C × S) : (Σ c : C, ↥(H c)) × (I → I) :=
    let p := q.2.val
    let c' := Function.extend (w p) id q.1
    ((⟨c', ⟨p, mem_filter.mpr ⟨q.2.2, fun i => (hw p q.2.2).extend_apply id q.1 i⟩⟩⟩),
      q.1 ∘ w p)
  have hf : Injective f := by
    rintro ⟨a, p, hp⟩ ⟨b, t, ht⟩ he
    have hpt : p = t := congrArg (fun z : (Σ c : C, ↥(H c)) × (I → I) => z.1.2.val) he
    subst t
    have h1 : Function.extend (w p) id a = Function.extend (w p) id b := congrArg (fun z => z.1.1) he
    have h2 : a ∘ w p = b ∘ w p := congrArg Prod.snd he
    suffices a = b by simp [this]
    funext v
    by_cases hv : ∃ i, w p i = v
    · obtain ⟨i, rfl⟩ := hv
      exact congrFun h2 i
    · simpa only [Function.extend_apply' _ _ _ hv] using congrFun h1 v
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_sigma, Fintype.card_coe,
    Fintype.card_fun (α := I) (β := I)] at hc
  obtain ⟨c, _, hmax⟩ := Finset.exists_max_image (univ : Finset C) (fun c => (H c).card) univ_nonempty
  refine ⟨c, ?_⟩
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card C) (hc := Fintype.card_pos)
  have hsum : ∑ i : C, Fintype.card ↥(H i) ≤ Fintype.card C * (H c).card := by
    simpa using (sum_le_sum hmax : ∑ i : C, (H i).card ≤ ∑ _i : C, (H c).card)
  calc
    _ ≤ _ := hc
    _ ≤ _ := Nat.mul_le_mul_right _ hsum
    _ = _ := by dsimp [H]; ring

/-- Greedy packing for any symmetric obstruction relation, including its diagonal. -/
private theorem pack {P : Type*} (R : P → P → Prop) [DecidableRel R]
    (hrefl : ∀ p, R p p) (hsymm : Symmetric R) (d : ℕ) (S : Finset P)
    (hdegree : ∀ p ∈ S, (S.filter (R p)).card ≤ d) :
    ∃ T ⊆ S, S.card ≤ d * T.card ∧ (T : Set P).Pairwise fun p q => ¬ R p q := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  rcases S.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · subst S; exact ⟨∅, by simp, by simp, by simp⟩
  let B := S.filter (fun b => ¬ R a b)
  have hsub : B ⊂ S := filter_ssubset.mpr ⟨a, ha, by simpa using hrefl a⟩
  obtain ⟨T, hT, hcard, hpairs⟩ := ih B hsub fun p hp =>
    (card_le_card (filter_subset_filter _ hsub.le)).trans (hdegree p (hsub.le hp))
  have hab : a ∉ T := fun hat => (mem_filter.mp (hT hat)).2 (hrefl a)
  refine ⟨insert a T, insert_subset ha (Subset.trans hT hsub.le), ?_, ?_⟩
  · have hsum := S.card_filter_add_card_filter_not (R a)
    rw [card_insert_of_notMem hab, Nat.mul_add_one]
    change (S.filter (R a)).card + B.card = S.card at hsum
    have := hdegree a ha
    omega
  · rw [coe_insert, Set.pairwise_insert]
    exact ⟨hpairs, fun b hb _ => ⟨(mem_filter.mp (hT hb)).2,
      fun hR => (mem_filter.mp (hT hb)).2 (hsymm hR)⟩⟩

def startPos (k : ℕ) : Fin (k+3) := 0
def endPos (k : ℕ) : Fin (k+3) := Fin.last (k+2)
def leftPos (k : ℕ) : Fin (k+3) := ⟨1, by omega⟩
def rightPos (k : ℕ) : Fin (k+3) := ⟨k+1, by omega⟩

/-- The loss when extracting a routed bipartite graph from a family of light paths. -/
def factor (k L : ℕ) := (k+3)^(k+3) * (L+(k+3)*L^2)

/-- On the selected paths, positions are globally layered, their two outside vertices are fixed,
the pair of branch vertices determines the path, and any interior vertex determines the path. -/
structure Routed {P V : Type*} (k : ℕ) (S : Finset P) (w : P → Fin (k+3) → V) where
  leftAnchor : V
  rightAnchor : V
  color : V → Fin (k+3)
  paths : Finset P
  subset : paths ⊆ S
  layered : ∀ p ∈ paths, ∀ i, color (w p i) = i
  start_eq : ∀ p ∈ paths, w p (startPos k) = leftAnchor
  end_eq : ∀ p ∈ paths, w p (endPos k) = rightAnchor
  pair_inj : Set.InjOn (fun p => (w p (leftPos k), w p (rightPos k))) ↑paths
  inner_inj : ∀ i : Fin (k+3), 1 < i.val → i.val < k+1 → Set.InjOn (fun p => w p i) ↑paths

/-- Convert bounded multiplicity of middle sections and bounded multiplicity after fixing an
interior vertex into an actual family of compatible routes. -/
theorem extract {P V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] {k L : ℕ}
    (S : Finset P) (w : P → Fin (k+3) → V) (hw : ∀ p ∈ S, Injective (w p))
    (pairBound : ∀ x y u v : V, (S.filter fun p => w p (startPos k) = x ∧ w p (endPos k) = y ∧
        w p (leftPos k) = u ∧ w p (rightPos k) = v).card ≤ L)
    (splitBound : ∀ i : Fin (k+3), 1 < i.val → i.val < k+1 → ∀ x y z : V,
      (S.filter fun p => w p (startPos k) = x ∧ w p (endPos k) = y ∧ w p i = z).card ≤ L^2) :
    ∃ t : Routed k S w, S.card ≤ Fintype.card V ^ 2 * factor k L * t.paths.card := by
  classical
  let anc p := (w p (startPos k), w p (endPos k))
  let branch p := (w p (leftPos k), w p (rightPos k))
  obtain ⟨⟨x,y⟩, hxy⟩ := max_fiber S anc
  let S' := S.filter fun p => anc p = (x,y)
  obtain ⟨c, hc⟩ := exists_layer S' w fun p hp => hw p (mem_filter.mp hp).1
  let A := S'.filter fun p => ∀ i, c (w p i) = i
  have hA {p} (hp : p ∈ A) : p ∈ S ∧ w p (startPos k) = x ∧ w p (endPos k) = y := by
    obtain ⟨h, h1⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact ⟨h, congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  let conflict (p q : P) := branch q = branch p ∨ ∃ i : Fin (k+3), 1 < i.val ∧ i.val < k+1 ∧ w q i = w p i
  have hdeg (p) (_hp : p ∈ A) : (A.filter (conflict p)).card ≤ L+(k+3)*L^2 := by
    let same := S.filter (fun q => w q (startPos k) = x ∧ w q (endPos k) = y ∧
      w q (leftPos k) = w p (leftPos k) ∧ w q (rightPos k) = w p (rightPos k))
    let I := (univ : Finset (Fin (k+3))).filter (fun i => 1 < i.val ∧ i.val < k+1)
    let C (i : Fin (k+3)) := S.filter fun q => w q (startPos k) = x ∧ w q (endPos k) = y ∧ w q i = w p i
    have hsub : A.filter (conflict p) ⊆ same ∪ I.biUnion C := by
      intro q hq
      rcases mem_filter.mp hq with ⟨ha, hb | ⟨i,hi,hi',he⟩⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨(hA ha).1, (hA ha).2.1, (hA ha).2.2,
          congrArg Prod.fst hb, congrArg Prod.snd hb⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,hi,hi'⟩,
            mem_filter.mpr ⟨(hA ha).1, (hA ha).2.1, (hA ha).2.2, he⟩⟩)
    have hsum : (I.biUnion C).card ≤ I.card * L^2 := calc
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _i ∈ I, L^2 := sum_le_sum (fun i hi => splitBound i (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2 _ _ _)
      _ = _ := by simp
    exact (card_le_card hsub).trans <| (card_union_le ..).trans <| Nat.add_le_add
      (pairBound _ _ _ _) (hsum.trans (Nat.mul_le_mul_right _ (by simpa [I] using card_le_univ I)))
  obtain ⟨T, hT, hn, hi⟩ := pack conflict (fun _ => Or.inl rfl) (by
    rintro p q (h | ⟨i,h1,h2,h3⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨i,h1,h2,h3.symm⟩) _ A hdeg
  refine ⟨{
      leftAnchor := x
      rightAnchor := y
      color := c
      paths := T
      subset := fun _ hp => (hA (hT hp)).1
      layered := fun _ hp => (mem_filter.mp (hT hp)).2
      start_eq := fun _ hp => (hA (hT hp)).2.1
      end_eq := fun _ hp => (hA (hT hp)).2.2
      pair_inj := fun _ hp _ hq e => not_not.mp (fun h => hi hp hq h (Or.inl e.symm))
      inner_inj := fun i h1 h2 _ hp _ hq e => not_not.mp (fun h => hi hp hq h (Or.inr ⟨i,h1,h2,e.symm⟩))}, ?_⟩
  change S.card ≤ _ * _ * T.card
  have hxy' : S.card ≤ Fintype.card V ^ 2 * S'.card := by simpa [S', pow_two] using hxy
  have hc' : S'.card ≤ (k+3)^(k+3) * A.card := by
    convert! hc using 1 <;> simp [A]
    apply congrArg Finset.card
    ext p; simp
  calc S.card ≤ _ := hxy'
       _ ≤ _ := Nat.mul_le_mul_left _ hc'
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn)
       _ = _ := by simp only [factor]; ring

end Erdos571.LightProjection
