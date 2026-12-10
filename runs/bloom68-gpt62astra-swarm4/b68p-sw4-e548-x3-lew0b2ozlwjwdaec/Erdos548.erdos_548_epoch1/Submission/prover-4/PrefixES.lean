import Mathlib

/-! Exact integer random-prefix mass. No probability axioms are needed. -/

namespace PrefixES

open Finset
open scoped Classical

variable {V : Type*}

/-- Number of ordered prefixes (length and order) with score `b`, over all
orders of `D`. The empty and full prefix are both included. -/
def mass (D : Finset V) (b : Finset V → ℕ) : ℕ :=
  ∑ A ∈ D.powerset, A.card.factorial * (D.card - A.card).factorial * b A

theorem mass_mono {D : Finset V} {a b : Finset V → ℕ} (h : ∀ A ⊆ D, a A ≤ b A) :
    mass D a ≤ mass D b :=
  sum_le_sum fun A hA => Nat.mul_le_mul_left _ (h A (mem_powerset.mp hA))

theorem mass_congr {D : Finset V} {a b : Finset V → ℕ} (h : ∀ A ⊆ D, a A = b A) :
    mass D a = mass D b :=
  le_antisymm (mass_mono fun A hA => (h A hA).le) (mass_mono fun A hA => (h A hA).ge)

theorem mass_add (D : Finset V) (a b : Finset V → ℕ) :
    mass D (fun A => a A + b A) = mass D a + mass D b := by
  simp [mass, Nat.mul_add, sum_add_distrib]

variable [DecidableEq V]

/-- Complementation reverses prefix lengths. -/
theorem mass_compl (D : Finset V) (b : Finset V → ℕ) :
    mass D (fun A => b (D \ A)) = mass D b := by
  unfold mass
  have mem (A : Finset V) (_ : A ∈ D.powerset) : D \ A ∈ D.powerset :=
    mem_powerset.mpr sdiff_subset
  have inv (A : Finset V) (hA : A ∈ D.powerset) : D \ (D \ A) = A :=
    Finset.sdiff_sdiff_eq_self (mem_powerset.mp hA)
  refine sum_bij' (fun A _ => D \ A) (fun A _ => D \ A) mem mem inv inv ?_
  intro A hA
  have h := mem_powerset.mp hA
  rw [card_sdiff_of_subset h, Nat.sub_sub_self (card_le_card h), Nat.mul_comm A.card.factorial]

/-- Partition proper prefixes according to the last label of the full order. -/
theorem mass_last (D : Finset V) (b : Finset V → ℕ) :
    mass D b = D.card.factorial * b D + ∑ z ∈ D, mass (D.erase z) b := by
  let f (A : Finset V) := A.card.factorial * (D.card - 1 - A.card).factorial * b A
  have hrow (z : V) (hz : z ∈ D) : mass (D.erase z) b =
      ∑ A ∈ D.powerset, if z ∉ A then f A else 0 := by
    have h : (D.erase z).powerset = D.powerset.filter (fun A => z ∉ A) := by
      ext A; simp only [mem_filter, mem_powerset, subset_erase]
    simp only [mass, card_erase_of_mem hz, h, sum_filter, f]
  have hcol (A : Finset V) : (∑ z ∈ D, if z ∉ A then f A else 0) = (D \ A).card * f A := by
    rw [← sum_filter]
    simp [filter_notMem_eq_sdiff]
  calc
    mass D b = ∑ A ∈ D.powerset, ((if A = D then D.card.factorial * b D else 0) +
          (D \ A).card * f A) := by
      apply sum_congr rfl; intro A hA
      have ha := mem_powerset.mp hA
      by_cases he : A = D
      · subst A; simp
      · have hlt : A.card < D.card := lt_of_not_ge (fun h => he (eq_of_subset_of_card_le ha h))
        have hk : D.card - A.card = D.card - 1 - A.card + 1 := by omega
        rw [if_neg he, zero_add, card_sdiff_of_subset ha]
        change A.card.factorial * (D.card - A.card).factorial * b A = _
        rw [hk, Nat.factorial_succ]
        dsimp [f]; ring
    _ = D.card.factorial * b D + ∑ z ∈ D, mass (D.erase z) b := by
      rw [sum_add_distrib]
      congr 1
      · simp
      · calc
          _ = ∑ A ∈ D.powerset, ∑ z ∈ D, if z ∉ A then f A else 0 :=
            sum_congr rfl fun A _ => (hcol A).symm
          _ = _ := by rw [sum_comm]; exact sum_congr rfl (fun z hz => (hrow z hz).symm)

/-- Dual identity, partitioning nonempty prefixes by the first label. -/
theorem mass_first (D : Finset V) (b : Finset V → ℕ) :
    mass D b = D.card.factorial * b ∅ + ∑ z ∈ D, mass (D.erase z) (fun A => b (insert z A)) := by
  rw [← mass_compl D b, mass_last]
  simp only [sdiff_self]
  congr 1
  apply sum_congr rfl; intro z hz
  rw [← mass_compl (D.erase z) (fun A => b (D \ A))]
  apply mass_congr; intro A hA
  congr 1
  ext a
  simp only [mem_sdiff, mem_erase, mem_insert]
  have hAD : A ⊆ D := hA.trans (erase_subset _ _)
  by_cases h : a = z
  · subst a; simp [hz]
  · by_cases h' : a ∈ A
    · simp [h, h', hAD h']
    · simp [h, h']

/-- Total mass of all prefixes over all orders. -/
theorem mass_one (D : Finset V) : mass D (fun _ => 1) = (D.card + 1).factorial := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rw [mass_last, Nat.mul_one, Nat.factorial_succ]
    have h (z : V) (hz : z ∈ D) : mass (D.erase z) (fun _ => 1) = D.card.factorial := by
      rw [ih _ (erase_ssubset hz), card_erase_of_mem hz]
      have hpos := card_pos.mpr ⟨z,hz⟩
      congr 1; omega
    rw [sum_congr rfl h, sum_const, nsmul_eq_mul]; change D.card.factorial + D.card * D.card.factorial = _; ring

noncomputable def bad (F : Finset V → Prop) (A : Finset V) : ℕ := if F A then 0 else 1

omit [DecidableEq V] in
theorem bad_le_one (F : Finset V → Prop) (A : Finset V) : bad F A ≤ 1 := by
  unfold bad; split <;> decide

omit [DecidableEq V] in
theorem bad_antitone {P Q : Finset V → Prop} {A B : Finset V} (h : P A → Q B) :
    bad Q B ≤ bad P A := by
  unfold bad; split <;> split <;> simp_all

/-- If disjoint successes for `P,Q` imply success for `J`, the random-prefix
failure mass for `J` is subadditive. No independence is assumed. -/
theorem mass_disjoint (D : Finset V) (J P Q : Finset V → Prop)
    (h : ∀ W ⊆ D, ∀ A ⊆ W, P A → Q (W \ A) → J W) :
    mass D (bad J) ≤ mass D (bad P) + mass D (bad Q) := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hJ : J D
    · rw [mass_last D (bad J), show bad J D = 0 from if_pos hJ, Nat.mul_zero, zero_add]
      calc
        _ ≤ ∑ z ∈ D, (mass (D.erase z) (bad P) + mass (D.erase z) (bad Q)) :=
          sum_le_sum fun z hz => ih _ (erase_ssubset hz)
            (fun W hW A hA => h W (hW.trans (erase_subset _ _)) A hA)
        _ ≤ _ := by
          rw [sum_add_distrib, mass_last D (bad P), mass_last D (bad Q)]; omega
    · rw [← mass_compl D (bad Q), ← mass_add]
      apply mass_mono; intro A hA
      have hn : ¬(P A ∧ Q (D \ A)) := fun hc => hJ (h D (Subset.rfl) A hA hc.1 hc.2)
      have hb := bad_le_one J A
      by_cases hP : P A
      · have hQ : ¬ Q (D \ A) := fun u => hn ⟨hP, u⟩
        simpa [bad, hP, hQ] using hb
      · have hp' : bad P A = 1 := if_neg hP
        omega

end PrefixES


/-! Graph-level cost calculus. `raw` is `(n-1)!` times the expected count
of rooted failure darts. The first/last decomposition implements a scan in
a random permutation at each root without constructing the permutation type. -/

namespace PrefixES
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- Every eligible encounter makes the root succeed thereafter. Charge at
most one such encounter at each order; all others are charged to ineligible
neighbors. The first/last identities are the numerical telescoping sum. -/
theorem scan (D : Finset V) (E : V → Prop) (J : Finset V → Prop) (Q : V → Finset V → Prop)
    (hm : ∀ A B, A ⊆ B → J A → J B)
    (hx : ∀ y ∈ D, E y → ∀ A ⊆ D.erase y, Q y A → J (insert y A)) :
    (∑ y ∈ D, if E y then mass (D.erase y) (bad J) else 0) ≤
    D.card.factorial + ∑ y ∈ D, if E y then mass (D.erase y) (bad (Q y)) else 0 := by
  let u (y : V) := mass (D.erase y) (bad J)
  let v (y : V) := mass (D.erase y) (bad (Q y))
  have row (y : V) (hy : y ∈ D) : mass (D.erase y) (fun A => bad J (insert y A)) ≤
      if E y then v y else u y := by
    by_cases he : E y
    · rw [if_pos he]; exact mass_mono fun A hA => bad_antitone (hx y hy he A hA)
    · rw [if_neg he]; exact mass_mono fun A _ => bad_antitone (hm A _ (subset_insert y A))
  have heq := (mass_last D (bad J)).symm.trans (mass_first D (bad J))
  have h : (∑ y ∈ D, u y) ≤ D.card.factorial + ∑ y ∈ D, if E y then v y else u y := by
    have hbase : D.card.factorial * bad J ∅ ≤ D.card.factorial := by
      simpa using Nat.mul_le_mul_left D.card.factorial (bad_le_one J ∅)
    exact (Nat.le_add_left ..).trans (heq.le.trans (add_le_add hbase (sum_le_sum row)))
  have h1 : (∑ y ∈ D, u y) = (∑ y ∈ D, if E y then u y else 0) +
      ∑ y ∈ D, if E y then 0 else u y := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => by by_cases he : E y <;> simp [he]
  have h2 : (∑ y ∈ D, if E y then v y else u y) =
      (∑ y ∈ D, if E y then v y else 0) + ∑ y ∈ D, if E y then 0 else u y := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => by by_cases he : E y <;> simp [he]
  rw [h1, h2] at h
  change (∑ y ∈ D, if E y then u y else 0) ≤ D.card.factorial + ∑ y ∈ D, if E y then v y else 0
  omega

abbrev Family (V : Type*) := V → Finset V → Prop

def Increasing (P : Family V) := ∀ x A B, A ⊆ B → P x A → P x B

def prepend (G : SimpleGraph V) (Q : Family V) : Family V := fun x W =>
  ∃ y ∈ W, G.Adj x y ∧ Q y (W.erase y)

theorem prepend_inc (G : SimpleGraph V) {Q : Family V} (hm : Increasing Q) :
    Increasing (prepend G Q) := by
  rintro x A B hAB ⟨y, hy, hxy, h⟩
  exact ⟨y, hAB hy, hxy, hm y _ _ (erase_subset_erase y hAB) h⟩

variable [Fintype V]

def ground (x y : V) := ((univ : Finset V).erase x).erase y

theorem ground_comm (x y : V) : ground x y = ground y x := by
  ext a; simp [ground, and_comm]

theorem mem_ground {x y a : V} : a ∈ ground x y ↔ a ≠ x ∧ a ≠ y := by
  simp [ground, and_comm]

noncomputable def raw (G : SimpleGraph V) (Q : Family V) : ℕ :=
  ∑ x : V, ∑ y : V, if G.Adj x y then mass (ground x y) (bad (Q x)) else 0

def unit (V : Type*) [Fintype V] := (Fintype.card V - 1).factorial

theorem raw_swap (G : SimpleGraph V) (Q : Family V) :
    (∑ x : V, ∑ y : V, if G.Adj x y then mass (ground x y) (bad (Q y)) else 0) = raw G Q := by
  unfold raw
  rw [sum_comm]
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro x _
  rw [ground_comm x y, G.adj_comm x y]

theorem raw_prepend (G : SimpleGraph V) (Q : Family V) (hm : Increasing Q) :
    raw G (prepend G Q) ≤ Fintype.card V * unit V + raw G Q := by
  let P := prepend G Q
  have row (x : V) : (∑ y : V, if G.Adj x y then mass (ground x y) (bad (P x)) else 0) ≤
      unit V + ∑ y : V, if G.Adj x y then mass (ground x y) (bad (Q y)) else 0 := by
    let D := (univ : Finset V).erase x
    have hd : D.card.factorial = unit V := by simp [D, unit]
    have hj (y : V) (_ : y ∈ D) (hxy : G.Adj x y) (A : Finset V) (hA : A ⊆ D.erase y)
        (hQ : Q y A) : P x (insert y A) := by
      have hy : y ∉ A := (subset_erase.mp hA).2
      exact ⟨y, mem_insert_self _ _, hxy, (erase_insert hy).symm ▸ hQ⟩
    have h := scan D (G.Adj x) (P x) Q (prepend_inc G hm x) hj
    have strip (f : V → ℕ) : (∑ y ∈ D, if G.Adj x y then f y else 0) =
        ∑ y : V, if G.Adj x y then f y else 0 := by
      simpa [D] using sum_erase_add (s := univ) (fun y => if G.Adj x y then f y else 0) (mem_univ x)
    rw [hd, strip, strip] at h; exact h
  have h := sum_le_sum (s := univ) (fun x _ => row x)
  change (∑ x : V, ∑ y : V, if G.Adj x y then mass (ground x y) (bad (P x)) else 0) ≤ _
  simpa only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, raw_swap, Nat.cast_id] using h

/-- Glue disjoint nonroot witness sets at one host root. -/
theorem raw_glue (G : SimpleGraph V) (J P Q : Family V)
    (h : ∀ x y, G.Adj x y → ∀ W ⊆ ground x y, ∀ A ⊆ W, P x A → Q x (W \ A) → J x W) :
    raw G J ≤ raw G P + raw G Q := by
  unfold raw; rw [← sum_add_distrib]; apply sum_le_sum; intro x _
  rw [← sum_add_distrib]; apply sum_le_sum; intro y _
  by_cases hxy : G.Adj x y
  · simpa [hxy] using mass_disjoint (ground x y) (J x) (P x) (Q x) (h x y hxy)
  · simp [hxy]

/-- If no complementary witnesses can be placed across any dart, the two
raw costs cover all directed edges. -/
theorem no_cross (G : SimpleGraph V) (P Q : Family V)
    (h : ∀ x y, G.Adj x y → ∀ A ⊆ ground x y, P x A → Q y (ground x y \ A) → False) :
    2 * G.edgeSet.ncard * unit V ≤ raw G P + raw G Q := by
  have count : (∑ x : V, ∑ y : V, if G.Adj x y then 1 else 0) = 2 * G.edgeSet.ncard := by
    have he : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
    rw [he, ← G.sum_degrees_eq_twice_card_edges]
    simp only [SimpleGraph.degree, G.neighborFinset_eq_filter, card_filter]
  have cell (x y : V) : ((if G.Adj x y then 1 else 0) * unit V) ≤
      (if G.Adj x y then mass (ground x y) (bad (P x)) else 0) +
      (if G.Adj x y then mass (ground x y) (bad (Q y)) else 0) := by
    by_cases hxy : G.Adj x y
    · simp only [hxy, if_true, one_mul]
      have hg : (ground x y).card + 1 = Fintype.card V - 1 := by
        have hy : y ∈ (univ : Finset V).erase x := mem_erase.mpr ⟨hxy.ne.symm,mem_univ _⟩
        have hp := card_pos.mpr ⟨y, hy⟩
        simp only [ground, card_erase_of_mem hy, card_erase_of_mem (mem_univ x), card_univ] at hp ⊢
        omega
      rw [← mass_compl (ground x y) (bad (Q y)), ← mass_add]
      have ht : mass (ground x y) (fun _ => 1) = unit V := by rw [mass_one, hg, unit]
      rw [← ht]; apply mass_mono; intro A hA
      by_cases hp : P x A
      · have hq : ¬ Q y (ground x y \ A) := h x y hxy A hA hp
        simp [bad, hp, hq]
      · simp [bad, hp]
    · simp [hxy]
  rw [← count, sum_mul, ← raw_swap G Q]; unfold raw
  rw [← sum_add_distrib]; apply sum_le_sum; intro x _
  rw [sum_mul, ← sum_add_distrib]; exact sum_le_sum (fun y _ => cell x y)

end PrefixES


/-! Rooted copies with their nonroot images in a prefix. -/

namespace PrefixES
open SimpleGraph Finset
open scoped Classical

variable {V A : Type*}

def fits (T : SimpleGraph A) (G : SimpleGraph V) (r : A) : Family V :=
  fun x W => ∃ f : T.Copy G, f r = x ∧ ∀ a, a ≠ r → f a ∈ W

theorem fits_inc (T : SimpleGraph A) (G : SimpleGraph V) (r : A) : Increasing (fits T G r) := by
  rintro x W B hWB ⟨f,hr,h⟩; exact ⟨f,hr,fun a ha => hWB (h a ha)⟩

/-- The two sides of a cut incident to the chosen root. Graph-theoretic
component argument adapted from `FracRepresent.cut` in the earlier work. -/
theorem cut {T : SimpleGraph A} (hT : T.IsTree) {r p : A}
    (hrp : T.Adj r p) : ∃ U : Set A, p ∈ U ∧ r ∉ U ∧
      (T.induce U).IsTree ∧ (T.induce Uᶜ).IsTree ∧
      ∀ u ∈ U, ∀ v ∉ U, T.Adj u v → u = p ∧ v = r := by
  let H := T.deleteEdges {s(r, p)}
  let C := H.connectedComponentMk p
  let D := H.connectedComponentMk r
  have sep : D ≠ C := fun h =>
    (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hrp))
      (ConnectedComponent.exact h)
  have cover (v : A) : H.connectedComponentMk v = D ∨ H.connectedComponentMk v = C := by
    have hv := (reachable_iff_reflTransGen r v).mp (hT.connected r v)
    induction hv with
    | refl => exact Or.inl rfl
    | @tail u v _ huv ih =>
      by_cases he : s(u, v) = s(r, p)
      · rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
      · have hH : H.Adj u v := deleteEdges_adj.mpr ⟨huv, he⟩
        rwa [← ConnectedComponent.sound hH.reachable]
  have hcompl : C.suppᶜ = D.supp := by
    ext v
    change (H.connectedComponentMk v ≠ C) ↔ H.connectedComponentMk v = D
    exact ⟨(cover v).resolve_right, fun hv => hv ▸ sep⟩
  have tree (B : H.ConnectedComponent) : (T.induce B.supp).IsTree := by
    refine ⟨B.connected_toSimpleGraph.mono ?_, hT.isAcyclic.induce _⟩
    intro u v huv; exact (deleteEdges_adj.mp huv).1
  refine ⟨C.supp, rfl, sep, tree C, hcompl ▸ tree D, ?_⟩
  intro x hx y hy hxy
  by_cases he : s(x, y) = s(r, p)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | h
    · exact (sep hx).elim
    · exact h
  · have hH : H.Adj x y := deleteEdges_adj.mpr ⟨hxy, he⟩
    exact (hy (C.mem_supp_of_adj_mem_supp hx hH)).elim

/-- Unite two disjoint injective copies along the sole required crossing edge.
There may be additional edges between the two host images. -/
theorem glue_copy {T : SimpleGraph A} {G : SimpleGraph V} {U : Set A}
    {p : U} {r : (Uᶜ : Set A)}
    (cross : ∀ u ∈ U, ∀ v ∉ U, T.Adj u v → u = p.val ∧ v = r.val)
    (f : (T.induce U).Copy G) (g : (T.induce Uᶜ).Copy G)
    (dis : ∀ u v, f u ≠ g v) (edge : G.Adj (f p) (g r)) :
    ∃ F : T.Copy G, (∀ u : U, F u.val = f u) ∧ (∀ v : (Uᶜ : Set A), F v.val = g v) := by
  classical
  let L (a : A) : V := if h : a ∈ U then f ⟨a,h⟩ else g ⟨a,h⟩
  have one (a : U) : L a.val = f a := by simp [L, a.property]
  have two (a : (Uᶜ : Set A)) : L a.val = g a := by
    have hn : a.val ∉ U := a.property
    simp [L, hn]
  have ing : Function.Injective L := by
    intro a b he
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
    · have h := (one ⟨a,ha⟩).symm.trans (he.trans (one ⟨b,hb⟩))
      exact congrArg Subtype.val (f.injective h)
    · exact (dis ⟨a,ha⟩ ⟨b,hb⟩ ((one ⟨a,ha⟩).symm.trans (he.trans (two ⟨b,hb⟩)))).elim
    · exact (dis ⟨b,hb⟩ ⟨a,ha⟩ ((one ⟨b,hb⟩).symm.trans (he.symm.trans (two ⟨a,ha⟩)))).elim
    · have h := (two ⟨a,ha⟩).symm.trans (he.trans (two ⟨b,hb⟩))
      exact congrArg Subtype.val (g.injective h)
  have mixed (u : U) (v : (Uᶜ : Set A)) (h : T.Adj u.val v.val) : G.Adj (L u.val) (L v.val) := by
    obtain ⟨hu,hv⟩ := cross _ u.property _ v.property h
    rw [one, two, show u = p from Subtype.ext hu, show v = r from Subtype.ext hv]; exact edge
  have adj {a b} (h : T.Adj a b) : G.Adj (L a) (L b) := by
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
    · rw [one ⟨a,ha⟩, one ⟨b,hb⟩]; exact f.toHom.map_adj (show (T.induce U).Adj ⟨a,ha⟩ ⟨b,hb⟩ from h)
    · exact mixed ⟨a,ha⟩ ⟨b,hb⟩ h
    · exact (mixed ⟨b,hb⟩ ⟨a,ha⟩ h.symm).symm
    · rw [two ⟨a,ha⟩, two ⟨b,hb⟩]; exact g.toHom.map_adj (show (T.induce Uᶜ).Adj ⟨a,ha⟩ ⟨b,hb⟩ from h)
  exact ⟨⟨⟨L, adj⟩,ing⟩,one,two⟩

variable [Fintype V] [DecidableEq V]

/-- The side of a root edge away from the old root can be appended as one
new branch. Its whole image is in `S`; the other nonroot images avoid `S`. -/
theorem add_branch {T : SimpleGraph A} {G : SimpleGraph V} {U : Set A}
    {p : U} {r : (Uᶜ : Set A)}
    (cross : ∀ u ∈ U, ∀ v ∉ U, T.Adj u v → u = p.val ∧ v = r.val)
    {x z : V} {S W : Finset V} (hW : W ⊆ ground x z) (hS : S ⊆ W)
    (hs : prepend G (fits (T.induce U) G p) x S)
    (ht : fits (T.induce Uᶜ) G r x (W \ S)) : fits T G r.val x W := by
  obtain ⟨y, hy, hxy, f, hfp, hf⟩ := hs
  obtain ⟨g, hgr, hg⟩ := ht
  have lim (u : U) : f u ∈ S := by
    by_cases he : u = p
    · simpa [he, hfp] using hy
    · exact mem_of_mem_erase (hf u he)
  have dis (u : U) (v : (Uᶜ : Set A)) : f u ≠ g v := by
    intro he
    by_cases hv : v = r
    · have h := (mem_ground.mp (hW (hS (lim u)))).1
      exact h (he.trans (hv ▸ hgr))
    · exact (mem_sdiff.mp (hg v hv)).2 (he ▸ lim u)
  have eg : G.Adj (f p) (g r) := by simpa [hfp, hgr] using hxy.symm
  obtain ⟨F,hF,hH⟩ := glue_copy cross f g dis eg
  refine ⟨F, (hH r).trans hgr, fun a ha => ?_⟩
  by_cases h : a ∈ U
  · rw [hF ⟨a,h⟩]; exact hS (lim _)
  · rw [hH ⟨a,h⟩]; exact (mem_sdiff.mp (hg ⟨a,h⟩ (fun he => ha (congrArg Subtype.val he)))).1

/-- Rooted failure mass bound, for arbitrary finite trees and arbitrary hosts. -/
theorem rooted_bound (G : SimpleGraph V) (A : Type*) [Finite A] :
    ∀ (T : SimpleGraph A), T.IsTree → ∀ r : A,
      raw G (fits T G r) ≤ (Nat.card A - 1) * (Fintype.card V * unit V) := by
  classical
  induction A using Finite.induction_subsingleton_or_nontrivial with
  | hbase A =>
    intro T _ r
    have valid (x : V) (W : Finset V) : fits T G r x W := by
      let f : T.Copy G := ⟨⟨fun _ => x,fun h => (h.ne (Subsingleton.elim _ _)).elim⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩
      exact ⟨f,rfl,fun a ha => (ha (Subsingleton.elim _ _)).elim⟩
    simp [raw, mass, bad, valid]
  | hstep A ih =>
    intro T hT r
    obtain ⟨z, hz⟩ := exists_ne r
    obtain ⟨p, hrp⟩ := (hT.connected r z).nonempty_neighborSet_left hz.symm
    obtain ⟨U, hp, hr, hU, hV, hcross⟩ := cut hT hrp
    let u : U := ⟨p,hp⟩
    let v : (Uᶜ : Set A) := ⟨r,hr⟩
    let P := fits (T.induce U) G u
    let Q := fits (T.induce Uᶜ) G v
    have hg : raw G (fits T G r) ≤ raw G (prepend G P) + raw G Q := by
      apply raw_glue; intro x y _ W hW S hS h1 h2
      exact add_branch (p := u) (r := v) hcross hW hS h1 h2
    have hP := ih U (Finite.card_subtype_lt hr) _ hU u
    have hQ := ih (Uᶜ : Set A) (Finite.card_subtype_lt (x := p) (fun h => h hp)) _ hV v
    have hprep := raw_prepend G P (fits_inc _ _ _)
    have card : Nat.card U + Nat.card (Uᶜ : Set A) = Nat.card A := by
      rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.Set.sumCompl U)
    have : Nonempty U := ⟨u⟩
    have : Nonempty (Uᶜ : Set A) := ⟨v⟩
    have hcard : Nat.card A - 1 = 1 + (Nat.card U - 1) + (Nat.card (Uᶜ : Set A) - 1) := by
      have := Nat.card_pos (α := U); have := Nat.card_pos (α := (Uᶜ : Set A)); omega
    rw [hcard, add_mul, add_mul, one_mul]
    exact hg.trans (add_le_add (hprep.trans (Nat.add_le_add_left hP _)) hQ)

/-- Two actual copies on complementary prefixes would give the whole tree,
using only the given adjacency between their roots. -/
theorem cross_embeds {T : SimpleGraph A} {G : SimpleGraph V} {U : Set A}
    {p : U} {r : (Uᶜ : Set A)}
    (cross : ∀ u ∈ U, ∀ v ∉ U, T.Adj u v → u = p.val ∧ v = r.val)
    {x y : V} (hxy : G.Adj x y) {W : Finset V} (hW : W ⊆ ground x y)
    (hP : fits (T.induce U) G p x W) (hQ : fits (T.induce Uᶜ) G r y (ground x y \ W)) :
    T.IsContained G := by
  obtain ⟨f,hfp,hf⟩ := hP
  obtain ⟨g,hgr,hg⟩ := hQ
  have dis (u : U) (v : (Uᶜ : Set A)) : f u ≠ g v := by
    by_cases hu : u = p <;> by_cases hv : v = r
    · simpa [hu, hv, hfp, hgr] using hxy.ne
    · rw [hu,hfp]; exact (mem_ground.mp (mem_sdiff.mp (hg v hv)).1).1.symm
    · rw [hv,hgr]; exact (mem_ground.mp (hW (hf u hu))).2
    · exact fun he => (mem_sdiff.mp (hg v hv)).2 (he ▸ hf u hu)
  obtain ⟨F,_,_⟩ := glue_copy cross f g dis (by simpa [hfp,hgr] using hxy)
  exact ⟨F⟩

end PrefixES


/-! Exact Erdős–Sós bound obtained by applying the prefix estimate at a cut.
No theorem from `Submission.Spec` is imported or used. -/

namespace PrefixES
open SimpleGraph Finset
open scoped Classical

/-- Extremal form, strict-density threshold. -/
theorem extremal {A V : Type*} [Finite A] [Nontrivial A] [Fintype V]
    (T : SimpleGraph A) (hT : T.IsTree) (G : SimpleGraph V) (hn : ¬ T.IsContained G) :
    2 * G.edgeSet.ncard ≤ (Nat.card A - 2) * Fintype.card V := by
  classical
  let r : A := Classical.arbitrary A
  obtain ⟨z,hz⟩ := exists_ne r
  obtain ⟨p, hrp⟩ := (hT.connected r z).nonempty_neighborSet_left hz.symm
  obtain ⟨U, hp, hr, hU, hV, hcross⟩ := cut hT hrp
  let u : U := ⟨p,hp⟩
  let v : (Uᶜ : Set A) := ⟨r,hr⟩
  have hcoverage := no_cross G (fits (T.induce U) G u) (fits (T.induce Uᶜ) G v)
    (fun x y hxy W hW h1 h2 => hn (cross_embeds (p := u) (r := v) hcross hxy hW h1 h2))
  have h := hcoverage.trans (add_le_add (rooted_bound G U _ hU u) (rooted_bound G (Uᶜ : Set A) _ hV v))
  have : Nonempty U := ⟨u⟩
  have : Nonempty (Uᶜ : Set A) := ⟨v⟩
  have card : Nat.card U + Nat.card (Uᶜ : Set A) = Nat.card A := by
    rw [← Nat.card_sum]; exact Nat.card_congr (Equiv.Set.sumCompl U)
  have sub : Nat.card U - 1 + (Nat.card (Uᶜ : Set A) - 1) = Nat.card A - 2 := by
    have := Nat.card_pos (α := U); have := Nat.card_pos (α := (Uᶜ : Set A)); omega
  rw [← add_mul, sub, ← mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.factorial_pos _)

/-- The exact positive statement requested by `Submission.Spec`, with no use
of its admitted constant. The extremal theorem above gives slightly more
when `(k-1)n` is odd. -/
theorem erdos_548_verified (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : T.IsContained G := by
  classical
  by_cases hz : k = 0
  · subst k
    have : Subsingleton (Fin (0+1)) := ⟨fun a b => Fin.ext (by omega)⟩
    let x : Fin n := ⟨0,by omega⟩
    exact ⟨⟨⟨fun _ => x,fun h => (h.ne (Subsingleton.elim _ _)).elim⟩,
      fun _ _ _ => Subsingleton.elim _ _⟩⟩
  · have : Nontrivial (Fin (k+1)) :=
      ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,fun he => Nat.zero_ne_one (congrArg Fin.val he)⟩⟩
    by_contra hn
    have he := extremal T hT G hn
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at he
    have hk' : 1 ≤ k := by omega
    rw [show k + 1 - 2 = k - 1 by omega] at he
    have he' : 2 * (G.edgeSet.ncard : ℚ) ≤ ((k - 1 : ℕ) : ℚ) * n := by exact_mod_cast he
    rw [Nat.cast_sub hk', Nat.cast_one] at he'; linarith


end PrefixES
