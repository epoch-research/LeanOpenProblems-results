import Submission.Rich
import Submission.SelectSeed

/-! Full-graph rich-neighbor searches and their finite test family for terminal pools.
The search starts at the open neighborhood: every level-zero vertex has a genuine
edge back to the root. -/

namespace EG184.Pools
open Finset EG184Rich

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
/-- The neighbors of `x` lying in `S`. -/
noncomputable def nbr (S : Finset V) (x : V) : Finset V := S.filter (G.Adj x)

omit [Fintype V] in
@[simp] theorem mem_nbr {S : Finset V} {x y : V} : y ∈ nbr G S x ↔ y ∈ S ∧ G.Adj x y :=
  by classical exact mem_filter

/-- Singleton cuts supply the minimum degree needed at the start and end of a search. -/
theorem min_degree {s : ℕ} (hn : 2 ≤ Fintype.card V) (hc : CutExpands G univ s) (x : V) :
    s ≤ (nbr G univ x).card := by
  classical
  let S : Finset V := {x}
  have h := hc.partition S Sᶜ disjoint_compl_right (by simp)
  have hmin : min S.card Sᶜ.card = 1 := by simp [S,card_compl]; omega
  rw [hmin,Nat.mul_one] at h
  calc s ≤ (nbr G Sᶜ x).card := by simpa [S,cut,nbr] using h
       _ ≤ _ := card_le_card (filter_subset_filter _ (subset_univ _))

open scoped Classical in
/-- Vertices newly admitted by one rich-neighbor step. -/
noncomputable def fresh (r : ℕ) (S : Finset V) : Finset V :=
  Sᶜ.filter fun z => r ≤ (nbr G S z).card

open scoped Classical in
/-- Accumulated sets in the root-`x` search with threshold `r`. -/
noncomputable def layer (r : ℕ) (x : V) : ℕ → Finset V
  | 0 => nbr G univ x
  | i+1 => layer r x i ∪ fresh G r (layer r x i)

@[simp] theorem mem_layer_zero {r : ℕ} {x z : V} : z ∈ layer G r x 0 ↔ G.Adj x z := by
  simp [layer]

/-- Membership form independent of the choice of decidability instances. -/
theorem mem_layer_succ {r i : ℕ} {x z : V} : z ∈ layer G r x (i+1) ↔
    z ∈ layer G r x i ∨ r ≤ (nbr G (layer G r x i) z).card := by
  classical
  simp only [layer,mem_union,fresh,mem_filter,mem_compl]
  tauto

theorem layer_mono (r : ℕ) (x : V) : Monotone (layer G r x) :=
  by classical exact monotone_nat_of_le_succ fun _ => subset_union_left

omit [Fintype V] in
private theorem cut_upper (S T : Finset V) {a : ℕ} (h : ∀ x ∈ S, (nbr G T x).card ≤ a) :
    cut G S T ≤ S.card * a := calc
  _ ≤ ∑ _x ∈ S, a := sum_le_sum h
  _ = _ := by simp

open scoped Classical in
/-- Unless the next accumulated set is already everything, the newly admitted
vertices pay for a fixed increment in scaled size. -/
private theorem fresh_growth {s r : ℕ} (hc : CutExpands G univ s)
    (hd : ∀ x, s ≤ (nbr G univ x).card) (hr : 2*r ≤ s) (hscale : 4*Fintype.card V*r ≤ s^2)
    (S : Finset V) (hS : s ≤ S.card) (hnext : S ∪ fresh G r S ≠ univ) :
    s^2 ≤ 4*Fintype.card V*(fresh G r S).card := by
  let n := Fintype.card V
  let A := fresh G r S
  have hAS : A ⊆ Sᶜ := filter_subset ..
  have miss : ∃ z, z ∉ S ∪ A :=
    not_forall.mp (fun hall => hnext (eq_univ_iff_forall.mpr hall))
  obtain ⟨z,hz⟩ := miss
  have hzS : z ∈ Sᶜ := mem_compl.mpr (fun h => hz (mem_union_left _ h))
  have hzlt : (nbr G S z).card < r := lt_of_not_ge fun h => hz (mem_union_right _ (mem_filter.mpr ⟨hzS,h⟩))
  have hcount := card_sdiff_add_card_inter (nbr G univ z) S
  have hleft : nbr G univ z \ S ⊆ Sᶜ := fun _ hw => mem_compl.mpr (mem_sdiff.mp hw).2
  have hright : nbr G univ z ∩ S = nbr G S z := by ext w; simp [and_comm]
  rw [hright] at hcount
  have hdeg := hd z
  have hs' := card_le_card hleft
  have hmin : s ≤ 2 * min S.card Sᶜ.card := by omega
  have hcut := hc.partition S Sᶜ disjoint_compl_right (by simp)
  rw [cut_comm] at hcut
  let B := Sᶜ \ A
  have hpart : A ∪ B = Sᶜ := union_sdiff_of_subset hAS
  have hdecomp : cut G Sᶜ S = cut G A S + cut G B S :=
    hpart ▸ cut_union_left G A B S disjoint_sdiff_self_right
  have hA : cut G A S ≤ A.card*n := cut_upper G _ _ fun _ _ => card_le_univ _
  have hB : cut G B S ≤ n*r := calc
    _ ≤ B.card*r := cut_upper G _ _ fun w hw => le_of_lt (lt_of_not_ge fun h =>
      (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1,h⟩))
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_univ B)
  have hu : s * min S.card Sᶜ.card ≤ A.card*n + n*r := hcut.trans (hdecomp ▸ add_le_add hA hB)
  change 4*n*r ≤ s^2 at hscale
  change s^2 ≤ 4*n*A.card
  nlinarith only [Nat.mul_le_mul_left s hmin, hu, hscale]

/-- The rich search from any root fills the graph in `k` steps if `k*s² > 4*n²`.
In particular it cannot stall just short of the full vertex set. -/
theorem layer_full {s r k : ℕ} (hn : 2 ≤ Fintype.card V) (hc : CutExpands G univ s)
    (hr : 2*r ≤ s) (hscale : 4*Fintype.card V*r ≤ s^2) (hk : 4*(Fintype.card V)^2 < k*s^2)
    (x : V) : layer G r x k = univ := by
  classical
  let n := Fintype.card V
  let L := layer G r x
  have hd := min_degree G hn hc
  have hprog (i : ℕ) (hi : L i ≠ univ) : i*s^2 ≤ 4*n*(L i).card := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hprev : L i ≠ univ := fun hu => hi (by simp [L,layer,show layer G r x i = univ from hu])
      have hS := (hd x).trans (card_le_card (layer_mono G r x (Nat.zero_le i)))
      have grow := fresh_growth G hc hd hr hscale (L i) hS hi
      have hcard : (L (i+1)).card = (L i).card + (fresh G r (L i)).card :=
        card_union_of_disjoint (disjoint_compl_right.mono_right (filter_subset ..))
      rw [Nat.succ_mul,hcard,Nat.mul_add]
      exact add_le_add (ih hprev) grow
  by_contra h
  have bad := (hprog k h).trans (Nat.mul_le_mul_left (4*n) (card_le_univ _))
  change 4*n^2 < k*s^2 at hk
  nlinarith only [bad,hk]

open scoped Classical in
/-- At most one predecessor test per ordered pair: keep the *earliest* large
test for that pair. Use a full neighborhood if no such step exists. -/
noncomputable def predTest (r : ℕ) (x z : V) : Finset V :=
  if h : ∃ i, r ≤ (nbr G (layer G r x i) z).card then
    nbr G (layer G r x (Nat.find h)) z
  else nbr G univ z

open scoped Classical in
/-- All access and (earliest) rich-predecessor tests. -/
noncomputable def tests (r : ℕ) : Finset (Finset V) :=
  univ.image (nbr G univ) ∪ (univ : Finset (V × V)).image (fun p => predTest G r p.1 p.2)

theorem tests_card (r : ℕ) : (tests G r).card ≤ Fintype.card V + (Fintype.card V)^2 := by
  classical
  calc
    _ ≤ _ := card_union_le ..
    _ ≤ _ := add_le_add card_image_le card_image_le
    _ = _ := by simp [pow_two]

theorem tests_large {r : ℕ} (hd : ∀ z, r ≤ (nbr G univ z).card) :
    ∀ T ∈ tests G r, r ≤ T.card := by
  classical
  intro T hT
  rcases mem_union.mp hT with h|h
  · obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact hd z
  · obtain ⟨⟨x,z⟩,_,rfl⟩ := mem_image.mp h
    simp only [predTest]; split
    · rename_i hex
      exact Nat.find_spec hex
    · exact hd z

theorem nbr_mem_tests (r : ℕ) (z : V) : nbr G univ z ∈ tests G r := by
  classical
  exact mem_union_left _ (mem_image.mpr ⟨z,mem_univ _,rfl⟩)

theorem predTest_mem_tests (r : ℕ) (x z : V) : predTest G r x z ∈ tests G r := by
  classical
  exact mem_union_right _ (mem_image.mpr ⟨(x,z),mem_univ _,rfl⟩)

/-- Passing all tests controls every access neighborhood and every large predecessor set. -/
theorem tests_spec [DecidableEq V] {r q : ℕ} {U : Finset V} (hit : ∀ T ∈ tests G r, q ≤ (T ∩ U).card) :
    (∀ z, q ≤ (nbr G U z).card) ∧ ∀ x z i, r ≤ (nbr G (layer G r x i) z).card →
      q ≤ (nbr G (layer G r x i) z ∩ U).card := by
  classical
  constructor
  · intro z
    have he : nbr G univ z ∩ U = nbr G U z := by ext w; simp [and_comm]
    rw [← he]
    exact hit _ (nbr_mem_tests G r z)
  · intro x z i hrich
    have h := hit _ (predTest_mem_tests G r x z)
    have hex : ∃ j, r ≤ (nbr G (layer G r x j) z).card := ⟨i,hrich⟩
    rw [predTest,dif_pos hex] at h
    exact h.trans (card_le_card (inter_subset_inter_right (filter_subset_filter _
      (layer_mono G r x (Nat.find_min' hex hrich)))))

end EG184.Pools
