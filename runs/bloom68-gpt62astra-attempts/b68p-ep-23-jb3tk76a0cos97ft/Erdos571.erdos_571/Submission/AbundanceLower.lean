import Submission.AbundanceCopies

/-! # Greedy lower count in a prescribed orientation

Delete a leaf other than a specified starting vertex. Every smaller oriented
row extends by any unused neighbour of the parent. We keep the starting
label in an arbitrary allowed set; no regularity is needed for this step.
-/
namespace E571.Abundance
open Finset SimpleGraph
noncomputable section

variable {A : Type*} {n d K : ℕ} {T : SimpleGraph A} {H : Host n} {c : A → Bool}

/-- Host vertices on the prescribed side. -/
def part (H : Host n) (s : Bool) : Finset (Fin n) := univ.filter fun v => H.side v = s

@[simp] lemma mem_part {s : Bool} {v : Fin n} : v ∈ part H s ↔ H.side v = s := by simp [part]

/-- The lower degree bound must be positive to guarantee *either* prescribed
part is large (for instance when the template has no edges). -/
theorem card_part (reg : H.Regular d K) (hd : 0 < d) (s : Bool) : n ≤ (K+1) * #(part H s) := by
  classical
  let S := part H s
  have bip : H.G.IsBipartiteWith (S : Set _) (↑Sᶜ : Set _) := by
    refine ⟨Set.disjoint_left.mpr (fun _ hv hn => (mem_compl.mp hn) hv), ?_⟩
    intro u v huv
    change (u ∈ S ∧ v ∈ Sᶜ) ∨ (u ∈ Sᶜ ∧ v ∈ S)
    by_cases hu : H.side u = s
    · exact Or.inl ⟨mem_part.mpr hu, mem_compl.mpr fun h => H.apart huv (hu.trans (mem_part.mp h).symm)⟩
    · have hv : H.side v = s := (show ∀ x y z : Bool, x ≠ y → x ≠ z → y = z by decide) _ _ _ (H.apart huv) hu
      exact Or.inr ⟨mem_compl.mpr (fun h => hu (mem_part.mp h)),mem_part.mpr hv⟩
  have bal := isBipartiteWith_sum_degrees_eq bip
  have lo := sum_le_sum (s := Sᶜ) (fun v _ => (reg v).1)
  have hi := sum_le_sum (s := S) (fun v _ => (reg v).2)
  have h := lo.trans (bal.ge.trans hi)
  simp only [sum_const, smul_eq_mul, ← Nat.mul_assoc] at h
  have le := Nat.le_of_mul_le_mul_right h hd
  have total := card_compl_add_card S
  rw [Fintype.card_fin] at total
  change n ≤ (K+1)*#S; rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm]; omega

open scoped Classical in
/-- Oriented rows with a specified starting role taking values in `X`. -/
def pinnedCopies [Fintype A] (T : SimpleGraph A) (H : Host n) (c : A → Bool) (a : A)
    (X : Finset (Fin n)) := (copies T H c).filter fun f => f a ∈ X

@[simp] lemma mem_pinnedCopies [Fintype A] {a : A} {X : Finset (Fin n)} {f : A → Fin n} :
    f ∈ pinnedCopies T H c a X ↔ IsCopy T H c f ∧ f a ∈ X := by classical simp [pinnedCopies]

private abbrev Rest (l : A) := ↥({l}ᶜ : Set A)

open scoped Classical in
private def graft (l : A) (g : Rest l → Fin n) (z : Fin n) (v : A) := if h : v = l then z else g ⟨v,h⟩

private lemma graft_leaf (l : A) (g : Rest l → Fin n) (z : Fin n) : graft l g z l = z := by simp [graft]
private lemma graft_old (l : A) (g : Rest l → Fin n) (z : Fin n) (v : Rest l) : graft l g z v = g v :=
  dif_neg v.property

private lemma graft_copy [Fintype A] (col : Proper T c) (l : A) (p : Rest l) (lp : T.Adj l p)
    (unique : ∀ x, T.Adj l x → x = p.val) (g : Rest l → Fin n)
    (hg : IsCopy (T.induce {l}ᶜ) H (c ∘ Subtype.val) g) {z : Fin n}
    (edge : H.G.Adj (g p) z) (fresh : ∀ v, g v ≠ z) : IsCopy T H c (graft l g z) := by
  classical
  have atNew {y : A} (hy : T.Adj l y) : H.G.Adj z (graft l g z y) := by
    rw [unique y hy, graft_old]; exact edge.symm
  refine ⟨?_, ?_, ?_⟩
  · intro x y eqn
    by_cases hx : x = l
    · subst x; by_contra h
      have hy : y ≠ l := Ne.symm h
      exact fresh ⟨y,hy⟩ (by simpa [graft, hy] using eqn.symm)
    · by_cases hy : y = l
      · subst y; exact (fresh ⟨x,hx⟩ (by simpa [graft,hx] using eqn)).elim
      · exact congrArg Subtype.val (hg.inj (show g ⟨x,hx⟩ = g ⟨y,hy⟩ by simpa [graft,hx,hy] using eqn))
  · intro x y hxy
    by_cases hx : x = l
    · subst x; rw [graft_leaf]; exact atNew hxy
    by_cases hy : y = l
    · subst y; rw [graft_leaf]; exact (atNew hxy.symm).symm
    simpa only [graft,dif_neg hx,dif_neg hy] using hg.adj (a := ⟨x,hx⟩) (b := ⟨y,hy⟩) hxy
  · intro v; by_cases hv : v = l
    · subst v; rw [graft_leaf]
      have he := H.apart edge
      rw [hg.side] at he
      exact (show ∀ x y z : Bool, x ≠ y → z ≠ x → y = z by decide) _ _ _ he (col lp)
    · simpa [graft,hv] using hg.side ⟨v,hv⟩

open scoped Classical in
private lemma card_graft [Fintype A] (col : Proper T c) (deg : ∀ v, d ≤ H.G.degree v)
    (l : A) (leaf : T.degree l = 1) (a : Rest l) (X : Finset (Fin n)) :
    (d - Fintype.card (Rest l)) * #(pinnedCopies (T.induce {l}ᶜ) H (c ∘ Subtype.val) a X) ≤
      #(pinnedCopies T H c a.val X) := by
  classical
  obtain ⟨u,hu,unique⟩ := degree_eq_one_iff_existsUnique_adj.mp leaf
  let p : Rest l := ⟨u,hu.ne.symm⟩
  let old (f : A → Fin n) := f ∘ (Subtype.val : Rest l → A)
  apply mul_card_image_le_card_of_maps_to (f := old)
  · intro f hf; obtain ⟨hf,hx⟩ := mem_pinnedCopies.mp hf
    exact mem_pinnedCopies.mpr ⟨hf.restrict (.induce T {l}ᶜ), hx⟩
  intro g hg
  obtain ⟨hg,hx⟩ := mem_pinnedCopies.mp hg
  let C := H.G.neighborFinset (g p) \ univ.image g
  have size : d - Fintype.card (Rest l) ≤ #C := by
    have h := le_card_sdiff (univ.image g) (H.G.neighborFinset (g p))
    rw [card_neighborFinset_eq_degree,card_image_of_injective _ hg.inj,card_univ] at h
    exact (Nat.sub_le_sub_right (deg _) _).trans h
  apply size.trans
  apply card_le_card_of_injOn (graft l g)
  · intro z hz; obtain ⟨hadj,hfresh⟩ := mem_sdiff.mp hz
    have copy := graft_copy col l p hu unique g hg ((H.G.mem_neighborFinset ..).mp hadj)
      (fun v h => hfresh (mem_image.mpr ⟨v,mem_univ _,h⟩))
    exact mem_filter.mpr ⟨mem_pinnedCopies.mpr ⟨copy, by simpa only [graft_old] using hx⟩,
      funext (graft_old l g z)⟩
  · intro z _ w _ eqn; simpa only [graft_leaf] using congrFun eqn l

open scoped Classical in
/-- Starting at any one role on an allowed set of the correct side, each new
leaf has at least `d-e` choices. This includes one-vertex trees and `d < e`. -/
theorem greedy_pinned {A : Type*} [Fintype A] {T : SimpleGraph A} {c : A → Bool} (hT : T.IsTree) (col : Proper T c) (deg : ∀ v, d ≤ H.G.degree v)
    (a : A) (X : Finset (Fin n)) (side : ∀ z ∈ X, H.side z = c a) :
    #X * (d-T.edgeFinset.card)^T.edgeFinset.card ≤ #(pinnedCopies T H c a X) := by
  classical
  have order := hT.card_edgeFinset
  by_cases single : Fintype.card A ≤ 1
  · have := Fintype.card_le_one_iff_subsingleton.mp single
    have e : T.edgeFinset.card = 0 := by omega
    simp only [e,pow_zero,mul_one]
    apply card_le_card_of_injOn (fun z (_ : A) => z)
    · intro z hz; refine mem_pinnedCopies.mpr ⟨⟨fun _ _ _ => Subsingleton.elim .., ?_, ?_⟩,hz⟩
      · intro v w hv; exact (hv.ne (Subsingleton.elim ..)).elim
      · intro v; simpa only [Subsingleton.elim v a] using side z hz
    · intro z _ w _ h; exact congrFun h a
  · have := Fintype.one_lt_card_iff_nontrivial.mp (Nat.lt_of_not_ge single)
    obtain ⟨u,v,ne,hu,hv⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨l,ha,leaf⟩ : ∃ l, a ≠ l ∧ T.degree l = 1 := by
      by_cases q : a = u
      · exact ⟨v,q ▸ ne,hv⟩
      · exact ⟨u,q,hu⟩
    let T' := T.induce ({l}ᶜ : Set A)
    have hT' : T'.IsTree := ⟨hT.connected.induce_compl_singleton_of_degree_eq_one leaf, hT.isAcyclic.induce _⟩
    have n' : Fintype.card (Rest l) = Fintype.card A - 1 := by
      rw [Fintype.card_compl_set, @Fintype.card_unique ({l} : Set A)]
    have order' : T'.edgeFinset.card + 1 = Fintype.card (Rest l) := hT'.card_edgeFinset
    have step : T'.edgeFinset.card + 1 = T.edgeFinset.card := by omega
    let a' : Rest l := ⟨a,ha⟩
    have ih := greedy_pinned hT' (c := c ∘ Subtype.val) (fun {_ _} h => col h) deg a' X side
    have hbase : d-T.edgeFinset.card ≤ d-T'.edgeFinset.card := Nat.sub_le_sub_left (by omega) _
    calc
      #X * (d-T.edgeFinset.card)^T.edgeFinset.card = (d-T.edgeFinset.card) * (#X * (d-T.edgeFinset.card)^T'.edgeFinset.card) := by
        conv_lhs => arg 2; rw [← step, pow_succ]; rw [step]
        ring
      _ ≤ (d-T.edgeFinset.card) * #(pinnedCopies T' H (c ∘ Subtype.val) a' X) :=
        Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)).trans ih)
      _ ≤ _ := by
        have eqn : Fintype.card (Rest l) = T.edgeFinset.card := by omega
        simpa only [eqn] using card_graft col deg l leaf a' X
termination_by Fintype.card A
decreasing_by
  change Fintype.card (Rest l) < Fintype.card A
  rw [n']; omega

open scoped Classical in
/-- Division-free oriented lower bound `#copies ≥ n (d-e)^e / (K+1)`. -/
theorem card_oriented_tree [Fintype A] (hT : T.IsTree) (col : Proper T c) (reg : H.Regular d K) (hd : 0 < d) :
    n * (d-T.edgeFinset.card)^T.edgeFinset.card ≤ (K+1) * #(copies T H c) := by
  let a := hT.connected.nonempty.some
  have h := greedy_pinned hT col (fun v => (reg v).1) a (part H (c a)) (fun _ => mem_part.mp)
  have h' := h.trans (card_filter_le ..)
  calc
    _ ≤ ((K+1) * #(part H (c a))) * _ := Nat.mul_le_mul_right _ (card_part reg hd _)
    _ = _ := Nat.mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left _ h'

end
end E571.Abundance
