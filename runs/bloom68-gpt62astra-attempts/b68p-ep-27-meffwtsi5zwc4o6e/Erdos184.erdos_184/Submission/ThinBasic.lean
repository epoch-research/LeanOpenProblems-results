import Submission.Core
import Submission.Division

/-! Finite edge accounts used for thinning. -/
namespace EG.Thin
open SimpleGraph

lemma ends {S : VS} {E : ES} (h : Valid S E) {e} (he : e ∈ E) : e.toFinset ⊆ S :=
  Finset.biUnion_subset.mp h.1 e he

lemma validSub {S : VS} {E F : ES} (h : Valid S E) (hf : F ⊆ E) : Valid S F :=
  ⟨Finset.biUnion_subset.mpr fun _ he ↦ ends h (hf he), fun _ he ↦ h.2 _ (hf he)⟩

def onV (E : ES) (T : VS) : ES := E.filter fun e ↦ e.toFinset ⊆ T

def atV (E : ES) (T : VS) : ES := E.filter fun e ↦ ∃ x ∈ T, x ∈ e

def nb (E : ES) (x : ℕ) (T : VS) : VS := T.filter fun y ↦ s(x,y) ∈ E

lemma onV_sub (E : ES) (T : VS) : onV E T ⊆ E := Finset.filter_subset _ _
lemma onV_valid {S : VS} {E : ES} (h : Valid S E) (T : VS) : Valid T (onV E T) :=
  ⟨Finset.biUnion_subset.mpr fun _ he ↦ (Finset.mem_filter.mp he).2,
    fun _ he ↦ h.2 _ ((onV_sub ..) he)⟩

lemma card_edges {S : VS} {E : ES} (h : Valid S E) : E.card ≤ S.card * S.card := by
  have hsub : E ⊆ S.sym2 := fun e he ↦ Finset.mem_sym2_iff.mpr fun _ hx ↦
    ends h he (Sym2.mem_toFinset.mpr hx)
  apply (Finset.card_le_card hsub).trans
  rw [Finset.sym2_eq_image, ← Finset.card_product]; exact Finset.card_image_le

lemma star_eq {S : VS} {E : ES} (h : Valid S E) (x : ℕ) :
    E.filter (x ∈ ·) = (nb E x S).image (fun y ↦ s(x,y)) := by
  ext e; induction e using Sym2.inductionOn with | hf a b =>
    simp only [Finset.mem_filter, Finset.mem_image, nb, Sym2.mem_iff]
    constructor
    · rintro ⟨he, rfl | rfl⟩
      · exact ⟨b, ⟨ends h he (by simp), he⟩, rfl⟩
      · exact ⟨a, ⟨ends h he (by simp), Sym2.eq_swap ▸ he⟩, Sym2.eq_swap⟩
    · rintro ⟨y, ⟨_, he⟩, hh⟩
      exact ⟨hh ▸ he, Sym2.mem_iff.mp (hh ▸ Sym2.mem_mk_left x y)⟩

lemma deg_le {S : VS} {E : ES} (h : Valid S E) (x : ℕ) : deg E x ≤ S.card := by
  rw [deg, star_eq h]; exact Finset.card_image_le.trans (Finset.card_filter_le ..)

lemma degree_sum (S : VS) (E : ES) : ∑ x ∈ S, deg E x ≤ 2 * E.card := by
  classical
  let r := fun (x : ℕ) (e : Sym2 ℕ) ↦ x ∈ e
  have hh := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r (s := S) (t := E)
  change (∑ x ∈ S, (E.bipartiteAbove r x).card) ≤ _
  rw [hh, Nat.mul_comm]; apply le_trans (Finset.sum_le_sum (g := fun _ ↦ 2) ?_) (by simp)
  intro e he
  have hh : S.bipartiteBelow r e ⊆ e.toFinset := fun _ hx ↦
    Sym2.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  apply (Finset.card_le_card hh).trans
  induction e using Sym2.inductionOn with | hf a b =>
    rw [Sym2.toFinset_mk_eq]; exact (Finset.card_insert_le ..).trans (by simp)

lemma deg_add {E F : ES} (hd : Disjoint E F) (x : ℕ) :
    deg (E ∪ F) x = deg E x + deg F x := by
  simp only [deg, Finset.filter_union]
  apply Finset.card_union_of_disjoint
  exact hd.mono (Finset.filter_subset ..) (Finset.filter_subset ..)

lemma card_atV_le (E : ES) (T : VS) : (atV E T).card ≤ ∑ x ∈ T, deg E x := by
  have hsub : atV E T ⊆ T.biUnion (fun x ↦ E.filter (x ∈ ·)) := by
    intro e he; obtain ⟨he, x, hx, hxe⟩ := Finset.mem_filter.mp he
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨he, hxe⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

lemma card_atV {S : VS} {E : ES} (h : Valid S E) (T : VS) : (atV E T).card ≤ T.card * S.card :=
  (card_atV_le ..).trans (by simpa using Finset.sum_le_sum (s := T) (fun x _ ↦ deg_le h x))

lemma atV_union (E F : ES) (T : VS) : atV (E ∪ F) T = atV E T ∪ atV F T := Finset.filter_union ..

lemma deg_pos {C : ES} {x : ℕ} (hx : x ∈ verts C) : 0 < deg C x := by
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, Sym2.mem_toFinset.mp hxe⟩⟩

lemma coeff_pow {b k j c : ℕ} (hb : 1 ≤ b) (hc : c ≤ b) (hj : k < j) : c * b^k ≤ b^j := by
  calc c*b^k ≤ b*b^k := Nat.mul_le_mul_right _ hc
       _ = b^(k+1) := by rw [pow_succ, Nat.mul_comm]
       _ ≤ _ := Nat.pow_le_pow_right hb hj

/-- Only maximum order, validity, edge partition and summed order from the
checked division are used here. At cutoff `8t` the summed order is at most `2n`. -/
lemma bags {S : VS} {E : ES} {t : ℕ} (hv : Valid S E) (hc : NoLongCycle E t) (ht : 3 ≤ t) :
    ∃ bs, BagDivision S E (8*t) bs ∧ bagOrder bs ≤ 2*S.card := by
  obtain ⟨bs, extra, db, eqn, _, bd⟩ := bag_division hv hc ht (le_refl (8*t))
  have he : extra * (8*t) ≤ S.card * (8*t) := bd.trans_eq (by ac_rfl)
  have := Nat.le_of_mul_le_mul_right he (by omega); exact ⟨bs, db, by omega⟩

lemma card_bagEdges (bs : List Bag) (u : ℕ)
    (hv : ∀ d ∈ bs, Valid d.1 d.2) (hu : ∀ d ∈ bs, d.1.card ≤ u) :
    (bagEdges bs).card ≤ bagOrder bs * u := by
  induction bs with
  | nil => simp [bagEdges, bagOrder]
  | cons d bs ih =>
    have he : bagEdges (d :: bs) = d.2 ∪ bagEdges bs := by simp [bagEdges]
    rw [he, bagOrder_cons, Nat.add_mul]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add
      ((card_edges (hv d (by simp))).trans (Nat.mul_le_mul_left _ (hu d (by simp))))
      (ih (fun a ha ↦ hv a (by simp [ha])) (fun a ha ↦ hu a (by simp [ha]))))

lemma short_sparse {S : VS} {E : ES} {t : ℕ} (hv : Valid S E) (hc : NoLongCycle E t) (ht : 3 ≤ t) :
    E.card ≤ S.card * (16*t) := by
  obtain ⟨bs, db, hb⟩ := bags hv hc ht
  rw [← db.edge_cover]
  exact (card_bagEdges bs _ db.valid db.small).trans
    ((Nat.mul_le_mul_right _ hb).trans_eq (by ring))

end EG.Thin
