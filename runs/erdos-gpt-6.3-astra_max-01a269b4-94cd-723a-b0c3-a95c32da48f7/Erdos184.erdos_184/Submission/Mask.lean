import Submission.Sparse
import Submission.Sampling
import Submission.Scale

/-!
## The sparse edge reserve

On `≤ q^400` vertices we can sample edges with probability `1/q` and
simultaneously keep many edges at each of the specified high degree vertices
and avoid all copies of `K_{1000,1000}`. In particular, no matter which of
these edges we later **use**, we can cheaply dispose of the **unused** edges.
-/

namespace EG
open Finset
variable {V : Type*} [DecidableEq V] {U X : Finset V} {G : ES V} {q : ℕ}

lemma On.sub_of_rect {A B : Finset V} (g : On G U) (ha : A.Nonempty) (hb : B.Nonempty)
    (h : rect A B ⊆ G) : A ⊆ U ∧ B ⊆ U ∧ Disjoint A B := by
  obtain ⟨a,hx⟩ := ha
  obtain ⟨b,hy⟩ := hb
  exact ⟨fun _ hx => g.left (h (mem_rect.mpr (.inl ⟨hx,hy⟩))),
    fun _ hy => g.right (h (mem_rect.mpr (.inl ⟨hx,hy⟩))),
    disjoint_left.mpr fun _ hx hy => g.ne (h (mem_rect.mpr (.inl ⟨hx,hy⟩))) rfl⟩

lemma stars_inter (G F : ES V) (h : F ⊆ G) (x : V) : star G x ∩ F = star F x := by
  ext e
  simp only [mem_inter, mem_star]
  exact ⟨fun ⟨⟨_,a⟩,b⟩ => ⟨b,a⟩, fun ⟨b,a⟩ => ⟨⟨h b,a⟩,b⟩⟩

set_option exponentiation.threshold 1024 in
lemma mask {r : ℕ} (hbig : 800 < r) (hq : 4 ≤ q) (hp : q^800 ≤ 2^q) (hu : U.card ≤ q^400)
    (g : On G U) (hx : X ⊆ U) (hd : ∀ x ∈ X, q^398 ≤ deg G x) :
    ∃ R ⊆ G, Free r R ∧ ∀ x ∈ X, q^396 ≤ deg R x := by
  have hr0 : 0 < r := by omega
  have hq' : 0 < q := by omega
  let T := U.powersetCard r
  let J := (T ×ˢ T).filter (fun p => Disjoint p.1 p.2)
  have hI : 4 * X.card * q^396 ≤ 2^q := by
    calc
      _ ≤ 4 * q^400 * q^396 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((card_le_card hx).trans hu))
      _ = 4 * q^(400+396) := by rw [Nat.mul_assoc, Nat.pow_add]
      _ ≤ q^800 := pow_pad hq' hq (by decide)
      _ ≤ _ := hp
  have hT : T.card ≤ q^(400*r) := by
    rw [Nat.pow_mul, card_powersetCard]
    exact (Nat.choose_le_pow _ r).trans (Nat.pow_le_pow_left hu r)
  have hJ : 4 * J.card ≤ q^(r*r) := by
    have h := card_le_card (show J ⊆ T ×ˢ T from filter_subset ..)
    rw [card_product] at h
    refine (Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul hT hT))).trans ?_
    rw [← Nat.pow_add]
    exact pow_pad (a := 400*r + 400*r) (b := r*r) hq' hq
      (by have := Nat.mul_lt_mul_of_pos_right hbig hr0; omega)
  have hB : ∀ j ∈ J, r*r ≤ (rect j.1 j.2).card := by
    intro j hj
    obtain ⟨h,d⟩ := mem_filter.mp hj
    obtain ⟨ha,hb⟩ := mem_product.mp h
    rw [card_rect d, (mem_powersetCard.mp ha).2, (mem_powersetCard.mp hb).2]
  obtain ⟨R,hs,_,hr,ht⟩ := sample G X (star G) J (fun j => rect j.1 j.2)
    q (q^396) (r*r) (by omega) hI hJ (fun _ _ => star_sub ..) (by
      intro x hx; rw [card_star, ← Nat.pow_add]; exact hd x hx) hB
  refine ⟨R,hs,?_,?_⟩
  · intro A B ha hb h
    have wa : A.Nonempty := card_pos.mp (ha.symm ▸ (hr0))
    have wb : B.Nonempty := card_pos.mp (hb.symm ▸ (hr0))
    obtain ⟨a,b,d⟩ := g.sub_of_rect wa wb (h.trans hs)
    exact ht (A,B) (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨a,ha⟩,mem_powersetCard.mpr ⟨b,hb⟩⟩,d⟩) h
  · intro x hx
    simpa only [stars_inter _ _ hs, card_star] using hr x hx
end EG
