import FormalConjecturesUtil
import Submission.Term32.BSG

/-!
# Small difference sets force many collinear points
-/

namespace Erdos101.Additive

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def NatLineCap (r : ℕ) (A : Finset G) : Prop := ∀ (p v : G), v ≠ 0 → ∀ L : ℕ,
    ((range L).filter (fun j => p - j • v ∈ A)).card ≤ r

lemma NatLineCap.mono {r : ℕ} {A B : Finset G} (h : NatLineCap r B) (hs : A ⊆ B) :
    NatLineCap r A := by
  intro p v hv l
  exact (card_le_card (by intro j hj; exact mem_filter.mpr ⟨(mem_filter.mp hj).1, hs (mem_filter.mp hj).2⟩)).trans (h p v hv l)

private lemma card_pluennecke {A : Finset G} (ha : A.Nonempty) {K : ℕ}
    (hk : (A-A).card ≤ K*A.card) (u v : ℕ) :
    (u • A - v • A).card ≤ K^(u+v)*A.card := by
  have h : ((A-A).card / (A.card : ℚ≥0)) ≤ K := by
    apply (div_le_iff₀ (show (0 : ℚ≥0) < A.card by exact_mod_cast ha.card_pos)).2
    exact_mod_cast hk
  have hc := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub ha A u v
  have h' : ((A-A).card / (A.card : ℚ≥0))^(u+v)*A.card ≤ (K : ℚ≥0)^(u+v)*A.card := by gcongr
  exact_mod_cast hc.trans h'

private lemma exists_prog_in_diff {K L : ℕ} {A : Finset G} (hk0 : K ≥ 1)
    (hk : (A-A).card ≤ K*A.card) (hlarge : (K^L)^L < A.card) :
    ∃ v : G, v ≠ 0 ∧ ∀ i < L, i • v ∈ A - A := by
  classical
  have ha0 : 0 < A.card := by omega
  let B : Finset (Fin L → G) := Fintype.piFinset fun (i : Fin L) => (i.val+1) • A
  let C : Finset (Fin L → G) := Fintype.piFinset fun _ : Fin L => A
  have hB : B.card ≤ (K^L * A.card)^L := by
    dsimp [B]
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ _i : Fin L, (K^L*A.card) := by
        gcongr with i
        have h := card_pluennecke (card_pos.mp ha0) hk (i.val+1) 0
        simp only [zero_nsmul, sub_zero, add_zero] at h
        exact h.trans (by gcongr; exact i.isLt)
      _ = _ := by simp
  have hC : C.card = A.card^L := Fintype.card_piFinset_const _ _
  let f (e : G × (Fin L → G)) : Fin L → G := fun i => e.2 i + i.val • e.1
  have hf : Set.MapsTo f (↑(A ×ˢ C)) (↑B) := by
    rintro ⟨a,c⟩ h
    obtain ⟨ha,hc⟩ := Finset.mem_product.mp h
    apply Fintype.mem_piFinset.mpr
    intro i
    dsimp [f]
    rw [succ_nsmul,add_comm (i.val • A) A]
    exact add_mem_add (Fintype.mem_piFinset.mp hc i) (nsmul_mem_nsmul ha)
  have hlt : B.card < (A ×ˢ C).card := by
    rw [card_product, hC]
    apply lt_of_le_of_lt hB
    rw [mul_pow]
    exact Nat.mul_lt_mul_of_pos_right hlarge (pow_pos ha0 L)
  obtain ⟨⟨a,c⟩, hac, ⟨b,d⟩, hbd, hne, hfd⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt hf
  have hc := Fintype.mem_piFinset.mp (Finset.mem_product.mp hac).2
  have hd := Fintype.mem_piFinset.mp (Finset.mem_product.mp hbd).2
  have he (i : Fin L) : c i + i.val • a = d i + i.val • b := congrFun hfd i
  refine ⟨a - b, sub_ne_zero.mpr ?_, ?_⟩
  · rintro rfl
    exact hne (Prod.ext rfl (funext fun i => add_right_cancel (he i)))
  · intro i hi
    let j : Fin L := ⟨i,hi⟩
    have h' := he j
    change c j + i • a = d j + i • b at h'
    have hv : i • (a - b) = d j - c j := by rw [nsmul_sub, sub_eq_sub_iff_add_eq_add, add_comm (i • a) (c j)]; exact h'
    rw [hv]
    exact sub_mem_sub (hd j) (hc j)

lemma card_le_of_natLineCap_small_diff {A : Finset G} {r K : ℕ} (hk0 : 1 ≤ K)
    (hcap : NatLineCap r A) (hk : (A-A).card ≤ K*A.card) :
    let L := K^3*r+1
    A.card ≤ (K^L)^L := by
  dsimp only
  let L := K^3*r+1
  change A.card ≤ (K^L)^L
  by_contra! h
  have ha0 : 0 < A.card := by omega
  obtain ⟨v, hv, hp⟩ := exists_prog_in_diff hk0 hk h
  let D := 2 • A - A
  let f := fun (e : G × ℕ) => e.1 + e.2 • v
  have hf (e) (he : e ∈ A ×ˢ range L) : f e ∈ D := by
    obtain ⟨ha,hi⟩ := mem_product.mp he
    obtain ⟨b,hb,c,hc,heq⟩ := mem_sub.mp (hp e.2 (mem_range.mp hi))
    dsimp [D,f]; rw [← heq, ← add_sub_assoc, two_nsmul]
    exact sub_mem_sub (add_mem_add ha hb) hc
  have hlt : D.card*r < (A ×ˢ range L).card := by
    rw [card_product,card_range]
    have hD : D.card ≤ K^3 * A.card := by simpa [D] using card_pluennecke (card_pos.mp ha0) hk 2 1
    calc _ ≤ (K^3 * A.card) * r := by gcongr
         _ = A.card*(K^3*r) := by ring
         _ < _ := Nat.mul_lt_mul_of_pos_left (lt_add_one _) ha0
  obtain ⟨p,_,hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hlt
  suffices (filter (fun e => f e = p) (A ×ˢ range L)).card ≤ ((range L).filter fun j => p - j • v ∈ A).card by
    exact (not_lt_of_ge (this.trans (hcap p v hv L))) hc
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨a,i⟩ hi
    obtain ⟨hg,hf'⟩ := mem_filter.mp hi
    obtain ⟨ha,hr⟩ := mem_product.mp hg
    change a+i • v=p at hf'
    exact mem_filter.mpr ⟨hr,by simpa [← hf'] using ha⟩
  · rintro ⟨a,i⟩ hi ⟨b,j⟩ hj h'
    dsimp at h'; subst j
    have ha := (mem_filter.mp hi).2
    have hb := (mem_filter.mp hj).2
    exact Prod.ext (add_right_cancel (show a + i • v = b + i • v from ha.trans hb.symm)) rfl

lemma bound_of_dense_sums {n K r : ℕ} (A B C : Finset G) (hn : 0 < n) (hK : 0 < K)
    (hA : A.card ≤ n) (hB : B.card ≤ n) (hC : C.card ≤ n) (hcap : NatLineCap r A)
    (hE : n^2 ≤ K*∑ b ∈ B, (A.filter fun a => a+b ∈ C).card) :
    let D := 16*K^2*(256*K^3)^2
    let L := D^3*r+1
    n ≤ 4*K*(D^L)^L := by
  obtain ⟨U,hu,hU,hD⟩ := subset_small_diff_of_dense_sum A B C hn hK hA hB hC hE
  have hD0 : 0 < 16*K^2*(256*K^3)^2 := by positivity
  exact hU.trans (Nat.mul_le_mul_left _ (card_le_of_natLineCap_small_diff hD0 (hcap.mono hu) hD))

lemma natLineCap_of_collinear [Module ℝ G] {A : Finset G} {r : ℕ}
    (h : ∀ B ⊆ A, Collinear ℝ (↑B : Set G) → B.card ≤ r) : NatLineCap r A := by
  classical
  intro p v hv L
  let I := (range L).filter fun j => p - j • v ∈ A
  let f (j : ℕ) := p - j • v
  have hi : Function.Injective f := by
    intro i j hij
    have hs : i • v = j • v := sub_right_inj.mp hij
    have hr : (i : ℝ) • v = (j : ℝ) • v := by simpa only [Nat.cast_smul_eq_nsmul] using hs
    exact_mod_cast (smul_left_injective ℝ hv) hr
  have hb : I.image f ⊆ A := by rintro _ hz; obtain ⟨i,hi,rfl⟩ := mem_image.mp hz; exact (mem_filter.mp hi).2
  have hc : Collinear ℝ (↑(I.image f) : Set G) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p,v,?_⟩
    intro _ hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact ⟨-(i : ℝ),by simp [f, vadd_eq_add, sub_eq_add_neg, add_comm, Nat.cast_smul_eq_nsmul]⟩
  simpa [I, Finset.card_image_of_injective _ hi] using h (I.image f) hb hc

open EuclideanGeometry

lemma natLineCap_of_nonCollinearFor {A : Finset ℝ²} {r : ℕ}
    (h : NonCollinearFor (r+1) (A : Set ℝ²)) : NatLineCap r A := by
  apply natLineCap_of_collinear
  intro B hb hc
  by_contra! hb'
  obtain ⟨T,hT,hcT⟩ := exists_subset_card_eq hb'
  exact h (T : Set ℝ²) (show (T : Set ℝ²) ⊆ A from (hT.trans hb : T ⊆ A)) (finite_toSet _) (by simpa) (hc.subset (by exact_mod_cast hT))

end Erdos101.Additive
