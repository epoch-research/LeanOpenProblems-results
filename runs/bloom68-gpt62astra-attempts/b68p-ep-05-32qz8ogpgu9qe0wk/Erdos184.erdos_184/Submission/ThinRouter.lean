import Submission.ThinClose
import Submission.ThinLayers
import Submission.ThinPool

/-! A reservoir in a dense-cut part. Descend strictly in the layers for the
first terminal. Avoid heavy vertices and previously spent edges at each step.
Both *terminals* are fresh by endpoint disjointness. -/
namespace EG184.Thin
open Finset Kernel

private lemma layer_pool {E : ES} {A : Block} {s : ℕ} (hs : 16 ≤ s) (hn : s^99 < A.card)
    (hu : A.card ≤ s^100) (hA : verts E ⊆ A) (hd : DenseCuts E A s) :
    ∃ U ⊆ A, U.card*s ≤ A.card ∧ (∀ y ∈ A, s^70 ≤ (nb E y ∩ U).card) ∧
      ∀ x ∈ A, ∀ z ∈ A, ∀ i ≤ s^5, let C := nb E z ∩ ball E A (s^95) x i
        s^95 ≤ C.card → s^70 ≤ (C ∩ U).card := by
  classical
  let I := (A ×ˢ A) ×ˢ range (s^5+1)
  let P (u : (ℕ × ℕ) × ℕ) := nb E u.1.2 ∩ ball E A (s^95) u.1.1 u.2
  let J := A.image (nb E) ∪ I.image P
  have hp : 0 < s := by omega
  have h5 := Nat.pow_pos hp (n := 5)
  have h₂ : A.card ≤ s^205 := hu.trans (Nat.pow_le_pow_right hp (by decide))
  have hsm : J.card ≤ s^210 := calc
    _ ≤ A.card+I.card := (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
    _ = A.card+(A.card*A.card)*(s^5+1) := by simp [I]
    _ ≤ s^205+(s^100*s^100)*(2*s^5) := Nat.add_le_add h₂ (Nat.mul_le_mul (Nat.mul_le_mul hu hu) (by omega))
    _ = 3*s^205 := by ring
    _ ≤ s*s^205 := Nat.mul_le_mul_right _ (by omega)
    _ = s^206 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hp (by decide)
  let K := J.filter fun C => s^95 ≤ C.card
  have hCA {C} (hC : C ∈ J) : C ⊆ A := by
    rcases mem_union.mp hC with h | h
    · obtain ⟨z,_,rfl⟩ := mem_image.mp h; exact (filter_subset ..).trans hA
    · obtain ⟨u,_,rfl⟩ := mem_image.mp h; exact inter_subset_left.trans ((filter_subset ..).trans hA)
  have hh : s^95 ≤ A.card := (Nat.pow_le_pow_right hp (by decide : 95 ≤ 99)).trans hn.le
  obtain ⟨U,hU,hsize,hgood⟩ := pool (J := K) hs hh ((card_filter_le ..).trans hsm)
    (fun C hC => ⟨hCA (mem_filter.mp hC).1,(mem_filter.mp hC).2⟩)
  refine ⟨U,hU,hsize,?_,?_⟩
  · intro y hy; exact hgood _ (mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ hy),
      (Nat.pow_le_pow_right hp (by decide : 95 ≤ 98)).trans (large_nb hs hn hd hy)⟩)
  · intro x hx z hz i hi C hC; apply hgood; exact mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr
      ⟨((x,z),i),mem_product.mpr ⟨mem_product.mpr ⟨hx,hz⟩,mem_range.mpr (by omega)⟩,rfl⟩),hC⟩

/-- A short connector always survives deletion of `|A| * s^6` edges, provided
its two terminal stars have not been used. -/
theorem dense_router {E : ES} {A : Block} {s : ℕ} (hs : 16 ≤ s) (hn : s^99 < A.card)
    (hu : A.card ≤ s^100) (hA : verts E ⊆ A) (hd : DenseCuts E A s) :
    ∃ U ⊆ A, U.card*s ≤ A.card ∧ Router E A U (s^6) := by
  classical
  obtain ⟨U,hUA,hsize,hpool,hpred⟩ := layer_pool hs hn hu hA hd
  refine ⟨U,hUA,hsize,?_⟩
  intro D hD x hx y hy hxf hyf
  let B := ball E A (s^95) x
  let H := A.filter fun z => s^60 ≤ (nb D z).card
  have hp : 0 < s := by omega
  have hH : H.card ≤ s^60 := by
    apply Nat.le_of_mul_le_mul_right (c := s^60) _ (Nat.pow_pos hp)
    calc
      _ = ∑ _ ∈ H, s^60 := by simp
      _ ≤ ∑ z ∈ H, (nb D z).card := sum_le_sum (fun z hz => (mem_filter.mp hz).2)
      _ ≤ 2*D.card := degree_sum ..
      _ ≤ 2*(s^100*s^6) := Nat.mul_le_mul_left _ (hD.trans (Nat.mul_le_mul_right _ hu))
      _ ≤ s*(s^100*s^6) := Nat.mul_le_mul_right _ (by omega)
      _ = s^107 := by ring
      _ ≤ s^120 := Nat.pow_le_pow_right hp (by decide)
      _ = _ := by ring
  have hfac : 2*s^60 < s^70 := calc
    _ < s*s^60 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hp)
    _ = s^61 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hp (by decide)
  have pick {C : Block} {z : ℕ} (hC : s^70 ≤ (C ∩ U).card) (hz : (nb D z).card ≤ s^60) :
      ∃ w ∈ C ∩ U, w ∉ H ∧ s(z,w) ∉ D := by
    have hl : (H ∪ nb D z).card < (C ∩ U).card := by have := card_union_le H (nb D z); omega
    obtain ⟨w,hw,hn⟩ := exists_mem_notMem_of_card_lt_card hl
    exact ⟨w,hw,fun h => hn (mem_union_left _ h),fun h => hn (mem_union_right _ (mem_nb.mpr h))⟩
  have hxA := (mem_sdiff.mp hx).1
  have descend (i : ℕ) (hi : i ≤ s^5) (z : ℕ) (hz : z ∈ B i) (hzU : z ∈ U) (hzH : z ∉ H) :
      ∃ m : List ℕ, (z::m).Nodup ∧ (∀ w ∈ z::m, w ∈ U ∩ B i) ∧ m.length ≤ i ∧
        walkE z (m ++ [x]) ⊆ E \ D := by
    induction i generalizing z with
    | zero =>
      have he := swap_mem.mp (mem_nb.mp hz)
      refine ⟨[],by simp,?_,by simp,?_⟩
      · simpa using mem_inter.mpr ⟨hzU,hz⟩
      · simpa using mem_sdiff.mpr ⟨he,fun h => hxf (right_v h)⟩
    | succ i ih =>
      have hib : i ≤ s^5 := by omega
      have hb : B i ⊆ B (i+1) := ball_mono ..
      have lift {w} (hw : w ∈ U ∩ B i) : w ∈ U ∩ B (i+1) := mem_inter.mpr ⟨(mem_inter.mp hw).1,hb (mem_inter.mp hw).2⟩
      by_cases hold : z ∈ B i
      · obtain ⟨m,hm,hv,len,he⟩ := ih hib z hold hzU hzH
        exact ⟨m,hm,fun w hw => lift (hv w hw),by omega,he⟩
      · have hnew := mem_filter.mp ((mem_union.mp hz).resolve_left hold)
        have hdeg : (nb D z).card ≤ s^60 := (Nat.lt_of_not_ge fun h => hzH (mem_filter.mpr ⟨hUA hzU,h⟩)).le
        obtain ⟨w,hw,hwH,hfresh⟩ := pick (hpred x hxA z (hUA hzU) i hib hnew.2) hdeg
        obtain ⟨hwC,hwU⟩ := mem_inter.mp hw
        obtain ⟨hezw,hwB⟩ := mem_inter.mp hwC
        obtain ⟨m,hm,hv,len,he⟩ := ih hib w hwB hwU hwH
        refine ⟨w::m,List.nodup_cons.mpr ⟨fun h => hold (mem_inter.mp (hv _ h)).2,hm⟩,?_,by simpa using len,?_⟩
        · intro u hu; rcases List.mem_cons.mp hu with rfl | hu
          exacts [mem_inter.mpr ⟨hzU,hz⟩,lift (hv _ hu)]
        · rw [List.cons_append,walk_cons]; exact insert_subset (mem_sdiff.mpr ⟨mem_nb.mp hezw,hfresh⟩) he
  have hyA := (mem_sdiff.mp hy).1
  have hny : nb D y = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw => hyf (left_v (mem_nb.mp hw))
  obtain ⟨z,hz,hzH,hfresh⟩ := pick (hpool y hyA) (by rw [hny]; simp)
  obtain ⟨heyz,hzU⟩ := mem_inter.mp hz
  obtain ⟨m,hm,hv,len,he⟩ := descend _ le_rfl z (full_ball hs hn hu hA hd hxA (hUA hzU)) hzU hzH
  refine ⟨z::m,hm,by simp,fun w hw => (mem_inter.mp (hv w hw)).1,?_,?_⟩
  · have h₁ := Nat.pow_pos hp (n := 5)
    have h₂ : 3*s^5 ≤ s^6 := calc
      _ ≤ s*s^5 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
    simp only [List.length_cons]; omega
  · rw [List.cons_append,walk_cons]; exact insert_subset (mem_sdiff.mpr ⟨mem_nb.mp heyz,hfresh⟩) he

end EG184.Thin
