import Submission.Scene184

/-! Palette masks for the router and the fans. Their number is bounded in terms
of the patch, without using the cardinality of the ambient vertex type. -/
namespace EG184.Painting

noncomputable section
open Finset
set_option linter.style.openClassical false
open scoped Classical
set_option exponentiation.threshold 4096
universe u
variable {V : Type u} {t : ℕ} (J : Scene V t)

abbrev LayerFamily := ∀ c, c ∈ J.cl → Router.Layers J.E c t

def layerFamily (ht : 8 ≤ t) : LayerFamily J := fun c hc =>
  Router.buildLayers ht ((card_le_card (J.sub c hc)).trans J.hi) (J.expand c hc)

private def group {c : Finset V} (L : Router.Layers J.E c t) : Finset (Finset V) :=
  insert c (c.image (nb J.E c) ∪ L.tests.image (fun p => L.pred p.1 p.2))

def masks (L : LayerFamily J) : Finset (Finset V) :=
  J.cl.attach.biUnion fun c => group J (L c.1 c.2)

private theorem group_sub (L : LayerFamily J) {c : Finset V} (hc : c ∈ J.cl) :
    group J (L c hc) ⊆ masks J L := fun _ hs =>
  mem_biUnion.mpr ⟨⟨c,hc⟩, mem_attach _ _, hs⟩

theorem own_mem (L : LayerFamily J) {c : Finset V} (hc : c ∈ J.cl) : c ∈ masks J L :=
  group_sub J L hc (mem_insert_self ..)

theorem nb_mem (L : LayerFamily J) {c : Finset V} (hc : c ∈ J.cl) {x : V} (hx : x ∈ c) :
    nb J.E c x ∈ masks J L := group_sub J L hc
  (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hx)))

theorem pred_mem (L : LayerFamily J) {c : Finset V} (hc : c ∈ J.cl) {p : V × V}
    (hp : p ∈ (L c hc).tests) : (L c hc).pred p.1 p.2 ∈ masks J L := group_sub J L hc
  (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem (fun q : V × V => (L c hc).pred q.1 q.2) hp)))

/-- The expansion inequality on a singleton bounds the list used for a fan. -/
private theorem nb_large (ht : 0 < t) {c : Finset V} (hc : c ∈ J.cl) {z : V} (hz : z ∈ c) :
    t^998 ≤ (nb J.E c z).card := by
  have hc' : 1 < c.card := lt_of_le_of_lt (pow_pos ht 998) (J.large c hc)
  have hsub : {z} ⊆ c := singleton_subset_iff.mpr hz
  have hn := card_sdiff_add_card_eq_card hsub
  rw [card_singleton] at hn
  have hh := J.expand c hc {z} hsub
  rw [card_singleton, min_eq_left (show 1 ≤ (c \ {z}).card by omega), Nat.mul_one,
    cutSize_eq_sum, sum_singleton] at hh
  exact hh.trans (card_le_card (filter_subset_filter _ sdiff_subset))

theorem mask_spec (ht : 0 < t) (L : LayerFamily J) {s : Finset V} (hs : s ∈ masks J L) :
    s ⊆ J.U ∧ t^990 ≤ s.card := by
  obtain ⟨⟨c,hc⟩,_,hm⟩ := mem_biUnion.mp hs
  have ht' := Nat.pow_le_pow_right (n := t) ht (by decide : 990 ≤ 998)
  rcases mem_insert.mp hm with rfl | hm
  · exact ⟨J.sub _ hc, ht'.trans (J.large _ hc).le⟩
  rcases mem_union.mp hm with hm | hm
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact ⟨(filter_subset ..).trans (J.sub _ hc), ht'.trans (nb_large J ht hc hx)⟩
  · obtain ⟨⟨r,x⟩,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨hr,hx,hrx⟩ := (L c hc).mem_tests.mp hp
    exact ⟨fun y hy => J.sub _ hc ((L c hc).down r hr x hx y hy).1, (L c hc).many r hr x hx hrx⟩

theorem masks_count (ht : 3 ≤ t) (L : LayerFamily J) : (masks J L).card ≤ t^2010 := by
  have h1 : 1 ≤ t := by omega
  have hu : J.U.card ≤ t^1001 := J.hi.trans (Router.scale_le h1 (by omega) (by decide))
  have hgroup (c : Finset V) (hc : c ∈ J.cl) : (group J (L c hc)).card ≤ t^2003 := by
    have hC : c.card ≤ t^1001 := (card_le_card (J.sub c hc)).trans hu
    have hC' := hC.trans (Nat.pow_le_pow_right h1 (by decide : 1001 ≤ 2002))
    have hP : (L c hc).tests.card ≤ t^2002 := calc
      _ ≤ c.card * c.card := (L c hc).test_bounds.1
      _ ≤ t^1001 * t^1001 := Nat.mul_le_mul hC hC
      _ = _ := (pow_add t 1001 1001).symm
    have hb : (group J (L c hc)).card ≤ (t^2002 + t^2002) + 1 := (card_insert_le c _).trans (Nat.succ_le_succ ((card_union_le ..).trans
      (Nat.add_le_add (card_image_le.trans hC') (card_image_le.trans hP))))
    apply le_trans (b := 3*t^2002) _ (Router.scale_le h1 ht (by decide))
    have hp : 0 < t^2002 := pow_pos h1 _
    exact hb.trans (by omega)
  calc
    _ ≤ ∑ c ∈ J.cl.attach, (group J (L c.1 c.2)).card := card_biUnion_le
    _ ≤ ∑ _c ∈ J.cl.attach, t^2003 := sum_le_sum (fun c _ => hgroup c.1 c.2)
    _ = J.cl.card * t^2003 := by simp
    _ ≤ t^3 * t^2003 := Nat.mul_le_mul_right _ J.few
    _ = t^2006 := (pow_add t 3 2003).symm
    _ ≤ _ := Nat.pow_le_pow_right h1 (by decide)

/-- A single additional mask supplies the active vertices in `S`. -/
def richMask (B : Smooth J) := (J.S ∩ J.core) \ B.Z

theorem rich_size (ht : 10 ≤ t) (B : Smooth J) : J.U.card ≤ 10 * (richMask J B).card := by
  have hz : 10 * B.Z.card ≤ J.U.card := calc
    _ ≤ 10 * t^440 := Nat.mul_le_mul_left _ B.small
    _ ≤ t^1000 := Router.scale_le (by omega) ht (by decide)
    _ ≤ _ := J.lo
  have hc : J.U.card ≤ 5 * (J.S ∩ J.core).card := J.cover
  have h : (J.S ∩ J.core).card ≤ (richMask J B).card + B.Z.card := card_le_card_sdiff_add_card
  omega

theorem rich_large (ht : 10 ≤ t) (B : Smooth J) : t^200 ≤ (richMask J B).card := by
  have h := (Router.scale_le (by omega : 1 ≤ t) ht (by decide : 200+1 ≤ 1000)).trans
    (J.lo.trans (rich_size J ht B))
  omega

theorem rich_filter_eq (B : Smooth J) (col : V → Fin 5) :
    (richMask J B).filter (fun v => col v = 0) = J.S ∩ active J B.Z col := by
  ext; simp [richMask, active, and_assoc]

end
end EG184.Painting
