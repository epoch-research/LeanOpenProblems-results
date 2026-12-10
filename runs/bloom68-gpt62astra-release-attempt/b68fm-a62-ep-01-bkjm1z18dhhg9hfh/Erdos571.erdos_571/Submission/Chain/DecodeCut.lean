import Submission.Chain.DecodePaths

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The two steps after a blocker hits a private role. First decode an incident
site if necessary, then cut there in the **original** interval. Bounds are for
coordinate menus; no independence of the smaller pieces is required. -/
namespace SC.Decode
open Finset TreeCount
open scoped Classical
noncomputable section

/-- Fixed roots of this guard bound all its coordinate menus among clean whole rows. -/
def IntervalCap (k : ℕ) (m : ℕ → ℕ) (a b : ℕ) (H : Host) (o : Bool) (M l h B : ℕ) : Prop :=
  ∀ F : Finset Lab, (∀ f∈F, CleanRow k m a b H o M f) →
    (∀ x∈(intGuard k m a b l h).roots, Fixed F x) →
    ∀ z∈(intGuard k m a b l h).verts, (labels F z).card ≤ B

private lemma mem_optional {p : Prop} [Decidable p] {α : Type*} {S : Finset α} {x : α} :
    x∈(if p then S else ∅) ↔ p ∧ x∈S := by by_cases h : p <;> simp [h]

variable {k a b l h c M A B : ℕ} {m : ℕ → ℕ} {H : Host} {o : Bool} {F : Finset Lab}
local notation "T" => chain k m a b
local notation "Q" => intGuard k m a b l h
local notation "J" => railIdx l h (decide (a<l)) (decide (l+h<a+b))

/-- At a fixed site the only loose coordinates are on a smaller guard, an arm,
or one of the two possible exposed boundary links. Each path has fixed ends. -/
theorem site_labels (hk : 2≤k) (val : (T).Valid) (w : Within a b l h) (cap : PathCap k M A)
    (smaller : ∀ L s, Within l h L s → s<h → IntervalCap k m a b H o M L s B)
    (clean : ∀ f∈F, CleanRow k m a b H o M f) (roots : ∀ x∈(Q).roots, Fixed F x)
    (hc : c∈roleSites l h) (fixed : Fixed F (site c)) {z} (hz : z∈(Q).verts) :
    (labels F z).card ≤ B+A+1 := by
  have hp : 0<k := by omega
  have ci := mem_roleSites.mp hc
  have supply (S : Finset ℕ) (sub : S⊆insert (site c) (Q).roots) : ∀ x∈S, Fixed F x := by
    intro x hx; rcases mem_insert.mp (sub hx) with rfl|hr; exact fixed; exact roots x hr
  have path {v : Lab} (p : PathPlacement Q k v) (s : Fixed F (v 0)) (t : Fixed F (v k))
      {j} (hj : j≤k) : (labels F (v j)).card ≤ B+A+1 :=
    (path_labels clean val cap (path_to_chain w p) le_rfl s t hj).trans (by omega)
  rw [intGuard_split_verts w hc] at hz
  simp only [mem_union,or_assoc,mem_optional] at hz
  rcases hz with ⟨hl,hz⟩|hz|⟨hr,hz⟩|⟨⟨e,cut⟩,hz⟩|⟨⟨e,cut⟩,hz⟩
  · exact (smaller _ _ (split_left_within hc hl) (by omega) F clean
      (supply _ (intGuard_left_roots_subset w hc hp hl)) z hz).trans (by omega)
  · simp only [siteVerts,mem_union,mem_singleton,mem_biUnion,mem_range,legVerts,mem_image] at hz
    rcases hz with (rfl|rfl)|⟨t,ht,j,hj,rfl⟩
    · exact (fixed_card fixed).trans (by omega)
    · exact (fixed_card (roots _ (pin_mem_guard_roots_iff.mpr hc))).trans (by omega)
    · exact path (leg_placement hc ht) fixed (roots _ (mem_guard_roots_raw.mpr (.inr (.inl ⟨c,hc,t,ht,rfl⟩))))
        (by omega)
  · exact (smaller _ _ (split_right_within hc hr) (by omega) F clean
      (supply _ (intGuard_right_roots_subset w hc hp hr)) z hz).trans (by omega)
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hz; have jle := Nat.le_of_lt_succ (mem_range.mp hj)
    have rail : l-1 ∈ J := mem_railIdx.mpr (.inr (.inl ⟨decide_eq_true cut,rfl⟩))
    apply path (rail_placement rail) _ _ jle
    · exact roots _ ((site_mem_guard_roots_iff hp).mpr (.inl ⟨decide_eq_true cut,rfl⟩))
    · simpa only [rail_end hp,show l-1+1=c by omega] using fixed
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hz; have jle := Nat.le_of_lt_succ (mem_range.mp hj)
    have rail : c ∈ J := mem_railIdx.mpr (.inr (.inr ⟨decide_eq_true cut,by omega⟩))
    apply path (rail_placement rail) fixed _ jle
    rw [rail_end hp]; exact roots _ ((site_mem_guard_roots_iff hp).mpr (.inr ⟨decide_eq_true cut,e⟩))

/-- At a nonsite private pin the short leaf fixes the other endpoint of a path
of length at most `k` through an incident site. Split on its bounded menu. -/
theorem pinned_labels (hk : 2≤k) (val : (T).Valid) (w : Within a b l h) (cap : PathCap k M A)
    (smaller : ∀ L s, Within l h L s → s<h → IntervalCap k m a b H o M L s B)
    (clean : ∀ f∈F, CleanRow k m a b H o M f) (roots : ∀ x∈(Q).roots, Fixed F x)
    {x} (hx : x∈(Q).inner) (fx : Fixed F x) {z} (hz : z∈(Q).verts) :
    (labels F z).card ≤ (A+1)*(B+A+1) := by
  by_cases hs : ∃ c∈roleSites l h, x=site c
  · obtain ⟨c,hc,rfl⟩ := hs
    exact (site_labels hk val w cap smaller clean roots hc fx hz).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  obtain ⟨c,hc,d,lo,hi,_,v,p,e₀,e₁,ed⟩ := guard_inner_pin_path hk w.2.1 w.left_pos hx
    (fun c hc eq ↦ hs ⟨c,hc,eq⟩)
  have keys : (labels F (site c)).card ≤ A := by
    rw [← e₁]; apply path_labels clean val cap (path_to_chain w p) hi _ _ (by omega)
    · rw [e₀]; exact roots _ (pin_mem_guard_roots_iff.mpr hc)
    · rw [ed]; exact fx
  apply (labels_slice keys (fun y ↦ site_labels hk val w cap smaller (fun f hf ↦ clean f (mem_filter.mp hf).1)
    (fun r hr ↦ (roots r hr).mono (filter_subset ..)) hc (slice_fixed F (site c) y) hz)).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))

end
end SC.Decode
