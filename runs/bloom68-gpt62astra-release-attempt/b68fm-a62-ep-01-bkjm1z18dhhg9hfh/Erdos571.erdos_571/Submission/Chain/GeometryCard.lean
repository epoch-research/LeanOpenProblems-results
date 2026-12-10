import Submission.Chain.GeometryEdges

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Counting disjoint edge blocks and distinct named roots. Counts of the entire
chain use `wholeEdges` and `cuts` from `Shape`, without changing their definitions. -/
namespace SC
open Finset
open scoped Classical
noncomputable section

/-- A full leg or rail as a finite set of *stored* edges. -/
def legEdges (k i a : ℕ) := (range k).image (legEdge i a)
def railEdges (k i : ℕ) := (range k).image (railEdge k i)
def legEdgesAt (k : ℕ) (m : ℕ → ℕ) (i : ℕ) := (range (m i)).biUnion (legEdges k i)

@[simp] theorem legEdge_mem_legEdges {k i a j t b} : legEdge i a j ∈ legEdges k t b ↔
    i=t ∧ a=b ∧ j<k := by
  simp only [legEdges,mem_image,mem_range,legEdge_eq_legEdge]; constructor
  · rintro ⟨_,hj,rfl,rfl,rfl⟩; exact ⟨rfl,rfl,hj⟩
  · rintro ⟨rfl,rfl,hj⟩; exact ⟨j,hj,rfl,rfl,rfl⟩
@[simp] theorem railEdge_mem_railEdges {k i j t} : railEdge k i j ∈ railEdges k t ↔ i=t ∧ j<k := by
  simp only [railEdges,mem_image,mem_range,railEdge_eq_railEdge]; constructor
  · rintro ⟨_,hj,rfl,rfl⟩; exact ⟨rfl,hj⟩
  · rintro ⟨rfl,hj⟩; exact ⟨j,hj,rfl,rfl⟩
@[simp] theorem legEdges_card (k i a) : (legEdges k i a).card = k := by
  rw [legEdges,card_image_of_injective _ (fun _ _ e ↦ (legEdge_eq_legEdge.mp e).2.2),card_range]
@[simp] theorem railEdges_card (k i) : (railEdges k i).card = k := by
  rw [railEdges,card_image_of_injective _ (fun _ _ e ↦ (railEdge_eq_railEdge.mp e).2),card_range]

@[simp] theorem legEdges_disjoint_iff {k i a t b} : Disjoint (legEdges k i a) (legEdges k t b) ↔
    k=0 ∨ i≠t ∨ a≠b := by
  constructor
  · intro hd; by_contra! h
    exact disjoint_left.mp hd (legEdge_mem_legEdges.mpr ⟨rfl,rfl,show 0<k by omega⟩)
      (legEdge_mem_legEdges.mpr ⟨h.2.1,h.2.2,by omega⟩)
  · intro h; apply disjoint_left.mpr; intro e he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    rw [legEdge_mem_legEdges]; rw [mem_range] at hj; rcases h with rfl|h|h <;> simp_all
@[simp] theorem railEdges_disjoint_iff {k i t} : Disjoint (railEdges k i) (railEdges k t) ↔ k=0 ∨ i≠t := by
  constructor
  · intro hd; by_contra! h
    exact disjoint_left.mp hd (railEdge_mem_railEdges.mpr ⟨rfl,show 0<k by omega⟩)
      (railEdge_mem_railEdges.mpr ⟨h.2,by omega⟩)
  · intro h; apply disjoint_left.mpr; intro e he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    rw [railEdge_mem_railEdges]; rw [mem_range] at hj; rcases h with rfl|h <;> simp_all
@[simp] theorem legEdges_disjoint_railEdges (k i a t) : Disjoint (legEdges k i a) (railEdges k t) := by
  apply disjoint_iff_ne.mpr; rintro _ hx _ hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  obtain ⟨s,_,rfl⟩ := mem_image.mp hy
  exact legEdge_ne_railEdge i a j k t s
@[simp] theorem railEdges_disjoint_legEdges (k t i a) : Disjoint (railEdges k t) (legEdges k i a) :=
  (legEdges_disjoint_railEdges k i a t).symm
@[simp] theorem legEdgesAt_card (k m i) : (legEdgesAt k m i).card = m i*k := by
  unfold legEdgesAt; rw [card_biUnion]; · simp
  intro a _ b _ hab; exact legEdges_disjoint_iff.mpr (.inr (.inr hab))

theorem guard_edges_eq (k m l h bl br) : (guard k m l h bl br).edges =
    (roleSites l h).image pinEdge ∪ (roleSites l h).biUnion (legEdgesAt k m) ∪
    (railIdx l h bl br).biUnion (railEdges k) := rfl

/-- This intermediate count even holds for empty site intervals and length zero. -/
theorem guard_edges_card_raw (k m l h bl br) : (guard k m l h bl br).edges.card =
    h + (∑ i ∈ roleSites l h, m i)*k + (railIdx l h bl br).card*k := by
  let S := roleSites l h; let J := railIdx l h bl br
  have hpL (t a : ℕ) : Disjoint (S.image pinEdge) (legEdges k t a) := by
    apply disjoint_iff_ne.mpr; rintro _ hx _ hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx; obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact pinEdge_ne_legEdge u t a j
  have hpR (t : ℕ) : Disjoint (S.image pinEdge) (railEdges k t) := by
    apply disjoint_iff_ne.mpr; rintro _ hx _ hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx; obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact pinEdge_ne_railEdge u k t j
  have d₁ : Disjoint (S.image pinEdge) (S.biUnion (legEdgesAt k m)) := by
    simp only [legEdgesAt,disjoint_biUnion_right]; exact fun i _ a _ ↦ hpL i a
  have d₂ : Disjoint (S.image pinEdge ∪ S.biUnion (legEdgesAt k m)) (J.biUnion (railEdges k)) := by
    rw [disjoint_union_left]; constructor
    · exact (disjoint_biUnion_right ..).mpr (fun t _ ↦ hpR t)
    · simp only [legEdgesAt,disjoint_biUnion_left,disjoint_biUnion_right,legEdges_disjoint_railEdges,
        implies_true]
  rw [guard_edges_eq,card_union_of_disjoint d₂,card_union_of_disjoint d₁,
    card_image_of_injective _ (fun _ _ e ↦ pinEdge_eq_pinEdge.mp e),card_roleSites,
    card_biUnion (t := legEdgesAt k m),card_biUnion (t := railEdges k)]
  · simp [sum_mul,S,J]
  · intro i _ t _ hit; exact railEdges_disjoint_iff.mpr (.inr hit)
  · intro i _ t _ hit
    change Disjoint ((range (m i)).biUnion (legEdges k i)) ((range (m t)).biUnion (legEdges k t))
    simp [disjoint_biUnion_right,disjoint_biUnion_left,hit]

theorem railIdx_card {l h bl br} (hh : 0<h) (hl : bl=true → 0<l) :
    (railIdx l h bl br).card = h-1+bl.toNat+br.toNat := by
  have he : railIdx l h bl br = Ico (l-bl.toNat) (l+h+br.toNat-1) := by
    ext i; rw [mem_railIdx_interval hh hl,mem_Ico]; omega
  rw [he,Nat.card_Ico]; cases bl <;> cases br <;> simp_all [Bool.toNat] <;> omega

theorem guard_edges_card {k m l h bl br} (hh : 0<h) (hl : bl=true → 0<l) :
    (guard k m l h bl br).edges.card = wholeEdges k m l h + k*(bl.toNat+br.toNat) := by
  rw [guard_edges_card_raw,railIdx_card hh hl]; unfold wholeEdges cuts
  have hs : h+(∑ i ∈ roleSites l h, m i)-1 = h-1+(∑ i ∈ roleSites l h, m i) := by omega
  rw [hs]; ring

theorem chain_edges_card_of_nonempty {k m l h} (hh : 0<h) :
    (chain k m l h).edges.card = wholeEdges k m l h := by
  simpa using (guard_edges_card (k:=k) (m:=m) (l:=l) (bl:=false) (br:=false) hh (by simp))

theorem chain_edges_card {k m l h} (_hk : 2≤k) (hh : 0<h) :
    (chain k m l h).edges.card = wholeEdges k m l h := chain_edges_card_of_nonempty hh

private theorem card_tips {l h k} (m : ℕ → ℕ) :
    ((roleSites l h).image pin ∪ (roleSites l h).biUnion
      (fun i ↦ (range (m i)).image (fun a ↦ arm i a k))).card = cuts m l h := by
  rw [card_union_of_disjoint,card_image_of_injective _ (fun _ _ e ↦ pin_eq_pin.mp e),card_roleSites,
    card_biUnion]
  · unfold cuts; congr 1; apply sum_congr rfl; intro i _
    rw [card_image_of_injective _ (fun a b e ↦ (arm_eq_arm.mp e).2.1),card_range]
  · intro i _ t _ hit; apply disjoint_iff_ne.mpr; rintro _ hx _ hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx; obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact fun e ↦ hit (arm_eq_arm.mp e).1
  · rw [disjoint_biUnion_right]; intro t _; apply disjoint_iff_ne.mpr; rintro _ hx _ hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx; obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact pin_ne_arm i t a k

theorem chain_roots_card_of_pos {k m l h} (hk : 0<k) : (chain k m l h).roots.card = cuts m l h := by
  simpa [guard,leg_of_pos hk] using card_tips (l:=l) (h:=h) (k:=k) m

theorem chain_roots_card {k m l h} (hk : 2≤k) (_hh : 0<h) :
    (chain k m l h).roots.card = cuts m l h := chain_roots_card_of_pos (by omega)

theorem guard_roots_card {k m l h bl br} (hk : 0<k) (hh : 0<h) :
    (guard k m l h bl br).roots.card = cuts m l h + bl.toNat + br.toNat := by
  let T := (chain k m l h).roots
  have hT (i) : site i ∉ T := by simp [T,site_mem_guard_roots_iff hk]
  have hc : T.card = cuts m l h := chain_roots_card_of_pos hk
  have he : (guard k m l h bl br).roots = T ∪ (if bl then {site (l-1)} else ∅) ∪
      (if br then {site (l+h)} else ∅) := by simp [guard,T]
  rw [he]
  have hn' : l-1 ≠ l+h := by omega
  cases bl <;> cases br <;> simp [hT,hc,hn',Bool.toNat]

end
end SC
