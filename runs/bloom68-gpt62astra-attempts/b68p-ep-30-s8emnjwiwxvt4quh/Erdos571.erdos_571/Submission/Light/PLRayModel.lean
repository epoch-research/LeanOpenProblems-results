import Submission.Light.PLRays

/-! # Connected, disjoint-prefix model of an interval -/
namespace PP.PL.Block
open Finset
noncomputable section
open Classical
variable {T : Page} (I : Block T)

def leg (r : Ray) (n : ℕ) := (Icc 1 n).image (I.rp r)
def model (len : Ray→ℕ) := I.base.vertices ∪ I.rays.biUnion (fun r => I.leg r (len r))
lemma inModel {len x} : x∈I.model len ↔ x∈I.base.vertices ∨ ∃ r∈I.rays, ∃ s, 0< s ∧ s≤ len r ∧ I.rp r s=x := by
  change _ ↔ x∈I.base.vertices ∨ ∃ r∈I.rays, ∃ s, 1≤ s ∧ s≤ len r ∧ I.rp r s=x
  simp [model,leg,and_assoc]
lemma model_base {len} : I.base.vertices⊆I.model len := subset_union_left
lemma model_ray (hk : 0< T.k) {len : Ray→ℕ} {r} (hr : r∈I.rays) {s : ℕ} (hs : s≤ len r) : I.rp r s∈I.model len := by
  rcases Nat.eq_zero_or_pos s with h|h
  · rw [h,I.startRay hk hr]; exact I.model_base (I.baseHead hr)
  · exact I.inModel.mpr (Or.inr ⟨r,hr,s,h,hs,rfl⟩)
lemma model_mono {l m : Ray→ℕ} (h : ∀ r∈I.rays, l r ≤ m r) : I.model l⊆I.model m := by
  intro x hx; rcases I.inModel.mp hx with h|⟨r,hr,s,hp,hs,rfl⟩
  · exact I.model_base h
  · exact I.inModel.mpr (Or.inr ⟨r,hr,s,hp,hs.trans (h r hr),rfl⟩)
lemma mem_model_iff {len : Ray→ℕ} (le : ∀ r∈I.rays, len r≤ T.k) {r} (hr : r∈I.rays) {s : ℕ} (hs : 0< s) (ht : s≤ T.k) :
    I.rp r s∈I.model len ↔ s≤ len r := by
  constructor
  · intro h; rcases I.inModel.mp h with h|⟨r',hr',u,hu,hl,eq⟩
    · exact (I.offBase hr hs ht h).elim
    obtain ⟨rfl,rfl⟩ := I.rpUnique hr' hr hu (hl.trans (le _ hr')) hs ht eq; exact hl
  · exact I.model_ray (by omega) hr

lemma card_model (len : Ray→ℕ) (le : ∀ r∈I.rays, len r≤ T.k) : (I.model len).card=I.base.vertices.card+∑ r∈I.rays, len r := by
  have hg r (hr : r∈I.rays) : (I.leg r (len r)).card=len r := by
    unfold leg; rw [card_image_iff.mpr (by intro i hi j hj eq; exact I.rpInj ((mem_Icc.mp hi).2.trans (le _ hr)) ((mem_Icc.mp hj).2.trans (le _ hr)) eq),Nat.card_Icc]; omega
  have apart : Disjoint I.base.vertices (I.rays.biUnion (fun r => I.leg r (len r))) := by
    apply disjoint_left.mpr; intro x hx hh; obtain ⟨r,hr,h⟩ := mem_biUnion.mp hh; obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact I.offBase hr (mem_Icc.mp hs).1 ((mem_Icc.mp hs).2.trans (le _ hr)) hx
  have pair : (I.rays : Set Ray).PairwiseDisjoint (fun r => I.leg r (len r)) := by
    intro r hr p hp ne; apply disjoint_left.mpr; intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx; obtain ⟨b,hb,eq⟩ := mem_image.mp hy
    exact ne (I.rpUnique hp hr (mem_Icc.mp hb).1 ((mem_Icc.mp hb).2.trans (le _ hp)) (mem_Icc.mp ha).1 ((mem_Icc.mp ha).2.trans (le _ hr)) eq).1.symm
  rw [model,card_union_of_disjoint apart,card_biUnion pair]; exact congrArg _ (sum_congr rfl hg)

lemma base_edges : I.base.edges⊆T.edges := by
  intro e he; apply sub_edges I.lo I.hi
  rcases mem_union.mp he with hh|hh
  · exact mem_union_left _ hh
  · obtain ⟨l,hl,h⟩ := mem_biUnion.mp hh; exact mem_union_right _ (mem_biUnion.mpr ⟨l,by cases l <;> simp_all [base,C,Page.sub],h⟩)

lemma model_linked (hk : 2≤ T.k) (len : Ray→ℕ) (le : ∀ r∈I.rays, len r≤ T.k) : Linked (I.model len) (Touch T) := by
  have hb : Linked I.base.vertices (Touch T) := (linked_page (T := I.base) hk).mono (fun _ _ he => he.imp (fun h => I.base_edges h) (fun h => I.base_edges h))
  let join (A : Finset Ray) := I.base.vertices ∪ A.biUnion (fun r => I.leg r (len r))
  have grow (A : Finset Ray) (sub : A⊆I.rays) : Linked (join A) (Touch T) := by
    induction A using Finset.induction_on with
    | empty => simpa [join] using hb
    | @insert r A notIn ih =>
      have hr := sub (mem_insert_self ..); have hA := ih (fun _ h => sub (mem_insert_of_mem h))
      have stage (n : ℕ) (hn : n≤ T.k) : Linked (join A ∪ I.leg r n) (Touch T) := by
        induction n with
        | zero => simpa [leg] using hA
        | succ n ih =>
          have eq : I.leg r (n+1)=insert (I.rp r (n+1)) (I.leg r n) := by
            ext x; simp only [leg,mem_insert,mem_image,mem_Icc]; constructor
            · rintro ⟨s,⟨hs,h'⟩,rfl⟩; by_cases he : s=n+1
              · exact Or.inl (congrArg _ he)
              · exact Or.inr ⟨_,⟨hs,by omega⟩,rfl⟩
            · rintro (rfl|⟨s,⟨hs,h'⟩,rfl⟩); exacts [⟨_,⟨by omega,le_rfl⟩,rfl⟩,⟨_,⟨hs,by omega⟩,rfl⟩]
          rw [eq,union_insert]; have e := I.rayTouch hr (by omega : n< T.k)
          apply linked_insert (ih (by omega)) _ e.symm e
          rcases Nat.eq_zero_or_pos n with h|h
          · rw [h,I.startRay (by omega) hr]; exact mem_union_left _ (mem_union_left _ (I.baseHead hr))
          · exact mem_union_right _ (mem_image_of_mem _ (mem_Icc.mpr ⟨h,le_rfl⟩))
      simpa [join,biUnion_insert,union_assoc,union_left_comm,union_comm] using stage _ (le r hr)
  exact grow I.rays Subset.rfl

end
end PP.PL.Block
