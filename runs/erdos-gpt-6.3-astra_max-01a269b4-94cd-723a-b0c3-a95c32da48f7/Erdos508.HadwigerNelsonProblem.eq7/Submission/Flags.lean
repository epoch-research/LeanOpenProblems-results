import Submission.Diagram

/-! # Local cancellation of the flags of a six-color diagram -/

namespace Erdos508.Parity.Diagram

open Finset
open scoped Classical

variable {J C : Type*} (D : Diagram J C)
variable {i j k l m n : Color} {E : Set J} {t u v : J}

/-- The near profile tested on all faces with the colors `i,j`. -/
def profile (t : J) (i j : Color) : Set J :=
  {u | i ∈ D.pal u ∧ j ∈ D.pal u ∧ D.near t u}

lemma profile_symm (t : J) (i j : Color) : D.profile t i j = D.profile t j i := by
  ext; simp [profile,and_left_comm]

lemma profile_eq (it : i ∈ D.pal t) (iu : i ∈ D.pal u)
    (h : D.cell t i = D.cell u i) (j : Color) : D.profile t i j = D.profile u i j := by
  ext v
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  apply and_congr_right
  exact fun iv => and_congr_right fun _ => D.compat it iu iv h

/-- Membership in the contact class `E` of colors `i,j`. -/
structure At (i j : Color) (E : Set J) (t : J) : Prop where
  left : i ∈ D.pal t
  right : j ∈ D.pal t
  prof : D.profile t i j = E

lemma swap (h : D.At i j E t) : D.At j i E t :=
  ⟨h.right,h.left,(D.profile_symm t j i).trans h.prof⟩

lemma same (h : D.At i j E t) (iu : i ∈ D.pal u) (ju : j ∈ D.pal u)
    (he : D.cell t i = D.cell u i) : D.At i j E u :=
  ⟨iu,ju,(D.profile_eq iu h.left he.symm j).trans h.prof⟩

lemma transfer (a : D.At i j E t) (b : D.At i j E u)
    (iv : i ∈ D.pal v) (jv : j ∈ D.pal v) (h : D.near t v) : D.near u v := by
  have h' : v ∈ D.profile t i j := ⟨iv,jv,h⟩
  rw [a.prof,← b.prof] at h'
  exact h'.2.2

lemma close (a : D.At i j E t) (b : D.At i j E u) : D.near t u :=
  D.transfer b a b.left b.right (D.refl _)

/-- Indexing of the regions of color `i` in the class. -/
abbrev Part (i j : Color) (E : Set J) := {c : C // ∃ t, D.At i j E t ∧ D.cell t i = c}

noncomputable def rep (r : D.Part i j E) : J := Classical.choose r.property

lemma at_rep (r : D.Part i j E) : D.At i j E (D.rep r) := (Classical.choose_spec r.property).1

lemma cell_rep (r : D.Part i j E) : D.cell (D.rep r) i = r.val :=
  (Classical.choose_spec r.property).2

variable [Fintype J]

def Safe (i j : Color) (E : Set J) : Prop := ∀ t, D.At i j E t → ∀ v, D.near t v → D.Well v

lemma swap_safe (h : D.Safe i j E) : D.Safe j i E :=
  fun _ h' => h _ (D.swap h')

noncomputable def links (h : D.Safe i j E) (r : D.Part i j E) : Link i :=
  D.toLink (D.rep r) i (D.at_rep r).left (h _ (D.at_rep r))

lemma links_together (h : D.Safe i j E) : Together j (D.links h) where
  see a b r hb := by
    obtain ⟨v,hv,hp⟩ := (D.links h b).localEdge hb
    obtain ⟨iv,jv,_⟩ := D.mems hp
    exact ⟨v,D.transfer (D.at_rep b) (D.at_rep a) iv jv hv,hp⟩
  agree a b r := by
    apply parity_congr
    intro v
    apply and_congr_left
    intro hv
    obtain ⟨iv,jv,_⟩ := D.mems hv
    exact ⟨D.transfer (D.at_rep a) (D.at_rep b) iv jv,
      D.transfer (D.at_rep b) (D.at_rep a) iv jv⟩

lemma links_exclude (h : D.Safe i j E) (a : D.Part i j E) (b : D.Part j i E)
    (s : Six i j k l m n) (hw : (D.links h a).S m n ≠ 0) :
    (D.links (D.swap_safe h) b).L k l = 0 := by
  by_contra hb
  obtain ⟨u,hu,pu⟩ := (D.links h a).nearEdge hw
  obtain ⟨v,cv,pv⟩ := D.nonzero_local hb
  have na := D.close (D.at_rep a) (D.swap (D.at_rep b))
  have hv := (D.compat (D.at_rep b).left (D.mems pv).1 (D.at_rep a).right cv.symm).mp
    (D.symm na)
  apply (h _ (D.at_rep a) _ (D.refl _)).noclash hu (D.symm hv)
  rw [pu,pv,Finset.disjoint_left]
  simp only [mem3]
  grind only [Six]

noncomputable local instance finPart : Fintype (D.Part i j E) := by
  unfold Part
  apply Set.Finite.fintype
  exact (Set.finite_range fun t => D.cell t i).subset fun _ ⟨t,_,e⟩ => ⟨t,e⟩

lemma regroup (h : D.Safe i j E) (k : Color) (W : J → F)
    (const : ∀ t u, D.At i j E t → D.At i j E u → D.cell t i = D.cell u i → W t = W u) :
    ∑ r, (D.links h r).L j k * W (D.rep r) =
      ∑ t, bit (D.At i j E t ∧ D.pal t = {i,j,k}) * W t := by
  change (∑ r : D.Part i j E, (∑ t, bit
    (D.cell t i = D.cell (D.rep r) i ∧ D.pal t = {i,j,k})) * W (D.rep r)) = _
  simp only [Finset.sum_mul, D.cell_rep]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  by_cases ht : D.At i j E t ∧ D.pal t = {i,j,k}
  · let a : D.Part i j E := ⟨D.cell t i, t,ht.1,rfl⟩
    rw [Finset.sum_eq_single a, bit_pos ht, bit_pos (And.intro (show D.cell t i = a.val from rfl) ht.2)]
    · rw [const t _ ht.1 (D.at_rep a) (D.cell_rep a).symm]
    · intro b _ hn
      have he : D.cell t i ≠ b.val := fun e => hn (Subtype.ext e.symm)
      simp [he]
    simp
  · rw [bit_neg ht,zero_mul]
    apply Finset.sum_eq_zero
    intro a _
    have he : ¬(D.cell t i = a.val ∧ D.pal t = {i,j,k}) := by
      rintro ⟨he,hp⟩
      obtain ⟨it,jt,-⟩ := D.mems hp
      exact ht ⟨D.same (D.at_rep a) it jt ((D.cell_rep a).trans he.symm),hp⟩
    rw [bit_neg he,zero_mul]

lemma links_count (h : D.Safe i j E) (k : Color) :
    ∑ a, (D.links h a).L j k = ∑ b, (D.links (D.swap_safe h) b).L i k := by
  have s (i j : Color) (h : D.Safe i j E) : ∑ a, (D.links h a).L j k =
      ∑ t, bit (D.At i j E t ∧ D.pal t = {i,j,k}) := by
    simpa only [mul_one] using D.regroup h k (fun _ => 1) (by intros; rfl)
  rw [s i j h, s j i (D.swap_safe h)]
  apply sum_congr rfl
  intro t _
  rw [show D.At i j E t ↔ D.At j i E t from ⟨D.swap,D.swap⟩, Finset.insert_comm i j]

theorem class_cancel (h : D.Safe i j E) (k : Color) : ∑ a, (D.links h a).L j k = 0 :=
  contact_cancel (D.links_together h) (D.links_together (D.swap_safe h))
    (D.links_count h) (fun a b _ _ _ _ => D.links_exclude h a b) k

/-- The colors occurring at edges of odd local multiplicity. -/
def active (t : J) (i : Color) : Set Color := {j | ∃ k, D.localMat t i j k ≠ 0}

/-- Group regions with identical active colors by their profiles with
respect to other regions having exactly those active colors. -/
def signature (t : J) (i : Color) : Set J :=
  {v | i ∈ D.pal v ∧ D.near t v ∧ D.active v i = D.active t i}

/-- Restriction of the contact profile to one palette. -/
def triple (t : J) (i j k : Color) : Set J :=
  {v | i ∈ D.pal v ∧ j ∈ D.pal v ∧ k ∈ D.pal v ∧ D.near t v}

lemma sig_cell (it : i ∈ D.pal t) (iu : i ∈ D.pal u) (e : D.cell t i = D.cell u i) :
    D.signature t i = D.signature u i := by
  have a : D.active t i = D.active u i := by simp only [active,localMat,e]
  ext v
  simp only [signature,Set.mem_ofPred_eq,a]
  exact and_congr_right fun iv => and_congr_left fun _ => D.compat it iu iv e

omit [Fintype J] in
lemma trip_contact (a : D.At i j E t) (b : D.At i j E u) (k : Color) :
    D.triple t i j k = D.triple u i j k := by
  ext v
  simp only [triple,Set.mem_ofPred_eq]
  refine and_congr_right fun iv => and_congr_right fun jv => and_congr_right fun _ => ?_
  exact ⟨D.transfer a b iv jv,D.transfer b a iv jv⟩

lemma active_triangle (s : Six i j k l m n) (it : i ∈ D.pal t)
    (ok : ∀ u, D.near t u → D.Well u)
    (e : D.localMat t i j k ≠ 0) (f : D.localMat t i j l ≠ 0) :
    D.active t i = {j,k,l} := by
  let A := D.toLink t i it ok
  have h := A.close_triangle s e f
  have a := A.outside s e (A.localEdge f) (A.localEdge h)
  have b := A.outside (n := m) (m := n) (by grind only [Six]) e (A.localEdge f) (A.localEdge h)
  ext x
  change (∃ y, A.L x y ≠ 0) ↔ _
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨y,hy⟩
    have h₁ := s.cases x
    have h₂ := A.localCycle.base y
    have h₃ := a y
    have h₄ := b y
    grind
  · rintro (rfl|rfl|rfl)
    · exact ⟨k,e⟩
    · exact ⟨j,by rw [A.localCycle.symm]; exact e⟩
    · exact ⟨j,by rw [A.localCycle.symm]; exact f⟩

lemma sig_subset (a : D.At i j E t) (b : D.At i j E u)
    (h : D.active t i = D.active u i) (hj : j ∈ D.active t i) :
    D.signature t i ⊆ D.signature u i := by
  rintro v ⟨iv,hn,hv⟩
  refine ⟨iv,?_,hv.trans h⟩
  obtain ⟨k,hk⟩ := (show j ∈ D.active v i by rwa [hv])
  obtain ⟨z,cz,pz⟩ := D.nonzero_local hk
  obtain ⟨iz,jz,-⟩ := D.mems pz
  apply D.symm
  apply (D.compat iz iv b.left cz).mp
  apply D.symm
  exact D.transfer a b iz jz (D.symm ((D.compat iz iv a.left cz).mpr (D.symm hn)))

lemma sig_odd (h : D.Safe i j E) (a b : D.Part i j E)
    (e : (D.links h a).L j k ≠ 0) (f : (D.links h b).L j k ≠ 0) :
    D.signature (D.rep a) i = D.signature (D.rep b) i := by
  obtain ⟨l,m,n,s,r⟩ := (D.links h a).localCycle.next e
  have w := (D.links_together h).transfer b a f r
  have eq : D.active (D.rep a) i = D.active (D.rep b) i :=
    (D.active_triangle s (D.at_rep a).left (h _ (D.at_rep a)) e r).trans
      (D.active_triangle s (D.at_rep b).left (h _ (D.at_rep b)) f w).symm
  exact Set.Subset.antisymm
    (D.sig_subset (D.at_rep a) (D.at_rep b) eq ⟨k,e⟩)
    (D.sig_subset (D.at_rep b) (D.at_rep a) eq.symm ⟨k,f⟩)

/-- A weight may depend on the representative of a region group, of a
contact class, and of a triple class. -/
noncomputable def weight (i j k : Color) (w : Set J → Set J → Set J → F) (t : J) : F :=
  w (D.signature t i) (D.profile t i j) (D.triple t i j k)

lemma weight_class (h : D.Safe i j E) (k : Color) (w : Set J → Set J → Set J → F) :
    ∑ t, bit (D.At i j E t ∧ D.pal t = {i,j,k}) * D.weight i j k w t = 0 := by
  have hw : ∀ t u, D.At i j E t → D.At i j E u → D.cell t i = D.cell u i →
      D.weight i j k w t = D.weight i j k w u := by
    intro t u a b he
    unfold weight
    rw [D.sig_cell a.left b.left he,a.prof,b.prof,D.trip_contact a b k]
  rw [← D.regroup h k _ hw]
  apply weighted_cancel _ _ (D.class_cancel h k)
  intro a b ea eb
  have r := D.at_rep a
  have s := D.at_rep b
  unfold weight
  rw [D.sig_odd h a b ea eb,r.prof,s.prof,D.trip_contact r s k]

/-- **Flag cancellation theorem.** Only a two-step near neighborhood of
the nonzero flags has to satisfy the disk and boundary identities. -/
theorem cancel (i j k : Color) (w : Set J → Set J → Set J → F)
    (inner : ∀ t, D.pal t = {i,j,k} → D.weight i j k w t ≠ 0 →
      ∀ u v, D.near t u → D.near u v → D.Well v) :
    ∑ t, bit (D.pal t = {i,j,k}) * D.weight i j k w t = 0 := by
  let profiles := (Finset.univ : Finset J).image fun t => D.profile t i j
  let f (E : Set J) (t : J) :=
    bit (D.At i j E t ∧ D.pal t = {i,j,k}) * D.weight i j k w t
  have z (E : Set J) : ∑ t, f E t = 0 := by
    by_contra ne
    obtain ⟨t,-,ht⟩ := exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨r,s⟩ := mul_ne_zero_iff.mp ht
    obtain ⟨a,p⟩ := bit_ne_zero.mp r
    exact ne (D.weight_class (fun u b v => inner t p s u v (D.close a b)) k w)
  calc
    _ = ∑ t, ∑ E ∈ profiles, f E t := by
      apply sum_congr rfl
      intro t _
      symm
      rw [sum_eq_single (D.profile t i j)]
      · by_cases p : D.pal t = {i,j,k}
        · obtain ⟨it,jt,-⟩ := D.mems p
          have a : D.At i j (D.profile t i j) t := ⟨it,jt,rfl⟩
          simp [f,a,p]
        simp [f,p]
      · intro E _ he
        have a : ¬D.At i j E t := fun r => he r.prof.symm
        simp [f,a]
      · exact fun h => (h (mem_image.mpr ⟨t,mem_univ _,rfl⟩)).elim
    _ = 0 := by rw [sum_comm]; exact sum_eq_zero fun E _ => z E

end Erdos508.Parity.Diagram
