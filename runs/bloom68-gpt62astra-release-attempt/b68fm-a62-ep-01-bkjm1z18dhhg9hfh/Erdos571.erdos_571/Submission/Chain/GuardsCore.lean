import Submission.Chain.LongSelect
import Submission.Chain.WedgeFinite

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Leaf projection bounds and the two averaging steps. First freeze the
private core, then freeze any chosen set of ordinary tips in its dense fiber. -/
namespace SC.Guards
open Finset TreeCount
open scoped Classical
noncomputable section

def trim (S : Finset ℕ) (f : Lab) : Lab := fun x ↦ if x∈S then f x else 0

lemma trim_eq {S : Finset ℕ} {f g : Lab} : trim S f=trim S g ↔ ∀ x∈S, f x=g x := by
  constructor
  · intro e x hx; simpa [trim,hx] using congrFun e x
  · intro h; funext x; by_cases hx : x∈S <;> simp [trim,hx,h]

private theorem project_step (F : Finset Lab) (S : Finset ℕ) (y D : ℕ) (N : Lab → Finset ℕ)
    (menu : ∀ f∈F, f y∈N (trim S f)) (cap : ∀ g, (N g).card≤D) :
    (F.image (trim (insert y S))).card ≤ (F.image (trim S)).card * D := by
  let T := insert y S
  have proj (f) : trim S (trim T f) = trim S f := trim_eq.mpr fun x hx ↦ if_pos (mem_insert_of_mem hx)
  apply fiber_upper _ (trim S) _ _ _
  · intro g hg; obtain ⟨f,hf,rfl⟩ := mem_image.mp hg; rw [proj]; exact mem_image_of_mem _ hf
  · intro g _; apply (card_le_card_of_injOn (t:=N g) (fun f : Lab ↦ f y) ?_ ?_).trans (cap _)
    · intro z hz; obtain ⟨hz,eq⟩ := mem_filter.mp hz; obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
      rw [proj] at eq; simpa [trim,← eq] using menu f hf
    · intro u hu v hv e; obtain ⟨hu,eu⟩ := mem_filter.mp hu; obtain ⟨hv,ev⟩ := mem_filter.mp hv
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hu; obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      apply trim_eq.mpr; intro x hx; rcases mem_insert.mp hx with rfl|hx
      · simpa [trim] using e
      · exact trim_eq.mp ((proj f).symm.trans (eu.trans (ev.symm.trans (proj a)))) x hx

/-- Removing root leaves does not disconnect the remaining private vertices:
put each leaf into the cut exactly when its parent is already there. -/
theorem core_cut {P : Form} (ht : P.Tree)
    (leaf : ∀ x∈P.roots, ∃ y∈P.inner, ∀ z, P.Join x z ↔ z=y)
    {S : Finset ℕ} (hs : S ⊂ P.inner) (hn : S.Nonempty) :
    ∃ x∈S, ∃ y∈P.inner \ S, P.Join x y := by
  let A := S ∪ P.roots.filter fun r ↦ ∃ x∈S, P.Join r x
  have hsub := (Finset.ssubset_iff_subset_ne.mp hs).1
  obtain ⟨y,hy,hy'⟩ := exists_of_ssubset hs
  have into : A ⊆ P.verts := union_subset (hsub.trans sdiff_subset) ((filter_subset ..).trans ht.1.1)
  have out : y∉A := fun h ↦ (mem_sdiff.mp hy).2 (mem_filter.mp ((mem_union.mp h).resolve_left hy')).1
  obtain ⟨u,hu,v,hv,he⟩ := ht.2.1 A (Finset.ssubset_iff_subset_ne.mpr ⟨into,fun e ↦ out (e ▸ (mem_sdiff.mp hy).1)⟩)
    (hn.mono subset_union_left)
  obtain ⟨hv,ho⟩ := mem_sdiff.mp hv
  have us : u∈S := by
    rcases mem_union.mp hu with hu|hu; · exact hu
    obtain ⟨hr,x,hx,hj⟩ := mem_filter.mp hu
    obtain ⟨p,_,all⟩ := leaf u hr
    exact (ho (mem_union_left _ (((all x).mp hj).trans ((all v).mp he).symm ▸ hx))).elim
  have nroot : v∉P.roots := fun h ↦ ho (mem_union_right _ (mem_filter.mpr ⟨h,u,us,he.symm⟩))
  exact ⟨u,us,v,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,nroot⟩,fun h ↦ ho (mem_union_left _ h)⟩,he⟩

/-- Number of different private cores, not the size of a fiber *above* one
core. Explore a cut in the remaining connected set and use the row degree bound. -/
theorem core_count {P : Form} {H : Host} {o D} {F : Finset Lab} (ht : P.Tree)
    (leaf : ∀ x∈P.roots, ∃ y∈P.inner, ∀ z, P.Join x z ↔ z=y) (hn : P.inner.Nonempty)
    (hD : ∀ x, (H.nb x).card ≤ D) (hF : F ⊆ rows P H o) :
    (F.image (trim P.inner)).card ≤ H.verts.card * D^(P.inner.card-1) := by
  have grow (S : Finset ℕ) (sub : S⊆P.inner) (ne : S.Nonempty) :
      (F.image (trim P.inner)).card ≤ (F.image (trim S)).card * D^(P.inner.card-S.card) := by
    refine strongDownwardInduction (p:=fun T ↦ T⊆P.inner → T.Nonempty →
      (F.image (trim P.inner)).card ≤ (F.image (trim T)).card * D^(P.inner.card-T.card))
      (n:=P.inner.card) ?_ S (card_le_card sub) sub ne
    intro T ih _ hsub hne
    by_cases eq : T=P.inner
    · simp [eq]
    obtain ⟨x,hx,y,hy,hj⟩ := core_cut ht leaf (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,eq⟩) hne
    obtain ⟨hyv,hyn⟩ := mem_sdiff.mp hy
    have isub := insert_subset hyv hsub
    have ih' := ih (card_le_card isub) (ssubset_insert hyn) isub (insert_nonempty ..)
    have step := project_step F T y D (fun g ↦ H.nb (g x)) (by
      intro f hf; have fit := row_fits (hF hf)
      change f y ∈ H.nb (trim T f x); rw [show trim T f x = f x from if_pos hx]; exact mem_filter.mpr ⟨(fit.2.1 y (mem_sdiff.mp hyv).1).1,fits_join fit hj⟩) (fun g ↦ hD (g x))
    have he := card_le_card isub; rw [card_insert_of_notMem hyn] at he
    have exp : P.inner.card - T.card = 1 + (P.inner.card-(insert y T).card) := by rw [card_insert_of_notMem hyn]; omega
    rw [exp,pow_add,pow_one,← mul_assoc]; exact ih'.trans (Nat.mul_le_mul_right _ step)
  obtain ⟨x,hx⟩ := hn
  have start : (F.image (trim {x})).card ≤ H.verts.card := by
    apply card_le_card_of_injOn (fun g : Lab ↦ g x)
    · intro g hg; obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
      simpa [trim] using ((row_fits (hF hf)).2.1 x (mem_sdiff.mp hx).1).1
    · rintro _ hu _ hv e; obtain ⟨f,_,rfl⟩ := mem_image.mp hu; obtain ⟨g,_,rfl⟩ := mem_image.mp hv
      apply trim_eq.mpr; simpa [trim] using e
  simpa using (grow {x} (singleton_subset_iff.mpr hx) (singleton_nonempty _)).trans (Nat.mul_le_mul_right _ start)

lemma max_class {α β : Type*} [DecidableEq β] (F : Finset α) (key : α → β) (ne : F.Nonempty) :
    ∃ g∈F, F.card ≤ (F.image key).card * (F.filter fun f ↦ key f=key g).card := by
  classical
  obtain ⟨v,hv,h⟩ := Wedge.sum_max (F.image key) (ne.image _) (fun v ↦ (F.filter fun f ↦ key f=v).card)
  rw [← card_eq_sum_card_fiberwise (s:=F) (f:=key) (fun f hf ↦ mem_image_of_mem _ hf)] at h
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hv; exact ⟨g,hg,h⟩

/-- A positive mass family has a fixed private core supporting order
`d^#roots` rows. Canonicity of `rows` means these are distinct leaf vectors. -/
theorem dense_core {P : Form} {H : Host} {o K n d C} {F : Finset Lab} (ht : P.Tree)
    (leaf : ∀ x∈P.roots, ∃ y∈P.inner, ∀ z, P.Join x z ↔ z=y) (ne : P.inner.Nonempty)
    (hn : 0<n) (hd : 0<d) (hv : H.verts.card≤n) (hD : ∀ x, (H.nb x).card ≤ K*d)
    (hF : F ⊆ rows P H o) (mass : n*d^P.edges.card ≤ C*F.card) :
    ∃ g∈F, ∃ A⊆F, (∀ f∈A, ∀ x∈P.inner, f x=g x) ∧
      d^P.roots.card ≤ (C*K^(P.inner.card-1))*A.card := by
  have pos := lt_of_lt_of_le (Nat.mul_pos hn (pow_pos hd _)) mass
  obtain ⟨g,hg,hm⟩ := max_class F (trim P.inner) (card_pos.mp (Nat.pos_of_mul_pos_left pos))
  let A := F.filter fun f ↦ trim P.inner f=trim P.inner g
  refine ⟨g,hg,A,filter_subset ..,fun f hf ↦ trim_eq.mp (mem_filter.mp hf).2,?_⟩
  let t := P.inner.card-1
  have count := (core_count ht leaf ne hD hF).trans (Nat.mul_le_mul_right _ hv)
  have h := mass.trans (Nat.mul_le_mul_left C (hm.trans (Nat.mul_le_mul_right A.card count)))
  have he : P.edges.card = t+P.roots.card := by
    have v := ht.2.2; have c := card_sdiff_add_card_eq_card ht.1.1; change P.inner.card + _ = _ at c
    have := card_pos.mpr ne; dsimp only [t]; omega
  rw [he,pow_add,mul_pow] at h
  apply Nat.le_of_mul_le_mul_left (c:=n*d^t) _ (Nat.mul_pos hn (pow_pos hd _))
  simpa only [t,mul_assoc,mul_comm,mul_left_comm] using h

/-- Once the core is fixed, each named tip has its own pool of at most `Kd`
labels. Freeze any set of tips by averaging; the other leaves retain product density. -/
theorem freeze_tips {P : Form} {H : Host} {o K d C} {A : Finset Lab} {core : Lab}
    (hv : P.roots ⊆ P.verts) (leaf : ∀ x∈P.roots, ∃ y∈P.inner, P.Join x y)
    (hd : 0<d) (hD : ∀ x, (H.nb x).card ≤ K*d) (hA : A ⊆ rows P H o)
    (fixed : ∀ f∈A, ∀ x∈P.inner, f x=core x) (mass : d^P.roots.card ≤ C*A.card)
    {tips : Finset ℕ} (htips : tips ⊆ P.roots) :
    ∃ g∈A, ∃ B⊆A, (∀ f∈B, ∀ x∈tips, f x=g x) ∧
      d^(P.roots.card-tips.card) ≤ C*K^tips.card*B.card := by
  have count (T : Finset ℕ) (sub : T ⊆ P.roots) : (A.image (trim T)).card ≤ (K*d)^T.card := by
    induction T using Finset.induction_on with
    | empty =>
      rw [card_empty,pow_zero,card_le_one]; intro u hu v hv
      obtain ⟨_,_,rfl⟩ := mem_image.mp hu; obtain ⟨_,_,rfl⟩ := mem_image.mp hv
      apply trim_eq.mpr; simp
    | @insert y T hy ih =>
      obtain ⟨hr,hs⟩ := insert_subset_iff.mp sub
      obtain ⟨z,hz,hj⟩ := leaf y hr
      rw [card_insert_of_notMem hy,pow_succ]
      apply (project_step A T y _ (fun _ ↦ H.nb (core z)) ?_ (fun _ ↦ hD _)).trans (Nat.mul_le_mul_right _ (ih hs))
      intro f hf; rw [← fixed f hf z hz]; have fit := row_fits (hA hf)
      exact mem_filter.mpr ⟨(fit.2.1 _ (hv hr)).1,(fits_join fit hj).symm⟩
  have pos := (pow_pos hd _).trans_le mass
  obtain ⟨g,hg,h⟩ := max_class A (trim tips) (card_pos.mp (Nat.pos_of_mul_pos_left pos))
  let B := A.filter fun f ↦ trim tips f=trim tips g
  refine ⟨g,hg,B,filter_subset ..,fun _ hf ↦ trim_eq.mp (mem_filter.mp hf).2,?_⟩
  have hm := mass.trans (Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_right B.card (count tips htips))))
  have eq := Nat.sub_add_cancel (card_le_card htips)
  rw [← eq,pow_add] at hm
  apply Nat.le_of_mul_le_mul_right (c:=d^tips.card) _ (pow_pos hd _)
  simpa only [eq,mul_pow,mul_assoc,mul_comm,mul_left_comm] using hm

end
end SC.Guards
