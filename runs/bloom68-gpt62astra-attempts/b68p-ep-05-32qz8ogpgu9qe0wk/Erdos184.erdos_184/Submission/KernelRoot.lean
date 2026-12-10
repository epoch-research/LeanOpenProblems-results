import Submission.KernelFan
import Submission.KernelMatch

/-! All edges at unmatched tails of a single owner are paid. Only the matched
tails need to go into the final support estimate. -/
namespace EG184.Kernel
open Finset

structure RootJob (E : ES) (T P : Block) (r : ℕ) where
  used : Block
  partner : ℕ → ℕ
  paid : ES
  sub : used ⊆ T
  matched : ∀ t ∈ used, partner t ∈ P.erase r ∧ s(t,partner t) ∈ E
  unique : Set.InjOn partner used
  inside : paid ⊆ cross E T P
  pay : Pay paid (4*T.card)
  cover : ∀ t ∈ T \ used, ∀ v ∈ P, s(t,v) ∈ E → s(t,v) ∈ paid

/-- One rooted matching job. `T` consists of tails assigned to this owner. -/
theorem root_job (endp : EndPaths ℕ) (E : ES) (T P : Block) (r : ℕ) (hs : Simple E)
    (hr : r ∈ P) (hTP : Disjoint T P) (hroot : ∀ t ∈ T, s(t,r) ∈ E) : Nonempty (RootJob E T P r) := by
  classical
  obtain ⟨D,m,hDP,hmatch,hi,hmax⟩ := matching E r T P
  let U := D.image m
  let X := T \ U
  let B := X ∪ D
  let W := cross E X D
  have hD : D ⊆ P := hDP.trans (erase_subset ..)
  have hrD : r ∉ D := fun h => (mem_erase.mp (hDP h)).1 rfl
  have hm (v) (hv : v ∈ D) : m v ∈ U := mem_image_of_mem _ hv
  have hUT : U ⊆ T := by intro t ht; obtain ⟨v,hv,rfl⟩ := mem_image.mp ht; exact (hmatch _ hv).1
  have hXT : X ⊆ T := sdiff_subset
  have hXU : Disjoint X U := Finset.sdiff_disjoint
  have hDU : Disjoint D U := hTP.symm.mono hD hUT
  have hBU : Disjoint B U := Finset.disjoint_union_left.mpr ⟨hXU,hDU⟩
  have hrT : r ∉ T := fun h => Finset.disjoint_left.mp hTP h hr
  have hrB : r ∉ B := fun h => (mem_union.mp h).elim (fun h => hrT (hXT h)) hrD
  have hWC : W ⊆ cross E T P := cross_mono hXT hD
  let key (v : ℕ) := if v ∈ D then m v else v
  have hX {v} (hv : v ∈ B) (hd : v ∉ D) : v ∈ X := (mem_union.mp hv).resolve_right hd
  have hkey {v} (hv : v ∈ B) : key v ∈ T := by
    by_cases hd : v ∈ D
    · simpa [key,hd] using (hmatch _ hd).1
    · simpa [key,hd] using hXT (hX hv hd)
  have hki : Set.InjOn key B := by
    intro u hu v hv heq
    by_cases hd : u ∈ D <;> by_cases hd' : v ∈ D <;> simp only [key,hd,hd',if_true,if_false] at heq
    · exact hi hd hd' heq
    · exact (Finset.disjoint_left.mp hXU (hX hv hd') (heq ▸ hm _ hd)).elim
    · exact (Finset.disjoint_left.mp hXU (hX hu hd) (heq ▸ hm _ hd')).elim
    · exact heq
  have harm {v} (hv : v ∈ B) {e} (he : e ∈ arm r D m v) :
      ∃ w ∈ P, s(key v,w) ∈ E ∧ e = s(key v,w) ∧ (key v ∈ U ∨ w = r) := by
    by_cases hd : v ∈ D
    · simp only [arm,middle,hd,if_true,List.singleton_append,walk_cons,walk_nil,mem_insert,notMem_empty,or_false] at he
      rcases he with rfl | rfl
      · exact ⟨r,hr,hroot _ (hkey hv),by simp [key,hd,Sym2.eq_swap],Or.inr rfl⟩
      · exact ⟨v,hD hd,by simpa [key,hd] using (hmatch _ hd).2,by simp [key,hd],Or.inl (by simpa [key,hd] using hm _ hd)⟩
    · obtain rfl : e = s(r,v) := by simpa [arm,middle,hd] using he
      exact ⟨r,hr,hroot _ (hkey hv),by simp [key,hd,Sym2.eq_swap],Or.inr rfl⟩
  have haC : B.biUnion (arm r D m) ⊆ cross E T P := by
    intro e he; obtain ⟨v,hv,he⟩ := mem_biUnion.mp he
    obtain ⟨w,hw,hE,rfl,_⟩ := harm hv he
    exact mem_cross.mpr ⟨_,hkey hv,w,hw,hE,rfl⟩
  have haD : (B : Set ℕ).PairwiseDisjoint (arm r D m) := by
    intro u hu v hv hne; apply Finset.disjoint_left.mpr; intro e heu hev
    obtain ⟨w,hw,_,eq,_⟩ := harm hu heu; obtain ⟨z,hz,_,eq',_⟩ := harm hv hev
    rcases Sym2.eq_iff.mp (eq.symm.trans eq') with ⟨h,_⟩ | ⟨h,_⟩
    · exact hne (hki hu hv h)
    · exact Finset.disjoint_left.mp hTP (hkey hu) (h ▸ hz)
  have hWA : ∀ v ∈ B, Disjoint W (arm r D m v) := by
    intro v hv; apply Finset.disjoint_left.mpr; intro e he ha
    obtain ⟨w,hw,_,eq,hkind⟩ := harm hv ha
    obtain ⟨t,ht,u,hu,_,heq⟩ := mem_cross.mp he
    rcases Sym2.eq_iff.mp (heq.trans eq) with ⟨ht',hu'⟩ | ⟨ht',_⟩
    · rcases hkind with hu'' | rfl
      · exact Finset.disjoint_left.mp hXU ht (ht' ▸ hu'')
      · exact hrD (hu' ▸ hu)
    · exact Finset.disjoint_left.mp hTP (hXT ht) (ht' ▸ hw)
  obtain ⟨C,hWC',hCsub,hpay⟩ := spend_fan endp W B _ (hs.mono cross_sub) cross_verts
    (closed_fan r B D U m hBU hrB (fun h => hrT (hUT h)) hm hi) haD hWA
  let Z := X.image fun t => s(t,r)
  let C' := C ∪ (Z \ C)
  have hCC := hCsub.trans (union_subset hWC haC)
  have hZC : Z ⊆ cross E T P := by
    intro e he; obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    exact mem_cross.mpr ⟨t,hXT ht,r,hr,hroot t (hXT ht),rfl⟩
  have hBcard : B.card ≤ T.card := by
    have hu : U.card = D.card := card_image_of_injOn hi
    have hx : X.card = T.card - U.card := card_sdiff_of_subset hUT
    have hu' := card_le_card hUT; have hb : B.card ≤ X.card + D.card := card_union_le ..; omega
  have hZcard : (Z \ C).card ≤ T.card := (card_le_card sdiff_subset).trans (card_image_le.trans (card_le_card hXT))
  have hCpay : Pay C' (4*T.card) := (hpay.add (Pay.singles (Z \ C)) Finset.sdiff_disjoint.symm).mono (by omega)
  have hg : ∀ t ∈ U, ∃ v ∈ D, m v = t := fun _ ht => mem_image.mp ht
  let g (t : ℕ) := if h : t ∈ U then (hg t h).choose else 0
  have hg' {t} (ht : t ∈ U) : g t ∈ D ∧ m (g t) = t := by simpa [g,ht] using (hg t ht).choose_spec
  refine ⟨⟨U,g,C',hUT,?_,?_,union_subset hCC (sdiff_subset.trans hZC),hCpay,?_⟩⟩
  · intro t ht; obtain ⟨hd,he⟩ := hg' ht
    exact ⟨hDP hd, by simpa only [he] using (hmatch _ hd).2⟩
  · intro t ht u hu eq; exact (hg' ht).2.symm.trans ((congrArg m eq).trans (hg' hu).2)
  · intro t ht v hv he
    by_cases hh : v = r
    · subst v; have hz : s(t,r) ∈ Z := mem_image_of_mem _ ht
      by_cases h : s(t,r) ∈ C
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hz,h⟩)
    · have hd := hmax t ht v (mem_erase.mpr ⟨hh,hv⟩) he
      exact mem_union_left _ (hWC' (mem_cross.mpr ⟨t,ht,v,hd,he,rfl⟩))

end EG184.Kernel
