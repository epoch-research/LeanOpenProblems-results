import Submission.Light.PLRoute

/-! # A capped path from a link pin (including the even full-length exception) -/
namespace PP.PL
open Finset
noncomputable section
open Classical
variable {T : Page} {P : Pin T}

lemma linkTouch {l : Link} (hl : l∈T.links) {s : ℕ} (hs : s< T.k) : Touch T (l.atPos T.k s) (l.atPos T.k (s+1)) :=
  Or.inl (mem_union_right _ (mem_biUnion.mpr ⟨l,hl,mem_image_of_mem _ (mem_range.mpr hs)⟩))

/-- Bound a free run between the nearest pinned positions in either direction
on a single link. If it uses the whole even link its first position is a hub. -/
theorem boxed_run {l : Link} (hl : l∈T.links) (start : l.atPos T.k 0∈P.val) (stop : l.atPos T.k T.k∈P.val)
    {s : ℕ} (hs : s≤ T.k) (free : l.atPos T.k s∉P.val) : Nonempty (Run P) := by
  let q := l.atPos T.k
  let A := (range (s+1)).filter fun i => q i∈P.val; let B := (Icc s T.k).filter fun i => q i∈P.val
  have ha : A.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),start⟩⟩
  have hb : B.Nonempty := ⟨T.k,mem_filter.mpr ⟨mem_Icc.mpr ⟨hs,le_rfl⟩,stop⟩⟩
  let a := A.max' ha; let b := B.min' hb; have am : a∈A := max'_mem _ _; have bm : b∈B := min'_mem _ _
  have aa := mem_range.mp (mem_filter.mp am).1; have bb := mem_Icc.mp (mem_filter.mp bm).1
  have al : a< s := by have hn := (mem_filter.mp am).2; by_contra! hh; exact free ((show a=s by omega) ▸ hn)
  have bl : s< b := by have hn := (mem_filter.mp bm).2; by_contra! hh; exact free ((show b=s by omega) ▸ hn)
  have far : a+(b-a)=b := Nat.add_sub_of_le (by omega)
  refine ⟨{ j := b-a,pos := fun i => q (a+i),long := by omega,size := by omega,
            vertex := fun i hi => page_at_pos hl (show a+i≤ T.k by omega),edge := fun i hi => ?_,inj := ?_,left := ?_,right := ?_,free := ?_,full := ?_ }⟩
  · simpa only [← Nat.add_assoc] using linkTouch hl (show a+i< T.k by omega)
  · intro i hi j hj e; have hh := at_inj l (by omega : a+i≤ T.k) (by omega : a+j≤ T.k) e; omega
  · simpa using (mem_filter.mp am).2
  · rw [far]; exact (mem_filter.mp bm).2
  · intro i hi hj pin; by_cases h : a+i≤ s
    · have hi' : a+i∈A := mem_filter.mpr ⟨mem_range.mpr (by omega),pin⟩; have := le_max' _ _ hi'; change a+i≤ a at this; omega
    · have hi' : a+i∈B := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,pin⟩; have := min'_le _ _ hi'; change b≤ a+i at this; omega
  · intro _ hj even; have H : a=0 := by omega
    cases l <;> simp [q,H,depth,hubDepth,Nat.mul_mod,even]

/-- For a free hub and an outward sequence of actual link positions, take
the nearest internal pin. If no permissible path witness exists, the old pin
can only be one edge short, with even k≥4. -/
theorem internal_exception (no : ¬Nonempty (Run P)) {u : ℕ} (hu : u∈T.hubs) (free : Pos.hub u∉P.val)
    (p : ℕ→Pos) (at0 : p 0=.hub u) (notLeaf : ∀ i≤ T.k, p i≠.direct u)
    (vert : ∀ i≤ T.k, p i∈T.vertices) (edge : ∀ i < T.k, Touch T (p i) (p (i+1)))
    (inj : ∀ i≤ T.k, ∀ j≤ T.k, p i=p j → i=j) {s : ℕ} (hs : 0 < s) (ht : s< T.k) (pin : p s∈P.val) :
    s=T.k-1 ∧ 4≤ T.k ∧ T.k%2=0 := by
  let A := (Icc 1 s).filter fun i => p i∈P.val
  have hsA : s∈A := mem_filter.mpr ⟨mem_Icc.mpr ⟨hs,le_rfl⟩,pin⟩
  let a := A.min' ⟨s,hsA⟩; have hA : a∈A := min'_mem ..; have hh := mem_Icc.mp (mem_filter.mp hA).1
  by_contra bad; apply no
  let q (j : ℕ) := if j=0 then Pos.direct u else p (j-1)
  have yes (j : ℕ) : q (j+1)=p j := by simp [q]
  refine ⟨{ j := a+1,pos := q,long := by omega,size := by omega,vertex := ?_,edge := ?_,inj := ?_,
            left := directPin P hu,right := (yes a).symm ▸ (mem_filter.mp hA).2,free := ?_,full := ?_ }⟩
  · intro i hi; cases i with
    | zero => exact (has_direct ..).mpr hu
    | succ i => rw [yes]; exact vert _ (by omega)
  · intro i hi; cases i with
    | zero => simpa [q,at0] using directTouch hu
    | succ i => rw [yes,yes]; exact edge i (by omega)
  · intro i hi j hj e; cases i <;> cases j
    · rfl
    · simp only [yes] at e; exact (notLeaf _ (by omega) e.symm).elim
    · simp only [yes] at e; exact (notLeaf _ (by omega) e).elim
    · simp only [yes] at e; exact congrArg Nat.succ (inj _ (by omega) _ (by omega) e)
  · intro j hj hlen hpin; rcases Nat.exists_eq_succ_of_ne_zero hj.ne' with ⟨i,rfl⟩; rw [yes] at hpin
    rcases Nat.eq_zero_or_pos i with rfl|h
    · exact free (at0 ▸ hpin)
    · have hi : i∈A := mem_filter.mpr ⟨mem_Icc.mpr ⟨h,by omega⟩,hpin⟩; have h' : a ≤ i := min'_le _ _ hi; omega
  · intro h3 hlen even; exact (bad ⟨by omega,by omega,even⟩).elim

end
end PP.PL
