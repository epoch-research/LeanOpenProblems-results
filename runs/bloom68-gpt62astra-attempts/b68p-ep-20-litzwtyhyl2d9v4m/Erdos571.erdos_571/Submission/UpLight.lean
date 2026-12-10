import Submission.UpWord

/-! A light family with separated positions gives many compatible middle segments. -/
namespace E571.Up
noncomputable section
open Function Finset SimpleGraph
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {k l A : ℕ}

/-- All factors up to length `j` have bounded endpoint multiplicity, at each offset. -/
def Flat (s : Finset (Word V l)) (j A : ℕ) : Prop :=
  ∀ r i, r+i ≤ l → i ≤ j → ∀ xy, (fib (s.image (seg r i)) ends xy).card ≤ A

theorem Flat.mono {s t : Finset (Word V l)} {j A : ℕ} (h : Flat s j A) (ht : t ⊆ s) : Flat t j A :=
  fun r i hr hi xy => (card_le_card (fib_mono (image_subset_image ht) _ _)).trans (h r i hr hi xy)

theorem Flat.seg {s : Finset (Word V l)} {u : Finset (Word V k)} {j A r : ℕ} (h : Flat s j A)
    (hu : u ⊆ s.image (Up.seg r k)) (hk : r+k ≤ l) : Flat u j A := by
  intro t i hti hi xy
  refine (card_le_card (fib_mono (t := s.image (Up.seg (r+t) i)) ?_ _ _)).trans (h _ _ (by omega) hi xy)
  rintro _ hv; obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
  obtain ⟨q,hq,rfl⟩ := mem_image.mp (hu hp); rw [seg_seg _ hti]; exact mem_image_of_mem _ hq

def Layer (c : V → ℕ) (s : Finset (Word V l)) := ∀ p ∈ s, ∀ i ≤ l, c (val p i) = i

theorem Layer.mono {s t : Finset (Word V l)} {c : V → ℕ} (h : Layer c s) (ht : t ⊆ s) : Layer c t :=
  fun p hp => h p (ht hp)

theorem Layer.seg {s : Finset (Word V l)} {c : V → ℕ} (h : Layer c s) {r j : ℕ} (hr : r+j ≤ l) :
    Layer (fun v => c v - r) (s.image (Up.seg r j)) := by
  intro p hp i hi; obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  dsimp only; rw [val_seg _ _ _ _ hi,h q hq _ (by omega)]; omega

theorem Layer.simple {s : Finset (Word V l)} {c : V → ℕ} (h : Layer c s) {p} (hp : p ∈ s) : Injective p := by
  intro i t eq; apply Fin.ext
  have hi := h p hp (i : ℕ) (by omega); have ht := h p hp (t : ℕ) (by omega)
  simp only [val_idx] at hi ht; exact hi.symm.trans ((congrArg c eq).trans ht)

/-- At an internal cut, a path is determined by two factors with prescribed ends. -/
theorem pinned_cut {s : Finset (Word V l)} {a b : V} {i m : ℕ} (hflat : Flat s m A)
    (hend : ∀ p ∈ s, ends p = (a,b)) (hi : i ≤ l) (hm₁ : i ≤ m) (hm₂ : l-i ≤ m) (w : V) :
    (fib s (fun p => val p i) w).card ≤ A*A := by
  let s₁ := fib (s.image (seg 0 i)) ends (a,w)
  let s₂ := fib (s.image (seg i (l-i))) ends (w,b)
  refine (card_le_card_of_injOn (t := s₁ ×ˢ s₂) (fun p => (seg 0 i p,seg i (l-i) p)) ?_ (fun _ _ _ _ h => split_unique (by omega) h)).trans ?_
  · intro p hp; obtain ⟨hps,hw⟩ := mem_fib.mp hp; have he := hend p hps
    exact mem_product.mpr ⟨mem_fib.mpr ⟨mem_image_of_mem _ hps,by simpa [ends,hw] using congrArg (fun z : V × V => (z.1,w)) he⟩,
      mem_fib.mpr ⟨mem_image_of_mem _ hps,by simpa [ends,hw,show i+(l-i) = l by omega] using congrArg (fun z : V × V => (w,z.2)) he⟩⟩
  · rw [card_product]; exact Nat.mul_le_mul (hflat 0 i (by omega) hm₁ _) (hflat i _ (by omega) hm₂ _)

def middle (p : Word V (k+3)) : Word V (k+1) := seg 1 (k+1) p
def pair (p : Word V (k+3)) := ends (middle p)
@[simp] theorem pair_eq (p : Word V (k+3)) : pair p = (val p 1,val p (k+2)) := by simp [pair,middle,ends,show 1+(k+1)=k+2 by omega]

theorem pinned_middle_inj {a b : Word V (k+3)} (h : ends a = ends b) (hm : middle a = middle b) : a = b := by
  apply word_ext; intro i hi
  by_cases h0 : i = 0
  · subst i; exact congrArg Prod.fst h
  by_cases hL : i = k+3
  · subst i; exact congrArg Prod.snd h
  simpa [middle,show i-1 ≤ k+1 by omega,show 1+(i-1)=i by omega] using congrArg (fun p => val p (i-1)) hm

theorem pack_middle {s : Finset (Word V (k+3))} (hflat : Flat s (k+1) A) {a b : V}
    (hend : ∀ p ∈ s, ends p = (a,b)) :
    ∃ t ⊆ s, s.card ≤ t.card * ((1+k*k)*(A+A*A)) ∧ Set.InjOn pair (↑t : Set (Word V (k+3))) ∧
      ∀ p ∈ t, ∀ q ∈ t, ∀ i j : Fin k, val p (i.val+2) = val q (j.val+2) → p = q := by
  let R (p q : Word V (k+3)) := pair p = pair q ∨ ∃ i j : Fin k, val p (i.val+2) = val q (j.val+2)
  have hB (p) (_ : p ∈ s) : (s.filter (R p)).card ≤ (1+k*k)*(A+A*A) := by
    let F : Option (Fin k × Fin k) → Finset (Word V (k+3))
      | none => fib s pair (pair p)
      | some (i,j) => fib s (fun q => val q (j.val+2)) (val p (i.val+2))
    have h1 (i : Option (Fin k × Fin k)) : (F i).card ≤ A+A*A := by
      rcases i with _|⟨i,j⟩
      · refine le_trans ?_ (Nat.le_add_right A _)
        refine (card_le_card_of_injOn middle (t := fib (s.image (seg 1 (k+1))) ends (pair p)) ?_ ?_).trans (hflat 1 _ (by omega) le_rfl _)
        · intro q hq; obtain ⟨hs,hh⟩ := mem_fib.mp hq; exact mem_fib.mpr ⟨mem_image_of_mem _ hs,hh⟩
        · intro q hq u hu hm; exact pinned_middle_inj ((hend _ (mem_fib.mp hq).1).trans (hend _ (mem_fib.mp hu).1).symm) hm
      · exact (pinned_cut hflat hend (by omega) (by omega) (by omega) _).trans (Nat.le_add_left ..)
    have hc : (s.filter (R p)).card ≤ (univ : Finset (Option (Fin k × Fin k))).card * (A+A*A) := by
      apply cover_le (F := F) _ (fun i _ => h1 i)
      intro q hq; obtain ⟨hs,hq⟩ := mem_filter.mp hq
      rcases hq with he|⟨i,j,he⟩
      · exact ⟨none,mem_univ _,mem_fib.mpr ⟨hs,he.symm⟩⟩
      · exact ⟨some (i,j),mem_univ _,mem_fib.mpr ⟨hs,he.symm⟩⟩
    simpa [Nat.add_comm] using hc
  obtain ⟨t,ht,hc,hsep⟩ := pack (s := s) (B := (1+k*k)*(A+A*A)) (R := R) (fun _ _ => Or.inl rfl) (fun a _ b _ h => by
    rcases h with h|⟨i,j,h⟩; exact Or.inl h.symm; exact Or.inr ⟨j,i,h.symm⟩) (fun a ha => by convert hB a ha using 1; congr 1; ext q; simp)
  exact ⟨t,ht,hc,fun _ hp _ hq h => hsep _ hp _ hq (Or.inl h),fun _ hp _ hq i j h => hsep _ hp _ hq (Or.inr ⟨i,j,h⟩)⟩

end
end E571.Up
