import Submission.Seq

/-! The admissibility filtration on short paths. -/
namespace Erdos571.Seq
open Finset Function
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (bound : ℕ → ℕ)

noncomputable def adm (G : SimpleGraph V) (bound : ℕ → ℕ) (l : ℕ) : Finset (Word V l)  := by
  classical exact Nat.strongRecOn l (motive := fun j => Finset (Word V j)) (fun len prev =>
    (paths G len).filter (fun p => ∀ j : ℕ, ∀ hj : j < len, ∀ off : ℕ, ∀ h : off+j≤len,
    (fibers (prev j hj) (fst (sub p off j h)) (lst (sub p off j h))).card ≤ bound j))

noncomputable def light (l : ℕ) : Finset (Word V l) := by
  classical exact (adm G bound l).filter (fun p => (fibers (adm G bound l) (fst p) (lst p)).card ≤ bound l)

noncomputable def heavy (l : ℕ) : Finset (Word V l) := by classical exact adm G bound l \ light G bound l

variable {G bound} {i j l : ℕ}

@[simp] theorem mem_adm {p : Word V l} : p ∈ adm G bound l ↔ Valid G p ∧
    ∀ j : ℕ, ∀ hj : j < l, ∀ off : ℕ, ∀ h : off+j≤l,
       (fibers (adm G bound j) (fst (sub p off j h)) (lst (sub p off j h))).card ≤ bound j := by
  classical
  conv_lhs => rw [adm, Nat.strongRecOn_eq]
  simp [adm]

@[simp] theorem mem_light {p : Word V l} : p ∈ light G bound l ↔ p ∈ adm G bound l ∧
    (fibers (adm G bound l) (fst p) (lst p)).card ≤ bound l := by
  classical simp only [light,mem_filter]

@[simp] theorem mem_heavy {p : Word V l} : p ∈ heavy G bound l ↔ p ∈ adm G bound l ∧
    bound l < (fibers (adm G bound l) (fst p) (lst p)).card := by
  classical simp only [heavy,mem_sdiff,mem_light,not_and,not_le]; tauto

theorem sub_mem_light_of_adm {p : Word V l} (hp : p∈adm G bound l) (off j : ℕ)
    (h : off+j≤l) (hj : j<l) : sub p off j h ∈ light G bound j := by
  have H := (mem_adm.mp hp)
  refine mem_light.mpr ⟨mem_adm.mpr ⟨H.1.sub _ _ _, ?_⟩, H.2 _ hj off h⟩
  intro j' hj' o ho
  simpa only [sub_sub] using H.2 j' (by omega) (off+o) (by omega)

theorem light_fiber_le (x y : V) : (fibers (light G bound l) x y).card ≤ bound l := by
  classical
  by_cases he : (fibers (light G bound l) x y).Nonempty
  · obtain ⟨p,hp⟩ := he
    obtain ⟨hm, rfl, rfl⟩ := mem_fibers.mp hp
    apply le_trans _ (mem_light.mp hm).2
    apply card_le_card
    intro z hz
    exact mem_fibers.mpr ⟨(mem_light.mp (mem_fibers.mp hz).1).1, (mem_fibers.mp hz).2⟩
  · simpa [Finset.not_nonempty_iff_eq_empty.mp he]

noncomputable def good (G : SimpleGraph V) (bound : ℕ → ℕ) (k l : ℕ) : Finset (Word V l) := by
  classical exact (paths G l).filter (fun p => ∀ j : ℕ, j≤k → ∀off : ℕ, ∀h : off+j≤l, sub p off j h ∈ light G bound j)

@[simp] theorem mem_good {p : Word V l} {k : ℕ} : p ∈ good G bound k l ↔ Valid G p ∧
    ∀ j : ℕ, j≤k → ∀off : ℕ, ∀h : off+j≤l, sub p off j h ∈ light G bound j := by
  classical simp only [good,mem_filter,mem_paths]

theorem exists_heavy_of_not_light {p : Word V l} (hp : Valid G p) (hn : p∉light G bound l) :
    ∃ off j : ℕ, ∃ h : off+j≤l, sub p off j h ∈ heavy G bound j := by
  classical
  induction l using Nat.strong_induction_on with
  | h l ih =>
    by_cases ha : p∈adm G bound l
    · exact ⟨0,l,by omega, by simpa only [sub_whole] using show p∈heavy G bound l from mem_sdiff.mpr ⟨ha,hn⟩⟩
    obtain ⟨j,hj,off,hoff,hh⟩ : ∃j < l, ∃ off : ℕ, ∃h : off+j≤l,
        (fibers (adm G bound j) (fst (sub p off j h)) (lst (sub p off j h))).card > bound j := by
      simpa only [mem_adm, hp, true_and, not_forall, exists_prop, not_le] using ha
    obtain ⟨o',j',h',hh'⟩ := ih j hj (hp.sub off j hoff) (fun he => (Nat.not_le_of_lt hh) (mem_light.mp he).2)
    refine ⟨off+o',j',by omega, ?_⟩
    simpa only [sub_sub] using hh'

theorem exists_heavy_of_not_good {p : Word V l} {k : ℕ} (hp : Valid G p) (hn : p ∉ good G bound k l) :
    ∃ j ≤ k, ∃ off : ℕ, ∃ h : off+j≤l, sub p off j h ∈ heavy G bound j := by
  classical
  obtain ⟨j,hj,off,hoff,hh⟩ : ∃j≤k, ∃off : ℕ, ∃h : off+j≤l, sub p off j h ∉ light G bound j := by
    simpa only [mem_good, hp, true_and, not_forall, exists_prop] using hn
  obtain ⟨o',j',h',hh'⟩ := exists_heavy_of_not_light (hp.sub off j hoff) hh
  exact ⟨j',by omega,off+o', by omega, by simpa only [sub_sub] using hh'⟩

noncomputable def atPos {l : ℕ} (s : Finset (Word V l)) (i : Fin (l+1)) (z : V) : Finset (Word V l) := by
  classical exact s.filter (fun p => p i=z)

@[simp] theorem mem_atPos {s : Finset (Word V l)} {i : Fin (l+1)} {z : V} {p : Word V l} :
    p ∈ atPos s i z ↔ p∈s ∧ p i = z := by classical simp [atPos]

set_option maxHeartbeats 500000 in
theorem interior_bound {x y z : V} {s : Finset (Word V l)} {i : Fin (l+1)}
    (lo : 0 < i.1) (hi : i.1 < l) (ha : ∀ p ∈ s, sub p 0 i.1 (by omega) ∈ light G bound i.1)
    (hb : ∀ p ∈ s, sub p i.1 (l-i.1) (by omega) ∈ light G bound (l-i.1)) :
    (atPos (fibers s x y) i z).card ≤ bound i.1 * bound (l-i.1) := by
  classical
  have ee : i.1+(l-i.1)=l := by omega
  refine le_trans (split_bound _ i.1 (by omega) (fibers (light G bound i.1) x z)
    (fibers (light G bound (l-i.1)) z y) ?_ ?_) (Nat.mul_le_mul (light_fiber_le (G:=G) x z) (light_fiber_le (G:=G) z y))
  · intro p hp
    obtain ⟨hf,hz⟩ := mem_atPos.mp hp
    obtain ⟨hm,hx,hy⟩ := mem_fibers.mp hf
    refine mem_fibers.mpr ⟨ha p hm, ?_, ?_⟩
    · simpa [fst,sub] using hx
    · simpa [lst,sub] using hz
  · intro p hp
    obtain ⟨hf,hz⟩ := mem_atPos.mp hp
    obtain ⟨hm,hx,hy⟩ := mem_fibers.mp hf
    refine mem_fibers.mpr ⟨hb p hm, ?_, ?_⟩
    · simpa [fst,sub] using hz
    · simpa [lst,sub,Fin.last,ee] using hy

end Erdos571.Seq
