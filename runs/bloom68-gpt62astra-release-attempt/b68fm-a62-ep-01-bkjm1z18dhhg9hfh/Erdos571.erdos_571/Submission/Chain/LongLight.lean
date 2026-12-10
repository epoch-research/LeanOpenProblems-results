import Submission.Chain.LongSelect

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Proper subpath tests give a constant cap at two ends and one internal
slot. The induction bounds only *admissible* paths, not all paths at a pair. -/
namespace SC.Long
open Finset Filter TreeCount
open scoped Classical
noncomputable section

abbrev Cut := ℕ → Bool → ℕ

def tested (H : Host) (o : Bool) (M : Cut) (j n : ℕ) : Finset Lab :=
  (paths H j o).filter fun f ↦ ∀ a t, 2≤t → t≤n → a+t≤j →
    ¬ Ample (pathForm t) H (phase a o) (M t (phase a o)) (window a t f)

abbrev lit (H : Host) (o : Bool) (M : Cut) (j : ℕ) := tested H o M j j
abbrev admiss (H : Host) (o : Bool) (M : Cut) (j : ℕ) := tested H o M j (j-1)

theorem sub_test {H o M j n f a t} (hf : f ∈ tested H o M j n) (h : a+t≤j) (ht : t≤n) :
    window a t f ∈ lit H (phase a o) M t := by
  obtain ⟨hr,hf⟩ := mem_filter.mp hf; refine mem_filter.mpr ⟨window_row (row_fits hr) h,?_⟩
  intro b u hu hut hbu; rw [window_window hbu,phase_add]
  exact hf _ _ hu (hut.trans ht) (by omega)

theorem ends_agree {j f g} (h : ends j f = ends j g) : rootEq (pathForm j) f g := by
  intro x hx; rcases mem_path_roots.mp hx with rfl|rfl
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem raw_fiber {j H o f M} (hj : 2≤j) (hf : Ample (pathForm j) H o M f) :
    M ≤ (fiber (paths H j o) (ends j) (ends j f)).card := by
  obtain ⟨F,hF,he⟩ := hf
  let u (r : Fin M) := window 0 j (F r)
  have inj : Function.Injective u := by
    intro a b eq; by_contra hn; apply (hF.2 a b hn).2 1 (by simp; omega) 1 (by simp; omega)
    simpa [u,window,show 1≤j by omega] using congrFun eq 1
  have hm (r) : u r ∈ fiber (paths H j o) (ends j) (ends j f) := by
    refine mem_filter.mpr ⟨by simpa [u] using window_row (hF.1 r) (a:=0) (t:=j) (by omega),?_⟩
    simp [u,ends,(he r 0 (by simp)).symm,(he r j (by simp)).symm]
  simpa using card_le_card_of_injOn (s:=univ) u (fun r _ ↦ hm r) inj.injOn

private theorem small_ends {H o j} (hj : j≤1) {S : Finset Lab} (hs : S ⊆ paths H j o) (z) :
    (fiber S (ends j) z).card ≤ 1 := by
  rw [card_le_one]; intro f hf g hg
  obtain ⟨hf,he⟩ := mem_filter.mp hf; obtain ⟨hg,he'⟩ := mem_filter.mp hg
  have h := ends_agree (he.trans he'.symm)
  funext x; by_cases hx : x≤j
  · exact h x (mem_path_roots.mpr (by omega))
  · exact (row_off (hs hf) (by simpa using hx)).trans (row_off (hs hg) (by simpa using hx)).symm

/-- Split at the prescribed internal slot. The two window codes recover a
canonical row even outside its vertex set. -/
theorem split_cap {H o M j n a x} (ha : 0<a ∧ a<j) (hn : j-1≤n) {A : ℕ}
    (cap : ∀ t≤j-1, ∀ b z, (fiber (lit H b M t) (ends t) z).card ≤ A)
    (z : ℕ × ℕ) : (fiber (fiber (tested H o M j n) (ends j) z) (fun f ↦ f a) x).card ≤ A^2 := by
  let t := j-a
  let S := fiber (lit H o M a) (ends a) (z.1,x)
  let T := fiber (lit H (phase a o) M t) (ends t) (x,z.2)
  have ht : a+t=j := by dsimp [t]; omega
  have hm {f} (hf : f ∈ fiber (fiber (tested H o M j n) (ends j) z) (fun f ↦ f a) x) :
      (window 0 a f,window a t f) ∈ S ×ˢ T := by
    obtain ⟨hf,ex⟩ := mem_filter.mp hf; obtain ⟨hf,ez⟩ := mem_filter.mp hf
    have e0 : f 0 = z.1 := congrArg Prod.fst ez; have ej : f j = z.2 := congrArg Prod.snd ez
    exact mem_product.mpr ⟨mem_filter.mpr ⟨by simpa using sub_test (a:=0) (t:=a) hf (by omega) (by omega),
      by simp [ends,window,e0,ex]⟩,mem_filter.mpr ⟨sub_test hf ht.le (by omega),by simp [ends,window,ht,ej,ex]⟩⟩
  have h := card_le_card_of_injOn _ (fun _ hf ↦ hm hf) (by
    intro f hf g hg eq; dsimp only at eq
    have h₁ : window 0 a f = window 0 a g := congrArg Prod.fst eq
    have h₂ : window a t f = window a t g := congrArg Prod.snd eq
    funext i; by_cases hi : i≤a
    · simpa [window,hi] using congrFun h₁ i
    by_cases hj : i≤j
    · have hia : i-a≤t := by omega
      have heq : a+(i-a)=i := by omega
      simpa [window,hia,heq] using congrFun h₂ (i-a)
    have off {v} (hv : v∈fiber (fiber (tested H o M j n) (ends j) z) (fun f ↦ f a) x) : v i=0 :=
      row_off (mem_filter.mp (mem_filter.mp (mem_filter.mp hv).1).1).1 (by simpa using hj)
    exact (off hf).trans (off hg).symm)
  rw [card_product] at h; rw [pow_two]; apply h.trans; exact Nat.mul_le_mul
    (cap a (by omega) o (z.1,x)) (cap t (by omega) (phase a o) (x,z.2))

/-- Uniform in the host, its size and its degree scale. The cap is allowed to
 depend on all the fixed proper-subpath amplitude tests. -/
theorem lit_cap (M : Cut) (n : ℕ) : ∃ A, ∀ (H : Host) t, t≤n → ∀ o z,
    (fiber (lit H o M t) (ends t) z).card ≤ A := by
  induction n with
  | zero => exact ⟨1,fun _ t ht _ z ↦ small_ends (by omega) (filter_subset ..) z⟩
  | succ n ih =>
    obtain ⟨A,ih⟩ := ih
    let t := n+1
    let B := M t false + M t true
    let c := (t+1)*(B*(t+1)*A^2)
    refine ⟨A+1+c,?_⟩; intro H u hu o z
    by_cases he : u=t
    case neg => exact (ih H u (by dsimp [t] at he; omega) o z).trans (by omega)
    subst u
    by_cases ht : t≤1
    · exact (small_ends ht (filter_subset ..) z).trans (by omega)
    let S := fiber (lit H o M t) (ends t) z
    by_contra! large
    have hs : c < S.card := by change A+1+c<S.card at large; omega
    have pick (Q : Finset ℕ) (hQ : Q.card ≤ M t o*(t+1)) : ∃ f∈S, Disjoint (inside t f) Q := by
      have hM : M t o ≤ B := by dsimp [B]; cases o <;> omega
      have hI : (Ioo 0 t).card ≤ t+1 := by simp; omega
      obtain ⟨f,hf,avoid⟩ := miss_of_large (I:=Ioo 0 t) (S:=S) (c:=A^2) (Q:=Q) (fun a ha x _ ↦
        split_cap (mem_Ioo.mp ha) (Nat.sub_le ..) (fun v hv ↦ ih H v (by dsimp [t] at hv; omega)) z) (lt_of_le_of_lt
        (Nat.mul_le_mul hI (Nat.mul_le_mul_right (A^2) (hQ.trans (Nat.mul_le_mul_right _ hM)))) hs)
      exact ⟨f,hf,Finset.disjoint_left.mpr fun v hv ↦ by obtain ⟨a,ha,rfl⟩ := mem_image.mp hv; exact avoid a ha⟩
    obtain ⟨F,hF,hD⟩ := choose_apart (ι:=Fin (M t o)) (inside t) (fun _ f ↦ f∈S) (c:=t+1) (by
      intro _ Q hQ; obtain ⟨f,hf,hd⟩ := pick Q (by simpa using hQ); exact ⟨f,hf,inside_card ..,hd⟩)
    obtain ⟨f,hf⟩ := card_pos.mp (show 0<S.card by omega)
    have test := (mem_filter.mp (mem_filter.mp hf).1).2 0 t (by omega) le_rfl (by omega)
    have row := (mem_filter.mp (mem_filter.mp hf).1).1
    rw [phase_zero,window_full row] at test
    apply test; exact ⟨F,⟨fun i ↦ row_fits (mem_filter.mp (mem_filter.mp (hF i)).1).1,fun i j hn ↦
      ⟨ends_agree ((mem_filter.mp (hF i)).2.trans (mem_filter.mp (hF j)).2.symm),fun x hx y hy e ↦
        (Finset.disjoint_left.mp (hD i j hn)) (mem_image_of_mem _ (mem_Ioo.mpr (mem_path_inner.mp hx)))
          (e ▸ mem_image_of_mem _ (mem_Ioo.mpr (mem_path_inner.mp hy)))⟩⟩,
      fun i ↦ ends_agree ((mem_filter.mp hf).2.trans (mem_filter.mp (hF i)).2.symm)⟩

end
end SC.Long
