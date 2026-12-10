import Submission.F96SupportReal
import Submission.SupportDrawings

/-! # Uniform one-role counts on labelled real drawings

The designated supported position in `StarSupport.OneRole` is position 0, whereas in the
physical `F96SupportLift.OnePower` the supported site is the second of the three arguments.
The change of indices below retains every center, including in an empty drawing.
-/

namespace Erdos104.F96OneRole
open Finset Filter F96SupportLift StarSupport

private def plane (p : ℝ × ℝ) : ℂ := ⟨p.1,p.2⟩

private theorem plane_injective : Function.Injective plane := fun _ _ h =>
  Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

private theorem unit_of_dsq {p q : ℝ × ℝ} (hu : dsq p q = 1) : dist (plane q) (plane p) = 1 := by
  rw [dist_comm,Complex.dist_eq_re_im]
  change Real.sqrt (dsq p q) = 1
  simp [hu]

/-- The exact point-count estimate for an arbitrary labelled drawing of the `OneRole` type. -/
theorem oneRole_at {d C h n j : ℕ} (one : OnePower d C h) (hj : 0 < j)
    (hn : C * (j+1)^h ≤ n) : OneRole ℝ d n (n^2 / j) := by
  intro r s A p hp hd hz
  let z := plane ∘ A.site
  let q := plane ∘ A.center
  have zi : Function.Injective z := plane_injective.comp A.injSite
  have qi : Function.Injective q := plane_injective.comp A.injCenter
  let Q : Finset ℂ := univ.image q
  have hQ : Q.card = r := by simp [Q,card_image_of_injective _ qi]
  have pre (x : Q) : ∃ e : Fin r, q e = x := by
    obtain ⟨e,_,he⟩ := mem_image.mp x.property
    exact ⟨e,he⟩
  choose owner howner using pre
  let role (l : Fin 3) (x : Q) := z (s (owner x) l)
  have role_cap (l : Fin 3) : (univ.image (role l)).card ≤ n := calc
    _ ≤ (univ.image z).card := card_le_card <| image_subset_iff.mpr fun _ _ =>
      mem_image_of_mem _ (mem_univ _)
    _ ≤ n := by simpa using (card_image_le (s := univ) (f := z))
  have genuine (x : Q) : Ordinary (role 1 x) (role 0 x) (role 2 x) x := by
    have hdist (j : Fin 3) : dist x.val (role j x) = 1 := by
      rw [← howner x]
      exact unit_of_dsq (A.unit (owner x) j)
    have hi : Function.Injective (fun j => role j x) := zi.comp (A.diffSlots (owner x))
    exact ⟨⟨hi.ne (by decide : (1:Fin 3)≠0), hi.ne (by decide : (1:Fin 3)≠2),
      hi.ne (by decide : (0:Fin 3)≠2)⟩, hdist 1,hdist 0,hdist 2⟩
  have ans := one ⟨p,hp,hd⟩ Q (role 1) (role 0) (role 2) n j hj hn (role_cap 1)
    (role_cap 0) (role_cap 2) genuine (fun x => ⟨Set.mem_univ _, hz (owner x), Set.mem_univ _⟩)
  rw [hQ,mul_comm] at ans
  exact (Nat.le_div_iff_mul_le hj).mpr ans

/-- Both the first-slow quota and the terminal no-all-slow theorem consume this same law. -/
theorem sparse (power : ∀ d, ∃ C h, OnePower d C h) :
    ∀ d k : ℕ, ∀ᶠ n : ℕ in atTop, ∃ m, k*m ≤ n^2 ∧ OneRole ℝ d n m := by
  intro d k
  obtain ⟨C,h,hh⟩ := power d
  filter_upwards [eventually_ge_atTop (C * (k+1+1)^h)] with n hn
  exact ⟨_,(Nat.mul_le_mul_right _ (Nat.le_succ k)).trans (Nat.mul_div_le _ _),
    oneRole_at hh (Nat.succ_pos k) hn⟩

end Erdos104.F96OneRole
