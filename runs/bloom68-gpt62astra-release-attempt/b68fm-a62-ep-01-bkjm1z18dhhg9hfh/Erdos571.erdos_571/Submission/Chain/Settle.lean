import Submission.Chain.ArithmeticStripped
import Submission.Chain.Guards
import Submission.Chain.Decode
import Submission.Chain.Wedge
import Submission.Chain.Long

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # The short-pin chain forcing theorem

First force intervals by increasing length in the case in which all short paths
are negligible. In general, restrict successively to dense subgraphs where
this is true for each length and orientation. A failure of this restriction
step gives a persistent path, which itself forces the chain.
-/
namespace SC
open Filter

private theorem within_comp {a b l h s q : ℕ} (hi : Within a b l h) (hj : Within l h s q) :
    Within a b s q := ⟨hi.1.trans hj.1,hj.2.1,hj.2.2.trans hi.2.2⟩

theorem clean_force {W : World} {G : Seq} {k : ℕ} {m : ℕ → ℕ} {l h : ℕ} {o : Bool}
    (hk : 2 ≤ k) (hh : 0 < h) (_hd : W.Dense G) (hB : W.Bounded G)
    (hs : AllSmall W G k) (fit : StripFit W k m l h) : W.Force G (chain k m l h) o := by
  induction h using Nat.strong_induction_on generalizing l with
  | h h ih =>
    by_contra bad
    have sub (s q : ℕ) (wi : Within l h s q) (hq : q < h) : W.Force G (chain k m s q) o :=
      ih q hq wi.2.1 (fun _ _ hj ↦ fit _ _ (within_comp wi hj))
    obtain ⟨H, ref, _, guards⟩ := exists_ref_intGuards_negl hk hB sub bad
    exact decode_contra hk hh ref.1 (Long.bounded_sub hB ref)
      (fun j h₁ h₂ t ↦ Long.negl_sub ref (hs j h₁ h₂ t)) guards fit

private theorem occ_subhost {H G : Host} {P : Form} {b : ℕ} (s : H.Sub G) :
    AnyOcc P H b → AnyOcc P G b := by
  rintro ⟨o, F, fit, comp⟩
  exact ⟨o, F, fun i ↦ Long.fits_sub s (fit i), comp⟩

/-- Every nonempty chain is forced at any scale above the slopes of all its
nonempty intervals. -/
theorem stripped_all (k : ℕ) (m : ℕ → ℕ) (l h : ℕ) (hk : 2≤k) (hh : 0<h) : Stripped k m l h := by
  classical
  intro W G hd hB fit b
  by_contra fail
  have absent := Ultrafilter.eventually_not.mpr fail
  have erased {H : Seq} (ref : W.Ref H G) {j : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k)
      (hs : AllSmall W H (j-1)) (o : Bool) : ∃ J, W.Ref J H ∧ W.Negl J (pathForm j) o := by
    by_contra noref
    have pers : Persistent W H (pathForm j) o := fun J r he ↦ noref ⟨J,r,he⟩
    have hb' := Long.bounded_sub hB ref
    have success : ∀ᶠ i in W.u.toFilter, AnyOcc (chain k m l h) (H i) b := by
      rcases hj.eq_or_lt with rfl | hj
      · exact wedge_persistent hk hh ref.1 hb' pers b
      · exact long hj hjk hk hh ref.1 hb' hs pers b
    obtain ⟨i, a, ho, si⟩ := (absent.and (success.and ref.2)).exists
    exact a (occ_subhost si ho)
  have step (n : ℕ) (hn : n ≤ k) : ∃ H, W.Ref H G ∧ AllSmall W H n := by
    induction n with
    | zero => exact ⟨G,Long.ref_self hd,fun j h₁ h₂ ↦ by omega⟩
    | succ n ih =>
      obtain ⟨H,r,hs⟩ := ih (by omega)
      by_cases hj : 2 ≤ n+1
      · obtain ⟨J,rj,hj₀⟩ := erased r hj hn (by simpa using hs) false
        have hs' : AllSmall W J n := fun j h₁ h₂ t ↦ Long.negl_sub rj (hs j h₁ h₂ t)
        obtain ⟨S,rs,hs₁⟩ := erased (Long.ref_trans rj r) hj hn (by simpa using hs') true
        refine ⟨S,Long.ref_trans rs (Long.ref_trans rj r),fun j h₁ h₂ t ↦ ?_⟩
        rcases h₂.eq_or_lt with rfl | h₂
        · cases t with
          | false => exact Long.negl_sub rs hj₀
          | true => exact hs₁
        · exact Long.negl_sub rs (hs' j h₁ (by omega) t)
      · exact ⟨H,r,fun j h₁ h₂ ↦ by omega⟩
  obtain ⟨H,r,hs⟩ := step k le_rfl
  have force := clean_force (o := false) hk hh r.1 (Long.bounded_sub hB r) hs fit
  obtain ⟨i,a,hi,si⟩ := (absent.and ((force H (Long.ref_self r.1) b).and r.2)).exists
  exact a (occ_subhost si ⟨false,hi⟩)

end SC
