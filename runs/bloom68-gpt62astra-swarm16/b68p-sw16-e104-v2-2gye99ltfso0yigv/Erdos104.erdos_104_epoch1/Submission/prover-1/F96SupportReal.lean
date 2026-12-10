import Submission.F96SupportLift
import Submission.F96SupportWallLaw
import Submission.SupportCircleMenu

/-! # Actual fixed-degree geometry join

The real ambiguity and candidate-circle inputs are proved here by importing the
checked f368/f426 theorems. The small `RawWall` signature is realized by f425; this
split join avoids importing the entire wall-trace implementation into the finite core.
-/

noncomputable section
namespace Erdos104.F96SupportLift
open F96Cleanup F96Cleanup.Stars F96WallPower PinTable Finset
open Classical in
attribute [local instance] propDecidable

theorem actual_cover (m : ℕ) : ∃ H, ∀ F : EquationOf m, CartesianCover F.val H := by
  obtain ⟨H,cover⟩ := SupportAmbCover.cartesian_cover m
  exact ⟨H,fun F => cover F.val F.property.1 F.property.2⟩

theorem actual_circles {m : ℕ} (F : EquationOf m) : CircleBound (locus F.val) (2*m) := by
  obtain ⟨B,cap,hit⟩ := SupportCircleMenu.cartesian_menu F.val F.property.1
  rintro q ⟨v,hqv,hv⟩ S hs
  have sub : S ⊆ B (split q) := by
    intro b hb
    exact hit _ v b hv (hs b hb).1 ((onUnit_split_iff_dist ..).2 hqv) ((onUnit_split_iff_dist ..).2 (hs b hb).2)
  exact (card_le_card sub).trans ((cap _).trans (Nat.mul_le_mul_left 2 F.property.2))

theorem actual_geometry (raw : RawWall) (m : ℕ) :
    ∃ H, FixedGeometry m H (2*m) (20000000000*(m+1)^10) 1 := by
  obtain ⟨H,covers⟩ := actual_cover m
  refine ⟨H,fun F => ⟨covers F,actual_circles F,?_⟩⟩
  intro E D n j bars hi eq ha hb hc dense
  simpa only [SweepLaw,pow_one,mul_right_comm (20000000000:ℕ) (j+1) ((m+1)^10)] using
    raw D.es D.a D.b D.c D.q m n j F.val F.property.1 F.property.2 eq ha hb hc dense hi bars

theorem three_to_one_of_raw_wall (raw : RawWall) (base : ∀ m, ∃ C h, ThreePower m C h) :
    (∀ m, ∃ B p, TwoPower m B p) ∧ (∀ m, ∃ B p, OnePower m B p) := by
  apply three_to_one 1 _ base
  intro m
  obtain ⟨H,hH⟩ := actual_geometry raw m
  exact ⟨H,2*m,20000000000*(m+1)^10,hH⟩

theorem PointPower.of_cutoff {P : RoleTest} {B p : ℕ}
    (cutoff : ∀ (Q : Finset ℂ) (a b c : Q → ℂ) (n j : ℕ), 0 < j →
      (univ.image a).card ≤ n → (univ.image b).card ≤ n → (univ.image c).card ≤ n →
      (∀ q, Ordinary (a q) (b q) (c q) q.val) → (∀ q, P (a q) (b q) (c q) q.val) →
      n^2 ≤ j*Q.card → n ≤ B*(j+1)^p) : PointPower P (B+1) p := by
  intro Q a b c n j hj hn ha hb hc stars hp
  by_contra! big
  have cap := cutoff Q a b c n j hj ha hb hc stars hp big.le
  exact (hn.trans cap).not_gt ((Nat.mul_lt_mul_right (Nat.pow_pos (Nat.succ_pos j))).2 (Nat.lt_succ_self B))

theorem OnePower.supported_count {m C h n j : ℕ} (law : OnePower m C h) (F : EquationOf m)
    {E : Type*} (T : Finset E) (a b c q : E → ℂ) (hi : Set.InjOn q T) (hj : 0 < j)
    (large : C*(j+1)^h ≤ n) (ha : (T.image a).card ≤ n) (hb : (T.image b).card ≤ n)
    (hc : (T.image c).card ≤ n) (stars : ∀ e ∈ T, Ordinary (a e) (b e) (c e) (q e)) :
    j*(T.filter fun e => MvPolynomial.eval ![(b e).re,(b e).im] F.val = 0).card ≤ n^2 := by
  classical
  let U := T.filter fun e => MvPolynomial.eval ![(b e).re,(b e).im] F.val = 0
  have sub : U ⊆ T := filter_subset ..
  have lim (f : E → ℂ) := card_le_card (image_subset_image (f := f) sub)
  exact (law F).on_marks U a b c q (hi.mono sub) hj large ((lim _).trans ha) ((lim _).trans hb) ((lim _).trans hc)
    (fun e he => stars e (sub he)) (fun _ he => ⟨Set.mem_univ _,(mem_filter.mp he).2,Set.mem_univ _⟩)

end Erdos104.F96SupportLift
end
