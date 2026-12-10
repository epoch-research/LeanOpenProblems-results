import Submission.F96WallPower
import Submission.F96BadLabelsCheck
import Submission.F96TrimLaw
import Submission.F96TwinLaw

/-! # A growing-degree support obstruction on ordinary finite drawings

Start from three distinct ordinary sites per mark, each on its actual unit circle.
A single fixed orientation of the two free roles makes at least half the chosen pairs
nondiameters. Rich-tail pruning then retains a positive density with uniformly bounded
alternate load. All calls to paired sparsity concern actual local paired subfamilies.
-/

noncomputable section
namespace Erdos104.F96OrdinaryWall

open F96Cleanup F96Cleanup.Stars F96BadLabels F96WallPower F96Packet PinTable F96SupportLift Finset Function
open Classical in
attribute [local instance] propDecidable

variable {E : Type*}

theorem CenterLaw.powered {C d} (h : CenterLaw C d) (D : Stars E) : PoweredTwins D C d := by
  intro H _ N j hj scale ha hb hc
  apply F96BadLabelsCheck.from_center_rule (D := D.restrict H) ha hb hc
  intro Q a b c r x a₁ a₂ a₃ a₄ inj inj' stars
  exact (Nat.le_div_iff_mul_le hj).2 (by simpa only [Nat.mul_comm Q.card j] using h N j hj scale Q a b c r x a₁ a₂ a₃ a₄ inj inj' stars)

def ordinary (a b c q : ℂ) : Prop := (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧ dist q a = 1 ∧ dist q b = 1 ∧ dist q c = 1

private theorem certified {es : Finset E} {a b c q : E → ℂ} (hi : Set.InjOn q es)
    (stars : ∀ e ∈ es, ordinary (a e) (b e) (c e) (q e)) (nd : ∀ e ∈ es, q e ≠ a e+b e-q e) :
    (Stars.mk es a b c q (fun e => a e+b e-q e)).Certified := by
  let D := Stars.mk es a b c q (fun e => a e+b e-q e)
  have A : Actual D := Actual.of_dist (fun e he => (stars e he).1) (fun e he => (stars e he).2) (fun _ _ => rfl) hi
  exact Certified.of_alternate A.genuine nd (fun _ he => A.other he) hi

private theorem cap_of_sub {es H : Finset E} (sub : H ⊆ es) (f : E → ℂ) : (H.image f).card ≤ (es.image f).card :=
  card_le_card (image_subset_image sub)

def WallTest (p0 : ℕ) : Prop := ∀ j J : ℕ, ∃ r0 : ℕ, ∀ r ≥ r0, ∀ {E : Type} (es : Finset E)
  (a b c q : E → ℂ) (n : ℕ), r^p0 ≤ n → (es.image a).card ≤ n → (es.image b).card ≤ n →
  (es.image c).card ≤ n → Set.InjOn q es → (∀ e ∈ es, ordinary (a e) (b e) (c e) (q e)) →
  ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ J*r → (∀ e ∈ es, MvPolynomial.eval ![(b e).re,(b e).im] F = 0) →
  ¬ n^2 ≤ j*es.card

private theorem oriented {C d} (wall : RawWall) (trim : RawTrim) (twin : CenterLaw C d) :
    ∃ p : ℕ, 0 < p ∧ ∀ j J : ℕ, ∃ r0 : ℕ, ∀ r ≥ r0, ∀ {E : Type} (es : Finset E)
      (a b c q : E → ℂ) (n : ℕ), r^p ≤ n → (es.image a).card ≤ n → (es.image b).card ≤ n →
      (es.image c).card ≤ n → Set.InjOn q es → (∀ e ∈ es, ordinary (a e) (b e) (c e) (q e)) →
      (∀ e ∈ es, q e ≠ a e+b e-q e) → ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ J*r →
      (∀ e ∈ es, MvPolynomial.eval ![(b e).re,(b e).im] F = 0) → ¬ n^2 ≤ j*es.card := by
  obtain ⟨p,hp,h⟩ := growing_wall d 10
  refine ⟨p,hp,fun j J => ?_⟩
  obtain ⟨N,M,prune⟩ := trim (2*j)
  obtain ⟨r0,lim⟩ := h C M (20000000000*(2*j+1)) J
  refine ⟨max r0 N,?_⟩
  intro r hr E es a b c q n hn ha hb hc hi stars nd F hf deg van big
  have G := certified hi stars nd
  obtain ⟨H,sub,cost,load⟩ := prune es a b c q n
    (((le_max_right ..).trans hr).trans ((Nat.le_self_pow hp.ne' r).trans hn)) ha hb hc hi G.genuine
  have eq := card_sdiff_add_card_eq_card sub
  have retained : n^2 ≤ (2*j)*H.card := by
    have hi' := Nat.mul_le_mul_left j eq.le
    have he := congrArg (j*·) eq
    rw [Nat.mul_add] at he
    nlinarith only [he,big,cost]
  let D := Stars.mk H a b c q (fun e => a e+b e-q e)
  have G' : D.Certified := G.restrict sub
  apply lim r ((le_max_left ..).trans hr) D n F.totalDegree hn deg G' load (twin.powered D)
  exact wall H a b c q _ _ _ F hf le_rfl (fun e he => van e (sub he)) ((cap_of_sub sub _).trans ha)
    ((cap_of_sub sub _).trans hb) ((cap_of_sub sub _).trans hc) retained (hi.mono sub) G'.genuine

theorem growing {C d} (wall : RawWall) (trim : RawTrim) (twin : CenterLaw C d) : ∃ p0 : ℕ, 0 < p0 ∧ WallTest p0 := by
  obtain ⟨p,hp,h⟩ := oriented wall trim twin
  refine ⟨p,hp,fun j J => ?_⟩
  obtain ⟨r0,lim⟩ := h (2*j) J
  refine ⟨r0,?_⟩
  intro r hr E es a b c q n hn ha hb hc hi stars F hf deg van big
  let A := es.filter (fun e => q e ≠ a e+b e-q e)
  let B := es.filter (fun e => ¬q e ≠ a e+b e-q e)
  have split : A.card+B.card = es.card := card_filter_add_card_filter_not _
  have subA : A ⊆ es := filter_subset ..
  have subB : B ⊆ es := filter_subset ..
  by_cases hd : n^2 ≤ (2*j)*A.card
  · apply lim r hr A a b c q n hn ((cap_of_sub subA _).trans ha) ((cap_of_sub subA _).trans hb)
      ((cap_of_sub subA _).trans hc) (hi.mono subA) (fun e he => stars e (subA he))
      (fun e he => (mem_filter.mp he).2) F hf deg (fun e he => van e (subA he)) hd
  · have hd' : n^2 ≤ (2*j)*B.card := by
      rw [←split,Nat.mul_add] at big
      nlinarith only [big,not_le.mp hd]
    apply lim r hr B c b a q n hn ((cap_of_sub subB _).trans hc) ((cap_of_sub subB _).trans hb)
      ((cap_of_sub subB _).trans ha) (hi.mono subB) _ _ F hf deg (fun e he => van e (subB he)) hd'
    · intro e he
      obtain ⟨⟨ab,ac,bc⟩,qa,qb,qc⟩ := stars e (subB he)
      exact ⟨⟨bc.symm,ac.symm,ab.symm⟩,qc,qb,qa⟩
    · intro e he trans
      have eq := not_not.mp (mem_filter.mp he).2
      apply (stars e (subB he)).1.2.1
      linear_combination trans - eq

theorem filtered {p0 : ℕ} (law : WallTest p0) (j J : ℕ) : ∃ r0 : ℕ, ∀ r ≥ r0, ∀ {E : Type} (es : Finset E)
    (a b c q : E → ℂ) (n : ℕ), r^p0 ≤ n → (es.image a).card ≤ n → (es.image b).card ≤ n →
    (es.image c).card ≤ n → Set.InjOn q es → (∀ e ∈ es, ordinary (a e) (b e) (c e) (q e)) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ J*r →
    j*(es.filter (fun e => MvPolynomial.eval ![(b e).re,(b e).im] F = 0)).card < n^2 := by
  obtain ⟨r0,h⟩ := law j J
  refine ⟨r0,?_⟩
  intro r hr E es a b c q n hn ha hb hc hi stars F hf deg
  let H := es.filter fun e => MvPolynomial.eval ![(b e).re,(b e).im] F = 0
  have sub : H ⊆ es := filter_subset ..
  exact lt_of_not_ge (h r hr H a b c q n hn ((cap_of_sub sub _).trans ha) ((cap_of_sub sub _).trans hb)
    ((cap_of_sub sub _).trans hc) (hi.mono sub) (fun e he => stars e (sub he)) F hf deg (fun _ he => (mem_filter.mp he).2))

end Erdos104.F96OrdinaryWall
end
