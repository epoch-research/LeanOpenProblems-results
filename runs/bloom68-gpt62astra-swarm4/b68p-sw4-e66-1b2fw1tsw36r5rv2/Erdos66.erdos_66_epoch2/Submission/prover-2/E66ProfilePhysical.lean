import Submission.E66ProfileDeck

/-! Equal physical decks transport actual smooth carrier pairs with identical
literal ordered keys. No restrictions on the externally fixed shift table. -/
set_option autoImplicit false
noncomputable section
namespace E66ProfilePhysical
open E66Layout E66Cohort E66PrimeChart E66CarryProduct Finset
open scoped Classical
variable {req : Requests} (F : Factory req) (z : Policy)
abbrev chart (s t : ℕ) : Atlas := ⟨F.physical z,s,t⟩

theorem tag_dvds (s t : ℕ) : (F.physical z).tagMod s ∣ (chart F z s t).M ∧ (F.physical z).tagMod t∣(chart F z s t).M := by
  change 2^(F.tag (F.schedule.roundOf s)) ∣ 2^(max (2^(F.tag (F.schedule.roundOf s))).log2 (2^(F.tag (F.schedule.roundOf t))).log2) ∧ _
  simp only [Nat.log2_two_pow]
  exact ⟨pow_dvd_pow _ (le_max_left ..),by
    change 2^(F.tag (F.schedule.roundOf t)) ∣ 2^(max (2^(F.tag (F.schedule.roundOf s))).log2 (2^(F.tag (F.schedule.roundOf t))).log2)
    rw [Nat.log2_two_pow,Nat.log2_two_pow]; exact pow_dvd_pow _ (le_max_right ..)⟩

theorem pose_swap (P : Native) (u : Slot) (a b : ℕ) : poses P u a b=poses P u b a := by
  have h (j : ℕ) : trueBit a b j=trueBit b a j := by apply Fin.ext; simp [trueBit,Nat.add_comm]
  apply Prod.ext (h u.stop); apply Fin.ext
  change (P.pad u a+P.pad u b+(trueBit a b u.start).val)/_= _
  rw [h u.start,Nat.add_comm (P.pad u a)]; rfl

structure SameEnd (P : SitePlan) (τ : Shift) (s a c : ℕ) : Prop where
  idx : P.idx s c=P.idx s a
  key : P.keyAt s c=P.keyAt s a
  allowed : P.allowedAt τ s c

/-- The era and interval checks are made at the next layer. Here the two
fixed snapshots need not even be consecutive. -/
theorem paired {s t n m a b : ℕ} {τ : Shift} (bad : Predicate.Test)
    (h : (chart F z s t).Like F z bad n m) (hab : a+b=n)
    (al : (F.physical z).allowedAt τ s a) (ar : (F.physical z).allowedAt τ t b)
    (sl : Predicate.side (F.physical z) bad s t n a b) (sr : Predicate.side (F.physical z) bad t s n b a) :
    ∃ c d, c+d=m ∧ SameEnd (F.physical z) τ s a c ∧ SameEnd (F.physical z) τ t b d ∧
      Predicate.side (F.physical z) bad s t m c d ∧ Predicate.side (F.physical z) bad t s m d c := by
  let P := F.physical z
  let A := chart F z s t
  have rL : (P.layout s).Regular := F.schedule.layout_regular s
  have rR : (P.layout t).Regular := F.schedule.layout_regular t
  have dL : P.tagMod s∣A.M := (tag_dvds F z s t).1
  have dR : P.tagMod t∣A.M := (tag_dvds F z s t).2
  have sL : A.stable ⊆ (P.layout s).links := fun _ => A.stable_left
  have sR : A.stable ⊆ (P.layout t).links := fun _ => A.stable_right
  obtain ⟨c,d,R⟩ := A.rebuild rL hab h.hi h.raw (by
    intro e
    have he := (mem_filter.mp e.property).2
    apply lift_link F z e.val A.Mpos dL dR hab h.wide he.1 he.2.1 (al e (sL e.property)) (ar e (sR e.property)) _ (h.rows e e.property)
    intro u hu q
    rcases mem_insert.mp hu with rfl|hu
    · exact h.head _ (A.port_mem (e,false)) q
    · obtain rfl := mem_singleton.mp hu; exact h.head _ (A.port_mem (e,true)) q)
  have il : P.idx s c=P.idx s a := (A.idx_eq R.lOff rL sL).symm
  have ir : P.idx t d=P.idx t b := (A.idx_eq R.rOff rR sR).symm
  obtain ⟨tl,tr⟩ := R.tags dL dR
  have pl := Atlas.Rebuilt.pass_colors rL sL R.lOff tl (fun e he => ⟨(R.colored e he).old _,(R.colored e he).colL⟩) al
  have pr := Atlas.Rebuilt.pass_colors rR sR R.rOff tr (fun e he => ⟨(R.colored e he).new _,(R.colored e he).colR⟩) ar
  have kl := Atlas.eq_keyAt il tl (fun u hu => ⟨(R.wrappers rL sL hu).1.1,(R.wrappers rL sL hu).2.1⟩) pl.2
    (fun _ hu => (A.extra_eq R.lOff (mem_union_left _ hu)).symm)
  have kr := Atlas.eq_keyAt ir tr (fun u hu => ⟨(R.wrappers rR sR hu).1.2,(R.wrappers rR sR hu).2.2⟩) pr.2
    (fun _ hu => (A.extra_eq R.rOff (mem_union_right _ hu)).symm)
  refine ⟨c,d,R.sum,⟨il,kl,pl.1⟩,⟨ir,kr,pr.1⟩,?_,?_⟩
  · exact Atlas.side_transfer A rfl rfl bad dL dR hab R.sum (A.wide_eq R.lOff)
      (fun u hu => ⟨(R.wrappers rL sL hu).2.1.symm,h.target_rep rL sL hu⟩)
      (fun _ hu => (R.poses_eq rL rL sL (le_max_left ..) hu).symm) h.left sl
  · exact Atlas.side_transfer A rfl rfl bad dR dL (by omega) (by have := R.sum; omega) (A.wide_eq R.rOff)
      (fun u hu => ⟨(R.wrappers rR sR hu).2.2.symm,h.target_rep rR sR hu⟩)
      (fun u hu => (pose_swap _ u b a).trans ((R.poses_eq rL rR sR (le_max_right ..) hu).symm.trans (pose_swap _ u c d))) h.right sr

end E66ProfilePhysical
