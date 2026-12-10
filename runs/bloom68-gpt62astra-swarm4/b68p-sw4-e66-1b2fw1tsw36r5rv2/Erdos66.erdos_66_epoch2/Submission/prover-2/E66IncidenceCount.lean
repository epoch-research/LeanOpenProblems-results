import Submission.E66IncidenceCalendar
import Submission.E66IncidenceScalar

/-! Incidence on the actual physical comparison. An unchanged compound contributes
two separate narrow common-curve counts, including their own carries and wrappers. -/
noncomputable section
namespace E66Incidence
open E66Layout E66PhysicalGraph E66PhysicalGraph.Comparison
open scoped Classical

private theorem image_le {α β γ : Type*} {S : Set α} {f : α → β} {g : α → γ} (hs : S.Finite)
    (h : ∀ a ∈ S, ∀ b ∈ S, g a=g b → f a=f b) : (f '' S).ncard ≤ (g '' S).ncard := by
  have := (hs.image g).fintype
  let k (r : f '' S) : g '' S := ⟨g r.property.choose,_,r.property.choose_spec.1,rfl⟩
  apply Nat.card_le_card_of_injective k
  intro r s e; apply Subtype.ext; rw [← r.property.choose_spec.2,← s.property.choose_spec.2]
  exact h _ r.property.choose_spec.1 _ s.property.choose_spec.1 (congrArg Subtype.val e)

private theorem join_read {w h a b : ℕ} (i : ℕ) (hw : w=2*h)
    (lo : read ⟨(2*i+0)*h,h⟩ a = read ⟨(2*i+0)*h,h⟩ b)
    (hi : read ⟨(2*i+1)*h,h⟩ a = read ⟨(2*i+1)*h,h⟩ b) : read ⟨i*w,w⟩ a = read ⟨i*w,w⟩ b := by
  subst w
  have h1 := congrArg Fin.val lo; have h2 := congrArg Fin.val hi
  dsimp only [E66PhysicalGraph.read] at h1 h2
  apply Fin.ext
  change (Slot.mk _ (2*h)).value a=(Slot.mk _ (2*h)).value b
  rw [show 2*h=h+h by omega,Slot.value_split,Slot.value_split]
  rw [show i*(h+h)=(2*i+0)*h by ring,show (2*i+0)*h+h=(2*i+1)*h by ring,h1,h2]

namespace Overlay
variable {P : SitePlan} {o n : Row} {w : ℕ} (D : Overlay (P.layout o.t) (P.layout n.t) w) (v : ℕ) (del : Finset Link)

def view (p : D.Part) (a : ℕ) (k : D.Pos p) : Raw w := read ⟨(D.loc p k).val*w,w⟩ a

private theorem twin_bound {U : ℕ} (hu : 0<U) (hd : Erasable (P.layout o.t) (P.layout n.t) del)
    (bd : NativeBounds P o n U) (prod : Products P o n) (s : D.routes.Orbit) {x : D.Node} {h : ℕ}
    (hs : s.val={x}) (hw : w=2*h) (old : TwinAt (P.layout o.t) h x.val (D.p.y x))
    (new : TwinAt (P.layout n.t) h x.val (D.p.y x)) :
    (D.view (.inr s) '' (D.cmp v del).candidates).ncard ≤ (2*U)^(9*Fintype.card (D.Pos (.inr s))) := by
  let G := D.cmp v del
  let e (t : ℕ) := atom h (2*x.val+t) (2*D.p.y x+t)
  have live : D.Live x := s.live (by simp [hs])
  have cap (t : ℕ) (ht : t<2) : (readings (e t) '' G.candidates).ncard ≤ (2*U)^9 := by
    have H := old t ht; have N := new t ht
    have lo : (P.layout n.t).half ≤ (e t).y := by
      rw [D.newHalf,congrArg (D.b * ·) hw]; change D.b*(2*h) ≤ (2*D.p.y x+t)*h
      rw [show D.b*(2*h)=(2*D.b)*h by ring]; exact Nat.mul_le_mul_right _ (by have := live.2; omega)
    exact common_readings hu ⟨Finset.mem_sdiff.mpr ⟨H,fun e => lo.not_gt (hd _ H e)⟩,N,(bd.left _ H).1,(bd.right _ N).1,
      prod_common prod H N⟩ (bd.left _ H).2
  let f (a : ℕ) := (readings (e 0) a,readings (e 1) a)
  have count : (f '' G.candidates).ncard ≤ (2*U)^9*(2*U)^9 := by
    apply (Set.ncard_le_ncard (t := (readings (e 0) '' G.candidates) ×ˢ (readings (e 1) '' G.candidates)) ?_).trans
    · rw [Set.ncard_prod]; exact Nat.mul_le_mul (cap _ (by decide)) (cap _ (by decide))
    · rintro _ ⟨a,ha,rfl⟩; exact ⟨⟨a,ha,rfl⟩,⟨a,ha,rfl⟩⟩
  have eq (m : s.Item) : m.val=x := Finset.mem_singleton.mp (hs ▸ m.property)
  apply (image_le (g := f) G.candidates_finite ?_).trans (count.trans_eq ?_)
  · intro a _ b _ hh; funext k; obtain ⟨h0,h1⟩ := Prod.mk.inj hh
    cases k with
    | inl m =>
      change read ⟨m.val.val*w,w⟩ a = read ⟨m.val.val*w,w⟩ b; rw [eq m]; exact join_read _ hw (congrArg Prod.fst h0) (congrArg Prod.fst h1)
    | inr m =>
      change read ⟨D.p.y m.val.val*w,w⟩ a = read ⟨D.p.y m.val.val*w,w⟩ b; rw [eq m]; exact join_read _ hw (congrArg Prod.snd h0) (congrArg Prod.snd h1)
  · change _ = _^(9*Fintype.card (s.Item ⊕ s.Item)); simp only [Fintype.card_sum,Fintype.card_coe,hs,Finset.card_singleton,← pow_add]

private theorem view_count {U : ℕ} (hu : 0<U) (hd : Erasable (P.layout o.t) (P.layout n.t) del)
    (bd : NativeBounds P o n U) (prod : Products P o n) (p : D.Part) (c : (D.cmp v del).Chart) :
    (D.view p '' (D.cmp v del).fiber c).ncard ≤ (2*U)^(9*Fintype.card (D.Pos p)) := by
  let G := D.cmp v del
  cases p with
  | inl i =>
    let A := D.asPath v del i
    have h := (Block.path A).count hu (D.path_good v del hd bd i) c
    apply (image_le (g := A.obs) (G.fiber_finite c) ?_).trans (h.trans (Nat.pow_le_pow_right (by omega) ?_))
    · intro a _ b _ he; funext k; exact congrArg Prod.fst (congrFun he k)
    · change 4*Fintype.card (Fin (D.pathLen i+1)) ≤ 9*Fintype.card (Fin (D.pathLen i+1)); omega
  | inr s =>
    rcases D.loop_cases s with hs | ⟨x,h,hs,hw,hl,hn⟩
    · let C := D.asCycle v del s
      have good := D.cycle_good v del hd bd prod s hs
      apply (image_le (g := C.obs) (G.fiber_finite c) ?_).trans ((C.count good c).trans ?_)
      · intro a ha b hb he; funext k
        cases k with
        | inl m =>
          have H := (C.recover good ha hb he (D.ord s m)).1
          change read ⟨((D.ord s).symm ((D.ord s) m)).val.val*w,w⟩ a = read ⟨_,w⟩ b at H
          rw [(D.ord s).symm_apply_apply m] at H; exact H
        | inr m =>
          have H := (C.recover good ha hb he (D.ord s m)).2
          change read ⟨D.p.y ((D.ord s).symm ((D.ord s) m)).val.val*w,w⟩ a = read ⟨_,w⟩ b at H
          rw [(D.ord s).symm_apply_apply m] at H; exact H
      · apply (Nat.pow_le_pow_left (by omega : 2≤2*U) _).trans; apply Nat.pow_le_pow_right (by omega)
        change Fintype.card s.Item ≤ 9*Fintype.card (s.Item ⊕ s.Item); rw [Fintype.card_sum]; omega
    · exact (Set.ncard_le_ncard (Set.image_mono (s := G.fiber c) (t := G.candidates) (f := D.view (.inr s))
        (fun _ ha => ha.1)) (G.candidates_finite.image _)).trans (D.twin_bound v del hu hd bd prod s hs hw hl hn)

/-- Ordinary sites, arbitrary fixed addresses/target/shifts, protected old links omitted.
There is no decomposition premise. The exponent uses the old grid only. -/
theorem count {U : ℕ} (hu : 0<U) (hw : wrappers P w ≤ U) (hd : Erasable (P.layout o.t) (P.layout n.t) del)
    (bd : NativeBounds P o n U) (prod : Products P o n) :
    (D.cmp v del).candidates.ncard ≤ (2*U)^(26*D.a+1) := by
  let G := D.cmp v del
  have fit : G.top ≤ G.N*G.w := by change 2*(P.layout o.t).half ≤ 2*D.a*w; rw [D.oldHalf,Nat.mul_assoc]
  have fiber (c : G.Chart) : (G.fiber c).ncard ≤ (2*U)^(9*(2*D.a)) := by
    calc
      _ ≤ ∏ p, (D.view p '' G.fiber c).ncard := by
        apply E66LinkCount.ncard_le_component_prod (G.fiber c) D.view (fun p => D.view p '' G.fiber c) (fun _ _ ha => ⟨_,ha,rfl⟩)
        intro a ha b hb eq; apply eq_of_grid fit ha.1 hb.1
        intro j; obtain ⟨p,k,rfl⟩ := D.covers j; exact congrFun (eq p) k
      _ ≤ ∏ p, (2*U)^(9*Fintype.card (D.Pos p)) := Finset.prod_le_prod' fun p _ => D.view_count v del hu hd bd prod p c
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum,← Finset.mul_sum,D.size]
  have charts : (G.chart '' G.candidates).ncard ≤ 2*(16*wrappers P w)^(2*D.a) := by
    simpa only [Nat.card_eq_fintype_card,card_chart] using (G.chart '' G.candidates).ncard_le_card
  have W : 16*wrappers P w ≤ (2*U)^4 := calc
    _ ≤ 16*U := Nat.mul_le_mul_left _ hw
    _ ≤ 16*U^4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
    _ = _ := by ring
  calc
    _ ≤ (G.chart '' G.candidates).ncard*(2*U)^(9*(2*D.a)) := E66LinkCount.ncard_le_image_mul_fiber _ _ _ (fun c _ => fiber c) G.candidates_finite
    _ ≤ (2*U)*((2*U)^4)^(2*D.a)*(2*U)^(9*(2*D.a)) := Nat.mul_le_mul_right _ (charts.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left W _)))
    _ = _ := by rw [← pow_mul,Nat.mul_assoc,← pow_add,mul_comm (2*U),← pow_succ]; congr 1; omega

/-- The coarse-grid size cannot exceed the number of actual old links. -/
theorem size_le_links (hw : 0<w) : D.a ≤ (P.layout o.t).links.card := by
  have ex (i : Fin D.a) := D.first_at i.val i.isLt
  let f (i : Fin D.a) : (P.layout o.t).links := ⟨(ex i).choose,(ex i).choose_spec.1⟩
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f (by
    intro i j eq; have h := congrArg (fun z : (P.layout o.t).links => z.val.y) eq
    change (ex i).choose.y=(ex j).choose.y at h; rw [(ex i).choose_spec.2,(ex j).choose_spec.2] at h
    exact Fin.ext (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right hw h)))
end Overlay
end E66Incidence
