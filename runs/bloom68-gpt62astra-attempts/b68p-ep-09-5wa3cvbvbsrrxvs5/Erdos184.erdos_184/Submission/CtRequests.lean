import Submission.CtTours
import Submission.CtQuot

/-! The endpoint ledger. Each *endpoint occurrence* of a nontrivial join is injected into
its own remaining external link, including joins requested by a quotient partition. -/
namespace EG.Ct.Board
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] (Z : Board V) (T : Parts Z.Q)

abbrev At := Σ c, Fin (T.tour c).n
abbrev label (a : Z.At T) := (T.tour a.1).v a.2

def nbr (a : Z.At T) : Bool → Z.Lab
  | false => (T.tour a.1).v (rot.symm a.2)
  | true => (T.tour a.1).v (rot a.2)

theorem nbr_adj (a : Z.At T) (t : Bool) : Z.Q.Adj (Z.label T a) (Z.nbr T a t) := by
  cases t
  · simpa [label,nbr] using ((T.tour a.1).step (rot.symm a.2)).symm
  · exact (T.tour a.1).step _

def contact : Z.Lab → Z.B × V
  | some y => (Z.port y.val,y.val)
  | none => (Z.base,Z.base.val)

@[simp] theorem contact_fst (y : Z.Lab) : (Z.contact y).1.val = Z.foot none y := by cases y <;> rfl

theorem contact_info {y} (h : Z.Q.Adj none y) : Z.contact y ∈ Z.tiles.rem ∧ Z.proj (Z.contact y).2 = y := by
  cases y with
  | none => exact h.elim
  | some y => exact ⟨Z.port_mem h,Z.proj_keep y⟩

def pin (a : Z.At T) (t : Bool) := Z.contact (Z.nbr T a t)
def wants (a : Z.At T) := Z.label T a = none ∧ (Z.pin T a false).1 ≠ (Z.pin T a true).1
abbrev Need := {a : Z.At T // Z.wants T a}
abbrev Req := Z.Need T ⊕ Z.W

theorem need_cycle_inj : Function.Injective (fun r : Z.Need T => r.val.1) := by
  rintro ⟨⟨c,i⟩,hi⟩ ⟨⟨d,j⟩,hj⟩ eq; change c = d at eq; subst d
  exact Subtype.ext (congrArg (Sigma.mk c) ((T.tour c).v.injective (hi.1.trans hj.1.symm)))

theorem pin_info (r : Z.Need T) (t : Bool) : Z.pin T r.val t ∈ Z.tiles.rem ∧
    Z.proj (Z.pin T r.val t).2 = Z.nbr T r.val t := Z.contact_info (r.property.1 ▸ Z.nbr_adj T r.val t)

private theorem pin_edge (r : Z.Need T) (t : Bool) :
    ∃ i, (T.tour r.val.1).edge i = s(none,Z.nbr T r.val t) := by
  have hh : (T.tour r.val.1).v r.val.2 = none := r.property.1
  cases t
  · refine ⟨rot.symm r.val.2,?_⟩; simp [Tour.edge,nbr,hh,Sym2.eq_swap]
  · exact ⟨r.val.2,by simp [Tour.edge,nbr,hh]⟩

theorem pin_inj : Function.Injective (fun rt : Z.Need T × Bool => Z.pin T rt.1.val rt.2) := by
  intro ⟨r,t⟩ ⟨r',t'⟩ eq
  have nn := congrArg (fun e : Z.B × V => Z.proj e.2) eq
  change Z.proj (Z.pin T r.val t).2 = Z.proj (Z.pin T r'.val t').2 at nn
  rw [(Z.pin_info T r t).2,(Z.pin_info T r' t').2] at nn
  obtain ⟨i,hi⟩ := Z.pin_edge T r t; obtain ⟨j,hj⟩ := Z.pin_edge T r' t'
  have cc := congrArg Sigma.fst (T.cinj (a₁ := ⟨r.val.1,i⟩) (a₂ := ⟨r'.val.1,j⟩)
    (hi.trans ((congrArg (fun a => s(none,a)) nn).trans hj.symm)))
  have rr := Z.need_cycle_inj T cc
  subst r'; congr 1
  cases t <;> cases t' <;> first | rfl | exact (r.property.2 (congrArg Prod.fst eq)).elim | exact (r.property.2 (congrArg Prod.fst eq.symm)).elim

def nextW (w : Z.W) : Z.W := ⟨w.1,rot w.2⟩

theorem nextW_inj : Function.Injective Z.nextW := by
  intro ⟨k,i⟩ ⟨l,j⟩ eq; obtain rfl : k=l := congrArg Sigma.fst eq
  exact congrArg (Sigma.mk k) (rot.injective (sigma_mk_injective (β := fun k => Fin (Z.tiles.n k)) eq))

def occurrence (w : Z.W) : Bool → Z.W × Bool
  | false => (w,true)
  | true => (Z.nextW w,false)

theorem occurrence_inj : Function.Injective (fun wt : Z.W × Bool => Z.occurrence wt.1 wt.2) := by
  rintro ⟨w,_|_⟩ ⟨v,_|_⟩ h <;> simp_all [occurrence,Z.nextW_inj.eq_iff]

def wire : Z.Req T → Bool → Z.B × V
  | .inl r,t => Z.pin T r.val t
  | .inr w,t => Z.link (Z.occurrence w t).1 (Z.occurrence w t).2

abbrev x (r : Z.Req T) := (Z.wire T r false).1
abbrev y (r : Z.Req T) := (Z.wire T r true).1

theorem wire_mem (r : Z.Req T) (t) : Z.wire T r t ∈ low Z.B (links Z.F Z.B) Z.P := by
  cases r with
  | inl r => exact Z.tiles.rem_sub (Z.pin_info T r t).1
  | inr w => exact (Z.link_mem ..).1

theorem wire_inj : Function.Injective (fun rt : Z.Req T × Bool => Z.wire T rt.1 rt.2) := by
  rintro ⟨r,t⟩ ⟨j,u⟩ eq; cases r <;> cases j
  case inl.inl a b =>
    exact congrArg (fun rt : Z.Need T × Bool => ((Sum.inl rt.1 : Z.Req T),rt.2))
      (Z.pin_inj T (a₁ := (a,t)) (a₂ := (b,u)) eq)
  case inl.inr a w =>
    change Z.pin T a.val t = Z.link (Z.occurrence w u).1 (Z.occurrence w u).2 at eq
    exact ((Z.link_mem (Z.occurrence w u).1 (Z.occurrence w u).2).2 (eq ▸ (Z.pin_info T a t).1)).elim
  case inr.inl w a =>
    change Z.link (Z.occurrence w t).1 (Z.occurrence w t).2 = Z.pin T a.val u at eq
    exact ((Z.link_mem (Z.occurrence w t).1 (Z.occurrence w t).2).2 (eq.symm ▸ (Z.pin_info T a u).1)).elim
  case inr.inr w v =>
    have h := Z.tiles.link_inj (a₁ := Z.occurrence w t) (a₂ := Z.occurrence v u) eq
    exact congrArg (fun wt : Z.W × Bool => ((Sum.inr wt.1 : Z.Req T),wt.2))
      (Z.occurrence_inj (a₁ := (w,t)) (a₂ := (v,u)) h)

theorem ends (r : Z.Req T) : Z.x T r ≠ Z.y T r ∧ Z.x T r ∉ Z.P ∧ Z.y T r ∉ Z.P := by
  refine ⟨?_,(Z.low_info (Z.wire_mem T r false)).1,(Z.low_info (Z.wire_mem T r true)).1⟩
  cases r with
  | inl r => exact r.property.2
  | inr w => intro h; exact Bool.noConfusion (congrArg Prod.snd (Z.tiles.tip_inj w.1
      (a₁ := (w.2,true)) (a₂ := (rot w.2,false)) h))

theorem number : Fintype.card (Z.Req T) ≤ (links Z.F Z.B).card := by
  apply le_trans _ (Fintype.card_coe (links Z.F Z.B)).le
  exact Fintype.card_le_of_injective (fun r : Z.Req T => (⟨Z.wire T r false,(mem_filter.mp (Z.wire_mem T r false)).1⟩ : links Z.F Z.B))
    (fun i j h => congrArg Prod.fst (Z.wire_inj T (a₁ := (i,false)) (a₂ := (j,false)) (congrArg Subtype.val h)))

theorem load (v : Z.B) : (univ.filter fun r => Z.x T r = v ∨ Z.y T r = v).card ≤
    (row Z.B (low Z.B (links Z.F Z.B) Z.P) v).card := by
  let t (r : Z.Req T) := if Z.x T r = v then false else true
  apply card_le_card_of_injOn (fun r => Z.wire T r (t r))
  · intro r hr; refine mem_filter.mpr ⟨Z.wire_mem T r _,?_⟩
    rcases (mem_filter.mp hr).2 with h | h
    · simpa [t,h] using h
    · by_cases h' : Z.x T r = v
      · simpa [t,h'] using h'
      · simpa [t,h'] using h
  · exact fun r _ q _ h => congrArg Prod.fst (Z.wire_inj T (a₁ := (r,t r)) (a₂ := (q,t q)) h)

abbrev Key := Z.Need T ⊕ Fin (3*Z.B.card)
def key : Z.Req T → Z.Key T
  | .inl r => .inl r
  | .inr w => .inr w.1

def batch (r : Z.Req T) := ((Fintype.equivFin (Z.Key T)) (Z.key T r)).val

theorem eq_key {i j} (h : Z.batch T i = Z.batch T j) : Z.key T i = Z.key T j :=
  (Fintype.equivFin _).injective (Fin.ext h)

theorem batch_cap (hM : 0 ≤ Z.M) (k : ℕ) :
    ((univ.filter fun r => Z.batch T r = k).card : ℝ) ≤ 2+Z.M/Z.B.card := by
  classical
  let S := univ.filter fun r => Z.batch T r = k
  have h0 : 0 ≤ Z.M/(Z.B.card : ℝ) := div_nonneg hM (by positivity)
  rcases S.eq_empty_or_nonempty with he | ⟨r,hr⟩
  · change (S.card : ℝ) ≤ _; rw [he,card_empty,Nat.cast_zero]; linarith
  have same : ∀ j ∈ S, Z.key T j = Z.key T r := fun j hj => Z.eq_key T ((mem_filter.mp hj).2.trans (mem_filter.mp hr).2.symm)
  cases r with
  | inl a =>
    have sub : S ⊆ {Sum.inl a} := by
      rintro (b|w) h <;> simpa [key] using same _ h
    have := card_le_card sub
    have hh : (S.card : ℝ) ≤ 1 := by exact_mod_cast (by simpa only [card_singleton] using this : S.card ≤ 1)
    change (S.card : ℝ) ≤ _; linarith
  | inr w =>
    let f (i : Fin (Z.tiles.n w.1)) := (Sum.inr (⟨w.1,i⟩ : Z.W) : Z.Req T)
    have sub : S ⊆ univ.image f := by
      rintro (a|⟨l,i⟩) h
      · simpa [key] using same _ h
      · have hh : l = w.1 := Sum.inr.inj (same _ h)
        subst l; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have h : S.card ≤ Z.tiles.n w.1 := (card_le_card sub).trans (by simpa using (card_image_le (s := univ) (f := f)))
    exact le_trans (by exact_mod_cast h) (Z.tiles.cap _)

theorem distinct (i j : Z.Req T) (hn : i ≠ j) (hb : Z.batch T i = Z.batch T j) :
    Disjoint ({Z.x T i,Z.y T i} : Finset _) {Z.x T j,Z.y T j} := by
  have hh := Z.eq_key T hb
  cases i <;> cases j <;> simp only [key,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at hh
  case inl.inl r r' => exact (hn (congrArg Sum.inl hh)).elim
  case inr.inr w w' =>
    rcases w with ⟨k,i⟩; rcases w' with ⟨l,j⟩; dsimp at hh; subst l
    have hij : i ≠ j := fun he => hn (he ▸ rfl)
    apply Finset.disjoint_left.mpr
    intro v hv hw
    simp only [mem_insert,mem_singleton] at hv hw
    change v = Z.tiles.tip k i true ∨ v = Z.tiles.tip k (rot i) false at hv
    change v = Z.tiles.tip k j true ∨ v = Z.tiles.tip k (rot j) false at hw
    rcases hv with rfl|rfl <;> rcases hw with h|h
    · exact hij (congrArg Prod.fst (Z.tiles.tip_inj k (a₁ := (i,true)) (a₂ := (j,true)) h))
    · exact Bool.noConfusion (congrArg Prod.snd (Z.tiles.tip_inj k (a₁ := (i,true)) (a₂ := (rot j,false)) h))
    · exact Bool.noConfusion (congrArg Prod.snd (Z.tiles.tip_inj k (a₁ := (rot i,false)) (a₂ := (j,true)) h))
    · exact hij (rot.injective (congrArg Prod.fst (Z.tiles.tip_inj k (a₁ := (rot i,false)) (a₂ := (rot j,false)) h)))
end
end EG.Ct.Board
