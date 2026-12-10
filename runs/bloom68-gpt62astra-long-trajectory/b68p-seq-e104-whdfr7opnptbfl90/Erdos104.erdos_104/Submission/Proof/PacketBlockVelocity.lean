import Submission.Proof.PacketBlock
import Submission.Proof.VelocityReflect

/-! # Actual interface to the two velocity walls
No changes to the reflection argument; consume its lifted formula directly,
without converting to a quantifier-free formula in four real variables.
-/
namespace PacketBlock.Velocity
noncomputable section
open Audit104.VelocityReflect Audit104.VelocityReflect.Format MvPolynomial Finset
open scoped Classical

def pt (z : ℂ) : Plane := ![z.re,z.im]
def cx (x : Plane) : ℂ := ⟨x 0,x 1⟩
@[simp] theorem cx_pt (z : ℂ) : cx (pt z) = z := rfl
@[simp] theorem pt_cx (x : Plane) : pt (cx x) = x := by funext j; fin_cases j <;> rfl

def tests : Formula → Finset RP
  | .yes => ∅
  | .atom p => {p}
  | .not f => tests f
  | .and f g => tests f ∪ tests g

theorem tests_bound (f : Formula) : TestCost (tests f) ≤ f.atoms*f.deg := by
  induction f with
  | yes => simp [tests,TestCost,Formula.atoms]
  | atom p => simp [tests,TestCost,Formula.atoms,Formula.deg]
  | not f ih => exact ih
  | and f g ih ih' =>
    have hu := Nat.le.intro (sum_union_inter (s₁ := tests f) (s₂ := tests g) (f := MvPolynomial.totalDegree))
    exact hu.trans ((Nat.add_le_add ih ih').trans (by change _ ≤ (f.atoms+g.atoms)*max f.deg g.deg; rw [add_mul]; gcongr <;> omega))

def row (z : Pt (Fin 6 × Bool)) : Row := fun i => ⟨z (i,false),z (i,true)⟩
@[simp] theorem coords_row (z : Pt (Fin 6 × Bool)) : coords (row z) = z := by funext j; obtain ⟨i,b⟩ := j; cases b <;> rfl
@[simp] theorem row_coords (r : Row) : row (coords r) = r := rfl

theorem tests_read (f : Formula) (z y : Pt (Fin 6 × Bool)) (hh : ∀ p ∈ tests f, agrees (eval z p) (eval y p)) :
    f.Holds (row z) ↔ f.Holds (row y) := by
  induction f with
  | yes => rfl
  | atom p => simpa [Formula.Holds] using (hh p (mem_singleton_self _)).1
  | not f ih => exact not_congr (ih hh)
  | and f g hf hg => exact and_congr (hf fun p hp => hh p (mem_union_left _ hp)) (hg fun p hp => hh p (mem_union_right _ hp))

def slot (i : Fin 6) (k : Fin 2) : Fin 6 × Bool := (i,decide (k=1))
@[simp] theorem view_slot (z : Pt (Fin 6 × Bool)) (i : Fin 6) : view (slot i) z = pt (row z i) := by funext j; fin_cases j <;> rfl

def present (V : ℂ → ℂ → Prop) (f : Formula) (hf : ∀ x y, V x y ↔ ∃ s a v u : ℂ, f.Holds ![x,y,s,a,v,u]) :
    Presentation (Fin 6 × Bool) (fun x y => V (cx x) (cx y)) where
  left := slot 0
  right := slot 1
  atoms := tests f
  accepts z := f.Holds (row z)
  reads z y hz hh := (tests_read f z y hh).mp hz
  projects x y := by
    rw [hf]; constructor
    · rintro ⟨s,a,v,u,hm⟩; refine ⟨coords ![cx x,cx y,s,a,v,u],by simpa using hm,?_,?_⟩ <;> simp
    · rintro ⟨z,hz,hl,hr⟩
      have hx : row z 0 = cx x := by rw [← hl,view_slot,cx_pt]
      have hy : row z 1 = cx y := by rw [← hr,view_slot,cx_pt]
      refine ⟨row z 2,row z 3,row z 4,row z 5,?_⟩
      convert hz using 1; rw [← hx,← hy]; funext j; fin_cases j <;> rfl

theorem both {B : ℕ} {V : ℂ → ℂ → Prop} (hf : Both B V) : BothFinite (fun x y => V (cx x) (cx y)) := by
  constructor
  · intro x; exact (((hf.1 (cx x)).1).image pt).subset fun y h => ⟨cx y,h,pt_cx _⟩
  · intro y; exact (((hf.2 (cx y)).1).image pt).subset fun x h => ⟨cx x,h,pt_cx _⟩

/-- Both roles may use the same physical pin pool. Blocks are chosen before
the walls, the table, or the pivot velocities. The returned count is of keys
at each pivot, not of marks. The discarded set is exactly the upstream bill. -/
theorem first_jet_blocks {L r m : ℕ} (pins : Finset ℂ) (hL : 0 < L) (hr : 0 < r)
    (hn : pins.card ≤ L*(r^2)^m) : ∃ l g : ℂ → Addr r m,
    (∀ j, (pins.filter fun p => l p=j).card ≤ L) ∧ (∀ j, (pins.filter fun p => g p=j).card ≤ L) ∧
    ∀ {D : ℕ} (F G : Input), F ≠ 0 → G ≠ 0 → F.totalDegree ≤ D → G.totalDegree ≤ D →
    ∀ M : Table, M.pins = pins → ∃ E ⊆ M.sites, ∃ d : ℕ, d^2 ≤ 3*pins.card^3 ∧
      E.card ≤ d+2*D*(1+(D+1)*(pins.card*2)) ∧
      ∀ c (S : Finset ℂ), S ⊆ M.sites \ E → (∀ z ∈ S, M.pivot z = c ∧
        eval ![M.left z,M.pinVel (M.left z)] F=0 ∧ eval ![M.right z,M.pinVel (M.right z)] G=0) →
        (S.image fun z => (l (M.left z),g (M.right z))).card ≤ visits 12 ((2*D^2+12*D+10)*max 2 (2*D)) r m := by
  let P := pins.image pt
  obtain ⟨T⟩ := tree_exists hr hL m P (card_image_le.trans hn); let U := T
  have bound (A : Tree r L m P) (j) : (pins.filter fun p => A.addr (pt p)=j).card ≤ L := by
    apply le_trans _ (A.cap j); apply card_le_card_of_injOn pt
    · intro p hp; exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    · exact (Function.LeftInverse.injective cx_pt).injOn
  refine ⟨T.addr ∘ pt,U.addr ∘ pt,bound T,bound U,?_⟩
  intro D F G hF hG hdF hdG M hM
  obtain ⟨V,hboth,hfmt,hphys⟩ := first_jet_reduction F G hF hG hdF hdG
  obtain ⟨E,hE,d,hd,he,hm⟩ := hphys M
  refine ⟨E,hE,d,hM ▸ hd,hM ▸ he,?_⟩
  intro c S hs ok
  obtain ⟨f,hf,df,hf'⟩ := hfmt c (M.pinVel c)
  let rep := present (V c (M.pinVel c)) f hf'
  have H := measured_visits T U rep (both (hboth ..)) hr S (pt ∘ M.left) (pt ∘ M.right) (fun i hi => ?_)
  · have de : TestCost rep.atoms ≤ (2*D^2+12*D+10)*max 2 (2*D) := (tests_bound f).trans (Nat.mul_le_mul hf df)
    apply H.trans; simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; unfold visits price; gcongr
  · obtain ⟨hz,hen⟩ := mem_sdiff.mp (hs hi); obtain ⟨hc,h₁,h₂⟩ := ok i hi
    have pass := hm i hz hen h₁ h₂; rw [hc] at pass
    have hh := (M.labels i hz).2
    exact ⟨pass,mem_image_of_mem _ (hM ▸ hh.1),mem_image_of_mem _ (hM ▸ hh.2)⟩

end
end PacketBlock.Velocity
