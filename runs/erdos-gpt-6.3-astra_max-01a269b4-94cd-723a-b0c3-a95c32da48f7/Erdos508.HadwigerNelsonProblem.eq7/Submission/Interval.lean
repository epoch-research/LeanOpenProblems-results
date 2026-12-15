import Submission.Degree
import Submission.Polar

/-! # The forbidden-interval obstruction

A six-coloring of the plane has equal colors at distances arbitrarily
close to one. The distinction between this and an exact distance is
important: the proof of `Patch.compare` uses the forbidden interval.
-/

namespace Erdos508.Parity
open Finset Sector

private lemma orderings {a b c : Color} (h : Three a b c) (x y z : Color) :
    bit (({a,b,c} : Finset Color) = {x,y,z}) =
      bit (x = a ∧ y = b ∧ z = c) + bit (x = b ∧ y = a ∧ z = c) +
      (bit (x = b ∧ y = c ∧ z = a) + bit (x = c ∧ y = b ∧ z = a)) +
      (bit (x = c ∧ y = a ∧ z = b) + bit (x = a ∧ y = c ∧ z = b)) := by
  rw [← bit_or (by grind only [Three]), ← bit_or (by grind only [Three]),
      ← bit_or (by grind only [Three]), ← bit_or (by grind only [Three]),
      ← bit_or (by grind only [Three])]
  apply congrArg bit
  apply propext
  constructor
  · intro e
    have m (d : Color) : d ∈ ({a,b,c} : Finset Color) → d ∈ ({x,y,z} : Finset Color) :=
      fun H => e ▸ H
    have A := (mem3 _ _ _ _).mp (m a (by simp))
    have B := (mem3 _ _ _ _).mp (m b (by simp))
    have C := (mem3 _ _ _ _).mp (m c (by simp))
    grind only [Three]
  · intro e
    ext u
    rw [mem3,mem3]
    grind

lemma six_flags {a b c : Color} (h : Three a b c) (w : Color → Color → Color → F) :
    (∑ x, ∑ y, ∑ z, bit (({a,b,c} : Finset Color) = {x,y,z}) * w x y z) =
      (w a b c + w b a c) + (w b c a + w c b a) + (w c a b + w a c b) := by
  have one (i j k : Color) :
      (∑ x, ∑ y, ∑ z, bit (x=i ∧ y=j ∧ z=k) * w x y z) = w i j k := by
    rw [sum_eq_single i]
    · rw [sum_eq_single j]
      · rw [sum_eq_single k]
        · simp
        · intro k' _ hk; simp [hk]
        simp
      · intro j' _ hj; simp [hj]
      simp
    · intro i' _ hi; simp [hi]
    simp
  simp only [orderings h,add_mul,sum_add_distrib,one]

private lemma flag_pair (x y z u : ℂ) :
    flag x u z + flag y u z = (cut x u + cut u y) + (cut z x + cut z y) := by
  rw [flag,flag,Sector.symm y, add_add_add_comm, add_add_add_comm (cut x u), F.add_eq_zero,add_zero]

namespace Patch
open Sector
variable {δ R : ℝ} {T : Type} [Fintype T] (P : Patch δ R T)

noncomputable def value (s u v : Set P.J) := flag (P.choose s) (P.choose u) (P.choose v)

noncomputable def mass (t : P.J) (i j k : Color) : F :=
  bit (P.data.pal t = {i,j,k}) * P.data.weight i j k P.value t

lemma even_flags (i j k : Color) : ∑ t, P.mass t i j k = 0 := by
  apply P.data.cancel i j k P.value
  intro t hp h u v hu hv
  obtain ⟨a,b,c⟩ := P.data.mems hp
  have d : ‖P.pt t‖ ≤ 25 := by
    apply Sector.small _ _ _ h
    · exact le_trans (P.choose_dist (t := t) (r := P.data.signature t i)
        ⟨a,P.data.refl _,rfl⟩ (fun _ d => d.2.1)) (by norm_num)
    · exact le_trans (P.choose_dist (t := t) (r := P.data.profile t i j)
        ⟨a,b,P.data.refl _⟩ (fun _ d => d.2.2)) (by norm_num)
    · exact le_trans (P.choose_dist (t := t) (r := P.data.triple t i j k)
        ⟨a,b,c,P.data.refl _⟩ (fun _ d => d.2.2.2)) (by norm_num)
  apply P.well
  change dist (P.pt t) (P.pt u) ≤ 1 at hu
  change dist (P.pt u) (P.pt v) ≤ 1 at hv
  have e := norm_le_insert' (u := P.pt v) (v := P.pt t)
  rw [← dist_eq_norm,dist_comm] at e
  linarith [dist_triangle (P.pt t) (P.pt u) (P.pt v)]

noncomputable def center (t : P.J) : ℂ := P.choose
  {u | P.data.pal t ⊆ P.data.pal u ∧ P.data.near t u}

lemma piece (t : P.J) (x y z : ℂ) (hp : P.data.pal t = {P.f x,P.f y,P.f z})
    (dx : dist (P.pt t) x ≤ δ) (dy : dist (P.pt t) y ≤ δ) :
    P.data.weight (P.f x) (P.f y) (P.f z) P.value t =
      flag (P.vertex x) (P.edge x y) (P.center t) := by
  obtain ⟨a,b,_⟩ := P.data.mems hp
  rw [P.vertex_eq dx a,P.edge_eq dx dy a b,Diagram.weight,value,center]
  have eq : P.data.triple t (P.f x) (P.f y) (P.f z) =
      {u | P.data.pal t ⊆ P.data.pal u ∧ P.data.near t u} := by
    ext u
    simp [Diagram.triple,hp,insert_subset_iff]
    tauto
  rw [eq]

lemma pair (t : P.J) (x y z : ℂ) (hp : P.data.pal t = {P.f x,P.f y,P.f z})
    (dx : dist (P.pt t) x ≤ δ) (dy : dist (P.pt t) y ≤ δ) :
    P.data.weight (P.f x) (P.f y) (P.f z) P.value t +
    P.data.weight (P.f y) (P.f x) (P.f z) P.value t =
      P.form x y + (cut (P.center t) (P.vertex x) + cut (P.center t) (P.vertex y)) := by
  rw [P.piece t x y z hp dx dy, P.piece t y x z (hp.trans (insert_comm ..)) dy dx,
    P.edge_symm y,flag_pair]
  rfl

lemma form_mass (t : P.J) : (P.tri t.val).bd P.form = ∑ i, ∑ j, ∑ k, P.mass t i j k := by
  let a := (P.tri t.val).a
  let b := (P.tri t.val).b
  let c := (P.tri t.val).c
  have hp : P.data.pal t = {P.f a,P.f b,P.f c} := rfl
  have ha : dist (P.pt t) a ≤ δ := by change dist a a ≤ δ; rw [dist_self];exact P.posδ.le
  have hb : dist (P.pt t) b ≤ δ := (P.fine t.val).1
  have hc : dist (P.pt t) c ≤ δ := by rw [dist_comm]; exact (P.fine t.val).2.2
  unfold mass
  rw [hp,six_flags (P.data.three hp) (fun i j k => P.data.weight i j k P.value t)]
  rw [P.pair t a b c hp ha hb,P.pair t b c a (by rw [hp];ext; simp;tauto) hb hc,
    P.pair t c a b (by rw [hp];ext; simp;tauto) hc ha]
  rw [add_add_add_comm (P.form a b),add_add_add_comm (P.form a b + _), telescope,
    add_comm (cut (P.center t) (P.vertex c)),F.add_eq_zero,add_zero]
  rfl

theorem impossible : IsEmpty (Patch δ R T) := by
  constructor
  intro P
  have e := P.odd_form
  simp_rw [P.form_mass] at e
  rw [sum_comm] at e
  have v (i : Color) : ∑ t, ∑ j, ∑ k, P.mass t i j k = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    rw [sum_comm]
    exact sum_eq_zero fun k _ => P.even_flags i j k
  simp only [v,sum_const_zero] at e
  exact zero_ne_one e

end Patch

/-- Every six-coloring of the plane realizes monochromatic distances
arbitrarily close to one. No regularity of the coloring is required. -/
theorem near_one_local (f : ℂ → Color) {ε : ℝ} (he : 0 < ε) :
    ∃ x y, ‖x‖ ≤ 80 ∧ f x = f y ∧ |dist x y - 1| < ε := by
  by_contra! h
  let δ := min (ε / 20) (1 / 100)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 / 100 := min_le_right _ _
  let R := 100 / δ
  have hR : R * δ = 100 := div_mul_cancel₀ _ hδ.ne'
  have hR' : 100 ≤ R := by
    apply (le_div_iff₀ hδ).mpr
    linarith
  obtain ⟨T,inst,⟨M⟩⟩ := exists_mesh δ R hδ (by linarith)
  refine (Patch.impossible (δ := δ) (R := R) (T := T)).false
    ⟨M,f,hδ',hR',hR.ge,hδ,?_⟩
  intro x y u e
  have d : δ ≤ ε/20 := min_le_left _ _
  rcases le_abs.mp (h x y u e) with a|a
  · right;linarith
  · left;linarith

theorem near_one (f : ℂ → Color) {ε : ℝ} (he : 0 < ε) :
    ∃ x y, f x = f y ∧ |dist x y - 1| < ε := by
  obtain ⟨x,y,_,e,d⟩ := near_one_local f he
  exact ⟨x,y,e,d⟩

end Erdos508.Parity
