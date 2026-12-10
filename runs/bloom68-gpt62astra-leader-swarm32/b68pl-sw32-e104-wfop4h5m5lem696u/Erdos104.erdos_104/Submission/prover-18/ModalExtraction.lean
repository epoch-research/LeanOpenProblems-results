import FormalConjecturesUtil

/-! # Noncollapse in a finite prefix forest

Each mark has three labels in prescribed roles. Two persisting labels determine the
child position, so a mark outside a modal child loses at least two of its labels. The
resulting *quadratic* loss in the minority fraction allows one to maximize density
while moving only to children of unbounded size. We use the cube of the geometric
mean density and the square of the auxiliary size potential to avoid fractional powers.
-/
namespace Erdos104.ModalExtraction
open Finset

/-- Pair multiplicity with no linearity assumption. -/
def PairCap {I A B : Type*} [DecidableEq A] [DecidableEq B] (s : Finset I)
    (a : I→A) (b : I→B) (d : ℕ) : Prop :=
  ∀ x y, (s.filter (fun i => a i = x ∧ b i = y)).card ≤ d

lemma rectangle_bound {I A B : Type*} [DecidableEq A] [DecidableEq B] (s : Finset I)
    (a : I→A) (b : I→B) (X : Finset A) (Y : Finset B) {d : ℕ} (h : PairCap s a b d) :
    (s.filter (fun i => a i ∈ X ∧ b i ∈ Y)).card ≤ d*X.card*Y.card := by
  classical
  let F (p : A×B) := s.filter fun i => a i=p.1 ∧ b i=p.2
  calc
    _ ≤ ((X×ˢY).biUnion F).card := by
      apply card_le_card
      intro i hi
      obtain ⟨his,h1,h2⟩ := mem_filter.mp hi
      exact mem_biUnion.mpr ⟨(a i,b i),mem_product.mpr ⟨h1,h2⟩,mem_filter.mpr ⟨his,rfl,rfl⟩⟩
    _ ≤ (X×ˢY).card*d := card_biUnion_le_card_mul _ _ _ (fun p _ => h p.1 p.2)
    _ = _ := by rw [card_product]; ring

/-- A mark missing the chosen position cannot retain any two labels.
The loss estimate charges exactly two minority-label sets at a time. -/
theorem minority_loss {I A B C : Type*} [DecidableEq I] [DecidableEq A] [DecidableEq B]
    [DecidableEq C] {S T : Finset I} (hT : T⊆S)
    (a : I→A) (b : I→B) (c : I→C) {d : ℕ}
    (Aout : Finset A) (Bout : Finset B) (Cout : Finset C)
    (hab : PairCap S a b d) (hac : PairCap S a c d) (hbc : PairCap S b c d)
    (ab : ∀i∈S, a i ∉ Aout → b i ∉ Bout → i ∈ T)
    (ac : ∀i∈S, a i ∉ Aout → c i ∉ Cout → i ∈ T)
    (bc : ∀i∈S, b i ∉ Bout → c i ∉ Cout → i ∈ T) :
    S.card - T.card ≤ d*(Aout.card*Bout.card + Aout.card*Cout.card + Bout.card*Cout.card) := by
  let E := S.filter fun i => a i∈Aout ∧ b i∈Bout
  let F := S.filter fun i => a i∈Aout ∧ c i∈Cout
  let G := S.filter fun i => b i∈Bout ∧ c i∈Cout
  have incl : S\T ⊆ (E∪F)∪G := by
    intro i hi
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    simp only [E,F,G,mem_union,mem_filter,hi,true_and]
    specialize ab i hi; specialize ac i hi; specialize bc i hi
    tauto
  calc
    _ = (S\T).card := (card_sdiff_of_subset hT).symm
    _ ≤ ((E∪F)∪G).card := card_le_card incl
    _ ≤ E.card + F.card + G.card := (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ d*Aout.card*Bout.card + d*Aout.card*Cout.card + d*Bout.card*Cout.card :=
      Nat.add_le_add (Nat.add_le_add (rectangle_bound S a b Aout Bout hab) (rectangle_bound S a c Aout Cout hac)) (rectangle_bound S b c Bout Cout hbc)
    _ = _ := by ring

structure Profile where
  A : ℝ
  B : ℝ
  C : ℝ
  marks : ℕ
  ap : 0 < A
  bp : 0 < B
  cp : 0 < C
  mp : 0 < marks

namespace Profile
variable (P : Profile)

def V := P.A*P.B*P.C
def m : ℝ := P.marks
/-- Cube of marked geometric mean density. -/
noncomputable def D := P.m^3/P.V^2
/-- Square of the auxiliary unbounded-size witness. -/
noncomputable def S := P.m^2/P.V

def Cap (d : ℝ) := P.m ≤ d*P.A*P.B ∧ P.m ≤ d*P.A*P.C ∧ P.m ≤ d*P.B*P.C

theorem v_pos : 0 < P.V := mul_pos (mul_pos P.ap P.bp) P.cp
theorem m_pos : 0 < P.m := by unfold m; exact_mod_cast P.mp

variable {P}

theorem dens_cap {d : ℝ} (h : P.Cap d) : P.D ≤ d^3 := by
  apply (div_le_iff₀ (sq_pos_of_pos P.v_pos)).mpr
  obtain ⟨hab,hac,hbc⟩ := h
  have := P.m_pos.le.trans hab; have := P.m_pos.le.trans hac; have := P.m_pos
  rw [pow_succ, sq]
  calc
    _ ≤ (d*P.A*P.B)*(d*P.A*P.C)*(d*P.B*P.C) := by gcongr
    _ = _ := by unfold V; ring

/-- The square-size potential forces *every* role to be large, regardless of imbalance. -/
theorem size_cap {d : ℝ} (h : P.Cap d) :
    P.S ≤ d^2*P.A ∧ P.S ≤ d^2*P.B ∧ P.S ≤ d^2*P.C := by
  obtain ⟨hab,hac,hbc⟩ := h
  have aux (a b : ℝ) (h₁ : P.m ≤ a) (h₂ : P.m ≤ b) : P.m^2 ≤ a*b := by
    rw [sq]; exact mul_le_mul h₁ h₂ P.m_pos.le (P.m_pos.le.trans h₁)
  refine ⟨(div_le_iff₀ P.v_pos).mpr ?_,(div_le_iff₀ P.v_pos).mpr ?_,(div_le_iff₀ P.v_pos).mpr ?_⟩ <;> unfold V
  · exact (aux _ _ hab hac).trans_eq (by ring)
  · exact (aux _ _ hab hbc).trans_eq (by ring)
  · exact (aux _ _ hac hbc).trans_eq (by ring)

/-- For any role pair, its size times the density cube is at most `d²` times mark count. -/
theorem sums_cap {d : ℝ} (h : P.Cap d) :
    P.D*(P.A*P.B+P.A*P.C+P.B*P.C) ≤ 3*d^2*P.m := by
  obtain ⟨sA,sB,sC⟩ := size_cap h
  have id : P.D*P.V=P.m*P.S := by unfold D S; field_simp [P.v_pos.ne']
  have aux (x y : ℝ) (hy : 0 < y) (hxy : x*y=P.V) (hs : P.S≤d^2*y) : P.D*x ≤ d^2*P.m := by
    apply le_of_mul_le_mul_right (a:=y) ?_ hy
    calc
      _ = P.D*P.V := by rw [mul_assoc,hxy]
      _ = P.m*P.S := id
      _ ≤ P.m*(d^2*y) := mul_le_mul_of_nonneg_left hs P.m_pos.le
      _ = _ := by ring
  have ab := aux _ P.C P.cp rfl sC
  have ac := aux (P.A*P.C) P.B P.bp (by unfold V; ring) sB
  have bc := aux (P.B*P.C) P.A P.ap (by unfold V; ring) sA
  linarith only [ab,ac,bc]

/-- Losing at most epsilon in each role, and epsilon in some role, the two-label loss
bound entails that *both* functionals can be preserved through the child. -/
theorem modal_step {Q : Profile} {d ε : ℝ} (hd : 0 < d) (h : P.Cap d)
    (he : 0≤ε) (he1 : ε≤1) (hsmall : 12*d^3*ε≤P.D) (hV : Q.V≤(1-ε)*P.V)
    (hloss : P.m-Q.m≤d*ε^2*(P.A*P.B+P.A*P.C+P.B*P.C)) :
    P.D ≤ Q.D ∧ P.S ≤ Q.S := by
  have hp := P.m_pos; have hq := Q.v_pos; have hv := P.v_pos
  have sumpos : 0≤P.A*P.B+P.A*P.C+P.B*P.C := by have := P.ap; have := P.bp; have := P.cp; positivity
  have h₁ : (12*d^3*ε)*(P.A*P.B+P.A*P.C+P.B*P.C) ≤ 3*d^2*P.m :=
    (mul_le_mul_of_nonneg_right hsmall sumpos).trans (sums_cap h)
  have h₂ : 4*d*ε*(P.A*P.B+P.A*P.C+P.B*P.C) ≤ P.m := by
    apply le_of_mul_le_mul_left (a:=3*d^2) ?_ (by positivity)
    linarith only [h₁]
  have hm : (1-ε/4)*P.m ≤ Q.m := by nlinarith only [hloss,mul_le_mul_of_nonneg_right h₂ he]
  have hV0 : 0≤1-ε := sub_nonneg.mpr he1
  have e0 : 0≤1-ε/4 := by linarith
  have F₂ : 1-ε ≤ (1-ε/4)^2 := by nlinarith only [he,sq_nonneg ε]
  have F₃ : (1-ε)^2 ≤ (1-ε/4)^3 := by
    rw [sq, pow_succ]
    exact mul_le_mul F₂ (by linarith) hV0 (sq_nonneg _)
  have hS : (1-ε)*P.m^2 ≤ Q.m^2 := calc
    _ ≤ (1-ε/4)^2*P.m^2 := by gcongr
    _ = ((1-ε/4)*P.m)^2 := by ring
    _ ≤ Q.m^2 := by gcongr
  have hD : (1-ε)^2*P.m^3 ≤ Q.m^3 := calc
    _ ≤ (1-ε/4)^3*P.m^3 := by gcongr
    _ = ((1-ε/4)*P.m)^3 := by ring
    _ ≤ Q.m^3 := by gcongr
  refine ⟨(div_le_div_iff₀ (sq_pos_of_pos P.v_pos) (sq_pos_of_pos Q.v_pos)).mpr ?_,
    (div_le_div_iff₀ P.v_pos Q.v_pos).mpr ?_⟩
  · calc
      _ ≤ P.m^3*((1-ε)*P.V)^2 := by gcongr
      _ = ((1-ε)^2*P.m^3)*P.V^2 := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ P.m^2*((1-ε)*P.V) := by gcongr
      _ = ((1-ε)*P.m^2)*P.V := by ring
      _ ≤ _ := by gcongr

/-- A proper child in a position split, with the numerical consequence of `minority_loss`. -/
structure Child (P Q : Profile) (d : ℝ) : Prop where
  less : Q.marks < P.marks
  a : Q.A≤P.A
  b : Q.B≤P.B
  c : Q.C≤P.C
  loss : P.m-Q.m ≤ d*((P.A-Q.A)*(P.B-Q.B)+(P.A-Q.A)*(P.C-Q.C)+(P.B-Q.B)*(P.C-Q.C))

def Near (P Q : Profile) (η : ℝ) :=
  (1-η)*P.A≤Q.A ∧ (1-η)*P.B≤Q.B ∧ (1-η)*P.C≤Q.C

theorem child_monotone {Q : Profile} {d η : ℝ} (hd : 0 < d) (cap : P.Cap d)
    (q : P.Child Q d) (near : P.Near Q η) (tiny : 12*d^3*η≤P.D) :
    P.D≤Q.D ∧ P.S≤Q.S := by
  let x := Q.A/P.A; let y := Q.B/P.B; let z := Q.C/P.C
  let t := min x (min y z)
  have xt : t ≤ x := min_le_left ..
  have yt : t ≤ y := (min_le_right ..).trans (min_le_left ..)
  have zt : t ≤ z := (min_le_right ..).trans (min_le_right ..)
  have x0 : 0≤x := div_nonneg Q.ap.le P.ap.le
  have y0 : 0≤y := div_nonneg Q.bp.le P.bp.le
  have z0 : 0≤z := div_nonneg Q.cp.le P.cp.le
  have t0 : 0≤t := le_min x0 (le_min y0 z0)
  have t1 : t≤1 := xt.trans ((div_le_one P.ap).mpr q.a)
  have tn : 1-η≤t := le_min ((le_div_iff₀ P.ap).mpr near.1)
    (le_min ((le_div_iff₀ P.bp).mpr near.2.1) ((le_div_iff₀ P.cp).mpr near.2.2))
  have ha : t*P.A≤Q.A := (le_div_iff₀ P.ap).mp xt
  have hb : t*P.B≤Q.B := (le_div_iff₀ P.bp).mp yt
  have hc : t*P.C≤Q.C := (le_div_iff₀ P.cp).mp zt
  have hV : Q.V≤t*P.V := by
    have eqs : t=x ∨ t=y ∨ t=z := by
      rcases min_choice x (min y z) with h|h
      · exact Or.inl h
      · exact Or.inr ((min_choice y z).imp h.trans h.trans)
    unfold V
    have := P.ap; have := P.bp; have := P.cp; have := Q.ap; have := Q.bp; have := Q.cp
    rcases eqs with h|h|h
    · have he : t*P.A=Q.A := by rw [h]; exact div_mul_cancel₀ _ P.ap.ne'
      calc
        _ ≤ Q.A*P.B*P.C := by gcongr <;> first | exact q.b | exact q.c
        _ = _ := by rw [←he]; ring
    · have he : t*P.B=Q.B := by rw [h]; exact div_mul_cancel₀ _ P.bp.ne'
      calc
        _ ≤ P.A*Q.B*P.C := by gcongr <;> first | exact q.a | exact q.c
        _ = _ := by rw [←he]; ring
    · have he : t*P.C=Q.C := by rw [h]; exact div_mul_cancel₀ _ P.cp.ne'
      calc
        _ ≤ P.A*P.B*Q.C := by gcongr <;> first | exact q.a | exact q.b
        _ = _ := by rw [←he]; ring
  refine modal_step hd cap (ε:=1-t) (sub_nonneg.mpr t1) (by linarith)
      ((mul_le_mul_of_nonneg_left (by linarith : 1-t≤η) (by positivity)).trans tiny) ?_ ?_
  · simpa only [sub_sub_cancel] using hV
  have a' : P.A-Q.A≤(1-t)*P.A := by linarith only [ha]
  have b' : P.B-Q.B≤(1-t)*P.B := by linarith only [hb]
  have c' : P.C-Q.C≤(1-t)*P.C := by linarith only [hc]
  have a0 := sub_nonneg.mpr q.a; have b0 := sub_nonneg.mpr q.b; have c0 := sub_nonneg.mpr q.c
  calc
    _ ≤ _ := q.loss
    _ ≤ d*(((1-t)*P.A)*((1-t)*P.B)+((1-t)*P.A)*((1-t)*P.C)+((1-t)*P.B)*((1-t)*P.C)) := by
      gcongr <;> first | exact a0.trans a' | exact b0.trans b'
    _ = _ := by ring

end Profile

/-- At this node, no smaller member of the allowed family dominates in both potentials.
The family can be the descendants of any given framework, or the entire class. -/
def Stable {T : Type*} (p : T→Profile) (t : T) : Prop :=
  ∀ u, (p u).marks < (p t).marks → (p t).D≤(p u).D → (p t).S≤(p u).S → False

theorem stabilize {T : Type*} (p : T→Profile) (t : T) :
    ∃ u, (p t).D≤(p u).D ∧ (p t).S≤(p u).S ∧ Stable p u := by
  classical
  let F (n : ℕ) := ∃ u, (p u).marks=n ∧ (p t).D≤(p u).D ∧ (p t).S≤(p u).S
  have ex : ∃ n, F n := ⟨_,t,rfl,le_rfl,le_rfl⟩
  obtain ⟨u,hu,hD,hS⟩ := Nat.find_spec ex
  refine ⟨u,hD,hS,fun v hm d s => ?_⟩
  apply Nat.not_lt_of_le (Nat.find_min' ex (show F (p v).marks from ⟨v,rfl,hD.trans d,hS.trans s⟩))
  exact hm.trans_eq hu

/-- A near-full child is ruled out at any stable positive-density node. -/
theorem no_near_child {T : Type*} {p : T→Profile} {t : T} {d δ : ℝ} (hd : 0 < d)
    (hc : (p t).Cap d) (ht : Stable p t) (hδ : δ ≤ (p t).D) :
    ∀ u : T, (p t).Child (p u) d → ¬ (p t).Near (p u) (δ/(12*d^3)) := by
  intro u qu hnear
  have htiny : 12*d^3*(δ/(12*d^3)) ≤ (p t).D := by
    convert hδ using 1; field_simp
  obtain ⟨h1,h2⟩ := Profile.child_monotone hd hc qu hnear htiny
  exact ht u qu.less h1 h2

/-- Extract arbitrarily large balanced near-extremizers, while bounding *all* sufficiently
large children by the same asymptotic density ceiling. Here size `S=m²/(ABC)` tends to
infinity for every balanced quadratically dense starting sequence, and its bound by each
individual role size is `Profile.size_cap`. No uniform bound on splitting depth is assumed. -/
theorem extremize {T : Type*} (p : T→Profile) {d δ : ℝ} (hd : 0 < d)
    (cap : ∀t, (p t).Cap d)
    (rich : ∀ n : ℕ, ∃ t, (n:ℝ) ≤ (p t).S ∧ δ ≤ (p t).D) :
    ∃ Δ : ℝ, δ ≤ Δ ∧ Δ ≤ d^3 ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ,
      (∀t, (N₀:ℝ) ≤ (p t).S → (p t).D < Δ+ε) ∧
      (∀ N : ℕ, ∃ t, ((max N N₀ : ℕ):ℝ) ≤ (p t).S ∧ δ ≤ (p t).D ∧ Δ-ε < (p t).D ∧
        ∀ u : T, (p t).Child (p u) d → ¬ (p t).Near (p u) (δ/(12*d^3))) := by
  let Z (n : ℕ) : Set ℝ := {r | ∃ t, (n:ℝ) ≤ (p t).S ∧ (p t).D=r}
  let β (n : ℕ) := sSup (Z n)
  have ne (n : ℕ) : (Z n).Nonempty := by
    obtain ⟨t,ht,_⟩ := rich n; exact ⟨_,t,ht,rfl⟩
  have ub (n : ℕ) : BddAbove (Z n) := by
    refine ⟨d^3,?_⟩
    rintro _ ⟨t,_,rfl⟩; exact Profile.dens_cap (cap t)
  have lo (n : ℕ) : δ ≤ β n := by
    obtain ⟨t,s,hδ⟩ := rich n
    exact hδ.trans (le_csSup (ub n) ⟨t,s,rfl⟩)
  have hi (n : ℕ) : β n ≤ d^3 := by
    apply csSup_le (ne n)
    rintro _ ⟨t,_,rfl⟩; exact Profile.dens_cap (cap t)
  let Δ := sInf (Set.range β)
  have lower : ∀ r ∈ Set.range β, δ ≤ r := by rintro _ ⟨i,rfl⟩; exact lo i
  have hD (n : ℕ) : Δ ≤ β n := csInf_le ⟨δ,lower⟩ (Set.mem_range_self n)
  refine ⟨Δ,le_csInf (Set.range_nonempty _) lower,(hD 0).trans (hi 0),?_⟩
  intro ε hε
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := exists_lt_of_csInf_lt (Set.range_nonempty β) (show Δ<Δ+ε by linarith)
  refine ⟨n,fun t ht => lt_of_le_of_lt (le_csSup (ub n) (show (p t).D∈Z n from ⟨t,ht,rfl⟩)) hn,?_⟩
  intro N
  have seed : ∃ t, ((max N n:ℕ):ℝ) ≤ (p t).S ∧ δ ≤ (p t).D ∧ Δ-ε < (p t).D := by
    rcases lt_or_ge (Δ-ε) δ with h|h
    · obtain ⟨t,ht,hδ⟩ := rich (max N n); exact ⟨t,ht,hδ,h.trans_le hδ⟩
    · obtain ⟨_,⟨t,ht,rfl⟩,hε'⟩ := exists_lt_of_lt_csSup (ne (max N n)) (show Δ-ε<β (max N n) by linarith [hD (max N n)])
      exact ⟨t,ht,h.trans hε'.le,hε'⟩
  obtain ⟨v,hN,hδ,hv⟩ := seed
  obtain ⟨t,htD,htS,hstable⟩ := stabilize p v
  exact ⟨t,hN.trans htS,hδ.trans htD,hv.trans_le htD,no_near_child hd (cap t) hstable (hδ.trans htD)⟩

end Erdos104.ModalExtraction
