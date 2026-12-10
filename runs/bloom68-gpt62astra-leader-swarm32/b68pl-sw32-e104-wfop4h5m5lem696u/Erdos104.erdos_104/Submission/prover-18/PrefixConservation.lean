import Submission.ColumnConcentration

/-! # Integrating concentration on a finite prefix forest

This module separates the geometric inputs (tightness on finitely many selected positions
and a sparse fixed-line-pair quota) from the purely finite density descent. Small children
may have density far above the density ceiling for large nodes, so they are removed from
the overlap weight using their actual mark mass, not by assuming hereditary upper density.
-/
noncomputable section
namespace Erdos104.PrefixConservation
open Finset ModalExtraction ColumnConcentration

variable {I A B U V : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq U] [DecidableEq V]

/-- When almost all of both roles belong to bounded rosters of exact classes, every
mark either loses an actual endpoint (pay using the pair cap, not just the number
of labels) or is charged to an actual constant-class pair. -/
theorem roster_loss (E : Finset I) (a : I→A) (b : I→B) (A₀ : Finset A) (B₀ : Finset B)
    (ha : ∀i∈E,a i∈A₀) (hb : ∀i∈E,b i∈B₀) (F : Finset A) (G : Finset B)
    (classA : A→U) (classB : B→V) {d m : ℕ} (hc : PairCap E a b d)
    (hf : PairCap E (classA ∘ a) (classB ∘ b) m) :
    E.card≤d*(A₀\F).card*B₀.card+d*A₀.card*(B₀\G).card+m*(F.image classA).card*(G.image classB).card := by
  classical
  let EA := E.filter fun i => a i∈A₀\F ∧ b i∈B₀
  let EB := E.filter fun i => a i∈A₀ ∧ b i∈B₀\G
  let EC := E.filter fun i => classA (a i)∈F.image classA ∧ classB (b i)∈G.image classB
  have cov : E⊆(EA∪EB)∪EC := by
    intro i hi
    by_cases hA : a i∈F <;> by_cases hB : b i∈G
    · apply mem_union_right; exact mem_filter.mpr ⟨hi,mem_image_of_mem _ hA,mem_image_of_mem _ hB⟩
    · apply mem_union_left; apply mem_union_right; exact mem_filter.mpr ⟨hi,ha i hi,mem_sdiff.mpr ⟨hb i hi,hB⟩⟩
    all_goals apply mem_union_left; apply mem_union_left; exact mem_filter.mpr ⟨hi,mem_sdiff.mpr ⟨ha i hi,hA⟩,hb i hi⟩
  calc
    _ ≤ _ := card_le_card cov
    _ ≤ EA.card+EB.card+EC.card := (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (rectangle_bound E a b (A₀\F) B₀ hc) (rectangle_bound E a b A₀ (B₀\G) hc)) (rectangle_bound E _ _ (F.image classA) (G.image classB) hf)

open ColumnConcentration in
/-- Discharge the two-column loss inequality on a concrete position table. -/
theorem two_column_loss {P X : Type*} [Fintype P] [Fintype X] [DecidableEq X]
    (col : P→X) {x y : X} (hxy : x≠y) (E : Finset I) (a : I→A) (b : I→B) (A₀ : Finset A) (B₀ : Finset B)
    (ha : ∀i∈E,a i∈A₀) (hb : ∀i∈E,b i∈B₀) (AA : P→Finset A) (BB : P→Finset B)
    (classA : A→U) (classB : B→V) {d m : ℕ} (hc : PairCap E a b d)
    (hf : PairCap E (classA ∘ a) (classB ∘ b) m)
    (aSub : ∀p,AA p⊆A₀) (bSub : ∀p,BB p⊆B₀) (aDisj : ∀z:X,(fib col z:Set P).PairwiseDisjoint AA)
    (bDisj : ∀z:X,(fib col z:Set P).PairwiseDisjoint BB)
    (aDet : ∀p q,col p≠col q → ∀i∈AA p,i∈AA q→∀j∈AA p,j∈AA q→classA i=classA j)
    (bDet : ∀p q,col p≠col q → ∀i∈BB p,i∈BB q→∀j∈BB p,j∈BB q→classB i=classB j)
    {ρ : ℝ} (aPos : 0 < (A₀.card:ℝ)) (bPos : 0 < (B₀.card:ℝ))
    (ca : ∀z,z=x ∨ z=y → 1-ρ≤∑p∈fib col z,((AA p).card:ℝ)/A₀.card)
    (cb : ∀z,z=x ∨ z=y → 1-ρ≤∑p∈fib col z,((BB p).card:ℝ)/B₀.card) :
    (E.card:ℝ) ≤ 4*ρ*d*A₀.card*B₀.card + (Fintype.card P:ℝ)^4*m := by
  classical
  have a' (z) (hz : z=x ∨ z=y) := ca z hz
  have b' (z) (hz : z=x ∨ z=y) := cb z hz
  simp_rw [←sum_div,le_div_iff₀ aPos] at a'
  simp_rw [←sum_div,le_div_iff₀ bPos] at b'
  obtain ⟨F,hF,fBig,fID⟩ := class_cover col hxy A₀ AA classA aSub aDisj aDet (a' x (.inl rfl)) (a' y (.inr rfl))
  obtain ⟨G,hG,gBig,gID⟩ := class_cover col hxy B₀ BB classB bSub bDisj bDet (b' x (.inl rfl)) (b' y (.inr rfl))
  have hx : (fib col x).card≤Fintype.card P := card_le_univ _
  have hy : (fib col y).card≤Fintype.card P := card_le_univ _
  have num : (fib col x).card*(fib col y).card ≤ (Fintype.card P)^2 := by rw [sq]; gcongr
  have fId' : ((F.image classA).card:ℝ) ≤ (Fintype.card P:ℝ)^2 := by exact_mod_cast fID.trans num
  have gId' : ((G.image classB).card:ℝ) ≤ (Fintype.card P:ℝ)^2 := by exact_mod_cast gID.trans num
  have fa : ((A₀\F).card:ℝ)≤2*ρ*A₀.card := by rw [card_sdiff_of_subset hF,Nat.cast_sub (card_le_card hF)]; linarith
  have gb : ((B₀\G).card:ℝ)≤2*ρ*B₀.card := by rw [card_sdiff_of_subset hG,Nat.cast_sub (card_le_card hG)]; linarith
  calc
    _ ≤ (d:ℝ)*(A₀\F).card*B₀.card+d*A₀.card*(B₀\G).card+m*(F.image classA).card*(G.image classB).card := by
      exact_mod_cast roster_loss E a b A₀ B₀ ha hb F G classA classB hc hf
    _ ≤ (d:ℝ)*(2*ρ*A₀.card)*B₀.card+d*A₀.card*(2*ρ*B₀.card)+m*(Fintype.card P:ℝ)^2*(Fintype.card P:ℝ)^2 := by gcongr
    _ = _ := by ring

namespace Numeric
open ModalExtraction.Profile

theorem mark_eq (p : Profile) : p.S^2 = p.D*p.m := by unfold Profile.S Profile.D; ring

lemma big_child {p q : Profile} {d α : ℝ} (child : p.Child q d) (ha : 0≤α) (hq : α*p.m ≤ q.m) :
    α^2*p.S ≤ q.S := by
  have v : q.V ≤ p.V := by
    unfold Profile.V; have := q.ap; have := q.bp; have := q.cp; have := p.ap; have := p.bp
    gcongr <;> first | exact child.a | exact child.b | exact child.c
  have n : (α*p.m)^2≤q.m^2 := pow_le_pow_left₀ (mul_nonneg ha p.m_pos.le) hq 2
  calc
    _ = (α*p.m)^2/p.V := by unfold Profile.S; ring
    _ ≤ q.m^2/p.V := div_le_div_of_nonneg_right n p.v_pos.le
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) q.v_pos v

lemma shape (p : Profile) {d : ℝ} (cap : p.Cap d) : p.D*(p.A+p.B+p.C)^2 ≤ 9*d^2*p.m := by
  obtain ⟨ab,ac,bc⟩ := cap
  have mp := p.m_pos.le
  have aux (x y : ℝ) (y0 : 0 < y) (e : x*y=p.V) (hb : p.m≤d*y) : p.D*x^2≤d^2*p.m := by
    apply le_of_mul_le_mul_right (a:=p.V^2) ?_ (by exact sq_pos_of_pos p.v_pos)
    have hs := pow_le_pow_left₀ mp hb 2
    calc
      _ = p.m^3*x^2 := by unfold Profile.D; field_simp [p.v_pos.ne']
      _ ≤ d^2*p.m*(x*y)^2 := by
        have := mul_le_mul_of_nonneg_right hs (mul_nonneg mp (sq_nonneg x)); linarith only [this]
      _ = _ := by rw [e]
  have aa := aux p.A (p.B*p.C) (mul_pos p.bp p.cp) (by unfold Profile.V; ring) (by linarith only [bc])
  have bb := aux p.B (p.A*p.C) (mul_pos p.ap p.cp) (by unfold Profile.V; ring) (by linarith only [ac])
  have cc := aux p.C (p.A*p.B) (mul_pos p.ap p.bp) (by unfold Profile.V; ring) (by linarith only [ab])
  have total : (p.A+p.B+p.C)^2 ≤ 3*(p.A^2+p.B^2+p.C^2) := by nlinarith only [sq_nonneg (p.A-p.B),sq_nonneg (p.B-p.C),sq_nonneg (p.A-p.C)]
  have d0 : 0≤p.D := div_nonneg (pow_nonneg mp 3) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left total d0,aa,bb,cc]

lemma pair_loss {p : Profile} {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) (small : δ≤p.D) (hc : p.Cap d) :
    4*((δ/(12*d^3))/4)*d*p.A*p.B ≤ p.m/4 := by
  have h := sums_cap hc
  have hp := p.ap; have hq := p.bp; have hr := p.cp
  have unit : 0≤p.D := hδ.le.trans small
  have e : δ*(p.A*p.B)≤3*d^2*p.m := calc
    _ ≤ p.D*(p.A*p.B+p.A*p.C+p.B*p.C) := by gcongr; nlinarith only [mul_nonneg hp.le hr.le,mul_nonneg hq.le hr.le]
    _ ≤ _ := h
  apply le_of_mul_le_mul_left (a:=12*d^3) ?_ (by positivity)
  field_simp; linarith only [e]

end Numeric

/-- A split with a short list of its nonempty position children, not necessarily all
positions. The `cover` field is the numerical conclusion of `two_column_loss` on the
actual parent rosters with a uniform class-pair quota of `ν*m`. -/
structure Prepared {T : Type*} (p : T→Profile) (t : T) (d : ℝ) (J : ℕ) (κ ν : ℝ) where
  P : Type
  X : Type
  [fp : Fintype P]
  [fx : Fintype X]
  [dx : DecidableEq X]
  child : P→T
  cut : ColumnConcentration.Cut P X (p t) (fun i => p (child i))
  proper : ∀i,(p t).Child (p (child i)) d
  count : Fintype.card P ≤ J
  mass : (1-κ)*(p t).m ≤ ∑i,(p (child i)).m
  cover : ∀x y,x≠y → ∀ρ : ℝ, 0 < ρ → cut.capture x ρ → cut.capture y ρ →
    (p t).m ≤ 4*ρ*d*(p t).A*(p t).B + (Fintype.card P:ℝ)^4*(ν*(p t).m)

attribute [instance] Prepared.fp Prepared.fx Prepared.dx

namespace Prepared
variable {T : Type*} {p : T→Profile} {t : T} {d κ ν : ℝ} {J : ℕ} (R : Prepared p t d J κ ν)

/-- Every listed child below relative mark mass `κ/(J+1)` costs at most `κ` in
TOTAL. All larger children have square-size ≥`(κ/(J+1))² S_parent`. Thus a limit bound
proved only at unbounded child sizes suffices for near-saturation on the fixed list. -/
theorem weighted {η ρ : ℝ} (hη : 0 < η) (hr : 0 < ρ) (hη₁ : η≤1) (hr₁ : ρ≤1)
    (hκ : 0 < κ) (hκ₁ : κ≤1) (hdis : 3*κ≤η*ρ/1000)
    (no : ∀i,¬(p t).Near (p (R.child i)) η)
    (density : ∀i, (κ/(J+1))^2*(p t).S ≤ (p (R.child i)).S →
      (1-κ)^3*(p (R.child i)).D≤(p t).D) :
    ∃x y, x≠y ∧ R.cut.capture x ρ ∧ R.cut.capture y ρ := by
  classical
  let u := p t
  let q (i : R.P) := p (R.child i)
  let s := 1-κ
  let r := κ/((J:ℝ)+1)
  let F := univ.filter fun i => r*u.m≤(q i).m
  let G := univ.filter fun i => ¬r*u.m≤(q i).m
  have rpos : 0 < r := by dsimp [r]; positivity
  have spos : 0 ≤ s := sub_nonneg.mpr hκ₁
  have mp := u.m_pos
  have gsmall : ∑i∈G,(q i).m ≤ κ*u.m := calc
    _ ≤ ∑_i∈G,r*u.m := sum_le_sum (fun i hi => (not_le.mp (mem_filter.mp hi).2).le)
    _ = (G.card:ℝ)*(r*u.m) := by simp
    _ ≤ ((J:ℝ)+1)*(r*u.m) := by
      have h : G.card≤J := (card_le_univ _).trans R.count
      gcongr; exact (Nat.cast_le.mpr h).trans (by linarith)
    _ = _ := by dsimp [r]; field_simp
  have split : (∑i∈F,(q i).m)+(∑i∈G,(q i).m)=∑i,(q i).m := sum_filter_add_sum_filter_not ..
  have keep : (1-2*κ)*u.m≤∑i∈F,(q i).m := by linarith only [R.mass,split,gsmall]
  let w (i : R.P) := if i∈F then s*(q i).m/u.m else 0
  have wt : 1-η*ρ/1000 ≤ ∑i,w i := calc
    _ ≤ s*(1-2*κ) := by dsimp [s]; nlinarith only [hdis,sq_nonneg κ]
    _ ≤ s*(∑i∈F,(q i).m)/u.m := (le_div_iff₀ mp).mpr (by linarith only [mul_le_mul_of_nonneg_left keep spos])
    _ = _ := by simp [w,sum_ite_mem,mul_sum,sum_div]
  let A (i : R.P) := (q i).A/u.A
  let B (i : R.P) := (q i).B/u.B
  let C (i : R.P) := (q i).C/u.C
  have ha (i) : 0≤A i := div_nonneg (q i).ap.le u.ap.le
  have hb (i) : 0≤B i := div_nonneg (q i).bp.le u.bp.le
  have hc (i) : 0≤C i := div_nonneg (q i).cp.le u.cp.le
  have cub (i) : (w i)^3≤(A i*B i)*(A i*C i)*(B i*C i) := by
    by_cases hh : i∈F
    · rw [show w i=s*(q i).m/u.m by simp [w,hh]]
      exact ColumnConcentration.discounted (density i (Numeric.big_child (R.proper i) rpos.le (mem_filter.mp hh).2))
    · simp only [w,if_neg hh,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
      exact mul_nonneg (mul_nonneg (mul_nonneg (ha i) (hb i)) (mul_nonneg (ha i) (hc i))) (mul_nonneg (hb i) (hc i))
  let X : ColumnConcentration.Data R.P R.X := {
    col:=R.cut.col,a:=A,b:=B,c:=C,lam:=R.cut.lam,w:=w,a0:=ha,b0:=hb,c0:=hc,
    lam0:=R.cut.nonneg,lamSum:=R.cut.norm,subtag:=R.cut.tag,budget:=R.cut.ab,
    aCol:=R.cut.a,bCol:=R.cut.b,cube:=cub }
  have w1 : η*ρ≤η := mul_le_of_le_one_right hη.le hr₁
  have w0 : 0 < η*ρ := mul_pos hη hr
  rcases X.alternative (κ:=η*ρ/1000) wt (α:=η/24) (ρ:=ρ) (by linarith) (by linarith) hr (by nlinarith only [w0]) with hm|hh
  · obtain ⟨i,hA,hB,hC⟩ := hm
    exfalso; apply no i
    exact ⟨(le_div_iff₀ u.ap).mp ((by linarith : 1-η≤1-(7*(η*ρ/1000)+3*(η/24))).trans hA),
      (le_div_iff₀ u.bp).mp ((by linarith : 1-η≤1-2*(7*(η*ρ/1000)+3*(η/24))).trans hB),
      (le_div_iff₀ u.cp).mp ((by linarith : 1-η≤1-(10*(η*ρ/1000)+4*(η/24))).trans hC)⟩
  · exact hh
end Prepared

/-- Exclude near-extremizing sequences. The list cardinal bound `J` is chosen BEFORE
the per-line-pair quota `ν`: the loss due to the roster of two columns is of order
`J⁴ ν`. Importantly, no bound dependent on this unknown `J` is needed for tightness. -/
theorem exclude {T : Type*} (p : T→Profile) {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (cap : ∀t,(p t).Cap d)
    (prep : ∀ κ : ℝ, 0 < κ → ∃ J : ℕ, ∀ν : ℝ, 0 < ν → ∃B : ℕ,
      ∀ t, δ≤(p t).D → (B:ℝ)≤(p t).S → Nonempty (Prepared p t d J κ ν)) :
    ¬∀n : ℕ, ∃t, (n:ℝ)≤(p t).S ∧ δ≤(p t).D := by
  intro rich
  obtain ⟨Δ,hD,Dcap,extrema⟩ := extremize p hd cap rich
  let η := δ/(12*d^3)
  let ρ := η/4
  let κ := η*ρ/4000
  have η0 : 0 < η := by dsimp [η]; positivity
  have η1 : η≤1 := by apply (div_le_one (by positivity)).mpr; linarith [pow_pos hd 3]
  have ρ0 : 0 < ρ := by dsimp [ρ]; positivity
  have ρ1 : ρ≤1 := by dsimp [ρ]; linarith
  have hpos : 0 < η*ρ := mul_pos η0 ρ0
  have κ0 : 0 < κ := by dsimp [κ]; positivity
  have κ1 : κ≤1 := by dsimp [κ]; nlinarith only [η1, mul_le_of_le_one_right η0.le ρ1]
  have hqual : 3*κ≤η*ρ/1000 := by dsimp [κ]; linarith
  obtain ⟨J,hJ⟩ := prep κ κ0
  let ν := 1/(4*((J:ℝ)+1)^4)
  have νpos : 0 < ν := by dsimp [ν]; positivity
  obtain ⟨B,hB⟩ := hJ ν νpos
  let ε := κ*δ/4
  have εpos : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨N₀,upper,lower⟩ := extrema ε εpos
  let r := κ/((J:ℝ)+1)
  have rp : 0 < r := by dsimp [r]; positivity
  obtain ⟨N,hN⟩ := exists_nat_ge ((N₀:ℝ)/r^2)
  obtain ⟨t,ht,htD,htHi,balanced⟩ := lower (max B N)
  have tB : (B:ℝ) ≤ (p t).S := (Nat.cast_le.mpr ((le_max_left B N).trans (le_max_left _ _))).trans ht
  have tN : (N:ℝ) ≤ (p t).S := (Nat.cast_le.mpr ((le_max_right B N).trans (le_max_left _ _))).trans ht
  have large : (N₀:ℝ) ≤ r^2*(p t).S := by
    rw [mul_comm]; exact (div_le_iff₀ (sq_pos_of_pos rp)).mp (hN.trans tN)
  obtain ⟨R⟩ := hB t htD tB
  have dHi (i : R.P) (hi : r^2*(p t).S ≤ (p (R.child i)).S) : (1-κ)^3*(p (R.child i)).D ≤ (p t).D := by
    have s0 : 0≤1-κ := sub_nonneg.mpr κ1
    have s1 : 1-κ≤1 := by linarith
    have s3 : (1-κ)^3 ≤ 1-κ := by
      rw [pow_succ,pow_succ,pow_one]
      exact (mul_le_of_le_one_right (mul_nonneg s0 s0) s1).trans (mul_le_of_le_one_right s0 s1)
    have D0 : 0≤Δ+ε := by linarith
    calc
      _ ≤ (1-κ)^3*(Δ+ε) := by gcongr; exact (upper _ (large.trans hi)).le
      _ ≤ (1-κ)*(Δ+ε) := mul_le_mul_of_nonneg_right s3 D0
      _ ≤ Δ-ε := by dsimp [ε]; nlinarith only [mul_le_mul_of_nonneg_left hD κ0.le,mul_nonneg (sq_nonneg κ) hδ.le,mul_pos κ0 hδ]
      _ ≤ _ := htHi.le
  obtain ⟨x,y,hxy,cx,cy⟩ := R.weighted η0 ρ0 η1 ρ1 κ0 κ1 hqual
    (fun i => balanced _ (R.proper i)) dHi
  have num : (Fintype.card R.P:ℝ)^4*ν ≤ 1/4 := calc
    _ ≤ ((J:ℝ)+1)^4*ν := by gcongr; exact (Nat.cast_le.mpr R.count).trans (by linarith)
    _ = _ := by dsimp [ν]; field_simp
  have rest : (Fintype.card R.P:ℝ)^4*(ν*(p t).m) ≤ (p t).m/4 := by
    linarith only [mul_le_mul_of_nonneg_right num (p t).m_pos.le]
  have loss : 4*ρ*d*(p t).A*(p t).B≤(p t).m/4 := Numeric.pair_loss hd hδ htD (cap t)
  linarith only [R.cover x y hxy ρ ρ0 cx cy,(p t).m_pos,loss,rest]

/-- Relate the auxiliary profile potentials to ordinary quadratic density, even for
unbalanced input role rosters. -/
lemma boosts (p : Profile) {δ : ℝ} (hδ : 0≤δ) (hm : δ*(p.A+p.B+p.C)^2≤p.m) :
    δ^3≤p.D ∧ δ^2*(p.A+p.B+p.C)≤p.S := by
  let n := p.A+p.B+p.C
  have a0 := p.ap; have b0 := p.bp; have c0 := p.cp
  have A : p.A≤n := by dsimp [n]; linarith
  have B : p.B≤n := by dsimp [n]; linarith
  have C : p.C≤n := by dsimp [n]; linarith
  have h0 : 0≤n := a0.le.trans A
  have vol : p.V≤n^3 := by rw [show n^3=n*n*n by ring]; unfold Profile.V; gcongr
  have pos : 0≤δ*n^2 := by positivity
  refine ⟨(le_div_iff₀ (sq_pos_of_pos p.v_pos)).mpr ?_,(le_div_iff₀ p.v_pos).mpr ?_⟩
  · calc
      _ ≤ δ^3*(n^3)^2 := by gcongr; exact p.v_pos.le
      _ = (δ*n^2)^3 := by ring
      _ ≤ p.m^3 := pow_le_pow_left₀ pos hm 3
  · calc
      _ ≤ (δ^2*n)*n^3 := by gcongr
      _ = (δ*n^2)^2 := by ring
      _ ≤ p.m^2 := pow_le_pow_left₀ pos hm 2

/-- Conditional uniform little-o for one-fixed-role prefix families. The assumptions
are a finite tight split list (with tolerance `κ`) and an arbitrarily sparse fixed-pair
roster quota `ν` on the unbounded tail, in addition to the hereditary geometry in
`Prepared`. No child-size bound, finite depth bound, global shape optimization, or
upper bound on the number of positions or vertical tags is required. -/
theorem sparse {T : Type*} (p : T→Profile) {d : ℝ} (hd : 0 < d) (cap : ∀t,(p t).Cap d)
    (prep : ∀ δ : ℝ, 0 < δ → ∀κ : ℝ, 0 < κ → ∃ J : ℕ, ∀ν : ℝ, 0 < ν → ∃B : ℕ,
      ∀ t, δ≤(p t).D → (B:ℝ)≤(p t).S → Nonempty (Prepared p t d J κ ν)) :
    ∀ ε : ℝ, 0 < ε → ∃N : ℕ, ∀t, (N:ℝ) ≤ (p t).A+(p t).B+(p t).C →
      (p t).m < ε*((p t).A+(p t).B+(p t).C)^2 := by
  intro ε hε
  by_contra! h
  apply exclude p hd (pow_pos hε 3) cap (prep _ (pow_pos hε 3))
  intro n
  obtain ⟨N,hN⟩ := exists_nat_ge ((n:ℝ)/ε^2)
  obtain ⟨t,ht,hq⟩ := h N
  obtain ⟨a,b⟩ := boosts (p t) hε.le hq
  exact ⟨t,((div_le_iff₀ (sq_pos_of_pos hε)).mp (hN.trans ht)).trans ((mul_comm _ _).le.trans b),a⟩
end Erdos104.PrefixConservation
