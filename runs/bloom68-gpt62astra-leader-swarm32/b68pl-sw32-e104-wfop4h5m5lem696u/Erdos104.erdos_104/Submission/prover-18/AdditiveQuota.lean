import Submission.AdditiveFrames

/-! # Three fixed transverse slopes: the uniform finite-prefix quota

A near-extremal profile has no near-full proper descendant. Small occupied
positions have negligible mass by genuine injective-tag extraction. At the
remaining positions, the density ceiling yields a nearly saturated ordered
three-way overlap on the actual child fractions, forcing a near-full child.
-/

noncomputable section
namespace Erdos104.AdditiveFrames
open Finset SmallChildren SmallChildren.Roster YoungOrder YoungOverlap ModalExtraction

private def tol (ε : ℝ) (hε : 0<ε) := (Frame.tolerance.{0,0,0,0} ε hε).choose
private lemma tol_pos {ε : ℝ} (hε : 0<ε) : 0<tol ε hε := (Frame.tolerance.{0,0,0,0} ε hε).choose_spec.1
private lemma tol_lt {ε : ℝ} (hε : 0<ε) : tol ε hε<1 := (Frame.tolerance.{0,0,0,0} ε hε).choose_spec.2.1

variable {A B C E : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]
variable (P : Roster A B C E) (D : Chart P)

lemma near_child {ε : ℝ} (hε : 0<ε) (h : P.M.Nonempty) (w : (D.vals P) → ℝ)
    (hc : ∀ i : D.vals P, (w i)^3 ≤
      ((prof (D.child P i) (D.child_nonempty P i)).V / (prof P h).V)^2)
    (sum : 1-tol ε hε ≤ ∑i,w i) :
    ∃ i, (prof P h).Near (prof (D.child P i) (D.child_nonempty P i)) ε := by
  classical
  let F := D.frame P h
  let p := prof P h; let q (i : D.vals P) := prof (D.child P i) (D.child_nonempty P i)
  let a (i : D.vals P) := (q i).A/p.A
  let b (i : D.vals P) := (q i).B/p.B
  let c (i : D.vals P) := (q i).C/p.C
  have ha (i) : a i ≤ F.a.w (F.x i) := by
    have hu : ((D.child P i).Aset.card:ℝ) ≤ (fib P.Aset D.x i.val.1).card := Nat.cast_le.mpr (card_le_card (D.roleA P i))
    exact div_le_div_of_nonneg_right hu (show 0≤(P.Aset.card:ℝ) by positivity)
  have hb (i) : b i ≤ F.b.w (F.y i) := by
    have hu : ((D.child P i).Bset.card:ℝ) ≤ (fib P.Bset D.y i.val.2).card := Nat.cast_le.mpr (card_le_card (D.roleB P i))
    exact div_le_div_of_nonneg_right hu (show 0≤(P.Bset.card:ℝ) by positivity)
  have hz (i) : c i ≤ F.c.w (F.z i) := by
    have hu : ((D.child P i).Cset.card:ℝ) ≤ (fib P.Cset D.z (i.val.1+i.val.2)).card := Nat.cast_le.mpr (card_le_card (D.roleC P i))
    exact div_le_div_of_nonneg_right hu (show 0≤(P.Cset.card:ℝ) by positivity)
  have ha0 (i) : 0≤a i := div_nonneg (q i).ap.le p.ap.le
  have hb0 (i) : 0≤b i := div_nonneg (q i).bp.le p.bp.le
  have hc0 (i) : 0≤c i := div_nonneg (q i).cp.le p.cp.le
  have hu (i : D.vals P) := mem_univ i
  have h1 (i) : a i*b i ≤ F.μ i := mul_le_mul (ha i) (hb i) (hb0 i) ((ha0 i).trans (ha i))
  have h2 (i) : a i*c i ≤ F.ν i := mul_le_mul (ha i) (hz i) (hc0 i) ((ha0 i).trans (ha i))
  have h3 (i) : b i*c i ≤ F.ξ i := mul_le_mul (hb i) (hz i) (hc0 i) ((hb0 i).trans (hb i))
  let Q : Pattern F.S := {
    a:=fun i => a i*b i, b:=fun i => a i*c i,c:=fun i => b i*c i,w:=w,
    a0:=fun i _ => mul_nonneg (ha0 i) (hb0 i), b0:=fun i _ => mul_nonneg (ha0 i) (hc0 i), c0:=fun i _ => mul_nonneg (hb0 i) (hc0 i),
    sub_a:=(sum_le_sum fun i _ => h1 i).trans F.subμ,sub_b:=(sum_le_sum fun i _ => h2 i).trans F.subν,
    sub_c:=(sum_le_sum fun i _ => h3 i).trans F.subξ,cube:=fun i _ => (hc i).trans_eq (by
      change ((q i).V/p.V)^2=a i*b i*(a i*c i)*(b i*c i)
      dsimp only [a,b,c,Profile.V]; ring)}
  obtain ⟨i,hi,hxy,hxz,hyz⟩ := (Frame.tolerance.{0,0,0,0} ε hε).choose_spec.2.2 _ _ _ _ F (D.ordered P h) Q
    (fun i _ => h1 i) (fun i _ => h2 i) (fun i _ => h3 i) sum
  have hx1 := (ha i).trans (F.a.le_one _ (F.xmem _ hi)); have hy1 := (hb i).trans (F.b.le_one _ (F.ymem _ hi))
  have hx := hxy.trans (mul_le_of_le_one_right (ha0 i) hy1)
  have hy := hxy.trans (mul_le_of_le_one_left (hb0 i) hx1)
  have hzz := hxz.trans (mul_le_of_le_one_left (hc0 i) hx1)
  exact ⟨i,(le_div_iff₀ p.ap).mp hx,(le_div_iff₀ p.bp).mp hy,(le_div_iff₀ p.cp).mp hzz⟩


namespace Chart
omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
def tiny (L : ℕ) := P.M.filter (fun e => (D.rows P (D.pos P e)).card≤L)

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
lemma tiny_cap (L : ℕ) (v : ℝ×ℝ) : (fib (D.tiny P L) (D.pos P) v).card ≤ L := by
  classical
  by_cases hl : (D.rows P v).card≤L
  · exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans hl
  · suffices fib (D.tiny P L) (D.pos P) v=∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro e he; obtain ⟨he,hp⟩ := mem_filter.mp he
    exact hl (hp ▸ (mem_filter.mp he).2)

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] in
lemma sum_large (L : ℕ) :
    (∑ i : D.vals P, if L<(D.rows P i.val).card then (D.rows P i.val).card else 0) + (D.tiny P L).card = P.M.card := by
  classical
  let M := P.M.filter (fun e => ¬ (D.rows P (D.pos P e)).card≤L)
  have hM (e) (he : e∈M) : D.pos P e∈D.vals P := mem_image_of_mem _ (mem_filter.mp he).1
  have h (v) : (fib M (D.pos P) v).card = if L<(D.rows P v).card then (D.rows P v).card else 0 := by
    have he : fib M (D.pos P) v = if L<(D.rows P v).card then D.rows P v else ∅ := by
      ext e; by_cases hp : D.pos P e=v
      · split_ifs with hn <;> simp [fib,M,hp,not_le,rows] at * <;> tauto
      · split_ifs <;> simp [fib,M,rows,hp]
    rw [he]; split_ifs <;> simp
  rw [sum_coe_sort (D.vals P) (fun v => if L<(D.rows P v).card then (D.rows P v).card else 0)]; simp_rw [← h]; rw [fib_cover M _ _ hM,add_comm]
  exact card_filter_add_card_filter_not _

theorem tiny_sparse {j H L : ℕ} (hrep : P.rep D.x D.y D.z j (size P)) :
    H*j*(D.tiny P L).card ≤ (3*j*L+H^4)*(size P)^2 := by
  obtain ⟨hA,hB,hC⟩ := le_size P; apply P.small D.x D.y D.z hA hB hC _ (filter_subset ..) (D.tiny_cap P L) _ hrep
  intro v; apply (card_le_card (t:=fib (D.tiny P L) (D.pos P) (v.2,v.1-v.2)) ?_).trans (D.tiny_cap P L _)
  intro e he; obtain ⟨he,hu⟩ := mem_filter.mp he; obtain ⟨hz,hx⟩ := Prod.mk.inj hu
  exact mem_filter.mpr ⟨he,Prod.ext hx (by change D.y (P.b e)=_; linarith [D.on e (mem_filter.mp he).1])⟩
end Chart

lemma size_bound (h : P.M.Nonempty) {d : ℕ} (cap : Caps P d) : (prof P h).D*(size P:ℝ)^2 ≤ (d:ℝ)^2*(prof P h).m := by
  let p := prof P h; obtain ⟨h1,h2,h3⟩ := profile_cap P cap h
  have chk (x y : ℝ) (hxy : x*y=p.V) (hu : p.m ≤ d*y) : p.D*x^2 ≤ (d:ℝ)^2*p.m := by
    unfold Profile.D; rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos p.v_pos)]
    calc
      _ = p.m^2*(p.m*x^2) := by ring
      _ ≤ ((d:ℝ)*y)^2*(p.m*x^2) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ p.m_pos.le hu _) (mul_nonneg p.m_pos.le (sq_nonneg _))
      _ = _ := by rw [← hxy]; ring
  simp only [size,Nat.cast_max]; change p.D*(max p.A (max p.B p.C))^2 ≤ _
  rcases max_choice p.A (max p.B p.C) with ha|hbc
  · rw [ha]; exact chk p.A (p.B*p.C) (by unfold Profile.V; ring) (by simpa [p,mul_assoc] using h3)
  · rw [hbc]; rcases max_choice p.B p.C with hb|hc
    · rw [hb]; exact chk p.B (p.A*p.C) (by unfold Profile.V; ring) (by simpa [p,mul_assoc] using h2)
    · rw [hc]; exact chk p.C (p.A*p.B) (by unfold Profile.V; ring) (by simpa [p,mul_assoc] using h1)

private lemma params (L : ℕ) {κ δ d : ℝ} (hk : 0<κ) (hd : 0<δ) (hc : 0<d) :
    ∃ H j : ℕ, ∀ (m t n : ℕ), H*j*t ≤ (3*j*L+H^4)*n^2 → δ*(n:ℝ)^2 ≤ d^2*m → 2*(t:ℝ) ≤ κ*m := by
  let c := δ*κ/(4*d^2)
  have h : 0<c := by dsimp [c]; positivity
  obtain ⟨H,hH⟩ := exists_nat_gt (3*L/c)
  obtain ⟨j,hj⟩ := exists_nat_gt ((H:ℝ)^3/c)
  have hH' := (div_lt_iff₀ h).mp hH; have hj' := (div_lt_iff₀ h).mp hj
  have hh0 : 0<(H:ℝ) := (by positivity : (0:ℝ) ≤ 3*L/c).trans_lt hH
  have hj0 : 0<(j:ℝ) := (by positivity : (0:ℝ) ≤ H^3/c).trans_lt hj
  refine ⟨H,j,?_⟩
  intro m t n hsum hδ
  have hh : (H:ℝ)*j*t ≤ (3*j*L+(H:ℝ)^4)*n^2 := by exact_mod_cast hsum
  have hleft : (3*(j:ℝ)*L+H^4)*n^2 ≤ ((H:ℝ)*j)*(2*c*n^2) := by
    calc
      _ ≤ (((j:ℝ)*(H*c))+(H:ℝ)*(j*c))*n^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith only [mul_le_mul_of_nonneg_left hH'.le hj0.le,mul_le_mul_of_nonneg_left hj'.le hh0.le]
      _ = _ := by ring
  have ht := le_of_mul_le_mul_left (hh.trans hleft) (mul_pos hh0 hj0)
  calc
    2*(t:ℝ) ≤ 2*(2*c*n^2) := by gcongr
    _ = κ*(δ*(n:ℝ)^2)/d^2 := by dsimp [c]; ring
    _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos hc)).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hδ hk.le])

private lemma rich_prof (h : P.M.Nonempty) {J n : ℕ} (hj : 0<J) (hs : size P ≤ n) (hd : n^2 ≤ J*P.M.card) :
    (n:ℝ)/(J:ℝ)^2 ≤ (prof P h).S ∧ 1/(J:ℝ)^3 ≤ (prof P h).D := by
  let p := prof P h
  have a : p.A≤n := Nat.cast_le.mpr ((le_size P).1.trans hs)
  have b : p.B≤n := Nat.cast_le.mpr ((le_size P).2.1.trans hs)
  have c : p.C≤n := Nat.cast_le.mpr ((le_size P).2.2.trans hs)
  have hvol : p.V≤n^3 := by
    change p.A*p.B*p.C≤_; calc _ ≤ (n:ℝ)*n*n := by gcongr <;> first | exact p.ap.le | exact p.bp.le | exact p.cp.le
                                _ = _ := by ring
  have hmd : (n:ℝ)^2 ≤ J*p.m := by dsimp [p,Profile.m,prof]; exact_mod_cast hd
  have hJ : 0<(J:ℝ) := Nat.cast_pos.mpr hj
  change (n:ℝ)/(J:ℝ)^2 ≤ p.m^2/p.V ∧ 1/(J:ℝ)^3 ≤ p.m^3/p.V^2
  refine ⟨(div_le_div_iff₀ (sq_pos_of_pos hJ) p.v_pos).mpr ?_,(div_le_div_iff₀ (pow_pos hJ _) (sq_pos_of_pos p.v_pos)).mpr ?_⟩
  · calc
      _ ≤ (n:ℝ)*n^3 := by gcongr
      _ = ((n:ℝ)^2)^2 := by ring
      _ ≤ (J*p.m)^2 := pow_le_pow_left₀ (sq_nonneg _) hmd _
      _ = _ := by ring
  · calc
      _ ≤ ((n:ℝ)^3)^2 := by rw [one_mul]; exact pow_le_pow_left₀ p.v_pos.le hvol _
      _ = ((n:ℝ)^2)^3 := by ring
      _ ≤ (J*p.m)^3 := pow_le_pow_left₀ (sq_nonneg _) hmd _
      _ = _ := by ring

private lemma mass_id (q : Profile) : q.D*q.m=q.S^2 := by unfold Profile.D Profile.S; ring

private lemma cube_transfer (p q : Profile) {c : ℝ} (h : c^3*q.D ≤ p.D) :
    (c*q.m/p.m)^3 ≤ (q.V/p.V)^2 := by
  unfold Profile.D at h; rw [← mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos q.v_pos) (sq_pos_of_pos p.v_pos)] at h
  rw [div_pow,div_pow,div_le_div_iff₀ (pow_pos p.m_pos _) (sq_pos_of_pos p.v_pos)]; linarith only [h]

/-- Uniformly over a family closed under its proper occupied position children,
three fixed transverse slope roles admit no positive-density sequence provided
true injectively tagged subrosters admit none. Label spaces may vary across rows,
there is no bound on slope/offset multiplicity or prefix depth, and no topology
or realizability condition beyond the returned additive splits is assumed here. -/
theorem quota {T : Type*} {A B C E : T→Type*}
    [∀t, DecidableEq (A t)] [∀t, DecidableEq (B t)] [∀t, DecidableEq (C t)]
    (P : ∀t, Roster (A t) (B t) (C t) (E t)) (ne : ∀t,(P t).M.Nonempty) {d : ℕ} (hd : 0<d) (hc : ∀t, Caps (P t) d)
    (atlas : ∀j : ℕ, ∃N:ℕ, ∀t, 1<(P t).M.card → N ≤ size (P t) →
      ∃ D : Chart (P t), D.split (P t) ∧ (P t).rep D.x D.y D.z j (size (P t)) ∧
        ∀ i : D.vals (P t), ∃u, prof (P u) (ne u) = prof (D.child (P t) i) (D.child_nonempty (P t) i)) :
    ∀J : ℕ, ∃N:ℕ, ∀ t n, N≤n → size (P t)≤n → J*(P t).M.card ≤ n^2 := by
  classical
  intro J; by_cases hj : J=0
  · simp [hj]
  have hJ : 0<J := Nat.pos_of_ne_zero hj
  by_contra! fail
  let p (t : T) := prof (P t) (ne t)
  let δ : ℝ := 1/(J:ℝ)^3
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have rich (n : ℕ) : ∃t, (n:ℝ)≤(p t).S ∧ δ≤(p t).D := by
    obtain ⟨t,m,hm,hsize,hmass⟩ := fail (n*J^2)
    have h := rich_prof _ (ne t) hJ hsize hmass.le
    refine ⟨t,le_trans ?_ h.1,h.2⟩
    exact (le_div_iff₀ (show 0<(J:ℝ)^2 by positivity)).mpr (by exact_mod_cast hm)
  obtain ⟨Δ,hΔ,hcap,hlim⟩ := extremize p hd' (fun t => profile_cap (P t) (hc t) (ne t)) rich
  let ε := δ/(12*(d:ℝ)^3)
  have hε : 0<ε := by dsimp [ε]; positivity
  let κ := tol ε hε
  have hκ : 0<κ := tol_pos hε
  have hκ' : κ<1 := tol_lt hε
  let g := δ*κ/8
  have hg : 0<g := by dsimp [g]; positivity
  obtain ⟨N₀,ceiling,nearmax⟩ := hlim g hg
  obtain ⟨L,hL⟩ := exists_nat_gt ((N₀:ℝ)^2/δ)
  have hl : (N₀:ℝ)^2 ≤ L*δ := ((div_lt_iff₀ hδ).mp hL).le
  obtain ⟨H,j,math⟩ := params L hκ hδ hd'
  obtain ⟨N,ready⟩ := atlas j
  obtain ⟨t,htsize,htd,htn,nochild⟩ := nearmax (d^2*(N+2))
  let F := P t
  have htf : ((d:ℝ)^2)*(N+2) ≤ (p t).S := by
    apply le_trans ?_ htsize; exact_mod_cast le_max_left (d^2*(N+2)) N₀
  have hAa := (Profile.size_cap (profile_cap (P t) (hc t) (ne t))).1
  have hbnd : N+2 ≤ F.Aset.card := by
    have hh : (N:ℝ)+2 ≤ F.Aset.card := le_of_mul_le_mul_left (htf.trans hAa) (sq_pos_of_pos hd')
    exact_mod_cast hh
  have hm : 1<F.M.card := by have h1 : F.Aset.card ≤ F.M.card := card_image_le; omega
  obtain ⟨D,hsplit,hrep,child⟩ := ready t hm (le_trans (by omega : N ≤ F.Aset.card) (le_size F).1)
  let K := D.vals F
  let q (i : K) := prof (D.child F i) (D.child_nonempty F i)
  let a := 1-κ/2
  have ha : 0<a := by dsimp [a]; linarith
  have ha1 : a≤1 := by dsimp [a]; linarith
  let w (i : K) := if L<(q i).marks then a*(q i).m/(p t).m else 0
  have hDcut : a^3*(Δ+g) ≤ Δ-g := by
    have ha3 : a^3≤a := by calc a^3 = a^2*a := by ring
                                 _ ≤ 1*a := by gcongr; exact pow_le_one₀ ha.le ha1
                                 _ = a := one_mul _
    have x := mul_le_mul_of_nonneg_right ha3 (show 0≤Δ+g by linarith)
    apply x.trans; dsimp only [a,g]; nlinarith only [mul_le_mul_of_nonneg_right hΔ hκ.le,
      mul_nonneg hδ.le hκ.le,mul_nonneg (mul_nonneg hδ.le hκ.le) hκ.le]
  have cube (i : K) : (w i)^3 ≤ ((q i).V/(p t).V)^2 := by
    dsimp only [w]; split_ifs with hb
    · obtain ⟨u,hu⟩ := child i; change p u=q i at hu
      apply cube_transfer
      have hQi : (q i).D ≤ Δ+g := by
        by_cases hb' : (N₀:ℝ)≤(q i).S
        · exact hu ▸ (ceiling u (hu ▸ hb')).le
        · have hq := ((q i).m_pos).le; have hsq : 0≤(q i).S := div_nonneg (sq_nonneg _) (q i).v_pos.le
          have hx := pow_le_pow_left₀ hsq (le_of_not_ge hb') 2
          have hcL : (L:ℝ) ≤ (q i).m := Nat.cast_le.mpr hb.le
          have hqD : (q i).D ≤ δ := le_of_mul_le_mul_right (calc
            _ = _ := mass_id _
            _ ≤ _ := hx
            _ ≤ _ := hl
            _ ≤ _ := by rw [mul_comm δ]; exact mul_le_mul_of_nonneg_right hcL hδ.le) (q i).m_pos
          linarith
      exact ((mul_le_mul_of_nonneg_left hQi (pow_nonneg ha.le _)).trans hDcut).trans htn.le
    · simpa using sq_nonneg ((q i).V/(p t).V)
  have hN : δ*(size F:ℝ)^2 ≤ d^2*(p t).m :=
    (mul_le_mul_of_nonneg_right htd (sq_nonneg _)).trans (size_bound F (ne t) (hc t))
  have htiny := math F.M.card (D.tiny F L).card (size F) (D.tiny_sparse F hrep) hN
  have hsum : 1-κ≤∑i,w i := by
    let f (i : K) : ℕ := if L<(q i).marks then (q i).marks else 0
    have hfn : (∑i,f i)+(D.tiny F L).card=F.M.card := D.sum_large F L
    have hf : (∑i,(f i:ℝ))+(D.tiny F L).card=(p t).m := by change _ = (F.M.card:ℝ); exact_mod_cast hfn
    have hw (i : K) : w i=(a*(f i:ℝ))/(p t).m := by dsimp [f,w,Profile.m]; split_ifs <;> simp
    simp_rw [hw]; rw [← sum_div,← mul_sum,le_div_iff₀ (p t).m_pos]
    change 2*(↑(D.tiny F L).card:ℝ) ≤ κ*(p t).m at htiny
    have hm' : a*(p t).m ≤ ∑ i,(f i:ℝ) := by dsimp only [a]; linarith only [hf,htiny]
    calc
      _ ≤ a*(a*(p t).m) := by dsimp [a]; nlinarith only [mul_nonneg (sq_nonneg κ) (p t).m_pos.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hm' ha.le
  obtain ⟨i,hi⟩ := near_child F D hε (ne t) w cube hsum
  obtain ⟨u,hu⟩ := child i; change p u=q i at hu
  apply nochild u
  · rw [hu]; exact child_prof F D hsplit (hc t) (ne t) i
  · rw [hu]; exact hi

end Erdos104.AdditiveFrames
