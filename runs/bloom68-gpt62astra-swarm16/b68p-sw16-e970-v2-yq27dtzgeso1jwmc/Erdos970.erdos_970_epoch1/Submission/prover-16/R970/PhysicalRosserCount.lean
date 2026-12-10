import Submission.R970.PhysicalRosserWords

/-! # Uniform physical Rosser compact counting
The only external arithmetic input is the elementary, formalized first Mertens
estimate `JacobPoly.Mertens.log_mass_error`, in `Mertens9`. -/
namespace PhysicalRosser
open Finset Real
noncomputable section

def tiny (B : Bins) := Icc 1 ((B.R+1)^(B.R+1))
def fullBox {L : ℝ} (A : Pool L) (B : Bins) (H : ℝ) :=
  joinS (tiny B) fun s => roughBox A B A.s.card (H+b s)

private lemma split_sorted (R : ℕ) (v : List ℕ) (hs : v.Pairwise (· > ·)) :
    ∃ a c, v=a++c ∧ (∀ q∈a, R<q) ∧ (∀ q∈c, q ≤ R) := by
  induction v with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons p v ih =>
    obtain ⟨hp,hs⟩ := List.pairwise_cons.mp hs
    by_cases h : R<p
    · obtain ⟨a,c,rfl,ha,hc⟩ := ih hs
      exact ⟨p::a,c,rfl,by simpa using And.intro h ha,hc⟩
    · exact ⟨[],p::v,rfl,by simp,by simp only [List.forall_mem_cons]; exact ⟨by omega,fun q hq => by have := hp q hq; omega⟩⟩

/-- A product represented by a physical decreasing near-legal tuple, with no
lower prime cutoff. Products are used here so that downstream statements on
integer moduli need no separate injectivity hypothesis. -/
def Witness (D : ℝ) (P : Finset ℕ) (d : ℕ) := ∃ v : List ℕ,
  v.prod=d ∧ v.Pairwise (· > ·) ∧ (∀ p∈v, p∈P) ∧ NearLegal D v

lemma full_mem {D H : ℝ} (A : Pool (log D)) (B : Bins) {d : ℕ} (hd : Witness D A.s d)
    (hH : 0  ≤  H) (hlo : log D ≤ H+b d) (hhi : H+b d ≤ log D+1) : d∈fullBox A B H := by
  obtain ⟨v,rfl,hs,hP,hv⟩ := hd
  obtain ⟨a,c,rfl,ha,hc⟩ := split_sorted B.R v hs
  obtain ⟨hs₁,hs₂,_⟩ := List.pairwise_append.mp hs
  have hA (p) (hp : p∈a) := hP p (by simp [hp]); have hC (p) (hp : p∈c) := hP p (by simp [hp])
  have a0 := List.prod_pos (fun p hp => (A.prime p (hA p hp)).pos)
  have c0 := List.prod_pos (fun p hp => (A.prime p (hC p hp)).pos)
  have ht : c.prod∈tiny B := by
    apply mem_Icc.mpr; refine ⟨c0,?_⟩
    have hlen : c.length  ≤  B.R+1 := by
      rw [← List.toFinset_card_of_nodup hs₂.nodup, ← card_range (B.R+1)]
      exact card_le_card fun p hp => mem_range.mpr (Nat.lt_succ_of_le (hc p (List.mem_toFinset.mp hp)))
    exact (c.prod_le_pow_card _ (fun p hp => Nat.le_succ_of_le (hc p hp))).trans (Nat.pow_le_pow_right (by omega) hlen)
  have hLog : b (a++c).prod = ell a + b c.prod := by
    rw [ell_prod (fun p hp => (A.prime p (hA p hp)).pos),List.prod_append]
    simp only [b,Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr a0.ne') (Nat.cast_ne_zero.mpr c0.ne')]
  rw [hLog] at hlo hhi
  have hr := rough_mem A B rfl (H:=H+b c.prod) (by linarith [show 0 ≤ b c.prod from log_natCast_nonneg _]) (l:=a.reverse)
    (by simpa only [List.reverse_reverse] using hv.prefix)
    (fun i hi => ha i (List.mem_reverse.mp hi)) (fun i hi => hA i (List.mem_reverse.mp hi))
    (List.pairwise_reverse.mpr hs₁) (by rw [ell_rev]; linarith) (by rw [ell_rev]; linarith)
  simpa [fullBox,List.prod_append,mul_comm] using mem_joinS (g:=fun s => roughBox A B A.s.card (H+b s)) ht hr

private def J (B : Bins) := (2*(B.E+2))^2 + 4*C B*(2*B.E)^2/B.u B.R
private lemma Jpos (B : Bins) : 0<J B := by unfold J; have := B.Epos; have := Cpos B; have := B.upos le_rfl; positivity
private lemma rough_poly {L H : ℝ} (A : Pool L) (B : Bins) (hH : 0 ≤ H) (hL : 0 ≤ L) :
    L^2*mass (roughBox A B A.s.card H)  ≤  J B * (1+H)^4 := by
  apply (roughBox_budget A B _ hH hL).trans
  have he := B.Epos; have hc := Cpos B; have hu := B.upos le_rfl
  have hx : H+B.E+2  ≤  (B.E+2)*(1+H) := by nlinarith [mul_nonneg hH (by linarith : 0 ≤ B.E+1)]
  have h1 : 2*(1+H)*(H+B.E+2)  ≤  (2*(B.E+2))*(1+H)^2 := by
    linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*(1+H))]
  have hx' : H+2*B.E  ≤  (2*B.E)*(1+H)^2 := by nlinarith [mul_nonneg hH (by linarith [B.E1] : 0 ≤ 4*B.E-1),mul_nonneg he.le (sq_nonneg H)]
  have h1' := pow_le_pow_left₀ (by positivity) h1 2
  have h2' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx' 2) (by positivity : 0 ≤ 4*C B/B.u B.R)
  unfold J; simp only [div_eq_mul_inv] at h2' ⊢; linarith only [h1',h2']

def K (B : Bins) := ∑ s∈tiny B, wt s*(J B*(1+b s)^4)
lemma K_nn (B : Bins) : 0  ≤  K B := by apply sum_nonneg; intro i _; exact mul_nonneg (wt_nn i) (mul_nonneg (Jpos B).le (by positivity))

/-- Multiplication by all possible microscopic suffixes costs an absolute
constant, not a factor depending on the tuple length or the shell. -/
lemma full_budget {L H : ℝ} (A : Pool L) (B : Bins) (hH : 0 ≤ H) (hL : 0 ≤ L) :
    L^2*mass (fullBox A B H)  ≤  K B * (1+H)^4 := by
  apply (mul_le_mul_of_nonneg_left (mass_joinS ..) (sq_nonneg L)).trans
  rw [mul_sum,K,sum_mul]; apply sum_le_sum; intro s hs
  have hb : 0 ≤ b s := log_natCast_nonneg _
  have h := rough_poly A B (add_nonneg hH hb) hL
  have H : (1+(H+b s))^4  ≤  ((1+b s)*(1+H))^4 := by gcongr; nlinarith [mul_nonneg hH hb]
  have h' := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left H (Jpos B).le)) (wt_nn s)
  convert h' using 1 <;> ring

/-- Also valid when the final even cutoff is ignored: the preceding legal
even step has three ordered factors of headroom (at most two more factors).
Empty/single/double prefixes instead use the top cap. -/
lemma NearLegal.level {D : ℝ} {v : List ℕ} (hD : 1 ≤ D) (h : NearLegal D v) (hs : v.Pairwise (· > ·))
    (hp : ∀ p∈v, p.Prime ∧ (p:ℝ)^2 ≤ D) : (v.prod:ℝ) ≤ D := by
  obtain ⟨w,rfl⟩ : ∃ w, v=w.reverse := ⟨v.reverse,by simp⟩
  have H (p) (hm : p∈w) := hp p (List.mem_reverse.mpr hm)
  have ho := List.pairwise_reverse.mp hs
  rw [List.prod_reverse]
  rcases w with _ | ⟨p,_|⟨q,_|⟨r,l⟩⟩⟩
  · simpa using hD
  · simp; obtain ⟨h,hcap⟩ := H p (by simp)
    have h1 : (1:ℝ)  ≤  p := Nat.one_le_cast.mpr h.one_le; nlinarith [sq_nonneg ((p:ℝ)-1)]
  · simp; have hcap := (H q (by simp)).2
    have hlt : (p:ℝ)  ≤  q := Nat.cast_le.mpr ((List.pairwise_cons.mp ho).1 q (by simp)).le
    nlinarith [mul_le_mul_of_nonneg_right hlt (Nat.cast_nonneg q (α:=ℝ))]
  · have hq := (List.pairwise_cons.mp ho).1 q (by simp)
    have hr := (List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).1 r (by simp)
    have hpq : (p:ℝ) ≤ q := Nat.cast_le.mpr hq.le; have hqr : (q:ℝ) ≤ r := Nat.cast_le.mpr hr.le
    have h1 : 1  ≤  (q:ℝ) := Nat.one_le_cast.mpr (H q (by simp)).1.one_le
    by_cases he : Even (l.length+1)
    · have hh := h l.reverse r [q,p] (by simp [List.reverse_cons,List.append_assoc]) (by simpa using he) (by simp)
      simp only [List.prod_reverse] at hh
      simp only [List.prod_cons,Nat.cast_mul]
      have hh' : (p:ℝ)*q*r  ≤  (r:ℝ)*r*r := by gcongr <;> linarith
      nlinarith only [hh,mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg l.prod (α:=ℝ))]
    · have he' : Even ((r::l).reverse.length+1) := by rw [Nat.even_iff] at he ⊢; simp; omega
      have hh := h (r::l).reverse q [p] (by simp [List.reverse_cons,List.append_assoc]) he' (by simp)
      simp only [List.prod_reverse] at hh
      change ((p*(q*(r::l).prod):ℕ):ℝ)  ≤  D
      simp only [Nat.cast_mul]
      have hqq : (p:ℝ)*q  ≤  (q:ℝ)*q*q := by
        nlinarith [mul_le_mul_of_nonneg_right hpq (Nat.cast_nonneg q (α:=ℝ)),mul_nonneg (sq_nonneg (q:ℝ)) (sub_nonneg.mpr h1)]
      nlinarith only [hh,mul_le_mul_of_nonneg_right hqq (Nat.cast_nonneg (r::l).prod (α:=ℝ))]

private def rate := exp (-(1:ℝ)/2)
private def series (j : ℕ) : ℝ := ((j:ℝ)+2)^4*rate^j
private lemma series_sum : Summable series := by
  have hp : 0<rate := exp_pos _
  have hlt : ‖rate‖ < 1 := by rw [Real.norm_of_nonneg hp.le]; unfold rate; rw [exp_lt_one_iff]; norm_num
  have hs := summable_pow_mul_geometric_of_norm_lt_one 4 hlt
  have hh := ((summable_nat_add_iff (f:=fun n : ℕ => (n:ℝ)^4*rate^n) 2).mpr hs).mul_right (1/rate^2)
  apply hh.congr; intro j; simp only [series,pow_add,Nat.cast_add,Nat.cast_ofNat]; field_simp
private lemma series_nn (j) : 0  ≤  series j := by unfold series rate; positivity
private lemma sqrt_charge {D : ℝ} {d j : ℕ} (hD : 0<D) (hd : 0<d) (hj : (j:ℝ) ≤ log D-b d) :
    √(D/d)  ≤  D*wt d*rate^j := by
  have hd' : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have hX := div_pos hD hd'
  rw [wt,rate,← div_eq_mul_one_div, ← exp_nat_mul, ← exp_log hX, ← exp_add, sqrt_eq_rpow] -- both sides in log scale
  rw [rpow_def_of_pos (exp_pos _),log_exp,Real.log_div hD.ne' hd'.ne']
  apply exp_le_exp.mpr; unfold b at hj; linarith

/-- Compact half-moment for any finite collection of PHYSICAL candidate
moduli. This includes arbitrary subsets of the primes up to `√D`. -/
theorem compact : ∃ M : ℝ, 0<M ∧ ∀ (D : ℝ), 1<D → ∀ P : Finset ℕ,
    (∀ p∈P, p.Prime ∧ (p:ℝ)^2 ≤ D) → ∀ S : Finset ℕ, (∀ d∈S, Witness D P d) →
      ∑ d∈S, √(D/d)  ≤  M*D/(log D)^2 := by
  obtain ⟨B⟩ := exists_bins
  let M := (K B)*(∑' j, series j)+1
  have hM : 0<M := by dsimp [M]; have := K_nn B; have : 0  ≤  ∑' n, series n := tsum_nonneg series_nn; positivity
  refine ⟨M,hM,?_⟩
  intro D hD P hP S hS
  let L := log D
  have hL : 0<L := log_pos hD
  have hD0 : 0<D := zero_lt_one.trans hD
  let A : Pool L := ⟨P,fun p hp => (hP p hp).1,fun p hp => by
    have h0 : (0:ℝ) < p := Nat.cast_pos.mpr (hP p hp).1.pos
    have hh := log_le_log (sq_pos_of_pos h0) (hP p hp).2
    simpa [b,log_pow,L] using hh⟩
  have hd (d) (h : d∈S) : 0<d ∧ (d:ℝ) ≤ D := by
    obtain ⟨v,rfl,hs,hp,hv⟩ := hS d h
    exact ⟨List.prod_pos (fun p hm => (hP p (hp p hm)).1.pos),hv.level hD.le hs (fun p hm => hP p (hp p hm))⟩
  let j (d : ℕ) := ⌊L-b d⌋₊
  let s (i : ℕ) := S.filter (fun d => j d=i)
  have hsl (i) (d) (h : d∈s i) : (i:ℝ) ≤ L-b d ∧ L-b d ≤ i+1 := by
    have hx := hd d (mem_filter.mp h).1
    have e : j d = i := (mem_filter.mp h).2
    rw [← e]
    have hn : 0  ≤  L-b d := sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr hx.1) hx.2)
    exact ⟨Nat.floor_le hn,(Nat.lt_floor_add_one _).le⟩
  have hbox (i : ℕ) : s i ⊆ fullBox A B ((i:ℝ)+1) := by
    intro d h; have H := hsl i d h
    exact full_mem A B (hS _ (mem_filter.mp h).1) (by positivity) (by linarith) (by linarith)
  have hsum (i : ℕ) : L^2*(∑ d∈s i, √(D/d))  ≤  D*(K B)*series i := by
    have h1 : ∑ d∈s i, √(D/d)  ≤  (mass (s i))*(D*rate^i) := by
      unfold mass; rw [sum_mul]; apply sum_le_sum; intro d hh
      exact (sqrt_charge hD0 (hd _ (mem_filter.mp hh).1).1 (hsl i d hh).1).trans_eq (by ring)
    have h2 := (mul_le_mul_of_nonneg_left (mass_mono (hbox i)) (sq_nonneg L)).trans
      (full_budget A B (by positivity : (0:ℝ) ≤ i+1) hL.le)
    have hp : 0 ≤ D*rate^i := by unfold rate; positivity
    unfold series; nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg L),mul_le_mul_of_nonneg_right h2 hp]
  have hfinal : L^2*(∑ d∈S, √(D/d))  ≤  D*(K B)*(∑' i, series i) := by
    rw [← sum_fiberwise_of_maps_to (t:=S.image j) (g:=j) (fun d h => mem_image_of_mem j h) (fun d => √(D/d)),mul_sum]
    apply (sum_le_sum (fun i (_ : i∈S.image j) => hsum i)).trans
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (series_sum.sum_le_tsum _ (fun i _ => series_nn i)) (mul_nonneg hD0.le (K_nn B))
  rw [le_div_iff₀ (sq_pos_of_pos hL)]; dsimp only [M]; dsimp only [L] at hfinal; linarith only [hfinal,hD0]

end
end PhysicalRosser
