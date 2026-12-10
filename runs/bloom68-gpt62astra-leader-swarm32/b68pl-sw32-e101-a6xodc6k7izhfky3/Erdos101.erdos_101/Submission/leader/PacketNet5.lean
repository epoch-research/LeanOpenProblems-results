import Submission.NormLimit17
import Submission.MetricCenter6
import Submission.Mobius7

/-! Uniform compact sector palette and freezing a near-three-plus-one realization. -/
namespace Erdos101.PacketNet
noncomputable section
open Finset Metric Filter
open scoped Classical Topology
open NormLimit17

def Safe (K : ℝ) (τ : Fin 3→ℂ) : Prop :=
  (∀i, ‖τ i‖≤K ∧ 1≤K*‖τ i‖) ∧ ∀i j,i≠j→1≤K*dist (τ i) (τ j)



def center (τ : Fin 3→ℂ) : Fin 4→ℂ := Fin.lastCases 0 τ
@[simp] lemma center_last (τ : Fin 3→ℂ) : center τ (Fin.last 3)=0 := Fin.lastCases_last
@[simp] lemma center_first (τ : Fin 3→ℂ) (i : Fin 3) : center τ i.castSucc = τ i := Fin.lastCases_castSucc i

def disk (τ : Fin 3→ℂ) (r : ℝ) (i : Fin 4) := closedBall (center τ i) r
lemma disk_compact (τ : Fin 3→ℂ) (r : ℝ) (i : Fin 4) : IsCompact (disk τ r i) := isCompact_closedBall ..
lemma center_sep {τ : Fin 3→ℂ} {K : ℝ} (ht : Safe K τ) {i j : Fin 4} (hij : i≠j) :
    1≤K*dist (center τ i) (center τ j) := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · exact (hij rfl).elim
  · rename_i j; simpa only [center_last,center_first,dist_zero_left] using (ht.1 j).2
  · rename_i i; simpa only [center_last,center_first,dist_zero_right] using (ht.1 i).2
  · rename_i i j; simpa using ht.2 i j (fun he => hij (congrArg Fin.castSucc he))
lemma disk_bound {τ : Fin 3→ℂ} {K r : ℝ} (hK : 1≤K) (ht : Safe K τ) (hr : r≤1)
    {i : Fin 4} {x : ℂ} (hx : x∈disk τ r i) : ‖x‖≤2*K := by
  have hc : ‖center τ i‖≤ K := by
    induction i using Fin.lastCases
    · rw [center_last,norm_zero]; linarith
    · rename_i i; simpa using (ht.1 i).1
  have h := norm_sub_norm_le x (center τ i)
  change dist x (center τ i) ≤ r at hx; rw [dist_eq_norm] at hx; linarith
lemma disk_sep {τ : Fin 3→ℂ} {K r : ℝ} (hK : 0≤K) (ht : Safe K τ) (hr : 8*K*r≤1)
    {i j : Fin 4} (hij : i≠j) {x y : ℂ} (hx : x∈disk τ r i) (hy : y∈disk τ r j) :
    1≤(2*K)*‖x-y‖ := by
  change dist x (center τ i) ≤ r at hx; change dist y (center τ j) ≤ r at hy
  have h1 := dist_triangle (center τ i) x (center τ j)
  have h2 := dist_triangle x y (center τ j)
  rw [dist_comm (center τ i) x] at h1
  have h3 := (center_sep ht hij).trans (mul_le_mul_of_nonneg_left (show dist (center τ i) (center τ j)≤2*r+dist x y by linarith) hK)
  rw [dist_eq_norm] at h3; nlinarith only [hr,h3]

section Freeze
variable {E : Type*} {P : Fin 4→Type*} (pt : (i : Fin 4)→E→P i)

/-- Include only true labels used by the selected marked subset in this role. -/
abbrev Active (B : Finset E) (i : Fin 4) := ↥(B.image (pt i))
def mark (B : Finset E) (i : Fin 4) (e : B) : Active pt B i := ⟨pt i e,mem_image_of_mem _ e.2⟩
def hit (B : Finset E) (p : Σ i, Active pt B i) (e : B) := mark pt B p.1 e=p.2

lemma mark_pair {B S : Finset E} (hS : B⊆S) {i j : Fin 4}
    (h : Set.InjOn (fun e => (pt i e,pt j e)) S) : Function.Injective (fun e : B => (mark pt B i e,mark pt B j e)) := by
  intro e f hef; apply Subtype.ext; apply h (hS e.2) (hS f.2); exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst hef)) (congrArg Subtype.val (congrArg Prod.snd hef))

/-- Allow arbitrary extensions to unused site/center IDs; bounds and incidences
are tested only on `B`. The tolerance of the fourth slope is separate from the
radius of the other three packets. -/
def Draw (B : Finset E) (τ : Fin 3→ℂ) (r tol : ℝ) := ∃ (s b : (i : Fin 4)→P i→ℂ) (z : E→ℂ × ℂ),
    Set.InjOn z B ∧ (∀ e∈B, ∀i, (z e).2 = s i (pt i e)*(z e).1 + b i (pt i e)) ∧
    (∀ e∈B,∀i:Fin 3, dist (s i.castSucc (pt i.castSucc e)) (τ i) ≤ r) ∧
    (∀ e∈B, ‖s (Fin.last 3) (pt (Fin.last 3) e)‖ ≤ tol)

/-- One fixed root web for *all* tolerances. Repetition of a palette entry alone
would not suffice: freeze the full subset of actual marks as well. -/
lemma freeze (S : Finset E) (A : Finset (Fin 3→ℂ)) (SafeCenter : (Fin 3→ℂ)→Prop)
    (r : ℝ) (hr : 0<r) (m loss : ℕ)
    (scene : ∀ tol : ℝ, 0<tol → ∃B ⊆ S,∃τ∈A, SafeCenter τ ∧ m≤loss*B.card ∧ Draw pt B τ r tol) :
    ∃B ⊆ S,∃τ ∈ A, SafeCenter τ ∧ m≤loss*B.card ∧
      Approximable (hit pt B) (fun p => disk τ r p.1) (fun p => p.1=Fin.last 3) (fun _ => 0) := by
  let a (n : ℕ) := min r (1/(n+1:ℝ))
  have hf : ∃ᶠ n : ℕ in atTop, ∃B∈S.powerset,∃τ∈A, SafeCenter τ ∧ m≤loss*B.card ∧ Draw pt B τ r (a n) := by
    apply Frequently.of_forall; intro n; obtain ⟨B,hB,rest⟩ := scene (a n) (by dsimp [a]; positivity)
    exact ⟨B,mem_powerset.mpr hB,rest⟩
  obtain ⟨B,hB,hf⟩ := S.powerset.frequently_exists.mp hf
  obtain ⟨τ,hτ,hf⟩ := A.frequently_exists.mp hf
  obtain ⟨_,hG,hD,_⟩ := hf.exists
  refine ⟨B,mem_powerset.mp hB,τ,hτ,hG,hD,?_⟩
  intro ε hε
  have hl : ∀ᶠ n : ℕ in atTop, 1/(n+1:ℝ)<ε := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hε)
  obtain ⟨n,h,hεn⟩ := (hf.and_eventually hl).exists
  obtain ⟨s,b,z,hz,hs,hd,h0⟩ := h.2.2
  let D : Realization (hit pt B) := {
    center := fun e => z e
    slope := fun p => s p.1 p.2
    offset := fun p => b p.1 p.2
    onRow := by rintro ⟨i,p⟩ e he; dsimp [hit] at he; change _=s i ↑p * _ + b i ↑p; rw [←he]; exact hs e e.2 i }
  have hlast (p : Active pt B (Fin.last 3)) : ‖s (Fin.last 3) p‖ ≤ a n := by
    obtain ⟨x,hx,hpx⟩ := mem_image.mp p.2; rw [←hpx]; exact h0 x hx
  refine ⟨D,fun e f hef => Subtype.ext (hz e.2 f.2 hef),?_,?_⟩
  · rintro ⟨i,p⟩; change dist (s i p) (center τ i) ≤ r
    induction i using Fin.lastCases with
    | last => rw [center_last,dist_zero_right]; exact (hlast p).trans (min_le_left ..)
    | cast j => rw [center_first]; obtain ⟨x,hx,hpx⟩ := mem_image.mp p.2; rw [←hpx]; exact hd x hx j
  · rintro ⟨i,p⟩ hi; change i=Fin.last 3 at hi; subst i
    exact (dist_zero_right _).le.trans ((hlast p).trans ((min_le_right ..).trans hεn.le))

end Freeze

/-- Extract one chest (center,scale) across a dense set of balanced triples. A
singleton far at the local diameter scale remains far at the *common* scale. -/
lemma common_tripod {E V : Type*} [Fintype V] [Nonempty V]
    (S : Finset E) (hS : S.Nonempty) (pt : Fin 4→E→V) (p : V→ℂ) (D : E→ℝ)
    (κ F : ℝ) (hk : 0<κ) (hF : 0≤F) (hD : ∀e∈S, 0<D e)
    (pair : ∀i j : Fin 3, i≠j → Set.InjOn (fun e => (pt i.castSucc e,pt j.castSucc e)) S)
    (hd : ∀e∈S, ∀i j : Fin 3, dist (p (pt i.castSucc e)) (p (pt j.castSucc e)) ≤ D e)
    (hs : ∀e∈S, ∀i j : Fin 3, i≠j → κ*D e ≤ dist (p (pt i.castSucc e)) (p (pt j.castSucc e)))
    (hfar : ∀e∈S, (F+4/κ)*(2/κ)*D e ≤ dist (p (pt (Fin.last 3) e)) (p (pt 0 e))) :
    ∃ (q : ℂ) (R : ℝ) (T : Finset E), T⊆S ∧ T.Nonempty ∧
      S.card^4 ≤ 288*(Fintype.card V)^6*T.card ∧ 0<R ∧
      (∀e∈T,∀i:Fin 3, dist (p (pt i.castSucc e)) q ≤ (4/κ)*R) ∧
      (∀e∈T,∀i j:Fin 3,i≠j→ (κ/2)*R ≤ dist (p (pt i.castSucc e)) (p (pt j.castSucc e))) ∧
      (∀e∈T, F*R ≤ dist (p (pt (Fin.last 3) e)) q) := by
  obtain ⟨q,t,T,hT,hc,hr,hx⟩ := MetricCenter.common_center_scale S hS
    (fun i e => pt i.castSucc e) p D κ hk hD pair hd hs
  let R := dist (p q) (p t)
  have hn : T.Nonempty := by
    by_contra! h; simp [h] at hc; exact hS.ne_empty hc
  have hnear (e) (he : e∈T) (i : Fin 3) : dist (p (pt i.castSucc e)) (p q) ≤ (4/κ)*R := by
    have h := (hx e he).1 i; rw [dist_comm (p q) (p (pt i.castSucc e))] at h
    apply (mul_le_mul_iff_right₀ hk).mp; dsimp [R]; calc
      _ ≤ 4 * dist (p q) (p t) := h
      _ = _ := by field_simp
  refine ⟨p q, R,T,hT,hn,hc,hr,hnear,fun e he i j hij => by linarith only [(hx e he).2 i j hij], ?_⟩
  intro e he
  have hr' : R ≤ (2/κ)*D e := by
    apply (mul_le_mul_iff_right₀ hk).mp; calc
      κ*R ≤ 2 * dist (p (pt (0:Fin 3).castSucc e)) (p (pt (1:Fin 3).castSucc e)) := (hx e he).2 0 1 (by decide)
      _ ≤ 2 * D e := by linarith only [hd e (hT he) 0 1]
      _ = _ := by field_simp
  have hf := hfar e (hT he)
  have hm : (F+4/κ)*R ≤ dist (p (pt (Fin.last 3) e)) (p (pt 0 e)) := by
    calc _ ≤ (F+4/κ)*((2/κ)*D e) := mul_le_mul_of_nonneg_left hr' (by positivity)
         _ ≤ _ := by rwa [←mul_assoc]
  have h0 := hnear e he 0
  have htri := dist_triangle (p (pt (Fin.last 3) e)) (p q) (p (pt 0 e))
  rw [dist_comm (p q) (p (pt 0 e))] at htri
  change dist (p (pt 0 e)) (p q) ≤ _ at h0
  nlinarith only [hm,h0,htri]

/-- The single-tolerance input only needs two lower bounds after the homography,
both depending on `κ` but not on the requested packet width. -/
lemma protected_constants {U L : ℝ} (hU : 0<U) (hL : 0<L) :
    ∃ K : ℝ, 1≤K ∧ ∀ w : ℝ,0<w → ∃ r : ℝ, 0<r ∧ r ≤ min 1 w ∧ 8*K*r≤1 ∧
      ∀ τ: Fin 3 → ℂ,
        (∀i, ‖τ i‖≤1+r) → (∀i,U-r ≤ ‖τ i‖) → (∀i j, i≠j → L-2*r ≤ dist (τ i) (τ j)) → Safe K τ := by
  let K := max 2 (max (2/U) (2/L))
  have h2 : 2≤K := le_max_left ..
  have hK : 0<K := by linarith
  have hKU : 2≤K*U := (div_le_iff₀ hU).mp ((le_max_left ..).trans (le_max_right ..))
  have hKL : 2≤K*L := (div_le_iff₀ hL).mp ((le_max_right ..).trans (le_max_right ..))
  refine ⟨K,by linarith,fun w hw => ?_⟩
  let r := min (min 1 w) (1/(8*K))
  have hr : 0<r := by dsimp [r]; positivity
  have h8 : 8*K*r≤1 := by
    rw [mul_comm (8*K),←le_div_iff₀ (by positivity : 0<8*K)]
    exact min_le_right ..
  have hr1 : r≤1 := (min_le_left ..).trans (min_le_left ..)
  refine ⟨r,hr,min_le_left ..,h8,fun τ hb hu hl => ⟨fun i => ⟨by linarith only [hb i,hr1,h2],?_⟩,?_⟩⟩
  · have := mul_le_mul_of_nonneg_left (hu i) hK.le; nlinarith only [this,hKU,h8]
  · intro i j hij; have := mul_le_mul_of_nonneg_left (hl i j hij) hK.le; nlinarith only [this,hKL,h8]

/-- Rewrite the cardinal inequality using the original raw density bound (no
limits of ratios and no dependence on the host size in the density loss). -/
lemma retain_dense (m n l t d : ℕ) (h : n^2≤d*m)
    (hc : m^4≤288*n^6*l*t) : n^2≤288*d^4*l*t := by
  by_cases hn : n=0
  · simp [hn]
  apply Nat.le_of_mul_le_mul_left (c:=n^6) _ (by positivity)
  calc n^6*n^2=(n^2)^4 := by ring
       _ ≤ (d*m)^4 := Nat.pow_le_pow_left h _
       _ = d^4*m^4 := by ring
       _ ≤ d^4*(288*n^6*l*t) := Nat.mul_le_mul_left _ hc
       _ = _ := by ring

/-- A labeled finite web before applying a single homography. All variables
except `pt` and the ambient mask are allowed to vary with the outer separation
`G`: not even the edge subfamily or the physical drawing is fixed in advance. -/
def BalancedAt {E V : Type*} [Fintype V] (S : Finset E) (pt : Fin 4→E→V) (κ G : ℝ) (d : ℕ) :=
  ∃ A ⊆ S, A.Nonempty ∧ (Fintype.card V)^2 ≤ d*A.card ∧
    ∃ (p : V→Mobius7.Pt) (l : E→Mobius7.Pt) (D : E→ℝ), Set.InjOn l A ∧
      (∀e∈A,∀i, Mobius7.meets (l e) (p (pt i e))) ∧
      (∀e∈A,0<D e) ∧
      (∀e∈A,∀i j:Fin 3, dist (p (pt i.castSucc e)).1 (p (pt j.castSucc e)).1 ≤ D e) ∧
      (∀e∈A,∀i j:Fin 3, i≠j → κ*D e ≤ dist (p (pt i.castSucc e)).1 (p (pt j.castSucc e)).1) ∧
      ∀e∈A,G*D e ≤ dist (p (pt (Fin.last 3) e)).1 (p (pt 0 e)).1

/-- Balanced inner triples at all outer ratios give an approximable root on
true active labels, with the last slot parallel. `K` comes BEFORE requested
width `w`, and the size loss `C` is independent of the ambient catalogue. -/
theorem packet_root (κ : ℝ) (hk : 0<κ) : ∃ K : ℝ, 1≤K ∧
    ∀ w : ℝ, 0<w → ∃r : ℝ, 0<r ∧ r ≤ min 1 w ∧ 8*K*r≤1 ∧
    ∀ d : ℕ, ∃ C : ℕ, ∀ {E V : Type} [Fintype V] [Nonempty V] (S : Finset E) (pt : Fin 4→E→V),
      (∀i j:Fin 4, i≠j → Set.InjOn (fun e => (pt i e, pt j e)) S) →
      (∀G : ℝ, 0<G → BalancedAt S pt κ G d) → ∃B ⊆ S, ∃τ:Fin 3→ℂ,
        Safe K τ ∧ (Fintype.card V)^2 ≤ C*B.card ∧
        Approximable (hit pt B) (fun p => disk τ r p.1) (fun p => p.1=Fin.last 3) (fun _ => 0) := by
  let M := 4/κ
  have hM : 0<M := by dsimp [M]; positivity
  obtain ⟨K,hK,hwidth⟩ := protected_constants (U:=1/(3*M+2)) (L:=(κ/2)/(3*M+2)^2) (by positivity) (by positivity)
  refine ⟨K,hK,fun w hw => ?_⟩
  obtain ⟨r,hr,hw,h8,hτsafe⟩ := hwidth w hw
  obtain ⟨P,hP⟩ := Mobius7.rechart_three hr
  refine ⟨r,hr,hw,h8,fun d => ⟨288*d^4*P.card,?_⟩⟩
  intro E V inst ne S pt hp hall
  suffices HH : ∀ tol : ℝ,0<tol → ∃B ⊆ S,∃τ ∈ P, Safe K τ ∧
      (Fintype.card V)^2 ≤ (288*d^4*P.card)*B.card ∧ Draw pt B τ r tol by
    obtain ⟨B,hB,τ,_,hτ,hd,ha⟩ := freeze pt S P (Safe K) r hr (Fintype.card V^2) (288*d^4*P.card) HH
    exact ⟨B,hB,τ,hτ,hd,ha⟩
  intro tol htol
  let F := max (2*(2*M+2)) (2/tol)
  have hF : 0<F := lt_of_lt_of_le (by positivity : 0<2*(2*M+2)) (le_max_left ..)
  obtain ⟨A,hA,ha,hsize,p,l,D,hin,hmark,hD,hd,hs,hfar⟩ := hall ((F+M)*(2/κ)) (by positivity)
  obtain ⟨q,R,T,hT,ht,hc,hR,hnear,hsep,houtside⟩ := common_tripod A ha pt (fun v => (p v).1) D κ F hk hF.le hD
    (fun i j hij => (hp i.castSucc j.castSucc (fun h => hij (Fin.castSucc_inj.mp h))).mono hA) hd hs hfar
  obtain ⟨c,_,_,hden,τ,hτ,B,hB,_,hBsize,hn⟩ := hP T ht univ p (fun e i => pt i.castSucc e) (pt (Fin.last 3)) q R M (κ/2) F hR hM.le (le_max_left ..) hnear hsep houtside
  have hBA := hB.trans hT
  have hcount : A.card^4 ≤ 288*(Fintype.card V)^6*P.card*B.card := by
    calc _ ≤ 288*(Fintype.card V)^6*T.card := hc
         _ ≤ 288*(Fintype.card V)^6*(P.card*B.card) := Nat.mul_le_mul_left _ hBsize
         _ = _ := by ring
  refine ⟨B,hBA.trans hA,τ,hτ,hτsafe τ hn.center_bnd hn.center_low hn.center_sep,
    retain_dense _ _ _ _ _ hsize hcount,?_⟩
  let p' (v) := Mobius7.act q R c 0 1 (p v)
  let l' (e) := Mobius7.line q R c 0 1 (l e)
  refine ⟨fun _ v => (p' v).1,fun _ v => -(p' v).2,fun e => ((l' e).1, -(l' e).2),?_,?_,
    fun e he i => (hn.near e he i).le,?_⟩
  · intro e he f hf hh
    have hh₁ := congrArg (Prod.fst : ℂ × ℂ → ℂ) hh
    have hh₂ := congrArg (Prod.snd : ℂ × ℂ → ℂ) hh
    have h' : l' e = l' f := Prod.ext hh₁ (neg_inj.mp hh₂)
    exact hin (hBA he) (hBA hf) (Mobius7.line_injective hR.ne' one_ne_zero h')
  · intro e he i
    have h' := (Mobius7.meets_iff (q:=q) (a:=0) hR.ne' (one_ne_zero : (1:ℂ)≠0) (hden (pt i e) (mem_univ _))).mpr (hmark e (hBA he) i)
    change (p' (pt i e)).2 = (l' e).1 * (p' (pt i e)).1 + (l' e).2 at h'
    change -(l' e).2 = (p' (pt i e)).1*(l' e).1 + -(p' (pt i e)).2
    linear_combination h'
  · intro e he; apply (hn.singleton e he).trans
    apply (div_le_iff₀ hF).mpr; rw [mul_comm tol]; exact (div_le_iff₀ htol).mp (le_max_right ..)

end
end Erdos101.PacketNet


