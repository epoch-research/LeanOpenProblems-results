import Submission.MetricCenter6
import Submission.Mobius7
import Submission.ComplexNode7

/-! Detecting tight dyads without a prescribed location, scale, or a real order
on longitudinal coordinates. The two calls to `exists_row_anchor` are on
actual label pairs (including the argmax/min tags for the second call).
The density costs therefore do not depend on the separation scale. -/
namespace Erdos101.Tight7
noncomputable section
open Finset
open scoped Classical
open CompGeo (slot)

abbrev Pt := ℂ × ℂ

variable {E V Z : Type*}

/-- Genuine, pair-injective marked labels. -/
def PairOn (u : Fin 4 → E → V) (S : Finset E) : Prop :=
  ∀ i j, i ≠ j → Set.InjOn (fun e => (u i e, u j e)) S

lemma PairOn.mono {u : Fin 4 → E → V} {S T : Finset E} (h : PairOn u S) (hT : T ⊆ S) :
    PairOn u T := fun i j hij => (h i j hij).mono hT

/-- The 0,1 pair is short relative to its longitudinal distances to the two
other marked sites. The two distant sites need not be near each other. -/
def Dyad [PseudoMetricSpace Z] (z : Fin 4 → Z) (τ : ℝ) : Prop :=
  ∀ j : Bool, dist (z 0) (z 1) ≤ τ*dist (z 0) (z (slot true j))

private def big (f : Bool → ℝ) := if f false ≤ f true then true else false
private def small (f : Bool → ℝ) := if f false ≤ f true then false else true
private lemma le_big (f : Bool → ℝ) (j : Bool) : f j ≤ f (big f) := by
  by_cases h : f false ≤ f true <;> cases j <;> (simp [big,h]; try linarith)
private lemma small_le (f : Bool → ℝ) (j : Bool) : f (small f) ≤ f j := by
  by_cases h : f false ≤ f true <;> cases j <;> (simp [small,h]; try linarith)

private lemma tagged {u : Fin 4 → E → V} {S : Finset E} (pair : PairOn u S) (m M : E → Bool) :
    Set.InjOn (fun e => ((m e, u (slot true (m e)) e),(M e, u (slot false (M e)) e))) S := by
  intro e he f hf h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨hm,hv⟩,hM,hw⟩ := h
  rw [←hm] at hv; rw [←hM] at hw
  exact pair _ _ (by cases m e <;> cases M e <;> decide) he hf (Prod.ext hv hw)

/-- A single center and macroscopic scale making a positive-density
subcollection of the pairs into two radial packets. True edge count `m`
versus retained `m'` satisfies `m⁴ ≤ 32 n⁶ m'`. -/
theorem center_scale [Fintype V] [Nonempty V] [PseudoMetricSpace Z]
    (S : Finset E) (hs : S.Nonempty) (u : Fin 4 → E → V) (p : V → Z)
    (pair : PairOn u S) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hp : ∀ e ∈ S, 0 < dist (p (u 0 e)) (p (u 1 e)))
    (tight : ∀ e ∈ S, Dyad (fun i => p (u i e)) (s^2/8)) :
    ∃ (q : V) (R : ℝ) (T : Finset E), 0 < R ∧ T ⊆ S ∧ S.card^4 ≤ 32*(Fintype.card V)^6*T.card ∧
      ∀ e ∈ T, ∀ j, dist (p (u (slot false j) e)) (p q) ≤ s*R ∧ s⁻¹*R ≤ dist (p (u (slot true j) e)) (p q) := by
  classical
  let n := Fintype.card V
  let D (e : E) := dist (p (u 0 e)) (p (u 1 e))
  obtain ⟨q,hQ⟩ := MetricCenter.exists_row_anchor S (u 0) (u 1) (fun a b => dist (p a) (p b))
    (fun _ _ => True) (pair _ _ (by decide)) (by simp)
  let r (v : V) := dist (p v) (p q)
  let Q := S.filter fun e => r (u 0 e) ≤ D e
  have hcnt : S.card^2 ≤ 2*n*n*Q.card := by simpa [Q,r,n,D] using hQ
  let near e j := r (u (slot false j) e)
  let far e j := r (u (slot true j) e)
  let M e := big (near e); let m e := small (far e)
  let b (e : E) := (M e, u (slot false (M e)) e)
  let a (e : E) := (m e, u (slot true (m e)) e)
  let P (x y : Bool × V) := 0 < r y.2 ∧ r y.2 ≤ s^2*r x.2
  have eligible e (he : e ∈ Q) : P (a e) (b e) := by
    obtain ⟨he,h₀⟩ := mem_filter.mp he
    have hpos : 0 < D e := hp e he
    have hlow : 0 < r (b e).2 := by
      have t := dist_triangle_right (p (u 0 e)) (p (u 1 e)) (p q)
      change D e ≤ r (u 0 e) + r (u 1 e) at t
      have h := le_big (near e) false; have h' := le_big (near e) true
      change r (u 0 e) ≤ r (b e).2 at h; change r (u 1 e) ≤ r (b e).2 at h'
      linarith
    refine ⟨hlow,?_⟩
    have hub : r (b e).2 ≤ 2*D e := by
      have t := dist_triangle (p (u 1 e)) (p (u 0 e)) (p q)
      rw [dist_comm (p (u 1 e)) (p (u 0 e))] at t; change r (u 1 e) ≤ D e+r (u 0 e) at t
      dsimp only [b]; cases h : M e <;> simp only [slot] <;> linarith
    have t := dist_triangle_right (p (u 0 e)) (p (a e).2) (p q)
    change dist (p (u 0 e)) (p (a e).2) ≤ r (u 0 e)+r (a e).2 at t
    have tt : D e ≤ (s^2/8)*dist (p (u 0 e)) (p (a e).2) := tight e he (m e)
    have ss : s^2 ≤ 1 := pow_le_one₀ hs0.le hs1
    nlinarith only [hub,tt,mul_le_mul_of_nonneg_left (t.trans (add_le_add_left h₀ _)) (sq_nonneg s),
      mul_le_mul_of_nonneg_right ss hpos.le,hpos.le]
  obtain ⟨t,ht⟩ := MetricCenter.exists_row_anchor Q a b (fun _ z => -r z.2) P
    (tagged (pair.mono (filter_subset ..)) m M) eligible
  let T := Q.filter fun e => P (a e) t ∧ r (b e).2 ≤ r t.2
  have hcnt' : Q.card^2 ≤ 8*n^2*T.card := by
    simpa only [T,n,Fintype.card_prod,Fintype.card_bool, neg_le_neg_iff,
      show 2*(2*Fintype.card V)*(2*Fintype.card V) = 8*(Fintype.card V)^2 by ring] using ht
  have bound : S.card^4 ≤ 32*n^6*T.card := calc
    S.card^4 = (S.card^2)^2 := by ring
    _ ≤ (2*n*n*Q.card)^2 := Nat.pow_le_pow_left hcnt 2
    _ = (4*n^4)*Q.card^2 := by ring
    _ ≤ (4*n^4)*(8*n^2*T.card) := Nat.mul_le_mul_left _ hcnt'
    _ = _ := by ring
  have htN : T.Nonempty := by
    by_contra hh; rw [not_nonempty_iff_eq_empty.mp hh,card_empty,mul_zero] at bound
    have p' := pow_pos (card_pos.mpr hs) 4; omega
  obtain ⟨e₀,he₀⟩ := htN
  have hrt := (mem_filter.mp he₀).2.1.1
  use q, r t.2/s,T, div_pos hrt hs0
  refine ⟨(filter_subset ..).trans (filter_subset ..),bound,?_⟩
  intro e he j
  obtain ⟨_,hp',hb⟩ := mem_filter.mp he
  constructor
  · rw [show s*(r t.2/s) = r t.2 by field_simp]; exact (le_big (near e) j).trans hb
  · change s⁻¹*(r t.2/s) ≤ far e j
    have hf : r (a e).2 ≤ far e j := small_le (far e) j
    calc s⁻¹*(r t.2/s) = r t.2/s^2 := by field_simp
      _ ≤ r (a e).2 := (div_le_iff₀ (sq_pos_of_pos hs0)).2 (hp'.2.trans_eq (mul_comm ..))
      _ ≤ _ := hf

/-- Only true marked geometry; other occupancies of a marked line need not
be specified, and globally not even a cap bound is required in this lemma. -/
structure Honest (S : Finset E) (u : Fin 4 → E → V) (p : V → Pt) (l : E → Pt) : Prop where
  pair : PairOn u S
  line : Set.InjOn l S
  member : ∀ e ∈ S, ∀ i, (p (u i e)).2 = (l e).1 * (p (u i e)).1 + (l e).2
  distinct : ∀ e ∈ S, Function.Injective (fun i => p (u i e))

section
variable {S T : Finset E} {u : Fin 4 → E → V} {p : V → Pt} {l : E → Pt}

lemma Honest.mono (h : Honest S u p l) (hT : T ⊆ S) : Honest T u p l :=
  ⟨h.pair.mono hT,h.line.mono hT,fun e he => h.member e (hT he),fun e he => h.distinct e (hT he)⟩

lemma Honest.perm (h : Honest S u p l) (ρ : Equiv.Perm (Fin 4)) : Honest S (u ∘ ρ) p l :=
  ⟨fun _ _ hij => h.pair _ _ (ρ.injective.ne hij),h.line,fun e he i => h.member e he (ρ i),
   fun e he => (h.distinct e he).comp ρ.injective⟩

lemma Honest.x_distinct (h : Honest S u p l) (e : E) (he : e ∈ S) :
    Function.Injective (fun i => (p (u i e)).1) := by
  intro i j h'
  dsimp only at h'
  exact h.distinct e he (Prod.ext h' (by rw [h.member e he i,h.member e he j,h']))

lemma Honest.rechart (h : Honest S u p l) {q : ℂ} {R c : ℝ} {a b : ℂ} (hR : R ≠ 0)
    (hb : b ≠ 0) (den : ∀ i, Mobius7.den q R c (p i).1 ≠ 0) :
    Honest S u (Mobius7.act q R c a b ∘ p) (Mobius7.line q R c a b ∘ l) := by
  refine ⟨h.pair,?_,?_,?_⟩
  · exact fun e he f hf hef => h.line he hf (Mobius7.line_injective hR hb hef)
  · intro e he i
    exact (Mobius7.meets_iff hR hb (den (u i e))).mpr (h.member e he i)
  · intro e he i j hij
    exact h.distinct e he (Mobius7.act_injective hR hb (den (u i e)) (den (u j e)) hij)

end

/-- Common normalized packet targets; only first coordinates are bounded. -/
def center (k : Bool) : ℂ := if k then 1 else 0

def InDisks (S : Finset E) (u : Fin 4 → E → V) (p : V → Pt) (ε : ℝ) :=
  ∀ e ∈ S, ∀ k j, dist (p (u (slot k j) e)).1 (center k) ≤ ε

/-- A single affine line-preserving chart with genuine marked endpoints, finite
denomination avoidance and an honest count bound. `p'` and `l'` are maps on the
whole original types, ensuring no point-wise projectivity choices. -/
theorem disks_of_tight [Fintype V] [Nonempty V] (S : Finset E) (hS : S.Nonempty)
    (u : Fin 4 → E → V) (p : V → Pt) (l : E → Pt) (h : Honest S u p l) {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1/4) (dyad : ∀ e ∈ S, Dyad (fun i => (p (u i e)).1) (s^2/8)) :
    ∃ (T : Finset E) (p' : V → Pt) (l' : E → Pt), T ⊆ S ∧ S.card^4 ≤ 32*(Fintype.card V)^6*T.card ∧
      Honest T u p' l' ∧ InDisks T u p' (4*s) := by
  obtain ⟨q,R,T,hR,hT,hcnt,hb⟩ := center_scale S hS u (Prod.fst ∘ p) h.pair hs (by linarith)
    (fun e he => dist_pos.mpr ((h.x_distinct e he).ne (by decide))) dyad
  obtain ⟨c,hc,hc',hden,hnear,hfar⟩ := Mobius7.rechart_two univ p (p q).1 hR hs hs'
  have hc0 : (-(c:ℂ)) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast (show c ≠ 0 by linarith))
  use T,Mobius7.act (p q).1 R c 1 (-c) ∘ p,Mobius7.line (p q).1 R c 1 (-c) ∘ l,hT,hcnt
  refine ⟨(h.mono hT).rechart hR.ne' hc0 (fun i => hden i (mem_univ _)),?_⟩
  intro e he k j; cases k
  · simp only [center, Bool.false_eq_true, ↓reduceIte, dist_zero_right]
    exact (hnear _ (hb e he j).1).trans (by linarith)
  · exact hfar _ (hb e he j).2

private lemma density {n d m M : ℕ} (hn : 0 < n) (hd : n^2 ≤ d*m) (h : m^4 ≤ 32*n^6*M) :
    n^2 ≤ (32*d^4)*M := by
  have hm : n^6*n^2 ≤ n^6*((32*d^4)*M) := calc
    _ = (n^2)^4 := by ring
    _ ≤ (d*m)^4 := Nat.pow_le_pow_left hd 4
    _ = d^4*m^4 := by ring
    _ ≤ d^4*(32*n^6*M) := Nat.mul_le_mul_left _ h
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hm (pow_pos hn _)

universe ve vv

/-- The geometric thin-disk conclusion of a component-energy bound. -/
def DiskSparse : Prop := ∀ d : ℕ, 0 < d → ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ,
  ∀ {E : Type ve} {V : Type vv} [Fintype V] (S : Finset E) (u : Fin 4 → E → V) (p : V → Pt) (l : E → Pt),
    N ≤ Fintype.card V → Honest S u p l → InDisks S u p r → d*S.card < (Fintype.card V)^2

/-- Pure (no coordinate) hereditary sparse bound after a component split
becomes available. `n` is the size of the catalogue shared by all four slots. -/
def EnergyBound : Prop := ∀ d : ℕ, 0 < d → ∃ K N : ℕ,
  ∀ {E : Type ve} {V : Type vv} [Fintype V] [DecidableEq V] (B : Finset E) (u : Fin 4 → E → V),
    N ≤ Fintype.card V → PairOn u B → (∀ (S : Fin 4 → Finset V) (T : Finset E) (M : ℕ), T ⊆ B → 2 ≤ T.card →
      (∀ i,(S i).card ≤ M) → (∀ e ∈ T, ∀ i, u i e ∈ S i) →
      (∀ i, ∀ a ∈ S i, M ≤ K * (T.filter fun e => u i e = a).card) →
        ∃ c : Fin 4 → V → Fin (4*M+1), CompGeo.Split S T (fun e i => u i e) M K c) →
        d*B.card < (Fintype.card V)^2

theorem disk_sparse_of_energy (hE : EnergyBound.{ve,vv}) : DiskSparse.{ve,vv} := by
  classical
  intro d hd
  obtain ⟨K,N,H⟩ := hE (16*d) (by positivity)
  let r : ℝ := 1/(512*(12*(K:ℝ)+1))
  have rt : 0 < r := by dsimp [r]; positivity
  use r,rt,N; intro E V _ S u p l hN h disks
  obtain ⟨B,hBS,hsize,hnode⟩ := ComplexNode7.hereditary S (fun e i => u i e) (fun _ => p) l center K
    rt.le (by norm_num : (0:ℝ)<1) (by simp [center,dist_eq_norm]) (by dsimp [r]; field_simp; linarith)
    h.member h.line h.pair (fun e he k => (h.distinct e he).ne (by cases k <;> decide)) disks
  have hh := H B u hN (h.pair.mono hBS) hnode
  exact lt_of_le_of_lt ((Nat.mul_le_mul_left d hsize).trans_eq (by ring)) hh

/-- Uniform tight dyads, including arbitrary role permutations and event
restrictions. This API is suitable after taking exact complex specializations. -/
def TightSparse : Prop := ∀ d : ℕ, 0 < d → ∃ τ : ℝ, 0 < τ ∧ ∃ N : ℕ,
  ∀ {E : Type ve} {V : Type vv} [Fintype V] (S : Finset E) (u : Fin 4 → E → V) (p : V → Pt) (l : E → Pt),
    N ≤ Fintype.card V → Honest S u p l → ∀ ρ : Equiv.Perm (Fin 4), ∀ B : Finset E, B ⊆ S →
      (∀ e ∈ B, Dyad (fun i => (p (u (ρ i) e)).1) τ) → d*B.card < (Fintype.card V)^2

theorem tight_sparse_of_disks (hD : DiskSparse.{ve,vv}) : TightSparse.{ve,vv} := by
  intro d hd
  obtain ⟨r,hr,N,H⟩ := hD (32*d^4) (by positivity)
  let s := min (1/4) (r/4)
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hsr : 4*s ≤ r := by linarith only [min_le_right (1/4) (r/4)]
  use s^2/8, by positivity, N+1
  intro E V _ S u p l hN h ρ B hB ht
  by_contra! hh
  have hn : 0 < Fintype.card V := by omega
  let _ := Fintype.card_pos_iff.mp hn
  have hBn : B.Nonempty := by
    by_contra hb
    rw [not_nonempty_iff_eq_empty.mp hb,card_empty,mul_zero] at hh
    have hpos := pow_pos hn 2; omega
  obtain ⟨T,p',l',_,hc,hhon,hdis⟩ := disks_of_tight B hBn (u ∘ ρ) p l ((h.mono hB).perm ρ) hs (min_le_left ..) ht
  exact (not_lt_of_ge (density hn hh hc)) (H T (u ∘ ρ) p' l' (by omega) hhon
    (fun e he k j => (hdis e he k j).trans hsr))

theorem tight_sparse_of_energy (hE : EnergyBound.{ve,vv}) : TightSparse.{ve,vv} :=
  tight_sparse_of_disks (disk_sparse_of_energy hE)



end
end Erdos101.Tight7



