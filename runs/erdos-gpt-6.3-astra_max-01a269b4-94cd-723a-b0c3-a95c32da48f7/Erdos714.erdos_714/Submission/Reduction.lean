import Submission.Incidence

/-!
# From balanced Zarankiewicz lower bounds to smooth links

A dense `K_{r,r}`-free graph for large `r` implies asymmetric extremal graphs with the
additional property that **all** proper codegrees are close to the critical sizes (in the
exponent). The loss of one unit in the exponent is relative to an arbitrary scale `k`.
-/

open Finset SimpleGraph Filter

namespace Erdos714

variable {V : Type*}

/-- Proper codegrees have the critical dimensions, and no `s`-set from `Y` has `t`
common neighbours in `X`. The empty set is included. -/
def SmoothSide (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) (s t Q k : ℕ) : Prop :=
  ∀ S ⊆ Y, (#S < s → Q^(k*(s-#S) - 1) ≤ #(common G X S) ∧
    #(common G X S) ≤ Q^(k*(s-#S) + 1)) ∧ (#S = s → #(common G X S) < t)

/-- Parameters in the link construction. We extract dimensions `s,t` from a graph of
dimension `r`, using critical scale `q = (p^M)^k`. -/
structure Parameters (p r s t k M : ℕ) : Prop where
  hs : 2 ≤ s
  ht : 2 ≤ t
  hk : 2 ≤ k
  hr : k*s*t + s + t < r
  hM : 7*r^2 ≤ M
  hp : 3*r ≤ p

section Params
variable {p r s t k M a b : ℕ}

namespace Parameters

lemma flip (h : Parameters p r s t k M) : Parameters p r t s k M where
  hs := h.ht
  ht := h.hs
  hk := h.hk
  hr := by rw [mul_right_comm]; have := h.hr; omega
  hM := h.hM
  hp := h.hp

lemma hr2 (h : Parameters p r s t k M) : 2 ≤ r := by have := h.hr; have := h.hs; omega
lemma hp3 (h : Parameters p r s t k M) : 3 ≤ p := by have := h.hp; have := h.hr2; omega
lemma hM7 (h : Parameters p r s t k M) : 7 ≤ M := by nlinarith [h.hM, h.hr2]
lemma hMr (h : Parameters p r s t k M) : 3*r+1 ≤ M := by nlinarith [h.hM, h.hr2]

lemma dim1 (h : Parameters p r s t k M) (ha : a + t = r) :
    0 < a ∧ a ≤ r ∧ k*s*t < a := by have := h.hr; omega

lemma dim2 (h : Parameters p r s t k M) (hb : b + s = r) :
    0 < b ∧ b ≤ r ∧ k*t*s < b := h.flip.dim1 hb

end Parameters

private lemma cut_power {p e n : ℕ} (hp : 0 < p) (h : e ≤ n) :
    ∃ Z : ℕ, 1 ≤ Z ∧ p^e * Z = p^n := by
  exact ⟨p^(n-e), Nat.one_le_pow _ _ hp, by rw [← pow_add, Nat.add_sub_of_le h]⟩

private lemma swap_exponent (ha : a+t = r) (hb : b+s = r) : r*a + t*b = r*b + s*a := by
  nlinarith [congrArg (· * b) ha, congrArg (· * a) hb]

private lemma smaller_exponent (h : Parameters p r s t k M) (ha : a+t = r)
    {i : ℕ} (hi : i < s) :
    4*r^2+1 + (M*k*r)*(b+i) + (1 + M*(k*(s-i)-1))*a ≤ M*k*(r*b+s*a) := by
  have hal := h.dim1 ha
  have h0 : k*t*i < a := by
    refine lt_of_le_of_lt ?_ hal.2.2
    rw [mul_right_comm k s t]
    exact Nat.mul_le_mul_left _ hi.le
  have h1 : 1 ≤ k*(s-i) := by have := h.hk; exact Nat.mul_pos (by omega) (by omega)
  have h2 : k*(s-i)-1 + 1 + k*i = k*s := by
    rw [Nat.sub_add_cancel h1, ← mul_add, Nat.sub_add_cancel hi.le]
  have h3 : 4*r^2+1+a + M*(k*t*i) ≤ M*a := by
    calc
      _ ≤ M + M*(k*t*i) := Nat.add_le_add_right (by nlinarith [h.hM, h.hr2, hal.2.1]) _
      _ = M * (k*t*i+1) := by ring
      _ ≤ M*a := Nat.mul_le_mul_left _ h0
  nlinarith only [h3, congrArg (fun z => M*z*a) h2, congrArg (fun z => M*k*i*z) ha]

private lemma upper_power (h : Parameters p r s t k M) {m : ℕ} (hm : m ≤ r) :
    (p^3 * (p^M)^k)^m * r ≤ (p^M)^(k*m + 1) := by
  have hp := h.hp
  have hp' := h.hp3
  calc
    _ ≤ (p^3 * (p^M)^k)^m * p := Nat.mul_le_mul_left _ (by omega)
    _ = p^((3+M*k)*m+1) := by rw [← pow_mul, ← pow_add, ← pow_mul, pow_succ]
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by nlinarith [h.hMr])

end Params

section AnchorBounds

variable {p r s t k M a b : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The family of all low-codegree extensions on one side. -/
def deficient [DecidableEq V] (X : Finset V) (p M k a b s : ℕ) : Finset (Finset V × Finset V) :=
  (range s).biUnion fun i => bad G X a b i (p * (p^M)^(k*(s-i)-1))

lemma deficient_bound [DecidableEq V] (h : Parameters p r s t k M) (X : Finset V) (ha : a+t = r)
    (hX : #X ≤ ((p^M)^k)^r) :
    p^(4*r^2+1) * #(deficient G X p M k a b s) ≤ s * ((p^M)^k)^(r*b+s*a) := by
  have hpp := h.hp3
  refine (Nat.mul_le_mul_left _ (card_biUnion_le (s := range s) (t := fun i =>
    bad G X a b i (p * (p^M)^(k*(s-i)-1))))).trans ?_
  rw [mul_sum]
  refine (sum_le_card_mul _ _ (((p^M)^k)^(r*b+s*a)) ?_).trans (by rw [card_range])
  intro i hi
  have hi' := mem_range.mp hi
  refine (Nat.mul_le_mul_left _ (bad_count G X a b i _)).trans ?_
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX _))).trans ?_
  have he := smaller_exponent (b := b) h ha hi'
  have hpw (n : ℕ) : p*p^n = p^(1+n) := by rw [pow_add, pow_one]
  simp only [← pow_mul, hpw, ← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  convert he using 1; ring

lemma many_anchors (h : Parameters p r s t k M) (X : Finset V) (ha : a+t = r) (hb : b+s = r)
    {Z D : ℕ} (hz : 1 ≤ Z) (heq : p^3 * Z = ((p^M)^k)^(r-1)) (hD : p * Z ≤ D)
    (hX : #X ≤ ((p^M)^k)^r) (he : ((p^M)^k)^r * D ≤ ∑ x ∈ X, #(common G X {x})) :
    ((p^M)^k)^(r*b+s*a) ≤ p^(4*r^2) * #(anchors G X a b) := by
  obtain ⟨ha',har,_⟩ := h.dim1 ha
  obtain ⟨hb',hbr,_⟩ := h.dim2 hb
  have hp := h.hp
  have hp' := h.hp3
  have hr := h.hr2
  have hs := h.hs
  have hk := h.hk
  let q := (p^M)^k
  have hp0 : 0 < p := by omega
  have hW : ∃ W, 1 ≤ W ∧ p^(3*b+1) * W = q^s := by
    unfold q
    rw [← pow_mul p M k, ← pow_mul p (M*k) s]
    apply cut_power hp0
    exact (le_trans (by omega : 3*b+1 ≤ 3*r+1) h.hMr).trans
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < k)).trans (Nat.le_mul_of_pos_right _ (by omega)))
  obtain ⟨W,hw,hw'⟩ := hW
  have hZ : (q^r)^b * (p*W) ≤ q^r * Z^b := by
    apply Nat.le_of_mul_le_mul_left (c := p^(3*b)) _ (by positivity)
    calc
      _ = (q^r)^b * q^s := by rw [← hw', pow_succ]; ring
      _ = q^r * (q^(r-1))^b := by
        rw [← pow_mul q r b, ← pow_add, ← pow_mul q (r-1) b, ← pow_add]
        congr 1
        nlinarith [congrArg (· * b) (Nat.sub_add_cancel (by omega : 1 ≤ r))]
      _ ≤ p^(3*b) * (q^r * Z^b) := by
        change p^3 * Z = q^(r-1) at heq
        rw [← heq, mul_pow, ← pow_mul p 3 b]
        apply le_of_eq; ring
  have hL := anchors_lower G X hX ha' hb' (by omega : 3*a ≤ p) (by omega) hz hw hD he hZ
  calc
    _ = p^((3*b+1)*a) * ((q^r)^b * W^a) := by
      change q^(r*b+s*a) = _
      rw [pow_add, pow_mul q r, pow_mul q s, ← hw', mul_pow, pow_mul p]
      ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right hp0 (by nlinarith [Nat.mul_le_mul hbr har])) hL


lemma good_anchor [DecidableEq V] (h : Parameters p r s t k M) (X : Finset V)
    (ha : a+t = r) (hb : b+s = r) (hX : #X ≤ ((p^M)^k)^r)
    (hcount : ((p^M)^k)^(r*b+s*a) ≤ p^(4*r^2) * #(anchors G X a b)) :
    ∃ A B : Finset V, (A,B) ∈ anchors G X a b ∧ (A,B) ∉ deficient G X p M k a b s ∧
      (B,A) ∉ deficient G X p M k b a t := by
  by_contra! hbad
  let U := deficient G X p M k a b s
  let W := deficient G X p M k b a t
  have hsub : anchors G X a b ⊆ U ∪ W.image Prod.swap := by
    rintro ⟨A,B⟩ hAB
    by_cases hU : (A,B) ∈ U
    · exact mem_union_left _ hU
    · exact mem_union_right _ (mem_image.mpr ⟨(B,A),hbad A B hAB hU,rfl⟩)
  let n := ((p^M)^k)^(r*b+s*a)
  have hw : p^(4*r^2+1) * #W ≤ t * n := by
    have he := deficient_bound (b := a) G h.flip X hb hX
    rw [swap_exponent ha hb] at he
    exact he
  have hu := deficient_bound (b := b) G h X ha hX
  have hp := h.hp
  have hr := h.hr
  have hpos : 0 < p := by have := h.hp3; omega
  have hle : #(anchors G X a b) ≤ #U + #W :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  apply lt_irrefl (p * n)
  calc
    _ ≤ p * (p^(4*r^2) * #(anchors G X a b)) := Nat.mul_le_mul_left _ hcount
    _ ≤ p^(4*r^2+1) * (#U + #W) := by rw [pow_succ' p (4*r^2), mul_assoc]; gcongr
    _ ≤ s * n + t * n := by rw [mul_add]; exact Nat.add_le_add hu hw
    _ < _ := by
      rw [← add_mul]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by unfold n; positivity)

lemma smooth_of_good [DecidableEq V] [Fintype V] (h : Parameters p r s t k M)
    (hf : (completeBipartiteGraph (Fin r) (Fin r)).Free G)
    (hN : Fintype.card V = ((p^M)^k)^r) (ha : a+t = r) (hb : b+s = r)
    {Z D : ℕ} (hz : 1 ≤ Z) (heq : p^3 * Z = ((p^M)^k)^(r-1)) (hD : p * Z + r ≤ D)
    {A B : Finset V} (hAB : (A,B) ∈ anchors G (core G D) a b)
    (hgood : (A,B) ∉ deficient G (core G D) p M k a b s) :
    SmoothSide G (link G (core G D) A B) (link G (core G D) B A) s t (p^M) k := by
  intro S hS
  refine ⟨fun hi => ?_, link_free G hf ha hb hAB hS⟩
  have hp := h.hp
  have hr := h.hr2
  have hpp : 0 < p := by have := h.hp3; omega
  have har := (h.dim1 ha).2.1
  constructor
  · have hg : (A,B) ∉ bad G (core G D) a b (#S) (p * (p^M)^(k*(s-#S)-1)) :=
      fun hu => hgood (mem_biUnion.mpr ⟨#S, mem_range.mpr hi, hu⟩)
    have hlow := link_lower G hAB hS hg
    have hpow : 1 ≤ (p^M)^(k*(s-#S)-1) := Nat.one_le_pow _ _ (by positivity)
    have step := Nat.mul_le_mul_right ((p^M)^(k*(s-#S)-1)) (show 1+a ≤ p by omega)
    rw [add_mul, one_mul] at step
    have := Nat.le_mul_of_pos_right a hpow
    omega
  · let m := s-#S
    have hcard : m + #(B ∪ S) = r := by
      have hB : #B = b := ((mem_anchors G).mp hAB).2.2.2.1
      rw [card_union_of_disjoint (link_disjoint G hS), hB]
      unfold m; omega
    have hmr : m ≤ r := by omega
    have hcap := codegree_ext G hf (B ∪ S) hcard (by omega) hz hD
    rw [hN] at hcap
    rw [common_link]
    refine (card_le_card sdiff_subset).trans ?_
    apply Nat.le_of_mul_le_mul_right (c := Z^m) _ (by positivity)
    refine hcap.trans ?_
    let q := (p^M)^k
    have hq : q^r = p^3 * q * Z := by
      change p^3 * Z = q^(r-1) at heq
      rw [mul_right_comm, heq, ← pow_succ, Nat.sub_add_cancel (by omega)]
    change (q^r)^m * r ≤ _
    rw [hq, mul_pow, mul_right_comm _ (Z^m)]
    exact Nat.mul_le_mul_right _ (upper_power h hmr)

/-- Finite combinatorial link lemma, in integer powers. -/
theorem extract [DecidableEq V] [Fintype V] (h : Parameters p r s t k M)
    (hf : (completeBipartiteGraph (Fin r) (Fin r)).Free G)
    (hN : Fintype.card V = ((p^M)^k)^r) (he :
      3 * (((p^M)^k)^r * ((p^M)^k)^(r-1)) ≤ p * #G.edgeFinset) :
    ∃ X Y : Finset V, SmoothSide G X Y s t (p^M) k ∧ SmoothSide G Y X t s (p^M) k := by
  have hr := h.hr2
  have hp := h.hp
  have hp' := h.hp3
  have hpp : 0 < p := by omega
  have hM := h.hM7
  have hk := h.hk
  have hZ : ∃ Z, 1 ≤ Z ∧ p^3 * Z = ((p^M)^k)^(r-1) := by
    rw [← pow_mul p M k, ← pow_mul p (M*k)]
    apply cut_power hpp
    have := Nat.le_mul_of_pos_right M (by omega : 0 < k)
    have := Nat.le_mul_of_pos_right (M*k) (by omega : 0 < r-1)
    omega
  obtain ⟨Z,hz,heq⟩ := hZ
  let D := p^2*Z
  have hD : p * Z + r ≤ D := by
    have : p*Z ≤ (p-1)*(p*Z) := Nat.le_mul_of_pos_left _ (by omega)
    have : p*Z + (p-1)*(p*Z) = D := by
      rw [← one_add_mul, Nat.add_sub_of_le (by omega), ← mul_assoc, ← sq]
    have := Nat.le_mul_of_pos_right p hz
    omega
  have hL : 3 * (Fintype.card V * D) ≤ #G.edgeFinset := by
    apply Nat.le_of_mul_le_mul_left _ hpp
    rw [hN]
    refine le_trans (le_of_eq ?_) he
    rw [← heq]
    unfold D
    ring
  have htrim := trim G D
  have hed : ((p^M)^k)^r * D ≤ ∑ x ∈ core G D, #(common G (core G D) {x}) := by
    rw [← hN]
    omega
  have hcore : #(core G D) ≤ ((p^M)^k)^r := (card_le_univ _).trans_eq hN
  have ha : r-t+t = r := Nat.sub_add_cancel (by have := h.hr; omega)
  have hb : r-s+s = r := Nat.sub_add_cancel (by have := h.hr; omega)
  have hcount := many_anchors G h _ ha hb hz heq (by omega : p*Z ≤ D) hcore hed
  obtain ⟨A,B,hAB,h1,h2⟩ := good_anchor G h _ ha hb hcore hcount
  exact ⟨_, _, smooth_of_good G h hf hN ha hb hz heq hD hAB h1,
    smooth_of_good G h.flip hf hN hb ha hz heq hD (swap_mem_anchors G hAB) h2⟩

end AnchorBounds

/-- The extremal lower bound, as a hypothesis throughout this reduction. -/
def Balanced : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) ≤
      (extremalNumber n (completeBipartiteGraph (Fin r) (Fin r)) : ℝ)

private lemma at_power (q r : ℕ) (hr : 2 ≤ r) :
    ((q^r : ℕ) : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) = ((q^r * q^(r-1) : ℕ) : ℝ) := by
  rw [← pow_add, Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_natCast]
  congr 1
  rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  field_simp
  ring

lemma graph_at_power {q r p : ℕ} {c : ℝ} (hr : 2 ≤ r) (hq : 0 < q) (hp : 3 ≤ (p : ℝ) * c)
    (he : c * ((q^r : ℕ) : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) ≤
      (extremalNumber (q^r) (completeBipartiteGraph (Fin r) (Fin r)) : ℝ)) :
    ∃ (G : SimpleGraph (Fin (q^r))) (_ : DecidableRel G.Adj),
      (completeBipartiteGraph (Fin r) (Fin r)).Free G ∧
      3 * (q^r * q^(r-1)) ≤ p * #G.edgeFinset := by
  let H := completeBipartiteGraph (Fin r) (Fin r)
  let m := extremalNumber (q^r) H
  have hle : 3 * (q^r * q^(r-1)) ≤ p * m := by
    rw [at_power q r hr] at he
    have h := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) (q^r * q^(r-1)))
    rw [mul_assoc (p : ℝ)] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left he (by positivity))
    exact_mod_cast h'
  have hm : m ≠ 0 := by
    intro hm
    rw [hm, mul_zero] at hle
    exact not_le_of_gt (by positivity) hle
  have hh : m-1 < extremalNumber (Fintype.card (Fin (q^r))) H := by
    rw [Fintype.card_fin]
    exact Nat.sub_one_lt hm
  obtain ⟨G,inst,hf,hg⟩ := (lt_extremalNumber_iff _ _).mp hh
  exact ⟨G,inst,hf,hle.trans (Nat.mul_le_mul_left _ (show m ≤ #G.edgeFinset by omega))⟩

/-- The simultaneous lower and upper bounds hold at an arbitrarily large scale `Q`.
For a disproof it would therefore suffice to rule them out for *one* choice of `s,t,k`. -/
theorem smooth_links (h : Balanced) (s t k L : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t) (hk : 2 ≤ k) :
    ∃ Q : ℕ, L ≤ Q ∧ ∃ n : ℕ, ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj)
      (X Y : Finset (Fin n)), SmoothSide G X Y s t Q k ∧ SmoothSide G Y X t s Q k := by
  let r := k*s*t+s+t+1
  let M := 7*r^2
  have hr : 2 ≤ r := by unfold r; omega
  obtain ⟨c,hc,hbound⟩ := h r hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbound
  obtain ⟨P,hP⟩ := exists_nat_ge (3/c)
  let p := N+P+L+3*r
  have params : Parameters p r s t k M :=
    ⟨hs, ht, hk, by unfold r; omega, le_rfl, by unfold p; omega⟩
  have hp : 3 ≤ (p : ℝ) * c := (div_le_iff₀ hc).mp
    (hP.trans (Nat.cast_le.mpr (by unfold p; omega)))
  have hpp : 0 < p := by unfold p; omega
  have hM := params.hM7
  have hq : p ≤ p^M := Nat.le_pow (by omega)
  have hpN : N ≤ ((p^M)^k)^r :=
    (le_trans (by unfold p; omega : N ≤ p) hq).trans
      ((Nat.le_pow (by omega : 0 < k)).trans (Nat.le_pow (by omega)))
  obtain ⟨G,inst,hf,he⟩ := graph_at_power hr (by positivity : 0 < (p^M)^k) hp (hN _ hpN)
  exact ⟨p^M, le_trans (by unfold p; omega : L ≤ p) hq, _, G, inst,
    extract G params hf (Fintype.card_fin _) he⟩

end Erdos714
