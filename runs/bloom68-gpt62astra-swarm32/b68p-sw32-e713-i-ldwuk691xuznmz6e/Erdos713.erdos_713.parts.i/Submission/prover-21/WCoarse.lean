import Submission.WPalette

/-!
# Negligibility of the high-codegree wedge mass in the one-sided port compiler

A positive mass of heavy wedges supplies, by a dummy-only palette extraction, a
dense directed root-to-port relation. An arbitrary one-sided complete bipartite
subdivision in that relation lifts to the compiler: inside each complete cross-dummy
pair there are enough common neighbors to allocate all markers disjointly.
-/

namespace Erdos713.Coarse

open Function Finset Fintype SimpleGraph
open scoped Classical

variable {P L I K V : Type*} [Fintype P] [Fintype L] [Fintype I] [Fintype K] [Fintype V]

noncomputable def N (G : SimpleGraph V) (a : V) : Finset V := G.neighborFinset a
noncomputable def codeg (G : SimpleGraph V) (x y : V) : ℕ := #(N G x ∩ N G y)

/-- The ordered off-diagonal wedge mass above the strict threshold `h`. -/
noncomputable def tail (G : SimpleGraph V) (h : ℕ) : ℕ :=
  ∑ x, ∑ y, if x ≠ y ∧ h < codeg G x y then codeg G x y else 0

/-- Eligible dummies inside the lamp at `a` for an active candidate `x`. -/
noncomputable def Z (G : SimpleGraph V) (h : ℕ) (a x : V) :=
  (N G a).filter fun z => x ≠ z ∧ h < codeg G x z

lemma tail_eq (G : SimpleGraph V) (h : ℕ) :
    tail G h = ∑ a, ∑ x ∈ N G a, #(Z G h a x) := by
  let red (x z : V) := x ≠ z ∧ h < codeg G x z
  have hrow a : ∑ x ∈ N G a, #(Z G h a x) = ∑ x, ∑ z,
      if red x z ∧ G.Adj x a ∧ G.Adj z a then 1 else 0 := by
    have hh : N G a = univ.filter (fun x => G.Adj x a) := by
      ext x; simp [N, G.adj_comm (v := a)]
    simp only [Z, hh, card_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro x _
    by_cases hx : G.Adj x a
    · simp only [if_pos hx]; apply Finset.sum_congr rfl; intro z _
      dsimp only [red]; split_ifs <;> tauto
    · simp [hx]
  simp_rw [hrow]; unfold tail
  rw [sum_comm (f := fun a x => ∑ z, _)]
  apply Finset.sum_congr rfl; intro x _
  rw [sum_comm]; apply Finset.sum_congr rfl; intro z _
  change (if red x z then codeg G x z else 0) = _
  by_cases hr : red x z
  · have hs : N G x ∩ N G z = univ.filter (fun a => G.Adj x a ∧ G.Adj z a) := by ext; simp [N]
    simp only [hr, if_true, true_and, codeg, hs, card_filter]
  · simp [hr]

/-- Root, active, and one dummy palette per point role. -/
abbrev Hue (P : Type*) := Bool ⊕ P

/-- A colored pool with a common slot and role dependent dummy array at each anchor. -/
structure Pool (P I : Type*) {V : Type*} [Fintype V] (G : SimpleGraph V) (h : ℕ) where
  U : V → Finset V
  dummy : V → P × I → V
  c : V → Hue P
  mem {a x} : x ∈ U a → x ∈ N G a
  rootColor {a x} : x ∈ U a → c a = .inl false
  activeColor {a x} : x ∈ U a → c x = .inl true
  good {a x} : x ∈ U a → ∀ j, dummy a j ∈ Z G h a x
  dummyColor {a x} : x ∈ U a → ∀ j, c (dummy a j) = .inr j.1
  dummyInj {a x} : x ∈ U a → Function.Injective (dummy a)

/-- Finite tail-to-dense-pools inequality, before any subdivision theorem is used. -/
lemma find_pools (P I : Type*) [Fintype P] [Fintype I] [Nonempty V] (G : SimpleGraph V)
    (h D k : ℕ) (hD : ∀ a, #(N G a) ≤ D) :
    ∃ F : Pool P I G h,
      tail G h * k^(Fintype.card (P × I)) ≤
        (Fintype.card V * D * (k + Fintype.card (P × I))) * k^(Fintype.card (P × I)) +
        (Fintype.card (Hue P))^(Fintype.card (P × I) + 2) * D^(Fintype.card (P × I) + 1) *
          (∑ a, #(F.U a)) := by
  let J := P × I
  let B := Fintype.card (P × I)
  let X a := (N G a).filter (fun x => k + B ≤ #(Z G h a x))
  have dense : tail G h ≤ Fintype.card V * D * (k+B) + D * (∑ a, #(X a)) := by
    rw [tail_eq]
    have hrow a : ∑ x ∈ N G a, #(Z G h a x) ≤ (k+B)*D + D * #(X a) := by
      calc
        _ ≤ ∑ x ∈ N G a, ((k+B) + if k+B ≤ #(Z G h a x) then D else 0) := by
          apply sum_le_sum; intro x _; split_ifs with hc
          · have hb : #(Z G h a x) ≤ D := (card_filter_le ..).trans (hD a)
            omega
          · omega
        _ = (k+B)*#(N G a) + D * #(X a) := by
          simp only [X, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, mul_comm (k+B), mul_comm D, Nat.cast_id]; ring
        _ ≤ _ := by gcongr; exact hD a
    calc
      _ ≤ ∑ a, ((k+B)*D + D * #(X a)) := sum_le_sum (fun a _ => hrow a)
      _ = _ := by simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, Nat.cast_id]; ring
  obtain ⟨c,d,U,hm,hu⟩ := Palette.choose_pools (J := P × I) (C := Hue P)
    (N G) X (Z G h) (fun _ _ z => {z}) D k 1 1 (.inl false) (.inl true) (fun j _ _ => .inr j.1)
    hD (fun a x _ => show Z G h a x ⊆ N G a from filter_subset ..) (fun a x hx => by simpa [B] using (mem_filter.1 hx).2)
    (fun a x _ w => le_trans (card_le_card (t := {w}) (by simp [subset_iff]; aesop)) (by simp))
    (fun a x hx z hz => by simp) (fun a x hx => ((G.mem_neighborFinset a x).mp (mem_filter.1 hx).1).ne)
    (fun a x hx z hz => by
      have hh := (G.mem_neighborFinset a z).mp (mem_filter.1 hz).1
      simpa only [mem_singleton] using And.intro hh.ne (mem_filter.1 hz).2.1)
  let F : Pool P I G h := {
    U := U, c := c, dummy := d
    mem := fun hx => (mem_filter.1 (hu _ _ hx).1).1
    rootColor := fun hx => (hu _ _ hx).2.2.1
    activeColor := fun hx => (hu _ _ hx).2.2.2.1
    good := fun hx => (Palette.mem_arrays.1 (hu _ _ hx).2.1).1
    dummyColor := fun hx j => (hu _ _ hx).2.2.2.2 j _ (mem_singleton_self _)
    dummyInj := fun hx i j h => by
      by_contra hh
      have hd := (Palette.mem_arrays.1 (hu _ _ hx).2.1).2 hh
      exact disjoint_left.1 hd (mem_singleton_self _) (mem_singleton.2 h) }
  refine ⟨F, ?_⟩
  simp only [mul_one] at hm
  calc
    tail G h * k^B ≤ (Fintype.card V * D * (k+B) + D*(∑ a, #(X a))) * k^B := by gcongr
    _ = Fintype.card V * D * (k+B) * k^B + D * ((∑ a, #(X a)) * k^B) := by ring
    _ ≤ Fintype.card V * D * (k+B) * k^B + D * ((Fintype.card (Hue P))^(B+2) * D^B * ∑ a, #(U a)) := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_left D hm) _
    _ = _ := by change _ = Fintype.card V * D * (k+B) * k^B + _^(B+2)*D^(B+1)*(∑ a, #(U a)); ring

/-- Fill a vacuous port with a fresh dummy *root*, so that it too can use a
subdivision's properly distinct interior vertex. -/
noncomputable def dest (inc : P → L → Prop) (slot : P → L → I) (p : P) (i : I) : L ⊕ I :=
  if h : ∃ l, inc p l ∧ slot p l = i then .inl h.choose else .inr i

omit [Fintype P] [Fintype I] in
lemma dest_injective (inc : P → L → Prop) (slot : P → L → I) (p : P) :
    Function.Injective (dest inc slot p) := by
  apply LeftInverse.injective (g := Sum.elim (slot p) id)
  intro i; unfold dest; split_ifs with h
  · exact h.choose_spec.2
  · rfl

omit [Fintype P] [Fintype I] in
lemma dest_of_inc {inc : P → L → Prop} {slot : P → L → I} {p : P} {l : L}
    (hi : inc p l) (hslot : ∀ l l', inc p l → inc p l' → slot p l = slot p l' → l = l') :
    dest inc slot p (slot p l) = .inl l := by
  have he : ∃ a, inc p a ∧ slot p a = slot p l := ⟨_,hi,rfl⟩
  simp only [dest, dif_pos he]; exact congrArg Sum.inl (hslot _ _ he.choose_spec.1 hi he.choose_spec.2)

omit [Fintype V] in
/-- Hall's theorem in its common large-list special case; avoid pre-used labels. -/
private lemma fresh {A B : Type*} [Fintype A] [Fintype B] (f : A ↪ V) (N : B → Finset V)
    (h : ∀ b, Fintype.card A + Fintype.card B ≤ #(N b)) :
    ∃ w : B ↪ V, (∀ b, w b ∈ N b) ∧ ∀ a b, f a ≠ w b := by
  let F := univ.map f
  let Z b := N b \ F
  have hZ b : Fintype.card B ≤ #(Z b) := by
    have hh := le_card_sdiff F (N b); have hF : #F = Fintype.card A := by simp [F]
    change _ ≤ #(N b \ F); have := h b; omega
  obtain ⟨w,hw,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' Z).1 (by
    intro s; rcases s.eq_empty_or_nonempty with rfl | ⟨b,hb⟩
    · simp
    · apply (card_le_univ _).trans ((hZ b).trans _)
      exact card_le_card fun _ hx => mem_biUnion.2 ⟨b,hb,hx⟩)
  refine ⟨⟨w,hw⟩, fun b => (mem_sdiff.1 (hm b)).1, ?_⟩
  intro a b hh
  exact (mem_sdiff.1 (hm b)).2 (mem_map.2 ⟨a,mem_univ _,hh⟩)

/-- The three sorts of already-used vertices before adding private markers. -/
abbrev Old (P L I : Type*) := (P ⊕ L) ⊕ ((P × I) ⊕ (P × I))
abbrev Mark (P I K : Type*) := P × I × I × K
abbrev Label (P L I K : Type*) := Old P L I ⊕ Mark P I K

/-- Assignment to all compiler labels. Old sorts are (anchor/line)/(active/dummy);
marker labels `(p,i,j,k)` witness the cross-port `(i,j)` in group `p`. -/
structure Model (K : Type*) (inc : P → L → Prop) (slot : P → L → I) (G : SimpleGraph V) where
  f : Label P L I K ↪ V
  anchorAct (p : P) (i : I) : G.Adj (f (.inl (.inl (.inl p)))) (f (.inl (.inr (.inl (p,i)))))
  anchorDum (p : P) (j : I) : G.Adj (f (.inl (.inl (.inl p)))) (f (.inl (.inr (.inr (p,j)))))
  incidence (p : P) (l : L) (hi : inc p l) :
    G.Adj (f (.inl (.inl (.inr l)))) (f (.inl (.inr (.inl (p,slot p l)))))
  markAct (p : P) (i j : I) (k : K) : G.Adj (f (.inl (.inr (.inl (p,i))))) (f (.inr (p,i,j,k)))
  markDum (p : P) (i j : I) (k : K) : G.Adj (f (.inl (.inr (.inr (p,j))))) (f (.inr (p,i,j,k)))

/-- A subdivision of the complete root biclique in high-codegree colored pools
contains the original one-sided compiler, for any simple pattern. -/
theorem model_of_subdivided [Nonempty I] [Nonempty P] (G : SimpleGraph V)
    (inc : P → L → Prop) (slot : P → L → I)
    (hslot : ∀ p l l', inc p l → inc p l' → slot p l = slot p l' → l = l')
    {h : ℕ} (hsz : Fintype.card (Label P L I K) ≤ h) (F : Pool P I G h)
    (r : P ⊕ (L ⊕ I) ↪ V) (g : P × (L ⊕ I) ↪ V)
    (gP : ∀ p t, g (p,t) ∈ F.U (r (.inl p))) (gL : ∀ p t, g (p,t) ∈ F.U (r (.inr t))) :
    Nonempty (Model K inc slot G) := by
  let p₀ := Classical.arbitrary P
  let i₀ := Classical.arbitrary I
  let r' (a : P ⊕ L) : V := r (a.map id Sum.inl)
  let x (a : P × I) : V := g (a.1, dest inc slot a.1 a.2)
  let y (a : P × I) : V := F.dummy (r (.inl a.1)) a
  have hrP (p : P) := F.rootColor (gP p (.inr i₀))
  have hr (a : P ⊕ L) : F.c (r' a) = .inl false := by
    cases a with
    | inl p => exact hrP p
    | inr l => exact F.rootColor (gL p₀ (.inl l))
  have hxu (p : P) (i : I) : x (p,i) ∈ F.U (r (.inl p)) := gP ..
  have hx (a : P × I) : F.c (x a) = .inl true := F.activeColor (hxu ..)
  have hy (a : P × I) : F.c (y a) = .inr a.1 := F.dummyColor (gP a.1 (.inr i₀)) a
  have hri : Injective r' := r.injective.comp (Sum.map_injective.mpr ⟨injective_id,Sum.inl_injective⟩)
  have hxi : Injective x := by
    rintro ⟨p,i⟩ ⟨p',i'⟩ hh; obtain ⟨rfl,h⟩ := Prod.mk.inj (g.injective hh)
    exact congrArg (Prod.mk p) (dest_injective inc slot p h)
  have hyi : Injective y := by
    rintro ⟨p,i⟩ ⟨p',i'⟩ hh
    have hc := congrArg F.c hh
    rw [hy, hy] at hc
    obtain rfl := Sum.inr.inj hc
    exact F.dummyInj (gP p (.inr i₀)) hh
  let f0 : Old P L I ↪ V := ⟨Sum.elim r' (Sum.elim x y),
    hri.sumElim (hxi.sumElim hyi (by
      intro a b hab; have hc := congrArg F.c hab; rw [hx,hy] at hc; contradiction)) (by
      intro a b; cases b with
      | inl b => intro hb; have hc : F.c (r' a) = F.c (x b) := congrArg F.c hb
                 simp [hx,hr] at hc
      | inr b => intro hb; have hc : F.c (r' a) = F.c (y b) := congrArg F.c hb
                 rw [hy,hr] at hc; contradiction)⟩
  let W (a : Mark P I K) := N G (x (a.1,a.2.1)) ∩ N G (y (a.1,a.2.2.1))
  have hg p i j : y (p,j) ∈ Z G h (r (.inl p)) (x (p,i)) := F.good (hxu p i) (p,j)
  obtain ⟨w,hw,hfw⟩ := fresh f0 W (by
    rintro ⟨p,i,j,k⟩
    have hrich := (mem_filter.1 (hg p i j)).2.2
    change Fintype.card (Old P L I) + Fintype.card (Mark P I K) ≤ codeg G (x (p,i)) (y (p,j))
    exact (by simpa only [Label, Fintype.card_sum] using hsz : Fintype.card (Old P L I) + Fintype.card (Mark P I K) ≤ h).trans hrich.le)
  refine ⟨{ f := ⟨_, f0.injective.sumElim w.injective hfw⟩
            anchorAct := fun p i => (G.mem_neighborFinset ..).mp (F.mem (hxu p i))
            anchorDum := fun p j => (G.mem_neighborFinset ..).mp (mem_filter.1 (hg p i₀ j)).1
            incidence := ?_
            markAct := fun p i j k => (G.mem_neighborFinset ..).mp (mem_inter.1 (hw (p,i,j,k))).1
            markDum := fun p i j k => (G.mem_neighborFinset ..).mp (mem_inter.1 (hw (p,i,j,k))).2 }⟩
  intro p l hi
  have heu : x (p,slot p l) = g (p,.inl l) := by simp [x, dest_of_inc hi (hslot p)]
  change G.Adj (r (.inr (.inl l))) (x (p,slot p l))
  rw [heu]; exact (G.mem_neighborFinset ..).mp (F.mem (gL p (.inl l)))

/-- The only ordinary subdivision theorem needed here.  The core and branch
positions may use separate copies of the host type. -/
def HasSeed (P T : Type*) (U : V → Finset V) : Prop :=
  ∃ (r : P ⊕ T ↪ V) (g : P × T ↪ V),
    (∀ p t, g (p,t) ∈ U (r (.inl p))) ∧ (∀ p t, g (p,t) ∈ U (r (.inr t)))

open Filter in
/-- A one-sided complete subdivision at every fixed positive `n^(3/2)` density,
with a cap on both degrees. The branches are prescribed to use the root side. -/
def DenseSeed (P T : Type*) : Prop :=
  ∀ (c C : ℝ), 0 < c → 0 < C → ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)),
    (∀ a, (G.degree a : ℝ) ≤ C * Real.sqrt n) → ∀ (U : Fin n → Finset (Fin n)),
    (∀ a, U a ⊆ G.neighborFinset a) →
    c * n * Real.sqrt n ≤ (∑ a, ((U a).card : ℝ)) → HasSeed P T U

private lemma normalize (n q e C d k u R p M A γ : ℝ) (B : ℕ) (_hn : 0 ≤ n)
    (hq : 0 < q) (hqn : q^2 = n) (hk : 0 < k) (hd : 0 ≤ d) (hR : 0 ≤ R) (hu : 0 ≤ u)
    (hp : 0 ≤ p) (_hC : 0 < C) (hM : 0 < M) (hM' : p * R^B * C = M) (hγ : M * γ = e/2)
    (h₁ : n*d*(k+B) ≤ e/2*n^2) (h₂ : d ≤ R*k) (h₃ : d ≤ C*q)
    (h₄ : e*n^2 ≤ A) (h : A*k^B ≤ n*d*(k+B)*k^B + p*d^(B+1)*u) : γ*n*q ≤ u := by
  have hpow : d^(B+1) ≤ R^B * k^B * (C*q) := by
    rw [pow_succ, ← mul_pow]; gcongr
  have haux : e/2*n^2 * k^B ≤ M*q*u*k^B := by
    have ha := mul_le_mul_of_nonneg_right h₄ (pow_nonneg hk.le B)
    have hb := mul_le_mul_of_nonneg_right h₁ (pow_nonneg hk.le B)
    have hc : p*d^(B+1)*u ≤ (M*q*u)*k^B := by
      rw [← hM']; calc
        _ ≤ p * (R^B*k^B*(C*q)) * u := by gcongr
        _ = _ := by ring
    linarith
  apply le_of_mul_le_mul_left _ (mul_pos hM hq)
  calc
    M*q * (γ*n*q) = (M*γ)*n*q^2 := by ring
    _ = e/2*n^2 := by rw [hγ,hqn]; ring
    _ ≤ M*q*u := le_of_mul_le_mul_right haux (pow_pos hk B)

set_option maxHeartbeats 500000 in
open Filter in
/-- If the heavy wedge mass is a fixed proportion of `n²`, some coherent pool
has positive rooted incidence density uniformly in `n`. -/
theorem dense_pools (P I : Type*) [Fintype P] [Fintype I] {ε C : ℝ} (hε : 0 < ε) (hc : 0 < C)
    (h : ℕ) : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)),
      (∀ a, (G.degree a : ℝ) ≤ C * Real.sqrt n) → ε*n^2 ≤ (tail G h : ℝ) →
      ∃ F : Pool P I G h, γ*n*Real.sqrt n ≤ ∑ a, ((F.U a).card : ℝ) := by
  let B := Fintype.card (P × I)
  let ρ := ε / (4*C)
  let R := 2*C/ρ
  let p : ℝ := (Fintype.card (Hue P) : ℝ) ^ (B+2)
  let M := p * R^B * C
  let γ := (ε/2)/M
  have hr : 0 < ρ := by dsimp [ρ]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hq' : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨γ,hγ,?_⟩
  filter_upwards [hq'.eventually_ge_atTop (((B:ℝ)+2)/ρ), eventually_gt_atTop 0] with n hn hn' G hD ht
  have := NeZero.of_pos hn'
  let q := Real.sqrt (n:ℝ)
  let k := ⌊ρ*q⌋₊
  let D := ⌊C*q⌋₊
  have hq : 0 < q := Real.sqrt_pos_of_pos (by exact_mod_cast hn')
  have hsq : q^2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hh : (B:ℝ)+2 ≤ ρ*q := by rw [mul_comm]; exact (div_le_iff₀ hr).1 hn
  have hk : (k:ℝ) ≤ ρ*q := Nat.floor_le (mul_nonneg hr.le hq.le)
  have hk' : ρ*q < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk0 : 0 < (k:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) B]
  have hD' : (D:ℝ) ≤ C*q := Nat.floor_le (mul_nonneg hc.le hq.le)
  have hr' : C*ρ = ε/4 := by dsimp [ρ]; field_simp
  have hR' : ρ*R = 2*C := by dsimp [R]; field_simp
  obtain ⟨F,hF⟩ := find_pools P I G h D k (fun a => by
    change (G.neighborFinset a).card ≤ D
    rw [card_neighborFinset_eq_degree]; exact Nat.le_floor (hD a))
  simp only [Fintype.card_fin] at hF
  have hF' : (tail G h : ℝ)*(k:ℝ)^B ≤
      (n:ℝ)*D*((k:ℝ)+B)*(k:ℝ)^B + p*(D:ℝ)^(B+1)*(∑ a, ((F.U a).card : ℝ)) := by
    dsimp only [p, B]; exact_mod_cast hF
  refine ⟨F, normalize (n:ℝ) q ε C D k (∑ a, ((F.U a).card : ℝ)) R p M (tail G h : ℝ) γ B (Nat.cast_nonneg _) hq hsq hk0
    (Nat.cast_nonneg _) hR.le (Finset.sum_nonneg fun a _ => Nat.cast_nonneg _) hp.le hc hM rfl ?_ ?_ ?_ hD' ht hF'⟩
  · change M*((ε / 2) / M) = ε / 2; field_simp
  · have hco : (k:ℝ)+B ≤ (2*ρ)*q := by linarith
    calc
      (n:ℝ)*(D:ℝ)*((k:ℝ)+B) ≤ n*(C*q)*((2*ρ)*q) := by gcongr
      _ = 2*(C*ρ)*(n:ℝ)*q^2 := by ring
      _ = _ := by rw [hr',hsq]; ring
  · apply le_of_mul_le_mul_left _ hr
    have hhalf : ρ*q ≤ 2*(k:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) B]
    calc
      ρ*(D:ℝ) ≤ ρ*(C*q) := by gcongr
      _ = C*(ρ*q) := by ring
      _ ≤ C*(2*(k:ℝ)) := by gcongr
      _ = ρ*(R*(k:ℝ)) := by rw [← mul_assoc ρ,hR']; ring

open Filter in
/-- Coarse cap for any fixed slot compiler, given the directional subdivision
lemma packaged as `DenseSeed` (no codegree or tail hypothesis in that lemma). -/
theorem eventually_tail [Nonempty I] [Nonempty P] (seed : DenseSeed P (L ⊕ I))
    (inc : P → L → Prop) (slot : P → L → I)
    (hslot : ∀ p l l', inc p l → inc p l' → slot p l = slot p l' → l = l')
    {h : ℕ} (hsz : Fintype.card (Label P L I K) ≤ h) {ε C : ℝ} (he : 0 < ε) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)),
      (∀ a, (G.degree a : ℝ) ≤ C * Real.sqrt n) →
      ¬Nonempty (Model K inc slot G) → (tail G h : ℝ) < ε*n^2 := by
  obtain ⟨γ,hγ,hr⟩ := dense_pools P I he hc h
  filter_upwards [hr, seed γ C hγ hc] with n hr hs G hd hfree
  by_contra! ht
  obtain ⟨F, hF⟩ := hr G hd ht
  obtain ⟨r,g,hP,hL⟩ := hs G hd F.U (fun _ _ h => F.mem h) hF
  exact hfree (model_of_subdivided G inc slot hslot hsz F r g hP hL)

end Erdos713.Coarse
