import Submission.OddCycles

/-!
# Core Strata 3-Coloring Theorem

Given a nested sequence of finite graphs `J K ≤ J (K - 1) ≤ ... ≤ J 1` on a finite vertex
type `V` with `J K` bipartite, new edges at level `m` supported on nested sets
`S 1 ⊆ S 2 ⊆ ... ⊆ S K` with `|S m| ≤ M m`, and `HasNoShortOddWalk (J m) (M m * 3^(m+1))`,
this file proves by backward induction from `K` down to `1` using 2-layer distance walls
that `J 1` is 3-colorable.
-/

namespace Erdos74Proof

open SimpleGraph

universe u

/-- Separation scale `Δ(m) = 3^m`. -/
def strataDelta (m : ℕ) : ℕ := 3 ^ m

lemma strataDelta_mono {a b : ℕ} (h : a ≤ b) : strataDelta a ≤ strataDelta b :=
  Nat.pow_le_pow_right (by omega) h

lemma strataDelta_ge_three {m : ℕ} (hm : 1 ≤ m) : 3 ≤ strataDelta m := by
  calc 3 = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) hm

lemma strataDelta_succ (m : ℕ) : strataDelta (m + 1) = 3 * strataDelta m := by
  simp [strataDelta, pow_succ, mul_comm]

/- ### Color transition helpers on `Bool` and `Fin 3` -/

private def toFin3 (b : Bool) : Fin 3 := if b then 1 else 0

private def swap01 (c : Fin 3) : Fin 3 :=
  match c with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 2

private def wallColor0 (b : Bool) : Fin 3 := if b then 1 else 2

private def wallColor1 (b : Bool) : Fin 3 := if b then 0 else 2

private lemma toFin3_ne_of_ne : ∀ a b : Bool, a ≠ b → toFin3 a ≠ toFin3 b := by decide
private lemma swap01_ne_of_ne : ∀ a b : Fin 3, a ≠ b → swap01 a ≠ swap01 b := by decide
private lemma swap01_toFin3 : ∀ b : Bool, swap01 (toFin3 b) = toFin3 (!b) := by decide
private lemma toFin3_ne_wallColor0 : ∀ a b : Bool, a ≠ b → toFin3 a ≠ wallColor0 b := by decide
private lemma wallColor0_ne_wallColor0 :
    ∀ a b : Bool, a ≠ b → wallColor0 a ≠ wallColor0 b := by decide
private lemma wallColor0_ne_wallColor1 :
    ∀ a b : Bool, a ≠ b → wallColor0 a ≠ wallColor1 b := by decide
private lemma wallColor1_ne_wallColor1 :
    ∀ a b : Bool, a ≠ b → wallColor1 a ≠ wallColor1 b := by decide
private lemma wallColor1_ne_swap01_toFin3 :
    ∀ a b : Bool, a ≠ b → wallColor1 a ≠ swap01 (toFin3 b) := by decide

/- ### Substep A: Parity-consistent `Bool` coloring on `S_m` -/

private lemma decide_odd_add (a b : ℕ) :
    decide (Odd (a + b)) = xor (decide (Odd a)) (decide (Odd b)) := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · have h1 : ¬ Odd a := Nat.not_odd_iff_even.mpr ha
    have h2 : ¬ Odd b := Nat.not_odd_iff_even.mpr hb
    have h3 : ¬ Odd (a + b) := Nat.not_odd_iff_even.mpr (ha.add hb)
    simp [h1, h2, h3]
  · have h1 : ¬ Odd a := Nat.not_odd_iff_even.mpr ha
    have h3 : Odd (a + b) := ha.add_odd hb
    simp [h1, hb, h3]
  · have h2 : ¬ Odd b := Nat.not_odd_iff_even.mpr hb
    have h3 : Odd (a + b) := ha.add_even hb
    simp [ha, h2, h3]
  · have h3 : ¬ Odd (a + b) := Nat.not_odd_iff_even.mpr (ha.add_odd hb)
    simp [ha, hb, h3]

/-- Given a finite graph `Jm` with no closed odd walk of length `≤ M * R` (with `1 ≤ R`)
and a subset `Sm` of size `≤ M`, there exists `q : V → Bool` that properly 2-colors all
edges of `Jm` inside `Sm` and matches the length parity of all `Jm`-walks of length `≤ R`
between vertices of `Sm`. -/
private lemma exists_parity_coloring {V : Type u} [Fintype V]
    (Jm : SimpleGraph V) (Sm : Set V) (M R : ℕ)
    (hCard : Sm.ncard ≤ M) (hOdd : HasNoShortOddWalk Jm (M * R)) (hR : 1 ≤ R) :
    ∃ q : V → Bool,
      (∀ u ∈ Sm, ∀ v ∈ Sm, Jm.Adj u v → q u ≠ q v) ∧
      (∀ u ∈ Sm, ∀ v ∈ Sm, ∀ w : Jm.Walk u v, w.length ≤ R →
        q v = xor (q u) (decide (Odd w.length))) := by
  classical
  let α := ↥Sm
  let Step : α → α → Bool → Prop :=
    fun u v b => ∃ w : Jm.Walk u.1 v.1, w.length ≤ R ∧ decide (Odd w.length) = b
  have hsym : ∀ a b c, Step a b c → Step b a c := by
    intro a b c ⟨w, hl, hp⟩
    refine ⟨w.reverse, ?_, ?_⟩
    · simpa using hl
    · simpa using hp
  have hexpand : ∀ {u v : α} (sw : SignedWalk Step u v),
      ∃ w : Jm.Walk u.1 v.1, w.length ≤ sw.length * R ∧ decide (Odd w.length) = sw.parity := by
    intro u v sw
    induction sw with
    | nil x =>
      exact ⟨.nil, by simp [SignedWalk.length], by simp [SignedWalk.parity]⟩
    | cons b hstep sw' ih =>
      obtain ⟨w₁, hl₁, hp₁⟩ := hstep
      obtain ⟨w₂, hl₂, hp₂⟩ := ih
      refine ⟨w₁.append w₂, ?_, ?_⟩
      · rw [SimpleGraph.Walk.length_append]
        change w₁.length + w₂.length ≤ (sw'.length + 1) * R
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · rw [SimpleGraph.Walk.length_append, decide_odd_add]
        dsimp only [SignedWalk.parity]
        rw [hp₁, hp₂]
  have hFintypeCard : Fintype.card α ≤ M := by
    have hEq : Fintype.card α = Sm.ncard := by
      rw [Set.ncard_eq_toFinset_card' Sm, Fintype.card_subtype]
      congr 1
      ext x
      simp
    omega
  have hno : ∀ (u : α) (sw : SignedWalk Step u u), sw.parity ≠ true := by
    intro u sw hpar
    obtain ⟨x, sw', hpar', hlen'⟩ :=
      SignedWalk.exists_short_odd_signedWalk (Step := Step) ⟨u, sw, hpar⟩
    obtain ⟨gw, hgw_len, hgw_par⟩ := hexpand sw'
    have hodd : Odd gw.length := by
      rw [hpar'] at hgw_par
      exact of_decide_eq_true hgw_par
    have hlt : M * R < gw.length := hOdd x.1 gw hodd
    have hle : gw.length ≤ M * R :=
      hgw_len.trans (Nat.mul_le_mul_right R (hlen'.trans hFintypeCard))
    omega
  obtain ⟨q₀, hq₀⟩ := SignedWalk.exists_signed_coloring (Step := Step) hsym hno
  let q : V → Bool := fun v => if hv : v ∈ Sm then q₀ ⟨v, hv⟩ else false
  refine ⟨q, ?_, ?_⟩
  · intro u hu v hv hadj
    have hstep : Step ⟨u, hu⟩ ⟨v, hv⟩ true :=
      ⟨.cons hadj .nil, by simpa using hR, by simp [SimpleGraph.Walk.length_cons]⟩
    have hEq := hq₀ hstep
    simp only [q, hu, hv, ↓reduceDIte]
    have hne_bool : ∀ a b : Bool, b = xor a true → a ≠ b := by decide
    exact hne_bool _ _ hEq
  · intro u hu v hv w hlen
    have hstep : Step ⟨u, hu⟩ ⟨v, hv⟩ (decide (Odd w.length)) := ⟨w, hlen, rfl⟩
    have hEq := hq₀ hstep
    simp only [q, hu, hv, ↓reduceDIte]
    exact hEq

/- ### Substep B: Graph distance to a vertex set `X` -/

/-- Shortest walk distance in `G` from a vertex set `X` to `v`, in `ℕ∞`. -/
private noncomputable def distTo {V : Type u} (G : SimpleGraph V) (X : Set V) (v : V) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ k : ℕ, n = (k : ℕ∞) ∧ ∃ u ∈ X, ∃ w : G.Walk u v, w.length = k }

private lemma distTo_le_of_walk {V : Type u} {G : SimpleGraph V} {X : Set V}
    {u v : V} (hu : u ∈ X) (w : G.Walk u v) :
    distTo G X v ≤ (w.length : ℕ∞) :=
  sInf_le ⟨w.length, rfl, u, hu, w, rfl⟩

private lemma distTo_eq_zero {V : Type u} {G : SimpleGraph V} {X : Set V}
    {v : V} (hv : v ∈ X) : distTo G X v = 0 :=
  le_antisymm (distTo_le_of_walk hv .nil) bot_le

private lemma exists_walk_of_distTo_lt {V : Type u} {G : SimpleGraph V} {X : Set V}
    {v : V} {k : ℕ} (h : distTo G X v < (k : ℕ∞)) :
    ∃ u ∈ X, ∃ w : G.Walk u v, w.length < k := by
  by_contra hno
  push Not at hno
  have hle : (k : ℕ∞) ≤ distTo G X v := by
    refine le_sInf ?_
    rintro _ ⟨m, rfl, u, hu, w, rfl⟩
    exact Nat.cast_le.mpr (hno u hu w)
  exact not_lt_of_ge hle h

private lemma distTo_adj_le {V : Type u} {G : SimpleGraph V} {X : Set V}
    {x y : V} (hadj : G.Adj x y) :
    distTo G X y ≤ distTo G X x + 1 := by
  cases hx : distTo G X x with
  | top => simp
  | coe k =>
    have hlt : distTo G X x < ((k + 1 : ℕ) : ℕ∞) := by
      rw [hx]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self k)
    obtain ⟨u, hu, w, hw⟩ := exists_walk_of_distTo_lt hlt
    have hle := distTo_le_of_walk hu (w.append (.cons hadj .nil))
    rw [SimpleGraph.Walk.length_append] at hle
    have hlen : w.length + 1 ≤ k + 1 := by omega
    calc distTo G X y
        ≤ ((w.length + 1 : ℕ) : ℕ∞) := hle
      _ ≤ ((k + 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr hlen
      _ = (k : ℕ∞) + 1 := by push_cast; rfl

private lemma distTo_walk_le {V : Type u} {G : SimpleGraph V} {X : Set V} :
    ∀ {x y : V} (w : G.Walk x y), distTo G X y ≤ distTo G X x + (w.length : ℕ∞)
  | _, _, .nil => by simp
  | _, _, .cons hadj w => by
      have ih := distTo_walk_le (G := G) (X := X) w
      have h1 := distTo_adj_le (G := G) (X := X) hadj
      calc distTo G X _
          ≤ distTo G X _ + (w.length : ℕ∞) := ih
        _ ≤ (distTo G X _ + 1) + (w.length : ℕ∞) := add_le_add h1 le_rfl
        _ = distTo G X _ + ((w.length + 1 : ℕ) : ℕ∞) := by
            push_cast; ac_rfl

/- ### Walk parity outside walls & Suffix transfer lemma -/

private lemma bool_coloring_walk_parity {V : Type u} {G : SimpleGraph V} {W : Set V}
    (π : V → Bool)
    (hproper : ∀ a b, G.Adj a b → a ∉ W → b ∉ W → π a ≠ π b) :
    ∀ {u v : V} (w : G.Walk u v),
      (∀ x ∈ w.support, x ∉ W) →
      π v = xor (π u) (decide (Odd w.length))
  | _, _, .nil, _ => by simp
  | u, v, .cons (v := x) hadj w, hAvoid => by
      have hAvoid' : ∀ y ∈ w.support, y ∉ W :=
        fun y hy => hAvoid y (List.mem_cons_of_mem u hy)
      have ih := bool_coloring_walk_parity π hproper w hAvoid'
      have huW : u ∉ W := hAvoid u (by simp)
      have hxW : x ∉ W := hAvoid' x w.start_mem_support
      have hux : π u ≠ π x := hproper u x hadj huW hxW
      rw [ih, SimpleGraph.Walk.length_cons, decide_odd_add]
      have h1 : decide (Odd 1) = true := by decide
      rw [h1]
      have hbool : ∀ a b c : Bool, a ≠ b → xor b c = xor a (xor c true) := by decide
      exact hbool (π u) (π x) (decide (Odd w.length)) hux

/-- Lift a walk in `Jm` whose support is disjoint from `Sm` to a walk of equal length in `Jm1`. -/
private lemma lift_walk_disjoint {V : Type u} {Jm Jm1 : SimpleGraph V} {Sm : Set V}
    (hEdge : ∀ a b, Jm.Adj a b → ¬ Jm1.Adj a b → a ∈ Sm ∧ b ∈ Sm) :
    ∀ {x w : V} (r : Jm.Walk x w), (∀ y ∈ r.support, y ∉ Sm) →
      ∃ r' : Jm1.Walk x w, r'.length = r.length
  | _, _, .nil, _ => ⟨.nil, rfl⟩
  | x, w, .cons (v := y) hadj r, hDisj => by
      have hxSm : x ∉ Sm := hDisj x (by simp)
      have hadj1 : Jm1.Adj x y := by
        by_contra hnot
        exact hxSm (hEdge x y hadj hnot).1
      have hDisj' : ∀ z ∈ r.support, z ∉ Sm := fun z hz => hDisj z (List.mem_cons_of_mem x hz)
      obtain ⟨r', hr'⟩ := lift_walk_disjoint hEdge r hDisj'
      exact ⟨.cons hadj1 r', by simp [hr']⟩

/-- Suffix Lemma: any walk in `Jm` from `s ∈ Sj` to `w` contains a suffix (starting at the last
visit `s' ∈ Sj`) that lies entirely in `Jm1`. -/
private lemma exists_suffix_in_sub {V : Type u} {Jm Jm1 : SimpleGraph V} {Sm Sj : Set V}
    (hEdge : ∀ a b, Jm.Adj a b → ¬ Jm1.Adj a b → a ∈ Sm ∧ b ∈ Sm)
    (hSub : Sm ⊆ Sj) :
    ∀ (n : ℕ) {s w : V} (p : Jm.Walk s w),
      p.length = n → s ∈ Sj →
      ∃ s' ∈ Sj, ∃ q : Jm1.Walk s' w, q.length ≤ p.length := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s w p hlen hs
    cases p with
    | nil => exact ⟨s, hs, .nil, le_rfl⟩
    | @cons _ y _ hadj p' =>
      by_cases hVis : ∃ a ∈ p'.support, a ∈ Sj
      · obtain ⟨a, haSup, haSj⟩ := hVis
        let pDrop := p'.dropUntil a haSup
        have hDropLe : pDrop.length ≤ p'.length := SimpleGraph.Walk.length_dropUntil_le_length p' haSup
        have hDropLt : pDrop.length < n := by
          simp only [SimpleGraph.Walk.length_cons] at hlen
          omega
        obtain ⟨s', hs', q, hq⟩ := ih pDrop.length hDropLt pDrop rfl haSj
        exact ⟨s', hs', q, hq.trans (by simp only [SimpleGraph.Walk.length_cons]; omega)⟩
      · push Not at hVis
        have hDisjSm : ∀ z ∈ p'.support, z ∉ Sm :=
          fun z hz hzSm => hVis z hz (hSub hzSm)
        obtain ⟨q', hq'⟩ := lift_walk_disjoint hEdge p' hDisjSm
        have hyNotSm : y ∉ Sm := hDisjSm y p'.start_mem_support
        have hadj1 : Jm1.Adj s y := by
          by_contra hnot
          exact hyNotSm (hEdge s y hadj hnot).2
        refine ⟨s, hs, .cons hadj1 q', ?_⟩
        simp [hq']

/- ### Inductive Invariant and Core Strata 3-Coloring Theorem -/

/-- Union of walls `W j` for `m ≤ j < K`. -/
private def wallsAbove {V : Type u} (W : ℕ → Set V) (m K : ℕ) : Set V :=
  ⋃ j ∈ Set.Ico m K, W j

/-- Inductive invariant at stage `m` (`1 ≤ m ≤ K`). -/
private def StrataInv {V : Type u} (K : ℕ) (J : ℕ → SimpleGraph V) (S : ℕ → Set V)
    (m : ℕ) : Prop :=
  ∃ (W : ℕ → Set V) (π : V → Bool) (c : V → Fin 3),
    -- (I1) `c` is a proper 3-coloring of `J m`
    (∀ u v, (J m).Adj u v → c u ≠ c v) ∧
    -- (I2) `π` is a proper 2-coloring of `J m` outside `wallsAbove W m K`
    (∀ u v, (J m).Adj u v → u ∉ wallsAbove W m K → v ∉ wallsAbove W m K → π u ≠ π v) ∧
    -- (I3) `c` agrees with `π` outside `wallsAbove W m K`
    (∀ v, v ∉ wallsAbove W m K → c v = toFin3 (π v)) ∧
    -- (I4) wall separation: every `W j` (`m ≤ j < K`) is at distance `≥ Δ j` from `S j` in `J m`
    (∀ j, m ≤ j → j < K → ∀ s ∈ S j, ∀ w ∈ W j,
      ∀ p : (J m).Walk s w, strataDelta j ≤ p.length)

/-- Helper: monotonicity of `S` across arbitrary indices `a ≤ b ≤ K`. -/
private lemma S_mono_le {V : Type u} {K : ℕ} {S : ℕ → Set V}
    (hSmono : ∀ m, 1 ≤ m → m < K → S m ⊆ S (m + 1)) :
    ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b ≤ K → S a ⊆ S b := by
  intro a b
  induction b with
  | zero => intro ha hab _; omega
  | succ b ih =>
    intro ha hab hb
    by_cases heq : a = b + 1
    · subst heq; exact Set.Subset.rfl
    · exact (ih ha (by omega) (by omega)).trans (hSmono b (by omega) (by omega))

/-- Inductive step `m + 1 → m` for `1 ≤ m < K`. -/
private lemma strataInv_step {V : Type u} [Fintype V]
    {K : ℕ} {J : ℕ → SimpleGraph V} {S : ℕ → Set V} {M : ℕ → ℕ}
    (hJmono : ∀ m, 1 ≤ m → m < K → J (m + 1) ≤ J m)
    (hSmono : ∀ m, 1 ≤ m → m < K → S m ⊆ S (m + 1))
    (hEdge : ∀ m, 1 ≤ m → m < K → ∀ u v, (J m).Adj u v → ¬ (J (m + 1)).Adj u v →
      u ∈ S m ∧ v ∈ S m)
    (hCard : ∀ m, 1 ≤ m → m < K → (S m).ncard ≤ M m)
    (hOdd : ∀ m, 1 ≤ m → m < K → HasNoShortOddWalk (J m) (M m * strataDelta (m + 1)))
    {m : ℕ} (hm1 : 1 ≤ m) (hmK : m < K)
    (hInv : StrataInv K J S (m + 1)) :
    StrataInv K J S m := by
  classical
  obtain ⟨W, π, c, hI1, hI2, hI3, hI4⟩ := hInv
  let r : ℕ := strataDelta m
  let R : ℕ := strataDelta (m + 1)
  have hr_ge3 : 3 ≤ r := strataDelta_ge_three hm1
  have hR_eq : R = 3 * r := strataDelta_succ m
  have hR_pos : 1 ≤ R := by omega
  -- Substep A: construct `q : V → Bool` on `S m`
  obtain ⟨q, hqAdj, hqWalk⟩ :=
    exists_parity_coloring (J m) (S m) (M m) R (hCard m hm1 hmK) (hOdd m hm1 hmK) hR_pos
  -- Substep B: partition `S m` into `X₀` and `X₁`, define `d = distTo (J (m+1)) X₀`
  let X₀ : Set V := { v | v ∈ S m ∧ π v = q v }
  let X₁ : Set V := { v | v ∈ S m ∧ π v ≠ q v }
  let d : V → ℕ∞ := distTo (J (m + 1)) X₀
  -- Property B1: `d v = 0` for `v ∈ X₀`
  have hd_X0 : ∀ v ∈ X₀, d v = 0 := fun v hv => distTo_eq_zero hv
  -- Property B2: `R ≤ d w` for `w ∈ wallsAbove W (m + 1) K`
  have hd_W : ∀ w ∈ wallsAbove W (m + 1) K, (R : ℕ∞) ≤ d w := by
    intro w hw
    by_contra hlt
    push Not at hlt
    obtain ⟨u, huX0, p, hpLen⟩ := exists_walk_of_distTo_lt hlt
    simp only [wallsAbove, Set.mem_iUnion, Set.mem_Ico] at hw
    obtain ⟨j, ⟨hj1, hjK⟩, hwj⟩ := hw
    have huSj : u ∈ S j := S_mono_le hSmono hm1 (by omega) (by omega) huX0.1
    have hDist := hI4 j hj1 hjK u huSj w hwj p
    have hDmono : R ≤ strataDelta j := strataDelta_mono hj1
    omega
  -- Consequence: any vertex with `d v < R` is outside `wallsAbove W (m + 1) K`
  have hNotW_of_lt_R : ∀ v, d v < (R : ℕ∞) → v ∉ wallsAbove W (m + 1) K :=
    fun v hlt hw => not_lt_of_ge (hd_W v hw) hlt
  -- Consequence: no vertex of `S m` lies in `wallsAbove W (m + 1) K`
  have hSm_notW : ∀ v ∈ S m, v ∉ wallsAbove W (m + 1) K := by
    intro v hvSm hw
    simp only [wallsAbove, Set.mem_iUnion, Set.mem_Ico] at hw
    obtain ⟨j, ⟨hj1, hjK⟩, hwj⟩ := hw
    have hvSj : v ∈ S j := S_mono_le hSmono hm1 (by omega) (by omega) hvSm
    have hDist := hI4 j hj1 hjK v hvSj v hwj .nil
    have hDj : 3 ≤ strataDelta j := strataDelta_ge_three (by omega)
    simp only [SimpleGraph.Walk.length_nil] at hDist
    omega
  -- Property B3: `R ≤ d x` for `x ∈ X₁`
  have hd_X1 : ∀ x ∈ X₁, (R : ℕ∞) ≤ d x := by
    intro x hx
    by_contra hlt
    push Not at hlt
    obtain ⟨u, huX0, p, hpLen⟩ := exists_walk_of_distTo_lt hlt
    have hAvoid : ∀ y ∈ p.support, y ∉ wallsAbove W (m + 1) K := by
      intro y hy
      let pPre := p.takeUntil y hy
      have hPreLe : pPre.length ≤ p.length := SimpleGraph.Walk.length_takeUntil_le_length p hy
      have hdy : d y < (R : ℕ∞) :=
        lt_of_le_of_lt (distTo_le_of_walk huX0 pPre) (Nat.cast_lt.mpr (by omega))
      exact hNotW_of_lt_R y hdy
    have hPiPar := bool_coloring_walk_parity π hI2 p hAvoid
    let pJm : (J m).Walk u x := p.map (SimpleGraph.Hom.ofLE (hJmono m hm1 hmK))
    have hpJmLen : pJm.length = p.length := SimpleGraph.Walk.length_map _ p
    have hQPar := hqWalk u huX0.1 x hx.1 pJm (by omega)
    rw [hpJmLen] at hQPar
    have hEq : π x = q x := by
      rw [hPiPar, hQPar, huX0.2]
    exact hx.2 hEq
  -- Substep C: define new wall `W_m`, updated family `W'`, and colorings `π'`, `c'`
  let Wm : Set V := { v | d v = (r : ℕ∞) ∨ d v = ((r + 1 : ℕ) : ℕ∞) }
  let W' : ℕ → Set V := fun j => if j = m then Wm else W j
  have hWallsAbove : wallsAbove W' m K = Wm ∪ wallsAbove W (m + 1) K := by
    ext v
    simp only [wallsAbove, Set.mem_union, Set.mem_iUnion, Set.mem_Ico]
    constructor
    · rintro ⟨j, ⟨hjm, hjK⟩, hv⟩
      by_cases hjeq : j = m
      · subst hjeq
        simp only [W', ↓reduceIte] at hv
        exact Or.inl hv
      · simp only [W', hjeq, ↓reduceIte] at hv
        exact Or.inr ⟨j, ⟨by omega, hjK⟩, hv⟩
    · rintro (hv | ⟨j, ⟨hj1, hjK⟩, hv⟩)
      · exact ⟨m, ⟨le_rfl, hmK⟩, by simp [W', hv]⟩
      · refine ⟨j, ⟨by omega, hjK⟩, ?_⟩
        have hne : j ≠ m := by omega
        simp only [W', hne, ↓reduceIte]
        exact hv
  let π' : V → Bool := fun v => if d v < (r : ℕ∞) then π v else !π v
  let c' : V → Fin 3 := fun v =>
    if d v < (r : ℕ∞) then toFin3 (π v)
    else if d v = (r : ℕ∞) then wallColor0 (π v)
    else if d v = ((r + 1 : ℕ) : ℕ∞) then wallColor1 (π v)
    else swap01 (c v)
  have hc'_lt : ∀ v, d v < (r : ℕ∞) → c' v = toFin3 (π v) := by
    intro v h; simp only [c', h, ↓reduceIte]
  have hc'_eq : ∀ v, d v = (r : ℕ∞) → c' v = wallColor0 (π v) := by
    intro v h
    have hnot : ¬ d v < (r : ℕ∞) := by rw [h]; exact lt_irrefl _
    dsimp only [c']
    rw [if_neg hnot, if_pos h]
  have hc'_eq1 : ∀ v, d v = ((r + 1 : ℕ) : ℕ∞) → c' v = wallColor1 (π v) := by
    intro v h
    have hnot : ¬ d v < (r : ℕ∞) := by
      rw [h]; exact not_lt_of_ge (Nat.cast_le.mpr (by omega))
    have hne : d v ≠ (r : ℕ∞) := by
      rw [h]; intro heq; have := Nat.cast_injective heq; omega
    dsimp only [c']
    rw [if_neg hnot, if_neg hne, if_pos h]
  have hc'_ge2 : ∀ v, ((r + 2 : ℕ) : ℕ∞) ≤ d v → c' v = swap01 (c v) := by
    intro v h
    have hnot : ¬ d v < (r : ℕ∞) :=
      not_lt_of_ge (le_trans (Nat.cast_le.mpr (by omega)) h)
    have hne : d v ≠ (r : ℕ∞) := by
      intro heq; rw [heq] at h; have := Nat.cast_le.mp h; omega
    have hne1 : d v ≠ ((r + 1 : ℕ) : ℕ∞) := by
      intro heq; rw [heq] at h; have := Nat.cast_le.mp h; omega
    dsimp only [c']
    rw [if_neg hnot, if_neg hne, if_neg hne1]
  have hbool_flip : ∀ a b : Bool, a ≠ b → (!a) = b := by decide
  have hbool_not_ne : ∀ a b : Bool, a ≠ b → (!a) ≠ (!b) := by decide
  -- Helper: `(I3)` at `m`
  have hI3' : ∀ v, v ∉ wallsAbove W' m K → c' v = toFin3 (π' v) := by
    intro v hv
    rw [hWallsAbove, Set.mem_union, not_or] at hv
    obtain ⟨hvWm, hvW⟩ := hv
    have hne_r : d v ≠ (r : ℕ∞) := fun h => hvWm (Or.inl h)
    have hne_r1 : d v ≠ ((r + 1 : ℕ) : ℕ∞) := fun h => hvWm (Or.inr h)
    dsimp only [c', π']
    by_cases hlt : d v < (r : ℕ∞)
    · simp only [hlt, ↓reduceIte]
    · simp only [hlt, hne_r, hne_r1, ↓reduceIte]
      rw [hI3 v hvW, swap01_toFin3]
  -- Helper: values of `π'` and `c'` on `S m`
  have hSm_vals : ∀ v ∈ S m, v ∉ wallsAbove W' m K ∧ π' v = q v ∧ c' v = toFin3 (q v) := by
    intro v hvSm
    by_cases hpq : π v = q v
    · have hvX0 : v ∈ X₀ := ⟨hvSm, hpq⟩
      have hdv : d v = 0 := hd_X0 v hvX0
      have hlt : d v < (r : ℕ∞) := by
        rw [hdv]; exact Nat.cast_lt.mpr (by omega)
      have hvNotWm : v ∉ Wm := by
        rintro (h | h) <;> rw [hdv] at h
        · have : (0 : ℕ) = r := Nat.cast_injective h; omega
        · have : (0 : ℕ) = r + 1 := Nat.cast_injective h; omega
      have hvNotW' : v ∉ wallsAbove W' m K := by
        rw [hWallsAbove, Set.mem_union]
        exact not_or.mpr ⟨hvNotWm, hSm_notW v hvSm⟩
      refine ⟨hvNotW', ?_, ?_⟩
      · simp only [π', hlt, ↓reduceIte, hpq]
      · rw [hc'_lt v hlt, hpq]
    · have hvX1 : v ∈ X₁ := ⟨hvSm, hpq⟩
      have hgeR : (R : ℕ∞) ≤ d v := hd_X1 v hvX1
      have hNotLt : ¬ d v < (r : ℕ∞) :=
        not_lt_of_ge (le_trans (Nat.cast_le.mpr (by omega)) hgeR)
      have hvNotWm : v ∉ Wm := by
        rintro (h | h) <;> rw [h] at hgeR
        · have : R ≤ r := Nat.cast_le.mp hgeR; omega
        · have : R ≤ r + 1 := Nat.cast_le.mp hgeR; omega
      have hvNotW' : v ∉ wallsAbove W' m K := by
        rw [hWallsAbove, Set.mem_union]
        exact not_or.mpr ⟨hvNotWm, hSm_notW v hvSm⟩
      have hflip : (!π v) = q v := hbool_flip (π v) (q v) hpq
      have hpi : π' v = q v := by simp only [π', hNotLt, ↓reduceIte]; exact hflip
      refine ⟨hvNotW', hpi, ?_⟩
      rw [hI3' v hvNotW', hpi]
  -- Helper: `(I1)` and `(I2)` for edges of `J (m + 1)` with `d u ≤ d v`
  have hEdgeJm1 : ∀ u v, (J (m + 1)).Adj u v → d u ≤ d v →
      c' u ≠ c' v ∧ (u ∉ wallsAbove W' m K → v ∉ wallsAbove W' m K → π' u ≠ π' v) := by
    intro u v hadj hle
    have htri : d v ≤ d u + 1 := distTo_adj_le hadj
    by_cases hu_lt : d u < (r : ℕ∞)
    · -- d u < r, so d v ≤ r
      have hu_lt_R : d u < (R : ℕ∞) := lt_of_lt_of_le hu_lt (Nat.cast_le.mpr (by omega))
      have hv_le_r : d v ≤ (r : ℕ∞) := by
        cases hdu : d u with
        | top => simp [hdu] at hu_lt
        | coe ku =>
          rw [hdu] at hu_lt htri
          have hku : ku < r := Nat.cast_lt.mp hu_lt
          calc d v ≤ (ku : ℕ∞) + 1 := htri
            _ = ((ku + 1 : ℕ) : ℕ∞) := by push_cast; rfl
            _ ≤ (r : ℕ∞) := Nat.cast_le.mpr (by omega)
      have hv_lt_R : d v < (R : ℕ∞) := lt_of_le_of_lt hv_le_r (Nat.cast_lt.mpr (by omega))
      have hpi_ne : π u ≠ π v := hI2 u v hadj (hNotW_of_lt_R u hu_lt_R) (hNotW_of_lt_R v hv_lt_R)
      by_cases hv_lt : d v < (r : ℕ∞)
      · -- Case 2a: d u < r and d v < r
        refine ⟨?_, fun _ _ => ?_⟩
        · rw [hc'_lt u hu_lt, hc'_lt v hv_lt]
          exact toFin3_ne_of_ne _ _ hpi_ne
        · simp only [π', hu_lt, hv_lt, ↓reduceIte]
          exact hpi_ne
      · -- Case 2b: d u < r and d v = r
        have hv_eq : d v = (r : ℕ∞) := le_antisymm hv_le_r (not_lt.mp hv_lt)
        refine ⟨?_, fun _ hvNotW => ?_⟩
        · rw [hc'_lt u hu_lt, hc'_eq v hv_eq]
          exact toFin3_ne_wallColor0 _ _ hpi_ne
        · exfalso
          apply hvNotW
          rw [hWallsAbove]
          exact Or.inl (Or.inl hv_eq)
    · by_cases hu_eq : d u = (r : ℕ∞)
      · -- d u = r, so d v = r or d v = r + 1
        have huNotW' : u ∈ wallsAbove W' m K := by
          rw [hWallsAbove]; exact Or.inl (Or.inl hu_eq)
        have hv_le_r1 : d v ≤ ((r + 1 : ℕ) : ℕ∞) := by
          rw [hu_eq] at htri
          simpa [Nat.cast_add] using htri
        have hu_lt_R : d u < (R : ℕ∞) := by rw [hu_eq]; exact Nat.cast_lt.mpr (by omega)
        have hv_lt_R : d v < (R : ℕ∞) := lt_of_le_of_lt hv_le_r1 (Nat.cast_lt.mpr (by omega))
        have hpi_ne : π u ≠ π v := hI2 u v hadj (hNotW_of_lt_R u hu_lt_R) (hNotW_of_lt_R v hv_lt_R)
        have hv_not_lt : ¬ d v < (r : ℕ∞) := not_lt_of_ge (hu_eq ▸ hle)
        refine ⟨?_, fun huNot _ => absurd huNotW' huNot⟩
        by_cases hv_eq : d v = (r : ℕ∞)
        · -- Case 2c: d u = r, d v = r
          rw [hc'_eq u hu_eq, hc'_eq v hv_eq]
          exact wallColor0_ne_wallColor0 _ _ hpi_ne
        · -- Case 2d: d u = r, d v = r + 1
          have hv_eq1 : d v = ((r + 1 : ℕ) : ℕ∞) := by
            cases hdv : d v with
            | top => rw [hdv] at hv_le_r1; exact absurd hv_le_r1 (not_le_of_gt (WithTop.coe_lt_top _))
            | coe kv =>
              rw [hdv] at hv_le_r1 hv_eq hv_not_lt
              have h1 : kv ≤ r + 1 := Nat.cast_le.mp hv_le_r1
              have h2 : ¬ kv < r := fun h => hv_not_lt (Nat.cast_lt.mpr h)
              have h3 : kv ≠ r := fun h => hv_eq (congrArg Nat.cast h)
              have : kv = r + 1 := by omega
              rw [this]
          rw [hc'_eq u hu_eq, hc'_eq1 v hv_eq1]
          exact wallColor0_ne_wallColor1 _ _ hpi_ne
      · by_cases hu_eq1 : d u = ((r + 1 : ℕ) : ℕ∞)
        · -- d u = r + 1, so d v = r + 1 or d v = r + 2
          have huNotW' : u ∈ wallsAbove W' m K := by
            rw [hWallsAbove]; exact Or.inl (Or.inr hu_eq1)
          have hv_le_r2 : d v ≤ ((r + 2 : ℕ) : ℕ∞) := by
            rw [hu_eq1] at htri
            calc d v ≤ ((r + 1 : ℕ) : ℕ∞) + 1 := htri
              _ = ((r + 2 : ℕ) : ℕ∞) := by push_cast; rfl
          have hu_lt_R : d u < (R : ℕ∞) := by rw [hu_eq1]; exact Nat.cast_lt.mpr (by omega)
          have hv_lt_R : d v < (R : ℕ∞) := lt_of_le_of_lt hv_le_r2 (Nat.cast_lt.mpr (by omega))
          have hv_notW : v ∉ wallsAbove W (m + 1) K := hNotW_of_lt_R v hv_lt_R
          have hpi_ne : π u ≠ π v := hI2 u v hadj (hNotW_of_lt_R u hu_lt_R) hv_notW
          refine ⟨?_, fun huNot _ => absurd huNotW' huNot⟩
          by_cases hv_eq1 : d v = ((r + 1 : ℕ) : ℕ∞)
          · -- Case 2e: d u = r + 1, d v = r + 1
            rw [hc'_eq1 u hu_eq1, hc'_eq1 v hv_eq1]
            exact wallColor1_ne_wallColor1 _ _ hpi_ne
          · -- Case 2f: d u = r + 1, d v = r + 2
            have hv_ge2 : ((r + 2 : ℕ) : ℕ∞) ≤ d v := by
              cases hdv : d v with
              | top => exact le_top
              | coe kv =>
                rw [hdv, hu_eq1] at hle
                rw [hdv] at hv_eq1
                have h1 : r + 1 ≤ kv := Nat.cast_le.mp hle
                have h2 : kv ≠ r + 1 := fun h => hv_eq1 (congrArg Nat.cast h)
                exact Nat.cast_le.mpr (by omega)
            rw [hc'_eq1 u hu_eq1, hc'_ge2 v hv_ge2, hI3 v hv_notW]
            exact wallColor1_ne_swap01_toFin3 _ _ hpi_ne
        · -- Case 2g: d u ≥ r + 2 and d v ≥ r + 2
          have hu_ge : ((r + 2 : ℕ) : ℕ∞) ≤ d u := by
            cases hdu : d u with
            | top => exact le_top
            | coe ku =>
              rw [hdu] at hu_lt hu_eq hu_eq1
              have h1 : ¬ ku < r := fun h => hu_lt (Nat.cast_lt.mpr h)
              have h2 : ku ≠ r := fun h => hu_eq (congrArg Nat.cast h)
              have h3 : ku ≠ r + 1 := fun h => hu_eq1 (congrArg Nat.cast h)
              exact Nat.cast_le.mpr (by omega)
          have hv_ge : ((r + 2 : ℕ) : ℕ∞) ≤ d v := hu_ge.trans hle
          have hv_not_lt : ¬ d v < (r : ℕ∞) :=
            not_lt_of_ge (le_trans (Nat.cast_le.mpr (by omega)) hv_ge)
          refine ⟨?_, ?_⟩
          · rw [hc'_ge2 u hu_ge, hc'_ge2 v hv_ge]
            exact swap01_ne_of_ne _ _ (hI1 u v hadj)
          · intro huNot hvNot
            rw [hWallsAbove, Set.mem_union, not_or] at huNot hvNot
            have hpi_ne : π u ≠ π v := hI2 u v hadj huNot.2 hvNot.2
            simp only [π', hu_lt, hv_not_lt, ↓reduceIte]
            exact hbool_not_ne (π u) (π v) hpi_ne
  -- Assemble all four invariants `(I1)–(I4)` for `W', π', c'` at stage `m`
  refine ⟨W', π', c', ?_, ?_, hI3', ?_⟩
  · -- (I1) proper 3-coloring `c'` of `J m`
    intro u v hadj
    by_cases hadj1 : (J (m + 1)).Adj u v
    · rcases le_total (d u) (d v) with hle | hle
      · exact (hEdgeJm1 u v hadj1 hle).1
      · exact (hEdgeJm1 v u hadj1.symm hle).1.symm
    · obtain ⟨huSm, hvSm⟩ := hEdge m hm1 hmK u v hadj hadj1
      rw [(hSm_vals u huSm).2.2, (hSm_vals v hvSm).2.2]
      exact toFin3_ne_of_ne _ _ (hqAdj u huSm v hvSm hadj)
  · -- (I2) proper 2-coloring `π'` of `J m` outside `wallsAbove W' m K`
    intro u v hadj huNot hvNot
    by_cases hadj1 : (J (m + 1)).Adj u v
    · rcases le_total (d u) (d v) with hle | hle
      · exact (hEdgeJm1 u v hadj1 hle).2 huNot hvNot
      · exact (hEdgeJm1 v u hadj1.symm hle).2 hvNot huNot |>.symm
    · obtain ⟨huSm, hvSm⟩ := hEdge m hm1 hmK u v hadj hadj1
      rw [(hSm_vals u huSm).2.1, (hSm_vals v hvSm).2.1]
      exact hqAdj u huSm v hvSm hadj
  · -- (I4) wall separation at stage `m`
    intro j hjm hjK s hsSj w hwW' p
    have hSub : S m ⊆ S j := S_mono_le hSmono hm1 hjm (by omega)
    obtain ⟨s', hs'Sj, qWalk, hqLe⟩ :=
      exists_suffix_in_sub (hEdge m hm1 hmK) hSub p.length p rfl hsSj
    by_cases hjeq : j = m
    · -- j = m: w ∈ Wm, s' ∈ S m = X₀ ∪ X₁
      have hW'm : W' j = Wm := by simp [W', hjeq]
      rw [hW'm] at hwW'
      have hs'Sm : s' ∈ S m := hjeq ▸ hs'Sj
      rw [hjeq]
      suffices hle : r ≤ qWalk.length from hle.trans hqLe
      by_contra hlt
      push Not at hlt
      by_cases hpq : π s' = q s'
      · -- s' ∈ X₀: d w ≤ qWalk.length < r, contradicting w ∈ Wm
        have hdw : d w ≤ (qWalk.length : ℕ∞) := distTo_le_of_walk (X := X₀) ⟨hs'Sm, hpq⟩ qWalk
        rcases hwW' with hwEq | hwEq <;> rw [hwEq] at hdw
        · have : r ≤ qWalk.length := Nat.cast_le.mp hdw; omega
        · have : r + 1 ≤ qWalk.length := Nat.cast_le.mp hdw; omega
      · -- s' ∈ X₁: R ≤ d s' ≤ d w + qWalk.length ≤ (r + 1) + (r - 1) = 2r < 3r = R
        have hgeR : (R : ℕ∞) ≤ d s' := hd_X1 s' ⟨hs'Sm, hpq⟩
        have htri := distTo_walk_le (G := J (m + 1)) (X := X₀) qWalk.reverse
        rw [SimpleGraph.Walk.length_reverse] at htri
        have hdwLe : d w ≤ ((r + 1 : ℕ) : ℕ∞) := by
          rcases hwW' with hwEq | hwEq
          · rw [hwEq]; exact Nat.cast_le.mpr (by omega)
          · rw [hwEq]
        have hle2r : (R : ℕ∞) ≤ ((r + 1 + qWalk.length : ℕ) : ℕ∞) := by
          calc (R : ℕ∞) ≤ d s' := hgeR
            _ ≤ d w + (qWalk.length : ℕ∞) := htri
            _ ≤ ((r + 1 : ℕ) : ℕ∞) + (qWalk.length : ℕ∞) := add_le_add hdwLe le_rfl
            _ = ((r + 1 + qWalk.length : ℕ) : ℕ∞) := by push_cast; rfl
        have : R ≤ r + 1 + qWalk.length := Nat.cast_le.mp hle2r
        omega
    · -- j > m: apply `(I4)` at stage `m + 1`
      simp only [W', hjeq, ↓reduceIte] at hwW'
      exact (hI4 j (by omega) hjK s' hs'Sj w hwW' qWalk).trans hqLe

/-- **Core Strata 3-Coloring Theorem**: under the nested strata assumptions, `J 1` is 3-colorable. -/
theorem core_strata_three_colorable {V : Type u} [Fintype V]
    (K : ℕ) (hK : 1 ≤ K)
    (J : ℕ → SimpleGraph V) (S : ℕ → Set V) (M : ℕ → ℕ)
    (hJmono : ∀ m, 1 ≤ m → m < K → J (m + 1) ≤ J m)
    (hSmono : ∀ m, 1 ≤ m → m < K → S m ⊆ S (m + 1))
    (hEdge : ∀ m, 1 ≤ m → m < K → ∀ u v, (J m).Adj u v → ¬ (J (m + 1)).Adj u v →
      u ∈ S m ∧ v ∈ S m)
    (hCard : ∀ m, 1 ≤ m → m < K → (S m).ncard ≤ M m)
    (hOdd : ∀ m, 1 ≤ m → m < K → HasNoShortOddWalk (J m) (M m * strataDelta (m + 1)))
    (hBase : (J K).Colorable 2) :
    (J 1).Colorable 3 := by
  have hBaseInv : StrataInv K J S K := by
    obtain ⟨col⟩ := hBase
    refine ⟨fun _ => ∅, fun v => decide (col v = 1), fun v => toFin3 (decide (col v = 1)),
      ?_, ?_, ?_, ?_⟩
    · intro u v huv
      apply toFin3_ne_of_ne
      have hne : col u ≠ col v := col.valid huv
      have hfin : ∀ a b : Fin 2, a ≠ b → decide (a = 1) ≠ decide (b = 1) := by decide
      exact hfin (col u) (col v) hne
    · intro u v huv _ _
      have hne : col u ≠ col v := col.valid huv
      have hfin : ∀ a b : Fin 2, a ≠ b → decide (a = 1) ≠ decide (b = 1) := by decide
      exact hfin (col u) (col v) hne
    · intro v _
      rfl
    · intro j hj1 hj2
      omega
  have hBack : ∀ t, t ≤ K - 1 → StrataInv K J S (K - t) := by
    intro t
    induction t with
    | zero =>
      intro _
      simpa using hBaseInv
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hEq : K - (t + 1) + 1 = K - t := by omega
      rw [← hEq] at hprev
      exact strataInv_step hJmono hSmono hEdge hCard hOdd (by omega) (by omega) hprev
  have hInv1 : StrataInv K J S 1 := by
    have h := hBack (K - 1) le_rfl
    have hEq : K - (K - 1) = 1 := by omega
    rwa [hEq] at h
  obtain ⟨_, _, c, hI1, _, _, _⟩ := hInv1
  exact ⟨SimpleGraph.Coloring.mk c (fun {u v} huv => hI1 u v huv)⟩

end Erdos74Proof
