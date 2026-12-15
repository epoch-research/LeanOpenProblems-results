import Submission.Ancestry_20261129

/-!
# A logarithmic counting bound for eventual cap-three ancestry

This file does not import the conjectural specification.  The cap is for
ordered representations, and the seed and exceptional edge bounds are those
proved in `Ancestry_20261129`.
-/

open Finset Set AdditiveCombinatorics
open scoped Pointwise
open Erdos28Ancestry

namespace Erdos28AncestryLog

lemma successor_ge (A : Set ℕ) (b : ℕ) : b ≤ successor A b := by
  classical
  unfold successor
  split <;> omega

lemma successor_decompose (A : Set ℕ) (b : ℕ) (hn : ¬ Terminal A b) :
    ∃ c, c ∈ A ∧ c ≤ b ∧ successor A b = b+c ∧ b+c ∈ A := by
  classical
  have hex : ∃ c, c ∈ A ∧ c ≤ b ∧ b+c ∈ A := by
    by_contra h
    exact hn h
  have hc := Nat.find_spec hex
  exact ⟨Nat.find hex, hc.1, hc.2.1, by simp [successor, hex], hc.2.2⟩

lemma orbit_monotone (A : Set ℕ) (f : ℕ) :
    Monotone (fun k : ℕ => (successor A)^[k] f) := by
  intro i j hij
  exact (Function.monotone_iterate_of_id_le (fun b => successor_ge A b) hij) f

lemma orbit_successor_le (A : Set ℕ) (f b c : ℕ)
    (hb : ∃ i, (successor A)^[i] f = b)
    (hc : ∃ j, (successor A)^[j] f = c) (hbc : b < c) :
    successor A b ≤ c := by
  obtain ⟨i,hi⟩ := hb
  obtain ⟨j,hj⟩ := hc
  have hij : i < j := by
    by_contra h
    have hji : j ≤ i := by omega
    have h' := orbit_monotone A f hji
    change (successor A)^[j] f ≤ (successor A)^[i] f at h'
    rw [hi,hj] at h'
    omega
  have h' := orbit_monotone A f (Nat.succ_le_of_lt hij)
  simpa [Function.iterate_succ_apply',hi,hj] using h'

/-- If the smaller parent is nonterminal, the successor grows by 3/2. -/
lemma successor_good_growth (A : Set ℕ) (T b : ℕ)
    (hpos : ∀ x ∈ A, 0 < x) (hcap : ∀ n, T ≤ n → sumRep A n ≤ 3)
    (hb : b ∈ A) (hbT : T ≤ b) (hn : ¬ Terminal A b)
    (hc : ¬ Terminal A (successor A b-b)) :
    3*b ≤ 2*successor A b := by
  obtain ⟨c,hcA,hcb,hs,hbc⟩ := successor_decompose A b hn
  have hd : successor A b-b=c := by omega
  have hc' : ¬ Terminal A c := by simpa [hd] using hc
  by_cases he : c=b
  · rw [hs]
    omega
  · have hlt : c < b := by omega
    have hg := nonterminal_step_grows_eventually A T hcap b c hbT
      (hpos c hcA) hlt hb hbc hc'
    rw [hs]
    exact hg.2

/-- Two separated 3/2-growth steps move strictly to a higher dyadic bin. -/
lemma two_growth_log_separate (a b c u v : ℕ) (ha : 0 < a)
    (h1 : 3*a ≤ 2*u) (h2 : u ≤ b) (h3 : 3*b ≤ 2*v) (h4 : v ≤ c) :
    Nat.log 2 a < Nat.log 2 c := by
  have hdouble : a*2 ≤ c := by omega
  have hlog := Nat.log_mono_right (b := 2) hdouble
  rw [Nat.log_mul_base (by decide) (by omega)] at hlog
  omega

/-- A nonterminal good vertex on a given successor orbit above the threshold. -/
def Good (A : Set ℕ) (T f b : ℕ) : Prop :=
  b ∈ A ∧ T ≤ b ∧ ¬ Terminal A b ∧ ¬ Terminal A (successor A b-b) ∧
    ∃ k, (successor A)^[k] f = b

lemma orbit_good_three (A : Set ℕ) (T f a b c : ℕ)
    (hpos : ∀ x ∈ A, 0 < x) (hcap : ∀ n, T ≤ n → sumRep A n ≤ 3)
    (ha : Good A T f a) (hb : Good A T f b) (hc : Good A T f c)
    (hab : a < b) (hbc : b < c) : Nat.log 2 a < Nat.log 2 c := by
  have h1 := successor_good_growth A T a hpos hcap ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1
  have h2 := successor_good_growth A T b hpos hcap hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
  have h3 := orbit_successor_le A f a b ha.2.2.2.2 hb.2.2.2.2 hab
  have h4 := orbit_successor_le A f b c hb.2.2.2.2 hc.2.2.2.2 hbc
  exact two_growth_log_separate a b c (successor A a) (successor A b)
    (hpos a ha.1) h1 h3 h2 h4

/-- On a single orbit, at most two good vertices occur in each dyadic bin. -/
theorem orbit_good_card_le (A : Set ℕ) (T f x : ℕ) (V : Finset ℕ)
    (hpos : ∀ x ∈ A, 0 < x) (hcap : ∀ n, T ≤ n → sumRep A n ≤ 3)
    (hV : ∀ b ∈ V, Good A T f b ∧ b ≤ x) :
    V.card ≤ 2*(Nat.log 2 x+1) := by
  classical
  let lg : ℕ → ℕ := Nat.log 2
  have hcard : V.card ≤ 2*(V.image lg).card := by
    apply Finset.card_le_mul_card_image V 2
    intro k hk
    let W := V.filter (fun b => lg b=k)
    change W.card ≤ 2
    by_contra h
    have h3 : 2 < W.card := by omega
    obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp h3
    have no (a b c : ℕ) (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
        (hab : a < b) (hbc : b < c) : False := by
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have hc' := Finset.mem_filter.mp hc
      have hlog := orbit_good_three A T f a b c hpos hcap
        (hV a ha'.1).1 (hV b hb'.1).1 (hV c hc'.1).1 hab hbc
      have ha'' : Nat.log 2 a=k := ha'.2
      have hc'' : Nat.log 2 c=k := hc'.2
      omega
    have hord : (a<b ∧ b<c) ∨ (a<c ∧ c<b) ∨ (b<a ∧ a<c) ∨
        (b<c ∧ c<a) ∨ (c<a ∧ a<b) ∨ (c<b ∧ b<a) := by omega
    rcases hord with h | h | h | h | h | h
    · exact no a b c ha hb hc h.1 h.2
    · exact no a c b ha hc hb h.1 h.2
    · exact no b a c hb ha hc h.1 h.2
    · exact no b c a hb hc ha h.1 h.2
    · exact no c a b hc ha hb h.1 h.2
    · exact no c b a hc hb ha h.1 h.2
  have himage : (V.image lg).card ≤ Nat.log 2 x+1 := by
    have hsub : V.image lg ⊆ Finset.range (Nat.log 2 x+1) := by
      intro k hk
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hV b hb).2))
    simpa using Finset.card_le_card hsub
  exact hcard.trans (Nat.mul_le_mul_left 2 himage)

/-- One orbit contains at most one terminal vertex. -/
lemma orbit_terminal_card_le_one (A : Set ℕ) (f : ℕ) (V : Finset ℕ)
    (hV : ∀ b ∈ V, Terminal A b ∧ ∃ k, (successor A)^[k] f = b) :
    V.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ka,hka⟩ := (hV a ha).2
  obtain ⟨kb,hkb⟩ := (hV b hb).2
  exact fixed_iterates_equal (successor A) f ka kb a b hka hkb
    (successor_terminal A a (hV a ha).1) (successor_terminal A b (hV b hb).1)

/-- The exceptional-edge estimate also bounds the number of exceptional
base vertices, via the injective map `b ↦ (b, successor b - b)`. -/
lemma exceptional_vertices_le (A : Set ℕ) (T : ℕ) (F V : Finset ℕ)
    (hpos : ∀ x ∈ A, 0 < x) (hcap : ∀ n, T ≤ n → sumRep A n ≤ 3)
    (hseed : ∀ a ∈ A, T ≤ a → a ∈ F ∨
      ∃ b ∈ A, ∃ c ∈ A, T ≤ b ∧ c ≤ b ∧ b+c=a)
    (hV : ∀ b ∈ V, T ≤ b ∧ b ∈ A ∧ ¬ Terminal A b ∧
      Terminal A (successor A b-b)) : V.card ≤ 2*(F.card+T) := by
  classical
  let psi : ℕ → ℕ × ℕ := fun b => (b,successor A b-b)
  let E := V.image psi
  have hinj : Function.Injective psi := by
    intro a b h
    exact congrArg Prod.fst h
  have hcard : E.card=V.card := Finset.card_image_of_injective _ hinj
  have hE : ∀ e ∈ E, T ≤ e.1 ∧ e.1 ∈ A ∧ e.2 ∈ A ∧
      Terminal A e.2 ∧ e.1+e.2 ∈ A := by
    intro e he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp he
    have hv := hV b hb
    obtain ⟨c,hc,hcb,hs,hbc⟩ := successor_decompose A b hv.2.2.1
    have hd : successor A b-b=c := by omega
    dsimp [psi]
    exact ⟨hv.1,hv.2.1,by simpa [hd] using hc,hv.2.2.2,by simpa [hd] using hbc⟩
  have hh := exceptional_edges_eventually A T F E hpos hcap hseed hE
  omega

/-- Quantitative counting for an arbitrary finite part of a single orbit. -/
theorem orbit_interval_card_le (A : Set ℕ) (T f x : ℕ) (F V : Finset ℕ)
    (hpos : ∀ x ∈ A, 0 < x) (hcap : ∀ n, T ≤ n → sumRep A n ≤ 3)
    (hseed : ∀ a ∈ A, T ≤ a → a ∈ F ∨
      ∃ b ∈ A, ∃ c ∈ A, T ≤ b ∧ c ≤ b ∧ b+c=a)
    (hV : ∀ b ∈ V, b ∈ A ∧ T ≤ b ∧ b ≤ x ∧
      ∃ k, (successor A)^[k] f = b) :
    V.card ≤ 1+2*(F.card+T)+2*(Nat.log 2 x+1) := by
  classical
  let Vterm := V.filter (Terminal A)
  let Vnon := V.filter (fun b => ¬ Terminal A b)
  let Vbad := Vnon.filter (fun b => Terminal A (successor A b-b))
  let Vgood := Vnon.filter (fun b => ¬ Terminal A (successor A b-b))
  have ht : Vterm.card ≤ 1 := by
    apply orbit_terminal_card_le_one A f Vterm
    intro b hb
    have hb' := Finset.mem_filter.mp hb
    exact ⟨hb'.2,(hV b hb'.1).2.2.2⟩
  have hb : Vbad.card ≤ 2*(F.card+T) := by
    apply exceptional_vertices_le A T F Vbad hpos hcap hseed
    intro b hb
    have hb' := Finset.mem_filter.mp hb
    have hn := Finset.mem_filter.mp hb'.1
    have h := hV b hn.1
    exact ⟨h.2.1,h.1,hn.2,hb'.2⟩
  have hg : Vgood.card ≤ 2*(Nat.log 2 x+1) := by
    apply orbit_good_card_le A T f x Vgood hpos hcap
    intro b hb
    have hb' := Finset.mem_filter.mp hb
    have hn := Finset.mem_filter.mp hb'.1
    have h := hV b hn.1
    exact ⟨⟨h.1,h.2.1,hn.2,hb'.2,h.2.2.2⟩,h.2.2.1⟩
  have hpart1 : Vterm.card+Vnon.card=V.card := by
    simpa [Vterm,Vnon] using (Finset.card_filter_add_card_filter_not (s := V) (Terminal A))
  have hpart2 : Vbad.card+Vgood.card=Vnon.card := by
    simpa [Vbad,Vgood] using
      (Finset.card_filter_add_card_filter_not (s := Vnon)
        (fun b => Terminal A (successor A b-b)))
  omega

/-- A finite family of large vertices is covered by the enlarged seed
orbits; each orbit has a uniform logarithmic count. -/
theorem large_family_card_le (A : Set ℕ) (T x : ℕ) (F V : Finset ℕ)
    (hpos : ∀ x ∈ A, 0 < x) (hcap : ∀ n, T ≤ n → sumRep A n ≤ 3)
    (hseed : ∀ a ∈ A, T ≤ a → a ∈ F ∨
      ∃ b ∈ A, ∃ c ∈ A, T ≤ b ∧ c ≤ b ∧ b+c=a)
    (hV : ∀ b ∈ V, b ∈ A ∧ T ≤ b ∧ b ≤ x) :
    V.card ≤ F.card*(1+2*(F.card+T)+2*(Nat.log 2 x+1)) := by
  classical
  let M := 1+2*(F.card+T)+2*(Nat.log 2 x+1)
  have hex : ∀ b, ∃ f, ∃ k, b ∈ V → f ∈ F ∧ (successor A)^[k] f=b := by
    intro b
    by_cases hb : b ∈ V
    · obtain ⟨f,hf,k,hk⟩ := reachable_from_large_seed A T F hpos hcap hseed
        b (hV b hb).1 (hV b hb).2.1
      exact ⟨f,k,fun _ => ⟨hf,hk⟩⟩
    · exact ⟨0,0,fun hh => False.elim (hb hh)⟩
  choose f k hf using hex
  have himage : (V.image f).card ≤ F.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    exact (hf b hb).1
  have hcard : V.card ≤ M*(V.image f).card := by
    apply Finset.card_le_mul_card_image V M
    intro s hs
    let W := V.filter (fun b => f b=s)
    change W.card ≤ M
    apply orbit_interval_card_le A T s x F W hpos hcap hseed
    intro b hb
    have hb' := Finset.mem_filter.mp hb
    have h := hV b hb'.1
    have hi := (hf b hb'.1).2
    exact ⟨h.1,h.2.1,h.2.2,⟨k b,by simpa [hb'.2] using hi⟩⟩
  calc
    V.card ≤ M*(V.image f).card := hcard
    _ ≤ M*F.card := Nat.mul_le_mul_left M himage
    _ = F.card*M := Nat.mul_comm _ _

/-- Prefix of `A` through `x`. -/
noncomputable def setPrefix (A : Set ℕ) (x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (x+1)).filter (fun b => b ∈ A)

lemma mem_prefix (A : Set ℕ) (x b : ℕ) : b ∈ setPrefix A x ↔ b ≤ x ∧ b ∈ A := by
  classical
  simp [setPrefix]

/-- Full, explicit dyadic-logarithmic counting theorem: eventual ordered
cap three plus a finite seed implies a logarithmic-size prefix.  The bound uses
`Nat.log 2` and is deliberately less sharp than the real-logarithmic bound in
the written note. -/
theorem eventual_cap_three_prefix_bound (A : Set ℕ) (T x : ℕ) (F : Finset ℕ)
    (hpos : ∀ x ∈ A, 0 < x) (hcap : ∀ n, T ≤ n → sumRep A n ≤ 3)
    (hseed : ∀ a ∈ A, a ∈ F ∨ ∃ b ∈ A, ∃ c ∈ A, b+c=a) :
    let S := F ∪ Finset.Icc T (2*T)
    (setPrefix A x).card ≤ T + S.card*(1+2*(S.card+T)+2*(Nat.log 2 x+1)) := by
  classical
  dsimp only
  let S := F ∪ Finset.Icc T (2*T)
  let V := setPrefix A x
  let L := V.filter (fun b => b<T)
  let H := V.filter (fun b => ¬ b<T)
  have hl : L.card ≤ T := by
    have hsub : L ⊆ Finset.range T := by
      intro b hb
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hb).2
    simpa using Finset.card_le_card hsub
  have hh : H.card ≤ S.card*(1+2*(S.card+T)+2*(Nat.log 2 x+1)) := by
    apply large_family_card_le A T x S H hpos hcap
      (by simpa [S] using seed_enlargement A T F hseed)
    intro b hb
    have hb' := Finset.mem_filter.mp hb
    have hv := (mem_prefix A x b).mp hb'.1
    exact ⟨hv.2,by omega,hv.1⟩
  have hpart : L.card+H.card=V.card := by
    simpa [L,H] using (Finset.card_filter_add_card_filter_not (s := V) (fun b => b<T))
  change V.card ≤ T + S.card*(1+2*(S.card+T)+2*(Nat.log 2 x+1))
  omega

/-- Coverage from `N` gives a quadratic lower bound for every finite prefix. -/
theorem coverage_prefix_lower (A : Set ℕ) (N x : ℕ)
    (hcover : ∀ n, N ≤ n → ∃ a ∈ A, ∃ b ∈ A, a+b=n) :
    x+1-N ≤ (setPrefix A x).card^2 := by
  classical
  let P := setPrefix A x
  let Q := (P ×ˢ P).image (fun p : ℕ × ℕ => p.1+p.2)
  have hsub : Finset.Icc N x ⊆ Q := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    obtain ⟨a,ha,b,hb,hs⟩ := hcover n hn'.1
    have haP : a ∈ P := (mem_prefix A x a).mpr ⟨by omega,ha⟩
    have hbP : b ∈ P := (mem_prefix A x b).mpr ⟨by omega,hb⟩
    apply Finset.mem_image.mpr
    exact ⟨(a,b),Finset.mem_product.mpr ⟨haP,hbP⟩,hs⟩
  calc
    x+1-N = (Finset.Icc N x).card := by simp
    _ ≤ Q.card := Finset.card_le_card hsub
    _ ≤ (P ×ˢ P).card := Finset.card_image_le
    _ = (setPrefix A x).card^2 := by simp [P,pow_two]

/-- Instantiating the finite non-regrouping lemma with a cofinite basis:
for every sufficiently large target, all but at most `3*K^2` chosen sources
produce triples with no pairwise sum in `A`. -/
theorem capped_basis_nonregroupable (A : Set ℕ) (K N n : ℕ)
    (hcap : ∀ t, sumRep A t ≤ K)
    (hcover : ∀ t, N ≤ t → ∃ a ∈ A, ∃ b ∈ A, a+b=t)
    (hn : N ≤ n) :
    ∃ G : Finset (ℕ × ℕ × ℕ),
      (setPrefix A (n-N)).card ≤ 3*(K*K)+G.card ∧
      ∀ t ∈ G, t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧
        t.1+t.2.1+t.2.2=n ∧
        t.1+t.2.1 ∉ A ∧ t.1+t.2.2 ∉ A ∧ t.2.1+t.2.2 ∉ A := by
  apply many_nonregroupable_triples A n K hcap (setPrefix A (n-N))
  · intro y hy
    exact ((mem_prefix A (n-N) y).mp hy).2
  · intro y hy
    have hy' := (mem_prefix A (n-N) y).mp hy
    obtain ⟨a,ha,b,hb,hs⟩ := hcover (n-y) (by omega)
    exact ⟨a,ha,b,hb,by omega⟩

/-- An elementary, explicit exponential-versus-quadratic witness, used
only to compare the two proved finite counting inequalities. -/
lemma exists_exp_dominates_quadratic (c d N : ℕ) :
    ∃ k, N+(c+d*k)^2 < 2^k := by
  let m := c+d+N+10
  have hm : 10 ≤ m := by dsimp [m]; omega
  have hc : c ≤ m := by dsimp [m]; omega
  have hd : d ≤ m := by dsimp [m]; omega
  have hN : N ≤ m := by dsimp [m]; omega
  have hmm : m ≤ m*m := by
    simpa using Nat.mul_le_mul_left m (show 1 ≤ m by omega)
  have hup : c+d*(8*m) ≤ 9*m^2 := by
    have hmul := Nat.mul_le_mul_right (8*m) hd
    nlinarith
  have hsq := Nat.pow_le_pow_left hup 2
  have hfour : 10000 ≤ m^4 := by
    have hh := Nat.pow_le_pow_left hm 4
    norm_num at hh
    exact hh
  have hfourpos : 0 < m^4 := by omega
  have hNfour : N ≤ m^4 := hN.trans (le_self_pow₀ (by omega) (by decide))
  have hprod : 10000*(m^4) ≤ (m^4)*(m^4) := Nat.mul_le_mul_right (m^4) hfour
  have heighth : N+(9*m^2)^2 < m^8 := by
    nlinarith
  have hbase : m ≤ 2^m := (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hpower : m^8 ≤ 2^(8*m) := by
    have hh := Nat.pow_le_pow_left hbase 8
    simpa [← pow_mul, Nat.mul_comm] using hh
  refine ⟨8*m,?_⟩
  exact lt_of_le_of_lt (Nat.add_le_add_left hsq N) (heighth.trans_le hpower)

/-- A positive cofinite basis has ordered count at least four at
arbitrarily large targets.  This is the cap-three case only, not the full
Erdős–Turán conjecture. -/
theorem positive_basis_not_eventual_cap_three (A : Set ℕ)
    (hpos : ∀ x ∈ A, 0 < x) (N T : ℕ)
    (hcover : ∀ n, N ≤ n → ∃ a ∈ A, ∃ b ∈ A, a+b=n) :
    ¬ ∀ n, T ≤ n → sumRep A n ≤ 3 := by
  classical
  intro hcap
  let F := Finset.range N
  have hseed : ∀ a ∈ A, a ∈ F ∨ ∃ b ∈ A, ∃ c ∈ A, b+c=a := by
    intro a ha
    by_cases h : a<N
    · exact Or.inl (Finset.mem_range.mpr h)
    · exact Or.inr (hcover a (by omega))
  let S := F ∪ Finset.Icc T (2*T)
  let s := S.card
  let c := T+s*(1+2*(s+T)+2)
  let d := 2*s
  obtain ⟨k,hk⟩ := exists_exp_dominates_quadratic c d N
  let x := 2^k
  have hlog : Nat.log 2 x=k := by simp [x, Nat.log_pow (by decide : 1<2)]
  have hu := eventual_cap_three_prefix_bound A T x F hpos hcap hseed
  change (setPrefix A x).card ≤ T+s*(1+2*(s+T)+2*(Nat.log 2 x+1)) at hu
  rw [hlog] at hu
  have hiden : T+s*(1+2*(s+T)+2*(k+1))=c+d*k := by
    dsimp [c,d]
    ring
  have hbound : (setPrefix A x).card ≤ c+d*k := by omega
  have hsquare := Nat.pow_le_pow_left hbound 2
  have hl := coverage_prefix_lower A N x hcover
  change N+(c+d*k)^2 < x at hk
  omega

/-- Translate any set to positive naturals. -/
def positiveTranslate (A : Set ℕ) : Set ℕ := {x | ∃ a ∈ A, x=a+1}

lemma positiveTranslate_pos (A : Set ℕ) (x : ℕ) (hx : x ∈ positiveTranslate A) :
    0 < x := by
  obtain ⟨a,ha,hx⟩ := hx
  omega

/-- The translation is an exact bijection of ordered representation pairs. -/
theorem positiveTranslate_sumRep (A : Set ℕ) (n : ℕ) :
    sumRep (positiveTranslate A) (n+2) = sumRep A n := by
  classical
  let R := Erdos28DifferenceDescent.reps A n
  let Q := Erdos28DifferenceDescent.reps (positiveTranslate A) (n+2)
  have hcard : R.card=Q.card := by
    apply Finset.card_bij (fun p _ => (p.1+1,p.2+1))
    · rintro ⟨a,b⟩ hp
      obtain ⟨hs,ha,hb⟩ := (Erdos28DifferenceDescent.mem_reps A n a b).mp hp
      apply (Erdos28DifferenceDescent.mem_reps (positiveTranslate A) (n+2) (a+1) (b+1)).mpr
      exact ⟨by omega,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩
    · rintro ⟨a,b⟩ ha ⟨c,d⟩ hb he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      apply Prod.ext <;> omega
    · rintro ⟨x,y⟩ hp
      obtain ⟨hs,hx,hy⟩ :=
        (Erdos28DifferenceDescent.mem_reps (positiveTranslate A) (n+2) x y).mp hp
      obtain ⟨a,ha,hxa⟩ := hx
      obtain ⟨b,hb,hyb⟩ := hy
      refine ⟨(a,b),?_,?_⟩
      · exact (Erdos28DifferenceDescent.mem_reps A n a b).mpr ⟨by omega,ha,hb⟩
      · apply Prod.ext <;> omega
  simpa [R,Q,Erdos28DifferenceDescent.reps_card] using hcard.symm

/-- The same small-cap impossibility for arbitrary sets, including sets
containing zero, obtained by the exact positive translation. -/
theorem basis_not_eventual_cap_three (A : Set ℕ) (N T : ℕ)
    (hcover : ∀ n, N ≤ n → ∃ a ∈ A, ∃ b ∈ A, a+b=n) :
    ¬ ∀ n, T ≤ n → sumRep A n ≤ 3 := by
  intro hcap
  let B := positiveTranslate A
  have hposB : ∀ x ∈ B, 0 < x := positiveTranslate_pos A
  have hcoverB : ∀ n, N+2 ≤ n → ∃ a ∈ B, ∃ b ∈ B, a+b=n := by
    intro n hn
    obtain ⟨a,ha,b,hb,hs⟩ := hcover (n-2) (by omega)
    exact ⟨a+1,⟨a,ha,rfl⟩,b+1,⟨b,hb,rfl⟩,by omega⟩
  have hcapB : ∀ n, T+2 ≤ n → sumRep B n ≤ 3 := by
    intro n hn
    have he : n-2+2=n := by omega
    rw [← he,positiveTranslate_sumRep]
    exact hcap (n-2) (by omega)
  exact positive_basis_not_eventual_cap_three B hposB (N+2) (T+2) hcoverB hcapB

/-- Every cofinite basis has at least four ordered representations at
arbitrarily large targets. -/
theorem basis_four_arbitrarily_large (A : Set ℕ) (N T : ℕ)
    (hcover : ∀ n, N ≤ n → ∃ a ∈ A, ∃ b ∈ A, a+b=n) :
    ∃ n, T ≤ n ∧ 4 ≤ sumRep A n := by
  by_contra h
  have hcap : ∀ n, T ≤ n → sumRep A n ≤ 3 := by
    intro n hn
    by_contra hh
    exact h ⟨n,hn,by omega⟩
  exact basis_not_eventual_cap_three A N T hcover hcap

/-- The preceding partial theorem in the same cofinite-sumset formulation
as the specification, without importing or using that specification. -/
theorem cofinite_basis_four_arbitrarily_large (A : Set ℕ)
    (h : (A+A)ᶜ.Finite) (T : ℕ) : ∃ n, T ≤ n ∧ 4 ≤ sumRep A n := by
  obtain ⟨M,hM⟩ := h.bddAbove
  apply basis_four_arbitrarily_large A (M+1) T
  intro n hn
  have hsum : n ∈ A+A := by
    by_contra hnot
    have hb := hM (show n ∈ (A+A)ᶜ from hnot)
    omega
  simpa only [Set.mem_add] using hsum

#print axioms successor_ge
#print axioms successor_decompose
#print axioms orbit_successor_le
#print axioms successor_good_growth
#print axioms two_growth_log_separate
#print axioms orbit_good_card_le
#print axioms orbit_interval_card_le
#print axioms large_family_card_le
#print axioms eventual_cap_three_prefix_bound
#print axioms coverage_prefix_lower
#print axioms capped_basis_nonregroupable
#print axioms exists_exp_dominates_quadratic
#print axioms positive_basis_not_eventual_cap_three
#print axioms positiveTranslate_sumRep
#print axioms basis_not_eventual_cap_three
#print axioms basis_four_arbitrarily_large
#print axioms cofinite_basis_four_arbitrarily_large

end Erdos28AncestryLog
