import Mathlib

/-! FrequencyPrime23 -/
namespace Erdos101.FrequencyPrime23
open Finset Filter
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
variable {E V : Type*} (A : E → Finset V)

def freq (Q : Finset E) (v : V) : ℕ := (Q.filter fun e => v ∈ A e).card

def incs (Q : Finset E) (H : Set V) : ℕ := ∑ e ∈ Q, ((A e).filter (· ∈ H)).card

def mixed (Q : Finset E) (H : Set V) := Q.filter (fun e => ∃ a ∈ A e, ∃ b ∈ A e, a ∈ H ∧ b ∉ H)

def nearby (Q : Finset E) (t : ℝ) := (Q.biUnion A).filter (fun v => t ≤ freq A Q v)

lemma partition_bound (Q : Finset E) (H : Set V) (G : Finset V) (hG : ∀ v ∈ G, v ∈ H) :
    (∑ v ∈ G, freq A Q v) ≤ incs A Q H := by
  simp only [freq, card_filter, incs]
  rw [sum_comm]
  apply sum_le_sum
  intro e he
  rw [sum_boole, sum_boole]
  exact_mod_cast (card_le_card fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).2,hG v (mem_filter.mp hv).1⟩ :
    (G.filter fun v => v ∈ A e).card ≤ ((A e).filter (· ∈ H)).card)

lemma near_weight (Q : Finset E) (H : Set V) (t : ℝ) :
    t * ((nearby A Q t).filter (· ∈ H)).card ≤ incs A Q H := by
  let G := (nearby A Q t).filter (· ∈ H)
  have h := partition_bound A Q H G (fun v hv => (mem_filter.mp hv).2)
  have h1 : ∀ v ∈ G, t ≤ freq A Q v := fun v hv => (mem_filter.mp (mem_filter.mp hv).1).2
  exact (by simpa [mul_comm, G] using sum_le_sum h1 : t * G.card ≤ ∑ v ∈ G, (freq A Q v : ℝ)).trans
    (by exact_mod_cast h)

lemma pairs_count (Q : Finset E) (G : Finset V)
    (hc : ∀ {e f} (_ : e ∈ Q) (_ : f ∈ Q) {a b}, a ∈ A e → a ∈ A f → b ∈ A e → b ∈ A f → a ≠ b → e=f)
    (h : ∀ e ∈ Q, ∃ a ∈ G, ∃ b ∈ G, a ∈ A e ∧ b ∈ A e ∧ a ≠ b) :
    Q.card ≤ G.card^2 := by
  choose a ha b hb hab using h
  let F (e : Q) : V×V := (a e e.property,b e e.property)
  have hi : Set.InjOn F ((Q.attach : Finset Q) : Set Q) := by
    intro x _ y _ hxy
    obtain ⟨hx,hx',hne⟩ := hab x x.property
    obtain ⟨hy,hy',_⟩ := hab y y.property
    have h1 : a x x.property = a y y.property := congrArg Prod.fst hxy
    have h2 : b x x.property = b y y.property := congrArg Prod.snd hxy
    exact Subtype.ext (hc x.property y.property hx (h1 ▸ hy) hx' (h2 ▸ hy') hne)
  have hm : Set.MapsTo F (↑Q.attach : Set Q) ↑(G×ˢG) := fun e _ => mem_product.mpr ⟨ha _ _,hb _ _⟩
  simpa [pow_two] using card_le_card_of_injOn F hm hi

lemma count_outer (I O B : Finset E) (H : Set V) (t : ℝ)
    (hw : ∀e ∈ O, (A e).card ≤ 4)
    (hc : ∀ {e f} (_ : e ∈ O) (_ : f ∈ O) {a b}, a ∈ A e → a ∈ A f → b ∈ A e → b ∈ A f → a ≠ b → e=f)
    (hin : ∀ e ∈ O, e ∉ B → ∃ a ∈ nearby A I t, ∃ b ∈ nearby A I t, a ∈ A e ∧ b ∈ A e ∧ a ≠ b) :
    incs A O H ≤ 4*(B.card + (mixed A O H).card + ((nearby A I t).filter (· ∈ H)).card^2) := by
  let G := (nearby A I t).filter (· ∈ H)
  let T := O.filter (fun e => e ∉ B ∧ (↑(A e) : Set V) ⊆ H)
  have hT : T.card ≤ G.card^2 := by
    apply pairs_count A T G (fun h he => hc (mem_filter.mp h).1 (mem_filter.mp he).1)
    intro e he
    obtain ⟨heO, hB, hs⟩ := mem_filter.mp he
    obtain ⟨a,ha,b,hb,hae,hbe,hne⟩ := hin e heO hB
    exact ⟨a,mem_filter.mpr ⟨ha,hs hae⟩, b,mem_filter.mpr ⟨hb,hs hbe⟩,hae,hbe,hne⟩
  let U := O.filter (fun e => ((A e).filter (· ∈ H)).Nonempty)
  have hu : U ⊆ B ∪ mixed A O H ∪ T := by
    intro e hu
    obtain ⟨he,a,ha⟩ := mem_filter.mp hu
    by_cases hb : e∈B
    · exact mem_union_left _ (mem_union_left _ hb)
    by_cases hall : (↑(A e) : Set V) ⊆ H
    · exact mem_union_right _ (mem_filter.mpr ⟨he,hb,hall⟩)
    obtain ⟨b,hb,hout⟩ := Set.not_subset.mp hall
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he,a,(mem_filter.mp ha).1,b,hb,(mem_filter.mp ha).2,hout⟩))
  have hs : incs A O H = incs A U H := by
    refine (sum_subset (filter_subset _ _) (fun e he hn => ?_)).symm
    simpa only [card_eq_zero, ← not_nonempty_iff_eq_empty] using (fun h => hn (mem_filter.mpr ⟨he,h⟩))
  have hsize := (card_le_card hu).trans (card_union_le ..)
  have hab := card_union_le B (mixed A O H)
  rw [hs]
  refine (sum_le_sum (g := fun _ => 4) (fun e he => (card_filter_le ..).trans (hw e (mem_filter.mp he).1))).trans ?_
  simp only [sum_const,smul_eq_mul]
  change U.card * 4 ≤ 4*(B.card + (mixed A O H).card + G.card^2)
  omega

theorem no_first_crossing (I O B : Finset E) (H : Set V) {t Z : ℝ} (hZ : 0 < Z)
    (ht : 0 < t) (hsmall : 8*Z ≤ t^2) (hI : incs A I H ≤ Z)
    (hbad : 8*((B.card : ℝ) + (mixed A O H).card) ≤ Z)
    (hw : ∀e ∈ O, (A e).card ≤ 4)
    (hc : ∀ {e f} (_ : e ∈ O) (_ : f ∈ O) {a b}, a ∈ A e → a ∈ A f → b ∈ A e → b ∈ A f → a ≠ b → e=f)
    (hin : ∀ e ∈ O, e ∉ B → ∃ a ∈ nearby A I t, ∃ b ∈ nearby A I t, a ∈ A e ∧ b ∈ A e ∧ a ≠ b) :
    (incs A O H : ℝ) ≤ Z := by
  let N : ℝ := ((nearby A I t).filter (· ∈ H)).card
  have hN : 0≤N := by positivity
  have hy : t*N ≤ Z := (near_weight A _ _ _).trans hI
  have hz : Z*(8*N^2) ≤ Z*Z := by
    nlinarith only [mul_le_mul_of_nonneg_right hsmall (sq_nonneg N), pow_le_pow_left₀ (mul_nonneg ht.le hN) hy 2]
  have hh := le_of_mul_le_mul_left hz hZ
  have ho : (incs A O H : ℝ) ≤ 4*((B.card:ℝ)+(mixed A O H).card+N^2) := by
    dsimp [N]; exact_mod_cast count_outer A I O B H t hw hc hin
  linarith

theorem catalog_induction {μ : Type*} (M : μ → Set V) (Q B : ℕ → Finset E) (Z t : ℕ → ℝ)
    (hz : StrictMono Z) (hZ : ∀ j, 0 < Z j) (ht : ∀ j, 0 < t j)
    (hsmall : ∀j, 8*Z (j+1) ≤ (t j)^2) (h0 : ∀ m, incs A (Q 0) (M m) ≤ Z 0)
    (hbad : ∀j m, 8*(((B j).card:ℝ) + (mixed A (Q (j+1)) (M m)).card) ≤ Z (j+1))
    (hw : ∀j e, e ∈ Q (j+1) → (A e).card ≤ 4)
    (hc : ∀ j {e f} (_ : e ∈ Q (j+1)) (_ : f ∈ Q (j+1)) {a b},
      a ∈ A e → a ∈ A f → b ∈ A e → b ∈ A f → a ≠ b → e=f)
    (hin : ∀ j e, e ∈ Q (j+1) → e ∉ B j → ∃ a ∈ nearby A (Q j) (t j),
      ∃ b ∈ nearby A (Q j) (t j), a ∈ A e ∧ b ∈ A e ∧ a ≠ b) :
    ∀ j m, (incs A (Q j) (M m) : ℝ) ≤ Z j := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    intro m
    exact no_first_crossing A (Q j) (Q (j+1)) (B j) (M m) (hZ _) (ht j) (hsmall j)
      ((ih m).trans (hz j.lt_succ_self).le) (hbad j m) (hw j) (hc j) (hin j)

lemma cover (Q : Finset E) (H G : Set V) (h : ∀e ∈ Q, ∀v ∈ A e, v ∈ H ∨ v ∈ G) :
    incs A Q Set.univ ≤ incs A Q H + incs A Q G := by
  simp only [incs, ← sum_add_distrib, card_filter]
  apply sum_le_sum
  intro e he
  exact sum_le_sum fun v hv => by rcases h e he v hv with h | h <;> simp [h]

lemma inc_change (Q W : Finset E) (H : Set V) (hw : ∀e∈Q, (A e).card ≤ 4) :
    incs A Q H ≤ incs A W H + 4*(Q \ W).card := by
  let f := fun e => ((A e).filter (· ∈ H)).card
  have hd := sum_sdiff (f := f) (show Q∩W ⊆ Q from inter_subset_left)
  have hEq : Q \ (Q∩W) = Q \ W := by ext; simp
  rw [hEq] at hd
  have hi := sum_le_sum_of_subset_of_nonneg (f := f) (show Q∩W ⊆ W from inter_subset_right) (by intros; omega)
  have hB := sum_le_sum (s := Q \ W) (f := f) (g := fun _ => 4) (fun e h => (card_filter_le (A e) (· ∈ H)).trans (hw e (mem_sdiff.mp h).1))
  change ∑ e ∈ Q \ W, f e ≤ _ at hB
  simp only [sum_const,smul_eq_mul] at hB
  change (∑e∈Q, f e) ≤ (∑e∈W, f e) + _
  omega

def Gap {ι : Type*} (area total : ℕ → ℝ) (I : ℕ → ι → ℝ) : Prop :=
  ∃ c > (0:ℝ), ∀ᶠ n in atTop, ∀ i, 2*I n i + c*area n ≤ total n

def Stable {ι : Type*} (Q : ℕ → Finset E) (area : ℕ → ℝ) (M : ι → Set V) : Prop :=
  Gap area (fun n => incs A (Q n) Set.univ) (fun n i => incs A (Q n) (M i))

theorem incompatible_gap {ι κ : Type*} (Q : ℕ → Finset E) (area : ℕ → ℝ) (ha : ∀ᶠ n in atTop, 0 < area n)
    (M : ι → Set V) (N : κ → Set V) (hM : Stable A Q area M) (hN : Stable A Q area N)
    (hcover : ∀ᶠ n in atTop, ∃i j, ∀e∈Q n, ∀l∈A e, l ∈ M i ∨ l ∈ N j) : False := by
  obtain ⟨c,hc,hI⟩ := hM
  obtain ⟨d,hd,hJ⟩ := hN
  obtain ⟨n, h1, h2, h3, i,j,h4⟩ := (ha.and (hI.and (hJ.and hcover))).exists
  have h := cover A (Q n) (M i) (N j) h4
  have hh : (incs A (Q n) Set.univ : ℝ) ≤ incs A (Q n) (M i) + incs A (Q n) (N j) := by exact_mod_cast h
  nlinarith only [hh,h2 i,h3 j,mul_pos hc h1, mul_pos hd h1]

theorem stable_of_sublinear_change {ι : Type*} (Q W : ℕ → Finset E) (area : ℕ → ℝ)
    (M : ι → Set V) (hQ : Stable A Q area M) (hw : ∀e, (A e).card ≤ 4)
    (hchange : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ((Q n \ W n).card : ℝ) + (W n \ Q n).card ≤ ε * area n) :
    Stable A W area M := by
  obtain ⟨c,hc,hgap⟩ := hQ
  refine ⟨c/2,half_pos hc, ?_⟩
  filter_upwards [hgap, hchange (c/16) (by positivity)] with n hn hchange
  intro i
  have h1 := inc_change A (W n) (Q n) (M i) (fun e _ => hw e)
  have h2 := inc_change A (Q n) (W n) Set.univ (fun e _ => hw e)
  have a : (incs A (W n) (M i) : ℝ) ≤ incs A (Q n) (M i) +4*(W n \ Q n).card := by exact_mod_cast h1
  have b : (incs A (Q n) Set.univ : ℝ) ≤ incs A (W n) Set.univ +4*(Q n \ W n).card := by exact_mod_cast h2
  have hn0 : 0 ≤ ((Q n \ W n).card : ℝ) := by positivity
  linarith [hn i]

theorem measurableSet_gap {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (area : ℕ → ℝ) (ha : ∀ n, 0 ≤ area n) (tot : X → ℕ → ℝ) (inc : X → ℕ → ι → ℝ)
    (htot : ∀n, Measurable fun x => tot x n) (hinc : ∀n i, Measurable fun x => inc x n i) :
    MeasurableSet {x | Gap area (tot x) (inc x)} := by
  have he : {x | Gap area (tot x) (inc x)} = ⋃ k : ℕ, ⋃ r : ℕ, ⋂ n : {m : ℕ // r ≤ m}, ⋂ i : ι,
      {x | 2*inc x n.val i + 1/((k:ℝ)+1)*area n.val ≤ tot x n.val} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter]
    constructor
    · rintro ⟨c,hc,hh⟩
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt hc
      obtain ⟨r,hr⟩ := eventually_atTop.mp hh
      refine ⟨k,r,fun n i => ?_⟩
      linarith [mul_le_mul_of_nonneg_right hk.le (ha n.val), hr n.val n.property i]
    · rintro ⟨k,r,hr⟩
      exact ⟨_,by positivity, eventually_atTop.mpr ⟨r,fun n hn i => hr ⟨n,hn⟩ i⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun r => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun i => measurableSet_le (((hinc n.val i).const_mul 2).add_const _) (htot n.val)


end
end Erdos101.FrequencyPrime23
