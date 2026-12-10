import Submission.Frames

/-!
# Enriching a disjoint family of expanding cores

In a round, richness and ownership are computed against the *old* cores. A
vertex outside their union is given to the first core witnessing its richness.
This allows all qualifying vertices to be added in one application of the growth
lemma per core. The parameter and the charged vertex mass are tracked separately.
-/

namespace E184
namespace Enrich

/-- The floor inequality needed by `expand_grow`. It also holds when the new
expansion is zero; no lower bound on the order `N` is needed. -/
theorem floor_ratio (N q : ℕ) (hq : 3 ≤ q) :
    2 * N * (N / q ^ 34) ≤ (N / q) * (N / q ^ 30) := by
  by_cases hN : q ^ 34 ≤ N
  · have hq0 : 0 < q := by omega
    have hh := Nat.div_pos ((Nat.le_self_pow (by decide : 34 ≠ 0) q).trans hN) hq0
    have hround : N ≤ 2 * (N / q) * q := calc
      N ≤ q * (N / q + 1) := (Nat.lt_mul_div_succ N hq0).le
      _ ≤ q * (2 * (N / q)) := Nat.mul_le_mul_left q (by omega)
      _ = _ := by ring
    have hslack : 4 ≤ q ^ 3 := (by decide : 4 ≤ 3 ^ 3).trans (Nat.pow_le_pow_left hq 3)
    have hdeg : 4 * q * (N / q ^ 34) ≤ N / q ^ 30 := by
      apply (Nat.le_div_iff_mul_le (pow_pos hq0 30)).mpr
      calc
        _ = (N / q ^ 34 * q ^ 31) * 4 := by ring
        _ ≤ (N / q ^ 34 * q ^ 31) * q ^ 3 := Nat.mul_le_mul_left _ hslack
        _ = N / q ^ 34 * q ^ 34 := by ring
        _ ≤ N := Nat.div_mul_le_self ..
    calc
      _ ≤ 2 * (2 * (N / q) * q) * (N / q ^ 34) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hround)
      _ = (N / q) * (4 * q * (N / q ^ 34)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hdeg
  · simp [Nat.div_eq_of_lt (lt_of_not_ge hN)]

theorem mem_carriers {cs : List Nodes} {y : ℕ} :
    y ∈ carriers cs ↔ ∃ c ∈ cs, y ∈ c := by
  induction cs with
  | nil => simp [carriers]
  | cons c cs ih =>
    change y ∈ c ∪ carriers cs ↔ _
    simp [ih]

theorem carriers_subset {v : Nodes} {e : Edges} {h : ℕ} {cs : List Nodes}
    (F : CoreFamily v e h cs) : carriers cs ⊆ v := by
  intro y hy
  obtain ⟨c, hc, hy⟩ := mem_carriers.mp hy
  exact F.sub c hc hy

theorem mem_inner {e : Edges} {cs : List Nodes} {z : Edge} :
    z ∈ inner e cs ↔ ∃ c ∈ cs, z ∈ cut e c c := by
  simp [inner]

/-- Pointwise inclusion in list order. With disjoint nonempty cores this
preserves the individual cores, not just their union. -/
abbrev Embeds (cs ds : List Nodes) : Prop := List.Forall₂ (· ⊆ ·) cs ds

theorem Embeds.trans {cs ds fs : List Nodes} (h : Embeds cs ds) (h' : Embeds ds fs) :
    Embeds cs fs := by
  apply List.forall₂_of_length_eq_of_get (h.length_eq.trans h'.length_eq)
  intro i hc hf
  have hd : i < ds.length := h.length_eq ▸ hc
  exact (h.get hc hd).trans (h'.get hd hf)

theorem Embeds.exists_superset {cs ds : List Nodes} (h : Embeds cs ds) {c : Nodes}
    (hc : c ∈ cs) : ∃ d ∈ ds, c ⊆ d := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
  have hi : i.val < ds.length := h.length_eq ▸ i.isLt
  exact ⟨_, List.get_mem ds ⟨i.val, hi⟩, h.get i.isLt hi⟩

theorem Embeds.carriers_subset {cs ds : List Nodes} (h : Embeds cs ds) : carriers cs ⊆ carriers ds := by
  intro y hy
  obtain ⟨c, hc, hyc⟩ := mem_carriers.mp hy
  obtain ⟨d, hd, hcd⟩ := h.exists_superset hc
  exact mem_carriers.mpr ⟨d, hd, hcd hyc⟩

theorem Embeds.inner_subset {cs ds : List Nodes} (h : Embeds cs ds) (e : Edges) :
    inner e cs ⊆ inner e ds := by
  intro z hz
  obtain ⟨c, hc, hz⟩ := mem_inner.mp hz
  obtain ⟨d, hd, hcd⟩ := h.exists_superset hc
  exact mem_inner.mpr ⟨d, hd, cut_mono Finset.Subset.rfl hcd hcd hz⟩

theorem mem_rich {v : Nodes} {e : Edges} {cs : List Nodes} {r y : ℕ} :
    y ∈ RichSet v e cs r ↔ y ∈ v ∧ y ∉ carriers cs ∧ ∃ c ∈ cs, r ≤ (nbrs c e y).card := by
  simp [RichSet, and_assoc]

/-- The first old core witnessing the degree test, if any. -/
def owner (e : Edges) (cs : List Nodes) (r y : ℕ) : Option Nodes :=
  cs.find? (fun c => decide (r ≤ (nbrs c e y).card))

theorem owner_exists {v : Nodes} {e : Edges} {cs : List Nodes} {r y : ℕ}
    (hy : y ∈ RichSet v e cs r) : ∃ c, owner e cs r y = some c :=
  Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr (List.any_eq_true.mp (Finset.mem_filter.mp hy).2))

theorem owner_spec {e : Edges} {cs : List Nodes} {r y : ℕ} {c : Nodes}
    (hy : owner e cs r y = some c) : c ∈ cs ∧ r ≤ (nbrs c e y).card :=
  ⟨List.mem_of_find?_eq_some hy,
    of_decide_eq_true (List.find?_some (p := fun a => decide (r ≤ (nbrs a e y).card)) hy)⟩

theorem rich_subset_outside (v : Nodes) (e : Edges) (cs : List Nodes) (r : ℕ) :
    RichSet v e cs r ⊆ v \ carriers cs := Finset.filter_subset ..

/-- The enlarged core consists of the old core and exactly the rich vertices
for which it was selected. -/
def enlarge (v : Nodes) (e : Edges) (cs : List Nodes) (r : ℕ) (c : Nodes) : Nodes :=
  c ∪ (RichSet v e cs r).filter (fun y => owner e cs r y = some c)

def augment (v : Nodes) (e : Edges) (cs : List Nodes) (r : ℕ) : List Nodes :=
  cs.map (enlarge v e cs r)

theorem mem_enlarge {v c : Nodes} {e : Edges} {cs : List Nodes} {r y : ℕ} :
    y ∈ enlarge v e cs r c ↔ y ∈ c ∨ (y ∈ RichSet v e cs r ∧ owner e cs r y = some c) := by
  simp [enlarge]

theorem mem_enlarge_iff_owner {v c : Nodes} {e : Edges} {cs : List Nodes} {r y : ℕ}
    (hc : c ∈ cs) (hy : y ∈ RichSet v e cs r) :
    y ∈ enlarge v e cs r c ↔ owner e cs r y = some c := by
  have hn : y ∉ c := fun h => (mem_rich.mp hy).2.1 (mem_carriers.mpr ⟨c, hc, h⟩)
  simp [mem_enlarge, hy, hn]

/-- Every rich vertex belongs to the enlargement of exactly one old core. Its
owner passes the degree test by `mem_enlarge_iff_owner` and `owner_spec`. -/
theorem unique_enlargement {v : Nodes} {e : Edges} {cs : List Nodes} {r y : ℕ}
    (hy : y ∈ RichSet v e cs r) : ∃! c : Nodes, c ∈ cs ∧ y ∈ enlarge v e cs r c := by
  obtain ⟨c, ho⟩ := owner_exists hy
  refine ⟨c, ⟨(owner_spec ho).1, mem_enlarge.mpr (Or.inr ⟨hy, ho⟩)⟩, ?_⟩
  rintro d ⟨hd, hyd⟩
  exact Option.some.inj (((mem_enlarge_iff_owner hd hy).mp hyd).symm.trans ho)

theorem embeds_augment (v : Nodes) (e : Edges) (cs : List Nodes) (r : ℕ) :
    Embeds cs (augment v e cs r) :=
  List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun _ _ => Finset.subset_union_left)

theorem carriers_augment (v : Nodes) (e : Edges) (cs : List Nodes) (r : ℕ) :
    carriers (augment v e cs r) = carriers cs ∪ RichSet v e cs r := by
  ext y
  constructor
  · intro hy
    obtain ⟨d, hd, hy⟩ := mem_carriers.mp hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    rcases mem_enlarge.mp hy with hy | ⟨hy, _⟩
    · exact Finset.mem_union_left _ (mem_carriers.mpr ⟨c, hc, hy⟩)
    · exact Finset.mem_union_right _ hy
  · intro hy
    apply mem_carriers.mpr
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨c, hc, hy⟩ := mem_carriers.mp hy
      exact ⟨_, List.mem_map_of_mem hc, mem_enlarge.mpr (Or.inl hy)⟩
    · obtain ⟨c, hown⟩ := owner_exists hy
      exact ⟨_, List.mem_map_of_mem (owner_spec hown).1, mem_enlarge.mpr (Or.inr ⟨hy, hown⟩)⟩

theorem card_carriers_augment (v : Nodes) (e : Edges) (cs : List Nodes) (r : ℕ) :
    (carriers (augment v e cs r)).card = (carriers cs).card + (RichSet v e cs r).card := by
  rw [carriers_augment]
  exact Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right (rich_subset_outside ..))

theorem family_augment {v : Nodes} {e : Edges} {cs : List Nodes} {N h r h' : ℕ}
    (F : CoreFamily v e h cs) (hv : v.card ≤ N) (hh : h ≤ N) (hr : r ≤ h)
    (hbound : 2 * N * h' ≤ h * r) : CoreFamily v e h' (augment v e cs r) := by
  have sub (c : Nodes) (hc : c ∈ cs) : enlarge v e cs r c ⊆ v :=
    Finset.union_subset (F.sub c hc) ((Finset.filter_subset ..).trans
      ((rich_subset_outside ..).trans Finset.sdiff_subset))
  constructor
  · apply List.pairwise_map.mpr
    apply F.pairwise_disjoint.imp_of_mem
    intro c d hc hd hcd
    apply Finset.disjoint_left.mpr
    intro y hyc hyd
    rcases mem_enlarge.mp hyc with h₁ | ⟨h₁, ho⟩ <;>
      rcases mem_enlarge.mp hyd with h₂ | ⟨h₂, ho'⟩
    · exact Finset.disjoint_left.mp hcd h₁ h₂
    · exact (Finset.mem_sdiff.mp (rich_subset_outside v e cs r h₂)).2 (mem_carriers.mpr ⟨c, hc, h₁⟩)
    · exact (Finset.mem_sdiff.mp (rich_subset_outside v e cs r h₁)).2 (mem_carriers.mpr ⟨d, hd, h₂⟩)
    · have heq : c = d := Option.some.inj (ho.symm.trans ho')
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (F.two c hc))
      exact Finset.disjoint_left.mp hcd hz (heq ▸ hz)
  · exact List.forall_mem_map.mpr sub
  · rw [augment, List.forall_mem_map]
    exact fun c hc => (F.two c hc).trans (Finset.card_le_card Finset.subset_union_left)
  · rw [augment, List.forall_mem_map]
    intro c hc
    apply expand_grow (F.expansion c hc) Finset.subset_union_left
      ((Finset.card_le_card (sub c hc)).trans hv) _ hh hr hbound
    intro y hy
    obtain ⟨hy, hnot⟩ := Finset.mem_sdiff.mp hy
    exact (owner_spec ((mem_enlarge.mp hy).resolve_left hnot).2).2

end Enrich

/-- One simultaneous round with the integer parameter update `q ↦ q^34`. -/
theorem enrich_step {v : Nodes} {e : Edges} {cs : List Nodes} {N q : ℕ}
    (hv : v.card ≤ N) (hq : 3 ≤ q) (F : CoreFamily v e (N / q) cs) :
    let Y := RichSet v e cs (N / q ^ 30)
    let cs' := Enrich.augment v e cs (N / q ^ 30)
    CoreFamily v e (N / q ^ 34) cs' ∧ carriers cs' = carriers cs ∪ Y ∧
      Enrich.Embeds cs cs' ∧ inner e cs ⊆ inner e cs' := by
  exact ⟨Enrich.family_augment F hv (Nat.div_le_self ..)
    (Nat.div_le_div_left (Nat.le_self_pow (by decide : 30 ≠ 0) q) (by omega))
    (Enrich.floor_ratio N q hq), Enrich.carriers_augment ..,
    Enrich.embeds_augment .., (Enrich.embeds_augment ..).inner_subset e⟩

namespace Enrich

/-- Exact denominator after `u` rounds from denominator `q`. -/
def param (q u : ℕ) : ℕ := q ^ (34 ^ u)

@[simp] theorem param_zero (q : ℕ) : param q 0 = q := by simp [param]

theorem param_succ (q u : ℕ) : param q (u + 1) = param (q ^ 34) u := by
  unfold param
  rw [pow_succ 34, Nat.mul_comm (34 ^ u) 34, pow_mul]

theorem le_param (q u : ℕ) : q ≤ param q u :=
  Nat.le_self_pow (pow_ne_zero u (by decide : (34 : ℕ) ≠ 0)) q

theorem param_mono {q : ℕ} (hq : 0 < q) : Monotone (param q) := fun _ _ h =>
  Nat.pow_le_pow_right hq (Nat.pow_le_pow_right (by decide) h)

/-- A trace of actual rounds, each taken only when the strict growth test fired. -/
inductive Rounds (v : Nodes) (e : Edges) (N K : ℕ) :
    ℕ → List Nodes → ℕ → List Nodes → Prop where
  | zero {q cs} : Rounds v e N K q cs 0 cs
  | step {q cs u ds} (large : K * (carriers cs).card < (RichSet v e cs (N / q ^ 30)).card)
      (rest : Rounds v e N K (q ^ 34) (augment v e cs (N / q ^ 30)) u ds) :
      Rounds v e N K q cs (u + 1) ds

/-- Stopping certificate from `(q, cs₀)` to `cs` in `u` successful rounds. -/
structure Terminal (v : Nodes) (e : Edges) (N K q : ℕ) (cs₀ : List Nodes)
    (u : ℕ) (cs : List Nodes) : Prop where
  rounds : Rounds v e N K q cs₀ u cs
  family : CoreFamily v e (N / param q u) cs
  small : (RichSet v e cs (N / (param q u) ^ 30)).card ≤ K * (carriers cs).card
  growth : (K + 1) ^ u * (carriers cs₀).card ≤ (carriers cs).card
  embeds : Embeds cs₀ cs

theorem Terminal.clock {v : Nodes} {e : Edges} {N K q u : ℕ} {cs₀ cs : List Nodes}
    (T : Terminal v e N K q cs₀ u cs) (hv : v.card ≤ N) : (K + 1) ^ u * (carriers cs₀).card ≤ N :=
  (T.growth.trans (Finset.card_le_card (carriers_subset T.family))).trans hv

theorem Terminal.inner_subset {v : Nodes} {e : Edges} {N K q u : ℕ} {cs₀ cs : List Nodes}
    (T : Terminal v e N K q cs₀ u cs) : inner e cs₀ ⊆ inner e cs := T.embeds.inner_subset e

end Enrich

/-- Keep enlarging until the terminal rich set is small compared to the current
carrier. This works even if a rounded threshold vanishes, `K = 0`, or the initial
family is empty. Exhausting the outside also satisfies the stopping inequality. -/
theorem enrich_until_small {v : Nodes} {e : Edges} {N K q : ℕ} {cs : List Nodes}
    (hv : v.card ≤ N) (hq : 3 ≤ q) (F : CoreFamily v e (N / q) cs) :
    ∃ u ds, Enrich.Terminal v e N K q cs u ds := by
  by_cases done : (RichSet v e cs (N / q ^ 30)).card ≤ K * (carriers cs).card
  · exact ⟨0, cs, .zero, by simpa using F, by simpa using done, by simp,
      List.forall₂_same.mpr (fun _ _ => Finset.Subset.rfl)⟩
  · let cs₁ := Enrich.augment v e cs (N / q ^ 30)
    have step := enrich_step hv hq F
    have F₁ : CoreFamily v e (N / q ^ 34) cs₁ := step.1
    have hcard : (carriers cs₁).card = (carriers cs).card + (RichSet v e cs (N / q ^ 30)).card :=
      Enrich.card_carriers_augment ..
    have gain : (K + 1) * (carriers cs).card ≤ (carriers cs₁).card := by
      rw [hcard, Nat.add_mul, Nat.one_mul]; omega
    have hle := (Finset.card_le_card (Enrich.carriers_subset F₁)).trans hv
    have hdec : N - (carriers cs₁).card < N - (carriers cs).card := by omega
    have hq₁ : 3 ≤ q ^ 34 := hq.trans (Nat.le_self_pow (by decide) q)
    obtain ⟨u, ds, T⟩ := enrich_until_small (K := K) hv hq₁ F₁
    refine ⟨u + 1, ds, .step (lt_of_not_ge done) T.rounds, ?_, ?_, ?_, step.2.2.1.trans T.embeds⟩
    · rw [Enrich.param_succ]; exact T.family
    · rw [Enrich.param_succ]; exact T.small
    · rw [pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ gain).trans T.growth
termination_by N - (carriers cs).card

namespace Enrich

/-- The growth clock bounds the exponent of `q`, using only integer powers. -/
theorem rank_clock {N S j u : ℕ} (hN : 0 < N) (hstart : N ≤ S * j ^ 4)
    (hfinal : (34 ^ 100 + 1) ^ u * S ≤ N) : (34 ^ u : ℕ) ^ 25 ≤ j := by
  have hS : 0 < S := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hstart
    omega
  have hpow : (34 ^ 100 + 1) ^ u ≤ j ^ 4 :=
    Nat.le_of_mul_le_mul_right ((hfinal.trans hstart).trans_eq (Nat.mul_comm S _)) hS
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  calc
    ((34 ^ u) ^ 25) ^ 4 = (34 ^ 100) ^ u := by simp only [← pow_mul]; congr 1; omega
    _ ≤ (34 ^ 100 + 1) ^ u := Nat.pow_le_pow_left (Nat.le_succ _) u
    _ ≤ j ^ 4 := hpow

/-- Starting denominator at rank `j`: definitionally `(rankUnit j)^50` in `Outer`. -/
def rankStart (j : ℕ) : ℕ := (2 ^ (j ^ 3)) ^ 50

theorem rank_start_large {j : ℕ} (hj : 0 < j) : 1000 ≤ rankStart j :=
  (by decide : (1000 : ℕ) ≤ 2 ^ 50).trans
    (Nat.pow_le_pow_left (Nat.le_self_pow (pow_ne_zero 3 hj.ne') 2) 50)

/-- Explicit uniform cutoff; `17500000 = 50 * 35 * 10000`. -/
def rankCutoff : ℕ := 17500000 ^ 2

set_option exponentiation.threshold 10000 in
/-- Even after one further round, the `10000`-power margin has enough slack to
pay a factor of `j^4`. This matters when the dense solver is run just on the
covered part of the tile rather than on all `N` vertices. -/
theorem rank_param_budget {N S j u : ℕ} (hj : rankCutoff ≤ j) (hN : 2 ^ (j ^ 4) ≤ N)
    (hstart : N ≤ S * j ^ 4) (hfinal : (34 ^ 100 + 1) ^ u * S ≤ N) :
    1000 ≤ param (rankStart j) u ∧ (4 * (param (rankStart j) u) ^ 34) ^ 10000 * j ^ 4 ≤ N := by
  let Q := param (rankStart j) u
  let t : ℕ := 34 ^ u
  have hQ : 1000 ≤ Q := (rank_start_large ((by decide : 0 < rankCutoff).trans_le hj)).trans
    (le_param _ _)
  have hclock := rank_clock ((Nat.two_pow_pos _).trans_le hN) hstart hfinal
  have ht : t ^ 2 ≤ j := (Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 34))
    (by decide : 2 ≤ 25)).trans hclock
  have hcoef : 17500000 * t ≤ j := by
    rcases le_total t 17500000 with h | h
    · exact (Nat.mul_le_mul_left _ h).trans (by simpa only [rankCutoff, pow_two] using hj)
    · exact (Nat.mul_le_mul_right _ h).trans (by simpa only [pow_two] using ht)
  let b : ℕ := 2 ^ (j ^ 3)
  have hb : 2 ≤ b := Nat.le_self_pow (pow_ne_zero 3
    ((by decide : 0 < rankCutoff).trans_le hj).ne') 2
  have hjb : j ≤ b := (Nat.le_self_pow (by decide : 3 ≠ 0) j).trans Nat.lt_two_pow_self.le
  have hpay : 4 * j ^ 4 ≤ Q := calc
    4 * j ^ 4 ≤ b ^ 2 * b ^ 4 := Nat.mul_le_mul (Nat.pow_le_pow_left hb 2) (Nat.pow_le_pow_left hjb 4)
    _ = b ^ 6 := (pow_add b 2 4).symm
    _ ≤ b ^ 50 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ Q := le_param _ _
  refine ⟨hQ, ?_⟩
  calc
    (4 * Q ^ 34) ^ 10000 * j ^ 4 ≤ (4 * Q ^ 34) ^ 10000 * (j ^ 4) ^ 10000 :=
      Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
    _ = (4 * (j ^ 4) * Q ^ 34) ^ 10000 := by
      rw [← mul_pow, mul_right_comm]
    _ ≤ (Q ^ 35) ^ 10000 := by
      apply Nat.pow_le_pow_left _ 10000
      rw [pow_succ Q 34, Nat.mul_comm (Q ^ 34) Q]
      exact Nat.mul_le_mul_right _ hpay
    _ = 2 ^ (j ^ 3 * (17500000 * t)) := by
      dsimp only [Q, t, param, rankStart]
      simp only [← pow_mul]
      congr 1; ring
    _ ≤ 2 ^ (j ^ 4) := Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left (j ^ 3) hcoef).trans_eq (pow_succ j 3).symm)
    _ ≤ N := hN

/-- The requested two cutoff bounds, without the extra multiplicative slack. -/
theorem rank_param_bounds {N S j u : ℕ} (hj : rankCutoff ≤ j) (hN : 2 ^ (j ^ 4) ≤ N)
    (hstart : N ≤ S * j ^ 4) (hfinal : (34 ^ 100 + 1) ^ u * S ≤ N) :
    1000 ≤ param (rankStart j) u ∧ (4 * (param (rankStart j) u) ^ 34) ^ 10000 ≤ N := by
  obtain ⟨hlo, hi⟩ := rank_param_budget hj hN hstart hfinal
  have hjpos := pow_pos ((by decide : 0 < rankCutoff).trans_le hj) 4
  exact ⟨hlo, (Nat.le_mul_of_pos_right _ hjpos).trans hi⟩

/-- The same numerical margin holds already on the initial carrier. -/
theorem rank_param_le_mass {N S j u : ℕ} (hj : rankCutoff ≤ j) (hN : 2 ^ (j ^ 4) ≤ N)
    (hstart : N ≤ S * j ^ 4) (hfinal : (34 ^ 100 + 1) ^ u * S ≤ N) :
    (4 * (param (rankStart j) u) ^ 34) ^ 10000 ≤ S :=
  Nat.le_of_mul_le_mul_right ((rank_param_budget hj hN hstart hfinal).2.trans hstart)
    (pow_pos ((by decide : 0 < rankCutoff).trans_le hj) 4)

end Enrich

/-- Rank specialization of `enrich_until_small`, including both numerical bounds
on the final parameter. Take `N = v.card` by passing `le_rfl` for `hv`. -/
theorem enrich_large_rank {v : Nodes} {e : Edges} {cs₀ : List Nodes} {j N : ℕ}
    (hv : v.card ≤ N) (hj : Enrich.rankCutoff ≤ j) (hN : 2 ^ (j ^ 4) ≤ N)
    (hstart : N ≤ (carriers cs₀).card * j ^ 4) (F : CoreFamily v e (N / Enrich.rankStart j) cs₀) :
    ∃ u cs, Enrich.Terminal v e N (34 ^ 100) (Enrich.rankStart j) cs₀ u cs ∧
      1000 ≤ Enrich.param (Enrich.rankStart j) u ∧
      (4 * (Enrich.param (Enrich.rankStart j) u) ^ 34) ^ 10000 ≤ N := by
  have hq := Enrich.rank_start_large ((by decide : 0 < Enrich.rankCutoff).trans_le hj)
  obtain ⟨u, cs, T⟩ := enrich_until_small (K := 34 ^ 100) hv ((by decide : 3 ≤ 1000).trans hq) F
  exact ⟨u, cs, T, Enrich.rank_param_bounds hj hN hstart (T.clock hv)⟩

end E184
