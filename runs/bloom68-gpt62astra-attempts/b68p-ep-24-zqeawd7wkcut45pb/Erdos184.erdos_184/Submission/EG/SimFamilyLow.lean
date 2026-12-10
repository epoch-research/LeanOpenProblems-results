import Submission.EG.SimFamilyCompose

/-! # Composition with a fixed exterior contact side

When every core is contacted only from a common exterior set `L`, simulate
on `L` itself. The resulting choices cannot introduce intercore contacts.
In this case one needs simulations only for the *original* contact graphs. -/

namespace EG.SimFamily
open Cores

private theorem across_misses {L B A : VSet} {K : Edges} {x y : ℕ}
    (ac : Across L B K) (dL : Disjoint A L) (dB : Disjoint A B) (hk : s(x,y) ∈ K)
    (hA : x ∈ A ∨ y ∈ A) : False := by
  rcases ac hk with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> rcases hA with h | h
  · exact Finset.disjoint_left.mp dL h hx
  · exact Finset.disjoint_left.mp dB h hy
  · exact Finset.disjoint_left.mp dB h hx
  · exact Finset.disjoint_left.mp dL h hy

private theorem unchanged_contacts {L B P A : VSet} {G K : Edges} (hP : P ⊆ B)
    (old : Across L B (incident G B)) (repl : Across L P K) (dL : Disjoint A L) (dB : Disjoint A B) :
    incident (away G B ∪ K) A = incident G A := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [mem_incident]
    constructor
    · rintro ⟨he, ha⟩
      refine ⟨?_, ha⟩
      rcases Finset.mem_union.mp he with h | h
      · exact (mem_away.mp h).1
      · exact (across_misses repl dL (dB.mono_right hP) h ha).elim
    · rintro ⟨he, ha⟩
      exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, fun h => across_misses old dL dB h ha⟩), ha⟩

/-- No-intercore case. The other cores retain their exact contact graphs.
The exterior graph itself is unrestricted; in particular it need not be on `L`. -/
theorem compose_separated {C : Finset VSet} {S L : VSet} {F : Edges} {supply : VSet → Edges}
    {proxies fee left : VSet → ℝ} (g : Shell C S F) (hd : (C : Set VSet).PairwiseDisjoint id)
    (good : ∀ B ∈ C, On B (supply B)) (hL : L ⊆ S \ support C)
    (ac : ∀ B ∈ C, Across L B (incident F B))
    (sim : ∀ B ∈ C, Simulation B L (supply B) (incident F B) (proxies B) (fee B) (left B)) :
    ∃ T J, Compression C S F supply proxies fee left T J := by
  let Inv (R : Finset VSet) (T : VSet) (G : Edges) := L ⊆ T ∧ ∀ B ∈ R, incident G B = incident F B
  apply compose_with Inv ⟨hL.trans Finset.sdiff_subset, fun _ _ => rfl⟩ g hd good
  intro R B T G hB hC _ _ _ hi
  have hb := Finset.mem_insert_self B R
  have dL (A : VSet) (ha : A ∈ C) : Disjoint A L :=
    (Finset.disjoint_sdiff.mono_right hL).mono_left (subset_support ha)
  have hLB : L ⊆ T \ B := fun x hx => Finset.mem_sdiff.mpr ⟨hi.1 hx, Finset.disjoint_left.mp (dL B (hC hb)).symm hx⟩
  have cur := hi.2 B hb
  obtain ⟨P, K, hk, m⟩ := move_of_simulation hLB (cur ▸ sim B (hC hb) :
    Simulation B L (supply B) (incident G B) (proxies B) (fee B) (left B))
  refine ⟨P, K, m, hLB.trans Finset.subset_union_left, ?_⟩
  intro A ha
  have hai := Finset.mem_insert_of_mem (b := B) ha
  have dB : Disjoint A B := hd (hC hai) (hC hb) (fun e => hB (e ▸ ha))
  exact (unchanged_contacts m.sub (cur ▸ ac B (hC hb)) hk (dL A (hC hai)) dB).trans (hi.2 A hai)

/-- In the stopping shell the side contacting *every* core is exactly the
allowed low side, rather than all surviving vertices outside this core. -/
theorem shell_across {S B H : VSet} {E : Edges} {C : Finset VSet} (hb : B ∈ C) :
    Across ((S \ support C) \ H) B (incident (shell E S (support C) H) B) := by
  intro x y he
  obtain ⟨he, hxy⟩ := mem_incident.mp he
  have sub := subset_support hb
  rcases Finset.mem_union.mp he with hi | hc
  · obtain ⟨_, hx, hy⟩ := mem_inside_mk.mp hi
    exact (hxy.elim (fun h => (Finset.mem_sdiff.mp hx).2 (sub h))
      (fun h => (Finset.mem_sdiff.mp hy).2 (sub h))).elim
  · obtain ⟨_, ⟨hx, _⟩ | ⟨hy, _⟩⟩ := mem_between_mk.mp hc
    · exact .inl ⟨hx, hxy.resolve_left (fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 (sub h))⟩
    · exact .inr ⟨hy, hxy.resolve_right (fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2 (sub h))⟩

/-- Even if the family is empty, the local contract guarantees a nonnegative
per-core allowance on every admissible scale (test the empty graph). -/
private theorem price_nonneg {rMin c r : ℝ} {s : ℕ} (compress : CoreCompress rMin c)
    (hr : rMin ≤ r) (hrs : r ≤ (s : ℝ)^(1/1000 : ℝ)) : 0 ≤ c*s/r^3 := by
  have exp : Expands ∅ ∅ ((s:ℝ)/r) := by
    intro X hx
    rw [Finset.subset_empty.mp hx]; simp [cross]
  obtain ⟨P, _, _, _, _, bound, _⟩ := compress s r hr hrs ∅ ∅ ∅ ∅ (by simp) (by simp) (by simp)
    (by intro x y he; simp at he) exp (by intro x y he; simp at he) (by simp)
  exact (Nat.cast_nonneg P.card).trans bound

end EG.SimFamily

namespace EG
open Cores SimFamily

/-- Single-core low-contact compression implies the simultaneous stopping-shell
contract at the *same constants*, with no extra positivity hypotheses. -/
theorem lowCompression_of_coreCompress {rMin c : ℝ} (compress : CoreCompress rMin c) : LowCompression rMin c := by
  intro S E C r hr hrs hg hc hcount
  let d : ℝ := S.card/r^100
  let L := low S E C d
  let F := shell E S (support C) (high S E C d)
  let q : ℝ := c*S.card/r^3
  have hL : L ⊆ S \ support C := Finset.sdiff_subset
  have hF : F ⊆ remainder E C := shell_subset_remainder Finset.Subset.rfl
  have ac (B) (hb : B ∈ C) : Across L B (incident F B) := shell_across hb
  have sim (B) (hb : B ∈ C) : Simulation B L (inside E B) (incident F B) q q (S.card/(2*r)) := by
    obtain ⟨onB, expB⟩ := hc.interior_supplies hg hb
    apply compress S.card r hr hrs B L (inside E B) (incident F B)
      ((Finset.sdiff_disjoint.mono_left hL).mono_right (subset_support hb)) (Finset.card_le_card (hL.trans Finset.sdiff_subset))
      (Finset.card_le_card (hc.sub B hb)) onB expB (ac B hb)
    intro x hx
    apply le_trans _ (low_degree hx hb).le
    exact_mod_cast Finset.card_le_card (show nbr (incident F B) x B ⊆ nbr E x B by
      intro y hy
      obtain ⟨hy, he⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hy, (mem_remainder_iff.mp (hF (mem_incident.mp he).1)).1⟩)
  obtain ⟨T, J, out⟩ := compose_separated (Shell.of_subset_remainder hg hc hF) hc.disj
    (fun _ hb => (hc.interior_supplies hg hb).1) hL ac sim
  have budget : (∑ _ ∈ C, q) ≤ c*S.card/r^2 := calc
    _ = (C.card:ℝ)*q := by simp
    _ ≤ r*q := mul_le_mul_of_nonneg_right hcount (price_nonneg compress hr hrs)
    _ = _ := by
      by_cases hz : r = 0
      · simp [q, hz]
      · dsimp only [q]; field_simp
  refine ⟨T, J, out.graph, out.edges, ?_, ?_⟩
  · have hdif := Finset.card_sdiff_add_card_eq_card hc.support_subset
    have hdif' : ((S \ support C).card : ℝ) + (support C).card = S.card := by exact_mod_cast hdif
    linarith only [out.order, hdif', budget]
  · intro b cov
    obtain ⟨U, hU, exp, M, ha, hv, hb⟩ := out.lift b cov
    exact ⟨U, hU, exp, M, ha, hv, hb.trans (by linarith only [budget])⟩

end EG
