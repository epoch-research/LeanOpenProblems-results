import Submission.Chart
import Submission.EndCuts

/-!
# Coarse supergraph for the canonical disjoint-support rolling chart

Only TWO contiguous parts of the target, the common passive prefix and suffix,
enter the graph. It contains all possible near edges at any fine target projecting
to those parts. Bounds below count *whole* Bernoulli keys, not physical integers.
-/
namespace Erdos66.Roll.Chart
open Erdos66.Coarse Finset
open scoped Classical
variable (c : Roll.Chart)

/-- The keyed vertices (`b<N`) in one stage. A point not in the support has no vertex. -/
noncomputable def stageKeys (i N : ℕ) : Finset Roll.Key :=
  ((range N).filter fun a => c.stage a = i ∧ c.support a).image (c.keyAt i)

lemma mem_stageKeys_iff {i N : ℕ} {v : Roll.Key} :
    v ∈ c.stageKeys i N ↔ ∃ a < N, c.stage a = i ∧ c.support a ∧ c.keyAt i a = v := by
  simp only [stageKeys, mem_image, mem_filter, mem_range]
  grind

lemma mem_stageKeys_of_mem_fiber {N a : ℕ} {v : Roll.Key} (ha : a < N) (hm : c.inFiber v a) :
    v ∈ c.stageKeys v.i N := by
  obtain ⟨hs,ek⟩ := c.key_eq_some.mp hm
  have ei := c.stage_of_mem_fiber hm
  exact (c.mem_stageKeys_iff).2 ⟨a,ha,ei,hs,ei ▸ ek⟩

/-- The point obtained by putting all variable payloads in the key to zero, retaining
its high cell and its entire passive prefix. It need not belong to the support. -/
def anchor (k : Roll.Key) : ℕ := k.bot + c.place (c.hi k.i) * k.top

lemma anchor_keyAt_le (i a : ℕ) : c.anchor (c.keyAt i a) ≤ a := by
  let l := c.place (c.lo i); let h := c.place (c.hi i)
  have e : l ∣ h := c.place_dvd (c.hlo i)
  have le : a%l ≤ a%h := by rw [← Nat.mod_mod_of_dvd a e]; exact Nat.mod_le _ _
  exact (Nat.add_le_add_right le _).trans_eq (Nat.mod_add_div _ h)

private lemma anchor_spec (i a : ℕ) :
    c.anchor (c.keyAt i a) % c.place (c.lo i) = a % c.place (c.lo i) ∧
    c.anchor (c.keyAt i a) / c.place (c.hi i) = a / c.place (c.hi i) := by
  let l := c.place (c.lo i); let h := c.place (c.hi i)
  have elh : l ∣ h := c.place_dvd (c.hlo i)
  have hpos : 0 < h := c.place_pos _
  have bound : a % l < h := (Nat.mod_lt _ (c.place_pos _)).trans_le (c.strictMono_place.monotone (c.hlo i))
  change (a%l+h*(a/h))%l = a%l ∧ (a%l+h*(a/h))/h=a/h
  constructor
  · obtain ⟨d, he⟩ := elh
    rw [he, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_mod]
  · rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt bound, Nat.zero_add]

/-- Graph vertices over an entire finite family of near stages. -/
noncomputable def keysIn (I : Finset ℕ) (N : ℕ) : Finset Roll.Key := I.biUnion (c.stageKeys · N)

/-- `l` <= both bottom active indices, `h` >= both top active indices,
`N` strict upper bound on all physical representatives (and targets). -/
def extCut (l h N : ℕ) : Exterior :=
  ⟨c.place l,c.place h,N/c.place h+1,c.place_pos _,c.place_pos _,Nat.zero_lt_succ _⟩

def innerCut (i l h N : ℕ) (hl : l ≤ c.lo i) (hh : c.hi i ≤ h) : Cut (c.extCut l h N) where
  loExt := c.place (c.lo i) / c.place l
  hiPlace := c.place (c.hi i)
  hiExt := c.place h / c.place (c.hi i)
  loExt_pos := Nat.div_pos (c.strictMono_place.monotone hl) (c.place_pos _)
  hiPlace_pos := c.place_pos _
  hiExt_pos := Nat.div_pos (c.strictMono_place.monotone hh) (c.place_pos _)
  top_eq := Nat.mul_div_cancel' (c.place_dvd hh)

abbrev Context (l h N : ℕ) := Coarse.Key (c.extCut l h N).coord

lemma card_context (l h N : ℕ) :
    Fintype.card (c.Context l h N) = c.place l * (N/c.place h+1) := (c.extCut l h N).card_key

def ctx (l h N n : ℕ) : c.Context l h N := read (c.extCut l h N).coord n

def ctxRel {l h N : ℕ} (t : c.Context l h N) (u v : Roll.Key) : Prop :=
  Edge t (c.ctx l h N (c.anchor u)) (c.ctx l h N (c.anchor v))

lemma ctx_anchor_keyAt {i l h N : ℕ} (hl : l ≤ c.lo i) (hh : c.hi i ≤ h) (a : ℕ) :
    c.ctx l h N (c.anchor (c.keyAt i a)) = c.ctx l h N a := by
  apply (c.innerCut i l h N hl hh).shared_eq
  · change c.anchor (c.keyAt i a) % (c.place l * (c.place (c.lo i) / c.place l)) = a % (c.place l * (c.place (c.lo i) / c.place l))
    rw [Nat.mul_div_cancel' (c.place_dvd hl)]
    exact (c.anchor_spec i a).1
  · exact (c.anchor_spec i a).2

/-- Real sums force the coarse relation *for all completions* of a common target context. -/
theorem ctxRel_of_fibers {l h N : ℕ} {u v : Roll.Key} {a b : ℕ} (hu : c.inFiber u a) (hv : c.inFiber v b)
    (h₁ : l ≤ c.lo u.i) (h₂ : c.hi u.i ≤ h) (h₃ : l ≤ c.lo v.i) (h₄ : c.hi v.i ≤ h) :
    c.ctxRel (c.ctx l h N (a+b)) u v := by
  have su := c.stage_of_mem_fiber hu
  have sv := c.stage_of_mem_fiber hv
  rw [← su] at h₁ h₂; rw [← sv] at h₃ h₄
  unfold ctxRel
  rw [← (c.key_eq_some.mp hu).2, ← (c.key_eq_some.mp hv).2, c.ctx_anchor_keyAt h₁ h₂,
    c.ctx_anchor_keyAt h₃ h₄]
  exact edge_read_add _ _ _

noncomputable def neighbors {l h N : ℕ} (t : c.Context l h N) (u : Roll.Key)
    (I : Finset ℕ) : Finset Roll.Key := (c.keysIn I N).filter (c.ctxRel t u)

/-- Usable with any finite set of allowed label codes per physical slot, including
the refined hash, guard digits, and patch singletons. Numeric code order irrelevant. -/
def Covers (B : ℕ → Finset ℕ) := ∀ j d z : ℕ, d < (c.slot j).r → (c.slot j).lab d = some z → z ∈ B j

def labelCost (B : ℕ → Finset ℕ) (i : ℕ) : ℕ := ∏ j ∈ c.active i, (B j).card

def extraCost (B : ℕ → Finset ℕ) (i l h : ℕ) : ℕ :=
  (c.place (c.lo i)/c.place l) * (c.place h/c.place (c.hi i)) * c.labelCost B i

private theorem stageKey_valid {B : ℕ → Finset ℕ} (hB : c.Covers B) {i N : ℕ} {v : Roll.Key}
    (hv : v ∈ c.stageKeys i N) :
    v.i = i ∧ c.anchor v < N ∧ c.anchor v % c.place (c.lo i)=v.bot ∧
      c.anchor v/c.place (c.hi i)=v.top ∧ (∀ j ∈ c.active i, v.labels j ∈ B j) ∧
      (∀ j ∉ c.active i, v.labels j = 0) := by
  obtain ⟨a,ha,ea,hs,rfl⟩ := c.mem_stageKeys_iff.mp hv
  refine ⟨rfl,(c.anchor_keyAt_le i a).trans_lt ha,(c.anchor_spec i a).1,(c.anchor_spec i a).2,?_,?_⟩
  · intro j hj
    rw [keyAt_labels, if_pos hj]
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.1 ((ea ▸ hs.2 : c.validAt i a) j hj)
    rw [hz]; exact hB j _ z (c.digit_lt _ _) hz
  · intro j hj; simp [hj]

private abbrev Cols (c : Roll.Chart) (i : ℕ) (B : ℕ → Finset ℕ) :=
  (j : ↥(c.active i)) → ↥(B j.1)

private noncomputable def code {B : ℕ → Finset ℕ} (hB : c.Covers B) {i N : ℕ}
    (v : ↥(c.stageKeys i N)) : Cols c i B :=
  restrictLabel v.1.labels (c.stageKey_valid hB v.2).2.2.2.2.1

private lemma code_inj {B : ℕ → Finset ℕ} (hB : c.Covers B) {i N : ℕ} (v w : ↥(c.stageKeys i N))
    (hb : c.anchor v.1 % c.place (c.lo i) = c.anchor w.1 % c.place (c.lo i))
    (ht : c.anchor v.1 / c.place (c.hi i) = c.anchor w.1 / c.place (c.hi i))
    (he : c.code hB v = c.code hB w) : v = w := by
  obtain ⟨iv,-,hbv,htv,_,hv0⟩ := c.stageKey_valid hB v.2
  obtain ⟨iw,-,hbw,htw,_,hw0⟩ := c.stageKey_valid hB w.2
  exact Subtype.ext (Roll.Key.ext (iv.trans iw.symm) (htv.symm.trans (ht.trans htw))
    (hbv.symm.trans (hb.trans hbw)) (DFunLike.coe_injective (restrictLabel_ext hv0 hw0 he)))

private lemma rep_bound {B : ℕ → Finset ℕ} (hB : c.Covers B) {i N : ℕ} (l h : ℕ)
    (v : ↥(c.stageKeys i N)) : c.anchor v.1 < (c.extCut l h N).hi*(c.extCut l h N).cap :=
  (c.stageKey_valid hB v.2).2.1.trans (Nat.lt_mul_div_succ N (c.place_pos h))

/-- Single-stage estimates, paired to use the same injection of whole keys into
common parts, unmatched-end parts and the tuple of active labels. -/
theorem stageKeys_and_degree_le {B : ℕ → Finset ℕ} (hB : c.Covers B) (i l h N : ℕ)
    (hl : l ≤ c.lo i) (hh : c.hi i ≤ h) (t : c.Context l h N) (v : Roll.Key) :
    (c.stageKeys i N).card ≤ c.place l * (N / c.place h + 1) * c.extraCost B i l h ∧
    ((c.stageKeys i N).filter (c.ctxRel t v)).card ≤ 4 * c.extraCost B i l h := by
  let u := c.innerCut i l h N hl hh
  let rep (w : ↥(c.stageKeys i N)) := c.anchor w.1
  let color : ↥(c.stageKeys i N) → Cols c i B := c.code hB
  have inj (w z : ↥(c.stageKeys i N))
      (hb : rep w % ((c.extCut l h N).lo*u.loExt) = rep z % ((c.extCut l h N).lo*u.loExt))
      (ht : rep w / u.hiPlace = rep z / u.hiPlace) (he : color w = color z) : w = z := by
    apply c.code_inj hB w z _ ht he
    change c.anchor w.1 % (c.place l * (c.place (c.lo i) / c.place l)) = c.anchor z.1 % (c.place l * (c.place (c.lo i) / c.place l)) at hb
    rw [Nat.mul_div_cancel' (c.place_dvd hl)] at hb; exact hb
  have hc : Fintype.card (Cols c i B) = c.labelCost B i := card_restrictLabel _ _
  have vk := u.vertices_le rep (c.rep_bound hB l h) color inj
  have dk := u.neighbors_le rep (c.rep_bound hB l h) color inj t (c.ctx l h N (c.anchor v))
  rw [hc] at vk dk
  constructor
  · exact (Fintype.card_coe (c.stageKeys i N)) ▸ vk
  · let F := (c.stageKeys i N).filter (c.ctxRel t v)
    change F.card ≤ _
    let W := {z : ↥(c.stageKeys i N) // Edge t (c.ctx l h N (c.anchor v)) (read (c.extCut l h N).coord (rep z))}
    let emb (w : ↥F) : W := ⟨⟨w.1,(mem_filter.mp w.2).1⟩,(mem_filter.mp w.2).2⟩
    calc F.card = Fintype.card ↥F := (Fintype.card_coe F).symm
         _ ≤ Fintype.card W := Fintype.card_le_of_injective emb (fun u v e => Subtype.ext (congrArg (fun z : W => z.1.1) e))
         _ ≤ _ := dk

/-- Entire coarse graph for a stage family with common exterior cuts `l,h`.
The vertex count and degree do NOT depend on the remaining digits of the target. -/
theorem keysIn_and_neighbors_le {B : ℕ → Finset ℕ} (hB : c.Covers B) (I : Finset ℕ) (l h N : ℕ)
    (hl : ∀ i ∈ I, l ≤ c.lo i) (hh : ∀ i ∈ I, c.hi i ≤ h) (t : c.Context l h N) (v : Roll.Key) :
    (c.keysIn I N).card ≤ c.place l * (N / c.place h + 1) * ∑ i ∈ I, c.extraCost B i l h ∧
    (c.neighbors t v I).card ≤ 4 * ∑ i ∈ I, c.extraCost B i l h := by
  have H := fun i (hI : i ∈ I) => c.stageKeys_and_degree_le hB i l h N (hl i hI) (hh i hI) t v
  rw [neighbors, keysIn, filter_biUnion, mul_sum, mul_sum]
  exact ⟨card_biUnion_le.trans (sum_le_sum fun i hI => (H i hI).1),
    card_biUnion_le.trans (sum_le_sum fun i hI => (H i hI).2)⟩

end Erdos66.Roll.Chart
