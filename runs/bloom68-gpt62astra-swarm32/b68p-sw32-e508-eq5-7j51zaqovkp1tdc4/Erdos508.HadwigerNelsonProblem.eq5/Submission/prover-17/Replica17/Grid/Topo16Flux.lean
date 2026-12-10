import FormalConjecturesUtil

/-!
# Integer currents on a finite graph

`Ends c v w` fixes the sign convention: a unit of current leaves `v` and
enters `w`. All algebra on currents is pointwise; paths need not be simple.
-/

namespace Topo16

open scoped BigOperators

/-- Integer currents on ordered pairs of vertices, with pointwise algebra. -/
abbrev Curr (V : Type*) := V → V → ℤ

variable {V : Type*} [Fintype V]

/-- Net outgoing current at `v`. -/
def div (c : Curr V) (v : V) : ℤ := ∑ w, c v w

/-- An antisymmetric current of zero divergence at every vertex. -/
def ClosedFlow (c : Curr V) : Prop :=
  (∀ v w, c v w = -c w v) ∧ ∀ v, div c v = 0

/-- An antisymmetric current with source `v` and sink `w` (possibly equal). -/
def Ends (c : Curr V) (v w : V) : Prop := by
  classical
  exact (∀ a b, c a b = -c b a) ∧
    ∀ a, div c a = (if a = v then (1 : ℤ) else 0) - (if a = w then 1 else 0)

/- ## Pointwise flow algebra -/

@[simp] theorem div_zero (v : V) : div (0 : Curr V) v = 0 := by simp [div]

@[simp] theorem div_add (c d : Curr V) (v : V) : div (c + d) v = div c v + div d v := by
  simp [div, Finset.sum_add_distrib]

@[simp] theorem div_sub (c d : Curr V) (v : V) : div (c - d) v = div c v - div d v := by
  simp [div, Finset.sum_sub_distrib]

@[simp] theorem div_neg (c : Curr V) (v : V) : div (-c) v = -div c v := by simp [div]

@[simp] theorem div_zsmul (z : ℤ) (c : Curr V) (v : V) : div (z • c) v = z * div c v := by
  simp [div, Finset.mul_sum]

-- `simp` on function rings can normalize `z • c` to `(z : Curr V) * c` first.
@[simp] theorem div_intCast_mul (z : ℤ) (c : Curr V) (v : V) :
    div ((z : Curr V) * c) v = z * div c v := by
  simpa only [zsmul_eq_mul] using div_zsmul z c v

@[simp] theorem div_sum {ι : Type*} (s : Finset ι) (f : ι → Curr V) (v : V) :
    div (∑ i ∈ s, f i) v = ∑ i ∈ s, div (f i) v := by
  simp only [div, Finset.sum_apply]
  rw [Finset.sum_comm]

theorem ClosedFlow.zero : ClosedFlow (0 : Curr V) := ⟨by simp, div_zero⟩

variable {c d : Curr V} {u v w : V}

theorem ClosedFlow.add (hc : ClosedFlow c) (hd : ClosedFlow d) : ClosedFlow (c + d) := by
  constructor
  · intro a b
    change c a b + d a b = -(c b a + d b a)
    rw [hc.1 a b, hd.1 a b, neg_add]
  · intro a
    simp [hc.2, hd.2]

theorem ClosedFlow.neg (hc : ClosedFlow c) : ClosedFlow (-c) := by
  constructor
  · intro a b
    exact congrArg Neg.neg (hc.1 a b)
  · intro a
    simp [hc.2]

theorem ClosedFlow.sub (hc : ClosedFlow c) (hd : ClosedFlow d) : ClosedFlow (c - d) := by
  simpa only [sub_eq_add_neg] using hc.add hd.neg

theorem ClosedFlow.zsmul (hc : ClosedFlow c) (z : ℤ) : ClosedFlow (z • c) := by
  constructor
  · intro a b
    simpa only [Pi.smul_apply, smul_neg] using congrArg (z • ·) (hc.1 a b)
  · intro a
    rw [div_zsmul, hc.2, mul_zero]

theorem ClosedFlow.sum {ι : Type*} (s : Finset ι) (f : ι → Curr V)
    (h : ∀ i ∈ s, ClosedFlow (f i)) : ClosedFlow (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (ClosedFlow.zero (V := V))
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem Ends.refl (v : V) : Ends (0 : Curr V) v v := ⟨ClosedFlow.zero.1, by simp⟩

/-- Concatenate two endpoint currents by addition. -/
theorem Ends.add (hc : Ends c u v) (hd : Ends d v w) : Ends (c + d) u w := by
  constructor
  · intro a b
    change c a b + d a b = -(c b a + d b a)
    rw [hc.1 a b, hd.1 a b, neg_add]
  · intro a
    rw [div_add, hc.2, hd.2]
    abel

theorem Ends.neg (hc : Ends c v w) : Ends (-c) w v := by
  constructor
  · intro a b
    exact congrArg Neg.neg (hc.1 a b)
  · intro a
    rw [div_neg, hc.2, neg_sub]

theorem Ends.closedFlow (hc : Ends c v v) : ClosedFlow c :=
  ⟨hc.1, fun a ↦ (hc.2 a).trans (sub_self _)⟩

/-- In particular, the difference of two currents with the same ends is closed. -/
theorem Ends.closedFlow_sub (hc : Ends c v w) (hd : Ends d v w) : ClosedFlow (c - d) := by
  simpa only [sub_eq_add_neg] using (hc.add hd.neg).closedFlow

/-- The signed boundary of a square, given currents on its four oriented sides. -/
theorem Ends.closedFlow_square {a b e f : V} {ab be af fe : Curr V}
    (h₁ : Ends ab a b) (h₂ : Ends be b e) (h₃ : Ends af a f) (h₄ : Ends fe f e) :
    ClosedFlow ((ab + be) - (af + fe)) := (h₁.add h₂).closedFlow_sub (h₃.add h₄)

open scoped Classical in
/-- Arbitrary signed finite chains are closed as soon as their endpoint coefficients cancel. -/
theorem closedFlow_signed_sum {ι : Type*} (s : Finset ι) (f : ι → Curr V)
    (z : ι → ℤ) (src dst : ι → V) (h : ∀ i ∈ s, Ends (f i) (src i) (dst i))
    (hcancel : ∀ a, (∑ i ∈ s, z i *
      ((if a = src i then (1 : ℤ) else 0) - (if a = dst i then 1 else 0))) = 0) :
    ClosedFlow (∑ i ∈ s, z i • f i) := by
  constructor
  · intro a b
    simp only [Finset.sum_apply, Pi.smul_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(h i hi).1 a b, smul_neg]
  · intro a
    rw [div_sum, ← hcancel a]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [div_zsmul, (h i hi).2]

/- ## Paths carry unit currents -/

/-- Unit current along a single oriented pair (zero when the ends coincide). -/
noncomputable def edgeCurr (v w : V) : Curr V := by
  classical
  exact fun a b ↦ (if a = v ∧ b = w then (1 : ℤ) else 0) - (if a = w ∧ b = v then 1 else 0)

theorem edgeCurr_ends (v w : V) : Ends (edgeCurr v w) v w := by
  classical
  constructor
  · intro a b
    simp [edgeCurr, neg_sub, and_comm]
  · intro a
    simp only [div, edgeCurr, Finset.sum_sub_distrib, ite_and, ← Finset.ite_sum_zero,
      Fintype.sum_ite_eq']

omit [Fintype V] in
theorem edgeCurr_supported {G : SimpleGraph V} (h : G.Adj v w) :
    ∀ a b, edgeCurr v w a b ≠ 0 → G.Adj a b := by
  classical
  intro a b hab
  by_cases hf : a = v ∧ b = w
  · obtain ⟨rfl, rfl⟩ := hf
    exact h
  by_cases hr : a = w ∧ b = v
  · obtain ⟨rfl, rfl⟩ := hr
    exact h.symm
  simp [edgeCurr, hf, hr] at hab

/-- A walk gives a unit current supported on edges of its graph. -/
theorem exists_flow {G : SimpleGraph V} {v w : V} (h : G.Reachable v w) :
    ∃ c : Curr V, Ends c v w ∧ ∀ a b, c a b ≠ 0 → G.Adj a b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨0, Ends.refl _, by simp⟩
  | @cons u v w huv _ ih =>
      obtain ⟨c, hc, hs⟩ := ih
      refine ⟨edgeCurr u v + c, (edgeCurr_ends u v).add hc, fun a b hab ↦ ?_⟩
      by_cases he : edgeCurr u v a b = 0
      · exact hs a b (by simpa [he] using hab)
      · exact edgeCurr_supported huv a b he

/- ## Cuts, bridges, and forests -/

omit [Fintype V] in
/-- Currents internal to a vertex set cancel in pairs. -/
theorem sum_internal_eq_zero (s : Finset V) (h : ∀ a b, c a b = -c b a) :
    (∑ a ∈ s, ∑ b ∈ s, c a b) = 0 := by
  have hn : (∑ a ∈ s, ∑ b ∈ s, c a b) = -(∑ a ∈ s, ∑ b ∈ s, c a b) := calc
    _ = ∑ a ∈ s, ∑ b ∈ s, -c b a :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ h a b
    _ = -(∑ a ∈ s, ∑ b ∈ s, c b a) := by simp only [Finset.sum_neg_distrib]
    _ = _ := by rw [Finset.sum_comm]
  omega

open scoped Classical in
/-- Discrete divergence theorem for a vertex cut: only outward crossings survive. -/
theorem sum_div_eq_cut (s : Finset V) (h : ∀ a b, c a b = -c b a) :
    ∑ a ∈ s, div c a = ∑ a ∈ s, ∑ b ∈ sᶜ, c a b := calc
  _ = ∑ a ∈ s, ((∑ b ∈ s, c a b) + ∑ b ∈ sᶜ, c a b) :=
    Finset.sum_congr rfl fun a _ ↦ (Finset.sum_add_sum_compl s (c a)).symm
  _ = _ := by rw [Finset.sum_add_distrib, sum_internal_eq_zero s h, zero_add]

open scoped Classical in
/-- The flux across a cut depends only on which ends lie inside it. -/
theorem Ends.cut (hc : Ends c v w) (s : Finset V) :
    (∑ a ∈ s, ∑ b ∈ sᶜ, c a b) = (if v ∈ s then (1 : ℤ) else 0) - (if w ∈ s then 1 else 0) := by
  rw [← sum_div_eq_cut s hc.1]
  simp only [hc.2, Finset.sum_sub_distrib, Finset.sum_ite_eq']

open scoped Classical in
theorem ClosedFlow.cut_eq_zero (hc : ClosedFlow c) (s : Finset V) :
    (∑ a ∈ s, ∑ b ∈ sᶜ, c a b) = 0 := by
  rw [← sum_div_eq_cut s hc.1]
  simp [hc.2]

/-- Every closed current supported on `G` vanishes on each bridge of `G`. -/
theorem ClosedFlow.eq_zero_of_isBridge {G : SimpleGraph V} (hc : ClosedFlow c)
    (hs : ∀ a b, c a b ≠ 0 → G.Adj a b) (hbridge : G.IsBridge s(v, w)) : c v w = 0 := by
  classical
  let H := G.deleteEdges {s(v, w)}
  let S := Finset.univ.filter (H.Reachable v)
  have memS (a : V) : a ∈ S ↔ H.Reachable v a := by simp [S]
  have hv : v ∈ S := (memS v).2 (.refl v)
  have hw : w ∈ Sᶜ := Finset.mem_compl.mpr fun h ↦
    SimpleGraph.isBridge_iff.mp hbridge ((memS w).1 h)
  -- The deleted pair is the only possible nonzero current leaving this component.
  have unique (a b : V) (ha : a ∈ S) (hb : b ∈ Sᶜ) (hne : c a b ≠ 0) : a = v ∧ b = w := by
    have he : s(a, b) = s(v, w) := by
      by_contra hdiff
      have hab : H.Adj a b := SimpleGraph.deleteEdges_adj.mpr ⟨hs a b hne, by simpa using hdiff⟩
      exact (Finset.mem_compl.mp hb) ((memS b).2 (((memS a).1 ha).trans hab.reachable))
    rcases Sym2.eq_iff.mp he with h | h
    · exact h
    · exact False.elim ((Finset.mem_compl.mp hw) (h.1 ▸ ha))
  have hsum : (∑ a ∈ S, ∑ b ∈ Sᶜ, c a b) = c v w := calc
    _ = ∑ b ∈ Sᶜ, c v b := Finset.sum_eq_single_of_mem v hv fun a ha hav ↦
      Finset.sum_eq_zero fun b hb ↦ by
        by_contra hn
        exact hav (unique a b ha hb hn).1
    _ = c v w := Finset.sum_eq_single_of_mem w hw fun b hb hbw ↦ by
      by_contra hn
      exact hbw (unique v b hv hb hn).2
  exact hsum.symm.trans (hc.cut_eq_zero S)

theorem ClosedFlow_zero_of_acyclic {G : SimpleGraph V} (hG : G.IsAcyclic) (hc : ClosedFlow c)
    (hs : ∀ a b, c a b ≠ 0 → G.Adj a b) : c = 0 := by
  funext a b
  change c a b = 0
  by_contra hn
  have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG (hs a b hn)
  exact hn (hc.eq_zero_of_isBridge hs hb)

/-- The undirected simple graph generated by nonzero entries of a current. -/
def supportGraph (c : Curr V) : SimpleGraph V := SimpleGraph.fromRel fun a b ↦ c a b ≠ 0

omit [Fintype V] in
theorem supportGraph_adj_of_skew (h : ∀ a b, c a b = -c b a) (a b : V) :
    (supportGraph c).Adj a b ↔ c a b ≠ 0 := by
  rw [supportGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, hab | hba⟩
    · exact hab
    · exact fun hz ↦ hba (by simpa [hz] using h b a)
  · intro hab
    refine ⟨?_, Or.inl hab⟩
    rintro rfl
    have := h a a
    omega

theorem ClosedFlow.not_isAcyclic_supportGraph (hc : ClosedFlow c) (hne : c ≠ 0) :
    ¬(supportGraph c).IsAcyclic := fun hG ↦
  hne (ClosedFlow_zero_of_acyclic hG hc fun a b ↦ (supportGraph_adj_of_skew hc.1 a b).2)

/- ## Flux between tagged classes -/

/-- Signed current from tag `0` to tag `1`; edges touching `2` are not counted. -/
def cross01 (tag : V → Fin 3) (c : Curr V) : ℤ :=
  ∑ a, ∑ b, if tag a = 0 ∧ tag b = 1 then c a b else 0

theorem cross01_eq_sum_filter (tag : V → Fin 3) (c : Curr V) :
    cross01 tag c = ∑ a ∈ Finset.univ.filter (fun a ↦ tag a = 0),
      ∑ b ∈ Finset.univ.filter (fun b ↦ tag b = 1), c a b := by
  simp only [cross01, Finset.sum_filter, ite_and, ← Finset.ite_sum_zero]

@[simp] theorem cross01_zero (tag : V → Fin 3) : cross01 tag 0 = 0 := by simp [cross01]

@[simp] theorem cross01_add (tag : V → Fin 3) (c d : Curr V) :
    cross01 tag (c + d) = cross01 tag c + cross01 tag d := by
  simp only [cross01_eq_sum_filter, Pi.add_apply, Finset.sum_add_distrib]

/-- `cross01` as an integer linear functional. -/
def cross01LinearMap (tag : V → Fin 3) : Curr V →ₗ[ℤ] ℤ :=
  ({ toFun := cross01 tag, map_zero' := cross01_zero tag, map_add' := cross01_add tag } :
    Curr V →+ ℤ).toIntLinearMap

@[simp] theorem cross01LinearMap_apply (tag : V → Fin 3) (c : Curr V) :
    cross01LinearMap tag c = cross01 tag c := rfl

@[simp] theorem cross01_neg (tag : V → Fin 3) (c : Curr V) : cross01 tag (-c) = -cross01 tag c :=
  map_neg (cross01LinearMap tag) c

@[simp] theorem cross01_sub (tag : V → Fin 3) (c d : Curr V) :
    cross01 tag (c - d) = cross01 tag c - cross01 tag d := map_sub (cross01LinearMap tag) c d

@[simp] theorem cross01_zsmul (tag : V → Fin 3) (z : ℤ) (c : Curr V) :
    cross01 tag (z • c) = z * cross01 tag c := map_zsmul (cross01LinearMap tag) z c

@[simp] theorem cross01_intCast_mul (tag : V → Fin 3) (z : ℤ) (c : Curr V) :
    cross01 tag ((z : Curr V) * c) = z * cross01 tag c := by
  simpa only [zsmul_eq_mul] using cross01_zsmul tag z c

@[simp] theorem cross01_sum {ι : Type*} (tag : V → Fin 3) (s : Finset ι) (f : ι → Curr V) :
    cross01 tag (∑ i ∈ s, f i) = ∑ i ∈ s, cross01 tag (f i) := map_sum (cross01LinearMap tag) f s

theorem cross01_eq_zero {tag : V → Fin 3} (h : ∀ a b, tag a = 0 → tag b = 1 → c a b = 0) :
    cross01 tag c = 0 := by
  rw [cross01_eq_sum_filter]
  exact Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦
    h a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

theorem cross01_eq_zero_of_no_support {tag : V → Fin 3}
    (h : ∀ a b, c a b ≠ 0 → ¬(tag a = 0 ∧ tag b = 1)) : cross01 tag c = 0 :=
  cross01_eq_zero fun a b ha hb ↦ by
    by_contra hn
    exact h a b hn ⟨ha, hb⟩

open scoped Classical in
/-- If `0 → 2` entries vanish, `cross01` counts the whole flux out of the `0` class. -/
theorem cross01_eq_cut {tag : V → Fin 3} (h : ∀ a b, tag a = 0 → tag b = 2 → c a b = 0) :
    cross01 tag c = ∑ a ∈ Finset.univ.filter (fun a ↦ tag a = 0),
      ∑ b ∈ (Finset.univ.filter (fun b ↦ tag b = 0))ᶜ, c a b := by
  let S := Finset.univ.filter (fun a ↦ tag a = 0)
  let T := Finset.univ.filter (fun b ↦ tag b = 1)
  have hT : T ⊆ Sᶜ := by
    intro b hb
    have hb1 : tag b = 1 := (Finset.mem_filter.mp hb).2
    simp [S, hb1]
  rw [cross01_eq_sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_subset hT
  intro b hb hb'
  have hb0 : tag b ≠ 0 := by simpa [S] using hb
  have hb1 : tag b ≠ 1 := by simpa [T] using hb'
  exact h a b (Finset.mem_filter.mp ha).2 (by omega)

/-- With binary support the crossing flux is the difference of endpoint indicators.
The tags themselves can still take all three values. -/
theorem Ends.cross01_binary (hc : Ends c v w) {tag : V → Fin 3}
    (hs : ∀ a b, c a b ≠ 0 → tag a ≠ 2 ∧ tag b ≠ 2) :
    cross01 tag c = (if tag v = 0 then (1 : ℤ) else 0) - (if tag w = 0 then 1 else 0) := by
  classical
  have h02 (a b : V) (_ : tag a = 0) (hb : tag b = 2) : c a b = 0 := by
    by_contra hn
    exact (hs a b hn).2 hb
  rw [cross01_eq_cut h02]
  simpa using hc.cut (Finset.univ.filter (fun a ↦ tag a = 0))

/- ## Reachability across a preconnected carrier -/

section ClosedCover
variable {X : Type*} [TopologicalSpace X] {L : Set X} {F : V → Set X}

/-- A finite closed cover of a preconnected carrier glues pointwise reachability in `G`
into reachability between any two vertices whose supports meet the carrier. -/
theorem reachable_of_preconnected_closed_cover {G : SimpleGraph V} (hL : IsPreconnected L)
    (hF : ∀ a, IsClosed (F a)) (hcover : ∀ x ∈ L, ∃ a, x ∈ F a)
    (hlocal : ∀ x ∈ L, ∀ a b, x ∈ F a → x ∈ F b → G.Reachable a b)
    {v w : V} (hv : (L ∩ F v).Nonempty) (hw : (L ∩ F w).Nonempty) : G.Reachable v w := by
  classical
  let A := {a : V | G.Reachable v a}
  let U (P : Set V) := ⋃ a ∈ P, F a
  have hcl (P : Set V) : IsClosed (U P) := P.toFinite.isClosed_biUnion (fun a _ ↦ hF a)
  have hcov : L ⊆ U A ∪ U Aᶜ := by
    intro x hx
    obtain ⟨a, ha⟩ := hcover x hx
    by_cases h : a ∈ A
    · exact Or.inl (Set.mem_iUnion₂_of_mem h ha)
    · exact Or.inr (Set.mem_iUnion₂_of_mem (show a ∈ Aᶜ from h) ha)
  by_contra hnr
  obtain ⟨x, hxL, hxv⟩ := hv
  obtain ⟨y, hyL, hyw⟩ := hw
  have hx : x ∈ U A := Set.mem_iUnion₂_of_mem (show v ∈ A from .refl v) hxv
  have hy : y ∈ U Aᶜ := Set.mem_iUnion₂_of_mem (show w ∈ Aᶜ from hnr) hyw
  obtain ⟨z, hzL, hzA, hzB⟩ := isPreconnected_closed_iff.mp hL _ _ (hcl A) (hcl Aᶜ) hcov
    ⟨x, hxL, hx⟩ ⟨y, hyL, hy⟩
  obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.mp hzA
  obtain ⟨b, hb, hzb⟩ := Set.mem_iUnion₂.mp hzB
  exact hb ((show G.Reachable v a from ha).trans (hlocal z hzL a b hza hzb))

/-- Apply closed-cover gluing to the union of the local link graphs on `L`.
No continuity or closedness assumption on the *edge* supports is needed. -/
theorem reachable_iSup_of_preconnected (link : X → SimpleGraph V) (hL : IsPreconnected L)
    (hF : ∀ a, IsClosed (F a)) (hcover : ∀ x ∈ L, ∃ a, x ∈ F a)
    (hlink : ∀ x ∈ L, ∀ a b, x ∈ F a → x ∈ F b → (link x).Reachable a b)
    {v w : V} (hv : (L ∩ F v).Nonempty) (hw : (L ∩ F w).Nonempty) :
    (⨆ x : L, link x).Reachable v w :=
  reachable_of_preconnected_closed_cover hL hF hcover
    (fun x hx a b ha hb ↦ (hlink x hx a b ha hb).mono (le_iSup (fun t : L ↦ link t) ⟨x, hx⟩)) hv hw

end ClosedCover
end Topo16
